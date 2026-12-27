import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141303419363561) (lf 286739) (lf 286739)) (node (lf 100066833784994) (lf 102266795671606) (lf 100066833784994) (lf 100066833784994)) (lf 96111964126363120197550110) (lf 119311441764553)) (node (node (lf 117108525670547) (lf 17249067199) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906250925) (lf 131955757547606) (lf 15906250925) (lf 15906250925)) (lf 55530505150531) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 3162395) (lf 50031738724379) (lf 50031738724379)) (lf 33538661834773) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 10625756950164884652056) (lf 3244383) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136901614280857) (lf 62127843418185) (lf 62129722662989))) (node (node (node (lf 13423149193) (lf 8892402629997261095088) (lf 13423149193) (lf 13423149193)) (node (lf 128104447402121) (lf 116560715481146) (lf 128104447402121) (lf 128104447402121)) (lf 140200551866527) (lf 136903761928345)) (node (node (lf 47830836371475) (lf 141304224751857) (lf 47830836371475) (lf 47830836371475)) (node (lf 16040468655) (lf 136354475212896) (lf 16040468655) (lf 16040468655)) (lf 125907840344261) (lf 123710025195679)) (node (node (lf 981871590655615122) (lf 3162411) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638307680279) (lf 981897982156300482) (lf 132506789388457)) (node (node (lf 2885984291) (lf 92369177608216) (lf 2885984291) (lf 2885984291)) (lf 2287666513556575436826) (lf 1008921229322191048) (lf 139104396091621))) (node (node (node (lf 13825851550) (lf 17249018089) (lf 13825851550) (lf 13825851550)) (node (lf 10994520702001000833058) (lf 125357211287616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 141300197744825) (lf 423388398255423514)) (node (node (lf 963870386419859607) (lf 3187075) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 11215908654132681343016) (lf 138554169589866) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 118210990497987) (lf 53332690051153)) (node (node (lf 87971467575444) (lf 3244349) (lf 87971467575444) (lf 87971467575444)) (lf 66524279136309) (lf 15906480331) (lf 61030211084363)) (node (node (lf 55528357437477) (lf 139648178307096) (lf 55528357437477) (lf 55528357437477)) (lf 33539064504365) (lf 51132995624981) (lf 62129856929839))) (node (node (node (lf 29138736029715) (lf 68726725247036) (lf 29138736029715) (lf 29138736029715)) (node (lf 1053944579064422562) (lf 139651399532616) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5570601027) (lf 53332555767885)) (node (node (lf 119307280507017) (lf 3326221) (lf 119307280507017) (lf 119307280507017)) (lf 1080969475564880044) (lf 128107132035271) (lf 1153045214564909264)) (node (node (lf 10671579287) (lf 3162443) (lf 10671579287) (lf 10671579287)) (lf 66524279021593) (lf 4058707078566841499718) (lf 130857723322570)) (node (node (lf 810742502202319010) (lf 139649252048936) (lf 810742502202319010) (lf 810742502202319010)) (lf 35738356244535) (lf 52232641470487) (lf 1080995317913600174)))) (node (node (node (node (lf 1335443) (lf 141303419347177) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 117659958689846) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405487) (lf 136904298930391)) (node (node (lf 117110136316053) (lf 17114718431) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 123159932829786) (lf 3288719403) (lf 3288719403)) (lf 55531042054213) (lf 69825498701855)) (node (node (lf 10404224882845128286226) (lf 3178785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986916) (lf 12175328513094859710530) (lf 59380406452260)) (node (node (lf 123705863954585) (lf 3309923) (lf 123705863954585) (lf 123705863954585)) (lf 136901614182553) (lf 12396716465226540220488) (lf 68726792429645))) (node (node (node (lf 147339658756124) (lf 811091) (lf 147339658756124) (lf 147339658756124)) (node (lf 128105521225897) (lf 125356808634426) (lf 128105521225897) (lf 128105521225897)) (lf 9371806279240076607646) (lf 9150593986187843141784)) (node (node (lf 10256777031044749778962) (lf 141304224686273) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 1026932878649893058) (lf 140202833862863)) (node (node (lf 1946378261) (lf 3309867) (lf 1946378261) (lf 1946378261)) (lf 252231819058266134) (lf 5167996997) (lf 136905372803273)) (node (node (lf 3422871587) (lf 105563317338136) (lf 3422871587) (lf 3422871587)) (lf 270248416591036442) (lf 5839167571) (lf 139104396091565))) (node (node (node (lf 3422724115) (lf 16712016057) (lf 3422724115) (lf 3422724115)) (node (lf 129204361732267) (lf 136352327729216) (lf 129204361732267) (lf 129204361732267)) (lf 106115288670369) (lf 122060489179290)) (node (node (lf 13745439023113) (lf 3260675) (lf 13745439023113) (lf 13745439023113)) (node (lf 97318524526761) (lf 139654083887216) (lf 97318524526761) (lf 97318524526761)) (lf 117661167575234) (lf 53332622934096)) (node (node (lf 4228128799) (lf 3211583) (lf 4228128799) (lf 4228128799)) (lf 31339772715033) (lf 1062963875027697860) (lf 61030076801099)) (node (node (lf 10773348923201055662114) (lf 105564391079976) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 68723570860061) (lf 50583239802900) (lf 69826438324271))) (node (node (node (lf 46732801122323) (lf 2097405) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009387) (lf 125358553464916) (lf 4094009387) (lf 4094009387)) (lf 6644359235) (lf 68725987057693)) (node (node (lf 119307817394325) (lf 3260687) (lf 119307817394325) (lf 119307817394325)) (lf 3959857203) (lf 128107132035269) (lf 9445746397715736690848)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (lf 101717107974313) (lf 16040730831) (lf 130857655943338)) (node (node (lf 1368103) (lf 109963242962996) (lf 1368103) (lf 1368103)) (lf 35738356211759) (lf 51682885648406) (lf 62129856946257)))) (node (node (node (node (lf 1122313) (lf 141303419347121) (lf 1122313) (lf 1122313)) (node (lf 252227970163589128) (lf 1490998) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115691372703) (lf 136904298930389)) (node (node (lf 954862087250813074) (lf 1153061708313116862) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4228243499) (lf 131956025983066) (lf 4228243499) (lf 4228243499)) (lf 11953940565911115702338) (lf 69825364451407)) (node (node (lf 102814874558611) (lf 3293473) (lf 102814874558611) (lf 102814874558611)) (lf 270246767524872212) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 123708011454621) (lf 3162479) (lf 123708011454621) (lf 123708011454621)) (lf 9150418326558640242840) (lf 132505178595533) (lf 139104396091627))) (node (node (node (lf 13691617436) (lf 2089209) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123428) (lf 136351925076026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356162593) (lf 52233044189211)) (node (node (lf 118207768879251) (lf 141303956119745) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (lf 1630279) (lf 122610245099679)) (node (node (lf 4093911069) (lf 3277107) (lf 4093911069) (lf 4093911069)) (lf 12416639127) (lf 6241787981) (lf 1117024664621449416)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 12752216218) (lf 6107619411) (lf 9298240007368016167084))) (node (node (node (lf 5570224147) (lf 141303956054201) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 117661166649416) (lf 102816082649251) (lf 102816082649251)) (lf 1153027620231119024) (lf 53332555817037)) (node (node (lf 252215324504653832) (lf 3178761) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030849705) (lf 44535120453701) (lf 123710025179345)) (node (node (lf 6375596059) (lf 3195205) (lf 6375596059) (lf 6375596059)) (lf 35737953542169) (lf 6376005711) (lf 495455339820105770)) (node (node (lf 125905424130211) (lf 119858042454056) (lf 125905424130211) (lf 125905424130211)) (lf 68723839311917) (lf 119311307415701) (lf 132507192090831))) (node (node (node (lf 46732801187861) (lf 69826438225983) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315267629) (lf 136353669906516) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 105181121531399715726917660)) (node (node (lf 119309428072601) (lf 3195157) (lf 119309428072601) (lf 119309428072601)) (lf 3691405347) (lf 128107668971721) (lf 6778806307)) (node (node (lf 35736342749209) (lf 3342673) (lf 35736342749209) (lf 35736342749209)) (lf 136902151184567) (lf 14966972615) (lf 62129722712141)) (node (node (lf 30239724199971) (lf 123157382692916) (lf 30239724199971) (lf 30239724199971)) (lf 69823350956063) (lf 14564384967) (lf 62129789829168)))) (node (node (node (node (lf 145140367032329) (lf 132506789224625) (lf 145140367032329) (lf 145140367032329)) (node (lf 101716705222823) (lf 138550679928886) (lf 101716705222823) (lf 101716705222823)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 47830433718291) (lf 141304359002305) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (lf 117111747289283) (lf 105784551419033653416149022)) (node (node (lf 120407194820755) (lf 3309861) (lf 120407194820755) (lf 120407194820755)) (lf 101167217803412) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 1008911880453079196) (lf 3342703) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 34638710399003) (lf 123709085556937) (lf 130307900350669))) (node (node (node (lf 148439304618014) (lf 2089143) (lf 148439304618014) (lf 148439304618014)) (node (lf 8560118009301034107016) (lf 116561118134336) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064398032928) (lf 423388948615282762)) (node (node (lf 100615985488019) (lf 9482770506747171569856) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416605737) (lf 2064508) (lf 35737416605737) (lf 35737416605737)) (lf 1468216364308684866) (lf 9371954918371161129118)) (node (node (lf 6241624093) (lf 3277113) (lf 6241624093) (lf 6241624093)) (lf 1515577) (lf 7315628109) (lf 1117024664621220008)) (node (node (lf 29139809902627) (lf 128653061865496) (lf 29139809902627) (lf 29139809902627)) (lf 35738222026805) (lf 6107586579) (lf 9298240007367613317292))) (node (node (node (lf 10403094675) (lf 68726792364093) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 128656283091016) (lf 837765199746654370) (lf 837765199746654370)) (lf 1153027619828400288) (lf 68725718605909)) (node (node (lf 84122774184073) (lf 3195149) (lf 84122774184073) (lf 84122774184073)) (lf 132504104607917) (lf 40136872591368) (lf 141302345490593)) (node (node (lf 10805829787) (lf 3162439) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 7449731147) (lf 131407546245323)) (node (node (lf 99517413531813) (lf 128654135607336) (lf 99517413531813) (lf 99517413531813)) (lf 95507501207548606221221916) (lf 118761551593620) (lf 140203773485263))) (node (node (node (lf 86321931657363) (lf 69826371108926) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 123159664394326) (lf 11879686315) (lf 11879686315)) (lf 42336097181763) (lf 53332690034775)) (node (node (lf 7969822186296669536392) (lf 3211543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 92484965266054652776169490) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 53328528777241) (lf 3195229) (lf 53328528777241) (lf 53328528777241)) (lf 106115288703129) (lf 1712209) (lf 59930565189677)) (node (node (lf 100616656707747) (lf 131953475846196) (lf 100616656707747) (lf 100616656707747)) (lf 69823216705583) (lf 14967038103) (lf 132507192107241))))) (node (node (node (node (node (lf 548883) (lf 132507192074449) (lf 548883) (lf 548883)) (node (lf 100067236446375) (lf 105565330604086) (lf 100067236446375) (lf 100067236446375)) (lf 96114251527134608856825886) (lf 136903762043093)) (node (node (lf 117110136283283) (lf 141304358887647) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 55531042021443) (lf 69825498701911)) (node (node (lf 50029859659795) (lf 3195163) (lf 50029859659795) (lf 50029859659795)) (lf 29140480991253) (lf 50033081278531) (lf 59380406698052)) (node (node (lf 10625756967207516225564) (lf 3318163) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 106115288604825) (lf 62128917192781) (lf 62129722662957))) (node (node (node (lf 368669) (lf 9445818464107209818288) (lf 368669) (lf 368669)) (node (lf 128104984289445) (lf 117660227125306) (lf 128104984289445) (lf 128104984289445)) (lf 7084410014100092207262) (lf 9150593986187843240136)) (node (node (lf 47832446984211) (lf 141304224751841) (lf 47832446984211) (lf 47832446984211)) (node (lf 11745452199) (lf 138553498501216) (lf 11745452199) (lf 11745452199)) (lf 125908377215173) (lf 123710025162959)) (node (node (lf 981886983952621714) (lf 3195179) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307581975) (lf 1053955576194228418) (lf 136904835899593)) (node (node (lf 3422855203) (lf 98966247473176) (lf 3422855203) (lf 3422855203)) (lf 279256166205636650) (lf 1080978823360118984) (lf 132507057823949))) (node (node (node (lf 1204243) (lf 17249018073) (lf 1204243) (lf 1204243)) (node (lf 10994736874783114616866) (lf 1572928) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691323553) (lf 122610245001371)) (node (node (lf 963870386419851410) (lf 3195139) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 11216124826914795126824) (lf 139653681234026) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 118211393167559) (lf 53332690051105)) (node (node (lf 1302559) (lf 3277117) (lf 1302559) (lf 1302559)) (lf 35737953558569) (lf 14027432133) (lf 61030211084331)) (node (node (lf 55528894308389) (lf 98967321215016) (lf 55528894308389) (lf 55528894308389)) (lf 33539064504349) (lf 46734814781461) (lf 69826572574799))) (node (node (node (lf 46730922074131) (lf 68726725247036) (lf 46730922074131) (lf 46730922074131)) (node (lf 1417261) (lf 117661971955796) (lf 1417261) (lf 1417261)) (lf 6644342851) (lf 68725987057749)) (node (node (lf 119309428007063) (lf 3162383) (lf 119309428007063) (lf 119309428007063)) (lf 1080969475564880040) (lf 128107668906183) (lf 1013431976446263456)) (node (node (lf 12819095707) (lf 3195211) (lf 12819095707) (lf 12819095707)) (lf 94298575369917379513745432) (lf 14027448523) (lf 130857723322538)) (node (node (lf 1026915284316102818) (lf 100067638165556) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356244527) (lf 47834326425623) (lf 1144046262788145326)))) (node (node (node (node (lf 1597587) (lf 132507057856721) (lf 1597587) (lf 1597587)) (node (lf 2066251531580122365960) (lf 119858981978166) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 106115691405471) (lf 123709622509721)) (node (node (lf 117110136348821) (lf 17114718399) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 125358956118106) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 52232909938767)) (node (node (lf 10404368998033204142098) (lf 3211553) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 270246767524986900) (lf 12175328519692063703115) (lf 130307766132933)) (node (node (lf 123708011454623) (lf 3342691) (lf 123708011454623) (lf 123708011454623)) (lf 7084382990303170461848) (lf 12396716473473078771788) (lf 68726792429613))) (node (node (node (lf 1417373) (lf 811059) (lf 1417373) (lf 1417373)) (node (lf 128104984289417) (lf 1523770) (lf 128104984289417) (lf 128104984289417)) (lf 1581121) (lf 9150593986187708924056)) (node (node (lf 10256777044239291965458) (lf 141304224555201) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 16040452263) (lf 131956697071716) (lf 16040452263) (lf 16040452263)) (lf 1026937276696404162) (lf 140202833862815)) (node (node (lf 4093878299) (lf 3178801) (lf 4093878299) (lf 4093878299)) (lf 279253966913847318) (lf 6241755211) (lf 136905372803241)) (node (node (lf 6644097059) (lf 109961363914776) (lf 6644097059) (lf 6644097059)) (lf 279255615845777434) (lf 6107603027) (lf 139104127590605))) (node (node (node (lf 5570207763) (lf 16711884985) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 138551351017536) (lf 102815948431523) (lf 102815948431523)) (lf 141300197695649) (lf 14698496154)) (node (node (lf 18143619768329) (lf 3293443) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783085) (lf 138555109113976) (lf 106114751783085) (lf 106114751783085)) (lf 117661570236615) (lf 53332622934048)) (node (node (lf 6375612447) (lf 3277119) (lf 6375612447) (lf 6375612447)) (lf 66524279136297) (lf 1695823) (lf 61030076801067)) (node (node (lf 10773348927599370608674) (lf 109962437656616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 35738221977645) (lf 46734747664404) (lf 13503521126143666798638))) (node (node (node (lf 29139004497941) (lf 2072812) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234859) (lf 1736788) (lf 7315234859) (lf 7315234859)) (lf 6644392003) (lf 68725718556749)) (node (node (lf 101715094446217) (lf 3293455) (lf 101715094446217) (lf 101715094446217)) (lf 3557187619) (lf 128107668906181) (lf 1153045214162190496)) (node (node (lf 14966841503) (lf 3211601) (lf 14966841503) (lf 14966841503)) (lf 101717107974297) (lf 13893198023) (lf 1941613)) (node (node (lf 25841275035683) (lf 116560312827956) (lf 25841275035683) (lf 25841275035683)) (lf 35738356211743) (lf 47834259308566) (lf 62129856946225)))) (node (node (node (node (lf 40134926082057) (lf 132507057660081) (lf 40134926082057) (lf 40134926082057)) (node (lf 252227970163572744) (lf 128655075131446) (lf 252227970163572744) (lf 252227970163572744)) (lf 140200686117047) (lf 123709622493337)) (node (node (lf 954862087519248530) (lf 141304359002361) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7449468971) (lf 136354072559706) (lf 7449468971) (lf 7449468971)) (lf 112713432342723) (lf 69825364451359)) (node (node (lf 120407060603027) (lf 3178789) (lf 120407060603027) (lf 120407060603027)) (lf 101716973625493) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 123708011454617) (lf 3211631) (lf 123708011454617) (lf 123708011454617)) (lf 9150449853405433495704) (lf 123709085573321) (lf 132507057873101))) (node (node (node (lf 385055) (lf 2040023) (lf 385055) (lf 385055)) (node (lf 8560081976655523119240) (lf 138550948364346) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738221944865) (lf 51133398278219)) (node (node (lf 100615985504407) (lf 141303419248833) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737416622121) (lf 1917034) (lf 35737416622121) (lf 35737416622121)) (lf 47833655337027) (lf 140202699612367)) (node (node (lf 6241394717) (lf 3309875) (lf 6241394717) (lf 6241394717)) (lf 105015642742935) (lf 7315529805) (lf 1117024664621449384)) (node (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (lf 104466155389082) (lf 5839151171) (lf 8855504637150434525356))) (node (node (node (lf 5570256915) (lf 136904835801273) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 123158724870216) (lf 129204361715875) (lf 129204361715875)) (lf 1153027620231119008) (lf 68725987057755)) (node (node (lf 252219172996694024) (lf 3211529) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607919) (lf 44535120453641) (lf 141302345490649)) (node (node (lf 4228112407) (lf 3227973) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 7449747535) (lf 495455339819909162)) (node (node (lf 99517413499043) (lf 123156577386536) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311901) (lf 14497259716) (lf 132507192090799))) (node (node (node (lf 10182836931263069331474) (lf 8523726942) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4094009381) (lf 138552693194836) (lf 4094009381) (lf 4094009381)) (lf 13624729795) (lf 105181121517887267174711324)) (node (node (lf 6789122479188201341064) (lf 3227925) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 53328528793625) (lf 3195219) (lf 53328528793625) (lf 53328528793625)) (lf 101717107875993) (lf 16040714439) (lf 62129722712109)) (node (node (lf 1324083581899038754) (lf 125356405981236) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 34638576148527) (lf 14564384919) (lf 508967238280806448)))) (node (node (node (node (lf 110512261243017) (lf 141303419117745) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289447) (lf 139650191573046) (lf 128104984289447) (lf 128104984289447)) (lf 105015911309471) (lf 136904298930377)) (node (node (lf 30238650343447) (lf 141304358904033) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702699) (lf 1835104) (lf 11879702699) (lf 11879702699)) (lf 125907840311491) (lf 123710025195735)) (node (node (lf 120409073901723) (lf 3211559) (lf 120409073901723) (lf 120409073901723)) (lf 12148048020) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 1008911880453079192) (lf 3252619) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 33539064487979) (lf 132505178579145) (lf 130307900350637))) (node (node (node (lf 1433759) (lf 1761463) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (lf 292766964886405152) (lf 423388948615282714)) (node (node (lf 118209782145171) (lf 9482770504547611443392) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695672361) (lf 2080894) (lf 62125695672361) (lf 62125695672361)) (lf 1468220762757857351) (lf 9371954918370892693662)) (node (node (lf 10805813403) (lf 3309881) (lf 10805813403) (lf 10805813403)) (lf 35737953558581) (lf 3984911095072614334532) (lf 9150666052578913616040)) (node (node (lf 55528088969251) (lf 131951596797976) (lf 55528088969251) (lf 55528088969251)) (lf 35738222026797) (lf 102157552558725185994768402) (lf 1957999))) (node (node (node (lf 10403111059) (lf 8389492828) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 131954818023496) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1597507) (lf 51133398294557)) (node (node (lf 119307280507029) (lf 3244301) (lf 119307280507029) (lf 119307280507029)) (lf 132504104607913) (lf 43985364631560) (lf 141302345441489)) (node (node (lf 10805829783) (lf 3211591) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 6375989319) (lf 131407546245291)) (node (node (lf 125905692598437) (lf 131952670539816) (lf 125905692598437) (lf 125905692598437)) (lf 95509714830349899919622172) (lf 14295793812) (lf 140203773485231))) (node (node (node (lf 99516071190675) (lf 69826371108926) (lf 99516071190675) (lf 99516071190675)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 46734143692867) (lf 53332690034767)) (node (node (lf 7969822190145161576584) (lf 3227927) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 53330676293661) (lf 3277149) (lf 53330676293661) (lf 53330676293661)) (lf 136902151184565) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 100617059377319) (lf 136351522422836) (lf 100617059377319) (lf 100617059377319)) (lf 69823216705567) (lf 14430036119) (lf 141303419363565))))) (node (node (node (node (node (lf 548899) (lf 132507192074417) (lf 548899) (lf 548899)) (node (lf 100067236438178) (lf 109963377180726) (lf 100067236438178) (lf 100067236438178)) (lf 96114251522628260181950494) (lf 119311441764505)) (node (node (lf 99516339658901) (lf 141304358887615) (lf 99516339658901) (lf 99516339658901)) (node (lf 1062946280693907620) (lf 138552827412566) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 46734412161093) (lf 53332690001951)) (node (node (lf 50031738740763) (lf 3244315) (lf 50031738740763) (lf 50031738740763)) (lf 33538930286629) (lf 58829979607107) (lf 59380406698020)) (node (node (lf 106113677910173) (lf 3342687) (lf 106113677910173) (lf 106113677910173)) (lf 136902151184553) (lf 62128917192777) (lf 68727060930637))) (node (node (node (lf 630813) (lf 9445818464106941382832) (lf 630813) (lf 630813)) (node (lf 128105521160357) (lf 119859250413626) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588751483038) (lf 9150593986187843240088)) (node (node (lf 47832447049751) (lf 141304224751809) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (lf 125908377247941) (lf 140202833862871)) (node (node (lf 1286173) (lf 3244331) (lf 1286173) (lf 1286173)) (lf 279253966913945638) (lf 1053962173398221003) (lf 136904835899561)) (node (node (lf 6644080675) (lf 100065759117336) (lf 6644080675) (lf 6644080675)) (lf 279256166205636634) (lf 1080987069898670284) (lf 132507057823917))) (node (node (node (lf 1543675923) (lf 17249018041) (lf 1543675923) (lf 1543675923)) (node (lf 96218878664867) (lf 128655746220096) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744817) (lf 14899962058)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (node (lf 11216124835161333678124) (lf 136355548954736) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 118211393151171) (lf 53332689952801)) (node (node (lf 2214846491) (lf 3309885) (lf 2214846491) (lf 2214846491)) (lf 35737953558553) (lf 15906513101) (lf 59930565173323)) (node (node (lf 55528894341157) (lf 100066832859176) (lf 55528894341157) (lf 55528894341157)) (lf 68723570860085) (lf 51132995510293) (lf 69826572574767))) (node (node (node (lf 29139004465171) (lf 17181941996) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703019) (lf 119860995244116) (lf 3288703019) (lf 3288703019)) (lf 5033746499) (lf 53332555767837)) (node (node (lf 88520954912905) (lf 3211535) (lf 88520954912905) (lf 88520954912905)) (lf 1080969475564863656) (lf 128106595147913) (lf 1153045214564909216)) (node (node (lf 14966579355) (lf 3244363) (lf 14966579355) (lf 14966579355)) (lf 94300641436780481776779288) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 1026919682362613922) (lf 102266661453876) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738356244511) (lf 52232641372183) (lf 1144045712696787118)))) (node (node (node (node (lf 1597603) (lf 132507057856689) (lf 1597603) (lf 1597603)) (node (lf 252227970163589156) (lf 123157516910646) (lf 252227970163589156) (lf 252227970163589156)) (lf 140200686117051) (lf 119311441666201)) (node (node (lf 810733705035423890) (lf 17114587327) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228259887) (lf 1785946) (lf 4228259887) (lf 4228259887)) (lf 11953868503918762827842) (lf 69825364451415)) (node (node (lf 102815008792731) (lf 3244321) (lf 102815008792731) (lf 102815008792731)) (lf 252230719546621972) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 106113677893785) (lf 3309933) (lf 106113677893785) (lf 106113677893785)) (lf 9150449853405433594024) (lf 114912858317001) (lf 110016382146554406048989228))) (node (node (node (lf 1679517) (lf 679987) (lf 1679517) (lf 1679517)) (node (lf 128105521160329) (lf 128655343566906) (lf 128105521160329) (lf 128105521160329)) (lf 35738356260913) (lf 1794139)) (node (node (lf 87421443301523) (lf 141303956250849) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (lf 1026937276964839618) (lf 122610245099727)) (node (node (lf 6241361947) (lf 3211569) (lf 6241361947) (lf 6241361947)) (lf 12819308727) (lf 7315497035) (lf 132506789159081)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 105015911211163) (lf 5704933443) (lf 139104127590573))) (node (node (node (lf 1812127763) (lf 141303956185305) (lf 1812127763) (lf 1812127763)) (node (lf 129204227498147) (lf 139650862661696) (lf 129204227498147) (lf 129204227498147)) (lf 141300197630113) (lf 122060489179290)) (node (node (lf 18143619751945) (lf 3326211) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030849709) (lf 139654620758136) (lf 132503030849709) (lf 132503030849709)) (lf 117661570228418) (lf 53332622835744)) (node (node (lf 2080595991) (lf 3350935) (lf 2080595991) (lf 2080595991)) (lf 66524279136281) (lf 5436465227) (lf 58830516477995)) (node (node (lf 95119098552483) (lf 116559507521576) (lf 95119098552483) (lf 95119098552483)) (lf 35738221977629) (lf 414377900465750036) (lf 13503584176538449985582))) (node (node (node (lf 46731190542357) (lf 17181941996) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 128657088397396) (lf 3288703013) (lf 3288703013)) (lf 3615931174303144902723) (lf 68725718556701)) (node (node (lf 119309428007061) (lf 3326223) (lf 119309428007061) (lf 119309428007061)) (lf 3557187603) (lf 119310502109321) (lf 7181475939)) (node (node (lf 8191210140627843104918) (lf 3244369) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719529) (lf 14966972619) (lf 62129722712165)) (node (node (lf 30239321546787) (lf 117659824472116) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956087) (lf 51682885550102) (lf 62129856716849)))) (node (node (node (node (lf 145138219417609) (lf 141303419314385) (lf 145138219417609) (lf 145138219417609)) (node (lf 97318121824421) (lf 131953610063926) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117039) (lf 136903762026697)) (node (node (lf 1237015) (lf 141304359002353) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 117111478853827) (lf 69825364418639)) (node (node (lf 120409073885339) (lf 3195173) (lf 120409073885339) (lf 120409073885339)) (lf 12349513892) (lf 129206375243971) (lf 129757943210148)) (node (node (lf 864779649745649816) (lf 3285391) (lf 864779649745649816) (lf 864779649745649816)) (lf 1531963) (lf 132505178595529) (lf 132507057873069))) (node (node (node (lf 647199) (lf 2039991) (lf 647199) (lf 647199)) (node (lf 8560118005452542083208) (lf 139650460008506) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064666533936) (lf 51133398278171)) (node (node (lf 118208171548823) (lf 9482770506747171700960) (lf 118208171548823) (lf 118208171548823)) (node (lf 62125695688745) (lf 1966192) (lf 62125695688745) (lf 62125695688745)) (lf 47834058006599) (lf 140202699612319)) (node (node (lf 4093878293) (lf 3211577) (lf 4093878293) (lf 4093878293)) (lf 12819292327) (lf 6241755205) (lf 1080992018976014504)) (node (node (lf 93469629776035) (lf 125354526933016) (lf 93469629776035) (lf 93469629776035)) (lf 12550750362) (lf 5839151123) (lf 9298240007368015970476))) (node (node (node (lf 3025491222364862709779) (lf 1153058409375531192) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 129205167055019) (lf 125357748158536) (lf 129205167055019) (lf 129205167055019)) (lf 1153027620231053472) (lf 53332555816989)) (node (node (lf 252219172996677640) (lf 3227913) (lf 252219172996677640) (lf 252219172996677640)) (lf 106114751766697) (lf 44535120437257) (lf 123710025179297)) (node (node (lf 6375596055) (lf 3293509) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 5302214727) (lf 486447590205374506)) (node (node (lf 125905692565667) (lf 125355600674856) (lf 125905692565667) (lf 125905692565667)) (lf 68723570810925) (lf 118761551593620) (lf 140203907735759))) (node (node (node (lf 10182981046451145187346) (lf 8523726910) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7315234853) (lf 139652204838996) (lf 7315234853) (lf 7315234853)) (lf 111063963566275) (lf 105181121531399715324264476)) (node (node (lf 7969714099905612644488) (lf 3277077) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 53330676293663) (lf 3277139) (lf 53330676293663) (lf 53330676293663)) (lf 136901614297257) (lf 16040845519) (lf 68726792478821)) (node (node (lf 1324087980348203042) (lf 1474612) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 34638576148511) (lf 14967038151) (lf 62129789599792)))) (node (node (node (node (lf 11275534473) (lf 9445818464107210014928) (lf 11275534473) (lf 11275534473)) (node (lf 101716168335497) (lf 105565599039546) (lf 101716168335497) (lf 101716168335497)) (lf 140200551866551) (lf 123709622395033)) (node (node (lf 47830836387863) (lf 141304358904001) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702695) (lf 128657893703776) (lf 11879702695) (lf 11879702695)) (lf 125908377182403) (lf 123710025195727)) (node (node (lf 120409073868947) (lf 3227943) (lf 120409073868947) (lf 120409073868947)) (lf 101167217803412) (lf 129207314800843) (lf 136905372803301)) (node (node (lf 1335331) (lf 3187075) (lf 1335331) (lf 1335331)) (lf 33539064487963) (lf 132506252353741) (lf 139104127639757))) (node (node (node (lf 1695903) (lf 139654621479094) (lf 1695903) (lf 1695903)) (node (lf 58827831894059) (lf 119859653066816) (lf 58827831894059) (lf 58827831894059)) (lf 106115691389105) (lf 423388948615217178)) (node (node (lf 819742003801809042) (lf 9482761497348356702400) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (lf 1468220762757849154) (lf 9371950412022486253726)) (node (node (lf 10537361557) (lf 3178813) (lf 10537361557) (lf 10537361557)) (lf 31339772813353) (lf 14027432139) (lf 1925227)) (node (node (lf 55528894275619) (lf 136349643374616) (lf 55528894275619) (lf 55528894275619)) (lf 35738222026781) (lf 1744981) (lf 69826572574827))) (node (node (node (lf 84672462880915) (lf 8389492796) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 136352864600136) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 4765294659) (lf 68725718605901)) (node (node (lf 88520954929289) (lf 3260685) (lf 88520954929289) (lf 88520954929289)) (lf 864788446912544936) (lf 43985364615176) (lf 123709622460577)) (node (node (lf 12819112095) (lf 3227975) (lf 12819112095) (lf 12819112095)) (lf 66524816023593) (lf 7449731143) (lf 130307900137643)) (node (node (lf 125906229469349) (lf 136350717116456) (lf 125906229469349) (lf 125906229469349)) (lf 95509714816837451367415836) (lf 118761551593620) (lf 1144046262788374734))) (node (node (node (lf 117108257235091) (lf 17249067247) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218155) (lf 1753174) (lf 15906218155) (lf 15906218155)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 7969822190145161560200) (lf 3277079) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638579221) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 53330676293657) (lf 3342685) (lf 53330676293657) (lf 53330676293657)) (lf 101716973658265) (lf 62128917192783) (lf 68726792478765)) (node (node (lf 100617059360931) (lf 138550545711156) (lf 100617059360931) (lf 100617059360931)) (lf 69823216672815) (lf 999917878962077846) (lf 132507192107217))))) (node (node (node (node (node (lf 141841429446674) (lf 132507191877809) (lf 141841429446674) (lf 141841429446674)) (node (lf 1384489) (lf 116560447045686) (lf 1384489) (lf 1384489)) (lf 106115691405495) (lf 123709622509769)) (node (node (lf 117108525703317) (lf 141304358756543) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 139652339056726) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 69825498701903)) (node (node (lf 50031738707987) (lf 3277083) (lf 50031738707987) (lf 50031738707987)) (lf 33538661720085) (lf 12175256455500821782594) (lf 55531914428452)) (node (node (lf 106113677910169) (lf 3195235) (lf 106113677910169) (lf 106113677910169)) (lf 136902151184537) (lf 12396644407632502292552) (lf 68727060930605))) (node (node (node (lf 630829) (lf 9445818463007429755056) (lf 630829) (lf 630829)) (node (lf 101716705222793) (lf 123157785346106) (lf 101716705222793) (lf 101716705222793)) (lf 9371810785588483047582) (lf 9150562459341049888920)) (node (node (lf 10256632915856673923090) (lf 141304224686305) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 16040452267) (lf 1867876) (lf 16040452267) (lf 16040452267)) (lf 954875284611965122) (lf 123710025162911)) (node (node (lf 2214830107) (lf 3260715) (lf 2214830107) (lf 2214830107)) (lf 279253966913945622) (lf 1679437) (lf 128108474212521)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 279256166205571098) (lf 1080987069898653896) (lf 139104396091597))) (node (node (node (lf 1812111379) (lf 16712016089) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 131954281152576) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744801) (lf 14899962010)) (node (node (lf 18143619768341) (lf 3227907) (lf 18143619768341) (lf 18143619768341)) (node (lf 11216124835161333661736) (lf 138554572243056) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 113263121064130) (lf 53332555735073)) (node (node (lf 2214846487) (lf 3162431) (lf 2214846487) (lf 2214846487)) (lf 66524816023607) (lf 15906480325) (lf 59930565173291)) (node (node (lf 10773132750418941878306) (lf 102265856147496) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 68723570860077) (lf 50583239802948) (lf 69826438324303))) (node (node (node (lf 46731190509587) (lf 17181941996) (lf 46731190509587) (lf 46731190509587)) (node (lf 3020251173) (lf 123159530176596) (lf 3020251173) (lf 3020251173)) (lf 5570617411) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 3244303) (lf 101715631349909) (lf 101715631349909)) (lf 3691421747) (lf 119311039013061) (lf 1153045214564843680)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (lf 106115288719541) (lf 14966989007) (lf 129758144315562)) (node (node (lf 1026919682631049378) (lf 105565196386356) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823350956091) (lf 51682885648454) (lf 1974385)))) (node (node (node (node (lf 13020446866) (lf 141303419347153) (lf 13020446866) (lf 13020446866)) (node (lf 252224121671548936) (lf 125356540198966) (lf 252224121671548936) (lf 252224121671548936)) (lf 106115691372719) (lf 123709622493385)) (node (node (lf 954848893111279762) (lf 140203773386943) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449485359) (lf 128657491050586) (lf 7449485359) (lf 7449485359)) (lf 11953940561512800755778) (lf 52232909938719)) (node (node (lf 120407194837147) (lf 3277089) (lf 120407194837147) (lf 120407194837147)) (lf 270245118056103956) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 123705863938201) (lf 3342701) (lf 123705863938201) (lf 123705863938201)) (lf 9150449853405433594008) (lf 123709085573325) (lf 132507057873125))) (node (node (node (lf 1679533) (lf 6577340466) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 131953878499386) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260897) (lf 52233044189259)) (node (node (lf 100615582834835) (lf 141303956250817) (lf 100615582834835) (lf 100615582834835)) (node (lf 8781505959783715651750) (lf 138553766936676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1026937276964864197) (lf 140202699612375)) (node (node (lf 2214830101) (lf 3309873) (lf 2214830101) (lf 2214830101)) (lf 12416639143) (lf 5436448837) (lf 136904835670185)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 12752216234) (lf 5704933395) (lf 9298240007368016167116))) (node (node (node (lf 3422740499) (lf 141303956185273) (lf 3422740499) (lf 3422740499)) (node (lf 129205167038635) (lf 116561655005256) (lf 129205167038635) (lf 129205167038635)) (lf 869299194036617376) (lf 53332555817045)) (node (node (lf 252219172996694036) (lf 3350935) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 106114751783081) (lf 139654889193596) (lf 106114751783081) (lf 106114751783081)) (lf 1646665) (lf 53332488618016)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (lf 35737953542185) (lf 5436465223) (lf 495455339820105802)) (node (node (lf 99517145063587) (lf 117659019165736) (lf 99517145063587) (lf 99517145063587)) (lf 68723839311925) (lf 50583239688212) (lf 140203907735787))) (node (node (node (lf 46732801155093) (lf 2089087) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094042157) (lf 131955623329876) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 105180088500219139439820828)) (node (node (lf 101715631349897) (lf 3178773) (lf 101715631349897) (lf 101715631349897)) (lf 3959873587) (lf 128106595131529) (lf 6778806339)) (node (node (lf 1318945) (lf 3293521) (lf 1318945) (lf 1318945)) (lf 106115288719513) (lf 16040714443) (lf 68727060930667)) (node (node (lf 30239724216359) (lf 119858847760436) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956079) (lf 14967054551) (lf 62129789829200)))) (node (node (node (node (lf 145140366901257) (lf 141303419314353) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402149) (lf 136351656640566) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117023) (lf 119311307448473)) (node (node (lf 30238247673875) (lf 141304359002337) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 102815008776339) (lf 3227941) (lf 102815008776339) (lf 102815008776339)) (lf 12349513876) (lf 129207314784459) (lf 127558718357668)) (node (node (lf 1008894837821505688) (lf 3309935) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638710399019) (lf 132506252353743) (lf 139104127639781))) (node (node (node (lf 647215) (lf 2089175) (lf 647215) (lf 647215)) (node (lf 8560118009301034123400) (lf 109964048269376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533920) (lf 52232909905947)) (node (node (lf 118209782161559) (lf 9482770506747171700928) (lf 118209782161559) (lf 118209782161559)) (node (lf 62126769446959) (lf 2031736) (lf 62126769446959) (lf 62126769446959)) (lf 47834057990211) (lf 8265145767599913156766)) (node (node (lf 6241361941) (lf 3227961) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 7315497029) (lf 1117020815994978472)) (node (node (lf 1351717) (lf 1245208) (lf 1351717) (lf 1351717)) (lf 104466155389082) (lf 6107586627) (lf 9298226494919463764140))) (node (node (node (lf 10134659219) (lf 2072701) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 1638472) (lf 129205167022243) (lf 129205167022243)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 88520954929301) (lf 3178765) (lf 88520954929301) (lf 88520954929301)) (lf 132503030833321) (lf 43985364631620) (lf 123710025113761)) (node (node (lf 6375858207) (lf 3342661) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 6375989323) (lf 495454789460115498)) (node (node (lf 125906229436579) (lf 1376296) (lf 125906229436579) (lf 125906229436579)) (lf 68723570810909) (lf 14497259668) (lf 140203907735727))) (node (node (node (lf 10182981059645553156114) (lf 8523595838) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 7315365933) (lf 119861129461846) (lf 7315365933) (lf 7315365933)) (lf 1613893) (lf 1826911)) (node (node (lf 7969822190145161576596) (lf 3162391) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 8560226109437932765320) (lf 13060772240729089523746)) (node (node (lf 35736342732825) (lf 3178845) (lf 35736342732825) (lf 35736342732825)) (lf 106115288703145) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 96218610196643) (lf 128654940913716) (lf 96218610196643) (lf 96218610196643)) (lf 69823216705591) (lf 122609976533143) (lf 62129655382064)))) (node (node (node (node (lf 13423018121) (lf 9445818464107210014896) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160359) (lf 109963645616186) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866543) (lf 136904298930329)) (node (node (lf 47832447000599) (lf 141304358772929) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 117111747322053) (lf 140202833862875)) (node (node (lf 837756402579759250) (lf 3309863) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 129207314768067) (lf 132506789388489)) (node (node (lf 2617548835) (lf 3219847) (lf 2617548835) (lf 2617548835)) (lf 33539064422427) (lf 132506252353737) (lf 139104127639725))) (node (node (node (lf 1695919) (lf 2039929) (lf 1695919) (lf 1695919)) (node (lf 58827831861283) (lf 123158187999296) (lf 58827831861283) (lf 58827831861283)) (lf 106115691389089) (lf 414381199000682522)) (node (node (lf 963857191877664914) (lf 3162371) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 62126769446953) (lf 136355146301546) (lf 62126769446953) (lf 62126769446953)) (lf 113812943986883) (lf 1843297)) (node (node (lf 10805813397) (lf 3195197) (lf 10805813397) (lf 10805813397)) (lf 31339772813337) (lf 13758980293) (lf 61030211084387)) (node (node (lf 29140078370853) (lf 138548666662936) (lf 29140078370853) (lf 29140078370853)) (lf 68723839311931) (lf 51132995625029) (lf 62129856929871))) (node (node (node (lf 1220629) (lf 8389361724) (lf 1220629) (lf 1220629)) (node (lf 1053944578930204834) (lf 138551887888456) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 5033730115) (lf 68725718605853)) (node (node (lf 119307817394327) (lf 3293453) (lf 119307817394327) (lf 119307817394327)) (lf 1080961229026328744) (lf 128106595147973) (lf 141302345441441)) (node (node (lf 14966595743) (lf 3342663) (lf 14966595743) (lf 14966595743)) (lf 66524816023577) (lf 7449862223) (lf 131407411765419)) (node (node (lf 125906229502117) (lf 138549740404776) (lf 125906229502117) (lf 125906229502117)) (lf 1564735) (lf 1761367) (lf 1144046262788374702))) (node (node (node (lf 99516339626131) (lf 17249067231) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879686309) (lf 128657222615126) (lf 11879686309) (lf 11879686309)) (lf 46734412128323) (lf 53332690034719)) (node (node (lf 1269787) (lf 3326231) (lf 1269787) (lf 1269787)) (lf 33538661834789) (lf 1663051) (lf 55531981545509)) (node (node (lf 10625612834976808796184) (lf 3211615) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 136901614280873) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 95668787273890) (lf 139650057355316) (lf 95668787273890) (lf 95668787273890)) (lf 69823216672799) (lf 123709622509781) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2992678c6dd104d33be40f8545104933b6333885a99d7064422a48c39186001a4aac98312a933a63298bca918b0b0401488c51259339e014848d11b6254e4cd895299cb00a446c899f125a0b04671c28d05160c92670c255075d337e4b58951933e254266ec72f0c42215266dc76d14d9336602c813d0125335e0d881e699ab006c0794cd382de113a668c5530fed333e0d983ae999b194c42d4ccb813e26b257fcaff0071332612b83ae998f33042274cc5892e1c4a661c1dd062933060ac813b032d32fe23b857909e932f628d8474997716c45324cb99166167c4124cb789421c4a5c1c095066d1ec63d28b828f5f1ebc01787b0996b00e4471892a92b326744ac4cb38e0a1c24377848c99630bbc1fb83a4995f2bdc43a8cad87ce280a655c02d00561eca63ac66918ea217a654c3ff194f1a5c43b4ca5854e096a651c54f0bcd328651683bf1489327e2a285a0993b0bbc64dc3e10649326626886c8992f074438a4c958082324e0b1864699230b443eb8824991f16ac6134c8d8e3a1c6a645c4170081322617482e71401321e30185d6990b10540204c838dda2aca471c99d11c532063258a8c98ff11c42914991933a264263ec039014e23a44ca88fc98f70ba41844c798f061c1263bc2bf0fed31d609886ca98e72f5443a4c7183ba08ba637c383089d31b61ef887498d71eec43a4c6989aa084a633c71f1701319633e887298c70f9c43a4c618eda305a62fc2e90615317638f882691cf239c01c4ae9800e07bc5744c5b8f76208a62cc3f710ed315e24a873098ab16c46154c538ed61c52628c3c510bd313e4448760989b025402e4c4b8efe216a624c2e70611311e02f8c3e988b020c18d4c43885e1b2a620c38d01120e4a61fc4770bb130f63f1876098771dac3814b49969200e261cc06f061930de2c286c8986b070c1844c3387720e92071c0ed01c60172618c17d0d9530be1ef8876985b070c1884c2b813e17a2614c2bf0fe1309e24485c6984b1eec4104c238b52171a610c585183f19e43644c1d8b52172260dc5a9105d30663de8872982f1bb43824c15912a2192609c7bd18231a0c4394c0f8b0a1fba606c5850fed302e2438702981316cc45f4c078cee1912602c3e1064d300e331885a9803229c4364bff8ed621aa5fec5ad0b5e2c125fdc6ed0eee122c3814bf98eea21725fbc2ef105d2fd63768bf38eda1c0a5f8c0071236230e4cf88c297df05ec586cb0d00712fb625885ea97d709cc136843a97d30b9c1934be78eae1d44296850697cb1dd45794be382ea0fac21c4be180d60c2a5aec06f16b92f7e1dc843697bb0d4c17483b90611235e46b802897b719dc3734bd98b522f425ebc4890e0523061ef83ae917f230445f4bd587be11525e9c77510b52f4603785c8979f0f3c42f4bcd80de0c2a5e5c76f10b52f2601c87cb11d6260c4cb45058a0a14045824961933a25825e3c4710a7e12b25e2c8a910d12dce2ce8b72978715142a1871297830d545dfc01301a92ef62b7856310492eee3ea859510492ee61c1819301f52ede30e86e8976b1a8c3704bb385b611425d8c2ab046d2ebe4138bad854220725d5c1f704692ea63b58712974f19e43654ba5894617725d1c3f716f92e861f688748fe71dac3f94b9f8d062e761f6887697370afc1094b9980721004474899512952e5e0ee87210e2924fe4cf893e972b0774390878f0e292dde2a88b76969f0ddc5a74b93859e113a4c2c37705b6113a476c985119f00e446788ec97230f141d24b8f8b0a1b325c6c5b10cf218ea5c5c82d0b952e26173830c970f19dc43b4b85823a0eda5c1c7a300612e06251871296e71e8c41347a78f4e2dca5bfc41d07612df6341887696f70aa40204b798d0e1b345bbc55310e52dd633b887296e71ea40184b71893e174a480c99d12012dbe0b5842696db21dc2af887496d700e408588e51207267c4814b698a1a11d25b3c5e70aba21ca5b2c7c310e52d8e16d845696c31f542cb882296bf12940184b5d8b52172a5adc3bf10bd2d66356851d0c992d5e24c85d296ab1eb40184b53881a0ec25a8c67d10ed2d3e16d8458969b1f5c0204b4b8ca6217a48ec99b12392d26473895d93362572493c907132a249a5a3c2e9078a0c225a2c4890e0d2d0e2d5882e9683117c2948507091e2cfe4b0899d129d2cf638b87150a8e1e940184b3b8e2e1c542a384a69673095c3b44b378dda1db43a84b358dda1dd43a74b33855a0102598c0310a1e0102597c54104fa00c2596c5410c952cae210841f00812ca64d9806f13e12c9e02f85c8964b06dc38c4b2387622c860b58646963f04743234b1d88160ec258dc09f064d2c6635a8b178d660102581c007038a2c0a58ac54100612c4e15481b496231f6c587c7d900812c364728b0b8052231646288d8917f22fc0034b098a3e1d9a583c06900e22c160038b03805222fc4ce88d6960300e42c38aff91c626744b44afd8f3e1e740184afb8a3a2be6359864495ef0fdc43a4af58efe2bce1e7885c95e312245294aef897e2bb628c847495d7001c574c0391186267c4724ae791ca00e2572c4710ec12b8e1b980fa95c302242ec4adf83ba1c5a56ccad915a92b761a98a0295b32b5c56c81dd15b7280c1ae89c495b32b5c1a5834703ba272256bc339062a2b565698a0306a6278a569c341068e279a568c13d0061) (q (ReplayFast.packedGroup 6 0x3a2607f86469d0f122438449278216249c1214e8590ee3a0e1f38a429d032aac3de8aa89cff29143de8a469cfb1bb453f4e7b8fe21fbc15a8d9e9cf309343b14e778b5217a273ac3b91ce705d421b4e7185d20f0c737c071061523a6474882e9cdb004c1084e6b8ea214b43ab4e699206248c12183a9008e042a733c92315cd39963cd87189cc7004c26e47778dda1f243bb412785d20f9c1dc81269cc3070c63d4e5f83861c225b5c29316d5049e18583a5086a352421b8047024e0acc72ec07511e6239a72dc56d18fd396637785089caf1f2443a4e558f7a2bda729c6650cc22c2a728c3571c4f0ba471345c3861a20a42e187069c9f06e40df8bfc9c9b193c2d58bd09c9716b42d788be9c9319847184e4788d6231a722c0b701ed390e2dc88c69c83017c2eb4e3f88ba12f2301c6030ba5311e3838c47061938f637985b7105d38ee0bf86ce9c730ee41854e378c0a174a71ac869157138ce3288e318afe1b22717c16f08a938b638b8713050607825e1cbc30b4138ae1f388769c530afc21a4e27878238960df83089c47084c108819f03e9388633e8a9a9c3f0afc3fa4e1d957a161452c4e1b92c2235a70cca6d183229ba6dec64f17a236f270bcc591c2b20d45084e138c9e1722708c71d0e29383e41a8a089c1b0afc1a784349c170e1c42a4e0991e62412703c3f7064d38166158a149c072f145214e018f7a31926ffc49d08e937f63b98b0a8eef1c145738777161537ee1fd83f9161937e62d8882e9bef1bb44174df5818e1b2a6f9c877157537c61f38b7c9bdf041c5824ded91e6236a6f5c48f1bd3001c4ab4de788d2153c2e384d10a5e37626f2c0731bae23ba6f1c2e9105d36ee6dd81089bc3051c02681270211377e24184b89bbb1bc46e64ddb8aaa3766247894f1baf256425c4dd587f231f26e9c8fb11cd37460bf8dcf919a243a6e6c5550972001c4af4dcb8cc2372624585c69b8f19e45114dc593de19e44f64dc394ce299433c8a629b8319e454d4dbf921205fa6dec5ab0c9e1b243658b7711ba243c0bf81270c7536ee4818ae69b7323c40394db78d962de43308b0c9b6b36d41ae8353138536d64e4835713cd36ce6d9834b06ae278a6d9c9c3068227124cdc3b9133536be6d78db115121a3453c4db18cfa1a0c53b4daf954a2a1c33c8a969b5b0bbc1924dab84921d926d4caa10ca62a4a6d3c5670ae213ea6d2c3e1077e10d26d1caa1158a26f436586c902f236860b98d9f8b0615f45864d9d945a29141f083a49b37139c27588209b33022c18b4d97813e17b26cacd95138a0d844d24d95869a0d2c4d04d9388e2192a6c8ca130eea283a6c7c3610026084a6c6c15f032d362e3d88031094a1c626c4c2a7055606d26c3ca17146231645664d8584ae34743b14d839a3a1d826c0c5d70bb612543144d7f807e15b43b4898704b135f62b8856d08e935ee0b480c09af315c42664d69995a35a26bbc3e707ee280a656c87718b232b26b7cd6f1aeb2b0c3ba8ab09ae7316450a8c19142535c60b2811e9adf2b0c6b38ab09adb320c6b5c7750e0535a650e8b9d1401359e37687029ab7356c55e87751555359601d87e29ac715d43f18d6180761aea6afc80110121d826aecd5d138a0d144d04d5d86b60d0c4d24d5b8ede1dfc5544d59893a147c2ed8761130e192c3cc8ad09aaf0a8c0204d5585be0a046a9c2790ec5353623884991869352e016811e8bc7178c1944c358ec2261c3dc4979836225e24cfc1c3168d267628f85170952174a4cdc2e9069e30d24cac3e1068610d24c5c49d1313147c23a49878ec209f43b4498382fa0d6c21d497984f607824bac2e71a9925ce20383b0929b0a6c6a54029929a00a2003c94d000d23fe4a688fe8073260c01c48cb9306232a4b7c98312dd24464c1891091bb265446e48cd932a2332464c9951191231e4cd88c6926f266c49b49179336245a47dc99b11f523ce4cd88f291ab266c46a46f7933e1bda474c99f11d1258e4cf8978928f267c4b14923933e248a48ac99f122923c64cf88f0926726744a34921933a248247bc99d11ed1bde4c386f69263262c37b48eb93121bda2ddc9750b7523a64b985ba85f324c417c48e192660be201cc8eb0071237647480388053238401448db91b600a2466c8dd0051001e46680069197232c00348c99192001a463c8c7000d33761c48cdc99af09ec66b4d5186f60c526a7c377198531fe29f8c7e9a9b20ac17881c70e09352e13c82e09a9305f41a884369a8f006c07d4d458a3a19126a1c58d09e9350635686449a7f007c11b8d3d847206bc1024d3b8dce1b840c986269a7314743b04d378aea159c4124d35903e15a44134d33803613ea698c51d0aed34be19f8b1a9a5b006c07e4d2b8eba192a684c68d14c9239609d845291b334343e3803911ca267c46c8d090efa1dec0144d298f321d8429f87129a4f05941d84d258b62298a691c061019d34863e98d1f8fa2010268ec7930f2a00c268dc26f04da0c2268ccafd10cd345e12783ae9a2b04dc42f48e391c600e2689c27d04b534462bc86cc9a1f136c26e845d092134363348d0b87ae217a684c85d10b60f5c1ea86670051341e14c8297064934161ff8d038d1221da680c06b07ae0c2a67fc2b119a533f609b830a91bf00a44c188de99f71a3467cc5b10bcd33de414870299eb1dbc42e4cf38ca6) (ReplayFast.packedGroup 6 0x285c1fb8f48860f1a1c3448f4707f20c1a71dc6830d0e1a241748e3b14e629c4503835707ee2bdc0938a391ba60c9c68388a90002000c022805115ce29bc759c30d105e1ef40e186f69c7718b455b8f431c76082e1ab8eb3041538ee1ab86870d120fdc1fc83e71aee286445488e31dde285448485831c753a6e1748e0f1d363c2443b83fb07f20f9c76689df13ba27344e4835900de22a44ed8e7106161b241e08d9e9d9b21dc1f383f907f60d546d18a7314e228e472888a914de2f847664da386aa21dc1f383f907f63d345658a491152389c0628da29e9f06e41864f4d9d223d1a784cf0913ad3d2e3cb87189e133c245354be185d20f0c5f04f099e123d26316830780de0d54174830706193c26344868707f23c247a3c06f06aa0ba4728830d03723b1274dc9d71d363d165358edb156d3cfe11d87629db721dc1f383f907f639447a18db69d371a0c74d883b14c53a6e7078f3f0d0e1a2431682e91d360ee41a78435074a0acc57389031db53a6e341862d10762a0c105c3571d36082a79fcf3f0d063c1c7a1c3571ce13cfe3418f3f004e20ec54183571ddd3cfe1f383f90d061a1c344883b150a28ec45488e31e7e2a027a0cd9f1c753cfe6cf89091c753cf61e3885d04d60e8a79dc3fb07f22b9a79ccb770aba136a703c2ef1c0d383e70789f49e6f21dc1fc83fb10be216c3648e91078e14cc5864f3587460e9c17b810a9e672c240074f318c2e3bda797c53d0b413cb61df817d086d37562ae8dd499e7198c6794f2b9e422742707ce0f15353ca61d2863110ed3c9e32c8c509c1f383c71a8f21151936fe74886cb11c604bc6df4f25906a282a791cef91e43194c628414d829a01340854e0f9c1e2aea78fc1530292034a78ec1570d022b9a775c14f1dd53c6e023804b075220bc1488f009c1f383c54d4f1985d20f14628885d0a72389c78a812d07493c5e17483c518a2217429c8e271a023c5633788cd12f53b6629c866f12fa39440144e0f9c6a3b6470789d69d533aa46d94ea185d231ec1d1887504ea3a82707cf0f067a0d5c70788769e2706d401d82029e23103c0204e0f8d06383c7848a169e1f343443b86870d1231443338e2716162b9c43a82e9078a0a4c1d14ded9bda01d2786c2e9078a314468683a510ee199c3448eea9db33b644eb4e318cce38c26b6c73d1ad93c2e2f685e700a2029a47ec3e707f20fec17483c51e163144686885d18f60c2c333827500c223f458588cd11ae237c4398ae7120e24844c688d90f86042c3c683a9037a090a785c3c518a2343442e8c7b0cce09d47724ed99d6e3b62782c0751df701142da85e89dcb2c2c7828ae69db338d476c8efb06ae29c41aa83391dc93b9e0df830e9ab329c45568efd1ab2021c03e85d30ec6003c252824d00613b961fb8a17137a3c241f383f907f60f7c31682e9078a31d47728c5110ba21cc77386670ed61eec46c8b0b157e09ac3c583a9155a03fc0858d590c8e192c02187630ada003c0d98253066e02cc0204f098d063c1e41d8a829e0b1a1c7488b770cce3c0e6e886cc9e031d1c1214eb787ee3852691c5170b4123f61fc83f707f60ba434386830d862374573890711fa2c2c13583a902163adc6914eff89461c6a77ec5d714e13bee3168ef998a2199c68683f907f60ba41e28c7b1c4e3bac0dc8b0b11be0ea457389290d0e090c46c88729ddf0f9c1fc83fb1ddd3bde25185d29deb31ec7138ef383722c12778c5b5009a17a2777ce2716162b9c3438ee49ddb12742e94eeb85d2389c18588cd008e241c0854ee9800200142dd4ee592163b945734ee7920e240446e89090d0e3b965bb817f0d993b8e0a486ca9dc3237c49482429dbf238c628866b0cda389c46b4edd8e96090a76dc2e91ce20c2c034810a9db338d47678a9a96cf1a545b34ed78aba179a76ac8351349383e4198e0e9da70d5c17483c518a221747288c7b1ce20c2c29c81b900d2170446b88db118e20bc48089210de6042c768c24307513b3e3318c509d231a1c7484ec391c63b0c5734ecd9b3e1b22765c9f70f7a27e2764c06d01a93b1e4718ae71ca63ae42e485c70916120c46b806711853b164718ae71ca63b1475c85c89d8b01b40318ec391ae11fc4614ec1928e2b9a75fc6f10dde230a75ec6831ced3aee54f87bd15393ae62d685af11853ade02680aa9d6b06cc12c4dd587f63752759c30717b93a6e7138e7103720c1c74d83fb07f221c46db4eb187723522757c5a9150d3ab652683e114353aae47182b911ad3aa6341883b139d3a4e24485ca9b6f3a4c0bf8db684170ba4186806f00d2389c738887510ee1a243438ea51d32238c57388d1121224ac46b89031ca605fc08586cf075615fc2c181a7002e0b141054ea78912171c4148b449d4b0a3c14b820c9d430a4c58648eb905e172c23188ea860f21dc343868910ea39c40dc82e91d4206fc0dc81c305d219847298e4f11be2b9c41787c9052623ac23183a3060e172a750ce971d4216b42e38ea388c620ba750c8c9118e241c473810b05260eaa74fc0ff07493a764718ae711ae394c24585ce9d3739c443988750d121a1c1fc8e9991c6239c57388d71ca611fc4638e978b5e01a42e4447f8b5a11fc2e34e9585d20c2c0348dd3864e341c6e980a89d27242448588e31ca63a465bb86c89d1f20cc53e4e8d8fde161452a4e8b874a))) (q (q (ReplayFast.packedGroup 6 0x19dc3234ee785d20f047734f0d8c2a3bda77cc56b0a45082e10586449d431e3c3894065956e2a6c03288fd86ae275a032c0651df23cac31688fd10ee2db43448d0d078a314442e86671d413be60328f230cfa3be47864f239e4621da7a1c9790ecd3d06332807118393ce624b87389ddf160c3644edb9242090a70cc6551c31158658588d715ce22fc3e185030ac1373e36586c9028e05fc2c18dce9d67161461b81330d9901960328a9a9d6316043b887ee9c33040431d452b8c7614ac320406580ca2ada3a5c5090c8101960328ab8860f004c26c406580ca275a105c1650c95019610580651c1e0d5c3a583071c1e019470c4ea98d963a44727c17f1c7f237448747a98d9a14c4365474b90ee0f9c3d4874a9c77004c79c4e1990ee0f9c3a54dbf8a6a1b223a5c74b15692dae28f800e8f530d5c728887310ee30643e18be107f20fec79d8d9f16161b2429a85391cc61fdc72f8b6b1b7e1ea452a4dbf8c023bdc5534b6b97c23cec58583f907f6367c36485350a72397c1748dbf1c32017c5b54e19861a06e41048d8101a136fe53f8f0914f5360604c88c30b6620bc23485e696d73cec5858527018a176c6c0847707f20fec6cf8f3b0d922c2c29c8e6316d6128c72f8aa696d712a43d4cf0914b11dde09e805901191d2e4548a42860f394443987c310ee0f9c1fc83fb060e23746db890f1db5019655b8ab900ca0d645f086830d0e1a2433e867704160ba470783950eee27444e7874b0c8e180407f89cb0f5221d41d583a504d20a4c1dc8ae7007221ac4e48b0b125e1dac454857f05821fdc4ed47a98d0e1a241fc83e710e200e44e4892f1152276c2c287ef0fea09c4160477780ca19f41058e0f1ca22dac43a8a8d06b22f8433b82e9072a1d2c32380ff07560e941dc886b052619dc32286470d061a1c34487a915ce1ddc4918a810f7a29fc121851f15fa0674474c113001d1ea614986830d0e1a2433e85bd0c021ea43de8ae71246090c0008005035a23a23d4c7a900261a0c343868915ce239c585895d0afe136c71f84dc96d73944707835917c221c41f386830d0e2dac51d8f3b11522c2c540858317fe1fba5b5cb6b10e21a245ff8e7a96d70f9c1fb883b140622a450a47a9946e22a452d474b8ba6175c3238645027a016408f84710a7e2daa093cafd10d5019634186870d12082c1748e0f00ca277c45a8a8506ae1f9c41d8a1907ee2bdc6838dd3064e00e4028804d132e20bc1d5874b0f95019603286830d0e1a2433e85bd05d2383c0938daf0f522742093c1270cee191c3228683072a273c4d086050ba6175c238853f010e01f408f8b6b90d600f457e8522824f0d5c6db8e510cee191c07f86c10d061a1c34485bd05d2049c5b5887507560a4c4358ae711e2248c3bb8ab50f7a090c00081b900ea0c325b5ceb107ee2dac4548dbd947620ec6bb4db785d23bba032c6830d0e1a2433e85bd05d2383c0328daf13a22a543d4c83b06ae282c09383f715ee28f46e983271a0e22a40008003008a01445738eb31521019655c86770c8e191407f86830d0e1a2417480651d52273c4d0883b0c0a27142eb85d315ee341c65880870a7e23741dc83c3078200c4487886b0f523d044ed406586ae394434386890b7a0ba4093806510ea0e941d583c3052621ac46e890f1e822ad43bbc8a90f421e445208a4503861dda032c6830d0e1a241fb83f910e23cec46e890f00ca368e5018d87907628ea032c92309fe0ba44548b6b1e820f0c63d830b075206e4032824311861bcc5ff874e96d7285441d8a808417082c54d48eb85d20c2c1d283a300d205445b5420b9c1e361c105887707f60fe41f388eb13a227342d58dbc91d721dc1f383f907f621cc7a2835511d629cc5388a65147222a47288a6f0f862f8479d8b0b1b3e194436448eb9c9a368c54986650cc223aa183c87707f20fec43987c311ba243c1f382e91db636fc1e1830a841719f4344868713a22a545328a93060e39447a1820b07f20f9c79d88dd147a394c48788a902fe2a446cf86ce9b0f383c6c38e3b13ae21dc1f383f907f621cc6db83551c9e29cc5388a391ca222a45378e190f862f845738b0b0a7214d47848e5f14d13c263cb886a9c9f19943308ab711d701bc1aa887707f20fec43982e91ca20c340e181b91e8e237c3e38e4f11d536de6db8a6a9ddf0f0c67e4edb82fe367c3664db78cca2adc43b83e707f20fec7288db69c7738ec4eb4e959ca62b9a71dce3b1d2a29aa758c8711e761fbc74dc53916153a561aa86870d1218b41838acb1d3621d47588a4911522b143e28e9515cd3a6e1aa86871e763a567138e529c771a0c34386890cee0ba471d8a7314e2298c1ab8e51024e191c51c80ff115229bc41d8a0707ee2bdc6d68d0707561ef40f68ae71246090a71dc62d1d361a0c34386891c762b2c50b83f7067a2bdc74a83b90782292472988a915ce1f145624e3b8d0e38ea74dc6831d363c1a766c4730ad6131a74dc6870c5a38ee7288e531e76082a6c3ce0f072a3a6c71d8c591b0e27145038ecd1db538ee17486890d0e1a0c71d89dd139a27146d983f715ee3a5c6e98dad1a0e01bc5e88ae7061a067c75c4e3b8d0e1a2431682e91c760d547778a7314e2281c72883f715ee049c51c8be1064e36b468388a9012e07b45738a6f1206248c3de810b04860eaa777c62d060e) (ReplayFast.packedGroup 6 0x6940e445619c6a3c042b08e1714ba3adc7b38edf1ba9314e0db8c5294bb385c52e8ed11b460f14628885d0cd619b471388df131a3b844cf878c9dc30ba46ac4ed19b46375635f83c518a23da478c4da3867a3d8252ec3f71ec1158671a8f010ac237546d18ed114ba3b841aa89bd0c16184c5418a710d2e1a546288f970cda19ac7d84a5d9b4629747b14ee19b463d3452eca5d1dc20d544de860b0c262a0c53886951e3529761f383f907f61afc348868d11c62a0c48486070c1617fc52e89bd1fb229c2770c3c505d23b8478d86951fd93b8635f8a710c263c5c4de4ed19baa368c768833d142e3b846ea8da3067a285c33b883b15061a5c34a8a931f5e0f14628885d1f2e1e143bf876f155a2afc783866d1f632c2c7ee4ed19da23ec47b1c3c505d23d8c6284fb19baa3d3635f8f191dbf0f1417483a51f922db40a88ede9da337546d18ed09dcf1dfc3f74ed1878a314442e8f970efe1dbc55f8ee71da22ab2773ca930d2239a2768c3e714920fdc50b86771e0e3b447734f0794e23bf43238ef70eee064c7d84ee18d1a3c1a768c6951e0d368e1e282e906ae314442e8f9706123f246db87850ede06e46d183a31dc221d26d1cdb705d20f1446b8da3124218c47684dd5878a0ba435f8ac506ae39847288c5110ba36dc29c88df131a1e3437b8d5987461d0c43a46f798a20f1442e853906ae36dc1fd83f91bf61a447698ed88ac338d47808d590dee375443b8fb30ac20d544de86131fd115867d9856116ca3d3479d4561878a0ba453885611fdb3bac541860b13793d361e28613137a3d343c2885c9f670f141ab8e5118a2217443b88731f9236dc3c283fb0f862c326eac3c5158a0d5c7308e5118a2217443b88731b6e14e46fd88df0f8e26343c64d599f5e3ecc6ac88768def38d47808dd50dee21dc1fb8d5906ae2a0c41d8a169fd713040074d5990e61f0c71383c518a221746db87851bf51bde7808e351baa1bdc1ab8355137a064c43b86f706ae35647f4ca7110e61f0c78dcc511f2e3b9e336866b1bf5356637b835706aa26f419c83c505d2356454985b110e61f0c773805f01ee02542f44ee79dce3144734c65d0cbe37ea6acc5bd06ae0d544de85d700be021c2e9830f03862ab42528031155a21cc60c87bb157e1e6c6ac46f790ee158673485b1168e06e4713899f10e61f0c79d892318320fe41fd82e9078a0c2c4178c5110ba1bdc2348db70cba1fa478d85609cd321cc3e18c1907f20fec5a381b91c4e3cec17483c5061631446db8e689c8b041c08080749bab2b146ea8a811fd229bc1ab83c505d20c2c775805f1376064c7228c59142939161b78e449bab0d5c1e282e91fd229bc2d4830b1dd639dc77d85e710ee31646ea88729fd30d5c7f3c3c505d239027c8c5b118a2179c43981370cba12d47c84e359c6a275a7f2c2b708693f8e1a88bcc9fc3158c2d14fdf914621a2720ce4106153f765738f3b1f4d3f6e7dd8ae69fb301bc1aa8e7103062f02476c8ed0d313d663798aea9c6b38d47ac8ab49faf1b9437585670b4538d671a8f011f9e2ae27eac1c318c13f4e3b68ab29fa330645594fcf916221a271ace3513ad3f364b485869f971a9c35180409f930fe47d34b558f562d527e3c48917e93f164d68fc383260dbc2294fc18326184c3724fbf827e1baa7dec48509ad3eee75f882e9f6f1ef443a4e838426083c14582c49c6b3a0c71a4fb58d361b927d4c587126300a44b84007800e24c2741cf011f523ebc7da8e831f6d3ee632b85c69f6f3ebc1748ac5148e0f9c1dc8e2717ba0c2c1d283a316da21d40dc8151008e04a4149803911ba2b9c4618929120e090c71e810a9f6b3ebc7418fb39c56291a7d8c6130c8a1b8c28e85170b45136e5bb855b09b53ebe1ab834f14913a0e7418a43077238a27d6c99b15152e963078ba49f57183c77b4fa991562ae27d3c7c510e93e967cb8fa111ae3e8e333878510b53e863348f9f8792217a7a4c585186e38c436686691e913e763c38f9b85761fda7cccc751c62235a7cbc3c71f2b1e1c42e4f9384ea21727c8c3f907f6233c6fd8999078e1f2c7c7c77d10b93e361ad817d08713e2e2e98f8988e23e1e29f84a89f0b254458581c119653e0e3bb85da9e033c044fa4f818b0614dc3f74f7f8b56171a7bec0ff07513dee37988c69ef312cc7074f7782f604dc3654f7589463dce30085d29ee301140544f6f8c0a175a780c065157538fe71f8180835b06b47804f6985d23d8e31883a49b47237c49483c505d2368a7abc5390fdd01960328a9a9eab0b043fb406580ca275a787c7150e321c8c2534eeb86aa2f326dec66314d5368e5a38eeb1ec501967ab80651d0a1a0c6de8f0f069e0cf46d14dbd87ce36f2707c5b30bcd01960328f571c1e3da44578f6f1eaa314434386890cce19a443a83c50f8a2b9c42e878716153d563418f549edf0fdc3418a7d1edb20ec5084f6b8ca62a327b4ce1700c93d9e19e8e149dc31f147704f6591be24a27b1c3a90372090a7b0c83514293d5e4eb80651c1e3d5c55c4f5f812a39da7aec5a90bcd3d460098f509eaf22944508f569eb711a425c4f579eae3d6652183e71c193d5e52383e716fa3d564198a809ea716143fa4f519cc6136c23d84bc9e9b0d545f08e27161538361dc8e0c9e9305cc5864f47808e0eaa7a2cbff0fe13cae6b8864a9e47)) (q (ReplayFast.packedGroup 6 0x190431c814f025a36ea89dc5db0e220c6a89cc59f0c1e1b82605c789181544de1e283d5080224cc46b457b9c621b24365857b02622c3289ac85f22671b0c21b513190ea2db4861828f15cd44be2cf88b30dd544b685e82f1118d44ae014898f0f1944a637e8feca0334064323512785ce0cec19251258b061984882512382f61994365512194fa0c9c88fc09f136d447615e8b0c9c1f11747074ce7905e216c68684610cce198c673511b8a8e12a288cc6170119445e30b80f4a22b14fc2905113894a176a888c27b04b1443e3468872a21b04fc22a510b86823122638c37718e13b4e2a88ed2a213069c0f951078d2e0fc443c51058d061b22881c89710c92c0e24584831605156e2f5855b0bd1440610480d0a1ff07040dd8b04a1fb06f4175830ca1f70db419b50f9813e033a86ec06f21b943de30d907ca1eb1cac42a50f38d1a38aa878c161017d43be3468c188ffb1ff437350ed8796071418850eb8b6219e42f34d119a2213d2874c2f70745439e349887680d70f5c0358310a137426c0ff50e58316115a84dc2ab2135438e2d590e18cb2171a86fc453089e205c45a50d78b62435a86ec1c3204220ac5a250db88fa1bbc38350d98af213da86bc68d0bd1435626684f6a1a72ddc2c5507f8cc641fa868c2b71b3d41fe83f882d17a1433e1f88b0ca19b1a3443b50cb8b6219e42f450c98cc6308a863c645218b15d43b050c38292052c43b50c180de42b285fc18b0dc50a2e14a828a835306a40cf830885170a2c21a50bd85e616bc41750bb8a9e162a85cc6cf0aa2162285bc47b160942d62448bd71052172a859c76b10b942c624185c6a15f196442f50ad8b5619642e44e2587963892855c4b717e32fc40f950a987960c24853c26d0869429630285d8a147198c5e750a184aa0eda2fbc5f709e9427e48b81c8a13b23e4054509b85461d8a84cc91d03e5425e12a8768a12b0ab4213509384aa107c1db50918cb22f3a847c3cf0869423612d83b4a1170b9c19d83eb211302941934ef3837e3bca843c3cd1cdd421634a84b50bcd2f7e19d83e117bd420e43b8b6d11d9420633c8c2aa0ff0f3c5e6507d915e1ca442a507b9d722b9a83cc7c711c541de5bb8586a0eb1564320507387fe0c9c0aa8876a0e31e2472f853510b541be0238108a0db0f547ca4f558a623d52835c3ff01360c9a834c67d10ee18ec1ef80ff0761419e1ed9065919a250a5d9c8a91765418e335885aa0c323ac78a4d818c3e360282fc55920bb117c283505b8d0a3b8a82cc0a50bd1415e3318c4aa0ab23344a183d8a0a71ad43225051803203427a6c06f1e99413e15082de9ceb0f9473a4d0387f6340a826c3591799412e3e1869510f1412621c81310869411e2978531184541168218437026604bc60e5043827204d460e50418f861a1c439503f856e341c3f84b658d2a2d927f0c1930dca1b9c30e8fe0a07b22ac434503b878a217281cc1fb081e0cda81bc7ef0d82306281ac1c507960c22819c3fd1a0e21d2818c2550ec540be1f68324a05b409c42d502b8dfe172a814c5c50619409e41786fb0b8d40960e18704a0471bbc37888bea043070c186501f857e08324cac2bf132940762d48c2aa037122c2418b04a03315b4325501782be066280ac78b07a2218a809c5ff0bad40460e28c16a01f1e6c3cc8030a01b022418b500b805a00ac3db50098e5213f2803c1150c95401603785caa007167c27d500188de13327ffc59f0dd53ff63408d969ff71eec40f4ff984fa0ed27fbc1590dc53fd61d883b5054a344a7c2c5871f0a25aa7f9c3271da20fac4714ff190ba216c1e983d10a623ea27f7c7051fdb20ac1844fe98bae1ddc4ce864a9fcf057c0ca4fdd8a521232581c1bd16053f661ea8fc58f1621727c8c6f105d620ba7b4c5ff0ba53d361e2830a9e2f0de418a4eeb82c202f276cc55b1da7055c5734ed1864e0a541944e618b6612cc2f54e5180c20bb41854e3b893e3dca6c0c19301f91bde7b483c51baa0ba478086f71dd60f9c1fb83df1b0229244598fdc9b030fe41fd8f271da51bde7b48dd51e0239841f386f7149228e4309860f1c7626a237bc3c507ee0f7c3f382e90d7e22cc6c08fc51fb23f74309860f0bfe39444d589af0dee314442e830b1b6e3e4476c4d81878a0ba435f83551da229c472886f71e2e181c628885d17c22d1c4398a631db206e46c04ed18c1e2adc71dc355078a0fe41fd8e5118a221745f0853914ae004c71d887309b60f14628885d0a7239446fd4e3b9c762c32730c3e71486375478088b31ed20f141f383f707be3b447f38f4d1fb239827f3cf6906aa267c5534ed19baa3c044598f6907ee0f7c7688fc51fb23f9a7eeca171f8626f27ecc33906ae114c0c989bc9f8b3f145034bb58b2e2ed27d9c18b1f630b4c0204ed19e0237541aa8f69078a0ba435f8b471c4e0c2c0db805f1da2175c78bc35514e2293c37b887318a23c5c71d8e689da30f7c38f8ed10e293da66ea8f6915713ebe3d388649ed30f9c7014f6788ee174a7b1c69110e53d862ce86ea9e9b29045078fc313693b4645987b103223b4278dc2d908a93c662d5863a9e0f021c2eb4ee180be0c2a76fc2d9104536062d885e90bce36042ae8f3a9da3115440986ea9d6f064c2294e3583ea0b141064e17914e21a26eac56113ad099e0d082670485368e25c85ea94bb) (ReplayFast.packedGroup 6 0x3f248d98e6925b71f0c7b14e6987f63e5c73488e3228546ce7e48f9710ee2db434988e315ce46cc8a152d98faa010276dc3e11db54b5e1298040a5ab07e439c52d396aa21aa968c6ab00814b3e3e48b0ca59b205437252cb876a058c09052c9832a1b8a963c90f03014b1601e8d64a587225443452c1862a310418d52bf90ea2db45e452bd93ea29ac4eb89b723de295a8bcc27722f1429e13990a6a05f0d0c17881ed205d4aee12583aea57315d402052b786720c646d952b58fa6010268fc7610ece0a9c68f52b380fa47e2958c27720a94abe54a90cd159d4ab60e7800ea2e71bb48b952ab85060c6a954cac907da291a76dc3471db54a9e04292a586f20c5a7bbc6830b52198c6088d0d0d962f44748887721860a6472749318d923ddc49852a38cc62f4a950c3e11db54a7e57e8762a53b00c43fec5130c891fee3fd87fca53715bc32240bd80ae02f2693c16b1a4d4a662eb85db0c1e12a294bc7670ec20a9c12c529591161d82949c2a504b14a464528868a51f0a0c01850f5870a22bc87a528d801a146c12d528b8a2e4a260189287821e191a942c6e50dce181c2d1523d82c248f2941c6e5101e1b8a940c13f032949fe0b58c92a4fb122426b527b80c63afa93cc6ed17f21dd45e987c90e0a302c09c8273119a2c2c4bd8ae70d121a4c3375277822a0ed293ac24f0ec548ae396922aa4e70d344f1527182d6493a937c3bf215d49b600d822ea4d70f4415e8434a4d30f4c8dd8862a4cf235c46d88e3122e25d481f526583261ba276dc3bf05de2d6c8c68f971b5a0e941d18539025a1dbc46b828b034e3b6a837c63f0c72054483752638e5a209a930c4171909497e2d48bf6a4bb158c797525b815a003a89ec16100b644f292cc5a30dc1495e13c82dca4ab1b5c0c88d1d1045494e2b88b7aa4a3147c28b8115023a00c48a3800ea49f1a74020524d90ee21cc31c82990ab22f22925c59f0c361b82924c7290c3613ca923c33b1809491651481c3138d490e19d834f1389490623984cca47f28bc3bf8a28a47b016c08f523b93ce278c4d189e51e5b0d141f08f2ca0ff29ac4fa8a9b148641fc4db4cf399e6299c32c8a88a47309441d752378c8a48d62b1853d0b4948ce5e38644a4631334917c4f909f6150c256522d803608e2915c01b046d48a61558040a30333cc42d4de79052379a89bc3cf226d1bde17d86f68ac3081c2b04dd590de3752032c2fb00c940461a291808fbf1de480847dd8fba00fc3ef512d905644b289bc3d7226d1bde10386f68ac321bc2b04dd585f63752032c86f00c945662869158a2a30ba47a64e258dda45426eec34f1c4937362328dcc88d711ac6ee4d7f8aea35fa81cc36d20713f7622f8fdca44f20c455d41ad84d606b275ac2a31d6944460d891109dd7016c775456589f2159427e50f180b643c2912c66310bd488e25185daa4430fdc6d6521f83ae0c52624c33b1891487602f85cea437194c5ad4bef82ea2fba90ccfa11bf5485e42f86cb04ee430c2bd521580c20c32909c979075d4846004808ca41f002c08f520d8c1a13f2905cb0b1da54826037833f0615481e1df8994a40b0224901c37d063148061bb8314a3ff0fb489351fd915e382a104ce87041213728fdc1b103c5419683283dca3f3185c2eb51f7836e173c02f831ca3eb095c3b151f381460ca28f8c089063547be1be8617011234b2161c43708760a3416151ed913221a28f5c1af062933de67b85c6a3d3003425651e785ce0ca28f2c09b01a5478e1e8885ca3c31bc40cf8704a297452c3e651df8afa1f0c3f74fc5878e3f128eec1b70e09476e1738d2ea3b3002c04651d784e209dc21d51d58a7214cc36751d38d1247461f88876a0ff0d4483f51cf8eea1bb48e6c705036e0c528e5c65317a547260d781e2a38f1e0c46b51c5908e174a8e1c239046e06bc0f351c18cfa2e728dfc79110c946f63b58b24a37704cc21b51b9879e46de173830aa36b04dc78a51b38cbe19745854d4d893a35328d8c009023d46be43b91ad82a617a28d5c3d3235319b442f51a78cd6469624285c6a23b0adc88e51a38e261c641128738a34318e442d84ff0ed61d828cfd02d091d46761ef8c6aa3371f148ccc3fd10e93e561e88f94a32f09bc3fb5195813a1a5c2f451938f0e217413787f09daf157c76b519183ae0c6a5cdc01306b62e6a5d4c85b08ee2ea28c7c77f22d546361df885ca317023c18d518987a210d28c3c5510abe1fba8c2c7bd18c5460e8158c38a3030fb458d517f8a3e19125e6c2bf08752e2e1ac8bcd00de2e2a8bec1730d9545ee02d8646a2f309c421a5177912e21a28bac11d076945ce3ba8704a2e323cc039516f8f12216a8b6c65d10b534561eb8d1506211d0631c874110e524c64988588a2d7196442d51698cc62f2a8b3c11d0c9545961028232a2c719645e841eb856a07ac1084f4f85d63d3a8b0c3fd0f8a21e217cc8c905f1457e07e80fb00ae030a8aec0890bad456e27d900109f945663cc849b0ec215cc23a5157880e455409e83b0a2ab0d9c18b515385b6207a8a8c76d0e9d178e41685e29f0f2b947c3514f8016023a8a6c2570ecd452e4678998a2931a0c43985e70aba12e28a3c28316272c4c1d75145851a3e9a8a1c85b10be1e141e488d6a2830dfc1c0801ca27f007427b4e438232191a2dbc5b71c8544f609d811e9b77)))) (q (q (q (ReplayFast.packedGroup 6 0x3c0451553c195f20f7c23b93c10c8a1ab434e85750ec221ac9b853c986ce0c529e3ca230b5228829e0c03d083a4f0c00680090e3e4f0425353c58e06216c9bed37d14d14f0e20e803d178e002400684ad278300b49c8c11f0c953f8633b93bc883b00fc7f09019075a10743878721272110767f0800d083a1ca4254853f15f24efe9cf8644a5e32a9c55c909da72e1c1c6b689f70386276220ed09d10d63f841ef8477083a4bc433b856d229a4ef643b93b2a777110421e8822a75f0de480652f19fc2427480c886b083a04541d6800d001211dc322850f0a3a158c25484eb0e5a4ebc37088b3275a4bc29dcc77520494ebe23b93af10d60f7c9dbd3b3276b4e9443b53b39ade2b3a9d7c03f1076080c0da93ad836e4e269cb8707154d107680c8115007a00343598af90a1e158c25484eb09de1cb441b841d26df226c370441d883a00c420681990bae31048af877726db074c18a509d9fc2003484e87290e3a12aa84ecfe1001a4ebc38f8721094e00bc2a193b3213a1ab434e93aca13b3f849d793b3001a1c7c253853f0a8600b4390870f007e00241ef847710d64e24324936f075a1eec40081b526da080c203909d0dce05bc43a8acd159e29344ff8db5079e10da84ed3b1159a2b3c84e8a74a7671c7c35987d527124dba9d7cfe1001a12b45e384ab005e150c39693aea7634e3455c53af8c8a1ab434e86b3275b15d401f886b2756101c41e53ab85ba22e44115395836a0cd441e538d953629ac4fa938594fa3dde6218f76a6db00fc01e83150636023c78b836b084d3f8601f938520320eb47f0870f0e4a4e527f0d36d1fc219dc2b6914d27514e2e1bf92de9fc34e149c59019022a0eb49b6803f007a003400486450a1e14742548031106613ac277872f0bae4e340e9808d106a21042138fe127414ea655a8fd115754e9e5678a850d062a8a9bfd37f14f54e9654d868314f94e8e5648a810d062a7a9c6c03f007a0a14171843d0886101c6a8915f01194e2e9c2936d271a1c8c9cf938aa7432ad455d8a9b14fa304c559539f8cee4e761ef8df2a72b20d410181b4a71b4db40068477095a2f1c255854309be4e549c6539b956a2a9c9cccbf515654e5e6418aa6a72b1a74356867707be21ac55c8877271d4e4e3818aa6a72306d419a8202a71f4e4c5435385a6da00f49c2870f271e406425184a5075a04540da803125aa4d5414282d50e714e3e9c2870f26da4e44356856d271e192a9c8d3850e1e4db49c49390a6e34dc45638acf150a2b046098aa2a6e34dc49c98b7d15354e4e55290c914e94e46323938f907a0eb419a81b4a71b45343ee8576a7174e249b6800d094e4dbc29f914d0fb94e26387803f001a20ec32286470a1e0eb425381b50e4e080a9c2d019075a4e14287811500624dac399538590d64db423b914d0c8a4d941ef8677270a4e1e7e88d6ea70b21dc56453838b8e4e063318a9aa6ff1a0c54c537d8cc62a629bdc31506360df404753798dda1c1a9bbca6914da2fd4537537594f62a045fa8a7ea6db20c49b6537194f2298c540916914fd4db69b6870f26e2406425184a5075a045439c81b500624dce10d8284a6e34db438786b3083a00fc9b88727040606d41d68646a6e30034253853f0c894dbe00684a70a7e150c2648576a6db1acc39987312466406424f83ad022a00c49b5c1cd050a086c0da536995e6216c51c93678cc628fa9b2cac715822fd4557536393f227dc5fa89f2a6c314c478a535f8a664ac29aec27716194d6e3588040a6b300c428b8d82a6af1d8c93b8d1ca6ab0aa4213535382c2016c06152fd9572196454652659166499284ec9ff033a07a4552909d143607e47808a35244a0f3c97e8ccea13b198c1a082e71d2e308c2e385cf23ce0c9475c806f02a642729a8c3f307ea2b9a9a7c1dd269b0ddc18e4f6191663d829a5c77f0e094d261679347881e115a9a2d01918fe192a770cee10bb54d0e411881d053609e439082dca683360c68e8f86a67f124c27b853d08e94bd697a8030a67b00ec01e87e0976f167c5db533b85ee20ba99cc2bf18194cde302915ca66b076418e4def820237ba714c35d1c514cce08d8040a6632404084532f878a33d2996c01f045d4cae49782c2a65305f41e78af505854c9e0de88bea64b1b4c2e95323859e08ba990c51f0ec14c7e2d186eaa63b0a7c4114b338aea05ac599531ba14e0ae41094ec982ee3b2298cc2d504b93c462088f10a62f209440e828105b94c5648b88daa627147c94b4c318ca630c2988c04501554c3e22d8508a5b31f5c96c50bb89b242ec26e530d806212942e9530b862a023c01581e2a6130d8400980d0a60f09fc16f53058c26175a981c1d706314c060ef8314a5ff130c2fe52fd880e2932945c6a125154bee1688820a5f30a7416f50798f9241e27ded0471f794bde2d485eaa5eb021418b4c438d06198c42f8c4316f94bce32c863ea5e300fc01e80310242147497782e30f5e0a12977c81710120a12709c5ab1c254bb63238645022a423e28b80309d370f3c847843715e62f3c138913102663a6a975c36906294ba697489a9068e2692974c35f069a280a973c9b906be29127f3c6eb1fce1b82972c3b916fe28aa971c1d10e2d4b8615f8f8ca5bf073c18a52dd877e0f9c5ad918d086e10d432e865f22f22c2c89851b3878a0ba47948c509cd3) (ReplayFast.packedGroup 6 0x517e1568ae5001d517621293e9083a51640b58d7f0081516e0b58040a8b310949f48c9328af35140205449a88651242535455a2fe003aa29c495001d514657d80409f0f3e1c3b0544f8c8a191c7c4940327b151369f48424a897283c1a689b4a89300bc94b4df3855a1d82212cdf3084950eea059344a7db003c9ebc0410ada459a938d38f159d223e58f8d930c891096435888f24e21274a1d870f083a0f7c9f6800f188a109433b93d6a88328c455f8acb158a4cbc4fd541780fa175a212c88f0e1e1094938841d093a50eca1694170852003c622803f18fe0f7ca2054178e1e4f241ef9446a7db50ec1ef944927da50b4a0b8428a89350ec4478721084a50b438783df081e512433b93c910ee28d4020869d1e01512620e8425081e09844479271094a1c3c32293451b26044c01882d90509511e55d89f515662ae4a22ca2b05d20f146ac903aa87b501c55d53bf90be198c5368cf514dd49c6a1d942d24e210a401f8c7f277d4f5e43b8a35287a2b3a9b8c0e1045d49c6a1d8425285a223c38783df08ee103c41d832d26e24f5c38f9270a7af510c32580ff28060c6433b8877146a2b3c5c889fea6e31914a21871f27ad49c61ef927126e14f965188acd27ca2772a20c64901fe51029ebc3df08ee31fc2b1944309d64f5a765cecb13fd510e29f8471094d510655c89f5172228aaa1fca35287b2b0c564932f13fd50ee212942d111e1c3c1ef8413268a03fca01831b27b650e664489f4a7eb28c44fd82e907491096212867727ea4e72a1bca33159e37544fe5435944637544f6543394ea28d45268aa5077e4892212d42d27ea505c212543195861dbc56453f5911a4fd2a17d3c7144630ac4d3542d807a31fc9e0542b9576290c4fa8c331d3628ca619c2e91865501e4fa8dd5145550167808a34a7eb20e4323864502c631fc7f0c03f0845223e4478df3883a4d1408e8d930c8a19dc93f83df1fc237ca9d6c8b910461cc27f0c41f280d364e238800e911f21aca02927f111e4fd46c993ad08523f84a0b53ada75a508633b93a8a7ab49144f253ada84220d4a09927f275a31fc2b193d4a8430f7c41d941fa76a2aea9d6d41f0c91364e9fa888f280a49fc9d688b3284210a4156829f282e208ca0e84e90a8612a42eb94031b2550869d693f524fe103c927940527ea4eb441a840f1166223c93f83df08ee44e439b82db276621d43dd8823276f165c02053ada7ea223ca02927f08ee4edc214803f055a0aa414f9417281e1aec9dd8823115e50842758605003e4eb439b5421a4fe5082a14c057001d4ede44793b6a84f1ab4020541b9f1219129dbc3df08ee20ec9db53f5911e49fc1ef8425282e19dca0d847727ea4d92a12c5d72847020c00740bb8176003aa0dd40524fe223c21282ad053e505c01f941b283a50869a2941fa806175aa0ec6d10da6208aa0dd40f0d76208c45c8c872833500c9a25417807e505663f8644a82713ac3985391a81e208c42688b8911f4d140b193910d66223c443869f281e010423b829f1046356e55c8aa71ab64e5c381541186fa0c5aa07c4e90a8616829c8d405268a058ca0186450a7e11c49c8540d8c96502e08e800e95bb2b7450b833b14912b765698adca81328e41a38a06a80f2be40204fe187be11dc7f05405978e191433b83df111a37caa01c05927bd4f169cb8bf31ab64f125f9caaf15822fcc56354019ab621729d6d3ad045d352e25584af0016352a9ffc4e90a8612ba9fbc5431045325626f846f0955107620e927f008232549ff93e927ed4ffe38793f0a7fb29041e789f2a7f7074c14253f98e52208c2a184a8a7ef3254435841d18fe191433b927f0082107c1ef847727794fd643b8d6e992b107493f8041054a2dec64a870f03694fae6ad93eb155d4fce42e8a29078a27ca64ad3e9007632540068009268a047c9ef802d27234f642544c95883a003464a93910e1e2cac9f88041023605ac3248c7f0a2e095c25387630e3e1f8a9f8c2a927df09440da5391992a107423b8bc7272219129f6c6771be54fae560876d158d4e460b58041083e21ac9c853e795622b0c5fa8ac8a7230f7c8a68fe0992b10749c8870f27ce31fc9f4804102d632549f4c2ad054a1d8a9f3c64502d601045bd82a503694f962b089faa72300342568bc7005a4e429f1c3bf19e94f364598822a7234e449e0c16b02c619229c8c0092721107620e93c1279a13ac01e800920324f7c2eb53e1a792022c0e98030a7bf04f408f53cd807a107401f93cd0852109400493df0e1e4f249f086ad0ada1a742ba876127c640649ca811f005609729f1c72527954f866a2803d007e10a40049019023e20d441d802b04ba4e5298cc73925aa0db40da9319045d4f7e01e841d001a0024254802d023e40629eec1cf03694f369e0841d007e00f400486b315f6191480c850f023e00ac09e813b04ba4f349ecc4eb0bad2e461748b90a79b0034254870f279a20c49ec8738a7b72ae44fa8b9114554f660da88391102087c10d845908454f3639093c3836a20e410153c1883a00fc01e800d07be11dc9e1870f2782143c28e85630ada129c27587270e3e4f342148425107621ac9ebd37127ab1b8422386e2a7a70c5418d836b25014f3641c820327994f462d48a791d9e27b29e7ca6f0b522a029e6c009036a0974015811f0c8d4e0e9c18a6aa797)) (q (ReplayFast.packedGroup 6 0x2f1aa89c34106b22692a78ca2915ee283aa4dc69f2836191432384eb09d22f1c3718159289d48ce9bb8f87083a526c39884eb2466544ca789521007a00ec358816902be1f8ca97800f2a622ae445a86770ec609e422a85d7010654b2a98c03b04b21d8aa97c49f0cee39e43b180311d6a2ae42eb808b107a43eca96cabb148638ac4f2923f15e554867c393770e6213ac919951329e2548435d851d2a5753d42eb55219f0e4ddc39892332a262adc45a9520aa532aeca93ca2b18b22842a90c4eb29e2127c20e85d70d5a0104a90867704921d8ca92c7bb2a4721cc55d55218062021c0458081027e017c020883b2872003ca7982a11b1211540db92e92a3f0c344fa55139f0e4ddc39884eb2466137c2748d3129e2127c35a85d72a265476a8c8030aa3707dc0da5519aa160102a8aca0f2a2a27caa8bca1513f254561a0830aaa270204a88c0410fb6543ea79800ea9e312b45e3802d005e53c2a86c1cd0369445e88b80f907060662a77c03b0fc6540a6b2c6450a3a175ca278d6529dd542e3ed950984921d8aa7fc119001d4dae3bf903aa4674ddc323864529363e1c39884eb2466127c2eb94ef15a201643af936b001d504e3bf8ab4a7e74fac9b2870327e54dde7c3841d29364ddca0994aca9af535c51654f783b20c52a6fc8b70dce05640ca53fb859e11429c3d03b13e1089618b822506354dde9fd8477095a12ac9ff8bc7005a13ac322864b041648f4212869d0d36010441e903903f622dc7f38373066d109633b937726ca4e5c2128663270e2a7a9fdcbf328264fea5f9d3eb08ee2f1c32293970d3e10945f9870326f952b6a6f94aca9b715bc63f524f8d42493aa4dcf870e654feea5693450bae1ad4a014f8790d63e1a9c8ca1d07da28027c3d3911f0e536ca7f820b0a2e2f1c7c4949b09d653dc402875f2a124f2c9fd85d6aa13062c89753fb8116020c01893fb001d53dea6d94ff04163e24275851729362f1c7c394f6a9ff536ca7f949b0e5a00b4017853f29e2506aa83c3c5075153f62eb94f50a3a53f4a79d2d70ec54e467c394db29e6526c396802d005e14fc255941b0c9653d41058d71001234843b282590bae00fc168941d2721540e087811929d953ce7c3873709be13aca7994ff04162f1c2eb95032a0b1ac441e55038c8e04f491e85fd107953dea7b85d6a9e73e1ca6d873709d653cc24f85d7107653fca7b87bb1002540c3509500aa075324a80d5032a0228aaa81ca4d1476304451f550198c62aeaa7bd4ef0d4253dc9e554ffa9b61cdc27594f30bae53d428e849f256a1d8c96b94fda9f253ee1248040a9f353a401854f78116020ca76d4ed006153d632294dd0c9553ce2568bc7005a00bc32294f18c9635c400492969f0f536c3e7841d15f63e1c27494f1113a224441186b51f6153c67c3872d09d213aca6d87cf0ec21d8c28b8bc70bae53bc43f88230536495aa77c64715a20164a76ce79001d53aea01831aa9d302040074f87a9b61f3c7c354e79576539651593a51d09538e53f8a9d296e2df262dcfb118b553861fb8a06a9bf4d142eb94dd82ca500aa6dc86b2985536639b836928da085c19b54cba9964ef2a6bc3f7142553561a589d8a98b53149d954d390ee52dca5e94d19ada2ae2a62cab9298a21daa67cab91ada2acaa66ca3307ee2862a62cd9107ee5312a65caa7157235b46c883f71459532627584e90dc15316a628a289b23364450754c785de0fdc6588af720e63cf45b683c91a0e2c32a62cd6d145936465098d911acd530e23b94c1957252e6a5c8ab2a97f080412f82aea97b28a41f38a40a977275c51586f713e952e66b68aa6a96f28b41f38a44a96b35dc51554b385a6208aa58ccc108a94dbe34f936ea95f48cca56c645289e00f463f523b94d229ec9be8c22a44b29b49128a9c9ad721fc4114c89957235ac91d8c8914564fb4a568d9d142535ae91d8b91145235ac51654ada7da40ec5fc8d9129570f8452054a9a572217c5e98ca0a47748ec4f854a7956a1ef455954a586f60c5aa51c69d0aed528620d8419008122164428576a93f0a9414f8284a11b1064846549da6ee308c9ba4b17883e2c5aa4dc7210e5a12a273ece7d14f5526655c887510ee2db442d885f13ea0f5c55994970d122a6aa4bc77b259d525677585fca9272a144fe8a192923476c4df4d318d661f64698548fa8160ed2a46d3e9049e522e3b187670a3a1f8aa44c5cf00de26daa43d14d001d5216509876f1429520e1278284a903092c007547fa86a2a1aa3ec0f5045a03daa3dca4f14ce30dc53754799566216c3b78ab4a8ef2d6c51d547594e616a4542547386360c541b5808ea8e30ba4826546f94e6308c5424b33807a2ccaa36c369063151ae4fa8ab518a22f2c51654699e02519e51093c70b8d51960da800ea8bb288453a8dd513d551664fa8c511455514e2bb8040a7db0f141df89e6a63b017400752b994522d6c520527f855a4c72599c03f085110969f5885b17e5107620e842528ba2ccc9f492b9093a49fc9f69462a89b2234976824f11161d8a95cc42516664fa4a2e841d28b205ac9eb92b92783125c00752b9a8b205aca2e842527d2510c95c4b33a78249fca2e9459289a4f5c212841d28a63e245999460a8c72c7c007545f963e51529e0d45d084a10745e393c122ce1914a2f92b9a57251863b283ad0c95) (ReplayFast.packedGroup 6 0xc5418d8393010a01ec01880410492552a9e9c4a12ab2137c275870f0c8e17f402d954ca65b038c62f88b72aad317e0718f870e1e10749e987391fee317c1b684a5265a22d486f8451059e0b5401888e5030a51a680c8040a65b1ce4aa79551265a003c96a92d70369317ea3493d301c63e1c387841d0e723fdc97584a518be1744ab394ed2abe431628e90c4aabf1aec02086050336557aa76c03d0076057c0b481650fc601740a094ecaacf191c322851d29de20ec3148373008207ec19b805b001e3624a795561944e1a0c5114c5f8bae017ca7a851d2ac2191c33b883b156e317c5198a4b1c562b3a62fcc5f2ace4ed452183e706a62792ab3c9ff06a6293262fd4e518bd5596521956387ce28aa62fca3513fe4fb462f5561a9de500aa34c0e3116e4f4c7c3870f083a1ce47fb84a52a9e55442d194690ba2184ca6f86d50082557ea9686430282551e01882492a870b2414254df916e191c373813b29bd51a62eb86eb2502039c03e80d7066e4b5400753d381c63e1c387847709d613a4251872727a64f24a2e94372a863c045138663107651a2aa1c7270e1e4f24251945d09d213ac23b95472a8619dc34d869d28fe16a4aaf554389d213acaa384a10e1e53243718191089a00c4142824928ad4f4eaa188b70dd61b84350869b0d3a4f4ca2e947f0b5219dcaafce770b96025402f8abb0cee21cc3dd876129e6190c98e555d9b6e3c527fbd443094e51243b087672a5a00b40048ff7007a1f8aaadc6772a51556601e94ef0d62191aaabd4c92aab1a6c41e55539ac61912996c36d008207ec81c82cf015e4cb2aa8d54f0d4253bc323554f8a3a1a74322554daa964b5c007554b8ec648a4a3255478d4242faaa1c83b24e349c49da953707ce28cc5138a211886288aa9bca39149628fc8648a3a81c721ac071551d8c8e192c3598c7eaa230e8c0a7810aa82b29f49b9cc2b136d09c63fa82710fdd414e5338a7913e22d744d94bcd94862f344eb4d9d87520e94148824281c7038c35a8f871b3a00ec38790530c8e14fc08781192a0600c4007875f036a4dcc9e14d9d8d6a00f4a0a44ef8d6a00f482986470a7e31fc3e7950281c73e1c387841d09de1294071869f0c8e367457d951126e30104089950b0061367634f864526e2500c07f953d1072227c6ce53d1a7da27d41e78a1ca6e31a7c44d953d1aaf1f3c44840e39f0e13bc25184a50e1e10749e88afb2a6e20dc627873926e2547402087db2a1654bc16787630062175c6ab811301c5547620e8f870e1e13bc25193d12a6e20e441b8c4f0e724dc457d80c32a3a191c444950eaa3b500c08f85d702765474314537195f622f4a8880410fb6542ca97876311223ad42eb894d0c86038e31480e326e20172a9bc4ef27a22beca078f870e1e1f3ca7987632a6e191c43f882326860b641698258aa6f1f3ca7988e92a32362a9e8cf8709de128c252870f083a4d1407f94030bae4f4441c88370e7218a46ce83832a6e191443f88e500620b5422855378e721c3c20e8c7f007e54dc018811f05aa00241308284aa6f1c3c09d95430436113a6cec31b28723672a8ec38301e608ac22753db910611526ced3db15722844515953727da33d46ce53d19f0e13bc251872100424d14a0185d70e1e10749e886af0d6618a4a07883910fe22249a988232a8e54741698b18aa8f362c1668040aa3b04ec18d9467871a03ca9e8c721268a1c3c3228c7f2a7a20e401f82032a86362c08f800904c24bba80bc11f005a04ec25384eb09d21b8a277d0170d3e3e1c38786450c8e510ca0184eb09de13a439394c90dc6227c09d8195247a03e441c831b07194e0e54d90c914d5405e7c3841d08ee20dc80b8afb27064f442508839189e547443f88890c8653cc3b1800f0082542c14d803128ce4434aa3805caa9329cc73b8a84aa8f35ec0c68454aa7701fc18d551d95f64f4425086472a7621f4a3bd4f311d25472a33cab9156e2b64aa095450cc64324a3b9466aa8b2a7c5138a3f25422832aa0ca6f140e28e49508a20aa7f29e43318a62aa772bec20e88910fb60102627cc4f0c894f46a2193bfaa5a01029c1c71f0f9e53cca245017883a3e1ca9d901708ee20dc387953f09d613bc3938ab915364efcaa08c7f0d66191ca01831b27064f1c9e883c513d5550e63f803f0056044c12e81b51b25550641c86450c9653d433b887f26a60c6caa0816f0d96198c42c8a21207627aaaa0c45301ea0e42a9fd4430e72191432586b310fe0104167947d88a211541c18cc0a02f22f4a9e88370e1e20e480b84eb09de1c9ca3e8ab8aa7b31fca6d86b3112151f632594f526a60c6c1c680f920fd405ea2184a70c462ae439c86450c9653d40169017247a0c6ca3e907eaa7720dc7c3870f0e3e1c84a2184a70c460084322864b29ea00b42a186b3008248f43eb887f10460b4c0cc831b01ea41fc55c5539a62a071aa9bca4707c22852a92d525140d54d62e581370b8d54ce5fb8a10995b50bc6569531950e29d450d901d138150bea178a009f0f21ac7c3552587c228e2a90d3e72937529c439537790fe2192919d38114d53fde08f92d70aea19227c3d2331f0e1a84a0d864709d613a47fb4f879f0e4ddc919949b2a4219dc34e873109d60104a968bc70082175ca92952faa5a145ca798763049253e2a96c761054e1d9aa90c645289e))) (q (q (ReplayFast.packedGroup 6 0x11dc5e3802f2a46078c0d88767273555fe1578040aafb539ca1e557ba9ea4d1463f9579807a500aab9c0df29ce1c743929573287955de6ea89f4aaeb54b46aa8c3caae7037cab7c70f2ad7212418a556987ee2842a91d4f50635266e55389d71486266c4fa5501945653ee52183e11421539e41880dea98f54fc54254b5a85629aaa22cac70cc62a7aa15d3811571506618d83150702023a967ca7d184629aa82dd05b0af54ade33b9526a18f35dc55c4f87830e0e426bbd3d110bd31ae55c885f10b632843b78a2f16b6291a62fc83b2a4d15fe34d864481bf21ac06f40e3847631ac3b140df81c63e1c62f90c701be1c7c39094e71aee2adc23b92b728322aec9e593371b2a28ac55c8ab31422295c4eb8a9b136e0fdc1778fa11e7a398c57b907316da15fc96752b7957652d455b8abb256e55b45158ab9156628444fa83f728894ade55d8d95247b28ac53e8a11136e027c7034d77a9ce3e1c06f87210e3e431c071870f1aee48f4a218c072a4d48f623b9443094e149c91e94fb280948f634d864901fe500c55d8ab7256e28ac55c94c7142135de23b93831f0e037c39080e329ce1c7c25385432886431ca80956b15762adc5158db3247a35dc32480ff285554060718f8701be1c7ca738abb094e150c8639501116634ec33b869d2ad15406a21870f2a45539e41d94e6a9f72b3c53a8aa50cc64c642e754e781c63e1c06f872118be1c3ca7d956f2a02539aab7c7210c5a1c3cab79447a88e2aeaa5dc81908ad511ea5d9446aadf1afc2de93c915762adcab6956f156555c650f83e7146d55be51589d7148655944db835d15720efc8c68b5b086e45e43bd81771e2955b6309915ca9f711dca7d938395724e0c53e555f958229fc54e90c914d948969128ac0a9f73e1c06f871f094e150ca2180e30e42431c387841d2abe53ecab5c8b31a7619dc34e8abb2ad3010416993cd2acf1eec43954fb9576510c55b8db52ab2192407f94faaabf0c6ca0186490d3a2aecaac836700820b4c9e692291b1250a419b55598cee53beab2887681bf317c07180df29dd5066a0c9012aaaf40ec4fa555599ea28529c8c76f0fe132be657939110e9548e6b4867729d61922996c5311cc535066b98d4114594c6602f831aa47b19dc6b4501789d2137c275869b0dc617f40c8923d0c8d112e54d887315ee4cb2130caf71421037e41d80de84374a0437240e1a07627fa06fc0e3218e317c7c3870f0896405ca91955106da4f2410d94190bae098445a862901be02bc07093492632003a130c62d156e2ae44fa8a2b20760f14aaa87870efa2af210dcf87083a1c3c0718c5f0896405ca9184a52aa240e487d934504364b54007826102260a1401855558b7a1afc3098ab913ea217c42e8539145655741ac89bb0ede26e2aa8cabb2a97529ca97d56510e9548ea218abb28ff529c5ba8644a87f28bc6ea89f8a4e328b46ea89f6a02f112c39c444d80b6003a225c0e3218e317c7c3870f08ee13ac27484a30e4e12843ee927127925174a1b947f1846198ca1f94a710e619dc2258f01144d112e27484df09d61074a9194c90c921b8c2bb90170276112c226804100b600c419b82a30509548e27484eb18fe00fc2b694c90dc606440c9844b089a00c41428261001206cc05f8336a4e322dc93886e10cee526c51a8acf149a50c48c654b5a74a549a756d4b51d5a28d2a82ce63136d53f65198a270cc62882a7dd5652855431e62f90c6a9df2aeca32d4a714222bdc51552b582d24ad2996c68314114ad60b086489d5f3abc53a50c7807a31fc1054d41983228ba62fc0e31f0e1c3c20e8c5f1a8212946aa90c7265a4ad43b194f329f6191ca328d550d764ad43b185ef29f95196459954aa65b431c7c38d411aaa038c62f870f2a46503ca7750c7a18e3e1c6a084a501c6317c390870f265a540ca828646a65b00ec101820b0f761d7c996811928c9431e7c38d411aaa038c62f870f218e548c95a80410ec653cca97800f29f6191c02e85f90d7553be95a88b929dd552eaa58edf05b2553636b8454aa970964a7c82d3283a175aa91cd55256a548aa7dc8e929f6362aa91cd5529e61d8c020800f2a5e0a6c12485d7283a362ca24c1130c8d431e7c38d411aaa12940718c5f0e421c3c41d90c7281e5124a80d3c92795512686388b9289253be9a18762a8931eeca80532d8c8e19dca9150c78d42191ca81815910023fde40186e69a833e1c62f871f288651243b087670fa2082c96b4c5f81c6317c7c3870f083a350439c8ff7094a355499690c729de22d4aa3883d2a96191c2f785d7027e00c46c682d507061142aa5d4031ede3302aa3d0df04521152a77d0c729de555432354efa806404c41e54df878a2bdc4f1532da18e4cb4a6f86bb2a9a17bc02085d72a5a0204a9780310ebe0a8414254dfa18e191caa680410226551a996d54f0b46555499653d3810e4c12996c8b729be184c37050c7aab220f26a0cd411aab14748634d41883a3e1c38780e318be1c9c6a093d3116a12846aa932d0d7617e4aa680412a5a190c02e94ef006254ec03c813f0722437aa77c24929db0b2c1424d55807a00eca7787e31aaa11540af8646a7a7038c62f95552a9e4cb67c380e327a620f26a0cf870946038c23b932d24e253b428e8d40a9db038c7c384a108ee317c2518727265a49c4aac870f2796) (ReplayFast.packedGroup 6 0x416e3b687bd181d35ae4f581c313990b2643580df08e212ac325811504160b24359869f0082503c6b5905b18af315c5f94d6b8e1e125c24d8031048e35acaa187389ad71f5c6b5556f90ee4efc60c92a8aa4329bc9fc8c23150153b612394ec8593416c06f8471095619dc23b952101be11c4255905b0fba192c08a820b083a11dc24b849d09361ce49c1803100820b24abe505b81be11c4255820b0c9655bc82d558394822e74507556f822a55bca61557d848e5204142556f88ee1c3c24e849b270600c4020824725dd2b6e56d8347069627229fbc04105ba503296ac29b25a9416e06f84710c96082c82d8115083a4fdc2498031075e091c13c940d00814fde20e87372ade4fdc020556f88ee4e0ca06849905ae00c2a1dc247075d50362b3857510454fde16892d5075d4efe5228b9d14254b5612382a727ee00c282dc11508ee1c3c24e849b00624e0c0208247059a0a12255c20b1aaa4efa06fd2d520b6037c255841d10d650349d5d3ab111d503672d916704165034359959ca81b396c105940d2ade0ebc12880410d5a1a749d0540d88ee1c7439592f0a5ab037c20e8cc928c6107406f8cc9278a503282dc41d01be416c96a943b281a107406f93c525a950ee8a686431ac9509eac293c58c860ec29dec6b5023a424c9eb52d5a0b6037c20e92399a2e4bb282dc86b20b50b0e54d8a4306a60fc44718b0d125605ec161505b81be509c72d820b0cee4f1491c943b25aa107423b95830e5a0ebc12880410d5a1a749d993bd157255f49cb8aa710e61c0c6b682990f16216453f8a5920b62a72ac9caa72b231dd45595583a5aa12ac23b92f0a84f037ca13943aa78b4b5439880df287610749d58e5b0c96082c08a886b08ee0ebc12582510062010424f869d278935ae1668d6aa9671f5c44e94b2a84f10749d5523981be547408d943b083a4eac3599238a5ab21ac387943b25aa037c20e93ab1cb6192c10592bb022a11dc6c593832b214eae95d9598a5ab037ca1d841d2b0621ac38784772b261c9c95d95991cb6192c10581150062129496a93ab27071ab434e9382a5ab4b540fb94271079566632286470a7e565e08a8030ab2b284c1f68a44ab271ce425094210c8e0454901558381be50ec387841d2a3a046cac186450d66564666793aaab07547408a853f240550eea1d80deaadf396ca065523849606d2a6ccfd51389521e9a68876a903085c15752a9a5522852a22c8b31a754fe6a228a6ea75b0f3c67a534d94860fb45085203a57600c26b2c257076d12ae6b288470956175c0418d651066003c6b280df095655bc901915d083a175cacc941b0cee3e24418914d2752022c6c684a9005e082c35d803f0aea1cac420884927f2114c16e52038956359430885d70106022c20e80df2ade5654acf4d6581be21ac2558477290213ac2e895231f1212a4a0d91670a86359439b9487255a1cdc33b8319269a480c11486290d5e4eb4ab393b29acb107425580df290213ac2e895230bfe55b47c491671aca5364ac1883caa471c3c18d54818956175c041800f01be12ac20e886b22ba175c04580832b265204a91853f0c8a192c660849f0e6e082c2a19591039e48e457c8575130a0c5411493aca903564438794811b155646ac89596ab2712ac06f841d0bae564c041959b2b3f3e24a0d820b0d3a567691c800eab37175caccc08301165652acbc7312b2b127ca9155938106022cac8c4a52a4700c4a40d481075d325618d80ed062913be6548ae68957037c20e952322ce21ac23b84ef09563254394800f229a356aac6d3eb2725533e3318a6ca98306dc3844c9589de037c20e952322ce325400794c10c8a082c3569239a4720102a60d167001e21ac8a68477299e347a91dc7071a3f48ec5574c9588ee037c20e952310d613bcac78c951a3e530264ac0df083a548cac784ef192a4ffc8b387332b06003c8a681cf0fba528cac6558f82361a84324558da75607dc02044ef81be1074a9191670e1e13bc38e8d511062521cac5c8352b132aecab9d4a727df284443a83ed14854eae9f7804089df1c3c06f841d2a46459c43584772ae61c7c39084a7005a00bc2a1958b09de5634ac793830c8a1ab49d587e51b12003a9d5c8b926864eac4119589001d563e8b39486ab1b037c20e95232ae6459c387871f094e00b4ac584ef0afe191434e86a1001e010412881b503fa20f2ac5cf17231513be277871f094e150c38780df22ce191444486b310fe003c41193430082562614e81b4ab0f1f3c9ac55858ec254b43f1557381be1074a9191672ae61ce438784a7005a4deaac1c69f0c8955ce38784a106360ebc1d8948115a1548e29f8bc70e1e0ebc1d8831b023a2b441258d92a9cf3af453e4d65a56a02fa06fc0df2a4655cca738d649ac300fc6b054e78e52539aabecaa717f22aca6b2c0df2a4655cc6b294e79f12211ca954d6581be1cbca73957d279613aca9185d72af6548c24f80df09d6175c0458031010655f4ab994e71aca20cc0078d631cf155f606f95230c22175cab9957d0e52560aabec0df2a4618442eb95732afa560e7c494f4aafb539c06f872f287a548c24f80df0c22175c20e808b006255f41bd88b108a2560613f8314aafb037ca9186110bae022c8ae84e910823f9aa91d52301be55cc255872f0e5255f2a91c0df2ae612ac3978729095a)) (q (ReplayFast.packedGroup 6 0x1afc34e86a12ada174c2ed8041136e507402f836100260b4c9848f1f01aa027c2174eab85f619dc1ca8ae90d3a1a8455c89d714ae2acc5358a7d008216a41438b67234e21cc43b8e7707be054c83c88ef1d5603149c1866d161a1df442e83d1148622cc1bc8424a707307442f8135008a01ca755ca7d1cee054c46e894b11ce24742d489b7282a0d8400984011c463b247554b259dc6083c38f8721156e037c33b93831572275c52b8ab313ea29f4439887705320f7ca4b8b251535525e33b88730f7621dc1ab85bd0c5a1afc34e86a10ba6176c0208613283a017c4db82d32612004c5e0809f1e3e10ba9c1c87310ee2acc55c8a5714d627d453e82990f8e16a473b91a702a64e0c3368b0d27b70f547c75383983a217c03883d516193b8e10780df1dc64cb62f785d29dc7037c390871f041e19dc34d86ad0d623b8c17d839515d321cc43b8ae905321f1c55c8a5714d62a6c63a942b1806392442f86cb0efa2c340ba92b09dc72adc7718ab913ae295c55989f515360104143887311b221dc0a985d30bb6181402f9309136d485e1ea885e9dc721cc43b829913ea2ba455c8a6b15362364a158ee295d321dc4398299158229645368a9d0cc6485c601420f95764cb4107871f01be2ba49c193b18ba6176c0448628a7072ae455989f5274a2a6c43b887307be1f24592c8d907e2290c2e985db0c5203b407490de95d3083c06f8b25163e2ba2852c1df06352ba6323864515d2176a592cab7041e20ec39080df1b6627d450882e70c8e4e0c852805f164a0c329c1c0df1f054cb610780df0c8e2c7c32285d30bb6184c3bb8ae98e32077c0eb93bf15a110be00983611566290c0bb842f15d241e44bb866f0a6a4cb2574c87510e60fbc218869511ce2474711442f90be216c13b842f10ea2db4a4b420f8e3e1c849c193db15d24ec4107840706ce455c1d883af062a0c5c86f811d03be075c04780d704b652661518336a7634ec455d4ae9a7b64e0c38f8721293220ec107cabb156e0bec21583951572275c52b8ab314d6284454d942b18060d2c682885f1d221dec9588135026217242e786cf0b5a16bc26a80d5136e3c5c0db820f03da2ba2a4ccabb27061c8406f9498a98b14640075499a96a5262a56c00f2957146402054998e3225e455c885f10b609dc1d783df29314fde1d883b5054a096a9c1c71f0e42037c9ed93f7288a16749c195970c8d4fde9ed8b1f0e42037c2bf8647022a4fdc38c8abb0c8e046c08a857f1166484c1ef840910ea1eec02085970a1e51be76f8030a7b71c8406f93daa8cf075c007542196ce2c329edcb1f0e321914323811527b625e41d7940f87be2adc6da8abb148627d474d8ab8a7ef1c649edc1df03ae00c49dfc513001d4ece8619496a70720f438c840703be484a9adc04102361932978c7d711214b5652483cf13f54b3601094669e373c6c018523b94ce16145275225863609ec1d74f398f9e2b92795c1f72a19213e22a884f089d08865088d051619037e06f8471044219126a5c6110591347e4cd94fc99131ab49ad4c5790664e825f9ca0d0cc6281a39dd4cf15390cbe1bd84248443037c23884ab044220c41979420895f1dbc5594425875e0a6c228441d85a61152197c0df08e212ac19782210e521c7433b800b083a109439d84af005a35c4a8e95428e770884423822101be11c4255832f0e3a52b2212c7290e3a22bc21284af005a3caa212d52b10a6192c4728d70865f088419788a110c90cbe110871d0e521094257802f01be11c41058831065e1cec419872b0d7600fc42093f68e770884394871d01be11c425584250e560034257802f03c611dc6a892f0884b037c238864b022a12641108835106212ac20e8477084a2aec38e8677154e53449df4425806222bc16c884908a10cbe06f8221065e11c435087290e3a10946a5864a884b1844a95432f81be1a8434e8041044222b4238864b022a4b5420e83ae8443037c23882210c890b2696686e2844321ac110425f8696281a110c2c901be11c420e84ab065e1abc34f822104be315c23b849d2a4254dcaaf8a2b27c62ae212fc47104161acc020800d0016192c6b8802b04be04ec2128f3917e6125439d4425aafa0b3c9ed4221865e1a7c359940f01be11c410580410d5e003425582c90016192c6b8802b04be04ec09294f508b6107423b94b3084a088424a872d272e48ec68f8c89146629cc4ef8aa3150a51bc0e081bb0cc2235c45f82f7183532266b68ca1244908863eb80ff08ee1cdc1689397055e085c10f822103f60c749a980f3191141fea558a28884b1c3c24b849d0e420084311883906364d4c55c838d01f641fa197c0df08e2192c164800b1ae204ec255820b083a11dc1979383276622dc39884eb09d212543758424a767002c6b8813b08ee1ccc9d988b52a8d4ece33b869d00820b3c227836d29964f9a9c1c477083a037c1648471041612ac325800b1ae204ec19793830cee11dca6993b2a70719dcacd90df27061cb49e583672989566e459869d1f6211529c1c73705b6113c1b694c4865f003400584710c9635c4015825f0276082c23b8497093a0cbc33b87dd0e724e0c02095432afb0b3c227821f055d0cbe24e800d001611c43258d710056097c09d820b08ee4e0c020832f0cee550ea778aba865f1c841698455089e2004157832f0401) (ReplayFast.packedGroup 6 0x83e02d820f16aa045457f87971e46526a57fc05b15d31e84435405b80b62aea570c66d0cd6235a10bc69b0c0e17f202dc05b156d072e30b8ae080b7016c10b81cb03fb077497541cb989a016c10b8ae9039607f439c44af815e003a0fec4cf095e2ae4ade81fd0f7645ecacf87190ec2077c0eb851700622bfc0078e8500fe455257fc7bb0cee2bfa8bdc76b0e1a46349e48a4295ff567c38c876103be075c8bd41fdab7a21d4631887307be0fe41fd867703fa2bfc3b5959f0e32077c0eb929722f7145c8bcc03120ef512400741fd8cee56f45238367288e567c0fe8719066e075c8bd800e895f3aac55c949b07f60fe4a5384cf156a12bc57fc85b0fde461c29886c115fe41da10bc05b15d2072cade82170e4e45e451554478e1a0c528bcd46515720984a93855f10e228443dd82ef1e7a45e43b5900f10b604948308ab50f8a275c535834b0cd641cc586517985de567c38c87630ec2077c0eb823b0a2e0eac007803101fe01fc02e8317012a0ce470350d3a94e098210bc05b15d2072cade873928ca28ac55c81dd1cca1c643cc876b231a549c52186772b7e4d3a02dcae90396016c393940683fb426c86981fd2915016e574805b145645e410b8ab8a2f345e417489f4842f56f457481cb00b61ce4a568a2b10760f7ca238e8513ea0db417483c5207646f43b583592b3e1c640db81d1042e0c3c007833700be02bc04a85db135e39dc4d654478cee45fc4fa903b0ed61c64322864703a2076c28b9447001d46f681d91bd168d52b602d8ae9189a50e4ab49178a88f044c018517993ea2ae41e2903b0ed6038a626cae91455016e57481cb0fba501c6268a2b294e21d41ef83e713ea2ae4a4d8a4305d20f1481d86770ed656f4322864701fe0ea411d871903a2085c11190fb055e058402d94ac9c4f3e0c3234c4d9456529c55c94df15ee5554509433193d60d0450341cb95762adcade8e2703961e3c38c81df15d2075c94b85170062147c3908c4d001e044c03f805d06620c5a626d2970a2e313419c92f51b29313694b85170062147c5158a11001e381c089807f1899418604585da9c4f389c55b40e381c60e8a713cae90e4218b45158f010d7e2ae44eb89f5078a314481d86f706ae389c29c887510ee2db46db9060a1a706cc84d4d59878a0ba41d143a786ae0d844d141cb95762ae4a238ae90e3e1c843f386f903961c844eb871f14561f9c37c8a571566356441d8a7d2b761f1c3e4917910be217429c877d0e86434c43b83a70d2e04b458650d38f8e0fec4388f3b1bf641e47bc89510cda19a44b48a6b09222a6c869956d2a0945e653e83c707920c5418b81df22f221dc33b8697161a149cadfcad10c8d45e61df8a4307920f1c1ef83fb10e237ec7188a9b116645e2addca7d0fce1be4631887510e6304452183df07f20fec9d286951166233c4ab897122f2217c42e85390efa2c34869866d1a1e29ac00993b3aada26da8bcc3c707920c542298b0d03be064429380309ab30ce41b3836b148655944db8c63077e463421b817722f22db49d941cb956e0bec51589d714ae2acc50882ef06960fdc8398af7064a3cf483c81ed1226072cadd8d5910b956ee5598a1115ee0bbc4eb834b20e641e449587c907ee3cf41df83c9058a56ec46b8d8f2b5e19ac4db866714d655b454d55bd8e16037aaddcab314221dec177907315ee41e446b544795d21c84a234ae9841e2ba4adcd00f2b6f0454adac64b0eba0ed2ad8ceab157551fe13e83ae95d32ba410795b115761ed42a0947eab672bcc4fa55b184fa0ebc636cc6d15753aaea53887495d3083c386878f0e421c7c3d287b11012203408a8ae92b5a25ccad8831b0762349c045840900821ab455d8eab156d56c608a940f02d61024a3455af90b62ae2a07c45108aa06341c84ae9822a0e54ad68677281e0bec18d93f71a4e0ed4045825100821a745748abaa81f0454a0783b0ab5b045432355aba98e39dc53555a994be5696527866314a54f5e9eb8b1e8b23037c38c859103ae077c38f820f27ee047408a8af90062003c2898475106e132a2c8c0df0e321c8410789792b4a1642ad3c7d705a60aba2c8d5a30b2156963908979041e07548ba8af9298b2cac1d74af9a98a2be2ad1c881075d56863ea8822a9a7046c96cd2d9112116461da83af022a107c2068b2b00620b743ea85911045516e205942788120102107c86b041d43161ef93b4841f534c10795a1218a509c9f4945aa84f4314a1355a181be083ca698719163e56840ea92ecab43037c007959f8a3e11d43b085732b09534e55d820f2a6e534c06f871903ae2c7c0ef87fcab3b130423a54d3841e54dca695597aa861d3aa90c6470c8a04542898030a9a75484acb94d303a2566e58f87fd8c8e045401887fd001d565ea9080df03b61c62aa3c76f0ea6550e27f8644aa6f19dca4d5521841e5484636d4a718d9548690994d2a233176c88c85d2aa3b529c63683ae95df2bbc00754d381be1c62a67cccf2a45532e37384f10dc9083ea65820f1a4e533aa68c37925e9533e8188b250081532e1079497a0622c949c1c0412613046c32350318fa640c2932d3e919c13b8e3059264964b14743e88760885f1ddc1db420f9576083c38f872101be3b8c592842f156d1076204841c885f3aac55c89d714ae29f49d8867710e61eec43b85bd0c5a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49e63ca95f8a11f016c5538ab92b22423c4bf872d24f15886515961fa31a290a93ccab30b7a19dca5687c724f2295aac8c05b154e423c02d939712fe1cb4ac88ab8ac3b2ae49cb959194d65644a84cbd714ad423e8478d1d101620243b5867700b625fc39695090c8e1914b0dc13d2c333e242ed55098cee516455c9497a466216aa2cc6e70276191aa24d611001d423ea8480df0cee51248478ab8a893191c322851715a2176a847d4972a12423ca24923328b1576e7ec88d6a8934c4c06f86772bb600c4a2486772c32003a847d509292e19dc4bf961b0c8e1914089908eac3719dc989800f2c2e58669439611964a5842989c00d2625585e0e7937aac2b392c2e35613801e584602087d329e5583e4598b4eac1b289c62889f0aa1319dc4bf917f2c1a003c32381191a425424a2b560d85ae07341268284ac17005426e560983160102b03ca6b13ea2f644db56058706064c22c56038a3e261ab00ca2b16b6290aaffc8b303162d3aafeca1f16b628daa4bc677292e1e5497654978cee525aafdd2770061576e2ce95daabf30b5c12781d9050925fe4bf8ab6a6433324990800eabef047458f8b59076e1ac412a8040aba73a6cae4c3ef2b9156de0ff83369d8f147cace497f9d8e25fc62dc79110d525fe02d87371d8e25fc62d880910163474ae993d91e0256dc51553d9a0c2022c9ec55d38c1e1bacacfc13f0bad316e62d805b0e6e3b1c4bf95c52b3e57dc78095d3145557de06f81cb10e61eec43b83df1b0e549cab2836721be36646c693deabeb101c6c355d390ee0f7cae955f3a0c200c2af5c0170425574eae28d86ab3f037c02d95d10e6d316e02d87371d8e25fcae2867718b64e94300959f0f2a191c56885d6ab3f016c39b8ec712fe037c33b8c5b2b3d57163c985170b36127c2a453df8c8e45fc10785db2a064f7a62dc60f0c8e44e4164954f22fe202440088b30276056406f819529e617545eac07d001d25fe763805b0e6e25fc55395c517aa1e4c28b859b01be15225eacab914d6133c3f395f314862f5454d942b18ea300c43988771d221e243c582992ba52f5645995eb18b620343fc887724aa2f5262dc8b30b3e57ac350869d18b621caaf9ce2b145621dcaf8c3df1b0d57b628b859b0a91579e47195d98d9a575e4b485889f3f016418d4f8d8cda3e7a752cd1d28dd380e3e982d30812495422a4d8787620ebc08a95dc92ff016c7638737099e1f9c33b95d912fe575c4eb8a6b1536361caf68a2b1c061a2433b873d0856579c6318f8d257e070475255ed8f22525aaf3c3df247255927c6c689257e21d41598ea5052e412421c8f8d03760844361801711a2234c7258dc91615361e1ae834b178a361a4bfd5d900b63b1c39b84cf0fce275c5358ab912fe2a6ca1593a518061a1c344885f0f121e2caf395ed2bde0d2c7b655ef9d4a21d41468295041957b60dd87010b9e171c09a8bfcabcf238caf38b0c92ff19dcaf58a4306ba25faaf5c59f1bbe22ccaf087d10fa657a6020818b0dcd377e3c980df2bb525fe35f8a6b0e7a133c3f3862d085646ac8f18ddf0bbe20ec508934d10ea2db4af580331a0e1a6441595e912fd57ae47687cb20e6264c41595e9a7722c2a6efd1e314d646ac53e86950d2e16a49678b0b2b8e242c4ad82b307de10e443a8181052e084406680cb0b96377c97b52cf94d6122c33592cea3c71e2c8f155e792d204c42c486ce9b0f28fc50186831b0d5796343868915ce2c2c33483d310bd578e29c8702abc3167c45995df0f2a3b7aaefc0310322532aaeec24f0061576e3c99188a3770f4c8dd885eabb3016c55355d7914e46fa8c4c5170a910ae615c9188abab14dc42d51a987ae46a28b7c66722dd574e0148b0b12e22b9c2c490c30d99574630785d2987711dc61d80deab9f2c2c8328e7315cd573613d91faab97300c3318c751e6e4ac442f55c9a356433a763cec71565571e34b8ae716165706336904310bd4ee624587890e053b1e9dc805b0e6e275c5538ec72b822ae4ae2d5c510ed570617d91731ada2f4c5fc81c10a6a04e44a1c8cd1286235c43988770f8e41e46fd83f107b13b1e55393970c5a570455c95c71c2e4e949cb8aa7178a290cae28a6b1eda40bc76355c790d2202445380df2b3f3dcc9d24ec790ea1f245b6835d17f642f4ae3876b0ef23b1cacf90451619571e5fd8b6d1ace1c1424190ff118e049447387a72b3d3b1e43a87c916da18b43b587792b3e3b1aae2cbc507be55941d881152b871e9c43555c18eea19dc8b98d6d17a62fe413981bb0a6a04e446f802911ae24a44b395bf166a1d543e4907904821a5c34483bf14fa2a6c52186070b3e22cc37055bf8aae4172addc8b3176f064c5db53b980b64ee49cb89d713ea2a9c5ff9024ab3f1a246008a9aaad30564aaac13b0329550e2cf86070dc154162ed86170eed4ee655c805b27722aca763cec711d94ee69cb89d713ea4ee455354df838645caa56d54316692f964fa8a4317ca2a9aa45c58514ad45eeaab8ab89d0b16740184aff86ba0d7c4d0420f8106176a02dcabb00b63c24742805b15fe083c1b383150e1a21aa57fcaff00b645ec107886911561c9ca53886b0ed6295c55a8c0f1535511e55e8a9d1c3a1fba107c20f15fe552a8bdcaff041e016caa5886911564f2a791ca2f15ee2852742caff041e5192626c6a10c8d) (ReplayFast.packedGroup 6 0x2a6c4fa93a514fa21cc43b904110b634347ec87c50cce235c586895902a617a42f685b30971138602d82c30e6613841bb873102962ad455c877f1eaa2a6c62f88772082216c1ef86672432437c5158cc107613d56b18963c84430b0c0a588b509c2016c3988733202e2ad462f8ab90efe2a6c4fa887320823d5442d8d0d1fb21f141b6866704413d567aa86ad0d6221dc02083df27f5405e1bb963d0c02175c2e9808b093e3d7ea7b803098bf2ae454d877f0d0e1a2462586c10cce19a43fb87ef10ba0a3c1378b0c8297016c55384e10586016c55b87310e662ad455c877f0296317c7af89f515722ad43bf86bf0c5a216c42e8fd9207621cc7e88877027228ac3e287c307be33248cb89b7202e16f478a85271b0d465e1c181930c3a006c07e80fb089e50a4167924f22fd3d7e02d82c30e6613841bb8731156e2ae455a877f0296317c53e885b10ba21cc43b81390f8a1f0c7af89b7202e574406f849f29ee1ee280bca7d14d64b3c73b815301322c345738ebf26413d7e1bb956d0326187400d8a6b1ebe03ea62fc69b18be27d47aacab9156a40ec7e88877145645fc1ef95f698bf1a6c55a90171fa221dc1ef857f178e317a0a5cab9156a1afc21584cf040e18b40a58a7d0d2e1a543bf885b10ba04e490587c511c624ac4bb91970b7a19bc0138f54a32f29f434a86970efe216c42e920b0f8a238c4b48a6b259e571c2c391968297177c55c8ab50efe1afc316885b10ba461c90594a70f8a21c40a588ed13ea15fc0aa903b2c7e145c51595f51421482e09c87f10fde21d413791450a62482a0a5c37715722ad43bf885b230e181c2ef86770d7e18b4a5387c52a9e23b4323814302aa052c020901714d659144db8f6d069a41cc067882b0b8a1c0ab22c2cf0326006c07e844f0812500a274c6e309d25742991c1f72645590e014964192fa19c2b1bc49f2ba1405e90095d12c6e405a62fcec718be57de66495f7001d58fe1a08be8a19f095c0da44e18586016c2708aa7156a2ae45218a9b2c7e1dfc8f1885b10e6410443b86670cd21f14867563f95362ae43bf91e310b61b0433387ef0f8a5792b1ecab5154e2ae4b1dca6b2856312a270c2c3116e016c39884e12c7a183cab685d70ba6022c2748fe689c31afc161805b0e62133c270869b156a2a9c55c8a43259e58ea270c2c300b61384b1ecab5154e2ae44fa963995ea290a270c6bf058622dc02d8731099e1ccc55a8aa7157229ac5218c4b0cd658ecb1c84e0ac771dfc5358a7d0b522d9c8f1885d1fe21fbc3fb87c5085a571c43b5639963e58dc323811526f544f609f831689c3181ca6586e109c2085c89e8646ac6f07640e7959aac6b16643705633809601d2797c8231e5e1d92454c3cf1dc121b6454886d08b206343d356318c2e4572b17c03103b24f2299dc8d71c964cec45f42c385862aeab16c24b03a64bbab15c00105ea06841d183a907ca042ab14c2a50761588e16987d324a957fe16d8ddf2c4a583caff8b7b032256d4018561d8b52281ab05c40908a9170e2e1882eab97002404755b586ee076411742c385865646434880910d54cb6469960aa65703fc619532987720d4c21a508f94460ba44f6497f944e0ba44f8494382b201022a9d50300810b0e02d8aa71572016c4bf872d211e0b0c9948553272e295c5598a2b0eea302c9908bf920760f244a1532995722a9c9cb8a57156629f43ba870518164c845e98bf91ef204e44a188d7037a0bfc45f85b5105d154e161908f12fe1cb402d9007154e016c2a98ab9072a4e5c3168a5715662a6c3ba870518ea302c6b6932117f221cc4a1847d1f321f243e381bd1242258412085070ea94c863c58705212f09cc42e5007ac3a2a9a161c2c3156d334e6649321001e347428f90068587016c55390970586423c439887705320f7cb14897f29de0b6c55c8a2b2a4e2a6c6818fa11f8a0db47188b0d19a62de284bc2c3211e21dc4bf83df2a4e572cab24f6993ca38ac4f34f0b8ba6176c0458d1d00624f7c16b941c8aa715fc7c48f6885872ae4995932d2c52154c847805b12fe1cb410387e710e621dc1ef82992c56425cac889f514fa2a6c9a68a431fb238c463a8f99063e0f3c1a983f1161623dc161892d0aba4ca478555918e5a0b6c2e986290706113c07485daa12f21cc3dd887707be3324afb800f0a3e45fc84b8c88a65b154c4bf872d00b65644b15932d27614cae2a9908f00b625fc6ef95b515721cb4b158ddf0d7e16f410387e70c5a21cc43b87bb07be0a642e985ff0c26588c4fa8a7d136e290c7ec8359179e2bcc29c8f15265634044168b66ac57037c7c490071a3956d693c95b4ac5325fc3968a56ac470b6c45984550dba0644752532b879e4caaadacd872bf600c41d690612b6a037aae5c36d05b6588a2a9c73d211e016c4bf872d0fce572c52b8aa714d62ae44fa8fd9235221cc43b82992c4e235c4c887cb0aba154c93e5627981620a48d3532b979e0fc478a803902664caaafcc3030b95572e55c95f9211e016c4bf872d2b96295c5358a2b1f8a21cc43b83df053255941fd962528562a6c2bd885eab970bec3968a5514d228a443b8e2b07be52f4b128a991c92572a90ccfc52431589616d83772c4722cc2284ddf8b3a377aafcc97f24f2423c43988770f760f7c6c3802d26b1564693c92ec97fb173c2e3807117f9)) (q (ReplayFast.packedGroup 6 0x175c7c487370c8a1a7ca9d8628845b089406f822d20c21cb406f805b1b7e3a9601795869b7f1f3c01892791e164ec435793de845b089439b95c5045a2dae9ec8030845b016c112873701be1f3c6df95c50f9e176c57d820f27be53d435a851f2c25089602d8b6b1012203468e8795044a08b41bb913d169d08b63e7918b045a47248fd87690a3a0104695c4152b4d08b618d813d221a2234323422580b61f3c5b588370f261e5468e880b101a08b43968ea5044a00342648d31039e0c6c18a94f5027a087c3ae957e844b34ac11255a994be56a4afe553b810a5042752cd87111a4bb2116c05b258608b45b5876b1d4a54eaabfc6470d6a2234abf553b957256bc8efd61f29f93a963c987951a3a0454afd8b7f23f60c5418d808507252dae116805b0f9e2dac44e918b2c223a9439682db1046477c0168afb0b41477e8ef9586a317105c7cfc6b511213a9602d8b6b1d4a57fc015931303c654ec0074ea596d6037c39b95ed00b622743e78ea510321654b2380310f9e1d8ca85827b1f3e462ab23c37908b211440c38c84abff10346c38517189d578654294c728c328ec5ad8a22a32b465453551df8f9e39e40ec8b250ec2542ca304b6b94d62dac8ef54618a3e003c7cfcf9f272b0104905c6b50c8d3cce44688391e65477e02d822d2586465655c942b2c012dae02d87cf232a00b401581151b0e57ec849842128c2095c9eb8b6aa32b016cac3927901be016c3e787372bda00c46dfce791b7d460e058800ea2c328fc5ad8a26a02f01ec007422d80b61f3c34f889b1bbe22448b08b2527d21d8c80b840d2bc2444439b8315045a57fa8b0c80b28b2347280bc89b0f9e1a7c7dac83911224a549f487630a3e3cce3239503075a108a02dc05b15753b1604391f89d3f1e0446b90fd061a392c38085ca9b7f093c5ac8f32995b01a4581414ba9ea176a02dc05b02962a9a2fbc3c104da31ea0a5c14b156d0b0e416908682970b0c02d862d24161dac55a814b272e529c55987030fde1fc47128c1910ea14bc5bb914520ba251c769414b995a27d42fb89b705862ad402d87310296482c3b58e9f1536477c7628a6b1b7e21cc33b93a50c8e1804b204dbf82960b0c905805b0e661cc42678cad0bee27d44db8ab51d3e1dac54d91df1d8a29ac57e81250f761f146df88290dde3ed453e86010bae1ddc09f86472032192c43486770d621d7445d887700820f7cabe4fb5a29246545a44dbf93ea2a6c8ef870518761c0c0e28f730bb64e943bb864720321aec0a18d9f1b7e2c32762ca9b0f3e2bf41ac8ab500de43f47da8a2b022a21a497688bb0cee25cc50882e722c241ac8268c3904e63b1274fcafd024a27d44db876b10ae18b435f901714d6183c2eb95d1207a1ddc09f808108ee1254323864b1d3e1c24007869b0eba06dc9ca8d64a02f0d640379017105220ac8c150178e0a1c0c0e29016ac831ddc2eb52cf8eee4d1280bc48b160600a4b208e969f6b0d641748d031f922f84820904d187209cc74c4d11a46a16942b4876096b3093c8ba41b3854606cc10245f780b60b0c39987310296405c2fb8b58980f4e94a4d4b599566529c55a8e25183213fc60345f79f6a2a6c55a8383099e17dc30b860d14d64e9453e85a90bd202544358afd031a335402f85cb090641049da88732292054c96745f79f6a2a6c1c1801b0bee4e9453e8b5901be30ec57e8829031a17a404a80fa96b3174c5358e770b5202542f380fb096205bc68845f79f6a0e0c00d886b0f3a2bf40c680fd01f6021c09e8b590b4a192c3238bc70bed3ed61c1801b1156064c30e94cb1f6a1a74350915f26920102afac6170ba5405e1619017294e57d443993a52c8b20ec9f755f7905a1722afac2c300b61cc42679017272e2ad4a53862d0d7e482c3b58ab317ea1fbc439852f0aa2161c3a7896912c24172ae3c1f9045d405e80b8ab6a41721ac0a5501782960b0c9059016a7f70fb4b1f520b995a052c02d82c30e621ccc093818f24163a7e52189f52aca28ac1a983b905d20c2c02f8e9f0281482e0c7802b005a187400d92ed0cee1a6c34e86a124160dcca43520ba2be010420c8d8699cf290c1a989f481c70f9c1dc82e901c532b60a5805b05861ccc65683772416052c656805b0586339c39952cf8f8a2d22673c377062a073c18b886b0f3a2bf43cf8ce71a5701fc5b594f499cf045469595fa995b052c16190170296016c1618731195a183c2eb95d10116049c9cb8c3a995b052c02d82c30e6632b4a53939710d61dac6558705036e4bac657937b001204747fa4cad80b6339c16187330e62052c967812727f632b40e7956510ee41de33b917f20ed32b69758cad0cee45fc43583150636087c03f813d001e19243ae81b4a7f700b40158d872bf64bb4152924ea59f0df48cb812724174e5c90552ad8a1e144c266520b90d61dac8e651978c3a0df4042818f1a59437e4359411010a2bf2673c14b00b60b0c398873319ce052c1619017917621a2673c69b0c8e339cab695d109be085c41d8eea99cf15fc5e38ab5202e20ec67350178d36191c2bf8ec70a2e21ac3cf8afd15a2044c956831a9eab07640184ce7a94e13fc71295951d55052e0a58aba98bf261c97644e190ba0bfc673422190ba46ac41783d111b6068c48b81c68297016c553814b0586016c39884cf04422ad42708ab90efe) (ReplayFast.packedGroup 6 0x115422883791982191a9b3d51926ce1c627c3c04108aa3e1c22855198c8e176c373948182b2500a9b3c1b7276250e46d985db00be547a69dc05b1072226c44e8d3b15723cbe797960129fa2fcca9283e126cd34ee55c805b1072079439095bd0e3e20dc44d88090e324ec46d99439036e227469d85db00be0c344f289e307c2279a69dc05b107222747974b319572016c0f295bd2a3254eca4088370e3e2cc4aaf8417082a34ec322859d0b2e3ccaaafc3df10723cbe32380ff1d13290c5158a11077e3cba598d48100b6546441b81e50e3e188c7449233082e10543238645280652ac18d81df03ae003c0898b30aa93143c0184e89906e1c7c39083df2abe3a2441c8a7d082a105c010885b0ed601043ea95490c89557e7448d76aa93158c41193bb0886457cb03553b8f9e1e3ca0755199572520402d889b113a48ce91996009d1353f474494d393d6198c4f84e899d122e42a40c1e52b7a516632385db2893058ca01540fa7d24fb63b193bda2221c6299dd0311a3a04548494cd396321f5c20f93bd19a53a9628e8c5e9a471e4460a41e583ca2ada61dc16304590796553805b1d4a0794691869f178a30ec206933b156530ee02d8ea51a4620e461d883703ca4e5c9ef93ed0e5a227434f883726762ae434f883922e606dca65843f14fa0c54a1c8c1b1ad54fb634f889d288a200c2ce85972316224432284151e654f7e5368a7f145a497c5094d239d4a2f14752805b1a4610340f293970c5a2acc82f8ab8a6772274a078ab89a473a945e28c3b00b620dc0f293971a464f7c99d8a3314e616a441782ef27b320e450c533ba96a2f4a691ca6d14fe2b0454e92932abe28b49dc85a910b6120c7d0902d0f160bd499d4c3b954e4f6402d8ea5113a30ec34f8647227219147c48d231ecb1034a694d2380b622744348f65157130ee752805b27da4f6444e886903ca4e5c61d8ab900b6103444e8d23281f52b43dd8890a7db016c752889d10d22ae402d8ea5113a07949cb8c3b27b23d94691c6b30d6a010402d889d082a0b4c691845108aa363407385da9ecb52b43dd918b0459267e1ab899e844314d4139813920aa3c542df82209d4b016c752959103ca4e5c9ec8f65154e2ae4359862d1656417a7b2d3d900b63a940f2939725863d9455353df94c629e49518a84a7b307945594be597ca2aca9cac2e71dc14bbe559929595722a9c82fcbd31ada2fe43ba91730a6a04e413983af11ae08ec4b0875120be1d527b2cab91ada2f4c29a8bd317f245cc13981390eea0e54a56864509fe1d540d082931eca0902949c73b158147ee5598be5157147265208a9914f6283c44389b4a18f292c5518a19150a221c4df4c4f989e29fa4cdc99b14553a96ac88ea49f6b2f5c5354f9f807a00fc3ea842311213ccea5585229e5f0bbc1d24ea5957207945538a2b15661dd4b0f4ddfab26154a627ca45153a26e4509888782fa43e2406ca4b146627f4112c3b906a60ba477041e580b61f3c11281e51012203468e8c4f110d36fe0c886e6989f016c8c58c4f0d66010420a883908a21154a07813b043e192c3ae82ae9a47016c41b910d0bb6175c27586290e6e063468fc38308ad313e8c58891082a5142443c1e51a3a221c08a805b0f2a4bb457d864b0d6a4ef428f804116c3107c664800e910f07943c8876b044a205655c85538aa64fb442e455393ca2bcc50e41e583ca347c02d87cf03ca22748c5855301be377c57d822d0d3e205402094b309e2174a40ac05b113a1f3c39b8d2305b6208a116cb610c8d079602d855303ca08b435a869f0d66377c3e780df102a5844255800f189e3e7cac348158e6e168441182d1008108b602d8f3303cb154c06f805b0f9e20540f28737045a1acc35a88872c2212ac8c48041001e36fc01880810bb536fe40b8f2f04925202116c22d102a154c06f805b0f9e45fc32391891b7d079602d82251136154c06f872d1d4a1acc35a961103ca12ac02095c5001e3cbc0188f9f822602042ea81410c2e066a797c24925dd3a962a995c5045a037c02d87cf22fe191c6dfd50316c3500c2ed455380b61f3c2a9872d1b7e227416d88231bbe2d84691cd230d6616826efc02d1d49348e3e78891252a2c946914b618f9e227434f8b6124c222426dfc05b0f9e36fc2a9872d1bbe3ccc35986b500820b444118f2f0b42092401695869e671f3c44892950ec64fa428b8f329bbf016c3e78dbf0d3e377c7da4f338a3e3cca6dfc22d0aa61cb4112805b112a226cad48dbf0cee1ad435796112bc23de4255800f00862ae46bb94fd26fa4fb442e878b285627ac51c8a6706a62d1c9938f988957147c2554dbf8f9e2c943b085170a3e191ca819371289108b602d87cf045a1d8c12a8b1925d9154e112805b0e6e154c68f8bc51b7e2274ac393130f9e462cb0888370ec64a4c12c88e9112252cc169800f0cee1a7c2bc910d00ba0254aa495ab1e171b24b064dbf8f9e22748c58edf0b2a546268fc05b0f9e10343b085171b0d154e02d8c15044a154c6df873701be016caf680311a3e1a7c44d859f28b1347e68f90c69b7f08942a9805b2b0e045459290312729154e02d8553189f1f3c0178c4f164a1d8ca85851f1e663e7c020455380b61f3c73c81e5005e4bbc12487cf10fe2c948bf85530c8d08b63e79274844b016c112822d1a3a20dc045906127b2))) (q (q (ReplayFast.packedGroup 6 0x13a6060805b23da13a2649c5352bc513a602d80c109d22fdc51595010c8e03fc642c9f51866290a5fbc83900b513a6323917f15f619144358afd0eba043c089800f008208fe0fb93dc843f076497540c19572016c0f28bf70e72087c06084e91926227c515933d0f762ad43228647299613fc2b7813b023e002c02185230a4e51e45598f9719ea1dbcaa381390e9e08fc46b86f3117d087e02d81e5043e03045fb8739190a34c444f88912316191ca659403087e0c5a698c1e509d2324e5158ab515661dbcb0f4c85945656f441c8db3237a27d25fbcab9043e56f402d8839145628445fb81dd0e321dac18a83772c3d2fde4fa83412379169ea01864689d3016c27487db0182087c6a295bd0082169c4c5871904f60754584880289d3030410f8bf709d22ae25fbd5bd00764fb43cd898a89d3016c060821f03ca13a439c8d4517ee1dac386900f0c8e500c09d94cb0636227c2a94bf78ec2145c28f8b6ba8ee191a598c7d91a71262e945864489d3030410f95bd09d245fcaa786450c8e145c94580310226010400781d125ae546a060c98b03ca0304129c2531571030606081e513162cc494d80c096631f8401d821f2b7a08b24c5cab916d6087c4c587270182016c3ed87d92b7a079441c887d111601042d3871922224c1c5848b3103ae200a598cdb3166253f48de94d296d7016c10f95bd01821f643ed898b0082169c38c91110ece145c5fb81df16d52fde77b95050c8d2cc67c38d769317087c06095bd00b61f643ed81e50e723c2c26589890082169c38c81d11007390c00745a7a01e1d64087864889d3076c73240c19572079406084e904a752d4a3c40c180b6087c41c84e90b4e1c9c7858afb2b7a200c06094fd0c8a191c8bf851704a600eca0194770ed61c3481d831b29a5094e9f6900f021e0102060c85b0ed61d843b193ed0e32145c28f824904a600ec4bc94770062003c03f831700ba0de4060480389d2079410f805b2b7a22f4448940f0ed61c349b489f50c8e512418d45a78b4e13a40f28739043e52d4ade885b0ed61c640ee946a8b4f087cade805b03ca169c274880324c2016c10f95bd03ca13a4401898b00764fb4943900e931756f40f2873900b6169c78584cb1312010432286470a2e51dc807875d027655f2401c839117a2244a07876b15b2550460195448b4f00fc28e88030ed21d8412c8799001a169c6988837099113a602d81e5043e56f427488bd09e3516444844e9843e016c0f288392b7a10ac41b8b31045a1c9cade814309e22a6c77b86470c8a176c30b810f02321ddc27480310a82144ca33871889d30bec6ca826309d2077c33386690e321dac42e905513ae2ad453e8a11156626dc5858e7b05de2c6c3df935089e33bdc32384f109c6262a598c05b106e087c41c95bd276228444fa8341237a28aa4c5c10f201e262c8c4950289d3216c3b584e90e31200e28e898689d3077ca35421f9572016c0f2873109d2087c598929b106e1eec40188392afe2fdc3ed80410316532a5fbd39727d6565c9ef4b3180b607942748891166255fc8c58c849663016c2748839112220dc0f28731043e00f401f842315f64fac9cb88032996191c21f9403062e50e44fa882f20764f1a401c6472992532c0ac8802843f2ae40f28bf703ca56a46498b3100b6079441c95a919261f6c020888b09d21ccc950917f0c8e191408c810f02b2145c3af800f00620b54a86821f08ad4a860f287310c8a1d6406f85d30c2e4ba455a8a4314564a845084c9380b613a44488c93267556a601e933aab4f4fac42d55918a3a30d2ac3d29b008113a655c805b09d2227c0f2957f956a2a9c5218a2b2abf1dfc8c652b9955628a45208edb141d48fe95c885b10be48fc3bf83bf148d13a62748ab8aa4b0ddc18b44e983ca13a45fb551f95a2513e1bb94f697ef2ad4b1d8aa68ff34f3c5fb8a1489d3079439884e90f5e037cae887f896631f8401d933a8ff3079445e84e90f5e037c398873300b64cec20b86470bb6174c0ac86170eee0ddc2278223062913a60f287310ff2191c307933b02b213a23fccab900b6079439987310ff222f45988ab5154e28ac3bf903b0c8e19144fa851706ee58c45b58cc126cf0b54227533ba89e08b2598d26111791fe602d81e51662227c3fc93eb24bf588455c4f2f94860efc5154b31966207943fc93eb272e016c78588391e5e52d442d4f2f946629cc542925f14313c2e41b805a9a772b1c5578c6115812cc60f287f90f5e037c01e822c9007191c30794030ba91fe657d805a83cb079455b45918fae105444841e583ca016c3fc88030d661ad459885910f6204540208c15883e0ec2598d33b0081200e02d81e50ff2200c2c895ad0f61200e3e7878f0ec6093c97647f983ca016c401805b0ff21a7c0f2871f0d6a1acc33b87212b7a30545988ab91a763c2c6428041296a0b4c42d876b08aa1144a5983790b4200b40cb4f0ba96a3c2a598cab90d3e1abc35a86b3166232142ed85d30c5203b407484529e17216c78580410ed615e4a594b318d3e1abc9d88839166134eea5a9600966336d46bb8553287221645984c1580b621fc3fc4b319dc227d23fcc1e500b61fe4401c7a118291fe60f2871f0e4256f402d8b31107220dc69d88910ff2200c4029367157222443ea87d710723cbca8cc64712861b9a797cf2f1f0e) (ReplayFast.packedGroup 6 0x445601f928ca0bb14a482e447188e24452b1dc383245958867c0848eac3f09b413a8beb0d8a1fda739c3e51ce5584e3cb8714a9cb05d43654b258f1e2c92a65c0471b390dc61b88fdf10660dc494894e529962aeab06d397105d436625890d89c0b4f3c54089bb27463812b03d415142157fe2a087b2abfb15ac27d55df904e34d42d055ab914221a2a65d4cb06e1332e6658a6286e320cc1b84d2fa43e077411c8235059e08121b8c0c106e234bc1bd95ab1c160c5c0478646ab5729f441a92272bbe2a6a604c5b5181134be41a83711a5e56aaaf6c5352c8534be53e8a2b0182382c4188abb287227d450889b707ee34baaefc6832a4d56ae4189448a40f22bc87a82db09ce209a1b8c3711571357630f95aa86e320d45158a4306e24654aef8d5d2bc63fee5088ab5240e275a6aec831018222b4af08a2b148620d4af18abb1aba3feaaf1c1dd06fe0c527fdc3e7077e10d48c6887505621dac7fd55e18c3e0e0442a55558dce555432455df906a577a7a1c78f0e261c54a218f42abbf20c45158a4313ea2aec50883e10c1156ae1c48854ab531ec438994430c89565eab58345134554160eb8b3aa7bf54b488887669e9b05040ae819a86e30dc455c499b8c3655fa1b8c83306e1182619d8e9a86e32a9c515883514d654141b886091336295c24480c11c163d345084e0b9162187c7054f4d90622aec1fb8a7d14d626dc9ef89d716ba27d4323808f2a49266e45880c10c3620c442a8abb06f60e14a034609954e28ac1b88ab52abe290a1b8d505115a182419c8a6b13360dc4925837b070a0e1ca1c90dd145227cc7a689b4a1bb27d44eb89b721ba295a4cdc833106a28ac30483391486284453e83e105de2c6c4db83810712266aabfc8ad0b3e1b82304c609145543761aa90dc8c1355fc41a860899e30b6c11b8239035e079c22c828319e11826a8280c1115a215430488310c3e186c00f86dd13ae284455d83f727bd1b7616d8237047206bc10282ab0552209436e8456aaff20d4a8280c1115a2154304861f148626dc5088a7d2afb0f841a282ef163555ae19d833f13515416a82963caa8f0d4474d5545891235b2a82d195106654145158ab914d62a9ca5a89f514fa0ba4a99c5a92059541645780c106f621543238c8524b30c5c047c059027a023a642c31701d2500c0b18452964f20b459383168183321406092592997224c434544994562aec9f6ca9b14222e8c53e5259aa0a03046428fdf14562aec50883f72892507a6a5ca6d14fe3af454e4c85990a03049f68a2b1576532cade8725297e352c03289f49a97532c06093ed2b7a52fc54d8d4b15764964a538c1129c3180c53e54cb9a962ae455a8a2b154e1dfcaab93ed29c2532c9f6c0c110624fb2a5dc83914214fb69f689f51a962aec51580c129762a9c3928dd4a9772ae45158d4b295b4dac55a53ed9a962ad4060925915664fb4a5d8d4b15762ae492c8ab3294e52b455353ed95721dbca4b533b98062a6a92ccd4b018254cca5d8aa70182352c5158ab92a664cec55a877f2c3e03043978d4b1162211c9f6954f24b14cee55c8ab5154e1dfc39a933b2c3d54ce5158abb2a0a28441fb80c110664ed2a82c8350181540619e8355134953c61548204a9c30304397941b238a0302a69d4f11561532e6a587350182532c06f849f0f720a0cab554cb9a96030439a86150ba552fe30885d2a9771c8c42088470c8a52be37094818ac614f42d1547989122982a24c8330181503e13f831aa7db145c322533b8c3622c41bd96352bbe0c5413d828304fe1d8c3b3845108b20ab428e96089a9703044188abb2676352c41993a527bb20d4a93533b818220c49ee8833145627d4060871d154e1ca452b8a6b09121cac53e8f0116ba26dc99d899aa7bb0304394883115761cac4eb8a2b00424f744568833106a28441fb93df0702187c32386e526a60624a0180f8a7bf28ac17789b7069244829eecab9018220cc53580c10e52295c54d871d154e12248648a7ca6a322b4394872b00420e1c0c9861f01f61ba48af816729754cee0c9861f05914b5e0c9861f01f6457c0b38452a57b06bc00752a19746273a943c17d01a9352e32386111a9652042eb5261a9c2288269cc83b14f932b62878644990b20c40604bf7a67a462a493c33d13f503060608ab6900745fc40144e980e232b2172c0a3064d030602d80c11a72030402d81e509d245dc4938c8517ee0b92386d06125a50b96322864710d247b444092d3005a00ac087811305ca21ac38692610a4600fc57c825d2785498600694bf2955321602d80c10c8e03fc8bb892723da56f441c8c8503ba1c645aa813d063546f653f8b1b1371462654e817d137132165218a2b14220f846428a2a9fc354cc5154e7b948e3184520492783ca1ccc27493970e62030402d892723da20dc41c8e7b145629f453585a92a653e1e5228347142539ee32394af05f6133c10385bd2676176cb18815900be4ba4443ca7d153628445218887257934c65138a1d1402288c44389a6924f079427493970e62030402d94af10d2191c44c80ff124e20e4a1c88371a6228ac73d83b91472306c51d4d31945650e46984f0b807a3f8273dc9eb183627b2721c03d0016146408f864c89d303040f284e91e121cca69cc87d10d134c6a8083a4924f54142e94289886a10dc1448145124d)) (q (ReplayFast.packedGroup 6 0x22b43958d5d003e515434e86a100820b447a1837f10aa08dc36882ab10493d0e11587a31c2e22b441a872b1aba515433b869d0d420104aa383df212a59343b595311e8628e45398af313d53d0e5088f432db64ea2aa3c8ad2a8d079e14181e6aa8f0b44395949119de551c1d8545584565154168803b0f4622b43958d5d003e20d45d68e172dba42549aa964d19de08cc14192ed0f6d5b7611594550f4622b4168872b292233bc3239547822a50ec0185491854e0ebaa2ac7a3045622b43958d5d28aa01042cb95a8a8ab5b2c3d153a9947627b4aa389ae9e872a14a4889fc975b1e8c11588ad0e3a20d4a2a869d0d424ea47a180412dba2eb484a829f054a2dcc40f87a52bf52eb61d88115011e1ec491280310b3a2eb45b956dd8d421c74456838b0da25b7484a96e1853e20927a1d3a90f465154350869d106a08ac38e88ad2bc23d0c02096dd212a0a7c5b9881f0f62045432594430a46003471656ddadba04549098b3cadbb0edc128864b288638b29d4c7a328aa1a8434e822b0e3a22b46ae801f00820b445b996b927515b6e80e89b6ab531b9cab48646a8ab515411547fd963e094412387fca8ab1c7432381152b514ea6168871d0f6200c4b2681db245208ca115c7a304560dc29b9c2cb2c1508ae3d194550d3a1a84b6d88350cee4ea40208a6b1422102453e85a926e622c470583870326187c8af87350456115a9d4d4550cee5b749d456df9c160e1c0c9861f22be1c9401053dd870e064c9ee56ddadb65154b4d87a30d421a74a138d86a5af22c41c392d6a1bb437455356838cee5a0ab6dc83528aa5b4e33b94afa90e2aeaa2ac7a31fbe52bc53594552da55b6645881930c3e1b92b69d39727d6542455354af8f465b4c45894aeadaf007c11c54af8c8e191408a9443162a211ca574b15ad9e2c5438956d5870e064c30f80f6ac3b587450454558f46191c08d9454a4130b9c90456d38f464c2441a958928ab2c7caa792ed28aa01048a39264ada3430c21b56cf8e2e0a0c38956cd9486529c5d0535ba6b6046c58f8d65001d4d6e01d803d26b55b2e08d8c4cad932b243bf8ab0ad8f01bc18756c5823a5b0eb148040aa8b29ac5538ab32a8a295ab60c33f18715afe28c8644ad7b0b44b5dc1fb046d5ae608a9629ac520ed2b5bc827103a0a8416e56b58eea27dab59c85f10ba4a4c3ba937cad6300a44ab848ead5313ec27c85430b4946268c48a44ad3b2a6454f8a531f8e2a728c4ca9d2312387436649c386760d0c4e14be986762fa2af8ca0f14261db450a47a390661e8c53e52a395362a9c55992a3157152d66838bc88f471e8cb42837b062e017c948920794d652d460e47a38f465a149488a9b14d62ae441a86630b5227d45538a1105ce40b23d1d685107e599c9038d5103ae077caf8871d115e0cbcb4e93f72d3e04743d187130936003ab4ec1df164a5aa4020520790625a14af89291107e599c9038a9b106a2ae44fa8abb156628446088ca911b1481e38e8b252d1a1e3c8188715240e3d0c4bc849722ea0104007840b1991481e457871d05b6481c5e18826abe320c4b4e8831107e599cb4d8abb2be24ed2b57c2f3118d5ab6b2b8abaad571c1455356a99a4e4bb29abc7d304aa4d5a596cb2d0f715a9e3d18cb6ad4b00b401587b4ad47075c86756a18056077c59e569f806204549fb569d9576529c6088a9aad371e6428b9574ad330c5418b81df010a00c2b4bc71901be1c523f9c4390d8e1fcc43556958796367ab49c3e9056e10e2b48c585223a1fd2b47c8d111ae005c0df8212ad1b1c74750568b822a0edab44c6652d0f05e4365568594fa20c454d8abb0d065a0e55d8835290d5a0615b87f0acff0104b3dc4212cf559f657d9093965659ec0208b6196c20474849567b82363594b3cc03b0d6a518c9adc51f26b52d863ed825516c2147c3b456778cc62f3c521567590ee0f7c664460987da1822b39c61b0e462152b38c459053e114ab37cd1d27994f7630f915ea28322b430d859f10aa45048ad437186e21a7c55d867727b9599eb338ab69753198c5d490c8acdb487c14ec239046a0a74102566b82fa05ec039566980be0c5ab33c3710cee20c49ee8aba9263153c498566591660b4c3c787d3103d598e1c2872f10a9598608981408717215441a838a9fff186c7ff565f8c36167c87a80af803a456a049c8b11c16064c1c3861f2caa1cac010915f01fa03ec057804101260b4c207910c99e30e1467890f4975f22b4394859f175d5936168964cacbb1e5cb09965ba2221d8ab2cc825193e207ab2bcab318262ad2b2ac3870c4241f2b29c33b06a22692b28c78f27d1593e2a285a4ac9b1cac40f564b85aa076cb1d56498c3a06243725647894200c2699c61d0b3e34cab11c0710cca1722ab7c0710b9123663e488d8a2873e5c8a151178036445a598c11916614dc635f8064a5e716ac9794e9f8f063a7a475c55f11d533c64598cf0a6a321bcab751178c2e445a642c37919092cc65989370a13b1be484e46f790de1bda92ad3511c1510962048424a4a31d7492846d98db24952925c8af2495451e12b91468ac30bec2b055bf8db2588a197c409065d307e3278c1ea48f0b9c92355b585aa56d2a83c2e92a0d2c5e0b58b16a6930db49a452498b3e49227a7c3571e9d565e21595968b2322742c8528d8a5256fa56ec2fb15b9) (ReplayFast.packedGroup 6 0x3c12a61c5db0ba653d431480871629377e8b38b17258620c4357869f29864ec46ef8ab8acf30d4c96a565f95aa4ff418596b4a5df1f5c44e82d32cb1459e58b883103ca4bbc444887f162e1a7c3598bc3103a459c3d852ef962e2234961862d272e4bba8b3c115190b58a458c4b1790621abc34f8b172b1a459cabd93450bae18a443f964d190a56a6ad48a2aac9b2ad455c8a4315664f8e9f18a2aac830df4661563594863b6c55c55b39456284455c89f514860f845c855a9956a2acc997c9f5265e2ae2acfc9f5078a2ae28b3c8310d5e1a7cac6959f156d2c5e58b86b50d6620c455b95a91cb612748b395b1801e53160208251298956a6418958d0d5e1a7cacfd3b110722844446887f0bb6174c31480ed01d2114c454cad5157227d452182e711512c5e58b84771ab6563643f8868962f2c5c41886af0d3e4ec4ac6958fa7d645ee8bd8a2aab1b2c5c34f86af106247b4ac3d3b1156e55fe51589f5044a290a58bc831162e4e5c357869f10fe20e4abf93b10bb6174c02f862901d203b44348ab714222ae44fa82e706824b542298a42aaff11dc434958caa8f4e5c9c955159b6a0c2a9c3d387144d53b63b687eea99f28cc6198a4aa9470b2c2274c6f830e31baa46cabf155a1dd456553fd955e4ff4a8a52d5879e0c2a4e1ca17159627ec4e192d5061550660bd84369e5b2b1c7968a46a7534ea48af5417956a31dc4eb535ba6b62d8402086b30fb23a929d4d59f03314d6e01e9678a6af5904323530ba82e003a796c9bb142a2a7c7968a2ea497492c52152d79f121da293fc9b5141e28a4abe8a7aa49726dc53e8a2b2afa284291cc5d72af6174a046d10d0119484e9858316a417046c905517594960fb450c51418f7a2cda787c9f31d7729ec50791db1369206640c8a6e9abb093c3ca876296b345cc5ac4cd794b61ef452c4c6d9d022ac25d6c24b07692e165288a5314b6304c52c4b599d0e29624cdc9f305ce283a40cc7bd14d90dc675d8aa4865f29a453d8ab126fe3d72113c831044d08ae456872b1ab9089e41980918f460dc43d18091044e08acb2a87292cbe1a74925422b8f46089c45880910c36598c1158d5106f60cbc983967308b20c5cae68193011e0ed2115c7a3044e22c4048861b0456102c20480410fbb1a742c986e084571e8c11388b1012208ac34e86a100821f740578849084902be458861b2cc6382c05747dd8b321b5c9b996b900611b7614d83ae8457089c3d188b10122186c948822b0dba1ebc3ee8b1f2c6a191c1d7811b022a335c01894cf29da003c40c80408dbb089c3d18a6b106a284436e92390cee1a740208255170a030c1db8cd92daa5b6c53e422b8f46089c45880910c36598c3918e0b003a08ac34e86a122b61b5c22a83af05360102115c61b11621c8cb3196350c8e08ac1d78115092e25e4018947f1e1d089e3d180910c362d6445687290b3e20d44cd822722821a74abf499b98da1a840ae86e8844f1e8c048861b16b21ca445688550b3e266c34e86a122b62eb43948227008252444124c6da12a5b842134bad871603bc7ff4b59a2ea20d45d68c6d0f463f7c93f921325ae1ee40158b5928314b5e28b958f212a109c1528768a4ff5a6c909879b2bf609543ae958f084d484e9f4948d084e1a849765175975a0f7cad887a3175a20d47ef8ab91576521c8ba92132b6549565798a42a4271dac9f451758cee551a86eca87143627fc8ed89c0a00f19dca434bad906a2aec9a694870cee48e475548198b2612fca5594a29017325c9e08aee8dbb1a849ad422ba4261c5a048c7a306e21e8c11588ad101602446a8837b062e20642038bad200e007c04783b52b9a1cac36e50079c164b5c3958020975b22b41bd8819080e102c6a896df03ae077c04793f70c96510cb4648198762114c0c9808e8123202c11587a30122102c2038409200e20640108baca00f1e8c456871d00821a7494d8cf18b2e1a74412809388861b9a048c22b101633c404887a3103200fc01d809321b93d0e11d82ae812352440484cf18f4633c492793a92b0d33ae67587b099e308ac3d1880b012220640108835175b437492a86a127b92066456872b19e2357400f40918f4622b441a871d1c16007c36e80911032484c70848198f62204c0c88115221a0502048c81d0f62064408a81410dce3134048869d2d891b7645683850dba43d2405c22b0f46385c5d6964d10161f4c803480b8f4608ac4568bad1032593470b8f43053e0a948ba935724fe167440595fb293e518e0db9397154e295c5a28a6aa4ff08ac3d1964d115a20d4b6996290dc21b9c30f9568a2eb33bc40f95fb22ea00aca0c4f439e86401a40cc8190f7620d49f78aba90335a0c40c4f4384aa1d8cb458d1c903359347a1822b0f46385c5d688ad2dc620641ef841915722aec93f93ff10162844a318a6b154e56cc521878b0eea1e244e18b6d2ba627daa31c03f099600eca79898928c549feb72927e90335b8cb268f4304561e8cad48819106a1ff4b6e56e3ac9a3d0c11587a31c2e22b455c96e3053e207cb72c76b2b6756cc52156e38f4656a42ce88350ffa191c08a8031059a5b761578ccf040159363d1822b249e56a42cb96cb008156a645695a8a8330a0ca0c50dda1ba29aaad4d5a90c3e1b82aa3d309084d54c616e945584f20eba9d4c03d26b61f927a1c22b0f46)))) (q (q (q (ReplayFast.packedGroup 6 0x442c3b5877f036e1c545534225956a09745b08a2b13ea2a6c53e817501820a1c01d803f19ce290c73a8bdd036e089434088e31f4a2ae41169613283508965218a57156a2a6c2c286cd02fa08920bac17510621a7c35a86b3092207948b34815a236403c38884d781160c6a248c17510621abc34f86b50d6619dc12e873d0b7a21bc52b8a7d15362ad40208c370b0a0a1c5b087db23da28ac55c8c750cce3e5c7d28f790d9a264424893b108ee135c25a8b0d0f9a05240a381450fde17a442c882d0749124646d8953157227d4acf82e920761dac3bf849109ae1d8c25a823b161a05241d14175906205d455b47e19f1212a43b285430fc105d60ba92c31572097441886af0d3e10fc51586b51536290c4cc88150cee1cf43168c75231a1dacb08800f0086020c2eb86290ce6275c1ae94bb148628ac1df831f07c20bbc6d681ed1d123cf414483a293330974418869f02ea1acc3e781e50a3e12ac58c8769193e0a6c4a1c87f1049205612e869f02ea4b0c35786b50cee10fc4a1862d1486295c53e8a9b13ea2ae4515959f102a1dac63a9611001e2f747bc8e31008609d446b89012c5622fa4a1c4ab0ed620523f0c29b104105d64188175156d19ce044941082eb05d412e843f09e32ad45159635297505d642b869f10621abc35a86b30cee097439e85bd10de18b427893b108ee290c52b8a7d15362ad402082870b0a30dc26b8eb30d9a12d40ba88cf12fa266433987cd1ead13c612e843f0d3e1ad435986af0cee20c43f084f10c523c244ce44f184ba19dc35786b30d6a1a7c21f80c5044b16f452189f5145613c423b82248fc354ac31485bd29ea176c23b80c509e3290c52b8a7d15362ad44fa8a2b19ce01042c283b905d20a1c61b8e73061604dc26b8efb096a397221fcb611631097641b8831156e0974612889f162e19143238831087e07942c887e109e21f54a6d89432a3208b44038bf7882e1152278c89f0c8a13c44488cf118fd1f8644f8f64887f097458b8c251072227c32291770c8e1afc2de862d17ee1f84a018c6b045a54f463f8563062e10fc3734c6b957228ac5088c6b157a27dc1a083c5221640ec13a87852aba51aa635cab9145651ac4fa8341078a442c81d8db704ea1dec78a4c3ba65e2ad23f0c89f0c8a1034448856f25de1f82612c831156e2c5c12e864509fe45dc61280c118d6593444d8c3b0b3a165c63f906109e200c43dd96a115722a9c59a8ab298d7309458b825d0c8a191c635889b1876165c63f84f10fae250c37286131f0531ae12e9177184a1afc2de862d2472184c8da8a2b15722af44fb8a4525ce3e5481d8c6b0f0a55728dad2d91571309652b8ab3162e09748bb91b5184a55b455c86bf0b7a18b4978883914224ba4521826314fa2ad44db876f179633d404f81391e2a16043fb94170866076498c80cea5e32c5c32381150236047432295210062143cad851b58c8e046c322889b187616742cb85232956107c9784c3b9136191c9b786e70c2655a2612cab3162e09743238645023620e461281150d7e16f43168c3b04c6284452189f515e62f3c1e793ad05ce1dec8da9516a5b3290c55a93ad13e930ee018850f298a566a612c25d22ee2ae212ec83104ba2ada5dec2d703b208e2454c57918491b0e1af89b68aa7480c007443d95662f4c553425d906e20c412e81e52d162c5c32386451152154c44e883926a61b0cabd8c7f2a7a2ef42eb843d05b6110c314802101e51b0e58b864710624ec461d889d0c8e22443ea89430bb6174c3bb80ed08a5154e454883104ba0794b458b170c8e19142a9957b1f12536c63f803d0ac6175c31486c32d42590416e88211e0b1c44a7546c3906222a42a9957b162e175c31480c504ba4b0c32380ff0b7a20e436192cc97bf314c5a346c39aee290c5598a9b13ea28ac5088f050d862f7a966ca4b143227f451983e1299d154e418825d25864ec40f288a92986176c02f880d107250e4a54855310b2597a454c83104ba079458b86470c8a045408d92cd1152227420692d8a59b3e2444795990f62480e0ea871491532c5c3228647022a20c412e81e5162a20c412e92c3276247ea12ec8372d162c5c3238645106209748f688a9240655ec2eb8629275e56a2901cb170c8a191cb45825d23da22a406088312762563c116911f821e2c52454c40d163e045408d94ab001e0104287920284bb5a2c58b86451062097445e88a9223e54f4a1688390845447e58b88a904ba20c432380ff276220e4ad948a984ba290c41888bd2d162c5c3228647163e045408d94ab001e01042b7850f1072224401883df075a22a47c481d515b206d49e181e9259a5904508832b223e29f2966ca11224e27d2454d3b111510976418968b162e191c32295a30182561ca61957b0bae18a441c935325a600ac089813b04ba364c52192cd03ae3252966cad528724b340e881b503d2284464d8a2aab0f3e24ac355a3962e21a43238645022a568cb46cb2f10d522a64548a10ad1700fc58b864518fe00ec1169683883e4bbe3fe83ae9bbf05d488e4b17962e20c40f2869f0d6a1acc6ef9167a5de01026efcb17106207948b392c30d5e1a7c6ef94c32af6129435a86b300821a7c35985a12d061dac388831b10295a0e3eb887f10393c165218a7d153627d4515959f05d20d4c81d877d0ef631d4466830b11ea) (ReplayFast.packedGroup 6 0x22f48308126917b47b43ecc8390e1b55fc0fbca311492285c541957d1379023608c808d0d3e183c3238fab22ee19143d781f718fe037c01e85930ad61b8437184fb113e04ec0ca80e50bad07de04695d1023102364188ab70232023425181f70fb2127c38684771ab51c36abd8f38811b1f640fb808d0e1a41840608b150c891c36418870d03ee04643ec81cb011a1914323820f045a51647b985db246a00f499e8891117a3a2492089909d130ddca8f8315039e4efa386c1190fb2072c17d81f7011a133c41885bd0c8e47b47b985db1982017c41c870d272e4ba48e48d31189e29f47448705036e3e0a6a3d27f14811f660fb8ea50232351c25184770fb13a9608c8d47094607dcabd847723da175c8fc860110724d8c69d9399156937fe0ed82309a8f0234577c2e302311ff61c18d4685c757d471341f7811a07dc6ff811909462c7c32286470bb6046c171802f0ffa2bbc79942e395a21504acd821983ae1c620fbc831156e37fc04681f71d4a1ebc44795992d06092c0e983af050a0c54206821905c53a966ff811903ee0bec04684cf106216f432391ed10d658c4acc8cc1050620e42a992c115ae20dc02f8ea48ffb107ca1d41f79f4a1ebc418808d1bfe04640e586450c8e083c91a811b03ee00bcb4194ab001e148c12581d30ad60c54142899104330864a8641f78c8e046c32292350bb604647b981cb10622b4428792ad1322566c02081f7039e1ff40da4fa5906202346ff811903960bec26785bd0c8e47b44358f730bb620e43228cc125d257fc141805f1f074b04752c207110d37fe04681191bfe128c7524aef807e04642518aef2d9e0754125872727853a963238b1f022a44626ffc08d0c8e045458f8119223211dc6ad8119163e191c08a9119190b4e5c23b886b0ed64e4a612c17d068a43e2046cea50232023425186af0cee3bdc2ed8617184a41846428dff29ea13fc41c8b150e4e2acc6ca8ab9156a26dc3b78cf514fa28acb038a11105220b458d83970ea937fe0468c250d5e046477b86170946083c35a86b30cee010420f93c5107253140078dff096229f44db8d971421321608c84a30e19309604681190946176c02f8ef70c2e563464288391eae30927b2c39716353d5eacf8a2a990b023408c84a30bb63bdc30b87771909309661289f71eae284a612cc2513f228547abd513272930966128cf52a2646dc50c4f3990d6154c3d9408d811a3a964188ab6967f3f7459f905c8aab155482e408d8d6a1acc04680408aa74aac435408d9072154cac693eb011a3a94abd8f0586364e5c75dc1b72d553a96ac688310d5e046404696310aa61ad42ed906129ea065c91a899d082a35e44c88377059e21fc22b4d7988e635e2744d5f10eda26ecabe8a469ce714d429786c8993f2b043768aae9907399455c408d8aa6046404692b3193e11dc3ec86af23da20e49b18d3b17fe320c3814d3b941e41fc75d4c9f8232010c00586b3099e176ca7a85230a4e15044359397107216f4a1c93eb27e620bc230848d129e254c64f946b28024e1c33488db078e0f544f24c9f9a762abc99389fc811b154c0468477268a35c4655886b0fb34e5c9f9408d8d6604643ec85a50aa620c42e985db2232185ca7a8cab0a4611cc435899110fe20e4446899d059e02324c8c733227d1f66016849f2231154e35a86b300821ad4359841f1322154ca6283af048e5a7a2a9c6af023258c43ec93eb0aa6107c35a862d005a127c0cb85db00be4e5c64f83b11072190c1d78549053615e4227833906ee4a5455e8a7f155226e45098ac113b24d2c3fb809f2201327e9cb883918d74ba486391c920be313a612c9f713f233d44fe407d80fa175630b85d493231f649f5841f02320ec408e8115223211dcaa347d9a6ee154eac687ae89e328344d292871405124638a882104bb0a6c8884225882a1f6c4484175a01e542a08cc831156e05d412e864715f645fc322851702321f3c72e8c25193e1e3ca3b411984ba05d4112917f0c8e13c42488553018204642a9825d02ea191428b917f15f6191c11687d90fb63c14a3b455384ba05d4322851725da361c3cd944c8233262c08c879b0aa512461128175132203048bb849089e309741128afb02ea191428b85a322ee31ac01d967b2a32227c2784e65956a27d4515936b154d31ae0ba8991193d08960ba825d106208943e781e51cba31ac3c78b251d4234a479c8b6a9cbb45fc32286470a2e043c68e950298d708946358175193f506c1164c6b84ba05d43e78c259aba4bb258bc1df1cc92646b3e825c844b20dc11247d9a8a20972112c83104ba05d411289910fb22c5c6358041184a295c54d8ab5145629f47d28a2b1536050c41c899d14220bbc9d789b7013e0d3476888e3096a3ff2635c83104ba05d44c88ab9184b3c24a0d93b093231f644c881750182124641c8490962f2bec12e4491956a27d42488a2a933b2ad45159635142126460ba825d10d2191c8bf86451322145c0878afd10fa540a3ecc25d0fb21034664935a8fb309740ba92ed102a089441888bd04ba26743ec967e933b09740ba889108423a9402048158f3e21aa112c837044a05d412e87db16c200ec01f917f0c8a191c1168517102a51da4ccc8e31f4926461168f09283508960ba825d16c2030455a89f5145608948f6883909232ae4acf8a112076)) (q (ReplayFast.packedGroup 6 0x366a041cb1900ba046441881e500fa57143e7887f011a3b1441c80830d5e492a046cd1d00620b3440f408380ba334c03e408188aa039c228407d80ba4b0c08c883103ca01f404180810946127c046408180fa0174041889d023202040e5883720c220c40f286450c8e330408f94591e36166c2a092ad104e13dc16d801c823f04640e5805d113a1644206811b130a224422a94ab003a1f5440390d48107020403e8831023201740f286450c8e58c404181992af6175c276957b0232127c02e88311072047c1c98316823f31fc01f803d023e044c6c981cf29d5047e018811f03b20b5c0049164833320c4040811900fa19140418c7f0ad601742ca81e5111e566441c81d306360c5496085d109f60874a9140838102176c02f81191ee6418403e864509fe58c4418805d03ca4b0c0418839162a07da041c07d107202042ed805f02323dcc83086472c62330432282fb106201740f284cf0b7a020c2ca850f0ad613dc018801d29ee081c19c88868107191c08d96830081020603e8831023201740f292c30102128c24f8083011b191444e94db18fe16545dd881d05b21eda041c839023201f4040864701fe020c251805d25861f62041c07d1072046404084a308ee20c402e92c303ca19143238c7f0ad6046c08a8595106e4d4c04193ab07be02344fd8a83137a285c56e8198811b4e5c56a8f0f292636446b6870713ee313c18191bc8107185c04684fb00be006c55c819b13f6285c1738082833742740cd419985ce2c6a046c1990c2e0922040caef00fb017435986b5011a010408c807d093e4d140898031059a1c3472d87d72a56139c275894280fb0234107808d00fa1acc35a804100ba046438f87d70016002438685db010253d43d885230e3600bc2cd92fb03c101f602e86b30d6a023402087d7001620c4386807d113a0b4c0f28cef0a46052a03ec6b3011a1ad4020870d10621abc08c808d00fa017496185db00be0e6a386c11d1829023635a86b300821c3404686b30d6a046424a800f298a55ec72d84a300ba4b0c41893452c6220e46b8952b29d6402c18b84e7039e52cc1c9470d8d6a1acc020808d20c2017408c870d0f62319a386c08d20c21ad408c81cb032e0174386889d05a6105422a470d811a176c02f811903961abc418805d258618b4386839ba9ea13fc41c81f79a8e07dc9748c4f218e34c43ba86ed17f246343aa8a03147626a41cd8f648e1b017c20f9397107231ac5508a831492285c61289bc811b1ad4359804100ba1f5c0468e5b0232127c25192c310621c3444e82d3082a0794412881f09ce1edca3f952a8e1b02349a280ff02321254007805d09464b0c38688390fb32f94966470d8d6a1acca62408d811a2c6221fc37300365af2124d117071a03da0cdc99b27f9023602e86af023220c42e991190bb6185c09e96290fb2227416984152219020e4e18a4880bb017434f81190c8e183c04180590bad020e046805d0d3e191428b81191f5645dc323917f15f6183c041967b02b21b9443e889f2a0605d63b5925e8107010401d87db0e1a264202ec11902ea128c24f843f0106023402e819b166231043dc419b8012200c0cd4083906204640ba84a300ba10fc24f8495011a35140418249188a59ec0079289107209340e993c324024814796899d14622ab4565955f149131160ba843f00ba0924a2b808c8493023408c8495093e020c6a284a300762d843ed800f29e61ee414194eb0c8d020e08c883123da21acb188afd001e022c41c831b062e073c1c9405d887e04640ba849f011a1abc35986b50492020c02087db10724acc6bd805d0c86044c0188dab18830a0c622419b810604648f6886b2566066cb308afc84932c64046811902ea125424f843f2b1a1ad435984a310621f6c00794f310721ee414082830e1a21fc44683152c62092418d819708aa3102598cb310c8d10fe08c81750946023421f967d190510fe6ad808d0d661ad40208b61023205d42518c83011a1acc21f86b500822d84357811923da4acc69d443f811a10fc6a28d789d130e442274d79823205d42518d79011a424c6414d79887e356e8f6864702ea046424f808d102a045476293570c0234ee41c8a7d136e27d45088a431456027c92348839a7627ca40ac815006110fe08c8175011a128c441843f1905220e357808d02ea47b421f8883117b20e492548838232023424a86b50d663b1457e88651106543a266c1b7063505d60ba808d02322bec8bf86450c8e145c91a88bd20c2083c7b9803113224ccc00781d3049a030426693c3036a13dc10e8314932300ec5b0811e917b05d4577480d95ba2b544fd41759ab61abc046811902ea58c4830820f0bb653d428f8517246a35e40188b17011a046441889911632092600782491e551c36016802b186a1ee428f950e82eb2c646ad85db29ea023428b851f117a1ad4359811910621f6c43f8839111a1c34406808102ea00c2406c5db00be174c30b9119001e04fca79876b1b1a0e442298ab7287236cc40689f520764b5450e4d8d8e4e4b8a386c88d107221fc04687db0d5e356c2ed94f51af248d428f81190ba6185c45e86b50d6620c44c88e890e1a02041678d8d08a93cce81d8a2a9d4b544c93989a29d13174c30b85db0eee4464007802b165a53ca6adc43f011922f6357808d023220c42e98617087e) (ReplayFast.packedGroup 6 0x774178831516360df44db46b3a08a16a43ed832506560bcc896809f00e617242e586611c1e2ffc88e86c10fed0e6e1d8811525a502360e58a4300ba1f9c53593970736152c046834715ae57c48ee8a0e811b16a43168a9b10ae284455387db18c202340db83df07d20c6c1d88ae700be04f408e85c926f6394c0e089d687370b940a293828397290c56a81450396083c54d86f905ca4e0c2a5839b0d6627d42a58a11208a16a43ed82e7224e1ad434090a90ee22c2c88e802915ce1fd421c87f312ae07c43628bfd1c1e5882359c5a914221a14b1189f48d0b16a43ed83e915ce1a043b88dfc8d031fc43f7904722390e6e0a282e50396083c54d93830a961f044fa8a1105ce422c7a08ae70d0a0e6c4eb86810d66295a340cf4121163034340911d2c7e39242f28fbc873737741cd46b38e4e2c7c323880b022a2d52340c4cf0d023032342c73f18351a0615e84311ca627ea0e5c05d14d6290c02e8ad50c5a2a6c42b82e5028a4e0c2a586850d662a9c3b687f1056e1a040e546b385321aca342caa7011b41141ca8c6117f62bbc85380330d0a0234ae74b61836e5a5a598c76d0f8230a258cc2e9077239d461993291bc60c2c02382b70de61bd45754b038ee60aec3f84af191c622fc051855a8af30bbc1f085a91a0e3b5c2bc4aef98c2429c5fd85a9208a2bbc58587c11dae2b9a577c76d29da43443f84ad3945a0f845094acba0fe283a443c887145928c60db931893f72b4c36796930b0a367c5288f4113d1270e5338af115310b9602e822705c9266e1df8e8a93230d2c4eb4887943e3f1c51442e585ca21fe41b8a7c85cb01740a282e510fe29ac443894381821c32498ccc313ad221e0a2887f00ba0b94443805d05ca58f2443c591232921fe172814516c2083c43f81e5110e00fc3238645022a31fc58a488796c24a8a43fc2e516c21fe4107487d967a076c01847db8d0a4162172d2c305ca47b452146b395662a9c4fa868101190b960a286b301820b943ed887d15691f6e01d803f0fb61e5c694950b26262daa43ec05d041e1accb338a9b14562acc2d482872976066e1a383e105de326c193882f0146029437986f51186246c57381f30afa066a172cab50c5a0a1c02e820f0d660514060966710722a6c0cfc2e50b5228ac5538a111b960d1c1f082ef2afa326c19389b703d20294051819f0bce15e42be84b50aba387c3fa8a5713ae0ac400d837d046d15e62bc8ae685cb10ac56a94390b522a6c5158a1113ea0f8464d908b1ce20b940cf88870bcd1ad675896908d032acc5538bfb0d011ace0a296828d032acc54d8aa713ea1a1434087df1e822c322bcd0450d5d067e34086850b520d1c82288dd15ce238c483810b0af20bbc6d683a12afa067c46b43a1877610d413283a0833f237447a80270cc217247618073033e2f72357d11d16160eec21a4579945e28a46e58ebf1616587c63c44e987762c2a10ec2bf2bd5051635a86b3008201741138839043a2d84357805d09d247b420a87db050e19dc43e8a791446531c5428a09028a15e4540414585de31d442d8f970d921b2c3b58d9f0ec60fd40a2823b075521f610784e923da19dc54d842b050e2ae43dbc66318ea30747ae8e770d921b2c2a787b68af3227416981e5104a15e443e44e980ba08745b09195043a348c1078839148621fc55a86af14fa017410e8b612cce28ac54d8677224639dc2d4828714220d1c1f082ef1b5a028c05288871e122a9c4358dcb0ed60924274857d0aba1fba443c3b9215238340d490ab1d3121fe33b86af1eba29f22aad18d1441087602e8227043a105433b85550fae227416981e5104a15e454d887d9c5e1b322aac20f0aaa1fe655a8ab3153645a455c47d98ff228ba2aad1ed043b0174113805d0aaa08748ca47b7828e031c727421da58608722aac6af14fa083c2aa8395043a4b0c17d87e70cee2acc54d8f5d1572198c8648c7510be216c3648c1d1ce632643be89312561155602e821d25861abc3db821d0aaa01749618a6b03ca1c363868a9a8f6f27b451d94c7179e2a12386cba91571155610e92c323f513b664c8f5c8737367c63b421d8d5e087453e422d83ba581c1be801b2cd908765598ab510721abc1078677043a08b4143839b1422133c2d482fb1536290cb03912309d215f43df8e1f0fea275c15881dd0e4e0df491644e98b5217a405180a518563d7457388e711e2257403984b91c1e172a1cdc5a91eba17a45218a9b142202948918a571c9212d41248773161908763578a7d15662a9c02e8a6b0b524e5c10e88391fc108769cb862d083e417c10e42498b0a12d46068ddf0d9908b655a89f51566290c9d6821dab1a2ae2107c05d14d507de1588f42839727d45598a6b154e29f4046cc61037a1db45fd87df17ea0e547ae8e7709d22a6c7a08b0311ae028449089611d3a09043df808c83371efc70f4199953a2a644f88fd513a5047e52d8bd71555046691d8a6e811b1d4c2aa8d6681075a74533407d94ce307453c405d8232017403e869f113644e203ec08d0106017403e87cf15f63974020408d8232023402e92c30106191c03e917f0f9e16445b0803b280657142eb811f0226003c0ba9610811b01f45b0803b045a020e418805d03ca01f40418b1900ba227408c95c50f9e0b4c20a808d104a44342ed84e70bad047e68e8031059a))) (q (q (ReplayFast.packedGroup 6 0x4f7c435888b0dd124c644b80db0706006c044807b010a035c4989429066613e425f84c10082030c16796ba926300340e7921f1756010449884c3245d0ccea14849300620b5419949fba6ce00c24e4c58d09ed26f65488a9f21962a024ceca8b1532432c53d40db8706036c18b46e994e62a145518a950c9e19e4374498b99e6193c54a4333928608dc22783330409250e01f803b059e08dc5bd844e845b4cd401840f181e22a9c630822c9263003c06188f1839e07e411a489787060c5a445ccf32b4d21966798ab890c70d64176921485ff45cc0de87df0dda2f4c5fc8c9305fe0f5c41788db0b6e3c52374cc2321d61b2423b90d88d6b15a42ba86e88d670dec6cc44e785ba0a6c14f83ae85431a7c389803f0542139c40e469f8e2634d441384e789ce2f0a2bcc5ab152d108e451886487eb0c5c18a808b251d0a262d89080844b529ca2342218292051c1934175aa6e05b602e8aba81e33504561408d94ea51e4558405d80ba089c04640c1868a26f2046cab701e2023434f8d4501e208840b6808d0d3e03041128ab50f9e0fd2060c0f1044205b441c808d0d3e424c06086b3156a1f3c44881a71316108c0ba93e8834f1e546a9881e82db03c411086b3011a1a7c41c9093018218b435a81a7044a0a242bc888b008205b43f38a1113ea0d04431416d811a1a7c4c5818b044a017422a845305aa09fc13c828106360de49e18b092852023c0b64863a2f627d45ef8e649017077c38a4579811a1a7c31690930d6620e40d3822507eb462c0204289a12628aa110c0f115f620e4046889b01e22ad4046889f112e424c31681a78e7a2ae45088a43034e083e1778a2a834f0d1c51583bf07c23e5c64d8c0523760e8c1d281a7009a0a22078cab7106e2acc53e80f1011a1a7c110820f018215e41fa87d519e222421fac579041e1ad4078808d0d3e20e442b805d14d628ac5088ab50b520bbc61d83f51bee0ce41a5834d154e275c4db921f269e01ec0428e43001d15e6078808d0d3e088410786b51072215c7cf899c841f20dc53e80f10af220e41078041011a28ac50882ef0d3e030460d93970c8a191c63f911e81e32acc2bc86b5044203c49058041156a023434f81e50b2e1f5440e882505021b9c3228647027655221d6c77b0efa236a078c08d0d3e482c02080f11486103494d889081e3482c0788040832b0d1c50840f18856482c046869f275a4f5c57c80f11122191c3228115075a27d42b1850f2bf61b9c37081d3192a0652078c08d0d3e15bc2b495550dce1b8407880e9062e27d2110c8371566023444f82211485200e4e4836113511fce15a88e284430884046889b1569088611093e30d691f668c38ca30fdd08861108ab28e1b1e14831422194fa023444f8a43011a226c55a8221068e52ea110c8391422017435a870d0a9629ac5e5866b0ede21741e98f9504420fa41f58b0c844315e4386803d0d6a01745e593d715f206743b7885d079e023434f96bf0d7e226c2a58a6b0cd60f4c7ca839510ae18b411088db123a2a9c3ec84cf1fe21fbc3fb8c770f8244740f980a506551f664fa81d716760c54ade873923465a949bd4221a75a2f2c67a876f0dda31847e38d6704421cfe7f88c768e1b02342bc869f27051b1615f81ef1c7e10e22bcc839106e2adc046869f0af21ad436280c10e1a28ac55a87d70b222244521829f077e42cc40f470d95661ad402e86c510ae29ac53e8a2b142216a4177932f07ea37dc19c834b12622a9a362c579011a1a7c20f949111211ad655c86b3a2ee02322bcc839156e023444b889f1136267420f808d0d3e4bba285c1871a3d12de38f85a0811b0174113808c85cb3824039408d906e02320a2ca7314de312c534408d80ba1accb33808d15f605120cfc10b03420ea20a2ca7d00ba0514359819f05ca250c53543a19f2e2b848a142e580ba067c35982e5232a322c02e808d0d66067c8ca81452c7a07c644e8d56833f05140468d4514fa20e40468f0923da02340a28d23096e1acc10780c10f761cf43168a1114862a6c51582ef0b521f6c1a383e11936411455a8aa71b96067c01b81f10a160e820cfc19f1569142e340850b0f06386a25bc08d028a47b469186b300ba0b943168645018213fc020814310060674535965d07432a6c5218a2b156a2844a7d8aa7068e41142d48dcb0af20e843778483184611b43f984b722390e861778327014623241ee890702160e82359c08d028a0b9498494508d0b0f5443143f58ede0bbc2d48c1b10ba1bcc37a83c9078e2f2c33583dd07ea42221eec8db11ae231c57880a31da10e6e08583a8811b29f4046839b156a0794107870d25450e6e02e808d0fce094a116d3970fb102368f6808c8397017ca08408d907202320cdc27b04b5023655b808d25862ad2046cab300ba051404680c114fa29ac54d85a91456290c508819b29f60bbc1a387db1b5a00dc3e082b72d2607bc8228b192c1a1fd436289d70d6a27d41168a56811b023453e411d857a1dcc3f8408d839602345218ad900ba29ac54d85a905f60e5442b82e5028a28449c187db0a960e6c08e90450d021dc43b99065223a10d208ec3df0d0a0ec4092817b208604745e681dd26f50e6e2d487db05f60e5442b87c115ce239c478893f11aa24741cd83df208a1acc39f8e2925c20f7413b931b2672005a39fc9d703e6) (ReplayFast.packedGroup 6 0x1cb427d4cb985b61cb465c4cb7813e3af2656c61b0e52400a07ac087031e03d2651ce0b11621ddc1bd8854993700ac127929e992b1e6c93a4c8b8b661bcc4174be397c65a4cb4a843a9037186400d8cdd07124ea401e803b22b6206c69e922a9907150c3734c718f4e022c8094c6f94ea198c5674c6b811644ea627d15b1b4e1b82622c57309f5310602f80890b9229d261dc8b10c36598a436c5ab215e216c2e38277026a14dc46b88cd005223d44ab898f188231140398301187621b44174c45800601248cf4c418b56171c29b848908f61e3461d80730092011c417874525e530ee2e385371d2e188445f4c338006011c9798f19182b155c2844c058d0619e450d805d14152f96ade94be97bf05a407d4bd38c22175a274c3bd09d12ee65258bb914312f0e53c8a850ca629da02bc31700ae484a5ddcbf314312ee656793a717392ece4df8aa314322a541448a84975729e42d48a6697533abc02e893096d70ed41d7816321292c661ef83af1d5924c658c893114c52da66ba8ace967742b42e58b1f94be12245574b19926232ea57dca4b0cb228e257cc12b25612bc69548a4713f22fa450a4aef8f02471a4fdc1df00611e863d08c6693931954b43489789ca0082445c6a325fd21b681186f30f1918867c882eb0f1a179637a882e8a4b127c2ee422d98da534a078c16901b502de467895f0b5239dc2f38c7d000612e2058d64b2c8d02b60188b55196d016e292805b0c1a185c30e8621015a0e0c00d80b710da02c439384eb09c603c4116803100f603a40ec95b52c2e27ec97594f081e30e0c18b8ad7070603a42f282cf2072113c15482ad054a102420a822f1b5e06dc94f80f08bcb01ecb0b800f01d22b5c1c185e5112e0c5456b888b1b5e00f43f181b70446113c20580f115fa14543b0489780f6585c074802f0706048464a8223089e0e0c1118459113210a486f93f68bcb51cc111844f08222da402040b1816e149402d860d0c2e18840568383003602c416a82cf0062225c03d80e92c2e003c2f28c95042a222c41e898b88220cda445c899082e114a058c383062e1494b1d81d90062073c1c1801b046e016c03d80e9257a250c05885e490db0e0c16d886c8d7729cc5428a950c9e2e9a35bc77f199917962498041097e272205bc0b700be225a058c21501620812292c0ad070602140c68cd4816f016c30686170c3a1ada058c41118dd016e05687fd00360e0c07c807b17720224058805b016e061c29285e500be1ade9038a7c8bcb3fac2fe40b780b602b497f805b15de02dc2f282d5195a00c22f2c0ad00362ee41c180f901121e8c56b807b15de08dcb1d81af001e076425f933f006102de05880ad0ffa05bc00d838301f201ec044805f1772179435b9641016d1ade1c1801b05b6165411b963b09f606bc25f800e8bcb1c9c39680b79316222c35b898514c629942f290ea80b702b400d838301f2022402f805b1b4e15c42b3872f15ae13d423b80b68d6f26143658cf314e502de53585cb0b562a3202dc0ad0ffa061c00d838301f201ec5dc80db0a4a3fac00d8383015a1ff40c3852517722bbc02d80b68a4b073c9918040816f006c1c180ad202e03e202dc0db001a010481c883710661ae402d829d267e3d52058c0ad0ffa061c00d838301f201ec0448aef1772585c00780b7066602c401881d905aa58eca39872f15e22b5c8f686b88667130425f80db8d6e017435d40b780360e0c05680f900f602245779617001e1ff40c38bb9016e12fc02082cf20720ccc06d922b05522eca199c05d0f464a7402d81d90539036e056801b070603e403d808915de585c00787fd030e12fc0209039059e13045dc80db082a2dec22384091b5e31c41178d19036e03c206dc0ad0ffa006c1c180f900f602245779617001e061c25f804120720b3c26080811132229441e40b780360e0c05680f900f602245779617001e2ee4058803103b24dea058c49309f213d4396858d2c9e21aa056c3830036036c19987270e5e2b5c056963101622bbcb0b800f09820c5c18a80d703b2088c018844f092602dc29284f495e300fc2b3820509ea56d42498030816f02b405a80b106661cbc56b80db15de048405b8383003620dc57882cf055208bcada81cf0062003c24985152b392bc6020842909860ed412782570062003c2498d4295df0e0c0428ae1831a34b2292d3ff08ea14f42b18524937b56d401840ad86661cbc56b8383015a02ccb1889bd00be021406b8aef15e22b8423b8a6b1262172a578c5930b32010420789fa95c3006c06d9631012a2b8427a4aef815a58c4199872f15ae025441c8aee937b4554056d63101b60e0c00d80ad22be267606b83169317222c4c5888b133a26f45788a850efe4602578d2f7219612c454a8cf3219232fc3674aef94d629f46d78e7695af017402d40ad8666036c04a8383003602b40c38d2d010a2b5c570c4b115b329ac97b8a7c95af059c4fd805f0e5a1c9c04a96172852124c27a85990a8a14f495a886b111626144c5ca63219629924c2c93113161722498c5ab0b5229da445ca9f15462a646798c4a8dd31664371433381b60e0c00d8931007a02d405981871a5e47bc199800d24610cce06d83831262061c696808523de02d4059801b1a5e00f48ad816102ce50a4199829d09f207642398031130a16642a292b50762)) (q (ReplayFast.packedGroup 6 0x3b1a92ac85b2a4e49066378aa4a477017441e523981c20174552917b201e1e5c6358c6ea4631e5c55c522f946a29d44e089e113fe0d548a8517b8f2e45ea070c79701c245eeadc876b22f503860708c6b201d03860708a6b14fa1e3c3cb900f024a0174adc8ab5157616a45b38a2b15723f243868f97161a37ec65340e1a01e15fc34d80e10c8e147c474522da43e3a2603f831681c3484c3cd95b900ba403c3cc87970f1e1dac2bf869b2a9e4a2c3ae864700822b4409d9285116e20ec916922f1d12075c0704e89836a0c6c15492f91d1148be0e8951aa45b4a1445b94d10c161b8c2d180e1070634b2070d437280e038451a5119a232268a90ac51f093a052a909d2130f361e645688bd3044d484e3238677106a56e4905c05d2a51481e2d48b66a40b064c30e86e29117181c44551fb8cfa526a2dfc82910b616fc38151b78bbe1afc33c91b7274547e672795e690f30ff46838878a3df3d7461186cb0d92383c0bf854f1bae24228eec29f260d1ede5b187b6a38f04c409c86ca97bf20cc1c3819327ba2f7cb6c51b780ba2a428dacf891a9a446c3b051a7820a2c328d1c033006a1f2a8cfc40d08a526165378a91158e2a7c329886d130945962e985d7268a127c568416d82da1cac1138611115a2154113838906fe45928cac60913e9462e395838521ea22bc16d86151a7e00fcb2c437582f61b320b6c227224e1ebc0b680df00ba52fc54d96ad29c105b6113816d07120dfc1ba9165a2ca2f4a1bad12700ba05b41ba837f13ea0e149f5883324aa2ee20e6c1cd047105b68c58833153629f4b2b816ca317089c3088bd3297e215441a957b268a01648c594f727165a7c24c800ea317089ca5f934500ba22c45e986110eee462cb698644a3173e2463f8563003657f28bfd127157145a64d9833f1419440688089a513c60d44501516793ce0fb44ff4c05941a30145045165a59e52fa82dca5114f629e453f905b1501449e8938226a2773edca71512d995621aa893d1270ba6210c4345127a24e21a4abd88430bad449e43488432b56174c23b9345022a4b4c9cd42a98552080a88fc7c504e144666ea89a6a22f2a6454e876d153d42de4fc90b713e53d0e7a18a74a203565cab589e6a1b3043469383b102ce17f286ac64f153543463468a7ca193498453a50c783de275a85fc2e7142102e605c800e8af315e453a4f419e8229f2801c69f20061c5285bc9e91f8e27aa855c19311661162854c71f2d4d4286169841508ad427631d80ff07654256227945521271b7416f508d85a64d1a844c1930c3a1baa840ca5b14b255c47db4da18d963684364507f8ade11c2832c1ed118537164f68dc50d0601744ff5063813e435a82fc00d2a094166389849b0061402e0b580daa0070a8413f82dc9ffb02141b5831680ff01fc0074ff18d524b427f5c9fb062938463c78e109fc3114c22c829f05bd3efe238856f0ec53ef606980d5008a01da12ec81d103e165c238825d0ec93eb6945820a9f4b43b418690fd06220bb41e6901a9af701bc1ac87831f4a172c5c5882d1af53e96037835921fa1c0443183110272406a7cfc6f103e534a693591ab1a513e0e8668a80854700f41514f6595e628f2240c8c309022c2a7aac41921413d0e3278a969e831a345464af995f218ea796c3030b993cae84683b082c70ed41d78163084d3c6e308930d0bae3bb4a744ec585ce5b024ccc68913313b0e89e81969d7b16ac85685c7234e01b403190b69d5f095c1da4e9f941a31645134dbf916636fa6c6c4a31b193a2e35390be9ceb056c3714b5f8e2a1c4c0ef8b5e9ccb27043de89b89cbb0a0c0f14e499e462b22721c85b159d38fe5588a990cfa2a2a717c16922bd386e20583ae9c1300b40158085269e1ee26fec909030537b61bb8d991ebd36ae5428a8714462a047348a769b3714f43b04d93811a4e3a6c8c40b08a91ff60c987fc9af704e474f47fd8c3a1ff269fc72b0c3220d469f4d7994ea196454b4d7594e219645494d718dce1b942cf86269ab71a3454a4d5784f20b7a6a9c08b0061351e62c85e11c0d32ee30e801b197535167df8fe69a8706f400090fd061204d46f64cb7949a017451e4c3d91863ae422e85ca8e8b1d1431c4b6390e60a6443b48a587062d8a450c7271701224e50d910f141121461bd88b110a9180e8668a7c87eb28f47d689d0854700fc213407b90d2224c451807b054620d44198abb136e29f45358a11196e2a6a151c86b10d20a8c5aa87ab01160fd418d885107031c442ee42a3870221ac30182a310d221ac45088a50f6625362a385d2914b2bf4426c08b0bad0a8e43488a1114a253403d8851109a185418a83f5003e06c4ae6879d04b60a8c11b460390d20e04435889311460ebc1ef8c3d07ea151c301941e987b0ed442888458ba6175c2a38ad0870321ac434802f108a0fd203dc86907020c5c042900d044e01ec6a18315036209ec4528893106a351401d825b15fa003c018803d1142145461e4d45824258a421383b09a874b2c1d74d3d94263f1c5074d3b94aa1db452c4cdb99b629a2698c66b1a5f1dec42d4d298e1a2c2a68fc30d061204d413b90669a3339cc2e34cf38b621a3c82c4cf1837a16dc41742e185020b82677c63f0a5a216a66ec5b10d1a36ec2f384650a11334e1a98e9a997f236443a887307fa1a1c4714cbb8b3e) (ReplayFast.packedGroup 6 0x16f4628903b19ea41b43b5877f0f0a290406481370cbe0c3c5b08a3c8193290417488d711b6248447989171cc24f149e185b3019220ba730ca4105d20c2c1878357036e39840e453c580ea0004a6553c385d20d647288309117e06dc730c1a52d2e37e451e40c98966118c73080c909b11a3e345868f11cd2b568ae883b15a94f0624e8718a77f21ac635cc6b16a937d633c8df52195485e3299216a2832b1c8a08ac0a7571dfc55353a98cbe236a352c6a50dc94e6601886e10a86174a9cac3af145545464fa8a6b22a226da1a4d50113460d244f14ebd8cb23af29c7c3c70efa21829c3cdd513cd4e0e68288d8a6f722b43088854a6ef16c4347809d0bd134ce334885e81f3006c478859f0c3a34cc27e846f202e12bc07c536f85d607229b5c5730fc94d8e1f896d0a6b70dac806535781be52fa998cbd501f1471e33c865310be09dc2d885e9238e1b2c417863b028e013c46b839d2661498e45982db0b3e498a685c65f1a154d2ea5987d70b3e1cdc40f53478b2e4cba403c18b1166201c6c8533d8b561224870533382662f02997c89d2b414cb6113816d23154c9e40f8d350fc94c8e32c886c8bcb0bc42f2531f8c3a44ba8d7c697235d4c6eac98ab8a63322cc229845103220b6401853139fe222420b0d31302c20022989c44d02c2002a8eec22723b9182655c89f5156a0e04553860926261ee42a394bf20ee312a989c8331e8230bca3f460987022ae470a8227297e151caa787b90c1209f45218d871c36509a5fbc18b17ed4c2636486cb0a662fba3a5c5b119ba3bc4001874aa5ff235c57781c50e114bf601385390a624a1c72f932ca5f71224414870717ae070c0e281bd1c96234446b85390a66173c26e806f00294be68618182a5e70d041739072a5e30fb466951d18d264742977c19311662292814c6ff20514b8e38a81df03ae3c6a8fec61923f94b8630890f52caa00845ef421b8b4600f42b3821aa5b319f4a7752d5837a170c7c852d183260dbc22b52cf8e5a3242966c55f051e238a965c78303823a1a66fc48f19be162201ac5ab0c7618e46198109006a142295ec66d256b01b42e452b38cd6575461152ada35634c446b95c9255741e443a52a38f060f2c0e28fee994f0fc4653529d8f8a4a6e1f78874a52b1adc517528f8d12430c365517d8d1245f2945c1350b9d21b643690aca5130bb4034830c8b8720a441685c2a50f3afc3828703037a1202942d00f16bd05460a8815727e93d663a987550f821efc7ac527f8c26175c7768bd489a313442e346c586861b12475ce7111d5206eb2a881aa3bf215c8ef52758bbe581a939c2fb2a291f863e987e0a4730174aba522f907e1bda090c1170761024602e809082230174546400f8222003a08bc117001d01e603c800e80b3016400740438086003a005c00b0241048e00581228013002409040bf801202fa061c00901852e6e4eb89b714ae2ad45cd8a42a34b26b44d890af137d459e4e886591399446657d8a3ca1271c3c27a505f93ea2adc53589b714864b94a388a2aa09f193ca724fd78b56195c8d24f6b8b56195c29785c695c7006c5714f65814a39da1c0c0e10f2e1dac1c091dc93df2a54551867915090e064198f0d0702038480787990f2e1e3c3b58f6b1fae20d44188ab9157627bc5048a3b07da49ca4f7d4870d1a3d944f7484f906a213a716c05f2159213e4188abb01c2213c9394853a2d629aa427c79701c249d442788650ed656ba427c84f2472417c93a83df22ce20c41c080e1201e1e5c3c788b11066064442990c91572446491748538f361e3c66484551c5a0b7c827829b28861da2427d05f07be459c41883810f36403c3cc878f10a6424c427813b0761214e1ef9285279606447f0884f10a60b7c01f931ea4731e3c8b3879b201e063493f9238a50b22c49e5527f870e21047f05239a2ce0e1c807818d20be008493a83df01c220c41c0879b0f1e382c4198daf24fe48e42278cd905be0a6c1d9527faa4e501282fc3df22ce20c41c080e10e4649fc9428e0b1066417ca0252858e4649d41ef8831070203843cb878f106649fc8649227299a4466abb9119286a2794512865917b149fe8078cc9076238b408893c0a4eb3c343c78799201e459c7eb8f6b81c21e5c3b58f6a9faf22c430881911fad3dae55c8a9b1ed6216a8b3c79701c220c41c0876b24ea459c8ba927f15e6293293fc83101c24d3493acabb24e721dc4198f40a2eb45d45675167a2ce278a930ca3d0b5628e292ac255055d48ee2b68470a47305049a980f2870320c41c046b383ae06d21c0c83501c2403c3cb876b0d660e048ee523194120fb451d51dd957229ac8bdd2fd10b50e06045861107020c6a359c6b30f2e20cc5dc80e1201e1dac635886510b51aceaf1879701c2403c3c7876b0d660dec6a8913d0f4622c443295aea0ef4bf4535505f9b5e549a3d1c45923ba114a089cf831521038680780e122f6044c3d1906101161c442eb884b0631044e3cb8ab901c245ec3cb95b9201e1dac42d811318d6477a089c78f201e03848bd811310761dac02e879710b622d41b39239227a4ed4763c3df08a5044e3b5900f2b7203843cb917b24622b5c3cd87992476417c763811309464182089c05d24aa19dc3238ad10226519c18d505fa2f601743cb80e12b72403c3b58c6b20be41dc92a4ec7892e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x20cc50689b314f20fdc8ed40df9336213c1fa83c510ae0ba4686903b10be1dac29c80df0df21f840db8275191a384446f891900ca081c6ed81c927e606847be93448fc3266c06f83c520761dac42783f505d20c3c02f8f0d0bb61294521871d115e577c16d806481bf0f1442f903b0a7234344cd87e705d2564c39e80df22563cf41fb8835141d037e81d95930e7a0f1442f85391a1a2d2c4cd884f07ea3f6406f8a3d11be233449488f50fc206dc0e18ddb13a11f862de83c505d231ec18793c5067e3c9206fd03b2b260f143b5899b109e0ba41ca84ab1e420c3c02f85db190e175c06f861509523e243f0941b005a00bc575864b041615d48d8825925ad3c8681d83c510be213c7ec873d0a7234341fa82e9036e070c0de88df1252367407f86470cee316441a8a031bb627124cdd4ad13353a8e019810a93372a6c1e2886f20761dac42782e9072a2d2c55380650e4a20cc5468b610bb6129424e899b07021c546b18d612cb5266e42783c5169620d454682e920761dac5b085db290a32c407f9344909f089c5468f2714d50fd64278ea30df20fd453583e71e420ba44cd86771c553c861748af30ed60f9c6ac823b109e3a8c37c9593078a20d43b187670fa211c42e985db0c32017cb29830a87eb10ac1e282e90b7a3b3c7f190af044e0f1442b83f5151208ac8d24ea3979e215c75185bd044e41da751caf3109e1f9c17483e71e7a2f3c29c8b91025a3a8c46f898d0f1a2d1c6ac8747123206840e48207005225f476acbcf07ce2e440968af30a720ba4032882f0d7e18d43374ea39d462f3c579876b109e490c1a8833b05d20f1476a822b106a281c5078a0d0c323c84505925f96c2175a921c3510676215c2de8ea31daa08ac11388649d4720d4921484f979e0f9c5c8812d15e614e46ac82e91e7a0f14427804711be236c46b8919125223cc4808ab515ea3a8c63d835100ea49bc2e0810b006606b44174ea3834207241f382fb072a081c706943e909f0c2c187834f03422ad446f8af5109d376e87a872b070a0b6c30c86152dad2d8602f8b61061d297637e8a5c88c3118475145298cbe217a243c7090e0a121c7f690230c3609bc46b446b88c618e47ae852908d6376a8eecb0b0a5a14dc83785cca2f73a5c2e39623203545e6b058040a2eb286c1a589e086030c04afb4b1d82362c722bec57d0cf61b2289dc4b925ed413e0f68328989f183456b84fc97974904721438187025a5a575c20b01b619123dac7132d9e1ed24a2c67f209d0bd637882f5105d21462be87bf29d9213e48c81c88e47233446d8907118e117c837421d83860d5c10e8c7904de408cb47421d91be236c4a288d5043a0f6a30dc131026a03521c0c1d103b645e2089cab5022629aa03dcab500f629ac113811395722a9c3bf917a81df2ad46258aa680f72aec391811301de01ec4198227070236bca4d43818c362142077c227022603bc391837b243e213c38a871303be128424b8c4f0061044e575807b822601ec1138ab9156a2acc5468a6b0cb22f2a077c723070203ba7fdc9bb148e2854abe8a8095d7562c41a8aea9f7f128427e4d099a12298a575c84f0e461c5438981df03ae3efc2508031092e0a8c575800f07612bae03d8aea9f7f089c238958495d728ac41a8ab91ff6290a451d111007e11c2089c723109e089c077c7150e2625e42508497062501ee391807b044e03bc57596130f2e25e43898fbf0ecd03be39188a31f9e03ba03dc07b1e12449a03dd291106a3f7c391807b22ea20cc55d8ead2276044a8bad6130f2e4f7c38984710942125c01f91110625402603088c69b63175c0438126989f01fca52442382fa0d6c069438b83163642189c7630ece15bc29040ef8716108c30d8835071603bc2c9859910aa03ac4188c4f044e52fc5e98a11092a2aec5218ab9232a213418994230062362473c957b2a460aa46674d899b121f8a627c831157620cc41a8609951a4d3430145d9a21e29f21c5c0eb0716578441892271fbe1764304943c87171dac07785990c3603ac418838b106a21a43d78f0d23b91ebe3b587af0f7200ac141827d0636497c1d78b6b02c60ed49f8898700760164928800a975f52841d745d99b621eba077c61b0dc2186c42a85d90c3603ba2ecc5d9003903be6d3861b1066456a075c729115a167c80480eb005e151cb5b40eba01203ac627861b0e5222b442a859f1ffe1b840778189031e369c656804108de2ebc3d884aca01322b42cf861b0e52215462790090bb303bc37540eb989e186c39488ad10aa167c8ba85d901d640228bac8ad0e5220cc627861b10aa167c8ba8cad01d64c1298bc03f00761af28bad001007e15cc98b4c4f8b3e22b4394861b003a20cc6274db1a7d645d455d958b0b7a1c8c705822710662a246d8949aa7d72ae47868ab527d629b28bacabb23f616f455d8ab527fa45d49f5c76f23b945d655d93eb106a1c8c5518e0b22ea21d29fec8350e462a74705957295d72a6c8938a8d15764fac632409d813a0264575407780ee43e29fac2bb0f0e30329f9ca3d0ca6292a9f5d4a7244d4f8e5068aa506e22bda9eec07f26394f5e591962928d12c8e08d8b229c4b1ef47124f9387aa3e4c7f64e5787de395a7b1d1d111c641e47b153c39a260eca730c777076132de3f787f704da0a3c4624c518cf21a0c65b40c985d2) (ReplayFast.packedGroup 6 0x158455d41ad819a16f41e2809310be40ec29c906d05f606b41a4820706ae3c046db839b8d7e3c521a4c1ad069240ec3bf83c510be41b467a8468835b0e5417d885701be024c3f3903b0ed61dfc1e2885f019a16f429c906d19ea0ba45499441155a4f9425588a115ae1c543898b61036e129477e830f070204dc46688df1e2a23d449486bf278a03142f78628819b037c1f280930fce29c41d08921120246a456680cd078a217c81d82e90ac20e6c18785c100d20b3c41781ad07490f9606680930fce40ec3bf906d078a33d442f834907ca29d42b08469873604b4a8383070342427c492439ba0761dfc1e2885f0a7241b467a82e9119a237c3f08907123224a441781c9060e014c1cd43e5869240ec3bf83c510be14e48368cf505d246a41d088df1202248448c8307059e0c2c1ab81c900020e6e0d09510859f46a41e2885f20760ba42e08069105e042c0a782ce86930f14049885f207614e48368cf505d231ec1878359026e233446f890711ea24a49e285c100d220bc1678abb035b0fe41fd81ad07350b3e6ac8b911d4606b2066c3c501be024c3f3885f207614e48368cf505d218b4857865f1aea29d446688df11b623d44948561019231ec1878359278903261e2885f0cbe40ec29c82e9191a1f5a049c0df078a215c17482fb072a01741a48093059e40ec42f85391c8203245a3830b1b6e09d446688df120e23d449480cd223211a467a830701fe011c1f2810b215e3914062905f2a810f9601983e504cf099c6ac4469952242bc53740cd80ba0d2404982cf1c8203241e2885f1b6e40ec29c8b4704ea00a44c788db0d7e16f478a80cd148e18844cd878c819b0f1404982cf10be01741a48e41019236dc81d8539168e09d446f892919ea0334183c3c505d20e94a83829104cd033604982cf207601741a48e4101922d1c13a83c510be36dc17485390b7a1afc78a8635105e06946f783c500ba0d2404982cf1c82032481d8b4704ea217c6db82e90a72233447a88df12520c2c2de8cf5278a3944234891914ba1dfc585891b00be118418389c51db60afc706843b07c6033471149c594822e9451b446981260b3c81d805d069239040648b4704ea0f1442f8db70a72237c48c8a5d08d23bd2064c3c510be40ec3b5885705f60d4c6da8359148e44644d4877f0c26290456a88a11476032451b47d78fc220ba318d0131ae90b3e720834901260f143eb82cf107220dc55a805d151a0f14836885f1b6e0ba481d8539119a23d418588df125242bc9e280c511b62d1c646882f034a36743189606866329bc3bf8a68859f227c19c835713ae0cc47f88415059e115c0c988392a250cc61a0889f00ba0bec41c951314163f0485783308faf0d2444f8093078a33d43eb833906820d6450a89bb08263ada3ebc05d01260f1467a8a91168e18861e2903b10be197c7934093869201741e282e90fce40ec42f876b0a72376c049873d0efa564c72087d7168e0c2c6db83ad0052263c79f862105d2271453285c100d23dec41746218efa14e431089c50b82299279fc34920761dac6ed80930e7a564c7208f3f0faf226c19c835713ae0b6c3909347103e1f5c020841721c93cfe81d85bd0efa0f1442f85390d7e2d1c6db8f151e4f0eb44e2c539078a0ba44e28c8d105d3c968508ff09bb7037c6ed8ab69c83037c55b4ddb9486376c1e2885f207614e43f382e906a62f74417830b1b6e3e4c89481a511b644ac37987470752011c46349c58dea1df44e24ddb80ba376c51e85b1106e28ea6edc3c510be40ec29c83490d7e017406f82e91bb635d41a98bdd061636dc13a85c11c81376e2de883706921afc02e80df1bb60f1442f903b0a720d4c5ee8db704ea390678a8c8d11b5376e54985b115052a3e2c887d52c121fea049c34900ba037c1e282e90126376cac98a8f155239044308b470cba197c0e288db191a58326edc3491136017406f82fb0f9e1d8479281f12626376c35494b305a60ce423886d12696174c1c191509e4b0f7c79f8d589bb71f3c44d81f1262656fc85040938692226c06f83c505f6024c0db8c7b1bb6390644d8abf1c820d640c989b89e431f3c3b14e41957e0d5c1a0835913ae284c4dc84131149024e1a4889b1c82105c20a80411fe24d1c2cb80929c830d2444d8e410b2222443ea80410e2a226c0c58ff69c830d243548ff10fae1c6402e84710ec22aca6edc7cf0ec625e439091529a1f35645c8823d0202469a678c4710e31271671e87471389323631a85b70342541a1a4c3c506920442643c5851a1d27166f783a893370f14174835317ba44a4678484fa04620ba3f0c275262a297238ec4a52bbd0fd63298a9a86932d2c54d40dfa44e0f14174884f01be184472080df07ea22c44278835069218441e2833910aa1c7450883f71ab208ec81d94010ed61d9c3b194bf26ae41fa38ec61111620ce442a88351e1a1c940108bdf06790fd61a4884f01be18441fa82fb148e40ec3bf876b14823bb438e8dd50e4a20d438a910103a24c2a38ec2fb168e06dc38a8725270d0d261fa8a4301be213c1e282e9106a184487a92e1067a0c2c02f8bd2867b0bec1a489c5067e268206fc84f07ea0f144cd80df147e1c7454c87e118f60cf44e9872b106a47f48b4433d867a20d450647e1836e070c6ed89d28e3b266c1fa80df147e213c38e883523fa)) (q (ReplayFast.packedGroup 6 0x53c466893911ea037c062842b05d20fdc37b87e106ca0c2c41785c12c65053e06f80cd158a0f141748669025a36dc55083a5067222cc0c98ec68217012c21580b9036e033406f83c505d240ec42f876b04ea14e40d6810b0cd2197c0968db704d60e94a83833913ae0f7c0d082db06aa09745448ad7107608e4b1d8a790022294c0a88a9903921c6c48c847712de42ea085d03b078a217c29c80b904ea0ba44668907033e019410387e100a720bc19f8033000206841d183a907f6042a019c0b9207609d41e2885f0a72237c49488db122e233448382e903922fe46ce8053021600cc0a78266833f02e481d83c510be14e413a88d7035a012c17486bf1166064c13587e1105e275c45283df1ab22e440d086351c963c520a8c27517f21bf46ce882f125216d42d988ca809702e406680df078a0ba40258ac51376158481d885f067e0d648268d011ca209d429c88cd11b6067c78a404b859e0544032820700960cfc1e2885710be21942de8065040e40ec29c80b904ea0ba44d88a8906b2340472888cd11b6067e1878907122e2fe40cf404b81be40ec3b580b9036e2b5c38a804a833f0724681819e809718b40a883c5059e217c81d80b92b261cf4025937d0e020d443318b8b13650d461e289ad06b23944187404b859e40ecac9873d0c5a05440328207078a217c29c80b904ea0ba42de83512a260c2c6db88cd11be1f8447a8929105e4f14025830e86a316f406f82cf20761dac1e2885f2b2612ac39e815100ca2b5c31682db0a7202e413a81b705d20db411881f900860c3c4d989b51a1a06f437e88db118e20bc2d9883b135d0c3e81d83c510be14e405c8275019a0ba41ac8d01119a237c78a912b120e24a40de8d9d1a06042a0a8c0df10ae0b3c81d83c510be14e405c82750ed606dc04982e91b522a843168ad71d9e343453888df12520c3c4ee87e105b620bc0a88a1706da08e4118801f03f23bfc556948d037a2fe42558d9d008611a20a8c0b920760f1442f853904ea233448380df05f60e5465880530216054462c430f85f6081c78042cf81be2adc18786bf078a217c13582cf060f36dc18342cf91660ce4a8982cf13ad0c1e17480b9078a217c81d85390fc220bc13a86bf0616170419f8f1484d702e481d8275078a217c29c80cd05d2267c917835717220c2c6db912b04d61704183433f817240ec13a83c510be14e406493a8861f22cc2cb830f0d7e0cfc06f854b007a02e406683c52076217c3b5853904ea2b5c549865f1bf6343c55f912b1a42070c41182db13b90cfe2a580b9019a037c1e2903b10be14e413a8ad706a216f419f89b10c42197c89588db0386032219fc0b9207609d41e2885f0a720ba41ac8d01067e3c521a8c0b9207609d41e2885f0a72215c17491a506b241346808a65067f37ec794430f8b2e22cc35f80b9036e390481d876b1a6a207416d87d10aea564c1879697017240ec13a83c510be14e442b82e9234a459c1ac904d245e34048d98f14861f165c459830f1a6a1c6c16c84a51b7e00c2187cdbf0f610c1e31a8f14859f0b6c78884508177165c69a88251a6e1fea05cc2e9078a0c3c63d80cd2076217c29c8137059e1be405d80b9119a44ac48388f51c820d64417874707460ea40a78047060e042a135d03b01be0ba441786f70e8e356205cc2e9078a0c3c42f8137207631ec04980df04d63cf41d4814f008e02e432c96c70216241449b8351159a0fdc1f3833e86a30ba41e2885f20763cf405c96c70cc616f41ef877d04c60b3c0d68c7b0126215c1ab8bdd13ae1c841aa8351136626e48d289a9164a59947d6804086a30f7c1ca938106a25594526435586ae275c1a0835481730ba41e2830f207609ac1d4804701fe3cf40a783df0efa0b3c42f81370ed606b402f8c7b10ae39041ab8bdd06820d644eb807511de2404085862d169602e41aaca0d14064bbca8940b9817226b451c886506a30b6c12ec8b325a102e639083950e2a1c4c0e8849d263a12bc05c89b3137226a469088b304b90cfe37b836481770b3c17483c5061e217c09b903b0a721dac0d6805f18f6033404980df072a170402580bb0efa09ac79e83a9029e03fc31a810b120a2404479897700ea19bc062835906aa1afc55f8a711526277490a8ad71dfa5a5c5c0864703a218a42fc931c8177012c2e086f9026e14e43b5805f0672233489588f50e7a01d40628359067e0d441aa8a71142e29244ee82db0e42176c2eb849d094a128c00f96bd04724c9c0ed81d1116600c46d4862911d202ec98e42cf85d20f14187885f026e31ec06f82cf0b82012c1f2807506b22ada234c8cd120e03fc31a8f1502162a4c35f81430956191c80c961101b6010405d903887cb0f1442f903b0a72024c17488ef11ea24044668fd904d63cf455883a907f618d408542cf85d20f14187885f026e40ec29c8c7b01be20bc167835900c22ab41a4d0232bb50b3e174903b2b261cf41e2830f059e2a9a183d0af00e90b3e1e2885f026e40ec29c82e91fb23e4446688df120e23d449493c51b3a196416741ad956a033604980df078a0ba481d885f19ea41b429c80cd0b7a06b4316865f060e31ec187805f1616233446f88f512524f141ac8acd1b5218c45418b651e764332183c1ad078a024c3f38cf520da217c81d85390cbe237c49483070c6a2464174882f14ba) (ReplayFast.packedGroup 6 0x2c9c839903308c629e455192072566217c42d95c126b9118e81990731d22238c4738ae7129e23ec23189cf150a300c35d85af1d7202a482746bb8b8e40b42308537091d118e81990731d22238c4a78c1b220a16a4611868308c6411c31a848e88d3298c5338a7319521a0c1cc407d80fa067e953812680fb00445088abb06f201f453f8a6d1a962a742d480a50d060c5c04292d30c6a2aa203ec05b0e8e04ac5e2801114222aec062842b099e11a403e886b0ed61aec1fe83ff0dba1ef43a58a6713a629e4903819f0fde25a429885868e971ef481b46dd95022a7c9d18a6f240e198433291f88d773edc9d1887688d318b4414882d17564f3c8399033182641043de8fb71caa298c46783df278e16b44b383af04762f9a03ec01115762f141bc96690b9201f45378c1314c504ae0088a1102564ebc55d87e7018a10ac5e289311b5e219443b8b6307fe11a454a8a8514e62a8c78c8b671c261aec0948e4e88d30e64533932315110e665b18c751d5104ae0088a1100b6133c09593af06f256041cc412b8022284402d80c50856133c095846907320b7c20486dc873336bc1bc80c5085624c41cc84691e2e0c5c042874b10d62d5443b95cd11811d2e5528f43188111a64988daf08d22a9454b8f4314ea2a1c51a85259c321f6c8f7446998b221dc4398b631d3e28bc5128a2314420ffc3e187bd119e44944b3874a873320fc45a8abb10ee0c8e1ef84508257185c044852529a10046508874700b6133c0c9861d00221ba4234802f0a4e166443388b3240a19dc98b82df2ada0de417d842b06460e541cc844f02560f7c43b8d7887332a545428acf158e4abc6548b6325b643bc760874a825722ac498885f10b604ac6848af914c904ae42f88cb14ee2a04958919b02560e6478c48ab959e29d45438e431112217a433c6e908d2166484447d7801a4a5a374c8ab0fad11a630e93af0022064c35f8a1100b6133c89783792d321ba42348a6314ee2a04542918f14f51ba654b8acf14ea2b248c78ab088d324c46548a6b240e11a44e88a9515222a2c95995c123361dfc471896911ae161c7cd446999521a3486b8635012a2abc71680f6864736ac3748323012a03dc02f8469219243345324469a40e11a451290ad146511a665482ef18b240cc346846911c60e8454846e9952e2b3c53a8ac9146a1964857870d18463e5c62582ef07921184b5843239c0e435c51240118326004430e8939099e016c3a38a110d7e55b437495bb207a0c8c02085930dc50c8e0a18b1d064628cc51a8a23138e2884517919b240e4acc4678ae712e2161cae08866864718b41bc82ef1576381c81983f724420c8c57b4939802228443a381930c3a1ba435f8abb06f224dc143862d14560bbc703922107ee2bdc8398323812a2db484180f711ba00e46a38085120e24a441780310356098c76e814d87460eac095814c84231024670401186f21a7435080410c3a064c8af80110cee55b4508874700b62aec62c887707be24dc2278a23138e28841588e770646084249bc409124b0ebc14d844e91974acc44448a5a35e2e62444d0432561219e7ce8b0a8faf016c1bc81930fad1fee0e990168fe718740c98379062a077c37494d08fbb227c0c98f25176d1f5e70b87d68e8f1d1c1a58a108faf219c3c6c45905023f82113c19306f21b9411386a32ce201023a3c05b13ad1cbe3dd8af68def064c98f42278d4e5922057c8ad044e2f4c308859f1ffe1f7409f80af1fcd1a9617896ae87331a44349916b215e09dc32c8ae70d4a0f4c8d483988d4b240c2d591dc873309dc2d585c70b9214dc09a8b0b20aa0e64349869115cd0e6631d839910ed18d673b80a3240e21dc5b183211fb518c6474931c8c43288451990af144917e66e289f0822f095c1278117021a145401845ef807600f45d781628b83112c51544699ab62a121f2c77f15310f163358dc88753227c352439b8e5a167c6488ff119721f54af4438985b60e0c915436591122a3a1aac00f00610d4632c8c22867f184c982808726190c3e1c18eb6860f09f442242cf83260db430e87270ffa006c05989430082164c6d3920484d707749e442678e422dca12ec06f1781073624a85d2835b4514160419f8fe21f643f94151a9fe31320a7d0b90d9504b61bc90aa82170384596824f0769037e0708ad717010336066865f0cba237a066c85f10b60f4c3c488de81932dc401840b9822a4f5a049c71503a2076c78d40658e5e0e24783801b17aa07340184053a7a61ec2019c09300662aea025c60f225d00ce0198207017246a4029403380660f14025885f05f64dc46da806504d60c1a05cc033078a037c025885f20761dac05c82e9072a081c0298669025a36dc32f83a52a0e0d6456e8353147a06844d48a39147e184c41d8a3b02a2497ca5e4053a0760f1442f8539017209d417488cd0fc2241c029403381be012c81d83c510be14e405c8275019a0ba452483e71ab22e440d0812d11be233446b898d12f6032441786351c9600cc1038ed4819309d437e87470f19012e066810b009602e41e2903b10be09d429c814f033e35640d080c9040e070c8958747017240ec1e2885f0a7209d446b809305d20bec310882f1e02392c1cd40c9a0760f1442f8539017209d446d82e90fc20324019882e833f02e481d83c510be14e413a804b0216))) (q (q (ReplayFast.packedGroup 6 0x3dc44f826881ef183411340dd913a428203ec379062a03dc017807d002258c402d837901ba078c2508333098211d4854851504a503760d88011106e03dc01680dd002228443a3812b00120ed4310412b8bbe031470d826881ef0374008860d06f204ac41b825101ee061c35c84691b4d03de128801101ba20dc306837902c203dc0428315006209fc13d81d3089e0cbc0b5800b05961ae20b0c251041e004406e812b106e58c4306805b06f202d435c8da70ace0364279831d02c200c40f28141243e125c226416186f20c7406e802b04fe09ec0b0844f05970ed45994251841e004406e812b106e58c4306837904a217f405a8317062a534404280d9036e09ec14181df04fe058427c844f076a11dc5e384291be64e22107c011106e01f43068a110e8e0de426084c3041e063401883170ff60c52107c83f0bbe0de4062832f04d2083c05a80410812114c22782d31169083e07b80850a4907968f481e282570044095818d006220dc02d8379107e0794980873283cb061c00885df14221d1c1bc80c505b20794228820f00821024134420f8986094418a82832819079616c871f0e8e0044b1880dd030e284402d8379018a2024223880103ca094433b86b90ada0c5413d8765272e4e541778c590af220ba0f2c8010bbe130c13480412c5a091c10082ae825701f4008860d06f220fc09584c10986139419780fb01fa02d4042804100620b2c0e9844f08b2527c20a8809116904ae06e807d00221834508874706f204ac2fe8095062e0c54a68808504f609fc0b0844f076a0f7c107832682570de433b883702564e742298817089d04ae41f8abb116a3b1c43b40dd907e2b5c1bc80dd03ca0044306807d06421e34256832f0b4a010449b96310b4e19dc09582d3089e0f7c15692f500ba580c98088770db9169e3c683790b4e0c5a2d2c6ad2d7d12b6008860d00fa017406e81e506421e34b1885df14221d1c1bc80c5001a067490f84ad09e61aec397874b0b491e3605a86b10bf91d2e2ca85692b2116962d280412c220b4c40784588e5f28ac02686dd96d22f2a35dcb1d126e32240208595246d0c8602e80110bbe28443a380c504d22c7419041e581ba01f441f805d00b60de401781e5116a3f82197d017230603da0f2c02f002218341bc883f03ca166c1978b1d126e0c84644959909e50cbe02e80110bbe28443a3832e8c43177c197c0c504d32aec51582ef15ee31641fb804d20e6157c0bac0011ba501361778af718b20fdc703903320e6157c6e9803900a20134494882f19620eac1348edc81bb20fc02e801114220de40c6818702ea079406e832f0982130c02082d3254a039480b8abb0a4a166c627854710421cbc5154525a6da00c2197c1e501ba18341bc832f0b3613ec234c0e5062d0cbe0c6963106f200c418b860d01ca13e4b508bc729e90946306899d0bf903760c3832104a23224020859501b909461bc84092c520ebc123825504a25a7c18b940b01ca4cfa190c4c1098601042049629075e0944a054175830e004402e807d06f220fc45a812b246e03742618175084a010206ec60d0bfa2b5c06e84fa82eb004403e818700ba28440b79631018a10ac2618041050e2aeca938a6b153628ac34482ef07ee2ae460191d51f423cf4772412b8022322433b805d00fa20fc45a8379084a482a03ec07d06f20c5c5e28379010a04ac18a92d310d6067c32282832bfd04ae5e2819f02e901f65e2886b06f2067c3b591ed062e0c540428b55036e4e5c3828abb1c7e526a008c01123da1d1c5088011275e017402d8379018a0bec21584cf00fa21941978493064204ac1ef8415082e0104515854b0fce24c426782ef1b5a0c9c54d8a7d0fb6028c86388e312d211a40128131029d11a647188ef1c9e01cc36585c908d104ae21580c500ba22743f3886508a611440b7818705a601043ea88910cee28ac09586cb14ce21b45444493913a01741bc8b53081a467c472818700160024199d017062d0cbe02e886508562614197833314562d4c20680ff075e118c227816f0d96299c78c8a8888c70a6c6ab433380ba219449882fb085627bc1998a6314ee29e42e490af230204d438692b08667017443282fb085611a442f885b0e1a2222197c86512620e541778321065e27bc42d8f9707921e14231833308d3299433c8a66865f0e5419082ef10ca24c4095885b1f2e0f243c2832f08c7298c199c02912ae1aea197c5e90f0a00a46e789570d76299a190c8650c42217c4f7812b90ca24c454a8a8514e61494551407d80b60de40c9861d113e1f747f087a30f1a114ca4f8ff10dc90046b18812b002228443a3805b06f2031421584cf157601f41978333298e4a4c65483212066322c2318a6714e6304c3418c110cd2199c3e390791c9e5762231d0331952306c90385a90dea233c473895f0dba231a190d4c70642299c9c08aa2864320b43418b7d064217a2199c42b08c611a2197c42b065e298c53384690d062e8c43b94fd07be2c74b3a8d870762517ca05833309262622197c4cf08c659a441f94c7240e32a42d484cf0b9611dc29a874b05de53f458e8867065e2b5cadc871290cf0a1c1fe8b63008221d433b851d0f76317a197c2f305e2239c57386a5187a120c197474ba40e32a42d490331836118447188cf15ce253c4af848f1d7e1b760518da288c7) (ReplayFast.packedGroup 6 0x20cc04880e1297e01949a2861117a620c455d883526ae328c057816d012603ac7c490070c8902be09e8eed261a480c02c409380ca20cc04880e1297e11dc9cd40659066024407094bf10622aec05780930216052c4fa8065247204ac7c48a2b1876038c521406581c202bc419954f01221844a5f88310a8e01943f18759055a361ca95406581c202bc7ef809310660244a5f85470f720a04418810b02962f4c3088abb106a46d46a680650eee191c9eb92b6829720cc0488611297e21341bf814b0a8e3d7a0a5c83301222f4c255938b2845042e04980e1015e20ccaa780910c2252fc5e98fdf1062042c426814b095648e4a1185170062074c6c48e78829720c441a854700620a0c18a837b0f5d042e04980e1015e20ccaa78091297e3f7c4188abb13ea375451596cb008204ac2a3810b1b0e49441568c348257553cb6592650081024e07080af1066553c04888311576484c5f280932d2e4b8c4bc87630fc64994a0340af9066024430894bf015e484c5f28eed094a384404992e312f20542057c83301221844095822b0e564dec057837f1fd104ae41980910c2252fc0a58f0703ca04ac9a0414b90660244a5f954f2002184400e8cad1fd23e24426820b1a42360a070c0e110665a12070c8330122038430a814b1e1a20c4948819703a23c0451585d706264f5c3bb872923f907464188abb252220cc04880e11e1a052c1348a7d15361a0c41a83132a4d065e419809101c218545b88ded106602440708f0d14fa2a6c4188abb0d0620cc41a93b52a4e0f7c6a8815fab9a0eba0a5c8330122038430a814b032e057c07081971066024430a91650ba6175c9a284952af6016412581d3041d065e419809101c2052c394861522ca20c441a8197103659547808a2b03a2094c2e941e1a74a521a0e8c7291066024430a8831106a00fc2ca82a3040654c41d881d109e6125495d940a83a3165425f8573281620841419522832f03840a587291066024430a9165005620c40e882d9115e43d400e8f0114562c740cb937300821654622882483a320cc04880e11e1a45fcac9861503a1076e51f8c511475074642e93d1088e175a0afc37b20f9052e4188c5681c320cc048814b01c2449c0af81d10ed609f41418ab903b60c5418d884906f65b3c24e821683b727d4799883310622aec86283ae83a3057c0a5969703aa09fc0ef81db01c220cc048883115760784ade9345093a0164a0585d71456210c34f957682bf03840a58833012220c455d8835044e057cb4b81e12b7a4d14252849d00622b444748115021e175c0e88a2b1086212cabb82a1200610a4472415f8296038411388330122449c3b5815f268a129442280311086212c08a825104a731fc5754251906228ac41a883316662394aab8bb882bf052c0708227106602444188abb0bb6174c421884b0c32389c3bb86771ac24064020816b02be0ec422994ee844f20cc048822704a2192c9a285412be509464198091108a211c425921f04a241842ed8b1500b22bac6be864484a31c4418a422790660244b4b81d703c256f49a2849d11d22d7a0f0d1c50e2503860a5883301220384b4b82510956355457585170062078404581d70c6223a4078864683c320cc048814b01c209446aa8aeb0a2e12acb4b8227006220c40f093cb25da04548058d6484a3052c07096971062076c0ef827b03aa2c24a4793ca829720cc19082cb02961f4457583210596052c690875f04a2046c59083b684a30b2c0a58f8906421f44128802f0b421e5441980911456174c4188843108e212c41382d704fe0c54780425186420b2c0a58d210f7620cc4188abb106a082c28b875f006249dc2e0414b85960c8441980910702094c57586450ec2052c1288d7e84a70b2c190838526b220cc0488e1510622aec1c08a2b07ee3e241299061010e2e1c71343858f2a261c3b1925d04f2208c42088208703357405c935885973a3c54d82cb157220c455d8683064220cc04888350702521c39590f5265a0e1416d91fd1a7e007c5d84381870228ac4188abb0d0620d4a43883115761a0c70a887710e60f7c1d795cd1aa227d49c18ab2888f1ddc9eb438190622aec5d18e14864320c44198a7d15365ab41658831153620cc53e8abb1c2a2e7c5218313174628aa189c833012220c4189802f0a2e192c976923915d6358c2b885471672176c5768058862720c44198d870812102c02095910a3a554a165c833012256ac89388691086174c7c492390c961e7c4224269a31643d41c282db0fa6185469f42538bb6175c30a8f8884a3003488d42278702076c0e880f10c8600c4a74931c82a30c4c3b18d2102a2480c7d6412b906a04ac6904217a84655ec107c831106a2c4c0b141e58456595407541618aea1af2095c61f115a20cc41887bb03121b9441e861f00422f7c55d867702d605941d88ead10f5044e8ef885a81ef45cc5578a73193e2c7c38340d98c3a44fa03ecd53253100461bc801100fa1834b18883f01ee1a6c56b87f30642085c18b80d909f22f1c2bf40f780fa1ba4008837902c204ac07b889f032658c4306805b0226166474586e30cee1a8c020840903ca113c54b8acf0af235e4231909c822701f4374801106f20584b1896990225079633b86a70d46526c43b804104aa23020b0c1930c1a44ba095c01100fa177c5088747018a)) (q (ReplayFast.packedGroup 6 0x105420b84130dd228ac0208a110322110c2cb82ef265e1ec468e939700ba2a3441b80de8dd3105420b80410b2e3fc444d86e6867b00cc4fa41eb85b2364206fcdf914f9032e1738ed080d7183c0658aa70386133c2de83591fb241c41ad806b10c62c2c01488d72046246c49689570e0e1234002846105ce284471a88392bde2aea065c33d09463dcc53e86e91572133c1ac883f1a1a037c56b87270e3e2a344eb8ab50b6219e4329921721d6432c3658da10c72026406581eb1b99037e06f8b808dd3037c435433d9f562a6a06fc2fb067a1dac41f82fb09463cc47d586e90dba2a3402e80df157654dc71346e99e6226dc7d58a9b156a0d64251879715663dcc53e8c131576017454682891422176c17d805f0eee2dfc4348a2b11320ba452192e506150cf63b587b10f422ae47d586dd10ba2a347ab81152b5a2c8c7ba833c8dbb2ae435ecccd15351aee28086570c711ae61b3859d0b2e3c4498c46a3905229ac2e385c908c2121458386f515651a7e16d96048c9748840f6804c8c93113c40884528c6322cc39082db19d6454a310c17b0d95187e3338d2e8c3327dc03789b88c2b011419346119e5e42ba304c76324ae208a0c4c189016603ea2fbc0410b2e1a8c77145c18912359a2d3d0b713ed16963468b6709ca18ec4818108855308041548cc8868728441a189d68b2b0014284906e8b1b3d746f38c1e8aff432c53e4129808e04a4084457980de4c8a2b3c3c91bf5150e8ec911a843735142a1821a8a4b16c453e450b8916195c61144f99df6408a272d1d116c62b9a26bc1f9219d130e5398865191d07fe5bb81fe895b408c38341ff91c6575a0d7c1af03fd12aeb4988e289531fa43674197832e2a7a234c1111575113633c8a7c888f105c2854173948e0d1c50a40b9817221ac3cb8afd0f3a022c26b85db095200346f68e5c82bf21ac434879715fa1e746cc808b1bda11040af831a81734a4455b8bc5088e02e44358f090ed62a340b98ab4817302e40934447888e1134948903d178a10ac435876b156e28ac4fa8ab508d2121e1ac89b688d3158454d8fc91a064104471892b08d2522c3fb44698bee06b20b9d03d088e27d422689b702e60494093417394ae11a42158173072a2a6c2c2867d16a2549c3fb8b8f07be0db467f417388d2081c96d8a9b14ae1614607867d16a21fdc3e28b8f1c6623140b98cb704de442c5cc446986b22a6c52b8aa713ae16140e180130fee218c243444da3da2f1455a8abb0846031481e842b1536295c9d28a7d186e2e3c0998b6510e61f148618e4e888f47b455d44238c0a36c21c3c4c519790e16043837e86af0d5c810438197ea2a7a1bfc38315c10dce10281b30fa61d8a1adc3cf06223fb402f8c3f0e0d09fe00d837306b601040fd827f01910dee0598ae286b7006c1b9835b0062159424a827f03f212bc998427f846a09fc11b435b893e163427e433da032036a190c3731a590c4e1e891d710b903e639680f885af338498942cba79a165c1c5804085431f0c573427b853e5962134c03f0076036a129c0d101a6238c0978dfc84a34b3446b422b98e23002113c17d06b6108c98880d4842f26c433c89b2841f19dc3248dae841705ac92942038eda29020f2c1cf28d907461be9334836b496c98e4197a36e2a02048c091141d05b6044837d03ba0c620b0c9fb279105467b489fe8297021c0a040a1814222fa095c03f06da3c445c9410b837e0f5488540ef839e4802075c1391e29038e0e9836b066503863be877b11ad024e6d989dd124e285a03dc1d71e2d019603d8a9b00ca290c74788311c2a2e7c55d409194822e7c54c4065906629f40488ab901c216c44188065106601ec6d78e15185620c455d807b153603842158065106636bc70a86530b621f6c1cc4091906220cc032807b1b5e2aec41a9291290d01ee0498fcf00f601940498091106629f45358ab920ee27d45ec89b71c16038c4eb822b0e4a03ba071ca6b14fa41dc5ec89b7040e382c1c39077157229ac54688b1126242b42e3805f08ee360444b8021249259cc55a80afa31e2a9a03dc093106601940488931106220d403d80e3004202bc07592751d1d03ae418806510663d0455d40af812620d405740e381c620c4048809300f620cc03295e314fa295c83b8aa70912308a071c09114d502be30f8bde80f70dec61d90f700f502460488e152ada26dc4198a7d013e0194546883121ae2aea048c83314fa20d44188abb1c2a024405780e325c2290a071c8311576385404880af148618442eb8777012243d44fa8e15106a0cf44db809f1c2a0b9c4188abb064e381c1ef83b1145503860328a8c815f56ac8ca8ab8812720c455d8835106601943044091906629f4048883100ca2aec41a934d219a2a32048c0651c2a20c455d883301220e1c0494091906620c455d80651e82526c04882070c2222c442a80af0e6a58dc419883100ca3f7c458861101c230d496281612992174a070c5d324765322057c091040e20c403286111c2a2aec41988351e1a00845ef809394fa2a3483189b68123275c30888b110aa20c40328fdf157620ccb3187251e82559c8da94be80cb20cc0488831106a03845e994bf0c2201949a2957b0236024c422828304fa0ebc0578be51dda328c02c9355036902bea5f8abb02da0aa4a91888f249e19dc20494868127) (ReplayFast.packedGroup 6 0x1f3c3c787611522497424887cf0f1e1d8492e8a95106e2a443908021112a07c444e88392966105c76f93bb1046444412c84430e32030c07d94430ba203ca44ac7cf0f1e1d8441b925d09fe2a449a18895154201745468acd0c7216c4a308a84959b017454683f515712a8602e8a8d13de0fd454bc1db22c22d6c6e34a95906e1f3c3c78761152201742b6826908e24ef2549c05d151a219451586390b5649845ad8a7295231e3c7904a8f95822abc5638a73163e2fd2545d3970ea22764554902513ed2a262cc84f694ef19645354a7188ee1c0a532c763022e1d8252ec07926390b5e44d82d6947b3fc4370406d8b8e1724036901a8437019445b821a944b19f43278c369417025c46149fb9fde1f7c7288be1037a2c124ccc6871331277669d8a5a836305ec6ef419b8362066a074c0e91d8527467338240935328ec14489a89343268414489ce938b315453c49a393da0a244d145698aea15a437149bd95ca174a4d8cfd3154d267eb3a949a933b2a6ca738a6a93374b6455d498fa4ca1d9c3b181630ade2eba4c6c353206926263e09680930f070c8128357061204d457745e78d92179c2a7930891ef0f3c1a98bcf10ba19a4333877d1d362c2c8e983ef127123be3c7876318ce1d8492e93428f53238c4778c750f52235a477d5e50c2b47546764297852e23bc1958073026a5062195c0490c290a5e47b88e31ee20a5c19545af8b9257dc2d78dd2930b3ff47af426587ce44c421989031616099479a417586d63ff47f5404d96da0bbc0ba804c93071bbc25e497d87ce44cc715497b877e44d443b4979905240aa4bbc8db203623cc3ee40179d4e053c00b8433042525be739848c8b431f3c44a8891104650342c885a0929f0bb4463493991b21a1c57349378d12468c43948d991b221ca498cd9f1e05249e884814c91cb1d8492e882091972d8c3d748c18c2e0732458c761075e045c1d848af86360c5c1bb81e2808b011446148ad8efa425a455c7db10b62174334827307b922663be83c710b9225e2e98864911f161460684330d9d0f361778df680470d4c01183cd210e01c4188882d05d60bb42e585c9091211ec09988bf0876244c15f81c891130d4c951848925f640142e585c700d24bf4b21486da18610e204dc1710136033a433d53500e21c047d24855a55a0f447c7484b983a43b42e585350906235c46382ed210d21262d688c6908f17fc98647b9857e397c0e18c6918ed17763098db083032fa4173843706161774063804503024a1c48541cd839a1ee2421c1cd284907a61f081e883ef023c18d41e985de0efc64e8da5074607a40fb426785b6099a420c2e720650d562cf871f1039045e12a824f022e0104288911506a916462a28d9a882b22cc2cb80410b221054169954c907f0b6c1bb8450906b09bc6c748338f122c2a418d18711d9209e04789729037186c699415b86ce3c442278ec302b600ec0d78336902f04cc78a480f8d7222cc40786e090232d5ca12480f9bda0b6c2288f11129a5032404cfc911c60e8213fc617070a09fc1bdc18706f50c16382830510b9200e16d90aa87d70fac5734801a132239a3ffd1e105e20c923fdc83b00211fce09a90548dff120c37f86a5105d1f6676b87d88fc74c4c5fb8b0e8fc32a2c02e8ab0814b029419381571ced1f762e5953500e51f565b392b316190b8e33b82e31b5d1f463b38763258a15bc91447b98ba6175c24f94f88f5f4a3c7488b9887334a3c1cc47a38dda37e23a2c653199a1d148e347a18ca630da3cac65d19dd1e3623e87028eb3175c04392d28e9731d4364885b10be3cdc9af47479052468239acaff10051cbe4e8805d13c11cae42d885f235609dc394c537225517761f58221086d15de21a8149087515363f0885c8a63165c2ce88b32c4a2d3c0ae819116f626f220bc41703e1138e68e8d21103a3b7c27180310a2215da240c8e307a2235a1a7c18108750ace1b08e6c8517064c1b5840708a622cc84a41a9868e0fb48998b9c80d71714145876b03521f9c553806b10d62ae2035c539069e070c1e7878b06123fb4188882d05d60bb4383805f026e406c23b848111b629ac2ee88f3118e01d423e845d14ae01ac3008a9b14fa35244c185e705663c72145c1a9154e0a2c0e1834f1fda4092145caa7079e2ae48128c5b272d06a655381c3069e081c55a82bf0a9a0a2c29892a3203e084c0d481390052255c39490251cbe20ac37784d520521232394caf50e5506a621581a885172ad415f8aa70fee1dfc3a38ab883530a2c5e68311035204bc0fa891d11b517160328ab68a9b0194173834f156a0afc55b8ddd0a9a2a9c0e18af506ae2ae43a381370a621ca401488d712fa19d494485c50959153655a8ab70df21cbc39a8e2918920fb41f483eb036e1d2c298854c8e972aec02e873d057e1fd463b87bb22961dac2a58cf10ec11cbe55a8ab3275a2ae4397874797fe31da397cab515664eb455c834f057e1ca454d872f1852529c8bb8aba8e5f1dac3f4910317422aea2a6caa7156e0b9c55a82071bba0d3c21587351c522f344ca8c4924e60fa41f5812f0372236c4668b0b161a241c2a681291da61cbc02e8a8d0b6e190239ac3cf1e122ae2397c31f085652ba395cbff15711ca6363843b02722f8a392c4130dd2226c22a433d867a28aa374c89b05a61ffc9894413881a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c03b4abfa782508a3a5c67d0e952adeae591908b37166c7df4a9786ce36640b084a50ba6319c54b4aad8eee176c2eb8aa189462a5e41d8626952b13fc3224a938016002480b4a91876a58a40cd4a8d8076066c2794a83875e0ec4047831706360da4ae646b18d621ab40204a658c8a53746404a5d9cb631fcabc86469493185c5b849b193622ad20f2d5cb03c9080e5238203148917a62f48a8091ff226c98945e994fe1dbc542437599b629ba050c5b11226245c471868f0bd2383c05040a78a9e16c425c895f11fe029c778863a849316141ba81111c6643ac5ff8248836316143668e330361285e05188c28e8b16c43a2877b199927be2d48683183a2d9c8d78b631d2926162a890471ed623b2478c7f10a661fd2474c18f0dc5163612a8bae88e320a423842c78cf216320d6c1ad058d03de39e80f691770bac6a148b981824722310c6690c411ede34187b6916f20ac81448b58b562cea316d1f514c900263168008801718b400541238c5a048a322c6451519191e3238a8c9163502c54648a391d22a3228cc5191519190e3218a8c821f043c5464115822a2a3208dc11b1519144e2898a8c8d631ac454646a18d422a3234ec69d15191a6e34d8a8c8a3b147454646ad8d5a2a32287c50f1519147e28f8a8c8a2f145c5464471905611c22c6c64f0b1900d632c8034912f1f9ca2340f78df203da44ac8572b4d21061a08840911b196461944f1818213c2440c8572d6521f68b79218898718b42614567878e159a407c377101d21961a992a287bb4ae41ee40c98c1e0322427c72110f91aee2978cde8bdf16ac35d434586c22efa04dc345013513ce70d85ee81b3036427940f986d603e2058c727016120f61b58984870b185c1c2433b867646e21cdc89d0735202e44f8bf68c7b0da447840f58c2603d221fc72d087d102620494a2822f095c08b417382e618f23cdc79b1015203667385c48d533e1c35447dba5ce1aa2326c64d15191f3e04582228e8f460c52e4739869a26da39bc03100fe22ba032c0651019024e03280928e6701946b8473180ca4ec2395c06528891c9603292c08c470194311439380ca0e4a368c065116d1aae03288ba8c4b019431246a980ca2afa1c7c065071d0e36032838c872301941c8463d80ca2b12315c065116918a603288b88c4f0194314460980ca2a0a2d0c0650c4d1486032862a8a37019441e449180ca1ce220bc0650e610f760328aac83d3019439940c380ca1cda03bd1d316c6238a02ec8371a4601dc0f480c300ba2a3454d8ab9154e29f432985b10cf2216c42f878b0f120f4c46b91c70c763bc4811439d95362ae4329960085af405c66a42238bae176c300911a840346346668a2683e3042431e41e980ca348c55b8a4305ae07a41ca80c300ee1f3c02e8a8d107220dc206822303e219dc1ce89fd13e6194c6668c750402217a1ceccc900ba2a341ce85b1150a2f0c42d876b11610e7655c8aa7142229f41a082e7105e3e446668c75242e1bbc3c487db07b90b5e03b8a9a84471f3c6ae840d1992030c5a988af14ca04f468e41e980ee2a6c0f48a2a84031e2495841e9906e01745468525106e01745468ab9089a1f3c02e8a8d0ca601745468ab90c761d1c5a5839d105d01de3e788390402088c03b82d700ca226c9898ab7157228445218a2b068e07a2111c89b237d01de03283df0402226c41b883900ba2a3420b8b2b111a2adc55c8a1114fa290c2cb8347044649a424882e705e6217442d89f507a241dc32c865d2ada233437389b711ea05bc03b449180ca2adc1a38ab915e6216c58d89f5276641da111c05d151a1f3c44d8837082e29f42d88d5d1656165c10080c3154e20e45088ab9083e1dac3c5878923ea1d844118609103a146c28882290446010c0188315024a27d446b82e7109d105e1008a4300ca01745468837040220e47858a7d0b6228ac50882ef156e030c5538ab907be0efc1a384170082050c42e91bb0f161e2441784718dde1bc41ee441794562ae41df8ab921664fa2152c72d003618748ad40c180ca4ba450b80c1149108062098200842f165c3708dbf09c5080644d87cf03e24c4cadf82010e4a1d82100c89b0f9e4c4c0f895bf01ba0b4c3548677018620dc41c805d10de11c41528d1d0f261d7488685211a56176c006821704010a9603282d30cee226c43794b3103e50742cf87370ba6085e1c18ba92c0d030e3e7878f0186226c10b82a503e24c4c355841529650a960618413042f030c44d87cf0f1e1d84548805d2686165c23882172ca20104210953a842f030c44d87cf0f1e2a449a185970ec201742ce8521106e13fc44891bf0cee1b444de886f1752017454690770c71030e061821715221f3c3c791f50ec2045c5a942179a4620dc3e7878f0ec213fc37c805d151a21bc39e87e7042e2ea4432863913de370c0ed872b0b8d085e54887cf0f1e030c8fa8761022e23bc44083b08187030c54a88370f9e1e3c3b08a9100ba2a3420b871f24ba0a9488887190a7e510c24881f1113a20e476f93bb07be00c46cc8a7d0b6249d410b8c0523b617e2248c0c3106e22f2152c0650f9e1e3c3b0805d1522105c38f925d018620dc31484ff151a00fc1528839053652cc23885a11766174c44b8a971525105e3c7841681871f3c3c7876115220174061871f082f1c544518ea08187) (ReplayFast.packedGroup 6 0x744355816510d61e440e89177266e044454d8a5714862ad453e867904911aae8bb8127011620dc61941d182ca21ac3c88127011621a4355956d03a20c6c18b81b706d22e6a0e8c16510d621a43c886ab024e022c809851a82cb059441c8165106e059443592c3277e45dc0888c4f01121cc43b584770a8e0e043d981d11486295c55a933913ad313e3b58c3300be22e462784770e61314633c9274989f0e046b393750cf24622600c17d068908ce6288c4e82cb08cc41d886b10d208cc9ad816518663004355416582ca2aea627ca45147643bc52341658466313c0b24c5198a229fc54091851445314634690cd1c5652dc8778a2e989f385c3d3d4a70bb105964358c6b1c2e44b43b588690f4e059488d85db264a2994a1186470a8246c401e852282cb313c3228c8102ca483a627c4ff272e529c755874f296d1e9e4358c6b1c2e44b443487a722364c943228b2f2a391e9e4358c6b1c2e44b4434800d1fea14645d7968d04fa191436988448a3314643b242338f4e08cc52187db10d6385c635912d2ada2aec61d93510d2a1a5c33b8c410c8a191c7c48b2f0a82176c6278ead280600f4291845b18ae3edc94e8c5111cd315e7fd8a2e989f30ec9a886950d2e058c58c803f050e148c473845b189e3edc628ca130d4a46f2627c9bb142a1a948084c418d1a4d4261dca7f14122a045f1c3ed1f6d2d3e5a890cd14f11e9e626886910d61dac3d38ab11586359c23b8c40964f4e5cb5547a78466313443588690d561e9c3988f891536313c628894d969e53ba119cc3b0bfe08ac2e9847717c64f9c99b8be30bfe174c809808b0456007c435894d22362f0c006828305021c9420b8233040a526c01f803b0cee2c9c9644be397c6404a628cead188930ee626886910d61aac61d87a71f122a6c55d8c4f1d5a53bc5a88b4e989f2b7c33e9486989b21a457486aa988b2d4454d4c418e6230ee2ed85d3011617fc61d45d58112175261fc1cf25d52f968bb8369043e4bac0e7831717664fdc546800b17c9304e408803097c7022c96947db97c620e460987db005a30f6435886918771e9c3554c338c4e175a614ca4d06ba27822eac49f0ba91f6e70b8c13005a17145f1833926b60c5409381b70fb61cd40ee8e7b06be26ec63089b4982717145f1833926b60c5c18a808b0062076439a4c0181161e9a5fbc01f082e08e25f3c51328452f9604594f710d621a45d980310a821264992864497c7030419c900c97bf064c3098f6097bb055c8d6417782ee447229fcbdd0eee3204323853f26492f762eb85db0da614fc3224bd38cfe2b9a1f5c3e907d52f2e4dd8bf513710e0654e838115312f1e52082030e052f0e3d9886a827b04f443b43b399022cbc1d94bc1824e045456f856d0d6504f65a8867702792efe0cb8fb714fd088e0938f092c3504f643586470c8a3aac0938f090a3e04f411193b497731aac4344bb78a3a19123a8c00d007e456412d4507a9a2168437544438322110cb3742318eaa1d443e38506845f08bc118872d003d2ece96f942297634f7c532831c9757145c3b34b9f822a2e4c6c288b09727147c3b046b58d6a0b2a5c8c5172b092e2e28e945a970f1994330906696ff19847c085ce96e7466c4398ed310e92dc60c98b1d28b64d9c5b4c19316c2145c03c803096c354b402086a10c890a863e282a096af466c68282a110e52d3e33b8644969b1d846ae851700612d2656a8c9715fd13be90384ee915321cc45486c8968f1c0c38486f104e654e259dc01b0e5a470c141823885831f141604079822a3abc0a080790a3e3202324c7b1031a192259cc10f0c8d2cb600d872724192c9e2a285a2868328442e2834113e92c9644e82db22a634d45a64b23822a191a590c78516152c7628e87658d3a19122b4c6e30b46158c2b4876492634c34043901282930f7c2c2842b04e230dc5c7816f0266052422782b10fee1fd43c187810f8a24c2138c6890d0e21c43fa8271228a32d40d64b158cfa194c1cc4b138a2e1912587c0fb1c5e1b9256fc1151901051e89286830b0a3acc5c78b651cee051c6e8911f1c9d1ed62d8910f16c646bc8a48ed7169113c67d593a085c72ad43b78ab8841f1ed46c6820f244622845aa94e908b6128c3938717036e2b7c02f8f751e623eac1038b0f13ea133c18682e705d60bb446188d3003213c441c82e2961f083c251872715be3dd47d591ed05c51ed6798872709462b7c587420f9eea3cc458a92230eee2c4c7d58abb0e4e128c45087b50a82083ca4d42e395760b8ca4d4b158e4e128c56f4b1382222ae45598ab50ede3eac36e4b0f8b8a2c2624389f48c1318241ac89ae8d67516c1d844c79f96131c2d180411cea17f2122d423109a1acc122930c960b124438942d18e420b4440f4aff9162191a2b9c4fb0ae6456a2b7c8b30b2e15bc6df946e84cf22cc13342ab85a60aac41142a785a60a9c4114af980160162576c11b0d42191a43dc5970d3a1b9a166c69d0dc509e613c82cd02c51d0e2cf8c5c871722cc16d838a88e711cc77c43a38cee191a080c3a5074604140808743047a235c43d869111c52bae1dc8a2a95cb42a4b5092f48e3b319c39082db0e3a1c4a571c317063607741c94ae18e42325a56ec721264e207c156949095af08ec1d749d18522274256ac49d0e252b360478a908ee71dcc3b888d6958b)) (q (ReplayFast.packedGroup 6 0x299432286d30bad05de435829d017a02841c788690f3e2bf43ce81770eee04342ed92991f1211bc55d81e7108a1d6c12a86db0da6514a0f3d2d7233a0eba0bbc76b13ea3d5475783b105c2079c1ef81770baa0cb41ac8bf70c062934530847d15610e3e434853f024d0a76050838f053a12d47b384b2871f0e3c279823384662aea279c0a110d21b4c3d68af0871f0e3c43544b3a7ce4dd4346910f21ae33ec2d88b6318da335c76b84b31f2202745e544b593da27fc4fb90ef13f10e3e65580bd01420e3c01785470bb61ddc9088f2a871f00c413e83b5175e13cc3bb92990016146205ed177017a184c25a838f114e167c375818f1f5d0e3e05e85dd017a19d455d80bd096a3eac2ee80bd0c260e3c441c23304d90e3e25a80bd0c264c1452485d3010e2f0c24a886b04fa2f540b1824b007e31fc1c744b59c2e12d23dcc10717e112d605e84b51ede021c09387b88ecf3e243b347b9817a12d433ace3708ee184c3ac8abb272e3aac5e3959525520fb45fa8a0e8c771a6c263452b8f7632ba25ac4b50bba02f2263cf8b0c8912d605e86130eb22aec05e861314ba174c7c4838f8c8a060633b9350817b385c2e280bd0c1e02840c0901300be1ddc1c781cd28720d044fa8a4315d60c2a1c7cf751ee611dc71d93e7111608ae5e18ff910d5060605e8fab15760284115838f017a183c1a086bf07d23ab462b888302ee43344f68a3b1412288c4328bff07722f840c043e98bae07363bb81271d5e00ac0e6422b871e02f430780a10bae1ddc64086470a3a19dc35080412c5235a4115438f817a183c050829d1f562b7a14ec5d30bae1ddc5f240bd9c2e171426383e9202617fc78480a10ba6007c1c78341024e21ac3b5911b001a11bc0f38417053a27d405e8a4d15622984564847d8f72278205ed4871baa19dc51585fd21b202f21f4c4c71e120284263873d08fa215c093886910d604943b583e9163214ac75643e9868227fc5268ab1138229845648a1b150e43743dc886526ee12d41f49267229616043f7452b824a1afc2de8a0b16324aa42eb86df028203fc91885b1221e1a348d7863b054214ac4b1867496333c3c0bb90cd0baa21dc43a89ed1476282434982a110ca58fc04b92869417017c3bb8eaf29d2116c50583df0761282e1a08f0f02ee43342ea887710ea27b45048693054243f4505963e898f11f458c8b310142404c3bb84c71d5a0284a1c847d1662404c02f83411d5627fc5268e391469131e2ff85d3094a3bb41d882a32c52131a58cc47d01422b7c80985ff0ba621ac2a1ccab0a852b7e52e89ff15622b0c50d8a870dda1c2e1738df888fb11f4784870a8f5b1914388c7772c311c2e23e80a1163221a4093853f045635a433b86470446191229fcadf022a3e24291d3250c8d11f623e80a11632007c1c7886910d614fc5aa87ad15e21ddc08a88450bb63ab4369849d0e161c443228523007e0b8411c822b18ae3edc9384af18c8e2f94992447d81422c64434886b0ed62bc4756822b18ae42047db847d14fd2c66809869b0eee191a578c53f0f66098c3b5839515e2279c5208a4d147628dc5238a03148a39fc3768705037a4bcc5b2847d13a3274459b4af195e230ec5434af195e227a450289ab14c2027c9fd4af18a7e1ecc13e876b163211f623e89f71372284c561809f2b2a58fa23ecf0f21ba359c376887516da3edc23e87050f923b2c57889bb037a02721e6ca99144e28341e68a9c93532a941f38a2692ab5584a7748b98d1a53ba3edc09919b91e4656483e7145d1d3eab18aba82e310d40b8843682ef26bc86689c082e305c40bb44b5a5b6298454384b50d1633e22eacf831591152e50189a9147d08ae52689c10456286a136c7910bad08ae51a957d150d059653e90cb012a4c7407f8b8c81430284093808b10d61dac78485db08ee0c6c0db8709154d02860b2822b25864efc05080890baa3ce2050c22b277e4b0c050831b036e26c459340a1845620dc435822b107208ac8bb876b00be4efc050839311724e5c8e640a1845645dc0b293bf14224b0c26787db0b7a081c02f876b272e22e4382924b0222017c9cb876b153626a45f5870305f609b41ef8b2b0ffe152c85381c7123225547ee8a7d0eaa1d3c14980a084db1dac02f82fb075e0ec411d827d01fe2b442938a9b13522fac3aa86c70c6617941364beb9372309453f46c7971a29f2136c6552a7209b45f586c702fa1fdc4dd422b845658c40b246aba21e21cc33e8a788457059411586ab189a21ac3b58f0497cb320472d86468d57183c2eb42cd8cfa2a62115c22b011630f2115c08b02ca1aac71d80310c02210c166824b107608ac0b28fab1ee611dc9f3888b9d5a3aaa125c24b175a13cc00442cd9ee638ec01886010d361e441668bad0c8a3bac4458c7e8d57022c3558c3c96632aec52ecc41187628ea048c09114f51aae0b284cf0d7e183c42186ab0f223eac52e8e17187e08cc5268ac315624f9c4e08a87159227843b693770b621f645988c7711c614bc7e64a5d8d56492a3c8ca6514ba174a355c1650c1e210c045886b1c2e31ac3558be5003a0b343d985470a8a07a427e42cd84962eb42798baf2ad200242c982cc8d5721ac6358e1702ca183c421808b01920034017824b175a13cc0b18009007e148c2e9864508ee19dc9a893e683a31084005416582ca) (ReplayFast.packedGroup 6 0x2052052c0a5296902f605e80ed158652dc755447990563d1c75f40ed81da2aea141c5ab0d2237ec08ec65b256903b605e80ed14861d3c7db40ed948e1e447558ac881cb1a6c32240bd8b8a03940438ab5017a2b0c5228a5914da03b4554811d1fae04748e8886b0ed62d54a538fd1024a1fc4348911c81db021c05e8a6d156a29645228ac30d7e215c07689f7004621944448fd723a24b6c585929d15cd03b604380bd14da296407685ab1d26017c435831b0ed606dc74340bd817a2aea08ec69b04e902f655a80bd0506021c5358a57183219dc13a8a4318321a443de8eb1023a27d2183c1bd08990a0e55a80ed017a2aec35f87bd050628dc5d08a0503fa272c15f92db10e61a4c4788e1f253a2c02141c2830f7a3f5c60c886b0d261a443b58b550fe2049488e8a4285071ef40438a391742281c0fe89cd057e3d1205ec087060e2ad407287bd050602f451b8ba11076281205ecfc7107602f2141c7bd010e28e45d0883b140d03b607280870d3621ac32286470a8206c43d985530506023c18a860b01d90dd65378abd15561bb41ba43e3a93619dc13ac22310d5047660c8fb702ae1ef408e422396462d52072cabb01ca529c75583df076217640d8c22310d503961ca86bf010e215c0d8939714d62a9c10181b7062a0c6c435912d01ca0dac0c042038e0a2d144ee41b18b8a169c673830704ea080c0d885ab06ea20ac73e86ed0a161a349038a4509ca26348438b0a86eb0f8c41789dd168a0c0c74942038b4e339c10186ed148a296455e8a6d0046222213ac5c50b4e0c1c5208aa914aa29ec5558a6918da3ac46539207023b4a74011811d1619080e1f1820313ba0dd45a2848904ea4dd4a4e85a90a72219cb2143e38e0a07140de83e3089a29645eb8a6c889b30647db87bd230e055c4e843e3823e29ba193ca05142a284c7e38a06860f02349f341b194da29bc8778a628303572c0478ff481cb21ac3b5808705f602f40728829105639f43768ac3148a2964aca8abd14da284c74986a9064e40fc82284ef1636028c6dc40e5810e02f4435876b0e061c1404681b714ba0c5418d80e5030203b6896886b010e03b407386e30a8a168c2b1864481db453cae58afe81cb03b42d040bd94822aa45588aab17c6283a043c5c5010e290a050c05d1569021e23e808701ca02847ba84a31dee176c30b805f1072284453e8c25136d02860438f090142339c072847d10d6295c3b589f52586044455a8ab30b0a303c4c48c0d0f7e0af40d880bd0cfe1404328853b11ce223c23b8479060d0ee60308097019d0c1e77082e185d6253a072c08715d20392140c3e31fc902f65f786cf0d9a19545858bd2810f02f441b8086817b02f453e4249837a1c1a087ca8114f639f453f9375105e318471e896f0b7206f46f440bd810e02f40878249107204442d88a11282a185c6d84249810e04442d880a113ea4e5c41781db85ce52ea05eca43017a021c961810f153629f455a824914ad048e0bd8655174d043e0438111089a11f2043cabb0b8a290c05080bd05c2021c1dc92d9060d021e043812305c219dc41d8d68810f021c0918f73092a18042eb82e104da38ec323940300b22b44087883b049a14ac94f4123814202f41708087099e076c0918b4f0d560a0414c84b5143a28ec17483fb21d616c476b882f11ce25747ad44b5853221c47158a2321d616c476b84650f69076e17080bd014253bc33b85f903b6558432383e7265511be473846512ba12e2170cabb08de11f433e82e108de02f404384cf169e1aac54d839514fa12ce14c88710b6233ec5ee8b6711ce25748a48465800611946dd422b845628ea237c0bd08de30bc61e8115076111f605e8a9a88e722c41d8446f8cee191c08a8c3c8773339c33e897f147e2a6451389f105020ee41d29329086e041c31b91311d7e378a1c7cf8914c90c1e7158a26810f2aec043883b290e02f47108abb010e02840f4867705c320eca43429dabfe21aa0f4c4c70c8e19143028710810f2aec04381e9017a2d3c4cd8281935228fa043c281010e2aea140cc5b01c9021e05e81e904da189c07280870bb63e244a64087810e570a12cca3f173a28320f4c0e518b607a2125c517190208ce5cf811b1a4107a655d81e9190a176a115cb9d141107a605e81e9010e30f20f4c0bd014207a45a783df1cc107a605e8151187905de313877717ca174a0a8c11517ca176c2e980870c4d03965dc80bd817a20e4072412393da1a340a840e59c2e02f441d80a1017a048c072860f0bae2aec0bb8087024e048c30780bd014203944418aba82ef175c02f80a105c2175c05087772ab2191a072c60f0ba6125424f85d71f5621ac0e68db1010e2f541158bc302ee092c14182810b261a7432286e308e6039c07284fb2b8e07a20e6c5d3093e07343bb822a824717140918f092aa2048c1198f090f4e2aea119c8691e1221ac5788223822a2d52091c1230c264c142e980871f12088c53281270465088e09186130ba611dc1118db11576529c88793748447048c30985d3017a3e242638c810d3a05de4358307175d048e14e8177044621a4093802d00560e3c02f85db0bae4a6436f800d0282048c01d825925ae1eec55d910f10ea28ec1f38a22871f0a740bb822301422aec170c8b9211e27b43048a3b1c72288a111c86903ce3e24111852283cf))) (q (q (ReplayFast.packedGroup 6 0x21c434486870f9241e45088ae7068e151a236cbfb08d9153e01193a48a8f25a45fd854f1ca6235c2a38bef0b1210dc244928a8a9f1de4853870485870b0cb11454797de394c3674545a246235c3308eee8a7f008c5dc453b80462a6a274c4e917e9148e9d2887289d3417471244d993ee38044f844bd856e2a7225dc6830ef22b1446b44b99d9617e4439448b85da406cafc870688df070c2d586ed1bee0bac17687df0e0e0f8c80d446d8fbe235a1f1c5ab0cb655ba13ec58b1ea1072e8e881c7a0664afa076ca6d0dda29a2011ce17004501c63468c58804701c4784802310765622011cabb00e23c24aa58071004629145238a3b21de0f8a011c02308f22ad40e384cf072a03b20e3c3e300e103b653e85ab0d1a3d749038ca710ee4a7423740718b8a290c038883b032a290c55d80ed00e2021c55a883b1d5a32bc5538b6d253a177c35f8a2b14d628441779073210604bc15040ed957609f403880ed00462ad426786bf1076177c5538087290e4fbc96d929d23a2239c4ae8ae714d621c425d8a11038e27d417392d508da421c5f491ff09d23afc04b86c4838f21c494e92db23a2238c0e389d7057e412457784b8838f4b6c94e91d111ce2354103801905f616ac5738915038e196c76485c9039626da15ec54f0aa23d72038cabb0b8a0af4a978aa714860af413e802314fa021c53585a9099e1afc65394ef0d1a1a5455a87c5054224540388353101a0d741af8347038e275c4db8a11024a54d441e8afd08ee148a038c2a1122a1a543e288e310e241145778071038f238c4b48aef097a122c4c287090e061bc40e3415591e2055215ec5c514860af4553447d8a6e14e461142bd857a11e426c8ab508fa29f2236c5ab105e0b84241846d0e0e18bc796447d8046133c35f847c8a47166428b854888fb441c2d49207253a238c473896908fa0094a9a858709061fbc37d882f05c227d215ec4d904fa021c15e887507be0fb4291889289b32ad426c8479154e1f143e18a7d13ea20342d48ca700e2238c4338aee89b32a9c55a847904fa0af401184cf0d7e21ac3b58afd024a1f143e191d111c612e62d584d90916195c3848a310b990af643581270f3e045425c96291a4e1a74020427d84fa2aea0e3c7f718ee0af40e3427daa9609f455d42b7a5aa113213ec27d156a2acc7db883b269901c643285a90f8a1f0c96a8ca70542239c471884b00e201a4943427d90d609f455d418186360c541be818084fb008c0438a43099e2ad453e94a719561dac35f82b707be0fc41f783af047609f401885270a7616a43f787d9160114ee5368b3714d10adea5386bf14d61fbc3f891072096411c15b8b0089b325a426c44e996da4a748e8880123fd137641795f91689008e01185c48687160429c87f680472aec0118a42808b16a47bc8e771d260bd402240bd8b5218d2011c0bd1e12008a033c2070921008e03383e7156a02f426e8a2b07be0fc41f7834308f21afc043934d1a2e148c263887300461a4452a89e911ce233c47184e9099a339c4b8848309b20b848434023810e148c35f8857004514ae08a803080472a9c4fa8489004613a444444dd80ce0f9c5158087017a2ad403383f106861f0c1508a6b10e22a9c52b894712060fbc1f888e307ce0f7c39e84891a2e131c2d584cd1d2654d40948aef0c8239645eb434387da0fbc1f383f1010e0d0c23c84dd14ad148e54185019ffa049a26ecaa714fa12242d484dc89e73d5402044e98b56133443995350d22238c88e8aef0fe113765b2953511c611f6577868088f3021c53544398d4201021a1c7bb0f8621c415088e31206251c535843908f228a45118a1f278e0d0a23cc3df0e7a13cc23c8a5514a2133405b87db1ced11e62d58cc91fae11e43b084ff0c822a9c0948e9288f31cf457e83b101fe003c98786408873283c5048a052c3a0d0e2448e932a6a3bec577850080cf02f4784806710e905567d487f480cf2ad405e808714d6019c5538479107611f46b48155068610e450f8e0714090d0e060834321be0d0221cd0c30bbe1f0c21c84e912b6256426e44e98fda1fac93e898317ad1376468886d09121fb43f582bf09ba2f5c85a927b002911e641d8478825f16ac26684e90d5e10dc32d812f0b91136657784bc899b16ac2458fb8897b161c88e87f688f306543e187c511c60a842ef86bf14ae122484185ab1fae54d45858aef214e3a1a033caa7017a2ad40438a6b0a5613343e287c30f761cf435f88570542239c4b188d512ba14ec23c835d06be005452b848909ba13643f4858117ae42d467b86ef1d7e019c33890cd097911e6291892311c616a4866904515de14fc50f82f50d5e009c24582430b9611e4381453f92c62454613888917ae3a1c33886f1214e160463b81c68a7714ec1ae835f136e203486f89d68a771afc29d85238a46294229dd0cd09e513360438aa7099a14ae6538a7c8a171a5c7b244cd8f8a1f0c35f82a114ae133419c83470682587418b805f1d25133647188570a4616a482290cd0a163a4c4448aef13c6017c2668e868a47122447190830b563f5ca9a911d16164bfc577843525962d1a285c5a9208a3a4c577832b0a033afc5eb44f3993612e4350869d0082095420c83ae898f1a6c25cc6450a2e147c0188aff022a3aba25ac1dd092111f68e880ed8d3603943238517022a) (ReplayFast.packedGroup 6 0x1c71d8dec853b350433e83ca839b0414087c0a71c42549a082c007020a0ddc0af944f240203bc18b829d15222a34a118d990016529c5ba8644820b07a4053834107c6043c43581cd097204140cb949a820b1dac0828a9d1552284c4dc8a7f05ce41cc04f91e70d06365c61588730542478423385b51185043e0538395099e16f416686ab169e12e41b888710966043c1738a08859b029c1ca8e3b1786098c8fd8a9d153e0b344f841cd8c0207342eb43e3800e0f8c1f4cbc11646049a1f1c0a703d20f343558b4f10e20f8653e85b12c0d0f3630083e883d3001c05c81e88777285454f8a2f074f0fdc09e43079d7e1c0a112c0b9000d07a60f483a7014e189c43585d30a86175a0f4c0a7074e0f341128d41079619dc33e81e8859b1ef46328a99222e0c1c6304225814e21ac3b5822518323edc33b83df03d20eec16643cd814e2aac50a8abd153e04f41ef83f7145e0eee435876b1ace11dc73085da874f0e9c10380a7000e10ac1dd8d41045a0f2c09e867d04e207bc70e43cba7c6289a1ddc00706ee513c90080ef15222a3445794231b3221ac005876b294e041444b43a7800e0ddc0538a15153e04f41ef83f7145e48041d783b103360a6c663439f874e275a195ce5513c50b1e14089f88587353c00342bd852a0aca140c9f713c639544f2423d89123a4c97f806920450886003842b10ae01a4944830b04e60f6a0fbca6d21923eda0f7cc191c4a19dc54a41db8b5634920c0cfc920e60fdc62c8af71c0e420c15080a30bc23eea082cc191f6e19dc1ef864528fe57fa065cdd524e228a49228c60814f40f400340238b5617242e38e97004611fc39140879616237c1f58ae712320c940f781c8804716ac74b85c9118e1414482906e800f17140c08a430046153c08884790b56001c18f883b014d001e003802313ea339c2a7811108f216ac32785c708ee251416181db010e1be443781050e7a3d2c0db830907962ad4327857d0b56171c70980691c9a28440fb81ab01963e0458541059c2601a455981051421076e003802303b627d20bdc67f04421b2a065c8f915ce02a4065410585ce25143278e4d0b5638f42f2882f1186231c16388f9120a02a49238ed1020a04a2043c5c5047a021a091c3e30605021e003853f0046021c091805d19ce27d40888aa714d6290c2d5817a83ef193c2be85c70cf243ac6108e0f0a7637620d5cd07229505ee7c8817b105e0b9c5068a150c9e21948bd417b905613344c68f910dde04be58389790619048e0118837000e008c4fa886f010e2ea49cb90bf105d041e75781cf03ed041633d8bd2800f17140118839000d029e5218a7d128a193c2e385c90cf243ac8658c1f1bea383c26880a6800f04bc7848023106e290c082854f0046044423c85ab079a04bc8bb86f905f6171c00387e714fa19e48758c1f1932383c15e86ba800f28441a38006820b153c23c83cd00460444709805f06362a4407f86c6800f16ac2e485c7020e0f841778c9d02f60cac417812308c206ac08280068247065c54084ed08d5041e5118a2f0cf215f46108e0f024504161778e3d0bca20bc14083bb0a8a041c0828def073e14143b88f588a8b18fc3a683aa825f008c41c812e82470a2487590cb0246028c6f2446b8b5628bc0cb8a8105de3bec2358c1a825f2a9c5218023106e11e4011812f00ba04442d583cd0e7a21bc2a785c900be0c6c18b81b7067228442d585c7090615442d58c27156a29f42be87830cf243ac6eb85448aa32514382882b14fa2ad481f81230afa452c340454f8a7e2a6a1e6c479004614fc86a8110874b42f480d412f825e08f641c8022825f04bc0c0d2c3004504be29f80230222021c0978a4115322aac5348aa9141e16ac32783470b9217944a2857d03022b2c514817b1b5a0cac1778e3d0502230c45f83bb15ce1dcc28287c1047a1d4a0c0c1110c9e16ac2e4805f06362a4407f8b8d106e29ea097c0870a7e008c08882fb074a11e42d58181072a0bd41e6864f0afa153c5228a130d522b4c4a282ef025e409c81f8ae68a9f16ac32785c7090615f43b68df705de0bdc50188c70aa106060438023022214fc17d83a508f213342d58181148a2a7450986a9145a384c4a2864f00be171c2be831b09062a4407f863f0a12259c4b288cf0a9e409c81f4181810e008c088853f05f60e9423c85ab18c21db45fa8181079a280442886ff143a15464c4894511cd060629f80870046044417d83a508f216ac5fa848318c206dc37684cd0636017c70985c9141a196c85e912d10d643fc0c089d2874b2a7c5238a6f157a28542d5864f0dda384c61385e5217a20bc26685c70a9e120c4b688c9029e23d4b35428185de0a044ca87b9074914fe8bb8022877b19f42d5928f2499008e29f8c5b004505ee0bd83bd086d153e41690b10d4914ee3308d18825316ac094446d94ce28e48e08a068047008c574853e8047008c2e2430388da1f7c37692d51c9620bc176901b0b960c0c9bc402380462aea25dc6ed0ef2153a094c5c902523c620ffc6c9251e07fa011ca43154e008c29d80870a7e1f9c9cb8a6b290e2a6c559831f107621cc3e391d316c6448c53e899d0b5212ea2a7c1c10e0912ee4178dcb009e12ec63e8bd702fa07fc366453b8a76290a2a3ceb9105d14ee29d80870a9e29ac29f87e72c8a4e5c553883b1566)) (q (ReplayFast.packedGroup 6 0x318452c8a6d089a2d12091c395068206641018a6b02460ecc0f441238682136409481231425080e1a083950b7a0ffc10181ef142627dc82083e284070d0426c92db1faa0f8c5094149844a020c00383830292004478b93af062e06dc535805f18c22964101844d90523a4a0a4c225072a020c0538341089611340a48a6b08b6284c15b89e288b7029c1ca844b089a052453583b3a082466c68288e3119e2b9c49e8967044213a44fb4149800e0e0c10380c5014e04f443581ef07be052465583b314b2185ca3f8844889b47ec225ca9d06e2445c4f887df166e305c0d0844c844b2a9c0418225033e0d02112c083033e28440538083044a112c22d82cc84430b9c96a8eb92c4620bc1108ebe88b70e5406292db0252466c682845b139a0f8c4f5445b8cfa59d400380c50856108c4358afd0f3e04940c6814b001e2304727845b171e1ed4528444b872a0314003842b10ae28344e9819f13e20b9c0e183e30f862ddc3f787811a3d067e0cf800687c7466c003842b10ae0b9c97981c306ae238c8858135127a0f6c1378aef004e084c3fb8e5f09aa5a3a112ca11059a0e54041810502520894535422d8d620dd2094c67d025108960038383040e031405382cd027a108c33e814910d659d457e8385031a052c0078a5108b61ed2082c0a71535020e0828083045a2ad40828083014e35041e590410cfa08945098a011f6e13a44a38f3a844b029c082808307963504344867d2082466c467896709d22aca041cab5154e020c50840558132015204ec9c90b62432c57782f50132027470783068107020c6ca80a7020a089454d847907c6112c9108e0705de0fdc5d18d03009a0a846658097139e3afc0f6854688f3365454d85df2a4e1a243438a6b14563f249108e0705de0fdc57b804d15ce275c0f680971d723eea094c64f1a0a2d5c4818128844b020c6ca80a7020a08948cd8a9b027a410468283f715ce271c4d384792ac2288c6cb8c2b0bc616cc2da906488f3549c33b867d10d6049c322851f0f9d08966ca94391e02289c51489e51402271c4d3924520d6218c820919b11c608945734105956a2a9c0828479156511fe2d5864f20d111e67db87bd07be2b5c59b43ff93a6276460c87bd1c4a2fd43b690410cfa303c59f41e9942653644f14105814e041471082cc821f57dc4158d7b204904161668083014e041439e83952cea21dc1ef83cd03d2043c53743cd800e0ec468b808f115d043e6ca92db16c621dc0f4810f14d2281c4f589cd135a35ac5ab83ff05ce218c47182259d7e261a082c0a7059a089450a89bb153e0a240828a80844b029c003815f010616f41ca842b25b621dc5b1886b0ed6041411284cf07560f344d28a0926ee2e621e6cb57134225444d183cd136a0a2453d43cd8386397c7398cb2875728344e289b2820b001c0af83cd0171020e55a80a7010604147108207075611ae39c8a1087572a6c343868914563f2447388dd123a241c5088261a442381c17783f7124d0416a938083800e020c1bb80a7020a047c18b808f07620f7c62282cc81070984041946483ff07dc537408384c204140538341072a29ac1d5846b0d121a1c04183411556285455e89f913761bb4173806f105e210487e907a8107029c1a0810504c20e5453583ab08d61a1c04184cf03fe11e476589f313ee278ca7684e9128e2dca23cc105068209841ca8a6b15662a9c15bc76d0fbe0ada235c34108ce2aac50a8abd13f226ec173887900de41348358c392d1221cc13987c71d39119e1a080070856215c60c8a13137227dc1738879209a30e4b448273170e36821d5ca99153e2a7488b89f10fbe12f20ffc1e9021e19f43278c1916c617bc0ff4261814e0414233846b0e7a11e433b8a6b156a098407f864684c3029c1a0943907d228ac34386891f9227d401c892904c221c447583ab154e0f0496a824288f3119ca93446b821e19f4a93410f94ce16ac08744678e7a0414053839514d607a41664375976e191c08d804083d316ac087864f0cfa4a3c1de812910e6240c150410f86822a6450689b313e22ca41738107987225e44174083814e04140038521020e020c0878377023e350433b867d0d060e9c82d411f862a2b3418b410f820a041c087822d064e529c5358f2315ee221a087c007014e04140f4810701061484215839514d60dd42d383a7021e19dc08f4375810638145c2905b1a7a1a0c80e8146823f277408f8aab13760dd4b4492fa823f306461b8aa91af626e2087c10f023e07bc3de8e8c823f2aac376811e821f2aa452c86192169041e0538105020e043c1f5d3ed07c5043e0878107014e041429092b7074d0eee5148a2117ae287a087c10f020f001c1dd8377020a007c0838317011e21a41d88445082e53c411b43e3aac250ba1ddc0a7040e04140f482cd077638145ff943906820f8c1f5937f2ac2461c7e4922120e6239c8f0909887d73164a1743e387c6281a1f4ca99153e28340c08a268777029c08281e9059a0eea1f1ca0f13c62694502806f21690eee290955b074f19143238ecd29290b361f4800683d329ac16681e9137626cc51289aa859b27c44fc8a2513d107a62d58e4d138640120e6c0a71a820f2c60283a72ac104160e6810503d2029c166834128720eec1f1952726fe3014ab083a703010f8e30085d72a4e1ddc1d142cd8a36) (ReplayFast.packedGroup 6 0x81c053800708562a6c755809d1fa1020e393800706da101c4b980b7198204ac9b3825b015a07e4086883b017e43ea030c001277e011402b8001014e032c030826d294e2dd432387771542176a030c007155a25ca02bcab50002029c0418057008a02e4a32800710d2047c22081b10761015e08280a701060184780804500ae19dc065800104ea28aa041c001277e0004022808309e2020c02280a70c4e045c0bb85d6822f1aac1b887bd1cca284c1448a7e810701140308001014e529c0658f7501062a6c60c867704ea28ac9b8832a8197011405380b9a3f62a6a030c0010586081c00086f9014e001c2158857019602e408b812300c219f434186890d0e30146e28a7f135e298c5df83fd1caa1ef403792091d8a238c46782731226259c5c381c90b9e1bd40d0928d0ead048e50689b306e227c453c905314ce1aac03792091d8a307482182732bd9045e05c80a70196081c00080070856083c5c294a7276a020c54d8149183102e605380cb0002041405c8117059a0faa08bc67d03b6581a05cc797000e228405c40cb8002011408280cb23f6018433b8275058e011408280cb00c219dc1a091fb294e000408b81b704ea50e40fb8c39134a2bdc4d34117808a041406580610cee0d048fd94a7040e0004003842b04ea50e40fb8eab04e2160c2c286c114ae1c9c08b871b08ee522208bc00708561dac5aa87f1024a0a3468d88c4821f11046ff41078a420e9a065c045294e04141038001014e001c2158f75027a020c60c809da91609c2041cbff288d01866b9805788ce29aa022cf0900032ad45538083000e00049e48045036e318455940458002015c0228aa680af140404140458106001c0008367279245540538061008a041441d8fc91a0641049da8ae707be0274065808f00ae47ac19b80bf02d2191a02bd5cd1cba015c3e883368197022c093404580c20e5400380830002455402f8367020a20ec7e48d032082239c573895d013a032c04786470cee29f453585a9008a3d742e5845d2291032e00380b903fe2eca030c083000e00049e480612b9a28ac05bc0070157101c1d74061800e4f240e78a2b000e101c0af83cc8003000404180a700ab20ec60340018002020c0538007020a018402a80c5063e10ac7e48d03208220ec53593a514fa051c05b4061814e000400380551e0202e41c2812680ab04140418a2b063e001c21583951076032c632867d0f8a1f0c43b8b9902a615fa000c083063e029c003842b00aa018454c89b513e629a40378e13000228a40658c6d155230647db90410d122e648a28295033e27545bf87f516063d3c15986c11d2e2f445fe85ad1bd500061ac806f0ac23f246818be105d2410457388e311ce413461c891511a223ec1e081c9161a394c4f780010b9e02ac24290508197001c20389731a2e0ebc12a8117021d018605380550106001c0308123020e3c04065840714d60ebc11d82031d962cdc4fb4203873e001c2158857056e18644ec8357185a070c41595f718f22e1a083c0a700aa01840918083294e47ec0cf90411d56041c5158f3b128e087427483591371041e053805500c2020c09194a7033e3aac8208a2b1e76041c4a3821c833f001c1b6840712e633040cf844e820f340c8208fc915ce251c1018e71020e0c0c4dc421d93ee1364274420394da206463284e882472a744d989f114ce112c1ac821c821f046c08a804115fa00c43b085751625032e1cf93d528ba271c4d389e5187201bc08740619612029c02a8a9b20820184065868914563f2453589f5136e041e1748e7100de41341e08e9c8197410443b89f514d628ac79d89b705d201bc96a8eb9020d0186166847f14d5015655380a7019601540308083293647ec34181ef107629fa030ca9d13660dc488b8a2713e2048c4bf8359070253b4230852f13f60e5c7db405596120414053813d019616f404180070172133c41d8a2b136e3f248208d0311c63cec291895110e227d453e82e917c22bbc02a846112dd0156381830710520184778805483ff125428f81e994ca176a04ecfc92082340c471867d136e027453e40cb814e020c00389730eee032c66081e90106001c20383af0476529c5ff8a8a83d3001c203836d089e529c0cfc2b11e89048e54e8371166d032e0038973080e332409385db017212540074083956a2a9c0918083000e032c008819f03d20c9c0fb88871caa2aca0f4c19f0106048c05383cb1a8219f40e6419f8106067c065404d809a2bda065c123010603140538341287207a41018d410cfa07340ff82810196081c1108a13140208767388302839b0734302826c8407029c04180c502460d04a1c81e90406087450089e3140e39c47e48d0320824b5474c83c1038a31ea10ec203014e020c0628123068250e40f4885704c23c049ea945d138e279488585c32512372cb11882f047a0872130c0a702460d0404180c5287207a410183b3040e0886820919b20e6238c57388e7127a240c48e826113ca088451043b38cfa2d4462c8129219107a65068a2703d241cc1fb8af70bbe0132101c341014e048ca1c8083084607a40538423027a080c1fb8225980a549a101c0a708465584a9341e99d3e29e434683e8833306f46234123956a048c55341498b0a09c2091c2250106031405380070292048c00883791e2e4ebc18b81b700be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c812819f2bde20a481192f317122b9c023869120ea21ca0d8d07925363d8a0d2c78b1a161e2446f892f058a236c4a9891f16161dd40e1819f041a442c97981ed10b22b9c2db86912499067e0e195ef058a08340fa800511761bc46c7848d0e0d062609b8139062106163508b3882ef0644030414d82624ac2013c1390efe04bc41586ed0de241cc0538903124624fc4b1866f004e090c1ec83f7029a381a0b4cc4b0efe217409c92db1cd21adc32e816920aa235c94e91d111c505a613982bb0e121fdc10984d51f09057e08b9079221d0546459836f0326184c846887b03120102097c1390e0a324c1398f14822f16c4866910f235e421414c8bc880d301a42e240a795ce0a845bb8ee680d329ac55380a700d204bc08681170682054408885ab0cb23e447ec885b22f61dfc54f415186a62a6c55d87b71a71045e08b812f800227f44f8905713f101a60348a6a82570d5c28480470d261902034caa7014e01a44fa810d2c722ad2034caa7025627d4034812f028f20ec1a0412b93ea04ac0978aa6825727d41a088fd06b226dc30e819310760dec3fe801b064229f404a805f0b522b642e584b108ee13d42c9812b0081029e2e28a6b0002029c3f381470682054455789f306b24c8c3f0883b02ed05460a3834102a227d441d8068828f000405381510fce051c557937d153227cc52a8bcf1d9e290451491a9087a217c42d873d00ba0f543b5912b156212148ea928f1d220ef42e7823300de25cc7278841141d02f60008aa3159e34149d380bd15090546535815f0682029c673816913e623f41ac872d05b626d441d815102ee2ac444e8447164905de0008a7b15323ddc5574169821a057c1a0883b02be029c4fa8a9b02d2198ca998a7c82d3198c17e95f682bf29ac553814793ea04be08681179fb2051c0978116828f20ac4168146825f20a437886ef078a04ba053c0a70b89054616d8383167505261eb8e6e828f4b544178fd92352122a053c0a714d5049e2d985b5024d04f61eb8cfd10bd049e01488d712ae22fc2468248814f0004053811100ba049c557959322d5049e053812700ba0434ac993972a11049e053812713ea044432c8bcf00ba27d40888ab314860e6c23789d6824f0004053805d272e04442d589f5105e0b9c9ec40a7814e2a9a091c1151a3a08ca05fc69b0c0e167caa186e30c8e22ccab440a78fce1afc4fa80a7021a295c24480bf10521bc43778e932c4e3f6458340bf968a070c0de81c509ba20b497d8e4b004a23444b48bfd217604e4826801480d3043453e8a570b5212248d48c271d2619ac034834909b9029e4fa80a7017e043455d85df1a72284497886f7148502fe4fa80a7024602fc086412399ce23f4add8cbb0712082c97740bf817e2aea08bd2d5022d02fe7ec80bf0c3a167c4eb8a7d0e5a006c95992070ae6574c65c8a42814f029c4fa411f8c0e167caa186eb2b7e3f2a053c10d090e3f648d492d5022e20a441583c5205a029c4db41179fb246a49dc88d71c96122c417410d80022ae2082c8b305b60db4041822f1a4207ec9db93cc81e322cc93182db197234743dd8d21030a31ca065cf1f10ed02fe0e192d51fb246a4838928911ae406c25640b9a35e1f5205bc6450a3e2bfa053c8d700de43f472585cb116e029a058ccd31439029e41792bd05d60bb480d409d91fa27d2003c6870f8e21ca000c007178a0002041c18b0822115a030d45b08a9000600085c480af29f42d88c50800300048f6800680ab0de40c6808501f9011624e88a280032aec000805700aa01140ba87ab10d50116000805700aa029c0038011008a2ad403094a714ae2ffc607406180c22a7404e83ca80c3001c1bc829d00f63c5cb4c8a91062e2a340168af880ab029c00080611e120152030cab5014e02c47808a2b000e041403080a701623c0402283410196015c000842b10ae21ac5aa8083024a063408a8a1313ee2764536814105ce017c185830d1e9e06fc5c383db1d2e172442489408163011403080cb00ae00040538007020a02dc05c8d410cee1a0c05f860d0c8e191466c923506fe02c459640bf941229fc72a8a228173032c02b8007000202dc00d8727070601141a0886910d62d540c681151286050402f8083142627dc5c481b7047208d42228ccf278502de0828207008a001c21580b71a82295c0a48eaa816f001c0308a6b072a0d040828207008a032c02b80010856215c435876b16aa020c092818d022a284c4fb8a591c3a05041738c0f0fee017c18587c504de23145c380ad890a173a04ec86b0107306433b822280c32ad402b800101963cc4041883b014e3c24030809d1e0249c4ab08c18813b00040658f0900ae029c003842b040e083c030826d0c0a529c54d813d10e605245c240838196000478480a700ae0734030c86b0eb22d54302815080af2ad402b8001014e001c030808304d645549e48367011e075c04e883b1902191c2b680f104d23c44adb409d80ae001c030808322aa023c4b9800100be09ac0538f09013a31947098818813b2a744d9837114ce274c51385ab0b9221cc32b8b0305063eda041c0a700ae00040418f01019628ac00381b112e5020e02280a700c2015c00094a7013a020c54d89f514560ba453589b706b2413475583c107860e5c1fd83f91872410474c8dfb034a39ac559409d808a) (ReplayFast.packedGroup 6 0x32fa166c0430b89000600082e2859700042f442c780020e72162c001151d086e000821a8587000426142c180021b7207bc00101ed0ade000931a8567000492042b18002390a14ec0011c110a6e0008afa852b000445a428380022c7a140c00128e909d60008c6e84e300045dd414580020512137c0010ff109b6000929284d70004b1e426180024fe2125c00129f90926000942a848700046a6424180021b4211ec001158108ee000862a84730004314423580022862118c0011495088e00089fc844300044df4203800229ca0fcc001158d07d60008aa283e7000456741f18002297a0f7c001150907160008aae838700044ef41bd800228ca092c1250246516c3568050835b1e2c419404380862a9a0d4c577069d06968658ba71bc22e320cfcce106e906660008aaf199a2a62082c8b3020904ae091812517163202093c8b30255049609183b081e319f40fa404b824625ca021c0010096010c0888ab91536194c6258ab500ba10f2021c001009601a42de804315762a6c4fa8ab9156a45bc0198fd91a1a1dfc35b9041145607bc55980f1045a4e9453e8b6303f20334414812681e300fc1438255161a2ebc9798a108087000402580690b7a1f9c0218ab913ea2aec07880011572290c1e78a9b10be06a47b640c78f26092a054c6770c99014628e864c8087043455d804300d216f402587e713ea03c454d85df08561f9c02888411ed901467ec916f1a1a23340198b0b1326235c48081991dd2258449088290482014449b87751ada45cc118878d09c101467ec916f1a1a23340198b0b1326235c48081991dd2246c49688db12a604940f9894911f220b44148939257e2c34200832900a202a42dd84611d222de438180c710b20c2a0ccc67d18ca472c2dc865316c61f2c2ac91a303e1049641481c329be067c812910b2bde24dc58688591d21010e03485bd00961f9c4fa80f115361f9c019916f1a1a3f645158b0b11ae264c0928199105e4e5c3769023024624dc0218687161a21044b98a10808721ccb3a87bb0086147c3b4864d04aa1ac20ccc2e71ed9049633e91cb0ca624dc92640f195364e9453e8c7522de3f645b180cd105a31d47ec916f11ae30240de83090b6220a446f899716c6049c0fc9173126e21642bd40cda35e5082025c069009627d4000811110de1afc2de8ab9019a2ad457a877f18960874521865f00660bfc44f8fd914562acc206883914220b9c1d7822104aa093c103931305be202c58840cd80ba4e5c0888837107229f43858a10809701a4025810d019a27d400085bd0d7e0bfc0198a2b1fb2081c55a8abb15662bd43bf8c4b1486217409c80f11e2a04bc9b085271dce1fdc3dd81ad186a24ac28f851d2046516c664804281e32ad4625877f10ba04e455d8af500663f6410386bf0b7a4b6c101821d0426237c5858a7d125e06b43f882a125e63db2066c0f1021a2aec4fa8a43079e1afc03485bd00662fe47ec8af3179e28ac559876b0f12033478a8aed024a34845a640cd93ea290c3f38069034a29f42ff8fd915e61e2468588cd120e03344cb88db16160f3c8948bf900660d6c0de8cd30b6e4d8c1f7882f161a0bb41708691033106967ec8af30f12342c4668907019a265c46d8b0b079e44a45fc80330d1a16c441782ed05c2066643991a3021213942818640820b338416540f1834a012c16d88b3021a27d401980f114562bb40918d210c8e1b6434e917881e3043455d89f5034a012c0348033145606fc4db8d0b1fb21cf421587e70d7e03c452b811714fa17fc0e281990446216c32e88cd11ae243c81192f910c60ee40db81051421088e3c486fd11ae218c81141999816066446d41c58bfe34740c881c5250506660df8223105e06642db422385ce0b8450890db036e04120dfc8b30d3d069608680690b7a27d40c4cab30d7e0bfa095c5ff0d363f0489c883b074d012e0258aba80d7030c03a404b821a27d4111873d0d7e01a42de804b1fb22ad44eb877f1896070c83881891e2a235c96d812b0405012e034804b1486275c0358bce80eb22cc690881d103e165c7d8404b809617fc459842b0fce16f44eb81c3023e57bc0d2863a809710ac3f38fd9006616f44eb8a2b14fa070c83895ef034a2bb40258d2114ae436c68a81f91616236c3b5892d11e60b848fa8b93058a0d5c0218d8f00e906960d281be84670f4c294404b91662bb489c804b0d3a56fc0204223821a1afc03485bd13ea564c9cb902505fe2762110c22119ca1fc2110c8df132e341c4628cd10f99055e0008aaf0fce2b049b291411c4a30647db82910aae4a340ab8ec0843b1e148b6412b92c2070c81295ef21b620a441590230256238a109c68d1ef216c4346910f219a3e445ee8b6321ae0a8450b8b9884171a34685906d10ba2d9459084e4840741b468592db15ea1dfc625865d11be2c2c46d892f12d6254c2c38cb31dce1fdc0e182c0816300cc05841ff947e28341f68e9a834f1d8c0d3881f05360b7206bc0d7059107e642e885b02723f6407588d711b61a0c7bc82e103f21c1427c830c83f330445be8299037a302445591af226d07de009861a83eb3334329876b115107362d8868d221e2d9c8d78b6317910486090804082bf16c40af8bdd219906c68e881b0838b22cc7018fca837f216c32f865d1fb2236c4a988df125e247c46b8b0b15e6)) (q (ReplayFast.packedGroup 6 0x14c0868a6b2122290a037cabb13ea054c029800f0fce0614037810d01ae075408682cd0716342c01087e701ea04141c5818b11661e3c058829117b503d60c588b305d607ac07a40d780a60614037810d02a6003c16687e71a16035c082ca7d14ae2acc0af93db0611035e3c78d21016204143b086770a2215ba040c8b30c260bac0df8193004203d420e87a505b21ad4020406f830a10ac0a98053001e1afc16686f90102050c1c581c901ae0a9411081f10386080c03785ab17a2401432d847b1e9e060c12e42a58fce29ac2bc90ac8523102c0c588b3100e18b422989730721035e353818b1166035a0e4c6a7031622cc2ff86e481030204086418383060724170890c8103054c029800f01020a444db90c114d5041669088b30082516c16981770f620412148c8b3032610742fb4081801e0a442ff88b3176a175c020945b05a60204228883b07210a462ff88b3037e2ed42eb945b1cc10616086800f059a014c7d587e7030a0756535830314f90726037900518720c2c24282731616237c4858919030609740e441858c0e167c459912f0dc206447e587b105a61d0a09fc5391e29018690395d280a7171455d89f500a6018409f8185021a2acc5218a6b14fa0f3c959885d0efa481cae48cd2830b01840a8ca43021a4bc47b6413f82a6003c166878f163a40c457680408243167c152406182a6014c00786bf059a1be4215812100c2043455989d714d604fc53e85a92566481c8d493db235e2c2c46b80290faa242c83c82e312ae060c43a8a110522054452b825d030a26da0a8c4cf0dee26dc5ae8b41091e1bcc3ab413f821a29ac0908ab308561afc03a813f14ae26dc8d48d3127b605420c2c40711663f0a090c78f163a516c0908aed1a41054612e8b0b12164be209fc69b1166064c06bc60b0dc901d6459869b2a85014e55d8075001e0b340c280d7021a146c4fa813f1f56014c2de86bf02a2295c55989b713ae290c9ed8bcf15e614e478a81372665054693f833f03aa548c19a8cce827f0c3406bcfab107617fc809869b04ce0544322813f12623b3490180d70bf9014e576805305a21ec408a86470d3a5b0a168c72115da2d245708ad50cee1a74458887300822bc43dd82d080a73eac0298267061b052c28d42679076088e2ff869b074d061603a8185021e088c4f389e513da4f446bb885d194e0f9c21b853923760996132843480a7014c570927e830b01d4007901300be20ec4fa810d27a250e4185413f8f6204fc94141518bfe1a6c93f83a680eb043400782cd00ea0cf47d58021024e146c459818515da0104169817702a2101c45987b104ce167425282a7085e176a133c031048e2eba0c2c5970d3a36fc32287b10a1e15ba03ac00f059a01d419e806185b622cc56e87b1032221ec03040758e42099c03a8185109d01d63c78074861303848b688d685bb29b43db8a7e81e30c440dc82d30d61003e54d800f06122aec54d810d001e03c453582cd18064f2c4fa866310be09dc21587b70df234341868a7d10760b72054c42b063e0bb40544311824606e475786ad0d620dcca2d87d324a903c60788aba861b1f9c39e912b0a6614dc36485c70cee16ac0dc40f19536003c078830994d60434b3b89f481e303c454d40a98f1e02a2181c65917b24c8a054c407024604841db87bb0ebe02a443940f1801e29ac078842b021a06f63db8a7c81e3054c0078a6b01e22a6a090c1231aca1d8c3b08b9304aa147409040f1859a1c8408682db01e2300c331876b115219dc0dc883b05ba27d20dcc1230c9a1474359416b944206f43db8a2282a727d4087ca2b00660432007c00f0b8902c63c78873016221da007cabb021e003c78082cd14562a6c0958a43021a27d447b8ab2825708e447787bb0fa621cc33b867d06e9043e55d810d001e3c040b5830315360b342158a2b0fce043c9da89f51a1a4e9452b8a7d1566275c5b18e3127b6236446b8b0b019a430c0a98c09125a1b342f681b909a63a0a087c10f02550c0e54d89f5059a128c38f8ea1001e3c0451582dd0e3e10ac18f82ed061105ae4fa8abb001e3c040868a9b145620ec0b582dd9a1a2acc50893db0c3e0b7446b42ed8cfa194c4658b5082d7049454d82cd021f19f43c78b5110e602c61ef87bb0c5a0ec2007c9f50162003c1668721021e07cc5528a4d00662f3c5798a350ca61dac5a48c9715aa22c4640856d01b605ac1d8410f821a02c400782cd0066255439093b514862a6c1ef8bcf15e6194c3b58c9715aa11ca058c9f5021a2aec166800f107602c439081ff290e19dc33e810f16461ec2087cc9715aa0c9a058cead0161003e4fa810d0606146c18882cd06060bf400782ed1576127425282fd05b61c8408787b1061a04545f2410f85b61c8464b95df061a22c41da9629076206cc087825a85db0b34390830305d90c9e4588b492c521ac2176c2cd0e2e06dc2ed805f17122842007c2db0e421e3c75082ed192e2b542528373109e003c3a383b1003e110411b4311859a0c0c7ba851a861b03c454d4303859a0bf4203830706050c265c087b1022a25ca183c40706da1c843248c9715aa12bc5ea931d0e26003c252884e86072ab41d842fd806628aa176c78f0e39052e5768123163a13ca07ac19317be00c407a935302950bae2038fc285d3194c5c642e3a0f2466447142dd9a0a) (ReplayFast.packedGroup 6 0x21d48a282bc81971a5c06540bb950226ec8318a14815b1e1c15d885d04e6363a051d0c323c902763c2858110b614d4731407989b621ca01acc15006901a633580ac806f333442d865914cd00ce50487b7140d005696d821d1619000608680010682005441c8aba802b0054000834113ea23f41ac89b7107629f418f81170856003c01b82cf14ae00cc5b28a2b080e01a434685b1219a2d8c452406980f202ec5598fd11d564e447588cf50d2e451489b4037802a00041a089f511fa0d644db883b14fa0ce408b842b00d22a9c19e8395006e027452b8b650425027620386130b7a064c4fa86bf06420e141bd82ff156633244b9800b17a900de3098193006e024c58e8f55081221145b440378b7a0622000c9f5067a0e540218117002a1afc215800f000229f408d85b1028e2aec44f840d10722844173815513ae042c417821d027a2c2c0818cf3006e1a2c586809d218e0ad4267820d0fe21244629403799e623344a5890711b6275c17385b102be00dc201963f064a028c0f681091c8e19020afcb0b13ae0b9c586809d218e0ad47688f79041a028c779410391ae1eec68393131122338433b8ab30f7e1bd43798749161a22fc081864082ab005419e8147157620e4508840d113e046c000811705ce29f42d8821d027a41b4585830f136e505404f91db0bd63b4476c41538a9a442a0a3c11b000229f434688730236000453e85b1022e1f1410e906d1a16033208dc0010222146c234833d000229f41ca8117002a10ac007831f080e02ec4398b6510ea1a5c5cc828d050e4e445598b1d0082046c4b940bba94e3384049409d95ce0ad40aa4001822e20ec000883714222aec173821d25b604f4836919b25e62c32000c83b0bbe0cf408b80150d7e003c088869b14222aec8cd92f321060f7c0cf811115762acc7e880011061024e5768b1d0081021e7d5826680f30e0c0c98b7100f2403a025c69707f621da00ac10d1536021c00a804b028e044450889b7051221fa043ca9b022e021c088865313ea21bc00a804b1d4a010c50889b705820b9c3b587870ede1e147268d0d0afa05ec53581ab161a22846718f5314ad021e4fa8a9b1576012c686811720da4104508919b1a0a02ea025c83913ea00542438abb10762a6c007842b00660c7c043804314fa4e945158c110f6e526c3dd804b14d500560868a9b0856031400a809d028e27d408880930ca6045c50889d705ce04f410e810b106e29f40bd8dd1174d051e55d8a9b13ea024c08b8a1113ae0b9c8cd813d021634140a1d04101773e8c586409d9072005404e8a9b157602ec41d842b028606f45354143801e20ec062842b162a010c53e93a51822526c3dd804a81774f2c00ac10d1536054c1ca814313ea044405d834100861be410380c50856194c08b8d0b199a485c42f8ce90afa1e1401488cd11b6255c4b3890711aa00540af8a6b028e3cc46438a510cf2373c865415f8b56384c18085c720de118428441478df216f43028ef7190e295a0a1c10d13ea2a6c05d800f157610ac0628ab51a1a41b48208a112336341472786151619045e0078ab4817720e405d410f94524a5451340bb93ea2a6c08682fd10760e5405d800f15760c7c062842b162a148c3dd94a7276a012c14c8a6b0cc61eba05dc00f15760c7c21580691536043401982ed145620ec53e86831822526c4cf87bb12e6046c458851f048611d4322857101b5021e1768a9a8097101c1d7824f00961e6425285170b221522025c52b12e5008e53581bd1535003e011800f10720d02011c5c513ea008c007835911fa339c4db88b305b6003c1a092ef03263c4405d85970e4201a430986ea804717144fa800f06b226dc025800f11fa008c6738341010e2aec5358a9b270a043207acf7714d502c60b58a26810f0c1c087404b801e23f41ac802319ce0d04034804b010e26da025cabb021a012c5539593272e0c12025c73d0fce00cc5158a7d14ae045c02540878e5a09fa011c147001f043407a800f13ea04443f381d5001e04444fa802301ea0b34058805d10722acc37c8d0b14860f3c5e78af30cba1df453e8a1107c216c484582e718921a2c2f280868163050c1668fab01ea003c44d802313ea0174088886f01620cf41ca833f04c600bc015884f1566184c010838d1a160c244998a43079e2bcc1d6927f0bae2c3c0ce805f02de16dc19d8437087628245ee828d080905263298a6680a70b1c0884023821a050c07a80b1001e27d4088805303b6008c5359163136d008e08881db00ba2acc5358a110cb20b9c0a486f714ae2d0c01986a30efa008a068c41325dd014e0a180f50162003c4fa805d02220b347d5815f1566014c53e8a1114ae26dc4eb82e7013e004c6fc86f50de63b441f080d120121a3a029c143059a03d44fa805305f9057e0a182cd001e27d417e8721081a0e2c59283650c61050e08687e7059a1be4007811100ba27d407a814302a329f40408a9a82872a7453f86530cf216c46668c75242e18e4296912a81eb20dc00740b19072003a040c6790e89008e32c85e50d0a008a037c893221e2bdc511400f801e1712029cfab037e020401080f4801f014c03780b1001e04344fa8abb0fce290c1e78a7d14ae2f3c42e865f039a057c0704105a12229aa06bc53707a244aa058cabb13ea01bc0a8400f93ea003c1668fab00de))) (q (q (ReplayFast.packedGroup 6 0x8e0268071021210ac011415b8e3e060c312801d0b3600040c1801d0e3e0d9c0b093c9245a125c27e856502b61c4a0c2c00106ce1c7c90f879b1d4242a401884971d11060e00083670e3e2b92084c00106ce36643d88161094a319c3984107878e235c8958567255501365158109020e02b4026883b2a4e1a440c182ef07ee2bdc8198eab14d6238c39e83a11791060e7348a14809b000408381090bbe28ac03886f90fce353c0a386bf1076013400e8a6b1f1a1964857916b0b560f1c0c1876b030a171c991853722562c2c3a0895b12d6295c4eb869104f90616459871f0c0e167c3a1835509f60b4c9b541838fce1be439e87290b8d01363f380ad0bbe03140269323140d041e2ef81070d7e20ec08d4107800204245158071030a20eca93867714d605ec1378107005a00ac0cf933b0ed6353c00e818d03062c120cfc0012322023c323418d800200b4688802b252e147c28e807f11460c6c98e85f30bf6424cb544107820e0004807818d094208640c4418d800200c43cd8b170c8e137c275949482f7000411d837921a605ec0158085031a4d3c7f0417b82f6403c0c0419d80020d9c015913d03fa3f820c4c02f201e145c94b4185821228ac3f3883b153629aca948a111f42340c601868705de2bdc81988e301c22f220c1d4430fae129a026c3f70099060628b952d0d6219120bdcfeb000105be18a800082bf46c4326415b9026056a084ca2b00e204240a3815302ab39a455a4153800217fc426930d005e05840ef88b30f620b649e0828503660c6c1228fcb167a2ed4b0482c8828f10ac09eca9b00c3003c030410980e2019c5158f7504ce26dc52b8a9b02122ad47cb8fc9208226647a44109945601c40338f7504ce2a6c6818fa10fce0334a948a110d0e0bbc1fb8af720663cf45e4861f16190336000806706ce36643d88a9680ef0004716915480e3043455d8aa700e201dc5158a432aca29f41df8b5b021202544be8fc5231a43343c48f14812b0f9c8dd4071821a2a9c55d809500ee01c40668095085601dc5158a1114fa29ac28582ef07ee1edc60d81810dda071a038ca2b142201c453e40cd8002025403b80cd2ada48f2081c0010c1e210a066c103012b2a9c000842b00ee28ac55d8a7d012a29ac95987b70b522a6c5b38fc51f1a012c6fd80b9101221dc43a82870f922ad433b8ab311661ae437086e70e5636fc0c584e30081025604a800114fa0d9c73491cf0399025600085bd06ce473c7e28ab3012a1afc0828ab518961dfc42e80eb279214d4a60409580020d9c8e78ab314fa012c7e28d9915364e946088fa122de2df45b188d7161a0f7c0a180cd0aba2ad460485ed1a3a067404a807d066e37b484d410580022c7478883671b32347498c807d8002145c5d84077821a2a9c55d80770d7e20ec03e85df145629ac08d8fc5020a39a4991411b945628441fb82ef2a5240cc5b6811a8267003c85787f3215901de5538abb107601f45158a9b142229ac7e286631f4234148b78e9105de01da08dd07311d904261df8b5b237619ac7e28e2b18c64d8c1288434820b16ac32c90ad05ea018c036409780021ae4459836701061dacac98d21104501f60868abb1076042408285df00fa28ac73480ad13ae2844a94864b05de2bdc9108e070d2240cc5e481ed012e2b9c71e88c280fb00042ff869b0bae174c23b94b90c8a2c4c7c4851f0c8e01f4421940303a6093478941098212043208bc00103b2073c609410bac4a0002084cabb0216041451581091cd22a9c508811705de0fdc1df8bf90395045e00085ff109a290ca948ab506ee22cc33b94f72731042e08285ff1456042455d8e6925ba0004521880f156904260828a2b157617fc2e984770d7e177ca5c8109077e38ac9b18c6307ce10d42af828f11d90426000869b162637b4521410590760434081ca2b15762a9c7e28a9b142254a48b78fa11a060bbc081404380862a9a081c68700ef40cc5864067a66e0002032c00f15622a64030c6530e95010e00091cf1565003e17d80018b8a0434082810d00c227d403b8a1105ce045c08183cf000201940218111001e087442f910b2cf204f432981b700be2a6c5799013174a1dac53e8df90e2a019c0a94105820601844fa8105022101de41c80618b8a2aec030810d13ea040c9788a1080c32aec0868001101a01dc41d89f5022e00048368a4314d629f4386806080ef04344fa85bd00ee1afc0008ce71076042408183cf022e41b45e78af30a7229f45e6820b102d042641d800119ce010c37c800f040e040c1e78bcf15e64d8c29c8e9b07de2ad48368a7d16ca2b9c5868915027a4dbc68a41038002290a03bc5c5021a003c55d800119ce01dc4fa8ab520da521c0ff8d0d0d12050c07ad19b253a280a03bcabb107604344fa807701ea042203bc9f510762aec08680771536040c0008ce700864ed41ef868329de39849118c3281eb0004673810326d241b407a8b650f0a28fcae98a6680ef00046738043157620ec03b8f31271a0432084c001001e2a7c52390a314dd040e0078103150101de55d810d13ea045c000906d02062d9452b8a4315364e9403b8f98820700048368a791476343494e91d30285000600085c481971e6428b8b1d16c102b61fd90e6813b02b4009809d0c36217c0998137068902765b28013013a032c58582a115ce) (ReplayFast.packedGroup 6 0x3cac98e811032335cb13824c825b564c42e8ca1025a0efc51b8a410b8228e2096ca290dda0eea079c00111660de4096819305a60b6443d84530082059c35080f30e560214742408d811a35ba12ed55f14d1086e00085ff266e404c10d85d284a7287c510933d1451094653a808d06a22a1a0a4c659029109362448b46844b1dfc130420183fe1dfc4da8a7b0512283a0e5cab70001044e53a81131441070655d8061144e39a454f41139cd229ba087c29b0cb21552057c8b303161a84399408183824152029c201199a28fa019ca1b00662832011c10d0046014c0e54023800202bc029808100460444437810f106e2ea45358659215a171c42d805f08ee1dac9a78b04821f02bc37c80530102008c08884cf1072044c1128f9714d619643868f8d021d08962158a21044a092e3c3916a8417064c30583a8815f0204029802302222ad40578a6a80a7014c0408023022220e402b8ab5043a28ac7cb8837136e284453e83e105de4ddc04f868b1da22c34471865f2285015eab6800080a704340298a9b0102015c01181110ca62ad452b8c2110fd015e10580810046044402b80371536133c37c842b0222194c5a58277044a3e8441c8ab50f0a043e46d8953142229ac17785ab0b8e118424740579536082c0118839004604440878f7500ad065e0cb8a81142a31544dd411381022ad2087c10d00a603140408023022210ac089810f006e090c10e8787044a2a6c3298fa114ae16143d082458d9e19fc6e84243a64629ba112ca2f1442084e3868132821f00040408113021e12441bc820b0046044454d8001243e33343b58ad50665044e000811300450556b188000822720e4008410f8002020401181110426043c0ee816d02261dac38c8477033e438c0aa410fa47e043c3298a9f147e557c54c4213841608366a7800084170204011811b022107fe1f28a9e82372a9c55a86b715350206040810c814b226c2cf861d259e28f2040c0a50046020408d88bc8397008c088861114d5067e1258f7f144102060008023010203143f381112ada060e9918a6a82ab28e490d8a6681bb330c000405380a6008a06cc00103060042052c001014a353c215802300ba04445158ab313ae03744db80810d7e20e450882ef01b2295c009815514d6054c53e912107c2027c9bb83f30d16094a0aac6590b5617949c78ebc81b3000441c8a1101ba26dc6a781110e3e3eac2cf8a6b106e076c32c8a7d013e308c23b8bed01b10206011805d1566044454d8081023629f206ec001113a0de40aa81930826037422b93191fe223fc3748c83100a1c4a0aac0c500ba2acc3f381111536020453e932300ce29aa09fd3231359046e41b80228203000451491cf14590296011805d15662a9c51581111072284417788370f4629f2038c3c910c1012e99090548047043455d802302aa012a011cabb0096008c0388ead1456290c50882ef077e0294559885f10ba226432e8100814b1f9c39e81ca80e3012c0118a2b148643cc69c404b957601c4011804b148628ac5088edb15690256ab486e680e32aec0388023009628ac5218a6b14220294559811b14fa4fbc959850b0f8e1f2404a88991619046e025813f0d7e177c08d40a59456012c50882ef00e229ac0118ead027e1afc3f3873d023632bc5b680a4809701c40118a2b1486559453583bf107629f49598437012a012c132415f91ba4b1c189413f80e2008c0af943280e32aec0008023033e55b40388fab04ce16f409f81fd249504fe01186bf1456290cab289d72c02463404a82b9027d067e55d815f804628ac521956512f62a6a011c10d00462aea066c0010bfe21349428f75092101160cf80cd0211008e022802302ab05545154147894a00bc3cc80c9028d0136016815e808b0134022851a83db012c903880915690116000802300e20d9c022802d0056455490f818995a201fc0c4851f14c906261d1949a80df000428f8bb0808b00040388a2b009a008c037804502c2149c0e3815f8312145c0af900f2b09057e01e869d02bd071e55a8a6b29363aac7cb8f8d1bf6481c0c2c2cb230d011600086bf0b7a3eac02281610a4e12940a3876b10b621741e380ea828f00045af84b50e3101be0268a2b08564ed41fb8225027a00040268023047601c41b3819d02c2301c80781890a2e1d8498192c51ac6500c3264023809a28ac03886f90fce008c0a381c703b60614056806f14d619647c6916b215e171c1e3853722561f1c08341858002051c45986b9003a0614000802d0056064428341858002051c00e86b906ce22cc3d881850e5619dc43987bb103a1c3c18c81eb80be07568568a6a830b00040b087b1028e007435c81db0e56152433b84ff14ee18e200ec0010d720d9c6a7871f030600740c2802d245a4c6424b8f11097e13da0e3c0710a3606fe00088b306ce1ae46cc87b102c2129410c85db0a92508c2868f1108a63ecc228414180c22832011c04d0046146a022c0010322022c0a085db23220112011c001009a01c401188b30d72067c0d587b1030a1cac33b869d0d4221cc78880410f760b4c15582a7055d06ae00088b306ce00b40c8931910f63c420c2c0011a9e060c00e81850e3e1ae445987b102c21d0c1aa84a105a62a242a4856b0fc9067e00086b906ce36643d88161094a08642a48be70bb50636000818902c1)) (q (ReplayFast.packedGroup 6 0x3ee03880fb0046015c23540778a4e007403b804d1576071c5154071800207f400e8a2b00e20416535883b020a29f2038c10d1576000400e8ded01f6008c19c8d99005e032420b8a2b0216007c31e88110bfe29f42de86bf00e2529c9cb89b1154e2254a00910f025d01c639e80711cd20732038c0011bda145c32281e700e21b549a4410b800220ecab68a7d020f29ac082cabb03da0432080cb15069a050207dc02301f611ac00081fd000203ec080801d003e2aec2158a9b082e18f441d8a7d0c4e04343db8a6b102237b2080c001003a2aec2158a9b020220ec53e8683293604343db8a6b1bda127c28b81e88203018408640fb81f6512400080fb003a2aec0809465020a0a7480741058002007402d80fb020205b42158abb021a0704a93867703ba1c64a218105258a1934a01934e820b007455d876128c9040600e806704d503ee00081fd10762aec54d817f021900ce089917501e600cc1a592a081f34f7400040f383860d2c11a40eb846a0d3411040e3a6460184533406f83860d84110401d803a01bc01180dd832a290a05ac231068e08d2037c01d00de008c4eb835d148502ce1ae89cc80df043400e80230086000441d80b300de00740118339018a03e406e800f14562aec5538a5714d629f45219565077e318c7e296270b52481cae08ca7161a0bd44bb829321d102ce0008023003a01bcab68042815f08c41ae81c2812f1d843b181a70a2e147425b934280df0434037801d246501be00e802300de01f4521835f1382269c4d98df1135d01be011806700871b0c521401d821a00043f3802300de00740218d95018a4ebc0c14043803a01bc3f380230086038c0c140438002025c03780b30046042400e80430fce0ce40df80af239e073453e40978002007406293af0fce060a00ec00100de02cc0218023003a36540088021010700049d780f2803b000403780b30086008c19c86b9035602d4084801d0106025c07587b1279a1eec5ba872a81d7000435c88b30186041a041c023067202d40df80af037e16f435f8105056e4e5c21e812f10b90076011806f0672010c05a80b3003a03ac04b8083015f27541b089b4812f000405a81ab05a60b640388031015e010428792590c99020e00780eb1166008c19c80970106216c42e813914d611442df866b081e3c440388217272e04044eb9321105e0bd41b082f712ed03ae000860f0206174c2eb849f27c102d600086b91166064c84686e700e31a7421c406f804601bc038846a815b21dc991868d14c501c602180230672200a037c0b3008601bc55d80011a9e0b6c04b88530002353c16d80970d7222cc6f685271456217403880ad078e235cb07883f07be21d486687bb20f2110c53f406f808602cc00086b9116602d4037872b01d620fa037c00124c622cc0378541107e1d94788406f835601ba075c69d1e2102d60008d4f05b6025c35f85bd1bda149c42d885d01d60f1c51540b38002010c4598023067202cc41d8d950022182c0c9802101f602d42fb82d308b104264f083611381041e412919d08a102ce02187e700460ce441d80b31006041c138813e820f000440182db0bfe213408b810b045e2ccc5bd818b1ec237b2059c83b0086008c19c869b1006049c03a80010086007c2988d4f05b622cc01183390dce20fc0c58b3308522dec156822f0886518a037d62f0001010e0378043289101fe0308aba80df2aec54d806f08560182037cabb00020604021842b0fce008c19c80b30df204240ad8267243e05ac03782dd0c3e038c083406f80021e3c0c6831700de01fa0adc00100860604059810902b6188c01086f908561f9c062805502c2149c5158a9b020f3e84681826f0d061a1ca9f810684df36f41cc40b38302008c05981e5936e038e1b089d681672a6c03e8023067209bc071802d005e1e4c28b8d831756348475a80b31315038e000827d0a3e0c5407194d083032a6c55d80011a9e0b6c0218023067205fc0c0826f04fe00b401787930a2e079494b427f800209f428f851d1e220c5c227821f227a572c39b426fab2609ba13ec00114ca0c5a0c0c0010302189c398838f0bad06060008ded093e176c5d9851314c905fe0078207063e10ac01180c506c624d449d891100fa05ac6818fa102fe18545858fc5154d01f69ad8000808710ac011883b00863654062917502262c5403e411393a60d2c506407d808620ec0118d9500ce28ac7d081130df2031421587e71a0601f434381811b7a216c083877b29aa284a083c85b020e217a0c0c0010046365419c878f03025a62089ca9b0002010c41d80231b2a00440618067018a28ac2158abb00fa19dc343811304fa1eec32292a70a2e00c468e82d911c909f6a69827d10e909be6018a6a808720ec3f3802308d60314021932300ce2aec864826e84e30d345084043953600046a7883b018a010c515842b157601f43438113000210ac515883b0086031455d807d0cee008c19c92df0c8a000428f90172a4901f61cc8c5904e1010e0008d4f00460ce403e804284fb1a1c43e407d800236646f68d1d00f909d638f8cc484df2d44533426793a60d844d94113ab263e8421e885d04ea1cec33383c71a06235c6fd92aa821f043c42d40b98b5202e203bc077022502ee05d8ac884cb1e143bd8abc84c3003c42f87f30b9d01c632f8070849b) (ReplayFast.packedGroup 6 0x749d7802b00b6012c0138203038a070c1bc805503260a2c00882c503e20a0c03b91f71d4d01de0f881f904064b2c35f801d00ee590c09b9535216a0a043b580930c161a6c58982550ad101de3c0858104120d0a02ac001003a00ac02d804b004e07cc9d7820303f207141bc823b00e2109411a8157045a02f2025c00106f204445a9840d075e5734231831d089e02140c38a92804f0004015805b003a4ebc21580c501060a2c0088027048601dc00789cd14ea29a402a8168804f2a9c000802b00b60074041828b00224ebc21586bf004e295c215804b0cda003cb138489085600741ca8ab50efe21747438081168d009e53a8a6900aa29bc5038c4b0efe2174007919b004d020e000802b00b600749d7842b047601c40088083014a02b4057c00f003a0e5454c937d1556300c2c2885f0e1a053436740ad88562a6c331804a814b296c52a95a51895020e007801d072a27345348a4f14ce051453793f50efe45bc334905510b901c60008379080e114423180aa80b70434000801d275e29ac015842b018a016c088840d00e2227c1874071803a0e5401b82430f0a1e1c099405b800200ac02d93af14d610ac0628071048601de32c85ab003a0e5462585c714aa1214125813280e30004007802b00b600749d78a6b040e10ac1ca8071011a564c21e94010cda19ac82a824d04e6464c5ac8aaa80e3000402d802b003a4ebc0388a6b040e295c03b8a7d2b82042a03bc00106f253dc263407180024ebc0158a6b1536300c026d3ab1569012e42f885b04ee00741ca878909120982015c10d0002007401584930fce4ebc1bc80c50096008402681931166107422983df081617dc04180ad04a101363f3842b003a0e54029804d2646038c53a4053801e10f4440937d2b4a04e439d86ed2642302c82a404b800200740158379275e10ac00884070516012c68b8cc903c60c52025c00f003a0e54ac9843d272e21749be8c930272012a015c001003a4ebc1bc80c500b6200c535802b00e2014c0f981c5046a07c40fa8283017a0b0c6828125047a001c6b38bfb01ee1de417181b711ae0c74332921c80e30b6c5a9840d113a51f2029ca6b040e1f9c02993230099014e00788812b2610f4601937d0cda19ac4e18b46809b007409181250762364c1ef88770cee06e2015c001003a4ebc1bc880314d61f9c062810d264625cc0918023ab264cea00ec023003a01dc0158839018100ce55f80008057008c03b802b00662b6a015c001005601dc01181dd009a4bac05a404d800200ac0b681dd00660134000801d0222008c19c8e2d0639013603b9409004500ae03b801d0222008c02980af009a01c40158659247d0136011807700a60134015801d00ba0adc057916b0221014e0628077004600cc05a80a5016603440008033004601dc05a80b302e60f743bf80528167008c0198077014a02d400e805d01ba0004019802300ee02d4ac98053aada008c03b80b5003a014c08840a5804601dc01980b5003a0444052817307ba1dfc0598057021d02ce000802300ee02d4059801c814b00cc00e805d014a01dc00e8111004602d4ac9805281a301dc00e81110486094c91f80d10535037603b812c81a349bc12e40b3ac6202ca03bc077003a008c41c8991142102ce01b811080ef008c03b803308d501de0868001003a01dc06881dd0166082c08880dd08ee1c643b5885281bb076c8708a6a8167000400e811100ee052402d80b301a20774062842b006e090c3b587850f0e1c6423b819f10be0f249a7805f215a299c08c824528f50346000805b00ee00740888023067229acb3482948167000403b801d00ba03446a7810d003a0444ac9803680ef0004019802300ee05b423540778066008c235807180e20074088805702360432038c033003a008c19c805d272e0134075944b2b2601be8e68000809b043400e805d2b26015c35e8110806720e400e402b816628e200ec0230056010c011802b01ba01f400e8105145500ae0008033028203cc0118071020203ec03b8339020e487c00e81271b2a01bc0848f971f1a1c34734802b009a3aaca4d8dfb16ca0612080c9cd06c226b2015c00102c200ac0c4915481f7008c4d38361138d03ce0118071006620ec6ca40778002008c19c801d00e2041c0198d95243e08ec41d819d00de042421581c1031a301a02ac25f139900ce0008071003a01dc0088021004603cc8ba810702820ce407d8491006604fc00081930f36487c3058055065e403c82c403380e2007403b802301e645d45158107028210ac0898033020205ea03bc077021902c634e850f0c9901de083816b0162050441d807682d700040b0802b29a102c60008107028210ac00e8abb047606740b0802f107605ac0bf80b1180e403c7348b9082ff01c400e803f05be007411d8abb00460ce419193b482d729bc54f87b71501041e0388023020e0792093c9bb06c2276a083c001028201c400e8023145629ac0838a7d10761fec0798a1114ae0d2c093415b95762a6c53e8a6b0f6e04320a0c071004607949d78000827f00745158ab514fa29ac50883a11f9232a45b288e280e3083403840fb803a529c53595271d56392438694d70ede33d451591870acd01c600080fb00e2081c00e8023145611ac535805b14ae0434093cf8d0217003c55a8aa70e1a12243bf8b4710b9)))) (q (q (q (ReplayFast.packedGroup 6 0x5a8c00040f7801e4152079d279000103b6398800081d7489400040e38e4a000206ec00f256103668ab800081a3003c47040c39b32000205ec3670001022e04580008113022400040b586360002059c317000101ce00780728163077c00040a583a6000204bc1d7000102360ec8000810b0774000408386ee0002040c369000101ee1be800080ef20dc00b4047ab26214a00bc10d002e2aea010c0010c1602248528930802f00040108081002d0086000801700221f9c03d80b3266e078200bc0170042011c28d80718002015c00881750196290c535806994fa01a42d491ae80d329f45358ab30b522d9c42a4047804200440f08021011a01f45358a9b188629f2010c00f003a008400b80230022031441d8adb008e015c9a68b6d10ea1eec0348a6b1486275c52b91ab05722844559902f1a624ab446d88d720e623cc72582f30d4a11ec3ee40699aba131a023c00f0022005c011883b15b6177c01086f90fce031411c8067269a2db443a87bb008e29ac5218a9b13ae295c8d58c0323a60ae4956912b14260a5c03440478f1e025a011d6410001008600b87e7018a3cc40118083002e00840118f310df21f9c535800f0022031400e83950b5619648b590af04ee290c8e891ab269a2db4956912b0f2a14dc29685cd20de011c17240239576000400e8017004601c42cf861d0d7e5904008802115b61c7c79880c5010a02348d580a510ea01dc43b40a587de0fc41f68a09240e057c05c408d8022290a042c01d0022005c51c8a0707da2e7443a80778cee1eec47487b1104209e427340718002167c30e871f0d3623a485496a10061008e00b8011003a3cc43f380c50046020c00b8f31003a004401180210fce02c2011c00104725904011878f00a2048c13a8097202e06d4690402380021c7c85496a100620454042919127ed008600090a902e9005e08680230042005c3f38027009d008e000956d002d00863f3807700020dac01180170022007441d807d0042052c04640218d7e0074010814b2b26217409c805b0cd601c4000800f003a0e542df8b59036e09cc18e905500be42d45288a59240e46bc956401b814a006a010c0210039029600e814b2b262a9c9cb8fb48047008c0298001002e18748ae4023802e008c05240ad9562564c5618d6f0b7e1bb425d85e5074902960aa804f803a013c024843c809f00740248aa72b264e5c53585bf19261c1438193210cda236c37f8a1080470554267801710762aec00dc01d00360086010843c80370c7c35f801d0296564c42e813900b619ac553800f2b264e5c00e83950e0a16fc38193212c1a120c46d81a312ba0be40278a7d240e44ea00bc7e7018a005c0c1800100360294061801100fa08e400e91f12b9a0ebc0b18b6b054609ea00bc01b00221f9c056801700aa1f9c00d80ad0046005e00880c5156227845268c29002d008e535802d004502b603e8001266e146a052c0a51575005e552916f056629d4158901510be46ac0d688d711a625ac00b870103765852052c7e7014a01ec05680b3802202c6062932308d902b603d8011018a019c5a786ab053221c412c822b199a560c3298b150b62478c2f340a580220554052805594d6015401140a5805a10f40aa824914d5006e00d810c81074c8c53a4081aada014a00dc01b0096014a03dc7e700ef031403e818280a71f9c013c0c50305006e08680270036014a038ca411552295453d8ca707a216a484292ac80b729a4076812e80a7000400e80492ada5512024c1232c52024a00dc01d004e0124ac993970e5a006c30e859f09fa11dc9c9404980021cb41be801b177a465c01884c7024602c40904027840e0044013804900962aec02a800f2b2600741ca885d00a610f41e983d126fa2fcc136834707da1ffc3769173192654e202ac01d005601460918eae8057007409183b52c520ec41ef8b6f084e21d432681670f7600aa025c67300010126013807d08d200b4ac9843d26fa569413686ed1f6900be00081cf09ad00b600e802182463d540104027804e2aea015c51f0eba03e45a640278002003c01380112c62081c015802d2b2610f4601937d0cda19ac5f9826d147e478c1a383ed0ffe54e48b9402d803a048c7578001003a048c008802706fa58a41d88b6f084e057432681670a3e0b5a015c0012c6229aa013c0012c6220ec21f8a6b001e03140138a8715620acc5d482b12b821e2c8168c1d078a236c0249170804f008c010c01d02460ec41ef841b10ee010433b80508023000400e837900225a6403d9641062e00b480b80210222124c5a9840d00160ebc0c38463089d0086086800106f20c5c02f93af004207540008379003a004418b807b202e009c0c98aed0a32516c4928040804f00041bc801d00220c5c03d90172d32144cb20802f062a126c23a8abb04763f842128187260e010422884c52189008600093af018a1f9c0c180010022007406c83792d320c5c03d90170936144c23a80210a3617d43224021800201ec1bc83172d3200bc80b849b0a2611d441d80ab0ea2132a008c001003a4ebc1bc802b00b6012c01381c3038a07e410181f300aa16ac03881930516004411a802103e20a0c7eb8e932a6a017c965919b01fa2c2c30584ef03dd01c60008055003a00ac02d804b004e07cc9d7820303f20e540fa823b025201c411a40558002) (ReplayFast.packedGroup 6 0x196400f885a803310ac00a8a6b003200f69cb9593003a0e5442d866d0cd62174013c0f726422a9a00cc01514d600648b58021803a08441164019802a29ac2158019003f16ac32c801d072a217c2e382770a6e04ca00cc01d0ed6007c41d801514d610ac1038011072a0494b6489b7142211ac26381ff00962ad48be90411896217c3c2919b11ce02bc06e88d50032186a00fc08d05aa520a00ac0150222007c013820700424e5c42d8aa70cbe1974382932101fa068c0d0882f0b6218cc3aa8a7e80430054020801f004e081c02e8839154e004408880c110b6197c32e802114fa26dc55a8a4314224ddc7ca84708043044442d865f0cba1c1499080fd0346037a00ac041003e009c1038015272e01dc9cb85bd10b6217409c8aa719264c8438280fd034620bc01086bf0a4a04ba010c85b272e2a6c333800501222ac2002c85b10ba04e42de8011264205fc38280a111b603f43138953000a133c24640158082007c0138207002200844db8a7d0482216c42e813900a6290c2d886530cba0f4454d88db11ae245c48e803d142202ec8318015156100f6008801d010200bc0a080b30206022c0b980310932145423a84cb007a35f42c792810dcd014e00e851b010200bc0a080b3016e022c0b98d270062126428a8d7d08ea036c08184ca80431cf400f87e7009a0082020c083004e01049cb807080830074082808301de01040b984990186007c013851508ea014c28d811116a6002c01e84cb2c6e1af2029c01d0106030c0938011080e25cc87890fb042a11442278cc10dbe045a00fc837004e019c02b9397003e2a9c0529588803f015c9cb8067004e004400e808301de04140938041036e05cc41d80531c76144c0ae8a8d003e105c111864501d2250c3584057954e009c41d885b10ba022409c820700ae0074116962904aa2dac3b481670c8602da044c0ef020a0104087815d0ba214542f8847480cf009c033939701122a9c42d80a10ca602b62ff8a9a814b020403740a194e2174a044d3970bbe009c2de820710b62a9c03ec85d02721c149908c9301fa233477481a3105d01de040807180de2a9a033c027040e007400b885d154e216c32f80578cba05fc23b85d30bfe1af2029c15d0bfe1c140cc4027a756564c0508026808304040a54027956a009cac9873d0082013653e81cd15750106ac9801d004e1dac020883b1486284455d83ed238221d454d87bb0bfe47d44de814c80830074079801101060b6c0778105029605cc41d90310932145423a8205070e1304a2d801f02ae357c11b4027ab262ad4010c01d0022012407980c70246041401883b101163d3200bc1232c5208b2008c0110219005642e83d1068e25d4417903f20463e7c8f940118022005402b801710a50046026801500ae008453e8a6b08d20044386801710ba410c2d48a43240e46bc94e84808047068c07e40178042008c02980170082076c01380890ede1e143c3885f00ce014c535404180a6005c026878708d20084008948714d629f4ae086970b5203d43ea401780a601040b58527002e009c3b7878714d6196401081db00f9005e020816b0042005400b8111019601c4a1840538046010400a80171e621244026876f1566046419f404d802e2ad2011c0230083005c0264021803a005c00a805300ee0084008885b14ee182c088869b0082039432382410dca150408a81290062039c05880b480ef031400e8011002e0054029876b1076010401082430f0a1dbc03b808910be09dc53585ab00cd02260088adb002a1afc00b80c50cb2197432f829b10b229bc4e68787057e233448781a880ef008c02940418222090434d860b01ca191c57686e50dc2045429e8563025200c402080e70162091c07d828480a7022403b805310a502260298077002e0cc432c85ab13621cf406282430f0a1e1c03ec06710bd01de00e8011002e0054039885b002e005441d81111422014c535801104821a6c00e860b0cda039457686e50dc2063ca40853d0ac600c40208247075e4d5414f807700fa5b34056872e80fb02dc03dc0a5219d01de03d808d24d901ce088876b1362131c127898e80a7015c00a404b844a4df200ac017018a005402580530292076c01b824310be1e143b7878714d6019e06285c9026a00a446d896711e6223403940538222004455d804b002a29ac54d8a7d1886290a025c015002201f4025805300ce2a6c00b8f31092202243298ccd0ed62b54096816480cf004400b801500fa046c029c11103c22aea00ac06700a620dc0a480170022031455d8a9b148619f443b862104864a3c01b83ef0f0e0052029c0670bbe00440888abb14d62a6c5218663251e3a447b680c5068e0fb443a815f0b5d005e086801700ee015c029811080ef005c02e807702220544559400f801e05a20bfc00f168d000610c800082f72e5c000417583fa00020b9cbb3000105b6571800082d705d40004167847e0002074c0e9000105865ca800082bf003c14b415d902200020abc83f000105564218000829b5094000414b915e0002077c0ef000105160b080008283087c000413fa2aa0002096d191000104a6b4c8000824f48040004121a792000208cc79b0001044e9428000821f508c000410b909a0002084c00f1f79041e5af8000820b37b40004101a89e000207ec00f2a7103eea07800081f3)) (q (ReplayFast.packedGroup 6 0x1e3c0b0801f003a20ec15480f9005600d455d402b8bfe042c01585d6806b007411c812b11de28343dd8ba0805700cc0588846804f290c00fcabb0856000c106801f0056004400d80270b7a00bc01a88b30d7e275c5598a7d14225704903850b013e4074171867712124be487c80d300be004c39980b314ae064422487b10e8500d654d81bd157500be00e8011104e04fa013c7e70856007c001820d0056006c01485df1076009c35f807514ae2aec01489d7156628440098d31014600bc3e38078805f0b8c4b4858b1ea2257c4ae88cf13021a645b140279536007c015801b1076198c013885b10be2aec2678663003a20ec21587e7072a4a3c7488ab3142234c417180dd12d205e40a7402b803e007421587e7005600a600e83950cb216ac857932310b63dfc95e853701b9007e0018a6b003e00a40178abb002243441f0402f800610ac535801f005206fc0174029808a146a00fc003003e29ac0a9883b005100be03f8a9a8053000c7ba8a9b004f295c00d8abb000608344eb8ab31422004c30f80071a0a206c17180e111ae21744568834803f29ac001802702a6007a013c20d0a36009600e82110022048405e840712e606bc8788336803f000c55d8a9b0f1e0074215839501520184078851a803700444db40178b560472001c003021900561208094801f2c742c68092800b06c446b40038006044400a80052b264e5c41c885b0cb229ac0078ebb01c5003e0128005800a000c088873d001e214c00f8330801f00140018111002a16f4007801710b6217432e865f003206dc553801114860f4446d89531966133c5cd40199072038a00bcaa7000a504a007c0150022001400e800302222d4c20682110052332468b814b05be022c087800b106e202c0cb82010d790016001805d2b2600540088839272e0064215839300e1000e00e8395001e564c9cb8003154e500442d813926421c0c6498b0b01ee235c4b08abb294e526c755801b251a0fc41f78b35014e2af2001c003001e564c002801710b6217432e865f07a2235c55d801b83622aca002c0030856003c9cb9593003a0e5442e843d0cba197c0134003957600bc00180050036013a002c00f000900be0078003000a003cac9800300222a9c42d885d272e1afc05f950900b50016ac994968007007400793972b26005400883950b7a00bc42d885d0272005c1e88aa70e061c140378c93025e00d423b839311b6237c35f80ed063e254c00284cf0376123400180d108c100d62ef885d07a2004409c85bd0e0602840378c93025e01f423b860107262c2c2ed831f11f2017c01a89c11802298201ac01123a626dc52b8013044d005e00b8a40805f003c012c42b00332a9c00bd3972b2600741ca885b10ba4c84649813901ed003e39e802f003200bc00889b70e7a003c521801714fa2aec011d3770b6200741ca860321ae1a3467d8b6707de026427284651b76251c28480250cba169200bc017002a00440078735003a008c2ff810b10760aa410d810300f60322007cabb002e00bc00a8011003a00a46ca85bd156a275c0078aa6805f2aec00b801d002a00bc01a8011136e29f439a80230d7e290c55a89d7154e1dfc5b2809d0e7d00d6014851a805f004400b801d002a008439a8023098e1a6c127898f045a451c05b4023948600444db8a9b157605f48e9831316f21ea494e8ab4802f1cf400b8019003a0124011801d0057048c0dc939f0761008e55d8017005a015200cc01f14d5005e3f3801d0e7a00540118017009a048c1da83b12b9a038c196816e802f008c00e80170bfe042c68e883b0ba6006412b903102c5005e00e8017004620ec1fa8015003a216c3b5926502c657340714023802a0074014851b002a0074014842b024a00bc42d885f0ed600ac01a8601004500d60088d95006a00741ca885b00ca1e2406e807f136607dc529403593c201844e9402f803a049432980ad004500ae0e4806b1166047a014c0ab2b9a0482011c01d0ba6175c0458d1d0032361412b8e1b1a4100660ae81550062093c3b34015802a006408880470032044439e8023003f16ac32c801d072a007c42f85c707a60f44856885b0a6e00a44668967120e41bc22f803480470054535401980324e5cac98015040e216c42e8aa714d604e42df83c526421c14011882e8033006400a8207002200f401589b714fa010c53585a92b82010432c866b005e284404f855b1486012c42e83d111b6235c48b8ff312ea2a9a025c011136e5b2442c83ed02e22ad2020ca6b2b8216a400e839510b6217cb64847d01ba09dc5b395c901723e9c55a402f803a00bc0408663016e2a6c33b80931cee10640fd8b828057006401e873d003a1f9c0268051005600b455d403d8e7a006400a8011003a0e5401e89b714d620ec02086590b5642b400f90af10b63dfc95e806307a25b2429b8029119a4d343918967120e2db42ca40419076006401e801514d60074020885b0cc608b454d82550d36059c05b4041942200444db801d2d9201cc52183ed1536012c43a817d09522ad201ec73d002a1f9c01e804114d619642d590af10b609dc991801f215a3dfc8d580630a6e44ac036902d05e22842020c03d002a020453590ad00be02ca01ec01d0032014441d802b80562aea00cc015085629ac01e801d0422005400c8a6b0856007c049815a803f) (ReplayFast.packedGroup 5 0x107416c819b016a022c6c54005800a0432007c011041a00bc6ca4005800a000c007800300221cd40ba80c0801f007419c8011041a05bc6ca8407107625cc055802521e252640cd4007805229ba002c0071576146c0078007000a000c00e83951d560f7c9a6842b0026006c00a8a6b215e45ac00b826501b90056001801d000a001c0078eab269a08341ef801323f62a6c21583950bfe010408582631eea1244083876b10b6217432f865d01ed004e00e8011041a0ebc1d88463022a004c043808f039603ac45880310a260392009c23b2961003e55d80070a361cf4003800500061be40078013290e1a4c3488015003e291c53791ab0cb242bc8b580d71efd00560078005000e004ca4386910d2619f40018015003f08745218233253a4d349358b0c802b00749548a9f10ea01043dd8c948027003c00e83950856004c53590af22d609dc10980288027000c106842b001e0014066813c801f001c0028003002200740098021290e19dc55a8015001e0f7c5218d2916da4a744db8a11004e2b9a00ac5170f322e448a6864d22b222c2009c02114d6000c008801d002605b4932808b201d004e116801c800f001441d8007157616f40178a7d14862ad48d592072566329c94e8f951619001e55d80051076001c53e8a6b0006004400e949b294e19dc8878013274a3eac323864529020052009c0d9027e04840a28973012e01642898644800f001c55d400f87620ebc08a95dc800f000c41d80070e7a0014008801d148626dc53e8ab50046329c94e8f95001e4e9454d8c750285001e1068024800b004c0038005003e2aec2de80691485004e0028abb0a361cf400287e7009a00b2002c007003e000c00980051575009e0088026800b177c3f380030022001441d8a4300362acc72b934d14222db401a8e571806474c0be877d0f5100d684180278136017c0b6400580061be432c90af22d609dc01491ab1efe14dc002912a8027004400e883b002638b40b640138f1e40c4116400794d600d428d8abb063e000c0158035004e007c00880071f56290c4db89d7156629f452b8e57194e004c01c87c70d2a21ca01cc03911ba238c48f88f51c46010c8dd810901c210cc42e4043885a10c442f80d5026e0422003ca4300362acc54d93a5000e395c30f91d302fa31d41898b0c806b009c00f8003002220ec535802b072600f40208035157501062ff810b108d00f6058816e806b000c0158011290e290c54d91d30d0e26dc9a689d7156605f415c8e570f5100ae042817b0f62022c05a4027804e29ac28d802700061cf400f87e7003a01340918049047223bc1d8841b1a41009e0138a6b0006))) (q (q (ReplayFast.packedGroup 4 0x4400c8015001e044200cc0030056005e00e8003000a20e40088393007a04440b680e30116025c00b8a9103a2016200bc111075e0ec412d80590076002a009c007000a000c008801d00ba004c41c816d0116051c089900f006202c4127803d050a08a400c4013800e001402e88370222004441c800f832e152c7ca821d04662334483800f002637040028111002230c41d54013800a044400880c1043a152c1198f95119a241c00788d70006282453c80270ca605f42be84aa801f004400e8395135e26cc32981a4800f00740028111000600445a9840d075e007c017808f025a03ac0038ca5002e20dc44f81db112219dcb0340078006007c007801d041a001420683af0026118c1088007113e1f8a003c005022210ac0098007043a00740178011072a00dc0a4878710be03740998131026a26b450380cf106e332a00fc003003a0834002840d075e004c2318b530222005c44f880b08aa04ec004800b021e03ac8898030802f005400e800516a603fc0888a7d05d22a6a00ac8370009004e00e8005081a0ebc5a980030022017441b889d0026023c09680b501d632940cd8891007e0b4c20e82690dae05dc3d894b28027001444e805d003a10341d78b530222000c00880130276056466087b10012002c20a82a704b6043c075401388aa) (ReplayFast.packedGroup 2 0x2eb41da8031094a163c00086e7165e2212005c08b0066043c0058ff48037004c0038019003a001441c80150006004400b801b0222290c119808502da022c1d783b1036603fc53e85b124ea4ddc55a87950d163e545858ae7050e007ca918031094a00043b589891565007e6898032801f00140098839000e)) (q (ReplayFast.packedGroup 1 0x7ac0b6400990720012000c00f003a00140098839000e004400c80150222000c0b6801701160214107801b0842107c59592811fe2002c00680090992) (ReplayFast.packedGroup 0 0xb8a04340008007000a044400180110012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h94 h105 h110 h115 h122 h123 h125 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2890,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z948 u67 67) u115 115),Z4063,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1555,Z2251⟩,⟨⟨Z454,(R u123 Z3244 123),Z454,Z454⟩,⟨(R u70 Z1099 70),Z4128,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1699,Z2387⟩,⟨⟨Z590,Z3441,Z590,Z590⟩,Z1275,Z1860,Z2560⟩,⟨⟨(R Z761 u8 8),Z3753,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1417,Z2023,Z2765⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2908,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z987,Z4079,Z987,Z987⟩,Z1576,Z2269⟩,⟨⟨Z487,Z3301,Z487,Z487⟩,⟨(R u71 Z1146 71),Z4144,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1731,Z2412⟩,⟨⟨(R Z628 u69 69),Z3517,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1334,(R Z1900 u69 69),Z2686⟩,⟨⟨(R u1 Z798 1),Z4015,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1449 u157 157),(R Z2059 u72 72),Z2790⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u123 Z3083 123),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1025 u5 5),Z4095,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1620,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R Z525 u67 67),Z3318,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨(R Z1184 u8 8),Z4160,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1774,Z2437⟩,⟨⟨(R (R Z682 u94 94) u110 110),Z3601,(R (R Z682 u94 94) u110 110),(R (R Z682 u94 94) u110 110)⟩,Z1379,(R u70 Z1941 70),Z2703⟩,⟨⟨Z858,Z4031,Z858,Z858⟩,Z1486,Z2124,Z2810⟩⟩,⟨⟨⟨Z424,(R (R (R Z3183 u58 58) u61 61) u190 190),Z424,Z424⟩,⟨(R Z1056 u69 69),Z4112,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1649 1),Z2340⟩,⟨⟨Z562,Z3380,Z562,Z562⟩,(R Z1213 u72 72),Z1831,(R Z2482 u110 110)⟩,⟨⟨(R u71 Z723 71),Z3661,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1395,(R Z1979 u167 167),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z892 u66 66),Z4047,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1535,Z2183,(R Z2855 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2896,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z963,Z4067,Z963,Z963⟩,Z1562,Z2255⟩,⟨⟨Z463,(R u123 Z3254 123),Z463,Z463⟩,⟨(R u7 Z1113 7),Z4132,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1707,Z2392⟩,⟨⟨(R Z601 u5 5),Z3469,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1291 u58 58) u154 154),(R Z1875 u5 5),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z772,Z3773,Z772,Z772⟩,Z1421,(R Z2034 u8 8),Z2770⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z2926 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z995,Z4083,Z995,Z995⟩,Z1586,Z2274⟩,⟨⟨(R Z496 u3 3),Z3305,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1742 u66 66),Z2416⟩,⟨⟨(R u6 Z638 6),Z3524,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1912 6),Z2690⟩,⟨⟨(R u1 Z806 1),Z4019,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1453 u61 61) u157 157),(R u57 Z2067 57),Z2794⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u123 Z3087 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1034,Z4099,Z1034,Z1034⟩,Z1630,(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z529,Z3323,Z529,Z529⟩,⟨Z1190,Z4164,Z1190,Z1190⟩,(R (R Z1796 u67 67) u115 115),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z694 7),Z3608,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1383,(R Z1952 u110 110),Z2712⟩,⟨⟨(R Z868 u2 2),Z4035,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1491,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2821⟩⟩,⟨⟨⟨Z431,(R (R (R (R Z3207 u94 94) u110 110) u122 122) u125 125),Z431,Z431⟩,⟨(R u6 Z1065 6),Z4116,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1656 1),Z2345⟩,⟨⟨Z566,Z3386,Z566,Z566⟩,(R u57 Z1223 57),Z1837,Z2486⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1403,(R u71 Z1994 71),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z898,Z4051,Z898,Z898⟩,Z1539,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2862⟩⟩⟩,⟨⟨⟨⟨Z141,Z2900,Z141,Z141⟩,⟨(R (R Z976 u52 52) u148 148),(R (R Z4071 u51 51) u115 115),(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1566,Z2261⟩,⟨⟨(R Z471 u66 66),(R Z3261 u125 125),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1124 7),Z4136,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1718 u2 2),Z2396⟩,⟨⟨Z612,Z3473,Z612,Z612⟩,(R (R Z1295 u58 58) u154 154),Z1881,Z2586⟩,⟨⟨Z781,Z3818,Z781,Z781⟩,Z1425,Z2040,Z2781⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u123 (R u121 Z3026 121) 123),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z999,Z4087,Z999,Z999⟩,Z1595,Z2280⟩,⟨⟨Z504,Z3309,Z504,Z504⟩,⟨Z1163,Z4152,Z1163,Z1163⟩,Z1746,Z2421⟩,⟨⟨(R u6 Z647 6),Z3559,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u123 Z1358 123),(R u6 Z1920 6),(R Z2694 u115 115)⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),(R u57 Z2076 57),Z2801⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3097,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,Z4103,Z1041,Z1041⟩,(R Z1635 u94 94),Z2331⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3351,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1196,Z1800,Z2466⟩,⟨⟨(R u7 Z701 7),Z3633,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1387,(R u7 Z1967 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z875,Z4039,Z875,Z875⟩,Z1496,Z2158,Z2835⟩⟩,⟨⟨⟨Z440,Z3231,Z440,Z440⟩,⟨(R u6 Z1073 6),Z4120,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2353⟩,⟨⟨Z572,Z3413,Z572,Z572⟩,(R u57 Z1231 57),Z1842,(R u57 Z2497 57)⟩,⟨⟨Z745,Z3696,Z745,Z745⟩,Z1408,(R u71 Z2002 71),Z2756⟩,⟨⟨Z909,Z4055,Z909,Z909⟩,Z1544,(R u123 Z2204 123),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2904,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z982,Z4075,Z982,Z982⟩,Z1571,Z2265⟩,⟨⟨Z478,Z3294,Z478,Z478⟩,⟨(R u7 Z1130 7),Z4140,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1724,Z2404⟩,⟨⟨Z619,Z3495,Z619,Z619⟩,(R (R Z1319 u89 89) u122 122),Z1889,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z789 u72 72),Z3825,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1431,Z2048,Z2785⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u123 (R u121 Z3038 121) 123),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1003,Z4091,Z1003,Z1003⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z512,Z3313,Z512,Z512⟩,⟨Z1174,(R (R Z4156 u51 51) u115 115),Z1174,Z1174⟩,(R (R Z1769 u3 3) u51 51),Z2432⟩,⟨⟨(R u6 Z653 6),Z3585,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1375,(R u6 Z1925 6),(R Z2698 u115 115)⟩,⟨⟨Z847,Z4027,Z847,Z847⟩,Z1482,(R u57 Z2083 57),Z2805⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3178,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4108,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1639 u94 94),Z2335⟩,⟨⟨Z555,Z3373,Z555,Z555⟩,Z1204,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2471⟩,⟨⟨(R u71 Z714 71),Z3642,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R u7 Z1974 7),Z2729⟩,⟨⟨Z882,Z4043,Z882,Z882⟩,Z1502,(R (R Z2167 u105 105) u122 122),Z2846⟩⟩,⟨⟨⟨Z448,(R (R (R Z3236 u59 59) u64 64) u191 191),Z448,Z448⟩,⟨(R u70 Z1086 70),Z4124,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1694,Z2383⟩,⟨⟨Z577,Z3424,Z577,Z577⟩,Z1237,Z1849,Z2541⟩,⟨⟨Z752,Z3743,Z752,Z752⟩,Z1413,Z2011,Z2760⟩,⟨⟨Z926,Z4059,Z926,Z926⟩,Z1549,(R u123 Z2215 123),Z2886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2891,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z949 u67 67) u115 115),Z4064,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1558,Z2252⟩,⟨⟨Z457,Z3245,Z457,Z457⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1701,Z2388⟩,⟨⟨Z593,Z3443,Z593,Z593⟩,Z1277,Z1863,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z763 u8 8),Z3756,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1418,Z2025,Z2766⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2909,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z990,Z4080,Z990,Z990⟩,Z1581,Z2270⟩,⟨⟨Z490,Z3302,Z490,Z490⟩,⟨(R u71 Z1148 71),Z4145,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1733,Z2413⟩,⟨⟨(R Z632 u69 69),Z3519,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1339,(R Z1901 u69 69),Z2687⟩,⟨⟨(R u1 Z800 1),Z4016,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1450 u61 61) u157 157),(R Z2060 u72 72),Z2791⟩⟩,⟨⟨⟨Z368,(R u123 Z3084 123),Z368,Z368⟩,⟨(R Z1027 u5 5),(R (R Z4096 u51 51) u115 115),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1621,Z2317⟩,⟨⟨(R Z526 u67 67),Z3319,(R Z526 u67 67),(R Z526 u67 67)⟩,⟨(R Z1186 u8 8),Z4161,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1777,Z2439⟩,⟨⟨Z686,Z3602,Z686,Z686⟩,Z1380,(R u70 Z1944 70),Z2704⟩,⟨⟨Z860,Z4032,Z860,Z860⟩,Z1487,Z2126,Z2814⟩⟩,⟨⟨⟨Z425,(R (R (R Z3184 u58 58) u64 64) u190 190),Z425,Z425⟩,⟨Z1057,Z4113,Z1057,Z1057⟩,(R u1 Z1650 1),Z2341⟩,⟨⟨Z563,Z3382,Z563,Z563⟩,(R Z1214 u72 72),Z1833,(R Z2483 u110 110)⟩,⟨⟨(R u71 Z726 71),Z3663,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1396,(R u71 Z1988 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z894 u66 66),Z4048,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1536,Z2185,(R Z2857 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2897,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z972 u148 148),Z4068,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1563,Z2256⟩,⟨⟨Z466,(R u123 Z3255 123),Z466,Z466⟩,⟨(R u7 Z1116 7),Z4133,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,Z2393⟩,⟨⟨(R Z602 u5 5),Z3470,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R Z1876 u5 5),Z2579⟩,⟨⟨Z775,Z3774,Z775,Z775⟩,Z1422,(R Z2035 u8 8),Z2771⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u57 Z2927 57),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z996,(R (R Z4084 u51 51) u115 115),Z996,Z996⟩,Z1587,Z2275⟩,⟨⟨(R Z500 u3 3),Z3306,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u71 Z1155 71),Z4149,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1743 u66 66),Z2418⟩,⟨⟨(R u6 Z641 6),Z3545,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1914 6),Z2691⟩,⟨⟨(R u1 Z808 1),Z4020,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1454 u61 61) u157 157),(R u57 Z2070 57),Z2796⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u123 Z3088 123),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1035,Z4100,Z1035,Z1035⟩,Z1632,(R (R (R Z2327 u105 105) u110 110) u125 125)⟩,⟨⟨Z532,Z3325,Z532,Z532⟩,⟨Z1191,Z4165,Z1191,Z1191⟩,(R (R Z1797 u67 67) u115 115),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z695 7),Z3610,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1384,Z1958,Z2713⟩,⟨⟨(R Z870 u2 2),Z4036,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1492,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2829 u51 51)⟩⟩,⟨⟨⟨Z433,(R (R (R (R Z3209 u94 94) u110 110) u122 122) u125 125),Z433,Z433⟩,⟨(R u6 Z1067 6),(R (R Z4117 u51 51) u115 115),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1659 1),Z2346⟩,⟨⟨Z567,Z3388,Z567,Z567⟩,(R u57 Z1225 57),Z1839,(R Z2487 u110 110)⟩,⟨⟨(R u71 Z732 71),Z3690,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1404,(R u71 Z1997 71),Z2753⟩,⟨⟨Z899,Z4052,Z899,Z899⟩,Z1540,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2863⟩⟩⟩,⟨⟨⟨⟨Z161,Z2901,Z161,Z161⟩,⟨(R (R Z977 u52 52) u148 148),Z4072,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1567,Z2262⟩,⟨⟨(R Z472 u66 66),Z3291,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u7 Z1126 7),Z4137,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1720,Z2398⟩,⟨⟨Z613,Z3488,Z613,Z613⟩,Z1309,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z784,Z3820,Z784,Z784⟩,Z1426,Z2042,Z2782⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u123 (R u121 Z3028 121) 123),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1000,Z4088,Z1000,Z1000⟩,Z1601,Z2281⟩,⟨⟨Z506,Z3310,Z506,Z506⟩,⟨Z1168,(R (R Z4153 u51 51) u115 115),Z1168,Z1168⟩,Z1748,Z2422⟩,⟨⟨(R u6 Z648 6),Z3560,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1365,(R u6 Z1921 6),(R Z2695 u115 115)⟩,⟨⟨(R u65 Z830 65),Z4024,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R Z1478 u94 94) u125 125),(R u57 Z2078 57),Z2802⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3098,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4105,Z1043,Z1043⟩,(R Z1636 u94 94),Z2332⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3352,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1198,Z1806,Z2467⟩,⟨⟨(R u7 Z703 7),Z3635,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,(R u7 Z1968 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z876,Z4040,Z876,Z876⟩,Z1497,(R (R (R Z2164 u105 105) u110 110) u122 122),Z2836⟩⟩,⟨⟨⟨(R Z442 u2 2),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1074 6),Z4121,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1679 65),Z2354⟩,⟨⟨Z574,Z3415,Z574,Z574⟩,(R u57 Z1232 57),Z1846,(R u57 Z2505 57)⟩,⟨⟨Z746,Z3699,Z746,Z746⟩,Z1409,(R u71 Z2003 71),Z2757⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4056,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1545,(R u123 Z2206 123),(R (R Z2883 u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2905,Z187,Z187⟩,⟨Z984,Z4076,Z984,Z984⟩,Z1572,Z2266⟩,⟨⟨Z480,Z3298,Z480,Z480⟩,⟨(R u71 Z1139 71),(R (R Z4141 u51 51) u115 115),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1725,Z2409⟩,⟨⟨Z622,Z3500,Z622,Z622⟩,(R (R (R Z1320 u89 89) u94 94) u122 122),Z1890,(R Z2593 u122 122)⟩,⟨⟨(R Z790 u72 72),Z3854,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1433,Z2049,Z2786⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u123 (R u121 Z3041 121) 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z4092,Z1004,Z1004⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z516,Z3315,Z516,Z516⟩,⟨Z1176,(R (R Z4157 u51 51) u115 115),Z1176,Z1176⟩,(R (R Z1771 u3 3) u51 51),Z2433⟩,⟨⟨(R u70 Z661 70),Z3586,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1376,(R Z1926 u166 166),Z2699⟩,⟨⟨Z849,Z4028,Z849,Z849⟩,Z1483,Z2086,Z2806⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z4109,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1640,Z2336⟩,⟨⟨Z557,Z3375,Z557,Z557⟩,Z1207,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2478⟩,⟨⟨(R u71 Z717 71),Z3644,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R u7 Z1976 7),Z2730⟩,⟨⟨Z884,Z4044,Z884,Z884⟩,Z1505,(R (R (R Z2168 u105 105) u110 110) u122 122),Z2847⟩⟩,⟨⟨⟨Z450,(R (R (R Z3237 u59 59) u61 61) u191 191),Z450,Z450⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1695,Z2384⟩,⟨⟨Z578,Z3425,Z578,Z578⟩,Z1269,Z1850,Z2547⟩,⟨⟨Z755,Z3746,Z755,Z755⟩,Z1414,Z2016,Z2761⟩,⟨⟨Z929,Z4060,Z929,Z929⟩,Z1550,(R u123 Z2216 123),Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2892,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z950 u67 67) u115 115),Z4065,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1560,Z2253⟩,⟨⟨Z459,Z3246,Z459,Z459⟩,⟨(R Z1105 u94 94),Z4130,(R Z1105 u94 94),(R Z1105 u94 94)⟩,Z1704,Z2389⟩,⟨⟨Z596,Z3445,Z596,Z596⟩,Z1280,Z1869,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z768,Z3757,Z768,Z768⟩,Z1419,Z2028,Z2767⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2910,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z992,Z4081,Z992,Z992⟩,Z1584,Z2272⟩,⟨⟨Z493,Z3303,Z493,Z493⟩,⟨(R u71 Z1150 71),Z4146,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1736,Z2414⟩,⟨⟨Z633,Z3521,Z633,Z633⟩,(R (R Z1344 u59 59) u155 155),(R Z1902 u69 69),Z2688⟩,⟨⟨(R u1 Z802 1),Z4017,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1451 u61 61) u157 157),(R Z2061 u72 72),Z2792⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u123 Z3085 123),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1031,Z4097,Z1031,Z1031⟩,Z1622,(R (R (R Z2323 u105 105) u110 110) u125 125)⟩,⟨⟨Z527,Z3320,Z527,Z527⟩,⟨(R Z1187 u8 8),Z4162,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1783,Z2444⟩,⟨⟨(R u7 Z688 7),Z3603,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1381,(R u70 Z1947 70),Z2706⟩,⟨⟨Z863,Z4033,Z863,Z863⟩,Z1488,Z2135,Z2815⟩⟩,⟨⟨⟨Z427,(R (R (R Z3205 u110 110) u122 122) u125 125),Z427,Z427⟩,⟨(R u6 Z1060 6),Z4114,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1653 1),Z2342⟩,⟨⟨Z564,Z3384,Z564,Z564⟩,(R Z1215 u72 72),Z1835,(R Z2484 u110 110)⟩,⟨⟨(R u71 Z727 71),Z3665,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1400,(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R Z895 u66 66),Z4049,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1537,Z2188,(R Z2858 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2898,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z973 u52 52) u148 148),Z4069,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1564,Z2258⟩,⟨⟨(R Z468 u66 66),(R u123 Z3256 123),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1118 7),(R (R Z4134 u51 51) u115 115),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1715 u2 2),Z2394⟩,⟨⟨Z609,Z3471,Z609,Z609⟩,(R (R Z1293 u58 58) u154 154),Z1879,Z2580⟩,⟨⟨Z777,Z3816,Z777,Z777⟩,Z1423,Z2038,Z2776⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u57 Z2928 57),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z997,Z4085,Z997,Z997⟩,Z1589,Z2276⟩,⟨⟨Z501,Z3307,Z501,Z501⟩,⟨(R u71 Z1156 71),Z4150,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1744 u66 66),Z2419⟩,⟨⟨(R u6 Z642 6),Z3546,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u123 Z1355 123),(R u6 Z1915 6),Z2692⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1468,(R u57 Z2072 57),Z2797⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3095,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1037,Z4101,Z1037,Z1037⟩,Z1633,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z538,Z3327,Z538,Z538⟩,⟨Z1193,Z4166,Z1193,Z1193⟩,(R (R Z1798 u67 67) u115 115),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3613,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1385,(R u7 Z1962 7),Z2719⟩,⟨⟨Z872,Z4037,Z872,Z872⟩,Z1493,(R (R Z2142 u58 58) u170 170),(R Z2832 u51 51)⟩⟩,⟨⟨⟨Z434,(R (R (R Z3210 u94 94) u110 110) u122 122),Z434,Z434⟩,⟨(R u6 Z1069 6),Z4118,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1661 u161 161),Z2348⟩,⟨⟨Z569,Z3390,Z569,Z569⟩,(R u57 Z1226 57),Z1840,(R u57 Z2493 57)⟩,⟨⟨Z735,Z3691,Z735,Z735⟩,Z1406,(R u71 Z1999 71),Z2754⟩,⟨⟨Z900,Z4053,Z900,Z900⟩,Z1541,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2869⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2902,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z978,Z4073,Z978,Z978⟩,Z1569,Z2263⟩,⟨⟨Z474,Z3292,Z474,Z474⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1721,Z2399⟩,⟨⟨Z616,Z3489,Z616,Z616⟩,(R (R (R Z1317 u89 89) u94 94) u122 122),Z1884,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z786 u72 72),Z3823,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1428,Z2043,Z2783⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u123 (R u121 Z3029 121) 123),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1001,Z4089,Z1001,Z1001⟩,(R (R Z1609 u64 64) u160 160),Z2283⟩,⟨⟨Z507,Z3311,Z507,Z507⟩,⟨Z1170,(R (R Z4154 u51 51) u115 115),Z1170,Z1170⟩,Z1751,Z2424⟩,⟨⟨(R u6 Z650 6),Z3582,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u123 Z1366 123),(R u6 Z1923 6),(R Z2696 u115 115)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4025,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),(R u57 Z2080 57),Z2803⟩⟩,⟨⟨⟨(R Z391 u137 137),(R Z3104 u122 122),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1045,Z4106,Z1045,Z1045⟩,(R Z1637 u94 94),Z2333⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3353,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1200,Z1812,Z2468⟩,⟨⟨(R u7 Z704 7),Z3639,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,(R u7 Z1971 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z878,Z4041,Z878,Z878⟩,Z1499,(R (R Z2165 u105 105) u110 110),Z2840⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1076 6),Z4122,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1687 u105 105) u113 113),Z2355⟩,⟨⟨Z575,Z3417,Z575,Z575⟩,(R u57 Z1234 57),Z1847,(R u57 Z2506 57)⟩,⟨⟨Z749,Z3703,Z749,Z749⟩,Z1410,(R u71 Z2004 71),Z2758⟩,⟨⟨(R (R Z924 u3 3) u51 51),(R (R Z4057 u51 51) u115 115),(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1546,(R u123 Z2213 123),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2906,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z985,Z4077,Z985,Z985⟩,Z1573,Z2267⟩,⟨⟨Z481,Z3299,Z481,Z481⟩,⟨(R u71 Z1142 71),Z4142,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1727,Z2410⟩,⟨⟨Z625,Z3501,Z625,Z625⟩,(R (R Z1321 u94 94) u122 122),Z1892,Z2684⟩,⟨⟨Z792,Z3866,Z792,Z792⟩,Z1434,Z2051,Z2787⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u123 (R Z3050 u115 115) 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1019,Z4093,Z1019,Z1019⟩,Z1618,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R Z521 u67 67),Z3316,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨Z1178,Z4158,Z1178,Z1178⟩,(R (R Z1772 u3 3) u51 51),Z2434⟩,⟨⟨(R u70 Z664 70),Z3598,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1377,(R u70 Z1935 70),Z2700⟩,⟨⟨Z854,Z4029,Z854,Z854⟩,Z1484,Z2117,Z2808⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4110,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1644 1),Z2337⟩,⟨⟨Z558,Z3376,Z558,Z558⟩,(R Z1210 u72 72),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2479⟩,⟨⟨(R u71 Z720 71),Z3645,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1393,(R u7 Z1977 7),Z2736⟩,⟨⟨Z886,Z4045,Z886,Z886⟩,Z1506,(R (R Z2169 u110 110) u122 122),(R Z2853 u115 115)⟩⟩,⟨⟨⟨Z451,(R u123 Z3242 123),Z451,Z451⟩,⟨(R u70 Z1093 70),(R (R Z4126 u51 51) u115 115),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1696,Z2385⟩,⟨⟨Z579,Z3427,Z579,Z579⟩,Z1272,Z1851,Z2548⟩,⟨⟨Z758,Z3749,Z758,Z758⟩,Z1415,Z2019,Z2762⟩,⟨⟨Z935,Z4061,Z935,Z935⟩,Z1552,(R Z2218 u105 105),Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2895,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z951,Z4066,Z951,Z951⟩,Z1561,Z2254⟩,⟨⟨Z460,Z3247,Z460,Z460⟩,⟨Z1110,Z4131,Z1110,Z1110⟩,Z1705,Z2390⟩,⟨⟨Z599,Z3446,Z599,Z599⟩,Z1286,(R Z1874 u5 5),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z771,Z3767,Z771,Z771⟩,Z1420,(R Z2033 u8 8),Z2768⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2911,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z994,Z4082,Z994,Z994⟩,Z1585,Z2273⟩,⟨⟨(R Z495 u3 3),Z3304,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u71 Z1152 71),(R (R Z4147 u51 51) u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1741 u66 66),Z2415⟩,⟨⟨(R u6 Z635 6),Z3522,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1345 u59 59) u155 155),Z1905,Z2689⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1452 u61 61) u157 157),(R Z2063 u72 72),Z2793⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u123 Z3086 123),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1032,Z4098,Z1032,Z1032⟩,Z1623,(R (R (R Z2325 u105 105) u110 110) u125 125)⟩,⟨⟨Z528,Z3321,Z528,Z528⟩,⟨(R Z1189 u8 8),Z4163,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1795 u67 67) u115 115),Z2450⟩,⟨⟨(R u7 Z691 7),Z3606,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1382,(R u70 Z1950 70),Z2707⟩,⟨⟨(R Z866 u2 2),Z4034,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1490,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2820⟩⟩,⟨⟨⟨Z428,(R (R (R Z3206 u94 94) u122 122) u125 125),Z428,Z428⟩,⟨(R u6 Z1063 6),Z4115,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1655 1),Z2343⟩,⟨⟨Z565,Z3385,Z565,Z565⟩,(R u57 Z1220 57),Z1836,(R Z2485 u110 110)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1402,(R u71 Z1993 71),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z896 u66 66),Z4050,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1538,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2859⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2899,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z975 u52 52) u148 148),Z4070,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1565,Z2260⟩,⟨⟨(R Z469 u66 66),Z3257,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1120 7),Z4135,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1716 u2 2),Z2395⟩,⟨⟨Z610,Z3472,Z610,Z610⟩,(R (R Z1294 u58 58) u154 154),Z1880,Z2583⟩,⟨⟨Z778,Z3817,Z778,Z778⟩,Z1424,Z2039,Z2780⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4086,Z998,Z998⟩,Z1590,Z2278⟩,⟨⟨Z503,Z3308,Z503,Z503⟩,⟨Z1158,Z4151,Z1158,Z1158⟩,(R Z1745 u66 66),Z2420⟩,⟨⟨(R u6 Z644 6),Z3550,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u123 Z1357 123),(R u6 Z1918 6),Z2693⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),(R u57 Z2074 57),Z2800⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3096,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1039,Z4102,Z1039,Z1039⟩,(R Z1634 u94 94),Z2330⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3328,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1194,Z4167,Z1194,Z1194⟩,Z1799,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1386,(R u7 Z1965 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z873,Z4038,Z873,Z873⟩,Z1494,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2834⟩⟩,⟨⟨⟨Z437,Z3211,Z437,Z437⟩,⟨(R u6 Z1071 6),Z4119,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2351⟩,⟨⟨Z570,Z3412,Z570,Z570⟩,(R u57 Z1229 57),Z1841,(R u57 Z2496 57)⟩,⟨⟨Z739,Z3694,Z739,Z739⟩,Z1407,(R u71 Z2000 71),Z2755⟩,⟨⟨Z903,Z4054,Z903,Z903⟩,Z1543,(R u123 Z2202 123),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2903,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z981,Z4074,Z981,Z981⟩,Z1570,Z2264⟩,⟨⟨Z477,Z3293,Z477,Z477⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1722,Z2401⟩,⟨⟨Z618,Z3491,Z618,Z618⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),Z1886,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z787 u72 72),Z3824,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1430,Z2045,Z2784⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u123 (R u121 Z3037 121) 123),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1002,Z4090,Z1002,Z1002⟩,(R (R Z1610 u64 64) u160 160),Z2289⟩,⟨⟨Z510,Z3312,Z510,Z510⟩,⟨Z1172,(R (R Z4155 u51 51) u115 115),Z1172,Z1172⟩,Z1757,Z2430⟩,⟨⟨(R u6 Z651 6),Z3583,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1369 u89 89),(R u6 Z1924 6),(R Z2697 u115 115)⟩,⟨⟨Z845,(R (R Z4026 u51 51) u115 115),Z845,Z845⟩,(R (R Z1480 u89 89) u125 125),(R u57 Z2081 57),Z2804⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3158,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,(R (R Z4107 u51 51) u115 115),Z1048,Z1048⟩,Z1638,Z2334⟩,⟨⟨Z554,Z3372,Z554,Z554⟩,Z1202,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2470⟩,⟨⟨(R u7 Z706 7),Z3641,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,(R u7 Z1973 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z880,(R (R Z4042 u51 51) u115 115),Z880,Z880⟩,Z1500,(R (R (R Z2166 u105 105) u110 110) u122 122),Z2841⟩⟩,⟨⟨⟨(R Z446 u2 2),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u6 Z1077 6),Z4123,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1693,Z2382⟩,⟨⟨Z576,Z3422,Z576,Z576⟩,(R u57 Z1235 57),Z1848,(R Z2511 u51 51)⟩,⟨⟨Z751,Z3742,Z751,Z751⟩,Z1412,Z2005,Z2759⟩,⟨⟨Z925,Z4058,Z925,Z925⟩,Z1547,Z2214,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2907,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z986,Z4078,Z986,Z986⟩,Z1575,Z2268⟩,⟨⟨Z484,Z3300,Z484,Z484⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1730,Z2411⟩,⟨⟨(R Z627 u69 69),Z3505,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,Z1895,Z2685⟩,⟨⟨(R u1 Z795 1),Z3868,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1436,Z2054,Z2788⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3052,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1022,Z4094,Z1022,Z1022⟩,Z1619,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R Z522 u67 67),Z3317,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨Z1181,Z4159,Z1181,Z1181⟩,Z1773,Z2435⟩,⟨⟨(R u70 Z670 70),Z3599,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1378,(R u70 Z1938 70),Z2701⟩,⟨⟨Z856,Z4030,Z856,Z856⟩,Z1485,Z2122,Z2809⟩⟩,⟨⟨⟨Z421,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z421,Z421⟩,⟨(R Z1055 u69 69),Z4111,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1647 1),Z2339⟩,⟨⟨Z560,Z3378,Z560,Z560⟩,(R Z1212 u72 72),Z1828,Z2480⟩,⟨⟨(R u71 Z721 71),Z3651,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1394,(R u7 Z1978 7),Z2742⟩,⟨⟨Z889,Z4046,Z889,Z889⟩,Z1534,Z2170,(R Z2854 u115 115)⟩⟩,⟨⟨⟨Z453,(R u123 Z3243 123),Z453,Z453⟩,⟨(R u70 Z1095 70),Z4127,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1698,Z2386⟩,⟨⟨Z580,Z3430,Z580,Z580⟩,Z1274,Z1852,Z2551⟩,⟨⟨(R Z760 u8 8),Z3752,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1416,Z2022,Z2764⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4062,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1553,Z2250,Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
