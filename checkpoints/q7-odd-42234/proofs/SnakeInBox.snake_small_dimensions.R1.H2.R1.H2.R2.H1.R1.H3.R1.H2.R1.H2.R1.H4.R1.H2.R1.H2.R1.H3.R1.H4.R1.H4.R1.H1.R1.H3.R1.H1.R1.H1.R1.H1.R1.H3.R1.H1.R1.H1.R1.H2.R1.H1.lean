import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375385) (lf 155653) (lf 155653)) (node (lf 56627600613411) (lf 15435874311) (lf 56627600613411) (lf 56627600613411)) (lf 5570601027) (lf 105784551419033653416149022)) (node (node (lf 647199) (lf 3309885) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 589864) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 128108474179749)) (node (node (lf 100615985488019) (lf 3490145) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 15033172040) (lf 34638307581975) (lf 34638307581975)) (lf 12396644407632502259728) (lf 132507192090831)) (node (node (lf 6375612447) (lf 1089553) (lf 6375612447) (lf 6375612447)) (lf 139101174472891) (lf 12765570287955625001034) (lf 16980484317))) (node (node (node (lf 1597587) (lf 3178789) (lf 1597587) (lf 1597587)) (node (lf 31338833158153) (lf 12214255633) (lf 31338833158153) (lf 31338833158153)) (lf 55531042021443) (lf 53332689952801)) (node (node (lf 401425) (lf 3342663) (lf 401425) (lf 401425)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 131407277777095)) (node (node (lf 10330320810210796666888) (lf 3539303) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 31339772813353) (lf 119861129461846) (lf 31339772813353) (lf 31339772813353)) (lf 102157552558725185994768402) (lf 132507057856721)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 68725718605909) (lf 141304224555201))) (node (node (node (lf 1237127) (lf 3195179) (lf 1237127) (lf 1237127)) (node (lf 129204361715875) (lf 15301640209) (lf 129204361715875) (lf 129204361715875)) (lf 8412670172895966150788) (lf 123710025113761)) (node (node (lf 10403111059) (lf 3244369) (lf 10403111059) (lf 10403111059)) (node (lf 3691405347) (lf 125356540198966) (lf 3691405347) (lf 3691405347)) (lf 15906513101) (lf 136355549880550)) (node (node (lf 120407060603027) (lf 3506547) (lf 120407060603027) (lf 120407060603027)) (node (lf 136351858475188) (lf 126458870415456) (lf 136351858475188) (lf 136351858475188)) (lf 120960776315028) (lf 679987)) (node (node (lf 2617548835) (lf 16643981317) (lf 2617548835) (lf 2617548835)) (lf 105015911309487) (lf 139103322218715) (lf 3285391))) (node (node (node (lf 1286289) (lf 3408183) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 1572888) (lf 7315365933) (lf 7315365933)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 117110136283283) (lf 3359067) (lf 117110136283283) (lf 117110136283283)) (node (lf 11363464594523139899412) (lf 136351925076026) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027448523) (lf 130307900350669)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (node (lf 12819325099) (lf 16913350780) (lf 12819325099) (lf 12819325099)) (lf 122060287959190) (lf 1153058409375531192)) (node (node (lf 29140078370853) (lf 12482723847) (lf 29140078370853) (lf 29140078370853)) (lf 106115557171361) (lf 9298154428528259072156) (lf 3162383)))) (node (node (node (node (lf 286727) (lf 3490073) (lf 286727) (lf 286727)) (node (lf 56628540137507) (lf 1966087) (lf 56628540137507) (lf 56628540137507)) (lf 6644359235) (lf 123710025162959)) (node (node (lf 1433745) (lf 3277119) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 15033172008) (lf 7449468971) (lf 7449468971)) (lf 120410282221763) (lf 127558718357668)) (node (node (lf 819742003734659206) (lf 3309923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437260579666835849238) (lf 1966152) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1008921229322190992) (lf 131407411994831)) (node (node (lf 4228112407) (lf 327685) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 12765570287405265141786) (lf 1153060608667254972))) (node (node (node (lf 73733) (lf 3162407) (lf 73733) (lf 73733)) (node (lf 10920724715757726105608) (lf 1572881) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 55531042086981) (lf 1585320401457348640)) (node (node (lf 1712273) (lf 3457353) (lf 1712273) (lf 1712273)) (node (lf 1369121227842879504) (lf 126455917625396) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 6241787981) (lf 130857454854342)) (node (node (lf 10330428900450345582600) (lf 3309933) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524279136297) (lf 15705227350) (lf 66524279136297) (lf 66524279136297)) (lf 46734814781461) (lf 132507057660081)) (node (node (lf 53328528777241) (lf 14630469637) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 53332555767885) (lf 141303419248833))) (node (node (node (lf 79790579942186610048679940) (lf 3178801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944579064430763) (lf 1916945) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 47833655337027) (lf 123709890961569)) (node (node (lf 46730922074131) (lf 3375445) (lf 46730922074131) (lf 46730922074131)) (node (lf 1482805) (lf 136351656640566) (lf 1482805) (lf 1482805)) (lf 8707854109071898132676) (lf 1071986469458493610)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638710399019) (lf 138553498501216) (lf 34638710399019) (lf 34638710399019)) (lf 1761367) (lf 25233924152)) (node (node (lf 3422871587) (lf 139271) (lf 3422871587) (lf 3422871587)) (lf 864796144299262110) (lf 121510733455517) (lf 3449251))) (node (node (node (lf 1417349) (lf 3522871) (lf 1417349) (lf 1417349)) (node (lf 12684992683) (lf 14630469656) (lf 12684992683) (lf 12684992683)) (lf 1035945575395639430) (lf 13060754226330580041762)) (node (node (lf 954862087519248516) (lf 3178845) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 101716973625493) (lf 14362869846) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 132507057823917)) (node (node (lf 14832345243) (lf 3383707) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 123709622509781) (lf 1925339)) (node (node (lf 88255274378863047984037892) (lf 589831) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115288670369) (lf 53332690034767) (lf 3293455)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 100617059360931) (lf 16912449543) (lf 100617059360931) (lf 100617059360931)) (lf 13624713411) (lf 1008928926708973774)) (node (node (lf 1695879) (lf 3195205) (lf 1695879) (lf 1695879)) (node (lf 11879702699) (lf 1966120) (lf 11879702699) (lf 11879702699)) (lf 129206509461699) (lf 61029808365639)) (node (node (lf 18143619768341) (lf 3457381) (lf 18143619768341) (lf 18143619768341)) (node (lf 101717107859607) (lf 119860995244116) (lf 101717107859607) (lf 101717107859607)) (lf 6107603027) (lf 1080995317913600174)) (node (node (lf 10805829783) (lf 12214255621) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 14698504347) (lf 25636356158))) (node (node (node (lf 1220741) (lf 3309863) (lf 1220741) (lf 1220741)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 97926681115943859833552900) (lf 123710025212121)) (node (node (lf 3422724115) (lf 3195211) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912544912) (lf 138550545711156) (lf 864788446912544912) (lf 864788446912544912)) (lf 7315628109) (lf 130857387475110)) (node (node (lf 50031738707987) (lf 3285391) (lf 50031738707987) (lf 50031738707987)) (node (lf 66524279119897) (lf 123159932829786) (lf 66524279119897) (lf 66524279119897)) (lf 1531270608053633044) (lf 9445818464107210014928)) (node (node (lf 123705863954589) (lf 15301640197) (lf 123705863954589) (lf 123705863954589)) (lf 4228309039) (lf 68725987057693) (lf 1157563658807279808))) (node (node (node (lf 630801) (lf 3309873) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 56630687899719) (lf 123709622460577)) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834773) (lf 116560715481146) (lf 33538661834773) (lf 33538661834773)) (lf 6376005711) (lf 1639378441399468076)) (node (node (lf 1946378261) (lf 3506553) (lf 1946378261) (lf 1946378261)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (lf 1540278906820018198) (lf 141303956185305)) (node (node (lf 11208532131) (lf 196615) (lf 11208532131) (lf 11208532131)) (lf 106115691421873) (lf 139103322218701) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 3359035) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906250925) (lf 1916952) (lf 15906250925) (lf 15906250925)) (lf 44535120437257) (lf 55531981545509)) (node (node (lf 30238650343447) (lf 3342685) (lf 30238650343447) (lf 30238650343447)) (node (lf 101167217803412) (lf 15436611686) (lf 101167217803412) (lf 101167217803412)) (lf 16040714439) (lf 139104127590573)) (node (node (lf 12684861589) (lf 3506559) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 123159866687700) (lf 2072701)) (node (node (lf 125906229436579) (lf 14362001415) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545776) (lf 6510338079) (lf 3178773)))) (node (node (node (node (lf 1204359) (lf 3244321) (lf 1204359) (lf 1204359)) (node (lf 819750800901554310) (lf 327697) (lf 819750800901554310) (lf 819750800901554310)) (lf 42336097181763) (lf 1004422578034032798)) (node (node (lf 927837191354318982) (lf 3162439) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11745452199) (lf 102266661453876) (lf 11745452199) (lf 11745452199)) (lf 1053962173263995074) (lf 1612349146651181126)) (node (node (lf 31338296188951) (lf 3408231) (lf 31338296188951) (lf 31338296188951)) (node (lf 101167352037526) (lf 15705210964) (lf 101167352037526) (lf 101167352037526)) (lf 5839151171) (lf 132507192107185)) (node (node (lf 12819095707) (lf 1572869) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 53332555817037) (lf 141304224751841))) (node (node (node (lf 73735) (lf 3457321) (lf 73735) (lf 73735)) (node (lf 129204361732267) (lf 14630469649) (lf 129204361732267) (lf 129204361732267)) (lf 125908377247941) (lf 123710025179345)) (node (node (lf 5570256915) (lf 3457357) (lf 5570256915) (lf 5570256915)) (node (lf 3959857203) (lf 116560447045686) (lf 3959857203) (lf 3959857203)) (lf 14832738507) (lf 136905372803301)) (node (node (lf 87421711769747) (lf 3359091) (lf 87421711769747) (lf 87421711769747)) (node (lf 136901614297269) (lf 16107913306) (lf 136901614297269) (lf 136901614297269)) (lf 121510599237781) (lf 9445818464106941382832)) (node (node (lf 1008894837821505680) (lf 1916933) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 106115691405487) (lf 105181121531399715726983196) (lf 3219847))) (node (node (node (lf 368669) (lf 3473717) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 327704) (lf 4094042157) (lf 4094042157)) (lf 98531217785703672605851654) (lf 9445746397716005126304)) (node (node (lf 83418980840616371454885892) (lf 3424599) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93089501971846011145191444) (lf 125356808634426) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6375989319) (lf 139104396091627)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (node (lf 11584834534455804051482) (lf 136354877866086) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 122610110881943) (lf 140754200363224)) (node (node (lf 1351717) (lf 12080021511) (lf 1351717) (lf 1351717)) (lf 106115691389089) (lf 9298167940976811344076) (lf 3244301))) (node (node (node (lf 253959) (lf 3522875) (lf 253959) (lf 253959)) (node (lf 8707709976289488486564) (lf 12080021544) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1477220814650114056) (lf 1603336999258325028)) (node (node (lf 47832447049751) (lf 3342687) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638441930775) (lf 16913006716) (lf 34638441930775) (lf 34638441930775)) (lf 53331750412361) (lf 7449927759)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 11658900734477227884572) (lf 1794139) (lf 208915598639164)) (node (node (lf 1026919682161262724) (lf 15033171975) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 9445602263833815416992) (lf 6376087631) (lf 3162391))))) (node (node (node (node (node (lf 286725) (lf 3408153) (lf 286725) (lf 286725)) (node (lf 30239724216359) (lf 15436144742) (lf 30239724216359) (lf 30239724216359)) (lf 6644342851) (lf 123710025195735)) (node (node (lf 647215) (lf 3162431) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 14227767336) (lf 7449485359) (lf 7449485359)) (lf 1486237360290619458) (lf 130307497435301)) (node (node (lf 118208171532435) (lf 3514795) (lf 118208171532435) (lf 118208171532435)) (node (lf 11437260579666835947558) (lf 15301640264) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 132505178595533) (lf 132507192090799)) (node (node (lf 2080595991) (lf 1187973) (lf 2080595991) (lf 2080595991)) (lf 103916399665325) (lf 12765570287955625000986) (lf 16980484285))) (node (node (node (lf 1597603) (lf 3195173) (lf 1597603) (lf 1597603)) (node (lf 89462576903014139050622984) (lf 12215001142) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412161093) (lf 53332555735073)) (node (node (lf 663569) (lf 3375433) (lf 663569) (lf 663569)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 131407277777063)) (node (node (lf 10330428900450345598996) (lf 3178861) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 123159664394326) (lf 31339772813337) (lf 31339772813337)) (lf 1744981) (lf 132507057856689)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 51133398294557) (lf 141303956250849))) (node (node (node (lf 1368199) (lf 3244331) (lf 1368199) (lf 1368199)) (node (lf 129205167055019) (lf 15302008932) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839556) (lf 141302345490593)) (node (node (lf 84672462880915) (lf 3293521) (lf 84672462880915) (lf 84672462880915)) (node (lf 3691405331) (lf 126456051843126) (lf 3691405331) (lf 3691405331)) (lf 14832738501) (lf 136355549880548)) (node (node (lf 102815008776339) (lf 3539315) (lf 102815008776339) (lf 102815008776339)) (node (lf 136352328261814) (lf 15705309280) (lf 136352328261814) (lf 136352328261814)) (lf 118761551593620) (lf 203416228479026)) (node (node (lf 2885984291) (lf 16644087928) (lf 2885984291) (lf 2885984291)) (lf 105015911309471) (lf 123709890977949) (lf 3326211))) (node (node (node (lf 1417361) (lf 3424567) (lf 1417361) (lf 1417361)) (node (lf 97318390292645) (lf 589848) (lf 97318390292645) (lf 97318390292645)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 117110136348821) (lf 3391835) (lf 117110136348821) (lf 117110136348821)) (node (lf 11363464596172608667668) (lf 138550948364346) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448519) (lf 130307900350637)) (node (node (lf 10805813403) (lf 3506557) (lf 10805813403) (lf 10805813403)) (node (lf 12819325083) (lf 16644964472) (lf 12819325083) (lf 12819325083)) (lf 118761685827734) (lf 2072811)) (node (node (lf 55528357437477) (lf 12483354682) (lf 55528357437477) (lf 55528357437477)) (lf 141300197728441) (lf 9298167940976408625308) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3522841) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1966215) (lf 56628540203047) (lf 56628540203047)) (lf 5570650179) (lf 123710025162911)) (node (node (lf 1695889) (lf 3350935) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 15301640232) (lf 4228243495) (lf 4228243495)) (lf 129206375243971) (lf 129757741613220)) (node (node (lf 963857191810515078) (lf 3375461) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11437260579116744491030) (lf 16643981384) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1080978823360118928) (lf 131407411994799)) (node (node (lf 6375596055) (lf 1089576) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 14967087323) (lf 7449862207))) (node (node (node (lf 172037) (lf 3211559) (lf 172037) (lf 172037)) (node (lf 10920724719606218145800) (lf 1573009) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 97926090784102505085681668) (lf 12986944728738600452128)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 15704948788) (lf 106114751783085) (lf 106114751783085)) (lf 7315529805) (lf 130857454854310)) (node (node (lf 1269787) (lf 3342701) (lf 1269787) (lf 1269787)) (node (lf 66524279136281) (lf 16107880534) (lf 66524279136281) (lf 66524279136281)) (lf 51132995510293) (lf 141303419314385)) (node (node (lf 10625473221738958618640) (lf 14630821978) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341815) (lf 68725987057749) (lf 1157563659344281824))) (node (node (node (lf 79791760533807327459983364) (lf 3211569) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1053944578930204834) (lf 1917073) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56629748359235) (lf 141302345474257)) (node (node (lf 46732801122323) (lf 3391829) (lf 46732801122323) (lf 46732801122323)) (node (lf 31339638579237) (lf 138550679928886) (lf 31339638579237) (lf 31339638579237)) (lf 1695823) (lf 1941613)) (node (node (lf 981886983952629915) (lf 3424633) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638710399003) (lf 126459138850916) (lf 34638710399003) (lf 34638710399003)) (lf 52232641372183) (lf 25233924152)) (node (node (lf 6644097059) (lf 1187847) (lf 6644097059) (lf 6644097059)) (lf 864796144030826654) (lf 123709890928845) (lf 3482023))) (node (node (node (lf 1417373) (lf 3178809) (lf 1417373) (lf 1417373)) (node (lf 15906218155) (lf 15033171992) (lf 15906218155) (lf 15906218155)) (lf 44535120453701) (lf 1876069)) (node (node (lf 1237015) (lf 3195229) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 14631305306) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 139104396091597)) (node (node (lf 10805813397) (lf 3408255) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 136903762043093) (lf 1925307)) (node (node (lf 88255274414894044026257412) (lf 1105992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 141300197695665) (lf 6510338139) (lf 3326223)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 127005338427555) (lf 16912539772) (lf 127005338427555) (lf 127005338427555)) (lf 13624729795) (lf 1008928926708973726)) (node (node (lf 1433759) (lf 3227973) (lf 1433759) (lf 1433759)) (node (lf 11879702695) (lf 16643981352) (lf 11879702695) (lf 11879702695)) (lf 981897982156300482) (lf 61029808365607)) (node (node (lf 13745439023113) (lf 3506533) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 123159530176596) (lf 105015642742935) (lf 105015642742935)) (lf 5704933443) (lf 1076488969238724782)) (node (node (lf 12819112095) (lf 12214902838) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 999920078253801626) (lf 210014103650366))) (node (node (node (lf 1351813) (lf 3375401) (lf 1351813) (lf 1351813)) (node (lf 1342097980676988962) (lf 14228267092) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 117111747289283) (lf 123710025212113)) (node (node (lf 5570207763) (lf 3244363) (lf 5570207763) (lf 5570207763)) (node (lf 1080961229026328720) (lf 102266795671606) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 100344827939109294114947140) (lf 132506789404901)) (node (node (lf 10404224882845128286226) (lf 3309935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524279021593) (lf 125358956118106) (lf 66524279021593) (lf 66524279021593)) (lf 12544200348022960848916) (lf 9445818464107210014896)) (node (node (lf 123708011454623) (lf 15301910628) (lf 123708011454623) (lf 123708011454623)) (lf 4228309023) (lf 68725718556749) (lf 3162371))) (node (node (node (lf 237573) (lf 3375413) (lf 237573) (lf 237573)) (node (lf 4094009387) (lf 16644186232) (lf 4094009387) (lf 4094009387)) (lf 56630687883331) (lf 9445746397716005191888)) (node (node (lf 46732801187861) (lf 3539285) (lf 46732801187861) (lf 46732801187861)) (node (lf 29140480991253) (lf 117660227125306) (lf 29140480991253) (lf 29140480991253)) (lf 7449747535) (lf 1639370194458083372)) (node (node (lf 4093878299) (lf 3539321) (lf 4093878299) (lf 4093878299)) (node (lf 34638576050203) (lf 138553766936676) (lf 34638576050203) (lf 34638576050203)) (lf 1540282755446259734) (lf 141303956185273)) (node (node (lf 11476967587) (lf 1105944) (lf 11476967587) (lf 11476967587)) (lf 106115691421857) (lf 139103322218653) (lf 3178761))) (node (node (node (lf 253969) (lf 3391803) (lf 253969) (lf 253969)) (node (lf 12684992677) (lf 1966104) (lf 12684992677) (lf 12684992677)) (lf 1477224663142154308) (lf 59930162274341)) (node (node (lf 47830836387863) (lf 3162463) (lf 47830836387863) (lf 47830836387863)) (node (lf 103366241058964) (lf 1917120) (lf 103366241058964) (lf 103366241058964)) (lf 16040845519) (lf 9298240007368015970476)) (node (node (lf 14832345237) (lf 3539327) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 136354006221012) (lf 68726792364093)) (node (node (lf 125906229502117) (lf 14362402902) (lf 125906229502117) (lf 125906229502117)) (lf 9445602264933595545760) (lf 52232909938767) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3277089) (lf 1335431) (lf 1335431)) (node (lf 1035923583015338118) (lf 1187880) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 46734143692867) (lf 1843297)) (node (node (lf 1187857) (lf 3211591) (lf 1187857) (lf 1187857)) (node (lf 12819226795) (lf 12886376500) (lf 12819226795) (lf 12819226795)) (lf 1053962173398212802) (lf 1612349146651181094)) (node (node (lf 31337759301641) (lf 3424615) (lf 31337759301641) (lf 31337759301641)) (node (lf 855785096552431766) (lf 16107864148) (lf 855785096552431766) (lf 855785096552431766)) (lf 5839151123) (lf 132507192074449)) (node (node (lf 14966579355) (lf 1572997) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 68725987057755) (lf 141304224751809))) (node (node (node (lf 188423) (lf 3506473) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 14630920282) (lf 102815948431523) (lf 102815948431523)) (lf 954875284410613892) (lf 141302345490649)) (node (node (lf 82814444134824463330082835) (lf 3359055) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (lf 15906480331) (lf 1117024664621465828)) (node (node (lf 102815008792731) (lf 3391859) (lf 102815008792731) (lf 102815008792731)) (node (lf 136902151184567) (lf 136354072559706) (lf 136902151184567) (lf 136902151184567)) (lf 119311307415701) (lf 9445818463007429755056)) (node (node (lf 1008911880453079184) (lf 1917061) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 106115691405471) (lf 105181121531399715726917660) (lf 3227907))) (node (node (node (lf 630813) (lf 3506485) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 12080021528) (lf 7315267629) (lf 7315267629)) (lf 98531217821735768159698950) (lf 9445746397715736690848)) (node (node (lf 83418980840616371656237060) (lf 3473751) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11363464596172608782372) (lf 126456320278586) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7449731143) (lf 132507057873101)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (node (lf 11584825526706189451290) (lf 138553901154406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 119311441649815) (lf 140754200363192)) (node (node (lf 29139809902627) (lf 12080701492) (lf 29139809902627) (lf 29139809902627)) (lf 141300197744825) (lf 8265136760400524181660) (lf 3260685))) (node (node (node (lf 385031) (lf 3178813) (lf 385031) (lf 385031)) (node (lf 1433647) (lf 12214255656) (lf 1433647) (lf 1433647)) (lf 1477224663142154248) (lf 1603340847750348836)) (node (node (lf 84022336846697872777953286) (lf 3375457) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 31339772698647) (lf 14227767368) (lf 31339772698647) (lf 31339772698647)) (lf 53331750395977) (lf 7449927727)) (node (node (lf 2214846491) (lf 1106053) (lf 2214846491) (lf 2214846491)) (lf 106115557187765) (lf 52233044189211) (lf 1711436585126035516)) (node (node (lf 1026919682631049348) (lf 15033491552) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1597507) (lf 6376087583) (lf 3211543))))) (node (node (node (node (node (lf 548869) (lf 3424537) (lf 548869) (lf 548869)) (node (lf 56628003282983) (lf 1916935) (lf 56628003282983) (lf 56628003282983)) (lf 5033746499) (lf 123710025195727)) (node (node (lf 9961593105864873607174) (lf 3211583) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3154468903) (lf 14362001448) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 129757943210180)) (node (node (lf 118209782145171) (lf 3195235) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437260579666835947542) (lf 15435874376) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 132506252353743) (lf 132507192058063)) (node (node (lf 4228112411) (lf 196613) (lf 4228112411) (lf 4228112411)) (lf 103916399665309) (lf 12765570287955624935450) (lf 16980353213))) (node (node (node (lf 873787397950718084) (lf 3227941) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10920724719606218145828) (lf 12482723857) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 55530505183301) (lf 1585320401457348688)) (node (node (lf 1319057) (lf 3408201) (lf 1319057) (lf 1319057)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 128108608413863)) (node (node (lf 10330428896601853558792) (lf 3195245) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 125358687682646) (lf 66524279136309) (lf 66524279136309)) (lf 51132995625029) (lf 141303419347153)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 68725718605901) (lf 141303956250817))) (node (node (node (lf 1630343) (lf 3260715) (lf 1630343) (lf 1630343)) (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 123709890961617)) (node (node (lf 1220629) (lf 3342673) (lf 1220629) (lf 1220629)) (node (lf 3959840803) (lf 15704965174) (lf 3959840803) (lf 3959840803)) (lf 15906480325) (lf 15906726091)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (node (lf 136352328261812) (lf 16107962464) (lf 136352328261812) (lf 136352328261812)) (lf 120960574849172) (lf 2039929)) (node (node (lf 6644080675) (lf 16912449541) (lf 6644080675) (lf 6644080675)) (lf 864796144299327662) (lf 121510733455565) (lf 3350935))) (node (node (node (lf 1679505) (lf 3473719) (lf 1679505) (lf 1679505)) (node (lf 11879686315) (lf 14227767320) (lf 11879686315) (lf 11879686315)) (lf 963883583311200390) (lf 6913024067)) (node (node (lf 810733704834072708) (lf 3440987) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447589) (lf 1572936) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 139104396091621)) (node (node (lf 10537361557) (lf 3539325) (lf 10537361557) (lf 10537361557)) (node (lf 855787295844155546) (lf 16913399932) (lf 855787295844155546) (lf 855787295844155546)) (lf 999917878962077846) (lf 2072795)) (node (node (lf 55528894308389) (lf 1572871) (lf 55528894308389) (lf 55528894308389)) (lf 106115557105825) (lf 1826911) (lf 3244303)))) (node (node (node (node (lf 548883) (lf 3162395) (lf 548883) (lf 548883)) (node (lf 88858040197222780681601030) (lf 16643981319) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6644392003) (lf 122610245099727)) (node (node (lf 1302663) (lf 3547567) (lf 1302663) (lf 1302663)) (node (lf 7449468967) (lf 15435874344) (lf 7449468967) (lf 7449468967)) (lf 129207314784459) (lf 1062977070777794724)) (node (node (lf 963870385950048390) (lf 3391845) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091751) (lf 16912449608) (lf 105015777091751) (lf 105015777091751)) (lf 1080987069898653840) (lf 1080995317913796814)) (node (node (lf 6375858207) (lf 12080021509) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 14832853147) (lf 25636487262))) (node (node (node (lf 303109) (lf 3227943) (lf 303109) (lf 303109)) (node (lf 10920724719606218129416) (lf 589841) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 97926681079912863791333380) (lf 1585320401457250336)) (node (node (lf 1543675923) (lf 3539273) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607919) (lf 16107601972) (lf 132504104607919) (lf 132504104607919)) (lf 6241755205) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3162479) (lf 50031738724379) (lf 50031738724379)) (node (lf 31339638497305) (lf 136353804124246) (lf 31339638497305) (lf 31339638497305)) (lf 1531274456545771588) (lf 141303419314353)) (node (node (lf 10625756950164884652048) (lf 15033171973) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4228341807) (lf 53332555767837) (lf 1157563659344281792))) (node (node (node (lf 237585) (lf 3244337) (lf 237585) (lf 237585)) (node (lf 1053944579064422562) (lf 1966097) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834058006599) (lf 123709890896033)) (node (node (lf 29139004497941) (lf 3424597) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638579221) (lf 12886425658) (lf 31339638579221) (lf 31339638579221)) (lf 5436465227) (lf 68726792429645)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (node (lf 33539064487963) (lf 15705342052) (lf 33539064487963) (lf 33539064487963)) (lf 1540282755446358086) (lf 25233924152)) (node (node (lf 6644129827) (lf 1105937) (lf 6644129827) (lf 6644129827)) (lf 860289795624386718) (lf 139103322218709) (lf 3514795))) (node (node (node (lf 1679517) (lf 3211577) (lf 1679517) (lf 1679517)) (node (lf 11879686309) (lf 15301640216) (lf 11879686309) (lf 11879686309)) (lf 40136939708425) (lf 59930162520133)) (node (node (lf 30238247673875) (lf 3277149) (lf 30238247673875) (lf 30238247673875)) (node (lf 103366442524836) (lf 15033958496) (lf 103366442524836) (lf 103366442524836)) (lf 16040714443) (lf 139104396091565)) (node (node (lf 12684894365) (lf 3441023) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 136904298930391) (lf 1794235)) (node (node (lf 99517413499043) (lf 14227767303) (lf 99517413499043) (lf 99517413499043)) (lf 141300197695649) (lf 6510338135) (lf 3391763)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 127005875298467) (lf 196625) (lf 127005875298467) (lf 127005875298467)) (lf 111063963566275) (lf 1008928926708908190)) (node (node (lf 1695903) (lf 3293509) (lf 1695903) (lf 1695903)) (node (lf 12819243183) (lf 16912449576) (lf 12819243183) (lf 12819243183)) (lf 1053955576194228418) (lf 56631493189671)) (node (node (lf 31337759301653) (lf 3539301) (lf 31337759301653) (lf 31337759301653)) (node (lf 104465954168998) (lf 125358553464916) (lf 104465954168998) (lf 104465954168998)) (lf 5704933395) (lf 141303419363565)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 1810525) (lf 210014103650366))) (node (node (node (lf 1613957) (lf 3408169) (lf 1613957) (lf 1613957)) (node (lf 1342104577880981547) (lf 14362001425) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 125907840311491) (lf 141302345490653)) (node (node (lf 1812127763) (lf 3260747) (lf 1812127763) (lf 1812127763)) (node (lf 1080969475564880016) (lf 12886392886) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 14027432139) (lf 136904835916005)) (node (node (lf 10404368998033204142098) (lf 3342703) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11511308765289750265880) (lf 126458467762266) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 123708011454621) (lf 15435874309) (lf 123708011454621) (lf 123708011454621)) (lf 11732412989545260630046) (lf 68725718556701) (lf 3187075))) (node (node (node (lf 368645) (lf 3391797) (lf 368645) (lf 368645)) (node (lf 7315234859) (lf 16912449553) (lf 7315234859) (lf 7315234859)) (lf 56630687948871) (lf 8302034753247350751392)) (node (node (lf 83417800140907063963435012) (lf 3359063) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339638464533) (lf 119859250413626) (lf 31339638464533) (lf 31339638464533)) (lf 5302214727) (lf 1639378441399271468)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (node (lf 32439015923739) (lf 15705358438) (lf 32439015923739) (lf 32439015923739)) (lf 12617996332616565440534) (lf 141303956054201)) (node (node (lf 11476983971) (lf 327687) (lf 11476983971) (lf 11476983971)) (lf 141300197744829) (lf 139103053717709) (lf 3178765))) (node (node (node (lf 385041) (lf 3440955) (lf 385041) (lf 385041)) (node (lf 15906218149) (lf 16643981336) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 1603340847750594628)) (node (node (lf 47832447000599) (lf 3277151) (lf 47832447000599) (lf 47832447000599)) (node (lf 846777897163456660) (lf 1966272) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 9298226494919463764140)) (node (node (lf 14832607389) (lf 57349) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 136354476007638) (lf 208915598770268)) (node (node (lf 810742502000967812) (lf 14630469639) (lf 810742502000967812) (lf 810742502000967812)) (lf 9445602264933595480224) (lf 6376087639) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3326241) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 12080021521) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530236715075) (lf 53332690051153)) (node (node (lf 139273) (lf 3227975) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 12080185396) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 1612345298024710182)) (node (node (lf 31338296188949) (lf 3457383) (lf 31338296188949) (lf 31338296188949)) (node (lf 104465886920854) (lf 136353669906516) (lf 104465886920854) (lf 104465886920854)) (lf 6107586627) (lf 132507191877809)) (node (node (lf 12819095703) (lf 589829) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 53332555816989) (lf 141304224686305))) (node (node (node (lf 319495) (lf 3522857) (lf 319495) (lf 319495)) (node (lf 129204227498147) (lf 15033171985) (lf 129204227498147) (lf 129204227498147)) (lf 1026932878448541828) (lf 123710025179297)) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 3557187603) (lf 119858981978166) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 131957033582820)) (node (node (lf 120407194837147) (lf 3424627) (lf 120407194837147) (lf 120407194837147)) (node (lf 136902151184565) (lf 138553095848026) (lf 136902151184565) (lf 136902151184565)) (lf 121510330671253) (lf 811091)) (node (node (lf 1008911880453062800) (lf 1966085) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 106115691372719) (lf 123709890978005) (lf 3252619))) (node (node (node (lf 630829) (lf 3522869) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 12214255640) (lf 4094009381) (lf 4094009381)) (lf 118211393151171) (lf 9445746396616225063072)) (node (node (lf 99516339626131) (lf 3490135) (lf 99516339626131) (lf 99516339626131)) (node (lf 11363464596172608782356) (lf 15704997946) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7449862223) (lf 132507057873069)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (node (lf 11584834533905444192282) (lf 1966314) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 122609976533143) (lf 140754200232120)) (node (node (lf 55528088969251) (lf 12214255623) (lf 55528088969251) (lf 55528088969251)) (lf 106115691323553) (lf 9298167940976811344028) (lf 3293453))) (node (node (node (lf 647175) (lf 3195197) (lf 647175) (lf 647175)) (node (lf 3288719403) (lf 12482723880) (lf 3288719403) (lf 3288719403)) (lf 1477224663142137864) (lf 130307766132933)) (node (node (lf 84023517438318590189256710) (lf 3408225) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638307680279) (lf 14362001480) (lf 34638307680279) (lf 34638307680279)) (lf 12396576851988690042896) (lf 1648378493358686254)) (node (node (lf 2214846487) (lf 139269) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 51133398278171) (lf 17249050861)) (node (node (lf 1368103) (lf 15301640199) (lf 1368103) (lf 1368103)) (lf 4765294659) (lf 6376054863) (lf 3227927))))) (node (node (node (node (node (lf 155655) (lf 3473689) (lf 155655) (lf 155655)) (node (lf 56628540153895) (lf 1917063) (lf 56628540153895) (lf 56628540153895)) (lf 5570617411) (lf 123710025195679)) (node (node (lf 1302673) (lf 3244351) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 14630469672) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 129757943210148)) (node (node (lf 118209782210711) (lf 3228003) (lf 118209782210711) (lf 118209782210711)) (node (lf 11437233557518980268054) (lf 1917000) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 132506252353741) (lf 132507192058031)) (node (node (lf 6375596059) (lf 1089560) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 12765561280206010400794) (lf 139104127525053))) (node (node (node (lf 1089541) (lf 3309861) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 12483436602) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 55531042054213) (lf 12986944728738600452128)) (node (node (lf 1450129) (lf 3424585) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 131407143297191)) (node (node (lf 10330428900450345598984) (lf 3244397) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 31339772715033) (lf 126458199326806) (lf 31339772715033) (lf 31339772715033)) (lf 51132995624981) (lf 141303419347121)) (node (node (lf 53328528793625) (lf 14362386518) (lf 53328528793625) (lf 53328528793625)) (lf 34638576148527) (lf 68725718605853) (lf 141303956119745))) (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (node (lf 1053937981860438178) (lf 15436226662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 43435608825923) (lf 141302345474265)) (node (node (lf 29138736029715) (lf 3277139) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840787) (lf 16107618358) (lf 3959840787) (lf 3959840787)) (lf 15906611405) (lf 15906726059)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (lf 990910679573102740) (lf 3080313)) (node (node (lf 2886000675) (lf 16912523388) (lf 2886000675) (lf 2886000675)) (lf 864796144299327646) (lf 139103053766869) (lf 3416479))) (node (node (node (lf 1286277) (lf 3506487) (lf 1286277) (lf 1286277)) (node (lf 11611234469) (lf 14362001432) (lf 11611234469) (lf 11611234469)) (lf 1035941177349128326) (lf 6913024035)) (node (node (lf 954848892909928580) (lf 3490139) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916265447573) (lf 14228652116) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 132507057823949)) (node (node (lf 12684861595) (lf 3359103) (lf 12684861595) (lf 12684861595)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (lf 122060220711062) (lf 2072763)) (node (node (lf 55528894341157) (lf 1572999) (lf 55528894341157) (lf 55528894341157)) (lf 141300197728433) (lf 53332690034775) (lf 3260687)))) (node (node (node (node (lf 548899) (lf 3195163) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 16644104312) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 1433735) (lf 3178821) (lf 1433735) (lf 1433735)) (node (lf 7449600047) (lf 1916968) (lf 7449600047) (lf 7449600047)) (lf 120410416439491) (lf 1892455)) (node (node (lf 963870386419851398) (lf 3424613) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105015777091735) (lf 117661971955796) (lf 105015777091735) (lf 105015777091735)) (lf 5839167571) (lf 1080995317913796782)) (node (node (lf 10805829787) (lf 12080685108) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 14967070875) (lf 25636487230))) (node (node (node (lf 565253) (lf 3260711) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 1187912) (lf 1400875) (lf 1400875)) (lf 97926681115941660810297348) (lf 1585320401323032608)) (node (node (lf 1812111379) (lf 3162443) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607917) (lf 136351522422836) (lf 132504104607917) (lf 132504104607917)) (lf 7315497029) (lf 127558852591782)) (node (node (lf 50031738740763) (lf 3211631) (lf 50031738740763) (lf 50031738740763)) (node (lf 66524279119913) (lf 138552827412566) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545771540) (lf 132506789224625)) (node (node (lf 106113677910173) (lf 15033475168) (lf 106113677910173) (lf 106113677910173)) (lf 4228341791) (lf 68725987057741) (lf 1157563659344150720))) (node (node (node (lf 368657) (lf 3260721) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 1966225) (lf 1417261) (lf 1417261)) (lf 56630151028807) (lf 141302345441489)) (node (node (lf 46731190542357) (lf 3473749) (lf 46731190542357) (lf 46731190542357)) (node (lf 33538661834789) (lf 12482838586) (lf 33538661834789) (lf 33538661834789)) (lf 5436465223) (lf 68726792429613)) (node (node (lf 2214830107) (lf 3473785) (lf 2214830107) (lf 2214830107)) (node (lf 33539064422427) (lf 16107995236) (lf 33539064422427) (lf 33539064422427)) (lf 1540282755446358038) (lf 25233924152)) (node (node (lf 87650737709102135901454371) (lf 1187975) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691421881) (lf 123709890928797) (lf 3547567))) (node (node (node (lf 1679533) (lf 3227961) (lf 1679533) (lf 1679533)) (node (lf 12685025453) (lf 15435874328) (lf 12685025453) (lf 12685025453)) (lf 44535120453641) (lf 59930162520101)) (node (node (lf 47830433718291) (lf 3293533) (lf 47830433718291) (lf 47830433718291)) (node (lf 103366442524820) (lf 15302393956) (lf 103366442524820) (lf 103366442524820)) (lf 14966972615) (lf 139104127590605)) (node (node (lf 14832378013) (lf 3473791) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 136904298930389) (lf 138554170359994)) (node (node (lf 125905692565667) (lf 14228185172) (lf 125905692565667) (lf 125905692565667)) (lf 7121298999747529801888) (lf 6510338127) (lf 3522835)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 1187864) (lf 127005875364007) (lf 127005875364007)) (lf 1613893) (lf 1008928926440472734)) (node (node (lf 1695919) (lf 3342661) (lf 1695919) (lf 1695919)) (node (lf 16040468655) (lf 100067638165556) (lf 16040468655) (lf 16040468655)) (lf 1053962173398221003) (lf 61029808136231)) (node (node (lf 18143619768329) (lf 3359079) (lf 18143619768329) (lf 18143619768329)) (node (lf 104465954168982) (lf 126458065109076) (lf 104465954168982) (lf 104465954168982)) (lf 6107619411) (lf 132507192107217)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 53332555817045) (lf 141304224751857))) (node (node (node (lf 1105927) (lf 3424553) (lf 1105927) (lf 1105927)) (node (lf 96218878664867) (lf 14362484822) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 123710025212065)) (node (node (lf 5570224147) (lf 3342667) (lf 5570224147) (lf 5570224147)) (node (lf 3691421747) (lf 12214403126) (lf 3691421747) (lf 3691421747)) (lf 13758980293) (lf 136905372803303)) (node (node (lf 10404369013426501156891) (lf 3482023) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115288719541) (lf 15705260122) (lf 106115288719541) (lf 106115288719541)) (lf 121510599237829) (lf 9445818464107209818288)) (node (node (lf 864779649745649808) (lf 15436128358) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115691405495) (lf 105180088500219139439820828) (lf 3195139))) (node (node (node (lf 630789) (lf 3424565) (lf 630789) (lf 630789)) (node (lf 3288703013) (lf 16912621692) (lf 3288703013) (lf 3288703013)) (lf 98530627489893313900199942) (lf 9445746397716005191840)) (node (node (lf 83418980732527781374738436) (lf 3408215) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661720085) (lf 123157785346106) (lf 33538661720085) (lf 33538661720085)) (lf 7449731147) (lf 132507057873125)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (node (lf 11584834534455804051498) (lf 16108011622) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 122610110881991) (lf 136904835801273)) (node (node (lf 93469629776035) (lf 1105960) (lf 93469629776035) (lf 93469629776035)) (lf 106115691389105) (lf 139103053717661) (lf 3195149))) (node (node (node (lf 647185) (lf 3506491) (lf 647185) (lf 647185)) (node (lf 15906349229) (lf 16912449560) (lf 15906349229) (lf 15906349229)) (lf 12101424440460528091144) (lf 1603340847750594596)) (node (node (lf 47832446984211) (lf 3318163) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499191) (lf 16644571256) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 1957999)) (node (node (lf 8117414157133615939732) (lf 1105925) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658617006051033448476) (lf 136354476007636) (lf 208915598770236)) (node (node (lf 1026915284114751620) (lf 14630838362) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 9445602264933327044768) (lf 52232909938719) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3359011) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 12080783412) (lf 22542605918217) (lf 22542605918217)) (lf 46734412128323) (lf 53332690051105)) (node (node (lf 270353) (lf 3260743) (lf 270353) (lf 270353)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 1612349146650951718)) (node (node (lf 84626873552489231146975240) (lf 3506535) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1515577) (lf 138552693194836) (lf 1515577) (lf 1515577)) (lf 6107586579) (lf 141303419347177)) (node (node (lf 14966579351) (lf 1089608) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 51133398294605) (lf 141304224686273))) (node (node (node (lf 581639) (lf 3162411) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 15033573472) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276495052932) (lf 141302345490641)) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 123157516910646) (lf 3959873587) (lf 3959873587)) (lf 14832771277) (lf 136355080093924)) (node (node (lf 102814874558611) (lf 3473779) (lf 102814874558611) (lf 102814874558611)) (node (lf 105565532897460) (lf 125359358771296) (lf 105565532897460) (lf 105565532897460)) (lf 120960776315076) (lf 811059)) (node (node (lf 1335331) (lf 1966213) (lf 1335331) (lf 1335331)) (lf 106115691372703) (lf 123709890977997) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3359031) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 12482723864) (lf 7315234853) (lf 7315234853)) (lf 127007486173379) (lf 6913040483)) (node (node (lf 117108525670547) (lf 3539287) (lf 117108525670547) (lf 117108525670547)) (node (lf 11363446580124630417428) (lf 16107651130) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 100949364644900102929465414) (lf 139104127639781)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (node (lf 12819341499) (lf 16644915320) (lf 12819341499) (lf 12819341499)) (lf 122060287959238) (lf 136904768684216)) (node (node (lf 55528894275619) (lf 12214919222) (lf 55528894275619) (lf 55528894275619)) (lf 106115557171377) (lf 9298167940976811278492) (lf 3326221))) (node (node (node (lf 385055) (lf 3277117) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 1572904) (lf 3288719399) (lf 3288719399)) (lf 1663051) (lf 130307766132901)) (node (node (lf 84023517546408279781031942) (lf 3440993) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 30239992635415) (lf 14630469704) (lf 30239992635415) (lf 30239992635415)) (lf 12396644407632502292496) (lf 132507192090855)) (node (node (lf 4228128799) (lf 1187845) (lf 4228128799) (lf 4228128799)) (lf 106115557187741) (lf 52232909905947) (lf 17249050845)) (node (node (lf 30239321546787) (lf 15301927012) (lf 30239321546787) (lf 30239321546787)) (lf 5033730115) (lf 6376054815) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263415c82df10a621543e887c712ce20d43ca82230df60aa2631c33b12ee009c5e68c49053e086c00f81d105da0bc41c683d501ce31862b5875c982700b401580290ada304c4c682b905be316e42a87c7106a08a2609c33918252f86017802b17c1304e609875c98ab15ac3ac4c5198a226344c48c55136a316c181873f0e82266419e802f005a00ac0148229106a1f1c465890d0a6219e44d089b118bf15ac62ec6b50ebd316e016802918b3217c3e88c4098af0cf43ad4c55805e00b40158029045220cc41a87d10f8e217c48b88cb06061cfc3a0869d0a6211144d0856b0ac5314e1aa899898a300b401582b705be0c0c627cb7910a5311e0418119188d31362f58790989717942b04c49866e0c5a623c989188b00b40148c43869e08a25e8cbd1107131064198228987f183c2b34c3d9862232a5edcbdb10bd30ee37b86aa98732e8c16d485d8f9e2172041c083131130de2b68bc8986b2f4c4294c3397460b7a618c7c7185f25243a54c2d872201c2615c7cd11a130a63cd875c984f19e4612c5311847244449b88ce984314c460fc2df183b234460dc90310b530664528c1792ba232a60acb9710b1304e3d189bc9823251c607c96912cd302e32f8c0a981b2eec4a34c0b805e00b433c8c09974a1d32603c59b0ef13016227869897e7197c33c4beb91522f4649b894e905f0e9418e482d97b6259a3e0c945105917ce19d875a84632f443ad4083846207f408c818301d6014c4be802d005200044ba808301ea26442f989c1105e08b441988350fa21f1c4b3885517d6265409987c1101e0c7426587b9074a1f8c042828d0f1d2fae5e68bdd980626325e3c2b905bd20be0fe899117e609fc5e6898d00a625f40008975105e02143f187b9101e04cc15c8bdf17d62f0e1ab889f8fa221c23e0c7c1063920be265899912fe25dc19d831b077e0ef404c45f3823200b401485f317b91f064bf897707860f0404c45f384fe020c07a81190306014c4be8003000225d42f980850fc21f8c3f287b50f721ef440a880f105a1d3c09a820f128e1f4446a89670a2e014c4be81ad0bce153434b878c8be7060c2f98bdb04fe060c02a805312fa000446a8bed026a2f0c40645f384fe014c001800112ea083c41587b9101e1d3c09a89470a2e17cc3e888d512ce0b662a684db0f19020e11881fd0232060c0758053005a00a4000897505b2264407f87f90ff61ffc3da87b90f82203c417889f0266020c4e08bcd131a300c42a87c7106a2f1c1164c0385723006016802b05bd2fe619d875c978f07f45e6898d05722f7c5f587d1178e2fce1d2831b067626625efc2a7034a0d9c1b68999138a0cec3cd83f8978f0a9c0d2887106ae0d9c4cc833b06aa0fe2041c02d0052020c1028bc717bb08b41a7cbdd1071020e017802d005200140018975041e020c13f899d08b608b423c835310750b66118811903060bfc180820704062fcc1a789c1133a01544be8975178a0a9c0d2802d0056213c45188a50fa21f1c438885517be0d5c16c8995131a26641aa837b067a0fe25efc2a7034a00b4015836713320d541fc8bd1867a0b7c4c6489d8d6a1d621aac7a513790d3e0c181190406081c4ce834f12fa00bc014800512ea02143f287bd113a1d3c22d895108f20d4e3e688aa869f04645ef423183fa0a141a98bf9040e26440c18231069e0d5408c80eb17a12ffe22a854d09ba1a625fcc35303060a14118834f06aa07f408c80eb17f22f444c84bfd8a9a1e545fdc8d9129a25b25e8c02d005600a4116883510721f1c3e58855129e2f425fcc11901ea2fca5fbc33d17eb1e943ad4bf392fa00bc0168029000a25d4116883b0f9a22ac4ce884f08f2021422d87e517e3251444e4bef933a114423c4bed8a2e17cc22a854c97d700b40158853128e2f4616c8bd113192fa619b8bd497cf1d3c5ec894697cb1d3c5f1c94717a71f444b3878e86a7014c0c18001050a2f4c1a9813497c314442984bdf909e22a45eec7cb129e1d325edc7d1128e1d325d1c74d0bd32e8c42a435384620d4c02a897d12ea26742f48bc5810a1f845e1c7b510920aa2427c02f00522f0a2f4c05312fa00bc0148bc5109e1f0440d81ad09f217a423e88a317b31f444b3879097af14444d04bd5871e0fe25e9c285101a1ed45e34bd1979a2f3e3a789c0979b0ce418c4bcb8d6e2f263d18758978f21245e2c05512fa0aa25e1c479099e11f2118c05500a6000c00081330462204c422c93110892f0615c836d05b52efe15b8321040e0b7c34e8bbd90a62eee4b489169773109c33c4bb78cbe19da5dac4390a760bcc1c68bb3871601c25d8c56b0ac12ebe3448687098a1ba40384bad8d121a1c262843a975313c45d44bab85461c1404c4ba9854602625d3c96910652e964868ba392ba25225d0c0f901ee2e725cfc865123b24dc48e4b9d8412082c5b9cb7300212e6e062852e973307643454b978f9624425cac0f506092e4e213852c9723081c1814b8b971623525c7c7c710aa0b725c6c7b700212e2e3e888c8971307d43454b7f8022079c5bf4b8792ae205a5c2c7e31707017c3ebc7b90fad1ece3d98010970300445bfc05f0f6625543ea4b7d86062dee4a38b7992d2217a5bbc3ab0f1d2dd62138b0096e702143db89570fc52dc63f1808496df1dd45b6c7c912bd2dae49c8969128d2da655a832914fd) (q (ReplayFast.packedGroup 6 0x1f2c42a8839198e2f1a118c9a501d608c46298cb5063e1d6c4cc89bd0d6e26246318327132108c64d280eb18a62eac2b6856b135a268464983a51332221446588d10f8e1f3442d823113220cec6648c7917ba2652442c02f00563392118c8850eb608c419e8c94910b20d40168029110a320264ac2b71319324e2b689ad0ad626844ce802f005600a46498c950a6a232446587d10f8e259c45287910bca188466e8474992700bc015802919cd2eae629802d005626646488bf9131a264415b8bab0602324a650c62308f92eae5fc899117563282673c12910061f1c4658ce58a6a32562d58597192a2712671c40f08cd338637c878c99bf0adc16f4cdd888a159a66dc3390ebd3366373807099af158441ec5e517cd1f3e3e7883c99ab1b5c39a4837929a20da64fc791181e242a02acc251771001602a8005193e2702669c02f005a2fca665c1fd063932ee37586ed02d601c2651c6e70e75020e3758ca2800b015400280f5132203ac04183a518f226344cc833b199226541a58cba99872db442b4bef96da2332041c0eb00aa001407a899119960c7c6298ccf0fa2259c65a818301d62f343ad8083131207f4016802917de22ac3e6883b1986089a668c65f0d39333e18f8cce996b32d44c64ccf91461d6c666c08317df00bc0148bee999700a40158129100e1f2c41c8cc7131a0be440187c710aa00b44cc833b199226541a682de99930edc18b4cc7805a00a45e681fd190133162f687909987014c4be800112ea1e443c785fd0bea0a0c645400580aa001464fcc9f19830ccc4c44cbf89e21ce265ec4751339327e0158029193d2f1e5e3898c99770be465ac32d1311203e3c68627981e23ea17cc02d005600a409482e300af0d5440140059382014c0c1800112ea0be417b80ff0ff61ee44078135026622c44d28055005e00ac65a831f18a61d742b6856b135a26842cb85110a6a232446587d10f8e238447e8057000a17ac2c08627099a120265cc29f013132de3e488fe996b00bc01580290252200c40287c70f92215446588ff1806263465a82fb0ada15ac4d689a10b2e14d265ac9990f4e1e6c4d689c50bd6166c3144ca98d6e1d6217dc3390eb90be64d280551322266417d82f9060232a2659c80919631f344a8874a995f17bc656c62d1957134c3c64ca9805a00ac0148129100e1f2c41c8c8099230cf43ae435592ba215217dc055005600a41aa8c9105f60bfc094880310121f1c3e6885512a22f3c4428231805a00ac1184ca78c061582648c05501d632441938988994b2294486c95d1219328e3768070994300b4014875d067a26344c482b704520c0c5bc883286ab01540c1802b00520d5417d8129100220243e887cd12ce254465089ad00a625f400089750f221e3c2f785eb051a322a650c7a7179d0d5602a80eb06a9327e3a58129193b254464dc90310110d56648832b06aa2702648c02f005600a40948801100620243e887c70f9a217c4b388cb12a23242647cc8f135932663e4894a901b25544064c978f2213743c74c958eca26a2648c79106061d2c2f28741138214c45d889a0991b15b42b04c8b810a04d43f18c8392ae203a5d5c759110b26241038083936a1adc4de4055830603ac08c808300aa03d40d28bab135a22141d285ed0f22259c3e8883318fb00b40148c80910b26644c8888504c62702442c991133226b463e874b128e1f444b380530002320c099880f0f7222142f687910f1a0a3c1da4c83938a1d2c4a487c710aa00b45e08c49131931f66418c8d131a31f4642c02d005630ca641c79f13792eae4cc8991034a014c4be80010c3606b440a87b5101a04cc09a8c8b0bea32444e087a7175627140168c83190a2f044c64bab805a00ac5d5898d0572324e64182de99230e945f34bab8f4225fc4bb83bd077e0264013838f066e0fe4176831904da07440fb82b304361b9428286b317561cc2645c999132200b40158c8b13820cec3d38c7907e626341b38c8305c5322e6458990991f1ea44de4c8b99162662646c38f066e0fca645c02d005631244c682b91865320e016802919062152644c91d0d39321e017802b18f531f615c8c7c990b00bc016802b00520ce43ae856f1342143c29888cb19071f1c41a8c818452262263fc43900e131f63b3899498f7143c2984c7986720c5a623c7cb10711ef6219853e8de31bc403840558f7a0e940758c47133201544c8826386760c5a02ac999074a020c08c81a5030604ac02a805312fa00b4015802900020bf41314c778b5614d2131c3ab07622654099880d0f6a21244c48263131a0b7c42a87c7106a0aa41114263867a0dec1f7836505da1dac131829118eb074c1234c738bca1e32623cc47138131c63bc8c6f929231b64ae895a98d71f1c4ad877898d3088c4c44c678ada31463d387589827303c42947bd934a311c4e080830232060c0758053000225d4628899101fe1fe43fd87fd0f6a1ee43de88151092203c3f28133182604d2632c56b0ebd304e02a805312fa00b401580291312304c4da8999035a17ac632898d05720b7c42988550fa21f1c4b388350f2a088c14182a898cb25fc4bb897d005a00a44ba8bcd1892085c1df80990996118c04285630ad626845f088c911961f443e38967106a1e5414182229827262402a897d005a00ac014868f182626b42f5899918c6) (ReplayFast.packedGroup 6 0x36c6314877918da23f26d7c6310116021c2e385cd0c2936b665b8746939f021c4e780651306042401080bd087a150a6d3c0c51b4d36ae07082f29b530d0c1784da7882e150a6d0c1e5176d18c603280610c62162c2ed4d8b8152029c3cb86b70e71352636586749223034416f47cb840e1a6a318cd811466165431886350c0628ec2888d8b14a61d646a48da1143e35e450d8a471486197c0f28a2f084e2ee448887cb119e14cc0688a169b4b0c0c6d1c96d10c725344314da1992228aa6cfcd79148536764b68d9b929a246a6a4cd490eb136660f282db182a2ee26cbc6d9149d364637f8a4e9b1728cc6c08603147614446c58a1f0b2a364450b8d9581a2364e683874c9b230cc450b4d8f8ece289a6c5c6351b161e143b38a2b1b1b029c0528089010e2fa41e683f497d3029c0528be89b17360403280610bc6180c2f04d8991ba240c4334d8791ae257449d4d85840e286a6c1c50f08a2109c2a68b8b0a59360604580870b1618623c3c78707e932de65b894a8f9b0b7c42d87cd11a2357a6bfc50f0d6a28bc5238451111322246af4d7d83ca0b8a6bdc1e517e535e635c8a4e9aef0ccc3a64d7590fa251a6b9c0f50a9d32c665888dc9ae3232407a87d111aa153a6b3cd6705b935be37b878c9adb0d9c16d4d6b8b2a19626b4c50f0a59359e43e88529acb0e943c84d638676288a655ccab1771358652787a51455357e287852e9abb069c3164d5b995619da6accba50ced2dae3a18b6b0e99355e3a38a529aab08543584d53842a1aba6a8c79d149d353e3cb8a4e9a9b17b43c64d4b8f4a293a6a4c6b7149d351e15f83049a8b1c4c39b4b6d96da243a6a1c3671a830ce41764381874a0eac1fa8381144d34fe19b83f89a7b109433a4d3b883a112423c4d398eca186269bc5ab0ee934d63ce87889a67081c34e4d318a2614545c04d2f8d6e1e5c3ad4d2d824e217e42f8969100134ae06282f09a530afc3a14d2786ce0bb2692c78d0dee1aa25c6c55108da04923dbc9570f6d1ee63dc842117192e165c280849a4703d42a84d21819a0b7263dc0d118f5347e39b8a4e8fab1f5402f4d1d863e1d3268dc5e50cb134663cf8a4e9a2f0cc43a54d159a0a1de25b7cb6f1295344e2878d1181a214ba687c3331435343621386749a1728ac3d48a4e8f6b309433a47b38f6a1eca684c4510a99341e4a88c2b0a5d34164af8d038f92252c3a54d0181a20b7267fc4270cea308c2964cfd810a1bf43f488f7126522be06881e5065a0b7a220c955115d0e7620884b708810e6e1ce806b073533ee0e8831105e133e632f8b590dfe2d7a67bc77912b21f444b38b7699eb0b7c170831f06ce0fe2651c507194530b61c98c2c99e7130425e868499e31c1c10986aa99df06d42e9865698fb118c63e4ced827a164a675c4c3087533a62308ce70d52159c3838705020e0262673c02308c21aa4357870704313396261844099bb1c1c39c4cd7814a02a451b8a3f0ada196a667c32d199b011c0944cc78bd62cea65ec191033a0fd25e3c38f05dd21565e38854996b18243294cb383fa08a2655cba50e8d32564a48746992725b4647cc990e8d22a649b88a899032f8c3a34c7d8e0a1aa263bc6cb0d0931a60fe86b098c7085418c4c5387563312622cc17129130c60fe831897bf1f4446a854c97bb303c4ac49178fa2245c34e4bcf800226125e3c95d10692eae2f68cc5170f2fec2a6497d929a2362444cb8b0a9921f64b488d490731adc35c8005907226d2000c00513823304000483999a626c2029c085076a1f9c49888888003000407a8991000a270407980eb00a520264ab887c8fd72e1c4754053933200ac014874b129225443e387cd10aa202409480530fd62632029c74b129e1f2c41c89470fa2259c4cc805312fa00b4014897518920cdc1d283190f221e3c66281fd0bfa06b440a87b50fc202141418c688c43114434c400181d600144e080010c4226444cc8331186221543f5cc03132a0edc18e898903fa3112310c00513820cc4016802b056e0b7c42a87c7129200145e74001800a2704660800513821fac4c8899901d626344d28c49074a014c4be802b005200044ba874b128e253c4a887d10f961f344b388a910121e44094818b0c4203fc0d688f98ff2255440a48f389a232aa3f5c98d0fd600a4015800513820cac4d280eb01e226646598129034a014c4be874b128e25244a787d10f8e1f2c4b388cb107222a447c878f0f22137431089ad035a20543da88f30c022f844d0856919ad23e60168029074a0c041d5899506f60fd41538c688fd71fac4d24885805e00ac63b487186f60bb23f5c999191e00a4015800513820cac3a589510f9a2024094894f0f9622a441c89470fa2259c075802d0c421e441808c808c4300bc01485e50c42159c2228cbc8f8b23e4118c0850f8a1faa002c005196a03ac11880f51322001418f8c53199e1f443ae896710e226b42b789a10eb6321c46587c7114a3332438cc79074a3312403c36d06b10016014802b01d608c407a8991000a266419d8cc9132a201c094888510e22632455c50f184121c619d8cc9132a0ae4016802b00520b7c42988550fa21f1c438883518fa07f44c4831b045a0e945ef8358910b08c407a899101d6314c4cc833b0eb600a40168bcd03fa2624114883b0f9a22ac6664807805a00ac40188070f8e))) (q (q (ReplayFast.packedGroup 6 0x215a730c16307e5397e2f68e3e92b7256c4a44e5d8a2e2c3a72dc5070cb1396606381229caf1b6c36e80708fc31f840424e1f88a2387a218c47b08fa0ff42184e558b62394e1ba87789ca30a3c14683029c9f0ecc726c5f10f21392e066837505b939260af82dc8fbb017c47b87dc9c8f17d4722c5170a99390e39e86749c83166c58844c18e66130439c4e3f856e03d419183071b12154a71ecc6d11ad38ee0da83f49c73197c58a47b78f6e004244ac8f711291f5e02f87d71095224e4a288929c6f031416e489192ae224271ac6f71c6711143544e318b361dd2717c0f514c9256e4ae895b0eed38b625d86f29c5717942af4e29831e058c0dc4e1f9c3e1a62713c3670eed389622e855e9c47124420a4e218a2e2c4270fc73d0aa138763b58b189c3707f4075831a99b31ba466c489992aa226270cc2bf07560d6270bcb771569385610a831c878f06740d08bb0878b0f1c04983c49c2711443a38d750aa536d64af88ff0b6236d43bc4e11876617fc3c8491b923625344b6878e9c1f119427184f10e6938361b2876b053a091a705c5d70baa01c2704c5d10ba601c21ccc06d00de0e62703c1a1079138163a48c0d0d39380e17882ed02e2039a5d6cbad1c0300d43444dff8982142267fc65f19fd24ee49d87429bfb11ac3124dfb8a5a306423c4ca5994a11e265cc043197137e601880350a8537de6f98ae49beb2b445678ad51be714445c94df183ca37be2138dda9bdb015c16e4deb85720adc5594de98ad615026f3c1e51bce36826c3c65f16a934a66948d871ae51f864aa87e09bcf305416d4de5882212526f1c7431b0e15326f0c031006a1512496c9551259377e04280fb0fce24c43ff4ddd85720b6a6edc52d184619e26eccd450a992e7e5cf83029baf257c3bd4dd583fa1a726e9c6d71495335605480a70dfe3352466c94d1199152e2a5847a9ba335843ac490f929a243a402c94d10091e1e3c3896e9b9f1e946544dcd8f4a3242453c94d114d343e6878a169b6b05643144d638bc2252e3b48a4a90d31d942f047c7911a21a23c3c91d0d311e0601084610212159a2f0c6310152029403080650f8e1e042ed85e11aa2196a3c0c78114a636d42e68a3f147617ac3a3894b129a1e1a6a7c4510a9a1a646a2c91d11b51b6605480a70dee1b623c0cd4f1b6a1f1c3b18781149e02a40538089011632a46a24381814e02941d283811ac60fda1c0c0a7014a0e026a7cd4f1b6923664a688d90a99372e05480a70d961cd437f8a4a9b6b18c43e3806100ca36d26e4c6f70f1d36d605480a50bbe342c32d4d918ed6292a6bfc7a3149d349628b8d089a3b02a40538db499af1d1c622852c98371b9405480a70f2e2fa635c873a91ab17ac649878c8f8f28ec318806100ca165468e861b0c8e1f1c51b8cd70ad2294c51985e1145e285c2888be911aa290c6bf8d2491a3234460d82dc9b17105c2964d7f8152029c044808b0ec61e0438887130d661cea692c0a9014e1e0468f48d5884e30f429647c79a3a28ec03080650b2a1f1c529856f1466178451788d5148617d46c18a471a4a362c5274d259b22292a4b3cd89060923563e38a5300ca018468e856f0bc228bc50b8a331476145c32385950bea235450f8bd5145523560688d5f1afe23244b488d512ce153422284511a4a291a5eac0a7014a0cf45ea47c7947617d43e34dc186021a7a3f2c7e501092dbe5b78746919711442a847e398de1d1a3e3cd1d1476145c32389cb013616546e0874b1292252c4a3895d129a25a446588e312da23542c0878d0f2215342a7828f09b6062420280850fc6255c4588dc9146617343e38a569b9314b425084809b8f1acc3424dc19a3a191c18f80a7014a37044a6896d0f220e941fb8a2a97d30cac1988a2b14462fa450f4d1d9476018403285db1a3a177a6e2c6f71adf20b43c64d1d947e02a40538d1d14a615ac5178a370a2e179c52787971ade1adc3c0873a9adf1e5c05480a7148e11442a688dd120625c46b786d98e6e1b645254dc38a2e179c6b94d1d942e28fc2f58787129a252c68b8a1f014e02945278a2b0f3e0e3c68e83f88f0f02a405380a512da1e343c88a4f0dee0e94515879f0f0d37064a587469b7f02143f38931103606aa6dec6f70e6d1e1e3c387368c4f189c3144db58dca1cda480c903120136ce21b86850d4210526d7c5171ae51f463e886289b3f1b2c3434d8186ce1de25d3c36d0ef1273e68287748fa321f447d47c98e8608a45d389388c6336043188db30f921f446308a528fa336cc6da8a231b5e295c2f285951b7a1f1a3e4cdb31b6a36bc52b86310bca165418f87c914a61f1e52780a9014e1d244a389490fa21f1c4b3895b0f1a1dd437b86cb0e6d1f26511856b0eb2273c2b184451b3e1f246df8a2b067a287a3e4c96d0f92246c52786b71436291c32f8d32939f15ac3ac8d79139d36fe15b831f014e02943c883a514560fd41b38a1b0ef207944b2885d05b536ce04580871b6536f61958a169b6b36bc52b85e50b2a022c0438db5063e28ac6d980a7014a0fdc1fc83a506ce1e446dccbdd0ef136d66dc8db50e96294a6ddc77517ba1e326dcca4f1b5e295c2f285950152029c0458087128e25243e887c712ce256c3c687750dee1b2c39b8db38c6a36ca6dac6310ad636d46b0875c9b6f0edc5134db5867628aa6d9c58b0c29) (ReplayFast.packedGroup 6 0x25244a88c1711ba2384480852f0b06160433086630c4a02bc2668b729d2f0cbc54f8aa51546165c288874711aa25244a38951182e237443e8c0f1202160c3c8812f075a3a6a749ce930e9625244a38951182e0d5446e887d181e24043c8878d075e0eb474d82b918063a5c5448a8b150628644ea8a85150e145c2a685970b02153c47084db0a5a14bc1ff80ad1d3b198c5b94e9b953e2a944ec8a1d15462a842cb85110a9a14bc31485830a9e136c0ab80af02222dc43f980d49d2f1d2c4a38c0f0f220eb41d7878d12a2240443e894911ba0ae474b8b1513fa290459f8b251666145c2a6859711c2160426d8625081a127c5b888b109013a5e3a5894906aa300c15c8947181e1e441d683af12a2240443e894f188e079416d836706d60da41f983f1034a0a9c112822d03fa00f404e831b01d63a5c5888b0f1d33145c2a74e979d2e2cc459185110a9d3a5e3148caf0b522e12749ce931d2b29fc1978a9a9d271d2c4a4894706aa2374607879115ce29fc54d8aed15de2ba4575850f0572079416d85971d113a2e7458e9192da3264747c74b1d1b3a34194832f152d3a3653c832514f53a2e4f7879115722aec55f8a7b152e2b0455e850f065e0ae40f285970e9625241aa88dd05b63a261a585829d0f3a0c5988e858bea2c8a741c5eb0bda2c82740c2bf060539fe5a3859b167539f6071838d05dd39ee07a85529cf339e453d833314b939e6195832914b139de1998047045939d60ca81b89ce7336403884390d1539c614e82a103ad380610986b0942713bc2758414941f011402085629417297c4f78a5c940f2d0c2cd8b36940727ec56649ff87562ad24fdc9ef156927de4f78ac693e700cc70049ef87561e424f5c0930c2d184e019803105e1184630980950c21279e048808d0c2d278e0cf810a93bf2b044bd8a9693a729a407a8abc92af255c4e9877493b7150c0b9853e93af041418b49d38eee0db4552859b154525de00f8976939b01b40a34983808a010c358495d83a625724bdc1e5178125de070896985e20bbc13981f692af255c3ba495d84ce07d24abcad70b362b524aac1e3176d00964df8024929b269c4a64945934625124a1c99b128525064c98940927f271c49f493d935e24f249dc9c3127524e64dd8938926f267c49b4931931e24c2492c987124924264db8908920f26cc483490593162412481c997120523de4d588f68133260c04c48ef930223ba01bc979006d222e013888a809702740254049813a0122025c0390095012601c8048813325ec04c401d803a026200dc01b0131006600c8098804b282c012494d93e600924a2c9ef0049250e4f380249283277c012493f9426009249ec9fb004924ee50780249273281c012493793d60092498c9db004924964e980249213280c012490793fe0092482c9d70049240e4f1802491ef27dc01248ef939a0092047c08f004902360468024808b011401240438086009201bc0370049222e4bb80248123024401240418082009202fc88b00bd00464458010903b222c40e408591ee0212475c8f711dd230e47b88c28fb724c43ed47c392621f0a3dfc9310f7d22d649888b48fd325143f447bb928a1eea437c94510dd20964a288248ffb25143fe47f5928a1fd2334c9570cd1239e4ab892491c7255c47548b192ae22c2420c9571081208e4ab88228fe7255c3f9488392aa220a41fc955107d20a64aa88288ff325543fc481f929a207a470c95d127502ee4ae80ba91bb2574471487392ba21ca3f7c9690fdd137e4b484de839f25a40e7488d92d223823efc88d0fbd21e644688789017223440548c79206239a45dc90311b912ce49b84b28e87250c3a148b992821d0a40fc93d0e851fbe49c87428fdb24fc3a14669920a19a23f4c9070cd11f9e48486688a43231c29044df9176137a259c8b90965073e40f81ce81771fb405d47df8fde02ea042c7e901091f6e3f3808480bf1f7c02f47d98fb2017a3e1c7db00bd00463e180108f7f1efc00847bb8f7600425dac035176933a600e8ce899cf00746734ba180762e825cec03d1739383e0228e0e9cdf0cc46ca4781803a1e02702c65f1c0936361c78d8c99df1e8467740fd807603f2154c0a1055106ae04f81aa835b027c0d640d78056035a06cc02b01b107ae01681ea83d300b40f440ff807603fa07dc03b01f5083601e820c841f00f41074457807e115a22dc03f08b5116601f8458885b00bc216442b805e10aa217c02f085d012e014804a809300a402440db8056036a27fc0a309fd13f605184fc8a03028c28040d580560352736c33d10e12f563cd8bd49bff02a46ff4cd58d663352671c04519c533ae01a8cea99cb00d46724465808a1192234c04508d1119e0228466887f00d421f450d81521432284c0a90a11142e054850a81cb00c407240e78062039a159c0a705650ac605382b0856b029c15a41b7814a06da0ddc0a5037506f605281bc837302940dc4ba9808a2ea2084c0410211042e020810a821f0104087410d8082043210cc043043110ee01a843a81d300c407441fb806607ea10ec0430439086e021821a887b00d421e4443806a110a0fbc03303ed07e601981f883eb00cc0fa4e29814a38a26f2c4b71bc90e7601a839c9cd7118c3584e698ae6194a733c1b507f1139e39984e70e7539961918b949cc7256c3a54857929a)) (q (ReplayFast.packedGroup 6 0x3aac6ee42638a2e33144b6897d0a9e03ac76082631d8e35cc7544ec78ec629c275fc1e50572145c2918ebf0fde22e44708de311f6214c45d88c712d6153c5e78ea49d8b1fd43ec4ea583123a2c01f83ad0f1a136c3ed87e10fee206c76185830c5204b47524ec3857216742cc87d506d20b846ee80ad065a035a75fc65f1d7e2d6c1d58af915960cec3ad86b716c93afe32f8ebf1d831d8c5794ebf9d760cec3ad876316aa3af635b8b5c9d770eac754c76315893a961a581ab065a3772745c0a3013e18b2450c33b0eb62c0422886b716811f363e683a5114128ee51d801d0032006c47b4be19202153422cc6250812133c297852d019611ac2538458914322845f04df5857223825f0ce871be9228675c8e8711422c945908b230f2214442cb8ea512d5228645088f99d3e2cf2450c50f114226c44fe8b3f154e165c15c879112da25ac4b888cd12fa207c46e89010a5a357c2a684090b021894250846b01963aea450c50f11422a944c689d90f22165c4b6896b119a25f446e852d1abe15342a78581084e10a421080ad1d1522863c882b90a1e25b44b588cd12fa207c46e8be10a9a3ac42cb858109aa22823e6c7cd1d0e23e46facad715a22b6456a8ad30b2e3aa460b8df49d2f3a5c0994ea995a22b5c56a85110b2e28944f088d711fa25ac2a6854f0c4a18a43c8878d099e05f414787db10263aa42c188e5119a37d2754c17d016a053c09948f99d0e23e454f8aa5154e26344ec8a1d15462a842cb85111d7a305c46e852d0b0616042138429084204bc0988e8b0a9a22ec4b887910f1a0eb41a884d716e2238433187b69d17135475488e1058a3a2a754c65f0cc63aa275eca9f1542144446b896b0a9e27bc0758a9704c62a6a47cc8f91d732c7c74dc7631631377e26a8ea909021094252867a91f30ae474388f913622a2c4fe8a41167e2c9459985970a2e3a6c60b88dd11c214b46af85830b02100c06880cb025e128475c854d1bbe3aee26a8459885a223c44c87b30cce116275cc8bb10fa25c447d87911d6f0eb47514ddf8a9a153c26a846b0c4a23ec607879113de0eb46ef4eb58ffa1f9274dc5170b2e29044fe883511ae23f44b5854f0c521e444f780eb034a05f41d68ac115de3a8c19d83f7065a045c18d82a703fa08aa47cce871d36144447c8a890b2e3ad460b852d084e2a0275aca850a22235c4b5854f13de03ac53d826314fd3ace4f78e8991c225aa47cce871d1223e4758cb491d5b1d8c5a148f98a220ae42cb8ead11ae23f42a6854f0c4a18a42678bcf02fa3ac4190832d11f2160c47288cd1142207a47cc17d025a04c40d588f901f53ac605184cf007e07942888eb10cc2198c45088c911a6223442e85830b0237740968131093e3aaa450c6630cc2197c01f852d1abe109c06588a09d63028c0f285110572207c45c874311ca30ac42e85830b02357c6ee812d093e03441b48eaf83561f0c40d4ead8b2e144415c8c1711ba23845f0852d1abe160c2c0865f0cc2198c213842901a60344065812f1d52153443e88fb0c4a18a426688b58356120445a881a9d5300fc26a88a188b200444504e8983ca14444d38b2f146e28d44f88b230b2e2ba475288fd12d627bc3c88abb075e0eb419d8ea3065a3a22752cc170a5a109c57e4e9b9d0e2cc45438b3d16423a6c750c32d14d13a7e3b18b369d372bac28781e5147626ac51c89f513523a6c41a88d711fa25ac2a6854f13de1e443c680eb157a0ebc1d684db067608c418d88c503fa089411482a707ee0fc40d28c2d0c5a127423784fc9d370ae460b835511c20b7c6ee86610cc6034c06583690f661f542d48e93885214b2745c48111671eec45947cd9d0e3a2c58e89c1168e2a4c5068b5116762b845b38b2d155e165c28882b90f9a25b44b58971119a207c46e89011d52357a3e6cae115ee0ae42cb81e514a2283452989c313823a9418f8a7501a21f32745ce871d162b5c56889e1144a2a6456a8ad30b2e14443a388d51292251c4a88c1711ba21f460789011abe160c2c0854f0f22189406980cb1d413a2e7438e8b1d260c7c3a58949128e254460b835511ba21f460789010f221e341d783ad1d360ae46018ead15122a2c5418a1913aa2a1454385171d3d3ab63c68355182e3ab458a8a3113da2c445878a6503ca145c2a682df11c2136c0638e9d8cc23a72756cead01a20b7c0f28b3f164a2ccc2cb8d5e9d5b274450a8a6b1d4629a2755c36917013a4e7498b1d1382270c5298b47152628345288b5116762b845b38b2d155e165c28882b915ee3a944b6896b12e2233440f88dd120214bc754c6610cc6160c31480af02a203443d9812f1d4f20540d54ea5857214442cb81e50f221e341d783ad1d120cb475188ff11fa23344be881f11ba14bc2a686610cc6160c05784db16e53a8e28885970c4a18a447987db103606ac0a781570b0614bc46688e49d131e4475188ff11fa215c46e8e891bb93a8e3c883ad075e0ae4312862911e606945b883f311620d9c6168ddd093a214c44687ef0b0219842404e939d262b5c56889e1144a2b5456985970a221d1c46a8949128e254460b88dd10fa303c480852f0b0616042a787910c4a18a40ab80af1d43060c09984cd051e3a5e6418b709d273a4c74b8a8915162a0c53c8a85150e0ae428b8c9313aa262450c8791075e0eb43a38e9f8b2e) (ReplayFast.packedGroup 6 0x3bae0f2832f06aa0b6c1b382df0a923a2c7778ec11d8e011c73b80c704520a9c01e83f5034a32bc09387e50ffa03fa36ac6d500be24aa75dc8c71e3e3aec7758b6716b615ac6548b649dd73b74775856b19523bb275dcef71d762d9c57c8acb0ad62fe275dcedd0cbe079415c856b0eba0c7c6d3896b0f223aec19d8ec09e4b1d2460889ee9e4729145008b849e4307946d3c90d06aa19e46d382de97c33ac45f08f1f8bd623e277ec51d11c13bee0d5862e9dbf08141008b7297c33ac45f082631df62ac45088a55152a2d9c1978f1f16b61d244a4894f128e25441aa8c471152303c64d89010f221e3467083af075a1bdc3f08b7116ca2d8436b89c514aa2cf43358523161a29dc447832f008e3bf427b84fb0e6e3b0c15386291dbe39da78fcf1f105a1e3437b86a90d562c3423181fd1e2e1d1c4a78c4714ee011c11582a70e722d9278fc6b316c93bee77d8ecc9e2b166478c4efb9df63c544b68c990e8e3b7278cc4fb0c493c563c8878d19c23bb41d783ad0dee3b7477787471292253c4a88355188e22a464d89011bbe0cbc6018e8b0dca19ac29187631d8e2cdc50280470fca1f845b888931dfa13dc27d87371d860a9c314822d1dbf06a476f4efb9df63c544b68c991e323c7c5298af716c627cc3728c7d0d0a3c5c21c873b185a0abc70587889e3f1d2c68b832f14b13c665ac8ee115193c5677d878d0dee3c5435484631e2e3c647764f1d8d121a1478dc27503e93c6637287309e2f33cc2844f158f1a1bdc4db8a4715e23bb437287310e660abc7058cf3185a1e22789c53f0f1210e46164f1192da3264787c74716c53c361b481e105b53b0e3f9859d0c462e0c09381e11d853c1e116822b0382083a77ec6250b3210c277dceeb0d663bb25f0c2630ad61d6435c8be116c93b5659c8eb78bd62d1260dc51f0a3a04bc5b94be18ad61d643b184598d722d72131ce8704c619ac60d8459163e2cf45a48ab1142229544e28b2f152a143c2cb82b917c21e444f783af075a2b2c57c8eb716ce0cbc3a5894912a2305c480852f01a23a8a75bcefb0be52f86287896d12e223344be8be1103d116676a8e8708b22c3c5968a85146a27c45908aa1164614442cb832f0e9625244a38951182e237460789010a5e160c3c880d1025e3ada22cc76315563a1c76a8763166e2d0c15c866b0a2e11643c883af075a2c645028a491dfa2d7a22cc51712da25c4466897d1932207c480854d0a9e1d1c01f8bcf163a165c22c4efd8e8e165c4a88e6f12023a8a76aced51d0e3bf47834f0b93de2a5c2f98a9a9e1327bc55f85f315d93c1e2b887589e0b086401181d117593bf635c8aad0d723bf459c4f0397f61e3277ec6b9168a3bee28b86b91df63bf477f854c9dfb235c60b8efd16363c0606885970a5d3bfe2288b089dfb22ec43e897111f61e4474583af075a2c6c5048ea29df71ad4752c6b916ad306e1318e871d4a306c59e8b2f0a2e3be477d8acb13de25b44be8d7314ed3bee2f98af89def27bc1d58321040e3bda77cc6b916c93bde6d18e809deb0eac5c84c1b9d0e3b5460d8e9e9de70eac1824ef189e2119260dc5171dda1b9460d86b90d0a27cc21c8ef1195214dc3c48763185a2bca778c6b90dca1a1420b8eeb1dde11442a688db117622a44b884730f1a13dc37b87309ddf1d8c5834eed8ec62d72775c76316a93b9635a86a89db71ae43434ea58a46098c3358e871db62cf45a48ab116ce2cbc54a851705720cbc3a58949128e0d5446e88e1181e3a9276dcedb1d993b7e0f087d49db73b546ef8e871dca3b7c4b68c991db53ba621b84149dbf3b7c46e83550cd63b7474f85231d5a3a961978c030f220eb41d7878d0e7a1d2c4a3895110fa24042a6854f1d1600fc204869109b63a943f281db0fd13b9615c8ee515262a1c28b8ee791c23252772c2b91dbe238428b8e9e9dbf252476dcee11db9098e13188c796a61f363b18b4c84c70d1c3e685231d0e098c4638b3d16922ac45b389c5165e2a5428b8ee103ca3b7a463ced51d9a3a1c7568edb118e3a7a771c3af1db30eb45c248c78572145c3f78947118e1d1c54948c78572145c3f789470a46079477089c10572145c470896b0f2222e446388bb0fde214c47d8ed91bc53b86197874a9db73ab47438e9f1db6377a76fc949128e25441aa88dd10fa303c480854d0a9e3a943c84edb9dba0cbc3a58c111db53b763b18b5e9db7079439e85230ec61e445af89b9065e1d2c4a4894712a20d5446e887d1202153476ccea50a9d098e74382631daf2cbc76ac76316513b4e595833b1d562c9a131c26311f13b263eb82a89d571adc3ad4e89857e3a22459c75d06762982131c5171d62098c1d28ec91562284452a89c5152a0ae40f28cc512da215c4be881f0a9e198433188b30b3a16647558a769d933b341d2851705723b246ef81e50cc619841d28517198a25b44b888b310ae25f4480859d0b3215342a78e8b007e2f3c7558ec684c7098c768cecd15613b3e07583169d9b1d8c5554ecb82622e02131c2631d7f2a546efc763151d098e15c851703ca3afc1318cc512da207c459c6630cc2197c28b896d12d6243c4be88dd0a9a153c2c18581007e2f3c09888b31bbd098e15c851704c63b26470896b0f21098e2cc859d03ca145c330866304c6284452a89c5198a25b442b897d14ee153c755c32d01de)))) (q (q (ReplayFast.packedGroup 6 0x26141d683af1f953f466ee8f0d1f9f076c5c04fcd8a3602d42a74fcb8e9625241aa8f0d17062dc42f78fb09f9310dc29f41cb8396083a7e3c2b91e1a0b743e180af102604d27e2c76916bd38de71b85408a43002c00785209f6325b447f88171f622dc27e1cba31e653ec647981ab0c5911c613184711f623eca79fc8571e7e0b727e0c2b906da1bec1448b4516820d5c35b887510f2215c4b28ddd12f61ddc0ec8d9f167d2e1e5c38b3e9f7f0ae44af895910ae207c44f835906ae0734119805903c204d406582e09f6f0ae41b687db0fc2204c7db8ba70eee16cc2da87d517873c3412a8bc310a53ede15c895f12b2215c44f8fbf06b13ece3b48b429f6316ac5d38959181e1e442f785f10f1e0db415c889f06ae0a241ac89631202257c42b88cd0af222147db8fb1143227543ed8b71102604d406982e10a5e070c7cb4fb1919a3edc3c885ef0be21e3c14488570af20ae47d8832d142a27447d94fbd81a60b827d9c7db16e2204c7de4fb1919a3edc3c885f10f1e0a2442b82b91bba3d8c78682dd03b63eca7d6c5ef0be216ac5d3895f19323eb47d88a929f5b15e47d64fbf85723d8c16e80cb02693eb62d58ba712be215c46682b906da22147d6832f141a29445b88c831f6e3ef609a80d305c214bc0ed8f969f6f1454065852e9f5b16ac5d3895f119a22144b1890112b2303c64c885705720db43a58ddd1ec63c3416e8a0d14a2076c065841e88e3098c1d783ab1f5a11c45448abf1e6a3eda7ddc91d0fd93ee632f8d989f6f2a2415c836d14d6034416e885d12ca2e9c3bb85b30b6a0db415c82dd10b6326c51e89ad1f6e2cfc3678b83102e06b46678b009f6f2e1c57642d98bfa0b62793c4db0a992e1e79685f290d717f45c38ce088e30eb41d583af0af20db42d58ba712be25644b188cd100a215c44f8c0f12023c9c7db89d5131228643a282b91ee61f845b887e510d6320c3fe833501a2344417085351abe14547cb80ff03860d6c09a81a9150218bc23881209f6f0ae477582dc9e4f3edc1968a611f6e0cb42d58ba712c624044ac8c0f12be215c466890f075a0eac1d782b906da22147b98a1513a229745b88f2714da079417080cb1f713c9e79385f29f733e74294881e9f6f16ac5d3896312022564607895f10ae23341d683af05720db46008ddd1ec63c3416e81db01963ece0688fb29f6b22cc52e4fb3942a274420f4fad9f5a2a2454985ab174e257c64c8fb19a2e29627d6c3ad075e15e47d689ad147a2d1c197874b1f5f0cbc15c836d129231b41aa8873174e1ddc7998ddd1ec60b7425881db01961f54406883f026a08cc1ad4fad9f4a3eae1978fa9865a29d27d3c6290f1a18940d284d307e60fdc3f0826f102a0e840a681aa9f4b16ac5d3896312022564607895f1932215c46683ad075e0ae41b68ddd1ec63c3460082dd03b6032c3a58a0d14a2107e20f8f738bde3dca20fc7e1083e2dc27d1c65f1771107e3ea841f0f6d3e864588b709f3f09541ad47b99f3a1fbc33c82c50f713e7633186610f6d3e6e2f68f669f3312b42984f978a2614543db4f95999e2c327c9c0b501fd328642d8c9b185621644548b9701a2011c2138f811942333a7c8c1d504893e3e430896b060a1e44625c0eb18953e3620b8cd69f170cc452c4f899f0e08542b3860d1ebd3e1e10a84631ebd3e1621385309f070274050822c9f03109c296873d17713dfe141828d04493df61448b849ef7100c4704f7981a2298275ac5150196364a20fc513083e14b207ec3051ca23ad407e4f778a5a3dd620b868a9ee723cc312446b88d618b27b8c4270cf53dbe57786b915e93db60688f6b884e14d27b4c6e514113d9e287854e9ecb03d452c4f6385720dac06982dc84c7098c3b28f4e9ec31bdc73b8047050608a45b881fd17061ac421284fb088a11da7afc01d0032010a7aec2dd02a20d627adc04704553c6e344868503a23c6a7accc83108208cc1ad80af02693d5e36b8f509eab1b8c3454f53808e11f27a8c6b30d0d3d3e3b48b609def079432f8da10df63bda7a6c1e5174637727a5c1e50cf53d261448c8a84c7098c7684f47917a13f27a2c6650cce2dca76cc5110e9625244a38c1711ba303c29685830b021e443c6812f0942135c76c4f438b3e3a4a7a0c6ff0d51098e1318eb09e7f03445354f35865a29aa784cf091e5b1ae45a2426384c63cb475f4f33865e3c3615c8f0c9e630b7c294c73d0a5219e2796cf2d163e2cf42f58f310f223ccc53b4f318b2e14444b688cd1a2229da796cf2d1e623cd279ec4fb08f93cee201842c9e73076c0f08d309e6f305416f4f359d3e1e4474d8ec71e67165c28882b9065a034468888c911a6223442e858306960b7260fc0d1183e3442798c5eb1d3d3cb67968e9e9e5f144c28a87b29e5b25b44668e9b0a22165c6888ec69e571ae458d4f2994da3c9e35c8a729e3f14442cb8b929dd7034452c42639d62098c7684ec39cee296a75dc51f0f752f8619d8a9707563a041038aa919522ab2131cbe104c63afc75d88c71e3e079419782b90e9225241aa89511202326c4a38c0f129e311c3c889ef074a0ebc1d68eeb167a3b0c57c4ef78cf22dc42578b829d872954508832f05720b6c1b38c030a4629dc58680471cee0a9c1fa81a5195e18b43148b710fc213ec7614da786aa0b7c06288dd0a82369c2ca873d0b05) (q (ReplayFast.packedGroup 6 0xa242f88135102621141194fdf8af20ae41b68ba70eee16542d78bc31fbe3fb43c8896d12d625c4402885710e6240460082dd06b22e0c3e180af1f8e22fc3fb8ff18102060c0bd80d70c5a049c02384fc9fdb2e9c1b6861f1fda0be617c89849fdb046c70d874b14193ec67f58fb09fd31f543e187d9101a1fdc7e680d7026a0b840c181db0aa6153c20387ba9ebb39544af895910ae227c7ae4fb193da28c44d0857905720db45328f6f1d8a1e444b6896b100a215c6368873174e0d642d78fc7030605ec093804715f53dbe72a8cc31c953b162f785f105720db470d895f12b2215c44f8c0f05ba0d641ab878f018e3d2270dc5ef0be20ae41b68ba70eee16bc5e18b830fba2dc44948e1b0f1e25b44b5885710e63f1c1ac4e1b85720db414483570da621d442b897a97870ae45e149339d8a035a0e5ca31134215e458e832f0e96046e15c836d1292251c636835510e6303c5d38e5506b21e442d785f11f8d0456238857904c60ebc1d583ad03962a0c53d8a7f1c362a4c19d85f30eba15ac52c8a85150217b47f681150b6239540d48963120218a208ac9d51432046c042893316e217b44c482b906da3fa44af895912c6215c4be8c0f12021e3478c8b83022a0b840f38fb0822b04542a984510df93c662d78f18823717b422684f91ede1e344b688a712fa11ec08d85529fdb17b44ea8a1905720db47f687db010a2dc440988471fe2392c42b8db49fe30ae41b68fe912be256442b889f1bba0b74063813506b63fbe0e1825104653fa64c48a1906da2e9c3bb85af1fd22e0a7f6c5ed089a13e47b7878d12da215c453897d05ba11ec08985529fd31b3c7d8ca910d722a2a7b7c6f91e532a4435b8a8c9c3715e47c5880e81f7154c2a680b701f5203e4c48a19075a0ebc15c836d101e1d2c4a48c6d06aa21cc5d38e550eee377416e85af04be031c3e187d50fba204c41f8929026a1b4c1ad81df0465203e4ea898914320db43a58949128e25446368355181e24045d38e550eee37742d7825f1fc9072e238826303963dbc7f683ab065a0c7c52e822393a20eb41d783a505720db43b8834711661d6c4b98a1514c2261453185ed0446257c4ac896310ae25f460789011f4e16bc2d88fe51c3607843f982e11fd2035a111c5ed130a28541d683af05720db45d38e550eee16bc7948b831f62215c4be8223101e386a111c7dd125217b411186d29e531b3c7944fed83963fae1968a649fd302b428d854e9fcb2e0c43c8b709fc71b3c7dacb1516363eae35c85f29edf098c2388fab03953b4e06285409d5f07841704e1b902e2dc40d584f90c59088e0f286cf05c22e0c3e18b710fee136c06b80ad0aa5072e7e583ab074a072c04f809d014228a45188a2106761d742b58a15146a17b474588ff100a20dc0938e1b0455072e1d583a50af2072c40288370446332c01d8039007a27944ee8127067606941fb82a70455332e1b682b910ae0b747258ddd03b63c3460083ad075e332c4ac8963113e303c4808fd5075a0ebc15c836d0b5e3f9272cc3ad075e0ae41b685ef1fc5332e1b682b910ae392c4bd8f0d18022e9c3bb85af195b1f7449486d290ef076c119422390ae0db415c82dd075615e411189631202274443b85b102ae18a42f68a651f6a25ce2b58a6690ef088c4b1890112b2303c44f88571e1a0ae460083ad075e21dc43cc5ef1ee623cc2d78eaf0c5921de1b688571bba076c15c82dd1e1a3f8a111c36d10ae37740ed82b905ba3c3460083ad075e2e9c72a85af1f8e1f545c187c3107e205c3fb81ab01ae001c3f085ef04660d6c43b8879120225cc65641cb8af221d447f895f12da2e9c2ca8fe110b2214c42d8b97188e21f464d8fe9039600fc01d803913da049409380c50c3e37a42a989f0839700045d385af06da1ddc72a85791cb2072a000c02b0052000409241cb8f1a21f41b68777174e16bc2ca8e55075615e405c88f319c2136c3168f9303961da456241cb875a0eac1d783a506da072c0f086cf04b620a4769855301d6045c6658222905315ac62a875d06763dba0e5c2b90faa1f743ec880d1052214449482a90da607940e58ed30aa6153407781170a3204d411187bb038e0d6a769ced315d1072e2b5853f082e08940e586789f271da458c40b9875a0ebc3ed8b71102602e272cc3ad07560ebc15c85ef0bda187c3ed8b7105f2204c3ff8b8304aa0d6c09a8f931cb102e65d385af06da1ddc72a83af05722e0c0f082550d9e096c1ad81350172002c00687ef0cd21a4c1124fe98ed229c27f0c95f057230047eb4fcb9f96257c64c8fe11fcf1d2c5284fe19f96257c42b896312022564607889f1932229c15c874b1fc2392c53a4fe18e960db46ee81db05720b7478685791fce16542d78fe09fcf28341d683af05720db47f2cf731fc73d645b84fcb974e39542ca85af1fbe3f2c42b88a719323f867ef82b918023c341b682dd018a2e0c1d683af0e962c745068b710a8a105c58584f914ea031c0238fd1088e11d27efc2b906da29445188fdd813a028c3a58949129e0d5445482dd018a151420b8fd988fa28b27e5c2b91f963f640158029000230047edc85b193604927eacfc71fa93f662bc8fd710ba254c3a58fc49faf21d45d385af1caa0eb41d782b906da37747868fc703b63f563ee835b1fa7211c1194fcb974e16bc72a8a7513a2) (ReplayFast.packedGroup 6 0x275450c831f06623e9a422c5eb063e14446888fa68447004408a8263065a088c53589c914d1088e008832d14d60044196832f063e04541318b87108a2f7c4e88a690b362e9c4b1890112b2303c29183ad075e0e943b883471d16088c7d389fe97bf004418f832f065a098c08a8b87108a0eb41d783a5068e1dc473f8a0d14a22bdc5d3895912c6303c4808fa6970f0eb41d783a5068e1dc44508ba712be25644b1888d181e240453485eb0f1a2e1c51889ed1f4e2b9a5c3c5eb119a0ebc15c8511103e16042c184d7081a04b445ac52d0c52189425388b4914316ac7204011822a0ae4131836d00222a2450c898913aa2a1c2cd85eb13922e9c1d783ab075a257c4ac896314f629fc42b897d1932223460789011bba0b743c6874b15260cec4508a830eba29642b58629150a044474c48a18a22032c40f8581038a3fc2008c1150572098c1b68011166222845c3885310ba227c607896506b21e442bd8ba6970f22845c38bdf16260ae41b68ddd1e1a0b744bd81d903b6031459f8f0912b2303c3c88f2d18aa3a1a784cb31147a26b44fc82b906da0d1c4ab8ba70d9612c42ca85a70fb237a47438b230f22145c4b6896b103e21cc1ac868702621ad43dd866516812f7e59882b906da16845d38f3f12bd2e1e5988b471a0a0db415c8ba70e9623664a4894710e6303c1ac857b0f21228659883ab157e2bb4414833b170e2c4c2f9875d0ad63a1c5918b010a2e236459f897b168a214c4508bde91b31ad47848b4112da114446c4b8795da16845d3895f10ae25ec5c34829968e2e8c5a38d0506da3c345a38f4d166228f44d6834712ae2e9c25885a71959004608a8263105227244d48a3902361d2c59d89c9147227d44d48f5d0022148c5348ec519971e444b58c6d000d20a60088347075e0eac1d68fb71052216442e88a912ca255c5d38e550962166c4d489f514722af4575833b14d21d742b58aff1642011c42a8b831ef920a60088fb7075a0eac1d782b906da30046ee8f0d05ba25ec0ed8ccb0b3617ac5d3895f12b2258c4be888d181e24047f08f6f018e17ac7458629093e044401f89dd0aa620a44f84fe1974e258c4808959181e2744753ce8b1ee618a43f081571d4d332e4fa8a391fc2332c5344fb7875a0ebc15c836d198e166c5d3895f12b2258c42b8c99111a303c4808c011bba3c3416e81db0e9628345288a751f6b3dbc063849f8bd63dcc3128b7117061edc24f851d0b01331e59d8d05147226a45d18d031fad004615c836d002227244d489f514722c442d58ba712b2227c60783570f1e1e4464b82890be23eda4e4c59b0bd62e9c5ee8790883f16ac5d3895f12b23264607874b198e1e42008c3ab1fea00445888ab915ce166c5d3895f10ae25ec7da401185720db42d58ba712be25644b18857111a303c4808c011bba3d8c78682dd03b6032c20f85eb0a221e342c0881f09ae10347fb8481116e017c4e480109fef127c312441f819616ac5d3896312022564607895f119a0eb41d789f51472107a7facfa516222c747f9c59b1f8d3fc626b840d16e5060e0c180b502693f1e6828ba69f83011c0934fb1850208aa7becb711e6b13e4226847a991706240bf812688e306147e34287850e08ca08ac4710af2098c08a8a891f623cd451e89ad13f20ae41b68f7d168e3fb44af895910ae227c60782dd06b21e3c3c88c9702a202bc7e0818719153fb615c836d174e1ddc2588bc311da05540af83591f9b0b7442b88749f633cd457683ab157e28f44d68f7d168e17cc5358b01008e015c4af885712f63cb459f405785720db45d3877709622154476815b02be392c02b812891db16dc3e188ec90ab0784786825b10aa08b27becd0506da28f44d682b9174e1ddc17c815f1e532e8c16e42f9896216dc4788fc300bd045623885790572098c1b6811505f22a0c50c89891efa0c7c7d8879112da25ac4be8c9918da21cc5d38e550eee0d641ab85af04aa1f0c4098747152629641918a7f14f617cc3ae856b150a2a047e681350306154c2288f289fd3006c4824fb1863e17b45428f8b18c22a4a7bec98914320ae41b68f5d1efa1e444b6896b10ae31b44398ddd05ba2e9c1ac835704a2070c05785af0fba1f0c4238813026a01fc1194f7d9eba275450c82b906da17c42f78f7d12be256442b889f181e0b741ac83570f1e02bc7a44f7d8bda2a142f785f10bca3d744ea898914320ae41b68ba70eee16542d7861d1c361d2c549856b1bd214fc2af80c5082e111416e8a8110b222a42394e1b857225244a3835510e6303c6ee83570f1e097c7be42f985720db47d882f9063e0cbc19688450f2225b44b5897110ae25f4439890106b20d5c636857905720db45d38e550eee16bc12a8a7513a21d744b98e8b130a3fa26f6c01b127521162f68a7512e61d7217ccfb10af20ae41b68f5d1fbe2114003cf5d05720db45d387770b5e2f0c003879112da25ac4b8880510ae21cc4808c0105ba0d640578e8b17063fb43ec4007974e187c2f685e50b2a0ae41b682f9000e027451a8de91762285406280eb1bda049a003cba70c3e17c41b68777178616bc7ae82b91c361f0c003803b0072204c09a89d106b2049c40288749ebb0ae41b68f5c9fdb3f1c45f87f51fe13f7e2bc82b906da3f7c422c95f12b2215c44f8c0f1bba3c3416e835906ae1e3c3c881db015e))) (q (q (ReplayFast.packedGroup 6 0x2f44c449bf85720cb47b785ed0bde17ac2f28a09137a293452789bf16563b142b5855f17620eac77d8445158e04144c485950b8a17245d380e500e2257c2a1824f114e105c5c18b0909f611ca20cc0a3013e18aa003c011022a107c00384190f4a0ae41968f6f06da28244de8a4d1672166c4e48ba7075e0eb424fc95f12b2258c42b888d181e240416e8bc11e1a031c0ed849e800f04540088007083121de43e88a288331e9453940b990ee0d6a003c579022a148c20f836d05720cb47b780b912da25ac4b8885718da21cc4808bc118023c345d3800703b616bc1d783ad1d163f5205cc11500221e945048115083e00443d285790f1a1e4415c832d06da26f45268b09008e02e442b88a717820b7479681db018e3bec3db8e1b08323cf205cc87512be3f5c42c8853188e22a479680b89d5f143c2a64e7f911a23ea70dc32d196e3c345c14be185720da4757441f8022107c08a49898ad637a429f8ff901ca103c2c9806d0ed2203e2748494883f107c57c879715e9107e3d2879b16c9046e36b8684822b046c08a8a931f522d1c549836d057226245f08b1d083e16ac5d38959113e303c1ac83570f1e203c3c8498994a228344e08b4715260db415c8f61167639fc2f589c9174e0ebc1d6895f12b2258c42b888d181e24045e082dd1e1a076c7da8ea690531edc77d411b822a046c544832f1f6620a2407c2891f59046e08d81cb865e3e2a08dc82d022a046c0e58ff3150d072e4ea8989143215e44078791192e17c43a58f5d06da25246368ba70eee16bc70d411b822a331c08d8be11392072c5884cc78b563f1a5f0cff51f4a3f2a08dc11517c217ac7b08cc70e9626a451c811a9ec3148c7e58f5d0a463f2c7ef4be18a461e447e58ff3198d098e2ce8f60822b04544b68c9904c62a547708b6684c70454008826317c225b47becc991dc1045608a8f7d16913e3e0238ccf024e031c07f4f61825a160a45ac5830946162208ac011116a045453b8115152a00443d58f8f1e9e2cf41978d1712920d5465b89511202255c4e28a5514221e447b08b5b19c23ff27b0cf6116c13ff677d8b831e2a2c327b0c32f1a2e25241aa8cb7129e22a46238957138a2954508878d0dee1e441d78ffd16a6079458680471e5a3d827fec6d70d661a143548b0d082e11147fdc04708f13f860cd80c2822b004408a8be09f87011c7964f0b842e1ac2601c0eb0249102607787b70a322384204854c822b3e3c0088765022a0cbc3c883ad0f1a004468b89571292253c4a88355188e22a44808c03196e3a2c7858fc3008e3cb478a8fe09ff3059405f80e49f1f17ac7c78ff19e9e2cf27f0cb8310963bec154803d04553f0e572879f16113ede103874916f63a027d3cabd1dea2cd27c7c5eb00221d947854ea385723a8a7becf7d00213d2615c82dd06b20d5c06581871e913df6576879f16893c2e575879f16713a8e1b58e489b5b111423d8a2c9a43076c16f4cb785720dac6904c8f8146027c04e862f0252201447f4be195221e7c53f4b87865e1d2c2f48f6292af0cbc7e148b596ce098e5b1879f15ed045653b8a610f3e29ca008c263002229e45528115153e36b4551859b196e22d44b6896b12e2218c6cd890117c122d65528aa30bd6166c50e89d9131a0d1c4f787910f1a3c2c54b83af075a2a6c19d88b50eba2a9c2b58aa10a2e323c4ab8779170e0dc47514cb794f22abc6498aaf196e257c64c8d7714b532de5528aa30bd61e441d683af155e166c50e89d9131a0d1c4ab877904c20dc47be83330e9232dc4224f7d955e28744ec898d099a2a9279fc36f0eee09541ab4efb875e0eb45b84be198da28744c687790eea0d9c1b7837115363bec52d8be1154218a431281a5034e12ac5c18f3f1efa2a5c15f832717293df650e89d90be62a7427c8aad16e21ae435b8aa71552197c22882050d393cfe1d283ab07e60cec54b4be1953615ac3ae831f17c13cb647984db08f53a8e50e89d9131a1b3c7514f098d9e255277dc5e50bda2a842b58bb10eba03ac18f8a9b06762a5c779c2bf1de53a8e5c18aad16e21adc6708aa89d3b1d1c5574dad8022088a422c791075a0ebc3bc87750c4a3dcc1b784ab170913366d68844822b28744c68aa514f20d1c2d58223154617ac2888115155e3a744b6896b12e231b446e890112ae1de42c1858104c212941b8834d00be207c45b840d090213343124e9d9546144455285eb0b5628744ec898d068e27bc3c8878d152e0ebc1d68a9b116a2a9c64789570ef209845c3837106962e0c2c18b71111a23ec7b94c8f92be256444685830b0204c41a884d71d3a207a08ac5110bd616ac50e89d9131a3a8c647896d12d625c44668c6d11ba24043bc85830b020dc4097834d022a207a751c5110bd616ac199874b1b2625240678c6d1db20dbc3bc4c8f8bd61e441d683af143a276475188fd18da323a25ac4b50a11323e1d683af0b5628744ec898d0ef21dd41b78371191e23fc4b688449c830afc7c74bdf943e006400e801b12612e1e3668aa7116b3eac55648459ee61f847f2881509563bea111c769155504562068625099a22d2008c115068e098c3b88011063e088c5448a1913aa2a1c2cd85eb13922e9c1d283af075a257c4ac896314fe23344be8c0f120221145418b87152629643ae856b0c522a1408c8e98970f29fc5448a870bd6) (ReplayFast.packedGroup 6 0x2f3e0158029179e30047ed89848d230db415c8a09137a29345398b1b16562c2419684190a1e2014023885910a61fbc4af896d188e21f43c889ef0f1a15341d783ad0d22136c7e5504386da0ae44de8a4d20821e444b6896b18da21cc5d387771e7e0d64821903f864240fa821c15509621f74494885712f61b4a820c3ab207f2b1c57a903d8f4e2fe281dc94918da2e9c1b6877709620d541978ea3075e0eb477185f91f5e0be281cd01306da2d8c4de8a4d065e40de7a68ee112ae25246368355174e1ddc7519035896232b276cc3ad075e0cbc4ab8ee1170e3ebc2d08ed88cd316545d34403880619a2819c5a50b4e3b8a818c959111a1602817c517065e1d244a3887d181e15343c684511eeb11347ba502d8a6240ae61588b8a053143c541502789c2142a812cde90a86172c811c40f087940862de85409f0b2c64583850f0f8b03447c246018f8a1802402c0470a1e034419682b9119a201442b881f0a62049416f8cb71e1a108c20180ef1f9d407e32b865d09ca142a610c427184122be5a68a71115e2c62455c32d01a2109c455501d983a14c280dc8170359406630586091ebd405e5cb87ec9ec700e401e89fd03ca08a2789c0d1199d23d62f28f130572300430d8763201e2c1c5028a49163217e42fd8f6311e93c4e2e68f13014a02a432c4f138ec62ca44dd85691e2633bc378c6ef0de1403e3b18765166d3c4e2e68f128c6318c48075015806200d44d185cd0a8d18c605280a90c621972809ceed16c940460d68f8ea01f0294054865aa01b17342a0500b807e00ec2a8404b8fa6012a804c4a71dc5401e1169005845209fc154500380be23127dec2b906d63ef2800c9491dc123d63ed8b7111ea18042888b830846167c2964fff903606b27fec8f309b211ea2a5c54b024d3f7e1978af6838f071c11940118022001c30e8fdf0f4a2a6a7fac6990e7a15327f9c6b70ebd3f7e0038aac9faf16c47eac3710ef13ece47f8db51e321f5274ec97d119a3d9c0888d5e8c3b39640038a1d13b226345528a79155e3a747d985e50be217bc2f68aa1153a1d1c4a4894f128e31b44398c4711522de4607878f0c3a2a5c74682bf060a3a047288f3f01d607fc5b887e110923efc2b3844514b6208c0238e7701da11e40f5841d0f6d18763a3894f1152311c4a48c6d0bde17c450e89d91faa1bec5b887e111ce21247df8a5b0666011c73b822b0d2e11e423d84a70c3a1de43ba836f0ce61b4a7eac2f7143a276452d8333008e3f2c7e6c283051a08aa7e5c7e10fca21243e08fbf1e0d3a765578a1d13b226345528a79075e0eac1d68fb30bca17bc2f6878b1df61f843f28aa1104621243e08e9d1292253c4a3895118da311c48e8c9b14b60ccc54e80471f7e39dc783822b1e763f2c32f81eb06de097c3bb4fcb808e1a64222844b0ace3b7c07582c7024a02cc3f74fbf8552096c7dac36f0eed3ece5578a1d13b2263455287471292251c4a88c9918da303c4808db5108a166c7d6c22315453ea61998a5a9f4b08ac114825705513dd61d683af19f93dbe49a86fc9ec3081c7404e59800e004454d8e5915613cee33382010d353b1629f8ea7882212dc21e4e598f3e2ab2665c9010c55330e228855297c30b7c29a81d91ee921e6288852c893f11247b04115818a1512003c011022a001c24f87a515d9127e0038b44839b0734119441f857216542bd8de906b203147e640b98fba211c1b682b9017108866368860800f0454003801114fe1e945484007883e0db408a82b90022001c11089c9093e1e9443c8ae70b562e9c4ac889f181e0d643c88c970f1e061c4e88a29199521e61b682b919862b9a24fc9c906da21e424f85f10bde2f842d58ba712b2303c3c789d1142a332e15c8959113e0d5c144835912be215c79e80850fb62dc442388131f7e14547cb813503b63ef25f0c87914c9127e3c8896b18da127a43cc36d05722f843c88879198716ac20c8c8f99862e9a43cc32d10f20ae47b789c9134227b47624be185720db44b6885708322c6a110c36d0572088457385ab174e257c42b8a6108330cb468042218f4a0884539836d05720cb443c841913da16ac0688ba71313330c16e4879946216ac0688c8e88330ae41968f6f0bd60db42388ba712be256442b889f17820b747868e58844326247538a09093e258c4808959181e257c42b83ad075e08846658be08443127c4b1890108322564607878d05720db44af88571e7a229c4668471163621e402d80d305c208840ed81e51f4a3cec7b98efa9e7723344488f97103e3cec2994fa59e5a14bc7cb8efa90f30ae41b688571e7a0eb41d788791b7e18a2753c49f12c624044ac8c0f12be28247534419946216ac20c4ea786da0ae442b82dd075a0ebc665c4711d4d26261b682b9065a127c4af885705ba034458d449f974e11c62d58b1a81732f0423880b8800f107c3b881150022001c3d8849f0bca17ac2f6899b14562bac574856b0abe29844c4832d0b2a17245d3895f10ae25ec5e08aef03b21ae45d7449f893e29823c3c6f9089e1e1c670449f8a460cb424f89c91995127e15c832d1ede0db41d783ad133228a44f289bf15d6166c24f8ba69ec314642a649bf8ed22bca003c115083e00443d280070bd62ce43d289bf14e53d7667185429e7b00ac01682e0937f1e944df4e5983b639624c4cbb11bd2)) (q (ReplayFast.packedGroup 6 0xae419783671f963d342698a6c8da3141c32e44d38f0a0ae4197876315e61d243ce86e50c620d9c4a4894706aa303c16d81d90d1600d461685070ca619742f283e51b7a1e32201c32f0572100c7a68fcb14ee29b43ce82b9065e3f2c37287890da214443ce86e50f1216543a4894906aa0b6c0ec8f8d0d15100e19783ad07560ebc15c861b06d60da42418403142227145a98a7701a23b844a4894712a2305c1aa8c0f19360b7c0ed87b90b2a134a346c78d19c21bdc3468b5a8fd33b8c77d84ad1f2e14c2346c6b30d521cc43468507081e10ea3dcc0d11d6a344c6c98f970ff5134e1d28a7701a20ae416f81db03b22be43d48a57138e0d247a88b5b09a61e342f28657034a3e52269c9c514aa284415c86f91dc63bec7cb8f9917c10d263d4834919b1100e1d583ad06d2120c2014349836a0d22241c32f057219ac0f287491292253c4a3890d06aa311c60082df1ec6032c29487b911c220ac42586630cbe134a201c79d0c62100c3e6832f20021e7437287890b2a1d8c15c8c1706aa120c3688af30bea1e741b483ad11e91f9e3ce86e50f1227cc70482af07ea193439d46d18b8229a22dcc2af07e9120e1aa8c1701a22f82201c32f1dc21e741a583a51292237420185950b82140459986e509051406288858289072bac4d586d081ff0eac1d28fd3002203fc4e18a5316ce2c745648af70f3a17342a08483185a0e4c283865d07c20c5c251c0bd01c9120e3ce87890906020a07fcfd3002203fc75c832f0572128c280874907562954508832f075a0ebc15c861b129225441aa8c9b05ba03148108b3d0bf217d43ed87ff103629dc65b901116191406197850089470eb41d783a506d60da41b384a30bca0cbc30d85b914aa29dc58680470e92253c4a38951188e22a46078c9b1ffa1f6c042881b10a206b4154812905ae39da2dcc79d0b9a405480686310cae32ec3c440ff865e3f4c15c801101fe2954518879d0b9a1d9451c8501065e0ae41b3834b0f121b9452081e51b4e30ba07fc32f07560e947e9801101fe3d342dc8b1f1466268c55c8ae7162a1e7437287630da20e446168e090a0e197432983e107ca0c5465187370d460a8427987128da31e743c48e09055e0fd43268dc50e6d16e619782b90022140453b832f138a28441d683ab075e0ae430d8b0d008e1d244a4894f128e25441aa88a910fa303c64d8cb705ba0b6c3c68f2d018a076c3ed90210ffe206c59e81ad08123e3a280c5cd0a82031479444b3855e1cda204c5170a9e153420484db1df503fe1d282b906ce128c2598f7d01fd12ce1978c84894725e44e58a1113da27943ce85cd0f12020c2a0848382d60d261fa87290cb903fe770836701fe29944b6878d11ca0d2c1b4836b065e0ae44a483550692120c77d8ee30fe622d428f851d01ae34843db4483865e135c2c28595090607947ed448394ee10be3ce84038f121b943e6434981fe403c53b40ff9dc225b43c688e506920d2c1b4836b075a0ebc15c8949128e25441aa887d193603fc09184031df63b8c1188935116a1cf428f851d0f6e076c0e78edf0df9100e4b6878d11ca0d2c1d583af09ae16242c2851f0a3a165420180c50a823ae2201c36b065e0ae430d82df03b61edc3fd41238a2e15342c4858309b6128c77140ff8f1a0da41b583ad075e186c4478fed08063bec77182310fb6224445888e311ce23143ff881b0b7206b48208369065e0eac1d782b90c3625241aa82df03ca254464d894f199e048c28080ff001a10bc36884830965100e7f690410805134e10782a90449100e7f684d709a61be44a788a912920cbc1d583af0572186c7e187e7080623823f3c61b207240fa201c94906aa0ae416f81e503b6253c1b4836b080600343f387e9112a23ac3ee8927085e2072201c94906aa0ae416f81e503b6254464d836b0ff6100c3fc503f92920d5415c82df03ca254464d894f06d20dac29f84170ff202dc09181ad102e238c4738e1b103b16e440e47f992920d5415c82df03ca254464d894f06d20dac3fc85b90ff6239c70d881d8da212ca3fdc7fb102e40fa3fcc8e911e21fe440e903f81fe06b4091488f86d20dac19783ad075e0ae430d888f1df61f6c40d81ad2086031481f8feca087254464d894710fa25241aa82df0246076c204488f928e21f44a788a90f1a134c26b84db1f86154c2a680ef0a32223c7f6cb1f0eca2c42447c94906aa253c197861b1fda223c16f9041818a40fe2a090398b9a16f459e488f83b607943dd87b3124e1f6444786d1085e12ca7f6c94906aa16542dc88e90f66076c7edced305bd3f4e0c38a909f97034468b85e905b907160e281e8830f404c008818720712f0e06881248d232b9c81e8ab8883f23b42fc8ee2830f1a4450489bd149a3f2c20f856f14e62c6c1968186883f29344de8a09083e40fc0c3c36d05723f4c1b682b9174e1ddc2d985b517861f745c189290da625ec429889f181e0d5c1ac878f192e061c1448b70883f107c1968a72883f2934504836d0572186c20f8fd392be256442b889f181e2f04786835706b21e3c64b81db030e0a240428fd2883f2c6c52689bd06da2e9c7f685f5083e2caa7e5ca4d137a2824348836d0572186c1d783ad208215bc2b68a7316362cac584841901a217f4402885b0fc2257c64d8815174e333c2da81ac8d23410c2b7856d0d21) (ReplayFast.packedGroup 6 0x230c27f8430900b28b44f48b051dc6107c670412381fe0db40918fdf14522bdc4cc9036824703fc1b6812306921ffe53687e71e9a29d21a4c0ff075a0cb40e3897b0ffe0d245a841c7865a0db415c885910a62174623889f12ca254c5d3877709621d344e08a5116162d4402381e50d9e08a41168fbf1092212c41f8b8302aa071c1ad47ff86da0cb42a387fb963a3d3458a4547857238da091c0ff024629943f38a750e9a25246368355174e16542a347e7865e29d22a3c2b906da38da091c0ff065a048c01880351386268c2a383498b2a3f1a091c32d024621744a983490e962c721a4c01101fe048c42e8953065a0d241b6885d12ca1ddc3f38ba68ff32fb481947e78b2a0ebc30d8ed30f7321744a98ee114a20cb442d8c9b0002011c2588ccf02b606b440b885517051c86023885d12a6216c64d832d1dc2333c0928ac9034a03ac1fa8e15055e07d2348c505196915fe3b48de50b25120e2b184ef19c50d263a48b0a824700447e987a90c620cb407f836d074a0ae430d8bc11e7a3c3416e81d903b6031406384032042048c1a48f510a82150c2ca85cf0b962e9c0388959055e0fd431b864d0e6e120c2af84f119c5120e19682b910fa303c3f78483008e1a44346857e8d232cb44f88b27146a1d24332903b0f6e338477d468d8bea153401f84510892113452288288aff0cb459d8a391a0a015a241caff145a27a45828afd0cca2fb441443498f5218c466c85cf0691100e1968b1d146227b457d80470e9625244a78947207631b44548c0f0f1a2e9c02b8fc32065048e3d4863106da0ae481085410b2a173c2e58ba719b201c44af8959055e326444f8c0f07ea09e4326822f0e6e0d6c37b87490f1a15fc59d40ff87563f4c15c801101fe1e8c0918acb15f2087c58f840306ce120c2b68a77165e2c3406884190a1e216c6158531084e3eac5a944838f462fe2201c1230f460eac5658af9043e2c7c19d8a57138a271c52a8a11074a0ae453b83f307e20cb40d281b5055e01c424e80d117f215b45978b0d100a143c667896d1006305c1aa85311c360b7c2138efb03b22d4c3ff85fd0d19087e2b78bf882470eac15c812306ce087c241856d080629845748ae501a21064287885b185614c420b842715de1b9435c8684880715b41b387a3074a0e042018993130e269c2f984190a1e1ae435b88530fde26cc32f89b6880715b4616876308061a4442d8c2b193629c4291832d01a21c847c28b288e432b04581833b008e300c18b46918a4622ba201c7a30d721d6c1ef8ca2843f048c10f87b906ce1e8c1d5901519521a4420189ff15e222cc3ac832d0d722bbc0f28ddd10b22e5c5f984170a7d100e3d18631185a141c32e83e10eb9048e1d582b90246120c2b68403133628ac5308ae915ca0cb4068850f0e422bbc0f28c208e431e8c37286b90f121914704873b04da1a1a201c56d0f460e941c08721080626cc4c389a7133e079445544038f461f9c20187888fcf1e8c3b18083036a0fcc19d8ac48e431ae43f344838f460ae4654848313fe2bc44598759065a034435c8aef15ca079421382df182a2fca241c7a307562fe475441238246087e2b78e9a82471e8c31890150d2240342e6878901061d640b587210cb903fe7e982b9002203fc0918367043e2d9c1978483163e3f2c53b44839dc2251c607894f1152311c4a4835512ae0cbc53b8cb70ff5087e10f8edc881310e46e3421f86ce0ae41978ee11e9a25241aa82dd043e0344536832f05720d9c770894906aa0b7410f80d114c20cbc15c83671dc225241aa8b8705b6253c45489470f3a07643728f5106ce1d8c3458483082e00d4616849d0fd2102401f803908f227a23f4c0a3013a3f62204c2b905ba032c6008f391fa21fbc3328b54843f0d9c19782b91dc225241aa82db03b630044a38c0f10fa3d3410f8b1513fa29042b48765164a29b459987f908121e3210fc367065e0ae4770894906aa0b6c0ec879d043d1ee62e685d10b8217844d18c2d15cd087e3728f510ec6120c10f8ec08907022c04487131a39087e1c983910dca1a2c01a87631ce62c62091c3ad07560ebc15c861b0246284452a89c516ce29dc1978ee112ae25244a7894712a2305c1aa8c47115224746078c9b196e1fec58f80d109060b7c5a981db0f721fa43ff81d9138a29545088f5116b6338437c84d90d3e087c2178b0c8fff1b5c5b047fb938a295450883ad07560ebc2b48b0d165e011c2178451089a1f9404287c110a20aa4783442f88f611e4479900882473b7409183a5085e192476085c10bc216543ce83f5055e38244d585111cde261a217c3ab075a255c241842e880719243fd41238f3a100c57385cd0eca29843b187890d961b9409144038f3a0e9420185cd0c9217042f089a30ff70fd41578e088807100c3ce87890eca1d8c3658ec702470cbc15c8ee112920d546008947181e21f40918f4d05b62c544fe8a4116661fe40ed85690f1a10245924123865e3b844a48355121a0ae41a581230ff2079433d8e9b05be105c08a47f9962a2ccc2b484d38bea2c92091c32f1dc225241aa8cb7057230044a38c0f10fa237448689570f1a048c0f2867b05be105c06285451631048e58a89fd14822ccc2b481231649100e3ce86e50f12173474d40ff9fa6004407f84031dba2d9a201c2b9065e100c1b38fcb14ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3aa60188033071e0bca726c31f064a184c4c74e45867a0bc271bc3af1c9938d6288852e9b8b129c2548d689b7b05840ae8d5e9b4f0db47314d7b876239443c74d67802e005400985950b5637844a24d598b8e15126a2cc6d0eea305c470866d0a5934760f28d590e9132ee2b68cb58f4e3242650c6a9190b1abc383821898ff197c1038e8110c221944868c471152247433a822b08fa1a6c36582a709ee36f2610c017002a004c0124c1d8cc2198c3d94c0383ca328416f4be1884e2ee416f873d20392ece00b801500261adc4848d7b12092346468853497471cf42984b8f88a2011c068850f10b2214c42d88a910fa30ac64d847b1a1214bc66784f70bca16540d28b8b8cb21d4432a49ab8d7226ac4d94b87917222ec6914b7f8a1e03446b38d7293e70a3c5c249c78d3a03cc76f49ab802e005400986b7121224147dc899e92cb10a42108b8092af143c6b98b8b1a2124f63b288f6925315a42a046e38dc61b840384927840e199418380f70f751bd6036806b0de923d62a888eb9a8a1a72474c45308aa2dca473c395072e01c2471c30511871f1c3a148b58a223c02457c50f01a2234429848ab860a22565c78860911f243c42b88558cee20a639f82da902b06540db47ffa02e19d23fdca3f0036006449e47f983be2dfa3f3c3730d9e1dda3dcc66305762382346c3390629151e5bc87ef060a0c0c33280ed01e22e72223c36d0b4210be16e8c1d0a5d107e0cb810886931464224855085f3031c15e82dc838f1e947d541238a82150c0ba8c7e81ff39f45d940b98cfe1a04264405781fe0db47e980110172048c3ff805716a20eb419681c712f5015e1b6861b0e423b844ab89b113fa290481d8ed900ae0be2091c123069229d2201c01b003a01021a4ca5113820db41d782b90c360cb41a480d10832214c42d885d113e326c4b28ba70eee16842d985b51616011c6678125035a205440b880d1706060c7cf4349865a294450689c106da0eb41d782b90c362c742b48b0b165a011c1a4895f12b2215c453897d113e303c5e08f0d05ba32dc0ed80c5018e1a3459d85bd0a8a105c201847511e63d6477d4403889211344144349808e0cb45288a0d13820db41d683af05722e9c3bb84b10692214c42d889f10fa303c64d8403199e049c06680c7083e145c34685f50fde15343338f750f19107e25885b711da23a412a880d03060d6a201c15b035a205440b87e111c617f42268e450b6d0d261b68777174e0cb415c8bc105ba32dc0ec80c7088d048e1d683af1dc2048c3dc82f99dc225246368ba706da1ddc2588355065e3a8c15c8f3d12ae186c53289d1142a298c2b4841f05f240bc533412386da0ae4197861b1f96100a05cc0b901fe0db43ff80b901fe10bc1a440b9824629d407f80b9065e048c07f8a651a0a0cbc5d18ba706da1654197854682473f4c008834701fe1dc4091839b0f520db41d683af0572186c19687e71f96034420c8a0d14a2214c42d885d10fa326c4b28ba70b2a16842da8b0b1676333c0d281ad0cae20542f286030fc22cb42268eae8fcf3f4c008834701fe1dc4091839b0f5218c4196836d05721fec58e8b0b008e1f9c4af8857114e2f0416e81d903b6031406387f8900b17e467047f994a228344e189c10a82150c2e7841719b23d445ac8479089e112c414468d981e145c2fa868d0f1a15343598e348fcf2c74402885310fa1f9c1b687770d962e9c2ca83470ee22c2c02383ab1592294450689c1065a0e9430d8b2d111e2d6442a87f8911f0e6c3d48f5104e607d41d0801f1c2a05b44f18656900b2e9c1b68595065a151a3fdcfd3002203fc30d84028fcf0db43b88347174e1ddc2ca86cb0a8214fc0b880e5074202f413985610ac63d443048ce28807201420147b9929231b45d385a105720db41aa8f3d142a3eba217c36d05720cb47e5841910ba25945d38b5f0b421da459d4123824610bc53a80ff01730cbc1b683ad05721d344a4894f12ae2e1c636835510e622a45d38f3d05ba16842d9852b0fd202e2217c12301fe0db41d782b90022186c1968fcb01a2106442e8965174e1ddc3dc8b0a824703fc1b68fd30022048c21780570ffd1c861978f4c80af0db41d682b90c360cb43fd8569038e25ec79e8f0d16a227f45208b03164a3b840238949207631b48178056885f186c2178af715ce2014530442f86da186c2178a650fce29d42b48ee112ae27444c28a1514c6299c4a4903b18da0d545d387771d4640bc17c442f8c3610bc58e84039342255c201442f865a1ea41b6861b0ad220145858b2d008e10bc42e89650eee2154390481d8dfe1aaa390c85d12ca2e9c1b687770d96214c43e8a51141a270433583ab074a1fe45ac8f510e42033481a47f9974e011c19687f900ad10be0238a51141a2704196836d057232dc5e08f0d05ba0764063881d085e2e9a40ec36d178207647868a51141a270430d84470eee10be4af8959114e303c40e8f5116b21144217481d8dae2d7a223cf0d14a228344e086cb09623d444768fd11dc62d6428b844710d52016196866b06da0ae477089571292253c4a38c6d06aa22a46078ba70eee3cf465b8bc10d9612c40ec8f51100a011c40e878d1ffa0ae41b68ee112920d5416e80c518da2e9c3bb84b10b2a3cf44a788a912ae15147ee84171dc600fc23c481d808e3f0c3698929112a) (q (ReplayFast.packedGroup 6 0x2e060b582ee93930c9415b8c38938707dc17949b38bda18923fcc42908421fe24aacbb712aa26ca4ddc0f30bfe153a4dbc1e3136707745c049af83be0aec16f49a78e9a268e6228530933f143c4cdc0d1132d263e0838316843f1e9c10f48ab991e2f02013c76b1205004e01388ab0026263c19b899a806b011c7a98fc708f1005e0cb810a802b2e0c3ec884b112610ac02390051ced004e00b80150026250c01a8013002a005c7d7893e806b405400b80150026009c455833b127624143a7894906aa00d24cbc427184a02624c9c4511317145c2f3854c930f03cc2fb8f669303114449ec4271ff524c602390348cd3169c3bc461d8bf61e4201ac0351366005c00a801312f639344814613820e0c72236c375019a0b8a033c5fd19c100ce14983f6804f009c01980351366267c4d18427202a005c00a801312761d3c4a48c171336019c49f8ea9126224f42888ed90a61019e00b8015002626ec3b488f70a2200c62d08cd6804f40540188017002a004c019893b0e9e251c607894918da266c45586131262009c6fc8569135e019c1d283b7132e1e442f588f71ab23b4c49f40679bf215a400b8013002a184c4558067062e041c0dc846d127e1d9c72c899688db1dc423683671d8e1de2236c3f307de1cb43d54027802e005400980331276269c80a874f128e21f44a48c6d124a009c075846d00d23912236c0150026005c3098931132e005c00a801300d223dc6ac8de10cd224fa034c5172075009e00b8015002600cc49d86131262148c80a874f128e303c4a4835518da00d44d9899b115626040138cc9062e265c1d28cb7205e23dc6628d59127e1f9c1b687792066369a019c031133e266c80a88ab002e00540098613126211b4019894519ee37e43a8861d00d23324003899680d322ac03480150026042c18980930322086c1fb86b7056518764558013062a0c641df810a806726bc01a89b3002a004c00b86131262109c48280330c3a244c615852d0b2e16ac4e4461d806a26cc2138017002a004c5d9446d806a26cc00a8013002e184c498899f11561e9c492821f1346109c068846d12262454615885d0a621d044c982de88db005c00980150c2624c445587a7043e268c01a89b3084e2eca04cc1e517c21cfc5dc4031933600c44e18bf5184100ce01a89b3002a004c00b861312621d0460189868063262c01880332012267c6109015006a26cc3a7894f1152311c4a4890d1336005c00a801303ca410c04c8bb7136e411449c4099806a26cc0f282c90d9626ec0098017002a00d44d9899f115641144848099062a07f4702846d045102663a288ab076e0ef41df89970132187438087a9207141164cf86ff0d5607f41148047130d410e01a89b303ca005c00a80131e962fcc36589b712721bfc7a086ab088a07f42398225208313dc1538734a07f10743308678986303ac618503b8bea153a81cc5050e6140de47984fea06b112c23c4bb39766009280ec0eb203940ce36688eca05f17d43c8501d874a0c5a80ac31f002e00540098613202a24c280bc00712614056492832d131540462d58d68a0130bc44c74fed8a1e15427efc17f03021e427eec29f04353f6e150821a9fb306cc32a4fd18d661a227e7c2c30a2a23827e3c4cf09fd134631784d109f93efe20d8b809747109c5d18d0c9f7303d47b34d1b808e21844328867182e22a464d88bb1ad23d4c0938f670b2a13dc0d28d1a9f5f1d8c49c4fab8b421de27cfc5110b4214ba455c8ab13351f7e06587de9f33136434c4f9783c23f3a7cac5fd089a15327c7c6610f753e3621087ba9f0b1e4464b8600971b034428788af05ba214c42d887d19362e327bec33f0eb935c62888d130bea35c2601c0d11805217e092885f060d3dd61038f5988a238fa455c0150026005c72688aa97c307945f04035806a005c00a8013006624e434586d700493d3626b85889e7b0ecc182818b0f213ce63668f4b1dbb12b43ba4e4d8ed624e2722c76d11ed359e1d980f10609356601a80311ab1264e0f2898a9157004c00a80171156264c49f4cf78ad637e24e4c93d127d264e3b189ba92f3109c45748ab932e264c4e488ab131e25e472289c292f3264c455898f1c9a0eac15f898112f21d2c4a4894718da21cc6078b790f1e27bc64b8305060639440c58085108e0afc1d58f3f0062005c00a801300660bcc1b3890506ae07fc11948ab8c36005c00a80131dba22ac49d836d07560afc4c08979004e398c3a58949128e31b41aa8873181e2e9c79f878f13de325c46c8ea3096226ae7a488ec91573b741b683ab057e005c00a8013135615b42b789a71346249407a80d1115526ae00b80150026009476e82bf18a20db401a8031002e005400989ab0a8625124e4c99713260eac15f898112f2005c00a8013135e3ce449889c906da359c5d38cf712be256442b8863181e227c7278c9706b20d5c1448b7119063b7416e830502a2060a79cc99713260eac15f898112f200c400b8015004e004c0198e4505e20bcc49d831f06ce1d2c4a4894718da21cc6078b790ef23f5c79f83571c9e325c18185af0faa0a143f04f2d85e20f3c1794f018f8e0c1a4b3c0f512ce35ca75ac5111d693b76190898a9db303444c34ed3935e005c00a8013198e2e9c4a28ec78b2a378243fc7c310fe0dda75ac0d1088d391601880331c89) (ReplayFast.packedGroup 6 0x1f9c72a890d14363ce43ec87b903ca0d544e582df11c2031c7c74bbd81160224043806517be17840038d8e814b1bec3c7828b20fd01960308a53192a021c044808b00ca295c2f08a3f014a166c4a58a3a814b31b4515806514ae178451f87750ef21b34367836714960e044a38951181e2de44808f73014a0c7c19b8a23177a31666c88a26977b178451f8e4f1396026c4bf8fd716ee0afc3ea8e510fc1029651585e1147e029c0528089010e022c1f783a50f2221a62f58d1e870301846ab406594560e3c03287670efa3632032c869145634643c4406398b20c1a030ca2b1a9601845258a4f0152029c35b86ff0e71018651783811466358c515866b0bc228fc05380a50112021c031806101160194523865f1ac22ef451b85ed08a2292c50b8db7004210f42a280e117be1dac3b18d8507420cec1fc4db7948e2ef451b8a2f08a2021c0858db70bc228fc05380a50112021c19e83f707f20e941bd8cc5079a25b45e68d9b1ba936de5de80870216291c51b85e1147e17b45178451142e022c30b8d63014e0294044806100ca2f7c0728545087a10446c2833b19920fdc0a38db70b26378c28b8a3a9b0b291c5118d851c7d372e15b8e6497ab32440724bbd9ac601840328de90ad640ec648843d0db3008407243818bc228fc1c08a470db2295c6e585ab0eea257c48788cd145e109c5cfce430a591b661c08a4714560224043808b0f362f545ef8a1b149e1adc3ad85e1147e0c7c19d8a23142e0adc6018a2e8703022c044808714562ef452b8bd517be1e6c1c086d90cbe029c0528b9f07ee0fe46db8367143628bc6cc832d142d2e7e18f833b1446361415b8b9f20fd2ef636c8a2b0bc228fc0448087011616ac52787a5210e0c7c19e833b17be288c50d8a17056e07946c28911177a41fa843c0a7014a0fdc1fc83a506ce36e43c746d98cbe28ac2f08a3f0152029c37b86d9149e295c3d287370d96418451750858ed21852841c10b209d420625884ab0c5d41fe32f869a9b97293c35b8dcaa0fb07440fb46d9949e1e5c36c4d1f8ed228ea685c41308cd27ce28b85f51a11178668585e08c63007c0a345e18bc227cc5198d1f14ae02a405380a50c6219642b785e514a6293c51587471292251c6368c0f0f1a1e4437b83a50e6e0fd43658e268bc327cc51985bd0bc141ee3c881890a9d41e62878cd6a0ef16d43bc50758b66108c29650718d6a1d6a216cd45085927ce685863113e6152429180a9014e02945278d630cb21794838878d0dee1ce42b989f3142e272c04d897f0d721adc5178a431436291c4c0907388a2271c451507193e602a40528d0b1ac619642f28a4f0a1e25b44be8c990a9a11146ab8a2f1a12291c35b8f411495416e1d28dc89e4f03ac63c4d9789ba3c9a16cc87d181e0b626bfc1f105e5343e37d878e93e728dc4f98a531afe416a63bc96d12d623346368c770a592fbe5f78f9e93e7285c6878d0b1ac628dc68f8a57139602a4052809b0112021c4bf808b0cb217943018a2f14761684288874b1b2625244a380cf182e31b446e8c0f0a5a3eac3ba85010b021e343c8842304c2061426b89f29aa307641144d398eda28ea68fcd511a3e365c5254d1f8152029483886590c62021c0458d1f14a615b469c4d1f8e8e251c60790710152029432c85e5014e1e3437b8d1ea0e317042f0506f85e202f46f0506d834e18a2835c747174a19e2834c2010f75400e80184fca0cf22fc27e5065923a25bc6a650638a1e353a830c5ab20bf109c33a905d972e25843ba505b8ada18c282cc861172936de15b82b91b6e288a690c2bb1a41415e23286a898ef105c63b8774a0ab22ec4a88746a0a719e439f82de98eb0edc19b806b20a205940b5836507de1dac1488c7505d9414619b82eea09f0c647ee8316a09b05cc675904b8042039a7fac2f105da05c47fa504985da411e1c1838500e1411617882ed0d0e1a240b884c51feb09dc03849c7977621f47fa854d0aa61be439e85190a36271a7facbbb10fa3fd2821c2a3079a0254388503b8ad614fa81ac4c702ea01c275dc51d1d75058e2c9876d031e058c0a350338e0a182427a4e9791ba1604280879109ae06140578151051e1f6c3f28b7110261eec7ce8133058a23820aac5890b0206140aa8e96a03314445b550158f12151434182f2a013243c42b88290cf140162b4855e9a7b1b3469e4faf8f4a3e241f981af00e13e263d282af07e1220e1b68373076a220c3ea4f879e32189431484f902b22e127afca230036006400e89409db316f44944ed3805e00b433d4ec7833a0422634c3ab16ee0c0c37b8c68924b285c00d801d00322492754c19d021539ce07f8303060a081c07a8a6e81ff2c9c7b08ad28027004c07f48e78026239a72cc0132031100e00984028de3004c37846e380261b8a091c0130245395e0098f869c9b004c7af4e4580263e22705c0131ce5023e009808e93cf004c4f3408d80260232020c0130081024600980908087004c0214a0f8026283a022c0130089260e00989829c13004c7054cd980263362701c0131c1137e60098e569bc3004c70140838026020a616c01318592ebe0098bae9713004c5c44071802601c26acc4c5087933de2fa878c991f12dc2494c4582ce051a61cc24d04f13096133824497030e3c1ec8b80984305ac1fa4be182de06e25d9c1f705d9))) (q (q (ReplayFast.packedGroup 6 0x1f62874ccd90e69439e1b38c06a1cb118423180190089438e0b681b6929b007400c801b1299438610b8e570acd437e24284f5097a105286ec17301cd3f1e23c8fc708f9436e03884390a7d43666f080e700d607da86bcc6d1c6143561998047193b1d3c64e8124a1a70ccc0238c42a1a309b415950cf89c61192866c5750a81432e1588e0ea19307c417850c783e63fd434550c58a1e378a861c29305651cb6396871f04f143061c6838b00e142fe2b5855e902b197440a8652a17b085c18a4ef18d563bc435750bb929231b41b682b911b22e9a120c241003521d643a8356a173025c73884650d6142de10a86c08e571cac32b438986fe0df4038438787120e1c03850b5876e0c5267ec78f192e33f27d7c31f05e23a3200ac0151f5d40d600a90349feb00547fa5049802a4122822c0152089004e00a801291cf00544734e59802a3962201c01508051bc600a86f08dc700543714123802a048a72bc0151cad391600a8e449c170054705401b802a006a00cc0150031007600a801c9c1300547044cd9802a3362701c0151c0537e600a8df899d300546744083802a020a616c01518592ed600a8bb4975f00545d74ba9802a2ea2038c01500e142ce130887ea163144c28a8b9c96fb081c5be8748a15f197c33a50ad8dae1b22855c0150b9217140384ded802a00746f650a989de13cc6aa50a797762de4699873f060d429655f8207168112fe32b865b097e142a851c82d205d411e00a9046a14305d41cf509f84ee09d417a4fe9802a00747f44c5b802a0c643578c5b0d5542762b0909b817a042284cc3ab15f239b45715097889e13e423d509585420862849c43d0a89424600a85cb0b9e01c2847c01f179a0ce405e8968a11b367483f508b802a006c00c801d120537164b688ff0bda35342d58e4f00ce1bec3128db50ef21dd45b88dc504c22e0a844c4e90826124a843c10506394186010810a99ab065c66a47258cae1c9432a503388c61414819505f82d606da806c2611959400e35986aa9fa716843ba4fcb869a160a6c6c1a11b1920fe41f87d49f230abc1fc4f8f802a1ccc39882af0a0e380c61687889e47040c0464edf8d9613dc39849b38b5617b46c1850f12da25ac4b888cd12fa31b44808d691abe15343ba8779136610a40ae84550d9e400a25ac4e109690c2e1d582bf06153ad60088a989ccb005432081b51bf21cda726c56d0abd390e10b86aa9bab13bc4a54dd38bfe1e440c485549b7f1adc3554d8d8c0a2f7a6a5cc0f111a1e443c68581051e135c67e4d1d95320afc54b4d0b95b2079453e49df93be29ea66ac0c1028d32e600a8019080522864508b130b422cc244ac895172931a600a801b003a006449f4c5b833a2ea262cc2a110d13096083856090d300544344c03857e31a202bc2c900ad2fa61968c02888f14442234a4786623f2a003c2c9000d1c3e15b8a468e1b00540b280708bbb1c3404b870e8bb3176403685dc91070dd44414b7f8cbe417a4dbc02d136d1fe601687f891d300fc47444478572111a52bc2c91fa5294e01e8ede949f0ae475a4a4b865e3472523c32316fd290e04f8dbe947f26d479144098dce1022517c5692019073612a81cc94570a647c84a1f89d2342a4e5c1d31849107e060841e9213005400d8019003a24224a1c0150036006400e8942802f030400b497f802a006400e801b1305252e00a8cb890d3006c72645e18b563452054c11505bd029e40588d2802b0054517409b87563a02045c367018a0bba043c01f03e2378200aca2b18b6021c6a58087002a290c05480a717d2293a043cc59143e293c043879f0ece3632043ca57010e292a044cfd71dc5021e52980151486293c66a8a470bc228fc3a389511202251c607894918da252c4e5809b0112021c4bf808b10d21e3437d87691476166c6e8c7790c5209847ef8f8690d3178451f8089010e022c4344db78bd6166c3124d91982e35a262cc2c90bc2001c62c4d8f83a21aba62dcc5b149d36162f6855317f6331269cc01f01c9316e00a8dd3148528ce0238c5b1221289e6f0906f003e413a50bc021028d252e5158a17002a290c4a58a53149e286e35c8bf6942f285c50d8a330bc228fc2d588cd12be1dd250bcd85144e022c044808717be286c5198a1701a23e7c69c4d85811602240438bdf0bc2001a6bcc5ab139d358e068832305b9355e2f78ce096df0db43bb4a1b9436294c4a5c94b0bc228fc0448087011628ec2cd8b6e98770974511c2591ced286e50d8d571446291c00a8a43149e33545254a3783fa30ea511ca4f002a290c517856b146e114450b80a9014e0224043808b0d7228ac3d281c70eb61ce4511831f067a1bdc10380f517be1a7c15b8d619e0224826abc015148635e46e84d1f8cbe418268cc1d303ed256e4ad8746992b257c3bb4b9f982e24345cf4855921a0d5442a4bbd803e07446f04381856e0c1a032c663038219da030c02308c900561c0894f188e25241aa808b0112021c0328bdf00c2294c04d897f142e0cc450d81e5177a1cf43a08d1d20d60b6c16f891104c212bc20080cd00292ef60458089010e01945ef8a1b03ca178451f8381129231b448689cb013625fc5de8a571caa1f9c79c87b90fb2325415e87bb207e28ba64ac97f01360184529808b0112021c0328bdf0bc228fc50b8331070225246368bbd14ae) (ReplayFast.packedGroup 6 0xbc48b08592a367466434083a50d6643942b38313061e1ac48d986f7238547165718a95030e2ac28e1cbe30e8e47065708a57155d03fe55d80ff150946fe86082f28737038406f839b04f201c28decad314ae2a828dcc31f237146ee06e80c2a37317948ce51b788a23fea8d9d06f063146b60008984a347453c5698d7314bd466604a8de522e946262b6916ca2bf2ab452b8ade873b1db41ce4cf58f5e1cdc35d439d8eca0e745ae463b9a162a621ebd1ad0b250e76579839d0afe105c1eb87a922be0f3404b82a3053e0a548c487370c76180c32091ab233215040628cb50eba0c7c5b08b4d227e245442e8aab1bd633d416e836d1a1546662bf915f079a46648c4515f87ae2bcc2bf8be7077a457c30291b4a2bf0e7457983d7043e0ef42bf8ea70d7e1ea48af865902c60f7400c870522ed457e38d850512fd43c619b896887af2bcc1ce857f17ce0f5c1e6809705460a548d087370f4a43c429d91a2a1e315fc1e6829f05461afc2a086b1081e0114070916487af2bcc1ce857f17ce0e9420b90f10bca46cc29d91b70c2e13cc27283d722721adc3d2873707a2457a8dbc3bd0c1a46d600e8939803224e28d9c5e52272469e3d28bf8a1e315fc87886b70f4a3a9c7ee8bf90b2614ec8d350f18afe43c486691611d4e164a878c3bd21e21afa8d8c5610abe32e48d7c10508ba0112878d0e521e2159a8d6d1610a8118ee31c863b0e6d15fe04a857ea313025c6f2859323122d728d5c6b12353103c23251a79bd21d5c8c151a58e8e2bda8c4c39d012645842a08295053e0a8c04b8af3234615bc8bb84bd231210f28d1d1a10e6e0f5c1ea82ef22c946262079188a34312f4284439d8eda0e72881c6052205467e0fc8278a2070074881519d8f2225b464c874916bd0e761ce81991399460e8c58318a28b32e438983d706310e768c1839d0b2606841e483cd17ce46642f2918d082e10fc221801d00de18142798b5d06760e943d286b70e6e07dc1e882ed2289466e22890c4a3330e948cbc5e5227146563cf8736a3230f6c8c85161817e45828c5c0c10215460e8c59182a3271d748c8c3d90cb9460e8c1829f05461ac435e518ba3161d941518295231a2f9c39b84430f4a1e8c3a9806f230a07dc176918f80222b324e6c43f088600844e6518d897a110a8c5d183053e0a8c8c4c6b10d7d461e14a82a321820f5425e8736a30b01b4037839ea307103c21f4be78eda2f9a8a3c1ed04f12f9e8a3857f00360a6c4a58be70d02075a8b9caad1d7b2d5c5488b09158e29cc7ba8b2a993f155c232457f834206642bf4be78ed22f9c8a38de50126008c00f8417087a01b425e81470b2645cc35f829505460e942f281d90d7a1cdc3d28aef1b0e327a5f3d1471bca0a8c0498023003e10f403684bd028e164c2f28e0108ca180c75e87650d860a5415183a50e6e1ebc1de8be716bd460611f81d6a2ff2da43a4517d92da32648bdc74f16c545e68958790a2ef1ea439b4c9f993e19e28b9d17322eb06840cc8592a2e7006c4a5829b03ad45ae8ab80e303da01c28b0c165028d451e04a876d012e0f341e4914722c21a0421c915722d618148b8c76922c945be35c916ca2d71da404a8097079a42a41e4801f22d61b0410f916d80222b7a8b5c097012a0f248b285050f5219640b183dd22d313b439b516780222b8a8b2c01115b942a604b8095003e1da410a81d72152092403581470b26458e27484ed1aa9458604a876d012e0f341e491470046007c21e806d096e12f40a385930ed2179430284f321521afc5ae83a5082e0f5c3d287370eba0f4429d915f85de45160088a991a1645128aec2b9100d451e0119147090e10ea4d1c9a30e8d456e58d914d8a1e2caa852d0a51511451e8a3914d22b31da422c5129a25200448a75157a182455619b82eca29f2b4c2878ad0a16f008c21d90b7229d454e011801f0b2645460a3806d0875453e0eb806f049145363b680230876025400f806d028e0e942c985e50ed244e28a5c96d2293326489b5147804610fa890d121162945168a18d87121e19e45a6514392da1e428a0c90f169a44fe6c3913d8cf244ee55581e5151d44e68928b5ea26f1d1c5af43d787b60f5c39b4be79cf22f9a89acd87169a41ac5af51339d2a1d3a898c5ab0a5944be59785ed169144b65a085ed164d44ae59585ed16893bfe77f8b569b0f361c5a64f119e221e42894cb6516362d8c5a285ab19ad449e59685ed168d44966498790a24716ac5a251218b562cfa88fc6a503ad447625e843a9e8b12a447645478a8e1fbc1d88f44a2372e7418151198a16195424a8162a22f17246f4511596b6168459a511388a2143c239835311710ea6036806f07410e9e1d383a916e11b463d486d0a22312f4261865ca21f0ef41fb510d9ad214b42888b20a2170b1c3f751098206159a765c12d1d95441e23c804714ed421e00c8217210d441618986b0a207006401240e58a86276c072510181a22b342238af8a1ff118402250fd8d621c14383801aa1f7041c1df831ca1e7118c1df83bd21e543e623086b0a1ef0a5439b50eb842a354c35884f321ee38540cf8cb921d639c40f886c2a1ef13cc0d082a3003543d61df894b066e0ef465c8318a1e7006c87250f1862643ac35850ef8e161c2465c50ed83b2434a875c7050e0e32e2138c7390e6209c41584825904a)) (q (ReplayFast.packedGroup 6 0xf5c2b08095235244e68d78ae1165a2d1c56485ed075644e28d7c7471cf2251c6078b79158a300c56e4e9586860bbc74a91af129246928d7cadd16c221cc1aa89df1f6e38628d0c569194d467e0c781b6a3333a9c21e859300da12f466a831d0d7e385435286a3042e010c27a81450031465e0f28ab099cb16f46725193803e07da2f0cb190bc22d0a14fc76d053d462630284f4a2df1ae421e514b951e2c1c7a98a70a26b2ca4821c5ed16853d865978ab11596372c53b429f8ed20a7a7acc01115ae2acc53e8a99159e2b6c5698a5f040e17b47ac4e918a6e33aa640c011211531c66388746873b0ca45be429f873a162c14f4c398b8601c21e7cb1f0a1e2cba14fc29f0d020e742ca8417079e008420784370eca30e46408e912086471489a91bd1ad223344af8f6115b9410e8c4855e9d23165449d916f078a0ce474682f106ce0314748877916c93a464af88cd0a6a2c62640c7650d02105c7488c810d813d865d38aac9903165420b8f610ace067464090432306252c3584c81882e16547b08c8123893d868e0914b237a295c83c8a9e99030e9420b85670626320437b86b099033204763cae1155e0db48cb4e918b2a24ec748916f07893a467468e910ace0c3c6f04e91900e36044af88cd19323a42746c0e705e530e61e7839d00421d9414f8437081e1a042618595074a105c35986b92106170c61c83c522de3a3476385669d1b2d7c74687e322963d845d38aaaa2df039c7964c39a106170c0388023004216548b791930c9219143238c3907aa0e942b3819d061e0f2415784b307f21bdc1b38bd2a32f2c745708a9314ea2abc068832d057223425e9cbd30ef22b8c58f8b67156229dc15c8a4697a72f4c4ac51938046157c61ccb5f0fc6452c8c9877906ce3edc15783bd187145be5af80e722dd464e58f9079165d45be17882f3063e1d244a48c6d1b022d82841c5e322ca24ee0b99082879f0a7c340839d0986464c2de853d0a6e171c8cc893b079e0f14796916e879f1a048b68013079d460e04a9182927716f429e868112760f14796916c927716f429e8681098645b400990ab05e21634179830d061e030c13481d7232e24ea8ccc39d232614f414f85bd0d021ae48b291991e5a0f128ccc5bd22ca130c00985bd0a7a2d7c8b291978b8e45162ca82f306ce45128cacad301ea297a8c9cceb0739452e568914f19ad44d65688a57153d43de5568ba715bd420e0ba82f2987b30f46b4429f8ed20a7a7eec199018602327dbc36d15353a5674a8af69ec32b8c5658b5b16ce3edc54a4cf590c632643a48ae115262d647b08ac897cf130c22185370abd0a7e1ce858b053d0f5615190f6879f0f143d882fa853f0f5414f839d09862f9c29b90ab0b7a10f40118b5d049a1adc7ee8cf5055e1e943ae8c91079e467a67ac3c9078a06745e6916487ab0e74261902317ce14dc2af84170b8e16f414f90ab0a7a3a9c21e802307aa468404a83c9079a1aee878916487ab09341d2913919ea44ac1d282af0d760f5427a897f0d620efc10c4cf5874a1ebc36186bb0e6e09b413782f322c91aee37b914b0f1d0a7e1ce84c320462f9c29b855f0b8e42ac2de8417012e024c151829f05360a548d091930042008c35883d50d762d743d284b28d770f1435e87370ea6420a1eac6bb19ea44d425981d907a9464e1ce9187898610f28c1c097079945163a3894918da1de457c5103855e465280bc50f1bb53a463a38b1d1ad22cb25f3c39d0986110a403cb1f165e41e45b345dd8cea2d321cec76907390f6682382f2873b1db43b28af323320e743408be70bba10dc21c83d90d721ad440383cd012e023c6f2850b08ce36ac74890170c2e15bc3d39192a02f37a42b580bd0ac53a461eb856f22dd201e009821f22dd0f665ae839d0bba10e421b8af323321a045f383a507b20f3404788070bca3a446d5d0c11b55201e8cc83cd012e37941d283d70b2614ec0958f2d100d0f661d2919707b1004e19b801305d90f561ea827887b30e74359841707b23c465af8e8f8e8e253c4548d8d960e2a3c5aa8b29236e29c22eec39d08b21772238c4710ef117762ee8af3073a0e946c68e8f0bca3a465af8e910f213a3e1ce8af30bba363474786c1233217741e68af3073a1a041d2918723720bb2747c5e5074a1acc7884d8da3320f3404b8de50d020e942c991611e5a37942c9812b100f2d7c747894910e62aac6f58add100e2d822eecaf3077a46641ce868117ce363435c86b52396177480b910322dd405e19d8a268bbb1ad410d86b90bba0cec2c991830b26471c8d7856d209e33542ad806d1e1f143427a4d8d95e60ef48cc839d0d022f9c20b8f0f202e46cc8a291290c0a363452b908aa39b1c444bf5145873a1a045798f0f17ce46cc1de86b3043646641de91650c0a007488e9144a36717941d290f5066e0bb427984e507a20f5439b8f10a02f0ef4301860d003a006484590f5202d3c3e57983bd23320e7434083a5238646cc78791650f5239a425e8505003a10ea8d9c39d0d0246645798be723860ef41d291b307b23c3e787812b0b26472e25b841108753c3e5b291cb1e1d46be2b091af0abd472e4a48873155a457456f43d9873a1a048cc8af317ce470c1de91c722ca14143d4865907ba06d41ec9177209e13b48e4ccd50b25471e65c8ce30acd470e8ab8337096e) (ReplayFast.packedGroup 6 0x164489487471292253c4a3895118da21cc4548c0f16f2326c3f491e10bca164c095916105e63ebc1b384708b2316442f291d08b231a0421d84bd2396164c8b0915f07c715cc1f1458f818a0bca1cdc68107351436329902707ad0e6e2868b6322560e6c20b85910b1e457a2c8c4f721d61d1a2c7c7ad0ca614ec6d4450d887612f45b1912b0f5a39a41cdc5e523fa1d1a009c0e90ed2100c00986c10d020a7c1cd8105008242a46f291cd1ce225fc2ae855b07ae454a1cdd1ab1c8a0c7215ac31f1add004e074876908061a0414f8f1108720ad4009915e856b100c14f86810ed203a478884390d82447c28682b5073642a48f390cc8737379430b91cd0b26085c85c80c18182010215ace1523560ad48e6824d01220c741cd86a50d46030c2c8858f09e9447e201829f0d021da407486c1223e44b430290a90122479c060859323b213a4358831105e2457a896c6c11bca46a48e682170d621bdc8c585930bca0c5418f917d0f19447e201829f0d021da40748f1108721b0420b8e1523560ad48e6824d0c0a024418b831d07360c7c35286a30186164427a84f722f643ae4a788a916122a447a98a729e231b0420b911f1e2244a419b8c4923860bc430b84ef21d6479a788c43b097a01b48e586c11e2233542c985e50c0a46a48e682170d621bdc18a831f066e35bc8e04f11a3563c448e68605062e15cc1f68654a23f10ec20b87ad230a47cc21d84bd00da472c3608f1119aa164c30291a9239a085c358829d03ae479c17991c49e2346ac8e686051cd103a63b48403082e02546f2861301d21acc2338c3f1e2142de89691de99db2b8c56b85ab15a1300e3d491f88c27067c88f40e98ed202546f2829f080603a421c86810d82184c8d18c030c1e164c6768145032e01c4046856723421a943d590b704d2075a601c6c1012a1a048d491b313ef2d8c3a38947181e2de456f89f71cf2300c8dbcabf0bda2aea8d9c0950872142c8fd8bb522bd468e3608013234643ec30781070d4a159a8d1c6c1012a024c3888de5235247540a285930c0e45b2309c403053e1da407486c1012a379421c850b01261c4434087ad056a47e4309912b0c1e164c6768145032e01c404685670ac21a9429d91d7231d184e04a91a308ca1a9430951a3812635548ea824d028a04041cd80c2a23f065c2c940e981d202546f280930d02105c360843b00de12f4124911f23fe46cc2f2860f16c61d1c4a38c0f10fa27dc8d151b3812601bc12486c10b2605140cb808d03ae1a942b38b630e8e25244a7894712a231b443988a9181e2de464d87e90f56024c03782b3093a04ac0c783f507ee0d9c18f8471a36e46b423891b2a3ff1b0430391fb0b2605140cb808d03ae1a942b38572a23f024c03782490f5a47e4895860f0b2605140cb808d223e159a895cb6316d244ac8ff51f98c0e481c2c951d38bca474a85bc59319da05140c78071011a0fd413281d681d3024c34091f9087642dc036808d028a04040618c4901d147e604a8de501261a0420b90b7011a05140808593062e181c307831f16c647e43a75207831e19625bec2bf06522df2902cad70bda2b4a8d9cad723662afa901c3251e51480675188eca3ff1d3c8fec947181e280a8fdc6071fb147e64a48c1715ce2be4576901115d147de5938d7314dd0a1e1ad828706b139860b38e60a3eb2adc6848ac2a3e72d8c3a38949182e2d945958b4520222c6a8f8c2bf1bc547be58b8b0f1a122bea610c171184147b606889a2a3d73a2c51e51e9964616ac5874e019346057c66b4983857e2b224bfc97f1c02260a8d1d1a31565479e05e8040a3cb16ac5a051e395b22ddc56051e1958e27bc56f51df95b627bc56151dd965e2c7c5588c7b14ed476e0a2808ca33f1eb48cf86588807100c36151d989da37928ebc1ed03ae09a417951d59aaa260a1f1c2f105e646141f183e10cb9474e5b191d195be324c4fb44038ed2100a67accf512d9473e1b6835aa38f158c05e8a0e96fb0eac5be51c5868a0c528ded16105e537ae5978b5b1a122c3268ecdeb1a3946e618b83150082084465c44038eca100a883c3ab1571340e18f8d0293cf32e418b4403a20e279c14f84030bca46628d7c707055a45da201c6030c0a181c20186bea357085c18e4403a35600642018869063946ae38382172355279e883829f13cd46765af8d870e8e25244a78947193224344548c0f0fd21e445a6906b0cea00b412f8b61140a2b745948b551686019c6da8ee293cf179435f89e7233346645708a93159229d41d583272339466673c9087233943f657183ab1595421e56283ab15b9279e21f89e70aea18343078559210e0c7470a804293cf162c2a090fd22ca03844f18e1513cd43f6306860f210e283c10a8e150aba43f2883d187220d1aee8b286bb03da46fa883c29f082e441c753843d087e46642c9806d093a04ac66a91a1235e46de5718b6715962cbc53b82bf07561d1c73c8b7b172946be5af87471cf225244a7894712a231b443988a9181e2de464d87e9235d441e8cc843f1d4e10f42c9806d093a335488351afa35a46da883cea70b2604ac20b91af0aea2d7c3a38949129e251c4a88c6d10e622a46078b7919361fa42b384451cf246b48db8b0d220e2a528dbcac515ba46ce15f83ab1c322ddc7798f3d1e7e325c1b88e5100762e128d7c6bf1d4e)))) (q (q (ReplayFast.packedGroup 6 0x2bd2388c4f30e213a565868b1f152a2d4c5a48be914ed39d655f85ab157139167228b4298432aac7a58a8e933f2c1c5478b2915562c644cf8a7087db1d941f64c03855a0fd2396d0c1067a3e245d943ed856a0a7c747802100461da41f6876d15e61adc35c87a50e5a110c5ea875700de07dc6f0806d075239d41f94bd599224592396c72d0ad61d5c29d89e312d20c5c7ac472d8eba142e19e917087db3a3c3b4829f056a1db435b86030f46181c35c85e50046008420b850b0c7a1cb4221806d036e32d45fc83ec8e5b00842a0816b17aa06da285c6b70c061e8c35c85e5082e142c8c684430cba01bc3ab81f713c6378418b83ed9a3a0fb2285c7a30ade150432e872f15e630845ea43ed9b0e0fb47d7913c87db2c0c58a8b2523362d2a17ec50f0a622324607887d0fde1e447b382fd23e90ad674782b507da1b0c28584110eca1db42c98021081e105c340843723e6159c3098c0322d9142e36184110eda164c0108163081e10dc21a872d012a184c2858c3f0ae61952396c6811806457a1f6ce8f056a0a7c396841100461da43b685930042103c1f686bf1d2a184c61f916515e63b6662491389d2b051c03581f7180645921f6c41100461da43b68593081e008434086b322ca300c0498613043630fc18e83ec980731148de472d856a3a3c01084110e5a008c3b4829f1d2a2bcc20b8c0309ee2d7c3a3894f1152452a395c72b0ca93a562c9812b0eca1db40b18c4522c2051c4e691291db201ac67281f71d2a0bcc1a283168e5b0a7c74780210046104415a87690eda1a0421a86b30b2604ac0b1912b012604f4309824d043601c418e8b5f0e5a0d9c3a3894910e62b7470c8ac48e5b09e43969122a257311457991298f520fd4891c72f0cb10ad615a8daa87c707648ab42b587c63a3c3b68769056a0a7c57987690bca103c01086bf225218343079122a25317948b2919913c631221f1ce8f0eda1da415a86070ed2103c89486be856b17943408437086a1acc8958af316be0f8c15a512b8c0617945af8747128e21f486651298bca1814891c01d0e0e3c2c8cc511f953e079454150cda19a2c1a88ccfb914c143ae37e892d1f65433658c8b55165242e62878d08a1530794549508789ca13cc39b5079958a2ca43878a70a0d341a43ec50738476075a813d19715293c463d48e689d1f1db40094d8d949228145838b55137229c454790731b1939162d58b18887f460400d40138eca004c788843e9c53011c23b4ce58c26042a21fcce5002610fc6d4829f1d1e45bc753806d0986409c1d48e450ea21d5c4df8e2907e539162a0918f0f4a2fe47228f5893d7025c4f55027882e26fc3d2833d0eba14ec2b582f103b21da46c38b4d0cf23ebe48983531b1938a673a8e290b2533960098ce51e231adc6d54ce5802610fc2b78da919ca105c747916f0f4601b425e86530cba17943b4875d102a0cf410f83e922ee1bdc8a0896d210e1e52747cda90d7910fe6d4843e9c8b3fe4722859289c3164c32984e11bc939c652b8aac9c8b183c306909b08ce158a6d5c76916b936a68ac8012971f34745b286b50d722b7c5ab8b0915222c6c5958aad14e62e3c1b684189a0747242b04cf587562b1a5f5d1e9165d27de58d912316c9100e8f28b5a80271d9400984c308061a04675853d0b7a27dc5708011237e2bda4fbc5bd13ee46fc8b84b7d8ed22b724fbc595228a00443a38ae3129231b43d6493995ce41e457447ad8ef203a67db8acc80271d94201876900261acc0748b5f0497092c5aa43ed96be1d1c4a38c0f049642da1ebc0f51de50ad61258adb15862a348ef83ab065233d2125cadd151e2df456240e98806004c35980e90ed21a0414f824b056a0f5c8b287690806004c359824b053e1a0407482b508721a048ab8af2856b10ec15a86030c1a119c8b2806d144e0cdc2bb91850ac6041474642b5887601b48e591530b2633542b3831d08ce025c10d424b8806004c3b48681056a10e41258af307c7455c8b2424b96be105c35985790d0210e4125861b0a461d1c4a788a90fd225241aa8c6d13722b745b08b2916aa2a3c5838aab1e660cbc2288da7174e11cc25592008497455c12542b58ed2105c15a91371292305c1cdcb6116522d0c8088b18856b100c009843b097a472c35980e90ed21a0414f841707360ea457987a91cd217943028b5f0f520f8c156917707e21bdc15a43e3803624e21cdc3e322c2164c302824b066e279c156917718b239c48f3831a84973a3c57b401381d21da4201829f00260e6c12583d707da45b22c8c4ef08cd0fb61f6868116c610e46d58e7902121d3c4a38c0f23c217945da85608a1b2fac7a943d78c0615a41eb8de509d2157a1f6c68116c6457c1a18b690e9e251c6078a030bca0bc429d909c84970e6c340843b07da10ec036824b23a6472c2c98cd508e315dc2b0424b8d8210ec037806d2396180c2c9916119aa45442b3801f0d4a1a84872824b054a457c17883df05e50fb625e806d23961a048c283ed23962d8c8c782ed063e1d244a38c0f140617948de859287db180c8cf8592873711c41cd86810d820fb45b1915f087243042868bb507ae379427489f687db0e6c3408b630872457c86083ed0a1b17948f0896d1a060bb21f6c4391b562ed486083d70a1a4464270865507da0bb2238c43b093a472c340841716c6) (q (ReplayFast.packedGroup 6 0x3a3c4ac889f119a109c5dc8d1f0a5a14d436787410a260d641ab8151038645ea8cfc2bf11c14676197897a948b291489e8a2ca333006c00e8906a32f15144b482f103da42aa17fc69d05fe1fba8c6ce4516c1462e15f835891e306d432c47e380d61f8a10ec29903aa08722ddc05f11e216ea8c0c16b02da0bba8bec0b301ad45ee3ea910b9e5e442c3d94e65855a1c0c732516d866e01bc177915701ce02f40f6904ea2b31f1c18443918dda0e443c447fb803a1fea8a9c38907720fd2798c90d06aa3cc44705151803e039a8a5c2d31345452656b82b91549451e57e85ed16014516051809f0c5d450612e8776a27b028c04e8a3508a211ea89dc4511cf544e669e873d20e944de169853081133ed40444fd58b6a3f52246c507091934c629a852d01a634c215ac5ef0be23f5c04487d5056a1e3a7dac6cf1f6944b63ba8b6f19d944ae3f387d489fb017c5c188c509f9357637c84550d3113f65b884fd1ab90c6e10d831aa2530cdc18a50c783fa0c525b6cf090d9e2db27f4c6cd1d1e2db65b68d36847b08f48a3428b80323fa2140cf7f0f1e0a041458224891b1b6c009848ca0ff081437d907ea10712c433a448d8db6123483bc5bf09913b76636890d0d9a3b748574fb1807e00f434e4ef786ea41da125c24b0d7d35262d786cd0ee9093620b8d49049934661338d189b7b16d46de87789d1f10a436686749c171d945ad4c39866629b24d5c6f91ded191e0758126899b03ac18c424b8ed22d7c6d589bf0eca1db43b48c391356092c19b908316c2133473e90ab00e2382c29f85451f6207c48278cd523ce12242c9855919c913363b48c39137e26ac5aa87690eda092c19b90830e8e3a3c56e89511936251c43e8c0f129e311c4a48c6d0df21bec5248a0513722a3c5838b19099a2d0c3238791074a289c538831503b239a60fe90d2899b16ac69b8fd71c6e1de4365808506de1a2c42884cd03b20aa473b46478bca1da458c8b07066e1ea430990c7165239a4323850501d6448e87a8316a18f431c876c33314e1431e30d8a05149215e42a4860114e2011c0c0508380de431a747c7690eda092c19b8947181e1e343c785e5074a312418a8e8f1cfa336466a868b03e607c4855807104363ec42c98489011d3a3e4a38c0f0f1e1da43b6894f123a0e9418a81fd15ba0eb43c6818d1d1e2a345828a2721da29ba747c31503fa17943b485790d3e3a3c5248a05160e11142278b290abe180430d857693571d943b6876913562d827d8c0e10a89387e33f86e11fe92e661aa8c6d16de2f043658b989b8311446e08e1e8fc7038c3f14dd1846223146e84181831606027d7c0c714a53ea61b682b906ad3b6655d83ab01fd249e33389269d8f0cbc7d44ded840a3ec20c0c181024d374623c847b094e13fa6d4ca7d06522aca61cc67d0499300e25888ec93572aac3a385791292251c636835510e6303c56e8011174e2dbc30d84b1151e0db415c80571e660cbc3c78791192e30047518a49140a26aa5f3c0d1065a04925ecc4511a121a742878e9497a72bec2d58b00971f0ab41524939961a11445974807a26a2f623f1d0ab0a891aee00c8dec8c8f143c46546138b7e30e22f1c3b91805171e1b987788b171e443c6828f23d628144dc8b61160e2c645a185ab1ba234da221c5750a7d0ad637d87e0853f07cc1ec41cf83b60aec10081ce84df0c8415b82071465004e13784c3049a004c35a86b70c2610f429e85bd00461db44df916d067a25a2009c24d056a09bc261829f0ed21db40098021081e162c5f384430a7a42ac2de8af322ca3b6435d810c8b171acc8af84370d661a04261904d237e2bd2126c5c704de130c2218765049a09bc26185c70b161db46d4840f0046008434082b5053e191c3f185e315ea201c5c790c11d19201e3d3833b17f20c54324803304351f8e2e1893b22d9191e726855f0bc61d5c0b9817505ea45b2126c7650d821da42e3876d1b521a0415a826f053e105c2ca86471272008c26190830b8601c41268367100e45244af424d855e1ea41fa82790c9a093414e84b28c8f130c010840f0abe3ebc2ca84172106170c32386450b7201c4259836721821bdc5e987e315622b8c02b8a948fc71de43f18ec6a107130c84145b98b86192432385b900e13ebe8918faf15f1448e4af8c9923493ebe2ca87ad1b0224ec74648078ef2201a49cc93915ed3d6632683f49d2b2a0c1038ab89d1f1a7c2288b0697ab14148c445c79b56171c13785bd0a6e0ad426186b9204642fc3b4876d15e61e945fc8dcd1eb1273632f86208b8f09bc29b82b50986171c4e690230abd171e13785bd0b8e165420b89cd0ed21db45af8b610e8e25246368775169a1b3489a919c939b10dc74746138d6a110a2c5c6b908850fb65488b65169e2b7c5568a7303ca0cb445543a9969a44ec6ed42fd87ea1d4c1f742b58b1609be14f8e8f056a1da43b283ed04de2d720a3c14722c2311403589c284df1044011876d0b2600840b1840f082e1ae435b826f139a110c8c68093027a184c037821b187e07dc18e872d05fa4614746918e85fb1ae435b87a507520cf417880c51b0e2c645948b430bda0bf21d4c3a907e61d5c5ea4e619d2a2ac2396c7a323f109be20880230b2600840b18433137e1ae43d2872d1ff215043ab8e6107e60fdc137807087db0fb46d54f898f4e) (ReplayFast.packedGroup 6 0x41a45b28b2f16a62d6c3d18b0d12f20afc15c8acb171a2ac24bcc50f0cbe3eda1d3ce6120d20e9c6538e4d0ada11144bc87a719761d8419d8bbf16ad329e1d38b4f074e2d5c73089790f4e41a42f9865f074e405a5ffc97b15212e3619c875a92f32bd41d3ce6120d21e8c8da831f1f2625e419d833d18ce34741d38ad915822c945538a6d160603d41b68b8c874f347465391c90cbe0e9c57e8aa123a22a121d3c65f0a1e1fbc4708fbb1216214c45188d7123247f47478cd313be29148058bff1dbe0e9c5408e1b1539329e5938aa9151a29bc8fd8b0492f339843d1906912f215b43ac4979a36a3e4c653833912f22b648e4d14f153229f452f91f9159d25e657791b5194e0ce47c9831f12f22a6a653cacd15e22bbc73091b515d23e4c18f87a320d247244ff91fd057e2adc6538a7aa3fb143c32f88e110c224645ca8edf156d47ee28791f9865a266a471c3ab01ea0c9c47151f397aa2a128e6c0d106da0ae428787ef119225644298c7b16de19cc170514788a2451a8e4ca5d057e3eee32f8a6314ce143c7dbcfbb1dbd25e615c8fb715d229844bc8ae4a36b398483491b38f461d6a730cdab1cc226fa889d1e505de0bc48c291b29cc347cc8fc831f067647347308b49167e2b5c5528a89157e42944bd83ab189e3a02730cd1d239239842d591b49dbf143c32f87ed172e109c4e691130cea1bdc76f51f9a0d22fd28f9d06917ed479605f816501cd475e7798a7aa3ab1d045cdcb9b05dd464e8c980e69edb2b947b68a60a3a7197c21391b88f6b1ed456c43a9956e2aec1d48ac0a3a30db46cc51b5802246d456c51cd80222b6a8e4c01115a10d6659f8ad71602197c1ac50698eca41a28e2c105209d470677f90c4a37340ac29651b58cbe004475a8ad114fa2b3c31d8ad714be109c5f487411bb53c9e1d28f26a33f0c841968a5ca333004c29f5183884e2c225dfcb4f0cbe2c6c5488b4f158e29cc55681e501a22efa84fc1f3213e1a2a8b6c093077e456e10d868ca2b316f42b7853ea28f081c6c6513fa3ce25a2834c1631b55405e56f8b2b22b63bfc5398ac71a46467c46b4fe980324662695c1d91a55058e3b48162915f0cb44574ed988a2011c19689c7121620cc42988a31b4208a47868cb708f612ac8344d8d9a4603d4193915911bd329e2138a6109c22ad25ecc33d218201525eac32d1b312eae21384e080ab109c17782ed018a076402a4b6d83a2010a4d9c45117551ed65698ad1159e2b5c67683a8856b0ad44ce8a2d16022bec57e9147156e26cc4f742b58cbe0d6415a87b516da257c431897d227e2a1455d83271db12db632f835916da235c80b4b6d8cbe0d647eb8fb5121a329c41c8d3d205236345ea8fe912da17c45f5897d17b11ed632f83591232247c48e890d18da329c1a988bb120225bc41c8d3d2052291402387b517d639d422885ed1cf51ed67eb8fb516da00fc3da435995122c8c5898abf08a2143c8e042b58cbe0ad44af895912c6243c453897d1b36303c48088391a7a29147d88e37227e2a145878abb20fe3c241d58fe506e20d6215ac65f056a235c48c901792d6405c5f5913f8bda2f6280bcfd71f6a197c3ba86cd1b1a00bc01689a5202e268215ac65f121a329c41c8d3d20520ad45f58e7508a2314c6cecd9d1a650ad67eb8fb5056a3fa2814d02915093fa66c68971120225b44be88630cbe2f542f8862917b205f455d82070615363671b8bd514f6314c5424bd58cbe3ec483f8bd508a2113c51a8b84856b3f5c48f891d06a624044b78a451c6e1f0c40d81ab0c5217b44f882b4994f305c47082bf157239d45c94c7fa1ea46e25eacfb11a661a6451086f917092db67eb8fb508f611e4051842713da1ed615a884482c7058c125858b8f4a2bca0b1cb5516c2092c35c81630b162d346c387b5160e2b745948b430bda1e1c59485ed08a22a3c5248a05137229c46c689c7084a242c4ac8f0901123f5c66287d512da25f46cd855320fe03cc3f047b58ad62b740088dcd15e5162e5aa8af316c2092c35c8b4d160e092c35c81631632361c2138add137228145248a8f168600445b68fe9067a29c42708ac5144e07645dc890b12262e5c607890112c20ad42c544e1808e0eac1938c7e88d32c645838b4d16522d0c8c683a98bda360a0b1caf302c6092c234816304961ae41d48b290ada32ec653875d01d60c7c5b08b4d163213845838427227d1386485891516f2217456e8ef313bd11a65fc856d16510f8e010810882c7092c1d4816316a90ea62de856f0a8232d429f8ff909c1058e2a4824b0d721ed48b68b6104960e940b18b070d720f8a0b1c5050a92092c37b83a90b7e121c5c5816317aa008423447b596aa1ed4583833b08a2361c58c850f218f3b3c86388f4a20f441c568516d965245b43da8b54a2db0ef41df891b803646d23dacd8716322c1c56e850f08a22a3c8e08ac487c7361c48d86208753092c8c1821f0a0a1ae46c38b190a1e2d3458384270752165432c81b507a60f74038917722da1b2c89f87ff0f6a2e5c4b08aab05a21dda1d4c4271bb60f8c1d451c384da09cc1fa51c1857e3eec69951bd83e61a2a8d9c27302ce01c2841c4ad210546ae553865f155109ae1358248a34b289443f51a38cbe2d3a8cfd15b233e2b1a8d0cad11d2a3a0455c517b97be0db484543598cbe16ac3bc895f121e))) (q (q (ReplayFast.packedGroup 6 0x1e947e2819516322d545a68ac514e22c1c2138add09c22a3a0cac9bf1b5606543d2876d074e183c306833b17f2279c2ac8a0a9f8b26fc6d5876d143645c27d1cadf06da2ab27cdc0d105c1279e15683bd13cd3e4e4dc8a0514922e127c6c9b113fa29045c24f6d808a01042b34f2795622b2c15b8ab1159629dc759c32312213a965ad8fa316a53a261b38c6a9c0f1cec3988297056136963a091f897d7041c65c4bdda31a1de25eccf6d15dd2e865e6894b18f1191e32385669467011c068885e941721a418c49eb8082010c18c49e787ee0fc40b681b8931336943c7497993121de24abd02b1a212226466881f0a5a0b0c1608f8c8c870f0c0808c788c7b143c44445ad80d607cc5d744c18d16004c34341958e8a1db40ca44698d72046a1d4c5ad056b06a43144033874e181c30280330bca0ad45ab8b2b158e0afc58d91a323810ad61d386070c0a00cc19e87a70bca0ea458b8b271212143c2468d8705690ea61d386070c0a00cc23483a880670cf43d3903d21ea0c5431e803313cd11a61d38605067a1e9c3038469129a2ca4246c2ad0e06190c1fc90c1091a1302234c3a70c0a181c2f284688f6b43041fc446988d2197c5818ac121722fec4f744698a1e0d645608f5f156e0ab45ec906300da141c37b8ac5080737e48bb43a9867a1e9c8e282ad075240f487a863d07ed0ea658a8afb161e179455c84510cbe268451889ef06b21e1c4b6851912fa366c6688ba10aa506560ca8fc486b30afc759419592ae0e9c2f28979032a1cf439f87651d6a0d645a08b17164e100c5ad83a9182e31b46a290111a6e2d2c20b86cb1d4a1a121d4c8d712d63e6c8ef8f270f210d666d5895712f2065475a865f07520d640e387691b0d0ea650d8ad886b3255c4bc81951d6a197c39e83a70bca286c5928ac1167e0eac662896d12fa35cc5364195832a1da45aa42b595b62b0c74491de832b3ad46d58765032a286c3da41958eca06540e3876908d106561d381950c2e13cc2728f930f4a1d942f28a1b06b22c8c5978abb164a27bc15a896b0e6231b43658d3686b31d941d38f930bca143c5058a1b1f26143c1d385e506b216ac1d482bf11721fbc6f1881f18560d4c4ac803f148a28ca0cacf930f4a1d9419e83a70bca06840cf819518f20fcc1b389eb165e2fac55d8bdd0ef127ae1d385e50a1e27ac505cacb1a5229da4f5c3a70bca143c4f58abf1a5229aa4f5c5ab0ef2257c4ac8963119a25f460789011abe3d9c3148111141525e65788b7d20f2255c57a865f074e27ac7038a9b0eca2b9c57786b912f20ce48e4868c92f3197c57786b915da25e457c5079959a255c83c8ae69b03305c6368d8111c141e61d389eb1c0e2a6c83c8c790d1a0ce48d251c9994e086a8d2d06f218f074410d50798bca2984574850f1a522ad2609c7a9055a1b5c381873292af3f14387d1a512ae304c5be86050c0e17944df876520f22d6c1b68b5712122c9c58b87a70bca0ab4537870f15860cec0e383bd1b0e190c1fb50798eca1cfc32f8f9320f22d941b68b2b161242e446b8355218b2a4420c8a72a0f341e45a98b25160629b41b690b911ae0d5420c8a8a9c17197c5774c139826382c58b8b270a1e2b6c15c87ef10a60db453784191519304e8d289570c0a181c2f28c13159a2b44845914f15a60b245678451218a347419d83bd218d304e3b282b9234a17947c98c13165e143c45c88bb21722c32609c5e514ae0db48e48f93057247348e782b914ce2c940e38abb13de304c6b151cf8a1e378c2288769160d47361b682b9239e0ae42878de3239a114453151cf94ce47cc57e51c995ce2ba428782b9117222ec85c8ae4a0f3071c3b48b6106da41e28dac7391bff37fc3994957a34a46d43b285e5000e2b4c8a78ad115ae33b452f8d1112ae23245598c0f10fa0cec662901d1ecd2f765ee89eea38b006400e91c4926f006400e801b126d471600d8944a36b001c56651a58ed20e9c5af511b81a614ba74bc5111d2d225615b8894a207007c8e24f878c36001a3efc2bd0fbd31d61c28c749d170c1407c80f72235211674588449d2f00ac74b4f4989ba3d2227ece8b09f937167458f86946722146e249559da62552435c32d1465115622a886a98ff0cdc63f50a7932a46925e2c0a1178916e62df85b89ccb081c85341878592061a321c6431cc93e3e3d48f8e8fbf14543ef41cf8cce073a826c6ed220540d615c91ce9a430cbc6904e57842e395a1c8c79f07212f1e19b8bc6993f13bc64f4c8f8a7a4132208c411191d405e13b90349f7702bc1434e2fa3ee2b0a284c73b09ce14221d3c765074d142e7178b0e874f41a41d3850b0ada1d643d18daa9dbf15b43ac87a322bd142e76f850b137d3ede6d18ef29c5b1a1471684149dbf1da483489bf0eb61e945ae4e618f4e315a1d3c3a71b5536066c091d4994f07c482243a7a0d226fc5fb83a68b77130c34243a7937e0e9c2dd81c71b5516ee2bc8d1d22e2186c6538ae3138a295458f8b2f15622b2c53b832301ea43f4779889510c20da41b58c171a26477425685ba994f34743b48ca7161e2b4c55d8aa114ce0eac1b680d106460b744298b7901fd329e56e8b191a3a2aac562836d075629c444ac0d1064622525dfc1f1175925e62d58ae9156a143c63b8c52874f39841d389790ada41a45e48b6492f30e9c58f8ae31cc2) (ReplayFast.packedGroup 6 0xba40dd85d90eda32143218af8990b08843d18fe08c872b9c69b8ab5037a257a2ecc5d902ee04ac32141458d6e05125fec2210f461cb42b847e3a4423882396c22102061adc2d68409086e01c434289db01c61d54323c545202e0bba110c1030d6e2fdc5c6875919ce0514222840f08be1a1466c82210ade1f8c78b819904e21bdc743878d12da25f4574854d0aa6145c4e9422182061adc5c681450eb6103c344868519b21b9417282e908d2117c20984450eb2339c2d68bf70ae2088435587070e2e354c0d8872d0c8e2baa396c5c30e59191e37b85790ede04ec7068177074a165432385f50a2e2ff2323cb2f161e4884927422182061adc5c681450eb2339c2b8875b081e1a243428cd90dca0b941748445063e2fdc0fe8219033219143288177025608843b6864395d22bac2fa85170a9a235c46e85830aaf2be42d08ae684432ba455a81bd12da385c501878b04423a0443388bb0aae41e42a845578a1e2b9a110ca5f15a629f48a78d8c837b218c4be810f14be2b4c8a78d22821f27fc74041038d6e040c0878b8d028a433c232819904320e9a0ccd1a319b905166429210821f040c35b8043021e025404981450aae040410c84650d5d05160878093012a1e5c08186b7008616b466c80710d0a12dc2328f410d5e086432181450edd043e08186b7008616b45fb8199037a043c66c86852352383c04b82b0837b1aac1d387070031066690887050741043e35b804301ba01b43cb81030d4e066419c8219021e025c8c680c3027e050424990ad0edd066606e806d0f2e1adc2d68bf718ba0bbc82381672142119464f8097091a164c158876f0dae383a081c6b7008631f40cc810309da00645d48c59234646340de86cb0dca336436b80dd186e46d411087550ab60bbc0b380c284431adc61b80dd1cae2fdc7f9831f0c8e03ac20f83850ede445c55a8af915da2b345738ef3044234da1c2c38506c9191e0618561028218520dec7350e661e8c78b41038d6e31f42d68bf70126040c15891090876155c78b90e883331adc0218bf70d561abc37b870721ca040c5e6843b0aae336434281bd082e06622abc139237510ee3058c8c837b1adc3428c7d0b5a2fdc78b8e070f2e06f43238ff2837b040c2b587550aae10ec03681bd0346050c889419982060e941e283c7034206643b3876d0ac2030c2b6922b23b1493e63b878ea3b303148ec524d814e04a28ecc78f12da233429a8ae6a213040c3538219249a44226d9c6ff0d6e1a148ec87070e0a103c00e86af0432336c6d98ce9020e49360d08c789b6736cc2b841458202051463c80c322ea037426180709fc31adc5fb8aec8c8f3d4463e81f105d2010c7f080190e0e468c3234fe182063f842b0524b8906338c04a909aa493257c47289ef133228a42cd85170b061604923c7750ef212940a990b2a48b2afc2f58abca4871db457552398ac6157c0cf9238a47b48f484d4e179c2e2b3291fc56b247d49062ca903a890715ac241523f81ca48fc241c483176148fe2b59239247b02540cf923b99c642fa91cd09b0212150401085d5087903962a180e5017a00842c8cbb10b22158a91bc1f300e148d63cb82970a121e243ad826d07be0ac2919c02324630744778522f8896113c5b942b58b3a0ad21fec3fd08ad48b658a8b330b2e2cfa915c8a1167a2d242cb8b1ea45330743694d2b9a5614c2913c43b08ca14ec4944e5f95a62acc56b8a991cbe297a912c48d0929488e32f8d5a981b1d1c6068cd0a43f488490f852ea44314442878b20a43f22842cb8b3ca43b147c470521b86620af406382dea4330cf473e4297a42e025c14b8f170e61485e2738f170e751fe63fc8530a413482458e521594fe0ccc5304d53803a473a3a9c2151aa61d4c18a52138dd21cd2908c6b30d51483e0ea8218a41b081c115426784ce091a7f6c03f00763fb44f8520b884e268a904cb0b084e2d425bacb1316ea2cfa6afc2bf1a890e8635a84ec822316ac2878949128e254464c8c1710fa24046da8d5f1d5e3d9c80586250c52133c088416d87e20fdc1c490c104ee05b41d0411182fa044452152078b561eb2900cb4116262c0485c8b22a3ff0abc39951fd83e21a2a7d1cfa316c9129e25684a70c4947ee14889ca939b2b3c56c89cd15a53d560f98f548c8f3c5c39a446f888a11bc32351f783de1a1a5d2c747174a42ba505d0c1141547ce5a98ab114962a528eec67d0025475620986a8a3a33584228873d1a4535862288207064e03d46b08d32a39f119427651cd975a3c740fa806f0875436686c89688447088c57351c995be3a0456351c58f4a17ca8e0ccf1003536e66dc878ca34b13bc27986a8a3470a5c14986aa8c7f18e431f8758a31b0a6414e86aaa3072d3c5398a9123f22c2288cc6450eb1422e4af88cd230614b25d4c4ed12962ea4355404380860114357470f954e0adc56044ed8d5e3164354448d89da13a435443a78d5613c43574033832a00cc301876d074d088e5749119156900ce0ca87451b561e8c3b6870f074e26fc11186050c0e0cf450d80332116123456e51718a0a181439c82af07ba184c32c499f933e2d328a9cb2f163e2d4c5868ab1152a47ec53b507981ea2982831c0231e390aae1559152a0570bbc038901182d60fe26b1c2b71ac53f1634482750d09282e0f982f2832b1da43b689bf1b56)) (q (ReplayFast.packedGroup 6 0x18825b6c88f1929190e2b79020828f1adc5fb89bf0c86051419c86b717ee0c7c0868aed028e2bcc55a86ff0d56280c0fe896d10c6043c5664145821a1adc5fb814515da190c0a3c5eb15d505160a286b717ee051c57349c38ed62b420a3c6b7021a2fdc57686b717ee010c6978af90592051c4648c17119a303c47e895f1b6a18943ba8779095609844e189e51332211485349c38d6e2fdc4dfc76b15e5051e35b8bf7028e2ba435b8bf70206010c697814515f2270c29a89bf018a25ac74482ee93872bbc2138ae4937f14b429a8511018a1e441d29243140631e434689d719f64362173cd9111ad051e35b810d17ee2bb435b8bf7020604340218d2f028a051c57c82c9145227944cc8a6115de2ad457382e70c520ea474e895f12da1dd43bc88450d9a42ca4bbc2150fc7316c18a42e791f6303c47e8c6d0ef233141b383a505da1a3463c81d10179051e17b854905922bb4111814715d625f43b681bd92da280a0a2c6b7021a2fdc57686b717ee3fcc2b58ae90d6e0b245fb8103021a010c7f98d2f0ad605140de8e87145227944cc8af914c22bbc53f8ae515d6011c1738f190a2e18a415a848d106e229c4be8d3b00d203ac0778119063226dc659448d91ca257c4b685810b06211492342e791fe23ec4be8c0f0f220e9463c80eb00d22baa0decaed15d62ba474381478a2e2be45308ab5037a35ca0a2cff30d6e04340818bf7091a05144bb856b028e1aac3548b6d193e1194176809505e21db462285390b25051e2b580230d521aac207845f05ce185c4bb91970a721db40a3859285cf25dc2b5809304320b9c29c9196891b3fcc2b586b70fc6475424690568fc71adc5fb814480871adc5fb89bf00850b9e672917518f1010e02183390d6e34bc0868bf715d62bb42cd8af885cb2c8c597859b164102f64b480bd21b105ae73a8aca808716543f182e70d6e2fdc57c85950fc62f740b5859b17fa1adc5fb8aeb0a8214fc17280e11386010a172cff3063e040c35b8bf7004633c477881fd0a7e356421e806f097a0ac439a86f70eda1cb470b896d10c60b9455a4bfd8b2a1f8c5ee816b0b361adc5fb810319ce37a481d80e101c6283c7538c7d23822bac3b6860f1a052f7635b8bf7021a16543f182e715f22bb42cd856b14c22ad453f8ae915d60c9c07a85ed0eda280c7db8acc93ff008c77849d38046270e2078ca085cf040c35b8bf71a5e1e5c376839505ce1e0c4738e07097a1512376c7970f121bb404186eb01c615144e1802308791f8e35b8bf713a61f8c3b28ae70b2e2baa4e9c10d1d5a1f8a43bc8c51f8d1c563f181030eca1c523f1c643021a48ac08187158d6e2fdc5308aef14fe2b9c57585110e2a3d045794715888a2b9402384271bf5190e35b8bf7137d0f163b48bdc84e32c4c5ba852c84431dac5a141bd92fa25b4924416b8d6e2fdc576810d82061adc5fb87a3186e2e343ac875b0ade0c7c086802302d61d9c3b287630e5a2b9c59b8b29194211142fa822112fa25b43ca86f70d5607f410c81bd09ee0662110c5f51d5d06f646d88df11521f1c1728ac114f62adc52e84271c5105ae35b8c370f462e340868023194211143ad831f0eb215bc0818bf704421bfc35581fd0432468c39986cb0ed21dac55a812b0e5a05ac57381bd05ca257c43388bb15d215447e989d284431adc0ddcbf715e505ae5868a77152a2b2c58f8b2f0706011c691887708f1051637f8af2821b1adc3d18c3717ee05140868d8f0d6e1e8c5c68bf7186e32840a2c465219e025c138410d8d6e1e8c5c6810d194104ae3f19221161d043635b8f410f461d6c18f87590ade2e3461b8bf7003e043435486af0dee1c1462c81fd03aa05140dd82210c0e1db41e2816b05e60d9c8c292250c8604ac38a872d93fe2b3238acab505ca2184439918b15b9190e30385930c92068a172ce81232a0c220b5d1e501ce05ac0d1422182061adc3d187590ade2fdc3ad801f037630dc5c6831f0ede088406291e501ce0e141d2878f12da233443182e5244214c42978383158a168418485d993a62c821cfcf9f0a620e0e586842716a50b9655c850b0611088617983d9070608820ddc1bb05e60e5447382218a0e381a0ddc2e70363039c0b98788828b1bdc35b87a30eb60c7c3ac856f171a30dc0818bf70e2e05143b380830ba606c432c85e515ba27fc3ca896d10c6043c56241458d96007c37a8e8d06ce09dc1cf876d028a2c3453b8a9515962c7c84c8b2f16a603d42138d1b061105163bb895f12b22334607878d15d617d40a28b25161e2bf4213910c828b168458c41038d6e040c01181f11ea2088490887150eb205142b78bac828b088490886b70206329c19c802303e23d4438a82e50eb21b9436b86f70dce48945d786cb12761a245fb8fe1037617648f281450bca164c7414145828a1e322ecc3d915ce385c4b58c6d1a6e2be2172cc55175906ee29d82f307b2385c1b3896b18da06ea110c2210d6e040c0f88cf100462fdc5d68c55219e1194138c70504e1088608181f10d6e329c5d780230eaa24ec5d680e30a8106ee3bb8af8828b25b44be822282071adc08182210f461cb40a28cdb03763b942308570837708843d181030e2a36ca0a2c103028a11840818145081e088435b86850e2a400c10c809303fa336436586890f2e111439687a317ee2ff47f9831f05ca) (ReplayFast.packedGroup 6 0x1a142f987071bfe485c67383df19d61e2214bc29704da0ac23cec6e514361e5c35c85ad0f3a485c14b82b08f3b1e747018e070f12141c4734d2f81ba0232383c6b70dca1a1c3cb85f317ee3e3c61b870711ee382a161c6b70dca1a1c3428797186e0434697833f1c1608548e681f5081e09cc13692110f120b0c39d4e6b83fa382a72cd1e505dd38b61968127024a069c7d74e298e460fe2710c40f036d383e36b8eda85670fcc1fc8295056532fe23290cf197d38360938129015a0362208c7310e66141420891fb0d91382e1d386af1de246a483147038e021c0c00c4dff8ae222726fdc2bf11863a026ecc7091cd5370623191a5217d022e47f88fd119a31b41cf808b1f5536ee48788cd103e2ee416985329b672c246f98b4e9b4f22d45564d918bd636ea6c7c16900e1037e06f808c9aa70adc759477d92fa23340959201243e47ba362c6850672329c3ab904f03e6336c5c6810b011a156c20a877d0d8a38b450d8af297df2fbc7e947578672413c049819d22b51d463ab856b010e1ad401987512206289c8b6904f011a07cc340855b082a36346a9868d21860fda6c6d1810371354e1db90f5077a124424290d10ede239c8154d1b8a223e7c2969075019e03247df4cfb8df60eb43c74cf18b3640c47184cb9957e27bc56b48f18f5223c2650c76921121b22332c6651df932161e990e298ff182c7ec4c4b88c2157c3048c4a847701bc11d904706c9312e2b18c850abd305684890da98071a1c34281f3087201c25fdc0e30b9e15025f1c27503ed2f7e8d284ec96d317ac5894a0f9da626c2048c3bb0031023e3cd8c56811b0234048808f003126be36d85070e6125fe1c483bb07e9253606881e506420adc4888c150131251638387050031250e2b98656928339642b3493f94ce2a1457e8b0f23f22c9249bcdb916cd099613282b292672b4c15f8aba9213038c03848e99d822be2087cb69156a28a44f28af30ed62b3439682bf11d22424347810f0e9229fc4a38203181e3cf467e492590d2371248dcd3314fd24265b48bda920b312c77949038322158247bc1d1043123be8178bfb00d123a65788ab515e61dac566872d057e0e7453f488b83be002c4d782db02ba24ca434c78d051e1e423ccc6b714ad1aee35c8ac68c870cf455a44a799ee2aea161c7990e364462022ce0b103d009e19e8c28804b131429f401d884e298a00dc33905dd00660228019003600740138909004a246a022c019003a006c0138909008a25fa012c6ff00490a2e253852c806f011c6e840279286006400e801b004e24fc3b1891a804f0a2c32186bb003a006c00c8747128e2de4013894517c6240c01b8cf101ef0ca4103809a806f190c35d894918da2f7c77b828b065e251c607887306aa007400d801911de00dc481917b00ae42ec4828f490f21009e32186bb05161d1c4a38b79181e253c48e801d00360064477888b006e03dc194820709b2009c39f82c305821f2c37d892510d21eec3f283b301e20c22434c0f7004e190c35d828b040e1d1c4a7891d0e7e1a742258936804f009c07b44d999c21be426c869e804f0a2c32186bb1236007400c801b073a0eac01340f7803a006400d894101ee148c32186bb05161d1c4a4887306aa31b4477888b197221a463f8bdf065e23dc39f88e9120645ec7c38057217645747868ba71b4e3ca40a88c0291ef37d448188e9876e0c7207bc0190036007407b894d0a2e23dc3b4891a81ef246c00d801d0032283c7b685692109012e4a38b79040e0ca44a7891d0d361cfc18383030312199434f8f3b10fa311c6e080f501ee23a43d9804b1bd9307e60b8f768b0f161c252877497c71dac48d49058c861aec5f1890494773dcc521862893d7165c2888c1e920f376434f47fb80d217d478146438036006400e80251286007400d8019051627ac7af864317be0cf40a287fb0d7224dc4838a3b129a354c86c4a3b9212197c103845119a2247c45d89251ac21d0469147fb8c862fdc5ef4643926e006c00e80190ff62514321876d1476144414582c91942241c8fc89249943006c00e8d1a9903081c19082b701ea4744634cd8907011fee14589eb1ebe0adc3d2801d003600646a9894d124a24dc63487fb0ade1d6465486b91212241c32f8d6098d324dc4928019003600746a9894d051627ac7af80450bda3dd448486b71941190e4f58f5f05160c8415b82c90036007400c8903075633ec6a9894d124a372c07a886110ce0d5445d806911ee1d94634917b05ba03143218c8099f7006c00e8019120633ec00d801d003225144f58f5f07560a2c19082b705922424019820714760c0c28888611bea197c68d8fe893d7007400d801912860cec4f54d538ad6283a68dc6b9239933ee00d801d0032011443486b70d5d24163a58943003a006c00c8905003a006c00c8ee106522f7c678cc7f1281339678c8db51f663f947e187e099bb150c2618de8992b12f42618658991b06648d187071bfd32162ae819f09d9316619e868d1892085405e4c459d2e1e3244bc3671f5510b60218714836f3b9406ad0950d5d02c6329865b02de06da006cc6d182e14447d587750a5a09840ae84af0faa1f0c02f87f7112e24ac622800d01aa0b4491488e0801b0034058842c988b305c288852d095e109c36945df9bd2150c21c85de97fb47748ac4bdda0ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c3b186b7099a04062918e29245a04045838aab14e22a3c5f48b428203148c42d91490b2e04023cecb4b0f3a2c12073c797037a0f2419d8bcf07a62fe429186b70f12399c0b985712206039a733c3c906761e5c0de8bcf0f1216543b18767099a1adc1588bc71c53361c5838aab15ba2d3421382b923712f3e3c18e2887a70f2419d81bd0f2e0f4c04187830e46399a1e9c79707922fe419d86490ada1d940de86b70f1230b428383d31d1a2e2c4f183bf1d2e18624f1c317062a2f3c4f143d387ca0f4c0d99177062e0c5408582a1179f007c10d46498c923a22376c5d11859040657f810115450f26572876515d6148c3768bcf084e1d9c26681bd0d6e0ac43cb8e831d220ce417d8a27220615b40ec90d903a22f34346810707921d8c6c380551bb619e43c1859712260f545358a8906a613dc7a94e918f2e2f3c2138767037a1adc53f8ab515e22b342708a609d071bb45e78767037a1adc7488523099a06f435b82b10672289c3b18d8700aa0e5483e908f1d053a4655a8af115d22b3415f865f0bea466a5e7c2b115dd1bb61588aef099a06f435b86ed0f3b2aa454691f914dd1bb626684270cbe1bb453c8a5901a214c446487ef0ece216a376c4cd0a461e7228cc5f515d113363768511099a06f43b285190d6e0ac43cb876717551bb628c8e9a899b1d9428c84cd0ec62b9c2888b36899b1d9428c879702561bb40de8de11eea1adc7df82b11db21d045fc833b0ada440c0d88e91065a2f3c0f28fd914622c44589851d099a1d9428c8a31037a37841588ed903ca0cb435b8fbf1eea1d0439e8771121a0d546d0867905b60b7c2128261019a1b52266c32d008e200c41a88a50452425c0fe84cd1c593f663a0851117d22cc25b4cb6916213efe59a8511162d3dd657f851115f53b66599851116293786543851115051bb6532851114d1146e037806b0bb60e420d8cbc7058606c46f0451985621e5c7ba8ec117f214645e3838f0dd914663b28ec11eea087c3cb8bf90ad63a1c3b18767037a1adc1588b290a2e146428d8b3315fe2a1c4d48aa314d227d451c8ad5166a079476c4f7981e6294a7bac797037a1adc15887671eea1d947bc8ae90ec615ac3ae831f1f6e11145628af10e5a1d0439e891b17222a3a48dc865123a246a7dbc55f0ac648e40cf909b0a853dd63b281bd0d6e0ac43cb8f751ef23e445508faf867a32441c782ef0ddb14e43764f91837a1adc158856b1b9a48fa7bcc7410e7a145c57f8a8714d22af46b08b349eeb1d8c3b281bd0d6e0ac4164923f1eea3dde55d851715793dd63b281bd0d6e2ca428b8aff150e29a46408b34972b06f435b82b705621d8c3b38f6d10c22b7415b8a7107560c8c5ca80fe9edb361c4704e0795022a146848a8c9a530ac43e64a37952e29ec55c8a5d23f22ada2eacefd157906f63b287970eb206f42b5856f1d0e1d6c3b385d506720cf45758ae914fe2ad45668517177e29822eac7650f2e1d640de856b0ade3a1c3ad87670562381c19d8d290baa2a2c56c8b25158229b451b8b329a5329e45518aa1152e2a6452d8a378a2e2efa2eac7670ec61e5c3ac81bd0ad61d942b78e870eb6381c19d85d50e7a223c59445d585621e5c3ac81bd0ad61d942b7875b1c0e0cec3b3831f0ec62b1468e8a371a162b4c56b8ad514be175446b8dc2946f347474383ab1a52299c57e8a85008e07942ea8861146e03fa2eac90d06aa19e433b82df082e1b2c06285451c1217541578508946f20d44b58229146e1e52694ce8714e234a47afc517166d381e3cb8759037a15bc3b3918e837b1e5c3ac875b063e1d8c3b387650562381c2b68f5f06720cf4573842d17562ad456685111b0e1cb46fd82bf214a165c0de4bab96662bfc5438a6915aa2c4455e8bab16693d7e3cb87591c0e15b47a4c7630ece4592781c51116313bf65998aff150e2a8c534894d16213a465518511153d381e70387970eb60c7c3b182b1133d24fe49f8aa0972b0eac5ca499b95322b4456c8a7d13362b3a703c7970eb61d8c19e8af2911f2b1456e8a8f177e29c242dca7d057229e23ceca61153647e4573470783ca223a061c0c30119040615c8ad123f2297a020c101008106f66c3872d11721d0c61587c704e206f42f592450e0e2cd20decd87103e06f2269c4d3166501160228af085631ae43cb875910b60ac435c86e50d0e09b434287970f3a1d6c0fa829700460f7c748878890b70ac435c86e50d0e09b434287970ade380c3c4879d0eb60f7c0fa8e0700464472158c6e50d721e5c3b1873b0e660ac404982a305421d94342868719e6105c0ec87670f3a1d6c3ac831f242e30dc2b78645025644743c4802106ce30b4085831d1a3a2a6c16d885b18562c647bc853085631b943cb86b909ce1ccc39d87630f3a1d6438992170ade19141584ee185420a4c3994297a42e0a5c3434eb3a222408a4f3c09313cd0f9e39a83e70e613aa621b868a9d3b3e2c53c4e978f120f448434e8d855a443a16ac7ef121623245dc82d50a613a263c28f911c05072633388e103921a7200ec01d14c93a0e3468ea9179934d62e68d3481ab03543544e75871e339e3d08788977f03d41938d731b123bca383cb91150d0e660118bbe83630bac0d842c3871e020c391901105dd0ac615887970d721b9434387670f120e64161923485631e5c35c875b0dca) (q (ReplayFast.packedGroup 6 0x2b6c5598207026615ac56f8ad9075203ac2b1844519a2246448e8bcf12de2a646e68a0287532b7c56d81331566081c567856b159a1e94648875d14be347431d831f008e018a099cacd00662b541d48ad715a2165c0998ab315b6144456c865f06762b3c2138ddb03b2289c31d43a980662b5456d83a915a2144456c8acf1f5e2b4c65d87c915310ea60998ab300662b6c56a8ad115b2197c5678faf15a615b456f84270a22039c3d18ae305f616843d68a991b76257a099cadb00662b5456c8ad114be04cc1d4848d15990ea617b8adb0a22197c51289e1153234741d480d1103e1fbc3a185a10b4625b4464885315c6354c07387f923c203b42bd87de891b32ec5698faf159d0ea61d48a9882670bdc56b85970bd62b3456d85110cbe265451289e10266393c402886923c21f94073888915c623fc4af8db51e6212341d4cd1d12ad04ce2f585970a2225b44b58971111223747e78901102214041d48ed902653ebe2fa8d830b423a5c5714bf58d722fd27c8c1df1d361ee27bac4dd05061f827b6c6b917ee2b32798c5a10a220b244ca8a250ef21dd436690b302ba054c29788c9111a14042fa85eb15a632ec56b4f278b6a033c6c94c3d8e96252463685b3187a12bc3ba4f219dba02945c24f0d9fbe06aa777c5f11fbe18a276cc5f120d9003660b800d1f3d3a6e39e87411e613a5e0738ade9d2b1b8c6014e918272030a155c5cb212218d431b82aa8bab197c2ea4d97a49a14ba3a8ccbb0ea105262a48d9681c31d1402b408d81c2023209fc13f011904e609c808c8287050c0464105820a023205fc0bf011902ae055808c804300840a4401f803e0522084c01f0211042e00f810a9d072a548698b0c9ccf2a1c2d08a829ccb29dc54a90d5161939462ab8aea8b3f14442cf842319ad38a67938b1e9c3f03147cf40dd81ba1b5c5f04db38b4235c26cbce2f23ea153c68480f514c536465308a7f064e2ad2697c1f103ad1b7e5788ae914c229fc55a914715c91b1632a87550cb103763b586e301ba486436b8af48227081c4318837064e08a4089830681bb1b7c3b486e30dc21b5c3658d2f1c3e3fd43ad868315ea43043d382ef018a03743628b6524561dd44ac8c0f12be23348f08b691f3e2ce2697c33d15e934a688a8b16822304441fc414182820232614cca71a5e0bba493c50f05b114961998a90852b1cf43ba85250ce904461f9829521a103e64a38111181e21a2025c329129e251c025891d16f221f47328d3301f21cf439f89271b2e39443f24be18ed6457a5efc59b1b212f3e15b865f06423c8226cc207106a218448c896b044a3cf483f84d917892e563b58ade872f0e5c1774b8780fe020437e49d78ed62d72499c76d22bd06de0118461036d230e4eb88c2923743cc1df86af17be0c4c87048c3a1fe157470a48b983422ea23afc76d20d1116622c875e911f0fe41f8819317c1216e23086a88faf2a248fc8b3e8f932b4452f8acf14fa47e456c451b94ee2c7c28d8b0c8f2f02540d9860b097d19265308a9b065a29fa28dcab1152a47e45a944cd95ce344453041b183622d0a158cae714c22a6c8808aea84df29a459a8b1115fe2a8c55e826f150d06f62cb8db283632c645388b37116a2aaa080caf915ce481c57640e7837a1adc3b18b550eca04043cb8ec117f2039c2b5856f1d0e06f43b38763056206c42668eef0d6e361c5558add169a1adc15c885b0fde0d4c45d890b148a3424703883914ce079428d40e781ce1d9c56881b105622c540de911f153e1adc58b8a8315f628c44d084cd14ca146e19680470572197c6fa87ef106a24644858853045a41fc33c8f0d196e0aa421287d683630404760833b0f2e2fe43b281bd05621f241c782c30f123504324851b20fa423c0d8485b857222e22eac45111d634221e9c5f515d50f262fa8a868203039c0de86b702020f2458b87c915e10f263b18ac502020f243e48ae50ece06f435b82b10ec613343b283d30ba91f263cb82b11f5d17566c385d5040e361c53883270f92114456983ab1bf51f266c38d331232247c7b688bb1a4624ca2eaca87150a29f422885f523e10f4e0de86b705621e5c1e487631b0e1d9c2b58f910eba3edc396831f088a246c54782071d022b321e4c76701ce13341588b1515062ae45328ad11d2a197c19391071bf504063b380e7099a06f435b82b102022aa45618b17247e2e52080cd1d1a52039c266865f07922bec5418a65153e447c74a832d02010f26694865f1a3a13343b281bd0d6e0ac491f83c9156e2af455d84510bea378a1e4c1bd0d6e0ac491f8d290cbe347426683c915022a1452c8451170d0f260de86b7056248fc694865f1a3a133410383c915fa2a7453180f50642230c18343c9837a1adc158923f1a52197c68e83c914b6358455043c9837a1adc158923f099a2e52080c0470f91039e2668765037a1adc15885230792039c1e981010ece1d8c68e8d871eda22e44308c2b15ba1e742ea885b0ada30a418f8b4d0a4628dc1d58b91150229e43e2c7c514b1216e291893f0bea223a080c10107a706f41e485230eca0ac43cb833d071e0b0c3c482ef05da3244324851b03ee007c86e40e78792148c3b282b106760f4c28d80e710b60e3c5e382ed2302464a42dc3d3020306f435b82b10ec61d9c26687650201039e3b283c907a606f415880e7071e) (ReplayFast.packedGroup 6 0x2c1c18b831d151e0cec0fe8b5f14e21a9e86981e5169918e630586090c7246bc00c443b96ba25147838b29020e20bc5a1860b0ace2d7421d8b5f128a3c1c59481070dee1a9c18c831d063e2f92417c77116ba10ec5af89451e0e2ca408386f7002a1d3446a8b37128e30fc60786a7105e1e3a21dcb5d128a3c1c594810720622aac21d8b431f0e4192783cb5d1e0e1adc8e28af29e0f2d744a281790dee2c1c3478b5f169a1b3c5028a490e8e251c607878f19ee1e3459b85fd0eda2b741d687e50f820eb43b88b5f0e8e253c623817905ee2a3c00a8bc514e2011c783506581560f0c18b906386762bca82bc0e91a292f961d28be4a0871b345028a491372022456e44e78e66139c389503998aa2ca2818c3390289314e1eb89ff9b46314a3fdc77116ba2b1459480f5002a1adc5fb8aab012a1fec01189ff08ca07f435483810dee218c4b68d4c8ff7024c56280f516ba1adc10c876d0d562cdc37b87faa05732ec59480f5160e3584228874111e9405e2e58de8801b16840065011806610b47fac76d1fe700440554fe991fe32647f2c0150e953f8615790909fb3011c5384f798f52251481c8f789f6f1db459b4faf867633227ccc14323b61dba7bcc94500320ab43994f0d88c2118c08391c1020932be3b88015022f410c5a1874b128e254464c8c0f120247ac6da8f19022e3dcc7bc4117a0861d2c2588951120247ac4a38c0f10fa253c45485b11ef232bc22689b9169a154c36787c31e6a206c08b8f0c9ef31d2c4a38c0f0f1a21a43c88c991eda06247098b4d0d9e26e48754f6d969a1b3c7c94f5f8f5214148c486050966121c7af4f6b8f5241dc2598f5f80e2184c4784f318d9e29247908b549d2f17fc83d4e6b8f4a3aaa4f1c3bd077e006200acaf31e622b145388a8f065a2aac1998b5f063e2d7436587a50be6469c7558d870a061a3463c81fd01d6005474b8e6b20fa279c1bd8a270ad62d5459489e3160d0056037838b002a3d7a281c3bd077e00641db87a51d56469c7af8f6b1a823cb48ab8a2707a2140c29c853b22d213227b5c1f720fa2f34085856b00661dba7afc7a5028a01bc1c582af22ae34fc0f68d8d209e087c05e49e393c611440b18f5f11e93cc6547832714e13a5e10f868d20fa289a735ca8f14e20ccc1938b5f158a1a3483e8d409cbf1ea486083f307e206d4157807098231d2c6088c4c9c930dec63a8337076e332418a819706ca0a640ea826710e1065e7248197003d39260608197004137fe2b484630abd374667086f91f3111f6213873d20d634340f281e703be3cbc3e987d5096212ac29a847d01a20122637cfdf0359301654c80ab15c22acc68e920296fb1d1c6378ef68fbf0c9415b8f3c8ec31be4602454d856e0c941ba8e491a2902ae56f8acd0a9a02ac35b8b7d15a22fdc3d28a990ec2227453e833b15b2297c559894d159d1f263d28dfe8a9b2b342a6856d15a61e8c055810d0d6e2df43ef8ad08a9b297c5678acd1ba2257c5be8ad101561adc5fb8a9901a2039c571912d0d961f2446788d3172e21742a68ad914fa0cb404c454d81561adc5fb8a9916fa2b440e3854d0d0d1f265be8ad10f9214d47b584170d0a2b626e8cb7d15a202ac35b8bf7153203443e488cd10ae14d47b5841715b2071c344854d8a9a2aca5becb7d159932a62b78bca96fb2df456f4c518ade31425bec0ab1cbe1ad46e887a5038e32a462a856f16f9397e6e88a5f01562b7c35b87a50eb6471462a8acf14fa18ec18f8ab31a3a011c8ca806303fa207456e4dd18156051c56f4dbb86720c545e6819d20c12fb619c8215062a2f345e4c19d02151fe672b831c8f9302ac3fc8ad10f9215bc5e58ade8f931fe456880ab15be010c5e487c90ad62df23e4cadf01561adc3e4875896fb02ac35b8add1e822df440e4bc995be02ac35b91c515992df622281fd1cbd266e0e881f48ff3148c3fc861b1d2e33b23fcc0ab15ae1fe40868ade92df03bc06489578a62029c09247f981561fe435b8ade8ff32b5c3fc8ad318ce2b323fccacd0f4e1f7e2f98a9914be034428785490a462acc68e80f515320c8c56780ab14fa266c3e8c0471cd6217a246cb910e7e1f2a055cacd159e1234568803315aa14440558adb15be039c35c81c715c62acc2d087d118ce2b4c8ca84510aa2235c60b8d69082e11a456e47d181562b7c0e3848d00662b5456887a50d722b5c52f8a1b0eb62a6468e831f13d607647078adc8a9b07646a9448d815612342a645e78d722f222a6cadf0a9a179c54c47c98f4a2b322f3cf6d0155153605586b915b629f45598acd0f4a31545698a5f19022b3a246cadf038e2b321d4c4830a8505fe2f387d1132504ce2288517114a235c2a88bed01e63742055ca7d15b62b640558ab307522b4c32f8acf08a234cc48f88bb13e603665be8ad481570ea45698ad915be039c5718adb0266148c32f8995144a2784566821f06762b5c53e8a5f159e17b4023845117ba1e1c4e386fb121620044518d3d1e1234ec05b896d1b6a3ecc66287d90fc20e940bf87f502f203cc645831702420cb4830810b0156036205bc97d1b3615342a98cd1016e3de21d4cadf026615ac1d491a715990ea653e8ab316fa2b54099856b15be2b6c56c8207075217942f590bf17622b5c22280eb0f4633443ae891912420c7c5e787c715320c2465a872c8753))) (q (q (ReplayFast.packedGroup 6 0x2d7c35b8f8703762aaa07dcaf301f62d0c3b8813b0dee01645628fe5128e102c6078b3716ee045a07dc77100b22b1407d83b502763f940d98b5d0f521bdc0bc88d50d9625244a38c1718da303c5bb878d0f1e2b742f283b10506196439d8595055e1de4848861316322cdc7cf85f902ba3db2141c1b30f521c74283897e82770ed40bc809301f61dc402c8ac50d1e2d74365831116861ea43988733151e005428382af00e22814524874d129e251c6238c0f050633f41d283ab15ba0e2409d8365048e0754355431188762cdc30d831088771dc402c8ac51fca102e2f5859b128e254464c8c0f120236d47b98498876b03ec5ae86cb1ef20ed45948caf160d0ed61da801916ba03ec63e43b596ba251436580fb1ef22d0c3b883b5166e0ab439a84f71fd236da1dac6cb16ba03ec7bc83118eda1dc402c8ac515ba0afc1d58b430d1e00543a68947181e2de46bd843a81f71dc402c8ac50d1e2d743658a8f002a03ec3a68949129e251c6368c47181e0c440098283081617945248b4d08fe251400c84cb076a11342a58b430eda410a23fca490ee201645628a8f002a1d344a78c47128e303c18882830d1e05e42a583ab022d102e3b88059158a00543a68947181e0c444f78116862313a407d847f003205e43b88b37151e0054583874d128e303c4a788a91292237446a88691ade102c1888f6c881701342d38d1502a616142c1840b09ae12045028fa089d303ec23f801902f21dc459b8a8f002a2c1c3a689511936251c607894f188e016456288d50bf20a0c7b685a71a2a05640ae882e85070ec4141878e88ff2cdc23f8b430bd611fc5a18771002a1d342658947181e326402c8ac51b6a126646a8e4f0c7111fe5ae84cb0ee22cdc00a8b070e9a251c607894911ba016456288d50f521264434879107663db42d38d1502a616142c1847f0a2e40cc594449996ba141404a8b3700b217942fa8b290f0240cc24c84b90ca615a458c8b4d092b1444018c427006111362828f5f09d23daa1dac059158a2d743658e110bf6393c5948b371686118c7af4283960e080c1418be481f71dc400a8059158a1a3c46a827b01f60e941dc8749128e303c5bc8c9715ba0afc79e83b48877325c3c888d50be20ed67b6804d0a9503ee5ae82ad0126025c3b8801500b22b143658749128e303c5bc80fb16520ed472783b30fbe2d0c3c88aab0f5246bc2f285fb0a0e1e0459b90c1092a0fd43b686510c9a06d468143b58ee200543a4894918da326413d8b07151e23541da8b43089a3db46da8fd70bd610ea2a5ca0519f911363a489511202251c607894f1152326403b807d0bde213c6b78ce50d9e2d321dac0fb16521dc45ae80150e92254464d894906aa0ab413d8093160e2a3c02c8ac511aa1b2c3d491af0a0e0ed47b6814d0a9a01c4555838b07ea069432086510c9a29c484e80470a8204a40678b18876b1dc400a8749128e303c5838a8f00b22b1464b83b5075617e421dcb37022f1db456e40fb8ee22d7400a8749128e303c156827b160e2a3c02c8ac511aa1b2c08b8e11235e141c07d8f6d0bfa0ed63a48947181e253c4548d6f06233f0c53840fb96ba045c3d4874912a2326c4a48355029a15340388aab07160fd40d28a7101ea3f0202ccb5d0d961dc4583843b06222ca4579801518222d7c3a6811700b2251c0bc85ff181e21f43c88e970312145c2a98b37088a3d7c785801880b3152c3b88b07062200545478b2905ee23543a6894712a2303c43e8c9b00b22aac78680fb187e3db207dc745089a17f464b80fb00ae0ed43fe88869e1b1d344a88c9b128e303c4a788a911aa011c3538f6d089a23cc23d46a786ea033468a815b199d0166583831115e62a3c3b880150e9a254464d894f1152311c4a38b290a96235419b86a71eda016453880471e1a076473b8c43007a2f122a5c771160e0c445798015151e30445af854b0e9a253c4a38951188e303c64d828103b230fc555833714e23c3602382ed05e20d9c0628d151e0f056c0944c3f86ea34540ad815f199e29c2608caf316ba1adc8e24be59fb208aa2a5cb290e96251c607886912a2326c4a788a9022e186c03a88d513722d343678b83102e22fc0d6903714e2011c2a548d58d9a2d32417cccd14e11a9e607844d11e63f6423d4311862220bc3538107063a2a3c3528317088a10ec5839063020e0c740fe8317063e2d743658b5f0e9a253c62388a914e2011c115904108f51a9e353882f0622118c2228b0716ba395c00c831d062a09ec0758f0d063e1adc5388b5f151e011c3a690d5129e251c4a888a9181e326c23d8127191612ac47988d48d4f20bc1888463088a2c1c5ae86a71cae006418e831504f603ac786831f0d6e29c45af8a8f008e1d3486a894f128e25444548c0f193611ec64b8791024e12ac0c088d582ae3db2353c82f020e0c5c8318b5f105e041c18e8a8f160e07f45798c4914e21a9c555482f862243cc57944e58c12182c00c431195e610ec6aa8b0716ba1dc427280eb020e0414538885b0d623c2c35b8a8f002a07f4188831300322d7c02384cb0e9a253c4a38951188e303c64d822b024a049c15381a502ae0fdc1f787a906ce2d0c68a81a70962187c31cc8691ed9139621d8b5d0d961dc42b385630c722d0c41783a513c613943068b37002a30445af86b70f4a1cc2417cc491556) (ReplayFast.packedGroup 6 0x1bbc46688371f3e12fc062833900360bc41b381d91f5625644b18c0f12021e4431483a5023a32cc34646ef91fe257c4b687790eea09843774621818a1882377ced90bd628244de89248d4f15b45a241958ee215ac2b6819513ed18e64f190bd003106562b5856d114206540218ff48c430d9c00d4613871e0444176412385e207cc09182ee8baf035c0058fba872b38241ca85d68bfb435461890d28baf38240f982f31c1207cc2eb86f10a7a1a2a2e3c59b0b8d157603786ef1711153e0fe8dd8897f2ce46d38a7285573e242b682ab1c9a158c30584bf0b16426c80b44bf8556393430586090032315435e8f0b0e162d721f6c6d91a72471a155c56d18aa153c2fb82ab08fe063435e905f08c61a9425f80190aba0c741e083ed1d6640ea1f6c5950b9a0fb22fbc56d20490aae2b6875d063e31542a782ab082e103c647902324963564036806f222212f423186a10d4a152c40a860b23220fa41f08019054a1e2411789d701562a4468e8b4f158e2ab47d183ab03ca402443a42ab8ada1d7418f8c550a9e03948ac853f13b6118c35084610b2a172c84885cd1a720cfc24991e70f2e2ec400c82ab0ede08e436486cb15222d945a78aad1f461c1c6eb458b8ada39342b1860b087b426c1f1843d0a85153e2b68cb515e915362d387d88a9701c48488653097a14fa28fc9030cb5140e1f1846689f306cc00c44e9a33e296c1938a968743382c27480970126084c8e783a1081e3c72274cf051c15139e2d08d1a893329a40688b1088ff15b481e444d969a2a3c562821f238a469c2b586b71b0e03ec5028a4913722d545838b4314e22ca42f68451138e242c4ac86771b421ddc0ec8d431555102e4868c6d0cea1dd420b92408623145c2fb80f30a9d0a362d88d14831b182c612413b8d3a0a3434c40fb95e604ec02c8d87031a2d7c07d831108162aac583844d0ad615bc5948b4308a23e1c055847f158a0cec1db8317062a03ac0fe88eb0aa511fe09d8b07031a2d7c188844d0ad62ca4538840b15563204547444d960e102c5558771031a2d7c1888b5d0f4a04ec02c8d87137223543658bf9151e00545628207056e11345948c5514e20394023801309062cdc075838100c621840f2835511c219944fe8a411c96147c7cb444d831a2d7c5ae87a517f22b145478b0708162aac09d8c8114e1102e583840b11b624745ae8771031a2d7c188813b08762ca4228833d00b2361c365869d151e07f41038ac50a061a32205ca7102762d740c68b5f062210ec594845101f6102c73d8ac4887715ac6e6440b8ee206345af833d062203ec5ae87a502761b2c17d8503062e15ac0758cc316510c465838b4d14921b3c1888b43031a2d7c58c805900662cdc28885a101f604ec4dc88d5084e37cc53888c9119e305c466888d115223f47d985810c4a110454784f912621202188c18d16be0c4458c805900662cdc2d080fb02762d3465d8b291b062c1a188caab163206345af805900662cdc28885a11b0e2a3c5838df1169903ee0c68b5f00b203ec58c8033166e17ac2fa851116862ca45a68cbb160e2aac54791f914e103ee3b8818d16be04ec02c8d8706222d0c5a6821f0ade1b3c5628a0514e22a3c00a820701f60ed615b81e5179e1362188c18d16be2d743d280590d9617ac2f68b37165231542b5801304f73734072418d94e201646c3813b031a2d0c5838747129e24747d889511202251c607894918da32644dc8b4d04f60c446da87911e62410c76c876d140d0c4609d8771031a2d0c5838747129e24744a38c0f169a254413d80591b0e3ec464d894918da26e42f88f310b6206a43bc815d151e0054666427b827601646c38760831b2c1c02c8771002a1d244a7891d1b0e04ec4a38c0f1ba23ec44548c4712922a3c5388b5d0f52186c3a289b911aa1b2c02386bf04f60a9c15782ad1cee08ac0e08207040a0c4439886f71ade1e3c3108699031a3db4026922f0c02014c163921c8623097c27b85070a0a3d4c03880190ce605340bc8f8c84f729c43a4894f123a01646c3813b128e303c6e8895119362d743d488d50d961cec39984e70a0e1bdc13d82a31ade1e3c3e5818d158a3db43538aab066e397a0ddc5a71ca504ee02c8b54822f322443240fba0562aaa02cca710ee2016456280fb16be2d7435b8af317ee2aac15b813b12da215c00a8a8f022e2c645a681e51221045e5ae80fb16be32a45a18059022e251435b8bf70f4a004462a87fb015504ee09d8059158a045c37b80fb16be2ddc3b680aa827701645628b5d022e25140bc86f701f62d7c35b88d5166e2bcc5fb87a5155629c409d895f12da1e343c78cf70bf20ec45948f6d18aa3bdc58c413b81f62d7c5ae87a50d6e0164562897d027632a462a8b431b862ca209dc857119a03ec5af8b5d0d6e2fdc5558059158a0c8c15b8b19169a03442d08511122219cc299411781f62d7c5ae858b16ba03ec5af86b70d961cc427b8117015606ec5ae80fb16be04ec5388b431f6e2d7407d8b5f0d6e01645628db711fe23344be88b51b8640e458c41bb81f62d7c08b80ab16ba01645628ca9021a2c643b68aab166e0adc2888a71064603447cf88c911a61fbc42e89110cde2d3208bc059158a0eac08b8b4314e203ec5af8b5d021a2aac1b68ca916321adc02c8ac5112a30dc594413b828e2aaa08bcb5d01f6)) (q (ReplayFast.packedGroup 6 0x35c5858b591a061694023877b095612940ed844f0bf21be426f88a308ed076e080807f039a0d5415c836d03ca2d446368b3b17320cb472582f901ae07840168a0d03b61acc5ac86650f76210c4398287025e1ecc45e87b71616011c681861b1df6294c4108fa904fa08ac41d83530951073665a90a916a1035e506802d03ca3e5c5a886b30cca2d62059c07f18da2dbc12f836d0ef212c4016810117320d5415c83311c961d2447688d900ae2754771407f86aa0ae41b682e100562e646368b6f0ef212c40af807f0cd632b41aa82b906da0b84636877902be2dbc6ee810110e6095479f835b030a02bc05985a11f3604d4408886f01ae0eac0e640d786aa0db40e58ddc81670d541b68ddd05920a141aa82b906da0b844398c6d16de09541ad80af1e7e1de40af8ddd02020eac05980d70fe621b40e6c057066902ce080835506da175c6ee407f86aa0ae41b682e118da1de40af802b1bba040403f85270166073406b83310baf0cb454941cd98da0db43bc8b6f09622e6443982b90fe21fdc40687c304aa3cfc1ad83af0afa04d203fc35505720db41708c6d0ef2057c5b784b1005637740808b9911c201fc19880c7141a2d4460e912a80ff0ae41aa836d05c2377408082c900fe0a145a8407f98da0db43bc815f16de12c40158b9910e60ae43f387b90f861f7440987f7108e175c14385a118da3bdc1b6877916de21cc15c85270196238409a81851f52457403f81cc838731b41b687790b4e2dbc2588b9910e60ae40e181c511c1209632f8b24904328344e08b7280c31cc439986ab0d5214148d180610431134e080835516762a1c8ce8b32850b0cbc74e41c38afa3aec0e19034838b097c41281c484a3469445c41018202001c269821f0f4e15bc41f889d06aa0db415c882105ba03148108bc118020a14439825116722d5c0ed8a7314122b1c584866505f20eac10380470f763ea45c8884310ca311c115827d1fdd20fe410828506aa2ffc5a74821800e134c080821f050a2b1c1918a7289a72bd4142c101000e0a1426985f715dd134e0038101050a1e8c2b7835514fe25ec196832111662ad2142c007020232a42b78b9910e60d541b682b90592087c2948bc105ba0764062902104a225ec2fb8b3309a627f44ef8e1907560a147d445f78ade179a269c6651696383c5aa428586aa087c29482dd015e05440ed80c503b230046368f970f7612742d288430ef61b2c7f7828505120c0c431896d0f2a3b6c2b79021043e134c2fb843c84a30d541b682b90a520b745e08c01173221cc6368a7b14b227545468a871c320eac06386651f5209440e18ecb0f661694410877b0d9a07a2294c2c909d229ec1918a58878b2bac0e38abc80ff01fc09a4101820214a4636836d0ee20f12080c1010a5200cc16487a7107e34ac58a86b50be6319c1d04d2b907e0d54680ca651a560cb4541483f820214a40198355107e1e9c15c836d0eb61adc862483f86da0ae418f833b17820b7469581d901a2360c53641018a5231b43b882c9068e0404573803306aa0db415c8af50f463aac18f8d0114c114a663687710a5239445d3452998da350c294835506da0ae441f831f06762f040ec8d2b1a5a360e35a8689175a008c7104d2b86da0ae416e8bc1059225ec775911e907f14a46c187a706da0ae48388d2d1d5631b41b68b1b1a5626f450485a1107d34b66968b149b070d54588836d0572360a294c35506da0ae42948b111b0729a420c8a869a871dc49158ba68a5314a41aa8d4315ce2c5458d81c7157229941918bc1163235860ec8e0e9a8731b41b68faa9a5b0d54545841914d934a66c586848a5331b41b687710a5226d458b8a01166a34a47df883f8ef61b343678b9910e60d541b682b91bea1ee4330866f1d960a1c7de883e8a530db415c865f11c234ac5888de106aa24340f2852905c134ae6368ba70a220d541b682c9223e399c7f58ddc973328a46a18a311732294404e809f06aa29343d28d2b178228640f28a410d72071c62a8a21146a285407a8d2d07ad2e661aa8051009a01d403b804f00e62e647c6919d14312e666b08b99082e1d244a788a90fd135861978a189a870d546a180d11429350e1b682b905ba34ae50a832d1431071633781c49a3710047bd4d03895e12b43bd44a9808e3d4c7e384ab09521dea672c5a71a29330e1b38d14996b1acc1254cb38d0a3f1437946f18f12405407186f0995f198c652c2c50fdd32260ac815d02510f4e139817100e1088e57483d3044530fe28c878c9863134c5368ac11f722c92309c6cd20ba3a3a0dcc79b03720e3c30982ed1b1a024c8684c258ed6478260cc76b1fe5304673880aa8a3314645754be98ed602aa5f2cf231d212f3e5de80bc97131ae45c0ccd9180527de35b881c924b09fc36686cf1d91240e3b48e8691d730647a948d581560db44bc48959b4a2fa2443c0c5003509ee2b58dcf04f510f62b590bf0ac6067c21e413388a221641aa891d027604ca43acca517e5213e3a08d60905f06cc4bf41b98f360cf41c783f107f2064c5c081b885cf0b9c75748158f6222723fec87d00d11fee2fa8bbe8f2f243460b8d2b0cf11e064858913172e303c4808961198a3c64044471d8ade32d2385ce490edd06de35a81b68e0f36ac35346ef8d6a1a12353cb3914e615ac0ca86a716122a4458d85eb008e) (ReplayFast.packedGroup 6 0x137e126811f13e213444e889d5063e0c9c3ad875d13ca277435c875083f7247c64d81fb13da00e401d89d109b72f9c4ea41fb89a2093408f89f103f63152268ca0d13a22754199824d007a00e401f874d129e311c454891d0456334434f82a7141228144fe86f70dae1cdc4f4847789ee11ea208c33313a1093613e8a0d007a00fc1268a0908ee10444f44477809a19ac13e8a0d13ca28243cf8a110f5227e44ba8cb513d227d42f5859b0e8e25244a88c9918da24046da87750ef23c54806441184fa283401c803f0e8e253c4548479082e046c502435b818a04944e8434f865e275217cc76713c10a162cd876d13e909f64f287a51411092e3d180dd08d2383c3b58410823f092c4fa8517023e1a3c01e8039007625d401f827d141a0a1450885f50aaa235c46d8c6d11ba22a448e8cd10d3e27f437b8a0501ba1a1420b8a09050e27e43d1873109ee11dc4f44287809a166c71887790b02160c13084a502a632b2142c27d141a039c504427d93d200f401d803f0e8e253c4a3891d10fa1a7439e88ca849b30344fe424b8ed228120fcc5ed007600fc2a9411f8d1e00f401d803f023e283412589fd0cbe334448c891f121a22ec0fc89ed04fa27d4126915913f217b42a9427d807e00f412589fd19a2247c45d803b0a2e17d42aa424b823e28340fdc6b9141107e62a48fec832b27547b1832d13a1047e3478745049627d428b90552015029e2c1834b0f21028e59c80e71675028687e8c351c51027e61f876d1c2d0276344840f175901de2d98e92805301340148039170901360268a1880eb1b946168d3480e7172c3684051872a151421c88e705e5013e0598c2e809b029c5288287145201cc03a804f00ee013402880a3147e2924050809d014e29440ca8a550e92253c623822b040e288404f8337143a073417c409f942a01cc03a804f00ee013402880a3147e028404e80a714a2065452a8749129e311c1158207144207f44a88c9b050a076404f90b5144a073450e8315063203ac08f80c51e5906560538a51069e065450e81f9013a029c5288f8303b2027c17980c503f5089e1c79154832b028404e81951292253c4a38951188e21f464d89010456089c51e8765147217ac8f54227814e29440398075009e01dc0268051014628fc3b28767147228941138a35142a09f406280d1145e28c2113c5171c8e1a546fa4195814e3f9a0b1c1e51885029e1ad8a4d1452028c04f8163143a28b40ca87e9148a105c13d8a15146200cc0688a39199e029c7cf419580e601d40278077009a01445148163143a229445680b30f9e28940ca8a210676071c1db83151f1a07f4113419580e601d40278077009a01440518a3f01420274190920c82c728a450d807300ea013c03b804d00a2028c51f8f8d0cbe058c510820714521e9451684d1032a32420b1ca290f4a1dc40398075009e01dc0268051014628fc2f981c7234e3e34516865f09b60edc0ca8a35227a134422888a303fa21f45e68e4701d628e42a985e502c5065619e8771197610ec0ca8a3d146200cc8a28a390117144404544db80e601d40278077009a01440518a3f038e3e3432f8a2d067a1a3463c81fd09a210ec5e744d1946a44f42288917114512de6a0801b0d1a31e40e8821b0eae479c14c83650eda059401044a986724112227c7470b2e14446834419a38607d2051c04f00ee014403a804d00e6028c7c9435b94aa039c526427d813a027c199812883f71d1c4a88c9b025228520fcc38f1451028e13e81f903f6294404e80a30e8e253c4548dad1e822932142c2850e9107ee0a38a4c83f329340fc81fb1eae290219ac76b145507ee50e876314aa07ec0fe8227106a2e6417cc76b1449089e0f280a1013a089a0fdc27d103907e613e895d05f207e40fd81d100de09d452686ff19421ab2170c6d705c2046a17cc95d04fa0be408d8a4c85f309f43418a4d05c31bfc3b486c9096e42247a0428597a23e0a13ec27d050a2944143c333142909f613e8a51050b1adc526427d814202743a6894f188e22a411581fd149a027405186ff1b5a1ac212ac6b121de0c620edcb391c8e2caa0e6c0b32001071679d820119a2136c22b41c389a218a20c3c1b30c9a1c0c8bb41358a1a35da06bc5cf175d02ce080835506da0ae40598b63141229cc0c381c30662291c17c8c6d16de0db43bc84b100fe097c0168b9910e60d5415c83311c961f0c3ee88ed195a204c4238d1703be0a1c4a38135181e38da059c00700fe04045cc836d057202cc06b81c514ea31b40ec81e516a20d5420c832d05f2392c0e68d9f0ef6169459d8b5f0dae13020e6c1e516a20784506861b005a07646368f97039a23b4656877a839b19945ac8f5716bd07160808a9301af0d54636836d0ef2035c7c58ea305722e6403f802d18da0db43bc8b6f09620714470825f0fba211c30d887306aa0b7429388ed038615f4004828681af01fc6368b6f04be0db43bc84b1005a2e641aa81cc8167186c03f802d17320d54636836d01ae2dbc3bc84b104be02cc0e6d19d065e3a8c65640b3816629620e1c07f18da2dbc12f836d0ef212c40168b9903861532059c07f18da2dbc12f836d0ef212c40168b9906aa0ae41988a471c9602cc47687d900fa070a06bc10114ea2a4c080807f039a2cec5cc835518da0db415c81e5065a2d4472582f90d66)))) (q (q (ReplayFast.packedGroup 6 0x13400489548f6701347d9475580123cba3a8c04d1c351a760048f9c8d2b013400489aa8c7b00240268efa8baf01340048ee28afb013447645558012290a2a6c009108903f6004804d01f914de00487be8a1300243db44df8012013460d44dd80121eea26dc0090f6511d6004804d16e11046004804d0fc90d6e02680090fc108c6004804d04610d3e004804d0fb50216004804d01090c1e02687c2852f01343ee405f809a017a148c04d0fb10a160268b8284fb01343ea4265809a2e72129c327152104ce02680090bea114432f8a7b03ca26442948a5d008e04cc43a85d51bc6271c2368425083a0af4485883312aa2494116424d88a218f202ccc6d16c201643ba41fb8d9212e465041f986322f2418a41afa12224248494163967a2d4c58f85110706376a08fd091125102d65e68bc90d1901f628b87fa80f72b1c0738aca80f3260c5704043a096479a01fc04d001221cc15f8b7713de0eac7798d7b1e7a137407e8085016a211c70c835d04a608ca01ec29104c900ee00488691b6a28ea01cc35706ba054c0c1400980fa010c50689d5082201344a88c9b128e2de44a78c47129231b448689e900f200fc4ea86cb02c6284403d803d0072002401d8975045208ac0ec82570552212c41181eb023e2774183873f1a7a2e0c3ba81610eed047e01f89d913ca00e401d833706b60bc201fc9d513a2010c50689e91412047c500803d007e35dc869894f03b2079445489fd049a3fea03cc079141101fe3048dfe80f327a403f89fd008628340b18a110e8e00e401f894f115211e420b894918da00f44ea80790b2a1dd433990d313a101e603c8043141a00ec2a280c521aa274203fc9e9023e280401c803f0d663d44342841700fe27e40d78945069e07ec27b8f1708ea31f445189f110fa07e20fdc079023e28043598685086e3d4420489e5052e1cc439a828507d601c461481f4835f01fc0fd8079023e28043598685086e3d444f28297069e09f44ec81af180509f60ec827d13a906be0d782f8852f047c50080790812279486083890022278203fc11f14021acc0fd80790d0a10dc7a881d90812058c50889e5008628347bc81b3052e01c41a782f921820e244e889d913c2345c03f8948869f07640f889d504fa276217cc0df027205da13ec04304fa283214bc9e5036602543d4811f14021acc02182af04e616b48e183f913c60d020fdc079023e280435986850a7a14dc14b8f5103b207ea14bc0790086283418f8123069e27620fdc1fb13a90a160218a0d03b2047c50086b30b5a27644ea827d865e07ea0b1c9e500f2047c500816304fa0a14504879f08121acc61685090f120abc70442859ed2058a13ec16313ca01e43d085cd04fa3da43c4427d82c601e408f8a0113ca30b42048a0882c7010c5068163082227520b1c9fd04fa27640218a0d007a00e40b189d484fb010c50680390076274413e8285018a3272142c9e5007a00ec5e389dd060e0afc17c427d80862f6c506424d882e3f420fdc043141a00f401c8c4280f327540218a0d082201e20cacc93189901e60218a0d0e9a27b44a88c9b00f227644e8803900762f0a03cc04d032a277401c803d129e311c11481d90456095c4a88c9b13da010c5068079007625d44f28337044e28444e88125024e033c06282f506ce430468a849d0b561f0c7ff4195807200f44a78c470452254464d894716f200ec185838113b207644f089e506f600e401d835b05e501f602187471419010e4f4804d032a27c4021811f1402282465489f901ce284403e807b007625d401f85ed0aa6361446b897d18da23fc4b68f191a9a27440fd89fd028e36d44ec87e7170624bc37e41fb809a31b40738a11032a27c408f8a0100f600f403c8975007e040c4ec81011c7e02ac44182850ef1010e4e8804303f60a5c4ec41fb80860c7c08f827d1401010e0ca89f113da047c500804313fa07ec287803900760344092880110fa402a021c19513e227b428780390076109c4ab80d113b227b4213819513e2047c5008039007e11e44528c171ad2010c504419593ca274408f8a0113d206544fe89d5049a15b42b589f913da22544ec833d04fb0514504424d84fa27a40ca89fd13a232444ec832d1ec620d4486824d13ba0cec63089ed09a3034404c424d832a27441968f6310662de401e803b070106561268195067627920cac9dd023e280435a819513b20adc268827d0eb11346126831f023e280435a803d007200ec2b5875513da274442f80d113b2315c4f2424d823e28040fd811f14021ad4632824d13ea1db44f08c5d0ada27e44e889ed01a20ae44ea8765065a28442d588d4849b047c5008c5d0ada27e435a89d118ca27b401c803b049a234c405819509b6276214bc32d13a9065608f81951401093608f8a01116a07ee4ec81958206282208fc11f13e21344126868f007a00fc0ca865f140a27f406e81fb0d3e1bdc50486b9186e0a5c50d8c550d0a1a1c8e5895d0d9106567d889210f9e07ec0ca84d113b23ec40fd89fd12322434490824d023e27c434789d509be277419c850d18c207644f68bb913d1137e26889d10f8e1f3c01e803900760c9c1838229057e07642a641fb92421f1c3e7811f13e21344126868f007a00e401d81fb13b2275426f822903b214344ee8307057e15360558e6d13c9143619c8c61144d) (q (ReplayFast.packedGroup 6 0xadc43581d91c1e2d8214cc299241d1b9e4108aca87c704241f1913e8b771b9c2dd47d180e243040b982ee8f03240c89a475f8d6a1d7a3a2c0cb01a6232a26cc7690899134e22e8e22865f0cbc0f28c3289a30aa425bc29710a10f160518747167509be19684d081472ce41378b3301462cc457583c50e3a2c4457f8427197604ac5908a69067a2a1c0868b350cbe26043cb88a4878b0f1459e8aeb0fa202ac543826f16662a8c26982b910c22ce425b8859172e29a419684d91622134457f44d98fa202ac0518b31150e087c6548fa6896f0f1459e87d101562a1c1378b3303ca3a845e04353867204344848a2685b7079415b832105b6379c1aa86cf09b1031e8bb85050a0e20bc00c40a38c36031c055801114d22bac1378b330e8a028c59e8b39028e2cd4543865f018e02ac38a8b110c3626a421d8aff16423a1c02384510f0e1f0c3c0895911463c2469e8fd71a76175c05b9142818f2ce438a8b1115d6031c551814708760dec59088e7157a0edc25b40c796722bfc5438a69008e09bc599874501462cf44d481e5065a2cdc063890f106e215c114822d08da07f44418da113ee2cd2063c71516222ce45348a87065a09bc59981e515fe011c3a280a3167a186c4d4895f12da1f9c72a8d49050a212c4979007106a20ec4868c9b06a640fc0638679082e09ec5908e87198a353479a886919161a5437e40c7865a1cfc33180c68e2b1d140518aeb1672186c4898b3d0a4648ac55e826f16661e9457f8efd0e2a2cd45d58d1f12c31dac07d49138c36148c1e28b3d14d248ac1378b33150e2bac19d8b391cd62bfc59a8427112a2a8c51381d917e6244c5cb8c2b12c214d4310c6210ef1247e81d891f1bd1239e2a4861b04de2ccc74388e692cb42343c7426f84de2bac3d28b38893307f437b900284df09bc57543c58e8a028a137cb390d7229a45fb8aa3078a126459a8a870e8a2bfc1378c8118aa2c82137c26f12ca2cd2137cb3b04de286c59c426f95462bfc59d8a8714d209bc5908c81078a2ce2137cb3b01462cf413781c70d4e2fe2137c68f04de076459b8e0f1671259659d84998d6a41c462b85f3063e126400880ab0fa31dac59b449995462af415b8a690d6a2a1c6288c6715fe12642ec87d0872f05cc1cb495788221f0410642ff8e822eec43e82fe8c9f48c434342e18d660b82088c64f0ca204424aac32717211a8e51586c90d463f6a2aec06d0872157469c854482bf057c783426384c639fc15a494b985a339a49dc1c716c924962fb8ac69243039c584491fa47a120a3fcc4ef213908fe00c83c11ff21fe406f8171047e0d923fcc3ed09461fe423349178ac22f3463c856303423752484c56f0f460bea47ac105209d23b6046875720c122c6261843da04610f21b1c36309011f8630a923a8d8f0d6c7a3459da12215122c6c08d0a81162604b8093239d15fe62a8c650f360cfa2a8c0f518d2370a260c7e10b050f6604187891c120abc4474363916211d21b0c4611dd10d7e035921304da2eba1a1d23722ad0c3607191bd00e109de63e89451c86006213ac65703224272135c275004607da134c4c50d06455a124cb2f0ad22d220f0c1e106e627220b3c1610af9052e07d8774827316242c287cf0b3a0a42028c46308c2014404680e3061a07c413b86890d16024c35286e31a5e0d84135405188c61184028816717521ad409c81050ab6048c2a1834308721a048df413988c201440b380c306c604e42a281690b1a052a09cc05108c6118421c813904d1059e7918fdc80a3118c0f890c904ee0bcc0288f2d063e024c0ce81a1078e0d7c8c2856104d215a449d85450afe059c69782150685059e49d806b074a09243638f5102ce1d244a38c0f1daa1e42186c08d0a7609dc0ce81a10ac109de00c894b053634ba134c07103e60bcc1ec805104d209dc60184c10d4232843b741678872118c230806b01c615042ad813903e243241ec8343061a34bc14d82490d8e3d445b141398186059c09c82f30d022ea217fc2ff0aa100ee47f803a91cf2cd432f8aff08a229a473d88db123a34cc54348df9542145c55148d99c722c5a412c825164d12365dd8b790919095e12b87f091ab05640678d96908723944af896d0b0616044f788429197136c13e48b995062994587889d15f522d658480e7161922b61ad827c87932a141e48a7914b22a046e58d89227520864108a94913b114410380f5064e348c47a88df0e7e3c02410cb2f161a29dc6408ab0818f07944868c6d06aa3ce416f8291018e1372026c04d104111f60268cac80130024026847c911701347a2400d801201340064889801201347c24781809a00243c04883809a24921dac009076921fe02680091ee9136600484d8816f013405b4053801201340294875809a0024790404b80120134025486f809a38b2436c04d1115139e004804d09cd217e004804d18892116004804d12c9210e0269246806f00240268036907f013474546d5809a1b52408c00911111fee004910a8113013400480888fef013443f47f180122f1227ec00909f9180602680090c011fa602680091a611f96026800919f91f86004804d1d951f760048c1c8a8f002402685468fb7013485947d9809a42c23eac009009a352a0aac009009a05523e7c0091d751f0e0268009138d1efe0048dc48f77002402689b68f6f) (ReplayFast.packedGroup 6 0x289c02387c303fa04740ec8c40837b148c019878102f6053c3b885ab12da25ac3be8c6d0c4106c60bd8523037a06c401983390ee21a9c66d82fb0d7a1ec40438a2703e619fc340870b067223d43ab8cdb0ed6134c4f186150d1a157c50f86a2836305ec0de814f0ee2148c0d88dab01461a9c21682fb0fc61ec46b28c588363053c2f581b0837b053c0de895f119a24cc25f41bd837a05ec0a785ab03aa1a9c216814b0ed643da216c7710e0e20520eac76d21ed06f60a785ab0ef21dd41308b09029e148c01980a30bd616ac4de8b5714e612fc4648c17119a303c47e87b31aae21a476c835a82f7148c0a7817b0e2a1db405580330fae053c0bd81b19b561c520bdc14f036225ac63685eb0a2223740bd866b037a00bc14341bd836225b4466814f0a2244c20d8c14f0bd614442bc817b0a4616ac0de852d082e07542348af3143606c20eacc2516b906f62f585110b562324466888d12be1dd43bc815384c2160c0a98581094a1e443c68869014e061426b80ab0ed63e4a0bdc14f0b5610b405185110bd605ec0de8991156e2b0456184b50cbe2dfc46488cd1b6a1e1c36686cf181e2234142879110d2160c0c28474837b053c2f585110b5606f44b6896b119a31b446e87750ef216042c184a502a609843e48df3133a2c1414b865f1102207c1ac82b706ed06f60a785eb0b5627bc05581bd119a257c13841bd829e17ac4f780ab0b561dac5838df3169905ee0a7842d014617ac288817b0b561a3c0de81d512be25644668c0f100612d655b8df3158107563d286b70eea052c36586ff103a1cc477084b50432075436441bd8d1e17ac28885ab0fc606f456388c91007393c3ea47e392da23340de442d8a4600cc7fa842d1b5505ee0a7852302f61c543b680ab00662bd43ebc42d002105ee3eb85ab0a2217ac5778ae51be6232460b88cd111a23f44af85830c521dd43bc817b04c221a44cc87be8faf16ac4b58c6d0fc61f5c05147e38a461de4019876d01d210b457a47d78b5625ac63687790eea098446e896d119a14442f585810b0612940a98df70f9326c423e404592d631b43bc896d069a01123e2c0d100191e5e4df8a028eb731b4138c76b0295053e5a28aed029e2a9419e852314d62c044d68a1b028a2cfc5ba803316822a2405188a10cbe011c28882711bb633fc46488cf03b2077436688a91cda3f1c49880ab0ea71fec45e414f94d62bb458082c9168a1d6c051876d015645241b68101100621840a78abf038e2cfc3a98a890e7a2f520a7c2c901461db48a480ab01a20c8c6b18d671de6214c44f8e191512333c0a78183035a320c40b475b95da2d1453580d10a223e7c3a988d3038e217455f8d5303b2383c5a1475394d61f5c580471180be21da383c33b0e0e3172373c3710bad189e2f5862713dd1b1e3e28a808ac71d9c03145538ada299a2a8c5f522e5146e35a8c51074113860318763079f039c5ae416391ae25f460b896d1ad214bc210885e82a307f43f140a192d623744b688cd0b4614bc0a8858280c7018c58f8f4f01461444050851b079e13847a780a3161a018c58f8b5b079e02845a983390706144432f879711ae27cc5978a2703b2058c915856d05f61e8c5b244e1a0622d921e7c0a116a62c3454a85511596018c58f8a77129a2ac4270856d165e0f3c44e855316b513860508b53161a018c58f8acb152a29dc4a68ab109c2154c01944e181422d4c5868063163e2b2c54a8a77129a2ac41c180a315f248ac19e8df3119e2e5c5b2842d0f4a2d6c75284e103b221c45714551959629dc2a88af88aa710b45b24551961a2d940318b1f01422d4c6e68a95129a2ac2031c0a1161a154c2a88b6500c6247c57c827b916209ea2a9c551159602845a9806316b6197c53b8b2f152a213c44e45518aa22d2410f8af88aa3154c597856b0aa1154e0508b5300c62d6c32f8a77138a15242f68b0d12721e1c57c833b152a011c3e18801114634ec05b896d198a0e9418b80eb0aa6236c48e8cd103fa21bc3468ab08aa32d948d38af880c72a545b286b700c62b2c8e28af8855723cc363406396ca1adc57c8bf7156202845a981e5056e29dc1938b650d6e1e9462a8b0d165e011c07a806303fa20745b0426d86760aac2b58917020e36342a8855f04da0ef488290f50e121c42136c56b020e15442af9219067631945fc90bd0ea600640828a130866455c860807104da0bf22a8d0f31cae1a321f1c55f0ac6067c1f1438193fe3bca0dbc49121be3c3a081c76b15c5028657c80a102062d6c77c86e6820702845978b0d0d6a24ec5658a95020631447308b1f1562382c2748a77056e06da081ca9512762b2c35a8103014602845978b4916ca2fdc5588e0b09d229dc0fe855082072d943e48b5b02061d6c77c8a7701422cbc89781c717ee39ac5658ab11c160c7c07a81fd1c7e0e0422288631dca25b437b876d21fa1e523e4cef901421b9e5b281c717ee1b9a3adcbfd18a1040e0508b2f161a2c7c019876d0d6a040c3d38e61152a1d6c2f98ab11c1629dc18f8acb1a3a06de0fe80f51465040e05080330f922d92050cb650d7230dc5a48a951042040c63e8ab114ee0cb457c81c71b9e1e9456581b70ad6323415b8bad163e076447b89eb20062cf437b876d014120865868a9516b62d9435c8a7715f2071c3d28bf7159631545588207163e))) (q (q (ReplayFast.packedGroup 6 0x197c408410b80c2006c08685230066028c2d0895f12da3f4c7d5814b04c21dac055872d15e22bbc70b8371192e1b3437d8999115902c60228061003604343d182fb0a4600cc05185a10a220474058860b0a3d02c600c860901610116030801b0f46043429180330146168404980450dee1c0c0a58959181e1e3467b85e5165215b461b8cbb0e3602c2022c093012e148c030801b021a00cc05187a3008a0cf46e68cbb055a10a439b86cb081a0d4c891810b17c510a632885070f690116049809700c2006c08687a3085215b417d80450bca39342818560808b1e5c291803301461684288896b18da23740a585830ed6011405544298126025c030852305820ce45d0810b01790b0600d8061021a088e2918033014616845778ae5084e4434464887d0445007605185a10a22148c48788cd12fa20e4297852d1862007433684270d9e0324067881f156e0b04422411d823a1dac39686de881b168428885231fa62fbc4af890f119a25f42968c31003a108421484270192033c54087b71609047607d8ae515de33fc5aa408b82e61972030c771023a018404580a30a2210b42068b0314da2a2c02380d1065a111c1cf80ab11a6202c09280eb1f5e2bba206c42d0116028c2d0851100c2006c08e8523081a257c48788cd0d8e12845318d13127e11fc5ec44a183ca3e02206c0a30b4210340a5442d8116028c2d085110036047430d898d154e2a7452d8a79084e011c29688cf119a22a44af8f5302963f4c7d584ab0d9e3f1c45f828506e22fa2045c08b00361e8c08e852300662f2c755856d063e1da44cf440d974e2fa2030c061011704745568a5701561db4045406180c20e86274852914f1018620680a30b42144408e801b00c2257c4ac890f119a215c431842d074212846888a6c89431cfc60785110a4628dc32f86c71e7a1e740f287d51796354c2fa855287431684288824d154e2a7452d8a790cc60e847c0442d8b421444466824d121e148c40f870f146e0adc1608a9d14b629e45dc83a183c6139a030c11d0742006c206842d068e028c2d085110f4e052c7e98fab0d9609842508061096a26345538a9d14b629e4366804711aa1fda25ac5231dee12d451b82b7103e1fbc3f6874312da242c464891d0f8e3cf4363879d19a61a543e544b593621c3c23e84af2371128600d840d01463f4c7d582610d9604742d0814b0a220e843d3806123561e7477b865f0cce26c45818a6d151611f427384af095623aa030cbcb0d6e1bfc2b68060885b028c2d08511015634742168ba70ef23f4c4c68aa7153a296c53c837106de1b342138047052e46e46a288510cde20d4803442d9a3a02ac4af842d10ae218c40f86f713be026c0fe86931b7e1e72206c11d0a46006c1d087a70ee200cc3b68eab01560c7c3b484a1085a1bdc20644a181f62dbc555442d92be256442b8c0f16ee277a206c7a70d6e2f2c2b687691d561aa435580610dea103401184130432024c0cc8a170c7e19142c9440d8ada1e9c64f8465219e32fc8b883df07d216e436243a18a46006c1d0842d014600cc3b680ab15360cfc52b879923650e8600d856d15ea1e8c7be411d803604742b685e70563275c60841538b421444472895f12da054a08ec11d096a028c2d085110a460e8415885f50292235c4be8c6d11ba25b47d5815382a61dd2158c2b10a4604741d08aa115762bf45428b2714ce0adc103886b1ac22ca2158cb2b023a12d429183a10aa2028a08ec2b10d722ab4158840d0d7212d452b80ab14e60bdc05185a10a220344548832d023a0cec66480eb0a5e2324469887d101601a4092804715f9103615886b9081a006a158c2b1003630dc2508af48563006c25082f7096a192454d811d8146168428882b114c22ba42fa8d13023a2322158c5230ee20d1c15844b58a46006c019876d0d6a02ac25280e9096a382c78d841714fe2a6c15c8a61115e2ba225ac01b0a4600cc35a876d1dbd0e8635a83a0894b1ad4633851b09431e9c2f9442d953629842d08ae91ae22ad2206c47f15e90936017802b0a65075644685008363051c57a414fa20a159a045c0a30a22460a00dc01b02f60bdc0a785230b5606c48e281c70d6e00cc05185110bd6022c00880ab023a2564138408b829e148c00d817b0362471435b8033014617ac28887a5038e0cec3b885ab011618a40d28e8d03aa431c34683a50f2225b44b580a1119a31b446e8d810a5a1dd43bc8581094219b413087c883ab053c291801b02f6471435b8033014617ac3d2833b0ee23504178850d06ce03147d5877d12bd06f63b58aaa8363006c0a785230362404438a41b19332053c2d585110bd606c41a381bd181e22343c8878d10d238dc2c0858309ae04c41a884750fde10343ea86670a1106f60bd814f0b5623244ac87790f5a0d9c0de41b1829e17ac288817b05ee16ac08e88c912b21de41b381b1153606f619c8b9a8363053c2d5852311921444266411d981e22343c8811d0f1905fe2f58c0f111a1e444348d570b060614029411d90d216042c1818509ae014a00dcb5d17c206c40bd814f0b5604744b6896b119a31b43bc8367003603148a6852e823b06c4291811d02f61e0419c879117da15c41d28c5d017a31e208ec17b067206c43c0814f0a4616ac01980a3037a45e41d28b09137a2d5c5398a9116563bfc346817f049a) (ReplayFast.packedGroup 6 0x165440b89cf03171b3414240f181462cec59c83b30f22062c3c786f702f211fc3a4894716f23bcc1848ad503fa2cdc07880190772090c5c740f187661e44534818b08fe0c240788b35040e2a1a078ce1101e22c842a7830883032b545bc8c0f01462cec16082bf1af5057e0518b3b08fe1d2c64c877113522cc49158352825311fc0518b3b02be0e9402380a3167611fc3a589511936251c607894f188e25244398c6d025206043c8415f866e0c5462481fd01d6434c86a81d9018a149c66182f48253011c0518b3b0a2a144c3a0847f13520e941db8c970f1e2b547e68f3f08221fc426e8e7703820bea079ca6901e62cc45438aff0252076412590c120a203140af424b81462cec23f80f316622a1c57f804702520764621828d0e96253c6238e7704fe251c607833705ee26a424e824b05e234542ca84390a8a03142fe42f1854e0b241b3825902b61fdc14284cb1c6e11d2125c49d00de09fc0ec80a3167611fc3a58949121a26a459981f7037e0bc47318bb704b2092a178c25b09a10a363a58951193632241464129808e028c59d847f0e96254464d8947181e253c454894918da0cdc4d482ed10e20bc48ab836715aa031424e87770ef204a436586230c3e3d4c20b87910f1a3f0c044868b1665056e19b89e307de36340c8912281e70cdc54380f320a20bb453480c503b2056a0afc0a316760cdc2fe415b866e028c59d85fd15fd03ce5438367218229a40af80c515fe1274079847f01462cec6bb804712a2326c09481a500e62ce2079c61b0a4611fc0518b3b0ad22c8457f8d77008e254464d8129024a03cc68a815b0b6e1fac0d6415f94d2127430d8523066e11fc0518b3b13520bc40ec8aff1aee011c4a4894f12a231b46238c9b1cee1ddc68a825b02be15f2250c7bd0b1911fe0518b3b150e0ccc534446986ce16ac63844538cbe374443a44478b2a1322216c76b15a910a60ae87f6881b14dc40d43b58cce1372195c36506274634123427b877a0fd20a3cca7011a191a09dc31318b504ce4a8890104463dcc029403b9932088c01d41218cbe334409d8956816f1694195407b80f62ad405b8147158610345638ab7076a186c5628ac10e3a2a5c3b48abd022a2aec7bb8132822b09ec48f40b7956e2afc20683b5028e2b0c5638ac114f629744c880b71576247c13d8ab4816f011c32f84510bda2f743e187870df6242c47d880111463c2469d8ffb016e105c4b687b3198a0d6c76c8fdf0312165408a8120881b051c5618a7b14ba264455b840d157611442148a97085a46dc75e87c311463fec20b8469158910b649283b488532b1c35c8bf71569103635d83b50ad61d646328429081a0cfa214c3b50c8631920a3cac701ce2b2c00d8ab9158a051c6548c18881b1e9456343b59572006c03d435391fe257c4b68db50c4a1dd43bc854d09561f6a195c8e512be161a190cbd70f9d0bee1998f5a858329a456a832b07ae0eac15f8d671111092e10787c10521088e4a88901128e303c7774163866e141c28289e31cbd054e8268e02823b251c5bc8c0f1292026c0ff803e821b0fbc39383f2821721a402941018162001c08540b195ea02c45788999013e15bc2fb87a315de22cc53f8ae5008e0434579856f0f461d7418f81e50cbe1da43b580a30156040415c897b106a246442982290ec241fc44f87ef0402137c8ae410d821a1e8c5728a7f0ade22cc023875d063e17dc57781e50cbe03ec367876b015604041d683af106a246411687610fe104363d18a7f0ade1d7418f85f715de368448a885d12f6042e4df80aa81632bc404f856f156a29fc1908af50bee2bbc16d83730769027e00d8ae680c3179c58d405595560344538401d8bea197c5dd887d111a1f0c83f8d5d13761604229836280370074030801b0a46027c19e87a7197601548388033014604ac058895f12b225f46078b2b0bea01a4817901d029102c62918061013e0cf400d87a700aa41c401980a3197600747d58b2b06ce148c030801b013e32ec19e87a700aa41c4019812b014617d40a988cd12fa3e7c443814880ab00745a7801b00c2027c65d833d003a148c05880a30256168484585a11f560d9c5398b091656109c02a85f50a5a197c0b188c9130e1f52058c769003a2d7204fc01d15e901168178b2a803b0184291801b0f46043401980a30a22168400e85e714361ae42b68b8d18ee027c37b824b15e5007629180610036043401980a30b4214443d180450162315c19e8dcd1976042c20686cb01f60074472895f12da3eac1b3822305de04745d9422380de0abc72f8429074a37248bb411d86ce1e8c3b59151015606d40b980a707f217943978b8a8217043408e83528163011400d8061021a148c058856d02160d4c19c811da18e2f3405a80bc8217006c030810d0ada088a058c04500c2006c3d1810d0eb20bec0588505003205e4085890f10720474160876b1b0e2bbc6868ae48583006c2918061021a00cc05187a305f602c40228505003205e43ac82c10216243c41c811d1fa631b44ac88cd0eba0c7c055872d15ca39042888ac114ba29ec5618caf1e12139a08ec0610036043429180330146168428880fb0ed602ac08e896b15de357c55a411d8e5a325c70b80610036043408e86fb15e104760858411046224d437e8061003604342918033014616842888aef156a)) (q (ReplayFast.packedGroup 6 0x15ac632857f067e31442ef40bf8ad608642c8401f8ad6086400f80bf01820ea200fc1650eda065c00f819b1761086617a82a305e211a436582fb070e1ad43778687087210dc4ae82190ad60f1c1b283d323ee1c346c7854087a70bec17884690d960e1c15186b50d0e257417a86ef086e08641e383650ece31543b6813f07a50f1e6e083c717510f4e2b58197017e2ec42ef86350a8108663278e0b0b1208621c3c4690ed60e1a17dc4690ed60bec1c3c0fb0ac50bee23486cb05e20a8c35a86ef0d0e10e421b83d304e607d41c483870c9e0bec6f4446987721dac2348b4313ae039c031847b0eea258c4808959181e1a3c17a807b0bd62f7c7278869095b3dcc23fc2311edd11ee2bc846913ae039c031876b140d11a63b582a319522d72178c76b03620cf4178445d8f0210f66d78b22885b037c5f243c58ad60c0421e854287731db405143b38036158a1d1c84d200d009626380248613131c25c86c8860315ac66e42fb82ea0e8a17ac2f50ac505960b281691bd10bd64df833b05ea2fd44eb42f5937e0a8c17b89d70ed61132178ce6b16b90b064ac877885471dac3b3806300362c62149c0ab15c10a3612f86d485070c645de904e81fb0a14833400b992e0afc01f800b01f904a639e86711345031e15e84dc81472bac59b80a31546031c0948b3c84cb17c45c3878c84ab079414040c78ece2b5405180c70021070e2aa862e837f21a4099415f81da151a090c3b11a1d03ce130887b117a248c1bb805b02ba05640af86d281472cdc3b58ad502422cd40518b3b08fe03cc3a5894716f22af407b8a8682bf14d421381c282432cdc34780f3051a2af2079c25505ee3a7c59e82c9018e028c079815f0bca3a1c0908577037e157a12ace9f167a0b2406382551d3e2cf40638b3105ee048419b80a3167603cc51390c71622025c149846902b502b6056850884ab3a1c079815e837f0cdc2318461042a085c87280412245048659b8abd018e2cc489483a5066e42d41e28947181e1e442f28ad51c6e253c48e88a913c643ec18c8255166a04843b18b3d018e028c07985770abd04862658a69157a111422e810515fe06fc1328b11010e2ccc49e812084ab118c12a426584ca2cd40638b3101462cec4d487630ed62cf456a847f05061d244a4894f128e31b448e8c0f16f23f5c71b8d5716720a8c59981f10dae1a2c21c8a8701ee2af48ab8aea854731b47da887485071d8c59e847f01462cec3b58ad5009e2a8a132c68f018e028c59d8283074a11fc3a58947181e1e3c3c886f71d0e1dac56a8265157a35548798aea851b0994216428381462cec34787630ed62cf456a847f0e9609944a48abd016608545518315066e2baa132c2bf075611fc0518b3b018e2cc4792874b0be2251c6078b79049735ec3f2424393963d42101c4ab095e04d20e0c0471c19031e0638aea83031c5c38c87a90dd6020c61685d3036a0fd432c82a3034213cc00c41578f52396c4a541519de6359c0768264826f0adc6bd40c7818e2a8c8078b3d166e04a61e28949016610b2093c7a9024e30b42e885070dd619641f28736824f1ea4078812701061ca471d41278a0e1ea47c7894b0e5e3d62078c7a902a61e24478808281230ee404840c781462cec47c847f018e2af43a4894710fa303c4a788a9188e186c54380f3162229a40788b35024e2c8409589bb124e2bfc0238451006e1bec6f6878e824f23e40638abd01e60cdc09b8b33010e03c459a8b1114d22a1c0518b3b08fe1d244a88c9b128e303c30d89a911ea2bfc513904f07f6011c09481d901d6310c79385fd024e08040648fdf081a06b209bc8f9018e2af40518b3b08fe1d244a788a91292305c486861b026d03c647c80c7157a028c59d847f0e92253c4548949182e243430d80f1166604de57f80f3162229a454380a3167626a42138129227214c47008035019222f445f87dd050a343412f906a81e3031c55e8a69150e028c59d833716721acc82281d915fe054486940c788fe028c59d882d16721ea40518b3b11f2031c37b8b7715aa1e342f2847f01e2055c4e781b3050635aa078ca8714d2028c59d847f0e92253c4548c47128e031c37b878f07621e34078861b026e2bfa0abc703166d04de0238ffd0c02080c12d87f0818f03c417b8b390f5223e423f80a316760b2430d89a90e9225244a7894712a231b44548c9b02ae07045348181068e04dc27b8aff150e011c09a847b088a090c36580c70bc606943288641024e03ac2b285d884871d244a78c47129231b44e78777095a058461d87f6826f028c59d88f908fe1d244a38b390c36252463681c103020d1c534894f188e45dc36589cf0eee04dc59986d7166d04de0b0890d059226a412181d904ba1fdc1bb908310f61cf439f86630cc2203426d813701da163c05d424382c2028c59d89a90cf612b43fb8aff14462a1a0e0c36721821ddc28386cb22ed055e0518b3b08fe1d244a3894f188e186c1538a8715fe07040ab8b2114d2080e0518b3b1cee03d40c081d921aa0dec2c741c196722bfc54382a701462cec23f8749129e311c3978a6905f607f410386ab1669055e59c82ad09ca152457f8a87054e028c59d88f908fe1d244a88c9b129e311c07887a90c3626a45348e77008e0bec0fe8203040e222459a8301024e435480181a502ae2ccc32c81ad03c6) (ReplayFast.packedGroup 6 0x366c40f80c11e1234f416282c703f209f40fe84db0896334200dc0a3013e001c009871d01ce018c21d8781067a051400e8a1b13e6235c4be8c6d11ba25b400d807b018207e40fe85d513620a1c59f401b813e004c003843b0e3a1e0400f89ef0155004e009809f000e0cf4019801b00c6039c0dc4033803a004c04f8007067a0b2400f80ab13422c4c5328b1b01ce286c0a2806311b22c545418033162e22840518b6901631e1c1a9890f1b3634f4784907f016225644b18c0f12021e4415a85d68163007c0558fd701120a143c8847512e2240476c4013813e001c19e801d003e02ac2708cbb00362c3c5328a83002601ec88382bf0a160c9c1828867117647440588b168027138400d8007013e0cf40588013000e138400d809f1cc20cf41418f2b0179004e003809f19760cf45de80b4800f0ac40038013013e129408a80e700c6006c00986b714ca00745418047153e0cb400f80ab016620d458a911f045207f440e8b18800f0454073806300362a7c00f80070155052622e8a6a822b004c00f80ab056232a400840ff911e1e22072c8632285004e00f80ab01ca00cc15880130bee0042009c2b1013e1e9400980ff0eb1004e0728033003e02ac07f80130b7a004207fc0e50066007c055856f0021004e07280330eca150429f80131ab21da437a86d881cb039430d811481cb066c07f8149162615ac04f80e5234e2d12072c01f015601ec1d5856b22922a9453580e50646120c075830510c202cc75680628293066c0d88149162d06c62b681490336299400f80ab09c22a7c059883506da0ae404f87a70146007458d85e711b22c545418d01223e011c19682db10a608a46f3807b0fde08047f1832107450526270856d013e1e9c00f80ab18c2315410f891f063e039403d8d1d0b9622c421b8483075645bc075830510c202cc55640ff829206c407f8aaa83632d0c0a4c19b0146027c00f80ab036203fc5508a9f1552237c2fa821f14b601ec1d58bbf079103fe270819b0146027c00f80ab0166235c07f85170bea071c58b821f0291071e051819b01fe007c05584e10166235c4f9801c81ff007c05584e10166218404f8b0f043e299c03d83ab064603fa0d8c0a3003a007c0558aa516822c8c3b1851700c61e0405988d71a11066e00d80630ec6006c1e78062803b007457d801b116902c60a28b1a803b007457e809f016210ec58441978ad6027c19e876908b1051e2f285eb0ebe028a058c01f01562a74003801d15fa027c00f80ab09c2087c65d807b1a3a2a7453183ab016621845408955160a32a4584401d813e007c055801d1602138410f87a70e3a15bc03d875d14c6347454e83ab063e02cc82c401d9242027c058833b003a39ac5844101813e0cec73e8e6b0d6a04041a184a91806085c21c90d10c8e12ec0a382eb1dd2117c0ad401d950215245828063133a027c058833b05ee186c00f80ab14c6065c5818b09089a0044060876903f2074405191571a82145c2cd849d06ce00741604197813e02c40e38b0882f717b400f80ab0a2e166c2604175803e02ac53980f504a60e02058c07b1502298c07a8327003e0e04055409f8162027c08ac01f1fe5027e5798763022a06c404f41658ed2028a08ac06301621e040d882c9022a2bc43b480a30b3626645748ae5132604e64be83528257007c055807b057e08bc68c8d2706ad042609c85990b09040635a8ef11b76382a060c96911da413a04fcaf515e2039c031809f02021ae400f80ab18ca02c406080108203039c031801b15ce2bc407380b102020b24031810911fa25ac579876901462bbc5768805003e02ac2cd85eb14fe26645728a610f223c6415a83530bae243c7844109803e02ac03180b1121a31b40848aef15ca197c6698aed1a7a02242f78786821331b4486801f0156018c084876901462bbc6698fb5022a166c2f58c0714c21e4453f8ae512da25c46cd890120fe045e76c87be822b02c4576410981f6361c2058aee81830ce4060807a82032a6c073810100c502c6270801b15ce007c055856f15ea32a43d187590eba0c7c058890900f61cb4084811510c625b44fd85e520d2146208ac01f015601ec15f8e731de63d9457440b195ea138465480b0821317dc654801f01560bdc1d5891f0b96162c2228af1003e02ac15f8aef14c229fc32f8207022e2552060c2f71b220bdc48f859514c2007c05583ab057e2bb45728a7f040e2554023898910ca219c37d86f9188e2404114822b1db2095a05fc0471f49007e3b5801f16521dac54782190ed62d543b58a7105ea01ec05f876b19022c1a05fc9bf017e1dac55584e10036086417a801f00f61c743b6812b11722c5a05fc9d70ed626fc55587a501ce018c00f82190ed639b41bd833d143607646c380fb1a322d3433b890b100e0e941f98365031e3632030c1d304cd007e4df82a313ae007c10c82f50229007e00f876b05ea018406080e7017d03061d9801f1635018600f84e10ada006c03040bf80c605ec58c401f8ad6007c21b854313b61dac36c8b8916b9007e10c82f5003e02fc0848095033e119c85f40bf8ad6164200fc01f0ad608643b582f5017e479c79185430a82030403585c902ea173c3f08097048e0d941e5816518aa0f6c63240c1817e479c1808071053e02fc8f3876d05ea03040b2c6b913ad02c60588a9a8183))))) (q (q (q (ReplayFast.packedGroup 6 0x28a1abc5c9014504f609e80a2868b122405143418c1e028a19fc60701450cf630280a28677180c05143398b86028a192c5c101450c8e2df80a2864316f405143098c1a028a182c4870145008e011846101a9018e2d78062838b003c0e24003800621b2161c71f058504de19281368603008c32740899a920222050c51101410bf61b786e685f714544b742f59d060512178ce6502890b96207922685b747cc0a242c586663332160c02b0e890ad63d08e88856300bc42242a3866e448a14fcda905250a6e60581b0850f103c88e410f821e066a0c9c193190909b674e81b884cf164c051425782fa1552129c76b1531051e39a8731055a051a117c315066e0042003c007224d01e600380788453001c238404d800e013210fc00712850866003893683b7001c90441d7800e110a0e9c0071e21015e003805683a3001c67c41c7800e0d120dcc007152506de0038b468363001c4e0419b800e2bda0cbc00716bd05ee003834082eb001c5644149800e1eaa0a3c0070f5d05160038b668273001c585412b800e15d2091c0071659045600385728203001c2bb40e7800e2c72072c007155d03760038a74819f001c36040b5800e2d62058c00716a102ae00386c2814f001c35f409f877a3124008408f820e318a03dc76b0525018e36690d719e223f47fb403d811a16348c38542804f109c66b401f800e2d8a00ecdf90e61006e296852f019e2112009c0071ae62cb2003c01d00f6027c00980dd0146001c00f8027007a1c7405583ab0f2225b44be814900c6007403d801b02e9018e00d802716550076013801b1656037405180b50ec6018c047859b003e00f40558517003a235c4be8c6d11ba25b40538c06803b001c009801d004e02c437b8bed013e0cf405a871d020225a404680dd0c22028c00d8e4700d2111407581b7224502c60098007013e1c7400d8b4501ca0374051809f002602d43b180630b36001c00e802717da0cf438e810112d202341fd801b007a26f45958b4f0f1a145c36786cd12d6237405888e10cc605ea072c0dd014602d43b18bdf00c503763b480b580362d7200ec01d00362d5a013c01d00362d5c04f8007002615ac19e802718ca00f400d801f0156317c136807b078a0f8c1d589ef01c61a8423086a512d60234439812b03ae07b40388025016a1dbc18480c19d8a1b2205ac013000e15ac04f833d18be007c00d826d078a038c1f18461011a319435280ab00f60eac01e89ef12d621cc09581d703da01c401290ab233100f600d808f0bd600ce6d580a2803b006c04f800700261c7434780330d7a00740a38b44803b001c009801b0d1e00cc35e801f013e0cf4072856b0246038c05a86f716ba007447d8c0f0f2247841d283430d1a01bc21c8a2b061240ea00ec01b003a1a3c01986bd002602d45ae80dd0df21bec37b80e700c6001c07281970146027c38e8b450b3626f400f833d0ad6048c07180c11e320ad43148ed9034a0d6c13e824f00e210e481d868b06120bac01e89cb05360bf205ac01b003a02d434780330d7a039c0318013000e03940cb80a3013e1c745a2859b137a19ac0608047003e02ac3c68bdf12da25ac4b888a71b3631b443988dd1202425c79d8f19056a3b6408a8205075a1a6c23e873f1e7d045620887cf050d039600d8b2b013e001c009871d0a92006c00e80b50d1e00cc35e878108a20304023833d003e26f43e188a308f2105c08a80e512da45e45ae91e1074a037418b868b03e223b2072c01d0036152422880e4822b007406080b5008e114404f800700261c742a4801b0d1e00cc35e80e700c61e0404789bd0f86228c23c8417067a0b2484f85450b2a42ac09c81da81cf004c003809f0f360e3c1ca86f0811f027c00380130e3a006c5a240338036027c00380130e3a2d1400e803308a2027c00380130e3a023c031833d18ca1e0405a80c1008e006c00f80ab137a1f0c4ac88a3212e039c4b68b5d1c6e21a41ad87690f66028c1b78c0681cf00740198451013e001c009833d18ca006c072c97d1b56076a019c09f000e004c19e8c650065030600d8a72816b006c54840b1803e02ac63688dd1f961de2019cb2b0037027c00380130e3a007400f80ab0876006c1d580b10066030405a8a8513662a22060c0b10066004c00e801f0156006c1d5809f000e10ec38e8a6b1366299a05ac01b0162081c019801d000e027c50d8013003e10ec05583ab067a0514193889d104a37ea058c01b0026027c003833d028a10ec38e801f015629bc5468b41164e0c9c62940338026007400f80ab00360eac04f800708761c740198a8514b22a2422880f51b0900ce39e8013003a007c055801b0756027c003843b0e3a00cc5358a6708a2367466240338e82004c00f80ab00360eac04f800708761c743c080e512a9006e00d80e700c6027c0038a1b09b2004a00dc09f000e3734009871d01ce018c21d8781067a051450d82c9003a007c05580a300361cf428b89a5164e2c9459182e512e602c4542401b813e004c003843b067a0514051871d01ce018c3c08a1b0592007c055801b14de2a345a089b5164e2efc2cd807b06a603044be81f9062207443ea8d4112b2439a00dc09f0026001c21d833d028a028c6e6871d01ce018c3c0801d14360b2400f80ab003626945928b2305ca25cc542882506b20d4c131807b121e) (q (ReplayFast.packedGroup 6 0x4bc77682511d8206040788083029a1b2c3b1900f0e9225244a3890d182e32bc11388e1163229c45628661160e128c05d87bb1ee103c6760838f02e6058c1de84e501e109463b18ddf21da03fc0978eed0ece403c3b18749128e21f4128815304f60a365598a5f15a609fe07a806884f70ffc13d8b290bea146213dc2bf1589054e2e98ec102e62f1c19b816313c64544825913f02a61c1482742518ec61d9c56e8eed01fe04bc76087a11cea020c0da821f0bca05343658749129224344a3900f07fe1d8c6578227076a2ca428c8173066e0b0c12842279d821cfc15f82c70cee19d40ec81e30562089c55c412f825e1f341e080ff1dda13643b185cd0ece3b3413f89290ad209ec062853f1a3a105c5478ec10ec6079416f8859172e0a347a5427f9d9a0f043b18a8f1d8203fc26c85cd0f42079413f873d0e821034617427f89b209fa13dcec10b9a1e842b4839301061e0c0da8cef0cba1394394827a84ff1d9c3b18add03ca403c3b187491292253c4a38a71160e0d54623887d1cee434c799827f16520c447ca87f08727173476085690a7e24a41c887a10f12252c1c980730a960fb41f081930c12230c67143c18ec60f040cb440d921a0d5420686788a37024400c81b307e50f0654784d90ece2d3458c8aab15ba29c40f282b90e9a17a448840ff8ec603fc0cb4329878233ac6e340ff81fe1d9c3b1900f151e2b141948b430bd6146a1ecd02903ca3a6a1dacd8716d503fe07f812e82e73b0419b8227071e1e7c89483f1055e41f207fceed1e923b0419b83b5071e1e7c0b986e501fe1e221dacec1071e1e7c73e83d882e73b047768f490f3e0cdc113900f02e63ab44f390c722520e940ca41739d820cdc113817305860ed2097c763032d0136098812f00991466562851914e1146e5628f2515b914661d58966845308a43a343f783660efc1fb450d81220fd2285c43701450cc61988bc28a1304ac1b084850a07278c1ed44f783fe232a056c927015a18f2279c31100a510f655f843d14d513a65a68b0700aa2e8a016cf250bca00b2271ceb723c1138659385171c5d137e34e867489b33b1c136417d82fa1d4480d40bb857e144409880ed019202ea26aca5b14f224f454e440d881a19da268ca9f0a1e2a82206c6cb0ce635b43c443ff8a2239721dac97717c5049602382c5024a06b4077840c86c719941da88e082530b0409482de8453165c2f585111292251c4a88223182e237460787d5120208a4296858110d220141ff8362899b1bfc801428b9e7a2222114c5a9051500b64a38b791de603ac114402b805e00ac01690531319131e64389a4898314442d1911a897f2ca42fa90cc897317d479244b78bf213542c044b58676157a254cadf137a2b1c8e482bf1e7a1f64470449f921a305c4709137177102b643e850f093e3d9c9058caf0159129619f8018894714447a1449b9652349458340c78576031a24bc9f31645124e604867a891f33dc3c685eb164509ae626902f164506be04186eb01c606bc13582f289130d1404641f9842a07e2146c5cd0ee2065c4dc86cb0f421d9c4a5878915ba12741b38a71051a0d544a48d77151d0a366ee8cb70519121e53880550662269a241c0950ff111ee3a083510b0511e63458c8f05e5022e03882ef022a022a201c1b507ba100a238c32307be430415786dd030e0fe2236d18119b10ec60b2819684170ec437d820b12c908c6118892b06b616ac69b826101e61b4c7eb855521010df61be837f182900ee4a38c0f0bd6166c01d4237811a2fec6978237182910fe26e88c083ab3b3c034412d8b4604b40ea852c864b165471a832487b742f41ed423f8ad224a40c68fc90abe417c23385050ca9084619d860909ca182c2b489290a7e3f2467191c704220ecc21f81f1047d11a64f9812288bb1acc4a292111c8646a422f90ca88b300644a28f0a889b17d485c4443994a1fea21dc6b304ed10562338ce31d52150c0f986d88827173c2e583430ad21584802818d09460f8c7ae43df86460ce403843db931e006218ec7a909ca0ef415683db12961e24283831d0816156418a83e10da10f6e31b878507e90c7628387a9062e0c741ef83e108160f6c32c440f88da12dc803440b855a0a8439b43e38d663de21edc50719461cdc84386b30e250a76156829d0e6d08ae023832704550f4e282833d0cb1068e0bd83f28287050c0d1413d827a099a1e7c413101d0f2e19d8560879323dc35643c18d66274c342439581aa13b408382a286030d0c21c838123fa15141ca88f4828f25140a390e4812f1024359839706021acc3428f51012e46a491980d4812f025c38288f70d550c061c48f510d660edc2c4830100c20d940a1813f128a473c038921109c60d7a1cbc4370d090d4e2f58352872b10d482583451f92075c20484150ab6413a07fc22703e607c45e38337071e1dfc1ca83970fa203fc82584c323ce1a1414183190d66430a0eac1d51191085e1e08217038e0c521e3c341061200621d6c511201d0e7e19680dc82e71e7c1c79051044e1e248078173075a01bc8c942f585ea29da001c2bb00050bfe39f82fe81f317b407c404b88a2012a187c511073d04ee187813a878b15e430c43b38af21dba1d6c5790bb500862bc8020875315e424b43a38af2124a0a0c5790935028e0a080a2870f123c05143818b8a) (ReplayFast.packedGroup 6 0x1d4558898d154a2a742d584270e8e009c4a4873d182e31b45cf82270a6a1de4367815d00221fda04cc075001202645a99121167e032c5534099801203fc04c80778e96252460b835518da1f9c03b890d005606ba03bc73f00ed0266004874b1292026407fc07515622a9454e85ab0e9635e4213802712921b3468a873d0a2a144c60b8cab0a6a05743dd8a7881a7072c55340cb998e1d2c56c875b129101de39e86630cc201dc0944009801202c407f80b50cbe039c072813903b6034c06582d50a220ec2065c075016a197c0a281b10c36032c28a851304aa05540ef84dd0326079c12885b30521064e1ba85b511a1055679b8bb88197197c24f91d303261fbc3ff902d114a24642d9890b0d9e032c3b08bb903be0552069c65f01ce034c3a082cb059a309a069c65f01ce1d0424f89190ec2229406989970371034e03a82bd05761d0432f80e7028a06c430d80d305a60b446f790090b66257c3f3815484ab034406e42518a2a1d54158827d0a6a308c74742278b66184a0c9c3750b6a034c217418183ca06e2004c00900ea05ca0aac05f04fa231426d84ff083a112c239405b8bfe44940c48e1280931ee40528c6d0fce3b7405988dd0bea06ec817827d10ea055426d84051ba500260c0800900ea2d4c5368747129202cc56c8c1701a23e7c1dc40098c3603fc0c0804900121d1c32f8949121a00140c981cb1f2100264da8b05084e1d1c00489490e7a198c330890d182e31b490591390fce0b02024c0750c362714586838316b6197c004c747195625244a781e503be079c4868c17093e22a43a080090eaa016c3e988bd0fd23f1c0b08a47009106be3a689491f22064e3a3894918da1f9c4868b7d1d1e09f43aa8ee7057a0ac48a5906a830303fc5538aa903022aa454e91ab0e8e253c48e8761154e32ac26c807515622a743a38947181e253c48e80a5084e2e94366825f00ea296c5588a9d0e8e254464d8947181e253c4548949182e109c4c6861b14f213540ee8135006a139c45e833b06b63f7c2374125824a1d1a0c0c0751562263455084d10e8e11544a4894f128e305c636891d181e21f46de8e9710ea1b3c8a0922282e72c7c54f81cb16321d2c4a480b31385026603a8355182e24345a98b0d07063e4403a8a95204e02647a58bb91f0240fc41484b104c20b020a9c13704aa29ea092c00d129103fe07f80e701ba049403a813901ca02c40a2876b03720a4c19691f905720db439e8d98824b065c07fc07502a60e8409280ff13422c545328b1f15720adc57d874b1292243463683550fce392c541911f1e72486c869903f09ed049e3b58ad881ff03fc0928153074205cc09389850e9a2524006816482e701d453b80d10e9a252460b830f02c903fe0a983a102ae03ec07f874a824b01d40a983a1024a186c5588aa7153e1d2c4a4894f121a305c4548aab0dfe2a7489c8a9d084e296c4c685490d1e29e426a8135006a111426788bd117e1ac444c81fd08b6434c28981e31c020a120a9c07502a605cc5328b1f1a2e252405989c3163105ce0b984d90e9a25243b5807503022b640598b52830324340c080b30c7629f452f8acf1d3647e20c0c07514ee2c341378a9482e7055c53880fb01fe345a0abc07516c1054e03a81250a921a3c30d8ab1154e2a7c52d8a9d084e1d1c4a4894f121a305c454913915561bfc53c84d5026a00d422284cf117a1ac47858d551132250422d83fb020904be1bf850c824f03441d0874b1292305c7cf8164824b049407280e70246143c06e80d1016206e419689970271049603a861b024e1bfc26c91530e8e25244a78951121a31b41aa8c47193646b40978125162a2a0c532911f15f61f9c79c8047081d049603a84d922a61d1c4a88c9b235a251c43e8c0f12920d5460b8b7d02a62a2c5368b251606034463d850f1d2e348420d812482a701d48a98b7d09b21d1c4a88c9b235a251c43e8c0f129e311c4a48c6d182e0f6436387e700ee24fc0f2827d1d2e0b64140835a825f01d43a3894f115225246368c17121a454c26c8aa7153e296c5508a9d14f2135489c80471b7a109c222844905f61ac43dd8e68824f01d48a98b1901f61d1c07fc949121a305c27440f187722b62041c5bb0fa101d67768ec100ea0e3c07f80830dca39d470181f308f101d676080ff010603c409380751dd9049e07f808301e217342ae40f19dda1d8c0cb87670ec62b74078817b025e1d8c0938a8e825f020c3728ec101fe1e843b386ed1c060ad415781b30c9a0fc41ea83cc824f3b0407f87a101061d9c0788d1d07421b9480787630f12252c1b380bb024e2aac58c8055158a2d5416e8c4f01ed049e07f8ec101061b944a585070f421e2435991af0e7613941f2815681e303fc26c876301e21d344a48c171632015419240f1810603fc76086e5201e1d8c3d08789129602ec18e815707c206cc0c9843b062a049c15090c70d16105c58c8aab075a121a05dc507022a074c36881b307ca421c1e240838ec6065c07f812f0ec63bb405d8083169902ee760838f0b9a34d41c881ae810703fc09787631dda094405d8e7901062a3a05dcec102a603c40c08e7481071d8c3b38add01fe04bc7768763201e020c2ca8e0302a6093c78187491292251c4a88c17195e326c8d68b1914e22b1405d801a810703fc0978ec1201e1d8c73a8f0301fe))) (q (q (ReplayFast.packedGroup 6 0x253c48e84531c6e00a60de8a988007033461780090a46003c0158aa9168205344da8c6d1a921f9c72a829111260a14497884b10560d544868a8d0e9225444808947181e253c623873d03ca000c8038a4b13920a0413280290ee63dca0a6c00f00562aa45a089b50e9225244a38c6d0166352472a87e715b60a1449783b9181e17ac2cd82650fa903c6367877704ba19da069c749128e303c4a7891d129202bc1b88ce4815f31b47da865f1ba23b7443a85d70c39012605381368057033406980f10e92252401580b3172900ae00787491292002401580b30ed62b32015c749129231b43f3890d000a251c607894f123a186c29187a9009202bc32f8dd11dba054c05381370d9637e44e78bb70eee05342be81df059e00ac14841538ad231b43f381790366182c43a865703760c8209bc7a90e061cc4399850501fd02be3a4894901661dac56d40498e9225244a78c47128e303c4868005015e197c48e8dd10166054c4a4890d000a251c43e8c0f129e24740b2865f0a2e238415e8048815f148c54681e50502059409b80ae81e3034c0788252837f13cc81740f1819a003c5548749128e29e44a4890d1e122de476e8aad01a603dc54b80f1153600242b4818d0e0629e44c6861b001e148c3d480a7153a26bc52d80cb029a37e4081d1ff00e103c60078aa923562a8453c8749128e253c48e8c0f1ba20294454861b153a114402d803714b5034e066800f155603ec6c38a4b151d033603a800f16b6197c3a482db129224341aa815700ea2d6c54a902717e612bc558810300ea27140668f330da903361b5872081532de460783ab120a1e42015c7cf11c1003e00780d3005601d45458b53039a03c2015c02b0022003c06980cd00121d2c4a48c6d023a1dd42ca8355037e124c6ad84170e7e02a20dfc3b91a15033603a800f1fe1019603a8ff08057003c06980090a461d244a48c6d00ca04743ba8749129231b43f3890d06aa00ac30d80cd1cc6059c2128165184103360b28b0680cb01d43a48949121a0d5401589511936253c6238a95204e2c3481f80cd14ee0bd473b921b037e01947a5885509ba109412c8290837f39dc12d82030da9033603a80cd14ee35f40238c88835f2b940138ae8832704bc59541538ed62b4a097c87d181e145c2fa8cf705b23a5c434847e801f034c007812f00ea2a2c5a989b10e92273c4a4894f128e25442cd85a50b4e31b46238c0f19361ddc1b98b03052e0a14428881718de29b402382c505ae401a097c07516a603ec54581cd024d003e0698009001e04bc34785230e92252405980af14fa1dac54740af939e169c3a48949121a3b4c2d28c6d0fce0a44449829710a220c413e8285128e2de4607894f188e23741aa81e51496000c140873d0fba1f7c66f8475015e17e47a68d6e825f01d400780d3152a409c16d874909261cfc5b086630cc225241978855032601d43a48947181e25244398a9502a604ba0c9c075084a2c320a9c07506d2040a097c07502ba271414b827d108e220426d8379015e03841ae878f051208ca007c0d30d1e00242918749001e25244a78947121a0d546238c0f16f200ac09780fb0166054c0c981378d9e1d244a48c6d03761b3414b885105520a444498831050a251c5bc8c0f129e311c1aa890d03ca000c11289c90fbe07fc3b984750f9e17e43ea412f80ea2b2c3a48947181e2de43ef81370d1e2d843f2876b21f9003e17b80d30d1e002429187491292253c4a3890d18da0d546238c0f005604bc0dd80fb0d9e1b340598297052220c442888930326000e0f2828105520894107800f0006198c73b842b0cf1064e3b58a7c825f01d43a48949121a0d540159027025d05660df8c4c825f01d454a8749129e311c0978b0d02b21b5412d8e7714ed056603a8951193625241aa80cd05c605641628a76819b01d40668a76825f01d454a84af09562c3409a8a76825306d409740d381a63eb208ec16501f5036e1d58f3d0495034e03a8a790e92253c623894918da251c0698a97131a2ac434780090a46036c4e787771c6216942d38a9d004e047412e82591d85047608e87f681b701d45538a790e9232640698a97131a2ac400480fb0d9e1b3406d8d150252004455287db02e717ac6da412980ea251c4c68ab10d1e148c30d8a9d004e04a41b8825282531f6c08ec0cb0239036e03a894714f22a5c4c68ab10d1e148c3b9859b0b4e0a4454e87f5004e032c06d811d0ed63012065c0470195034e54d80750e9225246368ab101a62a9475a81291c620ee2094c07512c22ac2069c07514f21d244a788a9188e2524636890d128e2a9c4c68ab10012148c30d80d3139e1ddc0b08a9d0252055452d81730cf639dc21282590af905ce0b0825d0ce2222c7a9415582c219dc841825d0af904a603a8a9d02c2186c3a4894f188e263455885a514b6011c61d80ca81ff0ab400c40d380ea2ab453c8ab10d1e002436580fb153a034c013816481a72a74550856900fe063422c8a5b003211140238477235d032e4a88c9b128e303c1428291102e1fd46378e0c804f21f46078517205e33dc74b8f95051e11fa004c009004e007a04cc51106c501de3e28948804f002458d80270012072c5a7802700ee01d40048b64804f2ab4004c009004e039c058813901ca06dc0dc889501b9009e03a81730132034c00480990396) (ReplayFast.packedGroup 6 0x1de03a81e10022000c3358077131a3b4454c80e1153e168454e859f030f273c1298d14826b14442d08c3d0e96428c22a894905fa31aa070caa9153a090c3a48aa1128e15a40c68b79152e03dc53c407780ea00440bc81e10c36000c3358077057203840278185029a3ae428881270e9a40644a48667182e13040a981218e9a254464d894906aa03448f6891105ba108c12e8285052e205c41381ad1e2607a2070c61b009e053409382431dae08d40c6817f1d7e03dc0a987c712a6345a03bc0cd00ee03340d987a9012a000c0be87490c1615a44a4865718da16542e790910ef233641578367197a10542b2407580ea0a4c0cd81e101ca0384074c0e7028a293c06e40e183c2039409c81450166235c05a846900221ea400181e101c2065c2e78cd9212215a43d48703096614143198019047207ec2af40e18ad224a429f8fc90d2210e423383a30466065a03ac1e10022000c03a81351da223a40a681270e92251c43e89f31dae25242ca80e101d20482070c7a90e92251c60780cd0ad2173c8488cd91d7e03843c787910dee179425990050a0a105209ac0750b2a000c3358187131a2a6454e89cf1a2a0dbc1b8847d095e12ac53c813514b5061e03a859503c2004482b804f0f52165400180770b9e42443a48d1519b20abc1b381950e06061c8bb83f907ea14144f1817a847f3ae4074c5111cde054a03ac1e100ea08fc5548a9d01d22a8211fc23f04b7053476b8127048732c44f9423f809e05f656d8ad3159e03a682a89f280eb05f454d817d11d205f40f0825101d2078400880031252031403a8d1d0e5a0b744bc8853181e227c501857b22ba2b3203ac5690a7e10e47e48929047e182403a8ce3074608ca0bec1e10022000c33587a902fa26347688a99153a1d244a48c6d04862a7c12ac59f1fa63eac129c36f06e211f2121c569125214fc7e4869119c610e41d18233155505f60f080110c36000c1218185019a049c1298eb90a221d344a48951182e0d5464d84c11d7e054c06891ed008e0b14211817d0661094e3d48569125214fc7e4869119c610e41d1823302ad090e00881e1048609460278077932a01dc56842438f52000c2b489290a7e3f2434880c519c610e41d1823315ba0ae41b68f2884671b5c38186c90482471a108c6b305c21b5c609824283c30ee40f041e5960e435453841e187620594555816502ae1d2c0b2819480531b5c09b40118022000c01481c3834e065a008c029000600440d38b4280ef1684288874b00ee364a008c1c3002217ac00180290d661d2c4a789471152303c43e878d0dee078476b8e331315078675f81270d6631f480192111e2e11141af899b0d12105c7fd81528023070c00883b90199070e014868f0386073c3a541c38772070a07ccb1901f22ca20e7c59b12a224044a38c0f0bd61e3443482230959070e0018029034e1d2c0ca8eb4834f0b844ae8f56832b25240598adc82433ae40598ad0805300a400880fd0525014e4a38c0f240a265456d8ad314fa1e444348ce1159e016c02580528053004401480110242073c099c76b02ad0486099876b16861d2c0018133032a1dac3358949128e25446368c0f12022d546ab8ac51c9e04841ad8923077238c42e38db709561b4a0cac2f70e960ee40acc947181e17ac2cd81588267265456d8ad714fa1d244a4894f128e25446368c47181e240472a8d57159e04cc55982071c9e04840f08475050a1fc427d85af0456070a099cadb0e92253c56e8acf188e0bdc52f8165008e06546f68947181e166c099819483030824119407b86ae0e04038405786ca3fe4494400380ae000c0cb405780ae000c07280b100f605141b6818116d9015e00180e5016205140d88165037201ec0f280b31156015c41a896b0b4e1e443c78c97001217ec7bf847481fb1dac0cb40818102069c07e862a80eb01d4108414780ea051a125c0751f31092603a83b2846b01d4124422780ea32ca02cc07500b1005603a8014844b01d4178421980ea0862110c0750aad083e03a830e841b01d41c1416b80ea05aa0b6c07502d9080e03a8f6083cf01d475241df80ea44ba0e7c07522cd072e03a8dea837b01d467641bb80ea43f20c5c0750735062603a86f2830b01d44e2414980ea05220bfc0751595051603a814482a701d453b414d80ea2d6a093c0751619033603a8ae280131b3c0c54003800600245a6402b883e1582004c07500062d4c5538749129202cc0934003819a000c004814c801f1b342d789ce80131d244a480b30cbe243463680f1001e00144a88901128e303c4a7891d11ba0d5401580090a463b746e880a5037639542298291052e017c183827d0be23f7c72787f50f822fc442388b70f2208d40c48185037a15240bf815314fa072c290876b041a03ec70290af080e11ac22b41cb8a3a166c240858482a71d04197815322f905fe0158749001e252448680050cbe31b407880b31dba251c607894f123a374405281bb1caa114c2f88e4f12a22404470817f000a0ee40e5417f8b3605fa0e5c291018e342c81f84fd14bd06f64a38c0f0f22254448081330c5a166c07e8e1302ca2ca20ddc749129202cc1108ad682a707940e78bf32436100426d414d80562a94001800f0e922524486800518da03340a68fd70b6209c454c414d954a197c3a48949121a31b40788947181e)) (q (ReplayFast.packedGroup 6 0x144a78c470ad2034c67d880515162d3c536835b0f52058c424816d074a278c3c786090dee2d34201865a82db000c89481fd1f4a011c581415d800615a45fd8adf15ba01266fc8048827715a41908541027614fa0a8c99915e2034c577414381ae034c4028ac123c60afc1d5809b001619940a8414182ca03ec6c385dc82770cec0c684b522c2099c0b28de5060a0f3a099c549020600e4084874912922434002894716f2303c4a7891d02662d2c54580f7158104ce6368fb502662d0456191df001e3f5c71b82bf1af617bc456413398da3ed40278a8901ee2afa01cc185029a03344638eb102fe06ec32f82bf04161d244a4894710e6303c5bc8c4d0f1e325c71b809b1de602141a7800b02a2211c4098d1b00723fbc835412981a62d042f591de824335ec51f410995b626545598ad715b2197c3a48949129e251c64c890d18da247460780f11ba2393c43a85b1029605cc0b241038a92040c066815300063afc0a688c70e92253c48e8947181e02947588e370cbe3744042885108222fc4623894911ba24340c288e902ae05942f58c4d074a44a40fe8fa51c0a011c1fe81c508ae42bc33c8665080a097c1a8810882071d244a4890d000a251c607894f123a326417b80e500d2040c08ac077167e042e2cd83528207034c0e78b4081cb036406fc90d000a05946c38b4d18da24345aa8b4301e2013a03bc2c90007000c03b801e81af0ebc30e40d190fa303c5958a73008a145c2fa831104fe0b64085409d9c621dd42d08b1280ef000c8098003155a275c56f81cd152101a60ac8ad68007000c1368ec7073e039202bc4971601015605783710cd1013e6368fd71c6e114a025c59b162500465aa89b916522b145838a8f00961d32001c00300ae0154027868f03c200440a280e501ba039c0918db302e9004600880618e9604bc4a3400380ae01540f080030022071c0cd91332146251c1d2887d03a900461ff81231dae2a845338b0f0b423652001c05700aa000c027801100d21ea403083bf036602543598e0b042a10647a88baf013a04a438c86a880d30044001804f01a20782030c6b3128a390c90881150032117c27790cf0ca6196c398816f19b1015e02a804f0d1e078402b8061033645fc0d7894680c3015c001804f0d66018403483c3038e25dc18b8f1d086e0102034c0570006013c008805500c2085c359876b081207844a280190d564844282821508be0d7c78e831300e2117409f80df0d96030c075813b06ca0d9c03b814502461ddc71e806880ef44cc73189470ffa3b5a030c003009e07840d3824880af013c001840900aa078400887a900ee06cc06b805707760e240d14057800600440f0804f00aa01dc06b8061000600440f0804f00aa01dc06b817b0e96251c6078b7900ae040c37b80e0820706cc04980950f52102435980e90b9e040c3658e6306ce0fe41f98729034223c2081c6b3072e3d4423283c881d3336408140e1894e33dc5bb8ad281af06cc04a87a908121acc70581a7049208544bf80971e3a1c648d486a881a30844124407780221ea4001804f08120154359802901a20e2404b8cd90b9e06d42f1807700321ca48d288f081a3000c027801103c21acc03ac029049101860dc80dd0526048c03e817480af06ec101405580aa066c0018011009e078402a805715361d2c4a48951193646b403a88e880af1acc204856918960344049860b0ac206740c88f23034e035c03081ef2122047c038824902e2015a06bc6b31ea2035c39240d18d6615a46258c7d128a00645d491c1034e09240688cd90dd2037c08f40d18d6646348d186ab1dc23d4439a81f504e6192c02b40558006013c0e1801103c2013c00180550cd603444c68ed1153a2a7c2d085110e96364c68a894902ba305c63690750eea098423e40d18006034430581b3012601543d486b318fa03840488ce9034e0504074817b0a360d9c1bf83890a0e32540908cd9088d048668a823e81d3041c70a814281c3000c02a821104a2055a068c0550f521acc63e801909da47040cc82871e3901563d486b318fa102402a8945003210ec5d486ab055a3b840bd816c80ab15a43d486b30366182c32b85612122035c0ce91c2809f013c02a80fc818f2bc4574824315c901d60638ae680ab01544df804e806f00dc02382051f9a1a7a02ac04f03c2015455480751542090c54e40759da226341a38011153a1d244a48c6d00ea01cc06840759da22a743a4894918da26341a3807501a32a7c52d85111f563f4c2cf8f270fb501560f08055009e1d2c4a3887d0ed62d54059cb290bea126a02ac04f03c2004430d80030cd601540bc807301c2054c0c281271d7e3ae468b80d10a2225244a88e6f23da0d5464d85a3083634840598f1281c31d2c4a48951193646b470e80c7982e1f147cf40738c1606cc3d4856900e6195c7f0897e80ab013c02a8132816706b409080c71031015602781e100ea1dac3a58949182e2c6402a8f9e80eb00443d480030ad20df403a85cf212233641578749128e303c03b86370c9a45dc37b878f074a0fc40bd841309e2401203bc3f907ea0edc0bd40758ad21ea43488fc90a82006423382ad02520fb2027c04f0526051407280b311ae02d403a81e1002204e423481450166218415c80e9016a15a40c681751dea06e2027c07711d201dc54d804f159a) (ReplayFast.packedGroup 6 0x39f41a18cd900de10e48fe88f5072e092424584d30d46278c894403f801e016c01f8b570e92251c6078039001e016c01f8b411c6e2de402991df158601762f782bf02de2dda02dc569067604ec1908fc90a82157c2418466807f003c291874912a2326c4a38b79181e25242a480390cd646b403380cf014a00fc02d805d1689029600183371cfa329c1a188f5209e0e047e483450ab63ba2033c74912a2326c8d68523128e2de460789490a9219ac029803f00b601740818abe80bb01dc3a48947181e33ec4a88c9b129e22a4623894918da3f5c71b8d5708ea0d6c64187f310462104448884900c2011c7d28e0d0402019c02e836f0862188c68a406780ee07ac8034061928e2de44a4887318da475c53d8183057e0eac04d835d1e7e060202dca8101ee2ada029c003066e39f466c8300807300e43a48ad315b6251c6078067129e24744548c4700a6186c5698adb159e114402d8a5f15b600dc53e4039932a1d244a48c1718da00e456880d90b423eac7e9851104c204a42578cd680bf387c82840398006003c01c8ad70ad22fec60a8adf000601bc1c581f319b20abc56e8ea9047a012604691be807301dc3a48c99132a042c06c400f8072003c12d8065007300e40248b4b15b22b0415f83ab073a2a2a024c039001e012402f8adb158612e4593405f801e00e402487491292251c486887d000a034c14640498072003c0248adb15862c9c537804f8e962dec1eb40498092186c01c865f0e9225244a78947121a3b7448e8c0f000a37440ae800f1566297c8ca8ad310fa2de456789cd227611441a4878b05fe20fa024c039001e04243a58947181e42dc3a58947181e25246368fb5129e247414d8165009e2d0a01cc00f007201245a58b2504862c0a024c17b0073003c01c804900c22c9a024c16516a900e63a48949121a001401c8749129231b4486865f01e2253c48e8947181e013c76e816c8073003c56d8ad30cbe1d244a78947123a303c43e8add014a357417b8a5f037e0592007c039001e2bbc01c800f15e2017c01c800f159a15243a48949129e251c4868c6d123a303c5bc80051f6a050c0278103156900e602f80490a92053406688c700723ae40bf865f0c360afc3a48949128e23842888102801f017c2a4800f0c3604845a58ad913622b043a58949128e303c5bc814302070eac15f8c0f16f2040c4f74121801e186c02f80490a9204844da8adb162e1d2c4a48947182e31b409b8fb50283006c006413795b62b0c1d582bf181e2de48ef81039af6325c0814121801e186c02f80490a92197c3a48949129e251c4868edd115224746078b79000a02946e8812101a6057c09b8cf5095104de30d8749129224340028edd01a6050407d86cb128e303c4a7891d014a2de44548549007e029c09b817902e20eac44441718cbe2adc2138cab14f607744988753006900fe52e803f0412026a0afcab9220e0afc1454121921a197c002800f00be01245688ab31f9e0482094c0771f5610a47cf41218cbe186c56784271956297c53e80f383ba24c421f8034801f01dc02f80490e9625244a38951182e31b46078b791202003c5a58b3f15b226c45608b15224233ec7278d57057e026c779877904621f640af400f8e962544480894716f2303c4a48c6d00be01240798adb16822b0c58b8fb50b563f5c727800f1ee60afc09040f38e96251c5bc8c0f129e24744a48c6d121a017c02485490cbe0a6c05280f11ba203cc094804f157e32e415f81039e7a180202fc05f00923ae4066810302a60534463865f0e92253c48e8947181e37444548949121a061430d8127041a079c6868ebf1ea624c40ee84ab0ea613fa02fc05f15de017c57881030c361d244a4890d1dba00140b68acd00bf040c024817115b22c545a7800316962a2c3a48947181e33ec4a88c9b129e22a44a48c6d182e26c430d87a902c629b40c889cf1fa61ddc2ca85b30b6a0cec1b7865900be2c0c0d288c5058a14ac01a4191969604747d588050a22035c2d0837106de14b42578f8c82f705945a641718092040c0b88adb162e1d244a48c6d1f6a2a343a4894f1152252460b890d128e26d430d8a6f0036047458289cf008e109c89c85b50e21006e28885a11f3e32bc064801a82e7000c0b187a9066e0fdc36580fb0e061cda0b8c7491292243400281030c36012476e816d0006197c19b8ad1144e07645dc8ace82db034c0aec11d02831d244a4890d0cbe31b40788947139e1ddc857837102ce108413e8295088504ce4f1822e81e701dc3a489511202251c607894f123a25246368c1715b62b4456b81bd15b2029469b8d571a2a03cc111835a809304cc024814d019a3afc0a0815182fe2f6c07b4141a02623a4012c7a9000615a45fd818d004a278c1de86090d2246c42a585cb03da455a012c00302c60cdc2b48bfb2252397c03780250a96102c27240498e9225244868133009205440a0404980921d244a4890d000a251c5bc8c0f026615240b6815d01ae050c56191df057e2ddc2fc816f9af611fa0aec16d128e303c4a7891d188e25244868adb14fa2b640ae8ab3014a20141038f0902f2297c3f8822b159d05b64a4890d028315a4190853f082e0502024c133027601240a8c151159901260018133027615a40c68bfb02ba05b45ab804916a905b60018749128e303c06b8949121a)))) (q (q (q (ReplayFast.packedGroup 6 0x405286ff02ca0bdc19b80690f52058c2598737235e023c176906f07a23122047cd1903ee1b240479163003101a6000868f0e92003c4a48947193201a460b8c6d00961de413080b70a220934092801b022902de0e78b128097168402540a58006059405286db1bf21b7486080e320a2047c05b40a59a0a029205dc0030176032c2e590c0814b059400080a5018e1de41b380b70197000c37f87a90ad202ec84882af096608f4319803d08c2157a05bc74900021a3c0e780b6818f00040b285950b3602ec05bc749128e303c5bc80b68177000c37f856900fe24a429f8ea70d920a6435890f92046023425e8c7f048102de000868f157e026456b40a58006148c000868f05ee0cdc012874912a232640348c9b235a045405287790eea0d9c1b8800905de205c06289511936251c60781cf18de2a2453582c51601029603b8951193646b42cd85a70b4a2a245358b011f6a032a04ecac701330afc06d40938d1e064a027ca73009e2b1a045c951193632648d68067168901d62d6800280db0f7c19f813c80a71ea40d9833f043d003e007874a80830104151404594d634dc5324039800631f41ca40378b2a052a019c5111a51003e4a48c6d01390006007800111d1003e0008af100660004007866b006e2b344cc8ae70442144468a89cf0e920dbc1b88949128e326423e8c0f016e201406b8cfb02620d3404c8410806f00cc0008749128e303c402894f123a22a46238c99159a26640638a7f15ca035c67d808514c221440238067006e3e9457684450d2e15a47158d6e8067059457980018002404c00080cd029a3afc0a880010066003c01c80450016096a022ceb904523ac201cc001001e3afc019814d0072042407f8ed7024e054c0bf8517113900e60008ebf006603340a68eb10bd600e40bf80f71b4627ba01cc00100663ac42f5800f00b63b5c28b874f1aea072a019c00100c900a609b801180a600fa000c0390002004401980290e96251c5638c0f07560112014c0330022000401c800f00521d2c4a48c1701c22d5c5958135163500a600183371cfa0d0c5ae86e1005100ce008803280bb025419e863104cd00a600180cf180500460008039001e19ac008805d00ea0ffc036874b1292251c60b8c6d16f2038401485a11faa3f4c7d5852d06de0292036c00300ba1ea419b8163012601ae001806d00d606d41c6808a8127000c3a48947181e01740b183370f5233641a180930986074c2f2878d0dee1cc434080bb05d9024e001834319b21d244a48c1701c2251c43e805d0cd647f425f849d012616540c340e1898e2682049c00302c60cdc0e984c9091613ac4f183c50126010418d40758006003c3a58947181e03fc07086f701d206d41c680e30b9e35fc2a2843702da0be403a40e980061ea466c816f08724304074807102da0abc11e824882df000c66c91fd0d1607cc84880710a8a141c04684c90916092207fc0030f520cdc0b18e7d19b20d0c21c85cb23fa1514264808d090a1a2c4f182eb07e60fc40d980fe80bb1d2c4a489471932305c607887d04d6123c1d5878b02de01741ff920123de2214033416f957e2644033405d80061d2c4a38c0f091e09ac3c589511936252446e83371cfa0d0c24e843903ae165468a834b0b0a46b426b82fc8023000402e81650021057e0ae814319b2057c0b6c003087210dc340804882bf000c190868b0a8a0c340468507068a02e20aec003064206d41c680e302ee15146bf850a82872e04001405d80061d244a38c0f0002003c02e87a902c604dc09d8cd906860c8c0e985e5067a0cfc3c689e300321bdc156840b053a0a9209dc0030f520cdc03681b50672397c1e989e2826f000c0b183371cfa0c8466c8343087247f426484890a8901760078001007e05943a480f9168500fe00183371cfa0d0c21c838103ad00060078039007e0174000874912a2326c4a48c6d0cd646b458482551635000602e803f0e92251c5bc894918da305c01c800f0cd6000400580291faa16847d58fd30a220dbc1268cd7014b12bc23e4029962e441c8d0400b80060cdc0b180870506289c47a810704921b5c01487030d0245dc26980fe8003254464d894716f225246368c171932152409b800b00020292005c947181e035c01d800b157d017e7d5836700bd04de0018337010e23d409b91ad071a019c8288e1f162504de00191ad00ce412c589889720a101760198749128e00e42a4805d0c36040c01f800f02420594562412180060cec19b81630506289c04388f503e60f7c478834319aa042e1a2826680c3000c19b806b071a4604159405d807e1d244a38b79181e00e4007810b00c22d048ef8ac31c6e0172030c03f001e00e408581650e92251c6078cfb16f225246368b431fae0182005c94716f2303c4a483ab00162dda030ce371aae11d4641884100c203dc562410b80060cdc085806d010e23d4825816520a20d9c2f0410b80060cdc8609051018a0a0c075816501a70794547403f80061d24007803f01a615a45fd81090006033c74a8b5c8213000c2b48bfb182a01bc1a1838b03e61ea466c82af1d5209e410e91bf046e0c342728baf0a7a1a4427c872a81a7251c607800f01a6138c00183371cfa033c74a824881a7003c4a88c9b128e2de464c8039235a016c052c067157e429404d406780ee042a02dc003066e) (ReplayFast.packedGroup 6 0x97c5dc402d8e9a251c5bc8c0f12921a3c016803300061ea419b804508e2165402c402d9d72049c3a68947129e22a4106804f006200b40bf404f9d62303c46381851dae077c0568cc48063049c018810702a6040475f8ffb088a1164184855e8093003c06680010e92251c0248065181e31348178eb11dae08d401280a902fd012600183a503760cdc8948c49042a03ac4b480c5044900ce04c817e8063027c1e38092801f00cc0008031019e003c579403395ea003e019800f00d100ce0078749006601240b2800f16b90126001894918da305c02f8b1a806700cc018800f009e01a400183371cfa1b8c1244033806200cc000800f0e9a013c3478b5d0006012421c80612122323c5054061928e0184494819280c3000c21c90c1086e038c29d808d00e207c411e82ed07d60fa480f4049800647f4342868b1eaa42442a2853f011a0c3417482eb09160122027c0030066186c00780310e92251c030806d04d2013a036c003001e00c403086cb139e1d244a48c6d0eee0d9c019815d0dc6254464d91ad129e311c4a3861b0a4601b433f9155009d01b6344822703b212740b3836f04b22b3c53e8e7714bd01860018033064200c40078749128e057430d8c0300da01848fe843922d6013e56f804f158d01b600185450a821a045da404f809e040a030c003064202340b68ea91f920c3417482eb068a012608880b8806700cc007804181161d22019c003001e00c40008749128e303c4a48c6d0a4601b44e787770b2a0d9c0b08033008219f433f854522aa038c3718b4523c216bc30f804906de2b7a024c951193646b403d4041800600cc007803100021d244a3806d139e2524636877702c20d9c2ca89511936303c291804103e235fc344915501c613148d68e9503122d1404191e08083000c02084c5086e1a0c0244041800601042a281d700460232019c003001e00c40008749128e01b44e7894918da1ddc0b083670b2a254464d8c0f0a460594019806103e247f46bf91550872038c8d68b4523c201c4041c5af0c3e093c03dc2910fea032a030c16d0a8a01840eb406d8006303c365803300da07c48fe8439237e2ed48b58b4523c22b1c2f68b2b01522b7a036c0030d9605b434581f300822d148f085ed1656018403d854480c3000c046830d068a0d82020c00302920cdc0308343070212842a28509011900ce00181490d0e0e5c60181f1011a028c030835701861504095855b01a9003e00080310182033c0078249000601b466c81b50f520e34359807507be0e6402280ab00a60f4c00c82ad07ea0e9441e821e801f000401886b301821a3c3a58949182e0104025800f016e1b2c019404181821d2c4a48c6d010601043ba40838182000401886b30e96252460b80cf0d961a140418417031503060008031019e092406b406d8d661a148e5806c81571acc19d8023018201b413380a319b1011605580c6808300c4000894716f2303c4a48c6d037a01040b5809b09322dda020c00317a61ddc1b386b3066e036c8288041208a11b402291e9018a076408685fd074a3314544408380060104359868523960e6463e839500460ca478b814704960d04133404180061acc03a83370106000c359868523960e6406d804120a2479413391a50c2e03a60cf82a28083000c3598685218233cc21a83e70e0a01044a240db80060cdc63e891b07b501b6359868500ea1ea41f1833f036601b464a807081af000c20490c10d6601d403880e31afe057c1ab85450a8210dc051812b018631f42ad8394819f1acc03a82e114561332065c077160e29c40e08a8e817b02f4049c003066e0c646248567077e395a018c09300622bca063c003066e058c0e9833f067a18e2060c7a90046489428384bb0cb206cc7bc40ab80060cec3d4833702c619640d9894501560f6c72f8305206502ae879814e812700c407d874d128e2de46078e6315ba0d9c01e80310125027619d83210ad224a413a83ca812700043478099158900f6001833722aa41440ec80c5160e29c42fe8a8e806300c457a803102ca00f43a4894700021a3c0d7403d82ca00c43a4894918da00f40478947182e2bbc7da899902822b9a047cacf15a2125456c403d8062043c000808f00061bfc2b4807f17f606346fc845908c200f412081fb0181023e018874902ca000434781cf15d900c6018808f00021d244a3809302c9023e0008031015601a4001833712ee246c62483db020a1c2442d40698e92251c5bc8c0f00021a3c04e8ade80630594000868f00d200c4365808f0e9a25244a38c6d1fa6009a047c00300621b6c8608df901c64144063403180d200040b2868f011e0ffc3a68947025e009c57e80311649009e57d8027161d023e04780c780d205943a4894710fa2de460780010d1e04bc14680991575023e0008069014a01a400081650d1e1d244a381cf011d029600183371cfa1bfc3d4816303f246bc25990f1048a01c4046848b0d91023e5918027160101a60b280a5011e1b2c0348749139e251c2d08c0f16f2031a034c003011e1b6c8608df9014a00040b282f7066e01a43d481b51cbe34fc1df872304ed023e0b28001014a023c3a48949128e305c6078b79018e14442d080cb0b4214443a4894716f2303c4a48c170d1e026455b8b931581032e5678b9315b1031e000868f15a2026455c408f8006)) (q (ReplayFast.packedGroup 6 0x340008e79004e4852000c073001a001400083471cf2485417b805701fe027c0198409002205643a3400d8042003c006805d15cd0086007800d0e92254464d8005007a46b464c8af50d6601d4204800100b201c4022803103b2298453f8ae500ce434c57681fd2122020c35783a705ca1512007c00d0042003c0354027800200b402580570132017c0218cc8801f008401e8001000a00b4006800f0d1e1d244a3887d0d66017403a80b7004e02bc0118c7d012201ec195824b027e33641f140278d6601d4000802d00960edc04c805f23ca0caa010c005007a0004006800f0e92254464d91ad128e21f464c834700ce01b4010802701a20004016807f002a15a4048806f00520ea40188361011641cc109808709ca00aa013c04100190086016804b076e015c04c808f00aa332485e802721a2479c12383ef06ca063c010406d800200b4359840900ea01c402b80450062014404b80ab0d061672028c02d0d6601d42048071008a024c02b803900460c4c028813f00d902be5878a6504fe2ae201ec03d00e7003c5ae406b80ba2c6a01ec00f007a2bca00ac5690106005202ac06f0052015201ec001007a0ee402ec74912a2326c8d6894918da305c00083470b4214447d58125139e21e479384af00b900f60008749001e01ac1dc803d128e21f405984e10bea2c9a01ec001000a003c58c83b901fe00f2035c005001e2c64084800d007b2d0c3a48951193646b464c8066800b0014017c00f02ad006e0ee87cf0fdd00160078b5d001e2bcc002800f001a006c58c4019809600d2002c001005a0d1c00780fb005e00143a3895b1292251c4868c6d10fa283c01e814b1cf216540b0800d0b4a01ac12e80af018a151420b8ac5092629b413f8b24800b00143d480fb000200b4012807300fe39e400c8749139e178c4a88595034a326c49480c514e22a3c1628b06815f29c45948ac501ea034a017c00f01f600043a3894918da0ee47188b42800b00340078d8701f600041a3874712b625244868c6d000a052c2d285a7005d02b6004847481573a1421e401b8e8e252463685a100361dd2017c06b01e22d3200dc5110b4200041a3874718e2335c4a48261005e12bc00d4003a3fa000a054d129000502960b1800280ef01dc42140a39eaa000a028c0510005027e1a180028133414400140939afe000a047d1550005023672f80028117023400140878476000a041cbfb000501ee1cc800280db0e14001406b80ee1fda034d0f1000501968ab800280c34304001405f810e000a02ec0770fb50166823800280af31d40014055a092000a029ce7d0005013e624800280970cdc001404581c6000a01dc07706ed00c61798002805b0dec001402983e6000a013c1f10005006e60b8c6d0251003e3b58000801b0ee4000c00d001e000200ac5691829003e2928a72801b003473c8000801b000490a8003001e000418f802d0f52058c01a8015001a1acc03a806b00e233642dd873103a61c140748944801b00540078001063e00b401a802900961d1c4a48947182e31b40708027001a023c1998fb500362a0a013c03100890036007868f0e8e25244a38c1701c2003401340158006003c000831f005a00d407f8e7d0e8e25246368015006f37e4052401580520054713803c806b000c0128503012a1c1423186090876355405e403182ca00da016c001006600a43a3803502ca43b4547400f801e4854000400f8002003c014c15306663afa007c0011cf200b401480010e8e251c43e800f07fe00c41998a850bea381a007c02900021d1c4a3802d001e03fc025803b025e2c9a018c7471292251c60b887d01c2049458b8b0f13e62bea016c0011cf2000c014800f00020c7c0b1813b0e8e25244a3890d18da303c027802d006233641a1917706461bdc63981d28063000c0b187a9014e05cc018404f800203fc02580ff000a148c30d8165002a361c0a581550eed012e61c8a8a805b000c09d87a9055a0abc01f83df00e2087c02983e500320c14016403f867a129201dc17d0e8e25244a78947121a31b448e8c0f000a0152018c949128e31b4607877706ce00ea014c0011cf2000c00787a90002058c012803f0016029c3a380290d9600540b98731055a1c04018403f80060094090811d014e0cec09d81630f52000418f87471292251c6368c0f0eea1ddc2ca83670cb200ec15682af07ba00c40389129060a017410d403b8e72416c1f840299292253c4a3890d18da247460780050eea3f4c2d38ad1162a02bc58b400f800239e4007800100521d1c4a3887d006a015c5a04035993200ec66080668053003c0008029007e1d1c019816501f100a63a38949129e24744a38c0f01c9003e0008e7900060004007802900b6012c019874712923264636877906ce4144062844f1342019a014c747129224340028c9900ce00ca007c003001e000418f80350052059404388f502021d1c4a48c6d009200c4156815b06ce39143bc40498612389201ac7471292253c4a3891d181e037a019ca89066629aa018c00317d60a8a016ce5904cd003e000829f15ae0bdc3a3815901b100060079013001e000401680cf02ad00b600788e9001e033400080491d7200b44638127041a1444700874d1292305c1078f1f0b3e253c454890d041a049c463818502a6032475f8035117a22fc3ee84df050a) (ReplayFast.packedGroup 5 0x1134228897d120e25b40fe82070f2a05d41d280a88017003400085f50b42144437c86fb0272113422888d711b60b9c46e891d083614040e4804c800700040cb800d0002006c0dc8011003a039c2d08511052602d436b80030042002c0ba807902720eac10380dd008e0c9c4aa848d10c220cc6a88c1e80430004006800f01ce168433581b70bd62f7c3c6821904c204e44b8837108fa240478a40038002006c0dc8011003a039c14980b50006002c0ba807902720004007800d040e0eac28880dd064e25546fd88610cce305c63688731e7e139a001c00f001a000405a86fb0df2006c36b81b90022007407385a10a220a4c0db85eb00ce23344318f9f0a5a031420b80a302361a2c00181d9004205d403c820713de0c2c31381130142095a010c0010526012c04c88f500c2122c26986a302650076000819b0002006c00880b5003a048c28b8021000204e40dc80ff01ba22740ba40218002003400781230bea145c09c81b70042342200ec0010526004400d805b021205d403c81b701ba00040dc8327016a081c1d58e811312219443186f90df6311c4b68e37010a04e442880be803700040cd800101fa0004008801d0526006c000800d001e02d405881b901ce14442d0861b0cbe04e40ed80dd004a37bc43c8cff058e233c36688a901e5009600080e723a604e200ec0010526006c00880b50162197c06e80250246145c2fa81b9003a05d403c88e2803b000405a80b102461ea432f804b014a014c09c80a71a9e1bdc00e8196804b000400d80dd05261ea405a80b10cbe00942b4817500f2020c1d581b9040e25544328c47123a1f2c0cb86f71bf204e4053822b054e1cca00dc0290ed6006a010c97d00cd006e0008293002206dc05a81b9003605d403c8020803700040dc81b7016a0374000800d001e02c414985eb0b36197c00d8bdf0f1a36e436786cd12da25ac4b8836706e2243c6cd88dd1202023c148907f1e761a640ec87cf096e2fcc6fe802a80370004007800d052617ac2cd80b10df21bec00d86cf0d9a00ac016879112d625c46368901022e301a016c00f001a175c17e81a91b61006e000800d001e1bec37c80b10bd6166c32f8e3121ae257c4ac896b121e223471b8791176e11ec00d841080570004006800f01621b3c366802b12d625c463689011fae0204056402b801a003c36686cf1c6e1e4415580890bae258c0d48cca805300040cb40278002003400780b11faa3ed413e402181ba0004006800f0162082c10383ab064e25544c4886110c61be44868c6d12da3c246a48fd71c6e22b2008c0010761003e00081b0801b00040a24005808a050a000c02f000a))) (q (q (ReplayFast.packedGroup 4 0x1c20486b300ea01c400280d700c206e4049809902ea002c00a9091036a0374091854502ee01f421b813f0525002e0008003000e1acc002840900c2024c04c817500ea01c40dc80d701ba002c091812b01ea01f42a088ef052605a41d2876b0655002e00180070d66001420480610126026406b807500e231f401180391e2e10b40a386d700a20922003c00101fa00040cd800103720a4c06e800b02ea001c091807d0761001e00580070f52027412485690106000c6fc80ba8017001c001804b006a014c0fc80690116002c01b824880170294001832100160ef44f1803f0e0a117c1c384f48017000c0258035009e023400b9061033e042a003c001033600040dc81b705260374058800702ea01e4008800d001e0c9c1d585eb13de25b44b5886318da0c0c6a38d491f6a3f5c0ff80ed04fa0a443e787dd06b1001e000800d001e06e40db829301ba02c4001868f0096002c09181f9000e01a4045813907f6011c01481650b36145c097806700c6098c4ac88fb106625f47da86291d320a1408c80ef10961eec803400b8006012c0298503012a1c142318d5500d24584045800b049237e4269849108661b2468c806480170c2402483870a72099a001c001032e1dac000819b0002004400181230bea06e400e80e70a220a4c05a800b0272) (ReplayFast.packedGroup 3 0x4007800d0162065c09c81b9000a076c00386cd02ea039c00885a10a221dac149807901ba0c9c023887923723514466866f106a21844b5895f00ee08b46b38b7710fe009a003c001033600340008007000a039c00885a10eea257c466800d0002001407380110b42076c43c4007801a0004002800303b6039c00885a10d1e001c0918d69025e2322003c001001a003c0028003032e076c09c81b901621b34367804b01ce00442d085110d1e0064281876b036e132c1498f1f0bd623244678c17119a04b43d98c0f111a22a447e80090bae110449687930b0218a440b8b87090206ac2028ffa800b00040cd80010006)) (q (ReplayFast.packedGroup 2 0x48c0ba800501ce00442d085110bea076c43c88c910fa004c06e4009801a0004058800501ce00442d0800303b621e44678b97001204e4466895f0ef606e433a866103a219ec0f188d3101622a4464888d16f2152400381750a221a3c06e8327008e3fec6448445096e1ac422d81fd1136026c404803a8013) (ReplayFast.packedGroup 1 0x30002007a001c001000600143598075032e0b8419a84cc800b003400080070012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1084 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  intro h32 h44 h52 h53 h56 h58 h59 h63 h64 h76 h84 h100 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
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
  have u61 := (R u125 Z3105 125)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3432,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,Z3967,Z902,Z902⟩,(R u1 Z1649 1),Z2404⟩,⟨⟨(R u7 Z296 7),Z3603,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1118 7),(R (R Z4036 u84 84) u100 100),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1875 u5 5) u53 53),Z2583⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨Z1339,(R Z4105 u100 100),Z1339,Z1339⟩,(R Z2036 u56 56),Z2835⟩,⟨⟨(R u7 Z695 7),Z3901,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1511,(R Z2297 u61 61),(R u125 Z3192 125)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3488,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z965,Z3985,Z965,Z965⟩,Z1701,Z2444⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3651,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2626⟩,⟨⟨(R Z549 u44 44),Z3792,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1377,Z4123,Z1377,Z1377⟩,Z2086,Z2897⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,Z2335,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3519,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1043,Z4001,Z1043,Z1043⟩,Z1744,Z2470⟩,⟨⟨(R u65 Z405 65),Z3691,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1231 57),Z4070,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u70 Z1947 70),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z613,Z3840,Z613,Z613⟩,⟨(R (R Z1425 u76 76) u84 84),Z4141,(R (R Z1425 u76 76) u84 84),(R (R Z1425 u76 76) u84 84)⟩,(R (R Z2166 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z795 1),Z3933,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1571,Z2358,Z3324⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3574,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),(R (R Z4019 u32 32) u76 76),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z457,Z3733,Z457,Z457⟩,⟨(R Z1294 u58 58),Z4087,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1988 71),Z2785⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u125 Z1469 125),(R Z4160 u53 53),(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R Z2219 u105 105) u123 123),(R Z3104 u122 122)⟩,⟨⟨Z856,Z3951,Z856,Z856⟩,Z1625,Z2380,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3437,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z913,(R Z3971 u56 56),Z913,Z913⟩,(R u1 Z1656 1),Z2413⟩,⟨⟨(R u71 Z302 71),Z3610,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1126 7),(R Z4040 u84 84),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1883,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R Z521 u76 76),Z3773,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R Z1347 u59 59),(R (R Z4109 u56 56) u100 100),(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R Z2059 u100 100),Z2844⟩,⟨⟨(R u7 Z703 7),(R Z3905 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,(R Z2302 u61 61),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3498,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z975 u52 52),(R Z3989 u32 32),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1710,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3656,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R (R Z1187 u32 32) u56 56),Z4057,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u6 Z1920 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z553 u44 44),Z3816,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1384,(R Z4127 u53 53),Z1384,Z1384⟩,Z2126,Z2901⟩,⟨⟨Z752,Z3921,Z752,Z752⟩,Z1546,Z2340,Z3310⟩⟩,⟨⟨⟨Z162,Z3545,Z162,Z162⟩,⟨(R Z1054 u69 69),(R Z4005 u53 53),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1748,Z2474⟩,⟨⟨Z425,Z3707,Z425,Z425⟩,⟨Z1269,Z4074,Z1269,Z1269⟩,Z1952,(R Z2749 u113 113)⟩,⟨⟨(R Z628 u69 69),Z3859,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1430,Z4145,Z1430,Z1430⟩,Z2170,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z806 1),Z3939,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1584 u127 127),Z2362,Z3333⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3579,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1091 70),(R Z4023 u76 76),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1796 u100 100),(R Z2511 u53 53)⟩,⟨⟨(R Z473 u76 76),Z3742,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨Z1309,(R Z4092 u32 32),Z1309,Z1309⟩,(R u71 Z1997 71),Z2792⟩,⟨⟨(R u70 Z668 70),Z3881,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,Z2250,(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨Z868,(R Z3955 u100 100),Z868,Z868⟩,Z1630,Z2384,Z3388⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3445,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z935,Z3975,Z935,Z935⟩,(R u65 Z1673 65),(R Z2429 u127 127)⟩,⟨⟨(R u71 Z310 71),Z3633,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1139 71),(R (R Z4044 u56 56) u84 84),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1890,Z2606⟩,⟨⟨Z528,Z3780,Z528,Z528⟩,⟨Z1356,Z4114,Z1356,Z1356⟩,(R u57 Z2070 57),(R Z2856 u127 127)⟩,⟨⟨(R u71 Z717 71),Z3909,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,(R u125 Z2322 125),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3505,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1718,Z2462⟩,⟨⟨(R u1 Z376 1),Z3663,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1210 u84 84),Z4061,(R Z1210 u84 84),(R Z1210 u84 84)⟩,(R u6 Z1925 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z599,Z3823,Z599,Z599⟩,⟨Z1391,Z4132,Z1391,Z1391⟩,(R (R Z2141 u44 44) u58 58),Z2906⟩,⟨⟨Z769,Z3925,Z769,Z769⟩,(R u63 Z1552 63),Z2345,(R Z3314 u127 127)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3550,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1754,Z2479⟩,⟨⟨Z437,Z3713,Z437,Z437⟩,⟨Z1275,Z4079,Z1275,Z1275⟩,(R u7 Z1967 7),(R (R Z2775 u53 53) u56 56)⟩,⟨⟨(R u6 Z638 6),Z3863,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1440,Z4150,Z1440,Z1440⟩,(R (R Z2194 u44 44) u59 59),Z3095⟩,⟨⟨(R u65 Z821 65),(R Z3943 u76 76),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1615,Z2369,Z3341⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3589,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1099 70),(R (R Z4027 u53 53) u76 76),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1812,Z2551⟩,⟨⟨Z480,Z3749,Z480,Z480⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4096 u32 32),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u71 Z2003 71),Z2797⟩,⟨⟨(R u70 Z676 70),Z3885,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,(R (R Z2271 u76 76) u100 100),Z3158⟩,⟨⟨Z880,Z3959,Z880,Z880⟩,Z1635,(R u63 Z2392 63),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3471,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z945 u84 84),(R Z3981 u84 84),(R Z945 u84 84),(R Z945 u84 84)⟩,Z1694,(R Z2434 u127 127)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3642,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1148 71),Z4049,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1903 u69 69),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z533,Z3786,Z533,Z533⟩,⟨(R (R Z1372 u89 89) u123 123),(R Z4118 u53 53),(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u57 Z2078 57),Z2889⟩,⟨⟨(R u71 Z726 71),(R Z3913 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2331,Z3302⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3512,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,Z3997,Z1034,Z1034⟩,Z1736,Z2466⟩,⟨⟨(R u1 Z386 1),Z3675,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u57 Z1223 57),Z4066,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1940 70),Z2684⟩,⟨⟨Z607,Z3833,Z607,Z607⟩,⟨Z1405,(R Z4136 u56 56),Z1405,Z1405⟩,Z2156,Z2910⟩,⟨⟨(R Z787 u76 76),(R Z3929 u53 53),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1562,Z2352,Z3320⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3568,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),(R (R Z4015 u76 76) u84 84),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1769,Z2485⟩,⟨⟨Z446,Z3719,Z446,Z446⟩,⟨Z1290,Z4083,Z1290,Z1290⟩,(R u7 Z1976 7),Z2781⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1451 u61 61),Z4155,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2203,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z845,Z3947,Z845,Z845⟩,Z1619,Z2376,Z3375⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3596,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1105,(R Z4032 u84 84),Z1105,Z1105⟩,(R (R Z1823 u44 44) u52 52),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z493,Z3757,Z493,Z493⟩,⟨Z1328,(R Z4100 u32 32),Z1328,Z1328⟩,Z2016,(R u63 Z2823 63)⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,(R Z1505 u32 32),Z2276,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u84 84),Z3963,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1639,(R u63 Z2396 63),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3433,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z903,Z3968,Z903,Z903⟩,(R u1 Z1650 1),Z2409⟩,⟨⟨(R u7 Z297 7),Z3606,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),(R Z4037 u84 84),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1878 u5 5) u53 53),Z2586⟩,⟨⟨Z513,Z3763,Z513,Z513⟩,⟨(R Z1344 u59 59),(R Z4106 u100 100),(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2040,Z2836⟩,⟨⟨(R u7 Z697 7),Z3902,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1512,(R Z2299 u61 61),(R u125 Z3193 125)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3489,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z972,Z3986,Z972,Z972⟩,Z1704,Z2450⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3652,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2627⟩,⟨⟨(R Z550 u44 44),Z3810,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1378,Z4124,Z1378,Z1378⟩,Z2117,Z2898⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1533,Z2336,Z3307⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3521,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1045,Z4002,Z1045,Z1045⟩,(R Z1745 u100 100),Z2471⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3694,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1232 57),Z4071,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u70 Z1949 70),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨Z618,Z3841,Z618,Z618⟩,⟨(R (R Z1426 u76 76) u84 84),(R Z4142 u53 53),(R (R Z1426 u76 76) u84 84),(R (R Z1426 u76 76) u84 84)⟩,(R (R Z2167 u105 105) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z798 1),Z3934,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1572,Z2359,Z3327⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3575,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1084,(R (R Z4020 u76 76) u100 100),Z1084,Z1084⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z466,Z3735,Z466,Z466⟩,⟨(R Z1295 u58 58),Z4088,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1991 71),Z2786⟩,⟨⟨(R u70 Z661 70),Z3878,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u125 Z1470 125),(R Z4162 u56 56),(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨Z858,Z3952,Z858,Z858⟩,Z1626,Z2381,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3439,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z916,(R Z3972 u56 56),Z916,Z916⟩,(R u1 Z1658 1),Z2415⟩,⟨⟨(R u71 Z303 71),Z3613,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1127 7),(R Z4041 u84 84),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1884,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R Z522 u76 76),Z3775,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R Z1348 u59 59),(R Z4110 u100 100),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z2060 u100 100),Z2845⟩,⟨⟨(R u7 Z704 7),(R Z3906 u84 84),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,(R u125 Z2305 125),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3500,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z976 u52 52),(R Z3990 u32 32),(R Z976 u52 52),(R Z976 u52 52)⟩,Z1715,(R Z2459 u64 64)⟩,⟨⟨Z368,Z3658,Z368,Z368⟩,⟨Z1191,(R Z4058 u53 53),Z1191,Z1191⟩,(R u6 Z1921 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z580,Z3817,Z580,Z580⟩,⟨Z1385,(R Z4128 u56 56),Z1385,Z1385⟩,Z2135,Z2902⟩,⟨⟨(R Z760 u32 32),Z3922,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u63 Z1547 63),Z2341,(R Z3311 u127 127)⟩⟩,⟨⟨⟨Z163,Z3546,Z163,Z163⟩,⟨(R Z1055 u69 69),(R Z4006 u53 53),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1749,Z2475⟩,⟨⟨Z431,Z3708,Z431,Z431⟩,⟨Z1271,Z4075,Z1271,Z1271⟩,Z1958,Z2753⟩,⟨⟨(R Z630 u69 69),Z3860,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1431,Z4147,Z1431,Z1431⟩,Z2188,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z808 1),Z3940,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1585 u127 127),Z2366,Z3335⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3581,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1093 70),(R Z4024 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1800,Z2541⟩,⟨⟨Z474,Z3743,Z474,Z474⟩,⟨Z1312,(R Z4093 u32 32),Z1312,Z1312⟩,(R u71 Z1999 71),Z2793⟩,⟨⟨(R u70 Z670 70),Z3882,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2252,(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨Z870,(R Z3956 u100 100),Z870,Z870⟩,Z1631,(R u63 Z2385 63),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z937,Z3976,Z937,Z937⟩,(R u65 Z1679 65),(R Z2431 u127 127)⟩,⟨⟨(R u71 Z311 71),Z3635,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1142 71),(R Z4045 u84 84),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1900 u69 69),Z2607⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,⟨Z1365,Z4115,Z1365,Z1365⟩,(R u57 Z2072 57),(R Z2858 u127 127)⟩,⟨⟨(R u71 Z720 71),Z3910,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,(R Z2324 u105 105),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3508,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3994,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1724,Z2463⟩,⟨⟨(R u1 Z377 1),Z3665,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1212 u84 84),Z4063,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1926,Z2674⟩,⟨⟨(R Z601 u5 5),Z3824,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1395,Z4133,Z1395,Z1395⟩,(R Z2142 u58 58),Z2907⟩,⟨⟨Z775,Z3926,Z775,Z775⟩,(R u63 Z1553 63),Z2346,Z3317⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3563,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u6 Z1065 6),Z4010,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1760,Z2482⟩,⟨⟨Z440,Z3715,Z440,Z440⟩,⟨Z1277,Z4080,Z1277,Z1277⟩,(R u7 Z1968 7),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨(R u6 Z641 6),Z3864,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1442,Z4151,Z1442,Z1442⟩,(R (R Z2195 u44 44) u59 59),Z3096⟩,⟨⟨(R u65 Z824 65),(R Z3944 u76 76),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1616,Z2371,Z3351⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3591,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1100 70),(R (R Z4028 u56 56) u76 76),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1820 u44 44) u52 52),Z2560⟩,⟨⟨Z481,Z3750,Z481,Z481⟩,⟨(R (R Z1320 u89 89) u122 122),(R (R Z4097 u32 32) u53 53),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u71 Z2004 71),Z2803⟩,⟨⟨(R u70 Z677 70),Z3886,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,(R (R Z2273 u76 76) u100 100),Z3178⟩,⟨⟨Z889,Z3960,Z889,Z889⟩,Z1636,Z2393,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3472,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z947 u84 84),(R Z3982 u84 84),(R Z947 u84 84),(R Z947 u84 84)⟩,Z1695,Z2435⟩,⟨⟨Z315,Z3644,Z315,Z315⟩,⟨(R u71 Z1150 71),(R Z4050 u32 32),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1904 u69 69),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z535,Z3787,Z535,Z535⟩,⟨(R Z1373 u123 123),(R Z4119 u56 56),(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u57 Z2080 57),Z2891⟩,⟨⟨(R u71 Z727 71),(R Z3914 u32 32),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2332,Z3303⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3514,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1035,Z3998,Z1035,Z1035⟩,(R Z1741 u100 100),Z2467⟩,⟨⟨Z391,Z3680,Z391,Z391⟩,⟨(R u57 Z1225 57),Z4067,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1941 70),(R Z2694 u100 100)⟩,⟨⟨Z609,Z3835,Z609,Z609⟩,⟨Z1408,Z4137,Z1408,Z1408⟩,Z2158,Z2911⟩,⟨⟨(R Z790 u76 76),(R Z3930 u53 53),(R Z790 u76 76),(R Z790 u76 76)⟩,Z1563,Z2353,Z3321⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3569,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),(R Z4016 u76 76),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1772,Z2486⟩,⟨⟨Z447,Z3721,Z447,Z447⟩,⟨(R Z1291 u58 58),Z4084,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1977 7),Z2782⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1453 u61 61),Z4156,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2205,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z847,Z3948,Z847,Z847⟩,Z1620,Z2377,Z3376⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3598,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1110,(R Z4033 u84 84),Z1110,Z1110⟩,(R (R Z1824 u44 44) u52 52),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z495,Z3758,Z495,Z495⟩,⟨Z1330,(R Z4102 u100 100),Z1330,Z1330⟩,Z2022,(R u63 Z2824 63)⟩,⟨⟨(R u7 Z688 7),Z3898,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1508,Z2280,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z897 u84 84),Z3964,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1640,(R u63 Z2398 63),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3434,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z905,(R Z3969 u53 53),Z905,Z905⟩,(R u1 Z1653 1),Z2410⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3608,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1122 7),(R Z4038 u84 84),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z516,Z3767,Z516,Z516⟩,⟨(R Z1345 u59 59),(R Z4107 u100 100),(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z2045,Z2838⟩,⟨⟨(R u7 Z700 7),(R Z3903 u76 76),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1513,(R Z2300 u61 61),(R u125 Z3194 125)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3491,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z973 u52 52),Z3987,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1705,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3653,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1158,Z4055,Z1158,Z1158⟩,(R u6 Z1915 6),Z2630⟩,⟨⟨(R Z551 u44 44),Z3811,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1379,Z4125,Z1379,Z1379⟩,Z2122,Z2899⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,Z1534,Z2337,Z3308⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3522,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,Z2472⟩,⟨⟨Z421,Z3696,Z421,Z421⟩,⟨(R u57 Z1234 57),(R Z4072 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u70 Z1950 70),(R u125 Z2734 125)⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,⟨(R (R Z1427 u76 76) u84 84),(R Z4143 u56 56),(R (R Z1427 u76 76) u84 84),(R (R Z1427 u76 76) u84 84)⟩,(R (R Z2168 u105 105) u122 122),Z3052⟩,⟨⟨(R u1 Z802 1),Z3935,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1582 u127 127),Z2360,Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3577,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1086 70),(R Z4021 u76 76),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1794 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R Z468 u76 76),Z3737,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1306,(R (R Z4090 u32 32) u100 100),Z1306,Z1306⟩,(R u71 Z1993 71),Z2790⟩,⟨⟨(R u70 Z664 70),Z3879,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1475 u89 89),(R Z4163 u56 56),(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R Z2221 u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨Z860,(R Z3953 u32 32),Z860,Z860⟩,Z1627,Z2382,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3441,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,Z3973,Z919,Z919⟩,(R u1 Z1659 1),Z2419⟩,⟨⟨(R u71 Z308 71),Z3620,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1129 7),(R Z4042 u84 84),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1886,(R Z2593 u122 122)⟩,⟨⟨(R Z524 u76 76),Z3776,(R Z524 u76 76),(R Z524 u76 76)⟩,⟨Z1353,(R Z4111 u100 100),Z1353,Z1353⟩,(R Z2063 u100 100),(R Z2853 u127 127)⟩,⟨⟨(R u7 Z706 7),Z3907,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,(R u125 Z2312 125),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3501,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z977 u52 52),(R Z3991 u100 100),(R Z977 u52 52),(R Z977 u52 52)⟩,Z1716,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u1 Z370 1),Z3660,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1198,(R Z4059 u56 56),Z1198,Z1198⟩,(R u6 Z1923 6),(R Z2643 u113 113)⟩,⟨⟨Z590,Z3818,Z590,Z590⟩,⟨Z1389,Z4129,Z1389,Z1389⟩,(R (R Z2138 u44 44) u58 58),Z2903⟩,⟨⟨(R Z763 u32 32),Z3923,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u63 Z1549 63),Z2342,(R Z3312 u127 127)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3547,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1056 u69 69),(R Z4007 u56 56),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1751,Z2476⟩,⟨⟨Z433,Z3710,Z433,Z433⟩,⟨Z1272,(R Z4077 u32 32),Z1272,Z1272⟩,(R u7 Z1962 7),Z2770⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,⟨Z1434,(R Z4148 u53 53),Z1434,Z1434⟩,(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z811 1),Z3941,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1586 u127 127),Z2367,Z3337⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3582,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1095 70),(R Z4025 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1803,Z2547⟩,⟨⟨Z477,Z3746,Z477,Z477⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4094 u32 32),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u71 Z2000 71),Z2794⟩,⟨⟨(R u70 Z673 70),Z3883,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2255,(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨Z876,Z3957,Z876,Z876⟩,Z1632,(R u63 Z2388 63),Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z939,(R Z3979 u76 76),Z939,Z939⟩,(R (R Z1687 u105 105) u113 113),(R Z2432 u127 127)⟩,⟨⟨(R u71 Z312 71),Z3639,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1144 71),(R Z4046 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1901 u69 69),Z2610⟩,⟨⟨Z530,Z3783,Z530,Z530⟩,⟨(R (R Z1370 u89 89) u123 123),Z4116,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u57 Z2074 57),Z2887⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2329,(R u63 (R (R Z3237 u59 59) u61 61) 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3509,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3995,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1725,Z2464⟩,⟨⟨(R u1 Z379 1),Z3666,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1214 u84 84),(R Z4064 u32 32),(R Z1214 u84 84),(R Z1214 u84 84)⟩,(R u70 Z1935 70),Z2675⟩,⟨⟨(R Z602 u5 5),Z3825,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1400 u32 32),Z4134,(R Z1400 u32 32),(R Z1400 u32 32)⟩,(R (R Z2143 u44 44) u58 58),Z2908⟩,⟨⟨Z781,Z3927,Z781,Z781⟩,(R Z1555 u32 32),Z2348,Z3318⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3564,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1067 6),Z4011,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1763,Z2483⟩,⟨⟨Z442,Z3716,Z442,Z442⟩,⟨Z1283,Z4081,Z1283,Z1283⟩,(R u7 Z1971 7),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1445,(R Z4153 u53 53),Z1445,Z1445⟩,(R Z2196 u59 59),Z3097⟩,⟨⟨(R u65 Z830 65),(R Z3945 u84 84),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1617,Z2372,Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3593,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1102 70),(R Z4029 u76 76),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1821 u44 44),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z484,Z3754,Z484,Z484⟩,⟨(R Z1321 u122 122),(R (R Z4098 u32 32) u56 56),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,Z2804⟩,⟨⟨(R u70 Z679 70),Z3895,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,(R (R Z2274 u76 76) u100 100),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z892 u84 84),Z3961,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1637,(R u63 Z2394 63),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3475,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z950,Z3983,Z950,Z950⟩,Z1696,Z2437⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3645,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1152 71),(R Z4051 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z539,Z3789,Z539,Z539⟩,⟨(R (R Z1374 u89 89) u123 123),Z4120,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u57 Z2081 57),Z2895⟩,⟨⟨(R u71 Z729 71),(R Z3915 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2333,Z3304⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1037,Z3999,Z1037,Z1037⟩,(R Z1742 u100 100),Z2468⟩,⟨⟨(R u65 Z396 65),Z3689,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u57 Z1226 57),Z4068,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨Z610,Z3837,Z610,Z610⟩,⟨Z1414,Z4138,Z1414,Z1414⟩,Z2161,(R u57 Z2926 57)⟩,⟨⟨(R Z791 u76 76),(R Z3931 u56 56),(R Z791 u76 76),(R Z791 u76 76)⟩,Z1565,Z2356,Z3322⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3570,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),(R Z4017 u76 76),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1783,Z2487⟩,⟨⟨Z453,Z3722,Z453,Z453⟩,⟨(R Z1292 u58 58),(R Z4085 u53 53),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1978 7),Z2783⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1454 u61 61),(R (R Z4158 u53 53) u56 56),(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2214,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z849,Z3949,Z849,Z849⟩,Z1621,Z2378,Z3378⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3599,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u7 Z1113 7),(R Z4034 u84 84),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R Z1825 u44 44) u52 52),Z2579⟩,⟨⟨Z496,Z3759,Z496,Z496⟩,⟨Z1334,(R Z4103 u100 100),Z1334,Z1334⟩,(R Z2034 u56 56),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨(R u7 Z691 7),Z3899,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2283,(R u125 Z3186 125)⟩,⟨⟨Z898,Z3965,Z898,Z898⟩,(R u1 Z1644 1),(R u63 Z2399 63),Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3436,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z907,(R Z3970 u53 53),Z907,Z907⟩,(R u1 Z1655 1),Z2412⟩,⟨⟨(R u71 Z301 71),Z3609,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1124 7),(R Z4039 u84 84),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z519,Z3769,Z519,Z519⟩,⟨(R Z1346 u59 59),(R (R Z4108 u53 53) u100 100),(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z2051,Z2839⟩,⟨⟨(R u7 Z701 7),(R Z3904 u76 76),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,(R Z2301 u61 61),Z3204⟩⟩,⟨⟨⟨Z35,Z3495,Z35,Z35⟩,⟨(R Z974 u52 52),Z3988,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1707,(R Z2457 u44 44)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3654,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,(R u6 Z1918 6),Z2639⟩,⟨⟨(R Z552 u44 44),Z3813,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1383,Z4126,Z1383,Z1383⟩,Z2124,Z2900⟩,⟨⟨Z746,Z3920,Z746,Z746⟩,Z1545,Z2339,Z3309⟩⟩,⟨⟨⟨Z161,Z3524,Z161,Z161⟩,⟨(R Z1053 u69 69),Z4004,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1747,Z2473⟩,⟨⟨Z424,Z3703,Z424,Z424⟩,⟨(R u57 Z1235 57),(R Z4073 u56 56),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u70 Z1951 70),(R u125 Z2735 125)⟩,⟨⟨(R Z627 u69 69),Z3858,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1428,Z4144,Z1428,Z1428⟩,(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3936,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1583 u127 127),Z2361,Z3331⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3578,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1089 70),(R Z4022 u76 76),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1795 u100 100),(R u57 Z2503 57)⟩,⟨⟨(R Z469 u76 76),Z3739,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1307,(R Z4091 u32 32),Z1307,Z1307⟩,(R u71 Z1994 71),Z2791⟩,⟨⟨(R u70 Z667 70),Z3880,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1481,Z4165,Z1481,Z1481⟩,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨Z863,(R Z3954 u32 32),Z863,Z863⟩,Z1628,Z2383,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z924,Z3974,Z924,Z924⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R u71 Z309 71),Z3632,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1130 7),(R (R Z4043 u53 53) u84 84),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1889,Z2594⟩,⟨⟨(R Z525 u76 76),Z3778,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨Z1354,Z4113,Z1354,Z1354⟩,(R u57 Z2067 57),(R Z2854 u127 127)⟩,⟨⟨(R u71 Z714 71),Z3908,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,(R u125 Z2318 125),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3503,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1004,(R Z3992 u100 100),Z1004,Z1004⟩,Z1717,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u1 Z373 1),Z3661,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1204,Z4060,Z1204,Z1204⟩,(R u6 Z1924 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z596,Z3820,Z596,Z596⟩,⟨Z1390,Z4130,Z1390,Z1390⟩,(R (R Z2140 u44 44) u58 58),Z2904⟩,⟨⟨Z768,Z3924,Z768,Z768⟩,(R u63 Z1550 63),Z2343,(R Z3313 u127 127)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3548,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,(R Z4008 u56 56),Z1057,Z1057⟩,Z1752,Z2478⟩,⟨⟨Z434,Z3712,Z434,Z434⟩,⟨Z1274,(R Z4078 u100 100),Z1274,Z1274⟩,(R u7 Z1965 7),Z2771⟩,⟨⟨(R u6 Z635 6),Z3862,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1436,(R Z4149 u56 56),Z1436,Z1436⟩,(R (R Z2193 u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z814,Z3942,Z814,Z814⟩,Z1614,Z2368,Z3339⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3583,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1097 70),(R Z4026 u76 76),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1806,Z2548⟩,⟨⟨Z478,Z3747,Z478,Z478⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4095 u32 32),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u71 Z2002 71),Z2796⟩,⟨⟨(R u70 Z674 70),Z3884,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2261,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z878,Z3958,Z878,Z878⟩,Z1634,(R u63 Z2390 63),Z3410⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R Z3980 u76 76),Z942,Z942⟩,Z1693,(R Z2433 u127 127)⟩,⟨⟨(R u71 Z313 71),Z3641,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1146 71),Z4048,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1902 u69 69),Z2613⟩,⟨⟨Z532,Z3784,Z532,Z532⟩,⟨(R (R Z1371 u89 89) u123 123),Z4117,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u57 Z2076 57),Z2888⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2330,Z3301⟩⟩,⟨⟨⟨Z88,Z3510,Z88,Z88⟩,⟨Z1031,Z3996,Z1031,Z1031⟩,Z1727,Z2465⟩,⟨⟨(R u1 Z383 1),Z3670,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u57 Z1220 57),(R Z4065 u100 100),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1938 70),Z2678⟩,⟨⟨(R Z604 u5 5),Z3830,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1402,(R Z4135 u53 53),Z1402,Z1402⟩,Z2154,Z2909⟩,⟨⟨(R Z786 u76 76),Z3928,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1561,Z2351,Z3319⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3566,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R u6 Z1069 6),Z4012,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1768,Z2484⟩,⟨⟨Z443,Z3718,Z443,Z443⟩,⟨Z1286,Z4082,Z1286,Z1286⟩,(R u7 Z1974 7),Z2780⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1450 u61 61),(R Z4154 u56 56),(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2201,Z3098⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3946 u84 84),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1618,Z2374,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3595,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1103 70),(R Z4030 u76 76),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1822 u52 52),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z490,Z3756,Z490,Z490⟩,⟨Z1322,(R Z4099 u32 32),Z1322,Z1322⟩,Z2011,Z2806⟩,⟨⟨Z682,Z3896,Z682,Z682⟩,(R Z1502 u32 32),(R (R Z2275 u76 76) u100 100),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z894 u84 84),Z3962,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1638,Z2395,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3477,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z3984,Z954,Z954⟩,Z1698,Z2439⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3647,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z548,Z3791,Z548,Z548⟩,⟨Z1375,Z4121,Z1375,Z1375⟩,(R u57 Z2083 57),Z2896⟩,⟨⟨(R u71 Z730 71),(R Z3916 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,Z2334,Z3305⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3517,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4000,Z1041,Z1041⟩,(R Z1743 u100 100),Z2469⟩,⟨⟨(R u65 Z399 65),Z3690,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u57 Z1229 57),Z4069,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u70 Z1946 70),(R (R Z2697 u84 84) u100 100)⟩,⟨⟨Z612,Z3839,Z612,Z612⟩,⟨(R (R Z1422 u76 76) u84 84),Z4140,(R (R Z1422 u76 76) u84 84),(R (R Z1422 u76 76) u84 84)⟩,(R (R Z2164 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨Z792,(R Z3932 u56 56),Z792,Z792⟩,Z1566,Z2357,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3572,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),(R Z4018 u76 76),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z454,Z3724,Z454,Z454⟩,⟨(R Z1293 u58 58),(R Z4086 u56 56),(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1979,Z2784⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u125 Z1458 125),(R Z4159 u53 53),(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R (R Z2217 u105 105) u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z854,Z3950,Z854,Z854⟩,Z1624,Z2379,Z3380⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3602,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1116 7),(R (R Z4035 u32 32) u84 84),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1852,Z2580⟩,⟨⟨Z500,Z3760,Z500,Z500⟩,⟨Z1336,(R Z4104 u100 100),Z1336,Z1336⟩,(R Z2035 u56 56),Z2833⟩,⟨⟨(R u7 Z694 7),Z3900,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1510,Z2289,(R u125 Z3187 125)⟩,⟨⟨Z900,Z3966,Z900,Z900⟩,(R u1 Z1647 1),(R u63 Z2401 63),Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
