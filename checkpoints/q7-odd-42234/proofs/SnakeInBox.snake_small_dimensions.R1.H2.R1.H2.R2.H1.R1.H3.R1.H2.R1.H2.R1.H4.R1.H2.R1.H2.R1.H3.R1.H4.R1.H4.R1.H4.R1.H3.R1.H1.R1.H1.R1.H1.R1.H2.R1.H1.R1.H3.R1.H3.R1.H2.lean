import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2444456 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (lf 10994520702001000833058) (lf 14832771277) (lf 69826438324271)) (node (node (lf 647215) (lf 16107217008) (lf 647215) (lf 647215)) (lf 33538661720085) (lf 14899937430) (lf 14093884496544365527102)) (node (node (lf 10330428900450345598996) (lf 17046839422) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33539064504365) (lf 121510733455565) (lf 3408153)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (lf 1153024871049330848) (lf 9445746397716005191888) (lf 3227973))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 12685025453) (lf 16040730831) (lf 1153054011731804336)) (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 104465954029718) (lf 123709622493337) (lf 17249067233)) (node (node (lf 10404224882845128286226) (lf 109962437656616) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139100906021021) (lf 9298154428528259072156) (lf 3424547)) (node (node (lf 2885984291) (lf 16912449638) (lf 2885984291) (lf 2885984291)) (lf 954875284611965060) (lf 1612349146650951718) (lf 3342667))) (node (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12819243183) (lf 123709085573325) (lf 140754200363192)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 16711622825) (lf 104576584825608357357895706) (lf 3227907)) (node (node (lf 4093911069) (lf 12080463924) (lf 4093911069) (lf 4093911069)) (lf 17114325179) (lf 17114603743) (lf 3522857)) (node (lf 56628003266595) (lf 99135754491495030974873608) (lf 16712016073) (lf 3490133))) (node (node (node (lf 1286289) (lf 12080685108) (lf 1286289) (lf 1286289)) (lf 16174686383) (lf 1744981) (lf 1711436586065559612)) (node (node (lf 7822122132367603810436) (lf 14228267092) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 34638576050203) (lf 51133398294557) (lf 3244301)) (node (node (lf 2214846491) (lf 119860189937736) (lf 2214846491) (lf 2214846491)) (lf 12819308721) (lf 53332555735073) (lf 3211577)) (node (lf 89464347826477860678582308) (lf 58829979607107) (lf 8389533773) (lf 3440993)))) (node (node (node (node (lf 286727) (lf 3441009) (lf 286727) (lf 286727)) (lf 12483674283) (lf 5436465227) (lf 140203907735759)) (node (node (lf 1695889) (lf 16912523388) (lf 1695889) (lf 1695889)) (lf 11363446580124630417428) (lf 15101272277) (lf 140754603065534)) (node (node (lf 119307817394327) (lf 109961363914776) (lf 119307817394327) (lf 119307817394327)) (lf 68723570860061) (lf 139103053766813) (lf 3522841)) (node (node (lf 53328528793625) (lf 136354072559706) (lf 53328528793625) (lf 53328528793625)) (lf 5570617411) (lf 9445746397715736690848) (lf 3211591))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (lf 3288719403) (lf 14966972615) (lf 1153054011328954544)) (node (node (lf 1712273) (lf 14228185172) (lf 1712273) (lf 1712273)) (lf 66524279119913) (lf 123709622395033) (lf 141304224686305)) (node (node (lf 120409073885339) (lf 11275124776) (lf 120409073885339) (lf 120409073885339)) (lf 16980091053) (lf 69825498701915) (lf 3227941)) (node (node (lf 29139809902627) (lf 16912449642) (lf 29139809902627) (lf 29139809902627)) (lf 56630151028807) (lf 62129454243881) (lf 3211601))) (node (node (node (lf 6198790635083801870468) (lf 57349) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226791) (lf 132506252353743) (lf 8523849851)) (node (node (lf 29139004497941) (lf 17046757502) (lf 29139004497941) (lf 29139004497941)) (lf 16711622837) (lf 122060556427466) (lf 3326211)) (node (node (lf 85837127663781805736280084) (lf 139650057355316) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114325167) (lf 14967070927) (lf 3260715)) (node (lf 11745435815) (lf 128106595147973) (lf 132506789159081) (lf 3440987))) (node (node (node (lf 1417373) (lf 13422862408) (lf 1417373) (lf 1417373)) (lf 16174686377) (lf 12544200348022960848916) (lf 140754468700348)) (node (node (lf 10268893331) (lf 15033573472) (lf 10268893331) (lf 10268893331)) (lf 94905178124558541550665754) (lf 68725987057749) (lf 3162383)) (node (node (lf 2080595991) (lf 131954818023496) (lf 2080595991) (lf 2080595991)) (lf 17248542897) (lf 12986944728738600452128) (lf 3440955)) (node (lf 128104984289447) (lf 13826097355) (lf 1957999) (lf 3359079)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (lf 368683) (lf 5302214727) (lf 139654017433774)) (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 103366442524820) (lf 15101272265) (lf 141304359002361)) (node (node (lf 7969822186296669536392) (lf 10201382936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685107381) (lf 139103322218701) (lf 3277083)) (node (node (lf 10805829785) (lf 15033253984) (lf 10805829785) (lf 10805829785)) (lf 46734143692867) (lf 1613989) (lf 3408201))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 3154468903) (lf 53331750412361) (lf 203417839091762)) (node (node (lf 5570207763) (lf 15033491552) (lf 5570207763) (lf 5570207763)) (lf 1515701) (lf 52233044189211) (lf 17249018097)) (node (node (lf 837756402579759250) (lf 138549740404776) (lf 837756402579759250) (lf 837756402579759250)) (lf 9298010295745849426076) (lf 69825364451407) (lf 3227943)) (node (node (lf 99517413531813) (lf 139654083887216) (lf 99517413531813) (lf 99517413531813)) (lf 113263121064070) (lf 66528037642313) (lf 3195219))) (node (node (node (lf 368657) (lf 1187845) (lf 368657) (lf 368657)) (lf 1450033) (lf 132506252353737) (lf 8523833451)) (node (node (lf 83417800140907063963435012) (lf 11275477032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711622825) (lf 122060489179290) (lf 3482023)) (node (node (lf 14832345243) (lf 123157785346106) (lf 14832345243) (lf 14832345243)) (lf 17114325179) (lf 140202699612319) (lf 3309873)) (node (lf 31338833174565) (lf 7969930299079227113608) (lf 7449960491) (lf 3342685))) (node (node (node (lf 253969) (lf 14630821978) (lf 253969) (lf 253969)) (lf 3557187603) (lf 121510330671253) (lf 2089087)) (node (node (lf 1253527) (lf 1187946) (lf 1253527) (lf 1253527)) (lf 103916399583387) (lf 68725718556749) (lf 3293455)) (node (node (lf 6375596055) (lf 119860995244116) (lf 6375596055) (lf 6375596055)) (lf 17248526521) (lf 123710025212113) (lf 3162431)) (node (lf 8560081976655523119240) (lf 630859) (lf 62129856897103) (lf 3506535)))) (node (node (node (node (lf 9798992004) (lf 3252619) (lf 9798992004) (lf 9798992004)) (lf 499757) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 12819161239) (lf 14564270233) (lf 141304358969585)) (node (node (lf 32437673631771) (lf 138548666662936) (lf 32437673631771) (lf 32437673631771)) (lf 103916399665325) (lf 9298167940976811344076) (lf 3211553)) (node (node (lf 15100813469) (lf 139653010145376) (lf 15100813469) (lf 15100813469)) (lf 11953868503918561476612) (lf 1612349146718330950) (lf 3539273))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 62128917192781) (lf 25233924152)) (node (node (lf 10134659219) (lf 1106026) (lf 10134659219) (lf 10134659219)) (lf 1515689) (lf 52232909905947) (lf 3162371)) (node (node (lf 1946378261) (lf 116560312827956) (lf 1946378261) (lf 1946378261)) (lf 1432179320012783646) (lf 15101321435) (lf 3408169)) (node (lf 810742502202318980) (lf 57729796874309) (lf 13282196226605860044872) (lf 3375445))) (node (node (node (lf 630789) (lf 10201636888) (lf 630789) (lf 630789)) (lf 11216124826914795126800) (lf 5704933395) (lf 8255266875)) (node (node (lf 117110136283283) (lf 12483436602) (lf 117110136283283) (lf 117110136283283)) (lf 34638710399019) (lf 68725987057755) (lf 3178761)) (node (node (lf 12684861589) (lf 136351925076026) (lf 12684861589) (lf 12684861589)) (lf 17114325151) (lf 1843297) (lf 3473717)) (node (lf 31339370061861) (lf 8560262142083443753096) (lf 7584178253) (lf 3318163))) (node (node (node (lf 385031) (lf 1089638) (lf 385031) (lf 385031)) (lf 33538930286643) (lf 120960574849172) (lf 1720444884832075838)) (node (node (lf 31338296188951) (lf 16644186232) (lf 31338296188951) (lf 31338296188951)) (lf 855787295844155546) (lf 123709890978005) (lf 3162391)) (node (node (lf 10671579287) (lf 131955623329876) (lf 10671579287) (lf 10671579287)) (lf 1153025970829459632) (lf 123710025113761) (lf 3350935)) (node (lf 32438613270563) (lf 630853) (lf 69826438324327) (lf 3441003))))) (node (node (node (node (node (lf 286725) (lf 3309935) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 14832738501) (lf 69826438291535)) (node (node (lf 9961593105864873607174) (lf 16643981317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93089501971846011145191444) (lf 14497136790) (lf 141304358887647)) (node (node (lf 10330428896601853558792) (lf 92369177608216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 33539064504349) (lf 139103053766869) (lf 3424537)) (node (node (lf 8191210140627843104918) (lf 14630568026) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4765294659) (lf 8302034753247350751392) (lf 3293509))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (lf 12684992677) (lf 13893198023) (lf 1085498367650955440)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 12752044182) (lf 136903762026697) (lf 141304224751857)) (node (node (lf 10404368998033204142098) (lf 116559507521576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12685058221) (lf 9298167940976408625308) (lf 3457315)) (node (node (lf 2886000675) (lf 17046683750) (lf 2886000675) (lf 2886000675)) (lf 1630279) (lf 1908841) (lf 3359055))) (node (node (node (lf 79791760533807327459983364) (lf 3473791) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040468655) (lf 132505178595533) (lf 140754200232120)) (node (node (lf 29138736029715) (lf 16912449543) (lf 29138736029715) (lf 29138736029715)) (lf 16711622809) (lf 104576584825607806998102042) (lf 3252619)) (node (node (lf 6241394717) (lf 131953475846196) (lf 6241394717) (lf 6241394717)) (lf 1564847) (lf 15101321375) (lf 3162411)) (node (lf 10846892702916925472774) (lf 12101532526851584983048) (lf 16712016041) (lf 3539285))) (node (node (node (lf 1417361) (lf 12482723845) (lf 1417361) (lf 1417361)) (lf 11879686313) (lf 51132995625029) (lf 141304224522429)) (node (node (lf 7822230220957683957892) (lf 14630469649) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 32439015923739) (lf 68725718605901) (lf 3260685)) (node (node (lf 2214846487) (lf 123158724870216) (lf 2214846487) (lf 2214846487)) (lf 12819308705) (lf 1585320401457348688) (lf 3277113)) (node (lf 89464347826474012186542088) (lf 12175256455500821782594) (lf 8389533741) (lf 3473761)))) (node (node (node (node (lf 548871) (lf 3457393) (lf 548871) (lf 548871)) (lf 1417261) (lf 5436465223) (lf 140203907735727)) (node (node (lf 1302663) (lf 17046683653) (lf 1302663) (lf 1302663)) (lf 11363464594523139899412) (lf 14564368585) (lf 140754602934462)) (node (node (lf 6789122479188201341064) (lf 116558433779736) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570810925) (lf 123709890928845) (lf 3162395)) (node (node (lf 53328528777241) (lf 138553095848026) (lf 53328528777241) (lf 53328528777241)) (lf 5570650179) (lf 9445746396616225063072) (lf 3227975))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 16040714439) (lf 1007699)) (node (node (lf 1204243) (lf 14630469639) (lf 1204243) (lf 1204243)) (lf 66524279119897) (lf 136903761928345) (lf 17249050865)) (node (node (lf 120407194820755) (lf 11275157544) (lf 120407194820755) (lf 120407194820755)) (lf 16980091037) (lf 53332690034719) (lf 3309861)) (node (node (lf 29140078370853) (lf 17046683754) (lf 29140078370853) (lf 29140078370853)) (lf 12027628456416746422278) (lf 66527500755017) (lf 3293521))) (node (node (node (lf 7379382255801213173892) (lf 1105925) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040452263) (lf 123709085556937) (lf 8389615723)) (node (node (lf 46731190542357) (lf 10200743953) (lf 46731190542357) (lf 46731190542357)) (lf 136901614280873) (lf 122060556427418) (lf 3350935)) (node (node (lf 10805813403) (lf 109963645616186) (lf 10805813403) (lf 10805813403)) (lf 17114325151) (lf 17114587355) (lf 3309867)) (node (lf 95668787273862) (lf 119311039013063) (lf 136904835670185) (lf 3490139))) (node (node (node (lf 1679517) (lf 14227767301) (lf 1679517) (lf 1679517)) (lf 8855234388183685070992) (lf 1531274456545771540) (lf 140754468700348)) (node (node (lf 10268893331) (lf 835601) (lf 10268893331) (lf 10268893331)) (lf 94905178124558541550600218) (lf 53332555767837) (lf 3211535)) (node (node (lf 4228112411) (lf 136352864600136) (lf 4228112411) (lf 4228112411)) (lf 17248542881) (lf 1585320401457250336) (lf 3506491)) (node (lf 128105521160359) (lf 1679437) (lf 62129856929895) (lf 3408231)))) (node (node (node (node (lf 9518817198302440767492) (lf 3391859) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 401453) (lf 7449731147) (lf 1974385)) (node (node (lf 1695903) (lf 1187975) (lf 1695903) (lf 1695903)) (lf 101167217803412) (lf 16711950553) (lf 141304359002353)) (node (node (lf 7969822190145161576584) (lf 10201415704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12685107373) (lf 139103322218653) (lf 3440925)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 46734412128323) (lf 15637979301) (lf 3424585))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (lf 4228243499) (lf 62128917192783) (lf 2039929)) (node (node (lf 1812127763) (lf 835591) (lf 1812127763) (lf 1812127763)) (lf 12416622761) (lf 51133398278171) (lf 17249018081)) (node (node (lf 981871590655615122) (lf 139649252048936) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 69825364451359) (lf 3260711)) (node (node (lf 11611218085) (lf 138555109113976) (lf 11611218085) (lf 11611218085)) (lf 1646665) (lf 66528037642281) (lf 3227987))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 62125695688745) (lf 8265082710607389065360) (lf 8523833435)) (node (node (lf 83418980732527781374738436) (lf 12080021521) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16711622809) (lf 1810525) (lf 3514795)) (node (node (lf 10805813397) (lf 12483084346) (lf 10805813397) (lf 10805813397)) (lf 140200551866543) (lf 17114587343) (lf 3375413)) (node (lf 22542605918217) (lf 8560226109437932765320) (lf 7181262891) (lf 3162463))) (node (node (node (lf 385041) (lf 15033171973) (lf 385041) (lf 385041)) (lf 3959840803) (lf 120960776315076) (lf 69827243532351)) (node (node (lf 1237139) (lf 16107044881) (lf 1237139) (lf 1237139)) (lf 105015911211163) (lf 68725718556701) (lf 3326223)) (node (node (lf 6375858207) (lf 123159530176596) (lf 6375858207) (lf 6375858207)) (lf 12685025441) (lf 141302345490653) (lf 3211583)) (node (lf 8560118009301034123400) (lf 5436448837) (lf 62129856897071) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 11879686315) (lf 100949364644900102929465414) (lf 141303419363561)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 12752191654) (lf 16711884953) (lf 17249067257)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3244321)) (node (node (lf 15100813465) (lf 868454) (lf 15100813465) (lf 15100813465)) (lf 13758963909) (lf 1612349146718330918) (lf 3162443))) (node (node (node (lf 1630343) (lf 3359103) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 62128917192777) (lf 206716307046456)) (node (node (lf 10403094675) (lf 16107044871) (lf 10403094675) (lf 10403094675)) (lf 1515673) (lf 50033349713947) (lf 3187075)) (node (node (lf 4093878299) (lf 119858847760436) (lf 4093878299) (lf 4093878299)) (lf 1564859) (lf 123710025195727) (lf 3424553)) (node (lf 1368103) (lf 44535120437257) (lf 16712081641) (lf 3391829))) (node (node (node (lf 368669) (lf 11274616837) (lf 368669) (lf 368669)) (lf 11216124826914660876304) (lf 6107586627) (lf 8255135803)) (node (node (lf 99516339658901) (lf 13422362641) (lf 99516339658901) (lf 99516339658901)) (lf 34638710399003) (lf 53332555816989) (lf 3227913)) (node (node (lf 14832345237) (lf 138550948364346) (lf 14832345237) (lf 14832345237)) (lf 12819341489) (lf 53332690051153) (lf 3506485)) (node (lf 31338833158153) (lf 1663051) (lf 7584178221) (lf 3342687))) (node (node (node (lf 647175) (lf 868357) (lf 647175) (lf 647175)) (lf 31339638579221) (lf 990910679573102740) (lf 1720444884831944766)) (node (node (lf 18143619751945) (lf 16912449553) (lf 18143619751945) (lf 18143619751945)) (lf 103366643761306) (lf 123709890977997) (lf 3211543)) (node (node (lf 12819095707) (lf 136353669906516) (lf 12819095707) (lf 12819095707)) (lf 1153025970829459616) (lf 123709890961617) (lf 3547567)) (node (lf 58827026554915) (lf 761933) (lf 61030076833871) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (lf 102816082665643) (lf 990906280989769924) (lf 69826438291503)) (node (node (lf 1302673) (lf 16644087928) (lf 1302673) (lf 1302673)) (lf 11363464596172608782372) (lf 122060287819926) (lf 140203773386943)) (node (node (lf 10330428900450345598984) (lf 98966247473176) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723570860085) (lf 121510733455517) (lf 3473689)) (node (node (lf 1318945) (lf 14630600794) (lf 1318945) (lf 1318945)) (lf 5033730115) (lf 9445746397716005191840) (lf 3342661))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (lf 846773498580123812) (lf 14966972619) (lf 1153054011731607728)) (node (node (lf 1319057) (lf 13422362631) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 119311307448473) (lf 141304224751841)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 12685058205) (lf 1826911) (lf 3178789)) (node (node (lf 10699336765825203077155) (lf 16107044970) (lf 10699336765825203077155) (lf 10699336765825203077155)) (lf 43435608825923) (lf 66528037642343) (lf 3457359))) (node (node (node (lf 79791760605864921497911300) (lf 3506559) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745452199) (lf 123709085573321) (lf 136904768684216)) (node (node (lf 46730922074131) (lf 16912539772) (lf 46730922074131) (lf 46730922074131)) (lf 12416622761) (lf 122610379350171) (lf 3260675)) (node (node (lf 4093878293) (lf 136351522422836) (lf 4093878293) (lf 4093878293)) (lf 1564831) (lf 140202833862863) (lf 3195179)) (node (lf 10847144904496058220550) (lf 12101532530700077023240) (lf 15638012073) (lf 3359067))) (node (node (node (lf 1679505) (lf 12483338298) (lf 1679505) (lf 1679505)) (lf 132503030833321) (lf 51132995624981) (lf 17181941980)) (node (node (lf 1237015) (lf 14630920282) (lf 1237015) (lf 1237015)) (lf 67623924883483) (lf 68725718605853) (lf 3293453)) (node (node (lf 4228128799) (lf 13422608456) (lf 4228128799) (lf 4228128799)) (lf 17248542905) (lf 12986944728738600452128) (lf 3359035)) (node (lf 89464347826477860678582280) (lf 12175328513094859710530) (lf 1639371844128178220) (lf 3490145)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (lf 3020251173) (lf 6376005711) (lf 131957436039342)) (node (node (lf 1433735) (lf 17046741118) (lf 1433735) (lf 1433735)) (lf 11363464596172608667668) (lf 16711885013) (lf 1153061708313116862)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 139103322218709) (lf 3195163)) (node (node (lf 10625473221738958618640) (lf 139652607492186) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1613893) (lf 1908933) (lf 3342663))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (lf 4228259887) (lf 16040845519) (lf 1007667)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (lf 66524279021593) (lf 9150593986187708924056) (lf 17249050849)) (node (node (lf 120409073901723) (lf 131952670539816) (lf 120409073901723) (lf 120409073901723)) (lf 139100905971885) (lf 69825498701903) (lf 3162407)) (node (node (lf 10773096719422698307588) (lf 136355548954736) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 12027736546106338197510) (lf 66527500754985) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 1089543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040583343) (lf 132505178579145) (lf 8389615707)) (node (node (lf 46732801155093) (lf 10201735192) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280857) (lf 999920078253801626) (lf 3416479)) (node (node (lf 10537361557) (lf 116560715481146) (lf 10537361557) (lf 10537361557)) (lf 12819325103) (lf 14967070879) (lf 3178801)) (node (lf 1384489) (lf 128107668906183) (lf 1117024664621220008) (lf 3178845))) (node (node (node (lf 1679533) (lf 14228168788) (lf 1679533) (lf 1679533)) (lf 3959857203) (lf 1531270608053633044) (lf 16980345020)) (node (node (lf 10671562903) (lf 1187942) (lf 10671562903) (lf 10671562903)) (lf 94905178115550791936065562) (lf 68725987057741) (lf 3244303)) (node (node (lf 6375596059) (lf 138551887888456) (lf 6375596059) (lf 6375596059)) (lf 12685090993) (lf 1585320401323032608) (lf 3522875)) (node (lf 6789194545579406164104) (lf 5436448843) (lf 69826572574827) (lf 3424615)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (lf 4094009381) (lf 6375989319) (lf 7584211025)) (node (node (lf 1695919) (lf 10200743943) (lf 1695919) (lf 1695919)) (lf 103366241058964) (lf 15101272217) (lf 141304359002337)) (node (node (lf 7969822190145161560200) (lf 131951596797976) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107357) (lf 139103053717709) (lf 3522845)) (node (node (lf 15100813471) (lf 136354475212896) (lf 15100813471) (lf 15100813471)) (lf 46734412161093) (lf 15570862244) (lf 3457353))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 53331750395977) (lf 25233924200)) (node (node (lf 5570224147) (lf 1106022) (lf 5570224147) (lf 5570224147)) (lf 12416622745) (lf 51133398212635) (lf 17248952545)) (node (node (lf 1286173) (lf 102266661453876) (lf 1286173) (lf 1286173)) (lf 69823216705583) (lf 12913153249393756454942) (lf 3309863)) (node (node (lf 12148088997) (lf 139654620758136) (lf 12148088997) (lf 12148088997)) (lf 40136939708425) (lf 62129453998121) (lf 3277139))) (node (node (node (lf 237573) (lf 1187973) (lf 237573) (lf 237573)) (lf 62125695672361) (lf 6107603027) (lf 8523833403)) (node (node (lf 99516071190675) (lf 12080783412) (lf 99516071190675) (lf 99516071190675)) (lf 136901614182553) (lf 53332555817045) (lf 3547567)) (node (node (lf 12684894365) (lf 12483117114) (lf 12684894365) (lf 12684894365)) (lf 140200551866527) (lf 17114587295) (lf 3391797)) (node (lf 57727649128487) (lf 8560262138234951729288) (lf 13355992209000575352874) (lf 3211615))) (node (node (node (lf 647185) (lf 15033475168) (lf 647185) (lf 647185)) (lf 3959840787) (lf 120960776315028) (lf 69826438225983)) (node (node (lf 1302679) (lf 16107315312) (lf 1302679) (lf 1302679)) (lf 104466222637226) (lf 105180088500219139439820828) (lf 3227925)) (node (node (lf 10805829787) (lf 14227914836) (lf 10805829787) (lf 10805829787)) (lf 17248526513) (lf 123710025212065) (lf 3277119)) (node (lf 8560118009301034107016) (lf 663629) (lf 69826572574799) (lf 3309929)))) (node (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (lf 11611234469) (lf 14027448519) (lf 132506789224625)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 12752191638) (lf 123709622493385) (lf 141304358904033)) (node (node (lf 50031738740763) (lf 98967321215016) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3277089)) (node (node (lf 8264866511433774596240) (lf 16107044966) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14295834821) (lf 1612345848116068390) (lf 3195211))) (node (node (node (lf 1122313) (lf 3383707) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 101553901283135817486237712) (lf 206716307046456)) (node (node (lf 10403111059) (lf 16107233392) (lf 10403111059) (lf 10403111059)) (lf 2039993) (lf 104576584825608357357961290) (lf 3195139)) (node (node (lf 6241361947) (lf 123157382692916) (lf 6241361947) (lf 6241361947)) (lf 12819325103) (lf 123710025195679) (lf 3457321)) (node (lf 56627600613411) (lf 12101532530700077023300) (lf 16175145161) (lf 3424597))) (node (node (node (lf 630813) (lf 11275378728) (lf 630813) (lf 630813)) (lf 11879702697) (lf 6107586579) (lf 2072701)) (node (node (lf 117110136316053) (lf 13422960712) (lf 117110136316053) (lf 117110136316053)) (lf 33539064422427) (lf 51133398294605) (lf 3178765)) (node (node (lf 14832607389) (lf 139650460008506) (lf 14832607389) (lf 14832607389)) (lf 12819341473) (lf 53332690051105) (lf 3522869)) (node (lf 57728185999397) (lf 58829979623499) (lf 8389484621) (lf 3375457))) (node (node (node (lf 385055) (lf 1089642) (lf 385055) (lf 385055)) (lf 33538661834789) (lf 14967054487) (lf 14093884496544365527102)) (node (node (lf 31338296188949) (lf 16912621692) (lf 31338296188949) (lf 31338296188949)) (lf 104466155389082) (lf 139103322218715) (lf 3227927)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 1153025970829394080) (lf 123709890961569) (lf 3178821)) (node (lf 58827831894059) (lf 13758980293) (lf 61030076833839) (lf 3178861))))) (node (node (node (node (node (lf 155655) (lf 3408241) (lf 155655) (lf 155655)) (lf 11678351531) (lf 1695823) (lf 110620845065368920025317422)) (node (node (lf 1433745) (lf 16912449541) (lf 1433745) (lf 1433745)) (lf 11363464596172608782356) (lf 14899789974) (lf 140754603065566)) (node (node (lf 10330428900450345582600) (lf 102264782405656) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 68723570860077) (lf 139103053766861) (lf 3490073)) (node (node (lf 53328528793629) (lf 131956025983066) (lf 53328528793629) (lf 53328528793629)) (lf 5033746499) (lf 9445746397716005126304) (lf 3162439))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 16040714443) (lf 9445818464106941382832)) (node (node (lf 1450129) (lf 14227767303) (lf 1450129) (lf 1450129)) (lf 31339638497305) (lf 136903762026649) (lf 17249050873)) (node (node (lf 120407060603027) (lf 123156577386536) (lf 120407060603027) (lf 120407060603027)) (lf 16980091061) (lf 53332690034767) (lf 3195173)) (node (node (lf 1351717) (lf 16643981418) (lf 1351717) (lf 1351717)) (lf 56629748359235) (lf 62129454243913) (lf 3178833))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (lf 16040452267) (lf 132505178595529) (lf 1153058409375531192)) (node (node (lf 46732801122323) (lf 17046683655) (lf 46732801122323) (lf 46732801122323)) (lf 12416622745) (lf 121510733373595) (lf 3285391)) (node (node (lf 6241361941) (lf 138550545711156) (lf 6241361941) (lf 6241361941)) (lf 2089151) (lf 140202833862815) (lf 3244331)) (node (lf 10847144907794593103878) (lf 12101532530700077006856) (lf 136905372803241) (lf 3391835))) (node (node (node (lf 1286277) (lf 13422362629) (lf 1286277) (lf 1286277)) (lf 16174686381) (lf 1531274456545771588) (lf 17181941948)) (node (node (lf 1252017190627065862) (lf 15033171985) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 94905178124558541550665770) (lf 53332555767885) (lf 3326221)) (node (node (lf 6375612447) (lf 13422641224) (lf 6375612447) (lf 6375612447)) (lf 12819243169) (lf 1585320401457348640) (lf 3391803)) (node (lf 89464347826477860678565896) (lf 120410416455883) (lf 1639378441197944876) (lf 3514795)))) (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (lf 4094009387) (lf 7449747535) (lf 1144046262788145326)) (node (node (lf 1695879) (lf 139271) (lf 1695879) (lf 1695879)) (lf 103366442524836) (lf 14564368537) (lf 140203706269886)) (node (node (lf 7969822190145161576596) (lf 123155503644696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11658617006051033448476) (lf 123709890928797) (lf 3244315)) (node (node (lf 10625756950164884652048) (lf 15033221216) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 42336097181763) (lf 1908901) (lf 3375433))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (lf 7449485359) (lf 1712209) (lf 679987)) (node (node (lf 3422724115) (lf 15033171975) (lf 3422724115) (lf 3422724115)) (lf 1405189058262794264) (lf 1794139) (lf 141303956250849)) (node (node (lf 120409073868947) (lf 136350717116456) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971869) (lf 69825498701855) (lf 3211559)) (node (node (lf 10773132750418740527108) (lf 138554572243056) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13893181639) (lf 57731273269289) (lf 3162451))) (node (node (node (lf 237585) (lf 139269) (lf 237585) (lf 237585)) (lf 8781505959783715651750) (lf 132506252353741) (lf 8389615675)) (node (node (lf 46732801187861) (lf 11274616849) (lf 46732801187861) (lf 46732801187861)) (lf 12416524441) (lf 120960977551514) (lf 3449251)) (node (node (lf 12684861595) (lf 119859250413626) (lf 12684861595) (lf 12684861595)) (lf 12819325087) (lf 140202699612367) (lf 3211569)) (node (lf 26940786663461) (lf 119311039013061) (lf 7449960523) (lf 3277149))) (node (node (node (lf 918828892453732484) (lf 14630469637) (lf 918828892453732484) (lf 918828892453732484)) (lf 3557187619) (lf 1531274456545656852) (lf 140754468700348)) (node (node (lf 10671562903) (lf 868369) (lf 10671562903) (lf 10671562903)) (lf 94905178124557991190806554) (lf 68725987057693) (lf 3260687)) (node (node (lf 4228112407) (lf 139651399532616) (lf 4228112407) (lf 4228112407)) (lf 12685090977) (lf 123710025212121) (lf 3277117)) (node (lf 8560118009301034123428) (lf 5167996997) (lf 69826572574823) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 368677) (lf 7449731143) (lf 7584210993)) (node (node (lf 927837191354318982) (lf 10201653272) (lf 927837191354318982) (lf 927837191354318982)) (lf 12416508055) (lf 16711885001) (lf 17249067261)) (node (node (lf 1269787) (lf 136349643374616) (lf 1269787) (lf 1269787)) (lf 16980091067) (lf 139103053717661) (lf 3178785)) (node (node (lf 10805813401) (lf 138553498501216) (lf 10805813401) (lf 10805813401)) (lf 11953832472922519257092) (lf 61029942616103) (lf 3490121))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 62127843418185) (lf 206716307046456)) (node (node (lf 5570256915) (lf 868359) (lf 5570256915) (lf 5570256915)) (lf 16711622837) (lf 52232909905995) (lf 9482770506747171700960)) (node (node (lf 2214830107) (lf 109963242962996) (lf 2214830107) (lf 2214830107)) (lf 69823216705567) (lf 12913288357382577569822) (lf 3375401)) (node (node (lf 12148121765) (lf 139654889193596) (lf 12148121765) (lf 12148121765)) (lf 44535120453641) (lf 66527500509225) (lf 3342675))) (node (node (node (lf 368645) (lf 10200743941) (lf 368645) (lf 368645)) (lf 11215841098488869093392) (lf 5704933443) (lf 8255266907)) (node (node (lf 117108257235091) (lf 12482723857) (lf 117108257235091) (lf 117108257235091)) (lf 1531963) (lf 53332555817037) (lf 3383707)) (node (node (lf 14832378013) (lf 131953878499386) (lf 14832378013) (lf 14832378013)) (lf 17114325167) (lf 9371954918371161129118) (lf 3424565)) (node (lf 31338833174537) (lf 8560262142083443769480) (lf 8389533803) (lf 3277151))) (node (node (node (lf 253959) (lf 835589) (lf 253959) (lf 253959)) (lf 1482805) (lf 118761551593620) (lf 1720444884832075870)) (node (node (lf 1253401) (lf 16643981329) (lf 1253401) (lf 1253401)) (lf 104466222637210) (lf 105181121517887267174711324) (lf 3277077)) (node (node (lf 10805829783) (lf 14227947604) (lf 10805829783) (lf 10805829783)) (lf 855787295642878112) (lf 141302345490641) (lf 3309887)) (node (lf 1400875) (lf 6241755205) (lf 69826572574767) (lf 3391851)))) (node (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (lf 12684992683) (lf 14966989007) (lf 1153054011731804368)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 12349390998) (lf 136904298930389) (lf 17249067249)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 139100906021037) (lf 9298167940976811278492) (lf 3359011)) (node (node (lf 2617548835) (lf 16643981414) (lf 2617548835) (lf 2617548835)) (lf 14295867589) (lf 13208364209916567142438) (lf 3260747))) (node (node (node (lf 40134926082057) (lf 3408255) (lf 40134926082057) (lf 40134926082057)) (lf 11879702695) (lf 101553901350691461298487312) (lf 140754200363224)) (node (node (lf 84672462880915) (lf 16643981319) (lf 84672462880915) (lf 84672462880915)) (lf 12416524441) (lf 104576584825608357357961242) (lf 3219847)) (node (node (lf 2214830101) (lf 12080431156) (lf 2214830101) (lf 2214830101)) (lf 12819325087) (lf 15101321423) (lf 3506473)) (node (lf 56628003282983) (lf 12101424440460528091144) (lf 16175145129) (lf 3473749))) (node (node (node (lf 9887797121271134814212) (lf 12080021509) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 132503030849705) (lf 12470404363979179180050) (lf 8389369917)) (node (node (lf 6641530511650192507012) (lf 14227767313) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 34638576115739) (lf 68725718605909) (lf 3195149)) (node (node (lf 1302559) (lf 116561655005256) (lf 1302559) (lf 1302559)) (lf 17248542909) (lf 53332689952801) (lf 3178809)) (node (lf 89462576903014139050622984) (lf 58829979639883) (lf 8389484589) (lf 3408225))) (node (node (node (lf 647199) (lf 16107044869) (lf 647199) (lf 647199)) (lf 33538661834773) (lf 14899937478) (lf 1720444884026638398)) (node (node (lf 10330320810210796666888) (lf 17046683665) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1548349) (lf 123709890977949) (lf 3277079)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (lf 1153025970560958624) (lf 123709890896033) (lf 3195205)) (node (lf 58827831861283) (lf 14832738507) (lf 69826438324303) (lf 3309933))))))
set_option maxRecDepth 524288 in
private def p2444456 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14a4504885f04da0a243a987550dae1b3441d87390d02077c2f7860504b128264258a0914c609240e54a3d891a190a263c021003e007424984c710be09b414487530eaa1b5c366883b0e7229a44ee81e2898f008400e82b70c8a190c2d18a6903c6131c41d4a29857a28f20f4c4931451075643b8055109e008400f884903d2222c0c7852914d6217c13682890ea61b5c41d86810c060752535c8511096213c4248a0914c607241a28097080e020c302868110761b5c3dc8a1110d627ec246842909052846011801f142129a635786790bde21fa0f4c2c1030a1a6c1a382a106fe07a43204a6785921902399c00301f205a407280011092039c37e86c30dda1ccc43b4a658a5219ea531c2b1053929862448a298a821202399c7331452216a399c2b90e66297e4458a3d868e0a72514c5ad0ecb008400e879703c51d76514873c8e67213c424863910361b5c41d867b0cf210640ea46c784d20e02234c6a70ccd07563028082838b1b543ae400383aa216c0dd80f902d2039402a80030002212423485a301ce1bec37f8a4f0d7e1b1c42f870d0e66048409181c3038a09b432d8231147a220c3b28a0294bb09a40f94a5b94aa1eea51ec5a30376008400f85a510fe09a451e885f14b30a2452bc75514ab1b34529c81d0c712946194806e88d3075442d81bb01f205a40728055109e000c000884901ce1be437d86ff0d761afc36387170e1a1ccc09081230386196c11b8a4f10be09b452888830582280c15087530eb61b5c369883b0f82063c1a384690cf6222a528c021003e18ec40e88310eaa0a22527c2b3053d293636987c094971a9c3214a278d361a9c5134a498512291e3e087e70eb529163c88a4390621eea520c655111528fe1ce8594947b0b140da81ee947719e451cc81b146f20f441d4a35836a0a3a519c59913fa206a518c54b090d28be26c8660945b0ea42cc4a2b8f2a28a64068822944f222c32488868ecb1d4c36b87651412217c13682bd05420ccc32082e70d4e0c144434a0b8cf21cc641d86d7103618e216ec8190e61075616e85a303aa06ec07c816901ca015442780011092288444180e714121bec37e885f0d7e1b0c38686ed0242048c1368a030cb61d4c36b87651416020c11b82e7060a221c512c6a714470af43204a0b837628845058882944316b443b4a1f9406217a50dc2e7142f1b5c3b24a0b880e12d6428884b057a0a841a28343012d0b760ea81bb01f205a4072805500420074000884901ce1be437d86fd0d761afc361870d0dda0484091865b096a220c504885f14061d54366873905ba079a501c26d1403008400f828893e30af432142dd8376282442f826d109e2124115808313e2285c36b82dd06660af415049f184a2061417f8305110e0af4353838085bb09440c2876510760b9c17f82bd05ba0e0225ac84f004200744248877037e020c25a81e70f2f27c439e44b58e9a1c5c31e881b103e208c36b86cf0da21e8c3f087951406219c02b8055109e063c12c85270be210cc2b184b509aa106c43583a3141d165e2de82e5873a0f62171c2c90512217a16ec69b0d62222c43f85f50cf10a0e369879683ab06ec07c816901ca008400f823114020b8417182dd05ca075450d8a0b0b4616a42d785970b5a21fc43388831412217c14187530dae20ec24b86790c7e1a644454a0b82d2280416e82e301f203945054a1d8a1a199250dc1690462000c0008849038e1ccc36386ff01cd282e010801f003a079c39c873d0d9a1b443aa8823141528661648a138d6219023c5c8190f1507560b4823114020b9416e82e305c203e40ea8a12942f008400f87531036282e1418a0b10bd28361588a0c942708c40dd80e500ae213c010801f0006000442480e70df61bf437f86bf0d861b1c3a286ed0e66080c04181c7080e17ec50988831412217c14187530eaa1b5c36687e90f22285c5018866942f125c2418a1587461662509c851109618f440d82a30dae20ec33c888b06b20d5c04b4a1188aa11b2507c48b090527c636888230c7512e64f8875488d3008c00f85250aba12e44fd846910d5280e011801d1405283619383809417282431e888294130adc14f4a078d2e2816193866694070f0c20583c69403015c02a80030002048410087110e9320043a449ff84da0c1414249fd907a1fa24fdc48d090127e61c283ef07c60e5c4fbc79b10521df2179c9910c96265c328899905e622c634b86648aa317ac4c744c7907a1cda179c9910c96265c32b89810a0e23a443a850900de0c7c45882f305ee04bc00c42f3898e264432589970cae260428388e910ea1424037831f0ca2266445883530aa20bcc17d812f13eb22c443a801893e71824349868693e320c440e49ef921e033449e49eb901a1fba179c2f309a1131e4c8864b132e195c4c0850711d221d4284806f063e19444cc84c713d527b6060846a93d70d4417b49e9825e132a4f3c6970ccd27961a8868e93c71a0c33345518aa2153c04b49e1818e11aa4efc6d70f7127762d1863e93b7141c03749d98932120a4ebc6eb13ab017c4e9c6bf0dbd27462f5859a939f1ae400949cd8026017c35c88290db9272e18882f69393004c04186bd10561baa4e3c6eb0105271636788329387204441e881a938303c424149bf8b4a18da4dec5a50c6926ee49f85a5128526e64ba85a512f1) (ReplayFast.packedGroup 6 0x7c53c46c386220a3a2afc023003e0074292855f0aba11bc4358481090e122c1d18ac0896b020c36586f285c70c1417440f9887615aa001c0e5000603e451386c283d304bc26840f981f221cc24981e91116194c555886e81f3289c316862b0046008400f80f9091a21ac23687c10da61d6c144885f0592287c53d888b0e1a2a4a07cca270c5a0b8c3ac86d11515000e072800301f212d4361c2a50c821b0c55b885e8d870a9432085a30d86125c433848d10d6124c4398023003e00743a0846f0f761b343c883c7087621fc2e38a088e83134c2748741110d1b0e1528642896b12d4249848d092e21cc43588670046007c35386b1110e21fc2748abc896b008c00f86b30d4e1ac4439888710fe12d443584e908de1eec36687df0ace149424044b5854a008c00e89fb0906149432283a30b4612d4433843b078615ac55d8792896b172c42d82a71412217a001c00301ca12d45628493091a21cc43586c30666287e56687c10da61d6c15e870d14fe287c4314acd8046007c23784d309d219944434acb8c5e11b2361c6c31452222a361c49310e61234435849710ce008c00f801d0d862b2c23787b90f761b5c366883b0f2219ec292855f077e0e8c2434acb8042007c26984e9110e19a417f8327062e217c431828d04da2b263ab82e90d9e1da2361c023003e007408387010d9a1eec23784d309d2221c33482ff064e1b0a562c4b513e12a2e31f85a309060e8c011801d0f2a0f0c0028866896b0394011801f003a12d4249848d092e21cc43588670d4e1ac44438ac510fd12d6545833301ca008c010801f003a1acc3538873110e12d443584e908de1eec3de86cd0d9e1c0439c8833020e19840c282ff057a19141bb85a30b8609440f3885a896b1ac443f869b1116212c4fd848308520ec44fd84830852149425a8876958f180c33b4a8b81ca008c00f801d0d661a9c34d86b110e6221c445887f1516123424b886b10ce2b16274843b08de1eec36687910fbe0efc2b183a30a4a121a545c023003e0074562886708762a2c43584e908de1eec36687910fbe0efc2b183a30a4a1212545c43b004600744fd84830a4a0e8c1df8a8b0f1d2b162e082bd0c892a1e15b864493c70e742394741864e19a239bc5a30c511b5636a8740896b17bc33b883b0dae1cdc15e84b50c8a06ec543473b90421cea001c0e5022e278c00144478b4616ac2d28a3510ce21fc1ad84470c512b0e1a38a62956f0a9c55b49c5938a1d5a55bc5c310b5293e2e18640948b128c508c5c10c89283e17f8a348e1b0cec14e46c38cfa217a002c5c10c7d000e001816901ca0154000884901ce1bec37e86bf0d861c343768123000a2adc428884b109e212452282ad0556216c42f8a4f0392298c43b8347068a222c04b84070106181433c883b0dae1ee440d8a110c6a21ac2d58867075e283a560c3bf10cd2ade1998ab7054a0a7255bc00100aa05a442480e70df61afc386812105b60ccc00180e50cfa2a42522c01f003a2a9a002c05502d2000442480e70df61afc38681230242000c0728023003a220c002833305b629fc42f867d054a0a9c42d8877156e190432185a30b96171c249848d10ce21fc439886b0876284452283c6956f1acc353869b0d6221cc443888b10fe14a426c85ef0ace297e33b8a370fb919f6010801f003a041c1468059955e1c02002c88300aa05a4000884901ce1bec35f870d0246048437e86c30dda1e7400180e50046007c55b82a50cfa190c249848d10e621ac26a845508de1ee43dd86d70d9a1f1441d87df14be01644278005109214a425e85650812020c1f286010d012afe1248096957b11bc21d87bd0ada2aee36787e08cfb213c42486b30d4e1a6c3588873110e222c43f852909b2159c3ee86d7107619f42fa85f701052ae63e086610da620da4efc9df10752ade011801f003a041c38087030d9a1b3c3aa87bb0fc2280c42f8a7f156e2ac4249848d10e621ac26a846e956f0d1c35986a7111621cc443852909b2159a55ac52d0ad62ace2078676950f008400e85a30b962a1a558c2c90c852abe4188754955b16ac31d4aab8a721202171c021003e0b8c3214aa988a217243144aa78c722a960838aa3904a2a863f38706953f26fc2f78a3a953b17bc33c45a18bf2168254dc6cf103d1c2e414870a953319ec20c8678952f020c09186eb152b20ac3864a938caa218a548ca6310bd2a3e31c8a390cf52a362fa867695171b5c41d867a951309a41bf4a8783c6216a542c2ff0ccd2a0e354866495030e7c0374a7f856e0a7239ec6d10e79000e001811701ca278e4f18a7b111629f6328887a94f70d04431865910f5278e4f1888b0caa1924431888714db0c5c17b49e394da21bc32d864d10c6221c18b86970d16278c3444a59862e199a001c0030666039452c82bd053929e6274846e94ef0b443204a758ea629ce36b883b0ced2966001833301f205a407280550042007c00088491106039c53186fb10be1afc386812105be2962538c5250ced29be28a866494db152c26584d1090e0ffc535c42307d129a631d86610e672074263c831105d015e24986b30c7d000e3998883000603e40b480e500aa000442480e70df21bec37e86bb0d7e1b0c38b874d0e1a1bb4090805702450756246864480af075443b885b00ae213c010801f003a28a444584c710e6)) (q (ReplayFast.packedGroup 6 0x1b1c5a789008fcb16f431446c7919a23a426985290ca6122c46e8b551042207c57588d50d8e1f943f38845167d1b1e05380a5164a23d4355832707021b1c1528b1d11a12cfe294865316aa208440f84d30cee17a459f8b3711e92d5605480a709a61f844208b250cee23d42f486ab0c492d4e04186ef10021c740c64b51814e029435588f50b622c943f087e510421f9c40f88450c7a19ec152833306ed2d3e2628b48969b1f842b64b4b8b5623b25a4c69714fd2d1e3f387e4968b20744df4b43857a0dfa5a0c64f060a198259fc0a9014e2c3431146d786a21a2235cc5ef0ced15be2f48624898b1ae405480a70112021c2b788f9168223d426286350b461b3e30886228d9b1c1c33045738e0e19da262cb4111ea1ae436788fd1202192429284d30152029c0528089010a206c40e86d70d9a20ec41786770cf619842f4833305fe18942b9855706ee131415888d5060a2cfa5a0c6b90d9e23f42b788f91202192429288ed164317bc2d28b0f941219da2b7c6b90d9e23f42b7848d057a190c3588ae191ea29e62eb88f090a3163c14747e9898e1f7a36ec2c302251b3e2b78089010a140c28685568d73018403285410a96147c570856f09a614942a088e90d7223d403080650a96147c36788f9166e237424580a901460a9436e85a30c6e206c36b87e910a20e741e848518b4623d41d188ed11e21d562f585988dbb15bc05480a309160b92367c6910d7f12344f846bd81e229e235dc0a9014e189235cc0650a9601842a0851f0d2602a405386250a96239403080650a82147c34988f10cae23a429284d31122214405480a7014a02642f4868506fe0df447682a505fe0c5c193862911b223542d1826d057a23e415c88d10b7a237431d881b103a207c36b86cd0d9e1fa440887550fc2166c2cc8631050a0a1c0df81bd074e0ea422e81ab00260aec35c86bd119a1aec35f80c90dba1bac02f8083086a06242b2456f80ca01842b785410a96146a2b7cb210a4a24042b788f51676168c05480a70d5618942f48b0f10761b5c5a04b0f814e029433f8677066619545874b41903618d42dd88f8859b126c1664b3f85ee236259ec0a9014e188a59dc0a9014e1aac314456f8ade23a4480852509a62cec46e8b3d11f223c458d883b0dae206c4de88ec967b2404292849711da23c42f786510cee210436787ed0b8202a405183d70c8a0e8c16085990b52234259dcb250fba1b5c41d8b3991e22c6e3288b1a966f16c45928b35957618d2599c4970c892cc60d38b2f819a0a22592c43b0ac515be48088e10a4a134c2b785730a72239459288f90c8618fc4768ab111aa194c22a85bb11ea17bc16188cd019a157c2354b2b90822c9e41087ec964b14e447288e108aa15bc59388d509a62c9459588cd165b033452dca5b08d52cae05280a3165303c415d8112964b029405182a505562c92593c573141a2c82592c8cd164703c40894a0d814e02945064b2180ca018429185390a412b8634b8ae0963f0d1c3444abb9576207a58ec5b70c752c6e2f6867696330bfc33642cb859619024e1c631138618ea58bc3e909a12c56349866696271a4c3324b118bf21662587c37d062e2362586c5a30c692c2e2fc859a96130ac41c04b0789a611e2582c4d30cd92c0e22b845913992c0644888510132031406589cc95ff140c3324afd8bd2188a57dc82b0d79275e4eb808295f317541f883e295c3029c0528ae095ef03241434af58dba017a579c0a9014e18a2574c5250a522ba2578c5a50c4623d2577c7330c712bb6066846a95d70aac31c4ae9899223924e7c6bb139d2b9e17f837c95cb18d40668ae3904a29342354ae1868e0dfa56fc0cd050d2b7604186070de21f644014adb890e120424883b093b303c44ec479b90521e6a56cc6ab14df199c5378a5095af113c3144a518656294256ac2b905352b3e5678ad38a221992568c1990a261612567c6650cce144c5284acd8b52267a1d0c40307412b1605280a911d2124c2c44ac190d216bc43c4abd8cca199c19489da956f0a9c01f8106956712344bf4a938a522622548c4d10992121c05e850902610f2e24083cb090d2a2e0bb817f06f9276e28489da94ff0d1c3454a7d8952162253dc32705211b46368875494f3123c2414a558a7e1602520c6510ced289e0dd81e2944309a41bc4a1f903a18d2504c84113bf2a6c31a4795901a1e52427c8230c69212e29f83af09091eee521881c8eeb0b0c32142cd859a190a3b2ca4308dd1ce60dd829e8e0f28dc41646d389361912368c8310e71157e4ef8676888f020c19c86ef10021dd2001c1bb0b3d0006001888301ca000422382a50556217c3868a6310c629ec52044478006220c31c800101ca29f44458a7b0c5a008400f881d0d9a1d541448a9080ab140c336400181ca000c4418001055629543aa8a0310c61c3419d82b90546216c0dd8a210ec90006001888301ca217c53183471116214442583450686025c158833300020ab442d887700aa111c31a881b0dae20ec33c85f910f501561af8a348003000c44180e510be298c1a3888b06660154427801f003a000442486391036207441188250dae1b3436886d310761eec3ca87070cf6041c0b8855f01ce063c37c88290e2d10362068ab28fa70b1454446c7858a1b1a3e0c50d0cdd1d0641487d28de709741bb46cb8046) (ReplayFast.packedGroup 6 0x69640681a48c63205431847a5902218c23d1c8170c61117e3da845e8e471ec422f47218f5e117a38fc7b708bd1c563d9845e88371e9420d47138f46106a0d2c72303491bc639081a48ddf1c7c0d241498e2a0522373c7130291020e37880828dc71bbc041405f8dce017a370c6e100bd1b26371805e80271b2400946c58d8a004a360c6c100252f0631c8994977f1aac55e4a778b8629da5b3c2bb16cd1cde3498736959b16cc5664ad18d5a2b4212cc09f04b1096e04f825a831b02740c6418f813a063a069c01f01a5095e04f8256835f00840d741ad804206b2073c02f01cd070e01881c2838f00c40e343ab80660eaa1d6c03307590e5e011839693f3008c4fc439980460e62021c01d0085010600e8040887f028421f443d814210f2022c01d0089034600f80d0977b192433c4b338b822cca5ddc6a714b10e8601583a0876300ec1d8404d806a0132229c0a908a5037e01380de81c3009c070426b814e09aa024c0350091012e01a804a833b02940ce41cb8072072a0dcc029037105d6052817481c7009c0714bb987fa0fa25dbc6ab14b12ed60238112976703ac25648139062204a5d8c621084218a23fdc80d0ff52e265c48978975f2a6c31c4bad808e04523fbc1b303e91d5e41087568dd720c43fb414b82960dea36fc649174e17fc04186eb10561b7c2ef85dd00bd2eae06181008dd31ba40414ba9878a0f1c1c18398974f13bc5d2c30d0cc12e8e297867a974303241868286973f051c14346e580be1f643724b9d89b225c2405c80b101a1f8a5cdc2690b92188257dcafb00251e0e3ec878293a7095c02f89d30e9d1e0640c87808eff20ac3bf46478956191a071c0bb029a038a5ccc04702152e5e12282fc972b0e6c2ca4b93889a18a25c8c5f90ced2c3e2948b0e971f152c3474b8d8b3609440dd81ec82eb05d40a5819c8b8f171c3204b8b84d218825c4c5d712ed2e1e2e186448b97172c5994b5991520ae4386886d16b1189e35a84510c4d2e1615c831114692e0e12b80830dd21d323c3c8290f0d283641987e109de28343304b81883a2dfe215862296f7145c28a806e96f31444289806e96eb0dc41af829a96db0a4c147815901c12d9e1a280ed0539204e4098630957f00e455f4b4b86a20a8a1a9c60b06a61a2259ec027005611da579c5bb0b292b1602c8286952309043124a33891a11d2449c4010cc920be46080968dd320a437447ef804e00ac23c47bd84da0a122b7c8210f79018626286c700c2121c044806516f501862b788f900c2125c3f740618ade23e44f8856f11f21a9c030470390421c0a40fc69b0c8501862b788f9098a01842ac86b315890b96317846a80c315bc47c84c500c20194291848d08fe123417287ef912602241d8479390421e4a2b7c06100ca15bc3f78635103e2dd4291481f898a02a40528a330b1212445a588dc8fdf23f426987ef1202192440e8831105e198417f881f104221044768a9111aa2d0446c833b05ea021c03182069523192405380a505620ddc1998b670cf128ce5b686b511e928360a085668adf13142b784870902224c0448a0d09320ec2506cb6d11ea1fbc36384fd0a0618cc0438089095a0f343088b3c8adf2db447a80f1119a2a441d186ab11da15bc5068af30c72168c5194a918d8e1fbc28184fd01e218cc262847f095a2db447a8087011218442de8b3c8fdf2db447a86c7098a0214044806516f21a4c39b868b0d0e23b42f48635104620343f7859907460d441f48a9096fb0e8c072848696f32de43638b6d11ea131405480a50112019434e85890d0e12442f488dd11da16ac31a8823101a1fbc5be4b798d8e1314030808900ca148c5ba8635104620343f78b790bd223b45bec5990746121c5bdcb1710ab21544498018962f02f458b4b79898a2db447a8b778d3e1a1a5bac8ed107716ac46e848b10752dce1a3868e96e3194433c4b6d96da131447689bd104620343f788ed0b4a21544498b7116b2121a5b8c8ed074616642f78b4912012dbe19d837c96db29e447e4b0f8ca62c3a5b5ca390ced2d0e05380a506662d0a2b7c0a9014e15ba5b4c8ed16cf17e44784b51965619da570ca9b0c791fb639986368d8f1b1c3f6806100ca147c47e84c5015202942c486b515c120ee2d185ab10750b962e082e490770b9446e47ed90761fb435588f48fdb20ec35687ec95b728e431b47ed95b623745a889010d8e2394030806509a623a428d82e50b461fb44764b518d2e20ea56dc83b0d2e2d9c41d866311ca134c56d86ad11d12b6e480865311f214a45a8483b96ce23e456d86c711ca131405480a500c20194269858911d2146c35d88f510760b9446e8687120214a459b42e58152028c172483b8b4623b405480a50b1223a434389010fdb17bc05480a30ca614a433b88411076208441e87ed0fba2c9446e839d142a0f425b3c6c716cb1a9c4f84b638c322d86406880a95b72b6c04380890c192d7e31a87bb08cd2b6e2f486c7098a02a40538087011223b430886930c52168c2dd85bf11f2234456d88d505522d7631d8823101a1fbc2cc8b5b874611fa56dc32716291b1e36384c510aa224c0448adb16b303cc00c4b57903a18ea5aac1b505251bb63768082969f28cc31a4b3f8e6618d2506c2ab141a2352363c8e500c2019428d851f091e1b1c24688f88e6f02a405387368d8f))) (q (q (ReplayFast.packedGroup 6 0x238c43888e5187a168c2dd85c1186e260c4c389610bde10ec30c821304a6199c3748a510ffa0fac2f34c3d91c622ac43787570e0615bc136863f0c82126c24b82a5121a25840668289050e2adc0d481ab06061574576846f18760e5457a4c3791c622ac4378841164e20fc2d185c1130625845888b0b10260e9c22c86ba9837306c4b8898511c622ac4378845168e21043ab826d186e126c24b890d12c20a9c0668289050e06a40d5830318722bd461d8bf7130530ee22b8459139d30e62738bd6986f21145a388410f2609b431f86430b4616ec2e082c31306261c4b0890d17ee10ec592803f08c60f1a60dc8410ade306c4bb845509aa2bb44f8849b1225306e4228b4713e2126c24b8c1b054a0a9c320890b121216ec26a8c35964a245260dc84104da306c619c4550c61306e420875704da28044af8c1b17ee25d260dc8a7108a2d1c5ec883f0ece21045938c1b12e92a1654287bc986303c40874c2f924a14a44918455185e24aa3bac49b0ee930be1368bf7125130b660f8813185711743604c2987f227521d6c3830759308e246863e96bb23ac45989d68a2b2f3c35f851516ba2664457887311ce249c4c08995127a0aa429885331322308c4c74c27891e3096078848096bb145429286bf179e3094294852f0a5a249449d898905522614613848b130616b42fc8b5c984f261415489610b6e18e440e8823104a27ac5508983155e09b447188ab10de17e45858599102606fc0de83a3074e1bb436080b5016211fc144848f03a6040c4864c258a2a1afc5e789b51116231c47f8933131a252415485270a5626ac4d18c238b5a18dc40e81a5104530860d289a2983f116c4094c07831a15b20d2c9eb04da204c22e845b0d76166c2fe86ed0d8207fc0d481a48d7706fc0de89c88a2b1afc5e786bb111a26d44cc8901126626dc4c68949055209b44d589a30b5a18dc40e881308ba116c603851512dd301e4a4890111fe22346038ad91361301e15485ad0c6e208c4f58b61103a2abc59b843b0bd6135c30c859b04aa301a60eca85050d305e0c486e90ef92fce247847296d72dac31b46bb8d7e2f3c35d894717cf24c44d982a9134216b431b881b146e19dc41dc5f913511aee5f98bcf182e1aec4208a9b10762f9a28ac39d091614542394c1b88b611742fc826d0b5e2c2c2cc81bf037a0ea43608c09139e1bb419b82e906060c0457a8c1989ae2f5a41dc6350b5a20ec2d2885d15b224b25ebc4350ac51aee33b8bd70bd217e435d887d15b1305e60b88411536267c5f48928982f2f3c43c88ed15b22f5a60ac2a90c6d304e239866f073e2942608c2bb181f03c414e4c0d860206ac1424c0b83ce07940cf81c69813117422d811d1391301e018826d140206f40e786c10f7a0c0c3704c05934a10ec4b34bfb8b762fec21d899c97af2f5c33b4c03968e158a600c977163625e25ffc5ef14be2c925fec0cd09aa11aa5fdc5c112c92fe62dd863e97ef17e4409883f0ced2f5e5eb85ef17eb23d44408a6e97e723544308a6e97e310ec5f7c2530c312fb619b8beb866a275a5f4c2a90c712f9e44288f914dd2f9633b8be38bf2260a5f0c6770bf224fa08fc11f13992f7e253877497bb09440c2837e97b710ec1e24bd9814202742b54bd790f223b453745158a2a29443334bd591ca005c3bc4bd3872e004c3c24bd184da204a5e7c6550cb626325e6c18d17971b2438e4bc989a619925e3c8951196243c5e1890c978b1c5c0c64bc388aa13542b18567081a1b8c38e818d026e04fc55ac4bf08d615bc3e44a6d8ace2ad427389d691931954329894e918b265426c8988883f107c21483d69183220c4ca88bf11ee26b448b85670ac6062c0c488bd887210cc4eb48b9855a00fc0f348b5933213644c648ad8c9e192c4aa48a9807600dc24148a38bae245244fc64d0c96261244dc99109b2261244bc91b133224cc4b7843b007e0f12444c029004e0a4a41ec64f0c9225722a8c551132120c6051804c905711dc0ad8472905303cc14e48218c9a193c4a74819806e00e415048178b6618da40ac21d037120463568ace8033220400c480d90da2032400c88910011f9e44287e68fb322343ec47cb90fa1f2a3e3c8610f8d1f1642c87c48f6f21e43db47b590ba1ed23d9c8650f651de64388778812f0cec5364035804a00d2026c0250099012601280488097009402540438136010a020c09b0081011604d8044808700b40214041805a0102022c02d0089005e00b8096803322f400c480d91520062400c8c500311f9e46080188fb3232400c47cb917200623e3c89f00311f1644b80188f6f22d400c47b5913600623d9c8a300311de64568018811b023400c408b8116006201dc03b003100e601c8018806b00d400c408f811e006201bc0370031017e3bc805e80271de400940838fb2020a3d5c7d90f551b8e40086e28d93200436446c590021b123cfc8010f3d1c5640c87148d832064360472990321ca237ec8190df91bd640c86f48db7206436d472390561c8a3cec82b0f391d1641587448e4f20ac393472190521c823b8c8290ee11d0e41487428e5b20a439646f990521be2318c8210c611bc641086f08f6320c43e3476790621d9a3d2c83d0f491c4e41e87128ddf20f4377477b907a1f120a4c77b02911db63bd876c8e131dec38447af8fce1f2a20dc80d0835) (ReplayFast.packedGroup 6 0x221c47d88c304da12bc575881d10362abc51b8c4b181a0a240d486c518ea0cdc19a867518b631ca377c9310dde0aa45364aff8a4a2a1624d8c248ddf12bc49886ef14db1dd44d946ef8c72207455780f7110e23ec46188910f7a221c47d88c301ee1bbc448c639103a2abc6068c4b104a2d1c40d8a370caa06a43628c75066e0cd433a822e8ddf18e440e8aaf181a312c4128b47103628dc07b8655110e23ec461826d03be0ccc19b833505b208bc29682bb01e231cc15081bb0ddd08e63fe82df112208e2021c0cf018e2bd437089cf0db606f402181e291231954448423984722246480888d157908e657f823916860aa463c423996862bfc4488c790c7220745578a84845f31bc0c68a6c83bf09b431c881d155e0a2406680c7181a312c5008825168e206c51b88230e7a1d9c33c867b0a5e14b41178c730dd2271c36c87170e9a2bd454a8c43031a048c2b682ef086a10e40d1804304b2077a117c22f046a08e40ef82ef03c2048c2db870f0db6010a641c09b013e079a640c1f905d931fe10882ec98fb08bc11c81e098f708d44eb489184da12bc01081a9035631e431c881d103620945578a37168e312c04c889118ea1b1433a8337066a31cc2068c7b0ac531ce31c881d148631ca448c84d11222af2362c639103628dc33d852d0a5e19e440e8aaf18961d9c0d4802104da1b14010826d18f7139c63bcb0310250266429809915791b1663886c508ae204a362c6c50d821c44376812318ed31e644288f9157931de11a82ee98eb18e440e8aaf1896206c51b8a430cee19e4297852d066a31ce37486ed138e2bd462183930d8231c622c80c714b50e4e22b839308cd31be38b87190dd2310c636c40d0ac52d0e5a18aff054e199c332832900c231b44ed4b439686199c332832900c2276c51185bb110217bc43c4005892e00125a1c26d18e219e41998b431446168c15e86670cca31bc194875913b627ac43c829b10fa06ec5854c6f8cce199417f832900c231ba638c26d0cca018442087570cce199417f832918df0a1c4ed80cd18db1dd442c4c6b88ae18c2625c26d0606033c1434be78e5206b257fc85d11a22af23fec2df0ffa195457f89b68ffb0b7c62587fd17ce26da634c01700712f9e4d9893117ce318e62a852d0a5e149462b8c6298cf0a1c09c82e898c724c44d9897d055218e440e8aaf187a20945a3881b146e208c4f5873d0ece12bc44388fb118609b433c8335138e1ba40418c270e9a1cd448c8c63050a0a1c0d480c30192317c57d89d510260e241fd85d907ea166412c856d038e319607d81e498c723ec4618679066a271c49889b3155e30f4375888706060b644ea89a918c30fc42ea4c5f952a1d1410182ed015a048a62ecc570ced316e56389a098af315c4d44c59807e0f1a62bc5f9134131562d689a098a706342b44c4b85be1ff46254c518cee288c2dd8c4f935e31362f789a098971afc4be4c4980be1f4427b4aff95fe25fa3fecaff0ff9307611a8a968ffb21b44708abc8a2b10945dc42df979e14543fe8949123a30744a282df188f18d4617c5ad127d0b7e49c893d1276135422a8529103a206c3d88a37097e19ec16f8812983b24e449e893b09aa14a460e8845168e2f265e48a22983b24f449d852917c32f844a04bc98b8216ec49b8b2512851ff628a87fd179226545e7898112e6249c154845504da30ba5f5c4550c72207440d8a430f6228dc23384bf097a19ec33b811d07de104c5f54bc98a2a1ff44b9898108aa249c4cb8c450eea243c0668c1d0eb629345e4846a983b09b460e4c45854a0a9c321849b121d31062dd88e5931e17bc4c947fd84da14545e787fd126625fc4c6845511ca26d461bc2a9185f18e45f1c813103923964bf87751236135422a826d18811ff628a8bcf185e1ff415488e50a5214bc296897110de22ac4718639103a208c40d882514862abc375873d146e2d1c61b89c70dda1ba438b874d17c630f46218aed08ce11ac06789d507e6301a621c4eb09ce275261ec2a9181b09b46064be38db625c447188ab10de0aa4136845708b21b040d482890f7a033c0668465060206344ea856d085e10d41f6843912c2010c4c382590b7a077c30f81a3130a17a42ea48e5985e0aa44728639103a206c51b8677187a2f8c4c24c3d84da2f9622a881291cb30bc1548639103628dc4724bc789ae27523fecbcf0ffa25f44c589b30a522f9433d8c1b178d2f9626a8455108215bc5768bc78eea24623fec26d179e1ff45e385290a5e14b44b8886f1156238c4c48c37138e1bb437486fd0eea24345f28c3d18832bb461fc7a50f7130f606682a704da13ac2738af5060206ac14687a50ea52f96296852f0a52149422b8459115621bc57d81a904da0a9c066828917ca1d6c24b8aa112c200fc0738102986f0cd433c860113092f9647188ab10de18fc240847f0b46170407283a312c2260c01f86bb0b3a040c38487f2960706a40d58b02978f2f3c5e38be513092f1e5e7867b066a0cdc1368bc712f622fc47b845518362f0e61b8bc2978f2f3c33d8335066e09b44728455183627c424d8bc7186f18c43f04c1b89aa115413682a7019a2bb43dc87c30ef6071425f82db050d292615380cd14922bb2472c67712ee17e44ba47fd908209b43fe897b186626223fec84316c221041368c1b0a5214bc29689711156)) (q (ReplayFast.packedGroup 6 0x333426984ed0749333645f8335066e09b418283931997271c4ea85dd18bd16e62fc82590b72071c0f24cbd96822e9c26984ed198e32f43ab879315360e921dfc47512f50e96663826d1402303418282870182275419a83370c7225ec45f89c708ea11e41c6839d12d610c466480c3007e32ec1d283be999325ec2478916998f09b418288f711be330e04d80a10c7220744118aaf0f2a0a1c0608479071a0e7446d85b7078d32f61368cbd1986007c00e800114021d6c5508102998732f44208769168213b41828ba7066a0cdc257826d198600bc004802d117e18e440e8825155e2a846068cb1020a1b94176855d0e9619dc2e88202998712bc65f81c5104e21043b48b4109da134c5d38335066e18e46618cc58cee1b7c4d34cc3866a0cdc13683050a4a14b44e38cc193aa08441768117099532fe4208769168213b45d38335066e09b418287bd181a32c40d489d50dca0bb44e3874b0a5a080c36f8676997b2d042768ba7196a245c44a8857196f0cd419b8cb699771ef46068cb98352273265bc639103a2abc60689d5138e14b464a4cb586663042659c5f50bc932c61368c0d050e1b240568711024532be006801108bd325642087e10e3232544e34cad94ae30f2650c8410fc21c4438586e30e2e14b464ac40d031a15aa1ddc239077626644998c45992a0aa41538c45136932660b28566992b13a45a0883315361d5c13683050c720a1c4da80cd188b1dd448d43bb84720b5c41e83bb192a249c6508c99188a09b41828cad0cf632944204cad84da0c140b682e90ed232963ab8287019a2f2a64ccca1124e12bc6528c4511ce21cc13683051956326433c4cab8c022642652cca1124e239c43988af095e31146524ca984da329e3188832994b09b41828ca315323266420883f0eae131c3b38c4b181a2d0417484f119321c2c57a4ca384da0c1437186e90e22328c5a084f109e62bd450dcc0d0422286c3a94ca384da20cc4168757142e32641744ca1924e26541548bc11036325e51b8a6d0cf13256136830509d22d044168a17146e0ba417386790cf608d439284e9168220b451b867b0a5a14bc33c830504da285c173823505d220dc5a388330eae15bc25786cb13c2325446788990dc6271c3888123019e0a2c23581a118dd32562b789e10cf614b429785250cf208d43ab84af04da32541538a851196225464b4c9f819e0a2a64bc6e3138e1c4464b4c958ade278433d852f0a4a19e411a875704da1ef46258c0d050e06a40668a8519291c96296852f09d22d0441987570ade12bc13683050ebe233c44c86e9138e1c9454a89e10246016c0678c9d8516326e0d081ac8ebf12bc3af4c9984da312c14380c702451d7e2748b4110661d5c2b7826d060a1b2c3af82a9117e23dc4e38a9513c2325e09180cf19130a2c2358bdd835231ba4f0c45913c11d7e2748b41106615bc3658837168e20b451b8a9b0eae09b418286390f7a312c6068287117e23dc0d480c70ddd0eee16b8239107a0cdc64483bb124e31143af4bcb8eea243a3afc92704da0c143ba890f019a0a1c0e28839168213c4279830504da0a1c3ad8aa1057a239c4398b331446258c2dd8ab71326063c2f18bca87770cd419b84af060a13a45a08833105a20dc2b787030eae285c51b8b4717ba325c15e889910b6233c319826d07261ba44e386ed0ebe2a5437e82af019a2bb4145846f08b231bc07381a105da048c599818b124215b41dd80fe992f09b414380cd0eea240a5eecc97054e0a942748b41106e2d1c41a8b6106661dd451185a30b8216ec4848915122210ec2f7861917ba15b264bc4e9168220dc5a3882d146e20cc3ab856f066a0cdc136830514021ef46258c0d050e06a406380cd0eea325646588950ddd32261998c89124e24bc2748b4110662a6c31c8aeb054a324e6078902991332244ca8c91855218e4647c2a904da0c14646c81d1036131c5578b41050e11943d24c8b84060bb2644cc6d054a0aa41538c87990a245a207c5670cee158c0c2840f06f60dfc37482210e2e0cc409a818c990b0ccc6074c6d89d22d0441b8b47105a28dc4198a9b0eae15bc19a833704da0c143de8c4b181a280414381a9018e18e445f88f70ddf0b7c1c9c52d18d90b7e3748393138d08e616f82390ddd31e645e856298eb17bc49f4c51928217b44a14b6389323092377c6ef128d2d0e37489c718862d0c6378a5a9687032c062839395ea0e4c57d46ef91aa218455e423985be08e4377899694db263c526c5f913211ff61fb846c8ddf23a443a8abc84730b7c3fe8239126226dc377891914da26cc06682a70caa221c47d88c304da2d0c14387530eb6285c51b8a4d16c606a40d58c510a5e14b463989c7066a0b9c11a867898e7310c5768c6f88ae116457d4b63819a09b415384af14da26cc5a182870eb62a843a98a37142e1d6439e865511f6230c5b182e905ce19ec33c816d046a149429689c7152a31bc55b810112da039424b848098df05b40c5855d024611645244c5b8166039a5b1c333057a0a9c51186430b46125c4b6803f156e2f740f34b43819a195417f8b63057a288c2d185c10b7625b44d789a1087617bc33c884110861c0c5b08ab7168618625b1c333057a288c1bc837b0b4617042dd8251030a25b44d789a1156e10ec2f78b630e092d0e0c28251070129b606682a70caa) (q (ReplayFast.packedGroup 6 0x335c3a9401d877612bc1368239060a0b5c41e801d0cfa248c467885b19960a94678867b108220fc3ab84c70ece2d045d382e905ce13b410886e10dea1ca46778c9d8556084467980d3193933ce00680ad035a0a2a678c2a519da33be51e892e99db0aac675c5b91205332e42d88cf04da0c143d48ccb0cf6210441f8757098e1d9c3de8b4105ce08340d084ed19d32f9c3704ce380fa080a665c7a91132233c13683050a5e14b46658833105a1d5c50b8a37050e0ba41738679015a3072665c52d0a5e14943d4889910b6233c13683051682134c276855b18f618e4497848d1466308c239847f0182168c1c683a307920a1c49087590f2a0ef263dc26d103a206c5578767146e1ef41738679042e31ea33ec2d7107a332c33e82a505520a9c35f882f922e23e46138c0f0a9a15241a1882e98cf1afc562c5b9122d19f666584af04da0c143d48cc719d201fe3d4826d060a2d042768a1b000e19ec420883f108a1c0c3ab8767168e28043de828705d20b9c0d480ad17b2275437086e500fd001e5a0855d0a4a134c13683050cfa001c04d8c27146627ec46580c101ca2b140824007968215742978525060a286c27687a904da338c3648007005e00b43888c270246225417481050e061da23d4c26d060a319a03fccb10f521bd43a5807e998f12bc1368305198e33a6419882d0e061d5c50b8a3714020a1c174867b015a14bc091870f0dea1bf406980e70c621c540058ce5013a026c0824cc7895e09b41828b4109a613b450d8cc719d219ec420883f108a1c0c3ab8767168e28043de828705d20b9c4ea8af50d9206a40568cb10f521d0c37b807f80fa01fc0b4816101a6080c2eb856b020a00fc21e4ce996820c14292855d19d219f633e8c2710ad33a66678ce319ab18e445f4ccb99c2332c66a4c67974e20cc4168757142e319a66ac8a711be21ac257826d060a33546738ce50cf6210441f87030eae131c3b38b4105d20af42768cb10c8205a40b081050b8200fc4af4ce7974e27145d04ce58a5a14bc136830519c620cc4168757142e28dc14382e905ce19e40618c1c99c714b4297826d060a2d042768a1b13aa1b944e387ff19c619e4420883f0eae1d9c65882e899c718042fb85e4943709b450d4ce191be21ac257897b055218e4667c26d060a207440d84c7155e1d9c51b8b41174e0ba433d84ed0a5e32c200ec3bb05ae08e441e801d1246333c35f892e99bf20dc5a3856697af13b45eb4ccf895e1fd415282ab19670ccc64947f59132216c4678335066e0c143fa8639103a206c41284c7155e1d9c51b8aa116822e9c3de84ed042e2eac4ea86e50cee271c3ff8cb28feb226442d88cf060a18e440e881b104a131c5578a37168e2d045d387bd09da085c664401d87760b5c11c883d0fea1afc00e8ccb854e3352664c9d5179a271a662c5bb1445211e2fc899e8feb08e416b883d07760074154897b054e245c2dc88f7117e0a9419a8337066609b4182865d0fea1d5c3c98cc5105a20dc51b8b47081e134c27684ef108d331616b883d05520a9c4bd87f50f261d5c19a833704da0c145a08ba709a613b4423c2a7055233244234c9583560a2a423c2a912f623dc45f8883077e278c060847312d60a2c1c681dd0356076c4ea83c70862271a3fac9170b7223dc45f8883066a0cdc4198841198916e62928c26803b00741d2441b914a03ee15e8a44803b007435f88de803b0ccc257801d0e061cec64a80fb005e00b40188105057a06141bf864104a2168c0f240fb860a09b43ab828717421ef40d48c0d14021cec3198335066e106c4168837142e28dc5a3876d0cee03ec6588af505da1d0c66786e881f719dc19a833704da0c1427683930ace158c04189c701f622f421a87350ea21fd42dc8c5e8edb0cd419b826d060a14b4665441b860a09b43ab828701862e840608c0d0f7a280419a8337168213b46588af50dca32ec37487ff0a5a106c176876d108e19dc659c6df1965106e3ab8a01174213b457a86e90a5a1d0c26981a9040618c436f85d3071219dc421841b086228cc4af8ca1857a2cca64ac757060a09b41438cdf106e2d1c6508c9509de04fc2b385250d7e334a64accdf106e2d1c4168a370eae30341368a01066a0cdc64a8bcd8a5a0e4c20684ed179a15aa64ac3050eae09b414386e31929337e182875704da0a1c6068a0116822e9c27686c9192b1bdc06980b10c6100762578769106621045a084d3197a1d6c5508c95003a00bc01688a7020633760608a32803b00045a084ed060a2e9c2578bab19b9000600f801d0002040a66ec677066a0cdc36f86bf12ed336e3728cd98ffe1792660c335066e1b8c4e3871119b12eae19a833704da14b42ae86e3138e19f438886ff13aa0844176812318b62eaa64acc951943229c5ef8894992b12bc65e875310662d0427684d3174e1da419a83371942330464a8cd519b22f7c42b4cd9968213b41828ba7066e09b44ea821119af0bb409180b70f4933563ba890a99830cd419b826d060a149429689c719821dd442b4cd3950a242a65ec8331682134c182826d14020a1c65f80c11466229a1d2ccbd10662a6c1d2863911ed0e9665e88330eae20dc5a3882d146e285c54d8793074933460788110999f17fc10143a584da18e41d28ba1199b32d448b43a58c720c143de81a904da0a1c6068a01095e) (ReplayFast.packedGroup 6 0xcdc27488d3113a217c330830706122fc43f0884111692fc654d8c468c0f24f448e8607128a319c5f8882d146e33c633c8a230b7631425f8c93d123a181c4a28c6717e219ec4228b4719df13a45e44cc991aa005c3e34bf1927a2474303894518ce200e49e852d0a5e13a43308309060e234c44e885f057a200c4ea89c7152e19e44218b611666288c49b85a30b762fc44a14c6789d224746118833106a20b441b88390e062d8451b8b4718660e4c5e4889d066a0cdc46986ed0dfa13a433a8c65188a0c24065818b0292316c0804c65857a2ccc51189370b4616ec4a1843b04aa1862622c89d11a6271c42f880313a930ce3ba890498470af419a8337066613a4469889d10be198417f830706120dec0c2880313aa271c29685670fba28dc44bcac7127d200e2f08cc51285181e49e84e911a6227442f8639103a206c41284c7146e2d1c3308393060e0c2444b86790cf614bc6118a970c7220945a388230e7a207452184e9138e1ba40418b4313aa1d34401800d002217842ee83f507f20964303856d08de16b435d8c64984718e440d8a37103a20945a384e9098e0e4c33083070612225c33d852f0cf2234c44e885f179722d454bc605127d22d61c986e919921c5c1fa8c06912f234c44e885f066e103e19a8169938e27542ee8940803b08e400e840f12662a5c4bf816912662a5c4bf88b5168220dc5a3883315361e4c4cc8639136a225c51185c10b7625bc59289b0912f14943ba848d184611fc2d185c10b760e8c44b4a97988a2662207c01d05ae08e441e865d152e0a945e58927119e226449284d90e0e2d041998337066a20cc41688370ade28dc5a38c33124633bc49389250a52226446782a50556103a619c529054a1154576840e97972a5c00e823905520a9c6198c67179532962638b4098cf0b5c41e8707194a2622619ca97054e0aa46198bcb97962652619ca97054e0aa4152801d047230cc35f8a97054a0aa41538239003a30cc6338335066e0ccc16b883d0cba231445f88f7168220b441b8a37168e103a619c335066e0ccc16b883d0cba328c5ce8b41106620b441b8a37168e32942948c3311be229c2074c3384da30ca652c77512192e762748b9c994709b44bd8989118a1154620cca716812a5e00e826d04720b5c41e8a97124e249426c8b4110662a6c31c892f057a30cc51e8922952f00741368239060a0b5c41e8ca31302329454b8753038a285c51b883905d219ec2588b40952f329464b8a9712e609b418282d7107a0a1c0608cf1105a28dc33c8c4118452a5e54b8980992f260416b883d132a340464b882c9a030c141368b410c7233ee40e881b0ece28dc17484b10cf532964c082d7107a29b415e8a97147a25ca54bc26d060a137c5a08ca5106529b64ca8a6d038a209c54b4a6d932a29b44198a9b152f18dc2d6898e94db0c141368287181a260419a833711ce21cc4578b4107f613944ea89c70a6229b454b8c1f197529b641f8a6d0ced328e00e82d7047220f467d870710de238c667863913121c1c47188ab10de1ea465184610eea2434672867b107e131c03f4cfb99461afc67d4bc597b20e4c2b386e9027e2f1267dc335066e0ccc13683050cba0b5c52b84d9168220cc41688370eae2a6c3bd8a37168e28043de8c0d050e06a431c88bf11ee33ec67fcce7018633f629483930ac6271c4ea8afb07da116c25e4cfb91ee22fc294891719ef0aec2074a5793122bbc47188ab10de295c5d78cbe994709b41828cf70e0e21bc45588e312e213a45a0882d142e28dc17386790cf62a6411a852f19451c1e26c852916821c1c33d4a9389d22d04419882d153628dc31c8a930cf533de4ee8cf712e213642948b41105a28dc33b8a230b7633e64ba85ef12f133de136830509d22d04419875714021ef46258c0d050e06a461980c709d22d0441b8b47105a28dc419856f066a0cdc45588e30ddd2776636897112f60eee26c8cdc803b0eec00e893312fe27740b4c2a9054e33dc4da40b382d202cc0914cf797be246a67ac287018233c65a084d3146533765778b4093bb0eec00e897f126626641368239060a0b5c41e8cab136a337441987570f260a1c5ef891b13ba339c1368757050e246c06189330f2623fc463888b197618c41c48c230b4617042dd8897912e26c24eec0c112fe2acc23b838d073a25bc01f843513b933764bf8933195626d41828b4119ba1d643ad8795154225fc5ef891b1566134c23a847313c603041c6896f007e2adc2b089dd93ba0f1a66ec4d304da33741434cd782d632c2655caef05ae20f45a08ba709a613b452b830512fe09b447f88c711160b5c41e8c0d050e1b8406086f508f20e341ce863912de207441185b70f2a2a5c0698cbb007e0f0c1c48812952f02c4409401d877612bc16b8239107a0074493897319ae33c450dc8e710e622bc1368305143620cc4168757142e28dc14382e90cf219ec54c8139015a32ac0b68a96943709b41828b4107f6286c3e7813d028e0ba414387570ed133ce09e82e899af25cc66b8cf185520a9c4ca8bdf121d335e19b897319961afc4ca405984da2d041fd86d10f9e050c0a38ba100b2041a3e7c4f50d921f3a368c1ab181a084c36881e699972bbc18288e710e609b45a08baf0ed219f40a387d194ae0a1a33ec3fb04da0c1427a87cd0fa21c2c02f8c0d0422))))) (q (q (q (ReplayFast.packedGroup 6 0xaa444b8be9103a2abc5018c430dce077c019889501e2120424c88908dcf0ccc17086c59822225203cc52d0a5e038c19a807883bf0aa45f4881d155e280c0ef4041895e1954136801d00821b1433d8337066a1b9c49888cf10b62264497892305562bac06686ab103a20944968aaf168e312c1438563060222f2373c6550cf60cd419b82a703f225f443588df114e25ec57588970d5620744128979155e2d1c5358c7883f30a9c32a867b066a0cdc33b826d019a2d3437389b3110622fc35589ad0bea0b8454a8bef060206ac6068a490ea611646378a1703f20bb402d812297df22fc44182a7019a2d3407b88c10fc215bc3ab8c7317bb06a414446e7854e03345a6865515d6038c4128b4707251b1632a826d0d8a24c4467885b113224bc49182ab15d6033440e8a43155e11bc625828706021aac49686e7153e24a2373c52d18520b82362c655054e1b144be897b15d6225c40e8aaf0d5625e453586e715ef2a7c4ba46e7914e237c296852f066a1ba43734a6b84da0c0c57b46e791be21ac57a85d912ed1b1615384af0caa03345a686e70cf201e44d986ab135a12bc15380cd169a29ac03cc0cd054e14b4297865504da2bac071881d00f22abc3628288969b028404e809b0ada041c38187e08dcf0cd406682a70a5a14bc13680e31366220c45f82e10d5626b4373856f0eae2bb45ee82888dcf14b4297833501c622fc37686fd019a0a9c5a683030316312c373875b18b62a840804b4d8caa1494297852d066a038c441888511f222fc1708769169a09b410583010356276c52484cb18de045c6404b4d910627542ec89a68ddf19541368a43155e2784606828903521bba071c0cd054e09b45758897103a20945218aaf1542280c14481a9168600bc01681028083195400e80e3126224bc02086770d5624b436cc5ef125101064818899119e1954292852f0a5a03c4240848709320e8c4908cb50cf201040edc6ab1259010621d85b10bee18d437488230db21e5402083c481c7007407181db12fa1aac60041db969a23dc0ed8bd8969b195433b8169159b26cc55dc6ab152f26b4535c5ef133d05a632a867b066a0cdc1548897116a2fa440e8825155e2d1c501822f0ace158c461818d0d561c6445d843913a9038e00e852502d225f44bd890b055203c431c8481090e209424c8b471062257c15d86ab12f210ec2b681850216038c26584d10a0e29aa0b4c655003a05a433c81d783ae028404e88f7081f15b40edcabb17d105a60b48bc9014202745a641d78a4a09b454b87570f262a6c5f489b3122e03c4240848709320e8c4b581d70606033c625828b03ba076c20783c483af2a5c54d8be9122e14940788481093225ac24383a3117e220c4d9856f13c21e4c296852f095e195413681d70fbe1aac3b389ad0bee2b3421d89c7077a2a541ca812313aa0c041744a978a4a19541368769152e0c0c45a82e9122e045c07884d117971204243842309320ec254bc4af152e245c42b889503bd2a5e3f081d78a5a14bc29284af01e212042438499074622444d988bf12d61aac4d685f708761ba40eb489185522fa440e8823155e1e5450181df005a230c45286ab0b6e2f6c45d41df8552195444881de82d32f2454b816897932a6c5f48ccc952f333445ac2a90c7212e462541698fc205a46668897855232b2207c43b0d5626b211cc8bd180d05a60b48023003e220c23782a9148e280a0b4c3350a5a14bc0b482bb112a03fc37488bd03af1c5c6034169866605a4607889482d30cd4199852d0a5e1ba438b818d0ada22f460780ff92321aac48a401d85ae08e441e801d129203fc49c81690d7e24744a28bf1128a24f449d852909b2197416b867b066e0cd40eb8833106e2a6c5a3840f0cf60ccc469889d127a33dc48241d7927a24ec294867b066a0cdc4a284d911a6227442f866104320c2461781d7055a18dc55d82ea83af2514469889d10be075c49e4803860e084417346f18bee2fba170c337066a271a0b4c01d04720b5c41e894905c205a220bc40d082e0f12170c0ff0d7e24e20b4c01d02d2210454d82e0881f0ab431c42e1928a311c48e4169803a251411c82d7107a2524469889d10be24f448e82e1055a18e440e88251536131c5a381690cf6283419b833505d613b42078949107a225a175c67b066a0cdc330856307260c1c1fa89d682d324741568639103a1d9c25788d3113a217c297852d02d213b427786f10cf22a5c4e38a9513aa0c1c10882e705d609d409146f191a6227442f8335081f271c4ea85df128105a6296852f123a0ab431c881d098e234c44e885f0cc20c1c184840f0cf22a5c0b4440f8a5a14bc469889d10be103a303c4a513c50b8648280ff127216e465a867a83af2cd445a4149860e198207fc93d123a2f2c4a280ff107e21142638b471846200c67740ff9796251448e8607186624f46338833106a20dc41c8b4719e213a41c98b611792227419b88d3066a1bb437e89c70e0615bc274885f0cea319462283090196062c23581490c5e31bc1708c5b01fe076c0eb86f098cf247449e8bcb128a308c401867a98672f2c61989449797181c49e891d055a319c5e58bf197e221025e5c905127a13a4469889d10be19e433d85250a5e03c42408499126e16dc31a881d104a131c5a38661060e0c245e54c6798ce2fc44194c67866a) (ReplayFast.packedGroup 6 0x225c40e8825155e1ec45a38a0314d62f6411784f7159a103c5e382e113aa135c2b183ed097a130416d8c0903521ef25e3cac70d5626725cfc5b7007e105a566c6550cf62bac4128b4717b20aa440e8aaf14d6280c4118795112e19dc56682e113aa2f1c5cf85b7086a31641fb8562978f140c46e4acd8bfe1aac4d24ac9959a11e246ec48b13c507e65ec81f8881f1aac4c3422f85522bac40e8aaf14d6280c4128b47112e195433b867b0bea17bc4598bd9066a0cdc45e82e11592158a107c14d0176037a0fcc6550cee17d433d8335066e083c3718a950e3a2922071c0410caa0074071892f136607e455d867883f3149429489890a06132c08b88f7117e14b432a82e1158a0a9c0fc826d060230343a98a1718fd07e6153850311ee23e44428883045e1d6c55081f90192062c0808ab701ca25ac2458480845f0a9c28188f711f222144418a6b03f1038e294804108c21954071893118c6262a071c0e3055618e440e8aaf10462d843b385290a4a010432a826d003a103c49285031632132c2458117124208bc44c88cf0a5a14bc19a867501061d44355892d087616c430c821304ad103e07182ab0c72207429480410caa0074207867911ba1aac5e1c9870bde260a1d6c03f078a0eb41e348dd8ece149432a826d0a06132c08b822e89ef1aac45d440f912e0aac31c881d155e29ac50188230f2a1cf4296852f0a52118400e840f09ee22ac17086ab13aa261c2ec898489ef0aac5358a0304da237458c440f855618e44128aa1013a014c04d840f020e041427b80c30f9a1be637c80e683f327541f581f891bb122c5e185b311ba2cb6019802d17b6229246ec5250a06132c3f7852d05c227541f58b2d0cda23745284bc38a4a140c26583350a5a2e7c2db803f165a27543a782e104b200c40f24b9f8d5625a2596c0f70b6e00fc21a83c5078e0e8c1c6848708f203cc0a680de9633140c23a8acd81821b6658c828681c714940208acd01c614a42928af70a4a33ac36c8c2711951b6629286d905522fa440e8aaf152a280c3b388970a4a134c26581170a5a19541368bab045d2a561368a9481c714a4292801d01c62bde613890c81c714940718acd984e2462071c40f0a4a140c26584c9022e038a207c0a1013a103c46740e38a4a038c613890281c7149407186d9984e2252071c2a917d220745578a03104a2d1c3b388970caa09b4071822f96320ba2071c52d0a5e149419a86e30e3a1fbc13680e304720c0c14380c108f20ff45dc808903f3294433640e3984e03fa020c655003a01044cb899501c619dc35588e481c7249c154897304da038c06688b517d22074557828705120bfc5828be9103a290c15488e710e622bc0efca5b08de0fe458140e392e60074071898108aa249c32a826d186d05a6136828705d20b9c063816d1839038e49382a90caa2fa441189eb0d56264c2d980e3153e263a071c4af121e239c45783330cea0aec071841501e20a84001898e81c70cd419b80798dc61f5c29a40418caa09b400e804100f219ec19b833501c6233c44c8925125e248c22a84d503be0aac59640e38caa19ec19a83370cee05a415380e312fa21ac46f88a712f625c457586ab112e20744128979155e2d1c2fa8a6b05c2275445e84d70ac5038e32a867b183607e44c484eb09ce038a0b4c6550cf619dc0b4897d10d6237c453897b12e20aa435589790b6617d431b82e1103a20945578b47187a08bc26d8bc6845f229c46f886b041f195433d8335066e19dc2fa86e30e3a09b45248bc506060a1a0b4c6550cf605a426a84eb09ce21bc45588e313120aa45f48a9b196d05a632a867b066a0cdc1368169131222fc47b81df88aa2f0a0b4cbe902d220945a38bd880f314a4297852d10de22ac4718925131625c44c48079112e2fa445a81df104a0cd41708b470dc6310c38e86ab031a261c45e856c80830074020820f045e24c4355892d0caa1b6433b422f8caa19ec19a83370cee08bc1538acd12fa21ac46f88a712f62bac44b86ab103a25e455785f514d62b244e34acd89d6139c07189b30d5626b458d89a681c7033415386550cf60cd419b826d15d620744128aaf168e280c1448bd901c601ec63b422f8caa19ec19a83370cee09b4117897d10d6237c453897b05521aac4bc85b30bea18dc371881d104a1c745578b47187a292454ac303173d29260c688bd0ad508be32a867709d62b3432a867b066a0cdc33b82a9112e2fa440e8825155e2d1c5018bd9045e230c35586e7917617bc459420f89a6195413685250a5e14b452488cf10b6226449789230992132c08b86e712060aac57580cd103a2abc3b382870602310c170820f0cf11b9e29286e6841f0bbc174820f046a310c4e34a498a5a195452482a7152a25f443588df114e25ec44b8be9103a2abc53586ab12f22bdc5d5c2e115930fec4ea4a95854e15740668a95013623dc0838aa317d12a56153852d0a5e149426984af0caa09b403c89b3110622fc2658117152a19e435589ad0bee271c62183011592303254ac079117e220c27384eb054e14b432a82e118860c0460687530eb6285c5508baa94931494269855b1492242a373c0f11795156e2ad852509a62a545f486e71046026c465879501e2120424384990746236c2db83c4952b245c524c0f117961322448c42307611b9e2968525095e)) (q (ReplayFast.packedGroup 6 0x216a39cc2a503b21ce23fac2a513ba0a9c48c84a7110e23ec13687f5105d277612a87398e721862417c2a71232129c44388fb11860a9445e86190ad209440ec818506ee0bfc1458a45018220c408a47f5895e1184269860708ea03043d4c26d06023252392c01d008208bc4228b4710862d8441f876710821d5c35386b1057a26bc3af872511f6230c1368335066e0ccc25784610caa1ea462687f5105e0c0c143885b827e15a439cc43b0e7120be606826d140222f416d86190ad21c64128818513aa0ddc2ec82ff050e1ef40d48c5e8feb30341368a01152a181a3d4c8fb118630341368a01066a0cdc2308a6b117a181c2b1475f935e16d439cca4512d908be11787258a4a1a9c4fd80f31001156e519820f099508be35886a703b726bc0ebcb1b1351010632a804103ae24bc0ed82a5054e08bc4bd8ca3132a13a45a0882d146e285c182865504da321c33d867905d20b9c54c852f046a1d7a117c1d7125e01040ed82a7132a0c14562855b118a2d04419882d106e1d5c50b8a37045d156e0eb892f0082076c15382a5105d08be5a386550cf60cd419b867711ee22fc1368bc50726159c14582e10dd206a40d587450e2e063409b82ed108e080a0edc995125e0c1432a826d03b608bc4bd8a9309d22d044168a17146e0ba417386790e4a19ea0edc8f7117e220c4ca892f060a195413681db13122314294870716820cdc19a8833105a20dc3ab877b146e2d1c4ff8287181a06a467f8bc487772bec17041d7808219540eb89270552156c1dd8973191e2f022adc65514da325a1ddc461055219542578a1b066e332a0ebc041060a195413681d705520aac467889912060eec49184e9168220cc41688370eae285c51b8b470ab614a44928cb50cf20ba41738725846a1c921ddc1d700821184154885b119e0aac15283050caa09b41dd8841107e1d5c263876716822e9c2768cb310060ba417386e10dea1ca464e43bb855233b415582a50775156e32a867b066a0cdc13683930ace2f1417086e905161c9c38b818d00b604dc64d82ec87771954659867a83af1cc402081d70ab60eec492455b9132216c4678655095e1fd433d8a990a5e18e432a87a9060a20742638b4109da31ea0ebc041081e19540eb822f0e0e33844b8440f89d233721d2c733168108be32a89dd18da0e920ebc0410caa075c29481db14ae18e443788e3199d076e2308655074a1ea42308655074a331a0ebc4610caa19ec1d283bb14ad010600e804110822a6c0eb8997124e265415486370b66103a0ebc041003a076c49789b303ae0a9c3558917135a267c2f78841164e1ce20ebc22f003a01040ed897b107e195413681d717ca26220ebc01d008208bc0ed826d125e26cc4bd88410eae303435589ad159a14bc2968b19122e2c9c2ad8bc903ae1ce258cc8f7117e220c4208b270eae15bc0668289133e06a42d485ef18e62f6c4e34acd925e25ec35589ad10821d5c6258b2704da267c2f78acd122e1ce615d89ad125e267c2d480f10e72166a566c8f7117e220c4228b4710821d5c2b780cd050e0a2417f87ef08c62c1457644639606118c21c85628fdf11bc23684e71605076e4208a9b175e210454d8be903b508be02088410f261d5c136801d045e149429487ef125e26cc4c48503158a132c35580f7054e083c4d68b1908f2122c1c6896b118310ec0fc47ef8082210454d8baf0082210454d8aeb045e14a43ab826d0fde33b44818925091e2c62117c041003a08bc566892f136623044cf86ab122e210459389ad0b5217bc6004c078dca179e3ff85e6980316645f8c3a30d792fbe418848f057603c4607836b022503fe26d80fe91832624497801d0d56267c4208757054e29ac60689ad0bde16a407b88f7110621145a38b27179625ac24589e309a623045edc1bf0b352f2e2308845168e21043c98bc7807e10ec60c86e10f022ea2566c04110822a6c5668baf97d224c2566c04110822a6c00e87ef03b7076c4de89288fdf038c020422f8082210454d822f12622fa44d9422f803a010411787ef0a2e245a55dc43b164a050c2b547ef803a01041178461095e24bc15386ab10821d5c6068a6b01ee140c3f78845168e20fc3b38acd181a23dc47c88830caa09b455d866d05fe294417483eb19612b364d680f711ee220c03e8189118215ac21c8c48957723dc4418461066a2304303c3fb189108be28188411536038c11745178a06123c1f6c47501ae1fbc078803b090508be57589030c6a1aac49685b10c0e2482071c84105522eba020c01d0082038c4cb8927045e14941f68c27121d0fb629283ed130214cc2988995131e0aa42d686370caa145c54f840e8a2f20745578a6b104a2a8407b852511ce22bc19a86ed0dc61bf438e818f09ee258c245848113c60e74079851701be11da27bc03f156e041406180e6881f1aac4c943ed81ee265428184cb041e11e41c68aeb10461e541ce89630b6e00fc1e183a3090e03cc4fa422f803a1aac4c98b1b132103fe08d84be81c7038c07f89b30caa19dc55d801c83f316d462c40ff81fe19540718c5c81ff038c07f801d0d5624b458d892a81ff010432a80e30cf60ccc00e82a9045e03fc2d98637103a20945578b47140630f40fc42db917a314a0fcc6c503f103fe00e804101c608bc32a867b0666304407f422f8552195433d833515d6) (ReplayFast.packedGroup 6 0xa9c673813f106620b441b8757142e1dec51b8b47071e27fc1438c0d0cee06a406680c311be229c4bc8b1b0bea0b845f68c5f09c633f209fc65504da0a9c6738335060a2d0427684e909b221ac46f88a712f2175c2f18bed0dca17d43a58677108220fc3ab876700ff27fc66b8a5680170e7423b4007808208bc00e86b1001614942948007130e2bdc29488e3115621bc296865504da0a9c6738ce5027e0b8441987570bc21d7a003c6b1000e149403f85d713f603c4489438f803e0084145407f984e2452003c52f0a521ac4182865504da0a9c673807f071e001c419882d0eae285c14389ff181a0ba417380c30352048c3888749146e19e42fb85ed04050e3e153865504da339c18282bd071e2d044198835105a1d5c3c98b61142e280414389ff181a06a41e48033005a106c21d85b507890f2633a83350a5e14a432a88bd0eda027c30c848d0b4619121c7c0f70a4a134c2ad41d98bc62fb209bc1a90ed901fe32a826d054e339c07b852d0a52149445d887f11e623d44408ce5091a11fc4fd82e107460af407986450ab6168c26985010a0a2d0406f806f106611dc1058793071a0f244ea8969086a0ef2005c22f00820074005807f057a04dc41f84c7168213644868a4517dd04de00e8041045e002c03f86550cf60ccc36281370caa19dc2fa867b066a0cdc58d8041045e002c00e807f057a0c1409f8833105a20dc3ab8a17168e07640ee82e10e8a159c02d8b5283bb028404e856883b304fc41b8b47066a0cdc26c88e3148a1b8c4b0871d0e4904fe32a8b41174e13b426c85e310de238c5f64137803a0104117800b00fe1ac432a8915130e0b4c642870680ff1ac4182826d054e01fc377865508c219ec33b8b1b0bea04dc455841b09b22c943f48b40826f0cd419b865504da0a9c67381370e061d5c0008c0d117a04fc26c81d196821fa42b1413f91c61daa09bc833105e13645a0407f8caa09b41538ce7060a22ec43f88f3130e13643838b41066e0cd4419882d106e1d5c3bd8a37168e0a1c4ff8c0d018606a467e400b808200743588461045e0c1432a838f026e210441f88430eae1e4c59384c70ece2d845a08ba709a613b409f85e3057a01fc0198849111e002c01688950dc2129c4f18781114a0e6421d85b5078101fe32a83050bc6175c5a084ed09a62e9c257846104da277403f82e7091a11d4060828b03ba07440ec8a1b0bde166a50dc4d308ea030414581a90042191450a8bfb0c3128562fb82030e9623bc37249dd8caa0c142f18b4109a62e9c1368333066e0cd42468a1508ea22f40608287051607740ec86190bea17bc50d48bd814222f209fc26d10fe23cc48a84a708ea03043d4828705161b940ee81d10ffe1794585899c826f1ac432a86770dce195415e867b066a0cdc19986770d62277458d85f50bde123450d8833105a20dc3ab8a17168e23ac19a833706660c1432a82e10e8a28cc277856700b7016c136813f026e0a2c52bc2ed0352080a519cb530ace134c2768475142a03043d489d494372d045d384ed0bc62d7450acc0f10ad28465ec8b530ad5277632a867b0666303c48a438f808208bc182826d054e0e3c377c841107e1d5c2638cf4871f010400e86b10caa19dc3738041045e007435884af0caa19dc1c785ef0bea2c6c153867b08c220bc3818757000223ac3b5438f8caa19dc33d826d054e0c1443f88f3057a1234522864512d2168c01f86ef0eae1e4c4ff8287082e06a406182e115f61d7c1c78435078d1dae15389ff03523034182826d050e0cd419b865519ce0b8445e875f18be13b4601876a905f0cd419b865504da0a9c67387e110662f645a086e9197a13b42f1875b15ea2a8400046ef8caa1da44198cbf0eb21d4c3ca8417198108be020801d045e1a9c498422f8082007411786a70dde25f2369c2c30da51bbe35889af110e23ec46186ef108215bc38187570f2620bc650896d087616d44ee826d054e03345358c59156e0a241ca855d16062bb2417c845168e20bc48c82d30e7220c44b6843b0ad61e460c28790905f21145a388410eae15bc44388fb1186195413682a7019a29ac14487ef08c618c2377c82f0dde277657f89188ddf1ac44d786550dde216e62686788ddf14b429786b1135e221c47d88c3066a19d417082bd166625b421d85b50ddd20be35881da8f2303c424d81128dbb03c424d86dc8e730b0c255c4ab14211c9621d856b15760632377c7390b6a10ec06682a70fc2202430c8255188615b40c586ef13aa1e4439247398eae1e4c3af8725872a3162117c22f0e4a262c020801d0e7224645f78041045e1c9400e898b0e7224641698a448e731ac44d78529110e23ec153882f10821d5c5358c0d01f61ce44b6482f8d6226bc2948655189a19da3afc2a714d630344ea47398b6a2f2a303c39d142a0f52117c041003a08bc3928739108220fc42188450f262d845a386b1105e246416989af0ece221c47d84af08c21954136875f15fe313c4ee8a4512da2c94303830319e520be4d782bd0ebe1234322882f09a629144b6803f08762c941e2852516b520be239838d0b8225b43fac43b18b11ce632a8679189a1ac44d7472580821a9c00e422f808200741998337066a08bc4208843108a1d5c5b08b470e4a0a9415386a712321ac44d7875f189a2bfc39c82a504da1fd4181828b028e))) (q (q (ReplayFast.packedGroup 6 0x25144a4889d127a247400e84d3031a241446e89370c72206c4128a37168e16e435589430876074632a867b0cee15ac19b83350bea050c508418d89a611844a4865511a6227449e86391046206c4128795146e2a8446e89370b6e00fc355894308760f1462c8383071a0fdc1cc877f08f20304083855d0cf619dc5cf82e080ab19dc3558c50808700740038043126601544da818d0d6226c4153891b054a12ac418896f05b607444bf42db933210ec48d8055136a13a45a08837168e1e442b641d18d6207444d841df8fd215a20e8c2a5054e246c2538645095625bc4cc843b03be16e40e841df89a61634239418d926601544da818d0eb207143ca883916822664274897f05b6246c25381df01ae1f6216dc99909d224cc55984d3133213a44bf82db0d6226c216dc47313c60b6c2da896e831b24cc02a89b5133206344bf826d060a24cc09b891b15fe24cc2748b41106615bc625830504da20dc5a381370d62106c4d8418d926601544da830504da0a1c060818d1062106221cc7e90ad9106602a89b5060a09b414380c1031a25bc23089990d6226c421d85b5156626640ef8477168220cc41b8793168e0b6c2b6891b030a0b4c08a423999be2d020efc4d308e90636251800a80ab2664154840f1955010e003801d136e1a9c00389b7003a1aac00389b700aa08e44cc8933136a2fa44128b471036208c4f5873d103a2abc521897f116a225c47f888b04da13b426980430c5619640c64043926626c42d982a903be010c3d241df855223fc463888b03be0a220c6c46707f2301a021c0cd11fe231c445845508ae118c0c6843b0872010c4d1418d8ada059c0c687170e8214dc20a84190b32268a231c1a9160630ec21c871708c513b649988b5112e26dc48088ff1116223427686590cda29441f58c0689db24cc4d888b5055209b44d586d9018e1e9449988ff118e222c22b866d05fe176465d44638ada059c0c64239800e00743558999126626d44bf8be9103620745218aaf104a2d1c11c88b5055223fc463888b04da26c420d84d309ce19b417f828516061e94219c6591355106e48d88ff118e222c59285670ac625bc0c2843909320aec078810f01820a24581846a847322d415488ff118e222c13680cd026e0a2417f87ef0d5626c42d98463160a2b9202ac007136e00743558054845f12e45f44055800e26dc02a8525000e08e400389b51362266400e841b0a06198c5e7898d0a5608ba20dc007133224cc2d982a90c6e208c3ca82db103a2abc1368ac880ab001c4da89b700aa001c49982a9136216cc31b881d155e30f44128b471332106c5e7898d0866134c59b896f073a246c25284d3155e23fc463888b04da158c21c847701820a1c1448303035210d661686e08867001c48d801d091e278c5f7441b855216cc31b881d155e2404446826d0a0619b428182ff14a20a1c1cf841a80ab001c4cc89b512660aa44d885b30c6e208c3ca881d155e26dc136801d05b6015417f8663050e106e060847880ab001c4cc8933136226d42d982a90c6e208c3ca82db103a2abc5358c3d104a2d1c4db846111fe222c02a8bc712de106c0c4856709a60f2220dc88b11fe208c4128b47103a196c463866d09a6158c2198c2113550f26245847280ab26dc02a898c85b70e341ce87f512dd08e6613891a846b1d7c4e3422f800e26644da89b100aa263429389ab12660aa42d986371046207447f88c711163082020c50313c5001e00e80410d62001a0eec13f132501fe372874b060a09b403f41d987f61f3a003c041003a001c3538993132e04fe2eb8990800f001c020801d0d6208bc02dc92d0bae24aa003c22f00820074003805b0d6219543838305027e0764292852f0a5a07742748b41105a28dc33c82db047209b44168a1705ce08d417488330eae0e3c37189c70e2232a422c8c6f024606a464f41dd827e07642928cd283b3195433d883f098e2d042748b88827f1954383830504da076433d813f09d204dc4e28b40827f0a9c09f865504da339c383886b114e33920ecc2a7027e09b46738305108220fc3ab84c70ece0e3c09b89ff181a2d0417482e712f206a427685d70dca32c43a58ce2826f0a9c56f405b8d62016c292813703b2334c11c81dd05b72a1444a4239950a232a0eec52505b609b41828b4110661d5c2b7852d05c207742f1826d16820c1419b80cf0a5a0cd4371871d10661d5c1c78837168e08e216dca85122907761c78c8883b313a46694137860a09b4153813f026e229c27480cd16822714143413f91be13a40668b4c826f195413682a719ce14a4182813f168220cc4168757142e0e3c4ff8287181a04da09fc65504da0a9c673852d09da13a443581d912f1016e09f8655079220b451b86770dce0f2441b8b470caa20b451b867710661d5c19a833700b61ea45e284e919f1016e1e48837168e077432a882d146e19dc136830510661d5c1c78a170836016c16d80cf051606a421a839305c110d6637863085b7195413683050eae0e3c19a8337179a2d4c2b3405b8caa19dc136838f066a0cdc4bc8b1b0bea0b8437187450e3a0b6c02d86150ad1106e277841a83bb237c27481dc883713b42748bed0bea25e21e4c335066e19545a08ba709da13a443588df114e25e42f18bed0d9217d438e8677108a2d1c524413f866a0cdc182865504da) (ReplayFast.packedGroup 6 0x1316154830504da131414380c108ea11dc269839d168225a441985b715c1131615481c5104e18dc2d6899c894713e423a401d803a000c020c6b3008108d633b8b1b0bde266a020c49313e1007600e89310082000a071c5430a7e31a2020c85d11a2204200ec0411062007400180e3094608d44d944a38006128c2938831098913b60668ab6898b149431582a9102e206c51b86e7103a2abc61e88230f2a2d8452185b30caa09b430385ed0cf20cdc26284f70dde176427686fd09fa2af4334886d09560bfc09b88588ddf14943158869157a1bba27bc0a1013e1862276c5310552205c40d8a370dce20745578c3d04da28044128aa1148615643928c4b09da275437d87190956063c27b88948e4b229c4e384ab0ebe242a37ecc3d055209b450086550ab2026445589710956312c48684ed007e156a377c26d1402229446d896112be14c4625845509562eac5728908898b1184377848909891bbe29288110c57029405480610b0d181e292860704da28042ac862b12ce22dc47789770a6214cc62584ec8c0f143430380a50152161a303c87d0c0d1b9e32a83350bef17dc33c46078912181a36cc90b0d8b066c15d837a8c57261443e8abc8c0f143460944a38006149c41886550552205c40d8a370cee17d433d8335066e2c6c40e8825154215644b388b711de12ac37486ed12261c5c37e84a288c7118c31544c5804e00ac436850d08f5118e05280a9098a162a0d2c50d08e9010600e80030082038c0d2888511f22b3c4d941a58caa000c1548817103a208c40d8a37034a0aa440b881d0006118c13685250caa0b5c5f284910c0e2044315c0a501521622303cad1002a21c427e860709960654098446388c610de470886d1021026604c88e283af0fcc5f640e3935e220447a88108083007400180e3086e010440d8a3703ad10de21b80028c0f13f42aec5390b0910de21b852791f22214408451784da0c0c64f44378caa0aa440b881b146e19dc2f7887911da2042071c655135a26bc21b80e30cf510de44088f5066610dc48a819b09520aec1bd832914a22de4225858a886f145c55784368a2f20745f444378caa290c21b80e30ced10de1548a6b181a23cc43f88bb04da10dc1708bed17ea25e40668289035231bc3fe8a5a886f180c4ce401d8006007421b44ed8dc6271c3eb853508aa27541ca84dd08cd10de41886ad136626bc11ac04112da2074411881b104a2abc3ca8a371542145c27682a9181a16cc44388fb118619542ac803f14d6156c29386790bee08d44be80cd156e059c371871d031d08d601f8525091211fc24083a301ca0f14082843702ce08d22adc40d082a0f12293cbed086e0fe462c451780822094550881b146e20744b689af136623ec46188310caa156433d8677066e0cd42fa86e30dfe1c7425184ed923212ae0cd82bb092a2c8a251caaf055229ac0edc18f09ed007600181db0039118e248850d13c5076e32a86ad136626bc020881d1046206c51b81a590b614940d28919095230920d2c675066a0cdc55789eb16c216cc154888711f6230c32a826d0ab226840ed84b50fb614d40d289a883b714c42068415131618642cf8491039e076c14480cd12f9076e27c89e2803b00744208a9b0d5a01064d989af0552205a00ec6ad03b5000e00e80030d62010220dc5e30086178457a404389de0c2433040418082010c0e8c943035f175c4a0414987321e0437040558fc228345eb8af48007010432e80431292007435b8003128a195420d81d1103628dc0c686788007184c4a2865511a6227446a893d123a0cdc19a80550a5a19d417086e90dda1c9c3a682dd0836074440e88231486131c39e89eb0006241402482ad029224dc01f84631172302c20c8217035d118e109825882932474156841b11a6227442f893f0832118c49c84e902922d0a231c48b0b7a181a20dcc2f1239015632a805503a2206c51b8be083a318d44a2418d927e17e44a04055923a30bc4a24041808600744a386a70086251c4a4801d008201544a2893d127224742db8635103628dc41189eb0f2a1954469889d10be1aac4a1818d0a4a0744482800318ea19e2001c525066619d415d80f1090e0a8449f83a30005074649e843b128a16dc1d980f7007e12b45ad83c4831b10ec2db8635104a2d1c40d8a3710461cf432a8c39164a19ec33b84eb03a217d45f68255042e22e202ac043128a251c48e8949003a24dc02a82ad0d5624144a185b30c6a206c51b82db0caa31d433b4055808624dc4a289471292007431c881b146e063448286ab1286015416dc52516c506360218945127a251c0208939129200744a386ab12860634296852f123a16cc31c881b146e208c4f5881d14861954469889d10be31d433c8335127e106416d8b42883306f42cd42db8bb625020c6c639103628dc02acb1b128101060218945127a24744a4801d00aa0ab43558905128616cc0208937087606342dc8b36831b010c48e85b30c6a20945a3881b146e241444e893d129216e40e84041928a24f42528041127631d45874055808625144a4893d123a00740c68055126e0b6c48286ab12862cdc294851712750b6e49e863910461e542db894901ee1aac4a1843b166e31642928529071a24ec28184cb041e11e202ac9450caa24f446e8503127630bc2948637103628dc02a418d8086)) (q (ReplayFast.packedGroup 6 0x162c2c484d30a4a15cc5a040b5803a000c35a81d7066602d436c828508f61da43628b1d103a131c5578b4109a61b42362c6c5122d1da615282a906f6066c48b46d184da0c14363c287018211d223dc6c512110a162de84510d6a118c2cb80250092066c314858b04ce143c285806e816b000c00e86b508c6075c07b82a7009202d4013802b110a21b423d859709a62b043f68b40816b0a9c36381c5104e02d431c897a816b000c00e86b508c603dc02486c70caa0a143a9826d016a1e920a1c1c5104e2fa447b82a70eb62a84000803f07f62adc0a1818f133e1c642d786d113a902d60eb81c510722d0426984750182075c0e288391682209c3ad8aa1054e0cdc0018559016a1da237cc44914a902d601f82a7156e040c0a1818f016a1be438b47698c7225aa3aec4830e8310a41d8472f92d6259437dc5ad0c6d1b1e001801d0d6a118c07b8049054e075c182833304da15641c78c0d050e0304142805908ea143c285806f04ce0df42ba857f0c4a11fc33ec42b07610166153865512f6237c453895f0b6e00fc31c881d1046206c11784c70f2a28dc33b8b4100b22e7c26242858d6a11442de83d70c52187c130842b0c21075e00e800303ae031a0edc49f13e1075e3578cc483a71abc5fc40c7803a09b400181db03a60bfc06389b3055212244be8607092a2462063c0c711f222143548ace818f075c154826d05fe2fa440e8aaf050e031c45a82850352280452188970d520cd419b86550652199426984fd0d8e2de4426885310e22fac29882de8c2f028404d83c711b5075e0eb8a82894714c433b41d78a1a144427e86c710da29420e9c337066609b42ac867d118623ec44389b30e5e0aa45f48897103a208c40d882514862abc3ca89eb146e2a84535848912fa033414481a90c2e1bec44388fb1186195462a89a1158e180c20a859f0922074c4b68655078a0f0c20681d683b7007432a826d0006076c251888511f226cc354867d05fe2944288844f0b02162c29283730336189448b85e914ea04da251c33304da0b5c15484a305fe181c3a088fd12321ad4026c19b05760dfc110833102ba05642c5811508a201323a4c44f0b151d06354846304da0aa417f8607150614445288025004e216437ec19b05760452251c2a9066609b425186070cfa1cba251c2a9066e0ccc1368559060619f446188870e5e03345f4881d103620945578a3715420a240d4861709a6128a37dcbed05c20fdc637846c8c2f03346388a5b18de185a251c3330e5e033435a8655134220ec33b85250b0216142288185156e25b221bc26706f9105e22a84be83b700740ed888511f226cc56c897a84b302e406f41db803a000c20b8437055209643a081db18aa18da0edc8fb118614941548335066e09b42ac881d104a2abc55082870182128c4c585310dc61bfc38e8c2708ee24641ce8a6b03b625b212cc335066e0ccc32a830306020bfc37e82a90c26156437d88fb11fa1cbc07b80490b2e25b42db803f0c6e208c40d88250e7a1e5451b8aa10ab61b8c041871d0ea2063c12c8107050222e220bc01d0006105c47d874111bd105e0018417086f10dc4be4417866600740018741082e304448c4417855223f44618335066e19542ac80f70092165c4b685b7007e18dc40e8823103620945578795146e2a845358677082e1b8c37f871d03b51d063548a1c8e5f246435a86c48e4f099c312459788a2165a37ec8c3114e1bee35487c08ddf09640f0467d8d52199a30bc6fb0e32039c0c78100803b007403f805a8c0f033457584b989720a1a106c1a1041a080a2ffc5b10c6901fe001804100fd17460668102877f1f3c2988bec838f19543b48841077d01fe00e8003038e174403f84b18bae269a03fc3050caa09b415485b3102e2074411881b098e2abc3b38b61146e2d042f1838f050a1b9c54a85e10bae06a403f82e7142a19e203fca9504da0c141c786550cea13dc57a807f0e8612c464545d1860a19541368559135a22ec43f88f305522fa444b881d1036131c5578767146e2d0454a83fb0dca1ffc2f2822f077f0b9c2e88678845f20742638b410caa0fec55782a9152a1d9c19b8bed0a62323c33e41c7803a000c11783bf038e17fc15383a48bff071c3778489060a09b44bd8137074b125448b41c7860a195413682a9102e1bbc40e881b098e28dc5a0867b0cee2c6c37384d3066e17bc30b81c719860e921dfc655135a22ec43f88f305522fa444b881d1036131c5578a37168219ec33b8a9507f62fb437285ff19b108be00e8655000608bc1df867b10822a6c2eb86070552269a1dfc333077e0a9415482a7181e245a1dfc335060a195413686ef14020a1c60680c10dfa210441f8a9b098e1d9c40b8b4111ee134c54a85e10bae01fc26f83be8dfb09b418286ef050e030419a83370caa19dc58d85ef0dfa23dc0e38817074a207426384750e4b134c5a046fd8bde267c30bc5f50bde30341368a01066a16cc40b881d1046131c39e8b41152a178430b86e117da0b740168c0a898b138c2728bec874b23dc46f881709be0e920e3c9ff0352303447b84c5102e071c40e872f04da0c1414384c70ece2d0454a8c5e8ddf1d4c0e28a37104e2c6c303c817134d131604d809f11ee16cc40b875d03c908be4d684c512f208bc154830504da0a1c09b80c1122a149e0cd82bb1861) (q (ReplayFast.packedGroup 6 0x5600a88011112006c442802b00522bca013c02700520adc149401b803621e2012c64b0cc1006e00a84fd0f6a1b1c3fa802b0052009431b88811046206c41289eb146e2a840e785990b3621f42ca85bd10d20e9c1d4801b06660d1c5b8888c803706ec00a87910f8e214c426802b004e006c14d82a3057603943e2803f0206041406180cd0d7620340c48477091221d20e7c025110217a443e85f9111a1a7c58f4025802a00942f2888d10fa192c32b88010ef2152c5a44025802a00942f587ca804b1ddc1a3801509fa1ed43638817104627ac30987f50c6600ac0128029039e10bc2cc859b074606ec15188710b2a20042e68b4908fa0f420e7c01509fa1ed436387910f8e205c41189eb16c2207455787f50c3221c440086970b36199c0e782ff062e1ef44324777802a13f43da86c70f221f1c40b881b146e208c4f586130fea214c426888d0bde01fc54f867702e61fbc19c8777105e020a3f7c01509fa1ed43fa87db846e166a3c8c02700520ac414946c7854a0aa43c845e5802a19443e544fd802a0ae436380190fb618d441184fd1172171443480150f6e2cf424489dc89fb005415c86c700321f6c3db8635103628dc27e80f1053a1c34199834710ca223432a8a9c89fb18cc00a88b50f8e1b1c00c87db0c6a22e42e2886d0bca207452187c509fa12b22f2c2b90fde179442c47ef802a0ae445a87c70f6e2bac41186c700321f6c3f78869138a277643a843b13d62d84012802910fa17ac5c686188d8f0ae42df86c6938b005445a87c715d6207452184fd819a21c440086ad09fa199245cc02b0052165245ac0270052225e1598292911f102c21f4889803221c600a85d70f952186325881290bb137c326866090b7115426f846a909310ec30c483b89d22d0241cc48f08ed20be20a8598904f16fc30f47ff835632e23fec5ed16e11fd62d688788fdf00ac01485c50b291fa635586668edf1aac510416982d21f3a117c455045d0c3e364876f061d1f6e2d288788837193c20d422f819a08ba3e0c59913d6208c4df47a9862e0bd23c8c88910c11e0e18882f48eff090c135476d8caa0cdc5d144fd802a134c27e877908aa11aa3b5c6ad0ccd1da622a8ae48cd31ab4334472f83920d0c15046d1831615b2363c025005209a40fa46c589261acc55845e5804e009466845978c16164e1ab86888ae71a9c3324425884a133a2aec48908e9156e06e829088c70cb4197806e877f11545fe421f85ee087c17e42318462068c10043bb86a20bd2179c2f312a10e96474801713e90e3e15b829a828700cc4ea8142845f0c1426f81d7850e291c23541c58d361dd20a1c41502e6271a08ac0c304e20a1a05ac6b1198902ce23a847702ba2a0202cc593080901360eb801d0006013435a8059074a23dc4418305066e19541368559054e02d406681370ea61d6c0e28a17154220e45a084df09e213cc248896b007e2adc081818f0e2e1c6438589d5016631fa05ac48912f5016632a8be900b2323c24a84891215016632a830517d220741368aaf071e206c51b889705521564303805908a212742de861f11be229c2f4822f0ced013600e800305ae075c32e80b50d6a118c1998143022a013448b41158286007400182d703ae197405a86b506660eec1df88310ed2045448443bf855217921ddc2a90286007400182d703ae197405a86b5060a0ccc13683bb1062156c1df88330eae2a6c1438b1d01821bf4484455b9216045615d819b06fe0454110855a877f0aa41df81c5104e2c74397455b82b20cc21dfcb41060a134c154826d0d8d0eee00e800305ae197435a84510ae620cc3ab89ff034e0a1448582bb03360dfc2c5822102ba0cc2142c5bd147d050e00e800303ae1ad4231830504da03dc1538049050a181c0668137110a1d6c0e28aa110722d040a184d309be25ac4c48ab7030a1572142c01d0006075c05a86b508c603dc02482a7060a09b4142897b0b2e25ac01f83bf10661d5c3c989ff050e06a406080c3077511ee2988ac6877723dc45f888308ee0e344cf85af07860ea41d383ba877f1ad423180f7009225ec2cb83be850b007400181d70ab20a1402c43bf9682134c23a815901be02e424084830a7e0ec202cc3bf112e21ac02c4285803a000c35a846301ee01242cb886d028700741428002816b075c00e8003016a11ec0a183330d8a19546484143860a0cdc1368559054e181c0668137038a20e45a08491028511ee05a8333003a000c2ad847b0d8b1ad4362447b83ae0ccc00e80030da21da435a847a8ed30aa4182865504da323458e46d988ca204a368c2a903ae179657785738006007435a846308a22d04269858b0336216402482848ab702d40eb8305066e007413680030ab203dc1538607019a04dc44288f9038a012441c8b41050a050e0a1896a816b075c00e8003016a0ccc35a855b09121b622adc559091225ec4358897092201621dfc2a7060a0cd419b86130caa09b45f48897103a208c40d84c7155e1e5451b8b41071e29ac1fd83bf007e16dc2b986770ab616dc136830517d2207455782870182131c5a083fb09a60e3c4118795112e11e4661838d17da00cc1e145738b6e00fc5cf8b5d0bf217943ff87830f5610fc5d443bf8caa236c452896517da0efc56342858d6a118c32a84510b7a0f641cd861f0c5217a4133806f0332) (ReplayFast.packedGroup 6 0x184436486980c221a242cc06110b1214e03088528ef301843bc484d80c22132408c06110211fd603087f480930184024404b80c2012a037c06100dd0c3e10c830e959f1a5c52c4acd857e2c8a565c0610a0a14040374ac997c626fa562c2bf181d2b06344887505450c660308318957f175c4cd4abd884e134451884c902f305440bc4abb9752305c2b5450f80c2142c287806e95632ac44db864d13192ac6324865313152a7603080170f652a4e03086a710a5294607982a282f305e452843d3808e0f4a546c19b0b112a1630486869507099c1c04a8180c21c9c4344a7980c2188430f8267089e21a4426866e94eb000c49a4a6f83922b52536c49308fd295e409883f0d01295611182f4882728dc3bd867b0cee12f411d841315b90fa61ff83e894a302f40984a4f80c2005c01b44639286118c49f4a49973a25cc26f8980948f060443a4a41849a183251cc061002e2002519c04703e921d6125851c8c0f03d4240451d80c221d2063c277018d013613b804c80ff073403f45198556181a00ec6710039001e13b800680d71464035851c818f19c40634431861a10c2026c1cd009901fe338807e9443195467d401d84ee0072401c64f100528760108b028e0f193c38340078ce2001a50dc65117ed1aee01886ba845f09b41174a19813a2d4a508c87716b9010e327804281ff196c07f49f58cae307a23dc65308f51cbe15c872e834b12240d249db9336175c4ce43d587aa10741ec490180c2005c3db48fd80c22afa47cc7090f8519ae18b866a91eb069c1c6859491e30ac41a3829a91db0adc14848e9953617fa470c5290cee21145a388d091b319842b3821911ab04240a048d18a5213642b148cd81e20ad414f486581120c6a42ac52d15191cde2dd8a188d9f14b456346a9858a0a3a34ac2d50c891a1634d8bde8d070d1c56a462b862e19b22c8c6cd0cf115ce1fd83f50ad907ae1608b86821b1494398867681d7139427189d4815313cc33040a789e20e5423340a5819a0a32051ca3916e1022614980b910c9021e1558607019a2b2a042c1890acd019605e84ca80c70a8c0f5829c80c30214420806311fa028c59d88f500c2021c474806511622402032c06501120fa44788ae91635021e030885511e2018c47e8089010e1a544808b1b0a4a284424880f30c35021e31589f5010d028e0428841014623d4030806501120fa4478806311fa199458986a9120223a45748b691481028e030806311fa19b433285a311da15cc47c8635104627ac47885eb0b3606ec5ba40878a4a2ce448040858ae623e454d8b0d153615cc47c863511da018c47e857311f202a405380870112169447a87370d9d018e030808500c61a0c42a80b9090102162b988f90146233404282a505560ab446a8b5511a1021605188cd0d06018c23a88e1010e021404480650d0a0fa44ed40a3814a018c051810d01d22152031c085010e0224341806507d213245ea88f10c9615cc47c885500c6081c07588cd143618e4342881d11c2131c244848b11d20ec426c84870cc202e405e82ff08f20bec2c888d9052a2d046644a1b90aa15cc47c80a70146022415282ab055a235446880f3036a121c0fa85c507611a1622a84df11e215cc47c88ed0152029c31c8a5b103a208c06080cd1486131c4f588d508ce21742eb83f905fe086447a82950b1e06d431188d10bd216b420c859907062c02075c49901d6186a341c683120219243424a1585720a72342c57311f2240429280a9014e021c0448b6911da184433b8841153618d42d18af08d0729e447a8a150d3e1a0c2d1857311f202a405380a50c4a1a14478864b0c6a20742638ae70cc1285604380850112152c2a08bd509b223a234cc0fd0acd1a0e05480a70c461a0c31445738d3223d447880610bae15cc47e46998b7602a405380870112188c31486990c21284605480a501120194292858311d20fa457449f58a8218aa4eec26f17b9276e2648bd4938b0ac414849c388d609ec31c431b853e030c14e431986320c6c03745f7845a17da45cc6610bc20c2457a47af8f5e211245ac45b185522a618f8666911b11544e1477188a212742c04431860a0c2c19c877115e905065eb85630ace10c40a089d691131aac442c2690c51220627c855c90fb114435a858a884b109426547c5919a005c3e244638bd6250200ac01508c5038e00a80e290f3005453740b3802a02ca43ac01518d1023600a808c811700540454037802a00da40cc0151031023e00a808e8073005401c4871802a22a201dc015007521b600a8b7a90d300545bc4865802a2db242cc01515b1214e00a8abc909b00545284811802a2efa3fac01513b501be00a806e8fdf16944ef47e9802a00e401b82b1053d1f1e0a9837c8f77055c0ce4791864e1fa23bcc01510211dde0df8c7d0b351b1e1a382b905411a963dd846c8c8703d414e41db8d66076a30dc3b1090d13f601f84fc8bcb17e45b844fd874e0f0a1e8c6930d1509262d18a08839f1a6c32041658d4e1902084c16502ce19ea033c68f0c361a2a015c0cd10b500a615d802781e21c3200dc0f1092a2aaa00ac02b0052165400d8885057a006c44280670b860054084802717760d1c001886482131a942498642818709240e54067802a006c4428067057a1a9c14d829d149e190c0e58091047e0dfc08484930339)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b8656c8b3a93d330b433c454f8a9e2a12454c8a90cc91ede62287b7063f149401d416f82de18ac3fa831f067632a452a47b78f96321c3db416f93d205bc609403b806e00ec2434abb87461d5255bc9a90eaa26ba4f4c16f185a2e7c2d1833b14aa04bc43d82fd043e1494103824515c22eaa43dc12f13d2087c17b84d1159621ec0ae83ff0a45295601b8b5291b30cec17a42c7858e2bfa46ac0170fcd21ee27d8c208fb31254546461b94aa06e22b0c891090d07a6527861a82df05bc0f485490a9a2c641a687d9025e2e5c52844c5867a323a0b7c5a30b1a16fc2de8b9f03d2149429c85490a9a32ac0b7899f134e13140dd87e714a20d3400b416f91b2158447588b310ee26844948965133624fc4c789010552089c31d8b6b103a206c41284c7146e2d1c36f867b11aa05bc2398479091e030452f89108ac323642308635103a208c40d88251536131c3ca8a3715422d1c33b867b158e314411d818d0bf222dc43d89a912ce24ac4c88a0d17ae23542398479091e03044898a5f007e2adc0b78abb138e15844ea830b0cc1235633d86770476134c56586610ace082c46a48d991b2220c45f88f7133e25ec497896b1366269c4a2899509d217e42628677037a210441f88450ade2c9c2638b4713c232745d38c39074e177c4e648d98c6a207440d8825098e28dc5a386770cf6314411d818d11b217e44598877134225d44c786df1892326246cc67b0cee08ec62888b710f626a44b38977132213a446c41e98b7a07a4589cb13194532ae158858f0d8532a609782f6994700dc2434c7398e617921b2c44906c9327e44884d1025e00da0f4c89103d200ea64ec99f1622269a64dc96f133221244d840a38c6a17e40514c9792e610ec4af4c958d4229fa648c57f06f9183e216860e991f09841be4c8d84d20ae41bb4c8b85ba070a5d7cb9f175d32266168676985f182c34f8c2e990f17e4642c65116d5311601b8039188932062928b6a98f331e44bc4c7f989a0c6a619c5ef0b3d10966198425177231f6049813098f70af440f4c79935e13a44c94c499892268263bc47f18eb0e8c5884c2b907a19825c7c2b906f119f6615867d171d31ce2fc8b11161619dc0198237082a05cc03c4c6d8a3a293c1504a2b8c6a28ac62c4bfb97f6300a634c9551616254a633c957003a250a632c955003a2502631c0bd006d317e4ad895109d2253262ec2210661316e1738c5582d6048a109c2130c31080e17682e90466080a623c64f188d053e15c88188297053c0a54c53932227444c747c782b21f1a5e3c0cd178d31465ec88e6989f2f1c0a38b5e97c72f8c31a44b9897218da626c0b9006d3126274898e988f0c141764c45854a0a8261bc483017221c2619c4c9099e30c60be813095c319dc14d8841054a2b82617c2610c4930b661685ef0bda266a616c99d0bf22692615c54b08fd30a60bf8a4e915322a43fa4c2392b22d044a24c2189fe01ba60ecb5b168207425aac95516aa256a1b2c36306ca162260dc94d12fe007449c4c19856a0a4a548c24d1521305e353877486330c6414a4b2b965617920e3c5e512a609b418281c697df2fbc4db4c1397ea26da605c959136a00744a24c09903628dc33c8bf4980f25644a2826d05d1300e4ad89b7003a251a14fc089053d0006000885698032f2c5fb8bfb83a200745ad4bf7800625725fac9ab17df175c4d84a039406218a5f5c54917c3005c4384bdf890211fc079803a8033005c00c443388662f7632a865112a910ce219895c826302ec09848ad915a256c32c89a8975712c44d94b9f973e2eaa5edc83d0caa256a5d5cbab136d2f3635a8624826305340984bcb8006256a5e4ca370bc90b8e13682e2978f1a9431a4bc5909a19b25e0caf1177f0ac41474baf936e26a426289a09757192432889a88ab70b1c2ad4847908e269a5d4c28f052a0ad407048a39146244a5d1c65109892e7e324864b135512c625889ac973b07444a34a8d8d6a2a325c6c2ab15592dee2418b798e8212022fec1890ace05c408241bf837e17f42cd46ef837a1bba3a4c6b50e912db612e8b6986860dfa212c4251772133a3e8c47901821f4257fc06f15e22bfa53ec45114f92d9e1d8847e84eb09d43d2483981ba20e208fc11b023d2d8e2aa85530a392d7649385b313252d6e4aa8b558bae255a5a9c03905452d4607882bb05412d360e482a281bf11dc41580de968707241504b3d8bae26da59dc33b05ed2ce642686669647054c0ce4b19802e1f62589c0f3090d2c361a288fd05620d0c527829e960b0c940ce488f82b603821e3c3c3111e0f1a551c06f073e11ca52fc2ad007e18f45518102822720c4089456994be15a2581c23f04d52c0615d870c8c130d4c3448609149d2bfe06d829095ef12a446680f1181e2d9c42588fc95e30c94191806e95d3115426a8a5a95cf123423f4adf8cb2195c4a7419383260d640768182898b17e45a88b0a89472074263830504da28845a040eb8cb6207440d84c7146e1b9c07584c50bea128a262c3370bc6196c26286e9117103ae40d8a370dce207426385e30cb619ec54c85330dd2271c07588b890f31a5c43c4add8cce1a5c0014ad9862a0c4c0374ad587ba275a568c667063e21b2517c33b053501862578821145d0056030801481c70184071487980c221e2059c0610165005e030801690db) (ReplayFast.packedGroup 6 0xaf40338641115a191424d8b3300960dd45c1c31b157a00da1bac1b50d520dd40fa4b5b96b616bc2d3892c96b725a42d48920915b019c3208b33039e1ac46098b5b115a256c4d088c311f6265c4a389af12da26a421d85a700fe2e2461689eb164e210c4048c890eda1b9c30c82130a5a2e0a5c4c75516270e8c5894b5b80ce190435881cf171207745ad84e9107a304c0e88c2d183a20b451b801d0cf22bfe1998afe9713019c32086b117112c5e0ff8af8961b06d4354424386d207ca0a6c62904861842070c0bb029a038234ac49b0d2927b631789ed052105e6200862880cf05e45498066957b03cc18d4a418006254a40ccc3f08cd05e6033881902f11a1e404861882f3290403385c30b821a1c0bc8c00955726bc2f789b6903f0b2440f4a9d985a17ac4d54a4180ce225e2e182b702d1206634d8a7e8d0f16ec033467d961a20620bcc493155611fc44884c902f213421ffc1b5112d0f0e1ab868e83db024c048860c80cf018c64a80670d0e2a7452081ed0b9a0f0c52a80bd162e13441ff84ca83db1a1c03380630b8a2a7452081ed00760ec433e8bb3090d07b63438067153a1834121824b012229042c68c39159614142e28c270572012c0ce81ed06ed2a7634380630fdb10ac55e468796e6018a2b0c26306ed019e031856100cd196666483051539158634f80628a9f193c3f641e98cb22f5a033c54b03d21a1c1e1854f00ce182c61441e98a961a1c2a780670c1607a42a5817f02f613441e18560989306642c34c45859e0dfa61cc4cb026211e2343c54b0d0d308649a82ab120d302e32a8bd083db088c11081ec82a7054c0aa8290880b0f6c2024c098162034a13acc3b04ea273a5fdc3370d012f5e13687a497970ca4337433d95b20cf41be4765971a03343b2881c972319445c84bc985722bfe414814e95b72544136893c9533028404e856c94fb1cbc00b4853859e066c1c04811805224d23f3c0170f69005600a866c8f6f1ba42b5843d8f4e10f2179c65505e5040607281008e5b0ac41d78b0d11d1198e01980310b3902a618680a887c71e743c442df882a0e241d542498d6a066c53e423188a212442c04187846217520b7c0e5020904664ed89a0818f28dc644406592a617e44aa406380c609240328063102226c44d189ab0bd6214c3568999136a231c44588ff0b4625240b7895d08662fdc13681cd0b8a25bc21d8635103a208c412876716c227ac5a385d91936084c3aa89d1075208ac12b874d0e9e1ba44ea83030232061c17481730ad501960b780c700c6168c2578433185a01944cf89ad12b2269c42986ad132a0b7c0e685c512d610ec3318841107e210c59386eb16c2327458585d90c32084c1d383a90456095c3a6872d0f36070c1f181ff0ba9198e15c8c2d086619e419988290fcd0b7e03280630492031c0b78c0a80cb018c032824985620c9c14781b70fea19b2032c2df018e018c0b78433049227a464483330a4a168c3318065029d198e42985070fea198c0d98263044a28543db8209012a2c5a16fc0c702de018c2d18a0910a61ab421989e906660b7c336837111d320a452a42df886632244f48173185a134c3fa85030416319c60d8c650006218c45088d712a624d448f89510552205c42a881d104631c452189eb18d2166420c81bf0d760b7c22b8383189d1eb63fd8842818f2044031c0c700c6304a0e3c4f309e22bd2031c063018e2eaa031c06302de2f6c06385a3038e18d440d8a37036a225c4f48333189a28520e3c1c700c503a60748036879b23a442043c3890e0f34240406382de031c5ed8bfb0b4617145aa8063039a30b41e188c311f626844b68947135e0aac48c801b132e10ec4de882310362d8451b82130c321b9c3b6885517050f0e0b780c717b62fec2d18063054a18d4616881b181228dc1998c8910520c7a032c0651429018e61685a30c6e206c51b867906662dac292803b01e6018a0ecc4b50f5a07620b8c17107851fb6182826d05cd10fe15482ad12090f0e0b3810483b30f0c1e283f3087d031e06385bf038f0ac40b4c58f18fe0a4a063c5a302de16fc2de84af018e23fc44589b512ba2fdc4db89ab1266252413683050ab20aa425c8637103a131c5578861168230f42328a9503b1031e45684af018e23ec4d089b3135224c44a38bcb055215640e38636818f031c4568169133e269c497894512b2013400183050bca14e441f84cb0ece045c6034169915a12bc0b488d3126a250449f80030ab218d40e3c823103627ac51b8c7282d318d445684af103a208c40d8a9b098e2abc3b389eb146e071c0018b410ab20fec3f68169119e31cc4954169860a09b40268c3d055217945de867b1532280454a88ef116e05a20e3c81b146e208c4f5881d1536218c46b894b12a6247c4aa8c69055217e40e38b1116d60e8c20a83a70a4a05cc35d8271090e218407280f10162297c48347ed92522bfc4cd4431854e040a063c4d3018e26d44ae89b7126625245a082a90fd9031e21889a11366256c4d48931128e031c1548adb0bc910c62698431133e269c611892f128a2564416804d179110c626984af0c6a2074411881b1536131c4f58a37185610c4494899b127e254c57fc04d038d10c6456843111a624d44a080030ab231ca218c30510c6235c48f8955055217e463985dd037e17945b5852f0861)) (q (ReplayFast.packedGroup 6 0x9aa2a3c54700692aa663987e095470ae43864a8989aa263216ac2d509362e1a530c5550069106e297841a949f25fc4b98971192e234251ccb0306fd06760a9819c8c0b181419a867892031ad4624401786960d2400b48d58a1e2a8a429c3270ed520364b1852912dd0236037851b04c6214a045c08b011e023401a480195b20cfc1be47e9833612a445e47e792f6137c4c447cd81c6121a3e2c48908fd1ece356884d06f51b1e4d986cd1369052e1bd837f0296317232cc21b04d5155e15a8c0e8283050411dc677047619ea28ec2cf151111a62e181ce86b30d6401a44238592292a18ec50310f500ee18e8468806b005c480401987e6119a00bc017003214743d940198076235400c87e70b5a005c3f48cc9055218ec40d8a37006a2c64211804d006a179458c451d949e147427ac33b05450e965318002863f195c4094035802e00d4400803b11aa00643f385ad063e203431a881d148604ac5ea8a4f0a3a005c3f487790aae33241d282bb077e1f1201ac017063e20340958bd509be2d2c01a431f863e28e45a58a4f14c213d201ac0170f6600ec46a8035103a131c5278b411586332227ac03b11aa00d440e84c702562f5452783a500c22b0c32c431f949e1a5c0a7c347158102963e683fb15ea13d410b80a4803300ec46a831f029e006218fc03b11aa18e40a7c81b146e1b1c58c8017029e0cec19987b30caa0c7a363ca4f0a3a1b1a352cb8d019a1a92313c2690b92189a52ec2690d6a2aa2438c2b903e51ed615e8557868e0a8201dca4f0a3a2f8424980170f6a0af4150803b068e21ec2ab46af8d5e127c5fc47b5891a21c201ac639003318d42d182a5002e00d428e8901137a16b400c8a5d0f690c7e00b831f0cf5330e4bf84e9136d31de4f58c76998318bc15582868d33115426a86390d3211aa65fc42b07ad32f609589848f0b238c09588fe81a3131c521864d08aa21742338219028a0fe457a86c900be1bdc3c28cbd197e034413f8812997f003c1cb4cbd94861154233864d072232f406880af102532f652189e101b6273a28fc0690a3d32e64db85291315173e2e784bc996f1c240824c738f263162636c85b11f323e4083468383921a0a5d4c48d03d527ee328865313091d76246875c81bf11dc06f80b90ebb1d744fd436b8dba0dac6074b99836e01ba5b9c3a70752272253ec4db18e5065e524898b132e13544be40db84de204a06ac0db16e629f406a80e9059e2e64531835d0521036e07482cf01b6065c5cc4b7381d20d1450a4a7d81d229f42e282cf16e6129407481b514661cbc5d4835b18d931161cd83d881ab03540474b73808e0b3c07481110073035401c88cc96a726b44cf89d1134d018e095806294630254048825d03e623f41bb49e5884210b42c448ad88aa26323f6c32708d11f2e2ee85df0dc1152e2d287548847005c3e543e983223112095c54b02560fa43f68b7287d304ac2a588ad13c90f0e4d08b41127d04ae2a583c30076108c07a83e902562d4a211c17f02f6108c518403b802e00ea45cc12303420bb20e3c5e3038e22e2659c5a50b3532c606a83fe995b06d42ca4cab843a081a654c5b10b662482651c39513ad0f0e2a58357012a02441e1887514a2023264fc98f0b4a264a64ec957137a254a64dc98f0b56258a64bcc9712f10ede1db89650b62267264cc105119531c63dd837c844b099411244238846134262ac2bf008e097a5dac1b303dd108e21183e88d1f07b434748bd859e2ed21fbc18911790fce1fb83f30ac51a3e0bd868e88371ba420d4c2998aa0bb21dbc5a50b5625a20b7c3a3076e05ba3fbc2630fed2bf62178afc98030dec62e837e96e7152c5b94abd86b223f2345c4a70d15288e34d8a228f5b1eb42ea46cd8c921b3433b421f843e0bf2536c6a70cd523964728998915b109c268812f011d21ee1218539115a14e4614853914da124c64f8480905308fc31045918c921642345c2d5170d19f61a0868a8487090c2a588ad18e2152c1a8887b0075090e65080b5152600dc456854d0a920af41218abd0cfa3002121c2bd170e29dc2e1849b08fa012c3978c6d0a3a090a0aac261068605522e3c2d10d62171a01bc33b057a20a401b870c84bf097c0e481f2991f03340834c878376069c0f84b5b96b6267449485b512c90fa626883e9099505be0b7848696572cac588415586fe0de40aa819c98ff0b7c2d048498d62288a323c5c10c8d169e2d38848969714745278b4a843f087c103435586aa1a2a275c4eb18e7062c2b34c718d2222a2634c64f0caa26da5a1c2bf1685313e53b8c1a988f02d44ab4beb84c606cc51940cf819e13ac23546df819e11aa300c6010dbd22e62f188b897b315345f54a9d8ab2001a540c61315390bae5ec82ea8827194c209414197b2050245cc64f11710dd61588374809b19c4026467d856219f252fc5b714bd13f635a8a8088e316bc27e407f84ee01fa212c471084929963298a6495ef0ad457b4a798d6a29e2620c26d188d0b8e32782e28327151c0c94b6d85722db2293c4950a4d277615489dc97971aac5e54c3f856229ea5edc67117b530e613684e90c9e3102519c2cf146507062f981c10b3517c62f889c697af02b410148ad97ae1a9c4564c29892e2f7a5ebc0671445114e3148bb108a507a614381e90ea522b6456849317bd2ece0798036915b) (ReplayFast.packedGroup 6 0x61c2d046078a86181a1f1caf907c60eaa088c0d70221298624c804718aa2ca40c88c25083e00d252ac55314c1293635a810a8287177c5c885e502862c42525c4e517491f4e1a385570fa529163108a3b97621842068c4df01a128a6133850e83f707ec57c4a1386860d1401a48e18d6a2bc41bd83790332099c037482f8a8a1a32399ca8d185e151236ecac70c0620ba345c109031d191e31a8733015118fe3018a2c8ad3066c35a851c815b1ad44424067857a2ccc623894b00ce01044a8406792aa0af44a98067129a175c4ad887b129e038c4ae80ad120e11a448f803f0fda24d456a82a7019a1f0c384810301ca28a2071c4d511922de2033c95303b60af405a8951148a255c4a5843b091a31ec525895d12b6038c2f7806711c2253a253c2bd03a910ce04583fe86ef0b0423442d3871a037a056c2d3015a16ec50940ad92a6255c1bb894d10f602b40e2895c815b253c26a82d30bde23242948bff0cee252c420883f0c8e15bc26387b10d4e02b44ad437792ae0b4c4a98685094e1a2c522895d129620c42f7843b182e256c0718067129e14a426c8569030a1b720e4c19b05760dfa0b0c5bd0c3d0516219863e81c7256c1bb812b1041036e46688f90392038a056c86308aa1354235864d0cc2051423383f911ae086457a870b114212fc05680bd024205842b387df01b60c3a3e9c2690d3e0d1c56184f30fa605dc58244f3868e2e3a065c4f30196296a4ebc52f0212159a042c52f0109034652180d110b510ce0958432939b0d0c1a28bb1006905b60b68173180d0fb625083ec91f3125461246918d221a22347c8f908d518164cb843b135d0bae32482ea817b007c05e441b8c92106a0bec633009904be0be868e81b31954302408b81b2022a06bc0d7011503ce097808a817702ec04540ab8156022a047c08f157a23a2047cac301e6023a4e5c90b121a217448c49c3924a137c49148519962022a3fac31f0b5a2d5a3dbc9bf0c6e16b449644dd88aa13741ca8b5e8da71b4c48d436b86d62452369c909121e1b4c61a47398182216a369c90f0a522432322c9b7135e2aac51d89bc8b0713a4576441b937a2c8440e881b0a5a131c51b86e708350fae5758910824f049c045437798d220f44ad415782ae0df210ec19b0952160a10dc21b12860c9c336821b12860c9c1478853043a06dc436421d92f2086c4a18a7b09a6030419389ad0c5e264c1728a5b0f72290c51b877b0fbe207431a821d13ce26c210ec21b128629ec193828f043a255c0ad84d3135a18bc316876d072606dc0da87f500de24b44c383eb055a16dc29480ff04761b4a10ec0c1140a1ab434b899313620cec269862f0c5a1ea44e5821d022e1fd4436898712f214a455a421b935a09b44ab83170676025c3d4811714b21ab434b89931362191439c821b06ee303c0ba473989a618bc31687f510da261c4bc8529082e1f242b78a9b1385191613686448da723cc45d8a190f6d1916315895686d71b4c39c82d30eea170c418836a8c1b1acc3ba43218b86001a09cc0dd1831031e08e89d6817b12fc25e8139070a273205cc83f0cf5019e3228a93025616ec609887b0c8a163423984d308ee2a4c09585bb148a0c842d180b900ce14945ec80df06862d440dd80bd183a2eba05ec5bb017a031c41640b986761c3405c8a54864321ec322858d08e62b2c1918850863b263c5268998817b02f40958b9f08660c7453640bd817a07b644f8b01135102f64fd863f04461a4405e413395a2199205ec3510cfa1a2421681ed0c1a2b0412383bb05fa0c8405e813293f727ec4d5865713192f2e2eb898484a7094c6518c5896c7261c48a8943045e255a542c55315092c0632b898a95132a244bf4a5194a2022a579c52917212b7e4888983131e2ff449f4ad5929e253448383bf1269183e5b1860e95a70f7c56a458b8afa162a304c511109906060c086089507258422a895e915b249422a89228a3701b4034851b1795024604980910c2102fe05f808a8d47257413689488c7f2b7c4aa865b13090f3e456897e84471a8c2dd82230c820db433342238b761a8c314863f0cca199c2bd817902ba114c03783cf04462bca414c24b105121f634d86d68f67066c35a838082ab02440aa410b8b2e2fe202dc05b123a0aac481810b123e000c089c3471821042e48e833b054a0aac649405b923a0a94155810b0d5a24c435a805a8217240c0cd891d0216044c1bf837b04422c0c14d8113868e0cec499801d123d042e481819b0216162c07881128b172a0c43441139206066c5b4858b006a112408584d3123a24c4089837b06660d1c19d8933123e2f6c5a0882d146e19ec29287d8822724c4481819b16d2162c01a84490216134c17f811306660d1c1ad8933179a17a42c8411382ba240c0cd811306fd162e481810b03360d1407687b306f60dfc0ae8113844221f2085c19b16d22b4c2c58035068a03b41bd837f0442044c25488310216056443ecb010661044e0cd887d0225162e0cd858a95a7066c5b487b3006a162e22484950b152a0e1948a828f67066c1a28ad30f652da61308b6897f3151453f454790d2151a5f0c19b0952162a1d0c595074219b21fbc56707ee158a3d7c7af097d2de62948bfe8597170c165488f911e02e45bc8c368a8f0c9c33445458a8a151a5a5c6a714ed2c661bd83810482))) (q (q (ReplayFast.packedGroup 6 0x52e24f860d029626b42eb814b093e269a0a5caaf060a09b432784c707d218340a5819313fe280409584250ece26944c288b70cc2178c1fd8a950e49064e3508277054a0aa4155805b192a15141a4825d06fe066c489414b87d21a84306865d04ee0b5c2eb87d1054a0aa4155892d122a0d1c0cd81c902960dec5b6826303260cc42a28035105e057421085868fa318342eb887f117604ac4c38aaf13fe1abe21284c70c9e0c1433084e50d5e1f2a33fc4c708c2177c182864f0cc2134c1fd8559084a2abc1368a0113fe0a1c54a87cf01821f2c4fa84750e5212843578009005a225433f81ac8d5f1d9c327868984da1aba306ca4d07d111c645f88831391046e2df8b8a818f127c44188bf084a1d9c2a782e303fa046c06343e98256127c2128aaf098e193c182865d04da19841fd84d3032e2314306868910de26045d3881f0bae1f2c2ef89870dea1ca457a83e913fe0a1c4c1886108c21f44058838d073a034c4b08aeb10461e54390801108e206b21f4c12b04ee0aa4155805b121a16fc134834717162ec41f4860b17a9207e65e86898256127c263864f060a198446282d700c21a2418282d7098e018443988af0c9e198427283fb084a1d9c557826d13fe085c392c6e10d5f204c25988b503423102306c4c7060a0b5c30680610d5e1a7c4c946af860a131c32786610256175c44d4689854a0aac4878347181d1836095869f1569127e24f82431949127e24f8c7b02c9127e357860d0d12127c0f5801c8d5f183435786898c1a2ea4003460d90f62abc263830504da1a244b887250d661834486813714ee2492392c65d032e2d02344c4c70c9e0c1413b82d70d1202d4338865d0cc2306c0e781968d13131c182885c884b109447b80b511e6164e2eb88ee884b18cc34488df00ea01cc0388053009e014455784c70c9e0c1413682d70b26238c33084d300c6109423c838d0e4a0e7431c88db10461e5430b85ab14211c9623a82ab091e232a212c0c10516069c21285948b27131c18282d700c2239c3cd868911be2abc263830504da164c06087250ab9164e244828719820aa44658593119d1e6e3278bd08e7716fc13486b5139a0722344c4c71682137c471868911ee118443d468989be238c27488e7060a09b428c801b11951a161ce849d08ed19fe1538305022a29ac0e682770ebe32ec38c867f0d0a18ec2d688b28d0b01dc01782a7104a2a840c781048cff0b5c2ac800300c204ac4554615807e31641fa83c68beb098435a819b15220dfa061c8cd0186303a2a8c5ad13450bee07982fa892f059449982a9136909fe13f82e488c7122c0458476889709cc3d24409924a24ec03f894e81af035c23b41438bba050a202c87b15610ee62258c448167037405943ad81e20c6a0b2c0b502c90e660ca8800869f1acc001434d869e0d3401a41cf8d6629da0b2c165135626c459e8ab316c905964d58165144a2fba0b2c041133211842e185c1182621ec499896f079e2a2444b89490d4e1dd415e891b007e0a9c57680cd0f861c2408180e5063501ae15e806b185a05940e78c1282930b240e7406b985a037c03585e9068e1a4206fc0df136101ae616814901be04ac03540df9502268a035c5c10292050455f85c30bd217ac54085f310fa226c033806b038a225c53d406b950217cc2a885e910fa019c2f58685091a207c23180df16820e34419879300d5052661689b10bd205221c7c08b03f3163423b4149868e1a6c3444141934226bc2f589a882432aac4d0406b925630144b381f91225003e55a849b1146123424b849b0926090c568800f11821974558806b136224b44bc8529007e04842b7873b10b62af406082b711da0a4c17f81a710ba20b441b8a37168e19ec2b38563066603f41dc8a27071d04863f088331082198410c814080d7123424b849b0926090c568800f118219745588bf5087614a446887e10fbe1f742b78793098e1ec451b86610bae08642f0806b08b622b422a86770b6a0e642f785f50efa1e1c1d6406b85fe008c25f84bd02760e1403588df029101ae21d83bf10b6030447688d3123a017c01f85b50f420f1420883e4801f19740358ab112d220344b78a8312be242400781210fc21f7c2b784c7077e216c330893701822b2a007c9690bae003a090c563085e0e34090856f077e216c49b80c111da0bfc578885d105a1dec20284bc82431f242eb89f6801f197455888c1114a25a4406886711b625bc541895f1212119c3dc8a430ade28dc3bd87df1066283420b84bd0ac6021433085e10812185410c8af50cfe1c2c3cd8bed07ca003c09048c19182242c64b89791246293c2da8aa891831974558845508ce1ee43df8a430ade28dc3ca87df10661b4c3308219028224cc46089b0828302142948b25117621fc0a049f78a5212f44688b2507e60e14204839713ee0f92568c49303b9090e246849304862922565c2ff11d91dfe15d84298d7a03c4613842914260a722c9c0f10c0e309c397853f006909ae1a382bb033607241bd822104d61dfc2c940b3852606dc0598290958f034c0068bd6802b0054196c86d065a2b1a00ac08b08f20e7c00a4ac790da06dc0458294957b261c1b583bf12852ad65e589869527139437045f3892631ea2f8c5f30be129ee4c289771226250449582a7045d29b648680cd12e1184665f8610830f) (ReplayFast.packedGroup 6 0x193c182866107f610940108ce8801300240d6407781620084263864f060a19841fd8217084a1b243888af5003601ec3b3826d04ee156435a819b024e051c409805b0a3a0ccc2a782e3034202dc25987cf024601dc61d401b80f6064c45d81ab130e01fc00d899280ff064c03f88bb0356131c32783050cc20fec058821700421094136883b174e1b844098729042e06b400680110e2901ee05880210326127c2128767155e131c327830504da01ec4d688bb122a01fc33081ab055614645d08115042e0fec36486e10f9e1c443948aeb035a206c0d08a3705da1db4091407b898e0c1416b807b018e021c0698061115e06aa069c4c70c9e0c143308007039a0fec0588217004210943b38aaf04da24344c082ab1742045457586c9041a1b82043c07b093e031c00384c70c9e0c1433080b1034e290c25780630b2a0e3404380d3000e0734263864f060a19841fd80b1042e00842128767155e09b44b9890b04062e9c155811515d61f2c364820d90361ca43888a37035a1db445c408789d2021c48742039216131c32783050cc20fec05882170042064c2128aaf04da0aac5d08cda818f131c24f807b0c9e0c1433080b1034e052c462899500c620ec4bd80c7125e034e13482b903ea28fc02540c784ee0734001407b8162127c212864f060a09b4101807b122e2abc09b82a7050e030408a8ba1018e17744d340c792f622fc01087ff183e22044c4407b893e080c03d80c7125e1ad415c80d2840701ec0638559155e131c32783050cc2049c1018a95028d080e35a8277054a034c02d41478c9e09b421280b10042131c182866107f6204c10b86e50e9615643b38aaf050e11943e781ab09660024453867f0405049e05884c7042e193c182866107f600842128767155e09b40be82a905c60a1c54a879b08ca049a03dc559028e127c03d88950356018c48641ab8162131c10b864f060a19841fd8021084a0974549407b8162131c10b864f060a19841fd8021084a2abc13682ab0a322e8413187cf0dc201ec12e4147893e245c0a385bf125d051e24f80b100c626242d18425155e193c182826d054e2e8408a85bd028e25ac4cf83f9007e0fd41f881ab075214c430187130f1e0f020d5c49f0162018c557826d060a193c4c48425054e2e8408a81470bba06ac01088bf0352267c60f86c10e8e1d9c101811d139e1e9c57d85bd12d600fc1fc85a30ab2064c17086bb08e2153c11481e50e7e0a0c30a4147917e008460f87fe818f051c2ac820d093e22fc20380b10042064c21284c70c9e0c1433083fb042e018c4c484e517da031c66d420d8b46101c05880210326127c21284c70c9e0c1433083fb042e018c106846104c6225448686af09ca336a131c0b1098e085c32783050cc20fec2d18021084a2abc13682ab174218dc3e78823144227ac19b8bed066a198c508420d8162131c10b864f060a19841fd8021084a2abc32e826d13960aac28c8ba10c6e229c4b88bed1441051e22486b50ab202c40d384c70c9e0c140a3866109a62ec430f8269085a109c215820d04c61334631848684c702c426382170c9e0c1433083fb00421094557865d04da272c4e182ab0a322bac0be8ba109461f3a0a3c4490d6a127c557830504da245c0a3897b026e098a0a3c1470161098e442892e828f112435a81a7028e083622486b517621654133839f0a1e240403740ad889202b20e3c449028f10b430f412789661f3a069c26914260dfc0ca8a5d006a012c12f40b184da193c0588812817f1ad40e440b1955e09b4182828b098e193c3308147038e1ef40a5849f084a1d9c23280b1017e177c108880305da05ac25981230e1e1bd406982ab134d02fe0588465028e134c1fd80c1003e0a9436486f701a603dc15582a712f624bc13485bf08f20e7c1ce804b04be07d452281b30d6a01bc4628127176602fa0e3c193060a2abc3de849f135a0aac48a826d0516131c327865d0cc2134c06081c70a4e31e20e3c48f08e9064e24f84250ece2abc263864f060a09b433085d70bc60fec0e3846104c612bc272820d0f7a0a2c00f80c10d921b9437b874b158e0aac0c988c4841b098c3b384c7060a175c32785e30cc20fec21284e500421b943a5820d09662f42131c1c708c2131c3278305029619841fd85e3084a2abc13b8263069200841f481cd0552000c54a860d8ab21f3a1f4c2630692131c32783050cc2178c2eb87670c19098e32e849f0c262eaa0e3c4c7093e071c0a5861312f6193c05489b504c60c143308aaf04da01fc1f486d90515071e13184c70296184c32785e3060a175c33087670692071c4bf807f0c1b0fa409e8c41041a06845f3874687d30084263864f060a19841fd85e30bae10943b3826d0d921b94388872b0e96204c0d6820d016e18320e3c3490042131c32783050cc20fec2f185d7084a1d9c557826d0152071c372870b0e861cac10683e9050e0aa40d6800d0c1b068462d43e9898e193c182866104da1b621a4c4c70c9e0c1433083fb0bc6175c2128767155e09b43de828b0556007c0a386c90dca1bdc3a586d9158d098e263864f060a127c33083fb0bc6175c2128767155e09b4257885d09ca1f9c43588a70d921b9437086f70e9609743de828b05562b1a12ec4c70c9e0c1433087670d110836327830504da0ba462082330419064e269855d0fcd)) (q (ReplayFast.packedGroup 6 0x284405b81158bf223ba05bc08700e201cc0288075009e014c508803b11ee16b408a80b711f618dc40d8a37177a0ccc04f809b10461cf40f281bb16a2232c038807300a201d402780531422027c04d803b11ee16b431b88230e7a07940dd88251542027408280e505450456043807100e6014403a804f00a6284401d88f70b5a073447985ef09ee202454d87b6816f01c4039805100ea013c0298a11007623dc2d68797016e234c193807100e6014403a804f00a6284404d803b11ee16b464181a7013a0a3c14a82b50182232c552863c81c70c9c5df40b781c620945508b470d56021c0e680b711ce2a7446b88a911c614a462840b7807623dc08a88cb016e030406681a511bd04560438671092a03c45bd84510b7a212c0a6861e81c700ec47b807100e6014403a804f00a61bec50840c7904a2d1c54c408791fe038c47980c711f61a4c01d88f7010e031c47d80e311e623fc42c88df0f0a045447384d5007623dc038807300a201d40278053142216b404e80a10c7620945a38565024f14945a44115818e1de447d40c7807623dc038807300a201d40278053142216b431a88ff007623dc08a88d3024e0ab40634127822a234c411873d11fe01c4039805100ea013c0298a11007623dc2d6809f013607940dd88f08247039464c411590461cf407188f311fe01c4039805100ea013c0298a11007623dc2d6809f01360aa403b81e511ae06ec1a882a30d3e060433e40e381c6164c47d40e391fe01c4039805100ea013c0298a11007623dc2d6809f01421a5c50388d3055226fc4118b610c3217a458f403b824e23ec11188f300e201cc0288075009e014c50880e311fe17bc01d40e3824e23ec353812311be21ec471809d014217cc3f688e711a613545b28a7f022a14943f085648077049c47d807100e6014403a804f00a6284411188f30b52027c05081470076234c08a8686807701c4039805100ea013c0298a11024621ec47188df1942236c09388fb044623cc01d80e30ef2239a0a3c12716ca23ea091c12303b6239a091c12711f6048c24684228247234c0a388cb054e048a0a3cca111b601c4039805100ea013c0298a11024e23ec11188f30b52026c050814717e20f120a3c09d01421e543f185b90ad5048e650807100e6014403a804f00a6284409388fb044623cc2d4809b013a232c24681230eba1e640728cb6827b14a46444127824e234c362813d02961e4c05a88f300e201cc0288075009e014c50885a901360284473814711fe19242f784f7100a203c5998a37168e236c33b88d1078a149447183a315ce21ea0a3c8e7016a23cc038807300a201d40278053142216a404f80a10ce21e1426c8a990fc62d840a386188297049c15b88d2828f02d4035413d816a23cc038807300a201d40278053142216a404f80a10279049e05a88f300e201cc0288075009e014c50885a9013e0284093813d901201ac30c4127824e0b0c0e683ac824f01c4039805100ea013c0298a11016a23cc2d48ca1022a1e4c38188db04ee027446584ed11be048e1698616822b1c0c04d809d0936123446588df054e323a069c63509aa115457140c7919603c456140b78136027415681068163239c1218a98810f0aa450288d280ff17dc12b407b8b5618d203bc03d05522d5a030c03d143d01360818163020d00f6182826d04ee2abc0a5801b007a125c0018287018201345358c4b123625fc250868510621bf2026caaf060a09b40a5801b007a127c4da8933016206a461e82770006231c01084251486193c0268435095e125c14380c107f2138c1fa806112fe0f3c233406192661a142a8896f106228ac48d84a10df901360a5801b009a17744d5404d8296006c557849f136a00f4499898d060a09b424b8287018202c461e82770006231c212864f009a22044bf404d80422bd40d48c3b102500f603b804d039a052c00d80b1004210943b384c70c9e0c1413682d713320184330821707f61b24388803d00fe00340d08c2880ef052c0c9801b136209a424f89b50d6a01dc155891b0ad2284c2df8bb080ef052c0c9801b136209a405881a714ba16fc03b804b03e216fc35a8269171620a451d40778296064c00d89b10b7e0c1405881a7155e09b414380c10d6a09a40cd82cf0ad22ec40f788fd02fe1254087404d8296064c00d89b1093e26d43b38aaf098e193c182826d0cc2010c09e8a9513320ba415583330ad2246a01ec0b10ece153c0d0807e8037127c0c98009117e01ec0588021084a1d9c263864f060a198410b83fb003600f42a781a100fe073466d80b10042131c32783050cc20fec10b842515ea052c13682770d5e204c0018c3b0c1900f60588021098e193c182866107f6085c212807b0012006c36487630dee127c07b8aaf04da0134157828710261194604401b893e064c4d68767155e193c182865d04da09dc16b813509de04f454a899505d20a9435a819b06663002004c07b0162069c0c9849f0ece2abc263864f060a09b413b8661042e0fec00d800909de139409e8a95024e0ba462082a500b60ccc0d08269017e260403181f5146600f44b18c9b0c6a06b441185950e561e541c687ab078d0026263864f060a19841fd80b1042e0084212876704da1b2437087110e5201dc00381cd001206ac03f800d03420b9c1768337024501fe05884c7042e) (q (ReplayFast.packedGroup 6 0x76208fc0050012047a075c009000a03aa0f7c009061d079600280090825078e00288b480ab002402a41df800a31ba0e7c005187507260048c42836300243af41ab800a002417041a9800a002450e41a7801200145f64181800a28620bfc00505d5004e002801282c3001457d414d800a1b020a5c005139d051e0028009138d04e600280090dd9049e00480050dd1048e00280090969045600280090dc5020e0028009010503b600486c8818f0024372405f8012017a061c0090dc102c600489d4815b002457a40a180121aea04ec009000a1802018c4990061014611e865880672084330403188a22a342fa802f8a7e150c01a402d95362baa00dca0914c900164598033003600b400288a50b5e29dc44c402d8cc61fcc36a8033003600c4016802f113a0b2c44c805103c6069c16682b7147a2192028c01b00660a9444b8640805f1fc45508051114e00cc00d802d005e1dd453b88951132033421840518066006c35f4033917e006c02888c7006601c653f80538b2e2952019c8bb0b4a26f4019882313d61d5445b405180e2014404e8333012a014c5628898813b028445285ab00662cac45b405380a2073402981cb0552233444e407180e2027444c4071814222942d5801b006200b40198071115e18d4411879513d60f14596859f085e22ec2f4882680e3014424a860700e10286028849913820ebc04e889914262b1204ec05100a60a945098c0e80e711440b04071803600d45098b51047e0722028c89500a2226415680538b5a006c018802d006618ec411873d0f2a27ac0f280730b3e094445d85e90c4218942de88a5085e0f12028c89500a22274018803300e22baa028c053137a0142029c82313d601cc028c09f1175006e00d809d00a622ec02888bf0d3e231c00d8031006601c431a409f836a1aa403ac2c50b7e06d413481f515e21654149839b0072012a00dc01b113a014445f85a30b5616b44528899036a0b1451a8b9515e1002e245800a8037014445f801b118e01d42d2869f117501d603a809d904627ac33140758036231c34f88bb00a701444de88be8037014445f8053054a0aac15488951132009c450801b00ea230c01e87eb00e622ec04e85a30b562984452409d80a218d445f4073806200cc039407580a222fc35589bd1175006e02888bf00a60a941558895004e22840188033103a208c00d89eb11861aac45d80738b4a30ca029c0310066014c038c82313d6168445b405399aa014635388c30d6222ec2eb88b6809f28fc0d9886c80771e841f24009801223dc01d88cf05a2013c23488fe809f002447b803b119e073c04e88fb0076233c00488f705a2013c2e388f2809f239c00488f700e201cc0288075009e014c508803b119e027c2f78b33170e236c058880b0b4d027601d88cf00122d2c47b409b8a161d2204cc03d14a5021e2248bcc80c7066c15c84a90b8a1fa40238bad17d603b41dc806f02b2056c5188035088a107c10e40098076233c15c808711a6002404d809d00c623ec056863911ae209438680271542048a031c0a111ce002431c8825168e026403188f2815b00242128a52814301c4039805100ea013c029803b119e0ae4508877911f623a4004803b119e0ccc19d8347142620f447f8a9f11e616fc0564063813a0284031856b024e23fa04ccb47013a028435580990ad5021e01d88cf010e030c47381b5170a1aa409c80e3028a0bfc46f88fb09d2051a043c03b119e002404d809d11960ffc0608aa68013002447980c711f6021c34b88ff00c7052c031884e81ab06d407140c7801223cc08a88e70296031c31a87851046018e5b08062810f0454473800911e602640a5809d0142021a031c14d09ed002608a88e700c6234c15588cb001223ec35580990076233c134809d014215ac3f08a9b0c6a168c0bf88db18aa18a4522844d109a13ca04cc525169223fc29480988013018c46982ab1196045447382a501aa23fc32480090b72237c01384e911ae0c140a34009822a239c03188d301aa23fc04e80a10ad60aac46582a50fbe002401388d6828f027405084390cc1035601d88cf04d2027405086710d3e29fc27987850a4a0bfc26c864d03be1982063c4d9018e18d2031c063022a00ec3e988ce80c723fc01d88cf054a045403180d511f61924473814709d210cc46f4147822a239c152803b119e2a643ef84c7141e198206ac269187e0c9c355876f07020d14591406391fe0454473803b119e09a415280d511f6038c19386ab0ede06c450982c70886018a06ac03b119e035446d817f013a028431a8823104a1e545a386170ada0e34274883911bd018e31986250c5217a42d18063161e238a08ac2a5028e232c15588d3022a0604479814b11e6027c050861913be20220c0c1150076233c13486b50216060447f88fb034a18d42d181b515ae2f020d2c6490d6a09a440d8a370cf20ccc47081a18b7e2b5a0bfc5ab11d5045601d88cf0bd205fc47f807500e601c4029804f00a20454508418181c606c42a3417f8d420d1c341882e828f00ec467819b028e23cc0a5863510462d8427b85e9029a23fc350834716da20ba0a6c5ed11dd052e2d288ea828f00ec39d88ce818700ec06d88ce816f17146564087966a15aa01dc03b11ee021c15688cb0552234c15281cd0185021e043807100e6014403a804f00a6) (ReplayFast.packedGroup 6 0x1d4085898c80eb0a444c3821d0066015c4c481dd07f618dc202826900ea2f32202c2b117050fee02b898907f60f4449243fb8522027c4c342c584d20b141bc4075858a01d2148cbcb043b214c4c541a5813e24920cbc41500f102ce199829c80672ad41f28033016625c402b8989032e243415684331249065e0cd84a101362bc42ad40b388c200cc1f282a500ae262405980f7055a24940da80891306027c5618987131a16944de85ef104627ac10e40b380660f9448680b301b6037641884aa81670f9457b803280eb17a40d2403380ae262403a8925055a24344c083e5054a0a4417f8af106220fdc0cb8971016603741cf881d098e2c1c019419789d2065a1fbc92500ae0f444c4429187ca015c4c48075124a0ab448682a500720a420cbcb3f006501d61f283f70cba065c0da86a905fe015c4c48b8500ea00cc4c189870fde20ca1fbc43307c90fd60ba8c8c87cb0f9449d4111894a04421f8c237061d0fa62928545131a19dc33d83330ad22f0a1f2c05713120aac48682a9124a0a94013894f007a207402b89890c6a168c4c189bd0b56261c530896087a316b44c140b380ae262405984a50c6a16dc4b0432f931a1a74197429587a227cc14a404d8502197c40e803d129e197455884c70152290c230886f08d611bc22b83f90052030c4868781009a0e5a1e2c81d007a253c5578a4308c20f1432f802914da0b9414443c5903a2abc32e8ab1098e11843308a49051a03042938a6c876b015c31c898887331de44c5436b86860df21aac825168e0adc1c9823c869317f41a4417f8c921f844198841141a158c330817f07ea07ba1a9c4a507310cbe5428353006a29541aa421d836a0acc2cd80db03760a7a026caaf10de25c402b8989019a0aac317845708b22e84144804d130e0cbc1ca88f5043a16fc492432f94860cba026caaf12e2033402b8989055618bc1448cc106162e8422c8457148621bc2d885ff0bc2208c412832f0162030c4f58aa1029a067c4c1859d0b360ed4026825c865f2abc02b898912e20334236846f0cbe330217dc81d032603ac49d42d581061d42166c81503720bec16642c18b7a0e7424e845105820f640d980488583127428789e2856f20945a3881b146e275a0eec2b1089e112450988e082d31f243d8856f15361f7c34c40c58d6a046a05ec23b047901564a080cd1225010601a84490a7e1f62007c041001e0714007837708c202d4007812b1146288c062889700ce29ec2eb894316c60a9c496400f816a003a01dc529146e1dec33d823b0d9e12fc0b5823c801f118401d800f065e29da007c87b056e003c0b48a86807700ec4168a37106615bc16081dd02ca1974230840510f6015c55e84550a5202f435c8ade80770b0405e81dd09d2197423084050cc20864650846110f6015c0ee8165007601544b442c183ba059432e8461080a13a416085cb078a198410c82d510f6015c294805512ca25a449b89090bde157c1df405583ba0594230887b00ae14a422a865d080a13a41f2887f133a0dac55e87b9148615bc51b87df00aa1b3c11d8085024d0f9659287e10ade2ffc56f43c585aa20dc5a388330ade0594230887b00ae2af43698529077e2c9449b437f819a00120eec0b503b9031643e869b057a19f4517870d085a291a05ec0030052019a01dc64d09be0dfc3098b5b08c21154257865d0a5202f44888965125210ec592803f0fc21f7c3c9803b078902f629484df0c9a11542f78bff0cee24244908841107e15bc59387b108ce11ac20c85e10bc6031405e437f90e621dc5bc886686371de40a441f9881a049c21e4149816a32844b689af03f201044cb8149080a26dc4d0887b032e32e45ff42a18a661a020fcc4a7091a32845bd8c4d03f105260a48a2284430ffc18d41498b8208844248148844316ec0a4c1c50442251c44b814884431a6c4b6891906ee24c401f86bf12620a9c34d85f3132e04ac02b819712fa11541df80cd0f861a3c1a382bd0e120614081837f06f603941108b0305410f3e53b8002878f1d140a343c1979e23244ae4399873a035a15fc1bb18a5044602382bf01d204421c3c0570c6a26221bacbcd0892113c1cc803486b31b9c187432f85922ccc2e1869500960dd202bc0570d4e1ac41974357902a186a1a4c12704e90cbe55a898a80af015c4c280b5068a261c2eb898a80af18cc4c48057112e299a02bc98914ee0cbc033800302ca015c2dd8408865f262453b832f131602d400789f0868b0d1c5a489f10d22295423e824b0f690cbe5dd898882b7056c1978290861f322c09c42eb909a19a2171c78b02710b1e16383e485c3031c2f342d38456080a027c5c5009d0b462e2804f11b90b36036851e859707fc08f42c78f3a051a161cb9917810a561ab8358852717342ca428b8912265a035c06b152d0a0e04a82b914261bca13ac5df0bba02b209dc4c30982078c26d80c280771ec426381970bae198425f84bd0bc6178409d83870822017c01d4263829602b2004c00908e103460048cda800b001400480d0828700240a1425d800a00242f84253800a002420d424380120014569423f80120014129423d800a002422340bd800a002405e4229800a0fda10ec009000a1ffa10bc00500122dca052c009014908360028bd2840700244e941f5800a09d203cc009000a01e20ecc009000a))))) (q (q (q (ReplayFast.packedGroup 6 0x98a043c1c30346004457c4039807203a415a822080eb0ebc01a401380261c7a02bc271029900ce0198982809b207440d84c7146e027433b40338066262c02b898900ea260402682d7010e261c2d289bd1046206c4f58a37130a17ac2cd8acf131a27ec58d89e90d9e14bc0d240878066262c5db804d8066262c04688b109a601344b0898500ae262403a89810b5618d44128b47104627ac5b0867100e2261c21d85eb0eaa274459285a70ada0ea411581670a6e04543eb404d811a01344a78985028a015c4c4897102aa18d441189eb103a2abc40d8033131622c434b8087127609b44378be308ae01c44c385eb02ae24941548c3d0832312c0fa85d90159055e02b89890c6a208c4f58755074600cc4c58087127609b433385c5010e24ec02b898905fe213428c839b08020f4c48641558066262c34b80571312168c2d285ad130e24941348b1517262132046c04d0066262c043893b129e09b402b898900ea26044c683c1000602344b085c5130a05542d289870d5609a428d8b9b148a2e4c126884d00de055c33741558bf218d45f18b4f103628dc5c880d90eda1b3c17182de811b021c4a783c10119028e1098256809b253c019898b010e21e41e0804d12c202364c28057131201d44c085ab0c6a206c51b882313d62074375898d000618fc2fc8b0b1622179406c876d039a06ac18781a3074e1e7457c404d929e00cc4c5808700ea2374436804f06522b72019c087127600cc4a7803d103a0232019c04d131a015c03a89810cba2ac401989710146023440d8a370d9e208c4f582d7131223744b085ab02aa14bc4c285e51616069611b823c82ef17742ef80b082ab0134046881b146e26345c8898481470234019897100ae262403a804d131a134c051865d15622074263882313d6206c51b866105fe14945e5898705ae0cec613898505f624946468aa302ee1eea051c65d009a2ac44c682d700ea2604046881b146e19ec11d8354809b2f2c0388986806719740198ab10c9632f2019c057131201d44c08087127600cc31c881d09d2131c5e589870cc20c2c038804d00ae26240198639010e0f1449d4087810e2612038c69f00e1021e4c18087037606941978987056201d40518387104627ac585859b131a17a434f8b7702aa2952051c057131203c42ab8ac30666028c4c6432f93a227ac4118386834b015c4c48983034a16944c34087810e0cbc4c381a580ae26244c185ad03490cbe478898d05220ccc1c3881b146e26142f28982810f23c44c682910666184c0438387103628dc3fe898485230ac414d419383262d1210ec6210aee188a085cc6305f9021e4c38057131216944c1407580ea042c4c3407580ae262410e896114ba24941e8829109a608744b08a5d08a21ad403a893b065e207452180870682143c13387e4810f1de44c5889f00ae262403a893b043a258452e89250552114404385e9049212a4399852516d626321a0c97108a20124536846f071a12442de83d8865f015c4c48075127608744b08a5d182a2492148c057131201d449d821d12c2297449282a9052218dc3bc898b00ea24ec40e803d129e0a443bc898b113e015c4c48075127608744b08a5d124a0aa422886b5010e17a4248832f19021602148c21d12c229741fb421d80ae262410e85ab1305087610e8398834309a40d0421d930a260c0198057131218dc44f8033010e17a402b898900ea24ec2ac881d1046206c01e89eb146e253c2cd859907520cbc5b58b7102e6031611b8078810f26140858987018a24943bc898b00ae26244c185ad0522260c043810b130e087406289250ef2262c44f86b500ea24ec02b8989103a208c40d803d13d628dc4a782fb131a1a344178c2f0af2131217dc5ad037e1b742f28b9102e608f2120cc63054508763bc898b0216261c03a893b043a113c56c894f007a207412082918066015c31b8988848301d449d87791316042c4c3821d089e2b644a7803d103a11444b0808700ae26242db89250ad22bac486421d85fe042c4c387791316227c01986b500ae262430f86250b460dcc1308a6909a600bc2c3410b97960e6205cc9dd039d023601983b4810f015c4c48075127602e41f282a90556262c492890d0d5a0d1c19d834314260f040438987011a042c22082ea811b1ab4286851310d21444194808c8217015c4c4819b0b0e2f841f483cd12c1021e1348086817301d449d8057131209044c580b90216261c224834d0132253a085c05713120d1c4c68241043902e61a38241131a02e44c383b5131601d443782fb021502e605c8bcc848309041a3898d00ae26243b586ad06660c5c426835d078214442c38525151d090650986ad08822ce205cc057131201d449d836904820d6c05c829106820d2c4a78035089211144c389610b62199c4c5819316ad0a463bc898d00ae262405c8291130e0876199821c8523090403a893b00ae2624134844908a21874492803512c229e419f85b7131601dc4a740b9873202e44c380751276015c4c482910682253c0c98a528523015c4c480b9130e1974199898d043b2ac454f898281730d6c1208369066601d449d821d0a4a15144c6833b129e0f04148898b007a02e2148c4fd0cdd0876134892506ce0d841b48057131201d449d85890b0e162c4c58be9103a00f4085c33b129d01d614889870d6a) (ReplayFast.packedGroup 6 0x2bcc41f84c7004a0bfc4228b4709b214a42b3818506763232027c1eb0ca2080408f8317026619b435584d30796076c2948c89108221145938b470416013c59281c48417088c09dc1bb0676294208fc12b023e0554338813b05d219b4193884d06560d7c001839f08f2082c5f9812e841703dc0f0c259142904ee100852903d617e408f81550ca200cc0f688590cda076c64482ff0bb6176450d813b107d047e0aa81eb006604ac10083cb0a5221b4105832d0292134c32881ed0bf221640ed85d9163620fc3b387b10dd6047c40985d307be04ec14a8303034d056e1e683e6822f0e7423140338066045c0aa826d0072052208bc029006501ae1e883cf00de06dc0458318806701ac0e98037011a00ca04ec2b108662e0a046c2b1013e2e0a019c06b03a618b410081eb029209b40aa8067067603a404e808d09b203cc01982fd07a60f6c0fb85250256001c3d68b90811b0274035814904da055403380e903a604bc10081eb011a03cc59d83d305fe149400386cc813b01ac0a4826d02aa019c074833b03a600dc097862f0c5a08040f581ed09a6045c0b285830f721efc521856f146e1cf43ef88330726021401280a9013a0bfc13c827d04ea2dc459d82f5024e05440ba8227046e08b42918c8d1956100c10f85950b46078208bc4d3029209b40aa812f0402023405ec3d101e62b82046c0e904e209bc13681d30bbe18bc31681ed0a52045c04684bd0f621f7c41f8085072602f433d411783a618bc3168a4b061a20b4122877b0b9d01ae08b815504da052450380e905620c9c31682010f2219b403584d3065a056c0b282c313da0f1c3dc852914e5045e1008317012e19b4333811709a61a5c35580e900d60fa41f5c0f3012d0fa6317862d0a521ebc33b43e7878e01ba1f2c2010a52115450d43e18d5619aa177c2ef0baa045c1ed82c883fb07f40ff800887bb0f141c3803485db1aac174c6670cca0f1c42642af83da077c0e78761015a13ac1578c4a82771ec4375813b097612cc08f413b8f621d9c17685d303fe04ea165c6510d02295c41f845b0ece0ba416582e687030bc46188032858314545dc8c7d07a50a5631784bb05dd047e2ea84bd03fe116c08f42658d3a20ba112cca9125a16dc4b441c187561e243c681610382048a029c69300a60a52104c5fb145906ce2df82650c4208240d982248413091c10440af86a60b041424023804601c44a140238292184c18d86350c262e744128b47103a1ec4521814903461de44588879127a134c49c8b4908aa149423383f308d62cdc4a08657070212f425f80af07c2045c011809704e624d21c0c1a310f224e422a831f1039096e13b82ab065e00f448c415988aa329c42e410f859e0e040ac810e83d309b40f44255805e23e2052c255014901fe03f825a86d3003c1b443d9895e1482019c4cf00650f4e265803281e703cc01943d18a0200ca1e7c50500650f362848032824b04940194129825200ca096c12d00650f2e2818032878f141c01943c58a9a00ca1e0c53d00650eee29d8032876b14e401943a589fe00ca1ccc4fb00650e3e27c8032870f1524019437787ce00ca1b8c65d001e2e9a11fc65d001e1982052c5b5047d008601080a486d319140e9426b8d4209aa1b0c5c914c10d461f5812a841b32740aa4023804608321a7c34314dd0d2e125860e868b326c1004341993e0802197cc2102a90ca65ae8200864326e40b2431b9376052202dc05b043d0bc6264803285c7133401942c989a200ca15ec07b126d0ad6243841d07960ec2111c1db0256087c2d48222853b195433d429b81e22d0a149c00f135e074c59089a0851b0a6c15882b90005001e003884684c7001c1494009800e00220b6c00702d9086e003821a848b001c3634223800e2d4a110c0071845087e003892e8403001c4ca41ed800e220a0f5c007134d076e00389ac83ab001c35b41d3800e26ca0e2c00712d5070e00384ac82cb001c4bd4149800e2512097c007122d04ae003899e82171cbc1a183a481f7251c26c893c816b18dc01e881c80cf0d4403382a3016a0eec12281cb00ce2a8a05ac35100ce0a8c05a824505e2087a05ac067154601c41a882fd00ce0a7415180fb025e02d207dc095039502d61b88ac080cf0d44085835100ce091c12286d718c62dd417b406798c6087a01bc0070961003e0f6812b173d001e00381d5006e003c0a487ed000d00de0038737000e25e44bb85d70385001e003812b02ca076c43d40078402074c0f580070292088c3538b4b068a08040f580371835001e49c803700ce001c0e2837714f6175c05a8978800f00dc033803d0fbe156407d83b302ca293c2e3800683d7074c2468559044200dc03381eb000508862468c7a83a7080431981d312e612340ed8c7b01d1076e246803700ce19c44f881eb069d074e249820103b608840e98978844317cc35980370c26313a100c00f0292080400781490d4e0c6c01b83cf00cd03ee01b806701f632844af800f02920c6c11082631696000a131c0fb1942257c00781c2844303ec650895f001e0524100c6a7068903ee07d848d18f6059410081d5891a0b241c781d48403076c49b82bd03aa00dc190806683871fb40a4411f823e04ea0d1c12b006504ee09d84d70981055e1e382008043007c010828c82ab019c4ac40e982ca26d2046c3e107ba)) (q (ReplayFast.packedGroup 6 0xa9c0e281d304da0a1c2d7803d0ea6002441f8a1702da2fea08fc0c90022047c01a412d85fe032400885a30b7e16f410f8831038a12ac0978095007e05140aa811f142604a413680cd054e04dc3ad8aa1022f13b408181630013087c13681370eb21fec4f581eb0256071408b845508b2115c0388209037e03a4003800882531ad40a481dd052204ec0e5411f8d6a11242c3835d06de23a208bc0cd054e07a2082ca1306f9032600887790022293400881d30192168c2de812b0b7e087c08283b501d20d0c13080bf025e071429286b5023e04ec0ee857102920a9c08b411f820a0d0c52841178292001c09781eb0bba177c00881ed012a0554182803d04da08bc3f582cb02ca2c4410484890746069c2ae8483026a0962082c02f0021032600886b503d604ac0e38a13019217a42fc821d01d2098413240c980221ad40e38a1303d6074c09585dd0bbe003c29281ed0a8600d413080bf0c521884097845103ba15c42bc860b038a052404a8b6d16d20df40748155043e0a9417f803d0b5e1fac41f859b1622082434083a7066e069c1da80a1019211740f4409580221ad419d8095020a045c59d82f50252047c0378267040a0dd401a842d084e0bc208fc33b020a0bd408b86b5089e047c01a83bb06ee0bc2082c33b0d6a2b64227810505fa04b41da813305e204ec1bb8034823b1ad40d040958022025403386b5023a16fc134834f1489047656c844f07c204740a481d30d6a04bc10f82a7026604ec01785870b0206142488489038a059401f80cd18d904ee130824b0c4904ce56c844f06761ad451782a306de1d2423e8586820b2b6422786b5020a047e13082470c4904161898206812b004408e833b025e0bd404a826704c2081a04ac14906761ad41bc82b9054a0df40ca8199030a041404a8bcd089e01bc102824f052e15e415a4095812a21d412382a318c60be2082c21f07c2074c19d86b506ea00d4210842d1762072c2c085bd05460714072803f020a12243808165148600aa08ec33b0d6a0ac418886c306f206dc13082070f05045e09683c107a503fe22887e4810b16fc35a8269032a2b5c400401181fe00dc0e9801101d221e40f580ff03b6176c01b81d3002203a4042869716920d1c58f834b16a102160d18165040207b409789e7140e0c5c0a48155077e1ee45a4877b010903fe008807101d102ae35e8741184d02160d184d508aa195c2928a55082e12f407f8227023a090a027c6510f49004e2df8a450c42093412382f48023004c008803386762f22008c15500660044009804f03d6001c0b28651040202140e9803709d2027c0a4822118720c1441a845908ae1b342c887fb0a5e14b419a8008810b05940958671039a194410081ed05d21aac0ed85db0bb2021422c845701562e44420883f108a1d5c59387670dd62d1c06a8149055e07fc2ea811706660cdc19a8009082216840dd828c822f0bbc1738387078a0f7417f8a1305060a6c3dd866c8013048c00487a1162d02ae32885250a5e14b405585e5107e1d9c37581fd05dd02ae296852f0ca207b419983350356069c093812300121e743a6878d03fe095c57c87f90dd61d5c59388070b4e0eac2d081bb033e0a4428b8148810b1944318881314361fe440488410fd614bc29685e50dce06ac093812301061e740e4874d0f1a1cd412b80870b4e16841d583831031013e0f5812b07ca0592009c01302aa087c0f5812b000e00440b286510066080419d8029025e013c22a845701562e44420883f164e1bac08f8ba30b4216bc0428081022e0f8a08fc1bb14a102160f5812b172221145a3883f0dd62104593800703da088c2d080850816158c26984e907c2074a042c65107561e243c6879d02462be40428211039102ae0b2845708b2055410081ed0a5e14b405080ab047a04e42f2878b10822c9c58585a10b5e0b7a055c16508b207b4100852d08ae14bc050833b0156045e0fb82330f520bd40e982ff09d21642055c52508aa194405585a10fd61bac2ea83db01e60b22055c5251625013e3288a1b0c62204c29285290a5e14b43fc88410fd6179411e81bf046616bc2ea83db13f20bc42698818802719c42028002802307ac02781d3006e00440aa812b03a6004c04f8149007a20fc035c5e5004b0ccc5e440138ce202740014011809e074c01b8033040207ac00380250256074c2ee85df0022087c00981c506a60e742de82850916002c02483d50116017e1a68356802304ac16b84610ca207b404f8149002202ac079806b108220fc02f863080d7194433b85e50a4a0ccc1e982f707a22b6202fc5dd0bbe194426386eb06e209d4076874308be0e2c1c48186802305242ee85df08c207b43f584c710c20dc402f8275001a0044390401383a619442d7806b13d61e8c23081ed00be0034008801280bf19444f588430cee14bc36785e50fd61bac16b805f022e0e2c2ea406b82762c2a02fc2d70ca207b43f589eb098e1bac42186770bca1b3c292852f022e175457c83db0f420bc402f806b06e2052208bc23302ad004e328845f00261c8c3cf81bd08322e8c3f5852f0a5a1bac0fd8146804b04ac0e98651040207b429484d915e6210441f8845164e131c5a3802510c2307c17f845d023e087c08b81c50b5e10640a5802904ea29f40974117873a0a142458117059a11ca08fc4d90256) (ReplayFast.packedGroup 6 0x71615585d0838309b448581cb12ea0c84575819103822c844118337066a14b44f581150b3632bc18741b9828a218c4a68953041a1694411881b13d628dc0dc859a832f0514487893d0682263c4a882ab16422a7c19b8335032e2d3a062c02d185a07343bc810d076e18d4062882310362d8451b81d7028a27a411a812d0876325c092c867126e252c4b2826d025500b661681cd0ef2043432981d7038a071c22a81250a5204f45878b2110820c6c0168910824b243c49e898f15b60aac564410d802a02ec1f58bdd024a016c616810d02bb0f2c1e9820f02ba11e2092c017076e282405d8125179103164c882f3121e24f44b1898f055618ec54f8b6b104605cc4f58c530412031205dc1dd0a52194c616867710822a6c05d863883bb194c3bc8991121e239449e82ab03ba249c194881716d6208c29289eb1712263a0eec653121e24f415582b9131e2bfc54f415d82ba0bc20edc33b0f5104de31a8b0f10460f744f58c75090d01d607889d9026e1cbc03a41b98bde06e433b41d785720c5c19d809702ea1ea41418561040d072e48582ab12710726297823c80b710fc02d41c7985a0c844bb8975127218d4590826d103a208c40d85310a662f8c37589eb146e12dc4e886e70baa07fc18741c592ae24d44aa8953129a16945908455137a2f8c29885331046206c13789eb146e27441f889e883832b244ba401989aa14a422a8653103a206c41282b714861ec451b81e5168e006423384bd047611ec1c282c68033139c00c415b82b619b20dec9911722263a0dcc52f0a5a19e4095823704da08f20d2c993137a263a09ec6530279068622a84e10dbd00764a9801d127d064e4bc89430a3224520c8cc2d1415061e1da8bde82f705cc0d24171876a11fa043c0871615015e137805682db136c368413188ea0e041608472824b0f2c199812517ba19ec29282f107a605ec098847902bb0ff45e24137832204da0abc4e707f211ba040c0810a6905065b08a370259028e21d80a30b4d04ee33b8afd0ac504de0778499117904d6189831511a904b6297852d0ce619d430c82130bee0b5403f412b8bde16944de8b4f17c62c84411845708b2105429789eb038104a62d485a5043d04961e5862a823f09dc154805a817718d418d80bb06a1045e4d2819312a902ee15589bd1229005e168839d0792134c005808b0176122c61b83a3075e31342408525022e035c08f8129024a037c4ed848b001631342408a55186e0ebc00b8b4c8253122c0058c4d090230dc1d7812b025203a2092c2d10016022c245839d01ae30dc1d183c909a602ec1d78c4d0902149408b8125133a26c4094c017169a2952092c11f157e16942cc87eb098e2a8c60e411f83a626844a38919028226bc2d282ab0f81045e0078c2d0cee210441f8b27098e045c0e989a91342152c4d741178d9a307417f834d05ed00460038011006e1de40e94107836a0acc14f40c98a7e02bc244855d076230da04ac0f307a5016622581f4800f0044064800702ca0164039c0af07621f1202cc011000e059402c850f01921ad4224872700df10ac3e2405980221ad4003816501921dc4244847f0b02002622483b0800f032400886b5000e01cc33781d30012161c0ee844f08920524509837d06f6099c13082a5057601bc01a812f012a055407a822f024a060a004c00700221ad4039866f019206640cd812f012a055400483470686284c1b38363148a11245e685a30b7e16f4213811702920a3c02c82c280131ad40048149058a04a2004c19b025e06640c286b50cde074c01e8701025a087c2768009038901ce008877900e5041635a8629176215fc0824073800e032400886b500e62934083811f0c5229142bf836a823f03a40e2812b09a61ad4128826904ce087c41880bf0b5e12ac08f812e820f03a426986b50b4616fc41884ab025e041c1288267017e047e08f84050291047e22a821f038a00fc0f5812b03a6003c06682a7022e055419d885b0d1e1ee43df81850f4a1cf41bd81e704fa04d2083c5bf043e071441884ab025e00fc23085a302561ad40f5811f019a0a9c08b815506760df40c2857d020e31dc3824117843e0a9c06681c5007e074c007803d060a1c0408b411f82922c244e2857d111d02fe1cc83a500dd01ce0648011001316f435a84510c52098452e8249009201cc52684910c21001e06480110d6a02fc00384510b7a124431483730b11001e0ae812d043e293407480070256182400781d305fe071441885af095604bc01f811f06260c8c0aa8149007a00241538701107e0cdc0b88680823f118408f815d025a20c4255812f0256087c0e285af149a03a4003860903a6134c17f81eb00de0e642c7813510ca052419880cd145e216c0dd87b913fa166a09ac455007e16bc0f682a505620524066885b03ae1a3c3dc87c304e209bc4fe8709037e2c440818163042d047e0ae812d149a1ad408f812904ee04d403784030372165209ac6b504ce18a45d8857b16cd04b647c82b90b7e297408e804b0fee01ba05fc12d0192004435a8a4d023e02fc47c82b904d204ce52e804b04be291208fc34306b6291205fc12d00221ad405f861f0c421124130836d0c8600d205fc011025209dc10f8a4d01d2001c0f58651025604b417f86b50122047c130824b017e18a456b8133025e11441758155019a))) (q (q (ReplayFast.packedGroup 6 0x5660078158802b00541ec41fd802a096a0fdc015052503ee00a80fa809b003c02641f9801e0ada0fbc00f06a907d600782fa83db005414541eb802a304a03fc00f00fd07a6007864683cf003c36e41dd801e1b3a090c0150241076e00a836883af005430241d5801e29a20e9c00f0475072600a8cc2838f005455b41c1802a0f0a08cc015023106e600a8b54836f003c4f441ab801e2be2054c00f0151069600a8c56833f005462f4197801e2daa0c9c015180506460078ac88317003c4464109801e04220c2c00f18d505b6007839282c3003c409415d801e10320adc00f153d055e00a8886829f003c33b414b801e19e20a2c00f097d04f600784bc827700544d44137801e1a02098c00f0cf504b600a81d4825700540e94125802a251a091c0151231046e00a897c821b00544d740e3802a268206fc015132d035600a89b681a700544b640cf802a24c2062c01512b502b61c786b5091202b41da85810ee20022053c529014d02ee014891a8077003c26c803a810f005400789a10dba04e416e81230f4226a462b8af3010d02b62448170814f003c4128b47103628dc26c813a802f066400b40a5801e1a2a051c3f51675011e023890e812f003c274827b04f22ae417240918d6a066c5b48254811703c4397825480cb13c41ca87648043003c1558635103a2abc5218647014e2b945e38be3072209bc13880570296030c1858020805b00b431a4053876a23e2016c0051039005e18a8016801f003c00ac7790029009e15d8030802b00543c88015000e00543558a59004e014c53a802d002a216402986ab14b20bb40138064805b00b449e4065823e01944d589330d4625fc4d184550fe9019654e891f00ca254c2d68b0e805b00544c88859005900e62d687f50c76117422d8823103627ac51b84190b3206fc1048161042e06ac150402d8d56296456d8027124e047c176897308aa1fd44c74027802a09a402985bf1112009c01c8075005900e6355889308a5009e35585bf004e046a00cc0190c6900b613485c90d562e4c4268b9b148a19bc048824d18e1009e13486ab148a2224126844f109a32441754017869a0df200ac011002a1a5c5a485530aaa2ecc0a740158ef2009c4d88999002e0c9c00a897f005a24cc2d98c3f01c603040db80d302b500b606a8016802b005400bc017004e1de45fb89b11292047c4998817104627ac04b833b0b6626ac4d189d10376090200bc02712921de44d889a30b4a005c01c89bd103a208c5218aaf16c227ac0168075004e1de400b8949136226644d185a5007225fc4de881d14862abc41189eb07d61a8c4ae888b12360aac0668b2f0a3226ac0a28c4b1592055c10a89d1015a067c0e7402d92fe268c0e689991362222c4b7843b1356037c1f582130c3227442ec895d045600b4101819f0a2d00e615c83cb07d610a4098895d02ba11f408583dc802f009c4d88779133225244d185a5007225bc00b897f08aa13545728075123500e601389b10ef226644d185a50bfe2074411882516c227ac5a38039123600a44ae86a30cb6022c5f2897e81171af455d89aa807326c421d89a3039a222c0b689ab01be274410986190bb20b4a016c43b0b4e176405182130e9a080c0e780ce804f00b401c802d0ef2009c04580c500ea269461680bb10822a6c05240bb93262dc4199829b01e226741db81368117009c3bc808b10822a6c1f580bb000624d45f4891e817700b40458841153601d4052c3b70c69022e013808b07d600b4616814505b619da045c0a5004e1de4045800307d608944a5891f0c6a10ec4118b610de225540a28b1b0ffa21540e4408b81161de40528027039a30b41f581450cee19e41db80bb0c6a208c5b0812d0876049205dc3b70c6a208c5b0894d192e25d467c8655164204b433c40a58ef202944208a9b034902963bc802d13221ff41998341131e26f441189eb014901761c985630ace07e402e8180804f00b43bc808b004e264c4bc852908aa269415d821b14362672013c02d004e0aec1d6404780522542013c08b0ca600b43bc8c2d004e14a433b8845168e02ec02385290ca62c844ba84d50ace061424c8acc817730b432985290cee210454d85ff16422592013c2cf132225cc22a83410c6a207418f802715b5029615f8b5081171dfc016c0a5064e038c0db815b005a245405280d5125a0ab461f80c10ef2264c574808b12f1029601680a5017603161f58c66817700b405d8979014a1de44c9891512862bac40d8a37103a1bac55782ab10fe0ae410d89a5185a064c597865116e219dc10a852d07d6255c53582d918c2069a05dc0a5005a24544a18aeb103628dc1f5814502ba30b453840a58ef200b44c9891512862bac40d8a37027900b601680d5080900b63bc810d005a000c05d80a507660fac632893512a217b40dc40a58ef20434016805b0c7220945508001103628dc411879516c2000c11280c5028a319460d893512a2241c48f894b0bda2c6c42a84ed087614bc0c580a50c31031618b81db102a0e842c68262805b1de408681cd185a00b406283b303ae05140cb819110be0c6c49c893f126a18d45908823103604ac297852d13d628dc13983590b3506460a281b904da07040e382ab15d614640c8881d10360c0418182d9155e1bac51b8a0310aa069c0958c611335071e42b812b1221) (ReplayFast.packedGroup 6 0x1440e40438d6a12242ae86f901820ec401a822704c20fb4021826d007a0c1441f84b90b4618842f4824d029e1f1c29282590909010e4a9890712962e342d5881d1046206c26389eb146e0804431895302862552010c00b0037124422886b50b0200bc13080fe801b004403c801b001600844a489a3001a24cc2d689ab111603544bf85590c2601ac050896f12362ab4066803f103a208c4128aaf0f2a27ac55089dd037e0824276810302c607640a38139074e077c02b8860804301e400580210c72208c40d89eb146e24fc16b8941001a07d448e402180f2006c005800d004224a40718975133621dc2ac806b014225944888b1d0b6e206c41281e9146e2a842ee85df0159008603c82d70036002c2ac83b500d6010c050800d004204ec09180cf01a62e3401f85ad104620944f58aa116222df40e240218c722074411881b104a131c55789eb146e2a84054800100aa0084143830b014607d44b3891300ca02b627680b10e320292051c921125616ac0f38144804318e44128aa10002206c51b882313d618bc52d84d305e2224424380e5004207d44b38a5f122500863178921120616ac01040a1876a1ad40cd87d9092a16142278449017e2b641a6843680870b5c4af8b590b56010c491407980f2035407489490132257203cc079000d020e52e808680f3002c2ac806b010624fc49a8937031a25042d58b4f0c6a0ea440d8a3700f1020e005806b0036020c0ab80e30236034c06281a50b5609b431d881d1046206c4128aaf181627ac51b8aa108ae11642cd863f0376028c41880cf014212ac19b8123026e059c27640a380d61ad41da85bf04d2028c0cd8495059e16145da80be8147012c0918b3103e101e66428b7101b20cdc03c4083801601ac0418639010f2074411881b007a27ac51b895302d6247a041c2690b7e002c35a8b8b148a09341258569009621c2035c6b5076a08c407f8267017d006e056800a802725bc4ae85ab01690036134811d0d6a2b64009400b800e003400586130036268c4bf80d51332222c0e48949126618e42d681e9103a208c0ea8a430e7a27ac10c827f1356177443081bf04ea02c40e781a90e9e1bba00dc00d000601ac4c789270b5a18dc411881b13d628dc00d400589be1154572800480d7003400186391046206c4f58a3700d6038c06781dd0b5a0442035c00b001a000c0268639103628dc41189eb0c2601ac041893f123a07d44a04083903a131c52186cb155e184c1b88083133624a401482751222033405c858281072074263837109d208fc17f8219103628dc4128b4702da290c36588d9102a020c237802900a9020e40d8a37104627ac1c683f90b2a03442d1814480ab206c51b882313d6033402a81f5120501ae31c881d098e13a411f8219103628dc4128b4702da07e452186cb104627ac39e8003123e290449a85ad03ea0dc406883f90ae611bc06682810eee0602026c975008f248c2d680438c6e208c40d89eb146e07d44bb400d800e002c006897f01aa26640e48949081e18e44ae881d098e010a022c11b007a2532006c731001a002c5ac804513220c7443980df127a06f45de81730c72207441284c7154202a42ee85df01da1c740c782d700522a8c02389ef0201011631c881b146e0114071806b0275011640e84c709d2010e11f82ff067600a4051400d801a24f406f809912a10036005800d10be24e4092893f126a250431c84e9103a206c54d817f0bbe17742638a370a5a010c0d385e4801b0734022809901c6046c31c881d1046206c4128aaf0dd627ac51b8aa103ba1db406c80870106045409c85ab0e561bfc36d800d01a501164a6819f018a218c4a989550c7207e440e88231036013452184c713d628dc29680bd185617940a28787024e09fc2d5823718fe0582006c1cd0766011413681cd06c2048c28c81c5165e0c04073800d0359002e0058006817b0dc413a401b931e26440fa89268017006c001800b1292049449e80bd1269002e00d80f3134603544cc893317ee16b4005863712de20744118825098e27ac5508b4706e226ac10481bf1116266406a8029123600fc02f84d9069103ce00d800301e6037c07180cf0c7216b4411881b13d628dc0bac1dd0223051409d40f382ea002c079898f068a264449386371046206c4f58a3703e903ce0ba80bd8c72017c04ac81b146e044202fc33b017a2ecc04a80f309ea2e5c1ee400b873a16f4245800b186e0ebc02f859482eb247c4a985ad0c6e208c4f5881b146e05ae0fa89548223299429484d903a607da00dc01b127e252449e812510be00cc49a80d7126e01ec40e881b098e28dc02181dd0eda03640a381771281035e1ce81110916002c0ba8c37075e284a00dc16b01aa038c06f82690b7e0ae401980c501ae0e745e480ab01a6012c1998a130b5607cc00d83870532121c15a8b7e81af038c0e680d70276048c575881d1046206c37589eb146e1db406c85e5010e0ccc2d581750916034a06bc48f01ad05ae019816a82eb11dc41581e082d702640b582b912a625742d5894b0222241c4aa8aeb103628dc2f280b3976602ca0b5c637103a208c40d803d13d628dc4a9895112ba07744aa81458bca2e440bd8b0a80a30cec0148b3b05ea05d4028837c80731dec0f2816b0289003e007803880bb003c02e4059801e0162100c00f1495)) (q (ReplayFast.packedGroup 6 0x115442d813d08ce03f41f783850ace0e5c3ee877d00b200ea007c00b000a003402d82690b7e184c155891b121e048c48888570a52136400781cb014e00c403d87df107e159c0e9801480170014152800d00b616fc00b8949127e0064005804b0386097c1ee8bde8017001402d803300262ecc00583dd090d0066002805b04d216fc15280d7009624dc0f985ab00f606ec41189eb1616250200bc005001a016c01982ab1236243c488800f03960014155812309d2025c42b832f03fa20ec41f8833106a077406c876d0ade1fec09c814713c21e7448985f9030a06ac0ff814c80270ebc5098bc8801f0014155805b01ae00cc48481fd103a01ea006c00501e200a4005800d1292049449e893f14ea16fc1b08269001e029c15e400d800a00a4078800b001a03dc08f8361001e004c06f8873068a00b44b940138c26004c06a80e301a6046c2d58b0f0bf20062009c61309b2004c4d1895312ea0704383852904da1154416804f0071004e26c8013007a207441f807b12de0364406803d107e1f7c11c801582120172009c95d1296025403d400f84d216fc07883dd090e2f245c08a12801b0014152842880171cbc085811f12690016038800480132bbc11f4005802200244a480d513460014006800b001e25bc2d58013067e00ac00a897f1236137c3b440138012268c005800d000a003c4b785ab12920354009897f09be115457280ba8027268c4b785ab12921ad42448013026a143c133801b12362dbc5c685750afe208c39389eb0bd2007c2cc4009800a00340048125127e217c16b800b001e24dc2d58637103a131c010833f0056005400b4021824a24fc005800f126e16ac31b881d098e217c16b8021004e005e49c890508aa217426e80cb03dd002600b8005001a002c2ac800902be021419f802b002a00fc091815701c6034c067811b171a03342d58455103a209457286a5155e2a84270839113ba00d4276403f810a0b5c31c881d104a2a84000804d0063290c1bf885a802b150c0ca86b5092a03bc3ec85850306113c0a880148057150c0ca86b50912026c2c28a291001002600b8005001a002c2ac800902ae038c06985ab0056046c22a8aad103a208c4128a43155e27ac55081a10052012c09180cd0d4a0e4401880cf09da00fc4ee81c502c600d60c7804500ae1c6a018c5bf04d204ec58581bb10e100ae07180d30b561ad42ac81ed026a004c287813b04ce006c0918b6f171a15d441189eb1622007e1d187c48013005c002800d001600840138639103a290c0048911005625d2004c01f0c72207452182d70012015442d40278d6a12540cd804104c2131419e82ff15ae1d242d184d303a9007e5ac84df08aa18e452d881d003e0dfa010c00b0d6a122409a80130a1e099c5b785750afe2f34037807280371ad40cd87b3098a0df401a802f06c9004e24486b50025005e0058005001a003e01385bd0d6a006c0078017009200c40108ad906da05e200bc01b092202bc2de84510d6a0f5c1dc83af002a00d4130801680431ad4124819b098a00ba007c01b092202bc35a811d04d2189c00a819913ca005a004c2d716b2011a002c00502aa0524004800d0016009c0ca86b50a86008400784950fb203bc06e8585089e09a40878014800b00240058005134603544a4895d007a20740138aad12dd0016004800d0016184c002885f024a24fc49a80211272137c01389370b56137402181d5060e0c2406840218912181a002c00900160034002826d00420264071811b004e034c2d5818a808b2ab44128aa1103a2abc06686a5165e0a1c1ca82150162031c38c872b031e13b40d64027832a1ad401340218ab202640f68606800b065435a80c500420014013c4510a8612442c44021818a065435a8093015e01ac31b8543091220742c284c709a6143c11f826705fe2a2c1d8848480130024008400f82ca04ac117812e80130034005800f0042009c06a812501c6034c2d58637103a134c004804508aa2b9452d81230182149a004c6b501c6034c2d58637103628dc062850f00ca0bfc03c85bf019e05f40a5829d0bd2149439380090f8901e6133810480cb122407180d30b5609b425c80c108ee163403240278042003c269802710be252449f8935126e16ac0218940804f008400784d3004e268c4ae896f060a16ac0ea40278042003c0068027001501ae4a985ab1295009e04c802680cb1ad428782670c522ec42b88b66804f1ad42698953129600142d5850f0c6e075417f81b3010d008600580af001a008406a894912ba1a8c4bf830502b10086005800d0042049406280af02361154136813b063e2074575802702450086005800f004224fc49a885f09a6250402185ad14ba2472021c63703aa208c40d830913d628dc06c8142804302644a980830c6e2bac2d68907123e0b3c018400f8042003400586130d6a003c42f8949024a24fc49a89370b5618dc40e88231036131c4f58a3701b2010c49c84dd10ba0c1c184814301a1010e24480138df20ec4064847e801f008400789a300260352007c021001a002c02180e3018a034c13685ab001e062c08d400f81c6034c2d5826d02ae1ad4244855d0df2030401a8261034a04ec055804b02462e3440e8823001e2abc4f580cf05122c2c2df8c868087002c010800d00860264002c95310c625344a58aad0b56) (q (ReplayFast.packedGroup 5 0x1c09182ab000a043407189bf103a2abc0628a6b104a2a8440d8a37104627ac3ca8b610b4a000c09080d5032e03640a581730a4a07342d28559001a034c00781270e2e1d34052800b02de1662007c15702ba105410483bd04260fe4170400d8922004c23f4007805200140008007000609ac0c94009882a071a003c08b000500060038003000224fc08f82ab01162442003c00d0002001c019811e800f0024003400b842601fc30c40098bae169403089548003001c0d780050232002c03382d7000e0004004800517e900264df881b146e208c4f585a50bde056c23d81970a6608f411b8cb28003000c003800b0066019c002800917ea26fc4128aa1103a131c2d2802905ae15642f7815b032e003c00b80010029005e16b8046802b178c2f080a90161003e0b987730faa020419c400b801600360d780068017002c04c89528017001c002801a800f00144ce8943000e047c3db881b146e208c4f5892d001a0b5c0338017136100262448186800f00144a1800300120aac48a8063076e001c31a4009800a003c4a14007903a00f4014895680070024092800702460014071810d01be002c0678003137a207455782ab00ce031460689bd103a290c0d183bf023620945a3882313d62abc1558a6b003200542ec813a802b0aac535826d0b4a055c0d880c304ba10640f181908007002c002800901c604344de881b146e208c4f585a501be07ac00181748017002c00a401982ae01f42958189045203e426988dd01a50056004800501c600940ed4009800e0024011801500322afc00c8067000a016c00dc5d7022d00660028067001900560058009800a074400a8019027e005400c800700b6000c002812d03d6006c00e8351012a014417f800909d2017c4ba401b80b6001409487b70bde056c411819713d614bc29687db04790066003805b000600140f5899d125a1edc411881b13d628dc00bc1f51349005600281eb000e005415589151222243c42b803304a60cba00ac00503d6005400b80990066254a00bc02502b50056002800f813200cc4ab40078226001a006c99d12ae24b42d68076800f001c001800d023e2042006c029000a07ac0038c67148232d40ad4007800e002e1a38bc8800f00140f5800b000e24f449f80051286217c01482531269001e0058029000d002e0e6800b00ea034a005c0e3000a04342d280df03d617fc0eb81db03f6208c0a0881a800f01d400283b70c6a207401e81b8800b01c40088007000a0a9435a809100b609a42df8132800f001c002800d00b616fc134800b001e217c4a48125127a24fc48280fb0a52029c0bf807b0ade24dc06b81cb02d2) (ReplayFast.packedGroup 4 0x44000803300110006009800b054a2e0c0008007036a003c00c800b054a036c001834f053e022401787cd001a0e8c1db8635104600144f581c701c5003e00081b50036005c00c83b7025a07ac00582a5001e070c31a80150112206c1998481146e1494098401780022c3400b8af08037214400040198032002c1528b828033027c0004005903a131c521800510d625fc4a680eb12f1002e005801380020ac404788f0800b217417f80048017002c00981ea800700041588053076a000c0da83ff069e041c5e0808901c21f341cc889105c5005e1cd80b70001004e0058639103628dc009401580020ac400a82c300da0a446088a6301ea02240ce81b51471005600082b100d20c940a98b0d1631004e00082b1016606da007c09d0001002e046800080131014000400788660002002c0010e722712001c00109221cb40b84001800204ac00280368003000c033800101aa001408680e3024a001c09182ab137e04842d281970006208c4f5810d01c61694004800e800700040058005024a03140c9826d0005003e06a82d7103628dc41189eb021a038c2d28110801700cc0008125018a09b4005800383460014000810d01c604940038123055626fc41189eb0b4a000c2a081c703220e8c22a847f0912046a005c001024a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444456 : (runProg 6 (evenMask 217) (s2444456,get4 s2444456 0) p2444456).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h54 h58 h59 h64 h91 h96 h105 h107 h113 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u43 := (R u107 Z2170 107)
  have u49 := (R u113 Z2488 113)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u115 := (R u121 (R u114 (R u113 Z2516 113) 114) 121)
  have u117 := (R u121 (R u114 (R u113 Z2519 113) 114) 121)
  have u97 := (R u121 (R u114 (R u113 Z2522 113) 114) 121)
  have u81 := (R u121 (R u114 (R u113 Z2523 113) 114) 121)
  have good : Claims4 f s2444456 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1025 u5 5),(R u70 Z1946 70),Z2821⟩,⟨⟨(R u7 Z297 7),Z3932,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1286,(R (R u107 (R Z2219 u105 105) 107) u123 123),(R Z3237 u59 59)⟩,⟨⟨(R Z550 u44 44),Z4014,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1486,Z2360,Z3433⟩,⟨⟨(R u71 Z730 71),Z4132,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1639 96),Z2482,Z3635⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u70 Z1097 70),(R u71 Z1994 71),(R Z2907 u118 118)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u91 Z1373 91) u123 123),Z2262,(R u96 Z3300 96)⟩,⟨⟨(R Z601 u5 5),Z4036,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1517,Z2380,Z3481⟩,⟨⟨(R u1 Z798 1),(R Z4156 u115 115),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1741 u97 97),(R (R Z2620 u49 49) u59 59),Z3670⟩⟩,⟨⟨⟨Z162,Z3883,Z162,Z162⟩,(R u71 Z1144 71),Z2039,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,(R u91 Z1410 91),Z2300,Z3321⟩,⟨⟨(R u6 Z647 6),(R Z4058 u117 117),(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1564 96),(R u107 Z2414 107),Z3515⟩,⟨Z911,Z1822,(R u114 Z2687 114),Z3713⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3908,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u96 Z1198 96),Z2117,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z469,Z3994,Z469,Z469⟩,Z1442,Z2336,Z3375⟩,⟨⟨(R u7 Z688 7),Z4104,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1618 96),Z2450,Z3582⟩,⟨Z973,Z1869,(R u54 Z2767 54),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3828,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R (R Z1056 u69 69) u81 81) u117 117),(R u7 Z1962 7),Z2840⟩,⟨⟨(R u71 Z303 71),Z3936,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1293 u58 58),(R u107 Z2250 107),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z560,Z4020,Z560,Z560⟩,Z1491,Z2365,Z3439⟩,⟨⟨Z746,Z4137,Z746,Z746⟩,(R u1 Z1655 1),Z2486,Z3644⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3866,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1113 7),(R u71 Z2002 71),(R Z2911 u118 118)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3958,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1390,Z2267,Z3304⟩,⟨⟨Z616,(R Z4042 u115 115),Z616,Z616⟩,(R u96 Z1522 96),Z2385,Z3491⟩,⟨⟨Z847,(R Z4160 u117 117),Z847,Z847⟩,Z1752,Z2654,Z3690⟩⟩,⟨⟨⟨Z188,Z3895,Z188,Z188⟩,(R u71 Z1153 71),Z2045,(R u57 Z3106 57)⟩,⟨⟨Z433,Z3978,Z433,Z433⟩,(R u96 Z1414 96),(R (R Z2323 u105 105) u125 125),Z3327⟩,⟨⟨Z656,Z4062,Z656,Z656⟩,(R u96 Z1569 96),(R u107 Z2419 107),Z3522⟩,⟨(R u91 Z929 91),Z1828,Z2692,Z3737⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3916,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u96 Z1207 96),(R Z2139 u44 44),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u91 Z503 91),Z4000,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1451,Z2341,Z3382⟩,⟨⟨(R u7 Z697 7),Z4109,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u96 Z1622 96),(R Z2459 u64 64),Z3593⟩,⟨Z984,(R (R (R Z1901 u69 69) u97 97) u117 117),Z2806,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u54 (R u6 Z1067 6) 54),(R u7 Z1971 7),(R (R Z2858 u115 115) u117 117)⟩,⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1318 u89 89) u122 122),(R u107 Z2254 107),Z3291⟩,⟨⟨Z577,(R Z4026 u115 115),Z577,Z577⟩,(R u96 Z1508 96),Z2369,Z3446⟩,⟨⟨(R u96 Z771 96),(R Z4142 u117 117),(R u96 Z771 96),(R u96 Z771 96)⟩,Z1695,(R u114 (R u113 Z2577 113) 114),Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1122 7),Z2016,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z377 1),Z3964,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u96 (R u91 Z1402 91) 96),Z2280,(R u96 Z3308 96)⟩,⟨⟨(R Z627 u69 69),Z4046,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1532,Z2396,Z3501⟩,⟨⟨Z882,Z4164,Z882,Z882⟩,(R (R Z1795 u97 97) u115 115),Z2664,Z3699⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3900,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1163,Z2054,(R u57 Z3116 57)⟩,⟨⟨Z442,Z3982,Z442,Z442⟩,(R u96 Z1419 96),(R (R Z2328 u105 105) u125 125),Z3335⟩,⟨⟨(R u70 Z668 70),Z4082,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1573 91),Z2424,Z3550⟩,⟨Z953,Z1847,(R u54 Z2704 54),Z3749⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3922,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u57 Z1226 57),Z2161,Z3211⟩,⟨⟨(R u107 (R u91 Z510 91) 107),(R Z4006 u117 117),(R u107 (R u91 Z510 91) 107),(R u107 (R u91 Z510 91) 107)⟩,Z1462,Z2346,Z3388⟩,⟨⟨(R u7 Z704 7),Z4114,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1626 96),Z2463,Z3606⟩,⟨Z1000,(R u54 (R u6 Z1915 6) 54),Z2812,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3854,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u54 (R u6 Z1077 6) 54),(R u7 Z1978 7),(R Z2884 u64 64)⟩,⟨⟨Z315,Z3945,Z315,Z315⟩,(R u91 Z1365 91),(R u107 Z2258 107),Z3295⟩,⟨⟨Z583,Z4030,Z583,Z583⟩,Z1512,Z2376,Z3470⟩,⟨⟨(R u96 Z781 96),Z4146,(R u96 Z781 96),(R u96 Z781 96)⟩,(R Z1718 u50 50),(R (R Z2615 u49 49) u59 59),Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1129 7),Z2025,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z396 65),(R Z3970 u117 117),(R u65 Z396 65),(R u65 Z396 65)⟩,(R u96 (R u91 Z1406 91) 96),Z2289,Z3317⟩,⟨⟨(R u6 Z638 6),Z4052,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1555 u27 27) u32 32),(R u107 Z2409 107),Z3509⟩,⟨(R Z892 u81 81),Z1811,(R Z2668 u50 50),Z3707⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3904,(R u6 Z260 6),(R u6 Z260 6)⟩,(R Z1187 u32 32),(R u57 Z2074 57),(R u57 Z3123 57)⟩,⟨⟨Z457,Z3988,Z457,Z457⟩,Z1430,Z2332,Z3351⟩,⟨⟨(R u70 Z676 70),Z4087,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1579 91),Z2435,Z3568⟩,⟨Z962,Z1851,(R u54 Z2756 54),Z3756⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3928 u115 115),(R u7 Z293 7),(R u7 Z293 7)⟩,Z1270,(R (R Z2168 u105 105) u122 122),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z533,Z4010,Z533,Z533⟩,(R Z1478 u125 125),Z2356,Z3422⟩,⟨⟨(R u71 Z723 71),Z4119,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1635 96),Z2470,Z3613⟩,⟨Z1009,(R u54 (R u6 Z1924 6) 54),Z2817,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3824,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1027 u5 5),(R u70 Z1949 70),Z2823⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3933,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1290,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3245⟩,⟨⟨(R Z551 u44 44),Z4015,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1487,Z2361,Z3434⟩,⟨⟨Z735,(R Z4134 u115 115),Z735,Z735⟩,(R u1 Z1644 1),Z2483,Z3639⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1100 70),(R u71 Z1997 71),(R Z2908 u118 118)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),Z2263,Z3301⟩,⟨⟨(R Z602 u5 5),Z4037,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1518 96),Z2381,Z3483⟩,⟨⟨(R u1 Z804 1),(R Z4157 u115 115),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1746,Z2647,Z3680⟩⟩,⟨⟨⟨Z163,Z3884,Z163,Z163⟩,(R u71 Z1146 71),Z2040,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z424,Z3975,Z424,Z424⟩,(R u91 Z1411 91),Z2302,Z3322⟩,⟨⟨(R u6 Z648 6),Z4059,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u96 (R u91 Z1565 91) 96),(R u107 Z2415 107),Z3517⟩,⟨(R Z919 u27 27),(R Z1823 u44 44),(R u114 Z2688 114),Z3715⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3911,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u96 Z1200 96),Z2122,Z3200⟩,⟨⟨Z472,Z3997,Z472,Z472⟩,Z1445,Z2337,Z3376⟩,⟨⟨(R u7 Z691 7),Z4105,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1619 96),(R (R Z2456 u44 44) u64 64),Z3585⟩,⟨Z975,(R Z1874 u5 5),(R u54 Z2768 54),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3829,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1057,(R u7 Z1965 7),Z2841⟩,⟨⟨(R u71 Z308 71),Z3937,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1294 u58 58),(R u107 Z2251 107),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z574,Z4021,Z574,Z574⟩,Z1499,Z2366,Z3441⟩,⟨⟨Z752,Z4138,Z752,Z752⟩,(R u1 Z1658 1),Z2487,Z3645⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3868,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R u71 Z2003 71),(R u57 Z2924 57)⟩,⟨⟨Z368,Z3961,Z368,Z368⟩,Z1391,Z2269,(R u96 Z3305 96)⟩,⟨⟨Z619,(R Z4043 u117 117),Z619,Z619⟩,(R u96 Z1523 96),Z2386,Z3495⟩,⟨⟨Z856,(R Z4161 u117 117),Z856,Z856⟩,(R Z1768 u43 43),Z2655,Z3694⟩⟩,⟨⟨⟨Z189,Z3896,Z189,Z189⟩,(R u71 Z1155 71),Z2048,(R u57 Z3110 57)⟩,⟨⟨Z434,Z3979,Z434,Z434⟩,Z1416,(R (R Z2325 u105 105) u125 125),Z3328⟩,⟨⟨(R u70 Z661 70),Z4078,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1570 96),(R u107 Z2420 107),Z3524⟩,⟨(R (R Z947 u81 81) u115 115),Z1830,Z2693,Z3739⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3917,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1212,(R (R Z2140 u44 44) u58 58),(R (R Z3208 u118 118) u125 125)⟩,⟨⟨(R u107 Z504 107),(R Z4003 u115 115),(R u107 Z504 107),(R u107 Z504 107)⟩,Z1452,Z2342,Z3384⟩,⟨⟨(R u7 Z700 7),Z4110,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1623 96),(R (R Z2460 u44 44) u64 64),Z3595⟩,⟨Z986,Z1905,Z2807,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3835,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u54 (R u6 Z1073 6) 54),(R u7 Z1974 7),Z2859⟩,⟨⟨(R u71 Z312 71),Z3942,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1319 u89 89) u122 122),(R u107 Z2255 107),Z3292⟩,⟨⟨Z578,(R Z4027 u117 117),Z578,Z578⟩,(R u96 Z1509 96),Z2371,Z3454⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,Z1698,(R u114 Z2583 114),Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1124 7),Z2019,Z3052⟩,⟨⟨(R u1 Z379 1),(R Z3967 u115 115),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u91 Z1403 91),Z2283,(R u96 Z3309 96)⟩,⟨⟨(R Z628 u69 69),Z4047,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1534,Z2398,Z3503⟩,⟨⟨(R u114 Z884 114),Z4165,(R u114 Z884 114),(R u114 Z884 114)⟩,Z1799,Z2665,Z3701⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1170,Z2059,(R u57 Z3117 57)⟩,⟨⟨Z443,Z3983,Z443,Z443⟩,(R u96 Z1420 96),Z2329,Z3337⟩,⟨⟨(R u70 Z670 70),(R Z4084 u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1575,(R u107 Z2425 107),Z3563⟩,⟨Z954,Z1848,(R u54 Z2710 54),Z3750⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3923,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u57 Z1234 57),(R (R Z2164 u105 105) u122 122),Z3227⟩,⟨⟨(R u107 (R u91 Z516 91) 107),Z4007,(R u107 (R u91 Z516 91) 107),(R u107 (R u91 Z516 91) 107)⟩,Z1468,Z2348,Z3390⟩,⟨⟨(R u7 Z706 7),Z4115,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1627 96),Z2464,Z3608⟩,⟨Z1002,(R u6 Z1918 6),Z2813,Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,(R u70 Z1086 70),Z1979,Z2890⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u107 Z2259 107),(R u96 Z3297 96)⟩,⟨⟨Z590,Z4031,Z590,Z590⟩,Z1513,Z2377,Z3471⟩,⟨⟨(R u96 Z784 96),(R (R Z4153 u115 115) u117 117),(R u96 Z784 96),(R u96 Z784 96)⟩,(R u114 Z1731 114),(R (R Z2616 u49 49) u59 59),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3880,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1130 7),Z2028,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3971,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 (R u91 Z1407 91) 96),Z2294,Z3318⟩,⟨⟨(R u6 Z641 6),Z4054,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u96 (R u91 Z1561 91) 96),Z2410,Z3510⟩,⟨Z898,Z1812,(R u114 Z2684 114),Z3708⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3905,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1189 u32 32),(R u57 Z2081 57),(R u57 Z3124 57)⟩,⟨⟨Z459,Z3991,Z459,Z459⟩,Z1431,Z2333,Z3353⟩,⟨⟨(R u70 Z677 70),Z4088,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1615 96),Z2437,Z3569⟩,⟨Z965,Z1852,(R u54 Z2757 54),Z3757⟩⟩,⟨⟨⟨(R u7 Z294 7),(R Z3929 u117 117),(R u7 Z294 7),(R u7 Z294 7)⟩,Z1272,(R Z2169 u122 122),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z538,Z4011,Z538,Z538⟩,(R (R Z1479 u89 89) u125 125),Z2357,Z3424⟩,⟨⟨(R u71 Z726 71),Z4120,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1636 96),Z2472,Z3620⟩,⟨Z1017,(R u54 (R u6 Z1925 6) 54),Z2818,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1032,(R Z1952 u118 118),Z2824⟩,⟨⟨(R u71 Z301 71),Z3934,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1291 u58 58),(R (R u107 Z2221 107) u123 123),Z3257⟩,⟨⟨(R Z552 u44 44),Z4016,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1488,Z2362,Z3436⟩,⟨⟨Z739,(R Z4135 u117 117),Z739,Z739⟩,(R u1 Z1647 1),Z2484,Z3641⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1105 u118 118),(R u71 Z1999 71),(R Z2909 u118 118)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3955,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,Z2264,Z3302⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,(R u96 Z1519 96),Z2382,Z3488⟩,⟨⟨(R Z814 u49 49),(R Z4158 u117 117),(R Z814 u49 49),(R Z814 u49 49)⟩,Z1747,Z2652,Z3684⟩⟩,⟨⟨⟨Z164,Z3885,Z164,Z164⟩,(R u71 Z1148 71),Z2042,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z425,Z3976,Z425,Z425⟩,(R u96 Z1412 96),Z2306,Z3323⟩,⟨⟨(R u6 Z650 6),Z4060,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u96 (R u91 Z1566 91) 96),Z2416,Z3519⟩,⟨(R Z922 u27 27),(R Z1824 u44 44),(R u114 Z2689 114),Z3733⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3912,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1202,Z2124,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩,⟨⟨Z474,Z3998,Z474,Z474⟩,Z1448,Z2339,Z3378⟩,⟨⟨(R u7 Z694 7),(R Z4107 u115 115),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1620 96),(R Z2457 u44 44),Z3589⟩,⟨Z976,(R Z1875 u5 5),(R u54 (R Z2776 u50 50) 54),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),(R u7 Z1967 7),(R (R Z2855 u115 115) u117 117)⟩,⟨⟨(R u71 Z309 71),Z3938,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1295 u58 58),(R u107 Z2252 107),(R Z3262 u123 123)⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,Z1500,Z2367,Z3443⟩,⟨⟨(R Z760 u32 32),Z4139,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1693,(R u114 (R u113 Z2570 113) 114),Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1118 7),(R u71 Z2004 71),(R u57 Z2925 57)⟩,⟨⟨(R u1 Z373 1),Z3962,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1395,Z2275,(R u96 Z3306 96)⟩,⟨⟨Z622,Z4044,Z622,Z622⟩,Z1525,Z2390,Z3498⟩,⟨⟨(R Z868 u50 50),Z4162,(R Z868 u50 50),(R Z868 u50 50)⟩,(R Z1772 u43 43),Z2656,Z3696⟩⟩,⟨⟨⟨Z190,Z3897,Z190,Z190⟩,(R u71 Z1156 71),Z2049,(R u57 Z3111 57)⟩,⟨⟨Z437,Z3980,Z437,Z437⟩,Z1417,(R Z2326 u125 125),Z3331⟩,⟨⟨(R u70 Z664 70),Z4079,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1571 91),(R u107 Z2421 107),Z3545⟩,⟨Z951,Z1833,(R Z2698 u115 115),Z3742⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3918,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1223 57),(R (R Z2141 u44 44) u58 58),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩,⟨⟨(R u91 Z506 91),(R Z4004 u115 115),(R u91 Z506 91),(R u91 Z506 91)⟩,Z1453,Z2343,Z3385⟩,⟨⟨(R u7 Z701 7),Z4111,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1624 96),(R (R Z2461 u44 44) u64 64),Z3596⟩,⟨Z998,(R u6 Z1909 6),Z2808,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u6 Z1074 6),(R u7 Z1976 7),(R u54 Z2862 54)⟩,⟨⟨(R u71 Z313 71),Z3943,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1320 u89 89) u122 122),(R u107 Z2256 107),Z3293⟩,⟨⟨Z579,Z4028,Z579,Z579⟩,(R u96 Z1510 96),Z2372,Z3458⟩,⟨⟨(R u96 Z775 96),Z4144,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1704,(R (R (R u114 Z2593 114) u118 118) u122 122),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1126 7),Z2022,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z383 1),(R Z3968 u115 115),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u91 Z1404 91),Z2285,(R u96 Z3310 96)⟩,⟨⟨Z633,Z4049,Z633,Z633⟩,Z1549,(R Z2404 u43 43),Z3505⟩,⟨⟨(R u114 Z886 114),Z4166,(R u114 Z886 114),(R u114 Z886 114)⟩,Z1803,Z2666,Z3703⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3902,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1176,(R u57 Z2070 57),(R u57 Z3118 57)⟩,⟨⟨Z450,Z3984,Z450,Z450⟩,Z1421,Z2330,Z3339⟩,⟨⟨(R u70 Z673 70),(R Z4085 u117 117),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1576,(R u107 Z2427 107),Z3564⟩,⟨Z958,Z1849,(R Z2726 u49 49),Z3752⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3924,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u57 Z1235 57),(R (R Z2166 u105 105) u122 122),Z3231⟩,⟨⟨(R u107 (R u91 Z519 91) 107),Z4008,(R u107 (R u91 Z519 91) 107),(R u107 (R u91 Z519 91) 107)⟩,(R (R Z1476 u89 89) u125 125),Z2351,Z3415⟩,⟨⟨(R u71 Z714 71),(R Z4117 u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1628 96),Z2465,Z3610⟩,⟨Z1003,(R u54 (R u6 Z1921 6) 54),Z2814,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u70 Z1089 70),(R u71 Z1991 71),Z2904⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2260,Z3298⟩,⟨⟨Z596,Z4032,Z596,Z596⟩,Z1514,Z2378,Z3472⟩,⟨⟨Z787,(R Z4154 u115 115),Z787,Z787⟩,(R u114 Z1733 114),(R (R Z2618 u49 49) u59 59),Z3663⟩⟩,⟨⟨⟨Z141,Z3881,Z141,Z141⟩,(R u71 Z1139 71),Z2034,(R (R (R Z3077 u44 44) u59 59) u64 64)⟩,⟨⟨(R u65 Z405 65),Z3972,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u96 (R u91 Z1408 91) 96),Z2297,Z3319⟩,⟨⟨(R u6 Z642 6),Z4055,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1562 96),Z2412,Z3512⟩,⟨Z902,(R Z1820 u44 44),(R u114 Z2685 114),Z3710⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3906,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u96 Z1194 96),(R u57 Z2083 57),Z3158⟩,⟨⟨Z463,Z3992,Z463,Z463⟩,Z1436,Z2334,Z3372⟩,⟨⟨(R u70 Z679 70),Z4089,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1616 96),Z2439,Z3570⟩,⟨Z966,Z1860,(R u54 Z2761 54),Z3758⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3930 u117 117),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1274,(R u107 Z2203 107),(R Z3235 u64 64)⟩,⟨⟨Z539,Z4012,Z539,Z539⟩,(R (R Z1480 u89 89) u125 125),Z2358,Z3425⟩,⟨⟨(R u71 Z727 71),Z4121,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1637 96),Z2474,Z3632⟩,⟨Z1019,(R u70 Z1938 70),Z2819,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3827,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1053 u69 69) u81 81) u117 117),Z1958,Z2829⟩,⟨⟨(R u71 Z302 71),Z3935,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1292 u58 58),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z553 u44 44),Z4018,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1490,Z2363,Z3437⟩,⟨⟨Z743,Z4136,Z743,Z743⟩,(R u1 Z1653 1),Z2485,Z3642⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3864,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,(R u71 Z2000 71),Z2910⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3957,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1389,Z2265,(R u96 Z3303 96)⟩,⟨⟨Z613,Z4040,Z613,Z613⟩,(R u96 Z1520 96),Z2384,Z3489⟩,⟨⟨Z845,(R Z4159 u117 117),Z845,Z845⟩,Z1749,Z2653,Z3689⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,(R u71 Z1152 71),Z2043,(R Z3103 u123 123)⟩,⟨⟨Z431,Z3977,Z431,Z431⟩,(R u96 Z1413 96),Z2311,Z3324⟩,⟨⟨(R u6 Z651 6),Z4061,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u91 Z1567 91) 96),Z2418,Z3521⟩,⟨(R Z924 u27 27),(R Z1825 u44 44),Z2691,Z3735⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3915,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u96 Z1204 96),(R (R Z2138 u44 44) u58 58),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩,⟨⟨(R (R Z500 u27 27) u43 43),Z3999,(R (R Z500 u27 27) u43 43),(R (R Z500 u27 27) u43 43)⟩,Z1450,Z2340,Z3380⟩,⟨⟨(R u7 Z695 7),(R Z4108 u117 117),(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1621 96),(R (R Z2458 u44 44) u64 64),Z3591⟩,⟨Z977,Z1880,(R u54 (R Z2778 u50 50) 54),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1065 6),(R u7 Z1968 7),(R Z2856 u117 117)⟩,⟨⟨(R u71 Z310 71),Z3939,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1317 u89 89) u122 122),(R u107 Z2253 107),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,(R Z1502 u32 32),Z2368,Z3445⟩,⟨⟨(R Z763 u32 32),(R Z4141 u115 115),(R Z763 u32 32),(R Z763 u32 32)⟩,Z1694,(R u114 (R u113 Z2571 113) 114),Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1120 7),Z2011,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z376 1),Z3963,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1400 u27 27) u32 32),Z2276,Z3307⟩,⟨⟨Z625,Z4045,Z625,Z625⟩,Z1526,Z2392,Z3500⟩,⟨⟨(R Z870 u50 50),Z4163,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u107 Z1777 107),Z2657,Z3697⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3899,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1158,Z2051,(R u57 Z3112 57)⟩,⟨⟨Z440,Z3981,Z440,Z440⟩,(R u96 Z1418 96),(R (R Z2327 u105 105) u125 125),Z3333⟩,⟨⟨(R u70 Z667 70),Z4081,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1572 91),Z2422,Z3546⟩,⟨Z952,Z1836,(R u54 Z2703 54),Z3746⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3921,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u57 Z1225 57),(R (R Z2143 u44 44) u58 58),(R (R Z3210 u118 118) u122 122)⟩,⟨⟨(R u107 Z507 107),(R Z4005 u117 117),(R u107 Z507 107),(R u107 Z507 107)⟩,Z1454,Z2345,Z3386⟩,⟨⟨(R u7 Z703 7),Z4112,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1625 96),Z2462,Z3602⟩,⟨Z999,(R u6 Z1912 6),Z2811,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u54 (R u6 Z1076 6) 54),(R u7 Z1977 7),(R u54 Z2863 54)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3944,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1356 91),(R u107 Z2257 107),(R u96 Z3294 96)⟩,⟨⟨Z580,Z4029,Z580,Z580⟩,(R u96 Z1511 96),Z2374,Z3469⟩,⟨⟨(R u96 Z777 96),Z4145,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1716 u50 50),Z2601,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1127 7),Z2023,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z386 1),(R Z3969 u117 117),(R u1 Z386 1),(R u1 Z386 1)⟩,(R u91 Z1405 91),Z2287,Z3311⟩,⟨⟨(R u6 Z635 6),Z4051,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1550,(R Z2408 u43 43),Z3508⟩,⟨⟨(R u114 Z889 114),Z4167,(R u114 Z889 114),(R u114 Z889 114)⟩,Z1806,Z2667,Z3706⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3903,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z1184 u32 32),(R u57 Z2072 57),(R u57 Z3122 57)⟩,⟨⟨Z451,Z3987,Z451,Z451⟩,Z1428,Z2331,Z3341⟩,⟨⟨(R u70 Z674 70),Z4086,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1578 91),Z2432,Z3566⟩,⟨Z959,Z1850,(R u54 Z2755 54),Z3754⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3927 u115 115),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1269,(R (R Z2167 u105 105) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z527,Z4009,Z527,Z527⟩,(R (R Z1477 u89 89) u125 125),Z2354,Z3417⟩,⟨⟨(R u71 Z717 71),(R Z4118 u117 117),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1634 96),Z2469,Z3611⟩,⟨Z1004,(R u6 Z1923 6),Z2815,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u70 Z1091 70),(R u71 Z1993 71),(R Z2906 u118 118)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2261,(R u96 Z3299 96)⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,Z1516,Z2379,Z3477⟩,⟨⟨(R u1 Z795 1),(R Z4155 u115 115),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u114 Z1736 114),(R Z2619 u59 59),Z3666⟩⟩,⟨⟨⟨Z161,Z3882,Z161,Z161⟩,(R u71 Z1142 71),Z2035,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3973,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u91 Z1409 91),Z2299,Z3320⟩,⟨⟨(R u6 Z644 6),(R Z4057 u115 115),(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1563 96),(R u107 Z2413 107),Z3514⟩,⟨Z905,(R Z1821 u44 44),(R u114 Z2686 114),Z3712⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3907,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1196,(R Z2086 u43 43),(R u54 Z3178 54)⟩,⟨⟨Z468,Z3993,Z468,Z468⟩,Z1440,Z2335,Z3373⟩,⟨⟨Z686,Z4102,Z686,Z686⟩,(R u96 Z1617 96),Z2444,Z3581⟩,⟨Z972,Z1866,(R u54 Z2762 54),Z3759⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3931,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1275,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z549 u44 44),Z4013,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1481,Z2359,Z3427⟩,⟨⟨(R u71 Z729 71),Z4122,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1638 96),Z2476,Z3633⟩,⟨Z1022,(R u70 Z1940 70),Z2820,Z3816⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444456 ok2444456)
