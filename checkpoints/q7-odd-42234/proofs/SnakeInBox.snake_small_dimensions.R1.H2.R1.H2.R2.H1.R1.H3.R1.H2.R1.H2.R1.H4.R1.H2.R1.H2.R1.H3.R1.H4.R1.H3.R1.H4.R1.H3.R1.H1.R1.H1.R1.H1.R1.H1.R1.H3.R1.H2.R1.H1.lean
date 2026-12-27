import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 2064508) (lf 58827831861283) (lf 58827831861283)) (lf 69823216672815) (lf 14832853205)) (node (node (lf 810733705035423890) (lf 3440955) (lf 810733705035423890) (lf 810733705035423890)) (lf 11216124835161333678124) (lf 55531042021443) (lf 128108474425509)) (node (node (lf 6241361941) (lf 3424633) (lf 6241361941) (lf 6241361941)) (lf 135802505322663) (lf 7315497035) (lf 132507057873125)) (node (node (lf 15235113123) (lf 109963377180726) (lf 15235113123) (lf 15235113123)) (lf 105016045559979) (lf 14698569875) (lf 1085498367919390896))) (node (node (node (lf 630829) (lf 3293455) (lf 630829) (lf 630829)) (lf 1417261) (lf 140200551866543) (lf 9298154428528259072156)) (node (node (lf 100065759912082) (lf 3195211) (lf 100065759912082) (lf 100065759912082)) (lf 1080969475564863656) (lf 1026937276696404162) (lf 128108474212521)) (node (node (lf 2214846487) (lf 3441023) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 15906611405) (lf 9298240007368016167116)) (node (node (lf 99517413531813) (lf 128655343566906) (lf 99517413531813) (lf 99517413531813)) (lf 68723839311931) (lf 990909030104334484) (lf 17114783927))) (node (node (node (lf 5570207763) (lf 3178789) (lf 5570207763) (lf 5570207763)) (lf 15906250925) (lf 106115691421881) (lf 1144036915530023070)) (node (node (lf 6789122479188201341064) (lf 3277149) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12282388627) (lf 114912455598217) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 14966972619) (lf 132507192090831)) (node (node (lf 100617059377319) (lf 119860189937736) (lf 100617059377319) (lf 100617059377319)) (lf 106115557187741) (lf 1549304248150851608) (lf 1711436585126035516))) (node (node (node (lf 46732801122323) (lf 3178801) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 5033746499) (lf 7181459491)) (node (node (lf 102814874558611) (lf 3309935) (lf 102814874558611) (lf 102814874558611)) (lf 101716973625493) (lf 12175328513094859710530) (lf 68727060930667)) (node (node (lf 864779649745649816) (lf 139649252048936) (lf 864779649745649816) (lf 864779649745649816)) (lf 136902151184537) (lf 16174948553) (lf 1657386792662171696)) (node (node (lf 128104447402121) (lf 125358956118106) (lf 128104447402121) (lf 128104447402121)) (lf 9298023808194401697948) (lf 122610245066955) (lf 1720444884026638398)))) (node (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 138554169589866) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405495) (lf 121510733455565)) (node (node (lf 954862087519273109) (lf 3277119) (lf 954862087519273109) (lf 954862087519273109)) (lf 132503030849709) (lf 112713432342723) (lf 128108474179749)) (node (node (lf 10537361557) (lf 3187075) (lf 10537361557) (lf 10537361557)) (lf 9076653869361651925142) (lf 6241755205) (lf 139104127639781)) (node (node (lf 55528894275619) (lf 1490998) (lf 55528894275619) (lf 55528894275619)) (lf 103916399583387) (lf 46734814781461) (lf 811059))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (lf 4094042157) (lf 7084410014100092207262) (lf 6376087583)) (node (node (lf 18143619768341) (lf 3342673) (lf 18143619768341) (lf 18143619768341)) (lf 3557187619) (lf 43435608825923) (lf 136904835670185)) (node (node (lf 4228112411) (lf 92369177608216) (lf 4228112411) (lf 4228112411)) (lf 35737953542169) (lf 5436465223) (lf 9298226494919463764140)) (node (node (lf 810742502202319010) (lf 139650460008506) (lf 810742502202319010) (lf 810742502202319010)) (lf 68723570860077) (lf 6376022039) (lf 136905775456441))) (node (node (node (lf 10134659219) (lf 3162407) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488486564) (lf 106115557171377) (lf 14832771233)) (node (node (lf 828750302635278472) (lf 3195235) (lf 828750302635278472) (lf 828750302635278472)) (lf 1482805) (lf 936859236700815496) (lf 130307900137643)) (node (node (lf 1318945) (lf 100066832859176) (lf 1318945) (lf 1318945)) (lf 136902151184567) (lf 16040845519) (lf 140203773485263)) (node (node (lf 100067236446375) (lf 131954818023496) (lf 100067236446375) (lf 100067236446375)) (lf 139100906021045) (lf 52232909905995) (lf 16980476092))) (node (node (node (lf 10182836931263069331474) (lf 3391797) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 12819226795) (lf 13624713411) (lf 15369789603)) (node (node (lf 120407194820755) (lf 3441009) (lf 120407194820755) (lf 120407194820755)) (lf 828761849185206420) (lf 120410282221763) (lf 59930565189709)) (node (node (lf 6644080675) (lf 109963242962996) (lf 6644080675) (lf 6644080675)) (lf 9150449853405433594008) (lf 6107603027) (lf 132507192107241)) (node (node (lf 101716705222793) (lf 136354072559706) (lf 101716705222793) (lf 101716705222793)) (lf 1564735) (lf 999920078253867162) (lf 140204243271902)))) (node (node (node (node (lf 40134926082057) (lf 3244301) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167038635) (lf 139654083887216) (lf 129205167038635) (lf 129205167038635)) (lf 106115691372719) (lf 139103053766813)) (node (node (lf 3691192343) (lf 3440961) (lf 3691192343) (lf 3691192343)) (lf 106114751766697) (lf 125907840311491) (lf 1044961022799544484)) (node (node (lf 12684894365) (lf 3416479) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 13758980293) (lf 139104127639725)) (node (node (lf 55528894341157) (lf 138550679928886) (lf 55528894341157) (lf 55528894341157)) (lf 102816351084699) (lf 51132995510293) (lf 2023635))) (node (node (node (lf 647215) (lf 3211543) (lf 647215) (lf 647215)) (lf 7315365933) (lf 9371810785588483047582) (lf 8523603999)) (node (node (lf 88520954929301) (lf 3408215) (lf 88520954929301) (lf 88520954929301)) (lf 3691405331) (lf 13423403202) (lf 1117020815994978472)) (node (node (lf 6375858207) (lf 105563317338136) (lf 6375858207) (lf 6375858207)) (lf 66524279119897) (lf 7449731143) (lf 62129856929871)) (node (node (lf 1026919682631073957) (lf 125357211287616) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 68723839311925) (lf 696345) (lf 136905708339384))) (node (node (node (lf 10403111059) (lf 3424553) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 869299194305118384) (lf 122060556337312)) (node (node (lf 50031738724379) (lf 3457381) (lf 50031738724379) (lf 50031738724379)) (lf 11363446580124630417428) (lf 1044949476249731208) (lf 129207851638955)) (node (node (lf 10805829789) (lf 116559507521576) (lf 10805829789) (lf 10805829789)) (lf 106115288703145) (lf 62127843418185) (lf 1080995317913600174)) (node (node (lf 31339370061861) (lf 119860995244116) (lf 31339370061861) (lf 31339370061861)) (lf 106115557138589) (lf 12765561280206010400794) (lf 139104060407996))) (node (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (lf 16040583343) (lf 14161600707) (lf 1876069)) (node (node (lf 981871590655615122) (lf 3391859) (lf 981871590655615122) (lf 981871590655615122)) (lf 11437260579666835947558) (lf 129206509461699) (lf 68727060930661)) (node (node (lf 11208532131) (lf 1474612) (lf 11208532131) (lf 11208532131)) (lf 1531963) (lf 680003) (lf 132507191877809)) (node (node (lf 8560118009301034123428) (lf 128658162139236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356211759) (lf 1810525) (lf 1148553160883421374)))) (node (node (node (node (lf 13423018121) (lf 3162383) (lf 13423018121) (lf 13423018121)) (lf 129205167022243) (lf 140200686117023) (lf 16980353229)) (node (node (lf 100615582834835) (lf 3342661) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912544936) (lf 125908377215173) (lf 132506789388489)) (node (node (lf 14832607389) (lf 3539325) (lf 14832607389) (lf 14832607389)) (lf 66524279136309) (lf 14832771277) (lf 139104396091597)) (node (node (lf 125905424130211) (lf 116560715481146) (lf 125905424130211) (lf 125905424130211)) (lf 846779546229620890) (lf 121510330671253) (lf 1728691))) (node (node (node (lf 1695919) (lf 3244315) (lf 1695919) (lf 1695919)) (lf 12684992683) (lf 11806208975238779568160) (lf 17114587343)) (node (node (lf 88520954912905) (lf 3359067) (lf 88520954912905) (lf 88520954912905)) (lf 12148170915) (lf 44535120437257) (lf 59930565173291)) (node (node (lf 14966595743) (lf 125354526933016) (lf 14966595743) (lf 14966595743)) (lf 66524279021593) (lf 14027448519) (lf 69826438324271)) (node (node (lf 1324083581899038754) (lf 136352327729216) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 68723570810909) (lf 8120868937) (lf 208915598770268))) (node (node (node (lf 7748434236364146507923) (lf 3195179) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228243495) (lf 869298094524989600) (lf 7181475939)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995733) (lf 50033081278531) (lf 1062978719843958954)) (node (node (lf 106113677893785) (lf 128654135607336) (lf 106113677893785) (lf 106113677893785)) (lf 136901614280873) (lf 16174948559) (lf 62129856946257)) (node (node (lf 10920724719606218129416) (lf 131955623329876) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 139100905971885) (lf 122610379350171) (lf 210015244632126))) (node (node (node (lf 99516339658901) (lf 3522871) (lf 99516339658901) (lf 99516339658901)) (lf 62125695688745) (lf 8338874188302428700867) (lf 1603340847750594596)) (node (node (lf 6241361947) (lf 3539315) (lf 6241361947) (lf 6241361947)) (lf 135802505339063) (lf 1053955576194228418) (lf 68727060930605)) (node (node (lf 11476983971) (lf 138550545711156) (lf 11476983971) (lf 11476983971)) (lf 11584834534455804051482) (lf 14698586323) (lf 132506789224625)) (node (node (lf 8560118009301034107016) (lf 139653278580836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 69823350956063) (lf 68725718556749) (lf 3219847))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 10994520702001000833058) (lf 2080894) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 69823216672799) (lf 14832853197)) (node (node (lf 954848893111279762) (lf 3506491) (lf 954848893111279762) (lf 954848893111279762)) (lf 11216124835161333661736) (lf 55531042054213) (lf 125909316706469)) (node (node (lf 6241624093) (lf 3449251) (lf 6241624093) (lf 6241624093)) (lf 135801968320663) (lf 5436448837) (lf 139104396091627)) (node (node (lf 8338730055520019054755) (lf 116560447045686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 105016045559963) (lf 981901281160872082) (lf 1085498367650955440))) (node (node (node (lf 147339658756124) (lf 3326223) (lf 147339658756124) (lf 147339658756124)) (lf 3020251173) (lf 140200551866527) (lf 1826911)) (node (node (lf 100066162573463) (lf 3457359) (lf 100066162573463) (lf 100066162573463)) (lf 1466419) (lf 1026937276964839618) (lf 136905372803273)) (node (node (lf 4228128799) (lf 3473791) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 8707854109071898132676) (lf 9298240007368016167084)) (node (node (lf 125905692598437) (lf 131953878499386) (lf 125905692598437) (lf 125905692598437)) (lf 33539064504365) (lf 120960574849172) (lf 139654621749430))) (node (node (node (lf 1812127763) (lf 3195173) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 106115691421857) (lf 14967087313)) (node (node (lf 720660063086346376) (lf 3342685) (lf 720660063086346376) (lf 720660063086346376)) (lf 12550824099) (lf 128106595131529) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 138548666662936) (lf 14966579351) (lf 14966579351)) (lf 136901614297269) (lf 16040714443) (lf 132507192090799)) (node (node (lf 100617059360931) (lf 125357748158536) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472891) (lf 1794139) (lf 1711436585126035516))) (node (node (node (lf 29139004497941) (lf 3211569) (lf 29139004497941) (lf 29139004497941)) (lf 12819243183) (lf 6644359235) (lf 13060772240729089523746)) (node (node (lf 120407060603027) (lf 3342703) (lf 120407060603027) (lf 120407060603027)) (lf 103915996881045) (lf 113813212455107) (lf 62129722712141)) (node (node (lf 1335331) (lf 100067638165556) (lf 1335331) (lf 1335331)) (lf 136901614182553) (lf 1080978823360118984) (lf 13577312605488510795824)) (node (node (lf 101716705222821) (lf 1785946) (lf 101716705222821) (lf 101716705222821)) (lf 9298023808194401632412) (lf 122610245066907) (lf 140204310388927)))) (node (node (node (node (lf 1597587) (lf 3211529) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 139653681234026) (lf 129204361732267) (lf 129204361732267)) (lf 106115691405487) (lf 139103053766869)) (node (node (lf 1237015) (lf 3350935) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 117111478853827) (lf 130307497435301)) (node (node (lf 12684861595) (lf 3219847) (lf 12684861595) (lf 12684861595)) (lf 9076626847213796245654) (lf 7315497029) (lf 130307900350669)) (node (node (lf 29140078370853) (lf 128655075131446) (lf 29140078370853) (lf 29140078370853)) (lf 105015911276715) (lf 6241820741) (lf 679987))) (node (node (node (lf 13691617436) (lf 3195157) (lf 13691617436) (lf 13691617436)) (lf 7315267629) (lf 9371810785588751548590) (lf 69825364451407)) (node (node (lf 2214797333) (lf 3391829) (lf 2214797333) (lf 2214797333)) (lf 3557187603) (lf 5302198343) (lf 1117024664621449416)) (node (node (lf 6375596059) (lf 98966247473176) (lf 6375596059) (lf 6375596059)) (lf 66524816023605) (lf 6376005711) (lf 9298240007367613317292)) (node (node (lf 1026915284316102818) (lf 109964048269376) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570860061) (lf 1540282755110715414) (lf 16712122600))) (node (node (node (lf 10403094675) (lf 3211559) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 106115557171361) (lf 14899970256)) (node (node (lf 828750302635262088) (lf 3375461) (lf 828750302635262088) (lf 828750302635262088)) (lf 33538661834789) (lf 8560226109437932765320) (lf 131407411962059)) (node (node (lf 1297054836638056472) (lf 102265856147496) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 101717107875993) (lf 8781650092566125297862) (lf 140203773485231)) (node (node (lf 100067236438178) (lf 136352864600136) (lf 100067236438178) (lf 100067236438178)) (lf 139100906021037) (lf 52232909905947) (lf 16980345020))) (node (node (node (lf 10182981046451145187346) (lf 3424565) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 14161584323) (lf 15772442819)) (node (node (lf 120409073901723) (lf 3457393) (lf 120409073901723) (lf 120409073901723)) (lf 846776247694688404) (lf 129206375243971) (lf 59930565189677)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (lf 9150418326558640242840) (lf 5704933443) (lf 132507192107217)) (node (node (lf 128105521225897) (lf 138553095848026) (lf 128105521225897) (lf 128105521225897)) (lf 35738356244535) (lf 999920078253801626) (lf 140204243271870)))) (node (node (node (node (lf 145140366901257) (lf 3260685) (lf 145140366901257) (lf 145140366901257)) (node (lf 102816082649251) (lf 138555109113976) (lf 102816082649251) (lf 102816082649251)) (lf 106115691372703) (lf 14832804045)) (node (node (lf 3691175955) (lf 3522881) (lf 3691175955) (lf 3691175955)) (lf 132503030833321) (lf 125908377182403) (lf 1062975421309026468)) (node (node (lf 14832378013) (lf 3441021) (lf 14832378013) (lf 14832378013)) (lf 35737953558581) (lf 14832738507) (lf 139104396091621)) (node (node (lf 10773348923201055662114) (lf 139650191573046) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 855787295844221098) (lf 12544200348022960848916) (lf 2023603))) (node (node (node (lf 148439304618014) (lf 3277079) (lf 148439304618014) (lf 148439304618014)) (lf 90673421238059478307651620) (lf 9371806279240076607646) (lf 14967070927)) (node (node (lf 101715094462613) (lf 3424599) (lf 101715094462613) (lf 101715094462613)) (lf 3959840803) (lf 13826064583) (lf 1117024664621220008)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 35737953443865) (lf 7449862223) (lf 69826572574799)) (node (node (lf 1368103) (lf 1572928) (lf 1368103) (lf 1368103)) (lf 68723839311917) (lf 991305) (lf 16712007864))) (node (node (node (lf 14161207443) (lf 3457321) (lf 14161207443) (lf 14161207443)) (lf 3154468903) (lf 869299194305118368) (lf 14899871904)) (node (node (lf 50029859659795) (lf 3539301) (lf 50029859659795) (lf 50029859659795)) (lf 11363464594523139899412) (lf 1663051) (lf 1071986469458690250)) (node (node (lf 106113677910169) (lf 119858042454056) (lf 106113677910169) (lf 106113677910169)) (lf 106115288703129) (lf 1513254010252525640) (lf 1144046262788145326)) (node (node (lf 10920724719606218145828) (lf 125358553464916) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 139101174472885) (lf 12765570287405265141786) (lf 2089087))) (node (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (lf 8781505959783715651750) (lf 15235342531) (lf 59930162520101)) (node (node (lf 1286173) (lf 3424627) (lf 1286173) (lf 1286173)) (lf 11437260579666835947542) (lf 129207314800843) (lf 62129722662989)) (node (node (lf 11476967587) (lf 128654940913716) (lf 11476967587) (lf 11476967587)) (lf 34638710399003) (lf 679955) (lf 132507057856721)) (node (node (lf 8560081976655523119240) (lf 131956697071716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356211743) (lf 68725718605909) (lf 3162371)))) (node (node (node (node (lf 13423149193) (lf 3211535) (lf 13423149193) (lf 13423149193)) (lf 837765199746654370) (lf 105015911309487) (lf 16980353181)) (node (node (lf 100615985504407) (lf 3227975) (lf 100615985504407) (lf 100615985504407)) (lf 1080961229026328744) (lf 125908377247941) (lf 132506789388457)) (node (node (lf 8117414157133615939732) (lf 3359103) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 15906513101) (lf 139104396091565)) (node (node (lf 99517413499043) (lf 119859250413626) (lf 99517413499043) (lf 99517413499043)) (lf 855786745484361882) (lf 120960574963908) (lf 135255098540210))) (node (node (node (lf 13825851550) (lf 3277083) (lf 13825851550) (lf 13825851550)) (lf 15906218155) (lf 11806208975238779502624) (lf 17114587295)) (node (node (lf 101715631349909) (lf 3391835) (lf 101715631349909) (lf 101715631349909)) (lf 12148170899) (lf 128106595147973) (lf 61030076801099)) (node (node (lf 10671579287) (lf 1245208) (lf 10671579287) (lf 10671579287)) (lf 94300641436780481776779288) (lf 14966989007) (lf 13503521126143666798638)) (node (node (lf 1324087980348203042) (lf 138551351017536) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 95507501207548606221221916) (lf 5704851481) (lf 208915598770236))) (node (node (node (lf 1220629) (lf 3244331) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 1597507) (lf 6778806339)) (node (node (lf 10404368998033204142098) (lf 3309933) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 58829979639883) (lf 1071985919098699946)) (node (node (lf 10805813401) (lf 131952670539816) (lf 10805813401) (lf 10805813401)) (lf 136901614280857) (lf 14027432137) (lf 62129856946225)) (node (node (lf 128104447402149) (lf 136353669906516) (lf 128104447402149) (lf 128104447402149)) (lf 139100905971869) (lf 121510733439179) (lf 210015244501054))) (node (node (node (lf 117108525703317) (lf 3277113) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 1613893) (lf 1603336999258325028)) (node (node (lf 2214830101) (lf 3252619) (lf 2214830101) (lf 2214830101)) (lf 101717107859607) (lf 1679437) (lf 68726792429645)) (node (node (lf 12013854883) (lf 139650057355316) (lf 12013854883) (lf 12013854883)) (lf 11584825526706189451290) (lf 14295916739) (lf 1085498367919587536)) (node (node (lf 1400875) (lf 1917034) (lf 1400875) (lf 1400875)) (lf 69823216705591) (lf 68725718556701) (lf 3227907))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 10994736874783114616866) (lf 131957099724906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 96111964126363120197550110) (lf 16980353243)) (node (node (lf 954862087250813074) (lf 3522875) (lf 954862087250813074) (lf 954862087250813074)) (lf 97318524526761) (lf 55531042086981) (lf 130307766132933)) (node (node (lf 85837127663781805736280084) (lf 3473785) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 7010591510958326464662) (lf 6241787981) (lf 132507057873101)) (node (node (lf 1351717) (lf 119858981978166) (lf 1351717) (lf 1351717)) (lf 103916399648939) (lf 1744981) (lf 1085497268139327664))) (node (node (node (lf 1417373) (lf 3391763) (lf 1417373) (lf 1417373)) (lf 7315234859) (lf 140200551833775) (lf 6376087631)) (node (node (lf 100066162565266) (lf 3178833) (lf 100066162565266) (lf 100066162565266)) (lf 3691421747) (lf 1026937276964864197) (lf 136905372803241)) (node (node (lf 6375612447) (lf 3506559) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 1695823) (lf 8855504637150434525356)) (node (node (lf 125906229469349) (lf 136351925076026) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504349) (lf 778323) (lf 2039929))) (node (node (node (lf 5570256915) (lf 3227941) (lf 5570256915) (lf 5570256915)) (lf 15906218149) (lf 106115691389089) (lf 14967087265)) (node (node (lf 828750302635278484) (lf 3318163) (lf 828750302635278484) (lf 828750302635278484)) (lf 12550824083) (lf 128107132035209) (lf 131407546245323)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 106115288719529) (lf 14966972615) (lf 140203907735759)) (node (node (lf 95668787273890) (lf 1638472) (lf 95668787273890) (lf 95668787273890)) (lf 103916399665325) (lf 52233044189211) (lf 139104127525053))) (node (node (node (lf 46732801155093) (lf 3309873) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 6644392003) (lf 15772459235)) (node (node (lf 120409073885339) (lf 3375473) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571364) (lf 120410416455883) (lf 62129722712109)) (node (node (lf 2617548835) (lf 102266661453876) (lf 2617548835) (lf 2617548835)) (lf 7084382990303170461848) (lf 1728595) (lf 1657386792661942320)) (node (node (lf 128104984289445) (lf 128657491050586) (lf 128104984289445) (lf 128104984289445)) (lf 9298010295745849426076) (lf 122610245001371) (lf 140204310257855)))) (node (node (node (node (lf 1597603) (lf 3178765) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 136355548954736) (lf 102815948431523) (lf 102815948431523)) (lf 106115691405471) (lf 121510733455517)) (node (node (lf 30238247673875) (lf 3375425) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 125907571876035) (lf 1062977070778040516)) (node (node (lf 14832345243) (lf 3375485) (lf 14832345243) (lf 14832345243)) (lf 9076653869361651826838) (lf 7315628109) (lf 130307900350637)) (node (node (lf 55528357437477) (lf 131953610063926) (lf 55528357437477) (lf 55528357437477)) (lf 105015911276699) (lf 6241820693) (lf 203416228479026))) (node (node (node (lf 385055) (lf 3227925) (lf 385055) (lf 385055)) (lf 4094009381) (lf 9371810785588751548574) (lf 69825364451359)) (node (node (lf 1677893641) (lf 3424597) (lf 1677893641) (lf 1677893641)) (lf 3959873587) (lf 1468216364308684866) (lf 1117024664621449384)) (node (node (lf 4228112407) (lf 100065759117336) (lf 4228112407) (lf 4228112407)) (lf 31339638497305) (lf 7449747535) (lf 1957999)) (node (node (lf 1026919682362613922) (lf 116561118134336) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 35738221977645) (lf 696393) (lf 136905708339384))) (node (node (node (lf 12013707411) (lf 3227943) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 106115557105825) (lf 122060556337312)) (node (node (lf 1269787) (lf 3391845) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 1044945627757707400) (lf 131407411962027)) (node (node (lf 88521357631641) (lf 105564391079976) (lf 88521357631641) (lf 88521357631641)) (lf 136901614297257) (lf 1712209) (lf 1144046262788374734)) (node (node (lf 1384489) (lf 138551887888456) (lf 1384489) (lf 1384489)) (lf 139100906021021) (lf 12765570287955625001034) (lf 139104060407996))) (node (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (lf 12819226791) (lf 15235326147) (lf 15772442787)) (node (node (lf 120409073868947) (lf 3482023) (lf 120409073868947) (lf 120409073868947)) (lf 846777897163456660) (lf 129207314784459) (lf 68726792478797)) (node (node (lf 3422871587) (lf 119858847760436) (lf 3422871587) (lf 3422871587)) (lf 9150449853405433495704) (lf 5704933395) (lf 132507192107185)) (node (node (lf 128104984289417) (lf 139652607492186) (lf 128104984289417) (lf 128104984289417)) (lf 35738356244511) (lf 990912328639266970) (lf 140204243140798)))) (node (node (node (node (lf 110512261243017) (lf 3293453) (lf 110512261243017) (lf 110512261243017)) (node (lf 129204361715875) (lf 139654620758136) (lf 129204361715875) (lf 129204361715875)) (lf 140200686117047) (lf 16980353237)) (node (node (lf 3691241495) (lf 3547567) (lf 3691241495) (lf 3691241495)) (lf 132504104607917) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 12684861589) (lf 3473789) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 15906480331) (lf 132507057823949)) (node (node (lf 95119098552483) (lf 105565599039546) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844221082) (lf 121510330785989) (lf 1859795))) (node (node (node (lf 1433759) (lf 3162395) (lf 1433759) (lf 1433759)) (lf 11879686315) (lf 1581121) (lf 17114587355)) (node (node (lf 88520954929289) (lf 3539287) (lf 88520954929289) (lf 88520954929289)) (lf 12282405043) (lf 13826056386) (lf 1925227)) (node (node (lf 10805829783) (lf 116558433779736) (lf 10805829783) (lf 10805829783)) (lf 66524816023593) (lf 100949364644900102929465414) (lf 69826572574767)) (node (node (lf 30239321546787) (lf 128655746220096) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311901) (lf 598041) (lf 2072701))) (node (node (node (lf 12013756563) (lf 3522857) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 869299194305052832) (lf 14765654176)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608667668) (lf 50032947060803) (lf 1071986469458690218)) (node (node (lf 10805829785) (lf 125355600674856) (lf 10805829785) (lf 10805829785)) (lf 136902151184565) (lf 14027448521) (lf 1144045712696787118)) (node (node (lf 10920724715757726105608) (lf 1736788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 139101174472877) (lf 122610379350227) (lf 69826438225983))) (node (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 14161633475) (lf 55531981545509)) (node (node (lf 2214830107) (lf 3473779) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835849238) (lf 129207314768067) (lf 62129722662957)) (node (node (lf 12013838499) (lf 131953475846196) (lf 12013838499) (lf 12013838499)) (lf 34638576115739) (lf 6107586627) (lf 132507057856689)) (node (node (lf 8560118005452542083208) (lf 136354743648356) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956087) (lf 68725718605901) (lf 3187075)))) (node (node (node (node (lf 368669) (lf 3244303) (lf 368669) (lf 368669)) (lf 1053937981860438178) (lf 105015911309471) (lf 139103053717709)) (node (node (lf 100615985488019) (lf 3342663) (lf 100615985488019) (lf 100615985488019)) (lf 1080969475564880044) (lf 954875284611965122) (lf 136904835899593)) (node (node (lf 1302559) (lf 3383707) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 14832738501) (lf 139104127590605)) (node (node (lf 125905692565667) (lf 125356808634426) (lf 125905692565667) (lf 125905692565667)) (lf 1548349) (lf 120960574963860) (lf 17114800375))) (node (node (node (lf 1204243) (lf 3490077) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 11806208975238511067168) (lf 140202699612367)) (node (node (lf 101715094446217) (lf 3440987) (lf 101715094446217) (lf 101715094446217)) (lf 12550856883) (lf 128107132035271) (lf 61030076801067)) (node (node (lf 12819095707) (lf 128653061865496) (lf 12819095707) (lf 12819095707)) (lf 106115288719541) (lf 16040730831) (lf 13503584176538449985582)) (node (node (lf 96218610196643) (lf 139650862661696) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187765) (lf 8120868889) (lf 208915598639164))) (node (node (node (lf 29138736029715) (lf 3309867) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 5033730115) (lf 6778806307)) (node (node (lf 102815008792731) (lf 3342701) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 58829979607107) (lf 1941613)) (node (node (lf 12953329821) (lf 136350717116456) (lf 12953329821) (lf 12953329821)) (lf 106115288604825) (lf 132505178579145) (lf 62129722499121)) (node (node (lf 128104984289447) (lf 138552693194836) (lf 128104984289447) (lf 128104984289447)) (lf 7084401006900703232156) (lf 121510733439131) (lf 1720444884026638398))) (node (node (node (lf 117110136316053) (lf 3359035) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446953) (lf 55530236715075) (lf 1603340847750348836)) (node (node (lf 6241394717) (lf 3375481) (lf 6241394717) (lf 6241394717)) (lf 135802102669479) (lf 5167996997) (lf 68726792429613)) (node (node (lf 15235080355) (lf 102266795671606) (lf 15235080355) (lf 15235080355)) (lf 11584834533905444192282) (lf 14295916691) (lf 1085498367919587504)) (node (node (lf 58827831877675) (lf 1966192) (lf 58827831877675) (lf 58827831877675)) (lf 69823216705583) (lf 12839352759550854397980) (lf 3293443))))) (node (node (node (node (node (lf 141841429446674) (lf 3547567) (lf 141841429446674) (lf 141841429446674)) (node (lf 96218878664867) (lf 136355146301546) (lf 96218878664867) (lf 96218878664867)) (lf 96114251527134608856825886) (lf 14832853149)) (node (node (lf 954862087519248530) (lf 3277117) (lf 954862087519248530) (lf 954862087519248530)) (lf 106114751783085) (lf 11953868503918762827842) (lf 130307766132901)) (node (node (lf 10805813403) (lf 3539321) (lf 10805813403) (lf 10805813403)) (lf 9076653869361651925158) (lf 7315529805) (lf 132507057873069)) (node (node (lf 29139809902627) (lf 125356540198966) (lf 29139809902627) (lf 29139809902627)) (lf 103916399648923) (lf 51132995624981) (lf 811091))) (node (node (node (lf 1679517) (lf 3490067) (lf 1679517) (lf 1679517)) (lf 3288703013) (lf 140200551833759) (lf 8523604059)) (node (node (lf 1253401) (lf 3211601) (lf 1253401) (lf 1253401)) (lf 3959857203) (lf 1630279) (lf 132506789159081)) (node (node (lf 2080595991) (lf 3539327) (lf 2080595991) (lf 2080595991)) (lf 35737953542185) (lf 5436465227) (lf 9298240007368015970476)) (node (node (lf 125906229502117) (lf 138550948364346) (lf 125906229502117) (lf 125906229502117)) (lf 68723570860085) (lf 778263) (lf 25233924152))) (node (node (node (lf 82814444134824463330082835) (lf 3309861) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 15906349229) (lf 106115691323553) (lf 14966988961)) (node (node (lf 828746454143238280) (lf 3514795) (lf 828746454143238280) (lf 828746454143238280)) (lf 6863008549520194945170) (lf 1044949476249747652) (lf 131407546245291)) (node (node (lf 8191210140627843104918) (lf 98967321215016) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115288719513) (lf 16040714439) (lf 140203907735727)) (node (node (lf 100066833784994) (lf 128656283091016) (lf 100066833784994) (lf 100066833784994)) (lf 103916399665309) (lf 51133398278171) (lf 16980476124))) (node (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 13356277955) (lf 15369789635)) (node (node (lf 102815008776339) (lf 3408241) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571348) (lf 129206509478091) (lf 68726792478821)) (node (node (lf 2885984291) (lf 105565196386356) (lf 2885984291) (lf 2885984291)) (lf 9150449853405433594024) (lf 696403) (lf 1657386792527724592)) (node (node (lf 128105521160357) (lf 131956025983066) (lf 128105521160357) (lf 128105521160357)) (lf 9298023808193998979228) (lf 999920078253867210) (lf 140203773386943)))) (node (node (node (node (lf 13020446866) (lf 3195149) (lf 13020446866) (lf 13020446866)) (node (lf 129204227498147) (lf 138554572243056) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117051) (lf 139103053766861)) (node (node (lf 1677910035) (lf 3408193) (lf 1677910035) (lf 1677910035)) (lf 132504104607919) (lf 117111747289283) (lf 1062977070778040484)) (node (node (lf 10805813397) (lf 3391869) (lf 10805813397) (lf 10805813397)) (lf 9076653868811560468630) (lf 14027432139) (lf 139104127639757)) (node (node (lf 55528894308389) (lf 136351656640566) (lf 55528894308389) (lf 55528894308389)) (lf 105015911211163) (lf 5704818709) (lf 2023651))) (node (node (node (lf 647199) (lf 3277077) (lf 647199) (lf 647199)) (lf 7315234853) (lf 9371810785588751483038) (lf 8523604047)) (node (node (lf 3825410069) (lf 3359063) (lf 3825410069) (lf 3825410069)) (lf 3691405347) (lf 113812943986883) (lf 1080992018976014504)) (node (node (lf 6375596055) (lf 102264782405656) (lf 6375596055) (lf 6375596055)) (lf 66524279119913) (lf 7449731147) (lf 69826572574827)) (node (node (lf 1026919682631049378) (lf 119859653066816) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738221977629) (lf 991317) (lf 16712122552))) (node (node (node (lf 14161191059) (lf 3309863) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 7121298999747529801888) (lf 14899970208)) (node (node (lf 50029859676187) (lf 3424613) (lf 50029859676187) (lf 50029859676187)) (lf 11363464596172608782356) (lf 1044949476249747592) (lf 131407411765419)) (node (node (lf 106113677910173) (lf 109962437656616) (lf 106113677910173) (lf 106113677910173)) (lf 136901614297241) (lf 62127843434569) (lf 1144046262788374702)) (node (node (lf 26940786663461) (lf 139651399532616) (lf 26940786663461) (lf 26940786663461)) (lf 106115557138605) (lf 12765570287955625000986) (lf 139104060407996))) (node (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (lf 16040452263) (lf 13624729795) (lf 1053967672365564066)) (node (node (lf 837756402579759250) (lf 3359091) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 120410416439491) (lf 68726792478765)) (node (node (lf 6644129827) (lf 125356405981236) (lf 6644129827) (lf 6644129827)) (lf 9150449853405299277976) (lf 745555) (lf 132507192074449)) (node (node (lf 6789194545579406164104) (lf 1867876) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823350956091) (lf 999919527894007962) (lf 140203706269886)))) (node (node (node (node (lf 11275534473) (lf 3326221) (lf 11275534473) (lf 11275534473)) (node (lf 129205167055019) (lf 139654889193596) (lf 129205167055019) (lf 129205167055019)) (lf 140200686117039) (lf 14832803997)) (node (node (lf 10256632915856673923090) (lf 3227973) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 132504104607913) (lf 125907840344261) (lf 136905372803301)) (node (node (lf 14832345237) (lf 3506557) (lf 14832345237) (lf 14832345237)) (lf 31339772813337) (lf 14027432133) (lf 132507057823917)) (node (node (lf 99517145063587) (lf 109963645616186) (lf 99517145063587) (lf 99517145063587)) (lf 855787295844155546) (lf 117112149942421) (lf 1859763))) (node (node (node (lf 1695903) (lf 3195163) (lf 1695903) (lf 1695903)) (lf 11611234469) (lf 11806208975238779568176) (lf 14967070879)) (node (node (lf 101715631349911) (lf 3227993) (lf 101715631349911) (lf 101715631349911)) (lf 12550840499) (lf 1646665) (lf 61030211084331)) (node (node (lf 12819112095) (lf 119856968712216) (lf 12819112095) (lf 12819112095)) (lf 66524816023577) (lf 14027448523) (lf 69826438324303)) (node (node (lf 30239724216359) (lf 131954281152576) (lf 30239724216359) (lf 30239724216359)) (lf 68723570810925) (lf 991257) (lf 68726792364093))) (node (node (node (lf 14161240211) (lf 3162411) (lf 14161240211) (lf 14161240211)) (lf 7449468971) (lf 869299194036617376) (lf 1859683)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740181) (lf 58829979623499) (lf 1071986469458493610)) (node (node (lf 12953329823) (lf 1376296) (lf 12953329823) (lf 12953329823)) (lf 101716973658265) (lf 132505178595529) (lf 1974385)) (node (node (lf 10920724719606218145800) (lf 128657088397396) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 139101174472861) (lf 122610379350219) (lf 210015244632158))) (node (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (lf 35737416622121) (lf 15235375299) (lf 1603340847750594628)) (node (node (lf 1946378261) (lf 3506547) (lf 1946378261) (lf 1946378261)) (lf 105015777091751) (lf 981897982156300482) (lf 68727060930637)) (node (node (lf 15235063971) (lf 136351522422836) (lf 15235063971) (lf 15235063971)) (lf 11584834534455804051498) (lf 6107586579) (lf 132507057660081)) (node (node (lf 8560118009301034123400) (lf 138553766936676) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823350956079) (lf 68725718605853) (lf 3195139)))) (node (node (node (node (lf 630813) (lf 3260687) (lf 630813) (lf 630813)) (lf 1053944579064422562) (lf 140200551866551) (lf 139103053717661)) (node (node (lf 86871620378770) (lf 3162443) (lf 86871620378770) (lf 86871620378770)) (lf 1080969475564880040) (lf 1026932878649893058) (lf 136904835899561)) (node (node (lf 2214846491) (lf 3408255) (lf 2214846491) (lf 2214846491)) (lf 66524816023607) (lf 15906480325) (lf 139104127590573)) (node (node (lf 125906229436579) (lf 1523770) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026805) (lf 117112082825364) (lf 16712130743))) (node (node (node (lf 1812111379) (lf 3277089) (lf 1812111379) (lf 1812111379)) (lf 12685025453) (lf 11806208974138999439392) (lf 140202699612319)) (node (node (lf 101715631349897) (lf 3490139) (lf 101715631349897) (lf 101715631349897)) (lf 12282388643) (lf 128107132035269) (lf 58830516477995)) (node (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 13893198023) (lf 140203907735787)) (node (node (lf 100616656707747) (lf 116561655005256) (lf 100616656707747) (lf 100616656707747)) (lf 106115557187757) (lf 8120770585) (lf 1711436585126035516))) (node (node (node (lf 29139004465171) (lf 3522861) (lf 29139004465171) (lf 29139004465171)) (lf 11879702699) (lf 6644342851) (lf 7181459523)) (node (node (lf 120407194837147) (lf 3285391) (lf 120407194837147) (lf 120407194837147)) (lf 103916265447573) (lf 12175256455500821782594) (lf 62129722712165)) (node (node (lf 12953329817) (lf 138549740404776) (lf 12953329817) (lf 12953329817)) (lf 136902151184553) (lf 16174948557) (lf 1657386792662171728)) (node (node (lf 128105521160359) (lf 139652204838996) (lf 128105521160359) (lf 128105521160359)) (lf 9298023808194401697964) (lf 121510733373595) (lf 1720444884026638398))) (node (node (node (lf 117110136348821) (lf 3391803) (lf 117110136348821) (lf 117110136348821)) (lf 11215908654132681343016) (lf 55530505150531) (lf 128108474425541)) (node (node (lf 4093878293) (lf 3408249) (lf 4093878293) (lf 4093878293)) (lf 105015642742935) (lf 6241755211) (lf 110016382146554406048989228)) (node (node (lf 12013887651) (lf 105565330604086) (lf 12013887651) (lf 12013887651)) (lf 105016045559987) (lf 14698569923) (lf 8892402629997261095088)) (node (node (lf 58827831894059) (lf 2031736) (lf 58827831894059) (lf 58827831894059)) (lf 69823216705567) (lf 12839492372788570325020) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p2444153 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e1240ec81d00652f0e38987c897831b843dc4bbf801603b44684bbd8f3213d452583910bdd2eee36e868e97730e9c3de4bb786561e9a400c801121e2daa5dac6a50f551fd63d386f10fe9246e5d487bc91cb246c48e88e497670adc1ca4bb180fa032a5d7cb2b0f792eb63dc8b2b0fad2eae3fa87a697532b9c4894a878cda2a1a5d3c2a505992e961f487ea86db0d9c03e836c8cdf19bc3cd4ba38d9a0e6a5d0c9210fad2e7e3a986d2973b1b7433b4a9d953a00ca477c3f5165221de17889211013240c43b458f8f1a23bc404886711960b442c7867a97370e7c1bc4b99901223bc3c6466f8012002c3374b018f3e2c025cbc27d0ec12e5639787d6972716040774b898cb21b7c5c44b91873a1f3a5c7ca730cf12e3630287ca97131cbc5c487d69717196433c48d189f217ba402c80511a219e2449c66f0f35201e40388929713246c4048b87919619e25c2ca3116f52e0e04882ad05e528c651888ce970302445bfc3eb05e52df636e87ce96f71b9c3dd4b798f3a1e6a5bbc65914bb1b7c33b47f792161fda3fcc7f909022972528ca5100652dd615282f296e71b9c51d4a9580c60b3a519c32b054e0e7c166480d901a008a480c18f15291fd651989008fe71fd43f94b7187d20e7422a4b6f8dce1ee25b6c41508ad2dae1d887bc96d301941674b678cee28cc4674b6580661cec41088c511c108060fe82010b9e173406880d709ba135c52447dd87de1f7244fc909113d0f86234851109450f7e1f0802507bd0bee0b882fb05d12d8e2bc85e8958b2d8455b871915892d863e587c90c3e2bd25afc7bd121a202448d8a3e956f0f5c55b4b5d8a36145c3464b5b868a0c1a5accb590c321c743e34b5995962d525abc15d0c36193a5aac7c70f92186c55b4b5394f613da5a8c5210056186c3944b4f8a3a12725a6c51d09452d2652d871d0e3e2d225a5ca5b0e361c645a4c8d500562d1e1eb87ca94b71f1c3e483d511ab184452d45c99012235447786c10b921e325a2c4150fd92d0e1ae815f01912d061e982e6967f1e542cf4b3d891a1a42599c78504ca1dea434cb3310d12cee30a8b398932168a59bc24300552cd61fa87d896672004598c8ff0f4d2cbe1ad87ae965b1ee4595caad12192a0639f8a8096530fd43ed48b3920622ca457c91d115d10160198405103e237c4444b27834a1a6c3474b258cca1e6a57ec52b15f92c8e2cc82ea957b0d4455e4b21856e0ef4172482386a20a5c22747ff80661ffc4114b1f8f3e1eba58ec3a706f12c6e3cb86d496330a941684b1786861ec258ac0ed07352c4e38a802a96230f4c3e54855900e2152428c90310a12c3e55688ca961b1b743dd4b0b89321a3257ac71915e92afe3d08415157d2c26518886a95b7102456d4b07857a107c1ca4b0584da00ea581c6970f552c061a187ae95ff2be44474afd8a5a1f5a57dc3550f5d2ad655a87a695f324444344af795d61f5a466c91111992bd638d802a95e72bac3ed4af18d461eaa577c61315db12542cd48039006240241ac90910692bae48d880911fa1e9a574c90112062242573c80312021e9a559c6a915652b963ed85330fb1206e01980db103620de4858836955f2abc3ed4ae38e661f5a570c80912361f6a56fc29708ad2b761e4839495b70af41844ad992362024472876095af1d1456ac5590f012b4e24d802a95a30e843de4853900a214a567c78d10ce24744774acd891e166a565c71f00552b261af87ac958f219c404891b0fad2b1630e87c6958723fc560c911121d29062078a40957f0ad419e8308957b0a5c22c4ab98af22ae255dc80912361f6255cc6010bd121c64038870956f0f540154ab591fe244443482d0915724444554ab386b21ec2558ca6710d92abe47e8aad923a246a555c901120623a2426c8fb10992aa61a487ac954f0ddc43ec80910f92a961a487ae95471a6424c84d095431c243e44a9f86aa1eb254ec81d113723ec44d4a7194e221a254dc2b50f3e0d0c1854a9987a61f2254bc2a7074e0b3254ac4830cf52a4e3ce87ae952301dc2ce4a8f879e00aa53dc51314f502a6152891b124220244018867111a21dc167843901520bca546c6910d1e147c38b802a95171a44347851f09392a262a38a82950f086436d46c38cb21b7c3614a858cb21b9c3604a8384e200ea540c79d0fd129fe109839a94fb14542f64a7b8a2a1f1a53cc799070e17a253bc209072d29d63a287e894e72334538c91111fd29be0c2869294db016c1684a6b872a05142f44a6981da17a2533c80511a1299604882f294c71e4c3f54a61900221a41674a5f8ff2018452ec7f7000d291e0038191148d296e307802a94b30f345224a578daa1b6c1238a558a2a00aa529c26d0305294640d8a4f8046203e3fc880e949b1fd403087f38fe6001a525c66b09ea1b62524c007148f008c3f98909101921ce48e8872948b1c44387802a948713cc31e85e694830adc1de8394947f0fec3ec4a3d8de228ee1d887ba947312bc2778478946f001c01987f71216206a51ac81b006528ce3dc8a319006244a517c78d0f4e23bc48e88fc945b11b423486d294570d2c0644a2980fa167a50fca1f1439288e195897e943f287c51181a5144f25fc512c3351291288e50f8323063e06944a64a218b66260250fc31105ca287650d897f0656258a50dc319063e259a50cc1090055) (ReplayFast.packedGroup 6 0x28d43748a4e9a270ffc1fe8a509a230cbc3d34d0f9a06281a552c79f154934361568cf49a171e7c3d78349069e24c2684c79f069e1eba683c0d7149134165ca895a953b20b4408453187fa1f5c2988a9d0959340e67d861f0c3a2d565228b549a030a9c44a4cff86c21eba67ec79d0fd933ce67980d899f71f1c3e583d7148920ce1fe883299f30afc0e24cf7996e33d644a891e99e720dc51a4cf199e20cd4195894699e32534197896699df24844018ced8f4e33ae6758323065e258a675c94706322522463c39f118d33a615682f099cf082c36b4ce58a7615142674ce387d60e8421b4ce184322c4a66fc9a1136a0fac1bc4cdd80fe0f441734cdb99b6252419c892c99b70c94191892899b3262c373898699af0ce400881d899ab1c8c015849b0d25334e135826f0305334610c8c710da9333e63886d2999b00e42a086db1172086a665c5450a8211e2664c1430145331e2a284b49973307c65c4cc587de0fec4bf4c1f8fb632dc60f4cbd997a330e50586e713f1330665b898d172a262a65fc13f01dd32f65058ca113f132ee5fd86e70ced32e64ca8b2912f9328632c8676940b328450286e713e532de1fd87da996b267c4c482ad07f60dda659c0350ea532c633682b90f3532be2bd866b0f3532b60a1809e995712542644ca982860292653c2b90f3605dc1724ca585ce0bb415c81aa9947328c4a4831d1251328e199831b1259328637086f113e1327e2bc8665092613d42d086d3117217b43858a18993b25744d2897711f627d264dc98711e2258a64cc93701222612649c493001d2c262cf81170b35247615d857d0f35244611a86d4921701f4062490988d2123c47a48ed80120aec476490397721ee4378896e91f70e9c37888f111f32c243dd48f7804e03ba47ac6d311721caa479c693116f05cc45b48f1831e2a5a476c07711bf0ba41738243035523262bc84f509da175c24f859a918f0a9c193818f059923161f5831b086d22fe27a847891771a743d848b98da608ec36d48b7846e06a2445c25f1925008e4458022806723140194007918a001a409c8df10251ff646f87fc8ff723ec3fd48a391f622da422c8fb108920b647d882c8cc7242c33148a19216228242cc90b10b1210e48588429057242c41548579212215a424c909109120864818820912b244447840479222011a442c911117521fe488887e90bf247445c4233912a08ca41ec895110904164638104902f231c40b4827918e22fa29ac8ed0a691e3647c878c904b23dc3c6482191e61e3240fc8f50f19198e46486628a6b228c29a423390be08ca082c83d0209011e4128046902f209c0234033904200ca409c81f0065008e40b80229023204401147fd9026008a003c7fd000d1fee3fd800681530c5c054466f80aa19ba5dfc581177d0bee15f82fa992f0d8c6264ac98d3e2b22622c36318892b7615b8adc989308dc6244c9586aa2c8261bc351186d2d163d08b4497f314445fc4c93846a0a72648c02907cd323e27985e6991b1a943d94c8b82be1952644c8e50fb1321e2a4853b0f0532163be853d0f09320e00a84ce990313cc2a54c7f862e299263ec015019531ee166886b920621aa46bc91111ad31e6083845298ef1e743f54c75841209ca487c90f11fd31ce09f839498e31c14383802a98df29143e44c6d84220e4a635c1010f79206640c803298d308ec10e4c6787721ef2632c25d04b60bc2031c06307720b3a631c5b3137d318608082ce902b008c462881498bf1b843dd4c5d8efa146c3c14c5b88a2114c120852118b3044c0154c5786be1eba613cc270ebd315614b86a71855202e40587f78fee001a629c5f10bcd203e13f8023101e218a58dcb1b0725225e47d889698a3093c12682f0989f0f0c3e44c4d8d521eca625c04b0212021a624c173035d14b62968766988f05ec0bc8392988b00540644c43812224d2620cb2b0f75243e488890f0f7530fe11b8392987b156c3264c3b84320e4a61cc2b7072530de0d28b20986b0e742284c33863225aa618c015168530be34f87ac985b15bc4e84c2b8ac21e0a614c761184f1eec56088e6984b125c3464b1387360e4c0858a568e471c5c58947218e4200a4391466f80ae19ba611c6790cfa196c2434c21855a0fec1bc4c1f87de25fa60ec027004a1c92216c5790c161f2c5b1842b8bce091c0858a7b00550c36216803508550c1618687930609306e20186310fb5306653882cc982f187c30e802a982b186430d802a9827009c01483dc982305142174c0f8dc21d7a606c2e905ca04540414c0b93420e844da4c09855a0fac17848f191e21e32603c1990d1d30163a384210fd5300e14687470f05300634b869497ff0a9c152897c97fb17a42f5847509f12fee32c89fa9033242440c4bf988d213e25fbc11515e92fd608a859c906700cc04b881f11be20ca5f9c2a705992fc63ce87aa97df09f43b348ad920622b2467c903119d2fae1fa8bea97db1b442f74beb854a2dac1898be9922620241794879912a21e25b8cb710fb12f9e368839a97cb06940f74be380aa03ba5f0c2b50f352f7e15e879a97bb1cb436a4bdb858e1e6a5eccba915a12f5e39687d897ab0fa41834bd3856e2c925e8c9230eca23ae47688ea979f0aec3cd4bcd89ee1b625e5c69916152f261f787d8978f1b7c5c54583801200342c14bc58d32)) (q (ReplayFast.packedGroup 6 0x388c7138e298f4e27fa713c907100e389671089b29c470fbc4dc832f0f4e23fc6e5caf907de188c15383710c4e16bc6e589ae9a6f34dc1cf8dc39122223c446886b10fe2ab46998bf306f2370c1bb4e21873e34d270fc8c713c1372e6e589ac9c3b0a9c50689b7065e0fbc1cf8e1d0f4e23fc47e890715f221fc5568807059e0de41bb8ae50fb210e407d812b04ae375270eca0d065e26dc1cf8d5b13e60a9c3d388ff15f20b3c6f9805b1676276270dc6010af2364269bc9b9073e34da70cc73504f22f426e9c2bf1ba5385e1d48e158df21eea709c22f0f752f465e887d8972317c45c84e118b36383e2348e0d8a22127a705cdd10b412cfe34e8499167e1a42704c60b0b35381e32f87fa9bab37540a54d9982de3662702c86b059d37de2fc85fb1bee344a701c5f90bf6344c2c68d9a9b57205442e83a7054e36aa700c3a710ce21c455689190fae2ee43dd87330bf217ec37c8d12952b19942bc859d0b361e6c03882bf192512a61fe83ff074e0a9c1968a9500c62a5c1678db91b4620440c3805d0a9e1fec2548de09b872b943ec81870256095c6c3ca350e5e370a2b5c2a7121a21f41bb825706f2244c4358033102628d442e883b1b0e15b42b580db030e360a6ffc68f0d261a7424e4df3865a2da26d5ca971b5637ca6fec05b0aca167a6fdc4990b3d37e60e887649bef09ec37c87608a631f6c1ff8cb70a6220cc2d54df58e6a081440a885c803b007415380fb01ea0b4c6f9c37b030e08126f8c79f131112b623184ac952b0cb454a8d33149d37be1f78d29873e34a26f6c3ef0fb537ae65f85ec9b370a9c1d18d9a9bd314fc27c4dd79bae179a6f3c7010d1937965618bb885831604160879a9bc7215c1024de1949e203451a87f30e66136429a4ddf940e19644fa4d119a22284a371c5510dc61d7a6eec2bf1bb719b43cd44ff8b9e13fc2e94dd9895a16aa374c7370dd1375e09f85ec9bab204c41f4dd383860c1a6e8c109009602026e7c1090b41373643f888e9b9715e4305859b0b3a2d8c2f3805b0212012c07784690a220b3c01b839d09f2372652287ce98c30a9c63046e9831e1ba240dc2a7059e0de41bb80610256206a6e3c7090f9d31861d28c609b8b14345274dc390b208126e0c18705a12a5615383a5152936fe1bd8dbd83f61b526ddc3a90f7608941bb4db987fe0ff451a4d1f855a347a6dbc4d50b9936d647f88fd10fe2ab41bc85c50fb536ce43f8da69b6317cc0934daf96561f6a093cba91771010e093804301b536b65dc85f10b3936ae0948d889b530a9c6a94da7807e01041bd889504aa36626d2c2a7074e2ee43dd850d154e368c07c810106f20b3c43588809b4717f43fe88c09b4304046cfc869059d2a9e1538aa6953b2a740354cbb8d6a32ea6ceca310f75366e0c582d2993f276c2bc89f51b2a199464f807b00e2166c36a800f0936083c0154d998d7208126cbc4990d2936564ed8d938af216726c8c4990b35363e5f98d331b1b061c5244d8b8926166a6c4c2a71a660b3c3fe803f1076036a6c3c2a712262434435882110fa0de41bb816f0d7a081400e818b01b601841694d81854e0e9c6c28ae51242247c4358ac110fe35846998bb906f217e46c088351019361615383a71026206441d8d8517721eec2fc85fb101a2a9e6998225154e219a6c2c2a712262434435887d1b020de26c1c06705a536061538d61059e018406d4d0b9a1624b26a4c32f0f4e0cbc15383a711fe23f45608af910fe2ee43dd8d4917e63584167850d030e01842c3880d10221fec5cc883510ae197c06d8d7f840a0dea6a8c60b0f8e1f2c2bc8d5108551fe63e587c90e3e2352159cd7d173219ec15987f89afb197432d87f68ad715ac2b687f69af719943474d7982f2086a419c3ff106535de4de83eb13252b3e1688659159d2e1e5cc8b869aeb0afc160800e84b7094412d81d29ae72d244fa4d71819a0de26b7c39d0f9535b66b382049ad71a743d54d698c222d1a6b3c56b1acb197c4104d638cda083c36a4d61854e0e946afc067059d357609c84549ab320dc42c820506f600fc06d4d578cca1c3434946e98cb21ce43744d059a0a182c3e5839d06e2355c6ac8d5b1692340c5a589f1172a27ca6adc18f10d22fca6accd0f16962e545064d578c161f2c3e382470af22fd41ee4d55831e19f2682c60b0f960e743e38579054e0dc44ae842b1a0a24846aa8cf11aa30f5c55b8a7b0a3e17b46a885a09a0b182c2bc842b0c461f6c1f7894d1a062d2c68289589aab21ac6a9c2cf00b6167240dc257103510ae3e587c7085617a25aaccfb0c1e18445aa4d4f8a822fe26a5cd4b06f110b630587cb0f8e091c2bc842d1a9e04540158a7b0bda35460258cbe9a9f15e4305859c9a9b19843fb8a3507fa1ce43ec4d4b907a249a6a4c32f1a670a9c69945898f0e162433d4d478ad615b43f94d458f5e26cc1b0893a9a8734ec44a8d418aee1fea69fc3ef066a2bca30fc7c90f96187c5224d3d99e21e9a69dc65f0aea225269cc6910d1a09140d44d3792ba34a45064d3584fa10da699c3a31a63062c1664d2f8aee15d406a8a369a5b201c4934d2b8d2e1a3a694c27d064e10da693c69d138934961b087b29a471e7c3d54aa98f3e2aa2690c82d1071347e1fd82f29a3b247c3eb4d1b9a06271a68cc9b31a2f340c4fd4d158af6124c23c46e98cf2) (q (ReplayFast.packedGroup 6 0x153c4e545c18ade0ff41ff87d7172a1ccc40e88a311f6016c065801b096e170247dcdb9074e0a9c6cd82d3030e063c3ac8bb912262434410885f0cc611942e647598bea17dc68944d58b0a0cbc19689410b9215e4300805b00f601c42cd82d3030a063c4fa8e1b0926126c007802b0cd2135448f8ac10f761b74359868e89ab27d43eb8b950e5a281c3868c9e89530e9c1538dbf059e12a426a87db1242247c4018ac10f4e2ee42c689da89ab370c2b784d51242247c4018ac10f4e2ee42f989da89ab1f5c3998a97030e34cc15383a7059e23ec6dc87590f4e276c6b080610be6344c3fb8bb909aa3786486885f0b991d663eb87331b7221645ca83fd07fe0a9c1d382cf11fe2414560889517721eec331846318c217d43ac8db31bc1370e1fe8d33074e370c490891f10062b0443f87a717721eec4ed85fb0bf21b846d54dc38fae1ccc5ca83fd07fe2a5c0c38d33054e0e9c1678db91b8623fc3d389db1ac2380c6ac8bb91c4320f448c4dc3854e0e9c1678ac110fe2ee46308d589b7f0e9c153837110ce21c443e8aad1232241c3ed87d7172a2ee43dd8e170f4e1cb43998a070dba1bdc64e86651a2603e46df44a9874e0a9c167805b0b9212a43ed89211107200c71444a9854e0e9c167805b152e061c699858506e2220c490891f1246200c56087a717721eec64e89e90be231842fa85a3101a1ff424c8857105e272c6d984a900d5220e1fe8a97030e34cc15383a7059e161447d87d7172a1ccc7108dc30ade36e44158859040a37941bd888111062084413866308ca174a6f2c0d701a201aa6e1ca97030e34cc15383a7059e27a46e187a718c23792710c7d70e662e541fe83ff152e061c69982a7074e0b3c031805d1b8615bc710890d10be207468987fb0bea36da710c2a700c61ccc1fe83ff1a662ee42fa8a509b870ff41ff89e90f4e36e447f887f1ab1049e50688a9024e0cbc4344127865e0e9c6ad89f3054e0b3c02d85b3139212642d185f1024d07f60fe895696d3057c32745a986522da2255c6150b46167432a864f0f2214ec28b87ab097e158a0fec1fd054e370c2d48e21141e26ec1f7839f064e12aa71bc5370ac5388671d862306e238dc15386310c5e189c4d783ef073e0c9c7108891111e2234435887f155a2fcc1678d3306f234dc3ec818701ee28d43978d589c77188c1b88e371c73189c4f34e378c0a193c3e387cb0222386612383dc8b5316a45004d178976119c24f4a37946a36e470c45c98af218042ce45a993fa0a9c5528d170b920c545528d170b51172631189871c6e2ba44c5872f0cb21b7c5e385c9119516a631182a70c6218bc3138e3707f638f4490886b10120bcc67485a9012606dc0da88211c72197c51b4e399c7238ec0c78e3f873a2fca71ec3fb0c4e18bc31882a71a6e28fc3978e39031e38ec1ce8bf310ce21cc1798a350b52024c6be8b989c772ba45c689e49c732ba44f84e37930a181452d87cb0c96146c55b4e25954a262268bc6231a2d370e6e18e249c6331bc30d87ca9c4b38944fe4e2d8c9e195429d85629c4b26cc696c3271a59370e4fe8dc314012f1e0c78bc69b872d644f7818f15d235445fd8921119e19e436f89fa9aa32e544fd4b5996b2186c5a341fd83fa255a574ccfb0c3638da409cb77161e2e52372c5af12a107f60fe8e2315d2388c15388128957370c71041fd8dca1f3471682a706e207f42558d509ae7299c40f4d518c46189c4f486051ae635444ed85670c96153467d8a070e5e196436f881f11d61d7a70ec9c70b72275a69bc3fd1a231cd43ec4acb8e3a2b2a5c4c48316ed12ae2d984aa938324d435fc15f068e114a255c62706e227046a885af137d0df6087865483fb34444e581fd13ea063c5c48d111396343c2d689da83fb0a9c7128b49140e27a45ca872f0ade248448f8923124e208443f88851a7623ac0fe86610dc612ac69b8d13101a1fcc06b86bf06f934de15383a501a20dec35fc6bf0ba512ae2a784ab09b614d2688c32f0f4e23f45568b951a22346e2d789d49a2316cc68d47cd939216cc50646e58dca388c3e68ae9941e26ec68883ef15d238823e6ce231c3a38c2372c2a706e21b9469b8a130c46189c4f486051aa235cc4ed8567031e2d5c327864b02be156c4a08ab7065a01943e682d1148a219c5038659173134de69b8a009c6f33ec6378e3587aa3052719c6150f9534de31186270b5e34da6b7c72f0fb134de1978d171a6e27444e986051ade356a69bc6150c96156c55b87ca9a2f2d5c5ac48a98b5e2762372cd371402345c4ff42338aa6008c45441fd8746062c13d81fd0dca08ca6c1c2a7074a360a526ca4d10191bce24286f31aa9345e153832f0f4e23fc47e88cd15f22ab43ed87d7172a1ccc68b89d51c6627bc0c782d10b1201841598db89c6727ec712caa11b970f5c5ac4d37941a283c1978af307d20fec4c685b7127e057c1a3845307aa2adc60a855b0ca9204e71888131b9626e41f78d369b971e9c47f8907100e372c71248139c460a9c50689b707de0e7c3d388ff11fa2be443f8aad1a6628cc167837906ee2b943ec8187025600fc07b82570066204c51a87f710ba20ec1028d3b01b538c67118e2f136634b61f78e211a5a1f6a717ca0d1a7e26da716ca131c5716cc4e64e278af218042f3864d09e613b42b14e23865e0c9c4dc4e1d9c3a) (ReplayFast.packedGroup 6 0x30a44898915121a09ec467886b11d62ab433c8d5505a61d7c57e85031b72293c02f8d7c83a30fbc1fd832d0faa188c1d382a71a1612a41108913122a21ac47586270a621724300805b05a607443b2854d0c9508861fd83ef0952188c1d38bb90f76385c2f886f70dc208842fb853116d20fbc4d88cc5136a1e7c54a4529815a0fbc1fd8097074e0a9c2548529122621ac167805b0b92189c298c9af154a2612294c3fd074e0a9c5dc87bb1c2e1bdc370822118c203e4433887d06f618bc6dc8859040a05bc2d28b98895326b455289828443368c3158d12812f02b411084a9012e0e9c153852912262434435887d155a2a5c1678d3306ee0de43ec8ae5030e01840958257103a00cc3fd885d1ad914a61d382a717721eec2fc85fb154e205452788db0a521bfc478886710fa2ab41bb83790fb22b940958257146914a6153845f10d6359c16780611b1d117e440892108bd12a604b89d9074e0a9c0eb8913121a21ac43e8aad152e0b3c699837706f21f64572818700b600fc0958257103a00cc3fd85c910ba279c10285cb1ac9075e3138da4815b0e9c15384a9015a1f6c490891f12462b0443f88eb17721eec70b837706f21bdc37081d71a5a118e18a846283af21ac15383a7059e2a5c0c380f910a21ff440a8a4f105e21744538205005a00c439a827904a636242f98de50eca075c0088552815b12a41fd80ad1a5a118e6f8832d1a8902b61fe83ff074e0a9c0568913121a21ac43e885f155a2a5c1678d330fae2e540c38733146a2164102837b01ee00fc5278d590fee17d46978db6815b0e9c3dd86e10dee2ee470b83fb07fa0a9c2948d130ffa204440a8733105e213442e87d71242247c491885110d621fc54b82cf1b56061c6d985f30ff601ac2ba84d91042118c29a81bb0eba02b40eb452987fa0ffc1538c6101f221b4433885310fa2ab41bd87d70e661d6c294820500662172294c18702d6074a254c3a7054e08843ed8921123e2b0443f8bb90f7636ec1bb83790952025e1938315012d12a607c850d102a236c408886b074e0a9c4788a97059e1bfc0c3803f0d721fec6a18d671b4508861fd83ef012f263455289b6808707f402182210a62189c04b84a90c460e9c15389e90c6218bc294890d10fa2ab41bc87d9019a15ac55c89da8a5327a4711832d1282057c1d38bb90f76385c2f886f70de21b8432689f5140e153429485fb149e28da298c221012e0e9c15385310c5618b42e08913121a21ac43e8aad152e34cc1bb8d370fb2061c6c345c18c5a18ac1d382a71772385c2e285f50bee0de4527883d146a249c69b4531812e12a41d382a713d214c4489890d10d6135416789db00b61722298c097074e2ee43dd8da50dee17ec26a88670c620e9c1538d811b12352c69b44d5874e0a9c43e8aad06f234dc572812b1b09088604b84a909aa14c4489886b0c4e025c254832d128214c4486887d122a23ac48983ef1372057c3ea8623074e0a9c4f4862f106217042b38b9904421d7c37b86f91147344c6fc8d828443159c6dc89e9115a0ff41ff82a70a9a193430386030056088441b85031066164c6b3866114bd20de1fe83ff103222942d68552906720dc153801f0a06164c0308d5901b605bc1bd45c193b618042e0483187de26e42f88df70b8319342a685c113ea1ade378875e8b8314a46078a068a630e9c5dc87bb1c2e1bc43708a070d6e14c44fa44d5812e12a41d38371193a1354438891917721eec70b86e10b821ade4f4862b0eb1170650385318be20fbc4dc86230a5218bc2e0452993b636545b18e1b1ba2057c71344d589520e9c54b818709aa2434313887d054e0b3c02d8d3307fa0ffc4f485c913b63584030862f0ace36e45cc8d590cbe1fda26acd33074e2ee43dd8c610dee18bc68944a9874e0a9c19787a711fe23f45608af910fe2ab45dc87bb1c2e0b3469b8c610dee1b840c384a906ee37d43ec44a998c20a9c1d3880d1b56215c2e28d7e88bf0ddc35b87d8812f025c5064127854e0e9c2c682ce812f0cbc43488a9065e0a9c1d382cf00b6172471c404383fa010c7118e2f1a5a36fc4dc87a711fa2ab43ed87d70e6634cc1d387a711fe2b045dc87bb18c21bdc689404383fa049c1d382a709520cbc19683151282057c02187db1242247c560887f17721eec70b837706f21b7437b86f10dc207ec07c8a4f101a27d4503883110ae199404b8da30daa159c36c8543104205bc102824b0ea5025e459856f01aa035c410809702de16ac23187f2808712a4197832d12820e9c021886710e2380455689190fae2e545dc87bb1c2e1cb43998a070be21b743788759193e27a2021c3fd09520cbc1968941062a0c441d382a709aa276c2b3845f1242247c49188b3158221fc4758bb90f76385c33185fb0bf21b8439987fd102a20ec42e858d0be60b4c153818703a208143b2837b0a52010c2d5445f8ace0a9c3eb8b950e66117c02d8061019620cc00d84b70cc6244c45988210b56118c29846639772385c2e0445f9b720e9c1538d9b05a6061c0c785c11772244c45688210b26117c33145c18bf617e468944d589520cbc196894106220e9c153858509aa27a42b785c11242247c4918821158221fc475865717721eec70b85f50bee1b743788759101a1ff44fa873310ae20bc45182d300d600046d348a3830a074434987650932)))) (q (q (ReplayFast.packedGroup 6 0xe9c2f8832f054e0b3c02d859d0afa27143ae815f0c9e032c06183471951118e0eb83710f6a0f7c1d382a70ac220ac489886b152e0b3c0c2805b08c6260c49a834702be115c32a823f02320f92231c6990932168c34a86170e450dce1b881fd0f6a0acc1ef83a7054e029c00b84630b7a37cc438891906e61d6a231c1d70b6e029c00b89db08c614d21b9c3a703ae2ee43dd85f10dba1622159c2b303fa0e9c1f783fb07d21ddc41983730cc61afa419c5bd13fd1dde15983ef07f60fa43bb88330d7f1afc4dc4833865e07f41fe83ff1b623522418cba91057075c2b083a717721eec2f886dd0caa057c00b85888eef0acc0fe83a707de075c15380a70b7a37cc4dc8871002e24645dc87bb0be21b742c4875b8b76272a374c9411272198e1978d5a85670fbc4d981fd074e0fbc1fd83e905660e941b987771ab61afa1d2c1fd065a0e9443889071c510e9619688f113dd0ace0eb81fd07f60fa41d286e90cc61d6c3bb86bf0f4e23fc5608af9177217c415946bf931e1afc4a0477786220cbc229815f12810ace15383a707d20acc54b82cf030a016c2ce87950d1e1d740af84550ef219523aec5b312811d6e4c086bf12651ba64e089828cc71a642b08463002e0acc0af87850caa170614a856b8c2e184c01543a583ae029c00b81fd074a21c448c8bb90be20e9c3dd86dd0b12241c196856a8b4b156432545898ac21a6426786550f0a1dec2a3857782ae14c6147803a874b075c0538017065a07f41d382a7152e0b3c0c2818700ba0e94298456b8f4e14d62da89ca8a6316d42db89ca85671c8c30b82b2874b0ffc1f485610d32118c26785310dba1c0439182b3074a1eec4eb860702ba17c4489890d13a2194c410885f155a188c32f85cd0fae14bc6a645318f0a1dec347828f0a8e19943aa43a587d21b74380872305661eec4eb860702ba24344e88653155a15d431187f70fae1cdc6dc41fd874a07f2294c6dd0f8d113623d859a874b0fbc4d983fb1c49088631587d683fb0fbc1fd83e903ae0a9c0fe8221142626e41d2839d156e18642af87190c961954311844d02be1e044a0872d158e37ca1d2c98f0d7e2504032832d16962ba44f48a070ad22f0c4fa818f159d08861f783fb07d20dc411085bd074a26444dd894309ff057c1a38457047e0f9408c81150caa032c2b0801a874b0cbc1ce85bd1ab60fbc1d289b112720f5455b815f182a13562af8654874b0fbc1d18619156e26ca1d1c7130f8d088619783ef07f60fa41108d5b0b7a14a45e183739362261c35f893884430fbc1fd83e9044216f429442b385661c8a110c75707f60ff41f783a304420dca159c15d0749088619782a7031e1e9c47f890511fa233457c885305a201842c482b3112a212c431865d04410dce1f783730c462f0c4d88b5715ea1f221b9c32f0f4e0dcc1f783e911fe22143e585f10c0a13fc4f0871309a913fe2b485ce89ab14d44d741fd87de075c0fe8a1313b62b144dc41fd83ae07f44ea832f07de13546ad85310f4e0cbc15388ff15f213fc16744d5865e0fbc1fd83e9073a13540c787a711fe38cc1538af905a213fe02d85c90c4e27aa26ac39d1c6627dc26a852883fb0cbc1f783e903ae07f46ad84ff13ba26b44e987131b9614d63e88c15052a115432487810e5a2bda27fc32f1ab60fbc1fd83e903ae0dc427f8531132226ec29a894302be0d1c22b823f07ca185c03d86550c9e172406285590136190229ac32f1ab627dc26ac0a709a914c630a87c7158a1c4c4d844ff87de0fec1f484ff1c6614a64c889bb0d7e250a27fc0a7065e356c71989f709ab005c23185bf139912a614a878088c7158455141fd865e2b9c0fe43a588aa1ddc32a41fd865e1e9c1f483fb07de0e742db84d512421f5c45e837307460e9419782a711fe2be40fe84631b72344c41584ff0aee15d40358dc10fed118e39b846283fb0fa41fd83ef073a16dc26a8921095207f226ac93513061afc4d6427b82be114a0fec3a307fa0ffc1d288ff119a24843eb839d065e07f426a86e90b6609ea26ac7ff11c61f5c3ab873a89531f5c1f7873713aa118e68c8a0084f709ec3e88d050e26278213dc9eb13ee386c4e6422183760a040e941fd8c2a18044f541d7803a255a056ca71059d025e0b382230409010e2de8928804305a40c9401d83fa010c0568097003a00820e8cabb12190086010832708c5049e07c8da280bf33fc4d9402180420e9c15381d100be00840eb8867024d075e5dc85f309a9049e01081271771074601780310c563602082c185177500861d382a70042075c02fc913121a21ac43e8aad152e34cc1bb83791a6e1f640c3812b1b0d00863158ae51656369200ec0ad012e017c1d381d1122621ac4868aad10fa2454475891707fa09ec37b86f90dc212a4010862b1b72344c42c8067003a0344082402184420744489891511d6243443e8aad04f61be437b886b0faa18bc01088a289531f543178df684f71f543af8afd0c4e00861ff83fd103a0a9c1d387d51bee36e44568567104220dc28180210b26359c33080610ff50086010883284431f541fe83a7054e07444898915121a21ac475887d155a358454b82cf1a66061c03082210ebe1bdc3708d130c5636aa110c3fd07fe2bf46dc87f71ace189c6ac41d18c5e198a02fc097015a14a43ea83a7054e07440c786f10f76) (ReplayFast.packedGroup 6 0xd3c3d84cf9861233e41824ef78afe1e6a77ac31d00ca0ec41528a611dd13bce39a84010fb13bc603282d494d316045344eef833e0baa776c3a10f753bae04182ea9dd30fd45324ee789ea179a772c27d087d3b8e1748049181911ce23984b483bf0c3c0ef83089dc303b41cc4edf8dce19e2635caf915820ee463582d496cf1bc45b34edd8be61ee276dca67122a28f276cc46d09453b5e07685ec9dab11b424f4ed3912a3b4643a8a6499eb15bc67a8e589d9f2ab45714ecd8196032402480a49d9701f42ce4ec9899e2fa42684ec7896a11cc23786d29d8b1c2c24886d30a8e11e2761c33d05cd3b0614b877c9d7f0d343d64c39879230e275ec6df0d8138365168e0c9c9f393c1854dcd8016020a462c3eb055a23146e683769d77086436c48e385d20b9408a88e29d730adc1728eb7878a0f1c0154eb5857219a417482e50d1e1a4408a851f11c7091c01547ff8ffe238a529c66d0d8a09145298b129d670b0c758c2c5001d3abe3c786d49d5b085c1c982710da934461278d1087571ee43de86f707562032755c793072a0e6c08c823900553aa61ac835b002d249641389249d4f19a43494ea58b023a8e2bf800e9d43148408c802a9a8315d46a04e9f9d36186c60a8af51d3b0f2c3e44cf38ba6173409480f919e53a6e3e587c7079a2bd2737ce6f14893a662b0864a9d2f10643f64e958cce19a40074e938fb22b94091825114693a4601188dd0dfd3a3e339886296ef1e9c5398b769d1b01dc03f80f09a9715e46a58b62995b014c6564e8b854a0c4c1784e898f321e44183830b0282027a238c4d108e21332743c2f3012224ea742c119021a0e5a741c51f093d3a0631387d69cff144427b4e7d821603ba73dc6150f8d39e611b821a9cef1d443f74e758e361f22739c10f08a939c608680f098330c641528c190f4d2f961a88be4826314ac0984e6f87b61f2a374c2e705d60d640d54485890a12043744e6d83120aa41684e6b868a0c12727ce4f061139a63cf8bb49cbb1e8472e4e678c4e34fa732c13b013d398e3138b949cc31dac3284e3b9c76071272fc15708ad38ee1378e3a88fb11f432d867a9cbb107c3f54e5b87f2294272cc6270fb5395e2f385490da504963a4863d0fe1048e09181250fb53956131829c9ca70d1c04f4e5182c2194a727c26d0389393613e83b11851392e3cf834d185d3926560888e921f055c326456d921e1e9a126c259049905b60b6816505990936126843685630ac42b688949c8f18e43f44e458be61ef2698c3ad1a61089e1d682cd044e10da721c2170735390642281929c7b20044474e3b84ce1b5271cc271086138be10b8421073538a61d883f5054a0c4c49089271c4f21ac4048807059a0bc40e78e149c4b17cc3138daf16d538561d884369b1b062c6c64d5f875e357a701c1350149380635283649bf31ebc3d5869f06c937de3c787aa9beb1a8c3d94dcb8e6e2062201c52f0ba504be20182f3025e1f6a6e1c6fb1aaa14243dc4dc1807e03626dfc3b71c29137e2bc85a088830ba422082ea88bb117426f4db986c22a4a6dbc7910fd11f0e36e87c29b6718fc2f34db18cae22526d5c63b0fd9369e132829a9b4b1ccc31787de9b371e4c2078d8f8c6a1fb26c4c1c108220c126c3c40118ca1f626c2c3f505e1360e2c882d09b03057c22b4b8f831e2e3c3d34d7f8c7229d26b9c65b0cba1fca6b6c3630f5d359e13e81d29acb052432648f991f20b3a6adc27d1189356620787ec949312142408a489a9b2e644864d4b8a8217b25c5c19117153526386870b0055351604987fa9a8701f41734d33804e00943944d2f8d461342238c4710a7212d2696c3d907b600aa68cc7c90f8e1a3c08c8b369a170f2c1e68d0a97770fac5dd82f29a17305c015851f0f8d10b6216860b0f961f1c1e583cd0a3e00aa682c5b5128932a62d88944993f244c3dd4c9d82b61952607c561099d2fa623384b49787158432a4bbb912a21d25abc72d0ef92b3e11d839894c3298443a4ac78f260e541cd823907cd2aee1ca823907352aae0488be8954f1d7c55587a6954704cc3264a9597660e641348c6894e306943474a5f87620c9c0c788a2889b195c3ca844d0ced291e1fa82a517d228ea51bc6590e5e19dc4e0cb97122f233447348fb8cb235cc5e348c98f761ee41da83b30a0a08ca451c8cf10d621a633c88638f120b3242cc5790b9218046e885e9119217b2255c6150f8e1f2c12384ab0056146c3258655089620de09c81608957044408a84aa9067107c1c948319ae619da415c70d0e160b941748777822a00aa3adc65d05522082374c189148d1afe1db86638dfa1eea2c4c65d0552225227fc343060d118e1a98b20826304c451a43a580ba0aac16743738b3a167c08c8ad285671a1c344852283fb075c1b881fd0f6a0acc1ef83a707f60fa41b984630cc60e944c7446386e6075c1b881fd0f6a0acc1ef83a707f60fa44c383a5874a13fc37443a5874a0dce0eb837103fa1ed415983df07f60fa41b98463131e13fc4a0446386e60dc40fe87b505660f7c1fd83e908c6162400d85b913021afc4994589865e0dc43da883107bd118e197837306e207f43da82b307f60fa4231801b0eb62ea42c4475d82be032a3adc3df130624d435fc34702be115c065823f0d7d162619783710f6a0f7c43485888d7f04541f245899772)) (q (ReplayFast.packedGroup 6 0x109c01d504388120e52820c5630ca940fe1318780a07b134c2e6503b8a92051454150398826104401d50378f061dec1208298a06b2114408503389ea3eaa818c27d185140be0888160a05b07dc0fa823d053940ae015849b0b3540a62b1864ca04f270c4e68b7b138d409611e829aa04715ac2ce5021833e0ba280fcac315a140762128306a0370ba417388df0566210280cc1a711c61a4a80bc41f0fe13e8631b8fa0a02b057c062501385763a4e15c800e9b9714846e58455022600ac11d8397072604cc162860501e1372e290824100560434742839504be0b0c14d8703043931661af845108a60a4462c4dc58dae1b4c0c0821a8e731ce46e54a8f80f20b9a420c3d1151d073e0e785e8844f15e45b181cf8bce0394276802a83730ec41268437059a089c0e781b91082064a115c3b11122244c4908e15087228ec5b5822b1d2603f46e2501187961e643e4823b1ce2015c1cc500f8b02003a57fc43715fe0b32806c34f069a005a636c3cb18d9402e3548ebea0134024498831f1259402619b832512fd20de32a88370c95401e5658685022a168a77fcb611dfe1f243e390058c3a34b2558cbc7156223c2801c155084e026c0a3500187a61e4c17287c91622091429087249fff06643484ffd8c2e31c27fdc19705c93fe63e587c71dff1c646964759833e1a4a110c8ff11fa2b045568d371dfe1d6439982208eb30ffc70b875910320eaa77fc8fd155a34dc47f8ac11c2e1f6c572862d103228d477f83aa9fe71e447f987470e8a00ec6d5c4191b553fde00b84c89f730fac7dc4ff5842a00ea7f9c7911b6e1fac7c7c1450c723e3a7f8cd2d0f953fbe0df86b29fdb1e6403f82ea9fd70f041df802a8b2b1e54349849b0b2a1f3c7f4c3cd079600aa7f3c3cd0f9532ce01b8cb29fcb1e5454386d514b2091c28a872a9fc73a6c5b083cb182d3f8602d85a29fbf11ec2d14b658fb22b945b242af86360abc0da8d849fbb08341c94fdb8e823f663a1803a9fab3f543358fd78cda003a7eac6d30db209ac3a0803a9fa701c42ce4e7187320e4c09e8e709fa31834304802a9f9f1e642bd857d05d2065c0074fcd80fa04440898d430f32167276fc6591dbd06be12181ae9f9734b43e48fc9848a0baa7e3c7eb1d8a0c3a7e2c7950a3e14842d04fc3834a29c4348851f11c53f0618f87a69f7f28441fa89b69f7b1e3c3c88fa49f730c7c7dc4fbb8c9e194c28c85629f7305ac3d34fb7848604641f14fb5848e09141764fb39c923bb27d8c07906a632927d7ca450da931ce0a28c729f5b18242f64fab8db21b4c135821a9f531b4c36b866d1f4f09a410d4e6f9cde1f1a7d2c4991b221a343488b090a4209140154c8d86be32327d1c00d09e208727d0c4ed0056181c06f85e89f3f06646694f9d8586003a7b3c13b1ecd3e6e0c282489f33043c0b04f978dc225ca7cac0e50731378e4bb85b302be25a400a8ecc9b830e84722484997523bb2420c849108133a60af865282d7241c40388fd10e623fc43f8ac107420ab45688eed1c2e33a41bc83770a1a03e4370880d049a05ac6f1412b8ba217340958dc09f271a9c3c24f9188323e3e20b803a9f1b0a5422c4f8b956e1f4278acf1503d2005a7c4c5630c953e1e0ab864e9f0b1ee45958b289f0708d414c4f818c8e057463887809eff2f245958eec9efb225448f87e09ef718c43ed812d0b55294e27a84ed01ca03b40158a53001d3de6319803a9eef3bb47bacb2b1bd914be556885f0fb61f5c2e6825d0a5e2d921a4c349060d3dce35185611bea192c1b0835f002e34bc267846716993dc635184c69edf2594156896296ff0c4c5bf4f6d9a9a1ee264dcc9b12913dae189832712913da64d186f113393d9e02880ee9ecb1bc47b1c96f16d626c27b0c1c1060d3d7e08a83e69ebb0d341cd817903893d6e2128f569eb31d243f44f578e961faa7aac2710ea129865308a649ea712d426684cf0a2e128a774c01503f13b16137803a94bf297c4ab41fd859207f200ec1cd003928de36f8a3683af1f4c0eb4b8b8cd63b123a7c31d1dd11bae3758b8a8e9b1d3401c874e83fb07340fe401d8fa600720ebc2c903ad3b162718ec4948f0c4c5234b8f865e2e3a484c46d12113af632c8ebc9a630c9c6984ccd8a92333275dc66d1d7536261a28d8890670af44194f518f3a280a6ccc2251b3134563338d149af3099c6bc4e7982e639e2732c0511cc93d3e3cf834f11753d361e187ca9e970cf420a8306974f0c4c5d34f4985861e6a7a3c0110666076223ac47509ed3d163d082bd083e0c1a7a1c00901013d0615a8c0d1dc600247274f3f874e23e279ec065062e0b3a79dc3a11ab53ce603e8f3786ae0ba279ac3a70f753cce1d08eed1c92356a798c17303553cbe1e487ce9e5b086436a4f2b80fa0baa794c3b114be327a793c1bf060d3c9600480869e470d5c03e8c7c9e43122c2cd47ff8ffe1cf2331c3a90cc531fe1528c7e9e3f33fc57d80809e3b127c78dc00b01013c662b38b989e2f2ebc3ec484b909606ea78acd2f17d2133a789c3f90fb53c460d582e49e1f06c40c14f0d856a13fa785c6e70cb22dec33c839d030a0b92784c17103553c1e19a87a699131cbc6448b969e0b1c0c3e34a6f8dba29ba781c0fd08713c061d882a5059d3bfe2fb85f5149d242624989089dfb0ed477dc5fb0f7910fe403843e9df3) (q (ReplayFast.packedGroup 6 0x3fec357849500563e6e0cd824895c31a8c3c08517093d2abe7878deb20de0e0c3e7857903ba2fe42f3862301ca445401d841b0842102c131826907d211ec4ff8aaf1d9643fc570847b092a1a9c0158f9b21712b864ff8623221e1f6c4908a211006286c3d34aaf95c22abc50b4ae1a01243dc87d88fd15c232f2557caaf21ed3c3e0ee8deb222a3c3c01d5117939616d44a05115828a04f45b1511382ba00aa888c15f1d99443e2d989cea177281485d89f69e1f3c3c878c66d220d3c3e01a8deb0af20024878906e9bd707740068deb1e1e19a434490b3221a00ec07581450bd62fe42768219093a1b5434c8752a21b0b0c13690f38426060a859c421084600ea787cdeb0586077400683e908f6128c1f084a1004e00a428b8ebb0986192c0a2803b160a084c21090b30d521a8c8858f2f21e63c3a885c62321ff42b450189ef0fb624844678677140a42ee50486df141d42ce0a2803b083610842058213160a188c75d82c3001242ec797808721e6060c0c281b103ce1a9c05280c7211e42cc87b90f98b62250287bd0090f4d42ce85690b2a1e71e543e783830bd942ee75d862313fe42ec35385af211d42ee1f48ebb13fe188c16190ff030a060c3ca85ed070642443ed8921100633b43d3831105c9424650b90bb212128de4fe89fb146e26ca848c9611e0e26f26f5c00d001242443ca867f09460f840138deb0bcd42460ee90f7097e43e434486a10d3a1a648798bf9220e424401d510784e209a436a50f387d243cc8838623028a00ec582826903060ae415f863514061f6c490880319da25744d29109803a25da883c5eb01be00ec582826903061e642f350f983ba43dc006847b09460f8487a802721e600a4004803b01de09c42f586d321f217b43c891070d5206c457d8b010619441e0c283e9215a27fc87e86230cf6232c882caad0fb6440e2d789dea2031b847bb50ffa15a188c87e867b1196299c55689050fb625844de8f07142943f687389d2a1f7232c5338aad120a1f6c3d38a14a1f3002407786350bd543de00684a1093a19a434480270a2243ce87990f5828a04f42f550f3801200ec58280ef04d217b43cc8182a1e3435c2ce50ef857e437403f819b0055435e08480ee83bb435c0ee80370012352c07781091b252c761538b1ca1db1e6c0c187a10391435e86b85370a82192a875c2e505d60d047cc50e993aa439e2d789fea1cb031c064810f010d438e2b389d8a1c3265c86fc5b5125d435e0ee863321ad437642090db867a0b9286cc5671331435e01b800d001243562f590d381de009c083849d21a312fc32650cd8c7a17aa852ca03219a42b446790a4a19f4314866c9210fb5431646790c513dd432e49090c9919e431e4f78a01218b42b4861c67b197625cc0c7895883bb18cc0ee50c1940e27d465d8a12a17f0d4c6a141dd83ba15e485785e6a17327fc67890ad217142f63738b8ea17729cc65e50b98f4e42ce47f88cd214b19ec4f741dd8c660774859800d0d32429424e50b38c66003425190a58a2e192a84ed09d142d425e31e8745212d0c063cd818306021e8a84eca1512c227e46618b8f12f50776161803903ba42746a58579071e429433486890d3e42cc3cd4ffb86b23fea85bc35905c942d64e685b51285341668289cea1671e7c858c1c9030542b65fd89ee83bb07741618037214a19a4344909d1a96126424d838f070603940c1802b1fde420412482910d654276319909903ba003424e909d0a223aec3a650a5a14a352c85685e5215f14dc32550ada14a15e4855c6330bcd42a65878676a14b18cc85250a7837e060a852c1dd07c2003475d874d212d428e3d1879aa1370b9417583570105204e5078a171412204c4fb508f93a6277c4eb881313b107761618039001a107c31e81dd0f3a423c334869d0d121a7c3cd81c90af2060c24e838f0a2217aa847c63d03ba1e7484785790bce150c3f4508f801a18f425183e10a2e423c84b41dd8586426c33486892146352c24c849b071e0e0c07286b3030600ac0ee8248a147426c34486690c7a107c161803921461a840e48183071e17ac2f485431b6d428e006849d0a22145c2f3908f1b6d42864bb909f8b6625a284ec00d093a144428b84b10a95426e31e86ab213312fc3255093a12625da84bc5e70af2128c25085170976152a84aca0f137628244fb832b16ed424e4b1897512e625bc50d8b76a12318dc09b864ca11f40ec32542298ec21d7c3dd87b90aa2040c1148da2a11b1ee43af908b8a0a368a844c0e5022a0e62843c6011d31421629086d29f2b3adc7ca5083828204ec1cd508184da10c283fc13b00a2029283eca010be6278a83dc02700520f920eac18f064e0752773c57f1dcd41e60d2835105d941de15c82c312f60e9c4d450758a2e147432a5073851641c620884569ceb0f6473a506f8af2352c5fc85eca0db182c2bc87f90f8e1c24565810b022a352c2f68bf90b4141ae3c0877b04be08d434d8298a0d31e3c6678c711c19419e0158841151d41961958ba91479418e1958ba8a0c300d401b8750a0bf1584329505d8d363f0a82dc79705d141660d082ec9a0f03446835057866a34d282ac09906dd414e213863b0fe141463708e4c93832f1c36f89c09c933924694504f874e3cd4710ce2106f141363a387eaa0970e9c62f5049803207ba823c425208b) (ReplayFast.packedGroup 6 0x451470784bf1fa6167403a8836a2d726344ad89b71c5225d28b4c5b71289459e05682f903ba4596773916394d2003a897c0ad05f207741f090f51dae44bc89c915da28a453e2a4803aa28b1b4c36b8795071e17b289cc271145a003a897c5e70bd61e541c786d8991f333401d40ad85f202b433f910703ba323c66681450075323e17c80ad0cfe441c0ee8ee721f6003c2c08c8f007543ee09e800f0b0217a2878d159228a12727d4c1070c9902b605681dd05f23ea488a8579007644bc6a54f8b8916003a706c63515e715e489785e8815b077417c8fa9222a15e423d827104d2098c88390af145a383432b878f0f2e13b400784c3097e3f4c2ce90d700ee01d45b1802b0c4618d405686a9035a092488e8836815b15e42ce804900ee016c13683e921e21f3c7c5839d061a0c2c18880ad134a28544dc89771bda0a9c7028920815b2bcc4d4897b0f4e0a9c05650f180ee098c136827107d2453c186878121e21ab40f7818513fe44e449087db21f544e646788030cf61e9c4c38325127143ee4fc913921f619ea8a7c04900ee098c134826d08220c2c8a781e706dd3ea61f090f5215e00ec75285e7199a152476c80291f5145160148faaa15f09c46738fa8a14b03b400742f983ba429434482f9215e45147bc8ea394d23a8c880ca692286179a857c03904d2098c7528bf91dae17b4007838301ca1244880504b8076150476bc5811dad33be0b681b885f31f1c8a2913505f12f964d28a071426283482589768883267c15383a708be3cd217cd0af05f24514852868903ba0fa48ae843300723a945fc8be50d2e1a7c8b187930bda033486b844119dd458e57d9153a152280a882cc5f13b133be67790a992e2413e0eb899e99df26a450b897b22960a9c8274be5a15e45743d18be4986733b48844be5a15e457485281dd07d2454c3118be519de1a844ff89cf0fb6248440187a7144216bc6194cef940627fc67787da97cb077485282f9215e45748a99145086600e45fc8ea50d1242a45f284bf092e2104878915e97cb3a94131826d0d121acc1a88be522be00644208491001e0aec0378440a15342bc8a2915d086600e45fc81dd1d4a0be4852868907d242a48af83112209457e17690d70bd9454e7529152a2bb0be4552915ca213269450a910912b9457617c915d228a10447bc515d85f210448a290a522ba457c350916193fe318e2d78c62a2bf4264359515d8c96156401d49cf939e277a8acc51108d212728a9c67f00a942be85281dd0cfe3a948a987e50bce42bc5fc515590820baa8a9c63500a90be63e382f8a1ff26944bb82a706f10be68a290ff085e0774752826304d2429434482f90926126c007859d229f01dc03a83df2203092401542f9a28a43fc217803917f20774752830d214a1a241f491010f3e0be42f680cd21ae44fc5cd915313fd447e2d789aca203447c31190ff061a429434483e9229e1a5c34f869d22aa44044d38a1703ae25e2880d1592201456e2d689c4a2b3273c3ed8927100e16b44fe89ab132e25a4694894ea2ab0d0c15a82e5073a45548abc9dd0b5a27328aad101139e1f6c48f8ac10f7627f437085ad138d273e2d689cea203275c4cc89ad13be44044ec514fa23e188c87f90a507d2453c89589ff0fb6248440187a722a733c435090a122a316bc19589aca29f43fc0ee914f214934fe31191030b5e26644d68d3f12a1453e33f8ea517c20c32882c62313fe1e9c88288fca23f451487f842f00722fe40ee911ea29b268437089a2a297282c3708a10a1ff18d487f5149937e16d449a51478b6e24ba8a2c03717f243d25cdd12b13fe1e9c47f880310fe26cc4b88b9b0456269a5cdc2a7173544ae88c89dea1ff077487f8ea50bd2179c09e8bf9224300e421450ffa14a19fc0ee87a11d4a01563cd85e90bce01548a150a583ba43fc2bc9115225641bc07691430bce42942058f78a14b43fc2bc912b03ba41bc07691430bce188c1c180e5071e44541f4847b228a44842188263001e123c0158249030a4292890c4212241451620d8f78a28711a40075141939e16cc50a513f856a0ba289ec9212277233c33b89eea26315e4898513993260c644bd5137867a237a89ad06f2267435c2e451318bd644be86b859ca25b014404f512ba1fe41bc09e9129a1ae364a5efc79f17bd288e511898f062626e2511ca1b1445449e2d79125935a0c7c4c150c1a1f6433c3ed892110061e9c86050ff83ba43fc1f090f500763a9485551239d4a17b2890c03b0c7a447e75285e6a23b110c32a511b9cfa1f3a87fc7c721fd44662d78a14a1ff0f840ee8ea50bce188c1f4847b223218d487f50d78096435a88cc26304e242e43c050f1888a195252ec9f7141229745074a05940a1eea661ca17137a330c8678a311dd9433e65e8a1691ef1284252800b11ed42e625f8517094942a6131827110823c3e28b87809db716bc4ee4deb8b5e274a570c02700520f8a557c4bb08ce12820eec1dd1bd6445401d8f0f15c243c45574ae18cd21a248864aaf9e1e07746f591150076108483783830f9e15e45fc85e70c460394161840b04c609a413883e908f62abc57090ad21721a9476d89f7142e282450787db0dbe42a276dca051db61f6c490891f119e2b0433b87bb13620ec44b74edb93f225ec50889bd1db632f285cca01219e280a570c00d15c2))))) (q (q (q (ReplayFast.packedGroup 6 0x9ca1b3ca0109460f8401385e70bda479c3698623019a2f8c7b386570cda477c89583671ede32e40638921123e45dc41091c921b10dbe358836f23cb18dc84c51e399e22bda67cc63723c50dbe1bf86b11aea02b48f2859d23ce13cc24a84bf1fb247a48f683df0f1e19b4368836f035a00ac1248655106e0a2405880bb19f147b636a8ff523d6082c01d51eba3ae00aa8f4c07f00ee47868f0802aa3cf179c58785eca3cb128c1f080270052179c2f6813f197e2f8c7b380091fb63eac36b878f1af20c3a8f1c5e91432012c8f0cd63001d47568a691d4a3bf128c1f0802915c217b40d591dda1ae0baa8edc027094616748ebc075001d0dbe01384a30b3a01ec03f807506de474a8eac63523693dbe5ff8f6e86ff0dfc2bc90e8a3a70c1c8e8c00f038600ea8e5c5eb154603ba1bfc37f212345c43e34e0387f6260a587c13f21ad0dfe1bf80ad08f6472c31191bf0c6e475426184bf0d4e42444ff8a03161e380c8e883111d9a057c65c8a011242233c8e98deaa12327fc8df8637226a11ec8df86370c6642445fc84a323ae17b28ecc15f1785475e01480270c4632fc7b390d7007600240d591d9051e1e043968ec50fae475c18251d995c2427684e831105da33c28ebc921219f0c44573509da1821e9c8d891c111fe233465d8a00a12342b401d90cf14ce245450b8a0b142a27e484e909116f60cf41478c34a3ab472c8df91330941473e2d98932961f473c4d289f5140e284c4c786e7196e2c3c65051cf9c06336c7658cea9c0743043d391cf11fe233470151338c662fe431b91330bd9474e8e68cbb064625628e8c9ff23a2336c3d34a1b9436288c4b151d191fe23f44668aad1402380c3ed51cf934e0fec4c84e03a39a0fec8e748ed819623b470180c6946327e45058a17219e28c45b751cfa39e26728e6d1cd130d473e65d89a0a39b262c66c8ca0a39746fc2f3910b07c1472643f8af9193645ec61051c78bd619340999130a38326741f789b0a36b383c24f851d0bcd46c64d083ef13690dfe056837f0f22363a8b8c60b16990dfe1bf914d897e45328a7c28f0f01453631a91bf0c95442e2f38af3006e2fe21bfce0f093e1ac428b851d212e36cc01d8747051a1e020eed1750f7a2dbc60540ad87d202b428e81dd23624534005857f08d2119c236914f22e2442c344848d0d2e1a7c5ef91b50e9a46641bf803b08620efc31985ef0a960e3c2a6824904ea470450151c5939216d449f51c1a382470e4fe872f13f547063ec892311d61d944fe437f80362f7c2f883e904c646ec1bf839d07060f2c3cd85ef0f52188c32280a5019242d43de890d155a1f6c501510b815a1804885513986aa0b9a885c1dd229a453c2bf917108da11a48d880ad0a3a11ec25286a30afe46d488585f11d3a44e28dbc6330a95442e1f488d50056039488585eea36b15fc8db879d23694536056851d2362470433f86892299470605691bf8a3a18042515115a15a44528d5c2b7235546f634b86a3093d46ee13482630491453e23684690afe1b648838a2d071e17bc0a2914e9f1727d450386591f1546e62d789f4a36f108431e803aa36b17bc1c6879aa367084436c51b1815a180487451af8d361a9c24f51ad886245c60a29170a3570b0c0d651a992f2264463f8942a25f0adc89751a7881a00ea8d2c20d001d468e883821123431b5436c84f30ea5467e0a0803aa33b262c370898ca32f2b048c1d19516d626ca1bfc38b06fe09228c0c5d70da615243a9514d8c0237fa647c1370ca50c363cd8cb1232d07766478689015a14740ee814523021234249914d233a1a5c34f86330c0e00ec015826904c609248c18b0110820c328cecc8f2302466e24990e8a333181c015514d8c6a07725dccbb9229a1ee28cbc2bb001d07760569181001615fc0ee5183a306273c2d6899703ae25a25dccbb9232b25d45e08972a3270bac1728341010546464ed85ad1395463e08b811905d546060568601230110ce01b8432a31b0cfc89f5181991e1a2433f91810159462e2228652a1bb0ad486e51898306003a8c3d109230b16bc8c1c99913be075c4b551818a3a37fc874517f8ca645f60af90f9a2de43e44ed516f8b6e16bc49a50af9106244a6d7c341227d323e6d780ad22de175c85781450c0214745a68ed9001a323a8b7c0ad0c0245ba89bc2b5226d45ee1d383a112cd45e602c800ea2ef33c465189b8a2eb267456889b09b5f02b43008daea2e72104173503f84e240fa219c0390865077623481dc85f342ec17c41dd83ba17ba8b8c037027a2fe42f74f8b93ea284c5b38a0c9b5f02b430280ad0a3a12945a690b907c211ec7c59171028a3de42f88daf0d4644e689c8a00946f255c51b89ee9b5f280413182710c4617c41f487812176423c3dc8daf223145c6056916f87c22d3400581dd0afe17ba8b6c5af13ad44e685d9138a2cf194c22287aea27342b489c515d93ba16bc50951398f72445689d89129f17002c0ee857f0c6a17ba17cc8cd15821ee452e41dd821a04f407740ad83ba0be40568f8b0cfe441c89c8493222a458c825800ea2730be47c5867f220e02b40ee9167028a412c89c9145891a003a89cd167028a02b417c8f8b0cfe441c8ac915ca25f3adc1754f8ba25e445405691672272412c17c81dd1f16383c81d9144a27344bc2bc80ad05f20774138840b2272) (ReplayFast.packedGroup 6 0x456424e90f10da61b6428b87411fea08a631b8aa30bd505ee1bf8de30452086c344867f015a0f7c359837d093615e40bd90d522522d8c3d1879b134a15e43d1879b0c46395c1b482c722ee00ec3968265186600ac0ae90ff089e016c03d8311222e0a8c57b8b5f20ee285a1b4ccb1001d05ee86a857921561e8c3cd9013134a15e4163803b02fe05ec8bb826504920da401591e580f6408a86ac57923d1395e2798e569867082c487c28704910f7e10d84990d420dfc6f1867f07be1e8c3cd890f0576461a487ce93230d0f7e1ef84bf121e086c24c86890cfe1e642c0900f0bc213cc31990d48bc33fd48c443df86fe086c6f186a1140219fc84c86230c6e18cc3d185e10f36404c619910911fa2ab41ef45e18bc243ae8fe803a9bc70dfc10d86890cfe378c1be90eb0af2126c35990ab23d2480400782bf1fde3fd40c150eb86fe378c10d867f015a0df42bc849b215647a42b190eaa1ff47f42f2811b0056082c1428248a1d7167432a8f99017601c405883051fde003a868c2b5067e0b926f1c22906fe086c34484bf09321a8424b8de321ba442435084970d12437424c91849bc719543258637230e2d6e15a90ea861b08fc1f24229861a2d6c1bf821b0cfe4794359837d093608a25afcaf71b3e25ea114c8410af247a43d1879b04522696026859c845343445b186230af242ac2c2839d0b860b1c8bb872d1bc626944e58a13142a28344c787d707f62d7c48f8923158221fc4758e17045243fc28681269bc73dbc1ce859d00b60454040835d1442378c18c8d9ea3ef31846d1437da2b2127487886d30db247f4013800906fa00dc3a951e5861a0dfc8fb50d182162f8a1efccb913524344508430d87be2b845ad837f043619fc186849d202615e485150d1937a3ee44c9430d96b6086c25f83df06fe19fc84c865502221e8c1f182390db217841864b5ba1a20dfc10d86890cfe02b48fd86b316b641ec24e8579215647a49008d7523c948061a2803b038236241458099209147a6855863723d217a25adc841079e0ad48c6851123ce1b647d5879102f22d6a8fdc37f21a247de10d84990d42125c4209186a15713cc85551e5a3123fd400751898daa3b148c44e538f321e448e98e531b65243e31b890ea1a30f7c570821b0d12434424e86b30af246348f3811500fa13cc2b18836a1a30f7c344867f015a12fc84c86550c6e18cc08883e3106e08e46d783410daa02c47628304a05317a42f6863d17f138361bb812901b50da600c836903dd36ce01d91f7001d0dfe1bf863f1b6615e42c08e0d097e19340aa90f8887f09f421f89069dcb26cc7728956840b0dec1bc82550409383624e9159004e145c3654db386fe18fc2f48db30a22086c7068133006e434424c9028a1a343448ac4e0d8c7e00dc05687ed0f2236cc2f4851117f21cfc1b7437f9c1a0dfa071c03b01c647940154995876226527e9c73f0fdd31e60858c7899bf3f4c8bd8c5f19bd0dfe056863506fe1e443f6437f8c6a179c84c915882d726644ec8983135a0dfc0b551f78f321e440e1830e9ce7045473951f581c6003a8eacbf923aa18f43f74fd3936e0fac4c6437f86fe260a024c049001d0dfe1f589ac843742441bf821b0f2a15e42c08b4d094642e41f0802700521b4c36c8fab06fa1b2e31b91ca86fb03bc7fa85490bd5086e8df821b0c6e46d42f484bf1545086e10d837f23ee46fc05691fb0c4618cc35586ad13fe00ec26184bf06fa19b40078d1b092a16747e991e700ee01d436586d100560a1413981c123ea1e9c8f8d1f90b6e24aa1bec03b237e47f41f0803b23fa13b44ff859d23fe1cb4137826523e21e9c18881ef06fa00ac0ca800f0092013418290a2a3ff47f427691770daa082c8f551fd8da609ac36c51fba37e179c57983e0a3f30c64198892ca3ef46fc31a91b50bce17a425f83e10c9a04cc57951f591fa2ab450191f3933e32dc4c451f191fa2ab43eb8a02a3df45dc00751ed832a060a8f4c0350ea60dba8f2c74b04161b528f0c0e9001d44663788f3486ff086c23d90bb06fe15e42c08b4d094642e41f08027215a472c3118635223144b601d81c1060e0c3c1a5912ca2e31fc48ea85e686ff02b48b891bf22160dfa8efc1a105c946e6511909286ff0dfc25190b907c2009c2f385ed1bae32fc7b3866f0c6600ec3d18d89038220dc1a58304a233423c88c91c30fae248446786772371476e2b3883086ff46fc1bf8b4d07c244ce31a85e6a21744cc88551d58a862fe28e4c2e905d62b842258654a2e3086c356437fa21641bc2ce863f21ad086e1bf821b22e23c121b3c99507ea25f210dc37f04361e542bc8b4d094612841f080290da61b647d5874123ca3fd210dd1bf06ce086c6eb8e0f2257055c5e1421ba256086a889c3a706f5086e1bf8fdb06fe1ac425f8367043612545e184a9222545de3368ff50da9086e25183e100521b4c36b866d229e086a1b3d1bf06ce44ae8d786a70a22128486cd1e70b3941566eb84ed06de33e631b8b6286df037c07491e086db0c3c1839055001d0d9e8ea837f0d62130c1b7836719f2375c1f086cb0b3a0db431b85e90212012c7b3813301921e8c186808099f30d9c1bf86b121b2125467c859ca1b30f846eb436786fe3f6c1bf86b123aa0dbc26180ad06ce12542ce91e709e647b433686d123b600ec0e3802b0512)) (q (ReplayFast.packedGroup 6 0x15479786890cfe02b48488ed7056e4364359849d004e145c84d839d186e1f328e4cebb001d1f3632586230c66273c79b91c30fae247c5608a010f9a317c8e44f378da647f43a94c3780aa02b48488ed721b212740138517015a424476b86b30d120adc84d839d186e3cbc33f86350bce17ac326879101d60e240b086d91e6e02c40ef913523921f348e58a1313ba16e44e651cb98be244c40189ff1f8226ca8e4ce1d140d44d6510898ea1b31a2415b84971d6e44bc1c98bb3234a2862848c2b70a220f8475b868907262ecc89780ed143208348a140558882424402a4c339866027a80dc57921b10a863c987a92406090c173405580aa0a842e48441237e15e480d86a320d9406e15085c9088246fc2bc901b20db383c8f3501ba392015435491530542125402a85c9015a01fc015901b06aa210457d84510f2608f4172501b8542172403f8579088246fc76586cb897e20da150c2a100aa110425086a90d464802150c0550882128435486a3094600a401383e121722d348e480ad0d962b8415091cf02ee06aa365c6a906aa2bec84c87910f26479c2f6901b001232fa150cb4d07c2128c014802715c20a848e781ab02e605c400486d90d96472c3a6863304e600ea220c44120da110402a869d169e1f1a220c4410c0244d2901c7930f520ba289ad13500aa1a7c34b9201a392454a8ffc57923ce41bc5fc91fb806e435a8f4c1d712e144d6220849b00aa1a2489a835510820b943c98afaa26b11042bc80550d2e19fc8e491e9173e44d2898c563006e14ec89851358af2375c89a4b9fa3fa395c5cf51e980aa1a5c34e8441093647a45fc8037226947a62bc84f30ac61674765807f106d110602a86890cfe47246ff80270d3a45645a7869f0d2e1a248f491530d3a4564220868906aa0ba48f3879115f547a6013869f0d2e2b848e79152a3a31e448e98db3069e32b28e7c4411b1e0bac2c091e6a39302b410d8054918f27bc4ab89b3118e25c28c3c2b5068644fc3cd817711bd46164b4916f8b6a24aa8afc9b307d626228a8c9ab0b6a24c26c7c2eb05ca0d6c04144418f3217b46eb8be284371e746c7405580aa181402a821b08821a648a84f759eea2b42220c44113fd3a4e5688b2b17911106220805504363a4c8a8c601169d3a4e28e85f10d1212643508edb230a44a480f911f108245448b7806f06a63a4c172515190820bb41a990f8a03f407c88251298b5e2662882c7a721a70cd43724e5382a60daa69fc7bd181745ec4ca896497372d6c500444180aa086c0568601169e12fc3508699088227fa50fc7a10fd91106300863508823b6c3f687930f4245fc50f87a702d716bc0b54ae7922633c45734b5b8f7a1ee460586e113462b444db44418c0218d42f8839d0fda1e848bf8a010f7a0dfe48988030f4e1b94191833512fd0df67e0911e80ab1f1c02a41ed8b66265a0bdcded136501561bf821b02f607b434c869b16b601542bc89ff228238dc7658ced11fe200c560899f140227ec4c4897107f6110202ac21b03da1a6c1bf8b5b0d3227fc24e851722b20df4056805520f6394c50189ff133e33ac69f8cc50bd603345cd405586fe086c0f686990d362d6c501849d0a2e0df405680550c96188c319803b051e1e043968af70622360466d4055893a4564344867f15c234fc02a85eb0b02434a5adc37d02f644d45ad50ff8ef2115a059c30701660c3a71bc5b7239d2d6e10d81ed0d32127428b915906fe1a6c1be86890cfe02b45ad907b1c6e394e32586230c66273c4ff803b051e1e04228872d1ca538de4e7915913fe33c43d388fd155a38dc3118fd9a0ee1f6a71bc5eb21a616042f34b5b96b6435c2f5863319820ad419e803b051e1e047628cd300920c12660cd3f13fd2d6e15a91c883db0df40bd837f043602b45ad81ec858f1b843b04055a2be0c443d388fd155a32e431185eb00aa47720f6d13503d901563c982b900a907b671b8fd9093a145c87f914113fe38748b7835d02be3b3432681ed0c46113c163839d123e2b0450085af22090b1e66082c7134143fe7ec86b29c6f3f6487f849b0af245044ff91c30b3a38dc3118af7201201f450d4e378c9638dc89850ffa28227fc8e1849d0a2e2b84325862315ee286c8098a1e9fb312648744d89a3862bda5adc37f06fa05ec10d8689015a2d6c7ec91351b11394e1888af69b1312c43a69159093a009c28b90ff1b123d9c8db92011ca617b26c4c51722b236248db803aa1ff009c8a091c309621d3457090d1214227fc89486230bd6152c7b390fea253454457b50ffa1fe179c311803b15ee07041888304a1ff16046d950f19346075c4ba4fd996b61aca7cbc051001d378e7cb897496b70dfc1be821b0d1202b425f84990d42125c5ad90dd230d2d6e32586550c66461c5ad8111106e36bc058834100de4744182437d84360df40bd803717f21a647ec8de29aef35dc4d44de3806e2fe46f150d58f22375a83bc99f07de26ca1bec17b006e2fe410d837d1fb315e46eb4c33828630ca1bec03717f20df43508de3893a145c1144c33827617aa1bec37d0d6526962b389de86fb12fc01b8bf904510b1e5ca89a282f7086c33f82c702f60df44d24b5f8c8e11524d2c5791cae3f642ce91ff00750f7e19a8aea86fb086c163849b02f618dc5b1836f02660da63b78650858f086c0bd86990cfe) (q (ReplayFast.packedGroup 6 0x125c72b81811e6e17948148c3f858630fa814d2150f260e6c108802b022219527ebc14300b1060631f8fd7001e0b0c0c04fd78c7e0b140768e2f2095204e05984b100aa02b42f385e9039e13cc10888131aa73acc1c94813842203ac5348a7904863f5c8c4418199c2334c01d40b38166015474f84b100aa204c6a78dd7243e0b0c0568f79016606048d785170052354c35390290f9a015425888131a9e17b40728623015a11ec1ce83e7052e425450590938f021cb457b831108ae057c71b4a0b93f2282c5c28a16830340a46a987cd00aa12c44098d4f1bae02cc90f82c3015a1ac48498393188e22dc0c09226a12711ec1ce9093098727bc2618a07170a284a849cd4f0bda03946eb82c308f60efc0d8802b092a424c3c79224a12700241ce863309aa112c8e98a01201e2e1487e48138166015490f82c31aa612c43e680ad08f646d491186a7041a0e4c1e583bf13fe130e69e88ff119a431a059cd532052015490f84b10f9a02b40598d4f1bae204c3e780ad00aa1f346a9921f205212c40598d4f1bae17b43a686ad05860e24261878f0c6600ec3d181bd24324812261c055096202b43e68d53243e40a40598d4f0bda03943558dd710260f2c01584950712130c3a686ad05860024319803b225a06f483f827303d64392409c623058611ec4099093140a0e747bcc39304263de2849c913121a233c5568cbd0adb470c3eb40b38d5a0b0c23d85e70bd2488c1f080e5041a0e4c1ce83cb047e0efc4ff80b30f1e47b40df9093237215b2059c9ff0d5a065435584c308f600243cd859d02fa02040f780b3062215b48495029a43e354c2588055015a40a40759171229a1a9c707909700761d1c10981bd051a09ca8a6cd53229a1ac28a7c747229d45c602a84b1243e354c3e680ad0c6a45c284aca0714262e144fa456da17615b484a5171858611ec8b892230f4208341c9839d07960efc85d90932396425488ad115140948864eb85bd1279354e6a986992441489616187a30c664812910d20113fd43b62d989c69aa70154258867f243e0b0c3cd86890f9a02b46a990ed0f9e0f2c91186330c6e48143d150ed8cfe0b0c3cd868921da1a8491092231a9e375c91292278c66428a912cfef0f45488e2f385e90a2203940155221858608342f183931fde0e741df92212397472c4c7522194361e9c47e8aad1406470c90987d8a3c7262c1fa89b4a1db19fc16186890d66126424b90ed0c46353c2f680e5005608341c983bf1406470c899d1e313fd43b635984c305861e6c00485e70bd22fe407280390056178c0e4830305fa439687290f89aa70154258921f0f9a02b4899902901ca19fc161879b0f421a242888bf9005600e410690ed07261a841ce83cb077e456489a91cb14361e9c47f8af912e20a946a951cb940e28348e58a12a43f12c402a9101243b353c90dced7001d4856758879aa12300ac1e587cea01f281c4f8897312b2262c0c78c1895b32e543978ad88bc708340c144b180aa15e42c084b107c247242f14aaf854a26345e389488bc7403c2c084b10af2424425086a3001e1d3455783e121721e6402a80ad23a246dc01d82130736178c84c500fa12202b410d44b18af242442c080550d3a45648e48795212215e43448dff0a2e1a7425891590d2e0154056900f04361d343cc91d1236e00ec10992150735485e0ed8272a1230154848921b0af2128c01487cd09421a9c0d883e12172403c8e887990f2a485a90dc57921222abc1f090b90b02015405686ad186e003c8e4874d23a246dc01d90d9042606f490cc1e504e53efe7df898ca42726cc1fa8988a1231a242c09091001e01542bc915923a2127428b87990f2a484c90bc64b0c66481a90ac5e30c95484e2bc915900aa474424e85170d664364319864aa42326cc4fe91cf8762317a86cc7990f2a473a848c581001e1e6402a80ad213218cc31b85e314fe00ea61fc21907351f3602a80ad056e1f34848851d0b323f4475b8c3f225d42463e690d90b9201dc03f80ad0af23b2c02a92112122383c24f91b51bae145c319800f056e00ec1098393077a20da908c2b70cfe1a2424d879b0f523ae2907c2b7077a42fa8d2c9b10dce26d286cc7cd00aa02b42bc859d21b201dc76591a5241e383c3588019236a375c319800f056e065c01d8213037a0a341c982df03dd483e2bc859d00ee01fc848c2b72121469686c807700fe0adc3559091892a424286cc07700fe0adc24d90919d6e00ac8d283928f9b015405687cd0a3a2d345a78eb7176603b486c47cd80aa02b4848847b0f9a128485c8aaf21d21a8c3548ed7056e086c8e8800f1d761d348db803b04260e4c1de920d946e280a905cac1140948260c2867c970b2e1465d52078076428c66982610f01481601d81c32145480e50389b51e0e25628e8c0eb0c6e17aa8e7d0a3037a00ea3e6c055015a424476b82b70cfe1a243e686970d3a37fc01385171b1e0e7464a8ed71e5e086c8e491d117be473a8e8c4b104361d348db839d192a3b5c15b864b0c6e47448e7ca03238627ec4c490f30fb20fd44d950f3923e2b045008c5f13f9428e879803a8f9b015415b80ad21221f3476b86890d3212748e785170cfe192c3198637001e00ec109839b0306178c0e190a2a40316cc4e251cf8d32127428b8c369dd70adc1de84631dd530de31a864a8f9b) (ReplayFast.packedGroup 6 0x34005890f056e0ef47758393046e06aa487d0270c4600340d6902708f61abc52e8489073a243a813c68909223c7e7f5890f921e00aa63ac00b091e167463a8209005523de63c8cbe83031f1c04080b5030218dc351869708d215fc78f88f70bd93c7e234901a974316b43bcc5b11265060604086370c6600ec05a84690afe17b40728181015a086c23691fd0d2e1a943518623001a11ec3bc86471742129401481ab1e3e409c15b8393073a27bc4ea85ad138e2e144e6502787ce3c641c94f1f851e32543c089cf0e5a432c3eb4f19a15a0a8c50089ef2186275478c88ca9743002c23d848f0b3a00ac14482090f021cb463a81611d96280450190c5174131d67f58f1f0f260e4a3bcc4690afe17b407286370c6600ec34b8779217219523bcc6a508da00342478bdf0caa00ac0e387790ede31d205ac08108d215fc05a85e69faf39f48ee4f0fa20a447a660c2490ef2194205ac08108d215fc00580b5198217b46eb911a99870c8c4c14cc18c6a0204234857f0bda02d40058cbf020e02b46608cc30d5612fc32a4cc3815a020405a846908da02cc660857f0bda002c65f8107004a375c73e91e70c46003423d85311e1e1a9c66181ab213a27fa787c0ad010202d42bf846908da02cc2f6800b197e3304013910b0949330e66189a88a6318cc29884549983002c234857f0bda32fc0838027091a330431990409983124c00584690afe17b465f81071bae39f434d86330076330472bc28f08a902d604084690afe17b407280b51cae3c3c2448fd70d553f764b5818f12a13f5e74f80b49fab1e9c47e8aad1f7f484c3ed4f0f810211a42bf85ed01ca424405a4e578922424205ac6350169387675b839296f30efc4874a278fb60c0c5ca8fbe921f082448740b5816a0204234846d0166188c23d8a270d56122c873908e944f0204234846d016602d43a6857f0bda03946eb80ad091a12443598633005600ec14282fd041209cc1c381c114171e8c7bc45e1931e0fd44dc451793622ca44c344c38b66270a258c3b113650bf610492170491076e513831f064625320c0c25f05f902d604084690afe17b46eb846d0166060407280ad016a0adc0ed848900563adc1c98209046a06bc01d41db856e188c056847b0d6218cc01d828d05fa0e4c1ce8eb7212a282c28b848f0f021cb43eb891f1582409c70e85b913a62e144ee41af8a7615243c040b5810211a42bf85ed1bae11b4059818101ca188c006847b0c6600ec05a84890d4e00ac0d68209051209241ce8feb098502d6040846908da02cc2bf85ed01ca003400580ad08f61ac414681db05fa0e4c1ce81af212a282c05a84b12126145c7f540b5851a0704139872d0ede2bdc188830503de30cc05a86548963282c84a8a1b24264302181c9b51652262a17ec20904d63c3c01541db8d620a341c382bd072245040ed82490056145c3c0872d13fe2bdc8498a1a83b7076c0f3827308a21cb44ff8a1b15ed0606072857f015a1a2424684930d36124401586330076082414482491d6e0e1c1df8f790f46450400d862322661cb43c082730c8e0bf418180c921f102ce2bf8dd71cae43aa040c0b30962015423d81810bc20e7404085e70bd244049118a790a222fe41c483cb048646f401c8b79217644545004b798cfe1a7c2f240818f8e02020bbc975131a3efc4db8313086d020602a85e1096206046a785ed070e03946eb80b30f9a4874040879d0c7a00ec7bc8b7902ee05f4250839d08f63f543548a01140a43244894fd5893e1abc01483e71b720a2c1af90489ef319fc3cd44a18f3a3012040c5e1030202042504a5da15a282c8e187d71242247c4678ac1140a2972250c623073a1282409c5b1127912864fe8a031aa243cc4fd4081830201543e684b10166178490e8d4f0bda0e1c0728dd71dae1a5c35186a5237a1284014851707ce06c431980808bcb2f7c8584081a40e1e3c67f80808bc306042588055015a1784880922305863f72040c0810b3917866a78dd724360b0c7bc4181896201540c085e514d2179c2f481cf14f203ac12184f3001e19b42f045e58f8e0604056805521ca486c40980ad00aa439425887cd0a2217945f383e11fd616747588115158e1e6a409c0ad00aa439405984b10f9a19fc34e909722b23ac428885e507362c947f58211158e04541b9418180aa02b461d9163015a015461d90c7243502ce05984b100aa02b440990e5030241547eb4181815a0154059881321ca415405984b11cae060405680552052204a0c0cfd5015a0154059881321ca0604258904aa1cb3aec2f28c3ea097412c82ad21b17cf1e5c2f28be6a097425c1f090970bca3ac41cd82170d9e003c82a904a9fab02cc02a80ad1faa30ee1618c3a9fab204c05984b100aa02b47ea4181902602cc2588055015a19fc72b81810d3640a47ebd0970a22425c2f28c3f1d620e6c1088217005604540078fd7209540a631a8f370bca3acc1ca41818d1219fc40980b309620154056902903023f541618219188e060a7eacfd5218f179475883949fab3b5c6eb8fd4830302cc81484b10cfe395c344881300aa02b40c08f370bca0e5461f8793242940a633f8813016612c402a80ad20521a6484b85110bca456461f8eb1212e17941cd821117eb2fd401550978bda0e2436c50298d1219fc40980b30962015405686b3097e)))) (q (q (ReplayFast.packedGroup 6 0x282e1a990668f9b180c8cc464989e61d0436945dd8af213ba2a5c57900aa13be300859a892313bc01d4441a31e464a1f0c5ef0a263adc1becbb3073209a410e42f98d3248020bbc6930afe067c00740b584860f9a056c243072d02062bf803b01d617ba02ac0810c0a02b453b821b05f21244040851d016a128c2bf800b21720f8402a85ef0c0e05da17cc4910102147405a84a514ee1aa417c84a30afe42e476c83e11a2e01542f880ad08f617bc30380eb005646cc3a6854b00760df417e8c7486fb28dc518421f8e8e1fba0bbc0ef0266194a05ac0810a3a015424880b5088215fc234848d02ee0be400585ef021a03bc01b81331f7505de040860502ed07866628d7682ef02d4220848d08d215fc005849100aa020428e85f1015a17bc066810d01de00ac01b8035026605dc0f08e77149607ec11c823508aa45748c8911f2252087c1d08ad10f4224347bc887d05460dea10fd11f22522b445108ac306f9078605a844108d201540bb857f0bde002c040810d01de04cc05685310fdd05de05a844108d215fc02a85ef0016020408680ef026600d401b851d00563d9c248848d001a1a2433f85f1015a05dc3598f37043e45044ff915d238644a4749911f052209244208bdb010e39ac1a281e1018243e20bbc0b5088211a42bf80550bde002c040810d01de04cc248800d0d1219fc056869b02ee28b4298c76f0ca505de2f7810d01de04cc01a851d005617c410f8177052a115c124884117b60d1c87c4177a2ba27fc894901f223d02d605680b5043605da24ec7990bba2aea0bbc1770c0a02020bbc0b5173619fc2488055010214740568177097e123435087cd093a181c298802a893b17c424e8feb0c0e00ac6cd8b4519d20e4c1b5823508a112768ae89ff223e34f447f8ac116d646520bbcb9b0d1219fc2488055010214742f880ad22b21274359800b0afe17bc086802b236605dc75b82b7213505de65f8feb0522286a05acb9b0d1219fc24880550102147405680b50d3e1a746ff9159001615fc2338bdf0bde0434075802b23660824302810d0016021c3a6802b003617c483f81771fd63c7c01d854b0a9a19240618455238a09d45738a0b0eca1d9c8e1914a9417239c5608bc10977271c2d689d684133adc15b8d8e82ef1d3400681c7001617c40438a0b0a9600ec104827304ea28044b891831232201c4d98f6b0762280c0bb8437238612ec6144a0b803617c42a68649018647145058ae797422772505d183122a24344758aad1366280c8e187d90ebe12ee1fa86e1131502d6040860500aa020428e80ad016a00ac0728119072a1e6416182c5228617ba05acb9b0cfe015404080ad141612ec25f848d0a621d3405a854b0bb6177c23640b5815a020433f8b9b1416123429887cd0d420094248868900aa14742f88bbf22ba2b9c78f803b01d602d40074ae793fe2b9c8c14a0b8922020428e8025173619fc02a85f1015a456424e86b32366002c2bf874d08da282c0758c35197f46448ae90a1223e418c8c14c3588ce009428e8feb204e0a4401d854b0c9211525cdc69714ed282e3448eb7056e464c5054a77892243a250dd17d08a9175e89782b7046e38722eaca0324263a1a298d1b30bbe02d47588aba88db17bc05a8abb058a450a17cc6970d461292142c2390db1015602a80ad043602043028531050a02042eb86230be211ec8df846d209247f451890ad0ada0be448f453180aa1a7434f867f050a02042eb85d50c4614742f880ad0c02181c31986370c8a12740158f37007600344e7874d0ada247c560853117360a1c5528455038e08e413945318d3e409c61a42858102015434b851d0d4618042524181879629da02ac0810c0a12440c08623010217c423d86350a62015484785af1f15015604085f10c6a1244298915d0a3a181c015864500aa41240c08623015a12348c88a1b2252273c35991c315ee3dd4142831108ae447a50dc0810a6206042488055091a464431a851d0c0e00ac82485d90c4602b455d8209072e409c1e282bd143636244e7453181021474303802b0c8a190c8248491030217c4056847b05121e043968cbf1e3214c25edc7a317b514c631a86370c46457451887d7123e2b040ee87bd073a14c278cc4910102147465f84a50d4e4124321860700560a243c0826b03021764056847b15760e5c1e28f18997f466c02a44918c0202020c0c05508da02042eb91fd2091015604080ad00aa14742ec8eab0baa18042518eb31ef102d6161820d07350206040857f08d21f1c2f380b503020204234846d0166412c234857f0016124485c8cbea0ab42b489d4491a09211a42bf800b091a124401c8563197f17b465f81070ca9412e2bf910a9e1b1e7c78650498c6618dc01d5029856e1e6a63ad027001a06b478f84890d5d243e4ec85b1127d0bf615b83bd06aa3baa05ac0810afe11a46eb8633007611b405980ad016a086c2f680e50302188c23d890f05fa31d4354869f217642b44e7913d0ad931d62bf84691bae18cc01d821b0bda0394311847b241a30d6236800d091a12445ef874d139e071c0158a2723860824491827311d609d411f8a0107260adc8b5876114bb1b844fd42fd88f6124c245848f00561abc142874d05fa0e7452e490f8c4611ec813890f06be0a2c61a8a5c921f31d44874eeb8726097c228490fa04e) (q (ReplayFast.packedGroup 6 0x46862de89d49a3b14ac02a85dd21f12dde1088cbe8fbf183c7f487c88e6f24843ef46c19a023472295cbbf031a1ab43558d510a560d7400a860502be193c31986371d9a41cc01d452b93fe06345df86ab096e1b2c39b90ad13fa470c2e189b312e227ec19586df16ee1e9c5538af711fe140c29588d70aa61b04452889f08b93f560df81ee8e6f1cdc4ff481b8c1e1f1a39bcfd5073a1b2c6a885c30e6e291452c91b910351cde5df818d0d563f541ce91a10d9635442e180550e6e3fa42ee881b936625c44ea9077133e0cac15387a71b3e23fc47e806715f221fc5568bc90fb62b9440d4fd5a3421b2c6a88bbf031a1aac3568dc902b61f3c7ea8d71936625c483b899f06560e7c15387a71b3e23fc02d887f1ae2046a8dcc07b0b913f560ad8025004e0054072901f0c4618cc31b91b906220d2c7ea51b99d9a00ec15e841b04b546be4d9832b12e12f761f7839f054e2f72365c6cb13fd46863028d508d973544365919987a62e32365cbbf031a1aac3658d1aa327139427484b4a3070d5c03c815b18f91cde2ad8736a11b06840154d5194062efc4f79183031a2efc4ff86ab0d5a170c4fe8a010de246648d089711aa21e9c68d85af0b6e0c4418c85790c0224ec4c4815f002a032404d91930fae247c4918ac111d61ee43dd86bf020642328c9c72d238642ac8c9803a9aa325c450089fd0de223fc47e8ac1155a1ee43dd8f350fae35443ed85f1073a267c39683e919c2466c1ae815f002a032c064844f00920a2c8248ee6a34327fc885919b8b6e24ea8ccc6231a3616dc300893b02be465632684bf0bb9464e20881c1051609cc62481eea3230c645ba51898432060a8c1c18d177e27fc35590e923061b2e3008579211e17242cd807f0d95460e4fe89ef140225c483289b2a2e3043c08882e6a2c7180c2ad864aa2bb2fdc3e3514d808201aa0c6c18d1405178e16185e2a2970b0c1cc4d5d828a357289ec269072944ee1538b989f030a3c3a18f809727179c5c985ea89bf182c5b08f050f8e2bd45fb810b20de137a7fbc15f1fed339e638874319cd44ce7f5840b08a9384670885e69e4f0afc793418d93fe16cc0c686a7138944b67f5825aa2370a5c1a8884108a128a62af8a2888831dcc2204b639fa22d8c2f384ed1432137a88ac6bf101944163368649220a00ea819c00d0cd640ca882c74322ed44061ae90fd82be1162568c99f15a226ca865c4ed1d7542f67ca84ed0db13e5615b8f9500553e6e3538c6299c319b41618ce094730b1451c43bb87ee0eea798c86b045506360c689fe844f3f441134f2f841e3e6a0c6c18d1a363cbc383877318e23f4432a810f0b913cbe2a58d1a9e0f432c33d4f038e061f3a77dc4ed0aba148a72dcd2d0f9d2e7675b82b704b70e541c980e51739096612d87d9049e09640e94a298e0a015451448bf8cd622fa65dc50d0ced30e6015815d14612e76108802a94531c1427686030a45221e483880711fe2b041da8f030f791cde27685228b170ee477d44418c961c1c3e6418d977e42b485e818d13e245b4220895924061e9c18883230672262c49e82b5145243f46a1444191fe23342ee847b173a01521efc2371e610eee77e8e5a831b42f45df86b112ae27bc61c83bb031a28042208b4b0fb60f7c4d943bb91fe3c1c3d389b306460ce44c4893b056a440468d418d859223345608edf19762dbc5bd818d08f6142408183bb1242200c3d3858b06722754514893a87771ff4443880d0fae1f6c39b87391a260fe41dd4c3993de445447f910514022b763028ff888832d2c1f4921320ee0ad41e48c3915ba03b40728af51e5e23543058237088144563d383391276442e8478d1aa20b188c5608b6f0be23a6253bcf0b0f3229da785c8cd15823c2a880d0bf145243f6420851f00a942f65df90bd169625c44ab832f0f4e23fc57c88c71d3e267a879c13321d7041c0b050e78af2182c21550bd94022efc4fd90ad12ae25c485e89eea1cb15846744b73831e3b7a542cd3d11fe2b045b94a7791ae2b045b78a771509432e2c882d496e725c44d98b7313dd43260149018a18f0cd419b89289c1315e470450c5900625c45db89b2a18701bc0074bfd806e18dc5fe50c18bf617e440650b98bde04346a45031874240c2850c099001d20ae343882aa12b16bc4c14a298af228a251fc8fd155a28fc4c44e3b9c7642540e191a094df2be45608f3514de2a5a84dc6dd17b913be3d3909d0b7213bc84d509d92d20c644c0509b92d60c644c150978b7a24aa5e7cea5179e003a5eec88112420ddc3ec81fb17b942560bc8e3aa1270e9c1538376a1230cbc19c892aa11f15e43008ecaa0c73b2c49d504b8d0a0152821cfeb1e313e7665f8f9ca04f0864007501f839e17ac3cc86c907313e2e8e187d89ed70efc5edc23b07252efe4ff8bdb0d0a2efa7b3c91f158228044d98a3b12e13c6615e90428bc3178450a4b639fa22d8a770c479001d3ac63a3828f04e529d631e8a749cef1d143c04e6b95ae00ea70ec41d1b37106c01d4d1781d600ea65fc2c51dc131d627a84790da6151c79b4c3580de3a52614cb2d0fb10f8615b80ed07c229a25edc05513fe2efe2ee8d1a97371f342f44ae78afe17a42f380e509d200aa53bc5f109a6179a51cc0ed14d22aec3e64a318f9a193a510ca39001d286e1df8c470bc502b645b80ad0351) (ReplayFast.packedGroup 6 0x5ac1b686050352418451887910b022e343f68e7d12223d52518c605085524462a185ea89df26d418f898a88bb00dc890436d82d601d4302864f03521d243a58e110bd61b143e341a98c0a36dc21541758a1232ea0b5ca01210a07740ba86b31c3605ac825807508ba41840d48a31168a2d8c47f84ef15821e543c889110fda0db47aa4b638f4e43e41888ce902be131476644ef80ea07740ba86b308ba42140b58e1b1462412c47f8ac109de1fb43c7891122fa193a488c5f1219a1f32277c8ff15823d548bb854318a50db62c087990a863a942f5819f1fad06a622e908503ba05d43598e1b02d6412c03a899f06da33c469e81a911fe1e545608a6f1bc624421b6c99f168a33b44fe88ff15822ee42f889710c9e0e9c0af8c5f244106a68308d3d11fe2b0443f8bb9122217c436e85e70bd2150c0668f551d8a0db43d081a886db24448bd8f6f233a337c1bc41a986da1e6c34982bf17c600940d4436d8f2e199c334836c88bb01d46db807503ba42140b5817509de412c5b187ef0fd211743c78793173617c43e690c9219a0c448574b9b8bd2193c86b8443088a14aa5b1c1dd210a05ac0ba86b31463386c4cf8f0f11fe27f456089fb0dc21da677689b289df267c82587e90f1e1e846768ceb11fe29bc4b841ed8a8e150c770417583ba05ac84286a1209605d4830876918c505d684286a11c564214350816b2096077403a91cb0f1e1e443c987a103da44d427781a502ea1a4c2f3851511c60d5c71b44ef89de23fc4b8831914dd05d62f887cd22ea4324867891282d742140ee816b16c63b6a0b5c07517361d2c842866503ba42e43598f5b16c6412c0ba87910f421f8c01d8cc1232a1a4c11b823d033a069c525800f19da03a447f85e9158217c43de8dbd02d505d603a8b9b0e96421433281dd21721acc7ad8b63209600ec0ba8a3119833524362860722fd28c62bf8581001e1d2c33286931cf2067436c84ed0056054451841758cca1e6c8ca870d1aae08dc11e8175034e292c0078d7501d233b42f488ff0be22b043de816b083236f20b5cced19d605aa5cdc075210a42e45cd8665209600d466086871a921c3430380df232a3b9c2f587910f32160436490532162003a5cdc075210a19940ee90b90d663d6c82591cb0f222e6c6a4870d0c0e17a40838a309737199434986d30daa13b427a823701c62e6a8e5c7e900e93d6e3a484f322e61f347ad51958f9a3e842f3517f81be17aa85cd0850d4207746318b63a096386c5b186b2a06713d477390b920652d8e2bc8b630346355a8bbc9fd178227ea340c7970d020b928bac7b90dba1a4c0d28bb89983199466040e3a2ee038c00750cd8f721b748668692a2e713cc45c50cd834e2ee2842c1dd0d563e6c68d501794ae08e41f1499d93e626744d88fb9130d3da68ba87b90f7a3da437883a1136d403e1a891729f5313b48424f9b8c022ae4579813323292bce3008af29ec70a442274f5b8aaa00dc8668fa917253bee013852117253ac62d889dc83bb07744ff4e9d8e8e105c3f74e53884628e400746498cca1922708c133007536f61ce803b08aa394c22842f98266435a0eec2f903b9354639f87011aa135c682585dc9aa319948838cc18daa39e43494a858a3e166a0eec1dd13fd1da630088be86d30e84560887f1dda0ddc36e8dbc83bb01d40ee863506d2318c1bfc56122fd0da603a85790c6a18048438e1086030cbc47841dd8ed237ac180807503ba18d450f8369150a1da466086b11ae217c476d837f16dd33063b48f9a86031da4180916c950b39d446a8e9a8ed30da40ee80750af218d43008ab9210e3b2c2f380eb01ca1ac40b086510ee61dbc28787ef1d6e00ac1c781a119810da603a81dd06022a143538d3d11fe35446b885f106d21da250fc41f143d2a165428c629aa33a6c46a871b1d392a1603a86351d621a9c03a84df03ba0c046a8874521661fb43d08a849d6301d42bc86350c0238426a8c801150b35445428a0086d334f447f8ac106d22b045b78a009aa328244b989b50762403a400c7a1202d1da65048973100226d21b4cf6313ed077603a81dd0c6a18141b4879108550da63f487690f8d0776180807506d235443538d710be228040ee891310063c3a6b8c561186d3546631836980ea18d42bc86011572421c2f38e0f0b42435c09e813306d21fba68ec4250fd52fb631a8607177f05743284441884233840074301860201d431a844095fb1e847ad4911a2f61eea180c54b060122fe2bc85e921ae1682059c66b09ea02ca180cf9b06011b2e3ca80ed17da32fa180c6cb0d62015403a873f117e3bec015830111af18d43f443018f2218d42b083010ca122fe3e686cb80ea1ac439f86350ac21fa43c0878f122114ae3c982e68a07105c758445d883218fc3f7444d8afe22fa180c1070bd1052e030848480eb01d450141218242052a03ac075177e27ba0c6ca450c2229643e5407593fe14ac365818d177e170c68e86dd13fa25c449d83310f4e23fc48288fd119a235c4758aad00ea42b48e189fb0cee2a9c3b08ebd172a1f642818afd1a221174450813080eb35440c68d1d177e1aac365852b0c0a29144b8893b06621e9c47f88cd0dba16f44ea85790b921774574844d1ba20454087807508f6122c2f68d710cfa003c3648185187e0b0c18051bd9ba241ba84bd09712d5))) (q (ReplayFast.packedGroup 6 0x2f5a538c66506b229c47e1879315652d5e5bf816b047a29dc87085d5a2a2234400c8ebf1a0a328c5ab880913120ab42ea4ebf834a0d6475a81f903ea0a340e54b5787de0e844488913124210dc77687d904ea1b745ab4a7786b61eca48ac16b14ee1d7c48a8cdf925e16c44cc491596fe05ac53b875f122a337c4b58e898b6224aa66fc79f0ebe3ea475f81d694ef24545bf86e31d12267c4d9816b22f619947b789d512e2280c4c48cdf20ee075c189893b14ee08ac1b1808b10d62e9c167818500b61a3c062815b1a913a264cf89b3122a2dfc691ca0313f627f48e186e11efd2d3e32890eb0bd52456371816b1a4605ac5bf823d1ede267c4ea89b312e2280c4c4917b07d624542b38313045629dc49d882110d6022c32b82cf0f56016c3c88b4f1d113a5e5c989ac969f1ecc1b1801b0186056c0aa872301de1a340059159169e179a744c7910f1e17a42f787cd22b21c5c3464cdf87de337a545cbcf063a24aa11ec5610f561ecc329864b0f1e2fb40ad87cd151a1c8c11e878494e319940d28fc314e22a2c3cc870d206535a68fe8e790db130361ad88ba8dc71b8c5004bb98f6630345f64a77855a0c4c53b46e393aa1b8c5dc8d6902d634945d04d6982d635a43d98db794060d541af90a89ad31ecc3ce821b1d2e105c8c5855500752ee64f7899f0dc605ac5dc89fd13661d7c3788eed1232201c4c48f3b12ae35961b187b297731b8c0b589fd136624ec37883a10f76244c435880917022ee44c44cdf87420a9c48a4bb98f662c041a688c697030ab418e8b808dc71b8c4ea8bb91ee60d845d04bb997721e7c660c16b0f552ee64cf86e313aa0c440b589ef136626241f582ad0ace3304532893b06b60d8c6068f0f14062a045dc4cc1874221d44048ac1112a195c5fd8a811406426c3dd4c898b6224e2606c56120be192c05f8d2f099e119c8df4bed8ac2194c32581130f9a058401b80351e2a2f863c287830e0e1d525e7c313062e24c2093cdbb024e0de25c9c5b112612dfe0b58bf095bb20841154a77845620245bf49158652019446ace05045515fe15a85810afe3a246db8c0c8107012c084808291a31e7c58b47f986c61ec23afc79f1df11a0629086808dc705ac3d946818a321e122a7c3550f6511361e881170a5510ee4b786df12e507760ee894684531fe440d8d2c82d705ac21d8605171a1f1c123822907ba04443274229971a18146b48ab714f6146c1148b92887705ac3028b8d0f8e34b428a851b04523bea17ccadd14b60d546b483d31622400446a8b2f048a3ed422682e482ef1b7c644416b82d635c417c816b0c0217747cd8e0f00aa147c89891c682d705ac0bb8e111a4d0ea62d8893a82ef267c50083a912e20e9c0bb816b0f3a275417c89ef04361fa421d86a9138a120c2a78749170a27ea2a7c79d0fd209c4272d0af007510ee0bb816b04361e743f482710e5a280417c89fd13de1bc44cf83a912e20a9c4ea89571c9a26cc2b38e97007623ec3a489fa875305dc0b5879d1402267c17c89fd0752412c34e869f12ae086c3f4872d04e210ec4fd8f550dc2139429e903113660d546dc8bed108200ac3408f5b203211360268082887719943a4803b096633042268693033e2f3a1d4c16b07521aa462943a994020be44fe89ef0de205dc0b5879d133e255c3f48afb0e5a40c44d9417793aa05dc4b88a03133e0be40b5843b03ad05de17c8a011406267c4fe816b02ee27ec8e186e10752412c34f8be112ae40c457d89b2875305ac4cf82f913fa280c500817713f6470c37089d513de42b446886a906b2271453b848311ce247c5c28b670dc61d7c08183a90a9e344c3ec48d182d6267c17c89fd140628040bb89fb23861b843578957206226cc55288d082ef27540b581770bb716b4693417793aa05ac17c899f02ee262421d8a0113fa27bc37886af12ae3b8479989b282ef27540b5817708771aa48ad417794020be44fe816b02ee27bc378879f1406267c357895719be3b844d9907707423dfc13e8eed0e5a245448c85db11d6201c5f7843b0a9a359285cc315065a24b2858c3611f7600dc76650af826e3eea842d0f11421414e13681ca9d633ac44a14fd78a421caa7d4cca913bd3d6e0d3905b1f6a1a4a5f0c69d0f1e1e443c987a921921f342f3864b0a6e143c2b141778cca412c3cf8343056a2f84415858102ed30e611e823f05d523461aa8afb22c61e443c98c391082009415082e5047a114422c843302be055c04190d700162342798c9d90b5a2722770c35515f6458c3c78793187221041728237048a08f436a86d908a2116413884f31537055c01d44ff856a1e7c71d8a9b09fe0504883842e85f30be47704f0f92e2255c4cf89b320ee231c1938f309dc305ac710c6a318a538462d689d491db01f41ad88ec9c0716b44e94dbd8d461a9400d836102be03243298ecd028243fa6dbc171001d337e1a18cb1056a461c3cd8e4f0cd6012217cc5790c022ae432782f90b3932ee701899898a7456c4ea44e5806e009c30184e517252ee6856899f13f62ee45004be38e923e4240dc71d10352ee64f789d5138a26243738483055a476a5cdc31512ed2d8e30085e682d705ac4ff414b80ce052a2edc7950bb63ea447a4a31855a0e8477683eb1c41244638f819d0d250db60d3869283bb2e5c4b341a9834a46320b5c07503ba) (q (ReplayFast.packedGroup 6 0x435e3c2877b04ca0a627b6cf6d0dad3d8637389729bb70b0c6ed4a0f941225e44dd8a0f1382257a71dc2bd08363d82158d1c313de38ec4d990cf0561357e4fe89570dbe2e5a158c9ef238638ec8568a27123e27ec158892311d6248443588cf13fa1b7c0ee867919420a946af8484a19f0c4c18d89469c77258c4c5897f131a27044a4443b887625d25bac31316e9022608a808895b3262c4bf898d15b2252262ec2191c763aec36a8c5d09e609c43a950cd848a06c2851cbaf1f7d426e12383e6894b147c25250738d521eaa0c6c18d0fbd409e3328b9f203217b243bc8770fb1316662c87c49eeb13cc8914b8b9eea2e2a80cc0e51a912e2e7528b8a9ff70d8445d4f758e16432a365c0ed0f2a1b2c2f78f6d89da3ada53ec72b1fae29f2612c71518493bde0138ef69ebb1a3c348851f04123bde01287269993199415b819f23110f8615b83e101da33241be82df00b1394e01281a7151938be75b802b01ca0df256cc27d15b1379e1ad8d0c9717199438584ed23fa3cdc5cf9181171617bc07691c89a471a7c1ac8fc29a1b0adc75b8eb905ce069c03c802a9a0346b434a4c4d8d260154347412588820494626803a99ef2aec10e4c5d8f3e0af41834a7581ca0e6a40dc4230fd918fe40d8fe889431e742508a75216600ec31f8cfc887b201c21e47df8fbe1f1a220c441058a03b47174c4d81d630fc01a863f0102394a3fcc6a90ff1020627a808088831d2c10b84410cd62f8e27a86da96af1e7c15e83091eba0c3a56ec7db0fae0fa4514c72d19c123de15283f506262b72337c66b1ded17561528f6c8aff13d481344ff8d3a1eca17cc3690c6e18cc55282f906aa18d431184ff0076275450189ef140227f437891f3123e2b042d887bb12760e740af845904c6114a27fc3690c6e18cc552863506aa188c4ea803b1406159c27f90ad11ed13fe14787431f0211644208a2918b908a64cf83690c6a18cc31189710afe08a44d98a0314020fbc7ba8f770fb617c436e8927100e17544fe8d230cca02cc79b84ed1bfe06944ab84ff1e7626222eac22913660da431a8a030c4628047bb86dd0c6e18cc01d8697166629dc2ea45fb8ac21ecc7548ec88aff25c41b486350c4627544d98a030ace17ec50086050afe39bc4c490ad16ad17ee4ea89ef06d218d450185670c6e188c7ba8f770be217e42fd86dd0de21b9c37e880d13fa27ec88280b3001e2c0401e8d7311ed15fe30287cb1a5a29ec73783690c6e1e7c1a18d090afe19ba5abc2ad19ed2d563f68be30fd12d2e0d28a71169307e40fa82610395296e3328de691ef267c4c48d0d23e50be65a48b5505f10d2615183491edd049e1ac8c2e81333fec04c899f0c6a18cc31b812713aa456c50182c92032075c0bdc35f1899049e3c486350c66188c16481270c0a2e343e3839d048e304c1ee811111ee275450189b302f6075c490886b0b5224ec64b904091ef2d5c78290ac824f1e2431a86330c6e188c2e181270076280c4d98a01049641dc7ba8f770fb617e42fd891f158221fc6dd9093102a21746cc46c1966600ea04ccffb0c6a18cc31b862313aa267c5018567054e34045cc891f119605ec04c8a010c0a2d245aa8a5b16962e344f789fb13fa091c55b8b8917ae147c28d88f7138902664ea856705921b0404c83a88d83267c1d38a03054e2e644868d01123e27f479a86c10f7a162c6df87db0a1a1ccc68950338d4a359247bc6330caa447422587b30f5e1aa43c88fcb0bda12d400588f6a0633d443d550218f561ecc3cf8364a03302643518f578ac23234208c0171d910266692815f06c2402c352801b1d9a032c06480990076021c14784111ce52cce35185611665049e15389ad13be27741cf8f7507de3ddc6f6850d123e2b0443f81269cfb105c7ab466f8bda19bc73e500b86c237d2803c363185d400e3328701220d2d5e34b8b569ff70da44ff4eb58522068c75a4ff782aa193a7f2c6071a91320e2b08c828bcb0b0c2f243ab9c2e0eaa371c2a50dc51f163e28c4e9f630f447d84e759cea30547fc4a278fa6289a7e3c7a11f8d3b3e3178ece83fb1f4c0fe4fcb8c8e3fda6decdbd1a493bae2058eea86fb0adc1be4a1b8586286a6e5c2191fc91f163e28dca94a71b245294fb580523f2a7d8c0251f612a5615b8a94803b0b2400e42fd88160bf2510cea51441175e01485d69f5b16648ff4fa3828a43ea7cfc2c321453e6e3e290069e7f0a9c79f4ce7804a339a220c74b08813dfe38d84a89ee30a9c8894f5b85723fea799c63b20053c561a290729e1f19a47cf4efb8af23eb277cc5611ee133463368cd083c30dc40f04a8b886a2a2a488c6691221288e1648a229dd30ae48104ee18f3e402a75fc0391f4539fe2348e7e9d43091c7504eb586ba3ba2324c7010c9110ae01f820486d305ac1b486050855337e8568894998b26b449a8b8113052f5e28a872496af37dc5ab442b88561e443d54b7f859e44ec4334b5790361c4c68c4a6194e206940fc81f50516072a1b4c16b06d2153c5304aa9834a4342538c19f1d6929861b4816b15520da40b58d251d6205ac6928cdf02d634945f88fa91ede27544b8898912760e9c1fd86e2922b16c449646e380ca0c5c5304369940205ac48a88d1133e26cc0b586e3122a2dfc5ab8d230cca29c45018cc5131227f44ab82ad1e76223c4468369155a) (ReplayFast.packedGroup 6 0xe740c181b30f76244c404897113663a2c48a41dd8c6e468c3e68a68835b02841f48c53083a106c7708d09141e077401d8633035a05f60be8a02835b107420d803b057a1e7c1f4866f223a13cc0d687950b023a9417b91c9043243340c141dd98a634245078ee1002e028420d841d0f3e0fa434e88bb05ee07745008a03002e3e2c48f8ac105821ee42f8803b0c661554267864d0a7e43cc2f542c1853e1b84487429f9026275a0eec2bd0cca2c9433782c108e2199401d800f09e608640c1868b1d7505f685d91c302fa28020d6c79f223a13cc3ca8ea5150e317439686dd1402280c0bec7d9123e248c56088eb0f7626cc1d881dd12e9028605081478752275205ac98913aa24ec90986e312e10286050817d016a314c0a389d51312325c5008a032426159c24e8623035a0a7a24eca0124263efc8b589ef0de24674158c9b3076225c20d6c217147206b461d8393001e1e5c27a8ee7177a1b6c2f886dd0e5a30a20d6ca39042e06b430187cd1d42177c24e8a4b16ad06b651c8ee714f2003c53a866d19a633820a3c17d016a314c3ef818d192e188c50182b113a902860be80b518a6179450789d51312028435481c91402280c49d9213035a3e2c85d91c3124645ac4d988eb1dea0772050cc530bca283c0be80b515561d34050803b0c66155451c8b8d001e0b0c0a38395072643cc10691da828f42ec8568989073a40bc32685f1028e269450b85d512f5051e4c491c3028e484c78b414793760fd40a34b8d8aaa12bc24891b68143283c0504aab98a61794507846d007618cc2798a391556003c61d8c3f1ca23aea555c4f30c66314c507817d0cd63b9c89085f10c061f3412d91b305461e4c36e87b106223ac47d489891276484c55587b88bcb05f405a8c53144227544c48c970392280450192130ace06b414fd0ad2176470c7c58921124645ac41088eb054a07720d6c29f08da00ec3198a39035a0b0c61d82190cda29d40c141ad8aaa18cc00781ad095e19ac7738c81224217c43e6872d042209243ec86dd165905f605a8c5302fa34245078b8d1406470c5c690bb1dc217944f74b8d806a00e415e879f042e19bc1cd80ed1b662d5e6ed800e941f18143e583cd1fd2156c41b45e5941e26cc4fe89711c9a255a0becee1057a1e7c6848a21171a00ec31985551472027c5ab830f01ca43cc0e28c4702e205e41f3864d02fa12742f24a21a0921f7a05acc530d3a02d45109020972715543264b8d8c6e2e32510c0b50c7e314c34e8ee1144200d40518c07037a160416280ed00b2022487041bd9d2a00d401c8b93001e06f40cc8f9e9727170c246868d21ea1b743e68ae70e4e188c27d8fa91f7e280448f8ac10f761ee40818b93135a0ecc6d14b93972628ec7444c7592e248444fd4c07842e301c7528c75162a003a63ac66509ea123463a8fe5204d301e1618f0f19c128866298ee1016a18fc34e8d531aca00ec3198a391d2a288460381991dee44143488c47092e178c0154c07980e2882882cef7213528868a28a209acb18fc34e80a18c6e03ac0504d5388da00ec3198d5288db18dc88240b58c7e314c34e8d6508da02d401c91dd23ce002c16280ed21c22aec1cd83e7004e1f3427c9122a3cf3a548ff82c304260e4c1cd8a7501ca426c34751dd8072199410b91dd04de479c8ff8b15858a2c528f3d1e7187547fe8a28d38a3bb085c3328b13058a47728f3c2c314ea3e7a8eec2170cca338436d91431a7102d634e8f4f0c7e11b40e4803b1ad618cc3c787910f2628e48ee80b48c7f181431f51dd971600ec12d863309e642ac8908ea1147247226a9c4f32032181c8bb87cc816b3a5405a8d532396123424b868b23ba003a8e5c6911a7222dc8e54d538d1a1a3c24688b71aa502d68f386910d1a3bdc05a51e7891a125c759800f14ea1a3c8eec5e30e4d29d645b8a75016911b631b80eb220a055451c8c331d2a1f3424e846d21e9359634e8d64a3b71f3432851d383f609ca891c2130712448a8e5c2c30725471e82a89211f7d46b615b8bb30726039407683df1b1d467662087daa31b1e4c3c79189842e2c4a732ce6507353946072909a841309141044b4f969e181c7284bfd936225bc2b388f694d303ac53491d117fa17a42bf87950da9461e14c8235047e0e4a621cc43148d2b1e3c88eab0bd105461ac87b2828f27744bc86e31285028651c80a1028e054456387aaa303098c3c1517f850e44ca8bec361222145ee205803aa2ef19941088d490db145d66b686af0f5545464338ba68c7f18fc3e5513d9ada1aba52ad0f514aa1a3280ac361202944d65d089d49e7b0a9479e50199dce29a48e490190bd5177e3c9878f04b63aac75085df0db144c60d38208a24313d477387cd1d4246ca88ec2bd0cde376c00780ed147217bc2798e1ca22728045b589709b671e648e98db3069e3992091c123087143d634882450d192cd64d991c3166930ce0758c3323a1372e04080eb14d243d42f48fa30afe1e646e58398922b24544c15105810203ac51c8c3f001d020601a8037010130ce326850f17f92e360758035057a10745ab839b157628e41ca809b0f9a2b9c619800f0afe05e45fe8f0d004e0f9a3efc605171a1f7c7f4851b0c9543fe01380250e5543ee29087268f8b1f147a6428d851a07060e081f6a1d703948704f498cd23d22870d13d0731)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x309a092c79d04360abc09288d70e9242ca157c79d0c6a330211ecea1048a2c8a10dc79d0af2086c31e87e90a862d8a114c8c7133d086e2bc86010bba18d45fc85e6841310b470441eda0a227ea0f4c80916e907765d787d6839f26ec1fa8990837b33dc1cd41b1817e005a0c6c4830ef105f669284cf02f6005a076c2110e0e1b5205ac027192102861068398813326f469a8960810325bc152898680ab016431a83690436108c3ce87e9151235643ef80810f561ebc34e86a3216615543a4864b0ca61c84303805502c202fc264408180b218d41b484a100b218d41b480810f3a086c6ac91750c6a1fa421190b30a8614f45a7408986b62a4a040c0590c6a0da431a821b083e10843ce87e90f561a7c82581c9216614f432587cd01021e54752819d0bc502062a18f490bde03b474a81ec80b31e946298059013208a44b8835509fe0be202ccc5300b202246fa900b0d4615841aa8f570c663dcc8c5808081130164629817b01120adc64a83bd06aa0bf481284ff08b20b9c1ef815f01060e62044c05918a60224206840b007618cc2aa865302be051a044c05918a605ec3e28089016a1c840be86330c6e00ec0508793031a06b402a87a91dd63fac30185230caa464c7e541ad82f63494208418d8ab6191c7f5917f21d600aa0bec05918a605ec3e28089016a1c843a68a3922c63fac050878f0f262b1c1c980eb01ca31240158a1b16f2003c5c6803a816b01644ea8aa508da02d4319803b042e2c5405080a50f260e6c6259015075102860508058816b314c02c9163225a1e4c050c7af06c2051a044c05918a605ec34e8d250f56005c3c980810c6618dc764855b0c8e3fac22a839304be00ea040c69d0f561e4c3c7817b22c63fac56391cb0726039424688b700563dac6ff405998a6016435185610f661eac3cf8089010217ec53b863317d9022605a8637191d02060408c5300b21a8c3d587930f663a7c2b08089177218cc31b8ec901421a8c0f4803b0f061e141358d3321360e4a044c6a3047a18cc31b86c10e2e1c8c3e680e5178604441ca408198a6016435187ab0f3e15840448081177218dc05ace39230210c2040c6a3047a18dc040408998a6016435187ab0f6615842368081177218cc76480890143408405f8bc30c06176475540898d4607a401d87430f05020632487010d81016602c80a1016a02041f4808902fa280c4f791c31f1626cc49189fb11d6357a0bec059016a02040448c530c7e063477b817d1d6e1c9c898823b197d05f66298059014202d40408089031a1b7431f8a0314021a741f484fb0c06156c24b85150bd6131c76b8431094e06b401c8791096a179c22d862302f9063634e82b703ba1e3c3ca86691d2a303445d80ed07c20f140d390e11a0105f67c58921123e20244598ad9158246743dc8103037902260c6817d011206c475b872b004a2ddc10441b18c0613b48e88ed71c7210c45438269001e19ac36d4089856e0224336866b001e03b436586330c6e00ec71c82691eda43820bec6651716022438687cd1f2a085c36491d10861022688391a3011242f421887cd0b0215fc8e84081816a028402c817d235a0e741e48eb7078a26245008081140a24345568b35140502063018a0109da3b5c0d886dd1406484c04087bb0c4624345738aad001e28a43ec41b189da3b5c86580b3001d05f605a80a100b2314c34e863f02fa28040d8878f03ba0abc2ad849709a2005c0e78a02855f0adc75b8bdb0e4d0776347868d033e069c24b8e2e839f06c43c8878f0d3a379c01384fb0c06156c24b8a550d1a131c2f386dd094e331c311845b23861f5c48f8ac10f761ee408189211166202456c81bd93aa26cc4ab856707660abc2d58d45102106c634e82b7181a22ec0d680090b0203b455d83e0835b18fc15b8e950f363a940cf8f5c82fb2e2c5ce40b596020162050c05918a61aa40a84089a20e468c21887cd0c6e073a040d2132339016662980a107d201640408c97011205f430287cb0f8e28841e58fe9070614540d885ed0f2a4434752408998a602840d68081192e01640c6898913aa28045018567093a022405a8971136628ec1d8891310d62e9c4f7818f12ad02d636e91070cae2ff44d986f111ee25d2044c623140610c401b87531b9617c44b889b30b4e2faa040c1ad01420fa46298a0f1d62179415880b480b306b405083e918a618fc02c8a01140602047c5891f158231d2040c66507d202041388269220e1b6c36e870d1a9213d43e680e50baa0e748ce87bb0c46244c48c81cf10d6201c3c88ea5117644344b889b3062206140444081971619941f48431039200dc31b80eb01021d4c0ee86dd0e1a1f348ca9019203e3e8c3c887990d920e7445d81830f760c440c28913123221ac4038971136602265d38e15131a09f44a440598c7e314c34e81ad01420fa464b8eb1058217942ef85f10bd610c4051826905ee06f416280ed197e022402c45eb8c6e04dc61945e593be26f44c9897b128a0ec437145df9f16465c48f42c181420fa431f8c53192e3ac433282c104e209a488386db0dba1c346a484f50f9a039417b85e90c4617541ce919d1f5117567ce90e085ef00d401c8ea503324362160cb8b0cca02841f481ad0c7e314c64b8eb1086200dc31b80eb01021d4c0ee86dd0e1a1f348ca91d11f46407c3cc86c90332) (ReplayFast.packedGroup 6 0x10c2241c48312651f7e34585a28c173a0c2d143c98b36167428f8a1886fb0f243e5837d0fbe182c02a437d87921f243e5852106fa0adc0048c4918de00ac54a804b1f69312601281170dd11f7e1e487c90f9614841be82b71ce208ec60b802b0fbe045c0b986e895430f7c172437d856e0f243e487cb15422b2c38f810d231e067c1be49bf926616c44df4c3d8bf21bb43dc4c378312350444a4b05960a23522e8c5d10a021ee2619c32b045530b62b086a7099d2c1652c8b0490df0a9c2b780d7011e01741d2881710dd28761528a1c984f18547824c0f87ea0c4c152844e980f15bc47d4bfd8d46303a5f6ce330c2a091c3e34beb8ab632aa5edc6150b392ef6692854f1ba12bfe30a8d908ef31de40fc4a918286027c6568a90949b0464310488b9892222c0f748ef8c2630f2379c2b51f850ebe193827d031e0fd459482a511de248457f81b5119e21ac41083ad075e1bcc168865b14992ee67d98ce2975f005c2684b9d8f3e057c6de90b0971b16c44ea4b8b9d9200dc6728b798c96194c5bbc11302c10a1675081190cd61474234828500552dd62bd84930b423a843494b6f8b361f1c3e5851f156d2d8e0a180c896af228c64f4b4f8b62260a4d2c9a501be159a5a5c399072604f471c436787d20e4c0f0cd7703c20d9a5a4ccd913212cfe4c283f5135d159e2b38c2c964726ec2f989ac8f7f0e843df49959e7e265447c4b1795763d7c1ca44f98c6613e2161c615085907a659483f503d22482050c2c301412c568ef802a855f15f41574b058f961c4460a4ae7834e00aa530c18f0de2228a46ac7c90f8e0f2c60a44bd8b120aa437f86611129113e1d888d485ff12542d141c18f2e1e6423c406f80de30c2058c15918f901be03780b1056a070435490e883ef12bc26441c186ba01f47e7859f201e147476540b186ba02c4791807d1f9e054c2cf8ecb014a147417f40b186ba0054058911080eb037c03a40b180de0d7400a8153028631f403c80b1097a33a2058c141089e02c402484890ab61322058c141089e050c350800d0ab613245a6864c80df0d7400a806f006e026c0a98a611e4602c40068f5281630d74037815318fa01e404d8015006e3b245a481a10ab600aa037c35d00de057c63e406f86ba0054037807901622b9c02481f7099a12bc01d80a5051607020fbc04909122104015829103ed113e4208f6300550bfe15d900e83ef2bcc0fb844f05fe072a579c039006a0a2c0fb8b05089d2b9e05281f5832e06fc0fa46eb82be1baa56cc00b01491bae1ae8c7c8597233476f81890dd62b0432c8b6f16f605d416583b9112a20446a08da2958f06146b486570cf52b0e3e3851b0ca92aae29e85490ca5295603f8a5509322cfc584819f14d315ec2be800e94ab29545348d04954701fc1a18b17227e0b9c34481190b4529563c787931a4629d452a4a7986aa337253ac69d1f79295652a8d0494d3401c52ac01b149701fc1ad8fcd0195290e14c825f04c60e4a51cc7c90f8e28a630c8d2c944b161402a4a23876209f471e843694430ec41fa8b6b0456389c48c4a1d86520fd43a78a1b901208aa507ce330f8e045456548bf802a1a845a540df81be015445f4965863a250208fc1a70d1d03d608f80f51ba924564978f3d12c923de37686ef1021235e4a68339126122fe4ff80df1a3522ee3a386348fbf463c6c740699a4201a23e2c0db02ce0dea1d5ce1721820eaa3bcc17103951b8e06d837a846f08dc10e46cb935a3f044c146c1873a367a324c31f136118fe18f8a248c7b114422b8feb1082091c08883e48c6b1e8468e45fb85460a94187898888db09d48e940ef8f9611b43e340df81be03bc31a90868bd70a543be45e59fea1b6a2ecc455017611422bfc8ff1a7903be31a8ab901de012c2e440ef8afe18d455c80df1c36439c2bc860114863b9c077803b0c6a180455c81330c9d03be01a874b01de003c33685d888833a847e440ef806a110407745df944628744bb45d9804e009447a872b09ea47ba2eac6a11ffd15fe06f85790c0218d42f385dd17f213e62aa864a8943418409e87f086df067c75341258942267a074ca090cb227da071c25f1cf1037e31a81250af2180455c8a431dce179c27680e90e7e037c3f4878f06de15fc38080e286df03b411340e986de049431a86011dce2ae42bc84f902d617548ca80e90e1a067400745d58c6a2bcc27cc635024a18042bc8a431572110468b436f8af204943008a430c6a179c276856315722a8c31a85790c020dbc27c812486df049430085791486110401d40df9dce179c2f484ed01be31c41b7457f8af213e677391b5117d12460d38d56843f26cc500899f14622622092c635024a12442bc86010bce103c8ea859a824b04944ff821f092315e430085c91f5a166a10fc635043e15fc8478e36843f2ae407585790c02179c2ea855f0ab213e42488421043d17563008c368aff43b42bf85b3139226ac4b48bb71586473a2bfc63521ce38aa149c293034207e227fc01903e50676334819d0d1d131e565802b0f9e090c34743b386560eca250c971074e280224ec453061a115a236cc1d1c31116e90588fe885b342c3e5441199e2367a143c3bf050e113a1f0ca0713ea1b9c50943b38762367a1b4c2b7225e0f1411b839885f324ec17bc5b513890b063328fa4855f01c42cf421b8de2)) (q (ReplayFast.packedGroup 6 0x331618d82a5198935fe7a2841f19fa31dc31d86391d89296630f83cb14b2305c3e3473b805a00bc39d4cc5831e31ea65dc2a5031e2e648a84b87854a063c5c34c9f8a822a1a63dc22b076231ea642cc9f0d4a321264fc05504121c842a58c8580aa1ecc1b18359179f2f3c2e44c59832a07e2258d21309624672627cd9d0cf907560ea892d12c60ca44bf4c2592ce0fd44bd4bcf8bba18048de4b77804e307472d4a8b822a090c17183dc8413082402a4a619e9a313c207852118b10f363fc917480a30af420f8a1f0fd6152483087511f8e09ac419839b079a0144078426d84da0722510c2a512970c9c5104901864e28f41d88a61122521be83d844b149a4102425caab0a7a2dda255d0af09551d264478dee89bf075c49744ab9f76044c0b042778f5638043d741e38e921d2c01d41d595162f3c4b34059802212ac3d7401192022a9474f8901190a004468490de8023137c4f18c851296240468482ef184a016435281e313de255c49d89b3118e25c4008818f065a21b4438839f054e214c3c6886f03aa3d1c32e8d7d04ee212a642c0590d462712480c9011297321477f89d4920332144808fe313a924066428c2509be25c44c489d512021eb45018ac5184a016435281e312963dbc3118a81215a31d2642c0590d46456a2ddc5bb1275309626f8b618ade278a480c94b158a01641528b6112961a8c35281e315d242b440f8a67138a255c48089d4980332ec4ef4b619296016435181e313862b147014999847208fc62e494b92963f8c7b7805909be1a940f18971133e278c4d9822922be15bc1cf886710fa217c5cc83770cae42b40fd8f050e061b642f8903c9297388402c44df89be015248acb610c2a45745ed405980b21eaa45dc037006a1d521ebcd7f133222ec82241cb92960a9c4a3405987ae072c57a8c010f9604445fb8ff91d361c0c36e81e30f2216743cf8f6f215a1e7402c8567103e299c5e189c513de19e42d68fdc87af072c57a8c010f9604445e1903303961c0c6008e9b0f561e747fc8e691ede078c3e58bf7184a42b402c85670f1a21e44388af507ae0e7448a8ba1198930963c8859c933341344bece4d0fd924564be8915133130060e5871b0e06078c5a84bcd8fd605143f44b5d883211520bfc10d1d0a0e540bf821c813b0274007444992e20a946f841cb8f8e18643d5879f0f3a37dc3e387c90232078c0158d2d156e3fa411c8243047e07843c2877d190a1cb430285611ea2072c22484ff12421f843d6c62713c5146631389e089ff21ac1144449a06613fa0e5cc2503961d540068bcc83c71a5c3898b5d193e1e3c3d687c70f92046411f84490056147428c8c0103c6435a64fc7130d2e327a5aec7130d2e1e146e98b5d1a31374e34b8df6984b09bc130877c952327044b841139f76009c0898f888ee31a6461247298a42091463887230e51191615a84150f420c1c3228e4d0fde1d1476281c502ae05c422b90dd1e821dc430986508c8b1e8420a8abf056a0a3c74e8e7d1ba6114432381110c8a453c54887231a8a3b8a76bc8bb1cc13a9e147841708ad3a564ac86e712a936f62908ea11b793a2660a83d51f1939f614790709cc31e845a28dab1cf9120e24189349b9718543e84cfb8572398254cc5431cfd0f6e1ed8dca889b0f4c67d8a9918de1c442264e7d8c7200ea492c9250b990f6638f83d907b62b2c738cc150f8d1c7e3e487cb0e3e3052039c073001d393631c8e4c9cdb1e3c3c98d229cc30adc15d91431f55394633287011a553296229845904c60a6a226c11706aa11345598ca49c9b18ec01d4e438cca1a343478d69116e324e73f85430da902664de83b10dba1c046a48a1114762464403809907d230ec0858c3e858b19946ed8b251a720b1464940e38ef61df42ac8e7f01c61b5a71ec76f0caa04e43254dd79f42375a6f0cde10f71286601b8a18993325b44b3897b12c625ac31385f31f09291e64c89af148e261223fc7f708fe293a3a1c7030e862802717c2b707311d0e39f8a030e861d0401d8137028a1cb436e83e9185217c47304e2b8f2a389e36a85430db1145636a86db0a2a13da70fc3b11de12b6e1a28ada9c3314742cf441b8836390a70ac07b02321672704c35b00fa031a6ffc037007210ba514ce6f145238c26eac399072604f42184dcb983a1f2262ccfeb18b136f61ca8f6b021a00aa6d9cd650b3a362c8eb4d9f8432452a2eac57d0af6003c3ca84990ba9363e2db893e9aef38dc88b4d658ad640aa569c68f0d1a069c5694d5f80fe356630b859c9aaf30543258e6f0f8e146c3924d53969a190c2644d45848a06aa69ac1431d9934863c982e49a3b10341c94b1586a233744208b149a2f147c2d04d0593b617cc4f44d01956e114a0b7c881117a244c1bc83770b9a1f040b784650a0208946834c79933e26cc4c48b8112750c36229845718f20c32616c01518592dde5bb864a953b01f45ed40ff8312000473682cd01fe2a7245fc357117d09763eb825d0fb52b7e1ae8ade96171a845854cf78f3a33666d58e7d198300ec31c8f58997f2354565861b1fcd0a863c88a771d9601f4150856a995729d46b54c9f8f8e1a3428e8d18992325641a6898a990326bc70f895298eb1e34438822898bb1b5c52b878108ee156427b4c4b8f8e1b5436b86190cd613da54ac45d0fd615243f64a198072) (q (ReplayFast.packedGroup 6 0x21a24bec73507ee1f624bdc2ab00c20b424b0c42715fa25f223fcd7d0cf219dc0c4847e9263167403b807090df29a43cd47b18626286a226c0110899014606f805088230b24208477981be2e7a3aec32714451c263d281fc894304fc2504691857229522eac6151d31106e30a8a0e81cf0af420d40778af6362a007c077001d0386070800e810f039c007406d80da003a038c071001d0136026800e80af015c007404f809e003a025c04b001d014e029800e807b00f4007400b8016021a078c00b01e1002600480f0813f002404f40a5801202922ddc935126e39144a1457d92a617cc4a84563964626ba29dc84b0fd1137e2ea8d9085832bf4730429d80f6185c59c41e9802a28aa093cbff1a921c3438487010dba049c04c811304be0a744bc89eb13ba285c31385ad139a05ec72589bb132207a4758808b02b6311214ec69f05820d8c692875f02b60a7400a8a79139d0a767668035053a1de481642c1a26a05ec7258c99058229e465442c193be260c62189ac84bf026434f8bf082b33acc592411384be1c346a491e50132044c34f812717fe352438587090e021b744b08e4b02b1097e04c869f0f2230bc1af8e4b200e044c0938bff0e121b740acd0b5206205643138a4712d905667df891f158205642da8969147626aa0acc92b147624c2089c69f0baa0b0204cc09902b237bc3848a010cca1c043858d4917fe328c04c815909be097c08981270dba14ec313896d03ae266a29dcc0b18823f6226fc6170f3e0af45ef8caf0afa003c08384df0c9a158c29b853d150d137e10c82bd09be042c06e83930c8240ec64f44df987e2e742a08e1c820f04440838d9e84bf2a9404c41598e122804093897101322ffc38486dd0cca314c7a7869d13aa159c4f189571bee24ec76e8065065a244c456886b0b2611ec55286911366061470f41139946280a04ccca314061b745ff870902260264500869d0f5629d44f18e59123e2b0476e89d48133026465181270e1a35243858701140625840ae897103ae27544e2899f1fd632941b085ba8227056426f89ed07d20264651812717fe1c346a4870b0e121c0436e81131fd6057422a829b04be3a143d8411387d214ec0ae8455053600e42b181130caa188c2f88a01153e25ea29dca4d02221d7422b886f0caa14ec327475d853600e4820415989be006c1f480991a9205641b08453022a1d7226fc0990d3a349434e89ed07d2026465181270e0235ac7048c011ea216c426f4e098f26352438586651fd630ec1ca8d3901c245124f6c09913da1a7453a849905823fec00b847093db02646a4870b0e02258630b87b182ba38b204cc70917fe328c093870d1a921c0436e89ed0f62078470181cf1c1225844de8327013236ce5348db29c131c2465186dd17fe049c90987b1940226cc501897107621ec24f6c9fd1c1227b20e7c1cf142d38269098a029c0730944b149ed940229e464c89ed12c2264c4de89df0be6433c5114e019312255c4d98d5b133d206e40d803a96ab1e745aa4df98a8239fa6f7cf4f0d3a126400b84710581375e2f885a299471e7448e8427194533060ad88ec884f2bf42138cc0994720ac48e8cf70f3a2ffc6a4870b0e02199454a8ca302b635ac00d811311da393431d87e7022e09a436d80c315b213da651c12719ee1e746fc41278e1a352409386870f320ae40448ca31b67185c6d94ca397e21a7489a4bb9994624c44a6832112fd2cb613e8bb890571e7448e842308423302343c1271a921c2c380882b0d3a1a1c8c788ed0222043c1754a55833e060a48ec79d19fa1fac3a58e4c90572fc409347df99ca3b221a1c91d195e003a093c127056e1f7c1a1882b11a11f7e52a81270e162ffc6a487090dba1f7c551ca0314f328044c489b313aa41f43d68f848fbf01fc30b87df225d29563328127056e348c3858eb71a921c041aa8c9522e2292a093cd490e16049c03f8a5514f20d54420879905da1a2c5844a9f965a47ca52ac1271bae2ffc6a4870914aa0ad45514a5583c2295403f86dd0c2e168c6af8a010d163fb41ce87b18f5a4672093cdd70e122ffc38086dd1c060ad454f81270d3e37ba093c1271c021ec254fc70b10820d546eb870d1a921c0454f869f0d0e0bb40878ca49c07375c3848bff0e021b743328d231c0220ac3d84e0186aa0d0c6f7ca011bde37de83e89d49bdf1ee448c89b3100e27f44cf89891e76255a6ebc79317fe352438587090e021b746f788e30f2645c47368dd71082292e22c8a4b08a537be3848bff0dba0d546ebca031402267c3d68f77136525ee4d489df128a25844bd832d00ca3cfa5ffcd49010a2ffc70d91b91aed1f363e68dd697ff0214874458194e201cc17344df89be24aa042c70d0f9a021400485811b660152042cd49010a015403f85c8810b02142bc8054810b352402a91b90b923524087870d0f9a42ac3858701010a36448204995a3e62ffc0f081d51242265440491a8973b30fc81d8a8696c7057c3264b378f420c1c1308e609497098c81248ed8c9e195431c85628577006c157c36102be45f45b18b9c826b01f41ad801b14962ec47048135055e029447682bb0936350c59b82e8855f38241ad8bb1026a0abc0524daf80fa36ba6e9ce0f12123a0c369444d889a4002590c3bd16420bf481284589b3b1a7469240d581aa294250dca1b1d15) (ReplayFast.packedGroup 6 0x2e6448687c1140101361c9839b078203c400480571125002e0b7879d00162d543d78af10fda462c2aa8f54801705bc67e8271097e1e743e98bf10f5e2bc44e7821b0e22132429d8a4708520d9409b8ff70ca6186c30a84c5134a030c0058f25009a013c3cd86571ede31d229dc79d1eaa418422e8d090a75132667e816f04e2086c38889cf0f3a2bc43d789ef01be1f4c415841f084623546338f55215a0d9454486dd134a1554555864b017e305430c84c920223b6423d879b054620c210dc79d15e21ebc67e816f13de086c41590b3084642b42aa8aab0a8e192c5bc80bf0be227f4264847b16ce280210dc79d0f5e0c444e78af102de33f4138872d13de251c5238429026e194c2a68a0110d22cbc4fe8c0b0435251e4cf8f5515622c0422e44bf82de1e7425f87ed04e2467a25fc16f0f3a00dc2aa8aab16f202dc3d7416f897e05bc04482f89233037c2b38a1b0ade27aa25fc79d193205bc57d8b010f5e0d64578808913de0c4443484bf125a264450d8b4e897f1e7464c816f15f62c043d7835915e202244f7831110d2267c06f82ad13c631e4500856f10ea28a466f42d78c8612fc2d1859b05ae1e54440c18314d121a64cf915f13660f344fe84258de23bb21e6c3a112262464404880713fa10dc13e8949170624a20b7c425138a2fc43ce816f0d4a0f343b9c5b5127505be06f89e30ade320c4c4879d1932267c4b8886913660e7c8af89ef084a1ebc5f88c9f0d5e0d944ab84ff002232ec4408a010cae42b48498a8103f6188c36a816f0ee631c42f88c9c90d3037c2128c83131225c45f8879d0f5e27bc1af86af12ae00445498a01123a0c548568b61170d10963ce8bf1193e32644cf87d30d46273c2128c771c8e2f3401d841710d242b40778615134a2e6443388c690d31e743d789cf1906109463b8bcd1c8e00ec20b836504d22fc44f780df0fa638c443486dd148a3a840ad81150caa12fc26285a30186269456c8b530db6195c4ab8971170e2622212c9cf17e21a8c3ce87af062232644cf89ef195224743f48e4d13fa10944ab8cf7140224044d9442592f2251c378842499531e7464c8ca3939e2fc4351879d0f5e0c444cf89ef156325c44fe89fb14022ac44ab4c9f8f3a32646418f6e99331fac3f484211c99320e3ce8e47179a18d401d4a93882e106401d8e4d0ab2462c5494c7f9c92473a4b1c79d083e35fc50f87eb069e18ec726863904d6258a633c6151c66286c3ce87af0586312e7f485a301762b0a388c37d0f3a2bec5808a951472004472687e91aae1c443a84c45940227f43da89fb1bee2f024b1c2bd1cca3f1a190d0b912560c844b14b2d9c8a2792212c975082e10944b38b2d12c5310e02a896b1dba25b2620c1d712cd23964728e80818f00540fa85611906134423390c32142031a5a4c2a903250fe62a3875482470fe40914b1f8682350a505c0270abe147441b455d852e15722ecc56b1d3115762b08f928aaf17dc63343e1a29e1d1c2b086b10ef90cce6028e4d0fd10c6e131803a862b27bc37389fa83870c44199831b03860c542ec83e11d2a0c8c5a482b50b6616bc2ab855d1a8601f41e78841092a15ac2d145d9862a0c6c19990bb2016006c55282af165d0c560e18e9518960cbc1f08311062a2c7a2aec9d70dce274a2abc9c70dce270a0e1c31112be070c4bc8315065e31120e1c95f06360ccc85d81c316920c8c1f0900b026a455a0e1d0bb06220ccc18d8d0907c21b7462085570386026c01d826182be39f20e1d039060a070c01a81c502e236bc76d41c3a0720c1415a8ec50076070c13088df0bb21e042ae88408aaf42ec620855706660c6c68483e1056a1b7462184a914163b6c3098c8a988715248724c41866634244e685b307c10c6e199831b12be31044dd431b86223a5462189b1066a0c6c622c3e1163f2c7c5a44c439d2a0ccc37389b518830cd418d83e11a122d22199cc451d2a310419991a518862d246228c411d2a0ce455283e098973d844b74c4598862d244af8943065a0ce44bc8b0107c1310e621895f0642250a621ce950642310649e86e7127130f6420845308a2057414a802a973f39343f7413b973e04ec0044b9f9f2e04ec0784b9d80aa1e745018a011bee470c3d68bac971b28043c7879117be25c436e8127173a1eb42588b9f0e563f5c28f851b177e2e34645893a977f1e442cd4b9f8f5a37c43c7879117be1e4c012824704763dac1cc8d1d07d241fc07880090fb6012c4909015101231fc49d4b9d824e28046f887930f2201542ee85c90c02147c02d90ab0e56303c123823b1366096c68e917a96bb055c5ae4b6f99d2453c7264b398a3a127a097c319054a04ba591c62d1e252b8e0af8ade8ceb19d46c14a9f8d1e2b4c0d3819f1b652a0e0a0809e94f332c40074a558c5e2b8a523c79f084e2472515c6f3035229c4511c667001d286e3ce80588c3f187c8028e6e8577323480582bb19fd283e30a879116dd27b63ce913d17e1273e3ce90729337057c1a384569333044447649618f422582434ce3101be1f1c738861b0472312c7d7878f1c8d1c0e06f87030e7e3c1430d8c150c3226647184533822a2912128c53304a2206239cc2970ac21a9c62a87850e061c4c38d8af516a22efc0ae85491aba2a0c22a43d78f420f5a1ddcefd187a20341dd87390fb10eb637a83ad0322)))) (q (q (ReplayFast.packedGroup 6 0x1ecc2b084bf1786192c05f815502b633945fe803b08ce2ccc39184a2897f120c05e86a30f6612241a78a770ac200440058af100aa1e3c3c98a4d0c4200940ad90d70ca612fc38084c5206e2aac3aa44bf804a435c2518d33097e00346668039190e28648c344bf8c46190401a8c73206e280c39684aa89073be42b086a30f66122469780bf0ca615143118655017a0d3c53b800b15e2015466384730f263d44320800d006a051409f8d39206e1cb43aa84ab09061c1475544ab83c213fc39b40bd89121a8c3d9856115e21e44255859f017a34ba255caf10f221e3c35184890f661584005848b092a12ac5fe80bd017e17248118653097e131601c80350c8112fe81b8aab09ee2f843aa876d046a1b62255cbe90072151c81b44898ac21a8c242c0171715120e2b08b33230e1e12044c4850b0a120c2448d9d13fa12142c28f4f00aa0222244c05513d512162428cab13b9121634e8d25140632ac24241d187ea07448e7448593fa0f6c7a7898313ae26b437083f50fb2247c5608a3b18862e746064483940627f424184850be62f044868aad1cc51216501858507b6170c7a7869d1a4a073c3ec891f15823112241c9fd1e9e1a745048d250be6017a216c615141e2efc21680ee885718545df8e331472147c69642c38f5e18541618e3318960162214c56f062e0a9476943dba3860f560058a0286931e7c15e866f06910dce4d98989242633121a4c5790f3e2f7c6ee9165214a039c2f68d4b00763e8c5f342e785ce43842f485ed0a8200ea173c0eb14d50b761db8e1310c50b5e2d989c884cb1e642cd421b882a0d1c0af899b08a608fc14d8da70c69080e1e98a4b05c908061a9890a83cf16cc4d541cb82de069c1b9859f05ce124c809416f85d205bc176418d80d6000421541818e6618ac57b416f8f2e2dd480941618cd2288a0a5ce4d1035033e48089568113280c6fb805fa426470c52e8c28809b47a450140139f7e2484404921305e5002e00580131a121e7458189fd165e1ebc1b08bf10d3a1a7c0268089133e017c4e2895722be25c463f8a01019e384202fc0130f3a017a067ce7b1f3638ca044c0130f3a1ebc1b089b30f3a3264396800b197e0134581801313fa2cbc5f8869f12ae28048288970809b01344fd40678bee2042026c00b002634243ce87af06c22fc434e8b031056247412f8665152a441c026401380162fc434e82f88017004c044800b05f1013672684e4802705bc5f8801319fa09c402687450ede323c01d404d8f3a1ebc5f8800b02de27b4357835f095600dc42540138f3a1ebc5f8800b02de18ec72687e70e961d1c137826b13da1abc1a6835f0146013403391850f3a1ebc5f8800b0d5e0d344f690ad13de05848a48013133e0604067814a830316c424141618f3a1ebc5f8800b0d5e079c4f690ad13de286c85d814b08f6166c3ca87991101052e2fd883080cf037c2b285670b3a166c7cc907511d90136005816f1c9a1d1c4f6863b0f3a1ebc5f886af069a028c0f3874b215a09ac132826f0fce0c444f785f1009a42ec39090b500ce15ac124839d0f82244c467886b0cee25c423d85fb104237f41674067a15a4524798818d16cd01360b7874b04d61d1c00589ef01be1ed450d861b182a2464009899f079606041c980f11d65004e8a490ad06e23dbc8e2881f14ce26fc5c488128017004c4b880670f3a1ebc18889cf009a05bc0058e4d0e9642b43a386390c7627bc0448b011d5221a448c8a01143628e41ed816102961f2c60a81cb1b9a1104151889510ea31e20a5cd2d1d422b0a033c79d0f5e01340b7800b1c9a09ac3f386390c76037c033814b01123aa415b839307363adc1e3902f01e2156c32a81cb896a354a0a5c01312e1019e009804d02de002c726826b04de1f9c4b8879d0f5e2fc404482b707260f1416e83c70ad60b5c41b401381be2d8406f89e300ce05bc0058e4d0e961d1c4f78013133e27f415388fb13f5004e03381cb11b20b243ce87af0622273c026816f001639343a590ad0e8e12dc39689ef12c60d9405389fd0026033e36e88d52175004e0c78b870cf225fc4c588d304fa23ec75e885503b20aac15484dd1016004a033c1cb11b222f40a589ef0592273c026816f001639343a590ad0e8e092c311872d01be25344a9895912b615bc8e78ebd0d861b7c4af84db09ba135c100837112c6319c4a482a5103e209440282a50ade0b240c4819104063f7442e8815000e00cc03380cf0126205a100c99f01de17c410041cb93de0b243ce87af0622273c0b7800b1c9a1d2c856874701be086c0c789530ade023c41089630395052e3ce87af0622273c0b7800b1c9a1d2c856874713de037c489821b031e254c2b7814a843721ac46786790dba42ec46a87c91c7e267a0a5c90d122627bc4e7816f001639343a590ad0e8e44ec0478963133d023e4678821155e0a944c5404d82f61e7457d816f001639343a590ad04de1f9c4f780df0f5e36e4188804d0f6a298450d8919133e0d245cc89d510ce25c46b0808f0dba1f241ea8e70811f207c5338825106219e40a5818f090a254c49480d7011e205a026c16f001639343ce87af1b7205ec57d874b04d609943a387e70c76037c3e990bb0e42328c856804d0f320a8c75991ab0436009c0ae9132843703c478d8f1f072e156c244839d089619542cf85f1134a) (ReplayFast.packedGroup 6 0x132401f881510222034423885d105a20d44fe8a3d0a8a2fcc194806b1b82161c06d802d1b3222522a2c16703262dac07c83ef05920dc40e690f1239e34a404b888d005a1cd455680db0b8a1f72264c2cf05a60c9c0b389fd102a28f4264453f80b60b4c0c28c4d0d2a19947d6453b95f236a2010c6730041147624c859f0b461e542f887c30d2513fe6eb8b6a89fb0a3c0af90fd08ae3a8481f44e580520094310447988f245e226ec60100a9136e15a90da89af102c8fe84ed225913264238192898b18040758cf8895701c42cf44a3801a19b4047448984861dda240c3f51cb111363eb84bf0fb102260098a0300aa275422689fd01121f5c48f8ac109022802044c9d50e5e28042b3907d13c627bc37880890561113650180550f59020e0098a0306aa2a9457d8055089a020c4ea899f0f5a262450189fd140232dc48f8ac1090327bc158c6f120fa1ee2044cde1121a217c039c5cf0de21ee44868aad122622b43eb87db04ba1ccc0948a35114201cc27e848109c101ce5b38593007e35f2009c01300e602240a3407380aa0a7c24486650d3a0d5453880990d1e1a340d38497091a33ec420807300550a7e251829f0026280c25591c300aa3ac4158897512d625b46f189731cc62cac76e42b1898a27644f382b1136d131674b89d5098a243455685b11d0224da262c3b1239e2cb2255c055053e122634e81270cca122214fc0550026128c75884a30d3a23444878a030956470c25b829f097e1f6448f8923158223ac313895313ca18bc37089af04fa23243b144bf8c4e2cfa14fc4ab1406128c34e88d1144e247c5608e97053e12fc2be892311d6470c3708b96897f27942f989d6853f243c5e0829e89571a7446884aa896b156c24b84d08957199404c869d0d1e1a340d3819f096a125c015848d143212ac75b80e1176512ae25180130cca026434e868f0d1a069c0cf84b5002e12ac36a85470a7a133a25ac0551cfe3cda255c99f03f635e47d38f0d140226cc4fe83a112ae09f446289888947004c34e80890cca128c04c80550d1e1a3424b848d1bce023c6b48e79007239fa251c0130112199434e809900aa1226347868d116e125c246808e890b324c36c40138d3a2d6400944839d661e6a1b3c07d039501ce039913885fb01c42ce405f8f3e2f7c15e8caf14d208640478e2b00bd020e57d879306aa325417e83bd16420f7c89c8e2f1a3a057c0418e8d0076180427c434f827a002216fc2b70686086452b8d9e811f1b5436c854309ed017e05a81b0809b02f44cf800b0099004e05e808f0f56004c46a8a390911004e3d5879f0f261e443c7808f00be15542ad87b3017a002c00980550bba17244c4848b00b6280c4d98a0105be0b86607897085bf357c16f82e1001e00ac05f8d631f5a178c1368c46817f334c3a940138016280c05e89fd017a1eac3cf878f011e017c2aa87b300261cb48e18a0113663b1c36989e31312484c4ab8e7f1cb213347148ea912e1004e3d5879f00be153400989af12a62cfc13e8bd08027017c2a680131376257c13e80be80271eac3cf87910f1e023c02f85550ab61ecc188834f12e20d6c754801306b6051a009c0bd1956357c4c4893b0056189c740856f0122248400988b3055a16ac4cf84a7099a11ec73f91b3146d0d3e3d5879f069e32ac4c489b31d0238a40678954869f3a044d9891f15820ec41a78e451c52260a158c3b10be60ac21a7c57d0563189c0ee40bf91ca1d92047c0bd017e1ecc1a78a7700be156c00587ab1ea2120c04782b1171a454a047c793001608248548b051fd242b4392842d12e208ec2b383671f1627bc04789208907002c05e809901120f364b88cbf209d02fe36e805f0ab61ecc18880bd001602fc3d590210f1e1e4c3cf8ff1047a32ac02a8aa2847b1b74390872b004a091411d824705d60d9c11e8393169637541cc910d117200d40258a5301e108f64cf8a0113660f3477641b19c3a0e4a05fcea1002e017c2aa855b0f660c4405e87ab20421e3c3c9879f017e133425a846f036243d404c871f21f506c60068ea10be21b740058c491a8a00ac175823b1b9a0d9c30a872111722d2c4cf8a0113660f343df40bf8f263a842ad800b036202fc3a686871c62128c11e8fd683633a84006848d091631246a28dcd05d502fe05f842b07b22d3205fc5550ab602fc655809900aa3bdc31040bf8f1e1c847eb91bf09ee22e202fc485017a27f43d9834f14ee017c0d885f1001602fc50082b1024e26244b88a031366033c1fa875d12a90ac60448720836306c43d940bf8f6602fc0d8c64b0caa06c43ef40bf80161ecc53b87ab1ea21e4c05e834f00be3a8460a86050c3631bc38f823b07b60ac46ea8039006a3b2432080bf0ca50ac63d684aa80bf1ecc05e82b10906192c32985f10362134426784670f563b243c7853f0a8e27f402f86151a322d3202fc79f00be2802241c7b30fbe005c75480bf0caa403405e84830f562354244d0a91ea1120e05e85f113fa2804241854115561eac02fc78f1ea21b4c02f4483940217c431187ab0f1e1e4c7a88fbf123e2b0469f87bd00be0e747568c7300750ac63d9800b0906134400b8ea9201a02fc32a86530be218643118a0114060ac48514483804e1ecc28e90750c9620dc05f87de817b1a8c2b08483017a00a428f90d6817b120c05e84890d46)) (q (ReplayFast.packedGroup 6 0x2ac2b1843f18be095401f83ed01b639146f280a721f10fb601683ed090b025c849443f93ce39144ec40ab95f22b0406f8169051614d42fe83a70f7a318479a850d152e08bc01188dd102216146d180ab136e07fc24286fe81572b041d3816905161ef457c80df0a6a17f463082a71e6a143454b822f0b0a368c40a885d108e1ff441782cf00b6061443f8c5f0de2063412a85c7112a16fc05580210c7a10fc3d34255874e0a9c1bc8f7104aa025a31ec9b10a3a26aa2fec3a70f7a3cd436e87b505920cac67889b70ac6317c37889b51362199458581e68a6b17f456083a702d21ed40ea828b0f7a3cd428680df13d217dc5068dbf1372341437889f505920dc45f28665102a21743fe882f239e391443f8af9054e0b3c537818d093214d22fec1d5051626e456083a702d21ef406f89e90bee3cd42868a0d1b7e205442e87fd105e473c722887f15f20a9c7118329031a0b4c31e84bd85fa2252186ce4d0c9d0a2e323816915820e9c186828b13fa2be45608dbf074e1ef479a850d18c2008c46184bd0b5e17f225ecac11b7e0e9c3de8f350a1a2be41538c61102a21743fe882f059e21fc72285b703190a2e188832f0662255c3de84bd1c9a105c145845702be24f457e91f8897b17c45a28b6923f10c360b48ac1074e1ed4164837118be12f4188832f06320cc44ad898d127e10540af899b061a114c78a82911e660f94726803b173e14ee08c84c98a7a194225ec0df02d20e9c5608c5f13ce2be454b81ff95820e9c79a87bd0bee132447b416981be2be456083a7054e1d5c79a87bd0dba14340b481ff0d6a1bbc18a86470d0e2a5c1678c6111ee008c46e853b097a0a9c26489d10b0e01847038894897b1bbc28684bd0992161c4e8453b95823cd436e816903fe1ad418a86470d0e3fcc29d468786220cbc4ab82970d362b5c3be87470076106472f453b95820e9c3de85f10a751326286887f074e0a9c264857d1129191e0ea89fe85bb3a9c726416983aa27fc4d9864715820e9c3de8f350a1a1d5c43f8af9054e0cac5198895059e318416e8e8f02d22044748865f0d720dec01f87fa8993198437784c88c8f037c323856f135d191e56083a70f7a3cd428680df03aa21fc57c82a70c8e34141958a33059e318411785871b4615f440846478b0a18f606f81d50c7a2b041d387bd1e6a143457c832b14663184117856f1b4518f62b789e88c6b114483d863c8a63274c2f989e087c31fbc7c88ad70ab20a54223856b0ca1095e3f58f8f0fd107fe06f81d510fe2be456083a7054e07fc12b831513ca27c429887c1152e17d42fb8191102215f466f425783aa21fc39f8635173e095c8a7828f0ac20f84321c35d1aed18d61f48417212639340fd8eaf0fd1095e39f8fd3173e3e0475341ff83aa2be41d382c904ae06145f981ff0a63281c298833102be24f2302c6650e7e1b52298ca07065e0c641988957131624f420a8ade84af095c20c84170076393456b85590a33111c329425784ae3a743f7874500761464347878f0fd914660ab853084af1f4c57c83a7054e18e47268747229e0a3c2b086430c8e115c18882cf00b6146434985a30cae095a28cc0df03aa21fc1d382a71cfe14648768a0683ff199439f86d5116e035634d8ec081a321fc8498b1d03fe034406a45fb8a82171673f8692899321fc69d86b9099115f62e38d4102ce3dc228cc6d70da607ec3c78ba506ed1326683837a890b2be41d382a7065628cc7478c3685fb08bc81a802084af269444a425383f605e45ea837683ab0f5457c8ac1074e0a9c2be8257059e016c0ea87911b5907560ea82fd04a60b2456491e885fb075412982fd0f5e0d7c0eb42fd8afa2be41d382a704ae0b3c02d85c903aa2a9443f8ac10f1e1e442ce859f131217c41fd87c121261b7418a81fb0909095e0ea857d154a094c43f8ac1074e0b2418887b30f5e1e3c12b898907f6424c4fe81fb12063cd450285f10dba1b6436a8bbf0a962a6212bc3110f5e1ecc5528cab0d3e006c157832083ab094c2be84c915f22b041d382c9136e3cd43de8c5f0de21b742f889b5136201dc33282570622075c34f8c2f1c961a3c3c881d503320bf212bc2c9152e0614347869f1881094e26489b30afa21fc57c83a7054e0b245528c8d05760c8454b82cf030a016c2e4895711e214644f08257193630841fd82532125146634b8b030f1e1e446ac8a8c84af34ec4f78e5113f5094e57c8aa5191a0aec19082cf007e03dc0c3805b030a2b046c687fb0bea216c3e086dd0dda025c129825705e2202449087e10b96225432b8d2b0b921462190c2c90642252418b89288b5300b406d457d80aa278c4ea8ac1074e3912264c4c90afa19c42d489d5054e2b045b58a3b10fe0fbc264857d0ce216a458e80f90a1a36ec2e285c31b4517165608b6b14761b7443f83ef212607ec264857d0ce20c542f884350bf617143c787910daa1b643a08e7f0b3517ee3388af90592231a2e2cbb5099116a621a8af915820e9c15385850b52391402a8af915820e9c3da8c81206616ea2becac116d61ed42be858500aa37da2becac1147613243ab82a710fe0fbc6dd8b6b0a1a2c7407c881511b61bfc84986b90046230c2a2cac116d621fc1f78b1d01f228ec28682a7112a171c2fe44c995822dac43f83ef163a03e451d850d21260a9c6dd8af9074e) (q (ReplayFast.packedGroup 6 0x27417e889512ae2b7c1f49093163a059c2e380659a8e368a00ecac11e6a0e9c3de850d00820084153801d00ce01942c2858b05fa438c44a40658042279c0ea837115823cd41d387bd0a1a010411786dd10fe2be415389d91b4603e47b88167000e27cc03a80638a7e1722003c22f10fe2b045bd8673040a225442e85730ae2001a030c02103aa0184506893f003a0632030c04103aa0e9c153825300c225045608185031e27d457c8df313b60cb4167805b0a3a35da030c1d504a6250411280d10f6a0b241b8895d00c2263c18b806280c30d14030406384a607544a08af9074e0a9c1678065074a018c11280d1008221fc560898f18420fec8498167044604743e081f31022368c42287fb0b8e064c32d889483e72b041d382a703aa0104068822504a62be44a08063074a0b3c03289db10fe263c61083fb2126059c111811d0f8217c402d85f51b2627a208ec95d052e061436e8ec10aba00640f98ec5023a095437d86ed13ea35ec50342558ffa204417e883b0ff622542ba80da84a708940688af915820e9c3da83710f7a027412980af98c202ba129c2c9062247e40308956815f0a9c0208ac1074e1ef479a850d05fa22541178af9059e161c0338da2813b01045608f35045e0e9c3de850d004221fc57c82a706021c241978b1d059e3184748809d0b0e02ba112c04100422be456083a7054e191c79a87bd0a1a08bc11283010e120cbc63087a71d22200c22f422583aa06340338075126d019e0208ac11e6a08bc1d387bd0a1a05a4033418d80822b0479a822f074e1ef42868af9054e0cc42de80631b4605a440840d18ab2063411281d50a4a00dc020802115820e9c79a87bd0dba1434117807513d217dc68980d1140e3a447ed818f0f020a5c4ae42258a4a010401081d515820e9c79a87bd0a1a08bc03a82530b0a089449b81ff0bee3a44408818f02d108960208ac11e6a08bc1d387bd0a1a2be4153833100c61e9c1128da284a701045608f35045e0e9c3de850d15f21ed415385bb066216f403187a713a208966898db4831b156456083a71e6a1ef436e85f10ef6152432540e394d2408a066c00d0c1502be2e38da280c30a5c81c84570c6a055c2ae803b00320a32020caf9054e0e9c1698bf3004221fc5608f350f7a143408080af0ce2010403087fd1d2220ec41786470662225435c837706f604a401f825501b502765608f3503aa21fc153889503fa1ae4849406195f20a9c1d382d315821ef42c6806080d70cbc4ab83190139018657c82a7074e0b4c43f8ac11e6a08941bd803f019a36ec09483e90dde010405787bd02021b74129805b17e60c44323832f14660c64198889512ae01ac32b8829106a036c2e18061013b25fc57191f880c3018449a89ad052e266a030c69b06e20184347868d0332124c6ba91792142027449e8fdb01c5010657c82a7074e0b4c56087bd020217c479a805b17e6075443f8587008206341128dbb06f604a42e380db107220b403583311b2a27a20c6c0410b0e159408085f10a1a016c3fe882f00d60cc42ce89da815f2be415383a705a62b043de810117e606342c38041051602bc035428b95820e9c3de8f350a1a02ac43f82a7105220bc41a87fd0d7e08946dd89f906f60ffc2e380da831b2be415383a705a62b043de81011e6a14345f981d5112a0634198805d13ea35cc88a418d854e2b0479a83150d6a2be41d382d3031a27ba12ace4500d5063656083a70f7a040479a850d10fe0a9c35f85890ffa205441d882f10ba063410285f307d9094e01083a715f22fcc0ea8a0d066224fc51989b7054e0b4c05583710592421402d831102be31f416b40618f2a1e443cc8a690332094c853402190fe2be456083a7054e3cd43de8c5f1b7e14340308585051617dc0108bf305a61ff440a882f10ba02bc0c64021851621fc56083a701561d5c62f8dbf0f7a3cd428685f7102a217412a85c7108e0a9c44a8021003a280a145c0610b0a2b041d387bd1e6a14346df8af905160ff419791f687fb0a2c21f8ac11e6a1bc41d387bd1b7e317c43f857c87571994626428b86e22b040ea8f350dba1bc41d387bd0be201842c28af9054e27a44fa80750a7e3652030cac103aa14d4055875713b60eac42b88350b16285414583a70f7a3cd443f8af9054e007425e82d30b0e01841f6889507fa0de229ac28b158202ac3ab8f350de236fc1d38c5f0f7a21fc21f853513be00742bec4bd01f23dc412a81671c82216a25ecac11e6a1bc41d387bd0a1a36fc62f887f054e1ff440a82fd1076211c42e88950326095402284bc8a6b10fc5608f350de20e9c3de850d1b7e317c43f8af9054e162c1d58815106a215c423825507da0b3c1978193000212f60b38e0c87db2b042c583a70f7a3cd443f82a70b0e018444a80db02520fb221fcac1074e02ac3de8f350a1a36fc62f887f15f20a9c5f982d3066204043fe8815107620bc42e818d0b0e018444a83ed14060ff61fe83ff1b321b8a1f6d093163a16a46cc428b95820e9c0ea80ab0eae1ef479a850d1b7e317c43f8af9054e170c72285f71a0a277c3fe8815102220bc42e801d02d22fcc1698331031905a656083a70f7a17dc79a850d10fe0a9c2be84bc8157075443f8af915820e9c3da82a701be05a41458f350f7a143429a85fd152e0b3c630822f0ffa205441d882f10ba) (ReplayFast.packedGroup 6 0x43547ed8cce86f71e4c24d868b11c5036e3c8878f011e1b5426e8fdb01b606743e640c38f3e030c7ed43738d2e1c8c569431ba066402c05e40c98a921902061c01b055e0044005872d0f1e00dc45d815506f603243d480c30ca6193c3b584dd0636394434688b71cfe1b6218dc0110016280c32785f101030514040422992d227344a789ab14422602040c96f130e02044d88955129627da0a2c97112ae0dcc50040c38f46006c157815514061e4c3118637028a050c09f80c3162e07843f0892110d608a404c8e4281930554064831b0f650dee0aa835b14ee032418dc76f0286194a186c63f17b10b7675d851309450b661858a83060d06ae0d5859a84031e8439f8afd084e2e7a0d5ca0b093d05a6823830681d31b6c2a08514814b2a3c01540538402029402980e902d1047e0db895681d303a4037835302be0b643d3811f11fe0e744208ac10ab6322c2f887bd1db5047e06f8ca514960e9c22984e523760c32074c07d06a6047c5a082a3108212542cf8a691dd2168c750879505d2483c2898d690be215941ce87a711fe2b0407482ad035503a656088950f7a03a20d5c39d077a1ef44d341698636156c014910b02be029403783531916184c0b48ca50f4e0ef416e416984020c6c2ad8c8b0c2617c488580a506a605a41d2839d12363b6a0b4c35302d20c6c2ad815f0ca6322c29086130052442c03787a5077a114c206803b0a921dec3d18699077a0d4c23181ab0b06329a18dc8410546346a16ec8fd155a440c2d78c011cb227420b4c15f0ac213f45e1405382d22644052805312360e7484a82a3823e42fa029c15f02d226441a985f1054626142f9898300fa047c0298bb10b4613045b142a3a11e4252100c3d300de0d4c0af83b482d305a48cc80a50f4e23fc4c2811f130615a415183d315d21c7c66f40a587fa057c0528201217e23bc420420186f60c8c84a40a586f60c8c1fe80a480e717cc2b486f11bc21ee44868aad10be2e5403940a5a12a014e0af807d217e08041e7814315b2408c052805285b3057c16e90e4818b057c809879306a60f0c12b80c515560b6418d43fd86f60c8c08f9094876b39d41da43ed955a189c65b43c38f2636ac56c43b58f920e9e22c824119490e960af8bc319d213f42298e4d08660514320411fa0261e6403e811e86371e4c6d584590636114a1bdc06f12ad080e36e84d30dad05a60af806f06a605a4101427ba026160210dcbed0c2a38cc54e859b1c2a342c1ee416782ce086a0fcc1a506a20a5c34d8a7103f207c41bd907921a209ec82980190172208a1bdc3510d36069414b81f914e221041e88715151a1a54333905b092e430c00c41ad80aa18042e48561178613e408781ad106d0d8e3ca86690cce12aa06ec7910ad6018c2ce8655005601ec7cc40878432084404380dd09d600aa1a2c035006e06c46ea433b8676158c51e853086773d943dc433391fe23f45608aad16e21eea196c559190e192a18bc61309a90a3635385611806393462a855d052e1d1401d815716ba3a84328414b866630143a2814a851705842d0427b8d4206941728797167a404a132c55d0e721c6455b42619fd238ca12ac0e10055094e3c8902300f63592117c35d04f508963c983c311aa36f43e5422384760f220ffc15f068a1a84618801518fa3ad404d84b50056045408b8af3007615546728b6283e707cc0fecf39032e29a20f9c07d1e7206848114193998e2faa0c6cd75091609920b4ce891785059e19e8645168a098472641298f420ad47a5411f8916167a08ecd1104fd03e62d0847b158d036e8f086370bd10346332811e815f003c2ce40ab856a3b0a04ed013162901d61a990fc80d72ffc53e82110731019e03385f70bea2052033c7bd0f720ed437d881480cb0a4401540638f222bba030c02b0ad62bb2020c56b005612545df402d8d1a1a3c24d8199034636cc01540219196243433c87bb030a0e7485b401d8d520d8c8dc801500e2316401540078a6e39fa000c0ab14062b0400e81cd000e162c000401d80422b041d3801d0f7a2be41648cf1013a02ba003c02115820e9c0ea801d0f7a3cd436e804110fe2be41538371039a000407c8c610bee0de47b8832b135e059c4d68075000e018c8e0400195823cd41d387bd0a1a0104117887f054e1ff417e883b112a01841ff8067005a00043e2406195820e9c3de804110fe424c58e81670b8e00b2010cac103aa007479a83a70f7a1434020822f004221fc15389b907de424c58e816701f220543fe880d11b6230403088951a8e1512030c22f0ce61ae437f401d80420184020887f15820e9c79a87bd045e1434035801d2126059c068818f1d221ae40208ac11e6a0e9c3de850d045e203415381ff00ca2252068cac11e6a0e9c3de850d008208bc40882a705fa05a40168894803b01045608f35074e1ef4286822f00c2007403587fd10f620bc0ea80a7086a2be415383fb03fa0bf419d82cf112a161c8a6406b90fe2be41d387b5054e0b241b880f301f231841bc831102be0fa424e401d80c210d443f8af915820e9c15387bd003a034407c8c61013a0de44ab83e9052e266c035402d80822b0479a822f074e1ef4286881510ba204442287fd107621fc153819316f6081402280db005a04a424240d180822b0479a83a70f7a1434117880d003a018443f82a702be))))) (q (q (q (ReplayFast.packedGroup 6 0xebc4ab4041828a27ba003c06b000e010434b87b3062229d4338879d003a00446f88a030f3e28043d689c5089225c404082bb0ee502064d9921316522484493886b1012201c6c28c7b02ca06e2035c041000e1e443c78d5f06e501060038041054201ac49d8081017a0bda040c00700820a8449d854f0d460bda035c6a502a101063ce80070022280c3cf80410be201ac81982bb010101ae020856b000e00443ce8df1140628044b8893b143a26cc6468295002e0bdc351856117fa30ac031c5471d9101063cf879d140637c400387910b3a016c0208063057626ca031c79d140637c400387910b3a016c02089b30f2216746e8879d140637c400e80070b36016c020806b00c632344b880170ade37c43cf83211276024404288b50b5616d42538bfd138902166f882a50f3a280c3c9887110f20b3c1798d1f073a0fa41ca899e80d700744f140638c46189c74c864f0c9626bc0af815d0abe3c72020c01105c22802003c01d1be21e74501879f0f22001c03587ad13663efc1fa891f158201044b89113054a0c4c2f8859d00b6113c50040418166001c3ce8a030f3e00743d68fbf124220246f889b307ea1e443c78d5f00c61674765893b01222e0418e82f5133e16d40d989c50082122c007819b0bc5018e0598085000e1e740358a030f3e007403187ad1f7e247c56089b30be215ac2cc8a01003a37c43ce8a030f3e1e3c7b48f850bae0c5450c8e7f236502ce04280070f3a01ac501879f003a018c3d68fbf123e2b044908809136637c43c987910f1e2efc2cf85f10ad6444c03e893b1702267c1e28a011f0a0c541088ead1ba90216003879d00d6280c00e87ad1be21b7404285f1140626cc7c28a00810b018c03590ff010a091c12286dd0f3a280c00e87ad000e1e7c3c987910b3602cc76590b7035902ce501897109622802042c7910ad62a14015406b80c61e445ed842b0c2a1f1c3e585330859018e3c8806308362f6a031c007003a1e74501879f0f261e3c031869f1a4600b436e812707b63d9c2264063800e1e7400e8df114061e7c0358063000e1e7400e8a751be2280c3cf87930f221e3c6af8135039635945dc80292192069c249837b1d720b94007899f03c208e434882ad011e06cc1ed887680d729d400387a900d629dc17c406b8f3a00746f88a030f3e018e4b88a0100bb484c4d9895713c638a472c400780c60d840038a7505f1001e031835f12ae018c1af8a0f06aa1e745018971062237c41b0893b0122075c4cf82a5003a1eb400b87a90f1e27f450089ef13c61bc40c7856f170e2d5c856865d0cb60ee41db8b8d00ba22c448f85ab1d0216d4253872d138a13340be80070da501760c788cd15822be46e182d1102201743fd40638f3a280c00e8a0f00d61eb403187930ada248448f88cf010a05ec500895713de27ec7858b7312e102160358063141e42ec3d9879d003a280c3d6856d155a247c85685850f261abc50089ef13f60084165897080d71ecc3cf8a750d3e0212031c06b039a1ecc05986af00c61e74501801d141e1eb43c8878f13fa28044f789e30de215bc05f88f50e5a32cc5d680c90be242642cd40bf8f22134c6f085f10b3637e484c40b380d607343cf8a75010b006c15782f880d7255c3d9879d003a283c501817b0d3e28043d689fd13de278c378806b0e5a32cc3eb8bad0192248c2f888eb0c96153435b406b8f3a15bc501801d0f5a1e3c6e98bbf0be215ac6f084d31171007602a879d0f3e1e4c3c8878f09ba17242ee801d20de3eb4075806b0dba0f24123824504760e4c0428d7100ee2ef40259081030502162ee847b1406321413685e31d464124311840b238d01ae02a85dd09ba0074837847b0b9208243ce8a030f3e1e442a58bbd010a321403580bd1c1e179c3118fbf1402248418a9054810b04243c880771aca0674025406b803a01542ee847b0f3a280c6428a36803b01542e4805b0bba13746f8879d14061e443c780c3010a01ac0598971054a00743bc80db1c1e267c0bd89b306262f741cf8e04803b021406184dd0f2242ac02a85dd04121e743c9851f0e56091c00e87530d8a09c412d901a803b030c104808500aa177428f872b0482091c36e879d00d602cc4b885c900b61374501879f0f261e443c78dd3121205ec00e8dd115720b9c3118994816701542ee87930f22357c1ac80b30a3e423447140b386b201543c88d5f0186137485585c904121e743c9878f0a9602cc3bc854f001e13b40cb8f5b1d7202fc80b406b810a030c26e8791215601542ee85c904121e743c9878f00d6357c84781ad01661de400784ed0056066c05f8d62835b1e743cf87930f1e147c0158247048a34841888355047901ae04280c309ba1e4485580550bba1724104879d14061e4c3c7897103ae267c262803b042e422406d851f0056091c035825b14a609c447a40db89ba1e448558055098a00ec10b80c30b9208243ce87930f1e02cc3bc91071d5a135c36a84ed162e122405f804a810b030c26e8791215601542ee85c90f3a280c3c9878f010a35c424d802d07562a7c45b84890daa1d4c75690a8818701542ee84dd0f1e030c0428d7100ee126c728802d153e22dc06d40c380aa030c81986a50f6606b41ac8858818701542ee83a523720c6c0619068874b01542ee84dd0f2242ac5f4878f002e2ff442c8e0f1abe) (ReplayFast.packedGroup 6 0x32fc3e5839d1c0101664f789ff054a0b244fe82ef039a33b447f8af91a62241c40388fd155a2214193843503da415c7728d5b174e10441f883f301f6061c40887fd149e294441d852700b204c40eb80df13c635042e941ed873a0ec46e38a0083af0bbc21a8fbf1405074621a802d805a01320d1c4170832393401d85590c9607440ae8417083200ec2ac84471cee2bd4500800b0e4627bc3a28c71082a26244ff815f12760c940d5844508861ca45a882e512e2068c4ab8c5503ab16fc4e241d1882e106401d85591c9a194a0d5c79304ad068e0c78707048e08ec4fd8b7304a2234c4cf8871152d05f62b0914f1c9a1764329829502ae39aa089c6990932158405e84d10346005a067cacb00f605f205ec699093215842b584df175d02a619e855f0ab240e461e40998ac22f0c041cf7f1829017e14b910080bb068c6cb4041936600b607b800b14060b243da802d13de017402089890106303c4fe805b0de217243d684b080bb00b44f7805d1dc2033c05e89fc80bb00b402e800b140603dc04c89e300be267c83b81d5123e396202fc0f7005a017404c89e313de0ec40058a03000e0dc415e8caf00be020c1a689fd0de228f43d68913121a46742b788b30eb62ab442f83e907ee2b743eb8309007a1ccc0458cf304ba16ac23087f680bf03dc016805d013227bc16487b512ae033c79489fd0dba02a43ca805e8153001c15e8caf013234245ef81ab0c26185c2b58ed518e208442cf8dd107360e6420e823f1fb6317204cc6010bba17242bc834920d9020e0038bb480bb00b418a8a3b122627bc52f802d059201748198e690411017664289e30016280c18a8a3b121a2ab48e18e80805b0ec40058a0301ee001c0ac805d039a401c7258c2f005a470c04189fd03a22622016c69f0226199401640839922478c49e80a91f15017602e80f702b2002c50182c90f6a27f44ab81ed133e020c04c81d683db07543a441d7a38607b202ec0f702b2002c50181d7133e020c02e89888107001c30085dd0af2020c03b8f49214903de02a89d480e72c0c4ec405580e6001c02a8b2f1741022636a8f830f0101560398ba11a12001c02a8cff01110156003805504ee015407b87b50016280c819804080ab25c407b87b50b0a002c50189fd00aa0cec4868aad0f5a3efa104c00704ed03de1ac80f7144a278c2f980730016280c00387b50d3e16b45d08cff045103de2ed875f01132e84039c35f0b0a01541b180890016278c50189fd1912189c039408984b6001c04487f90751022600587b50b0a0d8c0448971136603dc4fe4089800e2acc04441c9838e0724136826f19c103de06789ee80b300fc07b80d8809b28040268209000e01641b2820917410d968a482098412001c00580111ada2cbc1e68a028413001c0089174809b280400387ab0d3a1aa40268b2f1a1225c400580070f5e0c441048a030022075c4cf8b0506cd013600387ab0d52255c500801113fa01341b2836d13f501361b28aa51602001c3d586a9160a01321b6c007154a2c043d5869d0016280c1b6872f12de2a444b3436d8016280c3978aa5000e1eac34e89b3138227ba1b2c0070f5e0c443d586a90d3a0824008836515f62ba41b3c98913de255c4fe897113f60a940c78bc711f6234c2b2856710e229b45ed43658016001c3d787ab0d5208244f18a0300220d941be8a2903c20f6c31387e11242202463c4363800e2bc212ecb2304ba28d20dbc735036e21da1b0cd730cf50c6e391831a86bf1a741acc0070f550d560d48e4e85730ae47774321821604ea0c9ceed1462244c2e58820816301ec05841398c2a0454123802b1586146c32581390a3e166c2bd8a69032640bc5888f428327192c08a802b0172064a18ec05b1fbd0c6e24c836317950b8619782e085ef1e542ce40b186ba02c217aca690b390bce1f78cf485cf1e9c539867c85c3063c55a42d987620b54431805b0cf611ec27f41e9813607a215fc34b18f9031e35380c6857746345cf42b1800e1eba157c00715f50a865f789171aa90a7e628880e8133199404c805e84b7001c67f4251881e298c1c9423d84a22032112c2bf05b107f624c84cd09a214e423984711f49072e00382b7043221ba0dcc35b031506b636f89b083430ad458f419d86ae41620c5c07d06ce3ba4534417d8b46167c60b891114d105ee03e83571f9e3b2a0b7c79903f9059603e8357034a05ba0acc0071605054634d833f1455051657390dc826b01fc0b0836d005504263ca875914d1036e34c8d9681931f1c3e4861d156d030e03d811a817f19b436c40b383160edc60c40918206368a042c3150f71020e2bc849302b241ba040c5370c9901ae6ba8243033606841a090c3214214ac727401d99d625745cd898e802715bc4b64007803a1e7450180070ace004c035801115d22d641ed90ad0102020c3d68f7c810701ac0098df10f3a280c1f483fb044a267a040c06b0022001c009808102f61e74041844880d71e7400e8013000e278c50189d50b6224ec692836114021eb42d689c51a4e37d44fe807313dd004e040801d000e37c43ce8a030f3e27544d992130b6224ec18d89fd0026325c14f895713de01ac0bb8971145227ea009c79d140600744f189d513fa396448f8ac10f261e3c50082b11c4a27bc4b88d23002502060038c5280d7159c3d689d51366)) (q (ReplayFast.packedGroup 6 0x166a009c081009e00b44c480070be23a14047802b01d2091c5228393072e28043cb82b71ba2002c36d8cff14060104612801281d3338458d86d51d6e3fa47f587970cd6012c58b408181d20204047c5210a261b5a040c04f01d23a146708a690102340c7f5839316363acc638808e81d3013c67082f48103013c6708a69000e00ac04084831f5e03b4047c9090b3d0206027802b0bae1e5c6368372809f2964016808f009e002c50c404f811e00b4027838f000e0e34657808114d2429402580e1027a0e64437838301d21b5c7e2802b048a0bac1b940e989ee39fc28985a0811f001c027838d010221bc32b8caf214a278c025838307d200b44c4840f2272280c1b089708103001c027838d195e0e3c6ed866d0af20d3c013808f0396340c0408743024e43fa040c0071bb6072c2bc804f069e0e34150810d020e19b4657838f150e03a404041cb809e0e3c0038ddb0af20e34657866d069e009c047813d005a0e6428a80e914322a0452c825e809f001c1bb804f0396376c33682191b3e0dec2518355220e38ac15090b3016a00443a9437b86ee072c6cf82dd043219b41bd83c11fd6110c52b851b2076194212fc25f21fd0dee0e58377043219b4006802d0016286428a83990e8632ca16ec2191d420b72009c4d313c601040098627124a39620e5c1cb05bf001c16141cb8396013c1b941cb83960a840038caf0cd613c41c586db207614f48b341cb805a26241bb840d14d2013c0038eb30906195c0e5917904b6028a0e5c9e307d201c44b884291275013e00382b7195e072c1de91391b3e013c53c41cb86ee0df400383e9005a0dec3ca8a690396367c1ce8eb7078e0b7c396903b073204dc2118a030fb2247c56083a505ba3aec287864c874b2c34500437b800e0adc657802d1bb640a45e98a7922f205041bd8399074a08441c086e8874b38bc36b8fc51d6d0e660f18e3886f71b447178eb70a2614442d04377805a001c06f8579098a376c1bd843106ee09a47178eb709da3bea1bdc57905423dd427986091fa217bc7f5821120760e643cb917286ef29641b9ca0106db01044b8411982320f9a0a1d061028620021b3c17905a2311a016c02d00990d9656e856c805b0d94552802d160225c21b2caa516020d8e020896681ef0d8c07b8a0086c71ed40264361854a33d21afcc1703f50d6675686d90daa37542a181b086ab19b4796434d8cd21e3c61a90a106820d521a4c2ab0ff50cee0998454827f30ec61f813f04ef042c004412184ee0482193c341031507ee5348f2103f50176350805c864329a479080ae83671e9c483880711fa21cc47f887f07d606ca18ec2170cca2c4a182ce331cf604e45ed41b3855a0e846048ce306ee06cc23642e5857a06c4168c32107350b361d887b1054a33ba12ac5610d321dea043c2170422021c01d84e71d7e0952032cab71a0211440ae80648543102c8d3427d8ab2157c01d88411d3a105c1478b5e84ef1ff441f40fd81fa368a0cbc07d03e61e6481183cf0339055e15a8b150c2602a412884d50c96055c0cb844304da06fc04f830484db29a456680ae832f0ad458a829708a20b9481c8197035e29a4542425182be0c5c5d88841157a0a8c00d41e9856a07ca0a9c15303d1093635081a501f61bcc45f40518f422584028423b940608a606f89e284071b6436a8cb30a863b120fdca690b36167424a91ea815f29a405741eda0260d0a0c3c5f5030d076603b859d0b3601c403d849b0cd2131a0ebc78d104a208441e882712260ddc2e687c103f6080a0e8d0c711ad061e45e89130ba105b63da8df68263057c1a083bd0812114a07dcc3520b5016602c81d113fd01660e682c9086a016457c857e80b3016436e89ef031e0c9c2f887a701f623fc50088cd026227543e8839d10c63c1a098c7cf073a218c16a831d0cf503ee19387a711fe2be4466818f0be20ec437e82cd10c60b5415482ab0cf6016c0808a4908f6168c4ea405980b217c44f7818f064e0734164843501f6228c489816d15f223fc3dd8d3d026105b60c7832710c62e3c794813193fe004450040fb93de0e741d88a01002227fc5c78f03215901664f7818f064e07344fe827d00b204c428281d113fe1e9c47f8905120e233457c8853100e0eb46b381d901f6040c011889902da2e3c6aa87890cb612e433a848682db0734193818f0a0a1e9c47f8af9120e201c46683ad120a214c6b380fb120205b207dc43501f505b636e8b91140104c64fe89ef0be204c443688eb17de1b7437887c7140104c6098805913fa09f44f7818f064e17c40b68767054223a423d88cf0cf21e2433a82d11fc227520b6c18f064e07342f884350dba1bc428686f5140205b447488511ace1f3c1ce80fb849a03ea0b6c5f1030d03ee77282d502da03ec0dd884d102104c619384351122200c3d3802d13fd01660e882a505de0c9c16485f113fa07344ff8ced11fe24144668af911d634c402c89ef031e24041708ba714020e740988b7d17dd04c608085050046203446185ff12f616441b04059859227f44ff82ef039a33b44838807120a23ac47f8af90be219c409881ed20ae2e9c1fa83f107e606140eb850500b1075e50180df0cca1ad413e876517de1cb43ff86dd0a4a171436941878a522fba098c2c913fa0bbc0e68ced11fe2b044fd91cf1402241c40385f1086a) (q (ReplayFast.packedGroup 6 0x3f4c5cf8f810c7218ec1478ea708aa012c67386db0da6333c10a8ea107a239cc085805500ae01341b54057a3b2408c2524055800e168402a836b23b2458202ac35d051a028c25984788097001c39f8b9f1fa63e0475386390082080406f804b0e0a1b2427b8503001a071c1ae804d851a35da025c007051e453c3be85610c861ac2020c73f01be199438080410da6013406a804b1fa62e7c2a0863b229e39fc13e88f280971cfc02682570096199438086d304aa35443f283e122b10136332873f0e021b4c02080df20d6156473f804d200600ec2118d50809b001c39f8701008241ac2ac86650da6037c2af847509ee09545cf820b01864582025c0410e7e1c041aa86650da6021c06f840f01aa29047e980ad0bf501063808604806f001c441402d805a00d401c841f057a037c72e8fc704d60b92016ce4d143d008620f82bd0f4200b41878037188e20cc13381c5000e00b415e841f0f420c3c01b8c471066099c63480210612077c1a58695028e12646bb4037857a107c3d0802d061e00dc0bc8267071206f201bc00701be0af420f87a1009a0e6c2508041021603c40258057006e091c393851f21f60e740168309062228042d0805513fd00de00382bd083e0e6c08587a1005a0c2401b833f06962b6c1f3814700ba35da01bc04d057a107c1cd87a1005a0c3c01b84a11f8d00de20f82bd01be00dc01c8041038901363d0814a805b107c15e80df005a0b441c9402d857a037c20f802d009a09ac72e40558f4e23fc560816d0f7901360de821d004a04ea016c41f057a037c0268213005901368418040805b1e840a58143057a037c20f83671e8a00b41a0809e805b39345a28801041a0af406f841f06ce3d14026809b016e00b401d404d8f42052c726880120c2027a020c39304ee0e6a016c0e9023205fc0048b0680270aec0a540118aaa0372005c2ad1775001e003801315f600b4009800b04b645ba005c00b140600444cf804d000221d41538013000e33fc55287af13120c441fd8e86805b004c008899f000e00b4005804d154a33fc57d8a0313121ebc4998f6f12d20fec18880011da100b60058013000e2bc415880111b6d004e008899f0016280c00387ab0f5e0c440098b0106b607840208809124200b460f40418022267c4c482ad1d0d00b6311816b0f59004e1b6804c80230044003804d0082315c02a80110592004c07b8bcf009a004401680131312278c4ab856f00e642b418a8b8713dd01ce07b80b500ab0044026825b0081004600889b3055e25c2010c173046d004602a801313f600444fe86df17f610d40168989001601340208a03166a25c41fa8aad056e05dc0108956802310d40038011140201044b88af1165e0be202ac3d5009a00b44c483f5011e2484493886b100e038c02a807306260b32039c013062a05646f1405581c6015400980e106290156009831500aa001c4eb86e100e5038e02a89d513de00b44c483f5011e247c5608a3b12e203860dc80b599560be2047c0131f1605644f74013809a015400989d4809f11943fd4013809e004c5348c3f0af230ec085800902660b7409f864e8027004c02780071bb6038405a8eb30906012c3668393011e0b0c2b583bf0bae0dca047c0071bb6038405a808f090502d6070804f000e32bc3358391016a1b6423480e31d0a373a071c0e1000e32bc1c8866b016a1b6423482b7021e167a05ac0e1000e32bc1c3839100261cb4027802d0dba02d47428521148a00ac12080e3020e172419d80f0820f28042f8800b0b92280c5d684bf1851038e02780e1000e32bc1c880b51d0a045a05ac007195e0adc05a859d00b6043478d40b581c20e4402780b481c3001c009804f01c603843638397048e3a842cd848f17e90386003804f0026038c6578107024e167c24780e10055049e003804f0026038c0838caf022f0adc087c05b1e36001c657810d80261cb4003800b005a280c67f804d056e04344338aad0fb20104701410d856e00b44c4810d021e0c4c4b8410f821a013415b802d13123c044b8410d800e33fc02682b706c5041e003804f0026038c3358d59022a045c0878397042e1b3c00580e900763cdc0038e3d0f5503a62a484c881c73acc5d1848281c31e5c7598469236502d60128e85079102062908a848027004c05a8eb30f2e013c670821114d20204061c6d3145a13ac584802a810302d4759808108ce013c6708a6901d2166a040c013042e020401d86c901c202d41c883851d660adc3cb8211005a34540e0848b091e00ac16f8dd30ad608240a680c281030204009804f19c208440714081800e0b0c00986c90dba038405a8eb3056e1e5c003804f19c20204534802d1402041c4848ccb0fe2280c3d684b112e1041e3cb8ccf00f60822070c013016a3acc15b804f19c208445348d03000e15ac3d58cff0b36167478d8909145a1dd473940b5800e013c6708013042229a4657886f164a03841ca80e9015e166c0fd8ed505be02d483a800708961eba074c013042215aa070c013000e013c6708a69195e0844070804b00563864003804f19c221bc657808f80960bda040c217042213141138fd1007615046a5921b072219ba009c04f19c2001c00980810f2e2f8c7594081995e42941cd4013809e33840038081002632bc025839a8027004c0278ce114d21e5c75986db08d2) (ReplayFast.packedGroup 6 0x8367f48eb306262b3c3e7413f9406089487b88fd041a2ab409f82f90c2a0d440f08e5886a30d342ce8a690c4e2b721a6cdd1069a04541e58f4306bd0d366e48d9f004a0d7a106c873155a04fc17c8615044a05b42cd8bdb091637440f281d702fa188c0d9803b069a32e4106434d869a3acc870413f844a04fc87b88fd155a0cec8b4413f8c2a05b42cd8bdb1ba204fa1a7c551154d0d360b686151fd229ec6858e0b03c90d165758e58841b26f44a2820d1325089e0b68226841b2e044d4413f83ca353c0eb40a1841a028409f8008867f0cfc4da8e63136d0cfe3138e591bda46c473189a284c7098c2d1433b8c4e289a17fc07d05fd0c6e09c85a284c711ac74142258c3e0f6477f86151cf638cc5bb8d2d0a3e146c41b807d0b4507be3c88a6902de06fc1124141837e3c9c18581ef0282098c217431782be0c5a18cd1d90b82266a0d6c9b1035a19da189c7250056305c2ce81150f9d0c3e3c583750b9d0b4630e815f05a2146c3e343098cca19b478842f5a2e21c8a172c0e505ca33440e542e582f219ac36942dd85ba38d4645855b156d0b7e332815f01120a8410083bf1ec508060af8289040205dc7f5806d005508068fe8ebb007605cc0d981de811305f41008ebb01110b7688087d105223052076c6d301da05dc015427f8e6a09fa166c15f0e420b34392851b05a101b60728d9f023605cc036817903c90b3614882472201007600e8055063225c210ec6f7149d0226144817300cb05f40d881de803b007404485b30145007605191f1003a005405180070622057c16e80cb059a156c032821d08a60a4408a8feb07c90b768f8801d000e0c4400a8b4302be34d467442d1982a1952166c311003a0054003815f1686050476642c382fe05b46c842bb865e255a0fec10f0d4200540fe42b19d960be2157cb270ac21a6472990d6853315843c0877b047e1a9c14c429d86823432145c029004a07d2144c193035600aa031c063099d0a1e45d81fa84df0a3c137878084d70a3c1358780850706cc7c3427d8ab206c43264235846a0a246ea42778ac22f12133c46f1bd1097e31181d684b704241454257873e267a128c7711ca6419a0dec66709261a320dbc1bd036e00aa126c7c90f8e06dc55b42278b3a05b411b82270b3508de0ef8b0f03c9089e6a78bf923f6075a0d6c9b7035a26d2089c2f901b70c9c63140bd817a0a7418d40bd822602f438b80da843f17cc5ec421d862236048f842198ad235347224215854e2dfa109c7610a0e1d92105c15b03561932104c16d1229047608e828282d70cf40b540ff855203fa09cc1391cf504ee333813a840300948bb41fb8b8619020fac5c30c4100262e1800881e3170c07841eb8b8613da0f2c5ed13c5077e2f389e283af17a44f141cba14a278a0e3d1f513c5071630489e2838318344f141bd8c22278a072c0e513c503ae07589e2837313a44f141b78c1e278a0d9c63713c506c631989e28357181c4f141938c06278a0bfc60113c505f627989e282f313d44f1417789da278a0b9cea513c505b62bc89e282d70ad459b4169880206da09cc1391c65055e1a88156818b0ad406241598c322b0a0a6c99d0081050e3d08168827f34741a240c78682031a09ec02906d104ee809834c80a33a7c028413786a60942099c2bd0361049e19f81f482433a8462d411988160a1a08bc3570499043e8cd8054821b425405140d18e1a0342085d11f0169041e8d78054811f3b6c04740f789de02b2044d09d011103a6900805481c71e8480e4007800e177a00ec007003903860038dde81bf001c2f040dd800e442206bc007228103560038fee8187001c68740b7800e257205ac007137102b60038a068147001c4c7409f800e2832047c0071425022600389ca810f001c4bb4073800e250202ec0070f45015e00386b280ab001c4ff404b800e1aaa020c00713e9004e00386ac802329a400780af1672167a005c73f0402012c381800b0026001c5cf89ff140226244d9899f063e06ca005c00707d2012c39f820101be002c0a5842321661e3c3c889ff140226244d980ed0082004447f805515820a943dc89710be237dc765919a8023001c4ff85af0d9600449004055800e27fc18f8a0111fe23f4560887314761ee453289710be2418c6fb4041800e037c4f1873f001615bc0a5878f01da42cc2ac804b13fe01044f789b30402262450084210dba1bf437d83550daa1b4c3c080890ef60e0427884e703d6079401e802b1a423f04079897111fe20341528d731129002e02589b30096080422e800b1c9a00ec09b800713fe417c900400b8e7e012c100899f13120ab402089ef1402037c4f1824b0016188c31286290fd228d43c791070dba087c0c980d71af9002e003873f040227fc4c4831f133e28041d080df13c615bc15683e900ae195c6d8878d1732075c0058ed3111e20f448685f70bea015202bc00704d2037c4f1873f0ade27fc50091070db61b742698de1233648042f885610caa192c0ad8e4d18e240fa02ac3a1087236ec090404d800e40244c789651371012e39f825700961f947c8804d0b4a01547fe817c80ab001c025873f04ae1f941bf804d800e01340258f910ab21cfc12b87e500821ac428c8782809b012c7c885590e7e095c3f2829715ae31c40ae86528097001c020873f04ae1e443c781ab0402)))) (q (q (ReplayFast.packedGroup 6 0x20345278a3b11fa21cc556890510a6221457c818f171e001412c87871ae604bc58c8a35007e18ac2018af681871bf43d388ff1582155c37d881510ca0a044088897109e293c37388fd10e62ab4482885315f223340c7800503a6306409781b50f6e28d46a0862b0a5d00160c782590502074c0dd800501fe197466b84870cf502de080810305a9027e081867902ea08b46d1409985c2138401f862d0ba5023e0048a00810f14ec3a840839a360152028c3b91b42246a021c0e518e20142020c009011d004e2ae829718aa1b74638872d1fb6053c199400980122d6402a80411cea004a020c00901ea010c30a8f4d010602dc04380410186267c15380d7013e301c06a40838086035c009404381ba00245748055019203d46f586e5008625c4041916d054a03d415d81148107020c00489df1dae260a041c5bd01c224b41eb89448087002407a87d3008625442dc894f0ac216f4494815f23b238d430d8c1501062bd414a8aab0eaa40fc22a404393de3a7c00480430266057c1778f6f0272275c4d0856907f612ec87280990c461cb48568f7c82730bbc7b7801d022a25c2099d2211d3e0bbc7b7801d212e045608a89d48087010c070c00902be16bc4c183471d124764631404381ea0384021895081c3488474f80f501c2468449a892b127224bc15381158ad2063c32c858e81eb015400480dd01ea099463140c981920022083c06f028d0376009805481af2b1400440c9849a1c6c57a81b7168d004e0048b591a36002406b8013019238cc5f68ab705a2147c28d85b3002e13444e240d781ea035c06e40f580120324719861517da2adc168851f06360be2077c493038d0386848895681bb00246318147059a0b7206bcae90011035600486151e9a340c0b6824d16b238cc1238bd7156e08dc68b40cf818e318a066c1b10ea902ee55688731646361c5b240b981d606cc0eb40b5a1a6042a051c2130145002602a80091a3502b60d9803a814708cc3b240a1834a015a04dc2a9069101ee001846119e501ce0bb81e500a30b940758fda8013089430a800900e60f5c719805117da1f1c4b08c1300561c9408a81111676304c476407380e6028c04d807b0e2639ea04dc2090c2a17542b0865502b6055457a81fb1b9600e42a4829880f708940398c271d3e0824050861500f629a43e3809b019901ee112909f01be01cc05182090ade089474f8c27213e2f6c03d8af51b960e7402d85b3138e270c4cb86590429028e03982f90c2a02b2050c0b51406021c4cf80e1054e0bca04dc6150f962fdc73d40778c4e3622039c055044a01cc0b680771406189c04d8fd880ef01cc501822514d205b4313807715ba026e862892080ef189c8e1810715ed01ce30a800900ee06341128aff17b6166c245809b0142267c06e80b51406021c153839f07de01cc03d8071002a0d2c03081bf111606548f6878f028101ce043805b00e6374419482cf10ce2ab472c825f0fb50286112800900ee026c30a859b09162f6c0c68a03014201ec038806101463724522866d041e2a2c1018182814701dc30a859b00122bfc112809b08f6280c113833f1242233c40180b9215a1e9c19581ac814308940518627014102e64b7897308763282051cbdb044a374430a81d70c4602867ec8921100616dc4d98bb71255026e30a859b091612545ed8aff031a3fa43e7809b14b201ec038820d062603d40508245048215540d881df0c9a099c05d80b9099e3f54009409b8b36122c24a834d1ba2083203bc0550012089405180770f2a1e443cc816d14d20be406780d701de24844018d3d069606fc0cc830b060e060c04d8dff04d200ea067c2f900ee028c0048225019e34f447e8aad01aa035a067ca690f321e443ca834b037e066418385950bc63954067868503e103560b6862706ca29a203bc0a30012185417c807717b607642cd8d7500e201ec34286890cfe03546b2818304721f3a051c225026605b412b88fd155a028c077910e82670be430a822517b6166c03d8e0f04c208dc0998a451b92304c1ee823906a104ce19d8921067e280a07ac7cf044604ca077c6271fb1037e19589b2814705b45348a030c4e0d92004c6151c661f1c0048af502222f0c30a87c71c6600245fb83a305f218543e382630435002605186150f8e2fb4719822900120d7c18281390b460bdc0068791093212546858a9500561c940f581110c9e18ec0f185e48013185405187c71c660024522870f1331002605186150f8e0be40048acb0e3a3302004c21b14d21e6430a87c717da08a4112872501de307428d81590c96055431c8e4d001242cc53f40a38c2a028c07480df0ac219540ad8af50f8d037e02a8a030146089400e80df01ea29647b781e1027e0d140b6413f8c2a2f6c02d807b0d82372207ac0a301d2037c0538225003a18544b389751c061e9c47f88fd120e21fc5568807027e36940b68bdb15da01ec6e4839d1fd210e44cf8f6f12fa03d41bc40df844a007430a80df044e2bac19f40df844a007413080df02d90986074861515da09821a8ce0f1daa1b6219dc80304af16cc4d58bb712d104fe7018e5881bf2bac19d40a38c2a0be405180ad8ac220dc32a81110f95028e17c8225003a04fc05a80a301be280c04f8087054a01cc30a874f10ea202457c89211ade3964056816d17b6016c1a68257059d) (q (ReplayFast.packedGroup 6 0x30c400a82bf0162054c0248ac105961eec4fd839d18763c6407880708007102415e815f05de10d40b6817f000605540328e3b01ce04643c783c90401000e0b6817f01720dc4378858513f6470c16588e7123e1d8452a803d1f16344431884048003053c4f786f1004225c4198893b003a0aec0af832f086a267c07282a700024464473891f122624342d98a551a6e0504467886b10fa03a440c8033103a28d461882bf10c2229442e889b0116016c1698191031204743b387610aa61cbc00f8205012e11fc022909300061f5408a402192e205f41b88005029e10d402f806d0ade01ec501840f0042262415280890f4e255c47f890511fa02cc442889511d6214c43988af01ae01440118a4f0cae2274069802f0062189452880a3023e09e425b81d30ec2015c08240318046227401787fd111220ec4088957054a15bc04a8031080e46441788093036a036402785d2812b293c4ab85b3014500be2b7802f0c5202542d585b30959034e406872d18ca32645cf87ef231a188c4fd87310cc2197c35d8a510fe6034c2e94089800a05f403d8a0300422624207806d029e0734152856f0f4e035c517805111fe2b04044839d045e043a044cc1905fa1eea03dc06d0c4e2bdc03686270ade05f41b8814f0e6a1ccc3d388ff11fa2b044428aad115e035c6df85571cb2008c528812d113a3dec2d9807b022901b60be8005029e017c114823b0112262402e82a500a201b43d3895711fa02cc0b48aad14aa306c52886f70b5e05d45d589d5238617c40b68d91020501b60a78005011226241528051047605f402f806d15ee18c4317817302ea294437c83b711f203a4087805b0dd505d600286f70b5e27540b6817f1b220d3c4e241739de61004490880902e901b611d91c300da043a075c1791a29022611d817d04520dc4002814f086a017c17782bd081205cc3d3890511fa23ac5568af714aa1f643188405049e092c3b082c70dba27ec33280891e6e00ec0bb80eb208505ce39691c319c20c743328173162605541088288814728d413c80a282fb04944b841758b4e46420acc0e903fe043a0aac0b900ca00ea010c2c1004101b61ae815f05be1c346a48289078201b20a7c05f13f901262b78627011622c448f85ab06ca129c0248beb01e2410a01ec17f02da15b41b287d700ca00f439691890075050631883ff0fb5040e02b82c480bf01544b8810306620aec06f893b052e040c00e8ae300be057c81c8559155619547508780827f051c09ccc6302be15848ec90e516de3a8431c8e4d1f22395a07ac72301e904ce11f8234820701540818d1a825f16bc04f4103820602f407440998b660262092c7a711fe00044cf403d8cd600f208acaad115e29546ec4103800a0152004c0090515040600481f48043002401040ff8012070a079c0091f6d03b600481ce81cb002409240dd80122b82064c0091321030e00489ba816f00244a1409f8012277204dc009142d026600489cc80e700241f2406780120f8a02cc0090e55010e004895e800b00144f7403d80e20bda009c55d1ffa0162002c083000a25c400482290fa61614500801313fa1e9c83286f10fea035c47f890511fa26cc2fb8ac100020b2c47588730d7e1eec4cf89fb073a103c4b08cd913121e4c152839301ba085c10881cd173e0a6c5ae81e280270024500800b062a004c4d98ba91475004e0d18013051a2b8c71b40138012002c4fd8a01062a42b4114895716e6234c4388301133e00b44c4856f170d00160418005011e004c4b880090b0a1e9c47f88cd059600044cf8ac10d7e23f4556890511d607344fe8a0313f6419437887f513661eec08180431b46027c84584fb0cae1adc3b3872d023a23d4430817902fa35cc1508ce10079010e4fe8a030b0a16cc06440138026023c5018b3112e226cc1d880830b0a2b040008b7b0d7e28ec5b5899f13f61b7437d85f100ce05b46d180b9008601cc07981011fb6075c076802b181e06c43cb8abb1b362622033c97113661d5c0418ac10d7e28ec37d85570ffa20ec03388e11022293c57c83b11d1e2dec0008885119a1e9c16c88fd120e200c0c48aad100e30cc6a0812307ee225452882ab013618ac3d38af711fa1cec55680d904ba13642e940138f4e23fc0478a0312e2026400280830002267c05b893b0f4e004c0ea40b780be0c5c7f54099811e020c2c2897113f61e9c16588fe80b331548958fda800b280c0418585011e039435a89710f4e23fc4668ac115f2001435f89fd12ae1bc43fa818f1b8602dc6d1880d0302026406440058f4e23fc5608083000a26cc4ab805916d500163d388ff11fa2ab44828853086a1d5c000858512ae267c0c78259000a03fc07440058186001207fc16d02fe02e474c8bc303623e0401d40f58bd600aa072c08f010616144b88315215a1e9c5c788ff05962562070d0e523b20c642b590390e0e0a540d740dd81ba0a7c3b040dd902a2384632880f0a5a1cf206bc6f70bea2eaa04cc89f0f4e23fc46688fd155a24144298885031e2e3c12c847d0f0e1e246b980991031035631388ff11fa2b0455685571b7e1eec52a821d04b903263d388ff158236fc2ab890511d623340c090650de21fd42fa8815149e204443288a7112e154c61186b70ece063c13f4005975617dc3d388ff119a17d456086bf1022225c40a8865109e) (ReplayFast.packedGroup 6 0x23c01b800b000e08a43d388ff158227542f98ad0806f00dc0058c62808f00040af8353082a05ac5b640378016001c0a380258002014c03781668017480401b800b004a12643d388ff1582014402380010932364408486dd11fe2b043b44051800217c42b5849116b5011e01b803d228d00de01b9200808b000403e81a11d96168c06e846b093d00de00580250f4e23fc5608037029a27f4022899e806f002c01287a711fe2b047b485f1000e00dc6c7899f13de011621289b2806f0004011800d202636bc0d08ecb02f60bfc035834107be05c41ce8059028638ac0224025800e01440008007008e002c012805323350096000833d082a2afc193802502d6051422880290936184c1ce8049006e244c3dd86dd04b6009a023c007008e014617c804f800201f41a9815f018a032c0f9801a808f000400587a711fe23345608007009e161411484b700a6014406b899f1c2e27bc49d89890de21fd415687bb0be217dc1ce8023101a20440068163112e404c6a08c23145e061432d8d7305d6341c046805b008d014600080530016363a027c001067a10544b0816b08a20e7402240498c26156c0308cad0c95011622d87a680671e84019403d8002126403e8dfb0b4629a40848ea1057100ee0948abf000201f417d91368017002c0474021800204dc020400b80160be4010800b801603a2019c00106820ad46d781a100fa067c0798e4f14d200c62d084932141007e82e80008017000400f800b000e08a408b80bd0062267c4d989d50be60c32018c0010ac21a6415a813b06820abc3b88e5305ea238c05280f30ca900be000803100a5007e00f82f9003e008600580bd028d007e0008007026e04e2005c01f000e002c18a899f109226ca00fc01f027e001a00fc001026e043a003c08f0002007c0038021005e00cc4d489bd14223ee45ec89930be6277c1939168806700bc010899f13fa08843d3402f94061d5c010801f000e00bc0f0899f136626241d082ad006627542f98e4504323a4c486887d01761af465a4033817a4802017c021003e001c4cf89b3005e087c4ea402f800226cc0a88e6712ad008668d8001000e05b4161817f0561007e0478a03133e008400f80330f4e23f41f6802e8067007c010899f000e00cc3d38221115100ce000833d056a33740a280770002126c01486650e16009c0848060803f00844cf80070066017400f82c30092470c51f87a68067001c68d80010586044a013c00115a602843494021804200cc6318001000e0084019803d18c60004054833d03f21a6401880170076009c1e8827b187a123481c84af099500ee00081f90062005c34c80a90e46051412a8277092e0a3c2658a5b07f100ce00080070f4e23f4556803300ba3a04396803b004e0f4403f8617057229a42d0849320264554341879a8077000401d849b092603d4809868922aa165c7bc403b80021c8c084803b02c2167a01dc0010e46042434981a70ad6168416d879a8067000415a833d0152337439181450936184c084836f0b42148c0b0800f09c61a4c81c82e308a615dc2284021800e00cc02e804518c600040bf804900a21c8c010836f033e19a424d8cd510820a541248207009e1564141803a809f12a4066864a804300040b6817f00a2013c39180210b42058402f40218002126c24986890041017e000817f02da1a4c2d08135001e157c0dc82b280a300040bf816d02ba0f4403f811b0b420ae4077404f80021c8c56981bd0cd202ba024c00102fe05b43328cb100ca07b425980ea808b00040198007017a00f60298146806700043d388fd155a001c05480330e4605140c9864b0c4606c40d987d7207200ec396828f04de09ac139403380020cf4013815d035630f413e90388063000419e8699056a04ec128402f84422632012c001067a0ad401283d122e22aa46524021a026003c8aa4007811e280c4f78021133e26cc83b87a717b2001c47f88fd005e2b0455686631dda396437d8da2805f0fbc44340218042023a016c13700a6318a010c001004216dc49d805301d1008e1908000804327bc4cf8a031a360084000833d056a1e9c47f82211e1616cc4fe89fb138a038408740218002161419e82b50f4e23fc4668ac11e16198c4fd802113fa1fd437887bb073a024426d850924110086000816d02fe019481c833d056a33746388c3d000205b40e28177046e03e4174401f8002275463185bd00a624ea003c3a10f4e2f6447f88fd120e221c2fc8ac1155a201c3318ded1792048c11e8436800b0b24000c0551a36023c4b8801f13120a9401083b10002001c0028fc118320ecc47f818500b62b0428e9200803f0154047801f000225c406f802d0249007e02a8a031a36023c4b885850002037c00f80210762053c3d388ff120e2b044038dbf16d628ec2868ee501aa03f2010c0011365007e00080df000a19c402f81cd03fa1e9c47f88fd120e200c5608aad100e007c1d88b6b1476048c286822b07ee27f46df8ecf146a29444218051169231aa00fc1e70003000402a401d94d224c2000c001011d000e2de809e8003017c0108311003a25c415d83311276057c0008a03058210545b6802d045e3c541488e4d173e021c0394001804200744b882bb02b2008400e897105760cc449d8311029e017c04189ef0de200040019201081216140af897100be))) (q (ReplayFast.packedGroup 6 0xadc004800d000e004400b401380020adc33281c919920d0a008c001000a036c004400f800a006c631400d80020d5c0d280fb003d0016004803d220600040078009022e001c001800d03b600f433887570f4e23f45568005135a12044c14005800a1e9c47e8aad11fe221456088ab1006001c053800306e215a42f98edd1c8a08c44d98b231dfa484c57283bb1d22061c28585010b2604ac01f8068801f002401e91030002000c0048561022e001c00681db0d3200f43d38001120e201c47e8aad0006001c0ed8009056e043408583f516521f64311872d04161c8c3bf8275026610dc1ce8a42801b000409d8771053900260088041002202640038011001200343d388fd155a026c001800f001603b472c40118022004c63140118002001c00480130032076c3d388fd155a23fc56088cd000601f40088ecb0b460084534847b1c1e11ac7418ebb1979004600082b70be215ac04283c5088230e41088f2f1baa0d64008847719cd0086000801b00fa001c0018ecb0b4629a423d8e0f08d63a0c3138ebb0a2e0c0c18a8ca0803700040bf816d1d95006600980091a360056000834100060adc03e8daf0342237c0c283df04860e7475b856b0b4611ec707851f017e0c5462784c28027002400380150026280c00bc1db0f4e23f455686271f7d00560018d1b001700046d781a104860f1c00540138006346c007c00100fa05b4765859f03820714245802b225e066c0e5813c801300240008003056e0082004c00100060adc0f991030002000c15b81f30d4e158400a84d1185a119c5a680010d4e0d5c00a8293230600ac2b084d10a3e30b423380c700060adc0f98007224e042c663810d00c61e9c32683f50efe241c0a482750879001e00380010006483c63140078002000c09880528007001c004800f000e002400b80b5000e002400b81db002600cc00140178002004c08b81650032005c00480070b72447c18f89808033000400981170225005e0049125000d004e0048007002602d40008013000e00240ed82b500060c4403e8daf0342237c0cd8f0901e6019c071814322e201147268b92802700240038027224e000403e816f03e6004c811859d0b3e404c142819c8027000401380070012005c18a80f700fa05bc811859d0b3e06742f8847b073a1f0448988cf239a3284324400980120be400080030026001c0048cdb082a2afc188816b08ae11440888841079e01240a340098002004c003801b0012014c00c401b8002006c00383110315006e00080130006001c00d8167004a006600c85b90045006e00080130006006c029804e803700ec00040138036004c0a3401b800201bc63180138026006c00481468037000415a8009000e0c4466e81ef00020ad458a802900c20be2004c0470007001c001802d016a00040038003005a076c0e8831100fa36bc0d0824301e6019c088802f007a3ba400d8a69001100be0008007000600b40e881db1b5e068407980450002001c001802d03b607440d08daf0486019c08880f300fa0c445d885a309821952016c0070006003c0038003004e26cc18f8988804f346c0f480008047253c19189808033330c4a840039a36000c003801912760ce44ab40198006001c1888019003600040af8bb08033000401e82a31f620f3c005400380020064001800700be275403785b9138900660018013800e017c0cb800080070004001810718c5000e0008019155221041e88003000e0c440fe80128033008c49d91a10002001c0018023056a0c440f78cdd162a00a4309806100960064093826c8047000415a806f004307cc6314013800206a40f78161093602040134003800e000c0098021224e001a010c001002e01340ed81f302de059403e90131d96408c2cf819d08f60e7414280f7170a27ba00bc0c3063e0322009c003000e0c4400981d1016a000415a807d034236bc19388df01ba090c0798171204600ac022879102da056c2b083070c9a00d460840138026051c00080cf002700040038003056a07cc007c93b066e26ca006c0c3066a010a004c0310181000e0048007001a02dc19c8043064a032401c8002801b0084004c001000e004c016800905f2001c0098009002e0c440a38001015200342b58613079e30f486e80ab2072066c2cc81f7001d00360008e99004600346638beb108243bc0554009800204dc6318001006e04dc0099103000204dc8ec80090be200bc0af905f0c46001c1888e7d0ade01443dc8de12252244c48684d3155a217c3ed83e9061e114c090882100b242b2028c001026e00242f8831102be39f415a86dd01fe0144289805908a6104c7ed8aa10dad01661ce81dd0e5a3712028c001026e002415a8841187a0404184903900f2389c1ef82ec806f00040098007006e00b60168cda806f001c18880371c6e001c1888037028e00040bf816d0046166c2ce849521dd00de00080a902be39f401b865103260a24420829500e900de0d880ac8027014402c80371c6e051c14b856118aa1a9c009805d0d020cb4143864a80b300dc02d8059028d017e49d832513110176000884122362af42198271153501660bf816d00b1016e01b8e3680b300042ae80230102003404e4051806e051c01cc157000100de000806f026e318a00ec00100fa0ae400e4035807200d40fd400b800215ac17f802a800f) (q (ReplayFast.packedGroup 3 0x2eac2f8801d0b46126c0084001801e004c002800700060034005800903b617c43d385a311fe11ec56087bb073a00040c282e713dd004e001800d0032346a002cd1b003600540028003003e00f402b80210dc243b4009801704a5008600282d68037005400d802118c5005600289fd0de227ba005c00300160052004c00703b62eaa002c0050006002468d40019e560002010c1170001007e193800080370594000401983e6000200bc0d10001004675b8000801f01f4000400d856e0002004c00102961e4415b807d1d96408c22085d7187242cc3f18ad4800b001404c8009000a00f40974005800a443c000800f0006) (ReplayFast.packedGroup 0 0x154087808f1a36004c00280070006003c000801f03b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444153 : (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) p2444153).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  intro h44 h51 h52 h58 h59 h61 h64 h107 h112 h115 h122 h125 h128
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u43 := (R (R (R Z4126 u51 51) u107 107) u115 115)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1022,(R (R Z4156 u51 51) u115 115),Z1022,Z1022⟩,Z1552,(R u112 Z2356 112)⟩,⟨⟨(R Z468 u66 66),Z3593,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1187 u8 8),Z1701,Z2571⟩,⟨⟨(R u6 Z651 6),Z3860,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1366,(R u6 Z1915 6),Z2780⟩,⟨⟨(R u65 Z837 65),Z4065,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1456,(R u121 Z2109 121),(R Z2909 u128 128)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3388,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1057,Z1575,Z2380⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3663,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1215 u72 72),(R Z1743 u66 66),Z2689⟩,⟨⟨(R u7 Z691 7),Z3883,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u70 Z1951 70),Z2800⟩,⟨⟨Z882,Z4085,Z882,Z882⟩,Z1485,(R Z2168 u122 122),(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3488,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1099 70),Z1614,(R Z2434 u107 107)⟩,⟨⟨Z574,Z3746,Z574,Z574⟩,(R u121 Z1258 121),Z1838,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z4029,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1404,(R u71 Z1999 71),Z2835⟩,⟨⟨Z929,Z4104,Z929,Z929⟩,Z1510,(R (R u44 Z2249 44) u48 48),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨Z431,Z3545,Z431,Z431⟩,(R u71 Z1142 71),(R u1 Z1653 1),(R u57 Z2506 57)⟩,⟨⟨Z612,Z3824,Z612,Z612⟩,Z1309,(R Z1875 u5 5),Z2755⟩,⟨⟨(R Z786 u72 72),Z4047,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1420,(R u112 Z2054 112),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z987,Z4133,Z987,Z987⟩,Z1530,Z2313,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3341,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4160,Z1032,Z1032⟩,Z1561,Z2360⟩,⟨⟨(R Z473 u66 66),Z3610,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1193,Z1720,Z2583⟩,⟨⟨(R u70 Z664 70),Z3866,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1371,(R u6 Z1923 6),Z2784⟩,⟨⟨Z854,(R (R Z4071 u51 51) u115 115),Z854,Z854⟩,Z1462,Z2126,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1071 6),Z1581,(R u43 Z2395 43)⟩,⟨⟨Z528,Z3696,Z528,Z528⟩,(R u57 Z1225 57),Z1747,Z2693⟩,⟨⟨(R u7 Z700 7),Z4015,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1387,(R u7 Z1965 7),Z2804⟩,⟨⟨(R Z892 u66 66),Z4089,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1490,(R u43 Z2183 43),Z3087⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3498,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1105,Z1624,(R u112 Z2476 112)⟩,⟨⟨(R Z578 u108 108),Z3767,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1269,(R Z1847 u108 108),Z2736⟩,⟨⟨Z739,Z4033,Z739,Z739⟩,Z1408,(R u71 Z2004 71),Z2846⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4109,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1514,Z2287,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3564,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1150 71),(R u65 Z1673 65),(R u121 Z2523 121)⟩,⟨⟨Z619,Z3828,Z619,Z619⟩,(R Z1319 u122 122),Z1883,Z2759⟩,⟨⟨(R u1 Z802 1),Z4051,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1424,(R u57 Z2070 57),Z2886⟩,⟨⟨Z994,Z4137,Z994,Z994⟩,Z1534,(R Z2325 u125 125),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3375,Z161,Z161⟩,⟨Z1039,Z4164,Z1039,Z1039⟩,Z1565,Z2365⟩,⟨⟨(R u43 Z484 43),Z3616,(R u43 Z484 43),(R u43 Z484 43)⟩,Z1200,Z1725,(R Z2591 u122 122)⟩,⟨⟨(R u70 Z673 70),Z3875,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u70 Z1938 70),Z2788⟩,⟨⟨Z863,Z4075,Z863,Z863⟩,Z1471,Z2135,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3424,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1077 6),Z1585,(R u43 Z2401 43)⟩,⟨⟨Z554,Z3718,Z554,Z554⟩,(R u57 Z1232 57),(R (R (R Z1796 u67 67) u107 107) u115 115),(R Z2697 u115 115)⟩,⟨⟨(R u7 Z706 7),Z4019,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1391,(R u7 Z1977 7),Z2809⟩,⟨⟨(R Z897 u66 66),Z4095,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1494,(R u44 (R u43 Z2227 43) 44),(R (R Z3102 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3510,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),(R Z1635 u128 128),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z590,Z3780,Z590,Z590⟩,(R Z1293 u58 58),(R Z1851 u108 108),Z2745⟩,⟨⟨(R u112 Z769 112),Z4037,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1412,Z2023,(R Z2855 u115 115)⟩,⟨⟨Z962,Z4114,Z962,Z962⟩,Z1519,(R Z2301 u61 61),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨Z451,Z3570,Z451,Z451⟩,(R u71 Z1156 71),(R u65 Z1681 65),Z2541⟩,⟨⟨(R Z628 u69 69),Z3835,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1344 u59 59),Z1890,Z2764⟩,⟨⟨(R u65 Z821 65),(R (R Z4057 u51 51) u115 115),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1428,(R u57 (R u43 Z2078 43) 57),Z2895⟩,⟨⟨Z999,Z4148,Z999,Z999⟩,Z1539,Z2329,(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3382,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1048,Z1570,(R u112 Z2369 112)⟩,⟨⟨Z503,Z3641,Z503,Z503⟩,(R Z1210 u72 72),Z1733,Z2685⟩,⟨⟨(R u70 Z679 70),Z3879,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1379,(R u70 Z1946 70),Z2793⟩,⟨⟨Z875,Z4079,Z875,Z875⟩,(R Z1479 u125 125),Z2161,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3445,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1091 70),(R Z1610 u64 64),(R u112 Z2416 112)⟩,⟨⟨Z564,Z3733,Z564,Z564⟩,(R u121 Z1251 121),Z1812,Z2707⟩,⟨⟨(R u71 Z721 71),Z4025,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1395,(R u71 Z1991 71),Z2821⟩,⟨⟨(R (R Z921 u3 3) u51 51),Z4099,(R (R Z921 u3 3) u51 51),(R (R Z921 u3 3) u51 51)⟩,Z1500,(R u44 Z2237 44),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z417,Z3519,Z417,Z417⟩,(R u7 Z1127 7),(R Z1639 u128 128),(R u57 Z2493 57)⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1301,Z1863,(R Z2751 u125 125)⟩,⟨⟨Z777,Z4043,Z777,Z777⟩,Z1416,(R u112 Z2045 112),Z2862⟩,⟨⟨(R Z977 u52 52),Z4119,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1525,Z2306,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z459,Z3579,Z459,Z459⟩,Z1170,Z1687,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u6 Z642 6),Z3841,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1355,(R Z1901 u69 69),Z2768⟩,⟨⟨(R u65 Z830 65),Z4061,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1451 u61 61),(R u121 Z2096 121),Z2904⟩,⟨⟨Z1003,Z4152,Z1003,Z1003⟩,Z1544,Z2346,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1025 u5 5),(R (R Z4157 u51 51) u115 115),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1553,(R u112 Z2357 112)⟩,⟨⟨(R Z469 u66 66),Z3595,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1189 u8 8),Z1707,Z2577⟩,⟨⟨(R u6 Z653 6),Z3861,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1368,(R u6 Z1918 6),Z2781⟩,⟨⟨Z840,Z4066,Z840,Z840⟩,Z1457,(R Z2112 u107 107),(R Z2910 u128 128)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3390,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1063 6),Z1576,Z2382⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3684,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,Z1216,(R Z1744 u66 66),Z2690⟩,⟨⟨(R u7 Z694 7),Z3884,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,Z1952,Z2801⟩,⟨⟨Z884,Z4086,Z884,Z884⟩,Z1486,(R (R Z2169 u108 108) u122 122),(R (R Z3050 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3489,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),Z1616,(R u112 Z2463 112)⟩,⟨⟨(R Z575 u108 108),Z3749,(R Z575 u108 108),(R Z575 u108 108)⟩,(R u121 Z1260 121),Z1841,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z4030,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1405,(R u71 Z2000 71),Z2836⟩,⟨⟨Z935,Z4106,Z935,Z935⟩,Z1511,Z2276,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨Z433,Z3546,Z433,Z433⟩,(R u71 Z1144 71),(R u1 Z1656 1),(R Z2511 u51 51)⟩,⟨⟨Z613,Z3825,Z613,Z613⟩,Z1312,Z1879,Z2756⟩,⟨⟨Z792,Z4048,Z792,Z792⟩,Z1421,(R Z2060 u72 72),(R Z2883 u64 64)⟩,⟨⟨Z988,(R (R Z4134 u51 51) u115 115),Z988,Z988⟩,Z1531,Z2315,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3352,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4161,Z1034,Z1034⟩,Z1562,Z2361⟩,⟨⟨Z474,Z3613,Z474,Z474⟩,Z1194,Z1721,Z2586⟩,⟨⟨(R u70 Z667 70),Z3868,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1372,(R u6 Z1924 6),Z2785⟩,⟨⟨Z856,Z4072,Z856,Z856⟩,Z1465,(R u44 Z2128 44),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3413,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1073 6),Z1582,Z2396⟩,⟨⟨(R u44 Z540 44),Z3708,(R u44 Z540 44),(R u44 Z540 44)⟩,(R u57 Z1226 57),(R u43 Z1751 43),(R Z2694 u115 115)⟩,⟨⟨(R u7 Z701 7),Z4016,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1388,(R u7 Z1967 7),Z2805⟩,⟨⟨(R Z894 u66 66),Z4090,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1491,(R (R u43 Z2196 43) u59 59),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3500,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1110,Z1625,(R (R u112 (R Z2482 u108 108) 112) u128 128)⟩,⟨⟨(R Z579 u108 108),Z3775,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1274,Z1848,Z2738⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z4034,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1409,Z2005,Z2847⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4110,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,Z1516,Z2289,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3566,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),(R u65 Z1675 65),(R u121 Z2531 121)⟩,⟨⟨Z622,Z3829,Z622,Z622⟩,(R Z1320 u122 122),Z1884,Z2760⟩,⟨⟨(R u1 Z804 1),Z4052,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1425,(R u57 Z2072 57),Z2888⟩,⟨⟨Z995,Z4138,Z995,Z995⟩,Z1535,(R Z2326 u125 125),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3376,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1041,Z4165,Z1041,Z1041⟩,Z1566,(R u112 Z2366 112)⟩,⟨⟨(R u43 Z490 43),Z3619,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1202,Z1727,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3876,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1376,(R u70 Z1940 70),Z2790⟩,⟨⟨(R Z868 u2 2),Z4076,(R Z868 u2 2),(R Z868 u2 2)⟩,(R Z1476 u125 125),(R Z2142 u58 58),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3427,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1079,Z1586,(R u112 Z2410 112)⟩,⟨⟨Z556,Z3719,Z556,Z556⟩,(R u57 Z1234 57),(R (R (R Z1797 u67 67) u107 107) u115 115),(R Z2698 u115 115)⟩,⟨⟨(R u71 Z714 71),Z4020,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1392,(R u7 Z1978 7),Z2814⟩,⟨⟨Z898,(R (R Z4096 u51 51) u115 115),Z898,Z898⟩,Z1496,(R u44 (R u43 Z2231 43) 44),(R (R (R Z3104 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3512,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1122 7),(R Z1636 u128 128),(R (R u112 (R Z2486 u108 108) 112) u128 128)⟩,⟨⟨Z593,Z3783,Z593,Z593⟩,(R Z1294 u58 58),Z1852,(R Z2747 u125 125)⟩,⟨⟨Z771,Z4039,Z771,Z771⟩,Z1413,(R (R Z2033 u8 8) u48 48),(R Z2857 u115 115)⟩,⟨⟨(R Z973 u52 52),Z4116,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1520,(R Z2302 u61 61),Z3211⟩⟩,⟨⟨⟨Z453,Z3572,Z453,Z453⟩,Z1158,(R u65 Z1682 65),Z2548⟩,⟨⟨Z633,Z3837,Z633,Z633⟩,(R Z1345 u59 59),Z1892,Z2765⟩,⟨⟨(R u65 Z824 65),Z4058,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1431,(R u57 (R u43 Z2080 43) 57),Z2897⟩,⟨⟨Z1000,Z4149,Z1000,Z1000⟩,Z1540,Z2335,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3384,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1571,(R u112 Z2371 112)⟩,⟨⟨Z506,Z3645,Z506,Z506⟩,(R Z1212 u72 72),Z1736,Z2686⟩,⟨⟨Z682,Z3880,Z682,Z682⟩,Z1380,(R u70 Z1947 70),Z2794⟩,⟨⟨Z876,Z4081,Z876,Z876⟩,(R Z1480 u125 125),(R (R Z2164 u108 108) u122 122),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3446,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1093 70),(R Z1611 u64 64),(R u112 Z2418 112)⟩,⟨⟨Z565,Z3735,Z565,Z565⟩,(R u121 Z1252 121),Z1828,Z2712⟩,⟨⟨(R u71 Z723 71),(R (R Z4026 u51 51) u115 115),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1400,(R u71 Z1993 71),(R Z2829 u51 51)⟩,⟨⟨(R (R Z924 u3 3) u51 51),Z4100,(R (R Z924 u3 3) u51 51),(R (R Z924 u3 3) u51 51)⟩,Z1502,(R u44 Z2238 44),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z421,Z3521,Z421,Z421⟩,(R u7 Z1129 7),Z1640,(R u57 Z2496 57)⟩,⟨⟨(R Z602 u5 5),Z3816,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,Z1866,(R Z2752 u125 125)⟩,⟨⟨(R u112 Z778 112),Z4044,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1417,(R u112 Z2048 112),Z2863⟩,⟨⟨Z981,Z4120,Z981,Z981⟩,Z1526,Z2307,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z460,Z3585,Z460,Z460⟩,Z1176,Z1693,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u6 Z644 6),Z3854,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1356,Z1905,Z2770⟩,⟨⟨(R u65 Z832 65),Z4062,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1453 u61 61),(R u121 Z2098 121),(R Z2906 u128 128)⟩,⟨⟨Z1004,(R (R Z4153 u51 51) u115 115),Z1004,Z1004⟩,Z1547,Z2348,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1027 u5 5),Z4158,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1555,(R u112 Z2358 112)⟩,⟨⟨(R Z471 u66 66),Z3596,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1190,Z1710,Z2579⟩,⟨⟨Z656,Z3862,Z656,Z656⟩,Z1369,(R u6 Z1920 6),Z2782⟩,⟨⟨Z845,Z4068,Z845,Z845⟩,Z1459,Z2117,(R Z2911 u128 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3403,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1067 6),Z1578,(R u43 Z2393 43)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3689,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1220 57),(R Z1745 u66 66),Z2691⟩,⟨⟨(R u7 Z695 7),Z3885,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,Z1958,Z2802⟩,⟨⟨Z886,Z4087,Z886,Z886⟩,Z1487,(R u44 (R u43 Z2171 43) 44),Z3052⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3491,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1102 70),Z1619,(R u112 Z2465 112)⟩,⟨⟨(R Z576 u108 108),Z3756,(R Z576 u108 108),(R Z576 u108 108)⟩,(R u121 Z1261 121),Z1844,Z2729⟩,⟨⟨(R u71 Z732 71),Z4031,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1406,(R u71 Z2002 71),Z2840⟩,⟨⟨(R (R Z947 u67 67) u115 115),(R (R Z4107 u51 51) u115 115),(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1512,Z2280,Z3204⟩⟩,⟨⟨⟨Z437,Z3550,Z437,Z437⟩,(R u71 Z1146 71),(R u1 Z1659 1),(R u121 Z2519 121)⟩,⟨⟨Z616,Z3826,Z616,Z616⟩,(R Z1317 u122 122),Z1880,Z2757⟩,⟨⟨(R u1 Z795 1),Z4049,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1422,Z2064,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z990,Z4135,Z990,Z990⟩,Z1532,Z2317,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3372,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4162,Z1035,Z1035⟩,Z1563,Z2362⟩,⟨⟨Z477,Z3614,Z477,Z477⟩,Z1196,Z1722,(R Z2588 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3873,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1373,(R u6 Z1925 6),Z2786⟩,⟨⟨Z858,Z4073,Z858,Z858⟩,Z1466,(R u44 Z2130 44),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3415,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1074 6),Z1583,Z2398⟩,⟨⟨(R u44 Z542 44),Z3710,(R u44 Z542 44),(R u44 Z542 44)⟩,(R u57 Z1229 57),(R (R Z1769 u3 3) u51 51),(R Z2695 u115 115)⟩,⟨⟨(R u7 Z703 7),Z4017,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1389,(R u7 Z1968 7),Z2806⟩,⟨⟨(R Z895 u66 66),Z4091,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1492,(R u44 (R u43 Z2225 43) 44),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3501,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1116 7),Z1627,(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z580,Z3776,Z580,Z580⟩,(R Z1291 u58 58),(R Z1849 u108 108),Z2739⟩,⟨⟨Z766,Z4035,Z766,Z766⟩,Z1410,Z2011,(R Z2853 u115 115)⟩,⟨⟨Z951,Z4111,Z951,Z951⟩,Z1517,(R Z2297 u61 61),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨Z448,Z3568,Z448,Z448⟩,(R u71 Z1153 71),(R u65 Z1676 65),(R u121 Z2532 121)⟩,⟨⟨Z625,Z3830,Z625,Z625⟩,(R Z1321 u122 122),Z1886,Z2761⟩,⟨⟨(R u1 Z806 1),Z4054,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1426,(R u57 Z2074 57),Z2889⟩,⟨⟨Z996,Z4139,Z996,Z996⟩,Z1537,(R Z2327 u125 125),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3378,Z187,Z187⟩,⟨Z1043,Z4166,Z1043,Z1043⟩,Z1567,(R u112 Z2367 112)⟩,⟨⟨(R u43 Z493 43),Z3620,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1204,Z1730,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3877,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,(R u70 Z1941 70),Z2791⟩,⟨⟨Z872,Z4077,Z872,Z872⟩,(R Z1477 u125 125),Z2148,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3441,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1086 70),Z1587,(R u112 Z2411 112)⟩,⟨⟨Z558,Z3724,Z558,Z558⟩,(R u121 Z1246 121),(R (R (R Z1798 u67 67) u107 107) u115 115),Z2700⟩,⟨⟨(R u71 Z717 71),Z4021,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1393,Z1979,Z2815⟩,⟨⟨Z900,Z4097,Z900,Z900⟩,Z1497,(R u44 (R u43 Z2232 43) 44),Z3158⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3515,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),(R Z1637 u128 128),(R (R u112 (R Z2487 u108 108) 112) u128 128)⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,(R Z1295 u58 58),Z1857,(R Z2748 u125 125)⟩,⟨⟨(R u112 Z772 112),Z4041,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1414,(R u112 Z2042 112),(R Z2858 u115 115)⟩,⟨⟨(R Z975 u52 52),(R (R Z4117 u51 51) u115 115),(R Z975 u52 52),(R Z975 u52 52)⟩,Z1522,Z2303,Z3231⟩⟩,⟨⟨⟨Z454,Z3574,Z454,Z454⟩,Z1163,(R u65 Z1684 65),Z2551⟩,⟨⟨(R u6 Z635 6),Z3839,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1347 u59 59),Z1895,Z2766⟩,⟨⟨(R u65 Z826 65),Z4059,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1440,(R u57 Z2081 57),Z2898⟩,⟨⟨Z1001,Z4150,Z1001,Z1001⟩,Z1541,Z2337,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3385,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z1053 u69 69),Z1572,Z2372⟩,⟨⟨Z512,Z3651,Z512,Z512⟩,(R Z1213 u72 72),(R Z1741 u66 66),Z2687⟩,⟨⟨Z686,Z3881,Z686,Z686⟩,Z1381,(R u70 Z1949 70),Z2796⟩,⟨⟨Z878,Z4083,Z878,Z878⟩,Z1481,(R (R Z2166 u108 108) u122 122),(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z368,Z3456,Z368,Z368⟩,(R u70 Z1095 70),(R Z1612 u64 64),Z2422⟩,⟨⟨Z567,Z3737,Z567,Z567⟩,(R u121 Z1255 121),Z1831,Z2713⟩,⟨⟨(R u71 Z726 71),Z4027,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1402,(R u71 Z1994 71),(R Z2832 u51 51)⟩,⟨⟨Z925,Z4101,Z925,Z925⟩,Z1508,(R u44 Z2239 44),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z424,Z3524,Z424,Z424⟩,(R u7 Z1130 7),(R u1 Z1647 1),(R u57 Z2497 57)⟩,⟨⟨Z609,Z3817,Z609,Z609⟩,Z1306,Z1869,Z2753⟩,⟨⟨(R u112 Z781 112),Z4045,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1418,Z2049,Z2875⟩,⟨⟨Z984,Z4121,Z984,Z984⟩,Z1528,Z2309,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨Z463,Z3589,Z463,Z463⟩,Z1181,Z1696,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u6 Z648 6),Z3858,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1357,(R u6 Z1912 6),Z2771⟩,⟨⟨(R u65 Z834 65),Z4063,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1454 u61 61),(R u121 Z2100 121),(R Z2907 u128 128)⟩,⟨⟨Z1013,(R (R Z4154 u51 51) u115 115),Z1013,Z1013⟩,Z1549,(R Z2351 u48 48),Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3339,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1031,Z4159,Z1031,Z1031⟩,Z1558,(R u112 Z2359 112)⟩,⟨⟨(R Z472 u66 66),Z3602,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1191,(R Z1715 u2 2),Z2580⟩,⟨⟨(R u70 Z661 70),Z3864,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1370,(R u6 Z1921 6),Z2783⟩,⟨⟨Z847,Z4070,Z847,Z847⟩,Z1460,Z2124,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3408,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1069 6),Z1579,(R u43 Z2394 43)⟩,⟨⟨Z527,Z3690,Z527,Z527⟩,(R u57 Z1223 57),Z1746,Z2692⟩,⟨⟨(R u7 Z697 7),Z3886,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1386,(R u7 Z1962 7),Z2803⟩,⟨⟨Z889,Z4088,Z889,Z889⟩,Z1488,(R u44 (R u43 Z2177 43) 44),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z391,Z3495,Z391,Z391⟩,(R u70 Z1103 70),Z1621,(R u112 Z2470 112)⟩,⟨⟨(R Z577 u108 108),Z3763,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1263,(R Z1846 u108 108),Z2730⟩,⟨⟨Z735,Z4032,Z735,Z735⟩,Z1407,(R u71 Z2003 71),Z2841⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z4108,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1513,Z2283,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨Z440,Z3563,Z440,Z440⟩,(R u71 Z1148 71),(R u65 Z1670 65),(R u121 Z2522 121)⟩,⟨⟨Z618,Z3827,Z618,Z618⟩,(R Z1318 u122 122),Z1881,Z2758⟩,⟨⟨(R u1 Z798 1),Z4050,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1423,(R u57 (R u43 Z2067 43) 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z992,Z4136,Z992,Z992⟩,Z1533,(R Z2323 u125 125),Z3257⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3373,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1037,Z4163,Z1037,Z1037⟩,Z1564,Z2363⟩,⟨⟨(R u43 Z478 43),Z3615,(R u43 Z478 43),(R u43 Z478 43)⟩,Z1198,Z1724,(R Z2589 u122 122)⟩,⟨⟨(R u70 Z670 70),Z3874,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1374,(R u70 Z1935 70),Z2787⟩,⟨⟨Z860,Z4074,Z860,Z860⟩,Z1468,(R u44 Z2132 44),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3417,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1076 6),Z1584,(R u43 Z2399 43)⟩,⟨⟨(R u44 Z543 44),Z3716,(R u44 Z543 44),(R u44 Z543 44)⟩,(R u57 Z1231 57),Z1773,(R Z2696 u115 115)⟩,⟨⟨(R u7 Z704 7),Z4018,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1390,(R u7 Z1974 7),Z2808⟩,⟨⟨(R Z896 u66 66),Z4093,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1493,(R u44 (R u43 Z2226 43) 44),(R (R (R Z3101 u108 108) u122 122) u128 128)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3505,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1118 7),Z1634,(R (R u112 (R Z2484 u108 108) 112) u128 128)⟩,⟨⟨Z584,Z3778,Z584,Z584⟩,(R Z1292 u58 58),(R Z1850 u108 108),Z2742⟩,⟨⟨Z768,Z4036,Z768,Z768⟩,Z1411,Z2017,(R Z2854 u115 115)⟩,⟨⟨Z952,Z4112,Z952,Z952⟩,Z1518,(R Z2299 u61 61),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z450,Z3569,Z450,Z450⟩,(R u71 Z1155 71),(R u65 Z1679 65),(R Z2537 u115 115)⟩,⟨⟨(R Z627 u69 69),Z3833,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1322,Z1889,Z2762⟩,⟨⟨(R u1 Z811 1),Z4056,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1427,(R u57 (R u43 Z2076 43) 57),Z2891⟩,⟨⟨Z998,(R (R Z4147 u51 51) u115 115),Z998,Z998⟩,Z1538,(R Z2328 u125 125),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3380,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1045,Z4167,Z1045,Z1045⟩,Z1569,(R u112 Z2368 112)⟩,⟨⟨(R Z495 u3 3),Z3635,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1207,Z1731,Z2684⟩,⟨⟨(R u70 Z677 70),Z3878,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1378,(R u70 Z1944 70),Z2792⟩,⟨⟨Z873,Z4078,Z873,Z873⟩,(R Z1478 u125 125),Z2152,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3443,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1089 70),(R Z1609 u64 64),(R u112 Z2412 112)⟩,⟨⟨Z559,Z3727,Z559,Z559⟩,(R u121 Z1249 121),Z1799,Z2704⟩,⟨⟨(R u71 Z720 71),Z4023,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1394,(R u71 Z1988 71),Z2820⟩,⟨⟨Z903,Z4098,Z903,Z903⟩,Z1499,(R u44 (R u43 Z2233 43) 44),Z3178⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3517,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1126 7),(R Z1638 u128 128),Z2488⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,Z1298,Z1860,(R Z2750 u125 125)⟩,⟨⟨(R u112 Z775 112),(R (R Z4042 u51 51) u115 115),(R u112 Z775 112),(R u112 Z775 112)⟩,Z1415,Z2043,Z2859⟩,⟨⟨(R Z976 u52 52),Z4118,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1523,Z2304,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨Z457,Z3575,Z457,Z457⟩,Z1168,(R u65 Z1685 65),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u6 Z638 6),Z3840,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1353,(R Z1900 u69 69),Z2767⟩,⟨⟨(R u65 Z828 65),Z4060,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1450 u61 61),(R u57 Z2083 57),Z2901⟩,⟨⟨Z1002,Z4151,Z1002,Z1002⟩,Z1543,Z2339,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3386,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1056 u69 69),Z1573,Z2374⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3661,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1214 u72 72),(R Z1742 u66 66),Z2688⟩,⟨⟨(R u7 Z688 7),Z3882,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1382,(R u70 Z1950 70),Z2797⟩,⟨⟨Z880,(R (R Z4084 u51 51) u115 115),Z880,Z880⟩,Z1482,(R (R Z2167 u108 108) u122 122),(R u121 Z3029 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3472,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1097 70),(R Z1613 u64 64),Z2424⟩,⟨⟨Z570,Z3739,Z570,Z570⟩,(R u121 Z1257 121),Z1837,Z2719⟩,⟨⟨(R u71 Z727 71),Z4028,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1403,(R u71 Z1997 71),Z2834⟩,⟨⟨Z926,Z4102,Z926,Z926⟩,Z1509,(R u44 Z2243 44),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z427,Z3534,Z427,Z427⟩,(R u71 Z1139 71),(R u1 Z1650 1),(R u57 Z2505 57)⟩,⟨⟨Z610,Z3823,Z610,Z610⟩,Z1307,(R Z1874 u5 5),Z2754⟩,⟨⟨(R u112 Z784 112),Z4046,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1419,(R u112 Z2051 112),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z986,Z4122,Z986,Z986⟩,Z1529,Z2311,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨Z466,Z3591,Z466,Z466⟩,(R Z1184 u8 8),Z1699,Z2570⟩,⟨⟨(R u6 Z650 6),Z3859,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1365,(R u6 Z1914 6),Z2776⟩,⟨⟨(R u65 Z835 65),Z4064,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1455,(R u121 Z2107 121),Z2908⟩,⟨⟨Z1019,(R (R Z4155 u51 51) u115 115),Z1019,Z1019⟩,Z1550,(R Z2355 u48 48),Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444153 ok2444153)
