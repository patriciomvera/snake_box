import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2441057 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 119858847760436) (lf 286739) (lf 286739)) (lf 7583703087) (lf 14832738501) (lf 139104127639781)) (node (node (lf 117659959279767) (lf 1917034) (lf 117659959279767) (lf 117659959279767)) (lf 1515577) (lf 121510330671253) (lf 2039929)) (node (lf 2885984291) (lf 139100906021037) (lf 51133398294557) (lf 3162383)) (node (lf 828759099802173576) (lf 125908377247941) (lf 129757741858980) (lf 3375461))) (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 16040714443) (lf 9298226494919463764140)) (node (node (lf 120409073901723) (lf 139654083887216) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 999917878962176198) (lf 141304224522429)) (node (lf 1351717) (lf 8523341871) (lf 1135028616763637916) (lf 3195179)) (node (lf 129205167055019) (lf 1646665) (lf 925737) (lf 3391859))) (node (node (node (lf 12013756563) (lf 119860189937736) (lf 12013756563) (lf 12013756563)) (lf 11363464596172608782372) (lf 5704933395) (lf 132507192090799)) (node (lf 12684861595) (lf 105016045559979) (lf 119311441764553) (lf 140203773386943)) (node (lf 125906229502117) (lf 1441185969646010416) (lf 140202699612319) (lf 3359035)) (node (lf 11611234469) (lf 972891882211803272) (lf 13355938164155175485482) (lf 3391869))) (node (node (node (lf 116558702747794) (lf 139652204838996) (lf 116558702747794) (lf 116558702747794)) (lf 846777897163456660) (lf 1744981) (lf 141303419363505)) (node (lf 6375596055) (lf 8389107771) (lf 12765561280206010400794) (lf 3219847)) (node (lf 100067236446375) (lf 8338874188302428700867) (lf 7181459523) (lf 3490133)) (node (lf 7449468971) (lf 981897982156300482) (lf 1941613) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 11216124826914795126824) (lf 1695823) (lf 139104127639725)) (node (node (lf 50031738724379) (lf 2080894) (lf 50031738724379) (lf 50031738724379)) (lf 3825655849) (lf 990909030104334484) (lf 17181909176)) (node (lf 6644097059) (lf 851282596235411612) (lf 68725718556701) (lf 3326223)) (node (lf 58827831894059) (lf 1630279) (lf 811079) (lf 3457383))) (node (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 8781650092566125297862) (lf 69826572574827)) (node (lf 981886983952629915) (lf 136901614297257) (lf 999917328870719638) (lf 140754468700348)) (node (lf 55528894308389) (lf 69823216705567) (lf 69825364451415) (lf 3457325)) (node (lf 1053944579064430763) (lf 119311039013063) (lf 7584129097) (lf 3539315))) (node (node (node (lf 3556941843) (lf 131954818023496) (lf 3556941843) (lf 3556941843)) (lf 11363464596172608667668) (lf 6107586627) (lf 140203773485231)) (node (lf 12684861589) (lf 103916399583387) (lf 119311374647496) (lf 140203706269886)) (node (lf 1026919682631049378) (lf 4765294659) (lf 1004422578034032798) (lf 3350935)) (node (lf 12685025453) (lf 58829979607107) (lf 130307900334283) (lf 3506557))) (node (node (node (lf 3691175955) (lf 128657222615126) (lf 3691175955) (lf 3691175955)) (lf 11437233557518980268054) (lf 51132995510293) (lf 1085498367919390896)) (node (lf 10671579287) (lf 68723570860077) (lf 121510733439179) (lf 3350935)) (node (lf 3288670245) (lf 55531042054213) (lf 15772442819) (lf 3490135)) (node (lf 11879702695) (lf 5167996997) (lf 68726792478797) (lf 1376296)))) (node (node (node (node (lf 1638537) (lf 102266795671606) (lf 1638537) (lf 1638537)) (lf 97318457409704) (lf 6375989319) (lf 139104396091597)) (node (node (lf 87421711769747) (lf 138553766936676) (lf 87421711769747) (lf 87421711769747)) (lf 8120639543) (lf 12617996333166656897094) (lf 68726792364093)) (node (lf 12013838499) (lf 1135011022027194524) (lf 121510733455517) (lf 3195163)) (node (lf 96218878664867) (lf 113812943986883) (lf 7449894951) (lf 3441003))) (node (node (node (lf 5570256915) (lf 125356808634426) (lf 5570256915) (lf 5570256915)) (lf 12148170899) (lf 132505178579145) (lf 69826572574767)) (node (lf 2214830107) (lf 136351858475176) (lf 5973401685) (lf 210015244632126)) (node (lf 99517145063587) (lf 140200551866551) (lf 69825364418639) (lf 3424565)) (node (lf 7315234859) (lf 114912455598217) (lf 8121098281) (lf 3424633))) (node (node (node (lf 5704491029) (lf 117661971955796) (lf 5704491029) (lf 5704491029)) (lf 103916265447589) (lf 14295916739) (lf 1144046262788145326)) (node (lf 1302559) (lf 102816351084699) (lf 52233044189267) (lf 141304224751857)) (node (lf 3691372583) (lf 13624713411) (lf 1859683) (lf 3522881)) (node (lf 15906349229) (lf 129206509478091) (lf 131407411962027) (lf 3408255))) (node (node (node (lf 47832447049751) (lf 139652339056726) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 12544200348022960848916) (lf 811091)) (node (lf 14966579351) (lf 8389107765) (lf 999920078253867210) (lf 3547567)) (node (lf 101716705222821) (lf 117111478853827) (lf 59930162520101) (lf 3440987)) (node (lf 12819226795) (lf 7315628109) (lf 68727060930605) (lf 136350717116456)))) (node (node (node (node (lf 1679533) (lf 119858981978166) (lf 1679533) (lf 1679533)) (lf 3691421747) (lf 14966989007) (lf 9298240007368016167116)) (node (node (lf 120407060603027) (lf 138554169589866) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 119311441748119) (lf 1711436585126035516)) (node (lf 15235080355) (lf 4228341791) (lf 139103053717661) (lf 3227941)) (node (lf 129204227498147) (lf 113263121064130) (lf 827465) (lf 3285391))) (node (node (node (lf 14161191059) (lf 138550948364346) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 1728595) (lf 8523735119)) (node (lf 6241394717) (lf 11584834534455804051498) (lf 66526426865737) (lf 1720444884026638398)) (node (lf 125906229436579) (lf 140200551833759) (lf 122610245099727) (lf 3408183)) (node (lf 7315234853) (lf 7969930299079227113608) (lf 59930565173291) (lf 3539321))) (node (node (node (lf 117108525670547) (lf 128657088397396) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 14430134419) (lf 141303419363565)) (node (lf 6375612447) (lf 846779546229620890) (lf 52232909905947) (lf 141304157634800)) (node (lf 100617059377319) (lf 14161600707) (lf 6778806307) (lf 3162443)) (node (lf 3288719399) (lf 120410416439491) (lf 1071986469458690218) (lf 3539327))) (node (node (node (lf 118209782210711) (lf 131956025983066) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552530070) (lf 121510330785941) (lf 1859795)) (node (lf 270365) (lf 68723570810909) (lf 999919527894007962) (lf 3244301)) (node (lf 6789194545579406164104) (lf 125908377182403) (lf 130307497681061) (lf 3211615)) (node (lf 16040583343) (lf 15906480331) (lf 132507057873125) (lf 102266661453876))))) (node (node (node (node (node (lf 141841429446674) (lf 1474612) (lf 141841429446674) (lf 141841429446674)) (lf 3288703017) (lf 15906480325) (lf 130307900350669)) (node (node (lf 2214780949) (lf 1966192) (lf 2214780949) (lf 2214780949)) (lf 3825655861) (lf 990910679573217476) (lf 206716306915384)) (node (lf 6644080675) (lf 139100906021021) (lf 68725718605901) (lf 3211535)) (node (lf 828759099802157192) (lf 954875284611965122) (lf 125909249589412) (lf 3457381))) (node (node (node (lf 1695903) (lf 136351656640566) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 14966972615) (lf 9298240007367613317292)) (node (node (lf 120409073868947) (lf 138555109113976) (lf 120409073868947) (lf 120409073868947)) (lf 991289) (lf 999917878962176150) (lf 139104127525053)) (node (lf 29139809902627) (lf 8523341855) (lf 1135028616360984732) (lf 3244331)) (node (lf 129205167022243) (lf 114912455614661) (lf 991305) (lf 3424627))) (node (node (node (lf 14161240211) (lf 1638472) (lf 14161240211) (lf 14161240211)) (lf 11363464596172608782356) (lf 6107619411) (lf 140203907735759)) (node (lf 14832345243) (lf 105016045559963) (lf 136903762043093) (lf 140754603065566)) (node (lf 810742502202319010) (lf 1441185969646010400) (lf 140202699579599) (lf 3391803)) (node (lf 12684992683) (lf 1663051) (lf 131407546245347) (lf 3416479))) (node (node (node (lf 116560313360530) (lf 119861129461846) (lf 116560313360530) (lf 116560313360530)) (lf 1499191) (lf 48933972369429) (lf 141303419347153)) (node (lf 6375858207) (lf 33539064504365) (lf 12765570287405265141786) (lf 3227907)) (node (lf 100067236438178) (lf 1613893) (lf 15772459235) (lf 3359063)) (node (lf 4228243495) (lf 1053955576194228418) (lf 62129722712165) (lf 116559507521576)))) (node (node (node (node (lf 13020446866) (lf 136351522422836) (lf 13020446866) (lf 13020446866)) (lf 132503030849709) (lf 6376005711) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 128658162139236) (lf 50031738707987) (lf 50031738707987)) (lf 466999) (lf 990910679573102740) (lf 140754200232120)) (node (lf 6644129827) (lf 1135011022429913260) (lf 12839352759550854397980) (lf 3375385)) (node (lf 58827831861283) (lf 5839069255) (lf 909383) (lf 3178857))) (node (node (node (lf 1812111379) (lf 116560715481146) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 114912858317001) (lf 8523751535)) (node (lf 981886983818403986) (lf 136901614280873) (lf 1777753) (lf 139104060407996)) (node (lf 55528894341157) (lf 69823216672815) (lf 52232909938719) (lf 3178801)) (node (lf 1053944578930204834) (lf 114912455614601) (lf 7584129065) (lf 3252619))) (node (node (node (lf 5704425491) (lf 136352864600136) (lf 5704425491) (lf 5704425491)) (lf 103916265447603) (lf 6107586579) (lf 1144046262788374734)) (node (lf 14832345237) (lf 105015911276715) (lf 136354006221000) (lf 141304359002361)) (node (lf 1368103) (lf 5033730115) (lf 1144036915530088606) (lf 3375425)) (node (lf 15906250925) (lf 12175256455500821782594) (lf 130307900334251) (lf 3539325))) (node (node (node (lf 3691241495) (lf 131955757547606) (lf 3691241495) (lf 3691241495)) (lf 11437260579666835849238) (lf 12544200349672429731908) (lf 9445818464107209818288)) (node (lf 12819095707) (lf 68723570860061) (lf 121510733373595) (lf 3416479)) (node (lf 97318121824421) (lf 11953868503918762827842) (lf 15772442787) (lf 3539287)) (node (lf 12819243183) (lf 6241755211) (lf 68726792478765) (lf 125355600674856)))) (node (node (node (node (lf 147339658756124) (lf 109963377180726) (lf 147339658756124) (lf 147339658756124)) (lf 131953275027628) (lf 7449862223) (lf 139104396091565)) (node (node (lf 102815008792731) (lf 139653278580836) (lf 102815008792731) (lf 102815008792731)) (lf 3825639465) (lf 12617996333166656897046) (lf 208915598770268)) (node (lf 15235063971) (lf 1564735) (lf 139103053766861) (lf 3244315)) (node (lf 102816082665643) (lf 118210990497987) (lf 1612349146315407398) (lf 3457387))) (node (node (node (lf 10134659219) (lf 128655343566906) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 114912791199944) (lf 8523735147)) (node (lf 1946378261) (lf 136351858458792) (lf 66526426882121) (lf 210015244501054)) (node (lf 125905424130211) (lf 140200551866543) (lf 69825364418591) (lf 3506485)) (node (lf 3288703013) (lf 119310502109321) (lf 7583899689) (lf 3449251))) (node (node (node (lf 5704687637) (lf 119860995244116) (lf 5704687637) (lf 5704687637)) (lf 103916265447573) (lf 14295916691) (lf 1144045712696787118)) (node (lf 2214846491) (lf 855787295844221098) (lf 52233044189259) (lf 141304291885304)) (node (lf 10846928735012546469922) (lf 14161584323) (lf 827491) (lf 3547567)) (node (lf 8707709976289488486564) (lf 120410282221763) (lf 131407411765419) (lf 3441023))) (node (node (node (lf 100615985488019) (lf 1785946) (lf 100615985488019) (lf 100615985488019)) (lf 105015642841239) (lf 119311307530437) (lf 811059)) (node (lf 14966841503) (lf 8389107757) (lf 999920078253867162) (lf 3383707)) (node (lf 97318121808009) (lf 125907571876035) (lf 7315693605) (lf 3490139)) (node (lf 16040452267) (lf 14027432139) (lf 68726792429645) (lf 138549740404776)))) (node (node (node (node (lf 13691617436) (lf 1490998) (lf 13691617436) (lf 13691617436)) (lf 3959857203) (lf 16040730831) (lf 9298240007368016167084)) (node (node (lf 120409073885339) (lf 139653681234026) (lf 120409073885339) (lf 120409073885339)) (lf 66524279119913) (lf 122610110881943) (lf 1711436585126035516)) (node (lf 12013887651) (lf 8523341883) (lf 1135028616763703500) (lf 3309861)) (node (lf 129205167038635) (lf 117661167575234) (lf 827433) (lf 3457393))) (node (node (node (lf 10403111059) (lf 139650460008506) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 5839167571) (lf 8523735087)) (node (lf 6241361941) (lf 11584834534455804051482) (lf 5973385289) (lf 141304358887647)) (node (lf 99517413531813) (lf 860289795624386718) (lf 140202699612375) (lf 3424567)) (node (lf 7315365933) (lf 936859236700815496) (lf 13355938164705535475786) (lf 3187075))) (node (node (node (lf 117110136283283) (lf 131955623329876) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 14698569923) (lf 132507192107217)) (node (lf 2080595991) (lf 855786745484361882) (lf 12765570287955625001034) (lf 3162371)) (node (lf 100617059360931) (lf 15235342531) (lf 876643) (lf 3375445)) (node (lf 7449485359) (lf 129206509461699) (lf 1071986469458493610) (lf 98967321215016))) (node (node (node (lf 100066162565266) (lf 136354072559706) (lf 100066162565266) (lf 100066162565266)) (lf 828762948696850582) (lf 121510599237829) (lf 1859763)) (node (lf 1319070) (lf 103916399665325) (lf 1810525) (lf 3260685)) (node (lf 828759099802173604) (lf 117111747322053) (lf 125909316706469) (lf 3318163)) (node (lf 8781505959783715651750) (lf 14027432133) (lf 139104396091627) (lf 109963242962996))))) (node (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 7583703085) (lf 15906611405) (lf 130307900350637)) (node (node (lf 10330573028832359645192) (lf 2031736) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 3825655861) (lf 990910679573217428) (lf 141303956054201)) (node (lf 2886000675) (lf 139100905971885) (lf 68725718605853) (lf 3244303)) (node (lf 1400875) (lf 1026932878649893058) (lf 1062975421309026468) (lf 3539301))) (node (node (node (lf 1695919) (lf 138550679928886) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 16040714439) (lf 1957999)) (node (node (lf 837756402579759250) (lf 139654620758136) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974313) (lf 972895731106496662) (lf 140754468831452)) (node (lf 55528894275619) (lf 69823216705591) (lf 1826911) (lf 3260715)) (node (lf 837765199746654370) (lf 119310502125765) (lf 991273) (lf 3473779))) (node (node (node (lf 7748434236364146507923) (lf 125357748158536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11363446580124630417428) (lf 5839151171) (lf 140203907735727)) (node (lf 10805813397) (lf 103916399648939) (lf 136903762043081) (lf 140754603065534)) (node (lf 1026915284316102818) (lf 1441184869865881632) (lf 140202699579551) (lf 3440955)) (node (lf 15906218155) (lf 58829979623499) (lf 131407546245323) (lf 3441021))) (node (node (node (lf 116560313417877) (lf 1753174) (lf 116560313417877) (lf 116560313417877)) (lf 11437260579666835947558) (lf 51132995624981) (lf 1153054011731837136)) (node (lf 12819112095) (lf 33539064504349) (lf 122610379350219) (lf 3260675)) (node (lf 1384489) (lf 55531042021443) (lf 15369789635) (lf 3408215)) (node (lf 7449600047) (lf 1053962173263995074) (lf 68727060930667) (lf 117659019165736)))) (node (node (node (node (lf 1122313) (lf 138550545711156) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 6375989323) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 131956697071716) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8120639543) (lf 1761367) (lf 16711876792)) (node (lf 11208532131) (lf 1135011022429913244) (lf 121510733455565) (lf 3490073)) (node (lf 10994520702001000833058) (lf 5839052867) (lf 909351) (lf 3359083))) (node (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 12550840499) (lf 132505178595533) (lf 7584211023)) (node (lf 981886983952621714) (lf 101717040857256) (lf 48934106603593) (lf 2089087)) (node (lf 10773348923201055662114) (lf 105015911309487) (lf 69825364451407) (lf 3375413)) (node (lf 1417261) (lf 119310502125705) (lf 8121000009) (lf 3375481))) (node (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 101716973740197) (lf 14430150867) (lf 1144046262788374702)) (node (lf 14832607389) (lf 105015911276699) (lf 136354006204616) (lf 141304359002353)) (node (lf 3691323431) (lf 6644392003) (lf 1144036915530023070) (lf 3408193)) (node (lf 12684992677) (lf 113813212455107) (lf 130307900137643) (lf 3359103))) (node (node (node (lf 5838921751) (lf 136353804124246) (lf 5838921751) (lf 5838921751)) (lf 101717107957927) (lf 12544200349672429731860) (lf 1153054011731607728)) (node (lf 14966579355) (lf 4094074925) (lf 122610245001371) (lf 3449251)) (node (lf 101716168335525) (lf 11953940561512800755778) (lf 1053967672365564066) (lf 3359067)) (node (lf 16040468655) (lf 7315497035) (lf 68727060930661) (lf 128654135607336)))) (node (node (node (node (lf 1417373) (lf 116560447045686) (lf 1417373) (lf 1417373)) (lf 131953275027624) (lf 14027448523) (lf 139104127590605)) (node (node (lf 120407194837147) (lf 131957099724906) (lf 120407194837147) (lf 120407194837147)) (lf 466997) (lf 12617969311018801217558) (lf 208915598770236)) (node (lf 11476983971) (lf 4228341815) (lf 139103053766813) (lf 3277083)) (node (lf 129204361732267) (lf 118211393167559) (lf 925797) (lf 3309933))) (node (node (node (lf 10403094675) (lf 131953878499386) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 131955422773452) (lf 69826438324303)) (node (lf 6241361947) (lf 1531963) (lf 5973401673) (lf 1720444884026638398)) (node (lf 99517413499043) (lf 140200551866527) (lf 12913148743045081579550) (lf 3522869)) (node (lf 7315267629) (lf 119311039013001) (lf 13282196226605524254760) (lf 3473785))) (node (node (node (lf 46732801187861) (lf 1736788) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 14698602707) (lf 1974385)) (node (lf 2214846487) (lf 855787295844221082) (lf 52233044189211) (lf 141304291885296)) (node (lf 96218610196643) (lf 15235326147) (lf 7181475939) (lf 3178821)) (node (lf 1433647) (lf 129206375243971) (lf 129207851638955) (lf 3473791))) (node (node (node (lf 118208171532435) (lf 125358956118106) (lf 118208171532435) (lf 118208171532435)) (lf 105015642742935) (lf 119311307530389) (lf 679987)) (node (lf 8191210140627843104918) (lf 8389107741) (lf 999920078253801626) (lf 3178765)) (node (lf 101716168319113) (lf 117111747289283) (lf 13134568224772871192612) (lf 3277149)) (node (lf 12819226791) (lf 13758980293) (lf 68726792429613) (lf 139649252048936)))) (node (node (node (node (lf 385055) (lf 125356540198966) (lf 385055) (lf 385055)) (lf 3557187619) (lf 13893198023) (lf 8855504637150434525356)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 122609976631447) (lf 141304224653533)) (node (lf 15235113123) (lf 4228309023) (lf 995415378645057692) (lf 3162407)) (node (lf 102816082649251) (lf 117661570236615) (lf 991345) (lf 3482023))) (node (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (lf 6863008549520194945170) (lf 6107603027) (lf 140203907735787)) (node (lf 6241624093) (lf 11584825526706189451290) (lf 8120901717) (lf 141304358887615)) (node (lf 125905692598437) (lf 1144019321196232862) (lf 122610245099679) (lf 3506487)) (node (lf 90673421238059478307651620) (lf 972888033719779464) (lf 13355938164705535475754) (lf 3219847))) (node (node (node (lf 117110136348821) (lf 136353669906516) (lf 117110136348821) (lf 117110136348821)) (lf 828761849185206420) (lf 14698569875) (lf 132507192107185)) (node (lf 4228112411) (lf 1548349) (lf 12765570287955625000986) (lf 3187075)) (node (lf 95668787273890) (lf 14161633475) (lf 811075) (lf 3391829)) (node (lf 3154468903) (lf 129207314800843) (lf 1062978719843958954) (lf 100066832859176))) (node (node (node (lf 117658348609682) (lf 139652607492186) (lf 117658348609682) (lf 117658348609682)) (lf 855785096552431766) (lf 121510599237781) (lf 1728691)) (node (lf 1319068) (lf 103916399665309) (lf 51133398294605) (lf 3293453)) (node (lf 792726454291169416) (lf 125907840344261) (lf 130307497435301) (lf 3342687)) (node (lf 1450033) (lf 14832771277) (lf 132507057873101) (lf 116560312827956))))) (node (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (lf 7583703081) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 1269787) (lf 2064508) (lf 1269787) (lf 1269787)) (lf 66524279136309) (lf 972894631594852500) (lf 17181909208)) (node (lf 3422871587) (lf 139100905971869) (lf 68725718556749) (lf 3260687)) (node (lf 58827831877675) (lf 1026937276964839618) (lf 129757741613220) (lf 3424615))) (node (node (node (lf 13825851550) (lf 139650191573046) (lf 13825851550) (lf 13825851550)) (lf 3959840803) (lf 16040845519) (lf 7584211051)) (node (node (lf 981871590655615122) (lf 139654889193596) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 999917878962077846) (lf 140754468831420)) (node (lf 29140078370853) (lf 69823216705583) (lf 52232909938767) (lf 3309867)) (node (lf 1053937981860438178) (lf 110514274869385) (lf 598057) (lf 3506547))) (node (node (node (lf 1220629) (lf 128656283091016) (lf 1220629) (lf 1220629)) (lf 11363464594523139899412) (lf 5839151123) (lf 140203773485263)) (node (lf 14832378013) (lf 103916399648923) (lf 136903762026697) (lf 140754602934462)) (node (lf 1026919682362613922) (lf 1597507) (lf 1144036915530088654) (lf 3522875)) (node (lf 11879686309) (lf 58829979639883) (lf 131407546245291) (lf 3473789))) (node (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 11437260579666835947542) (lf 51133264076821) (lf 1153054011731837104)) (node (lf 14966595743) (lf 68723570860085) (lf 122610379350171) (lf 3326211)) (node (lf 2751782949) (lf 46734412161093) (lf 15369789603) (lf 3424599)) (node (lf 11879702699) (lf 1679437) (lf 68726792478821) (lf 119858042454056)))) (node (node (node (node (lf 1376393) (lf 139650057355316) (lf 1376393) (lf 1376393)) (lf 132503030833321) (lf 7449731147) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 136354743648356) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 3825655849) (lf 47834326425623) (lf 2072701)) (node (lf 11476967587) (lf 1135011022429847708) (lf 139103053766869) (lf 3162395)) (node (lf 10994736874783114616866) (lf 5839118407) (lf 7449894983) (lf 3391851))) (node (node (node (lf 3422740499) (lf 1523770) (lf 3422740499) (lf 3422740499)) (lf 12148170915) (lf 132505178595529) (lf 7584210991)) (node (lf 1286173) (lf 136351858475188) (lf 66526426882133) (lf 210015244632158)) (node (lf 95119098552483) (lf 105015911309471) (lf 69825364451359) (lf 3391797)) (node (lf 3020251173) (lf 119311039013061) (lf 6778593321) (lf 3408249))) (node (node (node (lf 3557007381) (lf 139651399532616) (lf 3557007381) (lf 3557007381)) (lf 103915996995733) (lf 14698586323) (lf 1080995317913600174)) (node (lf 8117414157133615939732) (lf 105015911211163) (lf 1794139) (lf 141304358969585)) (node (lf 3691307043) (lf 13356277955) (lf 1144036915261587614) (lf 3440961)) (node (lf 15906218149) (lf 120410416455883) (lf 131407411962059) (lf 3383707))) (node (node (node (lf 47832446984211) (lf 138552827412566) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957911) (lf 12544182333624451366932) (lf 1153054011597390000)) (node (lf 12819095703) (lf 4094074909) (lf 120410684874907) (lf 3514795)) (node (lf 92919941079177) (lf 112713432342723) (lf 1876069) (lf 3391835)) (node (lf 11745452199) (lf 6241755205) (lf 68727060930637) (lf 131952670539816)))) (node (node (node (node (lf 1679517) (lf 117659958689846) (lf 1679517) (lf 1679517)) (lf 1466419) (lf 14027448519) (lf 139104127590573)) (node (node (lf 102814874558611) (lf 136355146301546) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 12617996333166656798742) (lf 208915598639164)) (node (lf 12013854883) (lf 4228341807) (lf 139103053717709) (lf 3178789)) (node (lf 102815948431523) (lf 118211393151171) (lf 991333) (lf 3342701))) (node (node (node (lf 12013707411) (lf 136351925076026) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 131955422757064) (lf 69826438324271)) (node (lf 2214830101) (lf 34638576050203) (lf 8120901719) (lf 1720444884026638398)) (node (lf 125905692565667) (lf 140200551833775) (lf 12913288357382577569822) (lf 3359031)) (node (lf 4094009381) (lf 972891882211819716) (lf 1925227) (lf 3506553))) (node (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 14430134467) (lf 13577312605488510795824)) (node (lf 4228128799) (lf 855787295844155546) (lf 51133398278171) (lf 141304291852528)) (node (lf 100616656707747) (lf 13624729795) (lf 6778806339) (lf 3342661)) (node (lf 3288719403) (lf 129207314784459) (lf 1071986469458690250) (lf 3506559))) (node (node (node (lf 118209782145171) (lf 128657491050586) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530086) (lf 121510330785989) (lf 203416228479026)) (node (lf 270367) (lf 68723570810925) (lf 990912328639266970) (lf 3195149)) (node (lf 101716705222793) (lf 125907840311491) (lf 130307497681093) (lf 3342685)) (node (lf 16040452263) (lf 14832738507) (lf 110016382146554406048989228) (lf 100067638165556)))) (node (node (node (node (lf 148439304618014) (lf 128655075131446) (lf 148439304618014) (lf 148439304618014)) (lf 3557187603) (lf 14966972619) (lf 9298240007368015970476)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 466985) (lf 122609976533143) (lf 141304224653501)) (node (lf 8338730055520019054755) (lf 8523341879) (lf 1135028616763703452) (lf 3162411)) (node (lf 129204361715875) (lf 117661570228418) (lf 925769) (lf 3359091))) (node (node (node (lf 14161207443) (lf 117661166649416) (lf 14161207443) (lf 14161207443)) (lf 1482805) (lf 5704933443) (lf 132507192090831)) (node (lf 10537361557) (lf 11584834533905444192282) (lf 8120901705) (lf 141304358756543)) (node (lf 125906229469349) (lf 1144019320927797406) (lf 140202699612367) (lf 3522871)) (node (lf 11879686315) (lf 972891882211819656) (lf 13355929156955920744490) (lf 3375485))) (node (node (node (lf 98966516703378) (lf 138552693194836) (lf 98966516703378) (lf 98966516703378)) (lf 846776247694688404) (lf 8043744303020015894674) (lf 141303419363537)) (node (lf 6375596059) (lf 4094124085) (lf 12765570287955624935450) (lf 3195139)) (node (lf 100066833784994) (lf 15235375299) (lf 811043) (lf 3424597)) (node (lf 4228243499) (lf 129207314768067) (lf 1071985919098699946) (lf 102265856147496))) (node (node (node (lf 117659959222418) (lf 1867876) (lf 117659959222418) (lf 117659959222418)) (lf 855784546461073558) (lf 119311307415701) (lf 15168323762)) (node (lf 2617548835) (lf 139100906021045) (lf 68725718605909) (lf 3326221)) (node (lf 828755251310133384) (lf 125908377215173) (lf 129757741859012) (lf 3514795)) (node (lf 3288719401) (lf 15906513101) (lf 132507057873069) (lf 117659824472116))))))
set_option maxRecDepth 524288 in
private def p2441057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e743cd4a8986a215fa543c2310cfd2a1622684a092bf1d844af824295070c6c3584a818c560e2c4e986ae88bf0014004845e94ff099c48882648e0b1c1400f4a7d8c16289a53dc5e50d2529e600380a3145129de09085828f1b1e342de4a7586f215fa539c67d07be237c16884f894e3158c4554a6f8bc219a2536c2c50bb929ae173869694d30cc436246eb8dd61f043494a678c561aba532c9d90d2d298e3498a6193b21aba4b0c06712c1297e10c824094bb016c12f4a5b89861a1a52cca410cfd295e2e882da94ab19442eb4a53898a1a32528c0530489293e18f89d5149b0994525c7d30e771ecc39d47878f661e1a3aec75d08d9292625e8a4785461a0a522c6cb0d11290e3b4877f0e79290600280070ad928fe3b287c30f4128f621d838b06d21244475846a94770b7434b49d193a228aa51cc06d092528d651a8242946f10ec2354a358ec61cb2519c6290d5d28c622e80a4945f0aa413d4a2d85561a22515c43b08d928a61f184f8944f1b343534a258d9a1a923a8c56d0cfd1bc63788750944708841334a21854e08ac12c4a1f888a1b7250ec06d14370c541334a198bce1a5250bc2210ced1b7e3de86de8def1bdc00f4a158432099a4efc63313bd013e02782429323014c4c84a1385be0d0a508c29704360b7c12046f58dea004a507c2f1052e283634b89810d05282e21d8a0980a611b2470c29d0d051b7636e88e0940f0e2c2484a058bce1a4a461c8c30ebd280e1788696930f11544c346b586361ad2186c35107ea0e1a185c30d002a0c2a500c44f09e527fe35486a70a3226a24fec03d00f527ee1ff83fb0afd27e649183e093ef10041c149f5908627be26288648b6710041c345a993de16a43f085ab108916a62d985a90fd527ce2ca886693e327c43f7859f0fc127c62d385a1109127be44688490b5e1fba4f6c59913d7166c3f049e988aa13e427884a90076145405248e98a2a23a24f3c421082a19b24f2c679090d278e1b9858293c3073400d49df863e1ac24eec14b04f5276e34989d992aa1efa4b6c62b12d9275e31e892693ab0c7c35949d3929612423b3c7b30ecd274647584908ec71f3c3b149cf8ac619fa4e6c13f1397158c2fc85808e131df4374c01f0dd21c224e4c2e70575271e33d85d8938b0d3c1cc49c385fe1aaa4e0c0a305b526fe306801a937b18e435749bb85521a324dcc8c10d2d26de3318586936b178434a49b386fe15fa4d4c611135123064608730936323043af49af84660cc416a49698d8a25a436349ad83ea009a4d5c74d0e5f1f0c39749a98c26006a386c77f0e19269e261895a934b0dfc2c147b18c66164a39bc7370f9e1d2a376c6ed0f611cae395870f8f761c3a4d1c4ab0d0d2686079833e933f1acc20986b0933b115429d84f2933708b416a4703803e023c38187118f7a1c424ccc4c70d191f3639686f38de61f34359499785fe0b524cac2a70d11264e09f8580932310ec237498f84560a9c13c498d85c21a5a4c5c67713131cb43e7879e930f14e41ee84f8930b185c00d49838de61f3435749818f5e25fe3e187c092fb2554396497b89861a324bcc2a70d1925de262868692eb236439649738a4a128a4b8c53d095125be4b3824092db1bcc3e686b092d70f7c27c47358de21cd24b4c54512cb1914013475d92ca1d724b3c72f12cb1bac3d7868292c7255c34146ef8dde1d824b0c3890949257e3bf873292bb1f0c3ae495b85561a324acc6b112af1eb44aac7cf0f99254e29d84a892a30ae43a0c6f30e81253e30086a6929b131c343494b8ece1ecc3e949498ab619da4a3c4430a4e0e3c248491392261cba4a2c22b054e09ea392c7150f321c924a1c21b05ce09024a0c401003524fe066852107ee10142ee493d887a19da491c3f7124524ee22684c3094524e610c87cd0fa61bcc376872d0e961cec12183430106099a3acc7590f761d5249bc5830b02100c307801a926b160c2c08403070524ce21289289263068c2ef492f8aaa178c2de492d8aaa179c2dd492b8aaa179c46785bb0f1b1efc3e7878c925307e401349278d9e1b0a492c3f909ed248e1fc86a4924319f416384f2923f064c16b491d866a0ccc013491b8b2a220a48cc5670cfd245e32189158d9a1b0a489c7c30f5d2446038806f02a1243e02988028f131e743c4490d808e11b2485c46b06c615fa484c03d0cfd241e19a85450d91241602982429207033416a490185aa03cc27948ff814613ca47ec8f3110523ee2d4884291f3232444248f780da099a47ac14d04c923ae475876291e7165443f48f18a8223be29f802691db1bac397824291d71bcc3ad48e98a26006a473c30311ad23962ec85df03a2238e1fc801a8def1c0c370c0130dc21bda470c6db0005237e2b483df0bb9237600180130db61eec37a48db8f5a23663e7873691af1824303801a91ab0f7429f84f091a70c9435848d18bda233e1788694919b0da442148cb87220f641b048c98b2e21fa0a8c14f02a2231e001801f0dbe1ef438148c58e06007a461c69311831bb43e248bf86aa0d442eb48bd88ae116400548bb8b3a220a45cc379090d22de098825c916b0a3434148b38b3a2022457c8ad115e0a3409f82a10fb922c62ce885a896721942598842915f0a0412c88ad851a0a5c3fb48ab9156223c2ca889c9157165c2ce888c9153221442a84af10c9) (ReplayFast.packedGroup 6 0x1dce11083150512053413287378e6e0d023b7c4ad14791d260f38b1880271d2400940038e92000a00fc799003d1b9e3cc86e68dcb1e6437246e38f561b8a38cc7ab0e311c863de87208e3f1eec38f471d8f761c7237fc7b30dfd092e3e1824a8edb1f0c3b747438f861d0a37dc7cf0df51d4e3e7876c8e8f1d4c3a347698efe1dca394c77f0ed106f63ce81bc8cef1ea433b47078f4e19da37fc7a30ced1bee3cf8676837b1ca40de401f8e0e007a009c6ff00251be637c80128dcf1bec00940038dce000a372c6e500051b8e3718002960716742d287ef027e168c424837f0b0619e42b285670016016c244867b04be03342c381d1080a006a498c56b126124e6142893894b3010452c4a2988ba28a253cc45d14f12bae2b18b028f63156c3d84997845a265a55bc1c115d51c5e1fa8ab68db7154c2ae855f000604b436d87bb0e2d2c660df8212962f0334291894980320c423d0c7c30f42252258ac3dd0bad2c4e333841b0cdd2c461ee8428961f0a1447b47938f3a1e4a57fcaff0d052c362e684f696170904398c7b30e612c2629488528f1f1f0c3c74b078b4620f2582c37d0b0d2c0e30185d716030fd42bf4aff8f821eba57ec0ed05a92bee2fe85ff00352be60cd82d28e031c0400f4af7838a069a3bdc0bb04851bf6009877b0df92bd6294844309212bce2f2869495e325fc3b246df8dbe000a4e3c9c705a52bbe023824295db19d451c4aeb821e0522574c117022a0b4a573c67b0ac6159c572c1a705a52b8e4a58a388f831f0c3e0869495c30b5c11c81a695bf0fe430f4add8c661aba56dc1a305a52b661c984a495af0dcc2bf4ad587261282569c53b0d912b4622a867e959f165442d4acd8886214a565c37d0afd26fe16d82d30182239230dc60f137d186630c80190c3529660218a589593005c00a861c958f113c28786a914022b1627881d10182248c00d4ac381de03cc49d4abb8fd2220c444882f040e0c6c1a04ab983e6069a55ac5190a2e006a0bac17507812a3e00b80190611285e079833c9313097412c80c900c125a617088328d470ffc219465b851209b6110831504c903464c486cf12d22624367897701a21914562424b8f4219da068c9890d9e25dc013854506721b0c32d824b0d461b3c0688a1712ee1a24156826d0c161d8250bc6790d120aac40288bd0c1624f609985808d471b3c06886a30d120aac401426d944e19bc182821084971b3c2a280ef0672262448e897704da12a41cc835b0cfe24f4513824b0d1124f63058689055621064f68761908a169c3f540d193121b3c4bb823f01a214ec22a86c70d8624743228027067203bc13640d193121b3c4b4893d10822624367891d154e034425584c30d52289c27d860b10ea222c4188857087a156c10d80530ec211b249ec9890d9e18f4362891d158521063678a5b10811d863b0893d0efe1e9a420c9890d9e2104558899d8c8a0ccc36248418d9e25dc351868905020aa442049898a86245a420cabf0aa6285c2cc8829108210f416f805313122aea351c6cf12ee27b2068c6cf1586190c3228a8f047e123434486870502131432d8ab903a21a8c3058309018226740684a8f8436086455a40d18d021a3c068863d05ba2a3c43a888b00a6156c49e89899312090a55cc6a50cde03340e483088cb7196c55c4ac38d9e1b0c36285430a8a1a2434384c515860aa419d8ac583d6199c336861108652b0e11f82ad15830cdc0134abf843608644084abd889a130c2424ab988660ff43524ab5956a2ac6013891d15612ad6408802706722ac62a286c6951f1b343438a3f8b3227d2068c6430c8a2ac4068887f147e28945598a8f0d0e130c55a4a8f90da009c2268485151e122255ac4c70b3220fa547c4c10a8a271436380ef095128fe428885d0d0e131450bc599107909b654784a88257001c0048a8c81a318f443f85531562191432186250256217442c8027144a03442f0861113521a1c0578303018212ac415821b142e214c221826c942f23c44a3c4f309ea0d741f1412b8c7a154c321812b144a2acc308844f09122adc4d483c7818213da095c6250c7a190c5128ab51566191409583c709151e9650b8a3f14710f1e25583c70f07131c3a8c59910850f1e2f0889710f6009c4d480d1015e0c0c41b821b04db19dc3d287a10f3a1f0c3c987650b7616f44a383c5030e1d42095c6250c7a190c5128ab50cba18442f08ab10c8a0d8c4d480af060616641368687112e21ec41b80270436034433b87a50f3a1e0c3c985750b7616f409583c7078a1d460c486f68e031eec380426d86c608fc2398ab90f4a1e743c185750b360484136884b070a27b4344800700120d541548a8c84db11cc26383b306e21fc40c1817d055e055c136875095732aec2638ab9106d2aee4148ab9843619da55acab30c2210e4221848913522adc24280c109ee166455a4ab786a20f8a55ac87b098e2102559c0c913512ac636686cf11452abe36c86c2955b086c1204aab80ce1252554c6cb0d852a9e3678686954b1a4c4d8846a8ebf1ecc3af4aa3846619fa550c62b0d612a7e18f8a98953b0ab43464a9b8baa13e254cc21914060a0c54bc7c50e76099a39fc7530e7d28a6003803b14512a562ea82da952701040524a91845619fa547c399000e00241ad8a8d847a19fa545c22d139d09ce139867e8f37)) (q (ReplayFast.packedGroup 6 0x2f8616f82ba85cb086c172477b8c021aaa172c2e50ef52f7e1f886e08e431c840c74bdd86ae10741cc404f84360b940274bdb830a1762058c0b110052f06174869503620ae25bdc22116f52e461f984328163222405887e88dbf25fc53540b185261fa436f821b01620b9c439831b17221cb439a874112aa1f2c15d86b309aa29aa5c8c31b17222f0442a821b05ce2ab417182430246011c04587bf12aa1acc52d8b60811721cc10d82e7056a1ef453583f109f6141437c8abd16c2219435984430fa61f4437f87430576022c2ae86e2978321cc10d82e709fe29ac5e087c497b3276435946df8dbe22225ebc0db005a023a36fc6df099e02c43f4831b05321c0e10d82e712a21f143df87310e82255412182bb0d621acc4cf80b3005618ec06f870292a3086c1738a6b0d2a0fc44a88bd3016a02ec15d8bd584861cc43a24bd38a161b9c3ba4951843625425e8c5b9031d2f3e1bf8586979b0dfc2414bcb955a0b8c09188dc9793111c0168492978f0de42414bc384360b8c12186e700561c5404746df911202c418d87e90dbe0a6410d82e717861acc5e2cbc10fa52f0e10d82e701be0aec3a28bc18e62241236fc7e9099e2f0414c821b05ce18ec36f86b097831fa4267829304360b9c4e9899f0dbf1f4c3e8873112fe1d0c5d382e314d60aec28386df16f31c3c37a49d384360b9c00f87010e2a274c53586950a0e142437a895185c606c44a8872c93a7086c3e287bf0e621d0415d86df84362e9c121804d011d1106220804d08d9156629889d3137902c605888028aaf1aa4353861711d106262ac85570dbd02c60c482b50436222444387e901622154227850f078e1aa4562888505ba149414d8b3f16f21f4a058c8890fd2086c26782df052602c44824bbf8ac62ef6319888081630a4c16f831b04361cb4399872f0e822554377874d05760ae435886b306860d0406f81e1082602c41018701118a1ba437a87110efa023c29a80530962111c51583ef08dd2eee08a81a497731ce43e882670d6625ce0338972976f18042b18580976b10ec4384bb3862a209a5d8c08709e51c960478725031d2ebe26283c0975b15ac0cc85d8975710ec2494ba988761bfa5d3c21b05ca2e9602a824287db16f41f685c0973f16943f14b798e621bb41218683008e12ac2424ac58d521a9456284f2958f235c35343c78a1e1aa435281d1089e2b1c1e386010c2a006c06080c909ee12245b6c41f0e2d0f1e28786a90d4a07442278ac7078e032400d892309ee00d459c43c783a2113c28784850912131c201838500360d441e34189900606245c949a38aba157c46347cd8b4a1fa20c4cb6d10aa21cc21e87e9110e222410d82b505321f345bc887f00a6268c0c4872d0e661cbc37d86ef0e9a11b427d8b9f1747156c4404189887a086c12182dd129e22040c4846d0eb6156c37d41898436090c172852f0a5a13f426a821b048a090c09382dd0dc2253c4628881064e062431b82bf0d622e863a387d896f31fa410d8b790e5a154c37d4b9f8d521a9416e85fb15752de60948299043629423e6c88704361f3443f8053167e1f4c3988b78973b18ac4414b7984860b744a78b7894ef0d8c53b42e384360b8a5cdc75f08d510fe21f84410db92e66292806712752e5e22586e296db2db45c945618ac22e56224824a97271fa45c8c5a511092e3e3f985a511452e361508682971705a41a04b8993f610ca5c3c20706810b8e171812704812db652d8b6c93f318044fc8ab50d4927e630b85630d4e07340e185850bb217741bc842113f12e162b186010d4a1a9c2bf84011707033428e4b8190aa12b44214b7f92961aba5b6cb6d110e22244018b61056a086c3f4887310ca110c18d82df05261acc3e987d90e621bfc3788aad0aa22aec090860b0b012de65bc888096fb081c149834096f70c941334b798ab618cc12587d10d5d2dde228837906c12db65b6887e96eb156c4454b738cf609e25b6cb6116d91f363e687e896e3166c3fa4b6f811623725b6c8890fd21f344014b6b840e1dca001c36d00061d5a5b4c21b04952d9e12587d096cb1fc42cd888e8f9b0c6c3e687a296c7110c24942a185420a5c3ed47a385be1e8a5b0c88910e614a44324b5f844209925aec1950bb52d6e20c8423077d2d66005835b094926fe0d189be96af0ebc3344b5580da125a5a9c61b00362d461c08584969f07cc0fb811e969b068c57d85d896972bec2eb4b498bbe1e640d24b478846107c1b04b4581e202025a1c4b514712d06211839e966f2cdc59fc31b0d652cf659a88211466207a59dc6270b752ce607680a4966f27544084b1f963e22542f3888c966b0c943594b3380421942598c4270ca22cbe010854e965b15ac2a5c22f0cfd151e2a580230a8d2cae22885690cfd2ca6078807c897f221425f8842964f0dc41dc4b2596362212591c62711012c8614f828b0fb92c7e2f285ed11152c760368818963712dc43247bd8f7a20ba58cca3d0a42120a51ec4870196120a3e7c23108a619fa3d5c50d0f551f0e03b82788f7b1a5417388028f7706fc2ec47b386a20dd43d9448f891e09a23d9c5d70f32188a3bfc10f0efd1eae27285110f32006a3d4c25d04b607340a247a7889e0f7c1eb84e5070a120a3d1c21b052604a4120479f8ac6113c1bc879d87be0d823ccc5d7038a177a3bfc1c10285) (ReplayFast.packedGroup 6 0x92247fc45d11fd347609c825e9a370c8431d86b09a33280c68bc9b119010b8e27f82e29a2b0b8434a4d1380c2097a688c2f30681343e18f88f69a1b0f7c2784d0b86a619fa684c6510bb1341e12e8033131134161ad83989a070d6c1cf4d01836a0d0267fc0a305b12a962f28aa499fb13fc3494cfb8d0a060267cc0a309ed33de1aa838499eb0d5465c4cf384961ce447b4cf188862d9c6484909807e2422677c3bf18720f02676c60306ee175c212836099d70aa43444ce985fe08b4169448f8cea123a652cca504f5339e0d185dc99bf097412c80c919bd3396116825919c70bec17e801a99c308bc2b3825d04b216042c180c90806337e0e8801a99bb08e42f7c23b00150bae34986970bde0bac37a4cdb8556003a66cc09b019d1f5e264800f07751da63b487d6972f1134261848288931174207c45b0015079620280cd003506262248b96803f1db426d8c190d66103c06e802b0166079400f8705118a1c543718189011a089c1254cd786021a9a66ac6a90d4a0c0c4d44cd391ae0c1c3544cd18d62267c06c81db11891e5e00987970bed333e2b88c2a999b016c02e80a698a7113c6298a00999708641418264999319f413b827b01de01f2626c3c1189a0ef2663c03900c53316064805e99871fec2cf88089983189c4034cbf8d8e2ca413f4cbd8fb61fdc4048b6b0ff12e2e5c5882c888b081437b43498692111265dc0cd01860b5a65cc403070932de29486ae996b0fe41f14cb387ea0f82658c1c9042532be06080a4995b07040d24cab8c261a9a654c0c3014d329e12d825f0556051235bc53306461ada34dc2f10d35104624a8411092532960ec8278918323044a14ca38d9a1b12650c0e900f9327e24a814b00ce09fa64ec4fb140526f603c827e8a6314c44de4c7982ba07dc63c4c998886326264dc6330d61277603389dc993314a42494c978c4a176264ac31304f1324e19186f6992314a43594c8f8d9a1b1a646c4f1084e175a645c6470a7e1b2206cc0d701b21aca0f1c1eb042507660fa815c820f078c0ec40ff820e03fc12041d983b20d02014c02911b932263e9806d0e7609aa643c2ff04bd32162588a38990713fc34b4c81887a13fc23642ed85da09040d9c1b3068131fe31e86d898fb068416d4c7b8e3204b263cc1ef0bb131de0fc833e98eb068419982da98e70bc41a04c71834e0b62038c21905060c740388266974b0bbc5d24a1385060c545094c6f8d66267c29a47078ab61c1a636ca431471282e03d84a892bf014c258895f141531ae12187310f8a280a634cc0d0d2918d631a870098cf00ac0464c6583de069a5e1c2f71785318e2878c61889e1222257c4af0d050f2e1a583ca98bf1bec3d64c5d8342176262dc31f04c9316607980ed05ad28d621d84b100a628d451c4c578bf6175a62ac6fb0f7d314e20f84f698a31814301801a989f005c00a8620989b0d6420b839e918f0e341c788c698970c14183801a92831a9c3528305060e25024f0c6a70d4a160406689e0989330dc1334c47878e143c35486a506020c0c622c4030035310e1258764988316843fa4c3f813613da61ec5f90cc930ee21d84b100a6257c2374c39869e0e7a61bc24b0e7130d63128666986712c450548ed91da1ce2618c2f1048530be16a81c305b507761708b6a831b0774082818c985b266c16c81f115ed30ae339824098530cbc03e4c2786620b4a1b5c3e906d5309619c807c98470bdc2fa869482a30a9c13b40e38dc2038a035c8d90df6099c132855d00d201ac0a84c2181d201ea071c41101c62312024c049043e090a5a4c67b1691048e1bd8122983f14b44de4c1d894a108c4e24c1b8a52219a60cc43d09b9244e47089130485305e2578baa835f04040d7818e8207040c0964c15809a1b8a3a3c7470f95241637787068e130a5448245358e1214d2609cb670d61303e023846e930b18544c24b8785be2e1a5f4c44d17992f563d188748e431c844014bd1846a2fa2174c2e9178717c434a4ba783721a525c9c8090b421f6a5c5c14d16bd2aee1a883f5070927965f3848893a7159c09b858092a3131c1bf89e50b051c8604588888e0715442c042e3887a11aa0f0c37f0247113426084828163113c2878484811702c45c987e903c2221c18d808b10aa048c359899f0d6218ec4e9412385260b9c10d87d30fa21f64398897f0e861bc45d38a6b05760d0c27f850701a62f0a045c29306360b9c230808b0e06133c5b0872114d61f143e587310de22e2c4a1408b88c20a4c18d82e704361acc3e987d10e6225fc121894305c625440238123099e022a4e9c2e704360a64607872d0e6a1d043e582bb14d6037c27f89d28217042c5e84721843613ec26a8abd0576011c5ea46298e62090a0f0c7e904360ad4368888306360b7c1498abb0e9e1d343a587310e8625541718aad05760ae4359899f0d62048c06f81e1118a18a43904c1192fe1ce2460c8c114d5303e14c8904981b23041214c0b889a113c5b04c0986fe121a222c4450921301e4bf8bb8980b10ec2484c0380e609e2600c69d09e12df616f8b7c97ff2f9c2424bfd97ce2af25fdc4c717992fae5f584f097f317e42bf4bf788ba08dc33f4bf58e3e063a5f9c23517e315ac33f4bef8eda138a5f6c0ed00892fae07684f697d3056c13b4be7817e00d402f4be5817e12225f1c58d04c9))) (q (q (ReplayFast.packedGroup 6 0x1bec19589a29cdb006c1eb8b4a9cd708b42ec85fd15f636ee6718dba9cd303bc07482da9ccf08ec16d4d0d88b63432732c679094a128c2118d0499570c146554c87845a321a247c7650e72123a731c44f18a61c5c27b49138912120c02384ab1225398651b846b087a218a72fc0210046193a72ec67f1cb708bc72cc23100152dbe33d825c811302245b740ff8d9a03fa72bc0ed04660b6c57e81c3034d39563a382ba994719146514db7898236da729c15904fd394619c80269c9f121c51e805e9c9b39242a28e4c937b08d40ab89bc9c9b3924725c543004d26f619c89bc9253109c07989289c9301dc22c84a89c8f19b433281cb0421391638c86f89c870f7c0d24bb1931a0aec27d8bb099a319146684e41830205fc0e382129c7f191c3644e3d84560a946b84e3b86621b2271cc20d0cd118de08b811102f918d631b86349c6f26743628cd18c86009a622cabd172e032462241b5836a13ca5efc44f140206d6278809b07ae006a014c31f0b22157401440b985e21d3c3e287d318e60d0c4678a03036a334405c8bde94ff1cec37f855d14fd2eee33c85df0f322eea71ac2a9001d38ce2618a8495f30c0457c4e31898e26ea717c2a50456337a716ccc902ae002a07fc9ff1c4e03fa132c4c7154d03fe35386a50a2e312a014c2f10506086435887d30fa21f64398873b12fe1bc413282671406233c176824301fe02ec1f880289c5704c412c4e298d521a94713c61118952e2e40b8b8b0fc9389609c8580833f067c0134e238b3a21aa5a8ce23060a0c1c5a84e238cfa097c7118479130a1aaa711c67d00ba097a23bc6790b0a0e0423b8e218d56387e18183010035387635486a5060626125a8c679003626145a84b3380462cca70dc301156938663668cd49c2f155450c85e70f193406226845308a2002c33c85a30b4a165c41f87e510ce269609989a4836f06ec68041b3836e06ca70ac0a7003603ac180819705a5384e4ab8a829c2318fc707c641004d38362cb85a50fd532a616c82d301d632a262fc43b18be12ba705c5fb0bb53826288850d0035381e0e681489c0b0a540244e038aca38062b3800a9bff312c3538dfd839e097a6fdc541004d37e63628d0f04fd37de33c8403080a12226fac13f1326160c2018cde9be70c7c4504df1893e2d126f7c14d103537b618f82669bd703341874107916a0c540834de991ae17626f3c30306020b0c00d88e907ae13d26f2c4211bc7115427c895309e237860618d889bbf00cc03d4afd81e62bf26eec50d09ed06962ee85d703e606926edc5a50fbd37562eb8dd50bb5376618a828d14fd375e31e8b4b0bb61b146eac56b03e206926e9c5130a2a312c5634cd399a61a926e8c0cb04b5373e3058acb13c137361bf8bcd0afe160c51e84051b97073c00d4bed8cf619e40788bec9b9310741ab83e09b8f00241ed81a69b8b01dc13f4dc38472002a6e0c00700f936260748d889b7f04840e94dbd81e603ac2794dbb81360b626dcc597100936de1ca84a09b6b0ce45604c678ab616ea5fac2f3040a0d02083c7b90de21eb446c87af0e8625fc1708221131a34541748b5f05760ae41f880b50bca1bd4083810517e9138627084db01be319a6d9c6430d8536c6077804482ef05dc0074b91882a2e426d7c7210ff136b634989d913a936ae2628bdc9b532a0c4ec8d1494c329845024da7839a0b4a6d2c80f0c66201a6d1cd151b43276459f4d9f9b0a20126cec7f904421fda6cdc3f707c536662ca880494370a0c50d4d9798aa1a4a6cac28305261f726c9c7f905c232f26c8c0ef0675363e27c84f1018602926c6c0150a45362e41a85ed1061362601d80a49abf1b1c6af86c29b0f167c3fd4d858b2a2022660ccc11011360e2cd85950fdd360642a84ff10e535fe6bd8d7d911a167c4224d7b8b2a35e62cc88489aef35d427c84f101860ff42914d75882a0fcc21a4d73861a13e427880c30802148a6b8c15904ed35be0648310970f0aa416d811502b926ae3d189ab170d35ae19b8d6a9adb150c32386c29ad719243624d679ace22426b4c1f90c9d23b647688f69acf165444f4d658b361fca6b1c3bd077e0fec1c34d6183d606026afc0ef12653576433859b0fc9343e0fb802699eb01e42514ced82ca33b2045c23f01150f362b483cc946b0a2c68747c3843228d2326c2370f85192e05f801a8a3f192c012864c8a37146c00b851e99db1ab4390408b8d5a022a1e6c3cd19d928d61428a348f670d543d94b598cf22d62673c56b19cd0dae1a5836a984f08cc613410b8362042a5bbc56516ed2eee0f78bba8aef15dc67a4cad821e32b2610c03b1841356e1de84170781328601d8ca09ab30dfc2444d5784421e826aac005027226226a9c2f114bf0a0c52f4d51847219fa6a7c44d0cfd3536119833104ed352e002805e9a93117c33f4d4785ce31a26a2c053050a090a6a1c2e70d29350618f8cca891f123c51c4145821e051269fc1a30bb1254e22a89529a7b055c13b4a23862a288a69dc359073d34e62f986f69a6f122c242845107092c3e10c8b0e9a6b001c02f4d3384560542698c455154534be0c18181021a0522696c4590cfd34ae2fd86a49a5302e41a14d27888614a450347b386f21eca375c6eb0ec9349617a84458a121a5a1b3c50706ce11aa100c2010889348e08a82da9a43116c33f4d1f80a6) (ReplayFast.packedGroup 6 0x3fb6197832d004d3fae4aa8c9b11013fa611c82db03f63f9e050802699ff08ec67f4fe5938605044744fe399ce068c08f83dd0bb207dc3284fe193b61ac27efce0909113f0e11680a31f8623fa7eec45b09e613c404d83d300353f6e27d83c309e13f6605188ff185e0b5427c8e09019a3f5e1fb85229197232c0054c5d8c8231726d3cda702853f561ee863f0bad3f4e2f588dc9fa3132c2414fcf845a113c00280a311fe016c7e1850d1f9b05047614fcb9c92380a7e4cc2f1c113f1e1ec800a9f8b0f640134d8d8032363225cc4b910a93f0e27c83f719c63f064cd82d91f7f07c40d34fbd839a0c427ddc45b1f73009c05084f89f6f0bc44054f979f2e05727dac31b17653ece2d087e89f63338c1168d129dc31a5c1788ee09f5f1f8c0a688149f5b280c4034fab827609727cacec3045a07047ca4fa98c7a22fa7d3cef709d63e8c2f78c2e918313e47d18c2f04763a9a404c8651876200a14cc7ef113e223441a880902520a644604fa5910e36844174f9783de3e5a48fc301123d3e8e11c819705b53e860528e81195e00546534f9f91022bcc4414f9d845a19fa7c6c6af0c663e32786ccaf1e193e6e18a88309f331ff409487e29f2f07a40e94f9599c60b4a519c6b31f1a28cc6f94f93863e208a7c8c15903f512e625c88429f1f10ec5034f8d93aa207a646c45b17d632347988026933b1b3c4ce4f8b903e1f0c4344f8985a2177254ac67b09da2a5256dc23915b53e1e06480449f0b0b242ee4f7b84723dea7c1cefd0d5d3e0627884f307ea026c00d4f7f832e047a3c6c5e50f1a2bca6f9cdf310413df61788af29ef7068c16d4f7987023b0a7bbcce700153dd62eb8f310ca1204e4098822965f00945974f6b9ed6229a7b9cf1919493dc64108b7d0fb93dbe2278f111cc61c5c7b6c0231d0129567988c8d14a93dae41d88a10fea07744134f698fd6077440e47a984560a9c752867f02261ea27b3c59f10852e065c088649ecb257451b4da19b4226327b1c98d13b22a0a7b0c62b1505196e0a6865a9ebf1a5c1708a030ff13d7617082f10ff125a673b86970d2625a42f2898d10693d6e0368b7a9e033c044174f59804a05727abc31b10513d5621183989ea720d404588089ea300ec0054f4f8e4220ba5d9cbb3107525c622a8970976b2ed44304f2f9e5e1aba7a6ca83105d32361ee8c8c9e970c6c4174f4984560a9412c42e585ca2f4a7a3c4f309ee14fc38b4f45857203740474f4390aa21947a0c9911005063e15e82bb03be063a79fc0270132065400d48138b46204a5c5c82d102e0c545c54f3d940e204a79dc31510413ce618a88149e6f15ac78c4f3580da1ffa799cacf10ad3cc62eb81f30bb93cbe3158821166a20d2796c81d100a0a1c1214f2b906a29ac40441958c9206542ec4f29813e002a793c59711213a7e01381591d3e09fa792c6c91e4213c2791c13b04b13c8621087168387070c12f4f1f863e204278ec2e705793c6e2528f198066002a78bc56b033e176278ac56b03321772787c095013e3c3c00d4f13894a19fc03b856b00153c462788f0709ed3c3e5d6800a9e1b3a0412f4d9d957e3672785c2770016056c0134f09864a2052783c0ed1d013c1618d88309e072aec1c2840109e13c063198a829dff3b4c34b8a0512d13bf6315863311293bee7518e329df307c40f581d298e30cb41198c709db30d541a8845b0bba3a1445f82cf09f203cc76c4ef78336177277ac33f1d9703cc7654ef38cf615ac76a4ef1804e38441ee85da962314fc3238b109ddf01b454c4e798a7639e2761c22d1d853bb6742819b1dd717642ee83dd0ca13ba627285d7084e19423a3c2e10e8e29aa6c9cd9310193b9e27286c10bad3b9641b8a6b10153b3622d8ecc9cb319fc5968e589d9b001c1ef8ecc9dc7216464d88609dc3202453d88069dbf032c066825e9dbb0a947524edb83f21b0a76cc427004d3b5e16f8ed08e8f1d1c15c4ed5808a002a769c98d10613b4641c8825113e2dac3f94ecf846a08dc0054ecd9d8e13e2765c02301d61c5c27c4ec998962a32763c0c301d60292762c77b06020c0c160801b07ea1772761cce304bd3b06075800b08ba13ca148c29110393afe47f8ea709e13af6013841f19f3117467c4b1f906e225c451889d163e202a52ec23114b9310662088a09d772e4c04587df0b4220d275ccc2109513ade21b84289d6b20dc4528ced0fe13ace1fa835107053ac6451859d113d3abe2d387de97c3086c5f04ead9052167c41a4eab8e4220ea754c02506751ae631986b89d4f0d440054ea584560972751c539004d3a8641a8d4710113a7e01d807c9d3b18cc44c4e9b852e0a0c4114e998a7e11242784e81806a3a0274bc45d00153a5641c880d0f461fca749c01700320c3a748c2f110092dc65b888929d1f22742cf884a9d1b168c4264b1f8bca350a2f1cb1f0bc62242745c23903ea067408f4e89866a009a2f1c8990bc6227a743cb9d0d613a160fc81f10bb13a0e07980eb09e93a0605f80a4835300540d444b3896622124e4c21b139139fe08b867e9cfb216c21d886a9cf7156c42c4def9bde1fa273cc455094138ae1558e2a9cef21342cf889e9ceb0aac12c4d659aca2242739c84f0b3e22825bac55316e939c643284b110a939be409859f10413406181801a93470ebc1fd8382865734045e6406b80d6)) (q (ReplayFast.packedGroup 6 0x116c66490c713113e9601a80bf00c13d8e6c68deb09f6133c443887f10aa20bc4448fa520b6154c170831b1ec6104c3e287bf0c761d7c3a09105205a088440d82a70d1a12ac486510585761bfc06f843b0a69243610b8675121a096a3b7c76f109927b64f6901686d3154c1b48904a20710141fe866ea18b431442151018d962aa435285c509e916ae43385ab0fc943fe52c90f4a1fb1b1c87dc33903f243e63238026a1ef16cc22d909ca1eb001c22e90ab09f143be36586c70d4a2b2487750f38aae42cc62550f185be24e2482c90508d543be7418a30a1db21fc875c59b0fd143361448a4e82a343a411590c30cf2117422d81510016181c8668cdea1d31b4465588e91c51389e71386a88e6f1cdc6654ed79dae20e2873c45509e613c45ee8eb89c93343422a84f10cfe2f742b58e49001535e66bc888ca1cb07d40b1479989f21e640208b330149438e5ee84a8a1c3101431150df90c2257c438454b8ace152a7d5d00b0462016c7d58e08a1bb1e7484e839ca1b71b1c3618ea91ad1436672f86c89ed33da441850d79dfa189c44d50d5845619fc84e835f1b6a37844c750d38fd2077440d50d181020112867c1c70392097a775c59f109d05461158eeb128a05440778e85067943360868cc8a197292c13550c9898642f22d7c5af0fc9431e086800aa18b169c3f450bd88aa42f425150c3854e2cb411587a90cfe32942b48f18a1833c0444050bf800e01ea784cf09105542f62508bdd1bc142ee4238633109d42e642c863310c142de42685a70fe520f641e85a70fc542d6227850f158942c636190b10d8d42ce30a85130d4942c66f28d689bc313c46f084f8a15f171c08f4f1591d213a43048f149cab08841708d15062a3952856c617026e1612855c42107c542a6410865b0fdd429e40f865b0fd923de47b8868a14b04fc76e50a38012159454650a19ad21b1a84fcac90d553aa60118ea8a13b008c00383d9014a13e284dc77b09e642660e680c100352de65bc8bd68e4b0d041a181d701a61c9284bc5531009425647486a102763d22849cd05095142460e8825ea11f168c4144b158c8e2c526f2c4251bc928a601d8a2909f20fdc2794fff9a1a36347ff508d8382237a845c5e118a21714349809509f613d27ffc3df1a1a3ffc7214f3f9e2e3cfc0054b3b8ab62cea844c6c703f239426ecc2211bb1362e349869705c2362a73ece7d20ee2082843c017080a28c2842c3350016406622e9018a0c7183c30d809b1ff13f562b18fd49baf18f42fc8dd720c61992841c1411c123f42840c0c1061d41fe1fb84f8930326047af507d940231840758e80a0f708ec7e4500187ba41ec80088d4a0870f748214e0b83e2382c2728d2aa0c31b34830507b95f63f5283cc339066e3fcc0134bdb85c225fc3a18d15057217845ed50778442092a71bc3311c6d3f262738fc8a0eb0e343715073800e0f8a838cd8d1f8541be19b86c4a0db20bc43f888120d7179c68a50698666419e4df800aa0cb1ebc4bf8d150f5e25fc46787f88e57113c2798e8109110826047872b0411418e830853f0865375e00b80191bad418631e86c2991b15a41ef8c8ca0bf250c4014a9b8cf2028c54d8cfe9fbf00547ef505d8a761b0a6ebcdd700351e7622d879c9baf0f5c6eb505b931a20ba82cc50f089e1aa435282ff1896100c1fc90579e22318282ac8d70a2a414e47386a8a0a32f9c731504f897a2152826cd75086a106c2eb504b833633fa824c1ef022a058a823c0a3001541161eb8e1e9c5b11547164b0d81362c346dd4dd3879e0f4c1cf4cd39ba6334a821c79917bd41068148e089c5b116c22e8e2c850f0a1c50a503f8346047a7b0c89f1ec220e256acad51cb540f62fe90249eff08e47bf4fd789f2032c7eb503b84720b6281cc1f105a940de10d86fa946313c451884f4a06b064c16949ff8a1e27fc69586a513522acc0608e6318c140ce520823b0cfd063638f818ca063113c241502f8602066c77b867b05b140b6417821b100534f611a8d3ca0572cfc3fc50238bfe408a814c2fb027608b412c4e43801215a47214199825e06640e950278ad20f7c3cc502587ae339a7ecc0cb003536c611d8fd91b62009a6ddc22d1b76006a811c2fb041e066c09d81d2a043066c474501f985e3fe280ec455014608ec7ec898705b614f480dc1a1004d26fe2b58239137d406611d8fd899270c846494bdf9c122f7a809c22d19c6404a80bc721106134068098af91a01405662586aaa0270b54169809b1a5140462fa82f30d291e762b4879c9a53066c00d42f58f721bc43d7897f05ea34a434b4fdb91d206d2688c3d7080d11161018d1085f30be4222414583820512649cd25192524b63c7897f140a3f6c496500f80ee0e4c0054e2f9c5e3a4c7a4500d8c6620ca805c05b18c14026804814111d21dea804c1cd0c02158c09c8c4b07ae0692803c8e90d5540161e185ba8fab1e4c3ea50038a12141c37a4fff89f2030c6284eeb98f23ffc0ad8eeaa003030c27c49e59ff238244f24fdf889e3f7a543c449150e002a7efc05d1fbd325e3a287d305721ac40c28c969fff045463c4ffd85ce086c15c40f981f21bda6f9c6b30d5e18ac6f94ffb9c12314a7c9cf9311493fe67048a009fef026c1884ff59f8e3a627f9c53f1b653fc61ce83609f4f158c0e68eed1f4e1dea7f7c30111d1) (q (ReplayFast.packedGroup 6 0x1ff440a8f0916d12a1e2bf8adf06c114ce412865b0fe5069623480af14a63e7c54386890daa06940088455105e22244408f010fa61cec299911f986a442640d865b0fd13abe61a8eae8a6708ac2994a879f3e02bc234868908aa1b3c5434f9f90aa3e7c4438f3b9e7620ba7cfc0af0d12294c3678e77015e1a24367885514a6447c8848f9f1d59448e2cf88289f3f330c1708f9f04361f143988708a21311a405784552211447e05786890d9e215452990e709f620bc6ce82e11ebe1f14398911f1005448622a85631ffe19fc49a8111047a010401e89870732254a88fcd451cdd44761fc857e943f04fc7a44447888e287a670c13919c1446e53589b1936230ca476c053050a23b288bc6330f421f443584c35827e0aac670818302fe08340b14a7786360b843a787c50fa60d0468a86b103fa178461a499180a612c43af8731132229dc12451138242297a888c2a913e102be0578886a10f167c42640af905e446c88880af0daa265484340af905e11a4057911b2222444c0d2885510ca206c21d8221222d06962b185f90afe160475981410272069288dd11122333d0c41751179112430444087a10fa14456759857ea2270a9c264868ca22302bc84c9088a21f167c423509989922a9a844c8432103167c441504d9d66325e7988cad0bb902be417904d015e0a9c11591050a67420429984f2815f11a4057904d10aa325c36a90878d120aac6e84c9790ca222440d843b05c20c5484c8a1d044215442ad873b110217e464b504d905e02bc7a1c8551e7740b4663c2e11006422444440af815e20ba126c5a10fbd02be1268469015e331c17088551e7619e422e845b210e3d0c8638cc91c6a1f243428c4d06fa15f48268b15073e0efa7a1ce710b0616041b185e10d2a1f143af8f42a10f3e7c3e2875f22160d8c2c1857f039e187c1fc8405210e3a0c86c510b9ce23d0a79dcf3b2213158c7ff90d39d9e19fa79dc2e11f3e1f1439888031d4f0b846aac21b0e11331e153822b1aaa42048828ea71527158c54847c9a1fa1b0a057c24d08d21f2442a8a930d1a27ec79d8cdb1ce202ba4fdcd770cf227ec21a841b198d3cee1df83c118721094663cea90d912a4e234824d10aa1f242558685015e2a1c33e845d08b635540054a878a962a4c2b18fff150d2a4e2a58bf51d4e420433d82311526005c00a80c30c3e331c2784ea789e613e46c683f70a4637ac30f80cb04b619ec1188cc79d4e15fa5fac0231cbe1b240758ecb09e613e46c683f70c3e0f8c274c5650afd02be17080af0cf2117422d807f221613a41898f3b0d92322c32480270016434c2c08c510b8a025427a80c701e913a617080af2216331c22d845d0cf22fd46ce830b05720aec0c2808709d21b246458649004e36745fa82e10576021c441807f01ea002c07e80c709ea17142c090d38266434a274c6790d7a177c2ec84e918a2417e06780e501f502be17080af06261b2482f91092216322c886c649004d442e6ce8f9f0f8a1cc43848802a213397c04a809f0ac63ffc62890af801619fc845c1110b01417e18986c909e613e41fb85230842031c85185630c9219fc01380f5007a01fa057cbf51b3a0b8444182bb010e02ba5fac7450e7621945cdca1d103502be6ce82e1099e13cc27c84fb07ee148c7af80af0f8a1efc3e5875f0e821bc415c82bb10062194220843b0dfe206c2ad855f05062fd439247c9849a11a434386890d8e1b0c86d84ab03f2158c42a833b01ca03ac3e482ab02c22e6c33e845d08b6002c09c90af0b012e6e2b18fff1cb11f262b1828106160ab43e4843908ba116c663800b026616042c18c5121160d8c06787c509f62e6a3e4c56309e613e427d85c51ebe16043e281210e62417a126c82f0d9e1b1c49386430c8a394436786c708d21a2455384ab124e190c32289d70676039407588550f9206a636786c70d12249c321864513ae28b40b0824d0cf219f422e845b001604e449b81a9023d09360758ecb09e613e41fb83e30aca19fc12685828f930c2c17082ad214619e422e845b198e002c09989370b02160c06785e106c613ec34c87c90dde10e423550a389e613e41fb83e321ea428a5b4c22105062da250ec22105162872883c9f310d516be2d7883ea1130c6c51f4dd1a1a6220a234c87f08d2246a299c4f91b1a0fdc6f58dd10a4511a629986cf0d8e3fcc4938645154e438c34482810626275c5ba84691072217c844886f104a10ec1108cf288d314cc36786c71fe6249c3228aa721c61a244eb8b7508d20a9c1558855105e219440d87e90876088461b865a88d314cc36786c71fe6249c3228aa721c612ac344828113ae2dd443f8855105e2204816886510060b842f3843b0df61d6c3df872d1e861a642348242a1c71154262802701d603bc87184f897532ea43e945338a66221c42a882f11120c6c1709107100640b451f5107855643b27b1c4c51842128a69cc6ff017114ce3d4853296d302e439d8a1a947f0a5402986298c5202e23d4c48d10fe28fc3464533911221fc2a98887105e2154432843b0f52200c8168b690dfe1f443e28f4d0a622cfc4678d25202218ec2998d388f533d8c444887f0aa62154432843b105e42643d4881aa13308841258739146942067d2825b04ba3a4c84c47a9a20a08ac279867f1f4a2dbc12d87a902764202882c22b08ba) (ReplayFast.packedGroup 6 0x167441a41778b2e224a0a8c6cd20f2323a057c5f91fa900f605781a5070e20240a88455007a334c56a8b2d04de42f4342830d21ce23a4350869d02ee43b4005813b04620962186ccd308aa08ac86190951c9109be22a84c509461a346f08cdb1aea0c341e0403d870e02bc4048151007a2e6a0ccc8fb10fd05de22a85691a1a0f7c7218ad10a2a1e6201ec455098a128c250868d0d0e37841c98d7504de0c345d78e35055a30840bb817509e623a4350869d0332074c00585d5007a2b42137c5630c021604568803d04de044411e4b9b93f635fa562cd7b108927ee2b186010afe41342c04151815e20244fd8ad5158a0e1c441815116d220ba0a8c0af10122b5466981a5054e08ac8828151212a13cc2788fa507ae312c12d4b6993e618ac54187d30e7628742ca881c93f72b140578809070e27ec56fc883105e18ac30085630afe0d8c42a8e7115061f4c432875f1e812b562b1860120121602513c31b15062e845f049239cfa1f42404c809015e06941c389fb1246115427984f1144e0f0c5648d890076030470186ab15a217841378a531112220c77e8ad50d621f443c78b3b11012b562cf8f569593128c6d584a8924727ec40480af070e248c56a8ac9105d2b56153822b220a1a3427984f115223e946ba8ea504b604fc2bd8c4b1ba61f5a564c865070e2b1442a8ba306363a1c3e9843b205a1bfa562c1a51111248e4178865034a0e1c7da892313ce3a1a53bc69f160a312a491c87111362ed4413855b1245289e22a8f6321cd248e1108c37143920264918809015e1a7435088e90a260e1c4fd81410b02161c33c867b0aca39d412c825f0706003c3428fa509f235d438b841d077d279e3e9873b1735248e4fd8809015e1a744748387034a279c491813d144d28c626284a3201e12824f3c8891dfa20bc444880310aa086c390813d0b0215445418ba910c9248e22a85810b0e15944fb84c5094612841ca8ade901306941c38809132a1a241548a26901302bc4f38ac50d5219e422a82dd0d12248c87988090891289e75d8eaa9013367414082ad026621542c183631011248e0578ac50d0e1a2435286a903a2116c22a838715921874491840307fe28c4011839f151e0aac3eb49e7834a0e1c05784fb0a26145447489fb0aae43cc4c281cd13c2161c2a885650d0e27dc26289e693f721fc1c3891a93cf3674738882f10aa3ed4432843b04961bec3e8875b1d0e11b4029880e870f069405786d121d20e1c3298ceb1e9d194e3688d2b0bf61a9c47490e911da072433386410cde07343448687055a0ed40be81631e2a15ac73f4387815e1b443438469070e11544bb88ed158911a636885570c1620a4352856511d207340e48587134619ba1c3c1a5015e1b442348689050233ac874838709f6144c28a88e913521a9c16e81c90cce2c4c32990ff004207e40fb807d04fe085c390882b105a257c3fc48ed8a26145447489a90d4e07243e44469815e43a4368846908aa25dc3448ac5055a144c28a88e9041e26a43e4c66f162610ca234c0af21d236740d286d1105e3ed423485570c161a94474868703920734264866f075e161a234d0e90da20e1c390846910a90e1e36886a5158a1aa44d4861108b603043448687070e13d44a384c913ce107420a8177077511a627d851511d226a410786a70cce2c4c16e81cd0c4a194c0fb817b0502200c86f8bc50d61069605786cb0d1206942348cd3054e436a234c0af0d9611a43e480af0d961b1c5548469067224cc3448e350d0e069453b8d690992106c1dd836311da155c16e8865105e1b2c344828110aa200c10d8c3a91db2aa421090ef0a2a43da234c0af0d961a1c0d28a7715521b1c0fc831308d20cec07591010a2a2b1c16e8d9d10ca215440d88ed100511a605786cb21b6069605786cb0d8e3fcc6da80af21d2418406886cb0d0e1a241408aa90d8e07e4189833b01d6069433c843908d120a6859860b13c111a66ce84c91b9e2dd4417881b1892078c79a82df11da21920f1c06d10a106967f99061158a13e485185130a2a43fc1f189a900120d7c7648a26815f0694057845508d2078c1538cdb10521a1425184a116d21b544fd90bd1bc22ebc56a8395139e1c5a5b4c469015e0694414868516d21b3c22a84a300ce078c66d82ab054e0a046b64b6988aa3ffc5b44d6d9ada20ec41988110fbe0c7c0a690cb193535b64448881223e292c7804adf9e763782414c1e3015e1a1c2628829034a0aac4f84a778d8642c43638d6d0c92438a414c0af0d0e13140d281e3055642dc23481e3034a0a9c66d80af0d0e131439b8829050229da414ceaf105129de444911f0e7629da0f1c1a5015e078c4438adf0d0a42f256fd119015e11a456f81e30d8642c487e912095bf06946d7868515bd36be05786870e6e364e88c88868e6f1b0c3638ff30c8a438a0f1c1a5050202bc22a8469098a1a1c25184a100ce0e541c98daf0daa378479d85630cfe085c137803d0016044408b85830b020e9c2f086050b8a1b2418981e302fa364c76b8d931ee220d440887df05e2053410387369ee334543e287cb0e761bc41338f709e7728a438b83e31c0644726d7c0af098a1a1c56fc6cf15be221a5b4c4550946158c2fc867f0b0200f4088800a95bf069405784550946019c56f82a9111236bc0458f3b10552b7e4448f3b1056))))) (q (q (q (ReplayFast.packedGroup 6 0x286470b87bf030a25542cd86b10fd20c4c16d80a11d3d2f6610c831f050634e25ebc5691a412e2e34080df113726743678ff31bf6226a5b4cbd9119d2cc6178888115ba276450c492b89f622042788633078624aa560c2191b2d285e01080a109e613e41fb8b171b1a148c16c80cb1b62248c1f18009034d248e1ef81a30015226e367899d1d121b1a06fc0df11091f0e09f8ce10efb060c0bf81e902c51c463668cab11d2389c51246718ac62fe229bccad0b0108167d9888281bf20bc102855b0aa6037c29b867110061c4443f8ad511011c4601e8b310a4a1b544ca855b0ce6154447d88891102221c59f8bdb0fa119c640186710d96334c8798b748ce300f42a0853f10ca154433882a704562a445fb845b15823c2a338c55b0ce6154440d8881004e221c18a864917b61ce450e45378aa6154401e85250a6e2cbc50b880321d221fc33882a7045634cc6708df502b919c62a9887f0ab61544338899316d119c62f085f91132368c44d45378ab600f4292853f0a821c4449187c30d9e28b42ad8551171614dc3be88688a6f2a9c25586710aa2009c29b8a43103d2e2e2a986730aa22dd4448881d0fd63e6c31e865b13e72f6c39c49238aa2425c403877d8a6e009a102c82f007a037c42a82050efa2cbc50b892317161ffc43582a7131e165443385a1132a33843f286d5089227ca5c5c03d0efa2cbc50b8b8b0e4234cc4c7815d000a2ca25c5c77d007a2cbc50b85250552200c4c7806711122cfc3e987670d1a12ac5d549f381e22cbc013841f145a425465084f69247037c42a82050efa00f429289230ffe21c443588171be61f4c39d865b0fca2f5c4f9492381be21543be803d0a4a248c5b4c88910361fa46f782212199248e06f803d10aa08143be8b8b0a4a2f5c4918b6911112f5e155803d165e04fc670816302f632c41098259039619ec4c949239142248c6f94b8b887614944078d9d16ce40aa3bec2050efa1b2c401888315bf28b47d94a6f903a290e51c8a4314391df601e8525040a1df401e85410a7e200c0138883066e38f47d94a3b9526430a486c95d12fe092c51d890c92531afc013815904fa09dc11b807c8efb221c3be8dd08f4b16547b4477d90ca200c4ad84ab0ef9081601e8525040a1e9487486d1101e1ffc815843b0e421f4c6758d9d0dfd1e965978a170a4a200c3d2898f01e2009c20c8427110e263c699822b054e219421d80670d1a12ac2498d070eca04344bf815d1a2a05ac53747a58a4a39c4432877d88761e9440d4205840a43a44014205900600f429f85410f861b3c51685251ce21a24140820510de1fcc412843b18da196a102c53f0a821f0c3678a2d040a195c013420592520cec0f582050ef91f0e013879b866e195a3becd150f8a1df439d843b17151df63e286ff0442206a3bcc2a71cae2a4a38cce3d2185053e46c876300e2332c248814f118d037e06f88848dd3382c65146a39126180444d40298052316a0c7c20d0ccd037e73f818f105e037c351855b0aa61ba411f888910fe2b7c44046e990aa19cc11f8cc7110d1a8e06f8553047e1a8c20886d116ea405c67586528d4708fc7a1888681bf150429f80df0d96156c2a98551004e21fc44086010c923a1436240df8d46215441784cf1ce2221c432888301be142488d46a390aa150429f85250e2220bc2ad85530aa21ba2336c66d0d46199a388c6cf0aa210445ba863d1a5617ec77386c48dd3009c32b83370e221ba443747118cae0cdc1708f8b0a6e21fa374c82505be1f0a29bc5370cad19ae67587208caf1b3c32286c4831f063c41745af8ac614de2fc8e84892b1044443418f831e2152234c5af10cd063e432843b031d110616f8d54831f0b7c10d9037031d104e0e4866a88231b44234868688170ffc21a42058bc2199a0c7c72d0e1103860e6858681bf157c2ae855b0aa610ec06f85f1040a0ba43e287c70f7e1d9c3cd87410b121254248818f01c20c663158da8831f104c205865681c3038429b87790efa1c443748bd7062e2f8206fc2df0436037c283871906321cb418d896c81bf0b7c10d843b14061f143df875f0ece1d0422086e30e261c8c0c78bd7011e037c249431985be086c21d87190dce1bd439687310e2a1c7c36e87410ec61f140c78bd71792104418c47198dea1be436e8719009a090c123829302590c6616f8695131a0fc410d8ea301be0c645f04ea38a6e1de43be86e10dd20c5c5e0405580aa11b273fc03d1109007e21e801e947f0bc451f42eb85d20baa73ec6011d8902ae00280aa9caf11548824e498a7a3a8a6eec0f31bb938ae304902e9adb15a46b64e158caa435a5d4c1e51751371611b8dc4950f15945434b0d961a006a6ffc44f210528ce3568a329b63028c6d8474784361d1a055ce150155041e14681068ab30e3c2ac4de3845a3f026eec0211cad374e00c8dfe985b08b46164ced847e33b26e7c53f2001232e22488ca9b8f00647ca4daf89023dba6d5c0f31d8135b633c8ef29a8f14ec6f14b858436351a50dc219143527e64fc8b84895b12b47c74cb38c9241a2624c21b1e39311675e88fe98773b346864bc5845e38aa5d4c1d118892e862268db69737113c6ee4b4d8ad62d3247dc2b51f6920262b390ac8f33143c81843cb804a371a1c3c3e907950c361a88cb283cb07440f2426f9a7a055c19b8e40834b) (ReplayFast.packedGroup 6 0x150427a45318c1a2b2a24ac6cf154e2f5c338863d134630f2207c3ef0d02037c0148495081e14c43bc85670aca19e434080df00520c8470189910fae248c00c8d8d19f223fc20f83e28faf159c2b286790d02037c116825919ca1a3417d84c91f860df45a0858707fe1f5a4c8c0a3045a39d4155868905f63f0c29f85410d7e009c16d81e703de05ea3bcc5310ace19e4207868101be00a41f784951c06050434080df045a028c7e18de30a82095c86845318d02037c01483ef092a0c84116867f08ba112409c85810b06100c7d880150c3d103e34080df00520fbc24a822d054e0cc46a6898f081e15942b38e031e32028c6e38c6505b5103e0148681081e037a24ac22d0ac631d4277853102c2125435bc563045a04e481f4495845a1252316cbd7001514c62b1840f854e338420743ef8d02037c0148321045a0fbc29886b70ef218b433c85650ace380c0518923185e183c0a08d8d05f636ac77c8c44925715940054923845a3f0c0518b451bc6094c022462d845a226c3168009027224dc00b8edf05fa026c6dd899b033a0cfc01183e31d0518b644d862d0f15226e00a8141126d1e2e671801b0136378a3bcc02907de14c434080df19c21de400c862d0cf2159434684c90d460df4218813f0fae2d047e1800a8ef308b46718ce504b605047d28de28c5b183431646dd8b4e210a316c57f07ea18b235bc68101be08b41538ce10d1a103c33c856509921a8c09f81410af6003c6528ca11c06378c7e18ce3168210c41dd46a399ca18be3068b04881f2a8c5fb840e8a631a0406f802906421b544ca8a2d18821b54516881b063e2c8429843ef8d02037c0148321045a158c3bc83ef015e19c42fc8c5d0b0204e40a0862f2026338c00d8ed9067e2bf4005845d00ae36c2317c3d70c5b0ddc20085b599f2002a1f7c0290d02037c11683ef092914c64448def19123a1a1e6c5630c060f5c7988f7514aa3ba41e684f901463dda277c2ab1be912564e78bd71d2d0fbe2b1822d0272068c7f186050c0636ea190c22d21e60bfc6aa81ad06420fbc34e851511d23f94689845d014633fc4cb81931dea161a1f7c2ff1386261430a8617013636ec4cb8c2d033a0cfc0798023128d0c860d682ff045a0a9c67082591fca261404d8c2c835b158c3008fe50b0100a6014886482cf23a40cd8ef71dda01c627582d680532154495868101be00a43128167100606b44448071110626743678927024f3fcc6fd4071910e0bc431281270c5e18b459188cf0ac61f143df87310e7601c440d823306622fdc5eb906680e310ec10c828300e21bec12187050aba157c60a41ad8c4a18ac3198bbf110622042fc80af0b0231742eb85d9004e070405089231cda117411d8a1715fa03c47c341678c4a10446aa81ad11423bf42b1860102cd06b66aa84110c4a15bc313862b1c2a1a8c2b1816782ce44542eb41678c02158c6aa8bb70afe0dcc1be8fa71c3e401a014c0290fa61f1442a892b10061a0406f81671112355444388cf024e226a0b3c68101be1adc35786b10a621494189831f0642206c462823302ce221c80c8a03119e349427d83f10bc21b840d685eb1fba220400589cf19ce13bc7bd41678d02037c358831f10360c4c20888831f660aa40b38159046609e469e8e2d1b4632844e78e031cce0d2661781a685270ab43444167846609da014c8030052059c3c3876710aa10ec495868101be16842cf87e905260e342ae85930dfe052c10c881b145e39c4555429391121a0406f873b0526206c10c8a3485271d7c21d856f1b46442c2a88c330dfe0fbc10e821f0005059e401868101be24ac6aa888700521a0406f892b1aaa1d7c42a82f1024e233c3e38793052a30cc4c884fb0aa215942b38563001633e48028880824f17842f288810ac631d458a80499a42009a014c8031c162154495802906921e1c398875f05e222243f4829300a630cc02489910e12092428385090ac60874093816711021be483a87b08053382c42a892b0d02037c0148349892a220a014c73b08762224014881b05521a3425582f102ca1d9c398875f0ade1a0488584c91b460a5461980490e120e842b2856709f608742da800b0f1623fc36e85250691382e34080df1137226c4414bd99ba2009a014c219050600a45ec4dd18a820cd43634da395460aa47164d558d96155e2ab90b31c3d28be1198a2e8fd716843f54d3994822fda695c6a51fde1a9a690c33519a524ae495887e99672474669802718eb32cc11d80a318e9334e0508f7b199524ae495891a999700842a09085198f0f7c7dd4cb38c920684659856917f30f7c2ef4b8b8a7e322c1ee86471262112474c84f91b1a438416785da92571a0406f892b16631b444d8ccd50a26145470f89a90d4d24ae401888710ca2e2c4448bf910aa21fc21d802500461a0406f855317b2206c11989b109f631146558b310b361fa429282a91c5a24aa655c3dd0c7e2f5c498800a97f3200c34080df17162fe4597854f01da03c407985251956221a5c3c23304f22e1c13f4cab9112219442a887f0876154c5988f7b17b2206c1198ca384f209fc154815c97f3200c443886510aa2e2c444887f0d02037c21d855305e22f6440d823317f222045eb89b109f623fc00581a31fda0b6c4df80a11c1d31b635986af062618944df49b19362280a5fcc2330c66)) (q (ReplayFast.packedGroup 6 0x2a6c0148167007a14e42928f2f0fa61cec3c38f4f1852305426286870daa2b5412690a7187a0e246f787b0987b0efc1de83fb086930a68548834982b27c459eca9b02ce00f42928029167a13144ad8d9d11123cbc5f6c7d30e622eae417885510060b7c3844b3d967a059c54d80111afe2dbc6c94b3d9536059c01e85251afe00444fd8b3d16df0aac3e14b3d905e222440d8803167a0c6c8784a9b82ce00a454d8b6f098a25e47a74ac9959225125b7c9f1153700a454d84c513752a6e154802902ce00f429e85391376126c0088a9a959326b44c74a9b804e05646b0827c942f0d7c27b416780522a6c262816713e10c86014845520e2439a0b3c167064200a454d84c51afe285c73986d50d120aac56485251be61f445acc97f15c3220c44388811efa200a564c3210daa00a40b38a9b098a35fc34482ab142e439c6c68b171592001480c8fbf19fd2b26873845515c22b2427c809b0036101420085870afe04cc4954ae19842380c03d867f004203bc5704b0d834e0b5a50bc23300522a6c19086d502ce115469885650ace002c0518077008a33ac65282a7142e032c0324aab98422a7627c8d9b09e52a6e1908a558daa1a1a190c32111f929365ac8a33823209fa514c3bd06aa358a50ac233065a35c23edc28305121f6a3bcc6ab080e387a1bbc28314290c86190877910a90c861bb85670aca19ec1908167005213140058a170a26145447489f71c3e261467f81c10b0d285e051845511fe33e429c849b07c6011400b80649323145447489f7130a223609e85868ef30ddc2b385650cf60c840b380290016028c3bc85390a7a009c4468a9d1313028c22a8077065a011416a80c900c92236014816706ee159422a85670016028c3bc85390a7a009c292867b06421a3434382810552262467c8cb51119262647486a1032633fa446c0a319f21aac38b83030b0e0194090804500ce222451987d3111a25f640d89258432200a446c88d0e7637b2446c7f7103e2b744be8a508ef3115425084a31452107427c437780520ddc3bc84c513e11de61bb802908aa2a8c1908a9c86ef00a422a867f04762a8c1908779098a018c66e87eb21ce14f407d8377130a0c0c66c43778afe1aac1bb8e1e8fd714544748985027a16023bcc4550cfe08ec11c8aa30d0e002c031876f0a7a03ec03d84a5069e15fc4c2869f0d3a33623b7c4550942128c1ab840f984213e20b3c02908aa059c1168b2d139e19fc5eb89230016407405181e3130e14f47f6802718ee068467f8ce305f60f5c20785da82cf059c47e471983da0602385c32f004d0fbe0e88310844b415469541678052158c6988167044a1ff442d885f10c2205431582f1063e24e435842258052158c6988455139e085c11288031112206c18f8a3e844b221c0b3c2250ac6180470f81670d5501c60388ef6879b2934358436f8ea221fa112c22508920f32112c603204900a60148864824f04fc73a402980520fbc876402980521de40b7812710a905be3678a2c824f00a43bc90e9024e05bc21d83ef16ea1a0406f887f1112220440d8887063e18cc2f386b1222e1f44112822312fe1e3c34986951a4a40442dd84fb0a0e0b7437c83c319f22f143718347001505be01483ef024e1de4155887f0d02037c11685991086368c5208989026204ec005878b06de0d6c21883bb02de34cc61489448de70cc469e462d844a1b8a2d9cd8310fd06d63f5888c824f1a0406f80290ef212540da8c750d9e049c4eb4495845a15ac0d189911cd618fc01380a105b240f467141b580521a0406f822d142e18b40f18b2f0ef21a0406f8029045a0fbc8748a170cf206d4861862d092a38440f180a3067e009c6228c2f05aa10640f282110cd112560f1822d15fa03cc5f68e7105ba2a540238aab19f1078e05186791536125427c41b5942e19e401487790d02037c11690230c5a028c0da8b2f034213e41eb8dba836b1a0406f8029045a0fbc3bc90e9142e1c6431680a305561a342558569036a384419f8027188a404c80c82d509f616cc0f2842d0a4a2d0416e866910aa078c5b780471249078e33c855104ae05cc02283bb00ce10ec5d58765121a1dbc44841b58d02037c014822d07de1de48748a170e3218b405182ab0d1a12ac8118679004606d452a84c91cea1df4672804708620ecc16e800d0bfa0f5c68884f909f614944928861102a078c18f828b0de61c2c04247198ad219e434080df00162c341968718961b2c3470882ab0ad208b40138c4507ba305473a8b6f03ca3c642ed82c1131d30565868027014619e41ee84f9083238441558569045a305467f825b0b963c64334816b12893056586802701460f7427c8419188a38440f28ef10cd20b040b58d32961b0cbc039898e942f00a434080df045a285c22e867e93a310ec4e84aab89f62154492ca2b0ebe1f1449241b5845a008c52a825719fe2bf40da4a55814611740228b451b61285e34080df005208b43164997887621524c8c641034239aa492c697110d248e17f89232096002a491c8e91386181c586477987de23f224ac3d719c5103e31190e1124906d6051845d045a06d480c84f905820f5c7ec825a87df1a0406f8029045a0c841f7840f133a1b3c84c8ff3092a1de42b28567004e1f5e2a090848ef308b433f889b08b614c43c5801b07c604e40138edf0136) (ReplayFast.packedGroup 6 0x1b142a0833a8083010413286450cae07ac3364041804209f436289ad03d60cdc199844f0f0a19fc4a680411c2e27c23c2c333066e07ac02083c7129a285c4f84041878e113c3c2867f0f9e01023c2ca41129a39dc75689f100221a245b7817d0502330c09089430e621f14570427d929a2cc401081f91a1e07b40f98e150d8e14ec594839d0f0a444413e4785889e19fc10b8c470d8e39dc4f88e17045a08e4661800b150e35f462385e316ea0044227868902fa0a0409081491c0e005416b805f09ce12241b185750f0a1cd4713c2f104812a1e1bc8907150d385e62380111be2178c5168e169be32dbc31b823c997f331416b4b31929a00840fc8d0f03da07cc70a8c470d8e14ec33d8cbf1be2004450b8a2d03da07e45984a179c0600442f1867b0042113c70b82ab02f2044c09d800b1f42382450b4e179d5a39dc6618e2709f639bc1418e55170a021c0238e169be3340c0078df0988f113c28790590d52311c66284889c2b113c4e083c71c2a19fc3e78bf7008300dc0208e1709f62534713cead1cee0b846618f5f0f961bc47378a1311da0c540418a989c2f113c7a38c609c2b0f1c520894d0022382c675868902fa2dbc7568e77050215ec09e8e0918c2011c6618883170a383e2f288809c1725344f84df193e2131c61e4b0d89f213c4061909c8faf028419a85410042008c3eb834908b608b427989471b1a2c326e1c1e50cd136ee39d83769b6323a458b4da3867e0d226cdc021001608ec1a44a6594ca1aba6c9c31f10490d261a482da9b0720146bbc867161e20726b8c871101e2c3c4134d63833617fc2ec4a79814629e447f4d118a62344409c852301963b0a4a3cb17128e252600b89489ac3065c16c4a79a0fe29e23eac5bb0faa1ac26afc07f1aab03f407a4d31851634c26a8c0250046116c7e284f09a8b201410c881c9a630c7c1e64d0191fe002a038c5131c3e23a428a88d7033601c2490c9210cfa340430383d70d563e1427a49218cfe3f6c49086090d5534ae688809b130a15fc355837d1c3d344627a894707ea447267dc4f901460b34701867e99b3009c50ac2a91429334e20e83b6999708e47f482d305b607247fb4cc7801e0f0265ac5bd112932262d087ec8b7b156c2de4c65931233fc6e14b6784322d9a622c43b1909232e49e8c351195270611d89c0986b0dcc0054bf58c560f325f8c6b313b21a525b8c1cf02912cc6010802503e6343c16d82d302fa026c7de403d84662a8c4958565014633e41f18c2f00792b2675988e3920e238c2bf4a9b84323512528c11d02320b6c514cca104fd24ae526892b154527b606c8342920f160c0e7857e91db08641418c6a8e6f0c8405090191ef6002a190c0210046331a01ec017062100a6014845502ce14ec01e8321098a39e425183950726357c36586cf1aee18bc01383332032002c5268d7300f613144dd800f175d0c8601481670a760c8436787370d0d18be0118907066a334c72f43219afe00a40b3853b007a11546aa8a4d11da439c6c689ed14520c8451f861f9996009a190c02902ce14ec01e8d5521ce3634514861f034e18bc7018321162e33fa51fc455139e322c16689869453355429d833318ea406430f8e030c5d27b601481670a7600f44768455149a3554207801113da28a401281631c821a1482e8421084a2fc2514c53b004e0ccc56986c71a1e07b467d49ed949a008c6658bf491db11545268d550a760cc455190191255194e00b80150c4518be22a8a4d0cfe08b40a185808c3f101430f4533901a209410c880d104a09361428a5083c708340ac818082cf078c01e8525049a059c4448b370fa6127e39d849ba21220ba208c5331071059e12681670052256c15584c500221f0c1b7424d82ce00a40f1803d0a7a14e41538ac909361a320b3c02903c600f429c8167049a127c368841112ee23b422a86a90d4a2a3c4d480c109ee0f8c003800906be08f4568449f947e2222208c24d0ca6059a126c1e31b2609340f1816700521b4454d897713d909360f181670822364a0f1c167188a00a4262824d08aa2cc4346849f18ca08b466d867f0c5e28a41ca839303c61dbc8198d650ada149429e80270226322416e8c3516e132261168d13013626220f1c455045a19fc555800b0146078c29e8df1004e011412989888c5f08b426284550ac6152c2b2876f001614e429e80a3004e262467182510c5d319624f8c4500521314346824d055929362b38d50931340e416c449f8052311426281670d1a2cc422a82331a620a9c71a8c65131228a481983950726002c7f6811d05a6293458b849f09e235cc1f183f3175d262611984550aca159c4c44c65846600a422a8aab17ae2626518800b1312392262ec66f0cca07b410843218ace0c847014c45a18a0936444802902ce0934262895b12ee26ec3688a3e95b3002c03d8ad8986b30d43df89551f1930d634a8c159102179c43f4bf188aa2cf675c84f8955708e45f8424d849a0dba54dc6d119d50936444802902ce10441268a9b098a256c51f493985e224e23b7c4550942128c3b7839515552a6e0148167082209340088c35147d103e22a84a109462f742074a3f90aa221c40d88030c9b0c7c10c8a3e849b115411982a91a6228542b285670016028c03b864d008a0cbc7f68c450a723f5a0b3cb3d21da2cf46208b3d001e))) (q (q (ReplayFast.packedGroup 6 0xf42b18bf7089e2a4c5f9868b035201043e089ad06f2002a137c1a900821b3c888826e89db1e9422780410d9606a42f1830b0d9e121c7278be717ee13e42e785c90baa1b240e98337042909be01e844f03522fcc02086cb0bc61b3c34684ab04de149429f86bf0d761f041ce90c309da2aec23d87b309ee002c6508237194913b618581470f3a002c11b8ca504ee019c0198c6109f638247cb85e10d261f143b38d5d092e0e2c4f5884484df010436781a9089e1b2c01e85e30d1a2fcc276826f218624a400c8015086e43741cd8b11001608dc5fb8ca51bc201cc2e780270f270cdc364426f8352113c34684ed17e609bc1158fab0c3f2cac00544ed889e3c0c23d8d0c84df06a402086cf089e1b2c2f1801104de24a400c8015086e43741cd8b111b6a13b47678c030015178e1988c751556322c30f403d83520104365844f0bc600f4477879304560a9c54885650016016c752825b028215ec7ef830e8f27010436781a90f2624ac34287c113e11e4e02086cf1986113c0d485e311de00f4008892b0d0a279449489ad120e19ec6528de10786220444185e50f25279602086cf035224ac227847b09e20f0c4418cc30f26179488749ad925204f40c181cb0b0d24a622789e48f27233c3e38793125124ae888868c91df08d448c403d83520104365844f066208cc49580a3203226bc29f8fc9007a398c80545e380821b3c0d4844f13e20aa43e085e31c760cc411990331cbe01f413c45e3808206a436586cf02b2330c4f882a90f82178c47783c3119e1f1c3c98d7912532cec88748ef80821b3c22784f109f2144452c8ec721b202923e0c53f0a8224a20acc1a9089e08ac153867f14821f0408c800b06be23bc0ac83551fbe23c486a904109e123be0ae81f703b2329459486c88f830a9c1158945184a09da0d4c1a900821b3c36587c10a76130c31788ef0ede1f0429d84c3081d23be2278c7515561a6c01348ed85e223b23e0c1a900821b3c22787c10e32131c1bf8dcd052614fc70180a309f235d466947c180821b3c47e469b889e1a6a3d3c4fb14091a6e29f864707ba410c27c8569208d106e606869a835306a402086cf0d96113c20d84c312764324610876f09e613ec3d587a71acd1eae2b18dcc8f4f130c34682811276019c40d882f04420c5454b8d8a8837010436588870e321e9c02086cf08351e9e26381a900821b3c2278bfb06fe0a4c6e6850d090e008c75485631c063a0487a86c88f4b113c7fc8e0917fd1c6602086cf21111a2e02086cf13e108f62b18095013e3144845823c89db1b242768c8b084213e452c8d8e89db009c6878718835301043658887089e010436586cf0a761aec0d484ed0ac619fc10b8865103620bc50e831513e513b6443841b91e6106a247c7c512fe1d9c2478b548837219440d882f143a0cee17087c10e710a4e22784c717f60dfc6e6850d1a0610d41db41a980821b2c367853b0a7e06a4432881b105e2b8413ecc11143906a60d4827d044a00445b7427d801e27c422784c717f633bc2868434835306a48448225898e256a0d4cd670f4a220a020c293008233ac0d44041844a01020d4c94d0836010422783c711de06a436386c306261924343868906760a0407584f909e63fe444385c50ba6173c27d851108f6238c18584ed03fa074c09086371da63cac2f6827c8c6f36743e287311c4e200a276c4ed0e9a25fc6bd8ed289db31cc40141a9808214fc2a081a9221a1b120d4c2930a8203ec1e388ef061625340088041089e1b0419d81a903e207ac2b1867f0f5617642ef8df118a213b401b80ce83530f1c4a6888700821b042a0833b14b62d141498ea9135a07c40f580110c6e23bc20d81a90d161e9c479c87f0bda220a3d3c689002223bc20d8d9d05260104227828102fa05240e7801911be0e14244804711e63a82345c44f09ce1eac23e867b0ad23b520d4c3c7089e1a2c3d382810bb617840d48483090e13ec023888704fa36743e28731142f30c44014637889e15ac31b867e91df28b4149479f9916009a149c041052635ac3cf86c7191637ea3cfcd6b06721e7c87c86c28f3f0ce4477429380820a4c112c2250f3e322c659479f98ea374430c88ef0d851866323891c85270a4c52d80410c321b1c3628c8b0a82443230cc94d1d52113c0208b2d073a18642b1879f0f9e002a30cc041089e1a1c30c86c318761924781833b1b2241f472c80eb08fa35b230cc44f165a1504360833b03e2186450b8a87957606a42ed4a178f3a402c00546199c1213943d5847d0bb619ec0e79090883701047f982650c7a275c2a0841b0cda0834013441b8082275c2a08ff308362674013441b808209946eb884084fb345434d87f883532aec2bb85de8083113c0208023004a14fc7f986c70d8642d418989330836108427884f909f638240d4833119f60b3416182cf0bc6186433f827d0f0a1a1c2638e7719860bc414a869b0f8a1f2c39886f11cde0d0452f81fd1b7d1e16155902884fb42d430c821503a6044c2b6800f13e2131c59341a9808214fc7f990db0d0e1a242639110808301040d4864f1bf61b0a0d4c041035239443c241a980822f64020844f04fa06a40b787850caf0cec36080eb09f22a74003800906be2a320d4c04104fa195c34482ad03521e166fd86c683530cec36081a88caf0994420427d924e) (ReplayFast.packedGroup 6 0x2c2ed8b4900b632b40e145cf92ca2cc42e7802697ff343427884f307ae025457d8f0e97b30a4c4b2863d166229442b185f9015e2e242c085d90cd232b4106877e8b9f0a4c31e89ad0b9e1b2259ec44f1a1a3c0c39545cf889e30ec0f58f0320fa14442868afb0b9d2cc614989ad0c7a1a6c48e86c89623158c483469b8c8e0f74498869a888f111c1254ae18a1e182418086aa8ceb19d415d49ad807a0a4c29f862f0c7a1c64478884b0b4e16643f8888f041a158c2fc8b890cd1204e52885a30b4a158c2fc89930fc11c662d188428c5f00f44b28e8e852700f4149888485432874411429390260a4c31790bd0e3212ac150850f007a26b46068e8c935b1b6485849699d862f6412d42a18e32143c40984fb052618bc85e84ab08f600447468f5f0f8a1bb43418281054226b4528462f8e32143c409850d1c120a4c3178a51089e418c5268ae1001615941bc890692670cc4598462f807a113c36c8aaf0c5e1b1c1988d691266108459e48139622204c01e84b30e32143c4b48bff181b30343e28c258dda291a608c20f0276060a606ce0909f63bfc34b889b0282159c2b282dd180729740054bff8e32143c7464969896613ec4b48a4696231c642878813007a12cc27d8e8d1ebe1f1437686830b460a5c3fd48138e321434704803d16221204409822d19c6371c761825b06622f6609d82b090271c64588850d1c120a4c227881314a2418c1bc89d316b3002c570c0a314f243d427c84150cd206fc0e48cfe90271c64287803d10260cc457048138e32143c01e86d910252c4601e87190a1e3824288829316222d6452890631bfe161a5acc29314a2418c48385870aca3ef40e08cff1c012cc61198e3b185e19143218fe6962300f438c850f0526113c36c881306622b8411688ab1f9e19fc70188aa95c312cc456868316b21eba409c2930d8d1c66149844f09e213cc5ee881312ca1c64254803b01d2009c6108cd11fea38ec39588ef15752a5e2278a968e332cc401e844f15c22c42348c7190d220d02345c68b1019244e406891310712cc64b2844f052613cc278809b1622113c55d8ebf1f02186c4e94a9789e62f9c63049658b3a2a5a409c44f052613c45ee84f3102619144b284a915a60cdc6104a938416173a409c025052600f440986d921421b0a4b2c03d089e0a4c27880250e2e3f42409c025089e0a4c278871709e600f463180bf006a22ac4c28e030afd0a4e29f89650a1a10cc7048511102600f42a08293004e212c322820b0cd2186c5494293902600f429f89650a1a10cc704851109f61e7429d84b311e2191410582930cd2186c520c891148d0a4e29f864506660a4a4b2c96510261e742a0853f0a7600f42278bff004e228c41b8b311482398c1bc8381010e10cc5ec85e10c36026400588ef13552ffe409803d12ca1e7429d84b3089e29445208daf1cc60de41c085410a7e009c29f843317b2178430d857d0132002c5ff80c1045e097a5ffce8d20ca1a0c14082a102aa08340bd4bd98c8a19a4105801b0132380c8574b398b2e222a528c5970b4621124b2c03d12ca2944598c84b152716644474965889e2a4c5b68e6319f225941bc8a4d00152596409844f12ca08b433f88f119ee15dc32283fb0cd208344204965813614ec2a0853f12ca0cc41198e9f10812596409803d0f3a14ec25985410a7e22b434187af12fe25947468b310866006c478820b0cd217842cb88cf10092cc61ba894913e6002a593c09b019226244784b11807a2902546c20f0306073c33449f38472009c0ce891d05a5204e01e853b13e62a3427d8e090a1a143c5888b271b5e3a3c2598969116a1a0c40989f1052e04f476e8cc2964f3a3c25989690d0627c41408907027a19ec2c38cdf052e22ca4b4c7af12fe25a2588ca8d09ce382429f8b11123a3e8a588c53b0a7e0e744f98a8d09ca2ddc2a085e3004d2a3601e853b089e2a345498ae19b5e132c2424a978b462122549c44f0a7600f47e84a8d93e6294629d803d089e29345208b6d06f216d2520c44f1fa127ce01e88aa93d72964657909f1671244e10d82df052e244a4f2c09f153926ae72a8822925721bc50e882491231ebc4bf87db9dfe221a3d2c72f12fe3bfc74a88908f3b1b344ff474184da206a38cc97f0e86233c345cbe11071178e199907b0015173e21986688b93225c44785e71145106e4488e911e590a6641188a310161f6c7db8c688527382428684e70326082c2198dc305ad09be6f083e3153a005c6c440419036010440141b5845a3b0c17d81c105b106a622780070476028c842808111fe11f40224159866a02846af404184320bc420d403d889e010436781a9007a14ec38c8a311c6223bc2d9403d8352010436786cb089e00f42638e31036a05642f190c304de0a0471a829309da235464583dd09f60c4c14c85cf0a7e13e404385c88b9f1fcc4488839135620322e4cd9905e21a5c3df8741139220ba276cc3918790a4e0d4826f1c6a0104367803d036a38c4227815921862fcc0a384c71c9e13b41de8007168106d6263868d06fe38d46ad829282b306a401e8e31098e010436786cb089e09bc153815906e217246d7848509f60a642ca81b48b930cc4551823314a215b2137c999007905660d48d39007a131c22781591c9d00f602086cf0d9639dc0d480410d9e444413780110352)) (q (ReplayFast.packedGroup 6 0x38ec024804506fe00f422784f109e61c5c6db8b2517ce04dc189888502ab291c3d688d90b2e360a09bc44f1f023afc0cb82390eb2012416981d103922d5c242404582aa00340248759089e01142888e09026e186c4e989070b0e15940e3800b070e190c2178668870f27940134137808a13ec09b8155001a1d643ce8049007a113c150841b0d92190c0138387091f130467a441b826e011427d82a102aa00f43ac879d001a012422783390753009c6db8387964a2244442833791c236e2150c7590f3a00f40fdc00d035306ac150415995c213e209bc00d02b21d64024844f20c62a5c2c389b31c12143409b856516b105660aa800d0eb201142888e09126606ac0d481fb0c86056401341fb807a01243ac800d008a382449981a902aa1e740c8833683531d643ce8049089e06a40fd4337855e3824288844f004e064c727842f041e2a3433483ad07de071421484eb1f8a40ec0054299834e309a105c8a310da3bbc41141fb94f2028c0ad84f883230cd4364415b885e334a0aac03d0eb21e74006844f004a191402284fb0a2238240aa87930322001c54e808703562c940ad861b0b0e048409e8b21171e18dc7af415b82b60a620d5c04909821dba0c8c155008a14342888021004a00342278d8f07c60d7c471803d0eb219140228021001a113c0aa8d8f0a220294570879309f61e7403d89530541056e52387af0f5a25fc46c8eff125505563ac800d0c8a04c619986c8808b2a5c006c03d00921d64006853f0a82009c022813102aa001400385e309f60dfc29d879d05410556024837f1a7104c60068049008a398c1bf8a58808b003402281310462402c02d8e0917b209f2098c03d0a7600340228b250eb214fc2a08027000e00143ce813109f6144470485e30c36161c09e8885171a1ebc4bf8f5f110d04c63ac80490c8a001c002844f0262318402c8f110c360f8c2c38019086238e40a14045801a14ec22781550462402c02d84e7008a34e45a241558eb214fc2a0800d004e055400280070bc613ec29d879d007a2c9469c81aa82ab14fc0068541004e04c401e853b164a1d643ce81548263001c3ac879d014633e411d833305aa25241f1400d91e201240fd837b06e20dfc00685410a7e14ec3ac879d007a19140058747026213ec704820b0322056c150cb25035504c629f854100920dec1b8800b0e8e36bc117853b007a398c5948293195e3c34098825a84fb05042c341fb801a3f7c3ac804902f6380c30d89b28357290441b88a310da208c13e8efe82f700f447c415590fe221452387af12fe2204443906b105d00364788049001a0dc41bf803d0eb21e7429d8645001606ac27d8e0909ce082c0c8815b03f62c94157812f0f4a1ce43d78a47106e0a84436412f84160554097817a83f70ccc7d1415b866e056c0fd41ab801a398c043804906e2002c3ac837f007a1e7429d8b29164a06ac14981c383860a6641b88a30b9226aa149c33702b608d413f41c3948e1eb446c85970b9d06ae01e853b164a1d64322804906fe150429f85250f3a0ccc4f9819d05ba332c0a5815b02aa2c846b28e0d112e223c4368823091e28620c9ce0d16c900362a0853f004e14fc3ac8049089e064c7018dcd1366160c29889070956178430d8e0918c22f9c66284f707c600240a1853f1c12113c6308be709ee0f8c0048047007a1d643ce800d03560a4c6ce8b0d0386244a149c645066e0e1a0e1c8ad15fe0b84417400d8eb208345f38047007a1e7429d8333135e2c9c16b82af042e07bc0068b0c83271d640e1803d0a761e740c9888509f62c9452041938eb2070c704820b09ca139c3228049089e0ccc0c98fc90d360b5c33d836103ca19a41d48e4e83871d6429f879d009200f422781c30526318400a8047198a02fc27b83e30012052414c88c9101620dc45185c9052a2e121c3c20d1f210a6622784f707863184023848309561d6401e879d066626241c389af042e06140f381ef16ea0abc0bd841b0b920a6220dca470f5e1cbc3c7841b110e22042f385be826304c415845cf8b9e2012495c92b10712f660f28dfc975b008c1ee8d8e967b3a6c456880a96630cdc7294b0d9016228c7db8e9b18d12bae36c86c695c310741ab8a9c9527397c07586c8935b0ccc81a481d8146380a0d4c049098200140d447b7866a02846174759807a1c3645d88848c5f380c471408599821702006ca470f6e1c343d7872f115a05ec0c08121001a206c12287ff00da02121c3c9c10c5d0dae1b58759070d1d1e67189f28d37139c7048fa30bc518be6308be7197d173e40e8f9b1aed0a4e00b837b0387017c6304049852618bc31e80490386158c2fc80af171217642c0866903ce32b20e1c03d0b9e0a4c4d6862f20c2228c31e8049106e113c44781c300462ffc58684fb0a223824286880b1dca2bec21987c50cd21cc410787a30fe1070e01e85cf052626b43179061114618f402488370d3613ec2888e090a1a2bec54983dd0386176c405818519160c4c3a34a939526009a34dc293135a2cf4024c9ad05262f7c63a869b15c201222e7c9ad0526259431e8bd9161a173c2b185f9015e19c444d8aeb1f523cfc7fc4b0d889e008c5ff85111c12143457d8bad086619a40df81c9038e237c60145cf97b2259459882930c7a26b459e85111c122bec2e781c3975a113c01283dd161a) (q (ReplayFast.packedGroup 6 0x7040d34135826a22120c8c64f0322009a09ac06f005e167409a889505220e3c59c41358b3a01bc01782a110d60a4409a838f922e1c4436688290cf2323c32b86c2870f20bc2ad8221051a317a150c59d02b6220c40d8711051a0652148c6cd136106ae47f84f51c06232c04d8984832b206c401855b0432317a0bdc855119a21fa037c00d005201bc442412f800e0652037c12f00de19240bd886515a616bc464419392fe1d0c13e417b805e01bc324817b155d01be0c9812f004a00bc43281d5148e00bc45d86450f26206c45d8193005e1914097817b10ca2b4c0f58793062620bc3d7897f03ea06ac3d688d900de1d0c22a822104fb0b845d8406f88aa00840128825171e0884146826700ce254c251806f07320eb40c0817d027e0aba0d5c02f004a07540d587af12fe41b4793422790be20ac42c881505c222d4110828d0f5e1eb417a8aff0e8623642f485eb05762de4133417b805e05ec45d420b801a133485e406f800e01ba0fdc82f062a206a0eac455001a12ac25c8e7909460e4c1374193825e0ccc0c9864515a621920c9c193066600bc5754193805e05ec63a8025032600bc097817b1c45064e22a8a79032622aa0cac393141504be442848d001a04bc454802f032a215445d86450f26221c0e1c43b105e206c11088b5051a0c543d78c5f0f4215445ed88808357165c148868283533a042794195805e0ccc45d86450d9104c649b813d003504be017817b025e123400688bb01bd04be012802f18ea0ccc0ca889d115604c40f989c11c06167c2d0884b025e1fc20cac33318ea009401788ab026207cc4e081939c0625942ce85a5025e1fba0bdc645122904be3f58d2a80df116c1ab8d8e805f150429f8027001a00a429d8865001a14ec0178c7501be056c524800d0a4a14ec0178c751152037c03784cf025e056c21d87af0f5a05ec3b18c1700ce16942c487e90496085c598415b801a2152097c5b702b621944178193071e0e3452487ad11b204ba0c9c17b0d060a3440d415b90a2217c415881505c23ce414688b504420bd43d787ad0f7225fc3a188d90ec61bc45e082b905762d7c0828bc90e4904be6ec881a80df00bc037802f14e200bc63a853b001a037c45486490a8214fc455860115aa2edc78b81951c8622cc090844911d2002c33f877b17ee085c16e88ad12dd01be32486cd0dd100be00680290a76219429d800d025e037c454852500de215452487af0f5a05ec3b18c1711020e344bf843b0ab6092c0178155905e221c82d8d15044e34942838fd2829f1eb40ad888080df14ec006812f01be0554454864503aa1494366871110aa10ec83788ad0d061eb40c987631066201c40f8c17062a01bc0a74193801a0554097871110aa10ec3d6815b8ab6200c81b882e825f221429d812f10c904d62cb8866825f055409781351192056c2a0853f1c0614c444d87470f1504d600681550a7622a42a08855026a2e342578281115a1f0471b4135801a14940aa853b115204d442a87af0f5a1d8c602897f087622044018887071a233c3d082f90bd617a410f821d11b904be442800d0a76149409788a9148d04be3d68763025d04d619981351c3105ee3d68763180a21920adc6450666028c4e0899b03ce338c218866903ca0fe467c4155801a00a4386413b8e8220ba09ac8e909ce247a097c855108612b4432404990aa28ac4324045910e2604523403d8b2e20c2006c03d110a0124006837f119100363ac803d001a19c447c400d808a00340248759089e04bc704850d026a0dfc1b88481027605541158a9117b2433c0ad8f210c8615b46f08db51465056e3ac8049089e1e4c36486691d9610bc0134155801a01140978e090a1a012409a8481027600f43ac879d06fe13ec0d4413b8eb200f41168ce3126625a209ac12f1c1214440228759026a186c13e413582aa0124022812f1c1200343ac844f02f62a4409a86450c86009c19c86c70cbe04ec2478d0282770edc1dd847d001e04ec76e41358eb201243c986c90672009c69c8511089e42742178e091b1e02940058ae102b604d41dd847d1dba003a0bdc03d0eb21e740aa812f09f607ea0aac049008a04bc2868e09001a00f43ac879d045a338c49987b7135a06ac0138643045a338c4d68027085e05547618bd9038e19a20aacb2509f611f41e0800f041e19a42f08155148e22120aac7af12fe04de3498886825f00f4024812f06fe23e2097c0451fbe402c227800d09e218bc0bd4045809201141b8837f001a1d6401e844f025e04dc79086450c8613c46f084fb004e064c1c38ecb00160a84767815704fd04de0978049008a0dfc01e87590f3a0034227813709f60a843c986c91d960ea209bc045025e1d643ce804906e20dfc01e800d089e13c42798717010e008c012842f1b6e2c9465081371d9e3c941898887110a0cdc3d787b911221bc40aa8015189e0264334800b03fa08440ab827b05021a446dc415586fe29640524137807a0124006844f008a13c438b8db7164a13cc043812f06fe1d643ce81c2825f01140068759089e04bc79086450c863ee2097c049008a0dfc01e87590f3a003471d813709f606ac592812f06260554105880a825f38ec01e82af00920644704837106fe1d643ce844f20322304275812f004e10bc21483a7151a064a097c2af001604bc0c94137801a) (ReplayFast.packedGroup 6 0xba022cedf1a2500be0178884807b028454e402f80e21154017803d008a01ec6f28ad3010a2abc052806f12a63f2c13940af8c1e19a2037c02f1bca1154011806f001a0e5420e8397082e363c27884f91bc23b3c6c689f70132186c3348587042205c40b5827a814b01ec0178071007a37945698085008a115455782e906260034011806f1ae602bc4a984a11a8e393413884ab079e105410583bb001e029427984fb1b1a37ac2918621019619a40b9826111220cda052c00f010e3a0465780a5189e19a40b98261066e1ebc4bf874320da1a2a057cde515a6115455782e90046107469c8d8e813f0a1c4124085805e01c401e808500f700f4038802f00f638ec3218107115501ee022803d005e01ec04f8647015e2aba04fc071005e01ec022803d013e2b4c363812f8c861b6204fc455005e33ec52683d9013d01ee022803d00e2003403d864707ba261c6458b8b1262026c05182cf00162bec46f407b80e211540978953007a008c819807a825f00f4038839514a1027e037802f001a002c47f8d8d034e3f0c6d88cfe808b00bc038803d013e0114083845511de008c037812f13d239347e3412f805e01c401e809f08aa245c0068395083a0e5c278899113e1041e22a8e3b046610841504045813e00f4038802f010a28fc02240859bca3aa45694045813e00f4038802f122e008c22a806f0aae293408389530942019c2558045025e282c78c8c2113fa23fc27c8ad1069223a428986a10786154418981b519fe291c0c287af0f5a1e3c46c888110360a1c042404580e200bc022410788aa109420e8cfb15a5027e01e802f122e22aa022c00d099a103a01ec06f005e009c04f8107007a0ce40d5403d813e00f42b1802f00de01c422a8027020e34840d58c3b01de03ac25184f31cba12ac27d8044807b027c01e863d115500f6083806f004e027c690803d00e200bc22a806f004e027c08381ab01de128c255800d01d613cc27c83d70a46032c6b683130351041e04f802f00de01c422a80270322041c61d80ef1b7a254c25188e907320e945888134820f00bc0378071013e064422a8027001a2b4c3638107026a158c5db8ad513f615fc568837306fa0444767909b001608f428a80751aa904d6017815b013d041e2e28c00813f00bc037807108aa009c15e8ad30d8e193c32c810700f2254c251813505d60e4c1d28a9d1d9e161c04f90c704fd04d6038802f00de1154013810700f2254c251800d099a0e4c54e809f001626f4706410780e200bc0378455004e0af456986c70c9e197c32c8135020e00340ea84cf032a0e1c6a3897109423c84074826f099a291c279835f07761ebc27d800f12fe1cbc3ed8587132604847af8532870f0034017807100de115401382bd0d8e2b4c327813503aa1964464838707262a7404f800b148e152c3d78d9d0e5e2eaa1c3c8c905d734144e2857e857b115407780eb02b2254a0c8c4551fb618240cd830119fe237c7448adb001504d6038845500de00bc0068e89020e009c05087d700122a72083c07100de00bc1c78ad280e3003403880df00e204d400688a9005e064415e864707ba322c36181070db202bc174867908ba2eec58a85e105d61a0c3d7897f1e4e345401e42eb85023322174c3dd0c8e00345d688d509f2363404c8afb1ba90af6017806f026a041c0c88e510355070e174900305d5041e09a800d032201c44548865001a21544438107038618f444141ab8d9231fc36341a9910e206c45a822117b61eba0c8c191026a00bc8308e22832304d4017906100e200340d481910ac618045db89fb17ee15fc1b9859d0b4a002c09987ee835304d4017906100e2003445481910ac6180456a8bb713f615fc6ce88ad02420d8c1b9837d0d061ebc4ae872f116228dc27d877b21360b7422e8241001604cc65e407180e204d401781a90c8e0f7455789310892373c27c867b014632aa0d4c1a9066a01bc01341a980e200bc09a873700de1e7a038c02f026a06a40c885570ac61af40388920835300bc09a81910d92158c3008de70bb240843bd4191805e04d40add061115505560cd85da82a31544125414f811e0af209ac88510ca056c524815b087606ac0c8802f026a054400688a90f5e1ed43d6814f12fe1e243b1822b20da0554011838709f606a43e6415592fe10ec037802f110220bc3d0855b004e08a419c81550d920e343128c9f0b250e1e4bf905a835704d444341a984560a946fa90a50cf206a20c8c151001a04d4037802f1c760cc411986c70db2190c01387d70142064416d894705fa043c08a811d126e35341528e0c82a3003409a84cf02a2220443288a903560652113c13f0b0d06ae1c3881a832b20ac79c822682a30544432419181420cd416a41519036003445481350b3a056c4648883051a221c25787af12fe257421d802f001a22040ca8151032213ec47f8d511fea380c09c89350b0614c41b18c0f1d850646116802f001a012451b86970d26011c1b182dd0bc2097c2bf8139028219e47e18e0282a301bc017800d004e1f5c05080090ace04e46888934820f221c4178107103504d6037802f001a04d41d480df02a238ec1198191113a10842d0859f11561fc442582a1035619e43f543a9826a167401783a9122e220a1d4c02f00de220c0138339191d0e3e647864e854319fc40e84f88523)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c37788031036220410c87068f3f2824661406b911200a428d8b610f3a011427d8873087a14bc296880319d6206c18f8283043228243ad88d906ee01a4035479d92ee09ba3c9c31f12d91e2e288802880b30164005424d843209323accd0d1a011d3e59b88270fea196c41d4499854e338409f874f045632944bc807d09322a423a7c22b054e329401080ef02ba34ca22dc45b12d51d1e0d1903a8c7718ec19386b08abb15745ca445388a61144005867913491d062c0857f02820e0400d4737897a216a21dd04f11090cee19d843a812b025427b471190ba13fc43d445983aa1ab45b08e7108b22afc59b87d30aa61bfa374c97316f51af6648894b19311a6e20080cd0a4115e62a28e4a89db382482b44b7896e1a0a23cc5630c021a942bf840113c1110625c86fb0e5a08fc16f824108f211047cc44e997aa1f9a23cc70910ad11664338a6f10610ee675486c5084e1b1a056c0ad01f6033a0e2c4030905049e012833e808b1a6c36888fd028a0114002869b0da21b2c11682ff024e0ee4007845908f226244cd81c50ef618042b189cf000a049c0ae8007007200fc12d89450d0a0cfc2bf802309da27da23cc14507721a6c17f822d024e003c02286d1012e00d44c2825b13861a1428e83fd08020f044f8445985fe08b4093800f0772051402280050d36116433f89cf038a025c01d8035130a096c64389c30d0a15ec28e83fd078239920e2c22d05fe0b646f180150032071428e89c287ff0a9c12d43b9808a1a6c11682ff08a6016c52e825b02821a1455a8484828b011400380050052113c39b88ff19f2402c4918b6c808b1a6c368804511f9018640d8ae3050d011634d822d05fe011412d86850289011602289c30c020bfc116812700c2178434d86d10d963e9416c899b030a0c4c6208efd0d621f443c785bd191232d20a2c2ff045a049c007804513861a6c3688c87027215f42bc800b0cfe0d641de89f080c301144e1869b05fe01844c2861500ba05ac64386850afa122a030c061008a270c34d86d1045a0bfc1dc814508f20ffc00d861d00ba068c65343ff88060ffc3cc86bd198d11e634d89c30da211e430e84030f321af42d4447991ae181c02e8d36828b1a6c3688749045a0bfc34284c704b205ac008810f028a181c0d381ef03010ee634d8061008a270c36886cb045a0bfc67482d901d60ee412d816b199a100c3cc84c71afd0ee611682d901d60a9c66d8685067e0094205819708a211342278cef199a32e4245419789061214201864a80c301144e1869b0da2185c3c285b2808b1a6c36886cb045a0bfc34e87371952011455a85190f0a145c0e08197001e096412f854100160a9c34284790dd2161c33f802306b610d41dc8840808b011408781c10016018439285651a1615fa030c00b00c2006c653840109d11a6e17f86a90d361c4439bc50f00511a6e17f86a70d52101434d822d000a1c94563801b185a00d46e94725802a032c653471185fe1a9c35484050d3608b465481c5156a006c02280cb021e329a374c22d014e262419f899a8d7b08b417f82ab178a3c8c12d816b00b601743038c2d014e008407581a719d11a6e11682ff0d4e1aa44a789850c2e030c76f81391bc51a462f582f70d291a2e28385e90d2504960928189049519b60e582128cbf261430b860106062b9232bc297017118de17f8a1e8c5f235c3554629993214a45bf4621888614a454045e78a4a2cd22f1c2191885173e37d87bf1405172618f8283043207fa2dfc60b1449165e24384011579164e1158df48a7719b429d8e46803f007c357458985ba320a2abc7d30e761e1c13589610b25152609f857d198d1506200825f1dbe120428e44b1904e21c4430883b0962290a29fc44d157a121c1c085208a7710cc00c82108a67005429044eb9036287441744cd95da28d225dc99710c912e65da800d03a9117616c82d301d631da0eac45d03aa2142257cbb311f63c7a256cb1d10c5123e18f881888bb0754566443b91f62d7a20dc0250421103e6178d6f05a90f3e4ea831f1b761f4a1d4c81b043237b20adc15b0a4a24ec03383cf1ebe13ec55e804706c225d41d443cf870e1f120adc4c3089a0f3c023848509f6056a1ecc88913aa206a1e7cb370fa61cc444383a99b3a285a1c7c74b12aa1d3c39d8b37173237b203ac4c30d1a0aa44ad8a5b0d960ba41d483cf06fe0de419b8075157a0bae1758dde80eb30840338ab50d421a7409e89d30b022edc005867b00ea0e3c4c48da2879f296c5cb8ab50d3a22321d4c2e911f90e3e4448efd071e0e5e5418f1f0d610e3e3e983878e760d86401881b063e0dda19cc2391ac10cde261844d183a24ea175c02301e2271471942e98da2296a019c44d090e393c019800712763d5425242bd890e113462642a182420922143c88314ce2222139cd81110d09be25d884283ff0bc431440f986820d0c0ff80f884cf03c40f6423d80362614565420b8cf619f41b041ed8a9200342a741d5887a10ec43141ab88a2114c0054195835215fc01281ed032a19920d4c57f162619bc0cac3af1711064621e887c82d708b412d8ce500ba372a0adcb3713b23d7a09ac29505e213fc4af41078d761af407a40d5a11a390a052c0d701aa099a042c5ff0f76199a03dc1410b0101c6324879280df0cc4363402f8c8a41ba006c00d0052) (ReplayFast.packedGroup 6 0x2aec5f589eb09e1017e02f80891105017e0a2850f089e02240068441098606646318a9717ce2cbc629854f1b7a028c02f8cc50476005416b8a4d034d028e2878005014508ee02f8cc5213d066622084c70a1e398c04d823b033111062878145089e120c82880b084770e044c28e208147113c00680a3047623fc6298b2f0a9e36f41a443a985b226240d343a79c3a2ad430b8cd6850f044c1438e1c807708cc198806f0d8a109c72f864f1bf207cc61382db060600ec05343878b421f9a174c08913e107d60fa81608353200c22a844d03522154439805304de08f444382e9022635fa174c1a913e108f66c08d188353113422a808904e6200c42a8873110e280c029826f1a2d067e2a18db2832316844414187917a067c3e0413b8c8e4432089c1130276052e22b8009000e294c26283930552128425280f115b104ee0449088822702242468883022626ec2cf89f4822701d404481130296064440d8803043204ec03481871c3a0ea436590c711122edc77e8d308277206c401821905162eac4ba813a822701d40448029022606a40c88d9d11062eac42a887310361cb421e87930df605c42ad89fb110106a604482a914a600440c08e4103d62f446e2800a83232dbc155879e8227044c2b3800b0322061e03a80691c3a1b2c2a880450052200c42a88731112206c0c3843d0f6d064603b8a2e830f222404488830ace19e4292859f10861e743f88a310fa6019c1c3417192ee1b2c444411380ea022401483a9001608e4099811f1efe2edc2c189350b0206143a4819d12ee131411e837d0bc21a7c0be86cb11120f941d383b10a3e3bf40898027085214947c187d10f1e16f4440412b8b7a2162089c09315fa0b5407784a681c30c543ed40d19e122182044c6d102263354714808901a21ab47a740d181121b440898e290d1205c4343812b098a03441408cd50bf603845ba90eb088104ae044874e81a302243688687098e1d3a044c6d119d605c408986a9156638a466a861101c2034421c8089129a04aa044c0d102e21b440898cd519d602242fd8687095638a46ce80e102ce06a44bb818708b2134443941878da2044c66a8e2919d6022425780d102ce061c6ce8bec830f1acc0c840d182e21b440898cd519d617ec71480e1096205c4368811319aa33ac04484af0bf61a241408e291b3a03844ff82e916c22dd440d882f0dfe19dc3e9873f1ae21ae447b40898da21a2414081131c52335467581710d522acc16e86110bf61784070800d01a20ee43228555100209943128b75025610e440d882f062a0222095c489197233dc09540899b3a1bfc33b87db0e8a1e4439f8a2305760ae447b84ad020a16ec0c383c9078a02222aac6ad01a212e407084b196ea3674407411382e2184c55a88e901c217ec27d86d10d121a1c25581130e4a01a41548d9d106206a4262845981c221fc439888110aa05ec2aa843d120906a60ea8b6103521164258483182e217ec3098ab501c21c9403481130da21a241548d9d0d5a034425c8b75101f19dc39a8baa90031b1407986c28c8b009c0f68645124d11064028831043611023a7c0e110811c9607090ec80e701cc00541138da21a1c34481710c262ad447480e10bf607944d482a7008a28b439286ad01a212e40898b75042e19dc39f849a8e4b2dd439284c5108106460c888608e4b2d840ea8113042e1bfc33b87d30e7e1d3a089cedf0e4a044c6a446b9864a1ae23fcc2ab04b519be0be82ac875f306c43a41718da21a9435380cd0d0e05c400d81c90f92131c014886282e31b4406680190a2e0ff462e8069145a0c22070c6d10c16038434486a50d4e03340e4801b08020ff42c3817118b906a640788010ff21ffc3fb85291485038630586d10cde1a1c35286a7220603343e4801b075e03820cac1a9032a160243ec1ef02b9015e02b849890db117c2a548638d4a2e0c35348578ace050a0cac195038e08422a0c5410d5508c6118805704bd01ee30b807a9097117c526483b8d961b1c3628e5f1053109c0f64827917a3e7240ec057012e417c4cd47c38f861a342c183b3002117be6328989023617ba40cc57b09111eae26387aa8feb068c2b1857f0fae0c3467341278046049a3f8c4c5117a128a3f5c22d05b10eb6156817d00220eb41d9820a8fb7088461b8b5e8faf19e42ec84210bb91f0633c845708aa1eee2ec85df07f20f823dbcb6713a91e961788d1e8e0f0cb463e4229843e08a44018045105d0ea611d8d2c849b0aac035c6d50d1101a6014851b008a200c014851b00d61b2c27d816510aa21cc444843d052a014c38387d30fb21d7c398873b0de211b425589bb10360ea410c831f049a01a437f82ed0db51e7e52980108e0f00a428d806b0da21b2c14387070f3b2224441848d13ea26ec40d831f15411c1e014851b00d61b4484042878052146c03586cb0da2011427d880310aa2d844328c330eb62554143447985b20b4c075833e86d3252c693406b80d633ac40d406b90aa00a428d804509f601ac4bb879d10e6200c421843d04320da4504887f0eb61bec23c8ba280d7215403580290a36011427d81d503f3200c4328c3311d63212035c8550a4a00a428d804509f601ac361806f0d8e07e41898335004e245c323870703aa200c40d888110ca08642ad86770e7e2c3a383c9770f3a1c1c21e88728e0f)) (q (ReplayFast.packedGroup 6 0x1d6e26182a700651d3e10c898b15351d268238ed48e4b12dc4ab8cb68e0f00a42278a9c8da3130c4dd815a8d771aec07480048d773d4407480a68d730c7c32b46b78a5e0c8c359468b85e2320a327c0530479192e077807c8c6b2cb4005443580c60cda205c37f081610d44d985870032215a24bcadd0fa61d9c3c3849713ba1ec2315c593214a338430fc565001518763678cea8c230cdc243415b898602244ad814502b5181672d825e8c072d4409c81aa8b43011c76a45839a4a1a2c37a8c930c6a1ac2122c21f009a09122aac4c11b99024603980911da9153e59d84d30d25152636586c48a8b06ac33f40f9853e03e21c7c263071d00ee006803a894f1ab46f9449f811220ea24ccecf1e2511b60768a92882340b45d543f9852a1e9218cc0771b350c2e4098964848322f478d423788923afa08fc22f023d028e11780a2826f22f451840ad94e6337204ec2330e0d016e2288bc68017016c0054097812e002a048c091001501de04e800a80c701dc0054037806e002a021c043001500e601c800a806b00d4005403f807e002a003c00700c5029e00380a680ff001c03f4005800a029a03ec00500f901c6012802103da01c202bc601063201062f086010132015c1dd804110aa09cc09b87c50ebe09cc0ea8e71121e11b2020c3bb03ba015c04c8c510c0a18042fc8563110e01044dd84c504e6221c0d48aa300220aa428d830b10063d7433f8217046e018c05680210426060c0908295048101062f086010132015c1dd8273028a010442a43bb83ba0d4c2fc908886b312d4310435388a61eaa137cd93114d095607280ce846309bc42a40419006014c02041dd8bf208120c3c2ad1331059e484807e80c328e479e405780ae08ac2b181670c02015c116822b0bf2220c40d882f110e07743f4405780ae026462886030c0217842b184ef0cfe0184007818719c6095411883bb117a03441ac8e710a3609cc361881d00160d4c626868504b6011c44388c300910eee2b181390d6e26fc745816086b3180c6718afd0ac619fc04c8c510c0222f406881ed0a36108c20c881d186a0eea12ac6490c8e171c013833505a5047e09c811e830f061c118c56309de17e44f841878ac613bc007806100ae19fc21c809918a2180c30085f90bc212640c38ea904aa12ac26284c710da215413982310afa34ec1dd4255801e178467785490782353c1b1827304aa2154238804704be0b747688695093e1f1212ac2730eb61d7c46c87c50d2610420c3c5f90c06015c03083590932158c277800f0cfe026462886010bc20fe412a868516b6061a12ac687129a1b1425584c510aa146c139882910da03b4073823104a2095406742318b060d8c1b98e6100161d7c11887c505ba1a5476841878d0a1aec6778545030d0fe62b184ef001e018402b867f0d8e38fc36486850c92171c677854902c2047c45e43598ac613bc007806100ae19fc30185f919be1a34670857d117a0344264849907760d641cf8b4107f1126621a841907f33aa471f40d18f9e187a030c5630cfe13bc30182a719be3384652803f0931015e62886030ac603441168ce300c20a9c510805704b50e1e294831f102d01862b180d10c06338c1c388270132314430085f90bc2153c0308313094e1f3c1fc44a7910e129c444406188722d84116899b012e002c59580608a9f2a2c06840619ce201844324387845a158c0d1813915b63a2c23c40d181a218042fc83868a970a9c03543878daa28b470540d18c0202642fc85e10daa28b4068868882cf0aac09f87c281a30a0415384af1ed6059c2a580d109fe0e1c43c40d19f5e03422a5c6931fc21f1439d862b1851129e743827313b5059e2088a4b1ec10266302800d08b20264253854b02cd12c668a882e863317e475840998bf222ec2fc8883013200a44424099801a180422c860518a2178470484b10632113c5fd800d1dd6113c5fd9087224618ac2278bfb01321f444bf8d431b0d026622786af11a614945008099103623bc005454b8962113c2b187cf0a96002a18cc8a3114a0c6441b44ed8132002a268c5e11a290346415885b10c2034440a822117e912c622783df06f213b222cc4a708b200a2256d0d10015129e44285f911751166628809b0c0a113c70484f707be115e66e89ce85431aac2c382dd0541110633d827b023232921fcc45100150f1e55d87b31972175a184c6a90a322b1a120c9b90481098605c82f11615093e2278e0909061214731837b0c9508ee5de8888839f0c7c5b4414585160a543fb405f80be00a2051c2ab116d017e044800d089e143c02f80a30f32318c2638f110786051435585e1039e261430b805d125214947398efd1f061f443c78c671101073e04480a30f32131c008805f078e143c0a286ab089e318c78883f90c3a073c34281cb0333060c2d4414581461e6426380110a1e113c02f8c631e220f1c34280890d3e045c2c381452016405412783d30cfe002c08c817f0b510516287844f1e222f9c11d8a8f18a641ca08bc0c9039a095c18440a380be0f1c2878089001a36bc73180b1010e1a14263801101460e0408b8c4b0182330c18481cd0392060c0a24117801a143c73183790022021c6d7844f0d5615dc4c2857d0cfe0264130800b1986045c0bf8145988220bc77e8a268147017c6d780b1098e143c731844f0112) (ReplayFast.packedGroup 6 0x19546a185e10bda0b9c34b800108c20fc45e1872f04362c7c44785630b02048412380bb17a500064bf804f0002049442e81c30e3e1c3c17c88a503120b9c34b8d430e861cbc10d8ced0062091c232804d003a092c08582ba800306244bf81251a8617b45e182e715e61a5c3a1814f00022184676808f806202d462481af020231ec391403192fe350c2f682e70d2e0fc45e18af30e86086c37386fd0c8a1c5438d8727049604b40d78031011d00060a7897f1a8617b4173869707e22f0c57987430e5e086c17c81c30dfa1c3c38f871b035e0074121829b025a0004047c1011e8900764bf82f905ce1a5c6a1874304361194026824b011e037400e414f85ce1cbc223410b864e0ca4085814e803b3ff44e4801d021506264bf82e7009e049434b8d4307e22f0c39784cf1906141438888610df233b40c48447853a2ab20c4c97f05ce1a5c2828d4307e21d0c10d8189088d077e43c8c8310b506be173821b057631240ef81ae888f191412542858ac618f42ec4125801a21cc0278885024a21fc14e82e712fe1a5c2828d4307e217843a1872f0436250c09081b90df20624381824a8313135c0c4810118910496006804f0e5e25fc092887b0ae6350a092c04f12fe0b9c6a1869718460fc444285050df21cbc173821b052e28446678124809f0a14027897f1a8630543a184470bc20b9c34b84fb09d223ca322c1b91c8a040a274c6cf04ca275c31e86c5062603cc7fe81850bb62a1c20f8b970c89111e223897f0d1e13a2223c00d050b111c444404f888e237443986b5009e1cbc347821b0dbe09cc261881b10ca110c142824b128618762a881210ab62204239c0410b01013e22388890d6a25fc173868f009e350c34b8af30bc209cc44085630afe05461bc847321a5013e35a872f12fe0b9c10d823f056a220c367861d0d120a044a181211396104443987e91102130c702804f10ca110c0a885e10d32140c2b08bca82a305440ca46b58e5e25fc173868f04361a341408d430d2e250c12185e109f6048402385810cf2121401482728c6304846a944978716125a00ec01d011d13a61398a6a888f1d0c4bf821b0636280c4e486310d6a111c014855311c2214a223c97f0c62111c10d844f140613ec39782e70f061a34242828115dd111e4bf8a030e860c6c31889c9088e15bc397821b11c613a2223c447056a1b4431886ad16c221943bb8e310ea11dde4f38b3e8d6b1cbc7534631888e19544bf8a030e860c6c4e480b5119e0fc410d8bc10e5e0b9c14a82430dfa1e542fb863108ca445a318c97f119e111c32a821b0e860c6c5e08a0307e2272405a86fd0f2a17dc7fe85b900261ddc285c97f14061d0c18d89c9016a233c1f8821b0496135c285444792fe280c3a1831b139202d446783f11ffa086c5e0872f05ce239401586fd0dea1c6c393870f088e1ad446886310e130a545564631820218c409646b58e12216a318ca03016a0c6c11f82b502ca3d4c7be8b7d035e1d2c00e863112aa023c26a86b4888f25fc4678a0307e21d0c18d89c9016a086c5e082e70e5e3ff447286fd0e361bd402384fb157a0a544a1810119da04b408185ed088e21aa472c295048515ce2b98a1091c7154c470c4d70495040e2b8810291bb003444448d59c123f246178c211275234e1b88d35090d23360088c1091970aa431580289187411c16c48c199ba0b6211bc449046e2db427b48b78ace3892184c4e11c360c22270d0530d49050637386f90e2a1b8c1a584e0812b112406680c9012a0f7c76a4111801215ac43a40d5839a032400d40b18ac6160406a8141089e003433f8111006e02c452a41418986158c2c08c9701aa20bc1eb800d116e230c444808b1006050409c88c0918704cc09e88c1803613b47fc48b78ac6160464b83dd001a2cbc6568d08891f112482384f7208a204a1c3c6af070e1ac21d7c595075d0e1e1c3848e90ef21dc27f885891672c24428470b995a0094186437d8ac62edc3008c970afe0c341be8373004a32b443a42bd84660af41e08be7085e103c04e870a915b337433f48ab86f2115a44dc04707fd1f9e22684c31c66129407887e6912b178434c486d954608cc59581ab034621d43eb886c912303ac00240d1845a03440d188e50e8d21d62ec85dd08420f82436c94910ad218e5a7865090af3fb416948498daa2532205c00f081520ee6028f650ec92076432881b10e62074401479d889a130c55e879d090d20de591888290633df4440481d88860a1410c8cf29033110c5a1481784662f5c2278aa317e61d64823809d09ee314c0138dab1529204e409898909e613dc20f80269027028448042f785ee2e9c615480f97ce103a205c37f098e0f041de8417081520261c584b516a90ffe11583fe860b2ad418288088c3f159c30f48098a322ad44c281411012097c33d8e5b06f21612404cab5028214644c28481101115061d3822d101e2ad4287869d0282150412f88098b0a202430f480f845a180c4e189850c2a017476188190cfd09264b382488fef1b0c36283330af11fc669a8d4b04811f9e6ef90bf070a121a3f2c0bf0d751f6e10c831f180e233a3e7c0c905ad1f0e2218cf28f8317b468a45a78b4e1f923d5c84715e621223d2cceb13e103860a680e08f3f2f9c243479d880233da191c32313d9067e367899d033e2ac23ccc6cf1329))) (q (q (ReplayFast.packedGroup 6 0x1a1c2638f668933156c6c08d9704322b7c40144138a4a178444185e50bda220443f85630b0215fc2098563093214945b086c3192e191c1864499816200a2209c41316c21b1c36183350c8e1812209c029089e02b44e743958d8e1b0c19a86430c090ce601e844f17be2aac70885ff0336409c05685db11862e44209408f889e143c317809b187e023c2d840ab8a2e2ad42878e1f01560ce20e3c6790909060621883c082ff05fc0e38180826f131c1198b2b089a12645f98395026e018c2a68021065e1c2219bcb97157a0cdc1e387b31e6d0bae1758b96826711342618b97147a148208dc563077616042bf813306f233742a240378986113417886971062233c27d85630bc2120c55e805b1a9e0e0443a811b006d1c6e3bf8da68e2b0224102470d86621e6c71b80f10e1303b45c347038bf2175c20a86648dfb082c66e44f5804a00840f6428f851e23d219ec52509ea2d82175cabd05d60cda13bd0fb067908d611a82768dcf10941ce46e58356130c35189bb0dca15941bc8a9100651b9676780631949105e1bf83bd0782105c6818c4d1b9914ee36789270a76106472346df845a068c2a2433d96660cf2368c37f17f63134229800e8d6b31642a6440b80ea022420546a38d460de43ad449f893e1b2c04486051ad22002351c44d0eb623bc21a42e58a320b920f0c1e1035e0b964c282e48d3306ac244465f8a862e82299c0190a65192e1988a29135d191600584848c5b0ab44bd46178466261430b869f0cbe025c63846139df240d2306c865103601b41b0460583da009c76d86c68bd72ad423d888c883731743e4841b086502561c0809488b30dfc20283fd02ea2f3a1e9c0dd16dd0c8608b8584846f411c11b411d88a63562079c2330c8a009a04fc13f054a1a8a04ac60d0b0d00f62278021014200f40048321012a08b41a480f309f20d7c33f4095864200f400480a1089e0254287805f17d6280411b83d30e1a181470f86130d550256190803d00121164050844f0c5a14946ee809f0bd61f444bf8095046e120a04ac4fb012a221a04fc03d00120c8405080210c5a03cc1a4867b013e0564011844f098e04745f5847b1fe10476190803d0046113c2728717023918b601080a10642027c0ac800d1112116401e844f140213e427d851106be2a8c03f8887012a1efc07e80f506263faa2f5c00d0c5905662278e4902b238ca04fc32108b200f40508021089e17ac7248a0109f2056427d835f15460084724800d12e22a1403384ab0c96291c3d787ad12fe236404a880d04de027a325c8231146202c7c98a98864300f4227832107be15a45f58e0903363bdc0e88c588bd700f400480a1004217ac1198645865e0d222f5c459007a00240508021167a22142f5834901e6280427d8887012a1f143768b250d0517ae0068459110a2cf401e80a10046113c10b85eb0a4a221c40d8a0109f213ec38b80950f8a1bb434184ab1112200c243831f008e07fa2f5c887110a2cf42f5862d9f1a22222f5c7d30fa21bb44bf8683012a12ac25984fb017504762448605002a34d204acc150d2500f605080951402143c7fc800d19ba30bc01e819b04b20bec19780ef09f6113c5558ed5008e221c40d88ed1005025601e8cdd089e03cc0788fc9012a2faa01ec44f19ba008c01e80f301420b6c18c811d0cfd116622785eb08b217da04ac0a105aa30bc1eb8f7b012a006a22cc62d08b2237c646819b1c1118b61bc8565001217ac0508021069208b44838ff90c0b0024010844f1c12069c5f5848918b20f4c70f8d6e8bef293422b83188bd702840798ff9089e17dc2f580a101e63fe4077844f1d960de422c8cdd13a63b522fbc0a101e628047fc844f090217ae01189071622159401e45e98aca159c4614495892a338c0cd90470fd516e62f585e90de916c622788128b4f01b40e188728b1713ac43245738dca1c522b8c5a7107d05366ca821900da1d842a9867704961cfc3b28269101205343f0450b90de17243ff43afa20e14a41d7887884d701b4147826a839f073c6cf44e98fa61d9c40443658c361d0200fc52909fe32dc2c589d1180a20ec3b28365003d11e667383f7022109de13d864b04ed11962ef841f0f75111e35d84a4887f21e427f885a86fb1b143618e850af10c9e2608c0885f30dfc30f848685cf04fc4a0858685cb2f3c09e8ab4853b088c316429b8346066c03b809307aa006a12cc0210046215c23c4247956e2dc42ec41c3863e1af20d7c4c106fe114c51e41ad8cf222f40c4c10d0b01053e182848907020de46258604825b114c5e6410b8c3e1222081c13f04b219ec4f18e5a8203025c00d40dd854a18aa05dc371090501ee5db80bb00f618042bf8c9706fa0fd47598ab5202902ee0d69008811f0f7c66e4001824a000444440318b5a213a00ec5ad112500064bf8d4305ce1a5c1f8801d037200043a1821b06363ff44e48101016a1bf437386f50f2a1dd4018824b087e142a018c1b90ae216e42fb401d8e5e0b9c3844001809e1cbc1738001155a0a74442400180021d0c4bf82e7009e04945798bc30d2e350c1f885050dfa1c9c0d784d70e36086c11f82b50496040c0b285b11d690006000846112fe0b9c34b8d4307e22f0c397801d00620a6c1724031803a053c4bf8d430bda0b9c34b8bc315e61d0c047401d856a08fc347897f009e) (ReplayFast.packedGroup 6 0x12e070801f098a2a9c444864d1035007e00f88890d9e11840148d8110e605444328aa70d1212ac140804b054e0c5c401902d0269012e4328461005221cc25d881b03f201b46228a4302de1d943b587e91bde25743b6873f04d6012451b84db09ba09a418e804b00a20d2c11185730119007e35681950476219423080291b0221cc25d81511ce23684327882f100608b40dd82a7047a007c6488c6d10fe0c4c2b185f909de31e4699423d8fa61f443b3890d0b1e30120ddc5a71035065623080291ce211846c0887302a221943278a65196e18a440182dd0fa601b43af881b11360122070c46101c2200c118890f005206520bdc17b08dd0656230823d10e50506386806e81c30dbc230802910e6360421e8f67110605043cc86cf02de2a9c40d87e9164213240cf882f0936038417087390aa225fc44a819482830dbc230802910e610f46c08843111208c424a82a7093225744bf876d121a0d9c640846b0d26349434b898d0abe012c0dd8140893311843e890c5054e08ac277813f177e341c64a86b0892b00445b790c488e7210c5c0862110c90806100834088b72bec0cd90470bb602741ee802687ff049c3dd4377898e1b4219cc4c71c62003c20b43178e1a0e52187c331137d0aee4518897113a156c313878c851313d4364402180420cd41a4425d8aca2a22117c22f1a39064e33d85b082a302c40568b610d9e220c7d980ad10e602c45b086cf032621fc43284431106054440182ab027e256c13b84ab1102156c144875f0dfe167c10b884304ba26640238d8100910a262f287910f8a153a0a8c0b1015a2d84367887310ca220c293852b032621fc0a887450f8a20c43458bc31406215426a85030a0a046c37a882f0e020c5c4e4415185e2219405688730886064c43f875f0e62054440d821914be187437f415185e208fc05880ad16c21b3c43988651106110c0c9887f055226ec0a88837110220c42ad878d0f7e1bec0c28217205a0cc461382db04f209f606086ba82a312ac2b180410afe0d8c0a88d81146e215213bc56308e507f616e82e107fe20bc19889af0fca263a0c9c0ad01622d84367891a815b00340c980ad105e222414481fd01621a3c00686d50052113c0c980ad105e14941558225119a00447048b6f04ee2cb46868ff91e063ca43954277801a22244408c150c6636a20fec0ad105e064c40d8221001a22243f480290cb61ce44bf8743089e0c6c292827c832702b4417819303fa220400687210052113c51d41fd83261fa40068889015a20bc18d802919361f440008803054e078e4cc86dc832700a415480b10d1e003436a8889015a20bc18d82e10a4a113c718801103c6064c5f981fd0cf6158c2b48f0304ee200c6088fdf00160c3c6534277802220bc0068889047e013c49487d10bfe083c35881830c4a32b45468b910bb507f65f9882f001a2224292867f21a608ac22d83df1006021c5a48625144d064e00688891102326c3e8897f0002286440188cb10fd02b6006888901621a3c36a8525005200f422780ad1102064c1198aa303fa09dc15d8a2f0552336408c827908420c4c27c84f11fd6411c27d87bf0aca281443f42bb8a4a02c4347800d0daa00a405681fd032609dc2278aa30fd2003c15d844084ef00a4227803d1942370427c84210e0d07f6058868f001a1b5401480ad032607f43f4800f04ee0aee34290c5082e166c43f42778052064c058868f001a1b5444480ad03fa113c551868d04ee046411a42778466113c2928277140213e47fc84fb07ee11f461781b50626200c5018feb0f7d09de1198ca1194907f6014844f154608cc440803d001a222429282a91c62336400881fd194228bc13c811906260b0c16790471fd617a46a887bf0f4e21fa0fec44f09f23fe420a8a8c83270034444881b063e02c434786d5005202b4440844f007a14943198c9b0fa224b443f8a4d082608b47ce80810aca187c3a440ad889e00f42928bdf1c222aac00c85ff0336409c3ac80ad0bb6125482384fb07ba200c6178a03004e0c4c3e2809d0e76206c1bb88ed00ce1682058c525016209dc44089d716c2064c41780290d0e131c19c419384ee2204058852513ae2d8444482b506360aec40d81fd044218947a680290fa2113c0c942bb8a4a275c4ca866a83fb02c429282771102275c44481fd0fd228b4144c803009e1ce430641fd8162206c17087730cb607f439c866712fe134213bc0b10a4a09dc24c860516c21c241ca882f1036088417088730fd20a242ad865b0e721d0c15d84d901c11c2618986c68c0b09dc3f486870052131c36e45b18aca411c80f4499893209dc34384c7218912664ca852500522d846c0806f1ebe1f14398841084ef09dc0068889145a33ac40d831f1936104e3e983158e76183213bc0b10a4a2d8413b8395105d09de6758a2d056a219440184eb009e1ce2058c1910fd233ac0c887e9145a02c413b855b001a21cc24c882f1036367418a8865028a1f0a13bc0b10b6e20dc24c882f082636a444440b19102126441782e10826149443288830162222400686c70d8621cc189864904ee110c293881b16d608843f48a2d10061ef41418a7f0f8902c624c882f08262e746d44099813202c224cc413093200a434384c7211112662928b6110e61b1c361806f066a206c30286471102219444184430932)) (q (ReplayFast.packedGroup 6 0x10a21a9c233131e0b0c76a4169800608cc33f86df0fae3fb40b4898e823f1a3c001823306a60eec2b1886d0a8a047c09c89ca86a71a3c001835310921b543d243538d1e2224439800306a62204421835f0956130c0a8886506d22b721afc9bb21890d4e1bf8999098e38d420b8baf086204ca1a5c7c50ece326443243458d2a0c761788802862f21cc3148468823f000c11983bb0dbe1514126811e800708a40018714862b02242d9406d80da324201fc5690b96025c16c400380520aa450a82290112011403482f9000600fc0898a530022015c31786ab002a19b46974057860232c4697403f84521a3c034802905f2000c1198317062a0c744e7884b00ae158c56b803e863b08a418b83151942019c034802905f2000c4dd84ab008a022450a82a910e608cc1a283131a7a2be416a82131a5e387c47383b3076a0c743bc802707aa01ca1a2c88906571af44324315845201a417c802900060224154823304f20c5447e431d8d560c0470f8cb11a5e10ac1e883b30ef10c563478314862f13244dd431580ae158c73e857e85f31b2c270803a8453221c0bec01310a9000e4398889008a0be42b789bb022612ac5b081d501123e0c3e8876d0fa61d9c3af88831006220442a847310ca1e840be83a1180a08a410e910b071a000a17cc08911f90bbe00484510a8a0d5412ccd35091103ce02f803b16c2022444482ef1f061f443c7876d0a8e147c41b8233008a13ec35085190a2e02ac0d585450ada0d6c1af8259131203cc2148437098e234a12cc873010e029c26e8259088606144358869125e219a177c08905dd00ee04486cb00750bbe34486870552131c2d442ed8c3e053a15dcab501750ae61778242829f12240a783810afa405215bc5f90ac626cc2eb8b910cc90a862b58d3e8537008c84942978c3e15ec7bc410b8cf20c141c0810a847f0c2434e823e84fb1aac11fc9c703362ad20fec63d0d9a07f4362421f843e1b8a055c5190155086e0608004804303b4010420999c60e042c2813904ae1a6205dc1ab017608fa0ebc00b056505a61198857020309f416d40d39a5221d205bc1a103360a6c01383d107960402015c2df04360a5c3e987d10fb21cc43a186f11422090c15c8be106860bb41a08169016e075c069802b04110a3e64789171b6907e619882330c8620a413380ed03f109de11c903e84d72f9c06a82d884d314944948b60849b17742ec8b330842343a120cfb7057508fe0d58483090a0dec02c801a847b06ac3224223807a323466e904705b6314c80d408f8612143c0478cdd091d08361dc849e840f003c4cc84c706fe105c1de82ad089a0e4c17c8e5c811f143c047869f191907f619a8333004e190c2fd8917083e176c16086a683f33774691827e814b1ee437887ad11b20c74052834283eb19242bc414382862f3a0eec0e701f506f62b3867b0efe050c2f485328377122402382a082fb0f1427e84da826b13041954129901e12140948486809f222411f8013137604d433c867d10aa15142268c0b009e20bc2098c6d1f1904d644480131376215409a817d0a4a054425182eb00ce13ec54f881a82fb004c4448855047e0f643e987d10e7625fc50184fb05d6183209ac9bb111208fc09a8151009e20bc0be84fb1406065618a87c482fb08fc347848509060dc466e880f0626052e20986b2826b1a3c34386d513762224178823f02b60504444868f13761a1c36a815b0296337409a8313024e2b0c0af824f0ede14945f885e1182a058609e8bce82bf009c2a684a31bbe308424284870d3626220a0c14b19ba1a1c36a89bb06a62aac09a90e5024e2b0c0138e11041a06840a08e07175205f433483ab0762090424341419186262435a8f51094504d6226880f090a121c46a8129880214840618902809f222411f82b50e42013c4dd87d1166d0386119803d089e2aac708881716561e2c22d8e0881af068c56d8949022102ce45c845680db252c57a4051848e175c33681828097057c0b081f503ee26fa024c6cf0281007e01580b30119004e009880300922224487801f0b92206a00fc01f0092081434786d519d50126009880308c200344398d810092243c32788ed095626ec40d4013802601263f4801f0321004e024800d08c2360407080510026206c00f888312b604fc26289ef04ee383c0254049803e1a3c12682048027007c347854b08c2038402882a714a612ec0a8897913de12ac00f856f11060e8400688731b0207f464187c50f8e1efc3e5875f0ea61bc451b804909b613741a583e9008e00ac059836d1d4a42943aa875702421fa43878013040e0a7c2f88445037a0d1406b82b70119014600f88fc809705443758c44803f118401480e1003e131402589bb0fd2294c1538803121e38d4343846110e6360421e868b0f8a1d7c398847107f20d8c0908129078226dc43f404b81c2007c5298281098a2a9c444881b063e012c40182ab0fd237bc028867300da19e42cd887f177e155c358406d81c2007c529804b10060aac876881b00a20884417846101c2007c2628aa70096200c0148d8114a60aac444831f00da17840ee823b1fc101b62c08139104d014623080e1003e1314553804b100600a4439843d1b02294c1558def0fd2222440d831f05020f34147823b0e7225fc125905b19fa15442a9822d0bc219fc43f87f5104d) (q (ReplayFast.packedGroup 6 0xc093833f18ee00ec500844f1556023c01e800d000607b417584c3006500ee0068889089e2aac0478887000613ec70490270bde0b740f2869716ba1efc27289550d66054426184a117ba00ce0a08186800708cc0018033089e00ec4e780e111f900ee038807300920a9c019805f110e08cc001844f0cfe0034444803d0ace1594351904701560c4c196803b1fd6009c66187bf193a314a055c5650ace411c1a484f5032500ee019800d00be221c0018233089e19fc01d8049054e15942b39047111200f4189832d04e23fac0138ed50f7e314c240805909f6186c34b858705ba06f2039c0491c6a0a9c019805f0466000c227867f098e093c00a88d300e2159c6049047101e105c196815880e300ec87640498006266400180330466113c33f803b0092159c2b284410d1a3c64344807108f608da038c0330466000c227867f0ace1594823803b00be0034244850d0a2238240da86d50c36161c7de81bc8093210401dc03300be221c0068889000608cc71882a900760c4c346897b0d12004425580ad0daa3fac3df804909f638244328785041e3eb40c18a05027a01cc422404980760c4c0018e31055200cc4bd868d001a2224119803d19b200440248feb0f02113c33f8a2f0232017c44380ad095610242a884cf08c2314c04d9047058615941778c151e920484038859910ce01ce24b888a80e342ec42288470faa0dac2ba404984ea32840bf8ffa8077285415480330466000c227867f007a34f413c8349208e0d6c77d8ca0806708cc019833100760aa450a86f304f201241a486bb002a030414c40498066012401d8003023623f201dc033000601c43658309007501c6039807100660cc411985330156033408f8d33131e1aec43e82da81570cc41198c27135e030c35d887d04fd01ce038803300920cc40018233015614cc03980f3023e26bc23680c30009047e066831081e700cc19882331a66015c4c7407395b615ac0d1893e80e300cc198823305f201cc038830f15b63dec0d1813b018239a44c780d787de035a038c003006608cc03982f9066206ac2a289cf2186203c0948abd0912131c0388cf702ba2524325407380660cc4001823300e61514079811f00c60d545cb411f99420b6c617834915720a22079c033000608cc2a281ab05f20cc44c78279101e04a455e84890d0a0d5403786c5063220a2039c03300920cc4119807304fe0a4c5748b87018211b4002407380660be40248331000608cc02b8d33101e01cc55e807c80e7397c0788e3a80af04540808ae8806704dc08f8033110e02244398889000608cc0aa84c316c203cc184805709f61a8455a819b15f20b6418980871d0e1f443b684dd0886219202bc0030066221c119811f026e055426180f31656051c2a281ab00ae18bc35580590aee122202bc00302aa130c0198887023e04dc0a3823301e62cac1cd83090d0a00442a384ab0356222470f8057194a019c65080731e320c5c04e8027091218941e883fb0851015e0228089142a015a079c0030466151402280890ada03cc1778303213d05564dd8033110e047c09b82e9028f000c1198545035601140448e31098e051c15d801502aa234c2b64155860218240cd81d30c26085209bc033110e000c022813708160ce209bc033110e02241198003023e06ac4e785450aca0e9c02288890dca2d8466181371f060aa450a868d0fa6185c2f587310d56387c1c08295037504de0198168823f00cc4438003046602ac08f8137123211341bb815502d30ba44434137823e000c0198887026e01d40aac2a9046904de0198132823f00cc0ab811f02670c54443411f8066000c1198887023219fc2268547022a043405580090112387408f837708ee147c1cd869f0c2a215c21b83e50851047e00182330776158c2a281a3049900ce08f88fd023e000c0198133098626ec8764133982a04cc3e8897f06de0d14153899882670544444823b0d5d00ce08f868f000608cc595816902d621b42b58133129200cc1bd8abb07f610d42a3839b026e0b4c16a81a11ea2328a09bc32f065a04da019c133000605a4347816b10da19e41198b2b02aa0724241812900660ff41fb832f065a151c1cd813683931a3c0b4815502662524001816b10da15ac33c82331656047c2618547073600440e4848917ce203c04e82d9065e009c2ea85d106bd072600184c3003208cc59583fd07ee11f40e48ed5057a0aa43428c5c857b08cc652827919d634bc16786610bb507266508073013a04de7088429004d04ce00181690d1e05ac436856b0cf208cc595888910e604cc09b8155163212ac0e48011057a122429080c3019a3b5416a806706260caa15ec00304662cac02c8f19003632940cd820f04d6060a0e4c003163208cc59582a90d0a1f2420d81c90a66066c16c8035091105560018999098e38d415e4137800605a4347816b10da19e41198b2b023e0e144cc8e31098e38d4094832f065a3844013842f077e19a46e48155042104ce001823316561a3c09b8435026505ae08f8169000608cc595868f0bc217f457d83450f7e25540b58137197204ca0b5c00304662cac444815118da1acc2a280970626172c16d4169823e000c153899906a605a42fe8ce302d50d4e0018233165619e42b5863521861e743fc85470736338c1a9807319b238441e8835f885a) (ReplayFast.packedGroup 6 0x1040138051069e02042a4823f11ae151c24480c502ce03d2040c07319ba01441a7803b008219ec01989bf01c206ac04080bb898e0e72028c03b0342010401385cd0bc201cc16882c519ba08b433d8033137e03840cd81ab00062ddc105837106ea006c0288887078e02ec23d80c702ce1a1c07a86cf0a8d02ee0b380bb0d0e121436780c50a8e03d205dc47f019e077436480eb111101460398cdd007617345bb819b04160dd400d83710342010401382d1058a08b433d8033137e03840d580030d1e02242a48309047e151c0b3801101ea0314242868500a204ca020c0410bc201cc66e803b033600cc4df81ab0006206c05d834f0846122436484fb156a222444381511b5902ee01d85cd00e63374116867b006626fc070800316ee082c1b8837501761a3c1e380ef0d9e1b12077c8890bc203ae0ca83448177221c04485490a8e3ada020c03b0b9a01cc1628cdd045a19ec01989bf01c206840cd81ab0006010434780890a920c2411f86010c0e084c2a382470176082c2148371086d02ee1c8834f0022120c824868502f204ca020c03b0b9a17840398cdd045a19ec01989bf01c206ac001881b110e02ec3d98b470d92222402083af039d02ee44380470bc219ec439881b1696032c075842301761b24285887081d7082c23f86870d9e198c2a3842881770e241a7842309061b24255888915ea2bc41a2408189062c6420283f70bad01ce01989bf0076066c0d58b2b0a8a273c07582d500e6020411e8483017633dc4a48033137e15140018073165600ec0cd808101760bac1cd81ab090a3c6402c89cf090633dc1fd80eb0baa03840d085490a8e03f421480f5004d020601989bf00e603ac01d80030a8a17542618081011201142a48889067a104c2534081806626fc59580eb035602040778ed48103130c01989bf0076038443980030956019c04080f10d922224001881b03862192039c03301d60b5416e89bf03562cac01d80e110e6066c27d80cd156a006c443840100e603cc76a8071090e019c13384ab0d9222241a5869681e700ec01989bf03362ad407581ab165603ba039c033137e00ec0cd8ab501d60b54066801b03562cac001802300e603be31a840e80e706ac0398ed481d700ec0018033137e151482485d50aa206ac4e78b2b01c221cc0d0819b1036025c01a82c900ee006c653802700e22adc0778ab508020ff44438151090e12ac26380ea81df00cc4df8545000606ac59580350076066c04b801b00e2273c1648ca7156e068403b8027209217542e5855101c221cc40d81c70d56122425584c7110e0fec0a880eb80220e6c21485470d8a1b3c3428213110605e42d588030886178c03040e18342066c01e8bdf1c12009c20f8c530b6a0b445eb403b806626fc01d808f0cf62fe466e408f9656411c16d403b806626fc01d808f015b2cac01a82da811f00ec019822d19ba34d45f387ce8077023c01d840507ee176a01dc033011e32ec01d408f806626fc0d584850912131c4558a86807700cc4df81ab003600ec4568de91ac61ecc2908488807700cc00d89bf035619ec2b18af90a42071c24484c7150d00ce0018033059e0b34595803b0356411c01a809701d6012404789cf11f9023e57d85db011e0f8418683f70911023e093841f124d00ee01982cf1556113c1668b2b0ad6224400b887501d6000c02487bb08ca049c4eb80d101c100ce019803b011e2aac2b581a30e8e02b408882a11d0a1f5c48e894901121942056c08f0e8e239c2f082dd155611340d1856b001200ec019831307de02b448e864708ca275c070c0410ca502b6443815117e22222055c1a303ca11e2047c03b000606ac0478b2b0ad20b2c05584c3158601242ef835106ae28f43f88486815700ec0198313015603445b080d11112000c0a540ab811e2cac1658569007600cc00188870156177c2ee86250092178419a8889070e1f444bf83448157023c01d831307b624740018889110e05440a5408f835600ec0198313000622b42a8881d19ba06ac456808f0baa0b6405583091c3e1a841fa8b968157130c66e81ab115a023c2ea82d9007600cc0558949066615e46e484a0811f023c0d588ad0aa2115c66e803b00660c4c00180ad066a0ccc01380d101c21b3c35f80ef09f6207432f833681df15440778f1912762072077c8870356206c76a806711062a646cc40e1815a0cd41998027011e06ac4568cdd00061fdc361841901c20b640cd85cb01de12b423e868681df06ac0408ed500b2006c203847f0d0d038605680d1066a023c66e81ab0076000c16085db07de016425640d18d960c22056c08f035622b466e8003024e02ac7158ab5015a009c0778d6d00b2235c31782c10bb502b60f8898911ce176a055c003024e06ac456855119ba00ec0198313103a130c561815e811f06ac4568551007600cc189800300922b0c40e407383560204038c4c30b2d00ee0198045045a2cac1898003007619e40d5844d0dbe1d1c16e8ce305fa0344312804900460cd444486b10fa225fc038847919ce08241fa83f3073e0dbc26383b680e326d4443403b845a2cac0018aab1f3a2a2c31a8ed501de00ec024807103360b0465340718fd6176c6fb8ce2809304ec63b403b8baa1fac67183f707ea1222019c003001a00f419f803303e21fac67183d7173500ce01e800d0626))))) (q (q (q (ReplayFast.packedGroup 6 0xf54536867e80831b2c3fb861903ea1b1a01fc525008200fc4444041800e0224002888300821aac0348fb28083000c40d8005005221cc18f804510060a0c10c852f0a5a0224441885505ba387c1f380410d621f4c3ec87310de22e94100404181122e7201ec007008a02240028003103613ec35584e105ba1b2c444831f1d0e1f4c39888551536200a016c0450006010401684fb09c21b2c444881b08262752016c041000a011401e806909c21b2c444802903aa21cc001881b056a200c00fc219050627541e787b7149e1f4c3e881090e621db426e84db005a036c1a686e30e26007c15c808c807b01040028029008a0224001803d1725010600280290a4a2d8401fcaa90d961864363403d8112206c10c803b0d9600f201dc873111200ec2ae87d1094d00f634789f90265001e002800709c201a434786010265001e0038217000a00a436580030c02022402040078d96239c00180070b8e1172003c03311ce235c01f867f117a1b2c3008045011200140148003000e049c01e809705a900fe33d803e800f1a7446b860111ce00cc00280070342009c049804919ba22b416a803904a901263658045011200a4001803d117a19fc10b804190e6222440d8b9d10aa21fc21e831f0aa6304a01ec347103600ec10c8d851a8900ee5b081d51112206c2538e71028a1f4c39d876710ca316c24985591221001e002802910e61b2c444800310361a7446b88e7008a1eec35a85df07860d741ab867f000e0b5c0438eb903aa2d84271876d0fa22752003c2cd00760394003403b81f6001e00380ce806700140148003001215ac0d1803311ce235c56d87470186024c27086cb00920ffa019c00500522aac22f81a30ad608e402280890006206c088847919ce0a843eb86a5061a0fcc31286cb1112200c0d48219063e0a0c26283cd10c637bc0ba8a52800b000c019803b0c4a010401e8439089e21cc0d58adb1ef60304043800501a2235c4448c0b19ce0e1c1e18bef0fa10016019803d0356113c0288033007a06ac56d8ce3089e3dec05580c10cf2000c0028afb18a2100c039848b04ae09dc4ad804a80e706ac2638475014616a2002c033007a06ac020888702a2113c4398f7b010e10e40018ce70786138c3b88767000a12ac263806110c90016019803d03563dec2278ce715b603040028023061a02ac24582530d1901467bd8adb0182035a01ec03b1556014401e80771c22115c47e403d80a200cc595856905a200f42ee835100e632ec5f2407380a22cac1688569007a17741a883d507862aac03f822d010e096443980410076189427d852101a222245b084df0ed21aba01ec05116560b44020803b0c4a00cc2f0803d1976101446b888709f605442908a6311b900f6595822d00a200f424480bf1a6900f62f08b2b045a2aac1ba837106f22dc403988d715f6006c0e5803d1a6a121201ecb2b045a221c0288aab008200ec312803302a2023c056803d10521d62056c887014e03b41a286c70f7e260c444408f80221a140cc407380761714028822d008218940018c3f012604ec0564051955600ec019800302322cac11680510b8e171416b81d103ca239c039837506f2006c31181490192190432c865d090a058c1d6868880e712240648d3480a300cc01d811916562aac02880b3011e121c24480bb00e60c22047c375011e006a05dc4c700fe0104595803b08f614841ea86e70df902ce019803b02320144079407f81c2237a039c6a1156a066c16b4051806600ec08c85691556010400180510192032c06282d704461aac0b385d300e60dc41bc847f00fe221c0a88625103622242a380f51c221abc88384e9158901ce019803b02322cac02086fd147a109405d4051806600ec08c805106a2174c65d848880a30054019803b02322cac116856915560104001881b0bba3cc407082c510e601cc26380110166034409d863d0c8e221c1ce815116ee082c55b847b019e039c02886c6816701040018033007604642b48aab0bba0384595822d0c4a02b64448b6108261aba039caab006600ec08c85690bba038402084850166031c039807f0a8e03d470888fc80ff04ec083868680e70104001807e808300ec0198003089a2aac0208073012e0462039c44d098628f400b80ee808301042268aab007600cc039801b00e202b407e811999ba295c45640fd889a01cc00d807101e72cac1168d34815b00d4595856907aa3e22039c041089a2aac2618033033601cc2418abd015a023e33d8cdd06a23bda039c033089a130c02080730602066c00c808f185e337446f8520811f00cc22684c3008201cc180819b00322aac163808f0a4101ce0cd82d305ae19ec66e8ef711be0d5c2234041889a130c01d80330b8603ac2e38ba91f3a22b416b80410036235c5fe879f098611341a784a109ce14ca020c0151976065a01dc033000626fc0d5803b033601cc33d8cdd0082130c04080eb003628f4077c37106f20d3c3f340eb880a0712040c5d7117e0f5451e801a808300ec03982d1058a3374116867b006626fc07081a1033606ac00180410bae22fc2bf83d507b6091c00d8027147a131c0b3827d110e0544040854701ea031c0628488810321cc008800310361b1436780518d0a084c44181830b56200c221814c808300ec03982d1058a337433d8033137e03840d081ab0006) (ReplayFast.packedGroup 6 0x17cc07c402984ca008200fc089110e004c42a815100521f4c00f8265000e431200fc003003e20ba014c089110e004c42a80070fd20a7c3988003105e002c432873b09d60a9c401894302421e8c43f902d05c2090c02389512189007e59f88888017001c3f481910112221c0098855000e078c3f44007800e007c3d4801f000e000c155800b110e01d442a8411121e1ccc37780290d5a00344398171087a08c40bd40298556000c003800b110e01d4208872d0112220c154881b0f262222005c2a9000e000c00988550986002c553815b1111002e001882f0556200c000874d0e720aa440d8281003e21fc44185ed1426002c5c2401f800e000c4178113110e004c1708855089a130c4bd89bb12b60a0440d81fb205a200c00087390e9a2ee45098889001a2a9c44180370f8a1cc4121800b8106286a003c003105e001c04488870026054442a800b0d12266400f86cf00220f4c4448803167e00043e8400b800e02244438865000620bc15482ab001613aa00fc87f000e0224443801310aa0544001882f05c22194344868d13321b3c255884311120e2c18d8bf1167e368403685f30bea1f4c3e88bd30ece1d0c05a8675140d001e4328883000e0aa400f800d10e6110c0148a45110d00a61548865000620bc009815110aa38c442184b5140e1d944bf80010f82200c315887e803f001c154806b0006001c340801f10e6037c02f80991c620dba00fc003105e222418d8e870fa61cc400382a9110621941ac88431c6233ac208859510fe040c09f8a76800f219400181fb09d61cec3e980071d0e2222003c00310ca13ac39e87290e72206c0068873000e007c4434007800620bc0098001000e215440182251085007e001882f001a21cc40d828b044207ec43286cb003e27e443f85530f8500860448887006a000c41784c3154e25ec39082a71036098c5908889000620bc110844d09860c945dc897f04c60bac27d8089110e000c82d401f80061b2c106400b9006000439c4005821e0a42001c0030026221c0448020800700cc00f800301122b3a001c033003e15bc7998005003e15bc4438c150066216401680290016154c0018889217222cc1398a608007221c005802903aa000c40d816f04e62b043fe4033803e1664010802d006622241328842806700840058089110e0544002801f0ade3054001881b063e210c5f88225063900b6875801e8043246c00fc87f00660224443800b003e222436780b1005a099400688730006001440d8aa70956004401d844300c21d9401083d3110224943d040218d9e1a244ce800b072a099400280030a760ab441486c1045a00f40108afd1b8e159c09c82fd16a500ee00588648067007c444800d005a00cc43f82052112002c263837713320dfc2298459163100ce36583a710fd00b600f8889005a215443f8013110e1b2c1438204805b0224114401f8006002c00286ad003e221c044805f008a2d84016803b003e221c022800312f900b600588650006206c00f8887005a0c7c0448e870fa61cec587402d808a02240058cc3172620141728376803f000c40d831f005a007c49c8802803f000c00f817d000a30540198225040d00ce0018005003e125460a401f803e00b6001800b000a05447c6401f8fa225fc009800310360c7c356800b000a1a4c34a80bd05e6007c01490b910a621644288e7b0faa140c1e48cf1053a1be200fc7d112fe1a541798693017a0b7427d88cf0f1e1f4c3c3868f0006206c18f86ad001600b4116801f0956131c0a880330d12096c36a887f007b017430f83648067002c001881b055615c43b3873b0999007e00f868c805b13ec356800b000a0ad46d28807100a1ffc2ad85bd06ee1f543fd83eb07161bd40c687b0803f002c155887f06ee016c4f8823d0ace08bc02e83648017002c876801f001600cc6cf89a70059007e005802d000a01d44438c150986000c4ad819f028a007a019c02d00ea221c2618033033e013a019c00b11f900b642a80051102004c4438069008a00a4002800b16ea000c40d802d0d961aa416e880310e610f43a7402d8006206c002802910e610f45ba8889005a086412587d113bd00b60098887008a200a005c033005a002c4f88089110e00d6009883c8067002c019402d801600b4019c113045100b6529800b00060ab402282288017002c1bc8565089a130c51e84871f3a34d2005c44d149a002a00fc0031112130c226881b0fb6200a005c01f19ba130c226800500163c64242802d002a03341d4402d889a002c78c807100363f34226800b1e3201c400d802d000618b426180750a7d00b6005844d1e320c9c00884c3090a121c038801f19ba0014001868d11aa05642a281b521ca07ac2bd866e8017007c66e84c3089a0014001893b094a3b54211800b00b20e644cc840b005a00341278849040e183c0b0402d979a14cc290845901d6050a00fc4c3089a007c01a8f51064e184200fc44d1499001e0a8881910c9001600388870026001442a4007800a00b40208889000600f40038089007e00cc3558069094e1f4c0148089008a1cec444800310360ad45c98873003e350421e8fae806700fc002802d00822224001803d006622f4003804501120c0c02484a70fa21db43e9802910e6012c0438c1910a9012e39d8cdd000622f40328ed500ce0d82024ce1f0ad2)) (q (ReplayFast.packedGroup 6 0x26476a401780160bfc625801901a200b428b806900861a0c24682dd006600f400b40338f5a1ee44aa86f106820d0c44486b30d62267c06c81db0a690066021800b18960bfc01680d10066006434187ad12aa00c601888888033145c037801900ca1212067c8a1063620d2053c00b05fe312c01680d1014e014401480ce814f00b40058c4b0a2e01a4528401980de029c242400b8032002a067c6830f5a23642c540ab812e2db404840319e9600c2053c06f0152029c241409981560a6c04c403d9e0a16b47ab40319922219200bc0311125002e01688c90016005c01e406998960bfc30186150702042c190848880330064067406580ea02a200cc3050c0601a4176806500ba261480a86ab07020c8200bc60b060a180c80a806905da1aac00b801904ae2d4a068c2a30059033e07f88fc812701ec04940c78e861584281844b09ae1be4371818b057d023e04380c7169a023a063c0770ad2175a062c67b0ad2023c16c40c380ea024a060c087012d02fe41280131071000e76780031ee502f635581170911010612d825f027e010205dc0b70176021c047856504ba15fc0988401012502ee0488049011201fc12e83e32156006c20a820f015d02de2b3893c816b159453a40b187ce02c41f640b3827e264c14b85868163061470f82d2815b1b3414781f914d101f6255801f00862fa4014407980fa01e401340ab81da0262054c0931e0e025a053cb6d0e2e3db4048402f8d9a0a3c0178578814710f462a8c8280d718fc03540698c0601a2050c4cf0a41026e267851c8133133c054409789ee21ca049c4f110e502462798872811f411c439408d89da21ca044c51510e5021e04d88728107028443940818a1e21ca03fc51310e501f629e887280f70f7443940798a7221ca03bc3df10e501d61eb887280e71124439407188aa21ca037c44f10e501b622c812c80d7158c3814069860a053a033cecf0121019617f854080c3123409a405f8ac601ea02dc44d0aa90166152859280af113419340518a2e048a01bc737006d013e38c802c809722ec016402591620092024c4f910e501162b2856700c5000e00181d68087000c25f404180060ac201fc003056500f600186d68077000c15740398006208a01bc003113900d600186d28067000c265402580062172011c0031015008641781251005007e001843a801b00b400688c8802b000c151828b10450036001863d0bf2008c15085631ac6008400689b30356132c0408456801b18f42b185f90bae008c0fe8015054202dc0d0800d0a36007c364833505820b2c01380fb139e0f6c1e88039019e034a00fc00d0ac618f42fc85d7083e007a011c5630c7a17e42eb8015001a16043858670804317e431e856306fa1b342eb8015001a008436485af00460cc419a82a1059e0b04165802701f622f46a783db083a0f44254851b01a6377c06740238c7a008436485af0bf2158c29b8014804317e431e85630bae00342a1801f861a19c200ac5f90509004e0028009919200b2002c3310466008413f800915d2309c0f7815d00060084119833104fe00245748c2703de2bdc0d38019002a06fc00f8005030a26bc13c8281110e0a9423685870b02004c12080270cf2189421384250952008c1bf84b3006a0bc46614023800622a4019401f84660cc413f815d026219e42b285f7004e190c71d84190cd100261198331004209fc004811503de0b241a4400984660cc400482db0182008c010827907de0a9400f402380060024119833105b6030416e802104f20a0413f8887001a008c59882a502ae05b423683110026161c0538027084e10941b18043095200940b084b3006b000c74786830f5e25fc2d187aa804b000c00686ad097222a401286830f5e25fc34b81df15e621da012c003112e22743888aa510b9008e0048021003f08cc19882db04fe0034236801f1eb2000c11983310db237e2004c23306620b6c060802104fe221c006861b006a00dc012815d0af20024086801f0b0e008c0d684a909460e941cc4025910e008401a80c10c3608cc198827904fe009414981f703d222f401e86690b0e0fec01d84330746129201ec2510e3500ee1fd8b57086500de119833104fe00dc0ae81f709ea38ea01bc233066209fc2b38188806b000c060861b05ba08cc198827904fe003459882a502ae05b42c3831106c600d45928037035605842658128806f00343568d8109721a5c3e2875f08d6215201ac579117a128c71d84a9074a190c4e24021866208cc006802102020b4a010c021066208cc006803503e638ec27a8063093a159455140358692069c00a86ba80430cc4119800d006a067401040359cd2007a010c185004100ce00686830f5e00cc43b8a0f100d00ce3c7897f001a21cc77084ff087e179409540218006008471d806f006601e409780268067221c0108e3b005208cc006833100ae3534140802d0d061ebc3d6897f0f1e1d8c432862500ce00344398b63110200cc269855b0b8100ce34b8a7b05ba220c4d7864301d2009a016c003110900a60018b24804303c42bc807c803f0b4c10d82da8027000c36c86c480170c143544007801a21ca001c0070fd2064400580070fd20a7c001882f0112221c00982e110aa007c01488890636008439082a71036081c6f782210ee60e3c43f83cd04060d0c19d863901ee) (ReplayFast.packedGroup 6 0x1146da800b04f201b4001404d8ab6028c5cf40498c362c1400d4031842e2afc52683a880031ebc000882e805725740298c80804f20b48068724803b0c6c3d680a512aa18ec63740198b4a168c3f04017805a1f34016888902ca024401a80171006215403d82f1003e1a0c5078aff0f5e1ed43d687b90dda141c284897f0f1e1e244aa86f10092195c35c8d1b06460c4c00c823b110201942ad86910b72160c071871d081a1ec42e0810502a5006603d88551006283c27f86830f5a1d8c3d7872f12fe142428384fb05e22bfc004856f0caa16dc00c806b0f2e3dec04e802705ee06e4039801d10ca12ec62f82450a4a124410e88c6804f08cc04e802b004e021419782d4802f0594401885500f6005c417902d03fe0004130804d0e9a1ebc0d986db00621a0a048c02d01221f32049c5a500cd02464018889009e026c58d86830f5a255437687af001201ec35c881b12fe0004467882f0bc208cc1bf80351366058413486af0d661894189818f01222b9c049811c8137002401a804f06fe130403081af0c3605845e7801b030205cc8814099981204b402384fb18d5025e29786b28017002c05040138016004a002c00b0009024e005811e8123002c407408f801609ba046c00b1291022e0058e2e8113002c74e408780163a4a042c00b162d020e0058898806b002c01a40818016217a03fc00b113d01ee005888680f3002c45340778016213203ac00b10dd01a6005852280cf002c3f94063801620e202fc00b0f5e1eb41259037043202fa02ac8d912aa0c9437486b28093206c18f80b880731764042866703ce0842018c46708c6173a00cc08715f60062017c7a1110100ae0388079003b024c0488083004d002e018804b0072002400e8a7d0b7e0334006802b000e002c017809b015a2a3a01cc81b009600e40348009003a16fc27d8a7d05ba182c006802b1006001c440843d0ab6241433b83630e6a444c2c3403992fa00ae016802b0063002c00f402b919200ac3e68031009d00ae46480390056017a01cca47005600740038069087a1ebc019c8811036355c417402b803a001c034843d0056232417f822d115e1d7402380408057007446484fb0b7e012a00ec02d0016007c44480330016012c2fd801d1192158c15186830f5e257442a843d121600cc2b187ad12aa1ebc3a1804b0bf613ec3bd802b0d5e1acc312801718ae2c0470f402b89f600ac401801d007200cc025800b0a5213544328049105e005c5f040498ef6158c2fd8aa30606387c45e85311592339a01cc02d111200ac00e800b003e051434187af0f5a215421e88d912aa206c401831f043235043588591049500ae016804b006600244e687cc803b00cc025800b0012007403a805f00561c84024402b805600e403a85630bf602dc4fd8bb70afe01cc2988c97027a0dcc098807b01120234355806301aa019c0f64049809600cc00e8075105d00e603889ce805701d42b185fb1d9e01dc64b8bb6803b00cc0048563009617ec005801d00be00ac0118145111200e441782df011602dc4fd8bb70afe01cc2988121027a0dcc0988aad011a1cb403189550bcd00ae005804b006617ec004801d00be20bc3908bb7016e01cc09e89fb0ac615fc1b98531026202340318525095e222432a8b3f0056200a00ec04b006617ec00e8033009617ec00c8e1f0e8e01cc0248055134206840628e8480ab387c16b819b00aa1aaa024c5fb0032387c0318049033601dc46040758bf60064040801d80fe01d400e8ce700e5020604e82331c3e1d1c16a82d900e60cbc0cd8027003601ec04480c080c7018c04880558112006a019c02d0016007c444800b10aa292401987ad12aa4302019c88900d2025c0408009110208ec047855b087a08cc64d86b7183e346c1898705118a026415188030d061ebc4ae878f0f42015405880330dc20f242dd81b10b81026631b87cc812f002c037c01f00de2202040c00b003e22040408888811f30943e940818012012c15186830f5a255478086830f5a2554032852501021f32037c06f1111020630580bb016e01ca037c81b051a258c4ef406980162152032cadd1101018e03f80c280ab10f4280805480a3255446c8be3072d00fe25787af0f5a25547718397087a41dc806403d9dfa1ac43e986ed0d0612f40124031a14a04fc50f80c914ee26141734029851a09b2005c02d0012002c027804b0b7e29f43058ab5039a2f3a005c0090016012c3058029009e0dfc4d98bcf0cf202f41728f4e805300a4004804b0c16002c15183a70062013c1bf89b3179e19e433d85650ace00f458d86830f5e1eb4397895511b206ec55a82e50d4221940e0803f0e360b6418981d91ea2324413d8d70807b015c02881e10efe09aa019c21d043d00c601480090096182c151808100de1aac16e8e1f0702122424180470956092409080948053002c401401d80ea025c00cc08f0106384200bcf4b1111002e005801701fe312c28b806911f9005e00c800b1896005c028802905fe00b406886830f5a255402880308033002c625801700a20dec28b806905fe00b4068806f091202a403a80290d0600647a5817680331eb44aa88811936222200bc00b014e006400b803301a2010c01686830f5a255417f90c1109e00b40058c4b0a2e01a400e4033889a08ac18382ff17e62cac31a867f00c6))) (q (q (ReplayFast.packedGroup 5 0x12c42f08008801f0004464800f003204fc06e8059143e022c2b280870706089a007c8c900061f34000822b027e037402c90a5143e0a94683808701922dcc00d8db5041e190c21780ae801716943ef87ed0fba0b84110804c80130004003822706c60b8c42a400590ca110c0194003800a000c00280631192008403c80930002273400f8089004500160008005001223240d282e10b3a2c0c01284ff006e2832002c889001612bc00488c9000a003c170801d00521efc3a58c831a2a263440a88591dc606dc28282210fa2031c88b401d80020b844e685a50fba1f8c1108c8300a21efa007c0011192002400580051022376c4e688330ab600fc01540058002002c25780091192007400780050d0600a425587bf1a2a26342f084fb016a22dc11e400f801e000200ec009119200748478011004d007600088c9139a376a005c00900160074002801f0d05007600088c90012002c4158ddb09fe287c16e84bd1419002e00088c901ba1f32002c31b0f5e1eb43dc800b12fe25543788d15131a307c002863b036e0fc437b400f8bf2158c4d9830a80132224000800f005e23242ce883510420b841108b03004a2924004801c805f000400788c9005e00c4581803c80631674067402f801e23242b180010b4a167402c87ee80572924415402992aa23641cb8c9b0b1a4034014881e8047384c341400f911200d401088c9004601c400785a50fd212bc01a88c9003e1a0c3d787ad12fe25542588397193617840008625139a264c113881f201a19942b289a300a9008e0008b1b0d061ebc3d6897f12aa12c47a685e10c4a18cc4408563139a00e2007c021119201c400785a50fd2000409f8a1f214a022c2c3808701923e9403480aa804322244648021095e1c64008837f163619c43418feb0f59008600088c901ba00d40108b1b0d061eb44aa8f4d0c4a18cc15b8880804323240088018801f01c42b1800e802f089c00040118002016c30f8056801f2a44000400b86360bd2004c4b711b63d6a002c329012d0006000804a8007167403f40018006008c14a800080070a8c000c02d002e200c00680070012000c58d86830f5e002c0008005103608644328443005d002e00380750106110c2ad805e800701ec00b8803000e000c00f86830f5e00ac42a4003802e001c0048003001e0064260805706fe018406583c10862002a001c009002e0034001803b089a200c018801100861a0c3d7872f0042206c52686310ef900c6004844d002e200c00680070982015c03081af05e22f9c30d800b01320584046803080071134003801300421ebc34184ab008601f402b8dcd0cbe032c33d85650ace) (ReplayFast.packedGroup 3 0x1d7200bc8c90006009c010400f9192006c00b80208017000c007800b0091005e0018025004619e42b28fa5002d0086464802900de006e02588c9000600043e64017805e002c30d8029004e005c4fb80aa8003002400080950c36006c010400181660002017ca1f000100ae0208000805327340004027813e0002012c0590001008e852800080433b0c000401d9336000200dc05d0001006612f8000802308b4000400f85f60002005c2fd0001002609f800080070a8c001400589fe2152001c04b00f6013c001800d001e001446480070022002400540058006001c58d8683000a1eba004c011003e1a0c3d7895d12fe)) (q (ReplayFast.packedGroup 2 0x1434985e1016e19a410783a8800b0014003400f9192000c00780790b3a16942d1807f00ce01dc0008029004e0204044808f12b22922007c04b0f9a006c46480030022003c00b8231160e10f427f8021002a008e523875d0f5e011c4bf858900550086007801b002e2c1c27f843d119208c401180470546) (q (ReplayFast.packedGroup 1 0x10f44648003001a004c00a8001003e004401140058006003c00680131192000400f800900222c1c40a800b116a00643d78fa512fe007448e8643085e) (ReplayFast.packedGroup 0 0xb403d87cd0096003c003800509fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2441057 : (runProg 6 (evenMask 217) (s2441057,get4 s2441057 0) p2441057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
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
  intro h32 h48 h52 h58 h59 h61 h64 h76 h112 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u12 := (R (R (R Z4024 u48 48) u76 76) u112 112)
  have u51 := (R (R (R Z4141 u48 48) u112 112) u115 115)
  have good : Claims4 f s2441057 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4054,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u32 Z1172 32),(R u70 Z1949 70),Z2784⟩,⟨⟨(R (R Z525 u67 67) u76 76),(R (R Z4142 u48 48) u112 112),(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1375,Z2161,Z3052⟩,⟨(R u1 Z798 1),Z1516,Z2336,Z3382⟩,⟨(R Z1002 u116 116),Z1736,(R (R Z2589 u116 116) u122 122),Z3775⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4073,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),(R u71 Z2000 71),Z2804⟩,⟨⟨Z622,Z4164,Z622,Z622⟩,(R u32 Z1393 32),(R Z2217 u123 123),Z3200⟩,⟨Z845,(R u32 Z1543 32),(R Z2379 u112 112),Z3519⟩,⟨Z1045,Z1799,(R u52 (R u51 Z2654 51) 52),Z3835⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4104,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1291 u58 58),(R u57 Z2074 57),Z2836⟩,⟨(R u70 Z667 70),Z1456,Z2251,Z3257⟩,⟨Z889,(R (R u32 Z1609 32) u64 64),Z2424,Z3589⟩,⟨(R u70 Z1089 70),(R Z1851 u116 116),(R Z2726 u61 61),Z3874⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4122,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,(R Z1321 u122 122),Z2117,Z2894⟩,⟨(R u7 Z704 7),(R u32 Z1485 32),(R Z2301 u61 61),Z3320⟩,⟨(R (R Z949 u67 67) u115 115),Z1687,(R u57 Z2505 57),Z3713⟩,⟨(R u7 Z1126 7),(R Z1900 u69 69),Z2753,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1186 u8 8),Z1958,Z2788⟩,⟨⟨Z590,(R (R Z4146 u48 48) u112 112),Z590,Z590⟩,(R u32 Z1380 32),(R Z2168 u122 122),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨(R u1 Z808 1),(R Z1528 u96 96),Z2348,Z3390⟩,⟨Z1019,Z1746,(R u52 (R u51 Z2597 51) 52),Z3789⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4078,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),Z2005,Z2808⟩,⟨(R Z630 u69 69),Z1410,(R Z2222 u123 123),(R (R Z3207 u122 122) u125 125)⟩,⟨Z860,Z1550,Z2394,Z3531⟩,⟨(R Z1054 u69 69),Z1830,(R u52 Z2659 52),Z3841⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4109,(R u12 Z424 12),(R u12 Z424 12)⟩,(R Z1295 u58 58),(R u57 Z2081 57),Z2847⟩,⟨(R u70 Z676 70),Z1462,(R (R Z2271 u76 76) u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z896 u66 66),(R u1 Z1644 1),(R Z2430 u112 112),Z3613⟩,⟨(R u70 Z1097 70),Z1869,Z2732,Z3878⟩⟩,⟨⟨⟨(R u12 Z477 12),Z4127,(R u12 Z477 12),(R u12 Z477 12)⟩,(R Z1346 u59 59),Z2135,(R Z2908 u116 116)⟩,⟨(R u71 Z723 71),Z1490,Z2307,Z3328⟩,⟨(R u52 Z964 52),Z1707,(R u121 Z2531 121),Z3722⟩,⟨(R u71 Z1142 71),(R u6 Z1912 6),Z2761,(R (R Z4040 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4063,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1976 7),Z2793⟩,⟨⟨Z607,Z4151,Z607,Z607⟩,(R u12 Z1385 12),(R Z2191 u59 59),Z3178⟩,⟨(R u65 Z826 65),(R Z1533 u96 96),Z2362,Z3443⟩,⟨Z1031,Z1773,(R u51 Z2607 51),Z3805⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4083,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u121 Z1252 121),Z2049,Z2815⟩,⟨(R u6 Z635 6),(R (R Z1426 u76 76) u96 96),(R u12 Z2227 12),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z873,Z1573,Z2399,Z3566⟩,⟨(R u6 Z1067 6),Z1838,(R u52 Z2665 52),Z3860⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4113,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1306,(R u121 Z2098 121),(R Z2857 u115 115)⟩,⟨Z686,Z1471,Z2277,Z3301⟩,⟨(R u51 Z916 51),(R u65 Z1673 65),Z2488,Z3619⟩,⟨(R u70 Z1103 70),Z1881,Z2739,Z3882⟩⟩,⟨⟨⟨Z493,Z4131,Z493,Z493⟩,Z1354,(R Z2142 u58 58),(R u57 Z2926 57)⟩,⟨(R u71 Z730 71),(R u32 Z1494 32),(R Z2323 u125 125),Z3339⟩,⟨Z988,Z1721,Z2548,Z3737⟩,⟨(R u71 Z1150 71),(R u6 Z1925 6),Z2768,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4068,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1220 57),(R u71 Z1993 71),Z2800⟩,⟨⟨Z613,Z4160,Z613,Z613⟩,(R u12 Z1389 12),Z2200,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u65 Z834 65),(R u32 Z1537 32),Z2374,Z3491⟩,⟨Z1037,(R (R Z1795 u67 67) u115 115),(R u52 (R u51 Z2650 51) 52),Z3823⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4088,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1260 121),Z2064,(R u51 Z2823 51)⟩,⟨(R u6 Z648 6),(R Z1450 u61 61),Z2237,(R (R Z3237 u59 59) u61 61)⟩,⟨Z880,Z1579,Z2419,Z3574⟩,⟨(R u6 Z1076 6),Z1847,Z2707,Z3864⟩⟩,⟨⟨⟨Z454,Z4118,Z454,Z454⟩,(R Z1317 u122 122),(R u121 Z2106 121),Z2887⟩,⟨(R u7 Z695 7),(R Z1479 u125 125),Z2289,(R (R Z3316 u96 96) u112 112)⟩,⟨Z929,(R u65 Z1681 65),(R u57 Z2497 57),Z3661⟩,⟨(R u7 Z1116 7),Z1889,(R Z2748 u125 125),Z3886⟩⟩,⟨⟨⟨Z519,Z4136,Z519,Z519⟩,(R Z1371 u123 123),Z2150,(R u121 Z2942 121)⟩,⟨(R u32 (R u12 Z751 12) 32),Z1500,(R Z2328 u125 125),Z3375⟩,⟨Z998,Z1727,Z2574,Z3752⟩,⟨(R u71 Z1156 71),(R u70 Z1941 70),Z2780,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4055 u48 48) u112 112),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u32 Z1174 32),(R u70 Z1950 70),Z2785⟩,⟨⟨(R u12 Z528 12),(R (R Z4143 u48 48) u112 112),(R u12 Z528 12),(R u12 Z528 12)⟩,(R u32 Z1376 32),(R Z2164 u122 122),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨(R u1 Z802 1),Z1517,Z2337,Z3384⟩,⟨(R Z1003 u116 116),(R Z1741 u66 66),(R (R Z2591 u116 116) u122 122),Z3780⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4074,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),(R u71 Z2002 71),Z2805⟩,⟨⟨Z625,Z4165,Z625,Z625⟩,(R u32 (R u12 Z1394 12) 32),(R Z2219 u123 123),Z3204⟩,⟨Z847,(R u32 Z1544 32),(R Z2381 u112 112),Z3521⟩,⟨Z1048,Z1826,(R u52 (R u51 Z2655 51) 52),Z3837⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z4105 u48 48) u112 112),(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1292 u58 58),(R u57 Z2076 57),Z2840⟩,⟨(R u70 Z668 70),Z1457,Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z892 u66 66),(R (R u32 Z1610 32) u64 64),Z2425,Z3591⟩,⟨(R u70 Z1091 70),Z1852,Z2727,Z3875⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4123,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,Z1322,Z2121,Z2899⟩,⟨(R u7 Z706 7),Z1486,(R Z2302 u61 61),Z3321⟩,⟨(R (R Z950 u67 67) u115 115),Z1693,(R u121 Z2519 121),Z3716⟩,⟨(R u7 Z1127 7),(R Z1901 u69 69),Z2754,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4060,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1193,(R u7 Z1967 7),Z2790⟩,⟨⟨Z599,Z4148,Z599,Z599⟩,(R u32 (R u12 Z1381 12) 32),(R Z2169 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u1 Z811 1),(R Z1529 u96 96),(R Z2351 u48 48),Z3432⟩,⟨Z1022,(R u51 Z1754 51),(R u52 (R u51 Z2600 51) 52),Z3793⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4079,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1246 121),Z2038,(R u51 Z2811 51)⟩,⟨(R Z631 u69 69),Z1416,Z2223,(R (R Z3209 u122 122) u125 125)⟩,⟨Z863,Z1552,Z2395,Z3545⟩,⟨(R Z1055 u69 69),Z1832,(R u52 Z2660 52),Z3854⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4110,(R u12 Z425 12),(R u12 Z425 12)⟩,Z1296,(R u57 Z2083 57),(R Z2853 u115 115)⟩,⟨(R u70 Z677 70),Z1465,(R (R Z2274 u76 76) u112 112),Z3291⟩,⟨Z898,(R u1 Z1647 1),(R Z2431 u112 112),Z3614⟩,⟨(R u70 Z1099 70),(R Z1874 u5 5),Z2733,Z3879⟩⟩,⟨⟨⟨(R u12 Z480 12),Z4128,(R u12 Z480 12),(R u12 Z480 12)⟩,(R Z1347 u59 59),(R Z2138 u58 58),Z2909⟩,⟨(R u71 Z726 71),Z1491,Z2311,Z3331⟩,⟨Z978,(R Z1715 u2 2),(R u121 Z2532 121),Z3724⟩,⟨(R u71 Z1144 71),(R u6 Z1914 6),Z2762,Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4065,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1978 7),Z2794⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,(R u32 Z1386 32),(R Z2193 u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z828 65),Z1534,Z2363,Z3445⟩,⟨Z1032,Z1774,(R (R u51 Z2620 51) u59 59),Z3806⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4085,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1255 121),(R (R Z2059 u72 72) u112 112),(R u51 Z2817 51)⟩,⟨(R u6 Z638 6),(R (R Z1427 u76 76) u96 96),Z2231,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z875,Z1575,Z2401,Z3569⟩,⟨(R u6 Z1069 6),Z1840,(R u52 Z2666 52),Z3861⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4114,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1307,(R u121 Z2100 121),(R Z2858 u115 115)⟩,⟨(R u7 Z688 7),(R Z1476 u125 125),Z2278,(R (R Z3313 u96 96) u112 112)⟩,⟨(R Z919 u3 3),(R u65 Z1675 65),(R u57 (R u51 Z2490 51) 57),Z3620⟩,⟨Z1105,Z1883,Z2742,Z3883⟩⟩,⟨⟨⟨Z512,(R (R Z4132 u48 48) u112 112),Z512,Z512⟩,Z1360,Z2145,(R u57 Z2927 57)⟩,⟨(R u71 Z732 71),(R u32 Z1496 32),(R Z2325 u125 125),Z3341⟩,⟨Z989,Z1722,(R u52 Z2554 52),Z3739⟩,⟨(R u71 Z1152 71),(R u70 Z1935 70),Z2770,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4069 u48 48) u112 112),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1223 57),(R u71 Z1994 71),Z2801⟩,⟨⟨Z616,Z4161,Z616,Z616⟩,Z1390,Z2203,(R (R Z3184 u58 58) u64 64)⟩,⟨(R u65 Z835 65),(R u32 Z1538 32),(R Z2376 u112 112),Z3495⟩,⟨Z1039,(R (R Z1796 u67 67) u115 115),(R u52 (R u51 Z2651 51) 52),Z3829⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4089,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),(R u57 Z2067 57),(R u51 Z2824 51)⟩,⟨(R u6 Z651 6),(R Z1451 u61 61),(R u12 Z2238 12),Z3245⟩,⟨Z882,(R Z1581 u96 96),Z2420,Z3575⟩,⟨(R u6 Z1077 6),(R Z1848 u116 116),(R Z2721 u61 61),Z3866⟩⟩,⟨⟨⟨Z457,Z4119,Z457,Z457⟩,(R Z1318 u122 122),(R u121 Z2107 121),Z2888⟩,⟨(R u7 Z697 7),(R Z1480 u125 125),(R Z2297 u61 61),Z3317⟩,⟨Z935,(R u65 Z1682 65),(R u57 (R u51 Z2499 51) 57),Z3707⟩,⟨(R u7 Z1120 7),Z1890,(R Z2750 u125 125),Z4032⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4137,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R Z1372 u123 123),Z2154,(R u121 Z2943 121)⟩,⟨(R (R (R (R Z790 u72 72) u76 76) u96 96) u112 112),Z1512,Z2329,Z3376⟩,⟨(R Z999 u116 116),Z1730,Z2577,Z3756⟩,⟨Z1158,(R u70 Z1944 70),Z2781,Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4056,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1178 32),(R u70 Z1951 70),Z2786⟩,⟨⟨(R u12 Z551 12),(R (R Z4144 u48 48) u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,(R u12 Z1378 12),(R Z2166 u122 122),Z3097⟩,⟨(R u1 Z804 1),Z1525,Z2339,Z3385⟩,⟨Z1004,(R Z1742 u66 66),(R Z2592 u122 122),Z3783⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4075,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),(R u71 Z2003 71),Z2806⟩,⟨⟨(R Z627 u69 69),Z4166,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1403,(R Z2220 u123 123),(R (R Z3205 u122 122) u125 125)⟩,⟨Z854,Z1547,Z2382,Z3522⟩,⟨(R Z1051 u69 69),Z1827,(R u52 (R u51 Z2656 51) 52),Z3839⟩⟩,⟨⟨⟨Z417,Z4106,Z417,Z417⟩,(R Z1293 u58 58),(R u57 Z2078 57),Z2841⟩,⟨(R u70 Z670 70),Z1459,Z2257,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z894 u66 66),(R (R u32 Z1613 32) u64 64),Z2427,Z3593⟩,⟨(R u70 Z1093 70),Z1860,Z2729,Z3876⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),(R (R Z4124 u48 48) u112 112),(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,(R Z1344 u59 59),Z2124,(R Z2906 u116 116)⟩,⟨(R u71 Z720 71),Z1487,Z2304,Z3323⟩,⟨Z951,Z1701,(R u121 Z2522 121),Z3718⟩,⟨(R u7 Z1130 7),(R Z1903 u69 69),Z2755,Z4038⟩⟩⟩,⟨⟨⟨⟨Z141,Z4061,Z141,Z141⟩,Z1196,(R u7 Z1973 7),Z2791⟩,⟨⟨(R Z601 u5 5),Z4149,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1382 32),Z2170,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨(R u65 Z821 65),(R Z1530 u96 96),Z2360,Z3437⟩,⟨(R Z1025 u5 5),(R u51 Z1760 51),(R u52 (R u51 Z2601 51) 52),Z3801⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4080,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1249 121),Z2040,(R u51 Z2812 51)⟩,⟨(R Z632 u69 69),(R (R Z1422 u76 76) u96 96),Z2225,Z3211⟩,⟨(R Z868 u2 2),Z1571,Z2396,Z3563⟩,⟨Z1057,Z1834,(R u52 Z2661 52),Z3858⟩⟩,⟨⟨⟨Z431,Z4111,Z431,Z431⟩,Z1297,(R u121 Z2093 121),(R Z2854 u115 115)⟩,⟨(R u70 Z679 70),Z1466,(R (R Z2275 u76 76) u112 112),Z3292⟩,⟨(R u51 Z907 51),(R u1 Z1659 1),(R Z2432 u112 112),Z3615⟩,⟨(R u70 Z1100 70),Z1879,Z2736,Z3880⟩⟩,⟨⟨⟨(R u12 Z484 12),Z4129,(R u12 Z484 12),(R u12 Z484 12)⟩,Z1350,(R Z2140 u58 58),(R Z2910 u116 116)⟩,⟨(R u71 Z727 71),(R u32 Z1492 32),Z2317,Z3333⟩,⟨Z979,(R Z1716 u2 2),(R Z2537 u115 115),Z3733⟩,⟨(R u71 Z1146 71),(R u6 Z1915 6),Z2764,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4066,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1214 u72 72) u96 96),(R u71 Z1988 71),Z2796⟩,⟨⟨Z610,Z4158,Z610,Z610⟩,(R u32 (R u12 Z1387 12) 32),(R Z2194 u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z830 65),(R u32 Z1535 32),Z2365,Z3446⟩,⟨Z1034,Z1777,(R u52 (R u51 Z2648 51) 52),Z3816⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4086,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1257 121),(R (R Z2061 u72 72) u112 112),Z2820⟩,⟨(R u6 Z642 6),Z1428,(R u12 Z2232 12),(R (R Z3235 u61 61) u64 64)⟩,⟨Z876,Z1576,(R Z2404 u48 48),Z3570⟩,⟨(R u6 Z1073 6),Z1843,(R u52 Z2673 52),Z3862⟩⟩,⟨⟨⟨Z440,(R (R Z4115 u48 48) u112 112),Z440,Z440⟩,Z1309,(R u121 Z2102 121),Z2859⟩,⟨(R u7 Z691 7),(R Z1477 u125 125),Z2280,(R (R Z3314 u96 96) u112 112)⟩,⟨Z925,(R u65 Z1676 65),(R u57 Z2493 57),Z3632⟩,⟨Z1110,Z1884,Z2745,Z3884⟩⟩,⟨⟨⟨Z513,Z4133,Z513,Z513⟩,Z1365,Z2147,(R u57 Z2928 57)⟩,⟨Z735,(R u32 Z1497 32),(R Z2326 u125 125),Z3372⟩,⟨Z991,Z1724,(R Z2566 u58 58),Z3746⟩,⟨(R u71 Z1153 71),(R u70 Z1938 70),Z2771,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4070,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1225 57),(R u71 Z1997 71),Z2802⟩,⟨⟨Z618,Z4162,Z618,Z618⟩,(R u12 Z1391 12),Z2209,Z3198⟩,⟨(R u65 Z837 65),(R u32 Z1540 32),(R Z2377 u112 112),Z3498⟩,⟨Z1041,(R (R Z1797 u67 67) u115 115),(R u52 (R u51 Z2652 51) 52),Z3830⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4102,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1263,(R u57 Z2070 57),Z2834⟩,⟨(R u6 Z653 6),(R Z1453 u61 61),(R u12 Z2239 12),Z3246⟩,⟨Z884,(R Z1584 u96 96),Z2421,Z3578⟩,⟨Z1079,(R Z1849 u116 116),(R Z2722 u61 61),Z3868⟩⟩,⟨⟨⟨Z466,Z4120,Z466,Z466⟩,(R Z1319 u122 122),(R u121 Z2109 121),Z2889⟩,⟨(R u7 Z700 7),Z1481,(R Z2299 u61 61),Z3318⟩,⟨(R (R Z947 u67 67) u115 115),(R u65 Z1684 65),(R u57 (R u51 Z2502 51) 57),Z3708⟩,⟨(R u7 Z1122 7),Z1892,(R Z2751 u125 125),Z4033⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),Z4139,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R Z1373 u123 123),Z2156,(R u121 Z2944 121)⟩,⟨(R (R (R (R Z791 u72 72) u76 76) u96 96) u112 112),Z1513,Z2334,Z3378⟩,⟨(R Z1000 u116 116),Z1731,Z2586,Z3757⟩,⟨Z1163,(R u70 Z1946 70),Z2782,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1181 32),Z1952,Z2787⟩,⟨⟨Z580,(R (R Z4145 u48 48) u112 112),Z580,Z580⟩,Z1379,(R Z2167 u122 122),(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨(R u1 Z806 1),Z1526,Z2346,Z3386⟩,⟨Z1013,(R Z1744 u66 66),(R (R Z2593 u116 116) u122 122),Z3787⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4076,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R u51 Z2807 51)⟩,⟨⟨(R Z628 u69 69),Z4167,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R Z2221 u123 123),(R (R Z3206 u122 122) u125 125)⟩,⟨Z856,Z1549,Z2393,Z3524⟩,⟨(R Z1053 u69 69),Z1829,(R u52 (R u51 Z2657 51) 52),Z3840⟩⟩,⟨⟨⟨Z421,Z4108,Z421,Z421⟩,(R Z1294 u58 58),(R u57 Z2080 57),Z2846⟩,⟨(R u70 Z674 70),Z1460,Z2263,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z895 u66 66),Z1640,(R Z2429 u112 112),Z3596⟩,⟨(R u70 Z1095 70),Z1866,Z2730,Z3877⟩⟩,⟨⟨⟨Z474,Z4125,Z474,Z474⟩,(R Z1345 u59 59),Z2130,(R Z2907 u116 116)⟩,⟨(R u71 Z721 71),Z1488,Z2306,Z3327⟩,⟨(R u52 Z955 52),Z1704,(R u121 Z2523 121),Z3719⟩,⟨(R u71 Z1139 71),Z1905,Z2758,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4062,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,Z1202,(R u7 Z1974 7),Z2792⟩,⟨⟨(R Z602 u5 5),Z4150,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u12 Z1383 12),Z2185,Z3158⟩,⟨(R u65 Z824 65),(R Z1531 u96 96),Z2361,Z3441⟩,⟨(R Z1027 u5 5),(R u51 Z1763 51),(R u51 Z2606 51),Z3803⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z4082 u48 48) u112 112),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u121 Z1251 121),Z2043,(R u51 Z2813 51)⟩,⟨Z633,(R (R Z1424 u76 76) u96 96),Z2226,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z872,Z1572,Z2398,Z3564⟩,⟨(R u6 Z1063 6),Z1836,(R u52 Z2663 52),Z3859⟩⟩,⟨⟨⟨(R u12 Z433 12),Z4112,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1301,(R u121 Z2096 121),(R Z2855 u115 115)⟩,⟨Z682,Z1468,Z2276,Z3295⟩,⟨(R u51 Z913 51),(R u65 Z1670 65),(R Z2433 u112 112),Z3616⟩,⟨(R u70 Z1102 70),Z1880,Z2738,Z3881⟩⟩,⟨⟨⟨Z490,Z4130,Z490,Z490⟩,Z1351,(R Z2141 u58 58),(R Z2911 u116 116)⟩,⟨(R u71 Z729 71),(R u32 Z1493 32),Z2320,Z3337⟩,⟨Z980,Z1720,Z2541,Z3735⟩,⟨(R u71 Z1148 71),(R u6 Z1923 6),Z2767,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4067,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1216,(R u71 Z1991 71),Z2797⟩,⟨⟨Z612,Z4159,Z612,Z612⟩,(R u32 Z1388 32),(R Z2195 u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u65 Z832 65),(R u32 Z1536 32),Z2372,Z3488⟩,⟨Z1035,Z1783,(R u52 (R u51 Z2649 51) 52),Z3817⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4087,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1258 121),(R (R Z2063 u72 72) u112 112),Z2821⟩,⟨(R u6 Z644 6),Z1442,(R u12 Z2233 12),(R (R Z3236 u59 59) u64 64)⟩,⟨Z878,Z1578,(R Z2406 u48 48),Z3572⟩,⟨(R u6 Z1074 6),(R Z1846 u116 116),Z2700,Z3863⟩⟩,⟨⟨⟨Z453,Z4116,Z453,Z453⟩,Z1312,(R u121 Z2104 121),(R Z2883 u64 64)⟩,⟨(R u7 Z694 7),(R Z1478 u125 125),Z2283,(R (R Z3315 u96 96) u112 112)⟩,⟨Z926,(R u65 Z1679 65),(R u57 Z2496 57),Z3641⟩,⟨(R u7 Z1113 7),Z1886,(R Z2747 u125 125),Z3885⟩⟩,⟨⟨⟨Z516,Z4135,Z516,Z516⟩,(R Z1370 u123 123),Z2148,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u32 (R u12 Z745 12) 32),Z1499,(R Z2327 u125 125),Z3373⟩,⟨Z994,Z1725,Z2573,Z3749⟩,⟨(R u71 Z1155 71),(R u70 Z1940 70),Z2776,Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4072,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1226 57),(R u71 Z1999 71),Z2803⟩,⟨⟨Z619,Z4163,Z619,Z619⟩,(R u32 (R u12 Z1392 12) 32),Z2214,Z3199⟩,⟨Z840,(R u32 Z1541 32),(R Z2378 u112 112),Z3517⟩,⟨Z1043,(R (R Z1798 u67 67) u115 115),(R u52 (R u51 Z2653 51) 52),Z3833⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4103,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1269,(R u57 Z2072 57),Z2835⟩,⟨(R u70 Z664 70),(R Z1454 u61 61),(R u12 Z2243 12),Z3247⟩,⟨Z886,(R Z1585 u96 96),Z2422,Z3579⟩,⟨(R u70 Z1086 70),(R Z1850 u116 116),(R Z2725 u61 61),Z3873⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4121,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R Z1320 u122 122),Z2112,Z2893⟩,⟨(R u7 Z701 7),(R u32 Z1482 32),(R Z2300 u61 61),Z3319⟩,⟨(R (R Z948 u67 67) u115 115),(R u65 Z1685 65),(R u57 (R u51 Z2503 51) 57),Z3710⟩,⟨(R u7 Z1124 7),Z1895,(R Z2752 u125 125),Z4034⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u76 76),(R (R Z4140 u48 48) u112 112),(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,(R Z1374 u123 123),Z2158,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u1 Z795 1),Z1514,Z2335,Z3380⟩,⟨(R Z1001 u116 116),Z1733,(R (R Z2588 u116 116) u122 122),Z3763⟩,⟨(R u32 Z1168 32),(R u70 Z1947 70),Z2783,Z4053⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2441057 ok2441057)
