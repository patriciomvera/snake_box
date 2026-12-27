import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2439041 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358756543) (lf 286739) (lf 286739)) (node (lf 3288703019) (lf 117661166649416) (lf 3288703019) (lf 3288703019)) (lf 55531042054213) (lf 1859683)) (node (node (lf 954848893111279762) (lf 3309861) (lf 954848893111279762) (lf 954848893111279762)) (lf 1080969475564880044) (lf 113813212455107) (lf 136904835915977)) (node (node (lf 6375858207) (lf 3318163) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 16174948553) (lf 130307900350637)) (node (node (lf 1026919682362613922) (lf 136349643374616) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216705583) (lf 14966939803) (lf 132507191877809))) (node (node (node (lf 630813) (lf 17249067201) (lf 630813) (lf 630813)) (node (lf 15906250925) (lf 125358687682646) (lf 15906250925) (lf 15906250925)) (lf 1026937276964839618) (lf 15504007331)) (node (node (lf 101715631349911) (lf 3309873) (lf 101715631349911) (lf 101715631349911)) (lf 1482805) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 10805829789) (lf 3178861) (lf 10805829789) (lf 10805829789)) (lf 102816351084699) (lf 1728659) (lf 1957999)) (node (node (lf 126455515504802) (lf 139649252048936) (lf 126455515504802) (lf 126455515504802)) (lf 1581121) (lf 14832804045) (lf 1007699))) (node (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 138553901154406) (lf 11879702699) (lf 11879702699)) (lf 127007486173379) (lf 130307766132933)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 8707854109071898132676) (lf 131407411765419)) (node (node (lf 11208532131) (lf 3408249) (lf 11208532131) (lf 11208532131)) (lf 68723839311925) (lf 990909030104334484) (lf 132507192090831)) (node (node (lf 128105521160359) (lf 1638472) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744801) (lf 1827031) (lf 16712007864))) (node (node (node (lf 29138736029715) (lf 3211535) (lf 29138736029715) (lf 29138736029715)) (lf 11215908654132681343016) (lf 128107132035271) (lf 131407277777095)) (node (node (lf 12684861595) (lf 3244363) (lf 12684861595) (lf 12684861595)) (lf 11511308769138242289688) (lf 16040714443) (lf 68726792478765)) (node (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 106115557138589) (lf 8120885321) (lf 8855513644349823500462)) (node (node (lf 10994736874783114616866) (lf 128655343566906) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5033746499) (lf 14967087313) (lf 141304224522429)))) (node (node (node (node (lf 1335443) (lf 140754602934462) (lf 1335443) (lf 1335443)) (node (lf 3288703013) (lf 131954818023496) (lf 3288703013) (lf 3288703013)) (lf 117111478853827) (lf 6778806307)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (lf 3959857203) (lf 129206375243971) (lf 132506789388489)) (node (node (lf 14966595743) (lf 3375461) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550665770) (lf 5704933443) (lf 132507057823949)) (node (node (lf 56627600613411) (lf 1376296) (lf 56627600613411) (lf 56627600613411)) (lf 106115691405471) (lf 122060556288154) (lf 141303419347153))) (node (node (node (lf 1679517) (lf 17249050865) (lf 1679517) (lf 1679517)) (node (lf 8707709976289488486564) (lf 136353804124246) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 56630151028807) (lf 1876069)) (node (node (lf 720660063086346376) (lf 3375413) (lf 720660063086346376) (lf 720660063086346376)) (lf 11363446580124630417428) (lf 7315497029) (lf 61030211084331)) (node (node (lf 106113677893785) (lf 3285391) (lf 106113677893785) (lf 106113677893785)) (lf 846779546229620890) (lf 51132995624981) (lf 62129856897103)) (node (node (lf 31339370061863) (lf 109963242962996) (lf 31339370061863) (lf 31339370061863)) (lf 11806208975238779568160) (lf 16980353181) (lf 679987))) (node (node (node (lf 5570256915) (lf 3449251) (lf 5570256915) (lf 5570256915)) (node (lf 11745452199) (lf 138554169589866) (lf 11745452199) (lf 11745452199)) (lf 1035941177416278210) (lf 1062977070778040516)) (node (node (lf 837756402579759250) (lf 3408193) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 11476983971) (lf 3506553) (lf 11476983971) (lf 11476983971)) (lf 68723570810909) (lf 6376054855) (lf 132507192058031)) (node (node (lf 128104447385737) (lf 1884262) (lf 128104447385737) (lf 128104447385737)) (lf 141300197728433) (lf 14967038159) (lf 8389615723))) (node (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (lf 97318524526761) (lf 114912455598217) (lf 1071984270166999238)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 8781650092566125297862) (lf 68727060930637)) (node (node (lf 95119098552483) (lf 92369177608216) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 5704851481) (lf 1974385)) (node (node (lf 102815948431523) (lf 139650460008506) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 14966988961) (lf 1153060608667254972)))) (node (node (node (node (lf 1122313) (lf 141304359002353) (lf 1122313) (lf 1122313)) (node (lf 7315234853) (lf 117661971955796) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 7181459523)) (node (node (lf 86871620378770) (lf 3457321) (lf 86871620378770) (lf 86871620378770)) (lf 3959840787) (lf 15772278987) (lf 128108474212521)) (node (node (lf 12819095703) (lf 3359079) (lf 12819095703) (lf 12819095703)) (lf 105016045559987) (lf 14430150867) (lf 139104127590605)) (node (node (lf 1324114368627269666) (lf 116559507521576) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200551866543) (lf 68725718556749) (lf 132506789224625))) (node (node (node (lf 647199) (lf 141303956250817) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 128658162139236) (lf 4228259887) (lf 4228259887)) (lf 12027664488512367419458) (lf 1603340847750594596)) (node (node (lf 828750302635262088) (lf 3522869) (lf 828750302635262088) (lf 828750302635262088)) (lf 101716973740181) (lf 14832738507) (lf 109412288176133265261609002)) (node (node (lf 864779649745649816) (lf 3457393) (lf 864779649745649816) (lf 864779649745649816)) (lf 68723839311931) (lf 51132995510293) (lf 69826438324327)) (node (node (lf 10920688686960707141640) (lf 126455917625396) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 106115691421881) (lf 16980353229) (lf 1728691))) (node (node (node (lf 14161191059) (lf 3211529) (lf 14161191059) (lf 14161191059)) (node (lf 16040452263) (lf 139654083887216) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 1062977070777794724)) (node (node (lf 6241361947) (lf 3391811) (lf 6241361947) (lf 6241361947)) (lf 66524816023605) (lf 6375989319) (lf 62129722712165)) (node (node (lf 15235113123) (lf 3375485) (lf 15235113123) (lf 15235113123)) (lf 106115557187741) (lf 122060220809414) (lf 131407411994831)) (node (node (lf 8560081976655523119240) (lf 2064508) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545776) (lf 17114587295) (lf 8255266875))) (node (node (node (lf 117108257235091) (lf 3490073) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 936859236700815496) (lf 1071983720075411622)) (node (node (lf 8117414157133615939732) (lf 3424597) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184553) (lf 114912858317001) (lf 110016382146554406048989228)) (node (node (lf 125905692565667) (lf 105563317338136) (lf 125905692565667) (lf 125905692565667)) (lf 9298023808194401697948) (lf 14967087315) (lf 1657386792661942320)) (node (node (lf 129204361715875) (lf 125357211287616) (lf 129204361715875) (lf 129204361715875)) (lf 13624729795) (lf 17248788641) (lf 69826438225983)))) (node (node (node (node (lf 11275534473) (lf 17249067257) (lf 11275534473) (lf 11275534473)) (node (lf 12684992683) (lf 131955623329876) (lf 12684992683) (lf 12684992683)) (lf 125908377247941) (lf 15369789635)) (node (node (lf 1253401) (lf 3309867) (lf 1253401) (lf 1253401)) (lf 12148170899) (lf 5436448843) (lf 136904835670185)) (node (node (lf 1318945) (lf 3359083) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 1761491) (lf 8855504637150434525356)) (node (node (lf 127005338427555) (lf 128654135607336) (lf 127005338427555) (lf 127005338427555)) (lf 1144019871287689374) (lf 1810645) (lf 9445818464107209818288))) (node (node (node (lf 1695903) (lf 3162371) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 139653278580836) (lf 7449468971) (lf 7449468971)) (lf 118211393167559) (lf 128108474425541)) (node (node (lf 10671595675) (lf 3440955) (lf 10671595675) (lf 10671595675)) (lf 103916265447589) (lf 15906513101) (lf 131407546245323)) (node (node (lf 6644080675) (lf 3424627) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 120960574963908) (lf 69826438291535)) (node (node (lf 101716168335525) (lf 138550545711156) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 1826911) (lf 141303956185273))) (node (node (node (lf 12013756563) (lf 3260685) (lf 12013756563) (lf 12013756563)) (lf 62125695688745) (lf 44535120437257) (lf 1612345298024710182)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (lf 35737953443865) (lf 14966989007) (lf 68726792478821)) (node (node (lf 55528088969251) (lf 3473789) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021045) (lf 999917328870719638) (lf 140203773452495)) (node (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (lf 9445602263833815416992) (lf 17114587343) (lf 1711436586065559612))) (node (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (lf 132504104607917) (lf 1044949476249731208) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (lf 1116998273120764072) (lf 16174948559) (lf 132507057873101)) (node (node (lf 125906229469349) (lf 125354526933016) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 14832787611) (lf 132507192107217)) (node (node (lf 1053937981860438178) (lf 136352327729216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8338874188302428700867) (lf 140752388325536) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 548883) (lf 140203773386943) (lf 548883) (lf 548883)) (node (lf 3020251173) (lf 125357748158536) (lf 3020251173) (lf 3020251173)) (lf 55531042086981) (lf 6913040483)) (node (node (lf 954862087250813074) (lf 3326245) (lf 954862087250813074) (lf 954862087250813074)) (lf 1080969475564880040) (lf 13893214411) (lf 136904835915945)) (node (node (lf 10805829787) (lf 3342687) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 1080978823360118984) (lf 139104127639757)) (node (node (lf 1026919682631049378) (lf 138548666662936) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 69823216705567) (lf 14161633435) (lf 141303419347177))) (node (node (node (lf 630829) (lf 141304224751857) (lf 630829) (lf 630829)) (node (lf 12684992677) (lf 126458199326806) (lf 12684992677) (lf 12684992677)) (lf 1026937276964864197) (lf 15772442819)) (node (node (lf 88520954912905) (lf 3326257) (lf 88520954912905) (lf 88520954912905)) (lf 33538930286629) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 106113677910169) (lf 3195245) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221098) (lf 1744981) (lf 62129856929895)) (node (node (lf 1384489) (lf 1474612) (lf 1384489) (lf 1384489)) (lf 35738222010417) (lf 16980353237) (lf 1007667))) (node (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 11879702695) (lf 139653412798566) (lf 11879702695) (lf 11879702695)) (lf 127008023044291) (lf 130307766132901)) (node (node (lf 10671579283) (lf 3309887) (lf 10671579283) (lf 10671579283)) (lf 846777897163571348) (lf 1695823) (lf 129207851638955)) (node (node (lf 11476967587) (lf 3424633) (lf 11476967587) (lf 11476967587)) (lf 68723839311917) (lf 120960574849172) (lf 132507192090799)) (node (node (lf 128104984289445) (lf 1736788) (lf 128104984289445) (lf 128104984289445)) (lf 106115557171361) (lf 1827023) (lf 140754200363192))) (node (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (lf 11216124826914795126824) (lf 114912455614601) (lf 131407277777063)) (node (node (lf 14832345243) (lf 3293515) (lf 14832345243) (lf 14832345243)) (lf 106115288703145) (lf 14966972615) (lf 68727060930661)) (node (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472885) (lf 5839069209) (lf 9372026984762365821102)) (node (node (lf 96218878664867) (lf 131953878499386) (lf 96218878664867) (lf 96218878664867)) (lf 5570617411) (lf 17248805085) (lf 140754468831452)))) (node (node (node (node (lf 1597587) (lf 1153061708313116862) (lf 1597587) (lf 1597587)) (node (lf 4094042157) (lf 136352864600136) (lf 4094042157) (lf 4094042157)) (lf 125907571876035) (lf 7181492323)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (lf 3557187619) (lf 15772262603) (lf 132506789388457)) (node (node (lf 10671579287) (lf 3391845) (lf 10671579287) (lf 10671579287)) (lf 94905178124558541550665754) (lf 5704933395) (lf 132507057823917)) (node (node (lf 56628003282983) (lf 102265856147496) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117051) (lf 120960373571738) (lf 132507057660081))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 1433647) (lf 138552827412566) (lf 1433647) (lf 1433647)) (lf 56630687899719) (lf 59930162520101)) (node (node (lf 828750302635278484) (lf 3391797) (lf 828750302635278484) (lf 828750302635278484)) (lf 11363464594523139899412) (lf 7315628109) (lf 59930565173291)) (node (node (lf 10805813401) (lf 3375473) (lf 10805813401) (lf 10805813401)) (lf 855786745484361882) (lf 46734814781461) (lf 62129856897071)) (node (node (lf 26940786663433) (lf 116560312827956) (lf 26940786663433) (lf 26940786663433)) (lf 11806208975238779502624) (lf 14832804045) (lf 1666398938913718322))) (node (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 12819226795) (lf 139653681234026) (lf 12819226795) (lf 12819226795)) (lf 1035945575462789314) (lf 1062977070778040484)) (node (node (lf 1286173) (lf 3440961) (lf 1286173) (lf 1286173)) (lf 1515577) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 12013854883) (lf 3539321) (lf 12013854883) (lf 12013854883)) (lf 95507501207548606221221916) (lf 52232641470535) (lf 140203907735759)) (node (node (lf 128105521225897) (lf 1917034) (lf 128105521225897) (lf 128105521225897)) (lf 141300197728417) (lf 17114587351) (lf 8389615675))) (node (node (node (lf 10182981046451145187346) (lf 3178773) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 106114751783085) (lf 128106595131529) (lf 1071984270166999206)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 1712209) (lf 68727060930605)) (node (node (lf 99517145063587) (lf 98966247473176) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 8120868889) (lf 62129856946225)) (node (node (lf 129204227498147) (lf 109964048269376) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 17248805025) (lf 139104060407996)))) (node (node (node (node (lf 40134926082057) (lf 17249067261) (lf 40134926082057) (lf 40134926082057)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 106993846205060452603936802)) (node (node (lf 117657945956498) (lf 3162411) (lf 117657945956498) (lf 117657945956498)) (lf 11289668610479358230546) (lf 15772246211) (lf 136905372803273)) (node (node (lf 14966579351) (lf 3408231) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 1745107) (lf 139104127590573)) (node (node (lf 96218610196643) (lf 117659019165736) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 68725718556701) (lf 9445818464107210014928))) (node (node (node (lf 647215) (lf 17249018049) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 131956697071716) (lf 7449485359) (lf 7449485359)) (lf 113812943986883) (lf 1603336999258325028)) (node (node (lf 1269787) (lf 3277113) (lf 1269787) (lf 1269787)) (lf 103915996995749) (lf 15906480331) (lf 109412288176133265261412394)) (node (node (lf 2617548835) (lf 3482023) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 12544200348022960848916) (lf 61030076833871)) (node (node (lf 10920724715757726105608) (lf 128654940913716) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 106115691421873) (lf 16980353181) (lf 15168323762))) (node (node (node (lf 10403111059) (lf 3178765) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 1892455)) (node (node (lf 2214830101) (lf 3195205) (lf 2214830101) (lf 2214830101)) (lf 31339638497305) (lf 7449862223) (lf 68727060930667)) (node (node (lf 8338730055520019054755) (lf 3391869) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472891) (lf 122060220809366) (lf 131407411994799)) (node (node (lf 8560118005452542083208) (lf 2080894) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595545760) (lf 14967038159) (lf 2072701))) (node (node (node (lf 117108525670547) (lf 3162395) (lf 117108525670547) (lf 117108525670547)) (lf 132504104607919) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (lf 136902151184537) (lf 14027448525) (lf 110016824881924623630434348)) (node (node (lf 125906229436579) (lf 109961363914776) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401632412) (lf 14967087307) (lf 1657386792527724592)) (node (node (lf 129205167055019) (lf 126456722931776) (lf 129205167055019) (lf 129205167055019)) (lf 14161600707) (lf 17248690337) (lf 1720444884832075870)))) (node (node (node (node (lf 13423018121) (lf 141304358969537) (lf 13423018121) (lf 13423018121)) (node (lf 15906218155) (lf 136353669906516) (lf 15906218155) (lf 15906218155)) (lf 954875284611965122) (lf 15369789603)) (node (node (lf 84626873552489231146975240) (lf 3326251) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12550824099) (lf 5167996997) (lf 9150666052579048063176)) (node (node (lf 35736342749209) (lf 3391851) (lf 35736342749209) (lf 35736342749209)) (lf 105015911276715) (lf 14430134467) (lf 9298240007368015970476)) (node (node (lf 95668787273890) (lf 131952670539816) (lf 95668787273890) (lf 95668787273890)) (lf 9371810785588751483038) (lf 1810637) (lf 9445818464106941382832))) (node (node (node (lf 1695919) (lf 3187075) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 127007486189767) (lf 128108474425509)) (node (node (lf 102814874558611) (lf 3522875) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447573) (lf 14832738501) (lf 131407546245291)) (node (node (lf 2886000675) (lf 3473779) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 990909030104334484) (lf 69826438291503)) (node (node (lf 92919941079177) (lf 139650057355316) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389089) (lf 69825364418639) (lf 17181909224))) (node (node (node (lf 14161240211) (lf 3293453) (lf 14161240211) (lf 14161240211)) (lf 62125695672361) (lf 114912455614661) (lf 1612349146650951718)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (lf 66524816023593) (lf 16040730831) (lf 59930565189709)) (node (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021037) (lf 5839167561) (lf 140203773452463)) (node (node (lf 58827831877675) (lf 117660227125306) (lf 58827831877675) (lf 58827831877675)) (lf 1597507) (lf 17114587295) (lf 14020088513050138345532))) (node (node (node (lf 117110136316053) (lf 3277089) (lf 117110136316053) (lf 117110136316053)) (lf 132504104607913) (lf 1663051) (lf 136905372803303)) (node (node (lf 4228112411) (lf 3342685) (lf 4228112411) (lf 4228112411)) (lf 1116998273120764056) (lf 14027432137) (lf 132507057873069)) (node (node (lf 125906229502117) (lf 126454038577176) (lf 125906229502117) (lf 125906229502117)) (lf 69823350956091) (lf 14832722075) (lf 141303419363561)) (node (node (lf 1053944578930204834) (lf 138551351017536) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1613893) (lf 1153043565163184288) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548899) (lf 140754603065566) (lf 548899) (lf 548899)) (node (lf 4094009387) (lf 126457259802696) (lf 4094009387) (lf 4094009387)) (lf 11953868503918762827842) (lf 7181475939)) (node (node (lf 954862087519248530) (lf 3162407) (lf 954862087519248530) (lf 954862087519248530)) (lf 1080969475564863656) (lf 129206509478091) (lf 128108608430249)) (node (node (lf 10805829783) (lf 3514795) (lf 10805829783) (lf 10805829783)) (lf 33539064487979) (lf 1728595) (lf 139104127639725)) (node (node (lf 1026919682631073957) (lf 139648178307096) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11732417495893935505438) (lf 122060556353738) (lf 132507057856721))) (node (node (node (lf 147339658756124) (lf 17249050873) (lf 147339658756124) (lf 147339658756124)) (node (lf 15906218149) (lf 128657222615126) (lf 15906218149) (lf 15906218149)) (lf 1630279) (lf 15772442787)) (node (node (lf 101715631349909) (lf 3162419) (lf 101715631349909) (lf 101715631349909)) (lf 11363464596172608782372) (lf 7315529805) (lf 9150666052578913616040)) (node (node (lf 10805829785) (lf 3309933) (lf 10805829785) (lf 10805829785)) (lf 855787295844221082) (lf 6241820755) (lf 69826572574827)) (node (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 35738221944865) (lf 14832803997) (lf 811091))) (node (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 12819243183) (lf 131957099724906) (lf 12819243183) (lf 12819243183)) (lf 127008023109831) (lf 128108474179749)) (node (node (lf 12550660251) (lf 3350935) (lf 12550660251) (lf 12550660251)) (lf 828761849185206420) (lf 5436465227) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 3449251) (lf 12013838499) (lf 12013838499)) (lf 68723839311901) (lf 1761367) (lf 140203907735783)) (node (node (lf 101716168319113) (lf 1753174) (lf 101716168319113) (lf 101716168319113)) (lf 141300197728441) (lf 2089183) (lf 140754200363192))) (node (node (node (lf 46732801122323) (lf 3260687) (lf 46732801122323) (lf 46732801122323)) (lf 11216124835161333678124) (lf 128106595147913) (lf 128108608413863)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (lf 106115288703129) (lf 16040714439) (lf 62129722662989)) (node (node (lf 10773132750418941878306) (lf 3473791) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139101174472877) (lf 8120885273) (lf 9372026984762097385646)) (node (node (lf 102816082665643) (lf 136351925076026) (lf 102816082665643) (lf 102816082665643)) (lf 6644392003) (lf 14967087265) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 140203706269886) (lf 1597603) (lf 1597603)) (node (lf 7315267629) (lf 138551887888456) (lf 7315267629) (lf 7315267629)) (lf 117111747289283) (lf 6913024067)) (node (node (lf 118208171548823) (lf 3326247) (lf 118208171548823) (lf 118208171548823)) (lf 3557187603) (lf 13893198019) (lf 136904835899593)) (node (node (lf 12819095707) (lf 3424613) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550600218) (lf 5839151123) (lf 139104396091597)) (node (node (lf 56628003266595) (lf 105564391079976) (lf 56628003266595) (lf 56628003266595)) (lf 140200686117039) (lf 122059885199514) (lf 141303419314385))) (node (node (node (lf 13691617436) (lf 17249050817) (lf 13691617436) (lf 13691617436)) (node (lf 3288719403) (lf 139652339056726) (lf 3288719403) (lf 3288719403)) (lf 56630687883331) (lf 55531981545509)) (node (node (lf 828746454143238280) (lf 3424565) (lf 828746454143238280) (lf 828746454143238280)) (lf 11363464596172608667668) (lf 14027432139) (lf 61030076801067)) (node (node (lf 12953329821) (lf 3408241) (lf 12953329821) (lf 12953329821)) (lf 1548349) (lf 6241820741) (lf 69826572574799)) (node (node (lf 31339370061861) (lf 117659824472116) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238511067168) (lf 16980353237) (lf 1859795))) (node (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 16040452267) (lf 136355548954736) (lf 16040452267) (lf 16040452267)) (lf 1035945575865450695) (lf 1044961022799544484)) (node (node (lf 2214830107) (lf 3522881) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 15235080355) (lf 3187075) (lf 15235080355) (lf 15235080355)) (lf 106115557187765) (lf 12617996332616565440534) (lf 140203907735727)) (node (node (lf 6789194545579406164104) (lf 1966192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115288670369) (lf 14967038111) (lf 8523833451))) (node (node (node (lf 86321931657363) (lf 3227925) (lf 86321931657363) (lf 86321931657363)) (lf 132503030849709) (lf 128107132035209) (lf 1044962122311188646)) (node (node (lf 14832345237) (lf 3277139) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 62127843434569) (lf 68726792429645)) (node (node (lf 125905424130211) (lf 1245208) (lf 125905424130211) (lf 125905424130211)) (lf 7084401006900703232156) (lf 8120770585) (lf 1657386792662171728)) (node (node (lf 129205167038635) (lf 116561118134336) (lf 129205167038635) (lf 129205167038635)) (lf 14161584323) (lf 17248788689) (lf 1153060608667254972)))) (node (node (node (node (lf 145140366901257) (lf 141304359002305) (lf 145140366901257) (lf 145140366901257)) (node (lf 11879686315) (lf 126458065109076) (lf 11879686315) (lf 11879686315)) (lf 125907840344261) (lf 15504023779)) (node (node (lf 117658348617879) (lf 3195179) (lf 117658348617879) (lf 117658348617879)) (lf 12550840499) (lf 1053955576194228418) (lf 136905372803241)) (node (node (lf 14966841503) (lf 3424615) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 14295916739) (lf 9298240007368016167116)) (node (node (lf 127004935774371) (lf 125355600674856) (lf 127004935774371) (lf 127004935774371)) (lf 864796144299262110) (lf 1567303803253391388) (lf 9445818464107210014896))) (node (node (node (lf 148439304618014) (lf 17248952513) (lf 148439304618014) (lf 148439304618014)) (node (lf 3154468903) (lf 136354743648356) (lf 3154468903) (lf 3154468903)) (lf 118210990497987) (lf 1603340847750348836)) (node (node (lf 1270031589472165906) (lf 3359035) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 103915996995733) (lf 14027432133) (lf 109412288167125515646877738)) (node (node (lf 2885984291) (lf 3359091) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 121510330785941) (lf 61030076833839)) (node (node (lf 10920724719606218129416) (lf 131953475846196) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421857) (lf 139103053717709) (lf 2039929))) (node (node (node (lf 12013723795) (lf 3195149) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436416071) (lf 1612349146651181126)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (lf 66524279119913) (lf 14027448523) (lf 62129722712141)) (node (node (lf 1351717) (lf 3416479) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 118211594469526) (lf 140203773485263)) (node (node (lf 8560118009301034123400) (lf 105565599039546) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933595480224) (lf 17114587351) (lf 1711436586065690716))) (node (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 1044945627757707400) (lf 136904835916005)) (node (node (lf 2214846491) (lf 3293529) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 14027448521) (lf 132507057873125)) (node (node (lf 99517413531813) (lf 116558433779736) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 14967087259) (lf 132507192107241)) (node (node (lf 129205167022243) (lf 128655746220096) (lf 129205167022243) (lf 129205167022243)) (lf 15235342531) (lf 140752388325584) (lf 1720444884832075838)))) (node (node (node (node (lf 13423149193) (lf 17249067249) (lf 13423149193) (lf 13423149193)) (node (lf 11879686309) (lf 138552693194836) (lf 11879686309) (lf 11879686309)) (lf 1026932878649893058) (lf 15772475619)) (node (node (lf 88520954929301) (lf 3178801) (lf 88520954929301) (lf 88520954929301)) (lf 12550824083) (lf 6241755211) (lf 9150666052579048063144)) (node (node (lf 1297054836638056472) (lf 3441003) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 105015911276699) (lf 14430134419) (lf 9298226494919463764140)) (node (node (lf 126455112851618) (lf 136350717116456) (lf 126455112851618) (lf 126455112851618)) (lf 1144019871287591070) (lf 2072797) (lf 9445818463007429755056))) (node (node (node (lf 13825851550) (lf 3195139) (lf 13825851550) (lf 13825851550)) (node (lf 7449468967) (lf 131956831289446) (lf 7449468967) (lf 7449468967)) (lf 127008023060679) (lf 130307497681093)) (node (node (lf 10537361555) (lf 3277117) (lf 10537361555) (lf 10537361555)) (lf 101716973625493) (lf 15906480325) (lf 130307900137643)) (node (node (lf 3422871587) (lf 3252619) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 120960574963860) (lf 132507192090855)) (node (node (lf 128104447402149) (lf 1523770) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744825) (lf 69825364418591) (lf 140754200363192))) (node (node (node (lf 7748434236364146507923) (lf 3326221) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62126769446957) (lf 128106595147973) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (lf 66524816023577) (lf 13893198023) (lf 59930565189677)) (node (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021021) (lf 8120885333) (lf 9372026984762366017742)) (node (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 4765294659) (lf 140202699579599) (lf 141304224653533))) (node (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (lf 864788446912544936) (lf 1486230763086635074) (lf 132506789404873)) (node (node (lf 6375596059) (lf 3211615) (lf 6375596059) (lf 6375596059)) (lf 1116994424494424216) (lf 132505178579145) (lf 139104127639781)) (node (node (lf 810742502202319010) (lf 128653061865496) (lf 810742502202319010) (lf 810742502202319010)) (lf 69823350956079) (lf 14967005387) (lf 132507192074449)) (node (node (lf 1053944579064422562) (lf 139650862661696) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55531042021443) (lf 140752388227232) (lf 14093884496544365527102))))) (node (node (node (node (node (lf 141841429446674) (lf 140754603065534) (lf 141841429446674) (lf 141841429446674)) (node (lf 7315234859) (lf 128656283091016) (lf 7315234859) (lf 7315234859)) (lf 112713432342723) (lf 6778806339)) (node (node (lf 954862087519273109) (lf 3211559) (lf 954862087519273109) (lf 954862087519273109)) (lf 1466419) (lf 13758980291) (lf 136905372803301)) (node (node (lf 12819112095) (lf 3162467) (lf 12819112095) (lf 12819112095)) (lf 34638576115755) (lf 5839167571) (lf 139104396091621)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 122060556353690) (lf 132507057856689))) (node (node (node (lf 1417373) (lf 141304224751809) (lf 1417373) (lf 1417373)) (node (lf 15906349229) (lf 131955757547606) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 8634112179769926238370)) (node (node (lf 101715631349897) (lf 3195187) (lf 101715631349897) (lf 101715631349897)) (lf 11363464596172608782356) (lf 6241755205) (lf 1925227)) (node (node (lf 12953329823) (lf 3342701) (lf 12953329823) (lf 12953329823)) (lf 855787295844155546) (lf 51132995625029) (lf 69826572574823)) (node (node (lf 31338833174565) (lf 105565196386356) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238779568176) (lf 16980353229) (lf 811059))) (node (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 16040468655) (lf 136355146301546) (lf 16040468655) (lf 16040468655)) (lf 963883583378350274) (lf 130307497435301)) (node (node (lf 12550627475) (lf 3375425) (lf 12550627475) (lf 12550627475)) (lf 846776247694688404) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 3473785) (lf 15235063971) (lf 15235063971)) (lf 68723570810925) (lf 6376054867) (lf 132507192058063)) (node (node (lf 128105521160357) (lf 1867876) (lf 128105521160357) (lf 128105521160357)) (lf 106115557105825) (lf 1826975) (lf 8523849851))) (node (node (node (lf 46732801155093) (lf 3293455) (lf 46732801155093) (lf 46732801155093)) (lf 11216124835161333661736) (lf 128107132035269) (lf 131407143297191)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (lf 136902151184565) (lf 16040845519) (lf 62129722662957)) (node (node (lf 10773348923201055662114) (lf 3539327) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472861) (lf 8120868937) (lf 9372022478413690945710)) (node (node (lf 129204361732267) (lf 138550948364346) (lf 129204361732267) (lf 129204361732267)) (lf 97322144410151951708749891) (lf 17248805073) (lf 140754468700348)))) (node (node (node (node (lf 13020446866) (lf 141304359002361) (lf 13020446866) (lf 13020446866)) (node (lf 4094009381) (lf 139651399532616) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 6913024035)) (node (node (lf 118208171532435) (lf 3424553) (lf 118208171532435) (lf 118208171532435)) (lf 3959840803) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 14966579355) (lf 3457381) (lf 14966579355) (lf 14966579355)) (lf 94905178115550791936065562) (lf 12470386349580669698066) (lf 139104396091565)) (node (node (lf 1324083581899038754) (lf 109962437656616) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200686117023) (lf 1810525) (lf 141303419314353))) (node (node (node (lf 385055) (lf 17249018097) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 56630687948871) (lf 1603340847750594628)) (node (node (lf 828750302635278472) (lf 3473717) (lf 828750302635278472) (lf 828750302635278472)) (lf 101716973740197) (lf 13758980293) (lf 109412288176133265261609034)) (node (node (lf 12953329817) (lf 3441009) (lf 12953329817) (lf 12953329817)) (lf 35738222026805) (lf 6241820693) (lf 69826572574767)) (node (node (lf 10920724719606218145828) (lf 125356405981236) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208974138999439392) (lf 14832803997) (lf 1859763))) (node (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (node (lf 12819226791) (lf 138554572243056) (lf 12819226791) (lf 12819226791)) (lf 1035945575865442498) (lf 1062975421309026468)) (node (node (lf 1946378261) (lf 3547567) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 6375989323) (lf 1941613)) (node (node (lf 12013887651) (lf 3219847) (lf 12013887651) (lf 12013887651)) (lf 106115557187757) (lf 122609976533143) (lf 140203773485287)) (node (node (lf 8560118009301034123428) (lf 2031736) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7121298999747529801888) (lf 17114587343) (lf 8523833403))) (node (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (lf 106114751783081) (lf 1044949476249747652) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 3391829) (lf 14832607389) (lf 14832607389)) (lf 106115288604825) (lf 1513254010252525640) (lf 68726792429613)) (node (node (lf 99517413499043) (lf 102264782405656) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401697964) (lf 1549304248150851608) (lf 1657386792662171696)) (node (node (lf 102816082649251) (lf 117660629778496) (lf 102816082649251) (lf 102816082649251)) (lf 15235326147) (lf 14832771233) (lf 2089087)))) (node (node (node (node (lf 110512261243017) (lf 141304358969585) (lf 110512261243017) (lf 110512261243017)) (node (lf 11611234469) (lf 128657088397396) (lf 11611234469) (lf 11611234469)) (lf 125908377215173) (lf 15772459235)) (node (node (lf 117658348609682) (lf 3244331) (lf 117658348609682) (lf 117658348609682)) (lf 12148170915) (lf 1679437) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 3457383) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 14295916691) (lf 9298240007368016167084)) (node (node (lf 127005338443943) (lf 126455112319016) (lf 127005338443943) (lf 127005338443943)) (lf 1144019871287689390) (lf 1567320846287601692) (lf 8892402629997261095088))) (node (node (node (lf 1433759) (lf 9482770506747171700928) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 138553766936676) (lf 4228243499) (lf 4228243499)) (lf 127007083520195) (lf 130307766132963)) (node (node (lf 102815008792731) (lf 3391803) (lf 102815008792731) (lf 102815008792731)) (lf 99517816152213) (lf 14832771277) (lf 109412288176132714901618730)) (node (node (lf 3422855203) (lf 3391859) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 121510330671253) (lf 69826438324271)) (node (node (lf 97318121824421) (lf 136351522422836) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 139103053717661) (lf 25233924152))) (node (node (node (lf 14161207443) (lf 3244301) (lf 14161207443) (lf 14161207443)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 5436416069) (lf 1612349146651181094)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (lf 66524279119897) (lf 14027448519) (lf 62129722712109)) (node (node (lf 29139809902627) (lf 3441021) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 122060220711062) (lf 140203773485231)) (node (node (lf 8560118009301034107016) (lf 109963645616186) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602264933327044768) (lf 14967038111) (lf 1711436586065690684))) (node (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (lf 132503030833321) (lf 1044949476249747592) (lf 128108608659657)) (node (node (lf 4228128799) (lf 3195229) (lf 4228128799) (lf 4228128799)) (lf 864792845361676440) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 125905692598437) (lf 117657945423896) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808193998979228) (lf 14832787659) (lf 141303419363565)) (node (node (lf 837765199746654370) (lf 131954281152576) (lf 837765199746654370) (lf 837765199746654370)) (lf 14161633475) (lf 122060556337312) (lf 1720444884831944766)))) (node (node (node (node (lf 368669) (lf 141304358904001) (lf 368669) (lf 368669)) (node (lf 12685025453) (lf 139652204838996) (lf 12685025453) (lf 12685025453)) (lf 1026937276696404162) (lf 15504007363)) (node (node (lf 101715094462613) (lf 3211569) (lf 101715094462613) (lf 101715094462613)) (lf 837768498751226002) (lf 7315497035) (lf 8855486620552901755048)) (node (node (lf 106113677910173) (lf 3457387) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 1728707) (lf 9298240007367613317292)) (node (node (lf 126455515512999) (lf 138549740404776) (lf 126455515512999) (lf 126455515512999)) (lf 1144019321196232862) (lf 1810589) (lf 1007715))) (node (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (lf 118211393151171) (lf 125909316706469)) (node (node (lf 12550643867) (lf 3211583) (lf 12550643867) (lf 12550643867)) (lf 103915996881045) (lf 15906611405) (lf 131407411962059)) (node (node (lf 6644129827) (lf 3375481) (lf 6644129827) (lf 6644129827)) (lf 35738221977629) (lf 117112082825364) (lf 140203907735787)) (node (node (lf 101716168335497) (lf 1572928) (lf 101716168335497) (lf 101716168335497)) (lf 106115691323553) (lf 1576312102153994270) (lf 17181909176))) (node (node (node (lf 1220629) (lf 3162383) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 110514274869385) (lf 128108608643271)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (lf 66524279021593) (lf 14966972619) (lf 68726792478797)) (node (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 106115557138605) (lf 5839167513) (lf 9372026984762366017710)) (node (node (lf 10994520702001000833058) (lf 126456320278586) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033730115) (lf 140202699579551) (lf 141304224653501))) (node (node (node (lf 810733705035423890) (lf 3227941) (lf 810733705035423890) (lf 810733705035423890)) (lf 1080961229026328744) (lf 1486246156383649867) (lf 132506789404841)) (node (node (lf 6375596055) (lf 3277151) (lf 6375596055) (lf 6375596055)) (lf 1116998273120665752) (lf 16174948557) (lf 130307900350669)) (node (node (lf 1026915284316102818) (lf 131951596797976) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823350956063) (lf 14967005339) (lf 132507192074417)) (node (node (lf 1417261) (lf 116561655005256) (lf 1417261) (lf 1417261)) (lf 55530505183301) (lf 140752254009504) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2439041 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30f603382a89877258c48ac94512292b9e0b082a516262b9a61cc61d0d89189e004800b0c4d30de30a87b2986b0cb43ec4c3382c22c0a618c42508e130be12f876e985b051c3d94c2b8e421952614c7250fe5309e2d18584984b0cb43f54c2385d61ef2429c02508fa23744294c21956a18c260fc59d0fcd307638c87ea983718143184c19892a163260bc8110fc9233640887e2909b21344664c158856304e3988654982306943b74c0f8fb629be537890c981b10ac32c4c0b8e62195a604c7210cad301e2dc8584980b20a43f14c038c0a1b6c201862e954b1f2436c87d695271814472c6d10c5d20f64a7883c907f20fc1fe8aa491372a4c01a4845913611f442288e498031adc358849f08f92ffe3e486d914f529c64298024928729c44a14bfd880218ba546c28d107720ec5464bfb86f20cb41ea4bf986821f625fbc067054d2fd63178a7112191fe61bd87f891bb253446e437187d612bc210436f86e2009c1b74bf38a26161a596c82b17e22c643868b2c97e31f9c3f285b712092e0627f8b8097df01540484b1986ce2c625f6c4b9096a19225f5c749033219aa5f4cbe90b6316c438887e297d32ccc5f24be7825a16cc2fc4be58fc61f942d98b18915711144554be38976106a5f0c00d088619a4336874903352f7e25d842097bb1d243cd4bd797a61c443898bd697b718543264bd997a61c3c3868bd7953e00b45eac3670fcd2f4e3f187e506cb0d9454fc5a9153d2f46177812f015d2f3e1b182c2979b10ec3344bcb8b9217d2568c74915a12f264a387b6978f01ec0554bc58f3a091c3c94bc384ea075a5e0c19303a52efe2e484390aad22ae3a38668908f22ac4238bbd92821eda5ddc72116c92ee62d68bb7882e150a5dac22300592ece3938b9a97630bb43de484f92121c9c427895d0ff92ebe5d587d4975b0b2c3e04bab961a2542479c94511e52ea617687be974f0bb43e04ba584be06d25d1c8330f7d2e865748908918300d41c28865125223025cfc1790d16192a279c4f309812e763058b9b885619525ccc6170f65132e26484ca963f0b8c58f4b97852a0d341604869806a2114434484390ca210c47f85be972b0cdc1854b93818e16325b1c51916c52e461f48448971f0d643f54b8d818e0caa5c5c70900592e261b187e6970f1ce43f9488f928a223a5c2cb0d12112e0e20b864897031c243ce49058e1a24125bfca6f11592df63938b7b8c0619525bcc6030cb12dde30187270cad2dd63ac880496e710f43344b71849e00f25b7c67b0f752db6212865496d72d9c46444cb89961fca5b4c2e70f7d2c5e58b87b696cf25544554b6596ae1fca5b1c5c10aa5242e4aa890a920b1c3c0164871920a21c2588c7b70e4e2c425b0c5cb10112d7e34987ba96bb10f42ab465d8e6219725adc4130a712126424894296b32d5c3fb4873929a21ca5abc95d109e24fc3db4b55928625144654b539092250c3db4b518d322c525a7c11507392d363fb84d30fe92d2e19687e696930a541924875929e21d25a3c6e315c92d1658787f696871cb43f94b41909e25743fb4b3f84f60f5a59ec35906492cee20c802c91230cc43ec484b9096224259cc7ab1152257c49a4b378922163259ac5c10b0d2cce389802c96631a0c597c2f10f792cb62da87e296572504594c95512a52c9e41987ba964b17342a94b238b721fda590c5d70ab12c7e13d83d89637144c58d4b1d8926163258dc5990b0d22c642688b096330d940164b179282255445582a891df25544774b1585d61f02589c90f115d2c463fa8b0f927e2c364af895c96172ba449f4b09928625144974b078baa1562582c4290ca92c0e3018632911324f44444b01861222d642788b495ff10f45794af98d12105c23c4861806a2be44304afd8cea1eea57dc6fd0fc92be641f887501692bde2e685fc95eb10f433648d9927a2362579c5110aa92bc641085cb0bf92ace55988aa95df19ec576c82f0f752bae144833705492ba64af891095cf10043194ae58c0618c2571c8190f7d2af62588abc95c314442a94adf8c9a192c25e870b00592b76326864b097a106a56dc4e515952b663ad84e500792b5e0fa86cc95ab181436886b095a70654341866c95a31d1c01e4acf8c0a1b643574acd92a224664af89189597094c01e4ac9902e2012563c6050d6d2b16259821b00592b0e0c38152958307bc1954abf8966162a55ec4b30fc52aee3d883170b0d2ae631087b2956f186c3d94ab592162ace4aa8940922f24cc48b4a7594ea001a558c6990f752abe0aa864e955b01543d945df8726177c4064aab8a2e1eca554c0c70b0d243e425890e954f18743d94aa5907a001a551c5211543147c0074a9f8b4e00b254ec35d15052a6e14d8a99853a003a54bc6c70d9a089c54ac4b300592a4e4308855804a20fc42a4a918e46195a547c83b00ca2a3641c80069517188c24986ca951301a4543c007004a20e44a68852950b103429c4a838e0a1c0c0164a81892217642c24a7f852a0d341924a7d8dc629ee1a087d694f310f42a84433886629de24683f894eb00d441e894f10c129ce430803494e31f54537c84912ad29b61f783eb0d89147628d851d001d29ae0ca866c94d301ec29f4a6594ca2962533c2d1137d299652d817914c726fc530c2db1311297e4e08a5d8ac2271252dc2cb058229664df82d11345) (q (ReplayFast.packedGroup 6 0x138c26f83f89b53044c04a4da789c6113a605c60b181536964de8ce10fed36666cc8da394961b6451c4da1939a30a44e54d9f949629445218d9d8e461aba6cdc10f019136665258d931471365e65d8d958db218ba6c9c6050c5d35f66be8a450db228ca6c8c6251b1f0a5c3d94d8d8ef61e0c3624d8b8f961f1c4f44d898a2a188c3d94d87882611c26c2c113012d360e30f86689b030a5c3d98147058135fe4c482d912d935f636986e3146135ee4e38945134535e629f80ed0a712aae14c8aaa927b168449e4d6987d610344aa493b80120a6449d4be98f96319c3ea86e3135d2f8619b87cb0dc625145bf87d692bf00a406449558d8a241c38f494f8d8e25363278901828624024a2c16115d524f62b985a5120e00b249dc07512730b14161822302fd24de2898493091615cc20e8538926b1a043e0492985120b340b082a49247124c1fc49078d8a086c3664901842e05f247bc15f15c923d64168be891db187c5f048c5848235a2012c8c50049228e46288a291072314441488d918a223201ac9010069238e48088f491bf2404471485992522162420c9291081001e49e800690ff24f443f486d927a21b2149c94f052523464a78922919f253c47b48bb929e237a44ac94f1129184e4a6861290bb253442e4893929a224a442c94d11091eae4a287aa916f255449b43e792aa0f9a453c955116d219e4af8866914b233c45d47ab92721eaa433c9350f55219649d87aa8c27241c309450f91da143a1f3c8d107cd0a4e453829290bb2294149403590ce00d242cc8650069009642e802490af215c012484190b20092003c841000d2b5e3128ad69743180c5d0405b80b2016a60cc521183131b62908c6c97b320ac5ec4cd38c06334a6bbc7cf0ff135d63918b9c8cbb182c32e4d7385ea33a26b8c2f51a252cf614a8b3c97d718845f54be7905a2f9a569c62115a535be3e38a7a9adb1f1c3fa4acf8f922b3a6b5c68d0f81346610b8d189a3f209c68f4cff85ce2e5a65cc2e319fd21f62578cb89073180c306860f000e059c41c894d10f935a610a82809acf00ac1bb4d65892216126b1c4910d9533c64188cf09ac304bc2ff4d5f92ba1fd26aec12907b1356e27384d90f3535663ca84db0f39355e1a98c1e88a7114c3b64d339a6627fa6aac4910c3a1d443624d538d061f026a8c49109d1353e21c89338a32154248fc933123d353600b80b09a972c3461448ad928a22b26a4c1770c95246e4aa891a9a8f079412a4d45882a19424a9c9531281350e08783249a8313fc2fd4d3f8df21bec0164d3d95061f9242fc85f006934ee24286c49a73086c0fc4d378976193a69ac0d9054d210e421803490b70094480885a9a6715845084d318f620c92060c0c1001d34be3e48d2d8da61f5a695c79509721e6a622cc450ed934a65d58c6e9a4f1a3c3e04d258f8e1f5a691c27b0d2e339a41ec83d000d34862c7858491a7253c4694d1f86a61f9268ec6d1142d346e02680df010934660a181829a2f052c0a483229a2b25743b74d13802e02ba688c32d12a725544a987d69a1f085c1914d0d8e9e2032685c5eb079d342627d85f69a0f1cc43f94d0583ea0c8a681c295064534063698a1699ff05e45cb4cfd865a0f4267dc4350aa133e62ea880c99ef14643d94cf5802e2f42679c56113fd33c634a87bc99df1f1c676c6e30fad316e3718ce49223316c4884ceb90661f0a674c6990f85339e41a85010f3533963b78c458fae2ca44964b8b882a192254bc32b0646038454b47178e162e2a38ac71500561c5a02dc05b188923564a688d499c71fd4670c37b137d337e01480270e31337628985a30fce2fcc1ccc585044e038455e802c872f0e6401b839699b716f43fb4cd995660a9266bc5b70b6a00b266ac02900560db2669c7b716161962668c2c5058203ac0404ccf93c20cc44fa4ccd850e1eca665c5cb100924de49b87aa999305b43254cc78222154a5b7c81716dd33163a68391100d330e34387ba99830a244de4cbf8a2214f2589c1611626310a65ec1110ab10fde2c3858907ee125265dc6030c0a28ea42fc94d10bd2c4e58982a499730fac24a4ba18caa2e843174cb781d6241265ac0eb0a7932ce14482a499630cdc4ab87da995f1f2436c87d4995b1f1c3ea4cab84be1dca478c94511e124364a2890c995320c45b74ca785ee1f02652c6c30b19328e34387c099431f1c3718b7d18be1f5264fc425190130660058053183132763e687f499371b0c1954c9982f2073264bc0590191325630186e317f9324e39086c699230a7c3d94c8f96fa30ec3fb4c8d98761fca645c1950cd5322633a866a990f110c2a84c8592ca1dc4498c9331261320e14c87b2990314442a84c7f8c2a05e433c864c98fb0dec3fa4c7b88562dea63cc6d1183531de344879c90c7218c01a4c758ce61922639c7210f3131c62888a7898df1f2436987d498db002c0638c1898d72b343584c698dc618ba633c7cb066e1f62632c2d10f6d318e28987b291231f2c4484c618d2a1eea4a1c7b70dc6250a62fcae912a131763f9876d12bb257462dc95f125531663b286c498af01ec0584c5597561f62629cbab0fe531464a187b6989f1f64626cb5312ad312e3918c498c161952615c4251855311e17c807b05fd311631387b2988705845724c298f9a30a2620c6cf0c5d30fe21e868108ed) (ReplayFast.packedGroup 6 0x213478ecf15137d3c6e3fa896312ce21244268e0b8f6e382a78cc7b713f2291c51f89291d9628d278bc55d13d93ba6705832f118f232c46488c7115a229c5868e0719660c2c77483089e2b0cbc7044f138b5a3bda5dcca251d96288a11cc7cf051229344fb82d506f60cbc5dc87b7128224fc4a58b67114e2c3442682a706160c245a687f50752034c07e823902392ee652682d513ee0cbc7188a3305121edc4a08b67054e3b8c02f8bb914313c4609d81e09e1f095c1e74f0d8b32144c7424e0b93f20cbc7054f0b9ba61eda642c82d13a10966397825919093c2619c8f078dd61f5a608cb770dc630445724f0584ca083419c87d6990b32143fa4f038c1e062432b4ecb8c3a1bf433b8ecb0d8d3c0629c8eff87d63bf6257841c9df73b042a04ef98b4614e269bc6171a6e185c327864b0ef61a24536841a9def105c77ac5110a713bce3018a4290f701e429e411d90f60472778c96116522c0273ec0fd1cf93a3609f8e8c9ddf22b41534eed81a23a7273fc1611cfe39aa740c85b11320cdc1448e809dd70cdc3e788a911622c344ad87f318ce1f5c39685910b261bac6f34ee9969a1fd40ab80fd04723ac653987251d613b9e325864f0d1a106a772c6930f813b8e1698bf696ff2dfc1534ed99d5238f4724883c9d032bac7408ed89dc3105c29f415d800201040ae81e09dbf096c375876e9dbb1cbc0f08edb90b6226276cc30f02ae078276bc6750f813b563408b729da70dec6fcc32f1bf13b461bd87f68667366c2c5415d85120ccc0ae4ecf89ba1252761cec30b093b3648086ca9d9724043254ec99bca294a763c5391d0a0fec6198a349d8b18943d94ec3821e162a43dc85910f53b0606f804d00fd3afe4df882b13993af628985a30a7214f45f9858500be037c02680c907d612bc1538039065a125475dca830fd534d61448d349d7319dc5b9486185120a9c185830900ca03f44304eb78dfa1faa69ac3351a693ad625588549d6729cc758c89503c13abe0ab82a89d5b07643634eab86721f5c10383089d530e0c1c08a729d4f1bbc47b430d86120c3414880b49d4b105c5ed4ea38a2214fa750cbab0fed3a0607d8e8096030a2419b8c670fae12ac5808e9d01a2036418582a71d3f22b445c4e9d8b2a210447c4e9b81b23a6642382a69d2f12ac2ca88fb004a211c7034e9582a600dc0cf4b0185122c02749ca6f0fad3a4630b864e8d5b2164356886f000201aa747c2790f3905760ae82aa9d1b1aac0f04e8b882e1942356c85914e621bc71e806b008a01043d586ad061d3a2650d8e878a2614f2742c4170a713a0e20885389d030a2470382a71082010443c80b48a1f0004002850e9cff01941554e7b85120cdc73e8b4d12c625844568b29114e39147038c670616164473d887314e139f6144833710b2217c43c8e7d18ce1f5c2c8859314e22c067038207160222a273ec28912ae254445688b5061639ee1448e45054e019405a4e79922e219273bc7b705aa0a2419b8941127e2ca45b388a718ce1f5c7118cb31c8a0a9c255815700ca14a45388857000e219c43988930c2202d40f0830e9c57168c3f187e70a2638ac1cc4e758806226a739c9b50e4e26c2738c9b30e4a26d2737c7e70fca1c4c54f4e6d8cfa2dca41fce6b10ce18cc147883e9cd71824303883c9cd31424285883c9ccf185c3254e65829207da731c5071459398621e85549cbf02cc2c34e5d846608f40d74e5b97ae28d272cc7e90b0e0cb472bc0b30615395620086349ca71c9c4f94e5194661c945184e4f93ea1c944fb4e4d97ae0e6428c8a2097ab16a45ea4e4b8a320e62724c5090c221eaa723c62503d61b1a722c289066a390e03482a69c8304241ea4e3f8d62127c35b4e3d90ea22540f0830f1c77010405a4e358c2a1bd471a4e398c2e1c043274e378c2a38d6339864a9c67181436d86b09c6305844238cb29c5f058431a4e2b86ce2c6455e84bd0b1638ac2a04ddb8082033c430c23910c10e663f387e30732161a5f2cddb0b4e16a45f24e2d89be21f266ec5a30fce1f8c113851319ba38a4075802d157a162c715c04d1b3538a62898e278b4614f2712c73d0cd1388e16a8e078512381a710c2a90a571e9429586329c3f10945be4e1d8a12142c41d4e1b8f7e26fc179896c9c3327c433a89f29c2f019c4b44b5986f60b6c5ac4e1593ea384e3f287e70b6e2a0a708c6f3004a249a707c18b031229d2706c64d0c9208940be4e0b933a37e45264e0984be0e9a703c3331c0b05741524e0384be1dc2700c8dd14e137fe0cd800d02822b726fec84d12cd37ee34687ba9bf3097c16683a69bef0bcc3e24df5816a01ac43688769be725843f94df189ca111a6f7c9f31bc228ea6f6c6150cea19a26f5c51508220fe26f4c6150c91379e1c183811135379616a87b69bc71a043dd4de19bb616dc2da8be595062f926efc289116d377617987be9bb71f8c3f38dd986ce2a0a6ebc8b712c1375600388e09ba7374c16d82d1130d374e4c682d5134d37464b188491b9f1edc6e6c98905aa268a494c32f1251372e3e78da49b93079c3644dc783ea2a5a6e2c07d06c20b0a6e1c98905be25b26e0c9cb0db2271a6dfc717005a36f620c864e9b77093412881529b7306643384db783ea34fc3634db59a7e1b126d9c03b09be36c6366890703ed36be33e86689b5b1f2c3e489e09b57))) (q (ReplayFast.packedGroup 6 0x22b448a8b29114e319c3eb8f0906120c2c37486e30da60344420885b10aa29c443c889911d23bb4067815d03c23874017872f046a1eac05a80030c26196c12c845509dd05764568157027e0aac29487aa819f00c4019815d0169018e4e684ed00c61f3c4a88b0d0fe61cb4144833712ae22b44868381070629cc06781610dc639fc31840cf89da1f3c4a88b0d0fe61c9c0678dfd0add018e3e78951161a1fcc3968727019e0b4c1c083831bfa0cdc2b786e312ae254445a8959126224340b086310c0e182471788ad05120aac4478a7310c6234c735888900c60644356802304b610143b98459036113b63e783370fae1b8c36986e91e12319c0678381070613b42c98f3f1dd6210442d887911321f3c39687f312ca24c44b088a712c624546fe82890ade3c0c0f0830f016a019415581a7035a196c263877089db37f43e782891d3a0364068856f0e4e1fcc4b18961115a245445382ab1e060c3c2768eb28adf0b4c1658e3d1c3513b60d6815705a61ed43e782890e5a1fcc4b08965114e24c4187877103c213b444c88e30add38f63e088331c31033e1c08383066e1f3c1448e8112ae254445688b5161a2bac1538e070fe630a40ab872d14e622540f0830f019e38f2740c7cf066e1f5c36986e918ce3c241c08f491bce1cb43f9896312c222b44538e809e930e041c187cf051234d406888af1152212c45a8b0d061e1fcc396876b1e923aca7a5c03511313d260ab813b035d3b7676e80149cfb0cdc3e78289116a2c341858e0b169a39f27a3c6e30ed93b764e689cf066e1f3c14482d50f6e250449f8b2916ce229c5868c670fae3c241528e0b1a6a1ba436981571e8e0c2476e87f49e8f34d43e78e808d530c2435487f49e8b0a2419b852f054d3d0e2ae8a269e7b1ba479e4f418f9e319c7848f3f8b2616446f34f3d8da63a02452c8a512b53cb6153805f1e65005600a89889e5704bc2fc4bf7859e2fda19ac8250b5a150c2ff85f909b212d43dd84670a05005600a87cf05123cac7968f3d149e27ec1bd832f059a0cd279ec8250b720c042ce85f90fc61f9c0738f3b844e0db2796cf2d13a11f0e419812f05e617e42fe87c3096e118426b85029e7332fc29f85ab1e6f117479ac3e9083909663e78a731d520962799c5130b3214f2796c8330b7216745e987e70bea12e458c4f2b9e563cb2798c3f109ba111a796cf2d13993cbe2d987e69e5b26fc6fec2cd1bf93cae00a89cd13a23c847938da112c6243479389cb138e31e60b08c789e4f20cc5f24f2190662f5a78ac83315f93ba64198dfa9d9715844c74015802a2622764c8e709dd3af62e685c90079396e5498c85970a30a2463c55d1321005600a8f190f9e0a247744335918e3c5200ac015190a27344e88335139d393618187f49c97243c432452b92621db219ac7cf05aa1edc49f8b0d17ae0cd439287f50a56271a70aca030ace284a295c2d50f6e250448d8e3106062b5219ac2d50f6e2f5c4a087cf066a14ac2b38335138514ae1448b671216280c29589fe866b0b5419a4e0b8f9e0e04679c72f0fe92cce3888b32986710045494bbd8aba27fa5aac56714052d2e49f8afb961a36823f4c56d12f90cd62d68f2684cb157467942398b5a32fa00acc85002a3c6411c8a4f13f63b241bd8b551e2908e678c82650472338470542659e3209945268dfd13f1099678c87cf04ca37f43db8941127e242c5b38b0d1c461fdc3f98c290e421c9c39689f513e63b2c4f88e31065a0cd470a8de7177227b2132c7cf1e41005664287cf05120c0457d85b9002a099452987e914522a3e2ce8e4a8fd316e42ce8e2b1cb6286c283816117ce17e42fa812f09f6260458c82d300ce1fa41548a831152291c302886684cb09944e8483f887a24ca132c2d50f6e25045b3828912161f3c132883f169614ae0b08bb9055214ac45b86070c122a3a5a5c5b90b3a393241fc2d50f6e250448585b9107e0584718832d10a22f9c69e8c79142d21462d687e6907f2f5c1448b670b720c0475e8a1284cb16e42ae82d50f6e25045b3828906022f5c75e8a130b3a2d2a00ac5b90f9e293452782d51e56289c5de82d507421144144890b16ce388c6198a191e5a28cc0b082a90f6e019c2958065128e24fc41f884b10a2227c00a81b5036608bc1324f2d97ce23d2789c60b116d30ce2d68f131dea31c451983fb186628f2795c3011c563ca62ae8a1895f732144e68afb13a13c962ce85c10bf12bee57d89ce9bdf13bc01288ea951f0a247038e4505522a3c5384bb988061b947174afb8f9e0a2416a87b7128224fc4858b67161a1fdc3f98c290e421c9c3968def1386157457d89c702c20aa429580650f9e20fc7544afb97723ae451d8afb06ce23d26f7c3a10b5a37bc7928f279e4e2d2e5a58e309e4f37845184f25882e185433b8bdb1c1a05043354f2385aa2ef275cc6151d713c762b58a18990b1f3c1448c851e323ba67918f251e3a27e41bd8ee89e3b1edc4a5884d19c23c72792cf190f9e0a2452689f706f60cbc3db8941127e2d9c4538b0d054e0c2c1848b4d0fea376e07e8dda9e473c643e783011e4637f44fc87b7127e2c346d24dfd8f9e0dec78a8dfd0fed3c8e3e78a4d1e432d644fb4f1f8ac2283278dc48b0a05382e4588b67129623247054f1985aa0b344fc4239847233843e78f1b0e421c943938f191296) (q (ReplayFast.packedGroup 6 0x100c1fe8a869eef137c2c54f7582c6306a7b9c7010dfe00b27b8c07b05853dbe01480270e393db6349847887e70fcc26b844e94eb10b42178a749ed70da41b5802c9ed31f943f1864b01de2ed27b3c35b06ba335c01684bd0fc53d9666e85a30fce1f8c1ad835d1ec712f40164f61817e162a7afc56313093d762af89849eb70fa42274f598a0217fa7abc7210f293d56192821906552c263b68b090f6d3d4e08185f69ea308d409d81de9a732d24194824b1a713d3e0bc864a9e9b0d0416681611e3137f630087ad1bfa18ba7a4c6050e4a18bc7a2cc2f1e83242c4964f3f89463a7279ec7d70faa0d141a184a31bdd3c6648688ad1e2318c4782c7a7054924de2898f330b323b042c389370b1525766bb895d185d0cd62d687e30fce089c19a802d097217d42ff83c302130424098433581ce03ac19a4e4b9c9618ba712c7010dfe0b041628ca181d600b2488c61d1c49227e1a386ef0fad114e304828b116d0ffe3e386e30c061c9c22983ff0caa2e846508913122a129c4858b29125e2b943eb876d01b6083c01284cb11d6115c27743ff8e4e1f1c22987f30c061b8c1ff84d1113e24bc496890d165218bc3ea83dd1222235c2a484309223129c469852d0809227e3e3872708a61fcc26883ff0fea244408086030dc61db442f88e7113e18bc48789590faa304625184ee913f134425084ee88a71c9c30187c70dc6258c4b08965121a2454594893115ca18bc5bb8c110faa1f5c3b7820f0266129c11780db10aa216c44f888104c235bc0b243ff8e4e180c3e386e307fe1fcc4b18965121a24c4229862e87ff1c9c37183ff1de311543b643ff8e4e180c3e386e3125e24b4495890d16522c34572862f0faa1f5c3fa820f07fe036c4888eeb90aa39f2488c7270dc608ec1188b7712221dba76ec2e5172d3b663ac880c9d8f206c6ee4eb382160242758c61f1d2f18840074e7d89a239ee0808a729c63018414682a69b6314f429f80ef1675361e348801708e92a463058a9097c3190c32284c091531ebc6d8484788263bd20d9cbe1066e22a44e389cf17c206cc4238e7705aa0c043e9836f189a361a423cbe113860b54423833705aa0a2479648a99152273a0d9c1b31c62273a73bc567138138c65f0838107060b543e78e769c37167c38b4d8789da20d428083370f9e319c3eb858f0d9e17fc09780191cf522c62b48a0a91530b54718456f89563a720d9cbe1066e0dec3e781b31e3227e43db894116522d9c63387d71a6a3a5a0d9c4ed106a2f8419b83790ade06cc4e38e7d1c62273a0d9c4ed17c20cdc1bd83810ed2026416980191d62361c70d82d3066e1f3c14488af115222c442588b512b6252c63387d709561edc5058a350026058455286ef036606d4782889d113e224c42a80d11e220c3a70dc2d3128a28d42b68a029b0f361c70d858f12ae319a758ca1b1c62284a70dc2d3115a21244a287b71469361e28082d3106a0cdc3e785f50bfe16e40968e1b115e22a4458890f161a256c4a587f30fae1c8436787930f3219f413c87b7147e00b47638d870a2214546d34e1b85a635ea2b7c4ed106a2f841bc856f138639f44e787b712822d9c70d4e7d85960b541e9812f1301386e14483371e5915be276809900322f8419b87cf0ade22c44ad8c670fae163c3678e7b1c3613b404c801917c215bc458895b18ce163c3e783370fae1b3c73d894b05a639f473f85110a7a2cd67608b34979713e45e54e818aaa138c5c84e7f8ada158c5144e7d8f6e282a73dc8350a021a2423b85ff0f3a1e4c27281271c7b09cc01e456f89da026400c82d317c20cdc1448aeb054e055402f856f1e66386e50d8e078ada27fa2b7c83506f2140434484770ade38dc3ce87930c9609cc27286170ecd15be38b859f0add2f862768be113a137f61fd853897c32f646704b01883231d257cc59d0fc52ace5ec89f891d313fc2ff48e38b3a1c1c60247c38b3a1fb22b7c8350e2e04b42b7478b84f20f52356c04b00fd1aa613c87988c27140457c456f87aa1e2c2ff452b8b822a3a276c015131105762ae899282af2acc153413f9ba21fda09cc13504060782067c52b12b1018e09c8166806315844c94015802a3b7403189cd027e00c416682d309da26fa018c0cf066e1f3c144803102ae033c73e88a9019e3d1463340318f9e00c40198e7a819f0cdc3e7828902ba033c0abc95712a222b445a8b0d15d6381c184830b1c161fd40ab80fd1d6105763e78ef1169904fe03189cd027e05741698ce109db096c4b6445980ca001a0aec7f107020cdc3e7828917c205744ab895912a222b449888b5161a391457582a71c0e055c03284591e7a1db222cc38107061f3c2658ed882bb16e419b87cf18ce1f5c7a0858f0da616ec67088331e5620cc2fc8127138a271c4e58b630a32185c5f787b2827f2734031813f05a61fc42dc8337051225b44e1815d12ae256445689311e66166402f82ab035a1dc42758ce104b320cc2fa415d8b72319c2c78ce110663caa09fc063139a0cdc14489c302ba270c1c085b9066e1f3c1448c670fae3c242c786e90da63a740658d3501a222a445a830f04b216ec754889503c204fc2a3886684b720cc6ee4259938a32fc5708c81009601fc3e18ce083631f3c45c89630d5105764ab88ad1e59033e3e78b0080c70cdc3e78289139a018c3fb896312c2) (ReplayFast.packedGroup 6 0x75a882c01703a943b6128803ca0df3d344cb41b3854206ca00ac1a300293d263688f488903188c2404d978d4e365a7bac6dd1ee91d7e06f802c8ebb1d7401d875e8367068c0d94f81859a3e02276c2a109d93aae3e58eaa9a6f1bd469b4481890241ba7c7c2d51f1d35a61f78d689b970c046e54ce38f9e338a833c60520cd3b463e78ed0a00b0b348024e05859a3812580c70916013c263e58f089b67139c6d94c138c16304a859c7cb21d940ee3a4903a9b7318846dc505d8c4a4172807c74f201d3a361038e8c9bd718646f54e658492399283fc4dd216518f631e907ea02f050c80b4eb380a63aca5e6cbcd0079440e1a987e6a2030bb46b54cd1801205cc66850ff85361eca87ec8270f7543ee43e8584a1f3002403f50f78016032287ac7cb066e2dfa879c68f21d143c603d90ef85d20b12876c3370fad43ae0bc82e3058143a617a87c0a1cf052c0cd50e582961eca871c14302fd43860aa835905812db65b68470a1bf07d436350dd80f632fa86dc07b058d2c1e28c8b06a1b30d040b08f4d12ae40245e4c90f1791435e0048084a1ab0ba403d8d4c84630ea41d7823104c5434e17587bea1a3102429c50cf8c1204cc31850cd8e7635b411d90bea197242c31750c99bba2da403f50c7801601fa862c50710cd315662a87f4a1871a543e050c18416098a85fc6030cad42f60c28152a1771b643028aa50c620cb40aa82c0a1730b6c3db50b78dce29c285ac6f70fd5357e3928d5f185d42ce1f88448a1631bdc3f150af809e1eca856c0d5075142ae14a87b29ad310446b450a9868a429e2c987d8a14b02c4057804b0109428e33a87bca1430e740a4832a974b147c3d94aa98a422aa216cc173058d004e00982d91749427e4b187f2a13b1f2c19887d6a137020416350998992134c3b650978926161284ac25f075d0fd61fa8448a1270fd42275091841a0e9a3b5c6cf0ed61fac19683a6a11f031c194508d8db218c2845cab51bf92fd63718bf4a1130cb4156508787de1082842c0c70b15420e5948c6ea1030fbc20e507f87de407283ec39d06452ab602b8aac9d5f0a2c757507b8a2a3a0a83cc0b1015e012c04b50778d9e1e5a83ac07b0a7941ce31987a705513d6e23b8f5b08f141c601a888b031d41be37f840f0d8a13941fc506d866226f2835c27b0f29409633c9024a0d30d6468150678da21aba77eca6d1df9419612f89cb13a61c8c1bd8c9d20c7259c42683a6a0c303b45f1905f8016020282ec1f50d95415616282c101d6415282dc295058241661aa83570059415e14b861b058a0b04325864d01d612f482ac2270059414e0f9832304a61b1a679c23119e52c563418b14a0a31f543ec86e9067629c2827c2eb05da0062826c61b0c9d412e30b861d138e0ffc4e450498ea61d5c4e483ff13a5411e25f80ef0059411606e80c8a08741042d98a9f120a0d6c3f250418fce1f8c1ae8904a07f2a0c1b587e6a07b14042fa503b8cfe40e60cb866aa06f0e3c40450358eb60e3440350338c32186c0075031905609ec3ce502f8b3232fa816c29720570a6400750298fea2d3407b823314e5409e14c861d052e003c14a88a909660fac1f886690ce2066c63f90258cfe1c7a811c501106a17fa493c025124e1bc2810c7b7156a2a4a7bbc5131eee2fca1f9c47907e611d2028c2c500a2334280fc0ef01c60c9a80ec4bd0839406e10f8280a03303840645017842e07da809c82d202540561b180e90fcd404e1b18c1e99b333643db4c9985c6326273dc4c91cf5404640987e6a01f187433841af8b7a0dfc3fd415f90261f8a0acc60302be05645f281ae82b32b9447b8158835f383c53981af041a21525f2c18b1cba195a543c82d17c9057e0af815982b22a1a806c15b05160aa2805c61d0ea63e6a804c7d70f3e18c23bcc7790bf5401e19e81630559401619782891625400e2dd8b86a0031cc464e4fff89f21e4a7fec37f11353fee2c28ff989ce1b1207cc7550bb2203207bc0f701f21fda7fbc80d0ef620227fac8250f753fce12f834119c93fc64a987b69fdf04bc1e74fed8f961f5a7f5c28d116d3fa63e487d89fcf04044604fe58b1e32b27f1c1270bed3f7e11d8fde9fc304f409982a49fbf08bc1d34fdd86b20b1a789c7c91e25381619e8e049fb70e441914fd9867a0a9410483a69faf19fc3354fd590fe059a7e9c4d10ca93f46129839c9f9f07cc1c8832a9f9b0d041d34e43867e390a7e5c7251939165e42088f90b2d3e667cc87f69f931a5417b4fc7904a1f9a7e2c4dd0ab13f0e41886930f892dfe5bf87d69f83066c3384fbf8dda38bc25387d49e0f0d1c7834fbd8b463eee28985409f7316443ea4fb7858a0ec61d882c69f6b0f7c23e4fb39042201245ec3bb0bf10d2e42088bd06953ec62ed85849f5f0e3c41085d18ba220227d6c76d08aa19527d5c34d06453ea64168c1e9f4f204c4024fa582b639a27d1c19704de09527d0c38b10423e7e2e288089f3b058c19e82a49f3707cc3634f99969a210a63ec7cf18f93e5e29882a89f2b1f1c5fc4f93825e0f5a7c8c12f07b13e3e0b08c2198421eda47fc7f7169a218242cc85911fe15742df4f8d8c0e182441d4f8b85ea1efa7c4c25f035d3e1e3e3872719c93e160568125012d3e0e4198b689f03058412f8f1911960e9a7bfc66b0ce23df634084469ef70e2c40d88089ef3)))) (q (q (ReplayFast.packedGroup 6 0xe41fd8483092213541b88f770a263ccc18f87b30bee458c3af807b0c42051c11482572522268c8459293949e27ec5248a3705a24082845cd7d25261f244fa8a3121163192949d293121e37f44e3529392b229ec4df5291936e28fc5238a35149a294c4fc83410e461f2462d528f89060a6c006928d0b0e0c7c18a80bf0fd620dc34686990f66051c8f8528d8a26108434691c7106d4a2e2e381070bed4a261298acb0bee17d408387ff007a1d74248905ca50f12d420d528584163a72941c0bf01d60ca2940c6cf0fa936d6016848b1b6949fe14a86c70df234fc8add05922b549f60858053012d49ee014802b06e949e60588d27003949de41a914e961742fc58587b697071a245c152758aba170451650978a3e425a939c17905c60b22938c6b11236244a797c297053626ec19b89e891eb20b479788f4a4df062c39a865691d320d4474526d896a12ec2ff51158c164452935c3690e1e1f927eec2951fb949a62898f7710fa162a933d02d058d49962d185131cde1f8c37e8b3301c203ac7bb858b10fa1502931c40708e612b41fc51f3805a47b48f9513382d644ca930c2d1189a29f292fc2d11899497625d91eca4b714042fe525992da15944e252578d16465a92ac29110cd494e81687b2a4a31ebc162524f8c2a19a43388679033549360b68adca49705d41645249811a00f2923c9c31d4701ec75152458c2a19e4335524385b63822920c24f0335472630a91c8a47f1b4c7f9523d8c2a19dc8ba523b98f21b447a248a5866e42cc452830aa47314fc6bc807ea46f178c29c523584de07327ebc7451fad48ce24986c4a463110c007522f8ad6159c4b9522d86820ea2915c4430ce148a62e48502a44f140c2ff5225848a1e62565c4e7022a2b2a911ceb10ce148863a987510079487e43f8856a43b124c8bc521b84be339290cc4450079485e2c78e5ea42b458c2fe521383aa074c10e8280a42300b420c8538a41f00a4072920d8a0617da905ca03141a2a945035209843a09fa903d17f0a7948160b982c4a4072cac4485201858a0b0c49c8be123d947fe0bd90550c9d45be2e3916ea3fb1d0c8fdc2710f2d47e6177812f015547de0a5814503a147d614b800e81d30bc41e883d304ea03a401651f380ee0b0a8f8c03b005a12448f782830e2a08a28f7c78f0f0608a28f6c36106be00b28f4d1e90b0d47ae2898bf323d3161405f8eb5891600b2106c3410f8e232c4ab89631f9a0ea46b78bf9041a40a406a8eb4a3cf1eb436689071cc94796290800e96d70e9c5b582a4a02316b480851e392da0b744df41098bfe04242fa51e182da19328efc731191a302a8eec5af1a7d476e0b582c0a3b31f9c3f1870d1ed537c63358df10cd9475e0b9864e860b258c4b0891b0f560c1435851d5871e17428e9c01908e1201e0f8803c8b9f201440381150b9e0e3401e51cd8f6205bc1b482c69b7b19c43358677088d14d629a836906d636f229ac7b1058e473429a91d196661faa8e7c78d0bf147363d8807d058d472e1a8834f0059472633b8bcca38f1fac8e2c35d23870d6c0164dbd8f5a00b45998dbca3831eb456b86c7153a089c259871e9023204482051bf8582311c16350439052410a848c7ad0eb2203427186709db3173c76c4213842642428dec1e9064546ee3db8b0f18f946e616582c51b9946de3a091b58e8600f28d8d1b10c4646ce312800ea3631b14365824d0e8200f28d7c0710a7946b615282a90c66035c2548856a357058c5728213054946a633e8747087619ba8d3c16b001d469603d80e701d23dc43d8853ca11b181484641838446060a718c2cf1c61468e30f800ea3430894163519f8bb246762ed803ca337335c38d5199897a12fc2a0519782f23d3c32684bd20a946562ae8a2ca32717e42fe84b70a0546464178b5ea31f089c11282c8a31b1a0423747798eee1de28c5c4e1231314642c68b070b0a461e0719118a30b012c0484d43822a350a8c1c7af0cda360c8c0c251033545fe2d585af005945f62d0858aa2f7293c3e38a50a2f31b2c362824d03ed45de1b48a9e9a7b1b143648625049607da2d9c5b31a7940fe81f87e2a2eb105c74286490c9a35e425f9173844a00b2678c2f119e145c6006848f03f145be245802d0b3e02e42c3516d8d0619aa57ac68515e945ae0b68dbaa2d30a6c00751678eb6203288cc10b22311e262fc87890bed45960aa8228a2c7039409851618ce619aa8afc0db22bb083c74e515b817e0ca28acc7311365441634b9104a2af005c83c5155822a44aa8a9c83520d5454630586aea29f04bc2fe4edb9db63d428a6c74b1009452e34b879ca293005c2385147811e003a8a2c11100b9450e17a8d4ca283022400750458216014c822513f824e17e289ec3ff136944ee10a827ca27317a40968d3f0f3144de4d2913598fa2eac84e5133832a074a629c7c918a632ba898c4e316e144be538889303bd44b62158ba18e622e82895c5c3007944a64d29127a13a44965d58ed09b2b18146ca4f6d8d2614047e185f505e60bc400c8f6d08ee0fa45ef5123880244862158ba0a23f12c424a4d7b9af6262288ec2cd1311446e4f186e313b9446602980c8a21720248858804a22f180c31751159cf2312a2eec5dd22271d54402511184a61d82887c44f221b11d423b84b50841442e0888adaa21320644025107802e) (q (ReplayFast.packedGroup 6 0xc5455a87f712c621246e787b725170b2c1604ab594ae2ad4945508b8aba293451a899d148e3d244fc4c0da0ba0a6c1bc908b0b121614062831f0f5a146401e8b7104a60e1c1c881531b72055497b86990d26274c65d89c70c664bf44848a49181a290297ec63312122c3497e92fb132d4bf61ff900114894bee51e8a3b1e9227ca97bd29525ee1a5c962c8370be94a5694a92c4a5ef2e1465d93030c6624244878b0d15d2251c94587f725ee4c042a48a171826285297bc993217227ba945c9a1217227f2199c00d00124a2c3d6863908420dc401483330b094a2e18992fb08ce4bf432286910d1a1a2497b887d26224a2c01e53139b161f3c4f3531184a6092c36352f786f24bdc98885b9022a2b2c01e8b710d8a092c0a987b1052e162c07087eb0b8a4c3e98789d30fee258c4248dcf133a279400a89b6a623162405c803d16e2092c0a987b10b094bf618992fb08ba00341fd842106e24be401492f70056002401e80c904a6162436292fd0b1614646dc93110d3206147c18396a6234c443f587e3105220b434e816b19a94c460aa8379261a4c3e6c592c5a58a295a986ccbb170a4c24981530b906a1e62984c5b90c662424983cb0d0fee49d693a8a1e970b2e1452a5305997616e42e093030c6624244878b0d128e1fdc4d089fd21722952981ca13144228e4980c55d17094bfe484890f161a251c3fb87b714a94bf600480c90b8a162297dc00d083e106c30d8645005212bc97bd2f725f304540868588a5ef002401e8b710192092c2c587b102a54bd629e92f381be0322606cb0d20010e6e5168a43181a283a189c39b062600e40048f770192037c74352f185122e5296bc9b1135a26cc6ba89a8a1cb4394338439b862600ec01c92d709aa137c978839b0bea0f042fb52f18bea20841ca52ef932e277c4f98df913614bae7a192ed0aba276c4c98a2b1446289497589eea5db28fc4ce89e513f2291c52992eb8fa2097c39186d319c93d0e7a18a4ca5d302b405780e501094b9e3058656a5cb28642838a26a5c7285c3058a14a5c3276c96fc56312dd4b7650b91df14294b5e18985c325ad4b6e58c87eaa5b3276c28389d8a5af00e4006800925ab4ab42c452d388ba1542968ca571492477c52052ad819200a406e841b2523119c2fb4c2d8fd60edc3f14ab78bb21622189c29b2522144c55b9291062600346168693083a12bc95652cf921a245496692ca982b258c486891525964b345068a2b1492305452052cd99764b1a965ca31144228bc50192c98856304a963c6331b2e26cc0b08998985b170c6164d95948e28d46ca8a52a58b1f1c3e68a48a587188487f51f185ca3dc2616c31325223ddc18a87eb185a02fc18f8513001a0de41fd85850906124426a841d005a19f434b85f5106a47c40aa816f258332ec1dc8b851ba64b0c51b8a4925822902961ccbb0f6e250449f890b161a18cc957928e970b291c51a8a3f14a640045c28d96956b2ad46cc52c18c662e1480052b39ada4abe5188731145d30b600685d9185a135494dc81d0be94a462e1831325220034344841b096a4abc959929aa523170c006831306e2108425a929125671dec2fa528fa52a1fd21dcc3b914ad30b62ec874b25210ee652a89a11472368c7c789ba86270a6c1898513156e170c1dc4ba185d6476a1dfcd7d14a228f45228a33144e4af45d043b985364a3c18985131eee0c5405f831f001a00242c2848309ba10740168c8108d61a6429e8c2d007600e4114828307720efc67f907900fd0c4e94783130d1a170c9594f5f9ebe28b295fca0d1456158c4c152bd947a10ac5044f5f9ebe283a95dc19f02a50c4e9478313001a10841b8841f096a117434085c325694ae63e691de997732ec518860b145d4a563e387c914954a3e14d92950c36318c2e1928ea56f28ac50e855f13054a3e94a8313256611742338677251e4ad682e875d09d14ace95786450c360c4c14d800d08364a6c257905d0b121d7418f866302a54abe30d829b19ed4a56189800d252a3ddc95784830b02135420e928f8bea17dc1e0928ea56329144cd8a33149a26d43028f8ea55f4a54956c51325514aae5c2862ea52b170c189800d084212d494a85f50bee0f0441b52a98b861612953c2c1058e0ba404052a5949e295c5248e5b146d4a8e5098a1f142e396c50c52a18f8e1fda944ca21144e2a4c5124313853600ec00685d9252a0c4c944861b0d1a191433a868f0f66067c289815308360c7c2578588a513176494a831307160a6c9448f770a260c7c18a80bf0b0a1ecc24184e1028e4204402869923e14a2600685d9252a0c4c2108371083e12d4948868125114a568458483238d422e2c483150fd50c4e14d908b0c36318c84586450c36176414d803b06262dd49508691033e054c18f92950b114a86006841b096a4a24402529d935a26dc2b089a88627191430d85d907160a6c01d83790ffe1ecc28c929b08ce19dc34884150bee067c08c8153062607a401680e502560b1c94e89d1139e374c3db894b109a48b494fc9ed0ad625c294ec96b135a15944db529b8c8a186c14d800d083612bc25a858909d20c7c22592998cca054a845c5d921160c542c48f7706e1422e2ec908b16ea1a6c94bc4670be94a562708804a117176400687ff21164a462c285130842107c25a845d09d1422e1c585d90536) (ReplayFast.packedGroup 6 0x1bc7db4d81a6f64dcc1cf803b10fa0c4c551936b076219141bc86891b024e9416585c1260d4e9e5058a290ac62602983d33b260d4e9616483b90b154e8e31c86770ce20fa4223854f16c54e86551863926cd34ce9798d32a70f4e1c50f4e719ce226ea45ec3bd11794e7e25783eb08354e764ef872713c54e6e4f28a5509da26da9bdc3b1062618e4551937aa73347b4163536ba6d60e5a9cbc9e5136e0a24185539580ea01cc1b79393845200b29c8c9e714ae13b44dc538f93b613b44d6538d943a4e2e515855b14194e26503855b14494e1e507855b14594e1697982d113d92d662dc927525e627644f68b5913214c1e2dc93830f6e4c1c49f538394aa291c5058a29147e400421593819876304a9bfc9e10da6278a9beca4b0da629429bdc5c526cd4dae2e2936aa5bf4b7c4eb5379942227fc2b18974a6ef276c2b2896ea6eb27bc4f589f31aea27da9b9c03910fa4be29b7d33b26de375c3db8941127e21244538b0d0fea4db48ac9371041a279a9b8c289065e0c2a6ebca1b13ca291c5148a3f136e0a24283860b1bae40029b7d30d143d4db64fa900113e54dae1898aa30b0e1614086887d26d300ec1ca53678f66161c2c2805926c94cfe864853c87630ec499f831324d2031c18e800f07de318a9b2c3eb001d4d8e1dc8e28a6c328b4507856114a94d7e4b1935d921a245431792caa6b7144c9a28588a2b345644d85359946a291c5298a0b145228fc896c6d92259368e51c8a57145a283c6d1912114854d5e22e934aa6ab1c946675353a69a14f29a8d269269f0ee4799534d877249a29a5c3e9088d4d2652493478e6229029a2c3b90a7935f66be8a4513c628cc4fb932f21194d0e1a08f80a6830ba4161533f876249a4086933987723a1a7e0c6831f814cd618e87b287630ec498ac37106262a8c2c580c7063a4cf40074a6794ce273a97fca4b14a24bd45168a43141e24245748d74a5e71574845c5671401365694a92ff25ea1fdc4b188490f6e36521d8c31307620dc497c839f06e200f4400c5d9154616121d8c3b1185a20021dac3b50bfd20061b883131546162c1d8803712be2004340805b11cb40643f54801806e0dc41898aa30b160ec42c288010fa20ee44af85b9048a093c12992ab06f20fec97992a32116170465d930d0fee258c48692890aba28d452388e514994c36516855d14a9488e0709118a1170fec95187d106661a1491186710f5e421c3f58cd512720b2c84547d18fa21f3c3e689e08fa327a43e88a4aa1174bfc944908b152728e45258a9314a14bce4148798900320043f143b1806e0dc41898aa30b16257c2c285b906f20fec99c85c5267e0ec4340931487634cec01b895f08d616e4122824f25560de41fd85c124020ec434e930d02aa07321d8c03712be1a141fd92a51afa4cec127825306660ec43385201877a4cd21dcc04d25e50ec6955837106f20fec30087af0c3e421c007802b009a05fc1dc83b124010ee61dc87f712c62434424862f1b9e28d2911c55500a6488a99fc371154616142e28396a67b0fbc3d9533b9b5a279c3e88a48a673091412992ab0f324c2c99c533780a64cdc759533990020e5a99bd2f301614cd61dd85fea66728dc52488e5149d4cc66be87d6a65f29bc84e532d87fe2932995ca1d265315745155327940e159c50b52f59b32295a4afc41f0846002c4af52ab88ce12d42114d81848a094c8f683b7181b12d43cc4ba18aba285a5a0c02900560dca199c45d07d2107a189c31306664c8401e8c0d17424bd45a04ba18c36191497e4b41981a0c4c1999321007a0e4493483150fd6144c43e85850b7202fc14d8387048a092c129837907f62d0455c8ba119764a546c08695264e28dc52b8a49149e1fdc36892aaa64f35f48b287f712c625844868b290c5e1f5c992c9f1068226ba8b2ca39137629444fe8d9914de29f26c0d29513a2274c3fb89c712c624349664ba1957200346c0916517421a7c209802d258305bc11451658d261e6425a841c9b031ee46c04b41981a0ccc93483150fd6144c189887d0b0a16e405f9321007a0e441c3824504960de41fd9325170a2d0483a9315264e0fec2098697005a4594960532787f62e145a2c5c114bd2d0694a8b41168a295a5a0d1e326064bfc49f8b411b314c9660683330a264b0a5a2cb452605303618983332642303401e5323941a15845155321822a04345f9531f84be27c298ec12d00594c6e50793198ac228b2980cd7d260228da606cc0d25eb18949884c0d806e0ccc289800925ea49a2199c313001a0ccc606861b0c8a42f497e803d018a04542c4887d091607d420d86c70cee1a243b252fd8536093c97bc1ef02a542f61c8839300793036199829b062600341bc83fb08420dc420f8029005612d482e846b08ba303408a8acb007a2dc40f783911b724bdc34c8693262e2e3c97e90bca62f16e498ad2951976274c4e387f712c624343178d7d260329243688a4ea5ef045401e8391070e07bc5b885b920ba0a6c004837925ee2e3c04292fd02a605540c281c70d2e170404b80ad2546274c9809303260b28a42af8980a607478c3db53019976250449f890b161a18cc95787faa5fb1eb43f583150b154bde82e85b906f24a545c292f70d2e4a8c4e987f712c624342ae85c125114bde1bc905d170a4a542dc829b260a05540a987ad0b16))) (q (q (ReplayFast.packedGroup 6 0x14cc09f84bb27fa50042ce81150b1e0de4a0186a327d20e5c1cf82e323da09142f185e507b1500e08a85c30bc61784912803ca803170429953fda77a213c987841108160fa409f85330c8a18e425d86730cf24ff49fb8115072e0e7c8f6824b048a08a49ffc59f00594ff608a85d316e200f41298670a77b171429952bd8da64af2987c13f0b324c3a9bfd3fb26fe1f52987c533027e213c322863909762f8c77386910d1217142ce85b906f24c3c2b892528a6704fc299800b0a3e4ef29f5cdb3270e4e3c2ad89d709da26a29f3ca1727ce287a9f4d38327d24fac9c693fb98ce4fe64da8c6f13654fde9cd931b27d64e3c27689ab27eb156c4d453f38e4219c29f8ca1b14524fbe2ad8a0a9f6f3edc8f6808127db0b9416053eb93b2275c2ad89daa7d325445869387264e4bcc9f3d00114294f9607680ef058d14ce09f85990a654f0e01c93c2a7c731bc4f052d7a5ae26d29f0ca49141a28ac5208d75149d4f5e8f69272985b094c4024533909e191431c813f17c6117423386910d1214cc25d8397185a0eec98391ed0582013c8fa43bb87760ef42fe4c2d872e4c1c7db8c2d23e94ed60a9800e9b67276450f84ed135523c62b5855d12ed14ce2ce84bb1dce24cc2c7837907f6167c6d9805f276a14143d88521010223bc99d88f113a214cc4f2914f866227e2477c821229d14ce4e8933b11e20cb46678a65278e1edc4ab894118de23bc2998a18a76b4c241dc858d10fa138401d8fb3072923c69d187d912ae256c478884d0a66286450d8991248627b26d9c4bb1266167c016933b0b1e27449eb87b1139e46e49da832d058e27142ae8db2a7af4c244e893d7072a4f7e41085fd27bb04bc9edd3d9260b4c1450d53d9938a15942ae8974a7af4c2499d803b049609141c6887d04521634196836f019201649da82cb05894ed63ec93c712ad36ce4d1833713b130b614c8fb6909f213c09f93b50ae630b408a859909762f7c843800d1b6600f29dac13f0b324ed29eac1eb007a18946b153d39b22003a9e8c3370662269a9e7c05d001d4f363e5860317e94f2e6e98d7f13f14f264ee889113e14f1e42487b7139d213e09f8599109d4f168f682c2a44b094c91253c380760e7a9e0c557223216329dfc6010ce232ea9dec3eb06254eb602d80c8876b4c041da431386261632984c039021a21f42c652a1946a294c5fa8a4c909f04fc2ce813f0976108c5ef92ab06e20fec95093bd022a44ac2dc933b0b1e0de475086930d02274c65d9309149e4ccc4278a40a6134c0499d93aca5f7265c97d8a2e9d4316e41bc8ea1146e292452b8a53254a181433e86971482267c8ef8d95034e4c22750c24504a616e42c783790b82178c3cc930125461f54750930ca77b04fc9dac37117be002c189851f0b194eb61bc92b399764aca9d1ca1d1456157452952b38faa255c4a8890d161a4bd431792b2a543002c189851f0b8a16321dac90b16521f54999431381c60434064413f862604fc1da92a10c724c449d1841126424eb42898bf3063a2e629d1c13f254218e498883b506264ed408a84df27464ec6205800ea7474ed408a83b5027e4a8431c9311273e4ec298ad059058d4a8698a9321076a4ed495084df027e0c4c9d18409001d4eb626f800ea7473bfc56593aca5434ed42dc93152642144c1da813f06260de412983870722092c98893a3275a1ebc063848b1dfe0ca422e91af0a7a46140398af3005a0d6c950869313a2274c82589cca54327444e79303127e2c3495093bb945a4ee62b28984a76f2aa400753b5862604fc1da93b39552425c0075315a62a0ed29d8d3ad275f139c01e53ad8d8a1b243d6831f0b154e8e1298a6d001d0ed609f83b50c724c4418993a3275736cc9d4c11500794e8e09f83b50c724c441899097272a003c9d0c5211aca00f29cac10d001e14842c34dc9a73e372420d4d3d81ba17da1dac3b5062604fc69e9321073e0c4c09f8d3d264248062e28efd8a264d142c343b5862604fc69e93210a260fec129824b048a4c446168a6d1dfa180430e848b001e11ac23391af0a7a0ee403a807317e600b42dc85c524021a640c08229076a04244129394876b20cc1da5201a4024b6c1cb539393ca29544fc89b71da20a249bdceef12c54dce0ab87b7128224fc5b38b0d0fee1e8c3e7936b854e26920abc9e913761edc1448156a4030914127825306f20e5c98592010d3a07340aa936aa65b28d452a8a53265a28fa9b5d36b12c6274c98987f6a6d7243431989c69a7b0dc497c8c2d007a2a8c2c28db309ce421c0158d3c9b9300ac8bc4c2d84a6372469e43b19876400209fc3130762191409f8c2d26e644ac5548aa1210b2aa49b28584985b00ec1258245154621f45b4858b001e0c5405f840f2725137e01e84df16d31484842413fa6d630b49b99351027d06c680089df05120cdc0d890b2827f4dec9b583b10c8a0c4c09f86870d1e2da4983cd8113a52da69b9839f007621f455182e7274a0edc5b44d81934613b44de48a58512229264ccdcf273504fe9bd9373073e093c129803b26760ec41898379274216e464c93a30b8204fc3488a5f270504fe4e9813f1bad326618983b126d64dec9d09373073e00ec43e8aa3049e094c32293a31b023264233841523da48049d24c999546091412786450d460b8c64c93a5003647b4207800f0532) (ReplayFast.packedGroup 6 0x3614209945b0a7936161b88ec28d87189c8db8627187219f46c2845d08d604fc9e584130a7a514424894610c4a1b0ca21803d033a00b41368254a79727446c5842106e200a42c2858b28a21b142dc8c9722321804312855528b2515417c8c051b4a02b44b1896127961eaca1a92d8a8c7171c94b545b8b8e516aa30c6c7100e517c0f3803ca8bf4eb40165309a61200b2a28c58528a2162a61cceff0d421cf461c545d827e3fdaa2dc5870ebe0134984ce47001d36169848d84a8b310841b8802b1682162c0bf944f87720b1aa21c029084214f49d6c073001d36162e29430980b33044d1462787f64eb431385130a3214845ef8421083e4aac1b8846b0d2e3014014944b0b7236144e789d30fa2510c7c282cb289e02baa25c5891ea60322a1cc2e5015d189ea1c9317286e512ca29842106e2162c0148d9b0cfa189ca2bc0590f65515693a8a54a8a749a47149451821e0ee2a25d439262e50dc77f841d083e162c0148d9b009a38a2a1cd3ad07f650e42dc85c70b82512c2358697139e274c3e88f8528860b2c83c944f825e36944e88963289b2434a1d4d959b2a0b2c1648dd29b2b1f446ca87b7275e50cc4a0893f12162c346cb93470fe5512ea1c942b269e107aa24c9770ac225caa23c27326153e167c287b6a88b242ca1d534f8b8621f42e3934f0b15510e4e78f852883370c3db543f94ce268a7c2c941121650ec4e8493b816224ec7c2543d9472292c52b92f514de32baa1dc9c7139637046c95439a85650de2c2853306e150d65b38d7aa6b716242fb810326b550ce4ee837b13e150c677f841d09761612a16c9e706f627ea5c2c9e513f20dec5c253af93c20dec4fa53ad827e17147fb533582c226e298bc5a317bd4c2623385c5103a50ac2fa45338b0a3bf401c887c862300a49d64283a7921f646578cce827f04fc25d8533285a147c1f583ef275e4c24141864506214b5e5048a270ac625fa959d2b30e4e1c9451d52b3947a1cc45224d1fa5ae317c9fc4283827e1664299942d275e147c98483ef07d60a0c09f84bb07f6108c34986990d02147c99a93170b1e0de468f92b2a85f170c27452b3a52a4c0495989d09a3f347c1ad839d283a503c3d9531786f22a7c01680bf262e1632a16c13f09760a0c299942d0c7219147738513282950b609f942b8976166421054299976255c4ac890d123e18bc5188a33145e1f246ce540f852a503a750c6870d261072141c2831d421914299851f275e4c241f783eb027e12ec188c59f005a1ecc18e83110b1a44aca0ec24b048a08a299ac51f283a4cd2a13ca170ad625f2a12c6d313ed3a862998283275e04fc2cc8ea0a75f0fbc1f5851f0d964c44536831f0b1a04549d74ea1827e167429982830a3e4c2409f84bb08464aac1f783eb07f63a84a1252a1946a291c30292a0a84b147c99a542394262884a10c55d1469507e317890f12162564496876f149e32bc5224ea19d4250761c885d90079506e0f686caa66b4cd42c64ea1822a4a542e18ea100790a0e09f8599050531a651c8a5118d2295aa0cc68b0d2e1072a0bc39d26130454984541595361ecaa09c6390f654b364a0890b259950467598556a81f0a6c0c0540d948e282c51f8a4d1452294c6378c5f1ae950262ea931515b620126a8c5d90eaa35429d5d30125261edc3e48941219628c298ac5d512650e2e14a9314850704fc29984bb0b1e0de45ef8be30c721914235845d08ce19dc34886890506167c2ce802d280e1d741c587b10a3214842bc85770ae213a4a0489cf001e4eac97e940b871200f2a04c02d20b23fcc1945407a62207b436386cb214b12443b2438b8b3a167c2c78379252a42ac4e789d11b9e0e2c4a0893f16522c343ea93e726fa1fdc2dc83bb280a04bc85254058ad625b2a01c84f14a54eae6e987b7128224fc5948b0d27ce157451689ef135a3e545154803822200f23ffc9cb0da627321c5c84f1b9e250449f8b29161a4fe43ea8bf926da4df218dca9f06b639ba141c13f17be2f8c344869108ce117423586450c7214cc401839107160a0c1c984bb0b8a167c016831b0f6614842bb809727560be497481310bfa1ffc9eac4e900794eae82c82291fe707a4007484f948e267451f8a4d13f226dc3e486d30e463fca18dc31b062208a2401c5d5277914ce09f84bb109e18e4322853326224eac9ea8802a75700349d58312900714cc4278639027e12ec40185770d962a8c0f593fe900704fc2cc813f100614cc427863926222f8c22e86770d221a249e3839f0222155c9f494019b664e6c9f5c55d271f4e3c51653c78ae61b142738764900714cc42786390c8a04fc25d880306264f1c9eac5991dcd200e2b988030d894f1e299884f0c7204fc25d858f27aa0c4c2cf85990b3a00b45f1846b0d224f1c29085770d9607ac00753c7a7d24fac0888107071e0be405793cb13a24f1c4ab940111e2276463389aaa803279463389b6a7d74c449f587b2a7fb0b04164829901014fae64b8b3700790c4e28f8312a7d31ecc6c8902aa7ab14cc4278639262204fc28c87b306264ef48bf8553022201549ea800e8627002c2498312a77b2f8c987c45d126514ce4278645027e12ec2998115261e102c20893bd27d21a1c34785c10b86167c01e802d0496091411493eb23da0e5a771c9a113763b8c4c253e9a77a213c98784110816)) (q (ReplayFast.packedGroup 6 0x14848f2949d0922170c96a549d900e5212a4ccfb100b61a444e888370c724a5c2dc85c70b8652643d9902d193224fc586948ca93315f43134ff989223fe2a48c9bb05a227f2729ce5313ed3bcea10858101e200b40f3826904510dce7d8805b0c720dcca4886770cf23554a4c8513083247b42818c99127e2c34a4e8bf30b723bcc29e549f843e0dd2a4ecd5501c20dd410c86c70ea6520c01e549988364c1425a9482a9233ec402d8639292252646344ef381d60dd410c86c70e423bcc4e9549ba8ee3a644dd54998a26521c22492232929525e027853ca92b297c4e754939a6a3a72634d39f0836372436286cb284200a40048c6900721d92a48c3731f62016c22e84170d2210548f6939b1b66488c9f5548f81c2325a911c5c1244552366c58da513a5522e016807d240d0dce1b78b4100b618e41b9841b205a318a1b9cfb1106e0dca911c5190b0e488c2ab437380b6119c1b78639252e17fc073837304321b2c2be93e8a8df521c2e3946f0b0d52262e08932a90f124495454858d8e43b49da54838b8e3f8aa3fc30901f602d2a2ec01b05f60732900c80d237216227d8d2010bb63ec428985190a42517423385f7024a4f6aa2fc9f3212a265a0f0c30f061608dc0f0545d88364e7c01484b528b1510e3cf8b9aa7271f2ca2152918856196a7d8d2010bb6161c7d884af00b64e4c08180392522105c9065291a5224e7a9c9c5db28b948069009392a7770d044ea539da8be14f29c9c05b0c8a18e409f85c5272614844069373255a1624270803ca727171402d86390b0a161c9cf84670bee037464b87b2a6e71ec46dd8aa2a6d702f4007531f825202a2982d39f0c4f508401e4157a43e059202dc05b262e055c290851325560dc4210802928b2189a8d7d31f1329189e0ab8513084200ac01483710a421eb402d93170c4e1b143658c6922f1189e02d81570a260dc498b8521084200a406485890b72146431383fb0b8a520c9514311807a36e4007415780b64c5c0ab8ec31dfe119c2e38f530b0d055e02d93170c4e0c44a3f93050fd63bf4543832d0b72170c799805f28a203ac2458eff005a3dac235821f04464eec34e9393288e30140ab89e514aa26dc6e58a6726f5055e00791af23c64dac9b9815719c24e729c9c72121da0734165939326d7055c3db8b6512821e8c3e78b6726d54eee02d9317260a0c4477e8f3328a2122c2e19484a60b0c44a3f805b262e108420f8371005211ac2c2858b28a244642dc85c10fc62a1c2f580a9260a4eec49f9302a7772c349bb8dcb277551e6025800e8623016c98b94370b8621f42c5945128a61084a3c8310a90723c498654798842107c014802b08d61a1464b80c9223200243f187eb105a17ac1b680a905fe24e2478c9c71396396c4e6405b80b623c43d685130a422f7c21092ab06e200a401586c50d9645e463494598b8e512a8bec2e3058931a6064880709ce1622478d42b11e2171ca18858708ce3d4a478c62700b651fca15813f07f6520c2dc85c30b8245f434d869d265a11ac23394790c4a003c478853d235e01d463487b7290226b42b2896a91e316e41fd842106e200a42c59451223231a43db9275059602b44788a1328b22872a3cc03d28560feca108371007a5084245932d0a7a517c3908251048e51e43db82cb039a521c0168169215f42bc007548781ca03ac2ff83cf106d517ea10848b288e1b1c0f3945ea8431b1412686caa2fb016ca4185c30c4e50aca10917d0d4a104ca42c03d0c3a1d4ca2386c703ce517c29e5483a856161477e8370a9030b5c4b6547fa8561714a1885850b0e119c1b885f702063bf2634c94128f2242c634947d93921c9c4e6547ba87e1edaa3cc941127e242c5868c691de74c4c3f94c6994723bcc6345477a6262d92a3ac1e7001e51ce0c98152a8e3511c007546f806e1d94361546d806e1d92a35c9e318ce26d2061c0c3001d4f364f28a3514a628fc9e68a4ca8d31b8c859517d8d0a355430e94211dfe1074a1886c522fa1d4c087803ca84318746aa8bdf08420dc401586cb1d86201c8bc405b8c4e0fec99d930100b6144c28c852117be108420f92ab06e20ccc01494690d0a32eca2585b90b8a5082a34c5210a32144c99d869d289616e42e285c70b8600f49518aa31b724c3439087f312c624344e7855d2511519e53790b28d7f20348dc858480b71afca15853300b551960ba82c0a8c71704640546187fe2732a2dc3ff13ed016e210841f06e200a434285850b16016c6cd5421a5464c3495987f312c62434944862f2841516650c83ff14291afe35f942b0a654d3e14b8ab88a674d3c29951b989c221f235fc3fb17be10841b88029005616142c594511d86366c64b800902fe273c8dc8f848c4f189c35f9317263b20a485846bf8c4e1afc3d6851317be108420f837100561b143658d8d22f21d04a3188068d7f50ac35f931d1d863bfc9e5c12720454c769e5931ca8870cdc187531d8c4e46dc3138c3908ce1afca218413106a408c354931ca88f189440386c6a88710841b8802b0d8a1b24312944703ed1afea1586bea86b18940f586ca8d7f1afc9e5d4190d2e12bc20f9309a8a214f26c2cec309161b0c623c5c717e51b0e05c80c326111afe3138c3908d61b0c6c28ec306e21afc29e8c470b8e161c06f804d2232040c05793e900fd361636186271872) (ReplayFast.packedGroup 6 0x37e202dc04700b640bc34494b2a97b302c5235125a24a2242a5dcd8b0fb140be81789cea3eb22445d58c7ca05f40bc023805b23ea52ce2cc8be2a3eb12ec2c7864508ba105c348948923e94f666c587d927a227a44d28f9513a947d6995936327d6480c78b91ed29664f6403782e523ea0b02a59d1ed29630b24a41c2e527b5480e90193bca7d746544ec53bd8f6e0b6c02a536f8aba27ba9b1d3eb1b654c1698a8cf909ca1122977d3d127762692911d33b1de64f82817c0470b3217149de89cf0b32372a7d8c9571ba62d4a779c7d90faa333c36989e3112227da6e5c9c31b9315744e24c6992ae21245acc7b700aa231e16d89be90731f2c4de4373859602ba02ac8c71325011e02d88390cf219cc7d8804700aa1f8c3f58373065a20b45ac84191ed6274c47989ce96b319e49cf841b005212d44e794af0fa231a45ac858498d31f4429094af16b2512a41ccfb1008e016c02a87e30fd60dcc41c8a55105a520ca57887d273e00e481748399f62011c02d80550fd60dcc41c851324d2514c2c2887d00724d8a41cd39f295e297a023c9cf008e016c33c86731f6201543f583730c721fac19687e3105a20e420c8f6b13a623ce6e993390f6e252c42689bd09da269c4c3837b248520e66aa939f083637249828029096a0024a2c454d927e2c34101cce31379011e02d8fb100aa1fac1b9832d0c723bcc0d1868b18d2144c20c8ffb1ed62c6422492231b9627945058a3f14aa29344db89f914521f3c393828906f610ac63e896312c222b44798915114e2e6c9cb83090f4a02cc2c385b90a9a38a4023805f0556080c41c4dcb8a261fac7fd844924464c6c6e592ad93ae15844ed4dcb8a261fac58c946f1ed650fc3db87b3127e523c58685870b72372a93dc7cf1da2394c3f94ef38fc61fac1b986450c721a8c3bd8d8d0d8e4e7c10c8dbf01d638a21b9c45d082e19dc34884150d123dac58c92232736374c6d987b7129621341b993391de61c9c9ce92ee9de7374c3db893f161a3bcc8cac55d13b53bce2768c7d134d0dce8ca8db280ab016c1b98ef300aa1a2493d902f292949ee02d80550d1252c41b9805b00aa19cc3458fb10d12273c20d84b5273e3bcc09f92ad24f652cc99d89d3139e26f46e68b5919c21624059936ea55b3ec41b9805b00aa1a2434589d3083612d4779813f255a20d42fa85b90b8600f4139930b0e4251dc1658f931b854ab620d939f2676191431c8b4116b24d9c2c48521255952e6a418a54a96f16e42fc5449a89239fc2b28a00875f03541d74f538b123d4c06454b3906a17d42dc85c3270e52cc4f2899d270652d60d989b6a96720d401e827326160f4439082cb28ed4a163fb9285275d4d4e5ac9482a50b1cc49ce40559de60dcc7d8805b250a14649a98054a69b138c224502fa69a40ba02ad28500aa52c69cf94af8a3217042c253a58da61dba9b3d3a505961edc49f8b0d1b4a16e42c49367289d4fb641b85c10be94a169a89284a6cf0a5c9b3528580aa4fc402a933b270e4fb42dc8da112c22594594893125e64c9c50e928514314fb602a939f0b124ab47a9c5210b09015602a8f5325d71464233845d0b8217dc2ab812d2232161a7a9c055106e170494b40558d22274c20a86451ea636048f692eb012e025402a93eca5d7105c34889d31b0211ac9ed92dd825e50e27a9c677082e1a4420a846708d6191431c8837139e4a5c2ff94551ea636041658dc3025600b496e80ad058a0a6404b52dda8aa4cec2dc89cf1ea6370c6c085c300de00f400791f503c629940a9832d030e4bac96e54ad94aa52ae50f8567141d52a69598b649ea716e4a2a92b328ee3d4c526549b96ca52661688f179e2e27ba99cc9e309da26d2942c6d31a5a31bc392876f0eda036c2519284a5db278427689b2a29f014c0074f53a5da27948a78a529de70dcc02d803910fa3bcc34493391ea5520e4f2948327053d4e01c887d083612d47a94b218a322c827a9c5c71ea61622a41c37b13f14e764ef837b13e53bce1b9803910fa3ec477993398a263b0a96ac9e914ae27f49be909c9de700e443e8ef32672106a731ce63143d3bce23394831de546d6a3e87f29de7119c01c887d25a90dce9ce805b0c723bcc8da8372a73b016c7798419292e0dca8dac5131ff646d49ce54978b8e2fcc36181030ef651763be85fa9de7016c1b986890c724e7c20d8dc90d8a1b2c6c684b50e823cbc40343739f62016c31c8ef30cee3554a2e83731aaa144c64c939da73a00f264cc75300790dce02d86390c8a3ec41b98ef30cf2355433b945d0832140c64c8d550a06520aa46c4ed13453266a4b8c99272224fc58692c50b725232a4bd02d237d51769cf841b260a4ce625a948325ab20dc797c5c70b12040c2fd4ef39f620dcc02d86450c7204fc96a86a318d21064289945d29324ce45f987b3292e144c2e087b30b723fec9e9829f288e00f4390824703ce00b40968ef3079e017c03c82cb274e0a1ca3b949b1e5e295aa53c33713455176a4c8513290e1ecc81694970a260a7c01e814f0296511c123822928ba529601694a180f2481aa4cc51328dd3fee2488ffa83cf079ca2bc26b04514b56a4c805b082e1a442338fb10c72520c96a94570b821ecca5094a385325002a50d1f52801515e02d84170c72161ca2b92aca5ab5264233948300b6105c32286390f62))))) (q (q (q (ReplayFast.packedGroup 6 0x11c82e94e5077e106c25a802b0052146422587b1027e1a8c68785c3285e17d495a872110420ddc94e832303b24a345298a0b145228fc5268a470f92182c6ba86d324e14afe48d86b0a51b4a349c287b6a51b25044a38b291236245c9f0944d0f924afc305928d0d621b4c51352bf8f9227cc51e92bd868234b2946c7c90c16195495e86b0a12b144c560841b096a1464225939f0c8a1484023904302be539435194cf0eba50bc7f9c00f1a1f1ec43d694e29583144c0238415238e14840078689082a1a4423387b10c8a18e41df8047027e343c7f985c30b8e15fc560803c9fe7119c3d88047027e17dc2fa928d079604b498b4d0f8a321ec42e285f71012203408c88210e42343c82e8589017e00b40f4832302a60cb40c393a3109e374c3db8941128e252c5948917109a3fcc3e48d2d25ce28f27f9ca4513ea42544cc4d0f8f6246e42c18b4183ea0caa1dfc047027e0a545a083bf097614dc8bf90591a1e0e2a1dfc0471682144c14a8f3300ea0efc55c800e877f2d049828f3300ea01f409f805b0a2641d402394fd07f63fcc77f841d28623b0ca5784b50b86003c00d8b8f052a417401e929503de0c8c196834d057e0aec084882f0f661a7c95f9301029a07341df825725fe4acc67254fd852a504aa7cc295069a47c2a76c7210d89535620c838aa62f46f401653059682144c29e8075008e04fc982931729da19f477f94311d865352a76c13f008e2d0498b85130a7a4c1403a94ed1dfe1a94a188ec30b86003c14a862102d6065497b53178a2614f4982807520ea4c5ca768eff0d42006ca188ec30b86003c14a816b007a07bc0c9827106460aec0e654ed8a2614f403a807d1fe70a547f95317a60a01d403e82950d363fce2098ff2a60b01d403e829508323fce82c802d1fe60c8a5a0c047027e2d0425d8bdf17c641645a480c7262d2d06023813f16820fec9828421083e4aac199802b29da1a4c34c868129f153ee3918c2ea40303142ed9200a9f32da45c7829500b65394007905d19764a543ae942f007a07bc191832d069a536c14292b325f609540c3865713a2244c5949330a9ef188401c8037018a1d8c19594f5829219c2a6ac5c3001e0a5431094d4a9e72da4a6754f19b2e29bc55254cd946a26544f892af299953be01e92f71b76090c3cc54ed808e04fc5a094af29d7372c4e754e9a19a226a55acab514a9539e2dc88f0a9cb03142e38588a9c74bdc0c9803ca9c32854a6fc55d14455376509855d14414c16023813f16822da414a86390c8a4c1434386750d1a3b9c01484b529ba3e7a8cec31903de480455b919ca9bb0cb45b48b8f052a016ca6794dd29be162aa6ed4af0896016c3ae942f065a0a54a7085c729ba061c97b8aa2a9c30cb402d8b69052a1624a6fc31929ba061c9da54dda52a272c4e489cd13a22a4462f8d2ca9b74a5452b8a4314a226844fe8a4b26fa1c8c90d53058c8a011c09f8b4116d22e3c14a93050cee106c01484b521363b649f654d98e4a27329abc5190c8a18e49ab94d6a7db191471b88370c72011c5b493ed0bea3cbc2e1935729ae1eca97bd2f70079535e188937300793b662e28ed90b12459ca69c0c500794c16023813f16824c1434494d2a9ab00f40f7832b0afe1ecaa69d4af2929534650285611445533616d8b64a1370a541a68edd21354a6e2e2929aa60b011c5c786450c7204fc5a08b69052a4c5c351841b197200a425a92a7065a4c14a6654cfa0ba003aa66c83727da17d42dc85c3270e532c95992950fe6258c4b0891516524f84a608d2d2899532e36294210ec94c16023813f16822da498b93052929532652994c5943a530e2b38a0ca98328245268561144d51369938a46a62f191414a841520b20e2c1918b491fe61d7a5a0c295095e0dc482c864506462d241c580c70ebe07a49b24047808e053c5a09317247d512e1ff89dca6a313b44d74b41808e2d04799814f2856144c9a8869328954d465a08f33029e50ac289935128973bfca285351808e530434c930716823ccc03a8513029e50ac9e994c696832d04023814f083e1a6434994c1260d4b7ea2689569683011c0a7841f0d021a643498421005600a41b892ab17be530409f8f8316824b7ca61814702fd4b7e5ef8371084200ac0148b41050a530c0bf814302820024365945928961d742e182550079053e023814f25be209493252df829e011c3468be3247f20943f1414fa98a1664a6284190a26011c346868f0cea1a1c31c94c126a2053c29985131ff61124a3185131ff6140c41985ff025e4b7a0a7d351298a1064023868d0d1e19d434386450c7253040a7933b13a2274ca46923ea98f144ca28926910fa00e41dc523f9316277c4f489e3134a27544f08727247d053e2898ffb0892518c2898ffb06de14f4631804f053e053c3638765048e08a4016807925bf4e3c4e9948d25bd4d46a628513008e19d434386392982531c62c85131d864d4262cd4211ff63162a63c639298a531c43e803926a1531e2898aab27a5531602386450c725304773868d273e2f8c32294c71f065312a63c0291682530ca62c6870d1e4c1aa61cc971f3e0b1c2909450a613144c98454c1827e016c02354bf945e265c4f98929136140be4f589ef0ac625c27cfc2c705820bb40404c978f62162c7618c9680b720647cf4047808e167402d4df9909a) (q (ReplayFast.packedGroup 6 0x9647fd833302a204fc023950b1a1d0546a7f813f008e0534687951102a209643605511a0ba16045a046c18d8236169c28c9b8f5e160464d46c1a90a0dc4a42858115320cac0f986c1001e361426f54ff829a011c09f94ff1a0b0a6c682550f818e003aa7fcd0f029a0964023813f29fd5436a4284af283352142c08b4115320cac0f681f3005a03ac007941909bd542e2e28cb5a996160454d832482a3191431c8d0f029a0964023813f196a0544a7f829b03ea345c0a954ffa362535e2c08a99064946c65b48ec3236132d631c8d0f029a0964023813f02a21a24a4284af0b024e7c5a08a99290a160419581ed196a00b2a42c58b06321b2a0a8c6450c72343c0a6833304b2011c09f8ffb02a2532c2c0933516830a6c5a05419822601720a8c5db2832003c14d8150a833176c14e80c71f9e137a687c14d04b2011c09f85850b0e47a424881ed1a1e46ce54d83229a1f07b40628aa91576088c8d9948482a3371c6dd803c829b0534023904304b2011ca858e2d1d86535c14d813f2a1205340a89419096a00aca7f86971a1e0efc02382592a1638b42c580bf0b720ccc09f83fb065a0ddc13d9293295e538c94a9505906a4c2c3908b6505960f5c0979448a9c728e452594f114ad0546a7f83bf008e0964a858e2d1d860ccca6b829b027e538c1918d17120205442e192f6a99b5334a828a4729e2294aa71c3fb065a538aa85c333008e535c14d94ff04b204fc1fd94f703d20c8c196835b29c554167858941121632eca6692c7240218caa71c9c713a253c44e5414d866653fc687804729ae09641df813f029a38b476195050fd6011c12c813f077e0ccca7f94d71a1e0534716858b017e1a6c761950506b600b4209831908d61d7434e80090b86170401e819324fa09540e594e2aa0b16e414d83fb252a4a94a829331065a5426191950783de44aaa82c95712a224345868d9927574acc3f9414d853653dc0f48323065a0d6c10f834f265a1a740b4869b08d632ec1fd87b3029a073416589531345343e12c813f1a1d4a4e5238a5329e228d24a9d30125261edc9d58952aa0715ac4c25501944a158450354ff808e096431c90ff29ad53de2c28587095e02fc0165271a87e1edc4a0894710922ca448b92712566272497389caa4e34a5452189bb1496295c93892e6a9df374c5b254e3a5d24f6aa6bc259008e4214a26ce2d27094d5e3e68b648667011c09f83331aaa402c9ab829b03ea511601e93ed818a0caa61cc67d0cfe30e29c2cb69001d4d5e19980470c3a096499ac00f053a1eca98bc5c700794c1654c8b9886670964023833324d2031c961800e9a2b30a43928d14a56b138c273867086670ccc12c8047077e108420f837100561a145b48ec30b0a061400785c323cb0a6c31092f7212b066401e433384b2011c31c833324d2031c1404ed983d2054a687c5c50d7d0cce33b804704b218e49cf8b69050345a43d94259808e144c290825906e2533c140923f1db2148412c851305022b0420f8693001e1d74210802b077e1a640c2802906660dc495587b1008e04fca72942f1a1e00f41bb81ef10660cac2bf92969db30a0409f805a84b3144c1408521008e1a349cf94cf050248fc3d682810a26191477384b5005600a428c8ac10d1a112c9cf8687008e0efc09f91e500b61d7412c4d0f8f621eb41928d170afe4ad497b42598f621eb4a72942f007a4bdc0f78d1706560ddc2bf825898d71f243698c6b1a592b0633a8681083d0a0602382812086011c2898ac106e21484a678ed915821a74023851306660dc49558521077e04fc00790950eba5394a178d0f007a34640e1928d837a095284ac15f050304fc0238ac10502144c210802b077e107c34b818500520ccc1b892ab23ca539484a5201a66a267a84ac7b10f5a4a32140ced90a262b0420f846b06660dc49558521077e011c09f869d0502003ca67875d29ca50bc01e8d0f03de064c0e182548503144c1b88521299e144c210802b00520fec90091e5212a343c01d85d910120a045298a35136e291c41094f1068227e2140c82106ee0a0468b81cd05961edc4d18941288a4a4a84ac7b11a320c8c2e28377104217d276cc51315821084015833306e24aac20f8047077e1a140c28ed9212a1faa97fcd552533402c01e5095a9ca14843d6800f29ae170c84a4ed99582144c210802b077e107c34281850cfa0ccc1b892ab0a42011c09f8ed9299e14843d887ad001e53dca6b85190a26170c2fb85f527ba20da76ccac10a260dc4023813f1db118464a089471652246c4988610a4e349c452892bd13f949c639287f1041a27da8cec8350be942465ce89c0958314840078ac1233a144c33b841b096a4e7c32285210a321ec4023813f20ba4244a7293ed26ae170c9ee85f68c2334b463786d301b61dbc35886b3041618444295095a12a1ec43d6858909d20c6494c50958f621eb433184e702a60c642c450918f621eb490090951a2e424497b519d8a42003c02387eb0a2619dc20d84b5273e191429087b10f5a53949ab85c30b120c640a986650cc650ba84ac7b10f5a467419581530afe198c4064ac18c8a14845609095001e011c289939f29ca106c25a802b0052146422587b10f5a0efc09f9271251b4a341bb88350bea170ca77528da9ca1ec43d683251a2e15fc97b85f50ef650ba938c513273e) (ReplayFast.packedGroup 6 0x36545c251bd827e05340de851f07d60fbc0a8858b0016366c0e080290a66108a896c9e914ae538c19889fc9f0b20d42e18e3d07a9342e7c289ce8383003400583eb0a3e162c6cd802703f603740148ec320320fbc322840b0822342c0e08679225a52b4a57933b1d8650049b389cea25b5144a5794b1280144ae6d0927d12c64c7c424944083831d7435185c3007a140c0e088370bfd070613783cf03820952685c4110816003400583eb0a3e162c6cd802703f6037476190190ce61a2c2e1803d1a1652bc99d9353270d3fee94287f29a171a2c339827307aa1dec642c19d04a906f60de814d07de0fac28f858b237a1faa606c9ab02c2264257dca47146a29343688c84956b1fac20691c28f1f273ca1f9327263609f63e68b650e6227220dec5c5029a0fac1f781510a3e162c05f8ec30b720fec0de827d16964c0457d92a3181a1e3c20389d3190a52bc979478f87f62d2c2e1803d027e00b421181e50d0a2ad43c78295193741641914c0d87de147c8de83fb017e2d2c57d85c3007a16e49519301027e3034016840728aa17049798c84981b30340f284d9281e0c8a57dcb4b081a0fec2dc92a526024a5464d832d20b2472c3eb916515f6254264dc0bf081a00b45a584090d4a0fec9809295027e30344e985b9193632165238a35149a32146c94c9b8b72170c01e819703ca09a412a83230e422d9414a943e981b09d42e1803d09b2071c68583d09697147c208867929fa51543c7c9cf0b722d2c6e74627869e13660f2945684fb06f40a683eb07de05442dc83fb04fa32ec980929509b2258c9d589d289b3243431789c684fb05341f583ef02a206f43ae851f0b1602fc761813f0816103c35185c3005a00f413486271d4106f60a683eb07de054428f8ec30b1606f413e83eb0a3e162c18b933c84fb09f433f867d0ce61e3c3bd80bf07de0fa4006813f09b20a54191912b005607e435fc2490ce1136626c840d003a20d42e085eb05f241e49ed44d9801a060401686bf045109f63c7877b017e16e409f83fb04fa0cb418b831909b24a4c6069059080e10342e185c1007a4c9c12a92d1030e53c464d4c0d87f60cb4a718c0d2396101c2068ffa981b16e460644d98a3e504a13ec13f07f6136413e8295064644b452a92f5121e251c3db9275059610341608217005944b614a832303b2136465d929507f644b45298a47147e28d46cb86d90e62242448c86b0a25b0a5419184d907f644ac203840d0b824c9c96892f3143a28444ff912d14294b465018561144144ae35f802c84fb13643c7877b027e0fec13e86970b8600f4750802d081a51547fdd2950b7220d42e09359264e3fec895928d0fe6526c4b189b9121a365a946d1590e6229041a089f2a25726bc957949a9ff73feca4d92af29e24d1a7fdc9af137253c44d94ea183ca4a34114427d89b200343508181080e09f235fc1e522551366322840f04fb170c016803d03ca47ba0dec14d07d60fbc0a8851f0b1602fc76183e9027e06f433f86bf052a3a8482c8355069a12d4968803d04fa1362750c3ef06463a84360c2410d813a860068ea103f11afe0de814d0a3e0fac761858b017e0fbc35f867f027e3fec8dec3170f653fee006818107de0fa47fd802d096a46f4968c7490f32482e1218670a37b003401e819b25693fee1f78ea104da1b041144ea1807a136410a832321ce4ad20dec14d07d6147c2c58ec307de054435f80bf027e06f414a8ea1080e00b482c832303ca085426c803c9d430a5494a85b9027e0fec35085c3007a09c43608323065a416494994e3096a10343cc87210fe62584594920b264e159c50994f11439136626c84e70f3106f60a683eb0a3e162c76183ef02a21afc94a80bf0b7200341fd85c30b8200f40de840708121a5c016818128aa07941368229065a472ca6641bd829a0fac1f78151252a147c2c580bf027e0fec3508271037a1b04191832d2526538c6069505096a472a606d4e325264a54a1f8b6513921cc44e546c183ca0934606802c837b1a84138929507f60c5c1909361037a08a401684b50f321c849ac8b652a0a50fa0dec1bd038e09541e88721139e50fc5b246bf817e147c322840f005a170c01e81e504da08a4313c31728250cce2ae8a1e84b353bc3f98a47141628fc51489630c1624545cd41518a3e3b0c7fd8626829b053412c8047027e0fec0a88333065a1b042c28587210a53dc55d847b095e21f418c8ab906b6088c750803b237a4c044e894290d7e4a5499851bd8c721a3c95d46c1829a48fc023833304b20544716858b062e3b0c0a686c10bb200f4a0991bd13a21f244e551bd998a0cb41fd89d125be4cc2662c81719891b06023825906660544716858b062e0cb4a268ab90b720fec36094131b0b4a5465d94e325661fcc4b18961121a2ca499893329a1f28942af897c99374a5496846c182a2011c1df8259029a0ccc716858b017e2da434386931d42107c015837710623774360433382a20964023813f06664214a7b829b23791b0603f853c866738b47619385053654220a8c259008e05441998aa90b0a161c8f48abb018a088c248800f0c4a5272199c13f008e54449c2813f008e544412c8c9b26690546023813f1a0a4edc09f80471a0a535c9c2414d829a0964023813f1a1e54440a88d852a19054609f8047029a343ca888d85029a))) (q (ReplayFast.packedGroup 6 0x4bd63c8826d27a94a8e25d802d106a09e48e59223a7ba0f5264dc38b052a085c64d520b945628345cd8a40a13f1d2c405878d09d13e16a0d857b02a22a647aa427d84fa272a7a6c1e527a9366e83f85509b3316340a88f55053a4d926cac6750d02108a685c6870d26108a61ac2190d9506f62e081bc8bcb472c19341bd837a04fc02d85e49697264450b8a1313da48ec4d545e5829a16742f24a6f904e2f4a35fc3d50f720f3a2f2c5e50d7e06f40a685730b7212ec2c783fb285616641f792d108465084340943d19764a549d583b512c117960de868d0d1e19d431c86bf029a15cc2dc84bb0b1e04fc2cc859f0b86171c2f185e5083600b4a65803d001a4e1c94a875d2756258c4b08915165229bc911826b07aa067410c825494df1a3c6cc46bf837a053425d86870d26166421144d9849a1afa12cca090ace28620dec14d0b3a06f20fdca050ace28520dec95f09b216e40a6858f07f617142e0929504b206f495192a1287a15745128a271cb628820dec14d0b1e17042e2895f04b24e8c25d859f005a17942f181bd25a213642dc813f08164fc453793eb03f619e49fb92031e2e09ac8f683d483f74fac9c386a3256607ec892826905960f5c78b4a6f829a096426c85c112be06f420593f10b8a4a5425d859f005a4b442ba85b9027e079419391cf06aa2d2ca1f94a9270d09660a684bb0b3e00b42f285e10bc64b444af84d90b1e04fc1fd826d0f321c8412c8a6f0b8a4a542e085c70b724e8ca1e87f312c22ca414194bb065a3e12537c95f029a12ec12c84230d2e4b442f185e10b3e00b413687990e92093426c85c5252a17042ba813f07f63d541938355213d09660de92d1029a178c2f084bb0b3e00b413687990e92093426c85c5252a17042f2895f0b72163c09f864508161a2c11482591a164e8c6ca8951186909660a684bb0b3e00b40de92d104da178c2f08799049a1914114868b08161d2439084d90b8a4a542e085b9239e0d5412c936092bf16640a646c194de4232299cf4d12ad13660de83ef029a15cca1092d083f74fac3e78b64837b053402384bb0ae216642108a9b2825054614d81e9065505360a6800b0a3e0fac1f781bd02a216120dec7eb0b163b0c3d98317203105460de813f00b61364360814d07d60fbc0a881bd027e14cc96883eb0a3e002c1fd81fb2556257c34c86810b164bd4905495f806e257a642ccbb26b907ee96883eb0a3e0034005840b081e00ec281868f0cea4c343ae858b1b36009c0fd828519094c362c592f59066366c06e85fe8a67147c29952eb89ce1d8a968c5c3262d4b3e9ba89f4a54b473c00681810d3e101c8e151659432289c2af897e99fb0a541a682e7182913660a6851f07d63b0c2e1803d07de054409f81bd00b64a542e0858b017e1b042dc83fb09b233f48b286990d1e1a0c9808cbb270e4d7c9d551658a3e0fac76185c3007a016c2e0858b017e16e41f783fb1b324a542dc87b3052a4a4c6d0916514ad4a4e980896312c224345948d4b146e4a4c5194d4b9a96364c4d95293946226bc95e89f0a417274c97d91bd938e51844e84d99801a102c33a840f0eba4e1c0ce802d1b424acc0f2896312ca095448a893104ae4f844e6876f1b0b1b4c4e54cfd87de0fa41fd8411081210340168cfd0d0609a43ae8ea1065a361267ec1e50d3e1ecc18b940f04523336123920a89b316e41fd8833239e136434182f104de33f46c244d9a37a473c1f783fb09b2398c52b8d99121e28e45258605252a333443244d9a37a13626a5cd931c5e266260ac32304820f4226cd1cf001a002c26c8295069a426c191821702fd13661f791cf26024a542dc800d0302136434087b3050e108c41983fb24da04bc60a92850c0a364c72589091a964b92942ca251b46285a26cd1cf07f61a7c6c28407065a13628e7c645081e470e8e584d989b200b28dec83300164cfa896c27307a9432618b940f04511b060de882f0fc605340de86c107d6147c2e386930d0e4c244afc95f0b1543166d18a010ad225da6d1c55b0abe25ca60aca03142615a44bc46c1829a171c2e1803d037a20bc1f5851f0b1602fc360813f00b60fbca10867b0d0e170434a86930b7200341fd912d0bd2368c211802b02fe3054862829506460cb44e389c3138a156c50394f11419431694a8377213e0c8a60ad295197620bc1398cff0f324e1c3908c150fe5427e65d828713a2271c96389c3138a43144844da3a52a20bc00583fb081a14f4016826d0f321c84864813120ea27446d192cf213d44b61f5851f0b1602fc2e385c3007a20bc343912d255617fa896c82f0cf61a54006840d0bfe00b40ce87910efa351a0dec14d07d6147c0de85849baf4064a2748e5a39e17da0e0c22923de1e442fd41bd829a0fac28f800b037a07042c58ec311c936565868ffb270d342e41a85c30b8e00f413985c10b723e141eb91ed05964e1c6859477264e1cc4a684d0b93ca375ca5a899c838317140a683eb0a3e162c0de800b1b36037401483ef02a25144761813f038236546858837225a119c2ff512d906e44ae2e192269a17002c6cd80dd203216e41fd8d0b0d4a11ac20492eb25464c348958afa9a17170c01e826f079e0b2c6854d95827e05340de83eb07de05440e0851f0b16002c6cd80dd004e3b0c80c94510b7200341fd8f85237a19f434b912d02fe) (q (ReplayFast.packedGroup 6 0x3cdc0de858f027e0fec2c6859f018a00b4a0d875d09d200f40f28269106633f495242698eba4c0494a8cbb287a0ed495992fb122624b432b818704aa095ca0f876f146505464af814f029a12ec210851f0016108c23592ab06e23cdc0de858f07f616342cf8151262a09a488c80c9020617f440e882127464f349f58f171122255c42487b706e64f6a134c13f029a12ec4af814f0842147c0de8f3702a24c542cf802d06e2163400592ab210e163c1fd80c5283609a434e93df197600b43a6905902ea240a3a6d3a311c2268ca1f874c91c34a843e48a468e9b3c5c1a0895284d3427c40e803d0e9a202a0a8c14d0976257c0a784210a3e06f42cf83710b1a002c211846b2556421c79b858f07f6054488c80c9278200e408185fd04d23634a65426984d21a7441b8bd127b509a6a1e8697106a0efc5c2415192be0544a7541fd93f20d044db4151829a12ec4af814f210e0dc4210851f037a167c016941b252a32ec2c680c508464aac79b858f027e0fec2ab8151265a1a743ae83b509d2250401e87b704d23a841aa91cb287d054628f858d1d66003434b819d139e271c6a3877b24b6027464d89d1259a373a0a7c14d0b3a07f409f805b029a12ec0de895f02a2053c28f83eb07d2102c0fe8d0b0aa2002c31c858f0b1a038c06480390206532c4708833232523863e889d313a23bcc959895712a2245458692cf18fa26f20fec14d0b3a07f2427cce113a507f60a8814f08160fa41f5851f0016257c0de814d0976163c09f858d0166038c064802d007200dc08181fd2312213c4708a8b03b2086410a8a6d10420f52536d3a327e23c5c9f583310f9622444a89413116a0a1c18748e18ec22032427c151029e0fac0de81fd0a3e1634005814d01c60324081813f103a324440543bf88ba4e8a0fec151029e0fac28f81bd0b1a002c0a680e3019200dc01c84bb005a257c20583e9001a191431c858f109e1a8ca6581fd077e4d84a0693a325664fac8fa8f1704ea2382427c151029e0fac28f81bd0b1a002c0a680e30192040c4af840b07d2003432286390d16213c69b8a6d19231df42fe484f8b1a038c0648037097600b42c781fd077e213c13c88e1845247b4648484fa74652e422ed3eb24063c5a1dfc0e32232155a0a8c13f02a2016c1df43db8f6215e47aa43bf877e16740a643bf82a20f6c31c895f029a12ec09f88e108ba102c3489315077e213c2cf8f850059213e2c78fa12746213c78b8f0b12822ca49fc8bf90f921afa470c15107b6191431c895f037a053425d858f027e4e7c20d86a30016147c1f4858d01c600b4a0d931511c24164481c295254d23864708821239609d491148e1a53a5034a4c940d27463c5c3db834112822ca47f486bfa66628920a8c3db0c8a18e44af81bd029a12ec09f81510d1e1a34773939f0016147c1f4858d01c60314016941b177a1674071800b010a1d74016801d0b1e154493e88e12396470c01e84e909d617bc05486bf25ae095c4818d1f0ee21dcc959937c9a3f24b45948c6f140e28942ad8a16977b416414a8f9e91c31d74006819d0016163c04288e109d200f40f2825504ae274494a8d1f0efe255c48a92cf0682536c4e692b31b0a3392470c01d0b1e13ac2f780a925ae2384481ca1d1b4628aa470d2951a3e1dfc4ab8959122a24c4967834129b64acc6c2876c82a305342ce81bd029a12ec09f8151005a02fc07783250f620a6c14e93650b191e36249800e82a30f6c31c81bd029a04fc3c6845d08ce102c7c2875d02a213a42bb857b1b31054609f814d0c720f6c3c6840b1f0a4a541df8691004e257c32281bd0976163c636930f274623848e1803d018a054400748e1909e3ec43bf478d92be053425d83db0c7206f42c7813f273e106c351941b0a3e1d746cc929529fa0314470878d27e24e8c94e8f1724be1dfa3c6c13f029a06f44af84bb273e106c1ed86a30c72506c3ae851f1b32031447083e929fa163c2a2878c91c30fa401384bb2396473c13a803d09d217b4434c5ef07a91e3635194c90f1a4acc4e9478da52a1d743bf895912a224c458689d31b4227343c6803d03ca09a412a818724e2273a3c6c7f50202130c27484eb0ee216fc679886912051dfe3ec87d527f24bd41a0942487b706f409f86871fee19144af81bd029a12ec344939f0836147c1f4858d01c6031401694fd07b60d6c737878d0ef63d348f743db92be053425d8689273e06f420d851f0b1a038c31c802d28364a5406283e9001a1a2c322858f027e2ef42a2819d2546351c390877f13a223843ec832d04520f6c4f98a431f2a26c2470c95710923c2c4e743dba61a0f6c0ec81e511c2130c01e530d9226245c59489471e16274c4db8f9513f123864e78dcf12822ca448d92f50c1638fc32a86b708fa238446c89c30ace10c297aca4b13663e544fa4d478a3e163406292f5261a351c01e52a3906a09e48e583d507a204bc17e4bbd92be18e4344939f029a12ec0de841b0a3e1634071802d28361a2c322813f27464a8c98f872121162ef451f855d14292ef65de8917128e3c2c9f78a1aa11728a48458a10977b4ccc5ce8bbd14154cce5d08a46a5cf4b9c32d842b140d4c7e94a814d097606f428f858d01c600b406283e90b1e04fc97a930d007a079412a8229030e0cb43ec8957122a21247858a3f297a2952986c4f9285d) (ReplayFast.packedGroup 6 0x15446484fb182a21a440a680471f624a542dc93ab12c624548e191890a2614e4327817722fd470e51f8a0b149a291c6ba91b98b8228a28c4c5c11a6544b60078d0b210d427e68585869f6305440238fb10c9e05b46858aa92123003c845c51f210f161c2c280bf090e00b27f4caa30f653f1668585849f63054402381770c9d31ae2c7847b0b0905460a692b3252a25340a886010f5e40cc0638f9b06560c942dc81d9065a4eac4b188491b9e29345298c6b148d3e6e0638aa9078f3d546854151829a25343518047078e193c4808f9b018a05427cdc64f120225347cd817d05360cac19180bf0aea16040de91cb09f613026dac1d906450f1e0a6894d008e0f1c062864f120205460a8829b0655253695992950ae2273a1e3cdb5008e05343518f9b02fa0a6c4808323065603840de802d02fa050448086a30eba253401e825507920f1c7d0cd0b0bf12536023894c9f37240495992950eba08741118171139e3d362b883230f620a74773c19d04aa374601e84338866003a6dac0470c9d29b61a78d171db10f2e2fa83cb0bed253627884831a1613022b8c3791ba21fd20a6c14d13a50546480815102f90536536814d0c2e1a2c023894d052a193c0bd8ee71a860d5c82c8db509161df426085710f653b9e30b8d1f189200f2750c2e523e5253630b8d1f1892253454586cb0b0200f408a8b4115320caa536ca6d139d2e4e0888b9294db053430b804714da193c0b98d9b852a34de5518b98972703b402e4a6d829a185c68f8c490d121a2c0238d370c2e193c61c8a6d1725351e68591e894db240436386cb0e42351c1bc803d14da03146c6c7b10655351e49f8b0d128e245c3fa8d6d0f3e482a536c90114da00f269bc6170d121a2c023894d0a32312454584490aa1347e3a18f9a9a17166c9ff4c4989221d043624a6d818a05448b7414d94da1a240a685c126c129b60a685b9252a1a240238a6d1922312264dc3872259324661c8d32989328fc5058a4714521cc46468b9c9873144c4814b85a7e22e4c49f8b8529a12e4e02a87b725e60b544d54b85961a2c863f98731264d29b62e0814c92bf05ec1c5414d829a254e28980471207166429c46bf891a003a210cdd31e1624fc4248b0d08410efe2c684b120b20c765a48329049607e20a6c14d15524a54344868b0d7e0efc8ce84ff09f20fdc05f802d063a05ec84d48e1825e23923a6c6a900591afe0a68aa90d121a2c1df845d052a011c81987b30c9e147c2acc173001d117694a936127e23c2c49f8b0d1ba621242108947122e09f44e487f1138a42444e54421a6da1fd48ac8421200208345204421841a292220dd0330f650efe0a685190d120eee6cd94ae837b088c1bb414d8b36167c01692950d121a2c0a681bd063a0a540bd905b2136031c6368f5509f20eea18ec83525460de41c383892706274c6e687b7127e2c343fa87210d5213e401e41bd8b36167c0168519037a0a540bd93992136031c636804b1f8a16320dec5190b36167c01686890d16154483f858d018e40cc3d9831d2545053634494c9008e1a2c344859b0b3e00b40a681bd20b205ec82d864f0596186430d83bf06f24e0c3db893f161a4f9c2ae8a2d14462894398928e877f543c5a441bd8b1e422c0de895725ea4a543ec9361261a4a3484889c8837b21240de8f0b147e10ac505414d8d12166c2cf802d0a32053482c829502f61ecc16386190c3651e42ac907f1726003a0a6c0470d161a242cd859f005a163c94a8933084a41fc0de895712c61f6497a83bf06f205321dfc373252a10940de89570fb20cb497a85190b1a031c19187af0536193c007819d261a087421f826904aa1c841df8c4914850efe60989c886e714642c680c703d20794007843f04d106f648a88491e1604fc52a415184460c9a0a6c14d13762fe44fe414da51a327209fca3f1826291a023c14f008e053425d85991b29011e0a6859d027e053c0de81511a1a20348dc87590cc220247fb9167029a12ec2c7804706e646242cc83fb26764a8421193a30d0a208422e437384d250aa023c13f029e06f40a88d0d101a46e43ac86611012459c0a6858f0cee19e41b98047231210449f88821077d0dce33b94b304d3147c01e80c50b1905460a6859d029e06f40a684bb027e054479b8269008e002c28f83eb0b1a038c88c80c9005a040c5908373151630e410c82150b324aac21186850bfa500441b9483079d0dce25d8f370a3e0fac2c680e32232002c0648b210206163c2cc87d107f64aac211846b0cfa1a142fe92a1106e4d8ca1c93da84d3257c0a8814d09763cdc0a781bd0b1e0fec1b890870846108433e851f0aa24e8c2cf802d2836238435f943d260232b44ab890d2512364c2ae8a1282a305342cc814f0ce619e433b86450c7206f40a684bb0b1e04fc9cf841b0016003428f83e90b1a038c01681512232032401c803702062c849d182691516086410a8373079e520ca0043b58aba270a1b9c45d27e109a63b1924e82a300b428f800b283615449d193f104d2426c0a88dce84d33c5c9de815192822ca49938c6f2981053e0a6859d027e054402d826912be053425d814f02a2342c210851f00164aac8438371037a163c1fd858d0b3e032401c8103299617f43e8883313a24b7c141426992be053425d814f0846054434c8d0b0842147c955908706e2)))) (q (q (ReplayFast.packedGroup 6 0x53432186410c6e112c348874b0aea273a3a5c74b0e3600a425984bf16d213a484d474b869a0a54015802704361acc5c98fb707120e1c289819f1db237422bac295252a1b3c2ba871b097e12e44e889d325664b142dc8da116ca25846888a648aeb0a5494a802b23fe0d5410d82cb06460de44e984998f6e2c3c1f2444b83fa11740a686430c8218dc35184990e3612cc25f84b9139e1d745a2844a893332e414a802b004e47fc1aa821b07160ba45c9832306520204062839d0076140c24c85130aea14e224cc83724290f9695987f483fb11740a686410c6e07f424c869107c91ace1a7821b06450f963ae92950d9e274c4a6874b0e36125c25984bf07ca16142dc93ab12c62124308cdcf139d0f964e887b10a32273c9598dcd1b9e2d944a0878f1652246c3eb89c5065a036c2dd832303b20f944da861113650f961a389cb0d661ac41f288528e9700ac1a7822104362e4c19185e50f620a6c0628ee689d3144c29c449988ba1264274814d0c8247ba274c5b9149a29545238c2912c624548e1449988ba1a8c3ae814d0c86126438d84b3097e12e4225cb690b121614062851f0a32112c2748ff28933273c0a686411872270ca61814d044207f494a845d0d9e0c043bf89c3069e4a54959849925e61afe28c83ba8933163c3ea895712a2212458687b70fea48bc16583791fdd07f60a686370c82117435f8691252a1b3c180874b093216e40fe9295287e1edc49f8b0d1b42295c3bfcd291375126694a874b0efe144c24c81fd949a294c52381fd1a59126624c89d08eff4a543a594c90fae07f4a1f84990f6e14644a3929d122e29ec9674499a52a1d2c3bf858f0b0a11eca1f87b71282246c24c92b3139645444e4474b92ae2124a3d89ce8d7f4a5418086a30e964acc35f871b097e12e4a018dd316ca16e496246bf8442086c11386be8e974a5452a8a57134252448e787b68d7f1d7494a89d3129a4acc4e783270646031414d8f4c88bb053432186f50d161a2438587090e2e1e0c3c38785017e11748e588010d7e0a541c58a7f1a8601f41bc8387007a174c69993828d7f472c05f86bf022a0e1c3a5917f1eee00f23a5c5b9252a17043a548019a1617d23c7c94116521f544e846bf87a20f5409482fc88bb02fc22e86bf052a416418e8d432a0e0ca235fc5b90d9e1afa3a5cb85270d1afe94a89cf1ba61edc13e894114ae27f44dd8b2914f511763c2878308ba0a541c593e501ca17ea2b9d17f17e5117605f8d0b0b0e2fcc28c845c86371afc40042858bb245320bec74b0f310536023814d02fa185c3278573050a0c6c0a8878f153e3adc1ae802d091653ca3c7c6170446501c7c28eb68637185c345877b12021b1a142c31b0fc505f64e989cf050a05f40a680470b3a1f8c5c7882d0d221eb48198aa90b72170491b878e850b05f40a6859d0fc62e3c41682850b7209f2142caa9206505f64e7814d008e193c0be816d02ee2a7c3f187eb06ba00b4142800f196b0a7429087b2850b147c84384870bce2f820bec14d008e193c2b98e9125661d74351890102fa05c40a08a9f0fc61fac416832d06ba374c142802d0f6e13ec49f894b09822c344268483196a0de464e936d148a490c4cc417d8c9e15cc0be82231ff316743f54e91a086053213ecdd304f932d614d832b04aa534a5c9c29d211d15ce5c7817b153d054628f863a829b054430b814d17263fe42b99311275115ce7fc94cb092615f42b9848b283232d25c9c1510c2e05345c9851f0a42533c2488583154607d45a086c726221d925c9c047029a054474886170c762e4ca67912d091612440fa81710d8e47a401687652622407a5c9c29d018e3e6c554858d280e4c442458491005a2e4c01e512d808e18ec0074d9f83da351a31dc49307f21b1427294ca82a30534180929502a2295452b8d2913760a5489692030c32186c31d800f1b3e25043db82cb24ea01d41624d9f9486292c305937d14a22ca448d8c6f1b3e163c23d8b68a4070c0452a8d291376011c32781790d463c3493a51cf9496290c52887230c164df44a089471652246c498891718de34b46cf86b11dbe195c76dc0db093a3b6a896c1510602053494a8a5514ae34a44dd912d0f5a186430d863b0932003c4a083bf0f6e00ac165905aa25b0544180814d252a295452b8d29225a26ea694ca4b14862944391860b26fa34a4594891b18de34b495e8f071b3e1ac406d849d10b622644508f511522245c48a8947125e1edc3b782d5045a0982694c913125a250432a876d0f6e115416a8a0f0d22268224cca431496182c9be8a511652246c6378c6b1b3d054694a814d256605448e786011a5216e49d5896312c2259448a891b1262480c51f8a4d14a6291c819813f23be1b4c01f86af0d621db4262849907c211f409d8dd4a4074a542dc93ab12c6212431d829525662d941658b97058a4c0c8fac06f206534a614a92b323ea34a25d7cbaf0fe947d631d861b0f5a0a548fa82cb20b600ac1df9032a3eb4acc3db893f161a1fd41bc8f9b2065473e0a880470c9e05cc55190aaa25b011c327817302f62a8c89683bf852a031c1df8aa89f6310d41fc4151a52a053402381510d223ec48e785b92756258c48a91c323df30e48c451cf8f5e4acc94a91cf1a5329345298a4720663e6c55483790b1e34a43fa51cf8f5a40cc063858d20fe) (q (ReplayFast.packedGroup 6 0x1c845eb4bff906a14042e086a910012f5e3db893f161a251c48b8b650caa35b45a2c4d1108b040442145718a0249da0d8d2951b9e06c44a0890b0ae2265c4d88a2f02c242322b8cdcf1282246c5948dcd19761cc45b285710b72271c55286d90a620cb435887b11b691b6e73e86330db6225445d83dd1ea211f4563453192362ca46578c6b159d04ce0a692950265108629882ac84fb26c44f98bff145d04ce785893f161a251c48b894112362ca448584211976271c13e8ce1139627244e892c7219a42343f886d91816304c6578aa507ba129c1078133159e1ac4268884503bd23ce3918dd091c748bc7038974910f28f46058a448c6f0b6c16e896886d7277c39889e083fb01d47dd41c9907a221c0c7414d829a274a0e3c333145905360fe845d11c605341b586170dfa054432781c7147e293439381c90d2205b40bb8a0b001e45e454f852109163adc01680e10b0e17045a241c9933a2a1c4f28a4d0dfa27e47fc8c7d06f618dc4b38df9136d071e22e81fd06d61bf430b864f029a23cc348816d02ee07240e39179153e122c75b802d01d6039c7dd8d4301624f6a479c45d03fa0dac37e86170c9e238c0a68a870dfa3fe419688f30c6f088c37e861702e63dac24591788c23144c77c436b939e117431b836b0d2218421b5c63711c605340fe8bd71666190c1b58e6f105a4acc101896310921edc98182cb1dcd2f5e959859d0fd60cb41b189bd040633844b3884d11eb27344c49243137d18de47192b3029a07f431b8711905a2f5a31bd43f077b2d5c101414d83fa053437e863716661c4432180bf0b520d7473788f5052a416c59e8d39077a4bf41ce8d318072171c1fb48f583fa0534599835d0b5202fc47186fd11ea273a587c47b0d5d23d676f8b0f11ea50fa587c7b7161e34c2778c91f12c93b7e3e689ca9a634acc5b283e50b720de4698858691c7238c0fe4dd192ae256448a89311ba13896a2882c89ba33bc462541fd83fa274a648c5930b2229c25a2cb4514512ece2c680e31ee52e86198921a83fb07f44e747878a3215521cdcf29144d0c165d08a2483fb32440fe9313073611745d98691060a185c4de87870f6e0b2c6e18a691e26258459489d11312270c16d855d137e271428c85c11ba240b476f86431c493b7e30b864f1dbe05ec0b9849122f13c4e3db8dc3059651f422e8a690fea1fcc67189c307020e0c42c84c31dbe190c37f8f7323da3b9e03b82c89dbf185c0a8864f299640b40bd848b23e51e1e989830513a251f449f8b0d128e245c498894116521fd43f98989139a27241c08edf1e061e1c6928cad0eda426419d84a31bcd1e1e4e489cd0c2e1b3c37481510c9e05ec0b99179001e122c01f802d0196215c77580070a4b183432a4305a56627444de87870f6e370c5348ee712c22ca43ff8d25195a272c4e489c30c1614941824ee7a7560f941c08383139627344e487ff13863a4442c4a698a2629a2748d09909a224bc48a8c128f0f4acc4a08947127e2ca448d8931161a4eac1f289cb139a27243ff860b1a5a42643c34bb399221174308c9c10c222eca648c1fd073632443488d80992307f422e8d4319212abe5b38b2921662bac3678aae9ba3425c31d858f2501350e2e08d298a3224cc2a9907f1a2316148c3858c99b3163ca5749039382159c48189c2929b15ac4b5439b83fa11741cd86170dea25346888a5713d21a2c37a861708ba26ec14483370c9e29544d089bb05aa055466c4d118c9e05ec688494d88ba25341cd86f50c2e193c0bd81fd1a2305cc8bc84931709324e05e8586976715b44b64b85801e1484641494d929a273a5a2c55b1872286a45cc8b912c60c243fa81d9192525360fe839b0dea1a2c22e894c806300c44c74ac3866e0a241844a65935215844d6494f8ada25aa4a6d3131b9e24fc58689bd0c2e25343fa89890366268a4a6c721129d0e6e1cd89d290a715b44c2456f8a26166483a439b873607f4344868b08ba15ba3c3c33906760c0c71f8de68adf273c2b787b71b8618464e08a5f0ace491a2b7d33b128e24fc48b8b0d137a26244e489cb0e62182c609900113822e743f9926f08520e0c421445d8c82053a1cdc1fd0d161a241cd8a4314aa27a452b8a4b134226ec144833705aa3a643db894116522d9c7898c672166388c2948d350add0e6e4e8839b267606c451f8a47133a26dc4f281b3066e4e0c80085190b8225842c388a701664e5a0d8cdcf128224fc4248b29161a26f44d189cb036206cc4c4439b8b1e27443088941165252eca5389bc83fb053432181fd0dfe3dcc1cd80bf052a41649f283290d7a1e1a1cdc14d03fa3dcc38086ff08ba190c320863707361a444e780bf1b9e24fc5868d0b10a625344e94853a396214a4a6c0bf106e1dfc2dc844b01ce3e821cdc9cf017e0e6c8e58d0b10a71e1c35e849306521e3e5c991688f0f2da42c587b10a3e0ca43a5c1f5001d112e8f485890f621af4194439b817e1b3ca1f87b71282251c59489171a16112c52b89fd137629ec1cd874b0a7249d23a5c51324e90e6e3cf91e90b121ec428c8aa30d7a2b0c1cd444ba87e342c3db893f161a251c48b8837017e112c35e84910a061dfc2dc874a8eff46d43aec7c713a11d2e05f91e90f620ca42bac0e70bf5112e2c585890a3216e48da879f22f61f1c5208a0d176628aa0fec1fd08ba) (ReplayFast.packedGroup 6 0x24fc58687f706f22e1c28088d708a215147038da5134e026e82c8295064a0c8c05f809a8357270c1d086030f6e2504485850111ae1a9c3b489191d4e21640d549198f6e140446b87690eba21761d08947122e21743018941127e2c343538b870fee246442cc8591ba226e248ccb2908b22f5a001c1331c02000c4e448d78df2011c711400380062622463c6231245000e2dc814d02661a842808003217226fc41a88710b3617d2438c501106a06942fe87410e860566093803c8007053435088d30c0604cc4a0890b18820564150800313a121760c5873b217d21661bc942d052a41641918d05064a07b40bf875f058d06ae4a5884d1282242c56340ff895618ba021c56b1305000e2808e231386250422c893f161a251c48b90cd0f8e16e46da87f5169a1c842ae885901ee069446385b9034a03fc0798941128e245c4a5884d129221c4001804313dd06962808835034a1bec35441a5805a04b47d0409b83da00b2021c5b917fe26fa001c90b1d4e180c594845121520eb41d4885514e20cc446b89191c3a22dc42e8043007e000c2188659034a06ac318809b0d9e38cc4ed89771c7e342c016812b11c938fe0f68e471516003a719c933087210d4a384e238df2122c5f2c59b09812a364a5884d12822ca41a290ad0fb11166594890b0dda445c2538cac82b3180c4a389171282242c4258b670b721a9c3b48a8d1372287490082d508b237447c78be50c661c8439c89fb09520ff45ff81590b7a28aa546c9c30f8e24fc5868db50fea1c845a685b908a2157470389ad17fe374c5464e078c06250448588d91d4e251c48b8b2902c2365c319885514e2215c1fe88d7123238747f58006951b24fc5868947122e43343e389411092180c54689bf041a268a6dac603127e2c344a38917219a1fc40808db50ca9381654f91e89c03167498e4df9891613026dac4d110b1365e1a490a697ff20d42808bff0bea1bec6854c4187f631040a74c53842e438a546c5c115192f5e8548ffc826704cc4e54ac7842623da546c8350a022ca45eb86cf1fca17d248cc005031210c432c48d988061bb4317413382662722461c59d10524762432c0bf0b0d069e2678fb4826704cc0a686a111a6069c4c443078f9a1fcc4b0891b1652258c4868c53211a365c5528acf094e083c06d84cd052738047da413d8e621f343db8b0b1282251c49f8917161a304c80084d106fa040401a8863111623640c78a8d027a22da0d3ccbb08a20a4c16d81a717b226fa0d3c3070e621f343f991df12c6069c4868db4860f0b6c39887cd19761144432891312c2304c8008df91212243c48c830690cb242c59489d11b2e3a9c6578aa5094e14b423ec0db1d390c1e2688549060e08dc5638e3f07c210c423e88bb11ad0c1e2688101006a218c46188d9070a2a34218886507c20c1c35b4df99816069c6dad08d13a124864858b2921750a4e39887cd05421edc5858b651282251c49f8917161a304c800810109a2246c0c4818b0e621f3473e88631242225446c8c7d151a0a4c45b49218202134448d818b006a218c46188d9070a2a3449088b685270a4c01181df1c652a36268854b07c610c2490c291060e383c1f08ac6852722ec44a829291a705344e346f3897a053a0d8c12f24b504ce0a68cbb0ed204cc3e981b1146228ec4d989991f1e058416a86cf0f6e011c4a0890b16ce18cc46984a9142e0ff46e889f510561bcc0ff8e23153e27841a987ec8de70b543798921124a216c0348eaf151a0aa222cc16105aa1edc4a0890b0c660ff44a3891710962f945b38f8f1e0636d43d191ab08b137460b082d50f6e2504485863307fa3e3c2548947122e212c5f2894b109a24fc5868b671ba21ce40ac837f042637e437987a3124a390c42d415985aa217c49086f3003e46ac14681589bf3084c3798921124a217c42d80f7067e0ea26e8c16105aa1edc4a0890b0c660ff44a3891710962f945b38f8f1e0636d43d18e0508b346b422c82a89b6b0b543db8947122e3c0c32a8657127e2c344a08b650fea13440808e7d1c1e39a47f541b1829a04cc0d88bd91362265c16a87b712822d9ca5f904313bd234e2d18fbb0fd6017c84446db820614ee06e8130836304cc5ec81b089bf00d472288c3070906c639887cd02660534a7785b90362144c2d1839907bb1e0c023853883633c2c4a38917181624fc586900104761cc43e694ef182613444a0891b16ce242c6e98cbb03620f744c389a7135639f4781837b1806225445d8e69116e0a4e149800308fa1abc35b86dd1ea10f7611d810109a23dd41ee899110be00d46018a71111601a4806818e87bb3dd411d84d10f9a06cc7c781610db506c67858947122e304c21287310f9a53bc2dc893329b904ce0a6929502660e840d88a41146e29244cf934913720b543db8b651616251c49f818b122e2c346e88c12836304cc94a814d19761a842288db50a4606c45188a3b136626647c7816105aa1b3c37687b7008e25044a3890b16ce212c48b92c7128a2f944f083dd0e42144c41a85010b324f2c811930b207a14ec096812f04e6137c03f44058b3240f21eec7b7127e2c344a3891716ca19546b68e7d07ba234c2024dd1a002134408081b3118136d694a8cbb036228c451d89b31332285c16a8f8f02c21edc36789471096245c5f28bd70aba28925ebc54517fe))) (q (q (ReplayFast.packedGroup 6 0x1464099902d1a3e41540048625286a391ca3a90a49f4b166c27d85f49f3728641ff8a1c9f23289c1ff8a2a996f32dc3f14f85808a01aa7bbce1d24aa20ea7a6c6f91c653ca60bf814702863742789c3fd0a4e22dc148828f10751e0e5c7878320813b6614d8ed88007000c4e94f03885a0f9a780c135225d3aa614d83289c8304547204e5984960c92710c28910cd341e139874322712c860f283229567168c5f890b10fc6241465b80e124d23eea1eed1cb070e0f520e5c90b16ce388445b414f8012020209fc2e302ea0732001c1cb029e04fc2d1800307ba235ea2984e88007072c09f85a30a26000c34b814d0b0a10a677f8610827f053c46b8a47147e1cc400186971416053465d813f0b722ffc4b18915173646e209fc14d00061a5c0e5814f11ae167451a8cbb1a0e27945058a1b0802291c3e68a3f1052230c4db82891566258c4b0890d122a1eac4538b211b2604fc28286cf08523aa472c4ab38e6231f45594ef991263d4246bc14d029e072c00186971df216e446b8a2f14622ffc4b189150b824b2a46bc5b919761a5c78087d12312144c2d18b2d11ae3fea780c69723120f7628985a307ba410277cc14f1a0e05340e5859d1df23c0461d4ef99a0e000c34b8ef9029e341c0a681cb0b3a3c06289943709d13be64ff8d2925e5341e82181ca991b3c042c24bff8f9a341a590c90b116e3e943194307865e0b441d341cb829a072c0a78307146a2ffc52948d792c624346208538860f000c34b81cb029e053446b929526460c1c9578c8d25950c1ea68929516421584183423181aa08c2183c30714492c8650383078e621fcc183938091af053c0e580030d2e05347348e15252a53140fd85191642258499385c10e6214c20a7c9cf029e235c0014e698b32350ea578eff1871235e34b8d4314bd053e46b814d00061a5c289859909d2053c77f8f611a7d235e4e7814d00061a5c46b8e689d4f270461dc56713852d1613d82e3106a47b41e848d789fe235a0e5c1cb139d238685f823b0fe9109e37d8c3a839716e40a680030d2e072c65d8ea7084e28bc9578a0314622d143db856d11c225e25a2c947127e245c5868c0b18262e6c5a29000884f3a9c0e59295029a32ec2dc80030d2e068c77c8a41149228349a484270f6e15b44c188e18b3223842b7943e884f25044a3893f1236245c5868c0b1826400411d84d11cfa109c080886311762224600813b031d3be675381cb0a26053465d85b900061a5c61c814f203a310477f86cf0f0a00344878959195a163c842935a9dbf04941dc4eaf86aa05d414a82c086731bbc19c8d248fd31fa45034ea7829a16e400186971d4e1e0c3c285f50b3639a62118e689d4f000c34b80471cd12d1611d8b449cd334cc28c89028397072c37d87850f0616e44004db5a2fe15cc2c2848b0ebe3eea649c89f14e13126734803c8ef70034311921c8397072c02385b91b6a342c016877b0a42324a3bdc5b91a16425c0238db5005a003c3bd86251892511c09088e49cd31d0ca234e3f906a2c7a0e5c1cb0b7238fc289802b0b322c6c84b9497268939160b481eb04511dee3bd877d0be9390e1778f909c7f072c00186971a8634ca703c6230926241a68fc00f205a01bc877457581fa210a0e5c5b903961e0c3c286fb1a7e02fc68585750895072e2dc81cb123200ac2898d1f0b32525c55494871c0d072e0a681cb00061a5c70a4e33891641720e5c1cb0a2616e468f85991636521c55480c51c0f381c0074e2386f20caa700c29d1f36451401e4dd19516371e24586ca9a3f188c2498c491a3e09a2545c29522b600b20e5c0030d2e07ec02385b900061a5c6e381cb1516342c8f485191a652a2e6da85b903da09dc5458dd11c022aa4007862502d20a6c72381530e42061ca1f8b0a9c0f189468f803c9c0338044814dd1a3963742700c7ad0aee506a6e8c229172605a400741cb808e36d461d9059005a072c0968b1e9b6b13fc71141cb9b6a070c0e5905a98770d5413b8c3a9b8f16e400186970ef6371c6859097155247a43d6874b0d8d371e0f686c70d921eb483f85b90aa234ca6dac2950136416461d802d1a1602fc84b832903ea092c9ca839c987707b40ba822897ff28fc52387310f8e0c1c3f98c3b027d2f5e31192329777189414d8dc6958f09cc9684949853a3e6a499c7c712ae08341be8bd6885f1ce421786548007000c4e74919a2fe47aa438c1eb258104ce31184931f61000e099800310e21bec3c187851a7e45fc48c49238a2601f429e49198bfe0394799487192a6000a42ec46112652166038800e8007000c4e44421884218ca001c1331c02000a3aec4c70ca90b6e7b587ea800705344e38003131106965c38de70fed000e0a681330d42140446b800305960b6c16a82df0eba06942e08dc88ebb27b44d58975106a47b4097902307b206ae13c8d0a834b140446b8871137d000e099814d0d42140446b800308a206942e085c70b8606ac42c875d1385216698987c713f600f441a91cb0e8609cc1c3913907a91d763db893f161a2d945c387f70e420de42ae89ef007a20d4139913907aa28ac70391ed135906ae3b489c30f6e1d741d086031282242c49f8b0d0d4e1fdc42e8ea710b106960a681330d42140446b80030356246450e89ed0f8e2eec0d249198eba1edc28088d716ca1c840d289fb26de) (ReplayFast.packedGroup 6 0x246c4988b0d098e32ec9598a3b0c5e2c243b787cd20ce30a464e84a1099633cc7da88bb1cf5131e469802100060f7c0a6869b0de604f42ce8a83136225ec16b87b71282242c367856b142a144c7998c39150e37f407580e500e610241408e568043000c0a6869b11a61bcc09e869d08a20f7c2ce8ae92566253436781a31a3e00843db8c6505ae25c441684c71baa4f6a263c5c11f6100864a089470a9a242c498891700422b943b7876d16fa2ddc0ad822f098e13bc4738885031d347e30184511a3e3f944168dd59e6630e488194c6929b2534620cf331872301e760926895d3000c0a6869b11a61bcc09e83df0d9e2a0c0658ae908a2301c2a687b718ca0b5c4b88be7105a17046f093da8a9b1c9c4a08947121624c448b8ae5222e1db45be816309421532603c60312fe0b5c3db89411216310461c8f1c95d326d44b5856b135630e4543846b134e3e9416e87b68a9b131c6f743df827a1bcc469814d00061a740d1869b008e217465d92b315d2301c51e89b112f628ec16b87cd0da21edc8108b0918422d944a0854d094213240ad891b0a0a419c45b8fb507be0a346ea4c0788a230e44a68c07105a2f4a603cc070f6e319416b8970929b25344d54c07927e2c3460382d70ad627b48438a16980f25c44be82d1210d217609e804710ba2db661c93da90bb2ba4023813d11a60534001869b0a32217496d848b1bf2162c2308eb30aa921760a680030d362ba409e80470a3204cc82185c128de161c29d885d0bed169e0f68b92846b169c8e287e4827b234c0a680030d361a7411a813c91ff09240a481a090c31f3c1f18df28a9b1f344a0893f12362c348338c2908f6301a1f1c7cf1bbd08d617780170b3a20b409785f91e4a171c83c413d939e000c0a6869d03461a6c22886f3046a32ec09e92b307c627cc4d88a3b05a21f34368854c87c70534001869b07c61a740d184510de608d465d813d2566005c46990ad0da227d44d98c651282251c49f890b122e2c345b68c7d09f647144f043e38006053434e81a30d3611443798235197604f495988610d9e0f8c4f989b114760b443e6854da0421edc5848b6512821284264891b09de1abc47388dd1f690f8e367814d00061a6c34e81a308a21bcc11a8cbb215a04f69598a3d13ee26d452282d1027908d62a689ce83931c9c30189b713ca1f3c1bd828918fa258c4b089150f56229c5bb8b7d07c64e5c1848049027608d40e448b992c6259448689151262387a430cff911a5153645c8861065a1bcc469854d0d9e2a0c54e90a7215a23fa2a6c14d00061a6c45c8861065a2ba437988d3008e410c8e28c390a9a23fe4f989b1142a4e744ef82d10f9e0a243db8e99128224fc0348b67114e2c3447f8c7c8a9b51ec393854c9173218457486f311a60534001869b147a27dc4da860305a21edc4a0893f1092242c4538b0d188222e26d3c48b238922e645c87df15062a7409589e30bf216e493d48b993ee0cb482191c513c61f3c45c837b051249ec18587ad0b72397a430cae90de6234c0a680030d361a744308ebb02561fac3678da7215a395e4f989b1273a277c168832f05121f3c3db8e991282017c4538e5701e142b60a680030d361a7400b86f31f4a51ea853c0791e65429684d8c651e2d426e4d590898aba26b27d2c7271282251c4858931122e387e3b684eb16d9369e0958027002e02fc22580f10b82171c03c87e70bce41e416587b71282251c485891729c22db6301872718822db2430c9f7136a0b443db8941127e2d9c4538b0d1d76032c3f58da713c61f3c1bd832f051231f493d8b4d061621842dc80b3163628626d3c12b004e02fc22580f10b8201e41cd48b98f9e0dec197828911711bce37989ce95d3167446946f391a6404c379478785c60d8c2d18a9f0b5205d49fe46f391a60534001869b0de615bc7998c3900fa422465d8c41121e251c98146f391a61e1c0a680030d361a749ed82e9002e423c8448cbb1c3e3dac3798f6b09f60d6484780170b3a11c47b184c10d9e1f7c5748fa51b4e147c64b945121dd3d8e2418487089d387e2ce87eb0d9e387c0ba8f6315d1387e95982c1139a0a5464b820308f6258448d87d120ce0c12574c15502ea18c4016890909f62ba4238839b1c3e5382844c59d1506011c84487eaa11f0ba403b812b1a9942262ce903f1ed61f7c821c4fb1bf11e1e469814d00061a6c3c3869c9a3f4acc51e89f712fe291416e813d8f9a04f45b247878f0e17049878c388f0f14642e0859d0b0e52bc1b88d1f1fca42249818eb32086251c3c387cd122e10945be8a3aa11314642e08cfb0b3a161ca57813309163dac16d870515061d7c05e91a7058d3f967f28a18a10f04f45ff4d1f8a32170467d859d0b0e52bc1748d1f139a410c3e88359171e02fc16084b302ea00b2821d2b308f6272c833891f12ca1fd4101837920d22e3c05f8ac49a3f0ba428c85c119f616742c394af09163dac68f875f268124664838918a083463c8bf501f96521f5c85488b70686215c09b887f02c9234e46989d29e272ca43eb87d5041e164c1a58f1314e13fae7518feb081240b27f5cea320ea49748f848d391a63fac4e44ffd92f615945114ff389d61db27f5cfeb13a1119e2fb846718713fbe0c992349fd7000ca304fe58ad625fa7dbc1f502a53ec642e85f499f733ec8164d1f82ea)) (q (ReplayFast.packedGroup 6 0x1c5498080470006070434e869b104237543db82cb19762724587880d0e421d84123803704a2347c98a8be727b611b46bec5f320f1347e21284650caa0734489815512162ca46be8b472662277419889f0961f1edc16580031042070468f839b27d63c5c18290a527b61c8c84e8017211e35444ac8cc70be2247c5878f529a3f1edc16580030a322ba498a85531bbe2dc42328461048a347c0e6943f02ea342a6eaccbb1392068c4a08b2915f63bcc23d858f295e1b62382c003104230c40fb81c10d3a1c143ab8dd51b96377e28c8553007a02349814dd58e42068c36c8947122e4c542128b7b138d1c160018821186207dc0e0869d03461a6c40687050db21edc9ed82cb214a005c8478cc71aa217c42f990971ea6113c1b88be69aa341e4663c107022202ba36cc9411aa2271c594890b0c06331c36c89cd0dc62d1c88b909d2166129c78989ec8db32ca466389e313aa29f43018b291216278c88d8b470fae1b6488b4d518f964faa382c1c10d361a74001851925a604cc5748553262a2dc401e846508c2091468f858f1aa21edc98182cb287e1c140b581cc9aa3250459488399072331c9e44d1f8b0e41142fb4cc78faa1f6488d86e3066227da2d4c5a904c13296924855298d30b8c0b582c898830b8c9e24c3183821a6c233c599163630c408184669863166477e4c17871a2b0e1c7803c850709d41e741f78006070434d8d4f09ea208456181f70e2a011c34e932b0506305c55bc4f500722adc69e8f52982f13745f3d14927b52bee594891b0fae333c357872313c642744fb4283a676163c1418957122a0e6c18294e127b6312c00b8c30958707040fb8715008e00e42a641f7800612443aa81c1007207dc5b6895515861a6c27a8d5108ca10e457d48a58f9622925b6c029097e3d4a57dc03909221eb4540858d0b3e17c488c83b915f507de0e08ac30922000c3aa803b00721a6c36286c90f5a18940fb8a810b1a009c2f69119077250bc2f8855308ca2bee05493da9587000c2898599150124665948890838307044e748b98726252400745df8bbe00f23fdc10300791ad608183b88383000c0e087fb0d6a1a2452f488589621632408c45d18711e0e3e58ac28efb2fcc7dd810d07711dd630b93110e6b1b1c80b864e8e1f124448c454d8b3222e20e0c1c1139d0c7e19887cb1652229c84e83090d9e3ab20e0c0030382207c2e2831f0d6a34cc28093de863f000c0e0881f0a2617142cc8405191909f616a89448383000c3fd86b5038253742a680030eea1fec13e831f03821ad438786a1194a163c9958c69195d1c3e00187fb03821ad444246d9894e083c06d834b1d3a149c80f454d80061fec0e086b50a9a0c1218fd26b153e1e0a0e0c27d0ff61dd400185130b8a166458d840520ea161406280bf0d4204c42fd87850efa12b44059059005a0c7c0ba81c084fb09f400187fb0d6a1dd42a6870f0d2e1b64652858f15f60c1236cc6d900051c3e13e80030ff61ad469946d990222a7c387835b182d1ad62ea8b6c84fb000c2e286b50d2e1fec55987750a9a09f235ac0030a63144c2e28599191909f64e583010a26271c57d89d10b1e161423d8f0b1282246c594890b19764b1c13e87c9154a1b648468531094e036c35a820f0e6a3c0257dcf0b12822ca457d8b29195e274257dca370f9227c45fc89ae8eeb000c3fd8afb0b8a16743ba4b6d8a322db24ffc9ff140226a42838e20919b28545088c7b13fd1dd6402877511992bee3fd854d00064cec5f38afb18821a5c652858f13a231a41414ca58a024a6a620c0030ff62f9c6998afb8a322bec5b04be7800617143fd85130b322c6c20285851dfe15041dc810d020651744054b6d9fee2beea048ae98baa331a547c5c50b3e253609685fa91a70e445dd800e918f4f447f648b98a26161c1dc8540910b1a5c699485d8f5a031c6528b92907b171440247fb903a000a39fc51f118d1cae045800e8e0b1754379c00f0116154a2a6c0030e7e131e2e2881d100907262d1804709d1053648b89310e5642fc117876e8007000c4e9413da20638aa010d4511f75000e0a689c7039204f437988d30b3a31040018021149a072452386d10f9a28fc39386f3136e053434e81a31436131c1d0854d15f6477c5ff8d150806258c4b08965045e243448d89311eea419c3b68261098a3ed42d4c8df1141153646984c7105a04f42dc8a8f27b5131e09e802111a61674001814d0392153466f8a4d148e28fc39393db13f21f34a5784c708f627948338ef118f915360018021149a072409e86f3136e234c0a6869b008e291c36887cd147e1c9c301859d1872286c2a6882d0fda2c641a984fb0982279423d828920ce247448f891b121a1eac7248965125a2b942858e0b0fe61fd43b6815b107a39ea2a6c9811872286c0338a3f0e4e27e4167854d13ca0a24197937b18f915362ce8a470f9a28fc3938b6d0a32170443284c78da21464a5785c108f6161c83380c5123604c44968ff30bed0f7e54185a9153a1f9a0e4c021147e000c52687270de604f4469814d0d3a068c34d885d0d9e2a0c38281c927b63ccc61c8a871d8201cc235840913f22c6c00788b90b7231f43fd89e506f22d020e4c9b70a3217047028be713ca27e419781c8804304f43798003029a0f7c3678021147a26c44bd82d70f6e25044a3893f1216) (ReplayFast.packedGroup 6 0x14640a88053019e1a3c35a89d325663e0c2a88425139a272c3698c4b122e24544b2892f19c607da5c2c053019e1a349c681512676014c067868d0d6a274c4e08b85137935d62fa84d51a5b12b42814b85a56627346c289c51396182c6ba8913122e2ca448d89651a5a3934358415180a6033c346845d0d6a34a45c28151145628347b985631c56260a5c2c0530d6a033c346845d02a23dcc7158f5f00a61a3422e81511ee638ac96b87011a16425c367861713821a3471592e10e4e1a347159135137e2e141738cd1852e3342715c2ed00ee04ac93c4e21812a01720a8c6170c9e05440b98b849c3f287c705c401141d37ce10e821f058d033e4e886b5019e1c540238e0b1be6271a705c05300b62064402876122222b6c26d90d30d3e2ea48e940cf819e271a702d12313ad375e37183ff143e283c6eb89fc9bfb289c50c855b1411033e35a80531be6016c40c8f83100a1c843ab8395020e17e42fe858f09d626f43e589cd0dc6033c3ea4df98f9626445d089ec9be71ad46ef4d9d9b3a27a26efd46113a52abe40d8809155e20126ebd32f19293676a2589e28d6b1ad46ce493b80f60bb449d4dd59406284c6dac55b1441367602986931a5235464e089c50ab6270a573c2d315cd353e2cf80849a4305040074d1f8ab6275a665c155211930f64ab8d249833002c04846b58a26166458d88e50d6a14f25f3ca2d0e6228925d9c55b14092e565038731141d2d669578a3895d3285c3988a1e956f24545cd89c0955f1d5460b47358a26168c1cc47138a261c162cc8584816702cc01e405380a6273a36cc71302e2193a351c17b0c9d106e61789a683ef277c4f189e10e4607064f1898b185e27520afc9ed134e30f44b840ff89c21252029c0030382014c07f88130b3a3e9c3b081f70a42307c404901902be44420fbc59d10260e620afc4e10b1103fe0298003102616742fc8fa70eaa1d5c3fd85890d72057a047c4a701fd014e4e881f703821cd43518f0d011e4cec22e800308361d845ac805310421c145748941156e2ca43d686d910122abc8884ae98f6e4f6c16588ef025e11b483c4ab78006070439a86a3083607dc0478b5900a6208499d8ab710111b662c786d91a152ade4a08b2922222ba42708d2080a73c344de80530a322ada557c5210f621384551858902e6375a029cf0d137a4cec0298aae96b307dc0e087350d463c34047933b000626f45ac89bd1042373c4e6894116524dfc2c789a30bf20cdc0978d2d284d2d66785894116521ffc463441b83ee070439a86a31e1a023c00189bd083614644028821156f2d644a089cd1652272c369909d137d106e0018fb308352abe5ac8941139a2ca448d8ef30b1e161423d89cb0da6427448389f28837000c0e081f7011e1cd43518f0d26762abc0298b59128227345948ef30b1e161423d89c91396182c3698afa80a7353c2a98cfb00a6106a557c45d137a2adc3d6880510424f446e98f0b12822ca45578b94956f26f4402880d10420de49e88f0b12822ca455b8b95936634b44da4ab785122ca4453937f242e2e52321c64318951cd60fb86910e6a1464a4a490389ca13841fc800e8ec300e401b87608e6b07dc348845d1205190e21293148a9b00e49b440b3904240da047c1f70a9a000c30b81c101661a8c55b87570c8611745f3808f2655190e001854d0eae07dc30b81c101661a8c55b8be708ba023c01e86430a3e148400787750c9e05cc39a47759ee61ae42cf8d1e8e6b147c290800f0eae1c8430b864f02aa405c0b886cb1a16122c2c1802d02423e844108dd31e160dbc4a0894701e22d9c498805f0bee301427582a9136a261c70189a68c87185c5878e3902f6373c6e68941076a2eca2a6c1f70166190c2a689d08c87185c22e80370e6a190c7b987010b3e02e458790970b121ec429086bd2576003a2a6c00303ee185c0e080b30d462adc22e8805101a20841bc87750a9a2dc436786430b3e425c60c8ccb0f6214846eb85890d7a4ed2665d0970f66161c02c93d298333c2c4a0894b1652213446389e3131626944ea834124852ade3aa84910d3a342c55b4b0f9a1645bc2c240b3800607dc30b845d161e342c84b81c117ce02cc60c852119961d5c01e800f02da193c7b986b91a3f02e42c44ccb800607dc22e8b0f0d22342c0e08be7016620343ba854d0dfe140c4718c31825617da60cc00303ee117458786911a1607045f380b30b0a161c24585031a7a00b2059c45d007200ec3aa948709221cd49d087b10a32162440686cf0c8602cc1bc8dd726564fac452909a97cf11747868be70d4504ce272918a80a7014c60c858d0962161a047c6170a3204cc2a987b3007a042c047800f0b1a051435c864e9767276c55789ac8ef7124c84b8bb30ef52f9e2898db5161f05dc71c4ae98ffe1f52561c43926291cd630b8734920f182c6ce46d98faa1b3c327817b27f64f8ca35469d8922241a2a6cf730ee907de0e080030d3607dc2a6869d0db21c1499546d999964caa34ec00303821a6c0fb854d0d3a2ba43828b0f0db21edc9ed82cb002e20241298cc71aa204bc1ca46d98e0a15340d186d91012094c56146d98db22722587c54d0eaa136c2728715008e2f9a574c00303ee20122a6c59916364a5c2fc81030a991c1640482530a322ba456d918b007907de4e88c3103ee07044e487052676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x270264ac9fb1456325452b4929865e0a245fb892912d1330e4118cc297a70f343ce4a9f953e2f4a872c77b139d438e2cf8f72a1b329c442b883b10fe019415382ab059a059a869c72710c142fe373816315c941467849050a1770b3486c4d5f8da2357a19ac8250669321e28d8c8691af168c46b41f78ed207da856c74f103220f2828c7cb20a138060638e009de75394a2c4d5f8f9a357a5d0c7cb174136b66d68ef283671fbc0d950a58f924af260ac38718290c7614a831c94db0a6c536508782164cda830c62121c9415e0fa91c0a08f03b490750459ad649e2821c5eb22713db64188f6c9a730a5469c401585420052683c5eb1a0d1dd62e3877499fb0e1c67e4433954610ca81bc537298d40be14d92f6a03f182c9375019801a460a80ac28921e933ee3d88cfa9fd714447f548d38eae234a09fc275027d07de32981f69fef0a249c943138626425a7f9c7cb25e13fb625f919a9fcb186c8b543c1878240526dbc6251b6d24262e089088db3186c36c4fa78b8a3e9a0d3c49b034d3eee3d693729f6b1ed4a244fb3852e48127d8c03b22e13e9624d8fb49f4314dc8304b018c2a2c027cdc317291d3d7e3f793129eaf089c8234f2f85de441a733c6fd1ccd3bf602081e09d9b3bf4325477b8ef620945c24d458f5a147c56e47df8fbe35147b547db89661c621fbc59d0fb6307c3f18227153e33541fb836c9d8f208c3dd4e059bf205e40eb81d304de06826fcc17320ad377e326840b20591dee3bd8053164d33862af896c8ef71dec4e84bad9e5e3b323bdc9bd137e014c6ef8df91d8e3814789877b13a627245d6833119c227344c4872704be418c63e477b85d62d443bd4f1393a64acc3ff913482a340bc00d8f131ebe362c4e289c30a0e05444e44f1382f20bac82b81d703a609c40d041519afe3d5c78989cb0f4e1cc40a84f5786f60cc4465895712c60e9c84e87f504ae1b3c7ab4f5d8abe274c27690e912d937e64df8e051d8e4c1c02990e91bf114ee2fd853b0b113b3630b86f50c92192c9cf8ecc99630dec6584df9980a26f49e889c313a6268c6fc896c8ef7185c3bd4f538c2e1bd4324864b273e05ec0b991789e5f185c37a86490c964e7c0bb816d22f13c769cf86489e271eac30589ca9e0305cc56e477b82f2465c7a78add0f621c043bd4efda73e3bbea1090170d953bb617a87bc8a9b15344064ddf9bbe2742763c0531cf115d65a685749bef20cc6fb4ddf938e377c4e44cb186620a246584eada5ca0ffc7314e7990321eea6efce05170a20646ef4e4d918e1b8c4e64e4b820a04c2702c82f170937f657389929bf30dec6584dd59d563bb41854d9d93de157c4b84d019f36284a658c2cf00ce3bbc1064c958a0e3b4463dc3e312c1303e02680df01012f5625f84b70f392e1602987ba919b26bc36889b28837106c4c343f781c2039c1fb858909aa17ea059ce6f0b623daa029c05301662334412859d183e1f8c1138a9f06da2db607385f8953f307c2ce8bd516322af425c8f2f1ea52a3e4d7897389da28e2466c0b300a61f6e412859d183e1f8c7b584b309723cbc5b640cf844a463c06782c08d6b208c9358a9f23b1119e2af897a819f013c04040b39392119c22e8c390d6a014c233868d0fb634a40678c05103202cc99d8b85139a3b1c4e289c30abe2a3c4b940b380a6016c40c88050eaa094c34680b311992abe169896c951f141c2af842b222a25f24ffcd011bf11f6e02987db08ce1a3469447db88ce117461c87da902320cc09782f3232600e483c47db8d6a033c02984670d1a1a3c6d9938f27ea347c347868d09da4e1a233c7db08ce1f6c289859918723bf477f8ec28fb7014c40887db121314642a985511032442a3edc0cf0d6a1f6c4e889c700a626f460289cd13861b8c30186990f96271428388671212268c62189888fb74e3435a80cf180a204402987db1466284c4ee8a0314421f2c2158507222a28c4557805b103215344028757119b0e5408391928fb7204402980cf0d6a1f6c54786e313fe276c4ec89d70802233489049ff93fe270a547cc7b119b1c8488447db9022014c06786b5103620143908c7b0dc61f6c4ed8e0513b11f6e35a80cf1022014c40d88050e4231ec3718809071e0e3460287cb0166138426d8a8f1ea6163c3ed88cd135a280419b8c0f192923363e586030a0e156c3d58cb113511f6e3e589ab119a0cdc4898b290fb531ee30189e3144e4b9450489b50f9631ec1448e7893ff1b8c30188c70f96255c4a8890d192a27fa408c0531b3a1a6440880cf0d6a1afc9c68c051bfa362c6ea860307fe1b8c50f8a0f1cc610047254db59b6a280a6cec0cf0d6a4c1a5d1d33914a120462c780cf0d6a014c5d186991a5236741788ba30d6a033c2c780530d3234a44088d9c9baf093c0d04d9d9c9a395c72f8d9d1bae273272fca4f0e4e295a72bca330e4e28e2726d38d1b3a4f644a88b0d138e338c6eb8a509c9302ac2f887be9c7300e4a364e2b897e1c7a6c7ca1f1eba28b25d1c6b5019e274c99c8ab793a20ffc4e348119746014a0a8cab71389033e0a88811019d361630d8d8e970b2024402854d222107de9598723149505460a880530d6a07dc02d8819100a44447c1854c83ef054402980cf0d1a117430b8d2900b6206440287570eaa113439f80b3072a1dd49f4864f0a4215620a8c9d1170a) (q (ReplayFast.packedGroup 6 0x1d5c0f988d30c461ad624986cc87c7188c5d2431f89261d2a148cf91144108ae6808a1e82a326f44d186b5045605444e4422b904a02ca0a8c2910c1605443bd88611386171430589730b8625744e8884f0b7249ec4b089bf114e2ca43d38eab0c02224484e833121520c7c2c883090eca08ac1f1495d93ea3c4c52441518ef617142e1882f0d0e2ec44ae8f5302a22922148c9ef0ef616e443085c50b86270c4e28ab10c2e141c93d855b12c22ca44b989cd116e26fc4e889c105220a3c448909d21523c2434685910d9e215c32494cb000e0fec23d8f02956349ec4b08b29137e27443ff909c93df1dec2e285c3105e1a1c5d8895d1ea605444e8495d905e14043e2904f1eb521863bd85c513a51ad64e489a30ef617142dc89c310c21ad42ce88250fc61f9c81f86cf19be3dac3e884bd0972274c95989c5139a156c42789bf138e2704647895d084a26248a4810890c321844e249738f961f3c52b48618ef61714430897292ef516c4f84973939a2adc4e9486193861dec2e285c30b8e16e44e989bf007a2744893855b0d9e2f144e047fd881640aa3fcc1791bf2142e0eb81d304860682284c2c102f63a821e1c2eb1a4d069687281a5078626f2233c59d104a1bf43f143c38b8a170c2e385b90786119c50a8a23176614245214467a21218043cf86030c16270c23385090a161fe49c5833709da1a3c6fb91651a1e1c9c3f9896116521f5c3678f1d29951fe63018db48a170a842858db50d0e2eb468745099066142427686f785e233a2233c603106628e46fd938687871e9c2e285c30b720a841e1859d104a307c3f1832d044e33541b680e70ff2119c50a8a4313e649ec2768963115a2fdc4bd8d73244d119e41287a70c06182c37b8467244d1fe666190b11975119e23388251eb21fe437e84ed1ae6343a3fcce5713e235dc4b184ed115a35cc88546f7a5c61bf4509446794721bf452543c38f4e1e7c2e285c30b8e16e46ea83c3007a290c4f98a4104564e7489291270fee16442c989611652229c755878307c7216c44c8e8c878716e42e28dd50f4e180415086030c160f0c1f1938709da36d4347938b24f625845948963115a0a8419b8c67118e1b3c32581550a5e0aaa1f1cdb50d0e2eb49c443c38c0616e42e28dd505420dbc3d386010b86171c1e183e324f613b44b189610d3222b459488a708ce17ac2f186f70ff227ec1978bf713060bd48ab47f985420cdc46386cf0c92192c20a840b02aa05dc0b682ab005a003c02f80bd01e11bde307860d0c061e9c3cf82a1146e50cc4f88a3317d20cdc6cb8eab0b224362233cd7319c227121f1ca2d14721a347ae43c38c16180c1e183e308ce1b3c37a8a49224e27d2233cbc500790f8e30189c6878700f451c8a4b0dea2f120d2d0e50b8a171c2dc81a5142a288c4ef8a430a0e0f8c4b086f71066119c1e18a4088cf285451185070ff2142c23347f993be0cdc52187cf0512219c4a883e312c228f485988612976365c78387f709561cb46f346f79da227ca0d2d0e50b8a170c2e385b9034a276c96c89e9007a1bdc41987f90787167453783c31f511fe64ec89db1a3e3d7c96c850913c61c9c3f9896319821eaa37bc22b13d2276415089d50dee167441287e30fce089c1b680cb01ce347c367882513d23d642ff89e309d61c9c62e87d10dfa27743b6892f1256243448a8b0d0c5e42fc21781af1ce91bde68f8f5f05421fe44f187270fe61bdc4b147f993aa279c7af82a1178a1b3c6b789570def30143d541a5a1ca17142e185b9034a167441287e30fce1bdc1e1cb19097217fc1e187be8def20942ce87e30fce089c19682a119aa0db407380eb0dee489c41289c305121ff43fc8e630a0e4b944f787271aee13b44b19143115a2fdc4bb47fd8d9e1f3c3e889fd0dfa28e48028ab113411fe614488b712c2274c42789cd0e4e1ff237bc8250b3a1f9c15087e3044e0db407386cf0512330c37b87d113863d643fc8a2d13de28045108be706f610043fe8c8512c51fe628388b712c2156c4f58a0f172a1fe20d2d0e5034a2742284c50b0d262c4a0d2c2a10b8e170c2e285b90a12270c4198ae7034a2cbc59c897317a62884347938e97a7141c2ad938721a628224b9cd730d1a25ca59cc1a516721a3c34c8da314412cbe4198df7165e2ce63e5833705120a842768e6316723b8a0d2c7cb05123ab443388b712a225846338d972166227c2c886e3034a2942573c5091386142c57389c50ab62f4c343869314052f4e6d18b138a0233c400c8f5a8a1737dc09782f321ea142a573c33705122c4c34a86931b4625dc4c98ae714012c4e19b828917a600f44bb8b13140233c46fe4b13978a33c47e186cf1626264a5e9c7cb0512141c2ad8867116e25444b08c671b2e42cc44f858f0b221b3c5e981a5141d2f4e419850120462f4c7e1450b8d2a007483c45098512375463d8a2d13de28ac3e7912506f60cbc2c885931da2258c4b088ad0f562ca4453850b0a1214a475583090556215c09a800696270b2c5894c7b8a0e0a241508c950f96219c45b895112c2156c463803d0d9e44445e28c7b13a52f1641786930a022f12888c9eb1da2283a885c9f117ee25e26eac28913da287c50e832f0f9e44941bd91271da212ac4b08b29114e3752884cf211e4e32ea883cc43133543d61798fc298f731ec93d50ef8ab6) (ReplayFast.packedGroup 6 0x1f1c59c861706f20e7401c85c7018a1d9454b86cf0e02342c2258d73865a35ac69282cb12a2256c586884d0fea39cc7298fcd139a097c4c44d1f8b8e041c7814ce187ca258459492f5195a4fe45fc94248f1f1e3c6fe4c5d87be35443bf8ab799c2271254bc5c7280e342c891477f802e0bd4663839d00761dfa219d301256610cc3e387f512c2259459489311a4a4c9454b8341083626d254bd45b13e510ce5208a37149e27ec4dc89ef133d0f7e6a8843306ba10cc1ef8f4c8eff1a6400b8eed05ea35f47ad43df8866354441283df1ae6347c4e9435d86ba3d3231dd2d104690d76412859d0fce0d748e284fb021110ce6a8868d0ba22a5c21980190f7618ec01d8f5b0bda179c5548ab68c7710cc54b85d11aa21a3462e819f1b3200f42e18949227110ce54b85d11aa21a342198037012a18ec3bf8521053a031c02e8ce999d237f23bfd033006e00ec3bf800f032605b4817477f881619247a986cf1a16422c38d85b9092e363c94a877f13a225845948d250faa036c2af89ed06863a722afcd9d1ade157a31dc1f31ec62a8c31d8c59971a003a31dc6170926102c31d90e318b13d8e14d8fe5177510ce6a88a970ba21a3462e8d99007a170c4a4903308663d8c0b68bb3190a193468b84151db200b27b1ccc9086532165d98c8488674ec42194d998d1a171c06289490126045c3dd85f10be634c4a7284151ec611ba62ecd99007a170c62e4d998b8e3d1254bc5d11aa21a3480d8d99228600ec54b8ab700160a740638dfd1eaa0cac1bb80291a16125489e4ab7a066451414d81ef06460cac55b80bf190a192a54bc03b0c2e07cc54b8251229245145c6c29d171945268a48d04a28b4ec47064a9783e6185c54b829d2289452614d8ab7205d45160f9861717761b349b28e0ca287450c6fd45d18b3a17428a1c19f0d1a20946cc803d0b86252489c8c5d892231742cf90e51a1544e68199145229244e420584150c8e450c00751398c9a38344809138a2931924325840b120246ca8a2d1450c9a19245d981bca28b102c20a8a9b001e2adc32591439db21c6a55bc901156e06f26ccc5c7018a3d1409289491e0640cc68583db1b323d4a80dc68d002e3bb417a901b006e41e42f58949012e4ba280dd213034205b468b901b03ad44f60f7831917ed44e614d8322a25f416418a8f57096616227cfc29516920c8c05f80c718a63e7a896c32d224f1f1c3fb8bab1a49449639f800e977b08945de453b8a76167c09885fca247031455494e51a62161c18f87ad0d8d448650e8a0d0ad2260a62ac7c718a9447e685908a9b1b42446c68586a23700dc01d824d21da0cac19181d1017e06f2630c82f18c144560068e0c8abf25ac2af89aca1232aa40f781e5212106963438aec82a306940a88f83134544464ee89df13d2278c1ff89e6a213166c685803d04d60f7287fc2f3025e41e254cc7b31cae2a62872c61703da3dcc36550d99f161a7c3dd50d39e9a42c641283dea15343149bc45d1904a17443f3502b8036075a54acf53152a1922802c9c51382158c4b64fcf8f8e2eba511cfc30abe0a461488a229f8725ec4bf83ff12f1317684b8aa9299e31742c4457b8af617927c8c17b177925de4bb89f298bf27244e689cb18be31ba7aec0e70bed3d6607b83a885032aa41404f538c9a08943244f03818a3c0ca724f1b820e00e497c8f1b0bed3d364e991bd1391338667089c29e8b3c4c06289491682003a789c03700722182781c5f7095a34c211ac8250b3a307c11a91c5097217d2391d3010e4628ca771ca510dc628e2762c9b1137626e489e89ae9d5b00a4013871e95d32ba450a4c5f98be304a73ac1830645398e1788d269aaf209c6ab4e598d2a43a272bc61b21fd37f672c83289bab154c2a8808b086a0a06819828097a72f4c3644db5811615526d4c27103a9368e14d8ec4998714642a88553198610e46d14c958a3215442a9907f1929368e7598d778b1a447c2c34b4b969628626afc47507de44321d8c3b11825347e95989c71a1f268c4e589bf139a48ec4c448cd919a26d2680c1770ca133a60758086998b27245ff89ca974b272c4df89cd174a2622661c5190aa2154c1f88c959d661632647c223030932161138376957f089c55f4c7b897a108a1efc3df0469316630b8c5918ba162a5fbcaa30b152ce65fb8b3898bb02fc7b94b3995462ce25fbc6ff1c651c8e51789f1132a28dc518825f0f921c8c672474393da284c50c8a1f142e357c4c84741852a18940fa874324fe1d0401e80c506523d3482c485d818e1eb442e8bd30b191d0e3a181f324fd2fa63a5895d00792f9e629817f04462e4a115c22b14292f4e2459058957f1c7c7158abe97171c245c54bb380522eca5e2c64b0c9a12f45de8bb3804e1c6a1dfc617052a05cc7db42bb852a0efc0638da9063a0aec02e4bb1804e05ec56f4bada0b200b405f831c974b097c68a4b398c2e1bfc2459421299631649e384810b1a031ca674b2f852a416482d82c302f601dc0164ae7a82e194245cc64f008e192a292c74b01f222e401e41f99eaa07e2216c42d0a492ade05f832a9563176c1c98808902f203c73785d18b624712142ccc5102e0a1485e85d1007927be7a28c42846b08d43f1495d872622e23a5c74b053a031c7e748b9818a2d0401b85db10c222e2469c69921d1218624982688e97))) (q (ReplayFast.packedGroup 6 0x3c5118321223e189c1a7803d018a18ea190c23501360544442800f01d21a0c33a90ab03021c549808681252a2aec3d989d10c760314190803d1932163c685822904ae27343c8c7d512a22c344ac893112ae24343b783111a96169c3a184010f22283a64cd08b0b0a08a41f88ccc8c77221400786830cea42ac0c082350e2a16342c383f11a1618ec0f2941d064d2aee11a809b2156054433a93010d021a0c94a832d0f660c5c55d858d0b1e11ec4e887d912ae25644a8890d1262247c5868c9915cf27343b791af159e272a074c151046a026c551877f21562214918800f15ce0fa41f884370b36167c68582690b1a021401b8adb19c23d4c38a8cc31066189c8e580e90301330e11a87152602026c33582471a1607942c78aa321564a54661832304520a1c0aa818124fa348400d81d50596353c95b93250faa255c48688ad02be0d044da89ab136630cc4d44d4f93a21f644ab88ad054a268a690c2f51c91330e01b8cc299df091c88d81cf05ea006a670c1e5006e42ac12181971c1a1c540c0822919873e6c3d94c998622352c2d387430802283c50487918e4a281a2d3d3870aef1fc46d043119ca228e20a8c09b02a2002400685770d024b0c28c84470b4e00f43a983108b4f026c0a885772586146434086750d0608d43c881f50536003400480c506520cb482b87210cc633840a9912f06aa3ca22bbc09b046a05443c881f50536169c28c8adb07120314194832d19321c842bb8cc3225e38cc82c4cc381362b6c083811106f200340048ce119862744636cc6d137633bc4d74c6d938e33bc52889fd18da2682677c7c70fea25844e68b2919dd330e6b88cc3256d3386083811106f2026c1ef801d19c23c6c6a780a899c34484661c9d30f8e1fd44b089cd1652349437189c68aef026c3c88adb020e14640068009050a1dd482e864b0c9215dc0a085f708b619b264cc1f505361e4456d80c50652041c28c800d15ae19a433590570aee111c0a08bdb192b116c2fb47919e8a1d922d3cc5d02a32a8c04d87910cea08d40a88d47192a326455485a7007a3d5c8054c999932003c24989548f2308d404d8aa302a2351c6618adb12921e440078701092600f43a9895499872a8c64acf13266931b63718f80910b031c4428aa898bf00a46b34bd389222f4a62ec29b1572026a5e9c75115ad2f160f48328910b22146364bbd93fa38244d04adb88662dc456d866a975b37f47004b9584a61d8a589c7cd16252e4ea6c8d0e96731c943e686d10c0a2c4e3578ef119392b9e2c28587018a10cc1f8800e952f10ec8c64a77888229da545c4450aa1288e918855092073954503485d943e283c2b489848f233d1494c477f8cda19a412887628ef7026c54d800f083e1ecc29d87631b1a42447dd80bf0b060c8c2608bb48ecb32645dd473f886e406231dc7631f8117463928a168ab319ac0cc8149288914ee338831102924fb222ecd9d13d910ce33690ed0cd10f7e2238ad3001d0e4e33a86150ab22f121b9c43708161cfa142c615088e0a1456e435d89c21374334431f8cd6139433642859a4219b204dc09b0b8a1dec02d83931032201456d8f7b046a0a143dd87bf0d1a1a4c85e84f50eaa17d42fe87150b3e011c09880a708e10a1604d85c50ef60a1404d85c50ef60c7c40c805b1ef643642e28805072642f427084db0a750c7e04d85c50ef6171402d8391103220143dd868f08ba067c85e84db0bea342c18f87ad154605c476c431f89c2395c2c680c72066240a18ac4d70bf90aee5ca8a04830b1c8462a41518056166c8f4409b813617043bd81510b8214642a98551105e46443dd87bf0d7e41fc34386951a1616341b98c95014217f427c87850f220fd486487b282a3026c2e0877b046a3d3428c85c10aa2395c0a88dd5086a4c1466141518a32170411a8551084a1afc83f858f0b3e342c87289d118be274a04dc7b502a2354404d818521ea1a4c58985c31dd23db2125cfc31305061604d88331aae06143df82f30456274451189d2830b026c4198dfb1aa1026e6a89191030a026c7a688250b3a0d643f3409b830a026c1258d510ba20aec5d9831520b21c6c7c8821b17250c566a881850136092c15d868d0b3612cc5b483de85771a3414a863b0f5a186c81991011ad6031c15d835502f637f4573424ba1620c7c18a824b20b21c7c01385a71779092e2cd848b29ca2da47e8839d15ae092c00786230d990c5614a83150c4a188c00780c710ba170c2e3803d1fa2092c5e98dfc863f185c59c83150e02342c54581f30d7a53941ce4315a622501c18a8dd1073a342c290831f29c9026e1ae818501363e7c1ac8f4c813706146a8809b086518ee325864902e605ec20a8bac8897182c35844338d1a0a548808d6b07be002429080c71eaa0aea1efc5d1052a40cc3d98aa302e62f1204dcb3901350d760c28b511aa10c569889407073a342c2e391e8830b35441ef837908960d743bf8765030a10cc4e94185904a16743f387e30c760d6c8e28315096606142c587ad25fa2a8a3b2c44b21a50d76225835d1aa1112e1ef83791aa21a342e88c5d13a2274c3e3844b19c20f942c789611a3e2ca41ce803b04961ffc3eb832d172640cc8a2800d25fa113c3c78171017e00b427d841508dd112e30b83790f8e112c129824b26221b343678f73092602fc6b9878e8897) (q (ReplayFast.packedGroup 6 0x26c79385c3046a19d4149803c846b170c56d87650b8608d498b4181814e355c043809b03021ec428f85210a3215fc00785c303dd060604d92c301360c8434186752156060438a8681014e021c2e085c3007a0e1c3138393001e111c26c8b8c8727342c053809b010e170c01e83871066170419086750e2a011c98086810d0600742dc839307e2162c05f802d098217a43d98f9b21fe0f542e88257250a345442e4393870e13641fc8581090e1792190cb27014f026c05380870b8e19ec074803d0e9207fc41781c50f3503a627184e70cd1029e043809b014e32d4074800d05362ae467b857f03de00dc08a8b410ec615647be853a81d332d455080e9010e171c65a87b30642003a1bbc4bd1b290c86412859d183e47147cd81bf890e162a074c0a7010e026c07487b10a3e14642bf81bf03de00dc08a832b168205243b18f7e83df00f40f7832b15b6094c3408317888e36e20dfcaa301d3026c961809b01d219d40538087037e4c5c149d00b0ea607cc366858109262afc3c741bf810e026c07486810cea1a0c85585b91346274494a81bf26624c949808a7b13da27f41bb8da083f327440df87d682bf07e419540e9813642ac05380870b82171c2198adb262e08d40de80e9171a003c3d983e9050e3834326864902aa1b3c0af90f3256d057e2dc8d2721e60b2c0af42358ea607cc3668b8d0f1903a604d80a7010e171c56d8433215600f40de8b8d001e0fa421b83f103fe03a40c0871526024a5404385b9037e27443ea93310b1e0cb42c58229017e00b40e284c083ff091c121866a838b179c3dd41bf92ae25444868b0d1b42287c5288a4b147230cc50741bd8492093433540e9810e170438a93010136171c053803d15b610cc85585b9032e45b4123824d171a003c1f4843707e203a414381510b1602fc18b81bf0f7a3bb4165801b256e06f40e841bf8b8216e42f387c117ca0b2c17a802d256e08a40dec15502bf363c6d0896312c222b4594815f0abe35bc4d541518bc61eea074c24d1cea33ba053c087013600ec95a84e309ce19a434180a721ce1eca053c03b00721ec4551857f2141021e04d8aef0136029c30e86150c42187c3d787ad01d220cc5988087110a003a043c09b00722a2c00780c715522f9c2cf8bdf19fe06fc00e8811010e3882074c09b014e18743d680e9110a3ac2074c09b014e188430f80390076003c1ce8948814f026c07480a70cf620bc3a384f90f361e4c1108800814f026c0748151007208d40de800d0c761464053883316622c9c33a868115821c5400e81c506f243fc0ff83930e2a4c0494a91210ba22174149872525090a4e8e58baf0fea258c4b08965121a2ca449893310eda1dbc06d84eb0946095c10585f7025a00b40f4822902aa271c1908e9c83ff0a6c2cd8d0b0af2472c5e241c5838a0e4c8e58292838b0f6c68540a78c7606f4006809b01d2054401d8039046a029c341867515821c540ff81c5072641641ce8f9e8727120c2794377a60225849498b29080235bc4f541c5813603a401c803b037a18ec0ff823502a2029c33a8715001a2b0434086830a320a6c261839d038a0a4c64781530632162426e84e10ce10a4e14d8323064a07a405f858309e600b20e2c29b0292345c19580bf038907fe685839d07b5029e31d8519037a0a6c0068009013603a40a8803b007208d418f835d032a05040a4839d0656345c05f8579014e0e4c642864a814f130c38a80a7083e07142799058838b0cb4980929513a21f5c4a88b0d12ae24341bb81ff038a27342d38293062215dc70f8d4a85271f5c4ac891f1262255c4868b4b15ce33942c98591235e0a4c6a545a78fae254458685a7139a1e4468791ae814f10ec27a87c1221a17dc05380188c7731740de45d1943225fc2b48a088573174450c41c58ef61d0a0dfc4f5152d06f604d80e91546054411a81bd0cea1c540238a77282906f604d80e9154642ac01d8039063e0d742c2858d018e346c0078a23088219a426d819b012e34848548477037e1f020a8cbd309221d4434e8aa31f8903a604d8aef01d1050e0f686fb0d8d03a604d815101d2003431d8519037a20cc59887bb0cea1a0422381c5007a479467e8c8f0285071614d800d001200dc1c487630a7506f631d851901d20a6c0068151013606f434084470572050c8f28037018a1d8ca7a832882870a6c0a08143038a19c215cc63b0a3203a4006809b037a1a042238151046a19d498086830536002494a832d0572479401b87630a760de43a189d10fae255c486877b20b2166c68f477b98da0c444818e0b1a950ae6196863b0a3203a4006809b037a1a04223823502a219d438a930100124a540a082230ce2342c3908b950ef613ac4e887d712b224c43b689cc837b03a414d8151013606f415c91e5006e03143b18329029219aa15cc29b0282050c33581c5972a0c8a0dec63b01361464074800d02a21dfc22387c1001208d40de81c520b20d5c15c904f0b3613ec8f28ef310fa11e20e2d301065a0b2c14d9295038a323c8f280370ec615641bc89d118da1f5c188895b109a240c5de8a5092072e4c4e541c5853606548b68763048e36ec5ca81c5223506f60068009046a026c1c98c850c9619240b881bd08b6342c7ae463b98ba03a2190d08d120503a6551823502a2026c07486750e2a1a0c85588850302) (ReplayFast.packedGroup 6 0x97436b876e8ecb18840ca831e8e47163439185508eb318548b0474593ae30cc4ee45db865a3a622ecc87d1529160656f81770059131e30a8dbc88d3111c338440587a20f5c8e591ed044e039c1ba42f998f227c214ec6850b0101fe3f384c70fc5011e03f80470b8a207420241038e461632064c197002e074202cc9411e15011e2e28b1b008e01347994047808e144c2e28599212e4f4c02385c5163601fc786829d0a2616645409097019230e41fd803d001e4c840818d0d0bee11a42e2829d0a26011c2cc8a8112ba01fc58d81030bf220841b785f709d60164786875902162c3c2c2853d1d82296405787b705f225044a3890b165224c42ed85d90e421ae472282570ee22732064c0370eae032400786250e891d8600b8f5a8eb3293451a8a530dc61d622ecc6251c8e1b3c88b89af13ba176451b4759936e279451a8a53147e519c88b474f9eae46823a5ca3716f62902064c0370e9603223a2c029004e255438f849328e104c634891e0814752044d1404780fe144c2cc85c516363c3414e85850e2a30e443e8047007213d426e85f50bee11dc41080dd0262028c7994743a06e38a239ac6770c2a3d4a391c4dd07e235da387c761021a2032382c2ef1a251b0e0b9904c8d3b42447ed463d8f921abc56693308bb7176c520463b886e0fe22f4c9b3136a34bc4dc45df871a1d5c40545db947a26c44ef9469145d17668598c670d9e163c36290970b0e122c36145a7902a378203fc5c500fe144c2cc858520fe518c2d345d59e66174681b85388b4f0164a4a457f84ee05d40eb45598c3605c4325454d966600b43f582230c950c6618c8ac50fd514c603d82c88a4b0ba48cb44e987a6527c1eb44c799be3cea18dcf670fcd01fe03f831b09d2175426385991a1a18742898a810b0e1df4086831315b513a63a7861d0baa057c38785de883f17542a643df80b6154a18dc07f0baa144c5b18b1b28c6042c222844315b2016c85e8cf880ff144c03f85990b8a2c6c54090971a1a04342238b71201d01fe03f85130b8a0c6c26383df0b320a7426c858487bf1d1440283df103e107a26cc61506ba21f43248bb31529131e2e2807f0a26166458d85851dfe1df44049167101a20743ac87fb1a5a17da20fc80d0a9a107c30f8ada883f20341ca854d049e111c33743df807215fa18dc5990a6213a4189c641008d0a76409873480ff01fc14e8745098d0a7628985c5053a395c2cc8513210a14e214ec5c5053a144c61c80471dfe309c38a426b869e09ac1e742af86923a7214fc61508222a6214ec5c502be144c2cc8b1b0b0a2aa4062803d06ba188418d4269832e49120e2d1cb0645016602c841f0d0239e2053c43708dd0166484805880b7344424a8d770052446202cc41f00b6144c02c861d0e9e029c13485d90bb6071401e934b09b237b422086c684d31d3c30e8d0d0a9a0c4c223900f0cd241841278fc0838b0164053841f0a262a9c3a7861d0bb2176c49e81c50a825144027878c814f107c03fc513154e368c3a5829d0a4a003c8cf886080b3107c02d851315c6029c30a86750f6601fc1348411053e15346bb934b06ee0164336803707be439a14fc5d90bb60dda134c5131ea619348bf82af028a1504027829e80ff144c20f86150f6619d4961881721560a7400784111ea619343248e0d22fe06e487985411fae2ecc03f40a7883e2dbc0538c3915c6107c28985e904d21564a18800b001a187c3d9901905d60a7a134cc39014e3bfc20f85d90bb64d2c2d39308814f107c5b78c391dfe2b8c20f85130bd217440af94310c3e029c13445d195c630e42f48513083e4b0c77f85d90bb64d2c2d38b690ba117a63dc80471eca1c522e8d1a30865169e2d085a321021c5402384328b03065c3374217852a0e2c1aa8217065115fe406810d1aee16342bcc3f11b0515de22386688a9b1d642a645638c3e1eca2afc7451591107e40c841e8ab30fa4a1845258a26149229dd3250e4514962ec875509221c3c2c686232a1d01c6038853e89e7144c83a807b05da41041768a69008e1f02271c9c10983158c4e2441f883e1304292883d0eaa42f2260c5c51709110677f863d0d99107e289841f0bb220142708704883f144c2cc8c390b8a43ea1fbcf650c210f6e2ec8b7480b716642e2805b117a2b8a1c9c81b23a90e463a9903886ef111c2194321904a0fda149c35d07e210ca11ac09b06ee011a0fcc7530d990716006803d088e1d6c6dc418185da24d20afc39122cd05468d783a6814f1d642208668812b017404d88190b8a016c5ba90bc80bb026c04380a70c3e188430e805d018a04540af405d81362bbc0a8809b014e185431087af0f5a021c2e085c310662cc40c08681003a43fc04a8eb1018e2f9c01e805d19fe33a20c0cb2702a3021c2e1809b02a21a0405387af1d62031c01e8dfd010e026c05386150c3a16e41968181252a4c040fc4181904a16748e28abd16d1054604d80a70c3a188430f80870b82170c0a8844703022dc45ca866e8303060401e866f001e09245c64181a5d6093462c41518136021c05381c502a2170c30e86210c3e1ebc3dd87c1104a003c01e80c716d237f4716849508f2413c62f40a78136029c654818082bf00dc007829d02bd07be5f5803c8303021c2e38087030215fc28c851f0f62026c2e181ef154506060538181010e)))) (q (q (ReplayFast.packedGroup 6 0x188c25d83eb186a00b240ac515082215047ab864e90270b8c757480d808e274a405c3131871202678c8c3c900b1b8c9a145778af23a5c1ae85768ff726fc83689d08eb70ca4191810d1fa11d5e42789bc8eab13f45c8803923091d1680a93bb16fd1c3e089855089bb14442aa85510226137234cc4f1230917162c78ef48abf0a6c5e2450ba8ca00b227ec5111d022b82278c03902262e4464044dda30a024429e800b0b6a1072025c5110a7e48e4025800b15c24d342aa449b90623772038c51700e111ce37290b6885305843718f18883f0d7424a43df886e102c239439389fa0e4c3a384bd0f2d04a63d787b107f1022667a808902521a640014395827e00b2001c047000504a604482ef002e04a401c808d0246381486a8395001a443a1cac2ef0252048c6a68077011a022400b80391eb6142c0ba84fb005904a61778129025e3532094c08905de005c03d806f00ee027418d9479025211d421a8096863700340b58df9178200f404b8439221904a6a3c840723da00b413a831a81130bbc00b868522660e54044803d087604a423b847500f601bca3c84db0816357c5b9809681131a141778017226602240888123001e353421b807708ee11d425a83dba3da0a0c0164395832e09bc0ea4393887613c4239431b863606840ea431b807600dc13781d516e20f3a094c2ef002e353423b8475025212d418cd1ed249600b2148c29114590abe0058096845b242c7ba8b290c0a32bc552808f055d082626d84e70bf9070603e82ed234a02c20b2c8250fca45dc3f1415f9aa6026a09ec2950586416c03e91728267185433a831f098d04764de90b3134503d60a587b10f5e0c7c33587530d723b0c01e405393a2144c02985a317e6161409984290b46011c61c8e2910fa12bc204903701be013401c803b238a45a418c907c80a7014c07a811d0e22294a08ec0f500a6170408e8711265504767868133264503d64e78053074216e402380f514ae2924527811d146d03d602985c102660e6c02981330b8216e407a94dd02660e8408e8304826720b42ce813c823b1f343928c291cb618143688b6512c625844b28d15121a246c498863120ce2b543b681ad041213147d2822d0b51040e1fd861080a7273c029810313a2171c2e085b9023a33144b1884926061edc52c856f016617ac099411d8b82011c98d8f0d01e9040e4e88053139e185408185b9008e047405985eb0b82171c07a8da112c62124099c7b726060b2c83c8f17277a005c52f411d94b21edc49f8b0d1b42274a081c51324ca168c91b88d7083249a418980bf0a99014e0298103149a28642ae85c1144d040e4e880530b82508c08189cf060a011c3e885b90c0a1b4407a8da10e4a396c68a896312c225945b2890d123624c453386310d5e1ac43b681ad0412126c09a8457098a042e2778165110623aa081c9c7139e014c2e083050b72181436880f518521f34392896316ca24341658a590c620a5487040f5808e49d2029c05311ae2742029c9d10b32014c28985b9008e48dc1fd88f113a5014e18d8610808f03d402985c51032011c04d83db0eb60e4c01e40f581ea39e402940f580a6011c2e2809b0abe27340238053013642b404a85c50642157c40c88050e4203d408186830cea042c9808681137e42745d08957133226544c7890d1865042e3fd8a188207014c023809b012a17142af8819100a1c844ec90ad13c2278c36987bb13c61a0c33a868103823d043a240f580a61714023809b012a42b419089d080a7273c08185c500a6444c02980f481f305ec32540f5808e372c2e28b61102a00f40888b6280a7040c0298821007603d401c839501f103d624887550b8a2b5c5518d470b1a381ca874053820603d440e882110262fa42e28053008e372c28c8b631a22124c4e889bf137a0cc4085803d0eae33e41bc8b71048a04745948891213a163c3678587288e453a08ec8c9128223d408e87b6821714642e2808d02164c0c2c389410b1e246208ec2cb14b2478c0e7808b234d03d602385c5101a146453c8ea6819b03d4066811c8207273c2e283df083e040c40681331009040e1ef815f0b8a20345b081030079107e1ef8ab1101a50245b043df939620340af84dd07be20742e2841f0e1e00f42e28ac31a51107e1ef8821083e00f40858b6289bb20340af83df018a00f498a84391016202440e804704b2011c98a842509ba10e4a57858f18de255c48a89c30ace312c502481b931a0b7c4b848178dd23ee2408cf3d195520262e2881710122d8408194089013205c408815f0b8a20242ce8fa7007a136c2fa48098b8a20242ce810d25f22af4698481790262742405c4452629057e2e2815f101620566168b608eb71d6c4024811808e4caa391c4ef0c87098445188ea82bf057c4e743df8a321714391415f9016204c410881d02be27441ef89cd13964cec36989c90c162044489864290232ca457d8dad08f633621efc5190076171464383de8d3b1854929415f939620744e688211026202c98a842513a2057c6258913122e2ca44a3869d0f6e0a5452c415f8b8a057c4e4480d938a011c1da469d8b8a31bc697858f065a1a72405c04729d520063418c228ff727fc50e47c987e2111a3c8c70b0f2d040e28c8111021a040c583478f9e123244828478d816a0c3a3bec62112711dee0b98aa28daf) (q (ReplayFast.packedGroup 6 0x3b4a125c24b13092ef637583431f0d2ece3dd8fc90f7d2ebe30d924c9757065457a4ab3853248c4427433590460cd43df44dd8aa2155426e8113230a14fa411cec70cf6208c559809a97432fc42d68cb71c4d2e564e1896d172715a44e04b8d9332263c964899291231a0421e889097171b44617892f109242e491d89b7134a2e2c1fd8f4897171fbc61c805c91bf077c44c88df034d2e16097883507b12dd63448b8a96df1044327484f909e19a2591c29716452da61748ee696c3011c51c45b3a07e16cc7ab816489b33acc26c8d0b0b111a76221869c9697003430d8f009693103c0164b3f8c2a31d222dc45b250d2cee1768ed6965b0fa442e4b23852a0a649b2917884ff0f4c1ec824504fd2c7600686211be12c3e18f866d1be24d2c88a475da00e0aa480682ad051a0cfc7bc47298e521d743b649e580722792583c29506512bee3fa8bab118d1de67ab877895cf01e4077853c95c70bb403d80ac95b311140748c80873b28245068a0307fe2812086c329064604341ce4acd85ea354a564c7870a7a3a0c9d64ac58a3e2c72561c1f51d512aee39d83810fe9253641a894c8a2f145c28a800f0f5a280620b8130936b10dc204846e8ea725fc2b28a2684ab00f40cc88070ea609524c0c5cd1fc5238e31081991b7619aa458c61f088622a62a885c91107155444185508ccf3ed49d34441891e199c4c084410a2e1454288800f1cfe05cc50586771d4911063338981091e48f450584411cfd199e24786670cee3ed428884408f0f45fc9084777820a17da333c48f0cce48f42208fb48e1f14f43a78fec8e07192c324817b16751aee03e85af0a79110630a8c3715561102333c5170a2a14440078fb502e63a92247d3db0a32123a332c9850e4a25f2247d3db091e17042a845a7844a05fa2adc0e9086507f633c81fc88831c3c22040518f620142247d3db087a238c4c088b11435111e2238a1b04ca52bc5084447888e09942b394af1401111e505855b295e28a20e1c1c307b111063d88297246215521e0c115197907f630a9196827b0b8c09e81b7097a12fc0fe83c106c60b040b5848e878304f40db84bd097e07f463f84b905c611041e0800d032a05ac31081530a161c5435d85390a2219ac3388685088e4ad41e5450b8cfe09ec0e7448f801e145429c4441827a0b8c16182c100ea05ac1e0c00f027a14540db82b7897a12fc29c41b785c637148f6850a827b0b8c14b8299027a003c0db848f0882104425e8f6f063201ec15b83c08883123c09e81b705320a5c3d7800f0f620b8c63f871504f6110425984bf0c76150403d82b720551106247813d036e31fc38a827b1ede0a6414b87af001e1ec417191ed063200b403d857f003610dc31d866905261ddc220448f827a06dc14c82970f5e003c3d882e3165a169c63f8cdf091e1c6418c822500f61c6413a81d7039e006c0cb84370c7619a41ae80470ec5169e1718411097a337c38c8319044a01ec1e0413d852a0b8c33f86790b4e12f4332813d19be40dc18c413d936a04f2332c6850cf212f420e867f0e2a40946b4813d0cc601ec00d813e8b4f169c247c4bf091d169e33c867f0f620b8c2d3871519be0c6403d87870a71169e3428299052e04f403e807b005a006c09f86652249123e3d8853888830f640838404836f04f415b82970f6201f4541807b00ea1874171800f078206dc016827503ae006c21b863b0d7219a21e0c4bd081200b400d8bc2836f18741c887b1005612cc81383f90c76199c00d81d2827b18741e08441072204f48cc81b688d312f42a044418f62145c24741b785c6463c9eb8c410e3e1cf4813413d87820b8c8c7861d0dfa2a0c6ec870319ae2f3c1648c69027a1ec414c800f202e150420483e9088219b43a881b721da047c078810d079d0f06171918f08d20f0445485a7150637643818cd7059203c409e81c3079e04341cf48a98cf219fc171918f0c3a38ac38f84bd0a822aac3d8848f8a2a469c8be44698cf21a1433f82e3231e187401d8753032e123c715871f097a150428a851108d1123e8c7861d0e06335c5e787b10ce23cdc2a043c18cfe19e455d82e3007a1d445618a831bb20f045e780dd18d22d2414c800f091e22a2561c6790cfe0b8c8c78e2b0e3e409c25e917d0a822b060b58abf8a2e14540074abb85c6463c08f8a83063238ac25e8542956302e42c54aa9a3960e241ea4aa7905a2c641e94aa1887636ba54cc29d00792a5e10a827e87df0fbc006802b097a45e248cc01712312a0603d8e268ffb04942fb47f9a2fe41d218dc4350635149617480170d2205e42928df90ff21ff45ed4021a2fe008253bc67b0d0613b2534c2ef167d288e30b86fd0fc6192425d8f6893ff2a1c41282a11fea026429187bf05ee1a0c04d45b38b661f9a494c2a1065e0a944ff8929181927fe8858a1293cb00ec1ce49b580fa2a0a4aec56913d925264e58c33138d24f668e8a12868f1b841a38d2492730de459149198a021a5c23b49098302026a481c5ad1d091ad691086b491e316ac68448d7887a44346af83ed1b0622463368a7904a23af218dc01705d20234045831b001d2216046808b03de003a441c54f022610ca387c29717de48c43874861887a30fc76a84db0efd217630a8ded109f4604336483d803211e2418ce611cda023456846f790661bda40ccf5701de) (ReplayFast.packedGroup 6 0x1b3c06e80c726550376393895912a224c4586876d0fe64f6c27585b91861031e9f586cf0faa3c2406385911385031e06589c50aba3a7205ecf43143101ce3808d0b1ee61464a5785c100e6161c249936a817325cc6c589e680e7013c01087011a16021c0238f730dfa1bd436785190b82161c06e85f900e620da041c16d28e501ce28c85c10b0e011c6c285531d661afc2a885f709d6118c84382cb05de4e449cd8e851b1636cc5d1807313d226ec19b90150a5e313a039d48d13be1c9c58440218dea1c046858f730dfe008404184910d7201cc05c85190b8229e42c385031a7902e601e8199017901ce04186b9092201cc010800d0e02342c7b986ff0dea185c09085c722de1464263814101722b745ed8c950cd102e633b920c810701cc010804f0e02342c0438617295e020c05c86cd1cca02f401c91c9088d02f600684c681731d443ba803c810707c40fc407380421c046858f730c2e144ca4380731562038a039c7011a16144ca43802122de1af401e81990a72185c189864701ea054a010c701010e3dcc0418021001e01cc79940218a26124c20880208107013c3808d0b0106003c2498373088d020e3808d0b0a42521c7b980bd009e162c35c86f5010e185c05e8d0b0a42161c2e385c1007a011c29087b304d2528a027c7011a16021c7b986fd0c2e020c004800b0a4202f42c39487159217042e3809b0cea320c1bb87b31bc6013c41985eb06de03c2041c7011a16185c041800f0a3e425c24992d11592026c33a81bd03f1020e04380471ee61bfc05c8083052e05cc82a82ed05ce0e5c063809b00fa3cca063c173052e185c3d9867511c633dc28980ef1a8a024c14c8121022d02e63808d0b010e3dcc37f86170ebe02e4799809b0cea03d43d9858301c61d448f3831e81071c046858f730c2e020c2898519013619d4077858909221ae42bb8c891bda031c0a0803d17b6048464a40ef8b8e170c2be80e3807a201c0fc40838e02342c7b9858b0b0e521c8b786b90b72170401e80c70136429c0418f32818f00340cc813281073dcc072805f0e02342ca438087008e1bfc37e86f50d9e020c74285030bfe20cc4e980c7137244a44d340c79ebe330418b874513a1021e04380c70129021e0438f73017e011c38085c11a16171c2e1803d03e603bc2498a9b2506038c52a8a2d0aba3ccc50f40e3810e171c2e18f73017e1c04685803d01de124c54d81f32506170437e85b901c6294c515855d1e662872077cbf716822b2c56b40e38d9e124c35e8a9b06560ca41bc912c818f3dcc05f87010a2645fc2c584930d7a2a6c19492831b61021e7b980bf018e2b0c07780470dfa1bd43808573010e1bfc8e5883716d9031e7b980bf158a2a6c38093b3018e003c7ab80ed0a422eb2063d3b3154612442c680e3018e00b4240800e8d831b6c2fc40a78816029a293c12f0bed0a6601e8751179909163d287a10faa149c31741c1848a4822038c07b05da00740e08c5715c6041403886c1012e24ec14c84191ee22ed416246c18a221b045d4407195c60bb462b810500e23a8c04b435b9c260d6c54e8cd70fc51d963468ff48ec701fc2d18e2900f23aea045c08b1d611b0617690750be2315a34aceb10cbe36d2332c44311050a161b083ce80bb199434a882f0f8a0a1402e466580ba01fc38a89530cc916c65ff85b11825199602e87c1050b0bd417582848b6316e464f45799d2618d22b1ca4b1472295c3608aa486432b44337431792da268c16789be8573017458a8acd050b3ccc61c8599180d059628c808d1649017602e815f85ea057a07fc89116e5017602e80e995de026a02ec0e9008e017403f8bf102ca274c980831713a20ae4602828501fe019c72782cf0e890c5e4bf831713050ae64f68a1f13b20ae41bd8afa862f2614332896f226a25c2142c9a71ce244dc4dd416585e2057a07fc75715f626f2074cb15013503863d78081852e2aca03fc59d10462fcc04d804700ba02044128afd0f7e2ea4179807e816727344a489c081032094070808100162fcc04d87e301d219d430a80b30b622ccc3de841f02ca0bda074c82317e6026c023808101c2017403f88010a421f8c3f382270fb60e642dc86cf295e2e946c740e197e6026c4138de3172902064118bf30136011c02e80ff1d6202047908a6f104e2cc466f87e71712325c64787b30a3e003c07086810f66147c67b8a9f25a2170c6dd831681c343f4040cbf301363ac407f804700ba020433a80e11666325c2a687eb0c961ecc3bd8cd481c32fcc04d80810cea3ac4023805d01c203a419040e197e603fc04080e1001a026c33a94af104a378c142416590462fcc04d804702ca0386551858b01c2209473741658cea00345d7816d0eca0654569813122da117c3b181ff03a102064118bf3008e0174040882500fd020641180810052337c16d408181fe2fcc04d804700ba325c040800f0a3e158a040cbf30102026c07f804700ba325c55c91cd005a059441284b9021103fe91f882317e6026c02384b301fe19d438c82271f8d03fe07f85791d2e107a149c4431b0503fe270876301fe00dc7588292857f03ac11182bf06d92fce5f487438e8618425f8c047252a1f445f4c82517cf0fdc04a4be5849e067a214c2cd14fa0d04214895697a700e409385cd23252f3e27689de978b25dc4fd4bc39192))) (q (q (ReplayFast.packedGroup 6 0x1d6c086824f0cd50fde1fb809a958b003c1614abb808e268255cca8f10192ace3d6851d0cd219ac2229094951f273439289ca94ef187c310800e82370dfc08d922c94d70cbc5b541f783ee290a463c0d3113518e62d786390a7d20560238f4c9017397c5204805939a272c62589c88a37146c2a885550b9a3062400c4011b2508d633a8de88253187467b902d0102124c221823502511ea639e86c68eab1f3439290668db30d8c35fc07305811ad61728bc68ac70b240bd8db10a7e0b0c208902c85930b142b182c88d2b01ac0008efc8cbf318c04a45b7837a44ec3cb45638f5e2054816436999ae0da42b145af8c361ea22b1c5b719ae2ccc0bd8563058e1ebc5b7902c8ac7335c0bd85b7166614dc32786d90f510fd604a89bc85d705dc0e840a18a2202840b282eb07ea178c2d585af15c232043568f350a7d0fd60b280a11dea32fc1fa83e9083a00a487c947916c50fd60508cbf0a2215442aa83ab8b9a4612175c51101420bac2a885550b9a0fd48c28a6a85d71eec17585111e710bae3dd81650a2202841d583e91e6e1d54014865f05d50eae3dd81650a2202840258d790cbe110c175d0f9215d059628880a102ca1eec3df880105d616ac34f83f50cbe0eaa1fac5110aa215542e691851832107429f41658a2202840b285510aaa17342f19185197d059641280471e9a0594288831f205a158c1fa8cbe8ac70c7c81685110b56107429f83f59572003a0b2c16518710eae221925282cb14440508f3707d216ac25a902d02ca17241fa87b282cb144435d8f8315c2392c2fb40a181422ea41768ba702ca144483a8ea300f617c42f185ab208a3cdc64041658142059459d809a82cb025404d804702ca274a18dc7ad0d2905960508ba71752096c4df80470eae1a0c41280b9137a273404c89c7138226243fd89d11386097c55886e30802316c4ab895112b61cb4397890d116a213431783ab0f4e033418540a181420c6c0b2882521b220345f489a314ee26f20b2c31b0142096c02381650d063d320b2c0a1139a011c0b289bd0eae4e44a4689fd147226ec40289a082cb02844e689d102ca1f1c4e389bf131210a44d14165808e1464050831b0d3e1a544e889fd147226ec4d0834102c2158ca0a85c102ca367c35a431b9fea2744023851901422c9c7fa87c121d21afc40589c713a61f1c18d89be90174c047a6831f0c3a505235fc2cb139a26f49c886bf118e1b8c54746bf92ae22b46bd40a18a32202c3e086bf0c2a22a418f8445155e17045b180a1013e17dc7998d0b17c63d4a35fc5c10d7e166404d480b901619d404d43158b96154418a91929007094c4014ab18dc64272557cbed0a052ab655789a28d2737fc58746598ad226aa2e2c5671351126e27689a680e3271c4e5807117e2370457789c90c0a25b457686931382130424d891312c216c4406449b92162ca431787d507f61712038cbf11b82271c03890f5137e3b9418dc2f513120bb418d4071938e2fc46e0849b137e39640388989063714cc4d140ad886a10e400b831b015a02bc037812502d62f0401e423d8cb208f432a4aab86fe3d62084c02909fe12ec0844a9d906a09ec54e4a9f8dc22ffc8008eeb18252a76280914a903f1aa48bf4781824e20d43c084ff155113de27b847682fb207c0be4a6f8f2a35643b34a6b8b5632fa52cc83515a23ffc568803d04e61e522adc9a50aa9142e0b5850a811726942aa8551011a022c2ad49a58f5a29ac28e488588861114442497f95a21e5a458c35f23da104c458497384f200b239ccb870e723f4a4b7c6790005252633f9152927704bc41a8a688c5b18b47cb49298d023fd246bc2bd02f6191c458d17f0a852246325870302f605cc06e48279b22003a400cf830a223bd435d810908cf12d423347f99066378a2ddc5bb16851f4621e94888f53186400745338a6629ea0e5c15b0396114a3d2c7cf1379040e3e787ef0fa23d7c3d1879f0206168c3f5832d150e27542898e2928a21ea424582d10f491ea602f94511d32122c3d2c2db1349040e54389d50d9e008454189dd214e25bc16e87b71282242c081862e8f43134c119885e8ef72d4400c8de3187e1a0421e847511ae179c64045358a6a05cc55f47758b9a02345ae46bd8e761af23a8c45929d10cf6373833d02c63c42394c37f19b51c0639786bd86fa1fd231ec5b90a9e4fcc3f945eb808e1f422bbc28d00ca0aa20e5c7a10f4a1ea40e5457394b22d4a29dc61f0c4251e21fac65f07e914867b987028a3f20846b044c79c4e16b403c907b16661e1c2ac8858890314f483d885888cf140c26b85c91901118e353863c889f0e8449444478c061ca21bbc7d30a750dce55f8ac881bb2afc06e436f801a2eba194c7cf157502f614b80bc863f146c45840bb8a261fe2049c46700fd01d6793807e801f01d400740858176003a036c06d001d01be037800e809b0134007405780ae003a01fc03f001d002e00580848123002c04940098012024204bc009012d0a161718284838301e42d78bb682672a6c5cc4121801a113a07acaad012503be02f80e38b1e150a06ec5af1591031e6bf89be817b05cc0a9408795563624007407387b207041e940219ee6013c03980211e1a429c333402180e6013c37a80bd009e273c039804f00421bf40438f730e0253840238d0b0172031c02381c6818f) (ReplayFast.packedGroup 6 0xcdc3ec84ab002a2d9c144827d05aa0a9c69a892705a6081a022c4f91ab21e6c6ad877880832d9c1448337055600544538b290f9642cc3ec84ab01b201843148045008221044938879116e1aac11a4207965242cc01288a70f960a2445b81b30d561e0a020cb6705120cdc1558b290f961f64297804080d70a8424d8dcc80832d9c144833705561f2c4538b292166081c18780411d5603ec3ec80d9196601ac16b8df4893726fc49d948080d700944e7404596ce0a2419b82ab16521f2c3ec80d90b1e42cc02f8cb3004a229c29480450936081c755830f01f602d443b886d00d60b5c744449b808a14a428280d90b1e12ac02f884110de01ac16b853d143501865b38289066e0aac59487cb0fb2036485984ab196600940308529008a126c03582d7146a227c74e449b96521f2c19b87d9216612ac02388a7051221ac43788731082227c1038eab14720e061878383016901865b38289066e0aac59487cb0fb2036485984ab1966009445b838105ae018451a8f8d19250e061448b29216637043538b67066e0aac4e38b290f960cdc3ec80d9216612ac4538289113e114c420885b10f221bc44c86950bba078200ac0150a462ca43e583370fb242cc2558f0716ce0e0424d82d52925126e1c085df165242cc37187cb066e1f647838d2f114e126a1c0c30105422ca401280470ed242cc36786e30f960cdc3ec858f002a148c5b38289146a4e6c4b788611d11005659480250ef6011c3b48a1b0f1e224c43987cb1b2e295419b87d92166229c5b38289002a194c155852900ca177445b838106151dee59480470ed242cc37187cb1e0e0cdc69787d9114e177c3bd8a1f002a126e32980d11fee126c09a8fd5112d194e59490b30dc61f2c19b87d909563c1c69788a70512210442d82cf10f2220444c88b702ce126c02486528ef7177c59490b30dc61f2c19b87d909563c1c69788a716ce0a246cb878f10b621cc44988810936177415382d502ce0004329c13528fd177659487cb1b2e0cdc3ec90b3114e0a242948065116e02d407d85dc8bbf2ca43e58337008e1f6485984ab1e0e34bc4538b67051232cc15582d701b2210442d887910de226434a852900ca22dc2ee89d307030e041c18e8d0f1917763c18ff312ce3a3209cc1390f05126e3e5833705120c2c7fb823702710bc62e588210bbe20842ee8faf00790b4e2948e9c859f084490f8062804b0094406423586120c3c07d8e3a804b009441982350f7e0bc42764025846a00945b38b29066e27dc8598d2f0dc61b3c4fa89f10c2e0b3c1658d2709d90b3e1508aeb02aa192c347849a846b00944df8235105e2d9c19b828919e2377479682a1155a262211ac2350136194c1678f1514250b3e329823501362d9c5949469143219ec6fb8cf112ea0b3c16989908ca708d404d8b290ef651a45b3865310661ef433d89cc8ef708d4419809b16ce194c85182a119d619ec34193508ca70cdc14482cb05e20bcc57582a7059e055403389790cea18545ed87f90f5108d604d802516ce2ca419b8289054227b411a946913ee19ec41787c505960a9c4a28067131a1dec4b842358136194c5b38b29066e0c044f88e190c2a2bbc4fb90b31a5e1b3c4fa82350c9605547778cb3273e0b2c6b547a995ba003459642cf866e0a241538aeb0542251470b8c0c804b0a245948f951ade1b3c453837b0f06076416780250c5237043d48ff301a212ac7558e9c8f53148c04d845d8c3a1ea2012c2cf0ed22ca47ca88a706f63fcc0688d6f09561b3c1448eab16ce1174575885b02aa249437886a71b8238dc01288fb8a46026a012cb291ade0a24453837b1d563e542558ff301a2009447d8a9f96523e54453837b1fe603446b784ab0b29117616782cb059a1174651899488bb0b3c16590c2859f2ca47ca88a706f63fcc0688d6f09561e0c1448eab16ce1f2c19b845d0082216c42b8a71110222644368873139a29f454f8cb3059e01ac29480b5005e3a3445b4a9f826a059c7ca80d105420c040d19339214a04e44b3c02f0169117615382ab059a04d44e6885b14fa1172430c05f0556055445c86510c2e40da3bdc6831cb237dc72640638c56018a071c0e317f11d964168de08ec709cc41a812f170a0f5c7ab92248e370cc462743dd87ba00f22b1c5370ac519ae6388aff022600222f9c6491ea61c6a2c1c677000515f603e8b32851f0a3c433445d9102059a1cbc6e321750dc62cc80c5188d0a6642c853e83031b7c54f41518446328207ac9cd0136013c0c0877b00323e0c3408de30cbe274c0a88721151e187433580951fd20e5c3d980f50332479c14c83710b0615f423c85f3022d054604d804f03021dec7c189d313a2031c04a89bd0eae080c4b089671652213422e8ab10662054205cc0950171013e774804f0ec60bdc6b5404f8ec600643b289d3018e013c547809b012a21844de875719c625844b38b29109a273422e89d1066234bc1d3825f13312186346861510c1013e3468617156a05cc027864a956b1a3404d865f1a6d242627d841508f11d8e48489d3012a360239fc05f0a8503fe340851101fd197e39f902c82e305c401645158a2a14f429c807915062ad2308c61d0b46144c85387630cbe1844541948507d62a6a566c07b0ac52b2e33a8ecd04692b2642c853c8eb70fec61c41498cda0524427424f8646)) (q (ReplayFast.packedGroup 6 0xcb405d80ab008e404c4e880570006025c627832d0176066c2b880dc8337404c4e880570006025c627832d017633ec6e540bb82ba47c204bc12f0b1e408c023856f1b96170467d80ba80af1f1c4064003800604bc02b809723e223c48f6409780ae025c41a8003008e03766e580bb825e03748f682d70fa202ec7a640dd89f6166c2fb40bb825e0b9416082c302f605cc0378ea10a3a1864203843509f60fe425885f680af000c02b80ab8b82372a04bc00305ca04bc05580570176273481186d91b95015e0978feb00f647c435a835f02260abc903809700ad02ee3b480ab05ca04bc04480bb23da13ec2cd85fe817709f4039827f07a650748aa40ab800604bc04482e50bfa06c427d91ed0d7d000e172812f0006140441a81b120461d8c9684003825e022414a89bd01761f2c055902d0f621ebc17289cd01ba000c32f8677138e1b8c0df89d303361c8433182090486091c12b83cf06f24f0c401839f1f9e02bc08a858f08da17da123c9d3139a05743d887af0ede24ac6e58b0d19f618f473042438dc60cb48f687d719ca101c4ab81ad0c762434244908d1395082639089cd138e1b8c8248253048e272c1e78605065a08248f6419b939a022432f8677138e1b8c8168437052e1ec43d782e50ce2066c124924104861b1c1e789cb065a47b430287250413118c203847b0c7506fe4108faf0b9e40d4104803c80071f4c40a80dd205a1ebc3da840b0006192206ec12f0fa640b43d887af01120b9406e91ed06be0acc15a8f5709f6101c25981bf0162147c1fc8f4d08ca193206ec12f0fa640b414a808905ca1ed413e882101ba06fc7a685091a16121c0148c96837f40b43d887af0cbe19dc38f8407096618ea06ec2e5011204bc13e88210fa640b414b82950f621ebc11083cf2786490406e840b07d23d34338865f100611ac05740dd8fa61ed406e8f4d0b063d4a06ec4370e6a18ec33886b90e2902ee04482e513a20d8c097882d1186172a055c0bb205a0a543d882e5025e03748f68361056a02ac88c859b037d172e3f2827d87b2088413f415da05a1ec403d827c81bb40b414a80890f6a15bc7d480dd133e266c0ae85090052166c2438c9682bb05744ca4509881614220aec991008e26841ff89970fa20572284c7af0b06192401085f28177022417280bb132215744c9812f05ae267c3c190231336172c4d087d10b82265c2fb83ff09f626548f685088b9720842e585f88f07022455d808905ca02ec4c8855d13261b644cd82d7133e1f442cd8d0b132e47b41ff899502f60b0236cc50124ee1d8c75e42d7825e0224172882d05ae1b6206ec0dd0a022b1c93b4223825e408a05dc2e500f647c416282230175005613d88350a02348c5688127002a1dee72085fc8ac705ec2b1864e8ef317245454705887a1a144d28a788d571a1421e808a8d2b105c2d7853e87ef20941fb42998c36186414c41418cee185421e8b730cda11bc5ed814109b6147444143e18e620ec41f08b12816f07d40f680c1016e122401641238246450438241d7879207540eb81950305194e04a82028c5719341f48adc8bdf250449f8b29161a34945fd8d6c8bbf1eb428e81410c9517762d588e8862b208418a452f86d2150420c84111ed6499a294c5172479146e28b8e84893709ec24d45058d2205e416087af1bbd13a62d7864c89370bbc8824085810a00b2170c30f05c111762c784bf18e631521c0c68b17010c3e56090f085c301ec8788175240d0b5e2ce902285a7110c28d42cf825e315a155c6f508b909f6204853e846b33cc130420794ae4d243a541e18b8e161a07cc61701f106ce0008f2282cf003c29e4139a05a06da07dc1270bde46dc98540dd85ca2e12068c2e3172d02d613a802c80c300b48bf8b5a80931924325841902da05dc06e802c80830d6c66e402f8e2e1c2ca504015953a3d5c8114001808e274c000801516521f2c19b802f0fb22d9c1508dd300c208d2000cb290f960cdc012802f0fb22d9c0d1800114ce34d2000cb2921661f2c19b87d90956010410888a7051221041678879000100565948025005e42cc3e583370fb212ac0208211002a229c14489f906f61e0c7f9813501a2216c4208a71124a23e402488b71c3a2a7a024c2110c561aac378402f802a012413e8041114e2ca43e5833721661f6410884ab016a03ec3c18135005e058449386ab00822ca485987cb066e1f64255821114e20a2416988b6805f2ca485987cb066e1f64255804105120b3c01788b681f7010459490b30f960cdc3ec84ab042209f402480b5108222cc437802501320e845b3828903660b3c17082a7116e14a47c240b5804a005452688a716ce1f2c19b87d305120a8418080cb01a234d418582cb106a04bc1bc84e880930e844538b6716521f2c19b82890fb20aac10380d11a6a0c2c1bc806a800322dc0178001026a0e04184402f80822ca485982110f960cdc3ec84ab10b6226442b887f108221e4453828902ce2a940f08049016a00bc07d8138840f010459490b30f960cdc3ec84ab042229c4155827d114e0a241508835025e01841678207116e373453483790f0604d4169ce1d1d390aae00a89cc84fb00944e78b6716521f2c19b87d900c2520411acd35040f1f2c144804116520cdc3ec90b309560b3c45b821116ce0b4c153406180822ca485982110f96) (ReplayFast.packedGroup 6 0x176049805d012a011c4e980931b8235bc4a88b0d12ae2454486809b054202cc8c8837707fe441a059c0b3188626642d88b8c816728c42d892ca812b011c4e980931b8235bc4ab8a2f20de0174049c09b0126025434780210c2e012204ac1a5139a011c4e9809b034a272c54786d3226a01fa012c0251785024e04d81a5008e274c276807f937a166461c8513056641ec72b950e80cf26cc033897c80b70d743e4404f8a4601fc059804f0c3a026a027c093009e0bb403f87af0a46026c02e86210c3e01bc3be404f809e01fc47d8523012a187c30e87ad218a1de45b185c100b502e612e8bbc816701fc2918615013501fe03f8f83012501fe07480930fa6148c02380b900fe06e404d8095162a04a405989570ff64cc2059c0e9009e243405941b9809e43bc4e2407f8126013c47d86750a461f4c07483c316962174315817b167606e433a807f16c6170426c41b9809e23ec0498b3b218906760f98e2282bf00f427c85c924ed024e04988331bba024c419852302be2cc404d415f81d2148c02389d302be13b41fa415f92d6013c2b489a8812703a429180950126268c0ce8523008e057c0cf419d8fa6011c29189cd01720c5c04a8c05138e25b437180670e8903a629180e881eb20bc5d940938a46026c0498095137a19d402389d315da5232049c523013619d45768523012a398c97789bd009e01fc02389d31572024c4b0820281271f4c59480250bd1013e3e98523008e274c0498d6b034a013c77480f5013602544de819d0ca6258401289a2833b18543908a8f248a00840dc88b8812746443e98523008e03d44d187d30a46011c07a8093033a4bbc4de819f11a625b44e68289008e274c0338cb1008e1f4c29180b913e21b8c18b8b7e833b1f4c291804701ea024c41986f7033a067e4de84ed13a506760238de31d8903d65a880f4823306740cf8be504a22eea049c523012901fe04d8615012a0084565404193a2209416c837100820cd4412809300fe26a2049c371012619644b54093904a01fe2d9807e8083274404985310cce274416c8825008201fc4de811906e227fc4b6411982320dc49bc4119904a1efc16583711fea0a2408c844f0d060fda08cc8250f7e0b2c02389d3065e0dec5b388c907520464792466797d22742298c9d1104a2f9c4e882d900ea0dc441289eb12e233744ae4371904a1efc1798ba91046167403f8be9183e48fc66a8a83025644ac2fc42d993a224a41fb40c181820c920cccf8d0c6502f630e8c390b32144c1b89487282a0fa421940838f761f0400d85e30b92173434c803d037a07fc0cc80bd05ee47dc04142998e2e0a6214bc29705b101960328a8886270b9429840df90a6283a029c3130b5a1ed406f80530cce01e475d89050f6e2504485875b251215845038a032042282206fc5ad0fd5014e61c8851105a1b3c189901107f610240298a8300f24eb406f836315861edc4a0893f12162c34317879f13a636942dc8b1a80a7214441483130fa61ed402944c786c61d4c8108a250aca25f2189c5ad0f6a144c48185390cce0c4c2634299882e2e0c3d682988db30b5436c46df90b6228227bc43b09ed1b660b08b1681c70d041568f05054a017c31987a307f6038a10ec1d3043a075235fc72d14e51ae66558f411c5d1a6677a8699197d10fe1f8843f29951ad614a8faa815304948a080a88d471e8453846998d3213f2331cad9032a065c75e803d228e2b8231dc1152261135e497892b122a2c342d843f3882e11d423c84d721260fcc8ba44f189e213f22f9c6d113e10106020807e8b9f0ba492545cb8a7614f22c1c07b159a3ecc55f451f8fba21ec5414509a83a2c82282c61f0c750c3e3d8830e899b01ec1748179059112262448abe88cb1064232449d8aa6411c35642eb84420baa244c195163911be0138791043a2b7a22ac51324790f8639580a8876301f42d786a300590e8e3d691d7157d09fe42f8ec884c31a24745420582262fba0d4c22f0c161c9c1028261185206a448e891b122a24b47d6426192c6259448a89311f5908be30587cd0e4e3a443f9896312c2245448d8655099a241a102c7cd0e4e098413f8c290352247c48d8959125a1f54608876c835308bc1d1810110c6222453987cd0e4e241c225820512ae256448a88491262302c3db876f027606a40c742059a4a1f5406d8205093a215213fc96112ca2ca448d89310faa241c3b6849d09dd09861d1822f0f9a1c9c47388eb04fe217c45187f316ca4ae468a837f12c206a4594891b04c23494102844a874708bc30587cd0e4e1fd47e783b116222c4c4b1896112ca127426689151652246c4988c0b1a4a112c3b7876d040a0e8c0d484550e4509fe30588d510be04042de83b107c210c2117c60b0f9a1c9c11789651f9633cc11b827f274908be3938931122e1dbc1178c0a88db1c9c4a3893f12622c34679876e88d71544222919288cb1c24328446382d603421b1c9790aca288216bd0591bf90ad66e087d48567144c208813324d10abe37086df14e109fe95f892c84fb37344e7424982e63b72123c1eb0059090e4cb899507fe266a120cdc118a108268bf8cbe8213026c2b78c39021210720dfc69708dd06c630f8621228d066e171850481bb20c421e88ed0aaa188439540ab84822a5a04bcd0304820f3a001c0032026274402b8097189e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fe30d8a0080eb1cf43cb407182261dda02ecabf02cd013e00b81d10192065401e88590151012e13d83d1163e41ac0838ad0808340b404340258c062de411e907080432034020802100fe013c4e480250fa646f4038882f0f7e2d7c02580f51e66042415883e28097013c4e480210fa646f44178b5f00fe01c40128f83126d0126413853c804301fc0278049004a25b403a89c10982013c02389d300ba01fc4e480491312009428880810d0e2734393804b0c7242ac01089bf018e080c3fd875704be418a010c07f009e020c01085110102012c31c8025009201d434c82e70ac645fa041c04b008e274c02789c901021a1c4e6872700ba2744024898900fe272c3ff84d7185e3e0c4df404b80ba27440408687139a013c03f80250092011c03a86990b1e14444e489d30096360420881331396420c04a4081804a01243dd87c1010220cc17b408180fe013c0128049008e01d404084f109fa2fbc34c8fa108321f0416589c913120b9c4df808302f61d3c163838b01f20cb44de906515da2732041d17f00fd02063e08511009614fc15e84e880eb00643468d6b082e3ba41f9847505ee144421a869524a501763e98040809f01fc027867500ea2bbc050805c809f2bbc03a805d009e00e401280810106270c28882d30b9a059459286bb205a18544488aaf020a14843c3870f0bee14dc7a94083804a25b403a8b92810301240128081194d01d603a8081809e017459388330ff219ec5e9405d809e00e40248989004a010402389d315de273404981271f0620cc3fc919313462ab478a810f022a067c4e386e302c220241968e4101560c9a027c0810106270c027805c810702043fc8aef138202f40508082817b3c54040caef00920094020804f138601d404982d30a2202843bc86750c2a3b5c01e82f701021aec448852111ae1c3c471800e812701d44e08083804a13044b640758082013c4e1802500921a0449a82f70cbe144c799805794ee1eca024c0750d06010402789c315de1eec024808300ae144407f8c7115fe178c2e5405780ea1a0c0208b27162a268c02389d3004a25b44df8d5305962bbc4e680570092271c53e895b109a046c4a88b0d138a1c042dd8a73008201d402789c315de273458a89a30d062c9c4df80570092271c53e8951161a011c4e980931572412c012896d01061c84334843722da065455f94151b4a30144e2834112ae22b47188e6b0a8e1eaa049c683164e080c05e82b881070104012896d009e270c4e080a10981012603a8041009e270c58a8683164e2bbc01285290c2a006c024809305a614443bc866305d645fc104837301061272049c0750082013c4e1802512da14a427140758082011c63087d31e9a398c1e180931345017603a89d0804b01744d1802504b626fa02ec4f300fd00961d082bb004a1ee40e48d5300b907261d082bb004a1ee40e48ed700b907264c480250576271c0e489d105b220bc4e6402580fe00943e041c993120aec41189c7059a0a8488e83a1139a097c4078161056601fc0e486110d3d072615d87b91312271c41189cd101e274c03f893513921c9c4f786cf03910b6602b8428859b27344e58ab924750aee5d489a31f1626246ee89bf0f76010402e80570cf6273433a8429138d0ace4df89a3137a1d5c6028a6a80ff270c0278040804b0bd44c482f3137e0bb44d187bb1fea274402389d300ae20bc4e68429138e009403f4251a0f614f429c885900f2106430d854c847f18dc40d41b989f213fc41a8b4523da2c7c083812d16e20e520c8c345075d03560bc8f4f232e193425e87b1205a4f5c205841107d6303c7d0858a81a747d4928405980b206e451f405983460a841d080d316ce0162069c0d50d9e034c5178161059a163c3db819112822904485823f142a20a43f6832d1e0a108211fc7eb065a3c14156863300be0fec7de4191859a1edc4a08b67121605842c783410dde0a9478282ad05160a34319805f01b23de41fd854314290356069858f145e058416681a305420e8406a8f1912ae08fc4578b67121e25048048f0b032108fe0b082cd054a3c143d18f8f0a66064651f882314810356517832d068229044118a3f1f1e42d465d40d3945e28f406a81b9147e068c166816109461edc4a08b6712962134485833d128e212c7c480d3072e0642069c3a101a5064606d859681ab28f412f8a2f03460584166858f074209440c888af16ce24c442589410ee232ac3db8e5d0d9e1b8c25586e7147e29043f187eb0ed6203c1968a4328be1cb41bf80d5113506461288a3d04be28bc0b082cd0b1e06443b986b9125e0fec48686310f4e18b4154873f142906460b082cd0346163c1d086cf0dc612ac3738a41032224bc4478f890fd60cb4069cfdf01a5064612f8161059a068c2c783a10ee232ac36784ab0dce08fc51f87b7128e212c7c48e5d184a034ea2f82ad1fc2034c0c8888910ad08fe36783a10fc61fac3b5880f065a08fc521945f055a1cb41bf88c684a30b341d088cb10921edc02e8a3e83730e8402ec05d008105f61c6838f007a0ecc7ab817c834b09e455441778d12105c280812908f205dc00c41298d12105c280917f0a3620f2074c2ef1ab902ce2b382ba813709ec7214095922625842d84093937e0176049809b00ba0a8407a882f0f76254c8538d3e8127011c04987d31e99) (q (ReplayFast.packedGroup 6 0x44c75e90788017005c09780b10016149c2fe80ed105a10e40d08f4d00fe435a21cc12f002e1aac0ca8437024641e2038c017025e2f4421c89c90d0a1aac10e90791a1601c223bc0a309ae0e348cf88ee8873005c09780b102a209d40e691bd0d22242423b81d308f200b40b683e900d90736416859d0bfd05460ea83d70d2220b48de4073859609f400b84d7025e02c45e8811120f21aac4e4843902a22bc423b84710016274c34885c91d7a46f45b8826f105a49b4039415184fa135c16584fb09ea00f460b826f13a62dc4039c1d5039a1a440a891bd105a01ca005c0170a4e11dc23880ed0a6e1a440058bde887309f400b82cb09ae04bc5e8811120f21aac4e484350872153c395803d16e2305c1378fef13a607540b68461237a20b42fe44e7814609f426b85a90ae2246431d849a81d320ac13d90310e1a241458c80e885ab0a8416a84e68a2f145c2cc8e8483ef07dc52844db866a0fac26d8b648cb308dc32c465b9592401232cd50f0b0d194e1be8842851f0a3c7bb464d801a187c221851d07f1191e0938ad08c7f171c52c44e1906a13e4270894d0e99059641a81648c73166c2cf8973106a35643ce810710d118de9cf8a948c5b20d4315c5c7227d184627c85c30bf517ce5a4950e8bd316745c74215842a09b408644b1993600f222dc50118ed10be8f684ff24ed0fc61f88ece883f0b0c163817905fd0bd62c685870962107a0deca9b007a07bc0de82f486d319e430a8749032e09c4337879708b61922193c68b0f3a29bc3ca8253049a0c9c19180bf0f5e2fb41b4418d84ee1e42002c60b0f9a302c217818d000908de30d8cc883bf08dc0ef45e78c32104432445dd8c2a19e46a442cd8d1605e45cf82cd0ca1174675e855281bb19f406e45cb8a2617422d9c62128290a664fb85f313e909865138a250da628aa0e0c93d143105de3058733160904a609481c1053104a60bb81290e160982099c551026641ec1f8859722fd16c634886508b53028c49d827c8aab144c18a438d84fa20841c6826f094b0b2c7c980a2887729841fa408396e2020a0b4c76f094a1dc2027c9190876005c28089b504ee013c11281690f2e21640548ad089bb04ac2cf85f684cf144c2aa4235846a099a1e2c51109b9012e33f804a819f110c1e24027804e033a042c2d301090b6629a82d883531b4c0d4452f8b9214ba2cbc02721c916063e983350fb115a63e98335128512de3e9833517f1117630f800d0886213a21fc4b708b902b617480ac80970b8c02543c58c4610fa0ebc3c503ad158e3928b8a867b17ac7fd420582ba081206ec6ab01b90b46168833c8aab20a45d040cf844e033a2a3c8f507e914ce3e5871a86d31a2c2c042d986d20b62035c2d100d50e4e33e839287b70b8c1ed42178056085a06ac2e501a91226288848889ef19f427b45318c3e48aa297c5111515029e33b80a68a531ebc59145258e8e2a821f7c4af07dd0c66171831887bf19dc1ef41318c3604c2135c38704d50e4630e839083f318740fc45218a223b8205ec2e901790d8e1b183a48a3716d442342119b960fd2031c21100c514363108baa89fb3c5c21044f3a64e0fda278d4d1075d13a652f83f488b70fa422d44e79b9a10a2271c40b1b0d136e4dc83eb05a227ea26cc7cf0fed021e85793ce8043008404344d7804250fa13ec02104f9123e010848e8883008422044c180424ac2254c021237d1216010936085ff008417f444f804220da214c0211339108601089f887ef008452342fb80420bea17ec02105f90fd601089ce87e7008452643eb8042294a1f1c02114150f0e0108a28876700844db43af804228fa1d5c0210d350e960108a34872f0084352439580421a821c7c16b28e5016e02d866887031a5c3b043778042478c4e7437399761edc4a0891b0d6226645188f8f13650dc61fd90ca81832a6c06040858d8e0214362435d903a17ea19ac04713a21f1c4e9431785ba2612186c021274508168168cfb086a081457941c38aa208142aa4073838601ca0efcf4b03bd0c2677c865c85f3263417c89f485ef139c26d85f685eb543c19540938c4a024a179cd3b00590a6e14d8e8685db414c08642eb85a23e72173c1611f1e1b6415280d708e50b662a0852f0832191c16d42d38c4a437a0e4ca75051a072209dc4a91c2100160c7813b000a3002100c37b20520e9443a885504020c32166c5af0c7e535215ec61916dd001e146800682ff0d3414a82c705860b8c0bf42b38e4e24fc5868947122e510c15942bb8e720ae61bf884285671c9c2dd842b1736196c3079070805300a403c85430a2a1072158cabf21a2017214dc51510b1096e13886cf047b1e542f387968393143445b419f8f6e250448590bf128e245c498891b18f21b4481086af0ede111c0a685a91f49059e41a8d4125b5059613d83808237040411d8842816f407c305873920023f9c5ff408583e607b405b803d090a3ec404240b5905a2c6455383d1025a02d2084c5611f31041e1c3940a81ff31c457f83ab197d03e603d82e10f62481c1af85ce81eb2afc542805c81ab04bc2ee8c5723da38fc05d801c8193180c39c8750818f09ec5c240bd82f2034c29240ab865e0a2446588c9115a229c15383091bb64dc2050c2d116ad025644e826281270a6c7db4087939e50144e1408395a21d62040c2e301a9) (ReplayFast.packedGroup 6 0x16fa0bed00b0c3a0b4c36284910926122c083803d239603020b3c72f0d7d05463ea85190b82163c2a885850bee111469641478d8a050c75a41338b3217e2090cebd1949044e28985e70cb103f641687c281db022c442855281d700f440381f880d704bc035871481631aac00b812f19ea41e4663811301623d5c1418e2a81631a142fc85f703ae13ec141871e80d720b4035871909720732036c0bf158603c4551806d0926162a051c4b90a0501ae13a82271c8501161b78aa2801720341fa80eb13a209f4022800b139a1a2c26b827b1346028c165806b025e20d45c2816506f2472c05889bd00022584a5b84d881d7011400589cd09ae0e8475f870715f1002e1fa80a309ae04bc00589c10ed203ac4e985610ace27142aa89c281d703b407e89d1024235b4390872701d62722091c865005903ae022800b13820fd4051827d04d203aa090c0fd13a20fd405184d7025e002c4e0804513460b2c4b080010ac2159c4de89c51386144c03f826b01d63af44e481a90266272a07ec3f50146135c097800b13821da4022882d0ac2159c4e289c30b5a3bd479585ff083248a2076c04509ae1c444e8833506f21da407680fc8213342c551948681fb0fd405184d7025e011400589c1134609f4165856709d2270c289831500fe274c01582832396089c4de85dd000225848da40ed87ea028c26b812f13a20de400589c10ed2011413e82cb0b7215842b389c51386144c18a89d300fe00ac1418227043217744e481a9139616642fb850309aa0bdc364407f8f0e01e41044073869e0d443c34045801627041fa80a304fa135c165804500fe011c097807306f20f4c1e7882d04de3d34075c3f50ace13a44e185111d7a14bc652407387ea028c26b812f008a002c13e80eb105a390c137859d00e503ae1fa80a309ae04bc03f89cd008e274c022800b1382271c4d182cb066a27447a686e301d61fdc893856709d2258c4b282a3066e270c48689310c6a26f42978457020e3c3c3b940eb87ea01fc4e689c713a21b8c0238f4d008a002c4e089a30146135c2dc80eb12c22ca42b08567023a27144e1822d0a22154429789cb0aa6110c0838d050e5503ae2dc83f500fe27344e389d10dc6011c7a689d3008a028c4d184d71f96272c07585bd01fa27144528519190e26f42a885530e5611140838d0481d70fd403f89cd008e274c19a800b13821fd43978108816b122c2c2407f87ea028c165804509ae031c13e4045801627041fa89a3014609f426b832d008a01fc4e6827b0cfe2724035812f106a0de405a89d301d60cd44e880ed0b1e10fc3ec8c552396254439d8c05137a2c3445a84d90ac215d418540ed906a04bc4d180ed0b722392076c3790fee01cc4b0838700e103ae41a8b1906ce0d4c482836509fe4f0c91293a902cd02d605184d7025e0e348cf8c1709f205f41ae407f801627041fa84d700fe2c641b280b514b903a62dc8da0816b135c41683f5014604bc00589c124da3bd461d407f89ae0114005876907560fd4051812f065a27044e389d100fe255c4ac890d126215842b389c51386144c18a89d3016a272ca1d872508ae3d1a05ac7690016135c1fa89c1065a01fc2b089c5014604bc2b389c30a260c544e9852f0636254458689591262274419a827d016a03a427585031e8e12b425c94ec81d314bc09783cb130217fc75e83c9076e065c82482550a6218f442c91f8816b0fd4051831b04fa135c7ab917f04ea086405a85e30aa2198436340b58016135c1fa80a3025e0c544e9846b12721292022c32d001627041fa89c709ae02d44e48045139a03a44e88f4d0dc601fc47989cb0ac20bc44e240e989ae2c641b2800b13820fd405184d70ace13a44e18ef5025e20b4936404587ea028c26b827d008a03a427f8b18808b09f426b827b07ea268c051833513a201ac0978835008a0de460b810713a626f4058800112c252dc3fb40b5938e0fd413e84d7059602d41378197039e055468c8183028e03b42d484a501d62732076c03700762b6a075c4d704fa0cb400589c1105a0edc19a89d11f461b8c390857908ae311205ac00b13820fd4051827d0ac2159c4e289c31d7a14bc2448ca481630cb42c7859d1eae27440c2879480ff0cd467689d080e713a475e85f880170fd400580a280e300044de400b84fa005c1fa84d7059604bc273800b016201cc27d80b500e2274c41084a507a609d407591cb06e901c61fa800b09ea139c039827d002e135c5e8812f05961fbc038807f0d5602344e4803d04de054203fc7ef00e20fd4273827d09ae0b2c039800b09f602d400b812f01622f4403f80ed1e9a1a4427181d302da51e2076c01717a204bc05886850a7619b203fc27d002e0b2c26b812f138a0fd400584fb0162118410e802d00f20ed2038c27d09ae0b2c1fa84e700e6002c27d80b509ea005c5e8812f00e200f4046807f087204840d0407f84fa005c26b8bd107ea002c27a82cb025e139c03984fb016a01c401e808d00fe1a140ca847502461024108407f84fa005c26b8bd107ea002c27a82cb025e139c03984fb016a01c401e808d03423d3403f821080e3005c01b8197032641e47a680ed0e55002e05184e700e609f400b84d717a204bc165847713a601c4005803704de065c0c9907907ae2724395882d237a03b621a84e28017005c5e8812f0016))) (q (q (ReplayFast.packedGroup 6 0x2434424891b1262300c60d90b90eaa2b543b686d7098a04d408540678e4a080a008c9d3067e0ed42a28029029e004465d92b300ce0fd414c81c1119a135c03489cb0f6e24fc5868947122e1f343689357193a1c0415d8a2e80d30fd43db893f161a251c48b8941256632ec5228a33147a01a41b287cd193a072c35e81a30e720dfc838406780520cfc1da814f00220c0422889cd00ce0fdc3e683af033e0d6c4b0419f87ee0ebc11787cd08424acc2a28c9d1852058e38082b8829b0a2c8384067844a068c9598cbb0a8a058c03389f5146228ec4d984d718ca30845858941128e056c4858931122e05343178b7d088e0ff4218818f111a236a033d2b319761f3403389f1145e26bc26b8c6516124d5c5888941128e11b473d891b1262245c44a86b10dae3d4432b40678f9a4acc0cf8067030f15cc4b140678f9a4acc032cc9d0e020dfc26b87cd16124084265840304fd00461808451087a076411283f5053207044668f0b1ba625044a3893f12162d9c498884b161a01a41268a3113321b9c372825f02c23e240da81870022019c3908e0309d611c41fd863320e61824303806480cf28c433793bf0ce218cc18d80670eb909363e687250da21b547e58701235e0dfc3b884cb04fd01a65b3890b148a28cc4cd87cd0dba18140b081cb0aee18cc7bc80690eb90896260822508420fdc1d28563085108967858dd302c625044a3893f12162d9c4988b0d044a27d451889b31332352c1688f8f02c22ee41fe87a70c12019415442259236242c3e6872508361dbc17c825d235e077e0e581de83b310f4382850d0d0a173475e831f0ab60a7454d914f049a3f44195414f876e00a419f83b5029e4acc4e683f51976272c4e38359052a07647e58963121a212431887b702aa4a2a0ecc7cd06b20a541bc906903b22724225891d121a212457287b702aa296a0a7c359052a17a466f82251fba0b040a7809f0eea2efc73091e50a39089611285e8876f1b3c2f44225844a1f6c185419f93e6135c0cf89a682c7058c50b43b587ea00a46e543ab8dfa0b6e2ce82db06150dbe6f7877085b7122c16d41a18c2e1bf4084859d1ff2369c0d0436d8b82167428c830b0b0e122c05f91c51d750d6e48d8323120d0cfe0148ea707e90c8e23d830b8b82167428c858482c71f3449e8a131356181426b87b7184225044a3893f02c6056c48d8931161a077a178c0291a65077e6148fcb0e4a426408081de829f053c6078d38800f0a2c00342d9867e11ca14dc05f0db1099e24982f084ab114c0e442518aa2154c22185b30e5508e624591b08433095406291b68207253c4d440538a823bfc2c54029808e16b411c802900a620a428085ff025624143f14053805208e42d680530a2232fc28d8ef500f2102442c81030b5a32fc77a840910b201e428d802d0a220864541862503d61b1c2e08c710b0e38e41dc410386de00b454d91c503d20c8c2e089e5092a1612029c3f5005208e416c800b0b5a014c0818251180a144c2d68e2700be01e42ed8eba84a3144c10cc35b16b6147c8e3410385b2268a029c5ad06de144c16c8029001616b47138b5b238a014a014c26707ea08e42d682d90052144465f8ef500f20c2c75d8a83053633541b682190206185c6b185030b8217dc76f858682073bfc84086ca805316b411c830b0052094428982d90b5a3adc602832d0016389c02f8e9914c900a64e982d900161edc49f8b0d061608e42d68029020636941c6c5b9054500a62d680290a2a3aec541838d23890a6e2d685131b460a6a1c6c48b1d0e417442c430b847216b41c6830a84a3144c128438d8a260dbc128c53904a2106432091c68617274c2d685130a720fec77f94e70b0908e61fa9303127e2c341c682390b5a0b6428985391c4e1024760858b0b0e12442dc85c7007a0c2c4e981031b490c2e1858a9b1bf90e3616c85ad0a2614e47138ec106e908e616c823920090c2e28985ad238a0c2c55e8f671df6162a11cc5130b5a2cd411c41df83be2b521b3ca5106f6278a1b2c88714a10b661b282d91ed616d41ac8513091651441b3436586ca0b621b7c5130ba90d9e2da8e8685b3168c1b382d8866f2f2431a42d98b460b64289907485b30b6419b836e86eb162c716858686df16b41b782b10a7a150c8e684131186307219bc07d05b20cdc2d682b10b5a3bd428d802d0a2217042e5855f0b0a3acc5df887c86df14d4481433787ea0cdc02942d98b460b621a9c48d25510b661b787eb05b2401403d8a8106a6150a16cc57d05b10dbe86e836f0a2214e43f5901d07d20f121b7c23900fa47421b3c9231d7503d607a802c86cb0d643a1435d8a8614f41a9c3ed20390d3e6c48827058d0cde1bb8315061e2a0218ac43b14c61082185c5131d0e3b042c58587095e48da178c4090a090a8e2898c8c8503166c68591ed04f21bec07d83d884fb40b48ed800e84d71ebc3128623158909a67778e24810b021453f4255817e2f5c6db950e843b1884645410f8916532a07ec82d01fa0d946b084fb163103ae6aa848b22f2162c2c2810f01d5075e0f6941b020e15ea0e9c491020d044e30a8113008a3c742c241cfa0f6144c140416d82da06540e7409382da065404941cd9d7a147418f86f280db04bc68581a10916472c036802c8343508482e803d15463b0a084c4910b2e417408441838066) (ReplayFast.packedGroup 6 0x3d1a003c3f51386271c021806d026a011c03580091d8a135c3db8941128e24fc4248917161a001c0589261178a27f2058c06b1652227c4fb8a51147a116430187391265001e004806b1d8a135c3db893f161a251c48b880b149e295c52080b118fa136c3fa81310c061af439c837f000e210a09ac04300da0aa412e806b0ace04d493089eb0fa213f209ac55d033e289a036c047008601b4085403380d600cc6798134821700247a640c980d60322058c00900d61edc4a0890b127e2c344a3891716ce202c5278a5714821fd43a587f3217e09fc08084d109be042a036c06d16aa002c035804300da1edc4a08b291a66022c12c8b950dc604bc0a8406d801601b42ae87d1144101b63e880090aba0ae4021830d156e0e6c37187b70ad206644a0852d1326242c00083370c5e4a2434282ef13b605543008f2f0162355413a806c857300240218ec5055317143e8908885330024994404380860fd213fc06b0e76238210ccc131816400411d8a74838701ac06583491a7e170428c8c4f0432070a021c0431385099e03583491d36313a021c047008509562c381cb817e34fc10c40438086271a0c7c5190b82140481e85f70b0e20d436d4043808639da045c0092985010e4d1804304ba274c035825501161edc4a08947127e2ca40e58917161a227c6cb819913921164866885b1116063c66984251232262212ec00913a1095626b82d50ae2246424d863b1275093e004830c8087268c045800b0086540c03587b71282251c49f88491652072c48b8b0d113e365c0cc856b12f625a4301873908b2433442d8933111625c40c78c091a45010e0048042849b140481e85ff1a0e3af2117c52d0c5d047e41a8a9d04f6348c3678d3f0e4246dc08f85ee81170fd44e18009091e022c117800b0ace084406e81cd141a280c4c7819980d605846f2894112162ca45b381cb113e365c7df857714e23de40cc41cd8e7a19fc1c8821d0399022e004848f045e159c10880dd141a280c2798dc10c0a3e3c4c7867f011608de4428b62845f123c2ae8567135a26a406ec7750cfa03745688ab2844b124c32641df86a2077a0f0c0c5078e18b2035c335001301ac5ec800880d701ac1fa41df820e0f52035c04700d5051618991f1028a169a0eec41126d5075e30b81d70922165a0edc3f11ec1076628c8ebd0381074628c861d0f6603f481640578a22015a0e1c58f0b0d04c64a0890b0da23dd409841c19aca534c2c341b593ba27645fe89d6835f146424980cf07f106b628c85850b0e41fca0840fd8886070a074c51304cd01ae4e980090e220024543806b01fa03a20cfca190ace1f4450440e9801220b40cf8d33156e04bc0018dcf127e2c342ce80e90bf101ae0d6819f00d603f6004882d0b3a0c2c2e094890bea12b41f8406b801234cc55b806b01f906b65438008834314bc2888c710939067e004882d0b5a440c3b2851315f21c4442882270fb62c64a2884688013011c00441638c3a038467b41499d6651e410b831c828340b403782c4826324fc58689471262250448d87cd03bd00862e1876680130fd40108009105214aa010c2f100420022095ca170c0a284a073c5fb00531b6c2c340218b3a140441487e70fc6241407385fe802303140f0400987ea04c41da833f0eae1f4409580091746274c00587a513462c445e74009825604c419f8011076a002430b86fd00521a4411b8ff91cce288c3248cd50fc20afc205854d01ce008400b83e0825700441da83ab001304c43ab83b500220cfc00481490256274c005814082931d5c4e98315028317ac24c412b867e00441da8179017a1a44014859d0a3217042c3839919f6303c3ef841e80133ae433b843d0c2a19b4454877f0a3a177c01c8bbf00122ccc2ce812b05ed04c600881a1067e0ed400881410292002c09883148293274c4df89cd02820ed42a287b7128e24fc48b8b0d198a272c40287cd1f9613440b14141867e0ed4008867702820c7c20a8a9b238a0522098c29506b200a434880bd02f2107c6078b3d160e37f44f28b4f118a23fc01e81d10222155c22f81311a7219420a4c677087a18540ec8149049d061e707865682d312542c4401187ea0cfc00883b502d2135c1bb8a63211e2a0c16d416993a605a419f83b5139a1e943db893f161a1d5c6d285b90f4a2c4441f89c882d30ed41b68010829f0eb486083a8826b05a41b7410b94e6217c42a84730806445a003c1af0fe61c042dd8007122615245bd400794e622ec43186030a0e242c22988b70392001c1fe83e70c5e127c23f40698f6e25045b3890b10be0b9c83890cf05b23f82032c54b04a9004619f802900220ed4032842107ee274c1f983a5137a0dec1918b3880cb01944e94067887a042a032c5eb00ce01945198a13286627744d784d709da15ac58889790d5628ba032c5eb08a201944f68e4f13ea27dc14c84d7134e27543028c2116121edc9ab902102b6132449f84a107fa13bc7bb88e680cb270c4e6813500ca01a44f04065939a04d42f58451030e1b4403241358e424acc392843d25da042e14e8ebd0e0901a626b91ba80cf271c2f5845100ce27b472789f513ee0a644ea820312c625844b2890d1092246c4988c0318361edc3aa8ad50eda1dbc26281dd03b613bc0d6864280cf17ac22889c3139a272c15087250da2019c4b1896112ca)) (q (ReplayFast.packedGroup 6 0x2ae301828b02b6403417582a515ca18cc06b813a804b01ac3db8947122e250430181c900490196004806b0346290430187b7127e2c3452b8947122e09fc002873900ca15140558a4f10162c444228b64815739a441a824d23ba2a72032c00900d6068c52086030f6e24fc5868a57128e245c13f8005128228ac0558a4f10162df45888b6502020192055c0091456166478f80959a464f2c8db4005801201ac5208a570f6e24fc5868947122e1ce44a093491492081c5b287f5020239f445d884300d61ce44318889123600140e4405980d6268c079825d0062001c29187b71282242c5948b67113e01644d081611f7e02544fe819f096d02563db89411216290c4d08161168e294462186cf000227a4289859901f600441ca817c80b3001c291803104ba03cc4d187b71282242c5948b6700b202541ff815113350256035889f147a265c2b481611f7e067a02cc06b00621edc4a08b29113e252c426893f161a251c48b8001000e02ac02c80950162262c4c681c3068201b406440b196522d9c485816101c626fa04ac06b0c061ce413f876902a201ac594889f132626343948f950ea2217c04a819080b327cc4cb80591f2902ae03587b712822ca444f8523106a04740558459026646dc058839502fa1b3c69f8c5101963a72099c1270b9a04ca0bec835236e1e4c3ca84f91c7902ae08e88350f6e250400089df015639a208ec7b71282000408e898b132603ec765411d8f6e250408e8151921605843ad8b02823b00044ef84f101f720d42898599002240f481185c31a0e00f2058c835016103ce12e8031000e148c0798dc119761edc7c78941045a2662079c06b1b8200c44dd89b11366261c8ac87b716162d941b98941127e062c0c4890b1652246c586911711ee34945678c9d0606237a055c24d22fe16ac37d8279015603ec55491b6816309348ee80ab8a02207c126404f8cfa140405882a922fe089c110879b15a2049c3bd4031808e274c4e3800900d602ac30e804f0346097401887691346001c29192610dc615a43db8941128e24fc4858b2912622c3478387d702620d2423e8f3f092e129c7a387730c6a1c84397872d046a05544aa889d0926124442f8f8d01e600fc8f2811c8157097401887691346001c29180ab06220024035876926021edc6288b091282128c5948f0708fa4cc2055c7b7128208b44e5404f80120974003851300621da44d185230b32013c30e80ab09260d4c2c2858b0b8e488401e86c50d9a3ab40f990f6815701ac004861d0f6e25045948f070ed213b40a889dd00222a6c91092ff0d9e29ec62887d713e211f424b80aa82a301ac004861d0f6e25045948f0712161da427686e30ad206643eb847d092e128c7df8b0913161c840be8a9b0157255438f8491020e1aca027c00900d61edc4a08b291e0e242c3b480070a464c0499882b5069211f479f84a71612352c1884031901a013c004806b149e268c01889f70682001c28985990f6e250459480010fae4cc44f186cf0143004497f404f82a200c412e80a1009e02aa0b4c05b1ec102ae0038e6909d1013e00385130b320044568867f009e140401485c3007a065c138829d17ba0bec0ea845f246d028633f800725de0284055873d0eae0a8c2dc85c70b86449c12d803c815701ac6e08ff0814319fc02785010eae00a42dc85c70b86449c01e86cf23fa3702014c5990a2600a42fb4023801201ac4fd89e7285a0a2419780a118fa3b445a680ab060e01b41d482330f422274131801f00463f6474f820082a3002403580311346001c0b48a37146627c40a88c4d14f505460048a371b821b3c4ca859902a206cc4ee4169801200c44d1800702d2293c4cd89f70f6e05844a0890b16522d9c0714169806205a20ecc5a503b10a8e2cc82a2813b027447241699346001c291825d02d2066603587b718a225044858b291ade227c3eb898d1f7e11f20b4c06b000e166429186cf1b821bbc376815125de301462782671d3904d630e813482a31cf46aa8bd720160b4c98b93b6826b1cf409a86c6806300c44e6825d000e1664289867f106a06640a885c10a5e0ab418f8b6301da17d475984ff02d105463db89411652054214dc009264500c600389a3006228cc004806b132a28dc2898599106a02c450187b7036625044ee8b2905361f5c196856d12f204bc795861119364c5a14dc6cf02fa3702018c0070a26268c2cc829b106a02c401885c10aa2154c2fa8f2b0bf2110c27f812d083a1ab42a1429b801201ac00385990a26268c2918a4f1746266c3db81611282242c5948b67045a227c7df8a4502fa1b3c656819f833e3a720bec17d201648842e381c0806301ac00385990a4602c43db894112162ca415c8001113e0a6c65687d708fa3efc018429b800e144c3678dc10c3a1cf4362817d1dfe262c2a08c0505350ae6004859901624c8a0a8c06b106a1f543eb858f065a054404d9004855b19fc18f873d12220e4410e92191d7a451c2a941998cfe1b3c6e0873d22a50306060803c80cf19fc28089b50a1a066403342a9906a19f405885011d1e45fa0cfc0d901b60ab2027c5010a2619fc00b804f08f2104ca52419995fe451c5684151a046191c69141358a0219f42db413181b618c4047915c816319f411193cb00322b4427b8e3d19cd01b60358aaa808701ac53981670996) (ReplayFast.packedGroup 6 0x81c0cf82a303020c1206cc9ed1422285c06c90b9156e264413285010d12077c48c80170b86139448484dd031a00b206cc3411282251c49f8b2916ce245c586819f096e0d1c14884ab1d3a0364153828b051a086204ec9c904ba1edc02c809d02ca007c4e185450602250459482071296213449f8b0d128e245c48d8cc5137e0d040cf82a300da0aa442189cb0fe2133c268860b068e0abc18480f6803f059404e8059051e06b400f94e082132d04551401f851e02740b281ad00b2093c31486a70dea04246e4876913da284400f90b9156e09944c881df8a020e0200fc01f128106b637a81cb0c2e170428c85870b1a163c2cf8d0b0926051c0f68a9b0e420bb4195832d06f2315412e4165813a01641478165142a06b4a6f4165851e0274060816503be0a6418083a10f6e251c49f8917161a2e3405b95008533016404e81df156e088e41a8571025e088c2e185c72211075e4c882d5142d030630b86f50396042408380c1168246dc55180110b36075c68541df813a016414781ad80d206b45ca416582ca1a2c0ef91cb0b3e1c5c31c41ad8b8220d409792770bf213fc27c8d0b2396041c3c5409d813a0fd20d5c2990265053e00093ea81cb20d42808961156e15c411185b90b3e342c0b087170e421aa204ec07104b9026e1099001124d01c603889a280d320d42e0903d1c3601a2045c08b026501c63db8071128101a641a85c1207a06ac22d405987ea0a3c0948059141e01a498c4059851e016409480690b32144c80280739cae1202034c5990252144c65f85c100be01a42c2807300fe41fc2ac809d0aad017e2cc85c10359016602c828f0252148c314876900be1edc532829b05b61a9c4a0800113aa277c00f89da80bf01642cc8cbf00be268c12e92ef180a3a62039c71701ca1e22034c5990b82144c24081ac80b3166414781290a2601a441a805900e626f40a783b313a60ebc1f183c3000210ac4898c1307ee1bd4a4382e702524012039c28f00d204a404d829a80b3166402c81df00e5026e034828f0252026c0398a6502521edc4a0800113d20bac16d4073906a1664289801105e200f413981071cae120417e807307a10bc62cc851309f2170c4a685850e2e120c27042eb906a166409485130dea521c80282e79e5641ec29e85c71892216204dc0690b320a3c289809a83bf09ec0b2883523960c9c38b812d0c22077a04dc68b0252401404d907b0f0e00bc2ac865a85b725044a38001122e277c4eb89db06d62e744f0409b906a4014573809a85570aac4808e3485b302dc4b441f3826600044ec40c183962d0436386c5028e2f5c0f9849106a2030216ac7b7128e24fc48b8b0d016d0b460a182f283f3187428985990022521c0fc803c851f00141fa42618b1e01620fcc1f303f2124ca0a406b80d60a3a004c00904c10b160049110858301ac2dd40b780d602da15fc06b08d90ad603582b4857701ac62842b980d62c42120c06b04810ab60358810855301ac7cc42a580d61ce2151c06b0d790a460358728851301ac380424b8012092a13fc009178909c6004839c84c701ac627425b80121fea12ac009052108e60048404846b01ac40b423180d6112a116c06b236908ae03583e4844f0024115422180d6241a107c06b1519081e0358d96840301ac9d541d580124d220e9c06b16c9072600492d4838b01ac99841c380d62fd20dfc06b1e0d06ce0359002833f01ac53d419d80d62d320ccc06b10cd062e03588b6831301ac6d2417d80d6132a0b0c06b0fe5056e03587f482a30024227414f80120faa0a6c00913f504ee00489828267002450e411f8012295a08ec009141903ee0048a2a81ef01ac35b40f380121c72071c0090e29035e03587d4819701ac35740c980d61f5a058c009133d025600489e6800f166438981c10926122c0f98006803f01ac59484b71ade12ac49f8b0d20061ca435e8a73119e2344378801f0b29001600289c680b3144c0e5805903a6162a034c599106a52242e085f90bea3cac81e812d09f22e4422490c70a85016601281cb2396179419281ed153600b424985a50b1500962d086f90471008e0e583251bfa041c75e8b36800b011c01880050215001e54d81c4800b001402c8007004600944e9806b0f6e24fc58689410ed2068c29185130b3200d44d38001045a27544fa80110396161c2c585b90b86124c3fb803d1536067201ac06b0f6e24fc5868947122e09fc4a084590c06242c59480ab1296213401a80f706fe2a3436f814e806b01ac301873904fe032401a8345114208c4627402580622722011c0590062001c01280690b3202545078023263101a6012805904f620d40028031000e1edc4a0811f0a26166401180b1000201a495640b18f6e047c53240ab80d61bbc3eb820f0c6101a600881cb236e161c2c590430b86122c1ee40658a02348c61581be804b01ac0028dc1006232ec0038523004a31443db894112162ca4572808f22be1f5a012c0050062001c29189b114761edc1168940804714442cc85c107750016004806b006229043018a57137201640d180070f6e251c49f8917161a09fc39c800500ca27ec0118a4f10162c445bb8b65020205340344023801227ec35387b712822d9c48589b90ed202ac0128a2b0a2616642e082550045009603586030f6e24fc5868947122e1ce413f87290049)))) (q (q (ReplayFast.packedGroup 6 0x11640680090a22001c26b80050062029c1a08c37050e2a6c1318e99082203ba004c0070fde1d5c05384d70f6e212410640018002001c26b801f0f6e250459480a7016a42940df834104c6067c25586cf1296213449f8b0d128e24c42c78849000a00c4106806d06f2011404e893302ce15740be80091c0602844c980931545011650b92ff014203140844001800e135c3db8941000246540224031808e00c41fa40639aea1612018c9d3014e01e412e89a313920d0400384d70e4e319405c82b90062074c1318941128e0df42c8859316522d9c498891710ae2154775819f10fe39ec32a8e0300c63c12053c007137d00c61a0800709ae319405c82631282251c49f894b1652245c586884d00621ba40cf4031868201b4144872700623a7412f819080633a7413387a70516195c1529070801714642e08d0b00b6048a003c3f5008e097400580a709d2001c01880a708aa084205ac01f0735029e00580b5014e001a05ac9a3000e1edc4a080cb000202d44f440cb803e001c018948908862d8c3958519088a048406584ed016a26f2065c2ef0cf209bc0b640b58b82146412840a78fa22e542e0801f0b32068465f409b8ad604ca003c25d0016001a039c6eb0ede082c06440079346001c4e44071892637aa02ac099006707b46854007808e001c0538a2d016a0012003c00700f21edc0538071000a0ae418083a100e6015449f8b0d0e4e05840808947122e25045948033040e099c50887a7051a06cc2168186806724fc586872702c204044a08b29037e251c48b89310066027442a8a110dd206cc15f88c080671c9c0b08101117e026c1c2823b252200ca039c0730a2616647429004800f011c03c800500e2029c0038a2d016b0ccc02385130b323a1424240078f6e0ae449f8b0d0e4e05840d481a312822ca418083a1000e270c04e855d0135001e49f8b0d0e4e058408085b906f2251c48b85130b32001c7428a25140e4b9c11d82b2814f2724038804700f2274c2a28301074206a415c8379014e02d44e140a785721c9c0e987b712822ca405340b58b82146400389ca814f026c04ec1bf046a081c42a409b820222fc47e81830709026600894870079024628885991d0a017a039c5130b3201ca03cc01f139901d62de838309b1016e28c80b4803f002c023801e808b07cc4d5403b8d9e0aea01bc127106a140457b402f96522c34426809b2139007e1fa828f003e19cc30a8079013a00bc01b85c7018a00ec02280110b1a1664053403b851e027404c4037805e02743398ad1006e011402d85990b3e342c0658717007604d401e40458ce62a8c2898beb0089016e01b801b15a2016c04e86730c2a01d401e82fb01060aac08185870b0a02fc2ec4083832e36a203ac6730c2a13e42e180d90b0e2c0405f846f005900de56886730c2a140403a80f7006d01d62928116806f140456886730c2a00dc00c83df16ea0aac237802d017e3d840488586806f11545688037007a0da414e86f50e2e1c240ed4037a352170c1a98195276d00be02d809d0ce618540178083006e171c0628075008a00442c680a78b3e18da022c04501bd01d609280c50b8e00e43398501014e13742fb8a9b0e2e166c68580e500ea12542c685591545020e017867315a2020c065803b007a045c089859f1a161c5c09ac26d0f2a17b43cb411783de2a8a089cad10c2a19cc01e809d01b2040e0b486730c2a1c5c0ff823c80770274339803b01bd03de2378d0a81cb087c10a40df8c2a1a4a06cc6150b0e161405f863681972b4404e8673008a032c01e819706d20c8438b8f310b3e3d82065c67309f2170c065818d1a15032e33981130b0e02fc38b40838a02029c04140918b861252041c6150a4a020a02dc09d00b6032c09385c7071203140f0811701222a6a065c8350ce62b44065812d01b1016e41a809d0ce6185409782230196016c2cd81a51a15016e06285c7233a16243c0805a819720d43398ad10196036638b87930f2a13fc4b940cb906a167c1a886110961027633986150b821464455809d08ba020c062801105ea167c39e86f5028d020e3398615010606f204ec673013a185445585190b821f4481d803d018a00442c6859f1a164e7c38b8d00813b14642cc829f0a7101e600f828f00f2027451685650aba26140178a1e813b01e4147801f0ce618543e880cb01bd01e600f828f00f2027484d8455005e401204ec28f0ce618543e880cb020501e600f828f01b201e407d809d019b159409d409d805e093a03cc0d9003e027414792ef00f24014147809988aa2ada03cc0991a6600be58085130b3200bc29e8e37090201e40b84099813219cc2808455019a1bd46aa813500ea0da413b803d1a16171c3fe40cda7d60004464896109fa0c141bd8307075231f439b819d04ae033439090771149036600f828f0c2a19cc06585190b821f445ca8b630b323acc2c340cb8a32032a04ec09d01b2093c07d828f08aa158408e40d9813a0a3c06c80f701ca34ca07bc0d9013a053a06cc09d051e115480285990a2620d43398f2b005e18fa04ec28f0c2a19cc41a809d0a321f445ca80cb846e22a204ec5c10b323cac65f831f16c617e4a3c812d21f1007e00f83f480b32ca448d80d718d6032a00fc9d3134601641478165003e0274a7081ab01b213f43db8941128e24fc5948917161a) (q (ReplayFast.packedGroup 6 0x24441499219205a451c061808680bf011c02f80a70eae01b43db894b109a096c2a3406d8002001c03680bd088101b602380a700da370405480b50002017c053806d014205744e387b700ba25041968ccf1216332c86d40a1a606250449f8b29161a07240e2820326aa2732036c0a1138e1b8c03640a1814202a405380b58f6e250459480b480db017c03689e2816b13f484e93ea80db017c0538a51146627dc1b3806c81531f4400340a7800e029c049848e814f029c00384551b82024c02f85130152166429c83fb098d02a6000866b0562163c15d40a78126001c24780a18002001c30e851301d2494a04ac5130c3a00ac2d080ea8127000c000407581ba084202fc00700be123c00380dd00be084200bc0010a0202f417480170afe11e425e80f280e30004280867d05d2005c48c913309ee10dc038806f0151017e003805f00ea00a600085010cfa26d481685130b321aec01b90750a7201840b782ff0052104c25490550b8e087c4bf4075800e017c034407195a247ec01e40698002140433e89b5205a0b842898599005214f435d80370b8e29dc0188061032a2b440a98277043608f202fc001000e000c41a848f009f0004027813d1539001e023800680bb1edc59581c480830004939817905c60af413e403b8002105c03d8ee10a862afc1d18f57052d008692b8000800f09744e989c9007600843ab89bf000e18a415c809313c500ee4e989c9008200ec010800700ba1c841de405d80021bd430b8bd70d8a40b43d98aa302e61b0c3258689273d01063db893f161a251c48b8021000e18a402e8041067a1524609405d8042001c31487b7128e24fc48b8b0d067a01043058c0b20020a9408d4041a75e278404989f48077000400385131e1a166483a805f2009008612e802113a500be96e8000804300840178007008234cc01d800080833c3402092b30f6e251c48b89c5138227245ce89ca80b700042498268807f00040bc85b08043001c017803f1a66000441a85990082017438b805b0d8605cc30d84191b7e47b413c822903c6008427c862b0079008641a86a9004217d202dc0010a26166402e805b0e2e01c42a085af00d101c600084190822191403a406980021664289864f0a820ec400784ff090e2f8202ec0010b32144c096836100fa03c42a0829703b9016e00087170e06179c30d805c808300042cc85130c2e3644a438041089a01c201fc001005e001c094803b80062ada017c00100761edc49f8b0d128e245c4988941165226f400385190b82016c11689c9139a270c194872703520ae478482350f1e00bc4e588551bce185c73d84c3054a42643b8860d0c1e1b3c12b883b2996124c245803f23da0a5c438875f213d016e01d800700d23a9a01dc00700b600ec02f4075a05a003c9cc405b80020b942c1403b8002105c77b8521003e0ec42c7803a800f001c02d8075012a047c0a687b7127e2c347688c7d0b72075412780498002144c2cc87130926012203ac9d300b601d451789f113ba50cc049c2b90f6e14cc4a0893f1296024c5948b0d109a427480082130956249a03ac05b00ea277c4f9939d00db1edc299806d1282024c5948339213a1bb474e409386f6083a02dc05b000e093c000800700b603ec289859920ea033202dc05b138d01e606a80031a65016e4e9805b013a01d602d80070c061edc4a08947127e242c5948917161a02ac15289bd138a01d43a8802f1385016e00080070a26166483a8ffd0002144c2cc90750f6e250422c807900b637046c8803712da15b44e04079800241d40039376806f0ac4000402f8b260cec2c0402780020b8c2e08003207a2a740138d0a800f001c12e80370eae01e45178a3913e200bc4ee407993a6097401b89bd0eae001c4e1806d137d00de4e380070126290c50f89e900f23704371803714a1024e0038093013b000450a81fb0ad6000c4bd4093800e0ffc4de89cd0f6e250422c805b1b8200de01b8b950002170441a812f05ca0a042fc4037800217046e088350a0200dc12685fd00d60f34140402f94260ae43db8533128224fc4a5820f0b2200ba036c3310f6e14cc4a0893f1296083c2c88b29161a213419c8ed118fa01b435183a680f3180c3db89411216236402d406b8d9e37048db879880b71edc4a0890b0c062ca4055893f0576032488b833b08fa0ff4538824500d5011675e8550800f097400387b70002250448585110b321704743853907f650ec389805b1dfe161ca4582b119f60ee40b781eb0c4a3a52003c00704b900c6000817502d645fc07a40078346001c00085110b3214e41fd90750b821edc4a0893f1296242c586884d0062290c5b091170dc61c4c528818f1dfd00c628885990a720fec2a2943b00620cc4768806d18fa0dec1d384d30466210a018c0010a22166429c90750b821c4c02d8eff092604e40c78976800f14442cc85390b820b1400389d5106a2f2ca44903d1721007e2d088468013000403d90dd0b4a168418c4007858a277c4f489dd0ed200d2002c2a100030fd44d1825d008e00040038005038d000600380050001001e4068009014e0d0400384d70062007c3db82631282163c28c8b29033e1b3c05087fe800b011c03c8045000e135c002803108aa4c6a03cc00900f2029c1a0800709ae00c43db82631282163c2898b29033e429436780a11395) (ReplayFast.packedGroup 6 0x74000800729f20d34699812f106a00bc64d808d02bd008e000800705ca0d34063400f800214641a682950045001e0238006801b02b41084007800e003c5318007001e00341bb4027804e09fc16e824a801b0034108800d007e1aac753400d8002097400689cd099a01ec18782e120ea481c816853f0b1e173c4e3881907f6070c30289ca807f0004006810b099a02f4753401793220b7c4ba400f800e005c0078dc2802f000400b80031d4d005e0078007002e370a00dc0af1f860b7c1214017800e0b2c0078017003a0b3c0004017800201ec45880ba801f006c007848f0002022473b89c3001f006c00680070596005c01f8fb50002005c288800f22fe16ac1af806d28c900fe00b801b24b2000400b805f01fe16ac0db401b800e006c020803f01162e54003801b008200fc699800d000e006c020803f05960114a55800d013a09640d484f2808b00040bc80d3025e011401586ff0c9e12d425d840f0a5217dc0a08ebd03e20e3a022c00123da01143d890ea808b00040bc91ed21d62da48168f73005a0f6c06781e707820e7a01fc00102f20b2c001869103363344028808123da18649288415009a00fc2598f570b150106006810a807309c4507401b801a001c16580170216145c00d8fb5000205e4164807d0a221e1c015827506be04fc0db81390082052c83d8dd7047217c4141401781f2000200ac56b044d00360038015001a1d5c4e9801714c60ddc12e867f04220004170807b061e41d481692070a7e163c2e783e9065a06146c140178002001c5318377002e19fc12e82cb063e0734035902d03fa016c4b08189040616e439080ed043a147200bc0010cfe423c0388d3f002d00560008039000e01e4000800d000e0b2c33f827b106a011400a801b03721e6c3ce8ad1016a12fc09388e8808b000441a827b0cfe24ec06391ed09fe34ac5ea8ad1022a467201cc001000e0b2c01c8dc313a6000c00e825d106a04bc0534039800e021c00682cb0162147433f80390036020c022803d00ce14748a381b10cc90116222804480cf14742e840398002001c043800d059602c428e827b0cfe10f403380390f5e40b481d88ab08660f0475e8553020a0a141ed8407090e141201cc001000e10f416580b10a3a09ec33f80c3007202e40889147020a06c41428af507b6417c93181bb22f900e6000827b007214948d4918524a231040dd8392818714742a9843d0ba6175c05ccad11531021e00382cb010d02c600081950a1502be05882df02750036003800d0eae274c0578211000209744e9837714c60b8418784cd00f640b483a92070a7e163c2e783fb065a206462a89cb29e22d62057c00714c60ddc12e806b015b0ddc5318ea70153000448c8697015901ae00082e1061e133403d90dd1d4640b410483e90aa209dc2e785b90b9a178c2f0806b2259009e18b89fc801b0974000800d004e001c03cc0791b85003601380a9015e003455b40b5800247b45a28e3f2786094c0ac400d8b32144c00640af8152009c7da400d80022a7401b82b7001a04e2054c00100f2009e0008835000e0b2c0138dc313a6000c097801d014f02bc046815f04e60f641eb832d23da0de421f88e88147268416f8984810f0004097893b018e021c08a839f23da13fc3b188e8804f001c16585c1010e02545ca8835004d025628c85c1106a1664a44903d17962e4429c4087800210bc063405f840a0002003c00704b9013e41a804e80131aec00040078012001c04a808700be34ca04ac0010a321a74a4440878002002400385130b3241d422040498a720fec6c9804880c7018c699405b9b82242c59480c9199e016c19889eb13e220044f6405b93ba18140da4009801209040048dc10f6e250459480c91216017c02d89c1138e1004a1d40638a3219fc5ca85c101d9016e0048dc11396271c3db8941121618140984049940615b44bc400f8002144435d80310a5e0b8c86e85390036119c4c0803d032e48d2004c05f00921edc4a0893f16522c3400488390b1e003c02d8d33008e274c1c6818880b7163c02381510a321704a4380a30be9003e024805f0f6e250459480091072163c49f8b0d000e003c69980011aaa011c0a88513012a140c83a89d3031216e4073400f8b1e011c0a885190b82018a004c05f001234cc000805f0f6e2504594800f0d9e002402d80c9065a0514802405b8002017c0078009000e04f4699400f8012017c699800700921edc4a3893112822ca4291805b001e1c844e389cd0ad21b8c7a380730192128c23e405b8002001c04a91ed0a26187417181390b32016a004c00100be1edc4a08b29000e187428c80090d9e035c2c78087000243740e8400980021464003804900be1874004839701c21eca004c001000e1464024805f0c3a00249298047035e0fbc21140098002146430e8009012a1ecc036c0fd0271012602f80491a660004003805f00921cf430e851900da021e63d822524a501b60008087000d012603687b7127e2c3402380490b7206244e9406d80be001c0368d3300021cf4050800f1a7e01f42d2835c801f000430e80950d8e2f5c629902d273201f4123800e8143000439e813d129101b6003806d01421b3c15d80010b1e34fc0b188350b8204b43c285fa8143000400385190e7a021e30e8bd724a501b600085190e7a187433f903b043a))) (q (q (ReplayFast.packedGroup 6 0x144402880bd00ae02a430f950f00a5003e0038041012620d4025400b800e0014001861d0e7a02846e1800b0d9e098415d400b8286021416981070162016c1684005808e001400383010016370465d800f00b2004402e82bb0f6e036c4a08947127e242c594891b12622c34055862f011e215403e8a7111ba005c95982010456069c1bf837d159e010c52240179342290c52894fb14950046001801b0145003e0058dc1000a003c00840158006001c1808017143e075c50a401180062e5455b818f0b1e370c15d400f8a26002c65d8dc1000a000c007823f00de16641b1818f1a85003e2898007000602542cc88350012401481e8061006e4b440f48387014d002e001800b049601e4001800b04960054005800f02a2146400180070b32170465f85f90022458a005c00300422adc00381cb001601340f680968043001c002800d80a2144c01281cb00da025c62980b8800b011c01081a3000600bc01e8dc1197600d43b4800d004e016401f87b700ba0aec61083450686250449f8591000a242c5948137048a066201ac02f0042068c0018377006900fe13f89fc807b000c016824b0042005201ac03d00064a7c2b5898512f200d44bd403d800625d44f68a1f1426011450a402f8042000c55b80211386019c001803f197637040108003138e272401780d712ae243448a862f07f601945ca402f8a32001c0178041000601442c7883500ee1704a57862d182a04b42c3803d181e120c043400f800e003c0854067800e00844e18003001e00fe2b5824a8043011c033803f004232ec291800306ee4c0c15d894112162ca40648131138d00860108003005a092c03cc56504a9019e003803180a200bc033803101310086023802080b328cc5178a39035228c2010c10b00420162037c2bb0f6e163c4a083710a71016665d80950a8a00fc29181a300064c0c1bb89410576271c59480c901b6242c31880ab011e0014420850f026e062a010c021000d00fe01f8769010100fe023803e808b0b7401a403f9b821b3c0d18003000e00b451e8a331dc600fc013803513ed00fe2898051008200bc057808b011202c405b85a1016a043c82981c1081a36aa016c03f000d0086289805100f200940e5806d005a37f40ec400384ba00842ae80031389008602289c2801b285450f81a9142d000e003800d0186020c001802114c60aec3db858f12822ca4064832d00a2011c2e0851900de52bc2c381510bf212cc05f809d005a029401d80588043001c061802101663a9a041c0070006003406186cf00df014402385c102a2020c2cd8d0b00da027401d850900ea043404f80ad03d2155c32783e900dd020e28c85c100a252bc2c380110bf217d405f84ad09aa01b404e802d007a029401d81e5010608a2061c0070b821464128800d0103011c0854053810245fc2898052817b014463140018292000202bc057000102ee166800081730d3c0004085810a000205bc26b000102d613e8000816702f400040b182fe0002025c04b000102be2318000815b47d400040a9a69e0002053c6b500010276597800081330344000406f80de000204bcb070001024e09e8000811b1104000408b836e0002044c8130001021e18c8000800b00140ab40839be60002040c217000101fe1df800080fb00141a5407b9242000203cc427000101de71f800080eb0e2c000407189520002036d059000101ae82d800080cf371400040639972000202fcb970001016e03e800080b30b1c000405585860002028c295000101361aa800080830d34000403b82f6000201cc16f000100ce0bc8000805f0b8c000400d808e00344e94021800201ec751851100fe10644af400d800200bc003800d004218543398bb1006638dc59f8173008a342c551939f00720dd47b085f28067000437a871706ae02fc03b82971a71008601780210065008e01180008067011469940238046366a010c001000e00bc14a800d0042000c53187b7127e2c34022803302b61c8401d80b315d100ee30b8143001500ce53187b7127e2c344a389170a8a001c1bc89c90066272c66289bf138205dc08086528067000414a81cb1eaa002a010c00105d205e40698020805f001c006802f00760842017c5c10a323752006c25d008a003401780010006298c3db89411652001c020803304c501060018a630f6e2504594890b000e163c01c8dc10192010470a84f30a5a364a022c56f000100ce15a832d039600cc01cc001052a00e2017c00d0006001c01780750002298c00382950f6e25044858b29008a160415a832d0396008c6fe8b0715460152022c001052a163c02280398396008c01c4045938e370465d822f138500ce0198b06805f000403d851320ea14fc2d285a1081200b41c5816f2a1e085a006c25d0002001c14a82e1005e52ac0008007052a0b84031800c8083284c0958130801b0004003803f1b820a541708003197634cc2e08519001a07ec27987b70e6201644a0403f80020a5421381cb0046342c01ccaa30b16026424582d6805f0004003829505c202a410840238e820002001c00105ca001c14a834d00060b0c124806f165e2a8c097859b00220d4c08380970079007649f8b0d128e245c0038301141e263c50280b7140d000e0238001000e53e44e18001000e007400194f91a66159c2e0851904a200e200ec0230126) (ReplayFast.packedGroup 4 0x3c4e293b90f6e24fc5868001000e33142dc917f039d003600689c2801f00ac01d806a801b00040018090801300cc34580bb08ca1c5c02d8074800b1edc00080070742018c002800b0ad60022005c00700460002002c7b70002000c003806300320e840028015001215b4309801c801324fc5868947122e000c0038301130a25ec16c897c800b0304003400184ba011c0018005091e00346e0800b000a000c00380510002003c6e187b700ba25044a3893f065a2ca4498884b161a002417f8071138e01ec0aa8a4512fa292c4fa8a251332004c16082ac801300340058003001e370c6e082bb000a038c2c780010a26001c52f80370012188403080390c4e29b402f92d11179003e006800b1b82148c0018007006205441bb9303057601744a080db1216003c4fe8a930686129c74e400f80064c0c49f8b0d1b820ddc15d858f0a2636842dc86c10b0d000628980070006004405480bd15fe007c30f806d0001003600381f90009002e0018005091e00346e0800b0006003c11f87b712822ca4064832d000a001c02882ff00aa015c0148a5e801f00140058003000e01a40089004801b003c003802d0019003e001848f0009002e0018005091e0014001800b009e4014002804f001e370400185111b861edc15d89410b1e242c02487e88023)) (q (ReplayFast.packedGroup 2 0x240058009000a1edc4a389171262250448d8b29000e0c04521937d149629440fb82bb01922a44118822100e63b6a005c9c9139606a44e640098002001c0288b9900a22a8c03f81f50232064c004806300da0432004c6170dfe371a002c0050ad6000c4b640059386003400580050002000c003800905fe) (ReplayFast.packedGroup 1 0x1fa80470006001409d809b000a000c000813b0ada3c3408e4005800a0004003800306ed001e003800300c6370a002c001000a000c0464005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2439041 : (runProg 6 (evenMask 217) (s2439041,get4 s2439041 0) p2439041).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h27 h44 h45 h52 h58 h59 h64 h91 h112 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u109 := (R (R (R Z4068 u27 27) u45 45) u91 91)
  have good : Claims4 f s2439041 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3247,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u6 Z1060 6),Z4103,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1707,Z2488⟩,⟨⟨(R Z469 u66 66),Z3495,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1213 u72 72),Z1879,Z2681⟩,⟨⟨(R u7 Z706 7),Z3756,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u112 Z2054 112),Z2786⟩,⟨⟨(R Z895 u66 66),Z4029,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1549,(R u109 Z2317 109),Z2895⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u112 Z3300 112),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1099 70),Z4125,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1744 u66 66),(R u121 Z2529 121)⟩,⟨⟨Z559,Z3550,Z559,Z559⟩,Z1269,(R u6 Z1918 6),Z2697⟩,⟨⟨(R u112 Z769 112),Z3810,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1471,(R u121 (R u109 Z2109 109) 121),Z2806⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4047,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1587,(R u109 Z2360 109),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1139 71),Z4156,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1784,Z2579⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,(R Z1317 u122 122),Z1952,Z2742⟩,⟨⟨(R u65 Z821 65),Z3859,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1494,(R Z2168 u122 122),Z2835⟩,⟨⟨Z986,(R (R Z4065 u27 27) u91 91),Z986,Z986⟩,Z1623,(R u112 (R u109 Z2409 109) 112),(R (R (R Z3102 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z424,Z3384,Z424,Z424⟩,(R Z1184 u8 8),Z1831,Z2626⟩,⟨⟨(R u70 Z667 70),Z3665,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1400 u27 27),(R u71 Z2000 71),Z2762⟩,⟨⟨Z860,Z3882,Z860,Z860⟩,Z1519,(R u44 Z2231 44),Z2855⟩,⟨⟨(R Z1027 u5 5),Z4085,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1653 1),(R u112 Z2463 112),Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3260 u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u6 Z1069 6),Z4109,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1721,(R u57 Z2497 57)⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,(R u57 Z1223 57),Z1884,Z2685⟩,⟨⟨(R u71 Z721 71),Z3775,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1450,(R u57 Z2072 57),Z2791⟩,⟨⟨Z902,(R (R Z4033 u27 27) u91 91),Z902,Z902⟩,Z1563,(R (R u109 Z2326 109) u125 125),Z2899⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u112 Z3304 112),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1105,Z4129,Z1105,Z1105⟩,Z1752,Z2541⟩,⟨⟨(R Z575 u108 108),Z3563,(R Z575 u108 108),(R Z575 u108 108)⟩,(R Z1293 u58 58),(R u6 Z1924 6),Z2704⟩,⟨⟨Z777,Z3823,Z777,Z777⟩,(R Z1479 u125 125),Z2124,Z2812⟩,⟨⟨Z956,Z4051,Z956,Z956⟩,(R Z1610 u64 64),(R u109 Z2365 109),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3333,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1148 71),Z4160,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1795 u67 67),(R Z2588 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3615,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z830 65),Z3863,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1500,(R u44 Z2175 44),Z2839⟩,⟨⟨Z993,(R (R Z4071 u27 27) u91 91),Z993,Z993⟩,Z1628,(R u112 Z2413 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z440,Z3390,Z440,Z440⟩,Z1190,Z1838,(R Z2641 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,Z2005,Z2767⟩,⟨⟨Z872,Z4015,Z872,Z872⟩,Z1525,(R u44 Z2238 44),Z2859⟩,⟨⟨Z1035,Z4089,Z1035,Z1035⟩,(R u65 Z1670 65),(R u112 Z2470 112),(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3292,Z141,Z141⟩,⟨(R u6 Z1076 6),Z4113,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,(R u57 Z2505 57)⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3512,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R u57 Z1235 57),(R u109 Z1892 109),Z2689⟩,⟨⟨(R u71 Z729 71),Z3784,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1455,(R u121 Z2093 121),Z2796⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4037,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1575,Z2346,Z2904⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3308,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u7 Z1118 7),Z4148,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1768 u3 3),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R Z579 u108 108),Z3570,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1298,(R u70 Z1940 70),Z2722⟩,⟨⟨(R Z786 u72 72),Z3829,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1485,Z2135,Z2817⟩,⟨⟨(R Z974 u52 52),Z4057,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1614,(R u112 Z2369 112),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3352,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1155 71),Z4164,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3623,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1388,(R u7 Z1976 7),Z2754⟩,⟨⟨(R u65 Z837 65),Z3873,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1510,(R (R Z2217 u108 108) u123 123),Z2844⟩,⟨⟨Z1000,(R (R Z4075 u27 27) u91 91),Z1000,Z1000⟩,Z1635,(R u112 Z2418 112),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z451,Z3437,Z451,Z451⟩,Z1196,(R Z1847 u108 108),(R Z2646 u123 123)⟩,⟨⟨Z682,Z3710,Z682,Z682⟩,Z1419,Z2038,Z2776⟩,⟨⟨Z878,Z4019,Z878,Z878⟩,Z1530,(R u109 Z2303 109),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z1043,Z4095,Z1043,Z1043⟩,(R u65 Z1679 65),(R u112 Z2477 112),Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u112 Z3296 112),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1091 70),Z4119,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1736,(R u121 Z2522 121)⟩,⟨⟨Z527,Z3524,Z527,Z527⟩,(R u121 Z1252 121),(R u6 Z1909 6),Z2693⟩,⟨⟨Z739,Z3801,Z739,Z739⟩,Z1462,(R u121 (R u109 Z2102 109) 121),Z2802⟩,⟨⟨Z937,Z4043,Z937,Z937⟩,(R Z1583 u91 91),(R u112 (R u109 Z2356 109) 112),Z2909⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3317,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4152,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1777,Z2570⟩,⟨⟨(R u109 Z610 109),Z3593,(R u109 Z610 109),(R u109 Z610 109)⟩,Z1306,(R u70 Z1947 70),Z2729⟩,⟨⟨(R u1 Z802 1),Z3837,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R (R Z2164 u108 108) u122 122),Z2823⟩,⟨⟨Z979,Z4061,Z979,Z979⟩,Z1618,Z2382,Z3096⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3376,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1170,Z1812,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1392,(R u71 Z1993 71),Z2758⟩,⟨⟨Z849,Z3877,Z849,Z849⟩,Z1514,(R Z2222 u123 123),Z2849⟩,⟨⟨Z1004,Z4079,Z1004,Z1004⟩,Z1639,(R u109 Z2422 109),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z460,Z3446,Z460,Z460⟩,Z1204,(R Z1851 u108 108),Z2677⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1423 u91 91),(R u112 Z2045 112),Z2782⟩,⟨⟨Z886,Z4025,Z886,Z886⟩,Z1534,(R u109 Z2309 109),Z2888⟩,⟨⟨(R Z1053 u69 69),Z4099,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1687,(R u112 (R Z2484 u108 108) 112),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3257,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u6 Z1063 6),Z4106,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1710,(R u57 Z2490 57)⟩,⟨⟨(R Z471 u66 66),Z3496,(R Z471 u66 66),(R Z471 u66 66)⟩,(R Z1214 u72 72),(R u109 Z1880 109),Z2682⟩,⟨⟨(R u71 Z714 71),Z3757,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,(R Z2060 u72 72),Z2787⟩,⟨⟨(R Z896 u66 66),Z4030,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1550,(R u109 Z2320 109),Z2896⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3301,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u70 Z1100 70),Z4126,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1745 u66 66),(R u121 Z2531 121)⟩,⟨⟨Z564,Z3551,Z564,Z564⟩,Z1280,(R u6 Z1920 6),Z2698⟩,⟨⟨Z771,Z3811,Z771,Z771⟩,(R Z1476 u125 125),Z2117,Z2807⟩,⟨⟨Z951,(R (R Z4048 u27 27) u91 91),Z951,Z951⟩,Z1598,(R u109 Z2361 109),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3324,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u71 Z1142 71),Z4157,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1786,Z2580⟩,⟨⟨(R u109 Z619 109),Z3611,(R u109 Z619 109),(R u109 Z619 109)⟩,(R Z1318 u122 122),Z1958,Z2745⟩,⟨⟨(R u65 Z824 65),Z3860,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1496,(R (R Z2169 u108 108) u122 122),Z2836⟩,⟨⟨Z990,(R (R Z4066 u27 27) u91 91),Z990,Z990⟩,Z1625,(R u112 (R u109 Z2410 109) 112),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨Z427,Z3385,Z427,Z427⟩,(R Z1186 u8 8),Z1832,Z2627⟩,⟨⟨(R u70 Z668 70),Z3668,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1412,(R u71 Z2002 71),Z2764⟩,⟨⟨Z863,Z3883,Z863,Z863⟩,Z1520,(R u44 Z2232 44),Z2856⟩,⟨⟨Z1031,Z4086,Z1031,Z1031⟩,(R u1 Z1655 1),(R u112 Z2464 112),(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3261 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u6 Z1071 6),Z4110,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1722,(R u57 Z2499 57)⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,(R u57 Z1225 57),(R u109 Z1886 109),Z2686⟩,⟨⟨(R u71 Z723 71),Z3776,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1451,(R u57 Z2074 57),Z2792⟩,⟨⟨Z905,Z4034,Z905,Z905⟩,Z1564,(R (R u109 Z2327 109) u125 125),Z2901⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1110,Z4130,Z1110,Z1110⟩,Z1754,Z2548⟩,⟨⟨(R Z576 u108 108),Z3564,(R Z576 u108 108),(R Z576 u108 108)⟩,(R Z1294 u58 58),(R u6 Z1925 6),Z2707⟩,⟨⟨(R u112 Z778 112),Z3826,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1480 u125 125),Z2126,Z2813⟩,⟨⟨Z957,Z4052,Z957,Z957⟩,(R Z1611 u64 64),(R u112 Z2366 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3335,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1150 71),Z4161,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1796 u67 67),(R Z2589 u122 122)⟩,⟨⟨Z633,Z3616,Z633,Z633⟩,Z1375,(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z832 65),Z3864,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1502,Z2181,Z2840⟩,⟨⟨Z995,(R (R Z4072 u27 27) u91 91),Z995,Z995⟩,Z1629,(R u112 Z2414 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3412,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1191,Z1841,(R Z2642 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,Z2011,Z2768⟩,⟨⟨Z873,Z4016,Z873,Z873⟩,Z1526,(R u44 Z2239 44),Z2863⟩,⟨⟨Z1037,Z4090,Z1037,Z1037⟩,(R u65 Z1673 65),(R u112 Z2471 112),(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,(R u112 Z3293 112),Z161,Z161⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,Z2511⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3517,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1237 u27 27),(R u109 Z1895 109),Z2690⟩,⟨⟨(R u71 Z730 71),Z3786,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R u121 (R u109 Z2096 109) 121),Z2797⟩,⟨⟨Z925,Z4038,Z925,Z925⟩,Z1576,Z2348,Z2906⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u112 Z3309 112),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u7 Z1120 7),Z4149,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1773,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z580,Z3585,Z580,Z580⟩,Z1300,(R u70 Z1941 70),Z2724⟩,⟨⟨(R u1 Z795 1),Z3830,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R Z2142 u58 58),Z2818⟩,⟨⟨(R Z975 u52 52),Z4058,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1615,(R u112 Z2371 112),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3372,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2594⟩,⟨⟨(R u6 Z644 6),Z3633,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1389,(R u7 Z1978 7),Z2755⟩,⟨⟨Z840,Z3874,Z840,Z840⟩,Z1511,(R (R Z2219 u108 108) u123 123),Z2845⟩,⟨⟨Z1001,(R (R Z4076 u27 27) u91 91),Z1001,Z1001⟩,Z1636,(R u109 Z2419 109),Z3158⟩⟩,⟨⟨⟨Z454,Z3441,Z454,Z454⟩,Z1198,Z1848,Z2674⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,Z1420,(R u112 Z2039 112),Z2777⟩,⟨⟨Z880,Z4020,Z880,Z880⟩,Z1531,(R u109 Z2304 109),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z1045,Z4096,Z1045,Z1045⟩,(R u65 Z1681 65),(R u112 Z2481 112),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3297,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1093 70),Z4120,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1741 u66 66),(R u121 Z2523 121)⟩,⟨⟨Z548,Z3525,Z548,Z548⟩,(R u121 Z1260 121),(R u6 Z1912 6),Z2694⟩,⟨⟨Z745,Z3803,Z745,Z745⟩,Z1465,(R u121 Z2104 121),Z2803⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4044,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1584,(R u112 (R u109 Z2357 109) 112),Z2910⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3318,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1778,Z2571⟩,⟨⟨Z612,Z3596,Z612,Z612⟩,Z1307,(R u70 Z1949 70),Z2730⟩,⟨⟨(R u1 Z804 1),Z3839,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R Z2165 u108 108),Z2824⟩,⟨⟨Z980,Z4062,Z980,Z980⟩,Z1619,Z2399,(R (R (R Z3099 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3378,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1176,Z1826,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1393,(R u71 Z1994 71),Z2759⟩,⟨⟨Z854,Z3879,Z854,Z854⟩,Z1516,(R u44 Z2225 44),Z2850⟩,⟨⟨Z1013,Z4080,Z1013,Z1013⟩,Z1640,(R u109 Z2424 109),(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z463,Z3472,Z463,Z463⟩,Z1207,Z1852,Z2678⟩,⟨⟨(R u7 Z700 7),Z3749,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1424 u91 91),(R u112 Z2048 112),Z2783⟩,⟨⟨Z889,Z4026,Z889,Z889⟩,Z1538,(R u109 Z2311 109),Z2890⟩,⟨⟨(R Z1055 u69 69),Z4100,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1693,(R u112 Z2485 112),(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z3258 u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1065 6),Z4107,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1715 u2 2),(R u57 Z2493 57)⟩,⟨⟨(R Z472 u66 66),Z3498,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1215 u72 72),Z1881,Z2683⟩,⟨⟨(R u71 Z717 71),Z3763,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1433,Z2064,Z2788⟩,⟨⟨(R Z897 u66 66),Z4031,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1555 u27 27),(R (R u109 Z2323 109) u125 125),Z2897⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u112 Z3302 112),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z1102 70),Z4127,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1746,(R u121 Z2532 121)⟩,⟨⟨Z565,Z3553,Z565,Z565⟩,(R Z1291 u58 58),(R u6 Z1921 6),Z2699⟩,⟨⟨(R u112 Z772 112),Z3816,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1477 u125 125),(R u44 Z2118 44),Z2808⟩,⟨⟨Z952,Z4049,Z952,Z952⟩,Z1601,(R u109 Z2362 109),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3328,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u71 Z1144 71),Z4158,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1789,Z2583⟩,⟨⟨(R u109 Z622 109),Z3613,(R u109 Z622 109),(R u109 Z622 109)⟩,(R Z1319 u122 122),(R u7 Z1962 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3861,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1497,Z2170,Z2837⟩,⟨⟨Z991,(R (R Z4067 u27 27) u91 91),Z991,Z991⟩,Z1626,(R u112 (R u109 Z2411 109) 112),(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨Z431,Z3386,Z431,Z431⟩,(R Z1187 u8 8),Z1835,Z2630⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1413,(R u71 Z2003 71),Z2765⟩,⟨⟨(R Z866 u2 2),Z3884,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1522,(R u44 Z2233 44),Z2857⟩,⟨⟨Z1032,Z4087,Z1032,Z1032⟩,(R u1 Z1659 1),(R u112 Z2465 112),(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3263 u123 123) u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u6 Z1073 6),Z4111,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1724,(R u57 Z2502 57)⟩,⟨⟨Z507,Z3506,Z507,Z507⟩,(R u57 Z1226 57),(R u109 Z1889 109),Z2687⟩,⟨⟨(R u71 Z726 71),Z3778,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1452,(R u57 Z2080 57),Z2793⟩,⟨⟨Z911,Z4035,Z911,Z911⟩,Z1569,(R (R u109 Z2328 109) u125 125),Z2902⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u112 Z3306 112),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u7 Z1113 7),Z4131,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1760,Z2551⟩,⟨⟨(R Z577 u108 108),Z3566,(R Z577 u108 108),(R Z577 u108 108)⟩,(R Z1295 u58 58),(R u70 Z1935 70),Z2713⟩,⟨⟨(R u112 Z781 112),Z3827,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1481,(R u44 Z2128 44),Z2814⟩,⟨⟨Z962,Z4053,Z962,Z962⟩,(R Z1612 u64 64),(R u112 Z2367 112),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3339,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1152 71),Z4162,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1797 u67 67),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z635 6),Z3619,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3866,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1508,(R Z2196 u59 59),Z2841⟩,⟨⟨Z998,(R (R Z4073 u27 27) u91 91),Z998,Z998⟩,Z1630,(R u112 Z2415 112),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z448,Z3415,Z448,Z448⟩,Z1193,Z1844,(R Z2644 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3703,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2017,Z2770⟩,⟨⟨Z875,(R (R Z4017 u27 27) u91 91),Z875,Z875⟩,Z1528,(R u44 Z2243 44),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z1039,Z4091,Z1039,Z1039⟩,(R u65 Z1675 65),(R u112 Z2475 112),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3294,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u70 Z1086 70),Z4117,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1731,(R u121 Z2516 121)⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3519,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,(R u121 Z1249 121),(R Z1901 u69 69),Z2691⟩,⟨⟨(R u71 Z732 71),Z3787,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,(R u121 Z2098 121),Z2800⟩,⟨⟨Z928,Z4041,Z928,Z928⟩,(R Z1581 u91 91),(R (R Z2351 u45 45) u48 48),Z2907⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u112 Z3310 112),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u7 Z1122 7),Z4150,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1774,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3589,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,Z1301,(R u70 Z1944 70),Z2725⟩,⟨⟨(R u1 Z798 1),Z3833,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,Z2150,Z2819⟩,⟨⟨(R Z977 u52 52),Z4059,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1616,Z2372,Z3052⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3373,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,(R u44 Z1804 44),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1390,(R u71 Z1988 71),Z2756⟩,⟨⟨Z845,Z3875,Z845,Z845⟩,Z1512,(R (R Z2220 u108 108) u123 123),Z2846⟩,⟨⟨Z1002,Z4077,Z1002,Z1002⟩,Z1637,(R u109 Z2420 109),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z457,Z3443,Z457,Z457⟩,Z1200,(R Z1849 u108 108),Z2675⟩,⟨⟨(R u7 Z688 7),Z3730,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,(R u112 Z2042 112),Z2780⟩,⟨⟨Z882,Z4021,Z882,Z882⟩,Z1532,(R u109 Z2306 109),Z2886⟩,⟨⟨Z1048,Z4097,Z1048,Z1048⟩,(R u65 Z1682 65),(R u112 (R Z2482 u108 108) 112),(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u112 Z3298 112),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u70 Z1095 70),Z4121,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1742 u66 66),(R u121 Z2525 121)⟩,⟨⟨Z554,Z3545,Z554,Z554⟩,(R u121 Z1261 121),(R u6 Z1914 6),Z2695⟩,⟨⟨(R (R Z761 u8 8) u48 48),Z3805,(R (R Z761 u8 8) u48 48),(R (R Z761 u8 8) u48 48)⟩,Z1466,(R u121 Z2106 121),Z2804⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4045,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,(R Z1585 u91 91),(R u112 (R u109 Z2358 109) 112),Z2911⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3319,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u7 Z1129 7),Z4154,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1780,Z2573⟩,⟨⟨(R u109 Z613 109),Z3602,(R u109 Z613 109),(R u109 Z613 109)⟩,Z1309,(R u70 Z1950 70),Z2736⟩,⟨⟨(R u1 Z806 1),Z3854,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R (R Z2166 u108 108) u122 122),Z2833⟩,⟨⟨Z981,(R (R Z4063 u27 27) u91 91),Z981,Z981⟩,Z1620,Z2401,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z417,Z3380,Z417,Z417⟩,Z1178,Z1828,(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1394,(R u71 Z1997 71),Z2760⟩,⟨⟨Z856,Z3880,Z856,Z856⟩,Z1517,(R u44 Z2226 44),Z2853⟩,⟨⟨Z1019,Z4083,Z1019,Z1019⟩,(R u1 Z1644 1),Z2425,Z3198⟩⟩,⟨⟨⟨Z466,Z3488,Z466,Z466⟩,(R Z1210 u72 72),(R (R Z1874 u5 5) u45 45),Z2679⟩,⟨⟨(R u7 Z701 7),Z3752,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1425 u91 91),Z2049,Z2784⟩,⟨⟨(R Z892 u66 66),Z4027,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1543,(R u109 Z2313 109),Z2891⟩,⟨⟨(R Z1056 u69 69),Z4101,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1701,(R u112 (R Z2486 u108 108) 112),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3259 u123 123) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u6 Z1067 6),Z4108,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1720,(R u57 Z2496 57)⟩,⟨⟨(R Z473 u66 66),Z3500,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1216,(R u109 Z1883 109),Z2684⟩,⟨⟨(R u71 Z720 71),Z3765,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1439,(R u57 Z2067 57),Z2790⟩,⟨⟨Z898,Z4032,Z898,Z898⟩,Z1562,(R (R u109 Z2325 109) u125 125),Z2898⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3303,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1103 70),Z4128,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2537⟩,⟨⟨Z570,Z3555,Z570,Z570⟩,(R Z1292 u58 58),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u112 Z775 112),Z3817,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1478 u125 125),Z2122,Z2811⟩,⟨⟨Z953,Z4050,Z953,Z953⟩,(R Z1609 u64 64),(R u109 Z2363 109),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3331,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u71 Z1146 71),Z4159,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1794 u67 67),Z2586⟩,⟨⟨(R u109 Z625 109),Z3614,(R u109 Z625 109),(R u109 Z625 109)⟩,(R Z1320 u122 122),(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z3862,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1499,(R u44 Z2171 44),Z2838⟩,⟨⟨Z992,(R (R Z4070 u27 27) u91 91),Z992,Z992⟩,Z1627,(R u112 (R u109 Z2412 109) 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z437,Z3388,Z437,Z437⟩,(R Z1189 u8 8),Z1837,Z2639⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1414,(R u71 Z2004 71),Z2766⟩,⟨⟨(R Z868 u2 2),Z3886,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1523,(R u44 Z2237 44),Z2858⟩,⟨⟨Z1034,Z4088,Z1034,Z1034⟩,Z1661,(R u112 Z2469 112),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3291,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u6 Z1074 6),Z4112,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,(R u57 Z2503 57)⟩,⟨⟨Z513,Z3510,Z513,Z513⟩,(R u57 Z1234 57),Z1890,Z2688⟩,⟨⟨(R u71 Z727 71),Z3780,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1453,(R Z2086 u45 45),Z2794⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4036,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1570,Z2329,Z2903⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u112 Z3307 112),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1763,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R Z578 u108 108),Z3568,(R Z578 u108 108),(R Z578 u108 108)⟩,Z1297,(R u70 Z1938 70),Z2721⟩,⟨⟨(R u112 Z784 112),Z3828,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1482,(R u44 Z2130 44),Z2815⟩,⟨⟨(R Z973 u52 52),Z4056,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1613 u64 64),(R u112 Z2368 112),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3341,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1153 71),Z4163,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1798 u67 67),(R Z2592 u122 122)⟩,⟨⟨(R u6 Z638 6),Z3620,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u7 Z1973 7),Z2753⟩,⟨⟨(R u65 Z835 65),Z3868,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1509,Z2214,Z2843⟩,⟨⟨Z999,(R (R Z4074 u27 27) u91 91),Z999,Z999⟩,Z1634,(R u112 Z2416 112),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z450,Z3417,Z450,Z450⟩,Z1194,(R Z1846 u108 108),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3708,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1418,(R (R Z2033 u8 8) u48 48),Z2771⟩,⟨⟨Z876,Z4018,Z876,Z876⟩,Z1529,(R (R u44 Z2249 44) u48 48),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z1041,Z4092,Z1041,Z1041⟩,(R u65 Z1676 65),(R u112 Z2476 112),Z3211⟩⟩⟩,⟨⟨⟨⟨Z187,Z3295,Z187,Z187⟩,⟨(R u70 Z1089 70),Z4118,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1733,(R u121 Z2519 121)⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3521,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,(R u121 Z1251 121),Z1905,Z2692⟩,⟨⟨Z735,Z3789,Z735,Z735⟩,Z1460,(R u121 Z2100 121),Z2801⟩,⟨⟨Z931,Z4042,Z931,Z931⟩,(R Z1582 u91 91),(R (R Z2353 u45 45) u48 48),Z2908⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3312,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4151,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1775,Z2568⟩,⟨⟨Z609,Z3591,Z609,Z609⟩,Z1303,(R u70 Z1946 70),Z2726⟩,⟨⟨(R u1 Z800 1),Z3835,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,Z2161,Z2821⟩,⟨⟨Z978,Z4060,Z978,Z978⟩,Z1617,Z2374,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3375,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,(R u44 Z1810 44),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1391,(R u71 Z1991 71),Z2757⟩,⟨⟨Z847,Z3876,Z847,Z847⟩,Z1513,(R (R Z2221 u108 108) u123 123),Z2847⟩,⟨⟨Z1003,Z4078,Z1003,Z1003⟩,Z1638,(R u109 Z2421 109),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z459,Z3445,Z459,Z459⟩,Z1202,(R Z1850 u108 108),Z2676⟩,⟨⟨(R u7 Z694 7),Z3743,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1422 u91 91),Z2043,Z2781⟩,⟨⟨Z884,Z4022,Z884,Z884⟩,Z1533,(R u109 Z2307 109),Z2887⟩,⟨⟨(R Z1051 u69 69),Z4098,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1684 65),(R u112 (R Z2483 u108 108) 112),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3299,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u70 Z1097 70),Z4122,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1743 u66 66),(R u121 Z2528 121)⟩,⟨⟨Z556,Z3546,Z556,Z556⟩,(R Z1263 u91 91),(R u6 Z1915 6),Z2696⟩,⟨⟨Z768,Z3806,Z768,Z768⟩,Z1468,(R u121 (R u109 Z2107 109) 121),Z2805⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z4046,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1586 u91 91),(R u112 (R u109 Z2359 109) 112),(R u57 Z2923 57)⟩⟩,⟨⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R u7 Z1130 7),Z4155,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1783,Z2577⟩,⟨⟨(R u109 Z616 109),Z3608,(R u109 Z616 109),(R u109 Z616 109)⟩,Z1312,(R u70 Z1951 70),Z2738⟩,⟨⟨(R u1 Z811 1),Z3858,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1493,(R (R Z2167 u108 108) u122 122),Z2834⟩,⟨⟨Z985,(R (R Z4064 u27 27) u91 91),Z985,Z985⟩,Z1621,(R (R Z2404 u45 45) u48 48),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩⟩,⟨⟨⟨Z421,Z3382,Z421,Z421⟩,Z1181,Z1829,Z2623⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1395,(R u71 Z1999 71),Z2761⟩,⟨⟨Z858,Z3881,Z858,Z858⟩,Z1518,(R u44 Z2227 44),Z2854⟩,⟨⟨(R Z1025 u5 5),Z4084,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1647 1),Z2427,Z3199⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3491,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1212 u72 72),(R (R Z1876 u5 5) u45 45),Z2680⟩,⟨⟨(R u7 Z704 7),Z3754,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1426 u91 91),(R u112 Z2051 112),Z2785⟩,⟨⟨(R Z894 u66 66),Z4028,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1544,(R u109 Z2315 109),Z2892⟩,⟨⟨Z1057,Z4102,Z1057,Z1057⟩,Z1705,(R u112 (R Z2487 u108 108) 112),Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2439041 ok2439041)
