import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2458312 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3178773) (lf 286739) (lf 286739)) (lf 1400875) (lf 56630687899719) (lf 69825498701903)) (node (node (lf 117108525703317) (lf 3408215) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 7315497029) (lf 129757741613220)) (node (node (lf 120409073868947) (lf 119856968712216) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119897) (lf 51132995510293) (lf 16980484325)) (node (node (lf 6644080675) (lf 2031736) (lf 6644080675) (lf 6644080675)) (lf 1135011022429913244) (lf 1794139) (lf 68726792364093))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (lf 837765199746654370) (lf 1035945575462789314) (lf 122610245099727)) (node (node (lf 10256777031044749778962) (lf 3309923) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 33538661834773) (lf 5302214727) (lf 8121016421)) (node (node (lf 10805813403) (lf 136350717116456) (lf 10805813403) (lf 10805813403)) (lf 1116994424628740248) (lf 990910679573217428) (lf 17114718443)) (node (node (lf 95119098552483) (lf 125358553464916) (lf 95119098552483) (lf 95119098552483)) (lf 140200551866527) (lf 9224371956933029675210) (lf 1720444884026638398))) (node (node (node (lf 1812127763) (lf 3506487) (lf 1812127763) (lf 1812127763)) (lf 12684992677) (lf 936859236700815496) (lf 1585320401457250336)) (node (node (lf 1253401) (lf 3539315) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 61030076801099)) (node (node (lf 2080595991) (lf 139650057355316) (lf 2080595991) (lf 2080595991)) (lf 105016045559963) (lf 119311441649815) (lf 1958125)) (node (node (lf 56628540137507) (lf 128657491050586) (lf 56628540137507) (lf 56628540137507)) (lf 13356277955) (lf 68725987057749) (lf 2072801))) (node (node (node (lf 29138736029715) (lf 3227975) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 129206509461699) (lf 7181459491)) (node (node (lf 7969822190145161560200) (lf 3506557) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841239) (lf 6107619411) (lf 1941613)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 136903762043081) (lf 2039929)) (node (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (lf 112713432342723) (lf 139103322218709) (lf 3547567)))) (node (node (node (node (lf 1597587) (lf 3227927) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 113812943986883) (lf 69825364451407)) (node (node (lf 954848893111279762) (lf 3359067) (lf 954848893111279762) (lf 954848893111279762)) (lf 12282405043) (lf 14832738507) (lf 7449927751)) (node (node (lf 981886983952621714) (lf 128653061865496) (lf 981886983952621714) (lf 981886983952621714)) (lf 101717107974313) (lf 12544200348022960848916) (lf 16980484269)) (node (node (lf 11476967587) (lf 117661166649416) (lf 11476967587) (lf 11476967587)) (lf 34638576148527) (lf 12765570287955625001034) (lf 1711436585126035516))) (node (node (node (lf 385055) (lf 3260715) (lf 385055) (lf 385055)) (lf 3020251173) (lf 44535120453701) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3359083) (lf 100615985504407) (lf 100615985504407)) (lf 11363446580124630417428) (lf 7449731143) (lf 8121016361)) (node (node (lf 10805813397) (lf 102266661453876) (lf 10805813397) (lf 10805813397)) (lf 34638710399019) (lf 1761367) (lf 16040911055)) (node (node (lf 125905692565667) (lf 138552693194836) (lf 125905692565667) (lf 125905692565667)) (lf 1144019321196298414) (lf 9224362949183415074970) (lf 17114816703))) (node (node (node (lf 5570256915) (lf 3359035) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 1663051) (lf 15101321433)) (node (node (lf 10330428900450345598984) (lf 3424633) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 34638441930775) (lf 1513254010252525640) (lf 13355938164705535279146)) (node (node (lf 6375596055) (lf 116560447045686) (lf 6375596055) (lf 6375596055)) (lf 105015911276715) (lf 999917878962176198) (lf 1958065)) (node (node (lf 127004935774371) (lf 125359358771296) (lf 127004935774371) (lf 127004935774371)) (lf 14161600707) (lf 68725718556749) (lf 3187075))) (node (node (node (lf 46731190542357) (lf 3162443) (lf 46731190542357) (lf 46731190542357)) (lf 8781505959783715651750) (lf 1053955576194228418) (lf 6778806309)) (node (node (lf 50031738707987) (lf 3408255) (lf 50031738707987) (lf 50031738707987)) (lf 828762948696850582) (lf 6107586579) (lf 68726792429645)) (node (node (lf 1297054836638056472) (lf 128655343566906) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 68723570810925) (lf 136904298930389) (lf 17114833147)) (node (node (lf 101716168335525) (lf 138554169589866) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 9298167940976811344076) (lf 3178765)))) (node (node (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 127007486189767) (lf 123710025195735)) (node (node (lf 30238247673875) (lf 3277149) (lf 30238247673875) (lf 30238247673875)) (lf 12550856883) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 4093878299) (lf 98967321215016) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 121510330785941) (lf 1957999)) (node (node (lf 801734203301724323) (lf 126457259802696) (lf 801734203301724323) (lf 801734203301724323)) (lf 69823216705567) (lf 12765570287405265141786) (lf 16980484285))) (node (node (node (lf 1695903) (lf 3391797) (lf 1695903) (lf 1695903)) (lf 7315234853) (lf 114912455614661) (lf 8265145767599913156766)) (node (node (lf 118208171532435) (lf 3342701) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 14966989007) (lf 6778593321)) (node (node (lf 14832345237) (lf 117659824472116) (lf 14832345237) (lf 14832345237)) (lf 34638576115739) (lf 1540282755446358038) (lf 140203773485287)) (node (node (lf 125906229469349) (lf 125358687682646) (lf 125906229469349) (lf 125906229469349)) (lf 1597507) (lf 53332555817037) (lf 1148555359906676926))) (node (node (node (lf 14161191059) (lf 3277117) (lf 14161191059) (lf 14161191059)) (lf 4228243495) (lf 12175256455500821782594) (lf 6913040483)) (node (node (lf 101715094462601) (lf 3539321) (lf 101715094462601) (lf 101715094462601)) (lf 11437233557518980268054) (lf 14027432137) (lf 130307900137643)) (node (node (lf 12819112095) (lf 125356540198966) (lf 12819112095) (lf 12819112095)) (lf 7010609527555859234970) (lf 999917328870719638) (lf 811091)) (node (node (lf 100617059360931) (lf 138553498501216) (lf 100617059360931) (lf 100617059360931)) (lf 46734143692867) (lf 123709890977997) (lf 3260675))) (node (node (node (lf 10182981046451145187346) (lf 3211601) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11879686313) (lf 1679437) (lf 7315693637)) (node (node (lf 102815008792731) (lf 92369177608216) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813353) (lf 14295916691) (lf 16980484331)) (node (node (lf 123705863938201) (lf 1638472) (lf 123705863938201) (lf 123705863938201)) (lf 103916399665309) (lf 136903762026649) (lf 17114816747)) (node (node (lf 101716705222821) (lf 139654889193596) (lf 101716705222821) (lf 101716705222821)) (lf 125908377215173) (lf 9298167940976408625308) (lf 3293453)))) (node (node (node (node (lf 13423018121) (lf 3277083) (lf 13423018121) (lf 13423018121)) (lf 102816082649251) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3440993) (lf 47832447000599) (lf 47832447000599)) (lf 12550824083) (lf 8707854109071898132676) (lf 130857387475110)) (node (node (lf 4093878293) (lf 116559507521576) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 119311307415701) (lf 69826438291535)) (node (node (lf 29140078370853) (lf 139651399532616) (lf 29140078370853) (lf 29140078370853)) (lf 105015911309487) (lf 121510733439179) (lf 69826438225983))) (node (node (node (lf 1543675923) (lf 3522869) (lf 1543675923) (lf 1543675923)) (lf 12684992683) (lf 114912455614601) (lf 9371950412022486253726)) (node (node (lf 963857191877664914) (lf 3359091) (lf 963857191877664914) (lf 963857191877664914)) (lf 846777897163571364) (lf 16040714443) (lf 61030211084363)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (lf 11584825526706189451290) (lf 119311441748167) (lf 140203773485231)) (node (node (lf 1026919682631049378) (lf 138552827412566) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 6644342851) (lf 51133398294557) (lf 17114800353))) (node (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (lf 11879702695) (lf 120410282221763) (lf 7181492323)) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 5839167571) (lf 1071986469458493610)) (node (node (lf 14966579355) (lf 138550679928886) (lf 14966579355) (lf 14966579355)) (lf 9224218816401005428890) (lf 119311441764505) (lf 2056403)) (node (node (lf 819750800968704162) (lf 136354743648356) (lf 819750800968704162) (lf 819750800968704162)) (lf 55531042054213) (lf 121510733455517) (lf 3416479))) (node (node (node (lf 99516339626131) (lf 3424597) (lf 99516339626131) (lf 99516339626131)) (lf 3959857203) (lf 7315497035) (lf 15839568068)) (node (node (lf 120409073885339) (lf 1245208) (lf 120409073885339) (lf 120409073885339)) (lf 66524279136297) (lf 14698569923) (lf 130307900350669)) (node (node (lf 123156108116120) (lf 1835104) (lf 123156108116120) (lf 123156108116120)) (lf 139100905971885) (lf 9150593986187843240136) (lf 16846250171)) (node (lf 792726454291169416) (lf 1026937276964839618) (lf 69825498701915) (lf 3244303))))) (node (node (node (node (node (lf 548883) (lf 3195157) (lf 548883) (lf 548883)) (lf 58827831877675) (lf 56630687883331) (lf 69825498701855)) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (lf 3691405331) (lf 7315628109) (lf 1892455)) (node (node (lf 837756402579759250) (lf 123155503644696) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279021593) (lf 1531274456545771588) (lf 15906676941)) (node (node (lf 2886000675) (lf 2064508) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 52233044189259) (lf 208915598770268))) (node (node (node (lf 1679517) (lf 3227941) (lf 1679517) (lf 1679517)) (lf 1053937981860438178) (lf 1035945575865450695) (lf 140202699612375)) (node (node (lf 87421443301523) (lf 3424613) (lf 87421443301523) (lf 87421443301523)) (lf 33538661720085) (lf 6375989323) (lf 6913040457)) (node (node (lf 10537361557) (lf 138549740404776) (lf 10537361557) (lf 10537361557)) (lf 1116994424628641944) (lf 972894631594852500) (lf 16040943823)) (node (node (lf 99517145063587) (lf 126458065109076) (lf 99517145063587) (lf 99517145063587)) (lf 140200551833775) (lf 8191345281055680184474) (lf 1720444884026638398))) (node (node (node (lf 3422740499) (lf 3522871) (lf 3422740499) (lf 3422740499)) (lf 15906218149) (lf 972888033719779464) (lf 1585320401323032608)) (node (node (lf 18143619768341) (lf 3252619) (lf 18143619768341) (lf 18143619768341)) (lf 1499191) (lf 1712209) (lf 61030076801067)) (node (node (lf 4228112411) (lf 102266795671606) (lf 4228112411) (lf 4228112411)) (lf 103916399648939) (lf 122609976631447) (lf 16040960209)) (node (node (lf 56628540203047) (lf 136354072559706) (lf 56628540203047) (lf 56628540203047)) (lf 13624713411) (lf 53332555767837) (lf 2040033))) (node (node (node (lf 46730922074131) (lf 3342663) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 129207314800843) (lf 106993846205060452603936802)) (node (node (lf 1269787) (lf 3539325) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 5839151171) (lf 68726792478821)) (node (node (lf 1318945) (lf 123157785346106) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 119311441666201) (lf 25233924152)) (node (node (lf 22542605918217) (lf 138553901154406) (lf 22542605918217) (lf 22542605918217)) (lf 117111478853827) (lf 123709890928797) (lf 3383707)))) (node (node (node (node (lf 1597603) (lf 3277079) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 118210990497987) (lf 69825364451359)) (node (node (lf 954862087250813074) (lf 3391835) (lf 954862087250813074) (lf 954862087250813074)) (lf 12550840499) (lf 15906480331) (lf 61029808365639)) (node (node (lf 1286173) (lf 136349643374616) (lf 1286173) (lf 1286173)) (lf 101717107974297) (lf 1531274456545656852) (lf 139104127590605)) (node (node (lf 12013838499) (lf 119860189937736) (lf 12013838499) (lf 12013838499)) (lf 34638576148511) (lf 12765570287955625000986) (lf 1711436585126035516))) (node (node (node (lf 647199) (lf 3309867) (lf 647199) (lf 647199)) (lf 4094009387) (lf 4899528773) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3391851) (lf 118208171548823) (lf 118208171548823)) (lf 11363464594523139899412) (lf 7449862223) (lf 6912811049)) (node (node (lf 12684894365) (lf 1474612) (lf 12684894365) (lf 12684894365)) (lf 34638710399003) (lf 52232641470487) (lf 16040911023)) (node (node (lf 125906229436579) (lf 139652204838996) (lf 125906229436579) (lf 125906229436579)) (lf 1144019321196298398) (lf 9224371956382669815962) (lf 17114718431))) (node (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (lf 7449485359) (lf 58829979623499) (lf 15101321425)) (node (node (lf 84122774184073) (lf 3449251) (lf 84122774184073) (lf 84122774184073)) (lf 34638307680279) (lf 114912858317001) (lf 13355929156955920744490)) (node (node (lf 6375858207) (lf 117659958689846) (lf 6375858207) (lf 6375858207)) (lf 105015911276699) (lf 999917878962176150) (lf 1941713)) (node (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 14161633475) (lf 68725718556701) (lf 3195139))) (node (node (node (lf 46732801155093) (lf 3195211) (lf 46732801155093) (lf 46732801155093)) (lf 167129056133164) (lf 1053962173398221003) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3441023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552431766) (lf 14430150867) (lf 68726792429613)) (node (node (lf 1297089471455674396) (lf 136351925076026) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 68723570810909) (lf 123709622493337) (lf 16980599019)) (node (node (lf 92919941079177) (lf 139653681234026) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 8265136760400524181660) (lf 3195149)))) (node (node (node (node (lf 145140366901257) (lf 3162395) (lf 145140366901257) (lf 145140366901257)) (lf 102815948431523) (lf 127008023060679) (lf 123710025195727)) (node (node (lf 47830433718291) (lf 3318163) (lf 47830433718291) (lf 47830433718291)) (lf 12282388643) (lf 14832738501) (lf 131407143297191)) (node (node (lf 6241361947) (lf 100066832859176) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 117112149942421) (lf 69826438324327)) (node (node (lf 1351717) (lf 128656283091016) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 122610379350219) (lf 16980353213))) (node (node (node (lf 1695919) (lf 3424565) (lf 1695919) (lf 1695919)) (lf 7315365933) (lf 119310502125765) (lf 9371954918371161194654)) (node (node (lf 118209782145171) (lf 3285391) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 16040730831) (lf 8120770601)) (node (node (lf 14832607389) (lf 119858847760436) (lf 14832607389) (lf 14832607389)) (lf 11584834534455804051498) (lf 1540278906820018198) (lf 131407411994831)) (node (node (lf 125906229502117) (lf 126458199326806) (lf 125906229502117) (lf 125906229502117)) (lf 4765294659) (lf 68725987057755) (lf 17114833145))) (node (node (node (lf 10403111059) (lf 3277119) (lf 10403111059) (lf 10403111059)) (lf 7449468967) (lf 12175328513094859710530) (lf 7181475939)) (node (node (lf 119309428007063) (lf 3187075) (lf 119309428007063) (lf 119309428007063)) (lf 11437260579666835849238) (lf 15101206729) (lf 131407411765419)) (node (node (lf 14966595743) (lf 126456051843126) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029098) (lf 123709622509781) (lf 811059)) (node (node (lf 127005338427555) (lf 139653010145376) (lf 127005338427555) (lf 127005338427555)) (lf 46734412128323) (lf 123709890977949) (lf 3293443))) (node (node (node (lf 86321931657363) (lf 3342673) (lf 86321931657363) (lf 86321931657363)) (lf 97318457409704) (lf 5436448843) (lf 6778560549)) (node (node (lf 120407194837147) (lf 98966247473176) (lf 120407194837147) (lf 120407194837147)) (lf 31339772813337) (lf 14698602707) (lf 15906726093)) (node (node (lf 88521290514584) (lf 1736788) (lf 88521290514584) (lf 88521290514584)) (lf 139100906021045) (lf 123709622395033) (lf 17114816731)) (node (lf 97318121808009) (lf 125908377247941) (lf 1826911) (lf 3326221)))) (node (node (node (node (lf 13423149193) (lf 3440925) (lf 13423149193) (lf 13423149193)) (lf 129204361715875) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 47832446984211) (lf 3490145) (lf 47832446984211) (lf 47832446984211)) (lf 6863008549520194945170) (lf 5436465223) (lf 15503769766)) (node (node (lf 6241361941) (lf 123156577386536) (lf 6241361941) (lf 6241361941)) (lf 136901614182553) (lf 121510330671253) (lf 69826438291503)) (node (node (lf 55528894308389) (lf 117661971955796) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309471) (lf 121510733373595) (lf 210015244632158))) (node (node (node (lf 1812111379) (lf 3359031) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 119311039013061) (lf 1843297)) (node (node (lf 963870386017198226) (lf 3391859) (lf 963870386017198226) (lf 963870386017198226)) (lf 846777897163571348) (lf 14966972615) (lf 61030211084331)) (node (node (lf 2214846487) (lf 128654940913716) (lf 2214846487) (lf 2214846487)) (lf 11584834533905444192282) (lf 119311441748119) (lf 140203773452495)) (node (node (lf 1026919682631073957) (lf 139652339056726) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 5033746499) (lf 68725718605901) (lf 2089185))) (node (node (node (lf 14161240211) (lf 3227973) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 129206375243971) (lf 6913024067)) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 6107603027) (lf 9224444023324234301610)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 9224227823600260169882) (lf 123709622509769) (lf 2056371)) (node (node (lf 1035923583082487970) (lf 138553766936676) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 55531042086981) (lf 139103053766861) (lf 3449251))) (node (node (node (lf 117108525670547) (lf 3490133) (lf 117108525670547) (lf 117108525670547)) (lf 3557187619) (lf 5436448837) (lf 15839568036)) (node (node (lf 102815008776339) (lf 109961363914776) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136281) (lf 14698569875) (lf 130307900350637)) (node (node (lf 1335331) (lf 1867876) (lf 1335331) (lf 1335331)) (lf 139100905971869) (lf 8265118743802991411352) (lf 16846119099)) (node (lf 828755251310133384) (lf 1630279) (lf 53332690001999) (lf 3260687))))) (node (node (node (node (node (lf 141841429446674) (lf 3227925) (lf 141841429446674) (lf 141841429446674)) (lf 58827831894059) (lf 56630687948871) (lf 52232909938767)) (node (node (lf 117110136348821) (lf 3490135) (lf 117110136348821) (lf 117110136348821)) (lf 3959840803) (lf 14027432139) (lf 7449927779)) (node (node (lf 981871590655615122) (lf 125354526933016) (lf 981871590655615122) (lf 981871590655615122)) (lf 11511025036863824265240) (lf 1531274456545771540) (lf 15906676909)) (node (node (lf 6644129827) (lf 2080894) (lf 6644129827) (lf 6644129827)) (lf 1135011022027194524) (lf 52233044189211) (lf 208915598770236))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (lf 1053944578930204834) (lf 1035945575865442498) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3424615) (lf 100615582834835) (lf 100615582834835)) (lf 11363464596172608782372) (lf 7449731147) (lf 6913040425)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 1116994424494424216) (lf 990909030104334484) (lf 16040943791)) (node (node (lf 125905424130211) (lf 128657088397396) (lf 125905424130211) (lf 125905424130211)) (lf 140200551833759) (lf 9224371956933029675162) (lf 1720444884026638398))) (node (node (node (lf 5570224147) (lf 3211577) (lf 5570224147) (lf 5570224147)) (lf 15906349229) (lf 972891882211819656) (lf 123710025212113)) (node (node (lf 10330428900450345598996) (lf 3375481) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 34638441930803) (lf 53331750412361) (lf 13355938164705535475786)) (node (node (lf 6375596059) (lf 1490998) (lf 6375596059) (lf 6375596059)) (lf 103916399648923) (lf 118211661586583) (lf 16040960177)) (node (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 14161584323) (lf 68725987057741) (lf 139654890193120))) (node (node (node (lf 46732801122323) (lf 3424585) (lf 46732801122323) (lf 46732801122323)) (lf 16040452263) (lf 129207314768067) (lf 1876069)) (node (node (lf 50031738724379) (lf 3359103) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552530086) (lf 5839151123) (lf 68726792478797)) (node (node (lf 53328528793625) (lf 125356808634426) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860077) (lf 136903762043033) (lf 16711884985)) (node (node (lf 89462576903014139050622984) (lf 139653412798566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 125907571876035) (lf 139103053717709) (lf 3178761)))) (node (node (node (node (lf 13020446866) (lf 3326231) (lf 13020446866) (lf 13020446866)) (lf 96218878664867) (lf 127007083520195) (lf 69825364418639)) (node (node (lf 954862087519248530) (lf 3440987) (lf 954862087519248530) (lf 954862087519248530)) (lf 12148170915) (lf 14027432133) (lf 61029808365607)) (node (node (lf 2214830107) (lf 138548666662936) (lf 2214830107) (lf 2214830107)) (lf 136901614297269) (lf 119311307530389) (lf 139104127590573)) (node (node (lf 11476983971) (lf 123158724870216) (lf 11476983971) (lf 11476983971)) (lf 69823216705591) (lf 12765570287955624935450) (lf 16980599005))) (node (node (node (lf 148439304618014) (lf 3178801) (lf 148439304618014) (lf 148439304618014)) (lf 7315234859) (lf 5436416069) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3457387) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740197) (lf 14027448523) (lf 8121000009)) (node (node (lf 14832378013) (lf 109963242962996) (lf 14832378013) (lf 14832378013)) (lf 33539064487979) (lf 47834326425623) (lf 17114718415)) (node (node (lf 99517413531813) (lf 119861129461846) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 1810525) (lf 17114718399))) (node (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 58829979639883) (lf 15101305041)) (node (node (lf 101715094462613) (lf 3473785) (lf 101715094462613) (lf 101715094462613)) (lf 11437260579666835947558) (lf 14027448521) (lf 13355938164155175485482)) (node (node (lf 10805829787) (lf 119858981978166) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 972895731106496662) (lf 1941681)) (node (node (lf 127005338443943) (lf 128657893703776) (lf 127005338443943) (lf 127005338443943)) (lf 945866985711370435) (lf 105180088500219139439820828) (lf 3219847))) (node (node (node (lf 46732801187861) (lf 3342667) (lf 46732801187861) (lf 46732801187861)) (lf 11879702701) (lf 1053962173263995074) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3506559) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855784546461073558) (lf 14698586323) (lf 13429720636300764741676)) (node (node (lf 88521357631641) (lf 138550948364346) (lf 88521357631641) (lf 88521357631641)) (lf 11658617006051033448476) (lf 136903762026697) (lf 16980599003)) (node (node (lf 101716705222823) (lf 138555109113976) (lf 101716705222823) (lf 101716705222823)) (lf 117111747322053) (lf 9298167940976811344028) (lf 3244301)))) (node (node (node (node (lf 110512261243017) (lf 3195163) (lf 110512261243017) (lf 110512261243017)) (lf 129204227498147) (lf 118211393151171) (lf 140202833862875)) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (lf 12282388627) (lf 15906480325) (lf 15973802182)) (node (node (lf 2214830101) (lf 1376296) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 121510599237829) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 136352864600136) (lf 29139809902627) (lf 29139809902627)) (lf 69823216672799) (lf 138003676373211) (lf 1139548160517701820))) (node (node (node (lf 13825851550) (lf 3473717) (lf 13825851550) (lf 13825851550)) (lf 11879686315) (lf 110514274869385) (lf 9371954918371161129118)) (node (node (lf 118209782210711) (lf 3309935) (lf 118209782210711) (lf 118209782210711)) (lf 101716973625493) (lf 13893198023) (lf 1925227)) (node (node (lf 8117414157133615939732) (lf 123157382692916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11584834534455804051482) (lf 1540282755446259734) (lf 131407411994799)) (node (node (lf 810742502202319010) (lf 128657222615126) (lf 810742502202319010) (lf 810742502202319010)) (lf 5033730115) (lf 51133398294605) (lf 2089213))) (node (node (node (lf 12013723795) (lf 3350935) (lf 12013723795) (lf 12013723795)) (lf 7449600047) (lf 120410416455883) (lf 6778806339)) (node (node (lf 101715094446217) (lf 3219847) (lf 101715094446217) (lf 101715094446217)) (lf 11437260579116744491030) (lf 1008921229322191048) (lf 1126030764565946570)) (node (node (lf 10671579287) (lf 128655075131446) (lf 10671579287) (lf 10671579287)) (lf 9224227824150620029082) (lf 119311441764553) (lf 679987)) (node (node (lf 127005875298467) (lf 126459138850916) (lf 127005875298467) (lf 127005875298467)) (lf 55531042021443) (lf 121510733455565) (lf 3326211))) (node (node (node (lf 99516071190675) (lf 3375445) (lf 99516071190675) (lf 99516071190675)) (lf 1466419) (lf 5167996997) (lf 13134568224772871192612)) (node (node (lf 102814874558611) (lf 100065759117336) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 14430134467) (lf 15906726061)) (node (node (lf 123156108132508) (lf 1753174) (lf 123156108132508) (lf 123156108132508)) (lf 139100906021037) (lf 136904298930329) (lf 17114816699)) (node (lf 101716168319113) (lf 954875284611965122) (lf 53332690034775) (lf 3162383)))) (node (node (node (node (lf 368669) (lf 3178785) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 963883583378350274) (lf 140202833862863)) (node (node (lf 47832447049751) (lf 3514795) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 6376005711) (lf 130857387475110)) (node (node (lf 6241624093) (lf 125355600674856) (lf 6241624093) (lf 6241624093)) (lf 833265998702641304) (lf 990910679573217476) (lf 13503516619794991923246)) (node (node (lf 55528894341157) (lf 119860995244116) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866551) (lf 138003542139035) (lf 210015244632126))) (node (node (node (lf 3422724115) (lf 3408183) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 114912455598217) (lf 1585320401457348688)) (node (node (lf 963870386419859607) (lf 3424627) (lf 963870386419859607) (lf 963870386419859607)) (lf 828761849185206420) (lf 16040714439) (lf 59930565173323)) (node (node (lf 4228128799) (lf 136351522422836) (lf 4228128799) (lf 4228128799)) (lf 105016045559987) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 1368103) (lf 123159932829786) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 68725718605853) (lf 2072825))) (node (node (node (lf 7748434236364146507923) (lf 3342661) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 129207314784459) (lf 6913024035)) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 5704933443) (lf 1126029664986939562)) (node (node (lf 14966579351) (lf 1523770) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 136904298930391) (lf 1728691)) (node (node (lf 1035927981531660455) (lf 139653278580836) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 11953940561512800755778) (lf 139103053766813) (lf 3482023))) (node (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (lf 3557187603) (lf 7315529805) (lf 15369535652)) (node (node (lf 120407194820755) (lf 116558433779736) (lf 120407194820755) (lf 120407194820755)) (lf 31339638497305) (lf 1744981) (lf 139104127639757)) (node (node (lf 2617548835) (lf 1884262) (lf 2617548835) (lf 2617548835)) (lf 851282596235411612) (lf 9150593986187843141784) (lf 9372081034554964132026)) (node (lf 828759099802173576) (lf 47833655337027) (lf 69825498701911) (lf 3293455))))) (node (node (node (node (node (lf 1335443) (lf 3277077) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 12027736546106405347394) (lf 69825364451415)) (node (node (lf 810733705035423890) (lf 3539287) (lf 810733705035423890) (lf 810733705035423890)) (lf 3959840787) (lf 13758980293) (lf 6913024071)) (node (node (lf 981886983818403986) (lf 126454038577176) (lf 981886983818403986) (lf 981886983818403986)) (lf 11511308765289750265880) (lf 1531270608053633044) (lf 16980484301)) (node (node (lf 11208532131) (lf 116561655005256) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 51133398278171) (lf 208915598639164))) (node (node (node (lf 13691617436) (lf 3162411) (lf 13691617436) (lf 13691617436)) (lf 1417261) (lf 1646665) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3457383) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782356) (lf 6375989319) (lf 8121016393)) (node (node (lf 14832345243) (lf 100067638165556) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 990910679573102740) (lf 17114718439)) (node (node (lf 99517413499043) (lf 136353669906516) (lf 99517413499043) (lf 99517413499043)) (lf 860289795624386718) (lf 9224371956933029609626) (lf 17114816751))) (node (node (node (lf 3422773267) (lf 3227961) (lf 3422773267) (lf 3422773267)) (lf 8707709976289488486564) (lf 972891882211803272) (lf 15101321437)) (node (node (lf 10330428896601853558792) (lf 3408249) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772796951) (lf 53331750395977) (lf 13355938164705535475754)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (lf 103916399583387) (lf 122609976533143) (lf 1958097)) (node (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 13624729795) (lf 68725987057693) (lf 3162371))) (node (node (node (lf 29139004497941) (lf 3457353) (lf 29139004497941) (lf 29139004497941)) (lf 16040583343) (lf 981897982156300482) (lf 6778806341)) (node (node (lf 50031738740763) (lf 3383707) (lf 50031738740763) (lf 50031738740763)) (lf 855785096552530070) (lf 6107586627) (lf 68726792478765)) (node (node (lf 53328528777241) (lf 126456320278586) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860061) (lf 123709622493385) (lf 16711876792)) (node (node (lf 97318121824421) (lf 136355146301546) (lf 97318121824421) (lf 97318121824421)) (lf 117111747289283) (lf 139103053717661) (lf 3227913)))) (node (node (node (node (lf 1122313) (lf 3424537) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 118211393167559) (lf 69825364418591)) (node (node (lf 1237015) (lf 3490139) (lf 1237015) (lf 1237015)) (lf 12148170899) (lf 14832771277) (lf 61029808136231)) (node (node (lf 1946378261) (lf 139648178307096) (lf 1946378261) (lf 1946378261)) (lf 101717107875993) (lf 121510330785989) (lf 9298226494919463764140)) (node (node (lf 12013854883) (lf 125357748158536) (lf 12013854883) (lf 12013854883)) (lf 69823216705583) (lf 12765561280206010400794) (lf 16980484317))) (node (node (node (lf 1433759) (lf 3375413) (lf 1433759) (lf 1433759)) (lf 4094009381) (lf 12101424440460528091144) (lf 9371954918371161194702)) (node (node (lf 100615985488019) (lf 3309933) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 14027448519) (lf 8120999977)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (lf 33539064487963) (lf 1540282755446358086) (lf 17114718383)) (node (node (lf 125905692598437) (lf 123159664394326) (lf 125905692598437) (lf 125905692598437)) (lf 1144019320927797406) (lf 53332555817045) (lf 17114587327))) (node (node (node (lf 12013707411) (lf 3522875) (lf 12013707411) (lf 12013707411)) (lf 7449468971) (lf 58829979607107) (lf 8302034753247350751392)) (node (node (lf 119307280507029) (lf 3506553) (lf 119307280507029) (lf 119307280507029)) (lf 11437260579666835947542) (lf 15101206735) (lf 131407546245291)) (node (node (lf 10805829783) (lf 123157516910646) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 999917878962077846) (lf 130857723101360)) (node (node (lf 127005875314855) (lf 136354475212896) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 123709890978005) (lf 3227907))) (node (node (node (lf 10182836931263069331474) (lf 3178833) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11879702697) (lf 1053962173398212802) (lf 55531981545509)) (node (node (lf 87421711769747) (lf 3539327) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 14295916739) (lf 15906726117)) (node (node (lf 123705863954585) (lf 139650460008506) (lf 123705863954585) (lf 123705863954585)) (lf 103916399665325) (lf 119311307448473) (lf 16980598971)) (node (node (lf 101716168335497) (lf 139654620758136) (lf 101716168335497) (lf 101716168335497)) (lf 125907840344261) (lf 9298167940976811278492) (lf 3260685)))) (node (node (node (node (lf 11275534473) (lf 3244315) (lf 11275534473) (lf 11275534473)) (lf 129205167038635) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 47830836387863) (lf 3408225) (lf 47830836387863) (lf 47830836387863)) (lf 12550824099) (lf 15906611405) (lf 15973802150)) (node (node (lf 4093911069) (lf 109962437656616) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 121510599237781) (lf 69826438324271)) (node (node (lf 55528894275619) (lf 138551887888456) (lf 55528894275619) (lf 55528894275619)) (lf 11732412989545260630046) (lf 122610379350171) (lf 2089087))) (node (node (node (lf 1204243) (lf 3506485) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 119311039013063) (lf 9371954918370892693662)) (node (node (lf 819742003801809042) (lf 3482023) (lf 819742003801809042) (lf 819742003801809042)) (lf 103915996881045) (lf 14966972619) (lf 61030211084387)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (lf 11584834534455803985946) (lf 12617996332616565440534) (lf 140203773485263)) (node (node (lf 1026915284316102818) (lf 136353804124246) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 5570601027) (lf 68725718605909) (lf 2089209))) (node (node (node (lf 14161207443) (lf 3547567) (lf 14161207443) (lf 14161207443)) (lf 11879702699) (lf 129206509478091) (lf 6778806307)) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101717107957927) (lf 1728595) (lf 1126030764565946538)) (node (node (lf 12819095707) (lf 136351656640566) (lf 12819095707) (lf 12819095707)) (lf 9224227824150619963546) (lf 136903762043093) (lf 203416228479026)) (node (node (lf 127005875364007) (lf 128658162139236) (lf 127005875364007) (lf 127005875364007)) (lf 46734412161093) (lf 139103053766869) (lf 3350935))) (node (node (node (lf 117108257235091) (lf 3391829) (lf 117108257235091) (lf 117108257235091)) (lf 3691421747) (lf 6241755211) (lf 130307497435301)) (node (node (lf 120407060603027) (lf 102264782405656) (lf 120407060603027) (lf 120407060603027)) (lf 31339772715033) (lf 14430134419) (lf 139104127639781)) (node (node (lf 123156108132504) (lf 1785946) (lf 123156108132504) (lf 123156108132504)) (lf 139100906021021) (lf 136903761928345) (lf 16846250203)) (node (lf 828759099802173604) (lf 1026932878649893058) (lf 53332690034767) (lf 3211535)))) (node (node (node (node (lf 147339658756124) (lf 3211553) (lf 147339658756124) (lf 147339658756124)) (lf 129205167022243) (lf 1035941177416278210) (lf 140202833862815)) (node (node (lf 10256632915856673923090) (lf 3195235) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339638579221) (lf 7449747535) (lf 130857387475110)) (node (node (lf 85837127663781805736280084) (lf 126455112319016) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116994424628740264) (lf 8117540287063797563540) (lf 16040943847)) (node (node (lf 10773348923201055662114) (lf 123159530176596) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 140200551866543) (lf 122610245001371) (lf 210015244501054))) (node (node (node (lf 5570207763) (lf 3424567) (lf 5570207763) (lf 5570207763)) (lf 12685025453) (lf 972891882211819716) (lf 1585320401457348640)) (node (node (lf 963870386419851410) (lf 3506547) (lf 963870386419851410) (lf 963870386419851410)) (lf 846776247694688404) (lf 16040845519) (lf 59930565173291)) (node (node (lf 6375612447) (lf 138550545711156) (lf 6375612447) (lf 6375612447)) (lf 105016045559979) (lf 122610110881943) (lf 9372022478413690945710)) (node (node (lf 56628540153895) (lf 125358956118106) (lf 56628540153895) (lf 56628540153895)) (lf 6644392003) (lf 53332555767885) (lf 16980582625))) (node (node (node (lf 1220629) (lf 3162439) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 120410416439491) (lf 7181459523)) (node (node (lf 7969822190145161576584) (lf 3473789) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642841255) (lf 5704933395) (lf 1126030764498567338)) (node (node (lf 14966841503) (lf 116560715481146) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 123709622509721) (lf 16778936498)) (node (node (lf 1035927981531652258) (lf 128658296356966) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 11953940565911115702338) (lf 123709890928845) (lf 3514795))) (node (node (node (lf 99516339658901) (lf 3359063) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 6241755205) (lf 129757741613220)) (node (node (lf 120409073901723) (lf 117657945423896) (lf 120409073901723) (lf 120409073901723)) (lf 66524279119913) (lf 51132995624981) (lf 139104127639725)) (node (node (lf 2885984291) (lf 1917034) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913260) (lf 9150593986187708924056) (lf 2072701)) (node (lf 828759099802157192) (lf 47834058006599) (lf 53332690001951) (lf 3326223))))))
set_option maxRecDepth 524288 in
private def p2458312 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28c626d8a30977b09e413b8942977713ac2ab852097730024005829a976f16942d383cb08d12d5e328865313bd2cde59b8b5716a11fd646987f4976b0f0c2344bb38eae2d5c2974bb1805a027c3fd88b310152ebe13c82a4975b09dc5194bab8dc61e0a5d4c6e10f052e9e15a867c974b2b342814879919621e25d1c5031413282443c48a39196228a407c8cb101d2e863aa850490cb232c4324b8d8aaa2e325cfc1170c7d210e42b8842968b00240298b44973b01640814b9b85221d7a5ccc3d90a150a6e14d875e91071e0c44188dc972f072434b4a9586ba2a525cac38705c92e4e3bc875e9107232c441852e972313ac2a447f98ff200b25c7c02d0ff622cc41081689137227444d4b8d89d628525c5c00902022d125c4c8a90d8d2e1e1f58678970b0fec0478534970713845a84b7b96f618fa5c0c6e10cf52dfe1b1878696fb0d743c34b7b95b622525bcc28b06a92dde144875e96eb2b943c34b7395ca1e6a5b8c63f0f0e2dbe548889696db0a4c3af4b6b80fa0afa5b4c0ad15152d9e18f808306452d96209856108892d8e2b0876696c301ac1544b5f91d620fe465883e914b232c4524b5d91da1f7c2814b5b815a037a5acc885113a21025abc88111b622ea5aac4d908020f642978a1f0a052d4e56d88c496a3026429847e390ea02643f1887f0a612d3e26c8502969b0e1c3cf4b4b89b214125a4c1d50d3d2d1e0ea869a968b11a42d54b4388d216a25a0c5fd0f352cfe26c85c10a0a2b343c54b3d8b821e0a59dc6e30f092ce626e84df14412cde13f8756966b1c4434a47cb91aa1f2a512ca2500592cce1fd8532966302642994b2f84ee0b3a596c6cd0d8e11e42284b2b80ce0a9a550c06b15411fa63f4801e965322042994b2795261d8a592ca0911912c8e26c8b2180d614123e4c3010ec51f1e3e487c6963f10042974b1d919e1f7c2824b1b80d60a9a54fc77709e62a7a434c02d0e3a1ff444988b487f3234c43443818786121c1fc437f870200841bf4b19830e0b7415e4b1789da169258ac055016d2c4e0e781fc962312442468678961f1cac586c1d30d2d2bde20d8af6961703cc2d14b0989260fd2583c4f508322c1434a85510e561ca405a8034960b002c20c8b038d2a1a6c39581d8960326ec2ab89aa95ff2bfc4c886b1123d2bfe35186a5122d28b62ee8a2c95fb104434a4a8b8ab22a2a57dc1c705d12be63a0869490cf22dc4334af78e521a5257ac6e10cf12bce1f8852695e31c9c34b4aef871a2b22576c1bd0d2d2bae0de82e895d31f8c43f852e95cf1e0c572ca6b11ad2b8e20085fd15c32b2456fca5f0a5d2b76465888295b7239c43f48538aca1d9a1cbc02d072e1fec45988528fff06c424fc6ef0cf5127624e849e8faf00b43eb87fe95b30d8c19a4abf89e62afa56bc3c1083d2b563bd875e8e331c643cd4ad382020d6a568c703004d2b3e3708784957b0fc433c47078e0e2af2503ca0710652b3650388789597073c34b4aaf85220e745574ac98bfa1e7a563c4130d292b161318034958716cc31f4ac18c02190424fc49f0f3520c646d8830957f18442a54abd8e12009a408c89d10212aee2ab8a7095730fc433e4ab78e261a4255ac3ed0a391f6e3ed88c89027234c4094ab382be0eba558c79f09561e72557c77506a92ab601680ed0fee205646a8814955715b43b34aa98a5e12a43cd48e58fc623943cf4aa786e60d52552c1b10cf52a8e1f9802695431364283482585120c3417347dd8fba209254fc62108c616aa54ec3e70a392a6e386802695331f8c472879a952f10642a84a958f0e2a4e4638a9191b623623ecc8c70b661f6446c8786951f155c3b34a8d861a1d9a545c4eb0a992a2650d882e950f17e43cf4a858be6152a541c6250aa129fe53f883a95031c4434b483989da20e253fc7e314fb23143b14a7988ca16aa41cc5cf0b491f863f0883890ef29e443b4a7b906229e63ec8a77918e1d8a43dca6d0ec51f7e3ef887a94eb21ec44e883694e7236c43b4a71862e1d9a537c1b103ed29b64628a6b91ce2392534c6230aa1299e2d9878694cb0ccc424c7e31091298e2098a5894c30fc42234a5f9106232c47548619186218252ec3f10cfd296e26b850694b313ac2aa854c947b28f44184a5785120c341744a5588261a6a414c819116620a2529c27906c60a92528c1330bde122424b86dc949f13ac2ab854a949b19f433d84950e0a009a525c67d0cf612541fa4a49897a28fa523c73d148b12f401a4a43843e1b7a520c6530dc61b12454c8d711ce22a251fc267006928f646d88c6914f22dc4534a3b80be141251cc3a10c5a1ec251bc13306a928d608085a4946702641674a3187b2140a517c1bf0599287e43f87e310e90676002819d143d28b62ed802694570ddc37e4a298dae1b7c1228a278916009a512c7f70f9b007c3e687ea8f8f1f1c0024a2388ca1b72510c005143f007c3e388d30fd128764628a1b91ce20ea37fc7f511a621ba37ec6ff0dfa009a50cc4630c4e168250bc38d0f392856209854894270f644c64a1188be0f32507c1c103862836002802d0f9623543fb4a0b8fee00b2504c783140f1f6c46e4a0587861b52501c1c90d352806056854c93ff073c34d49fd83460af24fdc0830a4527e60d8867c93ef27d44a289f705f206c448a49f785de0ae44fac94505ea24aa4f9c123004d) (ReplayFast.packedGroup 6 0x222a666c7d10f9e20643fc80ed049e0cea665c763118e20c465b88c514d629cc3cd879d0c0618041c78cc98fea1fe450587e9195a0f4c66187ce998f1d8c463883106be32dc467889b14e609e43ce8bd1071e1fd43fc8a0b103a1fa465683d319861f3c0ca82a900d623e40b480ad0c86152c2638cc58ac625c2661c4df00ca2c721e9c4dd07a6140a404c2cf18362024050481f903a207c3fa8cad1983127431e4cbf8ca626d265ec561088d32ee10a8bd69973136429848f1813223c265bc27906c201b41534cb5854e043c19a4aad849e2ab2648c03b192132ce25b883a909f213c19a4b1d963a1d8a658c5b518e123be38f8694909f213c4774caf879e141a656c5c30b7e1f3259cc2ff06bf09e41af487d832a066459c432b8b5e136c13c82fd00d62c8443a887d10ae1f842c5832b054d32ae26e84df0f8d32a627487ce994f1acc4c74ca589d61564651c0ad0a95328632f84e71115327e263863c993b064c33d4c9b85fe1d8a64cc67d0cf2325e12181b496232c4426a485f815a0b9a1afc35f03320a9242cc85f10b12ba657488c4992b076400581871495324e52f879a992303b40388805102d323e1c682ce991b1964389888b191723a43cd4c89897a1072643c4ef07d60f32642c391071e2892641c08f05cd00161ee800510b931ee1de849b0a0a140c032842908f631ea640c279111531ae63580ea98ff04ec020810d01d531f6328865718e931ee1ee885910be1f1c32e8406901320243fc4c79954e31de44588e8904305a43ea882098eb1284203800510c531ce2df8c7187b6140a637c99f133a17d44cd4c6d903a05a2635c815141531a62708530958318fc56085bf1449319e48a82ff1255244648882f905fe249a488c91105ea244a632cc6518ce26f430389ae98cf17e42fe89ac98cb274c4dd85f5138d318e13f82cc8db7084436d4c618a460f042a64c5f939e16cc4e14c5d8c5618b401a4c5b843e2f3a21dc43b0e9d316604c853498af315c489830311e9315e17d82f911e125564aa86e312a131561f9867e98a7074c34f4c5192ae25ac55389ee989f087c61286d6989b309436a4c4b8dbe227c1104c4982ba02f2623c4bb084931165ec895c980b0e344a24bd9954e25125c5c9eb0dc62772553c38d0f3d18ce01786368c5f18cc018862e929b13bc3af490182ba02e2473c15d017d236e146875e91ab240404c894c91a7232c2f7851c9197148c098851c91870a3c278875e9177175445d48c181660b9a45cc007051e22e245fca070f0914b629682d0913b062444e48bd8336294a45dc5930bb2227c01348b980fa22ce15e82bb048206da450c4650799227e36a823b0dbd227611b81b491271dec5c548558ede2a9a00fc855003d001642a8004901b2154406402d912600b23e9c8930fa51fbe45987ee8fab22cc3ea47d191661f423e7c8c30f9d211e46188469047230c411480991862022402c8c310091f9e46187e68cc72354331486b91aa21aa401c8d51005209e46988268ffb232c3fe488b91b622ea444c8db1115212e46d884a8ff7239c3fd485791ce2222427c857109d223e44e888e910b2274442475791821d5a40dc8bf0ead1ff645e87568ff722e43ab4663913e198a3f9c8a10cc5047e40d811e805b1ff401647ef8ff600b200fc7f3003d1fb63f6801e8fab1fbc00f40058faa00123e9c7d300091f463e880048f9f1f3c0024a438ef2290a34ec2fb0d392f3e3bc8bd8968b13ec5a24b8b89f62e2a5dac7790dad2c661498b18956f196455b4b3385262f3a553c28b154d28663bb8a18947308dc6024a238eea28e243fc777144520ee2438bb48d3b02643b188c511ce20ec43f82d3059e06f43aa8b330d39310e1488bd4988304cc2f88c3f804a0e1261ec8eb159130ee20d869e9873118c36a4c378d5a261a61ac2cd16be1e72619c015088922de23184c0915b22dc4564c3183d61102617c3930f39307600a80e09067232c41948c9835e19ea455c8db11551fde46588c90ec51fae6108715005a1fdc46a87eb183a1b9c372801e985b0fbc3404c2b8df21b54243867891b31d8c46c88c6985305641aa4c2789c2266a612c6f30dea009a3fac7f50059308e11d82229843171c60fc36b0f0d30763c2878306d60da42e2801e9837095412982cc98330e5460bc6030f3d019e033836b054d305608d82a68fe3007c44987f09827181c608c4e10a5d303e2d9899c981b09dc04c82f305a22d6429a4c0b952222023e5c7cb0009216e461885a981308741a94c0780be0a9a602c1890371300e00a80d69803130c1fd844497ff063c0c6835297fb1c445fdc3fb0d292fe62d9878297ef297c5a84bf595ca1e125f9c40d0d29236646d88d90f092fc62bb876697df0d5c14b822297db17e45f5c7130f351bfe37f802c97d3087c1a94be7881615325f2c40b0a912f8e31187b097c31a9c4c34bdf89c226725eec40907ca110a5edc3ef0cf12f661ad8353024a28a2568c70515a1217e469885e97af1ddc36b4bd5839e0b925e9c27f071a0cd25e8ca1712892f3e0ea82ec8757056c0af8a4e87530eac01783a8973f237444c85c7173e1e1a5e6c3950c1e1e7a5e5c41d095e12f43a74bc9873629225e3c35506a21de41308222978b179c2f2802683eb07d42234bc382be0eb25e0c2bd057204bc04448bb91761d5a5dfc1a50cf5)) (q (ReplayFast.packedGroup 6 0x15c4189876699ff15b46734cfd8aae13b45dd851d0fe6021c1e08b170b46008c3bb8cfb896a11a2489c9130b41331e3778678998b17041ef4cad913a1b7264bc4fb052a1d7a60ac7010cf5004e0098c151301314633e86790526325a60ac91511d61f6c64d4b2b8d52272a009c01313012ab644485908027004c3e24a3d82b20172009c0131229244e0ac85a89223106434a419b83ae1a5a009c19b002521f60eb869e8337066c26347f382460134043419b8d5e066c55e897a8c87048c29244c78d6625c21b0c6fd0f29079613c81e486571c243ca419b8e021abc4bd4169928a23e465289748027004c4bc406384f20a9c19a833300ca051455640138026047c48a84c712e61e7c1958b2b1386170c2df8062823f17e44bb4013823e004c48a8169033625ca151c6f70f29066e2e185bf1302018e03582fd0f3e0e3c1c8879b04f21f2432188c714e620c4154819b032a018c3f887190e2a21f43f9416982d225ca0f2c361182905a62e189810f3e0e3c1c8864302d1004e009891482fb319c3b14013854625cc4c086010b02190c6568cf70025047e193811f02fa2a9c6288913129233140f2417d84f2180c30085fd147a248448c891312221d8c1c68a171986231c4628a731062286c4048c63183601ac5908a0b055205f46644a3d854625cc2c08981180a004a08fc11f147a2454662c97316571e7c1c7839113021f2403188cf1136330251ec91505470a8c4b9481f84f20d8459542a38b02207c4c0806b05fa09e43e488c710620a8c154481f871e1804301898100c701ac17e82790f92190c4638a7310620aa40ca8062823f245408f84c792e626040f2c79f071e0e4432184c702d3326c467889b03c9047e2f985fd023e269c47e899b09e602b42a585630d66261a08fc11f0b022604009c2ff103e004a08fca3d023e05a251ec7db1936260208fc5fd098e242c08f89b6898f0bfc3b18a3d196d047e279806d06c20e1c2f980ad0a96158c00d811f05de131a08fc4f3015a154408582e70eb60a4c14a808d01ae058c08f80e30b562ce61e3800c82d322640b489810c870bfc59c41698bfa05a44ba44c78f32180430185f3198e26020b4c38f0c02180c2f98cf70fea1f3440e81690c86131c47c84f3015a33142a54cf986ca1e14116833299ef0e441c78a0a991f09fc6474cdf80f604d265ac79f071e0e443c387830c7a33041b2847d144931b624284d4981f030c31f485b8b82303a2c2c8c7118a212c53583350b0a1e7a1dbc7ed10b60eda53dccc10c7e04563fa811518d929962fc8cc10c7a282c3e687cb08e6139c2c448af825a0382448c5b30bf22dfc572879e87bf2c9c5bf43b79122282c1ff842f0a5e19c41db83de885f13141ff842e9123052c2fd8a0a90e31acc4cc45cd8b9a1f54448480f94f60a9a015c02b019309e41b18cb4805709e41b18b7f0f0a171453288af0f3e23ac47488ed101e20cc425889b054e0cd43e687d50076337c43888070056050409c80710c82032400884c8996b308446e88d71066212465a4cf59842281c0334cf38c02180c13c8363115e237446b8833109229ac153833506661e740308aac915f1804301827906c62dfc3c285c514ca1f343f88a0b115e33cc3ce88eb11d220cc4258cdf066933ce13c83630e2e093c19986ed109a20cc45e4a6584f2299264fc5c5193d2a2e2ac8a8a99e30bfc4c04a8b815a0b9c5458293052a1474677c3c1001933b605480348d0b1afc1054663871e0e443f78a0b10322dfc2e283630f0a30841c7839104f21f343f5822d0dd60ce407680490002000c3fd86850cc533a646e8ce899d71f943af4ce991d621345bf85c518420e3c1c8827906c62ebc1af8cdf032a1f343f88339141620ac300820b0fd61e6a673c3f10a3933965d7835f032a2882671c4e5008214c2670c3eb0a39337e13c835f054e1f5401d881901d92ce653d8b38833304f431f401d84f2237446b88330ffa212419a8333030a1b0c105801d033203b403282aa94cb0d7c1168a65105d336666c897499bb1b0c1054cdb80da0aaa66cc4f30aca328a66bc2ab0a0a06546644cd589be01942824aa98c1a2aa2669c4a90a5d33463068adf0e31209e17f827906c6231c4628a911062212c5bf878516722ebc65b82a70906065403284ff0fd21fb43e787fb1026209c32f80ed04160ce2660c60119810f4e329893a80c71fd45058cad00c6332458e406380d2018c3f483d30f95333e32b86550f9533362fe8cb899971c4c4e64cc989ba137c3e54ac18d2a10645254a85831a0882416c83d11d20b3c3cf808f1509207e3b188c710620d7c65b88cf1136231453581950546332c1c8838f0f3207923f3c4d913751f96149829500191f76279824b0aa2188401a426b8ac6104c2a6424b883600d20f2c81f02d22b02009c2790ec6231c41882a900d601941af8cb7119e226c4628a6b119a1f74425879d0f3e180c300824b19921fd450587e5103a20b43f48815195a05a407686430676131c0c1801304d60792125c24b049e094c0f2833b01da1acc40b87e700251fce445850707721fca664c763118e29cc66442a38ec62314535879f0c02180c3ce88c7106232dc4258a73032a09e4666884b14e606640ca819b04f216fc656887d0fe2282c44587170e36093c3f983b906660a8c2834ccd9986333426e85030772) (ReplayFast.packedGroup 6 0x36de2b780869b6b15bc06c4db3890e119a6d8c125020536be11b82209b5b1d6c15d4dab85760afc18b81b68a6717f431e419d87b60f540ce44a78a66129c2984da9832e09ec15440c5813203126d3c0b505cd05a60b48a529b4b1de439a8d5a9b4710046d0c4e10bea14ba6cfc6250a95367604782ec9b3702d41764d9995ba33326cac4e11b29365e389879c95d7023c5754d958c0e14c26c9c6070f3d364627085f50a61363e2e08b4e9b1b168425f86d482d71cdc31387b0827f05ac09ec13d027e1e7a55fc0ad0abe2afa6c5c26303b5362614184df1115361e0de82d29b0b026465c4d8386e60afa6c0c5b70f0d35fe26d85b70a0935f62e08b7e9af708741ad4d799046067a6bbc21d0dbd35d613383ae8c1b08741cf835a87ff18341ff852e9ae71dbc3ca4d7187aa1f3a6b7c4db16391f8e2fa8b508fc3136c59186070fc51f7e38a87f482930e5416781490f3d02561ca8095059d1d5e3b18b530a6519ce40d87570fbe1f842838673055135b627685249ad717e43cf858b070e038c1aa4d698ca22eca428c2f5198906662ff819886db1f54428836c9acf1fec4624d6586ba236260bc391182d358e08e8119169535862b1854a9abf0d8c46c4b25964a1d8a6aec39318361e726adc21d0dad19ae548866b0f05140628082a89ab31c7c563466b94e6222c33585029aaf057c0ac83569aab195432b87c6917f22fc1534d5381c203740a781749aa31bc436a4d4f80da35361ed83d51441352e3fd88d6943f13645a88a1f1641352625b85a89a8f035c448c15302e91bee2a988908df31bec37c80269a8b020c15d4d43804600843874d41879212bc2124d3f880610145064d3d86f20dec0134d3b878210922fdc5fb18b134e61aa823906b534de5bc835904be308a69ac753054934ce3ba839d06a534c632b8d2f84f61ff20cec197033934b61b486eb0f0934ae32b827b111534a618682e499eb1f3467a4a7586c616dc1538a750a09349e315873b0f6134960aa80b699eb129c0a58a0a99e30b3c12882d087fb138c1fe853299b3073c18881fa9897148429181331545298600a8442932b1d6c625482787da05121efc6090e31032e065898105fe33d41c78391104e16dc1ef482785fe209c3b140cb99ea06540658a611a4a159c4ca4a61930225cc2b58a6111f1326e38f869694c30bf41b18c9b118e2a44418878519b2294a065ccf5070e06546788c05130225cc357897b1a4e23e42638a6107e2032c2d685e316fe2b4446e86811066064c52940cb87e2339c293875d01aa032c1734d278d5e25ec4b980c1002e298426349959a4e265435889d89a4f1abc6534d25934e348e35789a09a43153425d8ad69a3f0fcc33c4d1d89b6162a682c4bf0e7d33d60ca8cf38f82260a530c4d314c108a60bf8229041533a60c0819e99cb32741554cdb89b214c45a9876299b3064c5c04cd791d62b7465c4c9197021e12642c8d710ae162258dc7df103529ee53d8a0a953713b42e7852094f7333c3fd4a658f7e260a50ac3c7096a1072503c70b15352246275852090e719644454867803e21ca432c97d171a25d241ac55b14290d9e2e383670f0d207e56e88791972030c5a5468584621e121dbc6e70f090d7e0df8c62832b065449542f18786121c1fb42a3835219ea127c4db0a0506560088984830b0fc40a2c4eb0aaa147201cc039014103263b582a2802300444bc401d830a1a12009ca911079004648a8d0506c6004c13c8011019222444b985c116fe235c4248a6b066a1e7c558879d028a09e446b88490666093c19a88dd106600b43f78a0b1056206400e84df199203b40ca8cda82d3281c5bf40c986c609e41c8838f12e630142e08b7f11ba235c4708879106629ac44d80c911f2330467b8cd714f617cc2fc85fd19b225da064c2fd163500ae50382a6802334141b1801304f213f400885f30bf2180c2fe835f076e05a4064802b11ba235c4198849054e324419a416985e205a2331c4eb09da31921dbc27905fa33d42fc8cf286bf30144bb89750aae32945c888f919fa0bf42d685d916fe237441988bd14a625ec0c98a4c802313f4008835f11221e7c4748a9111f215c401582ef0ecd0d7e6028d0111f1004627e82fd002222443cf88e9152200aa008c27905fa33d41b18391071e00444bb85b314ca2dfa16bc3f10a45004617e84fd06c609e42c082d700221e6c47588e910662a441538b7f00be16b45558bbb12e20edc4ba401184f20bf467a84fd06c61d9c2ab856d12ea25c400888dd11c220cc56e889b054e0d7c64f8061190a3394254842f89c614ba008c01106c61e1437083b7106a20bc43388490cc610bc35883cf0cf225ea1dbcb7f0b8a0d8c3c28011071e0e4413c82fd19ea33a41af881f10ca2b741db42d789da0d8c13c876505ae0a9c52988bd00be064c4bd85210bb2293268dca6b153325f4471cbeb12fd0b5e4178a990e221604602838f072220bc3f0884914d6238c3f5866312fe1c643bb82d712f933f65278bbb009633f268ccb7f16de18f2532c8dd11ae2384419885714d6226c1538a5306be01840ca8a649a2f15c43b34d1581ba037c09481749a2713642974d1198c625121dec3bd080d343e1898bf09a1b158450a481f85fa207c1af87cc85af1a5c16b8d0b83aa34263af894d1a0f13c40064d058026340e3de89829a03))) (q (q (ReplayFast.packedGroup 6 0x3cce0c7818b03f11f7e38b87de9e6301fc15d4f2f86e6393415d807f0e0d3cb60e782e88b1f16dc2c74f2b9776376c0978495004d3ca62768b170b4203e422e80269e4f1d6436f889f15093c961898311002d3c8e2ab8b909e4315b478fc3110ecd3c7647c82fb12893c6e6e081c700193c663b7875e9e2f068c15c4c898d2e322434d4f15835619fa2c2c8c715220d8c13c858516fd086e10d80349e271d740d38379057d3156789837906f63152789c75d0eb20afc7888511140e1e52788c75d010a0afa787c27710e53c361bb8f0b86ea009a784c44b144931560138a0718a93c1e1ce8e610f620bb4187890096cf0ae45b382be9713194c59d86e317112ae60d28ab89e0b1d6439d87b109761a7a781c4eb12e93c063ce8ab110d13bfe082802702ae0dd410983529dfb01dc725491f923e247435489d4923f1a84357891e9247276c35789229df708cc1b64ef989b2359c3b14ef789ba137c5074ef58e523bce20886989de327146c989f096b70c3c5ad4eef8bb217540134eed89d615642914eeb8eba13bc27882bd0346003276dc0831db53ba61ad812502093b9e187885e9dcb090c15f4ee38eee1b52770c6270c5200d276fc1b1154a19f424a8de29dbb21ec6c94edb9a8a0af476cc2411daf04cc1c14ed58b822eaa769c6fd0dad3a0e174869b1d061a5a768c4b91d9f13cc2d58a690b423b360938e8a9d97012c05b4c2982be30a22efc5df0bc6009a764c5d50b513b1e36e86d504c20882762c3f119ce19e433e88cb092e3b0e12180269d8312d41e384669d7f002c23082229d7b02cc1764ebb801202e275cc73d0f613a2e0aa8e8a9d6f1d2c3274dd78836133c6eb4eb581f20d62759c40f0a913ac6389893a9d5f0bec4934ae189b22b82756c0b10019219e0ad805c87b717042fe8b5509b223ac47488ed10f22b74548889b169e2d2c29787830f0e14cc1ed8119080a1bac4334eab895a31b216ac38d04fe0b52754c0a300192dce5b987829d4f08d41394ea58ac238c2751c1c903f53a865b98baa9d3f09041a94e9d94d6215c3cf879b0b12095425288689d3724a413f89269d3312242344e978bea18f274ac4d91d27352c3c14e9182b60e9a747c5ab0b42049c0814e8d804217c2745c0530205216e42d899f0b6e26f21c0c3810b56168409384930be13a260ba81770252005406e4e87825e0e12742c31106b606340ed4e8382b62922740c01503f939fe132803498f702d42a54bad8ea231ea065c29d019529d626d8a7480230a7400848c185e62eb22f6c295118117a62f480230bd9032e0f080ca94eb09e453a40118f2e0042560cac7158131862778c609a3f1c0c68f4a8b89d62a2a63ac3bb18e931f61df8c7c9177165445d4e7d8e5637420b5c77702d518363bc860c9be31dbc6f84e7b8e621a7a699c2911a650076116801c950b09745424e31896a38c26d7c1891b5d34960298d249cf3110c25784469cef2bf401a4e7580ee0172739c3f10a4921de43b85029ce309fc4394e6f800e06ac5e04e6d83b21a6a735c05f0a1539a614b875e9ccf13ac3af4e658bf216cc31e4e6394e62d3a730c291073a0b9272fc289015a0c2c1744e5d800e021a72dc1870cf92c962e08b249cb30d8c45f4e5781060c5415e4e55883a280a729c3630f0939463ba875e8a5b14b45a84e4f831206da726c3730f29392e2b785209c93020c2924e47843e1b5a722c083057d29a62798a689c87071c1724e41862a15bc0418c1c8bf710142fd4e3f84ee0b4271ec88b110138ee00480869c732dd43ce48838bfa13642e088829c6f302c3c14d29851234a271ac4f3173538ce0c381b69c630f1c20f4b598bfa28cc5ac8c589c5f13843038b1e9c5b001c0814e2b8f3e38a60a385309c4f172c3c343d78b920f5c2814e258b121e0c22486e10da9388e27c875e99a712ac6694aa995b629ac5544e2189f604043bd85a49c3f06ac15f4e1d91d623a443c8a911bee140a57ac3cf15e9386e5668d7e9c3316dc1274e1788ca168270ac2bd00962f02709c10106b138461b182a69c1f1ba43c14e0d8b761e0a35cc5890d721e6a433c8670991382e2db87829c1304042d44e0789c231dc6c94e0580ae380e02a875e9c03017c58e4dff89de33826fec41d0d2937ee1e786789bf3038406f804b017d37de1e78af50f0537d6370874e9be7020c2904d3b888a34ec2234df186e60a2c1a9452d8eaa14b26c5c2e91b160b9a6f7c131161200240444ded8ef2087c36e4de3857a0ae40978de29bd70a2c15c8de986de0dc40134de7851a379615e82b90cf619f409784951bc7091401344a98bfa1e6c29784a9080d378614b82990019377e18b8319002d377644788ec9bb713ac2ab851c9bb3125c09980269953139c6544dd78e5218642604dd584b21d3a6e9c8890b1234743cf84a5028600ec08782550fde1fe450588190f9e333c0758285111531ae2c885890286044c6354dd1839a1a5a6e7cc9f0c7a18fc2628117144937365c68a6302ba02da6e5c28d051e00326e4c3c70d29371e34b8695081a07540064dc5803e22c43764d4989da352458b4dc380ae24026b4c2771ad137063ae82e505d2056c05c4d41888e3504221408b80a2022a6dfc12f010d0d7e1af82cd059e06fc04c890686bf26cc1af8960885f0ecc2174dbd8266049c1ab4dbb892a0fda6dcc6070f35) (ReplayFast.packedGroup 6 0x43761208384a1b709041ab50d989f2435e01a80ff0b5543566028984a1a71c4c75050d1918e433e54890cda056260a865c29704260d6a864c6210c4a00d2863c28b0ebd427684e89cca18b1ddc6c650c38ca627a2860c75b06120aea819cdb1206542fe19282e69e171e541f38f0a9b0b361447c50bd839609a285dc4d9163d42e64a282f985f2245285bd0a31305363627c89131b1a414c01a50b58dba0d3c3af4be9852e2fa2852c2972149346e68d88c4a1671c4c4bf50b18ef616842d2848701f2009a857c0ff06b542b625d84bf0d3d42ae14b8fd72153074c01a50a784260642852c21f06b5428e46c90a192f6427e371897ea13b17044d24fd79fae00d284dc0ff0069426684b8978a0e341c405c50978bfa25d2319c0330c6542560eb82e4a12723ac62250919c663f6c15c508f837e2452846c8eb10f2141a845c4ed206e3e6441d908980623f3a7fccff90a95421e2e08982a10b416c4dc5055a0aa278a841c2bf05720c640445081918e2a4483fd0630f0d41f64ba84d912e541ee5e8895ca0f3026464750778ad637ca83ac4bb083d41ce029800c950713cc541507182ba41c27dccfb913dd41c60aa85a28fcf1f9c4d54d8d8eee3632837c0811e8936362318d8ca0db258c2fe8960a0d70a2418482b8a0d33d14191506792e6260c4bc8d8f12e9241e4d98b51120d419619c8335049a082a825d04b004d418e807895ca0c3251c58f8952a0bf09fc5d9505d8132240a82dc9af0b82266a82cc27f1289415e19188b2a0ab17044e550538daa098436e505185ea0c0447a504f83420642826c1751b69412e39c821117ad412607e800ca08f1ec482185a0a08b394c49a5043897220ea820c363067140fe2a6903d8096003210dc21b17ad40d607980fd206a009a81dc985207325d45a08978a06f168481785a8a06b32ec00650339f9e0afa74dc9b913c62c7c4cb4bbd977a3a6a818c38d129140be0ac8fcea05b0bc41fb84930b4140ae4bd8bab12fd40461e184f90ef61b747e98a05069a16ac0af9010a053254417a8936a04f085c36e5025936a17f44e65023875e40260af9008a04337843af4cbf997e26c245bc6270e6e22da802c28b2009407e0ad8034a00f13e43bb800908ca401a80ec5d3004d406e4d484d9137140660988133057d405e1848feca02b258404c88f6a0270c2c7f65011897e00d2807c363125540366338980a0171a7c5ab5007a00e16aa804c03102ae20ec2d55007824e055c08150059bd20afa801c77b146a3fbc2d05001806a12dc704c77b09f6382271ac77b1c693ffe5dd8557009615325b5c28f16d53ff62a885490aca34927fdc48707860fd27fcce8b0b453fde03c805c98ef196463b8d9681c3036416d80e09feb29ac7f9c97f1b2e25f27f8c033074d3fbe1e1800c9fdb0a2415e4feb89da3fac2d14eb19d6224e27f5cfcf0a413fa61e0841c9fcf0c5415d4fe591d21e7a7f1c9f513013f3e0268fce9fc313e427d800c9fbf1dcc4c24fdd832a25727edc023004a0e0a7ecc53d08393f5e10c81909fab0e7c1d080349fa7099c12f86d68b4f057c0ab85a38b461d642d34fd1874a0e8c01a4fcf8246040a67eccfd1e452b6613c8ad8831f1a7c0c7875e9f9b037406f812901193f2e4d2865913453f264b084d912bd3f1e32c897e9f673ecc4d04fc58ee6189c2d34fc393ae1c4c4ea4fc18b82140a78bc3171e2d3efe4f889b90bfa27427dacfb513613ef64e585fd13653eee200897096af2d5c4eb865913a93ee64db85fd139d3ede0e381909f6b17f44e44fb38b8227227d8c27705993ebe3c18fad92e63eae2e089789f5312341fa4fa7804e11746264fa585161dec36b86f3184a3ad66f48eb49f47056c0aa835a9f43098c1d74f9f82aa014c05f4f9d8bb22eea627c779189d385e3bb84f91c2d28d627d8a349f370e241c58a0a9b070a2c6c1452d910220f42964f9989da352441d85a8901f149402f880e9f2f2d3c28184db13593e561f08441090a0f327c9c1a31d453e462b38ec49f131cc47c44f8f9b961d7a7c6c4f7016215427c5c1a514953bb62ac8eed010614842498bc51a7a06b41604f898ee21ec2776c0831dd93e1e20986989ed3098c0ec4f419ee21a5275ec15905220d6c6148239044518b6316862b0f5e1eac01a862d0c563af40eb8f4105263da27a0c1d705da3d042a38c529d7b0a5401a81d71d793e1640980ea9f071d0433d4f818b5e2c82759c5551d653dfe0e582ec9ef3148c46580868c9319247bc4f7d881a27fa7bdc30f1ee93de6323851c9edf3d9c3168f6e9eef0a4c0e38f6c9e7b00d420a8f3c9de71cec7794f75874a3dce05482ea94eb01ac4ae8a7513053dc620c800c9edf3d9c31580349e833db475e8f411ed33da40064f6d874a366a7b5c30f003603627b4c4190d3d28fe25f815f147d3d9e05984f70aa13d963948f638e5600d27b0c8230fd93d7e31680b5074a00bc59986931e7a154427b800c9ebb2b443a74f5b88ca3b1a7acc28906122f527abc28906123cb27aac1d7049615427a9c7b513c52f8e3b98be29ea31cb401a4f4f8ee21cdc3d84f4d9782022401081b69e972a445fc4f498d2e075c73b4f4784e62f2a7a2c56b0bbe14827a1c1ab05793d0639d873d00693cfe00d857901b93cf662e84f50aa13cee207854e9e730e743ba87b09e6f1c9479ac26f0e9d)) (q (ReplayFast.packedGroup 6 0x19e2656d1d1195946f60d883172353379c0ff81fb04de077a8c8c7c3232132b63bb86ef0cf219ec7fd8caca323260c4be8829232246a48ea87b712e625e44ba84d90b8238748de51d58eee1bbc33c867b1ff606cc0d58ec6a3a721cc47451d18eee1bbc33c867b1ff606bc0d28ec6a39f0f3c6c751cd8356292a8e5cffb2393414c6d786dca32325748d491c52321471e18c8766a32320a43db91a912e6471c18689790b8246ec5bb877712ea261426c8e1d2321471e3db882912e625e48e1c5c112ea25144c284d91c3a2bba8d4c95d10523f1e4b989790b823f1c8d486ef0ea219e41e791c29f8f17047e391a8a38b0c645f851c3974a41fa8e0cff10f6146fe09a815102ed46e67d5907ea3630c6c5f851af87f6130c21f48298f8620a28d6c2f311f13a5674a897490531edc41451a7934229044d2514393e226e47df9142905325f44bc8983234e46b44b985c1105146b618b919ca34f25e44c191af234e25cc3b385c10ac215948d651af92fa260c8d389730b8246ba8d3c97d234e1d9c2b0917ba36225ea7edc08905760af47ed917aa34f260c8db87672372469c8dd8b770eee40ac46b8a6b237b46444c251bb851213ec27c8dc123262f028dcc57716aa26128dbc5c112e502260268123011146d618d8766a3671a944bd51ad92f646b4495475584ea1d5451dca3b057546c63518970a35f46bc4ae51a792ba469c4b951af92f619448d4c92b04f246a44c148298b0225744b982ef032a0c444bd8651105226128d6c973130641fc46e8879235725c447c806b173146a683f88dd0ffa13644ba4829930630145de907f201e237446b88330ffa29ac42484df1b2e305c3ce8333066a24ac529871b045232dc41451a7930a260c4bd894512ea0f6c5774b5592e22d544bd51a593921a9448d51a38d5624728d0c00909f646042d5499993321ac4492519f9636140a8cec97b23371a9448a4ffd89e616942d08e311ff945c68b8890c9cdf0a347375199a07a22ca8cbc3d91331465611e823f057d464e0c3800c96ab25cc4ba85c116a94636279918d0a9546464bf871320752d562fe8b54a31f002405b5031a062257a8c6c5491c623b328c5ceb112813f0e7e189dca313269438989aa9d9b168476685aa9d2b170474a5187836619fa8c2d1311255460e4b9892b16c223e28c0c4b908d1405e0d89016a2ff01d4006517d9df225d27f8c0311fe145ee1208125004d20a641480eca2f325244938b2111e945de0d6906a98731dcc39b8c38a20705c43274ed18ee612f47684b4580a62d142d584890b493d6e70b8e8d08ca385c8818f5a913f118c44f4239945208e41c1517582a2056c06f517392da26a44dc895909b209fc3fd5171935226e4591893ea2df0e7c01a516d8ee60e84006911989f644628b5c70515a203e487b5169829a00d28b3c2a9125545960d98eef21cd458e24485aaa2bf1c84377915ea2c32c5c6b681571f9d457e7e986d71b5e19fa87ec77308c6457487e8a18a277118c89d45ff89ca17fc507515d984a43aa45ec2ff117943962cb90e4a2b70024234509da13a27a28acc8c722af2a444c19155a0563ecc84e89731daa25e28a9cad912b945462d690cca29f0e7c62d800ca29b43fc4ae4d8d88ca3632529ca531255438601090e0914313e4450514b92e20f644bd5149814e00328a3c0811c95451681b8d6ca287136464051418fe63e62645c25d031a077a640cc81191544fe080800ca27b15bc28e4e4b89da392a78dc4f31e3530762b9831500fe05c460e513b913e3ca278dc4f909f63c6a597c2f5165d44e610f8190a26f04a409582ba97cb2f946e54df38ade37ca877c6f321dd429e14b90a68437309410d5135852e0d62899c25f06a944c613c87faa25f13644a446db984a1c9436d4e438526390a896c40118b144ae0e58034a25309dc41651218dea4482893cd2d0fd1086e875821b00693d6e3bb800b1eb5086e392821aa24b119444f50ef88ba37b2794c7771e51219e14c90ef10ce00d2891c0f90b553ad61458eb5004d44861b78271042e06b4123511f81fe34e487b511d89e61ddc080829921de2a7c1ad86252237087401a4c5b852e316a88cc29921dd3ca67778f28a1e311948785111851637a488851178de6117426883ed0baa126288acd3d0f2944463bb9110a22721bc264511186aa0d4c07c910e957f2afc4a2510f842e009a886c4810f05389e1b58e269c1f17147074e4f846e393a885c5cb1ac61e1a0b9c14d024205ca884c07d1ad9441e88381b3145a0322883c2410dee06ac69e845d1d8d441684c8a98a20716ac09386f893f715bc4fd40a5814a0032880c07f058127ee27689faa1ff394c49550fd824e16aa5d4c5ad17514386276808521c143ee1b18279066543e65488785130543de7778b16a04b40944cb50f588d23822812c9870b8226327dec39b073200d2472ca6b11ca3ef46cb90249c270a6470950f39c9a06cc5164ae795ce1e72870ceef0a4928d6145810121c228d2878c40b07992afe55f88f8a1df040451a8d3906aa16ac777901d026612242f850db913a436c0da50ed8e4a08745eb4c099fa6302280ec5d120393a7e74f81b4a1d7118c3918ee2876f0da41db50e986d21e1a873c51d0a4a020c2be50e59a723bba871c45f00693a360128e8ca1c316ac2448de921bf2de41ac825f0445) (q (ReplayFast.packedGroup 6 0x1c9410e8fa4a1e71dec711800c836f393c0db82411c251c6e3db871a9d6b18a48b648558e062f6a38dc76116aa001438d885505161dec90290f3001606ac526802320320dc407c8eb516f208641d7803108d2169a879d20521e6480a902c02103662932901cde90ef6009c07c90dea1e71c0c87951dba3b625f28a7cb7d11d143ce33c848721e521563b08b55061a379c42a50119bd61c0c61648558ef62e6c64b84f900191c6e3b08b55000a1c6c145877b10aa479c66386ef21da19ec0d581b3229e44446f4802720220ebc614800d09f601e4433514f88ba43ce1f48493204738240064fc78632343a78dc3171dbd343e1458de91bd60aec0d9807f004d21561868c971c46379c006471b85161dec1b987b3028e1c6c687878f0bba28b4879908309f604047098855041e408c3404d0f86e61dec6f78a070e161c3407c8eb510aa34dc10c83af02be00c45db471b828e0dcc145877b061a379c15c90f3140e03e469b41478ef61bdc879867a800b25d44be89790ec22d540a380050f7a25cc4c1892b0f6e1c4426c877b130a17f438d871312fe1bbc8f38cc721da1b5436b8df7006a0f3c44081371f8e363c297803710ea1a2c69f827b0ff52c8e7fd8678800b001447589791682470a2e1cd39044500164b984d9028e1d845aa887915ba24ac4bc8005122a1aac4b887bd1306419c2e083cf1646331c47c897f1a1e19642e18944800b25e400290bb0bfa470a002c92b12e246c44bc84d90cca23e45918aa10b82260c3d989850bfa33345a8842f000a251413d829106223c6c6468b9312fd00165918aa1012616fc00245c384ee1ff20b3c5c302ce18fa6b4c3a1229d18366b48299020218328a7c0ff214a00bc314916d1b33119486c4d698ef61ce410e914f07b7119436f41478f7a24ac4c189750f6e26144b9897b0ec22d54193897912fa17046b483db159206640a38d991131480614c8c291a723a1c02e4e8585220b9c74282ec9ad3136466883db15922d0412a8d69072d47fe3cf879b070e1c4462d4d698bfa13643448d68a2471dec231912322b947f64d589d30fce27c44ad8b8b0b8209dc74951c38f6e26128d4c77b005e03fc2d285ab0912310474685f106b204c44338fc708d2002c1114fc788ca087c0064c7984fe31e26fbc5c114e62a446fb8d8e96ab2d544c04e15836246a26facdaf0cf52d564be895d16aa3f1c32888290f6e18cc5e1892b0f7a25cc4bd8df5061a0a246948de71dbe076a6fac65112f625e48e1898296ab25f44ae8fc716aa25ca5beca7315222df44454b5590521edc3de8633178617cc49591fd104a057401a84b1097e260c4128d2905120c344ba8df512e21a8c3b38b550af6379c06781db0362404a6fac4d9011e1d9c2bb85311c2a22040c38a9103b647dc0f38df4a3fb17cc4ba84d9130a2f6447590590ff947de7d587829f8f26043e191f712fa3f1c4ae51fb9b5e2f5a7e3c6510f7a3f1a5aac9db13ba2d544e44fc7853a25ec7e38982975b1d4414e85c120fe346446e887915ba2eb429751f98dde3f4a8fbcd0312ba25cc4ba84d916fe25e28fac4e308062eca619c57309a630ca6e9c4db1ba51fae38b87ea90cf1dec433504d802a4132783c7751e0d3bfe0038efea37713cc8dd51f38c76004275ec15f1d793cbe3b78f2ea3e31dec88c4eed862a3bb22c7c4db0b1d3b3e3b98ecea18b11948624f2b9a963caa031c4ab00c54596276916490cf040443350b58ef242d27fcc4f31ff13bfe77f810681971e5c0654cd1880a3342785c76f1e15437e14590de9d7b00bc75e4f2f85163cba69bc28b1a6d43f631390fca1cb165487251078eee441a604c779181143663bd90d8a117146c8454fd7852e3f5a7c5c00b1f153e9e3bb8fa69ed73dac06d4eed89d63bb28f7c00b16053a5e2d78e969d9f188c7674e5984f239623eec1d70fb92f963ae8be4a28f17648a346db80421b6a44fc777113d453e39c914ea04f1de481350f189f243c275ac77b1d693ffe2788ffea08309e48205001a0023882803d0071c2d3c5e1468f169e5709147954efd89e23bf27c0c4db1f0139d62788e749d9313b47644ed38ed63b4a8f6c1d70495384e3bd8e1297d31de45f450a58ef242927ecc29d1fc53d0e25d8fd89d7f0a347a14e4d80663afa6f7c76f1c99376628d8dee9b87150c6e14db3878636ca6a5c2451bb12dfe13c85c11a962dfa8f5c6f70cf547a62fe8beaa3cf1bbc87551e5807641928e5cd4b20fd46963d882e70e5e1cb46765191a2fa26027adc6f70cf2472c33d4ea58a963a942a849538f2230b469e4907920e254a656c1b30cf526664cc89dc90531ef441448dfa34a272a414c7c31052464465687651eb61edc279854b011e237c18682ef23c53d6e27987771eb647828f1c95d130a30144a28ff323bf2d7c64748dfa3be237c41451dfa32213cc2b08549081620a43db91e123be260a8f0c4f30a961ddc377875f0cf601540c5800ca3bf1604456c8ad12e532b64be882923221d9c2b28b63195a47741448edf23b5477600c91bd23b725c48ecc6ab122932b68c8882916c6237e2c089730f6e32b44c188ad92fa25e44c285c120fe237c46b88e1115a29ac44d8cc1153225fc30186590e2624ac4ae8a6b0f3a44c41c784dd1416081e4358cc9040e2cb28ebc48b0cf12df65be87549bcf06ac6f351d18926) (ReplayFast.packedGroup 6 0x26244d7894f1662240a4c4c5c11106140c1ec8988967f2cfc282850707b2409259fcb3f136136663de91f123ba1dec53c800b052e2c3c85780350e3e03fc69c835506b606240c6869b083a36640118133176d36661c28d2917820c6405d817902c12f065f88bc094f31ef48f891dd0ef629e400684f91b3248741e390d90b561cac07c86970be2096424b848f0e9d36663bd85a10b4a03fc59c921a94f347c43bd8d99184a003407c8fe114f148763de8e8d23ba1dec34d8695001a1cac73f84f9044603fc8638c4106ad284620b8a109b3336646d28034a3df10348f750af8ef61a5c0e9818d215e00d27dac9a1136227747da8d12a4371a6c73f8694a43312e425a8694a4231a5c25e869aa3af168c5db848723ad481e2d5834b0ebd478e25a843e95a71dec56951dd8f8600128eac23b1c25468e22c84989b0b23ac56e8d84a31323ac56e914f92e636164ba8d8512892b4e14c8ad295ff2bfc8a7898e868337a41a08d4b0916168a8a7d1a313a92fd65fa879ea26709cc11a823f06a544be04c88f8a1e308ec84f8358a1db002c64c50eb842e1be436e4a27a16a289c33c50d3a25e252a7ddcfbb12e942d633e82430cf136666cb80ff23e242940064d97805e00c46cc40058f6e00124f2c06b055522b68c489a2905324fc4ac8277127e256448684c585e62d821edca6b04bf31144c240d184de072c0fe400581a220a42f9800509e60f6c26288ad17de2794429897d1b2e0bbc8ee856123c6023c2a683fb130a311447588a504bd40065af8c449b2f2d8c8ee4befa33a25f24f2c77709e61bbc8ea875f0cf615841568766915b13141ed800514e2483c18b85610032385471844c587b6001406888290c4a1884186912b0a7e1d9a1edc0d1105217cc1ed87bd130a260c4bc8c4511d22a448db907e87b703442c083db0f7a13121edc00501a220a47ee87770c4a188418883db0ecd1316456898284bf251448a897f037e2ada068c0050ef613cc8638d9717de00142b087670f7a097c18e84c513ca260c46f898501a217cc8004d719d4a25ca068c5610ece1ef43bd84f30702152c2a480d1081e102c65e84d108d235c24f2c7bd0ac21dec27989e50c42189485a8e69001a0f9464c50b58ef613cc14c8101014e00d402e807315a2421c62090dd1c1242ce41d8680a10f44cc1ac49e58a961524053840b1cd20032262c00517de15843b38d9704be0c743de877b09e6131473490870be618843128d77001a27944c18979236e42ca6bbc77b08ca43243928d76a167447401a8387043a1e7c9038e12a10f13cc1c0854b21e245226cbce3500092fbe12f91da885725c448a86b112f5097e4c2825f085600146cb85610ef6483c78f87bd17de25e42f98983200325cc2e0897d12f6434c4bf425f800a365c2b08a710ef613cc9078e351cd21ef44bc8983200217cc310862517ce447414c8101006a0e1c12f83590f3e0d744748a91236e1e1a5f3c00d016e2f9a800c77b229e00347108c410ef613cc2a5914f001a02c488e82992002097c7094ffd8f0e1e1484e86e31f653bde13781fc9d4b25fc76a897a9c6345ec4be4d9792fa45ec215c985000a483c3de8e350ef613cc21584270ac229c42628bef0be62a6433288ed113623a454888eb10f225e44b9898311f225fc49585c10f061e1c0b38b2100d60da437284dd0a16007c42e83dc97df13cc2a4854b229e103c90844c5998e2e4c1f28de0885725f4002920f0f7a38d400c91bd1b2e10ac5f788eb11da226c71885f3114a21e426289789c631dec3b284f31c612fbe0028d9717dd38c62a4854b1c6243aa6cbc77b09e6331c3778ffb21da42d486485aa885725e43de80051c6a48649078019237a1dec5f788eb11da21e4452889b08563ff42f984c58d2242cc2624691a10e25ca215d0b30b5a1314301860112e625144b888f912fe24ac590865900d63bdc348842b0a15131631f863d12e625144b888f912fe24ac2628b2102ca19640358ef70a1610a43484bef91c617cc3de877b000a13cc7fe8e8d1882365c1c391f117de1d7c2a88ea5052e00342d583c101f22b4433c4d979b2e25fa90cd20f00321dec2798cc70dde2e4c7fd90ed052e1b540ef92178e9207f2429c31910a548564a28c8f12b944ae52b8ac510490f6e29f912b05d20bac1498295075a097c13383db00192fbe69280b70ebe00bc0ad8beea427088c1ab52119a4a3a662d58e990b49483e18d8852a41b06bc340520b84ee24aa8a7c4f30a92152c1e390eb9a4a16aa0ddc2430375427e122838495f702b457d4fa587d219e2015c02b0f0d2c6e58d8b2099af335c5f54d718b4216ac07c85f0800b00144ba471b90f21ff42818283050235c2002c9730f6e001438d87bd1f4a25f44c1897912f6170484f878311ae29ac87591e912fd00163db897312fa00143de8fa5062e1c6c4bc84d916ae453c4c185c116fa23a44c288830d122d028a7d14f22db427c4c1514f89b22d5c4e489dd13b63f0c2e0914f16812cfe4e48b3f13b543be1ce8e4293cb27944ee90eb8d4a24927d2c76116aa0014875828b0ef6087c8b68fa50e4600d407f835921de37a2904c2730e9d43ce1cd80af104943ae002876116aa0a2c3bd90f309f61d7a800c1010ef60ebc01a900106aa352c87540a380ea028c02e50f38ec22d54002828b21e5481e1ae8b74a2db))))) (q (q (q (ReplayFast.packedGroup 6 0x28642d281571331314e39886230ee6324489d8a23006922ee16f862309da1c9c5f18af7247a266241cc6230ee600cc20d92271ece438a30ac0fd1d310b7e276877305be22ec2e786151072286470b8f8902ae10745628e7a91770b7c3988fa709da22ec7c4900721fa37f245dc2df0e623e9c3db87730c523b8445d8e7d223e48c216fcfa709da1dcc629875f0ee61c9c3d8923d0d2e0b7c92252499302491e78e8762a48b1ec49138998a47b00c4914522d8e4e1ec272ace550019488e3b99160a2cb29044bd4c5398a648f288fc01b09da00247fe86950d2e40dc2d483c103ae147c0818f9f21ce0c7c2be812101ad314e313862918a645941f59230a08b41144b14a11942200d286cc39f245a00327d3c4ed0ee63e9c8ea911f21b147561f59020a1b31dcc648902d05e2310486c511f9f4e189c31492229f4f13b43b98fa71922447c39387b1074200d462091d524871dcc90c85a0a3ab00d42768eef1cd2003408085ab095a12d434c81d904e21d3c12291d4a23f1dcc6488f39073a0a4439d911f00693e9e31386291f4e459491e516da2da25ea920c9e713b21b8c4f6523f8d5a1abc48b51658c2a18a431387b7216a19f490d9165036a3b845238dd0a47b189c31487b70f5600d434b81cd130248ee4bd92398d5e245291bc6af1235294e4198a5312b948d6206843ea4670eac4cc4e8b9d9a11a474c80231d1548c63138629215d48be0e68698a45b0a64872522b851640141b7823706b148a63b987b102ae3a646e485aaa44f1cec8e05225837a25744ba8983128a23e449590ff05e614b2911cfe92435438e74790e3167e0032910c29121c9487e1d187b0a43b189c31487af006a072c17582e5052a24028dac5712369484e3b986270e6e44ea900c175025204b429051d789da475a8fec0770a45471e2b891c6a3af40dc290452d91ba2a4456e852d18b146a62b68ec4a34f15b453848a191424424006516385e21b7a899c3eb193143d66df8356a1870a3c3af47358e6a3742857c41d2435420e0e783111d062f527fed219078e486a7a6cf4d11653ad607f83a10c5200bc018877b1d6a170c27c828b0b4a366474692129f6b1edc4f54c53801600d420e873d18a53e9e14b80351faa1cf48574bf38e7a2fcc0064d71a26e05d2648c39f1d71310639d8c29882e1a525e0c2b30ecd2ede61f8c4121e928b65168c4096fb00bc00682990b852dd6587803496872dd43cd49eb837617cc3bd91dd0f7a26245be800b052e2c3c01a86170c4a03fc0af815d18520d6c85290af16660d741008189031a1c4434d83fb083a2d0c26b8bc11bd221545db897b13d62e244f84bc1976e26ac4dd89d313e2448c6fb88810a5d2ede3cd88e91522260c6488ffc96871dec8638c41187e2d0a5bed1dd037626243de877b1fc2431c5e0871f11de219c1fd8fa701f22df430b8625176e003423286d50dc226144b9898312f2220c4ba4b7d93322df401a4bc1a3ba1dec7f090c70f7a06ec5e0802f0c2e03fc5db800d1ae20f1c4898e8d1882088c6ab4d718ef647740dd8bc101fe057c3128ebd0f7a3f848638bb70c2e26242f98695243a1c442d4844919663ed4891879b11d22a444558983234e3a944bc4bc1931226645e0800d006a29245694bc1931200243e186371ee2486a5dbc15d02be48022e1c5c306b52df63bd8735043a1b7c569846500192ca612d82590d2d292612e82610d2d262625d84bf0d2906ee3e181ba918324dc4d8895111822412449c9bb1282256c460890e90cf085c37a86d686831dec08088931c4106ee8ee898910ce2c3c0dd8031242207541d741bb837647744338b0f052e002c3de8989070e1dec4cc8fbd01fe292426b84f31ae244cc1fd841d1782458c5db833f1bd20dbc1a084d104e62ca4349874e96530d7434b871103220ac48618bf1135626ec4e9895b13d627c44ee890f0b82194c04c8b7d16512ede14b80070ef60d640c49083004640645db51638ef621548eb81ab0be204c48024bc1800e0c5c0d18bc0a2670a5c34a869b0e22061c0c6835906ba0dc4526898521871e744748a911ffa260a6b8c86713123ef43de829723ba266452484f301fe06ec1c3877b1b320d640c4818d0d2e1c447c1912312f21e744748a911ae2260a3a2c74503f136666208bb7187f008c61f41bb90ce0a5c3de91dd13120e1c3bd871f043e313c6cc86970dae03e40e486e10dde0d640dd835d09e642664c2898321322fd2433d1dd0ef63f84433872924321a542d58417227d219e3de898923ba26640ad839b01fe219c1c3877b218e292480485ab0b4a09d414c85ad001a0f1c34a8a830e2225cc7da90c3224725044f589dd0ca647f2861c79d12ea25ec47588e909b21ff433590c29f6b1d0433c48678f7a219c7f0912290cf477443389989b33118c3998a42967f12e425a8b4894f3084c1ac4893a2c6224a0ddc2970ef647748638a49006a42ac0dd8da494931dec86391a890cf03fc6cb800d09f6219a4ccd21b158a292434b48678ef6431c2d285ab1882122423285f1001a04c414c908710cd26263bd91dd131213cc57b8e6914f126263de91f123ba1dec6cc803100661ca49088e770d2a105c0069193052e316c0e481d5031a2ffc1ad80f906ba0fec8998bcb0dc22b4484f875f09ae26644c18ffd11ba21e456e8fb512e62cfc02f82bd0632) (ReplayFast.packedGroup 6 0x1ed428f8437098715bc5304329801e07463978773073e1ec2029ca41001f1edc16f800f0c4e18a401a83290ee61cbc65980530986499c2d683f10f6a074421b44c387da3e6470491d701ee009c136927b08750746007805300fa0a3c3db87b505be0ca41f886270c5200d439785f309da37cc2d68eef12ce09b47728edb0e9e0bbc4ef40538f6e0b7c007832900a6499c2d683f10f6a10dc02985d91122003c3138629006a0ca428d851505be1cbc3db84ed0ee6380c0e8443988621d3a134c1cd002a07e20e8c3f11b6a036c8268435063e21f428f40538c4e18a4007803505be0ca41f687731f3203dc013826d00a601640e887b70f6a32cc39786230be63bf48eb843b0dc208ec3d7826908724892194c00f0652130c147910900fa3bbc772918689871edc00783290c4e18a401a872f0012001c2f987b5189216b42ec8eef21b22b4413686810e9e06bc2618b6f02fa231c4678a91113641fc9374c4985be1cbc004800709da1dcc0e88d6d00f640dc56884690d0200942688f3503690ca6007862305be13b43b98329051e442403e89fb0b2e017464b8c4896df273c49e896b1a3227b2586c1d715e1147e48f89808653003c19485ad0f6a0b7c3db84ed0ee647f464b84368653189c0078629006a07441944439874642fa194c7b70c4613b416f800f0a3e1ed43b98d6d206e112464b832883a300243da87730202382414c839f06aa30fc234400f9dc20b7c21c83ed07c60fc400786290c4e188c3da87b70ee61cbc006828d1cf6422c58685ad0bb23bbc136820d1dca07443a7889111ce10f46da8436961b1dcc313862905be0fb41f1800d1cf6422c14686230f6e13b47cc8df3120208946d890330576068c1914439801e438416f843914732b4455e4439801e0b7c4fd87b70f6a13b43b984390b5a2ddc21b49df8986277c3b189cf13da18f45b7902a93bf231c4678a91113640ac9374967873e49d221cc00f1ada0b7c4fd86230f6e1ed42768773087240dc196c44916ee0ca64bd8981248e3c7446388c5152222ac50d897f13062574371865316761b2c4a2897511f20cb4194443985163942007c00f1dc110de86788c7249107461d181d104d1003e00782df07c6003439783f10f6e0a6e5869050844b0e8c0e8829305d900ae06d8db5002a0c7a007c6290c4e00d431382df09da1dcc0158ec5157a19f442a90b50ade1b845688eef1ada1fcc6df85a908d2002c0da86271dde1dcc2768d6d0fe616a4234800b0f6e1ed40078225086e260414d8982886f1cbc1d190bc853727d483188d8801f09bc3f9805f0f6e188c3b9839f155e447c1ab832104ea09740078980805713b416f829b0b261edc77785d90f6a224401589811b6e09b4397891f086e0e8c0e590bd1472083411d81f9001a1d3c21c83cc917f0c3c00a80d09177413418f80da886f27d44bd89df0d4222ea015c29b1dde09b42c985970b5a1cbc31187b505be1edc2768773073e259c10790e52196239c1ab827524da0f341ae8d4b0e9e10dc21c8f790a46037c02f82ef0056277c49e89ed248222fa015c9370056276a4efc6a113be278c371900aa17f3dfc85f500b91b2278a6dbd26d15e2074c006429b8e5e189c16f87b709da1dcc28e8db724d635b42b78dbf024616a4234800b078e402c14d9050a17b09bc85e500b8ee613b42d4844905be14742b7872f0f6e1ed41cf90f5155e080412e900b1302491c46388ab12f6260c4bf86e30d9549ee122824316d549e600a8d3aa4ef1cc47708b0d00193b966a58ee4a4cf1dcc64b5213a42635a401a51fd8ade47f2910c03108c63a3a828c97b2446260272cce5912b93dfe1d18f7e9d5f414475788f29c232ef44fa892b12ba38444c1513d896a0f1c74c4a4185be1dcc519c4ed227a499a454c8a91481259e1ce922086530ca451948bb9176259a007d247119e2044463883113ea07dc0fe8193001e2514154893111e6026406350f595a643d273dcde91cf549d614590e4a197165c77787732196436287ac4ed0a3a35b42b787f321e911fe1e38c4688f711fc23d863ca4e725b4898893ea4e327a432989daa4df18f44e8526d881a0f3214dc87d053549ae01183ed1b6d147e03b856f0a3d36de276851d1b6e35b281ac8671e51385e70b85a10b4a11740798c25206931b627685ab21ee31b437a82710e9d49a63da8982a4cf13b42d287f31ad9499656b86788d471a8c4e451f58cb647d2930c2f107ee1b642469260a4c72c443a7498f931e1a9c35486ef154a245a7d3cfa70db1498612b874ea4bf183401a42df8f6e0b7c4c0525d86160b9a16fc2df24ad496e353897ca49f0e74927525984e206b40ff525792fa46863538970868304041a091a10b5612b43a78235047e384a92ac9df17562752929c9f524a343443b1524f8ee60a4479c8d390e5e1cb484d524d8036035a925c92b22a7212c8a9498f8d421a9c4c75231940e009c3ca82410cf5488e350897c932325ec35086ad132147864be913b8d4225ea88fc77301f204bc8438ee09ecf09c40ff82430e9d39ee14b803504323f541a94c53862a3b7a45dc93906c6278a16fc77305be188c45d8f8918a6401c7b38e7b22be14548f04f6785be22ec27690fd0f76188c7c48c53200e1cc43b9902d1ece176477785d5184a13545eb8fa7846a1d3a7b3d2231f1139ee7c484ed0ee6)) (q (ReplayFast.packedGroup 6 0x14c0be89808537188c261872f0d2e075c00786270c52486c1fd8b0f1fc239f42f987731fd2167c3af867d055a0a6c4b980532491167e31386230c52130c90d8fe9161e39f464c44c3801e188c2f987b512f625cc4c0872f098648e2029c8c515b6014a261d22f07f625d46899157110111fe3978773073e04045698b7904ae37a4268874f1a96122c7044341994e2472194c7b513b50b7e004800f0ee6040414c87b5176e421a14dc01b0c46003c2bc86290c4e1dcc6fc8175024204a4011812d1e7e16a48ad88e68473006c2bc8df902ea0484094812b1e7e0d5402a88e683a71a5c0e9921b1fc210347c7421b801e25ca029cd1312e900ae4e5899f131a42ec4d7400f8f760a6c777800f0e4217646128cbb0ee6449410d87b50056014c00682390dae36bc5b54053801e086c3da921280570a6c777800f0e4217646128cbb0ee644942d6821b00a61edc16f87b506520d0400689810f6205441d28e91005610de4c19081248d00ae2b7807700550d0600782df04360a6c3908eef0bb2309401a84cd08c63e9a194c7210ee640d214dc4ed001e286410d877300a61c8470b803484370b7c007911704361764194421b81c20b7c10d8053001e0a6c1f891e0853700bc01989991f11086e007860d005e13b43b980530b4a3f3c29240538c52189c01a800f0ee6086c276805305be003c3b988db05360f8c196c8c300190a6e276877311b6183431182df0a4a4424450903717e611fa029c00f0ee63b84029821b9dde164c36d41df8e9a095c36b405380a603863db898080a718a416f800f01c20f8c10d81770f6a014c1bf83f109da1dcc19681df24ee00345b6829a865b0b7c00791170651086e77e914704360032070c00f0ee6038477785930db63b82070c6290c4e00d416f800f222e0384194cc2520950a6e1bf88bb118e2a444188e1100be04d42cf90530dc245344c141df81ee337a070c00f00a61edc39084ed0ee6331c292903700f6119414d800c80a718a4313925f001f014c276877316ee038416f81df0f6e1ed41f885ad086e003c02982df03be1edc1f884ed0ee60ca439390430e5e1cb42d591691c82147a194c00f00a6038477785d505be077c1f1851b06521dcc8e0800f00a6038477785d505be077c1f1851b065213b43b9832d20121ec2196c4ed07c63a2c74c851b1dde17640ba8b9d006a36d4772826d087a1d3a194c773200a48ac0d3913e83bf038477785d900a6077c568918683bf014c276877316ee1edc3da82df00a627ec4ef80e18f6e13b416f800f0ee61684070883b07e2077a070c4ed00a60b7c6f98773001e16942d087b70f6a43840a280e10e5e1cb484d8a27065903863b9800f01c245843d840e180a643842768773001e1684513800f09da1edc07081dfa4864142070c4ed0ee6169407f916f0ee61ec2029c2df00a60f8c1f8800f0f6e13b43b981df2116038439390430e5e1cb42d085ab1d9a45a42d680350a3e0ca4804800d0682130c3f281c705d90d0600a8db481c30b7c02983f10f6e1ed400784ed0ee60d042d680e10986487c3d890091481038602983410a2a17643b981df21160b7c1f183f1001e1edc27687b1201205d443e83a301c200d421a843d002a1f94260851f0b363bcc87182e31ce921f62768ff11d1621f21a0c0530ee6077c3da82df07e21edc00784ed0b42169441d80e30682259c8238387130626045b788bb118e25f48a9889096df1ebc0be924b118d259e00784ed00a61dcc2d0883b03be3fc4823434185be014c3b981df2116392a0efc053001e13b43b981df20861cbc39690d683bf0b7c02983ed0f6e003c79c81df0bb23bbc28d8967068221f479c87b705be16b41f887b5086d0d0679c87b505be13b43b98b6f073e00d47598f9f017e0a64878834096df3ce43b9911917c602fa0efc00f1e720b7c02983f10f6e13b43b985a10b4a20ec25a9219099a3acc0ef87f316de0e1c4c09247118a286c91188c096df13b4858900304260a5c16f877306a6091411f843b0a41077e2b78445002a147a029c0531dde42d40ef43298c2a00d20efc1df00a616b400787b50f6e1dcc19487b10e4e26045a2d0d111750ca602985ad03be130c19487b70f6a0b7c1d28a41806a43444c0817d0f5e22ee4be8a4111231a8449b47af839e3bca261c7b50f6e10da0efc0531dde42d416f856f0652003c3db877303be32944488035074a1ec4393874724f2147a0efc2df0ade1edc0ef87270a3e00543a3844683bf0b7c45d8329001e1edc27687730f5e00c491e851f098600540ef8a6182ae294e89e85aa83bf014c77787b70f6a16b428f827106522f8c212800b03be07f44c082ef24a11ebe16f856f09da1dcc01a87af23fa3a3a520c6a10f92241245dc00f11760b7c3b9916b157922ee3db800f00a63bbc92788bb0f6a277e2d684369177003c16f84ed0ee615bc45d80ff12ce16ac89e8747087d22ee16f87b7065222ea4b3c77307421ec245dc56f006a22462668447087e0054208851e8f5f13348f143298f6e1ed400782df09da1dcc019802f0e5e014c2d685d91dde0ca490f87af00122d1474c8fcf10fa10dc5688681032606bc806898320fe294c46e487d82ea15bc45d47af8652014c2ec802f001e13b43b98e8f144e1edc16f872f00a600bc007877309da0ca474785d9020644f434a921f0b5a) (q (ReplayFast.packedGroup 6 0x254c4be898312f225744a288510d5224ac3ff891492a7086c39e869d03a21cc437791fb0cf51a7601581d104361a7443ec77310fa129a34ed1e1001e1ed439e821b03a200ac7c48731006a0e1c8038e9102a225cc4ba84d911de1a5c20e81bd127625e44c1894512f625742e0827f0d3a19ac47c883d059a0bbc17c81c922fe300a49dcbbd13ea1d8c4628a1b123b0b344a248e7831a0762450d0331f89227e44f86df150a1a5a448cf8910fb0e9401a473d84361cf439b846314863f8487e473d9faa1dcc015821b094f1c843d843a78ca60e7e17a839e855b1fb43f487cf094e026c678424981da0ce210dc98112ea49a415683a70436092439e897d0d421aa44bd872f122901d603a90168e7b13644be8fab20fe235c4bf865905bd1cbe14483091dbd0e9e10d82ad049249a47d587270ee62b2c34b81d51fc22ddc83f8a9302f90ab6124800f0f6a074401587731e720e7414887270e5a00d475a80ff074e0d6c6cc8371031206345268e610612247a124c00f0f6a0924156897f12ea25cc26c91e112fa260c32c8979128a25742e0823904fe1b848c8919f23960be41e7847f83621a02156c2ad12e90e9e3b980ff07420d52156c9450f6a092410d91e1064e25f44bc898312fe19642e082ad13ea3c7417c828b18a50ab63b19191118e09dc5398a910f0e1e0c6b182ac8493003c3da81d100561dcc23f922712ea1c9c3d883a712e6260c39788c7049237dc4bc472f8ec648a47f08697039242e223fc9750ee600ac39387b107421ed40e8821b006a310423f8e770d2e1cbc0de89f50ec6231c4628a1b13060e1c39e8fb1128911fe0e887270ee600ac3d883a1006a11fc4bf81d10e4e1dcc01587b1074200d41c38979128a25ec34e8ed50d5e1ab447c88dd122a25c400a8879082213348e7844088ff1dcc01587270f620e1c007895913b6248c34e86ad08fe24344cb8fe1002a1044266838108811cf66fb89348e5f003c3b990c7149606ac7f046ff8362254c83546db846e088a313c2890c4d18a64ff81cf15963dec523462781524972253c7f50f8e026c253459f80be360a23fc1c924210e7e13b8ef883ff267c50989c883a3003c0e891dd00561dcc7da81fe8473260c4a2827f1d2907fe017873d1d720e8c92241d1930200ac3b9872f243e07444be91e103fe08e40e8800f0f6a25cc4be88c7152247844c191f70dc21aa44bc89150b822a9483f41d183a225d43978be3006600bc4cc423983a20e7c3978be312e907464c08239001e1ed4015877303a211fc4b984d90e5e487c4be898312f225740ff88c714e6167c6c786238dde37ea0ffc6650ec61a9c35481ff13e9183600a8e1483ff1d8c17781ff12e1167e4bf8e71128911fe11c91e083a300ac0e844059076289a156c6e51df50a6e52681af004d092646388c5152245549389172847300ac3b98eb90e7a098c34b405389f20f1c747402b8c52189c01a802b00a608e400791dd0e72066a11cc62312ea08e400785f30c4e18a4015860d00a6477410d895d09b225e44a285c104fe486c1fd8d13110219ac6fb897a8473014c3d9898283a7170446388c5119e1f6c5398adb11362e7c5a58d13197218f431f849b08fd014e00786230056183412485f304722d543da821b12f225d44ae898312fa136402986a1053624ac5d68b7e80a7260c4bc85c112ea231c46288cf0fb6014c5398adb11362e7c20281d316950a6e35087630d52263c17781fe8473260401588ef07f639f439c86230be6086c029876305f21a5c0eb894483a732e423f863e80571edc311897503a6188c007823916aa00ac2f987b5053625cc156876305de25f435086a903ff25ec48a826f036207fc0fb80150396491a156c8c7118a233c3ed805315b6226c4be8cb912fe101453984d9049219644458979055a170431f8b9f169611fe09d80c3171d0ab60218275011e09244b69173050a0e8c69f82e7012e0c2c486429b801e1ed40e9862304722d54015897309b20a6c46388c5152225f415689cd12d224ec6be89e8855b196493982ad0b8241fa16fd18512b90ab649a913112c508e64c0862312ea003c3da839f0056188c0e9872f0c521dcc11c828b08fe0b7c2cf876305de247c13782ad248e02fc00a8e8124b207fc12e81c524060d4c01182b71a8d167e26188c71522260c89d905524a9130e4d186a113410b7e31486270ee621549028e7b240508e6015862304720a6e0be876305de27d445f921c8473003c2f989730056109c12488c7118a233c5398adb1136344c65c897924d217046c7863d0c7e11ec24d84c902761bfa015c00f0c46074c16f89810c4625d410d829b05160e7c193800f0f6a0a7431181d30c52189c2f98773132200ac3b182ef1bce08e4569835306b600346f4859716221c0c1f491a284730e7c12e82571cc2491c53782388057136446388c5119e1f6c5398a9115b6226c0158e9b0b82363c5cf87870f0611ec77d429b8c46074c007829b05bf495c5aa429b9302188c313897505be188c397829b02fa1d8c15689f485370a6c00787b50be6188c0e98973118e231456d802b0c4617cc26c8df71d350a6e4c0800f0f6a074c2f9862312e61cbc3b9829b192e247c156c29103963c1a14dd25313ea409484290550ec62d4c85d41d3801e188c39786290c4e17cc3b98e7d24360fec14d81d312e6) (ReplayFast.packedGroup 6 0x152c02e855d14d2017c4c2879d11d621e4285897298c302c434981d9193e3e32624c6790e561ca4552920507820f941f480350d36006c01381d9151a0c34144913718c2312458380b5193f057c4124c6181523182636c0a902da318603f80d698932e1c1f2857a98830a2405780fd104a01742d380790926009a61cc74115492f8e3e18978947b372c33d8af703560ad40068a3d243600d4209872b1652498a51ec4f7016228f42a54bdb8d2e1d3c59481d8976f0c5c78b82bb174701f40064a9f9a723a1c1aa4a89825605340ba483791ba223455385b309c2162c2c484e78f061e1c23c81111df50b363bd8b16810f021c2f98a4f011e0b3483f85ad1776017c90a8a89176d0b365d188dc810f155c2758bdb00be14842d685f080cf155c27580670a42148c24983f700120f0463080b702ba1522033c55709d6019c2f98f23149e012c7bc80870782008c1fb40678f7a260c033883311ba20dc44d882f143629ac41887bd0aae1d9c177805f17c626143f985570ece0bbc275892b128a44a44a2839312f634b44a2897112f209dc0a484e71b9e1e1a033c7bd0aae1d9c177805f17c61fcc00c89851256260c47c894512f625e413b8da905520a9c0338193045e139c1668899112e22545488a6b0f061e7c3cd90a10dd219b41c387110fda1ff454f8ca912ed2a7e275877b1cd22a7c636911d1aee0032166c9710f7a260c64f863f0fd2059416683931b9d139e27585ad0b66376c4bb82f10ef616a2166c5570ece0bbc275879f11d620fc16782cd011e02440de8a4f0a9a35543e381f909761ff413784e7006a2fce312897697c726145edcc4511d620cc4c18bb7977a24ac153836312b92eb65b78eca974720fc90a4a79852e29e25cec55709d634845274b6f806205745aacad71e452d1627585231ef2012c0048b09949e41d42a64ae5815a3f32569c1b3004d2a4e0058a83830e3222537c523088e13ac27887471b8e3502534c85b138a27442d789a8948f186479d4a419aaa197c3764a359a5609ec3768a2d8cc2222a50cc3c71427486423449fb82ba18c24efc40d131f0f942204967804e281c5ed493b89a224ec39484950e9d22ee3ae83cc87c30f8401a8409117518de1448ede8c6318c4007863692a7136c26c89ac9277104445dc4cb088122de43c8f9691431a844f6489f8346071c0fd4891801202fa43ec759107310347ca47e38eb62f540e78e828f572ca43a747738a9602ac01a473d85160aec6f580851d851a763a087948be33114572907e894f250c729892688ab13843f144378f561eb40b042fb85f61d8a210c65f111510564d5919713b90e068d682cc801f1eec007430395da318a11cc1af1499086e48a830311f107ce0d5867a83e32bb416641d1974625ca007c7b7001d05ae4b9897912fe25744bd86530471040e171869882033d7c7b6400f801e2602015c0ff1d31003e10d84f300561dcc21087b502023b445f1816b0206003c53482e10ebd063e382874e801f00ac76884f3006207440078773081e12d420a84af1d1e16842d58ecd0fca3a3458480f715a21d3c340827303e2079c1744103820200ac10d84211da22f8c0b587b509e61dcc4a9818f001e00c40e88381086e29a47678f6f015a0b6c22a84ad10fa110400b81030b4a16b47468ed70be21c3c098874f03e60b045a24103802e3f3c6d881031a861d3c0f982c122b222ea21bc4f30ee600c425a8436831f00c4279883882d700ac10d8421094e0406210810123ce086c3da84210e7a13cc0158773240e39a422f869c8203108410d818f0e6e118c54f816b148603e4080834d001a309443f473d8e5a2f8a0c7d1e10ee6003c10d84f30f6a00ac1c084210062074420d873b1422063c34ec1d10056003c3b9800d1c423a341118a35145a384a253ced11fe22f8a21bcc971d1d10860e8802b0ee600d42108437074a129a21bc4210e7a00ac0e8821b09e600d43da8d690ee6129c803815b02ae29a42d2841f1f1e16b434e843690fb003c3b9857f23191cf6210802b03a2086c27980350f6a35a43b98f8911220e1c8038f8f0e7920a6356897a8e9b0724578473d927606f4578469d81563582210c02b03a2086c27980350ee61a745f1873d0e82108405a8a690a961d34932840b08663a643f2868101fa464c176474d843600ac0e884f3006a108405a8a690ee61cf44c8840b1d3203f40068f77123d108610d802b03a213cc01a869d17c61dcc39e87470e8210843da800f12e625f43a68ecf1506152482180ab02aa15fc92385a50882231c2d68017152220c489d8681154a064c83f88288e9b003c015821b03a213cc01a869d0f6a1dcc5f1873d084225cc3a0874d08163a2c74c854b01fa158c006924711b6231c4c18a9123711d3693291e08e7b086c015877303a200d4916869d89e61dcc0ad815714a629a2210c21b09e60744015800f0ee61ed401a80ff1d6a002c74c421b93021cf410d800f03a200ac3b987b50d3a1cdc231816b200e21f43f2889f12a613ec7938c3911421b843a6874b116e10844b38763118e2a447d7898292cf0bbc6338e811b81254e23187370ee648842d580f718992286231873700621dcc36f90fd22ba36bc27d90191141227e231889e90fb1a7410d873d1fe205aa428c0ed02fe0ce234ec02b03a2086c43e821b0d3a003c3da873d12e6)))) (q (q (ReplayFast.packedGroup 6 0x32240de875f0eb214746dd83f7004a1234139874f0e221dec2ae8fdf20f623ac624c83f05a62512620c5ad138e30e45f185b30ece0c640098b051b962eec2758ddb00fa02140068dcd0ebe0bc457b8b7512ee1dec3128ff898731f0c4e387bd130625e44c285b30aae15c447c8945122a25d44bb82f7013217f42768ad5188a477c4ae4ad585162b525efcc5911f12f6e0058c889717425c4c24ae199de2c0a560c3c11605271e3db88378f7a1c6e41b8be3138e260c4c287c314d2004c4bd8945122a25cc4bb85f909b62b04477897f0ca63b54750871711ba235c38a871b14d630643fc4ac188262b024e3c013106e214c58284f31f6a271c59e8ae111ba4332570cae112b92cf63bb8f8e95c320fc47c897b128a245417b80bd037a2954560c6b112e1271e3488be283ff267c0ff8502906f1f0c4bc8ac1138e3ed400987bd0f86319414e898311f225ec4a2898512e625d44bb91c512e20f646c7887510f229ac41b4ac1938e3ed43de87c318ca0a740608be3130625144c2897512ee453c51ecadd11d620da4e3d07d0f86004c3de898512ea25e42ae85fd159223ac4748add152214bc1fd88ef128a45549388c7912d925564c289538bfa2b82461c6071a251f9e3f3800f0af522de1ac835302ae35d22bdc9c712a6266a2aed0d512b915064aa895885a7318c80a82d28a7b2e2c4f841d1937e271437189c0837735fc2838053932e0f644ed4013802606ac33d8af907f61f0c00981ab0cf61c0c38086e11bce0c6418682ef149a0a3480c8b0f00161edc3b287410d2e06f40c68053158202145dd4053a032014c04289850a420afc802866306ba311487c88e880a719f45258e7700a625e40dd89eb01e2319452b838723121e7a0ddc9730a824354688883d107e2a444758b3d1f7e3112029c3cf13e2274c4d587e70b820742009c01300121f0c4618053151a0c34144908303761a5434b8dc708320f0420b81d70af6006c33c803518da2b420ddc7c300261d046244053802628f420c8013147a0f044fc86790e821a5c0ec802f037a2b44370867d0f7a1edc1fd88c30f86014c3b382ef06320ac415a863302ee15740dd8be3130625cc59e89450a7a23722aec5e90aba04d407188b712e928f634a8c391605014e3e1801311aa230c2bd87650f6e1ef400489f90cf22c0c00d86e115a21c0c3a0807f1f8e1a5c0ec802f0c6602fc51e80d70eb6058c0298a6918ca25e431f8897112a2a445358c4513e247dc4d549c792a62f7a46ac3e5081a27e458148c38f861edc00992051a3e0fac27780270cf2232c04290e1130a1d042ab87650ae2149463286951a960fec39e82bb051231144758add12ea14bc29a84e111a922de4bb860709c214bc44088890b161e864c185b712e515764f889c712b626ac4dd87e7121e16dc71b8b308a7b20fc56e80bd11ee25847e48b30817b43546314013802600341478f1b240a1ef43e180bd0ebe230c02880570a7a2b44013867907de12342ae8bdb0e521cac20e8e6c8abb0a3c546830d0af60aec51e90f3070514f63e187bd001a02f4461828f0ebe13ec53480130f6e319402b84d71e3614f434a869b0e221cac0ec8825070e26143d089831c3a25ca29ec7c30f7a003405e88c3051e1d7c27d8a690bd2004c3db8c6500b6015c02884d71e3614f41fa8693147a05dc09a8371116e0af4186855c947b0c648e28d71249922de53485e918ca05dc09a82b10ece15ec73b81d70abb25cc4c289831c3a311229ec3fb0f861ef400680bd11860a3c3af84fb14d2004c3db8c6500b6015c02884d71e3600c4017841d0a7a0764546830d104a10cc15d83870cf20d7437089850f3e23ac4748add152214bc3c489b88a8325844af888312d914f63e187bd14d217a43db8c650d2e1d0433d8679079e10cc5f18767056204d40b189730c7e22dc44c40bd8f861edc009800d051e3c6c9028759017a00c4017853d01de1574047815b015e076434b869b0e221c7c3a0841d044619e455e8a57086625cc5f1876705de25144c2903911d620fc56e8c8f199a258229ec0bd005e00c43ac87b70f7a004c006828f1e36481456880270cf20fbc243841d11de1a6c0ec90f318821df205ec013001a0a3c78d920504960fd405e8ad1004e19e41f78fe9179600cc13943f58d2e48447b1424b8d2a1ca490d40bd801a01e401187590f6e1ef4009828f1e361a4c125830d0632076405e80331492017407a80f708ce1df437786d884971a4c03c80230eb21edc3de828f1e3648143b382bb1bd2049476b805d0496471473b80bd04c64252125c41d1e8600cc90c85a304e61df43778bca802700341478af709ee430c12583f5243600d44cc8e7f08262ca4524853d0dc21c0456886ef00f21edc00987650a820aec092805c80271f0c03c91ed10a60a3c3b382ef147a023c6928a570efa3e744a28985130625e44ae8973191e004c59e4a5786e20d4251ec4f700ba152c07b86348a7b1d3c3e18b1087eb13dc57b828f1e36481401780b104e6318429e855d158e2c447ae424b801a13dc34b869b0e221c9c395824b0162295c29e855d15a219e41fa83cf193d157614780ef1fed14f630d855d0a950fd633c841310a61ef41fa8a3d0ecd0fd6058828f0aae1d9429e83f5004605e40b080fb1fb5327e05884f721860a3c1c383a90756057c0ab876f13d6) (ReplayFast.packedGroup 6 0x2ac7b242d592c20b4c41f8c3c85433c0c29041d189de0fac2928d4b0cfd06de0078976822b2a4453984db1b021e0c2818233023212043f487d5003e201c42e88b1036e074403782a1022a290444541d1800600f433583dc836f29cc26d8503090222241ec83d10dda0454037803d0076222c35e858e822b29cc281848119aa28d43e340a389d62eec29183f30bdd01f63b886d480a7470c3bf804b062e0c3400987970e3606dc5f1807d00a625ea03ec6830be617f4432405380960c344a2879700960c340518be3062e1dfc38d81b70ada377c18c82ef00a607443c38bab06ba0cb4475883f12fe1c7c34b81bd00fa1574169407d8ada012c6ef83170f86004c16a828b000e01f427881150a4614846d58493082b00842f742d585161a5c630840d23260afc04282d512fd0cb63cf879b188a25fc1c3871105161de462d81ff929a0cb20e8c8dd11c22b7444d88f912ea14cc6008c5881472f8c0258317061a1dfc3cb871b036e377c18c82ef0f8613ac5b28b8d0826298c6e684cd0e8e1a640ae8fff158a18d493a80a2836f004c02583170855059e22a8904822b06dc5b540a3822a028c4ae411580a6004c3c1902b0dc223bc38f8b3d078e3b8a051c7970aba235c5488a6b159241643cb855d12ea25142ab882c80971f0c3db811512f2012c08f898480971edc4c287bd1306059c0e8841500a6028c009876710a6158400c89732056237446b88a310f229ac4bd897112fe0f645cc86530dc6017c33a86b10096064c48a8711057a3e4c0ff441589e62f7a025d07b0f3a0a241c3882517aa34a458c804a83ff0a3c7a041d18f6e1f0c08a8b8b12f1059e08a80a30f7a1edc3b380530f86004c1458fb518ca14a42b0816703a227440ff899e83a3074423e878311ba228c43c85390bf22c0420a824e8a7326744c589bf13822e641ec865300be19d40c982bc88fb27c42fc89c483a314f42fc81d0822b028c4b987c3022a25e20ffc7c300262724051876700a63ed40b389bd139a136c5d58acd03fd04563db898500a61ef44c1829d022a21d4539887914d6225c46e8199973e18f43c1878708fa08cc65a836c82cf23bc3bc8539218d045608a89750026014c3b387bd0146260c2b0914b0a16059c02f88e915221e1c1ae82bb051a0a3c8158f7111dd059e42985030a16136c02f879f070e059c6228289104a2f5469485ed16323d320b3cfb512ed04563de89830f6e26143e180530146059c4bc80c1103e237446b88e110f229ac44d8cc116822b2412a8973033218fc08a8b4a903f004c02980a302ce471481588ef07f625c44bd89731a260f6429fce6311010b56477871f0ef2313c59c8c4c82cf1f0c4bc80130f86014c3db87bd01460b544c1829d11f225ec4a2898512e614fc31f8167103e237447587830f0e32d43748efa8d233bd401a453f912a29ac44b8a9105121e1c564835d070e0ae45ea8d29104a061c02542d5858614a414e8979130a453c29f897715ba3ed484940a38f8625e43b385570f6e2e2c3de87b71306261402987b70f7a1d9c68b8557014625d455580190d220a74454863f0c7a22e44748a910f0e1e0c08b847d128a0b541938efa91730a74622853f15c122a60298013112e22545488a6b188a25ec1458bab0f0e25fc1ae8779129a2eda051c0a30d23004c555842a8b4f36544bb453f89c2260c47c8945147a2d42067cdc9243237f2029c7c3002616b43488a8d061a0a243db87bd00a6345c2ab80cf117214fc45484ed0ebe1ddc2d38449135a1c444c28557120126b634b869503aa2ce2480d03911d222ac4bf91651305169e83885a7104922a63de87c312ee25e43eec5b3130518ce4d789b90b6626b229fc691061a004c02980cf11722a342ab8d17051202e489582e90e520754614800c819f1a44051c2892105014e34887bd0f6e0a2454687c3002629a429f8565238a028c8418052814713e47f081d51911014e5348fb505120c3454680a3019e0ba4412805303ae055c1d640a3a38a2a342b28289061a3fb454988b280a72a342b29085238a29a47da8289061a16b4174882503ae07541c38bc3075a22cc2d285a30146017c3bb8449001a0f1c34a87110c6627444d489f12036014c8468ac88c6742747d988a922a914fe3e18691061a1ef45348fb50f6e0a2454685ad00263f6c8dd89c7120218cc29f86250fba0ba2480c7c30b5a1a44546830d05121ef45348fb51fb646ec4e380130b4a168c3bb921912020ba40ea8f4d0012284c012909092030a24186801300962dd40ea815b1a51012e459804b1e9918ce144830d0c662f0c694882503aa46640048900938f1f8c79685a50b5214fc25b89fa8d231f0c4e38a710d22155c7d68d0297bf23bc20c8b3c8d231ef4348898295df13e427d800d03923222348c7c312f2271c53886910ae246da348c9450f861ef44bc869115de3ed45344aef930616cc570cae112ed1a463e189c70f7a25e434883170f6e469c00c82d591f226144ba895d0bfa026457788eb107e2b7416a8c59037a0fec90b869895c313b456a49c78f6e1ef44c18be30b6625dc2d689c718722f8c2d98c4115c21d9c6ef831909da1484157875f0ef631841fd855d130a25d456485fd11d62b745ef894498c31a543a3844495c325dc27685210a3a318403e8ae098c313b43b3831905de004c005828d161e)) (q (ReplayFast.packedGroup 6 0x260c3b7895d04fe1da44c2855d0ed625fc058828312fa474c7f94283928a07c44c1876f12ba1da44c2816b05061c4443d8a16850705ac3b1894503e2260c3b7895d0ed205ac4628a1b050507c60b58945071225fc3b8877912ba07c44b8925b0c0a1c7c141caed017907c61c4897f03e225d41418d5912f90a0e354891522760e244bf87710ef215744ae89850dde0a0c552858512550e260b5838b164e0e221c5c6b50efe16040f889750eb216b43d085b312f2154c28e850912e20fb41f1846d0716298c5c68dd70a7114263bf85ad0f4216cc4bc925b105207c44ba8af70a12186c01a8e7d0cc31acc48a450983e225d42a9875919c21bec2a580a7207a3b2c359814f122a3adc5df438997561e1c3c1897b0dc20e244c2877512ba403c5528915098e25143ba895d04fe02c40f8897506ce0a0c41b897c87131b9437086b50efe160405881f112ea25143ac87970efa0c9c1c48971157a25cc33c83cf0506231c2978a730be617e42848979023220d477d8f0f12f9182e4be85f78d522452053caf70eb22e442a580a701562dd47b843898dc205ac92d8679079e1b9437380b103e225d44a287590ec6231c46288cf14e629ac50d889b0a0625cc68f838912f2154c29785f30c12182c2a5808f0bee1e741c98a0b0f9a042c1b58027240a24aa2fbc7110f32361c34b452f918a29ac46388890d710e262fc8c19060728d46e740b183e225d40b58945060625743ba87790ede1dec4c2897f130625dc26d8973071225c405885530ec625e446388c5119e17e42d98a9114d6226c5fc8787146a306429740b182d60c0c4ae876f0ef625dc3ba81f1130a1de44bf8983071225c492d897515ee1d64058854b0be61acc48a8e7d006a04dc30d89790b661d8c46388c5119e2a44535889b17f21e1c51a852f8dce373a058c30312ba1dec4bb81f1071225c492d84db12e625d457b853917221ab4359897b122a39f401a80ab016200647b881c9034a1a5c3a2867a8713136c4b9897516720e244be886514c6262429c430383e225d42978985001e25dc26d8973060625c459c8367071725f41c4c7590d423b144bd43678e4e2b1a181c52f130a1dc44bf87691306003c4bb816b128a0c0c1c583890f7625e42d98763118e233c548889b17f20d9c53386e70dca373c3e685f71f350c0e302830324b518160b58a7e860714bc4c2872702d60c0c4a2452f83e225d40b589450eb21e5c6028283118a29ac50d8bd1154e02f464787110be606f4047854b0a5e25c434b925a8a5f2ce456389770eee3fca141c16b0ec507c60b58945050625dc007877b130a25740f88a7d0a5729ac50d8aa70a56323a0f8c945050625dc3bd895d04fe003c2ae877712fe26140b58c7712fa1d8c4628a6b14362f4438881f0850729dc0b5894509c20a0c4c287750ee225744bf827f11163284439866112fa1c9c34a83fb0ec61d5c462809b14362b6c3e581f10a5e18147cd428389c229dc444816b128a181c5b283270ef225fc5b588eb1b262f346dc8a99146a1c4438a87f90506222c65086610d2a1f3c1fd809b0ead0a0e14082830f9e2e2e2278c6a96d705ac3fb4b658c0e05ac43d8c4494ef05ac53b4b5b80123de256fc18703b127d6356897082d727d40b5898293eb251417c89f51e3a1d6c3b68adf12e21ab45ad4adf92ee2dac4c2894505f227d478e816b13061dbc2ae876f12ba09fc3b5897f16ca1d6470389751dda25cc26d87fd18f223ac2f985f91fe620d44bc45ed89b63a4a0b5cb6b130a251417c89f51e3a0bbc3ad87590bda314c4bd86ad12e209ac4ba8adf02d609fc16282c712ba1dec4bb8d9314be365256fc9850ea2194c4bf87770ef223bc4bb855d07f6206e3038adf1b2505ae3ac826b12ea0bbc00a9259130a25140b5877b12ee1384703881b059222146ca416b8eb209ac4ba8e7d0eb6314c4bd877f130a25144ae855d1c0e25dc3bb897f0dc62e2c4b9816b09b215cc61984d3203a31e420885f3006a05bc3274b8b9dde37ca5b5c94505f227d478e82ef0eb61d6400787690eea1dc44bb898312ba25fc13f8b650bda314c4bd86ad0dc625c413587270e9a25d434a84e1081a3a4c00685ad1dfa1e825b2c75b0ca62d6e629897a967b06dc4c243b38f9633241d985069673138426d89750aaa25ca3d7c3a3074a1ebc01a4b19862a06c46298de70cfa0a3c1f2800c9603005465180ad16b6054c7444ae18b661d4454888890f062a4e35e8588947b2b2c84182910e8228f2520ceef228928f63ae875b16ee24ac3f2829312ba09d433d8679035e0f3c1e083eb07863b1c4ff897323ba25fc4be89770e26196426d8c81233e17e43d087bf12f128d63cd82550f3d27c64ad8db91295271e55583f11bbe111c3268ba70a4d14465e285111e25042608481770269270624a851c935b00cc1d7499d8a3a148424a89f2931722245358d6a920332241e4869a91731724372878288f711ec28148b1846a07e2454c4ed0ebd228e6608b8f0c7d20de32c8d66903f36543038c928e3702040b880d88ddb29b48f4442189c6108233ac317009519ae291849317750d5e2ad84130a9d0d461ab875b06a117b64be86a10d4e25ec30689708b1f26ac2e089f08a8f02ac0538b75001914e62a3815d243514ce6e9879a88fb0d746c043d980960c3441b432d802e111a135c26b158e) (q (ReplayFast.packedGroup 6 0x3f60fe81fb17b609c40dc405d928a155c00785691256261447c897912ea02645a08b5f1c7d00ae0f6871106361d9c18882ef14e246d427687bd13061ca47b2802b08da017434d83d31911017600784ed037a01742f9815903de03f42d6851d1f321dec2ae8bbd130a30d42a084a683df235c535879b121e26ec296895a81fb1e0c4bf853d1d4225ea02ec1c9037a003c02e85ad01fa07bc3bd8ac920fd07be27684fb0b563fbc7bc40fd81fe1674530405d89da14843f98cf0805707b43b38747005607bc349844480570c6c0f687bd001e1d9c3e18747154613b46bd87491eca1ca418891b513061c441778a710d360e0401585750eb61654006894101fa0b542d6851b20fe017446e808f107e48544c2459589da001c7bc904307da10d44588eef1616009a2bac4ed0ebe13ec0068f79086a3cca015c77b00550e0618d81ed0f7a003c3b3874715461d247b28311236a260c38882ef14e213b42f9815f02b20b542d68595070239a45be43818aba324c83f42d5801e13b428e85211f3210d402f877b03f2064c81d8bbd11d620cc8b341ed86361d9c18882ef14e246d427683811ba215d401a86250d2e1a540de81c903da103400680fd05aa173c30b8cf085ab003400787bd13062504218874f0dc2350c84f8c231c261574564904521fe129c16a896e9593157462488dc9283003407e84ed001e147429188cb207a013c0bc875f0ef616541d481608aeb104434c81ef0acb13342224381863611b46e8838088db1d9c1888a71236a003c03386110b9e33f21c0c31b0ece0c443de8a71236a260c17784ed0d2e1a540e481ed070200c420e83d39fd22d6a1c0c00f09da00d47d089892432105c0068bcb23e21b846dd8feb0a4616b402f907f1cb2235c4a083d308da24c218dd1dd0aca2b2c00789eb23ba0e0418d86750f7a483c564431b863615d2564d1230aba25e48ab88e9159225d2530caef006213ec5dc8e548acb0e048ee800f13d61ef438887c30cea1cac7b28a6115ca13cc2b280ab1b3d2b96891907b11d22a448aa8db694c30c6c00781cf16421f8c67089ff17862982312cd7b158d0e068ee8dbf09e60e045728d0d1f0e18947b24ae595ca1ef43e1897b1306455446e887912f224ac4b985c123550e0600789eb23ba2b946df84f319b215745de87bd037a1f0c4c1915511ba20fc4a283811255336618887e316c62db400c8b1399b22c4c11e81b89b7f1ef4572800f13d61f0c4bd898322aa235c4bf865312e618564ba84d905bd13ee27d8009006218526dbd271135225b48a1893e95cb19d48ee428f851a0a3a4fec31713f90df60978241056e0df2131c359210e088a0eec26303b9047e08f8c3d0eba0c4c5728afb00352b962b284eb09ee0c4c572411f8f861edc275808b187a13cc3ae875909ae25e44b987bd130a260c08f87bd125629a44bb8a750f7a17a4534887514e621e442b889711ba16242c5863f20fe3ebc3c3844901c6058c370835d1bda04d41ac8ea503122932590c75d21050bf647c892b05fa245253acb2112e51ce64b988f9125629d44bb47378e6e1ce401a4b499fa2106c5a44be789ea002c0048b630ac2102c18885490a9a05745f34db5a37a0c5c31b4db180be405a6d5d1ad12552f7e90791bd062e2f7a52ac1c914a90a3e144828f1ee22c0a6ccc983237225ca6c7c44d1e11361e81889aa9b07017400643d387a624da057c0af00192cde4af899b12923f2c59b4d7b8ac2104c68684bf14ed35de1f5867e86c31dac1b04d71862a44026b5cc5b187922be03f88ae9ad31dac3af4d67801647326b0c3e9004d1e460d88aa5140e1e448804d478ed63d6a694c23d04e5348603f830b057501e603c800c8e1b1c34656461f88623ea230ec61d0c3d15d62ba87669a33023c40f4d1195a60ae230fc61f006933c628e883b0b4533be25d815d0069206e0e78309103533861878f7285331de47348b9319320a641f5800c99bf475464c4cbba4221a6c6448fe921d932d60058007232619ea391c7230e4a00d2653cc3d0ebd32960a8814f05d932166428782935b00c44d64c9f85160d62649c8dd11ae20fc53587a51125318e3ac86d709721b7261dc7331875318627a84f318831b5c36f848b08cd30f627b84f5001930e63bc83991af530a604081330a41300620d89891e452fde018803307592f7e5b1801896432c8447c4bd586b20d4c0ab83ae943f25d44958945143e23e25dbc27716352e662fc8b729723049c013407b80f60032262c27709892e3e70d8e0a96d70a241868d8b005e056c0ed8d2896cb1de410f9134967316cc6428bf895db2f5c76086d889e313c42778ab9001922c60d088b1209d2a8e20683e3087d29fe20c85490c3229de2a685390a9125ae0a7864e925319ec33c81b31545219604285e30a41217e01a81d9215920de4c4921a905307240c8481b9d063d622bfc5510a96104c2bf474589c2206a35cc9ef1216270c4ab896b136e181c2708bf7154d181646388c5152229ac3c18ef1137116163bb80f30b5114ae5428c9a8a13073c64d446d924e24a45de852b0ff50e2e3bc8c4c871321ec553428392c209fc4a541f18616217a0b5c7590a3a14841f68085004d02c60b58945016207c44bb800f0eee1dec4c2897f12ba157413f8c7712fa181405e81bd05062a0483d428382d621ea0f8c94503e2) (ReplayFast.packedGroup 6 0x2d9272ac6d70dba12e42334e51987e392e7de8352941b09dc6464097812e024c5064dfb9bf6140a71bce370d2d32463ba8033005e18c464847af8f5e3d6229fc53f1a2538de2b68ec507e2396c07a4e2b8cfa061c64c4e219bc222a270dcc3d0d2a1a5c20d90a89c2f2b6c6ca47dd8fba25da70ac4ed0ef62e6a709c4ed0a79071601981c51fad1a161b486851a692a7e3f98a9e84c71dd41314c4b83a206cc625852305762cf61f58dca83a30af40e882c095ab17d42fe8b3c8e8f01c400091e4837f298c209844505ba1d1c34c40bda3ba15b405e8a8d128902f68ee897d001e13b41618e1311d620fc8e391a7161624540df80bd15aa2572709c00f130a47742768a99188a1e7c3bb91ff070e444422e86f30baa16a4862913e91533ed43bd88a89c232924753874e9c13326433e8679030e35de3a0869683a307446e546618cc20de65e283791aed198661c8661140e02141bd85250cee0fac62a46618cf2198404283f30e1a009a330cc390a4214941f983f107d6445469e89711b9636b415f8765036219844c04d778bce2f1450381b31c120afc6bb8dca9c132f140d985e7140e146c33f4c0f8bea303c6c84e058b6643a2701c77506b537fe3bd835a9bfb3b2c8c783f70a45375e09783509ba716f43f64dcd80b61d7a6e4c267203d325664a8cba9b8f1ab44964d45852214f43bc8da501ea37b410f8b3f1f7a00d47d18b3298f716cc2708b390d823a4a1c0c31507012aee30d8c7a865f0c2c6a240679576483c033413b80ee037208bc5f50b66231c46288cf15222b6c44d8787046622242708531022e18fc445858b0276010c3f4832f1f09307e2de8c1e9b831c9c5114dbf839e1a626ddc72915f929b63b18a6d1b712b167b28ac50d3136de07d83509b371d6c6cd4a2d8b6e0452140c281145936ae1878d7a906f280c2a68549015620da501ca031879151e20c841b0a8d367e7b2874e9af702b44ff8f2d08321f926a9c60f1c55353e6a78155023d353e83981550011348674182e49403157c500466f85ea09dc0a445018cde140266acb4b0a0633546a7404b861a012a05cc15b0171343646d8ba29a0f15c471d4cf1830e06d2575c4f30c4922965f588eb15ba229429a8aeb156d33662d98b7a99972e742914b7b8bea2dec6d140878aae1ef49078a710372021a65bc1cf020a0bb262acdcb057d30e662a81ab01e90d5e30d80ab06ad2df62e5806980d22c725afc763118e2a442e4910d10ed2c06301813d0c7d045653981151afd2bee187856316012bce2aa8ec4958302bc53fc0ef1b05295e2b585211bfe01da508c55f194510a6214850280c732dc03149078a52241a46ac00b11a927f639292608ec31d8406540bd858602f239cc00b158113d63de898084b713d45af41df84b6077a37cc29315f5167607d8b7c8aeb30f481f454f9fc2400a29dc4ed0ae913e614689fc89ef0a24690438b8e3e0e2a263c4f514fd0f661458a56874719d41ec437f89f228420f8c2911871041e14481f080fb1cc403e41059efa1f9207ac4ef1a0d003607a800c81df03bc00640fb81f60032059c0b3001901ce039800c80ef01dc006405980b20032027c04f0019016e02d800c80ab0154006405180a20032026c04d0019015e02b800c806f00dc00640098012041205dc0090175001e0038106823f001c08240b7800e02da05cc007017102fe00380be8213131c48a408b8f4225da03ac289011607c40568e5f074a0e8c79e8c5d1eaa379c0ed80750019022e61e8de70115023620785630a9d022e61e875d0a760ba40c682e71fa2022c08483a509ee0e740e381d509d6135c08f808d0b3a05d41bf80d701b6158c00d459d89ee13d48c984eb0b3a292a1bfc97f13020bf44be87630cb20b7c46241098df2318a045c75d0a760b9c1d284f7001e0e741748c3d044a31747e884f5232613ac1bf82b914961674207854f0ac6022c08487b50bd10dfe3ae853b05d20b9c1ce84f709ea464c09782bd0f6a0dfa08fcb63023d14ee61e84f70eba1d6400780b50a760e74730818d1dd22ffa29dc53b187a13ac0568e6f015a13ac47c892b0602003c3da87388a7714ec3b3898093a302042f18af2938b27144e885f51371325e2968934992737845c94c4991f211544ba4c2389e246a25dcc05f1afd1f862db87e0973325dc26d8972959b2b3453a4b5f98ba152214ac295226600325add0630f112d0670280ba962702042b880d8920f241c8308531163e026447d4b0b91f2245417b894495df140c4b94ae98c0e25d2572ce0b12e52b266c9897494c336544ba458f8b1e274a523c777192e2db400640f781ee0032520cde700f20aea4f5c4ed0eee11941f58a40928313645748762921f1364554487789b221da458c3e524691d2601a87331ced16762ad8a4683a723140e98a6b1469045e08b811d0c7d16561458b928aeb02042ec85208a83020c809453d8ef22e6a296c5b3173113ee5af8a2e894f27ac3bd8c012042106453b446d82be26621e9c4ed1dde14742908f9907da27ca1c0c0831aa50b564e58ccb13a503f602e871312f9017633a831b236a00ac2b680190aae01743b280fc83df3d9434c41ed86222c4a02ec02b063646d40de81cf1256003c3de85570ad2260c0dc805d128a26144bf88f912f225d42fe80990a5a38fc3f5883f11d62f320dccdab1289)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8863778cc703cb1c7c5eb86d9090e3b044774147a3d6051c38686f70cf21dac8e48e7b090e3fec5e29114828f051c883419f87c6148a08dc6a113b9044e0c4867a81db085c1ac40cb9dde3a52030c0270bbe2ad2024c40101320bcc50d8adb1c7e2cc41fe912d0bf617fa01fc741078219e2014cad10e0a41ba00ecb95130a2a4401f81e1003a389c014403f80c22a441b1878710620a748f98c67002200fc065401d80c22a441b1820b0f0e16b472986e1003a212c418827903c200a42e3811303ca16f419a904105de0c047ec8977070e05fc47c897312f215ac5458975044208b44bd40299522394c1b1878709060074118884b04f21f542368819111601241c8811b00520004428404995220d8c3c3801d109643ec56c817f0b0e00a600e8a911ca608c41b1878709061fc441587ed10461f5440c884b04f2067c59d9065009203b40148143045108b62508a9a844308c44258a91167619b4832888b1056139427187d28197079413c801d15220d8c3c38e53090611b444582310c7620c415384ff0236173201fc01d1522394c11883630f0e120c425883104f222f43b082ff15b20a9c0f28dc5019613fc01f411b803a2a44729823106c61e1c24189bd1ba5022e06b80db0ae6006a01fc5870b990076418827906c60aac5d7884b1522394c3c3848302360074332803f01161f546e28819100e0184180888b0d7e0ccc19c814300761d1c07640cb9522394c105884b04f2222c06586bf21f5022e418827906c60aac54887870236394c5d78b950416212c1168cf90672050c01d82210b6e27940768817108e022c4f7838d0491022e418827906c60aac54887870236212c729822d067200ec67c8143044216dc076881513ca1b9c01f86e1175e2e5414e82f518ce0c1c47c84fd0efe20044c2808b12fe2afc2848cf712ea33444be48018b8213f41c385ad0efe274c53489cd218a142467b87e520aa3b9c668905a860f0bd44a24221906209e41b182ab10962a44729822d0672038c00e86e100be2ebc177829d00c20bd41808c67128a25cc110867b0cf206941f587e51b06029447c424981960c1a030c20b130100fe00e883104f20d8c1558a910f0e046c7298baf0416212c19384d709fe00fc03082270dce08b467c83390286161c0768817100a01c418082f313ce269c4e1895713d6291a030c03f09fe046c24187d5100e092200ec83104f20d8c1558a910f0e046c5d7820b003a13fc01f8061049301c4180898080c32a441b187871ca6120c5ca884b04f2200440388130faa34b41168cf913ba0ce41c8858701d90076418827906c60aac54887870236394c2418baf0416222c00e830100c227646aa9126803b09e44458a911ca6428435a883106c60aac3c3811b09062ebc5ca820b10960a7412489d913ba3714814822d19f2319c284833913aa00ec32e865b0fa21f4c40c8807105600743a3cd8100e1092654883630f0e046c7298483109609e46968d2b0faa1fc440c880710561d1c83285b7049108863ae80f5034a08847db42499522389c1b187871ca6212c13c84ff00ca222c076814318f900761c78391003a092263ed0fb15b231f400e49bd95220d8c3c385bd1ca6120c4258279137a32a2114c22921f532a6236888a993b13844ba4b958f7611d24fec7710e421b5a4dec587195205fc8204475801e2a441b1877f08ea26f43ee878688eb2a441b18a6712f1082e3db820a88db08c47b084748417082c4c242fd931211b2110c201031a2e54199420b8f8625e45488e530dc2082c64e820b15220d8c3c385ad14ce301c4188279175e0aac02f822112ee0bbc5478aab053a13b46b6852107d615c417e81b912ea25c43f28a3d0bfa25f420088a48443082c603836304f2199454887871ca6120c6108a671096371467c838d12ee25fc66383eb09da291c4a2420b92f62a441b18a6712ee2a4472990a106c61e1c2d686e1180e20c413c832709da43143bb820b0556017c2928bbb0a4215b41fb82f113fa40b401180251d2a3b2448984bf1c5a08848b1420b8eee2a4472986e106c61e1c2d690c5180e13b469686b509063084533884b04f2065c33687f10faa20ac40c906501c616942f98ce5128a2db401b80ed00520e4410590fa99cb0e3463c90fb009208a463ec02901d9301e548877f053a0c9c3e18d9890b31d9c29082ef180d128602f8ce488eb19b467443b987721624689847518fa12841ee8859080d34963bd8eef21ca34e46928a4e9d6744fc1ac4e6b879e39aa750ca4b0e8219f41e0869484733bbc2ec82389d3737841ac454f9fc21dec2a78cb30b513a665c68a6302ba02da74ac9130c621682724cc3906f23922748c657050a1fea2c2cfe1026604bc2c284651b0533b684a8ced05cd2c5e3bd85cf01fe185c58b4e8f80163952746c241025e009a745c5771d012ba63cd8ae912ed36be6d780331b653a2633d86790ef222741f783e51ca93a065a783cf0c7a46bc6894e7f879e2bba53fcead14fd39ee3b591eb0dee472433c8db307de0f940198daf1ca939d61fd84429ce313ac3124e6f851247bc6e54aed84e600945764e6d8352009a731c3eb1925397e27785210a3a020437e8f0a9cb7020c6254e598ece004c18e4dfd89d6155c791854d02ba37f2728c7790a7a0a444a680f5043e39546318e5094530a2c0ff821f1452) (ReplayFast.packedGroup 6 0x5e21eac88115ba29cc4758b4f0a0a0f54299481991d620644764c5581f60d52625c8e9111223ac43c85b90a0a043c2c5431ba3ba142418d4bdb8fbe1fa224ec49d0fea444a01fd083159627fc01f87e48c4b13cc312800481ab15b406a48e784ba239a5ebc7751cd12f4e3ba802f0742170a5d6c3c30cf10a361468e1e972b1c0c8e84b8d9cd2337a5b7c1251a9d01b6032806d14412dae8ee84ed0eee2dda5aac5e70e0d22be2f28bc50bae1dbc7868eff14f1159618780a505d10e0600a8315115e0e02265c4110ac904ee00a830f0996009c73c83e316aa071c052813a96ab07ec11e81fc89970fb4265844690ef16b443b4b3b8ef20a444a684eb19d5206643c8add10312c8677d878695b3376c56c8bba83db0c4459087e316da07b2116c4eb0aae376c46585ee802708b44f28ceb002619ec44e82210efa2cec54181d51802153c7de8d9a9677004c33d889d036a090411e8b3b073636da59dc24b0a9e2f2a59ac89d1d3d2cc645d8de0965700cc017863086f704c41bd82ba81b305bc75480d895072a0c33d42f785ee28ba58bcac7171a298c3948538840708141018d8e962b15b43ac8ec495eb17cc2d18c648b4f026456e85a695b32eb45ce429390c21fe205cc29301712afe5d18b6b1d752a6e1f88d411d89281e5b78b9c90d70a2c10f8d08863315c418c8a4688a721ac22943f987f21fa206ac3f1155633fc6a0852709e203522ffcd570c6911b631a8b54830b06142368a070bfd2a2e07a85248a23144407a4a8180661cb49044415804a1052197c289065d29fe5d18520948f020c5238e5a94f7020c5bb830b148f3afc07a4a4199121d045c34a038e661b7a4dfc033005e42ba0f6c1ed1e4200620b3c9bf02ce25424f7c78f0bfd27ae04183151dd637ca155c75d055521ae4358a0a93cb03d427581d51201278620c8c8683a3020c18a81b103a127564ea80f4819b0fcc066448f92e224ac48a86ab002625f206ac0d5002d07d61f88497091e07d452e49d583922f6a4e1c74119690b763f282dd1b05244e010818f047a2932472c4eb01060c2c2ac8c4a8b3b352c29245859e2a03d21bec37d0cfd153e57b8f65033600d2245c08102690f360ae8b14865715bc29342cd89e239ca089c2910b0a00d207ec1b106124042066c7030d0102ee6f49086805713b43bd90c70b3a122c00580ff09da1dec01585d712260b342a7845913aa3c34195402b8b3a122c005811301fe00bc276877b138600ac2f98ebd017603344748a9122a2153c28e40cd801e26144bf8a990f3603f406640bb8ef6122c005859d01fe00bc015800f1386278475e85f3130a044c01884ed0ada15c44c180bb122616b428a902b079a235c2118a6b00ba1e6c066c1d9150102ee2ce848b006213b42c9883b0a4a27540108e3a80571dec01780ff0b3a270c4f0800f130a2c5c089848b001600c427682cd0b56294c2d685d910762e6c05d8983214240ac46b802b0ae205e40b0838715ce2cd4472402ba056235c5358847001e261454c802b160502ee05d80cd1a2d278627690c914a63c8a4e1c00f162e1f122cec48b09da1dec6cb846512263bbc10b9027048a355a2c2c39b0b85034e593902a819b034c0668522891713b43bd9020822703fc01884ed0ef6270c4f08de11a7237fc77790f7122605742c284690b3a122c08945858ef603fc1aa8d3908ba42942c2802693c31dec4f086ef10fe363410b8eee93c30fac00589c301fe00bc3bd85c3051642d487b89d5801600bc276877b1dde088c48985251aae11647868e8693871dec07f815f21ee270c85a877b01fe057c87b815b09da40241f586ef1bc20a8c6c149c381fe057c166877b21ee146c85a49bd8eb61d6453f498d8dce1b943f44933939e26dc7dc85f5001e270a494c1ab0cf924868a4854a9033226c74044e792ee2d4456e897d12f2206427348bd8b6625f440c892a9147138404c8d9115ba139a179c2f304ee23ac47488ed107e2a4444d80951c0a1e1c6e783931836070c61a481984ee138464684550faa22043288a91111217323eac4e11c0e222c3fe83951102225c47484550fa91f463e8881889cf223446e88eb0b16162455384e6912324c44998e2f125921461218de2817b02f4423c97915aa25d2351c9cb0d46263224cc3ed0931208e36e87410dbd206e5688928868348fc1a048179242276435289e0900f1de46f684891d1d02e617480b905c905ae2ef856702d520162ef86fa895735ac2ca433b9a9e1532022cf31004d0106425827f142e2a9c1c68c8f1aba05242558809005a0114020882b11162f4c19d822b19b92006595891a8fab28d45cf88a28fa70a0c0a447619ac63bea0cfcdcb0eba15bc041819e8c33186430d80348e8f372c52046f99eca3d2237bc413140620d235fc4130ac620da336c30f0df117fe52e81af178917362d98bf90f0e16242c5823308f204446e240dd810639041248015062a05bc6e5828911220372165cadb1972026c535890f0f3e28d41658a7a8b7b0a2440d4587843e085c07d80f108b6009a27fc02f0062392c5ea44e38cfa0f0452544a18b9231c2236c55507e213c446543fd996a30f21b1c3790a4a0fcc1f58d3d18a90ce62788ce6860f003401342ff95ea140a124c2490557395c0d180f48493020c72b81ad1e8908c61f1851c845b38dc114c7411579)) (q (ReplayFast.packedGroup 6 0x251456a8719146a1e6c60c87f5184625ec0b28a911842383c8934165813220f44408e3f0d1e31620a1c985053a0c9c0ca820b1e3e23a4622404992fa007c4b987c3053a25c402485710aae0064423897508021edc4c2814312ee05944ae8195041622044748535188a1e7c81c8a99011e0c441c3871101a2390c17387e508ca26520b2c7b70f86050c4bb898512e225f400f89730092155c4ba8401108e15c447c8165225a2514709829112fe229418891d882cb23e44be829d110e2b7442188eb0e322fac3cd897f1c2625140dc8277029230348fa868d141e13945d941438f6e26143e1801f12e601242ab8975108e15c447c897112fa25e414e84e11b46336445e8ae319a2220456e8165041623ac51a83968093476c4b8801f12e625f43e18979053a1edc8da89851e3e23e40dc894504ee050c4bb84ed02ce16b42e285c715b2211c4ba8401009244b46068b59105e2b740e1839510b223ac1b487191449059e00f89730f6e050c4bb84ed1e3e25f48bd8167047214720b3c01f12e613b44a282770f8625e44b891b511f225f44c2829d03720fac0b3884712ea17c42008049181a324c5ac88d7112a070c4bf83950f0e0edc6e74167a36a08e456c4143803e25cc3e187b71e3e25144be8985236a23e44b88979053a16cc2fc88bd0be20bcc4ba8a9900ce13ac7318b44827b1de410f8be9187e3a3a087c77921d503ae00f897281d305bc05480de803f1f0c00f406582ce26c2031c1691255007e3db801e80af0a443cf879b070e1c447588c5b0dde331c5c987790dae281402d821d00ae3a1200fc01f130a13f4031897723ba3ed41d1895d032a28f418d406392f226142e084db0bf2018c193806514d6215c3cf879b146a305c2c4858b094a03a41988a0b0ff61b041df8e9d0cba1f2a032c01f12f2170443a88d70f0e41fc1ae828900c9018e4bc89850bf2136c00f82c30b82257401b829110ea235c3c3835d00c624ac032c30d1475018e4bc85c1130a235c3c184fd0f0e08cc44a88750bf2136c00f8f8114ea30841898bf112e20f5c08a863f11d204f4410403794d6215c3cf879b146a16242c58143094a0e5a00fc4fd12f2007c4bb8fb512ba47744c285c1074606542f8907f20c6301442388dd11ae38e49078833109206e4031892a803f25e42e08985006e23a454887830bf2136c444858908f21e1c119858b022223b444d825f0cca01941da801f10ba0f742168e6480cb00dc475887912f2136c7e0403792f226142fc84db04be170417b80370a060f3c6638a98806f25e4032825f05ee26142fc84db09fa17043cd87110d2a1a5c1fd84e3030e0bfc4c285f9146a1e6c3cf84db0b822fe459c888311ba235c25288570b16050c5058815006e2a9c282803b8076043c07540378e221a0c4c285f909b613f44a3894b1222140c74e803707a20e8c36087cb1a5e249a17bc9850bf2136c2e0887510f2215c46e87830f0e08cc2c581110b1211e43cf879b146a050c2528a2484bf25e44c284fd00ca0c0c4bb8fb50aba097c3cf884720f6170417b88d710922374419895d23ba25141d19063032a24ac031920f23590c0e12f89850b82136c2fc897b12e228c443a8a7310f2215c44b88dd0b1618fc3c18787027208cc181425f8b8223a454882f704be25da17bc4fd0f0e47747da83a320c5097e2e0898511d22a4481586b50f0e1e0c119888911d621e426d85f90b12162c23c81111b8a28c44b8406587aa0bdc4bc825f00ca261427e91dd12ee17e42e084e70c4a24ac2998d85188a1e6c3cf8a9905161c441c38cc70dde32b45e7843b043a09ca299c4fd130a47744bb85f90ece14cc40c89748a6731143cf8a9923fe0a2c1c38cc7093e1de45c983e50562016c1aa44e7930a13f48ee89770bf217042bb91c50be225d440c853285ef25e412f8065130a13f48ee89770bf217041ea866505ee214c2f884e70a672a643778e8889cf17e426d88e9152222244a2897d125628342e642f7928a0f545b1825f063a25e40328625130a13f48ee89770bf2139c4ae8c450aba25f413f88eb11f2245441f82f689cf17e42e083270516139c4748a910f063604475887909b6312c28184811df5139e54c91ff187a2e4a1eac97b00ca25f412f919a80cb097c4bc898509fa170403283a307aa211c4ba85f109b237dc7da8e1d110225dc3cd8bfd11850f562098ac71606270c34d406592f22614032841315d62b1c47789770e2242842964065884e25e44238683130a13f42e083a312ea25ec2f884d91f6a25dc1ea88c307f623bc850902b167224ac5c788dd00ca34c463a425f84be15848d8853284bf1adc4bc84fd04be3ed44bb856109ce25ec4be8651241e136c2e088f9176e251235bc4fd04be3ed44bb84db0ac2139c4bc85c10d7e35645668ea484bf15844bc898509fa257460388e90d6e097c2fc897715d6477235bc9790ac226146be88dd10f213f460388e9112e220414e85c1108e2a9c86991791d16252a2b0c4fd0ac247741d1892a8ac324ac4bc898512ee17e48d885c114e2158447c8945114625d2273d1b10c4a25e44c284fd0b8223e44a2892b074647745ef857b108e139c4ba46258cca25e44c284fd0b8214cc312897709b617e447c8a75128a01ac43a887904ee2e3c535885711ba2c6c3cd86b70b9914ce14e89790b82211c50f41798252) (ReplayFast.packedGroup 6 0xda1fbcbf912f106fe27b8d01052213ac2ab82d9022606fc7b287291b361a4c53b42d989ee2a3c1cd839905b217fc01a41bf922213dc68081ed002e155c54781bf0a9e1a5c0ea80fb0d6e0fdc012868e8d6f13dc6ed822d082a1a3e61f82288d1b227486e83508cff13dc3708d452141197e2d7897889ef1ef407589828973207c4ba444f8a3a341c292444b889e112c5104231978a08c2251cc090dba1b5c5ea84b91c95091e138824686c714941b183f30cee4452083cd3f04fa128a020c30b051234f427b8d1080032ac413f804100022022056c55505ad02360838fd1015a18ac046464b81063f9a312c78f0c4918de3ca8625976a085c5e2460d918e23145488a6b0fd61e6a302c73308361a52128c251072d17fe20d81ee8bf708141fc45e78bce22ba2f8cbe9214a05642e6c125023d172e6ae8f008b8f05645e945c58e4e3ce22e0c2890b2a30f40ea821f1876392a0b4c169142116d66f483f30cfe06ac15b8a8a8b3b27945cd45878ad60c2c52343bf857e0aec14681b101ea41a2118c0f504620efa2bbc0f504620e8a2bac26f0dc21586325874e8a6b0a44725853396de0d6a251c4e5111511de8878e5488a309dc6ae424d9aa61f7c505879b0f3a09341fc4307843a085c2c3803508ae393418343f98d8e1b2432f847709460fe422844f1895a36cc33c44e7803a3f92221c0f5153a0e8a1c0c2891eb210047ab429f8ade0e044f5420990f21ff414f8b4a82ff05fc10443dd862a18321eccb6f06a5078e04e82cf0296336a0c0c763118a2aa45af8a24818f09dc3b188c5143629ac6ae88c710622a4444586851c4e0b4416780c711fe2d7c3ab8cf519b5031e3b188cf1022231c418827700d6131458e80c703c6060217dc29722710b3661e855080c72af43778062845312941a840cb91ba235c41f8a6b0f3e224a031c3d9157a08a456883dd1d8a15b41f889f90e02347c55c856f1f222bcc85a867d0dc21d7c73e84f104ea041422183fb0822103450c8b4100f603bc6f080cb059a16b409680630e4e18bc35c81611d5e1d8c1c3860480c7064c34b81bd00c60e1c7f182fb1239018e0b085f31fc62514273901500c6260a273c2d11082221429a897487b32af41148ad107b20f74762856d07e227e43808d1f157215bc85a86e10eb6129473e844309ce13c4206807b01de2b041668d83177a16b42ec808f0efa1c9c34b8945037a3f8c16882fb907a210c54888d116b60bea278c22907e219f455e86950d361d0c61844e78eb61dec216926d00f600346c1815b06a1110e7b28e76885b486423543d9825e352c166422987e219f41ec818704510fd62f98c650ef63bbc51943d987b20f74762856d0ade0fc464c8e6f157a2b4404285251a960c8c15d43d9957a2b441ee83f107ea0f642218727161a326434a8afd006a02142068ac087eb0a2462843d9957a1bbc568870107ba0fc485a842d0ebe110c64c808521c214943be8127094a0f6416c839b07e91296524822288872af40ea8d7687bb13c41f890b50cfa0f74678822984521a5a216cd2107e242d433e8abd039e075467880f516ee3b142b78017085a02145d18839004d10b62ce8dac88030b8c74143dd87e224a407a43d7834a3a8a1eac71f0e9d0f460ae896a877f03d428e852107da01ec01343a381ea29fa134c01503f209a40e4803500ee03621cac779005636346f0913f1bfe352488d4117918e222454885b317f22a4c08b4339951e13ac2ab8b45174e148a18ec01715562c542b683f11536110c18e84eb08163e3a0ccc89911ba23ac0cc42fb93da256417d890c865b1d4454888891c490c6e1f98e488627136c5d2878a86070bbc78e8637043506062e585c9106229cc28382a9054e14040c083691af21fb217bc55b05ed0bfe110871f1c210bde2098b47098e30f4059854c85e706d452e429987e2159c269825f088e06bc00b425f87e2159c26985df06720cb211cc07f1499082e22585b50b11070e57d81698cda30f20b2c8cf113623145358b0082272a7c29081690a4503560d78a5c812b1f0c14e801f0efe25e44b9897d009215b43db8985012a25d42758113038646c45f3808702ca16b43ee80d5028a148467e877b1cd215d403d90c90862309479b41c3803e25cc024809512ea25f40b3919c82cb0a7400f89730ada044c0b3894504ee13ac3bf87b715560bbc4c28979063a2f9c0438de102ca1de473481c3070e26b41d5882d006a2a4410e878706ba3acc84385ff20e6152a0e1c4eb153e14842918d2502d3124c2f78127146d05964a28277003e25cc14e897f02ca40aa0b3c4eb15e50596275898511ae2a44535882d17d62fb41c385f312ee349467e4113803e25cc27587b7130a1dfc555856d12f20a7478f83131e4a06544ae8b3b12fe035408988d714d62fb40a1ce3512ed044e148856d053a1dfc815878307e22c543708a6f119639e47348a5d0fe6044c86e908681ab13ac2d687dd028a14843bd9140812b007c4b98049155625f42b68529012a3c7c7928915153646ca04ac7c3003e25cc024856d0f6e25f44c2897915aa050c4ae8aab05de0a7404a891501aa238c8ff80f5053246ca06ac529003e25cc4be88e915221a944bd80d517522af204ac94504ee2b548d888f9013247d40b288eb107e2b7404a8e3f16a217ec2728a0e82cb007c4b991b111f2))) (q (q (ReplayFast.packedGroup 6 0x2ac024808f0e421c4425c8984815701243bc801309d6032c1168c9309d6155c465802100460f8c1f583c3078237f4829854d0a9214ec0408f4504b602ac25f8634845b13ac649877909d6032c1168027084a25341f3845b05162cc433c8e3b081610649078afe845b032c3bc84eb1cd2155c0258217054e14745dd822d067737841e19026854f012c275855701960a9c1ba8217004a1de419d8d391bc2409c43f83c70bde191c2a4433b809613ac2ab80cb054e0d145c942a7842e1de41a983511bc2409c43f83c70675032e3bc84eb0aae012402586cf1e560d4461280211b7a2672024c04b0ef2004c62d80f50196085c10e82a71bc201242ab82cf05b2009c46583e307d60f042a685491bfa0574907885f15fd0b6624b89c0859f1b54502845b1196009a024c0cb054e0d0c6f0828b0ef2012436a83c7059e260c34a843e859f1de431b404981960a9c1a78de10096316c0f6821d01ea1de40098049006a0cf41e082cf0f7e1ecc31286fd0c5e149416c812916820582167c2a71bc20cf41e080cb043a012401a834f0096316c0f680f50ef2004c16785250a3a15a42b88b4102f210b2167c2a71bc20cf41e080cb043a012401a834f0096316c0f6821701ea1de400985df092e0b3c0138571025a11ca19ec0cb043a012401a86d10dc20a9c1a783431bc2012c62d81ed042e03d43bc8013190e22ec1f183e7004e1ef44c1833d0bbe04b41d58473968210b60b087b70c5d0eae8da81d90d3e2bfa19ec33d02da122a19ec97716820cf43e185210f6e04a41a5c62f02c10cf62b48519108e04d40b183f711c20c4644d8ac312f10b662b88e5e80930b641538de10516032c10b804b18b603d418884090782105c2928bc50092260a188c0cb0da2012c62d81ed06210b663de80cb0da2012c62d81ed0ef2260c3708977189a04c4094831105b225d2188c7c30f6e1d2c31784c085b30fec25d84af0f620c444c28c1318160fda167c51d11a6125c24486d4854f012c62d87791a1108be2708e3d0a6107b610e82170ef200ac7948eef006a12dc6a49023069e388a065c04b18b61de406581ed045b2534026835a83db07b4065804b18b603d43bc828b1bc21b7c1e1851d0ae238ec3f98dd683db012c3bc8dbd184a2ed2065c1ed0196125c24486d88197012c3bc81ed1b7a032a0f6c04b18b603d43bc85210a4a15b4731916281971de4433802680971de4025834b1a12012c1a687791cd213b41a5894d02ae004c1168c410f6e26b2025c77903da0b64025821f16ca032c74787bd187d032e0258b6514561b841ae87791cd213ac1c380cb0f6e42620a8cbf51309032e02581ed043e002c3bc80130f7226b43a08c408123087c6a58806809707b43bc8013085a25341a4804b075608b436f83c3078e11846ed8f231faa191c31a404b8ef210b44a68349067a03d416c81ed12ee0e1c06587bf0f6631944c2879f11d222240a8804b0b5a1e3c16786dc80971efc3d9898500261e7c474888911d620fc4198779129a09d41d88945064e0d8406481350916017c0dc8979012224ac15382a9045e0b3c36f8711009625d2167c449193a16220a8c151240215c40bb4091821604d4245805f037225e446082cf125616c41538da9055208bc3f687cf0136024447f40cb8ef210b44a6834910461de4216894d069203d416c81ed12ee0e1c22d83c308c23f5406587c311a5032e009898513061de419385690ae2211c06583f70dc225e436b85b312561c444ba8e05009510fe04a892a885b03d464944258aae19aa16cc1ed12ee1ef44c18779051625341c380130b2a135c07a84eb10d62d941ae8de906e228a43888a3f045a00c40a883a1130a1e744748a9111120b644038ded0b6a112424384850622211c2c485b300a61094351856d087d0c462b4864e85b32b3c4c1422d8e6e35d20f6c77909da00ac00780131aea07b42d48465192507b63bc84ed1dde4494649401389ee385400941bf98d225d209ec1330709049e84f813c80271edc00941238eea06345ff8b6f1c05015e8da81ec809717e42708db911da223c2c4858b1136207c31f863d021a31fc23988130fd1004e0098d02806f048c0938bba8027012c3e18985002625dc27b832700ae00dc2ab8f1f11be17e44bb898521423d2c474879b1f8625fc4bb85b3130a2eac46b8a6b17d625f201bc977108e42844c282c307ee235c535879b006e0b5202bc77f09ee015c72884f70f8625dc37083f711ae29ac59d84f70ef20a444c2884723fe342202bc4f7061a015c3798de90e79015e3bc84f705221d7c4358c631f7a14d4412404b8efe1f0c00984f700ae012c4bc405787e22aac2b68f25153632f4268822c809726144bb85f9002613dc02b872f06222a3c025405789ee004c02b8557151a0126024892a80af13dc68080130522015c1868de71b162afc15d83711035015e009898512ee17e4025c0491272015c52f889080271f0c3bf8977130a13dc14881bf00c627948418b9300960b6465d81d51c560fac00986e10e0a2b4403d800d12f20b746c185b3011e1004114835d0f12237456e8a6085b30a4427b806313ca2e4c68f842d1736420c16c854f13c2366c00981d50e0a3cac07d8228837f13dc14881bf0ef2342c64d41bf92ee26143e1867f00961dfc1fb88d705860c9c0df884712f200de2d9897509c2) (ReplayFast.packedGroup 6 0x13dc2ab806794e224aa02ec7bd130600ac04a403789ee00dc00583eb00ba0c648da8c9880bb00dc1f5802b09d6155c46585231c76431c58a8338806f13ac015801300ba39a458a8037238e019c05b803102ba107c79140678aae13ac584403789d601747348b150aae00ac0098037168a2e7450380b6806f017403381a9214e084c01b802b002646d40ee8351048a19ea033c06709d6155c01383f305b219e2033c4eb00ba39a43bd89771bc23c644c1802b00262f5c58a80370aae00844658b9d140e02dc6148081100a11b44d6835103122e040158985009202548c58c9680bb00dc6f0855709d600ac024801300ba40f475680ad0a46148403380210bb204cc2f1826308da00cc11183af06a1019e02e903d00ce155c3de87c30145019e6f0877b1a11017601b8de10aae13ac01580490026293c2a68d8309762e8c03d8077083e2aac1f887bd162a192402e83d3063a1c1406a405d99ce10542f781f505b20bca01bc55709d600ac01b804d20e602b46654037806e13ac734877b1a9e047c0ac8a4e8057004c27b805d00a600ac37080670242018c33c867b07e60fac44e812709d6155c0968351017e0a8c4f98b910a4102fe033805d00a600ac370812109ee19ec44e801300c619e41f58127025a0d446f084eb1e3202fc006812a825b3004919412b8aae13ac6a7804d149e028c3238520824f2a0c65d89bf03b1048601580490241019e024802b00ce04868508d0280cf00ac370805300ba13dc03186790cf60fcc1f58e8d048206d47868a83027a2eea015c02b00ce02fe029805d09ee1dec2768b8c80cf1edc3de805d09ee00ac031801b0f86014c0098e0907d6378403384eb0aae1d7c6008e5914ee151c05382fd0c6a054c0ac8b130d1a2932033c4f70056017402980131c120fac4bb87bd13061edc031801b0f8632ec4df81bd11ce076456f8a83149a1d0434a841d006226b405f806716260484095835080cf04b41fb402b80ce25dc00984f700ba00ac2768e210e723ff4936842a80cf012402987bd13061f0c02e8013128a1edc4c2897f12f625e448a892b0bf214b413b871118f61ac44ba8ac712e1014e3de8053130501965c189ae80bb19d427b87bd00ba1edc73887c309ee155c275801300ce347c57b84a71cfa234c01a83eb23aa0a6c03281c9034a3e0c34b406580f626f202ec7c309ee0124032877b09da00ac02e91d51cfa22a41bf8de080cb13dc8da8013128a1ef44c1804912ee049c85083f711ba2b7403289351262115447940658026251427b91b50f7a260c024897721420fdc0a681bd11ba2b74423897509c21a6c1fd80650a6d05360248013128a260c4bb90a107ee23740dc892b107e38fc032c06520ba26ba096c8dd107e004c0dc894524160c42093c97709ee46d400989450f7a260c42380490f6e261409381bd12f206e4495827712fe25d42d98311107a2b843ea412780c6290434b406584ee2b744bb806512ea138422a87fd0ca62422088c01f1a05032e3708449190901263de8983003e01244b940ab8cbe25ca048c8e71ed20d42025c5f912f1012602580490e2202ac06584d709da25dc07a8be9214a0494071812701221ecc37e89850cc637b45748449155a23a2048c04b019603d427681110096032c07a8be9214a0494612804b019603d45f4836f024e02ac42384ed12ee4294092811f0062038c04884ef0eba135c0098ded0b6a11242c8888d15ba04b42b685710a1a1d9420e84f9057a38cc34d890712e904b602580cb01ea42942768ded17d2049408f80311b6602445e08526824f012c06580f5214a13b45f48125023e053404885f10ad21efc32781111bd212442428dec822342945f48125024d032e64980cb00961de44a6834f02221b741e1812d1b7a190a096c0cb0ef225341a781110dba0f0c22d84491cd207b414580e30f86113c4bb80ab00921c442d685ef0f662614632858d1bba1e6a088cc250092032c0788722819701243a087790096324c4a68e690196044412d85230a4a08b42b485710259096e1f3833b004d04b62b681ed12ee02ac42380130ef22d044a680490e22012c2d685150bde116c59883fb097a108c398898504b6058c3cd88eb11da2b7444d8c130c7e26ba088c7791cd2012c0248c9303da25dc065894d051609d41d880ab002638ec2b887c3054e211c096833d042e1b4c013847107ce2cc428e86790b5a1c841fd8711130a251427089830f3623ac4748b7316862b743fe8889046625ec29b858b0cae026c0888a20867b1de41a886dd14a20f0c28e41ed83da21fa153ce5f045b1e4c5e2821706a104b6055897481971de402580491cd202ac3888013128a032c0978131010204a41a8839516820874369812d0a3208b43dc8985054e00d40b085f30f3623ac4ba85a711f10c46168912f12e90a9e25f84b30c9d04b63bc804b0092324c4a680ab1662232c25e85690ada108c01a87310695032e025804919261de406583c30da636f429240cb8ef2324c4a6828b01961ecc03e843f1305032e0558013009601246498779019615c45a085691cd21b740f68977129a0d0c8298711130a18bc632812d0f2a04d44c181630f360c44476412d8a2a04b459881611489032e3bc8e690096012436e81ed004202ac29085df025a032c116c22d04b718bc0b08722845b10dc39b40cb92ee)) (q (ReplayFast.packedGroup 6 0x27ec8568816817f0a44007839d00ae1dd402d81231cc202f41aa835d05de009485b40bd8522003c1ce80570eea016c09180a30ebe021c0c4802502aa3f5c7828bee810f02f40438aae817b0e74721830f1b863ce438882ef0522003c3ba80a3040200941ae90b7016f00144f689e717122762043c39d1c860c3c6e18f390522003c0918775014606240aa872d1fad016e2e180b707b1015e02d87bb05220e7417382ed039e0bbc012800f12ee015c85083f711ba1f6c3b1801280af276c02b89e280b70a443ba875f000a009428f8291073a1dd40078b330b86016c05e822306a6049404340bd873a2ccc148800f0042021e00485c70b8900960238291073a0bb43ba808717fe34cc12e8223004a0084148839d05da0a6c05f408785220e7402382ed0eea021c0c6825d068e170a043c291073a1dd41ad8125008e0bb44c1800f15a202f406a80df017e31740058b33030e021c340803107fa15442a58433083d037e3ba8983008e02f40928ad10f760a441ce82e705da00cc112826504b230f4075874f0d02123406f84d508621532075c2b11669037e246843b09a903563dd8291073a0bb406a80bf04ca2cac79c40d585220e7465a82ec817f1dd40ed87270d2a3ce425d8ebd006902f6002812515a21eec071835d05220e7417382ed0eea003c7bf81cf06120c3c0e381e90d020e141e780bd017e03d406a857d022502fe00789770f2e216c3f3878711ba235c43c88570a0631bc2c540bd98ba30f42a58f390aa210cc3968ad6808f0e741488775001e011c2998352808f011c1ce82910eea003c05b82611e721eec5958543173502de2e182230042353a023c39d05221dd400780a30432011a051cfa3010d011e10087bb01463ce402380b51ea1011e4c180a31e720a44007839d02463984177817b011e011c3b188c7118a2a444558adb017a18cc05b40bd8e22023c007897718d236444e680b70b061b3432c8727139502de3c3835d155e1cb40aa8034808f0014007897713ce26dc62f8933139e1384634888115ba22247a5858b0b121b9c35e888b173e011c22540a3800a0a44007839d02463984177808f0be631744c0800f12ee1d8c4628adb037d021e1a985cd06b5019e6f08c5480af0014450401f800a26043548915117e00541c385730ac615bc01a801f12ba0e744c284cd12f2211c4ba897312aa0fec34484410f460f3c475887920ce1c043b783fb0d1211043d183cf07de23ac78688790f2a16b45a7401f800a2c6449588bf0ae625e42b7897313020c9c1d6801f0f6a33144c140538ac625d42b7897309b215cc4bc8847061e00ac4be8b19125600c402983871fa20e6c4c2895d12a61a243438c8080a715cc2b189750ade25cc187802b12fa2c64495804980920f943f282e6809313644bc82e70522331c33c895d12fe1c0432c8b7f130500fe00a802b038622fc01f8053038e012468a80df006205b469d84d105350126054804880a700540fd82eb19c20694024c03517ba029201fc8bf002a45d401a8d15099a39e41718445078207ec0d280a48057073c0828d20803f00147ec8c670c5225f400789790f6a260c3ee80051fb2003c4bb897918ce0bbc35086a712f625c40e18015117e25d4423801f06ba418c3ba839d155e0a4487791a502b20b9c3188cef0962263c052401f89c21a9c4b882ef0f0e2dc446e816315ba36846c88687011e082406f856f12e5004e4c080058f6e004c4ae80050f8606543de8983003e25cc0248005005600fc02b402b930a004c3de8983010e00aa024c7bd1306001421f402b800a1f0c009895d108e24ac0248bd8800b1ef44c180eb238e00ac002801900a602da015c053000a0a742478afe800b014c4be800512ee044403340058056014c3e1801312ba003c0028985234e2aac177830d128a157413f897f0e26423c61a406780ce02f44b940678b0200ac02987c30026019c18b91a716c623f42bd8c6f166d019e2c080530f6e0432015c4f7014615b454680530146019c8d380bf0f6e1f0c423802a817f028c2b691a700ce014c009895d09d602fc4a28b0b015a1edc4c2855d021a1ddc71188db0746343477785230dea465409088eb107e047c4be4121802625746228bd10be61c4421c8f22823f09fc5178914821b004c2ae898512ba251413f8b0b17c625dc2fc897d188a13ec48a40bf814602f61868aaa815b372c5f2840b079a2962051c7bd01462a3c3db805300ce006405680b79b6a014c71840ad93061f0c4238053130a019c14e8be312fa00ac5b589770b6625d44b88da315ba0662015c98500261574585802a8147014c18b91da8057400401540678f7a260c00f91c712e5017636382030d89012600e88e8806f039c19b402b802625744a2827f06be323c478897480270174015801314ca007c4b9856900cd00ae0098a65003e25cc2b4892b005625f448a86ab12e21a944e3897a802700dc3de8983108e007c0158049002625144ba897d125625cc051800f017a26148e3897111c623e44758add2259028e4bc892b005625f4024897f006e25d43de8983108e0c9c4bb87dd09c2028c4b88da316f6220454888891e96162c372810d1641028e3de8983003e25cc4bc802b12fa01244bf80370f6e15b44c28aab0e2614b46ef8a9b214102560c486da806f00dc4bd8095233600ac4be409580ba) (q (ReplayFast.packedGroup 6 0xcf62c0846a8677160423343398b0211ba19bc5a912ed0cb62d08976864b16944bb4323a09225da190d13f12ed03de07b8976863f164c4bb431d88be25da18cc5d512ed0c5e2ec8976862317744bb430d8b3625da079c0f312ed0c1e2cb897681f303e44bb40ff81fe25da17fc59912ed0bd62eb897685e711644bb42eb8bb625da171c61712ed0b86309897685b318444bb42cf8ba625da156c5d112ed0a9e2e78976852f118c4bb42658c4225da130c46512ed097622e897684b73f844bb425989e625da12bc4ed12ed08b63b68976844b1dec4bb42238eee25da043c753010d08763bc84a284330bd422842138dde0bfa105c00b150502b60cf80ac8413136c625413b8ade04ea053c559014d01862b3806084070de41b141ff89b6082a0fdc2e1080107d63f2856483db1f9456040dd8ae603720eec3150f21076e27589d483971dac6a841c58522392a0e1c02f038906fe184889e837315bc4e841778eb231820b6c56b0e35058e2d78a3082af1de443341558ef2391a0a6c5e5104d04f614b85e6826701444c2412d924602fa086c3c10c3d02c6058801281d319b461e8a00809300542b980e900910346177812118ce24ac18088f90c5226146bd8975039e03440548ce102be055c79683870eba1d6c28489ff07f60432068c12118ce01ce7b28aca8093073c00a80d0803f0484633892b003e25f40e7830111f22b2c6d587271eca25d4423898519c201cc0998982803f007c8d0403f8b4625da00fcc67024224ac18088f9025a072c0e3801f015200d40528409002a133422083e52275007e01f892b18ce048418088f905de00c400a8d150ade25cc0e189750d4225ec00f8048807f04b46338121039600d4633812112560c0447c82ef007d014e1cd895c807f1a844bd8053007d04ce1c3839b027904b64958c6702420c0447c81c3108e25d417788bf025a0bac1c381331fa200d44c280730736260c09ec4e712b904ce177812118ce24ac18088f9025a0bac00a80311a2a007c89d412d917e00540fd80a9006a133489d8015034a0294204898e81a30344348412b8b5625da039cc6702420bbc18088f9015201cc4be81cf0a121f8c4ff8f2d1eea0bac1fd875d130a0e1c0ab815f021b1d14529897680e71ed4090830111f2319c17789850d4e25c4091856f12e644ec0548529108e13f426c807311d62b7458f897100a6048a039c9790a5247a44bf876b23d6331c0d28073172a30ac1f483ef090e1c446a390231b7225da039d1eb034a331c3b5870101520a6c0b680731a8e04347b58f0d02621e52039c3e500e6300a091c7c1007e44ea002c005077d04860028fe2823f001482b4115800a15fa089c00521cd04460028b66821b00142bc4105800a0c8a075c00506490386002832081bf001418f40d5800a255a065c0050f8902fe00289ec817b00144db40a3800a269a03ec0051279019e002890a801f2a44007897720c6299c4b184751269014600287b5130201444bd92230f76028c03385f3108e3e243028fd480cf003c028897b12ee019c27080bd12e9019e39080a30ee2219c03e80d5053a003c05b87dd0f76260c028897b12ee02fc4fa80f5162e2bf434a8c911faa00d420687b101f605740338de11d0e360a03ec7bb00a225ec35689710d4225f46ac884700a225ec35689711ab202dc4b9800f173203543ee898300a225ec390897712ea032c37086eb00fa11242c4888d10f234c466a40d5801e02dc3ee87bb130601444bd80a3064e1c843b8897712560a2c350897d017a211c4ba84e1017e07fc4b980cb0dc21ba403e84490b122234447887911c21d843c340cb92ea260c7a5888117f6368205fca430196391a05ecd5913e902de3dd8978814701443dd913b12fa003c4bc87dd12ba260c4bd87210ee225dc35786ad0d2a326c48a897107f6073c6ac8945108e25d42708da120be0cb444040878caa195c156405b802a15cc69d4057800a3c744c040518f76021c02880c10ee21ed402b821d0e421bbc72380e100b61b54224800f12ee028c1ce83a1067e0d244fb803508c2324c26b80f514d21d8c46388890b12271408a8c6e8147331c3b887210dde1b540078db3096e3d3a028c0050e421bbc3b880871c8e219c02d8051157a03d42be82cf192501463b887210dde1b5404387b500ae391c183821d001e17a405187b107420cfc1a4803502ee2e4c230845700a204d423b40a38ee2003c39086ef0daa12dc05140878ee21c8437786d500ae003c33d8daf198d016e3b887210dde1b5402b80b7010e3aac02d81df0e9d016e39086ef00ae1dc436a805b001e31743d880bd1b66457a05ec7710e421ec437780570daa016c04384b51fe22da47fd915e80b71dc45118e47043a00d461e8c5d00b502de37787210f6a1dc436a8057001e02dc3d891f9017a0e741d08e47069a0cfc1a4803502ee30f47338461096a115c2a885e908ee3b2c09a40bd8ee21c8405b87b123f21bbc6fa8056816f1bbc39087710daa003c31580a39b66331a043c00f09e2158c3a78257046a09cc00a8445088e103c6d9405b88c212d48a4855080af1bbc4fe4047a1420fda004c39d05221dd40078057005e011c176822504ba0d4c1ad8dcd024a002202bc00505221dd41ce80bd06aa0d7402b800f00b6028c3af80870402048c01280bf016e1c4479c861d18ba) (ReplayFast.packedGroup 6 0xc6c78841f78872001c1f38013045a095c3ca80b10a4214943a083e30866372c15f818d01ee068c0c38699123d063619b8cb30649001e009843907ce0214003814d004e08340c6878d08720f9c003818d16aa05340098b17010a009c275891f035a09c41238c8b03ee0abc3af418d88720f9c0428007029a009c009818d041b45dc58b891e83f30f344bc418d810a10e4003814507c6372c0a680270aaa15dc0d384eb1d3204443838271048e063410681f9087a10d43a78d050a9102c63838794800f10e400980b90162001c17a8bc50a36145c8bb8017130a1d8c4628adb12ea39d4609429989c20fcc30383870b16038c5bc4007810a1f0422080b10872004c05c87070f2a08b43b188c514d6001c8828984800f2b6c5358759010a36ec2de80170532107c5d1800703aa2d1c57a869707f61c44608879b13750a6619c887d067902c600992470f82231453580b105ea0a642ae843e853302c428882988163021438380b10f2911063838dee84bf08b412b826904be147221fc3f31309047e15f81a7057e06b408f43cd8bf22a6218ec31d07990fce5438d93135d0b562ae8a8705aa41ea15cc08305710df669e837318721c2c1f9837d0a4910ee221802687cf1c0455e432b857e0c6e15d81a302090aae4a68d0d057d02e6177843b002602e410d838103eb1cbc8f040b9855617943e0843b05120bbc2a08083065e0c6c05c81a30a4a0f9c0528d831512035c0f581f486370aac2f280830572004c18d834085730fb419542ab802610ec14482ef1a7a0cbc15d82b9010a009c0d6821a817313ac07a82ab038e02e221dc05708563bb406e84398cc210de009842d93ea25ea215d0b90025052e0a58e28884b075405c4423804e2f14290812f0f29107e1f1926c8017002c6278a4300460cea0ddc5b7141206ea20ec22304ba1b7220dc5b70bd9105607c8409189e0c82204c22304c21b52201c55f08110f66201840116460cb20d2c1a503920bea1e4c55f0c3230f41e48920821f1de414b810f1bda0f621fec73307f9102e20586d48823088c36a81570817097401344098c321dca201c257170e2efc1d544019f16096a1fec2970da90f661cc825b07a70a5c1e6c2e106590f262af84c6878f097419643c381f20cda149c4e11b7228d46a984a919a60a4a1dfc959001225b21d8c4030f8d0ebe4ff8fe90cf10eb66418d9487570894190832481f70c8c07d834687473d94565819b006a133c694874e87433d945658695033639dc7f484171e8d0e761858d0e87330ab41678026866b03e46b08320846b08d41368bd4840b03cc01f40e7878e33ea072c84d11d60cd419980e701ca1aec10287e90f4a18243fa439585760afc0d8810482a72a9433d8af10e4e19e40d581d90d2a054c594874f08622c421c2c7390cf10dfe09583250912284a194cde1044a00d45ba8a4906510de65828b0717e6153a05fc4f5017d0d8e653875f168e151459942678e5607341378699041f1d3c08686788403096432c8bbf06c617cc1328beb04de23a4455830704020c441758793004e06bc1078246840308946b983371e1a11245d684850d9a37843a7820104ce0d6a183c307064235cc7d28f0c86c72efc112836301f20c845d686790536124c1964363864a04ac18882eb175a11a48c08027095a063e138818e86bf19ec151818916ea009c078835086a70aec15c808905990d363b7859c867f1dd4733432986420d6a172c2590ebd0b3664f908701290ad612c82998ede431a0ebc2911cfa0e640eb80eb05c909965f98265006909a6196902f066d097e659883b21120c920dcc56f156906862e18b2b064900de35d80370fbd05a6850832921421a847a941038aaa0a82080c92b00a204043b481690f4e45b40818f590dc22b1c3dd8af102a6075c9028b11241105a6080876900a21b8449581691eb206840dc81538e76054a0d0c92b00a204043b481691eb206840dcd0a10259068649581690dc23d643938695033619e49028fe9086248220b4c7a90201040e7e8873b0c5a106c5a48103059904063da8051125604043d68fd10dc245b40a9c695095e2a949028a80820324ac14481530c5a349c3d88eb9020200d20a9c92b00a21b840db8af103ae075439387bb0f62054c33d916c82a717cc144869513120fec677803505ce05640a982ef056a0ac43af80f507920cfc0b4841d026a428442a8ad282d326e405f89411351027e24d84e1080e218c406809f19c6162a09dc13b037228e209dc29904be1c1452e409b81361f2a08bc4e1118e045c3728f4a8247075469040e99866104400a84d3154609c4134824303421d3c03b80d91ec90346495801f01a20484633830112fa23e4074897502d222fc8d040e9803e048463380d112fa24ac18088f901d20bbc294834d12e20054619857309a6111c69d84bd0812311c0918f67079e1eec4c2835f06a60d8c09d85df22050d8e4b987a10a7d0d4e2b9801506a6111a1afc8f909a615cc00a84470c0e0d4e1a7802707de44ea1a7c171059e193a1a6c0d124b503a61fd80e918663eea0b4c61902d1021e3a8808683a717f40e942db8ea614020ddc4db037502b62aa80ac840730e410141fb85b607ea06ec0dd053d0d2e1858c6c821f008408743498b0218e21a3c5810ef90d162c08634868716042f540078b02001a19fc5810bd1))))) (q (q (q (ReplayFast.packedGroup 6 0x25cc4bf897b12ea25141d3892a805709645cd402385de00ac633821b0e1a0104011896682ef13643ce8d53073e09420a6c25910690516209922f0c321bda083c76b05160dcc0a28595020e30f410f88b6828b1dac1b985c0827b1364165411985c600d2083c595095630f44d6821f02ed03ce26d8cb081af1f4c04ec60f013a336a064c76b0dfa102a05cc1e3183621a2056c22d015901a62dc8068816308b417240ad84b62dda038c00712e501362d68d7280870d547de82e1167e00fa016c1b30b3d008612d83aa800f004c3da800680230a447d182ec800f001c3e0801f004224ac4c2804d12ba09e4008804312e200b41f88063030a27bc407884706ba1d8c0648d1a80871f04003892b130a01344ae801112f2007c0108763118a29ac56d80430bf231143cd8711159625f40fc8da30e023c0c5c387e51ad1010e02680210086496a026c0210e02013455e8970809b496c0108701170e305468f8063000e1dbc1a68f0d1bc21e545e2813d119208f411b8ca7166a13fc5e589ad1589010e3808b870cf2305468f8063045a0bd412b87952462090405c81250846079438f83251e862a1434c40218f6a26140108437084e001c3e08043002600b612b866301ea1d7400f8f03005a1d8c0ca88c514d62b6c3cf8c4518d20e1c0e38d9c8087004c0108437000e1f04021804d009624ac4bd895d032a01c447587db0f921a8405640718f361c445639222809b013421b8043000e1f04010807111d61f6c495897b12ba1f243508195015b23e435f897c80e317cc17a814507c608b46758c44809b10dc02182f5028a0f8c2aa8521004202b4116814d000e0c940718fcf0fe601344f980f3194608540588bbd0aba3b4c1ae871112ba213c5e84043800e1f0400f8021086e109c3b188c7118a29ac56d804312560fcc0f4897b12f209544ae897504f20e446d084e119a6222c3fc865110c20ef2021c0070f82007c3b188c7106200844628a6b045a0bd4423892b086e2b6c021879f188a25ec038897d0ca21bc43ca835d0e3225744ba827919ee44c45d791f509ca065c3e540719ad21f94130841e80871f0400388470f3e1e6c54c8c45070e1c444ae8975032a36fc5c28cb68043261401087c10cc60c9c21b8427000e004c016c25701ea05ec26b801f1e061d8c46388c5111229ac56d8aa9146a1e7c3cd8d53182631a450587f900061f2c4308043080e1a2c4454021930a004c00387c1003e21ec03882690bf210dc0168555000e1e6c38880d70c4a068401040d7962e2a62016c0710f8200b44bc400380060eec635402d8f82001c00f8763118a29ac1f981e904aa1e6456d88c711120c9c21b8427125625ec4ba84e11826052c6958aa9005a22d408386b501ae1c72083c8e312fe138414980031715035e328810680e31dbc21b800705ea097c0d080710aaa051406b852080e31f0421b825f000e007c1238763118a29ac0cf807105222d3408c41a18ede15bc0dc85211e1a0204058411984be0bd43b7800702323c341bb83ed037214943f98e5d0341046617a876f016203e41aa40718f82001c00f8763118a2b6c53588c7106210dc21384fd146a1e6c471897f12f6194c38a8975128a09dc5e6888b0842282c3fc84e5100621843e584071b52065c62c807102320a9212fc2f50ede1bc412f8d7284d31f044bc425f841a3c32123c2f50ede001c2f9832501f202c41ba8f0d07da0fd2118c54908324082106c25d066e080e20a80ff0e4507de0c6851c83d70e6c0b0419f800e24aa0bac71110f641ea010c0210a420a8407a860723fd00863f98021025e0dd472e823080430d845b280210461035e3f9818c8173095c0978125031a149204bc257064a0634324409385ce0ba41d28e3302ea07ac06b4007800e34f42f2801301260ae41be842c81271ed40038d3d0bca0df41b9801301721f0421c814d033e25ec4c288f912f225744ba88470ec63b741c8838f09c2231c4628e911552222456d8a0b1b4236440498097199e0eec3fd83310b21067e0038d3d08720fb42f28373045a095c292826905e634320c3c97912ea25f43768762823f25144bc876316a63122056c25704be1482003c0ad0872067c32580070ed6020c10182bf1c9e15bc009811f0a221e3c29181e5123d02b608f80070ed602b414485110ebd02b6003811f0bc20bd43b58439002602cc0568e66816702cc56d89791892251208fc0070ed61bc43ca411b967e280a003c7b5000d040e3ae832b01e902ce4629246800f10e400980b9000e020c197856f033e1f043258e4507ce393c05982f5178a14440d3852307c6040c08d914914c6247a08dc98510f60fca081c3871be21572059c0070872067c72283e70c9615bc0098df30aee1d640c3869d048d001e21c80070f820f9c08182f5178a144408d85550a460f8c6e582bf023e069c0598a590a96360c20781590689046e08182f50f82004c05c89850ec623145358adb03d225d43888c1317f607e2081c0070872046c2948102823710e400387c107ce004c05c81f7041a1d643ad876f1b5a148429282bf0866046c8608985123e1a54388887b03d336e43cd85f9135d046e082876303d2231434d8a6b05aa046c4be420d8872001c1f380130f2a02c434e8709041a0a2415f82bb061238cc123c697123d0836106852507c63e3a106c75d01ea) (ReplayFast.packedGroup 6 0x35a2050c0710de21dac3f28261239247aa01cc013000e00440008039028e1bc43e0801f12ba06545df8d4723d619e412d8855035e0f9414d80f7009a17cc4c2838912890006000801280730044378876b0142004437882030ed63c345b2825b015a00e47e98ab280733c343b58351042e00e43ca40ad8de21dac1018f0d009a04ac10b82611d35000600887c1000201c44bd895d24461bc43b5871f0a121b540ca825d16ee0bfc88a40718de21dac101807101430bac12e820d1bda096a038c1f105221dac7868b6506aa0d6412d839b042e00d4013829706220f0a026c76b03420c9401cc311004d00064c291e1000e1f0401c801f0ec6231453580110d6a1a0c026855d20f6311405c85f30a5209644bc894512ba180c000404d80221dac378871f0daa097420482031b4a05542088de11e1a0d545598311004100e68f080110de21dac3e0871f07fa072c20486d704ba372c69e911506220c7c18680c90822085411b821107520afc01a917f207a05e40b040118022004a011c5bf08f500464c2804d002200e438087c1000e25cc26d82690bf216bc0388763003e25fc01183cd12fa23ac64686a910f22e846d8891480470a2417780231dbe0422038c4db118e29cc6fd403b89b629cc01d404d802200e438087c1000e01344c2855d12e619e41e7897900b3136c54385af16b901360088039005a231c539800712e6136c01c87010f82001c33c83cf0156140a016c7010f821d8c92382ef003e10ac7978d0f092611fa008c97f005a004403880390ea208b438087c1182a19e40508193079e007c3b188c714e620c428185ad0f2a0d7469a892a805b2614016804d0022196401c87c1015a007c3b188c514d631142f9897d04b21c0433c80b115ee20ec02c40ad8cb21c0455280ad12f900b63e080390e0201c40088751005901364c2801100e208b401c87010f8219e41e7804d01861d8c923801f03ba10aa061c55d0ea61d4438087c1118e2314539884b14d6140c83d8c450b5a1b0c836879506ba0cca026c7510e021f04016c02d003e1d8c4638a73106224ac3a88701182a19e40c983cf1a6a140c1ae804c805b0a2c1b98def13ee16b418882eb005a2c72008c011130900b601680268023030c3e0801101e6060c00f8763118a29ac08a8a990be63f7412c822d00721c0405887e50cf20fa45d6829b06220cb208ac22d005503ce12c80b10a9e1f945f980b5152d0046061807100721f0400880f3003e061a079c03900e2030c008897d0d4e25c437f85f6802308b438087c1182a028400f8763118a185433c8b9b04b607541518189168e1a5c1d08bc90021030e4c2807100721c043e080c301e604e400f8763118a29ac4be8ff30e2604542ae41398072030c380897d0d522a9448a4115840217da079c847128a25d44be8a9909b2335c47588e911160b1c3fb40c380e208b401c87010f82305433c80c3003e1d8c4628a6b01e609640588af7031620ec02c85f317e6099417e8c451eca374418390da80b330540c5822d0e020cb4095831105d6016414d838481e725144ba839f1255030e3808679079e2a9405687c108561d8c4628a6b108e31144ba88771bdd02b614780b0814306ac05640398072004a02ecdcb22fe0af201cc9850f82001c01c80a1018625cc4bc897f12f602ac21b84db0d421ab432986af12fa1d8c48a82ef003e045454388eb11d223b410488790ffa2224455889b0a0603cc3aa8d1d0b1218f431f867106e61134264813912ba21bc3ef805c822b1d8c1c38f59128a491c16482c50d7e08bc4ba403b9112141401d8d1c8187028401c87c1000e231c46288cf14e62224535889b146a25cc4bc897f12f602ac0ff81630c7a059424e40a1a3c21f044bd811501861abc3b180a11229030e08a82c312f625fc32987c112f2001c4b98039118e23144678a6b11361e7c3cd87110e2a030c4ba81b9030606540e786ad1f0e25c2061ca6b146a2b6c53984d91aa63334689888b18e6282c1cb8287050a1ab45d883b3093a030c320411592f625fc32987c1000e25cc01c8945027a10dc35792470ec6245435f82ef003e00544ba92591f26136408a8c7912b904f64a2897f0ca61f044bc800712e6231c462883114d61e6c51a8c4518321c5409e8a0b12ea0ad400f892b04ee222c66481970d5a1abc8c189710d7e24520dcc259045a071a0c1c259045a2dda08ac22d1e5e0dcc14590df05d627cc15d40a185de0e0400f40398f82012c8f081b904b209a430186010bfa08b42f987c1000e25cc4bf897b0ca6079400f892b0ec6231c46288ab14d6286c050879d007225145cd81c705be33dc26e8206807322ac4188653072609dc3f787d71416222c405886d09ba332459681971b52060c262803905a102864b9801f0ec6231450d88c7106224ac4bd897f0ca6180c30085fd0be61e6438b87ef1416202c05089451736071c16f91f304f233246d58197230502865978d89011e045405041e584b208b43e08007056a2ddc4ae855d03ca2f4447587db086e09ac92341e5928a079417c80570d7e10da0f2c0010ec5071e5cd895c8003231c4628a6b1436323c000808f022b030408a41b98f82211a0d0c76b05d60f1a0cfcacb039e1c4468c82ec81732ef409088c514d6286c83d8ab112e625d405c8944830b269432989a082f703fc17183248083)) (q (ReplayFast.packedGroup 6 0x193a096c5090ace134c5518257054e04847b28225172e0c840fb4121844a05ea08ac71f0dae134c3a781df1d4d041e0de8c9a818725ec4c28763000202ac91d892b118e2314065801f020e030c4fa4107952234b460f8adb14d604543c189750b76041c2708db91b26052c5ed41158dc6041a035c97100d625d2083c68301e725d4074cadb14d613843038db91552354c51a88688187159c2698aa314aa030c0a240e7918a1384303852f1d39027e56d8a6b09c2027c0a58d9280db134c03640c78ace134c12b801501d2111c1f6906f004d030e5318ead1ec902c61c681490b95027e535806b0fbe36e2043c4d31c2101ae56d8a6b09c2364c6dc8d5307fe0954434403b918e00b60358a2c803f004c4bd89f50076007c4b9897b244600ec3b188c710622a44539892b01563ebc69690a11ab2021c016917c810f00043b188c714e635645488e271a5a09ec13e8d4d20cd00b63a886570caa1284016403b8076004a020c0f9184a080a01dc97b2446004c3dd8973008200ec043805306821c7c39a8b970791021e49580d119e6027c04389dd136225445af839f013a1d8c46388c514e62a444188a6b1436243c885868504322892043c09f19e624ac0688763118e23145398a9114362b6c6968e27016226ec3f3895b094209dc1cf81e3010d02c63b188c71522389c69680a11189027e04f80c70081027e679892b008200ec04f897b01a21d8c46388c5152234b47138985014325d456d8a1b14d613645af890f1aa61f3450582191289027e0608509013e030c0be409f84461c7c34a8c9b081a07543f2825b0ebd010649580d100760304020855f0142428405887631abe231c4b28a2d013d02c601d80d1008202842af80c1247220dc2a380b101931d8c061ca2d118d028600089db01421afc06140b185b209642a540a1800204b204fc2d904b20894118404199e64284495803b018201044eb89dd136213645af876311b2231c462836906d62a444558a2d14d62b6c48787cd0fd20934815404199e6428401d809f068201040e7807311b233841cd9062813f00ec91c804100930c3c024405386ae09ac7b28e1a80771eec009897312f6014c0508d59016200ec07380c900d604843b188c714e62a444188d7f1a5a389c6d4822304b21d7c13a8b610cd2027c26f8cab033a1fa42e4850a81cf00046ac80c281430004058803b024202844ed89d713ba24144a890a100d61d8c6af88d9171e231c462836906d62a4441888ab14d6286c81588b9098a19bc10c87f10fd21f7c415879b02fe0fe2050c0b10076014c09080e721421d8c46c88c706d20dac548902b1c16172416c82590fd220d405080c881cf00044ac9271121a09dc04f84d709b60b6441a80c2816300ec0908053126e24bc3b188c7152202c46ac8dc68163000449f90a10162382c49680b985b2053201dc05305ee02e401d8c37134100ee17b803b018f14241a0403b80020bdc01d89db120a4284180806b1abe06ec0a189648077031c01d80c98d5a23ea01dd0a106021f2446c88c706d20dac548803b117240ac05087e8818f0004061c6ad132d02e602982f71b8e24da058c6ad126d014e0098973000224ac02981210172276c05889dc8173014c02081331256014c0908cf30ec6231c4628a911062286c56d8e271a5a02e44a28277098a25d43348ef8817323fc47a8b5f013a021c1cf40b1920a26c44a884d90132031a050c763118e20c4539806b1b5232ac28382db014102b663a86ca80a7004c056892b01a21d8c46385090156007407583410e3e1a5464d819b081a07543a487e5015e014c17340ad925625cc0688763118e2a444bd8a73015634b447c897512fe2a8426c8653014102ae00089828143027c5be827b04fa353204fc06b0ce501c64e58873139901b62b3844680cb3e948bf404d81ce0f0a025c94f00ca240a01dc9d70d5a264a01cc4db184d00063da8000805b01b433482a880470a2c08283528023268c3548918800f16bc28185050bea36846c88e97181e10bc214809e8003004c4c28011000e1f04000802d003e1d8c35a897912e602ac011402d80262614016800100221bc435a87c1000e25cc4bc80ab00461d8c01c897b028e19e41818def09260e7201cc6a10d5e25f42848914804717e426d88c7118a233c0b28a73111229ac74e889b0046140c2c48a3507be0ed4229402d802600b40908011007200043e08007007626ac4e984db0ec616bc4638a730c46140a01dc02d0242000400886b50f82001c4b989790156251449584db0bf2330c3b182770712231c4628165111600ec74e865d0cb61f42016c013130a00e400080110ed61f04003804b12e625e4055895d09b600b41b9828b118e262c462404b802200e419381468073000400887c1000e012c01c90d5130a25cc26d897912f625142fc80590cce31e2025c013130a048435a804b0ec623144b9897b12f2136c35085af02ca3a7201cc01312ba261414580110de237bc00087c1000e00e4177837b068612241c591e0807300443788def0b5a0dcc000876b0f8200e408391e080731d8c43d88c712ea222414c400180221f040038001007201c40a3804d032a02c2026c0a1015a01c4378876b177e351c8f5867904b621548e481af07ca0a6c14b831101ee1e540268e8d03da18c2058c011007201c44ae40ad84b2) (q (ReplayFast.packedGroup 6 0xb40eb806313ca14f41488d1f00423d9401a869715961a5426781d5082e244c64c84a5004e0e84006807b0dc2360c04781fb06a20d744c28077017e02f43c28c0b1b2901de0be88c51c2e25d2016c01f00b6018c00c8021005a2b2c39480738e820eba016c19502f600b2014c06313ca15ac0148b870cf6082c05283a300ee05bc7b5405593e236e450b8960805700bc031801b00562b7c65d402b8ad62934015815d02d900b603189e516da0a543af40198026007c065805b004200644958763118e00b4055404f8736369a00ccaf71a3e018c2758553098e013c017861b1576100c2a5801901c2056c0a78ead07ae06540158095031606a43af85df100a009c0bd812f030500ae33d802b1d6d013e2a984c715ee3d9401a899916ea39f40ca804f194e05ec02a807315a21c1403d880480e729245948e7d0cf61d3c0da82410c9a060a02acaf716ea013c653803516523d9427580290ac2029a027caf716ea3d942a984c709d6013c02a88050df6152c322891280b7004c92b80210196007c49580ab027600ee01d8972805b00b44b9404d819225ca016ca73005a35fa015c5e314990086009801f0056032c03982250102016c01082e301fe013404b812102560a9c0bb404d81fe0b8c018801f0102089426980630ec6231c5398a91009a16b415682cf073205543c38ad106ba29e412d812b0142005c08a89df08d1028613881af07aa42ca026c0ff05c60894090803f04b60f2c42a8a130dde069408a402180b602047b28021012e013415382cf0732043c56881c703a600d204bc25b04ae2c3c0dc404d804200647b28081044a013401a819b01c2025c0ca80cf044a0c9419680f90809025e0e68ef6809b089426782e103260c9468f80f91226009a010cf6509a601340e08020809b36ec0e7402189a63d941128021002e277c42a81951226009c07c83c301420c92010c0631eca0894010803504ce48bc3778ad10e060132010c2251dea0b8418e81c90041016e040822500b6025c01782e301fe06ec0dc8121025605de1678176837310040dc41bb82de03fc1718031044a134c2b988b1069e193c6f08ad1055a0e6469c839b03760f54234812b0546096a04bc05b1eca025c08781c7006a073c0e582cf07322b440e9c26d0c9a1d3a0e7cb7504b5072e7b28035010208940c980cf8396033c1e141cb95a22ca42b041c7810200cc26782e10372064c0e0c913073106ee11f82348373096c48081d51929064e1128325065a03e40bbcffb144d043e7b28081044a10040878035039a099c0f78ad1142a0b3c1e1410f899e0b84087818f0731043e11283d9064a03e4568409789a615cc458809681430b8423440979b76025a040c22505b2096457b808106f2025c07f812106fe0b3c38f86ef0821025e4cc83288103020457b825905b202e41128e7d006a03fc090812b059e0e647fd8ad12419020612c8225054e154c8ea851c80b7347c12b82a70ad600a4290867b14ae0204736402b8026261449581a1064e025c02d802b12fa02ac4b9897512fe13645af87630cb21c4c66888c7119a231477c8a91114e29ac56d827b04fa389c1db81770fd20ec455b402b92fa02ac3b180970342016c4b98225005623145358a99118e2a447138a1b119a229c4a2897f1fe609dc10c88b9076e21cc67a81930fd1016e4be80cb003e06840dc8097015625cc02d87630bee231c5488e27118a1bbc0878225038e00d41718041080206ec19281c10732089c050405b92e6016c2fb41c78e4a356a0e0c1f1006a0b8c0b780a903d5016e377810f00b61d8c0ddc8c714e625d447c86231541016e269805a83731bbc020822505b20964192812b0b5a0b3c1cc82610822085c6f08711043a0d6c1ae83871c7202aa0d0c0730025025e00989850196007c039813b012e061e4be86a90d4e245a04bc2a704ae08943b188c514d6061c04b8ad101f20c942f98a98812f0a9c1128bbf170e0c8404b40738ec624ac03980aa833b00a45df8a5682532b440948eb68333074c4ba4197931a38343f4403b8b6e136c3b1803b1639026e140809a82cb16cc467889b118a29ac3ed85f90f3628d40b28cc110d218340cc41958442227424f41939956070455b41878dde061c5c38de08313059c00f41878dde2e4c5df80f4803f007c009418386a21fcc37d417f84460f4a07dc7df185e1fd2000c00101f505ee0008346801300040044025800200920bcc00122d905ce0008ed882c700042c7416180021e820aac00122e105360008ed6829700046a14149800227a2065c0010195051e00089e2828b00041c1414380021c3a09ec00113b5007e00f897a825b00044ed8bf91391031e11283190de6083200fc6a1003e25f2023c001018d007e055812d003e2c9c0db8051008d04b63dd801e818f231c462888b226209dc1df40c38c0e2e0a00fc98512f6000491d80c30156007c0654073918e00744ae401f80e627d400f8257054e04847b280c70ace134c09c82e1006a0734137922f025a03840fe84350c9101ce00f892b20c601cc85185090e3e15745de813d0be60b8c1708bf50aea00d209ec223054e095c19682f1101d01ce063856709a601cc2ae81390be60b8c1708bf5006a1b8479b90a082730a9c12b864f02e60c9401f8223243220ec28e40738ace134c55182a7039e1f9403982e3194a) (ReplayFast.packedGroup 6 0x1ad46ac8133184a307443d876320f623144a28a1b05a6094c7808bcd01ae266a05ec003012e2a9405e90a10ec6231c4bf8a91205603460b080cf808e025c04f80b9001d029e00184d30ae60c5400a8c331f26132c20680a722fe036205ec09f09a6011c34186b51ab204cc3b188c501e60f54138871f044614ac36b40978006012404f84d3008e018c2b38aa31b9602f406780970296034400b810500da0fb4428814281a3000c0688243048a3912068c0030bbe0ae401340978006011c04f8049017a033c068817b00c6428426985671546372c2ae8097002e01b43af85131aca040a04bc00309a6159c5518dcb01aa1d3c3888f6502de038406f85ad012d037e00185670076193c0d385f301be3912070c00302de159c2ef82b90c9e009c2f981590916037e1ae815081ab000c04184d30ace2a8c6e591950bbe09cc587803a81a3000c26985671546372c12b82a710ca00ec83b851d00c2069c082813907da04446f182e3047e367a067c00309a6159c5518dcb019e034408a83d502d608fc11e811081a3000c38f84d30ace2a8c3798c2510ca326c6dd833b1e4d033e001856704ae088c4328c25022902f60018047013e134c2b38aa31b96012443d80bd0e2202fc2ef81ad04e21d3c11d8ee510522e8a05fcb97007502f683d8984814f3d9479a80348063000c26985671546372c1248257054e04e4432803b05c600c403081c91eca0644138823b0ac1028600184d30ace2a8c6e5871f172e00ec5d185df232a3b941ea40498006027c269804705ee025402480a1002e1d8c4638a731522029c109920510aa277c37c8dbb004e11a4057803902c21e0c3708e7f0cf102be1cc82e30409029e023809f00921d8c4638a9105ee029c850902b02c225fc007c98511b204743b188c7118a29ac455895d06ca25d44b9800f09b2060451a87170bf5029e024809509a61c7c477819b014e05843c186e107aa021c57640a78006326c0ea86f911de103405780950512088c12d82e3064604541928d8302623092050c003008e0a2404f84d30ae60c2c37c8123005e05bc31380a9070e2f0c06d864f22fe16b420688b111de1a548508711012f2b9c4c240498006025414485670092025c00b806d099602840bd80a30a1e1d7a051c0030ace0a24269803b03aa2dd465283d10c9e0bf459940a18ace134c153813900760b8c5ba40978006134c2b38aa30512326c37c81d5007603d45d181ed0bbe30948ca83d48093000c03182890092025a04fc003008e032c0db8051013e028403886e102a64282050c0cb00a206dc02380632142026a038c0710ec5027e0128047019606dc080809b964e0fda04bc0830616048c45940958b7a000a046caa50005020600183f1010615bc16b852701ea16146a5828c808f011c055407d811a000a023c0470f76495c023808100d602548f0807d0c150256023811f036d01f60b38763118e29cc5488faf0dc201f2040d1e1000625f435385f7163225c203ec003036e11fc1e78e1912e501ee001830b051215041978083035605cc6c580f50a4a0fac05240779dbe000a039ca2d12e501c64638a91003d011e4c2897d00d6157403891e1008e000c4ae894512e609fc26d86a918ee24543ff897e808f000c03591e112ba2514354891503a223e4023897502ce4682038c98500d61574038806b23c205d400186ef044610246e5875f03e6096a038cff514f901ae4be86a923c22454033c72f0005016e40d8002809b2ddc00140478ec6287483c403b8006159c2bb4031800606b40d185df087500ae0a386a10279009614e80028043105c052401f97f21e0c2db899e803304840bf8034801f183c1c8879e8007004c068801300061eec00181b700321c9c34a83fb001e1d8c4628adb12ea00766d08978801f00643b188c701562a4400f80030e4e244457b8695036e003c1fb87751b82378437080351cce2ca41074019800624ac028801f00561d8c00c81b712ea05240a384e10cb2011a00cc763118e2a440db8665004200741fb8c1f004a1b9c4a2819704ee00c4274807110e600644d9403184ee32843e38c9d050100ae0558003125606dc015803a805b16cc4cf402b8312495a014cad1185a009a010c9cd136a16cc2fa84e10ec6231c3ed8a9111123d2c5cf8e050b1211e46e2401d918e00744b1896912c200662fa81168007261400981a1064e00ac014801900b61a0c01080ab000603040264003800602fc03e8067014602f43f080d4800700e44ba87630c0e231c462888914d62b6c55480e91aa6364c51a8d951826000c1cb809b141500ae00c805b00420684148802b12ea00b40758985002605f476e88c5070e2b6c1d6402d85222b2c4ff8bc9033e2612015c1a100b60064010802b130a004c0be88c514d62b6c4ba8db917fa304a015cacb13fe0c3c5e48c428053006400f805b0d0600840658063005200c406f802b005a042c0318ad1170e049a015c063003600aa018c029003e016c0318d1f00321a0c01080cb03b60a6c08585e3033a00b64c28013248e231c4628a91125602ac4b8806b076e065c04f8974805700b40b7802a805b347c7b2856b1bf205c456880270546244c07a864d14ad00a600f801900b6032c014802d052201dc1cd803101d6048c1738c9907d602ba018c03100c601cc5654077803e016c06580190052)))) (q (q (ReplayFast.packedGroup 6 0x2ac0db802b030e04043dd872715ca1a5446e83fb15ba0072015c003001e00e400d8973000e42e414480ab004206dc17788551bce4814022835d1b02237456e802b0f7600fa015c003051200aa01fc003001e00e41778021000e42e401e8975051206dc4be8d8b0d52023c6c8891a807b01d4001401b8006003c01c90b9000e01ec0408541065e161c4728a7b003606cc0b98759028a044c1a58677074100e6001800703a206c401081b7154a02ac52689f90dc235c41e7835d12e616dc1894007800e0d04001800f000e008485c828905de247c015c6f91b760e946764007886e000c213802b015600840db80510f76428414f83f7005a237446b88e110f22b7442b889b007a1a0c35f88470072162c00387fb030a32fc2818ce30771001e01081b70072003c055802d108e162c1418c69058e05044a78007129100f601081b7015642844b98b57083641644ae402b80421eec015802113221c9c565402b800600843d7802b0006005400782ef24b206fc01087af00a222fc14f81b722aa237443c84c31afe017c01e80030512051401382c1012602a41f080a4807b000c012802100fa06dc14f8039005a01448aa88dd10f21ebc0b484c316ae3a4c6bf803d05860784060800f021601bc401884506090086001800f05de00fc01090b900a63b7c55289f91b960f0457c4053801e008401f80cb2172015c2168049800630740538c2501ad0086001803f001e0bbc14480490436032c02980d91bce015400d802119da26640fd816f0696022c5688065004d00860018de705121ca45fb869500420b9a02ac0031bce134c2b986f9116205bc054917f01b5014e00782ef007e0124065821b015626141a0800305120bbc26985731b761be40918ced02de02a40af838701b6193c8bf85ad081a1a54477871102f22b9a024c381000500fe001800f05de01ac85c80570aba2614055803f009247841ee87ff03622a944fc9205149a25fc11c82c100ee292c37083c5024a0d740a682750eb62fd40c680390c0e31dc4d940498006015c85c81d101ba2642023c29f085900fe001800f0156015c85c82ef007e157c8f081b1154a481411c82c1149a1b841ae814d02e2014c5fa403fa3c2000c007803f00ae42e417783dd0ffe06c46b389f9240a08e452682c100ee30f41e78979024a05343ad818d00b225ca01fc003001e015c85c81d1053e10da01bc1f5000500ce1708118801f02ac0238087001e00bc3dd800f013606da017c02500061b8408087bb02a5003e017800f0ec6231c5488ae50006011c043802f012e003c0bd87630fb61b845528679079e00dc04f803309ae00e4147875e806f011c0438097001e05ec017804d09ae0382007c087001e00bc0238037007e1d8c46c88c51436012400781088093000c1ae80d90e5e2a944fc81b10aba2b447fd8a4b09c602bc7b281ef128a24440de8d7105a500fe5938fae806f000c043800f005e011c6b380970dc219e47fd80cb0ec6231453580370aba26140018679154a1e743888b030d2e04346ea81d8806f03641cc867b0cf2096c02683a305c602bc01f802707d20002017c00301a2021c02380d9012e347c013817b010a00bc593800307ee1e142ef835d051a03d45bb8525167a0012017c003008e021c68f80d9004e021408580d1012e05ec370867b170e06ac6e580f5194e2ddc2ae8763118e23144258a6b15b6032c7a28005130a0124017835d00aa1b9c01b8a91032d03460018257008e021c00780d9012e347c0138085062e14941f58763118e2a4406881ab051a19ec1ae8ace81a3000c6e580f71b06284c01f89890a72057485740cf930e1acc48c40bd90e22492058c0e71335027e24185b70f0226944d5895f1b0e2524373827f01c900be017896e812f03642958220810f003c216404995b6286c53580470d0603a40178049129500b62db802c80a717cc75b404984fe02c2017c8f71286030c4b0400f813e1eec04f84d3008e012404b80bd005e1b840078017020a1d8c46c88c706ba2a443c1805312fe021c06f80ce810f000c56889df0e8d014e023800f0ec6231450d8049128a15746ac810705a5003e01786e1012e003c3b188c715222b92007c003013e134c0248097008e00bc0298573010e1b840078ad1116205c403f82cf11b20d7409a828d01ed021e370855d010e05840688782810f30941a785f30ec60f6c462402f8006011c05e8e6f012e012404f8087005e04143b188c701aa05ec06f86791bce0f3c653803901c3058401940df9522058481540d58006011c04b802f0ec623145358049017a041400b809f010e134c05c800f130a215406c89df1bce3114013839901ee17cc509803e805f011c04f80bd010e025c024855d00a600bc06a80d9a40a000a017c003013e15cc0238053017a021c04b804909a6036442a86790cf622c401383cf0356037c01c802f0b5a00ce3b188c714e62bba017c00302e245fc327802f04e61d3c7b28ea901de036c1588134805f00cc017834881bf0d3c17182e11eca1eac01a40d98aba035600781612056034646b898514d62b22007d0a10ec6231c4bf8a91001e1e0a043c4d30e3e0f54477808716522bb205ec097017a1b8406a8763118e25fc54880d10f05035e00184d30ae62c6418a801524b2111c24a814281ab000c05e80970092157404f80470d06) (ReplayFast.packedGroup 6 0xc9c4bd88f9128a25d44bf802501321364329822b05021d5c6c480ac80530014923802102c500460018095000e0964209801101fe092a011c0030d061d8c0b288c515b6008a007c42d001e00a40018005012a015c0698007008e1de47338030801f00a421685ad0006001c58b8095006200e42b384d3007602fc551800f03921ca419c90a70e821264039802680630014001809500ae028408f4029885a000c01880ca80230894023908700d62acc1924003800e478401b81b70006051c35486a7122a25c403e8973005216bc05b4003800e00dc3ba81b7000a00f40288009008a004400185b7152a491a022c03d000a001c01b80510012315c0c381b723c2011c027813b013620043b1835d0fb100f601b81b7008a16dc26d91e1000e0014028800900ae011c01e8b1d11ba017c0434029806e06dc26d91e1000e0014028800900ae005402380291c02014a022c00723c201f44b94037806e02aa01ec00510f21f6c6bf924700be01fa01bc0370c1500d60348006806700140038225007a011c02f8089006a00cc05284d7195e19f201ac035005100de02a91e1000a001c023804500b6021426d85b7006e015c9238b1d118e017c548808788fa026a042cbe11345016e02291e1002a00140038047012200a402b805300be016c6b7805512e5016e8f08007008e005401480530122016c0028057008a025c02a85ad0b6e26ac4568a6d1336156c0428bbf038618640944085a3c20054014867d07ca0fbc003804700a601e414d4045a3c2005402a8005000e019c02d80450802021415680771bb219f2042c015000a001c023808500a602240194085800e005401f8a4c808b478402a806700b6001c1128097002a001402384d30052014c33e805f0112421c0358045135a0e6439f818e808b0f3c003822500aa001492388c714e625cc52d818c8053001c022803f0051016e002805523c200540038047248e231c5398a9112e6016c3c3835d00a639ac33e405b9f5a01568f0800700fa182a027c05d00b501063b188c7152229cc00386b5007a16dc516824f1b02382c02084810ce208cc6e2400181b2019c023854f05ee0e6c05a804f0c36021c1b182ed160e30f400082dd00aa08a2031c063000e01f4084404d800a29ac003804712e625144bf88f912ea243c885809d01f6263440e8785027e0d7404280c480970894023804d04b600740ea8087168e29340258697007e2f241aa409f80ce1c7c1098cc7021a1a52010c02112e5021602f809a810336041ae8bb9013501f600a808d019a2b44039c05d00ed01a601e80ca8083136c034403d807a01143bc8047008203b401e4043844a011c0214033844a011c8438033064900360068006805b001c02387791cce0014684821f03aa109408d82fb005a071202cd247118a2b6c002898511f22514061897480171c7c0ab85df0ace00ec265800a80730014059401b800e006c01c404b81fe3bd40f790ab081a0c8201cc779008e095c063804100ea0214727809e8047001402589af0c0e274a00dc257000e1de40028047003601f4063804100ea009c1aa805d062e46fa006c047044a095c3af4005815600143dd8007000a01440048047001a00e485c81b701821d8c46380730046001c023800d00720014028800900b202045788c911a3e2b7c03b4081801a020400380470072061a011c007000a01440048047001a00e485c81b7067e008c017c02f00e1008e003800d000a011c19f8051001200e485c81b70182032400840038046000a052c2cd0005027e155800281370e5400140978ffe000a049c9290005024607e8002811f1d1c001407980f2000a045cba30005021e6b38002810b327c001408391aa000a03fd01700050096012836c80fb4484001407ba032000a03bd005000501d66f4800280df37ac001406b96f2000a032c9f900050176042800280b3020c00140558566000a029c2bf0005012615d8002808f0a2c001404586de000a01fc371000500d615b8002805b0ac4001402b834e000a00ec1ab000500560d88002801f068c001400d800a1eec0558003000e00140288009036e1e5c14590a123c20034648800f005a1f9c00f842d00e2235c17790b9108e215c3a680150b164964071826317a637a401a83e11de624ec0f3805c801f001402890a1000e00240db800f21721d8c4638a9117f248dc096400f808e000a006d1e1000a0d9c21640058156000c00680070516007401c80c1030e0364065802b000a42e46b38763118e01cc112803f0732096c33c800f066a0632002c0030056481414580831a3e37a4002402b80060a2c185839d1bca1c0c01583a2807f000c11286ef15a20dc407c807f051a34da01ccc53000500360018007003a032c2b984d3007e000c01c8b190516036445888551bd2009c03f828d001a024477a80450d2e1c7c6e490df0eb2360a022c0031bd20a2c5e38696807f2c64305403d8732003a01cc00310aa0e7200ec01d2475003e00182250516003a00ccd231231003e020800f003100ae1cd8626804306644bc401d885a032c02491e08037000c112828b2242010400783990033096c19b801904ba02ea007c0030082087c5b28de90de61072003c00f000e086c02b806712f627d4001800f000e008402b821b0f5e488a003c025001e00e400d82ef0042001c85c803d12ea)) (q (ReplayFast.packedGroup 4 0x2d1c049835f166601ec21884330dc20f4400f400d8006018c005c00f000a002c0db87bb00a2086c00d400b801e0d042138003000a002c850800d0032086c59288d901a600541ae85ad0b6e02e40128003000e004402180ff0df10046001800704b6048437c400d801e0d0400280170006001c0238011020a00342b384d300da2a8c1f6807500de012402e8513011600ac0304011801e001410d800b0682005c001800d0ace132c00880a2801b003400780050436002c00dc0d30b66005691b89c8802316b4069400b801e26141a08003000a356400580190436010401087628017003c1a080031ab226140028017000e00b400d8c570016008a007c003000a001c023800f01b20054046807d012e2934381803f00ee0224008874d04c500460078003002a001c046807d1d42001c0078003011a1b840028067248e231c548878314e60054381807700be011c526807b00ca01f41f2807914aa00a44b98b8f0065003e0028007001e06dc3dd80512142002402b8071000e000c007874d0eea011c684400f8006003c0088031012a001402b816101a500c600880030a1200c46ac842c8063001402c4011885a00d485080050006003c213809500ae034c46c85ad06ba00444b98025800a015c06985c9248e231c45590a111b204740018683000e) (q (ReplayFast.packedGroup 3 0x462b8007036e1eec017400780120044002800f0002315c0058007008e1d8c4638a7315220204004800f017a00140008c570022002c06580410c761d8c4678811118a231c5488a73001a001c023822505ca0132008c00d001e033a004c00b0006036442a8027000e01d4000800f000a0414041808e8003002c00180d9001a00140078683000e027c025821b00121d8c4638a731522004405e80150002005c3c186e10cf20e841e78137049e02c200bc00d02c100560058003001a001c04f80090195004600780050016000c006821b000e027c3b188c71522012c06c804710aa1be46dd8075004e0e6c0788229003a) (ReplayFast.packedGroup 0 0x980ab001a002c0078003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458312 : (runProg 6 (evenMask 217) (s2458312,get4 s2458312 0) p2458312).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h96 h113 h120 h122 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2458312 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3412,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1004,Z1754,Z2390⟩,⟨⟨Z460,Z3718,Z460,Z460⟩,(R u57 Z1231 57),(R u6 Z1924 6),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z625,Z4023,Z625,Z625⟩,Z1391,Z2135,(R u120 Z2790 120)⟩,⟨⟨(R u1 Z802 1),(R (R Z4099 u32 32) u96 96),(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1530 u96 96),Z2276,Z3178⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1051 u69 69),(R Z1796 u67 67),Z2419⟩,⟨⟨(R Z496 u3 3),Z3773,(R Z496 u3 3),(R Z496 u3 3)⟩,Z1275,(R u7 Z1971 7),(R u52 Z2649 52)⟩,⟨⟨(R u70 Z661 70),Z4045,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1424 u96 96),(R Z2166 u122 122),(R u120 Z2834 120)⟩,⟨⟨Z872,Z4116,Z872,Z872⟩,Z1576,Z2323,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3578,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1100 70),(R Z1848 u116 116),(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z527,Z3841,Z527,Z527⟩,(R Z1321 u122 122),Z2005,Z2712⟩,⟨⟨(R u7 Z697 7),Z4062,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1457,Z2205,(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z913,Z4135,Z913,Z913⟩,(R u65 Z1670 65),Z2341,(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨⟨Z424,Z3645,Z424,Z424⟩,(R u71 Z1152 71),Z1890,(R u57 Z2506 57)⟩,⟨⟨Z579,Z3878,Z579,Z579⟩,Z1360,(R u57 Z2076 57),Z2753⟩,⟨⟨Z735,Z4080,Z735,Z735⟩,Z1487,Z2257,Z3052⟩,⟨⟨Z951,Z4155,Z951,Z951⟩,Z1720,Z2367,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3425,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),Z1773,Z2396⟩,⟨⟨(R Z469 u66 66),Z3733,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1246 121),(R u70 Z1940 70),(R u52 Z2600 52)⟩,⟨⟨(R Z632 u69 69),Z4027,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1403,(R Z2142 u58 58),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z824 65),Z4103,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1545,(R Z2297 u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3522,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),Z1800,Z2424⟩,⟨⟨Z506,Z3801,Z506,Z506⟩,(R Z1293 u58 58),(R u7 Z1977 7),(R u52 Z2656 52)⟩,⟨⟨(R u70 Z670 70),Z4049,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1430,Z2170,(R u120 Z2838 120)⟩,⟨⟨Z878,Z4121,Z878,Z878⟩,(R Z1582 u96 96),Z2327,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3589,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1852,(R u128 Z2467 128)⟩,⟨⟨(R Z552 u44 44),Z3860,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1328,(R (R Z2034 u8 8) u56 56),(R Z2724 u61 61)⟩,⟨⟨(R u7 Z704 7),Z4066,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1465,(R Z2217 u123 123),(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z928,Z4140,Z928,Z928⟩,(R u65 Z1681 65),Z2346,Z3318⟩⟩,⟨⟨⟨Z434,Z3661,Z434,Z434⟩,Z1158,(R Z1901 u69 69),(R u52 Z2545 52)⟩,⟨⟨Z599,Z3882,Z599,Z599⟩,(R Z1372 u123 123),(R u57 Z2083 57),Z2770⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4085,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1499,Z2261,(R u121 Z3132 121)⟩,⟨⟨Z979,Z4160,Z979,Z979⟩,Z1725,Z2376,Z3372⟩⟩⟩,⟨⟨⟨⟨Z161,Z3437,Z161,Z161⟩,Z1034,Z1778,Z2409⟩,⟨⟨Z477,Z3746,Z477,Z477⟩,(R u121 Z1255 121),(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z641 6),Z4032,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,Z2150,Z2806⟩,⟨⟨(R Z840 u113 113),Z4107,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1550,(R Z2302 u61 61),(R u128 Z3199 128)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3564,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1076 6),Z1826,Z2430⟩,⟨⟨Z513,Z3817,Z513,Z513⟩,Z1306,(R u71 Z1993 71),(R u52 Z2663 52)⟩,⟨⟨(R u70 Z677 70),Z4053,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1440,(R (R Z2193 u44 44) u59 59),Z2843⟩,⟨⟨Z886,Z4125,Z886,Z886⟩,Z1640,Z2331,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3602,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u7 Z1127 7),(R Z1874 u5 5),(R u57 Z2490 57)⟩,⟨⟨Z561,Z3864,Z561,Z561⟩,(R Z1346 u59 59),(R u120 Z2049 120),Z2736⟩,⟨⟨(R u71 Z720 71),Z4070,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1475,(R Z2222 u123 123),(R u57 Z2926 57)⟩,⟨⟨Z935,Z4145,Z935,Z935⟩,Z1695,Z2357,Z3323⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3690,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u120 Z1202 120),Z1905,(R u52 Z2553 52)⟩,⟨⟨Z609,Z4015,Z609,Z609⟩,Z1377,(R u121 Z2100 121),(R u120 Z2781 120)⟩,⟨⟨Z778,(R (R Z4090 u32 32) u96 96),Z778,Z778⟩,Z1513,Z2265,(R u121 Z3142 121)⟩,⟨⟨Z988,Z4167,Z988,Z988⟩,Z1733,Z2381,Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3446,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1041,Z1786,Z2413⟩,⟨⟨Z484,Z3760,Z484,Z484⟩,(R u121 Z1261 121),Z1952,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u6 Z650 6),Z4037,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,Z2158,Z2823⟩,⟨⟨Z856,Z4112,Z856,Z856⟩,Z1571,Z2307,Z3231⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3570,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1091 70),Z1832,Z2434⟩,⟨⟨(R Z522 u67 67),Z3833,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1317 u122 122),(R u71 Z2000 71),Z2703⟩,⟨⟨(R u7 Z688 7),Z4057,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1453 u61 61),Z2198,Z2847⟩,⟨⟨(R Z896 u66 66),Z4130,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u1 Z1650 1),Z2336,(R u128 Z3296 128)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1142 71),Z1883,(R u57 Z2499 57)⟩,⟨⟨Z575,Z3874,Z575,Z575⟩,Z1353,(R u57 Z2067 57),(R Z2749 u113 113)⟩,⟨⟨(R u71 Z727 71),Z4075,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1479,Z2253,(R u121 Z2940 121)⟩,⟨⟨(R Z945 u67 67),Z4150,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1707,Z2362,Z3331⟩⟩,⟨⟨⟨Z453,Z3710,Z453,Z453⟩,(R u57 Z1223 57),(R u6 Z1915 6),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨Z616,(R (R Z4019 u32 32) u96 96),Z616,Z616⟩,Z1384,(R u121 Z2107 121),Z2785⟩,⟨⟨(R (R Z791 u72 72) u96 96),(R (R Z4094 u32 32) u96 96),(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,Z1525,Z2270,(R u121 Z3149 121)⟩,⟨(R Z1000 u116 116),(R Z1744 u66 66),Z2385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3413,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1013,Z1760,Z2392⟩,⟨⟨Z463,Z3719,Z463,Z463⟩,(R u57 Z1232 57),(R u6 Z1925 6),Z2594⟩,⟨⟨(R Z627 u69 69),Z4024,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1395,(R (R Z2138 u44 44) u58 58),(R u120 Z2791 120)⟩,⟨⟨(R u1 Z804 1),(R (R Z4100 u32 32) u96 96),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),Z2278,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3491,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1053 u69 69),(R Z1797 u67 67),Z2420⟩,⟨⟨Z501,Z3778,Z501,Z501⟩,Z1286,(R u7 Z1973 7),(R u52 Z2650 52)⟩,⟨⟨(R u70 Z664 70),Z4046,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u96 96),(R Z2167 u122 122),(R u120 Z2835 120)⟩,⟨⟨Z873,Z4117,Z873,Z873⟩,Z1578,Z2324,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3579,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1102 70),(R Z1849 u116 116),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,Z1322,Z2011,Z2713⟩,⟨⟨(R u7 Z700 7),Z4063,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1459,Z2209,(R u120 Z2888 120)⟩,⟨⟨Z916,Z4137,Z916,Z916⟩,(R u65 Z1673 65),Z2342,(R u128 (R u120 Z3307 120) 128)⟩⟩,⟨⟨⟨Z425,Z3651,Z425,Z425⟩,(R u71 Z1153 71),Z1892,Z2511⟩,⟨⟨Z580,Z3879,Z580,Z580⟩,Z1365,(R u57 Z2078 57),Z2758⟩,⟨⟨Z739,Z4082,Z739,Z739⟩,Z1488,Z2258,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z954,Z4156,Z954,Z954⟩,Z1721,Z2368,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3427,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),Z1774,Z2398⟩,⟨⟨(R Z471 u66 66),Z3735,(R Z471 u66 66),(R Z471 u66 66)⟩,(R u121 Z1249 121),(R u70 Z1941 70),Z2606⟩,⟨⟨Z633,Z4029,Z633,Z633⟩,Z1404,(R (R Z2143 u44 44) u58 58),Z2796⟩,⟨⟨(R u65 Z826 65),Z4104,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1546,(R Z2299 u61 61),(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3524,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1065 6),(R u52 Z1802 52),Z2425⟩,⟨⟨Z507,Z3803,Z507,Z507⟩,(R Z1294 u58 58),(R u7 Z1978 7),(R u52 Z2657 52)⟩,⟨⟨(R u70 Z673 70),(R (R Z4050 u32 32) u96 96),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1431,Z2183,(R u120 Z2839 120)⟩,⟨⟨Z880,Z4122,Z880,Z880⟩,(R Z1583 u96 96),Z2328,(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1120 7),Z1860,(R u128 Z2469 128)⟩,⟨⟨Z555,Z3861,Z555,Z555⟩,Z1334,Z2038,(R Z2725 u61 61)⟩,⟨⟨(R u7 Z706 7),Z4067,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1466,(R Z2219 u123 123),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z929,Z4141,Z929,Z929⟩,(R u65 Z1684 65),Z2348,Z3319⟩⟩,⟨⟨⟨Z437,Z3663,Z437,Z437⟩,(R (R (R Z1187 u8 8) u32 32) u56 56),(R Z1902 u69 69),Z2547⟩,⟨⟨(R Z601 u5 5),Z3883,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1373 u123 123),(R u121 Z2093 121),Z2771⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4087,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1500,Z2262,(R u121 Z3136 121)⟩,⟨⟨Z980,Z4161,Z980,Z980⟩,Z1727,Z2377,Z3373⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3441,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1035,Z1780,Z2410⟩,⟨⟨Z478,Z3756,Z478,Z478⟩,(R u121 Z1257 121),(R u70 Z1949 70),Z2639⟩,⟨⟨(R u6 Z642 6),Z4033,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,Z2152,Z2817⟩,⟨⟨Z845,Z4108,Z845,Z845⟩,Z1552,Z2304,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3566,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1077 6),Z1827,Z2431⟩,⟨⟨Z516,Z3823,Z516,Z516⟩,Z1307,(R u71 Z1994 71),(R u52 Z2667 52)⟩,⟨⟨(R u70 Z679 70),Z4054,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1450 u61 61),(R (R Z2194 u44 44) u59 59),Z2844⟩,⟨⟨Z889,Z4126,Z889,Z889⟩,(R u1 Z1644 1),Z2332,(R u128 Z3291 128)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3610,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1129 7),(R Z1875 u5 5),(R u57 Z2493 57)⟩,⟨⟨Z563,Z3866,Z563,Z563⟩,(R Z1347 u59 59),(R u120 Z2054 120),Z2742⟩,⟨⟨(R u71 Z721 71),Z4071,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1476,Z2250,(R u57 Z2927 57)⟩,⟨⟨Z937,Z4146,Z937,Z937⟩,Z1698,Z2359,Z3325⟩⟩,⟨⟨⟨Z448,Z3696,Z448,Z448⟩,(R (R Z1210 u72 72) u96 96),(R u6 Z1909 6),(R u52 Z2557 52)⟩,⟨⟨Z610,Z4016,Z610,Z610⟩,Z1378,(R u121 Z2102 121),(R u120 Z2782 120)⟩,⟨⟨(R (R Z786 u72 72) u96 96),(R (R Z4091 u32 32) u96 96),(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1514,Z2267,(R u121 Z3143 121)⟩,⟨Z989,Z1736,Z2382,Z3380⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3454,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1043,Z1789,Z2415⟩,⟨⟨Z490,Z3762,Z490,Z490⟩,Z1263,(R u7 Z1965 7),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z651 6),Z4040,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1421,Z2161,Z2824⟩,⟨⟨Z860,Z4113,Z860,Z860⟩,Z1572,Z2311,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3572,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1836,Z2435⟩,⟨⟨(R Z524 u67 67),Z3835,(R Z524 u67 67),(R Z524 u67 67)⟩,(R Z1318 u122 122),(R u71 Z2002 71),Z2704⟩,⟨⟨(R u7 Z691 7),Z4058,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1454 u61 61),Z2200,Z2849⟩,⟨⟨(R Z897 u66 66),Z4131,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u1 Z1653 1),Z2337,(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3635,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1146 71),Z1884,(R u57 Z2502 57)⟩,⟨⟨Z576,Z3875,Z576,Z576⟩,Z1354,(R u57 Z2070 57),Z2750⟩,⟨⟨(R u71 Z729 71),Z4076,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1480,Z2254,(R u121 Z2941 121)⟩,⟨⟨(R Z947 u67 67),Z4151,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1710,Z2363,Z3333⟩⟩,⟨⟨⟨Z454,Z3713,Z454,Z454⟩,(R u57 Z1225 57),(R u6 Z1918 6),(R (R (R Z2589 u113 113) u116 116) u122 122)⟩,⟨⟨Z618,Z4020,Z618,Z618⟩,Z1385,(R u121 Z2109 121),Z2786⟩,⟨⟨Z792,(R (R Z4095 u32 32) u96 96),Z792,Z792⟩,Z1526,Z2271,(R u121 Z3150 121)⟩,⟨(R Z1001 u116 116),Z1746,Z2387,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3415,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1019,Z1763,Z2393⟩,⟨⟨Z466,Z3722,Z466,Z466⟩,(R u57 Z1234 57),(R u70 Z1935 70),(R u52 Z2595 52)⟩,⟨⟨(R Z628 u69 69),Z4025,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1396 u32 32),(R (R Z2140 u44 44) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z811 1),(R (R Z4101 u32 32) u96 96),(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1533 u96 96),Z2280,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1055 u69 69),(R Z1798 u67 67),Z2421⟩,⟨⟨Z503,Z3787,Z503,Z503⟩,(R Z1291 u58 58),(R u7 Z1974 7),(R u52 Z2651 52)⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1427 u96 96),(R Z2168 u122 122),(R u120 Z2836 120)⟩,⟨⟨Z875,Z4118,Z875,Z875⟩,Z1579,Z2325,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3582,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1103 70),(R Z1850 u116 116),Z2463⟩,⟨⟨(R Z550 u44 44),Z3858,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1323,Z2016,(R Z2721 u61 61)⟩,⟨⟨(R u7 Z701 7),(R (R Z4064 u32 32) u96 96),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1460,Z2211,(R u120 Z2889 120)⟩,⟨⟨Z925,Z4138,Z925,Z925⟩,(R u65 Z1675 65),Z2343,(R u128 (R Z3313 u96 96) 128)⟩⟩,⟨⟨⟨Z431,Z3654,Z431,Z431⟩,(R u71 Z1155 71),Z1895,Z2541⟩,⟨⟨Z590,Z3880,Z590,Z590⟩,(R Z1370 u123 123),(R u57 Z2080 57),Z2761⟩,⟨⟨Z746,Z4083,Z746,Z746⟩,Z1490,Z2259,(R u128 Z3097 128)⟩,⟨⟨Z972,Z4157,Z972,Z972⟩,Z1722,Z2372,Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3430,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1031,Z1775,Z2399⟩,⟨⟨(R Z472 u66 66),Z3737,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u121 Z1251 121),(R u70 Z1944 70),Z2607⟩,⟨⟨(R u6 Z635 6),Z4030,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1405,Z2147,Z2797⟩,⟨⟨(R u65 Z830 65),Z4105,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1547,(R Z2300 u61 61),(R u128 Z3187 128)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3545,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1067 6),(R u52 Z1811 52),Z2427⟩,⟨⟨Z510,Z3806,Z510,Z510⟩,Z1297,(R u71 Z1988 71),(R u52 Z2661 52)⟩,⟨⟨(R u70 Z674 70),Z4051,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1433,Z2185,(R u120 Z2840 120)⟩,⟨⟨Z882,Z4123,Z882,Z882⟩,(R Z1584 u96 96),Z2329,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),Z1866,(R u128 Z2475 128)⟩,⟨⟨Z556,Z3862,Z556,Z556⟩,(R Z1344 u59 59),(R u120 Z2043 120),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z714 71),Z4068,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1468,(R Z2220 u123 123),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z931,Z4142,Z931,Z931⟩,(R Z1687 u113 113),Z2351,Z3320⟩⟩,⟨⟨⟨Z440,Z3670,Z440,Z440⟩,(R u120 Z1193 120),(R Z1903 u69 69),Z2548⟩,⟨⟨(R Z602 u5 5),Z3885,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1374 u123 123),(R u121 Z2096 121),(R Z2776 u56 56)⟩,⟨⟨Z766,Z4088,Z766,Z766⟩,(R Z1502 u32 32),Z2263,(R u121 Z3137 121)⟩,⟨⟨Z982,Z4165,Z982,Z982⟩,Z1730,Z2378,Z3375⟩⟩⟩,⟨⟨⟨⟨Z187,Z3443,Z187,Z187⟩,Z1037,Z1783,Z2411⟩,⟨⟨Z480,Z3758,Z480,Z480⟩,(R u121 Z1258 121),(R u70 Z1950 70),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z644 6),(R (R Z4035 u32 32) u96 96),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,Z2154,Z2820⟩,⟨⟨Z847,Z4110,Z847,Z847⟩,Z1553,Z2305,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3568,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1086 70),Z1829,Z2432⟩,⟨⟨Z519,Z3824,Z519,Z519⟩,Z1309,(R u71 Z1997 71),Z2700⟩,⟨⟨Z682,Z4055,Z682,Z682⟩,(R Z1451 u61 61),(R (R Z2195 u44 44) u59 59),Z2845⟩,⟨⟨(R Z892 u66 66),Z4127,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u1 Z1647 1),Z2334,(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3613,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1130 7),Z1880,(R u57 Z2496 57)⟩,⟨⟨Z567,Z3868,Z567,Z567⟩,(R Z1348 u59 59),(R Z2059 u72 72),(R Z2747 u113 113)⟩,⟨⟨(R u71 Z723 71),Z4072,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1477,Z2251,(R u57 Z2928 57)⟩,⟨⟨Z939,Z4147,Z939,Z939⟩,Z1701,Z2360,Z3327⟩⟩,⟨⟨⟨Z450,Z3707,Z450,Z450⟩,Z1216,(R u6 Z1912 6),(R Z2566 u58 58)⟩,⟨⟨Z612,Z4017,Z612,Z612⟩,Z1379,(R u121 Z2104 121),(R u120 Z2783 120)⟩,⟨⟨(R (R Z789 u72 72) u96 96),(R (R Z4092 u32 32) u96 96),(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1516,Z2268,(R u121 Z3144 121)⟩,⟨Z991,(R Z1741 u66 66),Z2383,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3469,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,(R Z1794 u67 67),Z2416⟩,⟨⟨Z493,Z3763,Z493,Z493⟩,Z1269,(R u7 Z1967 7),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u6 Z653 6),Z4041,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1422 u96 96),(R Z2164 u122 122),(R Z2829 u56 56)⟩,⟨⟨Z863,Z4114,Z863,Z863⟩,Z1573,Z2312,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3574,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1838,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z525 u67 67),Z3837,(R Z525 u67 67),(R Z525 u67 67)⟩,(R Z1319 u122 122),(R u71 Z2003 71),Z2706⟩,⟨⟨(R u7 Z694 7),Z4060,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1455,Z2201,Z2850⟩,⟨⟨Z898,Z4132,Z898,Z898⟩,(R u1 Z1656 1),Z2339,(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨⟨Z417,Z3641,Z417,Z417⟩,(R u71 Z1148 71),Z1886,(R u57 Z2503 57)⟩,⟨⟨Z577,Z3876,Z577,Z577⟩,Z1356,(R u57 Z2072 57),(R Z2751 u113 113)⟩,⟨⟨(R u71 Z730 71),(R (R Z4077 u32 32) u96 96),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,Z2255,(R u121 Z2944 121)⟩,⟨⟨(R Z949 u67 67),Z4152,(R Z949 u67 67),(R Z949 u67 67)⟩,(R Z1716 u2 2),Z2365,Z3335⟩⟩,⟨⟨⟨Z457,Z3715,Z457,Z457⟩,(R u57 Z1226 57),(R u6 Z1921 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z619,Z4021,Z619,Z619⟩,Z1389,Z2117,Z2787⟩,⟨⟨(R u1 Z795 1),(R (R Z4096 u32 32) u96 96),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1528 u96 96),Z2274,Z3155⟩,⟨(R Z1002 u116 116),Z1748,Z2388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3417,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,(R Z1769 u3 3),Z2394⟩,⟨⟨(R Z468 u66 66),Z3724,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1235 57),(R u70 Z1938 70),(R u52 Z2597 52)⟩,⟨⟨(R Z631 u69 69),Z4026,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1400 u32 32),(R (R Z2141 u44 44) u58 58),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z821 65),Z4102,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2283,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3517,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1057,Z1799,Z2422⟩,⟨⟨Z504,Z3789,Z504,Z504⟩,(R Z1292 u58 58),(R u7 Z1976 7),(R u52 Z2655 52)⟩,⟨⟨(R u70 Z668 70),Z4048,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,(R Z2169 u122 122),(R u120 Z2837 120)⟩,⟨⟨Z876,Z4120,Z876,Z876⟩,(R Z1581 u96 96),Z2326,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3583,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1105,(R Z1851 u116 116),(R u128 Z2464 128)⟩,⟨⟨(R Z551 u44 44),Z3859,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1325,Z2022,(R Z2722 u61 61)⟩,⟨⟨(R u7 Z703 7),Z4065,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1462,Z2214,(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,(R u65 Z1679 65),Z2345,Z3317⟩⟩,⟨⟨⟨Z433,Z3656,Z433,Z433⟩,(R u71 Z1156 71),(R Z1900 u69 69),(R u52 Z2544 52)⟩,⟨⟨Z596,Z3881,Z596,Z596⟩,(R Z1371 u123 123),(R u57 Z2081 57),Z2762⟩,⟨⟨Z752,Z4084,Z752,Z752⟩,Z1491,Z2260,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z978,Z4159,Z978,Z978⟩,Z1724,Z2374,Z3353⟩⟩⟩,⟨⟨⟨⟨Z141,Z3434,Z141,Z141⟩,Z1032,Z1777,Z2401⟩,⟨⟨Z474,Z3739,Z474,Z474⟩,(R u121 Z1252 121),(R u70 Z1946 70),Z2613⟩,⟨⟨(R u6 Z638 6),Z4031,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1409,Z2148,Z2804⟩,⟨⟨(R u65 Z832 65),Z4106,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1549,(R Z2301 u61 61),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3563,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1074 6),(R Z1821 u44 44),Z2429⟩,⟨⟨Z512,Z3816,Z512,Z512⟩,Z1298,(R u71 Z1991 71),(R u52 Z2662 52)⟩,⟨⟨(R u70 Z676 70),Z4052,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1434,(R (R Z2191 u44 44) u59 59),(R u120 Z2841 120)⟩,⟨⟨Z884,Z4124,Z884,Z884⟩,(R Z1585 u96 96),Z2330,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3596,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1126 7),Z1869,Z2483⟩,⟨⟨Z557,Z3863,Z557,Z557⟩,(R Z1345 u59 59),(R u120 Z2045 120),Z2730⟩,⟨⟨(R u71 Z717 71),Z4069,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1471,(R Z2221 u123 123),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z933,Z4144,Z933,Z933⟩,Z1693,Z2356,Z3321⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3689,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u120 Z1196 120),(R Z1904 u69 69),Z2551⟩,⟨⟨Z607,Z3886,Z607,Z607⟩,Z1375,(R u121 Z2098 121),(R u120 Z2780 120)⟩,⟨⟨Z772,Z4089,Z772,Z772⟩,Z1512,Z2264,(R u121 Z3138 121)⟩,⟨⟨Z985,Z4166,Z985,Z985⟩,Z1731,Z2379,Z3376⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3445,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1039,Z1784,Z2412⟩,⟨⟨Z481,Z3759,Z481,Z481⟩,(R u121 Z1260 121),(R u70 Z1951 70),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨(R u6 Z647 6),Z4036,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,Z2156,Z2821⟩,⟨⟨Z854,Z4111,Z854,Z854⟩,(R Z1555 u32 32),Z2306,Z3211⟩⟩,⟨⟨⟨Z368,Z3569,Z368,Z368⟩,(R u70 Z1089 70),Z1830,Z2433⟩,⟨⟨(R Z521 u67 67),Z3830,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1312,(R u71 Z1999 71),Z2701⟩,⟨⟨Z686,Z4056,Z686,Z686⟩,(R Z1452 u61 61),(R Z2196 u59 59),Z2846⟩,⟨⟨(R Z894 u66 66),Z4129,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u1 Z1649 1),Z2335,(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3620,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u71 Z1139 71),Z1881,(R u57 Z2497 57)⟩,⟨⟨Z574,Z3873,Z574,Z574⟩,Z1350,Z2064,(R Z2748 u113 113)⟩,⟨⟨(R u71 Z726 71),Z4074,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1478,Z2252,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z942,Z4148,Z942,Z942⟩,Z1704,Z2361,Z3328⟩⟩,⟨⟨⟨Z451,Z3708,Z451,Z451⟩,(R u57 Z1220 57),(R u6 Z1914 6),Z2586⟩,⟨⟨Z613,Z4018,Z613,Z613⟩,Z1383,(R u121 Z2106 121),Z2784⟩,⟨⟨(R (R Z790 u72 72) u96 96),(R (R Z4093 u32 32) u96 96),(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1517,Z2269,(R u121 Z3148 121)⟩,⟨(R Z999 u116 116),(R Z1742 u66 66),Z2384,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3470,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1048,(R Z1795 u67 67),Z2418⟩,⟨⟨(R Z495 u3 3),Z3767,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1272,(R u7 Z1968 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z656,Z4042,Z656,Z656⟩,(R Z1423 u96 96),Z2165,(R u120 Z2833 120)⟩,⟨⟨(R Z868 u2 2),Z4115,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1575,Z2317,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3575,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1097 70),(R Z1846 u116 116),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R Z526 u67 67),Z3840,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1320 u122 122),(R u71 Z2004 71),Z2707⟩,⟨⟨(R u7 Z695 7),Z4061,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1456,Z2203,Z2858⟩,⟨⟨Z907,Z4133,Z907,Z907⟩,(R u1 Z1659 1),Z2340,(R u128 Z3302 128)⟩⟩,⟨⟨⟨Z421,Z3642,Z421,Z421⟩,(R u71 Z1150 71),Z1889,(R u57 Z2505 57)⟩,⟨⟨Z578,Z3877,Z578,Z578⟩,Z1359,(R u57 Z2074 57),(R Z2752 u113 113)⟩,⟨⟨(R u71 Z732 71),Z4079,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,Z2256,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123)⟩,⟨⟨(R Z950 u67 67),Z4153,(R Z950 u67 67),(R Z950 u67 67)⟩,(R Z1718 u2 2),Z2366,Z3337⟩⟩,⟨⟨⟨Z459,Z3716,Z459,Z459⟩,(R u57 Z1229 57),(R u6 Z1923 6),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z622,Z4022,Z622,Z622⟩,Z1390,Z2124,Z2788⟩,⟨⟨(R u1 Z798 1),(R (R Z4097 u32 32) u96 96),(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1529 u96 96),Z2275,Z3158⟩,⟨(R Z1003 u116 116),Z1751,Z2389,Z3390⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458312 ok2458312)
