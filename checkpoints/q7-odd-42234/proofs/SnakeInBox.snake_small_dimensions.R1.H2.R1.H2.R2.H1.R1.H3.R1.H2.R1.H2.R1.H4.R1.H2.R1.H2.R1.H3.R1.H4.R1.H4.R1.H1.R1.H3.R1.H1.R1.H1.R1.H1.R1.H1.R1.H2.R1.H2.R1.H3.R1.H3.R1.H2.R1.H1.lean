import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2263527 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040911055) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 1794139)) (node (node (lf 385055) (lf 8389492828) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 136349643374616) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 140202699612319)) (node (node (lf 2080579607) (lf 3260685) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 8560262142083443769540) (lf 495453140528414790)) (node (node (lf 14832345243) (lf 3162451) (lf 14832345243) (lf 14832345243)) (lf 279256166205636650) (lf 14966972619) (lf 495455339820105770))) (node (node (node (lf 73733) (lf 17248936169) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 9371810785588751483038) (lf 999920078253801626)) (node (node (lf 270353) (lf 69826438225983) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 12885426228) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 6778806307)) (node (node (lf 17593863929864) (lf 3293463) (lf 17593863929864) (lf 17593863929864)) (node (lf 12953460911) (lf 139654889193596) (lf 12953460911) (lf 12953460911)) (lf 129206375243971) (lf 9076870068535266394310)) (node (node (lf 4228112407) (lf 3342701) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 5704933443) (lf 8781713157805590528170))) (node (node (node (lf 1630343) (lf 1153052362329948336) (lf 1630343) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 12482723857) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 141300197728441) (lf 8389369941)) (node (node (lf 5570256915) (lf 1153061708850118846) (lf 5570256915) (lf 5570256915)) (node (lf 4094042157) (lf 128655343566906) (lf 4094042157) (lf 4094042157)) (lf 127007083520195) (lf 8634112179769926238370)) (node (node (lf 50031738740763) (lf 3195179) (lf 50031738740763) (lf 50031738740763)) (lf 12550824099) (lf 6241787981) (lf 66527500509225)) (node (node (lf 4362346527) (lf 10201636888) (lf 4362346527) (lf 4362346527)) (lf 68723839311925) (lf 119311307415701) (lf 16980484331))) (node (node (node (lf 9887797121271134814212) (lf 2023655) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 468400752277372936) (lf 16643981329) (lf 468400752277372936) (lf 468400752277372936)) (lf 5570601027) (lf 1135028616763703452)) (node (node (lf 46732801155093) (lf 3187075) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 126457259802696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 468414498119122952) (lf 130307497681061)) (node (node (lf 981886983818403986) (lf 3350935) (lf 981886983818403986) (lf 981886983818403986)) (lf 4161159190) (lf 1695823) (lf 136904835899561)) (node (node (lf 6644080675) (lf 15301910628) (lf 6644080675) (lf 6644080675)) (lf 1135012671898730668) (lf 135254830153926) (lf 1957999)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078338083) (lf 12482723847) (lf 29140078338083) (lf 29140078338083)) (lf 8523341855) (lf 52232909905947)) (node (node (lf 1302673) (lf 68726725247036) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 102265856147496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412161093) (lf 6376104017)) (node (node (lf 10268893331) (lf 3211535) (lf 10268893331) (lf 10268893331)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 8560262142083443769480) (lf 495453140528185382)) (node (node (lf 12684861589) (lf 3342675) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 16040845519) (lf 131407546245347))) (node (node (node (lf 1122437) (lf 17248936113) (lf 1122437) (lf 1122437)) (node (lf 1026915284114751620) (lf 16643981319) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 35738356260913) (lf 122060489179290)) (node (node (lf 1319057) (lf 69826371108926) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 15301640244) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 7181459523)) (node (node (lf 119307280507017) (lf 3277083) (lf 119307280507017) (lf 119307280507017)) (lf 12953460905) (lf 129207314800843) (lf 9076870068535266164902)) (node (node (lf 10805829783) (lf 3285391) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 12470404363979179180050) (lf 1941613))) (node (node (node (lf 79791760533807327459983364) (lf 811059) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 13422362641) (lf 127005338427555) (lf 127005338427555)) (lf 141300197695665) (lf 68725718556749)) (node (node (lf 12013707411) (lf 141304359002361) (lf 12013707411) (lf 12013707411)) (node (lf 7315365933) (lf 109964048269376) (lf 7315365933) (lf 7315365933)) (lf 13893165251) (lf 55531981545509)) (node (node (lf 87421711769747) (lf 3326251) (lf 87421711769747) (lf 87421711769747)) (lf 33538661834773) (lf 7315628109) (lf 128108608659657)) (node (node (lf 4362346521) (lf 1089588) (lf 4362346521) (lf 4362346521)) (lf 68723570810909) (lf 120960776315028) (lf 130307900350669))) (node (node (node (lf 1286277) (lf 141303956185305) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 17046683665) (lf 92919941079177) (lf 92919941079177)) (lf 6644359235) (lf 6376087631)) (node (node (lf 83418980840616371454885892) (lf 3260675) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449485359) (lf 139651399532616) (lf 7449485359) (lf 7449485359)) (lf 119310502125765) (lf 130307497435301)) (node (node (lf 4093878299) (lf 3342661) (lf 4093878299) (lf 4093878299)) (lf 106115288604825) (lf 7449747535) (lf 15638012073)) (node (node (lf 6644129827) (lf 15704563818) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 135254830006422) (lf 69826438324303)))) (node (node (node (node (lf 1204359) (lf 140203773485231) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 13422362631) (lf 55528894308389) (lf 55528894308389)) (lf 140200686117051) (lf 423388948615217178)) (node (node (lf 1433735) (lf 139104127525053) (lf 1433735) (lf 1433735)) (node (lf 58827026554915) (lf 119858042454056) (lf 58827026554915) (lf 58827026554915)) (lf 97926090784102505085681668) (lf 6308986912)) (node (node (lf 1253401) (lf 3326223) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (lf 58829979639883) (lf 135805726957799)) (node (node (lf 1302559) (lf 3318163) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 5436465225) (lf 130307900334251))) (node (node (node (lf 1105927) (lf 17248919761) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 17046683655) (lf 2751782947) (lf 2751782947)) (lf 35738289045536) (lf 8389369947)) (node (node (lf 1543675923) (lf 141304358887647) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 16912449588) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8412670172895966150788) (lf 15772459235)) (node (node (lf 6789122479188201341064) (lf 3178789) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3959857203) (lf 1053962173398221003) (lf 57731273498697)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 68723839311931) (lf 46734814781461) (lf 68726792478797))) (node (node (node (lf 7379382255801213173892) (lf 2023603) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035923583015338118) (lf 14630469649) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545776) (lf 139103053766869)) (node (node (lf 801725406134829203) (lf 141304358969537) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 12684992683) (lf 126456722931776) (lf 12684992683) (lf 12684992683)) (lf 8486430125394151096454) (lf 486445941139456036)) (node (node (lf 120407060603027) (lf 3260721) (lf 120407060603027) (lf 120407060603027)) (lf 32988906012692) (lf 15906480331) (lf 15638257833)) (node (node (lf 106113677893785) (lf 12885991488) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187757) (lf 16577716441) (lf 16980484325))) (node (node (node (lf 1679517) (lf 1153058410315186392) (lf 1679517) (lf 1679517)) (node (lf 101716168335497) (lf 102264782405656) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 8523603999)) (node (node (lf 117108525703317) (lf 3350935) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (lf 128107668906183) (lf 1044961022799544484)) (node (node (lf 6241394717) (lf 3260743) (lf 6241394717) (lf 6241394717)) (lf 105565532782744) (lf 6375989319) (lf 61030211084363)) (node (node (lf 12013838499) (lf 16912523388) (lf 12013838499) (lf 12013838499)) (lf 69823350956091) (lf 16711885001) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597587) (lf 16040960233) (lf 1597587) (lf 1597587)) (node (lf 88255274414894044026257412) (lf 14630469639) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 140200551866527) (lf 122610379350171)) (node (node (lf 1695919) (lf 1153060608667254972) (lf 1695919) (lf 1695919)) (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 117111478853827) (lf 1859683)) (node (node (lf 18143619751945) (lf 3277077) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751783085) (lf 138554169589866) (lf 106114751783085) (lf 106114751783085)) (lf 12175328519692063703115) (lf 131407143526567)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 14027448521) (lf 131407411765419))) (node (node (node (lf 581639) (lf 17248886961) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 11274616849) (lf 6912548903) (lf 6912548903)) (lf 141300197744829) (lf 51133398294557)) (node (node (lf 1812127763) (lf 140204310388927) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 116560715481146) (lf 3020251173) (lf 3020251173)) (lf 56630151028807) (lf 15504007363)) (node (node (lf 7969822190145161576584) (lf 3211559) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 417827) (lf 5167996997) (lf 57731273269289)) (node (node (lf 14966841503) (lf 1106053) (lf 14966841503) (lf 14966841503)) (lf 68723570860077) (lf 46734747664404) (lf 13429720636300764741676))) (node (node (node (lf 630801) (lf 16712130791) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 15435874321) (lf 26940786663433) (lf 26940786663433)) (lf 9445602263833815416992) (lf 139103053717709)) (node (node (lf 46731190509587) (lf 17249050817) (lf 46731190509587) (lf 46731190509587)) (node (lf 15906250925) (lf 139650862661696) (lf 15906250925) (lf 15906250925)) (lf 44535120453641) (lf 130307766132963)) (node (node (lf 120409073901723) (lf 3277117) (lf 120409073901723) (lf 120409073901723)) (lf 4228276263) (lf 14832738501) (lf 16712016101)) (node (node (lf 1335331) (lf 14228168788) (lf 1335331) (lf 1335331)) (lf 139100906021021) (lf 16577667223) (lf 16980484269))) (node (node (node (lf 385041) (lf 9445854497302006923448) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 119856968712216) (lf 101716168319113) (lf 101716168319113)) (lf 15235375299) (lf 14967070927)) (node (node (lf 954848892909928580) (lf 3260681) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702699) (lf 125358956118106) (lf 11879702699) (lf 11879702699)) (lf 114912455598217) (lf 57731273482279)) (node (node (lf 3394471143134332141588) (lf 3342667) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 1531963) (lf 14027448519) (lf 59930564976683)) (node (node (lf 15235080355) (lf 1187847) (lf 15235080355) (lf 15235080355)) (lf 69823350956079) (lf 119311307448473) (lf 17114718443))))) (node (node (node (node (node (lf 286739) (lf 16040911023) (lf 286739) (lf 286739)) (node (lf 24741763391523) (lf 11275395112) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705583) (lf 52233044189267)) (node (node (lf 647199) (lf 8389492796) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 138548666662936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 17114587343)) (node (node (lf 2080563219) (lf 3293453) (lf 2080563219) (lf 2080563219)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (lf 7969930299079227113608) (lf 495453140528414758)) (node (node (lf 10805813397) (lf 3195219) (lf 10805813397) (lf 10805813397)) (lf 279256166205636634) (lf 16040714443) (lf 495455339819909162))) (node (node (node (lf 172037) (lf 16040927441) (lf 172037) (lf 172037)) (node (lf 125905692598437) (lf 15436144742) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287591070) (lf 122060556427418)) (node (node (lf 401425) (lf 8523726942) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 13422362676) (lf 129204227498147) (lf 129204227498147)) (lf 117111747322053) (lf 7181492323)) (node (node (lf 101715094462613) (lf 3162395) (lf 101715094462613) (lf 101715094462613)) (lf 106114751766697) (lf 129207314784459) (lf 9076870068535266394278)) (node (node (lf 6375596055) (lf 3162479) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 5704933395) (lf 1071986469458493610))) (node (node (node (lf 1122313) (lf 1153052362061512880) (lf 1122313) (lf 1122313)) (node (lf 96218610196643) (lf 12483436602) (lf 96218610196643) (lf 96218610196643)) (lf 106115557105825) (lf 6241820701)) (node (node (lf 3025491222364862709779) (lf 1153061708849987774) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315267629) (lf 136351925076026) (lf 7315267629) (lf 7315267629)) (lf 13893181639) (lf 1876069)) (node (node (lf 50031738707987) (lf 3244331) (lf 50031738707987) (lf 50031738707987)) (lf 12550824083) (lf 7315529805) (lf 13282128667113555558440)) (node (node (lf 35736342732825) (lf 11274616837) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311917) (lf 121510330671253) (lf 15906726093))) (node (node (node (lf 1286289) (lf 2039929) (lf 1286289) (lf 1286289)) (node (lf 468400752277356552) (lf 16644186232) (lf 468400752277356552) (lf 468400752277356552)) (lf 6644342851) (lf 1135028616763637916)) (node (node (lf 46732801187861) (lf 3195139) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 128656283091016) (lf 1433647) (lf 1433647)) (lf 468418346611163144) (lf 125909316706469)) (node (node (lf 1286173) (lf 3178821) (lf 1286173) (lf 1286173)) (lf 3355754518) (lf 5436465227) (lf 128108474212521)) (node (node (lf 2886000675) (lf 15435874309) (lf 2886000675) (lf 2886000675)) (lf 1135012671898730652) (lf 122060287819926) (lf 69826438324327)))) (node (node (node (node (lf 1204357) (lf 131407411994831) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 12483354682) (lf 55528894275619) (lf 55528894275619)) (lf 96114251527134608856825886) (lf 50033349713947)) (node (node (lf 1433745) (lf 141304224653533) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 105564391079976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 6376103969)) (node (node (lf 10671562903) (lf 3244303) (lf 10671562903) (lf 10671562903)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443753096) (lf 495452590436827174)) (node (node (lf 14832345237) (lf 3178845) (lf 14832345237) (lf 14832345237)) (lf 105016045559987) (lf 8781650092566125297862) (lf 131407546245323))) (node (node (node (lf 1220741) (lf 17248919785) (lf 1220741) (lf 1220741)) (node (lf 1026915284316102788) (lf 16644104312) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356260897) (lf 1810525)) (node (node (lf 1450129) (lf 69826371108926) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 15435874356) (lf 129205167055019) (lf 129205167055019)) (lf 7822338331541218279556) (lf 7181459491)) (node (node (lf 119309428007063) (lf 3178785) (lf 119309428007063) (lf 119309428007063)) (lf 7084346957107568115856) (lf 129207314768067) (lf 9076870067985174806694)) (node (node (lf 12819112095) (lf 3309935) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 1744981) (lf 68726792478821))) (node (node (node (lf 79791760605864921497911300) (lf 679987) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 783718705347707014) (lf 13422960712) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197695649) (lf 68725718556701)) (node (node (lf 10403111059) (lf 17249067261) (lf 10403111059) (lf 10403111059)) (node (lf 3984766962290204688420) (lf 116561118134336) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 127007486173379) (lf 59930430971941)) (node (node (lf 102815008792731) (lf 3178801) (lf 102815008792731) (lf 102815008792731)) (lf 29140480991253) (lf 14027432139) (lf 128108608659625)) (node (node (lf 87045020344130017658339344) (lf 12482723845) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 95507501207548606221221916) (lf 118761551593620) (lf 130307900350637))) (node (node (node (lf 1417349) (lf 141303956185273) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 17046839422) (lf 128104447402149) (lf 128104447402149)) (lf 5570650179) (lf 8523604059)) (node (node (lf 86321931657363) (lf 3293443) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 119860995244116) (lf 3154468903) (lf 3154468903)) (lf 128106595147973) (lf 1062977070778040516)) (node (node (lf 6241361947) (lf 3162439) (lf 6241361947) (lf 6241361947)) (lf 136902151184553) (lf 5302214727) (lf 136904835670185)) (node (node (lf 3615787041520735256611) (lf 16643981317) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 4362592315) (lf 14564368585) (lf 69826438324271)))) (node (node (node (node (lf 1335431) (lf 140203773452495) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 13422878792) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117039) (lf 414381199000682522)) (node (node (lf 1695879) (lf 140754468831452) (lf 1695879) (lf 1695879)) (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 51683221176352)) (node (node (lf 18143619768341) (lf 3178773) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 138553901154406) (lf 35737416605737) (lf 35737416605737)) (lf 58829979607107) (lf 131407277777095)) (node (node (lf 2214846491) (lf 3342687) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 5436448841) (lf 130307900137643))) (node (node (node (lf 73735) (lf 17248919729) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 17046757502) (lf 56627600613411) (lf 56627600613411)) (lf 35738154827808) (lf 6241869853)) (node (node (lf 1812111379) (lf 141304358887615) (lf 1812111379) (lf 1812111379)) (node (lf 1053944578930204834) (lf 17046683700) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8412670172896167501956) (lf 15369789635)) (node (node (lf 7969714099905612644488) (lf 3195173) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557187619) (lf 1053962173263995074) (lf 57731273498665)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 33539064504365) (lf 51132995510293) (lf 68726792478765))) (node (node (node (lf 7379454313395251101828) (lf 1859763) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 14630920282) (lf 1384489) (lf 1384489)) (lf 9445602264933595545760) (lf 121510733455517)) (node (node (lf 1220629) (lf 17249067201) (lf 1220629) (lf 1220629)) (node (lf 15906218155) (lf 128655746220096) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 468429893160960036)) (node (node (lf 120409073885339) (lf 3309873) (lf 120409073885339) (lf 120409073885339)) (lf 29140413874196) (lf 14027432133) (lf 136904835915977)) (node (node (lf 725166411895472272) (lf 13422362629) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187741) (lf 14967054487) (lf 15906676941))) (node (node (node (lf 1679533) (lf 1153058410315186360) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 105563317338136) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 69825364451407)) (node (node (lf 702645114753925252) (lf 3178761) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 119310502125705) (lf 1062975421309026468)) (node (node (lf 4093878293) (lf 3342663) (lf 4093878293) (lf 4093878293)) (lf 136352328261800) (lf 7449731143) (lf 61030211084331)) (node (node (lf 15235063971) (lf 17046683653) (lf 15235063971) (lf 15235063971)) (lf 4362592303) (lf 14564270233) (lf 13503584176538449985582)))) (node (node (node (node (lf 1597603) (lf 17248936173) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044227608580) (lf 14630838362) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 864796144299262110) (lf 121510733373595)) (node (node (lf 927837191354318982) (lf 139104060407996) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10994736881380318609451) (lf 138549740404776) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125907571876035) (lf 6913040483)) (node (node (lf 17593863946260) (lf 3211543) (lf 17593863946260) (lf 17593863946260)) (node (lf 11879702701) (lf 139653681234026) (lf 11879702701) (lf 11879702701)) (lf 120410416455883) (lf 127008828350631)) (node (node (lf 2080595991) (lf 3195245) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 14027432137) (lf 129207851638955))) (node (node (node (lf 1122439) (lf 1153052362330144976) (lf 1122439) (lf 1122439)) (node (lf 3154436131) (lf 11275477032) (lf 3154436131) (lf 3154436131)) (lf 106115691389105) (lf 68725718605901)) (node (node (lf 3422740499) (lf 140204310257855) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 119859250413626) (lf 4094009387) (lf 4094009387)) (lf 12027628456416746422278) (lf 15504007331)) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 417811) (lf 6241755211) (lf 66527500738633)) (node (node (lf 8191210140627843104918) (lf 1187845) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860061) (lf 50583239688212) (lf 13429788191944845393964))) (node (node (node (lf 368669) (lf 2040055) (lf 368669) (lf 368669)) (node (lf 216195324652584968) (lf 15436226662) (lf 216195324652584968) (lf 216195324652584968)) (lf 1597507) (lf 139103053717661)) (node (node (lf 46732801122323) (lf 17249018049) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 116561655005256) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 128108474425541)) (node (node (lf 120409073868947) (lf 3162431) (lf 120409073868947) (lf 120409073868947)) (lf 3422871575) (lf 15906480325) (lf 15638241481)) (node (node (lf 2617548835) (lf 14630469637) (lf 2617548835) (lf 2617548835)) (lf 139101174472877) (lf 14966907031) (lf 139104127590605))) (node (node (node (lf 647185) (lf 1153058409375531192) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 125354526933016) (lf 128105521160357) (lf 128105521160357)) (lf 1017924579749298371) (lf 17114587355)) (node (node (lf 954848893111279748) (lf 3178765) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 128107668906181) (lf 61029808365607)) (node (node (lf 10805813403) (lf 3178833) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 14966989007) (lf 61030076801099)) (node (node (lf 12013887651) (lf 1105937) (lf 12013887651) (lf 12013887651)) (lf 69823350956063) (lf 136903762026649) (lf 16040943823))))) (node (node (node (node (node (lf 548883) (lf 17114718415) (lf 548883) (lf 548883)) (node (lf 29139809902627) (lf 425991) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 52233044189259)) (node (node (lf 647215) (lf 8389361724) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 139648178307096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505150531) (lf 17114587295)) (node (node (lf 10256524826167014998022) (lf 3326221) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 8560226109437932765320) (lf 4058752127208773959718)) (node (node (lf 12684894365) (lf 3227987) (lf 12684894365) (lf 12684894365)) (lf 279256166205571098) (lf 14966972615) (lf 486447590205374506))) (node (node (node (lf 303109) (lf 16040927409) (lf 303109) (lf 303109)) (node (lf 774711505958748292) (lf 15704342535) (lf 774711505958748292) (lf 774711505958748292)) (lf 1144019321196232862) (lf 999920078253801626)) (node (node (lf 663569) (lf 8523726910) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 14227767348) (lf 129205167038635) (lf 129205167038635)) (lf 125907840344261) (lf 6913024067)) (node (node (lf 119307817394327) (lf 3195163) (lf 119307817394327) (lf 119307817394327)) (lf 11879686313) (lf 120410416439491) (lf 8781695141208057757862)) (node (node (lf 6375858207) (lf 3211631) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 6107586627) (lf 1062978719843958954))) (node (node (node (lf 40134926082057) (lf 1153051262549885104) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 12885426193) (lf 127004935774371) (lf 127004935774371)) (lf 141300197728433) (lf 8389369933)) (node (node (lf 10134659219) (lf 1153061708313116862) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 138550948364346) (lf 4094009381) (lf 4094009381)) (lf 127007486189767) (lf 59930162520133)) (node (node (lf 10404224882845128286226) (lf 3260715) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 102266595197074) (lf 6241755205) (lf 15638257893)) (node (node (lf 2214830105) (lf 11275378728) (lf 2214830105) (lf 2214830105)) (lf 68723839311901) (lf 120960776315076) (lf 15906726061))) (node (node (node (lf 1417361) (lf 141303956300009) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 16912449553) (lf 97318121824421) (lf 97318121824421)) (lf 5033746499) (lf 1135028616360984732)) (node (node (lf 83417800140907063963435012) (lf 3219847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 136352864600136) (lf 3288719399) (lf 3288719399)) (lf 468418346611146760) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3195205) (lf 2214830107) (lf 2214830107)) (lf 4161060886) (lf 5436465223) (lf 16712016073)) (node (node (lf 3422871587) (lf 15436128358) (lf 3422871587) (lf 3422871587)) (lf 1135011022429847708) (lf 135254830153878) (lf 61030076833871)))) (node (node (node (node (lf 1335429) (lf 131407411994799) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 12885426183) (lf 29140078370853) (lf 29140078370853)) (lf 106115691405487) (lf 423388948615282762)) (node (node (lf 1695889) (lf 141304224653501) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 109962437656616) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 6241787937)) (node (node (lf 10671546515) (lf 3260687) (lf 10671546515) (lf 10671546515)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1663051) (lf 128108608643271)) (node (node (lf 14832607389) (lf 3277149) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 1712209) (lf 131407546245291))) (node (node (node (lf 1351813) (lf 15906709713) (lf 1351813) (lf 1351813)) (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 35738289143856) (lf 6241869909)) (node (node (lf 1712273) (lf 141304358953183) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 15704342580) (lf 129205167022243) (lf 129205167022243)) (lf 8412634141899923931268) (lf 106993846205060452603936802)) (node (node (lf 119309428007061) (lf 3211553) (lf 119309428007061) (lf 119309428007061)) (lf 1466419) (lf 981897982156300482) (lf 1908841)) (node (node (lf 14966595743) (lf 3342703) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 51132995625029) (lf 59930565189709))) (node (node (node (lf 110512261243017) (lf 6577340466) (lf 110512261243017) (lf 110512261243017)) (node (lf 1035920284480454790) (lf 14227767313) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 141300197630113) (lf 105181121517887267174711324)) (node (node (lf 12013723795) (lf 141304359002305) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 119859653066816) (lf 11879686315) (lf 11879686315)) (lf 15503777987) (lf 59930162274341)) (node (node (lf 120407194837147) (lf 3211569) (lf 120407194837147) (lf 120407194837147)) (lf 33538661720085) (lf 13758980293) (lf 16712016103)) (node (node (lf 106113677910173) (lf 12483338298) (lf 106113677910173) (lf 106113677910173)) (lf 95509714830349899919622172) (lf 120960574849172) (lf 139104127639757))) (node (node (node (lf 1679493) (lf 141303956054201) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 3615931174303144902723) (lf 6376087583)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 125358553464916) (lf 4228243499) (lf 4228243499)) (lf 119311039013063) (lf 1062977070778040484)) (node (node (lf 2214830101) (lf 3211591) (lf 2214830101) (lf 2214830101)) (lf 136902151184537) (lf 6375989323) (lf 9150634525732254580904)) (node (node (lf 11208532131) (lf 16644087928) (lf 11208532131) (lf 11208532131)) (lf 35738356244527) (lf 16711885013) (lf 69826438291535)))) (node (node (node (node (lf 1597575) (lf 140203773452463) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 14227767303) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 140200686117023) (lf 423388398255423514)) (node (node (lf 1433759) (lf 140754468831420) (lf 1433759) (lf 1433759)) (node (lf 58827831861283) (lf 126455112319016) (lf 58827831861283) (lf 58827831861283)) (lf 97926681115943859833552900) (lf 6308888608)) (node (node (lf 13745439023113) (lf 3195157) (lf 13745439023113) (lf 13745439023113)) (node (lf 11215841098488869093392) (lf 139653412798566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12175256455500821782594) (lf 135805324288167)) (node (node (lf 2214846487) (lf 3309923) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 12396576851988690042896) (lf 131407411962059))) (node (node (node (lf 188423) (lf 15906513073) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 10200743953) (lf 3154452519) (lf 3154452519)) (lf 106115691421881) (lf 51133398294605)) (node (node (lf 3422724115) (lf 141304358756543) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 105565599039546) (lf 1417261) (lf 1417261)) (lf 1630279) (lf 15369789603)) (node (node (lf 7969822190145161576596) (lf 3227941) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3557187603) (lf 1679437) (lf 66527500755017)) (node (node (lf 12819095703) (lf 1105925) (lf 12819095703) (lf 12819095703)) (lf 33539064504349) (lf 50583239802948) (lf 68726792429645))) (node (node (node (lf 237585) (lf 16510632114) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 15301640209) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595480224) (lf 139103053766861)) (node (node (lf 29138736029715) (lf 17249050873) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 136352327729216) (lf 11879686309) (lf 11879686309)) (lf 44535120453701) (lf 486444291670442020)) (node (node (lf 102815008776339) (lf 3178813) (lf 102815008776339) (lf 102815008776339)) (lf 270245118056103956) (lf 14832771277) (lf 136904835915945)) (node (node (lf 864779649745649808) (lf 13422862408) (lf 864779649745649808) (lf 864779649745649808)) (lf 139101174472891) (lf 16577667271) (lf 15906676909))) (node (node (node (lf 918828892453732484) (lf 1153058410315055288) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 109961363914776) (lf 101716705222821) (lf 101716705222821)) (lf 13624729795) (lf 69825364451359)) (node (node (lf 7822122132367603810436) (lf 3211529) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 119311039013061) (lf 1062977070777794724)) (node (node (lf 6241361941) (lf 3162443) (lf 6241361941) (lf 6241361941)) (lf 136352328261784) (lf 7449862223) (lf 59930565173323)) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (lf 4362592287) (lf 16711884953) (lf 13503584176538181550126)))) (node (node (node (node (lf 873787397950718084) (lf 16040960209) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 15301640199) (lf 95119098552483) (lf 95119098552483)) (lf 1144019871287689390) (lf 122610245001371)) (node (node (lf 1187857) (lf 1153060608667254972) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 139649252048936) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 7181475939)) (node (node (lf 13745371906056) (lf 3227927) (lf 13745371906056) (lf 13745371906056)) (node (lf 106114751783081) (lf 138555109113976) (lf 106114751783081) (lf 106114751783081)) (lf 129206509478091) (lf 135805726941351)) (node (node (lf 4228112411) (lf 3244397) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 941365585509941392) (lf 1071986469458690250))) (node (node (node (lf 1237127) (lf 1153052362330144944) (lf 1237127) (lf 1237127)) (node (lf 6912532515) (lf 426001) (lf 6912532515) (lf 6912532515)) (lf 141300197744825) (lf 68725718605853)) (node (node (lf 5570224147) (lf 140203773386943) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 125356808634426) (lf 7315234859) (lf 7315234859)) (lf 12027736546106338197510) (lf 15772442819)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 7315497035) (lf 66527500738601)) (node (node (lf 1318945) (lf 1089553) (lf 1318945) (lf 1318945)) (lf 35738221977645) (lf 121510599237829) (lf 13429788191944442740780))) (node (node (node (lf 630813) (lf 17114783975) (lf 630813) (lf 630813)) (node (lf 468400752277372964) (lf 15704342545) (lf 468400752277372964) (lf 468400752277372964)) (lf 4765294659) (lf 1135028616763703500)) (node (node (lf 29139004497941) (lf 1157564759124410560) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 119860189937736) (lf 15906218149) (lf 15906218149)) (lf 468418346611163204) (lf 128108474425509)) (node (node (lf 837756402579759250) (lf 3211583) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228177943) (lf 15906611405) (lf 15638241449)) (node (node (lf 2885984291) (lf 14630821978) (lf 2885984291) (lf 2885984291)) (lf 139101174472861) (lf 16577716375) (lf 139104127590573))) (node (node (node (lf 385031) (lf 2072701) (lf 385031) (lf 385031)) (node (lf 128105521225897) (lf 126454038577176) (lf 128105521225897) (lf 128105521225897)) (lf 1613893) (lf 14967070879)) (node (node (lf 1237015) (lf 3195149) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 128107668971721) (lf 56631493189671)) (node (node (lf 10537361557) (lf 3211601) (lf 10537361557) (lf 10537361557)) (lf 34638576115739) (lf 16040730831) (lf 61030076801067)) (node (node (lf 15235113123) (lf 1187975) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 136903761928345) (lf 16040943791))))) (node (node (node (node (node (lf 548899) (lf 17114718383) (lf 548899) (lf 548899)) (node (lf 55528088969251) (lf 1105972) (lf 55528088969251) (lf 55528088969251)) (lf 8523341871) (lf 51133398278171)) (node (node (lf 9961593105864873607174) (lf 68726725247036) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 11274715176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 1144036915530023070)) (node (node (lf 87421443301523) (lf 3162383) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 8560262138234951729288) (lf 468430992672604198)) (node (node (lf 14832378013) (lf 3277139) (lf 14832378013) (lf 14832378013)) (lf 270248416591036442) (lf 16040714439) (lf 495454789460115498))) (node (node (node (lf 565253) (lf 17248936145) (lf 565253) (lf 565253)) (node (lf 1026913085091496068) (lf 15704580202) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1581121) (lf 120960977551514)) (node (node (lf 1187977) (lf 8523595838) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 14630469684) (lf 102816082649251) (lf 102816082649251)) (lf 125908377215173) (lf 6913024035)) (node (node (lf 101715094462601) (lf 3244315) (lf 101715094462601) (lf 101715094462601)) (lf 12953460909) (lf 129206509461699) (lf 9076843046387410583718)) (node (node (lf 10805829787) (lf 3244399) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 6107586579) (lf 1071985919098699946))) (node (node (node (lf 79790579942186610048679940) (lf 811091) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338443943) (lf 12886089792) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728417) (lf 8389369885)) (node (node (lf 10403094675) (lf 1148553160883421374) (lf 10403094675) (lf 10403094675)) (node (lf 7315234853) (lf 139650460008506) (lf 7315234853) (lf 7315234853)) (lf 15503794375) (lf 59930162520101)) (node (node (lf 10404368998033204142098) (lf 3309867) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 33538661834789) (lf 7315497029) (lf 136904835916005)) (node (node (lf 4362346525) (lf 425989) (lf 4362346525) (lf 4362346525)) (lf 68723570810925) (lf 990910679573102740) (lf 139104127639781))) (node (node (node (lf 1679505) (lf 136905775456473) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 16912621692) (lf 101716168335525) (lf 101716168335525)) (lf 5570617411) (lf 1826911)) (node (node (lf 83418980732527781374738436) (lf 3227907) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228259887) (lf 138551887888456) (lf 4228259887) (lf 4228259887)) (lf 114912455614661) (lf 128108474179749)) (node (node (lf 1946378261) (lf 3227973) (lf 1946378261) (lf 1946378261)) (lf 34088216215574) (lf 6376005711) (lf 16712016041)) (node (node (lf 6644097059) (lf 15704342533) (lf 6644097059) (lf 6644097059)) (lf 1135012671898615964) (lf 135254427353238) (lf 61030076833839)))) (node (node (node (node (lf 1597573) (lf 140203773485263) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 12886007872) (lf 55528357437477) (lf 55528357437477)) (lf 106115691405471) (lf 423388948615282714)) (node (node (lf 1302663) (lf 141304224522429) (lf 1302663) (lf 1302663)) (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 6308986960)) (node (node (lf 711652314142883974) (lf 3293455) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 128108608643239)) (node (node (lf 8117414157133615939732) (lf 3277151) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 5436465229) (lf 130307900334283))) (node (node (node (lf 1613957) (lf 15906709681) (lf 1613957) (lf 1613957)) (node (lf 25841275035683) (lf 16912539772) (lf 25841275035683) (lf 25841275035683)) (lf 35738289143840) (lf 6241869901)) (node (node (lf 1204243) (lf 141304358953151) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 16643981364) (lf 837765199746654370) (lf 837765199746654370)) (lf 8412670170696942895236) (lf 15504023779)) (node (node (lf 119309428072601) (lf 3277089) (lf 119309428072601) (lf 119309428072601)) (lf 434227) (lf 1053955576194228418) (lf 66527500755045)) (node (node (lf 10671579287) (lf 3252619) (lf 10671579287) (lf 10671579287)) (lf 35738222026781) (lf 51132995624981) (lf 59930565189677))) (node (node (node (lf 6198790635083801870468) (lf 2023651) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1035923583082487942) (lf 14228267092) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7121298999747529801888) (lf 121510733455565)) (node (node (lf 12013756563) (lf 17249067257) (lf 12013756563) (lf 12013756563)) (node (lf 11611234469) (lf 125357211287616) (lf 11611234469) (lf 11611234469)) (lf 15503843527) (lf 486445941139456068)) (node (node (lf 102814874558611) (lf 3244337) (lf 102814874558611) (lf 102814874558611)) (lf 32988906012708) (lf 14832738507) (lf 15638257865)) (node (node (lf 106113677910169) (lf 12885426181) (lf 106113677910169) (lf 106113677910169)) (lf 95509714816837451367415836) (lf 14967054535) (lf 139104127639725))) (node (node (node (lf 1417373) (lf 136904835801273) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 10200973336) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 8523604047)) (node (node (lf 117108525670547) (lf 3326211) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (lf 114912455614601) (lf 8707908163813707907236)) (node (node (lf 4093911069) (lf 3227975) (lf 4093911069) (lf 4093911069)) (lf 136901614182553) (lf 7449731147) (lf 1925227)) (node (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (lf 35738356244511) (lf 14564368537) (lf 69826438291503)))) (node (node (node (node (lf 1335443) (lf 9372022478413690945710) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 14228185172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140200551866543) (lf 122610379350219)) (node (node (lf 1695903) (lf 140754468700348) (lf 1695903) (lf 1695903)) (node (lf 10994520702001000833058) (lf 128654135607336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 112713432342723) (lf 6174670880)) (node (node (lf 18143619768329) (lf 3227925) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681342992) (lf 136355146301546) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 12175328513094859710530) (lf 131407143526599)) (node (node (lf 4228128799) (lf 3178857) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 14027448525) (lf 131407411962027))) (node (node (node (lf 319495) (lf 17248886993) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 10201735192) (lf 56628003282983) (lf 56628003282983)) (lf 106115691421873) (lf 68725718605909)) (node (node (lf 5570207763) (lf 140204310388959) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 109963645616186) (lf 3288703019) (lf 3288703019)) (lf 56629748359235) (lf 15772475619)) (node (node (lf 7969822186296669536392) (lf 3309861) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 483379) (lf 5436448843) (lf 66527500754985)) (node (node (lf 14966579351) (lf 1089543) (lf 14966579351) (lf 14966579351)) (lf 68723570860085) (lf 50583239802900) (lf 68726792429613))) (node (node (node (lf 368657) (lf 17114800375) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 15302008932) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933327044768) (lf 139103053766813)) (node (node (lf 46730922074131) (lf 141304224751809) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 138551351017536) (lf 12685025453) (lf 12685025453)) (lf 40136939708425) (lf 486445941139210276)) (node (node (lf 120407194820755) (lf 3195197) (lf 120407194820755) (lf 120407194820755)) (lf 32988905898004) (lf 15906513101) (lf 128108608430249)) (node (node (lf 864779649745617040) (lf 14227767301) (lf 864779649745617040) (lf 864779649745617040)) (lf 139100906021037) (lf 14564253847) (lf 16980484301))) (node (node (node (lf 253969) (lf 1121531562716496056) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 116558433779736) (lf 97318121808009) (lf 97318121808009)) (lf 15235342531) (lf 12913288357382577569822)) (node (node (lf 954846693886673028) (lf 3227913) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4058562945784431853606) (lf 139652204838996) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 128107132035269) (lf 1892455)) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (lf 136351858360472) (lf 14027448523) (lf 59930565173291)) (node (node (lf 12013854883) (lf 139271) (lf 12013854883) (lf 12013854883)) (lf 8523358271) (lf 136903762026697) (lf 16040943847)))) (node (node (node (node (lf 1089541) (lf 16040960177) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 15301927012) (lf 125905424130211) (lf 125905424130211)) (lf 1144019871287689374) (lf 122060556427466)) (node (node (lf 139273) (lf 2089087) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 12482723892) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 6778806339)) (node (node (lf 17593863946248) (lf 3277079) (lf 17593863946248) (lf 17593863946248)) (node (lf 11879702697) (lf 139654620758136) (lf 11879702697) (lf 11879702697)) (lf 120410282221763) (lf 131407143297191)) (node (node (lf 6375596059) (lf 3309933) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 6107603027) (lf 1071986469458690218))) (node (node (node (lf 1368199) (lf 1071986469257216176) (lf 1368199) (lf 1368199)) (node (lf 6912598055) (lf 1187892) (lf 6912598055) (lf 6912598055)) (lf 106115557171377) (lf 6241820749)) (node (node (lf 3422773267) (lf 1153061708850118878) (lf 3422773267) (lf 3422773267)) (node (lf 3288703013) (lf 126456320278586) (lf 3288703013) (lf 3288703013)) (lf 13490512067) (lf 15772442787)) (node (node (lf 50031738724379) (lf 3162411) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 5436448837) (lf 57731139051561)) (node (node (lf 2214846489) (lf 1187973) (lf 2214846489) (lf 2214846489)) (lf 35738221977629) (lf 121510599237781) (lf 15906726117))) (node (node (node (lf 630829) (lf 2089207) (lf 630829) (lf 630829)) (node (lf 468396903785332744) (lf 15704662122) (lf 468396903785332744) (lf 468396903785332744)) (lf 5033730115) (lf 995415378645057692)) (node (node (lf 46731190542357) (lf 3162371) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 125357748158536) (lf 15906349229) (lf 15906349229)) (lf 360328107062231048) (lf 130307497681093)) (node (node (lf 981871590655615122) (lf 3309887) (lf 981871590655615122) (lf 981871590655615122)) (lf 4161159206) (lf 8707854109071898132676) (lf 136904835899593)) (node (node (lf 3422855203) (lf 15301640197) (lf 3422855203) (lf 3422855203)) (lf 864795044787617948) (lf 16577519767) (lf 9298226494919463764140))) (node (node (node (lf 647175) (lf 68726792364093) (lf 647175) (lf 647175)) (node (lf 128105521160329) (lf 128653061865496) (lf 128105521160329) (lf 128105521160329)) (lf 46734143692867) (lf 140202699612367)) (node (node (lf 1677910035) (lf 3244301) (lf 1677910035) (lf 1677910035)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 119311039013001) (lf 61029808136231)) (node (node (lf 12684861595) (lf 3342673) (lf 12684861595) (lf 12684861595)) (lf 2287666513556575436826) (lf 13893198023) (lf 495455339820105802)) (node (node (lf 8338730055520019054755) (lf 10201653272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 1117012018828214424) (lf 17114718439))))))
set_option maxRecDepth 524288 in
private def p2263527 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x237e4fc89bb013a212c2d3800911be238447d893100c20854672c0dd06a13356525885f096a293c66a85e9025617fa670c72f0e62298c66cc5f114951c1652f869d0d9e297c34e820108fa1c14525848d149e120405580a719b20a0411687030fc21f8c3f387e519ca29aa66cca5f0d3a080423e87051496123452785ed09021b0c05680ab00ce019467087e10fc61f9c3f2884114d61f7c66c8ce58bde217c51b88c107d23392673c3ab085d33964fc89bb013a0d7c1b281df067604045954cd98fca33641f48ce506d228fc51b832f19c60d8266cc7e314d6217c66c4ce58bde0dd2670c7010e06135c25c85ef146e338c6708a3e99c727e44dd809d01fe04045ba4ce1865e27e44dd809d06c2047c08e819701aa2dd2382c0ad0156029c3b48843050a14143f0822d096a1c1266fc2850fc23376116870299b70cc41d5834e99b31f8466bc8cb11812ebe05680ab11962eba66ac48d0cf6294c669c59f19a318b42da4ccf91f60182666c70114b5332e46c84549987199c3358cc29993104422a4cc781c216da662c73b196d330e30f8a5299830cd45a3c8e1168d32fe3d48844997b0f044424cbb81c20d4265cc505149532de24686ce996b229445385750ce232ce04387f1121e26444d54975936225d21f1c4710a9a12c21f0c3e300de0f825fdc8d919622f643eb8bfa9963225c44a865b187532be066810e97b30f745ec4cad8aae154c3754cab900609243914ca9970614b2637c4cf18dd329e2ac84aa994b2184651c01b099a1c843938803049532862ac84b0993f200c4214c9d8ffe296a64dc03d008217a264cc06500ce02b43ef8844992f2ba439f8b0c992332343ed87dd1921325635786f0992732343ec87d719232d5403a8c8f87ba225a646c893112a0f6c5aa4c8b808a0482644c5ed15ed321e6428ae10e7e2a52642c7310e662a32641c5e509da17a2640c1a9036a11525aac65716a931fe2c18577108531f64028599108531ee2f785e6972f200c5cb4c798e9e1c8a63bc4a1003931d63338c5e984b061c2ae8c2498e70ca42284c7186120a22637c8010e4131b63d486ea98d7279c3d589de8e371c6c2f44c6985b601d2633c3f71149319634c822d0e45318e3fc8b8c98c30f045e84c5f87ee229a62acc5513c5255e4d9895698bb1ac442a4c5b82b6034262cc6511135315e5f689c69853159c6144c07804e008c6034c5597aa277a488c08711e22442629c3b707053146429879e989f212c2dc4c4d88de134238dc71b10a9312e3f688a2989307240904c4782b60e9a622c7d300e9310e33388a698831efc41f4c3f894e1baa61ec7d7108930ee3eb8c2498731a6c3804c378d361c1a61ac6831867204c45f4c318d5e30be263872097bb23045ee88c2985b0c1c04d4c2b8cde1a54614c5691145309e3b38872984b1f6403a4c2390b62e7a610c76510e11c2e3f1870a983f128c2e249239362248a60ec3a9085d306e0dc84229833229c2ba88a4982f0ea444b4c158cf6188a609c683013530460438147121224964d98924981f0ec44424c0d8cf2302e294862898131f7403a4c078c8216ea602c85b18071d54600c36b10e52ffe33388a297fb1ffc4604bfb8cb2224a5fcc32908ad2fde2f6887697eb17b443a4bf38bda21c25f8c74d10e12fbe2f8887097db00940118ba697d70dac3b38bbc97d319ac4534be78cce17925f2c67d0bd12f8e194845897c314ac3144bcf86d62f3a5efc3d911352f76342880701352f6e33388aa97b30f6c03a4bbd90b62ef25eac69b17a92f5e194828297ab009c01286d297a719ec2f44bd18c6222125e7c32905112f3625c8700927726bc49d4bcb919a224a5e4c331178f00940118352978b131c5d84bc3894e142a5e0c74710e12efe3e38894977b236c4394bbb898e1c9a5dcc0250042098a5dbc90b176b26bc4b74bb38d4621325d8c5eb0bcd2ebe3ff8842975b009c01084e10aca13925d5c861098e17c42f34945935225125d4c331076e0d3a5d3c32f06a52e9624686d297471a6c3684ba18b3e21325c1c54f17052e7e2f685e4973b1bc4376855b0faa01d25cdc6f10dda156c2554b8f8b0e2e3a5ccc2ad0f4d2e5e400809a972b1fdc3d34b9390b221525c8c69d0f561dfa5c7c30b01352e3642b88cf117d2e2e35d801c9713054c0ad81591712007415082a700ea146c04d4b8982a6056428f852500ea0a7404d4b878a560ab400e4b858d3a1e1a5c1c55111252e061c9862296ff0a741d14b7d8832105c04d4b7b8d6a21525bcc80516ef232c45f4b75847a08fc595cb2b00112dce1a78b7184021bca5b7c85f08321a144634b6d81a60d4a5b5c18d07412da61d081b90c452d9e0ad862296cb103c1d04b63891a16d25b0c23906bd2d7e2ae879c96bb0e8442888c096b7217435b885496b3213c3ce4b5791c6002259dc00904262cea5aac65500e92d4e1ec87cc96a30d041a1801c969f1e7c3d382df0aa201d25a6c5f30bcd2d2e4848b4980c2239447e4b4791be00225a2c6bd0a561e925a1c7a716831af435f801c967f038c59ec0091677018446f89b111f52ce648389b112f51f363e787cd00e92cde2948b358cfe187a599c40111492cc61e08882965f131c2f04b2d8a4a11ea595c08711c626cc4844b299212021a593c47308e21e72592c15d001601d2591c02b018e05f40ae808900e9) (ReplayFast.packedGroup 6 0x1c0c380868f0d2215940e381c1047208fc51d80870ed21d744838a4b14ae238426a859311f6355c3674cf380c6019c33d86631196351c3d487d114ae361c5318cf30cce18ac05480a71aee291c6c08d51146e04e409d80fd01a628fc197836106a210ac3484cf38e0a33ca6c0cd7700c6019c33d86630fa2295c6c38a631196351c52f869d0f52294c6ba885f0cce18ac05680a71b0235cc5d787e114b61cbc38086cf096a11f428485e70b96292c07e812301a6135c08e8a369b03291c3d4885f13f226ec04e872d0d9e11f42e583730ed2292c2408d510d1e1a4451b85910382048c51f85e71b161d446c08b7514b5362e19a85a71099361e03180670cf6198c4658d471aea217c2f688711032361a6c4c47d0b95361e52f885f10e21d3452d86a30ece28ec39688c107d208e46c085e701fa0d926c2cd5b10a9360e1088ba29b03296c6bfc4b50e0d35de033867b00c6198c4658d4714be294c42f80ad015602a46bf8d731082230439687a911221f441f4841108b2295c521869d1aee296c3a88a3b1a261b426bbc33714ae1a746c08369146e28fc6bb87e506be0d8442685a519c536065b08a3a9aff19ec529806300ce198c4658d4714be02b405580a90fc222f43ff845708aa296c44883d50d4621145218a3f0e5a35dc6becd1f147535de198872d13f226ec04e876906d2292c51b87030e02213425b84b90b4e338c5ba83ff06c135d603380631aea19ec32f4d759ac2293c333806700c629ac32f86170c3235d43e080ad015635dc6bdcd4110811e5e3cb83a69aef35dc3e0808b00ca223c41087a30f3a07f442982af074235e61f488a69aef1f0405680ab1ae61f8442288d9148e0fdc4544d7594be29ac31589f91376027445188a70fc20bd43f487e314b635c45318691032e021c48388e111f635cc39687450e9e295c525869d19f212345d28cc50b760b1c0b680609ae702b40558843111620fa6b8c0ad015623546b7c74d108535b63d486ce9ad717c443b4d6981c20d4a5f8c85b17e1359e108834e9acb1f0440b4d638d6e1e726b0c06700c619926afc065137e07c41124d5d865e21326adc01700321b026accd250e0d355e3d78060971727f44df86b91715355642188450ffe1f4452d872f14ad354e44884549aa307243484d4f875222126a6c50b1495352e19783509a9311e42964d47815a02ac3fc87c1108135163f0883e9a871f843804d418fc2228a69fc6510c3d33de3d58cf711aa299a07ac0f5146e17d45318a5f0e0a03d451b85ef149e1a742f98d3d949634ee39d8ba49a730ea444d4cf58e0a33d2679ca5f0d3a1b0c368872d0e5e33ca699c85f10a932e605680a70e5a1cfc65c40f594be1a7438280f51a66298c67accf50da934ce07a870514be1a7436886d50e7a1cbc39d847d1476296c4a48a4a9a5314bc30f40f59a52044452f808d00ce018c4df87a90f56299c69988d9148e072444d862b0b7e197c34880f50cce00640638d378a5e18a269ac3f117d134ce69487a914be1eac44a8a669a63232c44a4bd390be2f4a697c3f11a5b07242174d2b9196224a694c3a901a61c141ab8a3e9a4f02ac053872d0e7a0a2c51d4d25847228ea691c7e30e01348619b83609a3f08e43814d1d87d2100422a83d51485346e3f187029a3318ac2e64d1786be09542164d1589161b3a382c7051476344e1088a3e9a231eac687c641110134363d48d0b91b22272684c7a91135341e3d588829a0b08e43834d0381fe0472680c641110d33fe3218cfd8b42168c59e4cfb87d60d8267cc69d0f5a123c3674cf7815a02ac65f4cf399e2296a38dc8d511251c1610080ab014e1c1452d871b14c61d54142828b045a0dac5238a3f065e33ca67ac5f10bda292c2468a4e99e71b0c6788a6b16af0fdc1af471b8e0a296c10080ab014e022c032871b0ea20a1411682450562297c361875119e229ac05680ab01160224033806516962d5c523842307ee0d7c452832d066e1f84521883f10861f7c446839e96af03f43a8869d0d86019c4df886116ae1b3c39d8a4b0bd6131c4a485e90962199c23988a30fc21c825abc0ad01561ea43d5884511b2299a5a5cce906c5238e4d988e2929302b40538757098e1412472c8e5090e2d5a478c1c711db2d2c043471b84021c1452d80ab014e1d441428a5f0d8633c4535822d0d9a1a7405680ab11da23c43f0884311b2291c1fb8c5f06be0d94333832d01fa218438d48f18f021dfc45188a516660ae40ee82ed052e117c29c866f0cd6252428a88f112f123b652f86cd0d3a1b0c4dd80ad01560274033806514ce1f7c44088830c8e20fc2a282c50fc201843c088a51666240c0ee82ed052e23b44a34cf1815a02ac03380650ffe2ebc677c7df107d33ae16282bf0865338619783608e0b080452f869d19c21c1451f820b042633ac53587e313f226ec05580a7013a1c0c380822d050a1da452584b70972228c45282f1034a021c48488e511c625044bb8009066a100442682970b4e33b63c387810a7a1452675c8cb11a6299c5238cdd8f562cc266ac7e318cd237e0e083f508611c1637b820114be1a7405680ab014e02340458ce10e0a1ea43d587af0f5a21044228a670fc2205c3b38769112a224c46f8cdd0501237e1d48a4b19c2094c34e87030e02076c25b8cd50ca217bc5298a3711be2134674c32f147d)) (q (ReplayFast.packedGroup 6 0xe8452183370712229c1af819f01721bec5ba85a1109935ce5358da7148e0fdc6b94da794d6236468e8d729acb17646d68a6b09aa35942f085e901fa38546d386f713f202740468067114a0d941b087e105e608b419b8cb50e56290c3b78db11715369e6d68a6b0bb213546b285e10bd203f470a808b011201944df89fd14b635cc447888b11b2291c2118cd5114a0d8452f87e1066e37645218b41021238126b9ca5b14d637f44524d659b5a387c2ec8a6b09aa022c0468d730fc2205c3e08da71aca2364710cc67148d369e52d84b513fa023439687010d3235d4599885509a2369c5214d7394b612d42ec8d730e5a388444587d11bfa30e452b4e218e5a296c25a80ad0156022c03289bf13fa023442088d9148e335452f8dd90d321af438384d11b2f08e46cb4dd990aa1e743cf852b03f6376270fc5d909aa022c03289bf13fa023403384cd1c3e21545a88e110c5214bc3e087f70f3e07ec1574e1f8e1a1c5c6b94dad8bb2135404680670c56217c6d686511196351c6a98ccd149e230c6e58a5b07d21f846c587010e0612d42f085e91c3a03f411680ab014e02244fe810f04720d842f9812b1476212c525828916c61d7452b4e1b81fa17a26d6c85f0bb21354044806313fa023403386651c3636b43f087ff1b161fe452d8701096a17842f485ef021e387600c80cb1a6d36b626a8dac9c37378c70d8a5a9bc71cbc39a8a57149617ac6f14e1b89aa1ffc6d6cdad1b9538663cd83a69c2f214c2ec808b00ca26fc4fe83e91c2e29ac20083f71486291c1ea83a1073e056c0fe8b410561385e1f48e129c2b0fa405580a908020fdc5218a4707aa113c0958e049c2713546d688c29c2302240318e0f819e0572706c0e10b75382e4308019099a043c2f44e098fc21e7a703c369089d381604489fd1bff043c6578ded81960e826f0c1c90d2d176603180670bb2197a6e1c861165d17666e18a571bda176452984d5137e019c6f08ccd14d619ac43085e1099a131c25685cb01a6228c3f08d730ea228ec51f8df9865e37ce1088352999b232c3ff8ccc9bc337b45298de11be6217c6fc8a6a9bc337b46f08a529be7296c6f68a5309aa37fc53588bf0fc237ca701c4d10032006c23b8e01868a21526f9cdf314c6370c52b869b0e5e176426a8701096a17826ffc66b114637f605680ab0fc21f8c42087c114bd37e633588a718be34745234df39bda370c52b85d909aa37cc6fc8a6b10ae21c445f8767103228ec44a83a9147e37ee1088d7c9bf337b4529866b1be637dc4514d65815a02ac045808d1ae6359442248e18e5a23826fbc0ad01561f844208d710f8237d652d87e314bd347605580a91a3937ce46a8dec9be302b405587a90f5620fc3fb8a5e9bdf09143914ded80c6019c3314dc380c6019c6e186629bd7011412f4de38e5a1cd46f14de98fc222926f3c7470e4537963af8bc29bc72f0c5254dc394a6370c6f0c8cb11b229ac5238dd58cd6317a6e1cdd51b852f0e05680a71785370e05680ab1b8537665a882ae9bab1f845298dd50ff237626efc75b187d37763e880ad015623546edc759108937563f08a531baa1ffc6ecca6b1baf19ac4514dd594be1f443f085d909aa02b4055808b011a296c40b86a31196211439687011ba712d46e8c85f0bc1373e23e85b49b9b0fc44524dcb90be22fa6e4c3a91129370634e86d09b7f242c0434db78e5a36da6ddc7450dd536de421873519391766529806300ce197c33185ef0bb1333642e88be8bb3176466685ed14c535563e88d309aa702b4055872d1aa933366a98a6b09aa232c2f5885f149617a445f8dbb096a1f843ff8d8b1999354e51b866b015a02ac054862b0d22228c45381c90fc20fa452388d91aa517662f785d91b6e29ac3358a370c5636fc46c8dc09b7f02244fe862b1b7e371e65788549aa7354c4204dc38fa221026dfca6b146e02244fe810f002e032c6df8dc31486371620088a69b87214c1d083d51b8335445234dbf90a6022c0448065084610941ea83a5112a1e441584d2181fa34826dec3e906c136ee3968735175e296a6dbc4d51b6e36b46dcc85f118536de1f48db581fa36ce6708a3e9b4b369452d4db18032056c69b4daf9b4e2d426d6c8cb11a6299c523862b1b5732f451f4da981fa0d826d3c52b168a0e743144da58d5e295a6d1c7990a5d36861d48d9f8c5622126cec3b7110922de45b879c9b371e746ccc8530741365e3b48a3a9b2b08e41b14d8f94be1fe44204d8b8ffe1fe452d86a314bd35d63a7875b14b61a6c52b4bf590b62fd226acd8b09aa35d45338a6b0cce18ac6c74d938d3634126c8c08913fa048c062810e9b1f02ac05488a718be0fa45238d4f08a9362e26a86671b16298c46d8a6b18be291a6c5c4d5011a022434386190c2e35d45338a6b0cce18ac43188dd1b1610f4220808b00ca228c45388810fc210043d48a4307420e8c42983410f3a0ac26c6c0ad014e1cb439e850b094e295a6c5c4d51aea299c53586670c5602ac05488a7110a36261f483a9089d361e3d488809a9b02b4053872d0e7635326bacd75011a022432886869b0311545234d7d865e0d3a6bbc3e91181355e25a8d4299e7034c6c444d580c6019c33d86630cce18ac05680ab1196351c679884510821f843ff8d7714b6297c26a8a4691c31d9c6be44d58d461cb44fc89bb013a) (ReplayFast.packedGroup 6 0x38be6b38a0297e72c94448818d0c56334c21b8807100a33d41ef8bf30d0a026c00989b91426286c1128bd917f6156450b859f1bfa2d8c50f4dfd8eb21bd25f9c85b119e33d44028807065e0ea44618435082a21cc04d87591406359c50f4b2590b6233c67a8437065e34ac16f87d10fae206443885f517e619ec4618623036205fc5924cd390b6233c67a8437100a0cbc3b3887310e20dac1b785f11c76392416f88910fa20f7c0bf8c1517e7218c43e8bf30ff21ffc6fe8cd3160a2be47218b0699a71ffc2468e2f19a62bea724c893108a0634722c2d707bd38ee40e8e3a886f33d4467885b1b9623043418685086e391443885f108360bf4723c83d10861f5c2ce4e45919e33d442d88c11b961a0c34284370cf61d343ac87650ece20b41d4841b05fa210444887c11c2638f41978e419c822c145838aed15f2390e3518ba09c83359c71fce2515222e845474e3d8bda1722416c82d1c77167471cc555112510de20983db07ba10dc04d89b9187601d44498e378aaa210267ac8cf0bb234ac3d48ddd14ae351c52f869d10b628fc71b881919ea21c271bcddd14ae02b405588cf1ae2210c52d872d0ece360c51d4e3581362df4719c685118538be69587a90ffe1fe47128dfd1c531cc465b4dfd875232ec53a4bf39bfa201c40287ff1c5234ac40c8e1310be2fcc42f8a2b0136172471785cc9c6328ac04d4e2f811e17ac3428c4d1c5b230c715c1b50bd138a63ff8807100a2bcc50b89d910be026c6958685103230ec461887107b206d42f88e039c0617a2713c01900363802712c69b0d3a2c3a711c17f0c4d387e4d889069c2f0cc44264e1588e214ba709c02b031230ea6fec8cb119e2c726f2c02b005e17326ecc1890b9217b45574dc78e9e37c24d1c9b1134536d66668a6a9b670cc41a74d819192215c45f4d6190ae233c4384c41815a02ac3fb8c4098ef17dc6f24b41873a2152389c809117d176626a808913fa31dc531885b0e2617d42ec85e91b8e13545a08c7714c6216c2ec85e901fa385c6d945d998ee298c38985f11682216c4fe808d0bb211dc6b045d998ee298c5a085d910b613544df89fd10aa36043148e1107320e745a883931c26133452d8db50f822d126daca6b18ee298c5a080ab0152297c3f188d508aa38826c0cb4118ee298c42d87130be227f404684751ac3387c268471398ee298c5a085d910b613540458089137e27f404680670bca17846c088c91186372c43a8d6108361c4c42a83991b6a2d42389cb4118ee298c6c088c910b6135404689fd1b961784438871308ee37626c0cd8114d536d623a86289b0313542ec8c7714c6216c5a08651149e17946c08a4707ee36d26ecc76509a1360604489fd011a019c46b8875147e0db41b58a37021e32bc51d80e11c3a21543588df914ad35861b68435021e32bc44a8e1d0f1221525a0cb4118ee298c03180670bda19925a0ca670c56358451f8b411b0236745214d9188020d826c0c62b0bb231dc53184d510b617942f080ab015226fc4fe8b5108ea11bc31485cb07260e646c8844f197a291a5a0c62b0bb231dc5318a6709aa216c2f28d610bc226fc4fe808d1b02042442a8b8b168211dc2688a5f1bca370e52b8daf8f5622026d6c8db17e1360651f832f10b6179407e80ab014e022c0448065137e27f40468067021e032c06285cb1b5a29ac1b0808d00ce36026d6c85b0bca032c00c80170bc2215470e86290d621adc3ca84ad045209446e584eb050a23441b888769b030fa42008a431b620e9c42a8d658f3618a263bcd6518ed35662f58dc298ef36b45358a670c5631dc05680ab0152220444287a9075221043f088a507d20fdc6c04cb5815a02ac3d48841108a1fdc3a28daf14bd31de533806300ce31dc3328dad14d618ac4408cb51ab2290a65ac7a90dee27e405680ab013a100419b8b3306be1f84179883f196a1d146d7c7ab14ad35663d488610bb2022c03289bf13fa356452b87ab1be2297c41086b71bb135d61f48da89ab326fc4fe86af0e8a215437584a116a131de6d68a6b14ce176426a8063137e27f4033862b14b635641f483f70802291c52186651bc6220444287a9075231dc6fe8a571c2a35d434c86a310aa36bc52f4e15811601944df89fd0fc21f8c52f86b11bb137f616483a90802290c1fb8a47080e10241f489f9013a26ec34d87b51aea1fb44508087121226cc47e80611b4f05bc3484d75815602a422787030e0208e425a8a3b0bd20da47024c778f52176452d80ab014e022c03289bf13fa213c42883a1073e186c0ad8c7714ae1a6c3d58a5f0f3a0ab43f0882104a21c0c11c8a3b04520a1263bca5b14d6022c4df89fd011a35d440b8821055a31dc3754d75815a02ac41f879d0eba297c51d8d738d461f8c68f4d599b6603f4533806300ce35cc332884f14b636b453585d909aa02b405589fd011a18ac6f18881114a1ea43f087e3107e297c3ce879f0c3614ac6d385bf0bc612d426887691aea35626d3c851137e27f40688b871486367451f4d7394b636b45358a670bb21354045806500c626fc4fe808d00ce18ac2f485e50cca17ac2688477110222943d487e10fc6376452f4d659b5a29ac2ec808b011219445278d65109e21444308a5b1b4e291c21183f719aa297c3e08d73111e36cc2ec89f9013a26ec45287e10fda1e743cf861b051a))) (q (q (ReplayFast.packedGroup 6 0x115c6388e7a9bff0ca46ff46ef91621bba73bc22d06c539ce1d18341056137fe576844d15de1d5c2638a17149e234c57b8c711bfe39cc57a8e770752111c6838e650fee2bc273bc757098e113c742886110a61c9c63785e9048e06b404d4e7390c2293c1ea8e8510a61c842f48e718fc22ffa6ffca4f142e11345778c710eae39c457a8dff1cca113c3fb83a91a0e2bc2738c3d51bfe113a638c8610eae131c2f9804d0512142412385e70bc2042c2bd809a889b39c47398763154a0cbc2268c7118e538d611e86a70e0531c652789d907520f541e983d1069e2bd403a8201094a220c3d486f49827217c46088c31cf21a0c0268e35063a31c2226c32908991bbe42f8c12889b1d8c552832f089a285c5268a15149e27644698af71d120ea41e9844707a239dc1a78c451cca01d411682010fc2129438186990ddd11362f9804d026e04e4069844d06a608041454e73949e276473983290ed2114465fc3a907aa0f4c1e88af500ea166c65f88829d1739ac1d04e7990be230446185890d0a38d418e84511cf2115a43cc85b0ed617c443c4e739ce62bb4738876911a62bdc1948e8a9d1b1f8c4514e8b91b22bd450b8a4d142a293c4ec8e8907520f4c22383d1110a341c03a8e650c5618c457887e115d62ffc291861e9d13134c742844f10a22d440de84bf185617a433388a3114e1a5434887ef0812150459cc5951672021a609cb6f1826231a743c2ad073d3a161d08e6b089d39d625f85e69ce72bb473889d9009a39d42f9804d027211347428af30ed20a24145822d04021a6c72384b51ce53a1642d8e818ed621da738c0fd1ce21d8c552832f1d020d8c116832908a20a0c1d48e8384020d3a740c763154a0cbc07e8e8114ee0d8c1168e7706520a242278043037a047a6b5c85b1ad53a0655287630be601341978363045a0a24143844d04022db409d4e7f90b621da73ecb5109361baa73bc3a9088a39da73dc1a91cf30f4c0e94e7586521da4228828b05120f440f682289ce32bb47388af70d3603f450b8a4f13b239d453b83290ed239e40de81a903a6047c087806f0086005c114828a9cf31da41948e65089e1f841d48703114a2a9411683591cef0d3c10082829bff06a42238dfe9bdb0d0c6f64e7595da1a6c50b89d90be6013408483290ed20a2c144820103da007425f8e738a0e11f43694e7190be285c52788d31cdf23044618683100e38d2736c67b118d39ae0d3817b03a5309e46d8c269cd31d844394e678a4e11ea732ca4f13b2115c22788d907520f4c1e88af5110601d43d4859b107d398e62288449cc3053c1d04e5f894a1baa5a7c3a7073e05fc5a74c458faa31124b5c9b112d5397636886d70d3e124272dc33708020e0a72cc651112e2e7e311861f05be05fc5c18074883f06d40dc8b9e883b107c04a841c9b4f191c6d388849ca7196c32c807484f718b43358d5084f309ec13c850a9c9b01c403983de9c8f1cbc3834e3f95820ec45694b9b9736376601786f099eb155c2ce482d8d3632da21bc437140e20b264dc6a30e052f7619b8b7d87d60d7a592c32d10a920b642d8e5d19ea233c5ee885b1cba233c5f98cf51936201c17e8e470ece10dc7268aab19ea216c72e843716fa2a7c4678cf517e6216c72e8e4d086e2c941f48b7d1936201c17e8e471ca620b44208863066e39643e089c51c7e30ec658818d1bb1396611c83e906bd326e67a885b1cba326c04d4e538eb22c1455e8e03152538ee10f86ec9c5f12346684e03866e2d82669c2010da1326e467885b0d0a06d467a8e5d16fa39345f98e02964b216c72e8cf5119e19ec46188bf18c6326c403809b036206d431186290bd2195466944379c9a216c72e88cf17e633d421b867b118622fc64d8b7d100e396404d44379c9a233c5f9885b086e38bc71d8013002a26e450f87590fa221cc43888931a6217b40c68ca7164a0f5c32f8dfd0aaa089413a88449c77216c72e8cf5119e2f7472684371c5e216c72e88cf17e633d45be8e3b164a17b42fa88971a6218ac3e88af915da29ec728c59f198d393642d8e5d19ea233c3ff8ccd17e21d3446086850b9e1ca4616c03f185910de42d8e5d19ea233c3e087f91a62230421b838d16fa1e8c00a8ca89c5f216c72e88cf19ea39342f688711ca238ec3b383a91cae0cbc7178e349c9b216c72e88cf19ea39347298e57900e105c4604e53865e394c71a4e4d90b639744678bf319ea2c9472688971a621d9c2ae859d1cae396a72ec68316f1396e1978e5301361a144618e59836a380a729ce251ca5395e18f88071085393671d85ed119e2fcc5928d310f821ea442d8e4d0ffe33343a688c10b9e1c8439486bb1cab00fc183824a9c9b0cbc6438e4c9ca7286c5d08a169c77233c5f98b251a621f443e087a9112e18ac67a885b17e221c439687671032372c460867b0d061a147288e3b0136284c50d8a1f1c82285a71dc413065e38ec726ce251c9939466588e4f805600bc2e54e4d9c7e392e10886d09c83167c5b14e3b957a2b3c1d583311c812fce42d85f118412c9621b8807100a1fe467a88cf10b62c945f9867b0caa230c64d809b036206d431485e919a711d42974bf3964a22440c68cd310b6233c67a8437100a201c19783a917e601cc03582db1c7600547178a1f0eb237f443885bd194d38ee42d809b0d0a230c0da8b9f0cbd) (ReplayFast.packedGroup 6 0x1eac3a140f791b22bd419487e106ba1cb450b8a4f13b225bc5778e7d0f523b44742836908962204315863115d6054c1d0818f068603da742c6b7089e07440bd8e850746214415589649cfb1adc41f8c510b36166415282ab00ea026c4b2814b10a20e824b7c8d315ee236c579832906ba1cb4397896f15d9259639187211d2613142608e7c92171f243ce854d0dd523ee0d983a086bb3b0c52789d906523b4c194835d15b625941b48a77154a23ec4854ed395ea0f5422a8c25912a309444b4ed18f861f1403a4ecf854a0e7a766c17511093ace267858a92cb242c761835d15b629344eb8a15149e2764194845108ae0ea41ea83d307a206f45528af500ea0cbc4b2834f110614d41638eb91d8222946158eb29c3f387c0434ec585a60ac2485caf712163b0e1ae8adb0652234c46c8af715ea3b141b48a77154a23ee47d8ec1065e3ae41298a4d13ae285476688a51146101c3378087121226cc47e89331d863b2444283c700c2150c2a3869709ca045c08c836306a6076c10b4ecd865e3ae44b28ecd0cde15a42b9868f09c621fc08c83509d9b0cbc75d87e10f523b0452689d7142a021c484890f1366264447e89ab1d863b2457688850eba0f1c41f80610b1a151c3d8868f09ba1fc445086ff06bd23ee75c8a4d13ae285475e88fb1362241c76688a51146101c33780869d9b275c5268ebd11f626c44838881065e3ae450a87e112ca3aec34680870fda15cc3f48aef09c62bc43a888610d6e045c73b87229d8b234c57b88d915ea3ae41948a4d13ae285476288a51146101c3378087121226cc47e8aa5065e3b0475e8ec9110a0f1c03083a90a86113c765c1bd0d2d3b26322887f00c23b1e163834e9d8b234c57b88d915ea0d7456d8eb90652109c52689d7142a2a941978ebb1d8225940de844f0752220c4428351069e191434682c700c223ec48089b11352241c4978087039615cc08c84e292cb3b041978ebb0fc23ae41298a4d13ae285461580871212241c4d989b111fa25944798ebd0f523b0c576875d107e163434a86971142191443f849506c20d4408a8046892b138c272845d09293b0e3da87b700c13b063238ebf8792221275ec88311020f241e3864500c13aee17a82f306bd3ae62048eb78ce2229a75ac0dd07920d42759c40711d93ac674186f49d5b05d41a84e7d81362d4473e4eab821a06ea73ece7d0741240e030899112053aa642386ce9cfb055400e4e798c622baa2abc83d0aae210a226c1ad08ad112607e836286bb11341b48aa50892242c57b832f1cfa0d7457787570652131c65f8861149e2edc4298727045a39e2737ce1b06c50d76226836908920d7442883290ed2293c65f8bb686bb39f4129844d06d22a9422483290ed20d726ccc4670e010d762698cbf1c6a242c57b832f06ba366265fca4f13b232fa1aeca77142e29344eb8a15149e276422a8bb7037a2d4422d8e6f06ba2292745c69b15d939f62268369154a11244858af7065e293c3f08e7d15de131c3ab88610e521c8413688530d6e1abc421883d0aae2edc1ea83d10fbd39f63f084d3149a275c3f18af106521da441e87a90f7e1f045768af50d363aa44264e6f823e046c02580d511ea238e4718008976f3a2c22a490b942e293c42f8e6e8ddf217c460444992162bb43b1844d0882112450b8a4f13b22edc377884f10a2217c1d0839f15ee39f445186671bae2bac0a98b89188a187c37584a50cc939f650b8a4f13b2375c5758b891146199c30f888b16aa0b3c37646ef889a0da453b8aa5089211044858aed0ec62edc19784d304a629344eb8a150dde2bbc4698af711462294338866f080e021c6cc890706ba26c4479804b023a03545ba86a50e0237fe233884c9b330d8c38480fd096a37fa618c6670bd11bbe3b184c70d5e1c9c11682470ddd2ede5db886110be2bbc4b78af6976f1f844698af712de30c4577496f8fc2285c52789d90fc62bc435887bf0f3e0a9441f82ab0b36166403a809b029639f41d0490b92162a9419784d3149a2854430885f15de2bdc34d896f0e0608fc45186710cde021c5db8eae92df242c42f8af710c22bbc2268aa508821124197876911b23aac57a490b8ed21134552844108920cbc1b484d3142e293450a88d311b22bdc57a8ead114a228c6eb84070812199c3378aeb010e242c4d7896f1d5e2bbc26385e901fa37b41b1810f045a05646cc87269d5f1a6c380884d08ce12ea756c4d3149a275c3f08eab15de131c39086990d6e213457887ab1d513aae3f084d3142e29344eb8a15149e276434d87ed0fde1f8c4268af11d521ea43da87b7107e166c2cc8c5105560a9404d80750322058c4764c5198a20e7a754c88311021b3c1e483c70c8a1184753c061092223fc4b3c9af12cd3a9617382e506bd3a8e155839e9d430ea474fc0d306a13a764d989649d370f5444a4e99818e05f407c4e9783de08a274ac04d02613a4e0fb81f5073d3a4642986b10d6a3a3e158839e9d1318c44404e7b8c561a42638cb5109821c82609c7e1118d113650b8a4f089a2bbc263875710c231c435787270e422a9411682470fc20cbc3778c1315ee39e61b180fd1bff2ffc2f446ef942e293c1b180fd0bd21bbc5ff8af698e3113457784c710c2293c6ff8c710bce17a42f9832908a2115c1e981ad03a531c66ff8a4f142e1134577832908a2)) (q (ReplayFast.packedGroup 6 0xc5a5cac6b717290c560518314839702840e540e78046039a074c02301d108660128218842b009410a421b804a086a10bc025042d090601b8240897700e425d44bd807212f2249c0270925124601384908093008402440478042011a2cac0a50b29012e010804a81cb008c0724e858ebe35aa73ec2cf1d2d107e42d841e9cd7235c74d4cf5815a33d2620c745188131360208c4c9a8f232c6a34ca7805e329a650c02f194132be01e8cae978b21845e244d180821342257c02f095d014e01d80528b3b02b42ce40f3805603ca07cc02b01f10cae055832a83af02a40eb404f8076013a028c03b00a1074e05481d2971f01045c7410f807a043a127c03f049d092e01f824a895700bc25540fb805603ea115c02d0455075605481d4849b00fc1264251807e0942258c02f096112b601784ac896700bc2594229805a08a2113c02d044d089601682249cd302a47354e6580563a6270ac54d1c290f8e01783e29cc71d8443b4cbf831a199443cc07307cd03de43c80f710c22bba3a1c04d027103de3a180f6980714a430f4b978a521e9247ec6790c3d21e607b8a17149e1034207809b13b223f443c8329172e1d4442185990af215ec3948721048a1ae4601801d0bd2178408485fe98e3133c3954c6f987622525a1c7c111292596294879c9213074422c49078b1215ec421457d907a15f442248fd81ee104457b83e9114a03dc46c8af510f21d445278a17081e103404d8c6f01ee104457b8a4d13ae285435b8af10fd63ae44cb8aa490f303dc577874388222bdc50b8a4f081a103c04d83e913b2229445387e10fc619ac5788aeb0a5230341cd815b16850d76294858a81ef0ca43a18adb10f22bbc430874315b621e4577896506ba1cb450b8a4f13b203dc47e8af30e762bb44008b970d5e2a94197890707520f4c1e8834f188a01d410088450aa61bd2483ca4f13b211540e68c45108a32b42ce48fd81ee1d0c56d887918062bba07bc74315b621e4577896501ee285c52689d7142a293c3ff87f7172e236457b8af103222bd445288a3080e19bc0438909136623f45528ebd1d82241a43cc35d0e5a293c4ec87350e622bcc576832906d6236c7348451109e0f4c1e88075188a32b44224743865221e43a1835d0e5a32fa43cc32910f21d0c4b28455142e293c5cb8c81035a21845dbc4c70bd11d0e43c86f709a6259407b835d11a623643fb8af715ea2bc445288a3080e19bc3a14b51880e229243cc35d0e5a293c4ec8aef18e22d441e983d100ea21e4579872f0652166c7318aec90f30dac43c4b5198e22bbc4b2835d0e5a285c52789d91cca2bcc397832915da11441b48bb710a611441b484551cd62edc1d18341060a2d443c68ec49ccb0dac6394c7195de25941ae872d149e276446d8af30e5e206c5768c7107520f4c1e88aa500ea0cbc2528eb098e32bbc1ae88db15e61cbc576896510361cb450b8a4f13b231c44278b5098e30d7446d8af311a62bbc3978aed12ca206c3968a17149e27645a888530d6a1ac4359839f003a0c146f688170b12161c2f44b8784460a2a5a8c6eb0dda2d44252822300e925961ae872d149e25945c38adb18e22bbc6028af30e762bb4194883d0d5e210c67a8e6190c231ba638c35d0e5a293c4ec87350e622bcc5768329107a0dac62283d308a12e1e1948b8707a2293c4ec83d300ea25941ae872d0aad30be4308c2e970f0ca44b280f706ba1cb450b8a4f13b211441b5836915e62e1c6388bb6970f11543968aef0e5e20f457687bf15e21a8c73e4965865225925a8c6eb0dda126c10f8b511cc200724b2c0f706ba1cb450b8a4f13b2236c579896515b61cec39a8aed15de234c3578af71146199c3358aeb10c231bc3918721170e091c12284cd088e026c00e81591d552e1e50b8a4f13b2228c3358aeb10c231bc3918721048e133404d8b5102b20e824b2c35d0e5a259422084471cc925964698af7170e236457a86f709a603dc1ae872d142e293c4ec88a51146101c337874310c22bc435b8723048e25925c4c86110a92e1e4698af711b62bcc07b835d142e29344eb8a15149e2764577872f11b22bb457a8aa5065e3b0445288a31d72101c337866b010e2bac48489b311fa3af476487a9110a0f1c03087b115e21ac4628879d170e2e241a183a09cfb293c4ec87a9188a05ec1d1828d0f0103de19480f692df05ec22940f781ee1f841ae872d149e27644b783d307a2155c03a4b5d90ba23024b7c0f70fc20d743968a4f13b2114422a836b15e625bc56d873b15da155c41e88430fa231143d48af5030e05ec2ce8577110218c43138aea92df276450b835d0e5a1f8407b845106d62bcc1b4896f15ee2d746388a4f176d31c6429885118e12d763f0872d15de1f8c397883d15e21efc576496f88aa293c7358b5c81ef1f841ae872d149e276419488db15e603dc1d483d30882111c1e88aa500ea0cbc4b78adb0e762bb4622883f0aa63ac24b7c7e11cc903de4698af711b22bd446d8af306521f841ae872d149a275c50a8a4f01ee134c39a873b15de2bb43578aa5065e3ae475d899712de2bc24cbcec10fd2021c48489b311fa241c75e496f8f7e1e7441f85770a961672483c7b30f62018207bcadb11b22bd44698af706ba03dc57887e30fd61fa43a1c253149a275c50a8aa51d72021c4848907136626c447e89971d7a) (q (ReplayFast.packedGroup 6 0x18ac7c48e4887db0cc453589f507da129c2f585cb1f16034c72983510fba37221f6ca9d14d627d457483ed17f62b621f6c33114d228c44f985ab0756336c1f68351040a2a145a385ef12263e2c073862b038e1a427dcc58d10813ede0df8e1f12c53ed635787451f423ec63a28fb09f6717bc2e24fb18d5e29ac3e88f9f0dda2b647d7c20119b53eb63178fab8b261a3a7d4c1bd08a93e9e1f888a69f4b36cc10086ec9f47080437a4fa19ab22f146178589036e1a1a7cfc6af1bb21f4473086eb1f3212a44228bd9064e394c44e4f9d8de21bac16e82249f371f4441d4f99995a16727c5cf8b0b913e5e1d98f95841a0d3a7c9c5ed10b63e463ac88709f1b1f1c7c68e5311253e3e2d385a502822caa7c6c7dd0d62225416d82d10de61e7c3d284a10b0632a27c5c5c501a61b941a883a911393e262c6868e9f071ac43e3879d112622545c18f829f0f10047964f858d621f1c44988950dd615647c1c18d0cbd3e060708f7f8c5a16da1f6c1c9075634b450d86910d2a0fb41f783130c6618bc2c888ec9efb0c444764f7b8eb21bb27bcc36d10f53dde09f8f669eeb1abc3a388590e413dce4e48a3f17f53dc6250847a9edf1abc3754f6d8af216727b5c6d116521eb45a44f69880a100c4764f6781ce23a448c4f658e9a21ca7aac8591ea90b2e10783ad06260a3c1654f638e5a1b427b0c14316793d262fd8f489ebf245c47f4f5d8a92333a7adc9f514d62c6c7a28ad89eb326ac3f84f5787d62b627aac75310e13d4e05280a10d293d167a2865b0cb21f345ec88949ea3294c00a8011002626227a7c9db143229445488f4d84223cf27a5c493001225a27a4c36d10e93d1e42b88c29e6b3cd40a242cb8f5e0b2a7a2c893112e0f743e64f43923a36fa7a0c1cb11de24ba79fc00912e53cf6198884d06a636cc34f86a101c6036c1d98b47199e3cee31f8f39891e16d279bc69b10993cd64928b289e6718b442685b70c1e183434f86a10d1e02cc2b18b2a9e631a44615863f11d93cbe1d58a2a9e5b0cdc1af4f2b853e1e8a794c5cb08de179a793c63115fd3c96341868500293c8e2bd85850a113c8677c84770bcd3c7e1568b4e9e3b2b045698f1b87d60e0a78cc4f509f620fa78bc99b1a0e26d278ac1b302bd3c4e02282629e2318c45814f0f811a02243434f0d961a1cf454e4f0b988a01d425486f29e130c1418481fe9e0f09243954f05855a3b443cf4f039da21e72780c0990b021e9c50f82ae9dff1d3c3904efd8b0a160423d4efb80da01a43318de49df3010401e85e69a371a8c68d4ef78c622bf2774cdc51dd13bc67788ef596361eac5864ef383660572778cb1b1dca2c32777c0f514ad3bb67128eeb8f561b3a774cc5f15693b9e4da899b1dcb1a743674ee3812a1a1a6ecc02d1bb13b8655f833708020e026c9cb0d153a364c58a4edf904220ac3ce4edd8d7a215276dc4a30a053b6635c872080a7029c0294ed782ba189a76ac9ed14c601d2769c00b001a0d12764c63115f13b0e00d81fb0a5a1e9a75eca2f0cc61712517c5cb0316171226ac4d50c9e28ba758c2cd0f3d3aae31889889d3301c40ae4e7d808200fc3954ca58de6285e0f78a1699471ac43cf86ed03f6285a519c211175128be30b8653143e01d2515c3311acd289e2fb8a238ebe21da50fc79d05a61e9a50dc1c90865285e167822494270cdc1f58b60941f2c9c35884a90a5a1e72505c20f1745281e35c8ca494071ae4651401d93b200724ffc9d1140527c64f889fe93fb27b44fe49fb93ea27ea4dac9e9136926ce4ea89b2936327244d849af938226ba4d4c9e51351266e4f0899a932b27144ca4991939a26424c4c9dd1311026e4df809a930f26fc4c34985937a261201dc029007500c64db803092c3007c4b049b9805a39f2029c02900a5013e014804e80a300a40284049813e0122023c09f008d012e04f804a809300cc02440478066011a025c0330095026e4dc809a802b005404d40138026026a008c0110135007650b801c9407283c00e49ff945e00724feca2b003927ee519801c936b289c00e49b3942600724d8ca07003926be4ff801c9353288c00e499b943e00724caca0300392646505801c9313286c00e498793fa00724c2c9fb00390246048801c811f023c00e40418082007201fc03f003900ee01d801c806300c400e4961936a0072049c093003900f601e801c80c32584030400992c20022043c991010d23ae4c888ea92432644490490193522402477c9a911dd23a64d488e892e326a44b849519352254247cc9a911f124164d7890491cf26bc4734935935e24d248ec9af1239245e4d7891691ef26bc47b4981936626024c1c9b3133525de4d98976928326cc4a04933936624ca48ac9b31229243e4d8890e92b726c44ad493f936224fa356c9950d5916a64c385a89303260c2d4490f930216a2486c9890b5124164c285a8810f243c0434901921a021a030c90500c123fe47f806091df2404030400991de0022475c8eb001123a6474800891cf239c0044b998d7e2e6274bc69d174120b6398882c994b00546524ca3802a328a5bac03716e930960548c249b0b033c6c24e0b802a382a649c8d91925391e34d8e4692171ac44854c9981563262385c6a30e152ff642e8bfc98031d846004d838e66360a6a9c8cb1aa532ae35d8caa820b00d408243178146) (ReplayFast.packedGroup 6 0x2e7c5aa816515960f6c648889515da1ea43e782110e7a3faa0b2c33107e20eac0b24e599fda194444b889305be0ea46f283791fe2199c72c86230c3e019c0468b231456173452b87c71c293fc67f68651112e0ea44498379114e0fc47f88a2b0fa219446f28a5719253b563d4847d0ab61b5c39e8ed49fe3194444b889305be379452383df173e05fc0c486270b9a16043e08e149fdf084436b4e2387ba2f645c1855b0c4e388c2e64fed8ca2379451d8b9f0cce229c1f88c9315150ece11783b315ea2c846e28667184603f41988d9087670de41d98a6b0ef62bda1d9c3b31fda2a3a608c2ef182105961a88383085a34b421780b302ca0c4407389171b7d3fb652789d91fd2199c5cf8b550cae195461d885b13b2293c44a83a917b20b5c56583f11a5a229453b87e10bea2fcc4208f6d0bc12e7e44b8b9f11253fae6e08af09fd327645278fe915da32447d38aca9fd327645278f2f19262b2a7f3c7cd11290ece19886510766225a3bdc651112e224c16f8de51cb21dec3e387db00ea3e0e0bf81890c4e1734799c5811c291dee328889711260b7c6f28e590ef6062403a8b830c4e388e0638ef28ef70b7c3288de50b9217342fb855b095a01d42388e2287670ea41bece9f1c7908be11783b315662a944e38a05147a2ac45538f3315522a94553862d0b3e19ac307860d114e228c1be87e1109a3e0c3bd8aac9e6718b42cf866b0c1e229c0a0840306fa3cca7c6cf8d154d3f962468aa29fc725ec2ca4fe18d4a1a9c5954fdf8fd6229231ac6351e713f663fb87209f7f1f443764f4d8bea2fc22b1c7c111250ece198822f076627cc5188a69153a2c8457b8b030b3e18b44268cc70b6e16d47c2869901c6036c23185630cda3d345868fbf19b636cc1d48bbf16361aac4748b47125e333c0e5853f0d2d3efe23e82011e9f1f44379456388c6183434785390ac6333c4ba8b470d56145a1f6ccc715090ece198822f07da3efc6e2866b0ce219bc57589db143229445808f4f15f23f645948dbf1c3e24ac4a583b3109a3e147cb8cc70b6a16dc23180e301b62d24473853f03c21a5c66d81ca9f2f190c31f8b489f0b0cc47cb43b391ee2bac5288a1913b60cc442385a10b46239c1028cdb06a636cc07180e10b5e0ecc0e58b490d2e16342c9853715ba012418b875b04b63e147cd81e315fa1f843c34f4f8662084439e8f4f1fbb0d4c7e3c8470b621b4a7dfcfc71f7d3f6e2fa88749f8f371433586710cde2bac4ed8a1914a22bfc7e38af91fb22ca470f8f9114f23f6c66380e10c8618fc66783b3041a0d5a7edc66b0b42168c7ed4f9190b617d47c84fdb9432276c4718205066235a27ecc403114a1f843f58f8315f93f5e321863f174e3f56102820d19f93f1e42d866b06623f4c53c85f510ea0db47e34fd3842235a27e8c62d1ca13f3e2d085a3168d3f3631f8faa9f971cfc5d24f738b3e38ba1f6c33115362a3c548859f0cd6228c3f083ed15263e0c54b8bb3152a1abc3a28c2f1cc23e647cd43ed8cd6229c20184050b3e28044e18a391e6508be11783ed15623dcc5534fc39f4e2a827b9c66b1f4e3dcc5504d8d9f7621344eec5a711cd0fb611783ed1b1a27747e14fc98da62ca42a38b4894a71eec03089a093bb27747c68af893bb371433589dd14a62c0457e8f451f8f3cbc5664fc588ba12f27e1cd8d045e2a6c51d89c515222a5c3358f451f833e9c5454d8d845e36347c68a909b1b08bc1f68d8d1f7f2c047c6c66b1b8936361988d8d1b8a19ac57c8aff0d3a08447c64f5b8bda3c8e42d88709c93296451088ec9b1b0cc42d58d8d0cd62be44ed8a510d3a084439e884d0da21b4c1a78353016e1eb43d78461076a243c6674d8d9eb617ac724872d0e7a1cdc6c68b051ab22f147d081b70d721aec343899b1e4604240274e498bd60cc445383f11c921a747dec21119e539262f58e4f14ae39227adcf5b0e7a3e7e3a08ade9eb70cc42d588a71146101420183f10fd23d6c57c8a1914a22b7434e8211120221343698353016e12042d44f5b9eb60cc434e82110da20d3c3d4877107520dec44e862b0c213d6e52b89e11c932fec567422f87da2c3454e8b2116062acc11786690cda3d6c1988b0d153a084434e8e49163e3e362f6885b10e21cb46794e49961a1a741988a9d042229a451889f31e1a33cc368834f0bde17ac3d687af076a2a145748ccf008a3c4c70f82e504bd08be5598b21153a2c341178b1f1c923d6e7978f5a9c9317b442d8211066221c4396869d19e71b4c6798352845f0cc45868a9d042229a451889f30b563c347978353069e3d6c1d483b507661a747dd86d1109a1b4c3d487ad0b4e227447f8ccf11ce18ac48b8967052a1a3c34880e7092207ac2c881bf045e387a1f6c3ed0cce392433589dd14a62a9c5808f8d15fa3e7c6ac8fb115f53e7e4ee8a531f1a2bf47d88afb0d5e1f443a28f9f0dda3ebc5664fb18fc62cca724c3ed0cce3e4c4fa8b1f13e628c45348a6b153a2c845818ab31f1a19a43368b1b1f62356458a87371c913ec654e8a69146227cc57487411c923ec458a4fbb8d523ed62d2884c9f17072c34b4e4986621a8c42685a70b4a372438187e71b7e239c14a820503d5372611b823316550fb66e289f514d62c845818ab31f1a0cc458d8fb5162a1a8c42685a70b4a0fb453589f506f21f44449889517f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2394103820f01b2305e1798f2c81b3387c5948f97209a16dc2da848f090e333c06c88e291cb28f450289c72072387c594808711e626ac60b906314de072421783af075a40a406b8fc711c9418e551811120b20124430825f04722aaa830d03f1561417e3a78c2ea0bb123482dd04d0b6941662f98d210bc9407e51f89c91552324445288a70fc2199c80f8895112639345aa82d105ae20f4420875b0e8a167455585770fc61e8c5565057956241561f8903f1541414e10780df9c3e2ca47cb80df209a16da06fc0df01ae4146667848311c540fe51f89c919253e464bb8b2891cb1f3c42686d3067a23923e7c6a10d3e238a1d9c22f07661f3c54d8b211f2240fc541504f9f2e331c826c5a10b46238a825c68d09c9412635886eca08f1abc7ba84cd1735410e70f8b291b7e239c6678f97090540fe0708a65145a0cc43008353080240ba80dc1f5055d3e4654d860120362c7481f8ad71e5e3e44585503f8c022a6c80d8fdb163940f607e8be6a0570d7c45388a51d7208c4337902aa0372994516901b15ae0fc4819d02f19b5406e4f78a65084e28b408890471eaf3e147fd8205205e406c2028403114240723e7c3b30f9e08ba79ec9a10f751f3e3e78f571e7a2a148198ad9206b0eac6964f3d953a3cf458f8fdb15b23e447978b0c9eaf3d5c819ca6b13ea324a79eca6b14d228c44f989f50662180479e8ffb1f0a2c346488ad90756336c1a8820501b640d48198fff028e0e0a81ac9271252239c477863f090540ce53589f514d228c44f98f3d161a32447ab5031a07a2b526fbc5f3098e179a60bc73f207e2e923e7cdf70c02305c21387cf206a40f482190312066411e2009044a03b40740e58f30a08b0cc41a980e101b63e147fd8bc7114a229c338866f208a3f0470f8b2911e624ac4a58ccf124a3e5c0e581470d2e0e242c981e300920c5c12d504585d20bbc179825b071209740a38741124e23dc024504386622f1c39e90411e7a00cc01b825ea083027c0518262a07f1a7434d87f0a07b298c4f68c92a077123439f85b5108e2e9281cc2e905e6097281bc2ef11d940d621383310c0200941088205041a3fec8189033203640bc450840508063cc480e81cb01c23f046148c4b0fd21a3c31f8fd512061ab642685b908c61ab2819c9b713f2324450e502f914e19bc33888a51ff608140128331205e08341028211004a0cc431f8f971faa240c594884d0fd61fbc17786ad08c60e041a685b8a06326f404e8c9114a940be810902b0b4216d4816c463109940ae47488e7125236fc0a382ef0711409e2db85bb1f9e123c6674899a04e2262814ce1f1652333c7cb848f0b75406e7fd88a3114a19c433784031f83387c6df8b29199e3e5c241902111cd305e6fb86011f82305c33386710cde406c56a8a47148a28344e78b3311423cf480f90289e7b0cc4108873d1fba3cf2814cffb0662225444983a90c560e0c1c08c112043168c06d85b68907168424185b4a0370eac6d98fc107e20cc41d58d16a0170cc41a880db145229847a1c3611d763d0c0824c178662229c202840307e2291c5228a0d139e3fec7c28f31203a072c070901b06a2402c60b501d925624b470f8f97203330a43474fc18662180451c8a0115160fc41d588a5114e19c43378ffb06a20e0c1c080db18213d366ee8a569bef3f0459990191e9a37dc1988c931fb635a44e04f4d9f822ccc80c833106f240846e28667114240747a68897204f0ea41c19009827a188a7a6d01f0f52195c80483ab1a5a360c61d89c11e9a2792812c48d0dad408e2f88f54a03b22541d48db2a0330804108901d2032225444983db0bb22d540178dfd13c1407610883791b8a199c810901f2039408603180650bb20f7c44b501fa01e2e7c32b8c3aa03b0de444a88931c9a195c1ef8667112a0b5c44986570bb20ea410887e106620de41a880e1203a1d6441e501d80d6401453d501b912a0ea465d5019a01e37dc649501781c2405624685baa027216c5f7501193823f6e1b6885b1fb5403e3e889e0a01b17c4285500b8cae40264e88c3aa00f1d644394fc1947627147e08667173e2d5432b865506f22ccc3f088a10f9e2a2c1d590051a5a29b2802c85b0bea17942f0810b02120574314857f08ea14bc77c87cd20071afc800c2a30f3d3f063e78fc09fff0eac0e0842e9ffb051c494895106293fee1988ff9876a396607183508f9f271451d8c92876708bc1d987cf1cb22c827fbc1ad08a93fc600a8011007d396658e8a9b15ea371433381159cb22a6c7f8866f0ce2199c7c283311666228408a83b506a2059c1c141158fc22a6c4f78a65145a2bd47fc835306c20d7c75d80b1045a08e45948b13122a2d2435788611ab21cac0738ae7096a04547fb4ff98fc22a6c4f78a65145a0d7c75d822d0472095c5948b1316921abc4308d590e562b9c25a8ff78b26138a7fac04504c13fce08c82609fe319bc3388a9b163a3e144f78a65145a0cc458582110e7a28ac1da8b331ed63f2475d8cb29f071abc3df8f829fdb1ac43e586f29fd701142724fe98d5e3e0e3a286ec9cb31cdc3a08b131ab22b9a3e7c3790f9e27d45358a9d15ee194444b8893173e0ea416f8a2b161a32443e38f8307bd1f3e72c87cf15e53f26108869b1b061fbc7e44f6b8d3a1fac7b547cf951e285452689d9149e3fa433386710cde) (ReplayFast.packedGroup 6 0x188c09e8a01138628e4337867108022294854c38907060aec1778f9716510d9e337867106ce42f485450bf8a922d2285ec68b01c242f404f8120a17b180403e43678cde19c4854868b0c020d9c0518a65080210c446c8a44a06712d427143678cde19c41b3500b845e371419886710cde402c51c89c314022a3c2008b3320423d0c7968ebb01c2331c594835303b64132805c66f0ce2402c8548601208a01f633786712166100c03e500b8cde19c485490450cde19c4300836786ce2c742008b3320160eac82a4367866210047ab8035006e0d9a7abcbc920663d5a857d0af153542e64538403080a42e285dc20506a542e682288e5216542de1d590aea16b1f1c3794ce586620ed4672502fa06a415203ec0e10cde19c419890b300fa40bc1a950b381c20cc47c28bc906a6081406f803500660472858c3f1215f2364545501d914e0fc480e90ada14a2bd280ecf53203942ae146879ea03b229c1f88403080a3e147fd8bc91fe73fcc80e50a995ea293450a8165214b23645655045814a028434b4f579eae411282ac8d915a93fce5168f8d91b22832117d055156608bc7c64ca38772220c15e8380870b10142018b28845f41541178ab31fe62a941c28ca3214a3712853cc290ae6138a852c62b0cce1a2c42d85ed184638f443a80fd01a6048c08d8a6ea13f1edc5054d91866e3642651cca31b890e1682a8aaf045e2acc7f98aa5213e0e146e250a3914e100c202888511021a3c47283b9213b150c4764385950e180451e8a05138e199c338866f213a19143238401114a4284594892516920ee444182bd07020e1419f8146a1431fbc8508aab0e823564551509d8cde19c43338a87147a28144e3888511020ee41dd87a9213a100445287e121422ca45a485430f6a1ec42a38aa9155a1ac43cf8a170dda1d6c7f58aa2a1430ba43f782f3155609846ac80451545427e5378ff3154a371454386670bde0cdc20083611e5a03f411c85e510c22aaa84ec72d0e7a1cdc3a08aa91556424c5514ff39fe63e3284cc54b0b39425e1d88d2c9fe710047f988a6a12b28fc0088015002626c27f9ca871fe62abc3208ca3910a0eec1dc88810802229442d866f0ce21ea451e8a05138e1f8484a8b2916921ed43d88aa9155a1d643588ca310a942563f087ef0fd62aac55686b70e9a42727f9c641147a28144e388851102303c47283a907720eec3d48aa1212a229445387e10ce2426484b8ff30fde1fac5558aad0d6e1d1484ec79d1076398461790769fe719045948e1f010e037c5a4894b1356000c00387b10a86151c18b87f10d2e16ec39b8dc91fe5425e3f08a3d140a271c55487b50f56425c5a48aad15462ca43f78aab21371adc82f50998c822204472888507520ee41dd8c0f154242544538671114a28f450289c7182e3e2e4728e1f20f224ac2a18f8aa12f40ec24687b5040e33f42da50958f52190451e8a05138e0de41f4840508062ca45a484830f6a1ec42a1854715522ab434786970b6a1ac445081bd108e168c826845503b20c9c19082af0f3e1fdc55587371b921c0a82ac22f20aa42347888d9c9cf3190473c508da0aa08bc84690851521424e3578c3ea11b41541178401210a420e4ed8a51210541be5288a1913b641ba842c6311b3927de28b897900c227dc0045055a0aa421454e8601045e4234833509191de24a41b0908f833602e40a350679b3a0edc198835101a63e1457b8a2b161a3b0453489f30c5619142e688ff094e245c1c18ae920ce02cc0cd819301ce011408f508da0aa42141178af7153a11a4844c37d163d41ae0d08197023d37fe34d87330da511a61db8d9d1d82220c3158645076e2bdc5158b0d066229a451889f31b663e141a8820511fe240c0698917128e173423e84a715d21d0484480e720d6011427084691bfd422605980b7070e21341768776a10b41541178401210a4222845c01313294226453866f0ce23b0450089c3147240de1db8d9d110619141988db3070222941639036a10f004c4fe5085a10a41c41becd9d0c560cc41db837ca0e318046ce862b20e22fb484150519d82229c50a8a4d13ae19bc3388d9d0c8a3e145a4905116513d7e7af80e6a10b29344eb860121070cc41db8d9d1d820e0c45386450ce2419a7d5c6451f5541e65a490791651420600180e6a0ff1f8c588507d81a6172283dc0d31c7941e633788e5185219147a086948eef1ddc14c50778a46167283ac4a70de941ce6148692a0e30cc41db8a61149a28ac52a809f014a0d4406985cd08fa129c524874109c941be6ce86451d82100c2028331076e36cc7c29067040a2d2448183871652251c3378299132e228a836c4a70b8941ae6d98f8520d3081459e506786623e141a888ef016641964948146a0c7000c00385a8a0c3065c3485055a07e08ba828c8a506620edc1778380a07f19046ce50198efa0a62711c7b718df1ed459e48e58cde40621d9ce1f20a22ca2117c379045e0ecc55989c9147e2ac44728aa50ca22e7c3338fc30ca2224c44b8e23173d239655888e5155e415463788a6a00b1a745564c6f947e27243338b9f0cae40fc550900514de072451f89c9085e0ea46375005947e27245cf8b550cae19541bc900520af1f84599501f912e22543ee8b5491cb2ac451e8a05138e2a1c1bc9057203e1cf445288a70aea199c33890611542)) (q (ReplayFast.packedGroup 6 0x2a841f88a3d140a17c445285e1098e2aac3f187ef155a2ca451e89c706f2303c876862b0c8a190430f862316922a9429182b5164638f2878c8db1f8543be42c874d10ed43b632390e787762212815cda71f56333a10cc0e910fa11a45598a3d140a271c543822f155e237421384011b8a199c338866f20562a8c452833706c23cb475d8ca301fa08e41188b291c3e2aac4a5886121ce17942f484b5043229bc84485ef154908664998741008a3c4c07f84e1043243ae24088e2a05728f450289c7150e229419b8f2d1d7640ac6518239046229bc55580df1ab22a92874c2c71105439e18b82c321bf0ee444150a984c2097c15f8316a1271ecc44140e988d208bc55888d501d141663158d3884f7072421840e988d22ac45598a3d140a271c543822f01d22a9413d88d915420fc47d38c19114a19c482c9089866e0d847a185a3016202e485485b6a0b30fc40e48d2f08620ebc1d6831116523e5c5a485930d2d09ee2348aa315622a1c559822f04f629bc849902b914e199c82c88611c062aaa13dc469156203a45528ab3147a28144e38a87045e422455083f104f6072469788a7183210c41d783ad0ce20c4406f8003000e0cf4815508991b22ac2800c6a704661c0a074c469155e2a1c86f9001045e42242698ab307e23e9c60c88a50cce19ac3388aa70ca2187c0748a6f0bde43962e290e388e242862a684ac81d316ac51e8a05008a072469790a10242047c1d78b2901622454074500188d208bc55188d908d22acc1bc8aa107e23e9c333866b154e1944311861f1ab217ac45290cf08e2153455587770fc22c8c3f1811501da1f6455690591362213c80050df88d208bc55988d915423e9c333866b154e194431190df027a43861d48e5aa1bf1f4444d509387e2422646c8aa09a2f1d24849446980fa345c234903f15ed11a654e8469211143760de8692a0cf18ac2e444699b3a40fc318846920cd436e47b88fea1b3072407350d7827a0e1a68bc07d153a2c84198822f11b22b641d58cdb07d6345a86ac1c702ea1a42869c4a7219d434606985cca19f17ac2e25051816204125b6c20116d9288e2f785c88eef19442e4437d876e0cc465d41e983d21dda1b3c5fd144501f61b3837d00fa40fc547437d86ce01f4200903f20a101f61b3837d00f9433625385caa197164c26e50c9908e1b4a863c7471cfd41c609b8139030607521b3c07d045e41c446a8a2d14ca2bd446d8ad707e20eac7d3866b0cde3fec1b38b32a18b17d473f4b2f8be22cba838c07d20e20cc445386671b52308a861cef30c4d41c6117907100f943061d48350a17b17dc836507187e241c285cce3d022a188a841c57f0a5d41c646d88d515ad3e367c6861ea0df1efc3755037922e039a03ec07d20de28044e18a390802229c60c86711d8240da837c07d207e41bc2009050a0df01f46e2866b20e241bc84150718b56100483850b78de642c650b87a49f7f1d143578fbea15f2c5c34e8b08a0ab0fc481a502f8d7e2152684c3a91a1101f603e8dc49fe701142704f8d8366189a608c1cb120224ba2a0c6950a821a4250cc741008a429a08ac17d018e03ca03ec07d066208bc1bc8115163a2864817866b15fe199c54085ef182128661f8905482cb17ac2f241158cce01f42d58165022a2a6a0b2c66b0cce01f4198822f02ca2a443288623027a42c485b838282cb059433786710cd601f42d5822f1f0a10044528f8d143229447f94fc5808a138c7e284e49f1b33945e4866706620de43288c110c4604f41c4838307563e34050809f024217ac1a68a490e8241027c6c2ef0bd6402c7c680450e8219bc3388b291b7e021c5a48bb512a6164c18b84e309ca098422e82390979402e46c8ac89eaf10047014c118ca237942e285c90c46187c069817d018e0574238854d06a2025c04483a90a5e1f3444d41658cde19c403e833102ca28b45328a9b08022ccc75d8f4306c20d7c04380bd017208e44d5884d07121df43f841659eae19bc338866b0b5608bc0b28a1914a23fcc54841658c56199c19883790c46187c09e8c1102ca28d42f785c50b92396c2a680d316460ea41a9889b04221f7452a4c118cce188c09e861f1bca0de451d8a6d0bde17142e48e5b08e2153407880ed0752057444d80970f9a14ba0b2c331201642b45e48f850cce18ac311813d0cde19c42d5833102ca1004452838307523042856c33121793d5e33786710cd616ac11790451eae28645488b011fe705947f94f578cce0cc47ab8a9b150617bc2008f2d06c208e407e8b1310c217927abd0450cce1944311861f027a37947ab8a3b14da17bc2e485c51cb603c42a683a900ea40763ec889a9eaf0cc47ab900b806a00dc1b14f5797923e1433786710b560cc40b28401114a0e0c1d483b51823226c46c87d10f822b3c56982110e7a3daa356c749185d0d9e198835107060e0406d819f182101f6117836700fa229c1f890af114e0fc480e90ad0d5a42e203ec66b143229445488b0115d62bfc03e8f5707e23fce46c8acc86cf08bc8058367114e0fc485788a707e23fcc35690aca1671f1c44d46ad8c8618fc07088a70806101445183311f0a2f241a98f5304220814859890300fe312c3f48fd50d593fce45383f11fe642b285ec3b51d593fce32188a707e2100c2028f8517923d4c7f943678c560cc43338367151e) (ReplayFast.packedGroup 6 0xbc01585cd0c5632f44f8919918bd1136428844d22fe466c42888050d0622fa226c851231d06b64289157211a27d40d68c6f1182230c4038805103e113404d4c6f88223b4a0d6d157211a27d40d6915b1a6106b60d68853005e00b437989e122ae0034005800f136227c48ca800f001a002c19689bd136e00a400f802d069e0d44108820b0426036c07189c5065245d43b48751050227544d4822d091a1a6c38386cf096e31ba0d6d08d13ea455c006800b001e26c442883a9112a27c41db89910822395c46088c308a620140d6809a9b8308446e0508d801a002c0079157232a214c014802d230e42343ae83290ed21d444f0828113aa26a4116848d0d36346c38186cf136a1f843d4879f06020942846c00d0016003c4d8832d10a600bc0168995211a0ea41a7821113c21bcc3d487d1110627c2846d157001a002c00789b1232a461c4ca91a108a211640d583e9113e21441968853211a2644206824b01360d7c11c89e5100231c28d0c00f001a002c1968853137a26dc017801f005a0c3c41786f313c208441a7835304c60ea407080db01c63f1c44a89f12276213489c869f0f9e2d1c47a8ccf0092192481d5187801a002c00789b122ae465419688531bb227848ba899504220d3c1a983a901c227048d0830f06420974116800f001a002c4ca889f0b5626c4428885300d601a4036908d132208e44f291870e461f843fb8587103e375c158809b0a5e22544c4919f0cca187a8d0c00f001a002c8ba8995113e26c4428832d10a6114422c83e9039e42344c8840d0136092c1af823913ca46764008722a2eb00a40169174a32b003c006800b10d627f44298029005a1cb46ec89e10e7a46528abc5ab001e003400589b113a2455c1d483c1075627c44c888950f521f043e889e913c246744fa83f7001e0034005886b13fa1a744298cc5114a33544d987e120be2792725c73d1c95467e0dc919ea33b22543e0889710a201ac0068e570562467404d84191186467e0d983a2a33b01a40368b790cfe197a8cdc09b1cae3b4a8bfc4191da5455e006800b001e26c41969157197626ba8abc00d0016003c4d889d1233627d44288069005600a48bf919d026245548ab81d4a33b21442e9810b232222fa8cdc32d19762704196802b00520fdc1b0842f01fa06f40985199805e00ac007800d0016465e2e686510cd626228cad1751389464e3338dc4a323201c402809a90d721ac4e4518f9182230c403918d900a1a1404d518b9f9e46264988214a30f214442991858e42460e3938803049545fe034802b005245c28b9c69f0d422d1a435c00f001a002c43589f111aa002c006800f10d627c48ac89d910a2214c8b98dd910e221cc4f085f10bea27544d7848d01c245fc4e2836b13a210dc4fa83f71a5a0ea444b862b0b7545fe1968df2a2e745fc8b95181a2b622528bfc76513aa45644ec848d00160034007874d0ece45ee4d4899522ef08446ff516d8bea0dbc43a516584720972435c00f001a002c8bb916d22f645dc8ac89d900d200ac014917f13c245944358641202a03844e0813b026e06a446d81d4a2cb45644ec917f13c212348bd91770e5a2144007800d001621d48b283c113fe40441b580e1132a4054108887f0dad45968bf89e122ee0cb48b2517f8eb245da8bec09709a145ee8bb915913b2003c006800b0be217d44ea89af01c2190480a9172a2f31a143418413013545de4298dd913c245644ec8851065a003c006800b22ee03844e085f510ee0db41b789d1132a0f046b3517790a637644f0832d0052003c006800b005a0d441a983c1042227fc4e2836b22eb0ca414551738eb227828b8c13b026e06a40ea516f8f821e728b6c765136545ae11c8994a2d3104446888c2a2cf06c43145165801e003400587671ace26528b1c48f090e2cf28b0d15b112d457e0ea81a722aa188a8aec5810c4d456e006800b07aa0d128acc5ed1c9d455e0d588c2a2ab06b40ea51538f6e0f0c44447cb842637023e4c7cb0f9201d28a8c7650a1531a644a88930dda0634634514f87ae0f6472980750ab6224a8a6c1530c4d452e18a8432a2932b641f58ac6a28f0e8416883a6a28b0bac0f18296a22f1a6488b86cea2870d8489383f51c3d4506368913f90920d3a89ec53909212cee1058b3a9fb31adc7ec513b878e1edc44151398d420ccc426513780722d248945135909a0d841af86a501fe04045ba5133876e0d42898c85f0d06204c463512f91a23f6a896c1af021d44ae35c86bb136944a62b881a51651449e1b082f106c5449606a833506a1448e0268506a243128c867511f8026005401e511d8ce6312a88dc7f70e4544662f385851899445e23e85c4a22b12a46dd5113814a027c2728a48a2231f44449510f8ce6228a886c59f0c1d442e06280f2a2130c9c420507d842241f2883c31704b941f683e8352a20b0e04881c1dd05720a620f0c1e1042d440606d88e6a1ff0e043b988a4a1fb13ac23784ac978321645e050fb8d56239a87cc0db0f9d43de0708c8a98131f6c60450f5a082084452a50f38d3a2132878c2631647097c17283168d5b01844bf46218d5e1ab210cc379045e11a455980e90432236c55090f10cce19ac338866f154e2c8c607885b0c56190455285ed1c7a308c2e285e1018a42e408580f10246057487786210afe3132591c85b11b6))) (q (q (ReplayFast.packedGroup 6 0x168c05880ff0b7216dc4e0848d0c5a26cc4c485f322be04ca8abc27d13ea06b4005800d001e11344f888d913a20fdc196835f045a21444298029005a08c411e89c513ca1d4414288290e45409e76989e112ca276419685a10d3e213279fc27d13ea06b4005800d001e11344f888d913a20fdc19689bd136e007c4718eb9114a306475d8b289da7002c006800f089a27c4429802f005a3d3a719c213077a0d3a6ecc27d13ea06b4005800d001e11344f888d913a20fdc4b289d90c5626c48108853005e00b444586f313c20cb44de89b7003e239475c88a51e863aec65d80e1077e0ef48144965801e003400581ad089a27c446c89d104fa27d476989c8889b09f44fa856b11022214164844d13c21ed44b2867111ca003c006800b065a26f44db801f13623b046e0cb4918632ca44f4c4071d7622924b2c8e51146229c4de89b7003e228417a8da712ca1a4213ec1ad0016003400788cb13e215ac13e486b85561e7a2b5c00f001a002c31586411bca007213ec1ad11a62744005800d001e232c4f88cbd139106b62b58851035a27d446088bf03721a0c8cd422f8ca217320d6c56b045e2744007800d0016214c4de802f003e00b46e081ad13c21bc4379875d0e8a1ea43df87d1132a26a44f489f11a361a8c3f1877f110622041e188a3046e348c45283c50a7644da0d6c22f13a215ac6e0832d1bb20fdc1af856b045e27440d6800f001a002c43589b106e63b4c13e87690ea227644ea89a9091a1a6c36787a91082163426e86ff18613766007800b001a21442b58853045e27446ec872313520cb4014802d07ee33541af89b504722714142830f085a0ea44d883c1168627c2716c6671dd137661968d8c9b83003c006800b10d627f4428832d10a61cb46ec89e10e5e27943918d8d845a2d5a2b5c22f13a215ac4fa8c6f8fc2319a618c4b510a20cb41fb8361115203f4618456b8fc2003c006800b10d627f44288853005e00b43ff8807100a1fe44d4809b13d21a8c2b586f313c21cbc38084b50d0a38b22b5c807100a026c0c887f913d2003c005800d0ffe26a443589fd0fc2214c3d488191bb227843978ee7001e0034005886b13fa214c6ec89e10e5e1a8c3818ba303b61c0419689bd136e007c63787810efe1184175856b0a722ca46df89771b1a1452637c32d109916c620a8e32845f08bc4fa8851001a002c63783451182230c72b918c845f06b4007800d00160cb442989bd136e00bc00f802d045e37944ec8dc113e2456c37989e10b6227141b489b1135e44ec0708eb506a6455c1058649204d16c64f0800f001a002c43589fd065a1cf42d8884d22c23cfc196887f0d8e0d3c4e451618d8a22022d8c00f001a002c43589fd0e7a0cb48bf8881110a1edc3da91610d9a16c41a989c8a2c3211c4de89b7003e16ec369817322c145fe42389bd136e007c324864b0b5a1b3c36987b722c3081c67e515b801e0034005832d10a626f44db802f003e00b48ad89e10de21efc396875d0e8a27a44ca89a91a361a8c3f18701046e08cc42688a511464134894515b801e0034005886b13fa27c43d48883110205dc324832d22ae265439e8f3ea2af26f44db800f001a007c0058369136226bc89d80e1199e0d4c1058fcf109a423636485b89e7f0cb44e48fef042216cc1a94dc1845e458227ec73d1b8108be034806d045e13f43324efb8fee417a362c84d0d8a16d240ec3530d9a16ea27ec1ad045e27648c0862b001e0034005886b13fa11344f08853005e00a43d487c113d21a7466289b309fa1cb439789e520be131c40e850489fb003c006800b10d627f4472832d089a27844f4869d109a16842d18cc5137a26dc014801f005a1b4427e8efb138a0da41948285136226bc11687cb04163ae4827835f080e2ca277dce4b13913abe2ca81c50d2d13f6007800b001a26cc4db801f0e9e1da44d489950fc63abc8008f3e889b214c017800f001a002c01686f30f521f4444089f0845f393c315800f001a002c43589fd065a26f44db801f045e11344f886512332262445388a305ea46043d48891201e1f044f4869d0fd221347dd85a70d2206f40cb85eb08aa2ca44ea832911c61cec4ca82070da11136315800f001a002c429802f005a21f444088850f520b2437989e10f561ed44da84fd1df6228c3338853005e00b437989e11c9e003c006800b10d627f442889bd003e11343fb87fb135217ac2f7869b0e5e1c0c26889af0e020bc42f4913701fa05bc0b9811a9df718ac4de89b7003e228417a869111ca369c4b2c19711d913f645287e1089b214c3ce802f005a1bcc4f08e4f035a003c006800b10d627f40368efb0a5217ac2f789d50b3a26bc39d884110760c3c13e89951e2608444d8422f9c9e18ac007800d001606b4429802f00da00b41f4843b114e22948cc87e113e222043d486f3108220f44f084fd0f563bec2ce8965136906b6007800d0016214c4de802f0056007c01689b1035a00742e6862b089a27d476989ff232a08bc4f88881110a36743d482c907520f244c886f313c21eac3da89b5169242341f483971c122292846c62b137a26dc007800d001611441878329132a08444728eb904ba08d4594422f801a003c00589b1035a007422689f51da627fc017802b0b9a18ac8cc88a70d220fa40de845708a60ca41ea822f13993b4e007800d0016) (ReplayFast.packedGroup 6 0x45d61e0842ca0d308348344e59877e3962673c3eb19cd4566182809b101e0ac278ac94b062937961d0899093cb1a7c473456b8d3626a212cc75510ed08be3d4878480db003c006800b1e2a030c0888375065e2744014802d039215ac4f8806d06be10c4116830f0502265412c823902422794070801d045e37944c4862b1aa2199c3358ccd13e901b6005800d001e15ac4f880c313a20fa41fb89f500da3544333909d90be368e46588c280db002c006800f018627441f5899107ee27d41fa83f307d20cbc0d689bd136e007c036862b1bca276465d862d0c7e190c1d483bd13122d2442f867b073e2ca430f88c70ac2368a2b5c0c313a2072419783c11d6a0d3c6968ceb07e60fd42b581c9137a26dc00f8d5111121a5c2b3909c9e2b0cbc06189d1001e00340058f1513e246847aec3c119753c567ae85f113aa3c548ac89d901c2030c4e88d2d0752235444b88950c561f448ba4f5d91aa216c061811110ea3d744384f1590b6030c4e881ad00d2003c006800b07d20fac1fb899113ea232446088c30cf61a0c3428f1501360c141d350118392046a807c7f905613d763b3837093c30f044e2c32f1975030e7ae800b001a003c4e289f1018627b446b8e6b136200bc015900f1fb626bc2e5832f035a003c006800b13b2038442d887510e221541b586d9132a37cc4f0500f87aa235c44b862b1cd60034005800f13620cbc0d6901110b617b42f889d913aa038442a91af10e60dac4ca8fd3201d46be36c9175a02a27824e2c00d0016003c06189ed138a46828adc84f10e12716006800b001e00b47ae80c313da45d44e289e10b5621f48ad89f500d200bc014806d0cca216c8d991af13661d7c2f886f50a1620c443851b3818627b442d915b13ea06b4007800d00da002c333866b1312187c62e86230a5e44b42bf85e8a35f190445188a70fc20fa426985ab00d6003c016868f0b1a236c3ac8843173621cc21f83211d2145d606189ed1c47236c7ed49c5801a002c00780c313da26c48d789c106da46c44ea8e2322ea2712711c48d065e26f44db801f04221cfc5d28df31fde1a8434f80e301b6388a8d8c36d0bfa236c3b2887aa35f0034005800f018627b44d891ad138a0dac8bac76722e946b60708df88187030c4e444dba09a2ca217bc24b0e55030e7ae915b13ea003c006800b05ee265406184db13c146063f48e1e89b700bc01684db13ca1d1464a44db89b600bc007800d001600b411c8d1b136a1ac44c5c7bf0de5136e017802d0e5a1cdc8c040c386f2003c006800b018627c41ea91ad1316255449582110e7a0cbc2138353069e05cc1e6805f05820b241318e4b1fde1a7c8d591af1e26123426d81cb0d2e1a54335864ca35f258c479804901c212428d6c00b001a003c4f88211065e26f44db801f06a646ac8d68e4b108e1a8434f8b470166036c058801d224e08bc70f89890cd6228c2b78614a35b002c006800f13e21ea4362c8d91129030e108873d065e0de421389bd003e44ec1a9834f079246a45a48ccf11fe2534491896723561b1407080d5028a030c42386d308c212447898ea5062d46ae20483610346229a8d4c7b51fde37062a288808d8b084439e8dc10d89469e05981448d8b44ec00f832f069e0f244de88810f6a23fc48b8353084e26dc36280e70162449c7c546c59f8e1b126e0c211065e1cf41a783c906a644ec21389bd136e007c43f8e4b1fde1a8434f8545168e02c4893907885ef0bdc2b58dc081870cbc4db801f109a44e434f8b4701fe03540614fa9881204041b04dc185ee456c4fa832f137a26dc00f888511023b0475c88e5078e1ea47d489e10f6a37028b5c34d1f8d3ea6017802d0eba1bd217bc32f1eba0de48ad89f5084e003c006800b13e20f548b589af11b20ca47d489d901c2225c3158cbb0b6e16ec1a98eb911ca0b1417b895512f60f3402e816f0d2e048426d85949f53003c006800b045e225c4c4862b0cd6229c34883e91f5108be017802b045d469633588a70c1e0fa409e83a085ef26f44db801f1f9e387c0ed81dd080e3a9475d82f6a3470f348bcc8ef12b145ae1b48f5d07aa00a4006802d065245d463982810ea210341284c7391b231ca7aed15b139a45e47ae89c113ea45ac8cbc401137a26dc00f9027114a3064844516b801a002c00789b113ea100419b802b0052007403e836906c203f42f781369ebb003c006800b13e23d748cb801c9ebb27d4005800d001e27c44d88401066e00bc01680e106be3d744f087d11fd21bd44d4875d22d53d761a9822d137a26dc014800f001a007c005802d03b6084c10889c506520a1439687690ea227544d4848d0d3616e42dd86cf1ff63f3c7ae519793ea00bc015800f001a002c8cb8dc4a343456400e519590b621528bcc9cd001e003400589b10ad636728add19522f2456a8cdc56f2333117c28a515b91a6456c3775195a2b6217c8c7c8d3117d463647789590795461e2f485eb09a1460664a89e4a2ff1a0430f515f8d3221328add19110be1a1420a88d311851136007800d0016167c22651578bde043a7ffc3ef1ffd409e2028eb69e7f10c40b7842c9da717cc2f24dd9841641324b2c391055d113633d898884fb0edc44141ad801e0034005832d00d200ac01481ad04fa27d422689f111b227444b289d91bb23b4c4f083f706c203f481391571e7e)) (q (ReplayFast.packedGroup 6 0x2c3e44fe780163f9a7a2c00b1e8931a60058c68973f002c5cf501f8016407a646c00b19193fc60058ff09e17002c7854f0580163c1278fc00b1e3d024600580909e07002c78144d580161352047c00b011d00f6005803c8127002c049403f801600fa77cc00b1df1010600580409cfb002c73e4f2180163c82612c00b1849394e0058e52988b002c6224b4f80162d3a768c00b1da132c60058cb09877002c61d4bfb80162fea648c00b19212f660058bd89927002c6494b5580162d525cec00b173901d600580748f9b002c3e64b5380162d4a827c0e1039242d46f28121209e23d40254ea7831a06041d1456b909a220476084610c8a1904753402b80162144429803f008200ec4c3802b0f52472c8ea899b23ae476439389a923ba17dc4fe872f0ad617342828e131062225a8eec00b2396477444b802b23aa00fc020885110a6476439389a9133626cc39887a900762e8c10089b11b0626544198284a3bb472c8ee51d9a3ae472c015898723b2225c8f084fb1c2617328f0d1cb23b2225c8eed1d50056261c8ee51df8ab612b28eec7d71c26476e25685cca3b320ac01551d7801600ac4c38c3b001600ac8e585c50ab6475425685c9008200ec0c4889723ae20ac28451d7906200aa8eac7d10055474e2fc80f28ad7002c4288853007e010423e84fb0d9e1c9c2b551d18bf204ca8e7c54d0a59259616889648057002c428803d0082261c5fd89ff2396226c69583a913f60fdc63d802aa39b05fc0ae51cb8016261c3158bfb13fe214401e80410bd231ec3338d51135d472616782aea38f061c0e951c58d6e217439551c390c21caa8e0c38903c60902444c3c111112cee2478487167546fe32891bd91363a842e651b9801600fc020872d0e5e26a48cbc6b70fee1c928acc69b22b22cf48c89196967b2e8c5058b3ca32f3724594825d05862d228c8c23720721c0a8acc20f167b081c59e50b584160ccc1a9505d81c227b2807c76710f53e5635b880d10d5393e40488c096472d2447f894d12ce12440228b231e2527b639f89ec9bcb0ef410983569b5319f42f24d8189a217a24e6c045139927d62298839089d27b61088df310922e924ecc7e311492756240869f0da527465a38047139b12dc27049c987f623b24e0c61f0b121e724dfc80f0cfe231a4dec1970332229a4dbc8c71042230a26fc33510990afe3158880835b0bc40d641e583ca076c1a741ad85ca10b2061c6b12169002e00589c881370cec2d1884c80db07246a8806b8d2e159c2ca4069890e16d2016c637110900ae69689ae8053167c31b85b6803f0ef47ca400f877a0d3c006c2bf0859002e06189d1001627341f583ab19ce06f48dc400b801e0034005806d1382030c4e8802d1c9e276404a806b00d2007c0d881b3034e05644c4862d00520fdc4fa885f1186231c01588cb07cd00ae0d6806b001a403c1cf402980da27044db85f5018600b40858e4f13b22744810802b005204c41b98253065e39642f989d503220d8426f835e803f01b44e0802d1c9e276400f8419013627d226fd05d077a137a00fc02d018627440d6806b00d20e841d483e7003e0fdc4fa885f0d0a368a00fc0c300da27040168e4f13b22744197835101b60d3c0c889bd003e26fc1b0842d037a041415f905d1f2e246a4dfc0c313a206b4007800d001610bc67383a91bc926de061806d138200b40858069005200ac09991550bca01b44e0802d0216030c014802b0266069c0d581bd1c9e27644e881ad001e0034005885f13ea0fdc8cb8991183a0e824b8c5ef0b9500b603689c1001e0034005802d1c9e007204dc0c301362742226c7510e4500b606189d1005a27d404dc3f700da0cbc4de89b7003e026c75c88a7114a30643458ebb085e2ca41de8f9681370cbc4de89b720423ae4452802f98323d0a016c06d138200b442f832f035a215434c802f0bde2764226884c805f00bc01585cb13b2002c007800d005a19ec4c4862d0016003c00680c313a232f44f880c313a200b4341809b10be01a40ea88cb2322395c46089cd07d20eac8dc402d80da27046d4885f018601a40ea89bf237a0ea48ac802d13da17d44648d8111862e3c2f0402d818627441df83bd00da270472789d9065e00ac014802d10c625c4187836106be03f41168133026217cc1b9828501fa217c0d6800f10aa17a43868b7909a1393e2f78e4e92e3218c03689c1065e030c4e889bd005600a400f836106be10c407e81c1026604c42f9837313aa094c26f80030b46036c81085b906a618fc24688ff11f324d410b44df937a26dc00f81051236247c7cb8b4911f225c42c98fcd0912120c02388e309be08f42b884bca37b36a442f80c300d207548dc83e91b4546ee2b88700a37301b44e0832f018627444de802b0052007c1b080fd026617bc4ec834f06a210bc216905d057e02c40e08f971236041282ec0c313a210bc0e0842d00da270419789b7005600a400f80fd026604c42fa85f30bde0dcc4ea89d904a64084082891b069e0d7c49982bf03b6417410b4da990be030c03481d500da27044e8806b001e003400589f107ce45646d485ef237136a603689c1065e00ac0148da9026546e64ec91b78c8232f28acc0c313a206b4035800f001a002c1f483eb13220e7c8ac88c6a36b24ec12051b385561e9a8d7c30b084546861558417074d) (q (ReplayFast.packedGroup 6 0x48ec51b9247149e17ac26886310bd2221406583a9074a290c6ce9094a48f167c31b8dab8b6e038451f47199292022c044808d1b561adc35f86bd130e425438c8a4f247628dc07080291ea22d9c5219133866244ca91dc84f0be604246c051878f6a220207dc12d01f51c66046808b011242540328dab0d7e08a438c86bd130e25242e680c519bf1af435b884f230d1c6652b8dab0d6e296c43e87190d3202b405580a700ce11f491786cf0da613ec3d482111476337c41f51178bd648ba702c9bb013a23fc4fc8e050466239a766c3c91d9a0d5a702c9f9013a26ec47f8ccf11ce24fc199829b03d536ae43e871914ae1a6452f87051b4b1eac368471994ae238453180ad0156029c032872d0e5e1cf452d8a3b0d76472c41f871904520a124a4c8e114c61a640338dab1b4a381452b91170d6e297c38287ab0da21cec39e8a4b147617ac91f8948a22f36ac535866710a6296c45188a70fc60fa452f86bf0d7a261c7878dc52476290a702ca6b0cce37d66fa88a29b4b238453191171496381439a873b1b49381688b8a4b11c2298c6d58a6b0cce213c34c80ad0156029c045808d1146229c3f083e9248e17145278df514ae33145d287a90f560804420883f14be1adc35f86bd09a21db44c385e70212094462f8dc50502291c52184411c0937d635786b11be9491e05680ab00ce48bc36d86df107d445e9258dab015a02ac045808d222e295c357875b248e492288bd24b14be21f403280670d861eac3ef8717222e33ba38bc8e114c602b405580a70e5a1cbc41f85090e2e296a926c60d0ee2228a925cdab14d61af435f89870cce213c05680ab1e1e492c2e285c9018e03143138bb10f1e1e54275883ea4971adc52d86b114ae1af435f8987015e2384531872f0d3227e405680a7013a26ec0338a4f247e1904281850b096a1da46d387010e0e28ec62588a70d221fbc119909f032e0eca923c0ad014e1d6c36f85050b9e142a8e5c06500ce1adc35787de9b5736ac3d48cf7110136ae67b91cb11a636ac5234dc39b86297a91cc3c1147d472e05680ab0152022c03288410ff222f452f8881110a1eac1d48a5708aa3a445238c0f14851ab635685949bbb25f42ca4cf781160224046867b0c623d4266ccd130da532e631b888091c332e452b86af0d621d6466c87a91bba299c47085ed19df343c5274cd9815a02ac045808d107e21144678816997323842f688e1149e336465c88e10d3233bc3828ba499df33bc470886919721a6405680ab19ee472c4204cf78bb21f843fc879514d6330c4514cef9972238434c80ad015617d451b8cef19ee20fc8e5c7a9196d33de2ec80ad01561fe43c4879514d6211466188d511b6299c52386411aa133be65c869914be33dc65b4cb98d8623840338cef0bee292c91787311972296a677c6c311c2019c91f8cb914b61cc466c4cb98e5a1b0c47086b70d7633bc38c87171972472c51d4cef815a02ac03280671ae233ba8a8c3a906ad23862ec9151149e171447080ad0156022c04688cf2472295c35786b10db61b7c924523980ce17648a88a4f0b8a11cc36184ad0eca238446788d514ce236c2e49239248d492640b883ea48f299c922ca472487022c044808d24832cc484a5239909e02b40558089011a1ea43d5883f14be1e5435f8987018e031431386870bc9454647085d9109e1a6405680a7011a019c2d5923914ae48fc46a88db119e45445338a4714d6292c320923d2482296c3988cb70f56297c35f86bd130e13442f381091aa228da920ca6714ae1adc3a68a5f19ee220291fc473096148f6427808b0112023403386670bc217943358cc308ee3d4429786230d7e032c4c3523b82b6386431352398d621abc47080ad0156022c04688d5119e1d645338817107e1ea4687523782b6189a91ac2510509238642788710eb2295c42788710e5a176434c80ad0156019c5f8876514b6292c91785c5149e32dc3d488410fc223826c7c0ad01561ea43d58d8ea4671fe452f523181a60482917c4730959332605580a9199148b623991dea397019411491caa457115c20883e4a4533a4c12550bb866642ea636c47d18da2202394c84f0e51489e3d4883ea44b188c7a852238da621241a95221865220f2727c85d1c9d428659390a0a43f2b1c6b98ac0a43b0ab43d2521b8c6219ac3085219882e0aac4089217918e213c3cf521585560e7c185879ea42721441d083a7031a0b4403a52118cfa055c311520f8bda1712906c55d031a01d24eec5a513b9482e43084c7178a417c3948ed902121aec01f5209867a2132903c66b1bae16d4247848d221a229c472868f033a0bd459c520587ae225279ac6150c1a06740b58f34a407225c44983d9187548063a891ff848e1c8a68ac7b51a2947f67d5868f0d2216440b788eca3f7105446151f9919a20548fbc413118147d66ac8bc5036e043a8f9c8d9065221128f8c88523df1a2c21751ed914a30644de82e916512df656b8b7d158947ae3a8824aa3d3009c01286d6a3cf026c19c88e6a3cb01844d087b8a3c71b1c89f515da2ba188a8f0ca370026005400889aea3bb0cbc1af51d9838e190c34851d7831203ca8eac4fb194d472e05580a7050a21bc140514f87520fa405580a707aa10d4521832f1b660d7c1008211045a0a0451d400b8016453a88fc00b223d30260058c088f93) (ReplayFast.packedGroup 6 0x1f0446e4b2581ea21843a88723045a2c945ab4f0f8bde1792732c171085d38460698351147d37d61e08d4a9b6f02b40558db69b6b02b405580a9110222143d483a910822e2c22a4dab87d222926cbc3c51adf192c4424d4d8c9212242da4d3d8152029c031813b0272031407c4cdf815a02ac3ff8d6e99b31d1c4394493a2c2124a5c5c3e91bd1264e1fc87ef1149238603089928f1f033c70887898682261a38bc3b111051b661e1842c8a0714ac30f41df81c228da07ac0f5149e1b6452b8503149612343c788e114c6019c91f87891a9a077c52d86b714be1c5c53385d90d3227e404e89bb19f21b3c3d487af112634ac46c8a6b148e476445388a3199e0fe41fd91808a071e240ef8a5b00ce1b6407a923f015a029c285870d0a051e3e3c481df14b61c5c53385d90cce48f46da47898f1228dc36c81df14b61adc3c78a570e0a03d452788e114c6213c34c8df71a791e3e0ef8a5b02122e2a3c4c1df14b6019c36c80f5247e238405680a7022217fc263874f0a09077e38b8a670bb233645358f3d0db2295c4708a630e5e03d4527878f03be1a644fc809d13761b3c6628ba3091e121c52587050be61afc35e8a37130e02bc3c48a4723b207246a88b3d19d616cc47f812111ee012a3c4ccd914d61b6452b871714ce1764427808b011202344668893112e1e246d5909499b31b6452b88e114c61cbc3c7871714ce176466c8a4711b2337a66cc6d914ae2384531872f01ea293c3c781df0d3227e404e89bb23b2336452585f3146e07246a8863f1b2e1b3c5d184870b661c1467581210d7e1af447f898711ee02bc59e804a9b2f1e3c38b8a670bb203d452781df23b2336452585f3146e07244fc809d13761ea444d83a9085e10cc1fc83fb05863cc266cc6d914ae2384531872f01ea293c3c781df0e2e1a6404e89bb174a33147e68705058e33623c7c6d914ae238453186f701ea293c38b8a670bb2213c34c80a9014e022c0448063011a1e3c5258b77198a12342f387a901fa224c44d8d970212425407c832f02760d842208a4707ee39926e1c33719f5365e1d480f5149e28dc51f8c4f99760384627478f91c2298c07a86d914ae1cbc033923f0d3202b4053850b0a0612d46cb870683bf199c36c8a5711c2298c39786f701ea293c4278699011a077c5258ba516ee1e3c2f04b7788ee13423c7c6f701ea1b6452b88e1011a1c142ff86bf0d7a48ec4c341df9b861b6452b88e114c61cbc07a8a4f0d32134c6fa8f0f0d9e121c88b8b770f1e076c0ef836296ef1f84333871714ce1764427923d16ee29aa3c7c4d3222e15d433386d914ae2384531872f0bb21a644fc809d011602244dd808d0e0a1afc35e8987015e238c473896d09761c1c1798dbf0cda414c7a8878f0c3d445e33386d914ae2384531872f109e1a644fc89bb0e021c0c25a85710976076c2f0896d0e0a238c35f86bd015e261a787cdf50db2295c4708a630e5e03d45278667109e1a644fc809d13761ea41638f0f0e021c0c25a857103b617842f98a3720a608fc06f4df58db2295c4708a630e5e199c42786990da2445c3838703096a37d42f051178db21a644708a6314ae1cbc36887a901ea293c369848709a627e404e8f0f0e0215c425d8bb520a608fc6df50538e2e299c2ec889b0752224c0d281990ce229ac466842f148d3cf63d48d2a9e1f1c5c53385d90f5237d491e8e659a5629aa6fac71714ce17643d4889b0752224c2f98a371a5623645358a47114234b26e1c6d914ae2384531872f0cce1bdc4278699015a02ac04680fd034617942f484b508ee134427887010e0e17cc3f0857505e628dc6e192270da1370e11680f5149e1b6452b89f90156029c04e89bb0402076c14290531475337e44987a90f821c145d14cd980c21dbc79e4cc3858610b207ac8e114c61b6452b871714ce176434c808b0112023407a847d198617240698cd90d6e296c39790950d9e1ea444d83a91a95336652f8cd90db2019c07a922f198602b40538509098e296c25a86d914ae2384531872f0e2e299c34c80ad0156348c3808a6b0fc2232c4214cd98db2019c07a922f0e5a1da451d80f508fa1b6452b869919b1330e03386d9222e03d6661871714ce1b642ec85cd14ae171407a86bf0d7a261c04680c519be351c7874daba29e2302661c71714ce1b642ec85cd14ae171407a86bf0d7a261c0768a37011a022c0449095018e214c313878f0f3646fc44d83310752290c1ea83a7148e0fa46964949815a029c25385048db31abc358871714ce1b6405680ab011602343e8883f108a232c40b46d98db21764033808d0d621acc297871714ce34ac5358cc31be91c5e2ec87168e33056c1d247178e3225244708a6310fa019c6e18a4f0b8a492452b922f1b561cbc52d91cb0e2d36ae38c8dc3149e17144a4924914ae11cc23e8dab109e1a6436787ab14be1afc73252498b8a11cc427808d0d5e41b426885e09ccb261c06285e49b8719046d580d30b6e36ac4a485ab01160224046859f1ea239943114dab909e252438c85e108ee17949248a370b92293c320808b011202346e189870196188c7a8859f1b5549264a480a90e3217245278641109e029c09981090bc211dc4c38dc38d6a1afc6e15247865e425238cc089011602344a480670e321ac4359852f0c3e3d4435786b5130e01941588853109e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97e5a5892d08d229ac08880ab014e2c8c60288d31196291c533825f14761d446f88c3118f208041ba828a98f327e404e89bb0dae1b444ea88830916212435083c506c6333c07f8b4698630f0c4414c0588d229ac3ff80ad0156210c3a88a3b04bf01145a5892d1a26097a5a5c46914d61cec5318b23919e337a496c46914d6217407a822d125a1cb43ff8722925b11a4535892d149608b442e80f516461cac39184b50ea228ec1188235008a138c27085910b2612046028b4b023d30164fc809d1376040407f8b2a9697011423489f9013a26ec0e481bf038a2ca40438b4911c6257c10780ff06763c4c08e836105820adc059838708152c9635081db0da12c8e23487ff14d527964498a66925b03d42348a6b045a21743ff8c7888d31b0c05580a701160224032808d180a298c84a84690e5a1cf4397873b1a4e28ec52d8a4b146e0cbc496834f1ad20ea452789e506c20d8c1f48401045a290c142822913720d041cf49e581fa2f12496c469180a298c39d8a4b0e5e296c39680f5015a029c61784c70fee1c142844469811a022c0449095180a298c592809d137624b451b8b4b1476084423488471096392c369834f06a635a4164854708c2037459144699862296c046808b011242545a58a3b0422301453189f9013a26ec2348a671d8244ec8d4913911fe279442483351c96239c4ea8dc7149527964dd809d011a022c0449095125a28dc2348a6722763b045a58a3b235223fc89c821113f20d4c42680d513c911a62ec8c05011a022c0449095113e2d2c2348a43147608444968a37164a291c032806307aa33a41a98d6901a6293c44d8ed50b9930c6046808b0112425444f8b4b08d2290c51d8b25148e360c3d48c3114ce17641ea8d0a986330c4046808b011242545a58a3b1b0608446ff85470d3624b451b89f9013a26ec760913b227221346678061066a2d1c4bf845d13aa1c043f68fc90b2a06fc3388694986302340458089212a2d2c51d8d83042237fc2a3892d146e1a6c8c8889f08d22c94523884b08c20d3c1a983a90592037406a8e051a1a1eac5334b4b969602340458089212a0cc4665869b109a30c44968a3719ca409c4fc809d0802371459983611e5a19ac75d87e319c62ca4230892512821b4c84791030711332e5a58c31125a28dc046808b0112425467290270662094c4fc809d0802371459983611e5a19ac75d8b291b7e249449d908f238130c63378dc4969724b451b80f5148630c43378c2b1896228c52d87e10ea221846178723149608b48538117169530c6046808b011242544968a371996299c89d8ec1013a26ec6c487b5169230c2708c7ef114a0bc49134c3193f202746184d899d8227e404e89bb110219145a48c31865e3ea46184ccb925a28dc5928a470d8602ac05483d51b12332c2ec8b25148e10f444b4d89811a022c044909507aa0cbc2ec80ab0152029c032806300ce113c1f4835f045a0a04100822913720d4c6b4801700360d041d280d3149e057c3bb85eb23b524b65928a47011a022c04490951b120cbc527811113f202744dd8eb91c220da451d821106a6038c06d8fc7109a1f3c48d892d020a072c8938c2b16513846046808b011242545928a47065e02ac05480a71aea08041088a3b050208b41af836307d203f42278ea1026135d619780ab0152029c6be83530752034c2278d75026136262f7808d0116022484a8b25148e17641978d8906d241f451d4d89815602a40538139027603f47088d8906c1349e6028a63164a291c36180650e5a1cf451d83692476349a90dc15d0c45445e09e808b01120234286921b222e3d42686c5d91a1930169288c05149e2c9452386c324aa176403180671c7a483c7ed84ad24af00640795255964a236c52352539fb6043a928cb25148e458646d8bf2980b494452d8c0514ce45846874c05a4a2296c42c8b25148e022c044808d11ae301484a8a3b0e9a21cc1b69254a4a349445928a470116022404688db24a60dac1b69095147649568d68a36a4a702ac0548dab08ad494634d8b25148e02b405587e111b6210442187a9196f1cb43b28cb71495493e0458089011a199c3358f51222e188a925c2c3059210ca924c5490a861a5a91ec2c1062948ee8a78228a22f14ac88b52278d361c0a8e5c62d0d2145863a68df09efb18c46d74d718d3634263998d1e964b319c2ec808b011203d40468dd51ea2458452d8b250d3a317c52f866710c2187c311852b0f1e2152592d16114b63df43f08d7114c62c9451d8f7d0bb2022c044808d212a08447258d091af946fe3e0889aa2c32c9451d83f70472477451f4f7d87ee109c44f80ad0156022c044808d1efa37a441f884111ba21a42ec874d10ca1d946ea8c5f1ea2199c30f90530bc13df65338b2514760fdc4fc809d13761ea444088831d72317c60c81770c8a1a2c1e18f7d08612c9605680ab18ce1f845928a630ece210c41f88d50f52490c533514f8156029c14581ed05113cc6145828903da08a2592cc670fc2218c1fb8427113e27e404e89bb0bb22c9452d869b0e5e1fb43f787e314be3cc43b48a4b229e299c68a8eb918be387c8f883c3078a333a8a7c089011602346ea8f5101ea1f043ce879f0a56445c63a8622a22f02240319117002e0ab40ae5117811601944c3815b055d414e23a84d09e6302b40558843107e) (ReplayFast.packedGroup 6 0x2db65b68a3e9a3b005c0794b6d80da295c69485d901ea0cbc68e8a4f0de62db42e64d1d80da295c3ac874514b61cb43ae8a3b04720cbc1b1835f03420fa42ec8d47148e347453386411aea217c4698d53118135d65338789148e0fa44fc80a9013a26ec53584071d8222141d482c913ea3e2c08883769a3b34a45e588d91a3a29aa694c06d14ae1ea43e88d289a8f01b452b872d0e8a296c3ae8a3b04720cbc1af83e916ae29ac42f8d53118220ac6a34d538fc2362c3814d4790be16ac05680ab1082231c465867b14ce39e465e4d298f12299a677c7591ac11e263c48cee94070a248a78250929301b452b80ab014e087c0fb82848f13022c0448063011a42544a482bf1d123d443c480f3022a0324441827d16620ea45218a4716ce0e8433383e90822229c5354789929201b452b878914b602340458089212a28dc15f8e891ea217342538c4d1406043c5e98a6b11060f1c6c48c5b8cde312a501c0890116023484a832f0112022c0468e891ea2220c13e83a914860d0c62d80fd1b7a37b24a4c9491a52280c100808d0116022484a92431aea291a501c949140634a61b49244940725240368a570156029c3ae828a8f1301b452b8a03011a022c04490950f12128400c8063110218ac693c5c50b9a17bc0794c418116022404686670cd61764912478984fa290c1a18788940703d45c449e58bf60dbc73f494980da295c51d8a030e5a310452d89e514c61d0452584c7129133a642e885498ef0fdc8ee4c4180da295c39b873914c631dc5254a03947602744dd8a0314b608e46208d270e0e1c2444188811092338c322864706c60d7c5a481a119d2217c5354d27847227e404e89bb10be29ac4408eb9110619143238ce3169233a445188a5080e44a2674c9f9013a1fbc3f68b2899c70b14160825c9883280c52d8a3b047203d4441888110aa0cb41af83e91882297c3518d1b0e0629ac3f08cf7118d310607a88551882262e0368a5701ea01941a18341130e0894250898a9407280c53587ff0116280c535885d01ea01b452b8855193233263a28722993307dc1254c4194860edc51f4a0391020224045808d0c623d443158eb900da295c6208a5f193201b452b8c410e8a023403388a30cce21845018d28993327e404e89bb0fd6265c51f4c0583ee2152591c1ed049527962f6806d14ae1d644f2806d14ae02b4055808b011a35845918a4711b62f0442288430f7e205a591ca3b00da295c63b8a4b146e01140e485d920f604824f2c06d14ae022c044808d0bf642543ac8c050e0b236c7bc446990ae23447a4406d88d229ac03688cf0e0a02340458089212a279464c806d0ece28ec2348a6b1646360c52d4cb781a62e9a4f2ccb700d91c162ec87a90e0a33244f2470580da11a44678a6a80db11a45358705119601b21e7d179079d2ebe2fc85c880db299c0458089011a42546748ce308d229ac38288d3148e0f04693821114761da452586cd175e1ed43db806d013a26ec4428ec112062d244a988f51a16011c8254d278f6a1edc036809d13763b341a78357110a23bc19a86411232039a678c2ad0f3d33a6671846914d602b405587a90f5648cc41f4ce3910611a4535870511a648e45234baf94c611a453586c30e5a1cbc39d8a5b1496217467884c71fb11c16531846914d61c143968d5319311c163828a671992022c044808d212a2ebc602cb31148d2ebe2348a6b011a022c044909514ce01b451b8c0506d22ebc51d4c05815602a40328063245611625d7ccc908d229ac5198c0511051c163828a62925b005c07c4705925a296c2348a6b175e1d3c52580ab015a1ffc42087a91a8e297c34e85d90d9e3314368847d149e1c142e2492d88d229ac6a38a5f0d3a176405680a7125a292c44987a919c524b62348a6b1a8e297c34e86c30bb2224c3d486cf198a11f44968a4e999311a46c78a6a84bf0fac84b406d88d229ac0368cc904be296c34d8ce911a628fc5238a671a270f046be4ce994ce11a45358d8f1ec63262664c06d14ce11a4535808b011202346748a4711a6363c664909499d301b4533808b011202349208a3f00da299c3da87b7039202744dd821107823b046744d0d83920f04685c42f08660b9c18a4ce9885e10cc5a482e7129a0c5266fc7f911a6332e20888c0999309f44418b3114860ea452388d3199101b6036825f14b61a6c2348a6b0d8617646a388cb11261ea46658a4b0e621b3c23e892c999711a453588cb0bb2224c3d48d4714b6332c38285f714c61cbc5d14ccb999611a453588cb0bb2224c3d48a5b0d3602b40538d610a16298c23e8de30d9d332e2ec846914d6232c44987a914b61a6c39686cf08fa433a036c5d908d229ac036825f14b61a6c65b8a630e5e351c05680a71996292c66f8ce397461b3c382847d0a161da451d8d83147d337e2348f3d14d5332e527846914d601b412f8a5b0d3632dc5318f3d198932de234843714d501b6527825f14b61a6c2348a6b14ce01b44678d8f196e32662348a6b0d8602b405588430ff23262036ca4f0c82097c088846914d603d404e89bb011a36bc52f87f91a1e1ea43db87b51b1e1e744698a471aa2199c6cb8b4912fa01b426990530bfe3742602ca430752332212fc25f14961d3c6024c799d5216d2602c25f149611a453587ff01ea30ba5a5c32f06c524b62e28eef0b99)) (q (ReplayFast.packedGroup 6 0x2d243388b28a0fb054c1d250538e5e2aaa825c4c30bc1411e3f18aac9a531da4694501b81da042409a50118c2618340cf91a69fe3201445f4fd7863621027eac22d244d3f1e086808e9ef306d40684f718aee42627b1c219153d3d36166832a817f02fc0a24f218f5220b2789c5f10f113c1e16d839e9e03333c49f82969ddf229c451860d05ea15bc6594eeb8d3a3baa776c337153d3b562a7852e9d872af41088a889d5306d420d4ea18c52187c0c0815c9c9301bc3324e21819605726afc0631186357c45f4e05954229bc12f8a9e9bef018c008911e967f16841058b3e9be30f8c314861f030215643324ddb81c240426e4c18907cd371e341880f117d36f640888c09b17018c0098015002227c26bac5070a12154c2584d5f836a2e3a536cf5d14d934f6026828a9a5301341444d25861201b6031806c985b1d1c6164d238ede3bb23e5c7af0f951ca64278f208e4b018c0be80748cc31ca4392465d8cba01c43304cf79092479a59dc025167532760128fd480fb227c03e4c35806e3722608c0a1182130b631090469787214c7614b6d93c63922535c3791dd1299e3e9911494171ccc5054a638b123c0252dc6a31a45295e399909e949f217c61a4a4b90064802523c039225128ee4308df6946f1aec78349f98d7e48724ddc8092389261e22f913c83d30af40f449658d663dc24a4c30120351e262bf90528dbf1b7c91641df83f6259207ac1ef239102b6065912c81571adc89540a98a0e15e428540a780c6004c0088015135102760318013002200544ff408d80c6004400a80131cf9022e0318c2c80db004c7f840678c822212031c067149601b452b875b00c5019611286f280c7019c52580631376293c2f98064811343441a9406580ca109c3c48375146e02340458089212a0cbc0368a5701ea02ac05380e11ad20804378828b08fa027451d406380ce292c05680a70a12131c3c4806d14ae019c5258bc3015a029c285847d03be0194046808b0112425424d8509065e109c05580a900c627e41ba89490266034c07c8353002e080491a494981ea04242ef8987129221520efc065011a022c0449095149e109c51d8373013a34f40ef478994b60194046808b011242540368a5701ea1e2451fc3c10f5236f2501c2011ad111261ea889680cb019c525806d14ae019451d87630892293c4ddcd2914c511260368a5700ce292c0328a3b0ec6291c22489bb14cd11260368a5700ce292c3b1808d0116022484a80ab0152029c3c486410f520cbc5018a3706d20a2c1448201045a0d4c06984491d29280e046808b011242540368a5701c235a42dd820108fa1bd24fcc06d14ae019c52587630156029c0458a0280cb28fc4fc8a670f121ea45318a4f011a022c044909504a6019c525806d14ae03d405680a9014e019403186ed0dd6357c112847d002e03e404e80e1146e17cc28481330bbe2152531c067149601b452b80f5187d27e651f8a47137702b40558d2911b2211204ec08d0116022484a89f9013a26ec2dc8fd70b75296e533806d1e9928fe0368a5700ce1d6c52545d98cd61a42033c5d914c634a451f88cf14d602ac056806d14ae1d6441f87e100ce38822eccd751a52019c05680ab10c617643968c9d11ba21122eccd7514ce019c5238dc710be34a40368a5701ea02b4055808b0112023442a832d0bb220fc3ae87451476296c11c835f07d2231c67b88b1997a42522eccdc710be03d42698b6d10aa0cb42ec8d2900da295c0458089011a1f843ff8d8b0ff2296c62687031c2a2134692882111621bb42f4861f03e203347a889870b3e12845274d259a5201b452b80ad015621143ae8d249b8f019c5238d7510c634a405680ab14d6237463788409b6f260c5944c9d9a5202b4055872d0e6a327441f4d759a5235d453585d91a5535d60368a5700ce291c0458089011a42546ba875d0e8a28ec52d8db587ee362611c91dc9aeb01b452b8d2901ea1bb410085d91aa7226c65ac3a91af931061a0885491e3070447840679a52019c46d8067147f01b452b80ad0156376a033c067147d2f2e44286910592297e4de91fc948719ac074c6310d1d019e0338a6714be34a4533806d14ae02b4055808b011a236442088450eba1d14074881714860f545df4a5f8bb234a45e5406794c601b452b80ad01561e243d4806711a636dc4208845196a1d7452d8a3b0472354a4c5c34f06ae1e3e19a80e680cf29ac3c487a9084e2db40368a5701ea02b405580a9011602240468d8900fa290c03387e10f1e22944518dd71b6a211465a85d907d2199c7a886410dce205c22a8623149e2e0430f911702b6128412781ff130d019e535807d14861e243d4887d16da134c0368a5701ea02b4055808d00ce20fc3a28a5b0bb2371c3f18a5f0f3e1e745939117055a12ac29689871882262c3118c5d114e1774068832f1d7235d40698de390fe0d426e3c7890f5203d40458089011a228c6eb86671ea2187c70a924f0f3d1e3e3c487a916da01b452b80f50116022404687e1104222944518dd70bb20fa43338f510c3e188c70a8471249e1e3c1cf83a91b7b1bb46c7c2011af9362653587890f522db40368a5701ea02b4055808b011202343ae883f0fc2228c6eb85d90cce3d4430f862308e21bb410f898702b62ccc5214d479c2a187a5b6cb6d00da295c07a8d290dd5) (ReplayFast.packedGroup 6 0x29745128ad302e22ab2995cb1713b22c42994cef116414c96712809907d2412c427824f03fe4c4c1009324a64f3894992c8a50da64c8a83fd07f162d4c8e58387e316094c8600d867f166a146c2bf84ad09f63742986c67926194c7e590930915ed4c3698f801b0eb612ac2a687450eba1b9c35a834101324c34312531f87c623f298cd31915654c7604c930aa6274c4c590531b8da62c3298cca9d243a2c3298bc32b262b23744205313963e2a745868ef51c962aca988cb0b16262a6c8bb8ab0a61f1aec5c9530d87364c2e12781fe9c4b389458386a316094c2632085b4a60f1a7436947158e2a2152982c625071e226a981c8af10a94c0659888810c822b2a619c85d18654bfe1ec8074a5fb13d497dc55309554bde43085e69fc344d442684071fc1255e3158011002a255c4c88d9d1361255e4ab885f2575255e0378851031a06041d282b100e2484c1f4862b002a213c44088a5114e1ea43f086670f3a14b444f806f02c601c400a8011006226144b0837902a6188c3158b550ca6484c6c5801d07d2108c21388a70cde19c44528d0f110a0b244ab88611351255e3f78b2912ae2d241e58483065e40845ba835e830b054c42886230cce19f42ee85d1030a4bdc1d04185802200ec1d48185031242542e48133065e007465d91e0a5f34aec05380111b16421c4cd8961130a00c43978881110a306475c8e110f6a0b2447652f5854a4bd403a8153181a0aac31486270cce19f490992f79af24aea97ac2a5109e01c4979c0750a463c0a978c72f244d4bbe1fe83ff16514bb635785e70bca16145bb52eb846e4ba63f38702a20f08cc88352bb80264aea973c3290ea20a22972c48d19f22cfe5d290210b762cfc2da52e3a2ba385431352e19d3e173296fc7fb0ffa37da96ec84110760be4166875d06550cfe19f884ca5b7202446352d98d6e202461752d7843e2e6a96ac6af0e961c8a7b0c13f1ec14a9626392a4a5a31a1496852d39ab22f1434286831bed482e3a7920aa5a31a0c03652cf82b2029a66bc80719ad412e2f5904aa59b172c51780f2a547005426492a2889b1ffc22652cb8a561e72899c0e1156a44cc56b52c9899a0102963c3c1085d4b166928726a58706f434a52c1899a1caa95fcbd911394af617e8840a577004400a89faa57300341898262a56f20044018df6a56b210c41d82d906554ace49a88fea5631ffc46988c4a55f14ac8f352ad899a133c0088040a557497c046870d0bd14aa660783830c564022953c6bb0d7200f208ec04502394a963ab8660a5473c942f452a18ffa0c7c41f529f8aba235c94f845508a2061c1b6807505a639a41d1529f8aba0b6403a81811d4e0e8417c83410f820ac28c0c7eb23014a7631b8612a53720e441582e09eff167c7bf51ed9c7a483c0c4855b00e945d6311861f02a642fe291807482e30f048ba842f166232f416191ed02e242fa94cc85b0bda1782767c3d71d9d4a5e2fb87651ac14a5610f86f0a527235c7a25291900a004a947c3eb07010aa61548012a51b2054460528b87a60f4403a528991364a1e1ec928587ae01d2941c89711260f646045281919649fe93d8cb124fb0f5c729527b9196480a659c8a5183232ca661c2c919850036162800ca4f30ce41188b56a4ef057c03a81b107ae49d6150839ea4e70e6c8d352718ff61ff4008526fa4de1af435f8994a4df1e743d283050ff6422a5d7c0ed175d49b69358a930e6e2c12935c72f0e7a2a52906cb0b0e7a2a6a031c0632419484e0319212a407018c901400b80c6002a604c06318111f2603187c89fcf018c7f34f4580c63d12634c06318d12e7e0318b9ea03f018c80f477b80c61dea646c06319193c2e0318f0a9e0b018c7824f1f80c63c7a781c0631e05004e03180128023018c008401580c60052792c0631e49394e0318e52988b018c6224b4f80c62d3a768c0631da1384e0318e129963018c6584c3b80c630ea5fdc06317f532460318c9097b3018c5ec4c9380c6324a5aac06316a92e760318b9c809f018c027405180c601425c7c063171d01d603180748f9b018c3e64b5380c62d4a934c2c92319499e2d085a316e949961a783530da605cc2a388fea4c71cbc1098ba305920d3a930c74f10021314330525f80c601b4008801500260104330525d8d361cbc367525b8f821e8a3d0ca25143a1efc3d0525980c6194c3278074a4ab061c2e44da58d3a3692928c2db0451421e0318015210d38c6031867f0d0238c2927c8e316920ccc00f5245909e45e2921c853109e2dec3598994a483018c3e6879ea47717842f485f3021d48e6031807516aa147c30f508b80c6005484552358b0648ce3148bd30c3e48b60c08e20a45717947dbc0c5021d23ee0dc88fa892b12547db8694a44b12e42c884e2a43b0844369520790a2214c3938ed90612092a900c64f0c4d479e3d2879d060a0aba8edc0630026004400a8990a3831e748e087a2a393213c45c879ca38b018c3fc8f030f4623048e0c6bf234f0c0c157517980c6129c83686eb0de228bc2ae82dd00e9096642c8258a29f08e439c8706a01f0dac46d900ea27b15fc23a852ca25b006c29382b097771d5c5dd512b86860d044d85129902a231a88fc62d0b3e481a710c1af1c41445e34d8cc4a22b1cec24684dca14f05cc5a4509f8d3a341c3d58daf0fd61b4468a8177058a))) (q (q (ReplayFast.packedGroup 6 0x23f464690a116ce140c048809326d6188c1c7804122ea0a9401f861f08fa26ec053869b274a213c3ca88bf0e5a1b4c100929aa74b1fe43cf5343a142323447e83e907c64d0c91b861f273e4e8c45e8589002a46529d1c7a30736189a9cfc30b164e0242850d0a126d6323436d934d273e10929d0c01123294e7e9b58c8d21421b6c9a688fd273e298c45a88bd0f3e4cac15782cd10814e7e9a686231806057403791a70f3e1fe42124c03980600429cad38f272a12aa9cdc75b271d42869cf936b084a23f4646939b26d64e7c59b80150022266c04580411376029c34d847d268222f48509399802a004439686d30ed226541089094a14342849cc84aca683187c31190e3265e4d029cfc8fd191a4e6c185934d270e2c9c850884f012213ec27585c9018a2ec29cec6d3157a3714586539b87c64d0c9c38e990c3e298c2c4923f273301cc8e04e9987c63a629cac07323cd4e1e1858f2b2381465662189fa991b23f464686e7232a4e649c383e9272a4e6c9c98667272e4c149ce849f0c4e0e6c1c7815300ea0c9c170539d914e27ea9cdd395270e108a9ccc09906060bf470a92370c4e02441c78153093e4e2a9cbc0110b0248da9cac67b27272d9c982861ea7232c645898d7315354dbe2f485e10bea02b28cad195270e109404c8e15191a0fa430f86670eba1d149b78219065e2a7a90fcabf243e2a229c7c54d08e212aa8cacc8d11fa1b6c42f867b23294e365618aaf06620e0a9c5c2e100e94e2681a8a82a70f025c70a9342a70b0cc41d58382a6ff08645634bc99792272a9bdcad313b22b423d0c0390f42296c5105357950a4c9e1988f5ca32b2154311861f019e4c12646c8fd07d24dac64692e302b64c1430f9195081a104498ac6670cf2229c95d5195991a23f4971815b260a0e3c44d839926d611f49938423235e026417e809108e64cac8ca9314a64f1cb420b8b35002a4dfa982ce1508e2024a646cc8d26d64c1444d92e311264cbc21c877709f6438c9bd861ea6433b0c54f5047a08e2aaa982d357260a32349b5842501320c2c18382fd26424c9a9a4c20126914c9e9b59326a6af4c1420e53278b924cbc971532189f60fa423e872d26562104990886926ae1d44994932704020a042f78050a6af08645608abd158a2b0c5448a9f09fb1eac27e535596321f8c58953058cf64c12995c4f70aa61672982cc8d25c606c4997861f0a9a11c49ab4c8d991a0f8c9aa9305112622d4995934311b2108a9c1c22705c14e065868b1b0d3a4c629aac8fd26564e041f4847d0e5a4d541f1861ea7030f8c9a1847d0e5a2cd400a801126ff362c773c9b513361eac773532b991a0f8c47e830b081a105c17e862702b60e3c1cc809111364caa99bce252226229c01a8b0d15ee2c6c56c86d30f9647641058ccf1f9e2d1c05885b8a65711cc9b2884111ba21964328854991b32341f19343084a0f8c59a8e998c4e00540088e99096132369959337191a10e444d537d91b2210299bc3e30c3e4cac99b841ca6db473444d5337916a224a995c3e30c4e4cac30f532f818e4cda995c09526da0bf4185936507d2210445a874f0ed21d94712932b262608649978a9ea6f722d420e5379961a2bdc5748b21162a3bd44165377958a2ac456b93759e5e2a6a9b6c4af0966006474c536589ee154c259534784024d1a9afc55310813b5e275846f095d23f647e936b00263b5c9af936526d94d7e35a86e726bd4dce56783c115514dc65868ab3153a2c5477a8d82a6db3b5c971838f113623f470a861f0cce4dac009841726cf0fa423e93638e5a4d4a76bc8fd1dae4dac009830306164d8c35a86e7094e12a43cf93671c2a187c045801306061ad40ff88510616173c51b832d07d24db4333875d26df229c9a5536d85fa0c2c45a859d10814dae0dc93698362188a9b3c0170b924cdc9715363a6c64d9635f934ca6c7025476b801b002e4b8c0ae933700e24d5e9a084ac9daf23f400d8ed726ae1ad4373935f002605640dc86251c2a148c9b0c75b09554d7e1a0830726bb0a9c0ff5359882e106400953579dae23f423e83e30c3e06e4009841726b24d5a9adce250da64c8c454535991360e3c31353578e5a0fa44fc93558cce4d4e4539328a6a32c349838b1aa68b2c144ec8b069daf4d143ad8ed6a69f06d42f1534d86160c0c3cf534b953a2d8458a4ed7803612c41f1934300e23b5a9a4ce25268f1b4c9a3532ba6562c7a9a3d32716194d1600d84ab00e2153476b9343837206c43124ed7802e3b5a997c07d158a2a2455e932f15814cde0be815c91fb025c47e8099266e109299ec21915894cde99b88fd012e005c33f861f22ba146c2bf815d02fa4cf49a0c4fb0b914cfe1988c52a67b006c25686b5267a1722602c85d180a1caa99ecbd31a6617bc657533791fa026404b801b266e146c2bf8581095613ec6e88424a67704dc09c818301f14ce657886a315dd4cde47e8099012e2cd4212533589f613ac2f0530d8c822bb2985c67f0c4923f604c834122ba0e6c47e86b50dce1d743a2930a91fb006c9868765095a153447e53338132025c21153319c4a4c963698d23155a084454b530d8cf24c32990c43d08762102986d30d22ba0e3c990839b00361cb430f851b0a5212b43a7876926494cbe3d58e4aa64b006c256889b068211f4992532d914a4c9c99180251a46) (ReplayFast.packedGroup 6 0x4f041c553d9972e1e542ac93cf8eca12ca9e5cb970f2a156495b5315a532216c9e585e6a56f1d643b284ac91674c54459858a972f2e5c20e934911fa4adc3738795279e2d541eb93d5192634c421153d586060bf417053cfa56e1e542ac841d172e11c4237934911fa12849e7866502a618a49ea840d27af19e400a53cf882e4f3c00a857b273318a40c08664a69311cc23887a5269a2c9c1cd862903724e629a3c8610bc14c5620b867f00294ade5cb847308e210743ca934924b24f4c5cb934909321e5492c85bd08de11c420e847d0e5a23f49d592b70eda0c949eb925907a210341f48e25262a18a41cd934705c14f5e3ca9349172e11bc2de865111fa4eac9ea52b78f2a4d24328841d172e11bc2de88fd2756006c2ac875127aa103412592b6a7ab23749988422a6c72b3c65e8aa8a6932e5c2398471083a1e549b18b5526924f4e15287a4a6934d8c20e879516aa1564259874f26ca2e5c237847108fa23f464983d7279e1cb421183e906060bf49a482e0a6c74d8c6f853d18b1600529b1c41d172e11c42379365279e11cc23e81b926c64d3459387fb00294f3e20b8419002a19fc402858a972f1e542ac8b97279b1d743b484aca79719e46fb48fd837223f29dcc86110aa4ede1a193a186823be25cbc795274219449db9259056a107431583e90e5a2e5c373874527720f4419382e1054a4f0c9e4d391114a229c60c8881110a411c1e493c70ce24f129e3cb0f1b122a5a9e2c9d90f621fac5b653c395664d2e197934aa7731e549d08651172e1d1425393b723aa2374998917da77245f4211533181324cac95e4b978f2a4e8432893b724b210742ac83e908fa1cb4256874f2786103420783d1064e4c4499882a5172e4e0a998ce2526264cc49a253c38f2a156425684f721fa4edc9d0865123aa237495e93b8a7830d04113536790a61afc9b353bf8f4a1e7c29487e1114a4aea9dcc423036a06e42f153b7a76e1d7420e879523aa4e8420c93b70db6129c02984110ca607542e1837302764ee29dec34322560d049ddccbd13fd4ee642f867b1a6632bc2f253b78f2a47542ac93b5a1fa4eaa9d9c67f101e0d729d5c67b1ba14e863ca939b19414d3e0da8df69daf2d541eb901e87170e5c1c582e094c719ec9d0441d8f2a107436d8ed7269a4d3c00d8baf14c606e400a534fa7563b5c20e86db269a4d3c0dc8424a3ab16f48ea534fa7563b5c20e86db269a1e541f4847d0e5a4d3c25385c30b7a428421281b503564ecc3a584d10bc54ece029821902662a2454f8ab714e20cbc5b0804509c22afc25a92f6a76308648ed534f994e4754275934f08494eae76b841d0db61e549d58617117a1e729d7cac31b3a2aba9d6cc0f15954eae76b841d0db64d343ca885f10aa2ebc9d085bd24b217940da80cd172e00f25d7c0190a562eba9d0cca723aa13ac6e843ed95ee0fb45594ed7a74219ec76b539f8cf2004a76bc7951dae4e7a9d3caf1274e2bda9d4d04716654e9e4ec8aeea143025c850539fa73e4e8620e83e90eba1d1410c8ac1157e2764563539f8f2a107436d939f11fa16f432984a70e8a37443c48d331c1e18a29cfc41d0f2a4e6e3ad8ca69923233464853998b1200525cbc2a300261afc5cb536b876e0ec4550536781a2023a701cac51626380c54d4c8d957a303c56748b98ab2323220ec7950ab243f420e885f0cf6178427d88b8883b10743ca93670372185c9c38424a6cf10743ca855921fa22e427d85e10bc6213c0da934d084922e62ac84b321c6194c2de935a883b4dac33388b90f2a10743289366a56f43f497b874f256e48bc8e152bd86164af2646d0e3191a12b29b5c795083a156487e86530b7a22e49ad85e31c2a06d4850535b8bc6388431448b98cf622e291fcd8b1dcf005400980111dcd442634c872b1c4922e63ca88b91daf00642388bae9173107447e879524b2156425684f711723b5c20d88d3100a442276bc8fd1c2a00445d748fd812e06c470a862891731e5420e84f70ca6026404a830b05fa3854314815d11721d3c6c248b9915e210220ec7950ab211f41f18ed726ca328491f8019117223f420e8628a1430264212442191ae3f6a20ed0a103722d5420e8015084216249a8c32726f910765aa872d0cce0c2c18391c305fa0c0c1f4841d17b20b84100935b26a1428600d80191176380247ec79519420f8c23e88fd21424d8e33383e926c542863ca83e31942323600c8baf917218a247ec019117219ec31448b9830206c40ae479587d223f464690a10f2a1b6c373934d175e12849b588b927324e5c04993a0a73345d431182a5071e1e7c9a1c82505c122e645c88bd11761e7c1cb8854917345d431182a507321e7c45c8c5c975f32343ca86db269a428447e83e9175e4d0c0dc93972732126c8ca5399a68606e48508c8d0f2a1b6c9a68baf11fa0fa49c79398a6871e549cd861e975f1e5436d90a1191a2ebc45e88bb0f3e0e5c62e4bafa142323447e850316ce00f45c5c04117a51e565d7934326d642843ca8b8b272e323447e83e9273e12648ca539fa6d60fa48719399a746162400a93a0975f19ec3ca4b8ba6864dac8508c8d11fa0c2c9a6939f2746213c87184fb09d62ebc2e48fb717611e569b590a1191a23f423e850316ce45d430f80911336024c15290e30f2a2e2c3cf869927312e2e5c589fa8f2b)) (q (ReplayFast.packedGroup 6 0x19449cd4a638e1e1d1453182a90e1e1b9c23e872d0eb61d74a1b8ca6a88b303c56a54378c56496415a85ab0c025114213832704324dfc4e58a0914822adc5448ac5157e2a7c44288811d8223941d482e11c7e50fc1518eb916c2264420380af286e3e2aa22c62b0432510ea208ac494c7107415491d50e1e298c2539426a88322149b58a9f197a2ad2a13c85f275639b42c384d09a8f4daca138a9e85531c3c3a28d4705521c3c3969440a73b174442a42a98e1e351c154875d1126226c3ad83a90dce1b6c64988211dbe1e7c9c782d11e1606243bb8219158e2ad42f7939c8553351c387872d05521d14a20c75d287f086490f543da80a3a34a1dcac11eae2a5a6c2cab707e22b22033cd850fc62c4c0338aee9b0b361458c53dd914e4f743f1938aa8731614268541b96663bb445253ff819600f29f8cac50c822ae29c5cabf07e22b42154cd470e1e1b9c36d847d0e5a1d6c3a2875d055212a44e0938b27fe1e7c9fe941b0c46270433393ff27fa1e7c2d5860127e217bc2e88855065a08641a289cb141229045618ab715122afc56391db14e202bc4518eb905c62864a1bc9cd1fc250d64828dbea7ff1ff4938801327fd4e2e38786db055227042548d470e8a1d743ad86e7083a4cac9c5943727f250d2a1bc095049e3e344e084d1104a20843cc943502ae06bc0d3808f08ae07fc1bb885118f54e2e7c688dd272a20949c594358cfa188a9c5c3e12715506ea0d8f0b053e4d229cad2dd0f3d0aa6387875b0db64e3c9ca879d0f4a1fec7c682a8a7174fe40a687992715270629489c086330c6417043e585ae0f92a19c17f1c1d50c631186270cfe3852a17c387070250b60ce8146a83b01441ba8280a66b0e1c1c182ed0531351ea0e86810c4610743878d47035e4b6c04b9335094e50ae2688bd29a8f1a0404b8d46a2ff1a0404b917f0c46153470a87f927f150a69a08074a84f0f0455a54258ff22312a10cbc7138d507699a9421166e4cac38786e70db61fe49fe879f284a507431188ad10824b741938321055d50763fc879f27fa506ca0e8f0aa84b50843fc841d1cd925be0bf896e84df09bc2275421883a19eca10542386e604c2a10c85f1d31507e1c1838707d60ff41ff8295139e2834595541da6824d22a0dc06f02a20244157541981c216e245bc8b70c3d505e228845506d239a2a0ace1517fe19fc46253358cf6217c30f9335271d504e9598214a82316e40ba85b4a81f023451b8e7ca81b031401e540b87d62b2aa04c79d060a1e92a03cb33157950166e28abea807204479553fb86a22aa29fac21d03fd4f8e8e8813706d207529a0c811053e1e7a998c157011d4b6e42e92da9d33231c5ff861e99434cc49718f1b0b912ffe2c18e148e1f1c3c5ff8ca11a563a649e6876900e2153425793e10c4e4fbc7c6889b17f6199c09e8ef30eee0ea493887a3051a17bc9a08a6b156a4e7653881c907ee10ba9a0cac715b20cdc1f5837e9d331c3c9f584eb09f62ffc65085631926226c4108e990eee06241ef900305a2500c9204eed87ee2ad274ccca127e92ffe23e8eed27f61c3c5ff8f8d21c61d3c29193cd1dda11f49f14bff9dda1c3c23e872d17fe4f343b4875100e201cc2a693e10c4e199c09e8ef3002e49c48f387a30d320a3415782e3273a009471f91131d32229c9f38dc514122af455b8a9f157e44ec625902b2356387a74ccac716422acc1db838697ff3bb438794050fc21ff43fd92bb1d322ffc9a054058e1e4fac3a784eb09f63bb49fa84a30b924fbc29493fd27e21e7ca01c84f2803179c0628ef8a7e317249f7852927fa4fc414f801127ff4aec05391db1eae26529fec6bf05521e7a9fdc559095a4f343a793e2a7b31afc15187a4a62f3e34291809527f2188c0db80d127b24c5a9fcc14d02ae4f6403a53f784724bc29fac4b107c601c4313879d1c42213c2f353e384324f8a9f9d3e51b154fc603a82af01de02429f7c61f1e36189a9f5d0e30eda1fdc6b153e58022422c8ed909513364dac51553e3957a2a249908dff157d4f66801808e9ddb4f6433d93e09c7f0cbc776470fa7ca32849f1870f09f64fac258807307c6189c0388ef3002e0acc3a78769083a09340d986792692224c4108e3ea7db29a44f98a31161a2b1c58a8a9d15ee0cdc11c884d0da616846c9922706be081c471857325dd4fae97187771e3706cc997470fa7ca32849f186670e1e438c257862711362fec09e83a91dd22b1c56c83371e354f969f2870f27d3199c23e8eeb8e5a4ca49a98eeb27cf10045624eeb88023baa9f2c70f27c21d3c3b493e10e5a11f499484eb09f6178c07e8d91243d3bae55e8eeb15814f8e30f933107c54f8687184ad0ab2187a9efcac507e22b5a9eecac107e22b4a9edc211156132863288ca08e1f1c3c9ecc4fb09d64eaa9e5c321108148fe33f8681247d4d26008815c9c072b1456b83eb1c054cc630f9341012e385271fc839061936160338af08e1f107438790e3095a12bc3b680710aa615649008b3522fe187c0ae8011100e0c7c42088ad1b091c3e3a7885d0ffe438c25684af1182231c0388073240220e4340867f02ba383c00b801105660c343878854972f0844983486587d62b3a3cacc8d110a36bc71f441d972e1d643ca93d924b210745cb93cb08e64d2447e846f10ca16f498a48658ece0bf499888650717) (q (ReplayFast.packedGroup 6 0x51722eec29d060a4d7c03a44f782a6199c00c86e7093612843ae849f00a601d433c8015053a0c6c17083a907260f4407c861d2656455442085d10bba04cc3f088a3290d06167c689c128120052005c00b09ee002c38d81849683347c549461d8db62152257c857119e395a0c2c1850552002c5a0861d1e66189c1c981531f1a48dc3ac87650ece4adc25780730aa60f9c115867911b651544278f4901e638f230ec67b1e6618725a0c18500160aa420e8b412726520c1a09274968319ec7998f8d0c3a0d0474c47999d1a2a5a30ec74d0ece48dc39689b513f626a46b98994830b002c0c284f78c3e153495b4185883a0aa430e818488830e743d241df96821e920c2c00b0eb20aa43b290e3246e266c3b389950e9a26a423e91771361002e20e82a90016110430e866703be06149e6854d246e189c1ca87a30fc21fe4a31418583be1074154800b088218740c293eb0eda13dc3cc461d93f2187490b479987521e6470c9237136251bc4ca4e1990a6187470c479988fa4c742a69287232a4c7430e866726860e9c15282ab0f3201d41e9818922f64c5c9cb41df830a1104333800b27d60aa420e847d0e5a13ac0ef93cd0a6a153491b889b136226a44f8899b0d361b3c3db921d0cf627ea90ec32f130a25840188c4b1c2246ac743ce1f1d82333a275c3411d0d077e0c2844100160aa420e847d0e5a077c34c8853073e0e8447d879b02b649bc4d8921d1335077e9f581850eda13ac27d844100160aa420e847d03be4656784917a83bf199c0ef861d07c60e842e48851280106163ae86e70db6110400593eb05521074396818521661d6c8ca8341055a3a4c0ff5195938219ec268866703be18749c783a110a20d0c895803d006225844c289a9132a27ec4d989f1232a08e4204840711461fb470f8c7b135e40ac1068dea83bf48dca32879c830b1b6c220800b055210740ef931d0a9a187490b8667030a4d0e1a1839113f635043cf4185a63a18744e0818518b94c7631383950f49077e36d89c105521fe43408f090f3e4ff4995809103be0a9462e92f3115a0f4c9ca5217868251a20c2c3a7054a0aac0c280749e131a041a1815b23424e5a220c61f0a9a4f34220800b055245d4152862302b2187c29493eb083a11f4784839f18a24f049a14f0996ce2e0416d917b0d7e3c7c7848012a2f726c48bd899a888f1fe490b44418552002c8ba82a50db61e7c373934300160aa430f85290c4605648ba82a50db61e7c69286e716ce2e041e8947313fe024436d879f0ff227ec1fb93be801751d422082a9083a4c7479986271f1a4e742238769095e226c0058395104220e4a45939e9b6f0bd4a4687e3144a2b4c3dd83fb1b6d52365108ad107f6387c5b6894b038e342aa45c2430619111e98e93eb088e1104396866708fa4e0471288a328ae411c369821129132a543f18a96a73b0aa498e8f331f1a51d41a0841d1d324e749e680730882111c154931d1e66189c0a98f8d0cce4faca3a841d08fa1cb41ca83e70652514c33c8013048635041865453961a2c6c6918b20a73b111c220931d27d61cb471293130cce11f491f531da7d6111c154947506821104712841d08fa1cb49f094830ed20a841cf83a907ae0f448bf9312a47f3894a2b932527b61b4a8bfd4672622348ca3d4e99873e0a9c9cf4447a8ea1104154841d28620564223876921c62cd40098807054e090c18f830c888f0aa4a3a844127d61074396876d09ee111c695943102a60d0423e923f100e0a9c1cf8c4f07ce0c6c186884103f2514a627c80711a64f2a223c2a90682107474c9483109e0a84783917e88834fac154847d0e5a1b6c3739475002e0d043ae875b00a645fc2208c9311360ea41eb83d91e16520c8aa938f01f2189c1ca81ff045a199c1a08373273a04eca4388a728da346c5568af1189e29fa220d3eb0db61b9ca3a875d22fe1d6c154834110aa107498e8f330c4e3e3422082a1073e0f441a0867926562374a2a444182a63ccc78580750aa60d0433c935d1d26054c02983e70752199c1a0939d0bba19e4a2a8447088204e4a43806780ce228aa43cab315ee2714542517f85520d0442a917f263a19fc4569485a656515298ec3410c3e520c70a82a12639520e30f86230a9a054c03a548187ee2b4aa3ad3eb05524e4c3338f33246e26a44da867b1d1a27ea9f5d4750e8a1d3c3a893eaa8f30d0c42a54758e8a0aa43a793e121c63e343968751246e51e42568073045651d2a3ec8a3222651fc204947ca8ff4c1c77287ab27b551f63f589df143a2aa44cb8b0aa8f72c1c5568dfb152d51e623e8b96a8ef16142c4872aa8eb19e4124c3410d764d741248012a8e70a840ff5471961a2a748bb8ab2972f26c44cd8995172e26d2135c26b06194f6e9ed8a9aa8df37ec4cd546d87ee2b42a35cae119aa2b22a34c2ad074d519e567934587ee4d12a32c7e128c7228c4fd546187ee517e56787ab15a5517662f8ad2a8b7199c746539da73a187aa2cc64115e1515e99188a2a8ab004c9ae8f0905f62102a29c8ad10a9513e70888eca6bb4d74009544d8ff24bca154c2a9289a4e6c3b292b721c6513aa28d323280d513e2ac85ed27df4fbc2e4544d85524e6c3b284aea897347c5435449a7222c82a23d3ef25c63854a1bc097265d4e6e3ac82a894c72bbc387c64116250aa638782a914c6) (ReplayFast.packedGroup 6 0x494e192928b282e0e7c41b882123ab0a749e8517f80ce002c2de85591d3243f42f08851109e194492c841d08fa1cb415493cd2426056c30d923f27a60a84994839f07524a2c8bf4e998016194492c85bd00ce156420e86db0dce129c3ae84a105524754314815b02b23a64428923f054207fc7c5824f11ba0264a42523f808200f42f151d58c361e2490985e0a1874a2c15284eb044e3e2e193928b05c13a6686183430c392dfe3ac93ce85674a2c1d1406780ce002c30c85590c56107423e87590eca1d9c3a692b721fa48bc2598019003616f492c865110b619f498a8855068a0a749888d4f0745019e9298f8b083a002c30c82b316aa019c7798b7f1d321564315872d23aa12cc3a7876919263894333847d0e2a2bdc2da85a327d947563a282b30eba019c929841d001618645aa8ef316fe199ca1e8f8b0e8a0acc649875d083a002c30c8b5500ce3bcc5bf8fd7953a2c5456c8a13158d2dfe1eb8b7e9f17002c1598b5500ce19fc34088cb265600544038fd68567002c2ac8e9924a6199c23e872d0cf60acc25993290e9e1da491f44979b5e2c22159c6792656494c33d80671de6002c2ac8e990cca06340c3806f02c6006c30c86670c56107423e872d09361d743a28f8b0566125ca1e8ac723aa2c827c5c67b05c60e8c1d082f9060a0cb442088dd084e113c1bb81110cce5084a24888511020b248898f8b14622ba49e186912203065c8fe4f8b91463e2c3d887e30fd23ae45b64f8b944a3ae47c54e999d32002c32885bd00ce1284929846f27564fa274cc41d0016186492c8559242619442de80670942494c237866708fa1cb49d58ef3053a0e8c9458e9911ba4402929c06708e6002c30b94091de547566078ad880cf002c20e82a90ab2019c9b084b080cf156430c921323aa49649298067228d494e1a082a1074d430e9d0861c80cf0d0c77c400b801611c4033861e994332845584ef38cf219f400a4ca195ea2a6c5858fd31505219e4338ee51559219e7728fef152d1c6e1cf82f908a109ae945826b00e9019e033871b10cd25be190845490cf002c2388473030a219c03387650e9a1d643338019083a25bc65084b300e23bcca18871526f1328603385ed00ce002c2388473030a219c3ac8ca092df1d943ac88db12de12cc03890c292df4fbc437862712de3bca433c0670e36019c3a687670eca1d64005847308e2107423e86271f1a061499b928d24a6219c42a839310de21a49bc85f51cd2114c992525380ce1d643b2928d001611c47c6933708e606143a6876708fa4de492993258e5a519c71293252621494e033800b08e23e34237801911b6216c92985e6a51b019c2f6800b08e2189c0a9849d00ea11cc0338f8d0ece1d64237928ca66f19fc2578014a51b216c98a885506360a741c993c105c127064e088a280cf002c23880670c3d3bae5718a971bd629fa033c00b08e200640338eeb0c4e3e349b6510188e611bc33c867d2656440400a4eeb8cf63baa8e6c85d25193c7643f87ab1e3921964328abc9dd711f420e800b00ce11c42398185239a199c775531d88aa0c8400a51cd8942006c00c84710c4e3bcc03782b302f63e348e686670e8a1d7433c8015092e50f45638b2115ee4c6e56c8641181d1c569ee88a2892f1d743a2832108aa208438a40678cf6002c238862700ce11cc24b889b07262e22942caa504222a3a880c80310820bec39544f7913612749424497801611c4313815300ce4c74239818508b611f439684f70a6a125c24e935307520f547128667266e29a44f98a3116362bdc5868ab315b24c6c8ec87cb04160cbc47f910106a14cde9a18aad13ce2b4c1fb933719c14d4e44d8066a687228c45387e328d913de00584710c4e054c27b8066a63b127c27bd2851135019e33d806686334a6c9e0839e84d70a7418c4067801611c423981851f1a189c27b806704d611c4313839308e62e22135c0670ea21d3c3a2883902a61074396826aa32b0fdc56a517b98be2b3a135c47308fa09ac039849d22f60b8c8ca5317842236928cad3810cce4d4c4308855065a50848ca947f155a29745128b1915c62bc4a3d913b0c823ae48fe5195a8fa2c1a135c01b044e01d48ca82e080cf054c20e826b072a4c5c396847d28a64c749458497093a019c3b6531d8cce3a6298bc8391042006c3ae86791af7005438ac24d061909ae6bd88391042107423e872d0e2a19e400a826b00ea1274994806780ce237293ad0470fc62c4c1e08ad080cf199c07b80671c4a228c99190470da61b3c1a6935510fe16ea135c29d04d60b8238acd7b00361db411384970e29465614e93d69af71b9c24f87158cf201d400a829d2535177662f8ad689ef35ec3a8800b08e2189c7c68473030a13dc0a9841d0bba19e400a88030e2a01cc2a993cb07cd1c566bd800b08e23e34313815308e6061427b8751083a177433c801510060e541c9807505ae1c5418645dd8036089c239846f0bba01d42a9917b1006210417c82fb073e2144395517b80360054158824b073e2144a3b45dd88e645ec18d85dd05c145ee00a9155059a0e7c4288c9928ed35ee00584710c4e3e34239818509ee11f43968d7b0ed24e04333923e9af7002c23886271f1a11cc0c284f70cce11f4396876d265219e400a932b063e35ea8aac57b0b12210274cd45326a6228ca3689c18fc6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e242f44d81802a37dc6c041258a521fec3ce411d823a1d6c574875d16360494396896f0b562c543518a9d0c0219e433e92bb05c608e48a78c9b0ae637b2849c62b24b2221434882b5220125be58a872d153a1a8c57b92eb164228c44f98a690cce0de46d38fab0c82221444086910f6647f40cb81c1269649a2346c40d12dd12561e39092823b0494333875b0eba002c39686790cfa2f2c24a8a591442278c5898a9515c22c3c55580a705c6228c4cb88a714be06842e285cd0bde034c08e8a7c892b2f2c36185ab1146229c6258f5305ea411c3f18a2513ce2c645718a971b4e3eac52f85c50b9a17bc0698a7f023a011464581a1092a2ca43468b4920c30f1c4424a5f914e228c17a862b24b2221434882b514bd2f2e45188a71ea60bd482382a90fc628844f18b1315de265c38790608553229c45182f51ea628944f38b1915c62bc43208bcb1a1d04963ad875d0e5a04941548b15153a2c6c35192eb15d216ac300914f097237b625b8b15153a08e45188a6915664f0c1978b4b1766068405e943493eb1fbc70f42a98eb604943ae800b0e5a37b45878aab065e47543118b6713ea0aa28eaceb927222aac7608b0f0c56496444088e5056a1ec48ea93c893eb25c42f780d30b8a0d4c3158201273a1bcc25885e485531cb49c8800b06ee4eac08a8e69096a17343159259110a0ad41d482a927920fa44fa4ded9bda27649de83e90686056c5b38eeba28e49626f6ca97155a4f1c19782391d720fdc203836301fa3bac2f785c51bda1792775ca9715c6289452e8a7f1dd60114106922504c24efe70f894b062d4ef652d89d9096a0fa49cf86f3142e4ed49d585ef0b8a37b42f053b58c460e8c16d9258a757045405685cd0bd237b6315939c92bb408425b8c3488cb35cc4da41259bda109c3ae83790e5a049453489f3162a2bdc58d8a9d16422acc35186411d82221444092eb05921ec45a4895d08c92e061028a63866608cc0f5446595662a7458a93c308160cbc11c81a106c504966f6875b0eba002c396846516ce187c3118789024a4e7c531412590a20e645c085e10bd217fc092812b13e9298e396875d0016298c42a539b8a4a024a531d391273a298c9cd9458a743149400a44659c9218ac9c8888511020ea416493c907d211944298e9102b60e82232ce490c564e74232834100c939260398e4888cb18ac9c88881110a0b249e483e907520e840c0866500e614d41f4862b110a0ea41cf8a170742056430d815b11020b249d081d91d264d742b0846515560f2475c91d5880e2db2232c62b11022214164846514ba28944f38af1155a3ae420383c91f8111961f4862b110a0ea41cf828d0fc61a8c52d8d1b0f0e00e425a932d08ca17a460391d4a743220444282c905620b8c048847b096a4e8455583c91d7223945b653a1910222141648a5b14ba28944f38ae3152e2bc4556914f1d7223941e490210d4e0eca748c6b30d6a0244748539d909e21443798a172722221444083a905920e7c1f493c89bdb1d6c3ae872d1bda187c286939ca73f213c25885e8a73b0de4475935b95ee2c8455991b715b123ae9ad946d27224a3445094810d4651ac52d8d1b0f0e1dfc01c84b7265a0bc40f182bd052e301c4a3809b11d54e6e68d8641265937b63ad875d00161cb43158ded20fb10745904deda0fa32fc315939126b64a34995888511020fa4a3688a10d4651ac15487b11a3600e425a84b9096e4cb42f48ded0962301c8ea8341277a1bcc112847b0a3e39228eacded0c020e841cf861b051a11ec3c3803d0a2a07644bc809b001141f642786f310a232fc8ea8a1720f94d961978d68a6b74dec452904726b6276452c8a2113c64d7e0b88b12a6b7297451289e702e22c628eac84f10a21bcc50b8e99073e0fa49e1927523aa22949bd904719862cc293acb131536362455851d5a78622949d3937b1832411c6cb92c7278e2cc44de93c49d330b6c1f346e7936226a46c489948553296ca3682a889f70b6c1d144b18d661ad401e441d956632f456c42a9a4ea2292033c01502b218a2005c00b0552194418c80670ab212c487e841c89631d1418c42a98016156415490fd0632019c25885bd268d12c6154800b0ab243f418c8067083b12cc27d934685530c6400586db26be16f425093b905510f8e4308be486333a6437383e300161564033939b0cae12cc27d90fd26b63a6437383e3001615642588067273618a40ac8b5507ae12cc9b290fd083a1da444a882123aa0c629cdce990dce019c6f8536195aa0f045574b7f90b617a2373c00b0ab23a645bf800b0dce4e6c238849b26c2006432b80670c52057464981a71c4211bc74c935b0bfe03e43ae936ca73310048a4539595822b1c55f8cd515694db602994228dcf1b9c74c8067001615643ad938f095611bc314818102b201d49b083d7203e20dc41091d525354d8674c935f801615643ad938f00ce4e629a9cd73162d4cde0b98ccea65b08e4547532b955a494e65e8ad29d333a64033800b0ab21d6487e92989d333a6400585bd0ab2494c9da531587d62b12929c00b0942129c20e8e990b7a509a8bfc6a30e0d3a66005865124b2194c2de80670ab218ac20e847d0e5a3a6487e85e1109e21448bf8471093218a49ad93d30eda05649299329262a4c9656b8b1319aa2c6298ac88128c24cb2946d34328b9) (ReplayFast.packedGroup 6 0x240c47f894711ce0a6c5315395952e2ab45838e251c961edc58789e7144a2974a3d93c70792347c2048fc98fda3f225a0cb41152a2aac98b8b04968338943f188a30cce474c5a04b85948e1b4c3d6894112ee11748a285151709474e6d791d31721465607e811e9d072afc3f18ac08f432ae46e68aca8e332ccc9ca40df8e321f4406f875d278a1cb4a1f87d10d621bcc3d08893203e0b6c5aa44f18bd213c42f24ca5830218a25b8c27d17521ea45b847198e3246546528e82a79301145424e8396422b1c3df86b1278a2acc19883b70de63a0c5594e09851a3822652c719232a1efc3ae93c50e5a329290fc1a3243d4f0e1db83310701329665293c3157d32963588ca516654f0e71f94210d6228245208a89153e08e45b08363080e4f0c652c7e1194a1e7a9e1c8a30e0640043848a470d4a238c05893bd96e20d4a90fc199023d465638c875b0eba1cb48ca921f158d070e0e188eca43f2c5458d86a315d22a7451889f314d20cdc11c8b6107fe0ff41f58bb31936453c1b187e5096e02f497780871b7e238c4a9891d052a07ac1018105062e3fd28cac75d0e5a4e4438c875d0e5a487c9e193c9161e0cdc200919521fe220a8cacb0f1666288452c8337235646042008ca313c60eec9de8ccf0c8a46529e4cd7328754f163728318a7872a547d88a96a77b296451089e3161e1ec419b91ab16664604667538d827a4e329dacd73150d4e766ce8ab292df4a2c31387930a560acc1d285d507d20d0437348eb87ee2b5a417c3d105a60e7a38cc0df0f521cb43df875d0eb61f543e98c45105620bc38c939d2516054c47581b9081a25bc92c862722ba0054297539da516054c31188eb07d218ac9e1919591024e42475c45108aa07441bb471991d6199c3d4871927392f2e8ca8b1e92df199c5e58b1b12de2ba29d5d2590c4523ae3d481530e5a188c0a983790ca618a428688eb273b2c849cdcad916622aca880d10115cd4d0e35a86b30eb61d7498183e908224e5c33f9342a72f106420b801112b94d0e049815b16ce18a431592750f122f4c07e934315562a1c985c23906c94c0e427867b136d4a462979236a203190456d4ed7a72e2d9a6a9c015171737dc5c5411d80161bcc6a9875d01be285c08e822506823b5c88088d31d32054c98183a6a203089400b8a172202105c208838f12ba0cac98588050aee2102880c1ed06820e9c0a981591d324a44009867f22014a46403832106193b5e1a092911dad04763ae8a1701be0b6c11085d5166a04744aec3e9082e10644ae4b35a7362cd208eca170cf604729a1ccbd15a236245454ff18cfe3fc26bdc3a10c3226da6a9c0df00161bcc6bd88d30eba285c6a9822524b20d0465f9291a6060e7a6a9c75d142e0b6c1108d530baa0fa445788b5082e10643738855248700541cc85250c51440640288c49af7002c6bd86f29dfb217c4db4d7b8eba037c50b8d7b044a49641a08ed7031a32fc03a84110aaa0e9c627861902b24a444624ed786820e941cf8153082e10449ac8075065620142cb88409af71d7450b80df05aa0b6c1108e490baa354c1f4841708321b9c00a88050a4a21042bc89649aa7285c27d86190239257684580a71b12425208ec39f10a226da06fc00b023a037c35886f30bbe1e86358875d1042285c3cf45df9dae224a06fc11d0e5a1d743ad8c9301be1a6442986b30d6a177c57489fb02b644045598a9d16362c5497589fb015e2b6451889f314d20e9c1468b81278608e48a783f5193615cc25b8b2a8bbf037c08e8c930eb61d7439685df0cce1c669a194812755177e35a86b310a6177c38c8b67248626d46b989a88e332ddc32a8db1273d177e04b80990126056c5b38b550846451a06fc11d00161bcc10080df1566177c1108b551aa5177e08e875d00161bcc50b822505b6407c2ea8837104227ec2ef8efd2739177e50b822505b617544fd91011af5037e3ae800b023a1bcc50b80df044207b45aa8893113620dc410883907b201d42af851b0bbe0fa41c78c430c45177e1a083a7061a056400940df8eba047400586f31926285c11282db1136175406f86670c3213ec1f49343275517561a1871881bf002c08e86f319261d6c3ae86c30e5a089403782db1136407c3158651106e208407c80df136a26cc4d4898512c226544ff89b1003a296c68d89d907f623944ae40df8c56089416d806f056a285c100939d1af60fa49d380df0c360e9419688a51832411c9e390211ad21f8c52c8a2123563d0a06fc3e90c5211ec3d0806702b20e6417181d510aa177c2ea8373026a315c06f53aba78e2ab206fc8a51832411c9e387e314b22a5453e832f2356477411880de9af7089416a8a1709f605646bd539d8a4a13242c5534b897e11ea912d40d0b954756311861f02a6147c03a51d38c56143430f4e7182b62d9c8a383a10c5249640c6854f0cc936ae92c85cd23a6171208ec00b0eba04746d586b1024a21ac95d81592202485c738510187d24f0a738c6f309f7285c27d82249b5736ac08e875d00161ac46528e710f3d421e00890869b5736ac08e486b8ffa21aa6d5c75b0eba002c8ea86b1024a1bcc50b879f0fc21ff46d58a17276a056488051d58eb61d7400586b10de6049450b879f0f4a1f843fe8523114a0fa488081590c460e8c1598cbea203285c6c0801310a23c1e78382249bdb)) (q (ReplayFast.packedGroup 6 0x137c4ef8a55143a2bb4585930d1b4e343c44288a318961a3c16487ef0a8625fa26fc05f01be1db4269872d09be270c5008a39151e2a6c6d38dc11a1e384462587b712fd137e02f8f5300be037c3b684d30e5a137c50a8af513ae37046d38a57046e312c4bf4b3998963da445346cda1da3da226fc6cd0d36017c06f8b410eda134c39688a30fc21fb43f78d6d00723abc26f8c350a6a1f0c291859b0abe18ac348868f137a2ce261ac8a707d2134c3968c350cf219f46c58ab1267a360c94582ab0f52314226fc72d01be1db4269805f0d9a229c1f488a30fc22d0473d807100e614d497988530d7e1af426f89f11ce24f9a26fc69b17aa00e445187ed09bd39ee39680df0eda134c02f86cd1d5e1a6c5ea803911461fbc3f688a707d22d043b78c3515624cf49ed8d831bfe1ea42a3848721864f1c8ba81971cf530d634d803917aa30d2325cf690c96439a757c69b17aa00e445187ed15ae30d66e084df89be4fba366c69b00be037c5a0876d09a61cb45ea8039046e3d4c3668af51862370462588a707f62ca470f897b27ed1b3634d803917aa1dbc61a8a570d993a761d0839f02a650fa61ac2370d3600e45ea876f1896229c05d86cd986a2ac205dcdc127d9017e06f8b410eda134c396866720b61b3402f8a9515de081c55f80bb1a73324c56840bb8ce2278c5108a590ede109ca368dcd017632cc1079038840f1f0485382a507ae2d142ea89a90d7e0d040929215259e0e9205dc67119662294188903905e63cfc218827b040e0984345804911e623d47e78f391691017e333872d00be270c5008a39151e34e4544807d19262a2c1fb8dcd0fde1a6c05d800d19861b4205dc6710cde2ca448a80bb1f0a3e5c02e800301ae03948144d398f82429c15283d7168a17544ca86bf0682049490a83a502b2422a05dc8a50fde2ca470f8b4912960c5479f405f8e5a017c05d82c399262b2a05dca4d10fa1dbc26983f727d602ec02e8671149a1a6c01c8bd5114a3f2455240d78392492434b853f24b902ee33882370d3600e43378b2913063a745ea87bb169249745d181c709221174380870711420954218405f8f82017c05280a10146324c34b8a450c5634e4219405f8e5a08dc34d803917aa134ca34805b00be282c10782c31bfe098c243866f0ce2456470f85a311e6012406b85b70d16213405d811a8d9b416c06f876d09a61cb47578a591442278c54a8aef16261c3c687866f0ce222143da87b728461b34173d039114a0b9c178825c8d9b081c36685bb0b6a05cc67e54239442296470f947d16d93abe82d80df0eda134c39694231386280451c8a8f153619bc33886411b82343c70887b71652387ca31947f169225ec7574c318f6e30c2a11d05b01be508c3b6547f8cde19c43208e1f20f22214a3ec97b02de51d62ca8696a8471cb4269947514ca2bd4a118a0b041e0b0c8b25475a8ca295c6e0872d046e1a6c01c8bd509a619bc3388b291c3e2d244bd86470b2a22140b78696a8d31cb42699423846e1a6c01c8bd50cde19c47c294231b7d519605280a1149a190434b54638cde19c45948b4928ab191c1e28884846f08dc3f79226a8a71524367544984720982a1fc2a500e939961e28e65110937063da8dc124b900e601c80370e0d137e34d93d714ae2f541088d6f0da62d2466788ff090e25b41198fcf09be239aa1ed0f51479416e33380df16821db45828a9320b650d455e8c9314262b3aa1ac7c1214e0a941eb8b450baa266c35f834109d6049443583a50362004a853cb5522e9416e5858aed143a29544ef905b108e50c4986866f0ce2343c44285b50b6e2ca41648547214d50c63f78b50a0b72bb450e8a5513be1dbc269872d261a19bc3388d0f110a0b2468f87ef010e36fc594899f176a1ee4119854720b5509e291855e8db30c4c36c4d6f879235baa11cbb50465461e322918692ff01845a4897f165216544de86949adb1cb423e8d6d06314fde5a485950c8e071c34953ef9a1e19046d390a324d222129f6cd9713914fae6618a0aa7d317ac11c870706ca12d407e85e2a7bb228468f4233800e08cc25d8706a7af123c3da86cea7a3330445353cf91de256466788a3114e1fa48c08f6907f60f2a9dac00b219d45463388dbe9f0b19c406c4cc1992651b25c2c57108ce12ea5a0c0df1c4a1cb45a0887d170a297451289e7160e2c3c5568a971c9608443d4800b0da645442a38af1090e30d456988d919820ad47c28b5515820f5444e4cc18f7626644cf890301c642ec6608352986b084436984871c96151c8c88c350fda4f1c1fd93b4a78f387c4cc87bb00b6498c19a9158a76b330c3dd8999133e387c48189bd1ed70efc2174c3584221b4c243919120021c0438188a3114a15c40d28a47186a413426f4b8581be2d04712872d170a2a545558b051c9608443d487af0f5a002c8a88aef19262aac54a8b0504223daa8a8c6510b9a226c06991509ed72b444f18a2114b24f1c3f493b5114e0fec7b593cb81c60efc1ab53b58fd21fac33893b4a78f2b4445188a5034a0fe433793b593c6288452c8b6d01b20ccc72c4b859682324c06f872d1a3627643f188a314b638943009467276a2e141fb8a8a970b1f2c178857121ea1004725821117094e568a287869683037c5a08b1316162a6c9aa93f69683037c3968b412729298e3208ec12042) (ReplayFast.packedGroup 6 0x2b441d48f8b0baa08744d44e718cce40a415292ff0cce40a419282a500e60ad49c193dd02b60d0c73885d50c520f4416d852911ba167495e8f7901da0944a0e53dd936200c44b0898513e219bc3388dc122b33b04a2740d980be1da439680d922b13f561a68aaa81b31cb402f876901be199c7ea80d922e94ed6320801c81b31a6c01c8bd50cce4e0c9da82ad05564f1c33285230c52056c4d8801d136626144f8866f0ce234ec708913b041603629e3c18b02a618a429487891ef227c4047803d12ae17a27bcc3431ce23de400853b58cce4e0c97c86650a461e8c3d287fb0ffa213c31481591b014be6315816302a6063475383a50baa0fa44298341024a21ac04792f8a7071af4295812510d6019a8b5c1530c513f5672483250a062d9c7ea915995c22bbc589870f155612342da888522d616ea7eac2a500e61a6c8ac93530d7e0d0480193f50fc23f529a9c9b113e200748db89fea69751b445252ff8d7e08741a0900303fe1f8411692f0a5971afc4358012a2b34a2c16180f6a187011c2a184e485870b842ea8201043a34ec4d9405f80be0b0c3d48a9901be2c245888d83155d1e3e0cb86928acb47643478b490aca25f43c742c38586324c02f8aaf15322c445e58d8886bb194486742c380be0b0c1ae4a018c5636ba1aeca990e5a4d4c58842c380be0b0c10c8ac28587430c06f876d00be2a645848aaf042228041ae800b05852d068438159228e4eaa4b7cf1f13fa1af4965435da42a2c74005866704322b0c1ae8b41251625bc27592fe96832d045574a0180be037c005876d218608645618a0122b24bfe41289fd259f056c1a18e71181a0e9c33e82ab00213c7e35f83411e3d430e06f805f1532430c584515993f213ac291928aa1a30d0c73850c3955e084458e8b41a6c235f250dc3f927d928064b785290ff627e49d187a31c9249cc606496f881a103c843435d8ff61664261835c8f1f2ca42ca81c10d250e2e4fc815b13f908de6078ac280bf037c3b68b4100be485411b838b0f521f043e28ed1161649645548b3104fa2b3c4b78abc871708dc06f876d1682017c90a838b0ca2439c5ef438b8016037c11b8a93160a287452a805f0b562d043b7876d16162aa410c8abd1d820e2c45182c31896229c3f78acf07f62ca459883c1197a24544c186450f720834189801f06ae286c3c7438b81be08dc5a0805f04322af43b692150cce28041c587e1114a0fa48619029a4b245d2500c0df046e2aa410c8abd1616287452a89df159e40a45988cbd07f21a2c322924b28c5270e6e28abc904b1af4295934a846f037c3b68b4100be08dc32887c1276908de06f876d1682017c90a8825046e1ea43e28ed124b208644e18b1315562afc598896f15a1270e06f876d043249643d4872d0d3628044b789c294032a7c7258a8892df054c4b74237904a037c3b68b4100be002c11b8a95162608645558abf0422228c3f088a705860fa45688c17078243441ab42378e5a037c3b68b4100be209400589c3046e086454482c391461f8416142378e5a037c3b68b4100be209400589c309a650f445187e105864cf411b869b00722f5450042c3a42a0b0c8674a0194ae37046258da712fd270e8ac89c3140228e454d8a8b11462a1c3f687ef02e237041fd8c311d0d456634d84d311461fb43f78bd5287a00e462f8aa115ae3b048d4913b12fd305e3159259110a0a941d48c50904b037c3b68b4100be485433385eb104a1f1492c93ab0e4a1722412c0df0eda2d0402f921522b217ac338866f1626278c5108a5900164b3c4128abf21da28bc2e280750c560ad444087b516da3da460b88a4904b002c33385eb242a0e2c94587e1104220943fd87fd114a029c1f48c8102b2179490985c4a59f037c3b68b4100be48548ac8b1315a24b3c55f938b076247c2967c0df0eda2d0402f921522b22b444f18a2114b251b481452158f86148c2cd84a30c9e157a8accb4100be199c8ac87c524b24eac392869b1ada17328acc00b01be1db45a0805f0e5a456454d92150bd619c43378a391402270c6e08e11165236fc5da92cf151243b45a48a2f056a01d2967c69b09a60e2c3f09227114a1c0495fcb8506b30d644265215947228044e18a8b237f37046188e1128c5456634d80df0eda017c39693dd0d36199c9f4438ba516199c1619175064e0a94801938285874a2c92c82c321860c9c1c5505b8142028c21850299682017c33388a50fc240a42818b6722ea400c4d8817113e140a63159259054a1e7c42982c30752221493a42c3a4b20a9481487a280bf037c3b6805f05862c149e88b1315de278c5108a5909a61c3c6d38d0f1146229c47287b50f6e0bd44bf44dfa8da229a161c05f01be2d043b684df0586416a873d287237d416e649917a97bf086455e42c38f82002c7c284d30e5a0b0c5ef8a8ea07300448454bdf947228044e1869b1146312c3f78eaf0c5618fc321897f04320ad45448bdf00e90b0e3e0800b0e5a0b0a505c5650e010b0e5058c5f058540a630d83a494173e142698c5f1ea61a6c45187ef0072282a7c2c7c10a46166c32a855e9417312c5ea869b0f823abc315863f0c8625fc505820f059237fc2d98f851f93236495f4f8586ae2a82757c6910d1e26f470f897b0b2a123c2a186ce9cf7148c2cd855e986b3a7476792fe89bf017c06f876d09a6))) (q (q (ReplayFast.packedGroup 6 0x44ec76089d31492284462588a30fde25fa05dc76f01b2037c02f87690e5a180405d89eb145229845888b0915ca2c745798c4b155e123434d8ba527ae44ec6b7820b199e23fc4ba8fcf0a32213419a88e708db12dc23640bb8ede036406f805f0ed2094c396899d0176270c3b7899d0d36192c4f78a2d15ce2bd47388ac5156234ec16394228c971dbc4fa8c4b0c96285452689d715722a9419883b71b82367484f88a7070a3da44a0817502d60d5410593348c971a6c625848d1a7600946e08cc5222600e445387b728d2192c54f49f593a628445248ab715b62a8c6e0909f1ade2ce24ceca5913c62b845828aef16262aac89d8d6f1146229c17a899d199e268c3f885730ad244524cecd15108e353205dc0bb1616228c45387e107d23c7c967899b0d7a14ac50f879d0f4e0aac779911681771dbc3b482530e5a1a6c05d89ef145a29945738af51ce22ac42468d3b0426082c4ce85490f7626644cf8fcf27ed02ee34d87690e5a37045ea8e110072312c4538f5313ea02ec07b8aa51596369c89d89c88177229c6258dc10d36123469d8cc5058e02eca3493ee93eb27d456d54699ade082c6678fcf109a41961a585b89d5f102470f46cda13e1b324fad1011d5d036606f805f0ed21cb406c8b09163a27d48328b16a87b123469149f581b22c74333805f287a2abca348ac313ea49649d585030c3e148c03a814d02a227f493887a904f927d658882b51586298451489eb275e19144fa5469955e2c745308a2913d6199c81487c5064a4e0c74383d115aa2f2c0b8544f8d364f5c41687b713e950f606c8af3163a017c3b48ae501be2c245888a61145227ac3968aaf0d364f5c320869b22762cfe2468b3e99fb16ec2da80e319f927d6337867121da1b3466789f511493a1e15285d518f227f21c5c38b0c51036606f805f0ed21cb430080d91c4a3a1c52a8b0526462b7c5838b0b1a36296c4ec82f10ae2291c25b894112ee33b420091450f660aec4414e8781b2037c712805f0ed21cb43008e8714ca2c4c58c8ae726aa486e68d8a5b13b20bc42b88a47096e25044bb8ced080245143d782b90da13a1e06c8e8700bd42fe55683b715813a1e3b4872d1d0d427e3db90de9d0f419452e8a2513ce2c3c6e08e11155a44ec74350658cce1eac8e991e90fc61fa452c8a21213e2b82743c66f0ce23a1a06cc66700be1da406f90bf0f521f1476880d924362c2c6878aec81b342fc76887c50f52036433380df00be1da4129872d20ca486e92c93ab0c3e05f48dfd0e30b9941960b190651ce2432e440827d27e141968f49065237e220c44083b90cde19c4320864515de2854526944ea17f036433380df21964abc85f921b24b250f49d5521b81b2037c85f921aa87b187c2918075029a0544938899aa17f432c00580d90ede199c02f876904a61cb49f590bf13de28b45898ae715ea2b1434d8d3b1ce20b1c83294238662082c4ce884d1f9e15244cc87baa0cb2bd45738b130d3634ec73882c7091a2b145328a2d13de1dbc300866f0ce2419479d941114a5419642585a32316076c0ee922711421fbc1c48381120205a483253eba4b24eac30f85230e4a173285fc0d921964abc333872d27d618ac9f890bf276a49c40c8866f21da19043228aef142a29344eb8aa51c22387c89d8ccea7d7221444082c927d542fe311861f02a242fa938c6bf024a49c400953f7a822240a8dfcab715724fc455f882d237e2212957c01b0d7a4aba8dfc7b5156e2ae44e58a0914822afc24691bf0b7605cc93453f5891a2b2a9f6c9ff013a49c63fe93fca19703643b780df056a432c4ef8a5516162af48768aa91b3a09f432291e4a4372af4585930d1b3a2aa2865c06f056a002c06c805f0ed21cb490d8b1315ce1a6c33786711aae2ac493889f1015e2b141988a65145a27bc9f38b3306be3d0c3f78ce50dfe2dd4594848121962d22938d0030fc24f9c4524d578d7a14ac23d8d571e05486e33380d924e2002c02f93ed23af188c8eb80c70b99475e3118503064a01bc039800b02ba486c9fc81b1034e31e441083e108ae0da48eb85cca7db036415a872d0c564fae44288810f6a19bc33891591b3a0eec5558a3d138e2814a27515993962a7c5048a4122b22afa938c06f01b2199c02f87691c9249c45168a6516262bd4562869b0cde19c4311861f1c421e242f185ff27ce044419b8b3301363d0a938c05f0ed23924281806f27d6486c311861f1c42055c3c492712186300a9f5c325200631e43f083a9110a2ccc9f8521b811e486a861c29f0f3e213c2f44c79843a0a8c170499d93de28b45898ae715ea2ac434d848d1a7616d410585a30b42239c7e78c79133a23cc2dd87bb01c2430a9f4c04709c94f7635e852b143d4f1e55f8c0f15a14be655b8c0f1591036633380df00be1da406c87a90f8a40a488b92cb9ce22c2a88bc7a9110218ac8ba4e7196262b9c88b8af481b3199c06f805f2706036458592f920522aa4738862b16ce188c30f92cb13354be606f80d91616017c3b4866727062aa49868885075239c48ba92f9055a0aac4cd93c702b619942918628a5f34be42ea866513364bfe29189f89ce301cc1528cbd110a2b3c1d48f8b0baa08744cd40d98cce4e0c02f87690e5a036481482a51ce22c4c55592ff0c562d9c311861f13524b2e0ac852925954bfe0398cbd110a) (ReplayFast.packedGroup 6 0x136c7a98e8d114e312c5718af11582270c1c249c984a6296451089e315c22c3c5778cf9091a34ec59f85b52316212c66081db19262d5c9bd48239c4a0de44118a55160a4c8c56f8b07114a326c3808e8d0cde0bc425b8a47113325044bb914519d9208e4118bd50072136c7a98e8d15c62bc47e68b3f1559208e52c8a2113c62b845878aef19f22cfc55544db97aa00e410384db15e2293441144db80722f5424691130b6a212c26d88238fc6486a26dc48d0b762ab459f80e114be0c662c988f527d1081e5248ae315b6276452d8d1b0cde19c467c82f11222387c667897309762e14243941081b302ec18c80d9040e136c3e0800b139234e43e089c92511081e02f80d9063202ec10384db95863e9c81842079132429a06cc3190176017c06f80d909b6081c3e0800b1392439c03880730a46509c91b89f91046266c35e92f293932d5430b861913e9136e3b4872d1452272463c84da93931cb43b48a290f82002c4e48bfb1136224c2e688370312509c03a83d71dd127263b48d4d0e5a28a43e0800b1a721f044e48ab91f4e3f2456549c98f8219e433e89c89a9b1cb45148c798f82002c45188a70fc20fa463c8c351a73148c2af8837112531e6429879f0722226a59cd287113928a63e08b550ca2185c30c89f51146229c3f08c93143e4e2c34c8bd5007228a24fac3d7054a4f4c42983a481b30c6405d805f01be0364a1a8207957a3e9c4fa40d981b2081c26dcabf1f4e34e206cc72d0ed2136c59c88a30fc2036428187c10c46187c291852927f227246e28ab89393167445388a30fde1f84625869b00722f546e289c8982f123452f49c9956e476c6628d3b063e0b1c9be89c881b31a6c06c4b398f8218ac5aa8b390d1e228c453858d0fc24d44a364b398d362f5401c80d914533d4c5aa82b50c561dbc43e88a3114e312c3f78c931b0a27247d383851596270e48a8983138527267a98ab9156a3f348ec89c88633037c18c8b09162202ec33387c100be1da451485030c46187c29185290f12158c41093f924e2421c4fe81510196430c03a4a298cce2d5444c8ac31666199c5aa86710cde1a6c5308a290fde2ca444c8ac30ed22b9426d8af3091a28a44f5872d155e0cc452fc84d1bb21b4a44cc3250f824e0c1eb8e868633037c05d866709b6017c18c8aed160a199ca1a8abd280e19c433788a1113127d66498ace92db0eac2164899943a29544ef8c93159e0cdc5ab9267226a422226dc7c100161944311861f1136140c44985cd0a46208439293f907ae4cba18cc72d0ed21f0400586670632194431185c50b9a12f62f7811486330c6451089e315c22bbc246866f09b6211c34f85b90b6a1a2488a84bd12da43e455544db8ce212343338207157e1f0469d84db1982229226dca2114b2199c3b787e1114232cc17182ef09b6140c311861f0a4614a49fc80a689b718ac2da85bb10963f541c043198cce1a6c06c803917aa0c6426d8899114a1c0491381a505e2297c2b8848d1a76331488981db058e2ca48268f970b69226633387c106321a6c06c803917aa1dbc43e88a10aea1fbc3388899091a34ec6629113058e24044888b291f2e24644d089c29133188c09e8ab9154a0cc49c290a51131136e18c86670d36036401c8bd50c56195c6ab89f5114a1c0491381a505e215c452f848d1a76444c2da81db09b5297e5998ab893eb2d5431587c10ede1f842ba87ef200619c48228b55056a18ac34d803910fa18044808911165224644d089c3157200740578aa5066221342d48481096e1b3c26e85930f75270e34d803917aa123469d8cc50b6a16ec3dd85a3209a01742c992490416139408c80e48633199c34d80d900721f043b78a4915b62adc337867106322a8c198884d138622842018701122225cc5c249c38662188c09e8899270a402a18ccab716aa2ccc15a86710cde292434d803917aa21f43f78911165225cc4d08aa3066221345c2904d186e076c59282c38da6151c3dd40d98f824e0c85383d7064a0a9463c82c30baa007205dc0d901760c64451899d914e1004741497f9d1a2b8a18cc0bb01b2017c3b480df28ae1cb406f831906f23894300897f14b228844f18ae1161e1eac3688da71a2a348c4b78d0711464f3c240902b0fd61fa4105893f12ea0a5c28a878492ff1cb406f83191c4a228c4538c4b0fc61fbc52e8a2513ce2b8c4ce896f8f6e1b44162888286334d5445142a991461f8c15440bb863202ec56180d91b891b363d48b3081770c6405d80d91146229c3f083e9259e3c7c4b789fd0f8a3b44295925922990c6606c80df0632270c06f83191616036402f876915be02ec45383e911461f8450e8a5513be297c78f92cf13ea266a18cc31901b25014453872d27ce312c34d803917aa3d4c4538dc10d9a2a7c89d840922b1192e7e18a9e863302ec06c872d06322c4c34d8d6d0a32228c45387e107d23c7c96789f08a3314ac6ab81530ca6189a18cc5190176036406f805f0ed2228c45387e107d225fc18c88a30fc2229c1f4897f1e3e4b3c32589a913eb1af4295850323663bca325c8a707d24b3c45187e112fe3c7c17a872d0d362f546e0864b0b8a17bc89d8f1f0b9a0454313852b24392676757902a92ff49643e28c168c9700e47a989b1212614ac8a68d5686330c64871914d1da1146602f876915ce2b8406c8aa31b82)) (q (ReplayFast.packedGroup 6 0xcbc15e433d81be017c5868b150d362c8419e8ac7071e15946b68ab304fa36743d48ef50c56475c9f5456580be0cf49bf438f80be0cf45638b2115ee19049ce433f9f9e0cfc5a3433d80be08cc06f8b0d162a1a6c3968ab3067a0e3c98987690c3e14345748b0d16422c6c3e58ef506f21a6c4f98a692652122c368820b23a63b043c287e71e010e3e5b38d270a064a2c4fd87c325fd0cf602f8b210466037c315833d15ee49643278cc107a21f1415293830baa3e2c68089fb043a4f041d2433d8c56017c1bc8b2101be2c5418ccb0d0e5a36bc34d93d7156628c44f98a6922762cfc5748769153a4c6410884872322298a119c05f01be2c3458a869b067a159411985b3158e0ea458f8ab3066228ac1a88a9d01a635b493185cd158e2b64559872d19b61da45748a3113e629a457b83190c7e1c62119c565067a017c06f8b1504660cf42b283d907ae48e402f8b5516ce27ec94387d70016037c3118dab0c3e2e7c1ca838f02b21db428d88211072522c95d4233a50e1f5c1ec83d724722d545b389fb25fe08cc56c4565867a15944b5846d88da225a4b5c05f01be2c3458a869b0b6718ac3288b55056a0c663968af7158e2b6451889f314d22acc9bf83ab066240847978cdb1ff61da465d8b3b04162ba452f831919f9159619e805f15b22c5406f8a290aca08cc658846d9056226a119cab30e5a2c3458d8b1f0f961a6c51889f314d22bdc67c82330c86333c47f85b30ed22ba42468d3b04163f3c2dc80db0c3e2d1c286846c8b672acc5868a3113e62a749c08211090e16cc85d8353066a239a119cb1b0e5a2c3467c8ab30f961a6c51889f314d208ca2b2c05f16362b6406f8b0d162a1a6c51889f314d21cb4315865116aa2bdc15a8cf9156608ce81092e515d21da454e938104224bac243856527961a6c667896b04662d1a2b2c7e50e0215c42b24a298f82349c5aa8a291042225219ec05f01be2c3419e83e116420ea46838b1b19fe40a43e293831a9a367c5904d5b868251ca680c61b02b64f644fd4cff96420ea457b8cff1ab61ea46804d5b96420ea46838b1b0a0635365b389fb24e205643114cff9b422c8219ec05f16422b6406f8b0d13e629a463c8cff158e0ec438b8d070f6a1edc19e85ab0c4604f48768ccf11fe2d2449f8917129a2acc515833106a234348409334867b037c02f8b0d16422b6456387170f6e1ed41d88b150d362c7c51889f314d2180457b8d97199e23fc49189351a9a1db45748253091a34ec19e946904290cf6001833d03ba0e041c383ef028d353656c876914262a7267fc05f18f2349c06f805f19fe2c8477a888302ee2b641e18b1b06f22c3458a869b13e629a4396861f0a1a2e443c286d10c8a1f9c0ee8f009a730a5c3c087850fca1452693cb670a0627ec156834109d60e940d881531da249c263ccc7915b133fe5908cc19dea220263cc62b164232f45594c17a4e24aec4fd82ab0ba92f561a083a494530a949c190030baa27ea508c2f9108127e60dc8ff693a70c0c1d049c9853a0e7a4e1c651196225fe2b188931876384c0bf92e30b99208e08a85cc8d131f641ed889c89b73b443fe8f2a880b4a2c2068454857b3f74426420789b2048206cc651240620ac005889b0b8a17341ec85d10bde03cc05dcd5b28f1017e05d80d900be2c5c58889d919262f2a02fc0df01b202ec02f82070cce515c33387690e5a136c15e8bfb0e290af63338e25057a229c4518e8305ea411c20283310d12296451089e3161e2bbc3f4848d14be2ca2344c331114e3a345ea8039189629745788c170709136e3338e2510fa1da4129872d09b619445fd92031056002c44d85cd07524a1c0698535057a3d4c3448b0f15562b443e588a711460fe43f4948c8d133d4c7468bd500722b4c55692e1216a379419a88a71146312c1fd83f91b6e2ca4875925c89b7389433393d10cce0af443e8e8d17aa00e452e8af11a7633141638fcd13f22ab215ec97f15c1081e06c80bb00be1da406f872d1046081ca28872d06f22c1c56f9323160a295471286011a36296c74689d905e215c425b8a47128225dc30f8ced0a1a451415e877e840f1cb406f805f0ed202ec06c882309b6081c3448abe8e330cc41058b3f19fe2132103c0d909b61cb406f805f0ed202ec712820713861f8c4e48bfb0e31272630087e313923a324e1c0d909b61cb406f805f0ed202ec4118ac10d13188c5cf813d1056438444d420781b2136c39680df00be1da405d882315c61a241038e8c8d13017c3b480d915c6136c05d8bfb1b0a2762103cae30fc62adc50889d31c4a187c2868207051e1e1a26dc72d01be017c3b480bb01b2208c712825309b62c3c9e88ae116ce1cb44e189e314422964577848d1a7633e466287af1556082c59f86430d123e5c66784e511ea3f3ca0c804689b702ec39680df00be1da406c882316ce136c311861f173e056441588211072226c1eb9287072a0e3c8ea851b1d1a26d4a45801293f31eec59f899f0c86240a26dc0bb0e5a037c02f876901b2208c5b38e2509b6270e311861f02a6438c69344db8ed2094c39686011386136c3f189c9a4362934246911289b72f5443e8a5d15e234ec66282c709b6190c31f8a529387274c5088ae30fc6187c286877f0f5e081a411ce2504a618043158b550ca20ad4411945110fa094c30089c90072) (q (ReplayFast.packedGroup 6 0x1da433d87f920524864152879f0f46111c42785290832360245dc8ad00be376492c91751e12061459b868127da49c44d8899b132a27c445bc3c11bf522b602f87f9115a1da445b88bb11a60ca44208cc1182a19fc2ce4cc180e201cc6604c158ff222fc462884f2392049483b4c0b9a72302a45dc05f0ff235b402f88bb0cf63bf20c2c6bd0a56061245dc8ad0ed2017c45b88cb115e22d445d8503182a49c404b81b52855305602f88b5115a1da445b88cb115e22ec2818e711a4e0264268862302a238845e948bb87d21fe43158e491af62ebc4ff91c1234e148c30d879f00ea214c0c580d101fa38fc1b048b7915a1da402f87f9116e234c194841119be2104462884f0cfe41dc3ce48b780be22dc46588ba916f017c45d87f9116e39ec78f8c151a02054c78082ab22ea19fc3408f091c3130563fc8f1f0c5632fc62882ab1d0e19fc340801500223052743c7f91e3e4e0c8688c149cf7105c20c88af116a49c49c18e7b1dae4d4a73dc62b197e30541a18db79aca215260acc1513e135960ad8d650ba930569dd89b0916f1fe480182a5168a1e7c3d185291b6e105c20c9095002222dc6c548ad80be22b446988bb8ff235b2456c05f117622b4605cb551a5522b602f876d115a302c45d800b1cf601d442f92af0ff2305469392710d7e1a043cf89b7051a0fa47018e3f28824fc49b583809af71afc3cf8c1783f62152605c62b115a2ce6a208e02915b22ec3b6800b00be22b44658f8516aa2ce2456c8bb00be1fe460b8d0102a622b4605867f1af6017c7578c0b1e121a0433f87f91d0e22d41d48f010556005484a946f21153c063cf8853074d3abe9388419242d3a1e02f87f9181619fc3408f09116a31441558e19802a362c84a88b7813a4ed465e48ad8ff2213c45b81250f3e21ac311852b055a0cac33386811e1222b44208d8b276a3e2260bc05f0ff232fc70c8c171fe235ee9cb88c0982f017c70c87f91d0e01c429192ff289a1e8c4298c171af53a1e02f8e1900ea054c60588b50c2e3a744298ede9817017c4db8c0b272d38663fc884f10a204943ce93970a9e3a7245dc05f0ff2400c6ec88bb119634e47f888bf11821a0470c86171a5538669c39095002a027400891db24de3cbc4cd4d3980de1fe4427924105a234c245dc05f1bb21fe4801822707c2392470c88bb1fe222fc460868127aa00540088d2691771fe48018073109e22dc092879f2682380c29588bb1a724f9270cc05f1c9237641f087f92006089c039929b053e3864738867f0d02362c00a93e49ce3140c4db8d2726d2300a70cc7f9109e22b40928e030a06188c9fc93e49bb3017c3fc9003054a2d143cf87a30a5236dc1f48417083200443734db7909e38644db4dab91a635b24ffc9ff13e136864158d6c9b0b2b9c88092f89adb19ec6e54cc1a89a330403a4d4d882a34e634088c4982b054460a4d2793e24ed44ffc991181e27fa45dc8bb14c6188a680c00b0ff2513403a884f0a46509c9d18837118133fe97c8ae699a7042401e4cc1909e148c8e24c17916a49cc3144a63a7f20e6c20d4a5f87520f541a88331158d28a606d8b3a9417212c72c49d18d3627424fac7cd0cae2d4c44b49d197462cec367497f822a4b8a4b5c655250e225238cc30103ea09422d9c15b012515ae2fc85c488db212c2db438f8a464a1a1aec7cd11350d1e3d48cd28633287c814423391060d1c2b540df94e229cc6078a8280bf0c64649805e81b32e94109871880bf017c18c823301be0d74328846d07520e3c415883700162acc9708331158e4a1ca1380d8871f19444bf435d80be2b641ae876915d2094c119866701be2c3458a869b163e28c44f98a690e5a2bdc2468d3b198a47647e682c7199e23fc47b8ab304163f3c2dc80db01c227421aec05f01be0c643b68b0d162a1a6c6b6835d00be037c3968af7071e2aca28cc7d913e90c66119866701be017c5868b150d3627cc534872d16420c643b48ae91ada16cc28c8ac71b4e2acc1db83312276341c426902b124624fc55986010cf219f495d82e306620edc5d483510416440c05b9335285a4f0a28ccb1f161a2c5434d8b2115d225ac57b8ab306f22ba45868b210d36345433389f314d2180433c867d25760b8c20685191dea2c6c994913b0da21204815820b127e25d469c45198a321ff49678f1f13f525ae320848d1a7622142dd834d156516ce02f83190ed22ba406f8b0d0e5a2c8458a869b1a2a094c119866713e629a456c85b30b5625ac5638da707621c5c3db88ff1692245c4a68ab306623434426835112fb02dc073496b80be037c586823306321da45908ad911ba2acc1e08d07163619e433e92bb063e1ff415586cd108242643d145b3964227cc5348af70c8247642468cbd1aa2454c47f931f0b76245c19ec5a301c90c6602f937f01be1db402f8a9d164208cc5868b150d362c7c396833d06322acc9898e4b242a1ea4945800b0a3219e433e8c1686330de406f805f162a2bdc3208318867b037c3b684d300be2a7459082330cce2c3458a869b13e629a43968ad91ada295c2d9833d150a17e455983c104220d5c0698cbd0c56171a19ecd5103921914323833d0d2916ce333869b13e629a457b93d70c824764347833d969225f42ca8569141508ce1198c930679159646c889d08b2074461d438f961a2a741088b150d36) (ReplayFast.packedGroup 6 0x1d643b38fd521021234844943d2875422606c87591faa1cb4778508195e22bb47ee91d2a0ef0064087503188022ae2805c5e120131e247e14ffd8afe3f0a7fdd04715653fde57187e315d13fb69918b0c9fbb2bc43f18af69fab036446783e09f9b1f6c32a88929f932de48434fc38c3e48b43144f8b87d640d2514c0e314513e262098415210d250e4a191029f0b1f7411086f29ed32b2c5508d6914e53c762c1852e9e131514a294f0195521a6c5554efd87d6027270ec5872469032e0658e1d0c52153c3114eaf8ca649643e48fed059e1e7a50fc529143d04e60d581b502712d7e2918b5e9d0f0c8c2274d5390be412a4dbc8c712bb026404b841a9033284c58845df9196270a08ec8070826231206cc0d900be26dc2ef867b0239177e3e885de823b03644db805f0eb61d747578e871dfa354c08e87d3103236c44ae88c49aa73bf402f884f0d661ad472b8eeb1aa53bf602f882b023a1acc35a93031dd6105c6a9c0111aa53a1e02f80d90eba26dc4028e871fe2231442783e9023a1ea462281530c4618ac44092749d0f017c4158e869d5f1fe43df92191a023aba775c41921a2023a757c85f16de36022efc8cb0bbd3a1e9a1811c9cf71f546228153275534063588124936f017c33d89b699232bbc38793c6936f03643ad93c500be34043e888cb181632446958d3119fe2d5432a865705ae0b6c2ce86f31082213c3598807136e20dc29791669a03017c6808efc82f7069c0bd93489a03017c68083e09ce3153c3144e6da12a0edc8ed4da18ff21efc6524d0181b21d7402f88d31c0634041f48da10c564fc47368641154939b6804933e9a03017c46980d90eba34047014e1995ae2b146d5ca131535368602f88d32881340602f80d9278a34dc4698d009a6f188c2e681b1265d3296358934d0f3e03d437940d980be368469b80d894032d543ec920481b3017c33d805f1dfa017c06c83e0871714a47008ca5166d0c66294831881b3017c06c8da1082e10648438b1d161220ac5008af3071634566888b16940320ac02f88af01b2368420b8419210e2c74584838b162e017c8258a0116ce345430f438b8a524e0c1c54da180be368446583e09817232c3fc87c1181622fa6d0c05f1b4236aa700ced1024937b60d884d49bb3217c7364dab9b56036458e8b0915862b541d88d068e2f0ec438b83810f5242aa6d5c05f01b22c5c3fc8ac3163a2b541d88c0f0c5619ec42f8e6d0c460fa49c640d980be03646d0c8d307c1036602f80d907c135ee0098015133534de93d8b550fb20f5c69843e18cf634dc1f040d980be19ec06c44479b5e348c68387ab1b4a009c2a283a902ee0b141cf8ccf051a25d43c0919b0f09087630c8eea81b308743b4805f01b220842238b6f10be39b49cb84c3017648ea59ccad3078251ea1adc70706b6213210ec21d0eda017c06c882110722d9c5b7885f1cda188c30f841707321e2459c8d8110aa17840878b35025604a40f981f90501355ea2c8b189a2b1e2442f8b3922ae178210ec05f1196111c396862b043a345269cc23d06bd34567128d271a2a4cac58c4d27a6c62c2a68acdaf13de28b45328af515ce4b2c55887af25c9087641c882100be232c06c844724b218ac02f8b6f10be39b41f4841700be217c6c08561056a1db43968d15043a36bc9b1421d80be217c558832f06c2477407e822d167217942f492a30c5217bc0ad941d043a010268ace25160e2c3c58c8aad14ba28944f38ad315c64b1c68a91dd047e23c206cc05f0cf6349c02f80d91a6f217c6b684f11fe226dc403934e9a4f017c06c83e099ff025c04c880508362312660c019003611e47004837a692005469b43e18cf6217c6b68ff1136e201c6c0867b036a06c459c862881b3017c33d80d885970b2c47f40d980be232c415800b1072111c712872d07c220dc60a89ef145a29945858ad7158a2ac458c8af51e5e33e406c8a9b0ed22b9a60ac79527e24c3445687ab155a40fc5784837906e2b5c5628ab107560cc497048378c4604f43ca85cd01a630544568836982b38fc43f8f1d27f52ce642f84f11bd90f861f0872d0c561e544f78a2d14ca2c2c56b8ac515622c641d58f2f19b60cc43e58a9b04021da467f92e515ea4964170828d251d298e1b4845692af004c4ab49ff882e3c7c0484447888e017c3fc8da0915b4dac4414837953e171e5988ab4888f017c3fc8dab088d135659c8622888f017c3fc8d6d00be19ec2238837115a002c02f87f909aa140c311942718291356396844709aa017c3b6825311960f8441c8837115a002c3fc86010c56194c92c864f056a400c2e38a631a4e2c4c5858ad7158a2ac434d83ab0662336c6ab8351040227fc9fc80d3253602bc1468cc103220fa4216842f06fe3a940e38ffc9a4f111c680c62b288133064db885101a20944083941c94c71fe445d93b30a52049423b87a30c52213c53189be9177004400a89fe8b8f22b492c862b088e017c46583e119820804a208ad7158a336c55844d580be232c22383e1115a002c3fc8769117619fc3409271044e13540c293f3242a0244660807502a203bc2e3818f0bf2075a660c29f25351356340867f24b2185c26a94030d7a4fca45dc8ad242a111c005805f0ff222ec2818623182b4fe459cd32f0b9922ee02f88cb088e1da43158b38888f017c46588ad1176))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd428adc011002a004c4d94f679afa0d441058f66a03f1ac43df934c97bf23543ac901f22b62f7a98dc8d522d94c6681089d0868b006400d8344a6270c8c1118d3c87df0fbc9c24c3d8b3630f2981c0e30c8616da97fc0e30b6d08ce0128232967b1ccc59e49978fd6265a459c525116549de026927682c3005c0b052fd8e8237aa94fc861253d22464488e6aa5f31af49b3529d8b3e4a728f6c06323d9371e42f8dc69c9f20246b686b71c9e293c42f88bf0d0a023418187a7269a1544045913d0e55428e7a990a2a3fb3d4c8fe4b3da3d22cf297ac337283d3de60ad8f789167106445952778bf24f8a72ed1e91cb9058693b8160a5db028c9df518b804a462a38dc40d0e354aae42f92f4980b1aec602529f9bee4aaa448c891253d4bae3978e10939b1ce44e64eaf8d623aba1c5c67f071533fe4658cfea5cb170ca2352cb90b64dba957c34126b94a8e35192eaa40f006c90352338cf648ca67dc32f19f5136e03784da93ff20444ff4b818d4e2e025d7cbaf0a0547b616f91ec889b2174226529b909e4bb2894c85d2251406e2f7901a977721845dd4f058d7e3c12947c37927311a2646c8688823b234c08e4f858d6a3e12939c6510b8944b604c912ca33314e48cc51f990ba47e2533c6af14cd49be1c99432a39f11c48e7406385be018a69ec3691a7948e605080a3086541263e39048a46b070434848a987f21fbc454522d8fce08fc64d4d018f7e3402913c0b32669459e35887c70dd6459c376521d9c4a2132789c85b0bca3c4c5bf521b88f21b0290cc36f21893f4e7e98b0ca3ab235490c8562a03f235480f87d117be224c3598b5505b60b5c6fe92fd108921a643488d502fa475490ccbf32115475646a8b9ea117195432b8b55187622547e6c2d71cff21142be859c97bf3f343e88c6890d3216c0be8bdf10d2236c43848699cfe2f7c434908b06d605f42f890f9a16243ac9bf821915822adc7418a89214b1a8c39c8d1ea117216c0be88d119214206200937a97bf39fc845817d10d243e4858885b10e217d45ef8e85214a3a148408ca1157247545654bdf90b6372c7a38ff1100e2f7a87cc85b0be205f44388e7f2117233c84590f8a3af179435887bf10aa1bb406681f1247d422e73f91d706de422a8ebce8523a732844eb8a4d142a2b2c552903102e13a168eb8af69cff216c0be887311b605f473f85f51d0a474c8eb8ca1214b429456251d795b22acc5909357158d3a16434817d1d0a2ae45778acb23a62bdc85891d587e2276457851d382fa216c4678872a34f0c2c40b50b1a34e42c28e4c28b050e0c7c12850b18d621efc37586ed271e42c28e2c2d51089469e35887bf0dd61bb49c78223043e479a8b3d38f22b3502407a87a4a22f1acc375436786de0d9a840cabf15de2b44555932714f921a6434885702fa233c648cb8d1e8e3fc44038d6117bf215c2f88d81036206d48408628977b32445894869977a21a45ef90f9958a2c8456b93df15624cf481a836f15052f7e43490f917be3286320944097bf2f7c57b4bbda1f22ef2629cad9234e2aca5efcab915962a9419883f10c4604f46294bbd82fa216c43b85f121c121a60be88db177a0dac1b68e3f10b621c443485f1194219045ef4bbd82fa2ef287cd0f911b6445c3159158a2a70dbc43b511790b643e446d862b02fa445c43b915322ce2a7a8a9c85b02fa445c43b90f911b618ac10c916706de454c559519b8e66369288bd0f911b618ac2fa911723362a7a88bd0f911b6471488b90f911b618ac8e48c8d1615472687c88db0be217d431591c913de28b45328ad715ce2a0c0e484011a5e10c44728697204e2ccc1d683af05d2164c47651c9a1f2236c2f891c50c56303c4e78a45141a2b24398944f1b89471687c88db0c564eb457a51a79eba2a128b3d44304320dbc8b3519ba886459ea208b2115ae4f7c9c451579592405c53950f982fa43e48ab5159a78e2c4a8abc62b10b621c42fa915715722b1455a8a711c7e3d7454f5157a2a62b648a48a85206a2aca8a9c40128822a0c89acad7206a2ac288bd31b164143e631590f906d60db45f98bdea1cf157487350f982fa216c43950e78aaa2112631d0e7157921a610c8ab88ef71ce4549417d81b2318c87c877b0ca221a42e486230b8a05f400587cd288d43e663180d9086e43e2880c0191e3a18a287cc0d90eb203643b380d90eca036442d90e1201618ac2fa8bdea1d7086455f4bdfa1ce2f7a7e9cab3153a3f4c54250e784323d8c55c8a89156e29c42468fd3109616d2870c85b0c46187c3c4936ea1870c1c12850ab958a2c84852ca8315ae2ac4849d3df206942063c48b7ea013023c0498091106d3f562468ae89af700446bd4c63a01203647ea8c6321022afa804c0d90eb23f546319009161a2c845638767153a28cc5595009a01203645628fd518c642063b38218a01303643b29009210142260f6803ea1034224840508b84324fc4a20500ba0161792844c0d91faa318c3b387650e5a08644e58a4115122ae450493f1153e2adc59fca570d364f5c59f508181b21d643b38a931eae2af27eacfd501b21d94804cc2320124a627eac0d90eb23f545828b0f15de34445894fd59faa03643b39081158a2a6c7ab8b20a10303643ac8fd52102514458650818e5a03643b38fd50eca42045468ae31ae62ba2840c72d01b2) (ReplayFast.packedGroup 6 0x10340084869803a26544cd89af235a26c226dc85b10d240bc26d85230f864b2c9c1804089b7136c8704e75992604926fccbeb024935c6558832f156235a45414c2786d6309a629c85b188239248688bdf021e3c4c2f486290082054c23b846f0cca15743754bdf812e02540ac808f00ce0ac42a782b29123216c2f88e8090d34b3c0ad840f081a30346c044db8cca054c3148f130a5600f2258c8d711221122092c12510d219e4333885b09b62f7c46a84b117e6314c32a865716aa422c2ce8c3b0ece225416b88410fc208646b88abe98a7225c4498e4d187605fc3138cc10a5d136e26d88251dd24dfa412c7672431136e7748e8489630494434867d0cf223548ea85630ece2d5430b84db27610aa61d49434824b0aa42f8885b0eca21dc500812506e220942588ed726e250146294d678c824efa629c5f110b61d9443b8a011be217942f08127098612fc806859b0a5e4f3a258ca010eca17c442d84b10cf219f46298c411df21acc24d8f9c98831ad46204c538686056c084801101a203ac62289d3197e3a6491b8e151bf9274e4e983a4896317942f08109097e12c46208ef8904b0aa42f8885b0eca21dc092837114024d7c81788250cce29b477c834302b6042406880d31cea2a745598df9161929b635e852b1de61ff48d948259be217944128cd2942b2c4c5588ad71b6a2a6a4b5c84510760bfc195447788f211dc96542a994024d6c500812512d6314c50a8db7024a359c5688a6d0eb20aa26b3c3f7236e3fec4524c5392d604946b38c531b6f2bbc5788a8f190a2b6a6b3cad115922a2c5698c858fc64292629c96b280a0494500896b142a19042fa885b21c217842f28e490f120424314815300ea15742ac94330eb212c43754a1596262a6c57387392721278632b8c3a92d704940ef896b18a63a444f089d7149a28548958aca93c3077c4b58e9110b629b4642866721c232fc4f04a6d94e62a2c56791ad154127864f08a6d15562a8c6db882d0f524e0a536c32f0782359c5364e9195ea2a0c5588b0b153641745734c5392d6077c42d902f024a27046298667190a317c5654c858c82317c56889cf141a29145648a8b159e2a846428b3e98a717d442d90e10bc2179472487890212042c96f803d0c521af40a992f293832bd45858ae7091a4c424b5c8d512d50496629812515ee1d9c90c8bf311aa508a092c1251d22216c3b38c530be248645f988d5276e199c80b931f13822bba98fce250c824c7c5678daf15a54c7e32089e1263e4fae44093898f562ab280bc9c11625049642d876718a617c490c902f17e6235409286670cfa359473acd79259d359677c810f1ce904969f5923f16ce32fc2f293eb247e043496783431aca049418185d498a71d9c9c4901716422bdc90c8c52a86b22144418d570f564c32965d2cb0c51405e7489016a63f0cbc1e0884d263e22129dfd32b1a22455ea198acea02f1d9c9c48a210ece4e2480b89d7149a28545658af522574d4c55250178ece48649c490170cce17743209156a02f43843159157202d36de817912b1b6e26c28abd3bf159e455c550502f868240baa15c22923914efe4f0869b28561cc441693d70f6e32f451e8a05138e4efa4f0ca7b13c22aa280bca8315622c2c80b8ae6a71323549c45433910232f499587ab155150ae3208cbd15453a463b38bdf24323a4457b94239642314e6298ab29d231d9c90c885b1d2217c49af93b7280b199c94653e981c204829dbc5e10bca4fac2619404a6bf17c442d936f18ba126c9db4e9197be3a44510c9e314422964568946d26be2aaa748c76724320aa60ef82a89ce717842f2878927d1077e42d86b126de1efc9c7886b03be18a43138ef3194d0aa65ef82a90cce2f7c42d90e10c56392465f942307d243447488e7310aa17a47898341008218a42378153284f31143755423914a276499593549ae32a246b88abca83f0d846c88eeca82333845524e73815a12c40878855012a06d4739540785620e8aa02c0ad1dab18a476a862298a70cbc6295403a32a17a26bac50708e635d29fbca5b15e14fce5688a8b1ae62b4a9f7c65716aa30249f6c2230dd94fae2f085e508ea4fa60568628a7cb17843c4861ea7c717c48b6c76b10e127d642d916c8967156c259496b93ea25aa9ecc88f250e148c91b4a6d94da2a2a9eac49f0dd54f462948626a79f187c31493cb82a619929e3d46318bd4efe1fb88a518be1fbca314ed796424d5476b521b872a189c90d8854a7770cec4734ed796262c2c6b88a9a824b056c21180111dae0e840318124a7671f4c72f53a38de6002c3765399a28e0ac29c6c37110e54e26845920284c723cc6678049041a098a9c0cae30e722a5a9b7c75920dd4dae34093698832230a9b3d32d18ed454e0e2869092d725ac4494eeb88323baa4ffc9ff0686056c8d04eeb82b2485c04a868126c63baa2fec5fd0ed6454a9b1c52b00cd27fe40882ab13fe1af49aec52b0f4d280646a8a0124054d5e45388a307d21f8478f535387ee05c2514ca29069d3806294916b1c014c9e04a81590c4618a42a78cbf1c9219941d2818b1ef23e24297801b05613e2629582ad011d38c646993531fe238c47c49326a6a7234c4618ff11f1141be358906ea6a332ec53d534f908633d667a883c9b7b104c6de534390ae104c994c8cf264f201c460531f8b5e)) (q (ReplayFast.packedGroup 6 0x1c3429792329c1f376404586530cf6217439584cd1daa383c6994e0b98fe1ffc6ec867b0c3e438c69b4c7f8ffe35b44698dd907d2177c33d885d09962dbc94f84cf0bd2178407e85ef1c1602b408786232756005c3158c7f0ea249bc59c8ce115614b3e5858ab11c962a6a965c1571da945ae42e809722d54b16191844f04ce0b82372c6e500150bde42e809703623b54314801b0d7211d417b52918f2a4ddc5855273958a4e1456b4b39a6e62ce49f5526f910a2c2c92acab127b635f2596c6b9165a0052921c341005500fe35784a1188200fc42a4b399b5e2ce263fc09302b618a42bb857f0cc2092c192883f05be31fa01fc343007d381e0e78e06a46f167441f521b962e2c243d58b1ca3ff2c2c9b993faa3b71cec39e8a8ca3ab091c96a4f179b1642541e08f1687c3215c33d8c2307c24a627e1cfc30a5e3b540388e20a367091c330516d838e10ba8b5c8c703623b5431484751db126de40989b6a2d3215c4678f64a2571ffc5c650d1a4e61714966821d21a11c6e0e48a708cff17ec38d45b38cfe203c29483190c521af42d951298022005401d418383aa060c92a50f98d6245e277ecefd23b539f607685ca9983438c31346dfa1c61e8c87186df0f4d22f620d88bd036218a46608ed49cd317dc8b6480d901a47fa597c859165d12ae5cd8f9d044a01cc2554d759abe11d46fc48c98a563a82434c80d0f4d1a060ef885901f621a4340841926d645a496d88c91de628060ac84190d0202543118e7d1c92501a434c0fb03be21643a688cf095e3fc43ff925e8ba739a455444cb882e44a207dc1df0996311c35c86bb0d6e03ec0ac81b9204903ee0ef874d188e132c42c8a0111b6309c439887110d219e42e980fa90d31abc35d86b910d1280650081df188e1adc35d86b910a643e40ad908b0132274c43c8cbf2521049e3578859098e17c46ba85e710ee049c02750f98d5e1aec35c80ab003a266c68889f0a1c32d5465f508b88463fda812c095011e0d0c7fb4cab9956004a806c24b28ed311e26581df10b21d3480b8c47195619f40094c4783be132c33e88590e9a405c5f0900d007e00441828c46a01b21643a690170032403280bc5850b121c82806d2c91bf13fde9cc83a69fbb0bfc17d8722860b0c0418287229d0b1234738c211151939a65768e7526a136c615287c50f3d146e6d28e848997077c42c8a0109961aec35b8e9102b62d9c5ef86291c92026428d8e7097bf056c6d88b668997077c3a68e6103be21643a684cb068228047348bde9e271c7c41f4e7d997e188a43cc07110f1132e0ef874d10b239f44008d5f0e4218a426585b29cfb28045ef81df10b21d345f0840f036a056499386290686023c23a8be49ce31994158818d0ba90a8615083a49b6339c46d84e6997c2103c9934be19bf2022c5c7872297bf077c42c874d140243447488e611de639f446d8a0121a2077c3a6885917c200fc7348e4917be37e400a84c10642200c9a74e7d940243440ef874d10b22f8401f8e691e2611d403386291006054c391866505f615742aa883e807f00fc02087269cd3187c31181591bf211d40204be1a1a239a43fb8ed11cfa054c5f04f13940239240ef874d10b21c9c39088031a4a0ac40ac8cbf07452cb62658b2c9de70d049874ed7802a004c26d4e918d721aec26d4e85a04a2b8a740c099012e4e8430f4e75865e2aa2734d0d1132a3e5400a8013008238de962940e9bf31c9c69287209abf160c2bf872098a718a40ad839918a62152648cff715c1321e2bf850098ff0b4c2ea4c6393a617541a0809098a71acc35a8092988f0d0c623477b990e2b7c3bd8b04967f0b5c1d24a6d85ba08a24fdc7bf0d6221aa4e0c051051526ce4d486eb1363154403a49af937a10ba4d4c6f105ba1baa4cac86f02b2434490b808e90df025404b93628e370dbc73143e1919e357a0efc85b03be19ec46783e11921093620888c283bf04948b081df024a216c46d8c93184e3f6c126812510b6309c0ef875921f1093610c93f118c5077e0ef9161024907f67ee8aee83bf04946fc8e7503be07f433388db1fb619f442d89a90176043c33c89b1049a2654779840d064226bc186934f0e36471c202855d1c6d1c6e206885b0e360e441ce84510c4e21bc3c485e68e37216c05d885524361ca4437871a93630d040098855081a0c8415381f9061a26be3f088a326f126a60928df903be07f446d8fdb0cfa19e442d8c410eb221cc43885d301f6265477986b3081a0c847ce8f991086127c18284051cd20aca07dc34302b6004406889d3031203ea4cac9fb136626544da8c85135111de4f38a2514ba23b2154c9df143a295447641fd824a236c73a90e11c9218ac0ef8df910b63f6c4d780bb08ee0d0442a81fd13820aa4207840d021e360478985e90af218a425a8b8f02a619942ae883b0e5a26c457793f715ed26c64d88b05152a2aac8d68a7c93634de452d89e7144a29745838aad152e2cfc57142a993820aa41cf447791b63f6c42d84db08ee21544d8840f081a490a4d8c85b09b6236c5ef91c7021e3c4c2f48629099249bc98e49af91b63f6c870885b0eb221cc629843b081e10348738d810cca31fc8b544db808200f42f441df824a458473a8df9024a077c46d84db14da26bc4d8486990b63be42fa88689363216c8178fdb10d126be33e8679259e) (ReplayFast.packedGroup 6 0x166423c8ffd0a11057676a8fc308f2069c8e8412f82f6032c24c84a70cf6177c0978bff100e20143148bdf02b2115a097c17b0196128c1f0867b025a194c2e18edb21a205ec6ec84171aa637da096c67b02f6032c30f8d531c29032e33d83e102f64954065812f02ba234c2238805025a194c3278837082a36e2096c12d0c45111e469817b1a9a135432992590c9e0c9c63e883682bb0574153c67b139105767f8864f24b2194c097867b07c205ec92a815d188a22e44d48e7d0d6640220aec17b0bf23fc4315812f019619ec1f092550bbe05744029291009a142c413885f117a230a0aec17b1fe2193c329862b025e032c33d83e124aa177c0ae9291111237640d881d3a01618a20aec17b0bf220dc0ae8e7d1d4104be065867b07c205ec92a86e7088e234c2088501118a230c40288510ad6194c92c832707a23a4422a82a708a2005489481d3008204bc28346e787c205ec92a8e7b0ad6345c37a8c3f24b2193c167822305b6088442986b318fe0e7c1f486e6888f19ec22389c88a0305ec7879122888f032c33d83e102f649542fc84470c9e448c643815908323b6c31492131186402c4138500a2472f7c0ad815d0c51321e33d817b0196177c6434edb82b2106490988c6990f354c00a8456888f187c3118b6702b24e840ae80130a5e0104894859b1db505762cc8c8681970f8433d817b0132025408e8ff10ca6111c0ae801901963b5499790d188f227260bd885f0bd64eda23cc1d50bf247fa0aec4471fe2193c3298095013219ec1f0817b24aa3a84297847913660f840bd92551fe2025433d84471d42194c0ae900b0c5604742ef92911112043c5e948898bf2448a27fc85d1db1111e7f892590636194c315867b023a201c1f0817b24aa177c30084cb082e0a74463830d109e214411689a913920ea40318e99107e111c1ba90d109fe0a2c93744478bf2172c0698447155e2c7490d888915a9111e223804d0a0e475c25a916aa4cb013414252558e9e036291bc7ff0e9e19828ffd27706e604d28b5ce47161e2c4c3d5916a888f49b4712947b23ae43d42239254a3af39d48ff50f5947a43d451c516b91062c4a8abc285050e0c8c1ba5135961630e45894e7d8bf239f2141c375050544063b19294a037088c141500b8afe11d476a4ff182f619ec2b5474386d21d0a411c0710a3e023c0ae456b8ad6208a4e4c41713913c5e10083529e1f17ac0bd4e91883205648a34ce98d5e33a2705c5450a7e1a3a6f6cb190d3a2c2a69bceeb210d0bde6d8902882f737b417b83e101b205ec3fc867b1c1637645d78e9109a234dc0da8bd29d231fe459b85290ca649649198ed10af20c62707c5030c3e188c291814d1da24fe2705c6b10f7e34047cc86ed0f3e20fc07a831f142d34de0bd867b18161fe4705862b0ca649643278ed1200634dc2ce88bb11a620ea69bc17b0ff219ec69b88c7109e4d02705c50327c2135269bcbaf05fa4f8469b86530c9e3b4491b4ded85ee0f8406c817b0cf61fe481485b300e61f146d8859d107e213c1929397118d35b635889a88b67203c2948b990b65208e4118622970f23347a24b41851a50ba24bd42d070d0c663d182cd107d05ee1f0831910be38c442f83e10632177c58e867b05ee2b540bd900b158617bc12f8a8082f7217c1f083190bbe2c7417b8b170cf603640bd862b24b2193c6f6849691c30f84718885111a6047420888c5100a2d022b3c4b509b2500a18cc85f0cf60bdc18c811d11a6230c7f884151b0110a61918b8686330c64328885f24b20ad4315867b05ee227c3008429201617bca2089ef14ca2b9c56b8ab1158a2a0c1d58331039235441a880dd0d2e3ffc2b3859311c219da214c3e10632217c32792590c5619ec17b80d9085235b46f6ce7b188231fc26d86b3094226a26b6d32b105336bc8ab44298cf60c6492c82f70ca22c4c5738b1915ae2ac439a88291ada08045858d7d044649d454d842922c935b65588ae705ee2c4c39a86a314ca27bc15a85ab0c020cbc414820106a627543689265109a02dc482482985ee2c4c573873515620f8406c885f10520fa493a91dd19c20c9411680fd1e1e5072414c2f716261a8c42f83e11bb2230c3f088290e02326c68f84b5045a2a6c2f485e1283a04ac1414d458b1a351263fc15b17be44043148577107e0b3416b85d487172c3c6d78b04863319ec0bdc2f70c3e188c3c4838a825b37b446985df0c462314402817b09aa17342e2814d022a04b418c48b98d6a0884376470d8e5e1cd456f445780263c5c04e43e5981201d444d82db0dd90e2e42f93e50bd217bc05642a78682004c1539359073d0c6622983e508ad0bde42e867b05ee4b6c18c8baf07161c343a28da10b7a475a1c5c2f71c9e234c35b838b0cf6302c96d8319175e0fa4404885d07c24f8445c862b0ca649643278ed10b3a1e7c801934d059a136c94f883f03561d441b9901b136f037ca209135158922e669b92da8e1b4b6c35b885d166e188c69b81b10dca2f8218cc8090d6e19ec265831916de4a7a17bc67b10ba0bdc35787ff0e8a3764730916b17c10bde33d87ff1bb21c3404a916b0ea20bda386c67b18fe1ffc6ec8e0b1172193c92c862b1ada234c2ef885d07c226dc94f808b0b3a383c38682fd0d723a4441f8ed5018e0b744b8941d252126de33d885d136d1c363278e0f0d72))) (q (q (ReplayFast.packedGroup 6 0x37c0948d0101be069c094817d01be055e0ab885f0cf6314c620852509d10a1e35787450e4104a606f885f0252203c2948c0d137e2e640a9815b0736024c0f9ced1168904a606f8129034f10440abc8051bb104a606f88050cf6217c0ab85e117a6037c04b84ed0176043c095812902fa032c6ec8dcb07d203641c5834110aa07cc0fc8287034e49d43208b3924dd0e2e0658093166a149445986290b2e4f2a0abc4ed019605f406f85610cf6227c25a84c30b0e15fc2bc8dd90c3e18a41f4841101b218ac0a986650a6a157441f830f1c4a069c1c584d50e1a055c01c87070862416c79f82f30382021c59489ab0fe620a44f78b0b15622d24197926289db032c0be867b1be2037c04b82572262133c4098b2d08223014274c2570cf6032c0498b671c920ac487085d4835738744ae8dd882fb19ec42f8b7901bf19ec06f825710be28a427480df035619ec12b885f145205f477588e107d22ebc0da81b117a6188c268862b06fe26da274c415119106ae06f867b04ae217c514817d1dd6032c96d88090d6e0fa420a81b5035606c482f85e50c52188c2ff85230cca062c41b936d045a11321bfc10b1da505f633d8c0b01bd055e386870081bf19ec12b885f145228b46ec88c309da209c40d88d313fe05f44f080cb0c020dfc0ab923317ca17845ff80fd021606bc2ff86230a0a18ac02180df023e13a437a8201288235c2274c1c909a9055e30080cb0cf6095c42f8a29145a27844618dd909da234c4ff837f103605f43f084b5166e2d7c25f8fc31daa17940ab84e900821bd410f8ca11c052d7e25a8b3716ee31343754b37977a3894380872f16164c3464644ed8cf6095c42f8a2909da28b60da81b103a62f4a514c0111dad27fe42f82570cf6032c5ef89ff118627844698ed714030564500801b1da927fe42f841926b2005426d49e18cf642724e4ca290b69255e29486b7172a287c76f89490e4523863fc88c69193234ca1248bd866e3cda41bce3f06bd1f7e0fa824a8dcf26546c58851109e2d3c152917512ae2d7c332461b9a7a07b4128456b91fe1aa487d44f390ba1ffc8c744ed90ba1ffc463437f9572502c1bf44d595ae2b4c6888ace88f30b3c1584447a6d63f221d6c48d0b710d1e572848d1611095e33d80cb04ae077c40a8b8c84af095c42f8e3104ae2b5406583ad15e62c74320867b10be0d1c20b8236868f201c463425784ae20446ec901f0cf6186c1d680cb04ae204408e8dd907d211e46e58447177a05f417e885f013213541a38d0f0f524e1c41f90991a42320a1a3c8111bb2372c223817d175e0bf418383e910be047404c8b0b1c060cdc34d872f06c203f45e985e509a213cc2768285068e4a8226ac67b102204746ec8dcb088e032c0be885f158a4fc455a8d8705fa025404c9271270e20fc37390990b1a320c34b81090e3511e60658af515722b2c19b856a888f1adc223882b2699095e30d867b04ae05f440380cb075a376417e811d0c020fa41bf82e3177a13541838ca108f115ae1d892a888f305f442f80950132380c19b836101fa2f4c2f2847909a213cc2f98375051113564e58a0914822b149f88ac1156a365c44086a301361ea43d887b3107e23bc4818ccf0b1a247c4a386970d1e07040e48e1f020a1f942b6939506c90dfe4eb8a4d15ea2ae45788acb07620cdc73288830f621ecc848838284af032c33d861b075a201c6ec830707d2047404c885f012a13547e18ed517a604f425a84c70e2e15ac12b8c151b0a1cec58542578fbe30546c28a2d16162b5c9398ded091a0cdc1bf8d3b109a13845be81db04ae462a3efcac51582344455e47178d5e33221d6c67b07591b9e04a88c901210eb666683ac88f3006423c461b882e201c6ec45df93561fca1c5c38b162516ce5ce822300e915ae57a8ab915960ec419b82a70d6e1c5a1d6c80701b2232c1d682fd107a27845cf450383e608a21d6c807119623121bfc3ad085a0adc1bf4501875a2d2226ac0190d721cac23cc4751d41115e3a386af1bf1114635b875510190e2e387838a87c31c34570831b8e762c1218ccd1516390a9e5788aed1a0e2bd20d3caf115962bb45528cdd15e905ee3ab91b28197032c3fc817b07c2495418d865324b23b440d388d3054d069e18d925901961fe43298ed120064f7433d817b034e023c42f85eb021a17920d3c0cb07c205ec92a867b034e0c6c22885df0ff249643298ed10632400c31588ba86331664294831888a349643fc86531da2400c2ef85b305ee3bac152925f109e214c03691290f46231c30d9397074a0c9474c82848637032c33d87f91c1e069c59b8c030026140c5c541a78cf60f840bd9255019648543fc809508a2194c92c8ed1034e4f7418d9271109e20fc2f58dd10bca139c9124451819627fc04a867b0c464cbc0bd85eb0b91111e04a809910ba4b6c35b8be0854f0c9c41e41a79da250a20aec83305f21e7a097c11f146904b68e38454819719ec1f0817b24aa177c06584a7094604b408e88d3025e057430f86290ca649641938c7d269223f46dc415d91a62ffc70a859918fa20ec19387de825f234c08e817b0946129c23e85df2516238420892b1118a5054402861f0c5249640ac83271af6362c773941724d504b6153812d019616f4329862b025e4b940bd8499094e19ec1f092550bbe4a44026815d012e) (ReplayFast.packedGroup 6 0x17d499d4ea18026005400880410eb23a842554ed79d323b5407d8013002a004434385f1247d3b5642d8015002600447584ed38bee298a74cd0392576004c00a80111d323ac400a801100262644200832f10b23b4a74cc85b00260054008899111b63b543a6887306da3a6276ad2bb080240e41978ed396c2029a758c5ed1df13a86343939e9d3340e484a91e100260054008801d01c201046fb84571756266c4f6915a916722cc51347298026005400880411bee172439492f7247e171477c80a70cce12a4428885f25763714746899106323a6494588a3114e1f841f48db10e4a0e8274cd2bb1d2b317c04e4e7d8fa234aa739cca90f39327e00a8013002246e260ec06f054a49025a1c8d916851b9e81486e6942b3eac6d3902b20f2286470f40c98192175666080fb215503260648a150e9a39f487740c98baa2c4c12c836f0191175642d85d506de1d9c43b45d58dee2b5c5908a83039242ac64f93250dee2b5c1fb8e73183a1752739c41f0cfa26522eace951ce640bc6c582ab0baa4b346b2810f17a539ce2c284c31ce53a562f085e70cfa19e40568df7195e274a50aca1516413a462e585591c7903263a68859184e2b5c2f680c91ac2172c59090ab18ea00fc0624c7598ea3562064c74d1cfa21646138e910bda358485585ed10b221549dc80c923ea4b3425080c49d2339f435c86bb0d5e50342f68bc51ac2031273ec3711cf7236c7ad4dd995ee19045904b7d96fa0cdc5624cf5a69e376495a403d82160424655803c989b31347ee880319e9397e43085db036e37e2288c8590d5e460c7ba450590960d42249c5110fca1dfa23fca51019629a222cc59f005a22042da82c902e6151c66788ef00c224644b489a108fe124c072834908b214144264493800a02d4249447f8b3e16d42a3848d08fe1ee422c80e5016a02cc4268775253911662da8547204211645a34e319c7a172c25486629c3b071c0b484329be33dd426686210d5e1d1c61681ed04ce12aa6ecc59d00e60caa6e4cc87019631fa6dcc06f0cc536365678dd515f114061498380875f0ebc2804d85964219ac5804d4d8cd631fa506c60d0c1e428c5064d3b9e222c8269bc22d06bd34be4678f5a9a431ae423791849a2f2b2c53b8af71a5e2ae268accc915ed337629285b4999337545754cc195ae327e5908dd5160132361258660991345249478eec990f3bd45904c7f95f22c043d58afc98fb2b9c2468b0a98cb0fdc5664c53a51e3cb2626cfdd193d115e42c82871002115a2e3c27d0b8d302e8a38dc90741283644088850a7a05a493440f39dd2199c61180fd181503162f6885b018a17242e58559095a00642378f29021e06dc2f040c58bda283433392991846031496680f308de01c42564a0d975e17b442d887706d6034c08a8c2118a6319456b8a73065e0d4c1a882c5189a17b442d887706d62b245d78ad7139e283434881bf114e101c8fe4c65975e17b442d887706d6034c6108c5300a2352c1e08a8303920cbc1fb8353086208041878d8d0509314e62f8aa0989b18ac318920f19822b32610cad9156637d45904c0d97863eda596d287165a0e82605ce3f283d300e4e98422977b17b45de8b9e97bf18ac90742a186820a825decbbd17a717b442d911918452ef62f68bbd1787025c0db8c4d25312ef67db810f0b92006432c84ac975f1d9c46a8f5a973f216c2e592cd018a006461194390bcd2e2e7118ad8971316e42da80e10c822a1498d8b2096bf08b45a54b39962a2cde11c8b4a966b1f446ef4b2d8686490a595c4b709722caa531c8db184128b631991529403117425d49bf9cf22c043168af490630cbc5d04505a2e61aa43dc4459a2720ccc3dc831d8d562132188cd5f0a5d070e216842f0622070a0d3c0751812397a083c04d06d20c7419492e71a7a01b40e7810705ba0b3c16d92c50be604e2083c04d06520da49738d3d048a28040e780750452041c84484c10936141441881a708b206d40c48130906320c44df410786d203ac0834a0180e201cc2cd8229094a311478985048c370da4026861b051127fe2ae865e863b091c18e828893fb026404a831d0512022c2274107820e073c74a49e1866a03541a949bf8d5e1d2437549b58b563222459c75f0bee491241bc59f160520a6414825903bd20a642d836f06d621c4559832f15b22a1457b8f5d11aa2c82413caf71912216c9078877218e4f12411c1fb10a62f0c3cf85510f4d204e561827d155d19ee328866b1575065e3578b88832b065c0ca83608b0f466414b87848a4b2bdc7ea8b0c89db0d1c57944e98f8a3ac441e44d594e2271454f444784462e721c5c7b10f6623fa18cc0150022004c4da4257909a31941af41f390ba205445f41ab909e4e8a0d3c1cf14c5037e14a8380819719ec06f80cb2256077a0abc0111daa3a8400888230a5d037e06f81571586032c57981a7163a190442f8e312889069e33d8c0b0cf6069c42f8b78834f037c33d885f04ae421c5168da282af037c12b81a703e6055c6808d3682af07cc06f81a710be38c40ab81aa83e7069c06f885f04ae0c6469b880f0a5230344df8b9902a6056c1cd81f313f90c6606f80cb15e6069c18c8b088357037c12b867b0196280484341a781be217c12b867b1196111a0bec1591da904a63ea883e81bf19ec06f81291c3a372c46981aa8253)) (q (ReplayFast.packedGroup 6 0x440208df7072a110c00e8c7b145247843338d510c5649ea221c02f013a02ac95d83e90196217c7a8862d088610ac34886671b45110e05592bb01963d442cf839507d2425431685b508fa16dc00a801300220cbc4c28031069e27241008d7b0886115c8af86f288af30243ee87c707b23a3a221c8531e9d0e560178efc8647029c74c884c815700bc04e8c5f005e02ac19187e102ae027444f80150026004401d806d0cce19ac45089891daa4a7c02f84231452029c66a884f06321f043ce879f0a4630d415780f5059a0a12191c7e102ae027444f8015002600446c588dd1d2a199c33588a113124a7c02f84231452029c66a884f23e20c641d884e90dce2642055c02f18ce0272017d0950a0e4aec00a8013002226144b0803118e62624197802f1f5202ac4c8832307a20f5494583a91b1614d41a789c511063b0400e87a9058e333c1ca8319132e229445184070cde387a1cad2590a4640a43138667072a228c3f087a28647005400880130a0e4aec84a8c73005e02ac4c88989008201b4191844306322f6c28392bb114a141c95d88a307d2141c0ab805f002a004c0088667145221441cf82a5065240a422b801c888742540178323002a00440098507257631cc0ab80ab13222624088803b00da1dbc45288a307d2199c514885110c20e7c02f82b1059e455a191c5072576004c00a8011008201b43f0832306321f8c05387510cc10c8e0ab90870a0e4aec1978ebb002a00440098c73015626444c48fa90082261401d8961006201b419183e911420ca45ed8c93014e017c6c587ed050a115c7608e1f040200741a783c7199e40ac29a8dc122b63a746bd88530f7e30fa191c7e106c203fc1af8fa9002a004c008898512c200c44538c190cce4a7c51480a7109e3f8493382f7003902ae1978fa9002a004c008898500622ccc6c884011b8a339479687e11d7630643338b29253e24944a080a7211e276411e83891cb60aec14c402fa12a0cbc0088013002a00ec6fb806d23c200bc1b483a9069e0d4410080d30502110c098402f80260054008802f13e242540088013002a31cc6498988805f478428392bb212a004c00a8011008226140188df7005e0fa445288a718321f8433386710bc64a7c197835f1e8617bc05386fb01360072017c5072576425400a801300222614018832f235602ac4c88e6d1d622ccc2008351016600ba055cbab23c20da400a8013002200ec036839f01560ac419182cf05013ac600a8013002226447368e5a81571dbc009801500222eac8f08369212a31cc4c485072576109c0ab803b073e3a7415285350a463ac435880ab00be50aa758c2a5002a004c0088eb1205221543338d4125553ac619791ab1d8226144b08031003a4ed468788850f520f1c3ce90790fc22d425d5c0110026005484a8c731312141c95d8427065a21445d58ec123563ac45144bab802a004c0088baa9dab214400a80130022229c33384da9d6347840098015002201040188df70cce228c4538c7b05ea4ed476a4c738a0e4aec21380150026004401886010cd62fa434388a307d20bd419791ab1b8a264475891e106d23b5c4f883d518e53b5e33586311d823b564728c110d213ac619791ab17d219ac45182f50fc2004c00a8011008226144b080311bee3f44516801d0bc64a7c2f580a722b644747d68e1f199e2fec6c58ea18c624182283c157210e004c00a8011008200ec03680cb1ea23a8439683291d620a2405383690e6a1cbc84a91e122b635ec7e8801d094e17ac2834ea180da004c00a801100823a840538eb1865248dc46987510ffe4d3a750ceb11d42456c6fb80cb1ea2004c00a801100823b548f0885f176200747e890949dab37dc3a1c5f30e853ac6750915b037a032c7a88013002a00440208df710be48ec5d8866723960072750c0cb1ea2004c00a8011008237dc42f8ea123c231ec00e862d0b3e16d42468d7b06521d7422b4ea190be134c0ab8015002600440888ea10bfe3be2750c0cb1ea2217c5148667002a004c008896100620ca47508319245a2fec6c586311d12221434882c9037f06fc8fe4ea191a6032c7a887f91e8a362c3188e890d1e1ea47dc4e9990ba1a6400980150022010403689bb0e4e0c643a5869d13352f6e3a891969757324c4f84457802a004c008803b00da0a241428369040242549b291e082af0054009801108ae055c8ad87650026005400880411bee2eac2f881df0bc635843434157802a004c008815708af216c758415780260054008801d02ae1d340ef8f5108ae266c053876720723a6404e8ea113e22354720862b2406284c4c8415782ae3d4400a80130022115c4cd8f730039055e009801500223a64020806d0196077c07d92bb10b219847ec8efd0fc22f6c0ab4457a12a004c00a80110082115c0ef8f51003a3b54315863713e223548884ed580260054008801d0082115c0ef8f510b3e1d6476a89f111aa1f442da847d0dea080465a88949dab3a6465e809c9d33004c00a801111b63a640658f511daa42547ad8437003a362c2cf86371fb6331c8f04ed59d32005400980110eb2266c3b2915b01963d4442b84371d62362c00e8ea18b3e18dc5b14e9980da0054009801100762f3c74c9094979f1d9c5e74e999dae456c009801500223b5400e8e9901f640e401d8df71d42266c82e91e106da) (q (ReplayFast.packedGroup 6 0x74213896107721c1c04d83cf109641342d083630976041402292fd04c2080c97643cf82ae421c01790390e6e004c00a8011003a08e438389610062213467b845d276a16d21dcc01d12c200c442388490d4e1a941b188e701624ed42db43958156004c00a801100be00740ab9087005e40e439b802b2576258401888a1200208e41918d1f10921a941b188e7016219042db40ab815600ac95d802f2072055c8438737002a004c0088985006208e4203840906f636fa055c02b257600540098011130a00c445288a718321fbc8a8405fa48e055c843802f20721cdc01592bb04720dec02f8015002600444c28961006221345b091ab0d361a9c35284071af636fc05588e686f7312c3f685710e1102ae017903900564aec00a801100262d84200899107d208e41b180411bee03fc8f08c7b0bde2144394923f043a1a1a02fc157210e00bc81c8737108e02ac02f84671a0902ae425802f207202f46ca405f80be2144427802b257600bc81c80ab0632212c00a8013002226144b0803106f6228c62588a70fc21fbc1f491ab1b8a36fc4c888e7169e0a345c0909486f7055c843802f207200ac95d83239096211c39b8d1f11422d8202fc157210e00ac95d802f207202ac18c84270dee004c00a8011008226144b080311bee2ec463d84db22b647843338687008a228c453805f0fde41ac50a82b514ae35ec35887bf044a1bb2055c02b257600bc81c8157210e00ee39b8d7280571bdc00a80130022032c7a8803b133602ac2cf801d10be0c8c0158d8b1efa0e5466f8318805700ac42a8b870d810c8e6fb80cb1ea200bc81c80150026004401d899b0156167c00e885f00822ec437b8d810cce31ec8f0915b0b4a169c4c28031013a35447d68a2d0c563aac59e8f3d13e102ae00a8013002200ec4cd869b248e213201dc013002a004401d801d01963d442cf802f0c5a16d423e80ab13e242541978bb306321f1c35881990de614b4039822483331f1c35890b6815700bc81c8013002a004401d801d01963d442cf898512c200c431b8029005a22042da81730592151c5a480ab132208e4796837b25de4a742b6860e8157004c00a8011007600740658f51005a00a40b9863711020b244b089850b3e16d42a38903133e333c49188ff0d8600c41bc901108be33dc5d987b8807700ec6c583950646234c04e819901550e5600a8011002626440658f510dee00bc81c804112c200c46fb82391e5a0ffc1fe885f17623604755915b0cce2f441dc91fc86470c8c35880cb005e004c3df87f9141e36c40324323805e40e411c8157210e00ec6c587370632326c3f080ab064610443774323813a06661e090948157032c00a801300223aac442403b805e40e400a801300222fec04e8a1325022642017c013002a0044020806d01564aec01d8d7b005e21740f3402fa12a004c00a8011033200741ca80ab257600bc04e80411bee217c5d88d8118f6199c8f081c9206a354496389910c5649ec4f841e78e961abc393403b81564aec0658f510076362c744802f013a0e540ab90870076362c05592bb01963d447328011002600540f38253008226144b0803100da1ed466187ab11fe333c5a48319129a26ec64f80a70d360c8c43f83cf067234e21e7c69b134624d410a89dd0da6213419d8b4708ba117c38387010c1a08fc2ba87f2864710b418a81ad05d21c0a0f3c98512c200c4197800f197a0f045988e650c760d3c8f188ff04162774426403b802600540088199003a02ac95d86c3072a00bc04e803b00da232c65890950752494419781e71ca6196416b8285279a0d440698d2d12e247820f3c0ab257600540098011033200744659095065e00bc04e8cb107520e540658f5112c200c493d856313220c6434e884d1f760d441a783830b4e34b41058f76833302ac95d80cb1ea218b400a801100260c8c4c8833701564aec0658f51005e06642cf8395130a2584018884d0b6a22ec307860d0d323a642318f2d0a1a14e405381e70d361a8c7b08d7b06320ad43e391e68647491c84a802f013a0c8c65e8d8a864702ac95d80cb1ea2167c19180ab2576032c7a880151c860c6446587f901961f041e788c1195234c41c6925a879f213c73941998026005400880ab2576032c7a8859f072a00bc04e898512c216dc2da81991322370c19b8f2d034602c44268e9908c6029c3348b74833300bc04e80ab2576032c7a8859f0b6e0e541bc83cf085e10b40b68199088600346be9094888702ac95d80cb1ea2167c2da8395002a004c008898512c200c42218457199e23fc4918e1f20223a9422f8cf6888702ac95d80cb0cd23d421e7c379090602ac95d80cb1ea2167c2db817308860e5400a8013002226144b08031079e19a422b4483805e02741de909488af167c2da84830a72184c80880b3033e249c49288e7165233dc11d835e879f16dc0b985b5130a258401883cf199e0cbc8ee9021109a079c2318b46888702ac95d80cb1ea2167c017809d002a004c008898512c200c401485b51b2e303c44088850592151c66788ff124625d4808845f0ada33dc28b877510990e5605592bb01963d44017809d002a004c00883951b16110c00e86371161110e1ca8d8b01564aec42f80cb005e02740098015002201046fb8c7b1d5628a48f086671aa10e5605592bb10be00bc04e8013002a) (ReplayFast.packedGroup 6 0x3b5c4b088aa9daf3b5c74bcaad1d2e2a9a76bccc714f23a5c53f4cad9fa62bda41bd34f0132133c73086610d76092a32ec5f510e113d641b8af684eb216c46a8893112a0634438827500ea0b5c2f88e7e84eb2354439818d00e6439c32c8555087e25ac32e83de811b23543ac87d109ea02344278873112622540c682d7087e01d42ac85551bfa09d44b5408d8fa21d6446a808c80db01b444944f58fa21d6446a8845195a1f443ac88d5108a213c4388893112a439c0c68e7f00ea13d416d8dfc995b32b463442fb86120bec41e4ed58be21d4c2638b2f0b12266a665c85711a2332a758c8c3082a0042755c75b2765111641f844510753a7606c86ea9d332a5c3d58a929d2b12843794b4f8aba018c5a74e8f8fae224a00ec01d14ed39ce9e98c1d0b06473a736c13f070527fe44b89ff112938de24f80749b771abc6dd4e2b865620fa700c9a10f79010e02181209bf3139c97d4df7a65a2d5a6dec6b10f7e3dea6cacb83033315640cc4c6398c6274c0fd83438686023a6c6c5f721f1362e358902f18ba3e741a184a1011d360601f8f9c9af71d9443b4d5f8ff61ff40084d3990b23d92242c8e3090a2d2268ac769050533de33588aa98e3167c7ad8af49017202c6384c9f8f3e1e9c2a8852c98e715fc3d34c3f917e230472b81b9002130d6078818d0b912fe694388d50cb2480a5f1c85b099e405c94c48278c56209c7884b818c5a2c0a32ec6810cba23545c04bab874a0e7c0d8842297032e04340865d0c562eac1f6c43707da345456543ed886e27d41f68aa1159a3f4453943ed98be2c0c2cf83ec97b7106420b801097af293c7a391cd17ab1a140084bab8d0219745d58aeb0cd610dc57b4bab8cce1a0432e8bab10ae22fc461830b08322de40084bab8d022eac5818ab313ea2ec67e88a8497571a0432e8b810c5619ac5cbcaa7172e2b74566885b18ca4c6c53c80e11a5a0ea444a87d1202a36325cbc85b27c52e06340865d06d60f5473588d70aba197c0c38be296cf194c0ef4b4f874220bc0c0807481df03bc0474b3da5160e82514cb67011d283e1568bd493e31ac468087bf13f636c43ce879f00224bcc7c48b67214e062c7bc44038fde100c45249ad8d4a3ed202fc4150826017a4cfc4a72201266e97b8e5f268d264680680109313405c6fc41498d6e154489e8148930b19ac5744961961a19ac57c49578eaa48623c5c40f073d1dd62078010888717a42f284c70bfd024e0dc8e2a81231d445eb408f811e024c048801082931e2c390404188861ea43e08b2100822b1c13e8ab28083110c02087750ea21fdc19488430f822c8476887a90d6e3a24581815302922c847448b03117618ac31348bb91022c823bac4430f822c843d4939a88871fdc3a8804110761adc3ce8149a0be3dc2020c7510fee1adc22187c10f3e1e7443084570e42091423a8041029201cca3c894882931d4422187c10d6e1fdc3cf879d10c2115c39082451496357c0088149045a236456c8075183a2f74563414988ea0104038806f029244f44a4865727b2188c1a188fa8887218459088dd0eea1ea43a887f70d6e292c22b8721048a3a2458188bb088638044ab48bb9d122c0c00892c9057e4842458c7f721351dd63a883290e521fdc35b883f10c21c842bc905f0b391ca63fb86b70f8620fc2a5879c8dcf053431346c19cc200422adc4cd08f5141e945840f08a9136e1b685f510f5120e40188010021119654382391c8d118e5948911169226b46e087f088af1adc88d4443813251dc8f5901687ff1a0c34284c702f60042141d26505050ff681e8d90879f15641dcc18d0cc50c661058003216a0d3c0b98f5e80571a14341802a806f00d401b8b4a8407228c17a88a6814f0da45fc409d8d621f1c046c8930dd601b62ac8c68805f156c2e2401d891a29d200ac5c50b92156c392401390b623446de8dc702ae10543428f468023023495d80cb1ea2004c00a8011008200ac053806d1376217401790390ffe0a1c884899b013a27c484a88cb065e2e84108834f003a0ea4658409d80da023495d8013002a0044020802b014e21743ff8287133626ec0658f511efa0c62046c157210e02746c5802f20724254046831909fa35ec101802b014e1abc0098015002201043a28e368627192413dc7b11101023601580a70d6e080c3fb808c840700ac43080a681570d4c1a781730592468a04ec09d0056029c451866710c228a204ec011002a004c055809d0056029c017804100da1f84330872d04061d3c3a2915b13362e5c2468bfb0039080e3f0802b014e1adc008806d0026005402091c2815700ac05383f718ce1f844538667253d00c670585b48057055c843802f2072017c04e873700564aec0098015002201044c28961006237dc11c83f724f20d945ab884910960cec62f837b114a1c1c33381a30fde2ca448085e311c6247c25b845d020a456c2f5801d0b6a09ec1898f9680bf080c00980150022017c4f880ab13220e561ea8b4284070054008801302ae421c01790390e6e00ac23292ba815700bc81c802b1eae4aea02fc0ab00260054008805f003a055c843802f20721cdc01592bb12c200c410188a704722d841b28323109233dc1ad845d2611080e0ab908700564aec01790390e6e0e5462588a30fde00540098011130a00c42048b29047202ac5da891d00be))))) (q (q (q (ReplayFast.packedGroup 6 0x17b412c4a6d89061982114ca6d045201cc73f427195420fdc559425984b209c440188011bd509c607d82711cd137de56c8ab3190e2cc2284cdf70c524c1496642719daa096612c87551cd63a5c1388deb185d09c6262866104e216642844deb9bd6389c0084e979cd6091c9524e6b81f639a66d48755019603126d4c5fb06df0dbc12c49578bea042c6d440fb81f6255c0ef4c2f9daa30ba07dc1df10b2309c07d4c1583be216461340fb819603ec01a8c152155389e33e8df78032025c9654c8d813232326f5c6b90d76023a6d9c4cd1db135d60c482db07bd07ce7a38c3303e6359620c80109a2f0e944e982b099ef4a0c72987dd240932b607e8b4a98a71d842994bef90b6309c10c401d998e16d400e8a7a977b1a0c4028dca97632b2c5cbccc714e52e0656b8a8315623e2c5624a77959629cc8998aa094eb203c40880109387233c5eb496194f22bac9b28aa6896312c4578492197022bda46ac01b0032216c2f884bf0bc2179c0db8d648baf078c67645338d6a4b5a27ac66b1d1912c653f8afd1fa22ab221bca7d15f63e04555442195ae3284565408d84322a2201ac08d1242023427a84b1006a1d9c565843715ee4d9c552408d8842023227ac4b1006a1d345778bfb096200d43a6892115dd023625884f5006a1d342eb808d0a662bbc552881f8d363572046c4b1006a1d943a6808d103e2ef4577481f9c7e175c27a8f368baf12c401a87650e9a02345de8aec8963175c21084b08ba72d8c55144b18962175c01a87650e9a1d9c046881f0ba638fc1978e6b1e422a8a2e9c08d006a1d9c3a6876509ea207c79b84b1886e174c04689610961207e582881f15c1175e21b85d68ef718b46a845d7806a1d943bd874d0ece175a40fcaab152a417453e477b806a1d3440f80350ece02343bd8acf15162a8424691768ef7023401a87670e9a174c46a877b12c2270c3358ab2938700d43b3848d011a270c3358a9c93870cbc11c8b5728e123565488afb16062b346da8aa689eb174c01a874d0ece212c4e1843709ea29dc5f788d50b3e08e453a842116ae2b3253ac8d50b3e00d42e989c30ece023415c48d5806a1d342e989c317de02345cb84370ece29d4565928511a929d627a884b1bed23564e180350ece1d342e98bef265a1d945d88a770e5a23547ed8deb14e92fe63358aea97df2bec2cf8aee97632b742cf8ada972f2be42cf8aec94ef2a442cf8a8e94eb29dc2cf8a788d1301cc037865f0d11270e5fd8921924217ec01a808d11aa216c43a877b0cce308c2f081230b92172c32c90fc924300d43b2874d011a2ef241ad03115ed12c63bd808d1cea12c421b8b0c8963023401a874d160a1d9c549823906be0fa420084b115791dee01a874d0ece023421b877b15522a4c5678b051b6a2c323bdc0350e9a10dc3bd881f95a22c5401a874d0ba6375457d477b806a1d9c3a68765086e175c3bd881f151608e46298ab522ee14cc9fa481f806a1d9c3a684370eca023462f8fd70a661494a38477b8ba62acc553865d9baa2a822ebcaa3151a2b245708db515d1174e01a874d11aa270c0ef453391aa2fe465844d59baa2ad215ccaf915222a9c53c91ad15d509d6553859f154902ee04b8095102d00d646a885b10e621c401a8275187602ec44b83dd0bea0dc20fcc6b91ae900d642d88d504ea02ec44b8e1324061f5c04680351cd2135201ac03504ea30ec46a80bb112e0f74901843719121f0498d817f07521f5c0fc84f505722e5c3018acd05d734b453c42b991aa02ec90182751876225c1ee8437191200d43e087d702fe07e445384f481a3034404741f9824a189c31185810a5e1ae4713403591aa21c42f882751876235405d889707ba480c21b87c1263638fc12983a902c61ea40468baf006a04342e9869d14fe32ec57840358ba600d437b8c891c7e07e41b0835f07060e0405c819b03c60bac1208939127a24944998921211e041468b85331fa20ae410a4035991238fc0ef8c571a2e0d8401a85d7154629d4524904f1591175e24685b50d9e18b43988afa8a671b546d98fe489ab17348ef83eda45e389a0fcc4d5157102ee21b80ba821b401455440bb84ea02ec41a881f1876061c0c087d91ca62d5404687c10c561f5c3d488d510b62fcc43988710bea0fb46138321087612c471f8cad0a6604342e786610e4207e412545339c7e14cc32e8aa48a6714cc74b8aa88a671dec71285330b3e331c67b8a7a8a672bf457d8d731521043650385331d6600440dd85d7021a4a9c39043ed91aa216c43885f504ea1f647298b550c562ec476b8bef07d93b5e46a885b10e217d49c64bef8c562e5a5d8cab317132bdc5d88b02817709d43ec8e5316aa023431588d510b621c405d8c27086e17c41f68b9715662bdc27a852517112e5e46a866b172e2baa5c7c8c1037222fa05dc437017519765778aed1b062a3a202c1811d4e0e840fd82b0817709d43e0808d0cba216c46a88711876061c03187d717de17d4439837108aa101405d90a0880b469c9a740bb88aa10142838011120e02ec08785e90af22e3c4214bef91aa2fba67bc6d11dae4a1241bcac706622aca32ec85b11aa21cc43882751876061c3ec8e5316aa02343e080630c5619741b8845507d217c421b88370fc2120c2078e3f195a3b6c67b8aea9db73b6c2cf8aa715f229e48d68a909db7) (ReplayFast.packedGroup 6 0x109684d8eb92129040e43e841302062d74643840f0022158421283e91d72426c45287eb21564022212c87d02062d7464383e91d721bdc52e8bad082b27a41978fe682070fa43a88e9910fa104c37b90a1066e28745128a5d02063cb411a84151966321a20acb070f6e0fa484d887d0196105463f80110ac211dc1dd8e6c82072c1c3db89e721420fa443e909b032210940658c7f0282020c19b838307123cb41b0887f0776078c08181a30c22183c23589f6943b21f4850833707d2426c8628c870196105463f80110ac228740a0836107060e240d1887f0ef2184250ec7ab14aa277c50e87b3066e3eec7968235046240247b083bb0705431619b83e9113e10940c890ff183227a41dd9008882721f437b909b05c643141f4840d0826321c60c90a1066e46ac8058055077643fc5d6509d9832229c84d867120160154876909d1759431643e90cb218a321a865c87d0f52032c9588c4f18fe03a6333858d01d1431675c87510e5a0b8c3a78ffd1d32109c84d8a15216f402c855cec11fcd4286560909d8f562af25d6ca251965285603d807f0cde2eb44518a150fd21edc583509b8f6a1ec458350998b0a15fc30f50958406402a848c4830116198218dc70d06354226318866b1b4e080c34889bd2015421e33e86790021205e41e857d102d41ae2fa8d60a0bb21f482e908518fd417682e80cb0431418658287ab161d41763b3887d06f220947f2837d200617b46b080f3190d408e46d9022a07b375463f44598c6e116281cc219141140d620a92b0a063120c008832110790c7619c831c8213218497b85e1021604244c4403d899a133c430803ca04b120c41f4291852233b2806c329107d402e8048b070f6e11da804c7b30f560aa2802c7ab0f6e29746e08b0ea0072bc43d58aec9ffb2b8c3d58ade9fe3236c69c4fe7a7122aa27f2ca7f0f5629ea7eec33721e53f5e46987ff107615ec2794fd58e9e166441d4b5d91a61ffc2088b5c82bf21743ff87451fd2234c38b82fb1645005e0af81af002d057e9ff81af02bd23c634786910a8623c27e9c0b721b1312e62587ed23753f26246873b108e1b4c66282110426082c7e788f3199e15242a185bb09ca03840234ec7878e3b1c4414fc38e9603627dcc20b0da53de619791aa9eeb1fb45e64ead87923ab44424df188ae13a44a44bc18ea20ca4506cf71107d19d633a83fb114d28267bc8a09141a1d347ba8ab911b6403c54f887b17822a241b68abd235a29c2504c5f10bea29c45048ab69bcf37c46f34a099eea2ae4506874d153e038401a8ac521961ea47ba8ab9141228342dd901508fa3dbc55e4f75806a3ee455a8a9f14123dd27dcca0d1f131d3473d4f7b91b63d227bcca9f14122ad401a8f75997a2b12504cf75157217b401a8ac50c622aec0658ac7141a2a7c3a6885913962904504887111b64d4c55a4f558bee3d527bbc1ed04493dd62d5803527e1298e3a98c2e941b28345318f78941b283453181df15762ae401a8ac50c6e167c7ba8f7b14e1298e50687591a5e2a7c5068759157e298c54482391cf632248ee4a63941a1d842f68d6114c528367c48f77141a233c7dac7671eb53e267bb80cb15763e2455a8035158a18c465e8a9e9f172f4c2e54f89957e3ddc55e8a89006a2b140098ac1153e1eac6c14f77957a2b1c5068abf01e62a243998f7681e7216c0794f77957e08e450685ed10b62af47bb80fd0bce12d461b4f77957e08e471f836294c7216c56380f3984e03ca506c1df1576298c5638f77157228345384f7b998e2a7a506c62d0cd63ba4213859f139629045048035158a369c6638a0c9eef077c5318ac71576388c26a4a639eee3de42f8885714c53de601a8ac503be2aec55c863728813dde55e81df15762ae401a8ac50c6e390455b4f7586da1d64862419383262b127b2c5fb10ed1bf642486fd06c53d7e10587cf22713d5e2ba82e91c3d064e4e5859f0c5a16dc44281730b6a22042a38a410592333c491860f016605140c986909e9f233c5f94ee58e763b9250dcd970626333c50d9181114937066e092eb11d93cfe1fc88a49e7b26f40e54f258ce226f43484f2182e616ea22cc45900513c4e19a80db06a51f3e423884b057912163e786d10d9e082c2424f118d721aeca064d638bd645e2280c33711ce238c6df92ef0a013486065917c98a7006c69048298036314a299c01b0a65124e351849285ff032c414415d85fe05720adc155204904960658124829f20246b1408f829e023a0aac155011d03ae075808e81db03b404740f982b6023a067c0cf011d0336066808e818f031c04740af815e023a00cc01901f1057e00c815e802f005c0af410f802e043a787c62d24693bf61a18c5c9b1b1d846c64437886e2bba475c8eb16413be6566859f15953bd679285e0861b0aac1864eed90ae00ac9b481569dd72b5c0e48a8282a305440474ee7830e11521a1c34106853b7e42388810b5a1b3a16cc2d900e93b6e3ed84a90cb2157a76cc0f10ca6172276bc32f0d361ccc7de4bab812a2eaa76ac3b117a13ace75983d716a6394c4494eb3912e196c7f34e978102020c3f84cd990b2336251dc753147630bc084c109254d311e6238be3277239ae266899a8a23006c266851097c306e45f04e698eb221da713d2590b8a172497184a30e4937ae2fb8d7a84b3071c34a40fb81f6)) (q (ReplayFast.packedGroup 6 0x236c3d488a30fc227dc41d41bf90fa00a490d825f1432321c0df81df1a9906fe43e80292436286464388db04be1ea43358c7f1fb62fcc7ad85ed00162e7a01cc8db05e500a620980390cce00a43f081bf11a623145de805e837f00e40148575082621f412f909b190e07147f640298072199c0df825f1c4a104c356870d10fa3ff484d8701096a12e40148c87111207169758671216d00a67f280cb10be00a480185ef0bc100e60df8fe508261ab4386825f1c4a00e406581c500521f8440390030e02215c2f78dd28073104c356870d10fa3ff412f8e25190e3dd420986ad0e1a21f47fe8da7190e222412f8e25007231ac75c9004838b1ab443e886304be1ea406588d318fe18c4347858d10762104194876c837f104c356870d10fa3ff40df87ab1132093464381c51b4e10920e2c4130d5a1c3443e8ffd037e093464387ab1132097c712803910c631ac3d4866b0ce231fc80280d90c8e0714442869702e6163410387e1107e0ca46458e98840f081c380424d8d5a3ff4209870d10fa06fc3d588990f6e426c06588d318fe217c4f386670cda093485090ed118611dc40288c507d208fc79649e78196217c77b888511a61a3c2c689e7049a42fa44cc41304be389443e8f75097216446438701019615d477b868e837f097c71284130d5a1c3443e8ffd007231ac58387b31112321c0658c7f0c62221444c81bf010619a48fe4899960e104c356870d245906fe58384130d5a1c3443e8ffd1112321c0658c7f0c6222143d9825f1c4a00e46358899037e1a4244cc87d0d5a3ff4209870d1112321c84d80cb18fe217c46986670cda093480590ed2141222658387b314aa104c12f8e2518d6426c7ba93231a36296c74689d91bae0bc425b9137148e43b444c46ad90fa286464384130d5a1cbc5838e8d0ce2316c84d8fe71cea3b044f49008897f12fc24c88888d5b286443e8c8709a6104c12f8e250072316c3568b0714aa3a3468d89d914b619c4178891112e64afa356c87d1432321c2098c5b09a631ac84d87ab0f6e297435689bd1b82191c0b788848d5b4bac62d86ad0ce2370470f864712f651d2356cda70d5a1a5250cc8d31432217c12690a110fa032c63f86311b3a3f9a461c85f11a6104c02f88c2943321f40658c7f0c62234c209866713ce16342bd805f10ae0c8444283a921ba11524f3c7a9189e215e3418bd48b6318f475f441384be4182014cffd10fa097c7128c6b18fe00b431b859f005221342da8173016a0d2424680e5160e295448b838a85e7215c9a18bbd0b62055a12fc2f310fa097c3ff8c870fc201fc90d874d1666229450494611cf61a02179c87d04be1ffc643848303221f8403f921b0e9a426c63f82f328be236c7f388a3114a19cc203900b1eb635bc80142f390fa097c3ff8c6f190d097e43e807f24360bcc643825f11b6517c81e887d00fe486c3a688590826097c46d89e70bda21dc07d837093cf21f403f921b0826097c1798c8711b65184a2f874d10b236a410c8a091baa229c63f86671b664a6477980f903a5104e43e807f2436097c46d8d672005097e43e82f300fe486c3a687a91076163412f841314111e562fd8bf0882721f42098c86888b0dc469c441390fa01fc90d874d148631fc7ad868084bf21f403f825f24350bce43e807f24361d343d488cf107607cc504825fa0ba3f9a0f9c8cf10b207cc2bd8c3e81d31cec272407f80fe517c43e909b04be03a42098c8728c23ae462f8e65114a3064333900b10c20b8c179801106ca133c70d441390fa032c03f945f18fe18c465e8fe684bf21f403f8795088a18c46e440e990fa01fc12f8fe50216218404b945f01d2321c4f38c5f18fe199c5f284cd02f9097e43e807f0322517c84d825f039242840748c8728c230ac7328431114a0ba480540e98ffe2dba03fc87d00fe1ffc64387e10826064484d88a3114a19bc20390b680ff104c03f87a910fa286464380cb11a640d463f80e910752866209887d13ce31fc50c862b088a02540ac90870c45286643e89e718fe104c03f8885088a0ea42078159074228564288db30685279e33586311b4e23942124413942a00442b087a900fe21f44f38c87082631fc84d9088942b120c3d4807f10fa279c643841318fe0c8441f89f78b1a290a4f3c8d31fae40c2209c41310fa032c6438445a1420cdc20086f713d2427220ac5990021104e3d4807f0826103400884830206421c2678e610c52198435d8577201a092a209c7a900fe120c4308db302060d0c1d0928b088a166c7b885550c4d040e24188611b6603e435d8e61195501fe081887d00fe032c64384152136104c0c890ab0cde402a209c87d082601fc0658c87082a426c00885611d7242da081c87d00fe032c64384152136228c453840902061ecc3d587e91b4e0aa2081c07f10fa032c643872d0ea23a643a78ffd114e102420a842721363f9ca3d83c9142a402a03fc10310fa104c4fb801100fe321c34292b080ff287420989f70022064443e8c7f0ea23a643a78ffd0dee426c10188a3175a402c03d807f185215cc50c87e913ce2c1c3db911511fe3f9ca3d832f063221fc4ee8eee975b015431e888502d21844307846b0ade1dc428b8a251f21287643e8c7f020628724fbc87d18fe040c4fb8a1d8cce19ac9588c8693ef21f42b081031b4e109464386832561) (ReplayFast.packedGroup 6 0x1adc9bf8b698686215250ed023104d08861108074918b128477e48778b92171407887cd09ed209e414887717164dfc4138877156617d446286af0a224ee2462c3c10bea2c343a68a071a0e231458d482790ee287457b8ab3153a17d458a88271dae2c32413c877143a2bdc5598e2315b232f43158827241e38f40918bd2943b16ac01a8b211bb210747118877806a21dc5598dd9164227c43408b8893e3367450448778bda27c443b8b9e93e327c42f690c71b5a0dc243bc9f1095212842f6885b256e21c443b88db06e127c62f6885b13e2287494c85e7036e3edc7484a1d953a325c54285ed15d2011450e85cb01a62cdc6248ad8966f17b46d68b9e943b12d4574847d09c127c64f889af8bda216c94c85e7036e26ba4f8c4b5153a325c2f689f106e236b46c949f18bda216c8778bf721fa2e7a439c0ed0b9120a601a8b208fb71e7c3d285830a591dee65e862b21791bf61b68f6484bf17b471e825f0b951b761ff8d588db717ec0c180ed02651b66566863115ad14463a385108b8f1d1c7b743118bda39e42f888731cf21a0450481df10fa376431587550b8e03ec35788291cc23e6482b885b0b8e03ec3578a4b0eaa398400890870e2e36cc616933104ca189441f87d30621171e3aa885b0d6e11443fb8e61210e383c008458f8fee1e7a2b4c4870da5118e36188631e1a1cbc0208b14875f0ebc4e986230c4e160400843af82b22da21bdc3c721d244fa16cc6751c3e460488742d3822a302a141caa105062b5435a86b30b8a172c517940d018e0b6416986f50ebe4a6a169c8530f52018c2ae8c0900ea2b5c16983a50b8d0b66427828315aa1acc35a85cb01da031c2e28a2f15421ac442982010dba21dc1b882231ca62b5c1f38ba91a2e2822141c6af15a22a8419782830e5a1cd456484a70b9628bc0698c451e2e1bd2141c86315420cbc3578ad10d6a1acc4278699075e17142e58a2f01a603b4a06929b06f608b411c8a8b1e2e1d8c14186f50aba0b621d7c86315421abc56886b50d66129c37186db253603f4669837500a2472459b8a8a86f735fc4f342cb81ce000c9134275868633a20fbc6690c5e163c34741c3898e070a032c0730fb601920e1c6af10c21d24393918503ee2dea08fc1970e8a01fe50383428017070c55382cb03862a9c08f8ab1150e002c557807f15562a8413a87e114262a7c465836590be372c460841710ad09d639b823914de2a8451e89c7140a09d45528d1f0e1238d442486a50dfa0d7c07f83f311c6291c3bd427584722a84465827525e22aa213accf714262a7a0e1c11f156201fc555800b155e2a1c0658ab3143a411c0658ab3143a1f8455082710e6e08e45b088491c7e317c38383650cce12d407e85e9214e213c60e411f950e002c557807f15561cdc11c8a6f154228f44e38a0514262a7c08f8aa701962acc1388a1d1ae60dec4c990471cca1b641b287e118be0404333846313e22aa208fcaa1023e2abc0e180fd0e6e08e413a835f10921c1c25a85e910be2fa4559427587d209c442f88c70fc2326c4708aac83872a8439b823906ca0d8c1f482711092217c08f8c131a3d01fe55081c310ea09d45588e05154229bc00581c304ea2ac4543811f075e03f403f453f868634ca1d7c4cb10c21ffc5b78011099e17a203fcaa11562047c03f84cb10c2202435b92db16de0fa40088365045a202a08fc6670c62354203fcaa100fe131c55180450392047a03fc7ff10c22abc558828700fe3a2213ac1c315422a1c13a82cb8cba2aca13ac86114de28f44e38a05199a1ffc4658a4f17fa199c3428e4f187e022c5568a9f0e2e2f7455482311aa23f74317863313ba0b2a0e1c86100162abc5438aa1154e032c5598a1d0fc209c453782750d6e21540e1905f1545070e19687e1147a271c50280450e822d5c75d8fa9257208b48e184b5099a138c27083430ad214fc54f8b29075e070a13ac7e1155e2a9c0658ab30dee2a1c51e89c7140a2ab43f587e904ea2a8c0228741114e4ae490f9181122225cc0e48fc5024210bc2c9933684eb032c82f84c724aa214c35d86610432092c54f809506020c1c08183a680170dc4005916904ea2a9c1b890ef0bda21ce10c8681141109d65508371001645a443a400b9542216c005827503be2a9c1b8875910e6233c43acdd5156509d600581df04ea2a9c5528aa910ea28967178aa290eb0dc442d85f11af5002e1b8800b0bee216c6bd400b95420dc442d85ed173e21dc43a882b119e002c5598dd5154d287644f8a1984e222924fbc6f10dea1ad43598c450faa0f4c0478d1693cf495c68e9400935f3edc83b84ad0b95231635b93b8918706241d1489985a60e8a444cad71b562c4a356caf114fe0df455644b99d72265a212c8051aca3d1a209c6cf110211f45ef43fb87f63ada12fc559245d09361fd89ae837f21f40df8c7f1fce00a4630945e840f284c50441c5919e12bc5de8eec837f21f40658c870052517c2098c6b213651844ec88a5144a29743f78cc3278d03163b38825018900a643e8029243606fc2f681c51fce21f4014921b037e236c209825f201e3a6411c8fdb173e32b45e941c590fa00a48b0921a837f21f4014921b037e00e464341bfa00621f4014921b04be077c63f859f0c6e06fc20981c50eca3ff45b18e8d160d071643e80292436097c0ef8c7f037e))) (q (q (ReplayFast.packedGroup 6 0x2341aa8acd17520804108856b15210d5613e81bf076e2214315842106621b1c83d83548d8f09f41db88850c5644ec3b785491d8207a419880250416240c4a39335027a464c3114421a07e10841dd81df10b20edc43e837904fa1ea436386c3286a1adc3fb88db0e9a37c43cf46c7876e09f43d481df15da1d1c3578fa48843023443e837908410eee43e89bf1b3905ae1888d9c811b0cc459883f1197a1ea49e1933f051a05ac36181bf207e0cfc0468aef03be1a6c1dd8aea811b05ac797889f06f21b1c04646cb9d3e1722363c37901e50cfe35b858e82d72cc419883f1194632f42a481e9267e05ac5e3890317524f0c49b81dd042e094c03e41e983d229140508ce683d307a4526833f14c2236c5d482010ad628e41088f9314a915ae807876706d60ca42fd85f713810cfe1db83311d3e0cfa1ddc60710990d063a89220867f016402a807900f6015c03b833f055207a452683b704fa221431585c90b9a11f45d486cb0bd6444a19fc86303d2293403d807900ee016402a8057076e0cc41bc908514a211fc13e88850f5218ac03e8fc3067e173423e84a71752292410093a322261abc39a8b6c867f034c1aa820127461bd435892e483d307a46ce41e18d8e07820f4c63708fe09f403c807700aa0edc198840106a24f0c99f80db0b5e051c4268929128a07a2167c461205900a6315802901962acc01a8b210d0227c2014c0cb006a2c843bd862b005217dc807841c853b0f046cf423ba4b208748a380ad1845086e24c92570b9500a60658029018a1dea0eac0f9074900a6065823b162a086c0148b2116aa195c0ea8f850fba23ec11188530d662acc54e832f16c24dfc1f480f9228d086e06580d918d61dea014c23b01960b3c42786b500521dec5b381df188a4964327867f04460c946fe84a700a20a141288099061216740944029819618ac11d8b15059e1ac458d887d163e214c34c86c313e628c4300847f110222143d987b107520d0492c8af700520a745638337077621341c58ccf1692168449a833f052a08f40f5835f04364bbc39b87e51a3d0d0631580cb059e1ac444283a91b0e08ec58a86b50d66214c5598b8b065e32f407c9147074a274c56c83e921860b3440b8b61087a30b2167c0cb156631b4065834115ee111c167937e8683032c636887d0c5616ac81f8e49158e0d044fd8d010022103c8438994868321f40658d87207e2b1c2d58029110a22041a08c150dd60d342b54c6d819621f463c423b819618ac357823b0e8a41f447dcb5503aa26a211dc0cb1566324c3a288fb150a1abc315823b15ee038460acb2118da16ea11dc7450d5e49643298b9d044608ea47dcc150477032c6498b210ef608ec357862b26fe0b3c72488fb1b0e3fa247dc0cb26fe2acc1978201044a0d3c1a083a911f600a2167d2590ca626a43ea83d1173a128445c82cf01f2325e1a183a4982b1abc3a58c15088f496432984468053032c5908af7207e2b1c6a78028982b1d2c3578c151cc2041a60ac0cb1566305406588610e9614cc35793ef16422bdc0208e611496004481f810b17ca2b1c26680f90686103c7fb4c6b8ec203623eec1d518121bd20eac0cb1566032c3288af708fa18ac2dd81d50dca2d543ee88b90196194457b80d301c231ac54241d58dca032c9f7877b1566032c3288af70dca2d543ee88b90c5611f42dd80d301c22a1463593ef03aa4dfa635c84f10a61acc6538cd30be6034430c85e483ab032c3288af70c5611f42dd80e1150a034c3728b550fba22e40ea88530d6631aa0eacb5507ae194423e80cb15ee18ac2da884b0dca1f7445c93a327de0b3c54e81d509f60e941f4834316c211bc9038b1483ab032c328847d15ee18ac37293ef153a16ec0708a8501a62d543ee88b90cae056407c849b1926047c0ea936d01fa2ce22b5c56b02a638dc07c456b81962acc58d8b210f621ecc4f9860108fe127c31592590ab22bdc332818d02c632f4014832d068611c431486670d224d940ca8f40893f4e4c7998626853b032c0148ab284771d1406c402981962c8457b8d6f01962c846ec8af7110a00a40ecc34908d900a6065868115ee2c8458d8dd911021ecc4f9860108fe1ec466789a312ea24fc65e8ad900521ea48108a310ad6211c2d08fcf03b208ec4e9840d02a603e41cf86b3053a01d424f851f08f6133474e423b83b22d940658b1b06f2180484380110ac2325c1f4835f0476451411e87f519d9325e1d0839f01f20ac47248e8096cb05645b2456b8b6a21342a3856a91f734044fd8011081e23ec4ca4c8b8ea20362637c8610885043e6ac8bc5036e043a635c0f9189f334c0684c4991f606ea616d01b1539304e3368f0e97bf1a849044b7390a60cb45b94bd591de23fc49488e708be4042373c18d03121b9c29580d0975b03b42e54b8ba73a2b1a5c4c01b0d7e1f6a50ec2db031201d21c7c0f90c4e0e3c1d7429f8ffa1e7c14f92f2894b1efc35886ed0dd6285c252849b0fb520a63af9012904f1ac482487c722b21bac8e784a50936026407a87da8ef72acc413877b22c22b623bdc035164220a44138b7b006a1dec5904829956620a456c8035164222de58688b7153920a641388290bee24863b288db1e4520a650e8ab3104e20a40ef8921197a2b648d88b8896f7376465e4a1d943a00d45908df7104e1d4c42c8fd90982) (ReplayFast.packedGroup 6 0x291434a90450cce19ac450862b14a2218406c862302a6187c0d5882f136106ae30f862302a60564427807f147208ac52a81ab1366088ca41422b8a1a01ec03c807700b2015402b8c9308a229945c8847681d3027c052848d01d1057e318904480ff057c530807700f2015c03d805500b201fc5b687370146027ca24412f81fa04ba0afc58f02be291446d807700f2015c03d805500b201fc5b680a1147a45845248739222611f47ed8b37146a43dc526415f80ee01e402b807b00aa016403f8b6d2472416c1d88a4107ee0714534407f947a057c522807f14c200d4113407f947a057c522807f10d6089a03fca3d02be291403f82278ad6299203fc25309b607c411282db044e1d144298f9d0dd234c410c807f1481089e51e84db00ae01ec02c807900aa01dc115847704a6089a0afca3d09b6015c03d805900f2015403b822b08ee094c12d8a6102be089e15484fd14ca21ac0f8822682bf28f412d8a6109b6214c1298745128a1d04524897f03e23e74374849b068629040af807d14d125fe51e84db10d63254532849b068607a60f48a40928b1d1451e84db10a2094c4a287d114ca02048208a4104020d0c6298c94928b27047f4425b806a299446d8bf105e6096a42cc4990b89136e26d897f14c22514100805700b201dc03c807b00aa2164154497f80ae016403b807900f6015426d82a9128a0804820873f149200d4532897f006a299446d8a450ad628f24bfcf5528c9136e4bf84db14c127362b58a4492ff25fc5248741128a2706100904092ff21841298945098e1d243578eff0e4e200c591494580ae01ec02c807900aa01dc1158477147a136c530894514ca13f44bf8a54936b05f40e98cab01f1265604f80a509c525fe26d8a61147a251453286af0e8a2e747f48c950f5225fc3a08a49094e29340f48a41110622041d4862b0c6e29440a983ae92ff11f43d486af045628f44a28a650146027c130822d12fe29242539261149a07a452088811662220c3158a45075218dc5288b6502a64abc24f497f813e02942724945947a136c530886b80ae01ec02c807900aa01dc7df82a90422216639e904089b7136c2c7c03514c9136e51e809f014215ac522874d11b6136c7ad858e8d971904822458f946a4fa4526456b878248e2188c1bf1101096e1889044845708ac12d8f8314a9096e12d82530d8615ac42c8a610e7a43d22b5c56b0d6e094c22b83050fbd096e51e807b00f201dc02c805500ae23ec154821104b632d42c7425b80ae016403b807900f601542b588fb0552214412d84568b1f015c02c807700f201ec02a88fb055228f42c7825b845a0844051809f04b5163e2b587f704561b2c5328a3d0d6e19840ff879f172a1ea43e18ed1227a11d44408151010218ac1d78a4084571adc1298a1710d608ac16e858e91f71efc19f486b84a6285c2b5906f0dd20cfa365c56b04a61b2c46588d914d229143bdc0a301420fdc21846cb8d6e1fdc3e0879f0f3a20f441d84e905f2152c195863d97b22d0a2b5c8610e5a028c04f8261045a1cb435b809f014a1fdc3a7872b2066292224bcb2126aa44d2035c06b0d211146294845110d60042228c6bd0d7e03e4429879b0a464a2c1d24229845218f431d89028453221444083c50f6a240a014c2290ef600d4807802926b510864bf85c8805300a401a8d3b0ef608a4807907c805300a411485c90ef608a480780d3006a3082114c9b510b61dec613842083db0dac46d83290ece2f3c14581ed045110865598ad9006a2dec590416b8a560d0a040c1e1043210841298ba9004a07a41db833117a209f444282c70a9223bc0b58929109a0304040800303ba125a210c3b7215a2212060c3b7110a2ea49e1933f03ba181c040cba904fa0b1c1db88850a9207a40128903128e23fc49a88ef12520cc410b8d07266a03040a38081033a440c9e143bb95da18dc57c437b8d624e92165c75d244107860f080cb03d20edc43e833104fa22143d485490c5626fc764908513b63b04165838b0f66245c49a8ccf17520d441008fe915f62ecc17fc5ab25c202dc23e84a701ce2b744878007139a085a165c0cb210a3b041db888503c23b2443e89bf15fa0b2c35889db076e221413e85490f5207a41988ba906a22dc416380b70952128466787db12462d02165c1e101960edc44290851d82276c13e854903d20cc4426837b23c9078606581e9076e21f4198908513b628cc760827d110a44ec68385490c822d2448188ff129a251c48b81e111a61b641a88d0d0595078606586c304fa06fc3fc83b7110a39e431587a9066207846e391cf25c107863d1879d051a213c6bb838082d70b1c95981e0811b0eec0b5808d01961dec2b5875508420bfc065877b01f62164228875500521fdc7ec90992576173c7074421811a032c01483b7066210822b5c08d019600a41db833103be1086365808d136905ae210856b019605aa3eec4a91cfd1b1e80b8be08ad7108443e8d9d0bda26fa210c3b710fa0cc43ac827d110a2ea41a887a90c56080406986ed0d5e17240ef89be86ab0dac731408d884202340f483b710fa0cc4760827d110a1ea42a4862b06aa1b0c5d48201004a0b1c6fe8dbd120624dc03e82530ad6085c36c81dd21ae4b8a1aac3b7110a09f42a48ec103d20cc40df876f06aa277c8f2840119450d561db8bd10842)) (q (ReplayFast.packedGroup 6 0xaec80c41659576064c55c415f87020e240b4908e823b0474008412f837e3a22084ce7f113a0c9c72941038d5e1d246b140e98eae030626385f3021102964608dcb269a215a02fc85f0ff2371c02f88c0814717ac8664037806e2812050d0750446394a04fd17900ff1ad43598bac80f70ce49dd4079855a0a940aa814b0a4201d203bc07900ee1f0446c88950fee1f0435b879d11b22e0c5ec40798f82236401a8b0911262efc04e8bd90eba153c0cc40778f82236444a803507aa2b0c649805911b23d14579859f155e2c4434d8e1680cf1da49104059806a2bfa02bd34f0af2210a02ac60d0a1a3a243d4814e8097192479c4021805a008486d804a806700b4010803311d900b60168a610b1e28f44e6807f147200b45f58a60805b015c02c807700f201ec02a80a5055200b43978a590e76292404f80a110c2131c7a986670bc217a42f9812e805b030411681e7018208b40b2802d01d206ac03f8a39005a028c3bd8a45065203a40338a6511b20f54612845480cf030403f8a39045a015c02c807700f201ec02a80a5055200b423b80a31a362964122824701d236bc08187e11002120c4518b9102b6199c286860500ce2942081c05700b201dc03c807b00aa02941548daf0c5601fc51c875101820914123810314a236cc8438a288207015c02c807700f201ec02a80a51efa0aa2051c02d01d229a40af8a4520b60fa408187ff0145040e060923907523a4c38c8251073e214466b810282bf29a402b805900ee01e403d8055014a0aa4060822d11a62d742088b6d25e21f842b588c081d3015c02c807700f201ec02a80a5055211dc34e80c1045a290419b8bdd1f0e2134522847f0b3e29345fd8f7d14c900b602b805900ee01e403d8055014a0aa4060822d01d22db497887e102be29140168a411f0e3cb453483e911a61bba016c0c1045a00b40f3c3e902cb0d7c1978a3c805b057c522839514ca015c02c807700f201ec02a80a50552030411680e916da4bc43f08f1f04a2025404c815f148a1c640b283a9251622143e18a3d0c561e8c228832f239e2944970802d1499059602b805900ee01e403d8055014a0aa4060822d01d22db497887e10d361c641d1839f18a2214c19683430f521f0c76887c50f4e213423887251d4e3b7c2e68a4c82bf015c02c807700f201ec02a80a50552030411680e916da4bc43f0871917ba48e482d8a4107520fa462887c10207089c51e40e98fee21840748a450ef6028c53440e9818208b40748a411f0e3cb453483e911a62ff2074c07f14721d4419487291fb21fdc35b80c1048a091c6d8928b00ea36cc9568343011e103c0e68fc71891028e060807f1472091c11680a30142217407483e908623cb45228411148103a606092d1118d02960528a450ef611fc534885f02bd029603f8a390eba028405280e911a623645348a650d9629340818a490bd6129c6b1924520da172c35a86b30c5650345f38692820701fc51c875d018208b403d807900ee01640508055014a015c7a986670cd6294434b862b1f0e290431182f7147a056430f8c45065e040c228835f16da11dc4508735193503a603f8a3906521d740748a6502ca079c3d48c450d9629340f48f5311060ea4744888114a211fc31584e30cce210c3f088a507d2505c31144e380fe28e4194875d0b3a241c51e808114820bde0a9862283d317ac2538a2e83cf01fc51c832901d229940b2875d018215f491082fb108a39fc69281e903ce213c38e86ed043e09420f4d08713f229441d48bd083cf320c640928b03d228f20b2c07f14721d74060822d0fa6155c17d88450aa61bd410f8f5304a228f4333871f10c20cbc73740e980fe28e43ae87d123e638e45ec88948183059452480c100fe28e404f80a51ea6199c0748a5503ce12d4271872d0e6a296426786af25aa133422b844d0fc229a4599866b148226d452841e782ca29247a9866701d2295405280a10d2e18ac060886300fe28e403d807900ee016402a805703ce2db439a911308fa0bdc526862d0c82294453280d90c4617a429993ff0fa2445a17bc09f014217842f785cd246228d2074c1651492030404f80a1014a1cec07484e3149a12d42f085ef025e17a20b2c165148a03043bd847f14d2057e05180a108620fa47a9815f0cce368c532416580fe28e404f80a1045628d40b28a6517f6293409080e11479059603f8a39045628d404f80a1232a030405080a50d2a1a5c333864102ca2932115c3291289030611582f71482100437482f7148201dc03c805700f6015402c886116da21ac52480c1149a100419b8b331e5a1bec426859f208a29443208c9314c9030603f8a3908020cdc03d807900ee016402a80570bd6136c154869b20b629145fd884d14ca030451e486b80ee01e402b807b00aa01645b6885f14d2100439a8b331e5a1bfc4ca42f78ad60fa482d8a45082229a4207884f00f601e403b805900aa015c4308b6d13b229746af8db11ea60bdc5f4866710d629924a2c3691a5115ae0d5856a90d7429c528482f81fa33822b5c56b0dd3416c522456b85ee299446c83d510a211245a7889485ef213c03d807900ee016402a80571ea6199c430885f208a2db453486310c8227644528a51149a29743f082f689b71d8c922425b811e01d20d5c1ab0457217c53441ab90a2218c05080a507ee) (q (ReplayFast.packedGroup 6 0x258657f885b18022b745488739047200a44b082011a3636f457e4a0395fe20a43a38f5b10b630043a38cd906da2a9c1978a790d5e2bac2888a03173504263578b350211304682f8d59178a1d3c4008e5e82131f4446c8a670e8a2f6408448d791ae3d22606cc0d17a52f9e5da86ee97cb16149154be1812e0254268801b04a12f0e5e18bd28a2f156487e89ae8a13142428b4bd592ea138a4dcd19f0d0d26a632c8e53111e3f32050c763014125963b190d3014307a460480a091fb1a0c6a948b781322014715486f8dd23f8a38ec0731b711c467ad8baf17ee235c1b846e591360b84729464b8132215464c919c8aa312841a1451f8cce19ac69f8afe8a1325dc38f449f899a259213cc4a70aba155413c907487a3358406442d580de04a416a8b9c85bf35d4379420d953a34d454441d38eb641d20dbc64b156506a6551827d156d05f605e8104825708341e38d7c824704ac0be801b02b2048c3288f8d0c46127c28f8711250e4072091c12b02b202540918139a10e074c94c4123819604ac091813902fa006c0ac809511ba421c31193ab03a618ac0d4885110c202ec06c81b7074a3b14166883c836f04ac09c81230196056404a908703a6188c31581a910c2036405d93ab11ba0b5c16f883c8353032c5f280fd06222ac44758ce0825705f4437852b0d7a3e3492c82a527a60b7c8cf412382fa006c0ac8095081e06dc7fb88510cfa074c09181a90bd1048e207813902b219f4311864f056626e49d582cd036e025c3148e1507a205f400d80951fee0cb40dd8507089e03f409185090bd621b40288377191639dc14241238256048c2e5421d8f5a02aa0dbc40f02fa05642958f8d2402496415282b282fb05640db862302724eac0658343228e103c0be82a517560b6c03183e9043a1544427879f0fc21b940ff822d0e3a2294373cb1f161a4bc458a46e582fa05640db93ab054a188c0658343228e103c5d580630aa2213c3cf87e1043a194409c82d705b606d41f4809501a216fc07693b91a42094468a800b24ea229445b8ad88aa305640db862306864eac8a3817d036a40bc06885bf0bc908760ac81b727560d0c20f9146836f05f41a181b9036e08743738f8c82fb025c33e817c87c72c746838b088273056404b86e502720f8c1a18899228e0e9c427925927563e340db86e70a5e056c2a881ef27451b9e0ac83a1228e148c90b86e700e90f8e1f187bf168a0614152925887c71284359801b0dca04e40ac83e30e224eaa1f1c9a91f860f8a388c01b012a49641588f8d0b9a467c28f928703124a2c1f346e582b2025442d8c410dca49649d58f8d03721c442e688990a3e14ac03a82b10312467a44ccc411dfa056a388c4a11dfa4b8a372c85b02b21b9425083431dfa23f48a346e590b631040ac841f228e214c4d4876107c713ec37982df113104e60ac81b9275604e43728bd501b206d41f146e582b206e49d581b50dca23f425087bf068622e406843e387c6065c26683428273056420781b90c464eac2df85c317aa03643a487111f86014c1b981388e2305649d586230b862f542df86531a3a495c2848efd0e223aba5eac097135235b4359817c979f03e43134ba985ee21325c5cfc701a12dee3d987b109c5185630a8611138218cc2a94b758fa61bba5b8c8e712512d9e0e0810496cb0efc8b64b559d162bba5a7c77b09c50eee01a8ae684531ba4271407b8776349a01bc03700f500b60168228969300b48f24b47805a3d025a0c037005a2f5259dc037005a3f2222cc037005a1162478c037005a23c216cc037005a0b6225cc037005a12e2280c037005a1402242c02d006e1212595c02d006e3d5a594c02d006e370250dc037005a286a591c037005a4c6218cc02d06312a4e016803720d129a601b802d1655299601b802d22c502ae01680aa94c300b4a094a5d806e00b482149c9805a00dc4e4438b805a0e2a52cc0371ecd295601b8f4a94a700b45294263805a098a528c02d006e4d4a4e8c02d006e2742526c02d231908ce0168232949300dc016904e948f00dc9764a45805a00dc67e4a41805a4bd251ec02d006e32ca51cc037005a3d820b8c02d006e05c251ac03722e528ce01b802d230128c601b802d1fc128a60169268940b00b493349fb806e00b477749f1805a00dc92749dd805a00dc88f49cd806e00b479a49c1806e27724dac037005a2cea4d9c02d006e450a4d8c02d148d265e016902a932b00b489b497f806e41324a2c0371f9d24460168f96920700dc0168fc0870b00dc0168384920300dc0168c9c91ff00dc016907891df00dc60843b3806e00b41d948ed806e428a474c037005a3d0a004c0370011239e01b88e891c700dc471486b806e00b47c747d3806e239a3bdc037168d1c7e01b802d16511bbe01b802d1b7d1ba601680371c3d1b2e01b802d1221181601b802d1201021e01b802d010d163e01688ee8ad700b44814061805a01822a9c02d11fd14ce0168b4889c700b4667447f805a00dc4cb4477805a2dd222ad1db1f3e2a4a228cb0b15ea37b463e86d285ef0cdc561422795a22b3c545919b15a5079e3d38581193d06ae35c86bb1f8d066657a8b1316160cdc2cf8f36823b234c5de811c802f005c2f3419399a604d205cc02d006e0cdc5998dc5080236444f491ab0aea3d0c04380bd0172251c4268e5b0712) (ReplayFast.packedGroup 6 0x19b438f8105224d0bee17d82b900f619041b6832f06cd0db6467885b0d32389400987f906ca02946a387a9110d0d9e03d80cb1742016217dc07b019601642cf86411552233c5f985d285731a1403d429f90b61abc6f3407b8b5601ec15c86811412190442d8219184e510203dc0290cd6167c300807b0b56190414f85b508fa4dbc94681ed06da10dc74684b0853f01ec2cf86411d121ea46e785c6811b02cc0b3814480f701ec14f8059011a00a43358dc51412228c3f088a707d2167c32082fb0c1a183c44088850a1a04f43d483a91b350bee6488e4126450236046807b0c82236c3a6885b11020c443d48beb0fee115c41d82fb1ee2092c0fa87a2853f16ac3408a0917de023603d8641053e023415c429f80521904335917b1c82049e6ea8ac8811b16ac44286811a8d01ee04681270eca00a42d581df00b219ac2f8807b12421294946407b824e01ec09380290b56077c02c916106ce197203dc0290b56077c02c887d2362288403d866b0b3e229c40f8270824f1d4c04685ab024e298a046c5ab011a1a0402c829f0be2403c41283678b3e19048db8b96811b0a7c2d5808c853f0a7c2d5836703be03ec35b8a6286cf1dac1b3836b1ad50d9e02c865d00510a7e01485ab10b60d9c613829f06de1d846ea805886df216c6138aa0853f16ac320876100b2167c8db8bb083db216c46d9006811b0234504409f806a00e601c83d1013e199c597403983da00e42ee8b2083db0f44811809e824b05541d040c98cea080c38f409f853e17d404f8b0b01922bd40f68a9b024a2a0a0f6c09f00720dbc028845103da3302228c0c906de1a045f58b8086df17d414fc29f0db611441b78a9a88a31b6c04f80c915ce2c2c39f8ab104221bf456b845110b61d3422b822d065e00e45ab8b208dfb1b6c14f836d11b61d3443d46db81922bd401c81df1122167c04f8b0b15ce26fc5b145d59baa2b5a14fc29f07a32ac419785d4853f2ac4541829f01922bd404f8b0b235a2a6c3aa83d08bab00e40648af5013e2c2c58981df0d362e84448429f81922bd404f8b0b201e2a6c092d1ad15610326064812510b617dc769876507a1032604f81250bda00e414f8a03019214462f6885b11b62cdc28b8870898b28cc27144ab985221ba14fcf890e9a1b6c092cb3510b63dec0928ad715362c4c11c8039164231dc55841258e9a2a6c2fd809f161600e442d86fd15ae23ac55893db065e36245898a3b15ce1cfc6798f2f0d322b145b48be31cd5027e04f87590baa0494357829f1b5a14442f68b9b095607c40cb429f853e2a0c55887590e0a1b6c56b8039098a2c82382c039053e2a0c55888910e0a2bd44df8e508e0b0a7c3ac86db8bda0f4214fc125013e175401c8b210bea36b456b829f1baa224214fc5110bea36b43ac86af1cc2014c42d8957133632ac01e86db095504962ea8a9b10b61d6404f8ae700722c845898739111217d43828ad71ae6375458c8b010d621efc68081251db2255c14f801091131d64541888911b63d6c5588af503be26fc72882b891131d6401c83d10bda077c66045d58072216c3ac8c27104a0f442f685d48ec31d7c09286af185d027e3af85f112420f443b084a7013d1d8642d85fd00722c842f8892115ae086456286811b0a317a262c6812126282201cc0390be21d846b044c181961adc40487230e4213142608c9f0fbf0c043ef47618eca00e646780390d0a270c40288070022215c7a3841914121d843b388888ec3282401c868516262b5c46780cb00b23d6c63889bf15ea284c54d876118fa16d24e1c0390d0a2c4c467885b171a2ef4460836510ae0bf49a787671c311a16467874d0ffe2fc44e18b8d177a1a142e7909098934b049dc47618ec248645418c4915ea032c02c8fd1156131263b08d2e985b1acc23886ea8e8f3bcc42d86af0e8e3602610c9410e3d305606d80e3169d0ebe3748b7a80af0ca43a880570e4105ae328835d02a645340b583ae89931324733413781da334c09b4c0d9ab22184263867d13110a8632d8c3a82c319647298651250e05841504c01894e01fc6ef4b898cb2394c32882a3171127d63b4859b0a15094612887190ffa1e7a1d8c56b12a50bce1e1924b110501661d88a91154e016456682f315f2084401a8d1316011096467885b06f2395c42b84249123224402ccaa705722bac42d88db1e9229e41d88a9105e62be41088ed315ba011439f842710c6016458089db22763b048c38533129a43c2448c02910c601645808aa7159a276c63281708573218c02c8b010b5626fc15c889115990ae62d583b105e6236c7ed82b88763218c02c89f5137e0ec259ac76713c927d67da89f5154d280e9078c0d1c7927d64ed8baf1602236c4678acd14a200a21d8c3b115d6280c7da43b1876229e44fa8a0391b62b345018b01112332f455343b1954e03841798af90762405456e43b190c62cd4448836b110a0f0456642f385e60ec446d8acc87630bcc1d888cf005120a650b8f068763280c41442f390c601641798acd076200a4414cb01154e276c52843b185e62b3441480350eb22c0421283b11eb626fc442442590b628242578425117d25863ac906a9053216c3ac882910ae1a0c403932905fa4d3a179c2f312c1280e431805892c320a43ac88631eb625845018afa92c32bfc4b0885b06da401a59ac0591601)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa3415682a31576394c4118b030f82226c1d483f1066e0e02464c1e711963acc55d8aa704aa232456647c98d7e006c29d8abb09d6485c1d4817f0f921f6c0398f0b1b1e2a9a29dc53b16022a9c12a882397f62b3229dc081154d079e0f387e10cce1fe429d41e79e3e2aec0f3866710be371458141e78d7e006c60b81e683f723b440486bf16b630140fd8c73104523b658186bf003621845b48abb0fee1afc7c3822d10c2202c411885490b310041c1cdc50ce207964f48a3c8337232c5fe414787d60eac1978e5919f62f741a881e50706036c0cd8147109a249c2d087d2871f21641c743cf8ec60f3a43bc87701d92246553825515751f6ea1f87da8adb0c2c0dc8589002114ee4518b028a3b0cbc4f4430f914a0bb429d425b98a213ac57c805910762104187832915221db4108825d0d6e08b43ce8079074221441a184750e5501e615582a500f2004428e912d04b514ee3c087830d5214ec2b68bd50a291dd62068774911b020455d4889811e0e82443c7b50a6521ee34d8c4b165121c608086e890df0fd438f4825a36a1bba408cb2506720d7a3ccc76321f109561d5833119ce0fac2ee8cdb06a22f746e1800f085a06b412a80b102261e62402c5430a651e66082831512a2247a2fec6a70fa50ece57d832f1d8e2c0c19789e91ef235bc2d589db0f3208f4402871f0bfa40841d9480598b62c0a3ccc9db16060cbc4f48f791ade2d2c62d85ab0dd21c7c30284e30bfa247c44090210a8e383408244a5894a2bd23b5c115143a0e923b2c6b5133d128e3fb883e871f17142e484a301de01d20b5ceb30ca205ac1a1838e8ec3232c93f8e3e819b34cc42f88c70f3e0e5c3cf879d194a07ec3c484a1019a17a22a8c55116e51d4e42e87168a231444501418590b6289c2fb892106e105ae328816b111a061239cc4810d9d1c161df81788db7369c3478881110a23b42a18a28868b17e460042818b9217342f584ad245e0d14699402b8db62b0c72682a11ca60b5c140802b0dfb455467f402b95aa0fac5fe8b11155e1bf4403885f0056368a37ec83d108216743b48d8915310a0672982db05ae1b6c72682a112ba1bf40088ea90372333442f85e90bca17bc2f585bd06ea39fc0288b7717c21bcc140876c8dfb0fa45578807257a20f42ce87690e9e2a646c48b108db749f493d46c58832105c00888050f821b6c5bc85810d8a1e8a36dc7c1109e1e7c362c38d11291ab642f8bbd1cae004442b93688d0b1ffc3a28f9a8cbb131c91b46499c862bca31dc23f07e60d7a2fec5fd0c7618dc4eb85328bfb276c57586490a6517761fa8195085d174e1978351001e33846968553016240da2b2c3f723de317a2abc81110ad13e6112907489df0cbc8934453865e0b3a0c3c3691211036606c8453030e1b12229c1870fc22f641ea90470aaa3a0c9be832900f9036601a88d90fc213e43f18557113a2f6427783292442210406c858d15fa114c33592c28aaf13e43f18c3b03a2114a27cc03520fe236444f84f9291213bc5ec889d0f521f447f68e251c962aaa277c8d909dd13e646c832906d215947478bd888a700d446c87e108a652241948369014e15941f48bd90aae03645f48afc88a700d483f889f11b2094c22984ef8fae22741ea904700fa3a0a229c8d917b222743d487d11fda38947258aac889f113c4198452830f227c61d865705421f447f684ef0fc62bec33580630fb226740c388d90d1a35e420244ef95e2277457e44b18e5e330c0068ba285f704ac11c82fa888f1e6454a42d38052089c15c842105a60a74501442183be3322169c87d005203cc0ea802910fa216c07988d506860b4c1f49333083e0c1c62193b6879f088c83a430780221a1c2f28fb7015a17242e583cf13a5075646a834310b6363481782d321864ccc20f80111abe0c7c15581d50ed6216c92891ed050a20fc27784f92802172a113c2b910b621f456582270bee4a5c3b28029088e17f446a80f3084218ac36c8307219e172485c902f280203bc84384e71da24a82223c2b91596089c2fb876515a20a0c567929715161ccc223442185722b2c2fb8765050621f442d92971bd600a41b888d501e60d0c188902f05a64ccc20f8011055622141d481d583aa274c4dc93ff0bc90b4e16985c90b9608ec2ac866303022daa141c4a70506358a183c62b0db21084867427b8c8a09ea113c2b9159617b41838a8b096233bc5678211044e216c4678ad10ff223041f48d8889630c1c5688ac915161ce4223cad1005201f45048a8b05722b2c22384b110b61d646c54447a7e600a2183c2b915961d9c6b085d3112217741838283088e17122eec2b9018a2b2a183c2b9159612843b389e500a200a442d80f314062f4c1a18efd088e4964056823b0dc60c9409c83070509174e15c8acb10b61d9c6b0802913ca19ac774928d018a23145cf44b19dae2b3a252ccbd1595114655680e114fd10de058836087a31e7c7a6884086fb0064669436f943200a21b6c92502890bee523826085730ae403d80cb00b2167c2d582fb06da2aac4678759084a2fcc71f90b117662ab21b6c07b06de44bc2d5801306da032c02c859f084a282435686a31c2d0dbe17d807b0c8216ac43e8cef084a17d465e8a7686db0bec15c807b06da0cbc5688f5d12c229f21b6c2b900f644bc53e837d084a28221b3c91b0cd2) (ReplayFast.packedGroup 6 0x147438f425b808e2bec02b8b010fee1adc29a8645230e220457c87a90e8a1e7489e88610e4107ee20892da8367015c580804715f62a9c0d9825b160506ce02b8b01154e223402b82730322199c5808aa713b606cc57e81e588fe228a0d9c1e5008e2bec3a286af04e606e40d987bf242e1f6c3fb88b10f3a4e3c5e084fb0de9079613981b9012e199c02b8b01008e2bec553842713b62be41568081157607ec98b821115fa1adc0f28b03230e0b9c89d8ec1114621842b587e112a60c5c12e8d7d045a0ea4960839483f72a9c02b8b0101022aec0238afb152207ec5ae8b0283f72a9c02b8b0101022aec57c82730372064404b8667008e2bec4ed918722763b0445184e310c21f840fd83290ea21ca46d9928b07290ab657c866700b2015c580804715f62a9c57f89db0e762b740408abb16ba2c0c45188b109722bf2139c66703ca2c0c343856104e62be402b8b01154e276c45388a305ea44ec8c38ec10a663ae438f427383ca1a1c2c4804715f6133c430828683cb015c5808aa70102011c0f28afa84b702040f2cb5d1575015e0238afb0886112402b80991dc5015e0238afb0886112458181e500ae096c0dc8dc5157604241d9425b808e2bec221844910c21a1c2678589050d015e0238afb0886112402c8aff154e2be446c805715fa1a7412d8687090609cc548873d0422392c3d48fd517f61b4c1568adc84e70ca43a8890684b723640238afb0886112458181e504b60ca44fc83d51b8a2aea12dc04715f6110c224805915fe2a9c54882191c962aec3d48e9a80af236457c804715f6110c224886100b22bfc55386b70fee1f04458916f15ba015c7b885810e7608647a88abb081e0f5412d426f899a21843958db304e609ba224d1f910ad110e0238afb05f62c0c0f28dc51576229c1f48bfb076507965fd804715f6199c17d8b0303ca2bf45758aa70cde19c44ed832f13d21c7c377891d0886211c35586a92606240c47180db1e260b141a8444392ee2a9c1978aeb0cde19c433389db013621342d0897f088604440828361169622842eb444395d6011c57d8861154e016453c844326ca03f40ed8b4a85f723348fc885d18663ac20f2c667008e2bec43081e5119a1c4a0f2caa7065e011c3b7866716060bec3388abb0802079217dc3d5008e2bec553832f05f6112426784cd0729112643086b70bd203f45a5822d0fee1caa1cac4eb06860e841cf815505563d4208cc8610d6e046217dc8610d6e0fa43ba81199a6e202a023c1191602011c17d83e908222c0c4ec839515f90bee08c8b0105f6011c1d9c68911b20f544ff844916863094346840480bf1c0c38486a50975011e08c8b010a760ecc57c805f091a016457f869b0e5e2aec55389db174a084c105804711e623d44a289110b69011e397869b174a084424684e1008e50646728b3a89c31cbc34d8ba50416084c662848d09ca13842a184b7148a30543218b3b0b71017e02c8aff05f62bac3d28afd15ba0ecc57c869b0e5e2aec08c8b01154e017c58182191c2e100c8138c5b0b421b2c4b988d90f8212ec6a1806680bf233402f47a580b22bfc1d98af90e5e2a9c55d83310f4a047458146778cee18144c743b3823a0bec08c8b0115761bdc10c83b315ba1d8c41388d90fa20ca43448067102e30f41858bd900ea3b9c44e47a58fc61a8c42687011d1a100c8138c5b17ce2e121d9cabb04320bec08c8b0109a60ecc57e875d22cd0ece7d88b0285f704645fd8b0082332a9c446805915fe2a9c4ed811d16063b0462d811915f244ec75c8b288233047458187a50ce201641d98aeb0232434c56e8c5b154e3b0457f842713b650c438f8805114a0fa417d8a910eba1f6c57e827b092a14ca3edc1e10d621efc83784a109520d0c3ed808f16790bee38f8735047204ac17d87090a6613640228645112323bc34b480f8dda20fc1948224900b2a9c19787e111421f8c5b08afd15221ac43df83290eba1f26506879c8f4b0ecc575811d0232434c56e8b0318b62a9c76089db04063eac7bc832f0e3e3b1c2994119823a2c0c31587a50cde19c41d98aeb00b22bfc553842713b63b0444088850f520f1c5948af9065e50c438f86050dd224cc299892f16f6150c2a38afd0d62377c56e873509ca492479e8feb0232045c1a98b4b03b6085a3d2c11d154e2c0c75c89db1b4e22044428c5b04061a3c1e388050e3d0ece08e86f707662a9a1e5c0ff146101ae164895512f626641e5805d02e605bc3dc85bb091a01aa2c1c7b321bd047642f88d3023a215c40391f6823b234c42f91fb023914ee5fd8aea855b123457541fb95fa28cc45141e798ca229a0b0c65b02c107860fd81e1170e2b340f386bf00360ab444842eb84aa2a9a156cb69115e3aca0f0cb0103f60ab455d81e1154d0ab60fd81e70d7e0ab49ac8411101e2b343cf87a916622a9a0fdc1e707d207ec57d86bf00b22bfc4ed8b030a760ab41758b01114a4d5c60c87e10ce23c143cf81630f521efc4418af90e5e2ca41628ba285d714ec15682ea8a7714ec55d41e783f62bec3e48af90b062c040f387a49047319445241e790be079c47087c915f207ec57d858316021e965818aa700b22bfc62d89db227602047608abb165219c49ab45839192208c175cb030d7e2fec3e08acd18ca2e243d2879f1136160c8e783a90b8a17bc17548239192)) (q (ReplayFast.packedGroup 6 0x18c1cd885b07323b740ea80f9018e023c0d8816b1da21e8c18383658a5a473c2a785cc860f4ccc2c08b8c84bf216c031839903aa3b7407c808f018e4a4c71e84230cc5075642d902e80c7216c817806310b6075412f8edd0d7a0e5c20f816b0f4e11d429392990d0e106420b815684bf0d0c42d8b6904be1e6c1d283071d664a1c447854d241d0c1e2f6834310b62da412f879b074a0754031830710f2105c42b913d1ba1097e42d8b691dfa0f9c20c841700220d9445a825f281a308a12fc8fd04bd0d961f3843506c90f9e21a885b16d20d0c0ea9333060e146472983e7002206d497c80ef0f9a0d741c687a287cf0c0c4e98b530f450c1e0ea933310b60d0c03183e70bda107c18343e7868603b427280d10e3a06d41f38c02886b075420f816a83ab13ac0ea8439086a2fd2275c77510b63b7435e8527072e1fec3d341d58eea216c1a18efd16d20e9415287910f360754769825e884717b474841d590b603bca068075184615ec2c281d50b7e50020eac85b0abe1704a00416b94ea46ba031c0630eea4f44294864f24b218a494582a50ada0e944298a1e80c7216c81781230196108c8d780630c4e14ac5b484e50d6e216c817816b0196280c2f681d480c7032c42d902f02d649649ee8b6918c61adc0318f2b0c2e17b461185e119a61e240eac1d506e237aa1f3c18d07cd13962fd887288271ccc20944e18d7a1e4404783a4899f2824561446d80522c7a1c2c5130a1e2d3a106c69d134e154c0fb87ad0a1e1fd43bf4143804a084c1058211041a0e146448be9158e010456c83ab270a2c6c7ff81431f7614040fb8a38870b0e14426869b162a4e2c5f443858b3e27042d285a7129e238c4738919070a2b1c56c83ab1a160d440e481c701cd0e163358be911464e2c3f680c9070a2ad2106c20d1515113e1eb82a505c110de729838e87ab21dc2e442e1864a0b821adc93f12ea0a5c8cc878285d7150434884e302ea0efc1a842598d1e096478484e283cf14cc6ee4059878232f444186470c8a1ecc0b8853307f60fe40de40578f7e1ac43cf8ddf0f3a3dc496e40478d7e33c2003c057008e2b345538c7700ae079c02c8aff05d62bec1ea872f008e2b3402b8aa707f6264c62d871f06b6000c00391391ebe26021adc05700b22bfc1758afb07aa1cbc34d8047159a2a9c1fd899318b61c7c37489db081e10dc5b288a509c61bfc78480d7065e33841ad8443817a23a221bc04718ca015a207c72f0d36498c2588213066a228436988e308ba30e21eac04700ae208c02b83d5008e2b3455383fb05d62bec4c98c5b0dde2474374894b126222841978c7719c22d84007823d062a085c2188353039241421eac05703cf011c0f3406592161d7403242eb80ae011c63282ea876704446ed80fd18dd0bae02c8057008e2b3455388a70cce30645b283fb05d62aec4ed832f0a3a338400786e901fa138c1d98a79039231bc430805915fe35642f48add096a13342c983430d2e065c2a28af90e7613721d9c057008e2b345538c77045a0cbc0078ce10a3a218445287e118322d941fd82eb1576276c08888e9000602f4481884d15d61a642f78c48872b02d421b43778b6e11b42d188e88173306419b80b9000623a2175c04705d62b3217fc3f123de3e9a02bc057154d0bd60e48d510d2e199c2b34299908e423212ac29902bd0026004890c80af015c580825516050ab63598e9484ab011c5668255157609ce46586ac84b73acc445825a84df226c12dcc51054a394a0fdc8c117062d620d9c7f911961f0469886c511824a1c1ec884f17063c0a02bcb0300ae011c56683c111061ea457e887d04aa2aec3fc81b310ae0264155841718a21e8c3cf88791a9106ce57e8047159a32f43228647078206cc2d589db0ba60fa442f88e083770cd43e94057808e2b3465e89db1d822cc43d9838b126a245c5bd83c100ae2bec683862b0d462be40d98047159a0f041978d7d1bea0bfc42640578ede011c56683c110fa015c63f888280af1d1402b41b390fa011c56689bf1979015e3578047159a0f0451f8882808f011c57d81b300ae13cc5814057954e147402b8b01154e06ec76089db15fa09ec24a85331d7206f60f2866f0e3d06ee5538057160201640238afb0366020455d842713b61dbc35b81fb16063b043fb825b055a220c1d483c70ad614cc4d581bb03c209cc38f88ff147a1584615811107d20e540de844f04de0dda139c04715f606cc55380571602020455d81fb0a3a2c0a0f0c6711d2e228a0ddc9db04b6015c580804715f606cc5538081157607ec7608b03055a220c1e38533075209cc4df81e10fee1adc3b78f950f3a1e7c03c8f79065e27a438f8a3d0ac230ac1f48f51072a06f41d081bb08ea214407e8b5f0e550ab602b8273137e07845538b01008e2bec0408abb0fee1adc6d887a90f3a0ab489d8af90e8a040c7b8880e855b2a9c02b8b01008e2bec0d98081157607ec58186b70fee1ea43ce8273137e07843cf8f7900f23e5443f825b1d821dbc4ed85530a662d2449d82ad0e3e28f42b08c2b07d23d440de8d7d0376084410580fd04822d2a156caa700ae2c0402c8aff008e2bec0d9808115761adc0fd87f70f3a2c0c4588add17821cec548821105cd09ce12d804715f606cc55380571602020455d81fb1d822c0c4ed8f251102221447282c90a66) (ReplayFast.packedGroup 6 0x6160408aa481e700a400980f2818b004c01a8039030a03140ef8b350bda0b4c70241df818a07160099038818b06142f68185252e35843b380c4830b00d401c82b9002628240ef89bf275905ae065800682af19ac77441398c2a18bc30840c5806a00e415c80131412031456581df1cf2303a062c013018a2aac03d8f62818b004c5048035010200e203dc07b0bda004c50480cb000e00d44678cef1ac200e406287671daa2a2a03dc09f0bda01ec67788cf018a089c550407b8026081a017c1ef08f10056610829680270054009802f084a00a409c9467027200d42128029002a288403d8013084a00a400a816b2912055c0178035007206fc712841282d704e40ab8013005e00d401c81bf00f60054712816b030a104c5454185884a319c014416b82720054212934b005104e60ab88db0271055e009802f006a00e415c8015084a01ec71281fd15de2a3c6848aec82732fcc0178015018b3f6c288407b80f60054009885b184e10947fd836e80f701ec5d780390bda005442d8c27166a1094169407b802e03dc5658681000e10946ea8028805f00bc062807b002e03da03dc0c5005e00540098035084a458401c802900f636da062c02f002a218c01a803905722bbc5658421018903ee669929a818b0714236402f90b600bc00d86b30942031433f87591f3903162f6802f0942172c5179256805f216c62080c5068617b4009802f281a172407d806f031a345a07dc02f281a03ec2f685cb19a60d0c42d861d0bda216c3888e3081f700bc669940d014601442f685c90b9603141a180150026216c9e28e69047604e442a8f5b218610f417e86e3050a0dc2017c0c5068617b400a801310b6308c2f380d10b0a03bc07684d111661d7c01a802f1c4e06143ea83ce805f41b438e866304f200bc27c40c58bda005406280c727fe028c7c540c590b6310200ac0c50f5203ec357801510b6171c2508b6881f7004c07d80c48247014c8b840fb837e027a062c0fb002a03143a340fb8e9a005442d80fb000e2fdc062874d140e03140ab8371002a07b4436812310b6004c3a6816b1de607cc0088483006a0d0c07c8c63175a2e4c43c920b245d07ce04c864b10a61ae407c908a83db1e542224157802a048c2418ef30e9a031442d8ed311b6055c421934f0af232320abc0151fe2048c3a680c506420c9c21d843f2452055c92c909914d905ae5ae816a81f700d41ce40c58eaa005442d80c506d62fda062c0151b52004c0f6816b018a298c0878103178a235442981ab01f63c449ff8423211638f41dc89d2818b00543aa85ed10b603143578a67188e00fc75e41ed975e005600a80178572027a00ac015002e05ae42d874d0ffe44ac46784af187e07cc95a9169108616141368660802f0e7c00ac015006a00e434089bf00522fe40098af11b5e2bb40f68d41053d005620888d117ad004e00a8681000e1dbc1bc885b006a00e415c89d707ce03dc5478013265a005c576869b154a4a141978cdf00522fe46fd83c9078e26b442691870b4e138c49f877b03d6080c14d40178eb2216c620803500720ae400a83e701ee1efc35886eb0dda216c62e81d50449004e00a8681006a00e415c83e715de005c0148bf926ae004a00bc8091995004e00a803500720ae457783e701ee004c04a824b0d6e216c5b487f72581004e35b803500720ae400a83e701ee1a0442d801310aa2da4266816b002e02644c844198d6e0aac7ca814910d10f9e212803500720ae400a839f8d022b2c664802887372da412592c0860f18b4565425f8fbe39541d1416b8d0e005a031c85309c1005e42d85e116fe17d4657401582d6018c42d902f002a005c12f808f071d097e2f68a2f00e2216c35e8499094211c423789af2812179c2f08ed91dea042c2c48686802f005442d902f02d6018c00b80750846097c183838f86861e5c5b44307802a005c03a842302d61f8435e849d0a421324a0492570022042c61186670aae228c014425f818e3b7435e85210881005e00a885b205e17b403182a5002e171471e825f03ab214c1a1847127a5005e42d80630bda005400b83d7054a01cc0ea914706862d1433141d590b6018c2f68015002e0f5c1528073205e0e4c0ea8662802f0a941cf83a310a60d0c9e98b4508ea005a00ac5ed02d6018c3c691ed07463b440378ea7002905ae031885b1e3e05ac1528307000e0e3c42983430bda0e6c3d4802f00ea28bc24c84a108de26bc0788a231ca60e767448038805f1574017439b8f3a2c9c2908a2f00e90e662e28ebd0aba153c3ce438f90b6018c78f816b054a3b7442a86b7073213942f6838f14050e660318399074205ac152818d00ea108c0b5885b00c63c7c1528e5307320e840c680750ab2215435b8edd01da16fc6058ed3173d0e660b5885b00c63c7c76e82a5011e031c2118074860f0aac152812320524964008858122ba2f3c1ce8edc82d7018c78f885b02d60754429935d0685075676e80f9074d05ae0318f1f10b605ac0ea825f9dba031c1d341d583aa05ac031885306861e9c23885c50bf6495c08a88c283ab05ac0318ea704be3b4478f8c510f3e4a1c94588530d7a031c605416b83aa05ac12fc55d0a9e1e8a0b5c06303aa3a9c0b541d590b617242e685f7118a1b7a0b5c0751b62018c03a88530d623b3c33185c90b9a17dc36f406384be))) (q (q (ReplayFast.packedGroup 6 0x27c3fc8857118e03cc0a48011036a01cc278876c80e7217c3fc8857118e03cc0a48011036a018c02a84270196053c89e80730a9638aa0a7c85f0ff2231c5ed80cd00c61e743d191c116ee0b34641883e8293004c066806300aa109c04f87f9098615fc2bc876d0f4620fc16688b681e7217c3fc8857118e0fa40668063014a015421380f30292011c5b78bdb0bd2053c35e93ff281a334c0eb800b24ea05843d1858b071a0a942cb8075053a063a0b0c14f10a6018c02a84270ff215dc3cd883f167e22da0a7c06300aa109c3fc879d1b62053a0a4c85f0ff2215c4638055084e05220a7c577116d03ce3fc80cd014a015404f80f28293024c20d40f380261db442f8857118e0fa406584f11ba203f42f985eb137e03cc589930b153503ce2138cbd0015033603187f90196217406680471f2a2dbc95680f30ea2092c4dd40cd80c6053c3fc86b70f3e217406580cd12920c040fa8073227a47ac7ec41198196046400340cd8d6e029402a809f089a109c0658007019a04666a38bd0819b2b145858a9b1e5e2ac2031c0cb0f8a018c066885d1c9e20ac0a4845712922e52066c0631da21ea40528055013e046408881630196001c74489ef158a2c2c0b080cd0b56169c2d2833715620eac52c416183322b1208cc0630f52029402a809f0196001c08c8e892629046621381191d12315c5628b0b16263bac5be84b10e5e1a6c11e833719ce05845d141658b9217342f591de8233004c58e8ac3212e2a02031c7a90196001c744806281e71adc07940638d5a20ac3fc8ed116de217c08c81630f52029402a809f01962c2c031816501e62c4a0b2c9ef06f2032c00381351561058642689ad16c2169c3bd9188826b1cbc92e869b0da20cbc725820b042621344d6863b0b4e27044718927129e154c18a862f01ae14e446f8367024b0514308406380261ab44198ed102321ea40528055084e027c34c88530d7e1af435b879100c6023c1d3818924a2430c96780d11a2a334ca0e41198026029458e80cb000e1ea474440f388321b02062c857116a3a8a02ac013014a015408e8ad4814b1fe40d988cb0f82158c69880c507b602945ec40c59196158c3e081b30ff2032c0c683df05ae0b4437e92410d7a32a492d40a583f6153c8e04055813e032c3b7811d159e2b5c36c80f300aa2b44397869b139e032c003889f065e221444083c9078e1ed42718553109a268c05289c080ab03cc06280550cce4b6c1f48bdb065e046202ac6b701e6032c08e86d915ae273c0628379000e015442585a71df62b2444283c9078e3a244cb87a90d22248c0a78195028a143430840558196047436c8ad700aa001a079c11d1541031608e80c4819b2c4c45e8b0a818b032c36c944115ad029611e8e35186e15cc75d87f2813f1ac43fc87bf0f3a143404f80cb10be047405288cb019a031407980990606473c4638667024a17bc1cc41258196001c4df81650c1a167c77c8c0f15e903ce3fc87bf013e1ac43ce80c510be032c42b88c701e6473c6d040f390be1fe446387bf013e1ac43ce80c5023a2572062c85f16de011c155801110ae0312066c7f90d62217c04f80f3118e03341cb8d32819b217c3fc80f3118e407c3df86b10f3a027c07a86ed0de63e0c3ad80cd271d03ce3df87f90d62217c05288cb023a1e7404f80cb000e1dbc33388570d060aac0ae8301239e1d4c079875b20dd03ce2868f71107e1d740798a8314e23b5453940f39c061b0c3188885110218446a882c902d21a3c4e78ac90b262d22062c5270afe334c2f4409f8f7e0dea03dc01301963c9c44240798686049201cc79f00f21e7201ac0eb01a1005e5908bfb15b22a144f98017161a2acc1978e33006a034c0788df306a642d41a88c3b153a08041d483bf18b2226c0038e53089e0b8458d828d0d3a21342d389c1070a154c3d68784806b2c845428a2305422c845428a231ca60ad44b8847d0c5617bc3bb8ab3002e2c345fd8ad908da27cc01a885106860754794849908de2c6c07e810b15d217842778ee50cce1a1c2b088f0806b2c845428a231ca60ad42f78777000e25c423e862b15660cbc00b8b0d17f62b6423689f30b5600d422d8473093239cc42a8ae91636218439d8ee50d3a1eb458a884d1f7a0c6491685a71382238c4a7855306ce0c541df81c71c3a43540bc403596422a14511816112e211f432d8659002e334c25680d1178a055458a927728e1005e2f78ab3065e00d406990c1002d00d600987d1068a2fec2f78a2312e2196432d84a106860584669929b01a205540c1813502664db413f85b2802f034c0788c091136170c03f93bc8027005c01a80390572004a00bc0f3002d00a622482fa802f031400b885b184e032c0e24017802e00a404f8013954a004c0408a08805301ec2f68007018a004c504885b0052235c01c9085201e3d8a014c01300f6001c2f6802909a60314504885b173e280c5e98bc30ab241dc2568355006a00e48428f6280f717b401484d3018a23442348f5b173e280c6778516805300a403d8adb05720eea03dcf4f018a004c50485f1201e0862014c02910b63b4c0624029818a17b401488d117e201ec57040298052031446d801314122a8c0628bf506d601f20c2ca390271031601a80390572004c5048185018a03ce3a68d2f0026282410c803500720ae40098a0901e6) (ReplayFast.packedGroup 6 0x11b436185ef0636288c2e290e3093a09e4076833b1d1a02fa19dc6bb27710c660d9828f83be34b2140c9c10aa507060e381c10451092e05a818583be2fa423641438f0e183414a85a5030902d636181f30f52232c05a80cd17f632c40158d2a816b05ac361859f033e07cc465869d0d5a092a031c06305022a8c3a7828f00c60a0455180b5023a21740b592d9098e0434426859f154a4b4c40a817b146e13fc0a1800a851f05ac031811d15420a04551874902062a94316828f1aa229bc074859f0b6a382c7bf86c3016a0e5c5568fbb063a0dac307428f85022a8c03186af0e9202d442e8667098e1c9c116836301fa2eda140c28f0f5205ac7448ab10fa2232c3eb8aa91ee62a9465882a11c260a02147c16b005a047403187ff051e199c6668ab1023204bc5b784cb0e8a1abc360428f851e018c3ff816b005a0474347858d06322ac408c812f0e8a1abc50a8d328633018c66688cb17fa4af442b428f82d618ac6958054816b212c08e8aa100c6271c0b5802d155a0a3c5528f7f0c5a02d46098319199a199c6a8860d0c1e476434780e50a261634489836712461dec5548bdf02890c660b5828f154a18b408e8aa1005a2ab44248ab11d12303c3d887b306310a3e031802d065a05ac3b08ab119d204ba031c02d00c605ac1478ab1037e118a147c16b023a2a8403188cb155a032c5558aa90e5e271c19d884b0b3e2a949408cb1153e0ea40d683eb14262f7411e8381085a2704147894f06290cee5558aad1766232c19d86ad153d0cee1bc8e3e80c72aac031833a835b1a8c0d692e887771a8c3f28bcc8677032c08e802d155a1a8c0b5833b11961f446aa8e7d1c9a063403a84411c8a0b6c1dd81d3154626a42ce87350eba21043f0944a8677047408c8ab080c72aac0168aad023a2a844e3816b06f209cc55884650f621ecc02a8885078a2dec1c585331246018c42589c10c7608f41af83f508561c7c334869080c70c745d9833b070a018a18cc6370b3e3dfc04d831d0b6a365c18c4465956205ac231c0551101113e35e847a86d702cc1b540c18e9e0302226c24714d90006199800080c7212c03143b380de0eca01cc04700710d96430836486ab21841aa44498c02198a222c6010d0d1106300865e887f1804298443b8c0214b2003c627000d10e6311800681f303e4003415182a2001a21ac64f000d109632980068847195c003414d829a001a210c619000d054e0a9800682b30564003441f8ca2001a20cc655000d105e33e8006882714a400344118cf2001a202c52b000d0f9e291800685031ab4140431980462d02131cbb904c50006000831887c727241a842838bd60a0a1efd06f13ed0f6e8f48484803b16ac00e43c38132313204fc09f099d0eee46586fc877330347d043b3831a10121cfc46501950e76967816887331d742d9439790ba13021c6c02318290dee3a08fea86eb1e2c5d54373804a2a4a083c757020d0dc60138a6486df0094530436b804e29521b3c8cb0d090d9635c92c086ab1adc40543478ec64c4a19cc6b710190c9e3ff875286371964890430389a60c6a180c46308d90bf64308db2808300b402042fba41a05a217bcf0d08d90b862378df885a7187c00342d18c4a001a166c629000d0ae61a284a70bf228bc622429f907e20ec19081788287334c5a6403599a600d2009c01302850a6e00983b2851b004c83f402b802600aa142c0130c9109fe00986e684f3004c28f426d80260f8a125c013175108ee00982f6846f004c6374227802642ba020c0130081081e009881283f7004c27641f580260d1a0f9c013243507b6009881883bf004c5e541d780264d820eac013275d07160098a98836b004c4f541b380262b520cfc013162d066600983748307004c1b94179802623720b4c013163905860098ae48293004c2ff40cd80262bca065c013155d03160098a80817f004c58840a580262c2204fcabf1c8e2af203dc28506d20142039c013163a2bcc3208cbd155d018e3068613033e02fa02ac631156100b63fc807b0d5a0de4039806304a603340528055013e032c003876f0292032c003802d18c22aaa016c0cb000e3a245e8885f084e032c003889f0ede0ea41e09373078a0f0c4e38f010f6a1cbc0168553135605841968339006e031453088c70da627545ed8487154623f455241618e5e213431d89c1047a38d472385730fe505264f78b0b16262ac4397869b065e21344d692630b4e18ec07983bf026a294c31780d70a7a151c369820b1382238c493894f06ce0c5409c88df028903ce2d3859f065e35f410589c1129e342c0e381c914b101ee06680a500aa027c06580070ede38fc03d89ef158a2c2c589931515620eac34d8d7d041621344e083810c76250a03dc427023101ce00980a500aa109c58e936100f5018e42f8063014a1fe4065800700e6026404a93fd01e6231c333814905561e7c3d188530d7a14348d0813d018e0d944df86108293217c3fc80f3118e199c03980cd00aa029404f80cb0292001a0a7cac526ea2c2a0a4c2e3084e380c3188149181e22044e58abd157e2a243db82391c8e4bc42b988f08293004c11b40f3802601cc04c80630ff202549fe885f019a015421380a5013e032c1f48417269a0bf49c386bd239e14b42a7854b257a20fc45a876d09e2433c66989bf136d01ce009885f019a)) (q (ReplayFast.packedGroup 6 0x16e204bc09717c9152e03a8e530b92062444d45458bd641b44b287990c56006444081688a771d1463445399aba032a298c64d0b1e2632168c41305a501c600d8f05173201c421d41cf837e343a0dcc7850f021fa428a41b182a614bc78280f8814f073c19488451cfe029c2aa81b903620b42297c4050d7a1e72227cc391c6a12d425b877b015e1014593844e8a5b05a40da85b10cd6461c62d8ea11d72080c11441078eba041a295c3290ea214a64308fd90e523db425143478d7637ba085c769068e0ae403a81d10215149e42986bd01f20e92291c6430c7e0f342c789588a3f38d428c86a50fa5146671a87030e0208fc53445179c6a29a438445119f2a1adc023879d082610141f387750022143e945807883270d0c59e410788e612f407681928133041c04b809889ff1e746d883e700e913e623984bd09c90df66eb846e85bb0c24033428b914635143474187865230ec46c8186827701343b48f3105ba0a2a075c153141e063c0758405000d042e2f9804d0e86042c09d801106fa06244fe43dd829a10e2085c10b0e85061e1ee818689e71abc73044f187ce0b4a0d3c3dd034d0df6496837c861308ac3b483290612186c400810681331da419480990b32409430d44ed91b20ca48f987d718762f640c344eb82a6001a273c7750741139607c843889c31d148e28fe8890f1ae42ad447580a20a22210c4070dd10e2623a9082860b199c21c429f83da06ca134c081099d099e64281c484cb226c0aacd750b9902d66ef875d06521f743754019803211b408e801908da02d405480a5026205a40b581b30c6232f40654131919639f40158d548153067c00c846d02d602a41c48154815302d405286af003211b442e87a90e8a3fa419387ff0dd60a1c0988579015104c616a883f04ca3dda054c4e71f31006600c80ca81231abc3a28c530dd5006605480b50032024409884ce843f0d0c0088cab060a121a0a4c667082e11e434784830b1a0a7a098c11f0149024600c807c805f0d0c4444019816a029405484210f5200bc27083e905c21d2c3578e610022100426780910dd61bb400c8eab09364a2c25740198e96091417086af1cc20044194826704d2056c266899b0292381c0e7810b07a60064098409190c21d2c3578bbb0e4e133403d821f02b501ee194807b0121138619480a50f521d2c3578e61114a1f8441f86211f31108605480b5014a032c3a586af036610844308723099308b463b44218fc21082170c74b0d5e200c123831f0cc220fc17086ea815302a41468421913e11ea147d45b02510a1621080f911361acc9ea928682531d7425e812902a603e43598c2d0dd60e642ac82d282531d7421c82cd08461064616852f1e3a01d42bb8325025102a63d48389005e067c05f80cd015200bc0cf80cd017e032c0b487b10f6606d46b781ef8a66276462d8eb9080e1c7a0aac285017d052e941889508324a1a054ce4308e100be147802f007f133c0b48081019500be147803f016a029444f87a901521abc0818a670e8a3fa4945847310c239843ba8f99095e00bc7f48745117207bc655807502960e8a017c861230a132404a8155005e0e8a264c483053e4ab2257c3430e8a1abc1cc84bd111102a601f80b5014a067c14684af017e1ea426481c5214a05841a284a70eb6377c0e985eb009e02a442986b509971dd441444c9817e1ea43ae8473068612f407c84c19146276433383e908720e8421a928a897b1ad471d401585da0052257c4f5017d11ce35984a10dd50a3e5fd803e82cf1abc3a593ec807f067c0b3828f018a12f40b480b5014a1ea435784730e8a1bac430803e88e7040c35787a908e6196432d874507321bac02985c30b7a060c8b844738f52226c7268fbf143a288a147c0cb0366227c14784bd0982133c0cf80b5036607240da84af08e5130682a81b2897b032c0d981b514a1059e05f816713b111ce1de83bf08e512be3d485350a8615243d88169250e226c20f866b0d2508ee211823a890f03e41d34485851a11ee0ef88a488e701847004389865e032a125c8a50fd607ca11dc41900e907ce1fd8c190e3d059e1fb81b2816b08ec125819f016a07cc316859f08da19ac3d787ad036a16dc88681670b1e24a42cf860d221a1dc40598145033a22aa0f9c6c303e602d43d4838908e2077a1c4c6c303e602d4236819f0f5e1eb43d484710366032c0da88a518320e243f581c11ed6138a1c4c3fb1466229218cc5ab018a08dc149c0fd1bb508ee361824b033e02d423681f30f5e1eb434e87a904760c64333866b0ce219bc23980cb033e06d4149838107120ed426242938196067c0da82930e3e3fe4299438987121e1c09e850d05990c6605a831888f3105c208801088e70fc40d9847191b211be44a889308322f6218ccdc508d90a5646c834084f31a7414a820b047a07aa11dc3790475092e36181f3019a2fec125414384f2182c303814284f30e1c3bc82950271092e36181f3019a02d43d4824b063209e2234c3f1033e276405f4279883e1b0c13c846506ce171423484bd087111a6716846c88cb0b4c78d800686cf3ccc70a9437087109e623681b3083e226c2e685c906ce133c1f8827886cf3ccc8718bff08723c640bf8e4484f309e44534319883e226c1d4819f250e0c641b380c4872f1aec35c80ec86d717e460f4367883e) (q (ReplayFast.packedGroup 6 0x2acc09f8a9f1a6a04fc00987d10016107c44d83a90282129c0aa81d282832acc54f83f11a5a29bc0db866708720b4c2f78a23265e06bc3c485e2827f21d400580ed1ff62864559400b80263efc100800b024600ac66d84d5158d048e00987450fa211cc04fc343032d002e00987d11b76299c559800b153e0fc45f4802b8e8a1f447df8a670d5e107c44d83e505b6162c0bf854b067e1fdc21c85cf12921982005c01302064a1c44d8e530cb616f42e181670016060c091401582820fba009c09f002600544658cb1005639346958e1310be05942e485cd0bd60fb2058c8cb199a1ffc3a88a4f10ae0ffc18f934e813f004c01680130b5605ac03180150162027c7128acf157a2c144ef886507560cc44d6884d19b60d449c283810b4e182409f860703ba3544473891912f902c6009802d013e02c4568801300c6005471f872f24c62ad434d884d02d626b44e78ad304f248b44658cb10752053433487e509261eb40a1414d8b4e21ac52040b1802600b400a8e3f013e004c031921d179202c208ac1c71fa502c6719816b0b4a232c65883a91afa084407940ad875617742ad831d1f7607dc1a88ce10162140204fc015002638fc42e806311962ff43ff8cb1149e2e3c20d83a91c9a022c32e8365095a167497082a1257900569408013802a02b404f8b0d106e2acc5638ad907560d440698cdb0bd61724009841e813f02b40ab809f015a38b2063c8b11555027e00a841f219e12642f585c9015a0d9c18d8d5908724cbc08a80c70e4a05340d7837f0d7e0a8c2bc85e310a249046ba84b50fc207fc1168b33013d02b600a887d015a2acc56c831b0bd6005c943811105d609243158e530cb6354410d8667045e0d0c58d82a506d60dd46af4249815a11b400a831b250e17ac867889b0b9215e423e84990f5203bc19d8576845f07242f5846d161a27cc333866d0cd2356458a872f05ca1f2c124832f1dae0fcc7dd8bb301e60efc2994189914e228c1f487e104dd02b61ae866b002a0c6c94385eb17d2228c1f487e1015a096c1178188815b0c6c9468c11178a482c35c80ad16590dae152831b183a496c42786bd209610ea1aec01505d7107c076822f0bd6433c2c885c8845f17e41b585c9250e03c42bc4127810e3d62076c41f0f82226c2cb9286802b00540938ab315b220dc5638b0d07560d4466d8e33002627cc55985ab10fa107c117835d150a199c0e480dd01d9049e093801502ad08be20f8a231f66438c2324127802a107c1ae86671912229a00ac87d002a049c5598017045e2c6c3e08b1b08da2ba456c81c90b122c344f9832f1c660e4c58a869b0c760b941cb82eb10e226ca1cbc1110cda1c7c4c185330f760374319830307610e4e3fb88610d6e01047ca8047073508be093887d002e00541178ab2849327cc2188b650492138a172c62f01ad092659586e905ca09fa117c46d15d22c3439d87cb15b207242c489f3065e08bc5168fad05d614cc4d983f302020e4a117c46d161a1a74197884d0b4e3eec574873b0f962b640e4858913e618243018de10b2608bc37b820d07e614cc06e8704841b1a74197884d0f9610c45b2820d23b908be5748ad908da37842c9866d065e2c3439d87cb0392162408889f3162a0ec431d847701ba47744ca917e824f00542b682490f82005409385ef0cd63acc45187e1008e229c1ea83e9111e096a093c2491d661f043b7801510fa08bc45388a326ae0fa43f0826f07524a1c44785350a4202bc093430386061ce2093c8a718ae09c48bd8127072e375453943978e7628b41978d7d25c2084c23e84e314a628d43674249802a09242b6439388623a943744249802a08bc45187e1114e080c12481110b565174946827122f6049c3f4869d0e762fb43e58fad00020e4c51189710c5611f479286cf0dde2704926439390c217bc069839701e24ee442a8c3b06ca0bf4196855710721d441a893c10fbe0ea43724249845e005462b88a3114e080ca2e827122f6049c3f4873b1f5a1f2c62f8a73145a1024114422f8cd600562d5887d083e0d74333841708f208bc00a8b1b156611b44f98ad9002e2c345748d5103921cec3e580ed21aa05dc6a54015883e0d7420b8479045e199c00a81df114d08be20f82ab0ace1f041f3928881db1a442a08530802b107c1ae8411082e199c00a85c90b9a1744871857f09d615e461d83d7072613dc42a80f90a0609249464015883e0d743338599002a17bc7d980f10af24a1c24e80ed06764a3200ac0d3083e0d7433381150afe001c286917b216a517400a8c5f1591005645187e90d3a229c20f83790e761f2c1978409237a0054117459984e2229a1aec35d08720b4c2f78115237d148635e85210f39165e1f38007036306c40ac8d5e886f212c4e6435da1ca0b4a0c4c5c9022a0d740c483d71a3a10da1aec35d141e01bc21b4591822a15fa2c5c18902fe15fc2e645898b2219a434a45858e3610ba1b3c3670b9116064c387848aff001c79984388af330ec44d436788ca0d9c2e243b198ae19ac3368669130a2b645868a85162a07246f0811b024203fc26c84771c8d0836172820d1382204411887ad07620c522bbcb0d24ba2c522b9c66b25190b7e16f85cc8adb37540d945679abe496a2afcc8716622c822aec66d0e3d0fce1f9886e8ab72d942e94557912649f444a454d88a2) (ReplayFast.packedGroup 6 0x5fe0da897f049505f618c80cc82db317c0d9413f801a089c29c400d8016003457b8b0d16362b644f9813f23b22acc0b68b150e5e059607f87cb0d3a3d7c0b2416d801a2acc0058af715b204fc586816d23b227cc4258b3b15d2030454281c91ad229242a0890082db2c6c586869d01ca213209fc00d161a04fc58a872f00162bdc58d869d15b227cc5598f5f02821f2c07f8165928a213419a83710b720d2c983413d8d3a1ebc09e413f8cce002c0068af7161a2c6c34e8ad913e62184072884d1566050459d8ae9098e03042f48293150903961978ab2811b16dc046910c801b0394006928c81cb0394567800d15a61a740058acb139e228c1018eb90fd21c7c550832f109a25fc7af820b0e761cf47b48ac901d22a2a09ec20f0da1039662f800d8cd6002c337867101ca389400689cf15962b4c5678ad10fc61cbc64d937b004f28141ac400d81ca002c09e934518ae389400688a528da09c4397813e801b315c7fd800d161e1cbc013415d810e07044a98092801b2284338866f0fd628cc38f89131296003209ec1fd18cd0396338866f001603944e78acb15a62b3c550813d114a1a74203832f0c0a1b2c38f884d123e25e42d0897f19da082c85a81e326ca41441b1413d95962a845678ad30d3a19c4337866711421fac302891f19c2026c07e813d0209039600580e5160e319c5768aa90ce219bc33388a10fd60a6c554814113be39d400788e90006240a072c0e518cd03fe67c80fe81cb1bdc338866f0cce002c450815d01ca049c28e8aac81cb2284338866f0fd628cc125894b12261a7462b800d801a1cf404981c703921a2c04d80e5065e23a20aecaf10d3a055e3f58605123e2a94a0880fd065e08dc426811102f905366c880b901fa04f6088823681cb026c0728376801b25ec67c800d1222138c09e81c10b2a10bc2468f20801b1ebc00686d082971064278414194164c0a09fc69b0e023d7c4528993136225fc20793031e762652013c7ef0fda19c44508f5f16ca12c448140258f8e1e7c3ce8a17271e030a011c0270046009491189c6827b0704488869682634a0c0a584231811048e19883ab220a336a090c33506e24194369411b8422167c34e90f306660cd43e586d301da0dc207fc7cb09c503b62cf863925fd037e3d48c3b0da21b3c0b189b481bb414c55440d58ea20f42036c7450d5e01b46dd40ad95e21a7457640a1958e41247d78ab2812710c491e842e805721348328ba48027167c31a400b8016004c09880130056024c3e386b11bbd024e00580130056040c23681b3051a024c6e684ce8127004c01587d101a900ae005846d036602842678d3500160284267801301261ac43e3841f005642cc72682df094202b414f81c4815b1ac43e3875d0732412425e815122b210e47b892a108f10286049800b08da06cc6ea80ec8127002c23681b30126133c234800b0126133c0d9801301963ebc7df4093801611b40098123033e02fc0b087d109ea004c00580bf033e0a3c133401786620ed400ac16d06a1002e0058013002a39f46aa87d11ca60b6c0e940158016005c009801510be232c73e8d55177a394c32c82db05ae1674156884109a2201c42b80110126368a032c3eb075602b42ee855b0b4e16940fb80df0a01005e00986af001600544658a670a7500563e880128017002c56c801502ae002c00a8ab515b22a8403e83310026107c3e8875d0056226c1d4834f0402412484040158016004c3e8801501aa2b2200ac00b0026048c56887d115b200546eb8be909ea1f841f48ad31e3e09bc35892870952019200ac00b0026048c56887350fa22b6455089cf083e03b444d8ad326f64a1c62d8d1b1d1a296c17881a509521bbc25b81648017004c3e880170016129c1a281d304ca18ac050937f043219ec6a88a708017005c09f80130fa2002c2d580dd02ae27cc5748ac726fe20dc58a87350756094c3ae84bd06a211cc05789ad19b60054100904916362ecc0d683bb0dde021c48b87d312a60454104914a81bb005c09f80130fa2002c361841f11360ea472680dd15d22b1c9bf8837162a1cd466d8fff04a61d748de82012092162c2bf8b1b00ea04f40d683bb056a0e1c37781dd11f10376005813f002e107c00987d11136393444980dd01fe199c20b847908223e9c38a8d5f0b3a1ac40ae883f0eba2a2471f8c8916c103fe72683a908720b4c0bf87891c4217a42f1884f0bde0e6464482190b09037655f938b270a3e9c09e8304802f004c3e8801701ab377c1a281d310a6028c18d8965142e1daa00bc141027e002c43e814d13e62ba458a80170e6a07242c480dd065e18ec06a80ff07ea040467040ff8dde021c2ef851e81ab035407f811a81bb004c005813f02820534574887d002e07242c48b150e6a0de43e880dd1aa21a54315858d11360ea494381ad224a34b42548edb237a143421b40dd8016053458a813f02822ba443e80170e6a27cc33686a303921624197863b135a2ecc37485a70c0611dc6f087070b26136409080dd09c60ef46758d7c829b004c0a087d10cd6229c451814d07d21f84358818926ae1e7c6d8928707b20e440d7414d829a050433584f528b905360a0866b001605320d7cf0b12161d744144165a37a055619981ba829b137c58a4143801e0c520a0c13f00261f4420f889b250e12a419791bc827f))))) (q (q (q (ReplayFast.packedGroup 6 0x306168843902b20042058cabd15723dcc55b408d9b8a2ccc20086670299007607b883517d1002e78885c880070074001816b0016355473e818d01190286299856b07e61c7c49b835f046a085a046c44104e63932034c8e300d1022e33681950d2101a648d871f020a13ba00ec003005a007201bc9ad0bfa2132012c38d05320d4a00ec00302d60074012859f1c4a21341398e3e803b000c0b580250b3e217403188cb03361ffc666827301622ef45c78e3f0306022c32e8053109a44242e785db20e218b400e40258006018c0b5800b13ae2bc4565832f00ca09cc55c401f8cd21572007c62d001b19ac2cf8f2513f6007c2da860d0406447422f85088007000c00786b1001a002c0348af71566167c31685b508fa030c83782010eb61d746be8025075200da034c00d00061dbc0058069139e2b2c1838aa10b3e19ac810832f1b8a3c94426808d13f61a9c3528b7080d33754006400f801a000c005887d0ede003c4f98ad915ee2c34559859f1efe18b4180832f01c6036c1f185b5136a0ef42478a5309c628d4368400f8cd6003c4ee917a806f20845df400d8016000c00680370d621f0406082190eba12f48b390490dd63aac111849b0732054403486670142371456c40a18016000c3e0800d006e030410c875d209212f411191670d621bac24d8eab07320544034866714d60282072c8fb05c203d2060ce3f1912000c0058ac713962ad455c8b5706c208b40608abf16c218ec62f80938cde19c4502809281831fdc060400d801a11b40ef80e5114d00de00187c10252000c3e081b1250e283c0a5803718360aac293934c806f4a1c1d182a5006e226a072c00d01960cbc0ef846d0366000c3338671027e03940a584cf03da0eac1c0842d1b9a0bbc15b8b2b1e29052e3e081b1250e01a416682a5080a325a072c0030f821fdc35b80e510c222c43cf879d099e3dc410c875114960d1c41f8325055d04fe333814a82631a6c3978c4b1ebe055c377890302aa084c2b441298832165a034c14b087200de211807480630ea44e9400d8006002c0068ad915ee2c340188b150d360c044f9876f10fa2acc197814124c6026c7af884d006e27444bf894514a6150c1f982590ae215d43804037865e0d7c11e8b6106c2498c0a0869b013621344e8897f1676294c924891b14922d9a018c003008203949bf400d80061dbc0058c57025204c46448e3f001a00c45678aa1156a2b4434d835f1c2e409c62d8a04806338fc62b941b07f63064018803700d22134502835e826304a40058c57000604fc5658acf15422b441978131080e10240abc69b0e5e316c7af884d12fe1c7a049c66f0ce21814043891f12a6024c0e4868b20a216da0a3c6670ce210e4828862b0b6d04fe00183f702631f0445288a70fc2199c297804709ca108c20c807509fe4a1c15285268253002c001876f0dee0394644941b1dd204a43338ab50ce20532094ce3f28360fec75d8a3c81cb000c3e087f70d6e1e741f3852f03623e5402384ff06864a1c1d08c1b08461392054c66f0ce20572034c6fb17b900de55e89cb0d3650c4453866f0ce207cc25886ef122200dc4268a0516ad00de4258069006d00c655f8337070500365658aef07ee2ae43d08dc51426100c813857501721ba4054400380060614006401f8c7e00c2006c00308da06cc006847b18be0a34333801e819f07f46eb408d8b3e0232001c003019e2c6c6ea8ad2819f000c005812915ee167c0678b1501ca2eca094c0030016003c2b980cf8b3e00343e88dbb08fa3342007cdd51595000e0018ad3163652040078ac1283630641fd83371d7602e4374812716c202a60e4894b0125003e0018b1b290200340078b0f155a0cbc094809196c22a5a007c7d1032e21841a18aad02520242001c0030d462124423800d001e32240548b150e8a218400f84170906095a054c00f00061a8c006941b1dd21df4333801f15a22aac77083ab157d007e3e887451b76065c43084f31c2a033a007c0030d4602a4006800f162a007c559400f801a02a40018c570d561a8c4248131251a2b44555946d07f619bc4f48b65001e240a098c745032e007c1a182711bd20bf200fc8470fa23efc6dd820108fa44fc82c85b4800702a4006813f13e62b640ab8ab30282000c0a38ac680072c54197863b13e605f40948a9d0e6e2ce45b0801f1a3e0fd43f2871f0dde240c488891d1aa2000c082412982621f44094875d097a11e4142817f1136274c211841910a60e620bfc3a9111e35f42bf8fa282fb2c54333817d153a1cdc59c8d1f034615d433b417d8fa204a20abc00d0fa2002c7df87450d5e36ec1008ab31afa0ea444d842308320e640e18a07194d04fe00687d1027e4a340ab8aa115a24dec1978c89109a0a3c1918a8a82af04fc94686710cde315c05483f7013633544528aab0fd60cbc8ee8b65001e23a452e81db26c904fe00687d11f7e1d143578dbb032e218427981f11c2a033c333841708f21b1c774848323aa0a1427d40cf9f7e07c435787d105a60b342118419019e0e6404840a9801a002c57b8acb01520fdc4249339114a0d7c3f0822d0183218438b40a980162bdc56583f7274e317c1fd88a51832199c0ab400d801a11b4242800d044e067c00580a9027e032c23681df114e077c06680a508da06cc333817d018207d40bf820b0da9) (ReplayFast.packedGroup 6 0x1cbc31691390f9603b404e85b4815b000c21380ad227635bc05d9421004a046c397870f162a343c8c38f2511ca20740f380e1168e1a5a05dc0031ade44ec424884b06660cd409083710e5e1c3c2da40ad800627bc5908b130e5e1a6c7af8e11065e055c42692630ce226f479289450a82190c271409b80d6026c0b5802d16ba167c06380bb0159031e0018331158a3dfc0df83491105026e001806b018e50840c28d6f2276009442688b10622355c2d7809a804b211c350802483131ea40c3c7f70a2106160018427018e0614a10806b164222c40748ded150635c44268cbb0a3a3ea4105821312fe023438f852311c9061603584d301ba012e45881ce804b1a7c025802481bb000ca1082fb15364f6c7af8df3069e0af46b487cf1e26038c34f8f3b146a098c160838c818f0cbc035c00300c62ac44e38aa91566343c3208f25037e1edc44288e500d60f1459480c680d7000c558864100c62acc472888515521edc3d581bf1e4a271c45880dd1556384459486e921da01aa0c1c7b70f6a3d7c1c6413b86520da409d417b8f520afa0b3c5a306e216ea090cf5f109a44ec6b7812082bb018427189690ef612447dc414d837e32e209fc1531da206c208dcf5f023504b634d8c4b1ef22ca208dd13b1ade4f5c271894502422132084c73f021208444f68fcb0d421a7c025838c82131edc7f740bb810202ea07fca511595037e0018b0b15ce31f47af800315364f6c4f68fef174a40ec4ea913f0a920b241c640d998ae1162067c1bf08aa146c7428866817743cc56040ad800637b470b8ac481370cbc04d884d062642d42d08b4e80ef000c57a81bf15da02b47258a8f054e09f41e08ab901ee2b2a036c51116d212cc202848680cf05c455a402980062c845868a9d09fa2c6a00ec7330e7e02fc60881608027382c3674003805205ec009801d00060864267400380da000c46c87d100cd01b6009800300ee01b204ed02106e101b60098227030a033441880ca8027000c5fd800311b2004c3e88067003a02740bd806d0027000c5fd8013030902c633787e91145004e009817b003a02c417b8af7017618b42cf88b119b902c6009817b0006236400e8219019e1f044588e9b0161033e067800f15e1033e62b801d0006109c43e80a7154a2bb454780ad065e4a1410e8e4a814f19ac45187e9040618b42cf8f7f221a1834792831d0166144c5ba401382f6029c3b7801d24da21f462a80cf161a2acc54e8af7162a0cbc07680131b06498c52940cf803a49b462a817b014e1dbc001842710fa19ac0078219154a2bb45aa92850da21b4c1978e0b0155029e00e926d014e02ee5868b1b15662a7408d8af6814f007493680030cd6375c05380cf088e3fb47fd80d902361142053cdd71efe07f204ec0631ec5007e2d285a711c621ac1c2801f027101b6053800311b21f440338185003a01b404e40a78006236400e8bbf0ac636545ec409d813a2c6c41b8af71c862c5204ec07d1d06375a036c7d10006236403640679d36000a014cbfb0005007600188d9065205ec00e87d10eba02748f980a705ba00a403340a7800623643e88e7f0aaa4442014c01d0eba1f4400191f311b20ca42be82cb02121abc24181671f32069c053401d80062fec014817b0006236405d8187003a389416e80df08da2c345748af70a4a0f8458d8ab313e60cbc3e58ba519f2082c522864301fe251442640df800602ec0c38029003a000c46c80d906f9007605d817b029a037c00e8b0d15d23dcc57b401d8176037c001876f02f6003c00e40df8006061c23840bb805205ec001842710fa04fc0a68e2500ce1ea461d816301762c6c23689f315662c3457b8a85162a03843978b2301be49743e583510b5a385c29140bb82f600a409f814d00ce1f6400183290ed2236461e8bd902ba08ec44b406780060ca43b488d9187a2f640338817113a02ec185812c82bb04fc0a6802902f6033c014859f1c4a21344ee8e7481bf0cd406f414d80060ca43b488d9187a18f209fc02902f6000c46c813f08da2acc5868af70a4a2a1458a83e128323834070869b0b4618ac0c1413f805205ec001815d029a062409f80f715e22bbc41a89d8827f00a41f08e2518aa04fc5518aab208e026c75c8518827f00a41f08c55031a2c145838a7b1cea4c8c9b289c51f5248b4599813e831b00a41f08e2500062364237809b01bd062671280a502c2033400c8e29017d057600188d90f8211bc0a6c029000605ec00e859f029a213473a88311ee62a8a0a6cf01029a1a6c0ae418381be297c44e417b823a000a014c00317f61d44001832911b200a407484c7187a2f640538483108605ec20a40a7990227e411b402181c2331c31f86430b724d9410989b50042340a014c0030052029c57b80f7157205fe6e286710119029e001875102fe00a446c8183030e13b414a8f710fc2120c0538dd715662c3458d869d1061060e0bf8183030b000c46c81848307060c53d8fd11551060e2cf8183106228920c2c46f0fb230ec11d8c8e83071a74571848d0a9905fe00188d90fee1f041a0417d82a60aca0aecaed1f0229ea0a6caef1f0229f20a5c417131104fe16280e11fa2000c213887d0a46331c81088e50b76211c2d086e90dde1b2c4aa89990fa625e41e681dd233201743de8784825310f480d40f588f20302061c4050599)) (q (ReplayFast.packedGroup 6 0x2a7498b8b1b0d6e1fdc3d4879d0a1a46a489d89f30b6215ac4a982110b56109c878800111622ba2000d1a9227616c42c789290aa6020410889d5008a05540008df3069e270443f9010806f00dc7448003006e00ac17d8a9b27b60e7436b884710921a7423e8df301a61bdc010866b1ef234644fd40378056015401b81bf00d622c422a406b8dee008c5288a8b0a3a01da01bc00300aa00ac4f782fb27b62b5c0a7837900fa023403581c7006e1762046c00315ae23ac661407d80ba151c2a4853d0da6488c42386a10d3e4044309892701661f4a035c0030cea27bc52984e314663cfc16c405580560154011806b0f6e1ed42d8851d0a663de438f863111c901de3db85b10f6a15ac4a983170aa614cc3d5821104ba35f47bc823110fe1c7c4e0867313f501ae0018023084e1bdc9ed832f1ef20864055866b0f5a151c2a490c913f5015600182fb01ba115201bc17502ee0d5a015c03704a62acc554802100560154138806b0e762a8c63a8aa080d7000c5508aa9138e2ac47328c3118be229460c86670fc202344408811115a18ac54f843902a60264784836f0da10156001875104a62aa4558832900aa1cec03b888100062a8c2138ab10c8a191c4418eb911622aa44e380210b562ab4086806b1466258c27182c50576160436a406b96661e0415d8a4c80ab000c2138aa9138e2ac437b80771102220c31581770c8a3ae403582b5058a427c6d286d1153e2ab442487f70e5227a42888075147a054c27583e90f260aca015caa900aa2a8455986f70055015602a800308c62ac2035c533149a24e419b84011f0e27a4408824080ab000c01b8329084e1d445598aa9138e2ac43d481bf0f6a128c2c680550cd622146e2869302de28a201bc00315522a1c39e8ab3138e2ac4035807d154209c46188c5f24f2229460c8e650cce1f840468881110622b43158d470872054c04c8f090a6607cc01b82e301e9026634c810d1da200e2046c7e100421bdc3d481bf0f561ed435b84e313461fc417189e91c7e13fc21280c080fb000c0358aa9150e1cf455989c715621bdc21380771102220c31583a902ee086454f86451d722934162813d05ce2ab451e87f707d21444768815309d61e4c1d1407780062aa455886f70f5206fc3d587f70a222a7c71f885880d72aa455986f700d600ac550406b80062ac42318003084e2aa455989c715621ed40358885043228a4036c66b1b4d01ae001805480930aac07a403780062ac46189187138e220432384e30a660fec55688670162092c51983f906b500ae00183fb156201543358dd717d23df44428203024e10ac83940258b3e00da010c0210006009403981b28043000c0128169019a1904052802102c200ac720816a8057000c01280cd004205840b486410196029401580bf0e6220b45b185a1030601da015c003004a033401081690c82032c01580491b0e14aa024c003062205a2015c003019a05a4236816103f602940e2807d0212133c024859f0d6e1fdc430806c804300940668003005602fc26981690c82032c052806b038a1da41948021018a0c2409d804d04560da430d8d3d107e3cc412190c324a216347658e8680430294070802100ef000c0b48641110a0f1c6b780a5216a059a035c69b0c82295c1088733057a212c19983351ade0dc42da404b82760262024c003039e05a2015c003009605a2012c003004a2a9457a8aed00922b6c4eb80770ede00b457b80ff00062bd4552913b1d82275c8c38533134a25342a9808115721cec21380f7151e4a1487882e713aa011447f815503c23c941a7887f1b0500960018049004a277c585930d15522b7c65e8d6f06222214440876f005a0f1c5a48b0d0912492479288e50b76038428e88ee804b0124035802502d600b42cf802b019e023403480c7243901a63a8885d0ffe234c194934f108615ec45f402b80062b9c63e8ded0e7600aa012c003009201ac0468069013a0f842468023004a2c84589869b1c2200ac4258b3b02ae190c792408d811a009439d8641197a2b22046c00313de2b9c63e8ad70e7605047af8b3b075a3cec01588490d3e38cc1c64069809201ac0348081004a1cec3208d1115d22adc1888881001a0622012d13b004a008c08d402590920092034c003084e012403589ef16422b9c63e873b1ee6037c7af87511d720234562809b022202b45b1902111ca168403440ad800621844f7862b0c86059458c833901e9026e001832f13de2a0c6b880e11976084c29185ba80d7000c0318ab1138e2acc55186411a1e12345b18f250f6e1ed4442884b0b7623940b9853313d21c7a024c00300d62bd45768aa513ae134c03b802d15ee03fc0018af5154a3b048c389d7227614cc4a6855311ee138c0408ab9084e03dc54792850e7a43c402489e1146a1b4c229815c80d7000c035809b13be2c2c9868cbd1ade2b3c442831111020f1c3b7811d16922c342a392491e4a23942dd88b101c22c14a1888ee8137000c035809b02d600b42cf812f1bda357204dc09b00d602b4074913b01765084012811b0e5e46dc56840e9800627bc5908b1315ae264c1fd8141026102b604d806b015a4c0406ec8b1037d02b6001809b00d6134c4f78ad7065e037412980e914922a0a04dc06b09a6026c04ec0ad02d600b40a6809c818f05ac01680bb013b000c2cf8b131632) (q (ReplayFast.packedGroup 6 0x3cc1df858f0aa614cc48c89671382082c85a86d3022a1244106858907e500ae3ff88d3068100a6001800100c62a6c9ed802900562b145ae8ad7077e35f2015c3b5145500a600182fb00c600b46f693db15361b4c58c839d0f5e1eb44f7816b004216ac2c785531232259c1978ba71f7621344be8491138208c497e402380062b5c56293df0245002e20083fd114d0006001802b004200040058b21161a27cc0118ae90e76020489d8ec1158e00a43a8804116363bc42af869d04f636942408ad9065e21342718201041601ec3bd822d017a2d2a014c00316422c3489d873b13e62a740148211235227542b5855302aa254c1a783c115b243c404e93c88047000401084d3015a000c00589f3161a2c84000802b004216ac54e82f726fe084489d8ec12352154c4b38e5d00460152005c003000200ac010800b006e2c2c5679373110632f43d481bf05fe02ac55e408d8aca32f201bc003006e002c000802b00421d440548179015a02cc04686b70fee0264768842501ea21841e14099813220ea046c379004202b40df888318ae0f041e383c9011a2b4c39d8da5230e3b94058832f13d212e4105835b09c502ce01580679912315c04080668153000c01b875100160004015802115ae02b457388610152132422b40a980062b5c1fd873b04a6026c1bc8b190f9602a405d83f91fbd02a60018ad713de094c3d688eb18be1474054409b80062b5c56293df06620eac6e68fa712da09341748b2b1296050a01bc003001600dc58593731106000c585805582f2026a01bc0030016008401586f702f200dc04d805508aa220444186450c8e0f041e391e91516138c108931705ce392c4d18a3503c2278447f409b8f5206fc35b87f70f3e1e7404d874f1ee228441e8409b8f3e13a441e82f9065500de001800100160864010802b05f62a6c9ed8ac5006e0e747f788491bda11f41a9809b015500de00182fb04322b1456b93db153627bc010802b0f5200dc57389d501562c643d688eb174e14741ca81f316ca27c2055c6b70fee3e5427f842501e9002e00180010056008400580ab13be2c2c3a88329015a012c441827d078e0f2455e88811d7214743158645016614cc0de8b068157002c000802b015600843a88329015a012c01080ad10c21d442d5913b1102461c760862b065e3ae428e942109c614cc37481bd0cde228c3f082fd068e02bc51a884d121e1184367873b035202cc57140ab800600ac000800b04a6008405580ad15ce1cec001851d1d721bdc05c8ac50176061c05984251da102ee0018ded16321b4436787cb0162082c240848b0e3e25044bb8297037102e62008f871832204441240ad8ea230446ac84c7178a06ac22684788157000c3d48001001600ac0568ae70e76000c28e8eb90f522184197875113de094c21386f701722b140c38b190f5a02c405580870402082c49e807b0482091c1228b4b06be11e407e83e90bd213340ad92ac817314745998401183228f405c86e90f961eb467284e2815b00dc010409d830e1f0c768928b084a0744075400b800200ac0058219157a000c5858023110218ac0598b071ef201f60018b0b11060f1c44086470c8a277c05881e508fe0c3c15440238f52061c0df400b84320004015800b0042015422a802100aa01f4440862b11060f241e385ab0046461c2b5855300c2251c4b38979013a02b436b86d108fa212404440ad8422082c76180ad0167061c07a87c31da21034155817c815b219c54b86c9090202c40dc8515052e1fac5c8409d9ce2397203ec8610f5206fc3db87b50d6e061c99089cb10aa0cb4766834f0a3a14cc43f807c8017000c10c8021000200ac17d8a9b27b62b14005839d1fde21246f6847d1be6061c04dc0d31da210942e6400b80062b144f784270f52061c005403780061d3c2f583b91ab22f1478890670291002e58c87ad065e02aa000c0030056002c585800118c22b3a000c0030002002c3a88b0d16160ca400ac66b0029002e001800100162c8402081bf00063a24590400b8006002c0008021006e1d440bc8e89025e1ea435b87f71076015404ccf710f3902365288ac8806f002c01b800080fb3de4472871e80ab22c460885eb178a0c447889066806f0ca43a880371d12012e3d48529037d00de458812e802b3a2431887a90515002e005801380061752005c00300021d4401580211ef21474009873b15ce012c541866b1b8a28b4451800b0fc212ac614853705fa043c317871f0c2202bc1b6401380060004015851d1ef20cbc01b875113de19ac5f48dd71b8a0fa49f387e110c20bf41a380af00262b9c7d6807d00aa18cc348816f002901f600187510fc20d1c37b82130f96450458c812707520ce42b0807780f2004202ac3db0b1e138c38f8929146a15bc0a286d1041604e2009c66b0ea20084269800b077212ac34c8012806f00040158037000623ac5f4403780061ea4335832f0652109c3a889ef1bae1f8441f8f791b8a16340058ae71f5a1a3c055863304261314529400b80421a3c3158c11178a17ac005400180560004586803700a901ae9b9888280ab000c7448b0a806f000c58581bf0d6e1ea43fb879d0a1a16c43b789df0dee18c43358dd71d422fa43088203169206740fb81268003000c0158021006e2c8417b8e8900062c84000804598c22b62000c0031642) (ReplayFast.packedGroup 6 0x8400f872d24da1c340268c5b155229ec39b89df005200cc42388490df23ea41e58362809b17ac194804d06d208ac25f80b88067000c00b8b0b00022c1455480210b56020455e80cf027e4a2c73a884d1d8e000c5858ec118b650c48d5871f0c0a0aa448a893320c6191410b8881174e02dc07385a908b649241a18113013a0e8200fc003002e2c2c5868001160a2aa44ef8ec1003e3a2475084f51692150c521401f8006005c5868b0b00022c1462d8aa901022af401089df0052033c09f928b141e39d400f943123561a6435286a70e3e238c05780df016500a60018b0b161a3fb458381bf114619c403e401f8006005c5858001160a2aa401085ab1cea007c1e38883058e35f200fc0031616213462d943123561814831871f1266245476082a90c8a22042a1801f042e2e9c05b80e70b52119c347924901761c0200fc3230d1d005e0018001006605ac00b80291625005e0018033005a1a6c397806302d6000462a812f163235743e5884b00aa2b5c00f83bf038e06b41a784330422082c00b8314803f000c0b5872f0d3600b46ae884b16321f2c00f81350f5a154c4e0820b047a38d43b981ea803f1cbc1d58cdb035a082c00f89c109261eb42a94055823a00ce000803300aa2aac58a8ad100062c4c1e0808c80ab000c0198001004216ac3978c5500aa2c845598ad901023b048c38cbd0abe2b1c3158631027e001c21c8405068611e40018b2101022b1c1e082ab074e0fa42e9405580061cbc34d805515622a844b783fb28aa21ea02ac00301522b5c02a872f1c221a6c62583fb0dd2252c38f89830dde016c02e83bf038e342c1088d831bfe0d3c3dd815508ba296a02ac72f1c221a6c62583fb0e3e24542d58055077a084c9318de522820cd486c924a80ab1cbc708869b18960fec38f85331e12035c397869b1896357442583f7114a110c670402380064f7c4ec8022806700040108055006601b406e872f18aa0cbc0308ebb047e09fa030c0030d361cbc426896f1d82461c03089790ad626ac4af89470aa6259c27180810b56020c6438b1b1de21b4474484610922082c1dd858681071a6c397884d158e1dbc04183e90eea0d7c6708561047a02f43f98d990fa5020e39784270106102c1af8ce1047a02f44e087d3027e033c22d819281071dbc5da869b0322020c6af87f31e3e1c0471a8467097627043bd844f015e3b44202842509d50376397800118aa02a2067c4350f86165a054c72f0d3625bc1978ead025901b602a80330e5e1a6c4b7800118aa109c01085ab1566312c97580cf109602a48768647153e0c4444283a900da04fc50791ab0e3e181406e893320c6094c10a86d308c216a405786db01bf101433382cc81bb212c543839f04720d8c23380bd0b51033e55980330e5e000462a869b00aa213419680a921da191c54f8311110a0ea48d2813f0742274c3ba8479018b104c16640a995661cbc34d896f0e5e3ae443d403380aa000458a80a9109627a401085ab00022aac89d89e3230e3b042c780a900661cb49368329002a418c040873d09c625d449f8533134a24e41208297019e078406240cf908e1eac3c2846b0371031655f89e30a66246c2c7884b037a28f45b68b0f07d204fc1b180bd020a16a422d8c2b0686044c1d083a90a0900ce213851d2276278c8c38ec10b1e020429989a509c6248c062906312ea24fc4238297006607843d58d231b4a06e41818232806744ec4f191871d82163c0408533134a138c49180c520c624e44a680330482246c425884716da0d8c05e81050b520b3c4728c2b0d9e044c6f140c58cd6375c7be85a70c62080c3f8856f1d2e0492019c847042213f48788e4b1afa0b9c0f0803310fe2392054c00101522aaa05cc61b048604da054c9e30102461c760913b157e14cc27189a501520cbc42686991c4a1a7451a813f03c202cc337851d16d902ce45193570fc202bc20287a7059a0aac23c40a98cd63df431881e113f501560018427000200842d58ab116262c84397869b18963844054884b24c602cc1bc805523561814365808720c625e44a3829701721dbc09f80c524ba11842d480b7017a0d4467083a907d2283c1d180af05561014063c47905990316001872f0d36312c708884b23561b2c4d0860520c6256448c926313de1eec02e8f090a860f341a880b712fa002423392490d1e30e405dc1131142338205cc00316422c649aa849708ce33b202ac72f1c221a6c62584f51d720152059c00316261cbc054884b24c6384434d8c4b158a409c30280871252251c9f38f871b2227645f480ab847a095202ac5a500a902a6001881f162502761f48ce080d32ecc75a828080ab000c34d872f13de1b2c37789a102aa213493189c104160b0c5d14037962a464459c832f04722d8468f81a1069e097467187e5148d005e4e0894e800300040168003000205ac00b812f1615005e00b8001005705ac014c02d025d005e001800100c600843ff802d1bda00a401b80030056094c0168b190ffe27bc0b586cf0da21f2c1058017158a2d7456b832f1f7621344e080f3077e1b742a9848b15cd005e00182530ffe27bc0b58e171382253c36e806915ce2b5c24583ab0aa6005c685402b80061ffc2d5802b006f1cec36e8ae68057000c3d4802b15ae00b458c87af0f5a094c4f7816b113e1bdc1978fbb109a)))) (q (q (ReplayFast.packedGroup 6 0x138c07c921304f60fa404840998402285c6be83a9078e138c1d2853501f2054c1104039800e000433587bf0d622fa4451935707d21f846d88039044a0ab4785834307a60e82038c4a70eb617ac05180351ac649145178c4113ce214c26184cb07bd00c64e58abf15121cdc760803b18b62b0435887bf1bbe2adc11c8eb9286204ac38f8533148e164c3228ff51121002e3ae87bf18ba11cc1a14005800a0274000875d00162acc03e8aab1542008c0528cd520de2ab2011caa100fa2a7c6a382ff2881002e0008005013a1d74005805d00c2020c62d899307f6021c4a3802301da335403880a90f7e0262005c001000a027400585ab0d8600c458a89f315d22b6439a832f078235f47568cbd11060b1c32285330ab62d241dd83f280630004002809d00ce00c4052c00b0952128402380990f52311474480b48133002c25484a1008e1d7473f832500ea15cc05a404786861d7435887bf01320e6425e8d5f011e03bc5c540318eba41bc94686670cd600c46228153084a10e2018c4bd08e61bd41a18201044600c2005c75d094e17ac86981e9188a0f3c83a807513ea09dc8734005800a2aac03e8ab3065200043ae800b15461cd400a8c5b28623ae404386cb0c0a251c4bc892900560de40038aad208e1a8c68d8a5b04f612dc28a8ced0efe1ecc8a2402b955601f454f8e3f275210047c38d910ede328c055400b9566000402385eb153e136c00540058056018402e80b3065200043ae832f014a10040628409080e011c02d80170e6a02a406e86a30162375c381884d0a32021c3658005016e251c4bc8ced06a20aec8a240a580e2129c4ec88a501521f8435880978f7e1f22038d06f13b202a2015c071000200ac194875d002e025c25484a1014a01445f680d5162a2c6c5748ec10e6a0cbc91683bb01f602d462284bd01ea39fa07dce890c62022c1d740f589420d0c254928b016a03e41d08075087a10a206ac4a1095200ac194875d01aa311400a80b582a602d206ac34325160ca43ae84bd1cfe005407c83a513a60e8438c8129056102d6212857e814b0da42f780a5015b1d746228399097a03ea052c0f103a2288c0bd8106812f00040158071002e1d745f68097162a2c6c5748ec10e6a0cbc91683bb04f601fc42986b30d6a0f7c10082230dc235f401883c70c62022c114409780021d740158329012e214c35986b507be080411186e1002a00c607c8031084a10d403a40318b9a13e4069847900620d5a04bc00100ff1bac37887a9040222043158cb70b9901ee3f184c0806b17bc03f8a2f284d005e194875d0d621efc8378017097a11cc254825106864a2c1cc808f006a0e84028843d051101c6000802b008f1d9415c875d0bd6358c86981e90146136c3598c45221650041e785e5012e01d43ba843511321112015c08100560cbc4e58abf158e2b0474188a318b63ab413d867100f200ce24a84e280570ca4015875d0d621efc83780170dda12f423984a904020e6404080ef06522b1c6be8015075210940a8818f04a2288c225847480571d742f590d303d2007c62283b7079e2b1c03a80150869007e6cf906c802f1ac43df80b480030004046802b002d0076458801e802f005c04e8001011a075c065801d011a020407a84cf033e06cc04688b10d9a007e3fb86b71f2a1e7404c8f7101a90076000808d0366032c05280bf003e0074010c0191661007606581b308da02340da801d0cce19ac09f829d087100761fd8c5b11521c7c89d91871d8214ca00bc001004202940198017017e11b402384cf003a067c03880ca80f328cc5a886e880e302340da913b230e3b04025c4e31d7211fc45188a50cde108200ec8610e5a1adc3fb8fd9000e398400e82fd0eea01c40e2832906721ca428792ac808f000401480ca802f11b40658017033e02340da913b230e3b040f740178196023400b801f1d12001a014c0810119005e398808d0102133c003866b011a18c40da87b50f6e3b0400b8c5b040600a2019c001014a008401980bf008e00640cf804b00020294065808d004236bc744862b1b4a21841008211038a1d44056807b048e091423c843905a613940ac81f880970004103808c808f000401080a5006602fc046810f000e3a2404686310fee22c435b87a90096011c7ca80391a9e1adc430825f0e560d541b292ad0eea01e2087c001003d0436134808c80970ca43a8804a8007000c0a4410980061122039c00300e50416001944281ff000c25240f5800609b2079c0031dd503b600188ea81d7000c45d40e980063762073c00324e9037e001933c81bb000c9aa40d780064fc2062c00327cd02ee0018b7c8173000c65f40b3800627ba054c003163102760018178811b000c0b4408380062b5a03ec003156101b60018a8280d7000c57a406180062c4a02ec0031641016e0018ae680ab000c332404d80062a6a01fc003158900ce001846d02d21bdc0198019033e0a34744869b1b5e18ac746866705a614343bf40338196007c00380030a5a11b2014c8a703ce1e3c38f4007800e04fc3ba84110189007e001803e802f1edc44340018006005c5858001005a06fc035811d0003000c00b8b0b00024dcc5678b0d011a2aa2003c0cf027e4a2c15983a1054a0d0c03a8405084a001a000c003002e2c2c5868001003e1cb49368329002a005c5868001160a) (ReplayFast.packedGroup 6 0x160c13d84c4801f020400b40098e8a1abc3fb8096800b000400280090432003c065846d017e071401080cd011a016426787bf0d62023432080230b3e19ac45187e10f3a14343064023827e008c1e9928b09fe0f9c3fe80c68047011c015832108f1003e002800f0046009602e80e90839008e00086c3000a002400780270432008c07680e68047190401c8104801f002400280010d86109c0078b1515ee01744f980e915662a749bf87371ade220444282c9075207640118b1b04f62ecc9518b7b0a662514480894d220d003e0028009004a000401980df00fa0184026873700621cdc62d80b3084e1dbc35887bf001e04fc197823916c23de44f48b4b07d21ba438f86cb0c0a00dc4a58973123e1f84854900111461c2402f897f09ae50640a34033800a0024012842700021b0c3208d0f180e22141d4804900662aac54386db0076199c335802b155900ce320888507520b2460386c31d82008c21386c30065012632088851a1e0b244728f25180e086454490eb153e1cdc01d8ec11692151c92485b50b76211c070834d232223ba012c427154a01ac4eb8aef151e1cdc7608c5b265a50c47bc812b16961ba42718a471256191413088812492045c0e54009800a0024236802500e606ca012c0cd011a032c00080250092016600c8d0e80930ca4046875d0f7e0cbc025804880af3f4422c404b8cd6190414540498f7e1ac402383a925160d3c2cb82010ab21bd2023c13f0056283c208847904a21dd43fe830c804b023432081d48013001400086c300122c5457b805d13e603a4559903f204232f45638ad91ade03ac44282c9075207640118b1b0d462dec1c58bb312b625d44a280250b4208f41af8b4b0342102c04287e70521008e3b78b490a86151c34785b50cce167c01540098002001400480230d86009c01c806104a6020c4c9807d016603b4453832f06be024c670403980021b0c3208d0f180e3c9444288e5059200e45558aa11b2e264c50d86e91692244c2a392490b6a16ec0e4833c8073190444283a90592301c8db8d6f000f00e4003932a80731dbc0078b49027e150c2a38a0f0d1e16ec33380d301c20b3453984050686313a013caa500d6275c5778acb01fe4c047608c5b078201644c983fb0c8a1ba45a4891305e60b1c0e4898a8047094c01180271942026a013c06b01022ae2004c009000a009c07b4037827e485c3cf879d09fe14bc155841307a601da013c32900021d743618037016601f40308c5b007202a43518e8d13b219c419789e9004e21343658d1b0e1616844b98735097500e63b786b10f7e003c09f80390cce00ac21c82cd0a9e4a2a01cc8a305161f8431580490f3d00de1bc8329084e00546878641180e1ea4792888511ca0a2c1d482c90cce00ac0198aad15561a8c4ec827b2862009c52686cb1a361c2c0b989730e6a28042dd40339a1e190444282c911ca3c946038d6f0122001c60386411692151c92494310b760384477402b827e0b3420284130686139a004c00900562aac54f8fb1155900ae015808100c202a406289d8805700fc014c9cb002f001c5604009865200043ae800500122a9403e8aab153e190400a8f2518b6100c0438605128e24a4015400980021efc358876f00120cc4040806100d6003c62d90270806181449480c51b222ccc704815e801300043df86b10ede1d7455c80d720de1bb425e800f08fa088c2dd91e701c24e3c20983e714e20da4085400580020014065846d017e005c0e28009004336d40d94009800a00040658017043211b426780bf0072067c04680cb036a002200bc0170052133c04e81b3011a1514010801b8eba1efc83784730952011a00bc46d021a02fc0da808d0a8a005c0cf800998b63ae403c8ec104f600ca003cec1009500160008005000e002402e8ab315b20f0444286470c8a017456c8b31162a2a7439b83c1110a18ac4f986c321a62ba41978d13025617741028b4907760282004c0050432001c0048001013a006c01b805700c2020c66a80a880af4a3462b805728d601c40488aaa80e309ec35187e313b21cd4380827119363b0424a82f11329015e556948102e22b4a01bc4a70eb617ac0518035248a28bc88594050bc9006e02b87e10ffa228c45286670cd60fa406080cf027e484c061838e801300fc6a38ab50aca2212003c0050432001c5598aab150e2a7c01c8737155a411c351944a800f109c00285ab0002006c58a805d13e62a749bf873700e22ba4760800716361a8c1dd92a3167200dc197914f040a03ec5d984b7017a0022003c05d162a1cdc76089f30d861dbc0038e891d422d2459c85430a8e3eac07e837b09ba199c54284b50bde178a00dc0050432006c06f8061009a1cdc01c80319ae602a200dc001084e00c401c801b17da1ea476080911106220462d83c70c8a3ae4a18822880370004213803100721b0c7608bed0122316c75c94310dd2266403d801b1d123a8452184f50a861ee203dc6e90686154423982ad078e1cb41008a4709c609ec8b28a968037024462d94311d721bbc197800100e216ac00d86990d661ad442680f9015e2414233807b2702341454b40919d822c3c025c49504f6012a00dc0011d82316c1978eb928621ba4048801b055a20a41f48b6113b22a5a048c32f0002215404c86f3095202d41358f0b049e11e415a8d5b09ca)) (q (ReplayFast.packedGroup 5 0x234842800b099d001e00180cb011a001c0668641001e003665e81b2800f000400180050052086408f84ce8007000c0028007001a0094335801100fa020c0358f7f0c5a3c9407180db221a34d44728145124a0322008c66b0dee18c40138cbd1aa2271c22c8aa4801b001c001800d00ba0114559400d800e000c0098001000a040c5338007000602743a286af1cc216740068e890f5213844b5400d8cd6027477481030e8a299c3578e61003610fc24f809e800f000c0068025000a001c0018001002202743a286af10c239840e180ed078622943f08cf4801b001c0018001000a1d14357800900560044559937f15b20f046be8021001900460008005000e000c08f80671ec5001e0018017004a0014001809d002e001c03e82530136020c1fd806b00021d1435788611cc2292c008847902b210e4076862b183222941979021053623a2003c0010e8a1abc36191d310c239845258479002206440ac8c5708720b3431580b90a9e0154440888511ca058c3d482c9000e2a945508a1b003a2ab2003c881110a0b2462b8cbd000e03fa00bc029000900361008b9c8017299c94586af07320ca43a288611cc2002c525843f0eea004424f8017039a12bc40d85068007000c059805d001e008c035862d014e0032011c00300ba003c3358001000a040c02d8be911461f84011804d0e82040c029804d00b6299c3a286af10c2398438b82871f3212d416a80751eee325423e8ff300da17bc0e880f1007a04ca011c3e914ce0314945801794ce1abc1cc874510c20bf41a3802e801f000c00080050e8a1abc0188017043200fc004800e802f01743a286af004605fc01f8861149611e400b40318006001400080290057086408f803e8053000453387450d5e0e6421288611cc2292c23c83dd0021009e0138af713e6015c559400f90c239845038775043e025420b80168007000c0008005023e003a013c6310cd6228c1018f2511ca315c09381e50db5003e00080050006002410c937f00523d8a004c8fb142e3e0a001c001000a1d143578009001e2bdc0748ab3008236744408ac70f520b8400180159fa20362001c003002d003e00083290e8a1abc00a8023001e03dc3208d0f0f520b841458667002f39843ba801102b20b3421c83b30a9e0152007c00f153e43b400b400f9792003a011c7f70f7e14440728f8280130ca400080050e8a1abc533839900122acc0208081158e4a2c0108e890f5211cc25e834301de12bc04783e9105e0342010c7450d5e02d403f400982c600040818a670e8a1abc00a84250012005c05a815309d6171421c83890ba2052a00bcc57001e2a7c55690271666) (q (ReplayFast.packedGroup 4 0x14009922d00d208f471a83630fca21c200ac75b0bd6028c25390d30316142c2cd8108801700240038001000600b40cc885f00c605ac3ae800b00a2003462b81191d1216c43d4838b065e310423991c9015e08046898ac914e62b4435189ad0fa608f40f5835f06c61dcc17681010e6a145a005c0010eba000c03185eb05060f0400f40098006217c031802d02d6002c00a80a900c2013419786a30e6e08e46ae859f00d600248bf4015800e000c031816b001e002c08880070006018c016816b0b56003400880139d1216c41978bc707162ecc48b89c112fa37d485d8a8a801b18c4929400b800e000c031802d02d60004006808301520184351800b106201aa005c32f005a02a4059875d10be05ac2d582b90bde00d425484a1015a019403780f1186a00fc51183430302002a008cc6115a10036003800300c605ac006800f98c20054565400d80021d74001885f000e00b415c85ef006a12a425080ad00de03c461a8a23030204641a1800b9882345a004c363096a03f463d4007823a000a002c7370e6a2a32001c00308da001c335816d000e000c002800100160024006400b8006002c066800708da023400080050e8a0ca400687bf00950036007808c8017000c003808d0c62032c0008005001a02340058009001f0064744400b8196) (ReplayFast.packedGroup 3 0xc0168001011a001c0eb8019110500060008003000a0c9c11687450ffe001c17e800904ea02ea004c0010e8a000c3ff82fd0d5e14fc08c4005800e000c031802d02d6000442f8009000a02cc04180a901e6018403686a31aba212c2cf85a70b4a01ac0cc8065007e3104005805100b61cd41dd800f0c5618bc319800d0022013411c837325f900463ae91c8801b08040068088801f1cd404582f508ee1c1a006c4a10dc614fa005c0a3002a034c0214005800e000c031816b001e0024003800300c600b40b580010b56002c0278015001a315c008832f1d1216c45bd87b10f66))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2263527 : (runProg 6 (evenMask 217) (s2263527,get4 s2263527 0) p2263527).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h28 h44 h48 h56 h58 h59 h61 h64 h90 h91 h105 h107 h112 h120 h122 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2263527 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2838 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z845,Z3945,Z845,Z845⟩,(R u27 Z1547 27),Z2276⟩,⟨⟨(R u7 Z295 7),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4029,Z998,Z998⟩,Z1696,Z2424⟩,⟨⟨(R u27 Z480 27),Z3376,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1846,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z668 70),Z3697,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z1999 71),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2890 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3967,Z878,Z878⟩,Z1584,(R Z2324 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3231,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,(R Z4050 u90 90),Z1035,Z1035⟩,Z1727,(R u57 Z2497 57)⟩,⟨⟨(R (R (R Z553 u28 28) u44 44) u140 140),Z3428,(R (R (R Z553 u28 28) u44 44) u140 140),(R (R (R Z553 u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1198 120),Z4167,(R u120 Z1198 120),(R u120 Z1198 120)⟩,Z1884,Z2641⟩,⟨⟨(R u7 Z703 7),Z3817,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R u57 Z2072 57),Z2749⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2909 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z3987,Z921,Z921⟩,Z1626,(R u48 Z2341 48)⟩,⟨⟨(R u1 Z386 1),(R Z3259 u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1071 6),Z4085,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1775,Z2537⟩,⟨⟨Z596,Z3519,Z596,Z596⟩,(R u121 Z1260 121),(R u6 Z1920 6),Z2667⟩,⟨⟨(R u48 Z749 48),Z3904,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1494,Z2158,(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u121 (R u107 Z3039 107) 121),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u28 28) u148 148),Z4009,(R (R Z976 u28 28) u148 148),(R (R Z976 u28 28) u148 148)⟩,(R u1 Z1649 1),(R Z2378 u112 112)⟩,⟨⟨Z437,Z3318,Z437,Z437⟩,⟨Z1105,Z4107,Z1105,Z1105⟩,(R (R Z1823 u44 44) u164 164),Z2574⟩,⟨⟨(R Z631 u69 69),Z3613,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R (R (R u27 Z1345 27) u28 28) u59 59) u155 155),Z1958,Z2688⟩,⟨⟨(R u1 Z802 1),Z3926,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1529 u90 90),(R u107 (R Z2217 u105 105) 107),Z2806⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2843,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z850,Z3951,Z850,Z850⟩,(R u27 Z1553 27),Z2289⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4034,Z1002,Z1002⟩,Z1704,(R u48 Z2437 48)⟩,⟨⟨(R u107 Z504 107),Z3384,(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1850,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z3706,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),(R u71 Z2004 71),Z2727⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2894 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z896 u90 90),Z3973,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1589,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,(R Z4056 u90 90),Z1043,Z1043⟩,Z1736,(R u57 Z2505 57)⟩,⟨⟨Z562,Z3446,Z562,Z562⟩,(R u120 Z1207 120),Z1892,Z2645⟩,⟨⟨(R u71 Z717 71),Z3823,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2086 u43 43),Z2753⟩⟩,⟨⟨⟨Z163,(R u57 Z2927 57),Z163,Z163⟩,⟨Z937,Z3991,Z937,Z937⟩,Z1631,Z2346⟩,⟨⟨(R u65 Z402 65),Z3291,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1077 6),Z4090,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u107 Z1783 107),Z2551⟩,⟨⟨Z607,Z3525,Z607,Z607⟩,Z1275,(R u6 Z1925 6),Z2676⟩,⟨⟨(R u48 Z758 48),(R Z3908 u90 90),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1500,(R (R Z2166 u105 105) u122 122),Z2785⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3095,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z4013,Z980,Z980⟩,(R u1 Z1656 1),(R u48 Z2384 48)⟩,⟨⟨Z446,Z3323,Z446,Z446⟩,⟨(R u7 Z1120 7),Z4112,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1827,Z2586⟩,⟨⟨(R u6 Z641 6),Z3641,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1418,(R u7 Z1968 7),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z811 1),Z3930,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,(R u107 (R Z2222 u105 105) 107),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3955,Z860,Z860⟩,Z1564,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 Z309 71),Z3204,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1017,Z4039,Z1017,Z1017⟩,Z1715,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z527,Z3390,Z527,Z527⟩,⟨Z1168,Z4155,Z1168,Z1168⟩,Z1866,Z2625⟩,⟨⟨Z686,Z3756,Z686,Z686⟩,Z1459,(R u48 Z2016 48),Z2733⟩⟩,⟨⟨⟨Z88,(R u120 Z2899 120),Z88,Z88⟩,⟨(R u27 Z900 27),Z3977,(R u27 Z900 27),(R u27 Z900 27)⟩,(R (R (R Z1612 u28 28) u64 64) u160 160),(R u48 Z2332 48)⟩,⟨⟨(R u1 Z370 1),Z3245,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),(R Z4061 u90 90),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1744,(R u121 Z2519 121)⟩,⟨⟨Z574,Z3488,Z574,Z574⟩,(R u57 Z1223 57),(R Z1902 u69 69),Z2650⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1485,Z2126,Z2761⟩⟩,⟨⟨⟨Z189,(R u121 Z2938 121),Z189,Z189⟩,⟨(R Z950 u91 91),Z3997,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1635,Z2361⟩,⟨⟨(R Z417 u105 105),Z3297,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1091 70),Z4096,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1795,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z613,Z3548,Z613,Z613⟩,(R (R (R Z1292 u28 28) u58 58) u154 154),(R u70 Z1941 70),(R u120 Z2680 120)⟩,⟨⟨Z777,Z3914,Z777,Z777⟩,Z1509,(R u107 Z2202 107),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3099 u122 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z985,Z4018,Z985,Z985⟩,(R u65 Z1673 65),(R u48 Z2392 48)⟩,⟨⟨Z460,Z3328,Z460,Z460⟩,⟨(R u7 Z1127 7),Z4118,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1833,(R Z2591 u122 122)⟩,⟨⟨(R u6 Z648 6),Z3647,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1422 u90 90) u91 91),(R u7 Z1976 7),Z2703⟩,⟨⟨(R u65 Z826 65),Z3936,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1538,(R u107 Z2257 107),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2886 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z870,Z3961,Z870,Z870⟩,Z1576,Z2306⟩,⟨⟨(R u71 Z313 71),(R Z3208 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1721,Z2488⟩,⟨⟨Z538,Z3417,Z538,Z538⟩,⟨Z1191,Z4160,Z1191,Z1191⟩,(R Z1876 u5 5),Z2633⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,(R u120 Z2043 120),Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z2903 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),Z3981,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1617,Z2336⟩,⟨⟨(R u1 Z379 1),Z3255,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4079,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1752,(R u121 Z2528 121)⟩,⟨⟨Z578,Z3500,Z578,Z578⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1912 6),Z2657⟩,⟨⟨(R u71 Z732 71),Z3898,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1490,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u121 Z3027 121),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4003,Z957,Z957⟩,Z1639,Z2372⟩,⟨⟨Z428,(R u120 Z3305 120),Z428,Z428⟩,⟨(R u70 Z1099 70),Z4101,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1806,Z2568⟩,⟨⟨Z622,Z3602,Z622,Z622⟩,(R u27 Z1333 27),(R u70 Z1949 70),(R u120 Z2684 120)⟩,⟨⟨Z792,Z3918,Z792,Z792⟩,Z1517,(R u107 Z2206 107),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3103,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z4023,Z991,Z991⟩,(R u65 Z1685 65),(R u107 Z2419 107)⟩,⟨⟨(R Z472 u90 90),Z3355,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1139 71),Z4133,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1838,Z2598⟩,⟨⟨(R Z656 u142 142),Z3670,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1428,(R u71 Z1991 71),Z2710⟩,⟨⟨(R u65 Z834 65),Z3940,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1543,Z2264,(R u120 Z2834 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2839 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z846,Z3946,Z846,Z846⟩,Z1549,Z2277⟩,⟨⟨(R u7 Z296 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4030,Z999,Z999⟩,Z1698,(R u107 Z2425 107)⟩,⟨⟨(R u27 Z486 27),Z3378,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u71 Z1150 71),Z4139,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1847,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3699,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2000 71),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2891 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z884,Z3968,Z884,Z884⟩,(R Z1585 u91 91),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,(R Z4051 u90 90),Z1037,Z1037⟩,Z1730,(R u57 Z2499 57)⟩,⟨⟨Z556,Z3441,Z556,Z556⟩,Z1200,Z1886,Z2642⟩,⟨⟨(R u7 Z704 7),Z3818,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R u57 Z2074 57),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z141,(R u120 Z2910 120),Z141,Z141⟩,⟨Z925,Z3988,Z925,Z925⟩,Z1627,(R u48 Z2342 48)⟩,⟨⟨(R Z391 u137 137),(R Z3260 u125 125),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1073 6),Z4087,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u107 Z1777 107),Z2541⟩,⟨⟨Z599,Z3521,Z599,Z599⟩,(R u121 Z1261 121),(R u6 Z1921 6),(R Z2670 u56 56)⟩,⟨⟨Z751,Z3905,Z751,Z751⟩,Z1496,Z2161,(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3052,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u28 28) u148 148),Z4010,(R (R Z977 u28 28) u148 148),(R (R Z977 u28 28) u148 148)⟩,(R u1 Z1650 1),(R Z2379 u112 112)⟩,⟨⟨Z440,Z3319,Z440,Z440⟩,⟨Z1110,Z4108,Z1110,Z1110⟩,(R (R Z1824 u44 44) u164 164),Z2577⟩,⟨⟨Z633,Z3632,Z633,Z633⟩,(R (R (R (R u27 Z1346 27) u28 28) u59 59) u155 155),(R u7 Z1962 7),Z2689⟩,⟨⟨(R u1 Z804 1),Z3927,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1530 u90 90),(R u107 (R Z2218 u105 105) 107),Z2817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2844,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3952,Z854,Z854⟩,Z1558,Z2294⟩,⟨⟨(R u71 Z302 71),Z3198,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4035,Z1003,Z1003⟩,Z1705,(R u48 Z2439 48)⟩,⟨⟨(R u107 Z507 107),Z3385,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1851,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3742,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1455,Z2005,Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2896 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z897 u90 90),Z3974,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1590,Z2329⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,(R Z4057 u90 90),Z1045,Z1045⟩,Z1741,(R u57 Z2506 57)⟩,⟨⟨Z563,Z3469,Z563,Z563⟩,Z1210,Z1895,Z2646⟩,⟨⟨(R u71 Z720 71),Z3824,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2117,Z2758⟩⟩,⟨⟨⟨Z164,(R u57 Z2928 57),Z164,Z164⟩,⟨(R Z945 u91 91),Z3992,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1632,Z2348⟩,⟨⟨(R u65 Z405 65),(R u120 Z3292 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1079 u150 150),Z4091,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1784,Z2554⟩,⟨⟨Z609,Z3545,Z609,Z609⟩,Z1277,(R u70 Z1935 70),Z2677⟩,⟨⟨Z760,Z3911,Z760,Z760⟩,Z1502,(R (R Z2167 u105 105) u122 122),Z2786⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3096,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4014,Z981,Z981⟩,(R u1 Z1658 1),(R u48 Z2385 48)⟩,⟨⟨Z448,Z3325,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4114,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1828,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z642 6),Z3642,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1419,(R u7 Z1971 7),Z2693⟩,⟨⟨(R Z814 u145 145),Z3933,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u27 Z1535 27),(R u107 Z2251 107),Z2821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2849,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3956,Z863,Z863⟩,Z1569,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 Z310 71),(R (R Z3205 u122 122) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1019,Z4041,Z1019,Z1019⟩,Z1716,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z528,Z3412,Z528,Z528⟩,⟨Z1174,Z4156,Z1174,Z1174⟩,Z1869,Z2626⟩,⟨⟨(R u7 Z688 7),Z3757,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,(R u48 Z2022 48),Z2736⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2900 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3978,Z902,Z902⟩,(R (R (R Z1613 u28 28) u64 64) u160 160),(R u48 Z2333 48)⟩,⟨⟨(R u1 Z373 1),Z3246,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1055 u69 69),(R Z4062 u90 90),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1745,(R u121 Z2522 121)⟩,⟨⟨Z575,Z3489,Z575,Z575⟩,(R u57 Z1225 57),(R Z1903 u69 69),Z2651⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1486,Z2135,Z2762⟩⟩,⟨⟨⟨Z190,(R u121 Z2943 121),Z190,Z190⟩,⟨Z951,Z3998,Z951,Z951⟩,Z1636,Z2362⟩,⟨⟨Z421,(R u120 Z3299 120),Z421,Z421⟩,⟨(R u70 Z1093 70),Z4097,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z616,Z3550,Z616,Z616⟩,(R (R (R Z1293 u28 28) u58 58) u154 154),(R u70 Z1944 70),Z2681⟩,⟨⟨(R Z787 u112 112),Z3915,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1510,(R u107 Z2203 107),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3100 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z4019,Z986,Z986⟩,(R u65 Z1676 65),Z2396⟩,⟨⟨(R Z468 u90 90),Z3351,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1834,(R Z2592 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3651,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1423 u90 90) u91 91),(R u7 Z1977 7),Z2704⟩,⟨⟨(R u65 Z828 65),Z3937,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u27 Z1539 27),(R u107 Z2258 107),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2887 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,Z3962,Z871,Z871⟩,(R Z1581 u91 91),Z2311⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3209 u122 122) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1028 u5 5),Z4046,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1722,(R u57 Z2490 57)⟩,⟨⟨(R (R (R Z550 u28 28) u44 44) u140 140),Z3424,(R (R (R Z550 u28 28) u44 44) u140 140),(R (R (R Z550 u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1193 120),Z4161,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1880,Z2636⟩,⟨⟨(R u7 Z697 7),Z3811,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R u120 Z2049 120),Z2745⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z2906 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z909 27),Z3982,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1618,Z2337⟩,⟨⟨(R u1 Z382 1),Z3256,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4081,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1768 u43 43),(R u121 Z2529 121)⟩,⟨⟨Z579,Z3501,Z579,Z579⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1914 6),Z2661⟩,⟨⟨Z735,Z3900,Z735,Z735⟩,Z1491,(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 (R u107 Z3028 107) 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z972 u28 28) u148 148),Z4004,(R (R Z972 u28 28) u148 148),(R (R Z972 u28 28) u148 148)⟩,Z1640,Z2374⟩,⟨⟨Z431,(R u120 Z3308 120),Z431,Z431⟩,⟨(R u70 Z1100 70),Z4102,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2570⟩,⟨⟨Z625,Z3606,Z625,Z625⟩,(R u27 Z1336 27),(R u70 Z1950 70),(R u120 Z2685 120)⟩,⟨⟨(R u1 Z795 1),Z3921,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1522,(R u107 Z2214 107),Z2796⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3104 u122 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z4025,Z992,Z992⟩,(R Z1687 u105 105),(R u107 Z2420 107)⟩,⟨⟨(R Z473 u90 90),Z3372,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1839,Z2607⟩,⟨⟨(R u70 Z661 70),Z3689,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,(R u71 Z1993 71),Z2712⟩,⟨⟨(R u65 Z835 65),Z3941,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1544,Z2265,(R u120 Z2835 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2840 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z847,(R Z3947 u90 90),Z847,Z847⟩,Z1550,Z2278⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4031,Z1000,Z1000⟩,Z1699,(R u107 Z2427 107)⟩,⟨⟨(R Z496 u43 43),Z3380,(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1848,(R Z2617 u179 179)⟩,⟨⟨(R u70 Z673 70),Z3701,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1452 u61 61) u157 157),(R u71 Z2002 71),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2892 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z892 u90 90),Z3969,(R Z892 u90 90),(R Z892 u90 90)⟩,(R Z1586 u91 91),(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z4052 u90 90),Z1039,Z1039⟩,Z1731,(R u57 Z2502 57)⟩,⟨⟨Z560,Z3443,Z560,Z560⟩,(R u120 Z1202 120),Z1889,Z2643⟩,⟨⟨(R u7 Z706 7),Z3820,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R u57 Z2081 57),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z161,(R u120 Z2911 120),Z161,Z161⟩,⟨Z928,Z3989,Z928,Z928⟩,Z1628,(R u48 Z2343 48)⟩,⟨⟨(R u65 Z396 65),(R Z3261 u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1074 6),Z4088,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1778,Z2547⟩,⟨⟨(R Z601 u5 5),Z3522,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1263 u90 90) u91 91),(R u6 Z1923 6),(R u120 Z2674 120)⟩,⟨⟨(R u48 Z752 48),Z3906,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1497,(R (R Z2164 u105 105) u122 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3083,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z4011,Z978,Z978⟩,(R u1 Z1653 1),(R Z2381 u112 112)⟩,⟨⟨Z442,Z3320,Z442,Z442⟩,⟨(R u7 Z1116 7),Z4110,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1825 u44 44) u164 164),Z2579⟩,⟨⟨(R u6 Z635 6),Z3633,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R (R (R u27 Z1347 27) u28 28) u59 59) u155 155),(R u7 Z1965 7),(R u120 Z2690 120)⟩,⟨⟨(R u1 Z806 1),Z3928,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1532 u90 90),(R u107 (R Z2219 u105 105) 107),Z2818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3953,Z856,Z856⟩,Z1562,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z303 71),Z3199,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4036,Z1004,Z1004⟩,Z1707,(R u48 Z2450 48)⟩,⟨⟨(R u107 Z513 107),Z3386,(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1158,Z4152,Z1158,Z1158⟩,Z1852,Z2623⟩,⟨⟨(R u70 Z679 70),Z3746,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,Z2011,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2897 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z898,Z3975,Z898,Z898⟩,(R (R (R Z1609 u28 28) u64 64) u160 160),(R u48 Z2330 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3243,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,(R Z4058 u90 90),Z1048,Z1048⟩,Z1742,Z2511⟩,⟨⟨Z569,Z3470,Z569,Z569⟩,Z1216,(R Z1900 u69 69),Z2647⟩,⟨⟨(R u71 Z721 71),Z3825,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2122,Z2759⟩⟩,⟨⟨⟨Z187,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z187,Z187⟩,⟨(R Z948 u91 91),Z3993,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1633,Z2354⟩,⟨⟨(R u65 Z408 65),Z3294,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),Z4093,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u107 Z1786 107),Z2560⟩,⟨⟨Z610,Z3546,Z610,Z610⟩,Z1286,(R u70 Z1938 70),(R u120 Z2678 120)⟩,⟨⟨Z768,Z3912,Z768,Z768⟩,Z1505,(R (R Z2168 u105 105) u122 122),Z2787⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3097,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z4015,Z982,Z982⟩,(R Z1661 u161 161),(R u48 Z2386 48)⟩,⟨⟨Z451,Z3326,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4116,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1830,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z644 6),Z3644,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1420,(R u7 Z1973 7),Z2697⟩,⟨⟨(R u65 Z821 65),Z3934,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1536,(R u107 Z2252 107),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2850,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3957,Z866,Z866⟩,Z1570,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 Z311 71),(R (R Z3206 u122 122) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1022,Z4042,Z1022,Z1022⟩,Z1718,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z529,Z3413,Z529,Z529⟩,⟨(R Z1186 u56 56),Z4157,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1874 u5 5),Z2629⟩,⟨⟨(R u7 Z691 7),Z3773,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R Z2034 u56 56),Z2738⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z2901 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z3979,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1614,Z2334⟩,⟨⟨(R u1 Z376 1),Z3247,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4077,Z1057,Z1057⟩,Z1746,(R u121 Z2523 121)⟩,⟨⟨Z576,Z3491,Z576,Z576⟩,(R u57 Z1226 57),Z1905,Z2655⟩,⟨⟨(R u71 Z729 71),Z3896,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1487,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2770⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4001,Z952,Z952⟩,Z1637,Z2363⟩,⟨⟨Z424,(R u120 Z3301 120),Z424,Z424⟩,⟨(R u70 Z1095 70),Z4099,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1800,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z618,Z3598,Z618,Z618⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1946 70),Z2682⟩,⟨⟨(R Z789 u112 112),Z3916,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1511,(R u107 Z2204 107),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3101 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z4020,Z988,Z988⟩,(R u65 Z1679 65),Z2398⟩,⟨⟨Z469,Z3352,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1836,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3661,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1424 u90 90) u91 91),(R u7 Z1978 7),Z2706⟩,⟨⟨(R u65 Z830 65),Z3938,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u27 Z1540 27),(R u107 Z2259 107),(R Z2831 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2888 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3965,Z872,Z872⟩,(R Z1582 u91 91),Z2317⟩,⟨⟨Z315,(R Z3210 u122 122),Z315,Z315⟩,⟨Z1032,Z4047,Z1032,Z1032⟩,Z1724,(R u57 Z2493 57)⟩,⟨⟨(R (R (R Z551 u28 28) u44 44) u140 140),Z3425,(R (R (R Z551 u28 28) u44 44) u140 140),(R (R (R Z551 u28 28) u44 44) u140 140)⟩,⟨Z1194,Z4165,Z1194,Z1194⟩,Z1881,Z2638⟩,⟨⟨(R u7 Z700 7),Z3813,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,(R Z2059 u112 112),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u120 Z2907 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u27 Z913 27),(R Z3983 u90 90),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1620,Z2339⟩,⟨⟨(R u1 Z383 1),Z3257,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4083,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1772 u43 43),(R u121 Z2531 121)⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,(R u57 Z1234 57),(R u6 Z1915 6),Z2662⟩,⟨⟨Z739,Z3901,Z739,Z739⟩,Z1492,Z2154,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z3036 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z973 u28 28) u148 148),Z4005,(R (R Z973 u28 28) u148 148),(R (R Z973 u28 28) u148 148)⟩,(R u1 Z1644 1),(R Z2376 u112 112)⟩,⟨⟨Z433,(R Z3313 u112 112),Z433,Z433⟩,⟨(R u70 Z1102 70),Z4104,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1820 u44 44) u164 164),Z2571⟩,⟨⟨(R Z627 u69 69),Z3608,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1339 27),(R u70 Z1951 70),(R u120 Z2686 120)⟩,⟨⟨(R u1 Z798 1),Z3922,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1523,(R u107 Z2215 107),Z2797⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3158,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z995,Z4026,Z995,Z995⟩,Z1693,(R u107 Z2421 107)⟩,⟨⟨Z474,Z3373,Z474,Z474⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1842,Z2610⟩,⟨⟨(R u70 Z664 70),Z3690,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1440,(R u71 Z1994 71),Z2713⟩,⟨⟨(R u65 Z837 65),Z3942,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1545 27),Z2269,(R u120 Z2836 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2841 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z849,(R Z3948 u90 90),Z849,Z849⟩,(R u27 Z1552 27),Z2283⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,(R Z4032 u90 90),Z1001,Z1001⟩,Z1701,(R Z2432 u112 112)⟩,⟨⟨Z501,Z3382,Z501,Z501⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1849,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z3703,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1453 u61 61) u157 157),(R u71 Z2003 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2893 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z895 u90 90),Z3970,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1587,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,(R Z4054 u90 90),Z1041,Z1041⟩,Z1733,(R u57 Z2503 57)⟩,⟨⟨Z561,Z3445,Z561,Z561⟩,(R u120 Z1204 120),Z1890,Z2644⟩,⟨⟨(R u71 Z714 71),Z3821,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),(R u57 Z2083 57),(R Z2752 u125 125)⟩⟩,⟨⟨⟨Z162,(R u57 Z2926 57),Z162,Z162⟩,⟨Z931,Z3990,Z931,Z931⟩,Z1629,(R u48 Z2345 48)⟩,⟨⟨(R u65 Z399 65),(R Z3263 u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1076 6),Z4089,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u107 Z1780 107),Z2548⟩,⟨⟨(R Z602 u5 5),Z3524,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1274,(R u6 Z1924 6),Z2675⟩,⟨⟨(R u48 Z755 48),(R Z3907 u90 90),(R u48 Z755 48),(R u48 Z755 48)⟩,Z1499,(R Z2165 u105 105),Z2784⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3086,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z4012,Z979,Z979⟩,(R u1 Z1655 1),Z2382⟩,⟨⟨Z443,Z3321,Z443,Z443⟩,⟨(R u7 Z1118 7),Z4111,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1826,Z2583⟩,⟨⟨(R u6 Z638 6),Z3635,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u7 Z1967 7),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z808 1),Z3929,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1533 u90 90),(R u107 (R Z2220 u105 105) 107),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2846,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3954,Z858,Z858⟩,Z1563,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 Z308 71),Z3200,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1013,Z4037,Z1013,Z1013⟩,Z1710,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R Z521 u91 91),Z3388,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,Z1860,Z2624⟩,⟨⟨Z682,Z3754,Z682,Z682⟩,Z1457,(R u48 Z2013 48),Z2732⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2898 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z899,Z3976,Z899,Z899⟩,(R (R (R Z1610 u28 28) u64 64) u160 160),(R u48 Z2331 48)⟩,⟨⟨Z368,Z3244,Z368,Z368⟩,⟨(R Z1051 u69 69),(R Z4060 u90 90),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1743,(R u121 Z2516 121)⟩,⟨⟨Z572,Z3472,Z572,Z572⟩,(R u57 (R u27 Z1220 27) 57),(R Z1901 u69 69),Z2649⟩,⟨⟨(R u71 Z723 71),Z3854,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1484,Z2124,Z2760⟩⟩,⟨⟨⟨Z188,(R u121 Z2936 121),Z188,Z188⟩,⟨(R Z949 u91 91),Z3994,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1634,Z2360⟩,⟨⟨(R u65 Z411 65),(R u120 Z3295 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1089 70),Z4095,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u107 Z1789 107),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z612,Z3547,Z612,Z612⟩,(R (R (R Z1291 u28 28) u58 58) u154 154),(R u70 Z1940 70),(R u120 Z2679 120)⟩,⟨⟨Z771,Z3913,Z771,Z771⟩,Z1506,(R u107 Z2201 107),Z2788⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3098,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,(R Z4016 u90 90),Z984,Z984⟩,(R u65 Z1670 65),(R u48 Z2390 48)⟩,⟨⟨Z454,Z3327,Z454,Z454⟩,⟨(R u7 Z1126 7),Z4117,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1832,Z2590⟩,⟨⟨(R u6 Z647 6),Z3645,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1421,(R u7 Z1974 7),Z2700⟩,⟨⟨(R u65 Z824 65),Z3935,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1537,(R u107 Z2253 107),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2858,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3958,Z868,Z868⟩,Z1575,Z2304⟩,⟨⟨(R u71 Z312 71),(R (R Z3207 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1025 u5 5),Z4043,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1720,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z532,Z3415,Z532,Z532⟩,⟨(R Z1187 u56 56),Z4159,(R Z1187 u56 56),(R Z1187 u56 56)⟩,(R Z1875 u5 5),Z2632⟩,⟨⟨(R u7 Z694 7),Z3793,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,(R u120 Z2040 120),Z2739⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z2902 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3980,Z905,Z905⟩,Z1615,Z2335⟩,⟨⟨(R u1 Z377 1),Z3254,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4078,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1749,(R u121 Z2525 121)⟩,⟨⟨Z577,Z3495,Z577,Z577⟩,(R u57 (R u27 Z1229 27) 57),(R u6 Z1909 6),Z2656⟩,⟨⟨(R u71 Z730 71),Z3897,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1488,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2771⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3026 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z4002,Z954,Z954⟩,Z1638,Z2365⟩,⟨⟨Z425,Z3303,Z425,Z425⟩,⟨(R u70 Z1097 70),Z4100,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1803,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z619,Z3599,Z619,Z619⟩,(R (R (R Z1295 u28 28) u58 58) u154 154),(R u70 Z1947 70),Z2683⟩,⟨⟨(R Z790 u112 112),Z3917,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1516,(R u107 Z2205 107),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3102 u122 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z989,Z4021,Z989,Z989⟩,(R u65 Z1682 65),(R Z2408 u43 43)⟩,⟨⟨(R Z471 u90 90),Z3353,(R Z471 u90 90),(R Z471 u90 90)⟩,⟨(R Z1132 u151 151),Z4122,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1837,Z2594⟩,⟨⟨(R u6 Z653 6),Z3663,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1425 u90 90) u91 91),(R u71 Z1988 71),Z2707⟩,⟨⟨(R u65 Z832 65),Z3939,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1541 27),Z2263,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u120 Z2889 120),Z35,Z35⟩,⟨Z875,Z3966,Z875,Z875⟩,(R Z1583 u91 91),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3211,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,(R Z4049 u90 90),Z1034,Z1034⟩,Z1725,(R u57 Z2496 57)⟩,⟨⟨(R (R (R Z552 u28 28) u44 44) u140 140),Z3427,(R (R (R Z552 u28 28) u44 44) u140 140),(R (R (R Z552 u28 28) u44 44) u140 140)⟩,⟨(R u120 Z1196 120),Z4166,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1883,Z2639⟩,⟨⟨(R u7 Z701 7),Z3816,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R u57 Z2070 57),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2908 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z916 27),(R Z3984 u90 90),(R u27 Z916 27),(R u27 Z916 27)⟩,Z1624,(R u48 Z2340 48)⟩,⟨⟨(R u1 Z385 1),(R Z3258 u125 125),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1069 6),Z4084,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1774 107),(R u121 Z2532 121)⟩,⟨⟨Z590,Z3517,Z590,Z590⟩,(R u57 Z1235 57),(R u6 Z1918 6),Z2663⟩,⟨⟨(R u48 Z746 48),Z3902,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1493,Z2156,(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 (R u107 Z3037 107) 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u28 28) u148 148),Z4006,(R (R Z975 u28 28) u148 148),(R (R Z975 u28 28) u148 148)⟩,(R u1 Z1647 1),(R Z2377 u112 112)⟩,⟨⟨Z434,Z3317,Z434,Z434⟩,⟨(R u70 Z1103 70),Z4106,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1821 u44 44) u164 164),Z2573⟩,⟨⟨(R Z628 u69 69),Z3611,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R (R u27 Z1344 27) u28 28) u59 59) u155 155),Z1952,Z2687⟩,⟨⟨(R u1 Z800 1),Z3925,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1528 u90 90),(R u107 Z2216 107),Z2804⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3178,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z997,Z4027,Z997,Z997⟩,Z1695,Z2422⟩,⟨⟨(R u27 Z477 27),Z3375,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1843,Z2613⟩,⟨⟨(R u70 Z667 70),Z3696,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1449 u157 157),(R u71 Z1997 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z840,Z3944,Z840,Z840⟩,(R u27 Z1546 27),(R Z2275 u112 112),(R u120 Z2837 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2263527 ok2263527)
