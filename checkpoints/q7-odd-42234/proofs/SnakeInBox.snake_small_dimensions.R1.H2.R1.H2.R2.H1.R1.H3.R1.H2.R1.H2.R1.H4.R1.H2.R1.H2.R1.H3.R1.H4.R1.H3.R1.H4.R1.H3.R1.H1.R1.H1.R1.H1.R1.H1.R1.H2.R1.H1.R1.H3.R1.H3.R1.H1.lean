import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1728691) (lf 286739) (lf 286739)) (node (lf 128104447402149) (lf 3506559) (lf 128104447402149) (lf 128104447402149)) (lf 69823216672815) (lf 1794139)) (node (node (lf 99516071190675) (lf 1148553160883421374) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (lf 46734143692867) (lf 139652943691934)) (node (node (lf 102815008792731) (lf 3195179) (lf 102815008792731) (lf 102815008792731)) (lf 103915996995733) (lf 12175256455500821782594) (lf 1117024664621220008)) (node (node (lf 11476967587) (lf 3359067) (lf 11476967587) (lf 11476967587)) (lf 12416524441) (lf 62127843434569) (lf 9298226494919463764140))) (node (node (node (lf 368669) (lf 136905775456441) (lf 368669) (lf 368669)) (node (lf 32438747504683) (lf 100066832859176) (lf 32438747504683) (lf 32438747504683)) (lf 140200551866551) (lf 121510733439179)) (node (node (lf 2080579607) (lf 3227907) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688745) (lf 128657491050586) (lf 62125695688745) (lf 62125695688745)) (lf 117111747322053) (lf 1053967672365564066)) (node (node (lf 4093911069) (lf 3424567) (lf 4093911069) (lf 4093911069)) (lf 11437260579666835947558) (lf 1053962173263995074) (lf 131407411962059)) (node (node (lf 55528894341157) (lf 3539301) (lf 55528894341157) (lf 55528894341157)) (lf 105016045559987) (lf 5704933395) (lf 8523735087))) (node (node (node (lf 1204243) (lf 1711436585126035516) (lf 1204243) (lf 1204243)) (node (lf 1053944579064430763) (lf 119858847760436) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12685090977) (lf 68725718605901)) (node (node (lf 10330320810210796666888) (lf 3293453) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3691421747) (lf 131957099724906) (lf 3691421747) (lf 3691421747)) (lf 581699) (lf 125909316706469)) (node (node (lf 1302559) (lf 3350935) (lf 1302559) (lf 1302559)) (lf 9076626847213796245654) (lf 14027432133) (lf 59930565189677)) (node (node (lf 1026919682631049378) (lf 3375473) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 33539064504365) (lf 51132995510293) (lf 1657386792661942320))) (node (node (node (lf 12013756563) (lf 1720444884026638398) (lf 12013756563) (lf 12013756563)) (node (lf 12684992683) (lf 136351656640566) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 1135028616763637916)) (node (node (lf 119307280490633) (lf 3490073) (lf 119307280490633) (lf 119307280490633)) (lf 12550824099) (lf 128107132035271) (lf 196819963920422)) (node (node (lf 14966579351) (lf 3457359) (lf 14966579351) (lf 14966579351)) (lf 12416639157) (lf 7449731143) (lf 139104127639781)) (node (node (lf 100066833784994) (lf 3473785) (lf 100066833784994) (lf 100066833784994)) (lf 139100906021037) (lf 6376022039) (lf 132506789224625)))) (node (node (node (node (lf 1597587) (lf 17114783927) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 102264782405656) (lf 128105521160359) (lf 128105521160359)) (lf 11732696719070564040734) (lf 51133398278171)) (node (node (lf 117110136283283) (lf 141304358969585) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 138551887888456) (lf 11879702699) (lf 11879702699)) (lf 46734412161093) (lf 6778806339)) (node (node (lf 120409073885339) (lf 3178801) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 120410416455883) (lf 59930565173291)) (node (node (lf 12013854883) (lf 3277149) (lf 12013854883) (lf 12013854883)) (lf 9150418326558640242840) (lf 114912858317001) (lf 69826572574827))) (node (node (node (lf 1417373) (lf 141303956054201) (lf 1417373) (lf 1417373)) (node (lf 96218878664867) (lf 119858042454056) (lf 96218878664867) (lf 96218878664867)) (lf 140200551833759) (lf 122610245066907)) (node (node (lf 10256632915856673923090) (lf 3416479) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 97318524526761) (lf 139652607492186) (lf 97318524526761) (lf 97318524526761)) (lf 954875284611965122) (lf 55531981545509)) (node (node (lf 6241624093) (lf 3211577) (lf 6241624093) (lf 6241624093)) (lf 11437260579116744491030) (lf 6241755211) (lf 1071986469458690250)) (node (node (lf 99517145063587) (lf 3457383) (lf 99517145063587) (lf 99517145063587)) (lf 103916399648923) (lf 6107586627) (lf 140203907735759))) (node (node (node (lf 5570207763) (lf 141304224522429) (lf 5570207763) (lf 5570207763)) (node (lf 3288703019) (lf 131953475846196) (lf 3288703019) (lf 3288703019)) (lf 17248526497) (lf 12839352759550854397980)) (node (node (lf 10330428900450345582600) (lf 3244303) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 3959873587) (lf 136355548954736) (lf 3959873587) (lf 3959873587)) (lf 13826064583) (lf 130307497435301)) (node (node (lf 6375596059) (lf 3227973) (lf 6375596059) (lf 6375596059)) (lf 31339772813353) (lf 15906480325) (lf 62129722662989)) (node (node (lf 2751782947) (lf 3482023) (lf 2751782947) (lf 2751782947)) (lf 68723570860061) (lf 1531274456545656852) (lf 132507192107185))) (node (node (node (lf 29138736029715) (lf 141304358953151) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906250925) (lf 116560715481146) (lf 15906250925) (lf 15906250925)) (lf 6644359235) (lf 8523604059)) (node (node (lf 6789122479188201341064) (lf 3277083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 33538661834789) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 10805829789) (lf 3375445) (lf 10805829789) (lf 10805829789)) (lf 12416639145) (lf 14027448519) (lf 139104127639725)) (node (node (lf 26940786663461) (lf 3375485) (lf 26940786663461) (lf 26940786663461)) (lf 16980091061) (lf 188022797254678) (lf 9445818464107209818288)))) (node (node (node (node (lf 40134926082057) (lf 25233924152) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104984289417) (lf 1245208) (lf 128104984289417) (lf 128104984289417)) (lf 17114325179) (lf 12765570287955625001034)) (node (node (lf 117110136348821) (lf 17249050873) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 125358553464916) (lf 11745452199) (lf 11745452199)) (lf 11953868503918762827842) (lf 811043)) (node (node (lf 120409073868947) (lf 3375413) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 129207314784459) (lf 13355938164705535279146)) (node (node (lf 8338730055520019054755) (lf 3318163) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638710399003) (lf 114912791199944) (lf 69826572574799))) (node (node (node (lf 385055) (lf 1153058410315055288) (lf 385055) (lf 385055)) (node (lf 129204227498147) (lf 131952670539816) (lf 129204227498147) (lf 129204227498147)) (lf 12819341473) (lf 999920078253867162)) (node (node (lf 100615985488019) (lf 3547567) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 2031736) (lf 132503030849705) (lf 132503030849705)) (lf 1026937276964864197) (lf 1603336999258325028)) (node (node (lf 14832345243) (lf 3522875) (lf 14832345243) (lf 14832345243)) (lf 135802102669463) (lf 7315529805) (lf 1071985919098699946)) (node (node (lf 125906229436579) (lf 3391851) (lf 125906229436579) (lf 125906229436579)) (lf 105015911211163) (lf 14295916691) (lf 1144046262788374734))) (node (node (node (lf 5570256915) (lf 140754468700348) (lf 5570256915) (lf 5570256915)) (node (lf 3288703013) (lf 102266795671606) (lf 3288703013) (lf 3288703013)) (lf 855787295642878112) (lf 121510733455517)) (node (node (lf 101715631349911) (lf 3178773) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 139654620758136) (lf 3959840787) (lf 3959840787)) (lf 44535120437257) (lf 1062975421309026468)) (node (node (lf 10805829787) (lf 3424585) (lf 10805829787) (lf 10805829787)) (lf 66524279136297) (lf 5436465227) (lf 68726792429645)) (node (node (lf 3691307043) (lf 3473779) (lf 3691307043) (lf 3691307043)) (lf 11658900734477227884572) (lf 119311307415701) (lf 132507191877809))) (node (node (node (lf 29139004497941) (lf 140204310388959) (lf 29139004497941) (lf 29139004497941)) (node (lf 8707709976289488486564) (lf 128655343566906) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14161584323) (lf 8523604047)) (node (node (lf 7969822190145161576584) (lf 3309861) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 8560262142083443769540) (lf 136905372803273)) (node (node (lf 1335331) (lf 3490133) (lf 1335331) (lf 1335331)) (lf 136901614297257) (lf 14966972619) (lf 139104396091597)) (node (node (lf 26940786647049) (lf 3473789) (lf 26940786647049) (lf 26940786647049)) (lf 139100905971869) (lf 136903762026697) (lf 811059)))) (node (node (node (node (lf 110512261243017) (lf 141303956300009) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118005452542083208) (lf 136349643374616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 17114325167) (lf 12765570287405265141786)) (node (node (lf 1237015) (lf 3162371) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 125907571876035) (lf 15369789635)) (node (node (lf 1286173) (lf 3506485) (lf 1286173) (lf 1286173)) (lf 34638307680295) (lf 129207314768067) (lf 131407546245291)) (node (node (lf 55528894275619) (lf 3391845) (lf 55528894275619) (lf 55528894275619)) (lf 11584834534455804051482) (lf 1728595) (lf 7449960495))) (node (node (node (lf 1433759) (lf 68726792364093) (lf 1433759) (lf 1433759)) (node (lf 129205167055019) (lf 100067638165556) (lf 129205167055019) (lf 129205167055019)) (lf 12819243169) (lf 1810525)) (node (node (lf 100066162565266) (lf 3178765) (lf 100066162565266) (lf 100066162565266)) (node (lf 16174686381) (lf 131956697071716) (lf 16174686381) (lf 16174686381)) (lf 4899528771) (lf 128108474425541)) (node (node (lf 12684861589) (lf 3277117) (lf 12684861589) (lf 12684861589)) (lf 135801968320663) (lf 14027432139) (lf 62129722712141)) (node (node (lf 125906229502117) (lf 3244397) (lf 125906229502117) (lf 125906229502117)) (lf 855787295844155546) (lf 1744981) (lf 1144045712696787118))) (node (node (node (lf 14161191059) (lf 69826438225983) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 1490998) (lf 7315234853) (lf 7315234853)) (lf 1153025970560958624) (lf 139103053717661)) (node (node (lf 88520954912905) (lf 3211543) (lf 88520954912905) (lf 88520954912905)) (lf 12148170899) (lf 1477224663142137864) (lf 6644359207)) (node (node (lf 10671579287) (lf 3195211) (lf 10671579287) (lf 10671579287)) (lf 66524279119897) (lf 5302214727) (lf 132507057873125)) (node (node (lf 100616656707747) (lf 3375481) (lf 100616656707747) (lf 100616656707747)) (lf 16980091067) (lf 972894631594852500) (lf 141303419347121))) (node (node (node (lf 10182836931263069331474) (lf 1153061708850118878) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 50031738707987) (lf 3424553) (lf 50031738707987) (lf 50031738707987)) (lf 11363464594523139899412) (lf 8560262142083443769480) (lf 1117024664621449416)) (node (node (lf 2886000675) (lf 3424599) (lf 2886000675) (lf 2886000675)) (lf 16711622837) (lf 16040845519) (lf 9298240007368016167116)) (node (node (lf 10920724719606218129416) (lf 3383707) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 34638576148511) (lf 136354006204616) (lf 2023635))))) (node (node (node (node (node (lf 548883) (lf 135255098540210) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 92369177608216) (lf 101716705222823) (lf 101716705222823)) (lf 69823216672799) (lf 52233044189259)) (node (node (lf 117108257235091) (lf 141304359002361) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 128656283091016) (lf 4228243495) (lf 4228243495)) (lf 55530236715075) (lf 1859683)) (node (node (lf 120407194837147) (lf 3244331) (lf 120407194837147) (lf 120407194837147)) (lf 99517816152213) (lf 12175328513094859710530) (lf 1925227)) (node (node (lf 12013838499) (lf 3391835) (lf 12013838499) (lf 12013838499)) (lf 16711622825) (lf 62127843418185) (lf 9298240007367613317292))) (node (node (node (lf 630813) (lf 136905775325369) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (lf 140200551866543) (lf 121510733439131)) (node (node (lf 3691192343) (lf 3260675) (lf 3691192343) (lf 3691192343)) (node (lf 62125695672361) (lf 131956025983066) (lf 62125695672361) (lf 62125695672361)) (lf 125907840344261) (lf 1876069)) (node (node (lf 6241394717) (lf 3473719) (lf 6241394717) (lf 6241394717)) (lf 11437260579666835947542) (lf 1679437) (lf 131407411962027)) (node (node (lf 10773132750418941878306) (lf 3359079) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 105016045559979) (lf 745555) (lf 140203907735787))) (node (node (node (lf 1543675923) (lf 1711436585126035516) (lf 1543675923) (lf 1543675923)) (node (lf 1053944578930204834) (lf 1474612) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 17248526521) (lf 68725718605853)) (node (node (lf 10330428900450345598996) (lf 3326221) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959857203) (lf 136355146301546) (lf 3959857203) (lf 3959857203)) (lf 647239) (lf 130307766132933)) (node (node (lf 2214846491) (lf 3547567) (lf 2214846491) (lf 2214846491)) (lf 9076653869361651826838) (lf 14832771277) (lf 68726792478797)) (node (node (lf 1026919682631073957) (lf 3408241) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 33539064504349) (lf 1531274456545771588) (lf 1657386792527724592))) (node (node (node (lf 14161240211) (lf 1720444884026638398) (lf 14161240211) (lf 14161240211)) (node (lf 15906218155) (lf 138550679928886) (lf 15906218155) (lf 15906218155)) (lf 5570601027) (lf 1135028616360984732)) (node (node (lf 119309428007061) (lf 3162395) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 128107668906183) (lf 1612349146315407398)) (node (node (lf 14966841503) (lf 3178833) (lf 14966841503) (lf 14966841503)) (lf 101717107974313) (lf 7449862223) (lf 130307900350669)) (node (node (lf 100067236446375) (lf 3506553) (lf 100067236446375) (lf 100067236446375)) (lf 139100906021021) (lf 5570617367) (lf 9445818464107210014928)))) (node (node (node (node (lf 1597603) (lf 139654621749430) (lf 1597603) (lf 1597603)) (node (lf 128104984289445) (lf 109961363914776) (lf 128104984289445) (lf 128104984289445)) (lf 12819325111) (lf 51133398212635)) (node (node (lf 99516339658901) (lf 17249067257) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879702695) (lf 139651399532616) (lf 11879702695) (lf 11879702695)) (lf 55530505183301) (lf 6778806307)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 129206509478091) (lf 61030076801067)) (node (node (lf 15235080355) (lf 3342685) (lf 15235080355) (lf 15235080355)) (lf 1531963) (lf 132505178595533) (lf 8523751535))) (node (node (node (lf 1679517) (lf 136904835801273) (lf 1679517) (lf 1679517)) (node (lf 102816082665643) (lf 1376296) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 122610245001371)) (node (node (lf 87421443301523) (lf 3449251) (lf 87421443301523) (lf 87421443301523)) (node (lf 11879702701) (lf 1867876) (lf 11879702701) (lf 11879702701)) (lf 1026932878649893058) (lf 59930162274341)) (node (node (lf 10805813403) (lf 3359035) (lf 10805813403) (lf 10805813403)) (lf 105015777091735) (lf 7315497035) (lf 1071986469458690218)) (node (node (lf 125905424130211) (lf 3506535) (lf 125905424130211) (lf 125905424130211)) (lf 103916399583387) (lf 6107586579) (lf 140203907735727))) (node (node (node (lf 1812127763) (lf 139104127525053) (lf 1812127763) (lf 1812127763)) (node (lf 3020251173) (lf 136351522422836) (lf 3020251173) (lf 3020251173)) (lf 17248493745) (lf 12839492372788972978204)) (node (node (lf 88520954929301) (lf 3260687) (lf 88520954929301) (lf 88520954929301)) (node (lf 3691405347) (lf 138554572243056) (lf 3691405347) (lf 3691405347)) (lf 13826056386) (lf 1062977070778040516)) (node (node (lf 4228112407) (lf 3342661) (lf 4228112407) (lf 4228112407)) (lf 31339772813337) (lf 15906611405) (lf 62129722662957)) (node (node (lf 3154452519) (lf 3359091) (lf 3154452519) (lf 3154452519)) (lf 68723570810925) (lf 121510330785941) (lf 141303419363561))) (node (node (node (lf 46730922074131) (lf 141304358887647) (lf 46730922074131) (lf 46730922074131)) (node (lf 12684992677) (lf 119859250413626) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 6376087583)) (node (node (lf 7969714099905612644488) (lf 3211553) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834773) (lf 119310502109321) (lf 136904835899593)) (node (node (lf 10805829785) (lf 3391829) (lf 10805829785) (lf 10805829785)) (lf 12416639129) (lf 14966989007) (lf 139104396091621)) (node (node (lf 31338833174565) (lf 3391869) (lf 31338833174565) (lf 31338833174565)) (lf 16980091053) (lf 188021991850006) (lf 9445818464106941382832)))) (node (node (node (node (lf 145138219417609) (lf 25233924152) (lf 145138219417609) (lf 145138219417609)) (node (lf 6789194545579406164104) (lf 125354526933016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 12819292335) (lf 12765570287955625000986)) (node (node (lf 810733705035423890) (lf 17249050865) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226795) (lf 128657088397396) (lf 12819226795) (lf 12819226795)) (lf 11953940561512800755778) (lf 7181459523)) (node (node (lf 837756402579759250) (lf 3391797) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 120410416439491) (lf 13355929156955920744490)) (node (node (lf 1351717) (lf 3342687) (lf 1351717) (lf 1351717)) (lf 33539064487979) (lf 131955422773452) (lf 69826572574767))) (node (node (node (lf 647199) (lf 1121531562716496056) (lf 647199) (lf 647199)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (lf 17248542909) (lf 999920078253801626)) (node (node (lf 86871620378770) (lf 3383707) (lf 86871620378770) (lf 86871620378770)) (node (lf 16174686383) (lf 2064508) (lf 16174686383) (lf 16174686383)) (lf 1630279) (lf 13134568224772871192612)) (node (node (lf 10805813397) (lf 3178813) (lf 10805813397) (lf 10805813397)) (lf 105015642742935) (lf 6241755205) (lf 1941613)) (node (node (lf 99517413531813) (lf 3441003) (lf 99517413531813) (lf 99517413531813)) (lf 102816351084699) (lf 14698569923) (lf 1144046262788374702))) (node (node (node (lf 10134659219) (lf 139104060407996) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 109963377180726) (lf 4094042157) (lf 4094042157)) (lf 1153025970829459632) (lf 139103053766861)) (node (node (lf 119307817394327) (lf 3195157) (lf 119307817394327) (lf 119307817394327)) (node (lf 12282405043) (lf 139654889193596) (lf 12282405043) (lf 12282405043)) (lf 1477224663142154308) (lf 1062977070777794724)) (node (node (lf 10805829783) (lf 3457353) (lf 10805829783) (lf 10805829783)) (lf 66524279136281) (lf 5436465223) (lf 68726792429613)) (node (node (lf 3691372583) (lf 3506547) (lf 3691372583) (lf 3691372583)) (lf 12685107381) (lf 121510330671253) (lf 141303419347177))) (node (node (node (lf 46731190542357) (lf 140204310388927) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 131953878499386) (lf 1433647) (lf 1433647)) (lf 15235326147) (lf 8523603999)) (node (node (lf 7969822190145161560200) (lf 3227943) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782372) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 2617548835) (lf 3539285) (lf 2617548835) (lf 2617548835)) (lf 136901614297241) (lf 16040714443) (lf 139104396091565)) (node (node (lf 10920724719606218145828) (lf 3506557) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9298010295745849426076) (lf 119311307448473) (lf 679987)))) (node (node (node (node (lf 11275534473) (lf 141303956299993) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034123400) (lf 138548666662936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 17114325151) (lf 122610379350227)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 15369789603)) (node (node (lf 1946378261) (lf 3522869) (lf 1946378261) (lf 1946378261)) (lf 34638307680279) (lf 981897982156300482) (lf 130307900334283)) (node (node (lf 29140078370853) (lf 3424613) (lf 29140078370853) (lf 29140078370853)) (lf 11584834534455803985946) (lf 696403) (lf 69826438324303))) (node (node (node (lf 1695903) (lf 208915598770268) (lf 1695903) (lf 1695903)) (node (lf 129205167022243) (lf 102266661453876) (lf 129205167022243) (lf 129205167022243)) (lf 17248542897) (lf 51133398294605)) (node (node (lf 1253401) (lf 3195149) (lf 1253401) (lf 1253401)) (node (lf 16174686377) (lf 136354743648356) (lf 16174686377) (lf 16174686377)) (lf 5302198343) (lf 128108474425509)) (node (node (lf 14832345237) (lf 3162431) (lf 14832345237) (lf 14832345237)) (lf 7010591510958326464662) (lf 13758980293) (lf 62129722712109)) (node (node (lf 810742502202319010) (lf 3309933) (lf 810742502202319010) (lf 810742502202319010)) (lf 846779546229620890) (lf 51132995625029) (lf 1974385))) (node (node (node (lf 10403111059) (lf 210015244632158) (lf 10403111059) (lf 10403111059)) (node (lf 7315365933) (lf 125356540198966) (lf 7315365933) (lf 7315365933)) (lf 1153024871049330848) (lf 1135028616763703500)) (node (node (lf 101715631349909) (lf 3227927) (lf 101715631349909) (lf 101715631349909)) (lf 12550856883) (lf 119310502125765) (lf 196819964149830)) (node (node (lf 12819095707) (lf 3244363) (lf 12819095707) (lf 12819095707)) (lf 66524279021593) (lf 6375989323) (lf 139104396091627)) (node (node (lf 100617059377319) (lf 3408249) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665325) (lf 990909030104334484) (lf 132507057660081))) (node (node (node (lf 10182981046451145187346) (lf 1153061708850118846) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449485359) (lf 116561655005256) (lf 7449485359) (lf 7449485359)) (lf 15235375299) (lf 139652943790286)) (node (node (lf 10404224882845128286226) (lf 3457321) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11363464596172608667668) (lf 8560262142083443753096) (lf 1117024664621449384)) (node (node (lf 3422871587) (lf 3473751) (lf 3422871587) (lf 3422871587)) (lf 101716973658265) (lf 8781650092566125297862) (lf 9298240007368016167084)) (node (node (lf 97318121824421) (lf 3408255) (lf 97318121824421) (lf 97318121824421)) (lf 69823216705591) (lf 119311240331416) (lf 2023603))))) (node (node (node (node (node (lf 141841429446674) (lf 17114800375) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104984289447) (lf 98966247473176) (lf 128104984289447) (lf 128104984289447)) (lf 11732412989545260630046) (lf 52233044189211)) (node (node (lf 99516339626131) (lf 141304359002353) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 131954818023496) (lf 7449468967) (lf 7449468967)) (lf 46734412128323) (lf 827491)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 12175328519692063703115) (lf 61030211084331)) (node (node (lf 15235063971) (lf 3440987) (lf 15235063971) (lf 15235063971)) (lf 16711622809) (lf 1513254010252525640) (lf 1957999))) (node (node (node (lf 630829) (lf 141303956185305) (lf 630829) (lf 630829)) (node (lf 10994520702001000833058) (lf 109962437656616) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866527) (lf 121510733373595)) (node (node (lf 3691175955) (lf 3293443) (lf 3691175955) (lf 3691175955)) (node (lf 1369121227842879528) (lf 136354072559706) (lf 1369121227842879528) (lf 1369121227842879528)) (lf 125908377215173) (lf 59930162520133)) (node (node (lf 4093878293) (lf 3506487) (lf 4093878293) (lf 4093878293)) (lf 11437233557518980268054) (lf 5436448843) (lf 131407411765419)) (node (node (lf 10773348923201055662114) (lf 3408231) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 105016045559963) (lf 680003) (lf 132507192090831))) (node (node (node (lf 1812111379) (lf 141304224653533) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064422562) (lf 125356405981236) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12685025441) (lf 68725718556749)) (node (node (lf 10330428896601853558792) (lf 3162383) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3557187619) (lf 138554169589866) (lf 3557187619) (lf 3557187619)) (lf 113812943986883) (lf 130307766132901)) (node (node (lf 2080595991) (lf 3490115) (lf 2080595991) (lf 2080595991)) (lf 9076653868811560468630) (lf 15906513101) (lf 68726792478765)) (node (node (lf 1368103) (lf 3441009) (lf 1368103) (lf 1368103)) (lf 68723570860085) (lf 1531274456545771540) (lf 132507192107241))) (node (node (node (lf 7748434236364146507923) (lf 141304358953199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686309) (lf 139650191573046) (lf 11879686309) (lf 11879686309)) (lf 6644342851) (lf 1826911)) (node (node (lf 119307817394313) (lf 3195163) (lf 119307817394313) (lf 119307817394313)) (lf 6863008549520194945170) (lf 119311039013061) (lf 136905372803301)) (node (node (lf 8191210140627843104918) (lf 3293521) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 101717107974297) (lf 100949364644900102929465414) (lf 130307900350637)) (node (node (lf 100067236438178) (lf 3187075) (lf 100067236438178) (lf 100067236438178)) (lf 12685058221) (lf 6375923735) (lf 9445818464107210014896)))) (node (node (node (node (lf 13020446866) (lf 2039929) (lf 13020446866) (lf 13020446866)) (node (lf 128105521160357) (lf 116558433779736) (lf 128105521160357) (lf 128105521160357)) (lf 12819325103) (lf 52232909905995)) (node (node (lf 117108525703317) (lf 17249067249) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819243183) (lf 119860995244116) (lf 12819243183) (lf 12819243183)) (lf 55531042054213) (lf 876643)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 120410282221763) (lf 13355938164705535475786)) (node (node (lf 12013887651) (lf 3162463) (lf 12013887651) (lf 12013887651)) (lf 34638710399027) (lf 132505178595529) (lf 7584211023))) (node (node (node (lf 1679533) (lf 1153058410315186392) (lf 1679533) (lf 1679533)) (node (lf 129204361732267) (lf 125355600674856) (lf 129204361732267) (lf 129204361732267)) (lf 12819341497) (lf 120410684874907)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 1917034) (lf 132503030849709) (lf 132503030849709)) (lf 1026937276696404162) (lf 1603340847750594628)) (node (node (lf 10537361557) (lf 3391803) (lf 10537361557) (lf 10537361557)) (lf 135802505339063) (lf 5436448837) (lf 1071986469458493610)) (node (node (lf 99517413499043) (lf 3539303) (lf 99517413499043) (lf 99517413499043)) (lf 105015911276715) (lf 14698586323) (lf 140203773485263))) (node (node (node (lf 3422740499) (lf 140754468831452) (lf 3422740499) (lf 3422740499)) (node (lf 4094009387) (lf 138550545711156) (lf 4094009387) (lf 4094009387)) (lf 17248493729) (lf 121510733455565)) (node (node (lf 101715094462613) (lf 3293455) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691405331) (lf 139654083887216) (lf 3691405331) (lf 3691405331)) (lf 1646665) (lf 1062977070778040484)) (node (node (lf 6375596055) (lf 3375433) (lf 6375596055) (lf 6375596055)) (lf 66524279136309) (lf 8707854109071898132676) (lf 68727060930637)) (node (node (lf 3691323431) (lf 3391859) (lf 3691323431) (lf 3691323431)) (lf 68723570810909) (lf 121510599237829) (lf 132507192074449))) (node (node (node (lf 29139004465171) (lf 141304358887615) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906218149) (lf 1523770) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 10805813401) (lf 3424597) (lf 10805813401) (lf 10805813401)) (lf 16711622839) (lf 16040730831) (lf 132507057823949)) (node (node (lf 31339370061863) (lf 3416479) (lf 31339370061863) (lf 31339370061863)) (lf 16980091037) (lf 188022797156374) (lf 9445818463007429755056)))) (node (node (node (node (lf 145140366901257) (lf 25233924152) (lf 145140366901257) (lf 145140366901257)) (node (lf 8560118009301034123428) (lf 128653061865496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 12819292319) (lf 12765570287955624935450)) (node (node (lf 954848893111279762) (lf 17249018097) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452267) (lf 131955623329876) (lf 16040452267) (lf 16040452267)) (lf 112713432342723) (lf 7181459491)) (node (node (lf 981871590655615122) (lf 3424565) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 129206509461699) (lf 13355938164155175485482)) (node (node (lf 29139809902627) (lf 3514795) (lf 29139809902627) (lf 29139809902627)) (lf 34638576115755) (lf 131955422773448) (lf 8523735147))) (node (node (node (lf 647215) (lf 1153058409375531192) (lf 647215) (lf 647215)) (node (lf 102816082649251) (lf 138549740404776) (lf 102816082649251) (lf 102816082649251)) (lf 12819308721) (lf 990912328639266970)) (node (node (lf 100065759912082) (lf 3178761) (lf 100065759912082) (lf 100065759912082)) (node (lf 11879686313) (lf 2080894) (lf 11879686313) (lf 11879686313)) (lf 43435608825923) (lf 1603340847750348836)) (node (node (lf 12684894365) (lf 3195197) (lf 12684894365) (lf 12684894365)) (lf 135802505322663) (lf 7315497029) (lf 62129722712165)) (node (node (lf 125905692598437) (lf 3457387) (lf 125905692598437) (lf 125905692598437)) (lf 855787295844221098) (lf 14698569875) (lf 1080995317913600174))) (node (node (node (lf 10403094675) (lf 1153060608667254972) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 116560447045686) (lf 7315267629) (lf 7315267629)) (lf 1153025970829459616) (lf 139103053766813)) (node (node (lf 119307280507017) (lf 3227925) (lf 119307280507017) (lf 119307280507017)) (lf 12550840499) (lf 1477220814650114056) (lf 7449894983)) (node (node (lf 12819112095) (lf 3490121) (lf 12819112095) (lf 12819112095)) (lf 31339638497305) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 10846928735012546469922) (lf 3539315) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 12685107373) (lf 990910679573217476) (lf 132507057856721))) (node (node (node (lf 46732801155093) (lf 140204310257855) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719403) (lf 136351925076026) (lf 3288719403) (lf 3288719403)) (lf 13624729795) (lf 12913288357382577569822)) (node (node (lf 1269787) (lf 3309863) (lf 1269787) (lf 1269787)) (lf 11363464596172608782356) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 2885984291) (lf 3359063) (lf 2885984291) (lf 2885984291)) (lf 12416622761) (lf 14966972615) (lf 139104127590605)) (node (node (lf 10920724715757726105608) (lf 3539325) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 1564735) (lf 136903762026649) (lf 203416228479026)))) (node (node (node (node (lf 13423018121) (lf 141303956299961) (lf 13423018121) (lf 13423018121)) (node (lf 8560118009301034107016) (lf 139648178307096) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1677910035) (lf 3195139) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 1785946) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 15772442819)) (node (node (lf 4093878299) (lf 3359031) (lf 4093878299) (lf 4093878299)) (lf 30239992635415) (lf 1053955576194228418) (lf 130307900334251)) (node (node (lf 55528357437477) (lf 3457381) (lf 55528357437477) (lf 55528357437477)) (lf 11584825526706189451290) (lf 6107603027) (lf 69826438324271))) (node (node (node (lf 1695919) (lf 208915598770236) (lf 1695919) (lf 1695919)) (node (lf 837765199746654370) (lf 109963242962996) (lf 837765199746654370) (lf 837765199746654370)) (lf 17248542881) (lf 68725718605909)) (node (node (lf 13745439023113) (lf 3244301) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080961229026328744) (lf 138553766936676) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 5302198343) (lf 130307497681093)) (node (node (lf 14832607389) (lf 3277119) (lf 14832607389) (lf 14832607389)) (lf 9076653869361651925158) (lf 14832738507) (lf 68726792478821)) (node (node (lf 1026915284316102818) (lf 3342701) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 855786745484361882) (lf 51132995624981) (lf 1657386792662171728))) (node (node (node (lf 12013723795) (lf 210015244632126) (lf 12013723795) (lf 12013723795)) (node (lf 11879686315) (lf 128655075131446) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 995415378645057692)) (node (node (lf 119307817394325) (lf 3277079) (lf 119307817394325) (lf 119307817394325)) (lf 12282388643) (lf 128106595147973) (lf 196819964149798)) (node (node (lf 14966579355) (lf 3293515) (lf 14966579355) (lf 14966579355)) (lf 11511025036863824265240) (lf 7449731147) (lf 132507057873101)) (node (node (lf 100617059360931) (lf 3424633) (lf 100617059360931) (lf 100617059360931)) (lf 103916399665309) (lf 990910679573102740) (lf 141303419314385))) (node (node (node (lf 10182981059645553156114) (lf 1153061708849987774) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (lf 8338874188302428700867) (lf 122610177917086)) (node (node (lf 10404368998033204142098) (lf 3522857) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740181) (lf 1663051) (lf 1080992018976014504)) (node (node (lf 6644129827) (lf 3490135) (lf 6644129827) (lf 6644129827)) (lf 136901614280873) (lf 1712209) (lf 8855504637150434525356)) (node (node (lf 101716168335525) (lf 3441023) (lf 101716168335525) (lf 101716168335525)) (lf 69823216705583) (lf 136354006204568) (lf 1859795))))) (node (node (node (node (node (lf 1335443) (lf 16712130743) (lf 1335443) (lf 1335443)) (node (lf 101716168335497) (lf 100065759117336) (lf 101716168335497) (lf 101716168335497)) (lf 11732696719070832476190) (lf 51133398278219)) (node (node (lf 117108525670547) (lf 17249067261) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 136352864600136) (lf 7449600047) (lf 7449600047)) (lf 55531042021443) (lf 7181475939)) (node (node (lf 120407060603027) (lf 3326251) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 113813212455107) (lf 59930565173323)) (node (node (lf 11476983971) (lf 3490139) (lf 11476983971) (lf 11476983971)) (lf 136901614182553) (lf 1513271052884099148) (lf 7584211051))) (node (node (node (lf 147339658756124) (lf 141303956185273) (lf 147339658756124) (lf 147339658756124)) (node (lf 10994736874783114616866) (lf 116559507521576) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551833775) (lf 122610245066955)) (node (node (lf 3691241495) (lf 3350935) (lf 3691241495) (lf 3691241495)) (node (lf 1369155862660497452) (lf 138553095848026) (lf 1369155862660497452) (lf 1369155862660497452)) (lf 125908377247941) (lf 59930162520101)) (node (node (lf 6241361941) (lf 3522871) (lf 6241361941) (lf 6241361941)) (lf 11437260579666835849238) (lf 5167996997) (lf 129207851638955)) (node (node (lf 95119098552483) (lf 3424615) (lf 95119098552483) (lf 95119098552483)) (lf 103916399648939) (lf 679955) (lf 132507192090799))) (node (node (node (lf 3422724115) (lf 141304224653501) (lf 3422724115) (lf 3422724115)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (lf 17248526513) (lf 68725718556701)) (node (node (lf 10330428900450345598984) (lf 3211535) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3557187603) (lf 139653681234026) (lf 3557187603) (lf 3557187603)) (lf 13423403202) (lf 128108474179749)) (node (node (lf 4228112411) (lf 3178821) (lf 4228112411) (lf 4228112411)) (lf 1515577) (lf 14832738501) (lf 68727060930661)) (node (node (lf 30239321546787) (lf 3457393) (lf 30239321546787) (lf 30239321546787)) (lf 68723570860077) (lf 1531270608053633044) (lf 141303419363565))) (node (node (node (lf 1220629) (lf 141304358953183) (lf 1220629) (lf 1220629)) (node (lf 12685025453) (lf 109963645616186) (lf 12685025453) (lf 12685025453)) (lf 5033746499) (lf 6376087631)) (node (node (lf 119309428072601) (lf 3244315) (lf 119309428072601) (lf 119309428072601)) (lf 1482805) (lf 128107132035269) (lf 132506789388489)) (node (node (lf 158331889238044) (lf 3342673) (lf 158331889238044) (lf 158331889238044)) (lf 136901614297269) (lf 14027448523) (lf 139104127639757)) (node (node (lf 1384489) (lf 3219847) (lf 1384489) (lf 1384489)) (lf 12685058205) (lf 188022797254726) (lf 8892402629997261095088)))) (node (node (node (node (lf 1122313) (lf 3080313) (lf 1122313) (lf 1122313)) (node (lf 128105521225897) (lf 119856968712216) (lf 128105521225897) (lf 128105521225897)) (lf 12819325087) (lf 52232909840411)) (node (node (lf 117110136316053) (lf 141304224751857) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 1736788) (lf 16040468655) (lf 16040468655)) (lf 55531042086981) (lf 811075)) (node (node (lf 120409073901723) (lf 3326257) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 129206375243971) (lf 13355938164705535475754)) (node (node (lf 15235113123) (lf 3211615) (lf 15235113123) (lf 15235113123)) (lf 34638710399019) (lf 132505178579145) (lf 7584210991))) (node (node (node (lf 13691617436) (lf 1153058410315186360) (lf 13691617436) (lf 13691617436)) (node (lf 102815948431523) (lf 128654135607336) (lf 102815948431523) (lf 102815948431523)) (lf 12819341489) (lf 999920078253867210)) (node (node (lf 100615985504407) (lf 3514795) (lf 100615985504407) (lf 100615985504407)) (node (lf 11879702697) (lf 1966192) (lf 11879702697) (lf 11879702697)) (lf 1026937276964839618) (lf 1603340847750594596)) (node (node (lf 12684861595) (lf 3440955) (lf 12684861595) (lf 12684861595)) (lf 101717107859607) (lf 6241787981) (lf 1062978719843958954)) (node (node (lf 125905692565667) (lf 3359083) (lf 125905692565667) (lf 125905692565667)) (lf 105015911276699) (lf 14295916739) (lf 140203773485231))) (node (node (node (lf 5570224147) (lf 140754468831420) (lf 5570224147) (lf 5570224147)) (node (lf 7315234859) (lf 139650057355316) (lf 7315234859) (lf 7315234859)) (lf 17248428193) (lf 139103053766869)) (node (node (lf 119307280507029) (lf 3326223) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840803) (lf 138555109113976) (lf 3959840803) (lf 3959840803)) (lf 44535120453641) (lf 1044961022799544484)) (node (node (lf 6375858207) (lf 3408201) (lf 6375858207) (lf 6375858207)) (lf 31339772715033) (lf 1695823) (lf 68727060930605)) (node (node (lf 3154436131) (lf 3424627) (lf 3154436131) (lf 3154436131)) (lf 11658617006051033448476) (lf 121510599237781) (lf 132507192074417))) (node (node (node (lf 46732801122323) (lf 141304358756543) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906349229) (lf 125356808634426) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 7969822186296669536392) (lf 3227941) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 128107668971721) (lf 128108474212521)) (node (node (lf 88521290514584) (lf 3473749) (lf 88521290514584) (lf 88521290514584)) (lf 101717107875993) (lf 13893198023) (lf 132507057823917)) (node (node (lf 31339370061861) (lf 3441021) (lf 31339370061861) (lf 31339370061861)) (lf 139100905971885) (lf 1540282755110715414) (lf 811091)))) (node (node (node (node (lf 145140367032329) (lf 25233924152) (lf 145140367032329) (lf 145140367032329)) (node (lf 8560081976655523119240) (lf 131951596797976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 17114325175) (lf 12765561280206010400794)) (node (node (lf 954862087519248530) (lf 1157564759124410608) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 117111478853827) (lf 15772459235)) (node (node (lf 981886983818403986) (lf 3473717) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638441930791) (lf 129207314800843) (lf 131407546245323)) (node (node (lf 55528088969251) (lf 3375461) (lf 55528088969251) (lf 55528088969251)) (lf 11584834534455804051498) (lf 131955422757064) (lf 7449960527))) (node (node (node (lf 148439304618014) (lf 2072701) (lf 148439304618014) (lf 148439304618014)) (node (lf 129204361715875) (lf 139649252048936) (lf 129204361715875) (lf 129204361715875)) (lf 17248542905) (lf 999919527894007962)) (node (node (lf 100066162573463) (lf 3227913) (lf 100066162573463) (lf 100066162573463)) (node (lf 132503030833321) (lf 128658162139236) (lf 132503030833321) (lf 132503030833321)) (lf 4899528771) (lf 130307766132963)) (node (node (lf 14832378013) (lf 3244349) (lf 14832378013) (lf 14832378013)) (lf 135802505322647) (lf 7315628109) (lf 68727060930667)) (node (node (lf 125906229469349) (lf 3178861) (lf 125906229469349) (lf 125906229469349)) (lf 855787295844221082) (lf 981901281160872082) (lf 1144046262788145326))) (node (node (node (lf 12013707411) (lf 2089087) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 119858981978166) (lf 4094009381) (lf 4094009381)) (lf 1153025970829394080) (lf 139103053717709)) (node (node (lf 119309428007063) (lf 3277077) (lf 119309428007063) (lf 119309428007063)) (lf 12148170915) (lf 1477224663142154248) (lf 7449894951)) (node (node (lf 14966595743) (lf 3162443) (lf 14966595743) (lf 14966595743)) (lf 66524279119913) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 96218610196643) (lf 3252619) (lf 96218610196643) (lf 96218610196643)) (lf 12685107357) (lf 990910679573217428) (lf 132507057856689))) (node (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 138550948364346) (lf 3288719399) (lf 3288719399)) (lf 14161600707) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3408169) (lf 50031738724379) (lf 50031738724379)) (lf 11363446580124630417428) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 6644080675) (lf 3408215) (lf 6644080675) (lf 6644080675)) (lf 12416622745) (lf 16040714439) (lf 139104127590573)) (node (node (lf 10920724719606218145800) (lf 3359103) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 34638576148527) (lf 136903761928345) (lf 2023651)))) (node (node (node (node (lf 13423149193) (lf 136905775456473) (lf 13423149193) (lf 13423149193)) (node (lf 1400875) (lf 98967321215016) (lf 1400875) (lf 1400875)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 125358956118106) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 15772442787)) (node (node (lf 6241361947) (lf 3408183) (lf 6241361947) (lf 6241361947)) (lf 34638307581975) (lf 1053962173398221003) (lf 130307900137643)) (node (node (lf 55528894308389) (lf 3506533) (lf 55528894308389) (lf 55528894308389)) (lf 11584834533905444192282) (lf 5704933443) (lf 8523735119))) (node (node (node (lf 13825851550) (lf 208915598639164) (lf 13825851550) (lf 13825851550)) (node (lf 1053937981860438178) (lf 116560312827956) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12685090993) (lf 51133398294557)) (node (node (lf 31337759301653) (lf 3260685) (lf 31337759301653) (lf 31337759301653)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (lf 598087) (lf 130307497681061)) (node (node (lf 8117414157133615939732) (lf 3309887) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 9076653869361651925142) (lf 15906480331) (lf 59930565189709)) (node (node (lf 1026919682362613922) (lf 3285391) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1548349) (lf 46734814781461) (lf 1657386792662171696))) (node (node (node (lf 14161207443) (lf 210015244501054) (lf 14161207443) (lf 14161207443)) (node (lf 11611234469) (lf 131953610063926) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 1135028616763703452)) (node (node (lf 101715094446217) (lf 3408153) (lf 101715094446217) (lf 101715094446217)) (lf 12282388627) (lf 119311039013063) (lf 196819158614054)) (node (node (lf 12819095703) (lf 3342667) (lf 12819095703) (lf 12819095703)) (lf 11511308765289750265880) (lf 6375989319) (lf 132507057873069)) (node (node (lf 95668787273890) (lf 3449251) (lf 95668787273890) (lf 95668787273890)) (lf 139100906021045) (lf 6376022087) (lf 141303419314353))) (node (node (node (lf 86321931657363) (lf 1153061708313116862) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 1638472) (lf 4228243499) (lf 4228243499)) (lf 1613893) (lf 139652943790238)) (node (node (lf 87421711769747) (lf 3162411) (lf 87421711769747) (lf 87421711769747)) (lf 103915996995749) (lf 50033081278531) (lf 1117020815994978472)) (node (node (lf 11208532131) (lf 3539287) (lf 11208532131) (lf 11208532131)) (lf 136901614280857) (lf 62127843434573) (lf 9298240007368015970476)) (node (node (lf 92919941079177) (lf 3473791) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705567) (lf 136354006106264) (lf 1859763))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x304e4498cfd17e21dc46094cfd90a2213c32c8c8299f720fc4f488b313ee2bca5f8c3ed17e133e62a285410d9533de1b4833c99eb2d8428d4cf390f221f420d8b7899e3151c2544cef8a8e12ba675cce70eea1ddc6754ced99ce1dcc3b88ceb964200bc674c3ed10a1339e426884f07d62c82672c0110191338e0a9815f08ad2c8632a8b20935f15cc2b387ea8c1b21044f488b3135e272c386860d0fe933863d4858d0fd5337e20b887c99770fa418649139976244a62bc1370a96315a66ec2bb08a5336e5ab880e99b316644b5c5c712d6335e4548cd593b6203a669cc4b101d254e4e4895299a313544a988ad13c2203a667c7330d9533365ec89da999709ac0174cc986fe20c2663c37f105d33161a38830998722cc4ba85e6998320ec65fcbcb13d132f63d18b6a997727b447b4cb993f2265a65bcba50bcd32d64ef897899672ccc2f34cb193f225d2657cb93132d32b601b8405127b232c4df893c926b279c49a4cab8d1a32a625f86da994f1a5c4014c658aaa3192617c375185d2ffe1ba8bfe931b27944c64ca5855e1142651c2d507a60c2a650c37505761142467c037114e233a64fc3c5073132764d189f91299326e3ff872a9933044431b4c978fe6171a64ac2c105ed324e08883bc99231db401748fd87d22142458c8b111f923e64ef88f8991f2f2c4cb4c8d8f3e216a645cbe3171d32261f4830a990f12943654c858ee21fb2641c77118ad32064048417180531fe5708914975f2ebc4d54c7d95c225b263dc78b18f31a1436d4c77897e31d634286de98e71a143c586dc9857102c6154c7185b610841db4bb5900e2ed2637c85d18db2bfc4fb4c6b98be237a634c297007d2c9e59389f698cf0d9c41848af915e278c4094c658aae216a631c93307a131861bc883098bf27b44894c5d8cca316e5f7885a98b327b44cc4c578ee600ba62ac9e311c326544704c5397462172628c6f110591b8e3ca86e2989f12842ea4c4d932e2f0a625c8ab13b9238e4f288e298931e2c42e4c4793ba2042622c639077e2142621c2d5076d231e01b80fd118e23964f388e498730b6c61c4c418e8e2e3261fc50708f930f616d8809067e30ee22183b698730f641db4c37916627dc61ac78b10b530ce2f3856110b530c63c8885a985f0aec22c4c2d87be0eda615c2db067d30a618486d0984f27dc45989c10f7d3096409868d184727845a586dc9843129c0174c1f8b36171a60ec80705a60d9c19f48fb915a23ea60dc5170c6d306624d85d4982f1ddc0174c15870620ba609c6571099304640a883f181f276c606c9ed13d5302e1bc882e98132c0c4884c0788222bd2602c8a91349300e1698361067d2ece5d981f498032eec48e4bff8576116a5fecb9b05e52fee45989f710b92fe628c8636923722c448d4bf787060aec10d4bf592d622a45f9c9db10252fc61f5802e97df2f344094bed902a276c4f6891305ed2fae169836306812fa62e38be7915e25c25f2c89110612f8e2e38be1933a27244b74bdf85ee2f764b88bdb932a24625ecc9ed12d52f5e59d891697ab1e7c42e4bd38f162f4640b8bcf90ba2f364ec8bcb93f227da5e4c6db178f2e4c4ec4bc593ba277c4e24bc38d0a1ac2479c9d711e52f064488bbf86da20ba5dec397125722cc4954bbb91662ee64ec8814976f221c4264bb586da20c25d9c8fb115a2ec64f08814975f13545d6c8af12a92eae3b0884e975317c44164ba78986179c2b186da974b25e45d1c9df13f92e861bc8895105d2e7e34687f48ccf168c33384c30bcd2e7625986da973720545aacb5512252e66169880706ce0d025cbc88707d2213a5cac2c3078a0bca5c9c9f913452e462a3802e971f12343584b8d8d0a1aba5c5c13d0cc214f42a5872e9713129c2e88b8786222e161f38b8387ca00ba5c0c59d0fe92d8629e8b6096ff09d41124b7d8d9e1b342a4876f005d2dee36786cd0a9212a25bcc57716d92dde11d873096eb1a1c39a870e96e71a1c39e870c96e327a45b7c9f9135d2db614d803e96d72014444887896d31a1c38a4b67838a06425b2c53f0c692d8e50880a314b12d8629f884c96bf20041d4863096bb08ac1dc4b5b8d36200a5acc7a9110a21e25abc99916ab27b44ed4b53814e02945744b51942201d45214b4f86421b745a6c923169727244d44b4980ce17125a3c1930da12d1603382f696870edc0b18630968304443184b3f881e0eda59ec6ad167722b44ce4b3981460c8a59bc1cd06412cd625f8a110bee29fa599cb2712e92cc625f8a7e965f1c64435884e965b0edc3fd887a965719e4594c677007d2c9e4598968961300140d08b08964b16d4591c5b300192c86329802e963f0f8c57c4b1d8e561cc41378b1b8a7e00ba58cc7af162f1eb401f4b15918e22ee013889f913e22ea589c7870db9226644c800496231a7428c872e961f1a7434f800c961b01dc585c0051613009c44c89e511712c1e40a8321160b2764581c9f912392c064ba8aff91662bf64ec880e95f7255c4f2896295f31da43b3802e95ef145c33b862e95eb0b541e983b695e70fec42e4af190222ac2577c48d14fd2bb62628aeb8a2611f2574c1d103a62b9e0028037113a279c4634ae5918e00da571c83b15c322ac4f74adf8fea20444e589f913b12b76239846f0e512b6e1b780f095b3127c2ec4ad7811e176256ac1b70d9d) (ReplayFast.packedGroup 6 0xb8c71c4ebf82a204ac0b74ebd800e02ca75dc6391c053aa675486da9d731efc0c9829f04253ade379882e9d6b1bb441749c1877e20f24d1c9c113453ace10284589d631bdc4194eaf8d1a2a4a756c5e91d57168c5464ea98fde17aa753c7bf107a30344e14ea589461b2a751c1c51d43026419d4c91877a0ed40978b1c8ef71dbc64847798ef200b43bd4dcb80c6372a74fcde70db93a7616483fb07313a6e01580290ef93a662d6864f10a233fc74bc62f04de04bc1a1cb61005d0cee1a187fb06753a5625f880f1b2e17b2749c4030ce6217a629c7f1135221724d3cc53134d2de620f8b789d230a5411f4e8f8cb2195c0174e8d8aa6179a745c44308660cf2744c811178e1b7a743c30f061604e404a4e85882a02bc19f4e838a8a1642681c6851a053a063798d829cff27343fa4d4583561b325a7c1cd169d272e4fc89cb1a8939760e68e5d0db539f63d5842310f539ee0cf848d1cc139e637286d297030b0c1608a50967b123459e8b809cef150c3f44e7587b22142738c19f1ce232e2739c12f0c69368e6a28da31b2923164f288c4967b2cf44e84e7197ae0bca737c46f0a3939b655285f114f939ae36d8caf0d5939a609c8c829ccf1fd46d185e69ccb104444048dd806e02a446589bf11b926664f689989cc70b0c1794e618b862f843584e5f9c6e179a72ecb4d0641396e0c98b8c9b57220c6d54e59900a22244164e578e6620ea459c8b30db53956415845a9b57201443c496d93be25b24cdc9df133526a64d489fe92ab36ac4aa4e53911621f2728c88b1061393e44a8c609c5b1d1c716495193be2542726c68d0f2a36f2493c943124d2f265e4880e9c971a5c3654e4991261fa25e4c685179135d6004805b1ae9391e39383bc9c8b06dc1094e4380c2044a720c2db100538fe3c2872a9c7b0e042284e3b87ea217271cc05b076d38de5a5897a97772eec4d14e35979a216a719c2e5100538c61c186fc97471fd442d8ba3139d38ae42f8e2b13f938be3a38d049c5b20ec4f78e2b93be269c63d4e2987ea0cf2713c2d5194d38960c186d0938f27244e34ccd901e33342e14e2385b2200a5edc6e7190d25c64b88bdb05e938861fa8bd29c3f12fc63c4e1d8e6a35da70dc78b097e386665b885a8b6f001c00585b69c2f2c0c4b4431f863e1b8270ac32316a60c82464c8c9006d384e41584589c23277c4bc8d129c1f12fc706c5e712f626a64e489a90db5382e3b58d729c130b4c4014e078f2a3712702c809110e337a701c7371075380600481111ae937fe5b8870e9bfb125c37c4dfb9002146458883b30c6d37e63a386ac9bef18e46084df58b4636526f9c3c5107d37c643887289bdf203c39989dc9167268c45989e9107537b60518d4a915322a44f5883a9bd720443a389dc9bd31a146a94de7972627a24e0c9f9138137966ec883a9bc7023c0794de1997e20fa6efc83b1bbb32fc42d4ddb93ba20426eccc3713d1375e3c58dc4933326645c64dd58f0e1a3436d4b778d3e2dda6e9c2db07693746399884e9b1b12cc6c64dcd80ce37326e7c0890621373623f85d89b9736944014cb9833e2e3248eccb91239372623f84f29b8f1c8c1de4dc598da216a455c9a7115627f442d4dc38e661ab26e0c07505ed36fe3428dbd839a1b726ddc1cd180b1fd436e8c05139936e61908db793fa24864ef89209b6b1b746d9c9fd1b63277c4d34daf869a2042686cd0d102936b64be8dab932a24926d4c0e301ae01926d3c8b313961fd26d2c00700121a826d1c97713da27326d0c59b097e12342f38b330b85367e23c847309e936761df883e996732cc6c04d9b833e2f0a6ccc35b1029319e4038c669b2f32c44ec4d95814617a26c9c5e9115f22bc4be497592d2028c45989750bd1362e6c582f49b23166c2e14d8f830a200a6c6c7850db5362e65889109b131e2442d4d878d0e1cd44fb499d8f0a21e2456c8ad133a2e3a6c2ccdb171d360e1be882e9b03166c2e248b9804e14044ab88b89aff336c3574d7d902e2d5c3574d7b8b362b7a4fbc78913ee216a6bcc79510b535de34386ae9aeb147431b4d73910a213a6b8c885109935be5cd82fa9adb1a8440149f793ee22cc4cb86ae9ad71e5436d4d6985922cda6b3cae11a9907a60f487be95c32b844cd4d6586ce0b4c1854d638f2a1b726b0c36108b5357e3c286dc9abb122c3564d5b896e13526acc5a51131355e332862e9aab1ccc4294d53839a1b7a6a8c6870e7e123c3564d4f897e17aa6a6c73d1079352e0e683249a9320144014d47911e21326a2c2c90fe9350e1df830a9a831a1c58ac7350d5922764f3889c92bf2c5401b4907814617aa453c9070a02229c4af4d3f81460c9269ec2c1064534ee38a870f0a56140269cc8151a6f276445989a3195134d603882f49a6701d460f4aff95fe268a698c41710f534be25f86de9a5b173c1884d2b838a1b72694c8b9004d349e0cf8b8e9a4b0efc691ccd7107d2b8e607881293bb2b8c4ee4d218b36347e03a85c49a3b12343564d1b99b61ab268cc3591025345e5f186ac913711fc27a48999136226268ac80f13b222cc4ba8d13897e179a688c73d1075343e40780751a1b278c5f385c49a1701d417a4d098d5a2b8c4cd4d078e6e341641d8cd799ae27aa681c48d0d5a2f842e1495793ca255a680c46f0a7612ba197c17f065e0c3a67fc5ad0c61)) (q (ReplayFast.packedGroup 6 0x123c2e14dbf9d5a21fc3c28dbf152e28cc55d8aa514ea292c2ce82c310fa202453086851b7536fe756887f0f0a3f5c5118a6f14760d5c409887d13c220245a58dbf14a13f5e7eb8a91144e2a3451f83570b463f7e1618fde9faf3f5c50f8a45101e21f44ed89e113b220245a58b031f9e28e461cc2c918713f5e1618fd70b3a28ac55583571fbd3f86450895a9fbf204c7ea89da9faf3f5c66a4fdd8d0a2aaa7ebca9f0b363f5634289809d5b2ac45368ab51f963f54756834706d6204c4ed89d919622f2c42f83ff07fa290c1618a2b10b6317c7ee8a91151a28340cf85a30bce0bdc4c0856100d21a247eb4fdd942201d417b819f15553ab65588a6d1d5a3f6e515835714853ab65218ead14553f5e3458ae69d5b2aac40989db18be0b0c4ec8cb113c223ec0cf82f3077e114c14f81f3038a0cec04c8fd71d593f662d185e89faf2a742ce85e89fab3f347e9c9fd18963f464088fcf9f9e0d441ab8a389f9f287c1a68a209f9b3e3c52c4fcb956a19a454e4fc985920c827e3c22d0e593f162b5857509f1324611d8c909f87303c6a64fc181220f9c1864fbf814617b27decfbd14420d6c5034fbd86a60d445014fbb94ba1cf452d4fb986b600440fc4fb782ae05ba7dac77b005e3ece25386d09f630a5414c81909f5f08ec790872a9f5b3c843944fab807a15c47d4c731132a08f27d3c5750ae211f27d2c161016d3e8e2b585949f4315d42654d638d1a358a7cacf951f3f2b1c39e8abe9f3b3e3c52f8d8914b93e6e5638acd1f331e1c3864f9782ba044a7cacac71f222afa7c9c6850e7a1ab27c8c6870d593dde7bb8ac10e7a2ae27c7c3fb10bd37a655f8a371bd229927c6c0390f6d3e2e2bc87b71f1300e43404f878d3e19fe16b88028cf719fc01d867a9f0b1f2c3e987289f0716bc34e88029f0305840594f7f82c202e27bec78715593dee16b8803030a0c2a7bcc30d06260b5c0de4f778e6e1d1c55b4f75852200fa7b9ca5b13be28e27b4cf6914d93dc67b686610ba93dbe24f800c9edb176409d85d49ed70b642d8880293af19344eb4f69907a3d9e1e28a429ecb0af4134825d0e553d8e237849b13d9275600382d913a93d866f9883b0e8e29127afc3c50e8e277c7a3cc7f107939fe015811298731a140e689f993021b7c2f1c5e3064927b639489950f05279e39589e58da226460c0899093bf067c5ca49d78c3a19444ca802e93ab02244e9c30f061a09ac0de49d18d2e16b424f89cf8a3211f24e4c5f1137f1bac41949958e52098c398499184be06ea4c3c19d1719260e4498f469283102c61c40279282009a487c941121d00de4c88036800b26440024965932225924aec99112b922fe4df88be914b26fc45248a3937e228a450c9d7114123be4eb88ee91b7275c46d48d593ae235245bc9d7116d25664f389589203279c48048d393ce234a49dc9e5127523fe4f288fe9197277c465498193da39fa4bec9ed130524b64f6892c928727e44c04931928624c2235c99508d525864ca8986928b26544be4565939215923fac9d50fe923364e987f49197273c3fa48c393a21fd22b2c9610ac911ae4a2846a806f233401b48bf919600da013c8c3004d22f645e8026914b22fc0134005914a0012451c8a30009228645080049ebb152c0174b3d8d0e2cf2203c78b080d39ae3428e6a9b9701846e54d758b6a35d2700c5b51c0133b64498cec9d131a147444f258d2e3c92197c2dd065d3d6e3c38caa987b108461e46e38d1a1b8a773c3871dcd30563768c149daf0e1c76b4e8586d63a12616c2d518593b7e12f8ede9eb322447744ec386f2328a5bfc3751d8509261248b7e9cdf14ec7374f578dda20ca7aac1a9036608fa7a9c6970ec61b327a8c01901e13d3e28b862e9e9b145c3974f4b87ea31ba5cfc58909e527364f689cd173d3d263ad884e9e8f0f647a2cc5708b53d0e28b87289e8305b422d4f3f8af215ac3f54f3d8fca15b43f64f3b8a2e15ea79cc34b167126d64e489b493d727ac4094f37826e197279ac01901e53cce0da821c9e631c7c31a491593be2452797c66915193cb64ed89b193da26c2795c12b08a93ca6402887a9e4f126423e4f258ec61ca429d86ca93d727ac4ed4f2382ba0eda62bc84f18ae2142790c75d0ebe00ba128c25304a20bca78fcaf9109d3c7611983b4918b231401b4f1b84c608fa78cc4bf1d513c5e3c2866510fd3c561e6883e9e270a1c14283209e2301c41e682f49e1f049c17a4f0d8aee15bc39448c1804e26444604f0b8cd2168c2f34f098fde1ab2623c9df069a311a783c801076d3c1639986d09e071cdc41e4f018fca15143f54eff82ae116277ec2c101460d2c1928dad0bd93bee60689769df30f6442788511def114c22a82690a963bd609b802e9de73624778ccbf1c053bbe3c58a949ddb1a14548489d913a0012775c2a5113f009c44f890a9937326c1da494993ae2522774c3d9109d3b9e37b8ee58bee20d24bcc9df12f217a2771c6f7105d3b8602a812d012d3b7e0c081c09dbb00640744edb8312061c1da4ed98ffe1a5c34d823f07693b5e00c85f701e13b560518a0c9da732fc41e49eb93da27ac41e4ed184be0ed249ec1d10d221b72203c78d0f1e00dc49e84069d9f14fc3bf4ecd84660ee2765c23b07693b263328dc49d8f3afc2284ec585aa0ed2761c1b719453b061e984549c73) (ReplayFast.packedGroup 6 0x2acc84e905d151d427684e8a2aa1431a5c84fc79515593fde4038ff6a13b0b0c6758aab033e339c74c8733155a1a1c35789970b36369a84dcaaf0f122ab284cc59f0b42227284bc6970d9942560c3823ca0f717dc83d509392e23602848c2dd211f0b7c006508d98da217a845c0f50c61422624685c30fde2e3a13dc27b050a07ca843c46513010a06140839ea10b16840378d0c890b167c24285c2a107312c49750818bee2ed283fc2f11b0141f61c2836d140d41ee375882ca0f307146b150778caa33a283ac6e5105d41ce34f82310e5541c62cd85e8a0df0b0c1e1807705e941b60ab8456a0d700440fb50698d222602833c70f0a561c52832c8e51202089c1ce804501f9418e34b87650da141860cf8b9b1cc5417e0cf86b4a0bb193c428884d0b5a0e2c82bce9707da2fc45b085490c6a415c2ed505b8f162b2a79bc281118d3a5e428884d1d2e18c274ccff50ca6195479b4e738c9e2144426826f0b5a3a6473987610eea00bc09781390c6a176c82cc5711cdd39ce3278851109a09bc2d68e991ce604e40178b610c6a415e02a8f969ce709bc2d6864f0bae176c2f88549095600bc2378e72a0ab1a44573479d8cde19b481c8695113a2b941fe879d10b93f7e1ab859d1fbd414e3468da6a05b40b442d90518dca413e3c58aaea09b0d5c815c2c3205516fe17b87ef0b7e1ac2825c78b15e54126232849297bf01d45ef8d1ea08f167c2d08898a08b1e5442e50438b562282820c3fb1ad140fe4088bcd1f1d40f60cf903b98b2317c3588dcd05ed40e634990378b52260281ac1cb03922b9a819c777109d40c636786cb04da06ea817ccf90b2140ae1e0819b05e533d63b08cf520433a3c4264cf58eee1a5c427826b04c21b44395872f093e15cc67a479b92ae34a2359c6b30f362acc55a8fcb2042290c161902f0b4640ac558502f951a2a942cd902b901e276c4ec898119622f2c2f386d510b5408e4278b61204d408655a8fcb2042290c8148fcb204640aa816cf8f177e2962815c2c3151a2a842cd8ba2a0470b0c8148fcb0b462e8c5179023177e2972814c6970ec2213442786cb0a8e409e09e865ca0431bac3729021151a29f4551859b1c3540965d2885aa0431bac37285a3202b2abc70d8a7e8f371acc7e5879b202a2a9c5268a3515a6168c8108bbf14c6408e7c783fb0692073481150218dca1bac5658e1b1511405655a8fcb202a408452050239b6e3f22810c5a31fc6291c8108bbf14720b245d150218dca1bac5248a3d0f12407e3468e0ea02b3f2c1618a9d0b46405280ec6e50d9940567f18ba315593f9e1c28834977f201c5df4fcd87f60c8a5d1c68d0f2a2e8a47cc9fb10b51e6e7e5879b154e29345678a3515a6168c16183571026276c4ec8981179640523cdca430f362b4455485a3058628dc1ab881313b626043468fe68f373f2c7e6879b1fc61a34517479b9f963f3447c879aa037361c55848f993fa312c6c388f8a0331a4c11348f98d1a23e280bc5af093e11f23cdc79b202b0d5c42d87ef1026276465886d50bcd3f361618fcd146628a4809c5a32013260466a4fcd85863f344c085a3154a0d5c40989d91796216c7f1879515413f364ed89fb1b0e1e6e7e6885a8d673f2c33d838b0d661e6c55e8a45157e2a7c16185a3201227f44658fe320231a3455b500f85421f02804c85b1fc6227e3ca8ab68f3719ec1c586b3113e2acc5218fcb05861a148048aa914522a940cf83571b0e276c4ec8fe318b2317c5e58aa10d5e0bcc42f885b0f361cfc3a083c3201b0ffc1fe895ea0130b0c2d18da713b240245688d87146d402616185a31b4e2764804880f1465402e3ff833ea0130b0c2d1898113f6216c6d389d91b0e3f363ca88f89b0f0d5c40848f99fc62b0a44fcfcb0b723f345548a2914822a9c0cf82c31fc62a843438d7913fa266c47c89151242232c2d285a7113e295c1fd834906420c8c73182f7038e028c1e1807b1146235a44fc687033e2034403836d1ffa20c45078e6d06aa00446c386af1cc607d40fc873f0e820f0c13b889f054d401640390049f9b168c7e65007900e17d4802c3731061400e07c8b0a9ffb17d47fe500191aa22f27f3cfe3158d3f3655a8ab314860b0c7f18aad0d0e260473389fb1f9a2cc6403836d106217c45984fe39fea196432b8f3795f236fe5f8884e8d6736fc1fa8f3714da2a3c5558a430b360b0c1fa8ab314563f8c0cf891f0d0a369c4cb896912221acc2e18417090e3f9a7ffc349166d3f9e52c83490642071c7f346b38c7221344288733077e1acc2e082f89e6f3cdc5364ffb8586260279bcfcb1ff62a6c5488a8d147e217c2d18f369ff73f2c7fd4ffd870a20c27fdcaab14863fec42f8ab49ff7166c79bcfe313f536fe6df8f371ff3201443e4f379e6e29b27fbc373105d3cde79b8a429fd71d044c34f3785863f2c7f58a9b15222a6454685a31faa3cda7fac84d10a23fce1f68af89e6f2a342d1897713f6179c2f48f8f0966026479b8a549fd72aac7f58a9c9fe30b740ef4fef9f1e3fb64c089fa9fd716747e58ab515663f8c4bb89fb0bce17a47c784b30132296479bc80706da0cfc3ff880105ba0b7c0068fe917e2214479b84549fd32d8423e85490a8e21327f3c2c305ee398c03b806f077e0f044508851117a18e47564fe58d0a232a7f1c2c31fa93f5e4bb8d129d5b))) (q (q (ReplayFast.packedGroup 6 0x276c5ec8c5f12fa26042e186830f3a11fc55687610da2064c4c88e630e5e1cac27e87850c2e0e4442e414994560d5c54782c30c0240b43858d8720d2276c4f0863918b2317c49689c721a621745ea8149077e224c5578789155a3c3c555819f05ee01bc2de85c113021ad434586890a6e2c2a0a4c2c305ea0e641cb806f02923cda869c893155e19c4867ce11219e14bc45d50d19126413a834ca2b06ae2a3c161902d0e16361c84289db11262abc5e9867107fa0ffc5ec84850b3641a2787c76110a50f0e1e18f0ea19f216470887bd0a6e22ea866c81113b22c0c6b450cb8ec21b4269ac2c3078634d2816c35710262d54837470b86ae1c2a110c2211485403e1e3883d049e0e5a7e6c793201d38461ff83fd15c9330e1a78b3898d70b247e64b9b8be642b2598c2c9160f0fec359c1cd160d119629c8590833b06743a98b8c84432ad4515846504421acc1a4835706aa2cc454e8a59156228448038fcb151e217c31e8b9a977b30346f94b9b997e37ca598c46506aa0d5c1a4822105861acc1ff83fd153a29645588a11200e3f2c547863d0b3a37cc4f789e91196250c5e586110c26216c2ae80f915ca41748168aaa88cb28ac11082c30d660f1454e84651662244448d892b179627d41cc885f0c0a37ca598c465078a398c815819516622a7416183c507163da46f985370c8622f47e5885f0b4627f44fd88cb125a0e6407c868f11412cc64f48bcb1f96217a571ca9d15622b8c1e282c31be620444ed89d9125a2f2c1cc860510bd119654e83ff07f60ff452c8951100e0db42328a8f106217c47e58a7f0b462e6c55589df12222cc46614b9b9c2240b2232c2c3078a18f46f989ef122a0bd44ef807515561194508495195622e6c5588ae3078a398c0ca82c305ea40ac5589061153a0ff41ff838b1ed237cc29b8643117623045728905137619b45f98951209a40e43aa879118b52546496895093131e6c281422184422ad2025c145009603f20fbc28304f207da4a8c04500920e744c0827f2175088611086010d6628ac5478951118e0d241ab835513122962463c2c3078a2ef44f789e9122a24ac5e582f50732217442f8bd5023601143d08149118d2ef616183c51be620f429b8bbd1226047c093839905ea24544974951951e0fec52c895106ae0d544c4cab1200e28424a8c3fb14b20ff41ff8a8f05864314558880706da2efc4188ffd0be2284453f801104aa27bc4f4891512a22f2c81589df1e222aac81686e50ce22abc57284bf1176160c26b425585860f146f9883d0a6e09544898123024e3c4463580c892271924452898884ab066c8158255122607e2862cae3078a0b0c6f9883d218a432609390c797360bd2862c5370c92262c3858026977b0b0c5de5001a00201ea054c5ed0bce013c05450c38dca2efa860c6970da142fe3ca8ac2a17b066c17c50bb8e12089a85cc5110b2142de25286d2a1672a5c2d685d68087012402185e8a15b12942ea504d9cc640ac0ca8b0a91b3127c2ea48bf91d203f2385cb9b2099088655a82c30d660f1446c82210062166c33988bf10bd08868508a2b0c020b0c1e2870b04e642b41a4835514b22844403859b0f4221744fe89fb1196303449686831be620f41cc83970c8a191c3998709043e08844528aad162223a439580fd0e5e01042b9800d05ba3a1401f50ad85860f143d090ad10b91c2e8508a2b0c020b0c1e2859b0e1622fe4fe89fb119630344968df3107a0e5c32286470e1205f412788c1120a089a385d0b3069229641e2885d17aa22fc01b88c511d224143858df3107a19143238d290ea62aac8288bbe8e170b0c4f789e9122a232c4958399072e05f438582270042066c07e90b580de0be2859c2c3078a42cc5ea90ad93fa27ec48a8c0d125a41bc8158df30732191485688e31a5142ce16183c5117e231447490b31be620f432286471a522ef6815824f177a2442859c2c313de27a448a892b215a0e62850ca2b05860f14558835720c22aac57889db13b230344968bcb107a0e5c42e87330e0a087c3c290a10e562ab2856c2c320de0bd403780fca1570be42e28195213124662d0806f0b89236635983ff07f60ff48558a2b14b224641aa88d89fcb2d2c46148d98b36284452c82c3078a1194555819f1fca191432390ad13de245465a88cb05f21a2c344806f113a236457280a90ce217a2856c83d0ea634a44628a11176a17dc53f84bb196d3f961618df31fca27ba48cc36d100e16e416183c5215a284403a82f51222246448d8be713ea20f4399859b1b4e171c341847f0d4a2aac36590b1906242be37585faa15b28ac1e284651556277c488891b19622f2c4fa8df3107a191432387531a5223142cd8c338ce230ca83dc5610bcd119640383c520f62efc53f90510dca166c55784bf08ca19143238cb7118a34a43a782a31d4d32de3388cb7191911962cd82c31be627bc4b68cb51b62232c6c085c30bce1b84232806f0ce240d2855ca2b07fa0ffc3008ab106ae2044854c35705860f144ed89d9181a317c4968df3107a4134731906f05ea14dc0ca806f0b7a34a445e88a11b4e238c47f869301fa429e113839c890b23142428ae48d671acc52150578c9e213442885ad20ad384670889fca14b1e2c52450a390a2213c3bb8b20890b34a4242889ca13b093c1ce505d8d161a2444e46b38d66) (ReplayFast.packedGroup 6 0x167487ec9cd17e543ee15c8456a1f3167430950f780a6024a87ac067218d43ce15c87e896ab01d468c8b5505e943c60ba824b044d38663c884bb1c31433e86789f0a1df05dc0d24d938b36364a5fdcbfb13d143b63208643201943ae49889f4a1d32f9c46650e789ba11b42554f6f9b6232d47b74e1d833e38725eecbdd0b8d43966a08c8f1b11438e1c7885ca1c32cec46150cf938e1ef2862c3fd21771e4c42e4c178eea305a85ac48d1a8142ae3c4885ca14f2314832c8b50029414e2c2802712cd41461df8454a0570d5c5f9501b80ea171a7b7c4bf1bb31b6c3f785e69b9b0f2441f4c49878e30de3a7883c83d331cc3a381e91719245e12c883c91b71d1441e48c787f62f4a0f5c1eb1485072634881c90db9182e61b89d88c0b11bc2c0c53b095515fe31885659fbe176a25ad09110050f0625f84d284ab22dc45e42218b36344a0f7c2c320a507ae0368ab4832b16742e14149896e435a054c5ad0c9e175a036c22102922254110814911222acc5158aaf00da02a46248a8f078a0b0c4fe89fb122a30344968df3107a0e641cb900f0c7a191432387330e6e1d1c10f8a9d114a23045568aab11d2241434b8b110e5e144486f819305f201bc2de80fd119600c40bec17d217502a61e282c3015206541a383550692284452c85f50ce2201c4198fcb0ce607ac4f789e9133624544958bcb07320e5c42e87930f1241445728aab1202067c3a383c120ba1aba0f5c3c51be620f431c84b4832b02a42dc88c701f318047e540a98b720f14161885f13fa27ec606892d1be620f48078399072e1d3408f89131a5203e430488cb02fa1a3c44c406d844205244488aaf156628ac1fd8a5906da01b454780a910b207bc50881eb13de27c44e38671122a2a3c12a8e1112da0fec52c8807078a0b0c2cd88cb032a2aac0e390d1151e166c70882c314fe42ac2e180770912403212ac6450c8e434480641eb878a07aa0f7c3c50586342c48d89f503d737cc41e86450c8e1d3c338900c815305241108891156637640544195833e42d482e40a985860f145158a8f032a342c50883fb14b2201c1ff8df3107a1914323874f0e8e22f48068aab11b61e4442d89fd196a071c53f84bb0151071e2fb89be832b0f14488891b179627d442d8df3107a1e4432286470e9e4032036c221029222441fd8a5906da201c1fe8aaf15660f1451582c3038e216486d81ef1be627bc4f889e9133624546d889c71256159450885f51f96434430086711c2201b40ca8aab033e1d1c82f8dcd05f1065648082c3139229fc25f86db0dc21a3c348868d03d6227411382f9008a0e72036d0d107f6296440383ff078a0b0c7af82f5172a2aac0ca89c914fe095425f86db0dc201b434790348acb21641fd8a59100e0b0c1aa8f111ebe40ac55589c914fe19c48068583218909561fe83ff1c22403439c906483df436c42c83fb14b2201c1e282c30c72095450885f50bae3f2c03384b5107a3a9c4f7891505ea07bc17c44b58e6e1d1c55684b51555095642c83fb14b2201c1aa8f5f1556272453f82550cda181432186411c22245c45d425580220d5442c85b9058609544f789f1122a271c788902b1226433c2bf85370f79071e0a485b9044222441fd8a5906da201c1fe8aaf15660f1451582c3186a27f44fd89ff122a30344968df3107a18e43a6874f0e6e1d1c5568aab139229fc0e38a110bea20cc82884b5153a190c8068d29097616044d488ff0aca1a4430590a6896b1a5c2d685d70baa200c04182dd1edd071e1fe83ff078a0b0c1aa901b1e222e5417a8e11122622f40ca80690b02228425a81c6a1bf1b3436886eb095131fe63f8df29a170d5468550dd98fe0bd286dc5ad1f9526a63cf84bd1352323286cc4a50bb1435e2d285e68783000402283c1044d4346151874f0f7d43163a687bca17b168c4c050a98b362602850c59b0bcd40b68258a62a0370d5469a902b117540662b485929b0f3e5c31a43c185860f0485e4d558be242b2571d02d0c5d05260a48ab092a31d643654149829228ac1ab89510c0235545478af121420ffc1fe90a892a325445714d558b720d5c30090c4829305244fe8c4b203628aa3cec6d10e17264439744ff89321c02140c5b505be200a0e3c8bb1a522b9444c879109fe15920a4c22102922acc5158ab1050235547e585ad0cca2acc327863101ea28ac1ab82c30ce619c43858d8713b627644968b030f3a29641fd8af31e260c8c190839f15ca02942f081c71202227480c89808f3b28441c582c30cca2acc1ab8d8713b6317c3ce85f314fe276465889e1169612fc86883f510b23aa4370836b1d451ce62c187390f7935563328d551f95435616e90d38d3e200a868cbd311262aba6aac0bb156216b432786311fbe175c2ed847f1a32276c62c8d551556418625285fe96b70b745ad4d5586ae418482f83bf1aa90a061408220a13b1e54562506980221352816c15d0c693f7e096805501253cde09685da922f0b0c1e082a32056245c48889c7125642743df479d8b5a193c2ea85d719fe18bc033812d00aa044c237853b05ea00ec1df851d0b832be442943c385860f0a0a4c22115662ac40a48281a1a2216a0a4ca8f14560b0c1108149153a19b43378fdf155640b43858d870b82276c31d8605125a22ec7088ae5050221722e0c59d14560d5c1618d87210a)) (q (ReplayFast.packedGroup 6 0x496609b816ea4af04c408a5255869a0b045fe4e4586ea391288cc55522312c26186831106fa06f2282c48f090e2c22235cba70982141423552538bd6157c2f44987971a261c929427b839609ec36e41f183e20312929c197161549463348c34a49f066416282f6a49b0da419d524ba4120cfa5f1c07517c54926379883498ff31fc5ca524782b202ca922c6691b112f8e2468be317b9356e0088d5aa487190c41f52418cde217a17dc1cb195901c61e6807105f548fe42b81eaa47b0a6443d51e983be0a648f4523b8b3a48e631e8ccca46f115422887df112d48c62d19230a46b0cf41a0841501652f760cf8bdd0fe22e3a919c577099548c633485e8a45f132c27a522d98ca161a915c1df067948a645a8012a44f1ccc31c8d02a44b108443d52238d0a1b72910c66910bd487e442887c99bf202466f521d8aee21fa90dc88b105d486634792178d22228290ac62f242715e439452118f5a19dc440520f91021f2c43e520d86d602ca905c891105d482614b81de9a6322346984f058d063c12903ccd3138948160a78caca40718e441d50cb8d2e432a900c2cd0b4226028ffc6850d5947f62a98586a3f7120458551f9814641c26afcd5f10fd47de1ef8310a3eb18f441f51f38b3a18f42e251f188460ed28f7c239077947b647781a4a3d7157c36d51e985221caa8f3c23908460ef28f2c0b91efe057c43e44bb8ce212ec2f351e3913a446a8f0c295077925c603a89711a4125d62ce8d210cd225d28efc1cd227d47760e684bf1df9476e44a86f1106947666328584a3af224c42751d588060c8c0a6885ea3a714cc41d4c37879630da8e8c403013e0c8a8e7c8131b2f365c2f551cd853207928e5cde71ac547262d685da92730f44452893899bb224c66e51c78d0a399a8e2c0ef02d602e28e1c981123e2ce28e0c645107546fe187842d062146f62ae91bb88c214028dcc927064946de3438adea36b1fe443c43cf914a24e41e751b38cf218ba8d8cda713b146be0e68351235b308c40851ab882246a61ec83b4a34f2d347e451a587a60ed26ddc7870d1a36ea8d1c28f057946861ac8b54a33f04a40928d80a33b1674687519b8e521cbc2bc82950f6d46661c08fb6a32f0e9c11e5195910e213a70cc6711c31464e157829ca3230f144f5518f83b6104c19d518d99ae20f28c5c4011e2621728c4c2390e55461e2d18adea30b303441d86a597b2260435285c2a3070d5c0cf86871af946060cf8d7ca2ff058c0ae83b8a2fb411c47681a2a2f71a24345889897bb067c2468b8f05ee1fbc5ee5179870e20c28bbc78b1d4d3d1e7a382f49b17166c03a8d8b1b2945d68748d209fab344c7ea8976a03313dc80c84faa2e71e148b8c88b10f1394e2088e52a2df1b7c0509034a2db24640d0819900ee45ae2478487161545a66d389e8a2cf166c8b2cd951666347a8b1c68d1c1945862b886349ebb09b47ae515f834235da8aec7650ec600ba8adc1cd0d1e0c9405288a0a2b30dfc8abc08f0619455601580290f01454e2f591519c6e1b7a8a7c4bf00221b7c64ecc9d09ad453623b85690995452e26084c315cd45261f783f1005d2e46427884d07de0fc45c85147909e2134366813d199545161f083e31d1e00bc2a4884ca27739cc3278851109a0f841f18549005d385e4c089769787042431a495597862a2c25f913b08fe201c53282c1068e0e141c18a1d146e028c0e68011064a255426a4bc397862afc89d847f100e29941608347094a2a6c2cd83850706287451b80a300ea07341928e170b8d450e2cd807512e2171a5e1d13b08fe201c1a383831785429e23684ca9bd327bc4cd86ac97871a143518a65058228dc0e6819f1786265c4d08b93160622c46f486dd064a07d425f84c31e26029c05190a6a2770e1489d51418146287289fc9a50db944ee3fc8823143a44ec4038a6501460b041a3913f12222c0c19281cd070628da89fc80714ca0b0441087f7068e0bdc0c986cf157e0e0c0cf8a36a27b0edc13083bca277019c03a85d9153544e61608685197207344cb8b9316061b7419283210296101a5e2c7bd178a204289bc27d02f2089278dcc4307760a4c78d5135836e1b32884c6830ffa442435650e18d0e438470e51338fe20bca898c421076944be87086aca25b06dc895c7650ec60c2c1879129827200ba584c199161144861e58e2d8ea620f24d1c68b058a26020f4c7470d0a1e2c0f4885d10b6053c4d191210db639ac71689a51b6214cc62c8c0d138a2e3441e87bd0252095c6948c65118944863c581e910ba268c42d86850e8e44844e289c3133630345c686ad107620f4893c5330252095c88f512586ce0cf2890c78b03d2216c2af84bf10ba268c0a786850e8e1ef4462896322421ab459d89f11076448e2978584a243157c296858483d31e2c342874713fa27ec4ff899b1b6230344e38b8d0d5a31cc0f4883b107a1efc12b853304ee04a4775490b92160a9288fc8bb2235268e3c58747050609e463989a30f7d44761bb8ca2a237157c88cc14f15c9445e1918283064912de2d284b70bd5445603482c705e9430e44a90c2a227175c2ec813d18412e0e7e08b82a2231bbc00c84f696271a34589510f8d8a1b1c2a64fa98ffe3ea2886c66d1919442e2d186691a25442623f85d4a20f1dac42651058cda216a881c671191944063348a9ea1ff) (ReplayFast.packedGroup 6 0x3dce7b98a20a7f718dc317813102254fe623a84caa7ef00a433153f594e61d1c53753f380b6044a943d28714914fc6547863d15394fbe11a83b4a7db4fa431b862f02624fae2a18662a7d3159c29c8592a7cf340431b862f27cb04c42a38662a7c73f946ea53e183b60cf29efc59b1cce1fd426184c1124e38529eec16127954f6e21393d6a7b31eb443c53d78f5e21ea9eac29b0f694f4e26593d189ee13e42a084aea79f006410e53cd8032086a9e5c299007d4f2617393c6a59f079c91f406d85ce01b28afc69d259d362e1608d8a8f671d048af47b1825a00ba32fc7b1007a1eca32dc65b0056197a49dc3cd12754f1e0f381ea80db215c03652cf8a0e4b3a8c0c3572301362e1a58d8a9ec711cc7b152c38d0e4b0a7d5c5791f5535ae3468d6aa57b1a7c95e518f86d2463a898c2db22612556402895482fb093c0be50178d32405a84ac29121294b7635e92dca32f06348cb5265830249929e2c4f70ad213ea923c05b248d4f0e0418064a78313d400584caa77f202440153bd900e4eee1b981c6a7731a3c26086daa76f12942ed537d86c24df29dac2c913994ece00381b11d0d4ec61708802a29f0734346914ea75f0fa48eb53ad97b236429d5c06905ed481e90387bca75326441da53a78606200a9d2c80905b6108419e53a3800e024a9d0c2d31d0e325c003924aa73f0024089539d8dca2e829cdc3c51e8d4e6603a834b05e94e5e047939586f60c3a9c9c6391a094e461e2883ca71f06dc9c6c37506154e2e12b825303e54e262f18d94a70f46e44d65385911620b27f3c8951fcd4e0e402888b1ff94e062cd8d02a6ff17dc37e537d882e0cf29bdc68522da1aba9bcc18103794dde1ef8852973b2e7427953758be6175a9b9c06706254dc611d872a9e132f6462c8f08a6df076419e536d86f617cc0478f34a2731d1c89c536b8f4622349b4c41110f54d8e0039362921f243c152536787d2221c42853658bfa13ca9b1c17f1d0d3c2678485c2a6c30b0419241738d1605cc357535f882e33da9aec6870e6a35fa9adc3d910a54d663d0885d0506488a716c3c71c594d5e0c98d7e9333203c4cc89daa4df49bc4074f3985823ce29aacffd18c2024a9a9c00901254d466f0885ca69f06f4185534d85a644929a5c73d0d0e35343579349877e064c185534782fe06f29a2c74b1a514d0e4d386dca68327f465a9070a67f207c2ea533d8eb621325a3c733168d3dbe42d8f6f13f94cee16082f4a673044467f53378c86190445d4f63893e3d8a4e0c733138134563328d14a66b217c999c14b0bd14cc63398ae4a65f30dc4af48a9915225da996c647107d4cae32284890b853fc619f8ff106754ca62cd8ccca64f1b2c368820d0e0145be8c28492929b12fc8b7894ca64b061c1de53238b66200a990c7930802217298fc8cf132619d298ec0a10ce617a283dc56320f530ce6588bcb18652d062da8b40a63706c418853198f422172305c80f0cd2182a98bc47f0d95333e4fe89fb12da30342e1883b08fe333a63ecc7d23e54bbe97789daa62b15542b187bca627146431753118d0a3472987c47110054c36346870ea6171e2c6374c97861e014c7434b5586b22d5403a8c96a613016c3185307912623f2982c47909954c0e42693018866214a97fc34504120cfa97ec80f16ae1ac297dc44304254be608883baa5ef1cf435752f58ffe1fdc1b4833ea5e7020c2ff4d098e8e3422978c89110994bbe60692ed8c7a20ea975c59b1c1d4ba623984aea5cf044431a52e5897e39aa971c47309554b861a48e70a5bf31644bb52dd88e649f296dc2c91fc94b662d18fed2441017e02f805d10054b5e1c080f0a5ab03cc078805301714b4e04785d6a5a313e485384fa91eb00dc47a81d4a59f1d8c24e87290aee11f2966c40b259604b457a52cb86c20c32964c2bb0fc94b1e40386f3258b0dc44174ec587be3b12961c7350e19178e3f985e28b032b742c052c194a229e47268a70a497492c1a052bf827633c40048094a57b08ec39752b5861e0c2c09c92b4a5770b5418592b987b60f7401752b785ae1a6c187830b0d9a1b3c09c8549256b09bc01752b385c24ac6171800ca55f108c11c87af11021fdc39552ad84720ed414d872aa17709e485d52ab907620fc3a683c91a514aa63fd83b7077a04f4130802ea2df2e4c6588dd90bce17b43cf87ef0b4a169c8b74dd9972632c46ec52a78bf6280600d84f492c3258450052a58d361b42821c54b027a00ba2d4c5a920854a8e0958114a543167456f529f95f20fc4428529d8bb61b241884d5d8ea2357294cc8952532115494dc169005d4a6644a92978572114a49dc3c50796101449d8d28a52b1a6434d800ca527224c15d87eca523009c4de8754a51f1a9c899528d90222d5c6a051618b5a458467f528b80be3e028e3c2c1238d48d640087f92469453627d914d09ed4a2609c8092a50f1e1c523528589d233c2941c30f00b23a1a86bc45f21ad4a065218a5924aa2ac293fc13d02620ee289cc349227145b68b68d80a4fb1524255527b8f0e407a93cc80f13c22d2c7ad5277811a17fa93ac66910b549ce3439008a4e317cc049526f93b631648ff526d8be603aa935c53b0a35465e1309196a4d304bc0895267848a09c2932c25f0479498e2468ccca4c30fa409b8850a4bf19a471a525d8ee6213a92dc13308ad)))) (q (q (q (ReplayFast.packedGroup 6 0x55ec55795831f2a56460f48aaaab1f07640c8558d8822340400592bd0cbe55aaac5c8030816202aac4c80b1005561eac195858d5a2aaaac1cb3b13c256064078ab0aaff0c2c188837b012955f634392fcaaf72b2c5698ac521ca2af2a55d5790a1252aaabcc633074a214aabbcacb159e2a2493c8ac4aaeb0b043595573858236eaab8c00b095214ec2a0956f898e15eaab6c91f13b6203c5308f39143155ae31785ad095e12b42a084dd0af555a608481390775559e12d895eaacb152c3945563805e14447d6556185aa1cac3ae8f212abf4ae4a1c555d82be05641de555b82b2016c05c4bad897e166c2698bad11995566015802d07e5555e0798f57003d2eee5dd9222a62716cc9895555836e0dd4189555383961e6436e53e38d1a4f8aaa8c7471afd553e157954d88261162aa5cb2107d619544a0840b021e114c22b836b02dd49761f7925ca3ef0b548fb554992ee247c9c455478b5a45847378634aa8b53b418850f5a1ea176aaa1c64f0b5a428c4268761182e04bc09c91610c6a39bc2ed5541892a13d429c847caa7f00bc5c294dcaa7b00e401d87b4aa77151c5c2553985a2369aa9bc7ff061d400e0d983128813053c98a8037127e102207bc0f7200554d668084f4aa67057416d83bd0ac2098411f50eb878a4e448758398aa630b74006552f976e54b642883ed182d54ae1b5833aaa530f14781552782de1162a92c01d0425548e0ed8344aa43066444c551f885200faa8ec5d91eda024aa8dc1db067554662ed80cf0ba9545e1578212aa2b02bc19d551388160edaa88c2b92a1f3edc22b550d851a1fa25b6c57902c62db203ec899090201f2a85c2b5048154262b684f2aa0f1054a82c413007d540e47788bcaa031464a2c54ff87ce05baa7ec639211553ee3d594baa3fb13548fe84d8a9f31eb444054f785a60d8c9f04c559d0e025401481bc818b0d6c008881718aa03125d9c35b00222ecaa7ac265057953ce0d8830ea21f0c3c18689d3221e2e12a78c1b9256a1b42a77c421110153b616c94eb85ae0032a74c59b1ccd539e55b8ab9153e2a4455f859d0f16458aa72c54b1122539422b8453026e0e1401782631d7e0ee2a72c54b04d200bc098927f076e0a2417082bd0eb608fa77ac38308a6115415a8ef4a9c71cb4394818f047953861b58c2aa9bf106c43d501f8f2a407a6cbc59b1b2e203aa6ec08b0619185e31e8616a9b71f7c3e98270a9af535c31854d98b5a33fca6bc62f02125356288802ea9a72484465868f1c294dfe3fe8731132a4252663ccc726fe3322a68c3e11e39533e91a81d900195336427884d0cae4522a65c261048153261f487fb0616213c47e826d0a961df2a63c1ab0d9d53163ca88ab1ac5530e4488fe2a98306a418554bf90a221343b89148a97b06c4368533793fa27ec4d888cb220b0e4c38750ed93b627646068bcb218a4cdc8768791220943b61ff8c4921da2314955533793b22f2c86289db181a312442f8bd50cde23145729337255552ee3d4803ea97308dc01f54b38cfa22027d9c1d90e01172e2e583ef07e23eca2e5c801062252cc2e58c1710a552de1dd815b022952d6206803ea96720040488310a9631ed444054af87ae52b61ea802ea957214ca54c3e3294f0f8401754a590a221341f18c169f671ff40178c171f65528e01d8f8ca94310441da549f88160cf2a4ec4bf1ccd526e11783b4a93321ec43e8295292f15e401f54958f4a1e9c01f54938f4a00faa48c08326e9523e12d83cea4af0eec1da815b24ad52362cf85a115d1522e17982f70d62049429a88bca9131944326802ea90f20042d785b1061e52160d4800ca907023c09a813722ae20042eb548186ca51aa97bc68725ed51fe13581c0a8fb4524427947b84da0c42a3cc679007d51de43d93cb068951d6747877ea8e706dc89a86cf0a924ad2a38cb931606354c3f88324a8df073452c546d8fee1fe47ae4dd59baa2d34191546b9706455aa34c26f04da0c4aa33c08b06ee3de2a32caf90e55518e2d9802f164214343174f2382624fca631c423076a0a54440456182c63c8a13dc349039a1a140cf86b1132e26845c98b031162246c91186df06420c9413d81f305e60bdc2b0814b04a604944628c62a8c3002400384af005a0702a2fc68525f951764308db32445516e3268634a8b31cbc39482950479514e39494530e59515e3fb88730e5151563d18fad0e5a21eca29c69f28a30a4c11e544f8ca61954a26d1491e3d4a7e94f884ca89704ec186544991223a627aec4a5215a1b2c3678f6d1eb939464028e50a4930e0c44a9248a88f12fc7ad8e379c6e17b2a22c00b0a2a08faa21c1030c6151060d58fb0a87f0b84006543d801202ca9f9c15927e550ee39b8a46a87304241dd5435a86a2922a1bc6f5279950d652281e9149950ce1a98a38a86310a4213803ea85f07340e881a2a85b1a34386542b8b06122c2695429a26e23fc6945427803217f2a12c7a910f1508e20d9421883200fa8d8c59b059246c2a0fc15f00c95076399857d0fc5506e1c38f3488cb159c232541993f62bcaa0bc7250c6d50561fd82c90651504e4c089fb10c550466ee8d10a81f09ac1da540d897e39ae3ca8e6aa8171e54523540986da0cf2a03c48d25c9501651d82c91471500e29e851ca80345a441d53ff94e629bc511913914a14ff6537819f1445) (ReplayFast.packedGroup 6 0x34cc50b527ba6861b1c34d8b63007a00ec005800708fe575421582dd2b5e437c1b6802b005a044c31986650af21ca41208191038a4bc437586ed0dca56acaf2830b03d6299c53895dd24f557961fa955929e6019c55a885f13fa25b460f95dba98a2a4aad7cb63268600ec01e95d508561a6c1fa95af2bb615e43949598abc72fc442955e1970a577e1b0830aabbb166c53455d985ba002c2548fb32bb1576e16e86c7007a00ec005800708fe18cc089802b005204b4097812b09520c4426e84e70dde15ec15e878510a6225c55a845b068e0dac557885d17a627f454b8a4b143225b469955d9832200b412055af80762d8c01e95d508560b749a186c70d36002c00383f50dce12a4015802d022618cc31a86650af21664ab18ab50482217c0c889fd038a56baaead3430d8e1a6c5b1803d0076002c00386772b3e18bc0898801005600a425484dd09ce1bbc2bd87ad0482064420b81e2a6872d8c01e803b0016001c1fa847f095e3404256802b005a13a4089959f08564d0c37886330cca15e4a298bb520222244ad4cab31eee2ad442f89fd133656129a1cb6300763404003800b095e00ac089959f005a0fd49a186330af2514cacc559f8cee18ca9a1c4af005a00ac68083f508fe56fc31986350cca15e43fe956319da572a6c7c6652b952d8e01e82e116c64d0c8b085ad0762363c34d86c70dd2567a6c7d34322c20e9442985ad16c60b8400583f508fe363c37886f3095600b429d92bd2b7e18bc33295a9032606140e1880322b2201caea95d7aba640444cd8db10d62573aaeaca8b146e2b1c5698abf14ca287425f8f93039a028c1a79471132d56a62d6862f0cca4af437986f122c20e94429838b007a0fd4ad487f708163b0c44a827b1ffa17b62f691412ba727f442f5141933636c4ae895ce8bdb17b48a08a64aba3404496f55cf956e2a04ae6c4bf1ad54b7e3588f93148e067c51745ed95162b4c25f8f9525be17b26c7d34322c20e9442983f508fe10446c786650ae24af4ae5d56b211a56caae4cac315763e4c56755c7886e10d43f455c586ee455a6c7cb63268645841d2841102120ec42d6862f0a12363aae1c73d2301363e01782e108160ae44058d8f04e156ce5618abb159e41146478f92aad72b44569880f16ae3e52a55c89f10b942fe80895c3113e4bf485f534396c6002c9a186f10dca12b29a1cb63268655aca55866507ea569e55a885f2ae327f46259580a9572d8c9a1800b0dce12a429d86e90d8e1a6c170803d0c660ec4a55556b8dce19dc3d49570a6872d8c170800b08fe12bc68084ad005600b495e86f52b661ff4adf93430c5255ac0e1818107a60eeaab5c66505c20e2c01e800707ea55ac429945d0816569aab5c2e1074652ae0c8840b03c54d0e0058b631a0256fc23f84af005612b437a95b30ffa4af480883f5295618ccab583b1074a1e149a181932b7a570e42e89fd1336312cae0c6b1101e2aea9a1d01105c2001c1fa945d032207149a1958dab1a2b4aadfc6770f5255aaad9d2bd0c6a18bc1d286650cee56caadecad125fa2afaad9c2e10716001c1fa88530816569c4058d8f28b9569e808827b2b1a217c4fe899b1896203c5618f93157556564018191066a202aac6cad1146e2afc7cf9181149d5176188911d01292d8e170803d2b1a2d8c8b085ad0762517434d86c70dda569c401545d85c256345b185ad22c20e944298109076210441c5800707ea11fcad986650ae24af4adc84e909da1bdc25085d7005e56540c98185035a200c403827b28ba3ddcad08c3513fa266c35a8ab7145a296c0e694c4ab7356e455955bb86fa5302adcd0111eee39ac55a8c3513fa266c6d886ad2b6f2adc7ad8a80ab6b0df41854e6b9eee2b345608ab92b5a39aaad9c2e12b1a2d8c2d69161074a214c08483b108220e2c00580070c5e1424255802f09d213b437b85d72b2a06140d68803100e56c213dcabd146a298c52682c104f551765668ac114622ae452f8795039a5172ad8caaf15665644ad0ca37157e293c89c8a64ab2b00ec13884350872102c76192d501252d8eac68411007a002cad0869b0dd61b1c37684a92b2a00ac29d92bd2b5216643fc8b62ab471b8425f8a8296c7199437586ed003e001c5b195a310561bac170854f07ea56c455a885f13fa32d46d885e90bce02641a08a59014e029425f84c115d2358c5415163959a2b04ad6879522c556c637583f5038a2ad442f89fd2b5f32d42f384bf298a2a0aad5cacd298a2b025b1c3f52b56217c4fe8cb50bd2102c5b155ad897e2a12ad5ca8b159a49ec56355a985c218d440183b12b4f201cad2c1e303215686ac68411001611fc2578d01095a150495e84dd0dee565cad08f591565568680886652b4140463429010ab47102c7bf8ec3070a025c07755a19eee0fd42058ab510be27f44cd8db10d5a2adc5168e4d14b5567e0c881e3066a200aacecad3298a2b12acdcc3515695636ac686c72b36458425284a707620e94084802f04e20ad4380559b88220fd4acd8571257a5662acdc41107ea565426e84e72b2e145cacccaaf1562203c4ec8bcb156a3df442e5597a57a197c2bd55958822002c25495710a764af432f558dab1a45841d2810907621be4250802f0df6069c15a8270ab27203c4ed89d918b22f2c61a8f94ab1b104423f8d01257a5634332935b2b07)) (q (ReplayFast.packedGroup 6 0xe2c68095952c660fd423f86f10de612b4258801f0b6600fc239802d0c6a18bc2bc81bd075e199498087e90872102c76195c72ab63b8413d80e90bd9599e88783f508fe363cb32cd0116822c8c3174b5796ae3e4ab2fc1cd1625584e2068e7eab93584c7ca885f13fa312c40895c8a60320644014e7f9a025654b198b6308fe4c0473f910f007e2c9431786650af2597c978965187ea5942b31c2d31975597e4498e49085e2152887cd012b2a597273fcd012b2a58cc1fa847f2cbe10acb318e7f2b262c943178d8f06da1bc437b8ab32c120b4c88756639a0259865928634acbf3404b2ec03f2cb719dc592862eacb312fca74557b88fe363a980d57b2602339ab2bd26910a559468088b15ac5e217c4fe899b1896203c55d8ac3162a2b22b17cad119b62afc5638d41159955ee01c8d0116c62c9431a8e7f0c5e19941fa847f2ca21064209957b0dee58baabdc3f508fe55eaac9c0552bc955ee332957b2b66423433295931599595616496538b3636eaac2d0111562203c4ed8c592b09594601c828d053600f4b1987e910de1a02b27c5b5001956a680895a8ab0b59247bb9584ac9b2accb25c1e9155d592655e8ac5162a2b2ab23cf77107959160f48ac8ac8755acb1dcc6d2c4d3e567ca8ad29cff12b425880091cfd58ce2738541096142fe0c992fc9cab137423684ac96c739545b190bf2c6e52d2b07c1ad04e149ee37887e90a8212aa72acb63217e58dc01f828d05260a6c2d696330d361b1c25284a70e56583c73795470c5e49ec07a812f0256214cb1d88251ca959065448ac51596286ca238a62ac7f28c45428a5f23ba285ab1dcc69007e0a4c34d819105360b5c15f872b2c761a02a23c0a3288d58f640789db13b224b45e5885f14f2327c527563b851a0a6c1fa886f0b221fa4abbd5f72aed58e65448ac524f22b2aafbd5f714e62b24524880f2106327ab1bc16302b633fab07c5ad000e583caa3562d9eee58b455e5635907a29bc1e28a44ac6758cc34f961eac6700e485f85ad0016001caa381132bca00acb08d5fb095542fe5b1800b2c2242fc34d86c72c3258cc01f810f02c618cc7378511047612a439586e70f6d58ce17082972c6308d40c856198846109401f50bfac222d8c005847f1a0212b4b0c90beac5f4044b0b962910be27f44cd86ad1eee58b65628735159558660b194b4ac0340444ed89d918b22f2c358889f10c155e655f8ac72afa2b4285fd2bd05c20fd4abc86330c5e043c1d887fd007e31a4211841d0322064c85f86f70de2585c80896290d6258644cb9601158958a65168ab714b658968228db31c9958663588997179607a48228ac0ac2f28dc5698ac7159a29947ca81cd132e2e4c58956118016001cb0887fd0d7212bc680802b1b0e18bab08cb632c2211fcb0b86c70dde128c37586e72c3239bcb0f803f02c6587c01f815b02aa0fd43188599100258943db872b046200bc20a8ab52c4e27f44b68c4b2c5258ae0f58fd114e958a65c2830b027e0d1c03388170b8e2a5ab13d04f10b95896b0f9623883600fab10ca7514d24684504561f85360a4c395561987ea49ecb0c866502c600fc634829303220afc16b82dd08325876b0d885f13fa312c7e88a33259e29d2b0dca3715a2293c1ab8a3715a21acc53256198c66040c01f8c6905260644400862eac2f2d8c00584af1a0256540158007022618cca108680ac2b265c5e5959aa17f4044ad992fd217d56cead98ad0a17f42fc55f5613932e2cec5e589e110be20445685611801612b4254869b0d8e00ac29d927ba4f656560b1815b0c6549ee003803f18d2044c1498635100206425b1cb6324f65654274803b0b5a001c8b0960fabca175aae1c06d14ee288c53795c314e15836b01960983d629e4affca6f03d229caaf2c12d0225565601d8b63007a579421582dd24f616b400395ff0d361b1c25395e12c1215c42bc87292c164584aca811300520902b05c6ed2c0d58262d68f4f0b5a00ec01e842b0d360b7400391611006044c403802904825652b03c1eb14d958162b987e8ac0707ac53b550b85ba1c047d983690322542c109560197964112affc03b16c649ec0058007095600ac0899160abfb34bc54555d783d628ec53c93fd2bad579693d85ad16c600f401d80070cee2bdc31791610a1215cc07a8113005204b4097812b0482214caf295fb89d2175aaf8cabd2be22b2aafcc2c3193d57c66a08ac4abcb16b4005847f09561a6c36385d72bca57c4402882510f157c61fa87012be20afc3fd82d7031221e421d84370426003caf98ab32bef56044ed89e1125a2d2cafa8c9f14ce3d6c53855f5948e3d6c51e55f395922a14668c4bf19a157c6401819110d20824102845aabcb1a6c37493430ff6223443c53439006064440481e2a4f72d8c01e803b00160fd423f93430d361b1c93d84fd0a12145c2b9857121be12a427484ed0dde1b9cacc8bb72bc957b634686dcabcb001c20b80b903c657acaf28801057e1fec16b863110f23b8421b80ef2bda1fbcaf7859b15262a5c5138a550f0e46baaf7c59b152957b6558880f13b62f644c08eaf16a2171aaf2c0070322087c120802904c2044c31891b5086e10f496a830b2bc957ae5678acb158a28d453195e98f0e579e34691aeabcb2ac440789db17b226c4ad78aad0d1a1cdc38955d5a8de28aaad7ca951492) (ReplayFast.packedGroup 6 0x2bdc01f56d1a1e600ba2c0c5812da212aab6cc5ad0c5e18c430295932bf55b5e5b185ed2da658dc2d6803d053621a42c084e90bae564c67f84190d01591655d8ad12c8a2b3ab6aca5b06a6284ab69cd012b2a21a401f8b250c5e3eac2bc92e92da300b4a294c1f805a5162434c29b1f8e514a2f6cb630bda21a460f96cf893e551cb66c1110019307e2f6886907ea307c37286ed0822102c55a96cbac4e5b264fe96bb9b625a82b43d65f260736cc8224c1f96c617b4363886926065a1c1fa8c1f08165b1c33292e71eee00342d9849d0c6a0ec41d28109075e51740178271056a2ac4b5d8ab4ad8f2d04591965d96823ddc3175303807a0a4c1468b251cde401431a800d074a042424e9698a5cf00fc2b890058b6a4b9a60fc4231656108cb438b411eee5972434d3030bda1b1c5b18869183e127c2539005001a5a5cb05552994ea2b0c5678ac92a52292ab61cad12cf22042802c5ed183e21a480296bd894a5ade1fa966dad2658ecb0ecac7151649e456650058bda307c253849f10d21b1c5b183f50dd24014006966d0cca5874b4bcb851b9f0b646e7566dad0e59b4215500590d217b43748c1f094e129436383f5200a19945c1968110be27f462583f520d3203cb494b8385a60d845c1830aa00b2d8c20982450bda307c25385ad0d8e18bcaa38e6f0ae6159c7bb8107005e43cc15c843304e139fe5418a2f20d2285260fc8692d0e17b436386b916c60fd4802842b007a2c9473796b70dca1bb43758c1f0ff618d407a9593237e5af260fce7f183e5a2eb6096c2983f1994b43842b007a39bc59283f508fe0de4b5c8b85093a003416c91bf00ce0204b45969710be27f44b68c1ead8b2b145318e4d146939fe5928e7e9cbb0d2472e56c394f22b1c54d8acd146e293c53282c32ca55af6b5e96c1acaa2e0403696bf94e257745288a231b7629cab2aca49147628e45238a3f2caa287ab5eca7915a6293cb4690eb858643aab5bc869200a202cb5b557793b627646068bcb10be29e4abb8ad2ad773f4c42f561dac3a07ac5c08a3aad6f2d8c2f68869200a5adcb43967ea03f166c80f514f95862a1c5198a61229e2862b5cc3132b2618d2b5bcb250d7239fab59c0d504254b069608a22ac7b29e453282c92c35401643496870bda1b1c1fa90050ff2201c19696b32c7a5abc31a80f52b2659f43329693101e276c4ec892d1796217c53c8ad32bf2293ab59c62f2d5e58f637396b0a00b104c43485ed0d8e2d8cb1e86ed03be582c1b68b9905a60c2c9d0967d0866033c802563d90d258f4b58569594ea2b449678a32ac7b11fc2f686c710d25acc5b196950d721b9c3748b252d5e19941fa8803057e18d407a81eb2d2658f453b56958cca0fd4169950706c20c2c2bc856b2cfa0efc217843300ce1fa4558969515325ad62cd896aad2b5a5440756b396c62c942f686b916c639fab58c3f52b315abe29d846f09515ab65698acf1596293450d835917a55aae3c58a72ad5357841b0853b2cfa564c319569f93b627646068bcb10ba29e4abbcac7159a54a45274869ad0e17b43638b6307ea11fc20b8419048a5a7c2d684a5094e551c07a95932d521fec439880510ea21a45c381e50c5e39bc2b38f77020e00bc8798701056a09c421682132aee003c5c095f3149628f493c8a46ad535a1cac984170bda1b1c35c8b631cfe200c33b887700c2584c1728b8506265554ae383790e015a7e20c84170d722c94b4f880510ea18bc29d846f09521bbc37396a795625a9640796a393c22d2cb50caaf155a2964b2f8a2aad3f5a1c5948e7ead3b1a34b4dd0e91b215a66138802ead2f2b1c5458acd097e166c34687871c195a564ed89d9181a2f2c41e885f2d1941a625f9068ad272b445618a87208a12fcb48cdb31ad55a3e538873714e55a36563873715995a2e5498a5514f62834a238a94ad1357746ca8a08ad0f00ec7379594ad0b1a347f69044ad071a346bd568183d629e273fc8030c6218bc0308f768bdb2d8c1fa85ed0b5a58dc73f954702220e9408483af10a63ddc31784112af659be332847f0d0200342bc856b092e126c239802f260243ccadc56118f2a218aae5c3f508fe572a7bbc46f001939fe98185ed2c6e2d8cb088e7f1eee10acb3796371eee59fe21595d7807a1a027bbcf770cca11fcaeb84e92b7159f6169830eacef4ff451d4f77ac6e0fd423f90112c860db4b3b84e915663ddc55a962713fa266c6d886ad2b9d59de40385ad2cee175c2378605001a1bdc16f80532495590eb2195b2acef16b4b3b8632acf72aec5618acf150e503639e940c9b6f36dc431567994ca0d345275677ab26175ab39c36113a539feb0885ed2c6e39fc215803d0d0259baaebd6370b5a59ca73fd6110bda58dc1fa847f1cfe1994b3b84e90ba21a042bc856b2b8e572c37988950fd20ae42178f792bad59de33295cb2ceb22545da56738bae59c6ac99546acdf17b4b36c5ad007a39bc317566b80b602ca8c1c1eb14e229bc53b8a75144628ec39e9182ac2317b4aa3815b2c2259a633b9420accf2a0452d8ab7288e284a946ca7114de29d49468a72accb0dec186561389ce15042c856118bda39feaa3815b2b2616b4317853b08de58422f6ce7f26b617b2887c1bf04e117b6b098e7f16c60fd423f910f0bda599433295a89c83201c72045ed96c639fcb099667221e))) (q (q (ReplayFast.packedGroup 6 0x5aacb89c13b0cc5578616995e0adfb064400656ab8cbe104c20a96ab0c425bcab55c63907ea12d4848832d066e46fc07796ab2d295ab65348a9b00da28fab55d6ad101e276cb4f8c0d250e20ec6f996ab2d195bce2bd803e90df482443756e19696597a904c88719d52fd65fa8d9090df151c86f886e9ad320fc6b489eea17f0d94b3e486f8a8e18e423f8663156204ec098813d082e57ac40789db17b2303441f886f0622200416b82d91c673ddc31b486f9b2259541e28a6890d30b648df432b8b0238cc85f81630c3a21a4195949715b90cae7198581217e18744348163241252247a6864f0ba6187c30d854708fe12ac27684e710de5b84340842b001a15e4848872d00ca499412e832b06665a5c109960cadc3058c594486f82c63d3437886f510de1a042158fab21221a0cb3981eb14de29d4b3b92fc90df21bc43b90f2a413151c67792e900165b8285fce330b02151c873847f217e13a427684e72de616b432885d30c9e522424b97172e264824b7e86f72e2a00ec01c815f02b65ba4839800d00ca0b64b065715a91216b4215829b2c3e41cc3fb9715070a3ff421e92d4adfb193ca4485ad0c720fd4b7e803b0072057c0ad9721001a019416c971b101e55e655d86852af15c6e55989d91796276c606883b2c4e4fd47b08accadfb193ca4485ad0c720fd4215829b052e0a34b0f90730d065c5437d83812e35541697e8abca4135c64b7e86f7100e541414d96e91e9a145c848836d241218dc9f98340aa0b3ceca825719807600e4b8c97218f6e41cab7ec8970c725bf43c2829b007e145c37d8637056a0da49f980ef1d7e116c135826104261cbc0e286831846203cabc4f4d846200fc34f8f4cadfb18e41fa8f3b20e65bf4634828d2c3e21a400686830ffe189437d806506565c6e10981932b7a58ecabc5713a91216b437886f52e36202cb9087a70856056c31b87212e26581ab90d48920e6571c00689d52e3f07ac5378a752cee517ab8ad71508555c6eb8d87a70f4a105401f571d85a659cab8dcf3b20e65414b8cc15f02b6003416f8064ae2f160471990bf09ce151c873841b08322c5e58b96fcae2b587c434800d016e1ffc3128064ae273dacb85cf8700195c16032800cadfb3cec01f55cb911a43caadcc6b31445433653b8a63159e433451a4d699242312c4088a75146635a453050bf8a8e5c142584e338b0218e41fa847f1c66174c2e6864f29125bf485f866502c6572c340803d0ad615e421596f906da2ed421995b9092e1bdc848830d2e1556e623f95b8ae232e141865707970a0c4aae5d0bf0cca5bf42c08e330c9e572aa86c29b2a1942feb7e85811c66522432785d30a8e18e41fa847f217e5c1c24b86f72e160de45c289d52e1f0c4cb86c1ad00195c2e0f58a7114de29dc39e94aaa17f160471996fd0c9e0fd423f96431c665c1c24b96fd0b0216b432790bf0ba61bd48c1970b2c0210aab85c547170a42449655709970a4b2ab83c5810a8e38ccb82c5ad0c0a5c1425550bf8b0238cc2d6803d1cde42fcb82c0092ca15c0ea558ab2adf3225487950bf8b0238cc01e96131cde00e42a385ad0ca21734b7e94890c9e18e423f84ab217e1bc437b96f92e06208431b811313aa5832b81cc612c195be61468293086610dc138960d035a275400650bf85260a6c20990112ad60fd4b7c86f521e656ccb148433217e536ab80c03d08555bf6b1b8e330b5a1604b7e80092dff11bcb2856fd9c6616b4b0085812912193c328854708fe12ac27384192cd25bf4402888b10f215cc31b8dcb02255bf631c96f72df74044b7cd57919aa2d8eb168b62adef22343d490f2acd3580401f56518bda18dab00c03b02b639bc31b557995762b3c6848ac89c6716042a3847f1a0258cc67792e9096200242d984e90bda59a431b81631c6655e4340803d085622445da55799c66058c3328b212af200fc2bc96512b830ae4724557996421994808828d05260fd45f88271032655e4b00885f13fa266cae04e338b66002c004886f10ea19dca18884f229238cab7aca9126522aea4cfc99f16762f9c4f096eb901e364454b56698b02151c2588cef1a0218e41fa847f2cd25bd46c786f12dd62acab7ac5812de7340467780090bda5bbe2d98636add758b4a55d01129555b5e54c9329159d52ae41d89ef13d2266c5e58f950d5a52aab34c0090bda16cc31b963782c659a25b1cc59181a20ecb2445ed8262056c089458196c617b42c096d70d72587cb75849f2c6e5b94973800cadd717b4b6b86b92c3e16045b196ef02c64b9cb7596f189320032b75d6ef02c616042f696d70d72587cb5796eaadbf4ae418856d7adae58dc2c096ef2de24b9c2f68b632dbe18145b696e6ade310342c055a1ab422b32b77c5810bda2d8cb76d3132dcb2d0400656d78b0217b45b18d012b2a4014b6b96e52dd7525cb7356e98de21edab73c7290e5a1ff41d88634adcb0a6c56e800cadaf18bc31987fd07621cba0a2c14512bd16062f685810d72587c5b196d72dc7058cb70cfab007d5b760b1803eadaf17b42c086b92c3e2d8c98996d3001a3d3e2da8f4f007d5b4e0ad800d0b6a18c260fd6af183e12a22c0d6d716c617b4b6996370b5a5b64b6e8009007e45842bc95932bf61602b6ecb630bda5b4cb1b85ad2dba5b7e24b800cadbb181431a8113005600a49719458adb7) (ReplayFast.packedGroup 6 0x1294b58973b2c76341ab12c58110d20cd432785472aea586c44b94890ba60cdc19583f508fe12ac276840f08160f5415a964304665ac413887ff041a0eec22d955b01de49626fccabf159a37e4569561b8dd21bd42554d07958e2b345688d0715a555d6aba88692c365892b00c1632c015896aba86faac37129438055758b0221a419a94890ba60cac2a383f52e821b1cb6f840b07aa0ae413882332c3655d45618a332c4a2982abacfcf1fa227645e5885d28164114517957514b9586e5328a4f0582586aba0c58110d2193c19a94890ba60cac2a383f508fe1034207840b07aa0ae4ba082d52dbe097c0d69743ad9a0eeaba0c38b04f65d041198f4d221d5d0680895b32b1a3f44b1489db18b25742b9fc2e1037d5cf63ff869f2e095cee5618a8715922b3c7018de71eb55ce65268a631e72286a79dc6770f5a3ceab71c7a30e555b7e16a96de90d3160419b832b19de33c435c86c709da1bbc373833510d15ac6b0f82330e561cbc28b87b690d333bc2a3847f10d25b8c2da86212d625cde95e800cae630a4cb91c40f007d5b8eb71961f250a102cb9185170e5e0ec431b5723ac3e1edc39583ad1016329ab71c40b2dc62c841f090a32e3310ec1969588adff1e5452e56e387ea5a1c7e786390cc6225caf58029027604dc09e96e3081a026415e80eb0712116ab43cad1158628cc564968714c15b8e7e889db13b230345e58b0310765c8c66687f3064655b652e873714bd21a62a382d510de4aec331843717210e8659083e121450cd6208832a865b0eb41d08270865716042a3832b0d721b1c434961f2dfe55b419686ed21be16b42e983352c0d55b600596e31ad10cb6b7f886906561ae4b0f86c70b02151c23f832d0b5a188467887290dde1b9c3db97312e014a1630e87290af21eda19bc5cd25090cb6b7f886906561ae4b0f86c70b0218e41fa9737094a174c2e6864f29120cb4b80842b02be055419a83370dd20ad43db88970e565ce4130845b070255b4606971913fa312c407972f159d5c66b8c962714f15c666f98ab2866f007c0f580eb14a229d45118a3b1f7a55d219ad6370ff646fa196d61f07ea0cb4b0386e92e323d341b482b5211e200c19b83350426007400680ed00ca10c407a8271043e5ce4ac089db14da24b4161839eae73293cb1d8a4a865b3824196967cae6f1b1c35c85470c7211fc67886ef2e625c4cb9ac80b2c6d5cc631c95e12e255bfe434832b0d721604b9896feae6720144458c60ae63187443b8728ae5f29d46f98a4aae5b0c2c18982d901295bfe2c0886906561ae4b0f96ff0b5a194420d966d1006515c28b9422acdb390cb364d698b6635a2b7fc86906561ae42c096ff0c421ca4b92c7ad28455bfeb0f854708364824331967f826259b631b8517007d59461a886b2ac6f200c7c396feaaef20247044d6980121464b28486986561ae42c088690c3658dc6b481630d025c044038e092c1545c64488cea9ad358dc1959577093e1264005886902c61604363854708fe35a45908681007a09146758bf1087609c26b4c3f52cda00241fa86e92cfe35a48b8567f82c659fa6b4c63905a621bc6b4557790d2058c2c0832b0d8e5c942e996372aee1a04b05970106ce59f2abbd6370b025c94327832b094a21a40b186650d8e151c1fa86812d265c045c19171101e1ba4abb5637ac6e21a2b95c80f13b627846068b4b2c7a5a3eb90968f10755c9643481630b020cac36386b90a8e18e423f8cf121be1bbc37397252e562c84b8991491722578421d842b052609c2b95c66507ea5cacabb880f2d295cae30d94ed1006578440557298b362a62b93c80f15a15c9630d863908fe21d4401920915625aac40789db17b23034a7697211b222a62b7fc2d9001921a62c08869001216ccb7f57239526411454d57219be629247018a46add725b462596eaae370c44185836501295c568df8b85012a0ddc18550e9952e29d45618a4b0b36364434682c321d135a6b498d69012a0d941858cd71b3a5af69948a989ad359f418883471022276c4ec8c0d17963674562904515a521be09d813d062121a619586c70b0221bc2e98d692e2a5af4434960aae0300ecb80571786c659f2b8acd690b0221bc2e9832b0b5a1b1c2a383f50dd21b948b89697237e17b416b8e32a2e307ac5388a75144629e451d879506ae2f426b4c58110de194419585ad0d72580425a8d692e2a20144018e430c6e39bc2b99170ae2b1604a44864f0ba60cac25286c70a8e18e41fa847f0e0210648a78ab1101e276c4f09715181a2d2c007963d2bea57cc6f98e0314e15c5615a89db13c227646068b4b160658f441f8a59077e09c4122818704260d1c1c095f5170237cc19180a3141157d6afa8a48ac7b2b145448f5b1595453e5c295549ad3160419586b910de16b425a96010c9e52242e98651094a1b1c31c83f50dd21b9400f963d0afa584c2b687e10fba00f42b388790c6e1fec08993f3237e001c1228271077e10c421680e9229e3f3c6b45669878229fa6b4cd69219958f6a4485ad08325bdcb3444b5901212d2437c32b0d8e1ae42c085470c7211fc678928521be13b426e84e70dde1b9c437963d164233ac5f8843b086e09c4b89830b05260b5c1225713ad2a5b060f596ab94d25774666563d8a8e5aacb8983f510d25b04b1e4869a37e21a4a7556ab8a8e)) (q (ReplayFast.packedGroup 6 0xd140c3800cae7707345dd56b5805e58ae043800cab9718bcae186349a2f0cd43d18d170a8e33bca4484ab09ce572a68bc3350f460cac57b8d1709ce223443f87e90cf20acc01f54818c621ec402a940ba0e60032a02d5930621345e19a87a30c0a12ac394802b005a1fdc4469454995f344c5444b819702501219ac32b08fe0cd4a4085990ff220042d685b519de12bc2568d0109d213b437a8ced005658ac3328caf1a2e55aa8c1c33d001a077401f4d178cca4044006918328160cfc19e81c5065e576c03396b515762b0c567873d1a2d58ae319811327e60544ab5918318065cec1bb80f0ab930fec52a548199da5202054d5470152570e0ae9592995f570cae48abb158628cc5678a61195e3e4aae4d74f2b87404455f8a7915a22b4c7ca8f9f146e29941648997039a0d448978b931606178c36f4c8f94ea2aec5618acf14c21cf47c78c8f1f2152aeae488112e8a276c62c966ea9035cfc3328335065611fcba584e909da1bd4a408bb12b861284ab594ab2e9a58ac408834728d62754a7555c388fe19945d88cef095e3404ab5802b0c6a52acba68f9727e6204402a834701dd5206332975109425d4ca059755212252048c1540ba81629d41b081eaa8174044ae1940aaeab42448c189d5001a3e0419d817f061e174c0488f972a8d502e1a3881113b22f2c42d836128155d4e23f956aaea333bc2578d010c6a00ac7cb93f302ba001c340803d03be0cec1b09182ae97199423f974b2ad52ec65d894ab2e9a3ef4408574f901e5d364ed89d918b22f2cb81966f10bd5d2eb3d880f13b6276462c8bcb10b6227c84e97499f262ab2ba3c3fb14c15d1653b83fb14c559beb1d83fb2cdd5cfe19a95a10dea568427684e908fe4f9cb9f8b630c72174cba091832e760ddc8e2c0f313aa4712b9dd4ab20225ceaba0cabf158e2b4c7ca8ae11a215cfead093e7094242448c18b8506c22d8c2e9830c960b29dc5678a6314360b241fd880f1f7a2c1459c4bb195a229947ca8a1d16760d4c5d8573b9f7a203c4ed89e113b231645a58bcb16064b04b62963b05923e3c63585e113015c0e53b8ac514c61e54579566facde29bab1dd63b14b55ba616483fb1d3a2bcc8ea900f17aa0f24789895eacdf3e4c538563b94ba3eec7c855b38c5e2d8c68055a18c0a12ac2a3862eab174fcc97f54ab94ea29841fd95b2866b0cac19a87f9241e2caca49c7ab24db223443d4e5d833e293219ac3351ae212d63278cee866b0cd427384b50656223472e8b2b0f56420e15987e89cbb223437a84ed27ce483c43f84a10ff61eac3d487cf16c639bc2e986372ab6397401f815108b249b41c44e5d970a571475f845696c718bcb6c87df807639ba25ac32b1012483c33c8677096a1a840c7803f03161eac43d87df05391606407908307390cd630284ab095a1bfc01585410a8e516cadf91b30c5e044c01f87ab05621fa4196c8671b950cae2c0854706560cd472e85b308de11cca4b9601065a127c37286ed1c82562c5b180291eb2198a5b1c5b307ea00bc0848637156a1994b64885e865b0cac72e94970b665804239846f066a160431c83f508fe2d8c327832d2c5a562cb81432d86560cd472e858116c652242e9800b0de60f5419695a7037e21a61bc830c865b16045b1948906560cd472e85b3292e5804237846d10d20ae4327865100160024196966f29252daead3832c90d3108c4348b2916d615b401f4b6386563974a4b85b32c0211cc23783350b02151c23f84b10de21bdc2d9958b0c720fd47208f592c2e58b480894ab16c62694b62558b8b662ca4402958a9cbb0cd419585810a8e341c72e95a10d721b1c86f948908225ac2ad0ce5d0b02151c19a8d0706560e2c31c83f508fe12bc25585ad0c9e522437b823308225ac43ff869f2c76145c31283bb077e4ae4ad096cb883e107401f55a184f656846f09626ac771cb414d96e90af2326664c800c9cbb16042a383351a0e0cacb1d86b90d8e437c2e996df082216b41fa86ed1c821bac52196cb15162b345328ac7146e1a3425f878705823972b1dc5810a8e0cd4683832b0c7211fc257864f082258eab8cd01113de27c44cd89b52c871ab455b8f99157158ee808962d07ea2d8c4fd962729562b4aad3c2d52e7d341e37286f109550cd619585810a8e0cd42d9846f08da11cca4b96011a0e1b1c24c95a716420f848519625007e58ec2cb964308165c62b21cb2910da15eab1dcced2b4f0cd4683849f065616cca4b960108de16042a395a6ac4b0a4c1468270ab4f16cc1fa8663021218dc3328b292b4d524e2d9863707620e9413887e1292537f631b81310cc5341e1958335292e341c6fe9624a92f11cc23785b30e5e587c56e83b10c6e058ca4b56258b02341c31c847f2af7267cabd8a91152a3504549557b933e5bd49948ac31a822b22594c4231651341e19a847308de0cac2c08d072912363c19a8d070b02193c239846f0b660cac1fa8411081655ec405958b8c6e0ebc401557594b60d345224d8f84661cba683cced06560cd4237846d2c6621a423985b31a0e363c31b4caf995e3932a49d4db04e254343e796f29b1f0ebcac54d0786560cd4237846d2c6621a4239847f02c6341cb0f949315b9341e1fa8d8e90d3108c212803f0cee1ea42bd4335865616042a3863907ea21a43279489066a55d4b0d96250d72) (ReplayFast.packedGroup 6 0x47e450e4db5ad122942054c0a9031212d419a86f91b6a1284af150e580a600326dac4b51a0218bc5db9578962b58bc58a93f507f629bc53890e514e502a60c484b52b66199419a832b08fe1be437d84e9015212bc680802b0c6a044c9f997532022372c405962f249a071484d8db510b55d4e089832d10994fd652d8a5d21ca297a80dc85307d2581a0c4c335065611fcba981890ffa16b42da8cef095e12b4680802b005a13a427687290e5e4424a2c961b0076499410f85b50b5a20043fc85990df61edc55886790c6603d40a881592e7e406c04b809506ea03c280dc80f13b62f64075973d17024fd454c8a4d2036286a9facfdd27e95cf61ba830eac37044ca5c85790c655416548961b15314bfe88485112eaa1cac11696b4a2131ca414a872e9bf30d341ac8a0696c729bc5798a5a83135d4c19a832b08fe2d8c37c81890cca4424b2295790942541401d803902c2055c0ae87b72ebe0034b9e97710fee1ffc40792ff1bf15dc644b872b04c2097422b573d807200bc11e80872e7a1caabafc69f20e61cac84a818d100649344055505866a5d4c37c84e903124424abc8f8b0d0200f428b87290e5a1ffc34f9265047a0984a8285d32b955416b228ab30bae0c4431c95049bf3276c4ec975f18b22f2c6fc97698f16297c7c78a72aebf276c4ec8c591796216c6fccabf0d0a37e2ba8c22d2ed20032abcccef095e3404015802d0c6a2b8c7cb80071f165d42a30c72d007a08f2884d75316c60cd437c84e909ba062433c84e71e7613b4195847f28c255e4baf87ff22125224a40d2fb007d442623f83352ea62d8c37c84e9031213742738f3b065613b4a309579094219e42eb9481221155e633c8a7515762cac5678ac92af21ebc34287470c725d5435685d7001a2cec04489f12edf4e44525575f866a5d4c5b186f9065613b40c484dd09ce3ceca3086792ebe5224bb5c61d007e5d9e3d78fc6aebf0cd4ba98b630df213a426e84e71e76062433c832b09da5184250975f0bae44260339767005e442466a576983ae0642884c32b18b2317c01f87af055208b497d829d0402076c1388b81077e5dacbb6910914c65da4526576d94b65da452251098e8e4422bb5ca5f14925da61a682f4aecf021c01f87af2ecb5d54006575fa902174cbb29488a903175c0448091005e00fc3d7940aa8c319e423f8cef095e3404015802d0c6a572c07a8f971c8600fc00387af28b21cb434187f7043e4254144975f1562203c4ed8bd9290251845c0821307024fd4bb1ca99149a34cc50d53f5901e276c4968c592a0a2aac35693f510720e72a40c375061e064c97e8aaa83130cd4ba98b6303121be49f384a109d22c5c31c85d329125204a769764a9035914a828ab2a5af069c0c84f8d870203ba6d7c0390f6e5d3258bc62f0a2e175cb6c8f8d2901062619a975316c61be49f384a109ce1374276832b08fe4b5c31c86510ba65224abc81890fee1fec40492fb162e0504bb187852eca5d9c55e8a63149a1a146d7834d25fa27845dd819303322d2c0e281d30db6452c020800d04620642bb3d5792a0b203c4ed8c0d2a095d960d98b86aec755e4395907304c2097c12e81e50622084c1a3881113b630345599505a8be3d847178a6ea8bf29cc6f98a48a5f71ebc116872a83133cec44087af03121a7c3908637007e0434006418990fa0ad444087af2af2200cb1b81892cda0034848805d00c207940b2844d0426064c40789db181a4beca82868515794beea2f8a6f1ec22ae20c4c2b5031a069c0c492fb04e15d863a39390a5af5d4c318862f16c60cd437c84e927ce1284276832b0bae5b64a4087b100aa05443928721001a069c96b87fb10ca0644759c2091d654b5e0ac81512c6e4b5c7ef575facd600fa570cae127215d765389391148d58d6b16880f13b6316460695f10d5a58d2b35c1db067a0d141b7966aaeb72204b07862eaea70cd4ac3574b83660c2ab9dca5b03d2297ab9ac2af08a559ce186820d0621586e0f48a94ab0f58b423f90112b0d583e2b98e6eab7b09841884b63866a1bea598cb632a8e175c33c9592866b0cd4195847f16621ff440085ad0b6a12bc2568d01005a1bd4394872f1f0a51643d187cf0f4a0604a5c971f156a56f422c816b1d0d56f63c2834706c256f453a8a6f14465cec52855bd8f0a2ac440789d91796345e5798a5896630cd4195847f1a2e583c2a38cef0ba65224b0d82b92e3e2e14ba58b310f96115c671845302a25cf41b0973496635c7c839800d05b22754b4b9673068e064c12f872b0d0656f455892fd14de4bf452d8b3114595d2e2a38b8519de522415c961b066a0cacba587cb08ae114c1bb9258ae97151c5c28cef2912174c839974b0a2e1894ba9872b0ffe59ccae280b72e095d4e116803eae973f1c3968fa924ca2e1ab07cd17066a11fcba98ae30a223404302961b09d25d2c3e787252e3e175c0488089170a00bcb07800cae970cd4ba98ae30c0a13a4288961b1a02345c23f85d72e3e0244044974aaea7345c19a97532c361bd4015802d0a76568431a8f97000e5254ba8d7510e595d6653c8ad3149e5d5e1e2839caea70cd4a4a83350dfe13a468b97532db2175cae585170d015d5634f94b90e555d4e2578d01005a18bc394872d0d3e5d46aeb823cae9f1a7c118872eae9b040c086974ba81600bab9fc159021a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x203c4ed8bd92bc23a14bb1880f13b62f645218a6d151e28441e28b54a11f02a436386b9065611fc38096af0e5e18cc10f973f01ea2acc558880f13b624b48478b8114865d5c536508fae7a019c4b58a8e9d670cac02e867901523dd480080390d8e1ae48d986310a760544086974d001a1c9484787fb10ca06447599342a50312fc370508f80ba19e4318810d001a05c408191b30a7600bc19580a91eea4004ba6872502b2054407a87030d8e1ae435188032c6e0afc848908f094a1c040f382bf02e2091c15a8271077e2ac440789db125a29b41ce839904fe089c48188ef034a4a02847c53b005e091c31880f508fe5abc04b84e909da1bbc075978715623f447e789db181a24b4847926d94860f14536508fac420e741cc89eb107e09fc1138537120a23043238a8ea00319e401c803b1cde18bc3fc94b09eeb19e401d832b241e1fe48d986310a7639bc3d1974c9b5300fc08392fb005d33465298a5f24f22972108c7a310fd0176054805d094a129c2d686c70d72400457b926d19a21fec3808211007e1ebc97d92ff055e1cac01785d71eea041c6d44211865602a402e84a5200249b466888090b5a1c0457b80b9042233fc43897648423564c08985d7025e04ac10885fe9b5317fc6d496b300c93346936805d0b5a400457b80a9094a129c36386b9065611fc3008803057e4e54a98886b2eaa1ca4395862b043e1c04847800d0082015c01f8f750bae4bec14485ff005e0e0408c816d042604fc00783bf2be65dc45678cd115115dc6558880f13b630344968a5914da22fe624883d107e0e741cb853707f2229445f55318b5a2bdcbbf539590fa5dec43d526d80ba16b48008af72c2602a436386b90f465d54395926d272a33fc43387e905720acc11e53958f465d54ba994811f6949b680087a3065649b2800c0a900ba129425385ad0b721b1c19595472b26175cbc595310ff6202438085ff01764e545c08ab1101e276c4f08c0d169657d4b1e8a59069a0e04bb8862f10ce3cac0178113048e0ad40208453077e27ac41f90c70a6e4002795c12f1e555dc640789e1169658f423f89db181a1c04363832b1cde00f4bb8802f0226091c15a800700820794122821304e2003c1df95f313d620fc863874d2003049c80057718d8e1ae4097812b2ee25e561028450aa63564c35c88031c860184097812b0bfe54c4aad870104230e04074821108a15e4e4358456af1f04ac22b578b815201742d695470d720cacbc586772c265e3c43388710fd20acc595579193c22d2c6a9578f9006390c097812b111a115c3e7887aaf1716b4317888d066956be25f8d52a927344c529405d81520cac02e87f92926484401f87af2eaa2c92a49c5b510021fe42cc847f2b5e199433b949315620034407803f13c227645a58cb12f161bbc2cc85e901325a84bc6c8010ff207741a2578b9562203c4ec8cb104e605c4380977903ae25ac9af85e90bce010c52c9789814e452aa49c677292600fabc1c2c91ccd5de66898a7aab5f16d440087f90d8e1ae423f8881241e583c5588633101e564c08989db13c200ac014812f02562f645a584a9170e1bbc8d1845103121ed4120965b032207140f1836b2b5e352e5898aac831320047d88b2480bb02a436386b90656062457b977509d213b437784a300ba1fec4048df12ef2219c438862b2eaa1cac006803f25f60a2401797811702496c0328fa502da4b541a38d4b1561496e09c925a9a97203c4ec8b030cca0264bc18a551a96289abc1c80f13b232c48385781810a2e1abbcc6b915ee5dd425186312ef22194bbed7552ea652040175753820e003202ec0a90d72062457b977509461bbc27684e92ea611fc3008803057e5df484897810cca21acbaa87290e560034315821f0082015c01f82d900ba4bec01797852f065e1e5678a99149a286c2cd807512d55e0ebc18ab0af0b05b4075578382323f447e789db13b22f64606892d19625e1409f816d1b6a3d9cbc1578582320efc09a80eb1b6a5e0e1ce839713d620fc0a380fd0a6e23a4ad78c4911495e0657b832b2eff5ddc440577d865621ecbbc977b8f5e2caabbccaf7065621fcbbbc7af007d37c66f8862eaeeb5abcbb9d109007d5d4e35c86e70f465d5460f418981520cac0c48ab1101e27845a597530ff65d6c33b8e6f0c6a390c030802b09521bbc00682dd2d415d4e19580a903122ac440789e116961b1c35c880310125d4c37796a0aee339bc01e8029020e09040c88f76aea75abc25487010c5e18d4ae5867710ce5cf401f9559055e2c56229845707023afa19ace6f2c1e19dc43f418981521ae437396af095218bc31a802b0a8219dc01f8e430f56200c433908281530cd405487fd0b5a340458a803b0072062439497530f6d5886b108a3aaebf540c0d1501b92d6049c6664189831212d405485b50b5a12bc01584ad09d22c5427687f9066a5d7c42688530b320fa42218449012e03cc80d94cf20222e048048ab0aebf00e401d832b0cf252c258ac0a90b5a12bc016802b1a0216d43fe8189096a2c54394872f2c36516258ac189015216b468084b50b6a12bc01581130c66199425684e9109a214c19a847f2ea60fa422184492036025c79a94cf20222c52ba9c189096a2edab44c2c9130102a60c484b5015200ec5718e6f2c5f1444af155b3814a452a9faca9b14ca) (ReplayFast.packedGroup 6 0x5874374880f13b627846068b4b2f521e143d1972f1b3a5e965448cab15895cbe15c888d08ae114cb9797a529f65eae0b58388af532234879887f0ad6584abd2c36b1f6e337ab97cb8706ee1fec7db920eac3b01740548205094a174c2a387010c72453cac5c80f13b63034936cab3048349b441f42058a8e18e4363847f0cc609045678a971b2225b44f782052e5d090631c96ab101e5af44ed8c0d1be6290c102d4ed10dd0176558805d2f4a02a4102885306565ea412096af095200ac676961d21361c04bac880f13b22f2c42d86650c5e18cc3fc88012b155e96054805d040a214c12086b92f4a1ba4bc397a9894e2fc2bd2c853048233b438048bfa06a1b7a120c4a317e1081602e80a9117e081437386e904825e92bd3d6c51b665c0abd2d79d2f2f5e5c40789e116965e6caea8d62af3729c45178b0714b957f653c8ac7146e2994b9f82c9039a1a34afe88c2adfb00f40ef424180ba02a410286e90d8e090425396fc9a730d5c69c5763867a03341a24d378f2a34da120c05d015208143738241117e5abc254802b156a407c332950b8c66542c089501fae8e203c5618a87203e2a5aba3c9d9179659c684f885aaa1716d43174205917e017405482052a1557a633295d998da2c12acccf0314bd55c639b87be9f3b2e149c64b059f3a2c14538550bab321bbc8e5950b2a9f29d4ba39686aa171bbcb5251cb959a2b445638a372bd22992102c05d048222fc05486c70d720cacbb1979b040a16b41b491cb2ce2175c44b85ff01a602b406a954f2a1600328e5c0a906561ae4363805d117e5d8cbcd8205094e2e0cbc7924d038a472c40789e11696352c55751cb9586472ca944205af1e426cb5784a9005608149f986330cca55c442d420586d25abc8c7924d2bb2081459295cb112e5c5caac8452af4729cc0368a48af4329c40368a46af375d8c380543b80b6003260fd43b1491090645f805d01521b1c35c832b007639bc60f86e70dd25e6c120579d946e29940e696ff95a22b1c407868d13c257f65a595fc848300ec7378039095200b4120979d03c65e84006810d0c66199455a9797101e27844ec8b4b17964b047c796ff10b55e860c8880115c55e76bcf8f4d2f395e7e3fc8ae2af3b300cb034c1f917e00ec737805d0152307cbcdc5ad15c55d6684d8cd1101e27844ec8b4b17962bcc5388a671eb629ca7a6c1612eb1307e60f8f4d0dde566655a959915623344bccc3fb14d95e5e53a97472d255e3eb0e8ad0aeb30564319573f8b362a6a7a6cc1f2d4d36bebb4885a983f00ec73780390d8e1ae460f86ef2bb200342da8ae2983f1c043639758960b362453948bf983e02a435c8b050b5a017445f86e9101658dcb034c1f81522c14253805d117e1ba436396fc960b02a445f86e90dce017435c832b2d5e12a460f87290e5e3e140c387850f9e1e94a5c818d1e9a36bc55a85232ab22c14319866502ae216c22c89fd068e2bc66258af0960b2ad407a815108b20d1c1bb8b051562203c4ed89d9181a24b45e58b032f2d3d3657187f92e7e5e641a24daf88ae055c0a88632917f0174bcd88bf01521ae41958f4d0e025e1c2d684a7242a36bc44b820f1016200cb0d868119fd586e0958e42841f48dc10784569ecb0f145798a389b5f16b490a80391b5e1edc44b880b19fe1cac4018157031a08f415a84569e9b22fc02e80a90d8e1ae419586ef0946225c7b28f4d2c36485628b9214ac370cac05486b90d8e017445f979b0dde225c2518f651e9a1a04b0d5785845a5c2e1558270960f0b241a88b06ac3702a437784ed09d2017435c832b0c62556cac9880b100601847218f2b2f0a5c2c1c44f4d900216d4b27920d007a145c9098f4d0e521cbcb0d8633057a5e3a7b2c03b007236bc3db8f6508ae05a40ab802f0c6241ccb27520da9724832bcdc8bf00ba02a435c832b2ec61c04bc38369094e225c91b8453055e0ad40178f2b02d2458401f579982c218ca909c51724255dfe169836306155d8e02e80a90d8e1bbcbacc4a32dfb5784b03567984ce0fca45fd6fd00ba02a435c977f2f0e129cbb18ab10cca2e141df8601101e276c4ec8c0d125a2f2c7c5872b043e098401781192f325da4b3c8b8114f22b345698a4f14ca5d6445f8045218d5e66bcd8b8118b65e6453c8acd15a62994bac8045117d5e6e42d9678af33316c8638a4eaec716b431786310a2e36bcbb19588af2f29b4b748a58af0f5abc2548c1f0e521cbc884802b000e586c01d87b6aeff0174bbf80a8aec704bc72156fd80ba02a436386b906565dfc38083692ec6556425485ad2f0e4244b7e85172f171ca4bb8cf8b0c5d5bf6bb896fcaf0f00ec01c8daf0f6e33fc395816104c2425419d577f8dde128c5c29606aee30da401f81db231e0abc0569524aec72e141f282d32e2e14ecae5872f28b21fe40c38cf6adfb4834a5c800ca41b1cac9e596fca36720043fc9183241a46cab59d3cb06750176054920900b9588631886350cee39baaf9c397028e03f2a98cca914fd52c66ca8a14a72b36ec50151b3807e5e34006508f9102583c31950018d1e4132759ca8f148634cc508405d8656017433c8f7520023acc2cc87f9100216b42da8881211e0032113c39d073209fc113508f807202a436386b908fe423c37784a3272a06440f191b315614e5639282310c664bfe081802ea367)) (q (ReplayFast.packedGroup 6 0xc3c4019005030a003273fcb170b5a175c044800d19e2017458b85ad290a4b4c19585d72f6e56840488fb71d820614761494d95062854517894d1cfd3b0616a8803260220847605667acce2ae2bdbc08901220b54bdc548585aa1ae436384a71006208495d4cf180ba2c5c67884e90ba25edc302900529095eee16a83d32b89521616a86ff290a5cf437f57b78d8e57fe25396de99e3017458b85ad06564b4c2eb8091011233c4aff853b28b63afc25086ff2f6e0f4c65055ff85aa57fa678d7b705aa1ae436384a71f6a4ae467857b785aa5edc37c97b9894257fabdbc2d5094e57fe95c802f19e34bc41da4b1780ba0cac58b854719de33c495c8c43022257faacfc31101c60c2a69bcacf15a62b14544880f0d1a34daa3cc03f03ae58c258bc05d06562c5c8029479095e00acacf800d07a60b541da818104095c3e6069646ab3f51e402e84ad06562c5cb8786f52b3d359e6b38f92ab3f4014257802d0056567ca2e57b5807e58c47d8828b0fd15ece01f81dd2c615ec655592fd15615c3ea3c84af005601741958b17200a1becb87800ca327075c8c9570f83524014a2e559f85aa06f40c091a492bf4d644af547980ba1b1c761970ea11f0eac11a908f2b3e51e2bd7cde71e0558c6b18803eae1f1b1c02e832b162e4014b8786e7095200aca2e57ad96963932a2ec2d507a65172bc3c7a32ac55c3e02e832b162e4014aff96a996fe1c02b14c72922121eda668ccd114c157fe36382d509464ae4b6f83b518861ec4978c22f00192c5e16a853b1a024ae436383b518865b7c08887b1045e3dda02ec05d122a2c5c25a92f09f2b3d340594b1780ba3e542d68915066e2c5c3788d070c0a00ac01685472bb6207c317863515c63e5c34080071b9600f43d295fe9f1300f47c44b1780ba3e5448a8337162e1814255802b005a151cb145591956a2accac88e6aac5316b4aed881f28c318bc31a8ae31f163e5c340800728c2372aaffc23d0e59576e2d695cb0bad2c5e48a833700ba1bdcb068f950942017437b891506f22e144ea8b170ba65c3ca4455798ff62084aed826b06192c5e2748f950b5a175c8258f95094213a42d685d7012200bc0448915066e2c5c0068f8b20e540ee872924a9f2b245419b805d095a1bc437b960d00ba245425686f70de213b427484af00563404677833706563e543fb87fd0c5e18d4abc8dcb1f2d3e5623f802d005634047ca8379156a02a481d830b037a06043978ab32bfe593452d83fb2c5140ee1df903b2c5a5e9c84d883d13de27a44cd8db1179658ec57992c0a0770de4bc591090e5e1fe42da926520763a1a7cac3791a0211fc60e880705a644947a681c5268e5aa418586651f160efc3948ab32b56591c4f789e913362f2c61a8f94aeef379c701571380da292450f8a05147207343c5834f07f636e457955db8ff62084187491580ba0cdc48a960aa7ff287c6de8a38a09716b4ae595471cde31fe01d9592922b2454253805d0d8e0de45c294ed0615245602e86eb0dca1b1c35c83370656437c6789787005a00ac3758cf12c161bacb5780a90dda007c37286c70d720de448a830f2b9616643fc85b5012a31fc81d882501ba116415e828905160644592503b86f2332422492d51e9a03c263fcc1d224a3a1404c81c52d52199455a91632bb64d0461a49158152081418885b52b950cde19b805d110639cc426884f0a8e33bc590826b0d72437a19bc32b00ba201423f904b0b5a0cdcbd697af09d21bdc728888b27060d1c1bc836d10fa21ec5c086650cf219dcb898639122a2af451a8a4d14c631fc50d4915922a3bf69ff8a3a98ff1a140cf81cd1dfa40ecaa44915922a2ae45188a49033e31fa48acf6113de266c48a8db11ee65ddcae88ab72cbe28b2b89c87d0cee19e4b89887aaf5f16b4402860509565684015854728b619e433b95cb1f2e00fc2eb8dcb0f5e209443d57ad900a2224907977b90f65aae33c86772c3b1eac01f4c6185a60d9cb3e8803030a274a19bc05d209616b419588050d721b94375880311164e0c43e887b0cca19e433b8337176a5c4c30e97732c823184a23ca672d5629ca19bc88b066e20acb0e80a91e5618d2630c8050d8e129c4458c61065621ec43e86770cf219949c186b90dd61bb43728bb52e2618e430e9773288e58feb1f8a48a88f511c6f99775ad7627bab97ca832cbe2892a23ca3d140a28e4a238a46ae2716b42eb95cb2eee0cd2630cc6106f22e142e88312ad572824528944714e15876402882510fa21ecbbd8334a0970cac02e8805209612bc256802b005a13a437886f71116318443e887b2ab219e48d1845308ae0e140b7504b80ba201419586b90d8e1b9437590df19e25abc01580a91006222c43e887b0cf219dc0c497750f690816188830b06fe0252054c8010c6a2b8c721405d81521b1c02e82050c9e33c437786e72c3a412cb4a8ac915a21e2c3278a9714ea151c31c847f2d55412e327863908fe5c4c32785470c7211fc825561d81524824102c20500ba151c05486c72c3a1b9c3748cf10ba65cbaa75d69729d62e1ab97d72f2c0d5876b0e8ab0ad5757845308af313fa25b46c8504bad565784b978067101e276c4ec8bd91796172454d8a9520962952b97d4ed170d34e653f8aad1456290c3468d38840b2ac4195805d0152081425294890ba619442a386390d8e) (ReplayFast.packedGroup 6 0x9ec3c2964713de266c6d886ad2c7636f451655258dfa4e0c15783832a49563635c8802a7df20144448e7c929b017404b8ed1241a458c82c863507520efc7d883ab15c6199423f894d27de526e808958d2136216c4fe89fb13363034b239648a7df1ae436386ed2bae4b7a93dca5d1b1628524a6d1630656017458b80971da248341df8fb120b218d41d583a915c619941c5847f0dca1bc43798d07095a563401681c3112a1a0401e857924f610fc96f87f703163ff419e827b228227bc4fe883d10b6227c39e894ca5bf3904ad2520da2c63b4404b805d162e0cac429920d2cba5744170949aa41b41648028ae3241a19dc00682e127de00fa906c66508fe48347d882e1076a063cb64959120221bdc5598aab155e585496f56c98dda3904b53cab521365b2442d520da0b219943798f9105c20ed40c78e41155a2ad4aea94c4a2c7025c02e91632d4e2d04317863129ae2d7c087826b0a2e003434f920cad4f458c195975b00b9458e02e832b1d965b94195805d1d965ecc7c84ed19da2025c02e832b22c65d24b53832b00ba3b448b197491f223b44195805d22c65d24bd9575bae92025cb535749a57a18ac67856a7ad4e3e44723c7ff0c56391ab53d75b0a765d22765c2e11d954b9ebad862b19e24ac41de8233047200bc09c800d2d4e4b9abdbd6290c565ed695983b6af6718ac95883b6ae934ac4bad862b2e915d6e31a83ab0e5d33c61708cf0ae930ef411997b8ad4f058403255bf8f9e09c28b1c05d1da2025ca6b823316820cac8b1943f0769458e768805d012e0f54a6b4f7583ae0a72768d6a72b7e3dd4768847f22c61bd4b8cd56b1a6e5c645618a87281a2aeab8cc80f13b6278462c8b4b2e92573ab0bd5cf0e7a2ab2ac6cabf158e359c56951639eea3b4458b91632afb1994808958d2e8e56028b1c05d22c60b8404b832b2af956fe76895872b7e214a71ad09b1c6956fe02e8ed107b2561aa07c1d9067a08340c851aba136216a7bad1631da2025c02e832b2c42043c8d58f750dea1814adf803f0f5608d40eb82b105393dd68d591631da21bfc2738f751656420e3d5888d21053dd602e82e1012e0cacbad95d10fee08bca078f74a357017404b9621021e458c1708ed10656585c33b803f046a46acac356bb95862b3c6b38abaa95b5c64b234ed18d721b1c8b194ad0dd23dd4373805d012e0b84195961720b218d476881091f6a407e332901f1569585e170957d9da257427bac05d012e0b844018f752afa19dc43396132f6955f6170862f2ba239bc117803d268552b602e809722c60caca56957d0dde565cae8866520b218d4084802f094e407cbc755d18c5e18c429d8109005d565e1708ed0aafb0b8438084a32afa4164bdb8634aafb0b84bdb8630a95b017404b86b922c60b84363832b2c42043c084957d0c5e19dcb18803f1db6075c38084a3295955f6b10810905c214eca42516380ba025cb2e8fb1a0b23e46802800c9cab0f844294dddaafa3e4439e8e5c984f2b0c55b8a47145e29740cf9254917336243c48c268c5308bc0c8409780ba16b42da86291a025cdc45c805d1eb216b445c8fb10c524044257802d162e12b437b81c30de213a472a8d012c6616d4400859900ba0cac23f962d001a2acc04b8ddd076e043cacb4ddd877e20f45da89ef1336458c465409788fe16b445c8629095a1bc47d88ab30b6a0034b168b17095e00b437b81c30056025c27684e91caa3404b1988010ff2017419588272ba2043c7a683b70c660cfc1df86652c2e20f484d8ddcaba340442da88010ff21664acb83bf089220f407989ef0166266c465833f22c758ec1608a429f6322e42d68629095a1bdc37884af005a2c5c19581c30b6a20043fc87fd1f620032314c5ad117216d402e86eb2d5e5cdc45c805d1eb21ff445c85ad0d8e437c2a086eb098e5abc37686e500ba0cacb2795d11002166455a8ab321362ab43468629021e0edc31983bd077e199410f8dff22c518a6acb83bf0b322acc55a909b10021ff434696bb0cca18a48b183bd043e37fab5dd7b32d7627bc7818aaeab2f20043fe83b71db618a4acb9630aba31b9436388010ff21ff47d8c88b1f6137fe39b8dff1e053ec643e8f290cee3ec43da48b980ba4d6c45c4e7f84020a7245cc5ad1cfe34042da805d2e6e39fc45c85ad162e12b437a859908fe404455597b11cba57444cb8da7155a290c1748d669cbb397451a48b98b5a39fc68085b500ba5cdcac3471193b6278460689b1138e3c0c701873702521efc387871104a61a4c45c57c793621c3a73fc5b5001a16b458b8e7f2d5e017495e97c50dd25f1cbe5cab52f932ac455687951a715f1e2d68e7f0952150436388010ff21ff402e832b1eea483c44686772f695f1655897c3955a2abcbdfd27914fd51e600688010ffa51e2b53d35b00b939fe36386b900ba0cac26e84e70dde128c37385b5001a200473f8ab52f7e4af4b538ab12f665f0640786652e8d5ece3199597021e5ecabdfc8010c5a5ef61db83bd04c25ee61eb802ea11f1a3438a4e7f90021fe473f86270c524af41db908f077939fe40087f91cca39fc31997b7821252160178ed187aa526a760c22f005d39fe400960f0c5a33c611d83bc962f017419582d5162e33c42a385d329124ae476896de99e32c5c2d6805d05aa33c4a428e7f09d21744415881f0c0a))) (q (q (ReplayFast.packedGroup 6 0xcac9aa88891b0d4d5604b8fb10dca151c37884b10c9e52242e986510b9a341c00586f30c3e0cac23f8f892c42544412293552af2393a9aac1bf03d60ae41389603077e4d52a88d2a9112a52bc7fe9510ac43025c7d886e50a8e1bc4258948925c6341c30e832b15ba2c449098f850f9e09848368680a333115c8cc84529f63025c7d8863908fe2ac49948a8e96bb0f845ae561585a65c6ab04cab12d7a2abc40789db181a380c556558794962b3c53a83c52d753ec6ac3849f092e3ec437c55a98456569ea5783b89f633ec433b8b2b2c26420a7d8d587012e193c24b849f1f62561c23980970c3a11fc56e921322121e1401f95a72b51575e7c2884eab5319e43328639156a216cb7589fcab4f561c04b861d08e64424909803f0cf258a4ac380970c3a11cc8849213007e2c44a44825d04c2055c1958f8508ad561e04b832b2b0e0172ad2cb312561561e2a3861f2552186cac3827b095d561e30f948929372cc4958913c96630b8411783bc84f74accac6420faf22203a04bc097001216cc2378473041e2cc413d862e9a7f17d49694b3190a6213431a8ae326020ea4934427b84f6025c2378473095a083c2d98009065634fca4d96210cf23e5c93480290256561c59891a38dee351e402888b08ae468c43d4b31ac423e5c01584b1166220944158d46ab0f19e42d9962100123e5c015846f100a002c363958d2b0e222c1b68d46ab0f561c172549b9a7e09ec04b846f08e612b4107832b1f12526aac3c379170a5ae2ac1c3790615526e332847f2b06561c559934d0dee2ad4808909b235639aca4d8a6d155a56a44fd838d071e26c45ba8b00a69b561c559800b2d4e201c0ef934d2c11561e00586ed03be5a9cb05957d900e4d32a02c1b31f3948ae16a88029acf11ccb644d3f812e11bc2d9863502122b8c13d866508e612b4107832b08fe48ac33b888b1e5200fca928785051e50148088d3f2afa1bdc5478b15077e2acc2cd8e0d097e2a046b38a82aafb5014005957c9a7f222c7948295092e126c9c186fd295e3afc69f522b812e11bc2d98ae304f611cc256820f0656575c332847f24561bdc3769590a457002cb5382db100e0db4915558388fe127c24b9590aafb06fc76884950df955ae54a8a5f1b16285aa92c2d507a60de4a56c3b50512114aa55ca83145e291c5498a150b362f8aa02c6c7093a3b46a578ed1005d450615984569b0f2014bbd427b812e11bc13d820f0b66002419586f10dca22548a084b10056361a9aaca711ace29ba8a0d5db105618d46a3cf2b1f2d09ee1078d47041e1bc4372809708de11cc25693550b662b8ca0286f3001612c401681bd065611fc7618ab507161994340803d03be450413d82db100e50228a0d14113fa59c29aac097041e16cc2378ae3280a18d4084849b005e4d544128681057235229aac09708de16cc31a81090936083c004832b26aa175aa02c67727de00fa9aac02f112a52bc15c93551042114a5d9d25b26a92c0654096591521083e04b846f0b66083c317494d86d25e5467b44ffa4d25012121ca83145e2ecc50a420f812e11bc2d980091602083c31a8ae32cad083e580809708e611bc19584ad041e25342d9846f15c619dc01f800b001218d47cb8029048604ac9348d3f09fe561a69fd4a7055e5e4a647cd9514212ec652a8d3f1419253610786772c26025c2d9846f15c6420c01f420f812e11bc2d98635160211cc2568ae3065625345d880091f2e04ac93486fb112e083a5d8c47f0656025c58085b308de2b8c23984ad0c6a00249348f97025625343329237191e1bd4b8f836106ee2ec2647c6ff057611441a383692ad652ac64754a7855e1144104829ca41b28fc0cf8a269c6b38d44074b6f90a6126ca534b0196020f645b7501fa03e2a0a5b7c8531603025c2378473095a16cc31a810915c62dbc33b803f2c2652b4ac380970b6611bc31a810908e612b45b78ae30cee00fcb09832b160132be051936096af4834a6d4b01a95a1994239847f202255f4bd881932a4a12545808acf1532203c2cd89d9196232ba580caab1562203c5ab8b00aa4b1eac017822b055a1fa4a928270aafb52b43d58473092e126c37f802f05521fa473f952590ce0ea440154ad8932127401797c504561b1c3d582ad0fd209c443383a92b194b7e95c83b4a41b569c1da5163912e2c52768c22b2e152dbe5b7809708de11cc256866508fe560c04b846f08e612b44a64b6f812e11bc23984ad16de3b44a5784951f613b4624e94ae96df0cac23f894d1da255ac16a83b5043e2534808847f2f822b3c5618abb1f261cf43ca899716de1c3a768c94d1da21bd47d84b0195062c0480fc221152539fe1158e7f04e13ec623f97189da32534abe4d498ad615e43f44b17a95e09c24a6c499093e407a256c5b315c64854bb940979da2025c02e838b162e0cac23f9163241a0efc2568b410c5e18c4b2e95d116be13f429d8e6f07560f841358d07007a2534ad08d012c5a13a437b85d725be4a243fb818b2ec652b413d494d8d721bb496f44ad9da201747ac805d241a025c8b190590c6a0eac1d4810915c640147688b1706563ec44a688050cee00fcac68d49030a062c80893ef2c5a0efc1c5847f2a4a12b427486f711162ed4ad28f28aa4b4044b168805077e11fca9284e90dee12842eb802f2512099cbb1829d2b4b) (ReplayFast.packedGroup 6 0x8fca6dc2910675526e36881b11649505e3ca8e0ca4cf499c55853f7805e4ea6286800ca4cf203c4f08b4b21cd468e289800ca32b144c01f50fb82220eda874c02d27ed439e5158aad1c9a296273fc6370a7a4ae4719cc4307760a4c11f4243945e29740e682429b374a5440186d10b66341e0d8800c96af1fdc3fd880b0da2102c0dc93a8933f09ac1dc44e79ad62b0a19bc37913a50cae5c28270812f16cc01f810f0c6d0176683934d00ba139c04b8547095e341c590863908fe0cac19b957b162209848ca4337896212bc23f963b110a1bd45c88d9a865701742738d01012e151c25785b3066e341c31b865500124ba431c847f0656044c01d899f2c5255ea4cfc05d09ce340404b8547095e16cc19b8d070c6e002432a832b022600e459092e90c72267c58882612bad267e25886f5095e002c23f9011048a267c5ab8b912292536c0c986b12de92d5eb6090e8865701742738d01012e151c25785b3066e341c31b8b212c664ba4873832b07c2363c0878b570df6197c2bd803f055239fa5abc05d09ce340404b8547095e16cc19b8d070c6e043c59083e1096258cc873832b0dea2d5c4274d9ba022267c6cd96f5265248343584d9b94662aec6cd8a4a96af1f2c8d18b569a0f017427380970a8e12bc2d9833727cd139e683934d09cd2456098863689cf139c9048d0689cf139c48a8009012e341c32a846f0b660cdc31b8113007200ec590849900161b1c35c85471c6539ae8a4971a9c6733b45f887012c520ad49334dfda1f600ba683c4e7122a11bc2d9805d066e341c04b44e78d8e1ae402e8337012e151c19584e71c661bac86f8ff92d5e16cc4418dfc9c67139c90484e71cd6017419b80970a8e0cac23f8e330cc6042409e927f25520edc4408801282d38ce31c96088c432a3c5158aad2ca62962273ce6b0d8e1ae402e8337012e151c1958e3316421954768949b09ba139c24c93550cbe188424c8e012b0d526eb5784a90b2e363c2d9846d0cbe18dc2bd810f007d38ce19b80970a8e0caca4d802f021204f41db880105c20b8c7194fb18a320032310c57b0c4218947d85587807e043c598800ca937017404b854727ed39ae363805d066e025c2a386e72d5e12a42d9846d0c6e04c4087802f1cd60f8485187dd0f96468ca6d53e5944e073452a4e6b80ba1b9cb5780970a8e0cdc25485b31a0f4f9431b427babda568a02ec337065609ec02e888b1ff1017619b80972936341c32786510b5a18e423f958700ba00242378473092e18dc089803b2c5240445598e6b1a122aaaac3c27b066e025c2a3949b21ce341c32794890ba616b4195847f07164b7cac3865f2b223ec427384970dee0444312810f001a15ec170822f007e56c41da81dd04ce0a72ac3d4892b4a08cc588549b84f6025c68394890ca216b419b854706561ae436386eb093e165c02e93551f6218940878ed125e3197c26396f29a0f09ec19b80970a8e1b9468380090de21814a4486510b5a0cac31b92f12936044c01d80392c261ee4b7c52dfadbe0b5412f92dea937225415c94af08ae114c1c28ebea5e309ec37286f10c0a16b419b8637012e151c9718d0729120cac56e8b1122121e943e78261007e0544a88427b812e193c2a38639065611fca4d827b0df2125c02e96fb29125634b0b427b84f6025ca4d864f2912174c32885ad066e18e4195920f0ff65884004846f092e18dc37f92f102260544b1d958703665cf2ac3c6ff056e11fc44697a908ae1e141df90112b0e203c4ed89e1181a2d2c41f8ca9151158ee3d18adca5e30cac19b827b012e151ca4d90e72c4211bca4484970dfe483c2d686370ff64bc2b10c27b06560cdc90780970a8e526ca44805d09564aa4273810f21065bdc01f5617a91208cc6c786252b4d09ee04b864f0c720cac23f827b29361be424b805d2b4a5beaad4c1d725ad5696a4493552b1b1ffc34f96cd2279526e04b94890b5a0cdc195849f00ba565cb668fb0a6ab363c312949aa5e3043c15b94af162a0ed43ee87cb234708acb794fb18c6e2cc489e82e31eed09ee04b864f04f652242d683370c720cac23f8fb108de11cc24b86370dfe468cba08d372cf6203c4ed89e1181a2d2cb0b883aa3470ae45888f8504c22c527d8c0972912151c195805d295e4acc1db83b502224bc20dfd4af04663b2c0df8b1684f7025ca44854706561b1c24f805d04f62c5e15c8b1684f7127ca4485ad0a8e08bc13d96cd255138de130872e9b0f28c452f81cd2b550cde7d8934d066d359e65584bf1c6d0cde6b3832b1f62361c04b8547066e198c0148137027a4d548d184b0a6ab025c2a3832b1f62359c19b8663027a04dc0148d870dda351a19bcd871ace4d5404b94890b9a3ec433c86770656201430f861b0a8e563419b8009001611cc24b88030dfa56941be8e50ab4b0b941b88e50ab1b56a401f5355812e52241958fb1100a187c30d958d093e569402e4d679f62359c9a6c89119cd359e6c38fb1012e19942a3832b1ace3e249aa84af25d212c4331800b0dee00a4942823f24fe4d32a88c457104e11429aac0972912359c6c386650c723e2c9aa8ab3156a2ab484d941115554d5604b861d15ba1cb4119805c9acf361c7d880970c3a186c332854706561ae437686eb1f163e2439493550952359c9a65355812e187c195849f2912526c02e4d879f62)) (q (ReplayFast.packedGroup 6 0xe8442646279e9638ec7f086270d3638ec34c800d02223d2c124894123953f86377978e9c772ac43138f4b213609249ad8b2107c2203c4ec8bcb1c761ffc87d92948c4f092402e86d10c4e06d47f04627849201743688f4b0e02189c0d78fe196424d6a313c6d116ae264432f81bb04d639fc0068991037609ac73f85b315da189c7cdc40f29693d2e67682489de32f2c8228aac9cff0b8c97c4b57a6ee06e45904627837609ac1328991076a1f3416d810f2ca5186e2d988a68493092434b861b16ae484c313961f2db9189e90996290a32189c30e851125ce5eda5abc2490d2e186c5ab85b30b6a5cdc28b862d164a08ec678872b2c3e1eda5abc05d0c3609248608697114e39fcb9b8b570a22145c11d81af0e56535c01787b72c3e49fa73fc2e3022259ec5a086372d62587c2888517005e568c01f4b5780ba0034453c51908fa1ca42bb96288a4b4af411d81910a2e1cac14c87b68493186c1248ad115a6149434c869b001a3354563868d2d1a2b3460689b11c063e6c31c84fd200914961c58ad104ea293c02e86d1036e28dc4078ac7159a1e1c346968d13b6278460689b1138e2d2c7018f031f361c3c86886dd025214a4a144275958e2b343c3868d2d1a335460689b11c063c0c61b8f9b0e1e04a429488c1120a243489b8b13169636c44f089c510221efc1ab82750549092630d860121362d5c1248683114e19948d589fd13f627fc6d889b1138e38d45648acf15864a5427394c50e6e0104386870f0f7a154429284670a0205e47f048a78ffa0b5484d88a71de1366e660885c914f1aec16a88a7068e328a453d09b0ffa20444ec8bcb10ba0fd4b3d929484932d5c30d909b0716017430086d1036e366c33291ab13fa27ec4ff8db1189626c44e3880f14662b245678ac309ce072439b868d11721c3438787bd049215442928467114d366e5ab805d0da206c40dc82d50c363d2c5648acf15861cdc73f87f91b3539fe5679163001a5af48b1800d05aa18e473f8625107611f44f784b31b62139a7a5d09b1e9641a291bd4890bb5458e16a81111cfe2d02834c1b1164a06c416a967b037241a4318862f02124fda834d48905aa200c91b880a96af186c5ab86ef20d25bac3ff87fd2136458c778cac9159e2b0c94a967b16820fd431c8ef110b9458e3ff87fd21364a547a5967aa0d32d5c377861b21365bac8b183f510ba27f46259068add719948d589fd1b62312c40796b9950e2b247ad8ac29c6b199471a516396ae1bbc30d805d2d724c9c36881b5041620048b186310c6e14f444b802f027a114a8b1c3a922c55ae6b5c8ab0adcb2d04b64c00d2d8316ccb5ec6310c5e0424286802ead732d5c377861b2d7256940d596bd077a0ed40888109077e00bc00685b32d8258e2b5ecb2510065af431886370a7a4aa2b60c50d0c5e18e469156bd847e0eac1449162ad732d5c02e81b50da15a1e31c84fd0c5d37fe5428ac1001a297c3468d631ad6117490084bd15d12d5e30d909b133e2d5c34187f70ffa1ffc34d9295022259ec1de913d076e199410f823f077e46ac14889fd18965a1c5648acf1bfe2b0ab43cc5b1fa20d1c19e567b82222d0489e83b70c6e522409e96578a7a198ab19c69900192d5e30d899f00ba58cc08786d113221f3417083bc933f426c4cf8b56ac67569402e861b0e0258cc0dd82e102e2264484d838b076a0efcb2b8a3315922b3c5618f030e6e1a344f789e91d4e37fc6d88bcb05460a8411284e723562174480911aacaf0efcb2b56598b5a52242ed92710ba9595e559880f13b6303455796499e062ab2b19c9912136197c016826504d606bcb248b572b4e0ed408888012c65594e0f0829d007d59264cf83b510020b8cb19c2db2c43078414e9613807e2bb6576800cab4b017436852b1981a3c0a7e9c3d51db618a25abc3f508165a1a4cfc3f510ba102c7e947cd9322267c0dd461bac262d5c34b91890dd2017495882d50da206e40d881df2b4a058c0b0856107ba4ae418295630a220cec3e6854d1016186c401561786ee54fa958c697231254ac4f28b110e5e18ac01f816319e24ac41de561396ae1a5c8c4952b0dd2017401f961705aa1b440dc81b12c25568e0af95a2ac2f1a5ca959189007e1b4408789911622585c0dd840f19e1585e13581af25620eeab09cb25021e329ca6b86371016144420f92a8ab4b1a5c8c4952b007d568e09d8064a3131e9c8c4552b8a2e1e943944b57ab461b9c54586e9146e2b445638b570cca5e74b7f84bf1d2a0714407809913b232c46ec81491a261e5c2d3903501422874205952aa28310348a055a396ae199437386e92b462a1c5618795115632aaad1c66524cf203c4f089d916962f2c658885b10be32343ca8a83145e052425f8e952b46344a46dc3cb11b52d5e37386e900ba499cad28ad115a6203c4ed8c0d2f3a5bfc0e285ad16ae17542ed85ff01c65464205833a96af0b6c2d68639291220fc1df840b16ae0edc40195d782224a52ad2d2670b5a1b9c374805d2f925644ad295b18baa176c04785feab4b52240dc92950da1568e0a587ef0b4e22faac8c2d50b5a001c0888b41011239fc32681b92dbd563689e94889213231448482a6ab0f09aca4452678dce1ba4be5923724ce5e726cdc5b51b3548de1e982d508160d849668af5076a328c1869237022206e40d880950196) (ReplayFast.packedGroup 6 0xdac50242fb8d2e3f444ec8bcb09ad053634b8a67144628ec1ab881113c227645a58bcb1606339418a82a706ae20444ec8bcb220632c44f08b4b097e3c6442e8c5b0dc2053417d4ce5a20612fc51d83571702294435991d51aa610044f3c8c90e0b1a448ad464986ae0d6c50244d7854e0e6e5798a21279228e2153c78513cd051626a84d70a5a161a062d3f704ea1b9c37487bb0c922b4453c8ad3158e28dc545979d2dfe072c40789db13c227644f18c0d125a23ec5a58cb111c232ac3cb8ce5018a20fc41e85370e8a1c141cb839b0fe6047c0a28d4e818b12fc16983bf078e0f241b0830b061a064c0dc8067054e031450e915715365cfc6cb814d1a25031605080c4854f2b9401b88bb121a148c153953f1f722872672cc0d0396071453c83f520ce20fc41e85370e8a48b404c814b06762b941a3836511762874093812319c948b625f85eb096e3a542d3814f2069419e1fa81c505a60efc1c689cd06c25cfc2d285a706760c348ab903500a6050405946498dce34dc9fb82750dce1ba4bcb864915613a8e1e383c9071e419c8064649901e1b9c37489e11696192451795cd1449192637386e90f76192245fc7b10c6119269aa89d9179627845a5895313b624b460686a30c02509454184bf2206499c3399429107e20f429b8ea30f4221644678967131626f4916875509a6008480786490fe20b4424088be9d472a0c1b08ea2a8532a0c4f088fb05a60efc1e383c906c20c2c0c981b91d461e8401b8ae5121a22ec15385231f7254fc50a4ea393b232c45e589e11696217413d8f1907ea3a8aa12c7951ad6358c822885b0abe0ffc2ef84c1139a0b4481a540f94460d4452846c38d8601729fbc2750dd2581a9aac9e125832d2c53395cd14e143ee7e889e113b22d2c5e592c121f6484e5238a391c9a287a87dd79b0f2a2bcc9e48a2084eb092436282750ec64574084921321f64be6a579162a427042416a92b910de0eec38f9212a1f7092413a915d0eca1d8c87d52f1a95e484c38f851925cf0eec73f943ea1f72ac40848733295e43ec8e592130e3e145cad3917f2969484e8028635100216cc1dd823b0019472ea6b863310021c7c1dd50fb8c72203c4ed8c0d107643ec526834d14c543ee4088dff93b630345dcc83b156509d612486c504ea2ee41b08ca2977309d45dc82490d8a1b0c35b90fb0dde0b548e5877f005614fc2a590051bfe51728e5c3d305aa00b401482631b0e39fcb8a840f081a16b40f186292c2543ee13a8bb92d5137fe2d695888e23426c42e42759562092436182750d6e2ee4377871105b6102c6c3877f0a9614fc399838b1bfe401420582db0c5e1fe45928e351db60efc40789db181a3e5641e8ab29c6b0d1419e836b1f29361e1ea899f84c60ed2388c65f0e66472c4cf8e350efe148c29f854b0e2218bc3328d87235627f46d88c4b1fa22b0c519965f14c11c46af586010b3220043888ac9158628cc525957314c11c4684d8fcf1fa2316c4ed89e113b243ec60689b116962c0c41e83bf025219c41da821f242629243888a46a4270f2c9868a2f14ba22f449e91af0582456a71ac02d07aa09a41318e7f076a569c40082e1021e588213acbb904921adc38082750816484cbc7877f0a7e152c2a292e71c6a4be2973c2db25e218bc3fc85b3281e593a6ffce3525cd09d65dc8dff04ea4be63328ac915a22b0c6c489fd1b625ae213ac66504ea2b4c5268a6321360d3462d4275871638d413a4dff97721c0432f82490d8a37fc3bf853f0a96151480286330c5e043c2d984c70af651e26ffcab107aa09241318e7f04d200a45dc87010d861ccc6ff85ad25f24e4c55952f98bb61754049838101ba225c22d4dff977209243998a8f1bfe2b4c5628a4d14c62b2c84d834d05822f144078c5b17a643f42aa89e1029e52345a58b129bff09241318bb90e660e2c13a8701151e0f5473f824703ce426c668880f179e0fd4acb909b13b627845e78c0d138e2d2c2018401107a20ec6ff81290c8a3bac3df52f185b618cc317810f0ff216cc1d8966b25e1484e131826f24254b9e569827584ea293a909c2db2d6e0ed25dcc2490d8a1d6437486e70eda2ee43bd516385b6544a5dcc1092f964aec57a95e1068e0fd4bce96931de22ee287dc9db13c230345a5883b2d8941a6229845702da0e227f0d48919fd38ee25f8d130dbe166c9f24bc788221fdc90786770cf222347f04b57978e32aa313c05d0da2189c0d881b916ae1b9c12483d305aa38cc088810920d200bc592800d0a1a132423e462780ba1b445ab86e90492189c44681bb132210440bf82e1077a043c860803f0cee38ea860c7ab05660a72313c6e913220924132826b035e39fc8349619111a189a834d1a32cb5189e4c887cd076a189c0ae87fb1a923f8673e803e9e9719dca124b57849222345ab4e3b8f5221fa5abc05d0da209245ab81b903620f4c16a8e330c3e10441da887f0f5608fa5abc6e9049226445ab81bb05c238ec09e802f0822150c1de90830c3e043ca5d887e9c770b84a504b578dd22644124826504d606bc8748e7f16ae108c212800d007e1ea428987e90ad2405a5abc9910f9a187c313c3b50ff6483a124c05d0492189c34b86d116ae0e8471d861b1e962c8478783e3005e144480297369e971a5c13596b126aa3c3a71dc6970dd21f2c4c8872a8743)))) (q (q (q (ReplayFast.packedGroup 6 0x314361844b182e1b141f890a5213622fc4088bcd214542961a38cf71f79428e84d8d168897112c833c3e910a5112e3298b21229206e485186d10ffa1ffc34c869b170e0c2c0068347089601541388245007a147431b86651e0f2fbc582439ba05a09241cd86ef2eb10e6e84d8fd1117e27645e5839a849303141248c1707c61954084902d0ec22ac463687111e0e46aa82dc9b513fd40ee5178dbd14b93c1e33283f51e0e18c2816cced0189334e66989b2818b031455a48a78c8e191469445e58d2e14644539313066318dc098915c818b03145584275981a26c47518f02829b17cc56b40c5829a179416980c50d8609d41b18bcf0662203a5e7c1b70d2e44b4368433193b22f2c4f08b4b13b630340db977f077e5c5c37786c30e220fd4b1e883d0e661b4434c869b21ca4bd213acbcf029a179413a80c50e020cc44074fb9815a003232fc2d30da20c3c3fb86990d3640ea198c4cd1f722acc34b82d30d860cc43c2865f0c361b4439481b903621444017800d010a5c22198c69713b22f2c16986c310ba216c1fe83ff0cca2abc83387330c361b440dc81b128b21444198802e9f7327645e589e11696276c84d871123560ff41ff902d146a3ee4562502d93b22f2c8d583ff07fa426c266902d20b6419e4ed8c0d13c2271c4ec8bcb10761ef498a852f23b223144b1505b8e6e2ab2816d09b13c22d2c4ed8a3115823ee60e48d6b0bbe452c16889cc979f09d4536465f8d8a1d8caf045e5829a09d406286c30cbe1bbc2f28bcf101d3c66362912a99ef022c1894bcf979e27645e58cf7205a2b2a67bc9d9179633dcbb488591e321e2c52f4f1985921e2cb288a3099ef27645e589e11696271c4ed8c0d15e6217442d8a2114be0ff486881c919ee20f441d87bd262a0f24297900c99ef297c34b87330e9a186c36881b9036251640068511008200bc08c88bd223e228434786da8bcb29cc5118a51281e1e2c8d788110fe227844ec8b4b17962c0c2f24bcfa1365e9c45f8bcf101d2ff6ab6835114621cdc5174ad78b5a2b5a4e2d3150abe27146d88d6a979f426c4ed89e113b230344d889c7179646ac3888af314ba297cab6868d1e064c5475148bf944629c4af38a508cbf053413a80c50d861c04bac865f15965d14985465f836e418c34b86d1101e1d8c39989db13b230345e5883b0c72197c40083752259197e45f865f2ed122fe42d865f8cca22fc8a7414d84ea053437796068bcb288c528878b039a216c19285e50dc105364078275018a0534380865f20b60c540f38697179e0fd478c8bfd0ff220042d985b5001a3ecc67b4f1993b22f2c5448acb0f16440c8334bcf93b22f2c42e8bcf058642925fec6c304ea03140a687010cbe416c4ec8cb11796276c62f8c0d062a1a5c1fa8bfd10b642941b482c3078a4e446f98b470e6618e41ac861b0da2064c0d5820105f2003419d8067015a02642ed907114192ff64ed8c0d03ce1a5c33288591e323ee49c88df30e6618e45fe4fb99f7228f25a3cc5f181a4e445a38b94a0b7079c533880f14e61e2c18a89e113b22d2c5e5885d10b6053c25f8ca90ce21b84348828311e93c6698988a70c72395a32fc0c50e02079c0a6869704ea1b0c5c0865f1e32203c2cc8bcf07f6297c5298e1b0f163ee633890669e332e0434b880f13b627646068bcb179e5d141fd8a5f14721e2c9c88df310b61ccc31c86650c362ff6368862f0c6206ac0da8511001a041c0174bcf93b22f2c42e90a520b60a9e4ed8c0d18960f149c88733054d197e13a80c514ce29cc51d8a510f160d3440889e113b22d2c5e58cb110ba0c7e25f831f1e31053613a80c50cbe05343778bfd05f6203c377909b0d86276c4f089d9179e30344968b4b17960fd4afa963d23560b0c1e28df32722199431c87331f721ff42d986d10356593a7dcc6c30c5e18c407a839d043e3ee4368929500b64bd27dcc1ab0402082c926829d02b2016c8d1803e929b04ac4a64f65a6124bd22b2cfe1291215925fec2fb101e426c4ed89d9181a2f2cb818f6515e6566452e493b947e0d3452a42fb94ce29cc93c8a70829b580c87d831503d65e84bd187372136288c51d868d06ae20445e28c5b13b62784b4f8c0d1696053c7818e032aa614bc49d40c584ea1b0c37380c50d2e1d640a68ad115160bec36881b9036251642888519005e53b4006892f0b6a041c0428fb915350bee5698a790dd21d6434b86c3149e0b0c1e286d115a228dc527835703262ff20a6c6c3029a03143ac86970da206e413a81b105f606e40d8922c86635d4c592800d0c623824042813d00ca0cc4186522d85a61a5c3ac94590a2200bc28c800d020e02142da80651c120cc4b884fb9897e3ee403242fba8b2146417d4e238b6a388a497c5ad125d38fe5928e23001924be048923685f700342da82d92b11053613a86e9029a5a520a2c8cf12ce0512153c92f13fa0e5c42e821f1c7d053613a80c50eb21b9c37486c3029a0bec40789d91796276c4968c0d062a1a5c30082a7146a289450f83c51be60b0c88190670f0a1cac10f8ce5073a2164708811f1d2a23940255067897e27845a58bcf19521b841fe83ff09af1a4447a42a7901e1a5c15384d69f7302646cb4ce5878a0b0c1cb44d793c227645e78b4b179632c41fa83ff279228f425f8ca922063c64370868f0132071481a833b013a) (ReplayFast.packedGroup 6 0x43a49898037056e00b40d989b90b6a18c40868f4f045a0caa4dcc00d07ca167a2d0cd9d001a167e0d3823104e113665448a99149a1a142468d85101e33340cc89db13c216842cf88a1208e2f647848953137222d42e4875700ea13629fbc69d0a3226528e5c2d927ed18b633280c5006e1bd431687330ebe3c841ca8109101e276c62c8c0d23964b9c55e51cb8e6620ec41e8639077e472a973ca8926222a6264cc511257918b601b862d0cca0e54119802d1932069c58b4c998cca0e54119945d001a0f5473f462d806e1994407940b13b22f2ca2e8c9929ae18b411d964e8c5b20043fe872b0e5e1e14316885d07ea0ef264cc66528ba4b9c11d82392c9e52d43318511193152d609d81090c6e145c006941f85c659eca0f803ea5cf1994a2e92e70cc6144495e872f0ffa3262973c109027a4b9aa3cd4290a221cbaa2ec69d0a3254ac8c48096a897512c017542d821218daa14c2d52abe00baa05d0e9056e4c4c119802d281550968c4803ea81752bca0544d9802614c426c540b84e239fc0d3800ca6630f6c15b8233036609c2273cac30f2a1e6c42d8db309cd4bc601f810f1a8744f47f04c918d3e0b846484bd5a57a3b2c28894ae97070b8cb3d4b6b8f3e130c36d4b4583be0cea01bc0371561275695e96cc872b5224a6c4037a256350c60980c50dfe0e546a18405006e1d7c79080c50dfe24fc0f594890e661a144ea8a3b2302288a4eac10925e124fea4485ad125e0244afd4037806e28aa0dfc92f005d00de06286ff072a350c202803700ba24fc40781eb080a276c4ec8c5f1796216c42f878507ea290c536819f06ae52bc93c81bf057e2d148e4493f901e2acc4ec8bcb10be32344ed8c5923a606741fa933714da3e3c8068a5902320d845c1802f13aa097c0d68b11001900de06286ff072a350c01b84058eba14442c784a10c9a153201bc3951a86199401b875f29123f843d88cdb0d0a370c8e44037945631b4407805d0d0a03141ca8d4313c227645a5932d16d62f5442c81c90db636f42af814f006e24fc20285df1b4e0b448a54bd5ac0e21743c289e116964cb44ed8665281618e4a44824715662f5460691d3107e29b41e488bb26612dae33294af16d61e1442e83f524f24ce66fd92b296d752bc3329339037e536415c823320e6443a0dfd4af291250940df82b916d5502e67f931307364724ba695e4a673199495c82d5284a4c4c99c940b29b15096a448233284a1cb26a1cced1a85509631283baa3b314442c7854ca34745244294d43818a2aac5158a8f101e47641ad835706a20d1c34291a3018a0e5437f89db13b231646068bcb1b86216c42f878507ea5094015802d0eba14442c795630a9a1fdc3ff869f0d3a18e40de8d4314c6293450d800d015a300a6a1c83f1a86290aa12d1a323b20d5c1ca89d91796217c1fa89e116964cb434289db1962290c99b859b20e2179c536898102960134167914aa3b31a148d1881118b627643cf87a1179632c48ec541194da503e1e4900ca7ef015418853c994da40346e6c6471b994d5679096d0a3b3476442f5337a5720b5493cc3b7076a042493c51a399da28ac407912b15662a3c4ed8c59033a474c4f08b4b265a27645e58c0d17b244b48d149cf8d3a273a996c1cb0f42488a984c5370d594ac65c282d308164b341da9279846600ba8e9cc0d18b21d448e991fea25b1a144ed8c59091e27645e589e116964d646068bd910b244b436d52678a221532927c535107548de1e6932c9b8711fc6e1805ca45b097c9bc51d9a0e235ec2cd814b009a179c18d8037229624fc1678404872b0e54556512d8abe44b28d1cbd5225b19cc57288bb1b8b191c8cf883e891f123c3a886ac872b03143ca912b072a44b46e2479b90b627ec4d88c0d13fa266ca0892f71f2635345b9853304ae04a42ac879b237544b66768a351c0e203a893cb69100240b2703c9db13c2276462c8c0d16962f2c97b8f931a2235346b59359224e41121cace0719aa404440789e113b22d2c5e58d63072a35aa5b4cc59181a4d2a1cad0450f2a053c2af89b1039a072c01b893f080a177c4c082d1072a40d42338b68a2570314555506f9ad6157c6b1881113b6276462c8c5f17961ecc6a89045029e0a0c88f803715ca41bc03b893f249e101484c82c1130143ee8e485f31fbd42960cf92f6a14728b46de8a5aa05b26c46068d112d0e2dca7d9c9fb266e4ac27b2d3912be9253601694f088971e5453840c5818a2ad21cdc08923910926225894c818b1b0c062839b0ec21a5c36882491eca06ac0da9459164258ba7b2c6c3018a0e6c3b086970da20924b038c8987d225360dc8b211e1d112e13587610d2e06c48a4851128b10e6e558839b018a112c169836107d20c2c36281b91642214a225c39b205a0924062844b18da33ac84d871123560fd43328c890e66305c4228847129a13f440789db136250b4556494d8c5e18cc3fc88011299322667586ef0d86322442983ed07d6518c85182011f661b4400687fd1ec9428e92693f30c621fe44008e8a991333ac3298b21109206d415a86d104e21a6c97a9295048a00f46ba444b8492581a1cdd02d04920e6c53a954f14c20fec3779692873740b412480c50d860e6c22581b71912305c3ba8655229e0dd409692b5100257a43184c89836e1b443ff83751911112e1cd902d0492)) (q (ReplayFast.packedGroup 6 0xb5c047800d27d2340429f84750efa13cc15a85a101ba079414b8450aa030dd41f48653164206cc15a85a12bc20c2c16b81e5052e0a44229884504e153664c583e9018a00dc37d83750df25364a7888530e6626640c9830b10020fa4185831305ae54029abc73326ad54061f488530ece2be43b48f31010a3ec4ae54f3182123cc4a1454f186ea0fa43278b210caa06ccb9654d986ea0fa400c94d910a6533c57c82d3011605b409f955b1db95366a2783e90ca62c8442281b3056a1684bc295e10b3e0792a6ac5090a1a132aa67c8532cca022c57c54bb87ea3b12a27d44f253d262e4c58ab4a96b26541ca5411a8d2522289bcc0d107a20ec12b81290a66244c606883d1076095c32383cf226e34a24c5c0c5155600dcb2641d783ae545a325c0271316192a9e4c5b30b6a533a69ec34d1a794e3611d8190a6df04cc09a830ca663224c42a845b02da320a988c5f325a511ae3428981059e0b4462c848f0c8e34a44ab913711323e4c23552e7a08e54e444c517d8eba326201bc037156944de24385bb13020b441678898a25b21443e988528c530b84314512b85c20eea836c16320d9406e7cd83b69f0b0b04342819f069239342df89a49c0f0a4c1db4d378586369a5f0cbe1197134764d68927064d33f611583b49353193c67e933d109a320c734812f2a8e4722455c77307d621523cdd4af081a115a2dfcc5918be16fc4c045a186ea06cc10944e79b4a0b8c40142ed85da25aa01bcced006d0cae53682c31485068e0a8803e806f031430081a3065600dc55d84e7159d00de30080c5006e1bd40d1832b1a6e168444f88ab2b9d168680885a1135212fc74a880f013227844ec8b4b179632c46b58c7510be05245a981c507ea493452e45a195061e5442d879b2d210cae1958ab089b30b749b7432b818a2aac63685a11c0e0cac38181a3006e1bd440789db13c22d2c68e89e11696276c62c885f07ea16b43428dc32b623e1464684d89a3b217c1fa8c8d1a3a3e16ba284bf1d2a31d404c81c52499136653684d914853476a4482470c7230348e99411107d1686636832b034600dc342880f13b6278462c8b4b1b86168442d885f0f0a0fd4648800d02220b8c89e94891a3916862d685190b42042432886349a3b16b437a82bb1a3a336c2ff8381295e114406e91c89a3b1d74288945b0a9a1cb41d587dd162926ee25f8fbe936f0b6c2058757a95e49e2195cab10346031401b901b0655136616183c513b627646068c5f125a474c5e58df31c5a217c708900d1202049c08f82f90332089a195c6f506562a04548880f13b232c4110432b8e061bd40f387bb0d0a34745448a99065629342468d850342066426c85370eae26dc4dd90471f09347637a880f13b6276453f8a8f23a630345ec8c590d0a12346c28d1d04b2290c91b81991a52411c6d3911b85da171a80dcab3018a2aac80d81a30d0a381c4d4880f13b627645e58a8f10be474c6068c590d0a34743a993c8a037031455580371c0e2a3c34282d51b0a064c1e9938c9c0f00dc69dc6f514fd25668938741934a32aa125c02d2809068e0d18ab0841b1d7c99841a3818a00dc37a81e70c02068c808820d113e2a0455b8abd101e276c4f089d913622d2c5e58d631ad64114141855f223612e40a788c9120225644798d3b02f207541fd8317226e1d1412689ea841b068c0629011006e1bd40f38601041a2b14544909d101e276c4f089d918b226c45a58bcb1ac635ac82282830abe446c25c814f119224044ac88f31a7605e40ea83fb226e1d0412586ae841b068c106880e99b716b42ea4b57805a06cc16a8f9c8c5b2d5c407432b99b64b9a106ce071559068e0628aab03463c843af87330cca031401b86f5041a16b4a448fe10c5e04b430291c8841b203c4ed8c5914fe4c4454741a3a2560cac02e8665041a068c559420d8b5a52247f0862f0a221ec48e441a3901e18b419593f30cca00dc37a81e713b6303410682410c7229b48be800d0d3e068a153d1211a51068e4ed8c0d151e068c1619121225a0a9a106c32b0c5a199401b820d203645f62da86310c5e041ca6a501b8dea0b9c4ed93f303ce068a6c6c69f2a56363401f41a398b229fc547800d0d0a474c24681711a3a2e3c3a981a322fa23c47c2d01b1181083601b862d0656276c60693f30cca18e47c2883f05b20efca5a8511005e04ec106886ea96b0b642da863700aa59ca106c20d06194dce0c99372a7e7002c34e95009f0b18b44ed8c0d0c7220fc01b86f505ce20ec7c283c90ea2096c9f9540b85ae06a4abf53f394fe2a3c006848d1a5205c48238ccc9f0b1d444ed8bd914ce29a424685c9024a523a6c6c7a72ea90cae0628aab06562aca2d0c69d0a3211f46c68fac86571994316832b00ba00dc37a85a119fe3e149f9805523914fce67f9313056e00a4016805d02260034ba6815b02a2167c3e5845907024a248e44f858b5a56c22d0c6650c5a0cac01b86390b423c2640789db181a09024dcc34d1485168631c81b3101e276c6068d9d1b9e18e42d682b71b3a168434e85191ad23e1458a8636865718b43328ab3006e203c4ec8b031796276c4968c0d21d24c4c014832b137200342da863101ea4fcc08694951e9e08b4395918f0d062e046d395dd0b3624ec52a91d32dd126e634f823120e61e145368af314b242440ec92d68657) (ReplayFast.packedGroup 6 0x16b402e895d1a322bdc6f8803f1e63420c27785d49be3008444687a30dfe355c15d87e89b1b16b431895930bb53466010888d12ba1e8c5ce865129124d546ab858d2ed62e74a10887e96cf00843d18b670dea346444682bb0fd225746abcd570cee16424aec02b005a25726abc7a310f221fc3fb94572a5642e2256c69d0a3212b268ccb670dea00843d1888d057610449b587e910fe1fdc33b90b90e512d9e3ee80210dfe24fc3d1888d173a2d9c6ab888d12ba4fcc3d18b9d1b1a1fdc3fc87fb10121cac7e89451047a5d4c4ec887f056600345818cb10cca496c032809917023f3c52c907127ca0c925b3c7a3111a2e74879858d1be21fdca40493f80421e8c208936b127e1fdc3fd87292f0e14441eb9278927f00843d182330e561cb428b9619121f1fdc723920e8fbb00843d187dd0b5a2d9c3e98f210ebe1d743288091125e24fc79885d725ba181425586ff0e6218d40059451025e21ec48785fe96cf00843ee87a300ba3464497888d173a41bca448b6712b941be1ba892f03660f945ff8313011e05ba497c029125d346602e87dd00421e8c37f8405029a262c014888d173a2e1415c90f302de1634a108456931724fc01747dd80421e8c3ee87330fa61f5c790875f0eba203c4ed8c0d173a0f9c4c5837517fe114c099841918e6343e7a5803e98e71fec186498b98e61e8c5ce898b1a1e34649a381bd030a4de43988517007e10648604d19973a34646abc87b1e96508268cc7f90ff62e1c096925b10ea18c2687c3e70c7204dc22d84571ac20d1c1fa883b219931ce2089336921f1fec04596648fbb00843d1890f111a2e746c687dd0dea0aec3f48c73005616445928af698e71e8c4468b9d1a3225741f28d0f02de2ffa4aed78712ba00ba5cec41b0cf221fa3eec02100ba243c37f91d9170a2e74639801b1a3200a49f987a3037a355c39594510fba00343fd97809aaf22343fb8f4b20dd31ce0148377011605b46394b9d80ba243c37f91d9170a008444687a326aa1f842c68d57173a41ba4e7c5b3139d2e760178b850f461fdc3fd872b25f6097c5ce8095170d41be44694df1be3508443d4d5786ee116c229816b28413466208936b266e1fdc3fc85111be11f76010920f10f63e843ee93649a1f1e8c83981b31a1e54ac395872925f6098428c8b9d0019343e1bd869d2a6e30d6040800c973b16d48e5803f0cf218c2235c59b155611ac5364b6780ba1e8cbc3802f0fee144493396e70fba21ea487c02113161e8c874888d16ce2e7409e813717fe243c39587290c3a21fc61a945098e722345ff831308aa06f461ac41b1b192e76874978712ba198a5b3c41110fe187c57a498b910a513a4aec7f70a225152487c7ff0d3e06f4437402180422ad2486c08d26e9154e03785048a5b193c2d68851109a0f7c8a485490a7e0316ae591c8804303140108aaa84fb46ec4ae890c8043008455840238d0a008a01bcb1f10a1008e5c685050d59008606280370df61be4266898b26ae2e7413e8c350e66343c84d8b67155e203c84d81e713c214b44e38b4b0042008c3df87bd18f631cc13b85530b0a243c4b34b678d0a2d9a687c0c5006e1be4266898b26ae09f43998af90232290ca9c880f0a5b1e2c4ed89e118b2271c5a58b8d23fe1ef463d81a10a5a154c8294c358c72193c59087692022426c61a8a4284fb262c01b805d28c209f4557880f2136276c4f089b1138e2ab439a92c30f7a13f42be854d2bc52d9e5248a470e6a35fc407819313b627846ab89b116961ff440085b30b6a2dd4639800d043e2d9a13ec03728c22e749ab898b0c72193c84d8aaf148609f45474c35951e343c13ec80f13b627844ec8c5917b226c45a58bcb18f631cc61a8a150e6a35045ba8d79208a24640b9848704fa478a687ca1715820d6468c89e118b62d2c8374c359a1e177c61a546180ba262c06280370df2553caaf802b005a144493385892c521fdc3fe935b28c1557e4c595e32a9f2e749ab898b0c72193c40789db151e2f645218d211421536651d835914113fce32994a9109d396e5908845056a114a45cc7352356531445c89fd038a0a7c4cd8e5b04253ae6148818703c92e765ce8ab091f33fec47c4d5793b627644d88bcb2586362427e8d56973b2e74a9c80c5006e1bec37c83810032203c4f089c7169631cc0e28eb90e6a2ab25ced539018a00dc37d86f913160e0400c9357173a13bc2f984e9101e27844e38b4b18e6071475c87331fe62fc432992669fe7203c4f08b4b18e607144ed86851fe6214a75cc78b1d7226627f9c38116421da415a859f04263b7c5888a8f001a290c73f859b1ff629b25cec0c5006e1be44c58b9d07b22fc41f583ed1fe6194c288805d0a9a1624b1487f70ffa51825ced539018a00dc37d86f900322e7439994d8973b2e74429898a973b54e406280370df61be44c5838100324d5c3298b210ed20ad440789db13c231645a58c73173a07149f48593042615b476f872caa7300dc55755178be617529bac5ad26e9544e1358267042534f65a98d3ca9b3203c3c589db13c231644e38b4b0f7a15f45cec6850f16370c5ce53579562262c06280370df21bec1f4837529b2404484d951329e2214c3998e9b26ae203c651830b13b602a44d884fd0e1a2ab2a89d01107d20dd400c950110a63a6c9ab911d2efe0c2c18982d90152))) (q (q (ReplayFast.packedGroup 6 0x2a2401f868d097e1eac61c820f14c534e62d686790cee203c4ed8c0d1a7256c449794890c9a1dec15c8e3b8b2253ec3f44d398b5a50841208639239217542ff80e301ba023422c845505720fca182c5ad0d2e1e8c3ac872b13ae0c124f2c68d1c750c16ad889e480fb008c010920900461b9c37486c3004201f490787f70ff220248cc887f0f8a1eac3e787a30f521b4473e91a710fe1ea43d187ab0f0a1fe440789db181a34e48da83bf060a20fc22c8639034618c28dac45708a60ddc75f86310c6e04dcb2b4e7d9cfa469e407824594ee2b141228a349cfb1b443ee880f13b630348d38cff23921754ac98fdf02a239f28d3c6391a1f367401f84572f56114a3eec1b9291256c203ec0230dd21b0c0109199234e01f453b8ac5146a203c3ee82458d1a27e453142438d1a27e203ec245004246641fa80230dce1ba436185f90486469c66f841b0832343c3fc87fb00fa18c43179593232a46fc0dc81b1001a041c01f8509005d01f63fd87f905ce203c4ed8c0d0c7243a441f83bf00fa0d1c7de8c732a7e564c845c53d0c6d01f640789db181a20ec41f825b13b22c0c5ec908b0e861a348d88bf5233e36046bd88bd1a520f3c16782c905a2235403e8a52a36329a49f28fc914a9422e2358a2f14ba1fc435942438dce1ba4361880f13b22c0c4ed83f50486337c5c08fcf14da29648458321039a287a121d1a7101e276458189db181a007c31c90e910761ccc66f841b08322e047e7803f0f523d2c8da87f70da2064c0dd80070bda18dc2b387e92b8e10e496a82432d062ec69f28bb0a34f1e8c3ac906e848b00848cc83f500461b9c37486c321ae1944a44877b2362091453b8ac5146a2a2425f868d0fba298c0e68351234e354a122c02100461b0c3bd91b10c72203c4ed8c0d107e0efc8de81b90da258943fb869b10f20914adf51bd8c7209028d8c7a320dd46664468020a11724b45a395f90ffa422a86bccff2392056cac950c18d360912837c6972c3e3e4e3958f31a4ca1b4278bc3d32f76543a73ec0e308b1243e48787d31e420424837490f84721eac2119189121e1cb26eec2e326ad34c662c8c0d136246f248ac5171262245457b4d2f8a2e52d24fac2c9078a4b82011c023156124c6790952a8f2f056c6c646ff926227d441f402380462aaa235ca93101e29c48d88a5c804733b4010846b08221e5c40789d9196227845a589db1362303462c80232022180455686ff156646f497b8f931a220afc16a920d0b76369a37fc411111a1bd45478a7f04423c5c655446b99da1e5c010888d101e276401190110c022ab42358a771532166c6d382c927b511ae40789db181a276465889e1169631644f1888d25ee3e4c6888d4d14da14cc1df825707920f142358a3f004e252c69786ff144e13344fc849114aa435c3328cde9a5f223437a82bb06ea430420b84528f2f1e5c55549f993b22c0c4f08b4b13b60d440e682c913f130e64048d308f2f33540108c3908221e5c37f9455111a26a42d68023202231646e18ddd146a203c4f08b4b1fd619dc33c803f1cfa1fec9ab8f311a5e1ccc1e9918114993fae66f887f14c61e146de4ddd981a008420885ad111a34446a68639077e4664816878510fd30e666a8023004222344d487970dfe1334a2a85b9202231646e191cb14ee28d47f5880f13c227645a58b031bba053450d835b18724f6ea2b8a629bbb28d462f8c591bba293472e835723020b0ca45873f130225242d28490a39700844468023202231646e18c0d28aa34446a694810c720efc8ccc6770cf200fc697c021111a106415991cb08a6115c7db80db23911e5ea2a8021111a26a42d6802320221bd415d880f13b627844ec8c59181a2d2c6588dc31a5e466420893db151232ac25f87850f2e1b7c43d887f101219945318e9502922d4a9edcd111a9a18e41df84530baa0e042ff4d2f8b5a56c49ed8639038a34446978a88a333008c010888d13521bd440789e113b22c0c5a589db28aa40448cc8a771512293465584bf05861e143cb86df13022e742d28d3d0cca19dc74a803f01322d4c8c78a629a7b337c43f8a6307ea34f28ccc021111a008c808880f13b631646e18c0d057651546888d4d0c720efca4086770cf200fc20c91cb233152066068d110c7216b48168785173a3632a30c62b0a99515e4048cdf2d5634c2a2ac02315594f6e15d85ad06ea56c4a4483e5036616845ff831301b200729bcc2cb059a5e229b2c2c121e946f66888f931a9a1cf497b8533077e04a412b83b51a52087c4ab870f237a1c4a85cd0b915014d5e30f958ca6ab2ba436f50c1a18229fc5598d4d25ee29646ae812904ae22f425f88ef285e1b7a8f1c6df063a369a8ecc80929dd43066888a9915121234b6b50b984422a42834ca672bba344a49fd1950a391f764048f4b101221e490787ab2a3d082616190f4804700843d187dd127e1f4c3eb875b1e4200845ce81190e6642e43328677218200fc20c887b23961fe4404880f13b6276462c8c0d196208241df883d157a2a645268a6320e20294011420988a6115c834812b041218d438f829ca39716b492d91c90bae13a42ff86ff02da43361c08458a18304dc09e942308ad42e65ce91b510fe1064b3f96daa0df479c3fd8e7c9be3108c648800c9a3320249ed4b67adb2363249fc93f00421e8c4468b9d16ce) (ReplayFast.packedGroup 6 0x8dc73e8021007615cc5fe880f13b62acc439c9b1181a15cc01e803b0f0a1b0c67188730b322abc5368aad1e061a344e68737220921ce31b862f026218e4874802f1c86044c41f82bd0a96200c00383bf0da2219443991b50375338e3fe87ff0d7618dc31795930c7220fc1df83112d1d2ff636185ad1b1a18dc3288113101e276c6068ab30c9a18e483786bb2d2e5a3a4c5ce7d0dde2ff4359ce7d23961bbc11b80210f5e1eb43c28ce314ee00fc4078a35028227844ec8b4b160607244c5880910ca21cc5318feb05920d440e686b322b61b841fb84c31191262e11b878519c639f48e586ef146a262c40789e1169607244ec8b0300421eb43d7803f028229dc36180231c6a298c1648351039a1acc19286e107ee56ca671ce7d23961bbc11b80210f5e1eb434b86c300464a6c3fc87fb1012219440789db181a00fc90186d124ca53d4588872f0a224abc0d881b9001a00bc08680850c62019409e8ce2a537262c73e91cb0dde08dc01087af0f5a1a5c3618023101e276c606803f1c6a480c368926516224a6c2da800d03624abe7e78a6d168e290a94dc8032c6e060c00681bb021a43a43184e358d2e10a48de88010b6616d474284cb001a17f400d84f327d2164c3b185430da205fc71a51bd8d2e200c8488d0fa62643a4198498b9566008473e86c30d2e08dc3d687af23961bbc011803f237a20244328873101e276c60692030da24994397851129ea343c0dc898a9a1f16b46878639215a43ec67f51bd8f5a1ebc01f929b0b5a1a5c4019637101e276c60692030da2060c006810d237a33fa94dc5ad06621d94831926784be2c428e5ce7d046e2acc36180210f5a1ebc01187010992273c40789db181a1a5c01f92030da206ac00685b5021a18c431c91caa4071ccc8ae87171076040c31c8632a397008420d86c300461c047c98697107e20ec1df8733264e1b440d5820b28b21144288929a86631464989833127e53e4e0da90628b2b13f47cc42379566008401191a71cfa165437782372d4922fe45f8a730f0e29c21cfc7ff0d760c2a11bc0211cfa469c2ca86ef101e276c1cf8c0d0d2e1b0ca1188810ff21fec11b863914da18bc31893130a223e4c01c95932efa1ccc3629391170e290a7c9cf3b22ba040c01f42378d2e20ec41f8733077e1ca43958f3b0da2144428c822d046e00e44c8977d005e0034042830d00ca0ddc05b439f8d2e00ec01e85170e621ca410f873322ba0e7c1fa88810ff259fc57b439f925a303441d863914da296431982c901ea0e7a2cac59517fb008cbe149d1955e29fc7ad8aac939720ec39986d1036e5a3a2cace7d0042008c4e89423004239f4361802313a216544e587f9101e276c6068bfd00723cec39992032886457279dc6971f252ff636180230e0200844e884c9139e272c3fc8697007e2ff431786310a225df48ae871f025604bca534bfd8e020abc34b86c3178e198c09b8131027a529c22886370e3e4c9a5e7c375179d274634b803d0a2e49dc3988729047a1d8c00585978b2e131c79d459597fa39f40108023234e1b0c2ca942311021fdc40789db181a27446c68e5720dd27464f08b4b0dde1b0c4e896a09f331a347cc51999582430652f8243146141be31c92af291127462d68e57215a33fc27784e313a1395e328948922ba418c12f872a8b2b00845fe8e7d0046469c36187010b2a132440789db181a41bc44087f7218218e4a4481b51cae1b42860c80f13c227646588b4b13b616b4ad88cff1b1a2e0407a814113a23344afa95f7069a2d1c5398a67080e0c7a4e8c10322ba2744933974ca0df39f436180230042435c20c8639233252225fece7d0042008c8d386c3007600f46c686390ca25224860887f10f20fd483787f723321bbc66b883b0e662ff4ab691cb0da143060108e7d0d8600ec6c694890ca218e401e8023234e46643778cd7007a430444087f724ee4abe41d87330da206e4b4752778a2e2652860c3f5087610cc837883b0e662ff4ab690c1239706e4b908b812b7141be8ae906ea34f202420b8880a3331c040da82b5101e276c606883f10760efc39990c1a0c61b4486082708fa71f4c4ec5137901221f414d951ea15358b4682501f8a2e27b273ecab30046203c4ed8c0d18b218045368aaf15561a143a38c41272244dc8ff4e3b86ea06a41894d7386ea5c42125c24b0f61355e16490a89a7357bcb448a5e978f1444ab249cba8462202487c2b508a122169118aaa8fa729dc54c8a630b36272a313cacb157a4d7456243a18056152ca85402380462ac2182c885135101f63d5841910fd008e011802100fa0e843e986770cf2243c1828bc70c4e1db43bd87c5021200fc21194af1659243e487803e97073db493b91c8860b008418283a18ed60e823e9c02300fa00845c187d323322f1c31387c52c3221fa5e3cbc700411f4e010802300fa2e0c3d487d3082221fa3e9c021060b1f4c1824b838d2e1e8c3ac92af28ba1cac107823b007e2796212800d12bb16d45c143a1910a0e82182cbc70c4d083e34b952a80fb008c373802100fa19dc33c820f0ed622146b88d731642194c1338e3a841f008403e80230dce19e433b86650dd21b0c8cc820f060a203c4ec8cb1203e27845a5961d1872279453f43058d2e1e8c3ac895d1aae1cacbaa90f3210608f2107c6790cee0c1469c8ac5146a)) (q (ReplayFast.packedGroup 6 0x4f8ca10d37b156d27463ea85e52766088ca068b810d0a4dec547859b130226944e8540d9ace4ece3ea93039566269e4d38aaaa5c30a5c0f251c595961e2c569512595721e2c55f4b6397962d8a871c54b0f0538fe3a389f48bcb088c71f85ad238a1b0c2f28805224a088c1bc8e3f2912471411181b90c9a438c2f2467f8d3619fa892c5d521ae209443e50e39ca22e142e7831296c72d8c55f46b7a1361e1c563465f8d761adc32f50798112003279dc2d3100e00e420a81df224938fe55985e5238a3cec83c88738446222c11186eb0faa1bb440288790f0a38fc7fc93d510e6269413d8a59039a5cbc7ad8a2ea0f317949bd82229e7717946b3d3730445327664e86da8bcb2acc2f28223238a1bac3ea8d669c7f29cc560868d23bd359e55a8aaf21362ab439b8a7f129a29b213ad10307ea09d489289a520f125363468f5b134a2d2c60689b113fe3c0c871870e90432ad45578aad129a026453f882114d925365cc8c1d038a0fd49818b1290431a3484d89d11ace26945a5867104ea27fc822461b85ae4eca2f2d1c50faa186c11192e10d2e1bb4375801f0d861fe43fd8821103e17944a68f190da206c4a2c85170a223cec0178039001a4dbc042810725aa02dc032461b84461b0c30d86970d8650342f28f871c7d503640093db86f23c6230dc6970da2186c0d88e3e9e771edc79d52e18d2e1b0c403836705a6382478c949a934f592c55a474b8b36123470f92e5134a1d2c3a489a6a19f433c41d51c595662aac111940d0dee0df48e28ab527b64044402888b10f21e1455692e114fd503655587d50446471455a93db100a222c1bc937310f21e14a0651df9462297c69c91dea81b2ab489396a0a7b747141118ab526f720144458ff92e4a21e29b9c88b19bd47163ea8959ac962aaa3eac22312b232f43ea8ab49a3b023c1bf85f523891f5611186e51556088c3788a7f14da088c44a89590faa16b465e86f30dca07ac8e59373145612fc3428a1114b20fec0e68d5301460d3c68e53738b5a3ff404785f525a655e4a4451cb900e472a993c379170a322e2468c8b057e369c4cb8969171e4dcc2e34c8b891a0c3418580670326322a8c1c17f00191f5611188950446256465e86f314da07ac111932714da25643ea86f114fe1a143798fe594562a3c52c84bf0b363f923eac3790de61b943788807176a0b4c8e585fb0ffa16d42d98e85098e460c28b87a52a561f542bd518385a6541c8c151cb86ce472a993c2230dca2aaa8e5cf8705a63184401924b0d3a43924accab32396256455a52e19952449e89389a492b32ab411186f114fe088c37286f323962aac536879503d60de44ac52db951e45b653f8aab091a2ad4a068aac934f2f648b6444ba022269cafe844b25b65d1465489a516963164b3793090b36123497088c2a6135724534516d8b8645b42e349a7a02257f422589a725b728945418a7b14ce294c2cd92db1c99269e4d38ca8a5c3296c1648a6e8897480c957844b0f2a166c25f8a2f1fca2972957ca830f2a2a2a94dc89f157d480e54987951535472e11191b5911220147a594231ff146ce2d6864f1d2d46663c287a9195200fca118b4b13c220541a3835308b205ac50d516d824e192a8add53d173941fe1a48a4a9fcb0b247f28d529e4718bc7918636a0df028c1a783249e8706d41384dd185864f8a673c5c50aa701dc2a9422384462ac211bc777035e1b42111c2370042482411141efabde2b040f78a48985315cc28e493b9852214a37cc02b0a390a960db971684fb193c6c6422380461be437d8f43046e008413e87f9110e41dc43c887d2a7a088c9ea85732a1509f601186f90df63d0c11b80211276221c74b8223910e415c0f38639164255ec1f5822329e20064a804223848e203c4ed8bd90f0a18048378dd1101e27844e389db13622f6462c89d92022088c83f8a468447339c386870f0f7e1ef42938551044609f4152507f956e4dec5494ce7abde34dc524493b80461bec7a18237004224ec4438375299221e249dc237004224ec4438e9692773d0c80880230df21bec11b80210c72193c590865519ce1ccc425884504da09a443f8879101e55ec1fa880913b627645c08c5917b226c48378b9d083200fc2a7915b068e55d449d845b0d5e496400c821303ca001c089863709fa41fc5238f991491456e581901122b634dc2318d7b1c2a2952673c2370042221c673515b9af628fa87dc809084e2202837ca6f14e629a45388a3b22da4d72824c03b0012144c08986369fd73c3c318826b025e00ba7a1c23719c6008273ed0fb19b538d652a8a391a3e281a671c8871d31311e299930897fb1a14522498b83665dfa4a4c365016522fe1618c0d125a5a3ca7e8c9e8d67311c4f745958e6e3e62235c7ad1e8508de35982371cfa008c010898b0e02133467193d50f6a0a645fe880f13b211ac53b8a99158a57ac2cd868d101234dc6d38a4d057e0d8419e446b901e27845a580391c6a11ac2d985b523665a82235c80f13b626c460686a30b2a582441f883b2d1e14d412d9577117e46641e48e03117a2524824846a9c6b203c4f08b4b0fee1ff43ff92951aea0d14b5045958c722abc556862f0e6e16526bac05b1aea18dc29e863097fb08dc01186b319c61ed401c8e7d0d8636343268bfd0a3a1a645598cd720dd338e011898b0d66) (q (ReplayFast.packedGroup 6 0x5afa83ec385068e2a3c2cd914320fa280c50a8dbb142d46d60608223236a515c34b87590d965084b03948b912a492415d84e50fd952062fb8fe6a8af29b411180c1236a2254a2b83851fce17dc41787f70ff2517415d81eaa8bb3f9431786312d5e26bc365902f0ef61fac795829b0f71515e0f59455912a305415d83830fee1fe47f2862f0c6226bc75f8e6f08b61b2c097877aa843508438546e389821b8a025cc37272234a447188ff00951c2e34b87590d961b34b57870aa26b1a5c89a54438d2e1d6436586cd2d5e06e40d89458a8431a5c3ac86cb0d9a5abc0da81ab28b144d60db9473226a2dec400876506615076b579415a2125036932872ea63b0dfc0e34f5f9a6e27a277ec13702c93a1e40181830d992f8e1c381c6809724841648e9d11960e5c025817d03a650525d6c80706ce20ba4e8c35517c5030655980c126e627445d6837907063bf45578aab14b21d1c52189f5145530265488a3f152a3d7c5134bad818220144458223105d27468da80c091bf3d2ca1140c181824c0a0d0c2d30b6a16cc91a91831d0d03064e893e701820d1c1c1836d15662aac5368ab5148628ac52c95d513be0fec6048fc8818327449f38895044620d45598aab151e29b455a8a4306560f14342859b1ff6232c6d388df12ee26944f78969122209043238645175a29fc2fb8a111d6601d498e8d0b05f228ac0c981a10a0a0aec10e88bb013a003c475816701812eb62cd868511862cec2468e1f175a1ab43c2941ca7cf22541118ba106f21fe441a86310c5e50348b98b850a2214fc29c93e6a81b17ec04a8c73170a144429f858f27cf14243f187ed051e1ee204ac055025a02528b9cc7301ba564c0ad845493a322544e84b49857e1fcc5a4830c993f1a14a0649d18c72088c5df89d1068e0de41c18c9e9f0b2aac5478ab5148628ac5568f8514b1274611189d105763f9660293e70cc530162a58fe493a3088c4e88bbf0c7245cc602844aa2e7088c41787fb0ff2274445f86630a9614f42a186370fc61fb414787b90076564c0898007066d274611189d105760e0c8b993e7827a04dc22d51739e42198c7f2c5430fd9327e1c28b812d5a07acaee8a3b2cee2f7c5044c05977e20d42fb8b812d5a07acaee8a23147659dc5048d6717bd2746b038223177e43a45d083790fee1fe441a93e70bca17dc00d88bf1e42198c49893f30b1e48ba45fc3e7027631ca2f2caab14da29fc3428fe48447088c2f288bf0b5a39cc32788250bae33fc2ea812d00ba2be482548bf917e327c90485e4917f088c8b986f3193e1bdc45f85e511063fe46d58785100a38149a683831d32106c5c0883120224f542fd857313a20e84590884b23be0ad413685ed08b618dc072859904260714602540d891a5a6a9d9ca3f148a4e0451e51df9b9637528b9d1730dfa327c2f2822311063fe46d58805269a33cc83b8e9908364f542b9856d13a22c84425826923be20ac1c2801b09e633bc2d99048a3bf20c422d85f702dd45ce67685e49cf720c407485fa9bab00242da8c290c6d27464418ff9109a3a6c4e84d2b8ca62c848a4826d109d327e2f2822322e2327a664c45b2e0205546344c9f9556088c64f86f71992088c2f287bb269a224474c87330d6e2a3ca038a7e9993088c64f86f3155d327e45f960696cf293c5458a372e7e39ea45fc5e5044622fca24887386fa21cc9a6889111fa53c4a8094c916423324070946893a35654a8548bf8446179445f874190e64d34448837920ee0fa447e94c91642331c13694690e820c2a45fc22328921792439c88f24ba2c84a5f474180ae02522f2cab30bca34ac5c0822313a21b0c43987d50dd62d9c45f8a430e82088c2d688051116456c7fc88791b1a0fd49ea86390ae618dc07a86ff14a2375453346ff878a1bfc64f4741948616b41118a73150a2b044458740917f088c4e88b670d8621cc2d688050d2e200c2d6888b1ff2435c20c841b0ca259b23a0c8051ff221e41fa8785117e1d026b3c34906aa281a439c5e50faa088c4e886eb16ce34ac5c0887315962a64544859b097e4dec6b34873844627445b38d2b26f621ca6b3d3e3158934ae111937316cf1794111960b13a31f542f2822316ce1bdc4e8960d100a17c4445937b19e64e0c7fc88790ef24f5400d805d2a112d9e4e885e50faa088c9d98b6714ee2934161940d14c62a2455e880511164dec9c18ff910f258b49ea963d14360fd42a7834b22e52d9e4e893b30faa1bf42f28d671a5629bc111937b20222d9a695cd67044627449d987d50dfa1794a068b811a5629445338a3b1bab12fc6ea51738d0a26944d68c59124e1ab42418e149bab222c9c1937b1ff2282453883f501460d2c6ea4d2b8d0a2d9e402888b27060e0c7fc8879003a106c3c28b6724b218e4a448f61056a27bc22d8db11a56544a6b3c9d1276617943ea8ab9150a359c5248a5f0446201444593831ff221e450b83f50f0a3ce45a68e1e9217227448549d18bca50345c093b30faa088c4e886f722e62b2c55e8a99146a29342cd937b21c22b128b9c2230dee2e048b98ab9152228b452d859b1b7650828b9c2230dee2e0440291730e8e477c44588790f0a1a1437b859b13022694aea86dca3bf29a451f8a2713ea29528b9c685100a29cc8b991de93a31f54a0685e517024ecc11189d115722a4454084bf0b36) (ReplayFast.packedGroup 6 0x7ac5478f8b1f121a0c3328fb11dae405455a4fb185ce07ac1c18ab5155a46d440382812792200c16e8fb11f514f5e1738aab0dca07ac962c89507060aec79f868102c63bfa706c6770cf23832741d17128924042706c80511161a3401f841910f61ebc5564d339d4200fa685c7eb1d061f920c4d4c9031229b247cc8072589062654781891a6619942cd8aaf11f22ad20c4ca6d1a6619dc33c8a8f0cca342c1c288050b364f5c8b8920b1ca217dc37e803f070a39442fb8805269a1ccc8b8888b05ce10640c482af10f603943c293cb042638340c984bf150234dc4cb8b8ca7af166c161888b100a2abc559803f078a10646d3887b13d21ebcb244ea188324f5a685c88b0cf219dc33282e71a1641dc7db803f03134d34a2491711116201420c887b051e116422b838317e20fac7d981c30a7e062431a8dcb24d1342e161888b100a166c6859423143621ec9e589811b4625dc531907106da3a82685c59b05860f144c087f512ee246c8388099142200fc6ca8d0b14b2463c5154d3394da0b9ca4d8d32aa170e142fb91daa9370e1444a950b03d60aec3798f3f0d02058ca4d4d3399da1994547951321860b0c332859b14222acc55580751ff60f143fa8da712ee246c4b4907105f234cc690809d0c8e1412a92c6f1177d547e6908a1c997f32fc7c7551394222acc52c83c51b15543e50e8d9514c9542e33b86792a1300fca80c805083222248b3c7ab10f53b5e2fb80190dee3f14340816102ae3b5a622cd8b188a459a962c6f7258953f613387e8a9e715142c954f1807e0b74a18978d100553be2d284c11ccd539615a81b51d9d53260258ab0990b163c642549b82d6116247cc78b11f101de03b85c4a55731249554f8d80323e32735c2d31cd536a60868da898c3201c630465f8d72197aa33c1632935212e4258f58a57f0f9ca3346178b3a185a35bc7bb0d6d0f761ee92be99eb550c67a4b7b8d322deaa5ac8012cd91f762d687dca83f0444a0f4f8d8be63e32591c361164545ce1bb91729b5311ac6d45477901251da65bc4c3196d39f63278e7c9cb73ecc72d54ad881a52b2719c2d51c653f4e1708fd2a93700e4a995491838e555a425c84b29c951f6016947ca8e30734a3854678052519a78dc2d51e354b3e17392ce9caf1a5c72b49158cee2452a3ac40d2a492bb65928aec962f00b458b52df805a4b7a825c5d32095516e0b196d2a8af0b84b1854458d1a554a9cdc2c3273540a667a9028921b19444864df18f5e37c22d0c2b50b4151063b995c0a8430b0cbab4d699ad24c4a594c1631651507616b95baa7cf16c4a48535f90124d7a9e7c54b28e94f0e34d9440a77716c49e152cd8b5a516a95fc2d32599498621e92609f5f1a7c7d748ab912622aa03ec88d00f908de34d823699b7193c66d41898ffa0622953c3612cc54a8e16b94f2a4d700f4a2251bb8a4e46ea8b4c5d3257d44d60a8961aa12f0544951504388de49aa7d9c26f2085073e45d8d2915ca073c44c4ecf87024f3a74bc761212d073e3c781cf0db936ae3c68ae48287050c07e47998f32074caf6420f8eb2083a25ac045044d012e025944909693676a0e86cc84931a5c3b082490d9912d602588910969341e808898099e714fc3be4cc9819e492a25ac223177e012c25a91710096088c74b87f9105a20bc426885104de16cc6838e9b0efa2d842a485452a1600ec265838507064a9a25ac04b22e2012c3298223096a34ac8a4874106fa56d43fd882e896b12d4683804b04465a2c590934d04d209b43298bf10706396c664821499d71fb479e8590896b012ca24804b04462014441882d1a0e20bc7fc8dab27aa54f4675934d07060e14679842d0ada15cc1d0801b0bf6214427a91df0bda5bbc25a4d0799da012a5bdc6cb1d9e11f2591c1b72efe111c10e4821a43606dc060c21d04320abc0f2404b9566088c060804b16f60de44a6921b22d2341c40382752776208434b8e0905022c8a13ac379100e2a3c2cd81a11c12426c5578aad14da1a3439b82d3100e3ecc13a96269a1f36745a44d0794da088c060804b06f22dec5479169155e46d42cd921b0f16345c4fe89fb1b6230346248a59059227344658aad0d1e1a4489a81c70ff2343c683800d0c8e19140208b0aa26b088c53f9135097e575437052b7836e5dfa6acc5a71ab1382634b8e08a43706c495b51b594da2abc3c58d17236a46f61648a58a36b27f465a89210b36232c52c8a1107f6028c2f586d9065145a6111804b06f2253455a4d078ff620fc1df8c730616020468351038d9e1264a764b7b844603040258379129a2e849f387f7117e1dec33185470d952536402921a80972acc52182230182012c5df888b2186201c8b493bb2c0e2ad45368a8f0446253434b8281220618e49898b7b03560032881c2c30b3637cc66789ef2c4e440c4b688cb1c22246434786911139253684d8aad155e1cdc4a68a7ea2d3290c53682230182012c5df888b06da430c40381eb27922a3c8de8aaf0b360f141618aad0d1a45a4781507d9aa6280a67dcb371405012e5598a6d236a41f43008ab5151e166c52c8aaf14861e2c1fd885d13f624b460689fd078a33ec32386450095506e2fb941aa2872734556507da36a0304111880511163fe443c882d105e30546798419070a17ecb92838500362e043da96550ada13d423f907d078a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x430c44a87f728ea0e8c719955f02221db4365849d00190e8e0dc81b1041e54143ac9337001a0e8c01f4525838e0de4406804b05aa0f4c1868ec303722dfc292880511165ccc2088d4701ba42c2292ca8f22e2203402581c716fe3b0c0d881b906f20b541e9830d0a4a38cc0888ab32abe2abc55a8f7d155a28ac6f3800d0e6e51bc52c862108ba1a642d9850d093a531416682cb114211f433989c5119212cc2008c528a4b0f4c16a852524f200bc3d8840f081a04ec01f85e58a2e59820e3c80d0096071c9f781c7101a012c2f2870b151e430c2cd8a43156a2ab452c82c1139a26948734bd5905a0e142fd470b912a1b948b882bb0706305496287f70ff25154a40945c8bcb1b9434b820f2a0a1d648c486cd0bca1c2c4c8958d093252bc73f803f001a103c5ea45e5912a1b9415d948b205e1fb20e3c80d00963b5c0e3888b22b62014208887b10fa19dc9e58f0d182a290ca2185e49e1b0db49d24ed7951e45c40e3880d0096290c5578ab5155a2acc76b8a5905b6379a76bc7370d1a166c16096851746232ca008403080219c44f786450c8e4cba6f3d17115662ab4406804b100e102c1b68c2b067a02640e28dfb0cca257494a8e410b66003476d83bf1e06379c6a54dfba68235e20e3c80d0096071c402888b082237c4a4e89d5a42200fa0e3ca8f156a20340258525295e071c93c82e310023b2c8cd8697155e00343c585191bf61ccc8ae81090c6a18dc31c86651bbd071e55a880d0096103420783f5038e166ca4b962714862964515803f13fa0b041a4854f29a51496ad189d4838f2ad4406804b0a4a0b8c17088010d2e071c00686650a3237ec31b810922b9149655a880d00963b5c34b823b0356568ca1c85249daf45c4406804b038e19944ea94af24f2103c206803f0a2e2c94acc49d5964a27520e3caaf0f162034025949714b20e0c376859b22e21a5c42d89fd196a08846ca8a7f142217dc0e380191dae44443fc80c127da1b2427c8f0d214d56ce1c281c6ab471d8c64c5439a2ba52bca1c55998c5e18dc0848662a33745c45594dfb8a32466c6fd54978d2e201c20582db06da3ad4140833d001a3b6c5ea83d722b94cde24e9497266d558640288891d0145f616688a0a1c70b5434f823b21c655843d2803f021e0eec8be92b8996712fc2cd8cb2874704442da82d50076512cacc83091cfe15841d15599822216d40328fa5283d512e04080ab00c9438e3d382392ac12d963c190e316c90e8e08885b505aa535c4ae863707461444a2555978cf22792ac6c76d1d4955e601580290efd4e3634b82d503624e32ab2c02903722df2aafd2b9005e042471950b1a16220ba942c37f2aa5275634b87630a224424b14978b250a457c4ea8636aaaf1bb41be9472aaa70b5495c92bb061a06e4045802ea8531d8ca14554f8da201743665543a27a08faa99c80705b60cf2888c019222213ec2b48cf90b25005645a8d29002a066c0fc552b8e661cdc55686971be211ac99155058dca0622a4ec679084a21f2a21c2c114b14fbe40293ef11123d2cb0c803f0cf23fe2a16cda505013fce7f9884ca64700fc96dc42525b5405680a92ebac324b6c8f3c03f1be337c4171811123cd4b6e0878cf1236b00e433c89e522cf146404b4df18f5e08e46f8869d21d3146439850158cee484428b87ad16ee2c94b2d863721d2438c1d8872c9fdf217c42d83f50f0a324275ac69d26453a0e28b942d12612546b9d8a6291bf029cad94873aa0a2a6a3a0c6852939012e0258ab088970b247f74275911a09d47a58b2b2846459a13ac88d11be21f20c4c69712a1012e0c4844b1d062acc0c4844b14861d04439827514da1d04741868d26062a3c0258f8b06f2199455a8a59155a3e3c4fe8cb5044229fc37591b51e4a4c745c287fb061606e4b0b48738312112c52187410d06012c44a8a6d10e6201c86182d3258e2efc5da90110de217ec95f8e8512621a02439c1890896290c3a0868d0d0a1fc43f7804b15561b94962804b0cca1b94439950b28862ab2439cab514b228445158cb707f63e3c1a794c88e831a143f8804b0cee19e41bc95092a5620144458aab1d6a17965578d330c41112e5218a6d0e8221cc22585e5156609d6547804b0cca166c59a8ab5202a201c98e8274966b1d0498145e590e6012c2258665151e166c55a8aaf0f16216c4fe91bd1195112e536889510e61d040258665151e550c340844b21862efc5da92c70de217ec95f8b3525b62b4c544909d25d5112eaa1804b10e61a042bc856b151e2254332844b0dca4e7479f87e30ff60ae43b696172a65112e22586f30de21792225ca8f2a86012c43986810e8219945d092c50fee54cca8592bf1262112aaa1ca8f112a0de4025816302c2055c60e845508b20f9c5c295430dca4e743bd87f70d96128cb5785472f3d550e15d804b0cca54cca8585e4aa7325b42e255338b3629648e5cda314212cd68e587fd126121ce02586650cee19e459a8a6c8e8345c4a2488730e812cd6a959733151e166c52c82c91b462cd4733552b9116201420b957d247a00faa8dc5f714255276164949caa270afca048b80a993534c4fe4ee386fa3b8aa4dce092395343e5ec8c0d1a1e26029ebc1b7192d4f269618d510a0106260c48ab09f630dbca8d4e0d905a255441a4189a992062453687ef1c1a1a1434693d705ce) (ReplayFast.packedGroup 6 0xfc20c8ea1258a21f443d94991b4a19949e5828f19262c3ca048512961f1bac5d44513ac82511c2898c0b2a2658fc52183c5161e294c54197af2e5d2c3e587977510792c3e39b956d145e4e1c50a4513ac8216b43618e1300ce496c044816f2a26116422b834710560efc2ea8639038e290a0c1d4d3111620142d685130cee394c0c145138a2602a4310951f29a64e0c44588052ac200fc20c92c510fa21ec00d86650f0a0a3c9828d33001a1a6c58785f118a62ecc7094b0f8dfa2c3a699c0a9111620149c194d32a3e144cab0803f083221f4982887b051e1e1433292c50c4216b434c95252a4e2c3e60595428c43222c31090568a272c3c054d4d3111620142d688030a26001c17080a9007e19dc0c1c8790ae64fea054c8051116534c2898d330b5a200c1708e7303060b5c16e80072a3e4e0c20c887d10f64b143328785051e3754709882d0be2550c36686cf2af20cd42e680a89bab496c0494d339d4200fc33b93d88a2720142d6880329a6222c28980611a66552c33b916110f219346ea554b8b5a201444594d30a26200c0308d3305c639cc02b82811ed60024a8f9383007e2c5c20c866510f64b143c2828f1c2620b42f8954320621734aa34e138b5a384c361877900b9384e2ed85d924b2384a699cea1007e306e33b8c1a8a27534c40285ad1a6619dc00685131ca64fea699c80529a64e0c44595611a66552aaccd387097e1fbc4835561a9a6222c4029373082e0db443d8f812d65552ea6993832a9600fc962c3831116201420c92c5055e21f422c81351f6d552e40285ad1006547ca699383111600fc20c800d10fa21ec3328785051e5494264952718160b943109543093e40c2aa1d0112cce58b45158a591b7a290c4d28c591971549e2d686fd202e1b0c30e85db0baa496c4159526aa4b4e0c24b85f12e665472a8fd4d3111620147a59508aa0b201420b836d1fe14e1e25f81cd069e028c9c38d52a9a7222c33c841b1ff1315662a89d2a98b16cc28c93faa95718dc31781312091527644a8bbea92f2d84802548b8072003417194749bc3378442d548184ba08faa3ad543077951762468d2114155156a8f8a9aa11708cc3af872a9c0304445a0908b1c0151266f3941ea887224473a5439948a0b0452d543595362a2c5278a37143a274455f5425a1362ad29e6c68716cd0e1e37b83872799501e1b88526a8070a241da53efa2ce286a4cfc2d52572267c3bf53ed839a0e8a7f6c2c11fd92cd64038b3499270b8c64953e19502296cad78a2ca7a352ac55b53b19da6217a9ccc26d03814d363fc92a90c6125564aa8a4ea66f2a6c5328a4f1b162872997cb41046a08acb64532785561e6a962c3832e69466e099845aa3131a5c119915d0e5d45c600e821c963744e458d86caa2db0b049cc5167942e07a4509515b9c0e58cc72051398d9e09b4365495192a2299288fd11f021e2574678800ca23f00e401d9166a22f06e41885111870e3d5a871c41110f9437604a8310a1a73d84a2f50b1959a1d1c55f5077a86a293a292c2b30826149280ac02b00521e0a7f2ca3514c60734ace4f858a961dfa7aac34b1b813ade1c188951d6d3c360f2821a9daf22444258e749d630ac4741c1db0435396e24c90309c0f1a6c9d84de79c0e0eea6dcc73d148d351e41e8c99955a1cf45554c8f85c2434a629c4f909ee15042c94b738dda0df44104b3586e23ac258bc637280618c23fac4f708e64f42293c2db083a4f820e1c26b038512c62a484b08a4b1164229813502dd0e8e6dc885c838f437441f419d901a012c0e383a3033a0b5476183d30a4a1044ab0922d07691496547819d06f2203402582d507a60c341d1889528ea3b0c67681c715562ad455986850a4a149c55683bb0f2a1cf404a94070e17542c53f4525838e2aac406804b0b36067476183a321c61c2c29281bd14fe00b499345279eaa48b2292c37905aa0f4c1868ec32a161bc404a8ba107761fdc3fc8525245906761d1880d00964fbc0ce83a319da071c58b8a8f2022166c5218aab156a2ab45598a590f2a1cf41609407139a230c3fa8da714fe247c4bb89b5123625a4a858b731d662844293834b014636549cc8b391e22445c2f583cb223d2c5e54783a3033a1d2c67681c722da2aca3a5c8952a491496676889505761bcc1c192c51fca3a0ca6b86310ebe043ca12419d951e0e8c29281c719da1eec406804b0b36290c5558ab51566296434282c11302369c47b891f134a265c3858a2b2baa067c1a4932d033a07cc1908b6b08062422385cced112a0aec3798383258a3f944178b4126261fe400694d70476069c3af8b168a4b203402582db08161d5c3ae8c99100e0db419f8895177e2ed475a86f1001a02b42fd43a3901a012c1d18ec307a60de4292888b08222534a3a8453041653d2292c1c7166a0e8e0e3880d00960e2c1d18525100a222c208887d22b621ec33286770f0a4f2c78686212c5a2a3c2cd8a4315562abc5568ab314b2501c89c82c114fe28ac4e68ee712ee323a310c41111160f6473a86531dea212a292c1c726060e8c0e3880d0096180441b8891269a0f6473a9077164209a4aa58a8f15562abc7be8f850e960e0c72d8a7f08b6103c773816e8747071c406804b28920e8c40290148747071ca249302838f20340259171038e3b0c1e98379036206e429286e5273a)) (q (ReplayFast.packedGroup 6 0x18c405495b10f2f1e5c44683050b5a18c443f87a9034636348e485d502063f7c0718e249d0f0bec2d680610c62043c446841129f621fa57ec69b035e1b3217dcb5f0b5a018431880f50c5e02a46ee8e8705f6412c302960f0a76469c2eb955b0bfe2bf45c2914f2b8a0ddc00f913501d10bee03085ad0c5e18c45af8ddd1d0e088c27e80a92b620bec6c6953d02062c6c3fb90d711010bee17d962d101e549c4ed89e1250e30345a593912c793a1e2088b410212043c8ca800d05c200fc284948496bf01842d6862f007a39bc01c8d8d0b5a0184317803d1cde02a4ad8841900fa18c47008109265e3a1c94a91c90baa2c6c7ef870101c60374157941108a25b045af800d27863dd2743c06100fa16b4317803d1cde02a4ad88ddd101e27845a5963d13b630343188e01083200e48e485d51fbe038c06e94112d82003423983bf2c8d377644391b299af023c1894c2390122d6a030c0610cf219dc0548baf804600fc3d5888d0566342a594c8090689272e6f38b2a8d672a0cad78a2e88e70b8401f8235051758641da4061815219dc264847300c218e4a44864d0c9e187480b8ab105162acc59487f70ff6202466889cb20961acc5c291168d67290c359968e939744e4380880f181e272a594cab10b5a2ca433f8b8503722e0e6e7800c9653335cb47428b80c2187ca44867705165864598428b8cee132423980610c3a405c33c8ddd007d018623980a90b5a0a2c5948ab11706412c25395470bae03d42ff806110ce20245d78afd85f62bf46684baf970a45ca57ecaaf05923b447be8c228b030deca394061815211cc2d6828b1706412c2eb85ff2a8e03d4253849f0d8611fc5948ab10cf219dc3328e8700c2041c02d803f100600bc34186c10d7a10645c382ab05f6160413883bf175e21eca3b87851702334461195ad1bb22bf2611c80f1566276c4f089d9181a24b45a58cb11e060e6418f8a82975f1064558886b053a112422181c501d2003c6118a852b5a2ebc36f4c23955a203c3c38c228b030bec10f8291068a2e042c08ed19ece2aca743cf97001a55e434d8e86970702a4594828b0b5a56c48e485d50bfe0374071808d1706219c43a8e2588aa59e422c4b83851616b423991c92b9619dc5c1800b0d361474401853f1c492e0e23991c9015216b42ea85ff01060234a8c828b2b960034595869910062c6ca4c8701084e3ec2594d20908e50a2e239867701522ac41459059093e129caa39005021200bc00681af2c321a6c7e9428b815216b45c1880910ea219c3fd87f708e647242ea85ff01c6037433b84c908aa11641df8b2b19a216b4ad88b29055e0a241458fd1032227840c98b4b24aa57d25c1c473165616b470380a90cee13242118b29a39216b42ea85ff0106003494a8b8288e702a4594847301523b4423f8bb72022565a768c473015216b4ad88ed12c5a2ac440782fb13b627846068b4b1eca58f2768c473176f221c82b4473815211cc594c6390c9e5492239c0a9165240442398867101245142d695b1239217542ff80dd01c62ac4668880f13c22d2cafa82c1069a414487a447381522ca4a1f87ff16563b4423f84730d4208d41da83bf176e2accb5d880f2e1e276a5dbd43f1da24b745db4ed1a87e2cac3ff80a916523e8c2d695b12392175403385ff2a32038c046833f2a961de45588cd1101e276c4f08c5f169657d4160834d05ee43d40c983bf1da251841db554b910e39d2a1fc0a916524044a1f886b2a96451623f9597228a2142aa5cb292a9550fe05490112a9611fca1f9597ac5a2ac440789db13c231645a586ad2b6e2ae2a1fd54b2a8e042482c900508fe02a42d68803287e2dbc1d98b2b09361ccc3be8269053a07145589561a022203c4ed89e118b22d2c3568ab916262adaaa5cb2b015216b433b84c91706200c273943e970716b423e862b0a1a569c1158b83005d552655e8a4d230228d2aa1c10d162d07f615a845103fa09c2961cacb158a4b0c55e5527ac5a56044ed89b1155a1c343438aaa9c7f2aec5678a3314ea298471f8a4aaa4b58b4558951f9bfe203aa69c53f10a5481e39a9206a933002424f95b105c9511e04492c49bbb108c6ee800ca8230f541558450a5e74bcc2ea53d995862aec5678a3328121a1c68893d913dd38f60b58e3ca8132b0c55d873d159d4f664cd8c4b0d5e3f440cf8a4aa58b0b54b6f83db04be0eea8dac34b273527962d6800905c604444f280b7168245e62e78064a14f429c629513b8b5a17542ec89d701061a7400645658b5a1592888c5f5222134be2d686770f5a145c69786370d3a5b3260dd13b1be216b460d803f0d3a19dc3d68d2ea27700ec8da4c1b9be2565c006803f0222306a7dfcb691349384e34b8f5c9b4b08b4154829c95af020c2ec405d8bea16b4969808f06fe50442fa837f15ae01744194d3393de303465a95491f7d336e2d6861f13ae173c3ff869d2e092ece302872d0c0a4b743984ba98bea45e237cc5ad0bb6572c049847b0df11bfe89d8cda8c4352248e44513a5120ee20c1c5ad0c9e14b4428913b2512176a054c6212706222c40285ad01521a0c0c180070a2619dc7298cdf1ff221e411183f50ae6302c4a6882d2cb618dc5c083830be218e407a86ff146a2a24531938714351bfe5c08a430dfe29b2289c18301521ffc34186212a3e534c9c1888b100a) (ReplayFast.packedGroup 6 0xb541f1962d09a6108c33c8601005612840b7839b23923e040339011101e276c4f089e3138e238457a8c8107a618ac1da854d043e0a242be8451068e0dd42cb8ac1156e285452e8ac5145e55443e180a303e1165e4d885971a621c3c3c38ab88b2f2b2c55e8787240d139e1f1842309ce219c4048597295e264c0888b2c8b2f013c015802d094259648e4811127ce019c596880f077e276c6068c5f131a263a273c5ad0b2e139c4c9c04f0cee19e4a578473001a125c80883e32c5a108c2d687dd0212203c31a95a713b613f410f89b10e262ab22cbc597009d263e5238a491e0629324c6cdf905ea0b04b238a628b2f1284016802b0b5a165a48ac44308924b523eec5ad0baa49c48e443e389a6013c2d68ff326ee214c43394a907c20f8c250859789ce5962269c7791d364d9c21186790cee013c26985570a3a52a480284730019155e2d684a10a7e39f431a44d38012125cb2c8e7d16b90aae36687e70512499213ed15d25f5083e3a390ea809f02a40278ab080c3422c1ca404f89a60184054804f0f46008c13e855705561a5c3ac820f03125594792963b2efa3f822abc5ad007619d432894890c9a3c8483985910fce0974133826516222e0a158d0730b5a00f428b94ab001a1cb47d4808924ca56f213ec061009e1e8c054802304fa0ac426985ad055600ec2cb88810fee19d432894890c9a3c842c885570e5519d6989862f0c6214440818f212e99165e030804f0f4602a4011827d0562106c15542b18d2e1d64107902f0d9a1cac3f3926505622642155c061009e16b4155804f04fa02a4011806109a61e8c2cb86510c9a3c842c8888d0fc5165e2d693132b423632155c9150fee22347a5427d815201842698395005a26ba124c1b920c5013e15580a900c2134c631822304fa165c124803f1a7a050442b8a7f0c02341434b804f08fe1f74367404f94b22abc53682c9101e276c6068c4913c2254c4969669009e15542c18675131e264c4c688bb119e4aac1e4811f07ee0e6269ec4d300c216b440491a705a643547c19637001a1c84697c10d0c6d3416557880f13c2254c4ed8c0d0b7229b46248aab097e1d1c717942b107a0f244894c778d2e44e2124c0a900c2134c1558c6304462acc2d6864f04924c4cad095b098c70aac03084d3072a0f6c01682d5082249e2359c7ad0a2e2ddc697457f8b5a15fa155c2ab0d66134c6318ab314fe1e1411185b90c0231da668ce1f155531de40789e11696276c62f8c0d1ed22abc1958a43048254c470f873310721d343a7868315561b344898193024e0be2631c2ab0b2e1acc269827d00c200fc20d88810fee2acc40789db181a16b45368a4318374e446f987330c721ca498986310a225d322cbc4d300c216b457b8517295619342cb46b389a63772155c4d300c20e54155841107aa3b2c60d42ab8c9e1da472a427d89a601846f887af0556106444087f70d6618e4a4492fb0e66203c4ed8c0d0072088c13e8bb88d67134c03087af083222043fb8df1007200f42d693130c5e18c46c685110d665df2155ca7f09a6377440789e11696276c6068ab3155e134c03087af083222043fb8df118c618e4a4482ab25f608b43b2829d1ec2071463b8a6e98c701843d78df1007200f426985ad262618bc31885112efa1ccc7b4427d8b5a193c13e93132b42129c7f58e9689a702a42698ab0975f1a3ca7744d3815219e433b8baf09a52d7e4438fe289a719e433b803f09a629fa359c54924fa4574364809129d5134e33280a900c237c45db8ab30f5e134c40789db181a16b435995b10c72522430e883b045a1ccc39646b388fe3a54027809919022962269c6790cee00fc53f866500c2159c5db8ab3101e276c60684190f5e29b435984d30c72395c86946b388fe3d8c40789e113b232c45a584bf1d2a344c02780990fde296436f8809038a42441a244d380c219dc26489cf0152159c4078bb71566276c60687af0cf23da4399975509a5159e33c867723cd155e12e87e689a700342d692f323910cd61b2833e809f203c4ec8cb113c22d2c4a984bf1d2a052468984d31bb2013c05387ef0aae4d52030c06101522ac213ac2750ff6223403e841110fe1ea497842fb856a3cca030c6b305f619345c2864f066a018411194890c7216b45af807d111a0ae4675873304da5a5c2b387850f5200fc20d8453068e204c4ed89e1181a2d2c41d97a48acf22343f58d0b173a159c9fd4b5fac723414399962d03725a5c94a86cc933f0adc0d9821c8d670bec327833500c2088c32694890c721acc44682b919be2e044cf8def19d5267e4468cdf00fa2a245628a63149a12fc346834d102e46644ed89e113b2342c4c08b4b1606153c2d28d3d0dbd1ace17d864f066a18e4b95433581520bec327864d29120184300841107aa26bc19a899f05aa5eec57a92df076a491c2e9825f19023e74380880f0da6276c4f0901116964f84b1c8cd11a621aca19ac0a900c20beca44864d135e193c208895d07aa18e4b1c83351012469c16d913125f2318c3da822f0c4a15dc0069017215126be2088023111a0ae443f887d0f521fec2c88d870fd90cd6668963914860d3440989db181a2ab47018aae85f702a417d802316be16b403086310c5e3a1c4468cdf2ab638948258e6f066a26bc2eb8435057610e42ff8ed1803e03a2712c5ad00c2))) (q (q (ReplayFast.packedGroup 6 0x39942b792bb04e21fdc269820325ad0f8e99791f085cb16b4318810f0c5e47243d885092dca0f4c23942e38fee21f2145c05b1bb9070e02d804f015216b40e184a505c618e4a44864f05ca0a2c5618ac9159e298439b8e030d1a1e1c4f789f11b6226d4b2f870d146613f437786372bae44e2172c5ad07c50a2e02d81c3009e129417194890b5a0a2c2ec82e505c20444041863727d215bc27884f30dde006a172c04f038612942d6828b0bb2019c02d82e305ca380421287332ada307c1a682c1252a1b440c98bec884b016c14581c3009e129417182e5291218e421287fb28da09143778fd12c32276c6068843077e0ed4115803e884b16b402d8e010386013c25282e305ca522431c8e07001a1a6489c86ef13ba3f42145c05b0386013c25282e30c9e522432880a90be614b41708513084a1ccc3fb87fb190e1b44377899104d60a2a296c04f0be6001c4f242e1807a013c25285ad252a2bb489c81af045e0b8437793428a27013c02d81c3094a0b8c9c982e4884b3994a9e87b527aa4a540b791390dde0e24a0842e58c9e522402784a50b5a2b14565868d0f0e0b9451a91af14c60f8e40482db0842308c401895d2c650b960da86ef22721b4c34d86991f66098c73f800c838702a40e18ab085c716b43188b4102121f72122c425021e44f20e1c2e5038508263868b712c8d070e2d6805b0c6204243178b41009e1f7423f965d2ba239bcb07822f05c200f46ee8e652c5a1fdc0e192d7038a55820e1c2e12686070ca50405b81522ac4027805b094a16b410486392912193432782e303720f8c1229697252909160dc957722721b443778733101e276c606883b04890f8e30f948905aa0f6c4e542e38412193c31c82e305fb203c4ed8c0d2d1e2aca171c2090c3e1934a44804f00b6129420895a726ae097c13187ff0da10826027805b094a16b485691c90be60824497839b1f02482417195cb09fa320417e929516350bf6377880f1f7a276458182fd14e2285452e8a2f059237b217ec80f13b626c41218595218229ca121ca63146a090c53b42e380b616b41048679009e42b42f984a5125e05bc1cd867705aa10441e983b5007e4a54144880310ce115a104c05b009e12948e480670b5a42b42f986771fbe18d427e851316560b8c17e805700a608245238ac514e2285416183c506b243d2104c41907c620248c78345131a071440989e116962c4c5248a730aae08221f1c52d0aae1a341f14557959629241e28a7287c72e04407878713b627644d88b031f321c5439b8a4d1436298c53b8df9071e2ce217ec5ad094a472485685f31fbe18d43ee83e30df200a4abc851d190e1b4400586ef03750b8e02d85ad009e12948e490ad0be63f7c31a8b2b0a26264c05480670cf219dc21182fd05c6014c6f383bf0efa14b62968a470aae29723becc3d28ed14b62968a4914be155e6fc93648a5b33546068c5f131e3c0c6fc933b14c50bf625282fd051208d411591c90b5a42b42f98fdf0fba0f8c944800d02664be42288b7b0dde0e22289d20900b50bf6649851283e3468c74d877d1c860bf202dc0a9156219e433b803f009e016c435852d10e219e433b85ad03e2155c23f8497094241645968635060318e41808cd4965b372c00682d71006061427f8877a57211ca2abc05b009e21ac296962d101e276c60685570c722ee22abc1f10152013c02d886b0cf224bc0a6816f051e21dc2d691c91e2e572c9f4899309a60dd422c41f180b60a54027886b10ee1e142ab852d099a16e430081f10c3e1934ad3455780b60a54027886b0a5a21dc3c284cd0b7218042ab8c9303e1155e02d804f10d614b43c286790cee13342dc86010aae125c250800d03e252bc239455780b6013c435852d0f0a13342dc86010aae07c680881f1101e58d44ed89e10a662d2c36d845f0922251c4ab8b2d0ab246ea596c9b1181a58b4386975d2585155e02d8295009e21dc289c5ad0baa47242f98fdf0a2514b6327852d109a21442ab826f0ef90c06b168300935f202421394f72e390c0662c8c0d107657c202dc05b05cb193c31c81f1ac5a547a02dc6790cee00fc02782e503e20b641cd8089202211fc2509547020e016c01782fd190258b440789db13c231645a586ad156e2ae46b9878721450bf68d1914928f507c62d6804f05ca4c447c08c8103e226bc054962d009e0b9433c82fd08fe125c8259547001a49a416b831120220c340c981a9068e35fc409928d14b627e451642fd935e1de405485ad009e0b9498881f10cf2472449795cb02de4fa420c899309a60dd415782fd10ce116217ec4190b5a0bf4157800d1eea0b5c0c7880285fb16b423d850d100600bc180830305fa0aa4b128450935f07c45db499388ea3e824c6c3471f9e106419f4597958a1a1c55e42e583e20b942cb847f176e139a2cbc04f008200240038677099a16b48e495cb00ae14742918bb720221a849df85b9170258b4407963513b630344c084630922251c7b48627157a548452642e583e219e4172847f2a8e3e5c9348e9b10a6139e808963485cb19dc02783e30b2607c405485ad0baa47242f995cb0df23e0428e84750016134c172880310ce21d41578dd485cb463c17244d38df628021f1c02b09421f720f8c6790cee00fc33c86770846139c16a81f1257211cc1da822b2abd07c62d6804f2622) (ReplayFast.packedGroup 6 0x429c00680190d3e00fc2b6847b25f63f447e7873313b631648ff8a4514de464455e44d383e237721cdc6790cee1a7c01f87af13ad07c6054805b00ae11fc02784a5092e070c0f886790cee16b459587af001a5d542b68733040e203c4ed8c5923fe29145378abd2aea4642103ca4b14ea2aec5678ae123fd07c633b92ea82271d1c937405780b6013c054805702265224326864f03e20534103800905b202241cd822318ee165438d84d30f5a0ac2269c5930996134a38dc0890df30b646b945959f6651ea1cdc5ad1be21acca0f4207809e07c40a6805b00ae044c327864d291218e405485ad0736088c2738c770b2616543c286f909e2173c10346f989661be45648abb159e1c563a3868511651be640789e116961be2103cc77139e13d4269800d03661a7c16b8231061e081c0c846f99fba1b6a313cc7915791656a44865127ee0034265869f05ae06b411884f1163a34b21cdc64f00b637c41cd428190120a020f8c0a900b6015c089864f03e20a2c31c958b1561083e02d828b015216b401f80b7296a49dc03287f701ea22041fa85951592292c53a8abb041e2b3a2cacb81101e276c4ec8c0d16061654a2f8f611476282479c8a508b2b286c5268a6306b22ce22b7c5f315ad15b640490d48acf2ae45378f61157914b640789db13b23034581852c8aaf1fec20d88808a5b14b4a2f8f611476282452894d9195d14b650d8a4d14c60d6465744e78076145c9fd447b9c7e2b22239ca6f157a0f14bb6439b80b60a2e359932283e3016c3269489009e16b401e80391be21ebc2c98223234e395c0f8828b00120bf43fb87fb132a02dc265862522f213c217ec41911010a2e02d803d007237c40f8822d0f5e013c05494c5001a5d54265826909a610647ba41f18446013c2d685f30bb213c404194c50995044e02b805b0b5a4c4c31786310a2207c4497839b005e044c006827d8d3e0b5c0d682311f3a4d0a089c0391be2044a0f8c47300af016c0f880570c3a09f4a4486510d2e395c8ae90630f5e503213ec05704fa02a433b80570c9a164c30e94890cf2016c027925916561ebc116976713ae3ecc3ff930509a607f47d2828b09e21064a53428b8f5e336c34f89d684fb016c02785f316561ebc4eb869f2275015e0f8805b009e16b402b9311125e0e6c8e495cb0a3214449f48993005e092433c867700b6013c05484d3007e0034116869f05ae56a20fec1db26bd021e015802913da1e0c28c976480af2cac0f885ad2392572c02d85110a32013c05480570fee219c404887503fa0a2c043827d005d0a2e8e485ad0baa17cc3ee9289001a04cc125838908a9092e37794c683fb015c43a88670fee016c3d781f10b5a4724ae5899327d2144428c804f0baa17cc0e186790cee02a4269824b010e0abc7db802f08ae09bc97d405780b61ebc0f885ad2392572c28c8067009e17542f980a9038619e433b81fd0d2e200c02b800d2eaa308c399828b0553203c4ed8c0d1ed22aca0fec05b0f5e07c42d691c92b96264c9f485110a32019c02785d50be602a40e186790cee1994269824b010e015c0298fb7005e200c11686830e360aa40fe8ac9149629d455d8acf14c228641a58747273507f640789e113b22d2c5818cb103f90aa6213952283fb0aa45c08419053a07140fe86df077e0bf4180cdf92866281217ed0f5140a4e2451c424b8b5a17542f991c91fbe1f74125800c8517292c53a8acf14c246d450c424b80522d94baa41f18ace016a0e1cb5f00b702a4558804f0496129402d81c305fa12840f8847f06024044b1685ad0c5e13f440789db18b226c4b2141f1a09616b432786310c5e1f7c0f8424b85fa070c02d85ad09ce0a2c40491a705a6200c125942d2a7a19349fd847b1851139e49785ad0446139c3fb8b1b2272522431744e7844616b433f84e7291206e489c86d30d323ecc5c144e78b5a18c41ed8d8c8517070c14582fd2c5a092c31c864d09ce1fec40789db181a20ec56286270486064c7ce44e78496193431c828b03860bf4497805b0b5a139c3c2953d23be4fec27e852d19a9139e2d68879110210dc219841908363dec01f9049001a1a847b5424b81520a2cb1681c3009e0bf40a6805b0b5a18bc318839b1b1a472427e93e900760f6c3fd880f13b630344d884e72c8e0efc12593f909a5092e1ba824b061606a49d444e7958a3e6456542fd8386013c05482fd08fe12942738ac315922aec3438735051637a4a9444e783860a2c02782fd094a11fc27342fd81520bf45584513836a085217ec1c30a26193c31c82fc8a5b58b460689b110764b0a289c05b08e7080c02743dbaa7a056c44042e187023d42101c5ad2a2e15fa0e1c05b0386080cac8847305aa52241ed824505ca0b8401f447380b6080c0e1804f094a564416a85ad0c5e18c48e4810f08e600b41ed82e505c224fa239c7b10a7e5b94212c1b12549080e0e1805b009e080c24b84a1084a52242e992c52dbe0444b864425809e128495c82d50b5a597423995d08407070c10194890c9a144c2128111288d144e16a83db08e708bca50442583860b54101948907b60b94122864d0152016c027814d007e2bb400687f708f239942b6940509a50b962118cfc84070a2c3bc80a900b6070c027814d05aa16b4317863107364fa408782e5005a0f6c1f19195001a30a428e822f035a)) (q (ReplayFast.packedGroup 6 0x13c02b8023060a0194089888d19be070c3c287a903e218e4a4482b9007e106c43e87f7227205042d69011010e2ac4049cb811e122af45268a631bf2203c5dd81d303a2276c4f089811696169c8a58626810f2e042f9816b0bb2116422b8067068e0e041df8087012640440ee8813184e1cf412141f180ae16b43cb86308387015c446804f173a3634a4482b919c200fa0d3d543007d044e032805b009e015c446841110fe21f43d487fb04065224122803e81a308fc898406580ae01f402dc1a700ae19dc33c805b007e1eac05480230b5a044c32894890c3e174c156888d08321f9443d8fb30ff6115c229806501a23eda089c0570cee19e402d803f009e069c2509547020e00bc1568113094a41643d595db09ca13a419687ea834f015c33b867900b600fc3d5804f015216b40d3865129120ab4446841900461f947d984570ade3eda0d3c0570cee19e402d803f0f56002405485ad0226223415980231e02147406241138012015c02790050a3a163c29f908280b719e433b803f009e044c250849700b619e433b800d05ae21dc82581a7291206b45c341a78cee19e402784a1092e003443b9059094a015c18295471f2e576c8aa84e52105044e33c8677007e016c4978679009e05340b7805702265224156888d08320f9422b411380b624bc33c804f029a05bc02b91c9111a0acc20c8459060e115a02dc6790cee00fc027805b092e12940548057060a1eac00681130c72522430f82ad0452069c0e1888d0832464c01190110fca1ccc0ee8a4b14ea2aec5678a6113ea28ca0eecfd113ba55220e1c4231661069e21381dd0539044e02b87ab00b6416402784a1094a0c14054888d0566106401187eb10f61f9427287fb0f02361caed40e79012109c0ee82dd0689016e59580570f5602a42d6805b0ca252241568023111a10643f28fb308a6115c7db80e701b61762086c36f00323ac2049ca4b159e50247a34087948a071c55e405b80ae013c3ee91c9111a0acc20c925a80af016c02785ad00ae12942508093010e044c16c8b5f03e2088c0d381c3040e00ec086863128961734853871b0035081e01f8f4f0f5a0ac4a4441c3809e015c25284a10126044c02d808716be069c3d7822d0fee0bf20d3c1c30f05044e0278057010e024c250849700b616b408981a7001a09f423d41a780ae024c043811300b6069c01f411380b6013c24b84a11bba069c25285ad007237c43d7800d2eaa0b5c3c1826f04da13fc18885d30c61021e049804f00ae1284252805b0b5a19dc33c8087000e0b64044803f0f5e26bc08993e71f4a01943158107005e3f1c0e1c26f04da373a089d4890c3a16547e340879656016c0278057092e128404981130cf219dc25285ad0f5e0034baa869f1f0e0e6c3c1826904de021c4338875262205bc22b41138b5a513c00688671f0d024e089809300b616b414581c3234e0a043d687211a5e00fa0e1c28b0152015c089847f009e12940e1805b012607c410385ad041e1eb4239803e841f0a2c0e1804f00ae1294089809300b60e242698f4f0c721944a4485d3041d134e054805708fe013c252811300b6024c0f882070b5a11ce08686310c72562a1c4c05b03e2013c25085ad0be624349f38083005e0e243fb888110f2106c21b843d007e03b428b8f228713013c25084a500b649dc4f6803f0c4a02ac2ab93ba851702a402b847f009e12940e1811300b6024c0f8820709421ebc17e87f7045a1ccc9378aaa845b36a497d8fe083e337c414541c39bba044e02d8677012619e401f8df1009e015c252847f0152070c103811305be0a040fe8683155649bc97e822d1cba067c3a38a488227015c23f804f094a016c33b80930cf200fc6f881c3015207c410387af000e1064555926f02261ccca44861d2ecd044e23f880f13b631642d6860124de1a146e181131bf229243a38a4c822711fc252926f0d0a4bf412c8193101e276c0898c5f0b72290c0cf822d055e0e240e2852d0a6e0f0c48943898942125c6d282172d6a159a116ca350e8e28c2089ca7314ee044c53741f18152013c02b84a50386016c33b80930cf200fc3d78df1094211fc48693e7005e187c30e89d7045a5d9c34187ff0e6609a49dd8207013202b45c08419053a07140f88d1b2ae907c640889db13b2316458186ad064a296a049c05b03e2024c0d3c5ad0d66139a049c0a9009e015c25281f10942125c23f805b0b5a134c1c492db001a15b423d8029040e11cc04981a688e716b402d804f00ae125c1c4800d0ada134c96d81f1015211ca103cac915762b3c3a38206834f128423d8223094a11fc2d6880f13b6278462c8c0d16961df43c28885038a49b4aea8639034e159e27585d6834f069c15a821688f74bfc7f0447384461294250847f0b5a17cc48690a7005e006423d8fd113b6278462c8c0d16961df43c2847300ce4dd431c85670d0a4ffc358819f2cee39747b08a3088e73f444ed8c5f17021ed42398a448f6b3f444f08b4b13b631647e78b810d0a4ffc35890c72cee0f1472e477d8d3e41cc39991ff148a29bc60d8abc87131df426980a9009e015c25281f10942125c02d85ad001a1a7c01f856d29721ebc17e80870e562c743fd802f02de09a413681912ea231a41c484508efb013c02b84a1121a00bc2f980a9094a134c0f8849708fe016c2d692eb0446) (ReplayFast.packedGroup 6 0x484421d84370446145c55981130d2e49dc23587310e66499484a9451042a486c7e7881313b609066068f68839f145c3fb87f924ee1cc42738007047906860278305051602a406d8043039e09144048417151e068455940ed86d602bc0b580ed1fe23b742fc41a1807e203c4ed8c0d034209047b4832b148618e441c9313234242447428a10834338241b082ad0341091606d9623009e02a414583051566010c06d8a8f0422166c5368a59007e2abc1648141101e276c4f089d9181a26045a58b0319621a3c3488329048a1e3c14043299892229c9554245859224f49dc8d59050222640e983f7014a0ca20e7c305051602a402780db0086044c4048417042222043c2880f13b627845a58a8f13b232c49dc8a6d0b36303462c8ab3155600fc557868502823124717848f13022e9c32382d1039d044e145880f13b6044c2cd8244865b1a147178d3884232234108430599c602a2145c41101520c143fb87f90ff60a2c3d6846b15ee3ecc5e3927885170a2c02180a9223e036c01f43058516010c054911f01b62752145c043060902a6558832d072602a4407804f0086337c4468a8f0b36105c40488810f0a276c5598aad05162aba1c9c0a9009e090a1c4cecf045305fc0f240a98152104406d8043155e223443e887f0ff21ea41c4803e8153013c1968a8f08221eec2cd8601101e08a40544389821e4d3458b850d0c6d0ac61a682b0866b03f41ce414da022053466a432d809e010c70283050096090e556880f13b6090c5474305910e10441ec887d109e1fec6c38b211ce90bf612f823e85cb06dc1bd830a84871a3412142b1858235ea156c2d3015e0cd214ec73b05461efa140c8c511320294929424394da355c52c422d891a25aa0f7ca8f15de2aaa06dc04f033a036a0eecd0127d207c4a1384f081b72ac4021807d0c02013c02180db045a2a3c121822303de1ebc87d82fd15662abc3fd869704e6215c2cd880f13b232c44ed8b0313c22d2c4e38c0d14da296462482c903ba26043478691053a0a041a8834d06a628ac521858114210a763c685550986494c3e086e1014a07344854281859238541fc931e83df013c02180db045a2a3c1408785156607bc2cd880f13b62ab4145c9b1181a1a3439b89cd1e0644145364281a1f633542cd827d94da2ab49da8a5884eb2b1434687d3101d090e021807d0226166c021822d01b6203c4ed82430f5e43ec122ca6d1556296434296888487203c4ed8c0d1362166c80889811566591c5578aad14da2aac3c3839316e908b6116804300f908b630080db1be2108c08980a90b36203c114c9db136230345598aaf2a562ab47be8229261a27341df821f057e0ed2114cab3155e54ac41e40a981522aba107cb7d036a00ba06dd2090226036c67190110b36013c025880f13b6010c5368e052d12296206dc0430846221c1ec887d0ff6036a054c80f13b232c44f08b4b13b626c462c901115562ab485a80a883df29cc4078ac10d1a00e401e804f13b6276469c81ef101243ec21382d32796081c1a285b51ae9081e169833d12920d120f8d3e92a69036e1f182e51641010e33c8677007e036c0f881131be2013c02586650f5e30e46718df1156629b4557880f13b627646068c5f1962428483884b3098202640738c81231e010c7b48241148628ac3a688390c8e0d5c82641f18226036c6f8804f009609cc3328a5914da0b2440781dd8b36276c4ec898119621a4485088df20e1010e2cd880f13b232c40208043001a25ac23f89ce83471d84ad28e9681b7013c0ce8ab1009e1064139866501b633b43d5888d0566008c61c8f010fca2a3c0d383471026068c55641a788a61164a578b8504de04d41f941a38b36276c4ec8cb120e2428452c93791399036e20c866502262abc556880f13b627844ec8b4b196241c4850859b01b5053669c8a728227013c54740db8132352c34684c3098226040e28b53057e2ca452c40a98b3635042438d511efa2e9c9e4920715f61612049caad1556290c70e8a2a810f2a547ad8a7a80b72a3c1108a7e80af3604547404f80ae016c3d180a90046013c32894891e422234043404f8b5a016c57b8093009e015c3d18675007d024e027807d00ad013e05480570046016c0278b2a810f0ae43f2404f80ae223402784050f4616b41598419010e1fac328925b239213942eb40879e4200bc15687e480cb115c06d845280b7015c182804f015216b4011805b00ca01f44468093094a125c2508087170a044c317863729120ae467081a7034617b422b409380b6015c4468cdf00fa0194054804f00460534049948905720f9467081dd007e106c43e84530fee0d1c1ba913920222ac44098a59145627e453641dd87ca0b5420882450387496422b409380b6015c446804f00ca053449780a9004616b431786311d7e024c86b81c3170a37f20e1c58f0a7e53543f684f50576006a049c04f029a015c446807d08220f4c0878ca110fe115c8ca801b0f521f44917406580b602a4027805700460c142d68065094a125c250807d111a337c04381130c5e18dc31c94890572338401f81a3034e0504b008b9d001a116443e84570f0a0d1c80887f70ff6532c135934303220e040e280931586292c55d8acf1432298481680a3123e4d82089c88d2c1e39bc2c68ce10fc60ae43c0408784ea015a032c05b0152)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd406d8381003200ec01c80ab02be05ac0b08f3500ce022c17f802d01da12cc26e84e1260a132c23a83330a96002c5478539012e30b432d45398c72088c32d859b07d2171422a896917b2221c5e589db1f96516458297268667057c17f8f4d0a9a0cb41f4936715f211447e59011041655fc15f94e9151d03b60af82ff0dee1bd437780ed21ca125427985430a8a14e47a69067065903b60af82ff0dee1bbc37a81dd01da13cc9f485431e9a0cb2076c1dd001634046778f4d28160efc076432d95622abc5598aab27e238ba0eec1a905ae0fa4abf41a181b60e0400c81a1007602bc0b5882126da077400593d283bb036c1c081a102d63cd4045936d015e0064410803b25a205640af90e5065a030427b830303660c24259930508ea00bc65085430a8a3d341db941510a640440ee894d1f962544439859b2f0629b20eecab327e242a455841a181b60e0400c81a11e6a187c2028333007e3f14262857703ba001c16c80ad1976079410d82bb089e10e443f93028667036c30f838100320abc767821b0352076c2f641a181b60e0400c80810116032c0d090e5065a13dc262803f01720abc741432da1ca12545c2802f056a0cca17fcb85121e00ba103c58909e903b633b80ed101e2b3a076d3f115562abc7178ab081b7034c067838105fe19e41898c7301b6104462184511c72556c0ac81fb040d036e17f83810bee033c2f980d30032101433c873b110e1c6c1898c7300861c84228820b055e2acc9f88ab1101e29b406d89db007e03b41968aaa81b7203c06d90a913b653e45ec856b0aea226c6c8473b88aa1c8620d841701720b64186471b911a2ffa33cc2ff0be617dc1df83e90086560433bc9db181a2acc2e4d3f1107d0bfe00c8381019e10142e482ff06260fa49814405854a101217fc381019e172438d81b70cf24c0c5c28cbb254e0b6405c815f1c7a082c17f86768e371ffca9b8cbb0e2b06dc98145c981a6033c1c0801905761bd4a1b8ecf02fe06dc1998b8507ce19e42c78d9f001a1a842e48f210d6752543f34679835206dc0678679001a1c5424a86b326051c560d48679001a033c1c0801907d232ec95388010172057c71e820b05fe5502359c0190dea163c17f84f48cf306dc067838100320b640568cbb26061bd42c782ff035206dc27a84950a92003416c8cbb26060aec3f391cd043519deaad81a9036606dc2fb80cf01a617cc1c08019170a00bc3138333027e0aec31c81f10cee13d423f84af001202e401d815f0f6e115444b957b185a2114a7146778b2600ec33b86f9017119de1698d728667189c10d845106660792313c03d00720abc10d8c6908a1187e1c080191e6a13e427b816d0a820ce65c29003005d0bfe03e838100320bfc10d8ecf02fe0ce42f68e85015a076c01f84c503b917b60f2803d007217b219cc2d905a6079401c80b885ff12cc04c838105760abc17f8447089e0c4caaa8e3b28364db40c9833910020b6416982d51efe003423a84c51e461edc7e58fa907e6539c0a68ad11bf62a5a0a6d35d02990bfe04c807d070200646c1833905b20b4c16b80c101720bfc0af816b08a90ce615d838119761604b228d9710e65714222936c83bb00340d0c0b90352076410c407d870200643fb87f90ff631cca398cbb061e35cc0d4807d04360aec157842f088e1114773936d01d2068401f81dd101602b400684c52a81077600c838118e601f410d844501d20abc3fd87f728e632ec6b9830f03520aec21784471dce4db40d0803f0ff255dc05c800903ba3e8490e41a181321fe43fb80af01560584405800d008621fcaa087850966068455e8bc9159d06869f881a11b2e036a03ec3810ff61fdca39861f00320e0407483390ff60c3c0d4807d0072079230fc3810ff60c3c0fd81a918e60f941e98d7319761fdca39801902d610c42248ee70c3e3e34313803d03b60a644058675808619f443f46278fee079401f88090b12189c27a85771e024c0a313c47f1a021524a2c87ed2b09187e00c80d30672079401e82991e02314c2f6c4cb04eb002405c407d870231cc1f283d3212a0f9c3fd8cbb0fee0064a0d936d01d20ce440581e5008600f414c867d163a01f4558827527e242a20eec3810b9231cc1f283d30ff632ec3fb947300320aec1578447088a00fc773936d01d2162405684f503ba202c23f854900865164558960927e209d22e4c0ab02d63b722c2c359058e4eaa2b7cc5925ee06643d98c0d0d0e34446a68c4705d20f344c088bd0b52244a2b6c1b10acf16bc2d8800c8aaf0de47e045558dd617c4a36452da222007c273c09106fe17d4a4180f2851f13fc365803d051e139c3f144ff8d963cf43f684e789ca40ba269c59d1551130e1f48891109d11ce435886d02c906363fd80430e6206347d49451007a00e4a59446b8d2e457436881b903625164213c53d005d108e93393f2880b1bbc41043f3958e576456143e3a6ba1a1c4fb8ad0873706e436643938f5e43ea182ca0922da28ea156c809084221f2145c2a111890a0698a8e8d0f7909163a691c0809f05ac8664043809e06740214205981229a20e7c86f0409071e1a581c683432b2438a8aba8227043c58b40db95322a547178a90815311fc2e44043809e0a2c025828b0152036c02181a10f5a073c9088417008602a4145830503421eb406d81cf10f2) (ReplayFast.packedGroup 6 0x804407814d13b244945b1420195922aec45c8ad081db02040ee800d01ba00b41f48381007e045428381fb2b3e082c076845083f71ffc400847c81db0fd401f806707d20e04105830308b6221c33d8fcb085615ec5478e330f0a166ca6786390b8a25a45ec8bcb13b62184b9340c1ac2a082c100845117d610543fb87f9187e00fa010c07d07d211e403285f30bee025c1c0801900420ad4157802f01da020406e81dd001a0cb424a8d9f03ae13d423b80c12b3e07ec1039589082a0cea103c88708361152060c2d306060302076c3e9012e0e0400c8cbb1dba38ec16c816b040d008603e824307d211e403285f30bee025c1c0801904363b3c0e28193036e06cc0d4802f06664a9c65d8edd18e607c43ff880105b20b540b580ed001a0a641488f892a8212cca3280211f960e24a7387332b560f8c1f943899f96214c29e87312b560fcca73873507c50cce23c8ecf036600bc0d483810032086c03e83e900ca020406e91830c4e0e840eb432d87d2150c2a2885284870fa423c80650be60e0415d86f519da320c99892930a861972103c00d03af125401f84c5040d03b604b8c8103e200f414c829704e2220203ec0650be617dc1c0801900fa12cc076840507120aeca1b81c503ae2ac2076c06500fa137c26d84e3096617cc2fb83810032020406e844f01da0ccc0d48309001a131401f83a104360aec1968043112e591422a8163081e10546b48242874307ec21e81e4866717dc2f983810032086476781c505760cb4021964503af203c4f08b4b18ea2aaa076c1b724361b3c6cf800c80fb0e0400c807d010203b437784e081db019403e80dd010211e423a81d7007a17cc2fb80970702006419983a1043607c4767817f19020c2407688971ac101f623c847503ae00f403285f30bee025c1c08019080a3b7419983a100fa07c460182d308620c3223cc0970702022c0b68edc88eb025c1c0801908ea1bbc41082d3082a4bd4a394475812e00641c0816b01d200e403285f30bee0ccc1d08ecf03e20c2421ec4151c790e8615d8389865a010c98141f1870200641c4821a83af01942f985f7012e0e0400c81d7010200fc2028339055e463c0f883338dea10f20f8c03f04e2086c63493cb052207c42c787e70a9213d20f8c32d03e2010c4ae964504860e8439641d780ca17dc19981d7015600fc227c09700320e0407482af0c4e0c2476741d780ca17cc2fb84dd00320e040eb80650be617dc04b80ed065a20848c7803e81db0e0400c899f01da00ba199c0190702075c03285f30bee0374202833906660cb437a80ec866709c42f985f7003202ac07681f1001a2c9424a862f0a8613d2076c0190b1e13d424a800c80cb025c1c0801901de03b40478065089e0ccc23c819d015611d223cc50908eb4b4427b8c530a82267c0174333812e00641c080ef01020ccc170816b089e075c032808f01da003423b847508f213cc284c6f709b913ce04b82e100320e04077808101da023c0328333089e05ac0eb800d08ee11d423c803f231e4b440608821036600bc2c7832d129a4c0a23cc19d015618bc9f592d0889f0ccc03280190702025c0778081011e019c076844f00860674055847909e60ad401785890a1213ec23f8547094618bcb228cd910e513ce04b8019070203bc047819d01560204076821b1d9e05fc00681b703662c9426287f52a8200ba227c03d012e0b840b58381003213cc37b8b351dce2454227941d1e1913ce032809700320e040778081011e137423c832d09c3208494a82d30b0111e61c080190576163410d8ecf09f205fc262800c8667019404b8019070203bc047833309c23f1221ec0ab06590e1e0f48aa28667025c170816b04e1075e0d481d7007d019604b82e102d600641c080ef0102023c07683e903ba0034032838709e600bc0d98e6b066609c21c3c4c504e319f4021868080cb00641c0809701de020404780ed03ba00341f482e102d609c4262803f055e463c0108065286e0a5c66e402180860674a31802103660302032c09700320e040778081011e03b40ee800d05c205ac262803f231e0abc25983e900ca0fd420c8c69087a10347e58e45070e084c78f819329ce0fcc0a68ad11c562b22032c09705c200641c080ef0102023c07681dd001a05ac262803f231e0abc23c847707d20194443889110164e9c00c8381012e03bc040808f01da077400682e102d6131401f82af07d2019444888871f96425c616918f08f211d4259957f04260afc0e2829905221cc41f995ab151e166c9f1427180320e0404b80ef0102023c07681dd001a0fa4279802f0366168415a95e11d9e079414886f504e200640f2803d29e637240338ecf0dee2a3c2cd896b156113ce24a84f709e61bd42c494f30a86214a199c03d0ad6079427985a1092a00ba0d0c54b0cb903b61c0808b01b705b479a40978342036c1c08019012e02b416980ed0666022c065853907d20774b0a90e50366082c0178451092a541c2628b9e8a73025c16980ed0342138637b80ab09bb1bd4377832c8667025c16980ed03421bdc05586f50dde4a9c19640ed81b60e0404794870bb235cc2a39310812f036c1c0809726da023ca43816b0bb24c4405c85470df1025e0d086f701561bd437780db0702006404b92d50172032c16c8cbb065902ae0218020812f068437b86ef2ab6)) (q (ReplayFast.packedGroup 6 0x27d653c8a65157e0fd452789f5146e0e0c5a6939096a71e9c3d29722935b1e8c3ad8f210eb21c5c3d387a5007e1d74436841502aa1f243e387850e660fd4207845b16a62e045ae8bfb0e6626b49c88a44935b0d1c3c2873317a226b41c1976e935b1e1439989ad0e664e4450f49ad8d0a26b49ff83c51ce126b64d289ad18be249c59b8f7296bb0d1c5378a5114762f4453a8383070a4ff45118a091972073405e4b538f0a1ccc1fa8d9b02aa056c31c813f2b2a024408b486d8f921f1c3e287850e663eccaca8415077e0fd45a98ab307ce52bc216883510da17c4114960690db045c4364b53877e0fd45c28f95169b27bc4f48c4b17962174b61486da6a22afc5278a6515522a6c34282c110d92d063fe8b398e5615cc3974b3586d230aa599c5470bb1107620e91ee966317d41bf808f01dd2cbe1c28be4965b06747e54b2b8996314a594ca85151207a45404b1d965e45fa58bce9b109d2c4e521916514212c260ce8a9d033a196c0e78a8f11223d642a583d91dea0fd4208840b0706197409b845b0576167455a8aaf148629643c582c11f96218c4fe89fb119627343428aad17562aaa453c8a7149d2bde1108a3c95df19440ce4aed876e361c098802e95c30b047aa4ad7971a2a42550c367243606dc79d880705a602cc9254a9f98fa4bb2546d36f02dd27de2ce91f30b864cac039806b23f527b62d98bf893cf08ec89549e594b227767c78a6c93ab1a3c81b49cb8b6216bc00687fd0497129412549bd8d9a1b2c0dc8c20935f28743c48a14932709b40de498f90024a0a4c6c83b15a525768808abe92a31fec1854949881e0ed24a1d73128a124fe015802907ce022caaa878292732b442838aa4922b297c1a98a16921b2244605490b86ea3f045c2820a91bf17fc2ee48b9820618d2459c0910bb522c6a57840f08ad22be03a819f06920b046e08bd717b908a637985f5258e0074114821a914f0f8ca2a8b332a1d226e54b863d1549221622a84591e5659e243bc88b177d21d612e82bc90e30024a8e486d8b3a5002435d221174a48c2433d489262121867268b4d0b41117e44e909908be171a421c94313d10316a4480c48feb1fec41847df90b60a1c42f47dd8dda25323e9c6ef190d1f46529819d14ae10f453247b588223b5a3d5c8050c4e302a3cec669282d1e5e34b87610f1b21343658547228d1e1e1bc8be48f0315242ea477d891a282a3aaca8d152a295476a878b0a0d1cee2ea85d70a921ec20e7c891039d1c1e98786ca839f0f7c4288707039e1c86327819c8e0f0f7c42788510a9619f416a80070df23c7c0178f1b00aa51f237cc02902762c220e7c3df109e21442a5867d05aa495c1318e8f005e073c09d818116111a5616a83df296e3b12349cfc518a519f616a83df109e21445d58c170eee04c443781b11c65189e441837909860fa49b3862707d2130c1bc8883100a331c33ccc170cef1b1467b46278c4e11547fc81371f6d189e20d841924b2116c13482bc8c3f0fbc427461795021cd454145ed85ee0bcc092825b127116861a890408abf32343cf855f0dc116063f882c5058e228481a88c90f421b721fcc7610d2e1e721fbc0f7044d0c7e1a889d9160607347e483f707f20b24658866713ce27e20e4c9d9160607341a889e116961b743f883250642052c34786e1039232c447d831f014602948a5889920ca07da2a2c8af1a9d14e60cc85a91301136e33385a31a2612fc6a7866b09b5142672f86e08a0f48c4334902489f31bcc5fb44f3839a0d2416080a32b3236b49b041b38be206ca277c555139113a6014823328c913864498f4889bb175430e847c845308a410e44db814a2d4c37086df0f1e415225ec2d328e512e69b384c31d36068224ad53b0bb111e63fd87f901224a7223bc3e90ed6475a23ac547062221bc2e9865c85d715dc27c40c18b8a2a6a04bcfb3027a1a74368854708de38dc01740478b5e127c2ed8fb30da1000e6068bd90b3a47d441d85c304b6049429a8d29114a009c46b894b137a11d4001807905d6025c06089808007000c023916e88eb2f642ce85c30a6a25f424684810eaa025c03c8047008a26043838616812f2f642e185351232025c44c444f8006011430b90f90ab6140a21ec6690b46386a21dc9d300a63152202ca8f03de170a1f9c59b151d0f8eb9f804306590e867dd8a6287133e7c5694339953e2a9c39e8aa086672a242468abc865b166c75542ff839a12f43c686e0852720ec41f852b023a523a121d4a92f69082eba5802e840f17d42d88ad684031d249a241f5837200ba0eec4b9097a2b9a05ec2c1132e268458188b112364d840fa80bd05ed06ce44a8c50829b566c5574117a7e22aca076c34d05824a82060d17b0d261d5204bc9a3058a1d54040c695130101f60b0827080cb00bc60b8ea4804311e403285f30bee025c1c0801900fa0fa412180210dde13a427784e301820ce4017808101ba06cc2d081dd05fe5dfc97040c187d20e040608cbb1c760b6400681fb0a7a534a060c0ab07d20e0404080dd03ba003406082af231e114414b829b0526103420c82131f96064c0a6869d28c9030604081dd001a037405583e9070203040f280ed040e19ec1008ca30616084c08b87ff1002059421d8fe8840302ac1038fcb00761edc016819304161144207814d15f2143ca71414d87e6) (ReplayFast.packedGroup 6 0x250c4578349145522be45791b092871d6ca2948af858240449ef48358fc6304c19684350de6201437884e5111e487c43d857904e21f143e787a302ae35c480884590c72369c1a3838512d22ec4a2e8d90905f139455547e3911e26a40ce46f99472288452a8a0713a2294a21fca2b148622bc53f4435911e10fc641843519d1148601d80390f7112be49095d2860b29441828a68886b10fc44784af0f921484402887b086a20ba290c4af0576139421f875b0ee62c8474784af0fb61f24641813b026e04c47d987710e66223c4aa852106f23de2290d0111f960cb431c86f9106a20b429087e31302230c46693b3160225dc59d8be7225e1abc6739778906b40447e5832d128620d45274943a0220cb44c089a5242620d64c08977106a2a4485c91752a3520d64618b3b106a483456b4835919a2f9c4618b3b1a425a6c2468cb9140617dc5124521a02219ec7e5832d0ff64aa46f383bb081e08fc01f800b0a4215ec2598e668df30afc5c08de7076e0eec1fa8435081e087c11f8835000e02e461485f712861be4556479b947e4c2459e44af895e3adc257888f087e1e6c5009509190604dc7d98b658836115a59eca91123a289a500cf3f16b11e6e21f84af1742223c41787731d1e25543cd8bd492bb4044a098b012d361234957479b8eb61394808888f105a1dcc7478c83026e2c847d986390ee21ccc2fb832d1f96250c00d87e308ae1e6c45883f5007e16343f587850aee504c27a82bf25d24c3c6774955911e2efa4a1ca4f146e2afc5f094548f1b50d4808898113f6134c94d895d10c5134e4618b3b0d5e134c90644f194ce340c53440b181620032269c4d3148e290459e8a3c89a7134c5178a030d0e45d2269c19f17be283c50a8b3d1415132e55f8a9b279a2b1a258c4d3153512be21f8c8302763ecc3fd8869111e12c43f58785087e1dcc7478b21065a13943ad88051f96201c3fd8c83027604dc0988fb30c721dc439984cb0f1a250c3f1803d0aee0eec11f845b0016208c25784f08f1b20144aa87b90536115a265c32d1f961394808888f16121e345c088cb119a2ad44fe894510c6524c1fd9068896310fc3b98e8f164213943ad8805100e1fec641813b026e04c47d987710e66223c25884cb0b2221a44aa8b092e02115a4aac45b100a3f2c1c2880512aa0d1c40387fb27a2115c1fa97010776087c37cc79510c6416c98644cb887e1dcc7478b21065a13943ad88051f96404440387fb190604ec0988fb30c72223c2c6878d12861be45b2830d0016006c41184cb09ed250e19688051f96201c3fd901b0fc740445c088cb119a27f45f389452a1638d46da94b1114e0fecb08478d8c722c247738ab50f1a2e0446588cd13fa2f9c4a28e351b6a0fecb0894b08f1b0df418644b1865a20147e59011100e1fec09b81311f6618e423f84b119de163400586f908ae542c4a183bb17023084b4d8c22887f223c426884f087e151c5f8443f8f1a223c426884f184e301432986570a86130c44787e30f0a0cb44028fcb100e0efc31c84e51eb210fc15d8445106a28045b3cabf15364cdc342950b16cd28064038a01148a28b45378a5b069207341fd8db71f9128064038b810d0a23344c08be7128a27ec43193090b8a019c85085e909660264614950b140130a676885fa984f223c6df478d911e21344278bf1111e20bc21f8c0489cb223c372876b09ca1e343fb882f087e213a3c6c76b0dca223c3c64c2394d229547578da298432834b4e8a1489cb1dac372888f0fda30843b586e5111e1fb43fb882d109a213c602813d19d600bc272826b1cf1308667c9146983f2014445936898370b541ef91f70776015409686948a4b00e42924c098dce563223bc477257e320a600c7e7088e1f8a5fdca2f0e7a28b2576c54b1f662bb25fccb9f10f52fde16d940305792fae00381de8efb0accaa6417b8d2226040bd86de88eb1df450641a38ec21a5c86581a308e92dc616b8b7097bb0dec67b4b63869e4fb20d0c8510342213a58bc3f1162d2d7644883e91fea130c78f876916c51c1e051834f1b2a36b4635409796ba025a33bc67722b902b605692950e0e00325ebc16304e12f463768d8297930fa464187730fae466c7bc4bc7909a409c4274b918d3606ea33ec08b06ca0c3223ac47510a511ae33e8761253e2eac5c8813d08d52eee042800c97731ddc1cd4bb7812a0c325d3cff910f62e96a9e8b9f8af209c25cec89118292e1e3fb87fb2aad2e0e0fa830a96e30b5416c8f7728b12d961bf94dc90431a5c3ac901c89d71bb44108f570d9e13ac00e428d88aa116c14682bc96c704ec1bc88bf1dc63de204bc6970ec22eac426813d005e09ac04b90de96bb1d9c4268b5396c2151c1fc4b4f8dd601925a6c36f2a290f0623f83c0935b17c47094923957e299451b891d86922472436c7590eba3c843ad87330f0a1e9c38c87a50f8e1f2438b87a3007e056c0aa886d082a26b455e8923149a298c55e815507ea116c1a3891d146a2d341c18ace969b0fd455e8a63149a0d1c48e8a3507023004b9c491d858232e448e8b3692471a145318ad313ea29dc5ff8a351b7a2d2c22d83791246168456749f585aa0eea4d6c7a30eb63c843ac87170f4e1e9401f875d10da10540aa87c90f8e1e1439983f5135a2afc532868508b60d1c5a98a79059227d45ff8b4f146d))) (q (q (ReplayFast.packedGroup 6 0xedc38f88010c6a18e46ed83471ded27464d48733231925c6088915d02121d944b849a98ec22aca4b8c5ad291218d48b085190e3e4acc5eb83bc8b6b042497c4111a2ba04243b18111295e279a088d15d021227b495987650ec25bb4088800d1f6604ec2da944892bb457408487650ec64ae44ae89e70e3e25c431b89ed2c9d25c68ae81090ec64ae44f382d51bce010c2b0803f164a179465392b1117e0de4405495d8d2e50a4a3c4111adda2c9428b863702620444017915f00191a562cd8c32811304ec747864f0112097c34a48fd87d223f4427813b1a5609b457c854b279e19722ddc7ef107616ec3564955a6ce152c42749438fee1ffc1a0818b24951c16047936706ee5334a348e8e863b0d444f089d903922d2c5818cb128e2354c05387ef0fe21c1483d8f1311910886259849b08f901363f884bf0b3a25dc4d282210cce17ac65486df0cd6013418e828511b91e763c28f2889cf12fc2d1868d0f39081e047837f0bea007c2738de31662054c10380b91a3a0b64253915719960c3a103cb3106fe17d46f18153040e02e2484c08f217d23de1608685069240f22afc1cd11ee247c4d289fb03e64754996855f1211248e1c28e5088c3184c308811b08c22c2a1f0c92307c22c7c810492390a2196478f48cd813248c226ec41108a90e7e2fa883080a7010c55a819d0b5a20cc36185d900863d5c1cf84dd2c1616b4615805322b513760ce85ad0d86175431c86e50dfe2abc5598aad2eee439a1cfc19d0b5a20cc36185d52912176437288af01120f940dc839f0616359465182d70446003433284dd160a12cc4fe8db11ad62ab2457c043156922ae2d694890baa175caa384a10f61223e84f8ab490971bcc1c19249112a0aec2f88229007a342a02ec37d0b5a01742fa808f25a61fecb329587061d210ea988a430ade269241ac0430dfe4c0a417ca11069629620e0d399038200b467547e38b5a1f8c31b8f772a391f8e2da80090076550a390c45b08a6055492c46ff833a1bfc4488e728dff193ca2141838e42067437f88510bea52a4a4b81828fc30eec6f3823e852f0a5c0f147cf8dca39623e2ceb703d51ed651589d115551e3642186128efb4fbc50e473594b228ac5569573155d1be65558aad0e6a2aba2b5caaf155a290c515957314b113969ca8a14887f15c4394443585862332191c4bf22a2344a069c0d318262a3a159d29b2145034e2b5843f086a034c42587e30de2223c41784e5070a3f2c1598f59109a2e0431c8a590646327c51e44e5905e15ac06985b9109610d437886f30df213945c082c128863d649138a3c89cb139421a86f30de2212c2b5882f0d0a10fc2dc943501a6223c4c0877d134a18e47fa90e68efb139421a86f1109616e40f7969a8ad710d437984e5111e20d2265c33f067a2fac7c042b38ee21f5c5f88f4481a71f8c2dc878d06da223c5da843f086a1bc47e5867b0bf6132c15980cf01a602bc953877d007e1ed42b587710fae2fc422d47b5911e0db43be8435100e1bc437984e51dae115422c8bf10fc21f5c5b094e30af6404425984c70016077ca8994e88567132c1b688070b721f8c21a86f3111e1ed44268bc70ad6150c7f882b31c911ed64478bb5086a1bc42dc85fb190605b421a87d706da201c2dc86f10de6007c4478e7b1cd2116a2b5c5b90fc6223c427884d178e10bc73b44cb911e2ed421a86f10b7217ec3f1843f1f960db4403884b0de6007c27287850f8a1f3c261884f109a18e42b584d30f4a132c3da8ff107ea10c44318e7b13fa019ca9c47b58132034c22c83f52682218a2b5c29b05321df4069833a89a700fc05784151fe110fe21a86f32a0210fc23ad373187254143d4807c887f10d437984e5111e11d41c2843f1792130a21fc4350de61ed44029501087e00fc2dc8b5911561bc4332884b1702260452c897706462bda23ac4350de61ed43f18805111e540421f803f0f5221ec2dc878d16b215c44a188ab0ad6212c37885fb17ca393c1a3842d2b8e2e04417912d0e6618e4269443f886a1bcc3da88050b72212c378888f29be106c3e287cf243e22ac2618d7102ae2e0431c882f08b22964b4d8385087e11d2455c7e309ca223c3419011267a1d6c3d190230e51212e3f18c13065920d61bc83e91792213a3cdca290b3a289a3c6c02d0052197445544f18fe61fbc2d18a7d1452283c9c38a56888b168c554432398260b0441a84350f1a255441786f10de61394447879b064618e47fa8d0708890c8e44784e5086a1bc441782c1106a1e343cd89550de613c419189231fea212a3cdd7991faa2a2a352d309153513c616084f11ffe289a278c2c10d4a111616089771ffe22ba191c4e5086a1bcc37887e3105e0b0441a878d0c7226a44aa888f09e225742708bc7077e150c5b3879b07f60c8c1a4938114490c8e27083bf058210d437886f3003e0c8c4b890930132019c67d838501d211140b594951c9126a6399875b09e22576afe83fb109725743cd478d8fc610d437886f309ca510c7ac884b0c721ccc3ad87d707ea260c1a383850f19255621a8925128a1bc402d483585821f8c21a86f309ca223c4028c130f6a0cb441a891f1a0e1d6c3d18cbd09c221eca6f82710ae20faca2948af9a26289241acc13086a1bcc3da9501100a0b0441784e5106a0fd420d803f0f522d642b585712882) (ReplayFast.packedGroup 6 0x1bac07280eb2d020cc4b0140eb8ec61a5ca578ecb031a03ac401418d8ff645743b18697295e3b2c1db9031020a5bc2075ce5b2565039607083f50166021402587630ec21d6439986970ff256cc40086eb0b6e40c424c800d00c6045c7e588a72f7a0cc444240e181c21bac2aa85f1094a26b4ad9801b229903863ac915d0166021402581190ec21ccc5598ab5148628ac5578a9d14b229fc3c584010806038432080e511762b948868db305fd039615183cb22ed0386200883b219e377c4f885832232271c86888ba81672014154938501d60aa40708761009602cc08b880510ae1d943ac87330d2e1bac4458ea11ca24dec15e83850cca06341f183bf085a21ec3c280e501aa3bec42040eb8eca1d8c3ac880501d50aa615480e1016620143b2915d0ec61d6434b82d901d7222c75082bd01d50b662fd880511163a840b6838526f60af414684590272106c614803f0172001c7d542a981c202cc4028857010a012c3b287630ec21d6439986970dd617dc00d83e311163a844a682bd068e03ac9bd8665031a0efc216887b0f5a53cc154847f278240c2154c11705522a6452a8a0d27ca0b62154c5c312e625b448d89ef107a2934531916d14350636750906d007e2e7c7d585710b6e063440140eb911620147298c1f295e41b45cf40e181c21bac43b40e1885202cc40287650ec61d843ac85fb06e6222c7508417057a069a059c0e1100a1a5c25885f501d620042d885af001a0b7c43b882510560aa443c887b246a02cca78857108424dfa16fc7af0f5a50c443b8805104a20ac2658ff881d712c407080eb100a02143b286971c82200c86a82df001a127c818882509d61eb438b84c9202d13ae0c6887b0a2a50c2258c0e10853222c5da42a9900a00e4214887b1102209c26540eba77a1bac2f884a5003645344d640e19116038202fc05f016903864028085009645743b08733161e007c0708ff910f619943c287ad0e321c5c5cf84c900fa05740ab901701ca03ac15492b307790aa625884f1055112c651e8a0b14ce294c51283c50692073416ccd3310790aa625f95d50a1103ae04685f501d503965538a63146a2a2425f81cd0b461422070c805161e02143b287610d2e0fd49c184111d42106c01f87ad10f219942b8818d0e62200c10f859901c229345318a35143613cc54440e1900a2c3c06a8977125a03845218ce51412288c8ee8a5081c328f46728a6681ab524c2f48d130146282a042c2a905aa0b4c04288050eca457434b82d906fa2dcc0db84eb1eae2f8c5e886ed01ca0354070831322221b3c09796af031a1ebc3d68473007d0b6615482d705b2003440080850eca45743ac84b10122127c2ed8fb3026e0de4445828c89630aa416c82d3010a2014258837f263a007c296894c8cef04fcaad80e88a5b0dfc8ae808b100a19dc09a949101d220948f244b1810a20144459733215e302a154d3db06f2253404240c19ed63e0c00640858d2e021416a8763250a4ae43b0804b0eca45743ac87330aae0de4958830d0f620edc1fa811705aa555c7e580c114ca263451b8a1d039a0d3c69940c185522aca042c761009645743b187590e661c1c0428091156a155c1bc8b85229e200416989c9062614b436485db0c723f2c4428cc11b5d02163b08ab30ec62e141bc808505a61d8402587590e661a5c25886eb0dda1b141898067022e20ec4f98be70182045c41d89ef14561e6c3e88a5e8f3736c44b68117107627a45e58daf1e5e17148f987ef116512c61988ab4810b1d84025876522ba1d8c3ac87330d2e555c1bc8f19256a2e14b0b830d022e019c0428aa1110a20ec4f7896d0f36030625880c08f37045c41d89e9179627bc6d8896d1b5e3cbc52c85c523e61fbc3cd88b395461e2c6de488595a629dc51a8a1b2e8a298c16491c516c51c1e8ae87fb0e0e3ecc09d88688e0f1fec3fc804b0eca45743b187610eb21ccc34b83791e324ad436488b30ff62e1c403832d2c2e3f2c08b870710760cc44f78cb52a1d1c1e5698a7714c628d43838a1a8663045c7e5832d055236bc66786a48553589c08b8cc080971d948ae811100960aa40ce8aef0b5a24bc04883310d92175c3fd8823061d0aa63b08ab30eb2457402582a915621ccc021876105a6203c4ed8c0d107a0efc4ec8bcb112e0d84457936f2c4e1a061fa8454855302ac02580430eb204444058ab10552486c1a3881313b22f2c55a867fac4e29b41fd8a5885531a5c0258e230222010c3b28759001a14641548eb51f163e247d443318d2e16b43408f6b0cfd0aa62d98330820f2b4c8e28c6e80971d84088804b0e660aa2025c759155e041c02545b5ae8a5ce2025c1110095041e02187610eb204443b2915d0e6652243408107112e2b3c5688a752d2a292c3c5939113d22f2c42d8af310ba199453083f519fe0da40958884820f010c55a8ab3020e29b2120c3fb21d5041e3c58107048227ea083c5ad10b62bcc3328cff020e29642da800c8cff19fc006495da4362eec18646818b5a146424f80c48b6b201c5ad4111822225c40ce4111956226a4021895d022219948ae87630e6627442da93b1156916d634085b513722962340c109077e279c02187331402058c4f685e50d0128061df873307720edc38f88010c6a27b631c8dda93a31d648ae87610086225c4d481090e660fd44e883bf0772)) (q (ReplayFast.packedGroup 6 0x105452790a506aa265c4d08b9312361b7c4ef81c514da102ca99441594b252743dd87d5100e06cc75b889506da14942458a8b097e40441698445082a2b6c575967d0a0207145cc89ad1d7a41e2280c4bf1f7e31d2222c2d306da201cabe8c1d099607140ef817f01323b0c8a982230889122e8088c9914fe1e5425f92e51956122c2418a11134a26ac00889b1128a3274386910b0aa2140457d85868fcb00444d288268fab29643dcc5f52ce91cf62d1866b014217a2142c6df050a1b6a2dbc36522ad157e44a9007114e1bcc103442f8582067c2af89810b3223da209c80f13b22f2c42f814b1d2903be04180ee86330c644c043a18c863c521c4c10f15e90ce692f8816866f1f9479e87b8819f18f4001408185960202065c5430b2101362098ab317f60134a048351074210bc1698347148a4044b1683370086223420b8c8106720cf42d180cb07ca4d1c48493f1019e1cf2065c45508a6032c15c87d4866f2acc0269409202210bc1738389101e276c4f089d917b226c45a58bcb1962233439e859b0d2a0bfc2db8839233e4ca419b8535156e4a6ca478ea320892336559804d28120e2440789d919620d1c209842f17f60d441d08a4505a624248ab8193077e0f9453a93470b5a0d044668338948b0b4c3fc880907122914484915703260efc53ac08f2022203c4ed89e1181a2d2c41f86392622176cae7847f25f92916808873d0b36203c06789db107216de6068d46866f1d4c33e42ff8ce64cd2067c2ff101d01362178ab3082602ec1a3962d2a1629f480880cf0742081c39e819d067218f40ce8337059229b41e98b4917b2013219bc32d148a5a6a067c895100e59d4803819d066e16dc53a80cf18c129d6169894310050cde40382d319920cda217cab3082658b45fd842f06ae502444a834706920e84403839f0e7a542c53e819d06720cb431e8a748e7b2a4c39e8a9094fb2a0c39e8a8094eb404453a896f1676349c5554a758b8629162468aaa8fab4d1c189441394fa0e8456b8aa117f60d5421782d306b6502440383472c5a1ccc44a8bbf0de24044209957d183a071404c8aa314ea291429283d30e7a1f545414aa3805a0f9494c8ada948b2b5c5fd8aa106b65024b16835514fa0e8444a8bbf0de22a041a3842f0e66104c60e80992afa071480882d3100e2a8a217cdb91489104e2098415007e2254b3a880705a610ba56bca7d07420d1cb168733146a286c1aa835b149a50241698895100e319c56b9507082a10be56d8aeb1aca46fcaf093a1085e162c2e785d12c0a1532575c1bd268e3af45cc4adb912a0b4c1f282b9151a358256bca1b146a58b41ad9409112a0d54526834715ae0f9494b4ad794fa0e8451a8a1b06b650241aa8a4d183a0264abe81c52c5a22545d686f115120d1c40382d30b2e2a8e53a852507a61f5626584bf0faa454c2d1833894fb29f451a834f143529f65fd834f154129d653e8bfb15420d3c1ad8fbb14ea5022550ca150e7a284a53eca3514360d6c1a79409074229d6abe93471ac9294e1648351236d282e5058159000d282ea1d81590011281e3fb900a940332343cf91ea93e7203c607923693db0d3416091d493a31a1462c8c0d13023104174883c935b0d9c169833d1732057ca1e498d82be3af24b8cf8720f1257e2fa9352929f19c461848d99a422c9c9284827a88a209a2c9c4a529e6164c64386d3005a2e42459c555161d229e2fa8fe6910b12f4152921b10cf1a6483c4827897e168c4a789770bd6199c0508144904b17dc59748198bea20ca3e8c6ed0d991ebe3f886d90649189e0cc86271345140e32795e2806716743098611089e03ec01985028f370aec44684171902172c617815329fd172e20b836908a515b62b685ca8eab404456f47178c8e1c1e0398d0c8d8b204c4ed8c0d0c8a493c5fa467da3a6257a001cbd9000647ca33bc2c700de0bda313c7ef0fe616fa07fc0b101fe5c122d9cf990c0620ea2d8c297247a078a2c1c56710050c8e342832284131c0c10440bd869e02f2296c0432f1503162d680c48a13034c31343db82ba0f6a275c835015512c6085948a883b0b4c33e43938b5a219a198c5b315d5045616d841c820b16bc46c400d820a003207fc0ff0019042e085800c80ff01fc006408381060032031c0630019016602c800c80ab0154006404180820032004c009022902d600480b4800f001c08a40b9800e02e217fcd0f13b50b7e8ae8b4085b300f401c827107250aa600c8ada831b19ac053907082571d5454d40eb8e661d643b0804b010a02cc08b83830fba2acc41d8fcb031903969598ca681670214059804b0eb20e0c3ee8aaf153a29fc21e8ab481c30e0c7ab40b38dda272c4d640858eb21d8c8ae80b301c202143b2960706da102c97c94af02562fdc22840e1816603840428ab501d6217c4fe8921148629640728a2a81d7012c7e540e585823ffa070c0b30ec2012c04287590e66038407280ea831b27a45e5814c81d7045c5578fcb114e379455940e58eb20fd405980850eca45743b1816d01ca581c1c294af08a20a3415e8289103220941dc87b1292103961c2915d02da039400f80e107ea1d8402580b3010a1d943b187590d2e196c08b8fcb065a03aca57867708a23b8415e82892b4d03ae35296812c06333c6d740e581c20fd4059808500961d843ac87330d2e) (ReplayFast.packedGroup 6 0xf141618399284209fc8784a0f8fa226024a2c9cd252122ce34b96e28e131ba496445398ae2410c36844698dd20aec3698f3d0fda129c252859087ef1ba415d8369043903de02180f7153905de05d85fe81ef0fdc0218143181a0f1441f8ab10a722aac41b811727221ccc16180f706ae0d345158a590b46260434187d314fe345466f40f7878a303441f86430b724e4429b892d18be0b0c5ca82f504b2230445e890511aa13544c086830fa205dc5a3847f094a29fc40889e112a61c2425a8227002211a407b4709925a40e438488b289ab18242d48175284111a623484d487ef0f146068925107e190c9c88537125a0b0c4468aaf13aa3c0c3a785a311822604482869107ed24960218a9c8a73010c29c8a9c916703dc1ce453991661a8c0a18c0d078a0b0c9c8883f2242326429b8ab10c861e8c45e8c5f187229641a69255251e14e2459cc0d17c11ae63a38aae8287050c2148c0d2722326449687330d722226557874715551f4612c950317611ae64028889197a1e8c43d83f502c6339410f872d0ae25422279c0430287050c55a4429828622bc6068df30fa21ae452b814308522ad4402880d106e045c2fa8e6d141e222c60a84f314511f4621486b918be20dc1618bbd022e17c42fa8a59142229fc2d1834b13022e5434181930d1a13cc5568a2b01d61f4235cc143156a0f1435c8c0d06da1f7420b888b100e3c0c556937b1a3220be43d95050f5a01f235cd0c3155d16c610f81871c520e5a214c5b1028610a455a4675807a00e433a45b198be0f141618143105e038455a8e51068e0bd40338b950326222c7068043125a303441b9391107e096431c8537022e0f0c46085dd0bae23c435c85991002159c4c085b11762064410f839d008a4002417c143100a2ad22e4c2e70a0228841a58a028287172462f83c517aa22540a18aab096e398c4598a2b0de64b1c453882e91670d541a48a11200e296225bc193033e2f44515414397aa22542e4892d18be0f1437290c31166229c52c8a7f14223a741fd80a30696339479c8b951a6a44540ba8925032623844a28bd1246212dc51588a10022239c0a180c697ab30345ea8be1aec22aba5efc03101f92f5660683c5107e4e4429b87330b9216e462f82c315562abc2c98f03186e01b453f8aad0dda1a5c366819305f2049c21e89128b93067460683c50b912f4692486f307060aec2fa85f122e12f2603382f90326553c369869720952ec635390ee88c7118c8434bad8c8630424cfc49726a6176202ec6f300ba00744cf4ba99f0641e25ccca6506a228da5c8cb252d8e416431a4b3f821e2cfa5c3c2d32bbd2dbe34b8adb2a9d2d9e57182710c5d1dfe36591390efd2d8e34582cf859e369a5acc2bf139900de01b884c91732c9409e813911721464b824b438106176259ec00b0d3e146a58bc26b22512b6e0d581b5005e5d4c7f04387a20219a41c38aa6951702140ce8a8b07d222445ae8b1703412a2e042930291fb2a547798a92810b23f4545819d161e1a5c37583792436021436686cb0372128c24c8b71170a2b6c0174b0f8dd603ac34b8b0e9663128c27d4b2fa4ca00f48214b0f8d9a1b2c4c884a30932146a47ecb0f033a23f43758ab511223d6476b83d928861e5c5df8777182e0fd431c813721360cb47e58863051a27f41c2896d1c6a2c9e5898a8e961f581c47ec6eb11fa1fdc48648fd8dd62ee45a783f111fa1b3c24c94ed2b0523f63758bb9169e0fc41bc890d112223f46394b0b8d2e3a5c3b094150d96410c2518499007a499428d4b01a566200a21dd36308752bee24f80e495ef16bc2eb85d5011a2be45b74aeb811e24ea56dcbbb10d12b5e04185d682b7056c003451b8e561cbc2b9851a95435b2c1da4a8b95422a2c2dc8aa3833a2a72550c593151d2a2e55a8aaf155a2acc31e8e0313d22f2c92245938aaa56cc27783790706006c2c940a1814202745734a81a1424eb44bb4a7d94b22a7452189f714210dce1b9881894eb41e41864a45870a2062284c379129912e640288830dfe14241be8bd109724d9c2618ba913bd27de2d1834b0582470a4efce8f1f6609a439049b79efa2aba35bc6b7159926b64d6864d136d26b640382db1d6a16b44038e4121aa5bb4b6681150c6a458401f945b1c8d26ae52c8ab5284a2bca4d0c9a11bce18c431a8571007d26860878b42922f0f2c48b91329277011c0dc91130bb20c3424f94ec808f0c3c0238312896b01ec00084b48b27129437585f109f613dc2b485928adb1e443368c5a808f1ffc02394ec87df15b411bce8f07de08da2b6c56d1276305c04883f10bb61b2424f9544927726ac4d0893b10cf1a6c43349ab8ada176c4d0c4a7234508de32c8e8f182e06e411b831111ef1ffca76849f0da108de74781b90cb2305c2e986d1046e219a466c6cf0da61a6c34c877b0ede0f5c00687e0907304e41dc482784c60ee236fc643117915463c78daa89e30024959406380c635b221ac68509e210d44618da7128a2d2c4888551144a277c5444551897e241c83e448d947228f45029387143d11ae342848d17d210d204bc46b012d021e0438a928a03359c502834f1471122e31e89f6882b29644038eb7155628ac3ea8a59100e3adc23a8415155911d644a836d0a4a11d2222c57900f9105652c901106da1f5440381b30f76122c50e8a8b097e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6dc18587ff22050e761c0943687370f643fd8e75072f2bb4427435f801a00ba1aac00117e50d361b186ef11090cd60db825885f322341f48c570e350a2e9cb81a90acd0a0616d949e84b30b4c1f495de849f2024169937c842f164c04241c1892e17520becfc3101d051e7958a0a82833a5c6448bb90ec21b2ca0a8b0b0a765abc74791a281fb125c2ec40f78f7e0a0414540bf82d204fa058c697073501ee000902a80a30b4c965404980023352018c3751945003e1c1889505761bcc27c8e81043a05fc0e040058a324aca000c0f7156a02fc0588049032605dc0a1892d18be30341e282c3272220fc39982590a6e16c40008643023e0f0c9679421068e28ac0ba82bb153a02ac10e8ecf001e29fc002880f155606944f086d311e2254c23f896523f900066069391078a20fc29b804904b224b416188a511d201b40f387d1130201ec018800102ea0e5c1ce83ff01f900c60248c0d272209641e2883f0a6e230448288bd11de2294474892d058606946a6822700a203f40188147168d001612c892d181a35343538227130224142d385a5000902c602481770286317c60683c5058602c45648a17259e4e4441f807b06b2468478882590a6e244a058c06d03ce02c403d8a9c8163050c05f806d057630341e2883f0c724e44399804903262f6405581410da611fc1278a8f016211a485b849f094e1b3400e869b042e08741fb954708860794ba982912d31050630080bf181a0f149c8804917b205f455586ab0282093e5aa8a1082830504506417d8b7202fc3008a11028330349c883c5107e14dc024825918be0b0c1ac8f11122502fe0a18ab081631d6447f407b809230349c88259078a20fc29b84d50dbd01a60558aa480930b0c0248177181a0f1441f93910a6e317c17c80690d46049c4a28c5f05860f1417c8c0d107e049c4969391049e0e74022900f028e01ec31e80fd11ca012407b8ab5196e384203dcc5f05860f1417c892d181a4e44127839d008a03d48078147009201a441f81270e6616c40338e63068e20dc0588357069a0d644c08a2b00f61a0c46888e301fa180452c81170dd20cd436686cb0356127c84897051f722842058cc5f05860f1417c892d181a4e44127839d008a403c41f81271cc603dc0a18ad1152e0fec058807b11a624a4967835e816316c460693910e6601a40a1874515861a5c5ed82c3125a403c07b8ad107f629841fe8c5f078a0be4127839d008a03d40a3804900ce398c1a380bb06aa007451983f70dd20cd40d586cb1d62127c4c086910d1e424457397050a9e02c401f404980d2317c16183c505f2303441f81270c724e4439980671cc6050c49685bd009202fc3a2824f201e0e740a3860901fa239c46a807b01760d645618a97154a1a5c05590b3190e17fa05fc0490b7a166409386390a6e019c45288d700f602ec1ac8a970bb641842eb406998be0b0c1e282f9181a20fc09393910a6e398c07b8143125a01a42de804902fa01ec1ac80bf15a22aec8908141073240343cf89130c0224e20a0c8a511d22a5c2cc863901ea182407e8aa5028218c4153d16104e105f660683c5107e4e4429b80f7125a0b0c46888d711c62294890824f201e2afc1ce83ff0c1203f2034cc5f05860f1417c8c0d107e049c9c885371cc6050c4c0817d06b201a455d917b054d05f61618981181a4e4464c870318be0f1417c883f024e14dc0bb80f7125a12d455f9291049e403c1ce80450d221a3c451800511d2235c482817d23ea01ea25acc0d078a20fc09393910a6e24b416191211346229446088e911ae241425a82270c7a283a2d8c177155d0cd63fe87f91002159c0d585b12b1d05de07b8143125a317c60683c5106e0b0c173838b0f764e4441f8f03186e1ccc29b8747113616e40bb8643066a398c17c88bb114a230446b8905096a0d6405f835515a254a455d8a330d2e1f4c54385a31c323844435433582ee24b460683c501ee3c0c61b883f272214dc32188c1120a295c30488f105860b9c4c093c7176105de07b82e7278e05dc19a8c0d27221d1c1e2883f186e3c0c4968bd091ff1a5caa7417787160b9c41b8c0d028603dc3dd93910e661d1c1e2883f0c72226c2dc8537186e3c0c4968c5f05862a94a948abb2d2a1a5c3e980ab0d9a2f240c990b305f2049c45288c111ae24140bb84b4913730340a18bbd01ee2a5c19488ff11c648dc568889b078a20fc9c8892d18be0b0c9678b9505f216f40378a0f130205f41cc4bbd9136303407b93910e8e30dc1e28f03107e24b419a8bbd15364b3c5e8cb95023e508452b817523da240a5cacc0d27221d1c1e2883f0a6e30dc781892d0586229446087d111d223c44828981034a295c0288b94977b0cd460693910e8e0f1441f8537186e3c0c4968c5f058648dc19488c111c623fc4788a57141e0bd41ab81a500022e560ba95f2941f303491b83c5107e4e4449682c30b7a01bc4c080fd028e283a19acc0d078a20fc9c88537186e3c0c4968c5f0586398c17c8359024e229446088bd11ae241425a85bd00de48644c0417d87fa0ffc0be8334941f3394afc8bdf02f9226e60683c5028603dc41f93910a6e30dc781892d18be0b0c30091f50c86226c54d88a5118222f446b8905259e135473182f906b212d226acc0d078a20fc32193910a6e24b416184d5141d2d1e8788ce494af) (ReplayFast.packedGroup 6 0x52543c286ff100a2ad43fd87f90e4a017408783bd07760fd40b183bf0c6218e49a88ab280bb15d403087250c0a146429687a508f600b42c8875f0f4e067440287f914da099c2ec861f033a201c3fd87f720f206b40c881e306fa0172133c8050ff6206c40f88230fda0adc1328267061607aa23dc52d0aea0184a4a87850dfe067422f8805156a201c3fd94892f3e1444302872509ba00bc23d892f011a55a43328a6d0b6a3e3c51e84938a9227f2030c5750a5a06743fc87f700c2171ca44862b16ce18bc39480c509263eaa315c7f70aea14b42e39563033a20140308a6d0c0a24bc30fc22903d5171e3fd87f90fee1d7c4ca872b08ca09743f493010fcd01860ce87fb0ff21fdc030908b13ae558c0848635134204e426e45758dfe06742dc88050ff640445598a7f1556223c5568e1f108626941bc8b688a9336c465a89bb1c3e284a296c6ff100a4c0a198c19d100a1fe43fb85c7005a144496694d70a5a2d9c7c585750a922ddc8e4833100a9171e40287fb0ff21fdc3ab840d081e00fc80f85172ee108a644a884b24920e0c15d87a70be208a226ec7f92392175c2f886048927002c93e44778ff61fe45b781b5035601f4315802f2c565c1222fc80714b10f0e44a86f106f2201455a87fb0fee3024ab28ccf170a00bc42f886902661a021ccc341131a0cf21c9c15d173d0c6e1ba83c2862729645798a6c857b53b418d4185830a30d434c81bc81ef0fa414688a50c3d01e652c876d00420ddc03c804301ee0af41f48476857b1db452c807901ee00842668813062609cc05d80430f76276c08b8a6d057a2a3c0018a9c84e72234021837707a60b54603841104e63cac0b58009000e0c6e61a830c8627204c0218aaf06260c6a18fc28910e90c6e559881313b630345ec8043022e0b9c547883f1076091446b431387160c4c16489db181a045c19682bd107631241e4874d004e252c4738a8e8627276c60681170dbe20fc15ecaa7063e28d2139c3d309b903de04783770be6226c65d88d5170a12842ec8567254617747d987fd061e5eec29e94150c7216641df881113b6303407b82c9062503de6068981107e165a03cc2bd00f217cc1c983e511a901e615e8a590eda00841bb8ab501ee204c4ed89d917b209cc1cc8aad00f25a0c547407999622f2c3f98c33151e2acc16682cb0fe63a4c05d82e70c8e124c200831b118a2b942f588d100f2117a249c88f10b90e6640989db181a2a3c48282c912420c4e1df83d3107e29da139c81313b6303413983bf170a0f4c2888313151e20fc48282c914ed0c4e40989db125a18e453682c907f640fc1cc866501ea18ca139ca8f127224841398067061a0c4c16a82d729da108c025899284e7203440989d90d2a2f2c74989db17b2166c26685c708fe14cc24982bf059229b459f82730e3602ac0888e4a84e709cc20087df007e217433285170f0a2ddcb76471b91921c6c2438aaa8927204c4ec869517963a4c4ed8b03231635ec23188c5128e1a1424949398c722a3c490c81313b62f645a48905902627645818bcb13b630345ec91d523162acc34a86c5107e20ec6e2956691cf2f642e1918508c614d424940f78eda296415e8ab500420fa440889d901ee3a643de88451642239c5e58ced14da0fecb1348e785aa447411981ad16225d0a3dec3e90b823c3c95f40f7955a00843b682bd19da20444ec8cb1179627844e383e914b22ad426683f311ce18e44298733120a100c5578789151e28ac34a80f70f7a258c8914905a1562aba473c76d1022276c5ec837700ae019c5ac8cba857b29643b68fcb057a239c55a87bb1f9602ec482889306ee204c81f89d91796217c1fa8ef914d9241640989db15662a3c0678a9c91cf29643b683770be6023cbdd889b11aa0c3c65d83bf170a12842ec85dd0ffa18e42a5853d181250545f788e718222b4a473cf8f14ee32644f542bd94b21db401082bd07ca239c477c5f311a9239e1bb890511de099465142bd9f9629643b6802111ce241447783d305aa0af4206940291cf1db42f9808f2f76226c4739617156a12842ec85dd0ffa152c29e91091e0d23be7e583771022276c4ec8bd9181a2f2c47783e9120a0b5488e8cbb00ce022c55a89210c72015a490c853182e217c91694ba920b20447e58905146e2aa418f8a78920b27645e589e491df203444b8ab5207e217c1fa8453077e0f4c36f48e78eda0ddc2f9808f2f76226c46a830f1976585c9328ab5094217642ee87fd17163c1a472c00b28b1238eb7089e091af467ca4748d59136571223bc8870342213c0b68477114903f6a7688010be603f23b6c76d11a70d4452c48a588b609a4146489ba9da200407ec08f01f91f4634c87630a1e50523b6c02114550876a76895c81b306dc1ba82bb0dd2486c10e82150eda5554bbf83c325c2007406c8ca08edb0dd437481b70576087490d8b8507ce1db45be86d30d3254dc2518c3500391e7e85b81b51d1d1d163fe869b0d322d0a38dc2cb22f91c0e59297532e091b7e5348a7723ea29aa355ca13120e296a353c6850561182611d823302160404287802e8b7b1bd496445b594da345c4fe89fb1242050c2da45b19d6e2aba27cc6451d5913560518325064e1fcc0a78d9484ab095400b44b587b213820f8c29903e111a611b85db094e127c8a49544873b0aec1ce43c38dde)) (q (ReplayFast.packedGroup 6 0x168c02d8a7f12ee386c001412b8b462ad405d89750bf606ec924812a856f01740d58117023a0a7c2d1845f05ce20147e582b72a162c9a15bc11d100a2ad402e8aaf0356045c14f85a308be0b047e587fb17461e2c9288ddf1bc227ec3a7874d077e0f141e6897d13aa29b4309861101ea0edc6f3840f007e153c4c4411d80ba047454e429f80ba2a7208ec805156a290c14f904f0356047455942178ff61fe4969808f166651aa08ec80500ba06ac55a829f1f96216c4fe8cb513f6168c3fd87f91e162abc10b811d22b2023c2fa84951a7d04764be8c0d022e380c41d883f0c2618443a7874d023a119c2ac8988842f117c402805d1f96365455a88070ff61fdc8b380d52aae085a14fc379100a01747e5845f156a1eec14f950b23b617c417582b710b6141c4fd80a3019e3b52175c1ab15650ade02e81ab053e0de48ed85f1022e20147e5845f156a0adc1df83d3107e32fc53642b7856e1e1414f837923b617c444a88050ff61fdc434830b00ce0bac1938a9f0e6616f4916872a864f0a7c1bc91db0be22a3a175cc99153e480a15bc05d03560a7c1bc91db0be2045ca8586f1112a168c4028fcb08be2ad43fd87f71812486cab28b85005e21a49b78bbb08aa12641fa818910d642741e18ed4853f201402e8fcb08be2ad453f829f10b627f465a89bb00b60abe2af8a10853f22541bc880500ba3f2c22f8ab5100e1fec3fb8785111e0a7c65a89fd13ca217c1e9908b1fde0fd44348c4308aa04cc3d880550a1e3eb214fca7f1376016c5088229040d06ae22f81ab05820b245368293839e290a147c8a311d106ae02e81ab04db168c54e42678b4629020d5c26701a6201455a904f0355025e81486ed012d099e448845f100a2ad41fa83fb073629b20d5c80500ba3f2c22f8ab52826218c4fe8cb504ce47e40d5426784ce4044a618eec84cf2244402805d1f96099cbbc8eaf0dd640a2133c26704d7195c7478bf1206506ae4488fdd04ce18e40d54267aa5a21320d5c5b913fa32d4448880500ba3f2c3fb81ab178e00ac0168b4f00b506ae0698aaf1122117c60b877501d61ddc09d8137026206ac1c1838509c906ae7d980eb0b7232d44b6880500ba3f2c40387fb0ff21fdc77b845b051a0abc58486ed08565c040af851f0bce170c259847f08fa1b3c0d59704848328f40d78a04837f26144f789fd0c2618447c782928377289c5068a7b035f12fc0e680a3069e241c8a9897f0fe246e20c8ca25146210f4514416f853e52bc2294103839a216c4fe8cb51b621b743f780d480c3028c1a7832680bb067402e85f102de01842aa88050ff61fe437f8103032207ac53694af035e175c19889a11fbe1bc445341af80c2067402e85f102de040c37f8555100a06440f58a6d295e1fec59f9279081a00fc28b83f508be2ad43fb863915de522449892771b1e41dc3c287331b362af448e8a3483231bfc0ce805d00c215544028229260505be3fc864d189d040e40286ff033a01742aa85f106f2476c9814061833a01742f8806102060174030950b00ba0184378819d0be222ac014802d100a1fec15c88952492006c0f58a6d295e2cfc0b79327007e163417587ea82070de48ed4061900a1bfc0ce805d0aaa4c0a02ec19d0ff6017403086ff02060644399876f04de098c13682691566560c4db845f100a2ad43fd8a43035e0eec5368af3085227ea0d7c8051486117c55a80f5035e090453641af900a26dc55a87fb0ff20ed41fa8d9b0c7206bc7ef8ebf0bae206c411845a835f201455a871113fa36c44db8d9b0c721fe43fb85f5155e175c08280550c5207146a541918206018437f805d033a117c4028ab50ff61fe43fb954f032606d40dc825f04d6064431c81af0d961b9440f89b72c16290c55985d9076a0b0403383f5155e3bc46cd89110e6e0bdc1a48a2e835f040c02e87f72a9e06d4135825f0372201455a87fb035e0eec91f8a6c835f067402e849f02061fdcaa781b5035e06e440296cd2c0d0646081805d0fee553c0d78265037206d4030819d100a2ad440387f903221b0caa3849f00aa5b342eb8a6d1702206c2fa84ff2e25040e030805d033a201455a88070ff21fdca4481bb037e553c0c886c32a8e129c24f802f0f625d4c08481030bae06ac5368b811036208c2fa9713051e10ac79541bf80ba01840ce94890ff206fcaa384a70e7600bc40d88230212099c7378b6684cf201440397011e5506fe02e806103760674a4488050ff21fdc8e485d51036207c41185f50d9e15fc7ef8f890c6a458401f853f02c6055c58b845483770674a4487f90376099c31a95470a7e06fa133c19d29121fe43fb873b103e208c90d8267125e472458d805516ce3e9c31742678ff6129c36492b4837706743fb954f036206443619547093e5d4c4de41918ff21fdc99f86ca80c301740ce87fb0ff21fdc02588ff00c25224256921516ce14440178191012206c4381975300fa3f820c8c19d00ba1fe402587f700c2522490a8b670a2212b447f8477005e20140dd9607072a04245eb8cf080c3017402588ff100a1fec0da81b904be06bc1358b112e86581a02ec19d100a201c3fd87f90fee14b42ba80610f4a132423d802d0ebe164402e8b671b1e1cbcba78a6d282a3ae4130825d0322007c0f58d1d062245a44e7907883231bcc3f6881d04290176296857500c2) (ReplayFast.packedGroup 6 0x1ff42eb40db8702036a0f2c1e51d721e9c3954219833e2fb20edc01906de03bc01f81db043200bc25084fb0a861752132c0af055103be00c836f0aaa00bc9e28497043207647dc80ee84330864132821a8aab12842c484fa8a93420437e8ff68343213c74d81a08a5b17dc49143939116000c60390e30726307a295c685191514a601682b904662cf4887414780060db4615840b028e458a28fc79115c9113634d844c8a3b1a6434d87fd0ef61af4b15800d0bb63ecc1db44ff80063a8420b882e812f33d404b44f783f64aca278c2d52349139601e803904e1138e02181ab2b4e0ed41ed84f087e304ec1f8830c823b1fcc5c98cb10239137e5f88f0e89bb2f3c253890a896f0e0c3ee43998cca18cc7e542dd85ba0e62258c577099112561de829128e911ee83c8f3b287911de25284f709f615a4982914d1eb9119e0018ba688bf03ac95e82b686ff17d41bf83ca81bf12942778d550dd645342ee89cb01bd116e3778659182e1e7a226c6991f72250a217c04b11fd10a616985b6883f41e42eb43cb811e2bac95185668517200414543c39906215474782b90e410e26047837b036e011a1bec00322220e0c4e4801d182a2c8c5b940df81be006a1a7c6e906c622120fac1f52bc10cc63fe94bd0acd0c1e0db86ef216d0ade34b94150da109de2f985dc83db1a7c39741d5a9da2e220bcc1790d1a1e2c4e2885b13fa27ec6d889b10db615647cc417998da362466982772616053c46488f315ca1e2c7cc930d056e27bc4f88db11896271c6b188110f7e0c5c0bc81ed03a90ade41e883b0252093429488ba84ef1a343c5827713fe42ac85d827f056e55c213bc78b138e2d2c3df82771ac50b86b668b9084df1a6434d8c3484bb00f41b495071949066e4e593b680bb0b6c02e803e82c7066c1e59254822306a401840e38252244a066c3f51de1017620f9474804701740058111021e00e4021840f0712058ca3a80e305b633fc7f086390c9e19341ea95a704c6097476f80cd02d61f8c183845305c2225c1378023053e3ae410a42e180860b82183c347089a09bc2f8882b19d64c0a137cab302262bc44f740cd881e043c0718cff0c9a569c7f0825d02c600ec2d686371cde0f5402e800b007251d416d87fb0ffe0594228805f01ae03342ec40e382c6103c1c4805d0016043c2d6815704de2b8c5c8850d0bb6175419894af2b4e00a412e935301c61142137c04300ba002c0b1946702ae103c087803928ea0afc3ff8389022216b41c586390c9e5224328864d0c3a091c1ea95a704c60974458845104de18e42e6882908fa225c18384e309be14843f34307868e17fc1c093d91026276c6068c5f02262b145268597157a552472e873f0bd909be0ab845102c219941a3803b0086148413782e1912a4c0a137d011008616b444b80ab0f761f9c2c8899f05c23f9464c8ddb15a2298455d8a4b085e28ca0b1c40f00ba043c2d6851915c64b34a4482332b4d044e64c883a80bb043c02e8fe12566103c89e405d80ba4acc2d6816302c24d5c1be8ae280bb4acc087803b0b5a044c0b183bd0962063c137805d100509be2d692b30076044c0b1935715c61474015810f077a12c40c781870ac2200c02185ad021e551c2ed816102c60d3c183826e869f010c2d6810f2a8e17542ed816102c64e8c071826f8676202a0afcacf1a9a2aea088c10f007616b4137815f02224acc1a7913d077a1fdca448fe115c605841be851d096214fc0c0954e86fb043c1db913d0a2233c445c802e82230df40888b11095a08cca44437d893e1a64137810f06fa0cc47f0437d815644e2198c00b007216b4a44823f15c645fc28694ae84df043c01c85ad00ba381c13794891fc22b8c0b183310bb60d3c2868519005e08fc09c917e869f381c07284b0866316b424f80e52a8d09be02e810f0b5a09bc24f92b301ca580489e426f8b5a0174703810f081e44f43ff82d522721bb43e686d104de209a0afc10f02c63f842d6834f0662043c0b18fe102be16b43619601093e04449598afd2e090d3e087816319fe3f842d685d3066302ac01d913918ee1a640894327911a105c43f42b7af8e270a14fcfcf146641fc53042298b5a26820ddc1b1223906ae4438411073504ae4ec8cb113c22d2c08ed1e30bd5000e0d58ab3000604ac08e814d8bea284208ec80500ba0a7c2d18ab5196e117c08e82c11f962ebc5d1812b0376053405380a504521f7c92888c9155e22843488e67097e1c2c508422993fa27ec4658c0d12fa2754348883b107e184445083cd079614ac45e414d823a201402e8fcb08be0b0455a829f0b462e8c00181ab056e0d245568a2b04524c0c0a6855513fa29fc65a84bf0bdd0ade08e880500ba3f2c22f82c1156a0a7c2d18ba30376000c0d58807056e1a8c34293031302492448f82ebabaa0c9215bc80500ba3f2c22f82c1156a168c5d18aab0aaa29fc25f85ef12ee32d46068c5f12fa26044fe883b107e245c30892510a560f3494841bb8256000c08e829f0b46117c160880500ba06ac3fc87f70c722ab42eb85d51422023423f81bb155603ac08284a70a36020c118802e83771a8c34293031b4e12dc626412b823a0a7c22f82c1100a01747e58ab501460d2c2d185e90a0e25dc4bf8981124e1b5c1924003823a0a7c22f880500ba06ac4038117056e3f2c55a812b151e))) (q (q (ReplayFast.packedGroup 6 0x10c58742e9832e003c001931d00660c6c55741978066003c2dc883705d21bdc9818197069229641b382d311163204127854908750d260cb85b9001e0ba40ce8a9d0b3a2aac3428033106e4c0c37b800311160e4c6638a6d018a472a0cbc5b9033a2a7455593f1006620dc0cb930285d300cc55585b9106e06749818a9d0b724fc42848197948616740198aaf001e065c690852d1421065e342874712d225bc4b68da7167627bc62082e9108100ce2dc819d27e20fcc062800f0de2000ca85889517422efc21a40118006065a007c00f070a000c0088033032f225483a4033801e0044019845e802329fc55585b9033a4fc4211400f80222abc0078a430b7210bc1d18ab48023003c52185b9142229fc00187bb273a3adc55581ef033a28ac54e93f10d0a00442ce84051cc2340c4b4896f0326065c3a889531d8647f46ad8a6d25ce258a007c5b9154613fc55a8349112a284403a80030b3a47cc007896912e6430c60a8b931236296457081931042439a27fc3490b72010c54e859d001e17ec3e7434985ce0d2422f4461983e222c001836d055a0a04615857927b9117e557842f1569003e00e8a1114fe000c00787b4884703146d0417b887a29fa019c0032b6629fc1c285b90086253454e93f1065a03143728d13097e32cc557897712f62a044be8b4b08fe120424486130c223d6c0bd8045023613f455688a31142118422f869701d623a44ad824728b20e2c019431b8b72067454e863d0b3a0c6c55a84ff08460d2227fc6eb10ee14240628435964e296218dca110b72067454e863d0f76215c827842f010a031446c8de114860efc18d442f94fe16e40ce843d1539108e2dc83a38bf65cca1a4c043153a16742dc93f10bf60314593888b176a2962187d35324f9060e0c183d9028d045e08583b681bf18e408b85f101bd0956152924a818f0954063422384460b5e27f937a8447105c4458466841305fc0ef414385ae4c6a062c0c5165a088c0a18043153a08241d18a428413222c02182230286000c60586eb0411088e0258aad02862abc39b89b7018a20dc3bc8959156a010c54e93f10cb62a3c5558e030d0e27bc4f8899b12da26d438684fd04460de46c891f3219e1abc23f80670afa064c2a697068447000c332814312b22ad444590e314da012c5568aaf00862aac34380c527e2380c4f483e31a6e290a0a1c0c50286215c5964143956a000c33288950ae903160258aad000619940a18379018a2254740939d1456105411185751569088e332885715561e5472691271f9503160a1804b106e19941a48fcb156a436c4ac859304461024211830f29da127c497913916360312187c42308120de400182231066486c2ab89bd061e41e42e785d122722c6c5bd86332b2600ec264430f86f221a41878fb30d924722211c3790ffe219c434953707ca1b04310440980060b541e9922b10ce21a2111c00304463b0c35d922a8693050c02197330be2082654e804b155a2abc2d98db11eb629fa0a1ca43000619941a48fcb1116438c53682c3078a2a740258aad0286326455586870812163410486030c1910261a48aab1486000c3328fcb1116438c53682c32706012c41b81b3082a3adc18a85c90869050e52180030cca0d247e5888b21c629b40a189a5123e0b0c9c1804b155a12dc5158409218629642e4868d039a2cdc1fa8d5e88130d247e58a43153a0e8e00186651116438c53683c500962ab45578f0313d224ac4f889b50e6e163425b8a2b0286270c4d288571d4e597c7cc82a10812183cafc434986920e0c02580031d6e20d437689c92222007417d9489136e010c55a85ad148620dc33285651fc2127c25395d1005e16d45ad9752869328ac521804303d629b42118a5906920b0402585ad156a2ab400186650f2a07341d183f5085e2aac70385890b064acc24f90310afe0e1441588708aff010c55a866500962ab42d68a2b03d629b43ca842314b207342178aab14860b041a483a307ea000c70385890b064acc24f90310dca2abc34680530bea1b744d28c0d1d7615fa2c4c7ff0b2d10be346902d227d108e2d680030cca0db42058e4105b60a040c581df05220ef41da96cd07aa5224b60404b800619949bd8fcb156a18742d68589009610bc34b8591084650544018a6d0a2253b456d81ea8c3b19949bd8b2c8b132aac2c48a6d10ae3f2c0018665044607a45578ba10f89162642b8fcb000619940ce81e9155e22540d985888bdf240457245b38e6e26cc4f785b28bcf04bc50545d380de2c322e3c19d0b5a000ca4d45b788ca1cb22cbc6992d9a350a2c8c003033a16b499c8ca68b1b000c4ce4589804616b41ca8c8f292a1d7c11993f726721cb4ba1846529f915d643e88790f52508a2b4c7992295013e20d804e8ac3072440a425f86ee335a044ccd114fd00161f48fe305aa001412f935b1d1e08cca688c1b086e022465d425f85aa3f8c3b08af90ece3f04048890b086e47dc9168ec4800b16b432785c102122f0c002822881570d64508406996be304c5578ab50ac229fc05594c31bae2aec21e806904bd02ae5af94c31f962aac055825e8ac329fc3c586a32986334457f8ab08ab320442aac9d90a072f2c189c78b0625036e04680da84bf1a5c3b08e970d96129c24f8bf10a06146c787825f1d1d0dbe252874517b508661ab82188553) (ReplayFast.packedGroup 6 0x307c0c5867b02c9062e0018441089220c208ac00300b23244072815b04663a3c5598183076e04f40178639077e160c3938567194e3e0c0088a590076045403389710106307c33d818b20ee1df416081c6822b159c08a97048307039400180591922160c39385671f06056c11c8233001a0154085802f007e08a42a385430bb217c40c142298006016464885830ace3e0c02a80e5046600340178239021600fc393815b0552176c2f885410307131c2bd8c1f0cf5056e11c823300460e54a44803f0ae245847c883b31d69039602c8c91000603940ad87ff21d24aca0adcf832d9a0ef2072c0591922000c072815b1f0601541de415b82b6039402c8c910ace1ffc16a92b30e6211bc2ea85f526a63f7c41c415b80b249fc0c1815b15f219820add4af19350396072815b0307152c29e872c82b70164072927f29861982072c0591922159c00185d70bb617c457d8bb280b3000c02c83af01ca160c3418f832d9a2a742b38ca7001a01541d883a507ea004452c94c31f361044434815b030606cc75b8f21176614a439684270bb5060e55a861120ed056ea618ab5153a0fd43c287a5070e41dc43185a31fd903960018059075e3e0c1d88c8f0d3e16b40ad802b0a36530c072886d01d64052072c003191e10442d68ab500b22a742cc80f516ee13f47e5861912fa27ec7f7405980060164647823b01ca2d047cd40e580b2279c11d8003191e2c7c7cd841107ae0b7c7909302816f220c1f040598ace01640c183f50022000c0728b01016e1a0c219842d073e29f2072c41129863e6c0018f830d3a14541d687310e5e1e940759302816f004452c84110306530c2078f9b0ace016400192b301ca2c041dd868304661c9c39182292e0a045401780b700060e142fa881902da3dc407984ed095504562b380b70bea2ccc08a4229953a0fd4b158083005e19ec0c5907713ee1df20c5c0030366162cab7405980060b547c183d310d2279c02c89708307000c2d68c8f0b5a3e6c2f285170c9a522431b94af04662db41dd87ff24ed00463108011135a0db4310801105b6000c2d688030306062c34d86991286014c87282290b9a0b82114c01105b6188400185ad10061a6c34c96cd0bb6193497c418b8306004416d8621000616b44018023128608a41fa953303161a84a1e83730f7213aa114c0110dfe2acc0218aab018a326416d8621000616b44018683156a3bc49d8899713d20efc35786ad0226064c23f86391aca176ca8c8fdf0451060e2058182852f1bb437984ea8307000ca03837100220b6c31085ad10060c5426c833f28ea5b3434c8835052e491a068d475141600a409780d08023118400841158ace17d456b40118022060c55940b3955a1a34a98401186da04540088003050202cc001836d18560a04205862105b6001c2c1869928761252003c1871db60ef4aae83d7000d02ce31082db000602cc34b85830476120a08ac62105b60c5400189a71d6e105444a81148c531a7438e800d077518860c1861f956618760078a8e830722440c146138baa257c2ed461185824b62234c86708d1183e0c990ca88d3176c23484a70d92468a306c69f26e115368a582c70a9918263e587b684170b4c8a4841d0415179e1b282d3229210745c1426f90ce1b04aff42558d361fdc1378fb906ca09522e4c7ef0d5225aa2dac7af0bd516be16388a08357224c1ec84110356487c43d8b9f20da1f2477444e387b2221c20881ab21c621ec58e8b9e84c7304c1ec8b5f110e104473a884f1d1e195c32c826309c50ade443876117562fc45b084a3056d09ae443826b0b11165e1418cac8b271ca423287e68b23100498c458d87a60b54188830d06ea06f2270c3e909c11626443952e8aff3b2c678815d0afb04bc00345758296053c83844d793b22f2c4f08b4b0f16253c25f8ca909ae1b82231c4bf118a48a40a241c18ace070423142238dde088a2b9c2db1542155e2f383bc8a9b169c4c0450ba88a1a345008e4d208a48146bc435f847208cc304803f0a1649ac1af417782ee2fca095c12b102915266e284fe883f0aec1ba845286cf02548b1415386c20b4ca838451151a054c01c820906750c86b3e83210bae05fc3fc82dc8643159c60c841e84cb4314462832883b7349418540ef8d0a280433e40db8be6036c13283210032076c07785af16550c862f986f506cd09960b5826485df1abc177883c82e705cc16583208a5b04941e745018bce0ed227fc81313b230cc46286c51a5101fe1c0807f01d112b60078ab2840719947e594890405120e397872b294615cc9e5424b8d36092a231c5670baa175c25096b4883f159c20f445f804612b495996cd077a458411c803e88771a1c8c342858d0a31d414288f4886b120c356436f8be60dba217c80917f2337a211c41b042110161ad906a874709bca9b436781de043401f434987023d0218dcbd90fde3abc2e185c508c6122434885d285d311443ec8454852f1f540ce4223836a42da0f1c7df1959078656c80e4832f14042e48a1e828f067c570411b83c2078c14b829919210456001836d0816051c19f833d07ae282c678811503bd03ee98b85c2808b0db4445894d11f21bc41114033808a046c07d400f8b72000c0078033155e065c174808517c60c6a174c197096e010c54e859d05d2003c0cb86eb00660d2443b856a8693)) (q (ReplayFast.packedGroup 6 0x1cd2011c02316122a3ca2184ac8047014c1738037000603542fa85f1003a0e0c75b80bf156a012c2d68023106a0a5c17d8e0729125b3ca4491c900b2159206ac0d51566000c1c18be481ab000c41b838301c23adc728930280a7014c0698ab3001e004401b8a5900063adc44a80d5148e28fc50f868d03663ff412087f30919035644a80031d6e034c559803705aa0e4c76183d306f2393c9ce8ab5032621a48088c99245a2aac35789971de20fd422a83b902a20352029c293017e290c761871500a5039641a8a9c80a72acc30e83790006040c4198ab3018a02fc55a810306f25eec02984ef2605014e01b89b70022296400186fd00a60392081c0bf26062acc00780bf0206042c54785ad0811042e01b8ab3018a2ad400789b700222964547820701c9040e2f8808481cb040c0c840dd83020bf206ac0dd151902fe01b888b0822119a05bc5ef044902d62f886eb08ed01667ef82a6809700dc4db8a9d0022053452c40378096187c7ac804b112200dc58480d3039e016458f876915f202d431c8137026202dc00188030b320eec38c8c1f033a00447e58a59051a0e1459340b7809602dc57c8891006e04c458f8719077202fc14d83f5057e04dc5848769033a3f2c1968ab50f0a034c0088a590f6e0a342a78863068e532205fc7ad2c3102de57c8891006e012c5848059163e02d49598ed7075a3e6c28a8730816b1ffc31440599eb22c7c57c89e70262510a025d4c300b202d42b38cf10b5a3b2c07a83bf0afe2a742cc80d51566012c9bd8ab5017e02dc95e40bf8e663b4c7f740b7956a012c3c284fd01ca186205ac0d50f0a01640018c8f016a02dc9598b01001a5b34085872316320ed405f8639077e2ad47e581150cae37845594115a952198205fc003191e02dc05a805516020aa4b6680d502162c6454e8011030502de05a805900063e0c34e83b3017e1cbc23780b724fe3cda05bc0b500063e0c1d9869d017e1cbc237850f09fa323c09982d501ea184c54e80d50f0a18e433080b7156a3f2c30a80e592c2216a05fc059016a000c7c183b3017e49fc57c854b0e6603543c28ab30c72012c3308ddf115d02fe0018f8305aa02d405f85db0baa04b44af40bf816a000c7c183a905aa323c06a80590936127c05f802f04d203942eb9353148a54440a88115001103960018f83016a0ea402c85f51d7e039422b4115973e5bb2072c82908a102fe06a80b500520404a4a94c30f0502d600180d500b204fc7c182d5016a1c641dc8fb3017e126cad340bf8bb6175409c895e816b000c02c80d5027e3e0c64780b501ca04542ec85db02b602fc1f0411589360454017415b8be2000c0998f8301aa1734330850f096213da072c003191e016406a813f026602d47c182d526a617d4072815b046608e4392802f093613dc9c18577000629143048ffc82b71a741dc872f171611bc2ea413382b62c42072c3e115ee02fe4248ecd1d1d02d6001805901aa04fc7c1869d191e004405a81390276023409983b908be214c02f8725017e125c24f85d102d22acc025878514b22ad433d8165292a216c2498b28817f000c02c80d5027e3e0c27b8f6d0aee039205ac00300b2035409f80b508de1c9493f85da816b000c02c80d5027e3e0c34e872f074e02d42f8818b16321eb426481fb0b9a02fa0c5c0030022016406a813f0d3a02d4647872f02b62a740c1ca59156a1e140a6c14d0a0d02d60018c8f00b2035409f869d0e5e056c0148f831eda175c0f084971d1e04dc05a81690cf60594a4a930282d3000c58c87a308e61fd4718882c816b1a7406a801104ea02d401d816126f6000c1c2883110661f2cb14413fa566371c58041158ffe4acc2378d8e81d7152c3c040e58be2132206ac0e5022a0ecc1d392b305aa0afc3ff800300b232440ad8a9d047208cc2b3801114b2530c60f8ab3009619ec0c185f500be03542e893530266059401f85150e5213dc25980eb0b46399c55591c717f903560018011022a1ffc02c8c910ace0394119815b25660e9c0c185f500be307c33d83b3047204fc2ed80d50e52143c28a802f1dfa00fa06ac0591922159c09f85db0c72000c00881150ffe0394119815b25660e9c0c185f50be2530c559804b153a1ccc2d188a901a904fe02c8c910ace0394119800302b604543ff92b3074e060c2fa85f1183e19eca618ab3009600441d982bf153a08e452c849b0b9a3d8c237846d15ba00bc75b8895027e05a401f857b0fb6114c1a385a301aa05344bf892705d5060ea6180030316126c7b18add030600bc44a85d7026e20b43eb9510831717547b8854b0a7a1ca20c1d4c30006126c7b18add005e225492d87d7105904560018059192203940ad82390466159c7c18583194e1c9c0c183b7022a06fc2ea85d703824b8c2a090e5098e307c0c5867b0af6059401f41bfa986000c02c8c9101ca056c2c180111f06060c341856714b2071cb828971037e0536051814c837f2acc0258a9d002206fc52c41c79566012c0018059192203940ad8a9d0b0600440c1868314b2026457a81bf8452290a08ac0590306000c64885830d06159c7c180e502b608cc31c8e8f022a071cb82809900fa220455a8ab30096004454e805914b22bd4114826712f206fa114c2c10b46385c2f441c781ca08e408a803f00060164648815b03060edc7c190e50b9e) (ReplayFast.packedGroup 6 0x276c4ec8c0d136232c43c2809900862a747ec8aad016a180c84740b5907e380c1df8aaf18e21ea40ac803e810b000c558404585b6010c2108007274a058405a403b88420b6c40480430076011405f8187068a02d49d2404585b6108440480bd068a0cfc0428023008a0a4422183b4808b202416d8421008a02f621082db008603440018099010a4764332803b159e108416d8043007a15cc148822b274a0d1c05e87e12876282c098943d1b26035c0828a98817b202416d80850046010c210803d0ae60a44745408588420b6c05e8085018a4784a3a40c58086282c014812f1d2244c205ec03b08420b6c4048043017e061c05e8344817f0ed42be83bc817b0b6c0218421000e4e9401d80b586d63af202ec2db008610840038369274900ee2108043007600e405a816102b215cc8ec913700ba03740c7953d0f8e1f2c36640b588420b6c4048345010a4764a33815d26490216001880905b6108419f8347068a07145678ac50f0a309202cd2b3022d012e395835f0e5101161a28b3503bd008e4049224802317cc23b400f877e064c5c3400380460114266801103ce000c37e800f1566016402580c5010a2ad44578a9d1116168c0d78d1314b225ec127841705ae2d2c0e2879d04f502160118045099a00440f380030dfa003c0428ab2801f003c025889107d208dc42840858046413c02280c51edd000e02280230006012c284890d156a2acc062904f1edd0166508801103ce008c007804b008a13340018a4506fe1bf2008c011016a0114042802314622ad402c878b1edd0216008804b001e021401185a301c902d6021826c810b1bb41be405980b21bfc7e540118022021455a4011816a2acc062888b008a12fc0088a6d145612dc55586851c1e5e0c3ce841714b102d60258509004603840074085808a008c557843d1c36021454e40238006012c44a8e81016a008c51540b5801e011426682af0095008e05a8023035e0112011c003009622547408a2b001e0114266804b0abe28443f9802300862ad40088a6d016a0fec0698ab3018a12bc66140b58046034c559804b112a000c740939d001e29642e3841480472a742d180b5156a2a74001804b001e034c55980c506f20114266855f112a3a049ce910b196a27f405e8a5900460b740e28323155502f655a80d31566031400889dc816b2a74025800f008a13342af889500063a049ce847514b2168c05a8a13035e28b205ac0d31566003c02284cd0096157c00188951d0211d452c80c500221d04536400f80960de4022861f0dfe0fa41968a8f0a562aac007861f00960de4001890d07d219e4261400f808a1334001804b151e003c55985fb0f0d025e39088548097012c00180971d6e010c05f409780961bfc55980c50096010c37f8ab3156a0044536904f1486216c27989fa810b1bfc02cc0c51565012e54e808500b2012c022801100062a3c521832b155a3ff42d184bf14224f8c022801114da000c55785b101a628ac55980010fc902160088a6d112222544458ab314862abc55a800113f6494202cc04b153a01140088a6d151e290ca6185a3156603140008fd680972a74022801114da003c2ce8ab301a622445578a43065612fc6e88aad012e3fd45558639193d011653f80590096011452c404b8096016444580b50006021437b86f1017a1eac6638ab3001e031408a40bd816a016442b83e30096021437886f71116004453680030206037c41280bd01aa215c1f180bd022a222c6228a10817b004453682c90cca4dec05e4103862a065c00185f71989037e00880df1565021644581030109037e0078204810b14240088a6d0592215c00183e3010a037c559866524164dec1c180bc82070e1477240df81be215c1f18509002229b416483151116010c00180851566034c9058383020606841df956b02160c5493d8d8b14264384501410390ae0f8c28480851566222c7fa81330229037e2848a4281ab28145fe8da2809701640218857016a004400184b72b661bac43b850907c629645c080851566012c05ec0d3155e28ac6dd8aac810b0044536800f018a283451f80d51b29016605a801114da000c55a8059017a296406f8085273a07aa06fc01114da0fec00195b3173a2acc0078ed510d62a8a05ec6eb156a0044536800306da430c5e0819d01be02145598a9d1f96003c54a88fd24a21a5c4fd84bd000228fa02cc0b500b202f405f80bd0e962a2a05ec0030dee3adc5e080bc80b302d452c8003033a0cb408180bd112220947e5811500b240445ae8ff5026718e45894059833a3f2c1968ab5002201645364115833a0cb40088a6d021728347768da2820706741968ab5002229b40698ab31f96003c776844a817b2acc0078872816b29fc2f880030366040c1b6838306f20e1452c801b016a042c0218a9d0b462abc5158aab2baa290c508856b033e02f4a618c411565042e00181b30be2040c1b6801106f22e041c2838314da5c4c55a4103800626fc7288be526050386a6184b881ab00044bb40bf8022581a02cc44b14b1014e30b8a84809700443758b0a806f0c0c5d4402385a6000c4e9847b2495004602c889500962acc00780230022296402982c1006e000c5568a8f14561a340d98ffd14fe4e1c508405980962acc0628023002200dc05f96a68097008c0088053006e034c37f8a9d0b46)))) (q (q (q (ReplayFast.packedGroup 6 0x12943698193139611a403380851ade290a070c0110496272c07480e102ee066c55a8fdf060e1fdc3ff869921ca0dbc0428ab52136204c4ec8bcb2356199493a823486df0d1c042880f0602276419f8bcb07ea1c42183c01101d205dc0cd8fdf01c22ad437784a50fa61dfc29f83992356088e4fe8c4b101e02120bbc0e901c20044252808502ee088c4078ab513b22f2c134c203235505de31c808501a61ccc7c28fb304d237fc40983470e4103a637789cb094a0c1c56a87ff10ce176c2ca8f8481c324942d180e106f2290c008836f01d22964003817706e243f20bbcac102ee29c2074c2c121fa285440880a313b22b7c8e78b030f5d0386521801106de249407080d7016a1a342d180e9000e037c16080a3139a232c4bb85b31fb103a62d180e10d1a03a21bcca4300220dbc49285a306f2038405a868d0696296400380e994da3d7c074437994860d646fc8a15142e001c346873714da3d7c9c840118dde006400843738b4643f21b8c2c314d90dbe49280d1158a286c2d1835921fa0b04161836d94c6001c53b42cf859e4b9a1b2c00900a90d8e1db880104690d7e60495652a7d01fe24c806502da01fa1a8c6e906390d3ea52884f03c252a2196c6991e4d0c8e0e6906e863b1a6c6a24303843e13c205bc27f016d0bf634c849f0d950ade10782b685f70cc41a7801b06c21a64433865f00a224ec60080c5246613d2175c58f16610b860d98fdf0bb6175c16fc4a501890b5e24c805c8503102c1da8281295a114c76d9480856f078401742af93ea379c06e4039807203744a442ad91263ba2155c84f109a07845f842a9825a570c11b42a7a0b239bc63f8234853f16a445e403b8b4600ea14cc6ef0da50a5e36586d10dde264214ad2ef101d0a4e4ec868f19622e4c26d429189c60ada13dc2bf17020f641cb4275882e22343d4887a84db1efc29887c0823b1fc408e4267897e0c72025c60d009505e639b817882bf1a640af415b910e056a12ac02923110906300865c8013180400442378c6a2a7211ac631153908a6b668a9c844b5d4c54e42178c9a2a72108c6511539083e32a8a9c8417189454e410982122a72087c10f1539081e3118a9c840b193c54e41fb8a1a2a720f0c6531539073e28b8a9c838f146454e41c18a222a720dfcb25153906ce2d68a9c820f041c06841af86a215820d0c1891199067631e844e832f0f1ca074191882e10ba0c7c84513bd062e3ff851c83070dac26941818dd2083a0b4c377042d03fe84880fe82cb203c068416186ca082a0afd4ed04a905764468cde82831a5c0a0415b87d225520accfb31ded05364438704827f1ffc5b8413986c612f2099c6ef29c9043637a810c825f08ec1af40b18eca02c2096c62f153904ae3198a9c822f18dc54e411586de12942f989cb1eda1dea001c003053d042e00188de820b000cad8410380065912074c0032a51039e00185f881cb000c2fe40e180062b0a06fc00314c1035e0018ac881a7000c44b40d180062b3a062c0030bfd02fe0018a968173000c52540b580062862031c003101501760018700808b000c55d404380061bea011c085008a008c3d18043153a2aac61c8a590b461a1402e8a430582402202ec7a326d61fdc84584111922008c603858d009604b4790404580461e8c0218a9d187229645558a6d0d0a0b24809403b897e04aa011c03b00461e8c3ac860d0d2e1ca41af8043082222343848c0704221f3429c403b808a00ec04286970f461d6439480230086017437386e908ca018c93286d10a765abc108888d187243ccae383f510f23ef401787fb1f8220544ec8b031422296479c8a4280c71a5c3d187590e52010c011805d0dce1194841405d8eb21a5c02e40458d2e1e8c3ac87290046010c02286e700bb1b345978188808b1a5c3d187590e52008c23282ab0d2e1e8c3ac872908ca00ec01186e9003e08444468c392106108c87995c70fd2499411e84390da202e407896af0ba203a201dc6970f461d643948023008615c427290431e61008e3ac88b2800f00ec21082db1012010c003803900460d140738291076a0ef4031812f0011008e0038043007a10840688572800f02fc0038023088a0ab2003c2db0086108405f80b5000e4e9461d82db0086108405f80b5000e4e941a38809008a063c401805d043e06040ac8a0b28ae00ac09696df018a47641b5928a818b00ec3c287a92c5a0214808881113b626c43878a2f156e460452340b5a8ea02d428040bf81a6000c40482db08420cfc1a38345038a00ec02181df2022061c76d80bf077a0efc0ae91d90f0a03145618e9f02bd031680891ac8077108416d880900760d140628edb22620a440ef803b01a5031616d8421101200ec1a280c5030e0a441d59474818b202401d8b35018903565a5827a818b031416d8421077a202401d83450086035c05f96fd01a9035e40483da81ab202416d8421067e110ca3b40c585b610841de812f00761dec069880905b610841a280d503be0a6406240d590120b6c21083bd068a010c34d817f017e057490786cc81a7202459a403b88420b6c021803b0aae0ed201dc04305b6108401d80b501a30a54062c4e523b102f634c84710da102d6a3a823f0052282a01dc42105b6010c022823500750116aae80be8077087c01d804523b20b6c0218421000e4e941a380851026) (ReplayFast.packedGroup 6 0x51c515428f861e203c4ec8bcb1fde217c1fa828f081f0b5457a94d1012a1632187c30f070b0814134430f800a02847e889d919620a9a183c73d19590a9e52c8df51421028655780a1014b155440740a1814a0dd405082d51976025457a83f5155e2964508835317a502961b8881313b22f2c052846f014a02841b8881307162a3c4ed8c5915562abc55686f914861ecc21940a586e20a9c5c080a4851f0dc440989db18be0a3c54742a781422a3c1538288856b0ebc11a810f007d0a9e1b8881313b6317c147c59d06e22aac52c8a1114862d441608dc10b922b7a052caab155e29640528a6c85130a24134c3d904d2170421681be85130f6410781e115f200bc11982b50b3e0e12134c3d910a6170413481c7039e1c7c9598f9b23510286050828798da19fa121cfa52e0902861ec80a106ea00145ab803102220b541d38cbb1d1e103c157803920f23f04004909b1d9204b2050c0a106e2090c143820503664d6c74d828925662abc40989d91796109a144c49726a6176a143c371102627645e589db24ea48841438a4284870f6414482050366090c18385c085130dc440989d9179605268279274814301a4144837110262abc4ec8bcb196229fc14785990366159c86d85e909760ce40b881490fbe02844d7428f86e211a406285d7061e0a3c1534469840a509419c430fa6b6175418785d685130fa41ba83a70512203c4ec8bcb08d211be4d58a6c88d327645e5837507d22d5c018811105aa3a3c15780390b1a41e47e0935b0012109e2348aac85130dd41f48a5f101e27645e5962707ea0fec539803109e230b406e82891d8d0df63248a2a81ef0ddc07b431994be2b044308a30862f426c54a8a930d4a295418b8bd285eb053c18c406f906e01bc33b82f504ae0f42052c81313b22f2c58191d5207e2bcc635837d014a1784213446d814a48c2234cd89215619941fa812d1b0e33ca147c80f13b22f2c3348b0480672f640198919051d119e4ea9217130111962e985c905ed118634382c115bd113e776898081031a3404043dfa97e0f7c16a844f190621bc09882ae88bf098411a820f005d117631c8d0c806716745ec803286870784429411daf5a2782040c9db130227845a589d9023a48040408568806725f42e2803321f10c66a468318858752fc92e82b684c30784161413d8ec221345d5813d0d2e1cac39482610685116e94f820f03c25132219c9d9179627844e389db136210cc556444f87be213a1a7d4a5069e083c60b443d8912120421e444b858e45ac88d86b0858b067c2ce8687102a46dc4ed82c5058e31645ec87b30d6245ac03bc59d0c7e01da224c73319061abc35681190a0903b634280ec888b16745294443858243f2220c5330c9510f61678d28885f09b421744398b36217417f82b10b2d10ce31380b6886331645ec898122362e3a217d0530f81029e33980a71b2510b608489e6885706dc02e4427a0ba4022211c59d0cda403431f870686c7305c423810906c5014e3578d8500a502de6c490ab0f124c540a780b687631a5c3b0860d09d2159c74786970ec2214c1df94a9094e176c03383b088430b142d743b383324bf2143c2871962168c78583b30daa227c4d1854c882b1814154440f99e64d6a204c69d0a1e1ca21f6c1c1046e0e5e1cb810f29290f860628fdf077a1752046c109077a176c2ea808d01890c3e74d830e816f02dc5ba43dba4422b321e5c1b3054e175a1dec23720b208d2153c1b305520a9c2ea417382e616a213bc4a104ed0b763fc85670516076416e43b3829e4cca1d8c6d1032635ba121c20510a606cc2e08767021209a42b881c71f36090a1d7c1cf0259002e005803d22be08fa1d6c6970d3e4d3a10ac213042a1bd400e43aba9da530483c43a98ffe1a7c34e8a74874f2004a608566874b0704397439f836e23dc26e439980962bd21cbc109072a3ebc1144395838e1a7439440cb912610c4b80842b10aa032ca864393800250621c3c1c12c510e161c28b3903b90e163ff869d04520eea0eec2331b1e3e6c10595a683a724f436e86db03a607721c1d32110b6446442e437f856a0f541198f4286fb1e4c28f4317901e27844ec8b4b179657b418b885c86f31ca484581c1005d07c60f885bc86e329644dc808486df1ab435a868b04ae5d7a1a4c2bb1906224c1a442ef98b2303417742e98ef605b41eb82e886930fb41a4434b9e1e04b40e08bf0860f042411a42c3838204b213fc3ed00c907c61ce86f5057607c2134c109046d05de2f983ca81bf0b9c05a808501d2037c0f5881313b22f2c5568177156a2acc0bc8aae82ef1ccc55a909b14da4d6c070d2750409037e05a8085094a2ab407480e101bd03a61ab8a2a81c31e5435b40df90220b9c0f58ab513b22f2c4f08b4b13b626c43468d790e224c343868269029e09fc2ad82470dba32b40e880b6816b021406f824b01c2116c0cd80b50fa6305cb15845d0232129437786cf03261ccc89c8ad500ce20dc2c48a431ade204c4ed89d918be26c45e582f70fe20b0c16282c7114224dc1e8824d04d22b1c35b870e81bf004437784a5016a2b5404280ab148502d6070845b0336272c008824b0fee1ffc34c84692c56439460b884d10a603a40bb80b9016a0d2c06f843325e905de1a3830108660cfa074c0e108b6092c0cd86992c56305c42983bf0dde)) (q (ReplayFast.packedGroup 6 0x1f42729507168901d6029806d002a4a9c04a8941000a09640dc81b100ce0d8419a82d300ea2ab45089425151e28ac536859d06b636646868c5b13c2276431d89c717960a7421190aa80eb0fa43b086971e1e51641f8853d048100560298005002a07ac052807514da01964a082db012604240878c1726b60adc1058207045608bc01f8229098a0cb200ac01500da014c002807500ca2ab45088a43151e0cac1ac968280eb005403a40a580a6005403680a480cb1bbc1b483d90816250416d80931d7e09744878ed9047e01940ec81011d7a4932052d09b062a203c4f089d9155a290c5478b4b17963624855859d0d1a4434af6866f1a6e165a00ac06d00a6001430580152c0e005434b8369014a1bbc74b81b5056e0462052c76105561a5c00e80a51e1e0adc10781e11f2606d4b5784a9017a1ca4b1494a30af24e7c08b40a597e20fac22383a503824254a0a821280e72844521919d151d01b600283ef00da014c0028073040a02a41e580a506fa426c62e8205036608d47ef82df0bb50296002805300e60294054c20505c22502052c07300da001405a8205018a0f2a03ad7bf155901ce0368a11284a290c1ac833880db00143b0869701c20fbc034899100da0e9410284de80d3432c252806880db00141f780e106fa290c036833914da1e141d8405380a62aba035c6390151014e0298fbd102627845a596a100ea0fa40528053000a3c3c0358233056e050412481b903460b5ca76406b800a01d41f48f0f0c7202940298fbd102627645e589e1169623ec4ed8bd914b228445158a8f264216742b68ccd1a1a11fc03580732196064c52c946f209e07cc5e9893d0546100c242407580ea014c0d6cfbd01bf5a8c409407580a602940f580050ec201d47de881313b6317c06f82b703c205845118a091476294431c89e116962f64b56878b039a1b743f78d1e82c31a5c0ee81cf04a9037e7878269077e0c1203ac0050ec2029402981eb1f7a28445218a8f14da01d42ce845d26b5029600283ef00a63ef400280a501be204c5e6816081bf037c5214161814a03140a381b3040a0f842eb4147a84a49d2052c053000a1d8434b8fd113b22f2c03484a5052e1cac3c28f8b24ea06cc102834a80a700140298b7f0149014e41b8053028e05820bac84506c505861b8881313b6317c5ec8a59142250945218eb3151e0ce403a916d15c236048cf82570881051e0298371000a02d440989e11696426c059411984fe3c3a070c6970ec21f4c03440b78e66305c3df811904f209447754057886e144a029c3711486296416080050ec220444ed89e113b22f645a58bcb16064c844f68313209e0dfc144935b127a15b44ea86391d1e23245478919114100165578aab000a014c12c805703264d74556405780a602dc02b8aaa816f001412c92a705a60fa420e842915f2170405b922d01c206b40f6853d2c2d03869168c35037a1a74016872f0482071a05bc3e9000a10742e08af904b24a9c0b081a9101e078461a89d908122f2c050c78524e9015e0028053014209640c992a700ce0fa4508904f14561a141ad8d7d10221ccc4ed89d910a62f645e5863901c2015a050c00500a64a9c12c81a907d2262c0c989991bae1ccc332866910a606fc22f82050129024e20591a880a7014c0028aab155a509437c8a43012629b4195935d101e49cc0cc89d90b4a169c5e5889d129e384442e409388160b6c8d4821f101e3cb4986405395560014521802514da203c4ed89e116961a1463d8dd70bbe3fea012c60b002b0f64205894105b63b2ca6891a9047204bc0878109045206fc01f8af9005e1a74394857904c100161438aaf15560014050801500a601e41bb82d5223a5eec65d819300ce4d745418a93004a3612029cfd113b631640494015800a02841c0801500f20b5488e97bb101e32ec0c98a8f13b6019c9ae8c591506014c012c7ef04590056002838b06e220444ed89e113b231644d889c717962ab4a1286f914861ecc5ba8d7702ea02da002caab0142051c00a8371101e00144ed4015828e028440889d91796276c62f838b017620dc52c8a2b000a290c160819f002a1e446328bc50e9217b2002cbd918b201e43de8005223a29fc31c8a8f0326422200ac81113b22f2c9908b0313c223ec4e389db18b220dc16089ed033e08644629255024a24cc1e88253040200940fc87c320be134400a414787b20284144814706e201e400282d5051d051e52c83d90142051c03c800505aa0a24147ca7f151e533c2ce863924c5051e40889d917964c845818a43058227b44a78ae5028e0e143538a8e828f276465889db08da417485e411d863229ca050c11d0142051c52f8a31160e29ca0a3c0a11f7a20444ec8503023b02840a3828f14be2b04518811d101d0a3e147814701423ef41878a5b14ba20444ed8c6d13620c0a187c14701423ef41878ab7145a238c40b430f851e051c0508fbd1022276c4f089d913622d2c5e5830f060742ac3c483f506062dd2187d09b202240ea147caaf01423f444ed8c590126051e0508fbd028e0a3c5578e2107b23b2c207428f8142051c40789db18be109a0a3c1470cd20e120a3c0a1061e203c4ed8c5f051e08cc6eb8ab914be28c454a8a49028e285a119c3d905aa116c134820f03c200bc11994d113ea10dc5db4427955629645478a111486) (ReplayFast.packedGroup 6 0x14e03e889300de01d41ec840b12820b6c049839b00a60dac9238ebf068a450422b8187057208fa03ac08d00de02140358aab14562ab4521832b06ae10ea037c07d004612d4036d60700d701bc03e806b0ed61ba494988930f2e0aec03b8c85014a2fc4705806c80df01f403586e900fd01ae03e807500d60be4037406b80fa01ac03a808b012e02840d58b81010a0dc42d18754814b224c1a481f08143021403a837100fa01ac04580970b462afc5328ac708c2293a04bc0231569022e0358925156901d6035807d05760da455a88931c0a105c77f819080d701f442b807500d601be15d889307d20dd45ff841f24c2260c0aa8c830116032a035c08d00de021403a807d182601ac547406f80fa304c2708075010a02340378a8e811b010c03e408b8576224c37a8c8503e22fc404b407580ea01f40218aad0116139c69d408b80fa01fe1b482bb112601fc5f88771180a213203fc8931e89010e449804280eb01f403f88930eb601d4155407f86d20f642058cdc80eb021403e84e100fe022c2668075151d022e042807d0eb6138403f83690576224c69d8f3d2526541c2298bf10b1e01d453d407f982601f6002808480ef224c3b58ceb0a86441a03acaab0b3a290c53f832b14da1a1423592a111860bc4456406f9556290c0768a5880db0aec37a8893190a2fc42de833710aa148414d81c280d70dc42ce9011102a276c62c898128722e041568a43058e1122029c3d90501010e155877319060adc6744005800a014c01c804300d6221c9b3815b124a090409b885707c60fa4014828d068e04c4603813b254e205413e89da808700e40358005110e4d9c0ad892500a6090409b80f710ae0f8c00d83e900520a341a38b970e6618e43b088150086276c62c806d057e1fc443781930d5e2aaa036cbd901ca113c2e1847f203207ba029c06b000a00e45af8053068e0d8406f406b800a00e40ad9367124a0dd40298241000a00e49b38887172e0dd40ac8419083600fc20883e9117e0fc409d87ff2aaa38ec74d8fab163221e2029cb9726ce05340c74039800a221c42b8a43007209ac2c4805301d20f8c037806d00d628c452f90fd035e2b043c2813c80df221c20b8809032221eca9e879705220172035c005148600e402980e91026276465889e11696276c135885707c6221c035892480a72abc002803900a609ac42b83e306e2290c44389251026276c4f089d9169632c4035406d910e2e04208827a80d7317c52c82c113aa450c26d8bab00fe29fa01cc06b000a221c01c8809082e21eca9e8b9f1c0901ae0358005007238144048887082e21ec2bc8785148603a442b8b5f1a3201f41f18183102a27844ec8b4b19622aac072801b00861994074868518f2488c25981c50d260d14bbc82bf1af501ae002803900a738144048887082e21ec5d2888706d2105c702880910f615e468c8b191fea01f40ab8159067e4bd422a91970e5e14f45f84039807200145218925155629640768a8e807300145af8263170240441b89187124900160028ab4804b0ddc0b6808b01e500563c281ae800b001400a802507d200e495382590bce06c40dc8775186a203c4ec8bcb00a60d0c40789d91796051a029c7751e1e102405082b68073001400a802500a601ac40789d9179600e4037806d023901be1bb95530eea07849ad406d80720ddc556846f014a0784aa9403986ee0fa423781bb05aa4474aa982af197600e4015836480d7014c00a802507d200149c781b72aaa2dfc1c487ff17ba019c4078c17062e276c42986d117b201aa029c015004a01e41bb83e9000a3c3c1f7863900a601a403b805d028101a640789d91796276c5ec8a8f0b3a1714033830d05aa019633489e480a70fbc1f48f0f0d2e1d849c781b716fe2004a768bdd21965abc24e8add2c520904a5185791c86045a012caaf18da01b40348053000a0094556806f00ca0cac346880f13b60fcc4c0406f804a509403a402580da0c540298015000a1d8434b8077004a29b40f3806f218a413c53f880f10ba0ffc26b406d955e023403680a8811b01b41b88053002a0014556808d02660adc40889d9179611bc052d35b069e3624855866507ea05d2046ca4314b20b040348a8f00da509455681e706e2014c0028a7f1022276c4f089d918be271c5a58bcb16061ce423790ab23aa02dc9ad8639056e4214123831b03a501b6557800500a601dc1b8806d03d6288c52888110f16072203fc3bf17e20bcc251860e80ef1d8413482b703c20582036c2890ab101a600a800500a606cc1028b9b00d201b4b03800500a601a405a909b00eb203c4f08b4b016501b610281b326b6023460b4069840a03847878bf1094e07041fc4053955e01b4034806d00a600960f5802514d901b603680050ec2014c00a869702f601be09986ef00320c74365807f09323ee2029ca4314b20b040298a8f06e220444ed89d90ada2f2c581932123aa2b94464893506262f6403b8c5f0b3a0b041c5806f08cd014e03a805300d35094521927501d22fba029c005002a02941b58075089a1d8403489910e561e1402940a580ea0294054d6a31fa1029603a80050ec21a5c7e889d9179649d43c2872b132201a203ac00501c201b684d8053844649d200acaaf00a600140368015066a4a9c12c8361012a06c40dc8075037e0adc11b82350ae2))) (q (q (ReplayFast.packedGroup 6 0x52bc97c811d02123b041144041944e0104549410b8eb21a5c6ce818880af276c4f080012581014e2858a02801b021455a800d02321eec02b838b151e204c4ed89e113b230345a58bcb1962290c04983f3246e1b1434a80b702162964029888f155a1a3446d89cd087222f4371842080a71a5c3ac80528217204c4ec8cb117960bfc4ed8c0d246e317c2c882b1122e13fa05bcbd90c7a348406740538816014c037878525f233c442d81c1037e02da029c06f19e21cac3948379072a08e40e783d700a501c60378117038e073c959901a80af290c09d8092801b021455a800d03d6204c53689d919622f2c4f08b4b021629fc51580572216099c0d9807114b1042e08c800d03d6204c4ec8bcb13c22d2c25286e70312015e556850b1455010640889e113b22d2c5e5850a803b29742858a20801b290c0498119001a04ec00e80631026042c253849f2566051455a8041027a1dec0d98056828b1ba43ac8ca7063a159a085c81313b2003400e811902761ba40c48ab5027a3bc40a281b307ea0314085818b0baa1a6410b8040828b0e04374818910262764031813b027a3bc40d983f51c0e0ba417e80410106085c2ed405782120512020d2b3295e0aec374831d19d601040a382290776379c1db8eb900ae08fa0a3c9d9179627845a5888f2ce22ab453f8a590cde1a340e9414584220ef2085c81313b6317c60681190d961b3c3998193107618e40858067192a296200ecab50232003409d881313b22f2c4ed8c5f00c61ba4252818904960aec09e801d0ffe1a640d08229036a1afc101885f10b60fd43c283b70fce163ca57413d911e0ce200ec9cb094a1ba464386cf10061dec0c982bf04220bdc033819a801b0464374813b05b604f400684a5102606840da82032e8e2ad2006c141027a102c1b482bb0dd20074062821b1d620fdc0bf80dd0ace051436084a7093e52bc0c0800d0771051637485d91eda1dec87b92f50d95050616d840b06d21ba4174831d05fa159c7dc808325ea5c14365800d094e060209ec6e90d2e1d640c4831d05fa129c0c0800d25f104ee408813793b604c60008a6c823b102c6e940e181c23e9a08cc0130109001e0d98070800b0014003404d800a0132083c005020d040e002893e820300140d340f7800a4712079c0052e8903b6002955881c300147b140df800a2b12069c00501a5035e0028a6281a3001450d40cb800a2b2a05fc00515a502f600286628167001451a401380262aaa038c0b900de4be2009c0051566004c52180450b7201c45574013808a16e400989251486008c40889db017a1a1405940bd8ade2ab2009c09314862ad400980448173085c3ae83ec802716e400940b78cca045a05ac5e31d11023604688148167168c04640718d0a20444ed8c0d224231643a38deb13a2310441e8c47033204a414f80e280271a14009807d0fe601c2009c1e91022276c8e98c0d2242004a054c753107a095c35740a5902227645e589e11696276c01383c91759009e6068e2d0d0a28048e9867d201a4902009c6850026009c03840a1860e4882046c00513b627644c08d3705820db202cc74d0c82376a029c059007d01160028053011a011408180d7000a034405f89250c7a1a143a380b91a1220ec4f7899b12da31042a9800501a224948f980be811b2a3c0468aaa812f1674233408d80a6024c04589250c7a335460686b91075022e002930280d70a0c9404035806a42ec2174053810a2a3c555806b00a6290a035caab000a01ac1b88347148603a41ac86f50576022c011888d082e20242e584d9077e51fc7678a1b02fa2852045c093156a290c34283f300e101ae5478aab1486204c4ed8bd9181a317c049912101160234035408b9026276c3f887f30115024e0028ab2811b1fbc345868909f21192045cc5917b230343138981224248dc2254013901e27845a589d917964d6450089db181a44844a984bf00e216942d38c750fe6022c33e88c5028a40d403e88b506b2004a045c673082501fe8a58284804f16942d3802680fb0f348648c10804f009c694894b113212441d94071901e27845a589d917964d6450089db181a44846588c5f2012268c17f82c1058e452c33e85eb050a23740cf835700e101be0848f21072d014e0378685101e276c029859b134501be002972915120ccc342843113b60592035c81513b6189c029c80f13b630348908c5913e6123c694904720120b1c8b582ed25f900e601c880e8087204c4ec8cb117960bfc27f4039819e276a019c0a324610016042803318260012019c08500d628ac0298033000a010c270803900fa0fa47058a5900de2aaa03ec0530066001401c84e100f901be5478aad088a29b201cc4e111260f7a019c0850072304c01c803300de224c3b58ee900a62e040218371151e43fc556407d80d601d65158a59156a2ab44308a6c806700e460980390066010a036d011056500ce01c889300a60dc40358aab145629645218a8f102a067c16282c113b627642df8aad18be189c65886892266008c3ad818d077e2ad403688550cd20e2c31c803280a701f402982d306c201d203bcaad156a139c53f407580ea224c1619307275e0fc42a5824080eb0fa444995c51f820f0a029c08500fa014c03788930ed63ba4021806b1456290c1958aad06ae0dca037c89300d62eac99e8b5317e1) (ReplayFast.packedGroup 6 0x1a1460680a913c22d2c0558c990e66278c4708953000202940d9868514024d648e981e906c2000c33e88c9119e0f2445b89671822161c31c8127024602fc00b8a7f0782041200bc001099a4c4450880c30192026404e80170676281c0f380b6817f0fd4a83885f0cca0eba05bc1c523d23a240b8914a815f01ac8fa852d23e502ae40889db18b21a1460680a913b2376c41e91ff0792038c2438d290b760b3a04fca6d156a20444ec8b03012f28ac2d08a5881072aac00085b901060efc1e483a910060afc40889db181a38b44ec8b03179627845a580ef23aa2962041c81113b63034716892d182220f429b8a59122601f608f8e9c80f700041ba83a900f61fec4a8890b0382505203dc00106ea0ea415d88031f0e53b40f281c7282a097c10a407380020b4c1b0807b00e62aaa03dc00105a643547c190792e3901ce0008b69155901ae17380018002021202bc3d51e39013e6588bcb142e0f6c2d186690e7a00cc61981e2808b285c0198a5e8087371402140199076004e31e8a8e8023461c1498814800f2b94150842e800719cc1ff885e8003024c001800700020c040088a43155e296451595d514222044160807b02c659444ed89e113b201f46068b4b16060c9404f809b080e36f449e868f114222f43a6883b0a5e2f12008c00300020c0400986a3000e079c008892514862abc52c8a111022016416089db13c227644ea807d181a317c5a58b03186e230445e88bb11e200640d28585114100660e8893d064a027c2a840119486001c55a800300020c0440989db13c227645a58bcb160632c48278aaf14b2284449e82c101464c848e883251d521b642a640018006001c00c89251486202420b800106fa004c5578a2b1422204402c807b13b627844ec8a6d181a317c5a58cb1000a0b6c1d08c37117634a40088ca70ace1cf40b88ecb0aa20efc9dc911511310046547863d00e5000652180030156079c00c88091486249400180111422204402c89db13b2278c60680011962238461b83a114da22ec59a88eb0132168c39e854502ce031a01ac809166a491c63840199486001c55a8315000600641be81eb0022204c4ed89e113b230344e388fb16962f2c61b9627209e28ac5088c5b0ce24ee43398581195a01f485d8283080a00d200cc0030156079c0038ab5062a00441aa881313b627844ec8c0d138e2d2c5e58c372c4e413c62d800d0ce219cc2668cad050600d436e87f100f900460038aae8007024c00880070032000c5218aaf14b228acaea88110582594403d89d916060c940a5840703910066008801914860114536807b1455011620b880906d6001416d93a505b23a140ef8b19192100660088fdb000e2ad400881eb062a290c8278aaf1456316c4088bd30ce6276c4f089d90ce232b460689c711f62d2c5e58fcd039607dc61b93b90dc2133c2c0807d0069004604980451486249400c83710026001c5578a591022016416089db13c2276403e89d5181a2d2c6588c37117a013c547801109b629fa027c63d210a025a022c09314860064022800701a62ad41b8838103ce413c5578a5917a62044160840107ea276c4f089d900fa30344e38bcb186e013c291816f04d9013e45d8eeb07061f02022c007156a0dc4027804501e62f4c065404f86e2001c51c8a49118e28ea022c007156a413c536839314b100661c080070032215c4928a431012105c26c80af000a0b6c29394e11d0a3ee458c803f0d3a220428a86650e521ccc0278045151e0f8c3b192f901ea26a431e878d1075013e34e856701c100665218093000e2ad418a81e70032015c1c5904f155e203c6eb89db13c2276400686730ce230344e38bcb099a004461b9627151e32b44f980348033001c045400d93b22f2cb1389e11696216c0a78aaf14fe01ac26b4007809e00340038a43003203a40424019801a0dc41a3888d082e008c00282bb0b96116407681350202060400c8fb705c5013e0428007001a0dc420b888d00460014521834706b203a415d85cb077e03b4080801901a228540be8a1280330aec446815d009e35241384007810a290c006835914220064003804994fe2ab4447862c800f00341a3837101d2001c00c804901ce020c057c0570125020e3ac86970dd20aec2058593292a02bc0b58b4d01e207fc3664019956a024c00680e906e204341ce81d9000e04cc041823f0032012437487bb017e0b6c2058a8f01b602dc4fd888f24e9036e1da9475295e043c0eb8228817f04c44fd8a6d155a0fcc5478cb7078a1a348228d3713d248dc46d81172019020e55a809301d2012407486e9062a1eec02b838b151e020c05b897713f6443493a92210f4215d465640838212062202bc137101d01260a081150106015c05f804914f1015e0498057101d020e08a81410dd20aec34b875903120bf43668351094e3ee404181b50ace06048c7823d01fe52542db8118800f0034074835906e2011400380db1421001e55a880f13c22d2c4ed8093000e573c64c901105dd001e40789db0002203c4ec8cb114da001c09ed10b14fd036e37a80da82770f2492141198eb21aca006c00d0109023652e8a83145e099c40a400d801a24940118a43155a02342d1844314b10236042800d1486008c492811901be168c346808c823300345218023000a04ea08bc6450e862102084c4a30932)) (q (ReplayFast.packedGroup 6 0x176c2eb86c7093e075203ac3f510be4fd2033cab514da43b45574043800206fc0d4898e802320544ed89d90022260200bca6901921d3c14a4011960632c42da40078126001c03a8017124a010c40889db13b22f646068011155e29b45088a7f151e312431e859d0e2e333421e8691091500460218075102227845a5809f002e24945578a6d14fe019c52c82c90021019e00082d306c202d47e084a703e9010e000800700ea005c49280431026276c5ec8c0d12fa00645578a6d14222a3c62483290e9a1cdc2ce871723ea47cc4ab88bd077e019c0ce8051237a119a021c09f000e01d400b8925094a20444ed89e113b22d2c5818aaf14da284405a8a59059202ac0218323145502d600082d306c220241278fc1038a352c8ae8331194d027e00b892500ea20444ed8c0d14da31640078aab14b21a1405a400f80022abc0078aaa800f001c049403b8002129404785f321b217742b383311f66050a003c03b013e01d400b8925000e017440889db13c22f646068b4b018e006439980ad2d422a3c34b863d0b3a03ea06ac039152903265398a69048a02ba056c001124a0064399837724360b4c40480ad1901031e03a8007013e017401d8017124a29b405e8a5905922abc0088a7e817b00041bb921b0ace0b4c404815f1005001e00083770076027c03a8017124a215c26680791902026440989db13c2276460689c7196202f41f18a6d155e2a3c5158245189218f46e68d971b26343c33388bb0daa19ac00340bd82ee000201dc075002e249440889db181a00ec44480188077000400b809f1022276c6068925017a00ec053c24f014e320205ec001124a01e41698809049e320474280a700321ccc64c82d91632060c0ef91a70d3e10fa053c001011e0cbcb8e409f800220444ed8c0d06f6005c492809f036e0e241d180190e661b4423f8017124a48ec547409f813e005c49280a700772aac53f868500762962053c0011022276c606837b124a0b4c404841719023a140fe84d91f7200fc0538019193253e434e8faa814f0004169828b121610a424d83bf1bee546204fc021000101d603a809280bf017c00d408d8002027c03c4075811a01d400b8023124a029c40a80b793b602ae2d1827c814f000444680d900460b4c1b08809082e093c29281c50996077c40a8327243627843c286e701a90236000807501b2005c0118925015601e452c808d102a1a344ed80a7016b0b2485e40b180722a3a055c00106ee0364492824f02ba027c33284e5102a077c10489db13b24a8c4848bd91962019c2d191f32ef1029e528803b14cd02964ed8c0d003101d600b8023202232644928075015620446ed89db13b219043218c59181a2c0c41e80a5078e22f405389b118b20e341c7898113aa16ac3038713156e261c51740ab80020aec1ba801700ea22340119011193224944088ddb13b62764320864318b23034581883d077e114c1fa80a5078e22f4053cc59155609f40b98a58814b01ac537807b81520f3a03ac00100460b4c1b0881113b631646068aab26962ab200bc093002e2ad2032c001036e0a62023c001137a10ac3684017808e29b440989d91796589c1fd8a590292000402380d3002e0d8404181f500b61a5c8ae807d03821ca421292a329463e2c2a395930255016e55781791559011e5368017008e204c4ec8bcb1962488493a83fb10b22964032800101b2006c02d40658002204c4ec8bcb24ea488442c89db12fa0b4c1b08fc10ef607d429184a70662017c082863918220e4430a855d032d017e00082d306c23f040fa84a70ef6027c5ed858f05f5011e000804700c620444ec8bcb002e03645368d170f0a1e5402f808d0d2e1d641ca87290e5653b40e08803037e06cc212823100f5017e000804700c6005c06c86e700f201d434b87590d9a017c5ed81b1037e0192023c00106c2005c06c809d0036007c07380470cbe01243ac80250c36029401483e728b201440e38bba814b000403e81f4804b0004012800103ea1dec1b082d300fa07043948425254652542a382a90ff23a12023c001002e027406c801b0216012200dc6e7013e039400d82eb0002027c00d86e706c22e140fa95e1043a1a6424c84fb278a011c365409f80020d8437382d302be0d7a04ec00106c20b4c0d98fc10ef607d425382170bb604144338bda80cb000434b87590162062460486cd093204fc03281b117760894b82408380020d84169802907ce4dbc95b828c80fb00b434b915d0382516203dd6af11ca12a2032c0010ef62e1401780bd037202c4ab286d30ffe43741de40478fb6054a021c00106ea06dc023809122ba0e7a00bc093155601ac00b804314f2299434282c9102235ec4ed89d913f22a6c62c8c0d125a26045818a37015216642d385a30b4a02d40e88d59114223b4481942f171a4bdc620873319321d44566807b1a520efc41f811f044d010e02180170d0a20444ed89e113b231645ec8c0d125a2d2c5e580a926b2280403280030cfa0f246e6883f00fa2952032ca512bba29a405385488087005c021881313b22f2c03240438002005c04f837514da204c4ec8bcb1a2e06cc031879501062ab200bcaab002e2ad2007c7471882003c41e401794da005c40889db17b2303462c8685015227845a589d917964d6454783f30085005e40889db18b202948e989d91796) (q (ReplayFast.packedGroup 6 0xb541e98007061a06ec61a955305ca00b418581bf156a034c14694ad02d653d4407803f08a627648af80cc8017000400197bb01761eec0588001000e000c1e982d505ca02341bb9553061a06ec016830b030a06fc4018063000206ec0df837705aa0f4c18682e52aa600b41858185186a12740fd847d023a002c264400f80020ddc1e9840b08a60c7c08e40078126000400197bb151e001c05d800f124a000c1c5880f00ca03544ed874d0e9e005e5ec8c0d015d003e04580078126000400182732f7602ec003800100d6000c00b800f0f765eec1e980bb071601e440789db18b23034012916300de013408990110032463200bc0930002000c00b97bb004202ec003c007101d003e0498001000609ccbdd80bb001e2054003c9db181a31643dd80030716006c0128006803701ac0898d47155629fc0948aad0d0e02a46ae83ce801f0004001800f06ee0f4c16a807908160f7400d80571d963c840de83ad061a25448f49762803701ac40889db18b23034001838b1932044c80889eb00332aac623812900f5003e00080032f7602ec0108017001e024a00bc00105760f4c6038411111a2c52007ca8f03ce1eec0078039000d003e035881313b6303462c8d471932044c55586470c8a07bc1b740078002000c1e9806f15ea279c55a83f5037e423433280708007001c00780ab0126001c00780c70032005c00780030036007c40789db00ba3034056401f802e00a425180010006006c00b8029124a0064009824f038a057c05d8007068e0354032880f1a461ccc4f083bf0da210945a582bd0fa2352a00dc001001e000c49280190026093c1698007068e0574272820903b500660008017001e000c0038347011e4a8c06380010ace00ec0478c81049e057c01480bd1f72129c04f853d08fa077c01e84c8802f024c00b80670006005c00780070046013400180651249005e0078003004e029c000400f8002000c4928007068e003c00d80170092007c2ce863d008e06dc4078ccd13b611fc6068d0f1e0a20ea00bc093000200640108003001e006c02d8007068e06dc1d180bb124a035440789db13c22f646068b4b002e01cc23f86d10e66040c41d915d0c7a021a039c80f13b232c44f08b4b13b6168c039923914aa0b244ea84da80e748ec53d4067800624944448065814a203a00dc001001e011c1c4801a808f003c003801900b6012448a96d50d0a1d1c0038049000624941a385a3008e0afc804405b800200640078003124a0084049880f13b232c455589db14fe31644f08b4b11121a145578a59086a136a023c001231a4d246bf40198006008c0078925016e203a007c0010006001c1a382d31902006402393d7001d011e000800300321e6c003834705a63f04485800f069a0314023400f8126000c00c80010f36203c4ed8c59181a003a00cc06b0006001c18a81e7124a02ec1ae892900b6019440789db181a29b404980d500260064624883f0e9a0f2445d406580020e2440789db18b23034007809280b7000416981fd10123a1413a803e801b289c1ad8a0c8007001c00680ab001a009c00180928053000416981f50052585a001c00100e6057c0018ab501a6020c0fa8aaf101e0194536805b22ba43b41c340658a9e000c55a8065101e276c4ec8c0d1796589c53683ff04ca2a3a032c007001a02ac049800100060034003834700ca01cc40789d91796276c60680d3156a0174b138a6d07f629640af8429010627044de40658002023c03c803b0be623bc07e890902d22e141f2934704ee0d0419e8217156a02641fa886a801b001c03f80b5000201fc00180d3156a079c0038347062a019403992b701062e140628047101e186c00680f72136019c03e404780020a9416e8867094e03ac023406580020b4c03f8003156a001c1a38073256e0d3437781b702720efc5c28c971ea6128c503806507ea1ccc38889fb181a20f4083407f80062ad414380010006008455a81e7062a203c827800c80e7000c045404981ae0d4c0684025819e2a3a001c0030125007e52a83531419000e001801f0049009e0638006804b001c5cc880f13b22c0c04b8a6c803f000400187bb03ce036400d8ab5000201e440789d9179627845a5895301762aac52c89e514fe02249ac8e930ac6118a00dc0b5000d000e001801b003e017c55a880f13b232c409e401f901e276c4f089d916962f2c6068aab14da04ec013401b956a000418a800301b2079c5558a6d0d0a203c2d18669201227844ec908d196e2d8c1688b4b07fe0ff403f4003956a000c00380ab000601cc04e801b01ce007c0038347089a009402440738006001c0558003101e276c4ec8cb1179627845a58c0d00e60fcc5478aab14da0bfc6e68e2d01dd01ce0008c0d000e06cc039842912121fdc1df8b85245a20f439983a50099000e0008007068e03645558ab514da203c4ed89e113b230345a58bcb1c5a000c0778dcd151e02fc00082d305ba242c10b80c9018a041420a832081930004169890b042e0b7415d84a10bb6036c184821503b2032483c40db80020b74169890b042e12842ed83ab019307ec15440bf8002008416982dd0852242448583bf07ca06a410b883d020a1ccc64c86050936516405f8fb90fee300a063c8d3145502d652c8353142102ae515835b1421009e0138ab4808b0114566409f8002) (ReplayFast.packedGroup 6 0x214003800f019600140018009000201f4023800d003e02cc40a80d713c22d2cb2f80df0d2e26a400a804a800f0004002800d1022278c47089db181a2f640048925001e002c02c8003003e001c1c5806500261d3c608804d015e04840928a0d14aa3b540614005800e0004001804700121044044800f063e004400281ac8023104403e8021004a1a5c765809f002202ac58c886502a22d92008c697004a0084765809f22ba2bb4039400f80060024208808900fa00840008007004a008c446800f012a021c014805d1d2219d406e400f8012223401180030822022403e8001000e3afc010802508ae450415c8ed901ba00a40168fb480130024049400d800e000c023801f1f790026004800100060d1c0038021008e00fc7de840b22c6047400b924729b60372005c0191529002640889e11696000400180090016003402396a0801b002c004881113b232c44f08b4b0002001c0018025001a28745328acd00c6329c0518599003600442f592530e7a1fc416582cd0982452c574878f0db900360018001001600940318ca70036002440889d91962001c022805913b630345ec838b008e003c00691f525da096c057401b837e01ac023811a801b20444ec8bcb152a2954777856d17a64c8420188c9144e29540038a0d1022276458189e116964f948d7893d0dc21a3c450809b0f5d002e00585b9003d002e55a8009001a002c40889d91796000400191ab2136199493a81b3004201240288083011a458c00d8055042e07ec096400d8002000c0238016801700bc54a4009902227646588b030002000c023800d0b72002c004801f003a28dc5638a6507c6073426a8080803b20440008003008e003400580090b72007c4ec8bcb13c22d2c4ed8003071600740138d790d1a358c8228a0105e9009e4ec8cb1160628bc0e691f903922164030401f80060084003836700a1002e006800300421eec000801900de002c8b18062803320444ed8c0d17b2000c1c5863d0b3a47d401c8ddb032a1c5c29a804c801b00040018047102227646588019001a007c01b80030002011c00c800d003e017c03b401f8366027403180ad013201fc00f85da80332a3c000800f8006011c0078017800600c40108007010600ec20591630412491c19d400f80c6003a004c9d9179627845a5800700060e2c50e80531429000604980170002001c40789db181a009c0018009124a00941c5802100fa104400c8ecb00ae3ef404887b10a4622246ed883d006a190c12b8068804f00240118017993200040038003001200147de881113b6303441e89e111f624946ed86430c820e2c00b8069145a296c0e6938a801b001c001838b001a010454d400980060024000800700323ef440a89e1169601b400bc81513b6316460690111932000c1c58ddb231a02a4623812900d1002604580270012001c001838b101e005c4f089d9141a2a6c5488eed16962f2c6588b6b26b200cc0504009800600240df806f000e0004010807122c600ac3328fbd07ea204484689d914b228dc50e8b03039a0182013c0070002000c00c8fbd1022276465880030032018c0138037800e03e41534027800600947c18021000e06cc037800900e2025c12140198042047491680828003000401b8003000e0094010801900fa0254013403780022a3c01e90111932000c1c5880f231a276c62c8c0d1362044c3238645006d00f60008a8f101e27645e58cb1002e00f40454017901e276c606863d002e20ea01ec003000e0064010804300de01c48b1802b0cca01d201bc0690152093455f8ab7113e4c32018c40d0472022200bc59d0c7a000c1c5880f1a4633344ed825b0a6a005a000c0030062064c0008035901e276c62c8b8d1555000664c80370e8e203c4ec8cb1009e24942d18003000e00940108019011e01ec03e8411007a00d40448001014e0294355812f0441013e3dd808a806f326401b8023155d00f603c8090806f001c001838b00b600dc858880f009e276201bcc990006019c3998007004a008400c808f00f600c40488001014e029401b849b0a1e102423e806316f2458c75f803c80b73264399800300b606cc01280210032023c03d80790122029c10b80a5070e4ab415a849b1f4d016e0d98003004a02e403d402f953605e4549401f842e084402d801f005d02b601281b3100500061d3800081570e6400040a787520002052c3ab0001027e0608000806f00dc000409984de000204bc971000102462c68000811f0444000408d83ea0002044c4f1000101460288000810f050c000403180620002041cb87000101fe433800080fb301c000407b9216000203ccb57000101ce23c800080d74e34000406980d60f3a033c20d0001017696f800080b75b7c000404d80d6523a024c3dd0001011e5bf8000807f328c000403d9942000201dc361000100b6048800080572bd4000402986220002013c30d0001009616a800080430f4c000401f8372000200dc1b1000100661ba8000801f000416a869702364e34060400b800200240df8e2680130004037823b13ce1a7c95c875d0749001e000800305aa0f4c1bb80072aa606ec172830d005630d4005892504e6301c208800909e205ac18f84508017024c000800b0032000c1e982d5000e0b94bdd8377156a034c009800f00d1006600083770006))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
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
  intro h32 h43 h44 h48 h51 h52 h58 h59 h61 h64 h96 h107 h112 h115 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2944 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z981,Z3885,Z981,Z981⟩,Z1552,Z2276⟩,⟨⟨Z450,(R Z3263 u125 125),Z450,Z450⟩,⟨(R u7 Z1126 7),Z4106,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1695,(R (R Z2433 u107 107) u112 112)⟩,⟨⟨Z609,Z3519,Z609,Z609⟩,Z1301,(R Z1874 u5 5),(R Z2698 u115 115)⟩,⟨⟨(R u65 Z824 65),Z3733,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1418 96),Z2017,Z2804⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3087,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1006,Z4033,Z1006,Z1006⟩,Z1573,Z2307⟩,⟨⟨(R u43 Z481 43),Z3321,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨Z1170,Z4135,Z1170,Z1170⟩,Z1730,(R Z2537 u115 115)⟩,⟨⟨(R u6 Z647 6),Z3575,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1344 u59 59),(R Z1903 u69 69),Z2738⟩,⟨⟨Z863,Z3783,Z863,Z863⟩,Z1455,(R u57 Z2074 57),(R u51 Z2824 51)⟩⟩,⟨⟨⟨Z368,(R (R Z3183 u58 58) u61 61),Z368,Z368⟩,⟨(R Z1054 u69 69),Z4054,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u96 Z1625 96),Z2337⟩,⟨⟨(R Z549 u44 44),Z3378,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1220 57),Z4158,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u51 (R u43 Z1760 43) 51),Z2577⟩,⟨⟨Z686,Z3613,Z686,Z686⟩,Z1372,(R u70 Z1944 70),Z2760⟩,⟨⟨(R Z896 u66 66),Z3826,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1486,Z2135,(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z3236 u59 59) u64 64),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1091 70),Z4074,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),(R Z2379 u112 112)⟩,⟨⟨Z568,Z3437,Z568,Z568⟩,(R u121 Z1260 121),Z1831,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z730 71),Z3684,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1402 96),(R u7 Z1977 7),Z2784⟩,⟨⟨(R (R Z948 u67 67) u115 115),Z3862,(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,Z1516,(R u43 Z2183 43),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3038 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4018,Z986,Z986⟩,(R Z1559 u32 32),Z2283⟩,⟨⟨Z457,Z3295,Z457,Z457⟩,⟨(R u71 Z1139 71),Z4111,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1704,(R u57 Z2496 57)⟩,⟨⟨Z616,Z3545,Z616,Z616⟩,Z1312,Z1880,Z2707⟩,⟨⟨(R u65 Z832 65),Z3746,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1425,Z2038,Z2808⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3097,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1031,Z4039,Z1031,Z1031⟩,Z1579,Z2315⟩,⟨⟨(R Z495 u3 3),Z3331,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨Z1190,Z4139,Z1190,Z1190⟩,(R Z1741 u66 66),Z2551⟩,⟨⟨(R u6 Z653 6),Z3582,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1348 u59 59),(R u6 Z1914 6),(R Z2747 u125 125)⟩,⟨⟨Z873,Z3789,Z873,Z873⟩,Z1460,(R u57 Z2081 57),Z2840⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3200,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1060 6),Z4059,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u96 Z1629 96),(R Z2351 u48 48)⟩,⟨⟨(R Z553 u44 44),Z3385,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u57 Z1229 57),Z4162,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R (R (R Z1797 u67 67) u107 107) u115 115),Z2586⟩,⟨⟨(R u7 Z701 7),Z3635,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1377,(R u70 Z1950 70),Z2765⟩,⟨⟨(R u51 Z902 51),Z3830,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1491,(R (R Z2143 u44 44) u58 58),Z2889⟩⟩,⟨⟨⟨Z424,Z3244,Z424,Z424⟩,⟨(R u70 Z1099 70),Z4079,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1656 1),(R u43 Z2394 43)⟩,⟨⟨Z574,Z3446,Z574,Z574⟩,Z1274,Z1839,Z2686⟩,⟨⟨(R u96 Z768 96),Z3707,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1406 96),(R u71 Z1991 71),Z2788⟩,⟨⟨Z952,Z3873,Z952,Z952⟩,(R u96 Z1520 96),(R (R (R u43 Z2193 43) u44 44) u59 59),Z2909⟩⟩⟩,⟨⟨⟨⟨Z161,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z161,Z161⟩,⟨Z996,(R (R Z4024 u48 48) u112 112),Z996,Z996⟩,(R u96 Z1564 96),(R Z2297 u61 61)⟩,⟨⟨Z466,(R u96 Z3303 96),Z466,Z466⟩,⟨(R u71 Z1148 71),Z4116,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1715 u2 2),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z625,Z3563,Z625,Z625⟩,(R Z1320 u122 122),Z1886,(R Z2724 u61 61)⟩,⟨⟨Z840,Z3756,Z840,Z840⟩,Z1431,(R (R Z2059 u72 72) u112 112),Z2814⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3101 u122 122),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1037,Z4044,Z1037,Z1037⟩,(R u96 Z1616 96),(R Z2325 u125 125)⟩,⟨⟨Z512,Z3339,Z512,Z512⟩,⟨Z1196,(R (R Z4144 u48 48) u112 112),Z1196,Z1196⟩,(R Z1745 u66 66),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u70 Z668 70),Z3596,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1358,(R u6 Z1921 6),(R Z2752 u125 125)⟩,⟨⟨Z880,Z3803,Z880,Z880⟩,Z1468,(R u121 Z2100 121),(R Z2853 u115 115)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R (R Z3207 u122 122) u125 125),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1069 6),Z4063,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u96 Z1634 96),Z2362⟩,⟨⟨Z559,Z3412,Z559,Z559⟩,⟨(R u57 Z1235 57),Z4166,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1812,(R Z2592 u122 122)⟩,⟨⟨(R u71 Z714 71),Z3654,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1384,(R u7 Z1962 7),Z2770⟩,⟨⟨(R u51 Z913 51),Z3839,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1505 u32 32),Z2158,Z2895⟩⟩,⟨⟨⟨Z433,Z3254,Z433,Z433⟩,⟨Z1105,Z4085,Z1105,Z1105⟩,(R u65 Z1675 65),(R u43 Z2399 43)⟩,⟨⟨Z578,Z3495,Z578,Z578⟩,Z1283,Z1846,Z2690⟩,⟨⟨Z792,Z3713,Z792,Z792⟩,Z1410,(R u71 Z1999 71),Z2793⟩,⟨⟨Z963,Z3877,Z963,Z963⟩,Z1526,Z2263,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨Z187,Z3083,Z187,Z187⟩,⟨Z1001,Z4029,Z1001,Z1001⟩,(R u96 Z1569 96),(R Z2302 u61 61)⟩,⟨⟨Z474,Z3317,Z474,Z474⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1722,(R u121 Z2522 121)⟩,⟨⟨Z633,Z3569,Z633,Z633⟩,Z1333,Z1895,Z2730⟩,⟨⟨Z854,Z3776,Z854,Z854⟩,(R Z1451 u61 61),Z2064,(R u51 Z2819 51)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3178,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1045,Z4048,Z1045,Z1045⟩,(R u96 Z1621 96),Z2329⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3372,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u96 Z1204 96),Z4149,(R u96 Z1204 96),(R u96 Z1204 96)⟩,(R u51 Z1749 51),Z2570⟩,⟨⟨(R u70 Z676 70),Z3602,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1368,(R u70 Z1935 70),Z2756⟩,⟨⟨Z889,Z3813,Z889,Z889⟩,(R Z1478 u125 125),Z2117,(R Z2858 u115 115)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3231,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1076 6),(R (R Z4069 u48 48) u112 112),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u96 Z1638 96),Z2374⟩,⟨⟨Z564,Z3424,Z564,Z564⟩,(R u121 Z1252 121),(R (R Z1825 u44 44) u52 52),(R u51 Z2610 51)⟩,⟨⟨(R u71 Z723 71),Z3663,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1391,(R u7 Z1971 7),Z2780⟩,⟨⟨Z926,Z3858,Z926,Z926⟩,(R u96 Z1511 96),(R Z2167 u122 122),Z2900⟩⟩,⟨⟨⟨(R Z442 u2 2),(R Z3258 u125 125),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨Z599,Z3510,Z599,Z599⟩,(R Z1294 u58 58),Z1850,(R Z2694 u115 115)⟩,⟨⟨(R u1 Z804 1),Z3719,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1414 96),(R u71 Z2004 71),Z2800⟩,⟨⟨(R Z977 u52 52),Z3881,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1546,(R (R Z2270 u107 107) u112 112),(R u121 Z2937 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z4015,Z982,Z982⟩,Z1553,Z2278⟩,⟨⟨Z451,Z3291,Z451,Z451⟩,⟨(R u7 Z1127 7),Z4108,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1696,Z2488⟩,⟨⟨Z610,Z3521,Z610,Z610⟩,Z1303,(R Z1875 u5 5),Z2700⟩,⟨⟨(R u65 Z826 65),Z3735,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1419 96),Z2023,Z2805⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3088,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,Z4034,Z1019,Z1019⟩,Z1575,Z2309⟩,⟨⟨(R u43 Z484 43),Z3323,(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1176,Z4136,Z1176,Z1176⟩,Z1731,Z2541⟩,⟨⟨(R u6 Z648 6),Z3577,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1345 u59 59),Z1905,Z2739⟩,⟨⟨(R Z866 u2 2),Z3784,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1456,(R u57 (R u43 Z2076 43) 57),Z2834⟩⟩,⟨⟨⟨(R u1 Z370 1),(R (R Z3184 u58 58) u64 64),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1055 u69 69),(R (R Z4055 u48 48) u112 112),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u96 Z1626 96),Z2339⟩,⟨⟨(R Z550 u44 44),Z3380,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1223 57),Z4159,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u51 (R u43 Z1763 43) 51),Z2579⟩,⟨⟨(R u7 Z688 7),Z3620,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1373,(R u70 Z1946 70),Z2761⟩,⟨⟨(R Z897 u66 66),Z3827,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1487,(R (R Z2138 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z412 65),(R (R Z3237 u59 59) u61 61),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1093 70),Z4075,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1649 1),(R Z2381 u112 112)⟩,⟨⟨Z569,Z3441,Z569,Z569⟩,(R u121 Z1261 121),Z1833,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u71 Z732 71),Z3689,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1403,(R u7 Z1978 7),Z2785⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z3863,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,Z1517,(R u43 Z2185 43),Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3050 u107 107) u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z990,Z4020,Z990,Z990⟩,(R u96 Z1561 96),Z2285⟩,⟨⟨Z459,(R u96 Z3297 96),Z459,Z459⟩,⟨(R u71 Z1142 71),Z4112,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1705,(R u57 Z2497 57)⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,(R Z1317 u122 122),Z1881,Z2713⟩,⟨⟨(R u65 Z834 65),Z3749,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1428,Z2040,(R u51 Z2811 51)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3098,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1032,(R (R Z4040 u48 48) u112 112),Z1032,Z1032⟩,Z1586,Z2317⟩,⟨⟨Z501,Z3333,Z501,Z501⟩,⟨(R u96 Z1191 96),(R (R Z4140 u48 48) u112 112),(R u96 Z1191 96),(R u96 Z1191 96)⟩,(R Z1742 u66 66),Z2560⟩,⟨⟨(R u70 Z661 70),Z3589,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1354,(R u6 Z1915 6),(R Z2748 u125 125)⟩,⟨⟨Z875,Z3791,Z875,Z875⟩,Z1462,(R u57 Z2083 57),Z2841⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3204,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1063 6),Z4060,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u96 Z1631 96),(R Z2353 u48 48)⟩,⟨⟨Z554,Z3386,Z554,Z554⟩,⟨(R u57 Z1231 57),Z4163,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R (R (R Z1798 u67 67) u107 107) u115 115),(R Z2588 u122 122)⟩,⟨⟨(R u7 Z703 7),Z3641,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1378,(R u70 Z1951 70),Z2766⟩,⟨⟨(R u51 Z905 51),Z3833,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1499,Z2150,Z2890⟩⟩,⟨⟨⟨Z425,Z3245,Z425,Z425⟩,⟨(R u70 Z1100 70),Z4081,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,(R u43 Z2395 43)⟩,⟨⟨Z575,Z3470,Z575,Z575⟩,Z1275,Z1840,Z2687⟩,⟨⟨(R u96 Z771 96),Z3708,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1407 96),(R u71 Z1993 71),Z2790⟩,⟨⟨Z953,Z3874,Z953,Z953⟩,(R u96 Z1522 96),(R (R (R u43 Z2194 43) u44 44) u59 59),Z2910⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z998,Z4025,Z998,Z998⟩,(R u96 Z1565 96),(R Z2299 u61 61)⟩,⟨⟨(R Z468 u66 66),(R u96 Z3305 96),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1150 71),Z4118,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1716 u2 2),(R u57 Z2505 57)⟩,⟨⟨(R Z627 u69 69),Z3564,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1321 u122 122),Z1889,(R Z2725 u61 61)⟩,⟨⟨Z845,Z3757,Z845,Z845⟩,Z1433,(R (R Z2061 u72 72) u112 112),Z2815⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z3102 u122 122),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1039,Z4045,Z1039,Z1039⟩,(R u96 Z1617 96),(R Z2326 u125 125)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3341,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u96 Z1198 96),(R (R Z4145 u48 48) u112 112),(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1746,(R Z2566 u58 58)⟩,⟨⟨(R u70 Z670 70),Z3598,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1365,(R u6 Z1923 6),Z2753⟩,⟨⟨Z882,Z3805,Z882,Z882⟩,Z1471,(R u121 Z2107 121),(R Z2854 u115 115)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3209 u122 122) u125 125),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4065,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u96 Z1635 96),Z2363⟩,⟨⟨Z560,Z3413,Z560,Z560⟩,⟨(R u121 Z1246 121),Z4167,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R (R Z1820 u44 44) u52 52),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z717 71),Z3656,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1385,(R u7 Z1965 7),Z2771⟩,⟨⟨(R u51 Z916 51),Z3840,(R u51 Z916 51),(R u51 Z916 51)⟩,(R u96 Z1508 96),Z2161,Z2896⟩⟩,⟨⟨⟨Z434,Z3255,Z434,Z434⟩,⟨Z1110,Z4086,Z1110,Z1110⟩,(R u65 Z1676 65),(R u43 Z2401 43)⟩,⟨⟨Z579,Z3501,Z579,Z579⟩,(R Z1291 u58 58),Z1847,Z2691⟩,⟨⟨(R u1 Z795 1),Z3715,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1411,(R u71 Z2000 71),Z2794⟩,⟨⟨(R Z973 u52 52),Z3878,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1532,Z2264,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3084,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1002,Z4030,Z1002,Z1002⟩,(R u96 Z1570 96),Z2303⟩,⟨⟨Z477,Z3318,Z477,Z477⟩,⟨(R u71 Z1156 71),Z4122,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,(R u121 Z2523 121)⟩,⟨⟨(R u6 Z638 6),Z3570,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1334,(R Z1900 u69 69),Z2732⟩,⟨⟨Z856,Z3778,Z856,Z856⟩,(R Z1452 u61 61),(R u57 (R u43 Z2067 43) 57),Z2820⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1048,Z4049,Z1048,Z1048⟩,(R u96 Z1622 96),Z2334⟩,⟨⟨Z527,Z3373,Z527,Z527⟩,⟨(R u96 Z1207 96),Z4150,(R u96 Z1207 96),(R u96 Z1207 96)⟩,(R u43 Z1751 43),Z2571⟩,⟨⟨(R u70 Z677 70),Z3606,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1369,(R u70 Z1938 70),Z2757⟩,⟨⟨(R Z892 u66 66),Z3816,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1479 u125 125),Z2122,Z2859⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1077 6),Z4070,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u96 Z1639 96),(R Z2376 u112 112)⟩,⟨⟨Z565,Z3425,Z565,Z565⟩,(R u121 Z1255 121),Z1827,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z726 71),Z3665,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1395,(R u7 Z1973 7),Z2781⟩,⟨⟨Z929,Z3859,Z929,Z929⟩,Z1512,(R Z2168 u122 122),Z2901⟩⟩,⟨⟨⟨(R Z443 u2 2),(R Z3259 u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1120 7),Z4102,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1685 65),(R (R Z2429 u107 107) u112 112)⟩,⟨⟨(R Z601 u5 5),Z3512,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1295 u58 58),Z1851,(R Z2695 u115 115)⟩,⟨⟨(R u1 Z806 1),Z3721,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1415,Z2005,Z2801⟩,⟨⟨Z978,Z3882,Z978,Z978⟩,Z1547,(R (R Z2271 u107 107) u112 112),(R u121 Z2938 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u121 Z3026 121),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z984,Z4016,Z984,Z984⟩,(R Z1555 u32 32),Z2280⟩,⟨⟨Z453,Z3292,Z453,Z453⟩,⟨(R u7 Z1129 7),Z4109,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1698,(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,Z1306,(R Z1876 u5 5),Z2704⟩,⟨⟨(R u65 Z828 65),Z3737,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1420 96),(R (R Z2033 u8 8) u48 48),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3095,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1025 u5 5),Z4036,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1576,Z2311⟩,⟨⟨(R u43 Z490 43),Z3325,(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R (R Z1184 u8 8) u32 32),Z4137,(R (R Z1184 u8 8) u32 32),(R (R Z1184 u8 8) u32 32)⟩,Z1733,Z2547⟩,⟨⟨(R u6 Z650 6),Z3578,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1346 u59 59),(R u6 Z1909 6),Z2742⟩,⟨⟨(R Z868 u2 2),Z3786,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1457,(R u57 (R u43 Z2078 43) 57),Z2835⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3198,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1056 u69 69),Z4056,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u96 Z1627 96),Z2346⟩,⟨⟨(R Z551 u44 44),Z3382,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u57 Z1225 57),Z4160,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1773,Z2580⟩,⟨⟨(R u7 Z697 7),Z3629,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1374,(R u70 Z1947 70),Z2762⟩,⟨⟨Z898,Z3828,Z898,Z898⟩,Z1488,(R (R Z2140 u44 44) u58 58),Z2886⟩⟩,⟨⟨⟨Z417,Z3242,Z417,Z417⟩,⟨(R u70 Z1095 70),Z4076,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1650 1),Z2382⟩,⟨⟨Z571,Z3443,Z571,Z571⟩,Z1263,Z1836,Z2684⟩,⟨⟨Z735,Z3694,Z735,Z735⟩,Z1404,Z1979,Z2786⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z3866,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R u96 Z1518 96),(R u43 Z2188 43),Z2907⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3052,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z992,Z4021,Z992,Z992⟩,(R u96 Z1562 96),Z2287⟩,⟨⟨Z460,(R u96 Z3299 96),Z460,Z460⟩,⟨(R u71 Z1144 71),Z4114,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1707,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,(R Z1318 u122 122),Z1883,(R Z2721 u61 61)⟩,⟨⟨(R u65 Z835 65),Z3750,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1429,Z2043,(R u51 Z2812 51)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3099 u122 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1034,Z4041,Z1034,Z1034⟩,(R u96 Z1614 96),Z2320⟩,⟨⟨Z503,Z3335,Z503,Z503⟩,⟨Z1193,(R (R Z4142 u48 48) u112 112),Z1193,Z1193⟩,(R Z1743 u66 66),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u70 Z664 70),Z3591,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1355,(R u6 Z1918 6),(R Z2750 u125 125)⟩,⟨⟨Z876,Z3792,Z876,Z876⟩,Z1465,(R u121 Z2096 121),Z2846⟩⟩,⟨⟨⟨(R u1 Z382 1),(R (R Z3205 u122 122) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1065 6),Z4061,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u96 Z1632 96),Z2360⟩,⟨⟨Z556,Z3388,Z556,Z556⟩,⟨(R u57 Z1232 57),Z4164,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1799,(R Z2589 u122 122)⟩,⟨⟨(R u7 Z704 7),Z3652,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1379,Z1952,Z2767⟩,⟨⟨(R u51 Z907 51),Z3835,(R u51 Z907 51),(R u51 Z907 51)⟩,Z1500,Z2154,Z2891⟩⟩,⟨⟨⟨Z427,Z3246,Z427,Z427⟩,⟨(R u70 Z1102 70),(R (R Z4082 u48 48) u112 112),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,Z1277,Z1841,Z2688⟩,⟨⟨(R u96 Z777 96),Z3710,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1408 96),(R u71 Z1994 71),Z2791⟩,⟨⟨Z956,Z3875,Z956,Z956⟩,(R u96 Z1523 96),(R (R (R u43 Z2195 43) u44 44) u59 59),Z2911⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z999,Z4027,Z999,Z999⟩,(R u96 Z1566 96),(R Z2300 u61 61)⟩,⟨⟨(R Z469 u66 66),(R u96 Z3308 96),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1152 71),Z4119,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1720,(R u57 Z2506 57)⟩,⟨⟨(R Z628 u69 69),Z3566,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1322,Z1890,(R Z2726 u61 61)⟩,⟨⟨Z847,Z3763,Z847,Z847⟩,Z1439,(R (R Z2062 u72 72) u112 112),(R u51 Z2817 51)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3104 u122 122),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1041,Z4046,Z1041,Z1041⟩,(R u96 Z1618 96),(R Z2327 u125 125)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z3351,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u96 Z1200 96),(R (R Z4146 u48 48) u112 112),(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1747,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u70 Z673 70),Z3599,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1366,(R u6 Z1924 6),Z2754⟩,⟨⟨Z884,Z3806,Z884,Z884⟩,(R Z1476 u125 125),(R u121 Z2109 121),(R Z2855 u115 115)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z3210 u122 122),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4066,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u96 Z1636 96),Z2365⟩,⟨⟨Z562,Z3415,Z562,Z562⟩,(R u121 Z1249 121),(R (R Z1823 u44 44) u52 52),(R u51 Z2606 51)⟩,⟨⟨(R u71 Z720 71),Z3658,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1389,(R u7 Z1967 7),Z2776⟩,⟨⟨(R Z919 u3 3),Z3841,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u96 Z1509 96),(R Z2164 u122 122),Z2897⟩⟩,⟨⟨⟨Z437,Z3256,Z437,Z437⟩,⟨(R u7 Z1113 7),Z4087,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1679 65),(R Z2406 u48 48)⟩,⟨⟨Z580,Z3505,Z580,Z580⟩,(R Z1292 u58 58),Z1848,Z2692⟩,⟨⟨(R u1 Z798 1),Z3716,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1412 96),(R u71 Z2002 71),Z2796⟩,⟨⟨(R Z975 u52 52),Z3879,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1534,Z2265,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3085,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1003,Z4031,Z1003,Z1003⟩,Z1571,Z2304⟩,⟨⟨(R u43 Z478 43),Z3319,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨Z1158,(R (R Z4132 u48 48) u112 112),Z1158,Z1158⟩,Z1725,(R u121 Z2531 121)⟩,⟨⟨(R u6 Z641 6),Z3572,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1336,(R Z1901 u69 69),Z2733⟩,⟨⟨Z858,Z3780,Z858,Z858⟩,(R Z1453 u61 61),(R u57 Z2070 57),Z2821⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1051 u69 69),Z4051,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u96 Z1623 96),Z2335⟩,⟨⟨Z529,Z3375,Z529,Z529⟩,⟨(R Z1212 u72 72),Z4151,(R Z1212 u72 72),(R Z1212 u72 72)⟩,(R u51 Z1752 51),Z2573⟩,⟨⟨(R u70 Z679 70),Z3610,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1370,(R u70 Z1940 70),Z2758⟩,⟨⟨(R Z894 u66 66),Z3817,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1480 u125 125),Z2124,(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1086 70),Z4072,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,(R Z2377 u112 112)⟩,⟨⟨Z566,Z3427,Z566,Z566⟩,(R u121 Z1257 121),Z1828,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z727 71),Z3668,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1396 u32 32),(R u7 Z1974 7),Z2782⟩,⟨⟨Z935,Z3860,Z935,Z935⟩,Z1513,(R Z2169 u122 122),Z2902⟩⟩,⟨⟨⟨(R Z446 u2 2),(R Z3260 u125 125),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u7 Z1122 7),Z4104,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1687,(R (R Z2430 u107 107) u112 112)⟩,⟨⟨(R Z602 u5 5),Z3515,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1298,Z1852,(R Z2696 u115 115)⟩,⟨⟨(R u1 Z811 1),Z3722,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1416,Z2011,Z2802⟩,⟨⟨Z979,Z3883,Z979,Z979⟩,Z1549,(R (R Z2272 u107 107) u112 112),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3029 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z4017,Z985,Z985⟩,(R Z1558 u32 32),Z2281⟩,⟨⟨Z454,(R u96 Z3294 96),Z454,Z454⟩,⟨(R u7 Z1130 7),Z4110,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1701,(R u57 Z2493 57)⟩,⟨⟨Z613,Z3525,Z613,Z613⟩,Z1307,Z1879,Z2706⟩,⟨⟨(R u65 Z830 65),Z3739,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1421,(R (R Z2035 u8 8) u48 48),(R u51 Z2807 51)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3096,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R Z1027 u5 5),Z4037,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1578,Z2313⟩,⟨⟨(R u43 Z493 43),Z3328,(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R (R Z1187 u8 8) u32 32),Z4138,(R (R Z1187 u8 8) u32 32),(R (R Z1187 u8 8) u32 32)⟩,Z1736,Z2548⟩,⟨⟨(R u6 Z651 6),Z3579,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1347 u59 59),(R u6 Z1912 6),Z2745⟩,⟨⟨Z872,Z3787,Z872,Z872⟩,Z1459,(R u57 (R u43 Z2080 43) 57),Z2836⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3199,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1057,Z4058,Z1057,Z1057⟩,(R u96 Z1628 96),Z2348⟩,⟨⟨(R Z552 u44 44),Z3384,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u57 Z1226 57),Z4161,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R (R (R Z1796 u67 67) u107 107) u115 115),Z2583⟩,⟨⟨(R u7 Z700 7),Z3632,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1375,(R u70 Z1949 70),Z2764⟩,⟨⟨Z900,Z3829,Z900,Z900⟩,Z1490,(R (R Z2141 u44 44) u58 58),Z2887⟩⟩,⟨⟨⟨Z421,Z3243,Z421,Z421⟩,⟨(R u70 Z1097 70),Z4078,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1653 1),(R u43 Z2393 43)⟩,⟨⟨Z572,Z3445,Z572,Z572⟩,Z1269,Z1837,Z2685⟩,⟨⟨(R (R (R Z763 u8 8) u32 32) u48 48),Z3696,(R (R (R Z763 u8 8) u32 32) u48 48),(R (R (R Z763 u8 8) u32 32) u48 48)⟩,Z1405,(R u71 Z1988 71),Z2787⟩,⟨⟨Z951,Z3868,Z951,Z951⟩,(R u96 Z1519 96),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2908⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z141,Z141⟩,⟨Z995,Z4023,Z995,Z995⟩,(R u96 Z1563 96),Z2291⟩,⟨⟨Z463,Z3301,Z463,Z463⟩,⟨(R u71 Z1146 71),(R (R Z4115 u48 48) u112 112),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1710,(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z622,Z3551,Z622,Z622⟩,(R Z1319 u122 122),Z1884,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z837 65),Z3752,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1430,Z2049,(R u51 Z2813 51)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3100 u122 122),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1035,Z4043,Z1035,Z1035⟩,(R u96 Z1615 96),(R Z2323 u125 125)⟩,⟨⟨Z506,Z3337,Z506,Z506⟩,⟨(R u96 Z1194 96),(R (R Z4143 u48 48) u112 112),(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1744 u66 66),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u70 Z667 70),Z3593,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1356,(R u6 Z1920 6),(R Z2751 u125 125)⟩,⟨⟨Z878,Z3801,Z878,Z878⟩,Z1466,(R u121 Z2098 121),Z2847⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z3206 u122 122) u125 125),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1067 6),Z4062,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u96 Z1633 96),Z2361⟩,⟨⟨Z557,Z3390,Z557,Z557⟩,⟨(R u57 Z1234 57),Z4165,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1806,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z706 7),Z3653,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1383,Z1958,Z2768⟩,⟨⟨(R u51 Z911 51),Z3837,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1502 u32 32),Z2156,Z2892⟩⟩,⟨⟨⟨Z431,Z3247,Z431,Z431⟩,⟨(R u70 Z1103 70),Z4083,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z577,Z3491,Z577,Z577⟩,Z1280,Z1842,Z2689⟩,⟨⟨(R (R Z787 u72 72) u112 112),Z3712,(R (R Z787 u72 72) u112 112),(R (R Z787 u72 72) u112 112)⟩,Z1409,(R u71 Z1997 71),Z2792⟩,⟨⟨Z962,Z3876,Z962,Z962⟩,Z1525,(R (R u43 Z2196 43) u59 59),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1000,Z4028,Z1000,Z1000⟩,(R u96 Z1567 96),(R Z2301 u61 61)⟩,⟨⟨(R Z472 u66 66),(R Z3311 u112 112),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1721,(R u121 Z2519 121)⟩,⟨⟨(R Z631 u69 69),Z3568,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1327,Z1892,Z2729⟩,⟨⟨Z849,Z3775,Z849,Z849⟩,(R Z1450 u61 61),(R (R Z2063 u72 72) u112 112),(R u51 Z2818 51)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3158,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1043,Z4047,Z1043,Z1043⟩,(R u96 Z1620 96),(R Z2328 u125 125)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3353,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨Z1202,Z4148,Z1202,Z1202⟩,(R u43 Z1748 43),Z2568⟩,⟨⟨(R u70 Z674 70),Z3601,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1367,(R u6 Z1925 6),Z2755⟩,⟨⟨Z886,Z3810,Z886,Z886⟩,(R Z1477 u125 125),(R Z2112 u107 107),(R Z2857 u115 115)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3211,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z4068,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u96 Z1637 96),Z2372⟩,⟨⟨Z563,Z3417,Z563,Z563⟩,(R u121 Z1251 121),(R (R Z1824 u44 44) u52 52),(R u51 Z2607 51)⟩,⟨⟨(R u71 Z721 71),Z3661,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1390,(R u7 Z1968 7),Z2777⟩,⟨⟨Z925,Z3854,Z925,Z925⟩,(R u96 Z1510 96),(R Z2166 u122 122),Z2898⟩⟩,⟨⟨⟨Z440,Z3257,Z440,Z440⟩,⟨(R u7 Z1116 7),Z4088,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1681 65),Z2422⟩,⟨⟨Z590,Z3509,Z590,Z590⟩,(R Z1293 u58 58),Z1849,Z2693⟩,⟨⟨(R u1 Z802 1),Z3718,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1413 96),(R u71 Z2003 71),Z2797⟩,⟨⟨(R Z976 u52 52),Z3880,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1545,Z2269,(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3086,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1004,Z4032,Z1004,Z1004⟩,Z1572,Z2306⟩,⟨⟨Z480,Z3320,Z480,Z480⟩,⟨Z1163,Z4133,Z1163,Z1163⟩,Z1727,(R u121 Z2532 121)⟩,⟨⟨(R u6 Z642 6),Z3574,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1339,(R Z1902 u69 69),Z2736⟩,⟨⟨Z860,Z3782,Z860,Z860⟩,(R Z1454 u61 61),(R u57 Z2072 57),(R u51 Z2823 51)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1053 u69 69),Z4052,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u96 Z1624 96),Z2336⟩,⟨⟨Z530,Z3376,Z530,Z530⟩,⟨Z1216,Z4152,Z1216,Z1216⟩,(R u51 (R u43 Z1754 43) 51),Z2574⟩,⟨⟨Z682,Z3611,Z682,Z682⟩,Z1371,(R u70 Z1941 70),Z2759⟩,⟨⟨(R Z895 u66 66),Z3823,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1481,Z2126,(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1089 70),Z4073,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),(R Z2378 u112 112)⟩,⟨⟨Z567,Z3433,Z567,Z567⟩,(R u121 Z1258 121),Z1830,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u71 Z729 71),Z3670,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1400 u32 32),(R u7 Z1976 7),Z2783⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z3861,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1514,(R u43 Z2181 43),Z2903⟩⟩,⟨⟨⟨Z448,(R Z3261 u125 125),Z448,Z448⟩,⟨(R u7 Z1124 7),(R (R Z4105 u48 48) u112 112),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1693,(R (R Z2431 u107 107) u112 112)⟩,⟨⟨Z607,Z3517,Z607,Z607⟩,Z1300,Z1863,(R Z2697 u115 115)⟩,⟨⟨(R u65 Z821 65),Z3724,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1417,Z2014,Z2803⟩,⟨⟨Z980,Z3884,Z980,Z980⟩,Z1550,(R (R Z2274 u107 107) u112 112),(R u121 Z2943 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
