import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 3195173) (lf 286727) (lf 286727)) (node (lf 15503515811) (lf 136351925076026) (lf 15503515811) (lf 15503515811)) (lf 8412670172896167501956) (lf 1062977070778040516)) (node (node (lf 1695903) (lf 3178833) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 129207314784459) (lf 131407546245291)) (node (node (lf 10330428900450345598996) (lf 3391869) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12416508055) (lf 14698569875) (lf 9372022478413690945710)) (node (node (lf 10671579287) (lf 15704342535) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 139103053717709) (lf 17181958334))) (node (node (node (lf 73733) (lf 3260715) (lf 73733) (lf 73733)) (node (lf 101716168335525) (lf 128657088397396) (lf 101716168335525) (lf 101716168335525)) (lf 118211393151171) (lf 131407143526567)) (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 15906480331) (lf 68726792478765)) (node (node (lf 1269787) (lf 1089553) (lf 1269787) (lf 1269787)) (lf 8120639513) (lf 990910679573217476) (lf 1153052362330144944)) (node (node (lf 6644080675) (lf 14227767313) (lf 6644080675) (lf 6644080675)) (lf 1144019321196232862) (lf 6107619407) (lf 3350935))) (node (node (node (lf 1630343) (lf 3440955) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 139652607492186) (lf 58827831894059) (lf 58827831894059)) (lf 12101532530700077006856) (lf 57731139051561)) (node (node (lf 5704425491) (lf 3539303) (lf 5704425491) (lf 5704425491)) (lf 11215841098488869093392) (lf 14027448519) (lf 15906676941)) (node (node (lf 120409073901723) (lf 15301910628) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559963) (lf 118211594469526) (lf 25233924152)) (node (node (lf 2751766563) (lf 17046683665) (lf 2751766563) (lf 2751766563)) (lf 13624713411) (lf 7181459523) (lf 3326221))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (lf 1053944579064430763) (lf 128106595131529) (lf 136904835899561)) (node (node (lf 47830433718291) (lf 3359091) (lf 47830433718291) (lf 47830433718291)) (lf 4094107699) (lf 5704933443) (lf 13503584176538449985582)) (node (node (lf 10805813397) (lf 11274616839) (lf 10805813397) (lf 10805813397)) (lf 8389107771) (lf 1794139) (lf 25502392380)) (node (node (lf 1026915284114751620) (lf 116559507521576) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505183301) (lf 57731139018789) (lf 3408153)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26940786663461) (lf 117661166649416) (lf 26940786663461) (lf 26940786663461)) (lf 47834058006599) (lf 1062977070777794724)) (node (node (lf 139273) (lf 3277139) (lf 139273) (lf 139273)) (lf 12684992677) (lf 129207314768067) (lf 131407411962027)) (node (node (lf 119307280507029) (lf 3506557) (lf 119307280507029) (lf 119307280507029)) (lf 12819161239) (lf 186922681647124) (lf 16040960177)) (node (node (lf 1318945) (lf 16912449543) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 1135028616763703452) (lf 17249067261))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 97318121808009) (lf 119861129461846) (lf 97318121808009) (lf 97318121808009)) (lf 7896134315035445444742) (lf 1044962122311188646)) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 14832738501) (lf 13429788191944845393964)) (node (node (lf 50031738740763) (lf 11274616837) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 990910679573102740) (lf 1153051262549885104)) (node (node (lf 87650737709102135901454371) (lf 14630469649) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1441185969645944864) (lf 8523538463) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 3277119) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10994736881380318609451) (lf 138553766936676) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 5704491029) (lf 3457387) (lf 5704491029) (lf 5704491029)) (lf 797232803100295312) (lf 16040714439) (lf 139104127590605)) (node (node (lf 981886983952621714) (lf 15704563818) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911276715) (lf 136903762043081) (lf 141303956185273)) (node (node (lf 6778298403) (lf 109961363914776) (lf 6778298403) (lf 6778298403)) (lf 14161600707) (lf 15369789635) (lf 3260687))) (node (node (node (lf 1679517) (lf 3227975) (lf 1679517) (lf 1679517)) (lf 3020251173) (lf 8560262138234951729288) (lf 15638012073)) (node (node (lf 10268893331) (lf 3506547) (lf 10268893331) (lf 10268893331)) (lf 3825508373) (lf 5839151123) (lf 16040943791)) (node (node (lf 8117414157133615939732) (lf 13422362631) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860061) (lf 121510733439131) (lf 141304224522429)) (node (node (lf 56628003282983) (lf 126455112319016) (lf 56628003282983) (lf 56628003282983)) (lf 117111478853827) (lf 13134550210374361710628) (lf 3522841)))) (node (node (node (node (lf 1204359) (lf 3408169) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 128656283091016) (lf 57727649128485) (lf 57727649128485)) (lf 56630687948871) (lf 108202919607636519910162470)) (node (node (lf 1187977) (lf 3473749) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 5167996997) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 3408255) (lf 119309428007061) (lf 119309428007061)) (lf 104465954029718) (lf 121510599237843) (lf 17248936145)) (node (node (lf 2214830105) (lf 10200743953) (lf 2214830105) (lf 2214830105)) (lf 11732696719070832476190) (lf 745551) (lf 3162371))) (node (node (node (lf 1105927) (lf 3375413) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 136353804124246) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 66527500755045)) (node (node (lf 12013756563) (lf 3457381) (lf 12013756563) (lf 12013756563)) (lf 16040452267) (lf 1695823) (lf 15906726093)) (node (node (lf 87421711769747) (lf 13422862408) (lf 87421711769747) (lf 87421711769747)) (lf 136901614182553) (lf 1540278906820018198) (lf 203416228479026)) (node (node (lf 15235063971) (lf 15435874321) (lf 15235063971) (lf 15235063971)) (lf 4765294659) (lf 1859683) (lf 3211529))) (node (node (node (lf 7379454313395251101828) (lf 3440961) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 129204227498147) (lf 138553901154406) (lf 129204227498147) (lf 129204227498147)) (lf 128107668906183) (lf 15638257833)) (node (node (lf 117108525670547) (lf 3244397) (lf 117108525670547) (lf 117108525670547)) (lf 417811) (lf 5436448841) (lf 69826438324327)) (node (node (lf 2214830101) (lf 16912523388) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 119311307448473) (lf 140754200363192)) (node (node (lf 6778363941) (lf 125354526933016) (lf 6778363941) (lf 6778363941)) (lf 8338874188302428700867) (lf 15504007331) (lf 3195157))) (node (node (node (lf 9961593105864873607174) (lf 3457353) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 7315267629) (lf 58829979623499) (lf 61030211084363)) (node (node (lf 14429659287) (lf 3424633) (lf 14429659287) (lf 14429659287)) (lf 1387139474911428628) (lf 14430150867) (lf 17114718415)) (node (node (lf 270367) (lf 14362001415) (lf 270367) (lf 270367)) (lf 8389107757) (lf 120960977551514) (lf 140754468700348)) (node (node (lf 96218610196643) (lf 139649252048936) (lf 96218610196643) (lf 96218610196643)) (lf 117111747322053) (lf 128108474425541) (lf 3391773)))) (node (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 89464347826474012186542088) (lf 117661971955796) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 127007083520195) (lf 128108608643271)) (node (node (lf 1204243) (lf 3408215) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315497029) (lf 68726792478821)) (node (node (lf 7969822190145161576596) (lf 1105925) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 466969) (lf 121510599237829) (lf 17248919729)) (node (node (lf 88521290481808) (lf 12482723857) (lf 88521290481808) (lf 88521290481808)) (lf 140200551866543) (lf 1040471) (lf 3227907))) (node (node (node (lf 581639) (lf 3506485) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 126458467762266) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12101532530700077023300) (lf 66527500754985)) (node (node (lf 1677893651) (lf 3408231) (lf 1677893651) (lf 1677893651)) (lf 8781505959783715651750) (lf 647243) (lf 130307900350637)) (node (node (lf 120407060603027) (lf 14362386518) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 118761685926086) (lf 15168323762)) (node (node (lf 12013887651) (lf 16643981329) (lf 12013887651) (lf 12013887651)) (lf 5570617411) (lf 6778806307) (lf 3195149))) (node (node (node (lf 9887797121271134814212) (lf 3547567) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 128107132035269) (lf 16712016101)) (node (node (lf 954846693886673028) (lf 3285391) (lf 954846693886673028) (lf 954846693886673028)) (lf 1466531) (lf 941365585509941392) (lf 69826438324271)) (node (node (lf 10805813403) (lf 1105937) (lf 10805813403) (lf 10805813403)) (lf 855786745484361882) (lf 977398781112287384) (lf 1153058409375531192)) (node (node (lf 125905692565667) (lf 138548666662936) (lf 125905692565667) (lf 125905692565667)) (lf 46734412128323) (lf 1876069) (lf 3211543))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (lf 90673421238059478307651620) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 14429708439) (lf 3539321) (lf 14429708439) (lf 14429708439)) (lf 12416606375) (lf 14698602707) (lf 131407411994799)) (node (node (lf 253975) (lf 15301640199) (lf 253975) (lf 253975)) (lf 103916332482716) (lf 139103053766869) (lf 210015244632126)) (node (node (lf 127005338443943) (lf 119859250413626) (lf 127005338443943) (lf 127005338443943)) (lf 7822338331541218279556) (lf 125909316706469) (lf 3359011))))) (node (node (node (node (node (lf 548871) (lf 3227941) (lf 548871) (lf 548871)) (node (lf 15503581351) (lf 138550948364346) (lf 15503581351) (lf 15503581351)) (lf 1630279) (lf 1062977070778040484)) (node (node (lf 1695919) (lf 3211601) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 120410416439491) (lf 130307900334283)) (node (node (lf 10330428896601853558792) (lf 3416479) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12819259559) (lf 1744981) (lf 16040960233)) (node (node (lf 12819095707) (lf 15704580202) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 139103053717661) (lf 140754603065534))) (node (node (node (lf 172037) (lf 3309867) (lf 172037) (lf 172037)) (node (lf 92919941079177) (lf 136353669906516) (lf 92919941079177) (lf 92919941079177)) (lf 127007486173379) (lf 131407143297191)) (node (node (lf 5570256915) (lf 3408225) (lf 5570256915) (lf 5570256915)) (lf 7449468967) (lf 14027432133) (lf 68726792429645)) (node (node (lf 32437673631771) (lf 1187973) (lf 32437673631771) (lf 32437673631771)) (lf 3825541145) (lf 990910679573217428) (lf 1071986469257216176)) (node (node (lf 2886000675) (lf 14228267092) (lf 2886000675) (lf 2886000675)) (lf 4094042145) (lf 8523571287) (lf 3416479))) (node (node (node (lf 40134926082057) (lf 3473723) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831861283) (lf 126459138850916) (lf 58827831861283) (lf 58827831861283)) (lf 114912455614661) (lf 66527500509225)) (node (node (lf 1946361877) (lf 3359083) (lf 1946361877) (lf 1946361877)) (lf 11879702701) (lf 16040730831) (lf 15906676909)) (node (node (lf 120409073868947) (lf 15435874309) (lf 120409073868947) (lf 120409073868947)) (lf 103916399648939) (lf 119311441764553) (lf 206716307046456)) (node (node (lf 55528088969251) (lf 17046839422) (lf 55528088969251) (lf 55528088969251)) (lf 14161584323) (lf 7181459491) (lf 3162383))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (lf 1053944579064422562) (lf 8560262142083443769540) (lf 128108474212521)) (node (node (lf 47830836387863) (lf 3391859) (lf 47830836387863) (lf 47830836387863)) (lf 3825623061) (lf 5704933395) (lf 16040943847)) (node (node (lf 12684861589) (lf 11275395112) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 6107586587) (lf 208915598770236)) (node (node (lf 1026915284316102788) (lf 117659019165736) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55531042054213) (lf 59930162274341) (lf 3424537)))) (node (node (node (node (lf 1204357) (lf 3309863) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 119860189937736) (lf 22542605918217) (lf 22542605918217)) (lf 56630151028807) (lf 1892455)) (node (node (lf 270353) (lf 3375445) (lf 270353) (lf 270353)) (lf 15906218149) (lf 981897982156300482) (lf 129207851638955)) (node (node (lf 119307817394327) (lf 3539325) (lf 119307817394327) (lf 119307817394327)) (lf 104465954128038) (lf 1531270608053633044) (lf 17248936169)) (node (node (lf 2214846489) (lf 16912539772) (lf 2214846489) (lf 2214846489)) (lf 8523341855) (lf 1135028616763637916) (lf 17249067257))) (node (node (node (lf 1220741) (lf 3244337) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 125358687682646) (lf 128105521160357) (lf 128105521160357)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 15906480325) (lf 13429788191944442740780)) (node (node (lf 50031738707987) (lf 11275378728) (lf 50031738707987) (lf 50031738707987)) (lf 12416524441) (lf 1761367) (lf 811091)) (node (node (lf 11208532131) (lf 14630920282) (lf 11208532131) (lf 11208532131)) (lf 1441185969377509408) (lf 12913288354633530064926) (lf 3547567))) (node (node (node (lf 110512261243017) (lf 3309887) (lf 110512261243017) (lf 110512261243017)) (node (lf 102816082665643) (lf 139653278580836) (lf 102816082665643) (lf 102816082665643)) (lf 119311039013063) (lf 128108608659625)) (node (node (lf 83418980732527781374738436) (lf 3539307) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1466419) (lf 1071971074416656582) (lf 139104127590573)) (node (node (lf 1286173) (lf 16643981317) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 119311441666201) (lf 141303956054201)) (node (node (lf 3020234789) (lf 116558433779736) (lf 3020234789) (lf 3020234789)) (lf 15235342531) (lf 15369789603) (lf 3293455))) (node (node (node (lf 1679533) (lf 3342663) (lf 1679533) (lf 1679533)) (lf 7315234859) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 118207768879251) (lf 3252619) (lf 118207768879251) (lf 118207768879251)) (lf 4093943829) (lf 6107586627) (lf 17114718439)) (node (node (lf 1302559) (lf 13422878792) (lf 1302559) (lf 1302559)) (lf 499757) (lf 121510733373595) (lf 139104127525053)) (node (node (lf 56628003266595) (lf 128654135607336) (lf 56628003266595) (lf 56628003266595)) (lf 125907571876035) (lf 13134568224772871192612) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3424553) (lf 1335431) (lf 1335431)) (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (lf 98530627489893313900199942) (lf 13208337187768711561254)) (node (node (lf 1319057) (lf 3490133) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 7315497035) (lf 1062978719843958954)) (node (node (lf 119309428072601) (lf 3441023) (lf 119309428072601) (lf 119309428072601)) (lf 104465551376534) (lf 119311307530437) (lf 17248936113)) (node (node (lf 270365) (lf 10201735192) (lf 270365) (lf 270365)) (lf 12819325103) (lf 1040475) (lf 3187075))) (node (node (node (lf 73735) (lf 3391797) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 138552827412566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 40136939708425) (lf 57731273498697)) (node (node (lf 14161240211) (lf 3506533) (lf 14161240211) (lf 14161240211)) (lf 12819226791) (lf 5436465227) (lf 15906726061)) (node (node (lf 102815008792731) (lf 14227767301) (lf 102815008792731) (lf 102815008792731)) (lf 136351858360472) (lf 119311441748167) (lf 1859795)) (node (node (lf 11476983971) (lf 15436226662) (lf 11476983971) (lf 11476983971)) (lf 5033730115) (lf 6913040483) (lf 3227913))) (node (node (node (lf 368669) (lf 3473729) (lf 368669) (lf 368669)) (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 3309933) (lf 117108525703317) (lf 117108525703317)) (lf 3959840803) (lf 12396576851988690042896) (lf 61030076833871)) (node (node (lf 4093911069) (lf 17046683653) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 136903762026649) (lf 140754200232120)) (node (node (lf 88255274378863047984037892) (lf 126454038577176) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1613893) (lf 15772442819) (lf 3227925))) (node (node (node (lf 1302673) (lf 3490121) (lf 1302673) (lf 1302673)) (lf 4094009381) (lf 58829174300739) (lf 61030211084331)) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (lf 1387141673934684180) (lf 14698586323) (lf 17114718383)) (node (node (lf 4228112411) (lf 14362402902) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 990912328639266970) (lf 139104060407996)) (node (node (lf 11342766243) (lf 109963645616186) (lf 11342766243) (lf 11342766243)) (lf 125907840344261) (lf 128108474425509) (lf 3440925)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582280) (lf 119860995244116) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 118211393167559) (lf 131407277777095)) (node (node (lf 1543675923) (lf 3424599) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 14027432139) (lf 59930565189709)) (node (node (lf 7969822186296669536392) (lf 1089543) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 991289) (lf 121510599237781) (lf 17248886993)) (node (node (lf 1335331) (lf 12483436602) (lf 1335331) (lf 1335331)) (lf 140200551866527) (lf 712735) (lf 3252619))) (node (node (node (lf 1122439) (lf 3522869) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 128657491050586) (lf 1400875) (lf 1400875)) (lf 12101424440460528091144) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (lf 1450033) (lf 647239) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 14630469637) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 118761685926038) (lf 2039929)) (node (node (lf 15235113123) (lf 16644186232) (lf 15235113123) (lf 15235113123)) (lf 6644359235) (lf 7181492323) (lf 3244301))) (node (node (node (lf 1286289) (lf 3391811) (lf 1286289) (lf 1286289)) (node (lf 129205167022243) (lf 138555109113976) (lf 129205167022243) (lf 129205167022243)) (lf 114912455598217) (lf 15638241481)) (node (node (lf 954848892909928580) (lf 3309935) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466515) (lf 1728595) (lf 69826438291535)) (node (node (lf 10537361557) (lf 1187975) (lf 10537361557) (lf 10537361557)) (lf 1548349) (lf 1117012018962530456) (lf 2072701)) (node (node (lf 125905692598437) (lf 139648178307096) (lf 125905692598437) (lf 125905692598437)) (lf 55530505150531) (lf 57731139264549) (lf 3227927))) (node (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 12175328519692063703115) (lf 13355929156955920744490)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12416606359) (lf 14430134467) (lf 140203773485263)) (node (node (lf 516127) (lf 15301927012) (lf 516127) (lf 516127)) (lf 138551150198956) (lf 121510733455517) (lf 141304358887615)) (node (node (lf 15503532199) (lf 125356808634426) (lf 15503532199) (lf 15503532199)) (lf 8412634141899923931268) (lf 130307766132933) (lf 3457315))))) (node (node (node (node (node (lf 286739) (lf 3162407) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 139650460008506) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 1044961022799544484)) (node (node (lf 927837191354318982) (lf 3195219) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 129206509461699) (lf 130307900334251)) (node (node (lf 10330428900450345598984) (lf 3441021) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12819259543) (lf 46734814781461) (lf 17248936173)) (node (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (lf 4228341791) (lf 1135028616763703500) (lf 17114710206))) (node (node (node (lf 303109) (lf 3457325) (lf 303109) (lf 303109)) (node (lf 128105521160359) (lf 138552693194836) (lf 128105521160359) (lf 128105521160359)) (lf 127008023044291) (lf 1071984270166999238)) (node (node (lf 10134659219) (lf 3440993) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 14832771277) (lf 68726792429613)) (node (node (lf 32437539397651) (lf 10200743941) (lf 32437539397651) (lf 32437539397651)) (lf 8120639529) (lf 972894631594852500) (lf 1153052362329948336)) (node (node (lf 3422871587) (lf 14362001425) (lf 3422871587) (lf 3422871587)) (lf 1441185969646010416) (lf 8523571231) (lf 3449251))) (node (node (node (lf 79790579942186610048679940) (lf 3522875) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994520702001000833058) (lf 128658162139236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 119310502125765) (lf 15638257893)) (node (node (lf 46731190542357) (lf 3391851) (lf 46731190542357) (lf 46731190542357)) (lf 11879702697) (lf 13893198023) (lf 16980484301)) (node (node (lf 837756402579759250) (lf 15436128358) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 136903762043093) (lf 206716307046456)) (node (node (lf 3020202019) (lf 92369177608216) (lf 3020202019) (lf 3020202019)) (lf 15235326147) (lf 15504023779) (lf 3211535))) (node (node (node (lf 1679493) (lf 3162439) (lf 1679493) (lf 1679493)) (lf 1417261) (lf 7969930299079227113608) (lf 16712016073)) (node (node (lf 10256524826167014998022) (lf 3424627) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4094058517) (lf 6107619411) (lf 17114718443)) (node (node (lf 14832345237) (lf 12482723847) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 50033349713947) (lf 208915598770236)) (node (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 13134568226422340206660) (lf 3473689)))) (node (node (node (node (lf 1335429) (lf 3326247) (lf 1335429) (lf 1335429)) (node (lf 31339370061861) (lf 125357748158536) (lf 31339370061861) (lf 31339370061861)) (lf 56630687899719) (lf 13208364209916567371846)) (node (node (lf 401425) (lf 3391829) (lf 401425) (lf 401425)) (lf 15906349229) (lf 1053955576194228418) (lf 1071986469458690250)) (node (node (lf 119309428007063) (lf 3359103) (lf 119309428007063) (lf 119309428007063)) (lf 104465954128022) (lf 1531270608053633044) (lf 16040927441)) (node (node (lf 270367) (lf 17046683655) (lf 270367) (lf 270367)) (lf 69823216705583) (lf 1135028616360984732) (lf 17249050873))) (node (node (node (lf 1351813) (lf 3260721) (lf 1351813) (lf 1351813)) (node (lf 101716705222793) (lf 126458199326806) (lf 101716705222793) (lf 101716705222793)) (lf 8486466154191170060422) (lf 1071983720075411622)) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 15906611405) (lf 15906726117)) (node (node (lf 10404368998033204142098) (lf 12482723845) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16711622825) (lf 5839151175) (lf 811059)) (node (node (lf 11476967587) (lf 15301640209) (lf 11476967587) (lf 11476967587)) (lf 1441184869865881632) (lf 663585) (lf 3383707))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204361732267) (lf 128658296356966) (lf 129204361732267) (lf 129204361732267)) (lf 128107132035271) (lf 16712016103)) (node (node (lf 86321931657363) (lf 3178861) (lf 86321931657363) (lf 86321931657363)) (lf 483379) (lf 1712209) (lf 9298226494919463764140)) (node (node (lf 2214830107) (lf 16644087928) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 136903762043033) (lf 136904835801273)) (node (node (lf 55528357437477) (lf 117657945423896) (lf 55528357437477) (lf 55528357437477)) (lf 14161633475) (lf 15772475619) (lf 3326223))) (node (node (node (lf 918828892453732484) (lf 3375433) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288703013) (lf 8560262142083443753096) (lf 9150634525732254580904)) (node (node (lf 10671562903) (lf 3375481) (lf 10671562903) (lf 10671562903)) (lf 1387141674337452068) (lf 6107586579) (lf 16040911055)) (node (node (lf 2214846491) (lf 14227767303) (lf 2214846491) (lf 2214846491)) (lf 499741) (lf 120960977617098) (lf 140754468831452)) (node (node (lf 10846892702916925472774) (lf 136350717116456) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 125907840311491) (lf 13134568226422339960868) (lf 3244315)))) (node (node (node (node (lf 1597575) (lf 3457321) (lf 1597575) (lf 1597575)) (node (lf 89462576903014139050622984) (lf 138551887888456) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 98531217821735768159698950) (lf 13208364209916567142438)) (node (node (lf 1450129) (lf 3539285) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 5436448837) (lf 1071985919098699946)) (node (node (lf 6789122479188201341064) (lf 3473791) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 119311307530389) (lf 17248919785)) (node (node (lf 270361) (lf 11274616849) (lf 270361) (lf 270361)) (lf 12819325087) (lf 745503) (lf 3195139))) (node (node (node (lf 188423) (lf 3424565) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 139652339056726) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 44535120453641) (lf 57731273498665)) (node (node (lf 7748434236364146507923) (lf 3539301) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040452263) (lf 663631) (lf 139104127639781)) (node (node (lf 120407194837147) (lf 14228168788) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 119311441748119) (lf 1859763)) (node (node (lf 12013854883) (lf 15704342545) (lf 12013854883) (lf 12013854883)) (lf 6644342851) (lf 7181475939) (lf 3326217))) (node (node (node (lf 630813) (lf 3506497) (lf 630813) (lf 630813)) (node (lf 102816082649251) (lf 136355146301546) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147913) (lf 136904835915945)) (node (node (lf 702645114753925252) (lf 3342701) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959840787) (lf 14027448521) (lf 61030076833839)) (node (node (lf 4093878293) (lf 17046741118) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 136903761928345) (lf 136904768684216)) (node (node (lf 95119098552483) (lf 128653061865496) (lf 95119098552483) (lf 95119098552483)) (lf 46734143692867) (lf 15772442787) (lf 3277077))) (node (node (node (lf 1433745) (lf 3539273) (lf 1433745) (lf 1433745)) (lf 7315234853) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (lf 1387141674337337364) (lf 14295916739) (lf 140203773485287)) (node (node (lf 253979) (lf 14630469639) (lf 253979) (lf 253979)) (lf 139100906021037) (lf 120410617757850) (lf 2089087)) (node (node (lf 127004935774371) (lf 116560715481146) (lf 127004935774371) (lf 127004935774371)) (lf 125908377215173) (lf 130307497681093) (lf 3490077)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826477860678565896) (lf 125358553464916) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 1812111379) (lf 3473751) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 13758980293) (lf 59930565189677)) (node (node (lf 7969822190145161576584) (lf 1106053) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825541145) (lf 119311307415701) (lf 17248886961)) (node (node (lf 2617548835) (lf 13422362641) (lf 2617548835) (lf 2617548835)) (lf 17114325167) (lf 1040463) (lf 3260675))) (node (node (node (lf 1237127) (lf 3359035) (lf 1237127) (lf 1237127)) (node (lf 32438747504683) (lf 136354072559706) (lf 32438747504683) (lf 32438747504683)) (lf 12101532526851584983048) (lf 66527500738633)) (node (node (lf 1946329107) (lf 3457383) (lf 1946329107) (lf 1946329107)) (lf 3288719401) (lf 909391) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 14630821978) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 972895731106496662) (lf 25233924200)) (node (node (lf 8338730055520019054755) (lf 16912449553) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 97322144410151951708749891) (lf 6913024067) (lf 3260685))) (node (node (node (lf 1417361) (lf 3490115) (lf 1417361) (lf 1417361)) (node (lf 837765199746654370) (lf 139654620758136) (lf 837765199746654370) (lf 837765199746654370)) (lf 128107668906181) (lf 15638241449)) (node (node (lf 954848893111279748) (lf 3342703) (lf 954848893111279748) (lf 954848893111279748)) (lf 12550824099) (lf 5839167571) (lf 69826438291503)) (node (node (lf 12684861595) (lf 10200743943) (lf 12684861595) (lf 12684861595)) (lf 499771) (lf 1117012018962432152) (lf 25502392428)) (node (node (lf 774711505958748292) (lf 102265856147496) (lf 774711505958748292) (lf 774711505958748292)) (lf 55531042021443) (lf 59930162520101) (lf 3277079))) (node (node (node (lf 1695879) (lf 3293515) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 120410416455883) (lf 13355938164155175485482)) (node (node (lf 1253401) (lf 3219847) (lf 1253401) (lf 1253401)) (lf 12819308711) (lf 14430134419) (lf 140203773452495)) (node (node (lf 10805829783) (lf 15435874311) (lf 10805829783) (lf 10805829783)) (lf 138551150198940) (lf 139103053766861) (lf 17181958382)) (node (node (lf 11745419427) (lf 126456320278586) (lf 11745419427) (lf 11745419427)) (lf 8412670170696942895236) (lf 128108474179749) (lf 3522851))))) (node (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (node (lf 1384489) (lf 116561655005256) (lf 1384489) (lf 1384489)) (lf 56629748359235) (lf 1062975421309026468)) (node (node (lf 1187857) (lf 3227987) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 129207314800843) (lf 131407411962059)) (node (node (lf 10330428900450345582600) (lf 3473789) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12013854871) (lf 186922681647172) (lf 16040960209)) (node (node (lf 855771900802187414) (lf 16644104312) (lf 855771900802187414) (lf 855771900802187414)) (lf 8523341883) (lf 995415378645057692) (lf 141304359002361))) (node (node (node (lf 565253) (lf 3178801) (lf 565253) (lf 565253)) (node (lf 101716705222821) (lf 139652204838996) (lf 101716705222821) (lf 101716705222821)) (lf 127008023109831) (lf 1071984270166999206)) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 50031738724379) (lf 10201636888) (lf 50031738724379) (lf 50031738724379)) (lf 8120639513) (lf 990909030104334484) (lf 1153052362061512880)) (node (node (lf 6644129827) (lf 14362484822) (lf 6644129827) (lf 6644129827)) (lf 1441185969646010400) (lf 8523538511) (lf 3482023))) (node (node (node (lf 79791760533807327459983364) (lf 3244351) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994736874783114616866) (lf 136354743648356) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 5704458261) (lf 3441003) (lf 5704458261) (lf 5704458261)) (lf 11879686313) (lf 16040714443) (lf 16980484269)) (node (node (lf 981871590655615122) (lf 15704342533) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 119311441764505) (lf 141303956185305)) (node (node (lf 55528357404707) (lf 102264782405656) (lf 55528357404707) (lf 55528357404707)) (lf 13624729795) (lf 15772459235) (lf 3244303))) (node (node (node (lf 1417373) (lf 3211591) (lf 1417373) (lf 1417373)) (lf 3288703019) (lf 8560226109437932765320) (lf 16712016041)) (node (node (lf 10256777031044682629126) (lf 3473779) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 3422855189) (lf 5839151171) (lf 16040943823)) (node (node (lf 14832607389) (lf 12483354682) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 121510733439179) (lf 141304224653533)) (node (node (lf 56627600613411) (lf 125355600674856) (lf 56627600613411) (lf 56627600613411)) (lf 97926090784102505085681668) (lf 13134568226422340206628) (lf 3490073)))) (node (node (node (node (lf 1597573) (lf 3375401) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 13208364209916567371814)) (node (node (lf 663569) (lf 3424597) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 1679437) (lf 1071986469458690218)) (node (node (lf 119307280490633) (lf 3383707) (lf 119307280490633) (lf 119307280490633)) (lf 101167016493206) (lf 186922681532436) (lf 16040927409)) (node (node (lf 2214830105) (lf 17046757502) (lf 2214830105) (lf 2214830105)) (lf 69823216705567) (lf 745559) (lf 141304291885304))) (node (node (node (lf 1613957) (lf 3309873) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 128657222615126) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 1908841)) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (lf 12819226795) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 10404369013426501148690) (lf 12483338298) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16711622809) (lf 5839052823) (lf 679987)) (node (node (lf 12013838499) (lf 15302008932) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 23622975520) (lf 3178761))) (node (node (node (lf 7379382255801213173892) (lf 3408193) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 102815948431523) (lf 136354877866086) (lf 102815948431523) (lf 102815948431523)) (lf 114912455614601) (lf 15638257865)) (node (node (lf 117108257235091) (lf 3195245) (lf 117108257235091) (lf 117108257235091)) (lf 417827) (lf 5436465225) (lf 1957999)) (node (node (lf 1946378261) (lf 16912449541) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 136903762026697) (lf 140754200363224)) (node (node (lf 6778331173) (lf 119856968712216) (lf 6778331173) (lf 6778331173)) (lf 15235375299) (lf 15504007363) (lf 3178773))) (node (node (node (lf 647215) (lf 3424585) (lf 647215) (lf 647215)) (lf 4094042157) (lf 1663051) (lf 1925227)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337452052) (lf 102157552558725185994768402) (lf 16040911023)) (node (node (lf 4228128799) (lf 14228185172) (lf 4228128799) (lf 4228128799)) (lf 1024061) (lf 120960977617050) (lf 140754468831420)) (node (node (lf 10847144907794660253702) (lf 138549740404776) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 125908377182403) (lf 130307766132963) (lf 3277083)))) (node (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 89464347826477860678582308) (lf 139651399532616) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 118210990497987) (lf 13208364209366475784230)) (node (node (lf 1712273) (lf 3359063) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 7315529805) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 3539327) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 466985) (lf 121510330785989) (lf 17248919761)) (node (node (lf 88521290514576) (lf 11275477032) (lf 88521290514576) (lf 88521290514576)) (lf 17114325179) (lf 712783) (lf 3219847))) (node (node (node (lf 319495) (lf 3473717) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 125358956118106) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120437257) (lf 66527500755017)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (lf 16040583343) (lf 5302214727) (lf 130307900350669)) (node (node (lf 102814874558611) (lf 14362001413) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051498) (lf 119311441649815) (lf 1728691)) (node (node (lf 15235080355) (lf 15704662122) (lf 15235080355) (lf 15235080355)) (lf 5033746499) (lf 6778806339) (lf 3178765))) (node (node (node (lf 630829) (lf 3522881) (lf 630829) (lf 630829)) (node (lf 129204361715875) (lf 138554169589866) (lf 129204361715875) (lf 129204361715875)) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 7822122132367603810436) (lf 3244399) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1532083) (lf 14027432137) (lf 69826438324303)) (node (node (lf 10478020867438799962132) (lf 1187847) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 846779546229620890) (lf 1117012018962530504) (lf 1153058409375531192)) (node (node (lf 125905424130211) (lf 136349643374616) (lf 125905424130211) (lf 125905424130211)) (lf 55530236715075) (lf 8634112179769926238370) (lf 3293461))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (lf 7315365933) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 14429642899) (lf 3506553) (lf 14429642899) (lf 14429642899)) (lf 12819308723) (lf 14295916691) (lf 131407411994831)) (node (node (lf 4228112407) (lf 14630838362) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 121510733455565) (lf 8523735103)) (node (node (lf 11745435815) (lf 117660227125306) (lf 11745435815) (lf 11745435815)) (lf 125908377247941) (lf 130307497681061) (lf 3522845)))) (node (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 97318121824421) (lf 126458065109076) (lf 97318121824421) (lf 97318121824421)) (lf 127008023060679) (lf 131407143526599)) (node (node (lf 5570207763) (lf 3318163) (lf 5570207763) (lf 5570207763)) (lf 7449468971) (lf 14832738507) (lf 68726792478797)) (node (node (lf 7969822190145161560200) (lf 1187845) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639529) (lf 121510330671253) (lf 1153052362330144976)) (node (node (lf 2885984291) (lf 13422960712) (lf 2885984291) (lf 2885984291)) (lf 17114325151) (lf 1040415) (lf 3326211))) (node (node (node (lf 1368199) (lf 3391803) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 138553095848026) (lf 58827831877675) (lf 58827831877675)) (lf 12101532530700077023240) (lf 66527500738601)) (node (node (lf 46731190509587) (lf 3506535) (lf 46731190509587) (lf 46731190509587)) (lf 3288703017) (lf 14027448523) (lf 16980484325)) (node (node (lf 120407194820755) (lf 15301640197) (lf 120407194820755) (lf 120407194820755)) (lf 11584834533905444192282) (lf 118761685827734) (lf 206716307046456)) (node (node (lf 1351717) (lf 16912621692) (lf 1351717) (lf 1351717)) (lf 13356277955) (lf 6913024035) (lf 3293453))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (node (lf 1053937981860438178) (lf 139654889193596) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 119310502109321) (lf 136904835899593)) (node (node (lf 1237015) (lf 3482023) (lf 1237015) (lf 1237015)) (lf 12550824083) (lf 6107603027) (lf 13503516619794991923246)) (node (node (lf 14832345243) (lf 10201653272) (lf 14832345243) (lf 14832345243)) (lf 4094124077) (lf 1117012018828214424) (lf 208915598770236)) (node (node (lf 1026913085091496068) (lf 109962437656616) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 46734412161093) (lf 59930430971941) (lf 3375385))) (node (node (node (lf 1433759) (lf 3342667) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 120410282221763) (lf 131407546245323)) (node (node (lf 10330320810210796666888) (lf 3375485) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12819308695) (lf 14698569923) (lf 140203773452463)) (node (node (lf 12819112095) (lf 15436144742) (lf 12819112095) (lf 12819112095)) (lf 138551150084252) (lf 139103053766813) (lf 140754603065534)) (node (node (lf 127005338427555) (lf 128655343566906) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 130307497435301) (lf 3178789))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x313662688f698a31a5c3944c23812a308a627c0c71212313659a8508989724143d288f10e81312606382ee988f0f8c2f28c4594e622ba621c467133d31061f185e51662141a5aec4f916b930fe03886df0f96227c46d4c3d964e179a1bec3c1093a0ffa1bdc37d00ce0dea61dc4f30add30e63b8876f0b062a0a61bc5b30b6a293c3718a54986b07ec11b4c33894e128c3004c318dde07fc3134c2f958a122a5fac42717e930b625483f8985713ec21286250a821bbc37680f9010930a625483fe984f1bac4d94c25807a01042a089729847017402f80970d9a1ca2610ca170c82292a60fc62f005a00bc498863b0c8225144a08c1d8b8a181260dc31d0086041a60cca350a8a289a60bcc15141e19044f44c158c6618d44ef4c1389f215d42b68541015a15fc0a24c118a76112c2a04aa18afe2a82607c4c7097e1c9a606c41d0c49302e39985249693151c5a44c098c9e189a603c8ef180b0c6c3a04c0395721cf2600c38106192ffe477873c97fb07cc1874bfb8e6e0c325fcc91317ef2dcc39e487191be21c25fac6ed0c492fce328862697e308041874bef8dd6189a5f6c29907552fae59488ee97d30a240364be7912617ac3d488b297cb2dac49b4be383ca0c3a5f0c75d17bf2c8447f4bdd8a9a1d525edc6e515952f66332875497af0dbc3b0489b91e6226a5eac90f112d2f4e57388aa97a318bc3268659179f250c58b893e90931f2446c8848979b10343064bcb89e61ce25e1c5c70e712e5e2e386ad0c052e4e5c98b9712951f3601380230a1d1e8603887a10f992e4e18c8b9297470d9c19c4b9397862e8c0ca80270046008408387e10f4622345c98bcb06b6253c3b8850f126615e42c7893a97970dbc5c94ba3832a2e8a5e4c7350d1d2e8e5d18b92978f050c2ba4bc386322f0a5c6cb8d0a1d2f161df842a978724dc06f8027004600840ca81070fc21e8c4468adf0a1e24ca5e0c7a3111a143a5dfc195020d2ef6360806c977723e410c88198f562062409c8f310252ee659088aa97470dbc5d14bb7865a2ed6333875497672eb43b04bb197120bd258bc027004a2c5a5d7c3f50c012a0e3628a82975b29c441a4bab85ae0d4a5d4ca71111d2e9e2d9860c974b16cc3094ba38f1a253a5d0c1fb0c4d2e7e16b839706a52e765c0881097371bf43be4b97832a2e5a5ccc41f0c492e5e19380230042041c5cac7e70f5223dc3a04b93804a008c010810705ea2e465c387e0971f0acc0424b8d911e16bc5c5c7a511492e264278b87920620ca5c2c6370e852e0e33387509703240c4564b7f91ee2df645487e696f719943a74b7987ea18125bbc6d10c2d2dd61f8852096e71e944784b7191e223cc4284b6f897a1de25b6c4f90add1f16038812d0f8a1fae47e87ea96d7009c0118b6496d323d455a860e96cf19643a74b6589ba142a5b1c3610ec120563d3881496c31cc45afc831121e23825aec4870ae92d6e365806c96b310942a04b578ec22d564778b53920624025a8c5450ea92d3e2a28752969b19343a74b4b8a8a2d26278853c968f15243a74b458f4622e2579caf304312cf659e8832968712242ba4b418f5620ea59fc6eb0ef92cf63d18b3b91de1d0259cc6bf0e512cde477890310660bc259ac7a911252cce2858b319162237c4484b2f85e22cb64498b2b915220e2594c90311192c9e5558836964b1de4591c8ed1643243c4864b1f8c1a2c7657388ec96372ae43a14b198816183258bc5b30bd12c56476874096270b6c16c801c962323ac4044b0f8cb21d4241ec7ad10792c3632786eb0c552c2e1668b09804a008c1784b07883e2bd2579caf310292c161fa846c960723dc21e88738f5221ca580c6b50edd2bfe3c6874e95fb153c3a74afb882212f4306486991d621a257cc5bb0e612bde201860c95eb13c42a1853c95e71e9c47a874295e31eb4476874295df1bac3934aed8e862ade55b883295d7107c32985490c521ccc29e482191b22082574c2cd06ce0bb2573c90f116d2b961f185e895c716cc2f34ae189be1cc2562c49f15892b7e27885450a752b76149824490ef21dc47d885e95b7181430184ab0d8601b256cc6050c0612ac1fc4acd89922b3256bc1f50caa18a256ac6e30d292b4e2da86990ced2b462da869914f619dc567c8ff1187243c4614acd856e0212565c78b0ef92b262e8801c958f16d433e4ac589421db21a2c737068a15ba561c39b07320212560c7890f012afe2e58738957b1e2455dc6f10ef92ae64568ab7920623ba55ac8df117929de53b800895670e6c3c24ab18f121dfa557c16706a52ab60a1856e95571e9c4584aa987c6141a553c5cd0e712a9628387ad11152a8e317874e950b00240e88a84954315f40364a9f86ee1aea54ec2dd05be007254dc68f0d2a0a34250806c95331e243b74a978dca1a3a54ac7890ed92a4e3e287b980b21e5c3dc4a918f260304547c79100112a362e984890d252a2e2e985d500392a260648a8780122a1602c879111f61eda540ca810f852a0e363806c950323ec44046bd8f121dc235dc6bd0d7601b253fc4870ad929f639a8a6494f70dbc3af4a79883e14e253bc0710f2a23f43e24a758f8a01c2539c75d14e31e944824a6f91c2243c4764a6d878a0f043464a6b83ea18a2534c0f10a79299e20f8a6583f618a2531c145001601b2530c02b014e056c0a2807300d9) (q (ReplayFast.packedGroup 6 0x1e944df8cb3134632d42a68555134e267c26e83e30a1622443d388b10bd62b943178cdb8f1a314265ac9bb136e10cc06b89931966268c2da8cb5134e152c4cf8cbf8c7a300c5724cb5937626dc21980d7132632cc05b8111012a024465a862f0c7e18c44cb8c35136532d64d1873d11de1e8c4468cd6996702dc3d289bf0b6a154c2a385510a3626ec4d3899f0c7a2f9c47787a3115a179c34b8a95194532361ad877297cf0c6c3a147a58b6a1a643d289a30aa615444dd899f0c7a326a3d2cbe713761d7448287a5111e22bc66b8c8d134d2f9e65a8555134e267c1f18be719ad035e05b84330bb2025c04a805f00ba32fc06b86cd196626ec66a862f0e5226dc2da8433196a269c66cc78b1945335e26e8508996b151463a8cb5134533564db85b5086626fc669cc450bcd33465e689b2996732cc4df4ccf91de1d0a659c9b70b6a326c317863f0c62265c4d98cb3199b317c3a04cc38f4624043ae4cb3812a024418a8c349937300c2f340d781ae1e2464d4cad9572179a64dc0fd1936016c4918cac94df1cc45378742995b32cc3b84a938c5e193465689b281af2a4c64d80d719861dc2665c2010c59332610086289887025c048862f0c82310a662c63d133d330e02f805b1989035e07e8c9b152601dc02f805b12461dc428d80d7003202ac6614a9393862a4c663c5931355331628d858695272a4c3c689ba95272a4c45687a311de318a549c73b197e03f421989b70b6a025c048807700be179c2f5862f0c7e18c431e83d3132e26cc4cf8a9308ce156c20c851b0a2a12342b64cbf993603f44db807700be016c49186970d3226fc65f878d0ee6146c2c380d70ab613e400c8cc3814e33062468574997f326c34b89b70d321dbc4df4cbd870e32ee0ca83a69937326c4dd835b016e10cc1908cb9967a0bd265bc3270e85326e07e805b1246326c4d3854501b932d62f58ca591621e9c448850e99370d6c07e805b1246326c652869718f632ce28d80dc9963175c39c4857922e0e9c3d5c7ab10ad32961ad8c9b01fa1e346524caf8e021c9a652c433136e16d4652862f0bce22ac3d688b70cca267c657864d136532be317840d0c1a1b3c3688ca98efa270a652c05b124632944cf854f01b9329621989b70b6a32942f388b10f4e20dc6548750995b1034655c6d10c1932a61ad80b7062a0bd2652c5d91949326e05b8433136e16d42ec89bf0d32326c4d1854f133e323c48287a5115e179c653c62f194b18cc4d9879b194716644e14c9b89ba32942844433837e10cc4dd8ca319363212652cba90ec5328e21989bb039e32861968996993702540488667047129c653888ae98e702540488c72886710cc3d188ef037e326c4d98c9f8c621cf264dcc9b0e860c541928c9e99370254048862f0c7e326c4cb4c9f932e025404881fb045d3276368860e993708e418a8740993308241d24c9787c2179264ac4e7151d324e0ca8100992313a416a8730991f1a643af4c8d8a96151c4cf8c591345322e27084e3150d32262da869b07ca1792643c20f020d10ce2198c85839e265a641c64d0f1a1d42640c90f0fbd314604b809518a131fe4ab891f010e02ec0628a8698fb12341e7873898f71e343b64c7985961cc263ac5490a8a267c1f189a296cb1e944898778886710cc4d981bf012a024432881fb04651e5647e87949527025c0488657083e119a404c1950759201e54980708f37025c04a805f00ba1bac57787938d9a1c8a2f0c27304da0eb2219c901111a06fc4db85b50bc210cc403874b13761cf447687ad116e24340e4879313861b441038957012a0244043860f0c1a07941198669133e102c3bc82a102f601c43e3879b101207b2419c67d0cf2124c23c4807920216d404a8091045e08e40f2874713761cf447687ad116e183c36889c30f271e244df86118d321d72219c60b111a06fc4db85b5012e0254048807700ea178421986970d321a7434d85e30e4a1ca44df86cf0e02199c33489bb0ede1db4308822f03ca183c45b87ad11da1cf2308c35b1376267c44685e111c620cc2da83150e8623b43d688b70c1e18340ce840d080e269c30885790a8e26ac4c987930e621ede166899b0f530e5c3c0479392ae247c043872f09da00243c887930f6e01643cbc0c305dd18464cf840d134e100c4d1850709b61504086855e8bc318c431985e11376267c2a785490aaa268c4d38993018e2d92219c8ad037e26dc2da85e518ea26ec18d89b70b6a06fc1e98611133e0f8c4d18c7513761d0c47b87a90fce23c43d2885111da1eb445b83d708661b3c36889c30f2e184c20689a70a8e264c3bf8381072e266c0ca835d074d1e5e36889c30daa1b3c0ce8207107e20cc4ab891f03da1dfc4038381072e1e5c4cd8795059a0d7419c8009013a0bba219c60d0806103421989a709e2151c4c98195020a037c2a04c77832a041263ac0950122199c639c32d0471184604b8095012219a4393823308ce08e436781e508060c5430888b70f5a23b43a1832d137531c611986cf03ca183a637c31b18db0b341ae82ec95df025c04a878915dd31ae328823298d31c043924c678f6e0162632c60d136531562c98c5498c70c843a04c6186de0c6c625cc4b0ec1317e53988f098bb137462dc0c70a11316631e83e30bc9315e60185e498ab15b44d54c5387020d42547c793151d) (ReplayFast.packedGroup 6 0x2c4c55f4d8d803202b46604d8b937e016c02f858d198a361e39e88ef120624043be8d4396c6350c4cd4cc5812e02543178d8913661bac3918d870b9a1894356841f198a26ba6c3c79b0b8a361a6c4c6310c6e26bc4cf85431add361e3cd843509f21ce4375864506071e1418186269b0b01cc02d8d809627248c4ad8b129b0701cc02d82d71b030b6c0a24d7f89f2150407b82d705b2304c244801c9aef02b41a94d53832a16ba21ac05b00be161c6bb89ab086a35646a94d6181e2264a6acc789167d227655a889c998f025c048895b00ee11ac23683e9085d2bc657888b6886b10d46bb8d61135510d64d989ab0b26270c3be86cf198e26ec6ac89af0b6618c421a89ab0e7a23d446f88bd0c1a100c6ae8d509af3025c04a86cf0da21c9435789b6998f35dc21a805d00b635e466389c30f021d3c3be87030ede35f61cb83789af7025c04a86cf0e4a345c35789b30da226da6bcc78d1aef016c02f858a9ab3016c02f8d590b1535d669f873e9adf18bc31b8d6e9ae71b3c3bc4d718c8e189a582c65f160935be582899e97570e041c38baa9ab326ac6ac8d618f12354a6accd611ab12c1604b8091160935b639e8d6b97d6141a6b4c07700be006c0d6848b0d2535864d58d610dca354a6b3c65b175d359635f8097012a1e346b1c6590e5135864d58d610dd6354a6b0c9b70d7e1b3c21a8097012a01d402d807700be26cc38085bb0f121ca42c3862f0cb2196c32e89bb133e265c18f874311ea237c45e8cd10c1a269c6afc4031abb13c429c4b2b91262cac1774d5b870e1de26acc6bf012e02543924d558b6a179a3e3c7c700e1334636786eb1a6a3342677cc5f0e792c7e58f873c98cb1914300490d81be045221ac9ab00b6017c2c3858b086a151c6a840e580e21f2446c87dd01c91446578890c886b10d428889bb0a8a354259cc097012a33ba288c593138614443c48b3911ea237c45e858f134e150c4cf85410efa2bbc20186cf0dd634d46324b398f12025c04a8d591aaa1bac4d98c9f135e196c59c4d598e76267c2ae8aef1aaf348c3a24d559a72346221ac4351aa7164c4e144358a2235442a185470a8a267c4dd8d230f121e0418287390b6210d44d980f7159110d6577899301be1df436781950e8a23d447888f711be23cc45488bd114a1f9c30685af086a0412577c62f0c6e2bbc4d94d518b1e269a6a7c5af114f22a44534d4d89e229e26a1c3971a85351e00c814319811a26232899e8d03256c49186890d021ce46a28a9c9a87350c02f805b0f12162c2c684f31a8e352e37287849a8f351c6924d4986de312a6a3c07500ba097c0dd81b90e712d5656786788ecb2d543b24d458e6e1224546834f0ae9186e300861b07a1350e3b4805d00b60dfa6a0c4db0e7134fe3d188ee9a7b18dc39e4d3b872e1dfa69cc62f0e7934de4db86e50e4934d637586e5136616ec4db4d33812e0244317863f08da0fd44d74d3197be1d82697c78f0e49339e04b80910c5e18f46734d2d91461e8e3d1890117ad34ae5a988a29a53024c04880f1065e0472693c5bb0c19349616b835099cb100c6724d238126024418a8327132603c42a3811c969303c45a44d21880629a2642c6691909347e67b87389a3b073c5714d1b839e17a23d6c7ad12192eae5d5899a9a33025c04a87270ece1c8a68bc097012a1e3468ac64d0e4d344e34b85e49a23025c048841f0ca615242354d0f8a921d52686c0c705e1342e3338996968b2d144714d099226341e47988ba9a0b073c1768b2715c9340e0638c4d0e8534062e6868c99ff017c02d858c99fb1afc3014cfb80ba248c0d781dc99f3044408680b499ef005c00c85d6952718bc5494cf5812e024403b895b00be248c21783ff08cd1e9e3c3862f0c6a1d444cb8c7906621e9c06389929593256c49185cf159133ce2e2873899e3024c0488315064e04744c94cef8c5e1c9c39486eb0d7e26cc676c631135d2e2e5c588f099d70d6c3b04ce9839e0bd23d6c7ad11da3012673c46d133d338e5ea88ec99bb190c3a14cd580e6016c0598146994f045c17f811e98f3025c04a86e50d5e1c92634c9b70b6a10cc54987a50bce22ac3d688e1116e328c2ec8097012a024402f89230f161e6c39389b30d9e1834201840d133e153c23389a307fe0f0c26e83c518f21ce2549c433136e16d465389c30cca31a44cf85e711561eb445b8a92994f10cc4db85b5194e19944cf8ae519ba268a653c8ab0f5a1994326899f19be26ca628c4dd0a0d1e9e653866519c626dc65187a70f0e26fc34c8cd48f4f328c6718ca70a9e268c26e8433136e16d42ec8097012a024462885e7115622c43d687a7116e224428583d308ce100c3cd872713663396367860c99c718bc65185d90f161e6c3a889b30c6a328266dc32d19b532ce2bc856c994f267c4db84331966268c6538cdd99ba328a634c9b7012e025403b80750d2e1e943a3864d18d1337666e8433136e1e2c3a8864d1366337c3d688ab15c61a5c34c89bf152a15e4670c58f1355337e206878b136e16d445b860d0d9e1df266ec5d9086626dc2da8097012a1d2c3a68c510e4e179c36788ab0f5a22dc2cc89c30f363342653c5d9194d336e04a8091186932d6196830e8f4b1a643d24cb38b6a13741f1850b11221e9c45885eb15ca1a6431787a599b626fa06bc433136e16d405b80d71326))) (q (ReplayFast.packedGroup 6 0x28f45008085059a05ac39888e711be22c446485eb0cee19e40e8847508e233fe12088068f8723ec3e1445f87a633fc47388df116217942f58635037e117c5098c171a470cb43a8445f8a26153c22f83e913da08e411981f305f232c267fcd230a9e33fc5004d2393e633fe166873099bf0f4c52789fd0e9e1d442a782cd062a0cb44f48c17039e1794668cb2705d9328654986c50d2e136c272852707a600bc5418c810a4605742b98bd3147232462068633153932061e0848c97a728f42a78a0a953b18345e985e4952700ac0b18a8291e322f45238941143a2a543818a830e9e05742a28a2b0b1e30ec51b48bd8f121e2c52d48ad805600bc2934897912e26cc54989c30aae26fc45b89bb0dd6361a44bc9b31526270c4d788b7137618bc31f89970dd61e6c2e68ba08aaf155c4d986810b3222366ac89c28aaf1a0421a85791346137429588b7137626bc4ab80870c6216cc54e855b01fa155c64f88ef11ea23b448188df121e223445e88970a12183457d86130a620a8c04d859b01c9155e340840f0822100c21a8579116e14ac4dd8a9d0aae26bc2d98631134613744ab8097012a0244043891f193e35b447788f511e20f4c48188df11e6119c45688e3117a21442cc89c30f1231e43348433132e179c19286970e4a2a64367835b0c1e07a40f3878107020e5c1d3899b1922063453b4aff859a0bb2552c507166217a254ec9af134616644e185b30c62182c26e852b012e0244039805b12b601dc64f8d6d11ea23b41e983e311be243c344899f117a225c23286130a6210bc0f280df003213fc1e385751a460514539c397062524063c3877c916f10d44808579134622dc4d986811aca1e344d78a9d18f229cc3d3c7a718d129ce21a89010af2268c6b289af0d02137445b89b315fe18bc332899f07c62a9466f490199fe1a0445b89b31202153c4cf8a730c5e19644d78c6917b6328a539cca3137e025c04a878b15961d44394869714e622ec6508cd0920333fc45b8681120219646404d8f8f161d3a480c9bf0a5626bc6c789b30b6636644cf840d1b2624043064d998cca331a480c8b9120624042cc89c315961b946cbc611136d365634b875c9b1f26cc31786331b1d364e3678acb194536460f286129b1f331c4cf4689812e0244201840d0d11328631d8ca09b0b159c39c48b7916e361454e87871a99361645b85cd086a016c02f858d09e61ce46c28b129b1b1b8c3124d858b9a12242ba8d85069e2b52582c54f160935fe5d48506911f23cc4474d4d8dea1df245bc64d116e32063408cd90e9d2eae16b8738916f1a0445b868119b22eaa457c8f3115d2eae04b80950e4e1bac54ec9c31527166434048b78c8e2a4c4d74681886a269c27c868113762a742a08c810e720c1c45b89b30c9a18a245bc435175615e44d189a70d0226ec45b854d132613e4640873912b62a7403980c7124635fc4db85bb1b1a26bc2198d4c9b1b2eac3408d839aca26ea6a6c549133e31d43198ca50bd132064d38681137610d427c8a9d0a8222dc2a4899f0a9a264c5d58579134616c464089b31b1a360c2e48d4c9b1b10d44d384f9153a1504545c92312b603dc5454d8389f2150464089b30b6215244cf854d1326268c03b805f1b1a363c6a6c9af18ea18cc21985e91162237c44880c70a1d320603b805f159217346c64a9d934e1a044dd88b70a922eac4ad807719020f2c54e4c81886a269c27c8d230e712a7654e842a916f1a044dd8bab086a269c27c853b116e1e1c3c082ff0ea522de21a89a709f21a044dd8539080614ec06f8bab0af2268c491895b138634a407b89931a461ce42d88a8b136e2b246a689b30ea61d3c36883150c5e183406388b7032a32040804d4d8d0226ec3c68baa8fc723cc3f14d239b062c4c1e385749a331a2c2ba4bab934e1a044dd843509f2016c02f858d0a8a2b7c29c80f71755331632c8754975726fc2a28d2909f2016c491895b00ee33145d587550cca2f1406a8524975726cc02d892312b601dc19680d5132e2f5c292890507a62f144798b05115e26bc437c5b30c6a346a3f3c8f310dd1a064d3805b00be1f9c5d586809827150c6a64bab9a461632340cc130d021cec3c746819826270c4df843509f2025c04a807500ee1d0447788f1120623cc48089130eba1d8434b8d1906b61c9438086cf0ef20e045b18bab1336360c34083509a33025c04a86970e4a1ca43718645136e1a644d74ced964a1cf254ec43509f201d402e892312b601dc02f84251a321ce454e8d850aea123435786e30d1e06e412e47e7886a269c27c87e70a8214ec676842516261ce468cc6190c3e3462676c43509f2256c03b8ced0a9610ac1e583c70e72360c2ba4ced9366100c60984350af21cec27c807500ee264c2af8c63082e114447a8b131a32237c39c86cf0e0222f42d885c719da18323f3c4350af2268c4d380df01e2264c6318327032a23dc45487e71b17031c0804cc589f22b242128c7d96261ce2609c43509f201cc03b805f198a1e2463c8b391ab21e043be89b30d9e34d439e88f511be22f430684030a820e5c1828c7d182533164df843509f2016c03b805f0b1a331439e88ef11ea240c46f8901117a362c36786eb1a6a1b944d989b70c1a100c3ae8d5d0a821a5c34c8519135e36346c785c90e72181c300865d19f5363e491895b003a) (q (ReplayFast.packedGroup 6 0xfee01783fa880300bc20041e1805a07820efc02d03bd077601681dc9b6f00ac6db4c81893a32021bec02f06f9377e33087548f2316cc2de85bf0012074c3c888fb0ffd377616b8d9c9bb7065418c83a69bb3059c2c68dd780d60dfa6eac4870d252be6213862c91c7240c4718af89ba7121c34644c38e42130c3944bf78c7a2fda591cb2318c5374624385cd0dee1a326e7c4870995232646f88c88ecb1d943a0483591e620d2462c9031189373635b868d093a18026e5c6b10d6601b26e4c25306a11f0e3e180709b8f12a43034d27881a349a6e2c3730ec1370e061837305dd1efe02c889f0f7d370639585e49093212403847958f2a00225e4cbc906a1218e47588629b7f09641a84dbd86b60d426ddc35b016e0bba430c8fd10c136e633585550eb136de053815b01b506d60da81b306a136d636787849b670ab41ac47578cd615243ab4a8189a62a040384db184b60d426d7c66b0ea935de16f8d769b5b13e439c4dab8282061a6d4c6610ea1369e2728a1a87e70fcc3004da586b20d440ae8a9a9b471ad43474bbd8d862ef268fc0b31a3d36863b987150ee1219647d88649b3f179c2f685b707cd36760fd830a917723cc45d860e9b3708041894d9989e615e43b88c3b1a7715b4146815d158a01b2668c5c5083a18a2664c5d119912d965b288ba988310a426084c90e4530961ca8acc971f0ac412f4b4b8b0616040364b4580d201ac1bc4ae18c621cfc58e861295b30d844ff4ac395b223c60178604894f129c26c48938b6631023dbc8e30e6116860eb860288bf2af43c587b70a56117c27c87810efa3094379839f0109117e6ac878b0ed62f6c2d088930026005448e897b0cb21afc3a8874f0eda2a642a28167185a117c1ba8587117a12940ee82270e51224e3c587811ab22f6c2d08abd0f161dac3db8ac319a2117c2a2854d15321afc5218a37148a27ec50e89d109be16ec16680c711261422458c03f171d168655e878b0ed61edc38488b10a8a1d3c5a58cd10c5e199c1ad8d930b422d1447848b18e122af43c5876b0f6e22c434b8a9908be364c2d088f112d625dc4b783e309be141c449c89315c222a447448b1957a1e2c3b587b7116234ec6c9c6f307321dfa69dc5a11a7623c2458c78b1162361e3338d229a771c244bf896b12ee25bc3198c74916333442a2878b0ed6117c54c86af0d2e1edc6ac8cdf157a168460b88b099bf1bcc1ce877e99a31e2c3b5845f15321d3c5afc7030ef922c638488b0969713c461c8a63805600bc29248b199a2337c0e785e71162237c448835d13ea27cc4fc883b89be2aa23b5c54916f5117e56586f30de21b943db878b0a56117c3b584f90afa1e046128085030606142ba8541078e12323b5c45f0ed6059c41d878b0f6e2b2c37886f30b421b94375835b14c601ac0318289169600544bf89830b762d7c4bd8659117a1d3c28c8c2c96bf30545a24b4b810a1e040c28adf0b0d2d1601e804112d62d2c4b14a6388be059c1bc48bd8cb2182222fc78b0f6e2b2c37886f30b422a5414686bf0d8a1c0c3a8874f062a153422f84f90f0215bc0c1815d14c520ee3c587b715961bc437985a10cce1d443a78315066215245a28d3b051a1dac35f837902ba2db422f45a185960b342d0445f8e761d6c22f86e50dd60d6c41d88bd148628dc4e88a45018e16ec5708b5f05dd22f6375835b07c622f451c89d309be031c59585069a771db4394816719ff0a141bc4b458e0e2d125a5c3171a0a2d2c4b74cdf8e12334418b8ca1143e34145074cd18e12277c4f28c7513c1324627885450a4531d61f18ae10bca2aac4734b4589b212943b647b78f1614ac02d805d0d021dc41bc878b0a561a043b8835b152a1a5c6b289af18f226dc2da8b450e061d443a783150a8a153463a84331346264c2f580c70f6e22d45a082ee968b1e2c69d47b7859a0b2c37886f30f6e16862d088f1007a00fc53948f195861e022d0c9670b4122f63c48a950e061d4418a86970dd61b94384835b107618cc1f18d050bca22c446f883705de031c19689c490772a54362835b0de21b9449889c91506031c0ae82ef079a20ec505885909be2254284445f917a1bcc37886eb08be2d1454a8703152632443a78545145a1bac37886f3117a117c4788b45152a2a4c64887030e9e151449c8a8306ee27dc166854f14121d4418a869706b618cc650832d13c532860e78cd11a3932464c38a31010a13c4291852700f2150c5e28781173b06142a04b458de61bc44b785a1810a11c61cf878088bf1bac37288f10e121bcc37886cf08be28844b78935134225b44998085152a05ac34b86c51506052c1bb815d13ea0b341e68a1b09ca11c21e6c56f0ae20f34246445f8dd61b9438486f108be168454a47098b6616d452645a195261b142798527005e3204541815d0ae5117e36786eb0dca1bc454a8ca115261c0c1468697117a1bcc22f85270a521ccc39b84f509ee1684527897f128a1d442a9854f003a2a0c18a89d3141e0ddc130832d182e25140f189e9037a073c02181e50bce2e7410c45a18b42163c49e45a195060ddc2c789f917a60b3420686330e622d1430644718e62239c46f88c90cee19e42d08471047e33fa22fc6cf0dd61b943788a9519421c24381869706b622f437983d3005e2a0c0a5837719be324422f874f130e26e44c2894b14aa) (ReplayFast.packedGroup 6 0x255452e8953131a27044e189f114be2904725831f0b22165452c8e6d1826294c31c873f11de06a447a4e6d93e20c7c4e0898d12a6285c321874111de23d45c381a91cc2294a735c5c11cd313ac3db41a9956a0b342dd87b709da13ac733860f0daa1f1c3cc8243038206a2733c1e903ce29da732c35d05dd39863228e609cc7151c2904e618b8a1afc3018e5f837e31ba72ec6050c02396e14581dc9cb330cc26c4e57863e1cfa72ac0f10619394e1b18e5183960bb2727ce011c9b15145b34e4b8d6a392c5a5876c9c971b2c2e3876f051209fc303868f0d260fbc2638c2e9c93171c35a868d0eda1dbc562858782ce161a723c7ab122d391632c86029c870bbc19c8ddb074e053404e816d1c8304b406587d30fd90d7e093835e9c7f13242144e3d8c8a189271dc5c50c0138e626084d89c6f179c53a869b0f7138d61c7838d100d38ce39a830c9c63256455b8c0486bf032c3ce87d484f307341af82bf047e09e2717c62f0bcd38b62a98e189c571f4c3dd46df91b61b7a714c54f1c4f194c3a74e258d5e1db2711c64d0c493886515858f146d387e4d580150022004c4424e1d927625d44d489e5147a073c18f87411c2223ba70dc5090a0e031c1f189cd1412155470cc32f0ea5385e18f874084f31a7413c4e15865e1d42709cb8712b138461668b29170e1edc1788aff0b6e16e406480c106c62a3c6338e0f87ca141a706c7b70b6628b2705c58f13ed382650d858f1431381e3f58a7492b30d744ac4e019c0238162c98e038b3228a2700ca351bff163c5204dfd849a1a426fdc525077e14f26d2c25b1b4937e622b845d0e4537de525863f13e137d65de806d07ee181a6f9c2b1056a06f26f8c1ff0c5937be12d8dcb0d1d37b66e5868c9bd71a54140825c9bd3010401e853c993b16ec64e4de59bca379e52c86991495379652c8c2b1495378e06b89ae99431c2463dc6990bc930ae2da85e491e300b4478498f8e161c54346498b89ea174c39c49878b9e18924c1c09100a125fe29281650a4125ee27b873892ef03dc186497384f61a3a4b7c069028925ae020803f0c59259e47281b30615243e0d6890e92c7073c574495f8a9e256e329875492b30b3418b8951839e0bb2491c54f123b197c3aa42818d1a0a0434a4919832a0c8c1d6490f84fa0772481c48b0d1923f60e68ae291f718d465048f38b9e30aa475c8b718f5007649c801c91d324d447448e792a2239a472c94d11c923864aa88e091bf252446f48d992622362467c927119d22a64a288a8913f250444f488992562222443c92f110d221649e8884810b248c042487d924621f243cc92110f100ee014803a8063246c018484d803e2132028c02900a10136014804c809f00a402740478112011a022c089008901260448048808f00cc023404580660112024c0330091021648e8084802b0054042401380260212008c011010900764b9801c91d325bc00e48e793160072472c987003923864c7801c91bf260c00e48d992d60072467c95f003922a64bf801c913f25ec00e488992c60072443c967003922164bb801c90fb256c00e487992b2007203dc07b003901e603c801c8083010400e403f807e007201dc03b003900c6018801c909b246400e407d80fa007201ec03d00390166426805880132134004480d909a20323dac84d0f6901c644f807090bb227c43e47d7913e1f5a3dec8d90f791e7e46c879e8f3b23643ce482d91b220b23fbc8eb0fed1e664758798900723ac40147db91d61f6a3e9c8eb0fa51ece47587b28ff323f43fc485b91fa233a42cc8fd10f1207647e881c900323f440047d191fa1f4240dc8fb1035201647d8804904b23cc41247b792061eda1dec9030779055e4818156907f240c41f47fd921e1ff23f8c90f0fe11fce42c87f28f9721643e5484590b221123f4c8590fd11fd645487f48f9322a43e4427991be09e20d4c8df03511cc64748730904b239439847fd91c21cc23fdc8e70e6113be44484ee8ff3221427747f7910e13ba1dec85b07791fd642e83bc84f3209413c41a98ff606a23f9c7fd03511fc63fc81a882af1fc40ab47cb8fee055a3e4c7f502ad1f063f9815680e31f2c03847bd8f9201c202cc7c100b11eee3dd80588f3f1ef402c40098f3e00223cec79d00111e663cc80089a0b19046824a9d8b662a72449c6331125186e2e7861a985700546154c418082310268fc0b11a3d340e1908d029a8f14046a34791804a1e42570c5b315c137362e38dcc9ad306c46b44b778b762dda6dcc3311b7130960208c2499a319246684d9b85b2366a68ec6351a392ce63c48b38986317446184ad58b9a2b52160c08d0581032e01180ca83a700940e940e7806a039a0f6c03703d907be01b81ee882700e42094415807210521f3c02707cd2b5e2e88ad6808f0084023404580420112269c08f09a5012601080489bc3197c68744a7812e129a694c54d1a512f160208bc498f31e2463c4c2d805e30b266dc65519b530a60178c28885f01042174429808210a2216c041085910ae020842a87fb00bc1fe40518076014226cc09709b1035601580d481b300ac06c40db8056036a164c095059106660498198809b00ec026404f8076013a56ec26715b92b360208acc81f700f407d43f9805e0fe206ec02b01b9078e01681e2832f024c0cb4205807e08121ffc02f07fd)))) (q (q (ReplayFast.packedGroup 6 0xb342b083350ede1db41ad88b70afe0bbc19c833706f2030409680630fde1fac41089170f56244c68381bf074e0e9404582bd0412084453a8247193a25e44be85c50c8e2b6a760c6bf12813afe2a4846c961f0cbc5874ebd89c21704412406f8b32278c03783150ea6153418c89c480df265c495859913c613e469d8aa10afe15f4166833500de1b3c3bb835d1d72271475dc0c71bb62e241774eb989f2153429d853901de03ac0a28575098a0f1c2468de90d763ade2ea82510d1d01be4cb892b0b32278c27c8d3b154209942cf8961132a15841c3806f0ef10d8e48b87ab122220fc489883506ba0e1c4b089950ac22bfc75a836300dd3ad61ae8eb3831a0e9a1b1c363059a09a41c3833680df244c41a8ea7122e1eac488883f059a0e1c1ae8e07074a0ce4177806f105b027409687ef105a0b02758c4dd10493abe2bf8a829d4f0b341b28e3981920bba703c9170f56244441f8913106a0b341c3835d06720cdc17783a5013a04b41498e0694c3028471c8a611d4e297a756c015002200fa744c9ef1d12296a755c2ef029e0ce2754c679092619f2753c9ef14b615847444e5b8c0a18040d58e5a9d4b1fac40e8247067a02740964ea18b8a1ab47504ea38b8a3a8632286029d130c7c4de8989144a0e1c72185990ef228cc25e859f1b321cfc31c864314a2304c50a4a619d1229847508a229d0b073c2d98d1d0dba3a1271bc5b50db238da750c9e1063e25b44d0859f0b3a3a6e3a08d9991de23e45c3883f0f560b341c3835d1d41298674d83171d3615e43b8876d051a0d6c27988ad066a366461d856d00be01dc4dd8a6115da149c4d786b519012bb60e7863f15da2bfa74fc1cf0bd93a6e2bc84f3115a265c69d4e39814238e451289ef14be166451985451cea3a6c32c8a489d371d4c1c3895906ba2e1c4278ddb065e2762721c9170f56244441f8913106a0b341c3835d1c8538e671c8e8993863a745134e39859a158474d89a3126a27844d0896d0b3e16742cc8a1909f234ec2be8aa11d3e3a2450e86cb070e0d747518e390ef221444278835107e0bbc19c8337013a053c3e2c29f0f893a8e1ae82cd1226244448b8835107e1eac750c2ef06720e946ed83a7013a053415e80cb0fa61f1a74fc315063a1d4c2a689ca9d13268c49a8599143213e469d8aa10afe15f4744885112262a0c71cc76f06b60a141c38ddb0ef2272c367854d0ed61c9471c85389a771dc43b68d3b0add390604e8e409d373a6c74ec5790eda13cc4568d989d3715e43b8876d051a0cd402d83789d1f2d9c19c4c4d989a1d02709c6d90ef12d9e4228916877715345a640a1859a028470083bb12a626344e089f114be289c52084df16ce297418f874111de2ca45c387b70a0e16c47098a4b1d1e31ba74ac4950b5d3a3e1e981bf0d7e181a709c1cf1c212d9e51384df13e20b347098a4b1d2e276c18e80c7165e316c0df888b112a1ff43f485b116ce152450b80430206037c32c86051586392627d8e1d877e1502709c2cd039e3a3c4ed854d0e9e256441887fd0b66384a1ddc2cd0142380473b83bb063e164c2cf859d143624ec4ba89a9147e387451b874111de23b45948b87164239243e38e950f6e141c28483b501821e640d08c6e9d330c7c729c2cd1ca53a5650d8975127613842718799038231ba70ec31f0e8223bc5c38b810e760b340e7863f1c3a3a461788e8d8e5614142f443bb877610562c98a3e87770b342958e8d0b26167c2ce8a1b127625d44d48a3d1d2228dc7248a750f8e1f0c3ed88691d2e273c18e80c71d2a3a3c62d81cb1116224444a87fd10e22d04177836518ce2d9c2a48a0b00860f7c2688441087618ec1dd84149d2b16742cf859309b61cac27084e31d293a5e2a68b669d2b25d449d879503820b34295831d018e0bc474a88390a922df4505804301ce040a724c38d0ef21b3c36c8e4914753a564d4897512761d3c29d85390c5e197c32380df0806282c51c80431cce184c08187e911813a4e0e081cb19153a462c982cd1d2239e44e74e91839e0c7406382f110722cd428783e30ed6282a747c31d165f031c5978c5a9d1b3a342c98a3c9d1b244c2c98a1b1d1628dc32c89a912ea24ec41a888f059a1d3c3a8854d0a920c544e78a0b018e0bc417781c103960d9462d850f1d0e0f7c6334e8b92263a2641a89589d0f13842718a8e9cfb19045724e798a9a3862737c4ed0f31028673780a11c0239e473e8e311cfd3a162f48a7509321ee2741c7c70fb6039a740c6a900b2235273ece7d1cff164c51b4e7d8b2628f42a28753070e25641ae8b87109e376c19789ce9cf715145a64e799cde39de2c989e49ceb15143a74e73936225f44034e718c862832737c0a11c02292c4f88959062e20e45a08b7d11f239c452e854515be1d3c06f8e6e9ce337dc39f4e6f8cca1d4c4f88a17062a0cbc4ed8e6d808631da730c9191c970cbc4ed4e138c9a294a6afce1311dd26ae278893d8a8e06a6078853a8143393c70081a90b26167c2ce893d13ca26ac51f8a3d063e392c51d80a11826150c51c86390da216ec39f88f5156a357c30640a1927a26ac7258a3b063e282c321874111de23d447b8b87156a2df40508e61147102865c382cd135225d449d86d10b76327430687b703d2079c20184070f8e1e64050809f1aba0bc42a3820b0206273a0d4ce4f1c02) (q (ReplayFast.packedGroup 6 0x67c77847ff862e1ffa77dc0c905e51ffe4478f030b3e1de414f8599106a0b3457f8ea71ca60bbc0e080c71dfa3b8477f42e98b3a167c5eb890516e620d44478561059a0d9c77d899512c227b43e18a750e821ffc3f58f03025a0ba402980c90bb20bcc0cf81d29df7158477d4f05859a3a9c17780c102593bee5eb8905106a223c16683670f9a3bec18f8985137229d43f58f03025a0324179850903823bc2781c4e30182142277dcbd7120a223c3e68b73106a0b341b3874115fe3a9c72982ef130a26e40e080c11df53c062d98d049dff25c44d28efa9dfb26444ae8efb8b3a3ba277cc7710ede1b2c55040bf8f8629d47788c4d0a0e0f941ee8c67017e1e5277bc3e308793bd63278b989dbb152c0d44a61839a1f0c53a8a611de23132530c0c50176319c1b18794814316e42db879480df0b340508a6100de27bc52f8edd13b20c741c38eba9de7316c778c4e109c61e52777c839166a20dc5558ece9ddb0f4c3024eeb8b8e180a774c7c30f8e1e641b18c669dcf06cc12e4edd93de0c5c4f785611dba3b8c52d4ee58b3228ca771c59914663b8627c8edf8a9a06a276ec9bd13121d044778b87070e3b067608c6e80df298403780a0829b03240608c670f762a3c3d981e7008e0862037c06f13e20c5c0a64ebb86ba3aea76cc9591495384626e8a34829b27c40a68a5d059a384451a8ed913b6031c1ae82ef10722cd466b4ed993e2053452e832f0ea61d442aa8a171db2073c32c8a4a9db30d7457f883710722aac59a86591d9e292a708c2cd06ba39e44ed80c7032a0bbc41c8b7d18361dac50b414d938226344a982cd0ac20c7c3a088ef11f22ca45c3883f0f563a9c729835d18de0bbc0e080c11c22053475a8ed7825a0ce20a6c31f0e8223bc5c389c1131a254c63781c11ca63a9c1c18385029a3abc2cb8a349c231fb43f7879906c61e7a0a6c31f0e8223bc5c382cd138226344a98e1114960d7417780c713b631bc0e08e531d4e23d44388383070a3abc078814c9b2303c476b854b14a614f431c8403082e381c39c83130b623642703c2d905b623820a6c4f9018e276c0df89c3138226344aa84b5097614ec69d854b1542285c3658643042610e470387b680df01bc0a68ed9063627b276dc0f11dad0ba64f38321138a16644f184f901e214ec2a589df0c7a0f8c39e88ef17022ca4283850f0e560ba45724ed9862e053276bc54b083e14f276ac201084e3ab2768c089011a0872767c3e30c82141c3958ae49d9b0a6415182169d5f1d044778b291d5d3b063a088ed164216742cf877911de2e1c753883f1652070401282cd07b23b042708507076a1eda760c79d0f321fbc3e3812d053e0cfa757c7c30f8e319c1b183d90f3138465c38b81059a073c31f8e911c210f6627180c118990d8e27083d90a0d053603783630b320b341c3835d1d76053434b8eaf15da256447d89d7146220c452784f901e220f42a08339084a109c09086af0d8a3302757c3351d5d3ae65b988409d5f3abc02d805d0d023b020a6c2cd070e0d7475d856100de0d8c1dd87790d9e16642ce859f1d722bfc4188b41170e20f447c884f06720cdc1d383a50242053414f808b05760afc3a0894b130a275c51887250f8613e4633857501e2123c25f8c1109b13ae62b0806f06c6167c2ce8599070e0eec3bc81cb037e0cd43b7876d168a15fc67f82cd070e0d7475d8ecd168223e43a08eb913ad3b36166838706ba3aec2b08ea705de030475c8ec793ae26444ae874111de20fc19c87c5066d3ae60e786cf06ba0e1c1668eb910622d0441e88f906721d040908a47146213e439087250aea196c25f84d89d7307040e786cf06ba0e1c16685611d4e0bbc0608e931082214419c8337074e04b414f808b0fde20843de824712f21b44390864512f93a4e0e7888f0fce2dcc3a089851372291c51884f901e2150429d84030a96284c10988251c37141c703c5b107a6181a109c0251d261414268843b042610e21ddc913106a394c75382cd1612245c3d58911107e2dcc1c3835d1d6a0e9419c833715fe0bbc15e8211033e030439e812d130a1fb43f7879910423af41234363859a15844ca896113da0e1c1ae83630e821de4477859f0b3a2e1c41f8ea705de0ce419b80c10f8901be0378317077531b64c98d29134d0eee0378e071d9a0b3419a8ecf0b321ddc75c8c6d1d5e210442883bb0ee20d6c57f83391072048459a856f09b613e470d43bb9d5e1a5c166857f06ba376c47d8a831272249c1dd89449d730cd476786cf059a1dbc3b6835b168a15fc57f837910622e1c142827f107a213c19c81211d8e3b446ed8eb89da717343474ed18e421c94326866509b212fc2ba869109b61c243fe4e278a92389a766c1cf066a16647678eaf1d993b3e02d805d116e3b061bc87709d5f1afc7608a2b09f23abc69d4ecd866a1dbc3b68b450afe0de43b782850eda15fc45b835b0eee16640e786cf066a3b3c5c3884f1bb63b32767c76f050a1db42bf88b706b6073c36782cd066a0bbc0638ecd9d723b1e32c87209d73018c5158eb913a1381e7038ec71ab53b2e2da8a2e9d930f8c2874ec7922631b641a8c6c9c0f381c6ad4ec58a9a249a761c1e51939381e037859d0b3e0e1c48988351d4e073c2b08ec3122e1eac1ae83a70116381c35f89789d87244c41a8ea7122220fc0e581c1039e) (ReplayFast.packedGroup 6 0xc741ae8f471d8e21444278835107e1e5c1778f1b066d3d4e000878d00051eb66488d991875000600180010eb61e3a1ddc6ad0c01000600087ad13da0c5c1dd4e658c0e1f5e487869287771f5c1dd8e649ea31c2c30143bb80021f5c3d68a2313da15841dd4f4f8a023d1616d87388faf000428185930fae3d127a6c40316913d2e32285c519f93d2652a85b5148d3d1e1c38f4386ba376a3ebc00112262dcc7a38c630a063d0c4f289170f56244441f8913106a0b3418d838706ba31bc19c8337074a0bbc136812702560a4c16080cb0fae20ba7a1cf4300013d1e2b0850300021eb47a2c9ed1c870c5c7214f4392262dcc70b4f4185b23cfe2ea87389e0b0b6455f4ed3808610f26ccc15b014e0352000c0010b26366452d8a3d0af230ec09083871d563b1e166835d1bb60ce4744c83f109d36662c980010a063a2476383210e8223bc41f859300020b346cc89e50af230ec09083871d25366676383210e8223bc2ce859f0b26000428183871da625d44d48d989da720fc16685791876048474948ad89e615e445685210a4630ec2b680b702b6029c0a283c1093a0bbc040807306b6123435d87729d8f00042cc8f171d8e26444d589a49d8f1664763895d135625c2763c31f1c2e16742cf85031b313b063248b9897f703c45fd81a88f8b0b341778339066e03040ba87c480030004732c59312ea26a44f28a1b147a0e1c7324ebb8d6a1dca749c35d0671399618f8e1711de2e1c760400180020b3474989ed13c20c8463180c711de2e1c7324e9b8d6a181a749c59d0b3e0c7474989a112da288c6cc8c628f2f0b341b287969d270c741c38b8b859a3aea452c08f011602242d781070fc62292000c00113da27844b08929132a0b342cf859d070e1de418d835d07b21d044778b29170e20fc6378ea7066e067c134829f1dd1208611d868e8003167c2ce8001134225b4511831f1d35000600183870ef20004047808b137216bc5c58e168ecf13e40d44001800220d43b383171d4d1d9e0008b731c2e275c52d88350b320b341ae831712b22bfc1778a47037e1afc74940018d9e1664166884100020d9479e83370672296c4eb8a310476048427c80f10ade15d429d85410ece15f41e384c50a9610ac769848c800316742cf8561059a00044eb831f07b20d74763400190a221042cc859d0b3e1584166835d062e0e941d3833706720af415f85ad0002261453a87eb025a3c145968f02800315841ec8e17025a23bc47a87ef170e21c455a88210f7a2bfc01c8001006600dc4b88211048e10fc64e89691cee25f279ec31f0e822adc753438f871e0e3453a4409899e102421f4f3b8d4a23f279cc3871c9d3cde194874086770cdc19d82d502593cd603789109dfb126c26c4e7789f23b6a727c36119750ba63a0817791de01be5a98b62800701bc00182e913e23bf4513817713e23bf45138bd7120a2dcc41a896314961d047278a5c85d3000c73b831700060ba473b4f319cea380274bc5c5175d0ba6001806f070e164c69f8741147a3ccc2c989a912ea19d44b18a3705d23c744e742e98b26166474b8a2882e713c4292400385d2000c4f88a2702e605de18f831d02ee29720b9c2e9000601bc0b98f309e672d044858bd69e63352452e836717ae242c3d58ddb144e05de71689da82e70ba40018a2709e627c42b082cd00de0d9c6a48a5d17ae241447f8909106a1f9c41e88a705de258c5258e2d13b605dc78f82cd106a0bbc4ed80b913e22bfc0e08e53138226344a981730f7e3c1c19e8823053a091c2e0882509ce393451a4177816e289c0bb854f142e2a8e2688d5282ef14941e983f5142e010c2688aa282df05dc0b781048877133c204843a9e5f05ec2cb8a7495472a8c2204f2d8b6618d42f4417382e63bfa795c7eb02593c9641a88409e472cf4177400385d215840378387000627847928f229e53154c3a94f2780262222792c3150b32278c7928b4f13d93c961908f179e2e2712791c67512c2265416683670b3e16745eb890511fe20d441e8b2105de0ce419b8779013a1f12001c31700053c8604e80ca9e27004c4724eab9e26275a001c0030ceb0b341b38eaa80071584166836717ae241447f87e3106a20f45908aff1ca60bbc19c83370b321de40e0809d053e167c09687ed0fde1f4c3ed88210196039c1238675104a1fdc0018f1d011602240824eab9b8a241447f8835107a3aaa78fcdc5175a370a78ec59d0b3e0b341b38bd7120a23fc41a883d16420bbc19c83370ef23c6e05c87c49c5738ac0654f19863e352278bc5991356278a78ac6d1149d3c4e2cc89ab14613c462a2855313992e4e01180211726040a787c9cb1dc22862786c3f50c113c2e078811a9e130fd42904f0795fe394c0e08a869dff0b3472982ef0f3e02743f7812c85d301bc17489f11dfb0c5c5eb890516e620d444789c1131a254c16683670e822bfc7538e5305de258c52e81bf038203040638a4b13b63a5c51a84dd18a220941e983b50b621814547865f18ce1ffe1ef8a1685d301bc1c382e8834f0b3448288ff106a209441e8339066e069c33a824700a6072c09680c105e50ba6166836717ae23fc41e8b2106720cdc3bc829f05d22f5c47f8b210b3a167c3bc8367059a20f419b829f0672241441a888f0ac21f3478187ff132a25843de8a750fde04b406482f30a12))) (q (ReplayFast.packedGroup 6 0x3ec618c88ce92a33ccc4a84f87920a2f5a4a8c73511e225047d08d55126a0b2c007800d00163e1c06389270a9a1d54198888906de25427c3c2cb1f0d3ebe16b88869f5b196478089409f570bdc3c04fa19f4224e27d4c11f023605f40cb4fa7839e22227d2c39d01093e8e37880849f43003c006800b0b32163c4aa88850f161cdc007806515962f6c3c086f30de212340428f9f830615d2780c00f001a002c32686670cca22a44448f0112613e760648f9b87ca0f745434f998ffa23fa6aac7370a8a298a35cc1d11aa91ade35c86b700d92276298889d0c253e5e332846c9f2b0f24260842e8823103c2088a7697d31dbc3b6860302ce2fa244cc5310f6e22627c9c4df18b53e464128f8f920a1d7a7c6c6ad0e3d3e2e1df842e9f130b041d64f8786de0bba7c2c35304fe0d6214dc29b034609127c1c36f062e073c7c0c8af106a3dfe2f38f7d8e5a0bb27bdc39706a13de624883e6950b07245424d8d8b9a36321b8c3710d4a1d7a7bbc5b9059e1eda7bac0390f723dba7b9c3671ee30bbc59685089edf12ec7b6c17b14e93dae0fd832d04693da605c82d105dd3d9e1b78319106a22bc17a82ed018602e439682cf0bce17a435186a507ae2a1a6f5c7351bd53d9631f873e9ec70fc47214f618026005401e4f5f863e2bb27aec6e30c4d3d6e27387949eaf00ac01785289e7b2c9c7964f1d87ee319278bc08f011211044ce4f0f8b4628aa77fc0a501a93bee13483369db3031c6318ab7956e0bba134c19f04d2091a768cce30e813b1e06381029d83210448983370ce61de2095c8451215049e095812701951cc659a873098930c646244ea5888e0efc1fd4e97965a142a3fdcaab0ff53986019803712f2392e0e7821896b71b245ad4e1b9da2073c4d64e17807200d42984dc7859a0d9477d4a919522319a6c8c5c51d8134ae326875499fb0c8c79c420d874e08341d4436986d21d82605c323115b06541d547ff89a216ba3ecc4f91db916fe2df81e70c1d0ed61e0849d07f5083e6cc852680a3192474b4003800227c4001831713e2014452580bd9e66258a028cf3313e23c6452e8051144e2f5c48282cd06ce27c47ab89db15d206fc3ec888f059a0bbc0608ea7138226344a98507104a0f4c2d883b50c0a3c1c32f87fe80a327c478c8a5d15d206fc1b382cd05de02dc05e8a170a0627044c689530cb201442a98c1913b6163c2cd85971b86065410784d117ae16b669585ae841f394c77f8a7507063b1a028cf5915d206fc1b382cd05de02dc05e8a1713e227044c689530a4a2f5c1e9890512161f9c3d58051057a0844107843d088212ec2d684d1074e0e1453a8e531c961d5205ec54f0cbe0fd46058604800700040018a5f0f1a02f23ecc4dd09be28d47708a4080a327c44e18919075a39844ed8189023e069c0284405832a032a109c383100d02f600089f114ba385c4778b871db2000452f89f114ba02f470b88f5156a21c4477883f170e2ca45138f3d11da0c7c16680030d7e0d746378f5705de06fc4ed87d9080a1afc0df876906ba289c4e189c1131a255416684db09ba137c51a8a41154222b42e485cb11c203ac2a0853b0806152c10948ad8c0e180c38e865b051e30b411d83c1067a04842ba43bd8b8e371c1de47d9944e06fc35f82cd080a03040e0835d138226344a982cd09b6137426f84e1146a29043cc856f02420ce41c08383070a1f1c6c884bb0427084c50b44059c361ff21dec5c70c0e180c385865b14da0fe205ec00113e2297418f8a5f00060d745768a4b0e8223bc47b88f9170e2df43d587d913b626ac4ed8f5906ba0b3418f8b8705de02dc63781c1037e3a6441f86bf0a06270c4e0898d12a6255419a8e01146a15842bc88ad0ada15bc29387730aa211bc24e812102ba0f4c50b806d04fe33f452c83391d4a0e0c05e8f2f0f2a101427385c1077933f64e189550b8e2a6c3858cfc9d4b04842cd833506720e0c79787d11d4a032c3378099190202040a247d986ba0b344f88a5d063e0bbc05b8c6f038226344a9833501fa06546ed891901720ccc1c08385041e041406f8f0f0a56039c18687d91c0e0ebc3ca4f0f9eb238042bc88ad0a4e0fd42ae4e4389e2150c29041a78aaa2472000c001034e390c4f083870b2616644f289e317163b844e24e43834e390c1c38f171dc70c64452ce4f0ceb1e8c42741a79c860d9c00082cd0cea0e1c2c988a51e3a2f5c47f883d16420ce42cc8b6f0ef205d47718f0f034d3c7645285931c83166472048a586ce0b3478e88a49dc725d44ae8ee112e1069e16688ff107a0cdc14f8339120a20d477180710f7a29d441187ef034e138c778812d03823bea78fc6030c0e197c1fc4f1d9e663d5a452c31d114a0b3478f859312da3c727abc31d18913c3e4d489911dc22692720cf0f14352eb65d682ee914b268406388a48ceb390c1b382cd0a06164c2cf83871eae0c5c33a8bd7120a23fc41a883d05de390419c4f579eae2f5a7acc4f109e638027abc31d12161eac7274f5587ea1492771c023004a0bca5c5c3191715390e721800300021e344f74e438002000c721878d144a0e1c18b8b8b13b2164c7718a3e9ea7194c5cc495b8aaa256a78dc54914f1390e7218f530829394e18e87971ca61ee2721c5030ac20e1c7a98e430b3228cc78d89ab13b13c6e2cf8b6f0ef226f44c48561059a) (q (ReplayFast.packedGroup 6 0x40bc814866b115222744985033801a002c0078fb09e1715347855031862a01840158029062e24ac8189032a06f0c54478830d01e240d62cc8938a06700a401686670469227605189410c6616cc478830d0616037c07881e512721374206889ca0630c2408a817f032d40ae006800b001e40ac18b8888a0570c6c4a68667062a40aa817c315205b1e2c3a8502b801e003400587510f1a400a814c029005a3dae32a8f6a9fc70c540518941005200b464f89451fc6028c4a08fe58c7e1cf27dac02b00520e041848fb507513f8e495865103f608d27ecc4dd0a613f2637d87849f830c242a049518f0a1c2c3c040a3805e00b4051894d12a21afc45e4d8b8566081263bc00f001a002c63b804311b2153c49a8c99832a362a4a8c95112aa002c006800f11ce028c4a688f100c60184017802d117a19641bf86970d5a181460e8a7b129216c4454890711fe1b444648b211ab619e43bc8fe3110d2546051894d0f161e041cf89511595028e017802d01463f925b8cb53109d028e007800d00163f64444831f1f9200bc01680a30c0e1a5c35f88e718be1cfa051c00f001a002c7ec8889063e3f243a288f90f5623bc41f8b8716a6171c4a485b11242246c00f8c99127240a44aa8fc107020e5c1ce839f125e02141ae8c6f059a0ce4258833716e20e940e087b7014605b414984e714ed40a64768b2111ea2ad447785c7129216c4007800d00163f644448fc91242246c00f86d10ef232ac64e838b0a5a12ec2078e67204f0b443db4fc1801e003400587810f123f04812c36f11cd408e10283129f83003c006800b0f121d844734c9991de2d4c007800d0016222418f8c990d9e1b444aa8fc10efe1e248014fc1907e2d4c007800d00160e041cb839d073e24bc042835d059a0cdc55e86731f814086478901e993323d455a800f001a002c444873b11e2183c0f28c99203f0c2c189901981e20cca64cc8f90f5623b459088ef170e0e043bc8955072e24bc1ae8c9918dd243648685309fb30c6c007800b001a40641b788e70d7e3f6280cd0190d2e3f6280dc2a1203540760d2819d05d9406e14a83a49d37171c74d5019801e00340058fd90d7e1d944735017832a40562d784b509a5404e1c090118f161e02807c78d1699403626f85089ca30dac728500b86d60bb4136c26d074940263758784a00f0d6c1a9500586da064c5b8500397ae239a0b9c54702e5400612c83589f9f151c7e748039006074a7ffc38115813ff625d860c9ff70dbc1d24ff984be0d5a71cc36d1c712dc63a08b71074d3fde41382c08bb7176c39f4ff58b6622a27f9c6550ea93fc63ca8f6e9fdf08d44954fed86de031c7ab4feb85620d62595c0c7165631727abcf3305dd32960638ca480cb0184017802b00ca14947ab84f30b153a5e0e786411d2d2eb65d6875e9fd33bc453a4fe78dae1f0a7f2c9450c8a30727e4c02f005a18bc31c8fc89fc708ec629485f90be1ebc02380c707cd3f86351875c9fbf1d047eecce30a613f6e1758e8c9fb300bc016865d0c113f5e017802b0af23f5627985269fa723a47e8c5451f9f13c45314fcd876611e27b9c4df1ee53f2e2a0854308553f2660e89449ee7031c7b94fc78ffa23b27e2c3810f093ad61c28eb49f870eac0a983a49f7b3ef41d3815119ad3ef60aa8cd69f77152c29d4fb783923bc21a1c34304b93ebe1b387649f5707441b582ec91e3002c006800f1f5e3eac49a88f112aa0d747db4fab91e23eea780c2590d1d23c6780800b001a003c3c488e711e231844724fa38af2149a780cf011f563e8c4aa82f70efd3e8e007800d00161cd4017802d1f7a23bc5a98fa31282181c34b86bf1f831d744734fa39e023ef44778b87001e003400588f111ca0c5416582d7125e3e8c1ae8959126a24ac76c832b124d3ef678083151f793eae78083151f7a003c006800b1f56255436788ed1642356c7d74fab9f563c027dfc6e31de93ef6007800d001623c47d2c74111c93c06007800d00163c044748fa51f7725547d1c00f001a002c7d7800f001a002c47888e506360d743a088ef16a61d847d188e69f4b1e041cf8abb1f493ee637686269e03003c006800b1e023ee2656c63f039e32b439f4fb9801a002c00788f111ca0c6c1658fb91db2233a7dcc00d0016003c7db895511e2239418d800f001a002c47888e5005600a43a088f90f563eec7dc81149f7706241d383810f013ee618287809f6f0b5c4978387001e003400588f111ca0c6c16589211236007c3a088ef11da23e45948b87107e2c843d582ef05da3a9c19b83390ef22dbc1d280c1033e09b414f81751dd13ed60c481149f471cdc017802b001e003400585270af23e862c988849ddf06541d388511d8b2dcc63149518de63e8a478c00f001a002c4a888e70f1a23c26aac5b70b722a3a652c1cf1dde0bc2478c00b001a003c7d08d55126a1cd476288f10e9e1d444a085490a9a0c5449888cf07c6031c6528fb5065a24aa7dac9310596073c60f8e9787c62b94178872b1d2d3b167d08d55126a002c006800f05963b147d68f0186ba3eba762cfa1062a0c64762875292a30dbc7d08d55126a3edc4a08fb512a20b2c7804fb78cb225427dacfb5062a3e8418c89271e1700ac0148f0a9f6b25447d0800f001a002c2a688cf063a3ece333892a92a33e84007800d0016254418a87550a9a) (ReplayFast.packedGroup 6 0x16cc0158fb1065e239464f8cad039e23bc7968ae5170e217a6d9c2bf039a085a338c92f127213740518941001e003400588890c6a16cc64f88f5156a23b45ea8afb11de2e0447b8fb11242246c00f853115c2183407180e103d2399c53a83dd0fea21642f284930ce211ea64cc635081a0f8c769492f925e13e4007800d001622240158fb11b6625341978fd1119e24d40ca80c715da1f8464c8c1b11b2152429d4db381462504007800d001622240e786350b6600ac7d8873b193e32b419988ef11ea3f3c5c08b29170e205449a8f2d1d9e217e576849907ba217c0858fa895db028c4a081cf17022e1c68e8f2d05ea0bc413b836d207d24be6d9892f06ba003c006800b111222146d9892f014625042d98fb101462504007800d001625641668aed10621ff44a684df1fa541061ae82cd11f536ce005800f001a22146d983972047164c4aa500798be327a6d9c00b00c2182c8118147001e003444280a31282222431a802b1f6236cc41c8b87166a23bc3a2894d065e3f444678f93126936ce007800d001622240158fb10146250447881cf1b660cbc7e888cf126a031c80382f4a07f028c4a08921003e1264810c3dd0216319a6d9c60b11e200348108db30409408e478800d00fe03e48115037870e3c2a819c0f906253f8e1b980c305e93ed60e78e970e5a2b927d9c6af11cd3c2e368877899c7028c4a081cf001e00340058e9f0bd23cb434b85b10b6a251446f86e31b1a189c20181e50872085c26682bb0e450d8e1eb85b70bd1042e48d801f05a20b3c547402b805624bc006800b001e0d741668f0b11ca028c4a08fe3126a3ec4478810b11b2338c1b19037061a0c2c4778b8712b20bbc49580c703ee3ecc4934363925e0034005800f06ba0d8c78588e5014625047d88029005a0e043a08f5f11f224ac3d5823905760e92671c363001e00340058f0b11ca3f8c49a8fb1005e00a426a84670806106c20e8939115213743a08ce3206500ae1b1802f0052003c006800b0056007408588d91f6a227426a841b08cd3ed6007800d00163c2c4728fe3126a3ec44789037061a23dc5be8c98913b0e541c9808482170d8c007800d00163c2c4728fe3126a3ec40518941005200b431e83e30e8a23bc47c8b8116521eac767892b046a07ec11c88a9057616cc5728bc1018e0bac4938fb5113900ae006800b001e00b41b18f0b11ca3f8c49a8fb1005213743a088ef11da2e045948bd5005624c4767892b046a07ec454840d206500ae7f18935001e00340058f0b11ca3ec43a088ed17aa13741b188f10056100c298903301be2514186830f040610741ca8084805714ac017802b0052119c23484d50ab6042c08a80ed0b3202144aa90358de60e4c3c250339f62028c4a088f10a622b845f1c0df17c5404e0f282349933003c006800b01be03c464c88ce9f6703b40424fad8d9e1a3a1b1cfb1001e00340058f0b11ca18bc3a288f510e220544778b8716522e0405189411fc624d448d801f1f5a24ac3348651126222a41f185b30bca2b9413a81c91782030406380c91f66125c1b18441151e1ebc0224fb39242246c00f87b918ce1ec45478045080e10f27d6c62f01462504490891b001e003400f800b039e3b3c46c864f1152347479683e507ba3ea416882cf151e1e6442f82f506d60db43dd485f814625041ee83e5039e248448d801f018e217c0a6827104393ea60518941039e248448d801f05e23944063814c9d9f028c4a081cf1d9d3c2e006800b001e028c4a08fe3126a3ec47d989552026249c7858fa90aaa24e449883e31f5a239c817cc512057223c7c34fad926a1e1c3a8902b125e0b341ae8faca0571e1c3d450139f662554006800b001e3f8c49a8fb111e2031c0ca9013061a037c08087e116523fbc47387870f01404e1c08397171624ba7d9c00d0016003c7f1893511e2404c3a987512056233c817830d061e3ecc46c866b0ca6362a7d9c0a312820654063903318363eca819c0c70fc22ca4764502f832a031c05189411f62003c006800b01be04043f08b290b3200742a48ec9126140ae7859034a027002c006800f20261e344735013801a002c0078fe3126a3ec45eb8905111e166400e8f0b119e3fbe7f6872f18b53f8e7f18fef20262552600c0df1801404e7e890349fdf003c005800d1fc640ac4678fd1127240f41b78bd712161eac8098dda9fc7003c005800d11ca40bc4678fef20663f8c49c503d91ce40e67eb858f110940ce006800b001e3ec4051894111e20c3418783812076239c1b78ddb10a22dcc3a28c9f0c7e25140fd892a9fdf003c005800d205e233c7d880a3128200a40169033003a40e41c083092076239c1b78ddb10a22dcc3a2862f0c7e3fba81dc38109e23ec40518941001e00340058fd714c622142a189310c7a1d1447c85930f5625547a18397110d40e6005800f001a40dc69f88e71fae22142c98ac112a940de7d880a3128223c43a28c9f0c7e25146ce892aa0670034005800f1fc73ec47f150319fae400a817c00d0016003c7d88fa90a8e24e47f1c58f110a3f5c6a488e6821723c4030810b032e05fc1864fa980c200ac0148fa89f63003c006800b1fc623a47d8831b11c93ec618a800f001a002c7d8902b80c200ac01485531f513f8e815890516e63f8c4a6903320620c54007800d001640dc18b89551256))))) (q (q (q (ReplayFast.packedGroup 6 0x18e2d9808500c6028c070406395c623f403140e19cce29d410b82710f71028e0f48ecd0c1d02160e6806383862a1a030c00b007e00f416582cd14e6221a015c1c9059e0bc2014cbeb0a15007e0638b32801f0cb43338758801b3ccc574400b81462504007800d00163ec40158029124e0cbc19588e51112073c31f874511de042c00f89490b6a32b434c869d11ce01844748fd71f9e3802030cb81014625042f48a631d1a032481f87b6803f002c007800d014625040158029124e0cac44481cf065e23947d8863f0e8a23bc5c38c6f110e2d4c07089450b9a007c17e889d0dee18b42628670803f002c007800d014625040158029124e0cac44481cf065e23947d8863f0e8a23bc5c38c6f110e2d4c5c080e1128a23c403180611026007c34b8dd10df202140a0885f06a623a47eb837e8df3173437c8f0090bf03844a28029124e003c005800d1f6200ac19788e50146250419588890c7e1d144778b2917023b3c46c8e771272042c2cc8954803f028c4a0863f039e248448d800f001a007c0058a7b0bce17b4473872d0b7216dc7eb8e5105da0bc449a836d07ca2a42409c00b001e0034442810b204519c6346869714f63eca085c00b001e00340518941005600a4493832b1112073c19788e51f6218fc3a288ef170e31bc44380e1128a01961cb9008805f2d5c3a2402981c22514409802f10a20dac014800f001a002c814810a805f2dcc005800f001a00bc47480fd1f6201944738fd7110a1d04338894c9027002c007800d005e23a407e80e1128a3ec403288e710be22bc3f188130fce2dcc7d2800b001e0034474819501462504007800d001640a444481cf1fa224e4490891b003e1934807854f18ee24c460f80e30086306c67184090432087406183e1052a201a42fcc53178100a6629800f001a002c42f835b06ba00a44434e978702376a629c00b001e003401788e901fa019462988e69933060407d4c538016003c00688e911e203844a285cd0e7213c481c89389783002c007800d005e23a407e806511ce3f5c4428bc106b60d744438671005303f4428802b06660654014402d8302051a014c0e1128a07ec7d888f100c600a4006802d0ca208cc15d82c50756097c6294bc18016003c006802f11d203f403288e71fae221442f86719fa219c242fc85101fa03844a2802b1f6200a4016833303f6194411982bb1011019607089450056217c032892b920a29ea032c02b01c2251442f8fb1001e00340058b731f4a1d6c0518941001e0034005902911123e0c60f854f00c9217e3ad80a31282003c006800b0d2e1a6446f86e30b9a217c448c6511741217e2e686e300c6003c1998fd10c9a3634313820305921c8c620844b00c900be06380a312823ec4007800d001600bc1b5892f170e213c477885f0217222415f8918805f031c051894101fa00ac7d88921001e003400f800b0216081c0e78333005e224444a8aab16820bc417a872d06b60db41b788e71256028c4a085eb0d2e1e343b7402f9f6203844a280c7021600ac07e8207066600bc5e0850a966719041f18b331f6900be0518941039e003c006800b0e5e1374178801d106e00bc5558e9712612f060518941021600ac07e8207066603844a2800f001a002c1f188d9005e317449c402f8ca600bc014841f0a9211a2576c72f0a11298e05189411242007c5948b8705e20bd4397836d0a1624ae1f2902082173ec4495885f11de23dc5be810a90bf003c006800b00560cb44728fb10e81042e06380a31282248400f8b29170e042c71c8a6317810386005800f001a00ac070832d11ca0cac467885f126a028c4a08fb1040e327c4778b2911ee2df45c380c7125e042c71c8bc101462504490801f14c70f941f187b90f6201245df410b818e028c4a08921003e1cbc28583e507c60f7408587af18ce01240c78106925f0dac0e882f490bf003c006800b10be2214338800b001e003442f8885005603840518941065a239464f88ef16a624bc2c989551582400a497c0a31282003c006800b0056038419688e5193e23e43d5832b119e0e0481d90251bb5217e0518941001e0034005802b01c20cb44728c9f11de2d4c818470d81f214ea297c42b0a810386005800f001a14bc07088e909e6221449786718b1e24e2070c00f001600340158671065e233c49780e1127119c629780a31282003c006800b125e24e44728c9f11ea20544778b810056163c44284f3126a217c199452f801e002c00680a312822224497893914c614bc4728c9f11ea21c47d488ef1702217c4678c9911b2140c2ad802f005216642c789550ce2100c23284690e361c343be452f925e24e4007800b001a00ac19788cf14c603860638fb1032a222457687e10202038407184dd0146250431a85b311722bec0e789211236007c552852f07ba399c3094a63925e24e40518941001e003400588890c6a23a47e98a63039e153c498903d001e002c006802b065e233c05189411242246c00f90439ece3e1a7e9c00b001e0034474892f127222247d880a31282248400f88e5193e23bc5c08b53170e163c4428fd711ce3f4c07e81cf1a3a0dbc35186a505ea0bb46e282d11c553f4e199802a909321241c84fa98146250431a802b1f62003c006800b1022205447a8745129a0cbc46780c715d9217e0518941001e003400588890c6a) (q (ReplayFast.packedGroup 6 0x8bc33481e5133e10ac309840d134e345e07b854099eb17dc4dd85cd19b3401c4d94caf8eb61e6c4d785f7137616c44db84330d32326a3cdc9af0bee26ec3178631136617343cd878f1845310e04b809500be3bbc2f885f50e45187e2fb89bb012e0254048862f0c621c8c235861f13651b3602e805f0b9a17143664bbd8c6e33ba3cdc5cd0b8a1e6a3d2c62f0d0f34fc39e46219106134a2fbc097012201dc6bd8621135e17142e385c90bee267c2a4865f085e119c2fa86868bef18844d785c50b8e196434386971aca26fc6bd85f7134e15142a689a313261d74482888f0f4a270c3c58751062a3fba3d2c05f00ee18844d785c70b92123445b8c548bef18844d78659012e02542fb8cd90e4d17de31089af0b8a26cc20685c70cb21a1c2fb86971aca26fc6bd85b10d9e29ec4828d070c1a185c31d81e517791a1e04b809500ea01dc39187290f161c02310cd7b116e1cd402f85d9188618842a28f7d134e378c2ea85d310fa02943d286870e9a199c35347a580ee01d4039862100be22dc6bd85d91efa378c2ea85d310fa029c2a289a70e661a0c2b98b568d0f025c04a8ed50e45188662185d91af6025c048805f13463d84310899f0a92199467a46218c4235ec2d88687136e10cc6348ae5134e22ac46187a511d626fc34c8c468f4b26dc62189b30bb222dc2d8805d00be1a5c366845f13861b4433b846f18a91a1e3d28d7b0e8e18842d88097012a1a1c65787248f4b310c4d986211af61e944d38c6909ba345c76ac6e51945345e04b80950e461a5c44947a58c4216c404b80950f4a1a1c3918caf8d2e1abc62389be8d0f22dc37286870f251e9662186210b62025c04a807500ee26dc3d28c47137e1e3422f8cae9887176445b807700be17342e7864d0f3612343c9cc55138518862ec8d7b00be1e4c2a7899f1dde18cc31089b28f2718bc2ec8d7b012e024402f8f610c4226cc319899f0a9233d2310c62f0bb235ec2e685d10f26188430f8c431daa265a3c9c097012a017402f8d170f2533d667a83cb08cd3e2e1ad82f49efb1ccc2a78eef0a4d2ef65de89969edb2dc41d34d7b9af622dc3c58f3313853d861e283fe9e671ccc03a807300ee017c2cc89a70a7214ec2c98c550796387c246856f0baa02b443e4c558e663152779c1430ae535ee3a78659135e3bcc4e1874f0c5e22dc39985b1012e025402f8b4d0cce19944d98997133e3bbc29089a307c635ec4df8c470d2e1a9435187250d9e346c332899f0cce265c31788ab11662b9c59a85990b7e18342878c6d080e31fa6bdcef313862d344d9874f0cca267c31788b70e661db46bd8697153a100c2068ef98a72269a779c74f0c5e22dc399805f0cb219944d7899f1dde14844d18ef3137e2d7e5af876c9de716c46238d37812e025434b86991a6d3bbe1e283fa8f4f3bbc4d9845f134e35943d389ae89570f142554eef8dd6345a76ac05d03c22ef2767c095012207ec19582369d5b1ce427b887c955313745544e778d2e1c8a737c31f132d37d63058097012201dc31786371bda267a6f7c5e90e5a0bc26f6c46b1f1611b26f4c3c70d191a261e986889ba319040e78c3d12b1372e3b08905111e2dcc412850905c61d02353c30f1b160c322eec25b0d25068613a82e700b2319c3db88d50bba068435385c1151d36ee256816700d936962758e6e9afb0dd43b74d3b8ee21db41bb894094df137c5374ce3915e20d47be85e8992f19440fc862698ef1a8c64b4c538ef22dbc0b8829914e917b601380250bd930e63138625083208040204c1f9326004c00a8011119d03662368f9508d102ae05580d897d7058c06a4be988ba30b25e0c05d00b635f25dec095012208cc3a6822e96b701d4039807709e62d5e2c78e1e8017002c7b04b4b80162d6a35bc00b0d6d2b6e0058be89543002c69d4a9f80163be254dc00b1da92a4e0058eac9523002c6fa4a87801637ba542c00b1b4901ee005807a9507002c6f64079801601e201ec00b007901f6005807c807f002c01f4a63801637a2020c00b008125ae005896a92ab002c5a5494d80162ef24a4c00b1b9525160058c389283002c541493980162a8249ac00b15b501b6005806c9263002c54d46bb80161aea493c00b153d246e06381950056041c77987b10091217e0b3815f06a9204e00587370e6a00fc020803b10fa217c34b8813124e227c49889350c5222a449c854f11ca18c464f88ef1702246c293846715261c5c3b84939902624e43b889410f1a23924a0c00b102624e43b8885f124e00fc0208735126a18a4454889f11b218cc34b803b193e23bc5c08ae3037e34744448719046524e64098938926b24c4409885f0e6e21f449a87711282117454985269283204c49a87711273249c42f887d127112ae25583fa92731cdc3628a9307f6149a49ac71510bd24c6005885f10fa2a0c005885f0e6e204c29084ab124e0fec29180410076058c3b889310e2a11aa498c71710bd249e35f885e9243154406a491b80161cd401f804107a611742f286291fe9227624e848a868709fc1a1485f801601e44098773152a227442f48f1864e3bba44ec7370ade0d140ae814490bf3e844704813801615e439b803d00821504442858f00391bde13e825c8ce312d47b6447b8b9a18b2085c3e507ba2a12070c57909e61dcc6dd8526810b2bec207847b0fe9) (ReplayFast.packedGroup 6 0x5344df85570e6a1ccc2d880970122017c06b83d3078a3bbc30f8523016e1e4c2e685d5136621f431880a5019e264c190873f11de2e045c385e50bd21a5c0e78773132e0d6c17782cd13361fcc2358af5134e16644e18397044b0c4c112830c8fe706844d78733029a26fc2ab861f0a46035c1e287930baa21f42d885f7137617344d9863107a6033c4c983210e7e23bc5c085e9039e265c02e81e100be3bbc04a80910806111c57081e504651e4e4db8793134e1fcc0d089af0bee26ec02f80d71dde187c04b809108d6107c4d986310806258c55a88f51aad258e0d089af0bee26ec318814d137e16c404b8095195618344e186cf0f121c9a3f9c1a100be035c77785f7137618bc33489970fe62aac47a8e568fe7035c1e981a1135e16c468d479381ae0f4c2fb89bb034226bc0a689bf0aae16c42cc89c316722a5434b8c568c3f017c0d080d71dde0f4c2fb89bb135e05344df85b10a86269c30f84330d16166459c89c28d171cf455c85e88c3f017c0d080d71dde150c4d38ca3029a31e44df40e19c8610ba06bc07300ea01dc0708e1f029a26fc0d085570e66149c4d7852101ae17542e9887d014a3b546a840e1829a26fc0d085570e66149c4d7852101ae17542e9887d019e264c2fb89bb064217344d98c9f11f21eac4778b87014e1cd42b986830d1603843b982cd06b6266c74b8358886b15e421a41a18b8a171c0a689bf0342025c04a807500ee1afc39187290f121c020d0c5f7137617144d985c7136e05344df85b1012e025431785ef0e7a23d455a865b133e0684340840d0c1a32ac36789c30f121c920d0c05f00ee171c2e4848d029a26fc54a8792829b053430f81a100be016c3ad858c8c3f182c2e288968343053421a85f7137601dc02f89b3034226bc2e385c90b9621f46a3899b0c3e267c31b86cd82ee1cf230fc14d0d0214ac03b89b3034226bc2e4842f012e02441fa865b08cd06862fb89bb029a1a042cc8c9f138623bc5a981a10eb90b860a18356834305346a18d36829b05342fb89bb0eb61ccc02f82e1134614843f989af1dde068431889b30d9a187a0d0c5f71376300c02f8733029a0b844d185210fe63bbc4d783c507a606842d885e90bca1a644db85cd0baa21f4052853b190a331a3f9c7330a420f142fb89bb00ee171478489b3085635bc6ae873d134e23d455a896285c3068405b814d0bee26ec399807500e601dc02f82e10b8a171c2e485cb136621f424680a50ada14ec70f8df50fe64032170c14d0a06068405b85f71376017c4d78f6119ce0b8428487f396522ffa170c1a10a061ccc03a807300ee137c70f8db70add06862fb89bb05c2264c19381a08d131a642f341a185c2264c0a687330a46268c2fb89bb0d12269c26e81a08f370f8c4cf46898bee26ec59d814d0e6614e41e5853b05c2264c29189a300ea01cc03b8b2916a61a2443e80ad0ade3e4c70f42e1812605343998523134617dc4dd8091023e045c18a80df01d22b244d9874111de2d4c17089a70a720f2c43e86898b9617546cb89ae85c317dc4dd874111de2ca426e8fdf0d1231420a6c5f713761ccc03a807300ee017c0a685c70b92172c246887d0ada387c3f989a70f36264c17089a3019e149c6218963163a1d02170c99309ca17242e5887d0b8e26dc2fb89bb0b8a26cc1708c430e8231344778b5311c60b943b04c438126024418a80e902290b862fb89bb0b6202dc8068c4d1116372c17087fc8f3717dc4dd832100e601d403b873300be05342e385c9091a15b470f87f3134e13942fb89bb0b8a26cc2e5887d00ba097c4db875b0e6a016c3a0879b11de23d44d188e3156a258c29380a7059a266c1bf835692c717dc4dd85c5136616c41fa899f0c6e103430686cf18851fce03b814d0b9217dc4dd85c50b9621f407589931a9217dc19089ba8f37137c2fb89bb0343031c626414d8bee26ec3ad807500e6017403b89af0f3632bc2e685d50ba626cc43e8c9f013223bc5948b53170e1fcc18a81e118e235ec4d18fe1029a269c0758993018e403470f8cf513360b341b382ee81d71ccc2a580eb0a5d05362fb89bb193e23bc5948cd7018e17dc4dd8c9f11de2ca45a9837119ae032426e88f5102a255c043891f03420f8c1ee810b12c605344cb41a181922e042d88957010e247c2f281a10bd135ee03b807500e6017465785d503c231c42fb89bb135e17344d98c9f11de2d4c3ad879b0fe60c541b888f5156a2e1c2e9887d01321ccc2d88527016e029c052802b1876387c76a89a709ca1edc166899b1fc235ea76ac5d30b9a1ccc7e54d7b96a61cd42d88d7b0c2607942d18313072e270a6bdc957010e247c2078a8f1b8a319a638c9af0bee26ec65785cd1366327c47a8ab511de2e043ad879b0b62025c04a809100be0f4c77785e50bd2117434b81cf132e31c43914cf58e662ab24b1c5f71376327c47a8ab511de2e042d88097012a024464d8ae50d2e267c334846719ca1c8a3f9c9af0bee26ec2e689b3193e23d455a881511de2e1c5c088f90ba6175443e80990cde1cd439985b100ea01740f08cf50d461a946bd8997040a0c7c4b181cf0bd2028c1e98ed50fe60f744d18527014a0c3a3f9c91f010e1eec4ab87f303ce1e6276acb531b891fce4ab8087123e1eec633879910360b3c12487f29af726cc43e87330b62025404880770472))) (q (ReplayFast.packedGroup 6 0xffa481c0eb197634ac4d98cf1137e1b444db85b30b3231b445b89a71aa2299c36780d700ee017c62386971ac213e427d89029ac3035c39c4d2b81d616646368323134e299c65d86cf01ae3d4c4cf804307c634ac21e84031c4534ae075859918da065443a87e91a2b031c0834c878aa634aa63ecb8705e903ae0758d1a81ff0f946b640eb937603fc4d986310e7a23dc45388ef170216cc0758993032a31f42f28e95137603fc4d986310e7a23e43d580eb13260c9c0ca88ef170231f457185e111ee2df465d86dd0db6255c043891f0b3e1ddc03887c307560e9c4178c67058205546434c7d937603fc4d986310e7a23dc45380eb1326065419388f90f5632ec36e86db0da21b3c3ba8957012e025404386970ece1c943c7875b17da1aa4466859f0f852fb6138827707591d9e24b85ae81d732ec07f89b30da226ec0788bed01d61d9a5f6c0f1137603fc4d9863119761b742a58547133e35bc4d147678c621cf44778b87170216cc0498091010e247c08b811d016e0cac4978997039e32b479682f509320db41b78e8081ff26ec65d86cf0eea03fc39e88f5102a16644d38bed01d61d9c36c89b718fa19446b089968ecf16644d389bb17da03ac65d86cf01fe1cf447c87ab11ee2df44768b2112ae021c03a807300ee34545b7859f0b2601c470f882f09f21d9c29d85391326037c20f8195020a267c1d583a70086355e13782c09a2b1ddc65d4bed8b32269c4dd8cbb0d9e03fc6ab899f17da264c0788547134634546b7c77707c61cf44778b290a1e0f8c39e88ed164223bc5c0895701260244043891f016e04541958997039e030434583630b722dbc3cc859f0f8d34564dd8cbb0d9e03fc39e88f5102a1dd468a8651132e0c946b0c1cf1d992fb64dd8599134e355c4cf8cbb0d9e03fc39e88f90f5623dc5be8775032a0c9c68a8651132e010c08381050136167c2ce8d6107122fb26b0c957010e3a0a6abccbb0d9e035c77a4d159376025c04a872318fa1a5c4db84331a2316d464d40ff81ae18bc31f80fe9977345468d8a678c5e176402e8a67137634444d98635132e0cb46398cbb03c1344653389bb19b634444cb8641133d299e31780d70c7e18c431e89971366299c4cf4d519a52016c16b82db133603541c38b8b1922268a68bc5b30c1d345668b838713360b5c06b873900ea01cc03b85991a2a269a6a1c3191fdd335616b807309e613dc27a8cd510fa0d640d9830b06260cbc07d4d179a2e346e2cc89a69a2f33b44dd852b18da1de448b87ab1a2e328c7a3899a9a2f01d403980771a2b13e42c98e1e99eb0b5c6d64cf18f1a35e2673c50109fe21f265dc095012208e40d58236995f0f1c2154c7d812e025439387230d5e1e3a289c0d70a260fbc63e4ca381ae2eaa642c143187531c626e8d6c98af0f7c2834c558126024402d811f023a029406d4ac9865e1d52556cecf132d2a2e1f18d6c94cb025c04a86eb1a29298627f873892c7140455648a187121b743bc488d97524032433c05911411fce0df82188f2736b470f45f786c21d7a0d0c4890ad905363258a6481ff2e844cb40eb99e20c9c6b040d780be01dc06b89b30b9a173c246814d137e06842ab8c551119035e3c981a1135e17dc4dd86310c16035c4d187330b6201dc39e88ef170203fc4cf8ae50f6a03ac29c47b5879610aa075c7930c16035c0d089af0bee01dc219855f0baa174c075887c81ff06844d785f7137618c406b89a30e7a23d455a88ef17021e4c39985b1086203fc3da85e507ba1fcc4b1843310ce17542e9819d10fa184c2018d1692c71b3c0d0814d137e155c79989c30f121df2433c8f5156a10c43f984bd11f21eac3c9852b034226bc2fb89bb0c6205344df85570e6616c44ab808700ea01cc48f80770a9610cc4c985d50ba621f404c87950f32219c209861305461f1c2ca8ac91c3e1a0c2b647f38f2614ac0d089af0bee26ec31887330b62255c48f860d0c1e100c25d8413033a14e443384330f2a17542e9809910f91ed607f81a1135e17dc4dd86310e7a23d455a87930e6616c43da860d0806150429c8a8b08651ed60d089af0bee26ec318873d11f21eac530879281ff06844d785f7137618c439e88f90f5623d455a87930e6616c464d80ff0c26183c20189630a7103fe0d085b10bee26ec4d7863119361a5c06b89a30d160f7421887f30e7a23e43d588f716fa23d455a87930a561ccc4ab8087123e298430684030976104c29c886b10d2152c3da899315921f1c0f581e90012012405d819501fd2b260a689bf0342155c3b9835b0bee26ec0bd8171064e0e9a554c697152929860a689bf0342155c34b89631e662a544e14963829a26fc0d085570d2e1dcc1ad85f71376152c4c98a9513861ddc1938cba8fe706844d785f7137618c439e88f5156a23bc59487930c161ccc2d88097012a01dc06f81790a76150420183cb0856114430686130a961b3c25e82a313261fcc73b8c9a8fe7079406b89a30bee26ec0d089af12ae02540488087123e06fc0ce8233132e0ca45304793834226bc2fb89bb0c62035c4d189a70e7a23bc59487931552267a3c9c0770c1610bc0d080d7134e017c7b08097012211940d089af0bee26ec318873d11de2e040a689bf0aae1e4c3b686970d5e10cc57147938f12328a217c3cb085d187e13883a481af17dc4dd81a1135e) (q (ReplayFast.packedGroup 6 0x191431346bd8d7a2ce44d98545108e346c4e14b398a8a269c07089af0cb22c144cf840d012e02542cc89c30f161c9c3678d350c1a2ab666188b88d7b03844d786bd19891e9e32387548d7b03844d7865903df07bc6c789c31326065418a80e1135e2c144cf8997008622dc53d836f120a242c3f187ab020e32f41d380b713360e042918c9119a907be07089af01d7154c32c8ac881c303ac4e181ef0f1603822adc5b3188d038607589c303de211c4d985b30d7a308c332899f0cce305c4df855b01c2311c4d140e183de038471689928d7b07bc07589c308be269c42389b318f203844c986bd132e18d46348e188d7b07bc070899306622e0a2adc1ef116e1a5c3d3855b0d791e9e0f780eb0f16270a0f7c0eb138607bc3c487a69553154429147a7937e26ec18d836f0f4e00bc4dd4a6584b61a3a3d3c9bb01c2264c31786310c7e2ab44d941ef937603ac4e181ef0c5e2ce461141ef937607bc3d389be900b13e42a047a78ab633ba34ac36f1f063e3a0f7c1ef1375155e5948b810d2911960f9830a88672e045c38f7e83df07bc4d980eb13861bac63541ef81d6270c63c89b70b6a17642ab809701221cf44778b8103de267c3b686970bca179c1e9843308da19a468e899683df03ac4e18c790e7a23bc5c089b70b6a17642ab876d0d2e179462c83d30f4e268a070c46503de26fc2ad8c4501c1156e0758d37138507be0708aab11ea07bc4d9855b137618c465b455b81d6270c2ec855708ca017402d87710ab60de41ad80eb1386119407088b51682361c5e08997039e035c17682f50596031c39c89a309e23352232c0e1155623d40f789b301d6270c64f878b137503860f789b30b6603ac4e1846501c220143c589bb0c621cf44778b5311d72f5c4df4805937e03ac4e18d371c5e308a070c0eb138611944df80e1032a1b94402831906de29ec48587ab1f8a0e9a402c0eb138611944df8d370f1626ec2ef873d11f21eac4778b53064e1a8c3528195010e247c0e7836f1b8a201244bc3a7075a0a5c1604805874e0eb43dc8297041720a416040e188ca26fc4db843301c21a640f789b3116e23aa070c465137e26dc34c820b03de26cc2d985d9012e024403b8805133e225c5328c230c5e03842f24a6588ca26fc34c81ef136603ac4e1878b11d7401c4dd480588ca26fc4db86990bb2082c0f789b30b6618cc2f283d30f4f2014532479b96a61842232c20b03de26cc2d980eb1386176403a807300ee155c63c87890eda1a5c232899f0c6617941e98a6509e213cc5ab89a688cb03ac4e187890bb2155c3b6869718f226cc23284330a9e26ec3188ae288cb119407589c30f1217642ab876d0d2e26cc2d980970122363c2368cc713760f4c6c485e488cb17642ab80eb138631e444b87890eda1a5c4d985b3012e024403b862f15c6179421980e187a60384232420b8bb22e642ab89a301d6270c5cc81ef136616cc3cd89bb064e18c43a188f716fa23d455a8c79136e322404b80910f4e267c4758ae30bca10cc1e983dd08da11943348403132e184c47e81c3041631fc5df48eb81d62aa44e147a7934603ac4e18b9903de26cc2d9879b13762aa462c479b81d6270c63c88eb0f4e1a5c3cd8d8e9733268c0f789b30b6603ac4e189bf17321e2c69b8c230f3718bc332879b0bc9308e07589c30bb2025c04a87270dca308a5ccc9a303de26cc07e80eb1386035c043891f00ee26ec64f88ef11ee2ca45a988a70c2226dc3728b990d2e1a94351868d1b8a1ee4441901708620f8c657855f0a0e314426d8ef8973307bc66c455b8f0e0c543a883231a1507be0f7899f0c9e156a58dc4fd09f621f234acdc10a0d156e654869503de267c07589c301fa176437580d7012e024402f8625173210642ad83ff08d91a560f7899f195226ec34a89b719a60c9c0fd89970c7e2c6c0e785b501d6270c04b80950bce1a5c375864f0e45225e27a83e914c91a560f7899f0bb2182c44b80fd00b61a5400c84f507d20354293469581d6270c37a81ef133e035c03b805f16262a9c27984f7091621f434a81b3181132a60758847138529962908de30a4d07be07589c301ae1bac0f78891132d07be53280eb1386211c4dd83270e8a23d440a81ef0086392a635c0eb1951299607589c30c7a26ec423c78b14c920162788b5b134d16e62dc819d0bcd1af63b689be83df03ac4e186eb03de26ec0f280d70c9a189a0f7ccf1133e07bc02180eb13860c9c31e81e50bb2182c44b81950e8a23bc47b88f9170e2df43d5810501be20141898381072e0e9c4cd835b06c21af44df480585ae25644cd41ef83ca176404a809100ba265c0f782d903c231aa0f7c0eb13860c9c678899f0c7a079430581950e8a23bc47c8b870f5634a41898d31054207bc4028b11104e211c0bd839106ba31bc1d685e1058134c607589c31a52065407e807300b63d0c1d3899b06b60d4c6bb814701f634ae27c8ca29a530e041cb8f43133533c606b80eb138607946044cd381ae03ac4e18c098dd6302265dc6dd18e71de41508d1694cf006406a49039a621de2075c097012a32ec36780eb0b32269c533890319b626cc2d98cf1137e199c3918c730d2e06fc669490381d616644d38d29116e016c4cb89031922035427880d71e89240e2cc89a701d6176404b809100be268c481899f0a9219947cb846b077e) (ReplayFast.packedGroup 6 0x31567cc875c988f27ec0e789dc988715d42b6815f0289309e033858c984702b40a24c0d80b600440054bef9a86274a544c4e103922a225e0c37d0aea15b40af84a90b192efe0fb830a977b031c18c8c929707058c1bf4b5b865a0d640d982049637016c00980150022239a589c46908d6128c1ff4aff830a2b32577c2b500e52a4e4cb89cc80e7016c03949c38d321b94517455b8c66156a4dfc31d194926ee1908ed8936f19bc65046b98d3a1ae24bbc2db12ed162602d815b00d916162c280690b11042e012810a882300e420843bd8d5a0ef2000c775000126ce01b8e66935f0b347b949a7863e32b24d1c4f51bf5267e4a18e7293370c5c820499786323fb24c9c3171ca125ee3608f1c91fb18d447e49578b7632aa495c6351e7524363778c968ce3023c33848b780723dba458c5d11be117762ea85dc8f271bd423d43b387663de237bc2d71ef51a061568ee68beb131465744ab8bea12aa1a1c1b9068517fe0d686f681c311a4260846c81af016c0098011002a22a204bcc0d012502560568c988127016c0088015002625aa048c9ed03f6293a03bc0cf016901d602d88b080e7004c549405f9dca297a02dc05b133e03844d7865b00be0c6c18c89bb1256264a02fc091137e03844d78d83116e017c1658091137e035c04b809500ea01cc03b80930e521e244e185990b261e4c4d3405f80be02444df80e1135e035c049860107a61d044778b29170e17fc62886808bff03844d781bf0bfe2432475c7e911291e9e48287608123024434b87a71346035c07089af0c0606fc4758993125631844dd492b80b6267c07089af123f0cbc0d348eb86de0c6406382f5165a3fba45bc9a301261e9e02d899f01c226bc06b8bae8d7b2e1c57f443587021de202fc0e10d7a26ba02dc05b11d6244202dc4351376024c3d3878b1386025404b80e1135e196439186cf00b610c406b805f1ab6247a21ac4350126025c04a873b125618bc45b878f0e5124ae39e88ef11d72d4c21a88ea916f024c04b80950c5e18dc6138722886b024c02d83d301c226bc6b289bb116e270c54a8aef0d0210d463889a2916f03844d7877500b610c406b805f116e1974001891f933616644d38bab078613c41fc48b781c226bc6b289bb116e1cf44778b870126035c03a807300ee180c0df8c6f0b26266c70f85991a56269a486cc8d05d922de07089af1aca26ec04980d70c5e190c3018997037e075c18d874111de2e1c637899b0b32269c58d8baa90fb0b7439c47a781c226bc04b80951ac51af606b80930c0514ce278873887bf1a7c40343078a661d3a043c0430646087202dc05b01c226bc06b80930c01016e07089af00b619644dd405d85ae0e5c185405b812603844d7865d00b6269c31780d71cde16644e1874311de2d4c5c38607037e33ec487805d137e1e2454c8bc10f010176574899b19d63dea02dc0e1135e196432e89bb132e0c7c04980e1135e1964322865d0c5e016c4d189bb13661d0c47c87ab11da23bc594899701c226bc06b8957010e017448f860719f607740cd81ab1ac2136c27c8d69136e3c0c68185090a0e16ec4c980c907be0f543fe80f10f320b9418987bb07020afc1d2405b8a561a0407089af01ae017402d84f10c0e148429381dd0a8e07be00b80d4812703844d786970d7e26fc048c1ef1346024c0488307062a1af418b8a7b0632265c482899318da336c447889b18aa155426e8cd71366267c05b840d12191af618d89ba860f0c1c447892a860f1af44cd8ccd13760c1c0f789a301ae1e9c4d38c5d132621f439c89a70eb6017402d8ce7065e16644e1839706fe06d4185487d99c2269a3d3c30703de268c06b87a71a82316a3d3c52b199a31b44dd47638cb2363a35ecccd13760c1c0f789a301ae0d9c3b18905111e20d46a082cd06ce0bbc0608ae9037e3a9c07089af01ae255c043891f0a0e0f4c302865f0cc2267c4cb8c5707aa3c1a183c30705ae266a183c30713760c6c7d7451386ce2eb2183c2db060e265c289899303de268c165831d1fd9144e53d8905111e20d40f78307132e268c07e80e1135e255c043891f16260cbc16b8c6d075e069c4cd84dd19ae267c1b38f030192315c18b8f06860f07bc02d80db01c226bc33082cb03de268c1b78a7b120a20d4183831506623fb44c94307859602540498091047208dc0df82f3018e264c183811483df03844d786bd137622dc0f78c91134e2d6c29385130a4507be35e89bb03de1e9c07089af0cc22ce23d3c05b01aa006458980d700b625ec06a46bd8d7a03844d787a703de2e0c0eb887d019e310c6664b8397060c546664b8383de03844d780950122197411c47a781c226bc02d801907de13d43d3852b0d0214845cc85268f4f03844d78b8303de2ef433187a7198d2ef65c189b3177a267a5ccc54701a92e0e0f78b8303f603844d7864b01ae2fba5c1c9c3170613c468d4b8383de03844d7864b1946266c2fb8cdb1d9e24144dd8ec513252ce62a98b0586621d523d3c5510d7b264c62f8c6283df265c35e81ef1376190c4cf8d330aa2264c62f8f3683df265c35e8b39136618bc07089af160a07bc3d34b0581ae2c141008b8316263ab25c1c0e1135e035c5c14b058a8a03844d78b0501ae01dc314842900362e0e1f78e5c967303844d786390c7626ec582899e8d7b1af467789ba908f)))) (q (q (ReplayFast.packedGroup 6 0x188c66a400b80161e1437f8d9b1ede15047568737007e0c4a005c39d073e1dec57c8f13001601f42e78f7f061218b2005c00b1df13f1e1b385f702560ce27dac2d900f13ece0a080d69957150c6554fb1873a0e7c00a4fa98a4a25fc06a41098a4e04242904fa58cae106453e4fa18cae37027cac39715813e0e16c81f31ed13dfe00a84211d593df61cf80f30625370637e8dc09ef70e7c7bcc0ed06212fce3758bf29ee712243464f6f884a010237fc0f90dfd3da61cf90329ea70dbc1d34f3b884e30941c983951df13ce65778628829b17140a64f3785521c92799c011002a2382793c0f709fa150278ec6ed0dde3032143c7270e3e0a1c1644f13884a109c008804095f308042e880130dfa2be277ec0150022004c00e4ef99b6e024c30c87330a813b9e1018a9b0a81026e04d80e69dcb1bc45774ed98de61bc40054ed58ba2173c01e4b7f8652010c3a28b7f02052bce194804315e53b3e26084289d8b0b2462046ff8dfa1bfc6064ead89f6150274ec3970f093a5e37482c50e453a5636c8fe69d0713747ee873c9cef364c3bf86f1181939ce0fd830e9cdf1c7438a828e989b137c6264e579cae15ba72fc4f31876395e2b6813b090201b271fc32f065a01326aec5451ab937261ba8dc89c1b19ac2a78db5865a1d5261ec54f0cca363a5bcc35b06ba2e7c4fe4b6183ae1812558c9590b662d82099c6271c7e18a2016cc0511de2d4c2788133146600b428bcb6313ed07d612b8012826713c40998a2b1b6a1abc51785b50d8e1a5c01689f709ee13d400e84db059a07d45bc851716c2397a0fac9f706ba0c6c51785b509b607d428b81bf187a31ba28bc9f706ba0b3439b84db0e6606f411d82611be60abc5588a35070e145c42083369b6b13c40998a2b09e628a401689f709ee13d400e873709b61ccc6da895506360d742c98a35153209fc14481bd16f207d61668f5f0e7e278c47781f51c1936d627884f314522a542edc5931469145e5b98835059a0c6c63785db104904ce278802d13ee13dc27a801d0a2e075c0ec89550d7e04ca28bcdb50d7e1ccc3b985170c0d36d6278802d13ee1ccc6da81671cad399e37f877e9caf1afc54a8603146a19740004db589e200b44fb87331696181c30185170cba04ce54a8002805b00b427881331469270e1c98012826713c42798593145100b627889c3145613dc27a801d09e61cdc0168db51cce01b41cb835106a6095409980130de21e126dac39706b613c44e18a2b005a301447a8ab511de2d4c27b84f509e61cdc3998db506ee1d845194db5803a25340368e5703b209fc51786031d4606f43178a2d03ca16ec6da860e805b13c427b84f5003a13cc39b873300d201ac54881ab035a0e5c189802d06b1399e033824f06a20d5c1cd81469caf096c34785dd0df6122a728c7731c970ddc1ba806c9b7b1dc43b683771695368e3998da293873d6427889c314661e247178945187f0dd44aa49c3987e30144778b5309e213dc27a801d0e6e392c37886f31386004c3af839b1b79392e3998611145e36543474c3f980a23bc5a984f109ee13d400e825b145e30fc3088a32987f13c461f8a3509ee13d400e824f12aa38be3c48d3a987f1dd47ac4b558b6a323c34c8b5496f313c461f8a2d0c5e13dc27a801d0e6606ac0fa89e30c7e190c5158b79141130fe31784f109ee13d400e87330c6e18e43188a0913c628ac0eb8b788c3f1de45b78c3e84e709dc30f426d84e609b2711c34d19cd386637386e9002137ee6fd89e70c72290a6fdc6310c7e27a26ddca490c7e27ba02dc05b1b7534ee02d8d3a8017016c0054b4b80b62d2a35bc05b0d6d2b6e02d8ada9543016c5504a9f80b62a7a6fac05b1d392a6e02d8a9a9523016c5484a8780b62a1a542c05b15092a0e02d8a828027016c009401180b6004200ac05b0029255602d8954929b016c4a64c2580b630924a4c05b129123ce02d88f2928b016c4a2494180b6250249cc05b127124d602d8934809b016c026404f80b6013a566c05b159901b602d806c9263016c49846bb80b61aea493c05b124d37c626e8fc70e81378e31881d115c609dc1764dcb8c9e1bb46e0c41d0c5536de02d80730022005400980410c5536b62d986310bc9365e35786909b13016c2bd857700d9048e3dd81230f8d1a262da86889b070a240f04d7b86b235e60ae81469aef0cac72a4d6f86323da26b4c5c90b9623926b2c05b002a3c4a6b1c0b905dd35863ca87b9059e264a6a8c6990ab534de3bf8aef062534d679c8b710bed34ce02d86bb0d1d34c602d84ff00da24e423f856c9a57016c00a8f2695ff016c187862915fe189a694c4c71a3713e42ba88050ada342e0af8c229a07102c267843e84bb1a4c34682b104b933ee02d8013002200544434cf18d1a1a442ea8ce7855e0972670c05b0d7e0fcc56d4cdb80b60fd478486010c0a25fc256828b00d9336626283c70915335e32a862699ab03dc1894cd383ae37ca663c07f010610a4662c01901f532f637f8784984706046114cb78b663162657c6490c4d32b60c1856e9957106c29c4ca9858e08da652c1e51a2d328e07a80789943061405a422d80b608b40264c99897e3bf264bc27b0591324e6ad8bdf0bed31ae1f18c6a991b080c3134c7f85120d4263cc40d0da22a72636c5b518f531ae3198a9c98d3127c2464c5789ba) (q (ReplayFast.packedGroup 6 0x37f41fc434b8566045c83f834a9f4f0054008862f0d1619a47d3496f89e615b42b783b5209a419a1a5c37d20d60d2c841837d12de00542b983ff0e6637f6035825c86970adc6fe8cf0822f045c1a5877306ea0ddc036849d20450d2e1a586590566421c08b508f92c6423a843c62f210d424616b8a609de71404779508792c642342b684ff1d83239c34388e49607297450b89f114a628d44ed840d170a010c581467397261cf447788f511da2dcc5a9883f10e22ad45908673209e3c2c7608a50a09f28444f58a4d145e421c4ea4ec19e1627f416683671d8217da339ca0514b2297c50b8a53146a0b341b3875f0b7610343068673066d3d1624e83c107f1342624e83c1209d045e848834b0be20acc08b83a1010641f46408d090ee615cc0ae8f450289424e50082cd067134261a58659022e42441d082a9056e020c6845087881a3b4a684c4a31a5d2e4e52e8a55142628c45278f0b081a34244ab49259726249208bc34b0be20acc08b84f3210d42460408c8120d53a4e1668e929e3f289c5028a59146a294c52e82cd063605662dd8df0822f0d2c2fe85f105660e7c843873709fe140401f803b007a42341878571209a0514034815907f23c7c22e8663022e0cca843c7390ade15b4058908c86970d2c2799087056630ec0a1908f8ada423664083c100f931e65238a5514b6284c5188a4f0d3231e2845c3bf0851422652b86d114a1128e22c84a309b1421e1a5907f9876060c82684f30ada12741e0906707f50d2e83f837d20460d2a842c1df051d41265258a590b6a41221a5c2b320fe42141be866507fa13fc1e2857306961ce2842c37d07a618bc4b1856d09fe0ff447388e511be227c327873d157226da83fc2b320fe0df4835837d210625bc2b850838ada420627f850100f925be00a801112de0ffa83fc37d056641f42b6504d814e413283ec4ff0a0201ea83dca4b144e285c52f8a531bce156a6f2cde514bd411e5dc903b0636411c39f88ef11da2e045c38b210ef240848299079940641a64ac89ee9faf11642518400856741a47eb82b320ee270a834cfd7056641dc00990690bfa01d400982af0b960b640de5077830630ea83ac9070bed41a603f82b309e6005c834845d0a46413461d506980fe0acc00d801707f601a40a28c3a888f0aa415b8d2e85673f5c00d9069088e172c2fe82b3002605042b88c810902413a159c2dd056641ce12a81bca0db0e641cd8012888f41a47eb801b07a60df41fe84470bba0b741c090230ae215b40a0834d0e66004c03a82b7073206f445881bf0cca41b2837cfe513e141a67eb90690cb641ba838c2b7055e1a3a837c01b07fe0df48358069002e05142b8506d8c5e40ec5dc868b20d92ee65dc8a5ca0db4094525506980360ff41fc85cb0bfa01a424e906920d7060c2b85069802e004c03a8145055e15cc39b81bca0b70e7c1ce8012a09b056c0a24fd7a09a13cc7eb8081002e15b461d847d028a056c82d906788ba148a5d1c2cd1745416e279801b1e0a0fea826c01b209a416c23e904e805300a439e4161823604740b080daa0cb16ec307506393fa3d0c4e95061944216ec50f505f89f214e282ec9f709ba27d282dd04d1fae020400d80170ae20514034904f8cb60fe2826cfd700360df40418081209a0e827ebc2dd1fae13cc55f8fd70036413c33283fb093a4166279856ca0a740ec8295057948a28ac5218a0d20ab10344ab50538bd226dc0e789eaa09f3f5c61d8341072e13cc00d862f0ada11f424383fb0c9e413a828d0210ef1413e1e987730702412e8198bb9207b2f9c4768b7316423e1c52b8f0b14a12ee652a8a47149e296c7858bb9136d40ce52e8a5f0e7a2ae46f25025a076414c810868b1e2b3c5452a5021948a1b445214fd780363f5c332865907f9405e52e8d6d144d3f5e80b904b0036196c1fc849d0bba19142fe85cb05ba0e043179025206615c4810834d0d9e06f40f28fd7209e2ad481e90409faf29747eb8a5ea097196c37890332041405e00d837d209a18bc1e983fd0c9e19a42b684f90e66177481d8381204a15c480b834d0d9e41440df904b20a71de448988af16e617a439e8a46a0a340ec16e8381037a0794823904f156a183c820504f922a1de2823d04714bd41363789016a09729743458a4aa09329744f88a4b039e1a2a823ca5d13e2292c6f389a6a08b166451550418b3228b281fc5d10e7140f664e861514221034517503b8e1229142dd8a42a07328d46288a26a067172c67a50318b3228c2814c5b50d154096811847d1ca1408e2b883410ee540862fe85cb05ba006c1fc849d094615c4265834d085a18740de50178ada13cc1ff83fd0946111c265500f88ae128c1fc4f09805a3c227fac8e91376307a7f7c4ad0d193fb60c2818106b13f9e0e7831704313f763188af11a2d3f5e10081f314a627c431c831f1ae9068627f81a0970b0c845c24fd38e6614ea0c5c18b02f204127e8c1e91f9f1b543074f3380263cca7e5c3e317022ca46448f7f95ca2a26781850f1512141a791c527016e3c8a7b7c6e70dd23032756c7250e3e0a9413d865d05912cfe628850709be28a216ac2d50ff9212e37a878481eb13f407a85408723212c1c84af98b8a192c313477b81d20cca37fc5c50c92336a005c6ff00162cfa37fc0171e4e1bfc1ce839f1e251bfe79382db0f0a) (ReplayFast.packedGroup 6 0x432a86ed0a315222ee478c87730cb618bc86e84f318760574611865d0636437a747c3871d1e356a86fd09d00061cfc4ff89f313fa23d436885bb156a255c5e684030a8227da86ec65b168a0fe286dc4f90ad92a465dc8f190eda1dcc32d85fd0be21c2c4c7868f1e8a09fc2798a9102ba15ba78cd0a3177219740018a0113ba3c6450150d9a196297258ec6d1163a2f3286bc38713e543562b890d50289434686890aca1ab14042b650d380e6303418850d18da230da867c31506214336056803ca19728041c38b92a02f384480b50c9a0622972708ce11144d431e6ad909ea18b0cf419c829d048d35866b08a749163024c458896a956f2adc39f50c3814a00f2860c68d05621a4a85fc1d5037942f609f80789f6b0b6c7da50b98f0a15b485bc4c719012ee65dc83d30c5e42e439984f307fa0df432786690d1a1b9485b50bb86ce0cf20fac5d503ea1a3a85cd0b90cd20fea614c135027e30a4036477b86260c2c3bd803ca173428c5dc8d110c9e0f4c31790b7800628044fd89dd188e27f418d873f21572ae47964d11876a19b43718d0098533adc03c4bb98c5e428c5dc84f318520ffc1fe8669216e34425dccbb9215625ba85bcb450ee537965258a5914be3794538861092df15b44b7837ca16b28045238a55142627b452d85b521671a646e850b1870e27ea61bc38713f92ee61fd864f17821164851878f07a618bc8198bb9186e25ba1fdc3b507f612a42b64c379b121cf461b88ef16a6413c857c38714052ee65008387177142b61c389fea15715e461450a9802205124b7c56d12de020464050a3822e2542850c1cf2051413e7d387610c222b6208fca031e86276208bc11f209e045a230c6650801045e23081170952421e32c90869ff30e4c16b8ff8a123094c3494461823e1184827c3c521213cde265801488c3045c25484611d97197433483fa97d316645174b038e720b7c16e8a6289473b2c5154461822e42842bc811f0a3e118432283f50be2428c6c4857b17d20f4c317878f094633d44c18381072a065c6538b031e6e094c34984870b323bf279bcb930e7a23d447688711642413c6eacf0b2081128e04184a288c3045c25483fb0c9e116423090a3214236242bc851f0af62fa408f83d30c5e1e3c79b8dd4a0970b740ef4dd587020e5416b8197194e0ccc82582531baa362c18790a7981a3dbc2438690a14b417c566877ca1470e5c08f4dcf8df6373a850c11720ba30a283fc34d0ae919ce0c28c0c836324e41ba8a9e823f045c0d8867318e2196408f4be98a322fa208fc11f0362045c82e83f50af2197483f509f8b3227da83fc003140628044ee89f3063e34fc66e411f8362196408f412b86c204ac5eb411f822e19cc63881b10be241fc279857b0a3e14646c4907107020e7c0cb8dd50e7241ac16d82f71aca33ec01d811f06ba23c460f4c7189fe00642448c70a13b000c50244a389463cda676ca2509ba28ca625ca211896289a339c67309fe0f046768116a137288c5008a551462293c26e8c510b760b343985099859a26ea84bc90511fe2dcc590873d0ef22972625cf0b143d19ce625811720fe06c4317865d0c8a19642bc83f51306146428f857b09e60e041e9844720be19cc83b8197194d111e21580810982111a625c117036217c483f84f3073a312a83fc1b1022e417632d8c2c9a13000c63dc9f520ba35b2625d07f20d61ce20d8c1b1022e31ec22c8d090a3e0fa462590969bab094400985d51ba9425e2bc84f30cca111c7a09047830a060c03c82db016904ae09583369897045c0d88c7b08b212a475286e514da0ffc2bc8dcf0dca2b2c3348c4a9f4f2d8c4fd4c4b873e0e7458d801119f635946958361064a312a63dc4a918f61002223c44707413cde15b8f36836306c433290969bfb000c4ff89fb14061a646fe41b19f4e425c0d881170c5e0f4c2bc864f0cd20e048235097822e12a47d38c7b89e60ed467683fa986f30dc39282c71a2130de3678779122622bc5b9873d148e295452d8c3718f5344600189ff13f6280c5008c470d32344284ac53f184615d2843c66507f541462d8862d207506c67d384f3022e06c400c83c118e106c67d384f320ee045c6c485790a32147c2bd84a907a60fec230905120fe19940d8506b85b20b6c03e41b18702065c8358ca70c5e193c37885d70efa06ec0d8871d051e0d6c8439075948e280452a8a5b0d3241d455589b6a10f1cf44778b530ec223c44ec507fa0ee32040088c70a0ef02040c18c810ae941ae1c0839f032e1ce465382d905b6233c44388e711ca0d844785051822e3e9c2bd84f3010601fc6408575028a193c68f4fa79a12045a6fed03b0eba241447f88af164237942f290509a1330a427f837d19db0064638c2b30ae90d2e5128a3318e2296a159c15f0306051208bc11706960acc2f885fd19da397c61d825306821a3c387c70f051d33b61a58117056634246fe42b3a0d641dc279834b022e0acc1e981a112c6397c2b6807b113e01f412983b520fe33b434785b10cca3e9c6b24ced91c201ec03e83810c5e1b3c3328ced1ac941fe1cb834aa0d70d2c08b837d1bfb15b42b88733069a1a4a1a5c34b1bfa0acc83b81170be241c461d9067028a019c673868f0dca0e826fec117069617c415981a10cb637f2833c50114fe0042811c18300f214042b74dfd9e8a))) (q (q (ReplayFast.packedGroup 6 0x1a32230c62f10de118432d8ef3206218bc58e904109e63f5c2b6846f17d21cf447788c50b761b4433b86a11ec13f5e39e88ef16a636243ae826517d23d8639e88ed164223d455a88ef16a6255c64e8f0b0d3e166415089a5126e37147ba4ef38cb61184279824f99ea17242e5824f1d4b3c9c5dc4e1d98760d541448d889bfb3c0c20389b29bcb070416781e70fe13446241807c9a13120c00a4c2780d6309a230c65b0c5e11845484c6d8b92172c5e3c59900392a4658e8a910d0e2972548cb1d21920c6c2cc8dfc88c3196c27c84610ada17d45484bb987fa1502548c5410a7203c42af44618cba18bc230886f94ba17c63438a5e88c31e3c2308381207a293c52d8a550da2425c5eb446185ae37641a9835102be163403584a51d5a0ac412f81b5203d11763cc881e849f17d45e38040849713e42ba8143049e092c020842107791006144835487fb17242e5803c868b293c4ab8a54822f0d2c326811712a20d121dec4ff002a05042ba4345868a10042bc834b09520ef41fe440186960d141de8401152234442548ea509fe0f042ba815f184620141e9862f18da40ca200c40109e60d2c1a284a9077a193c7778baa88030ef41a284a906960ff63278400877b19141a5c3bd022e25441a5437d86ea2a621a5c3fd06960df41a284a907fe13fc230857f0be23a94200845d212a24e47b0886f151a09fc884486f880219a41e9862f1a12426a2f8c3fd06960df41a284a907fe13fc2308575028224e41ba84011fae3a9408b86690be21dba2feca4f13da21bc52345f18e163794779446187fa0d2c1a284a907fe13fc5e0434b86960ef61a284a907fa11821a5c11712a20ff41a2834b0be22ee41f58e1d0bfa24e482983bd151a423613f876ea0a719741e9862f1a12432c78f4e1d868a17c45dc83c1069615fc27f85751846387263dc73d0d9b1b44592434ba14617c45dc83c109fe15d41a283fd07d60efc1e9862f18f629b4367905306961b34843ca5d21b6280263dc57507a6414c1a590d90d9b1b3463d505382be3cde61185408be317f41fe83450952196c7a283f909fe0efc2ba815f028201b42f88375153e1c6c3858de51cdd17c61fe865b1e8a0d1425485f107f137f66ba8a308be30ff41a284a909fe15d40af858c87fb045c4a883fd068a12a432c8ea51aba19943338eef0af213cc1e9862f1e6e2eac87a8dfd21a217c279bc3fd0cb219941da834509523a946ae86671dde421c2bc8d8914da424436785f097bf16cc5e645f1a20642745eb8bdf218d0ff608b8951068a146425483fd0be23a9482f4de584963cda2f8c3fd0be20fbc67a8a9098f3010401e853e87fb0d142bc83fd1b120f4c317905307d242346f28b1d0d0e31e2846c3c5078229b484886cf21921cf447788ed16a62c845eb90c714bd414e1a2857907fa362427984a9022e0f4c3178a911d96442c81d8de5211a050c85082dd049e0d441ad90fb17ce41144778b8120a643fa846c57521d23e1416f908ca2173624129910b0e6a17547c2814321410ff627983ef07fa2a42885cd890d2615ac88544618cb21182885c2d71f0944264c7876ea1d30b74127835887fb0b5c8744345868a0f041fe5107942a28944f78a49137e2762882cc2b1d3e27aa881c00314053b0e55a8ec298db40c439e805f11de2e045f48c6d2089440652b89d515b242b46ed4ec1858a3b0287aca0514be0d8487a50eb839e2782855cb1103d9412e5108bbd13a93bce737904b06a13b060fb82b887fb13fc2b64345868a0ff47604d938f16364a760c56d093a421a6f9c99711d10d3e349834f0e7136c616e8db08e1f0b5c5e1445985ba43aa1a2c3fd0ada12747658ec108b22a441fe8e5704a615bc0a0856d090e3bcc08b83d30c5e0d141a88bc920961c3a1a2c963068a0a2485085d5150a37cc00950a191ca227c454888917ce073c855501797023cb2760ca9108b20ff472b82530be21a3c2fe870f08b22a441fe856d090e15bc0a08e5704a617c43478aef0bfa42844b1862f068a405c76050fd8326225a87cc1f1057143d65258a5921ce297a22cd0fd152243d416e90f907fa045c1fd856d21ee116485b824f06a20dd41428d2ea1ff43bc2f4422b83e60c2c11581bca1fb0ff408b90b8a1f7295452d90e7148d43e61fe8a910be221f487a50f78ada15bc24e813b00d943d61fe908f1521433e01e803f219d3bce77986451a2143ce0a083589a23193c3288d10a1430ff45488e5706ea1dca779c3fd0c8a2a4432783b50c5e194477990f121413d6e53a84e91eb543c62e8887ca1430f4c8505017849e06f21fec4f3202e0ff432c9016a143239444f88892142237a877c1cf13dd405e27c84f309b60f4c31790a3202e43242cc8d6d143143b60ca89d2a1d7096c1ac50e98be21ce258eca5b14be29445198a57142a1cf42dd8b1ca1cf26dc5388c8e9fcb29547f289eaa0e732ec4034f19a0e6004a548ca911e322ee43329087076a12a482c50e584060c2a871d0c30d4d4386279856d1876320486fc08120994176521895913d13cf60e78f3d12b13c665488bb907fb19941fe4bb98cb22a465dc8a911e3215e482e50dd80061cf469f8a02a1b72d8c5ef8d5a9d1f03b46064a91977219148518a9117723c643b9865b06b643745008a55149e297436890db187604841668e8ea1b729743178f4521b6) (ReplayFast.packedGroup 6 0x44565a98fe0a22700e401b86129c370c7c70d511182f2028c87f904509f24434887c00313f54436357910b04a60dd454682e1113e175416e8db110de3c041ab81830025442e49c8e56a213120425750ff8f4a2922689c86920790d2e31783d31a260d2a87dc3250b3e16742cc90dd0ef21b743e38869207a02fc87ac27311f94376192859f0b3a1ddc1c485bf1f161f1c47e81cd04e209dc3d9821d1232011a81ec00703ce104c30943e587ca1a8c2f24f8b8b3e02fa742c4b91f99234e3cd88ee8a5b12ec29683b90825103e5a986111449028e0bc903b0c5e40f43ad840f136a26044a38a45149a27ac4d381cf063e1a5c39f811711de2e1c7c58a21039e0c7c39f88ef170217a41ee89a7093223d455a8815014623e43d58b871d0a1b6c86e838b11a5437618f87c3119a1aa40298de305a2018a469c2730d52233446987c30f7e05c4813c36d074d3a160e7831f0e7e23bc5c085e907ba23d455a881501460c7c39f88f5156a16fc306860f11da2c844778779097605ec45b89b31de2409a207c179207a40ec317840f13d2290c4d381cf063e1a5c34e869b0e7e045c4778b871f16287c4f4831f1d0a290a7c5c5791faa1dcc05b8f8a9d0b3a1486e50e981920db417a4e858dae1b6439f88ef170e2ca42cf8e84a1bb1cfc4768b2111de2e1c594877902f60e242ce8e85928625f44d8899f017e0b3c71c440fa07a05e4336862f081e13cc2bc8aa10ade1c5408b85211faa15446cc440f97ce23d455a8c9d11da2c8478586d112ae205447788c5170e2e0418d903b0ac2103c58b82a102f612ec01b86b91d0a26544f087c300e23224633880b019200ac0f64e858d720a8425d8e1b070e269c0e790dc881f2f9c4768b211e160e0447a8ab512ae100c64e81e52076103c858905f05ae0c2c2a583328b4f1b6c742440f927e26b44f38a1d14560c7c39e8df111ea0b442d385a9156a32744ab840f136540f60bc903b0c5e158481e8be711de23d45c088c5156a1e944de8a511492295c85789ef211232744ab90ef066a0e2435c89a70976437645b85e90d36207442c83b1053611e456350d98a86417a868c0f7082e010284dc325064e27122f7c9fd0da227fa0bcd09b0bde197435f81792139428e208860ca143356c4fa49159192245284dc5ef0d7e05e432d865d1bca18bc84d8003125a25944cc8a0113fa27744f989ff06362f9c36885bb11de23d44768b87156a16642cf859d12ae16fc7e889f714ea100c20384f91e4e2ee43ca860705a206fc3fe809f05e1426e35f85c70c0e2e4c3b68a9f051224e284ac0e9007942462a084510a75420e0af8574841f31b46c4820e8bdf17bc32e90831ad13eb64208913066e1de411d8faca10717bc32e862f21b9414e1b382cd066d40ce1b78ab6a00b000c4fe4f6182ee1cfa6fec859071d37962fd834a9ad3000c5004d118242424a548c0c7063a040a2f7c1790bde1ab432d8a9098db362461d4a918c5e33d454844019a22420a0d8c4830ae905e608b840102f2171c30381b11727171c32e870b121e1a3a0d8c1b10ed9270e1ba8938849f0e544e14179880218bc32e865b1bfa16c439987350b92172c5c989f114b2294c52e83250e8a23d455a8fd111da23845ea8143142e0c94529898d12a627044b185750afa24e42bc848d04ca0dd47c28a2709620b841c0823b049e379451a8e11081a14c480281791d5d2e4e6fe87350e66100432d862f18da35a40a18963049e24e45c983811f0931b66fe84010cb618bc2e585c90e6a1ccc7b08c6d12c61dcc2b783fd007e0d041894c6d8f6a1ccc2be8d47177231b27b0c07d0286258c2ba89390bea3e141c08be71e4e40ca6fec4010cba045c303890f1bfa294c52c85bb1ec207640d589390eda1dcc38d870b0e3a0ddc03684af08fa424415c4f618c5e100452e865d022e181c5f388f5156a0c6c4f88a53121e07741448773153e0b842bc871b0e16238451383d920a63d84848c39507263cca829c3af12a6270425884830996100c2108613146a166c4d94dfd9bfa33d48184dfd8cba045c2008607121e18bc6fe81d9035624e43b687730e361c2c38e837700da12bc23e82b907020d042b784f917ce40ce4768fd7964238768208f0b17d10ae616e8359057205040094dfd8cba045c303890f03ba0a246fe82e185be0b826fec1170802181c32d865d0c5e07741448773153e15e438d870b17ce23bc47a88ed16522ad45908e1d11be23644548879109a22244748957193a3c2c1c5859d1bf938765f388f5156a0774144890f1c3a3d847eb856b203f0b5c1ab4fd787260ef27b0c1dd0512243c6924e1d8906132c20184212082255c5f44be197c21de26b2c41707a111fe2b7856d027611fc03649218286258c7c283530aea36240b3885f893e1632230c4f31b12149c49085208803045c32e846110be171c4378f011e6605041ca84590c0e243c20081dc90bf118432e811710be171c4378f01164a181c0a0890f151a35940ee839508b1359614481d906ae0b7c4724b258022359242fc4610b8e3c04437865d022e18bc2e3873d0c0e243c34786930d9e2c941c08f6110be050439b835890bf12044878f61028215bc70e885f0b193d86487801303ba0a246924f018dd23c026dfd0711b7d3bce6ec835498ff31fc0ee4b1d8bea1502297c015181a14ba437c4870dce)) (q (ReplayFast.packedGroup 6 0x3a1c594855710e223443d7850f0d52031c2fe4d95808a11026b4c5d309120a026b0cb6313f932de5b189f2994b2d8c443492182f2028c334862f12421a5c35982e90e7a23bc5c08b531b2a2924650ca51142a32dc512492182f2248487f4c0389021772494c48102ca01b2490c0a30cd218bc60189210d0e2942490c2e904a624a417482c700d609942798d651942050c16f89210aea121c3c784d90e4a0e5470c4ca18062213443c88e70b3a167c39e88ef11ea23b45a99115156a2c846e290729807028c334862f0e7a23bc5c08b2916a6329431780a30cd21cf44778b8116522d4c47a8ab5180632846b48e5699431cf447a8ab50b66444c4778b81162e23b45908b53165235946b0825b04b235a4650858d090215d40a18e2311d2236443c88e7219e16742cf8cbf19760dc40e480be9ad313e45eb805e9943059409d8575090e400c16f8921194200426b0c73d11ea2ad42d9911311de2e0458b8d651ad235842c64d698276059c80f4d658ba612244378f01077934be26c8d2e9ac312042ee86910d261b9c3748d610e6615d26b0c14302822c6c43c91209807309c0d08963180632965078a1f14a20f8c28387611fb6143a601c2532006175416e8eb7217e1b3c65249298baa075416e81f3037917f60228497088103fe14782e1037e075465f88d8814724a407f86c712721abc38a80a302f234ec2fe49298146296c07f869713da05e46b08a468bfb28044f68a47149e29543688e8b1ab503fe0518929022e05e433680ff0af2390c81840ff82f2028c5118a4f01fe295452385b313da26e44c2894b0cda18bc0e78317219213e484880df01e2275c0638bbd0fc21f943ef8b81170e2ad459085fd1a1a00ac1a28fd11e160f741688ff081ff028c0bc866d1252432427c811701fe35a4885837504a60b844728c031b6124a6051892913da05e45238a5b14aa1a646b0ca4f17f3311468e492982f219b40518bf91251321616b84f318062a3464286e70dd22c94695c1411a273e146364c85950a23942e98f7298070e541c98b25090e1b9c83f869097f313cc8648543212203e47b78f8a9253028c0bc8929149d2a162ea82dd150924a65118a5b148e16cc4f6862f0fb216742cf8928951b0b7c4904929839e26e44c2894b06de0c5c7c38929115e20d474682f49253073c2d98f87106a341c671882505ea07a41ee82d101923582454c1e5061521861ca839316491f663518c4507c912be53883708147028c88842e99b12397a0a9c73f11de2d4c5eb8a4881ff174c2448d64814705e433680a301fe13cc0a985790d5e045c0e6c5211faa15446cc856e82a705e433680a301fe113427981cd2082150c0a986b31b1231b42c4852282a705e433680a301fe11340e68a5113d20c940a982e913f9054e0bc866d014603fc22681cd14a218bc39e88ef16a60dc44768b2116e6250c4be89b102a60e247f09116889b1ac424084d707e215dc25741cd814603fc31781cd0d6636246368589180616cc1a58fd4839b18bc494862f17f218bc39e81cd16e63e1c8814209811602341d541cd91ea20540bc862f1c3618bc47a8ab503d216cc88988ef17022c5c5a98b7302f219b407f81530eee183420181cd1256445488b41cda1b2017a0a9c0a301fe1de436781530342321472f8eb71f0e239a0a9c1790cda1e3c6c482530d1e1cd40a9835b050a1d84392805f089a43620a9cd8904a6054c34841c3802234aa0a9c56b06ad03fe0bc80a30cda10c4317911102a608244f48a1f20821cf419284f911ea23b447c881516421eac24a89fd0b3e250c4be89b10cde070c6ad80ff0c3e073476644958d5e442c1298375151a0b8445485d505ba21bc6df8fb306ad070e1c08861186d03fe2cf861f0ef20af476682a31f86302c0e1821b008e1ebc3d88e8701fe1ee2104c2090b32278c27c84950002277224ac6af2216094c1ba8a8d05c222242ea82dd10de36fc1ab81411a55082631783250e7e18bc3ec8599143213e44d0875b0cde10c44ca90f5092a08224cac381070e27d4430c2d71b92442a24ad11d07cf23dc45388ef170206543b385af092a36b2104c59f11ea2ad40f485b32226167453a885b10c223bc5c08b1711f21eac35487b91b5a2b8c0c983e707621834309877704120eaa3ecc8f7114e446c31784310fb223bc5c088fd0b6623d455a9113162e23e43d588151652437413947d98c5e10c46894153a22205e433684310c5e26544d8897d128627a450f8a510e7a23bc47a88ed11ee2ca45a988151642229c820875d0b3a167c3b086a30d4a054c87d912306521f644e951239d9a1de414b82a1042d43ee0e185e30a1e35b40aa8c8a82a725f44d887c302a6267a4cad1110c5e43ec494c92912c226544f7873d224323bc47a88ed16a6445455a8b21223f1d7465d86a5222d43ee317873d222205e487d866ca23b272c2cc87d91431054e44081532233134c2d74f8b89f2417c29d841b082e03dc0fa8c789a2723d455a81e90b66444c4778b81162e2ca42cc859d0b3e3e2c68987c6a1f718bc47a8ab50b66444c4778b81162e23e43d588ed164220545948431223226f487d8a24a23323dc45391192237023c04585aea23323bc5c0892b222a18bc47a8ab503d216cc8898b1716a6445e2ce859f14ea37143dc41e983d21b7468b50f591f21eac4778b8121e9) (ReplayFast.packedGroup 6 0x15b424085f51c4a1c2c61481f511ca02b42a0419d8cd2284c1c68a2307c626144a5862f0ac224e42cf8373140212541c385b30ef2244c48888af111e341c41f85e90a1e141c68b809f0e5e13840ce879d05d603243f78ed6892b24e41c68a230cd2284c2cf859d04ca16cc1f189b9130a252c103862f0eee1b743de807114ea1fbc411882f0582125442088af111e17a47db8506892b0dcc50082650cd2284c1c68a2307c626144a5866f0c5e1584166835d08720cdc4278247000a111e1ae8e930752064c096443997021edc7db85e886e70b1c3578d6506ea111a07fc17901ea028c31780ff208a1cf4477883f148610e427c910d13f642c41b9443989f244344fd873d11f21eac4768b21087211968588778887324e4132859f0b3a25e44d682070eee1b74038882f05820f461ae831b074903fe07f838d8d5e045c2798579187615b43b981a10eda3f54240870b0b1230a41ba904c81ff18bc33486af022e0e3482085b30c5e1cf447786af0cd20f4407f873309b61db43b987b70e16263c347848104fe01b41bb8599059a27da1a2c599141103fe39e85b311da2c8447a8ab510e203fc1a287790c1a345c04489950542119445b43d18d5e045c334862f12720f443998567131e423434943d18b320f421c6c4f9071a15e461d85211faa0e3e2a38d98871b10e45078a1f07c60e343958d6c871b167c2ce83e309f212544fe894312fa26c439e88ed164223bc41f8b29197e12bc3bc838d071d12be4be89b10cde1ddc30f829f1ada143c39782eb066d10e627c85b30e7a23d455a911311de2e0458b88ed164221c4295834507a212bc07fc73d068a16cc07f88f5156a444c4778871107e1ddc25e86dd0b3e10e41f18f1708ca29d221cc56f02423a4c4fa43d18e7a0d142d980ff11ea2ad488988ef17022c5c4768b2110e215fc1e88439095f1de43068d1702f60a8425d899507c632fc78b8d6d033a3fa221cc9390e7a23dc45386af0cde1b3c25e86dd1d6e167c88d893904ca16cc39e88f5156a444c4778b8110e223b43ad85610f7a1e8453a88d508ca27d44748099059a1ff427783d7080e179421c84d10d5111962d9873d11ea2ad488988ef17022c5c1f18cbf071b3edc6b643458b6603fc47a8ab5222623bc41f88ed0cde267450389f30b3a167c1a282cd0ffa0dcc3bb838d0c1a1e84435852c86e715bc0908e92868b27cc4768b2112720d1486b8778868b09942cf859d133a16cc47a8ab5222623bc5c08b1711da1d6c36e87a114ea21ac46a82cd0ffa14b47788ba5033a16e42f484990d5103fe3578d6522160dd416382530bfa03fc17088e8811f0b642324089811e02244d2840d087d095e279852083230724862417785ce142a07ac179014619a4317856102ee26144dc8a4f148e284c52d85b301ea295434c86d10322280483a85f707c20f5c482890711fe341c4648b21068a19dc3bc84bb1bfa11e20c8ca55045e293c36885b3142626e44c2894b066a1e6c45c8911068a32743bc84bb054205ec03887c310460642117c4af0d71064634c829b16aa19e41b988c718ce22bc63b40f582ee296c0518c7309e6321450082cd01ea362463681a10ada0484240848700da04d409c8b2511ca1ba4162825721f207d41c086971f8d03d650084f302f2291c52785b3014619a4509862f00ce1acc163811717ae24144578d0718ee0f4448288351212167c2ce90c904ca0b341b384f3149e26e44c2894b19163aac4d58dc301860644027831505e61f240df8121045e15d45ae81f703e601cc2fa80f511c9321617486b31909322e6338e350f861b7484b4c7382ee288c52d80a30cd2284c0bc8a47149e26e44c2894b0c5e1f661f185b30b3a167c3ec855b18e61a9448288af111e3dfa639c5b306e2371463387c30dba248445c891118e524861f18b8116523dfa468c50f0a0e0324645444784a60b842fe88e482ef05e40518669040e18bc2b081772076111c4d689791486408450688d11489111e0bb81792076028c33482070c5e15842238989137a294452b8a152112234639e855791de23d447688c5156a2c8464e89571e160a8425d88b7080e05ec3e38859162220cc0d181ec888f05dc317873d0c5e23b459088f5156a23bc5a9879b136a26044a38a4d222a447a115c07d091905de0bc862f02ee1a5c1158cef149108ae0bb89490d661a5c0bc80a30cd218bc11584f31b1231b42b6815b076a3f52115c73d11de2e045a9875d194105de0bb892102f218bc22341778456045c33780a30cd2081c31788d102ee294450a8a250b6632fc39e88ef1702328413a855691a313cc6c48c6d0ada12042c48fd482ef18bc39e89210c5e05dc46841f58baa21bc0fa801291a324b44b28999224227f20fac6e903e908ae49081790c5e08ac223ca490e7a23bc5a98fa68457019c08b8921014619a431788d109e61e94528805f0b661cf447a88ed156a2c841e8822b11ce03dc16d8541088e0892115c5d504a23adc43786cf0dd21de458d83811f6a08aa1e8c5d309120f446728a8291a3019c49080a30cd2309c468805f09f215bc2b68ceb98462c72468c62f0e7a23bc5a98c270342028c163806b0cd22344280856f0ada04fc2438e191a5d23466758ca50bfb0754128828e8aaf253c4c48a51142a28942d983e3197e1cf46b681c911de23d427184e10f32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c008445189e6045c6e7848708a215d4053852491070e5c6a54865811226740448951011221941cf81f490cb022431789950f12220c39e88ef16a60e7443248838e7a23bc5a986e5184e248463887b119e2339c28084810ad61a3c036873502ca220a4cac089132a26c63c4899c932b2654044499d8dca1df24cac62f0e7a23bc4a8839b03ea35944ce8963132926766ec89950a020b7c4b78738932b1e8c473496f8e66050c68c82e0924f0e7c4a849218baa1a3c34681b91b09220e05a8185073a429a3e4c0150f9121960d089510f62408c833485f8112215e1cb89508f9300443d845178a2e28ca3d8cca511cd1b361cd906d002a0044474461f996e2852042c085151d042e060810a8bfb215c78545f18e5e38e22abc5b30aad159e35d857f124e1dc22abcae302161792277c14300f912ee2798aa8892b0e1c1ae82cd1f5911fe14082e888c3096c0de4373938e2d8c4ec434b97022b940e8892085ab027c06542af98ce05e674382d5151d022604481791496294c2d9847f055e118425d8a0506b62974317831b059a1cfc55b88ef016e2e045c3834b1bc63f541b94461855e11fc044817914a6125423f82af06ee0dd469880891272258c4708e4b0d8a045c0bc84f3187611842b68aa1068e0d040a0866d08fa1c2c38e90f91e65125672586c506ee0dd4698893912c623846018a5d06361252157c47f055e368404481791496294c2d984bb94ba15e449c826506e510e663387b90f86220c0c6911886e718bc513873d11ea21c44778b87165228144c6895313820c6c84e835d059a3c0c4ac8c6f1d4e19a44dd810b0392285c21c837311a10abe23f808914ba294c0bc82af09760c6c24a89450e2a1dca24aca2714ba2964317873f11de2e045258c890d7223d455a8815170e2ca42d9898d12a627047e58f03092912ee0448a5902f2292c52985b314ba26344a989c10c5e15e449c8a2704ca1cf447788f517022e1c40a8ab519120c6c1ec8fcb092b285c33489f12092073c1ee849521d216cc633806310ca2a3c2cd903c892b1b4c7fe42af8d5e125449c82af0e161dba257c1e51fb911fe044847e892b258c0d088e104b60b746d88357030604ec4a481f488ff297431785f088cb15d40b2885e871b0b741ab42af84a6359475b82e111c1092e152872483e3028c45c40ff855e0d4a07ac2cd0ff9035663e88ee81472e045c38e910f6d022e67b82df0e71022607a808b0af213cc07f8089014619a40bc862f187615b455083b50bea1c547ea815b01aa3cdc86540d58af230ec7ea80a70ee613cc290856d02820dd472583411b3211fc23e81090222239459281f10621022e3178179014619a407f80891426291c51183e314aa293c4dc8985129640ec045824b122624444578c8901aa30aa125d0371401022e3178179014619a407a80ff0112288c509808b148e0f8c52a8a4f137226144a590c909f215b42fa838d204a0744125438d87020b5c6bb855f20bd022e5118a551426291c52789b9130a252c49c8265049640c41c3808b1401092e81d8f0b122624444578494811715f47258939070213e416b8d771f0a0d442af856b049614e2044c0ff01ea028c33481790c5e1194044808b148a290c39e88ed16420bae8588f0a811718bc19a873d148a28348108a43135a40ec2b088ef11ea23b44628ab5164232744ab90571e160a8425d8407116e13e440e88590ada20cc237829b04d619da044c62f02f2028c33480f501fe1194044808b05d613cc61d896f0ada3f542fa815b1846150482042eb949a283c4a1897d136240ec175408b81fe02243178179014619a407a84652076081c2b084af071a1b4427784f3187625bc5508fd51a721c540ad904d11ea23e43b98c23195a2ad43d5835b222632740f285570622022c0468315075913be2b0873d0da223d44388ab5222613ba1c6c4af01fe02243178179014619a407a8465071a13cc61d896f0ada3f542fa815b184620145f4438da076081c5108cbf0e7a23bc5c08c5904ea15841c644af814619a407f8a110112435c3668d38811318bc0bc80a30cd203d407f8465207602245268a0f12c618bc25784f3187615b409d83b5208214845cc8fd4895f250c4be89b105d7287c39e88ef1702322462c80d58d3a2482044c0f50c5e05e4051866901fe11944b1903b040e158417584f3187615b409d83b50a423f5406a873d0a8e23d447683451fae21c455a87770112444c5ef8557145d0bae33482070c5e1584175873d11ea21c455a9113095e1b44277c55713420f8c78b44af91de2e045108cbf18b209d41c642eb92d21cf447a88ed156a2c841754465a076081c2b089390af2099439e88ed164213bc257902108c912be47782070ac212ba277c73d11da2c8447a8ab511de231481d833509de26b45219021141a29143bc90650c1a16741508407116e207442c829b106513be47784af871a2e044d8897d1286283c5268a1f092b3224490438d91ea2ad44768b2122260bac1c68a21134212521c6c8f5156a444c4778b81162e21c41f18f171ada1cbc1c644958da2155a1c6cb2907c6143c49080c708720dce26887b11b290bae4ce8a11140e3c2c4ab8c9d0b3216742cf82a10f4221ac209852d07ba35b20cec121070e3a4a07fc0ff206205e407f8a47149e03d435780a30cd213e40ce81a10ade) (q (ReplayFast.packedGroup 6 0x1a425690d48113022442b81c1011202fc55e8782817f070404485b9038202243c181c1017e1c543d28a55096206c40448a5b1402288c32e89ed137226144a5895107022d8c48587ab11fe20f44828835111e414c1668f03062e38e475a900b0482090c77441b1811206c442fc7891be906c60e0808903621e0e2f98951073e2c922f9c39d12a106c60448abb011202fc6f2808301021e0c279895111ca15ec6c485f30e7241ac6c081b08be7172c2f9826306f639ba3c1c5c70dca1ab43a2860717261e0a0e0c85f038124ae1cd807910df140454647a58b8e21ba0e0c0bf0cb6379404481c10d7e1e244d88a9515322af449c857d0afe0a1414484d90c0e1c9439985c90de62544493848d1f3d07060448951011202fc0e0862f1bca19cc32d873d11ea2ad43a2839f073a1e9247ec49f0ae91e9655d877d1dfa004406b8013002a1b3c46f8d2711b11d1637286ad08fd070605f865d1bca022431787150e161d1439e88ef11ea23e45c38ab50f5611fc3d2894f131226f45288a0314ae28944f785bb1fa20e7c1ce8b1b09620c946378e991d6a3a9c0e08eae8e8b1c2c0448715070202fc32d865d1bca18bc279847f11ca15ec2bb87a5129e26244de8a511406295c4f78a150b760c943a288ef11ea23e455a87ab1fa20e7c1ce892709623d0c4ec89ab146610344ca861291cb30ec7ea8183209911fe2e390710d1e17fc30343e592721b1c6be40bf8112215c05f420d890e08348418a7e8247121c23f40bf8112254405f808902461e24123420d929221ba091c0bf149e291c04481230b72254438587150c5e296c51185b314020d843b08905115e0f9448587ab1212229c5b98d07137226144a58381055e284c33489ed12560e7c1ce8b25096223947f28fd10d1210e40c9820c91cb07d4243908119e2309c2b642af8b661d8448288af07ca23fc41e888f07c62b942ad85070a1e1a9439784e106720cdc0a7819f055d16e61238950849b1bcc3bf4247873e0e7455d8b24824702244a882470c5e02fc52d8a4714020d846478905115e23fc41e8d07106a2d4c8738a4f049a048c228c95913d9048e51883810c5e296c34c8a0106c219a4509840d1a4e0f845d286d50da616e40918d111875048e5008a5b06c236241328207070228044dc8985129607b45888123212509361c08b171401091e05f808914aa26740448951017e296c52a87150112291c47e8c031172045c38d86e5149e09346c48c711d6e2394123866d08a20e7c1ce8b24848f28c42d9862f0cd2284c2068bdf174a0a8c123445d8aba1492126c1a122120932123ca01059a0e0452a8985129636246388bd70256099475b88e5120a068c04c8825048e139c22e4c0381121b9405f8a010f0a0e0458bc84f1e8626ac4eb48fd940201bc52d424d849a30ea46bc2d7072e39dc69b47b18026005444f437d9c5e24e4363837c8ce719cc3d840bf8112215c05f434b8d3a23f20d2c95913c102fe044834b017e2af446b8673034a2d7c49c82650cd237d4317873d20761df44a886cf0de60e0458b831b0e7a23e43d588f5156a23bc594892d12ca27f44cc89ff13ee33ec4fa89dd1f7a05ac57d8fd10b7e3aba339c4f90efa424455d89510de619ca5ccc6cf0de6035c0098011002a3bf446c8bdf113d235e044834b017e37d4317873d11de069481d8b5f1272099446b8b1796be23b455d877d12a21bcc58b84db01e92c5e2bf857d15c70e7c493d0a9002a330246bc9fb125a25944cc89ff13e63f2c4fa47b189f21df455d89510de61ec429747f795762b8a05fc1a5069640ec044862f11ae1cf447788f511da2ca45a98ab5209e253c4c489bd14a229245018a57144a249c28b87f709ba19a43fe8afb13de0b4c7e88279064a2aec05f816b19be2c6a493c4f90efa254455d86f30f622c6a46bc62f124e2924501873d11de2e1c46b866920d12b8e3be895115531bcc1cf8b1a91af069481d89270c5e02241a588d714661cf447788f90f5623d455a8a57140629444de8989129e28542068bcd0c261b4c36a8995970e0b3418d835d1d6a1edc80e8f5a924f0694317873d124323bc5a9904e91af13cc3be8abb12a21bcc3d890a50a8614ba3d8c18503061ec42ba47f7944a13745248a8b142910b605280fa869702243c48715022e1c740d2903b0c5e34e44778b8116a62e1c21687f7209e253c4c489bd1492280c52b8a2512b232241a589ef0cd22852432ca03101b0d7418d82cd1e451fde61d8fd5209a060c4a847b1a1222c72216c83f170e2d4c5c0837b0c5e413c4a78989137a29245018a5706ba256463782cd0d7227bc0df86690c3e3f2c5128d89051e08ec19b838112a106960d280890dca1c543be41df89e615bc8268526834b02244ce885f0e362194279811701121b940d281a10ade442412641a58c5e217c0ef80890cda081c3c4871b10ca045c3728d891d6e1ec4493873d11f21eac47a8ab511de2d4c47684f30a0619bc3ba85610f9212c46e7848710de100c1e580410aea16c42168099209a3f2429581730702418c306861305461b8446e88d7101a07b400381a50fee1ff23d8c089089b0e746a541df90ca113442f84f3022e022437281df034215bc126cc29209a3f520efc08912a221946c480890f12217c1bd86690dca3adc0ef8e6f049a18bc5f388ef16a61c6c63887b108a2) (ReplayFast.packedGroup 6 0x31e23fbc15b055e325412e8a93062a1fdc3a7854d19ce2d7c6988a0319ca2892698cb5f1a6234dc4fa89cb14420d846c2c387032a17f2673c77d0f022aec3798d84992b1fdc27c85490a72105c157815b0e9e2a4c3c581af18f3325467341af89f214ec2e386ad0e72180c05781af18f1325654987f71dc20cb45af80011a6e27d25afcc95144d2a4e3fb82af02b61d542a68de116be2a4c12e8c951a6e33945014d379a6232545eb89051216223c3d591010da2436c6a189c6992b297c69b8a0496bf1fdc157815b0eaa15346f08a2513ea287c4e58361032a0c645498a2704ba0e1c2fe8a209527056c81647d789d2325212ec25d0b8e1ab430086031e8a1f5a3acc3310eb12a3636186008fef1fdc02f87f710432b2c3c586f10b711fde3fb8a1f1ac223fc5af8a2d09ba27f4157815b0f161d4407a83150b6236c23fbca9315320abc0ad8d2f17ae23fc59088210b62171c3fb8e1101e920865eb88ff16422a3451a82cd070e436c3fb812b0d9e1ab44104a8d97ae23fc5908905111e137462883d30c021ab43fb8a8d14b109762e386ad0c02180c7a281db03ae0972549ca9302b6363c3c58e150ab1374e2dd8f989b9f3d146cad0c10bfe1a4a549cd9515323654157815b00062a4c2aa8b04952734bc6e78a930b8e1ab4395860107a635fa6e7ca930b7637265f48a589b7f16645134db1801a35fc0df8eec9aff35fc5eb41a78662069a6cac15b1596363c3c586f30de215543c08d951b430e7c67d4d958f161e0456586f10de6416c7d8839f183e00441668df2803f0c7400f4d399a0e3d9c5d281bf202534c64fe8a1f1a62274a157c2af0f162aec56585b9055e1e2c3c08abb15961bcc0ad87510d9e2f6c81d8d39209d361627c85490a5e060c0c28b1d0ae936061cf8efc9a730e04482888f1a720cbc1cf8d43183d34e647f883d120e23244fa8d391d2603d4237812109b615d269cca1d15a62882673ca03144a297c857910317160cc44ec42af855e056c5288d61120a223c5af8a1f200a2fbc3e6c54d16090abe157815b0f9a339c3aa47cd855e15342a487cd1a210abe157815b0eaa0cb465642af855e34e454c4d658b32281269ccd2f1a2216cc5494d3793b634c6166899695270b34549805e855f2a642aa82cd055d339e6738d3114062f5c482888f1a863b844e34d31865a000a673c9f50d760cc469b47cd8f9a27d450189c717532f5c3eccba91a851f3669b8ce7059a2f5c482888f0f9a265c4ae89c9132218cc3ec89da95272f5c482882509ba2a4a157cd2f1a6234bc02f8387055d34de5128a2713962f5c5b88f469a63292c7088a171a1716cc1f18d0a855f0d1482285b307c618cc685836109ba24dc4d28971055d34be5138d1f8b3228625afd04114a52a6684f8a04911312b425287288d77000c4fa42eb8c76279a0adc08905d61c0c2798df50af21d1c2918c3b0a42056c08b86bb21c11c0e04486590112199c38147099a3e3412381c2eb01121c2448087870f020adc33289b10e062af45af8a990afa15fc1ad88889a0b00642808b170ae9222681d839f1f62416c4938c0d19f6004447487370d4e0b3444f88d911120c546824709811219643844d2981ee1a9a68cca1713e226fc4ed4d1193f6292c50e89d1154b0e1c5c547098112199c04482eb154a27f450f8a53148627a41668665141e41741ae8317106a34142d887090d5e1252552c089195a19940448ee10c5e2a948874d0b8e62141a552c5b3000627d44ee89f3188e271c1f189bf0e5e2a92656ccad213933f60d084f90ada1ce42fa85d50a823c9c01e4cef94062894673ca5f19cb276466fd0af1715330603c807d00f6249a556c3e3142d1ec600887b085d70bac0448bdb0cce4274556808914060bac5ed8667000531160d5803e955b2ab404482eb17b6199c6228cad8006427a622c0890cb20bac5ed86670cca18bc56c854d000624b44cc896513e6311c82189c697a33d9c4824ad989f232b429d4aad81121964333904513ce27ec0448fa712161eac67e8ee113a10bae04486670cb2199481d82eb13fa27a45218a4d141e42cc52847f797d21b4486342eb8fee022433391030fee0224333909d0112199c3fb8ad90c5e022432c86670fee0bac8878aad0d321b44649909e955b35742018aad15b3000c4ff4aad8d322ab44ab42eb81121964332862f05d6290c5268a1f141e294434c83e30c2229c461542eb81121fdc3339103011219643fb866520f6330481d862f209e241447f88af1a0e2c845e8911305d62b6450890d71e152b6662289ff136a2b6485682ae85d70bac5224c4587c626de34c8c45136d330651289f5144228745138c850d32324a65bc2cb0f6d32b629c85f518e5328651a86d1145d322e8108a4a990b28843688a268fef02243c5878115761df43798703022e1fdc27988e50aee15ec5714acf93fa290c5268a510d322b4c56785f68fef02243c5877d0de61e041c08abb0cb2199431787f7073e416c7d880d719f600441b088d9113e00c443c884d055e23a2364c6c90afa1db263ecabd164931ce2b68d0b0ae9308e064810a98073ac45184b9393ea2ef44e34b17898e1232241c28906f105160408019090605142ba4aa998de33ea54ac6fb1ba52a362dd80f48f0713246944281890e0a022dccaa90f0107060bf8185023906c62408fee817f))) (q (ReplayFast.packedGroup 6 0x19646c9878b0b7e0eec55d89d5183e16ec638816b214536fe6738a890d9a38646df4e1b8b622eaa70cc6611a0e223c62883d3034e0eec6fec599142e349c52c4dbf8d9a339c5448571111e017c54fcd430b32276a3c3c39b0f011b3639d86cd02b116b62d68a7a8d931e1c54f86c91c9536c66d8850117551b363668dbe9be7079406f8cb48d9b1e2c55d86cd0f0132d616b8cb49bcb33dc7a74da1911e1f8c41a891a93871db44e1876e960b15543358b0498ef12241de46cd87321b32544c73b02b22a241f2c78d07ca34ea5adc2d7061a2d6c1894a899b42017c6f98de5126e26944b88a2d14562f5c2d98905115e223c6a189cd065e373c50483e30c66156c63b85e90d4a2a226f2cda10b3237926f9cda11a3e3792530c5d314c137965258a2717ae241444790391a860f8c4ed8a171ba70cbc6e7c55517b1368639d81590f162aec3c58d930f020e6c6d08b1a9b63122412d80789b431e2c6c9878117b641b41cd903b002234dc00a8efd00c2227c46f84dd0d3231521ddc5c707751d6633387589b3f31244ed4d7f989227426b1c5ff0d1d1c9e5eb8a56894f1c9c25387209a6f004400a8d36849b0e743c5824c91b3004400a801311b134de00988e89a4719ac6914d318b8e1ab48384d298f1a361a68cc35d059a31244ac89c499cf1e2c6c34ce5850a1c922b8c78d0cb215c43a74cd58f1a2e5e6c380028e0719942aa8d8e870b3c0c2ab4369870a3a4a0acc22d149e0da42dd8a550b662804381815919aa1d6c5cb4ce1819214221b4c22d1462288c26e8a01041208b41b48a5a99ab296c5498a4686d308b41b490c88b4f18d42d34cad802e32b2579c64315e52f7e3198bde99a70b6c7be4ccb85b63352031c63500c5265601b899492370c6448d47c5897a1f12629c6d71c6d02360468c52995f17b46cf412b859a04aa656c2db1a512dfe3218b7e9957303477c41e98c6a07a264ac51f21c131e616e8f1898e316ec7e84513859a144a625c7331d492ee63998bb8981f0b3485d4c0398e20682585c5d119952a6e2788caa950f1714657497b8b96334a03bc4f700ed22761018a9a8a0b175454342578af2095a248c4911d0912562488fcc851b17144bd420b8782227202dc28d00b5082616689ba82171ad47754085818213747078de30392042c02c8c6710fe02120acc159041626c454c822d02b2082c4d886af02b64324697866f0eb61584166835d06361d0447788ed11f22dcc5c08b29170e20fc59087ab18de2c2c1778ea7037e030424a8eeb04121414529420986363a9c1ae82cd070e356c6f88b6f041225c43e24505931a27047088c0f149512562d8849514a616cc3018a4a8417056410589f70b3228143c48abd0efa2b043798da0841705641058c4b059a0d7418d874111de23b45c38b2118de0bbc28283871c3914160df822d0e8223bc5c38b0b16522e04166815b18f228b44d28971145e28d42dd87890f6e2af426d8505192a28ac35f87f70c1217242e5877d1582300c00e4c958c62378c0e48c8911a131e61668df11e3e16c481d87890fed312e1168a4f1462295426e82cd0b761edc4888369206e29721b4c22d048f1e241238ac084170564116815b1446287c8308c05059a23bc47687b71642082c51383871895082e50c8c0511de2e1c63781bf09b60b341ae831b05de25b44998789157a082c07e8369143a1afc67086090b92172c3be8ac111d2300e379907700210da62748c0511de2e1c63788f90f562e041ae82cd06363d7c6f181c90fae1f3c41390fd0195082e4e58fff11e105661168369172e08b41b4820b01fa05625cbc22d172e2d9a3d2c6ad0f492e5e337815b059a0d74601831b0e8235244778a51129e26244de8a3317022ca45c384dd18de0bbc71c81bf0182303c5cb8a48981f18c47078de31d02155a601c2cd02b6293c5188a5b09ba2f5c6bf890507a6300c2d885b30776291a5b3ca2315b73184512436994023184501415982b20da24ddcf9917ad056616689bb063635245288a3302b2295a4ddc2cd149e28c452d8a5509ba374c5eb43699446289450f893313422864510831b180a3ebc1b082cd11de1a7c3508b53170e238c1b482ef09d238aa105c20b13762b6a105ca23144a24cc4d0896d1432272c51090610636318c7d7836111e2065416688ef11f21a7c350838316a62e1c3db87ab06d2358c27383ad0f723c1c10549bb859a26ea56dc9d718c227624ddc99706ba26ec52d4aa1a1ae2e2c4e44a938b8e1ad43008dcf0c0524061c38d5b16ce3a4a384d03b0f6d1b162a4853b21a214e212ecd19149508b6480825d02b61e341168e2508ce1dac6c38cac845b09743c6815b0e9e15c411684f90ed6119c55045718f1a2a7c35f87f70eda172449c8289050a22f48078728845b240412e878d02b61d4418a8e151b0e08b42be857f127225043b7835b050a1c8426187010e1201fc15b82b501f60c4c165800313ea27dc59589c688cf15f42bf893912821dbc14283ff8e52130c26c422d8f1a1db4550877112821b1427f815d0ea21d3c1ff8571079a156460784c5097e08b4233490184ba24043c38781056e056c22f89b115761d4418a8e151f620e7c82d8efd183e004467d80d700c223a426e80c711be0d742dd82ef01ea20c23fbc6c90d7e2b6a157cce70e9d097664a8a93055e056c12e87f70f16) (q (ReplayFast.packedGroup 6 0x1d45668626854f19dc48a877883ff007432683e510de07fc27c8b5b17ea43c415341ff87ca21bc00e864d077a07fc3768fb90c4a108c100807c877b173c2e88bc711c107fe1f2801d0c9a0a9c16e8c3103fe004c37181411f0a0d4c1bf806902ce0f32153c3e510de007432688b1007e13fc5df8b91078e0ef42ba86ef0276189c2c682a7095a1294391403f807e01043144bbf8ada15bc0a08a61078e0102458c86f08b222c43718949012625ac09d907d16852e461f28c27003a193431486250dde2bbc12f81411de52dae00a801308cd2d6e2e785d108cd2a265138a1713e2276c00f8a4a916321bc22c86f9002a004c0208f39116107fe31381ff036643cc6db4a71865a3772530c62915de18924dfc4c7098a1892499c89b181a24ca44dc32d113526d62dd867885d7305c50682eb14852686164827b050a0d424bbc28b03c125be00d8e5c92670b5c1968cb500ea0c32467ca8d0c0212840364459855e0504437845900f10abe03f808118ed007600e808b0f1619cc15742f3818e0bca43ec8d91a6e070c60f89bf0f611f7e6428a1e8d9b251c4c089b5100d14c649f8979135a201a233c041007a1502232c5491b5d08de1d090d283ef0b140fb8236869f3584528422d8cce1f32045c08b0459093e2e5887c81ff03fc1ab408b803a0d3c2a486650eaa0f9427c82d719ea38fc232846712ee022c20d84170082093c0dd83511bb215b45e0848d09363afa233c4f90b961b12232c01d09f215c436243f38e521c7c15582c8869f0f9400e834f14be289c77089db0fb236fa1a7c467069e0f941f9801d05ae33d42328a1f1442272c4f08a07144a0c8c0ca863b06de17f41c087df0a62050c07b86cd16b51f7e512836f12da26844998a1d0ec2073c5e845318b92172c474446587e6119400e85b117522f5c4e989c9138a27544828b6b0da218ec683860d0806312a232c2d7003a27bc50a90890a62276418b80430b92172c5c888e70fbe050c07b86cd164210d45ad434f87e600741a7846508ce14c44678a1f126626844b68a1d1396281c8758c152085233e00e82d714c233d427c857119fa37644b78ba9119d14c651289d9220e29244f78a150e5e007a233cee1003911963c6853087e700741f985491511103e07c8c0c87e7199c233840f08ca41ec1f9801c8ae30b7479f44678f1a119a29bca710bd5103e00e8cf50cce0cb43aa83f308ca33dc29b84f90a82037c6948ee1081e287c4e98a511a8610de4758bbc881f007467a8667065a1d541f9846519ee14dc27c854101be34a47708437122624443f18b53209615c42078a1c8ae32f5c5de89d8886f007467a8667065a1d541f9846519ee14dc6948ee109f2150406f8571143a28844e58a07144a18cc34c879b032a0c641b785ad0fc2041421b90e68ae315c45d48b6b939227546a889d08ae342244ec8a49142a295c3bc8bbd0c660e043f28ec316d5119600e857108c92e464ec81951a290d3e27c85c71c3a1ab47a2834f0ae9119627c82d7065a33d42e485cb07aa050c07b80b508ca258a550caa113e52c4e656816095130cb46d74a73940a289c166825c82cb097c1aa40dd82ca0372536c32d1b51270e2ba8c690add14de2a485370f6a0f2c65a81f300f925de23483c51625226e16b8393177d1cc60ed86088d9b050c27c8ee101ee0e4c05a835302c60372364cb911779159e0788bfc8a63159c4e143f385ae33d41968a610baa0f544bb814301ee0e545ae8075061d0f5601e803f061d06c63988c5a834f1e1c30b4113836201b2086c6c107e5007639d8159021a00746c9878b15761e1c77e401d821a28645168a890e76056451a8cf914662f5c482888f1a86273400e86cf1942196470e86ad1b9a29b448f83f8803b28cc50c8bd7120a223c6a189cd11fe2c844b889a5126e1de42cf859d07020e244378a7505ae247c1978f0314120c341fe8bab09b613fc283801d07aa066c3ca410d95121cec0ac86cd034e14c43648a5106de1d84482888f17de19646c78d930f161d4455d810d0226035c1cd8daa8a63166452941a7834e1b3c56585308c2f01cc60682d714e514c63668a89034e15c46d885991382263426e8dbf120a223c44d8c511a863c0c25e859b07a6276c70e861714b2103436a80e50a6136c639d81591512069c2b886cf14be42242e386ad0f4a3c04346868f1b622c6a6fecf8504bd069e0d3873b02b237ce1cb9010834f069c67c89050b3236fe5eb8a5e99f315c4544446788ce34ea5b5c2d706152a7e3d78c67008e072c10e499187a610f20d3cb6b13221b3454481a7153e36fc5444a9f911e2a7c2cc89f10c76185e48f8a16834f2dac3668a890e7605646df888f18a22a7c1e981a71c3a341c44d84dd0b32285c52c840d0b7614c46f9861696d726443668a890e7605643648ce71042223c26e8d4318a20f4c6fe862f1b1e1e2c55d875116d616c439987350b92172c4128cf900c137f66c9878b15761e1c60f49918d9a26445448e19111e31441e98dfd1c3b19641dd4dfd9a0e247c6fe4e198d9a223c4c88a89153e36fe2b8805e93232a244c886590f16385267cc14319f12dae30286011cba243c4a6906d05ba04ec1ac49918e7605645448dbf111e1b345b586c90fc626444ec8d930f162ef455d80df16360e5c0a08b5a9323341c4478d4318a23c0c4c889c507a6) (ReplayFast.packedGroup 6 0x15b42b785f5024215040c080ad1db21e141c0828fa1263a246ed4263828a06bc2d58a0100ea217c0448a3114aa296c52785bb142626e44c2894b09e615841bd82cd10ce15ec6c48bd713761f5c132890511fe242c27384e9024222bc683883d0f5615d42cd88cf148e25340ec84470c7627b416381db0c120a3c640808304c5111e20685bb179a184c36786d50da626cc3c280710f7a0e0441787ef0582111a467c6330d122f7c0e486d50da629da433c145035e16ac42f8a5b00ea28c452a8a4f0b7613cc2b781210faf28041668361137226144a58bd7137623fc27384e9107a303c849824104861e5479745ab880206bc0a284f30ade050481a8b25041b1bc474e41af835e15e4106852b1b12099403a87750ac21f5c56c854718c229444a789bd142a280c4ec863706ba0b3418d8b85032a2adc47b88f90186229c3d585af1d6a12d426888670b5521963c287050f0108360d785790fae01d46308a51129e26f45198a1514ae280c2dd8637180a103447788f511f22ad43d58d270c261b5410647d7835e10066c483fd872e0b5c74e8f850de61bc40a0861684af237437041af80ea13cc2b6856f0bea1f5c0d78541015a06046068ed908023a740ef8f05076906be0d7825709e6217c2b7812121720e0418d874111de2d4c41f8bd71829095e0d788e504ad0e6660a8eb91809095e0a2885f09e601d404481af073215b4237856f03be3f5429080b71b320444432825720763dec3c281e50d9e2b3c64f863116d106be03a8145011213cc2b7856d027606bc27983b5211e43dc4a681d98b96076430141af89e615b43eb856f0282342409d896300ea051404481af129a3f5429088cf0c123664088873507fa311418741af90be13cc2b687d70ade0504684896300ea06bc74e49958c6218dc50641af8de206bc00987b1163622e43cd88de901b2d2c03687730512180a3ebc4f30ada020c640807f206a077a161c2c315c517ce62f8c04873313cc7ea85210ada157406980cf119e17242e5880d110d0a2e64f8ab91b59095e5218a0d13f618dc166831b206508363698994835f1bcc5cc87b10c62035a091c2c704720a2c391407580ea095c4258123180608341cc86450e8a14640d7420d80ea095c2e684f3041a212c0918c030dea0fec2f9857b129241c41cf8caa8dfb23bc47c8b530f560dcc5eb85fb9e86280a2f9c8e510950e6642585cd09e629fc2b788e5030617ec25641238dea17341cc8123156632aa12bc07509e617cc2e286eb0c8a1e145fa8257095917ce3758785073e01d437e86eb0f0a305c2bb84f308ba0e74655445d8106109c793822a860729244d389ee816304fc4e140758162173437e84f31096300c10684290f260e7c03a40b189e617cc05885c50e721bac18140b18be613cc05887d707f61bac4c340b18dd6305c2bc81450dfa02c485a8c85180d02c627985f304ae0acc05842578102095a159c785073a07ec6db84c50c5502c63c286fd028a13cc63985750566060c82680b11ce60cac22e4c178dfa13cc2b683b511ca402238ec5cf0ba201e22f9c6450be517ee2fd81168be71bf427986eb10be2544328877d0e3a1c5408b88e50af636242bb85f3073e249c115801706f6305a642cb8716a6413c63bd079149131a65a9883f14f630567498a02973717141f7824f17361ce25adc5cf16b51bf61cc8e9d072e0b5c37e8d2b0c2d2e6e16f803e95c713643914acb94aa291c34c8a5a92d718f431f89de828b30f40a2486f83260e9a3a6c19513a1095e3c28183138615d41e38986834f1bac5654145834e13cc61881450b9a1bd45538f4f175625ac244824d1bd5051627981a718623054197832d028a17143238f4f0e9a00fa0a2cc15034e13cc12b886f076a1f5c1fd85cf028a3ec439c878105f21d24314486f89e6069c5d585cf07f5095e197825710de1d2c0d38c69173613cc107878100d6019c571486f89e614842928fa90aee36646828aca84af0cbc0d3839704ae1d2c5cd878718d2185a12bc4f304ae21bc7d44c69873a399a60acc15205930c616c903e982f098c842422b8456310a60ac64d034d24562da8dd08457342448a822a834f1e2c0d34879873a1e1242ac3171389083e279820e8faf0efc1fd476783921f5a339c0cf0a49069e5ed8abb0ce638b40d346738ce639d20d3cdf5049a361c0d3878107020e7c7d8905b01ae004460f8b1b1dfa33ec0e1832311be213401888791c9e06541b085bb10a2213c42a82cd106a20945a988a70bee35bc6e184e70ece3c1a5fed05d13f92fbe25581168e9b0fbc72e874d1f512f461b782ec95fb197c57e4bc7937e15d25e0cac31cba077403583f8977f07ec1968aff1b3905162ba856d02be0512495c1ff177e1e2c3c3416582820e6c03f8081125613fc2b783cd184e05925dfc1ff003a19343c58d9315761bac6db4399873232f25adc6fd0846189247ec07f00f20b7c1de43e59862004a1decdfd06b10b8612986b30d1d07fe00e83e503fe1ccc2e885cd077a050c4b184ef0aea309c041847d05c10ef63998b5b077913be0a188fd12c507fe00e864d09de07fc1008fb8879b37641e68b9180d2375a277c01d0c9a22c40ff86ed137e18942ba842309dd07fe0ff801d0c9a0e5425642e18b1a097c0b382e0922b131c2628b0a91fb23f46a348b189fe140401f44ad94c2)))) (q (q (ReplayFast.packedGroup 6 0x241447f888f107a3384781806514020e7c8298b250482090c11f84b11dd105e66308c0500ea0a3c0bc8a33048e13741184179848e01d443b81791466145c13c89050dd62dcc3c28741073e0c541928db70566278a0bccc6102f10ace5ad906b0f0a0e7c5d08e730e660acc63942798c5e1cf44778b530c8a413a0bcc28f00ea091c43b86eb06fa1e141c0839f16360c6c3a088ef107e05e42e28439040242045e38121182905e643b86eb0f0a0e7c58d831b0702295c0d78a49140626244a789bd09ba1d046f888ef11ea23b447c82d316522d4c3d58e0f18a23ef41f183dd0c3e05e425d8c6704f227ba1bec4dd0c5e1cf44778b530c9e191430f8a8b14910a3e03a800d15b5091e006807510ee3a7416b86f10c2e02260a083cd02820e6c1a94075848e21dc044807515822af46c0408995822af41cf905b1f62004446f40759ab22af404485bb001a21dc14784dd1f2a2b041cf8cfb00ea3012147cac1157a0e7c69b4089801a287c1be84dd0f1202241478c048e1309f412f46f38f0e31f2339c1fb15f115ae01c80351fb225c225dc1fb1f41116e3db8bfe80530f8c014444d94260f8c52344398b8a211a1fec93503b601b21ccc6470b8a29821b9c6e51f19039601a80e485873184528423191de23b45a9834f0e4e16ec5eb8230851f23b447789fd059a03d438485b10fed08ae4ca8a0f042718f4521414593e6311c2da8cbe810b021455b407581ea23b2006c00d0dca01d41cf878480eb00340a28075119e08ac161828f10be1b946c4857b1292084c75b84471649084e26a848704250b0e279800d14fe08ac372886710be2c6c0a28b250ade048460288ef107e0b0c67d8fc517450b0e006828f87fa0ba2115c44d001902c600c80b080ef37ec39f400d80ea00341f883e907ea217c0a284f3058601dc37590b70de61bc42b6857518e615ec8548809016241dc6608fb503e60c4a03bc2c300ea00341fa814510be01dc559878480ef003414785190af60b0c64a807507e20fa41fa8145119e217c279878520ee065c1ce8ca7124e112422d804b20d6132c404856b1b8208ac1848076851f0034161885f00ea0fd40a284f30ade04841b990b907020e6414784018fae30121ccc39914b50dce03a800d0586325425d42c3801a13cc74e90b7080215b2006c87910ee051403a88cf09e6236c2bd8d890aee00344a681d9151a18242e48283198202c437884d50e4502c60588926801b19cc46d8d8904ca15dc2bd887910ee217c03a8431028a13cc55c87850dd61bc4493800d0a861c32006c809040e0dcc4a5898514aa28045238a5b14620dbc4eb8bd70f360c640ca88ff109e003444b82c3104d0dce60288ef11ee1f5c5a98b87114e0dcc827894f137a26245248a0314662944190838307ce165c3cb8438957321e4339814510be2ace1c087d7180a269e50088e594b63b8c4eb47d791de23e45a987ab06e6413c2fd467391b615dc6c4857b10f2051403a88cf09e61f5c4a681d9151a19cc2e48cc08faf01d42a888db0aee15ec43c8877028a233c42f84f313562394493839f0f0a1e0437587110fae2022472c4d508da118c025841d101123760c18495892a15d2147c36f051e275a43cc40111b521de37988789013202443b48db839a01d243bcacb10ed233e327808890ef28045238a4f133627b20fec39d03fa0b6418948099bf62f9c64288ee8faf012c6f647c99012271a3b3ca49174e2942339c5510ce51b860408487188516ae3318b60899f19242e28a8c892b13141e389c2839b13cc0e643b3876621dc24a42c38b6a1d9c07a423181ea280a0d7ca570b6a2922095c657046101d60d786e500ea133c0ad87d70255077e3708602825705142d581af1362296c37284cf140201d40ad84f3148e04ac04088670af636242bb8bd7129213644828723106a0b1c228412b828a16ac0d789b114b61b942678a0100ea056c0ef857b1b1215dc4a482c3090e1a4411d8fc9070204aa161c2c31649077e0d784cf03bd16ae2678075028a02240d786e50fae16ac3c28c03119e10ac3e481851009233e37284f314fe121c2bd8d891a36252426082128f9306bc372878500ea13cc3e4852e90cf06842b6856f090204d44a48c288b5706bc3728075028a022426785ab0faf171c35687a51cb2180c34786e18e4617fc162890e8b5716ac37089950d0d077e27981a107f6077a3e4c4f318060aa41fd88e50af615dc4a48ae28dc316ac03a8a0f148618f434345ab828a06bc4d884cf00ea02243728a51142a28cc31b840d0e7a23d455a85ab00fe1b842e386ad1ac6180a370c1af136201d45288a150c6e29245d286e103ca06bc37284f30aea31b424486b31d6e334c03c46e1835e1b940c187848b5705140d789b100ea294450a86370e7a23d455a88ef170e133c50180890dca16ac52485c70d5a1e9472c86030d1e2c6c74b890e8b5726c450a840d0c6e26244de866f0eea2f7c5d281e5054616ac58d84b10dc2236c2cd80708b5731bc0df90ef058a08cc118832b009d133e44181ae888f30144778b530f91098e2f98a5084271a4413d8722835f098c0a281af10be296c50980750b562b64500854706c2275c2238d8904ca06545008361137226144a58bd7059a0c64484890b1eae229c3d580c30b5e3d0c75a84cf09a2084a223c14500ea2b642a389d709e6) (q (ReplayFast.packedGroup 6 0xc4c195806106ba204c7fa487d8f22035a43cc27b046521de26f8b2e90cf16c400980150022010403987930c5202fc32585b5113d21963bc8e471ff5217e1668ab0909701843db43d58c9a363211bc0110026005411b83d51dfa212c0068b56909700440098015046e0f544328efc87ab1514425423787aa307c00a8013002223a411b878d17522c6a11bc013002a0044474885f046e0cb41ea8c1f018e0c644338efd10ee00743b58013002a00444748e1f09be070c02088d916661ec432c8bb9178121de0e18c1f0026005400888e9018e0104606807307322bac44f88d916661cbc43e48678026005400888e910be21962cc8f3290bf0f5460f8319002a004c008800d0f16235c0308e1f110e26bc1ae88e708be2cac77e43d5865e08dc006878b1c3e39e42c78efc846f0054009801107aa0b5c11b484b89e2298a423c3f5008201e403e807b0076196c28b86bf08d21ccc2a185511dfa212c4238526909715e45ab484797d61dca3dac06704a634ca233c015002600442cc85931dfa221427c8466850f129c3da828690132d342a689c9101200345058f93111e24145eb845f1429202650b8503154207fc2c98a0a881f013423642f785fa0bdc41f8b87070231bc1ae82cd037e0cdc177823b016e411c2e881bc807f053421281fb0c9617147dc8673199600fc16c8d9b12f6103a402c32d1bbd1fde469873e88eb11d436986768faf3e047c747b589b201ac16447a580ce162a20ac41514bd1e6e2c987828df7384400683cd8df60f3450c479793f6280c64789fe8f0f379c52f4783946e28fc34c8a3a8e4f28541f18a488df70f346d3439984f21bb41cc46f391d6041a370cf8517060d4a361cbc51ab9187e27885251f52029456f42f394960bcc5fb8a5c85e710c40ac8a271496223c17981cf13e2141c5138e1109be2904123854d13b6031c76442f3911e292c513843102b2187c41a88af15ca308431989f114a6141c3978e1109be29044958247140a15344ed8d0d05e60c541b38c8314bd187e39585068b1b18f45f3416181e2058228bc6bf1acd144e292846d0e6613c427b871118720362277c1bf05e912ee41a888f144e31241668a0503fe3e4c520440b98360afc06187b8880f101c2058a7689670ec4209445588aa260a23eca8f06da319a22ec655177d111e4df848c884328cc2c78a3e880316cc64d43cd89be1374514437d857a0e0c60542ab89ea13dc470428f860a180404182ab051e1c7a182c60109861ca4147c4571cb10a0626f8a40848f0cb47f9801c846300344fc41798a2628020b2c5790b2627e20acca27155a292a09fc44d144503be35989730e4102fe00a80110026237a044c1bf010d02161e9862f0c1101d631c8742801b01d400681a7003901d603a817901de022404284f9001a02047e486fb090e2d7453f86e10272309c2c680bf19e102160428877164a091c077c08502f2022403a80ef0f061e141c0813f100a03c44d3413f80ea0224077808514aa0034511817914b6106c2138a13149e35441408a4681df021452a808900ea13e443b8b2502b21e1436780f9100a14ec0b28a4f02b621940778a470462105c22289c31f6a182409f8c451ed103be0068179010a288c52d808914022d8c48488a7120e23241b0816b1372261403a84f91aa22d545698a13048211bc077856d0aea275c6138135032a01b42d7848f09662a020bcc9b1157a021403a8877164a056456040899d3a1bc443b8085051e05e4042807509f221dc006808916490a3e3c486f2812705044e1408580ea13e40428093051e1e0c3c2837d0502201462583050e710ace361872285031e0c3c284f905020acc0ad808110ee003420d84c508421304621856d0aea31cc8358c27185a04e44a687230c120b24113821f061d0df61478075010a1e0c3c2809309f20a041c0837d100a03c4200437d8f061e1427c8281056602042628de518850ace04084f9084e117423e8d1a851f083404242798b8a38f2049cabd010b01d427c887701260214123c39f1a9503be0778fba810b21dc03a84f9012602140ac87850f0205940ad870501f2201429d82470462105c22289c31f6a182409f8c450625091e03a887709f2024c07c8805080605643c2816515821b3c042903b048e105c4e18fb5027e0c3402083151f061d046fd88ef163e2d4c1a74247a0760b0c4ca8b1e84631ed45e2860082cb01d427c8877012640240acc4f9030a060c24a8804812700445b5408580ea13e443b800d09de02145608b6b011305040b2801b138502161cd906d002a119a03ac00d00ea08c404281590dea1df413c807504620034042815910ee024a042c23100ea19bc00685610112091c37d8fc90efa1e9413c82810e662a5434b826306361d044778b530a2e02142fb900713f5021651289bd129e26245288a03010a2922140c4870df600343708a7f0aea309c09c894919e1021664f88f5156a23bc5c38b29170223dc2d9863109ba0c6c166835d18de33840424279890e173456a8281131e1a04313424790ee01d404482311a96416c1cf8446847f3d0c4e5409390961bd42e6839f012508c603a8877011205e61cb8fc908b2185a044c9b100eb01d443b800d02f208c40ac8e9d05ae1bc40448b24846301d48048381001a05e45188a2314b621dc2cd8a5509ba26e44c2894b17ae) (ReplayFast.packedGroup 6 0xb340de8898814b07ec32883c91c0e04ac189819901d20c54196832b03aa3b540798f1d0c56100c52e80f7146a02b405285d10e66037c1de8f85058a331c0f0823308a6112429286fb1fbd0756703831301be29743148627080605a407c8181146a3f7c26d81bd89ca0bda095c3c91c0e03a41968a5d06560c54525819914b216d40fd865107020bfc09586290c4e3ee448684ad184a060c50282cd06ba08d4155844f18de0bbc6cf81bf016e289c82380b5037a09840ea804f08a611247d4444f906220f419c856305ef125452042ab86ba0b341c088250ffa2104418833718de0bbc11d81bf016e06f4823423586ba0b3426d88250ffa2104418833718de367c11d81bf144e06f4155412b87020f2470380e9065a297419589db062a292c0cc8a590b6a07ec39985d10256372c11a8011072628141ae88f0846b411c1ca8183016e28144e182cd06ba2904177883101ea139426f8a35144e150c53c412b8e660f2470380e9065a297418a8a4b142e18f43a188ef02560e5417b8a048257292c1e48e0701d20cac4ed832d14ba285c18a863d0e8623e43d5804f0ba20e040fd865102d218ac0958233057622b2095c65103c225dc113806b18821c8c21384d881d307ec3288d9d1ce6061457f8f1d1daa174431580f701d204ac767804f0246078411a412b83f619443158dcb00220b140fb812b089e25dc39143c98ca207ec2e78629084a106450b862702d20efc1e4890d0036066452587190ca207ec2e7862702d2292c3148419110a0e545028a17033234a46c3832d0eaa297c3c387130bee30d4482804f0aa60bca442c65103f6173c31484250832285c3138169077e0f24486801b03321fdc4ed87190bf229c46948b5e8e33297431e87188fef0cac7bc4719946a29642da831b0fee1d0c52f88ef11da2e1c38c8a05059a03d41ae86fb09ca0bbc52080b71f451c6616b8c25062606041de41338036174409945f98cce0c6407e82070a0627044c689531a5238341968a5f142e013c3aa8c1906de06542fc8a4b0e32294c206888510a224146ed83ad0b2e166c1b882970f86209c44b48858c6634e238cc199186a296415d8c8f16e20eb22fccd871a52140c333832d0eaa30642a280fd1c1a013c18c85f9047208d438c82c703e622f428c83f707de01b403c858f148204e461d45f994be0dbc0ed8761120a20d47008d89037e13cc57482f5140a02dc5d585f90a4d21f612d85c70c02219c10585dc90f33ee43148133211625ba0bfc6e70dd200420bec17f02fa0c4a1edc79507b61ee2433c733109b1a3c263869290971d2c29d484789fa13ec03c4813872640023d8ce4b0f1a160469d47938f1a348a3c8ca7d1ce50e165c08b2907091bb64958d290b0919ae3358b468cff15ec00e40d181a201e20d0c1a112c601e227fc4ff16850e3612d838c8b7b16f4734452f89ee13d403c873307ea16aa0eac1d510f242fa231c3e908c512868438a5a86bf17342508cd906bd14062c98a1688cf39fc525407d8a0213fc03c407b8a8214ec20f855e80f301e403e807b00210d7e33f8624838714a429384f10ab906660fd865101ad05a6377816882e7168c51f41698dda004206bc5cd1eb902fe3758ef480e7137c62a403f8ce600fc0fd814d159a061418784251f69018619689ea80830e7c008403b8df61ff4418803186ba0bb40188d1921d500c66bf8a1c802b05240cc8168802704cc1e486288023119c799800d1c3e004c00a8011008200ec06b80730f2605cc01881c3046e2c9458686eb11b209e48288643113e1d0c4778b87017e239c3c4864300c229bc0e782ed11d20d6c4a240bf846e3184592403b8076119c799403b981a003470f8237164a00c40e18639002a004c00881730e8623bc01d84e51dfa137c474804115ea182c26d852e8077005400980110076227c2d9884a8077004c00a8011007623a40068e1f09be00c40e18237164a18e46b683d306be239c39e88ef00c2238c05f86b50b8e185c303848b00d6077230bc6b50b8e39921afc237164a00c40e186390026005400888850e7900ee01d8b1b0c2e08dc5928c0511de2d4c00a80130022329201dc237164a00540098011108e003470f860b0b1e3bf4016852e8063004c00a8011008201cc01d87b106be035c409817308ce3ccc00a80130022018411b8b250e8223e43d588ef170e402c41f800d1c3e081c018860b109a139430b888715520d7474987b705de02743c8484d846e2c9400980150022219c4748041181a3bf40168af50a5d0d7e32585c50c5105ce11b831b164900ee11b8b250076318458d403b80260054008886711d2119c7998237164a1764409800d1c3e00ec0398789128a0d6c6c1831b00c20d7c4aa8581050a08cc3a0862f1d9623e455b87ab016e163c6ed8efd02e6307a1afc4671e660054009801110ce23a43c48061046e2c9418d894506b6204c0068e1f109a00c47178e25110e02fc2da874111de23e45c3883f0f6e39ac3d582ef05da0ce42768ddb03920d7a433c4671e66003470f84df046e2c944098207002a004c00880310c2e221c18d806106ba1d0447788f9170e1edc3d58aa905de402c43380c110f9204e2338f33046e2c9400a80130022204c58d8c05110b23bc5a986171949204e2338f330c2e08dc1c084671e662c946068015002601cc00888870622))) (q (q (ReplayFast.packedGroup 6 0x161c198801d0caa00340ff86ed037a1b2c5d083a10e6a36720dec655010607e466b862b0b9e06f421446ed8b0e00740b486cb866219540fd83cd01da1fdc46e87908b0f00742c384f903c3195419684651862013c7b581e1186904ce19681fb1ed630d409981e1850607822c3c01f0b0e00340ff8d1119de2fa42da86990d962ea469746cb9396271c4e682cd18ad161e00681ff16bd158e1968ff28a0310944c3448382c6120a273cdbd12aa1b2c6be4161844e08b411389830a9a13c427e832f02c10c164468bd6844f089c27884f909b60c12256cbd7018e2232182c305003e1364256841489b3276c6278dbe895b164c22ecba9139d10de1ac8d7906a10f3639b873308b90c1e18c885484bb3e4c5968c48844f211c808878b1576416a0f3c0c7086e1422043c8470caa0c1c56b403b93f227d47c989c6803f0f343c6825d1cf2007c043803b0cca193433382270ab21514278875303ce187a233ca4513f62744525835d1b09117e00189dc87e71f8c08243cd84ba117c00f84ad07e60c163638a2684bb007c256825d07e6382212ec4ad09b20c1466a401f860a00ec33284ad003e1404505401f895a089c233878d04ba39e404384ad0076199c1e689e5003e273a1e6c2270076199404386670a061e3412e8e790b262a2212ec4ad1c01021e25680870f1a0f3473c825d007619942c382270ac6199c273872f0e5618bc18e81cf0dda2b945938d0c8ddb12b404383cd08be0a04363c5931435161e50584df140d158e51b84df1439139e4f284df13c109764e584df139d021e043854509b61e34113803b0cca38b430f83f30ea6079e56f82fb128a1ce45a28eee810f1e3471683f30e5612b401d86650c9a199c317822709ce24dc5158a29134a25c450489e3145a27dc4e683170086073c4ac8195106e20e4555881516fa17a47f38087020e0f840f382bf01860972273c4e509ce13a451b8a0b13ca24ec4e789a913f228e418b89590086065441b8839102a21c45be81051fce340c07189b28ab328744fa89e110be287a256c03b0c9a1e346fa801c87e71e343d8894485bf102c53a425d9b4a1eea079c95917123d1a045cf93139900ee3c680f31a7634a43a783f30a9200ec2cc800113ed00ee694878d01e61d44045874f07e615542a484ad062a34ec3578697044e00ec0068d5920760b7c81d855913ea09744fe4559859a00c441c8b350ab227144f28f9313c11566166899b039e28e44e98877143d00ee5258a59140a16d401d43f3895a1e343a787511a5203cc69d83f3065e1564113845f14e50fce256878d0e9e34a404580f30ee20d6c69d86af0d2e089c3ba85630b0e15343638d1107e619043768a21122a27d2376c3e3220a22d45a087ab1bb634644e346c79542281a2c3c78d0ea20cbc2c345a58b6a00044ff45878f1a12b42ac874e8ac712b43c6874f01162504079877102ba34ec70a85590b262db425c44ad8f1a1d3c6fa85451c0a12b225cc38713f112b6694878d01e6022c3a7854f0a8a37d43578697044e38846fa84b9095a27942c789e2895b37d469d84ad09b327dc2c789f8897340ec2da8d5914b112b64cd8dd1142e356450744a58b32278a248c9dd0c8227ca23ec9eb13be41544f140b5816a01e2079c78d0ea20cb40798305957a0c14225c24d00210c161cf8ac085bf00ec4fd425d807627744fc89c71a3a2cc47c9403b859a00ea0d8c99b13c503ce079808b0d5e089c3c6874f0ea20c5436389551282057c49c805b0d2e38540d885491c0106c612e84db0e5e0a0423382df07e606c4507899b13e50b7e16b835306ae2eac0dd8ff884bb2a2423385931472282c4498a1a81e71e343a78751011625040af86c712aa089c357805b1c2a0b7c12e872f01e6152422f8a89221e0c141f982cd13ea007c4e340f381161b1c49c80f285fb0b34502425d81161abc363805b1282057c3c6875105be385418a874f12720974079cd591c0100f6079803c84bb1b1c4aa8939044e1abc34b878d08be097216fc2d706a60e541ab8ff905fa05a40dd862684bb15241828d11036309741f981b105bd0fce4ee89c5154a2782182c809140d06c639585b50362288216fc641039e179c45988b5166a2d0401889f9107627d20d8c2df13d627142da81b085bf073c59789cf13aa27242da864118e9097612e8a2685030a0451340b19e1e28da045c0b10f1a1db43b781670ea21d3c182806d050a1ca41ff854f08960b7c006808b0c520be439c8cc9116102c63c6876d0ede059c399874f060a01b472582850e521c8426183ff0a9e112c16f800d011636340b486ef01621c72182c78d02ce01ac2c084a507e61bb41bc42278f1a196435f83050ea21db43b78167050a01b425484a5117a089c1f94457844e0a3a182c6bf0cb21e34394874f0eda1dbc444816707fe01b422b828911790a3e182828f0c0511c625c82451046217403885a50921043632d810c88a727ac34c89e6889f0fbc3034449805624bc23e82f48793180c30485c9185a1dca17bc47100210b7e3b685870edd0a3e147828305910aae2e28c6484c30b2439142358de20042119c8d50d5507562e386ad1c8906f632a87cc82570b7c03c40ad8662321a052c651149606640fd8a590b6a0f2470380e9062a0cb4095831301be07543998ed501ee03cc0568a351e3a18ac20180a5140a) (ReplayFast.packedGroup 6 0xcbc3a940b18eb61e1c645890301620e045fd48998eb6153444c88848ea722c400e87530a9a38823a9c78b0ea522c62a9875b1e521dec3c586670f0e16645158003115b0474118489f800608c244cc5991c4200343c3489382d2140407b43e5884a109c1f246cd86561b32446c5390e6629ac42346cd81e21e44739842501f514c62988a450d4a1b32298c6a10d3214c2442ca2f0d3228aa3e4ca210d3228723e2ca110d3228323b6c76d062e27ba3b6c31708a51bd64ea869913a1143e2878181002d143e86681810031124621c904e813f027c20244418db63ff2205caff061501161f1863d0e561a2c62c81cf03a2072474387af18ce125c2878441018e0112182c1c90bd10b7e196803e84630b7c4e38231060a19345644231846215542054231860a27cc205854d13ee08c44fd876d0f163592118c23113ea0f8c628888f120a2232205c9c705bf007c5018231175227d2118c92d1332259444289c7063208c44ee801f14060dbc0ca8bd7120a242448587e3114e1eac3e48ddb057a0b7c2a785af13e61344205867085bf08c44ee8885138e0c64182801f14060dbc5eb890b0f561f2415e8ddb1212229c48287e3032a01342488647125a26644b28d8f140a0e2c29b89f31aa6167426882de8a6f2d341fa80510e2e3e5a118c3050462158a248c01f140612441828bd71c1a1bd44fd4491912622644fc84f3001a311c442804d13f6271c18c83051682007c50187c506de241417a864d016e12442a78e290a260f4c1f485370f6317343d84491925a26644b284909133311c44289fb138e0c14496899912ca007c50187c5120a2264714849193e612447b348998f1621da449c90b111b007c3e24885860a16961978c8681b7061406d453793fe280c1b78a0513f616943cb8c470d3214da2b3c1ab03b910de27c8f1a87cb03dc07c83e487e7153421b43058ace27d400e89f9003e280c1f98659060a031c4e3858f065e2f744fb45678ace08c62a289f70b1e16641184567803e280c1f986590ace277418b888513e6363c3aa8a05065e271c02181950b3227dc56f80df020a221e3f18f86910b159c1f9891f0a9e2bf41fa865f009a204e236846909821c5c5d785cb03ce10ba2b3c3f3100a15144fb8ce71ac90fce4098ce71026159c3c58e2d102600344fc801f1406159c61e89f313ba271c19181950086163c4fb8bdb15be413c06f83f31209204e54c881313f221de2c98a049027159c2a28bb70ace27ec00f8a0313fa28144ee8635102627fc2f786990b661d744828d0715ee3572409c5671026174c24490590cfe2a0c0bf80f915bd204e2b384f11e82202607b8ade8acf007c4fd8a03003a27e42b38bd68f8b2f5c501477b8aa61d5237ac9f3120a2dcc2c68a010bb21dec37a89f88ef7066421446f5920a2dcc2c68a010caa223c41d89f50b1e164c4fb8a050f1639d2379c5c513f617344ff869913ba124434a46c5839214d47bb46b783f604dc18945858b3a1644118c231140912f625e82990f85159e4fa84df120a223c28383e313e6164c2c78a0513ee1e2c3b5415582aa143a29fc2d101820bc229ac72b0e5e028a050c0a10bce17940e483da89fb150c66d44f7807a04c405a44758de6142222acea70f8910de38c845487f303ec3bd43c382320f0a1bdc5bb08e90b6e16c856684bb04f447e41e7908e1b120cbcd450255052616b8812828f1bd468041379f4a03ea08cc4f5023103ee16c80fa80f304dc03c4131826201e209ec13d00f103de07b8078819b033403c40cf819e01e20a1c14300f102a60548078816702cc03c40af815e01e208cc4f700f1029e053807881f70b6c03c4099813201e200cc019028d005e00b814681b7005c07d40ab93de2bcc50a403b8836152c29f4015908e1cdc0f3830f03660c3482d801501560e7c27e800d072e05241c081f3040213c426d843701b6065c01d81150232152c4c1403b801a0dec01d8a3d144628044eb835d059a097201dc307001a21dc3a085bb11de23b459480f500750dee51089d5171627fa055c6b710cd005639b81e7061a0e7c27e800d072e0c3c423905b09f63114278873300d20dec1fc841b0a7e152c0558015157a16121fccac307f2181c38a8aba86f71cdc0f38847061a416c1cb8abd06f510de6f0816083cf211c27e8737001a03e40f3839700ba06cc6bd81b483cf10dc07c84fd01e2037c0f38ed90f09079e42384f10702416c0f3831b1a922af44ec41e78a6a136c0f3453586362af440444378a6a13c4078888501f213ec27e873713ae288c21b8887140110de006839712ce10da443c319018e003451e835d059a0bbc41c8b351f25221648e816090ef293c50f89d316f242644fe485f8b1e28ca42ec12b17850f0e5e083c31cb921560ca89d8901328944fa88a513951ec67a78f4100f104e609c80788f1b35ac3a0412b85ba04aa277c7730c120d6c27747718e6a0c3c0db86a688ab03c41978983162507067ce82f4823b13c4078832f05ae29a408d845517b9046e186811d0236070406981968edb191c70a471d97660bb238cc32f01e23b7c39b8bf1108d1bbe2798d890a42148c61d83f10b111bb62a78bd88d971514116861e8b0f255c2018d5c885306f4056c0ad0267158c2a7804f0a8a195409943a182d218aa0ffc78714f507e626a846a837b00742c3833112b6)) (q (ReplayFast.packedGroup 6 0x46c4ed804307ca28d4365887307aa1ab40ea8e1d121e0f4c21e863b0a62294a365c8390ea6171c4f8811b13b60c7435681d51c3a06fc48783ef07ee2ba411886cb0edb13cc5d54753803e1d4c52f43d5880610341ea8a528ea727c452581cf1842046c4ed8a171382254c4c690428de70dbc37a8ddb01c6212208dc11b07ca007c52f81f50c9a0dbc3d383e5142e223c17990390b8a0f4c72d887883eb28d400e8dfe82370cbc4c185531c5a188c00f86590e2a297c058909d05ae262c08d909501da17540fa867487cb0f942a686f3144e1c4627881a88de70f9428183f287cb0f944ed89f1064606545138a1700861bcc3f08d148de7007c52f8a271652350a1f2cd5d13e2285c4ed804308061bcc1e983e514a62b7c31d80df0dff10f443a87e90deb0654191810487cb13c42a2864d07ca14ea379c4f10a8a149405b89f1142e276c021801f14be0c1c0ca8887020d19d65d582d71316046412d86cb10ce19d2365c68f0d26131c2454675972219561a8839507260042312c625150d18b600f8a5e8c4b153c37f83f5023206ac60e4623865e1dea1e2c4f10a8a32441e285248c3b13cc7a081a08a7b191c71d45318dc61a3a0f0c2df03c1130e1ee85e8896b17646fb86310332294a256c317057a0e2436c886489233664370447d960e107c23583010e2218aa233cbcb1255118e72e86050c0206ac3828d7088a72dfc5f18af2850f000c4958230816702cc65841b1945a28bc5198699036105be4e780c71435058632a8ba0823b190434a40b18aa60cbc7168c870eaa373c3c586670aa60cbc3aa862f012629ec4828d07016229145218a4b20ae255c0b08d20816329ec4828d070aa60cbc3aa862f0d2a27a422f89f1023a11f2049c75b01621f146308acb0126374c37a409381621f143ad8c61159619940b780930f9230f42a78787032a0a1c23184530b3e164c2ce8adf15361e0c70680f9000600441b782310522228c5eb85310242242c06187ca88c7024c3e4828709e21d6c6308acb01621f1461e87870a9e03f42c98d5d0f06110c24a8d990a490a1e3ad8c611596024c3e48463050e2212231c75b18c22b2c05887c50a9e2dea049c75b18c22b2c0498503003a12b43c14453882e118a1e2c4a91ddd0a8e30982a30c190e7e1c58eb2816310c4049875b01622b2c109868685533db43b040b1873e1d6c1548783016208c42c9878710ae363a1cfc75b05521e0c44988850a8a15343e484ad0de90aa644988850126003400e82a90d96151400188ad0c3d0bee2a2832f0c3d0aa644988850862024c00e85450d2e045c3aa8adf0eb6003427c8bb705f60bfc001823117560f1477780f7172206ec1a842878eb61e2c3a941838f4622e20b7c6a30d3e2912049c093110a1d6c3a981a70eb6119a049c6230eb6060c04987850f0d024e29e842501f6060c0b780f9062607ec229861d1b36211c186807f0126109c31184c308620aa44258286855303ec07c830d062a1d6c5658cdd11de2d4c1b7838704ba1e5a0b7c093030614f421280fb084e100c261875b113a0044189830b0522037c1f280f1062a18bc32686510dea2b2c229804319ba2dfc47a88f710e22df421f810502de125c25a82a88127060c29e842501f6109c20184c30eb6024c44e801106260c2c14880df07ca03c418a862f0c9a194437a8acb08a6010c66e8b7f11ea23b447b887116422df421f8b6f020a125c0c582a982a214c2049c0930e321bd41b786751bb5024e29e8425030603e46cd8847084e1d6c15480930f350aa63ad8acb0a7a109407d818301f20c4c0fd845309860c3418a892119b9060e29e8427055200441ca81830c3a12420c1c53d0eb6109c1548011073e0e5431184c30862060c0fd828711621e3a0c1c53d0eb6109c1548011073e1e1c0c186230c4e1ccc24a879a855314f421280fb0c461a5c3ad8203073a0e4c15484910c4e0f943908733061e212c3c744918eb61944248864d159512463ad876d08a6188c2618cdd11de2d4c248453d8c462c2c423853d0a822c2c07b83090b9e18b229ec62311a62c2c42384c308621a5c3ad88cf1596193428086250c5602c407d80f71c661bcc101853d13421d2c39048cf8eb6188c469876d08a62c2c42388cf0985234e32881fb0c55233e66e88f716fa150406f80f11cda1bd2311c75b08ce05a4467888501f21c6411386f5016208c416b83950626188c29e8ba90a8a1f22467c75b0dd61d4a458c0b10461130e3e284c3110a224e3ad858f1125228e49584f31385224e3c1800d0ea716643c344c38c9e107c66484c301f2224a261c64f083e3324423854088cf31845654213932a084a116c72109861c02058c22d0eb6233c3c18453059a0d9c3b6871d039e1d84482883511461d4c3ad876d059a0cd45fe80b108ce00c43c588b11cea2212451c22d08a60b341b383350eb61db438e81cf148a1a7c4d689790ec2241441a8c851146213c012864d01621bd47a18d5306fa394c33848cf845a0034001422d8eb6199c46987870b3222141168783119e06f2469c75b001a1e0c1b382cd045a2354442422d845a234c18c86f491ab1d6c00687830ec2241427288250b6240ec375889091a7199c11686f5135e1f24467c5451b6922c616684e5207626ea44cc78b00051d4e0d380028163226419788b1003a1d4c1b780b08ea7) (ReplayFast.packedGroup 6 0x25e435681030c2a1b3c32c81d50e421d4422b874e864300dc01991131182206408189790c4a444c0818979117e21cc00a81830c5a25c40198039065a2d3c3ab896d1dee25a2081c8bf16fa040c4b68015030618b44b88033006a39e4536895d15222582081c015030618b47268970802b261418d82bb12ba2614081898d030600dc01c8ae112f21d0447a8871156a00544b08639222616ec4ce8980802b060c3168971006600e4195865d002a3b744b48637222610fc2dd84cd06e6260215dc98504370c9c082c033006a065408241038436040c4b48637030600dc01980390e7a23d44388ab5087e2ddc5d28615099a26044bc86cf0d5a197438f41038c5a25c408182bb108e0b6c10dc21b12c10b6e19582da8577040c3168edd12e1086e192821a8207257408189610652086e31c8183006e00cc01c874311ea20544388ab504362ddc5d28615057626044bc86cf0d5a1c84392865b12d2133421f410392ba0c8401b8033006a00e45708c6312f223d447b8871156a2df45bb81031302031c32e85c70d5a25b46b38969077618dc4c846e18a863d520c1c183130a1b844c6878918c22622370c775030600e401b898506362b844bc862d0dc225b401686f30cba1d4c4c08bc307760fbc07d4753830626143168971006e00e45bb8ab511ea318c4d5895c8de7060c4c28961000618e44b2873f175623d42d88ab522251b863ba8183007200dc4c2831b15c225e43c786bf0c5a25c401a874111de23d447b8b87156a2df45bb8bbd130225742e386e112c2000c31c89650c2a2eac367884704b6368a370c65d06560b6c3018847037e2eac637896483071b844bc801f131200dc01c86f303062e92379c62d12e218bc319863512d225841968d0e8dc31bcc370801f0eea18b44b880370072196400182310ea62ddc4c086ad0776075448785c70d1e1a4c37383c1041613e442e475383062622379c78b13191b8631689710dc225b400f89890cc21f345d4895c8dc3151440246cb9e1a076c4aa4647980a2612316c58f12ea00342cc898c8c4b3f9c4b042158b96172410a45f9810219522aac01f147905ce0b98a32889718141df8ac287371e043be839b0de2112a198c281004200cc4034281850226f4696911a85030cc4140453d8a860fd4297897e80271ccc00944d9958a392a198c31b06621d02082cb9502090cc647b88a722350bce3d1881080a3192471486250e0a0142140c01f137103be347872101de0a94164424792ea168c4b841f594be42243b340898b9a3efa01fc03f0112007c0fa8a27048e0a0426c8089007e0bca0fac089007e07d4179c331176907d60fa8088807f022401f855303eb17e44ed403f8112289c01f85490aaa1e4c29e403f807e241400f8dbe807f285c04482f30c5a1d6c5138661065a07d45ee803f003a0a0426c41f594da07d42e2814d0ce60f3430dc1ff078f0f1c38283bf0c3514f637d84d88a6f101c5d244d5930a252c53b44bb8b8e2a5a21ec553176d10ee321843c8813211c76d43e587d2299c29243df82860d5a1eac63913e10f0e1728aec87334394747830c842b033c29241ff81f61ce20f4c1e90dba0e245b241c18bfe020c105411b8cbe2d1a044c01f14be046c044836f03822f5c48284bb123e276a0e0c92307ea2bf42a7865f1c7e14dc409411b811227c4525811b14a618d40e0801f0cca188c026821503fe427210aca5f14961e1c34a41ff8cca188c00f8a5f06de153c3a783170c6a073c0ff83d319c61e9a0ffc2d70a2611b46cc84d50dc205241ca80108383046c52589f10c5a289c52986351382254c4c681cf062e0dbc5eb86950e3a241435282d1059e20d40e08ce2823727c452581cf062e007c52f836f0236289c38e909d0e5e24ac26c87191c01046e00f8a5f06de27c418b80890ca6292c0e7854f12be38a408d8a590f0e07fc2da8905115e20d42f582f507a602dc71f85128237022432980d70236080408c411b8112194c6c684190b9a4274071c12b0e7102264f88a170236276c02183e5063a022451386fb018e065423a40898236276c50b83e5146a0f5400f8a5f0112024c10a4089803e046c4ed8a1707ca28d407180890d2e085652f89f1063a010c4e0898d032a0dbc53d890512161f8c3d585971ea6246414b80030de5038e1ea801f14be29644f8811b13b60c7450b804307ca28d44e08953131a204440b881516a62df4429819506de29ec37a8dc50b2e3d4c48c869f0d42038c14b880681130f5432c801f14be29644f8811b13b60c7450b804307ca28d44e08953131a0f0c48588c110ea022452985c50a7a21e475183d307de07940d581bf0876077410a8265050631041cc8dc502d629ec15e83de8113196452c8043146a18ec2068d27087e10f436784cd07a61c8c45e82bb01110f0e00f8a5f13e2046c4ed831d142e010c1f28a35138226343f48b410f5606541b783c31ea6246414b864714a618ec00184090de5191e18e81951ea60dbc48c82970086171429e864707a6084421d8ae90de50f0e4368ae716820f5432c801f14be27c408d89db063a0f9436585c50a7a21e475181ab037e0f0c5748b9b04611b2e3d587e9003e297c52c89f1142e046c4ed804307ca28d44e0898d14a618ec6938c7100061b4c37943d587aa18b2323c64710f2180c0f287f287ab1d4c2e389f1142e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e2c01f44ad923e153440289ab07e511a68178a2888c71964231832f17ba380a22bc08708ad118e33087a50cb21ef423485c500a2118c1f7801303fd11a63de89cf095a172c2348e028963243c63f44ad8f4219843ba8a39000608c451f89e50f7628ec32c84ad0d2e29ec4828d070b3228a47ac858709fa18ec50544ad947206543d08a3f06de19844f283230eea000c11887bb147617f41c584ad0cb224ec6b3860114160fdc1f780430b3228a44048adf03b21b0c06f806d09621bd40a582190fc219c466147bb8b8e1ab433a47a78f4e28fa330c6610eea1eec3e68e008f771eec3deca1b0f42117451f47bb8cc21dd43dcc32d16a238023d3cba914351e9639d879f0cb238544e786590f4a2ea47988a1a8f4b007c32c8a3f161e273c3d283610f4e28a473a8a1b0fb21d823d3c01f147e1e941b08b0f139e065432c8751062a363c5ed8a3b0e7624ec53689e5059a265c3d18a1b0fc2213c5e98c1b12323ad41be859701860afc10c80390ce213442d647a5873608c23d0c73b0aa91e7e2aa8a3e8f3b1ab432e868d097e1c7a12bc18304ad1e6e855821a8137065419186f50136041a019c2d9006511a62a28799100a10bc1f7861e885f03ec07b86a681b30fd4234846d098210bc06c8cda8f331e641f782fa8f3313c478288088d97198c2c18b4b0d951e5e4a0877284c3020c37882608e6301ac3d243a1884e0e8228cc9550a321cc23cac593196628f2009c11909e2080400946c187ee1b023c9c6cf0ce50c0607d830101690a0e03382b3050624d2231c5c508c501061ce80408f23120c30347818b2627c23bdcbf502d23234008476d8cb63c323a9c2d70ea60042360c6c10c111d9e4a989430da2251a3a1c4f3092a3572157c767055e1d0a3b3c743003605043abc07f05ae1d4e1ca83bc8e870504636812b072a3e1237fca5d14963f7452946f394b6323c52346cd849e217412e46b78b92172c1ef4689994602d2338c6a10d3e00e2335ca312192163c0068a3c8caf0db44374537857600e2140c2190071005600a82810a6d135614084d4808b0054140804481430a0400a80a0897b0a0400a84bc88e300541408470870b0054140838487b70a0400a83da88930a0400a8448880f005414084068c8f00541408f9a81cb0a04072464385023a02316c281153d189600a8da08c2b0a0400a8c228aaf0a0400a85568c0b005448d45a78502005446845a3802a35522b5c01505023a522b1c0151b49023600a808c80c70a0400a806288af00543384455850222da208c281082110fe1408f7488770054778441f802a3a1a20cc281002a314a204c281002a11521ccc281002a169a1b9c01505023aba194c01505023ba2004c01500110c9e00a879c864300543ca42df802a1e6215dc015151d091e00a828114e9086e00a82810f8d086614080150f85060e00a82810f41046e00a82810f7901c600a828100e10416140879e82070a043df40598502016206dc2810f75021e14087b880730a04633403792d639c44f340358d12292451281af0e4e17a2019c30f01b60c2a00ac087130a0c6c0198971002a2634006897509ca021c4c28ed11c2d00ce0438985030626ac01a4015810e26140818961064a04140438985006a1664016897102062584192801512fa00cc01c811b1db617144b48cdd006e23d40df887108760f4c3228604806f021c4c280370066190c5dd8cdc8237021c4c289791eca18fc47a88151cc1040e00a897d020619cc367864b043225743668035010e261418d85c50e8223b45908d5b048e1db44b24103806a040c3168971169208644ae4103810e26144bc810312d218f401a801512fa046c18d873f11de08644ae832b1ce61cdc16582d701f6259421283bf06ba01bc4b88f231312168c2bc89748237021c4c2811b0307086c4ae411b81e2046a081c01512fa07ec32b81370206107420c8183043225741958399212a174457f4219810e0aea0c1c01512fa04dc04389851ce60c541958104820700544be865703f6021c4c28629199218ac2e786cf02061adc3c8838106561de4591895c820700544be803d02d100d6043898512da040c4ae83270e8223dc5be803482070864081896112da00544be88f511da21c45ea856b03c225a40c189790c961b320c1c087130a00cc01c81828433021c3234103810e261416f8b150432021c4c281030c8625a4317896d002a25f45ea856b05e7107c66484088433021c4c282df020b04144ae4103810e26141928087130a1d0c00a897d006e00cc47788f516a6205410c81bf1cc23d2c0814035806600d476342df810e0c944c241e18cae107c2a5888c830718f477b4087810e046e3168970810f00544be8033006a00e408d89790306389c4b482df12ba021c4b0864103c225b41f186fe83c300544be81831cf5021e16f801512fa060c04381e085bf005438c897c8307007c0c185450a9a25744c48ba912d9060e4c4801512fa060c2b1896083071e2c4c6811b12f200544be859312ea060c320843712d107562e880f68307046c4bc803700660bcc7f3411b802a25f438c895d05be258401980350dea1f845a9801f02072f5c4c44015802a060c31689710206046c4bc86330c6a25a43358960823718b44b880150306040c08d89690c7629b44b04103802a060c01b8039064216c42dd85b31302) (q (ReplayFast.packedGroup 6 0x43bc320817314ae00d445a8b4101e61c644ec831d1a1903ce67680f282e707dc5248a151042013409989ef0c8243bc4958231059a0074512872714be1734857831706ba2564671883710822aac19b8e9f04761a5c2984133803a06640de40f39492295c0d787fb0069026e4a48253013501360998a33044e07dc524854510422edc33290ef01e61dac52889ef0c6a05cc02684f1082a357456f81e70f5a100c33f8f411dfe07d428988b907a6405a113c133146615145db89ef02e6276450a80431aba2b7c06f86f50fca21c42018a1501e629440fb8a4913de18d42a2817313b23b4c1e9861e826720842cc8a5e81e705cc0fb8a491042193409989ef009a03cc3208a150a9e257c714847d00bd06c62b58038826705cc0fb813281e719340b989d903ee29244108a5f129e081c0268855063243bc0798a03036215142788e7516a2386c23e8a15044e0d8c2f483d307c214944bf80b714ce07bc60d80990fc22e1c224422782e627640d885450c9a2d44103804d1cea11f450a84f111662df40b080df0a7505ce21e832f0b4a089c0b984f317561dc407881b0844f208488141738aa61c44410817314bd07de0fb81b0841f17145df8ba1029a0f341e380fa83ef083c143822713b2171432c81f903ee1514386877a83ef208452f81f714490a1e38c820f8cb207e400e879916a107e6410841483ef24ac66f82308363208402f4197801a10820b0c0430de9056e2e483c10c01048e39a8286806700cc045878b1c0104760ae850e822f030406485368067045c006803f006600041184117801a00fc0198231070e022c3338117003a0f340cc81fb0852047466b861b0c51045e196808b001a199c01f803304620e1c2798b391c1a013c0fb811702b6171c2e983fb0cce2ce4027800d007e1e8c10789110d660b1c3bc82390d9e17fc0918c990d21056e7a08231001a00fc39c81ff09fe12240908deb0d9e240208bc66716723834027800d007e0e6c08e815b022e41020adc32d0cce30d43898160823b0e6c006803f023a41042e28428823b003401f81179e6a3c2a019c00d007e022c49582af09e6056c1cd82d7175600cc38581690c46045c08e8cb5065a24cc0db830d098e0e042ba8fd7028623fc2e4828e823b022c006803f1256056c019870b0c46045c157816909e62eac1ef804d0ee20c543a581b10239045e49584f3055e02546628575098e228a019c92b09e62eac045815b055e065c01987470e921c5408b864d0cb214943b880b1085900ce045800d007e24ac0ad819707be13cc5d58623009a00cc18a874b023a1bbc03383e5036243c40fc8143138506c682080d9208a024c5fc411d86de0f7c1cd800d007e0d1408e85c508d206c40ca89cc806724ac311800d007e056c0cb84f317561d5417481b700650ba616b84f305d2125461d857518da146c1e78f85016a0e04184862b05f32f5c7eb88fe85d30b5c04a81430b9e1a9a0cbc92b09e62eac16b839b055e003401f8667065a2ce47068933009e065c04a8e73061a0e041a0834d1fae1adc47f828f8c2241120cbc4f30aea31b425f812282b713cc15782e902fe15c435982531ad2026e3488143090e0524008408b82b6022c1cd8bdb1c02026c118892b0e9e153c0cb409b81160e6c5ed8b968117361c1ef866f02b6022c71687510e9e0c1c2a7836f0136003401f8345023a06c4788819508d2171414788790d2e0be469a8467046111a6279800d2082000c2fe823107020b5c39c824f050f17240a18d12823b4114049811c8137056c70087a904621174045874f1b0e38b418383df0f461f842a781b10b2a16442348f1114120e0c021809a8117056c6c3828708ba2f5c482888f1c2a06c40458a18850f00341434469836222944e643df8362278a1cdca2f036316642c7803f001a11720adc1b1007e1664700862f0c9a1994333865902b600744f18a2b032e221434a41b18eb6003422e858f073608c432686670cb22f6c0d88a2a86fb010c1be809b883a026a0cbc2af09e60ba42b8817f0d66094c6b481970d220f7c64c8ce481ab035439f421587ea359c3998214863f0c7c0e78b371ec9119633484d708d9118e1959095061d10763ed821a83f310740fc445d88d211944f28463146e007c51f845d0f061a5222ec46513ca118c51b801f147e11743c586e50efe02f41cb8230817b0c5c05e446988c6119422e89e5146e19045058703139e30f439d85550f4d1176232889f0e76155451f8463146e117450d846513ca073c18b836f08d228ec3c180b10b6a323c34a804d120a18bc32088af106a282c5e985eb05ea1d3c1e980b70a2511a639d8555007e117450d84691c0213c47a081e688d30b5c4c5846513ca118c51b8a3f1416190434a86970cea17542cc8809145111762818e010f4228fc22e8465065e2f7433283f288cb361c2328a1b0cce1e2c3dc446588c628dc23289cf0b0e36e450583e30f4228fc3ac854d08d1161e23289cf0f16161c51c85a71416078470045a78f4228fc2c38a3917ae24144478465139e118c51b83e30e322cfa2c3c7a1147e118c51b893b0b66161c505855b0c661a9435183e317ae2414457888f15ca07242d3458788ca2c144e74465818e118c51b873b08ca282c764902b0f3d119639d879f018e40ac62e850914521cbc232831506de3d5a231c7a508c6) (ReplayFast.packedGroup 6 0xd416b824909e61ce4538808f061a0ef40a183cb1aba02c404a416782ce0dfa1a0cdf306810e8e0d9811d036904de2ea8136873313c416b898b0ae203da1a0c03f0b260052183c5c517550b6616b8aa68493007c01a8133125637cc363803e83db08c450041d3807e29720bac741004a07440e481cf0f0205d447681d30ffa16cc2c98a5283a723e43d588ef170e137c2b184eb09da20ac19387d50b2628141ae889705de06540c980ca82eb17640b8c593014905be3858b00820f0c6c7d5402d810e188200ac45d147a05d422e8a3d063605c44fc81d3068223bc4768b81170e2c842cf802d147216744508247103a041c2d9816f0cde07b47ee86cf0d5e0a3c00a82cf03921fc46f18248851f1754532401583a6117451e834111da07b449d88ef1642167c0168a391142041c2d9831b15c202a4514817113f20b5c201816f0c62167412388f5156a2ca45c0828f0ffa0b441908015075e0ec450580f70bd22bd417382d8851f24ec1dc843b0642286c4c580988153104416880a883db117451e802d1472041c31881d3068223b4590859f1142167412388ef063616640f68005000e3ddc36287f883db074c3ba8e0108ba28f40168a39020e0d044768b210b3e22842ce821b1622091c47c87ab11ea2ad44778b8717020c6c49d8267051e195c3bc839903d90a3e0f2834111da2c8422e81d3005a28e4450859d0b3e05c44fc838105ae1e6c189830b040e4062133c6310b660c6c6f181f903a20b443bb868b06420ec45d3416f88ba28f40168a39020e18c40e9834111da2c842cf88a10b3a091c40e88f5156a23bc4628b8102e21dd451d86b9193a0a6c183410788ba28f40e9834111da2c842cf802d147222842ce821b1622091c42c82190f5e23dc5be88f5156a23bc462831b02e227e43ba8a371c02099c3bc838105ae0a3c51d85bb0746273c0ca83c1078e32745bb86370806282c0248c4b0a2e05bc08343c783da068c00388328783081c31c8333115232721d1c45d147a03c46bb831313ca079431c8c9c851f0b5c35a8bc309f6211c1478a8510fa17743858c2e84cf074c51b87751c0200b451c817113f21b3c3688a3b0d7e171c347825b108e2eaa016c1d30eea3804133817113f20e0401689cf01e2366c423813c805b14ac0e982670712117451e83410b3e23dc5be831b0b3a086c3ed802d177a0f64073402d84ce0e040b889f9143600b41cdc2d717562a9c2e885cf04ba03dc773831284cf117451e81d3068223b4590859f11f21eac47b88a716fa05c44fc831b1276195c2cc877916de28a43678301139e06546ed83ab06d612f401c826708ba28f449d833b14350c06078813d108e366c79d8b0a827b03c416b81a90a82109479d8e550626366c0888301027a227219dc31b0cae03f40ca8bbd1bb60eac06f836b053201ec1b9819b108d099e60987ff141502361c3808d07461fac043826706750d363b9835b1e45074e0e98a3f069a29021c8c5c9089d0d360b88f9513f10d2616882de83a711740e94307947616ec520859d14761b443bc8ea90cfa255c83282a1076e11e442c8454851f211c12d8866805b117451e802d02eb05d451f402d9eb2117451e8341005a1e244a2828f060d0c764a88602802f057400b41d3947a05d60ba8d48831f0dbc029818f1fc6370c44b82cf105220040e941f78cc607da14fc0cf06650a4e16b8655023b04741ac40a989d21eda034c11900d20fdc2938a671b3202a41a942118d46021a0bac45d063628f20b9c11d06a105c61ae82cd066a117451e831b063a290425c816d1ab62dbc04e83a7074a05c425e87cf068223bc5c3883f05de10247498193032a3c8204ec35d059a21444278835107e0bbc19b8e93053e05d404e814f02e505b61ae82cd0636244c4888917106a2dcc41f87ab18de0bbc39f83371d260e9c80583a504220544149816d10590d0622e8c0514790c7622e8a3d06361d04477806f05d228fa183c9f911de01bc51f82e908ba28f418d89f9059a0d744778b8705de23e43d588ed164220fc52084b90b520e941d38e9302a2023404e8f2a85d30ba456042d98a16286a09bc2dd08c101462e282d900a204dc39c41cd9c0236240e642d98c9217141fa830705b23972183c5c50e72014618e852f07ea133c3248c1d0ace334448787370b8a2ebc34b83070d7e014460483410a52016c0018655140217cc50143418aa20cca18ec52f07ea133c3248c1d0ace2a1c2e28baf0a2a0fd44a6870701a6103a183c6490b8a102c1fa84cf0c9230740fd8566837301c41c840af8a661e14347834909e21a3c346847f037217d41f780af0a810bde2d98ba505461e6a10ac55104290ba655e8040851f30fc71740218042009410e428780e220ba0eec5cb0e6a243c0ee86b70e61093629380b709dd089e76e82db108d07e6318827304da1002075c5431e1102c600e80eb016107d6248852303ea14920fbc1db1e1907d6254858b02be2aba04dc2d7055e13cc2b8817f0c3a262c33f809b1b11079e3478c970e4906f61f18641185504ce099878b0266093455d82f6826700fc099859308b904ce01f8503003a24ac118800321b61e4c0994173825a01363f58246806b013401a8821082a10dc02f404d809a00740fc4035806a07e2079c83b144900d650a804d144a07dc524801d125608c4166813313de))) (q (ReplayFast.packedGroup 6 0x12e007804b13ae065400786e50efa1e2452d878507020dbc18c82a88097171c37286ad0d1a019403f809b0cb60034025849b097e056c245404b8a961c8c152827b0592012c235846d0836082a03fc05d0135019635684ba80bb003c372800d002a26743c48a5b0f0a3a744d58a0114460d843b084df120a223c28383d30e8a04fa00cc7890dca003c3c28e9d0702269a00bc067072e0b5c006801700fe017418981fd055a080c1a883590166057400c405d802e020c1cb800d01c20a4a00bc00f05ae00341cb806501020e8c02e80170376023c0d6833301da083463c40ad801e296c52a89b7148d023e04780b1173d023e1cb808f1d3a1b3c18a82d7001a0e8c00b81bb047606b4033835b015a03e406c819701261d9206cc00f14b629545aa8a4681630e5c74e82d7001a0e8c00b81bb035a0604056c6f118f102061de80d902e5019603282d7072e0c34195831303f60c5403383351d3a1b3c378801102d602b4049875d120a2dcc3a0836f010102b652480ad14a10206007800d002a1dd452d8a55148e2b2c52789d70ebe2d540ca89070552232414e837b0371019600782d7072e0c3418a831303ca019c0328205207606d41ad8e9d0d9e020452a8a47149e27b4379863511762412040d03b00ee37ec47a8ab50c1e0b0a033c0b105ae0e5c1898081036a1bdc156825f00d6019c16b83970626047411283fd0e661724366820d0021020616b839701620c4c04081b3055a0d1c1de408185ae0e5c1ac815d016202044a6811305ae0e5c1898123023a0ad474e412385ae0e5c18985cb03560c7208ec0650409044e007815d129a0d6c16b8397061a0c4c00681fb044a0cac0f982210c120dfc1e98113023a04640fb855d03e9047600687750df61d84482888f0a0e3822089c8470a763a742a084450de22f12058c39705ae0034058811d06a102c6058839705ae003406c80e185623a7206cc3bd04be019c28740b1872e0b5c006801704aa02c200bcfed002d02c674e80b101f208d2058c0811d3a0b5c00683970746017418a809b0e8223bc5a9876106b62e7c37881810021026e007866a81033a74040839705ae026c05880d91fd60ef206cc00d0a1e019c0ae8b8f0ded02c61cb82d71dca0c4a04dc081072e0b5c006809b002f0d4400b835881370204158823481030e5c006808100fe02c40c082931d3a16e43a9809b03761c147a840b19d3a003c16b8397061a0c5418981e514b6295c36780b104ba07cc6cd89ef14a218e4578906481631bac04082d7003616e41cb830d062601fc102870512a208840cb8e490c1102b600786cf14b60c341898315095d0186007830314b5013e2e98d690225010e03e81850aea24a405a403f80661bf46028035801e2392019ca0318c207b2018c2070b62074c4ed8a17032a318c47a88f711f22ad445387ab0756376c32b826f0a82074c4a98403084e294c31b82a3058220a45518086803f26ac4ed401d8e82074a007c00f034e013c1188003007e007c01a8133009e08c400e806f109e164c7a38e40803b003c32680ad041e361a007c01f001e007401a8bb70a8a00ca00ec01d009e227a00ec00f003a1514030401d801e30f46c7866700860182007c01f006a04cc02782310e7600745b182cd002a241441a859303a61e2c05889cb063203643b1800f0061036600f8035003a1cec00a859303a600cc3c585491b0e010a058c01f006a007409980b10a9a3822058c78b003e00d4099804f04621d8c3ac81a51439022e006801480c3007c3c5808b0069010e027801f006a04cc0308043143e15143b1803f186e013c11884ad20c601bc4274043803e00d40218061009e08c42a287630005010e099852b009e08c44f08a070c762d8c482890b0fc61f9c3d583f313960c8c0218d0303160df2030c01f006a04cc027823100c2278405e8a1c80c3013c118806111322d3a030c04f0462007c01a806f0fc20bac19782fb07a62b7c06f80b100c227a44e98161141d02c64f389d102c22832030c01f006a013c1b7823121ce3cf422f8bdb00c1026e0d68708812b208c14d404f85ae09241a084f3009e262c3d8809a809f02c41a0801f006a013c04a832f05ae0924279873901b236641e2803281b3007c01a87430065013e1a082d7049213cc39c804f0b96048a027c341001a007c01a824905ae13cc39c85c5009e02c43cc85c90b96050c01f838105fe3f5c05a88ff1876147c068894d0ec222f41ad81dc812b02c471f832f06820b5c12484f30e72153c377806707ca02542e585c50cbe050c3a180d8812b0be41a0801f006a00340588249065e153c377806701c207bc16b84f30e722f5c48388c90a4a0f4c0dd81b721e2066c0498265009e16c401f82af066a0d641898351012a14e41428a9b08060ae411b86cf0522167c2ce8247103a091433c8a4d148a27ac31a8a9c85f30d0400f8035016209242a784f305fe14ec01940e181620cbc124854f068213cc377806707ca38fc16b8739055e175c0a186531f0a0e4c17f8237016a30ec28f80e081630924376804f05ae0d0412484f30e7202c42a28b5117de14944bf82f9079618642178ee103dd0be66ae82488163007c0198034809f0d0400f8035001a00fc12482d71c1a0cb405883810cce188c5a8804f061239cc17c4309861202546548c6c8163226c1968341003e) (q (ReplayFast.packedGroup 6 0x3a403542558bb20ba405940bb817606d2055c0ab13b109262dd901b1f9d08f62dd86d3163108de26f8f990ec100a631e8028846b19440fd83a083bb1b9c0ee42318ac2122a00ac573002908962b68014844315bc00a4213a17a00520a1c143002904e609c8014841f15dc00a420d8af60052105c57f002904d609a8014827704ec00a414182820052102c5690029080e2bc801483fb15f400a41f5890e00520f9c489002907be240801480fb01f400a41eb89f200520efc4f300290086010862c814317b405041dd8b8e1e720e3c4f507c902ae055804e838719741fe41178046045a0e0c0fb08c506ee07d84f6836f009c1ed41b5804e191a0d9d06f03a503ae29580ea835713c427e41a785ae19520d2c5cb0b55059e1958166834313c4370419b8dd610e20cbc5811ec5062e2188212830b12d40e94181863600ca0bcc31b03a505ce6dd804e82d737dc0e9416781e20b6c4238e7316b203ea0afc575002903a632881fb11a62be45d083cb0e6a03a20a3c31b009d04fe2648aef0e020adc18941338a821304608842a826303c4195830e824f17242e580f6801f003c1e04123801e0cea08fc00f1e290476007829e8227003c5b340f3801e1bfa076c00f0f29038600781c280f7003c03d40d9801e135206bc00f1e91033600784a0818b003c0bc40bd801e1132059c00f159502c600788608123003c849408f801e0fe2041c00f012101fe0078eaa80ef003c199406b801e27b2032c00f129501760078a5480b7003c3c7404f801e296a025c00f1425010e007855c8083003c518403f801e288a01dc00f13ad00ce0078a4e805b003c5234019801e296c00681d30b26005400c86cf02fe128422c838106de240a00cc00f001a288c04d81d30b26005400c890511fe223c41e802d001e296c5008361001a074c1c38593002a13e400190931a8604844eb857509fe0b6c0cc80f7044e2c72016c4f900760684019802d184e059c27f812b06a500ee2ea828f0a0a096c16e82e102760d5c02d8e56805b06840198c2702ce13fc095802c806704ec0278142805b2d7407f84ff0086004200cc00f17ae296a006c00f001a005402589b100ca006401686e50066296c5238a3106de16cc2728761120a20941668e9d03d900ce006801513620064630885e805b003c1618a4e8033220c00c803300ca26c4025866f040e003400a8c61129e280c5248a51059a0d7431885b306362adc39f88ef11f22e045c3883f0f6e16f43d58de318de137c27681c90ac60aec40f882b0f9e431444b8195024d0066007803300ca26c4025800d002a296c523899d110600ec00c802d00b900ee4ce89ab003100b6007843114022d8c48488a7120a223c47f8a4f0b66252c51184df044e275c2ca8e0f0a0e40340ca83dd018a02ec80a85af0b2222040168219057608f416981c703d61fc2019c03313621b94006803b010600fc020825917921a3c34885d31722122a020c04b13620194007804117ae241441a8b7300d6291c2288a0080d737ec5f34041801e296c5018a491c6227ba01fc39d00771b943c2803b0082003c032803300961b9420d84c5098219b4348872304f6098201dc6e51d3a00ec372878500ca26c4025804100d600fc2a0406b80661b94399884710ce1a3412884bf04c100fe1c080f100fe426c37e80768077003c372878507021df403280331362012c38d866d00d60a3c01d80f1007d01fe00789ed13ae0c8c047403b8f0a01041c0803b007d01ae007866d0f0a211c8488b9d0022132c24280f680cb1b9474e8033028e1b942e6868f1362012c00680650d0206cc0358cd91b1a18bc328807f01361cf4057c8ef170e1e8c63b407f908e3f043c24065801e17344d8804b18122fcc06b862f00ca296c5238a01017a27b2032c6871406292450a89ef1abe1632019c00d0d66220c0198d4d0e2a0d7c06b868115a900ce007800d002a012c4d88697110600cc33585f3140629245198a5109ca18c42d982cd08b500ce007888312921a5c4d8804b00ca02bc0198a4f001e220c500804b148e1a5c02e899b044e27b2019c14b001a0054078826301621cdc16580fb016600cc2a589950e7a23bc5948b530eba29240798a14806700cc006801514d2105c18d89950be601fc2d98a488167151c06989a28163098c39c85331a82211c16d8dfb180a17cc2ac88ef070a2922057c00f11061a5c4d880b10166296c50189d9015e318a059c697133a1d744828b73180a0062058c6e51f8902be47788f916a61eac2fb811e80cb01944ce408f801e296c50088a513ad01fe22d8f6109be2892032c00f0dca26c44a488830e661cd42ea85d300fe1a0c34b804b0e2e01943c284cb0702106c07b84ab0a76023c05a812102be149c2af805d04c6265418d8c69199d023e00780d1019a157a03fcca302621e1405a8381019a00fa032c6850b621a5c4d8804b0dca0044032800f14b60e74760830280cb003c00886850ba6175434b804b0dca1d744828b73073a03dc7608e33062a01dc5238a4f17f227b2025c8830b8e1b94356868d00ca0034025865b0c0607041dd404b8b8e1b94356868d00ca32640ef862f0dca171c356868d00fe326402580651d5a1e24006801508421cf4040c8ef16a62d8c705407f8dca1e141cb86e50f0a34c435685c70d1a01942ff86030c0e3a8432d80af1e89) (ReplayFast.packedGroup 6 0x12645c6406984ea09dc5d88bec809b074c5d482d10e5e01340924059810a00ec02c8069175200fa034c007005a016409781030eb6016c0e9808500760654165805d0d2e0dbc16782d1063203740eb81db016a0dfc036828d006617f41c0835300d202cc00440b5823201940a5867105760ebc0688079016a03dc04d40dd8cba01741c8876d1d46180c36080330b960ffc2fe82c7058a0e040368079077901660818085000e00b434b804f00b204bc0e9865d01ba180c3608e4b0ee6080c28c858f0082049c7e940dd83b625543b98e4b0b2609ea02cc007009e040c0e980850076065439782cb005a019434b803f059a0c6406381ed01ba06fc0ed81a30ee60d6c72582f5091e20e45c38b35109e33845f680588347164c10581a281bb074c0f88e4b0ee6037432e809b0b260f24304860303d60fac2e58127040b050c05a41f183a6026c2c981eb03fa2eac55f82210b92050a0abc1270ee10216042803f1356026a097c2cd03d9004e2e2864500262eaa042c007025e013c08181d301360b2c016805d0d2e07c40ab826504e209d41358085040a222c5908f0b0066164c104c1eb19e5081639786970a0e0f4c155872f0a1200cc78589170f560b8c139408583a61cbc39682cb00ba0e041c4838b1caa35dc078831500d60c4c0f28567059e0b447a58033023e0814445880f0a0e021410b420595ce230c2ce8b770cfa0edc06c41f18e5e1cb41658007005a017424784930932141c4458b211186164c0f58cf30066047c7858d5b0cfa0e040f681b18476392c1a8415782ae04960e9872f00ca0b34168812500b2244c4478ce082af074c032838707120e2c16882cf0e5e1cb43558059119a338440d82bb0ad60864445824508e6230c33e412f8206074c04d872f000e017403286970eb61a8434f812f066a0b3c1688bd7120a23fc4478b2119c2167c092859d07120ca2097c05b03a600b406686cf023e36442e286450e3e2fd472c410382021d6c397872d0412005c0f6410185d2013a02cc059046502ce00b82608013050c10285c90e71001e003872f001207b4131805d04aa074c34e869b0b6a019408082cf05a204944898911122e223c68388c50f56142417282e30192031c08b839f074a0e9c0818039007615ac4118add0b3219f4020847708e60edc059825b0066406c5bb412580ca3c2c3bc859f16de0abc09280330db2096c2c980390fd60b74064836d025e055c42741258ef21b6409241a383fa01b2092c59f16de091a080c1d30e5e0194168838b0712167412d8219023600e43f78ce101920db444787c10b2604ba026c38b071204042c9859d009a04ba080c0c7063206541c5838918b611d42ce889506620db43e54007801207b4131805d04aa074c34e869b0b6a01940928033023e001c27184dd0082068c1c0838907160b5c0f8803b032a06c418c80c70fc204042ce841d01cd07c60788d771caa0c4c035831503ca18d40e781f11a2d068e131800709c2138c02e85b504aa074c00481250066047c2c9869d00ca3c2c4898911111e20d468388c5034601ac31a85bf1a2e2e9c16f881f10f60a6c56384b71065068e00481ed05ae098c00384dd008209540e98125023e00cc0d1822704ba012a0d1c26300ba1a7434d80650509001e12a81d3024a00cc004805d0d3a16d441289131e16074c02e8033023e16742cf85990b6a1edc45c8825118e164c1c482470436207443482eb048a068c0038b77193a18cc20942eb848e21642da8ac71066001c1db895716ee18d43cd412584aa098404d800903da04941c081eb07350496131825503a6017434e869b024a214448982dc83632ca45c381b085bb01943bc8b6f055e1b3c36c825b0072096481342af8b3e15ac3bc412583d61a7434d8065111e20d40928285807606c606383191c72343401580390bc6107c2854125915e16d476d804b02ce01ac0e78e7c816707ac09e409180f6037c5de40098bb2098c02e825503a602cc34e869b0b6a0194166809b0b26167c2ce82dd070e024441a81250362091c12088250b6a138c270800900b2041443f87ef106604b414288ca8013138427185b506ca371c19b81c910860024464887f106506c641a8087055e371c0e4843a824b20d42da86d9104a3af427182ea812307ac02e80651082231c048833705f20d940d8409183d60cd402e80650482090c123843b010e03241b2809102420494110815f01b207f41d78b1704b23dc216ec1d30b3a167c02e85b5023e0b7217cc33f0cfa0484237815e85d7019412380d9010e07246e342dd9ab60e1c1ae89131222209475e883f09c60cdc120824301b10b6e5c589590076059c03542af8192223c41a850d0bc6371a142c845067d098e2ec80b3007e095434b8263050a074c10181df0bb20abc11282c90a4208841c7829c85a701dc18742c99902437c11042af83a6080c3b981df0a4e148c15781df01d90abe1da90b7044237e40ae8cfe850b080c3b981d31c960a1401d82af05390b0e152852685732eac2e885cf019d0ad62a88b74855f080c0ef85d90a8e065c156c521054b0ed4112429f8ba22c0a13dc20303be09ea14ec59900810a4e0a18220850b03f410181df03a609ee2cc8041032e03b4110849d1b320382131c25504c3164c0e9425d97be18cc0208d1703ca04c212dc193031a0a0212cc315062e)))) (q (q (ReplayFast.packedGroup 6 0x42741038a3502ea3ad41ae82030a4615444ed81951e86225c1c18597050d029e7ac85930086044407980d303da080c72183e90a86148c0eb81970442048482680a70b1204d448085d504a20472088c09b01e7164c02180f30406150c291822103523662079c59306361d0447780d3107e080c070d09f033a0882069cf59008604440bc801d01c2065c2a1801f1c9603f4069816312aa160c0e380f30256296412981cd0bf205fa0b1c11103a6038402181971c96150c72187730a461e5c1e983e90d2e034414f81b081e723bc5c081d3149616446098a530c6203ca070c111008628d42c780e081a7150c10180d302c504462c98110839b094c0cb87b51b2e174c54d82308223010c10180d30222150c0b1c21f0a450446070804281a7154415a85231c96034c3cb410980e21b7a074c2030d5e1dcc1198e4a81c3080c110813b0f2e0dd472583f10399010e7ac804301d204240e9817905fa2814525801d11de2e1c637817501c1043e0b3803a81d3010c074810903a6007c5258a1718c618f447a8ab50b22043c52c8bab05b20e642d88a530b2a1504201860d0546095a087c10903a6010c00f80e9142e318c2c888ef1702292c31e817901e71ae40e98c6311f21eac0ca8a4b066a165407b8a5307ce043c0dc86d5054203ca087c9530756195c01c84bd04320a5407940f79756174407b41098b2603a207bcbab0736173c1c9839501ee3c4c2a040e9808603861018223044208942a38d99076a0382021c109008603a40e9817905fa28145258c0506ba23bc0ba86bc81d3164c02140cf865603a2021c1090406010c12081d302f20bf4502835d054a3c8a021c20302123894357877306b62d140b1837919fe09fc144822d0a4e148405b8225008607cc0878111019e1754498870b0472000c62381ed063632e2120c09b0212080c0eb804305860c6c10181d70a3a034c4a08203213e0b341a6410982120704101410982121abc3b98e4b046609042c78a348483164c119c1ef002a050e0a1814102fd0426084829d03a504260e0810914b20c6c3a088ef1496285c31e85b5146a23d455a8b8704661e5c1ad8241016e0b0a120ca4b005633a44f880a514a6103457d859b05ed04262c982c3054a087c18d874111ea2ad447685210212044415c8fd707020c440f28345208a41043bb818b1a2d08ce09d822082c7058c0ae8527076a0052116c3b51dde1a4a111c1df0559087e6cc8220842f077c0ae8220822b088c08a41f1870e427a0ebc1df0a46077c11282c90a4107062c785da8363292c1458a5283571e4429341a58f0e29ec52f40d58c02181c31781bf01a9068e2ca8246831f150c27883f50342198c0d281ab0b92430c29d418d83ea08920b0c67b0cf21b5c23c4143827605342828142829b07cc2e9868c825b1a3417081ef00d904960f78224823b1b3c699410182760052071c0171405025e32285c502d2224413c8c8d012e422c2118ec4809b07ac5d5403d8b8a19143bd403581f6047487140078ee6120c293400180ba00f401985bb0002074c045804d05d2013c003804109ca26ea003c00103a6001c02882e9009e017434f86a1009a1a5c01682e9009e019400b81ed16c62414484890b106a229c3d580e3040e26ac01d8035032a0c640c7838308ae16ba071c04f03da2d8c48287e306c201ac18b871d037e1db41c8804b01f626ac01d803500ee30040b040518002074c080804d0002074c01e808b007e017401985bb06de08da01ec007005a171400081d30d2e1914751819b0dd6180413c8051098200f2028c2830e46087c2b3403d88863962000c051000e000401e81ec80b3057c110849f088d00f601686450b8a026c2c988f303d6038a000c0010d2e001c016805900a2192c2e2803f0ce605a405a860103f605341df80fb007a0704189803b070230945c581ec80a31dd40268007005a01740328697024a164c096809b02ae013c02d86a10d3e19740288291058a1ca40c684cd06b61d842ce890904b6353a028c775023e026c016859302ae013c0d8865d00b608b4163825f03460d6c481838105ae35dc028803a836300b432e80b483470dbc48183811a49063632e8729045a1c8415b82b106aa0d4409d87351866070a0abc1eb0297197405a812f0276050c2e4815b0c02070c2548224825f1974110815f041607f40ad848d162e01b425f82c7056504b60f68007009a01640928593040e017401985bb023e1dd401f80651ab60e1c4898911122e3af4412883f0f5603343ad835d09c60cdc19c824104d6090c20f82df104e23343f682c10d560ea402a818d0259049602c8007005a00040f6809b0b2603760f58bab049e17240a1822101fe03746ec40ff83d60b5c5d5824f001203fc3a98c4b02be106c2fa40ed9b7a1dbc06ec1fd1c9502d62e585a0816717241f7860080b3016403f408589e2398a034c48f03623aa202cc06903da016402780fd0d2e164c101827b1ca101a602e8007005a01640278319032a1a5c1c3835d0b3217f4020803309e2171414686450c022fd41f7848d01d9016603f805d0d3e1a840268051832a01941b7831905523d5c2cf859d0712030c140404d810a040c0268059000e00b400181ed00ee004c04d8f5902ae2eaa009c05100250136042803b00b201ac1918103032a001c02e803f0006031c034804d092e) (q (ReplayFast.packedGroup 6 0x1c01f81d301ee07b41c380f510620b6a03dcedb02ce012c0de806a804b009452580910366327c03d4091800e00945138a4b14b2254c4778b29170e0c6c0ae804302d618c403dc0a514a5012647b8b7d11de2e1c59480c700521812021cb8102221ae459485b50d8a107c3db82d1036a142c1739028804b164c012903b019e167c2ce8007063601ec3a088ef11ea23b447b88c5156a2c845be8043148a322c521877911420e0485880710306086c16b880b10fe1ecc0078dfb031618e46bb804913a21d3468a400f83d62c7c8328403078e003c2a04043800e009418d859d0b3e033c03d874111f21eac4768b2111ea2ad4477903b008602444a38095149902463a088ed1642356c47a8ab511de23145c08779071201c40c1880b104621fc048809f1fb902461c4821b07021d0447788c5170e2ca44a18c3705ae05740348155133d010e18d874111f21eac477903b0b3e16743b3877701221b4436c856b00850256318813c81232934318809080f70c6c0f58a21143a287c3ef81291fba18c419a873f11de23d403d8b81118a2ad41c486b900e20254175409f878e0bac1a5829a80f71de4070891316e6318c2c689d31dba283a021c8270e8223bc47b88f917022ca445387ab008637ec115863f044e43b404f4025819e07ac003807b06361d044768b21004a356c07b89fa804b28743a088f90f5623dc5be893f0b3e16743bb812313a200940b3910e80f7033c0f5800702120c6c0b1874111da23dc5908b7d1ab603dc03d81671db603a203dc07b01be2e4a088cc890221058e003816311da2c8407b90a08213182c06781eb0b3e167400386cf0eee0c6c0b2874111ee23e45be87ab02ea251c084829902460f444ea830113fd05d63a088f90f5623dc4538b7d11de2ca45c087770d9e167c2ce86d90ad603dc0ba81671db6000c07441758b6a249403d804301f218bc28081d50ef505960b188f901ee1eac4fa86bb02ce08fa0b1cc630b1a272c76d8a06819f167c2ce8599145e28ac25180cf20821b443188c9f163e23bc47a88ed1702231455a8b2120ca3c2c4508d5b08aa01c4175881d10b2202c14d834b078d033e2cc8937000e2864515859f0b3a0c6c3a088ef11da2ca45c388c5164205740678d5b0ef2427c1c083890436086416b806900720556083869d0e5e04d41ee8156819f0c6c3a088f90f5623dc4538b7d11de2e1c5948b810b3224dc2cf859d0d9e1b643bb856b008618f431f8605094a033c4e64043910232240b180390086096c26983a707c605520b1c69d04da179a092c1fd024905762f88ce0827b16cc58f8b8716522e0436287791142115421d826719c2383c21f40918dba1b6c2cf87770d8a195c0fc8372804f1ad4347868d121e3d1474d4025827a02444e84023804e008c0128dee81db36f4076820b1695055e5c08b290f6e05dc2f54151859a0d7477d8c6e828b0b440da81770bd1003e078800e80eb0c9403a4129943a287c3ef86310636144485041118d7200e207ec4df19c103ce4fa87df070e05b485040e9828a27fa070c63118f5035632881e6813f0eac6ab83a6813310246ad408597022ca43db817715c9007626f8e0e802b0a3c423401380fa0a4a003c2e9000e074c2c98015003a004c2e386b50406077c75d81ab07de07fa00ac00703a6004c2c981df01d1004e00381d30002017400981ed059a0e1c0428033023e356c2dd8901054e244c412812108de136c2b282030029021600381d30b26044400e4013800e074c00e80130d7e164c00e8007013613c410181570ee6392c1bb83f70a4e021477f80770ee22eaa018c2cd06ca0544177400785d2001a00fc2d71fda0c4a003c01d0d7e007c01883f51ace1db439980070d96427400181648063007c00e86bf02520c6c28180310b26254c50b8a05213a0bf4529863706ba081c32e80b51a7a2adc059809911de23d447c8b87107e16f455a87ab18de03cc0df810b14b2238c124823d043601c43e982df105e027c0e28f888063007c00e86bf02520c6c2ec820303be1dcc1ad8b450e8223bc47a88f900622e1c41f8ab50f56285c502909d05fa294c31b8c6f1d6a081c32e81bf0216085c1108a5900da0484124823d04ca0cf410d819f100500c6094801f0406077c00e86bf0ee600c40ef8221044a0574675403186361d04477883f01c1007e00e86bf02520c6c273801f07ea359c32d82150eda1ccc39a85c90b961d044778b87049a2554365876904fa01dc25883571b164334187401f81aa00740e084f102c6007c3878a58803f04a40b18a530b76007418d80d503821d0450b801f0b2203f431b88f5156a13c419a859505ae2eac2e481271896100c21582a30c2606e40f2803105a5058e2c980d4826b0b3c1a440d5803a1afc094831b0406077c3b9835b1c960fdc29380b7197203540df85c90b961b0432e803482530c6c00e8f4b037e004c0888877023b2cf463741118c8a1afc14685c504061dcc10b880c8027004c00e40f382520da2069c2c5094d029e0e48563064e20ac3ea8897013f064c04f401d85d20072021c25b0b5d007602180d3014e074c0bc82fd140a292c00e88ef170e31bc079817503bd03ce17e8179140a0d7400e88ef170e0bbc05b81d318de03cc2a1852302ea080a079c2fd02f228141ae801d11de2e1c17780b703a6041c63788f90f56) (ReplayFast.packedGroup 6 0x27bc87786c5063e0bb40518d0d0a6a14fc06485b71c1e168c010826f022d0076003872f0e5a1d044778b8716522e04011804d003a295a028c319007501365c08b2916a61b143db83711b8a0512023c007028d010e09d89490285009e0498ccc804b001c524809314f500766708042802713ac2768321002500560f5818d04420504008400785d2001a009c5910345001e01282610636009400986af000e1d044778b29008e289c26f850707a600542e386011d36196c32e890f213a185c013884d0e1613640d3401586361d044778b29144e3e4c4ed84df0a0e313407e859511ea2ad440a8b871702292c0ac801d0c2a0f746378a05144e0c6c62680c112a607042c88015044e294c03189f0808f164c01240158dc6005407b40258026001c026802500060142012c0470b8e1abc32e80b51526042c300807d021a076c1f581c302720092028c013009a011c0288a9903d62f0a028c0470b8e1abc07d814d03e61ba43498d95068605bc085404d80a2074c009804703da0e1c003803f171600ec166802d013616742cf81eb01e206a42a0854b009602f4026831700d6066401985f50b6618cc0af81211a16240474984e109c61b7442080d9115e0c12026c04b008e07b41ae82cd03a60e1c02680330bea18cc0af81211a16240474984e109c61b7442080d90392338a026c047009a07b2028c013008e19bc003875b00a2254c5138a4b140a0614026873d14a623bc47a8b8116522e1c438831b213a0bf40838e3906ba0bbc6cf80c10aae190c70786fb008a089c50b40518026011c0038051070e42c41c4838b125a27d418d8741012223bc4fe8b29170e007e0ae85b30c621d0447a8ab511de2e0422086c5003e086c1b9813503a2130a028c013008e19bc03480970636301447788ed170e20fc5908051180a23e43d588ed164223bc4fd892d03f2195c31886c516de167c4508372812f01a4009804706361d0447788ed170e20fc590809113fa0d7404c4091808e1abc371804d029a03ec55381eb213d01a60098047000e28744fa804d143e19bc64f88ef11da2e1c41f8b2100a316742cf88a100e2208c0a8404d8332000a023c6af0286011c0fe81ef0466177403e404782920b5c725838d06a60d5c03e839504a6004403681f504160402012c1250442082c036401f8b6618c43a088ef0b3a1b1422d843b048d004e02381d30b26011c00981ed0006025c04d4013808e009400f80130135007e034801e808f011c01286bf000e01440268a2714b2301426f88ef1652141c1e982ab14a60bf44714051980a01340288a53008e001c51384df14b20b5c19a80250d7e23bc47a88f916522e1c4718ab50f5614242838595016e0f4c1e182cf063616440e08f9313b605740488381037235dc1ea824881230e9c1d2818912a607042c8809113e20afc15e8372812303c432e8131065604543044051808e001c0268a2709be0244012404d8b26011e0238a59009a27fc04f8be8809b00940268069002501366e48047804a011c2dd804d00a201a44fe809f812e000a028c04d008e16ec0288025014a294c4fe8c3702da027a052c72b01231afc15583d306361e32026c0470b62013402385bb004a007c52980470b760094820801f8d7e007c7a54047804a011c04880690026025c84e4091808e014451a80a5008e014405d8a53146a009418d87410b2e23bc5c38b2902ba23d455a833512a6166c04889f10c7231c40dc8df1059e0b4405483731d060dac47880e4817728d401286bf1e96007c052c2fd063637c2023c051004a011c034831b0e8223bc47a88ed156a2c840098097000627742f789fd0b0a24b42cf87790c720e042df88a1001f2314123821b10b22c4421d8cb7001d025e0f580250d7e197404b873501f618041f6815b0386082c112409783d6009435f812f0cba01a40098f050e7217240938c4b026604e4109813f0e460b1c67f806d03fa1dca009c1eb1e0a2eac2e4801301da1da407f406983d6082401e80fb01f22d62023c051004a025c18d874111da2c8404f82d70e8223bc5948be511f21eac4768b2111ea2ad440a88c5170e410404886d11e1622841c0817b00d216644f1859d02ba18e4123821b010e255c2df87b3008d027e0f88dd4812f1afc7a581bf06361d044778b87003e31bc84f401f855617143228bab00fa08040ec81ad1992189c04b8c25003d024635f814b0cba02d403e404786d6264c0e582bf05a2087448c8407008d01460038a27004a0144079859901ba2862028c007144e3d2c0df831b0e8223bc5c38c6f13ea0b5c1048d1e804b0094130802503a6024408f8033005a01740038051007e027c26d84e109ba138c04d80a500ca031c2ce859f0175031e18c8195071207a478585fd12260db445786250c66155a05dc0c70632046c06c87dd0056039c364409f804a074c048811f006600b406b805d000e014401f809b0a5607ac04f80a5807603c40d485410a96100c635804a813f019404f80c70f6e1ff43f088ab111620c468e850b07c6181204fc59f0b3a0c640ca82cf014a0e2478582a70bfa244c237836d111e027c11240a5859e0b4410d80d90fb60f7407381570fc22ef204fc20b03fa141c284806d04ca02ea048c025000e00fc04884db09ba010404a80f703d902560e9838700062e2c0874091804a026c0f5802d01ae))) (q (q (ReplayFast.packedGroup 6 0x17408f809114f61f5c1178ad116aa241447f81c91a0e2c8465d8470810f13c4043409785ae35da043c1d30033164c01880430442057c10681f303ea01b409580b11f09004e1b88fe11b8a021a005c04f03da002c34c8012800f001c00c4093800e0d3a00bc007002d024600380ac80cf001c033408f800e044a046c00710a9021600380cc80fb001c2fd407b800e440a03bc007211101ce0038dd880d3001c4a74063800e295a02dc00700b5013e003804e80c3001c4ec405f800e289202bc00714a101560038a5e80a7001c50a4045800e28ca015c00713dd007e0038a02802716cc166806f06ce23ec45c89110fae110464e8cbb0b3e07243cd400b800e16cc027806503da0b340378367117224442208cbb0b3e086c03882470fa6208c00580130ebe03143eb890511fe09a4412883d181e053c16a401386ce0b3435280131b8a23fc7ab871d107a053c0c8400b800e013c0f6836700ca002c009875f018a1f5c48280b903a222bc05040138d4a0842005c367059a030c7ab4005800e007c003800b000a35245284005800a18c4005873f11de2e045e787a3000e022c318873f0b66003401088ef14ae23e43d588f5156a2e1c071863106ba31bc12481c90025001600580051676001c3d18a50800b001c005801d0c621cfc4778b8116a62f3c6df804500560014011402b8c621cfc4768b2111ea2ad465d85b30882167c10c8827048e216c10d88f90f5623bc5c38b8100a601541b68193112e073c68e8f2d05da1aa409a83b112ad0016318873f11da2c8447a8ab5197616cc220859f048e1f4447c87ab11de2e1c5c08503000a0dac0e88de3125e10cc168840517d90016318873f11da2c8447a8ab5197616cc220859f048e1f444778b870a06021c1f38057000a032c0154057800e2764318873f11da2c8447a8ab5197616cc22082470fa2086c47b88ef0a06015c39782d5063e3d3417b4057810e2e043db82d1026a02840db8b490926100c3fa4025800e42bc7858024808b18c46ba4031841e1ac4119402983ea057a013c00714a2110410d8b11030621fc52b90890b260f1c64e400b800e002c6a48a488043001c014400b9a92001c010808b003a00340d78027001618f450a8c13146613943a0802991da03d4071400b800e002c0068a570e7e23bc47688f917022e1c3d585e50bce1ae40e480e3000e081c4a7808b01ea13942b18a331056304c50a83e106ba036c01888968017001c006800b0bbe0474071400b800e003407180070e7e23b404580f509ca002c51940278042001c0068017000e27bc0578f64804b001c50190af02a10086003802114be292c0128a170b1a23bc5c08b53170e371401381990349009e0038a5f14960dc431e895313e2073c7f0836301b604d45e84025800e008452f8431004a06640134025800e00844a98a4b14be007428189f102d6073c7b288ef17022d4c1b88dc51fc2036c4318045195d00860108029004a3012014cc61005100de01b871e809319440fd805f02d208d406980108053001c0108029003a016c02b8a1500460664003858d11da2c842cf88ef118a2e0431e8207009a0cd452b806100920e2470940618d2e19440fd805f02d208d439082c50021017e16b814101f20e540be818680af001c609805e809b001c4a78a03215e0b341ae816d1ab62dbc04e83d1073e0e9c14c84bd104e0b04029805720163c940464021800e0084524836f0eca001c524804580b60112010c00700b6008466680458d2e024c2e686e30d1e1a34077864f1932092c0f34021800e00a4001801d03be05cc4f790ef14061cfc4778b81170e008c01080611d3e1cb40d783d305e201140314021800e05cc39f88f90f5623d440a8003140600740ef86970042304c0318a5705ae0132031c5cd0dc61be4096820d0029013639f88ed1642167c4778b81127a001c50a90ef13de253c03b89d90156114c06181e5083210d41854049800e06bc52b85e70bca1ae42ce81c907ae0f84123881d10b209140b04045816e25241068526804b23bc5a98199004900a60b88028806f32643464029800e00a45248a4b199a001c5248093008a00dc0448f0e808b001c0a940298b26001c52f89f11a7e3d92010c00713de05cc34b82650d3a09cc6d981e314ae0e040f281370b9a1b8c23d8de9011d0076003801d009e00fc00c800101ae0084045810300e50086003801d009e00fc5eb8905111e350c01d88af0032000401681d3004200cc2ad8d1d0b32012c035822700810086003801d009e00fc5eb8905111e350c01d88af00320174000802d0042012c41d809b03d601ea010c007009e00fc5eb8905111e350c01d864f05e6026a00ec00702260c6c003801f003a1d044778b5317ae001c3a088f510e223bc5c38b291702253c50a87270c7a057436280450052383c042872d0b6e041c08b401d8636001c0898007003a007e6308a48803b001c3a088ef16a60074045800d09be2f5c0d787b7002e013200ec74111de2d4c00e8bd7000e1d044768b2111de2e1c594894f14be2944450859f003d00766a480070e8223dc5be88ef170e2ca4218894f003a0084011820703c218144ec401d800e253c32787410e5e008c04482f3003a276431f8048809b001c1668a03189a024c17287648047001c02f4021800e1d044778b87161223d440a8b2902e6) (ReplayFast.packedGroup 5 0x2c01e401b801e00140048c6103be000c2e28bab003d003e00a8d49001e00662cc8044801f00246a48207009a07ac07b400b82821d5c00d8058801300240058003001e013c0e9803303da001c5eb805d0002047c48382d70b762f842c988c90702026c4da867703d608ec237835100e60892007c0150012002c047874111de23d44768ab516423524034807b00ae00ac2ce85931142167c31c80230022018c03b85bb1e1616fc1c0800e8023010c0f580290021002e004800b009e074c01f80071752000408f803b17c202141c080970135002e005801598c20152005c0090016081c3a088ef11ea23b459488c5156a2c840478d4900ae16742c988a10b3e091c038818310b2202c43580230a56005403180770b760f1c0138b770c6e12cc2968506802b008c2c9805b000a010c0ee859300230b5c0a48015002201cc1ca83528017081c3a088ef16a6164c5eb804c8013001400581d30012000c0f6802d053900260e9806f03da0a7402d803303a6013c278818f00320174000811f0b7629ec2c98907119219dc23782d702be089412780088033197435683bb01660fdc00c400b80160094529805513e20dbc00e4025804a318401140258016000c0128005005b164c16b84f11756093c2e48127006a0812012c01f06de27f44ee801d8c7200ba005c00b1a92008a009c0d10375002e002805b0026318402a805700a618dc69e88ef11ea23b45c3883f118a2ad4590859d1142167c0388823004a015c10382d70016018c2dd8026803304ac278865d0b8e1ab401b81c3016a05fc03c80d10d11004e32e83f50a8603ac29e894d03ee3c34036846504522222005c65d0d5a2f0c05a8118800b0014027800b011600b4032801d0a06003400080d702062f5c62a890b09da13ac3d5836f175a1c740e781d1014d002e00e8005005a074c02d800b0026026c0e9805b00de07b42c98c1300961904024806a8027013c1b780650a0600cc31a80191226244448b883516a61eac1b88fe11b8a1d7c00981050bbe20a43ea82ed05ea225c16884048033026c2cf80330b3a18d431985b30c5e013c1b7850300de006453d8905115e00c402e811f0b263c2c5688b5507120ecc12385eb103a07440e48244806301bc0f684f100d6164c01880430442057c10681f3129201b40958f85058e0e046b98720803301bc0f684f100320002005c0050136001402d800b03a600b4027801d00de07b403f80010d2a01ac2c98c13009101fe027808900fe1a5c34a819900d501fe37185cd0df21a3401b8c9901a901be027806f070e213c7a1807e80170014027836f03a600b400e85030066002c19a80870002)) (q (ReplayFast.packedGroup 4 0x34000805d0206022c01985bb001e01042728f90801f000c002808b00120034081800100ba00cc2dd800f002300ec027836f00ca1d7411b8bad032a2424485803f016e030c38e82a9114e1eac0d083ad0bc2012c14b8d5309a2115a007c003001a002402e80330b76013c1b781030116002e11b89ab007d0026001808b001235242c78044801300140018009033619142e286eb011602fc5fa850100161d044778b290f4601847c9805f09e20a3472c828300da00f410080128017001400485c5000602fc37582790c8a00346a4874111de2e1c2e28017003e26ac63781bf08950026001800d0116001400487410016019c040400b81160114031805709ca16ec01040098006003400280091a92023402b806101161d0403185bb0042137c02f88f90f5623dc5be88f5156a23bc5c3872f0a56005c00f807d06ba3ad4637838305de0eb42f080b70342014c31b823d04320df47fb400980060034045800b1a92018c02b802b0b7601d401084df0011002e001800d002e022c113874111de2d4c3d1809300c6007c02985bb059a18dc53780099356017a001c00303a6164c0018009000a003c01f809b012a002c0f6400f8006074c002800903be01bc18381ec800700542c980150012006c00780051a920064001801f001707ac32285c50022) (ReplayFast.packedGroup 3 0x180070c16011c0028259062e0c6436786e30dd605a40358083007600040e987f7072a324c0f640078006001c006808b0636011c0c0836f0206017418c85bb0076163c0058040800f001c002809a800f000c0028051000a000c0e9804f062a26ac0038001023e2f84042838105ae3952002c31b0007000c0458009000a163c0204005800a003c2e28003001a0024000805d0206022c05f80130076012c027836f00ca004453d8bad032a170c2e0890b018602e438e85ad05761eac26885e10071004e002800f0b8a000c05f86eb04f21914004804f06de0034081871d037e17144d5844a801f0024027836f0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h26 h32 h44 h46 h47 h48 h58 h59 h61 h64 h90 h91 h120 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u96 := (R u32 Z1587 32)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3489,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z939 91),Z4087,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1745,(R Z2588 u122 122)⟩,⟨⟨(R u71 Z312 71),Z3689,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1886,Z2730⟩,⟨⟨(R Z550 u44 44),Z3874,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1356 91),(R u121 Z2109 121),Z2858⟩,⟨⟨(R u71 Z723 71),Z3969,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2372,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3522,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z979,Z4118,Z979,Z979⟩,Z1783,Z2633⟩,⟨⟨(R u1 Z383 1),Z3757,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),(R u70 Z1941 70),Z2762⟩,⟨⟨Z580,Z3901,Z580,Z580⟩,(R u26 Z1391 26),(R Z2164 u122 122),(R u120 Z2907 120)⟩,⟨⟨(R u1 Z802 1),Z3993,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1584 u96 96),(R u47 Z2393 47),Z3328⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3593,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1019,Z4139,Z1019,Z1019⟩,(R Z1825 u44 44),Z2663⟩,⟨⟨(R u26 Z431 26),Z3792,(R u26 Z431 26),(R u26 Z431 26)⟩,(R Z1186 u56 56),(R u71 Z1991 71),(R u120 Z2791 120)⟩,⟨⟨Z622,Z3926,Z622,Z622⟩,Z1457,(R (R Z2222 u111 111) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u26 Z847 26),Z4013,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u65 Z1673 65),(R u57 Z2505 57),Z3380⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1054 u69 69),Z1841,Z2688⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,(R u26 Z1270 26),(R u57 Z2072 57),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z670 70),Z3945,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1485 32),Z2276,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z896 u90 90),Z4037,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1705,Z2557,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z952,Z4103,Z952,Z952⟩,Z1751,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3703,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),Z1895,Z2739⟩,⟨⟨Z557,Z3878,Z557,Z557⟩,(R u91 Z1365 91),(R (R (R Z2140 u44 44) u46 46) u58 58),(R u120 Z2889 120)⟩,⟨⟨Z739,Z3975,Z739,Z739⟩,(R u32 Z1543 32),(R Z2378 u112 112),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z989,Z4123,Z989,Z989⟩,Z1794,(R Z2644 u123 123)⟩,⟨⟨(R u65 Z402 65),Z3763,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),(R u70 Z1949 70),(R Z2777 u56 56)⟩,⟨⟨Z596,Z3905,Z596,Z596⟩,Z1395,(R Z2169 u122 122),(R u120 Z2911 120)⟩,⟨⟨Z814,Z3997,Z814,Z814⟩,(R (R u32 Z1611 32) u64 64),(R u47 Z2401 47),Z3337⟩⟩,⟨⟨⟨Z164,Z3610,Z164,Z164⟩,⟨(R Z1028 u5 5),Z4151,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1829,Z2676⟩,⟨⟨(R u26 Z440 26),Z3806,(R u26 Z440 26),(R u26 Z440 26)⟩,(R Z1210 u96 96),(R u71 Z2003 71),Z2796⟩,⟨⟨(R Z632 u69 69),Z3930,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1465,Z2257,Z3096⟩,⟨⟨(R u26 Z854 26),Z4020,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u65 Z1681 65),(R u121 Z2522 121),Z3386⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3645,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1063 6),Z1849,(R u120 Z2692 120)⟩,⟨⟨(R u91 Z503 91),Z3840,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u26 Z1283 26),(R u57 Z2080 57),(R u120 Z2836 120)⟩,⟨⟨Z682,Z3955,Z682,Z682⟩,Z1491,Z2309,Z3200⟩,⟨⟨Z905,Z4042,Z905,Z905⟩,Z1721,(R Z2565 u58 58),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3509,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,Z4108,Z964,Z964⟩,Z1763,Z2617⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3712,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1912 6),(R Z2750 u125 125)⟩,⟨⟨Z569,Z3882,Z569,Z569⟩,(R (R u91 Z1373 91) u123 123),Z2144,(R u120 Z2893 120)⟩,⟨⟨(R u48 Z752 48),Z3979,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1560 u27 27),(R u48 (R u47 Z2384 47) 48),Z3317⟩⟩,⟨⟨⟨Z88,Z3563,Z88,Z88⟩,⟨Z999,Z4129,Z999,Z999⟩,Z1799,Z2649⟩,⟨⟨(R u65 Z411 65),Z3780,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1152 71),Z1958,(R u120 Z2782 120)⟩,⟨⟨Z607,Z3916,Z607,Z607⟩,Z1421,(R (R Z2194 u44 44) u59 59),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u65 Z828 65),Z4003,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1644 1),Z2488,Z3352⟩⟩,⟨⟨⟨Z190,Z3616,Z190,Z190⟩,⟨Z1037,Z4156,Z1037,Z1037⟩,Z1833,(R u120 Z2680 120)⟩,⟨⟨Z454,Z3813,Z454,Z454⟩,(R u57 (R u26 Z1226 26) 57),(R u48 Z2022 48),Z2817⟩,⟨⟨(R u6 Z644 6),Z3936,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),Z2264,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u26 Z863 26),Z4025,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1687,(R u121 Z2529 121),Z3413⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3656,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1073 6),Z1860,Z2703⟩,⟨⟨(R u91 Z510 91),Z3860,(R u91 Z510 91),(R u91 Z510 91)⟩,(R (R u26 Z1293 26) u58 58),(R u121 Z2093 121),(R u120 Z2840 120)⟩,⟨⟨(R u47 (R u7 Z695 7) 47),Z3959,(R u47 (R u7 Z695 7) 47),(R u47 (R u7 Z695 7) 47)⟩,(R u26 Z1499 26),(R (R Z2326 u111 111) u125 125),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z925,Z4047,Z925,Z925⟩,Z1730,Z2570,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z975,Z4113,Z975,Z975⟩,Z1775,Z2623⟩,⟨⟨Z368,Z3718,Z368,Z368⟩,(R u7 Z1120 7),(R u6 Z1924 6),Z2758⟩,⟨⟨Z576,Z3896,Z576,Z576⟩,(R u32 (R u26 Z1387 26) 32),Z2154,(R u120 Z2900 120)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3987,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1575,(R u48 (R u47 Z2388 47) 48),Z3321⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3569,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z4134,Z1003,Z1003⟩,(R Z1820 u44 44),Z2656⟩,⟨⟨(R u26 Z424 26),Z3786,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1158,(R u47 (R u7 Z1973 7) 47),Z2786⟩,⟨⟨Z613,Z3920,Z613,Z613⟩,(R Z1451 u61 61),(R (R Z2217 u111 111) u123 123),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u65 Z835 65),Z4009,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u1 Z1655 1),(R u57 Z2497 57),Z3373⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3620,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1045,Z4161,Z1045,Z1045⟩,Z1837,(R u120 Z2684 120)⟩,⟨⟨(R Z471 u90 90),Z3823,(R Z471 u90 90),(R Z471 u90 90)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2059 u112 112),Z2821⟩,⟨⟨(R u70 Z661 70),Z3941,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1480 u125 125),(R Z2271 u112 112),(R Z3104 u122 122)⟩,⟨⟨Z878,Z4030,Z878,Z878⟩,Z1698,Z2541,Z3424⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3663,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1079,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u91 Z519 91),Z3864,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u91 Z1350 91),(R u121 Z2102 121),Z2845⟩,⟨⟨(R u47 (R u7 Z704 7) 47),Z3965,(R u47 (R u7 Z704 7) 47),(R u47 (R u7 Z704 7) 47)⟩,(R (R Z1528 u90 90) u96 96),Z2361,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z931,Z4081,Z931,Z931⟩,Z1741,Z2577,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3491,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z942 91),Z4088,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1746,(R Z2589 u122 122)⟩,⟨⟨(R u71 Z313 71),Z3690,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1889,Z2732⟩,⟨⟨(R Z551 u44 44),Z3875,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u91 Z1359 91),Z2117,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z726 71),Z3970,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),Z2374,(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3524,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z980,Z4120,Z980,Z980⟩,Z1784,Z2639⟩,⟨⟨(R u1 Z386 1),Z3759,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1129 7),(R u70 Z1944 70),Z2770⟩,⟨⟨Z583,Z3902,Z583,Z583⟩,(R u32 Z1392 32),(R Z2166 u122 122),(R u120 Z2908 120)⟩,⟨⟨(R u1 Z804 1),Z3994,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1601 32),(R u47 Z2394 47),Z3331⟩⟩,⟨⟨⟨Z161,Z3594,Z161,Z161⟩,⟨Z1022,Z4147,Z1022,Z1022⟩,Z1826,Z2667⟩,⟨⟨(R u26 Z433 26),Z3801,(R u26 Z433 26),(R u26 Z433 26)⟩,(R u120 Z1193 120),(R u71 Z1994 71),(R u120 Z2792 120)⟩,⟨⟨Z625,Z3927,Z625,Z625⟩,Z1459,Z2251,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z849,Z4014,Z849,Z849⟩,(R u65 Z1675 65),(R u57 Z2506 57),Z3382⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1056 u69 69),Z1846,Z2689⟩,⟨⟨Z481,Z3835,Z481,Z481⟩,(R u26 Z1272 26),(R u57 Z2074 57),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z676 70),Z3946,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u26 Z1486 26),(R u47 Z2289 47),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R Z897 u90 90),Z4038,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1707,Z2560,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z4104,Z954,Z954⟩,Z1752,Z2594⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3707,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R Z1900 u69 69),Z2745⟩,⟨⟨Z560,Z3879,Z560,Z560⟩,(R (R u91 Z1370 91) u123 123),(R (R Z2141 u44 44) u58 58),(R u120 Z2890 120)⟩,⟨⟨(R u48 Z746 48),Z3976,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1544 32),(R Z2379 u112 112),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3547,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z4125,Z992,Z992⟩,Z1795,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z403 65),Z3775,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1146 71),(R u70 Z1950 70),(R Z2779 u56 56)⟩,⟨⟨Z599,Z3906,Z599,Z599⟩,(R u91 Z1409 91),Z2170,(R u57 Z2926 57)⟩,⟨⟨(R u65 Z821 65),Z3998,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R u32 Z1612 32) u64 64),(R u47 Z2408 47),Z3339⟩⟩,⟨⟨⟨Z187,Z3611,Z187,Z187⟩,⟨Z1032,Z4152,Z1032,Z1032⟩,Z1830,Z2677⟩,⟨⟨Z443,Z3809,Z443,Z443⟩,Z1216,(R Z2005 u111 111),Z2797⟩,⟨⟨Z633,Z3933,Z633,Z633⟩,Z1466,Z2258,Z3097⟩,⟨⟨(R u26 Z856 26),Z4021,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u65 Z1682 65),(R u121 Z2523 121),Z3388⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3651,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1067 6),Z1850,Z2693⟩,⟨⟨Z504,Z3854,Z504,Z504⟩,(R u26 Z1286 26),(R u57 Z2081 57),(R u120 Z2837 120)⟩,⟨⟨Z686,Z3956,Z686,Z686⟩,(R u32 (R u26 Z1492 26) 32),Z2311,Z3204⟩,⟨⟨Z911,Z4043,Z911,Z911⟩,Z1722,(R Z2566 u58 58),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3510,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z967,Z4110,Z967,Z967⟩,Z1768,(R Z2618 u59 59)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3713,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1915 6),(R Z2751 u125 125)⟩,⟨⟨Z572,Z3883,Z572,Z572⟩,(R (R u91 Z1374 91) u123 123),Z2145,(R u120 Z2894 120)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3980,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u91 Z1571 91),(R u48 (R u47 Z2385 47) 48),Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4130,Z1000,Z1000⟩,Z1803,Z2650⟩,⟨⟨(R u65 Z412 65),Z3782,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u71 Z1153 71),(R u7 Z1962 7),(R u120 Z2783 120)⟩,⟨⟨Z609,Z3917,Z609,Z609⟩,(R (R Z1427 u90 90) u96 96),Z2198,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z830 65),Z4004,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1647 1),(R u57 Z2490 57),Z3353⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3617,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1039,Z4157,Z1039,Z1039⟩,Z1834,Z2681⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,(R u57 Z1234 57),(R Z2034 u56 56),Z2818⟩,⟨⟨(R u6 Z647 6),Z3937,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),Z2265,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z868,Z4026,Z868,Z868⟩,Z1693,(R u121 Z2531 121),Z3415⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3658,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1074 6),Z1864,Z2704⟩,⟨⟨(R u91 Z512 91),Z3861,(R u91 Z512 91),(R u91 Z512 91)⟩,(R (R u26 Z1294 26) u58 58),(R u121 Z2096 121),(R u120 Z2841 120)⟩,⟨⟨(R u7 Z700 7),Z3960,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1500 26),(R Z2327 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u91 Z926 91),Z4078,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1731,Z2571,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z976,Z4114,Z976,Z976⟩,Z1777,Z2626⟩,⟨⟨(R u1 Z370 1),Z3719,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u70 Z1935 70),Z2759⟩,⟨⟨Z577,Z3897,Z577,Z577⟩,(R u32 (R u26 Z1388 26) 32),Z2156,(R u120 Z2902 120)⟩,⟨⟨Z792,Z3988,Z792,Z792⟩,Z1576,(R u48 (R u47 Z2389 47) 48),Z3322⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3570,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4135,Z1004,Z1004⟩,(R Z1821 u44 44),Z2657⟩,⟨⟨Z425,Z3787,Z425,Z425⟩,Z1163,(R u47 (R u7 Z1976 7) 47),Z2787⟩,⟨⟨Z616,Z3921,Z616,Z616⟩,(R Z1452 u61 61),(R (R Z2219 u111 111) u123 123),Z3052⟩,⟨⟨(R u65 Z837 65),Z4010,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u1 Z1656 1),(R u57 Z2499 57),Z3375⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3623,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1048,Z4165,Z1048,Z1048⟩,Z1838,(R u120 Z2685 120)⟩,⟨⟨(R Z472 u90 90),Z3824,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u121 (R u91 Z1258 91) 121),Z2064,Z2823⟩,⟨⟨(R u70 Z664 70),Z3942,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1481,(R Z2272 u112 112),Z3158⟩,⟨⟨Z884,Z4031,Z884,Z884⟩,Z1699,Z2545,Z3425⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3665,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),(R Z1876 u5 5),(R Z2725 u61 61)⟩,⟨⟨Z522,Z3866,Z522,Z522⟩,(R u91 Z1351 91),(R u121 Z2104 121),Z2846⟩,⟨⟨(R u47 (R u7 Z706 7) 47),Z3966,(R u47 (R u7 Z706 7) 47),(R u47 (R u7 Z706 7) 47)⟩,(R (R Z1529 u90 90) u96 96),Z2362,Z3246⟩,⟨⟨(R u91 Z933 91),Z4083,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1742,Z2579,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3498,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z947,Z4089,Z947,Z947⟩,Z1748,(R Z2591 u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3699,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1890,Z2733⟩,⟨⟨(R Z552 u44 44),Z3876,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1360 91),Z2126,(R u120 Z2887 120)⟩,⟨⟨(R u71 Z729 71),Z3973,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1537 32),(R Z2376 u112 112),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3531,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z986,Z4121,Z986,Z986⟩,Z1786,(R Z2641 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3760,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u70 Z1946 70),Z2771⟩,⟨⟨Z586,Z3903,Z586,Z586⟩,(R u32 Z1393 32),(R Z2167 u122 122),(R u120 Z2909 120)⟩,⟨⟨(R u1 Z806 1),Z3995,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R u32 Z1609 32) u64 64),(R u47 Z2398 47),Z3333⟩⟩,⟨⟨⟨Z162,Z3596,Z162,Z162⟩,⟨(R Z1025 u5 5),Z4148,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1827,(R u120 Z2674 120)⟩,⟨⟨Z434,Z3803,Z434,Z434⟩,(R u120 Z1196 120),(R u71 Z1997 71),(R u120 Z2793 120)⟩,⟨⟨(R Z627 u69 69),Z3928,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,Z2252,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u26 Z850 26),Z4015,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u65 Z1676 65),(R u121 Z2516 121),Z3384⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3642,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1057,Z1847,(R u120 Z2690 120)⟩,⟨⟨(R Z495 u27 27),Z3837,(R Z495 u27 27),(R Z495 u27 27)⟩,(R u26 Z1275 26),(R u57 Z2076 57),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z677 70),Z3951,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u26 Z1487 26),Z2294,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨Z898,Z4039,Z898,Z898⟩,Z1710,(R Z2562 u58 58),Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3506,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z962,Z4106,Z962,Z962⟩,Z1754,(R Z2615 u59 59)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3708,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R Z1901 u69 69),(R Z2747 u125 125)⟩,⟨⟨Z563,Z3880,Z563,Z563⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2142 u46 46) u58 58),(R u120 Z2891 120)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3977,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,Z1549,(R Z2381 u112 112),(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3548,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z994,Z4126,Z994,Z994⟩,Z1796,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z405 65),Z3776,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨(R Z602 u5 5),Z3911,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1410 91),(R u47 Z2181 47),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z824 65),Z4001,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R u32 Z1613 32) u64 64),(R u48 (R u47 Z2444 47) 48),Z3341⟩⟩,⟨⟨⟨Z188,Z3613,Z188,Z188⟩,⟨Z1034,Z4153,Z1034,Z1034⟩,Z1831,(R u120 Z2678 120)⟩,⟨⟨Z448,Z3810,Z448,Z448⟩,(R u57 (R u26 Z1223 26) 57),Z2011,Z2804⟩,⟨⟨(R u6 Z635 6),Z3934,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,Z2259,Z3098⟩,⟨⟨Z858,Z4022,Z858,Z858⟩,(R u65 Z1684 65),(R u121 Z2525 121),Z3390⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3652,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1069 6),Z1851,Z2697⟩,⟨⟨(R u91 Z506 91),Z3858,(R u91 Z506 91),(R u91 Z506 91)⟩,(R (R u26 Z1291 26) u58 58),(R u57 Z2083 57),(R u120 Z2838 120)⟩,⟨⟨(R u7 Z688 7),Z3957,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 (R u26 Z1493 26) 32),(R (R Z2323 u111 111) u125 125),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z919 u27 27),Z4045,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1725,(R Z2567 u58 58),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3512,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z972,Z4111,Z972,Z972⟩,Z1772,(R Z2619 u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3715,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1918 6),(R Z2752 u125 125)⟩,⟨⟨Z574,Z3884,Z574,Z574⟩,Z1375,Z2147,(R u120 Z2896 120)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3981,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u91 Z1572 91),(R u48 (R u47 Z2386 47) 48),Z3319⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3566,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4131,Z1001,Z1001⟩,Z1806,Z2651⟩,⟨⟨Z417,Z3783,Z417,Z417⟩,(R u71 Z1155 71),(R u47 (R u7 Z1967 7) 47),Z2784⟩,⟨⟨Z610,Z3918,Z610,Z610⟩,Z1428,Z2200,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z832 65),Z4005,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u1 Z1650 1),(R u57 Z2493 57),Z3359⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3618,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1041,Z4159,Z1041,Z1041⟩,Z1835,Z2682⟩,⟨⟨(R Z468 u90 90),Z3817,(R Z468 u90 90),(R Z468 u90 90)⟩,(R u57 Z1235 57),(R u120 Z2043 120),Z2819⟩,⟨⟨(R u6 Z650 6),Z3938,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2269,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z872,Z4027,Z872,Z872⟩,Z1695,(R u121 Z2532 121),Z3417⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3660,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1076 6),Z1866,Z2713⟩,⟨⟨Z513,Z3862,Z513,Z513⟩,(R (R u26 Z1295 26) u58 58),(R u121 Z2098 121),Z2843⟩,⟨⟨(R u47 (R u7 Z701 7) 47),Z3961,(R u47 (R u7 Z701 7) 47),(R u47 (R u7 Z701 7) 47)⟩,Z1516,(R (R Z2328 u111 111) u125 125),Z3211⟩,⟨⟨Z928,Z4079,Z928,Z928⟩,Z1733,Z2573,Z3456⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z977,Z4116,Z977,Z977⟩,Z1778,Z2630⟩,⟨⟨(R u1 Z373 1),Z3721,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R u70 Z1938 70),Z2760⟩,⟨⟨Z578,Z3898,Z578,Z578⟩,(R u26 Z1389 26),Z2158,(R u120 Z2903 120)⟩,⟨⟨(R u1 Z795 1),Z3991,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u91 Z1578 91),(R u48 (R u47 Z2390 47) 48),Z3323⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3589,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1006,Z4137,Z1006,Z1006⟩,(R Z1823 u44 44),Z2661⟩,⟨⟨(R u26 Z427 26),Z3789,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u32 Z1168 32),(R u47 (R u7 Z1978 7) 47),Z2788⟩,⟨⟨Z618,Z3922,Z618,Z618⟩,(R Z1453 u61 61),(R Z2220 u123 123),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z840,Z4011,Z840,Z840⟩,Z1661,(R u57 Z2502 57),Z3376⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3629,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1051 u69 69),Z4166,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1839,(R u120 Z2686 120)⟩,⟨⟨(R Z473 u90 90),Z3825,(R Z473 u90 90),(R Z473 u90 90)⟩,(R u121 Z1260 121),(R u57 Z2067 57),Z2824⟩,⟨⟨(R u70 Z667 70),Z3943,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2274 u112 112),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R Z892 u90 90),Z4034,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1701,Z2548,Z3427⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3668,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1880,(R Z2726 u61 61)⟩,⟨⟨Z527,Z3868,Z527,Z527⟩,(R u91 Z1353 91),(R u121 Z2106 121),Z2849⟩,⟨⟨(R u71 Z717 71),Z3967,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1530 u90 90) u96 96),Z2363,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨(R u91 Z935 91),Z4084,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1743,Z2583,Z3486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z951,Z4102,Z951,Z951⟩,Z1749,(R Z2592 u122 122)⟩,⟨⟨Z315,Z3701,Z315,Z315⟩,(R u70 Z1099 70),Z1892,Z2738⟩,⟨⟨(R Z553 u44 44),Z3877,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1362 91),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2888 120)⟩,⟨⟨(R Z735 u111 111),Z3974,(R Z735 u111 111),(R Z735 u111 111)⟩,(R u32 Z1538 32),(R Z2377 u112 112),Z3291⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3545,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z988,Z4122,Z988,Z988⟩,Z1789,(R Z2642 u123 123)⟩,⟨⟨(R u65 Z399 65),Z3762,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R u70 Z1947 70),(R Z2776 u56 56)⟩,⟨⟨Z590,Z3904,Z590,Z590⟩,(R u32 Z1394 32),(R Z2168 u122 122),(R u120 Z2910 120)⟩,⟨⟨(R u1 Z811 1),Z3996,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R u32 Z1610 32) u64 64),(R u47 Z2399 47),Z3335⟩⟩,⟨⟨⟨Z163,Z3609,Z163,Z163⟩,⟨(R Z1027 u5 5),Z4150,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1828,Z2675⟩,⟨⟨(R u26 Z437 26),Z3805,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u120 Z1202 120),(R u71 Z2000 71),(R u120 Z2794 120)⟩,⟨⟨(R Z628 u69 69),Z3929,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2253,Z3095⟩,⟨⟨Z852,Z4018,Z852,Z852⟩,(R u65 Z1679 65),(R u121 Z2519 121),Z3385⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3644,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1060 6),Z1848,(R u120 Z2691 120)⟩,⟨⟨(R Z500 u27 27),Z3839,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u26 Z1277 26),(R u57 Z2078 57),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z679 70),Z3952,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1488 26),Z2307,Z3198⟩,⟨⟨Z902,Z4041,Z902,Z902⟩,Z1715,(R Z2563 u58 58),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3508,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z963,Z4107,Z963,Z963⟩,Z1760,(R Z2616 u59 59)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3710,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1905,(R Z2748 u125 125)⟩,⟨⟨Z568,Z3881,Z568,Z568⟩,(R (R u91 Z1372 91) u123 123),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u120 Z2892 120)⟩,⟨⟨(R u32 Z751 32),Z3978,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1550,(R u48 (R u47 Z2383 47) 48),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3550,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4127,Z998,Z998⟩,Z1798,Z2647⟩,⟨⟨(R u65 Z408 65),Z3778,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1150 71),Z1952,(R u120 Z2781 120)⟩,⟨⟨(R Z606 u5 5),Z3912,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u91 Z1411 91),(R u47 Z2188 47),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z826 65),Z4002,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3351⟩⟩,⟨⟨⟨Z189,Z3615,Z189,Z189⟩,⟨Z1035,Z4155,Z1035,Z1035⟩,Z1832,(R u120 Z2679 120)⟩,⟨⟨Z451,Z3811,Z451,Z451⟩,(R u57 (R u26 Z1225 26) 57),(R u48 Z2016 48),Z2806⟩,⟨⟨(R u6 Z638 6),Z3935,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,Z2263,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u26 Z860 26),Z4023,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1685 65),(R u121 Z2528 121),Z3412⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3654,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1071 6),Z1852,Z2700⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,(R (R u26 Z1292 26) u58 58),Z2086,(R u120 Z2839 120)⟩,⟨⟨(R u7 Z694 7),Z3958,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1494 26) 32),(R (R Z2325 u111 111) u125 125),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z923 u27 27),Z4046,(R Z923 u27 27),(R Z923 u27 27)⟩,Z1727,Z2568,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z973,Z4112,Z973,Z973⟩,Z1774,(R Z2620 u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3716,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1921 6),Z2753⟩,⟨⟨Z575,Z3886,Z575,Z575⟩,(R u32 (R u26 Z1386 26) 32),Z2148,(R u120 Z2899 120)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3982,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u91 Z1573 91),(R u48 (R u47 Z2387 47) 48),Z3320⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3568,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z4133,Z1002,Z1002⟩,Z1812,Z2655⟩,⟨⟨Z421,Z3784,Z421,Z421⟩,(R u71 Z1156 71),(R u7 Z1971 7),Z2785⟩,⟨⟨Z612,Z3919,Z612,Z612⟩,(R Z1450 u61 61),Z2205,(R u121 Z2944 121)⟩,⟨⟨(R u65 Z834 65),Z4006,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u1 Z1653 1),(R u57 Z2496 57),Z3372⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3619,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1043,Z4160,Z1043,Z1043⟩,Z1836,Z2683⟩,⟨⟨Z469,Z3821,Z469,Z469⟩,(R u121 (R u91 Z1255 91) 121),(R u120 Z2049 120),Z2820⟩,⟨⟨(R Z656 u46 46),Z3940,(R Z656 u46 46),(R Z656 u46 46)⟩,(R Z1479 u125 125),(R Z2270 u112 112),(R Z3103 u123 123)⟩,⟨⟨Z875,Z4029,Z875,Z875⟩,Z1696,Z2537,Z3418⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3661,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1077 6),Z1869,(R Z2721 u61 61)⟩,⟨⟨(R u91 Z516 91),Z3863,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u91 Z1349 91),(R u121 Z2100 121),Z2844⟩,⟨⟨(R u7 Z703 7),Z3962,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2360,(R u47 Z3231 47)⟩,⟨⟨(R u91 Z929 91),Z4080,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1736,Z2574,Z3458⟩⟩⟩,⟨⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z978,Z4117,Z978,Z978⟩,Z1780,Z2632⟩,⟨⟨(R u1 Z377 1),Z3756,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1126 7),(R u70 Z1940 70),Z2761⟩,⟨⟨Z579,Z3900,Z579,Z579⟩,(R u26 Z1390 26),Z2161,(R u120 Z2906 120)⟩,⟨⟨(R u1 Z798 1),Z3992,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u91 Z1579 91),(R u48 (R u47 Z2392 47) 48),Z3327⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3591,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1013,Z4138,Z1013,Z1013⟩,(R Z1824 u44 44),Z2662⟩,⟨⟨Z428,Z3791,Z428,Z428⟩,(R u32 Z1174 32),(R u71 Z1988 71),(R u120 Z2790 120)⟩,⟨⟨Z619,Z3925,Z619,Z619⟩,(R Z1454 u61 61),(R (R Z2221 u111 111) u123 123),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨Z845,Z4012,Z845,Z845⟩,(R u65 Z1670 65),(R u57 Z2503 57),Z3378⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1053 u69 69),Z4167,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1840,Z2687⟩,⟨⟨Z474,Z3830,Z474,Z474⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z668 70),Z3944,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1483 32),(R Z2275 u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z895 u90 90),Z4036,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1704,Z2554,Z3432⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3670,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1883,Z2729⟩,⟨⟨(R Z549 u44 44),Z3873,(R Z549 u44 44),(R Z549 u44 44)⟩,(R u91 Z1354 91),(R u121 Z2107 121),Z2850⟩,⟨⟨(R u71 Z720 71),Z3968,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1533 u90 90) u96 96),Z2365,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z937,Z4085,Z937,Z937⟩,Z1744,Z2586,Z3488⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
