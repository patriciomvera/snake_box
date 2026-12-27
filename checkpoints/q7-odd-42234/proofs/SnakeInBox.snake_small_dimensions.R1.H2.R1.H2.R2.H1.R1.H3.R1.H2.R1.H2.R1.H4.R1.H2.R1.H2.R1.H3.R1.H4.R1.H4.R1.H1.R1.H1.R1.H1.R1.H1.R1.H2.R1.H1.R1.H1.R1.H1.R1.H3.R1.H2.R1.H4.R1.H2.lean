import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s2458208 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195157) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 106115691389105) (lf 6376104017)) (node (node (lf 1433745) (lf 12885426181) (lf 1433745) (lf 1433745)) (lf 1053944579064430763) (lf 1035941177349128326) (lf 127008828350631)) (node (node (lf 963853893275631750) (lf 14630469649) (lf 963853893275631750) (lf 963853893275631750)) (lf 417827) (lf 14966972619) (lf 13429788191944845393964)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 136354006221012) (lf 141303956299961))) (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (lf 96218610196643) (lf 5570601027) (lf 7181459523)) (node (node (lf 1450129) (lf 16643981317) (lf 1450129) (lf 1450129)) (lf 12684992683) (lf 12175328513094859710530) (lf 57731273269289)) (node (node (lf 119307817394325) (lf 116558433779736) (lf 119307817394325) (lf 119307817394325)) (lf 12684927125) (lf 6107619411) (lf 139104127590573)) (node (node (lf 12819095703) (lf 126459138850916) (lf 12819095703) (lf 12819095703)) (lf 68723839311901) (lf 122060556427418) (lf 8389492796))) (node (node (node (lf 1237127) (lf 3195211) (lf 1237127) (lf 1237127)) (lf 3837174991453258285064) (lf 55531042021443) (lf 486445941139456068)) (node (node (lf 801725406134829203) (lf 589831) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449468971) (lf 7315497035) (lf 1925227)) (node (node (lf 120409073885339) (lf 128654135607336) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 119311307415701) (lf 131407411994799)) (node (lf 725166411895472272) (lf 139101174472861) (lf 8389369933) (lf 770110))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 1400875) (lf 1630279) (lf 1062975421309026468)) (node (node (lf 14295474325) (lf 16912449543) (lf 14295474325) (lf 14295474325)) (lf 35737416622121) (lf 15906611405) (lf 131407411765419)) (node (node (lf 6241394717) (lf 119859653066816) (lf 6241394717) (lf 6241394717)) (lf 16711622809) (lf 135804653084887) (lf 1153052362061512880)) (node (lf 12013854883) (lf 516127) (lf 778331) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3227927) (lf 548883) (lf 548883)) (lf 15369314469) (lf 141300197728441) (lf 6308986960)) (node (node (lf 1695879) (lf 14227767301) (lf 1695879) (lf 1695879)) (lf 3288703019) (lf 40136939708425) (lf 9076870068535266394310)) (node (node (lf 18143619768341) (lf 15435874321) (lf 18143619768341) (lf 18143619768341)) (lf 1466531) (lf 16040845519) (lf 15906726061)) (node (node (lf 4228112411) (lf 138552693194836) (lf 4228112411) (lf 4228112411)) (lf 855787295844221098) (lf 136354006204568) (lf 141303956185305))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (lf 783718705347707014) (lf 5570650179) (lf 15369789635)) (node (node (lf 1812111379) (lf 139271) (lf 1812111379) (lf 1812111379)) (lf 15906250925) (lf 129206375243971) (lf 66527500509225)) (node (node (lf 7969822190145161576596) (lf 126454038577176) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103366039732372) (lf 6107586579) (lf 61030076833839)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 1810525) (lf 141304224653533))) (node (node (node (lf 79790579942186610048679940) (lf 3162451) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92919941079177) (lf 55531042086981) (lf 486445941139210276)) (node (node (lf 46731190542357) (lf 14362001415) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 6241755205) (lf 61030076801099)) (node (node (lf 120409073868947) (lf 12482838586) (lf 120409073868947) (lf 120409073868947)) (lf 3825541145) (lf 118761551593620) (lf 16040927441)) (node (lf 1335331) (lf 1564735) (lf 121510733455565) (lf 141304224751809))) (node (node (node (lf 1679493) (lf 1105925) (lf 1679493) (lf 1679493)) (lf 10994736874783114616866) (lf 56630151028807) (lf 61029808365607)) (node (node (lf 47830433718291) (lf 11274616849) (lf 47830433718291) (lf 47830433718291)) (lf 106114751783085) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 10805813403) (lf 136352327729216) (lf 10805813403) (lf 10805813403)) (lf 136901614182553) (lf 135804653068487) (lf 679987)) (node (lf 8338730055520019054755) (lf 105565935583390) (lf 778271) (lf 3195149)))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 1335429) (lf 1335429)) (lf 2751782947) (lf 9445602264933595545776) (lf 1859683)) (node (node (lf 927837191354318982) (lf 14630469637) (lf 927837191354318982) (lf 927837191354318982)) (lf 3288703013) (lf 360328107062231048) (lf 9076870068535266164902)) (node (node (lf 252219172996694036) (lf 16643981329) (lf 252219172996694036) (lf 252219172996694036)) (lf 12685090995) (lf 5436448841) (lf 139104127639757)) (node (node (lf 6375858207) (lf 128657222615126) (lf 6375858207) (lf 6375858207)) (lf 855786745484361882) (lf 423388948615282714) (lf 1153058410315186392))) (node (node (node (lf 1351813) (lf 3195197) (lf 1351813) (lf 1351813)) (lf 1384489) (lf 13624729795) (lf 15504007331)) (node (node (lf 5570224147) (lf 10200743943) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 129207314800843) (lf 16712016103)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 4228276247) (lf 46734814781461) (lf 7449927727)) (node (node (lf 35736342732825) (lf 138554169589866) (lf 35736342732825) (lf 35736342732825)) (lf 12685107357) (lf 6241869853) (lf 140754468831452))) (node (node (node (lf 237585) (lf 3195245) (lf 237585) (lf 237585)) (lf 128105521160357) (lf 125907840311491) (lf 125909316706469)) (node (node (lf 10268876947) (lf 15301640199) (lf 10268876947) (lf 10268876947)) (lf 11745452199) (lf 13758980293) (lf 486447590205374506)) (node (node (lf 981886983818403986) (lf 125356808634426) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023593) (lf 52232641470487) (lf 15906709681)) (node (lf 6644080675) (lf 532543) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 918828892453732484) (lf 1089553) (lf 918828892453732484) (lf 918828892453732484)) (lf 129204227498147) (lf 98530627489893313900199942) (lf 468430992672604198)) (node (node (lf 5838659603) (lf 12885426193) (lf 5838659603) (lf 5838659603)) (lf 12953460911) (lf 6375989319) (lf 68726792478821)) (node (node (lf 10805813397) (lf 14630469704) (lf 10805813397) (lf 10805813397)) (lf 279256166205636650) (lf 999917878962077846) (lf 1859763)) (node (lf 55528357437477) (lf 35738356260897) (lf 6376054863) (lf 3326221)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (lf 6912548903) (lf 9445602263833815416992) (lf 6778806307)) (node (node (lf 401425) (lf 15435874309) (lf 401425) (lf 401425)) (lf 7315234853) (lf 1663051) (lf 57731273498697)) (node (node (lf 101715094462613) (lf 92369177608216) (lf 101715094462613) (lf 101715094462613)) (lf 12685041813) (lf 5839167571) (lf 15906676909)) (node (node (lf 14966595743) (lf 126458467762266) (lf 14966595743) (lf 14966595743)) (lf 68723839311931) (lf 122610379350219) (lf 1153058409375531192))) (node (node (node (lf 188423) (lf 3342661) (lf 188423) (lf 188423)) (lf 26940786663433) (lf 1613893) (lf 1876069)) (node (node (lf 12013707411) (lf 12482723847) (lf 12013707411) (lf 12013707411)) (lf 4228259887) (lf 1053962173398221003) (lf 15638241449)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 34088618967062) (lf 414377900465750036) (lf 16040943791)) (node (lf 87045020344130017658339344) (lf 12953559213) (lf 68725718605853) (lf 1153060608667254972))) (node (node (node (lf 368645) (lf 3211631) (lf 368645) (lf 368645)) (lf 8560081976655523119240) (lf 1026932878448541828) (lf 130307497435301)) (node (node (lf 14295408787) (lf 15704342535) (lf 14295408787) (lf 14295408787)) (lf 16040452263) (lf 14832771277) (lf 130307900334283)) (node (node (lf 4093878299) (lf 138550948364346) (lf 4093878299) (lf 4093878299)) (lf 12953526425) (lf 51682885648406) (lf 1153052362330144976)) (node (lf 11476967587) (lf 516155) (lf 1135028616763637916) (lf 3227907))) (node (node (node (lf 647175) (lf 11274616837) (lf 647175) (lf 647175)) (lf 129205167055019) (lf 127007486173379) (lf 135805726957799)) (node (node (lf 118207768879251) (lf 14227767313) (lf 118207768879251) (lf 118207768879251)) (lf 12953460905) (lf 14027448519) (lf 68726792478765)) (node (node (lf 14832345237) (lf 16643981384) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 136903762043093) (lf 16577781975)) (node (lf 95119098552483) (lf 292768064398032928) (lf 122610177982670) (lf 3260687))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 286725) (lf 286725)) (lf 15369281699) (lf 141300197744825) (lf 6376103969)) (node (node (lf 1695889) (lf 12885991488) (lf 1695889) (lf 1695889)) (lf 1053944578930204834) (lf 1035945575395639430) (lf 135805726941351)) (node (node (lf 963857191877664902) (lf 14630920282) (lf 963857191877664902) (lf 963857191877664902)) (lf 417811) (lf 16040714443) (lf 15906726117)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 119311374647448) (lf 136905775456473))) (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 6644342851) (lf 7181459491)) (node (node (lf 1712273) (lf 16644087928) (lf 1712273) (lf 1712273)) (lf 15906218155) (lf 120410416455883) (lf 66527500738633)) (node (node (lf 119309428007061) (lf 117657945423896) (lf 119309428007061) (lf 119309428007061)) (lf 103366442500260) (lf 5839151171) (lf 9298226494919463764140)) (node (node (lf 14966579351) (lf 128658162139236) (lf 14966579351) (lf 14966579351)) (lf 11658630518499585654812) (lf 999920078253801626) (lf 8389361724))) (node (node (node (lf 1368199) (lf 3342667) (lf 1368199) (lf 1368199)) (lf 3837174995301750325256) (lf 46734412161093) (lf 486445941139456036)) (node (node (lf 1220629) (lf 1105992) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 5436448837) (lf 61030211084363)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 4362543145) (lf 121510330671253) (lf 1076488969238724782)) (node (lf 864779649745649808) (lf 16980091053) (lf 8389369885) (lf 7382745150))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (lf 58827831877675) (lf 47833655337027) (lf 1062977070777794724)) (node (node (lf 7822122132367603810436) (lf 16912539772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 35737416605737) (lf 8707854109071898132676) (lf 129207851638955)) (node (node (lf 4093878293) (lf 125357211287616) (lf 4093878293) (lf 4093878293)) (lf 106115288604825) (lf 122610110881943) (lf 1153051262549885104)) (node (lf 15235080355) (lf 106115691405487) (lf 778327) (lf 3350935)))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (lf 15369347237) (lf 141300197728417) (lf 6308986912)) (node (node (lf 1433759) (lf 14228168788) (lf 1433759) (lf 1433759)) (lf 3020251173) (lf 44535120453641) (lf 9076870068535266394278)) (node (node (lf 18143619768329) (lf 15436226662) (lf 18143619768329) (lf 18143619768329)) (lf 1466515) (lf 8781650092566125297862) (lf 139104127639781)) (node (node (lf 6375596059) (lf 119861129461846) (lf 6375596059) (lf 6375596059)) (lf 855787295844221082) (lf 1794139) (lf 141303956185273))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (lf 1035920284480454790) (lf 13356277955) (lf 15369789603)) (node (node (lf 3422724115) (lf 1187847) (lf 3422724115) (lf 3422724115)) (lf 12684992677) (lf 129207314784459) (lf 15638257893)) (node (node (lf 7969822186296669536392) (lf 128653061865496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103366442385556) (lf 102157552558725185994768402) (lf 7449960527)) (node (node (lf 35736342749209) (lf 136354877866086) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187741) (lf 6241869909) (lf 141304224653501))) (node (node (node (lf 79791760533807327459983364) (lf 3277139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447402149) (lf 97926681079912863791333380) (lf 128108474425541)) (node (node (lf 10182728842672787832836) (lf 14362402902) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 11879702695) (lf 7315497029) (lf 61030076801067)) (node (node (lf 837756402579759250) (lf 116560715481146) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639529) (lf 120960574849172) (lf 16040927409)) (node (lf 2617548835) (lf 4362592315) (lf 139103053766869) (lf 17249050817))) (node (node (node (lf 1417373) (lf 1089543) (lf 1417373) (lf 1417373)) (lf 102816082665643) (lf 56630687899719) (lf 61029808136231)) (node (node (lf 2080579607) (lf 11275477032) (lf 2080579607) (lf 2080579607)) (lf 11879702701) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 10537361557) (lf 138551351017536) (lf 10537361557) (lf 10537361557)) (lf 1116998273120665752) (lf 122609976533143) (lf 6577340466)) (node (lf 1351717) (lf 105565935485086) (lf 6376087639) (lf 3244301)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (lf 56627600613411) (lf 9445602264933595545760) (lf 6913040483)) (node (node (lf 1187857) (lf 14630821978) (lf 1187857) (lf 1187857)) (lf 4094042157) (lf 468414498119122952) (lf 9076870067985174806694)) (node (node (lf 252215324504653832) (lf 16644186232) (lf 252215324504653832) (lf 252215324504653832)) (lf 12416606373) (lf 12396576851988690042896) (lf 139104127639725)) (node (node (lf 10805829787) (lf 136353804124246) (lf 10805829787) (lf 10805829787)) (lf 1548349) (lf 423388948615217178) (lf 1153058410315186360))) (node (node (node (lf 1613957) (lf 3277117) (lf 1613957) (lf 1613957)) (lf 26940786663461) (lf 15235342531) (lf 15772442819)) (node (node (lf 5570256915) (lf 10201653272) (lf 5570256915) (lf 5570256915)) (lf 1433647) (lf 129207314768067) (lf 15638257833)) (node (node (lf 10404224882845128286226) (lf 105564391079976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422871575) (lf 50583239802948) (lf 13503516619794991923246)) (node (node (lf 2214830105) (lf 138555109113976) (lf 2214830105) (lf 2214830105)) (lf 16980091067) (lf 51133398294605) (lf 140754468831420))) (node (node (node (lf 368657) (lf 3309933) (lf 368657) (lf 368657)) (lf 128105521225897) (lf 125908377182403) (lf 130307766132933)) (node (node (lf 117108257235091) (lf 15301927012) (lf 117108257235091) (lf 117108257235091)) (lf 12819226795) (lf 14832738507) (lf 495454789460115498)) (node (node (lf 1286173) (lf 126456320278586) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 47834326425623) (lf 17248919729)) (node (lf 2886000675) (lf 4362592303) (lf 139103053717709) (lf 3187075))) (node (node (node (lf 253969) (lf 1187973) (lf 253969) (lf 253969)) (lf 129205167038635) (lf 98531217785703672605851654) (lf 495453140528185382)) (node (node (lf 5838725143) (lf 12886089792) (lf 5838725143) (lf 5838725143)) (lf 106114751766697) (lf 7449731143) (lf 59930565189709)) (node (node (lf 12684894365) (lf 15301640264) (lf 12684894365) (lf 12684894365)) (lf 279256166205636634) (lf 1108007568621101206) (lf 16510632114)) (node (lf 10773096719422698307588) (lf 35738221944865) (lf 6376054815) (lf 3162383)))) (node (node (node (node (lf 1335443) (lf 3211559) (lf 1335443) (lf 1335443)) (lf 6912532515) (lf 1597507) (lf 7181492323)) (node (node (lf 663569) (lf 15436128358) (lf 663569) (lf 663569)) (lf 7315365933) (lf 58829979623499) (lf 57731273498665)) (node (node (lf 119307280507029) (lf 102264782405656) (lf 119307280507029) (lf 119307280507029)) (lf 12013838485) (lf 6107603027) (lf 16980484301)) (node (node (lf 10671579287) (lf 128657491050586) (lf 10671579287) (lf 10671579287)) (lf 68723570860077) (lf 122610379350171) (lf 2072701))) (node (node (node (lf 319495) (lf 3227975) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 46734143692867) (lf 59930162520133)) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1679437) (lf 136904835899561)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 30789681332246) (lf 50583239688212) (lf 16040911055)) (node (lf 106113677910173) (lf 12953559197) (lf 6241820749) (lf 7449862207))) (node (node (node (lf 630813) (lf 3285391) (lf 630813) (lf 630813)) (lf 8560118005452542083208) (lf 1026937276495052932) (lf 1062977070778040516)) (node (node (lf 10537345173) (lf 15704580202) (lf 10537345173) (lf 10537345173)) (lf 16040583343) (lf 15906513101) (lf 130307900137643)) (node (node (lf 6241361947) (lf 12885491776) (lf 6241361947) (lf 6241361947)) (lf 16711688377) (lf 47834259308566) (lf 1153052362330144944)) (node (lf 12013838499) (lf 4228341807) (lf 1135028616360984732) (lf 3252619))) (node (node (node (lf 647199) (lf 11275378728) (lf 647199) (lf 647199)) (lf 129205167022243) (lf 127008023044291) (lf 128108608413863)) (node (node (lf 118208171548823) (lf 14228267092) (lf 118208171548823) (lf 118208171548823)) (lf 7084346957107568115856) (lf 14966989007) (lf 68726792429645)) (node (node (lf 14832607389) (lf 16912449608) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 119311441764505) (lf 136356019618006)) (node (lf 11342749859) (lf 292766964886405152) (lf 122610177982622) (lf 3293455))))) (node (node (node (node (node (lf 548869) (lf 3277077) (lf 548869) (lf 548869)) (lf 11611218085) (lf 141300197744817) (lf 6376005665)) (node (node (lf 1302663) (lf 589829) (lf 1302663) (lf 1302663)) (lf 1053944579064422562) (lf 1035945575865442438) (lf 131407143297191)) (node (node (lf 963857191810515078) (lf 15301640209) (lf 963857191810515078) (lf 963857191810515078)) (lf 3959840787) (lf 14966972615) (lf 16980484331)) (node (node (lf 6375612447) (lf 128657088397396) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 1117012018962530456) (lf 136905775456441))) (node (node (node (lf 73733) (lf 3326251) (lf 73733) (lf 73733)) (lf 127005338443943) (lf 5033746499) (lf 15504023779)) (node (node (lf 1204243) (lf 16912449541) (lf 1204243) (lf 1204243)) (lf 11879686309) (lf 129206509478091) (lf 66527500738601)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103366442500244) (lf 5839151123) (lf 1957999)) (node (node (lf 14966841503) (lf 136354743648356) (lf 14966841503) (lf 14966841503)) (lf 11658900734477227884572) (lf 120960977551514) (lf 68726725247036))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (lf 3837174995301750308872) (lf 55530505183301) (lf 468429893160960036)) (node (node (lf 46730922074131) (lf 14227767303) (lf 46730922074131) (lf 46730922074131)) (lf 7449468967) (lf 6241787981) (lf 61030211084331)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 4362543129) (lf 120960776315076) (lf 17248936173)) (node (lf 864779649745617040) (lf 16980091037) (lf 68725718556749) (lf 7382745150))) (node (node (node (lf 1286277) (lf 3219847) (lf 1286277) (lf 1286277)) (lf 58827831861283) (lf 56629748359235) (lf 1892455)) (node (node (lf 1237015) (lf 10200743953) (lf 1237015) (lf 1237015)) (lf 11215841098488869093392) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 6241361941) (lf 126456722931776) (lf 6241361941) (lf 6241361941)) (lf 136902151184553) (lf 135804250415303) (lf 811091)) (node (lf 12013887651) (lf 106115691405471) (lf 6376054815) (lf 3178761)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195163) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 141300197695665) (lf 6308888608)) (node (node (lf 1695903) (lf 14362001413) (lf 1695903) (lf 1695903)) (lf 4094009387) (lf 44535120437257) (lf 8781695141208057757862)) (node (node (lf 31338296188951) (lf 15704342545) (lf 31338296188951) (lf 31338296188951)) (lf 12550824099) (lf 1712209) (lf 130307900350669)) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 52233044189259) (lf 141303956054201))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (lf 1035923583082487942) (lf 13624713411) (lf 15772475619)) (node (node (lf 5570207763) (lf 1105937) (lf 5570207763) (lf 5570207763)) (lf 15906218149) (lf 120410416439491) (lf 136904835916005)) (node (node (lf 7969822190145161576584) (lf 136349643374616) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228325399) (lf 1744981) (lf 7449960495)) (node (node (lf 2214846489) (lf 138553901154406) (lf 2214846489) (lf 2214846489)) (lf 139101174472891) (lf 6241869901) (lf 141304224522429))) (node (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (lf 101716705222821) (lf 97926681115943859833552900) (lf 128108474425509)) (node (node (lf 10182981046450943836164) (lf 14630469639) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819243183) (lf 7315628109) (lf 495455339820105802)) (node (node (lf 981871590655615122) (lf 117660227125306) (lf 981871590655615122) (lf 981871590655615122)) (lf 8120639513) (lf 1761367) (lf 17248936113)) (node (lf 2885984291) (lf 35738356244527) (lf 121510733455517) (lf 17249018049))) (node (node (node (lf 1679517) (lf 139269) (lf 1679517) (lf 1679517)) (lf 129204361732267) (lf 56630687883331) (lf 495453140528414790)) (node (node (lf 47830836387863) (lf 12482723857) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783081) (lf 6375989323) (lf 1071985919098699946)) (node (node (lf 12684861595) (lf 14227767368) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 135804116066455) (lf 2023651)) (node (lf 24741763391523) (lf 105015844126878) (lf 6376087631) (lf 3260685)))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1204359) (lf 1204359)) (lf 3154452519) (lf 9445602264933595480224) (lf 7181475939)) (node (node (lf 139273) (lf 15301640197) (lf 139273) (lf 139273)) (lf 7315267629) (lf 468418346611163144) (lf 1908841)) (node (node (lf 252219172996694024) (lf 16912449553) (lf 252219172996694024) (lf 252219172996694024)) (lf 12416606357) (lf 14027448525) (lf 16980484325)) (node (node (lf 10805829783) (lf 138552827412566) (lf 10805829783) (lf 10805829783)) (lf 35738222026797) (lf 414381199000682522) (lf 1153058410315055288))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (lf 31338833174565) (lf 15235375299) (lf 15772442787)) (node (node (lf 10134659219) (lf 11274616839) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 981897982156300482) (lf 136904835915945)) (node (node (lf 10404368998033204142098) (lf 11274879016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228177943) (lf 50583239802900) (lf 16040943847)) (node (lf 4362346525) (lf 139100906021037) (lf 68725718605909) (lf 140754468700348))) (node (node (node (lf 630801) (lf 3342701) (lf 630801) (lf 630801)) (lf 6789194545579406164104) (lf 125908377247941) (lf 130307766132901)) (node (node (lf 10537312403) (lf 15435874311) (lf 10537312403) (lf 10537312403)) (lf 16040452267) (lf 15906480331) (lf 131407546245323)) (node (node (lf 2214830107) (lf 128655343566906) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 52232641372183) (lf 17248886993)) (node (lf 3615787041520735256611) (lf 4362592287) (lf 139103053717661) (lf 3195139))) (node (node (node (lf 385041) (lf 10200743941) (lf 385041) (lf 385041)) (lf 102816082649251) (lf 98531217821735768159698950) (lf 495452590436827174)) (node (node (lf 84023517438318590189256710) (lf 589841) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879686313) (lf 7449862223) (lf 59930565189677)) (node (node (lf 14832378013) (lf 15435874376) (lf 14832378013) (lf 14832378013)) (lf 279256166205571098) (lf 1108004270018969750) (lf 16712130791)) (node (lf 10773348923200854310916) (lf 292768064666533936) (lf 122610245099727) (lf 3211535)))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (lf 6912598055) (lf 4765294659) (lf 6913024067)) (node (node (lf 1187977) (lf 15704342533) (lf 1187977) (lf 1187977)) (lf 11879686315) (lf 58829979607107) (lf 66527500755017)) (node (node (lf 119309428007063) (lf 105563317338136) (lf 119309428007063) (lf 119309428007063)) (lf 12685090965) (lf 5704933443) (lf 16980484269)) (node (node (lf 12819095707) (lf 136354072559706) (lf 12819095707) (lf 12819095707)) (lf 68723570860061) (lf 121510733373595) (lf 68726792364093))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (lf 2066251531580122365960) (lf 55530236715075) (lf 59930430971973)) (node (node (lf 12013723795) (lf 12885426183) (lf 12013723795) (lf 12013723795)) (lf 3154468903) (lf 5167996997) (lf 16712016041)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 34088618868758) (lf 121510599237829) (lf 16040911023)) (node (lf 106113677910169) (lf 16980123837) (lf 8389369941) (lf 901214))) (node (node (node (lf 9887797121271134814212) (lf 3309935) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118009301034123400) (lf 8412670172895966150788) (lf 1062977070778040484)) (node (node (lf 117108525703317) (lf 16643981319) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 14832738501) (lf 131407411962059)) (node (node (lf 2214830101) (lf 116561118134336) (lf 2214830101) (lf 2214830101)) (lf 12416524441) (lf 51682885550102) (lf 1071986469257216176)) (node (lf 15235063971) (lf 4228341791) (lf 1826911) (lf 3260675))) (node (node (node (lf 9961593105864873607174) (lf 12482723845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 837765199746654370) (lf 127008023109831) (lf 131407143526599)) (node (node (lf 118208171532435) (lf 14362001425) (lf 118208171532435) (lf 118208171532435)) (lf 1466419) (lf 16040730831) (lf 68726792429613)) (node (node (lf 8117414157133615939732) (lf 117661971955796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 136903762043033) (lf 2039929)) (node (lf 125905424130211) (lf 106115691421881) (lf 122610177917086) (lf 3326223))))) (node (node (node (node (node (lf 286739) (lf 3162391) (lf 286739) (lf 286739)) (lf 125905692598437) (lf 106115557171377) (lf 6241787937)) (node (node (lf 1433735) (lf 1089608) (lf 1433735) (lf 1433735)) (lf 1417261) (lf 44535120453701) (lf 135805189808295)) (node (node (lf 1253401) (lf 15302008932) (lf 1253401) (lf 1253401)) (lf 1532083) (lf 16040714439) (lf 15906726093)) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 136354006220952) (lf 136905775325369))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (lf 127005338427555) (lf 5570617411) (lf 15772459235)) (node (node (lf 1543675923) (lf 16912523388) (lf 1543675923) (lf 1543675923)) (lf 12685025453) (lf 120410282221763) (lf 57731139051561)) (node (node (lf 7969714099905612644488) (lf 125354526933016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101167016476820) (lf 6107586627) (lf 7449960551)) (node (node (lf 8191210140627843104918) (lf 138553766936676) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12953559227) (lf 122060489179290) (lf 68726725247036))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (lf 97318121824421) (lf 55531042054213) (lf 486444291670442020)) (node (node (lf 46731190509587) (lf 14228185172) (lf 46731190509587) (lf 46731190509587)) (lf 7449600047) (lf 7315529805) (lf 59930565173323)) (node (node (lf 120409073901723) (lf 105565599039546) (lf 120409073901723) (lf 120409073901723)) (lf 8120705081) (lf 120960776315028) (lf 17248936169)) (node (lf 864779649611399312) (lf 9298023808194401632412) (lf 68725718556701) (lf 17249050873))) (node (node (node (lf 1417349) (lf 57349) (lf 1417349) (lf 1417349)) (lf 10994520702001000833058) (lf 47834058006599) (lf 61029942616103)) (node (node (lf 1677910035) (lf 10201735192) (lf 1677910035) (lf 1677910035)) (lf 11215908654132681342992) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 6241624093) (lf 128655746220096) (lf 6241624093) (lf 6241624093)) (lf 136902151184537) (lf 119311441649815) (lf 811059)) (node (lf 15235113123) (lf 105565935583406) (lf 778319) (lf 3178765)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 7121298999747529801888) (lf 6174670880)) (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 7315234859) (lf 468418346611163204) (lf 9076843046387410583718)) (node (node (lf 18143619751945) (lf 15704662122) (lf 18143619751945) (lf 18143619751945)) (lf 12550824083) (lf 5436465225) (lf 130307900350637)) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 423388948615282762) (lf 136904835801273))) (node (node (node (lf 1220741) (lf 3178813) (lf 1220741) (lf 1220741)) (lf 1035923583015338118) (lf 15235326147) (lf 15504007363)) (node (node (lf 1812127763) (lf 1187975) (lf 1812127763) (lf 1812127763)) (lf 15906349229) (lf 129206509461699) (lf 128108608659625)) (node (node (lf 7969822190145161560200) (lf 138548666662936) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228276263) (lf 51132995625029) (lf 7449927759)) (node (node (lf 4362346527) (lf 136355146301546) (lf 4362346527) (lf 4362346527)) (lf 12685107373) (lf 8389369947) (lf 139104127525053))) (node (node (node (lf 756683911430455428) (lf 3178861) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104984289445) (lf 117111747289283) (lf 130307497681093)) (node (node (lf 86321931657363) (lf 14630838362) (lf 86321931657363) (lf 86321931657363)) (lf 16040468655) (lf 14027432139) (lf 495455339820105770)) (node (node (lf 981886983952629915) (lf 119859250413626) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953443865) (lf 52232641470535) (lf 17248919785)) (node (lf 3422855203) (lf 4362592315) (lf 139103053766861) (lf 141304157634752))) (node (node (node (lf 1679533) (lf 1187845) (lf 1679533) (lf 1679533)) (lf 102815948431523) (lf 56630687948871) (lf 495453140528414758)) (node (node (lf 5838675991) (lf 12483436602) (lf 5838675991) (lf 5838675991)) (lf 11879702697) (lf 7449731147) (lf 1941613)) (node (node (lf 14832345243) (lf 14362001480) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 1108007568621101254) (lf 2023603)) (node (lf 55528088969251) (lf 1581121) (lf 6376087583) (lf 3293453)))) (node (node (node (node (lf 1335431) (lf 3227941) (lf 1335431) (lf 1335431)) (lf 56628003282983) (lf 9445602264933327044768) (lf 6778806339)) (node (node (lf 270353) (lf 15301910628) (lf 270353) (lf 270353)) (lf 4094009381) (lf 468418346611146760) (lf 66527500755045)) (node (node (lf 252219172996677640) (lf 16912621692) (lf 252219172996677640) (lf 252219172996677640)) (lf 12685041829) (lf 114912791199888) (lf 15906676941)) (node (node (lf 12819112095) (lf 125358956118106) (lf 12819112095) (lf 12819112095)) (lf 35738222026781) (lf 423388398255423514) (lf 1121531562716496056))) (node (node (node (lf 73735) (lf 3178821) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 1017924579749298371) (lf 8634112179769926238370)) (node (node (lf 10403094675) (lf 11275395112) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1053955576194228418) (lf 16712016101)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 34088618967078) (lf 46734747664404) (lf 16040943823)) (node (lf 4362346521) (lf 139100906021021) (lf 68725718605901) (lf 139104060407996))) (node (node (node (lf 237573) (lf 3162479) (lf 237573) (lf 237573)) (lf 8560118009301034123428) (lf 954875284410613892) (lf 128108474179749)) (node (node (lf 117108525670547) (lf 15436144742) (lf 117108525670547) (lf 117108525670547)) (lf 12819226791) (lf 14027432133) (lf 131407546245291)) (node (node (lf 1946378261) (lf 136351925076026) (lf 1946378261) (lf 1946378261)) (lf 12953526441) (lf 51682885648454) (lf 17248886961)) (node (lf 11208532131) (lf 4228341791) (lf 995415378645057692) (lf 3219847))) (node (node (node (lf 647185) (lf 10201636888) (lf 647185) (lf 647185)) (lf 129204361715875) (lf 118211393151171) (lf 128108608643271)) (node (node (lf 87421443301523) (lf 1187912) (lf 87421443301523) (lf 87421443301523)) (lf 12953460909) (lf 14027448523) (lf 68726792478797)) (node (node (lf 12684861589) (lf 15704342600) (lf 12684861589) (lf 12684861589)) (lf 279255615845777434) (lf 1108007568553853078) (lf 16712130775)) (node (lf 10773348923201055662084) (lf 292768064666533920) (lf 122610245099679) (lf 3244303)))) (node (node (node (node (lf 1597603) (lf 3309863) (lf 1597603) (lf 1597603)) (lf 88859811084653856798556166) (lf 5033730115) (lf 6913024035)) (node (node (lf 1319057) (lf 15704563818) (lf 1319057) (lf 1319057)) (lf 11611234469) (lf 12175256455500821782594) (lf 66527500754985)) (node (node (lf 88520954912905) (lf 10201137176) (lf 88520954912905) (lf 88520954912905)) (lf 12416491669) (lf 5704933395) (lf 139104127590605)) (node (node (lf 14966579355) (lf 138553095848026) (lf 14966579355) (lf 14966579355)) (lf 68723839311917) (lf 122060556427466) (lf 8389492828))) (node (node (node (lf 1122439) (lf 3162443) (lf 1122439) (lf 1122439)) (lf 3837174995301750325284) (lf 46734412128323) (lf 59930162274341)) (node (node (lf 12013756563) (lf 12886007872) (lf 12013756563) (lf 12013756563)) (lf 4228243499) (lf 6241755211) (lf 1117020816129425576)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 34088216215574) (lf 121510599237781) (lf 131407411994831)) (node (lf 106113677893785) (lf 139101174472877) (lf 6241820701) (lf 901182))) (node (node (node (lf 1286289) (lf 3342703) (lf 1286289) (lf 1286289)) (lf 8560118009301034107016) (lf 1026937276964839556) (lf 1044961022799544484)) (node (node (lf 14295441557) (lf 16644104312) (lf 14295441557) (lf 14295441557)) (lf 1450033) (lf 15906480325) (lf 131407411962027)) (node (node (lf 4093911069) (lf 117660629778496) (lf 4093911069) (lf 4093911069)) (lf 16711622825) (lf 122610110881991) (lf 1153052362329948336)) (node (lf 11476983971) (lf 516143) (lf 6376087639) (lf 3293443))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 963883583311200390) (lf 131407143526567)) (node (node (lf 711652314142883974) (lf 14362484822) (lf 711652314142883974) (lf 711652314142883974)) (lf 483379) (lf 13893198023) (lf 13429720636300764741676)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 136903762026649) (lf 141303956300009)) (node (lf 11611185315) (lf 141300197744829) (lf 122609909481630) (lf 3178773))))))
set_option maxRecDepth 524288 in
private def p2458208 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc32d4ab1841e1a4a557c3d914c52ab644e86f111292aae2bb86810ee52aa615d83f8954f0aac0384aa58e4a2a8e1e887be95430d843ca4a9f86c21e4a54dc889151f295c4464a79879e298a53bc3d114c5292e34a86b10d6e00160028898800303bc0004a4784121ae432e483190ca20c23ebc3c507861f5a51fc46b0cd92856313877289d703640a480c0847b082435c86270e061972001c4e909d5000652388a100022a3c440834d111a21bc0138025004628543b787791132000c43c811706ae06a411e88a5077a1ecc3da8419064a1384179817900e108f60d48a4711420d340018879110208f43e086670726180c3d14a1580022852333c3570ccd28560128027148e22841a6888d01ca2a3c4408117035208f453c87c0847b00a401283c9066a0f6443e83a7082a104c16f835704791f5e38d80708003223454d888100021f2c45240598056009c5254057860e0e9c1914003843228fa000c025004e291c450834d022e22040758001142a1dbc3bc889900060cd41ec8a3f10fa21e41d38357064629dc1048005945e2252001c05900ae000c3df87c1000a1cc439387f30fea1f4c3eb882f104209a430187a307460bfc1bb4a15910200940138a4711420d3408b81a901ca29e43e083c9066a0f6443e83a7142a2a761ab82f9081d29e601580250bba18142bb846114f12a6e52388a1151f0d3454747fd80fa1f8c3fe4a4781de291a54cc7710dcd2a460a485a6948f22345488a4706821ddc3c986bd069221e2523c345148d2a464468a91153215e44448a8f110200ac013853b0b5216f454488a495332a444468a8f11021ddc5354a978bba2a561e887c0952710ac2404a91948e2a3e0138025036e045a546c14907212a2e38b807095130ef43da4a878e061d72542c72f0f790006077800095071c6c5384a818c2619b253fc46b14fb184c3384a7b8e621efa53cc491110929de34e888494eb0b5c0484a6d8d621e42000c88d14da00044404a6f8bce1834275c4eb0f7929ae1ad8794800329bc0008a6b06820d241a6887911421ddc539c6bd0f2529c638e807094df0004535834d0f9a2282502c777140919d6393867494db0d140008a6b804e009408b4a69834a0faa533c7c109ea1efa406c865101929961e48a638bc61f02530c3c90f8100060778000847b08f443c4a5f87660e2a52ec3210cc1296e2f587c094af00ac0138a5694b311540384a578a3214da52ac3990f45294e2fa84b10b4d29462278544949f1c840384a4d8d6a0d943c94a4b8b7a14ea522c72f021b179c3de400180020f440864a2b8bba1ef250bc5d30f61043644083c902620f644e3887c8003223451588a10002043450b4a3d8af21e5a3edc02b004e1f6a50bc777148a21e40db888106b628f434a8a1694930d6c3c94a478f9a2202522c1b7110228b61b286bd145928ae000810d1455290e2f087c0948317742b94a3f8d3e28f2515ca2b142b21e450a8a3d805200941204a3b8bee15da002c86d10ce1f043df84f5000928ae19b82fd0ece0bfc43e81b711020d5c1d383230412225451d8a2a946f17743e0466785f21062000c0ef00010016398807c80030004446800510f20cd433388a10d2a083c51b4a1d86ca28c2333ca1d0ef2199c44c4a1d841e199c44c8a3d0d2a287251ec89514771a8c4424a39877e01c2000c005030e0cd40004a37820e21bc4348023036e22041b2804d14630be412e4a2d8eee285a4dfc35f0f2d00064468879146200043b68779113228bc44a87bf0e4e2274381821d84121972000c8791462083c4368867145a226410e88850002283c4df400180ae0004406813300560094249866b138928d630d8a338e4e19b2518c6b3113228bc35c8894945f184c5154a2d80560094442849308c21a3c3088625112a28ae01580290c8928a63b88322944f16bc3d14a1f88d219b2002c0ef00092076430881c800b0014446820f142a22843bb8695066a086450f8898800b03bc0024a258aae13cc3de44758d5a1e42002c187042a08644428a0f10da00ac012800510ce11d2511c70b0f65199e33387be944311bc2ab84f50cd9287e44286a7112a2876312868b14371c943df4a1986b6285e3e68792942b1aa4442483b90c220ea509c61b0ed51f6e28d853688eb01f43fb87db107611d42494a0f805600945074a11877a1062507c49309ce125a506c4dd00e1282e22386449413184c3214a0788aa150419483bb077201c24f6c4d313d928162bc85729407197c32e84df0e3201c2500c65f0cba137c22b49ff84f61bb24fec2230d6a1a3a4fdc73b012127e639a86ec93ef1dd43b949f58c2a1bc436649f38c6200824f8c1410292051c4f8802104de09d403884a3012127c60a08147094e12b4038826b012127be259827b004127b626a87b093d7086c10e89e9938200324f3c0c30a6927961c581a50b41278e0a485a093c303bc19c49df84320cda4eec5cf00e1276e186830f0041276637386ed055e135403849d78fea275602e87d70fd1274e11282dc93a31f4400649cf8c6612cc37549cd8dda272e319863500412726006805d0e271f4443187e68e231c4c3888070938f0c1c1d3838a938b0f643df49c3895a10da4e0c07d0faa21943fa49bf8fae26f63fa807c937710bc21686e49373037c2a449b78412197a4dac02f016e05ac0a5807f00e1) (ReplayFast.packedGroup 6 0x2c84191832b05fa030c077833b046e044a590c39303d60afc47580b30a9a161458d88e70fc6244c57b83bd076623cc477835116512c6e04f809d00fe22bc06f8327024a0c2c082480b8a4a202a57bcb15121d161605981eb121e23ec2c287e11635161648781eb0fc6244c059861511f614643d58af7122e153425c858495ef23ec30a8b2290170c143b544b982462bdc19440b3857e23ac3f1891303de07c4487861510de024c47f8b21068212e42bd8359165a23ec47986ef0de21bcc31f8917165e16a42d585bf00ba1f9c3db87d307260ecc40588ef05fe0f2c54a85e901652cbe455886f012614ec29980ad0a3a00343e887d30fce01740da8163161b0f441fb44b991fe2c843f18913057e23ac0f781f103d6243c30a84b911f62c3448b8b238de22cba58ec5bd0f3d2c363f182bf11d607ac0f881ef11fe2c8425c88fb11ce23ac48986a5121e23dc2238b1d0b522c341de836a961b1ed43e5836a8973239c47f88eb12260dac35288f7008e243c30a8b330972150429f8b0d122e2c8c32086ef0f961ee2591c445087a2c8a586c6150de21e7c32084c9087a2c3225cc6a5121e185419484b9122e1bc43cf8641166b16a4598c4390a9512e6352890f0c2a12e421c853d0c821bbc3db44b98106018c2a58b310b9612e2599c393077a2c52598c8af10e61dc4184830b004210dc230847b121608643384b23868222ac43780930a96030c08b8b2303662722591c34101ce044a586c341115621bc0498b0c96430afc47587e312261a940f781f1121e1854455886f01262c8448b86f10c8210e459688e706aa2c8c47b8047088a10f4586cb0d0f3e01742d487e70a961f4c06187d10226039c0064b2f95de23da596c57b164723dc57788fa96430afc47587e312261a940f781f103d6243c455886f01262c84473857b11ee23ec2238b251646030c29d85370b7e2cae28e851f13912c8e04f809d024a0cac19380e5077a0ecc17e88f311de0d2c1e5833896430afc47587e3122607ac487835516422c8c1c983bd076623cc4778b29836e2aea591c90f010222bc191832b0ede1dc4184853f0f6a08a43db87450e9e1f2c34588f315fa242a590c1070d4a07bc0f881eb11f62c841c983bd11e62c9459188af10e6030c588832708362c9e184830b00412c9630a86f308921902591c355036e0fec11d81169643017c439832306560c2c0714b1d8c2a190429d85330de62c823f1c2bf11d6243c30a87e311ee1a9c58e4b218a3a2c4258fc6b10f8e1e4a58ec641161f1bbc3788b0e9637185428c87ab0a6e030c1934b198d4e23da58bc0a301421bbc3b14b15922e2c4e37887a08fc71f8c47b4b11915621bc04980c5019227223f1caab11fe18fc21c82bf11d607bc0f881eb088e111421e88fb0afe239c02387e306820d6c47980ef036e04523f1c8ff0c72020c03f806300c2017c3f185211622240c39185cb0f8e1ed42a583b301b2052c2ff85a08fc718e4487861500c601843f187ab0e462bdc1914b11915621bc0498525001a1f443e987e700ba2c34587cb0b122d2c362e1879e8fc71eac19183930fc62c2e05180a1010602043e3876316131d7c358874295ef0ecc47782ff0ed51eae17e876a857f07ac050809d15ee242c15f89130d6a097c3c683650f5623ca555c57911ee111c47d47ab814602845528760857f2bdc48581eb014202740408061057e1acc12c820f044609fc12f890f0c721acc1a080a30142020403f806300c22aac47983eb07a20cdc3df82fd05fe1c94477875d0ec21c8c3d5838895571acc30a8aab0c822c1e35188f69557028c05086ef0de21d8c3e589168fab21943ea49d787a223ca412c9d700f91f8e3d08916857f07ac57b890b01420274359825904be0d0415f47e1888e23da15fc90f041e18fc30a80a301421f8415f87250ec21f2c47983d1152a29dc19b833d0bba23fc17e80e50ef22aaa15fc6cf0d9a1ef43df89c50516073415f8267083e12f42f385e1104a127c3f188428fc3243c31f86150c7221bc05180a10126018c03089170e461e7c3d085c30eba132414b872500ba1b3c3df89c50fde073415f82670fc2208a582c7230eb92bae57586d096070a5c14883fa96031ffc0664af783d62bec57b4aff8da61b3c260849e95ef243c57b835711e62bf63938aa295ef1854050809d15ed2bee34c88f695f31c9c4874af784aa083c57ac7270cdd2bce3f3805c95e30f243df4aed8bba17845764aef8d462b9a576c59f12052bae160826693a31f4c4e84ae988d6155a573c4470c812b963df87c109ea17a4571c07d0e661fec426885c81670dcc3b580b302691c4e389800c907f218c41f445d885a134422e4a178f962b841e0871b142d2b863da87b30baa2a0a51cc0bd01fd0f061e08a3895bf136c26b865a95bb1cf4113868a956b11f455a4adb89ba115a56cc77915af007c23d86890d1e1cf41144ad589ba1172567c73d0ec10efe1df871f0e422b3a569c6250cbd2b461df871d0e362b3e4ee8071159b0f043da43bf8f621ecc1df89dc9597011c08b4ac9959225d4353893e95931a6434d893493bb17444ee4ac78a0613dc3b04ac5877a0c92561c57b0ae92b062ee8abe93f71cf44fd4abf8e4a1ef255ec45300412aee1e583f694e305d42708a7095730be42084ab785b20972179c2f304bd2ad639d86889567)) (q (ReplayFast.packedGroup 6 0x15bc23d84590a922d4c06f88e697772ecc4818487013e027429085df16a6239c2ac80e501be049a59acbbb166a2eca5ddc90b1766240c2f087bd1773028c05087250e4e1d7c382890e96c3028c050808101062dac5b0876294db1dd45364af995f2242a11bc0a1013e08da5dbc0a301421bbc378875d0e6a243a5dac2230d152cc65988bb380be018c2ec4b9d860e2852598c90316622e725d6c5e115292e765d680a301422e725d8c9db04f92ebe1858772975b1c945d2890297571c5405180a10f8e2ea635b8762974f1a7447b4ba58bc21ef25ccc62504121abc32f4b3f8142027c1ad8a10866b0cd433947f78fee01f2591c6ab0cb5270600682151381121e481805f00c6175c2ec8b990af623fc47b85a90a42177c2ab846b12162c8c05180a1167e1a5435589070c121ef42ab84870e4a1d7c3778705016619225d1c6b911d52d4e05180a1013e16a430587bd0f8206dc39283c911e61f2c5a94ba18a4215625ccc5e111ce16a45d087cb17312e8647380a30142027c2d48b5111e61ef43e0872507922d4e5a9875e973f1c9c3de4b9d8e2a1d7a5cdc3d90f812e665a888f2972f01fc45780df01b203fa5c7cb8f12152e5600e814916012e4e4ed8b918966273c1c385a6971f18944834b8d813e02741b0857f16f92e2e07280c097071b943b8838a8fa72e0c3e989170bba16a45c4411980fe22bc08c80b501fd2e26050809f0f822a541e488f3169e10525c1c5dd1706244c590c7cd16412e1e4e388ee970b0c1c1c54b83810601fc2fe859b0b321f4c48b85dd0b521df43e78b830806102404080610f7a1f043cf872507b21bbc477838b071a1dc418686e504fd2e0e3e989170bba16a4050809f0f821e8c1e48393081d2e0604f809d06820d344738b7f8af62df606f812e8fa71f4c041807f0b9617f25a0c46116812dee06c832887e30fc43054b7981be0daa5b7cb570ee51f4e5ad88fb0bba018c02f85d70b32166c3e98705014602845b78b77957e1d7a5bac6df07212dce2be8aa096df2dbc382808100c21eb43a386e90dca079c3b8827d16e329841c54b6f957e2daa5b6c20904bd1f4e48785a9115621bc04987bd0f821c94163872b0e4e242c5b489130c16060c03e87f30fa61f9c5b586950d56241c47b8615164a111c5058aef0a760a640ae805c96d7028c05087610f521d725b4c0a301421f1c358876096cf1bbc3204b658c262d8e10c866e96c31c143a14b5f8c5a1b925aec3cf0f812d6e031805f0bb52d6638a865c96af006c00e863696131a545844b558a322ba24f9c8af10e618bc4f94b538f5e10525a8c1b70c152d3e1c987a2969b11ac47b4b4b810601fc2ff4b498d5223da5a3c4470a652d160778558967f028c0508b3e968714642994b418e4a19b259fcabf0ec12c2648780b30c2a2c243214b3d8b96167a584c90f0146028404180810dde2c5c3c48b0896731f3453b88f2962f1bc458b87c7122d1f8e06187e311ce037c47d8b390afa23fc47b85191677111c29b4b399226243c05987e311ce037c47d8615157723dc405c6a314151f8e0598abb0fc6202a58dc35f0f252aae28c85349017245c03180610c721c8c48786150c86185443780a30142024c34a875d0e4a27d436787bd0c8e2c4c3cf841f097a0a342c684ed02ce017424f883f0fcd1f8e58d87e31556202c3da4b15960e244a405c06300be202a555c90f0c2a02cc08387e315762c6c041807f00c6017c43987b50a7e038c00e80b7096e169c2ff8b1512262aac3234b37879e1efa59ac90316631784591c7cb16432a544794b1b962a1f1c4894b15957602cc4878615161f2c1c3214b0b896e167a55dc7e3020e243c041806300be21cc37786f1122e2aec3e588f3036e1edc2d4853f0bae182c07185dd003a02dc580c4b70b4d2bde1e78a4295771f8c377890f0de21ecc48b480b8a7e175a3f1c90f07261f8c489880b0de2245c1d983bd11de23cc1a98b2890171f8c48980b3121e1854190831d0c86028404e86950d4a097c47547e38166243c30a87e311fe2aac3238b0f121d1f8e1c98af70fc61bbc58547e387262bdc3e380b3121e18543d286950c851f462358a328f4b028c05087610e271c942c2c5e30f790afe1e88336846f0f241ec8415075a23ba059c90f0c2a0afc47587e312261a942c28b1b046e0e4c18e80b311e60ef448b86f10c822cd43d244b98b52152a059c90f057e23ac3f1891301662c6c11b84b911ce0e4c352834103de07c430a8b13122e0ecc477880b15761854455886f012606c447b8047164512e61c98615162a0d64479831107260d040f584b907661da447783cb066e08cc1fa42378fc6244c05982bf11d61a9458d83410b0a07bc0f881eb121e1854455886f01261f4447380df06b20ca447988f705fa0c1c3d588ef0a4a14841e5871312060ce419b89170aa608dc2e58b3109251f4605982bf11d62c6c1a085850a5a07bc0f5890f0c2a22ac4378b3706520bf43d585230a4a03bc19d800d164208dc3e881150fa605745804b3781660afc4758b1b018603bc5904b23964600343e887d30fce01743798b33888a1902591c43d08c6124a389c6150de21904589843d0e262c8a597c52313a12cb62ee859e9647185437883a10c821e7c264805c96430d04089804711ed2c6e2c287e3122602cc2a682bf11d607ac58d88e706aa) (q (ReplayFast.packedGroup 6 0x2e4e1a3833890af2c9c48b8907023a024c43785a90bc61e8c3cf86090c161614531815f05361bc437d8003058e017439987e710c6215a593c907023a121c2e588fb0a3216a43f085328cfb121c59385cb11f6047433e890b0bc62e265aa88f6964f16a4593811c97031c9c2c24b27964e245a5adc90f16731bc43cf4b2794ee23cc3e685e317112bee57d890a961303bc2ad4b018ec61d843818742950f21cc4578b268cfb1ac433e862d090e1dd408e87d30ee62a1c316854d115e020c23f8ae58e6a1a22543c62d0966169c5de838713f1275e05180a10e6a2a1a3d2c3870ee519f6358867d0eea047459c87908cfb19f408e8b390f4a047233ec6ad1612241a08ec7d300fe22bc47f811d12261ddc572857d0cfa15dc4eb8a390ee5275e47f87d3023a244c243867d15ca2c043e9848711fe275c08e89130eee19f42bb8b5b12161dc430888f70b9623ec43988af1396189c05a89070d322f0450581eb11fe04744898ae50afa239c4eb8329064e0e4c1de834111e62d860db83f696031ddc2bb857d00fe22bc0418063160203fa5adc08300c627cc3168b008cfb23fc08e891313ae1ddc457808316b610cc33e4b5b823a244c4eb848711fe1ddc3e98873115e1dcc5ad85a7177a0e0c1c389db06fe11ec4858b610e0a273a5b0c11d1226275c050809f121e1c9c3e3841517912d6e47f89d7023a244c3bb88af010610c433ec67d09012cfe39289c495cb047448989d70f8e1f4c47f811d12261ddc4eb85730ade1e5433e807f115e2b941b080fe95cb22bc041801d090127be3e48b3e93af275c08e891311fe017c03185790bb5275e2438b5b023a244c3e988ff0eee15cc03f88af171a239c07f8a390eee15cc05d808300c627bc1e483d913ae23ba4f7c7770ae602ec48b89ef157b1f3453549ef810201fc041806311e60fac0db834513ae23bc1cc83f693af2e541c887730fd31b8c2d346698ed214d208ec8ff023a245c2d486690146028404f879f0f461bbc1c9875f0e4a275c3df4669922e017c03189ef0cd2176c2d4879f157a1fa44774abd8dde199445580a30142024c1ec82ff138a0cdc39282c50eba2b9435586f1120d1fa63778779090e02040308873115e1fa448386f1176e243c3a3862d17611fa643988af0c4a1aac3b9865b08a6276a334c917090e1f4c02f8873115e018c2d4890b0cd20f241e883d911e623bc2ed8ba70f3e1e8c3778393157a1fa44838b8116c2184430d87731726243a5c0c08100c221cc45787250e4e243c3138bb08fd30a6c1c983d911de0f4447983df07c20f24455809310de184c37d8b610e5e1eec03e87f510ca1fa402e8b6b82be182a5b0c0a1013e103c337866d04321184475857706c62cc255ec6ef090e242c04f876d0ede0e2c1c4859d02922af448386130de2243c37287250cde086454e88ea957b242c0408873115e020c5b087430e8e09ec55e865a96c3028c050875d0dca1ae448788eb1423186c3938b6293df017c0318b810bb519a633480e5122e017c03189ef0bb61db448584870fa622bc04185a90f3e1e8c3df86ef07261c94393890f0dca1b9c2ce84b3142214fc2408570942312cc3b78873115e030401081d9065127be4858917090e1f4c040806110e622bc04185a90aee1204219879f0f7e1bbc39287271762243a334c90b0efa19a43e78917090e0204030805f10e622bc03185a90bb62e043cf87a30f7e0cf419c86ef07261c94393821905fa243c475835717620c9406c89ca8cd31dbc3b689170efa121c02f8873115e018c2d485db0f9e2e043cf87a30f7e0cf419c86ef07261c94393821905fe243c47588ef0dca1b9c1ab89ef046f0364192411d91fe121c040807f0b9623ec08e876d0ede1de44858a11046e23cc1f583d115fa243c3828b610f5a19a419c87bf05fe1c9447786e50b3a297a334c4871156024c43787bf0e4a1cbc37286e70b3a09841c588ef05fe0ddc3e08337031602bc33489eb0a3a1daa5b0c23711e60f445b542378f9608dc5b54a118142027c508411d890e23fc3e980a1013e2d842b7857701ca04745dc8bc714230d041a388f30f9628425e3c6651156024c04180630f7e0cf419c8725058a083c17f8ae50d2623bc3608b9513e52ee624387d316c215bc2bb80e5023a020403f806110e622bc4858b6b0f5a1ea43e588f307d60d1c57e87bf0672243c39282ff176223bc4e580f916612dae4858bb90f7d2d8633e84870fa602040418b6b0e4a1d0c3828bc716c21f2c5e4caa311e52f1e4858461115e020c34a866d0c2227143b98481172223ba5b5c90b08c2121c5b58695178e1ea438a8bb91502241a5e3c90b01460284040806110e622bc041875f0f9623cc57e890f176218cc2404bb18ee61b9437384b303ca2ec233ec4870fa602040308873115e020c031847b0cfa1dcc4ed8bbd0b4e12dc38287350dce079413e467d8cee19f45b54bc581ca15da580c01d01762c025e1c6e307212f063b884870102018443988af07920f641e888ef11e60eb41c583890292079c4e5827e823b0f24050809f07b20f4447788f3075a103c08e8b3093af0f2420a89d6977f0f6419c4bbd80fe017c5ddc0bf02952ece39286e696a7111c29d4b3586c6103a598c07f115e03fc51c80bb0715121e02f80630bae2cc45d9848712061f4c4398063166a2eec2f088ff0ef2) (ReplayFast.packedGroup 6 0x2b5a4f5c03b13d529c604f8a7097e301145f84b6f817e2dba568c7cb15a12fa63098be89893189c62447d78e2a1f5a33ac61b0ce9297e1838a5e95bb18c456e40f5807203d2173c09905cd27e631689f885cb026417241b9812e06e2066c027019907d601481f483e700a40f941f7805207da10fc03b043d11c601e847088e700f4239444b8056112a4fec63113f9012e012804a8093009402445138136144a065c027019530361ad805698130d5c6064be181462f824ebc6ab13ad2a4e0228a9295b700cc56d4ad580662b5251cc041147111fe022847e890701142414485808a1212240c0450901116e019845a809f00fc02745178146145a071c02f01c50bee05082fa838b027c0e241c7813e071a026c03f0099070604f81c081ff010407f41038082040a080c041020108b6021822c8453010c11441058082041222bc03308ad070e04f81c28457010c115422f808608ba22cc03308b1117e019845e841b00c41064bb9813e30224fdc4d117711176019845c939b07ec102827e8fcf27ec4e689830ef225f453287e6939b27343f34ab58962167a526c5e30f8527ee3f388c711f60f8c1f280910792222c55a8c4b05f227ec359876109f213ec3488689044618bc526802114c625f42bb856f01f2162262fc47d0d25317638287b298b70eb4538841898b312c43724c538a1213ec3b044fd8eb613f43b14ab5956a314c4c04ab58fce312c35988c711f60f8c1f280910792189455a4c538fce1f2c4c48c4b0d6623ec46383e508061f344c383e301220f2462c8ab5956a314a62cc6110c5a2614378896d0d46190c0f5805698af12c4316873f0dc9314e531897c98971f9c4c189cd918e23ec1f183e501220f2444587bf14c61f04392872712fa17844c2897f0962294c1c281491399276e2c485728fcf25b43f3898313b6312c46388fb13f61ef42f0897f189f051c4e347e78fce1a5447d888b0d3a1a644c3898105f20d943e68c0708221db41d583a900e22a2c56f8762986f0f7c3df49db98961f9c34a88fb13b625b46298983189e261c351898105f21d6c3128761186e2f8462ac7791569314e3f3869511f6222c34e8699130e260417c875b06ca2a2c1d58410986f16144be49db98961f9c34a88c711f6222c3e6898712da1a8c34e8981130618943de85850bba17844be897f0ef22ad4345868913b60894111847b081602440108147186d276e46388fb11161ef42c285e112fa25fc3bc8ab50d161a24112847b0122276c0a3838a98a31de43b94c4b85f2312a626c1690825312e62587250fce1a5447d888b189a0eac1d484db00e1313e3ba8a4c989b312c39287e70d2a23ec4458411082a0d944c3896d0d46260426d875b0ec21c5454586ef131205d40b4851709ee1e7c2d785a512fd312e1ab87e70f9a261c4b686a3181a2602624c70d0dca134432d4c47833e0e2a538c7b314e21ed23f3c3570fcd3116383870900e1310e38887b2988309cc1c447e78fce0be41d3841097832f0403e4c3f894a1b9261ec2a304fd272e26e86608fcf0d5c3f347f5969e103a3f3c7cb131225b43fa897d14c60f7c47c88c50bc62dac1f787e70b0a2ff444483a7153a30340d4898114de183461e807d0a221e843fd805d109a0a5c42e8a090c86185439947f58f96262461f87bd0bce0be446388fb074e0c1c54e8c0d1396271c1c4898105aa064c3fa86f101221cdc4c24c3f8f96262439289ca889b125424b841d089930f637d86fd00b9304616382c5066d2ff61f089f18bd21f024e5c2f9118e23ec44583a7060e2a7460681a9130229bc3fa86ef0de2261454c8c11138e09cc13d8279037a02445fe86e5139602dc19247f5860e0e9c46388f9118a23ec445879f0b5217042d7897f1822271c1c481bd13e20524130859f0bba17d43e0809107be0f8413c827500fa261401087f50c2a106c43286d11082127a61dcb450ed20cea61cc1d9071130de07e81a68fdf017442687ee986b17ac2908556986716bc4bf44db8eb6136c3b04c318332105a539c7cd14e530be3bb857d0f2930b62e0879e9857184c4c047d58faa003254cca99071130a615c82b7066d309e13c8388984b1c943dd855d08c21a32611c1e103be0e22610c7710c4e18ac60fc27f071130762d7879e983703bc4904c19853e0e2260bc21b0c3e19ba60ac5e1173d304e13d838898230e2c604840e981f1ddc3cb4c0d8412015a605c3a7082530260c9816903812ffe5ff866c980f1aec3c94c0587261e82601c4af086d3006290897e97ff1d942ad4bfd894a12bc0388021075604f41c549d987220e240b689d897f70e9c2074a8b8e322a2a5fcc2ff13db0f641b943e98b42167c157816d13da01c21f3c3e901160f9a3f9c46b0ab91f9e3f6885b10221f9c43187f30f821ef416383e100fa29bc27981b917ef03bc2ae4b6b8b862dac3d14bf587c22fce2f987c097e311fc27c85070eb92fbe2ea85d300e12fb62d58beb8bc22d425f4c6970ce12f9e193832302ee038a5f2c9550732259a500ca0117c700cc32f4be189b6145a5efc61315cd2f7617f83cb066d2f6e35e8b1a97b3111c4b84bd783fa197253ac04314e92f5601780330a912f4e28d8b4697a31adc3314bcf8af2151a5e6c4d90ebd2f2e0d08576978f184c30a89a89783218c3f94bb9885a12da3ebc8970fad2ec601780330a95)))) (q (q (ReplayFast.packedGroup 6 0x363e10c8cb29b1b1c2c3db437386ee0dcc14682c11b17341c4de4d898f9623c26c3c461092936161b882610dcd360e04d80970c1d36061cd87a1051e0dc26bfc3dd07b626f26bec50f08ce12526bdc00309e612526bcc6fd11852efe17f8bbe9aef0f3c6ba43758f820f6c1ee87a30f3e1824696839b098e2092182c37106ea0c1409a4d7587322d82619c5bd1865061e0c380af026935ce0c68183022935c6309869b0c8935be00b88509adb005c4494ce78b82339a012c9d5004a26f26b5c727135535a6287860c9acf06f40924cbf8af215fc49140258bce34b400185c1197e1832000c027004a00040894d65899e145a6b1c4530a89358640781348a57001c005852a9abf060c3054d5d8d9609a26adc5f10ab128962f88a249ab313cc2ab4d578be22a12696c5e71a5935265e08d491379355606481169aa713f428b4d518f6a1ecc39089dc9a9f2f044de8d071a8214d4299844908822bcc063c0c70fa9353622384929a972f044de8d071a96350429a4d4b819203146a4caf3087e1f526a3c8151379351630c86170fa9350e2f18d1e9a83147428f87d49a7f181c24b4d3d8c4e197269dcbc1137a1fdc3ec8af31a0e10fa69cc1df04f934de5318994948303945204d35955e2652451c9691226228c5684245812a02641224d3385760b1411f442388461daa698c5350a7634042248af29a5f2f044de8af31a0e112429d443f8a3a10fc2994cc18672304466080f49a5b000c3044d2b932230bc4954d29888e1922693c715112d349630a89909a47249c4c68c2f86ce30ba690c63504e21b9a68fc5190ab134760d783f69a37006400a80429a33011c1214d178d9e13043694d0f8c4a1c0c6874d158c4e1c3c3304d13808e125a688c6251a1f1aac32e4cd18c2a1cb466843e98f6a0fa43d84d0d8a0227ea685c61d0c3e27a2684c72d0f7d341e2df85bb13a9341628889709a071d9429886449a03147428f89d099ff16ec6734cfd8a3616ac5a34cfb8a521f6267cc70100ba215267bc5e1173533d62bc87770f2133ce48488d5104933c6354897299df1c9c4e24ced8c42149c3b54ceb842e084c4f44837835a2f0441b45ad8b5a339a674c69f0d3a24d2673c5110c11339656f851699c7260c5cf898499c30f646594cdf85c2209266ec6b70cb9336e1b3879899b3141c23f4cd78a2e1d8a66ac6250cb5334e27c851699a3190c4de86f313a9333e1ee83db10491f763ee8804999b1ac43c94cc38afe330a665c8030fd5332604d80970c1933161e48cc4998f26342ef89969207240c00c8015002e212a662ccb50f81330e1b38794996f32dc0994cc190121fda65fc1b90fbe204265ec5bb197711242994cb9996a2e6a65bc80d137932d62f085e3131532ce17f8336996309b43744caf991610cc2ba4cad87320fd2655c27b13b132a642d8b1310d1329e07083bb064932961a6834b1231328e1aa804704893286041807f0bf9327e0cc81c0993b2a2c03884550cc1326e16a82d903d132665cd8956992f09ec62286e6992b31143724c93811e1404648c6ed119609f2647c5050a0210da646c06900ca17645d84c8b808a01042ba4c898346040a643cb9b12a92bd630d8af498fb2e6c63e4c85833e052a641c7e3120d32065e38c7f8de2190263eca95128d31ee434885b18f318543204be380622f8a63bc95305fe0f641b84c75811617fa639c031005e0c9a638c6350bf70c243b945f98bf602342fc4c6f811202142ff4c6d8e8e1d3c3724c6b8c661dca634c62f0d11319e192832b06120832027c09d009d31961a183451231318e077892498c3007c0f284b50dd9316e2a481790a89238e3e985c911c5312e14e86e695b316bc42548df80360c2c46f4ad7806200bc19549fd808a010c34945538aa60cea471c5990b9a232c03848df81b2236e19383250556083246bc1811781234e25984ab0b3211642a248cf896610da465c6e505461bb2463c2ff07960d0c4ef48c383e2282245fc7cb18b522ee3178ad8916f18bc56b48b38d2e28ba010c88f004122be44588b6915b220c45948a7914e22ba449c8a3115921a644f886890cb221c432486390ee218a430c89b10c1216e44b885a90a321ec428484d90fe2132425c893109521263ba89fc908321cc424483590e2210201fc02d007d00d643580348123008c41a404f805a013a026c02d0099012e04a804a80930254024404b806e012a024c0370091006600c8090802f005c0484015802a0242010c8cb004122de4638020916722fc01048af91c60082456c8df004121a646d802090cb230c010486391660082430c8d70041216e469802090a322dc010484d91760082425c8cf004121264578020908322b40104087810e0082042c0850041011602280208087010c010403f807e008201ac035004120d643480208113022401040418082008202ec83500b901f6426807c801b213400647ed90b61fb23efc85b0fbd1f7642d87dc8fb321843ec481790c2205a404c8611011200e430880290432194428481590ca2102403c8651041200643288148ff7219440047f190c61fc23fcc863100d14ae425852a8fe32124295407d8ff601f23f6c7f900f901763f8805c8fd71fac02e47df8fda0172006c7df00191f763ee800c8fb31f6400649ff8c6a27fa503c033140d2f7e34c8bde95b3006456c4ad78032) (q (ReplayFast.packedGroup 6 0x171417e887100460c1c43f839b17360f644e289d509ea32cc608885904321cca294ca8903a716a40098011001e019417e887110d6008c294888b0f5e225c0e988a70f3e1e8c14d86fb110e3164646863f0a76058c5798d0106ae07bc4284c8d801e004c00887651416219262cc0130022003c70b88930d462192443c76b0c7614ca0e9c529111638c42d480130022003c70b88930f5e225c377870503a6227a3d7c7710066004c008800f0062198437787150f3e229a294c5a9002600440078e1711260bf4438886b0046316464688a70b96390442587c10f7a0b1c71886ef0f5e349c382889f0c2a1cac3b58ced0a52182c0d48183082a26f444382f90faa1a8c42881ef0c8532362d480130022003c3b8803300621e6c3cf87a30dde0a6c33088970de21bec4348e3f1c8a1ef42ee8771006600c4330889717aa004c008800f1c2e224c03283410ede21c40118c8d0bc61cd439b802110c215ec30986970cde1204431866d058615dc6ff80e502be058c0884e458b5221c443580230f760b1c3058d2d16d6390e0c188249c7f1efc3928c8d8ee21b9c372801100ce01a464684b10a2e1d7c178830704f931662d480130022003c0328771006601a401883c908021f043df8e410e4a229c3cf86ef0cc21d7c44b86f1191a145c62c886897672ecc3df4e1b8f42229a6a4c73b0d15074e30a8aef10c905560d2819f071901960338065060e2b5c43f83931c3638fc44183c718fa390444580130022003c70b8893068e0bf4438886b00462fe41b887bf14ce32cc19c83f707ea062c16081d3015e055414489bd13aa352440685b3030d3906019802f00260044007854b0b9617844254e3f9c7e004c008800f15ae0e4c183887f077a229c0098011001e1e8c5fc85a902622ec42d0888b0b6a212a71fc30710fe38f62ee8b9a9c370c1c1ec887e9c2f0c1c43f8e1715ae38f41ec8e1a9c7b019c03287c70f9a0f1a70dce17060e21fc70d876f0026004400787930f2a2f6c358857d10a221844318e3b8692363a71ccd01102607ca70bce1b1c2e1dc43c780130022003c1af88510f1a0c1c43f835b11060f2c1a0876f00ce01a46c7889b18aa145c59f87610d160b2c17d4e378d12388e347873d0451385e183887f06b6220c1e580130022003c1af88510682385c3588d8f10c1385e70d8e1711161dbc3c8835b1106004c008800f0f8e229c2de8e229c6b03ec0e14e31877a1eca716ca390ae938a63b285369c3b0be412f4e1b8ede004c008800f1c3a38a44538e1b1c5a1e543d68ad69c5b386c447800f0022004c71488a71c62222c2f1876f0f8e1e4c71688869c6315fc7184e338e0a1b92718c88f001e004c0088e1d1c52229c2e5884b0a42218c717c5e31689386e447800f0022004c71488a70bc6387470d85cb17aa15fc42588630a422d1270dc88b0a32178c0098011001e386c5a288629c5b2d54358889a9c370d9c70d4e29911e178c4478e1d0b520194034879b0bb2176c5ea8013001e00442bf88631c52221c716886108d62fda716c88f0e261dbc3b880650026003c344847f011a141427f85a7060e052a714ce290d62225c009800f0022218444385e310e221ac0118a8516d6182c673879f0f7a1f040d686fd058e2092715c67101da33aa714c771006600c435b865e9c4f111c4324e21889211044e44e1d9c423872711c0130022003c52a8307109938865d8888b001e00440098e21114e388c1c98e258b7a1e8a711c35b15ad388670e87c91511387e1838c7c9c3b223c70dca771105386628085a49c2f15e45ea4e158bc631f2709c70f0e1a01c2708c2190c3a0cec07887d89c1f037c1924e0d80da01ac39149e987260ca2237c46b161111b6236846f13d1382e1e183c500e128363d987b107860f145064aa78f661ec432e817b154d38260a085a49c0f05bc1c74e0587160a841c84267857a074c1334c3d970a0e3c1698c3c9c070824387870d06460c9c0bb807095cb18b45724e018dfa1e826ffc03d13aa37d26fec76b06720cdc30e80e701d627aa6fdc35900ad37e60cd80fe9bef18bc31888689beb13c40c889bc9be70ce4161833a88c7148c231855a94b3151c2a4817b14b132463b88c909be3005c00c80408bdb17b45424def8e6a1a2a6f6c5750a0a2a4a6f5c4390a8937a622a8b229bcf026c04a849711e937962f687bc9bc7146c2c84de185ee1d7a6efc1cd051609a26eec3710d8a1efa6edc42b08b135164de8d450ed511d63ba84749bb31c9c3df4dd7886213fc23f4a4f8e3e293a6eac6150ed5374e01e80390ab5012e3f2804a9ba30b7c2074dcf88d6373633687650aad372e3ba86b10f2d37261a78d769b8f170c1ce87a29b8b2dac6738af29b870e6c3d04dc18486090414882e69b7f1be43d04dbd869e06dc1fc437385fe0ce4660851f014e02bc1b985349b77187c109866e9b7315146dbc42d1b6b134422c4db387262fe24e5c6271396189c330865d0e8e26ec22b4db18a3614ca6d3c4631b4d36be05380f49b5b15ec2a34dab8572090a6d4c5cb0a8d369e29185569b4b25945cf89669b4715f46074da18a32155a6cfc5e118f92046408859e9b3b1c0c32d4b598d5618945ac4d9b935e18544d24d998c6a1dca6cbc047092520460cf85a4837306e43f688109b2b1834262860a9af71aa40238d7a9b271f2c4ad4d9187b2) (ReplayFast.packedGroup 6 0xfd4351823904760adc016815d088a192432081cb0466184c10f82e5103a20aa016c0130022003c72e889313d208e411d820f0d4631cc15e888300d20fd416f802d00620a441718a0910f6226c359825882bb31cc15e888300d2004c008800f1cba224c4f483f5047208ec15b86a307ee21c4011815d02c22754414888f05ca222c1198d288477004c008800f18e601a4659884d0f422f5211cc0130022003c72e88930d460af44418c7300d227a41fb83f510e221ac011829510fe058426687eb15e6205c11c833d066e06043b3830306021f6421e864503e608ec17084970926139c5e0423990e221fc266802318e60af44418069002600440078e5d112627a41fa829507ee05844ea88290d460adc44782e5111608e42238d3e90ff31cc15e888300d2004c008800f1cba224c4f483f5052a1a8c1fb8065005e00c472f815d088a131c37d8497114e08e472c887b064e21fc1ae82ff10c6042c19c415d802600440078e5d112627a472f86a3057a220c639806907ee0fd40ae888f115d397e0098011001e31cc0348cb3109a1e8c5eace59114d223e5ea82bd11060adc0d7888e97ab0af40da8882911f01940178031064e397415e887110d6008c57989d5178220a4172823104720dac5ea8d7d111d05760098011001e397444986a3057a220c639806913d20fdc438886b0046111c29d853302ba1da428f851d1a061fac19b81cb0fb127a6032802f006227a2274c60f09d2144a714c4471c522bba72ec2bd11060f44009800f002201940178031064e0d844318329072631cc5b04e5b81de347a72cc065005e00c472bc3b306513956220853298e701941a08c729ca716d43d14a6d8f8e29b2665cccb0195394628d85b50a69393e14883f49c9b15ec2a44bd58af62f52725c4f10cd9392613c86ec9c8f0b6c1f545f18be2119c2ab4e45832a0412034c2bd00d1390e29085df16890af615e8065005e00c41d383289c8335044de4e3f8e562f02718c6ab15a528ce01980310d2a1a7c5194e278f961eca70fc3e10672385e0c787c09abf13243cf4d31815204ca693c3e101d60ce2262c445098a123a680c03300621ae43314ced8bc21f042c883c902620e2a55cc7df106527c63e58ab8857b003c0088013057a27c44534c8d96aa218263dc4430a75316637d85c50f3d0af643f83d905fe0194438886b005e008c018832706520d041c987a31b8e36041b88bfd14ce0cdc2e08af3057a2f021fec32707fa0ca25f1c41f093d2ec62f28d5e965703cc2ac4ad98fbe20cc1d14ad7890215da519cad3113527c6032802f0062227e1de832890ef0e9c1c448598b3e2b623d7c3dd13e11d361fc815f07e914c60b38163155512fe11282ed05b901a61e8888280cf27540c789bc80cb004c008800f05fa019403388a70f96220c25f8531111601a444b83d1067221643a687af0a3e029c71385368e9b019400780110026019c45387cb11060f4425f82fd066e083c3b78771005a00c4108821b10f6226c35982590e9a1a2a42cc069112e14c444582fd0a3a185c3b547af80ca003c008801300ce229c3e5888307a212fc17e887110d6008c3ea8bfd0f7e299c60889bc80d3003c008801300ce229c3b88033006201a2298c0130022003c0328067114e1f2c7208e1e897f004c008800f1c2e0d1c449406780ce0bf4438886b00461e8c3cf87af07260a6c44b86fb1a5a12fc2f4830710fe371c4ea8ccf137a2b5c3df8341182114a61ef8c110f7d12fe69687bd0f8221c443580230f760b1c5b58e430c15074e13c86e680cf004c008800f0b5216f45d888ae80cb074c033888300ca0d040098011001e1dc44388033004600c42988529112e197c33086b90d561bbc381871510a2218444f88a715ea186c39386cd0f421e7c1cf87bd042e28cc3df83a1097e37fa294c0650682019c44180130022003c17e887110d600cc017852907a20ce4183887f18fa2714533818f182226f43fe885f10b222bc2a58e410b52295445348598682304419b886b00260044011800f10b2214410c82110e6635046ea4859868221c443580130022008c00786b306ba2184431821b1a8237f2294c013001e00443b781d30ee2019403388830a521a2c430834105fa00b401883d1066e086443d825905be0fe41ae88830026004400781b710c518ee2ee8c7c8a530d0417e85288a63004c008800f1c2e224c3b782fd0ee21a545f188970d2e226c3458529841e0afa0e9c067154a220a034c7150cc1019e03280130022003c3b880330062074c5d8888b0a52229c033866100d20d5c43d4069912e004c008800f1c2e224c1a082fd0d4a01a436085310ed6221c31d88590f4118ee2e385c50c32185c438886b00461bf431d8af30a6e2744062835910ed221e443879e8a63004c008800f1c2e224c352887110d6008c62c879f0f461bf437d8b2b0a620c1c43f839d07b234c41088cb296571d94438886b004614ec3228163165531663b2887110d6008c2e285c70a5e190432286fd165707bc5954069912e004c008800f113e1bc430a879f18f614bc3b540678026004400782fd0ee221c44358033004600c403388970cbe1c0c34a86b90d56227c428886115ea186c393866d042e084c3b587bf0f7a35046fa40678026004400788a706821bbc3d0879f00ce01a431c87230d820d5c428885982ce))) (q (ReplayFast.packedGroup 6 0x18943138af896d3028c05080631d26192c327875c9633163c36187bc960b16d43cf4afb80c6020c57d89070c4e18a425b890f0c4a242c33e872716092bee74b867d00c618e457d8e9f19062c5e31a863301b2210257dc8fb11ee2bec74b8611162e02cc5054b17962e3a5c3c48afb0c22028c0508b1916d21d7a58bcafb0c22028c0508b1716321d745b4c6ef15cd2c6633e87250dba2c1258bcafb0c22243c58b8ae6960b2bb43de4afb95f61a5431c8e970eda028404e862d160a19fc58c88eb17b61e3412e4b0581460284030806316d22c1274fce930a953a763a1875c9d2f3a5c33e87cd11e62a5474dc76d010201fc04180630bba178c47f856f0ae617845768433120612dc2d08635017621025e1c1491786169274cc1490b493a5e3b687910d6e241c3b687910d2a1e5433e86110146028403188f71d26151447d8ae70dde1d7c392835b17913a5606181169d2710bc22c4c23885e27a25d3cc23045102f605e877281db153404f809d010201fc04185190b7a14d4061812701ca04142ac802f0176177407640e981d2039404f809d0bc603bc54a88e711e60d640964ba3984630241144ab388722acc3cf4b898dde1d72074cba301d2242c2a685e30ab2157423087bd0f822e245d38dcd841e154a5d3c725184a1a463b68690974703a448586ab0d2a23dc074890b0bc61ef4231855d0ab2347c3b2852511f61f041638ba30d6623aa5d1c0e910ae151447b8467120e22ac049886f087219140f787d517ea26f25c4c09f013a01fc1a0834d11ce04b409780b5020903a65d385e301d223dc4dac8ab01460284049886f08d62ba42ae8dcd0eca149429187250e4e1cbc3e08671121e06343818ceb17461d72074c90701d216a45938e8f122d03a62f180e911ce3a345c440e9920e153403f80830bfe2e242a38deb01d103b62d0890281d31a5c30988ab0126020403f886f0106190432286ef053203a448180ed122e16145b586fb1aae298c398805d13aa211c4de818d00261fcc289860c81db018403187b70b420ecc4da40e98c2622ac049886f0a42296c0178ba50ed6155c16380ed01d2073c2364b89971223ea748c59f12053a3e2f188ab012621bc5b5879f0b0a355c53186fd0df61cc45d888249d1b037c2a34bfb8142027c5fd4e8b87663a2618383888aa71da42a94db5937636d2743ca1112a93a160bc8adb003a038a741c27b0dd539ee193832302ee39ea740c307064639fe1d783b100e139f6184862b064e0c8c32e865f02ee137c73dc2af00e139e62d785e10b2539de3b686e69ceb1ad44df4e738ede0e2c1c8817b054201c2715cdcd0aae157439787650a4614947154e718c561982737c5790a8933ee270817b00e1149e2938cfa9cdb0c1c7074cb782d205322cbc3b50f65056e2cb858f0312056c65b4e6b8f6a1ec41db8a829cd3152c32c83289ccf1acc732c2250d152cce37d8b329cc7339c304860b0a1e057c4124e618f46397e30183f6917f0c2418588be9cbb1efc5338013057626f272cc30b0c5a1dbc18489fd060e324421886890d261acc1144e1b805600a43244e1982ba0c043ec4e1380ba215437f4ab187b2271419b87251561382e70c85a09c07239c00b8019002a218a6f8c1b5141b16fc30544898872152c0618117091223da007c00f141935460078e0a9a7f003c6f84a4f801e293a694c00f1c25310e0078c429a37003c7014aa7801e2a9a52cc00f14b10fa600783e89a03003c6a84caf801e346a64ec00f1939325e0078c969957003c6554087801e021a637c00f18dd32560078c9491c7003c4714085801e0212020c00f0081022600780888087003c0214c8b801e322a022c00f008927f600789fc98e7003c6574a71801e29c25f7c00f17dd2a2e0078a8a93b3003c4ec4c45801e31125f3c00f17cd2b860078ae09507003c5414a17801e285a1dfc00f077d0f0600783c095a3003c56849dd801e2772501c00f140501c600780708e23003c3884bd58e4a1b32519c17b02de0e324f4c4df08b122fe007876f117d272626884b4917f15e4645489b86a62d8244bc16d0295223e14f827c911717ac3de47ab877a1f2c3d5887b8e3a1eca3d5c7cb077a1ed4007887b06ae2104568884b0f960ef45f788af0a361ecc3828a830e2a21a40bc885b041a18543d58328910705d40e0487f82de053243dc00f10821f2c1de8085010e21ec17c82f70f66003c541871518ce05e43da487b801e1f2c1de88bf07da1042439c32506520d7c1064871860e0fb2435c7790d2520ae31687350d1906160c28110905307c40f789c8903b03bc08847d78d7a1e6230bc62d0e82074a2efc6fd057b0e7c3d042b78a4217ac574423b8b721e8a11cc5ef0f8108ce65a87bc80d316d4299406588261d5c2074033887a185c322403187aa2092017c5210bbe1562016c5bd1685008e2cf85090dc9004e0c181850f8100462d4879e801f0194439802f002600440078031005a225c1948393004621ec68086ef0fae386a011c013001e0044019886100ca00bc018802d112e0ca41c980691cba224c63982bd110621c4435802314660fd41fb82e305c2086419b8767067a19c433781811cbe08ec2798161099a2092019c02d112e00cc0188e30805b004c008800f005a21920aec3030a3e1daa016cc73057a220c03480130022003c72e889313d2) (q (ReplayFast.packedGroup 6 0x1e2433e86b10efe2eb453b8a95120623fc2ee859f1ab215ba66fc917199623ac1a183d11156024c43786ef0f3e1e845fe8a9514ce059c2e08603073e337c1fc4e9b8f061512665c63900ce028c050809d010201840318aa30e4a332c48986bd0ec21d743e3872306be097474d822f1cb227da74dc0a1013a097c0eb825c999729dc5518725068e0f44455809310de23fc08e8ccb1216184c34b872f0e621c9c48788f71d36245c5998bfd152a2f04730839f07422bca74dc07f0102020c5d6890300ce1c1437286e709663a3c54b85a09d1f01fc02f8e8f003609ec0a54e8f81020184420814904f9356621884809997019c3bc86b30d16083c15f82fd0ee5328638287b0990716040744bff82c20fda5decacb05c92e4e05180a10dde1bc43ae86ab120d2e3e2358bfe96d30e241ec88ee96b71bbc6024b4d831a156257cc0a30142027c3cf87a30dde0e4c3af8af908292c5e1d085c70f452c462e284430a652c3e1a3833c95f7163c3cf84990dde1b9257cc3c914352bb627a8d589577080c1944a2187a629ea4f9c0670b421dcc1838bbc8fc70e643d047e181c60ca236cc39f07e918f61838328898b0f444f040ed8966167a033c6d911f618f448388f7088e131457d8913160e019c485862d121e03b448b8b270c2222ac049886f164a190437786f50f621f2c4798df10f821ef457983d307aa38fa262c4c500ce242c316863d120e02cc36c88fb15f6244c3088aba80cf18f44838afb12261a5c03380ed122e2c9c3f188f30f961f823f1c6d911f61f8c6f888f70c7a241c57d89130d2e1b6447d80670fc603b4308809310de282c5778cff01660a643608cf880cf019c31e890715f6244c33286d911f603b448b8b270eda184404188f710ae2bbc2ba86ef01ca1edc076891715f6244c1d983bd11de23cc17f83cb172506b60d6860a8fc71774033863d120e2bec48986970cca1b6447d876d0c22020c47b8a0b10ae1f8c2b74857886612023f1c0670cca1b6431e890715f6020c05985890c6a18cc5c78840898b18f40768917164e3a6a033c63d120e2bec48986970db223ec30888ab012621bc47f8519144223dc5058aef088e11ac5748299168614dc33686710ab613140b282c500cd1f863d886ef0e0a02cc50447d38f962a223e8c29507e91b6631e80631d2603b448b863d164e152c4838545162e1f8a243c5cb090d18f6312862701da245c36c80a301420204041863c8db318944858627121e184434a88f70db21f4408e46d980c6020c3138629096e2bb457c463d8e2a3a72076c0ed00c6017c3cd86d90c7a176a36cc6650c4a215a31ec0ed090e2bec08e854d0fa616a43b8808300c6242c31e89070c4e18a431584b71082169c5ca80b711de1e8c52a8b69072623cc2a4832506b2161a31ec0ed023a16a4747440982920e3a076c6d9161e018c07688fb0a8a3a4c2a2842f0eda020c31284810ade2da447f40ed81da030c587808100fe020c03184090c4e18a425b859f1905102657d89130b7a14b44838b070f3e1bc420440ed81da239c58786d90a8e23ec2de808100fe020c031863d11fe146429989f30fc2189c58884b71d211f863f088fa93e718a43f0c7e1120d18f63b68b0f0db215bc219857301da239c2a388fb0b7a020403f808316b6210405d85a11206146c588879f0a66241c378863d0813102448740ed961e027c36c854711f616f43b6809d024e039407689f312162d3447f856f086621045adc62b0c6a2d6c4834b4d8a322d342ad40ed8db203e407688fe8db32c3c040807f0106018c36c86270c5218ac25b88410b3e240c65088ff1d3e239c66588fb01a62da42a54ccb8a4218a43158841014a189c487809310de16d429a8b431ca61e7c26585310df2332a74fc07f0102020c58780630db2189c31484b70b3e240c65088ff0c56210458888fb16d23a5e06c854a96d32bec48986251216184447b869d08d619b43928b68994301fc0408083161e018c36c86270c5212dc2cf89030c4a18ac42087710eda2e3c4738b1111f612042d785770f4602d41c9854b0ca20ca2588c51b0b6a2bec489862512161dc430880a3014214d406185331ca61e7c265839305361bbc194864d04121d7447587250d3e36ec336841d16212e3e3b680f915ad2c5637d879e8dbb16dc3cf46d9971e18cc31a8841162a018c6508e9f081318cc31a8841120e32847508b0f0f361dc405180a1010201fc030805f010623ec74b820d06520e4c72989030b3e278c36c86dd078e10243af4e9799422c3c3cd8771010201fc030805f01060d5c74b81eb06520e4c1e389e31ca6240a74bc6111d2d3a8648386330c6a21043b8861119420c9c0f586450872152c47d8e97941623da650cb0f010201fc04180c3016e03642d088fb190739444814bc3845e09525c7cb15120e184448780b316631bc43214b15920e2bec58a4b0f95f6244c3088b31171e241c5e1862d121e02cc3788b0e978717743b8890b0f7a1f0439383c9121e18d4319884119422e6c5e188ee971f177457ccaf90f792cc657d891311ee2cc434e86a3171d2cc647b8afb122603a447f85dd0eda184405180a1013a020404187bd0f821c941e48b690a8a23ec57c890715de282c37786f103d61d7c3ae890f0c5a18d431984810d7e21042ba80f9045e2a545cd825511e623bc2048b3095f3) (ReplayFast.packedGroup 6 0xd2c47d80b3120e1aac48586b911d6153408e869500ce19840f589f3043209040308767066e0afc1e483d911e623bc1ac8bfa80c32bd448780b3120e019c33082030102018433786710e4a122c37386e504fa3ac43048b27122e0ecc6c649f38166241c03388fb0cc207ac47380470432090247dc0b3120e1bbc38a8011122d22de00e814a90df1adc50c401180222c7447d484988a6152a08cc5dd14c1004643781190166241c1048a8700221e9e06f847586ba0c9a008c84908ea00442a244758166241c08c820910de2a1c424847511ce1e9c061808315261e841c9832306820d5c5cb88f3036e044407788ff152e15c23d3c547065216a41c987a6909321bc54380b3120e046410488490a82301419448498166241c08c820900ce2122437c1190166241c03384530412212635c865e8cfb15142a580df0b0d11d608c84750166241c5438453173111d623a88ef023202cc48387a107260e64479820909130d5c1914475823202cc48386af0142027423a848911fe19f448980e90b0e0d745b6467d8166241c041867d10de152c229884108fe2122437c0b3120e21bc2a08b9890df1dd405989070d5e26fa244c06718a111d60338c5100fe020c2ff879f010201fc04185a90b5e278c481411991d611d408c8b491225046623a86950232028c05087bd0e4a2c843b041198cfa17742f188ff179e15e46078119140911d6475809310de11d44898489121608641a58b010ce219cc3d0879f0ece22dc2e085c306760cdc4ea818d13e52c061a582191156024c437879f17fa1e842e085c3116e27544f987bd0f7e0f7c6fa49f39156024c398872f137922de14b8293047d07860f08228891311d43cf87a100fe020404185af12060e4c2d4891311d602cc48386ab13ae243c45b89f311ce122447b48b78166241c4eb86ab0106018c2c287bd11fe17743bc88b7161527ce3cd80b3120e028c05087250ec21d743e780df164e0d6432c832a8913170c2e0834b17fa22ac049886f008e1224396872b137a275414b8293194512262d487bd0c02180c24a8489092d11d6059890711d611d44f9890b0d5a1dd40338b0108c21a2439285791d452c0623a857911fe2e3447385e317ed27ce2bc88ff11ee2e34473846b1156024c43785e31c5511d605989070d6e02cc48380a30142020404189f311e61f3423a8b0093e719f4040807f01062eb454a8a771206177447f877713e52da63e68cda96cb07641064b4b87661eda55ccab907492c9e2d485bd11f6037c2a54b0784f61b9a57cc0df06512b9e1fb83fb05720b924f7c0eb0229186630c81cb0c8521c639887bf05863a923fac39b1c0102ce593891713de244c66588f30c72019c05180a1013e0274030806315ce243c3918b13072602cc34a86a50d2e23ac485835704ba2a743ae868310e21dca059cb27122e243c37886150fea23ec57c85a90c8619040598dea95cf27bc4898b07199623cc573872516ca1efc4e288eb079223bc1ab8bfa95cf332c47987f511f601fc0408083164e245c57c85af120616a403380a1013e017c5c386ef0f420e4c5b486ed0b4a167c74785dd169600743e0814b07920c1c207877306b215842b4854515ce2ede21c864096d32c9c48b86ef0f420e4c5fe807f0102020c57c85af1206170c2e0806709661b6c5438773176e0f245b44bb79156024c43787bf14c6299c47f877912162824398829710492e1e03386e50dce38b475887c117360f245c34af9999623cc4f78913164e245c033879f0f462ce437786fb0dfa0e4c4878af91a5a2edc1a0840306ae23ac3528e7911de271c5b28307071238b43724e7997fa22ac049886f1b8e271417f8af318222f025dbcccb11e61fd447d8b27122e028404f808100fe017c041840f079221c453187c1064a04742ee85e101b22edc481814b0b411fd64f78913164e245c2de806300be14b42ed8ccb11e6019c04f87f5074e0c1c5db8a9d11d61a943cf8b390dde243c1c489c71c5a1b945b2c7250e6a2d944854e2d8262020403f8083093239e47538902976f020403f808307921efc3e087250bba178448185a1070a019c3cf8b390dde1b9c48747f5964e245c47787af0b7a332c47980a1013e020403f89c517360fb42f38bb706821fd25dbc3d905fe16f4455809310de1e7c6e38d8118221bec4124871810201fc4384b27999623cc31c8b270fa52b9e03f861312161de47168eb693df27bc47d8ccb11e62b9c5db88ff0142027c1ad8a65082d2ede3bb857914d52b9e66587cd11e527be573890b13de245c5db8b1c93df332c4f788f295cf2b9c66588f30f9a0d6c050809f15e2105a573c613199623cc05180a10e4a1f343af87610dde1a5457388f69d6f019c3b94eb58afe372a759c5e31b413ac6040807f010617742f089031d4e168214ac29505360fea757c4cd098e183a756c29305c935a62f38d689d5717a4754c3d50f813a9e2598e8e9d4b184c3374ea38b0a23fa5dbc6b1176d3a86378861516263a7e321839303d60c8a74ec5af1671337e0eb820c99972a8c665890b19be18e4593807f0102020c5d6890314ee2a5447f85dd0ef227ca665c07f0102020c5d6890319be1c9466588eb06860f441f783eb00ce1c9c10c890f0e0a1b9437384b31d1e32cc52f88ee99bf0f441f780a30142020403f808319be286c3ae875f0f9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6415482fa902f205c3f54f11896635e2787c47b08fa00540224f0d8032005400b80209e173b0404e86770aed3c260bc80e29e0f18c431780409e0b2f9c071806b04193c0e1aa804702253c061aa8047048113e627c847e9dff16942cf819f0bfd3bf637486e503ce09f271fc72d1c7d3bee06d832487e3178c2de87a307e2298a2cac5b50b291d5e3ab874f05610ee61dd83b900e13be65e78e6f02ee137c0384ef78b42167c0a08ef5895601c2779c7770af215ba778c3b518813bbe1a6834712393b8e495835312cd2b865708ee31ddb1ecc3d885d31aa10a0615082809dd72afc3734ee9973e2642773c1fb06453b963da87b11dc71c6c6a8427784ee005a770c3c914853b7e1c7819d02993b76393898e9db70eac1d480709db31edc76bc3b7076a01c276ac7b50f620edc5274ed392be32d454a4ed186462de41944cd98d1633643474ecf8f7e299c57147d185361f42727c2971c9d3b361a1830104220afa765c14d00e206741da826f07113b2639b873900293b1e763893d0d3e2682763c6970d4a24fa67dc9a70d4a2512008c01119f539ce0088e729cf7004473d4e8180223a02735c0111cd539f60088e7c801f00440074d5180223542527c011149d34a60088d28988700446214d1b8022346a553c011154d29660088a5887d300441f44d018022340264ec0111939325e0088c96995700446554c958022325200bc011002d005600880148033004400c4bef80222fba545c0111515276600889d8988b00446224ae180222b82541c0111505285e0088a16877f00441df43c180220f02568c01115a1277600889dc940f00445034a038022280a026c011009901c600880708e2300443884ec585362b6243fc38f0712067443f4ec38a3a147c4f54ec18022020400a8019002e01143464ebf8c261a5c3204ebd8e0a1ba275dc0110b9a17240384eb981be05d42a34b318c2a2cc275bc011009a0952758c6290c56224a753c0111aa21ecc15683289adb004400c8d6c9d471bc45ef4e9189be13842a54e8f8022082410e865f09be39ea741c56b191139fe6798e798ece0cea733c0111cfd38b61558e2b82f60f1a70cc2af055a0caa700c0db06b2319a6a1cd430bc614642de85850f3e14cc29a860b16d61f043d184cb02120b1c14d80249bf316f459c4d6f802200646b74df782de2d226fac0b501fd311e0d28c46906f0f441ec896b181a2562226c44d106e18326f5c4690a1e12526f4c5c90b4935e637586e505aa09f26acc011002e005400c884c9a7f1b9437486351a730b4c13e4d3182f20c92679c2190d4219c23ebc3650f9a1f5a675c01f095e09fa5a4c19b1691336e0f582b09997184c5774caf8d561a2a651c6a3088e123a649c0490925320e30a8b130de22ce439686431666059c14b89d50bd226f2640c141071d31fe10c821b03e5062e2ca858f031634c207ec0fd010931ce0d080c098c313dc6b2433f87b20bfc19f4c2381ee0212602c29d05f52fee3778bde9793088c12d4bab8a0a020a5d4c7c10f7a163c16384ef15c52e5e30a8c7e972711ac5404b8d89a612da5c3c5a70b3e05bc0a54b7f80d6176a5a4c0bb02952c9e1a28d769643004400a8d3e961711742d3859f02de2c0626e85da956314643b54a758022005c00c8015114d27f616c8081802202024ebc2ff1561272e1f78e14898b0d1426249b58d82320248bc76d18e51a46008816b00e11a36348868c92271d9c70c4829805220a2236c03d08d9243e38189ca921700ec67541b9812e06e2483c77118c123fe44c8cf291f71c5c6f448c38d36230a47bc509192523ce3548ca291df1a6c6bc48eb8e7a399a473c03d1be9223e31a8e8290830b4469c464f89fe3562243c64f184504760ec888e81d302ec6fc40b38c5a37da051c011002e005400c88608143004400b8015003222b204ec011002a006400b89fc8107004453a4081802e32ba030c3ad0f69004647b8061122623ec05080a30166241c35b875d0e4a00445e4407f818614ea030c01111e601843be88fb014602843e78aa50ebd019e41089bc80c3004447980b3120e2eac47d806100ce020403f8083013a1edc1d988ef16ba2cdc2ee85e10e4a240c2cf85a113f610b474786e6813b244c08e84870a9a320a049c30d0ee5004647d80110f9a00440598907014602845d4401191f6004402fc3bd1c4d00464898061010201fc04189170126243c4fd805f00221ef42ee85e11d21018e6e38cce8023004439287271726242a02fc05f00c604742ed853d01d1024e48980b3120e275c485869d108223ac04989b50239024e059890713ae242c04e80930f7a1c945c348ab8f46182c14d809f8026398a049c0030022131c36080b300ce22ac049808100fe020c2ee85e90bc2180448187a30b3e0a6c75886ff0dce213c3928c3717810276489869d07de018421c809f013a020403f808300c6123c689846908d6239c47f8359150e240c58085dd0b3e10b45bf8456960322ac04987bd0c1a2dac398801303712a1e2f085af0c11210600886ef00c202cc483806701460284040807f01061ae43ae87250b0a1ef45d2811d0bba240c2cf85a1085a19740fe88410292271447749f393f6167a030c0670166241c03088fb0cb5018605989070d56242c03088ff0d2a02cc48389b58bc626d2030c0b3120e1adc35c891311d6) (q (ReplayFast.packedGroup 6 0xac27f9ccdb13e613741fe8fef085a114c1e485db028228dc2d34f83885e10b43758f9d13760e142d381a51ff13d7e3bc856e99b73fbc217842d07fa27cc7ee8ebb203e27cc7ee8ebb1fde3d7c35f82f508720ff421683c90d2a04642d38f83070a0dec66d4f5f93e63f742e5843907fa3fbc216842b0a7a3aec7ef842f003e13741e486950d6640841f183a905ee0064114873b1fe61a4c51b87c10ede169c28583850a1a0ac40f58f8920463d7c7bb5023928225dc689892aa0431f3c7f883eaa03f09cc375501d8a16006280dc6b908b140665318f0ca02f178c4c84fdf834a3f7a7fec7790ee60c3c1868c8a9a4b34944c64fef93e63ff42a183fd09ba3fbc32b8bb2a02b1cb447f4ff1811e3ee478a4f658c8a216a5d9c3071ec90ff64f98ff10c962ecc7ce83fd003e3f9c47b81a50031404e29e8ada87fb2ecc7f8864b1f3a195c4f98adb0a860f9c1f6900b0ede0ff2808c5851299403e191832b0616038a806c34b13bd402e3b98c71061602127f3c01d09663f9a1dfc7c9077d2ece08c8bb2a013262428c8994a00f1dbc184830b19152ece4f98bb3003a10b47f34edd8f7e3b744c85005930a37644c14ffb82f205ec1944f99811a3e625d9c9f31ffa150c7f8865709ba0f9c7ec83fd17660c247fd5003929a03bc48d500187723d0a7ffcbbb0b4d3ff656d89f29ff73f142d34ff98a1200626c7c959135a363c4a24ff792a229544b14ff587720c927f8c1191fe13fce6ed8f591e263a4c4354f1585b63c527f8c9f309ba36dc22c801d1fcd37863e68de09fdf27cc7f6c4dd08b13fae2b88b490b4d3fa600c8017002a21a45cb885a9fcf2ecc2d34fdf811a06744fd85a69fbb27cc7d1c4dd08bd34fe17b8fb4976705bc0ce814a93e70f244f98bb31a7e192c32b8a371dee1684139837b0dce1d2c1584f659cce0ca269fc1191fc934e637483850b492ece69f8f651f4627cc32581191f3a0f242d08ab5029601ac69c8bb2956b2ad400a4db59fa23f7c22b4d3f9fba27cc7d18fe51b6a007400a85091a7d36d67b289f31f4636dc2d2814b00da01ac7498d789a7f36d469f84589fcb36dc2cf4fdd93e60b6c6da8fdc9fc719147f0cb9b12a134fe0378d3e9fbf01bc6bc4fdd85b632c469f4fdb93c63f142cf4c8d915e008464688649fb30ee45bdc30b16f53f2e4bb8941135226447e5892a9faf1b141b84fd5936226b450889449fa715dc2b7857d01d13a1e4a98e8712613f46268842d08ad3f3e1dc83289f9b0ac40384fcb88d6365a7e4c00110e93f1e7c9894d168a246a7c8c9671bb225924f9c9f31eca3cfc0a48f911f8b27ec216808893e73e8c1f68119011e27ca7e1c42b08fd3f064d88fbf8e4e26b27decfb90ebe1e243e74fbb86ba0c927dcc4d70a2d3ede3bf87729f6b1f2c3af4fb3912e1eda7d8c1eb04a93ebe05b8f9a9f53135c3af4fa180da01bc1e34f659eca3e8c00b8fa11f513eb60ff82b09f571d7c26b84589f533d944fd8f909f4f26ac4ab8cef135d3e962af847e9f4706940ce85a09f4318d47ce4f9f84ea07a27cec2db05a61b9a7cdc16b02953d960468f651f33023c1f64f978c3619ba7cac3c10f6d3e4e4a6851912953db62de89809ecb023c1868e0b070a3d9431586570d721aac7b64f918232167a7c7c9a3131a26844b98f8d88d628d27b2c1191ec93e2e20184010ebd3e261ac8e0e9f0f26bc6ec89aa9f0b3e043df4f83978e1efc3228f809ad735ac4d74f8193461c9c4d04f7f935e2e7c4d54f7d85f63dee3e7875e9ecb007c7b2859e9ef3178c4ca4f778bc626327bac5e3131d3dce31889f69ee3268c5cf89a0978f2f1c4d1861b13413dbe4d189a1142224f27b6c22d03d13dae4d88f69973e26b27b3c5bd0a653d9625184589ec7178c4c94f6186460ca41ae80e29ebf18543224f5d8f3e16f44ae43b7876e01c27adc4d708ad3d663bc85749eaf05040bb838e96e3005400c876f0eda1c94393886913b23d4c13980711d762dc2685cdfd0ed60f7c685483182f205ec2d4801500321dbc4188f57109a0bfc52a88ad064a0d641ab8e0310a20f6400a801913be27847ac483180d61dbc0bd816f071e09fc0368e73079216a400c876d0f3e1efc3e086ef0e4a177437284b500d6054c0368019002a00d441a836d028216842d489dd0b9a39cc53a88af07920fac1f787c10bce17a43df8b1d0f460a6c41885e31eb321843bc8f0c90631cc44de883107453d5e3b7834106492dc60a0876f0b4217747338b709eab1bec14d88249ea709cc3b6806d1e9d3d4627086e49e9f01c42558c949e9b0c1c3738707188a32067338c809e970b5c1f54f49833602ec0824f47938a25627a2c6971d493d0e104835706551ca610b87290cdd3d0617c86b304b921ee1e1887a9caf0c1c72b4f3f9c1627ec2d24f3d8ebe1d64164829d0d720bea79dcb430a66146c4c54f3980e20ee477d4bc983f62f2279bc6b91d1d3cd63b9830906160112799c771064d3cc631286890d261abc1144f2f8c4a1abc0fec1fd14013cb618583091e353cae2bd8e8c9e5315ec72680df0a8e13745f78d511e4f08141954e4d81be3932792c0f90aed3c8e31286af0d153c8616b82289e3f051c0514f1d89661b9278dc47b00893c6631886930e761cf400b4f1788f61a4a78ac2cd0ebd35565f787b8836306c46aa4f138e761cf459042a98ec2) (ReplayFast.packedGroup 6 0x21c44124f9f931e257c57e899096df260c4ae8afd1309117635b86571a221172596cf9f002d117632b864b15aa0ff422e8e9916960c1c21c86b908ae01b403784d70fc22cb47e2859f0bea2dbc3a18c9b010d2dbe3e78f3d1efa1d7c5b780869f8b42347ba907515fa422a596cf4f0e4a2cb43de47e1860e0e9c6fd87e096df0b2c0f4445d860e134422e8e670cae0e245c28bb302921a44139826f1f892b5656a86b115aa42a48528ff31b6e01b403784dd215615e43c1859f0b4a204464285ff00362dbc0478737215942c64a38a77129931d60478c74a1330bfc84c50af9f024172856c27d0dd142ae8248546a1471dbc3c290a305560c92854d0a508b5429e1ec8f84a14b1adc56a50a38ede1e1419350a1a0923cfc4fd909d811a3eba84cc34913c1415e8038982a08741ac4ca50078b7a26b26dac32906460d840714ad59b6a2b542e58ada95ab2b543558db5202613742d48ad50cae1a5435c8adb0a86401c4ab89b3208629544b450439fb23f3c1848892a00f16a475d904320ae401c7e750578b52401c19483930f46363a821d04305ee415a5d8cbb11cc5415e7ec83b91f9e0ac418480850112415c84e504393962d3c194832b0616410a84bc7251e8d36d656a86ab213236d484b8f8795a23e1a84bd09915aa36d43db909708aa354284bcfd10d72425a84fc5610ee5426656a8db50f621edc3258c6d09a2354280ac90b0ce136d656a86951b6a1aac35c90991f4e10e484f8f2b214232944a989ad135225d449f892907b20bfc6e38d811a26271470f8a670a224052850d0950e4e2714743509f9f4e4276743904b213733bc84a509995aa1ae43558db51f4e3f4484bcb2d209e2e7c84ac95520aa2502849c9af128628444d55091a07e40443939040a11f25241e7895aa11b1ef48458727135a263c0168982a11726c44c8802d1309421e2ee8fef8f7a1f047f787271f9942162828480a107271482d87be89130ee4244507d81760102825cf75209d402e4ac85bd12953f364a983cf12c93f1e5cd8fc69b6b2b5432b864b0d561ae46da845500463f3480590830dce414c84385a1004617fc84186e7209615847ec907ca1071ce47648017014635646b790551125402e7e68ad50c96008c7dc90849f9b2b543258db50046115435586571f72420c7e690450b4217dc3bd900a9f9b2044392874b1f9a28ac2d04fcd87723f32841c6b90d56022c11688110f9e420c39286e1211616842fb9010a1170514042830903d1421684290898f9e420a843d06d193a09b47ee50858e4a1ce40508b371ab1420e79e86e6a09b1c94808d04d166e40426dacad50c963f446da86e50dd61cdc4088276a1032cfc4264fcda08a04ec3708fcca0ff05a45dd507d98e238f442640238962008a174c26d05d20ac282ac2ff0696415283dc5e3129941e60b68bbaa0ef27144ab507592ba25ac016895ea0e7263c5a28928a0e304ec0384c4d82da3132821c34105fa0c24821506f88d633ca836c06b027e021c13e506b8b7a25f2834c411082a0d8c5dc4817902e07ca0b2c53702ca14ca833c0f108d902d605a8040a0cb0f2c4ae506386d6236a830c357064d417e37282d50dd541764e28950a09f2e6c4a9501b8dd2023c13e4fe5828a02127dec205064536a6192825106512c36150832895ab3f947de8ad5209e406c036806f09a2116c81285a5209220443db8a170bba32146d483931d923bf404785ff0af62e6c4ab894712363bbc0db8b0ca0b70f444a34fbd9fda3ef282cc41508220d644415057877209b414f8015014635647e7832b10a20bf41a090549f7b3ef46db88109fc7038406c83b900e23eb40424fbd9f7a3f9421c8695209e406c17c806d00de134422d90250b4a41242ee8c850a8e006c7648d790dd21844420827d011e17fc2bd804d1fc607ac1ab8254a097151c82484b120a6412c13680150146356442888931d1a32946c8505587b2277a829c63504ee1b9a7decfed1f79414631a82710dd53ef67f2904f203601b403784d108b640942d290491022321400d8ec90dd209f42a3808f05de3ef2822c13b028a4114038504fa08e3f92826c58512bd412e038827d01ae021a824c59f20761692823cdb70d7e1cd45af50459a420212821c861115a214442683cb13bd41064a98f7516ba259281fc9911fde298a81dc19f1f5d3f9681d8ad51fca177422d8a1718f93da64da8f688f8740d43e1503d957e0b7281dd037204940e61a58940a06f1a5421c85dd20531f04814903587b22562814c3d92051391609788df1c8a04aa816d02d206725644d98995125e0bfc1ec8ca513c140b68169031934a2e5c4d7502d994a379c816502f92aa2abc4c8502d9f9240b4814d02912a140b617f83d917f227145df8e1f1b02299c1ce8c1100722092815c957155e264a814cb9712a9409e4ac89ad19de26c266dccdb12a140966db845909ba167a4e5c96b13962652811c959079e25aa7f8c727166d3e1e4ab8969079e3e1a7f7c955079e259a56ac5cb15a93f7600a814a9b1f25644d9894512d60d2c1e58d8e99b70f2c4b149f39fee1e8c59c8be487fb336c35b83fd19b63fbc21789f31fba3aec2a18f831fbe3fc41f583a9060e40861ad83249fe33fc47fcc3071f6d3fce35b845899b73fbc1fe8f831fbe336c32b89f31fe627741da8ff915a20faa7fcc2d3059a))) (q (ReplayFast.packedGroup 6 0x11745d887a2a18f05a41fe90bf8b363aec843c3071c0940a68098ac11375404e0b483fd15aa137422b84dd0b3639cc8098ebb1ff2381418790b89ff30c3413783909fd342f4355830d10c221a4645885110ca186c837802082d3116c21681690b3d2ac64ac899513120bfc5584fbf8bea17dc00c4c85860e0e9c1ad82d587120b24208416982d20ff422d801d085a10bc86082d5190a1ac48434c858d6e1f347df845f00da32142d24fbfa1561e3c2d28c4d19090b560b490bf02d2116c21782d50f063ece18387728f0b2ee420942d582d21adc3c2845f00de116c21688110b4a10bc2158fb305aa1ddc2ba80e9060e3edc55042d58d7a17fc0478ff905a93ece0b486b708b61e1435e801f08be01bc1068c0c8f0b116c0b4842d102216940a0842f218210e422780710f0a15e43c485ff218e0bdc7d9478588b610b42d28141089e10bc0b490c107fa10e43c28fb38d621adc2ee86951f53315c3de8fbf19391e1603887cd1db60bdc53587850821344e7d487bc82d3116c0b4842d0b3d06a649e89731a26249a0b4c45b085a00740d481690b4a20447d9416988720ff422d81a9085a10bc86081690bba302e34a9028912f1054178801882d3114c00f801d085a1694642806b050605a4408889708721aac7f48019210e2dde35c86ab05e210543a38b7683532d2c0d44b978f7a1f04393872883c3399c1c441a988b610b421790c1102216942ee81e103521aac86481a90d661aac3a3814106da1774217842b003e00741fe84390d2a0c1c1c48b9700de12ec227820d04fe0b4443587e1181543461e889689817302c8678c9d0c2a31e432286f50de200a448a8995131214c455c50cf952a258a5cbc43900e2117c14f826b00322ecc2fa80c301be2e5a865c95f12ba396c48e41a9828206a41d387ce9ed317748624b7784560b720d4c3fd060e0e245bb84390d2a432c22786bf0f9e17743f38a9d03523dc47b489b10b7a182a866cb9f1345432e1838071053e1f3c24486be9f7f26d47df50c38f3a14ea5bbc4390cae114c2288fe900e20064135875683c3116c216842f218216940a088110bba0ff48618b770d660c1c0f090c987260e9c60550ad868e0d2c4994c0b8f8242b454a896a85ab006417d90c683c310bc1c481e105920b520f0c01f04fe0064863829d07121dbc0f08c0a96ef116c21685a5102210bc86090c30282177435f90c900323ee45bb50c988723fa4863844f05ea01c25bbc2ef16ed431e27d85090ebd43163e087bd0e523ea63938c9c85ab09ac16a8fa900e1430e0a085dd0872114c355845100e23fa400c82eb1f722dda860c8110046417c00c50bf8f8e1ec285ec64b0ee542ee5cf8940a173322c63750b7870e1baa3d2c7a50dd542d655f8f4e98270c3460950b386fa3baa23ac30d08e9411e49f872712812ec65e38de71f1e1ef43208645136a0b1c37e879d005223644c88bb112ed3fa62ee8fe8965b3ee45964fe98bea42327e5c59f0b4213440a080709f570f444b34f8590c22e7c4344f7d8d66411a7b2c30f0ee532a654a80a0983316140104c0b8a0a1424349472987a2259223ac27b0721116e56a83fd060e116c23a84dd0a863aec7338c19176511d622d8ad5060e11d43948c0b0a8215e43c787831b6e409419387731d3207746374c0b88ea1ac422d854701b23a3456a84750e5236dc22c90251bd232a46058c6e99531ddc2fa848101d215d2605c47508722b5422d8b4b0e523a341fe8547204a17746db888f0d7a038464f845900de204434a85ff011e142460581dd181a315c7b48fca98af258c1e88f8498171af418387731f6e1e147d58c0b05f51ca6183864b0cae11543b987851d0111d656a8b4b08b60c1c1fe84390e5215047f48db708b240946f48e9900de135c7b28c5708ea021c453827f07120e4c654447590222d2c1838631213e1dcc2c386790bfe023c8308f7d03f611d2830c307074e3e2262bc81118ae18b484f85fe9ecb177418386950d7e42cc5e3906103d607ec7b250618d7e1774193906104a62afc7bd50b3860e223c42d88610c2619140f5832907022afc37450ad8f4242a61e8903192c61bc44b34fe98cae37ae22a8bb28e532b545a5845b08721a542a38e8d0186036439486ab1b6e204435990471bd618c404388a701123fa26f5c6b30d2a3ff45cbcb97206226ca5cbcb97128a26544bd90ad125d2e5e46b8b9716e3249c4b9893d215a263246bc977132224ac85689408e53116c2a380d901c2030c7468ad516960ff421c86950e52235c26888110b3e17746f58087011221846378c8b16e21ef26f5cad508b61a5421c83fd16963a342a380e101b2030c39488d709a2167c2ee8de91772013435f881109ae0c1c0fd90a9111e17d42848deb153a0c8c1298f7a9bd71a5422e8393074e1ef43d08f810de2327654a896691af0c1c7338071071209bc139885b114e26d44344729860e1a54325865708aa1ae464e8e811cce0a1c1a0838904de09cc4498865006a024441a88a71fb6218c430885110d2177430d80471e0637146f5872911ae045a856c0ef1e0542a618381fb002e09d411082ef07120c7412a445b95b6116a84fd09f0b3d3e36432886100423e3443441238652048c191445d935a26544d88f8d12f5116e22e845a993716f44c24b2d802e2cb464d82cb0ebd41d63a18f7c9f8b) (q (ReplayFast.packedGroup 6 0x22644d6897513062dac8038b1d19fe1e8c30586f911fe06bc762409f8f821ef416385a91d761e8c3058287013d019e3e087bd058e332446c889d136225dc4c285bd11562c72032c06702d21a540328c0b0cfa3aec10586610c5218ac43088690e4e3aec10586610c5218ac43280210bc6373a3f0c18d0eca149480a41278e622f02032c06702d2302c3f089c10b42167c2a58065024d302e183801b0292278c06c85650b922e5e1058bb293831f842d0859f0a96193c5bb86610416080c34884a710c11f8618385c91d76399c10583290cc214fc3b687e080cb019c0b48e4d0d2a1ae40328977128224ac10c8f0103d61984314862b10d2278c06c856d8b922eca032c3070d2a28d46ec84610792019400d814913c638142b2406580ce05a472686b916ee19841058ebb0b42167c2a58141177215b418f832100c91f866058572891b381475d42e79782209c173445d85563aea093ceb10cc2082c1018691094e224a033c1270d7205a434a909307de0db47ea80671212235444c893f12ea26a44c19007163a0d2c5fe87a31a5a1bdc762816302be14d429d860f0a3a147c2468117125237ec0f5824104222702033c06713c6167c2d081410fc2082c1018071094e2144508886880cf3f5431c85a90f461e7c696829b00ce0f243df90050f82376439885e9121a23644bb8941137a0d2c10c833710421da458886fe80cf2dfc1d383070c72271c1c48149028216743f0845d0bb6080c25d827f0566021c21b8461146a243446c86ff17fa019a5bfc06f16fd1176314862b010e3082093c12708ba26ac4c3897913263d8c5aa445d8d2a1ae4093830702d211744f18edd172d3236314862b217a323222ec6950d72049c183845d02d216a43d183930ef62e5c2d48307003605242d381c309a6376a093c6b902d2049c4f1859f0b42193c0a0856d0cc22dde3b68c0b0aed15b6105820300e2128c25384cf010e41d2093c6b902d21a5409383070ee618a4315864d1ff6176c03785650292302c0228576824f013c3b6876f16ee19841018565024e3df22b2c5a709a6399c0e1cb85071e0b4c13f41278eda05240b7859d028e01c40e184d9024e159421b8087011241d2093c76d176210dc2b68127063e04b27bec5a906d63f543d18393064a05e403880e309a62a425cbcf7d1f1a26b449f89751352260c4b2898f06a2146458b8b97144a17cc58887bf0e5a23fc1cf87d10f413e366ec8977132225044b3846b06a2277c3b38cf29efb1dcc314862b07a222b276ec9e30eda19842cf85a10282082c1018071094e3e326f0c149138d376e733830704160ca433080c30c5218ac6ed83c9200a2aac76e4ddb970a05240108aab115d302e314862b00812dde3b6820b0cc12b561ad88da82d310bc3588168921f0ee415843fd8032051c2d3416982d20ff42e584dd1bc2117a1fec42f16ee05a46f083fd15aa3df426e8ddb085a169c0b78b49003a052c4878193026216a421c869508be14f42a186b3009e049c6058f77205a2c5481943fd9f4605a426e83fd1d76150c0f04fe994ee264a7d4cf77219d3e8e6f08fa302d13786355842e921f1de451d445793062d0c4c7442f885e05a426e845708bd1d2e3bb857688af10bc0b4874b08ae429432b801f085a277400e85d116ee169c0a5808b1bc2243c4e782a10f65378632b828509ba35443ab800e93db27b4680c95512a62bf44a34b2d9ff6176a580c9b1204637623a5c457214a10b45bb85a702d205bc2178b0088af195c2178b7702d213747e884570856169c0b7814700e21d2c1da8d010eaa1d1c59687568e9710bc0b484dd1fa22ddc2d3816f0bb5192e10c8936885f10bc5bb816909ba1adc6ed8ef31fe600746db85cb1d7617341fe84390d2a169c325874b029602340458fb90e863784848474b8e963ea20f0cbb3060e0a7c0f04fa99f3e178c7d4474b8f9a0bdc76d841508220d9c5dc464b885e1adc6db8b770b4e05a426e8ddb1de63a4c7f98ebb07fa26ec4e7905f203e1c9439b874b054200640c9901288b7186c338442f82d23aec2a185cd0a7a2ddc26e842f0c96376c22d842d1fd61afc1028bb2970325ac4d68afd13612cb6135901c8c9710bc0b485cb1d7614f45bb84dd07fa192c32b86b908a62b545c085a7203e05240a38fe90ede2ec413781e9211a08b43e7808f16592ec602280410ae12e062ce864f1ce615ba217c1690b962e0475d854309ba16a421c86951762116c2178bc708ba27cc7c7864503d62eca217c42f085a26ec80f904c976305a42e58b811d762ddc2d483fd08721a5422d842d085e169c35f8ff908ba1e7c7c786f11322178c5d88a629ff30bdc4e78c6d054241a25c0c1690b9614f42d483fd0d2a192c35c845315aa2e047fc845d1fd21dbc5a783889ff33aec375859d1ff238141c6830f216642f62f18020a11b0bdc76d82b09703114c35c8ebb0a7a137413782731fd239cc0a4886100422e044344fe99fd20c3c85e50378d6e117a814cedb0719404e80884150f16103a5bbc16916ee277481b90290b3613741fe845f0bba1aac5688fef076a2e125bbc16909ba40dc22f908d2052404c7df816909ba40dc2ed817b02ea01ac00f859b0bba0ff43558b8505062ddc7f741838306398a846c16909ba40dc81485dd08be10e4355908ca06f431c0b485cb2026114c81490369763) (ReplayFast.packedGroup 6 0x12ac26c85a70ebe1cdc87250e980e243a4875c1410b4d43a625886e10a2e3dea873c5dd190212ac44786e90e6e1ce42d390e58292051c53a8835216622b2640c307190201c2871c2b1081207ac0fc880b10c943861d782f504e6437e10282b09ce70c1c7338e72869f0d3c59450dd9956224c3198f1ca1b70524187860714a60e442fb8279002932ae31a830d195543661878606a1af0f4c7d350d5911e052444950d3a16a2bc448888dd11421c9439889bd13aa054c03885db1a42278c44950c980ca1afa863cebb1ded3eb61388faca17b308403850b5860e399c84450b39abe177c4389074a14b025c04c83f89f3716840768e970a9641147cd509b9dae425638287b69adf00546b750938c1618240098bc1108a144c22484c70c810ede8448ef1076d42466a887b6a11b2114289508987160e240a0902c9e3f357c7d34ebf95a225926a7c7051ff209cc1da89cf0812218431a830d03061f8478f838e9a5f17a42f389bd0ff61d346a78d0700b6001c69980cb1a5d1d363df8731137a2f044ea882705ca1d32699c1b71d5e183c2618ebe847f34cc3df82b9058608fa467c633119d41d62f385e9137a2754826c5c307421e8a10bc2170e623a92819c4cd0c8140b6139807097ff0e845ff87a29abf1bec6af8ebea03b00f401d8670a0271c147fc8273076a273c204885b0c6a0c34609818303a60e3c0ce80169ff3277477b46d98956138a171c2e30db12c562e08b1496cf1a5421c8b67085d3fce14f8b649fd72c742de8b6b06ea3b143d14fa7962e00c26a7c5e91a9d3e8e22486fb0c8120ce3ef883315e61ef43e0872b1c7e333c1ea83a29f1b2b443944be389da2f8a7c3c5e312713dfe59889b516722c4c51a88711bb20a5c26481671bfd109e278854f084e11c276ec2670da5384659c8ad713e9364607281149b1b0d441a989189a97254c39389549a2f252c59b895c93db0d045c58ca480cf2714680406580ce3df438a806513da189c330820b040627746bc8d8d095635424f6c9ed1a2d346e2f1895e9a2f019c38a80651f0d27b6033871500ca2b4435c8d0107b2426c48488d5113224fc4d4896505fe42b45ae89c50bba178c2f485e70e5a3b3468b87b70b420e4c09889ec9a2f27742e58287200a352c1b94b8f8412189c68d86609717036c195433588d60cd45c740679a2e1c0c31386b900ce3df4330820b040635e425584b300e22e2c4a1895711260c2c09f80d50ee6030407289ab0ef60bfc10c80f9125a0d2419d4b8b9efa345c38186270cc2082c03382030d7235e42558071096607ac34a8e1117161dec6c89055175e21426c8cbaf10c12e2e0f58d79096612ac0388e111716214417f83d9061604fc06a80c101ca03e4652833897170d2c6bc84ab00e212cc0f58e111b2221845df830b027e03545c54d919af212ac03884b303d636447084c2181c23082708c94912a624c44268eb1061604fc06a82190ee603043bd80f90482011c48d4dcf8c3e38426d5c2171b55345e033902700ce1ae434a8dce86df0e6c1ce836f1a2e333a6e7cdcf1f4d3ac61a589309b9f3a1c76e8f7f13520bfc1ec8dcf1bba1e826e7c9a9138a235448482ff1dba0d2c70f8e3f07b2360444c839d1d622bcc2e08dce9eff284484a4f7d8ca610ba76ec93f19de2502758c90911aa22644d486f705fe387c4e28e3f15e539ce1c786db0b49376e2cd85610a8919561d482a30711019e03286550e061c5c0338a8a9b9f1e7c7ea406786da373c2ee8bb301c2019a6e7c141060e3fec2d04c8d9d761682613c97b0c9b16f44b644ad80320e0c25685a680cb05a4032864d0c4e309a530c5dd173d19366e7864d0ee2019456886b916960ecc72b8323191a17742cd8a6114bd32363158629191a0224068836a991b215c2e785cb172a2ddc6464dcf82d20194613cc270cc1369e3e08f751adb376480b4409861e1022613cb4b04162772610cebb0a95159618381490aca278a605c5a10b3e0504253807095af16a424c859e8c0f05244f18e050716169c75d817b09a6176a032c60700ca189c0b48661041617743138a37079242d40a083b1170922ae1ac8f388c0f019431381d3030605a430389c1028e0c1c330820b040616842d38a151d7612ac2598e730bb6224c0d088aa938300546b6460780ca189c35c81690d2a19840f5820b04060c1c303877b1429181e183862703a6060c77b8607135a25144bd8a75028e08642d38f01095612cc4978071010a03ec455c1790181074e39c81d28c0f3bdc2d48307142a189c0c186390f3e1e8c14d83930fc2181c0a385a7170a0e3c25583e50dc2145c84447e19f3a309a303cebb0b521b0400c8015106220d401a8d2d17fa176c7a784bb0e4a1bfc3df884f07be2f02226c01916422b5a0c1c4b10e6e1b9204fc5a91d761e8c30582870305019603286b902d21a5422685dd1156181c48488d5113226b44ba809f0cf9181e3de87c1150a1c9c486889d12ee26444a08da708d61fcc3f08ae8889b01942ee86b902d21a5418389c11efe393429685dd0c721ef43e08cc9058e302c395872711aa22644d6893f12ea24a45b58ce706aa011c04f8d73089a152c47f80c30df2045c303879e9817177466488d9113a26c44bb809f0a8a152c2b080d90ee618a4315886893830194455c5dd06da019e3de87c11992019c163872b0e4e)))) (q (q (ReplayFast.packedGroup 6 0x224a0c2c5dd1522179c2f490d3095643542d3414580ca1a542c58145178e061448289a11f0225cc4d189a715ea28d46ec82c309e2239c2328807102a2bfc1ec82670df20a343d04185828a01945e386950b16061448a89ad136225ec7e0825395ea28d46ec82c309e2239c2328807102a2bfc1ec82670dea0a2c321418584a605140328185219108861d78205060e0c8a0c2cbc70bba1a5411086ef0f3e16a40c2872309aa167a0c2c6ef0f42190c14b81eb00de08c41b78bb31d02030c06f835709120612110cb670d2a088434a848912aa1fd434a8254830b3b8c0c2436f850e122412ac90d11b222744d489551abe21c42f385e91b8e2092110c5dd09120dbc75d8c8d13c6167c6058141028e21a403884a3002e0bbc110823103f6152c06180df009a09541a0835712ce177c0c2436f85ea0dba244c5dd0de2384470d87270e56242446a8c8312e90dbe03782870bba08c41d78205060e2ecc74082b10912030c06f834104c206143788b3915ae1b420c2c90d11b222744d48fab12ce24ac6af8a670e9a063c0c24253828a01945e386950b16094c44a890511a226847c089731346269c4c08af5146a376416184f108ca239c40388150b7a2c743d186f90dee0dbc24f8edc84a701940a28bc70d2a243c54088a511c224544d689b112f626244ac863d15ea28d46ec880b088e2c9437a825295032f1c5e18fa31502179c2f48dc71bf22c7402c890d11b226a437e8fc4921f05140328bc70d2a243c45288e1122a26b44d8897b131218f457a8a351bb2202c2238b250dea2d82487cbc31f460db46fc85bd163a016448688d9135225dc3d190b3088e243c86142538586072c2788dff04a635fa5e1c983130a23e44448f7e96c30b0c0e58dff11ce094e6a0816484a3022425b41458bba01940a286ef0e1231141288b61134e2c744c04251828a311438486ef04a6177403290c904621a541288b619d7632342cf816b156b36dc2a5425182a6386c67c8a810f421e7c1cd85e70bd216f42e08983118a23e47e2414584a61774032814519962ad41288ebb16c23232128cab504a6051466585dd00ca09442d08b618b3e12ac038813b027e0ba442d4251a19201944d38f6d1fee0d5c3d1839316c20c2c1284b619996216c0fd832b02f22d8255ac14502d2094c2ee90c904621a545e18ab519f326244bd89ad0c26202c31e8299088e256448a88e1114a1b042c585e70bd2358465e816519f135863b4851f1c72072c0e68ea50f761cc41bb83710fda05646b04bc39d7632342cf84ab0d22152a55ac14504a617748648bc3156a16842cf813f1de92ad634a8a81199617742f385e9156a16f47d88983118a23e444482e9216616842cf895d033a064c25583b915392ad634a8ccb1b8e1e8c3cf839305361bec55a8b6105d204ec2d042e98c6a060c1748016950325244a5900b12a62f7c54087a2978743241298145199617742d48bc30f460c2c1c982519b5212ac038817904a23fea6d4c30b0b4e02dc6d4425184a20c92665c01f0c663c425e1c2530b521e8c34a90c90f3e2a041ce86fb05360e4c2f385e9156a07ec1848ffb16c30c240fd8f60956b218401a883501223f12540c6fb1292252c43e88b911da254c22390b30a76243e0b18ec485d31ce4829414582d2094c2ee806521920bd448789a71eee179c0a2895111a2241444a806f050e393402682e90b5217047cd806314350ba61028b4f1fee07e41748357178505160328145134d243e035816904a6432434a890f150226b47bc8613168201bc1028e4d125e2ad4453830b01b23f64194896b20463bbc1c98b60968318cc25984371682325255ad0971a412a062ee8253121e05a486486951502167c25885a101da0bd4035806f1f36081433e87250e721b842a58e4d1fba0ac418e804d1fc643c412a4a818bba094c48790c90b5208145a78b7b0b520bd403581690d2a2d3c665863309663f9c21b8c6d0b4e325423090690e4a2a04876490f850e094c2ee90c904622dfc0a288a511c226b44bd898912b2184c40585a1026240d417f83770ed6073471c414596fe03b486482f500de081487985a10b3e05142588ec9156a145c136890f1ef543ce665900b1f622cfc6904ccb840a2d3c0fc8087199507e60fc8271056143c610787bf1d4a3f32877c6330966232a876c95314aa2592873c94914aa256a665c84d010a022401f804314aa09541ab80a084a7177403282530dde1c248638ccb0c7a269a665c6ef0f3e16a477b463d935a25ec665898884a71774864863d00ca094c87390c8a1d312ac44750e7934e177454890e11eda3ddc3d183931dee43a413d827910b605242d38a530c0e4396255817900e1094e2ee90c904a618f687090c684a71a541298975130626b480384470f4614cc29d83930186340c0f5863c9f6316f44574c738f7e0f241c84607861e181c639801484a743242ee90e11522094c77b4a918c6612cc0c181d307f9094e18386952192184c80e8a2f0bba4384548824f05f2094c8738fb109560c8c1c085a69f6301c4733817906552a4630990c90bba438487283570fce0e9c874827b21da12ac5488865007e010c7d8880aa1db0e9c1838d319a6201c2874c30719020e2425583c914361ba2872c6952192184c80e8a2f21c2439c13c827b0f9e1a548648613203a28bc2ee90e121d2) (q (ReplayFast.packedGroup 6 0x3564577880b05de0a647da803082c3184c0b0410f8e0a16a44ee810f0c121ef43e0850d0e4a34fc394410f8c2628bc80e8161018f33244ee82870b521b043cd87bd0f822a143988ad1211e00c45ae8d7f12ba02ee3fd8821021d00c6664894b128e33fc6f88030814b031c7b180c71356018c2ee87052192029407685a10b3e12ac258864f19421d1c82282e91382224c09f80bb00e215dc1368e76814b17744ee818512ae27142ee89dd0bd2179c2e7891111ba1c1439287bb0e6234843f6880f030a255c2c58d5110f60814568875712d2098413682ff06ee0dc4098839714a6169c09a89c109660294042418585ea1c1454883b504a9031e03280630bba07e4382816921921a540c289811eee25cc4d088d1120a22542ee854d202625442f3874d0b52277448782870c221d9430e861f0a6a14cc22183730f7e35fc0638cce86e71c143928f1d06e5243e2ee901312a215342e88b4120ba0dce4ee85e90bce1c1439287bb1a420dcc42d483395a2258a1b9c9dd0b9e234448288951aa208141858ad10646258c1a082ff057e3b0c6fe8372830b17740c281f98e0a05a42e585a10b3e1edc07687b10a9612ac3a38691208a0ed47d741858d2a1c140b481f91eea06143a642c18bc625ba0c2c70502d21a540c241f98bba1c1416085cb03f10b062ee8705106625d44c1844705821d9429985a903f10b062f484470bba353c4a9870510160b047c687be8583235448485dd0d821c943dd8ecf05660b0448780ed0b42167c25584b1208a028a487c1eb0b522774299853b1a421da4061837706e204c41c98a530b4e028c259808506160ca2419c1850e9b17742cf84ab0e0a4242217ca2f0c26202c57782991a0e043a0c2c1850bba184c0b0901d145e16a42e88b41085e1efc3368ea503220b0c2788457088e202c6f385330396390222bc9c5129510be4ee85a90e0a1b0439287bb09ea1cc469085e91b06277414385a90c264074517879b0fda1ff44028855021e22bc4ee82870b9e16a41188d51040a0c2c568832312ba0d041ae874d1a662482087c613088e2bbc299853b0e02147c02d85111d5e125c08780ca830b177430981610e0a25b40c281f98b3e12ac8484185929227744e28613203a28bc39887bb050e23d4118887b1b260d1c69741618e0a2a447fc83b505ea09cc0fc90e3081222ba0a2c16115cd049e5cf897680c7018c09380651ee21a540328f6b178e051448488d5113225d44d48b6b1666042c4198b12828b1a540328f6b178e1ef43e08a850e4e1cc448688d9113a25dc0c2810b8dfa190c04fc2970f41018e093806500c610bc7f04063885e018c0a281270d2a1ef43e082c708ae332404f890f11aa22644d68953131e2d743d78dc70fea339c47f802509e635f4537810b0ab9243e3098b670cf9027e66487bd0f820b1c04f4457885e049c03181452192115c8278c7d0f820f243de87250c262d9c795854b01c2412462284ab1f360ee464f8a9c88af33243de87c1058e1a5404fc45711aa226404f89ac88af1ef43e082c70c2628bc80e90351992027a0c2c1851b8910be0a2812721920194183828b121e115c75d806d0e0e12ac6f4842f0cfa223c74c88111bb6138c79581c118d61d243748d3907022a74506ca95115918f604d809511fa11ac24a442f885e36dc7048c4488af0a2c22b4063824e25ec31e894912ea23d446088850fea2a143e08dc700c617041ba463da1920514183828b1d76115c38384ab02d2223c74c867d0a8a2194319909e88af3aec85a8c8100e20e146108e73085d05160938065028a26ac4d28987193226cc34a89790c262a142238a0b1f46190414c86ef1222237445087bd0f821c9439883c91f4e43746f0896887bb2ccc3b28b10830b0f845e041458d82049c0328145030a238448a89ad134e25ec4c4863d12b2184c542880b05321f046bf882119fe1c020c2c145024e019422b81851212235444c89751306254c3fa87bd0f820b1c1ee90071cc61e8a22bc895120a23444b9898112a22d7467f8fea830b051409386950c26115c5428d5f145e21c480e87c1199206144a584898fea018a0c2c7c11abe184c0c28aee88af184c0a281270d2a25244b688f5118222145ae8fa31fd50516032814512f626244d3863d135a184c4058299122a238445286c1024e2a143de873119fe1c04427885317821fbc0098a0c828b4324145812700ca12240a289751306111c3de87c10e4a0f2465590b500da3d3c3198861200e436c22b4489912a241446889810f7a1f0439283c9195642d403684bb1e9e18cc42d90db1fd60fc44c64145824e432434a8613028a2a146af87c10f7a0b1c6648a2f203a12243f3895d16d6177c01844898d2a184c542880b0052357c5778871203a1f040c2c6fd1e3e3faa0a2c12712da23d446086130d2a21c45428c272125049e0328695028a26944d98127091226ba093c1850bba01940938ebb01da167c81284ab2179049e0a290c90bba06144878957136601944d289ab050e2c5448888dd1142049a487c28b218d06160a2818512ae261c4d9897900ca26944d5891111ba228434a836f8c263e8c5ef86fd024d06160a2898712f201944d289ab17f605144bc8065134a261c4d989ab0c261a547d18bdf0dfa0612145c70921c1049e2f385e91b8e018c57981270f7d0956139840903f2) (ReplayFast.packedGroup 6 0x31141e3820d145235e25c9cd2f0ae52c2e01886b70f2a1af4580c77706b631c4550864f0b4e167c0b78b7f188a08346658d79008a02dc7994aa18eee31c4585874b1fa6233c64c85a1016a12ac5bf85db02f6319a418c0310d6e1af44b98f6d15423ddc4184aa1806215347fb893d12a2364c6914795a04e1e543a7816900621f343c486b71a4215142d489f28f8740fc39390108f2b00c458087c312a626b482587770af21e541a0835b154225946bb89288f872c040188695172626c47e08d2b1ef21f0a695cef317f7118451a4b938d2a00c435e8b01172640bc01886b7215e1c9c7084b938eee15e47798461146a2af45fd4b0180621adc58089a11352260c6fc89ac96032e4c5808d2180621adc4104b9380621af45c98959131225ec6908f7916aa2652690c9451b2630bc4974b9380621adc857869500621af4690869500621adc35e8b931aca153469f8955128234ac6c9c3d91c7535964c28981199e38425c9cd65172633e416087bc97272e4c4c68f7716a92e4e5c989911aff178c5aa4b938de21c9c5c990430f3d35964be8ccf0b0935866678b3697f72fec4aa4d4f803a03fa69fc447136934e61ec894a9a5f15bc3278c989a4324d4508897699ff1c9c4c84cf98e4e25da667c727130932662cf8df70b4d320e39082010cc1309e28184b694bb29743db4c2193522fee4b388c712812f0e0db892a971f0d1c4b34b6792963e4c29a4b61855605b40384b57899240ca5a0c357171d2c460cb81a102592bfe1ab81fb06552b9e1ab8ff495af12ac7a84a81918e26aa0c1c627030528be26985a6921f16847d7854a914731140c14893802e006442d4885906225ca246c59b091915965bf8564866719c4199876a9067326c4d84831934226045aa898c904327cc8058f6d19361bc43f18df912b91fee02382e48fd3005c41847d38c6612cc860475782921fa4204475580d630823a6c76f06491d264bd8c2721cd1d1e3b780db1f751b664ca904312be29544a646d3932a25346ba895e8c9303e40204443a092152a220c2d103be08ba217c1a30bfd109e21c864886e70d5c1de85cb13ba1744102900e85d3386475d429984f607a20b9c17102e60c92147c91b123a295449742678ebe359437442638a3e032a129c7cb0f7210640df8a8282c31c1c87440c7861a0e3a05dc2c90ebd0296169838a80cf311439c8cb080cb3b6c1f1841480c72d5c7b2403180c600c403289af1356376456890d080cb019401880632192019c2ee8f710bba1a5405280bb142e3fba05dc5dd01761f4c7f740bb978e16a42e789dd050e02ea052c695014a172c14c8e6a814b2f1c05285dd084e17740638b9f06e5031e0938974814b162c2d485cf13ba0a1c0b040678062018c86480650d2a031c03390af0d2a0db44d189731f0226844828bc70b162bd451a8b9f1bb20b0c278846511ce201c40a859f15fe1264133828f0d99019e34a80652192018c01880c705d2019c131895280cf00c4174869500ca018c5e380a5085e1c9c1298a1700cd094e2c5872704a62e7a217c03105d21a5403290c900c6031c4aa82638b420fa4098874f1b661eda052c03105d21a5403290c900c6031c4bb8263014a2e7a131c03112ee0ba40318a17211e3762052c9770e4e25244608885178e167c24c80a504c61b4a213cf8d0f810dce4c28aef0dde2d2a174c0630d2a01948648031018e0fa414cc74f1695094e12988f902cb111c6f340c7978e162c2d485cf13ba172c1438161215e02ee3cd82310b16059480e80c719922e7c3e08a8512ee26144aa80bb1afd059611888d5113225d44c18447101614ec29981eb1c72030c3b48d511f1a0cac0e58ad11f220d0415f40c7945e40740528165088e202c6f38533018e407451789550bce17a46b04161978e0db40b0890513423e044b989a30f7e3e5c3368b9f0bce0b0c23288e703f3201c40a818584ce2bfa0b0c1f902c22e7c4bb8185130907e64ba8983030b111c405853b03d6030c5d94161945e4074052816102cb261447c80c682c3111c405853b03d6043e0618e56818f1c9c12940a591ea25dc4b68dd9146a2bd42f185e70bd22c9416187fd17822bcc41e8471084e11040b2403180c60294018810f02c21c140b480c706e61c140638ed8821f432401880a500c6043c0b0c95716ba228a087c1851ff100c6052806321920194087803103f21c140b480c7213601b403784ab0db23a64447874910b618cc7a740c793ba16642cd829880631a54063803105d20582018c695018e1c140b48031142e1edc3d8854b0eaa05dc36c8071076a31f2018c4430d2a031c382816906e61c14018894b16ba3e544ae40318e0a1ef439286c10e8e31d401884b11dfa1ba415087b680631ef4398872519922a143e08613203a1e6c018851702fe26f43fd8821085e423c17c8fb48e8f17d42fb803088871a5406382e98e0a05a43de87c10e4a0f2417483b706e712ac27187550f610ba63b886e706fa1eda063c70513ba172c2cc859b05321ef43e0872515a2232c7e68611145e40740634299876a09cc80f8771071d043e052806321920194087901303f325445ae8832821f043c6a7816192a62d7475f410f8d2a07e408787bd0e4a058407687050b42167c25584b1208a00c412acb9b129500c628b87c10f7a1cc43928a850c2640745178b9b1292))) (q (ReplayFast.packedGroup 6 0x3a04192820b01b601c2797c66102d21972794ca7712c93c7e702827e9e3b1adc6ce4f118366182a785c4b307f93c0625986ec9df31f1c73585cf0ba23b5c54187b29deb12c439b8c6b13fe0222771ca9512bd3b763e087bd07921c946554ed9896243ac4514ecb814229dc7864ebf896609ec0424ea792fa3a1653b895c9cff03cc8334d219a4240aa559c5bd156600b26cec6271b3934860a585dd209e348471e814a96c31adc5b04e7d8c76052a73bcb45124d34d669a876a9ce703bc48f4c318f9a0d9417c8c530bfe06946184e638ec22f865f0875a9cbb005400c801710c93916153875e866b1a7419a4e2f803638ba720c6a91e0138663bc8e189bef0eec6fb4e3b86ba3ca22cac51b0b29325e0088c9686eb33241ba4d439992398a668c72b19a10fc61f88d428c0f05243034e3981323972717cecb02a10b9e04c82e685ab0f8c16a41c3860e070a70ccb211e1538060378ea69bfb086473f4df780d638026f4c69710e130f61838c3c990b0f8c64241e180de07826f0c5432141376e3bb8fd29b67007c797406780d6019a6d4c14120d9325e1578ef8990718d464b4be38c56320a25ec4bd17c535fe2828fa499d7023c6754d778a863a1247dc62511f535d61bf90789ac3064c83f4cb7832632da4e4c42d1391004615780109aa7025c04c83fa9a7b1c2c69e41838e06060a680c4350c6d0fa64b3895f0bc62e7c4b2414b82961f1c51483e90b9e17444ee8a830f6630861538c1b9aa61d8a1f4c7c707d12ac64a68f931c5e246a160cc1b12f9052e160835b02950dbe30d86a116c5052e514814b05822d84680836118420dba160c2c10eee28a43c987cd15610bb63e1820904be096c176822e9563052c5148b611562409a677c8c712892ac6514814b16c23404514814b16c235842de8ab11452052c1608c0f0afa2d84610c04d1a5633bc6104d619296260c6b0895c9acb252c4c1897d1242192c077833e9a7f27144a64d35969e279a597c525165d1f0e1018e7c858328a40a587c306b62864160876d19322a2c2ed84dd0cb534ae104835f1cfa332e12f825b05de08ba5c9c1eb06551f0e8208a2902961f0c5b0c6270e06196c32e8fd10416080c6bc4b2d84062802550d05f023a1baa0e2c6290cb5065e0be81970389141e832895d12420d144ae8d7512410dbe4d6905721d9052e1b7814b0a0e3f345318795131d141e0a587950a0d272e0718325064e3e845b04831855601c2283c36f13962a841b7c14b05831f345148a1906b61ddc3cc85a10b3e160c16083b90956135426784a30eb21d8c167874281c702dc0b580e285831d340908faf033a104a0a5c14b0f9a0b042d48ab085830b043bb8b9305822dfc0a587cd1c561e341b7894b12b225444a48ea317be25543778ccb0eee31c4426830b064a1dcc05a87890a0d0dbe0a587cd0b520dbc7fb89a686df052c3e682c10afa16a41b788a511c224544b5897b125e0d14288c1b707b22ca41fc8d2d0c1e1ebc4e28395072e0aec288882486df052c3e688310b5229541b749e785fa1da44f3832486df220447888bd12b61a641b7483182961f342d4898914aa2572160c14b0f9a42c40a587cd0581052e2d48a29029620c4558d0ed135920c62d48ab110621ddc3c8857d16fe34ac4a5895912a225247518bdf12aa1bbc665835f128e2dfc5518c710e4a08344268759061613645964d2b86be34ac697c9451b2624ba695ca551266364c48e4ab18f261ddc418d0b10583410469582c1134e184c55842c1858220c41cc8e249a5725f453c895c82970d6c514814b05f22d9656a8d350bb52b562708d2a829728a43c9876f16ca32642ed84e109a613642d387590ec60b3c3a1808d1f5e052c00d8ad496cb28a45b282f906ca34bc69ac17b02ea1062697cc450bb634ae26c876296cb28a41ad8b650f3132661dd81790e992d965148a190eee1dbc3b6835b16fe160c79c806d0e0e134c56b8d790dd61c9400d8b651b6a0e4c64c845699871a8449e4c998b0a38944ca4b0192a22abc4c64a298062085c449c7c710f6277477247958eee16842cf864f1fa51d2e16b822e8a0f18d464c874b10ae141c80d47898c9e1d2a2fdc62b0bf50dbe1ec836f0f811dfe15282a706510f1e00a8892842f00c410b83c71a56412a1e3c2170f2a00c435e86b71452412a10bc031042e25641e38d2b1a690f1e10b80310d6e269c30987950d7a1dfc5588777078d1dfe01886b70f2a1af45808ab0842f00c410b8d2b0f121af435b90b1009e292c3bf893912be3724491477f87b21dfc499891905fe31944f0477f87b242643bf4a4b81be0d842bf8e448f1300c410b8d2b0d7a1adc3e68a4b12a224f44c68789124e0f6484c4a4b8062085c6958cc314962522695c7770af22e4a661c61300621af4661894d08d6348e6798930998700c43e682170d7a1e2455789391b26248a3c4ccc301be15fc74690a31d751dfe463891c842f00c410b877f0f121f345c98aa19a422a84160c95b05822d72550c83107320f3c5318e2512f920c64ae8d7f12bd085e01888311542085c690c94d129635fc4a44217842e292e1608b9a842f184c35e869514962ccc6e387f50f5e085c585caaf1271085e309901d042e33cc235846911fa2092550c0310d6e1e5435e8a298eee2c2c1e3cb930f1e1ddc6388aa10c9e169c2cf816f16fe) (q (ReplayFast.packedGroup 6 0x10c40224a2d9416018a4e1c4791385282e18389f693fb26147598990936b006400b8756912f18bc318875691071a3c4fe868890cb140c27f868890c333e44ba47a58c361b3a3cac30f15191e3e5648973198626823c4c76f0eda09e44ec4565954602822b1c7030c4e074a20bc17108311006026825e85bb099c32d82d589aa01c2133c65f055a196a0a5c127028e436423a8084824f022c0468f0a81ef038c194406384ce03dc031814b0bba158c3bb87cd15a229cc617878905ba338c82790af190a049c75189551b262502133c56301ee018c0a585f70bea1ddc16a87cd14e630bc1ad8c7114322af42af838104ce1dc418580870966233c82f84df206d099e63588db0e720bc404380d5188a327c13382d3082d0e066ac8d6f1c06364c05142dd935a34bc4ac42d580c62d820f1c2d90dd90196667898280c703dc2b18a2d0aca10042ee87cd185e17dc3bb878900c603fc2fa81e304563e147df83e305e22afc16e8e6305aa220c03284e117990b561f1877705aa0df41c384110b4a1e3c327857485ab1ddc03187730702245c3c782d483c70c3400b877307c60bc413a81e320791e2607b8563095b1ddc437444d913a23644868824886722544688905104910062b18c3101ee1e545bf85650eee10040318433061a1dcc0ee8c0c88671f3461787770eae10cc3b9844d07ca0f8c256444d8eee1d5c3e68a0b110603fc3c485770b4e11dc6ba8896880303dc3e68c2f0f2a1ddc35b879316ee10041f283e315aa11342ed8ac721d51d5e02280410aed15966188a2d0ac603dc3d287570aca26d43bb8cd7115e2144432885b10c2111c60681eb1ae126d62fb85f521b60f8c00a475781ee1ddc4da8cd701ee1d5c255870719962a4402247a58f4a03da3abc0f70eae1e52618cad10ac528b607b8a2d0ac529ce1b28a7297cf0f8c13c838c96ef03dc3bb809316fe436450580ff0f1215dc2d38045028210cc21585db09c2196a505c08d0116051c04283fd04fe134c81449b5a1b605241f283e314a611323abc5db0282169c3c484b300811c4e4ac8cef12d5158e2b18e7c8c6f26b44d38613141515f6183877319ae01140a487570bee3a0c00a80c1063a0292049c62b01250296052838e8acb18cc2598fbf0e7239222b1cef90e2615f407b85630eee0c1c3b985651ed203dc3bb8063060e1dcc77c879508be2dfc219863703ba079c5f38c810f1a1e3c27084d9086b1d8c3ac82cf05f510ce21a8433199515967b4862b0c5203dc2b2804516ed1c4e07b8777060e1e9466b8c6b1a6217742fa85f718622a544b2895b12c622b40508bdf1d9209e437784091ee21ba22bec0f70ac61ddc18387730c223be42be83610f2e1a5435b8d9917022dbc3898c571d0a111c77a89b513513bd662b8e8517be3e8c37886fd113a23644868f8c9d0b25d467c8aa29b330c1c66b8c6b1a62236c06890b898632a544ae45638d7a30c407b8777060e26fc1af8adf0ee6158c0318be703f618dc21a84331ed2332a6c8c7a30f4220cc3788f6c9997376c2d34563809a0c1c6388c6b199634c42ee85f50bee158c54a8307115a02840a480c104f23d32505c699141534c61838c6b18e21dcc3ab8ef5010e02142264d2b85de097266bc30d1b31321648f892b1d46249a618c0f70d7a2b7c0268d2a88bf15bc2b9864f08bd1e963bb86271e3a1c0c7e881d30f4a169c2d28fbf15b52e361b08da296cb0ce45df905a95bf0da46d14a4d8d7634aa2b2c0f70aca1e524e6c5a7171a16823a1cd910aed1c4e4b289331422259a22fc0e90b4d0efe26f845e81ef1c4c4c7897d01ee1df469083bf131a2b444ca89cd181a05843a18f7b00423fcc1068709139d273674289908e872b443e682f90d7a0d946188b6513c603b4010863514990efe38980f70efa34841df8c0d074e0d6c101820b0d6e1f344378c850eda1d0c0e18f2902921c5c01084510cb51d0e105820303063c743818f0d1f0634c4042471381ee1df46908307074e1f346428c0d0e261d0c56f89cd1fe51d0e18383a7181a1d0c7f98adf94ca0e22526cad10f9a0be435e836518622d9476c8ef700de1c2466b474395a21f3417c86bd06ca30c43c98b650ede3bdc0378709075242243ad83c90e4a2932389c0f70efa348460683a70406082c35b886f0f9a1db4642871303863ca40a4871715be196c3ac845101121d0a389c6b71e3a1c0c7c18f5b0e261d627cfcce50ec53a163788fae81ef3a147cf8e8512be224c4ca80f71f4d3ed683a8a949f4f263c4c6897d119223f44468fa71f5f2f7c4b74fa78df61bf47c6c3d10f7e2a547bfc73120e903de742877d1a42224c18386270d6e060c78e870302c23dfc7b2865d1e1a051c7c180211a6203dc18f8f8c9f0711447c190b49f4b3dd454a4d0194ee25aa1c0c3810b4a34043b94f9b86061f627a6c321071d0586183863504f63dfc7a68737002e051c1c781611ccd3e560618aaa8eaf05243ab8f710b4d34c60a48307011a03dc7c683210812311c6984f8d82920304644860681ef034407b80c09eff1ce413c8f4c9d97021c04480851d953dee7f9820d055610227b8c4ab1ccd34c60a483071dee43642d38379095634c214cc627060e080c14c4f6580d6082c5014f299cce01c40a081c29d0b3a1479485e314ee2d544ad4f6186c23ce27a8c6bb06be3a3a79cc3071cce) (ReplayFast.packedGroup 6 0x24923a1c6b1171a319481984090e862eb44bf4743836e2eb454a89971276183c2ee81b70eea25c402386a7088e1d0c249474992d62eb44cf434f8d621dd450c840914da2e3445d8083069e141c14789f3122a2294470894512d625641a185110e91141e358877515ca18b46388a2d00890f364ae8a5512950d3e35887751432020c5368b8d20163d842838989125e25144b583cd11c2229448a834f17fa0e545338d8a8a0f16f42834a6d94da020c2048c810d621dd450c8cb5152a39aa82bc98116722612735c96b12c625744af895b088e00b2640c3070f8e39ac1d987b315063fec0b78c8094db1ac43ba8a1914da0d8458f905694db1ac43ba8a190b0629b482bce150db1406e1c78389033a391a600cc01203625f2815c72521053d861ec905a9e77265c4cf86f11335318e631898a9c47394429b8b0992f6111c4d34add92de111c79d44e787a22582204c77509ce3e0c35884090f86189400f82031a221d1471187910e061c9438b902b14060d841848ffb0cbe28645848add01c61ef4782c5dd0b4632d241bc8371a6d388e67a8a009613150456ecbb32105139e27386250d62102410183091ea21dd456e801f1432280467a84f908fe1cec15444e78812080c35887c30c4a280c184801f0f1a3fec27380e10a8d139e3128a008813419c711847b20ce388c2158b990eea41c431286b10cb61d1465782290dde1f1c230907f1432139c6e5836118ea2c242048f0520da2652782cb1d1e092c265848ed29c47189435887751f06415c71144e7a0e21dd4358906720fe160c00e862514322e6432d8e230e2e1d147b08caf0452022c63a84e7196a31f2600d01b180141fe83890670c4a1ac47b28775143223ec22980710cb6316c07087550af21e342a58cb500223f9c63e5071a0ce1894358877514322c6c45d8e23085611e432d8a8b20e21d546728acf05521c94119507992462d444af5071a0ce1dd43588b1b0f2222ec54f8582986b2a8c4b04b09986a25fc492901b161141b649789890a322c22567cb77159d388e3128e231f050d3e497894512d60d3c4ac5069811e0bea833c6b10c4a1dd45168a90a0cb022c114505797b61d1410e50499fda1522822c6bd137d13063cf87a3098205647625041834615ba81bc5750ade068c81b503da07a37d281fc5a91cdd09be186826e9f7b3ef40384ded8af21ddc6f68a04a07b02340d18a9395263bca81bcdf501fe151c00e85d308b13c4650290850ae9034e2bf80d28b6316c478850339866267c2d58988a05f188c3b54eed80223bb2815c865096d078e42081e2a04f13842eb501b8a3614644c5501387723c9c038500f803a0412803c1a107d90f3617083cd1b793fde0f58aa10c2219127cfc35b194d3ae607083610afe3ae409742cf89fa023c1678ce50eb113f627e8f9e9feb0ef43e487b29fd703e47838f1b10d52c7e3ba8b1e9fcf0c1c1928e8101c20ab4038490783ca1dc448386e709aa1bb27f1c6271a52198410582031af2134c0384fe18c4a31427eecf29130d3f661a2892c98971c24625875a9fa7082c32e4fcd8d5e0872434c019002a005c4344fc592660d5448e4f358c4a3cd27dfc76d1e5d36d67fd8db49f5f10c423f49cd828e27327d3c7190eb93e0e31286ab0d1126d600a89b49def077c1144ad78432090a3f4c14b14ea1dbc3b689d904e63bdc3f48ad70bb53dc60eb822e9ab71fac57987d91ab603c46f94f698c62236a7adc29f04fd3d36104835d0645356e5e089d101e2356a6a4c63104463522794c979088e2692657c625195d374e10283289657280c10380708bcb17945954b87872a2752273c431170d04262de851916d62aac6d08d1f1ba6182430584e7021139fe28c876b0c3e368473f8d1e83030ee42084109830204240dc4f1f9c9225d4785c6a313413c164a5850713113be6230868c9deb04544724e999d32169a764d07119193a6627f8431139939c61018e708f2b18543ca8e9904c2126436844c98992130c3044eb3936218544d34ea38c5e18c40434e85945e431a741c97b132a29fc4d34b0d823a2c3268ac20b1a2939f631382668e87118424587429ccb0bd4102825e840318ac100865c9c931a5c34e89729b33037c1954d758c5e18c404246538ca605a24e1c62f1386006259ac1bd166935c64d789a50de226ca698c6a30d4a24d2697c1b507ed33e61838bb3075e0a7c1c74cef886231a2667cf3f1d2d034e069854885d315fc74680df06c20ba42bf8361137205a43cb4ccb9b6e1ba46db84870dd9330e1af8220945b0c2c4fb47418e823992506cf0511b5157e3a086ec8107018c2048a2d0c5e18c43168083028e069464f408380c61ac43ba8a1900c61ac4516862d0c621dc420485dd0eea28340a48ccb011e1cf463a80a50abe1a340418cc28abf15ac2af80c1063a1e5a506c6310c5e2832665c3eb1729330e1688794993f022c042830f1729321656e801699033fcc1c74c3187a225aa5e6c5050a121a225cacf1f07212dde16782cb0d1528be13987090dcd128e23f86888813018c3ba86b11df228b4318862d008605244f18a2f0b4e2dfc04784a30811010e44b8042945f052451789e28813176c13f817b081109be137838e96c3023c564c08d07d528be5178b94958f34044ca40438c5e18c40218021008a178c55f868c9523010c022868e951b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36418a862f0c62229a18ac775062a1dca18ecf7104bd0aa6731831d0551010607d80f9190a010244bc7790d123c9444b4859959e2ddc39e8be08ad71de42b581a3110520e60648534906f094428848058eee2dca3cac30914723c6c820412f8af20d8475c80df094604ac09787c91c691e3607d8f128db31dbc3b683571d1d1b4e3b780e11cd11b1e1de87151c4d17ee26e83291ff6150c2eb459594c625322b6c4530a96004433045578d4a2cc2110c3570441112e28d8e530f3e14cc14d816309961f7c02e8805107221542ab80cb001202ac443844a8aaf146c29984cb088e1bfc06580ab01521dac36385948a0f002405485951bc613b627684a089832ebc2fd8fb31916114c7f18d6289471ddc2bf8eb905d2393474684dd0bb10c7628b806f05f504d6183801b01b20c742a4854710e6137403585d880871ac43ba8a1908120944010835f0f360d3c021813509460f343cd84c11e761e7a260c5e1167232721e6c963175a265a18ecf7b16f504d6505862d060e3dcc3cd813507920f448548fab12c60c7486c90bf0f2904d631787c10f7e177439290250f1a03647bd856d1d2d010e12884090d621dd450c879f13e61bbc572862d0e6a141c21886e480431ac43ba8a19163e010c2ab8021098217844b08837129d008636c86d30d621dd450c8251163e0084204855700862e341e68859161226c47a388e1122a179c2f4872d137a04d429d4863872e2e1a09ac80d125e256481188e1114a162c06280c9026a14cc3b48d4104ca0dda42cc5570db21b4c35887751432094420489f28da71ac43ba86d2906f094452a43cd879a262236cc557163e010c3588775143200842f186d88aaf010c0108b1f04a2102404184a306221e7c260c5e1133d0c462f08f3a80870084358877504a22864021831112ba25f45c68b511241128e3168a0a88f32f0c4b343118d621dd450c840904a200840218311131a11e40418adc88f3257c5ae894c86231ac43ba8a19081209440108b8d062211e4223896316a2249a23cc95b16a2247a188c5330a361f0463e808309cd010e2048b1f00420944021898916122d0a021c6b10eea286420482510042010c4f98ae508c20c445ae8da112b90c462a68f930aad010e358877504a2102401087a307260c442a6830701060c942fc80c301b6034402184791556415a23ccae50e6a320c5468c948623153401085831b95008675a804d0d620c445e48e651b9615e43ba8b1f04a2286423c85dd196a3de475d85e312be2954010894c88f31ac43ba8a191b963ad42bc8ee3009a0c447328c7d14c611e42738ebb07a2282c18e862d0292333a188cdcb0af23ad4358877514320c4425144b98b1e16441ba84c0894732d473584a3175a257a251ccb508f329dc2908b4512390c466e586b10eea102450c831108f21c94251862f13ee0c1c84144a391be15e425186311831128e46f8775094511e646f877508f21e34251c4b9152111e62bc8775003e18bc634868b085611e43aa90650bfe27dc1838ffe8623102446f8dcb0af21ac43ba831119de1e3443284a28f1b18c46ba8ea301123b02188c4091b961ac43ba8a190e4a0c4446f8aa306390c462bc9010855726542d7898a84a31ac43ba8a1904a20d7c4df8b1f05562b7c2bc9033009a020c5e4900b06222e6a369cae508f6141a188d033010616a42ee85a11396376c1858f1a85571dd4128835f163e1ac450c8ac704a21dd435889bf055615fc50c82e18b7a3a9a155c6b10eea2864128835f163e0aac170835f0b52330c0268bc9062229dc4b585af12c2278c18e44eb8b5224bc2d789251816278c43143118b5226542d7898b0043302c4f1802085c31ac43ba8a1904a23d843ba86b106be2c7c50c82e1062229dc4914311868a29dc36942e192be2abc4a342ab8d621dd450c825106be2c7c2ee8c89152e25ac2de895d009a2f2463e85f9060e27dc31784eb18dd09462d48a6d145a1ac43ba8a1904a20b844b582ab07a234da170c5a914da09442d782e10d621dd450c83110a8e151425c80d90efe141c85c8fdb1bc11dfe3178d8a89730c247b9448794ee2582170c5a914da09443588775055722ec45f8bcf01b23dcc64542518d621dd450c85a914da28b42bc82ab04a220dc5bd857905c2257c2f18c7d063b0c1c4fb8f730c5e22b2170c57f18ca17042bc83d114ee23f4464888d127232fc3e082e31b7a0b8483a425194da15e435887750b5228b42048251003e18bc71b842b0a960c6c3b94311996a39aa128c5a9062218b4318820d00de11642a580d9114e31bc12888588623336466f81d7054a0ab45f88e36855729b42bc84090d621dd4188878d063a0c8418b82ab11b63da466f801f19b10c76536840906221e3446f85790d621dd450c831d0c5e18c4765431d8d621dd42d48a6d06221e3420488df063a0c643b9431d864e3ccc184854b1c6e10ac548431188121ac43ba8a190f260c7418884b90efe27a4243801f1b1710ac71b477f9b1601bc3bf8c1a897312e45364e6b89ce1f026c5c43509ae306c7498b7705f529b62d4834f145b1f1c7724743938a253a288ca6d069e2c7c1a084091902224c3588b8d0eea28646c58a2d175a23344488901129e14444b8434f94da0d3c81984090d621dd450c87431b17258c4ae89610a362d1c4ad47438d622e343a18a2d975a) (ReplayFast.packedGroup 6 0x11b43fb43c78032005c00a8835006a1efc3e08a670e6217a43fb418d8702270401f8d6f0d3e006400b8015106a024401a834b043211b40c6876705fe0c0c1808b63109a1cc48308e03078e1f643fb83e101d60cf21e3c18d0702270401f8d6f04321a7c3b3867106fb119472e418d8702270401f8d6f0d3e0864236834b031a006400b8015106a024401a876b201a387c309861f0c3a0f7c1e3837d0fee0f743ec446d950a1cbc278867287bb3c3401f8d6f0702270400c8015002e40341ec884d079208641a5833b008a2c840738e03158615ec3b788bb176212342fe437d9c3e373c6ab87f6831b06343b783810cca006400b801506fa1ef43e083c90ef62e6c3f4884c86fb0e044e0803f1ade09f63b487650d3e2d8c3dd900c831b1d941c089c1007e35bc34f8019002e005441a809104fa3c346ab85250a4606342f9854f202906361c08015002e006413e8f0d0a4614944e0803f1ade355c3b2883501221f0472e869f08d61fcc338818d121509f61c089c1007e35bc1ee886907de199400b8019002a011441a8091006a2c8456187571cba380c2ee85fd008e0d543de87c100621c9439883c91ae6248c14388ef078e3124313870300e21b9c3b98da904fa0df45c243dd807e35bc1c089c1066b1a7c508404b84320d2c34f866f0ece0cec19b818d0c3a19cc6dd833501de03c423689d1009636aa1dbc6af0c4a1a3a1a7c017002a0c1c5ca814d00d60ec460f403f869e028454a834f07ba11cc39283810142006400b8015007e02042ee85e30bc21eec786884b1416386401883eb136a028c57e876d10d21c1437286e709560edc13e811d053a0962239c725070227040508019002e005453a87cf195217742f185e10f763c344258e1900620fac4da80a3068e2bf43b68e6110d20e64625847310990f762b2834f8032005c00a834f0bba178c2f08f0d109626d43bc8916869f006400b801509d62134604885b060e0e9c1ee87ab14ea0d5c3e0834f0792329c0e08a9c89d70e0400a8019002e0d5c01f8081138a0f645cd8aaf0e4a290c2ee8f0d109638640188a3087bb0e044e080150032005c3d58a7506ae08c401f8e5d07ba21344e283d917362abc506872509d6290c50585dd1e1a21a41e3884b1c322d047be82ec87bb397400a8019002e1eac53a83811382302483083dd10b528364e28b9b155e1c9439385dd1e1a38640514917870200c417c891694171dbc00c8017002a298c3e08f0d0bba1d5a4f9cd2d0372182a415c6b31055245e00c8017002a00fc040835704b911be837876508dd0e0600a8017003227cc48b83811e19245e3bb891687030e0453b80a093e7282c35889f29417005c00c8015070202840228081175a212c031808321021a324f9c06312060e045d680a0939701bc21a43818102006400b8015007e272c6b787cd06b600844f986b71cba216c5058f0d0eee201448b8381060e2832505c0a30d2a086453f49f38032005c00a835b0042028c50c876f0eee3c3472e89f305ee282c0318ebb194e17fc03885e30b3e12ac7c24a0b9cba0adc48149f38102006400b8015007e272c50c87771e1a0d6c3e68021014635bc350846b043229f45088673078e21a439287030eb5272e35e8a1c937f16ac29949178af2322a45dc017003200540228b211e1a151c48b8f591762151464580a30bba11543b78b9b173e21344348ca91db61ef43e08725079228bc348838a90a31f2c62e46218a4618843b547e98ef2028c1d383890eda006400a87250e4e21a43f48f5321111fa64e383a7029a32dc036816b153a12d45d98ff30e061b92239d0c70fd10fc678685850e4a178c5fe8015002e006441a8091006a0114040877d0ef6199434683f1115e3e247018b4501de0d345fb87690a46149419d84f3137a1ff43ea883d042211cc42884eb0d5e0f1a275c6a3002e006400a885107ba13ac4df8835012200d45fe88bb0b82170c4de807d13aa217437e87a1052e2824598873289d737a427549bf8e5e13ae27580a291772ff400b8019002a21441ee8835012200d459c879f0f4634b4434829b0df613ac0518de91f1a26f46a180a113aa17742f08dc71096213411090c687bb1a8c00a8017003220d40488035115e3ec422383dd163a1e8c299853b05360e4c3b4851d0a3e030c0b18d0315e607ac4e881cb06560d041ab82bf014113ae00a8017003220d40488035008a020445d84eb0ef21d5c72e85dd19ce1f043de8b6b058e1c94346886b0d6602cc6b78b3116261cac0f884891f6a2b62275c0150032005c02280811e1a17fc2c287250d1a1acc72e8d6f0b0a298c16385e30f36005400b8019106a024401a8b9b14ee2ff442680a112460a1c37e81f10f421e7c830829311e613aa491cce716d637140128d7b178122ee3518e5c869f005400b8019106a024401a88af1f621f045fe83df16d62c743d18d2d1ea90c561af8020826b2b1c3bb81350e92018c73a81350e920d3c0314135924604d43588dcb11760c542a34923958e1ddc82248bf9bda3c72389c6bd0f2d13066f6854888bf141422f4135958e15e43bb81351702189c50a88bf0982114c62d4135935a15e43bb8b810e260c1c66b8c6b026a229c06c88df8a9213745e741358af21ddc7338cd7026a229a45dcac70eee15e43cb835f062a22ec2a484091fd922b65398ac6862b)) (q (ReplayFast.packedGroup 6 0x10b40424a0b86c23bea502c6270e063372187c30f010927de08a8117014e03324f1c7370e7200524e0c7751999175e183838e8afb1cfc62f445f860e15f422f862d13ed15f63bb8307011e09e4052838905b603a42eb8329064a335c3b9857d041a0ab4319857900de32c404184b48afb023c1838cd70ee615d410682ad0c6615f403784b51961175e18380a501d21ddc05b80e30af231ac5028cd72171117e22f8777060e244c7f9827b06521dcc3198085016e0e2c564801510ae20d222fc777060e30341d3835b1fe60c941c486b5071e0f8c00a80b702d6038c074814d0af215d42eb845e936b15fc1b080df0255245e5d6895c92270e3c1c4819d07d5242e5d6895a917717844bf48af871619540b7807081af035c04248a781da181e4f180848ac7114c32f41c18c4a2b4c32e84df1cf505ce0b981c0818f09ec06341838c4e060c3818563145e1b9437380151e9e3afc4f18ff902f2181a1edc73107b61efa2b5cf590ad63d7a451c65d0cb6082c22a80709107129400a487f8a1217f2156c2ad041921a65e688828f931abc3e4485b9e3611f400a83a707ca050c5c2484d99ee252a425ce1b11291e563b783228d6b0f941c4424b8d12092c349437387ca005207fc0ff077a0d5c17c87cb1506199c0ba825281ff0ef41ab87cb0f2a03fc3e583bd06ae1ad454484e106e6404c0ba8cc508251ad63e580871e122a2207fc6b5010e212c426858901fd21363bc87cb077a021c1ab8a8909c23c24195832515fe404c3b88f1b02ea1a3c123841890971f2c1de83570f2b0c2c562832301aa0ab403884e11511093e3bc89da81ff0ef41ab80ff049e0c8c0fd8f1b1eb1093e3bc83091e3615d207fc779077a0d5c07f81a1032a103c1278795064520d60d28bca8f93189474746b58eea1ad43e48a488fd3088c3d5c1fb04b71acc17c8256810f021c12d83570fd2037c190804d0d663872043c25b06ae0c9419180d903f61eac042c085010d1eae12d862f13ee096c20084df06ae383c26a862f09c2151419280d9064607ec21b8f1b0b0d10061ab8ca707723ef212dc3570ee21dbc184830b0d662a4412d8a170802114c26f8e0d2026037c18d883488031acc1ab82f90f5613842a580df063610023d5ca170d66096c5cc8e0d06ae404c03880df0113013473240878112021c00a42f38bd62e6a12dc7ab06360c243b780e101be03643168357152220d412d82f2906b137c179c071009a0bca12dc76f0c5a1d0426a8e59086e1a14026825a8f5718b435987e90ede1d0474887aa8fd30d5c1928ae70022137c2a547ab95ce1cd472c475780da35443a346718e6a18b4383875d099e1b9230fc13b0b490c7635e857f009a0c7412e461d8e7a1cec00a45d794a612c42fa859f02de18b445145658c5a37ba2a8c62d1929153e17f894c89e32e6c2a88bbe89d70c0418187d9093a056a264ca41177d075e0eb822888e7258c351895a88871784862441d8faa350420e853687e33aec22143dd8f7a0b1c3e043c78f62196c26e8aa686fb39dc4c6434f89be1512151c4590a9102ce18383b3071e070c035806f0546175c5a540a18f8e0282051c5450a8e137c34840a187661ed405180a10b96020a051c3b30f661ed42708091060e006c0518c4300e230f405b8e00814701ac0bc887281430ecc3d987b509c20244183887f05462fbc0388db502f20764439409d860e0ecc76f8e8a81230c1c1d987b30f6a288c527872102de3fec10181c2808b0d6c865403592de2d1448f4015878e005200cc5c5002f1bdc3cf4015806a028c1be80a108e60e9c183838113820f7453a803501460f7c1f883dd14ea027439287bd0bba0f24239803501461cd43928015002e00641b68035014600fc6b78045106a024443480b31c6e1a54355885b1cba2c4c59c8b310c2a2ccc0b381f115b102ce43480350146006400b80150c4a0d3c708885a813b005400b80190792028423983a7060e0db41ee8a75006a028c0228835012202043468695099202747988611016618b442d838904fe2c4c59c828702ce2d5c56c44c9806a028c1ef80a108e60e9c183838113820f7453a83f18ef20fc2239c019002e005442683d9006a028c1bec37d0f7d0f7600a8019002e0f1c3d580a0878f00d405183d115460df639287c10bba386480c418d899214ca01ac381138200fc6b7818d01420d4434f80170032005441a8091006a08641e88ecd067a0afc3b38303152a11b43df8671031e1cc44de837d0fa907b61d68850831b005400c8017031a1eac453418d878e005c00c8015031a22bc1c089c1007e35bc34f8091006a07b43e0834b0432403419e827d0ece244c199841d1ecd07b61ee87bd0e62005c00c8015031a22bc41a809103da347c1988e7e83db0e044e0803f1ade1a7c1ee8a850f7a1cc400c8017002a20d401a83e1137a08641a583c7107620240c688af07de0244239867102ba13ac3b48d410a3a0cec23880f5008e390412181ed05cd13ae1c089c1007e35bc34f80170032005445782190ce2024401a876b06fa244a239c8af012200d43b287670c3e187419d87d9014e3ec429a43dd878e005c00c8015031a22bc1c089c1007e35bc34f8091006a1eec6dd834b043209f45b187670c3a0cec3ec80a70b7a14d21e3c3c7007e35bc1c089c10d3e006400b8015106a00d410c83df07c2) (q (ReplayFast.packedGroup 6 0x268c351848f087219f25b4c3dd0f820f84561c63713461bf422646378df21bc42194235846a2a4431b834b1ae12a1637886fd121a20944d44a1f93221bc44c64637846a2a1450f83410f9a0084617880501a622140318f3b0b6a00840318c010a66111c31b4885930a1bc44c0480592ee1bc44b94637998e221211ac945150a287c1a0834b1ae2034c3e680210f1e262440289ad12f63a0c11a8636950b2a144a2834312d52a165488a850686258a542ca910de20d0c4b34a1f943e25141a4892e943f2a441a488bf92561bc449347998f32066c00d4799a0fa066c0a6472f950a1cbc72546af8d5e00c235dc72f143d165635982f90b0731843ae44ad8bde3aa2033c03512b2010c033437d98e20212033c067128e1654031837c80cf019c2ca8b7d0d7612b42c146bb80ce1f3435b835b0f31165635d893115861f344a383431ec2254c10c806712921a842ca8e87117e039419e4ac380ce1adc4a986bb126233d44a6894901a611ac48d9003069237f2469c57f16d11aee1af80670d76234c50e894d0f9a385250ec579181d234e0338a1d180d12e63148084842f2b0c7768ca080cf25244a9895100ce253430985850e4a178c23584b918fa1174691406780ce253c2f084b90af21ddc55e8c7c80cf12e42bc8951006a254c32589310d3608645c082170bba17d42fb8d59173e255446990ab00ce3aea5c0c5790eee1e443e68a7d08c218ec77944b980c6253c4a585ab0bc231f41f7851b10fa23b445c803512b22dac25c4b7d86ce254c3be86b716d2368c4a4857f129a348465a8b5512952dee2bf879696ef0ba40314b7389ea0aec5e045078bf60ca203dc51b0b22163c283813300f612825b1c6a318f12d462e388389683030c0604b2d962e006457990d71c7e1efa412cd5f1bd22092591c3d517e52c861e987be963f17a4009860a835b17a40d64b1b82c614ea225c44b1ca1207e40f821e95db18bc31880b495bf04dc06049b58f3626d2410c79b10412b3e2a68ace8eff007c3bf4511862a144241bc143193d07a618481e88aa31cd42a84151862a20da06ccb9102f1021606c8084827b04f40424137826e02120a1c1430109033e067808481a3034404241498292021205fc0bf010902e605c8084816f02dc042401d803a05420a6c01d0299006e00d814c95bb2514720897a95570d5c5554537818614da56ac17914292b4e0618e50820325ac0db892e817b02f40804acfa0e615645748e7283d3080c0f44ac9975e31ac04249b5a0161f8c7ae413f827e0212418c7c301aa0c92187c519144905e6186830e813b05e45f785cb01b20a7c04e430b8eca1e7c297864082130f74084404b8696012c6fe8cf301e61d943b38dcf15da30443fb412f810e3f32082c0dd0b9a151a069c0df06c215fc0278eb916fa26d40ca80d3025e0414525830b08aa383c4188326825f04bc40240d3936a0d842bf8b7d032a034c726810495871ed42ea8c4281f303e4783456b88f615aa555c3bb081d2a9e35b8796952f0c5439387250f8e11744b28a770c96263a22ec6bd06ca1f5c3e682f9063a023c73142e986be0ba42bf80df1d1a1dbc7dd845d064d192e3bb8579208908de3b882370c95282e317859f102235fc449c61d0d191f1e18a80628e431dc4153c309054d07f600f81fc8c9718bc31880848b2f11ec63443cd94ee26421e3ced517de1c842cb42cf85ae08b20fec62b03f90a9e1858f1b1c6d00d61e6864b059e0a9c01a86bd078e1f1c4c0896d126e184c837880512f90b3e167864b806a1ac415383cd13050b3e16783cd8f8e2b82167c0a1054e00d435e89371242252c32583491a7232ca153c035054e1af41e387c7059d0a9e01a8893054e25c41e386bd0bc232044ad8b5d12910a9e44987c701420f341538a0b100a29b6531898a9417224c05080350d621af420343cd99fa224c1e383cc859f0d6c1de82cf0f651976774898e89fb15bc2ba9037034637d42a44407927624944a78d9313310df65d6894e854f25841e7894e806b1f1c01a8ee4818303040424045942224ea01ac035008907960b78a330716079413f40458f8e1e4c1a082a70e3a2fbc4ee83c70e0a2a0c3778a1901422f6c41b804505fa3fec0f5878f178e190c1e640459ec231f42f08a6d133100d61538a8302f21c745f789dd078e0044377876f0eea1ddc65a8c010142282c19284071aca0df40228fa517be00d2203c35f06490a9e20387c70f620a9c26c87591fea02847b087250f8e1ec43bb85cf196a1f12153c7c70f621ecc0bd8071054e1f1c60d44078f8e1ec43d9817b080e308403844078f8e1e4c0378ad509b2101c5ed8434878f1f1c35b871509fa0f1c3b687930f621ecc0bd82a7080e01c426e84d917a2093421a43c78e2a1adc3e383c689fb1c5435b87c70f622b5460d42cb85b20b2c3ad42a589fa0a9432e46c78d8e37dc5414a9192821bc449e4a8d88a61982457c4e1002222ba506c30914192a261ae8b8a94ff1ed481387b294eb11ec79a4a6d93be24ea524c01f0c562cb23a8c4510cc1105e35d8b1a859f0ef4541871d0ea2105c63342a5859e0a9417d4a4189fa0b3c17d4a238c4a2c8a2fdc30906160212048c5fb0f6d003e048870b1942288c007817b1fc5035606a808494631c847e945098a1217fa516cc1512fd28763b6876f1ea12836183830b1af2) (ReplayFast.packedGroup 6 0x82c1e383290ee22a342fd43c797de082c2ea8a4f0a8613ba048c3c7060e13945f785cb0f52082c048832909df19845f184b889cb1c545a5448b8c621dca151cdf51a9e0a8a234cb3f00cd112e320879f087240fa214c5b5089507e60fc880484eb170c3d141f983f240c4755827503f240c43cd81691ae2288403c8b91178e1aec5e1904d15850c4626e8e92842b0f5468e41698f3605a42148f3a82d301e40318215143e05a47378ebb050e07e48188275155a2f0c8548d131bb21efc46c890d1efd05a63778215143e01e403181f9206209d42bc8777155a2f0c0b48797068242a46ec87bf11b2243439887d11f69085610a81f983f22012161c8d30d7a034a0fcc79b03f235c41888235143e0b0c13a86ef15d211a429088bf1e76234c2bf8169137111a613a879b03f235c41888235143e11ac1618bf6862322143cd81f91ae201e40318f3b0a3616d41618275100a2d1c86642c38f3607e46b880790586018c18842c38f3607e46b885e3143e08d63bb8579157907e616181f909ea08d445f8275100a01e45e18f811bd217a456185c31b8e1e8c5e5816320c22d4c44241f9858608d445f8079178e09d472488050cde19b423481f91bd21efc37886fd175e2434473880118fe41844058884858709d4724880500f22f1c35d82751c9220145b581f900f22f1c80e8aad17fa2a1211ac2751c9220142728b6904ea39243cd88050586139403c8bc7203a1df455686ef0bc217a479d8a850062170c0d987a30c1e058c286848b0e4a1d7417c8a91046a2b2a245c66d09160d3408b44e584ea01e45e386ba858709d4724880503f3268c37c890504ea01e45e38aad17861aec7c08af5146a2e7c6ec8ba5058611946ff88e71b8e07e2197c32f0ed5123e37c8b9f1bb237fc51a4275970201e63cd8079008635c203cc07920620d1c5e18275091e42a453b8bfd152a2ffc3df8a67143e1774561877905660b1400a8b0f08fa2f1213ac07920620d1c13a448f8f3601e410a8a1f091e22fc07d8779011a40c42148a951e76177451d847b1399123e03c817f20620d1c5e181b7215229bc5ff83f90f7e0aec561421594ee40c203cc0790e4a08543cd84291e7627143df8bcb0792313a03cc79b08523cec10a807904ea119e1f28c4e80f3085404680790f361bbc11a82f90eba318428b84d9102110a62f085af16d634b4507421588520054272879b042a3cec5e18b8a8853187437780790f36085479d82f10eba143454342158dde01e430e821517962abc50f842905f216543ae84290ef22f2c1ec861d0f82177413a834d117e225c23e8041002a145c2b988eb044a1364505427597960bfc1ec866504e910a63cd8bcb05fe0f64332823504eb14a413a42158dde01e423383e3002a10a430e8215170e11f462a85a70d1a18c427b848f0451119e03c89c7042a10a62338a1e842b18743bc8597029218c462a8c8480f31e6c33286ef0d2a1acc548823500f214dc2148169042a13bc571890d13462e9c00a89c309ca2ff449185e3175e287c3bc847d0b252e9e571890d0f361a543598a91046a10a410a85370cca05fc49183d9189e2f2a571c4ef0f361a543598a91046a10a410a853717861bc4571817f174e179c5614ba7989e2f2c1ec82ff073a3772571c4ef0f361a543598a91046a01e421482150dde05a429b8bc3002a270c2728bfd15863ddc6e3877908fa2f2c2c9c3a7060e0e2c5d38f19029113be3cd86950d662a4411a821517861ef43e083e109de1be4378872b16d610ca277c79b0d2a1acc548823500f21f041f087bd042a199446c890d09de00542728ae289df10a45cd8bcb0a6e313a214cbf300f22f8400a817f0f363cec3598a91100a2f0c1ee87bd17362f2c2148ac3000613cc6bd872b117e268c6518bd0885301442dc87a302b2164c2c8842909de1b0c25088d91a8d2fce3cd8310842b14a41ef82ff0f7e2f2c396821497c31e6c79d85e109ca2da65b58a0f97862da2034c51b088e01a229bc6b30f3608d403c8a0f07ca0054272853707921f045fe8bc30f7e1cb431b86f10bba3ddc2e1877908fa1e8c2bb815f02c603940888339117e19a45e8d061110914de34a86b315221e6c11a8a0f07922ff43df8665121a248c10ac9a3100a14a410a823f05761da412181eb0c7e011c1d388bf06b2418419585371109283e1e486b315221e6c11a80790cca2f2c50788d9121a2f4465982151d9d2f460bf83ec941f2f2c5e182ff07920fb40bf8ddd14ce14a41ce863680f31e6c35982350cca2f0c159807907920f8c5338bcb05fe387c5618051073a3774491427594ce1f045e185e9158601446e38a0f124501e65fe8467143e1de43cd86b30d2a0acc4028a9107de2f0c03c8ac316d6170c6e385e10f463cec1c9827517972554507c6f112a109d61838b8507121dcc13a862f0291248e46c8ece80f301dc03c85e7141e1ef4491872b0dfa268a233c46710092f0e37d86f713452ec651b8576975f1bc437d88d9121a22742448954972339247854b8b8b5e17845b583dd0c16004c56147c788ba1f1a5c3c5f70bea00525c0c9a10de226a25bec15100c521a6180902e81f31de47ac856f01f603e4434404188f611f43bc8040891f0be43ae44678bc62dac67384671a5a2da2233c79b0bc61e746c884cd0b521ef43be854d0b862da4001872b08ce)))) (q (q (ReplayFast.packedGroup 6 0x94c4768779155e23f2129c2a70792091447883e505aa23f452d890115a2094c48a42d58eda01dc03a807300aa0144029877911fe376448689e3145e33241298a430bba0b5448a42a783820a9a16acff912010a9e01f82a7214a23c2153c253122a1f2c1d6876f00c222bc3d942538eda01dc03a807300aa01440298cc90bba178c47e87791b0623fc2d785bd1bb21efc48088f9121a1c947424245807e4292103c13d00e107063b7877d012e026c1e888f10c1a360c2ee85e30bc21eec2d488fd12021de401885a10282167c0e0865505a907062cf85a10282051c3b6801111d207044828fbf05ba081c7e541c1893201dc03a807300aa01440298ad1152224544fa844c82cb039477a41178d4623d201fc03f068e23c201fc03f069a239201fc11511da004447488f506820f640e083b9007e245408b86a302ca24141048a88807f0be43e589f108323e640df81bd0a2e00fc5418f148383045447683d9002223a447a82f9068201b40b28117122a0ef43e5871b082210641298f99037a136478a803e82cb004447486950d461a74482890915161ea208bc0970136379c531860f087223f42de8e4d11f1045600888e911ea01dc03a807300aa01440298c0920c210cc47c80998d460592008c11512220d2c039807500a601dc0288055002223fc04c8095022a244434f8ad6822b2b7c08a88f111ea045c039807500a601dc0288055002223fc350886f0eee18f208bc07300ea014c03b805100aa004447f84330d36045447887cd11ea18f43bb8a6b04a2360a08ac3430cf103363e689c0802303341b081c1060e23b45188099012e004408b88f0802303341ac82310022045448a401196a6033400881c114620bf4029807700aa01d40288073089a09140f582a71a2210cc31b84cf0c2a1904589876b072614bc24b832a854f01dc03a807300aa014402986ef0f420e4c19580df01b623e454584330c2a0c2c3b54115877a1f2c36387b2819b045406689151b12070418388ed1462026404b811787960fe2066c043019a239208ac81d11ca00440e08a3105fa014c03b805500ea0144039844d0462033448a8ae110f63b9447c89dd1202146c6ea81150d562412066c91116a607042fd841b002228c417e805300ee015403a805100e6113411888a90132025443682450486072c08a86ab086623d430a876b022e02b431b8aef0fba033208ac76f0ee2025404b82a7022a23f2518c34b174e24420e0cb91146224440e081eb00a60154039807500ee014421986a517152ebe2d5851b0a6928c6029805500e601d403b8051172210cc0e081eb174e28c41224ba7868200825c8cb91081224425c8c8f50d5207040f58b8b869609125c0c0970136178c3064b69939a3a64642814895c7025404d849495bf00d448a41c18382244440ec03515bd0d8648883610041045e04a809706aa045a0e0c05300aa01cc03a807700a20704219801115c6245440e844d16260e4c19180c306822da45c041c1903a030c04a80970c4a1aac0e083411406045c06d88e496d3025404b834106b2045c4724ae395c620740618095012e045c4728b6906460d645c0c67911e12da61c983bd1aa623c2571c34106a20c8c1de88f0903b2074472835515c6245444f832911e20e4c6a94ae380220ca41c987a10dde34440fc481d903a0d6419344cf83f21e7a008c099012a0044267891515c6010c488834b0e6a090c107868d08c2025404d849511e92b8e5a98ae312210456077811496a71aa447a4ae3899e2b7e021891494631a9c47a44218e061082385cd3d14621c2c32d8aa109a23f445f79090899f004411880351222133c3e5881d91e20d4433cc099012e0f441fc44cf8c5a1cd438286e70dca1d6c3ac8c4b0592133c17d83c110a10046008834b0d622442008c0110d2a026404a8243041e1a54316809501361cd43498d8711e9125e06f88f880231aac34a862d0ede1dd433c8779122223f447a834b00a60154039807500ee014421980950136091424b81eb0872111c47c881d0652152c0088ffb0dca1b9c26982a100e1207604b80c301be20744724ac38a9610e47fb44f38c4e3f4a109cdbb042629f4279847089d313a43054a9189622a440e98014955b0d5c02b4a918c6618d40a487710dc612ac76d838e950f2a1c2dc85b70fdd2a1e3d1879f07421bec3f74a85a0fa15da337c6271e5d108e1ec8d80884318b433742e98842108a044c6bd05d2022252ecc6b010929660a4838e949f05e41c74a3b9aa201fc1944a1f8d5600c2507c5fb0ee5282e073833a93cb311c0d3461f82f605dc30f84b30181270e0af8163022d221600f86351109123e37b848e937303f456f492382f21dca473c45315a922fe06f8536854715e43bb8ef30aea068c151401b833a006a442c6e70dd6140c25a46ad8a6610e43564805811e3f0a400cef90ab51ea6312821c8f2f021419243118af22f3c18885488de318bc31880848d5b1ab466a42518af230cc12880628cdf1cd4373466d81aa03022c9c593014a16842d285010029164e0a389e487a70f4c684456d895a2f0471f8de48a6f13bc1058a590a920c9422985fa89df0c9c19587710ada17ea272c4e5078f2fbc1e183c689cb139452780e1078a152c32c84530a0d139627784e514ba12e631584b889df152c272c45521210f1e2ea8bef149e) (q (ReplayFast.packedGroup 6 0x230406b88d101e223740b2824d11c2026c46486a3006e00f424a850d092610e401d81bb026e045c45a80390b521e7c31f8e411c9a22c201cc16501e2237401c85450a9615ec0618f03116106ee12688e1012e235439287350f7a23643008b38826f070445e80f111ba00ec01b875d05be0be445a834b0485035e460809711aa00dc01e86250d56196c21c80d70c3a04dc2868490826f059404b88d50c4a1aac32d845311f6070445e81370eb21d74153840d00e205f62fd883081af07f40b2809711aa1894355865b08a634440e088bd026e080c45181bb01ad04de04b88d502ca23ec0e083b91179035e06b813702f907f60b2809711aa1894355865b0a8614f41878d1103d607f4460430f82ca0d0429b41fd812e23540fe87a911690a9e04b88d50d560a963128f6484a71f2c47d86ab0782306c3dc82f717dd09360e088bd142e05920e0c0f1038223720fec0f111ba00ec01b86a90481070601d80390381059607888dd007600e40b281c11179059646288c103fa059446841fd81e2237401b803d022905960b288b5007600e419f8c091171059607888dd0227044c35488c0822703c446e834b006e00ec1208039067e0cec19e82fd07a207ac45c88bd074e00dc01c83291bf6044a08bc0970d66235208ac6a31a9903c601a88e1012e010c46a4097822a059404d88c901e2025c08a877711821a8420b88b4822b026c46480f10eee025c01d803d203a184430d861311b2234438186730e4a1adc502875b0f26093443782a481e32374332803b007a03c41a3834b117a22d40f688d11c9229f2078c0f1022a22d2078c03d00762fa4468866500720cf41e880f0822b1a7c04b803b006e00f4121867514fa19cc16f88d911a21c94381875f1182143424a40f183da22f204bc115007600f404b80f103fa2302078c0110c72045c07887cb11c2219c50f88c1119a17842d78b9f16d61e7c3d185ad0536384a122c65f0cc61dc431586291516035419441fd822a00ec01b803d092619d421c8d9d11b107b6104835705f21ae43e1825f04ae07147a1874b009a047c54e41c586ae1ae410482f904be1f0c1dd8a030c523ccc068804c81e3045c46e80f1117a045c46e83470389045608b8114838b00ec01c8e79203907061e88b0e8227030c08988b0822f0704468803b007a045c53e41c1813623243bb8665038223340318579038a1e2c55341c58136232401d8039143a0d041ad88bd07a20cf20e0c5e1013623243bb8b9f11b21f343138fb3117a2d7445c416591a2045e34c88c0822b2374078c69d1181026e2f18039007a157204bca7d11a101de1808f9a80eb004468f80f1061e1f041ee83311a8901ce09f80c080ab09ec1398143027212a403840538116244a028c035133900fe32f842b140100c62e28cba802300c4488803f00a22404031809711fa004447485850e4a117404d4051812e23f4039807500a601dc0288055007e23fc15b88f4813729dc47840978062244400888e906be00c44888777002223a404b80998af21c4a04bc03f0062244447c8063120216ac6c1403f802223a40188315122100c6029805500e601d403b8051012e10cc08b8031002223a4107803f00a60154039807500ee014404c844d15ea2424111822506c223c404d811507920cf43e080e50bba0f2c3bc885b0aed045600888e90062083c01f805300aa01cc03a807700a202642268af51212088c112836111e2026c0b2833705fa2e541d38a9d022a2ee20b2c09b03820044474836111e20be404d8165122a1f2c1d68a7108290596018801111d2083c029805500e601d403b8051012e10cc04c844d15ea2424111822501362ce40b287250e7618743de89f5106e177424c858d07fa24020b2c05300aa01cc03a807700a2025c2198b390b52004447486b30062088c112816512022e0447e8597170e181a0b2c05300aa01cc03a807700a2025c74e8432813700c4107803f02c9026601f8031041e059404d88f100a60154039807500ee014404b84330062083c04c88ff1e8a1c94220801111d207143a58c830756175c0b58afe838b026c47881ed122a026c47883a700a60154039807500ee014404b84330062083c04c88ff1e8a1c943098441071a0e2454c877105fa05e43778707188a1c24376876b085a1a44519830b0a9623e204dc03f0062083c04c844117ba354c12288ed07260f247444099854e0264018820f007e026c0b2cce111d9026e00888e90d660be43388ae50e6a18b40188223044a28bc76d8071170223f42cb8f0f02f204f41f281bb01fa279204bc09701330d844784097802223a4018820f007e338460488ec80632e040184095878e152c22a84531aa2141a018c8fd11ea094c00888e9012a026c66485dd013224140188461092a1a5434e890908fa3c8c23d85650e4a27142f088ed16d22402018c8f51992177404c89050136025c30785a911fa094c3be801111d201dc03a807300aa014402983b711fe1a746f3843902ca23e42d585bd1202245401885a10aee07f483e87150389059647e803f012a025c2b7857b0a963a54472409991fa23d4129803f012a025c04d86a30132125447c84610ade15ec0b2857687972e0447e4361807e19e216ac4b90a95094e12988ed054e23d4039807500a601dc028805511fe0f6434e803f138a32cc3358ae2854f) (ReplayFast.packedGroup 6 0x10d460d90690a2d0abe22a82ae8ae30fe414984928a7f17ec503448d9d16253a233c6290c560342157c7170cc5099e44c87271139079e0fd8aac8047022c0a382670046007c23381e7060e2e540d281a10b42323474c85a90b96172467c853f0ae2133c56341e78046049c259863310223aec139901f055e055203cc5a9099d008e0a38079191a05e470283e5004609cc1d7805280f3008c0bc81a50346123430f8810804705e40a3808d139a06941c8883703ce01e4011877280f305e404689cd034a051c1c8883703ce311c2fb87730726099c0a38c4f14be1dec56380790f411abe4d98b131349099e0a3808d04ce1abc36381790d9238141c8876d1d76323440881a30c3e12dc41b84d503b23cba30fc1470716381425584750c3e01c2363c6c70e06273c3e982731d751b1e00f82670d5e051c04583071729099e0a3808b0046024c1338ebb191a20440d286c70a961b2425384b300e209fc0bb81548d93024c56a88368d8f114c56a8f3e84cf008c0a3826708a605e456a8fdf1c09099e0a39087034a1adc13346af828e0f940d285a10d5e3232133c08d04ce39f431489cc8d5f172467c820b1d022de42a184b90d5e197a348c1490b4919ce0b08e6704e605242eb46678df21bdc150455b8c9215ca1b3c2031bf50aae538866680ef0ccc2ad402f806a01dc1558d01004601dc1b38961005e041c33982aa86cf29dc155402f80ee0aac011802f00ee0aac53b891c805f03bc0178486855701dc01187771da501de34883670eee00d403b899500460aac3ba898f196a2e6c3e08b9f0f7a019c1e489910e4a1f345a7876f0eda276413987890716104c62681bd192a220c03846918eee008c65a835b0f9a2e6c3e0806707920e9c3c28b848ceb09c403846738eee32d42d785210bca00f203bc777004632d43ba80770ce60b0e4cc8971058611ac5fb89248ce7008c03b87750eee32d46008672854f0ff41db40778a42008c3bb87750cea01dc3928775006a26b42d7835b00461ddc65a876f0eda1a442c789a90d922ce469a89a113063e7c153467580461ddc65a87bd0a4200d43ba87250cea25ec43086918b5e008c3bb8cb50eda2bea33cc6ef183919d629080230eee32d4574467393322ba44b842439856260a120c24104860a44173466f875a0a8203bc98f1116266201bc03700ed01d601b807480230044543465d8022384a214c0110851123e008848e8adb00dc008856c8cab004401b8b728ca7004401b8824809700dc008804a8c7f00dc0088b2c883b00dc20e44eb802200dc275463d8022218a31bc03700223882306c011102d181e01b80111ab5180601b80111a7516b601b8b2e8b2700dc0088fb48913004401b84888abb004456c42e7806e0b9a2acc011006e41d229bc011006e3b3a298c037002238fa297c0370022342a293c0111d89141e0088ec2892f00dc0088ba88927004455c415b806e00440ad4491806e149a242c0371c7111a601b80111051117601b8d40889b00446834419802200dc6684025806e004401241b9806e06e21bac03706e9105e01b80111981003601b800c881b00dc3ea43fd806e1f621f8c03713a10f2e01b801113790ede01b80110fed0eb6008803717810eae01b80110ff90d9601b80110fd901f601b801100f90d8600887de863b00443f7405d80220172187c0110fd50b7600889d4854300445794073802227aa011c2a100461c6401182a10eda082c79740238542008c3ba80631d7601cc16e85a51e7e135485e42dd8eee1dd40318ebb0eda028c3c187870f860c3c3aa854b05ba02dc77f8c8f0b3d0c3e3b784550cb239ea039c77500c61db4797820300e6194c79f8453027e228a039c76d1d36196a011c2a10eee1dd4031876f0eda1c0c337830f1d761f4c0118eff095601c4070820300e604fc2178c8c861f0a84381820b0cdd0a863bb877500c61dbc3b6831d061e1cdc242836100de1c2428b83651dfe407c375905115421104150829d0756013c52583291aee233c04243ab8d7a1d8c3c0825686cb0c7418789e30e4a1dbc3708365028e31ca1b2c469061d0d8618e830f13c61dd4031876f1d76204425586e1156a01c47648f570bba0cc65cd8066861f0c743bb877500c61db419883611d760d9477f859f0dca0c3c1f843658eda0c741b08f4f0eea018c6db875486c31dbc3b6870911961b9c630829d0ebe3edc3ae43318eea018c3b7876d1d0a28bc4718f4f028216942c9817715690c7618e80350eee1dd44c78991131a265467f83310bba3842198c7750eee197218ec0350eea178c7b585e30eea018c19890c50d7a1f5c3e3836505f2234c18e804d156d0cc655780670bc61dd486281f90bc61dbc3e083c90f420e4c1c48ff318190c3e47b801f13d10a9e35b824d9516228a0fec3a70d6907764da879e838334c4678893c837701e43cf41659662269c4c48eb3161219120acc88f09a6221209bc3b31c0e29fa08bc2ff12ad044e317863101f903c65d2874281af06f407d812881631e642ba40af802200dc17f89c517360f645df85291c3e13d4660807d016202bc411876b17f20ddc1468d5c8137077406886290419025e3b485e314c60cc42ac403d806e0f745b589f28073004452b803880770dc41bb8159030d00e62988ec4806f03c446e809711aa00dc0e088bd02ca021c08988b4806f))) (q (ReplayFast.packedGroup 6 0x349c0738072840f01443af899c80ab09e41398055002a1294675820686e70f8c1b94799931624946318c3a88230be41ab84108f2704f41c54791852623ca3c5c0c31e051e260f6893a8f0f1e6c448903306e909d64e182748db3294438c461f80a21b644ce442780a22674213834b1275109e0288341133a1e6c213897f2066187c4cb8209068e0d344b089250ea61e8c3cf83930dde3d0c16586608c3f01444ce861f0ebf1a8c4b8461f884e25fc3cd903306821e8c1c98bd90a6614ec0618b931a05109e028899d12e20d1c1a68961124a187c83080df132e253c35184270dde07e43af87a307263eec3898771141a3934189475fa0c2253c2d48f2b0625109e06f879f0f4216a41c9851103d6109c2a547558c261cbc32946198c320c0419b474382c6157236cc6a912e10066028899d0b8a29544a7830707de31643cf8019132e1bbc265899b0a66189c523876912763f844cc84e7201903fe1ab80fe8cbf1cd43ae403d963e00f22aac5fb15910dd65b586090f3e1e8c1ba84c70a4d04de3168fb281670ecc1838a7f026e3fec0b781d90165137e6c68fc488af0f445338a950d3e2884176900d04fa0edc3b3830310120ccc2aa80f485db0864587421d86aa346207fcc0904121b6410e8e8f0cbe1bbc26f85fb2002114c216842b01c601346bb82ed0b4a03fc63487251e8e115c58287428ea7119c7994749868e0f4472f8a948d63036c2338a028b670584453449b893616cc2c746ad99c20844057440f881e1d4c209460b8d2e1f447278a088b2342ec49f4565836a182a00bc5c1002d14e63358bf6867312b42f683ac85b321947d742cf8c6218bc0688f68814f029c19c422d8dce30143af422b888e1a9c63c41df845608b416782d91955009e01580270a7105a629681df16fa05a2165c43900fd077e2f0851b03be16f401782cb0a6610e478e886f21890b2e0ef851b0b7a307437786ac83bf1d2402881df0bc22e6c03387bd0e4a1f041e4851b0b7a0b2c2c785910f3e1e8c24c81310dde0e4c5c142cb90c22f4c7c041df8eaa16f43e686b1005e1e7c26786ef0f121cd42b287590596318411481df0dd11d563aa874902d11df640683ca8eab16f42f090cf17a6242a3a4c52d16f91af66ec865c8c03039c1ca83970c01071e0b881c686d3050c1c54151931240cc5e9413586d204d40a84369826a262403180510a360da44d3897b20662d1a2c9cbad12d504d64bd85930af208d409a459386d2269c2c989ad0c26265435e906f12891af601788ac8ce714c4150400380060eb484645938d6200bc50c81350af22b1a204c48b01090da63c18ac7081200bc35b8a19026a15e4031874886130b4477b40ed8c5210b432d40cd86122aea044c0d9202e0224017835b0f9a2f6c066886f1f0e1e3c5088f7481b303640218cb5011200bc2ee8a291431036665a8089005e177404187cd01b1022665a80430b261af403183690ce6019c68d802f0bba0d7c044804d1d7629343aa8c7101da32348128fe5121d1d5680b8a97166d164e33980671a363e1c02185928ce719cc0218f748ce7346c1e880831ada008c2ee90c713c601bc87786728b27231c7ba400d801a207a06cc023218e335c4f1870904e643bc06c86e914b23184722451186b23662237c477180503fe1de80ff0f6d117e2ea8a8284df174c5f785cb1dae38bc13744078ba62fbc2e5827111090c4611784410e721b9a161c31d1059066e0c9819b025909461cf82950f4106b62d48b4280a309444cb877d00a2267c02189990586019c0d6893b11220c444b08b5d11de288452a85e70bd217042e1866e86230b0c033816912fe08d465c42c38efa01444cf816912fe0c4402182350586262a188c9610efa01444cf80431332101c188899a880f1c9c2374311860e09440b4897f005e31ac4918c71010a29dc188898a862b00bc66b41698efa01440b4898b133e09444cb8bd9005905a64cf852d206609444cb81ad127622440b489610a222664309869b11de28847d1859282d3267c2969033035a09444cb87cd12e230bc2888999080e2f7c1d3845f02d106b63c38315206606b2243ce6f0eaa2f3a161c54d196a0b0c2434369805e0da45bd41ad835a25fc18ac64b062a262c3e68486862b00bc5ed41ad835a0c544cc41ad8d7a06b44928971171a262c65a8b54835b06b43c3899e835b25c41288997005e2244539831512c226645ef86fd0d32184c7d181b7088e06b46b4853b01920a8451083ac8f1300bc5394313955e262a128c25106261f344b04563841e1c94657446f87de30d2189c40908de26641f786b7005e139c243898b147a1e243b885fb0626158a3c4c02f0f3111be3c3903302a226643c3899f14aa019c18383ef005e139c3cc42518f0e1e2c4cc8789124a00bc35b879306be24ec128898b08de25c2128c02f0d6e1e0c4b0899f0f221e2c4cc83d104a2295403383070f33376450a899a8f171df40288043133d1e2601786b7153d1e1e3be80508f0b0b347314783805e21ba3c0c30710ed1dde0c9814e80ef1da403b47758692277a3b1c6550541094e38a82528eab40f46f646c7834a2eaa250c6c7094105560aa85fc8e9717f4549448b8612122a389c35d1e4d19de3bc86770e251c6604285468e273cb43b946c98bba178459e899c8d8f20541e5461f81be0d7410484ee886b) (q (ReplayFast.packedGroup 6 0x32543728a9d00da1b4c07082ad17650206022899b00c2267c33287b9129e0c1c316877901021bbc3cf903302b22b22040c7790e6a18b430b86e70dca09ec2ca822910b61a4a030c04507e2266a022c081008a262c36083ef1122025c4cb8061133e109c2678b131662027c00b90330b860e4c0f585110aba318c17f86210676072c0564097812e267c030c04513161b045578061129d025e31c8045131622442138017012e08c41ab8c090412253c17f8dc700f2188418e881903ee02b4311886904ca30040ea84ef043612e40978998815b371c03c82a105fe16b4096409792e224ec2138045131602b40788125012e01144c58427002e2244310812d129e05fc4928cb5168905fe1d383070f360d64830832512fe40cc7ca412d8bca371c03c8606824b005c022898b11221da460085230a4a16b4206812520c2253c6e3807905410496213898b124a318c4f080471be635f46b983ca81e3011418082110c46075419d876b04ca04b2056c93b084e01144c581eb024a03c410881d106761dac056812d98c63004830894e81e3027c31c889101e207d42d68812813f1be404f412580a2267417e82ff129e0e9c6fd8329124a318c3c540f183d6109c00b88910c42284c4cc80f10dde3442078c5e50f3e1e842e182970c0d02b6022831280f31be46e14045815a267c040807907de049402287790c4a1aac7c187250e761cf434780f1074e0dcc5d1404587de0204056899f024a26640f68044824b2ff400b86c11122265c2678b131662170c14b82a10aba02ce29889c4815b0204028899d0d8201844a78079015a24ec1a58e3d14222efc4cc80e50ef215da056c7cb077a0aaa040c0810d2a01444ce8971009a1aa4351893b132e0d5c17c8b6c81031a54028899d12e21aa4351893b132e07147a182090d6101863e58061142e02ca03cc12d133e01e400b86c101021184448817f146a26643bc847b0e7a32bc2fd8971132e3cec267812516262cc481985c306ae0a5c49d82a103de02b20bfc75f0ef21cf46578207132d04b603c812d07c6253c16d82cd0792023c04084610a9a01444ce8dd913321f2c3bc8caf12e2398c4cb86950d6624ec1a586ad02fe365a096c07905e21f2c1de808b20b21ed203cc07913321d7c5fd407992e2020423e890300f204b449d83570f5504b631881c908f617ec028899d01021184360889106961aa40968359124a011c6cb84950872130c0f4899f04ea08744cb8f3b099e155c81981f1015a0a8210ec2031c6107a60bf8475132d05fe2238a1712fd04b6028899d0d8204b44cb81250c2a0ef419181eb03fe202c321897f0f961bbc6aa412d840607a41918057050101e623d89710d8201444ce80fd025a24ec027834b00f20d640688d6680f301444ce846108f61aa40bf899f01fa17ec3bc83ef124a011c6cb849508720874060819f049e152c79a8078843b24944cf88910186021456590330c0a0dd20bfc051133a1aa407e85fb077a05fc1ac89251b2e1f2c10e889f16b202144cb844712fd08762fd81eb063e23cc06082df033a064c20a417f877a03f42fd877900a226745628323010a03440f589db124a23cc0d281991ba104b62fd83570f92265c092861502fd0496028899d133e265c3518ea081031184028899d08b611f423d86850d0219ec2fd8971024a0204096893b06ae088c74789970d4618540bf8ea1133d05fe2fd8051133a0ef45628323010a07ac405897e825b25c410782310452013c028899d0d520d2c0bf83ef025a249410e804705220b7c24a82bb18520ad4286876717121b3a096c051133a0d640de80fb0f8604b44cb857b12fe37e41158ca3133e1bbc28687cb0eb10496028899d12e217ec10783ef05660894168822705ae24ec027834b0f02253c17f8cb306760f5c0728291124a0d640688125018206fc3bb42918d52390410e80470522125428782e688b7083c230899908b61d7e028899d13321a5c34f85038f12265a1f8c3bd10a102b630f8051133a224430a8c79087210f41f88e4d060624943b580e7015a3c0a23ac20316b109be2ea826e82b305641e487c7133218d4028899d1122140c13d8475133e1efc76e8a670e4a17a464186e702a61bbc38187a1132e1a5c32982971411140e3e3899902b20f244a787d5132e140c4cf8a1707cd140e028899d11221f042f485e71b8e1f4a0acc7c7133201444ce889102b2265c23a899f148a140c4a787f50f5e371c3294503995609ec3928781186911d63af8cb508ea18d4028899d142e1c144b084e7080e1bac37387b70a0627241c985450af6226c492475f88ea18d43828eea88eb098413d894f04e22fbc3eb87050f6e0e4c1e782ff06e1056631a87d5129e09ec609847502da34a40ac875e8faf285c4b047d580a226743e389990c6a1c0c523905512751f4e3fa86528f8f199431a86c1003e1f4c1e487d5133e1f0465a877912461f1a3eac635003e1f543ec898b0ef2248c3eb47d994ca1f4a3eac0510fb226723e9c051133a1f544cf87d30fb30d1c1a6834b12c2249449d83bd03f614423e9c7d30faf253c59f8635155e33844c5820f0ef215f448387728fab199436087b9129e1f4e39a8caa8f8f253c3dcc2ff07b2109c0d5cb9b0bd20446294853681d706ac07581108f5318fc1cf8dbe8ebf399c22a83218cc20c842a544a5977e) (ReplayFast.packedGroup 6 0x114c21582a30aea15bc08280fb10fd02c606e802f19ae02f414980b100e20aac0b882b1056b05e45ba8922856300bc0bac30718d505c605b8c6b0c6612a485b40b181ba00bc66b8579052609cc0588545179e0ad43b88179085a407a058c02f052615e406e80b1076a09cc03781711c0a05e44e785d882e300bc149857901ba02c41da827300de335c1bf82bb0bb102c61398389071a1dc40bc901f139e10c405840dd8af202f414986d7192e0e34622806b1466028a05ec293005e32ac158827300460064162877102f202f42bc81710dde05d40388c5b08a610ac15180dd1b5a2fbc60e813482eb13841a741718dca26ec2548c5b00e102f615882c5070e05e43b8802f052632ac011827904e60b5437289bb095212bc038838118b615fc05e85f9034e05d40b8854a85ab0ac401782931956008c168867900310b4601a8134859b148456742c5805e0a4c6558c6b05a21c6401a802f052632ac63582c5059a0df406042cd8af204d406c802f052632ac158802300320b1407282cd17423b8a168c293058a0e2c1c982b104e616a45f787a302690b3614989c6858b0ac4017829319561dcc31686e318d6008c13c8273027a02dc0a18071002a0aac16684d905890b36017829319561dcc3168c6b016e0ac4139813d00e20aac13c8143002a1b8c011854b09ae0b1624185f90a15008e13c82730046431c75d80150a02382c348838718d50ac61498cab005e0ac415d87711e0205e215dcc6b02920e42158c293195600bc1588307056b31ac05b839085630ad415884e109a61ba2158c293056a28cc15842b5805e152c4738cca856301c4517829300e21dc43138ef10bb2332c2a5429385620a4c1c2802f070631ac18a8149016e04f40ce8e47188a1ba45b084b51392134c2a542b1805e0a4c1c1831518d602dc1bd9020855715e446f4293805e0c1c6358293074e0df48104293805e0c1c6358cd71f662e741be80c103420a4c72382ab04e60de443942ab8bae1ba47488e6685271b8c2eb8e6709a613442a542919cce3f9a144cc3f00e10a06033895684a31f84489423f85ea0ac204ac54b012a115432c9090843b1c0c31381558dce1b946308f3c80b718d4583405184a201161d6815516d636541504019808a139c02289611d560064492821d0f821efc533805100b6267a028c04512c206dc028899d06a62244730839f07f20aec0aac55901573abc616405b808a25840db8051133a0d4c3cd83f907ee0aec32a8293104e20bc42283a500b6058c0b3860f177a144a00cc21d129e0c1c028899d008a258408384e700321e6c1d980ab012205647688ff31276123480d805316c23d2c0aa8eab152a115c65a89990af61de42458feb0ae502ae028899d008a25841a3821d112225fc7558a9514ee1efc53381c9014e14d42df86030b7615c43a440a7847e1ffc05380cb02c634ba053c0ab014d08fe3fc83ad1b5e0b1419e41c98ed20722114c5350cd2072628f8416803301444ce804512c20d1c2738891133e29b411f897f20662c7400c8b1f17fe07243d1839f14ce08a211fc051133a01144b084e7133e29b41a38107043a253c183889101be3cac72685a909ba399c5d9815903d624ec30f87c10f4617a41cf8457047e26642ac8779002e04dc4cd42298c7e19720e4c99f206607243d1421d80a226740228961068e08740228961079e2c7c59b8b5d14c608a41134263879e12141f9880d05ba0a241824229808a25841e78891036e2ca41fc860f072a0e5c32a8d050541089e53382ff015e001c20b421d808a25841e787c1008a25841038397072a16a41e78891196a17a42f38603166e0fe415d865507961ffc413844d12fe3cac49289f70ff625c2103c3cf1cbe2d720fbc4b90ca237aa0fac3c708aa0b520f4c7710bf60c5c3a841cb84d200ea0e4c10712fe01144b0889118660e7c1d0879f0df60c3c4018bd90a66098c29d415981be3eea096c629151903c63bc8688812f0b745fe83ca8103160c372406181ce14ba022c0f1074e0db4040875f133201844cf8427008a266c1f7889117fa29140bf83ad07960edc0e4815920c2249404b87250e6e278c60b8373138e2ee40a18a9d083624ec20680370432282a04bc0451336056407880970eda04b451781cb188a1c0c07081d083970e9c3b686e50dce13dc2578055010a271c7c5874c8393267c4bf9033163a04943d1417f87be29ea092c29b105e211442783a300b6058c0af80ad0dfd03c60408999129e2ff45228124812f02044cc804513362ff45228125129e0c1c1d3809713c61ad436f8fb2812f01844cf8bfd010226645228125129e04b41d380970ebe01144cd817f0c4e18cc31a81c9039609cc0e8808512fe40cc07887a283a30e9c1838329064a0d5c10641cb8bae1ba409e8c44839318d431986e30a0213fc54285d682ff3ecc4a7412d874e01144cd837318261e044e3827900aa240c0a181390c663252092c081133201844cf8051133a22446e390550fa6140a078c051133a2c7414d830711223ecc50a8611132e3e8c6f48653075a058c0af8845015b14ec22384e8812f02044cc8061133e109c1f7898b196a16145578787129e418449285390f310206022899b0e6a18b43328061133e0fbc44887b9129e0c1c1d38081196a29b43c383751dba0f2483085a90f02271c56480551772))))) (q (q (q (ReplayFast.packedGroup 6 0xf2c31e8bf88af31de43b9862f0916192483e8aed09660cc425184871aa2374c0384575890611bc00a45718f960f063d987b1090e0f02287c5bf10710d3e31c82e70326285c31c82e703261bbc280850f069e0ac41408565879e157e15584099bb205821a7c2b105020f3c24687b70c720d3c0bb863b09662d242ab87790aee11ec204455794c608d229cc4c120760062297cd0d13f64274259434f856212342a58db7069e2d74140450f891a2d2a286c35b0a170b643e045038c623ff20d7c1b5035e19ba280c2d9148507960f2892e89e70e7c16e4343868e0d0c15d40d38c4a034a225c2ff0895084e34d821282cb1b040b2446b8b86159203bc76700ed04262f18108809711ac02544eb8a36388a0bdc06b02f5015602d805489cf1dbc39043a58ef20e921cac779072913462c585d88987162c2fe401d8b1600720a6c58b029912d62c584b4829f162c0a740198b4a0062260c59f003112ce2d0801889633f9400c41498292006209fc13f003112be2cc80188957172400c44a78b9a0062251c5d10031126e2ce8018827704ec00c44958b3600620a0c1410031051e0a38018891b172c00c4489894e0062243c5cf0031120e2fb801888eb12c400c446f8bea006222dc4b30031115e255801880f716d403d444b8ed213aa109c00b0425059631c81648863023c42c442d8f363642213cb1509110d7e2fd835e82a3162c0a841e595ba0a4a0bdc17b03c910563bc8a7488271ae45954095878e0252201c51b09350d161aa8aca81d70d1407540538d6a014a048c3b301210fce014860c87af01bc67c43b58c6611ba097c625025d0ebe313870a874b18bc78b41fd860e07f21d1c77114190e56316857c87230d5c80943878c5a1d02186c62d0abd09be186826e870b1c3c27943838ef2165a1c0c6251f990dfe5c782aa86f73ac4140437999f60a4a1b5c8b305690da62d1801886c7169c00c42f18eba1d6417882a2817302e406040898c920222078c62d01e10d7e03880d51f9e2b9c106401b803635aa1adc01b1ec50d3e00d86c88677006c35743318036418a08bc01b022d093e00d824e863f006c6cd4315803641da189c01b1fb90c1600d8f2885cf006c6b842db80362a0216cc01b21a10b5e00d867c85ab006c6c742d180363b42167c01b0b010b1600d836a8577006c4a142b580362282158c01b12d10aae00d89ae8547006c3e74293803626ca147c01b12f109ae00d8586846b006c4c94233803616220c9c01b130d060e00d892c82e3006c3bd4161803626aa0a5c01b1349049e00d86be80c709641b1804c8087006c54a85dd0bc20064021872513c641dc578814a80872a5400d85e1003217740b489b3130e16f44508a550f460a041cf83070b6605840c18b7f134a2c542ac82b3008600540a58147024e018a0b4c01b1fd104d604290490e31037616c8688817302e43b940cf80423caa050c01b1dde3f644b440998c9215da049c17906d1015637380550dc9022606780c080cf0eac42f4063834a06842d390e50181010e5c38a531db218cc0a440358a6614d40648636805f0ebc13585d68043393426e81590f4e38ec7338e2c8037006c1988021006a0d6c00d802f0bba010c51e8ef30bc2006433b8a2880870224168402181ba00d41ad801b00ce008403188bb173500d6021809300c600640b88035026a40cc0b4895d17d62482049c035026a010c0c980a10132024a050c135011202820c9c01b00860d7c049819282e70c6c52e41718036010c0b98b7702e105ce0b9801b006a04d40c9c08918f905ce021809282e3367c00c40d38ee20b3a050c01b18f9010e01a8042813300bc04c4093806a04d40b4801b00ce024c4ae806318662952049c035026a013c251809312ca24fc494801b1b92019a049c0d3006a006c24385a9051e006c03383d905fe024c3ba8932812700d409a801b14aa019a041c211054d006e04987cd005e29cc04180a100360c1c60683a706b62af443790211fe6369c1e48413071a064c05b4093810600d409a80890126028400d8da481b307647ad40b7824205ca049c2d107de0284041801b01124312041c0a10036024c06c8c57012602dc050878f0036028401a8093026a020c0fc8bc70895036611a8082816f192c06e87e701b1020e04180a1003600d409a81691176338a049c035026a024c05081691306006c4c280831459024e0498629005e3eca049c02f012602dc2bc80a1003600bc0b880b501fa15242a3823300d617340bd874b011e09fc1c683eb0d6e33d42018a3c846705c405a82ab02eb2e5c03841718af202840178f10816f15e40508171016e41f42604171805e024a050c0a10087010c09a416b92be390c48e410583f2307206ec16905a1008e52d897c8037006c3c180dc803700d409a8169004603743f38083060e0e9c60690211fe6175c1c481fd01c605ac0a6801b01a1037601a813502d2008c06cc95d01062eb400c40bd8b562572058c3091e420e32011c02f19ae008c06e80bd0286278a011c02f0162335c01140b1852603740178c6b070e02c451980d8816302c406cc71101b102c605e86d501621c94704823281bb00bc05e829302ea0ad206cc0b101b202f2011c0dd0046273a06ec0b1196a2afc05e40d9826a036455f40b1817a0a4c0178cd70162037409e82b481bb15e462d806d005e) (q (ReplayFast.packedGroup 6 0x14c5b0814d096a19520f0c123013a0f1c24682171b3d02760918bef091a027406f8d9f1dc2078204ec123078e174c5f78253013a14f42a1845903fe10ac3b784fc813b048c246809d04de367a0ffc32903fe0962137c3c70ba62fbc13782ac813b048c2468d9f02461234026809d0885094e09183c70ba62fbc24682530a86116400f82ad1b3d096612c8328855b0c1c5d98259840a0cc2129c1230b521234129826b009a152404e8d9e84a717841669078813b0c1c378877308be2fbc1378253013a021416886b304b21a1c3418583086d05661838bb302b20ab2091d095064213943db87b51506038422a87450e9e1c7416b81231b6e0baa22ac26b0a8d0c8627287b50f6e0c84541871b0e9e1d146db845907060bae1758f611fde290c2d242eb88860baa190c54b01c22a0a0facd510e3e11540fa8320880f31ac1be8328842f1c1420382170f5a2fbc183828b05a20274198412381be3a342a589e9003e10ac634876f0eae0834091465593c63af2325c3c30e2518c605083431c760d04318863d9ec21f0431bc35b068e346a318c3b31cd90d0e1a190ad056106460c88b4c8c5311d4260462183f22c7230fc9810486190a24fc6d10d9e1cac24f460d8bf63b9c04246078ee218d431987968c0b115c37545fd864a21242fd45f986461dc43308fd10a7117de00c84c1033e2eea2fac055138d176622782f90d661d741c184d905ad17460a085cf1906052219fc59516bd0bce2ca86e481eb0bcc11a407380e60edc19f880901e9173e22d86330dc917363bc8ae50ce2334c32f45cb8c622ed22d3c47d0b4d0e3e3b8863302920e3a13bc4b708ae35e400c84c1033e09da2e4ccf7050116ce23a83728b5b185c316805b0dca11d422d845706e6005476d80928b4f13ec44b44b78c5a1cfc25b45a58bba1302268c4d10dc916861d58855075a16f458e829b024a1bfc6e381b91d5d156e64185710eda18cc2ad45718dca28bc268c45700e10c363d087a317fa1bf42e1865281f31de407c80410ae509de00a8277061912de23a86e4886b189462a44058bc216bc01e42f188ae13020cdc0fb037a2c440cd8483034d0bae0a08018853b0dcc1c54253853a0bac48941d781660a8204ac1d70d19022672684530bf615ec7268e8d09ba13447fd816f04060222048c32506520824162405f8122017c04a814b04a61bbc3b785fb03d31894355877f0cb5024602f80910326025417881e905010ef63bc8e3683d3052c31286ef0d56196c21c81e91fc20dbe5a1823483d3052c37785a90b7a0a4c84887b703d20ef41588fe114f208d2178c05f012a02440c9814b0dde0c1c1b782f10b5216f45a5829286df14647f0823485e3017c0a580950c4a1bbc355865b08720244299819280c70be4031825a84a7025402f814b0dde0e02100c7250b2d025604a859882872984076c6b9086a050c0a081490c5203b432d841309ba13020a1c6b909660d8c251848701da12dc613807109ee0bd47d3409580be052c04a8c0901b3006c18a409585760aac0b0821915ea05840a182ba8123017c0a586ef0122025414080d903b3006c4e241438d420a3a06cc28101b20be409c86ab0c4a31546728b3f0eb9036668882030502036409ccaaf0469036635586250ef205f479a8e36812b0254048805f02961bbc129862511f61aac6888edb02fa0dbc3bc8c5506e6339420280d91a221aac10081d9190a01c409c838c81b31de471b82f10116050c06c838c85e318741788f0e880b05e43558625082610d43c9436f981204f647d86ab02fa3b6c688813d07ca0f8c30e81d7112613e45f884050eb104f6355817d02f2344461c817d02f218941c5813d1145094e048805f02960aac00d825302c215c415d836f051d15c60b086ef0d7205f40bc843502921ef46ec85dd079212cc1c584ab1db510d63158bd684a730540b0417d8c52114c32d409580be024404a816104a6052a04ac0910dde15c460a82aa812302440c184350526017c0a580df0129024621a829300be052c15586ef020e024414085a102c218941c088fb0d56354432d88a308a60b140be45a19fe20ac221ac2ab00be052c37784348b171ae42d044358f360a8c2c583810869168e02384e8886b344447d86ab086916861048a4703ee198a1a7c4a3069d167e19283230b3b038c173459b88aa2ecc32b8435841610d22c5c58b02c1166600d859785b21efa2c5c2d91bb116267218234825b04b4042458780362e922c0c5e106e915fe24c84c088131efc3968188869f121c03842e78bae029406c41899d56299c1e5415781160364029410d8e56043202fc63905ce0aac377805f02c23054204805f0abd04ce6ec82aa80bf017c1a782ab0afe16ac28d85e10dea1bcc15a85351bc6055c1b0880f0a36163c6f186c3015204cc0c487c48aff18e41a782ab05ce1bd437982b50dde15fc11a835b0ae20ac45918df10ce61ef22bfc63905ce017c140834f0a5a1bbc01744098ae20b62017c77916960c1c24587730946121c317807102920f5c01780d115da15d412741319d5614c43df405f8c720d3c15582e70de61bbc5cd82ab00be0ac41e7840905620f3c1ad85e10bce17a42ee8639026217ec50d857d88f61de463483a50d66083c1a18cb282631de424582b10a5a0ad43b9862f0af2093c2bb80d1018204c42588f0f0566) (ReplayFast.packedGroup 6 0x1cc459b41af875a0a8422485330a0e33820d6c487044506ae1e284b3031b128c0384143836a0e5c1fb410f8006014c01780b501da3d84087888112c6251c4b2861305fe05fc3e0876b0bce178c2f4851d0a3e141c039834d19c104c62f385e9035d043e00180b518fa014c0178003016a03b47b086c1021e04c484187050bba0bfc1e29091094601c414381428313084c0f7880a828717a42f38a21075a209c2f18347201a0b941fc81b7044d04c64a8887d068e184c0bf87c10bce17a40c4860b076e1134098876b0a0e0afa098c7691caa00da087c953068e0bfc0d540ed92ba260c1e883471296345c5cd88c7155e0f6c3d784f5044e0eb408740b58e0a085c1d98b4b0bae128c243902c805f000c38287350c5a12dc71985cf0dce115c2fd8d512122128c257849b04c615c4138829f04da0f9c194801501a202d40e381a6800700bc2808002817f16ec0c64003805e0ac4001859714ee2a5400d82350bba02fa017c02f00a6245c221851b00061c545118439137d00be01789671f560dfc53180ed12aa420c5338eab05fe304411383ad00ce4034087c1b7104e09ba076c02f00a626147d58a631322000c38a80ed028615d2017c10f035a04c401781db000502fe38a86ab14463f843bc843513f602fa0edcf610a9a188c30d87670c221c5452383432106299c39686cb03b6259444c8c7712a63aac057860116c9076e355822a821f000c38a802f02621d9408741ad8262186c01780030e2a06b4511843903b63d843b387650e2a14cc8418c7d0b521b2c83d87b707260dc20edc7650e2a043a0d6c1db12c9043e5a585a90946121c29a810f00e1050e18383b31696125405240ed80061c5418383b3169603b42d484a3090e01c41058e57064628ec162843908ce1982098c1ad02622594393908300061c540a18335126504c60d690c5035a000c01781e90a9a1c542f485e707a20d1c57e815d0f7e04c420488990e5a209c0f8876908ba105c76681b704dd07c6396889902ba0d1c2f485e710d21dac20682ff1a962d2c2d484a3090e14d4299843f00e210ec0f8828711fd07a61f481db884a43120d6c02f035a000a05fcb5903b6189438a84c106c6128c24380bf082607a20d6c715144610e43558381045606b415c8d1a835b31f477181ad16950ae654785e312720f44766840908ba14cc3b585a91696153a115c4e71fc103a63bc8cae805f014c4ae800307a2401453b87bf0d5625f43928fe1070617ea001c0030a02000c2cc800300a6064c15c8519046a0c7c155805f056200bc1408a950bba014c0c98519046a05343bc814b01d20a3c182822b18f2191c15d869503d60d74197847b07061e342bb432f8bf6034419340e98bba0b6402981930a3208d4158824f0af203a42fd83630afa12645ea42b98006142c001835b063e014c01781170ed507c60da816309d20fec1fb884505720eb2065c6f51606190a024c6150dea07c2001c32f0092014c1ee80cb12ba259c4b180bd080633f43048b1f00050cbe02490c50196258c024805312ba220463e8bfd00ea00bc77141f183e2190a065ca950093178402985e70bd201245e380cb110225744b3896312ca1c9c34b8f971f220456283832e81970124029879b022a032c55141af80fa06bc416826e81972f1c1338f810f7617a42f385e301960dfc4d487310796182c22683c3020e029c11443c38c16179c2f483ab108e01f4429892b08f234cc274870117bd032e3dd85e90bce178c396853107961ffc4138347019504560328aa280930f1c2f485e30bba0f0c4b38053005e251c7b089c512c6257439285310fca111c1a6834b215a028402486b3112e04544ad43c3878e17a42f185dd0786014c017895119b60d1c223905c87872a8c1e385e90bce178c2ee87bb00a600bc1e1895506fe111a1e1c34707850456230811487871cb41e5853100a61164223861510fa0f0c351894888b3252c1a38447977e089c0728107049d0f1e2f189911a4a0f1a212cafd1ee90f1e2f1898d1a3618dc55185e70bd21cb429888270ffe0f2c3dd85e3111a014c4be8d1b01970f0c352826f036a06dc301815d019608a21e1c845164a0f1c22682a1078606bc28983f7088e2c6a1e3c6f51c9e190a017c14d005e0ecc541814118790f1624382f0878706bc226860e866f328425184871aa2310a190c3b30f650c664a9869d12910bbe256811085d7420c2b18336859b2604351896c855b1acc116426f87f23ab41fb40758a3201d2079c5f301e6347a131c71109a1096613d809280cf019c399410f8416043a0adc4ff09690026004842502b5094e3bc8f5f0ae611ec28186488447115c00c82178ba2051c4f141ff8d6607d6111868c83c3152c6db801882ef36e4260409d82ee05b4091854a80a7014c1d98f611486014c6a885d3013a037c0fa83b30a9636dc31d84c0813b014c1d98d9f013a014c6a883b31ec2174c22b8a370981027602983b31b3e18c402983b31aa2174c0fa809d07ce12ec1e283c3072607843bc814d050607fc2a58db70246113c2fb84c109620cc42ba861d05de274a0ffc3190de21dca0f0cfc91ec243143df8f910bd2352c1fa83f7036a098a0a6c779091502767b0826b148602742a3412380323434259409d8a7214bc2a2405382462fbc04e85d30baa12340f080df1b3e0c1c778827307ae))) (q (ReplayFast.packedGroup 6 0x3d1432983ad0e4a054c2e18845188a1e8c2e783930742057c0b185fb128e3e2448d834509d1072e1e383af069e0dc41fe86970c260bfc0bf8a430f7e299c6ec87af19c22efc03e8365044e1294411880f05d200ec6ef8644814708c405185211e3e0e641f78f6114aa2ffc00287e307ea0fdc3e884cd05ba1212051c3110a2633dc78f83570462153400381cb0eda1dbc200806f0956115c29782f10032417c2b080a2800f00140fc8bc7099e429c3d0839b073a14b429186410c862d5c17e82e907e60a843b580070fe1072e1ab86c1000a150c4d083db148a1ebc17f8ce1177e0f641e5821b1b02203440381ca8a871b043fa854307260e74303877305fa153c8278b150f5e179c2a9c52911fd153e3fa8e1f0ea9150e3fa87a30f4213346e384ff063a413c42e85e705fe14a439989c48a7b037c79584a709560e42188c94712a621f44a886130d2e042c3978bfd0ca6054c2e187a3099e0e4c622822b06ae181c188876f0f2a100422b8aa086230d5c30382f90ee631c42fd831108b62a842888eb68a5f12ac2ba82f08a4b16bc2c045239d4226a408584fe8a43254c43e814512a1144e4b2888112c6251c34b850b8fea13fa1d4c3a9188113b62ee84c881272f9c0494013802627ba03dc4ed00f5140e2e28c7a80b30164444448f891e132211dc39d047514065d28727005d13fe6e387af0ea9012e4d4889d132225dc025894088ff1c9427e40958d5605f4688847f012913f64458d3e81eb03d414044f589960e7c32e44eb94420bea273c933066a259a25dc4bb0fc5043e355810f0d1913961128d2a89a3186c264c79f0d9a16a42bf44bb8fa21af225bc10912bd0b1e39a82c6896b199c36e82a082f71de4475857502f5128e4c28109132112862d785e1080a00041ba417b98aa0dcc00a814706c612cc0bd84d30719127619a891889370ac40218598893329dc1cb429d8bba05e60ae836308b611d40bc829c87d30fa41e88da6892f2bf41e24495894e01c2246c87d12a62534498804b1291121e392821c84d3086c134407980f2005c16e44798d3a0b22233c4a7095601c2144ca2f05110ab637782718e6a18b430b86e504e2318415643958f3e30742d48336816314c461b83ac812718b43bc80b10d260e541d28f0f06e6024a22fc2f90d6609b2001c00309d50226001808883cb000c0f240438006010a0a8c00302a10cee001833a82cb000c0b241018006040222cc003186111260018b08888f000c804444380063aca220c0031c5510fe00188328877000c5bf442580063de220bc0031f81104e0018fd48813000c82144038006402a16ac00305a90ff6001903487f7000c84543f980063e821bcc00306f10fc60018e0c878f000c45243c5800626c2151c00305450a4e00182928787000c4b543c1800624ba1d9c00313110ebe00189ac872f000c4ca438d8006176a1bfc0030e450dc600189a686b7000c4a2434f8006256215bc2b712e50d0e3de879f0b1a1b3219bc15d066e0ce62d98018866f0c840ae8edb20520e2c139817900e2116c2538018865f41343aa432189561c1c11142c382ba0e2c05283730aea11d41b141458d2e21c46af86130216051400983d517fe0b0c13741458d2e184c39788710eaa01f41d0882d028a1e8a187c2970c850c162f783e10f8108e61ec823885f70ce415082e5874208ea164c00312f508b61ec84c90f8102ee37781f90c5a1cd437386e518c202ec11642c78dce312c3ad82c905f50afe25381ac8573116c376429f8dde07a40fc4287931a17ac86742718eb23184372426d8dde17340fc42638a4217ac4458a250bca0f7403342578006164a10bc003183a269a0c8c521042e064452d423f895a14c4590856c843f0b742ae881b05fe0f6467085290c32087a088c3d91c3e0442115c5e116d5085e0f88531111507c62908a5b111617942f882c700cd00b6016823480eb000c5fe88a51ef201d44ca41e98e6a16b20aec141188a085a019c30f00660ff2029c3351305000e0ae800300a60fc40f485e114862e6c6438d3910fa02a2029c00307e21f2c02940a98bc21ef439583dd0b56146c5d78de30b1e2c7c43480a9093a0a9a0f4c0030f960f0438e8a83069e2b320aeca17000501ce17f861307b61dac0ae851d00e5076e11389c4835b15d40d640838aa6148c2928082836b146c2d58cec835f1bc462841ad8c5212cc0a38014835725444a58aef129106362a68b9b138a0f642ee844681cf322406040af977e039c05741439736275c2ee810f9bae130205fc307058a167a029cee507660c1c1908a831ff605bc173402f8b56003e2f0851b163e125c05f85330b1e0f742f6841f0941000e0018053005e003c4ae80bd128e146c1d980b5860e33b2017ccf70005003e5d68003800600bc02980b5001d03a639a80e8801f189c382800f075e31b422b8fd1212234540c640b580061c140d680030e0a085c76b80c7016a043c5348279071e3e72087ced7071a09cc0c687b6816b1c1410b8ed703560d8c139845b149d00be08782d9000600bc05a8341068602840a187c10bba0f120a1c3370e0a354484884a300e20bd432582051f5a0c8c11f80d10ee2110422d8c6d04ad02d608782d90f82043c00180b50502052c017816105b2014c0c982b1056a1c142ee85e70bd20f1484885a9094601c41438143035e) (q (ReplayFast.packedGroup 6 0x159c1de411d8d560a9439a84211a1e3674420811d01d22014346413b8b5231e421c82d6824304ec09081f9034e07c43f18472834f04ec09081f90f3e212c3d08be5043e04840fc81a70f41087e4a38951210631f42ef85c10e5a156209dc001024204ec10f83ef038201840dd81f90f420e6c1ce884b1eda08e421f421f8276048410f824b899e08de7b686a30c99087e000823102760fbc09081f90cca01843d0839d073607e43d0884b0f3e10fc7b6864d18f2111410f413b828604ea07cc7790d660d5c7268f2b0af6037c26e80f901ae3a4c5e684c2827704ec0e0812103f20fbc3d08061024207e40d3c2770f3d04ee1ab82d5024207e400084cf0f4216a41c981a7046e037c7c485110e9a152c2fd8db7024610ac2fb84c1049604ec28442d587de04840fc84cf0f4216a479581a70382018413bc39b024207e4425816700021994088827720ba2ff4395872d0b8210ca13bc39b02ce08e630a8b5703ff1ebc0eb406183f2212c26787a102ce25544a8861516ae01820d3c04d00020d5c35982f91e82097c10781eb0242069c67081f192921a8c4a841a799c22554598895080d325244a5806912a104860d38d9f0241071e4b681f112f9035662287790e6a18b435988eb18aa172c1c18e59002a03544dc41a78242050e1f784a08243050c090800105ba08e2090c14300021acc1f381ff05aa1acc39a862d0ef203c41c188eb0b963c3c2fd857501fa12c42b981a7018204840e341ff8e6a07fc622870901c2129c2a589e9199610ac420882a83ff0b7439a862d0dca1b9c2e78dd70bf607fc4158085044a2c3442041438d820004174827702860b7c6228df7000219940888ab085bf0ba4000827702861cd431686c10dca1b9c2e784571fe617ec1dc82df0652030c07180010cca3f1c2ee84b30b5204445b3414385d2000413b862d06ae1acc17c867107720bf43778c450e121e7c0a1804d1e822f2442089f908b60d7a0a1c5a900021d1c0a1840285fb1cd419f42778e6a0bcc13b8c4501c2129c6fb845484ef18b413b86e70b9e3fcc2fd8fcf01c219d404242f38e6a18b404382f285d30b74000411185fe044216fc3b906b20cac06880db0ce902e63bc87350c5a1acc47585cb15ca0e0c78785fb01fa12c405c42dd8ef21cd43168c710aaa0e941c1845b0d660c244fc42778c5a01bc255827685ab077437790b11ec20a8c00088210e6a1d6c16f8c7d195a346a11cd0b10546000463e8d1b040f02ec3f141db885224820e5c7db085101864a8810b0ab900060e580010786018416a823d082e2a8a0e5c001040e3d8415180610c7237643df8725043a352c13381cb12cd004e28083b2800300041a783af00c207b482a835a8003004c67b8000830f1dcc22d85fa80972a2c451817d0ee218ac25c87190a9619445034001800205c403081ed00262714392904b0e4e012c059c6270e06173c507407987360a84059865c80cf33a44ba86a9127d000603380130a9a0fbc03c80010a4901e611c81da80cf061c00980791132260c8278dc70f5e2c742f382ff138a14a41d6866700cd01e600980790026153408387af03b70f640ed426980de189c22b905f1af215d400f8e7115b61302120c3b900e20e3410585f9065503de54583b900e20e3410583851eca198c3b880f70245061e0c3806102c60fbc113cfc90a49061e00981870f5e371c82785e705fe0f644e285291b02019c00b88fe830f0184009816300f33f241ed8dc70f5e29141e5880d100e01e45df818705fe0f6467083771b0209a2009c061044e004c0f6848c844f254c34f81ed1261004e03080131296100c58e87a3163e254c52283ef03da24c419a812502fe0eb2009c06112a629140b1891b07de252400987bf0f821cc42f481ed075a24c4413821b808e08646e0401382c6004c48d416386b215ec45f401392a629141f781ed1262011c0098dab02bf0864120406180c2057c0b1834f078610945ae416382be058c4d0896312a2225466d81cb94aa072c3f18dd90fa2133432e416382be058c103c95312ca0e641038a5482c71a5c309810b000a13fc0b141cb879e2ffa0b1c15f0d2e184c085800500c225344a38b23065d057e030815f075e0d3c1b883970c260bfc278876a82bf0184580815f07de01840b1898f0212260a0b1c15f07de058a0afc3ef02be2e9452187bb209e0dac2d7837482bf0fbc030815f0622412c3fa869706d613fa051c4ab08ae14e4561832680c3028c0e580611ec2086c4d0896312a22254113421b839601847b080a305ba0ba444c821b12c90ba60e5806105ba1a5c002850a85bb3d844a9887d128e1a5c29088ef05da2ffc70b8754839715340e5422b9ca61d0c728406187de028c11589a112a2225482e89811eda0f6c5fe8a4505fe33845df87270f46168428380608457028c115895313061fd42de8dc717fa2c5469682ff0aa508ae05181638c261a5c1b5810b09fe058a113c98114aa2ffc2e284ba8437260c1cc8a5517fe17143fa8b5d166e08543b183f482c7254c4a5840312a237a458e8a450f462ce40928b1f0759028e2a681cb01463b1c002815f19ee254c49889510bda23bc5fe822b0ca5057e0af8ec7000a058c4d090551279058e3fa850b209e2c546e387af05fe14a42f3866e82bf3b1c002895312622544743817f043223bc58a8bfd148a) (ReplayFast.packedGroup 6 0x3d647968098817303f4089856a815711f47af8b050ae90266119824f1eb215d423d8f0f0006067c5a0408d8132023418b8a390342065454e40998d661de404687710bf60c5c62a847b002a15dc41a81991539023604382f90d661de4200808d0cfe1dca046c08b07061d7404284d91f72152a045c73b0a2a1d7203cc00700f21acc00083410fd201043bc808b013217ea020c77901f60104324861d18d1022e083800106821fa404a82310ef2022c1a783fd06e20ecc16484490d46290c3e080b90bba17a41e28577138a14c423087e51925022e04a82f90d6609b4045877900020d04046861d002a0e0c7318387044a034412d8325040a0ffc14184be811b1de4046809988f60e0c5608576811b03440608c1d0961022e3598779011a1cec23e8c550b4e35241c180f1112e1dc43ae864901a2030423783f1029d01e604a80f90a7901ce2288a2280d3001c3328069153608ec214897d12da26040e381910fea12d2030c35b06aa0f02003c0071ec2018431e800080c31534000808100c201e40394081868e0f0a03cc001014242b41a086b9047a08243a989b71eca1ac4501832b02da1104521812280e70004076834700020d344a3888112ca258c2de87c1163e179c03940618002028485680cf0af639343b785fb085618ec2b7405387860d441ad40078002001c0298059869a0f02029c007069e0ebc00083fd06960d6c0f68371020e0f1c5228a430f8210942f185e90a7a01cc1d9404b84c6263a012c6431f1d007e1a68920800f0fbc0008053007a001c02980250c720004652810707de0dec3d78dc720960f6c52281b90156271439281710682012c059801e8097037c277820b08ce022c2fe83bb0095009600080251949014e00381ed004a0004081834d123500968258a4507de041c78f800500a6371c1ed87af037202ac01282ff0845014e000907b129a25243e0832d0fe500f6202852506aa21e200fca9b1b8e1ebc00f85e320d601e200fc03d0f7a16f4032400787de00040038ca5020e10140038001194a0d04027805900c2371c00f86390f5e2e6c2ee808100a61e7c03c86f72071014e64d85bd00a624da03cc79f00f21e8a035c8ab00d60902040c001194a0d04381862704d209041dc89ed01b6080c550874d0131007e0038001194a019c00281270682013c0308b9b0bba02bc0888725003e1db40c08df708ae01c462282f70101044682e81250f7d007e08e8111003e18d424081810ade15dc22b80fb02360ee4829832b0dde07ac58e861e8223026409f8180809f013c0b1857b1d1a39346fb819b0b5212ac6db8e9300e2133c4f188ca800f018400081ed0206041c0038f1f000a10a44268001068204442bd8e8d01be39343b885a901ae36dc267879f13c6232c37783a282070d343d78dc7125221d44938a450fa5001e0f6800700c202bc030800717361774000834102de1db40c781fb0f2a0e4c1dd8c450205063e3b7876d031e130464c843b188a35e20c7c45708b60344573416f83da3c7c002800700c22e6c2ee85e702de063c392905d084e1efa0c7c635003e04740c0848108ae15bc2bb83b902362bfa0b7c09906c613042d4843b02de1e8c62283931af21dc431980d11f75026622d864f013106061b184c102de325209fc63310ae026208ec08f08de11d41b18629087605bc6228efc800f07b411880610a9a00041a0853d1e3e0134003811d0ede31c459f8120824b179c21341218bf6116c3b882f919220ae437288cb03c60b4c38381810e9e097208ec401095638f417841118af6100474684dd1c9902be0fc8dc7099e1e842de8c9b0b820e6c3d7888903ad01861f7800112a621f41bd81ed069a254448d83190c2629140bf8405061a14f40308bfd1296100c0d586c100770eb4092403986ae1f22000c03900020ff4521400180720004057811d078a0d3c1fe82ff00762e6c1758779084900ee17f83c7012a069c1ad83b314ce27142948e1f19c22efc1b283cb0422203c22e803b0d961daa007c51b0bc216ac58c800e815f00e41a7800105920ff4521811106e2299c3df87c1078e10943d78a6305ba0f142218b630e5a111421e83ab0796210c24f8265015e1032088c039069e000433287af07fa0bfc4e28111177e299c29486c50efa00ea01cc13f024200e40ee41218242000435582a500721894377838102fb0a8c520413f827e00e46cf413f8002048435582a5023a23ec03880e1094e152c229810f040603345ad8d10821f04fc09141038f46100c4e283d905fe1c946c2408b8a96151c32b84530a7d00e61f784a1011600e4087879e8073022c00081210d5604741f786250dde196c0be843907f62a6c37c86f702061e8c01c83d9177e27145cd839d14ce1cb40c7866e8073252c01c894c8207047408184028117000409081a70cf2022a0c6c0950d5604be312812e821f16a40908001080633845df89c51736083c39285dd031e0634087417d8d5618945248095025f10541de410399361e741ec89c505fe3f5a07fc7a30e8614ea04ac6ab0c4a0e0407f8209038a2a24545408b834e23ec1dc86ab054a01c407080cd025e05f42fd88ab0d5605f42fd8fe1054a23ec03880e104d6151c0b780c102060234045847f0129069e47d83b90d560a9403880e1019a04bc31284a70a9617f42a3845306b217ec09f826b0182)))) (q (q (ReplayFast.packedGroup 6 0x104c4ff855b1cce0562055c983095a02aa04dc5b5017a16dc44489371302260c47784ea813302644b34019807a041c00082a3003202e42d78c1d000e1bbc04d81f88173006401e82a3000202e42d7879f055a133a05cc00f024e00f400c82a300020c1c2d787a307262be47f983891226406c5b087848033003c0e0803d0546006404090ad011e02ec0dd842d016b326c04c8f6c8033000400781c1007a0a8c18380df01723cac16b80b51b6e02ec26080190f3e17740ae90cf0276327205cc5a9094e12ac267807102ba0f5a05ac12701be0a8c79582d702e236dc3b984c100323a4c748819f0bfe13ec4e540ab87421d5204cc6150f3e059c000836d1c3631e45ab810b00ba0c742ae884310460f4454a8aa3097a186457540819d8e02040478620810300144ae89371302260c7558a2111de2c5404c8754801f003c040404192ba26044c183470289003e05580b500820b340078b1c808302ac05a85af007a0a8c11881070002307402080070dde026e138809a816b0d7400083071c1e0e4c51340078a36001a055c0ab01030dc401e83c3078e041c000830706da0b24755808108b21f0453187bf14ce109405380cf076638a411484cd0fa216fc2498748815708c401e80ab015f023c125804183f200041b687a10082133c1d0839f1eda10fc1a383d10c3218545988b5707e5023e000806f80de01fe0ae807e80df00040ae830700de175c0528b85079229a41f587bf06c60684392808e81570d7400083071c1e0e4c733832103f21e8204dcf1f000a25744c0896d0486260c2ef8b150d763aac438865301331564235408f8dc6116c36d866d0ae101fe13d80c70c6a399c383860480df00041c98e670f4610b438385a9044500f603f800120c20ecc1ac8307074e0c940618baf00020e9c183803d1e9a0d6479c832506ce034422887171446019c03f806f0646026c3b98171003e104a03fc35900020c1c1d38325018641841f7807f0a4a3944444407f807a00041d383071e9a0d6479c832506ce03442288717144601bc191809b20c2041c2448773086e11840b8801f0ad211dc0ab84c106e600542d48781056609840008067060e0e9c19280c3064607ac31c83ef00fe1e8c29d89e70a6a00ac3b28b1f1a5a0f2c2d0845d146a0754108893e811b24d44ba833512ed01fe000893713060cd44c2801f02e101a628d8001074e02d201ec00120c20d6401e806906b60dc41bc83b308920b241d98001074e054403683c502ca2c940f5832b01862cec29d851d0a3e16fc234406d8002007c03a4069800200f483081c100c70fbc000836d0082008c29287db111101060fc84cf085a212c7b6864d02ce326c30a810b1666157201ec00120c20d641d381070fce00f41e3837105921124351807502a22ff400f83c5021a31e459281650dea02c40f582a1065616fc03f403d80021f9c31081cb004700041d3815d138e0f2414e87c0803f0e9c18382c2800f14cc015842880073a7c3d040018002000c7b08007054618f400090ad0d6602841a08779003e1f245cc87c30bf610ac0208bb0803f286c00ec7790d660e0c2e585fb01a200741fc8fba803b1acc00e87610eb20bd406a837e803b169c28b4003800600041bd803d06962c2a001c007012a00041a087e905f21acc01e80ab000601341358e6504be007400f85bd099e1e7c37782fc803b025409a801d0e4a2e9401184ab0db1008e20080710636129c2a3401d8d66021c17c875d0bb2334c200876f18d1000e01e8007012a02ac17c800106820234167809900061c9430e87bf07922cd41c9842c8007001c04a808d00020d0401e82cf013202ac08387e9004601b400e83bf09aa138403181bd011e18bc00181291e92068c034836880c7008c0038095011a00041a0803d059e026400e84e109aa0efc17c86b309b601b405c862f201e000c094812b015e102c3b78063065502e60118007012a02340008341007a0b3c055801d09c2135417c86b309b6041c3f485fb01a202bc7a48069003102be094840b1f75018e124868a803b008c17c80070d661d7426b84d90116165400083410fd200f404682cf013201bc141806d012a02ac0fc8063037a023c317800302523d242178c1d06d1000e06180af003a000c7828254815f02ac00083410bee10dc23089fd099e08dc7508f6c811f0344611812880c71acc00a8225097e224c1e484f9116e3c143e04023800e025401e80010682023416780990fd21acc1dc808f07e20dfc1c8838d040a399406180d100c61e5408f862f044a103c1f680dd079206940ce83690006008a047c3b905f21d7428b808f1f320a1454e81bf21be01c204cc2f90d660bf43388c450772036c0df8747155604a41c39006811b00f4003800106821fa417c86b3010e02343ae872501321872055c3fd084a1f0204cc0990156113c16b84fd095502ae06f85fb1846030427e84b081330ee45788b34811b037c03c83910a2e06fc7cc8aaa80f3136426b82d6807b000403c8007068200f435587c3025d00f60008079011a3294003834101a60dec3bc83ef01322e6c01e85dd015e1cd40c38180813300040468341194a034c06f857b1e5639346fb80d70b5236dc30e8c95099d02361a5835a80f3000403c8059000e02541a087e905f21acc026826d1e82139412f808d0466007c05580150172) (q (ReplayFast.packedGroup 6 0x133a005c01103f2000c3d084cf0462059c0fc884b087e3db45988615052e2d5c15083f3107e002c0e6849e8007000c00881048007000c00881f9002a000401287a1005607e41e68fa90c2a03c2015c015000e028400881f90132258a008c015000e1b04008802b09be3f24053801100020054037402b800e000c00886c1002a199411880a11f92023c015898112ba02e42ef8bff05de1d9c180830312da2ccc1f9803280230004001862d0e6a28bc00a800700220b140258007058a000418386e500b60cc4106808509523a02008c015007a00041838003000a1b0433280070462028414382631f92257c4b785df07a200445ff82ef10321d9c1808303166607cc019403d8002030402e4015802a018a01ac62d074e015402d8092802b00540fc8c1d002a001c01a84cf0b5200f41e4826b146e05da01ec0010006008c00384cf03f20e9c18387811fe60ca4061803d02762dc201ec00711ad00d6001801503f20004014cc1d004b1de41838fb3035e053431781490079008e00083a7000e0c1c359840105f2021c045837301aa0e2a00ac001000618b439a80150dde0e5200aca2f0bea016c1b981d101c20a22002c62d0ef2122c5644003800600545e381f9004603e4002879f0f42190c2db85b9073e00a4150807f047e26a2001c015178e07e4012802300062f1c0fc89a113463e042768b9e8007001c0008307058a000a002c00512c5008e00a802507de3dbc002c005178e07e4000836d0f3e1e840858b5702ce157200cc307074e05c47d984071fe6006200ac6c1002a00d4011800700562484721897c8047008c03d4035802a1b040128035000a020404d879f0f460a6c015895d01562602053c0070b5e00ac07d81da810300d403dc015004a0202025c70705210056000801500f6009402e86c10096037400280bb0f3e1e8c14d83a1000e029c03f84cb098e06a205dc001002a01ec012805d0d82012c06e80050b6e029e51082fb0bbe0adc4c6407f895a1d5202ec30706420574733805d0bad01ee0008041002a16bc0128007058a0004183879f0f461bbc1c986070fc2244c02ecff305a10106183832102ba399c05285d7035a09cc24a4015804a000406383a7060e00d40b88c6b00ba278c00a80410f3e1bbc02d8085080e236c0e88ff307521ba427b8f8a808305c42d7804080bb0e9c0fe83e504b10106000830718d60e9c003815d00fe05e41be80e6806b0004002803187de149400f402b8a3616d4000836d01761e8c29983a1073e00ac728879f099601741b08843101e062c20f807a804b00d45e381f901be0094118879f000a1e8462b804102ce0c2c018810b0c86029c3b540358d82037c012823101e6001402085b50a36394c3cf829b085202ec7288db1162e0314265865d006a0c0444340fb97d62572079c00101be009403740df804a00041f787e701e62f1c0fc800106da1e8400284cf0b8e171406f40f3800200943f383ef004602ee2da80bb0f3d037e2ae810b051a26844d18f810f49031e1f182790f0102ee28d85b500020db43d18533053600ac265822a804b009405d80c701be2f1c7d480f1800e09ac07940df8d82009405d8231000e030406e80a10096001406f402581e22f1c0008aad03d602ec063802481e3000418383a706ae079c076860d017605c463540bb818e02ec60e80f081f32f1c4d18f81068503ce3cf85a9176e1512078cbc701e21534063852d04621e7c0028c570f42059c321810b16ae0fcc1b0852b039e1daa05dc0c70002307405d40f1818e00041d3835703ce2ab407681eb0c1a03445e380f10c86085a078c00104420c1c20081e7074e001c255848903862ee42608a9d08de0dca068c001060e100438380d081db08840e840df828a0a1a06ec00702d5035e0f38aad03a205c40b940d597722a72063c005018e2eb429240d180020a2c0038307074e0d5c17c81e708020744303860d03a6113c254822f076a0dcc026841118da0972063c1f901830004003830705160c840ae8e67080201c41c580e1094e065a05dc30705160c840ae8e6700e2029415f40a7839e0fca032c4ab094e05d201ec3d708ce078200cc635071d003e0b88b9c800f001c01e825700020c1c0078019007a019405386250d560a940be40a780020c1c0078019007a001c1ad82c90d520194151845908261efc313872502a900ee15183070c4e05740e9815504a215d43708362800f003c00386250d563d9401d8001060e006401e867902f90226183862703be0a6456440078076003c01e82a3000e02241f484871749001e01e81070b5e001c48b403b80020c1c0078019007a00ec31286ab1eca05f4032c70315160ec40a080db019a30f2029c98f01e6263c4c189a90a3228943d4403b8076003c01e800102e22e741f4403b807a0004183800f003242b42a68639020e0a8c029803b14ce1efc392821d00ca3e44823826710c22c5c58e8eab05c618fc32e80a70a0500ee39480b907a200041b68933066a2c742de8b1f1a5a0f7c01d87a281730f444ae405380020c1c00c803d01be3934795859b094e2a2a00cc35d04121d4c79b400f807a003c00c837100a602e41d982c9007a0f0c0838eab08b2298c53387bf014e072459d40b98032037c01e800f06f2000422c8a4314c61efc3e083970e4a17747268f2b0af6094c6db84a70956) (ReplayFast.packedGroup 6 0xe9c00383070d5623ec152807100a2038409e83290cb209ac2a4400d801a00241e183af0006001c0008047058a125c1d78001008e0d6c10c80070e06077c14c81e503d604b4277400d8012000c0068033075e0004604835b04320e9c00383070e06077c14c81e503d604b4194400d8012000c0008c09002a010420940098012000c006800701410036000800718123292004c00900ba005c006800700063f2431c804905ca01840158984809301244ae400980ba000c029800880c308fc25a8667057901761f78031002d01461838fe0802f01440048003001a014c0018001060e3f8400b404b8e4a083c400401780960f341e9800700063f240008eab021a005c1e583ad00ba02fc1c987a10f46170c333405d8d561894104838114061bbc0a984f30f41014e0038001060e1aac02388fb054a0b14733807101c20c92028c0090006014400083071fc20fbc00680030d56189400384a300a604242f1858514c624841608b4517ee37346124053802e001c0018fc900020db44be8409163a1bbc37c8a23087203fa028c009034e000a006c0030012003401c404b896e257201cc6250d5608f438182a3058d003600481430002000c0f486ef0e1a34a43cf800d028216a419c402f860e00e431284210d561c0c39a83091b3a07a4372868d189226ec0ad402b8b6a394c58284f51b61003673383070019009e2558489098100365c28389028240b2004c009001a009c0178a8f0a5a00ac02e8053151e012c4c88fab098a03bc3df80770cd62c3a025c3d3162e186c6ec872f07aa0142017c027005e000a013c00d0012000c025802680a30eb41e586670f3e1e842e284f2808b001c000830700c1009e0038027218a17740158b1700ba3f2402883d300c61ca453383d3163a3aac0db86f90089018e30d8727091d01460038fc900ba01444d44061842a03ac1c980c301210176003892915fa24aa015c9651102259c7c8861b15ea1cbc1f08114804f000c31c85b50a36394c58280270536012458b8db1099600ac32e404b800e0004183803b1ca60e4c569809080771c0c31381d302ba00ec0d6857506c6134c733400d801a00245b780010006011c0038fc9218a012c75585e700ba24a4394893f135206dc17183d3008901760038fc900ba01465108a45036e3aac028405d9256284448c404b89ce2592023c2090d72162c1578a8b01c22eca006c003000208f40068047000600241518aa50439011e001823d0012001c0008965126624744ae804112b617b4023830502fe057a007c01f001d01260038fc900020db42da851b1ca610a43cf8db116a2132c293401582e23ecc0fb84b900ca152a004c3ef002a0024018c007044d002600180011812023400480071f92000c0008c09006224fc4d48047002e04345fe82750162199c15087a1013e1e42018c001000630241f7836d148a05fc5fe83ad00fa0eac41388231086086c4a08591208e186c57a8a350bba132423286f9030900be0078000802b000c00a80011812003200ac0071f9200c4000400d82e20222004c007125212744954003800600341e180090766001c1e08015078a0f4c1b88b2508860d4c1e381011d560434065802f06b60eb41e58845054211342d181b0805f001c1e083c306a60f1c11884590f7e1f043968130802b0004360800300120ecc00383c1001a0f0c1a98101005e3aac0ae8015075e01241e48b851cce0ec422b855080931efc5548536802b000c00483b3000e0f0400683c3020229bc755835306e20f1c309887109320eb41d583cb0a9a209c41e801506b6062422e850f197a0a8414a88c2802b0f0c118845904dd0036001800d078a00241d983c70152000c1b88009076600341e28b25002a001c1e083c7000201d45fe810d01622114025835b00920a842df81b3019202b2025c3a7060e1acc1ab817b0fd218bc02b814905cd005600183af001a0f1420b800906e2001c7528413041e0d5c17c8eb703d60592006c6c1000600241d98371005e01b2004c003001a095c00680150006002422183c500460d6c0018371000e0f041e38ba50bc2290c08685b100921cb41f083b70832112c0f784910ed5003600a800300120f1400383c1078e002c1cb804b07862c8c006835b08b22a8c0778ecd098a299c164872d0606118c153400d800e000c1e080150012002c1cb804b07860d4c33283c5078e08c422c8aa301de131419e872d06020c0c16484630019012e0018007002a0024005802300c20d6c1e28003072e001c1e08bf5078e10940868b4507ba020c5fb4015802a000c0048033882e2e9200ac0030012105c00a8aa3078500560018009082e0ebc1b8801506b608647a2401580020e9c0018009082e0c1c1ab81e708020c942558085091228ac2604009800e000c1e08001060e005400480051c860e5a004c0030012095c00a4009800600cc1ad83af00020864003806107de00541b883c1078e0db40bf8be908da0c1472183b7075a20ec4138dc1008e1784521821308e21244004403380020a2c06880d6802b0004020803d01820cdc1d3801902f2129c257855080230c1c1d3835703ce100407684ab0db218342a0848900f2138a005c0250001000e00a801103f2000c3d0884b099e059c00585b7017a16d41cf8985005708fc150400b802a001c00584df002207e400187a1016a))) (q (ReplayFast.packedGroup 6 0x40038009012a1aac15286ef00be108439a80e9006a2102004c001000a064c00480030002002c15880050326010c310400d800205a2005c001000600140c985bd06260dbc0008003000a003411981830326052c003877900160aec1a48df90556007c1168280801b0004001800503260c4c016800300020d64002814b0326001c3bc800b01a637e41558735001a21ac33b868a801b001c39a835901a60c2437686e708ae311438483b901b6337c195400b800600040028193000e117c58e40058002002c1588bad000e001447d86ab054a01c400984a70a96114c006810f013a0332006c00b000e00e4002400b8002001c00281a70016060c2c48007000a1aac00988fb077203340c6400b800241840b180f4800b00040068007000a0ac453b8235175a0092002c0010016060c00782351c860004001800f07de00341b6814b000e0a7c1ca82ab063e004415d828f0d4e2c540008003000a052c3cf833b0b860c3c2ae4011810e0042007c003000200340038779026e017c014400d80020a0467b81390002000c140814b000e0b741558b1500061fd46e3800503fd002e000800b05622eb4000800d00160ac4003802502d100360018001001a002c15882810546081c003400d8002002c0068307019e1432006c00b00020ac414083cf0546001c531823520560072005c00120c20a0467b8001001a41840058280801b0004001800705e6017c60e800120c20a0429e8138800f000400a800f000e003400083a703260c1c0da40078002001c00ac2b1175a0032003c001001a161c00780070c4e1c0c00685e1157e0c1c37285f518c20dcc7c58ca70511003e00085c9001b000400a849b00020034003816103da0aec00c800f0556000430d8235051e1a8451f400f802e003c00340198002005c003800f003500560038017001a005200bc00101b2000400b87250629005e003800d02e202ca006c001000e003400b803b0b31005e000800d05620a0400b8001001a0ac41408007047a0062006c001001a008400f805f0002000c58e81928043000414081d900020a044e28001000e1c0c313800d03da0aec39280b30dca1dbc22b800105020f6408b816100421dd40c1402186b201aa006c001000e058c0c18001000e0584006800f0556017c00d8003173e1774268400d8002001c0f682bb0692058410c8ce10501001e00080070a1a000400382b1175a000400382b1001a0b64010804100850086000855e801b000400382b10502005c021800d00020a04000801985b60aea00bc0010ac9003600680010006060c1588b2705010036000828105622bdc1e7855700023cac72680211b6e0c5463e87710e4a17740c04007800e000c00283ef0a490026147800119fa052a003c0010006001c00481930b7a0004006815d003e271c5328234801b133c00140098002001c0a5816100120aec34d800d14220aaa006c0410031002600383a7060e0d5c0f38aad08020c9425583210db218340ab80b7004e046454e40078002058414080070002000c002819302960a3c5ef8a45162a38940bf86fd073a025a003c001022e0a040b08007057600240c1800b8272000c1ac804e80130f643ba400780020a0409c800105020f640b08133000205840a5828f0d3214f40268357000e1dbc2fd8c7108b604844f18739090614bc1b183b91ac2067454e400780020d5c0a584010e0e028a002c0010569000e1498001800e00240058005001a0f041e180030d2a00041838fe1072e116402980ef088e1efc0258b0e801b00140018001001630241ad86a90591002e002800306e21a8c1644005800a0024005801700061a54152800d0c4a0004183817d0dde1e7c7f082e0802f00040058009005e0e9c1f7800d00061a5452482a5000e005c0e1814102922a2c03980f6802f001c0028ca50061003600580050012000c34a800700020c1c47d80131cce0c9400b82c4801700140e08002800b0014004862500061a541048a0300020e0438b8bb3008e001c07183b1047a0a946d981c2800b008c0058005000611cc1668bed0019008e0058005046202ba005c00500021f9c00585b500d1002e1ab800b000e0d5c0008009009a3d043f483a7060e18b400f815d05fa05e44e385d7188a0efc36d8c890d8e10dc336400b80020e9c003830700ae167419240058016008c00284ce801b000c00389270d46247a002c00900020c1c002800c804716bc005400d801a002433280030d82098c14386a312dd002e006803d099e003401e81f90b521e841c980090002003401e8023028e187400580030d2a001c18382a304d605dc63a85ff0a0a314c48981f505ea09fa011c307014a2e1453484b2801b008c004c003001211e41d740098006019c0158009047a082400680030d2a00041838b6f00661e8c1c9832905960912019c00d005616f45b7402b8012000c000804700cd004e07084b90499003600480030002302403340099e3e000e0018009001a004c1d98007078200041838fe1072e109472d4013800e00241e0800d076601641d783c7000600041838013078611645108afd152a01143df8a67076e0f2c1e287250c4e1c0c11e805500b60d6c766900d05da09f43b38303006e0394199841d08362d02009c009001a0ebc00180011812104c009800e801b000c00680530006003400bc0011812) (q (ReplayFast.packedGroup 1 0x14158800d0ef21894218843519ca32bc7c187610552091c01f40038002000c0028193000e0024355862500162acc11a400b8002000c0028193163a) (ReplayFast.packedGroup 0 0x2000c1008001000e002435580030546)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458208 : (runProg 6 (evenMask 217) (s2458208,get4 s2458208 0) p2458208).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h48 h58 h59 h61 h63 h64 h90 h91 h100 h105 h112 h120 h122 h125 h127 h188 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u56 := (R u120 Z2859 120)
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
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458208 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R u1 Z5 1),(R u1 Z5 1)⟩,Z878,Z1618,(R u48 Z2437 48)⟩,⟨⟨(R u71 Z302 71),Z3913,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1054 u69 69),(R Z1795 u100 100),Z2636⟩,⟨⟨(R Z524 u91 91),Z3997,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z1999 71),(R Z2777 u56 56)⟩,⟨⟨(R u7 Z691 7),Z4116,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,(R (R Z2270 u100 100) u112 112),Z3085⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z925,(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3933,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1091 70),(R Z1875 u5 5),Z2657⟩,⟨⟨Z566,Z4021,Z566,Z566⟩,(R u90 Z1312 90),(R u57 Z2076 57),Z2797⟩,⟨⟨(R u71 Z729 71),Z4147,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1497,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3663,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z975 u148 148),Z1701,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z417 u105 105),(R Z3955 u100 100),(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2700⟩,⟨⟨Z616,Z4043,Z616,Z616⟩,Z1375,Z2158,Z2845⟩,⟨(R Z787 u112 112),Z1523,(R u48 Z2343 48),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1004,Z1746,(R Z2592 u122 122)⟩,⟨⟨(R u90 Z466 90),Z3975,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1168,(R u70 Z1951 70),Z2742⟩,⟨⟨(R u6 Z648 6),Z4093,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1417 90),Z2202,(R u120 Z2910 120)⟩,⟨(R u65 Z832 65),(R u63 (R u27 Z1553 27) 63),(R u63 (R u48 Z2385 48) 63),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3425,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u90 Z886 90),Z1626,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3917,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1060 6),Z1803,Z2641⟩,⟨⟨Z528,Z4003,Z528,Z528⟩,(R u121 (R u90 Z1251 90) 121),(R u71 Z2004 71),(R u120 Z2783 120)⟩,⟨⟨(R u7 Z700 7),Z4121,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1476 u125 125),(R (R Z2275 u100 100) u112 112),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z945 u91 91),(R u1 Z1658 1),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z373 1),Z3939,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1099 70),Z1884,Z2667⟩,⟨⟨Z576,Z4026,Z576,Z576⟩,(R (R u90 Z1320 90) u122 122),(R u57 Z2083 57),Z2819⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,Z1509,Z2329,Z3198⟩⟩,⟨⟨⟨Z162,Z3697,Z162,Z162⟩,Z980,Z1710,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z434,Z3959,Z434,Z434⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2712⟩,⟨⟨Z625,(R Z4078 u100 100),Z625,Z625⟩,(R u27 Z1383 27),(R (R Z2167 u105 105) u122 122),(R u120 Z2891 120)⟩,⟨Z792,Z1534,Z2360,Z3303⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3896,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1027 u5 5),Z1752,Z2607⟩,⟨⟨Z478,Z3981,Z478,Z478⟩,Z1191,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R u70 Z661 70),Z4099,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1421,Z2213,(R u57 Z2928 57)⟩,⟨Z840,(R (R Z1583 u91 91) u127 127),(R u63 (R u48 Z2392 48) 63),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u27 Z900 27),Z1635,Z2488⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3921,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1069 6),(R (R Z1821 u44 44) u164 164),Z2645⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4009,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u90 Z1296 90),(R u48 Z2022 48),Z2787⟩,⟨⟨(R u7 Z706 7),Z4127,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1480 u125 125),(R (R Z2299 u61 61) u173 173),(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3599,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z951,(R u65 Z1679 65),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z383 1),Z3943,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1892,(R u120 Z2678 120)⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,(R u27 Z1334 27),Z2126,(R u63 Z2824 63)⟩,⟨⟨Z751,Z4160,Z751,Z751⟩,(R u90 Z1513 90),(R u48 Z2333 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3811,(R u6 Z255 6),(R u6 Z255 6)⟩,Z992,Z1725,Z2577⟩,⟨⟨(R u90 Z450 90),Z3965,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R Z631 u69 69),Z4083,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1393,Z2183,(R u120 Z2898 120)⟩,⟨(R u1 Z802 1),(R u63 (R u27 Z1541 27) 63),Z2365,Z3317⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3901,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1037,Z1768,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u27 Z490 27),Z3989,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u120 Z1198 120),(R u7 Z1976 7),Z2758⟩,⟨⟨(R u70 Z670 70),(R Z4104 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1450 u61 61) u157 157),(R Z2218 u105 105),(R u121 Z2943 121)⟩,⟨Z858,Z1590,(R u63 Z2399 63),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z907 27),Z1639,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3927,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1076 6),Z1852,Z2650⟩,⟨⟨Z556,Z4015,Z556,Z556⟩,(R u90 Z1301 90),(R u57 Z2067 57),(R u120 Z2792 120)⟩,⟨⟨(R u71 Z721 71),Z4134,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1485,Z2304,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z957,Z1693,Z2541⟩,⟨⟨(R u65 Z402 65),Z3951,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1118 7),(R Z1902 u69 69),(R u120 Z2686 120)⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R Z2142 u58 58) u170 170),(R u120 Z2836 120)⟩,⟨Z760,(R u90 Z1518 90),Z2339,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3820,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1000,(R Z1742 u100 100),Z2586⟩,⟨⟨(R u90 Z457 90),Z3969,(R u90 Z457 90),(R u90 Z457 90)⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2732⟩,⟨⟨(R u6 Z641 6),Z4088,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u90 Z1413 90),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2906 120)⟩,⟨(R u65 Z824 65),(R u63 (R u27 Z1547 27) 63),(R Z2379 u112 112),Z3321⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3905,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1045,Z1784,Z2625⟩,⟨⟨Z504,Z3993,Z504,Z504⟩,(R u120 Z1207 120),(R u71 Z1991 71),Z2762⟩,⟨⟨(R u70 Z677 70),(R Z4110 u100 100),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,Z2252,(R u121 Z3039 121)⟩,⟨Z872,(R (R Z1612 u64 64) u160 160),(R (R Z2429 u112 112) u127 127),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u90 Z880 90),Z1620,(R u48 Z2439 48)⟩,⟨⟨(R u71 Z303 71),Z3914,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1055 u69 69),(R Z1796 u100 100),Z2638⟩,⟨⟨(R Z525 u91 91),Z3998,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2000 71),(R u120 Z2780 120)⟩,⟨⟨(R u7 Z694 7),Z4117,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R (R Z2271 u100 100) u112 112),Z3086⟩⟩,⟨⟨⟨Z35,Z3524,Z35,Z35⟩,Z928,(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3934,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1093 70),Z1880,Z2661⟩,⟨⟨Z569,Z4022,Z569,Z569⟩,(R (R u90 Z1317 90) u122 122),(R u57 Z2078 57),Z2804⟩,⟨⟨(R u71 Z730 71),Z4148,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1502 u26 26),(R Z2326 u125 125),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3670,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z976 u148 148),Z1704,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z421,(R Z3956 u100 100),Z421,Z421⟩,(R u7 Z1127 7),(R u6 Z1918 6),Z2703⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,(R u27 Z1380 27),Z2161,(R Z2858 u127 127)⟩,⟨(R Z789 u112 112),(R u90 Z1525 90),(R u48 Z2345 48),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3866,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1013,Z1748,(R Z2593 u122 122)⟩,⟨⟨Z469,Z3976,Z469,Z469⟩,Z1174,Z1952,Z2745⟩,⟨⟨(R u6 Z650 6),Z4095,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1418,Z2203,(R u120 Z2911 120)⟩,⟨(R u65 Z834 65),Z1562,(R u63 (R u48 Z2388 48) 63),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u90 Z889 90),Z1629,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3918,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1063 6),Z1806,Z2642⟩,⟨⟨Z532,Z4004,Z532,Z532⟩,(R u121 (R u90 Z1252 90) 121),Z2005,Z2784⟩,⟨⟨(R u7 Z701 7),Z4123,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1477 u125 125),Z2276,Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3547,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z948 u91 91),(R u65 Z1670 65),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z376 1),Z3940,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1100 70),Z1886,(R u120 Z2674 120)⟩,⟨⟨Z577,Z4027,Z577,Z577⟩,(R (R u90 Z1321 90) u122 122),Z2086,(R u63 Z2820 63)⟩,⟨⟨Z745,Z4155,Z745,Z745⟩,Z1510,(R u48 Z2330 48),Z3199⟩⟩,⟨⟨⟨Z163,Z3703,Z163,Z163⟩,Z981,Z1716,Z2570⟩,⟨⟨(R Z442 u26 26),Z3960,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2713⟩,⟨⟨(R Z627 u69 69),Z4079,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1384 27),(R (R Z2168 u105 105) u122 122),(R u120 Z2892 120)⟩,⟨(R u1 Z795 1),(R u27 Z1535 27),Z2361,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3897,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1032,Z1754,Z2613⟩,⟨⟨(R u27 Z480 27),Z3982,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u120 Z1193 120),(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨(R u70 Z664 70),Z4100,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1426 u91 91),Z2214,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z845,(R (R Z1585 u91 91) u127 127),(R u63 Z2394 63),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,Z902,Z1636,(R u57 Z2490 57)⟩,⟨⟨Z315,Z3922,Z315,Z315⟩,(R u6 Z1071 6),(R (R Z1823 u44 44) u164 164),Z2646⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4010,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u90 Z1297 90),(R Z2034 u56 56),Z2788⟩,⟨⟨(R u71 Z714 71),Z4129,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1481,(R (R Z2300 u61 61) u173 173),(R Z3100 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3602,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z952,(R u65 Z1682 65),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z386 1),Z3944,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1110,Z1895,(R u120 Z2680 120)⟩,⟨⟨(R Z601 u5 5),Z4035,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u27 Z1336 27),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z2829 u56 56)⟩,⟨⟨(R u48 Z752 48),Z4165,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u90 Z1514 90),Z2334,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3816,(R u6 Z256 6),(R u6 Z256 6)⟩,Z995,Z1727,Z2579⟩,⟨⟨Z451,Z3966,Z451,Z451⟩,(R u71 Z1150 71),(R u70 Z1940 70),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z633,Z4084,Z633,Z633⟩,Z1394,Z2185,(R u120 Z2900 120)⟩,⟨(R u1 Z804 1),(R u63 Z1543 63),Z2372,Z3318⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3902,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1039,Z1769,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u27 Z493 27),Z3990,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1200,(R u7 Z1977 7),Z2759⟩,⟨⟨(R u70 Z673 70),(R Z4106 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1451 u61 61) u157 157),(R Z2219 u105 105),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R Z866 u26 26),Z1601,(R u63 Z2401 63),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3500,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z913 27),Z1640,(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3928,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1077 6),Z1860,Z2651⟩,⟨⟨Z557,Z4018,Z557,Z557⟩,(R u90 Z1303 90),(R u57 Z2070 57),(R u120 Z2793 120)⟩,⟨⟨(R u71 Z723 71),Z4135,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1490,Z2306,Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3645,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z963,Z1695,Z2547⟩,⟨⟨(R u65 Z405 65),Z3952,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1120 7),Z1905,Z2688⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2838 120)⟩,⟨Z768,(R u90 Z1519 90),(R u48 Z2340 48),(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3823,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1001,(R Z1743 u100 100),(R Z2588 u122 122)⟩,⟨⟨(R u90 Z459 90),Z3970,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2736⟩,⟨⟨(R u6 Z642 6),(R Z4090 u100 100),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u90 Z1414 90),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2907 120)⟩,⟨(R u65 Z826 65),(R u63 Z1549 63),(R Z2381 u112 112),Z3322⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3906,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1048,Z1786,Z2630⟩,⟨⟨Z507,Z3994,Z507,Z507⟩,Z1210,(R u71 Z1993 71),Z2770⟩,⟨⟨(R u70 Z679 70),(R Z4111 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,Z2253,(R (R Z3050 u91 91) u127 127)⟩,⟨(R u90 Z873 90),(R (R Z1613 u64 64) u160 160),(R (R Z2431 u112 112) u127 127),Z3388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3417,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u90 Z882 90),Z1622,(R u48 Z2444 48)⟩,⟨⟨(R u71 Z308 71),(R Z3915 u100 100),(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1056 u69 69),(R Z1797 u100 100),Z2639⟩,⟨⟨(R Z526 u91 91),Z4001,(R Z526 u91 91),(R Z526 u91 91)⟩,(R u57 Z1235 57),(R u71 Z2002 71),(R u120 Z2781 120)⟩,⟨⟨(R u7 Z695 7),Z4118,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R Z2273 u100 100),Z3087⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3525,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z931,(R u1 Z1653 1),(R u121 Z2516 121)⟩,⟨⟨Z368,Z3935,Z368,Z368⟩,(R u70 Z1095 70),Z1881,Z2662⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,(R (R u90 Z1318 90) u122 122),(R u57 Z2080 57),Z2806⟩,⟨⟨(R u71 Z732 71),Z4150,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1506 u26 26),(R (R Z2327 u105 105) u125 125),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z977 u148 148),Z1705,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z425,Z3957,Z425,Z425⟩,(R u7 Z1129 7),(R u6 Z1920 6),Z2704⟩,⟨⟨Z619,Z4046,Z619,Z619⟩,(R u27 Z1381 27),(R (R Z2164 u105 105) u122 122),(R u120 Z2887 120)⟩,⟨(R Z790 u112 112),(R u90 Z1526 90),Z2346,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3868,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1022,Z1749,Z2594⟩,⟨⟨Z474,Z3979,Z474,Z474⟩,(R Z1186 u56 56),Z1958,(R Z2747 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4096,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1419,Z2204,(R u57 Z2926 57)⟩,⟨(R u65 Z835 65),Z1563,(R u48 Z2389 48),Z3351⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3443,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z894,Z1631,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z312 71),Z3919,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1065 6),Z1812,Z2643⟩,⟨⟨Z533,Z4005,Z533,Z533⟩,(R u121 Z1260 121),Z2011,Z2785⟩,⟨⟨(R u7 Z703 7),Z4125,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2278,Z3097⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z949 u91 91),(R u65 Z1673 65),(R u121 Z2525 121)⟩,⟨⟨(R u1 Z377 1),Z3941,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1102 70),Z1889,Z2675⟩,⟨⟨Z578,Z4029,Z578,Z578⟩,(R u27 Z1328 27),Z2117,(R u63 Z2821 63)⟩,⟨⟨(R u48 Z746 48),Z4156,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1511,(R u48 Z2331 48),Z3200⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3756,(R Z189 u100 100),(R Z189 u100 100)⟩,Z988,Z1718,Z2571⟩,⟨⟨(R Z446 u26 26),Z3961,(R Z446 u26 26),(R Z446 u26 26)⟩,(R u71 Z1144 71),(R u6 Z1925 6),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z628 u69 69),Z4080,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1385 27),Z2170,(R u120 Z2894 120)⟩,⟨(R u1 Z798 1),Z1536,Z2362,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3899,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1034,Z1760,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z481,Z3987,Z481,Z481⟩,Z1194,(R u7 Z1973 7),(R Z2752 u125 125)⟩,⟨⟨(R u70 Z667 70),(R Z4102 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2216,(R u121 Z2936 121)⟩,⟨Z846,(R (R Z1586 u91 91) u127 127),(R u63 Z2396 63),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z903 27),Z1637,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3925,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1073 6),(R (R Z1824 u44 44) u164 164),Z2647⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4011,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u90 Z1298 90),(R u120 Z2040 120),(R u120 Z2790 120)⟩,⟨⟨(R u71 Z717 71),Z4130,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1483,(R (R Z2301 u61 61) u173 173),(R Z3101 u122 122)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,Z953,(R u65 Z1685 65),(R u121 Z2532 121)⟩,⟨⟨(R u65 Z396 65),Z3945,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),(R Z1900 u69 69),Z2682⟩,⟨⟨(R Z602 u5 5),(R Z4036 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1339 27),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u120 Z2833 120)⟩,⟨(R u48 Z755 48),Z1516,Z2335,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3817,(R u6 Z257 6),(R u6 Z257 6)⟩,Z998,Z1736,Z2580⟩,⟨⟨(R u90 Z453 90),Z3967,(R u90 Z453 90),(R u90 Z453 90)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2729⟩,⟨⟨(R u6 Z635 6),Z4085,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,Z2188,(R u120 Z2902 120)⟩,⟨(R Z814 u145 145),(R u63 Z1544 63),Z2374,Z3319⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3903,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1041,Z1772,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z496,(R Z3991 u100 100),Z496,Z496⟩,(R u120 Z1202 120),(R u7 Z1978 7),Z2760⟩,⟨⟨(R u70 Z674 70),(R Z4107 u100 100),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1452 u61 61) u157 157),(R Z2220 u105 105),(R u121 Z3027 121)⟩,⟨(R Z870 u26 26),(R (R Z1609 u64 64) u160 160),Z2419,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z916 27),(R u1 Z1644 1),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3929,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1086 70),Z1869,Z2655⟩,⟨⟨Z563,Z4019,Z563,Z563⟩,(R u90 Z1307 90),(R u57 Z2072 57),(R u120 Z2794 120)⟩,⟨⟨(R u71 Z726 71),Z4137,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1491,Z2311,Z3178⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z972 u148 148),Z1696,Z2553⟩,⟨⟨(R u65 Z408 65),Z3953,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1122 7),(R u6 Z1912 6),(R u120 Z2691 120)⟩,⟨⟨Z612,Z4041,Z612,Z612⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2154,(R u120 Z2839 120)⟩,⟨Z771,(R u90 Z1520 90),(R u48 Z2341 48),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3824,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1002,Z1744,(R Z2589 u122 122)⟩,⟨⟨Z460,Z3973,Z460,Z460⟩,Z1158,(R u70 Z1949 70),Z2738⟩,⟨⟨(R u6 Z644 6),Z4091,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1415 90),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2908 120)⟩,⟨(R u65 Z828 65),(R u63 Z1550 63),Z2382,Z3323⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3911,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1051 u69 69),Z1789,Z2632⟩,⟨⟨Z513,Z3995,Z513,Z513⟩,Z1216,(R u71 Z1994 71),Z2771⟩,⟨⟨Z682,Z4113,Z682,Z682⟩,Z1459,Z2259,Z3052⟩,⟨Z875,Z1614,(R (R Z2432 u112 112) u127 127),Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3422,(R u1 Z15 1),(R u1 Z15 1)⟩,Z884,Z1624,(R u48 Z2450 48)⟩,⟨⟨(R u71 Z309 71),(R Z3916 u100 100),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1057,Z1800,Z2640⟩,⟨⟨Z527,Z4002,Z527,Z527⟩,(R u121 (R u90 Z1249 90) 121),(R u71 Z2003 71),(R u120 Z2782 120)⟩,⟨⟨(R u7 Z697 7),Z4120,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,(R (R Z2274 u100 100) u112 112),Z3088⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z937,(R u1 Z1655 1),(R u121 Z2519 121)⟩,⟨⟨(R u1 Z370 1),Z3936,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1097 70),Z1883,Z2663⟩,⟨⟨Z575,Z4025,Z575,Z575⟩,(R (R u90 Z1319 90) u122 122),(R u57 Z2081 57),(R u63 Z2817 63)⟩,⟨⟨Z735,Z4151,Z735,Z735⟩,(R u90 Z1508 90),(R (R Z2328 u105 105) u125 125),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,Z978,Z1707,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z428,Z3958,Z428,Z428⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2706⟩,⟨⟨Z622,Z4077,Z622,Z622⟩,(R u27 Z1382 27),(R (R Z2166 u105 105) u122 122),(R u120 Z2890 120)⟩,⟨(R Z791 u112 112),Z1531,Z2348,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3895,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1025 u5 5),Z1751,Z2601⟩,⟨⟨(R u27 Z477 27),Z3980,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1187 u56 56),(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4097,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1420,Z2205,(R u57 Z2927 57)⟩,⟨(R u65 Z837 65),(R (R Z1582 u91 91) u127 127),(R u63 (R u48 Z2390 48) 63),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,Z898,Z1634,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1067 6),(R (R Z1820 u44 44) u164 164),Z2644⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,(R u121 Z1261 121),(R u48 Z2016 48),Z2786⟩,⟨⟨(R u7 Z704 7),Z4126,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),(R (R Z2297 u61 61) u173 173),Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3598,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z950 u91 91),(R u65 Z1676 65),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z379 1),Z3942,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1103 70),Z1890,Z2677⟩,⟨⟨Z579,Z4030,Z579,Z579⟩,(R u27 Z1333 27),Z2122,(R u63 Z2823 63)⟩,⟨⟨(R u48 Z749 48),Z4159,(R u48 Z749 48),(R u48 Z749 48)⟩,(R u90 Z1512 90),(R u48 Z2332 48),Z3204⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3810,(R Z190 u100 100),(R Z190 u100 100)⟩,Z990,Z1724,Z2573⟩,⟨⟨Z448,Z3962,Z448,Z448⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z630 u69 69),Z4081,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1392,Z2181,(R u120 Z2896 120)⟩,⟨(R u1 Z800 1),(R u63 Z1538 63),Z2363,(R (R Z3313 u112 112) u127 127)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3900,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1035,Z1763,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u27 Z484 27),Z3988,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u120 Z1196 120),(R u7 Z1974 7),Z2753⟩,⟨⟨(R u70 Z668 70),(R Z4103 u100 100),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,(R Z2217 u105 105),(R u121 Z2938 121)⟩,⟨Z849,Z1587,(R u63 Z2398 63),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3491,(R u65 Z26 65),(R u65 Z26 65)⟩,Z905,Z1638,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3926,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1074 6),(R (R Z1825 u44 44) u164 164),Z2649⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4012,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u90 Z1300 90),(R (R Z2059 u100 100) u112 112),(R u120 Z2791 120)⟩,⟨⟨(R u71 Z720 71),Z4133,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1484,(R (R Z2302 u61 61) u173 173),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3632,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z954,(R Z1687 u105 105),Z2537⟩,⟨⟨(R u65 Z399 65),Z3946,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),(R Z1901 u69 69),(R u120 Z2684 120)⟩,⟨⟨Z607,Z4037,Z607,Z607⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u120 Z2835 120)⟩,⟨(R u48 Z758 48),Z1517,Z2337,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3818,(R u6 Z258 6),(R u6 Z258 6)⟩,Z999,(R Z1741 u100 100),Z2583⟩,⟨⟨Z454,Z3968,Z454,Z454⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2730⟩,⟨⟨(R u6 Z638 6),Z4087,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u90 Z1412 90),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2903 120)⟩,⟨(R u65 Z821 65),(R u27 Z1546 27),(R Z2377 u112 112),Z3320⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3904,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1043,Z1783,Z2623⟩,⟨⟨Z501,(R Z3992 u100 100),Z501,Z501⟩,(R u120 Z1204 120),(R u71 Z1988 71),Z2761⟩,⟨⟨(R u70 Z676 70),(R Z4108 u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1454 u61 61) u157 157),(R Z2222 u105 105),(R u121 Z3028 121)⟩,⟨(R Z871 u26 26),(R (R Z1610 u64 64) u160 160),Z2421,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3505,(R u65 Z33 65),(R u65 Z33 65)⟩,Z921,(R u1 Z1647 1),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3930,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1089 70),(R Z1874 u5 5),Z2656⟩,⟨⟨Z564,(R Z4020 u100 100),Z564,Z564⟩,(R u90 Z1309 90),(R u57 Z2074 57),Z2796⟩,⟨⟨(R u71 Z727 71),Z4138,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1496,(R (R Z2323 u105 105) u125 125),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3661,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z973 u148 148),Z1698,Z2560⟩,⟨⟨(R u65 Z411 65),Z3954,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1124 7),(R u6 Z1914 6),(R Z2697 u100 100)⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2156,Z2844⟩,⟨Z777,Z1522,(R u48 Z2342 48),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3825,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1003,(R Z1745 u100 100),(R Z2591 u122 122)⟩,⟨⟨(R u90 Z463 90),Z3974,(R u90 Z463 90),(R u90 Z463 90)⟩,Z1163,(R u70 Z1950 70),Z2739⟩,⟨⟨(R u6 Z647 6),Z4092,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u90 Z1416 90),Z2201,(R u120 Z2909 120)⟩,⟨(R u65 Z830 65),(R u63 (R u27 Z1552 27) 63),(R u48 Z2383 48),Z3325⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1053 u69 69),(R Z1794 u100 100),Z2633⟩,⟨⟨(R Z521 u91 91),Z3996,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z1997 71),(R Z2776 u56 56)⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1460,Z2265,Z3083⟩,⟨(R u90 Z876 90),Z1617,(R (R Z2433 u112 112) u127 127),Z3412⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458208 ok2458208)
