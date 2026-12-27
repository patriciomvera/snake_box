import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2453191 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 130857454665904) (lf 155653) (lf 155653)) (node (lf 55528088969251) (lf 11274879016) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 68725987057755)) (node (node (lf 385055) (lf 3195157) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 138553766936676) (lf 58827831894059) (lf 58827831894059)) (lf 15369543875) (lf 9371954918371161129118)) (node (node (lf 118208171548823) (lf 3318163) (lf 118208171548823) (lf 118208171548823)) (lf 1450159) (lf 7315628109) (lf 128108474179749)) (node (node (lf 14832345243) (lf 12483354682) (lf 14832345243) (lf 14832345243)) (lf 1515673) (lf 14832787605) (lf 68726792478797))) (node (node (node (lf 1597603) (lf 136904768684216) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 126455917625396) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 14832853149)) (node (node (lf 270353) (lf 3227941) (lf 270353) (lf 270353)) (lf 1053944579064430763) (lf 127007486173379) (lf 123710025179345)) (node (node (lf 252219172996694036) (lf 3219847) (lf 252219172996694036) (lf 252219172996694036)) (lf 1466531) (lf 6375989323) (lf 128108608643239)) (node (node (lf 4228112407) (lf 16644104312) (lf 4228112407) (lf 4228112407)) (lf 34638710399019) (lf 51682885648406) (lf 16980484325))) (node (node (node (lf 1122439) (lf 8523726910) (lf 1122439) (lf 1122439)) (node (lf 11342766243) (lf 14630469704) (lf 11342766243) (lf 11342766243)) (lf 855787295642878112) (lf 53332690001999)) (node (node (lf 3025491222364862709779) (lf 3178813) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 11879686309) (lf 1663051) (lf 6778806339)) (node (node (lf 7969822190145161560200) (lf 12483338298) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 8781650092566125297862) (lf 136904835915945)) (node (node (lf 53328528777241) (lf 14362484822) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 14564384921) (lf 13503516619794991923246))) (node (node (node (lf 1286289) (lf 3326211) (lf 1286289) (lf 1286289)) (node (lf 252227970163589128) (lf 123159932829786) (lf 252227970163589128) (lf 252227970163589128)) (lf 13624713411) (lf 123710025195679)) (node (node (lf 10268876947) (lf 3293515) (lf 10268876947) (lf 10268876947)) (lf 7449600047) (lf 129206509461699) (lf 15772442787)) (node (node (lf 120409073868947) (lf 16644087928) (lf 120409073868947) (lf 120409073868947)) (lf 104465954128022) (lf 6107586627) (lf 495454789460115498)) (node (node (lf 6644080675) (lf 17046839422) (lf 6644080675) (lf 6644080675)) (lf 11658900734477227884572) (lf 423388948615217178) (lf 140203773452495)))) (node (node (node (node (lf 286739) (lf 679987) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 68725987057741)) (node (node (lf 1302673) (lf 3211543) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 138553901154406) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 47833655337027) (lf 53332690051153)) (node (node (lf 14429642899) (lf 3309923) (lf 14429642899) (lf 14429642899)) (lf 1450153) (lf 14832738507) (lf 1044961022799544484)) (node (node (lf 12684861589) (lf 14362402902) (lf 12684861589) (lf 12684861589)) (lf 16711622809) (lf 14832672917) (lf 13429788191944845590572))) (node (node (node (lf 172037) (lf 8389492796) (lf 172037) (lf 172037)) (node (lf 8412526037914533249156) (lf 139650057355316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325167) (lf 16980386013)) (node (node (lf 1319057) (lf 3227943) (lf 1319057) (lf 1319057)) (lf 4094009387) (lf 1035941177349128326) (lf 123709890961569)) (node (node (lf 88520954929301) (lf 1106053) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 7449862223) (lf 127008828350631)) (node (node (lf 10805829783) (lf 17046757502) (lf 10805829783) (lf 10805829783)) (lf 279256166205636650) (lf 119311441748119) (lf 16980484269))) (node (node (node (lf 1122313) (lf 17114710206) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 15704342600) (lf 15503532199) (lf 15503532199)) (lf 104465954111648) (lf 69825498701855)) (node (node (lf 10403111059) (lf 3244351) (lf 10403111059) (lf 10403111059)) (lf 15906349229) (lf 58829979639883) (lf 6913024035)) (node (node (lf 50031738707987) (lf 14362386518) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 53331750395977) (lf 1117020816129425576)) (node (node (lf 10805829785) (lf 15033573472) (lf 10805829785) (lf 10805829785)) (lf 855787295844155546) (lf 16711950553) (lf 16040943823))) (node (node (node (lf 1417349) (lf 3195149) (lf 1417349) (lf 1417349)) (node (lf 128104984289447) (lf 136354072559706) (lf 128104984289447) (lf 128104984289447)) (lf 14161600707) (lf 140202833862863)) (node (node (lf 10537345173) (lf 3293521) (lf 10537345173) (lf 10537345173)) (lf 11745452199) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 1946378261) (lf 17046741118) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 1794259) (lf 131407411765419)) (node (node (lf 11208532131) (lf 10201137176) (lf 11208532131) (lf 11208532131)) (lf 16980091067) (lf 122610379350219) (lf 16040960177)))) (node (node (node (node (lf 1204357) (lf 1728691) (lf 1204357) (lf 1204357)) (node (lf 95119098552483) (lf 138549740404776) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 12839492372788972978204)) (node (node (lf 1433735) (lf 3195163) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 139653681234026) (lf 129204227498147) (lf 129204227498147)) (lf 56630687899719) (lf 53332622934096)) (node (node (lf 13745439023113) (lf 3342701) (lf 13745439023113) (lf 13745439023113)) (lf 3557187603) (lf 14832738501) (lf 61029808365639)) (node (node (lf 1302559) (lf 15033491552) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 118761350267028) (lf 16980484331))) (node (node (node (lf 1220741) (lf 16980476124) (lf 1220741) (lf 1220741)) (node (lf 25841275035683) (lf 123157785346106) (lf 25841275035683) (lf 25841275035683)) (lf 12819341473) (lf 16980353229)) (node (node (lf 1543675923) (lf 3244331) (lf 1543675923) (lf 1543675923)) (lf 7315267629) (lf 44535120453641) (lf 8302034753247350751392)) (node (node (lf 101715631349909) (lf 1187973) (lf 101715631349909) (lf 101715631349909)) (lf 270246767524986916) (lf 14966989007) (lf 1044962122311188646)) (node (node (lf 12819095707) (lf 11275477032) (lf 12819095707) (lf 12819095707)) (lf 279255615845777434) (lf 122609976533143) (lf 1957999))) (node (node (node (lf 756683911430455428) (lf 3162371) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 15503581351) (lf 119861129461846) (lf 15503581351) (lf 15503581351)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3178821) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3288719399) (lf 12175328519692063694914) (lf 15504023779)) (node (node (lf 102815008792731) (lf 15033475168) (lf 102815008792731) (lf 102815008792731)) (lf 12416606375) (lf 14027448525) (lf 61030211084331)) (node (node (lf 123705863938201) (lf 15436226662) (lf 123705863938201) (lf 123705863938201)) (lf 33539064504365) (lf 1117015867454570648) (lf 16040911023))) (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 6789194545579406164104) (lf 126458870415456) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1613893) (lf 122610245099679)) (node (node (lf 1237015) (lf 3277139) (lf 1237015) (lf 1237015)) (lf 16040452263) (lf 5167996997) (lf 55531914428452)) (node (node (lf 4093911069) (lf 1187975) (lf 4093911069) (lf 4093911069)) (lf 66524279021593) (lf 14430134467) (lf 8781713157805590528170)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 139100906021037) (lf 999920078253867210) (lf 15906709713)))) (node (node (node (node (lf 1335431) (lf 16712007896) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 117659824472116) (lf 125905692565667) (lf 125905692565667)) (lf 2089151) (lf 139103322218715)) (node (node (lf 1695919) (lf 3211553) (lf 1695919) (lf 1695919)) (lf 129205167055019) (lf 98530627489893313900199942) (lf 53332622835744)) (node (node (lf 18143619751945) (lf 3309935) (lf 18143619751945) (lf 18143619751945)) (lf 12550840499) (lf 1695823) (lf 56631426072614)) (node (node (lf 6375612447) (lf 15436144742) (lf 6375612447) (lf 6375612447)) (lf 16711622825) (lf 52232641470535) (lf 130307900350669))) (node (node (node (lf 73735) (lf 139104060407996) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 136351925076026) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 12685090993) (lf 53332690034775)) (node (node (lf 3422740499) (lf 3244337) (lf 3422740499) (lf 3422740499)) (lf 11879686315) (lf 360328107062231048) (lf 1013430876934635680)) (node (node (lf 7969714099905612644488) (lf 11275378728) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524872212) (lf 16040714443) (lf 136904835916005)) (node (node (lf 14966841503) (lf 12483436602) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 999917878962077846) (lf 69826438324303))) (node (node (node (lf 237573) (lf 3227907) (lf 237573) (lf 237573)) (node (lf 2066251531580122365960) (lf 128657222615126) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5570617411) (lf 105784551419033653416149022)) (node (node (lf 10182728842672787832836) (lf 3342661) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 4228243499) (lf 120410282221763) (lf 15772475619)) (node (node (lf 120409073885339) (lf 15436128358) (lf 120409073885339) (lf 120409073885339)) (lf 12819259543) (lf 1728595) (lf 495455339820105802)) (node (node (lf 1335331) (lf 16644186232) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 51133398278171) (lf 131407411994831))) (node (node (node (lf 647185) (lf 3260687) (lf 647185) (lf 647185)) (node (lf 8560118009301034123400) (lf 139653010145376) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 11953940559313576148996) (lf 140202699579551)) (node (node (lf 10256777031044682629126) (lf 3277149) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1369121227842879504) (lf 6241787981) (lf 128108474425509)) (node (node (lf 6241624093) (lf 11275395112) (lf 6241624093) (lf 6241624093)) (lf 12416622761) (lf 14832836819) (lf 1941613)) (node (node (lf 15235113123) (lf 138548666662936) (lf 15235113123) (lf 15235113123)) (lf 16980091061) (lf 990912328639266970) (lf 130857723298000))))) (node (node (node (node (node (lf 286725) (lf 129757943038128) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 53332555816989)) (node (node (lf 647199) (lf 3227925) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 139653278580836) (lf 58827831861283) (lf 58827831861283)) (lf 15369609413) (lf 9371954918370892693662)) (node (node (lf 14429659287) (lf 3342687) (lf 14429659287) (lf 14429659287)) (lf 11879686313) (lf 3984911095072614334532) (lf 130307497435301)) (node (node (lf 10805813397) (lf 589831) (lf 10805813397) (lf 10805813397)) (lf 2039993) (lf 14832836805) (lf 68726792478765))) (node (node (node (lf 873787397950718084) (lf 2072701) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 128654940913716) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 139103053766861)) (node (node (lf 401425) (lf 3309861) (lf 401425) (lf 401425)) (lf 1053944579064422562) (lf 127008023044291) (lf 123710025179297)) (node (node (lf 252215324504653832) (lf 57349) (lf 252215324504653832) (lf 252215324504653832)) (lf 1466515) (lf 7449731147) (lf 131407277777095)) (node (node (lf 6375596055) (lf 16912449543) (lf 6375596055) (lf 6375596055)) (lf 34638710399003) (lf 47834259308566) (lf 15906676941))) (node (node (node (lf 1237127) (lf 8523595838) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 15033172040) (lf 127004935774371) (lf 127004935774371)) (lf 104466222612656) (lf 69825498701911)) (node (node (lf 10134659219) (lf 3277117) (lf 10134659219) (lf 10134659219)) (lf 12685025453) (lf 58829040083011) (lf 6778806307)) (node (node (lf 1269787) (lf 589829) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 1712209) (lf 16712016101)) (node (node (lf 10625473221738958618640) (lf 14630469649) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 102816351084699) (lf 136904298930391) (lf 13503584176538449985582))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (node (lf 252227970163572744) (lf 125358956118106) (lf 252227970163572744) (lf 252227970163572744)) (lf 14161584323) (lf 123710025162959)) (node (node (lf 10537312403) (lf 3342667) (lf 10537312403) (lf 10537312403)) (lf 11879702699) (lf 129207314800843) (lf 8634112179769926238370)) (node (node (lf 837756402579759250) (lf 16912449541) (lf 837756402579759250) (lf 837756402579759250)) (lf 101167016493206) (lf 6107586579) (lf 131407546245323)) (node (node (lf 2886000675) (lf 92369177608216) (lf 2886000675) (lf 2886000675)) (lf 12685107381) (lf 414381199000682522) (lf 140203773452463)))) (node (node (node (node (lf 548883) (lf 6577340466) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 126455112319016) (lf 55528894341157) (lf 55528894341157)) (lf 1432179320012783646) (lf 68725987057693)) (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 139653412798566) (lf 102816082665643) (lf 102816082665643)) (lf 56629748359235) (lf 53332690051105)) (node (node (lf 14429708439) (lf 3195245) (lf 14429708439) (lf 14429708439)) (lf 1466419) (lf 15906480331) (lf 1062975421309026468)) (node (node (lf 14832345237) (lf 14630469639) (lf 14832345237) (lf 14832345237)) (lf 12416622761) (lf 120960776290500) (lf 13429720636300764741676))) (node (node (node (lf 303109) (lf 8389361724) (lf 303109) (lf 303109)) (node (lf 8412526040113556504708) (lf 12482838586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325151) (lf 15101304989)) (node (node (lf 1450129) (lf 3309863) (lf 1450129) (lf 1450129)) (lf 7315234859) (lf 1035945575865442438) (lf 123709890896033)) (node (node (lf 101715094462613) (lf 139269) (lf 101715094462613) (lf 101715094462613)) (lf 33538661834789) (lf 4058707078566841499718) (lf 131407143297191)) (node (node (lf 12819112095) (lf 10200743953) (lf 12819112095) (lf 12819112095)) (lf 279256166205636634) (lf 122610110881991) (lf 139104127590605))) (node (node (node (lf 40134926082057) (lf 17114579134) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745419427) (lf 16643981384) (lf 11745419427) (lf 11745419427)) (lf 103366442483872) (lf 52232909938767)) (node (node (lf 12013723795) (lf 3277119) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488486564) (lf 58829979607107) (lf 7181459523)) (node (node (lf 10404224882845128286226) (lf 14630469637) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 12396576851988690042896) (lf 1925227)) (node (node (lf 123705863954585) (lf 15301640209) (lf 123705863954585) (lf 123705863954585)) (lf 846779546229620890) (lf 15101272217) (lf 16040943791))) (node (node (node (lf 1679493) (lf 3244301) (lf 1679493) (lf 1679493)) (node (lf 128105521160359) (lf 138553095848026) (lf 128105521160359) (lf 128105521160359)) (lf 15235342531) (lf 140202833862815)) (node (node (lf 12147957909) (lf 3342673) (lf 12147957909) (lf 12147957909)) (lf 12819226795) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 4093878299) (lf 139271) (lf 4093878299) (lf 4093878299)) (lf 31339638497305) (lf 1728707) (lf 129207851638955)) (node (node (lf 11476967587) (lf 117657945423896) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 122610379350171) (lf 16040927441)))) (node (node (node (node (lf 1335429) (lf 15168323762) (lf 1335429) (lf 1335429)) (node (lf 99517145063587) (lf 139649252048936) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 12839492374438441746460)) (node (node (lf 1695879) (lf 3244315) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 138555109113976) (lf 129205167038635) (lf 129205167038635)) (lf 56630151012419) (lf 436900847076114464)) (node (node (lf 31337759301653) (lf 3162479) (lf 31337759301653) (lf 31337759301653)) (lf 3959840803) (lf 15906480325) (lf 56631493189671)) (node (node (lf 2214846491) (lf 15301640199) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 120960373522580) (lf 15906726093))) (node (node (node (lf 1351813) (lf 16980476092) (lf 1351813) (lf 1351813)) (node (lf 56627600613411) (lf 125356808634426) (lf 56627600613411) (lf 56627600613411)) (lf 12819308721) (lf 16980353181)) (node (node (lf 1812111379) (lf 3309867) (lf 1812111379) (lf 1812111379)) (lf 4094009381) (lf 44535120437257) (lf 1013431976714764448)) (node (node (lf 119307817394325) (lf 10200743941) (lf 119307817394325) (lf 119307817394325)) (lf 270246767524986900) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 14966579355) (lf 12080021521) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 999917878962176198) (lf 69826438324327))) (node (node (node (lf 237585) (lf 3187075) (lf 237585) (lf 237585)) (node (lf 8486285992611741450374) (lf 123159664394326) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5570601027) (lf 69825364451359)) (node (node (lf 1220629) (lf 3195205) (lf 1220629) (lf 1220629)) (lf 4228259887) (lf 113813212455107) (lf 15772459235)) (node (node (lf 120407194837147) (lf 15301640197) (lf 120407194837147) (lf 120407194837147)) (lf 12416606359) (lf 15101206735) (lf 59930565173323)) (node (node (lf 15100813469) (lf 15704342545) (lf 15100813469) (lf 15100813469)) (lf 33539064504349) (lf 1794139) (lf 17114718415))) (node (node (node (lf 918828892453732484) (lf 3162383) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034123428) (lf 128657893703776) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55530236715075) (lf 140202699612367)) (node (node (lf 47830433718291) (lf 3178845) (lf 47830433718291) (lf 47830433718291)) (lf 16040583343) (lf 6241755211) (lf 59380406452260)) (node (node (lf 6241394717) (lf 10200743943) (lf 6241394717) (lf 6241394717)) (lf 1405154423310975000) (lf 14430134419) (lf 1071986469458493610)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 139100906021021) (lf 8191345281055680184474) (lf 15906709681)))) (node (node (node (node (lf 1597575) (lf 16712007864) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 119858847760436) (lf 125906229436579) (lf 125906229436579)) (lf 17114325167) (lf 123709890977949)) (node (node (lf 927837191354318982) (lf 3277089) (lf 927837191354318982) (lf 927837191354318982)) (lf 129205167022243) (lf 98531217785703672605851654) (lf 53332488618016)) (node (node (lf 31338296188937) (lf 3342703) (lf 31338296188937) (lf 31338296188937)) (lf 12148170915) (lf 5436465223) (lf 60480052314150)) (node (node (lf 2080595991) (lf 15704342535) (lf 2080595991) (lf 2080595991)) (lf 136901614182553) (lf 47834326425623) (lf 130307900350637))) (node (node (node (lf 188423) (lf 2089087) (lf 188423) (lf 188423)) (node (lf 10847144907794660253702) (lf 138550948364346) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 12685090977) (lf 53332690034767)) (node (node (lf 5570224147) (lf 3309873) (lf 5570224147) (lf 5570224147)) (lf 11611234469) (lf 40136872591368) (lf 1859683)) (node (node (lf 7969822190145161576596) (lf 12080021509) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 103916265447603) (lf 14966972615) (lf 128108608659625)) (node (node (lf 8191210140627843104918) (lf 589841) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 999917328870719638) (lf 69826438324271))) (node (node (node (lf 368669) (lf 3252619) (lf 368669) (lf 368669)) (node (lf 252227970163589156) (lf 136353804124246) (lf 252227970163589156) (lf 252227970163589156)) (lf 6644359235) (lf 123710025195735)) (node (node (lf 10182836931262867980292) (lf 3227975) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 7449468971) (lf 129206375243971) (lf 15504007363)) (node (node (lf 102815008776339) (lf 15704342533) (lf 102815008776339) (lf 102815008776339)) (lf 12013854871) (lf 6107619411) (lf 495455339820105770)) (node (node (lf 2617548835) (lf 16912449553) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 52232909905947) (lf 131407411994799))) (node (node (node (lf 253959) (lf 3293455) (lf 253959) (lf 253959)) (node (lf 8560118009301034107016) (lf 126459138850916) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953940561512599404548) (lf 9371954918371161194702)) (node (node (lf 10268893331) (lf 3293533) (lf 10268893331) (lf 10268893331)) (lf 11879702701) (lf 7315529805) (lf 130307497681093)) (node (node (lf 10805813403) (lf 12080021511) (lf 10805813403) (lf 10805813403)) (lf 12416622745) (lf 14564352197) (lf 68726792478821)) (node (node (lf 8338730055520019054755) (lf 139648178307096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 16980091053) (lf 999919527894007962) (lf 130857723297968))))) (node (node (node (node (node (lf 155655) (lf 811091) (lf 155655) (lf 155655)) (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 1564735) (lf 68725718605901)) (node (node (lf 647215) (lf 3277077) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 128658296356966) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1026932878448541828) (lf 9371950412022486253726)) (node (node (lf 10671546515) (lf 3195235) (lf 10671546515) (lf 10671546515)) (lf 11879686313) (lf 14027432139) (lf 1062977070778040516)) (node (node (lf 12684894365) (lf 1105992) (lf 12684894365) (lf 12684894365)) (lf 12416524441) (lf 14832836757) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 68726792364093) (lf 1089541) (lf 1089541)) (node (lf 6641602578041397330052) (lf 136351522422836) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866543) (lf 139103053766813)) (node (node (lf 663569) (lf 3162407) (lf 663569) (lf 663569)) (lf 1417261) (lf 127008023109831) (lf 123710025113761)) (node (node (lf 252219172996694024) (lf 1105925) (lf 252219172996694024) (lf 252219172996694024)) (lf 12550824099) (lf 6375989319) (lf 131407277777063)) (node (node (lf 6375858207) (lf 16912539772) (lf 6375858207) (lf 6375858207)) (lf 33539064487963) (lf 51682885550102) (lf 15906676909))) (node (node (node (lf 1368199) (lf 140203773386943) (lf 1368199) (lf 1368199)) (node (lf 11745435815) (lf 15301640264) (lf 11745435815) (lf 11745435815)) (lf 104466222612640) (lf 53332690001951)) (node (node (lf 10403094675) (lf 3309885) (lf 10403094675) (lf 10403094675)) (lf 12684992677) (lf 58829979623499) (lf 7181492323)) (node (node (lf 50031738724379) (lf 1089608) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 53331750412365) (lf 15638241449)) (node (node (lf 10625756950164884652048) (lf 14630920282) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 855787295844221098) (lf 123709622509721) (lf 16040943847))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 97318121824421) (lf 126458467762266) (lf 97318121824421) (lf 97318121824421)) (lf 15235326147) (lf 140202833862871)) (node (node (lf 12147925139) (lf 3178833) (lf 12147925139) (lf 12147925139)) (lf 11879702695) (lf 129207314768067) (lf 1876069)) (node (node (lf 981871590655615122) (lf 16912523388) (lf 981871590655615122) (lf 981871590655615122)) (lf 104465954029718) (lf 12470404365078690807826) (lf 130307900334251)) (node (node (lf 3422871587) (lf 98966247473176) (lf 3422871587) (lf 3422871587)) (lf 12685107373) (lf 423388398255423514) (lf 9372022478413690945710)))) (node (node (node (node (lf 548899) (lf 1859795) (lf 548899) (lf 548899)) (node (lf 88253503491431971867082756) (lf 128654135607336) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1564859) (lf 12839366271999406604316)) (node (node (lf 1695889) (lf 3277079) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 136355146301546) (lf 129204361732267) (lf 129204361732267)) (lf 47834058006599) (lf 53332689952801)) (node (node (lf 7895918115861830975622) (lf 3244397) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3959857203) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 14832607389) (lf 14630838362) (lf 14832607389) (lf 14832607389)) (lf 12416622745) (lf 990910679371776148) (lf 13429788191944845393964))) (node (node (node (lf 565253) (lf 68726725247036) (lf 565253) (lf 565253)) (node (lf 8412526040113757855876) (lf 117660227125306) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819341497) (lf 139103322218701)) (node (node (lf 1712273) (lf 3162411) (lf 1712273) (lf 1712273)) (lf 3288703013) (lf 44535120453701) (lf 123709622460577)) (node (node (lf 119307280507029) (lf 1187845) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286629) (lf 14027448523) (lf 1071984270166999238)) (node (node (lf 14966595743) (lf 10201735192) (lf 14966595743) (lf 14966595743)) (lf 279256166205571098) (lf 122610110881943) (lf 139104127590573))) (node (node (node (lf 79790579942186610048679940) (lf 140203706269886) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 16912449608) (lf 127005338427555) (lf 127005338427555)) (lf 1597507) (lf 69825364451415)) (node (node (lf 12013756563) (lf 3309887) (lf 12013756563) (lf 12013756563)) (lf 1433647) (lf 12175256455500821782594) (lf 7181459491)) (node (node (lf 10404368998033204142098) (lf 14630821978) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 12396644407632502292496) (lf 61030211084387)) (node (node (lf 15100813471) (lf 15302008932) (lf 15100813471) (lf 15100813471)) (lf 855786745484361882) (lf 16711884953) (lf 17114718439))) (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 128105521160357) (lf 139652607492186) (lf 128105521160357) (lf 128105521160357)) (lf 15235375299) (lf 122610245099727)) (node (node (lf 12147990677) (lf 3162451) (lf 12147990677) (lf 12147990677)) (lf 16040452267) (lf 1679437) (lf 59380406698052)) (node (node (lf 6241361947) (lf 1187847) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 1728659) (lf 1071986469458690250)) (node (node (lf 12013838499) (lf 119856968712216) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 121510733373595) (lf 16040927409)))) (node (node (node (node (lf 1597573) (lf 2039929) (lf 1597573) (lf 1597573)) (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 1564847) (lf 15101305051)) (node (node (lf 1433759) (lf 3277083) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 139654620758136) (lf 102816082649251) (lf 102816082649251)) (lf 56630687883331) (lf 53332622934048)) (node (node (lf 18143619768329) (lf 3211631) (lf 18143619768329) (lf 18143619768329)) (lf 3959840787) (lf 15906611405) (lf 60480052543558)) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 120960776175764) (lf 15906726061))) (node (node (node (lf 1613957) (lf 16980345020) (lf 1613957) (lf 1613957)) (node (lf 56628003282983) (lf 126456320278586) (lf 56628003282983) (lf 56628003282983)) (lf 12819308705) (lf 9298167940976811278492)) (node (node (lf 5570207763) (lf 3178801) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 43985364631620) (lf 1013431976714698912)) (node (node (lf 119309428007061) (lf 10201636888) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 13893198023) (lf 1071983720075411622)) (node (node (lf 12819095703) (lf 12080783412) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 999917878962176150) (lf 61030076833871))) (node (node (node (lf 368657) (lf 3195139) (lf 368657) (lf 368657)) (node (lf 1384489) (lf 125358687682646) (lf 1384489) (lf 1384489)) (lf 6644342851) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3227973) (lf 29138736029715) (lf 29138736029715)) (lf 7449485359) (lf 120410416455883) (lf 15369789635)) (node (node (lf 102814874558611) (lf 15301910628) (lf 102814874558611) (lf 102814874558611)) (lf 12416508055) (lf 15101206733) (lf 59930565173291)) (node (node (lf 15100813465) (lf 15704662122) (lf 15100813465) (lf 15100813465)) (lf 68723570860085) (lf 52233044189259) (lf 17114718383))) (node (node (node (lf 253969) (lf 3211535) (lf 253969) (lf 253969)) (node (lf 8560081976655523119240) (lf 136354475212896) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 140202699612319)) (node (node (lf 47830836387863) (lf 3195229) (lf 47830836387863) (lf 47830836387863)) (lf 8781505959783715651750) (lf 7315497035) (lf 130307766132963)) (node (node (lf 4093878293) (lf 10201653272) (lf 4093878293) (lf 4093878293)) (lf 1405189058262794264) (lf 14698569923) (lf 1062978719843958954)) (node (node (lf 15235080355) (lf 128653061865496) (lf 15235080355) (lf 15235080355)) (lf 12685058221) (lf 999920078253867162) (lf 15906513073)))) (node (node (node (node (lf 1335443) (lf 16711876792) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 123157382692916) (lf 99517413531813) (lf 99517413531813)) (lf 17114325151) (lf 14832853197)) (node (node (lf 1187857) (lf 3326241) (lf 1187857) (lf 1187857)) (lf 837765199746654370) (lf 98531217821735768159698950) (lf 123710025212113)) (node (node (lf 2066179465188917542920) (lf 3252619) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 12148170899) (lf 6376005711) (lf 495452590436827174)) (node (node (lf 4228112411) (lf 15704580202) (lf 4228112411) (lf 4228112411)) (lf 1531963) (lf 52232641372183) (lf 139104127639757))) (node (node (node (lf 319495) (lf 69826438225983) (lf 319495) (lf 319495)) (node (lf 10847144907794593103878) (lf 139650460008506) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 12685025441) (lf 69825498701915)) (node (node (lf 3422773267) (lf 3211577) (lf 3422773267) (lf 3422773267)) (lf 12684992683) (lf 43985364631560) (lf 6913040483)) (node (node (lf 7969822186296669536392) (lf 12080685108) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 99517816152213) (lf 16040714439) (lf 16712016103)) (node (node (lf 1318945) (lf 1187912) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 15101272279) (lf 69826438291535))) (node (node (node (lf 630813) (lf 3260675) (lf 630813) (lf 630813)) (node (lf 216195324652584968) (lf 138552827412566) (lf 216195324652584968) (lf 216195324652584968)) (lf 3615931174303144902723) (lf 123710025195727)) (node (node (lf 86321931657363) (lf 3162443) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 129207314784459) (lf 15504007331)) (node (node (lf 120407194820755) (lf 15704563818) (lf 120407194820755) (lf 120407194820755)) (lf 12819161239) (lf 5839151171) (lf 495455339819909162)) (node (node (lf 2885984291) (lf 16912621692) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 423388948615282762) (lf 140203773485263))) (node (node (node (lf 385031) (lf 3326223) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 128658162139236) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 8265145767599913156766)) (node (node (lf 118207768879251) (lf 3342685) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 6241755205) (lf 125909316706469)) (node (node (lf 10537361557) (lf 12080701492) (lf 10537361557) (lf 10537361557)) (lf 16711622837) (lf 14564352149) (lf 59930565189709)) (node (node (lf 1351717) (lf 98967321215016) (lf 1351717) (lf 1351717)) (lf 16980091037) (lf 1810525) (lf 1071986469257216176))))) (node (node (node (node (node (lf 286727) (lf 811059) (lf 286727) (lf 286727)) (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 68725718605853)) (node (node (lf 9961593105864873607174) (lf 3162391) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 136354877866086) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1630279) (lf 1843297)) (node (node (lf 118208171532435) (lf 3228003) (lf 118208171532435) (lf 118208171532435)) (lf 1450157) (lf 13758980293) (lf 1062977070778040484)) (node (node (lf 14832378013) (lf 14362001415) (lf 14832378013) (lf 14832378013)) (lf 16711622825) (lf 14564237461) (lf 68726792429613))) (node (node (node (lf 73733) (lf 8389492828) (lf 73733) (lf 73733)) (node (lf 8412490009117514285188) (lf 138550545711156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551866527) (lf 15101305037)) (node (node (lf 1187977) (lf 3211559) (lf 1187977) (lf 1187977)) (lf 3020251173) (lf 963883583311200390) (lf 123709890961617)) (node (node (lf 252219172996677640) (lf 1089543) (lf 252219172996677640) (lf 252219172996677640)) (lf 12550824083) (lf 7449731143) (lf 128108608413863)) (node (node (lf 10805829787) (lf 17046683655) (lf 10805829787) (lf 10805829787)) (lf 34638576115739) (lf 423386199232135190) (lf 16980484301))) (node (node (node (lf 1630343) (lf 17114710238) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 15435874376) (lf 127005338443943) (lf 127005338443943)) (lf 104466222547104) (lf 69825498701903)) (node (node (lf 12013707411) (lf 3162431) (lf 12013707411) (lf 12013707411)) (lf 15906218149) (lf 50033081278531) (lf 6913024067)) (node (node (lf 50031738740763) (lf 14362001413) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 53331750412361) (lf 16712016041)) (node (node (lf 10805829789) (lf 15033171985) (lf 10805829789) (lf 10805829789)) (lf 855787295844221082) (lf 136903762043033) (lf 17114718443))) (node (node (node (lf 1286277) (lf 3178765) (lf 1286277) (lf 1286277)) (node (lf 128104447402149) (lf 128657491050586) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 99516339658901) (lf 3211601) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 1286173) (lf 17046683653) (lf 1286173) (lf 1286173)) (lf 104465551376534) (lf 1761491) (lf 130307900137643)) (node (node (lf 3615787041520735256611) (lf 102264782405656) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 12685107357) (lf 122610379350227) (lf 16040960209)))) (node (node (node (node (lf 9518817198302440767492) (lf 1859763) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274378863047984037892) (lf 136350717116456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325103) (lf 12839492374438441861148)) (node (node (lf 1302663) (lf 3162395) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 138554169589866) (lf 102815948431523) (lf 102815948431523)) (lf 56630151028807) (lf 53332555735073)) (node (node (lf 1253401) (lf 3309933) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 15906513101) (lf 1892455)) (node (node (lf 8117414157133615939732) (lf 15033171975) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622837) (lf 120960776290452) (lf 15906726117))) (node (node (node (lf 1122437) (lf 139104127525053) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 12819341489) (lf 139103322218653)) (node (node (lf 1204243) (lf 3195179) (lf 1204243) (lf 1204243)) (lf 4094042157) (lf 40136939708425) (lf 1013431976714764496)) (node (node (lf 88520954912905) (lf 1089553) (lf 88520954912905) (lf 88520954912905)) (lf 33538661720085) (lf 14027448519) (lf 1071984270166999206)) (node (node (lf 10671579287) (lf 11274616849) (lf 10671579287) (lf 10671579287)) (lf 270248416591036442) (lf 122609976631447) (lf 9298226494919463764140))) (node (node (node (lf 684626317392527492) (lf 140203706269886) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15503515811) (lf 17046683720) (lf 15503515811) (lf 15503515811)) (lf 4765294659) (lf 52232909938719)) (node (node (lf 14161240211) (lf 3350935) (lf 14161240211) (lf 14161240211)) (lf 3288719403) (lf 12175328513094859710530) (lf 106993846205060452603936802)) (node (node (lf 87421711769747) (lf 15033171973) (lf 87421711769747) (lf 87421711769747)) (lf 12819308723) (lf 12396644407632502259728) (lf 61030211084363)) (node (node (lf 10805813401) (lf 15435874321) (lf 10805813401) (lf 10805813401)) (lf 1548349) (lf 136904298930329) (lf 16040911055))) (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 128105521225897) (lf 125359358771296) (lf 128105521225897) (lf 128105521225897)) (lf 8338874188302428700867) (lf 140202699612375)) (node (node (lf 6641530511650192507012) (lf 3195219) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 5436448843) (lf 59380406698020)) (node (node (lf 2214830101) (lf 1105937) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 14698602707) (lf 1071986469458690218)) (node (node (lf 15235063971) (lf 123155503644696) (lf 15235063971) (lf 15235063971)) (lf 139100906021045) (lf 122610245001371) (lf 16040730801)))) (node (node (node (node (lf 1204359) (lf 136904835801273) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 12080185396) (lf 99517413499043) (lf 99517413499043)) (lf 1564831) (lf 123709890977997)) (node (node (lf 1695903) (lf 3178785) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 139654889193596) (lf 129204361715875) (lf 129204361715875)) (lf 56630687948871) (lf 436900847076114464)) (node (node (lf 31337759301641) (lf 3285391) (lf 31337759301641) (lf 31337759301641)) (lf 1482931) (lf 8707854109071898132676) (lf 60480052543526)) (node (node (lf 4228128799) (lf 15435874311) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 1761367) (lf 139104127639781))) (node (node (node (lf 1105927) (lf 139104060407996) (lf 1105927) (lf 1105927)) (node (lf 56628003266595) (lf 128655343566906) (lf 56628003266595) (lf 56628003266595)) (lf 12819243169) (lf 1826911)) (node (node (lf 1812127763) (lf 3211569) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 360328107062231048) (lf 1013431976446263456)) (node (node (lf 6789122479188201341064) (lf 11274616837) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270245118056103956) (lf 14966972619) (lf 15638257893)) (node (node (lf 14966579351) (lf 12482723857) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 972895731106496662) (lf 61030076833839))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 126458199326806) (lf 22542605918217) (lf 22542605918217)) (lf 5033746499) (lf 69825364418591)) (node (node (lf 29139004497941) (lf 3293509) (lf 29139004497941) (lf 29139004497941)) (lf 3154468903) (lf 129206509478091) (lf 15369789603)) (node (node (lf 120407060603027) (lf 15435874309) (lf 120407060603027) (lf 120407060603027)) (lf 12819259559) (lf 1008921229322190992) (lf 61030076801099)) (node (node (lf 8264866511433774596240) (lf 16643981329) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860077) (lf 52233044189211) (lf 140203773485287))) (node (node (node (lf 385041) (lf 3244303) (lf 385041) (lf 385041)) (node (lf 8560118005452542083208) (lf 138553498501216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953832472922519257092) (lf 140202699579599)) (node (node (lf 10256524826167014998022) (lf 3244381) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1450033) (lf 5436448837) (lf 128108474425541)) (node (node (lf 6241361941) (lf 11274616839) (lf 6241361941) (lf 6241361941)) (lf 1515701) (lf 14698569875) (lf 1071985919098699946)) (node (node (lf 12013887651) (lf 136349643374616) (lf 12013887651) (lf 12013887651)) (lf 12685058205) (lf 999920078253801626) (lf 15638077617)))) (node (node (node (node (lf 1597587) (lf 136904768684216) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 125356405981236) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 16980353243)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (lf 1053937981860438178) (lf 118211393151171) (lf 123710025212065)) (node (node (lf 144128933447761928) (lf 3187075) (lf 144128933447761928) (lf 144128933447761928)) (lf 1532083) (lf 7449747535) (lf 128108608643271)) (node (node (lf 6375596059) (lf 16643981319) (lf 6375596059) (lf 6375596059)) (lf 34638710399027) (lf 51682885648454) (lf 139104127639725))) (node (node (node (lf 581639) (lf 8523726942) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 14362001480) (lf 96218610196643) (lf 96218610196643)) (lf 12416589985) (lf 53332690034719)) (node (node (lf 5570256915) (lf 3277113) (lf 5570256915) (lf 5570256915)) (lf 15906218155) (lf 43985364615176) (lf 7181475939)) (node (node (lf 7969822190145161576584) (lf 12482723845) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447589) (lf 16040845519) (lf 15638257833)) (node (node (lf 53328528793625) (lf 14362001425) (lf 53328528793625) (lf 53328528793625)) (lf 105015911276699) (lf 16711885015) (lf 69826438291503))) (node (node (node (lf 9887797121271134814212) (lf 3293443) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252224121671548936) (lf 139652339056726) (lf 252224121671548936) (lf 252224121671548936)) (lf 13356277955) (lf 140202833862875)) (node (node (lf 99516071190675) (lf 3195211) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 120410416439491) (lf 15772442819)) (node (node (lf 120409073901723) (lf 16643981317) (lf 120409073901723) (lf 120409073901723)) (lf 104465954128038) (lf 5839151123) (lf 486447590205374506)) (node (node (lf 3422855203) (lf 17046683665) (lf 3422855203) (lf 3422855203)) (lf 11658617006051033448476) (lf 423388948615282714) (lf 140203773485231))) (node (node (node (lf 647175) (lf 3178773) (lf 647175) (lf 647175)) (node (lf 58827831877675) (lf 136354743648356) (lf 58827831877675) (lf 58827831877675)) (lf 125907840311491) (lf 9371954918371161194654)) (node (node (lf 10671562903) (lf 3277151) (lf 10671562903) (lf 10671562903)) (lf 11879702697) (lf 7315497029) (lf 130307766132933)) (node (node (lf 12684861595) (lf 12482723847) (lf 12684861595) (lf 12684861595)) (lf 1515689) (lf 14832787653) (lf 59930565189677)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 53332555817037) (lf 130857723101360))))))
set_option maxRecDepth 524288 in
private def p2453191 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa2236c4e908da204a601c40506cd2ff6490885495732ae404348a983fa2ff44e880ab014e1cfc124827490b7021c43b885b115208e2600c7610eb613d42664bff81ae0cca5fec9d50d7e07f405580a706fe09c411787170f621ecc4f08bfb883221225fcc0ab014e1d1c1c3827a97ef219c02f4bf58c6e1ad25f9c40d08812fc62098446956b214c55a4bef880a0f3c2234bed93a22fae248859e97d31de44014be7883211225aac56f16a92f9604387c110f6240448c48dd923e23725f1c1e906aa0d225f0c5690be92d265ef8b230f4e2d225efc835106618cc5b84b918aaa2e425eec37f17b7092413c4b2387fa2c8a5ecc50f0a1a1c125ebc7d1049a1cba5eac37f06bd2d3e5a7862d0f5620c25a7cb4f106220cc3178b2297a72b542734bb3894a2eca5e8c57109461cb42dd87d10f9e042c04d4bcf8da21c225e6cbcd0f521e9c55f807307fa20d25e6c83110660fec55f4bcb86d62f260258126978f15bc2fd85f10b7603243128162978b06a40da8446957f189455f4bc38ace120424f846e978310644254bbf87f20d1a59ec5c116792ef633186ae9777189c2c54bb98612110a5dbc24106c52ed618b834897671f3c3964b5d845e1cd259ac24f06c52cce4ad877b12a52ca61c4881c96431c64581c22f06c52be63e3884684b32c844ab400181e22be44af800106e20dbc49b893b167209645814b21963a254a12ccb21167209242028b3480b3021c2058879122e232a000c00101ea03c402c896708322ce449d802b0052009c19a8339024e0c2c1e781bd06c20d9c1bf822f126e096455dc2f7088d248e55d88f480b300ac0148027024e0164599893a80b30164495802b004e248c18b8b3906ee10141b1884310822d941178655038a225c42988731652021c4ab82d504922d725d8c7a907fe20ca5bbc4910e292dce3698812800303c457c895f00020dbc015802916672c2c19a893f06162d6c206837f06ce24dc1178b3280032be44af80f112762ce420c8967062e0ddc1b1840500020dc449b8249166b255c4208b1d0f66254c4ad82210e8a1b4c3c78706800303c449d8947167210644b3840500b224ac01480270002248c421812703462dcc07c81c5110e247c44b451d8a3a2dda594c317165210141b38361045e0de459a4baf87162d1a596c38b16592e8618c83e306892dfe1c5830908812dce01680270c6e1a3431e894b0ade16ec2438b7e90fb240c431c08710c621f257ccba115f22dca5d6c40516c92eae1ea83aa96e703c45b9893b07062d6c5d4cb0b127d2dce0788383004e00ac579822f16e6097c49b4ba78ab618e42ef4ba5901e1dba5d1c1610bf52dd62b78b7497432d0c4a34b9f88be12a2394c72910252e763de883e973718dc4214b9987de20da5cbc7a300e52e561fc883497271e3c3fe4b918f46200a5c7c40d078d2dc63d38b70971b106459c4af986d22be25b3c6bd0e292be640d8af916cd2e2e2488b898d7a1c6257cc02d004e2be25adc40d16b52e1e124872e970b0c7c21183c6970714f44004b818cee1f844234b7f896e250a5bec2ef01352dee0148027024d2de6323869916ef147c41f4b758cb616d25b9c74710352dc63d4807296df117c2c5471d8f661c72447c91f111d2db6421852910812dae332884a96d30c641e34891924222425b3c73d12ad2d96321884296c720fc170840a96c310144214b5f8b3e149c41f4b5d84b224da5adc31f06c12d66241807296af0c5c1be836096ab19b427185fa96a70fa418f83c696a311f42c54b4f8f5a01ca5a6c39910352d2e3e68848969318c44184b47861211225a2c5bf103d2d0e1c18b418b7e207259fc37d10392cf62b385b6967718f44214b39862e0ddc1b04b378ace16f433285b4966b24dc599c02b004e097a598c6710b752ca64958923108621042948b28965f08841a24b2d8612112a595c5690c2a17d2594c7bf010d2c9e1cc830904f12c963e6884696470fec0394b21862e0de41b14b1f8f4220ca58ec6bd005a00ac3784b1b8c0220aa58cc48f0e292c5e35e86f0962b154c35a4b13924a0094588c3230642008a587c91d11512c361c1881a96170c34584c02b00520cd2583c38310392c163cb8832960710644b34b01892e167c294871495ff0e3c40d4afd90ee236e48e88da95f71b144054af992862bde24884ba8c97156c32584970b3d2bd61bb83f908952bce18b837d06c52bc639e881895df0fe44194aed861a0f541984aeb8d7a1bba574c4830b0e0d2c1fb8ae787ea01ca56ac50915a92b962b385bf0b692b8e38487070a261e940394ad98a7a2b62570c7e30a7a026a56fc29b0eed2b763e2877695b71afc3bd875895b30bcc04d4ad78dba008a56ac50b10612b4e40883b90be92b46238846e959f1b5c4094acd8fa6211a554caa9001d2b2e0fe870a9593109c33c884e958f05842fa4ac5890e1502561c6d910252b063e38848957f188c0394abd8ede1ddc164850b00e52aee4908898957321d455bc05f10ae21a255ac851001d2ace36f84e50ee92ac6007805f10a2247c433479f90e6247c472479d8f3e1e740394aaf89c619cc2f84aad86320f8c1e34aab89be11ba554c08710aa248443a4aa790ea021a552c46508c21db2551c2430e612a8608185b6953f09243984a9d81d6164254dc163002201ca54cc031018a05f40b1808900e5) (q (ReplayFast.packedGroup 6 0x11842744cf1806206245b84cef8c72167a672c031006a164a433c9d119ca30e44338ced8c2a2722433cb1113ba2734236809d125a17f4321882b104e1a4434a8c2716ca05c415b877b0f0a1474170805f0f82219c489c91f122533964f08693164931fe186833098fb108c1b343c39872187c61c8615139211b434985fd078631f440b8743139a15e457c89e10c8631fa63ecc7d13b90f0e61c861513920f0c236869319ca33ae3a1881899d31ecc6134ce5939a274435e89bd0922339438a4ce78ef6209a672c7b1108e2784671c643070631fa670c4911379337618f8366981324c44b88c08972702b405587c517250f0e236869319ba30e439e85970116018c4b8808d0f8a1b6439684a7004215d427287770bf60a741e1881299bb1cf466e459d8b3a12f266eccdd1031337e18f881299bb11b4586873919b715e44e6446d93822c442364cd98e7e26c2236c46d13c2277405680ab015217f4413882b0ef20f3c3ff87b1108210142234cd7815a02ac3bc87ff10061f1439b89d50ef6273266ac1710d292f1e07283469623187c61c446d987215bc3498089011a01945888c51164a212c42389d10f62321438a84870b76108c1ac846d178d30be30a8c389623277461c856f0d26023403285fd19aa1ec43e68c850f8e27444ea8715090e209c62b85bb0ef21dec2c189cd185e2c4436a88130e161c1464f874518c52c46498897100462c445674c2f803e03246174cd58d26211a3b5c76b0799334e044806119a12c464988971162133461918162999f08bc5ea4ccd8f621dba654c93112e230244094ca1872e110261ccc390c5227244e2869319522c946504ccb84120cd2654c9d1187218a44e489c5195218f441f80ad01561ec43d987ff0f222752645c0ab015210146454cc593a21ecc4ea4c398d2630e403080651989332602584ba998f10141af4cc5815a02a435b86349987156c5f54cc186d2050264dc0ad0156326a65fc7a1197b02b40558743100532ee31e883e98af159c2d94c3998ae30e42de89c0997312445b34cb7989a1cb265ac37d18f31d0c40d4c39938a1a4c63c864d13c2211c61c89bc90ef21dc0434cab8922168a61cc7b10f9a321461c4c7998ae17f465589e10c5231e44ee4cb38e6e1c12658c36f15ea26d2657c0f1026d32ae4e2855b0d2632ac4de4c57938a01840328c570c6932b60438879122e223407b4cab908e2fb63e68bec98af315c654cc9913c1315e4e4863d18ad329e3a289b0994b021c43c89171136070a650c9e10c7a3282651c55b0b4132864f08c57815a02ac054883f10861ec42028c570ffd327e18b8812993b1ecc41f4c9b8f421ffa64cc693178130de1b88c371361325e00f8161185d32563e3884e992720442728ab3078617ea648c0f10b49322e1c1844898e70f5441546938d2631cc2fe8c8a991f108c4244c8d93aa1f1c3ff4c8b93ba02ac05484191913111c643c3cf105532163e687c713a21b144ea46938d260234044861f0c5219f263ec0ad015631f2641c3cf08813206075814098ff02ac0548b6196c2112263ec80318f71de441346938d2631ce63989dd13c218dc2fe8c79815a02ac41f88270f6231de3bc87fe98eb10344dc4c73811a022430f86290d0131c6362871498df0c7c1e24c6d890e313a42bc0d310ad317e0818b3c90af11c42c8485598be204a429c20915d51a4e5fd866f138a018403286650c6a31444ea89c90c6e17f44b6892d015602a404e87b1108a1f34224844713a20da41e783e907f21b144dc89b5061a0dfc4d889bd0e2e1c544058331066608d4119848b091e158c102800f0702214442a89ad10a6215c06b886710ea017c0438549037e1a4a635c0ad0156200a634c7790dd92bf657e808698cf040c1c0813e98cb1b643b64af5815602a457a4c6380c624c40f6822498c30e0c05580a917cd317e00e801f0dc52b5e4b889310db62b5a62ec31718b71b444094c59815602a41b48be698af20bc2234c5584120ce2629c209162d314605680ab0f8e1e443ff4c4b8f621ff25f4c3cf066115e645489d50d7e15e461e89dc8af322a44ea86bf0dde1de441889bd17d215e4625855b1389313e3d88714989b1ec441f4c4b937a311c37289d50112019403180611262312c3d7861f0b2620d4242846108ca007c2fc88130772058a625c6bf015a02ac40187ff0e7a1ec461c4be99152275435f8c4b0dde02b4055808d01161de45f4873d0fca1ffa625cc4b10361cf44e8849113aa1afc2cf87150c6e1ec44234c4b9152275435f881718932fa43774c4793aa22a461f89dd0d7e161460686ee988b20fc621c7b10ffd310619c83cf106d30fe35f8c3d8ef61bba1c9c393103530ee0df869898732ddc4e84c378156029c1b48bda986b093c39a4c33849e1cc2618c619106930be27485fa985b1b8c4094c2b8d7e1bba614c7b30e29309e321883e98170df46054c2589221c62611c0ab014e09241384c2187d226e260fc7b30e2d30761bb844a983717f42c94c1988ea1bb260bc55d156930563bd882c981f0fe44da4c0d8ef220c2454c8a9136208246078c0c98271de441c4c118ef620a2607c3771369303645489b1041226d40fe89d5181a27743bd8829079e302a606c8a9136208244da81fd07f2302e18b834498130c6c18e8022980f1cf440d4c0581a60d225f4c0ad0156) (ReplayFast.packedGroup 6 0x36e667d877b0dd9368e492890b17871afc37647718cf6159c36984810b16368c28a850900e21dc45e1829d012a1a0268cc0331a3136de0198031069119fe370831b102519ee33f80970cf536d634084a9036e16da6d9c093011e1a0a6d8c56b0dbe204a6d7c1b7021936b636d872c9b570d1c1a6831b044d36a605380509b4f15a4369848109ca164c3b6898d0bf21e6454c4da594de18045314d9b8c02294a4c2c9851b36209a6d1c18b0c6a162a6d0c0350902365a0c5c5910316162a6cfc31d0ada204a4d0c6930c3a26826cec10906c1366e41483d5143a180450d4d99920a18044ba4d97808601141b24bd1808e011439a4b538e1626260f589889353082457649a58ad216442c78511134317a4310898d00e526761a48347058a089a4ccc19510e52656242858a930b2614413499186420c8c490498d8eda0afc3bb4989857608924c2ca310c0228ba4c0c20715d525f636d8bd080472524011497992ca25e24bac95112e925c64b0897092df25a44b7492592ba2492490c9451241247e49e891e923b24d448e491792b2245a485c9551215242649c8908920f25044834905929a2412494c40d16a5026e498809a920324c448048fb925e23ea020c02f008100de4938036919f00944674051805e0142027c02f009d013604f80390099026e494809a8037006c04d40198032026a00bc0170135008e4c4802292f3269401149759322008a4b8c9a1004525be4d48022924b26740114921930a008a48fc97d004524764ba8022922f2664011490b932a008a484c9790045241e4c08022920b2634011490192e2008a47dc96f004502460488022811f023c0114047808e008a022c045004501060208022806f00dc01148cf924a008a049c0930045010e021802280bf233c02f400f919e003a44ec8cf1139021e480808690bf240442f48f5920223ea474c90111d1238648088e090db245c4364861922e218242ec91710b923b648e88ec90b3247442c48a1923a2282445c91d1115220e48e88828d9f24843674879924221e2478c921121523be49088f491bf248446f48af924222ba440c921110121c648f8870918f247c46348ad923e22b2452c91f1149221e48f88868d9f241436748ed920e1b3a43dc9090d9d1596478856490f323bc2b2487191da1592043c87b010d21b643c808680bf21c402f486b90d6017a430c86d00bd003e430800e90bf217c007485d90ba003a42cc859001d2b7e3708ade95d300d45744bd180362f42693c0471a4d21560668854992f15dc64b4851805621426c0c6d31b012f8e1908be28e3b1b1438e4d23808e348a697c3211a5d346e1c08d1a97af1b745eb4bc38daa2f0a570c04715c10be605182f895bb1b6456e41c38142070a0e2c0a10389036601480d881b700a406d420d80560832107c02b041d03e601d80f881ef00ec07b4239807a08e211dc03d047508f601e823c893300fc24c449d807e127224dc03f093511de016847688f700b423d4479805a11e2026c02700991536052854c8a9702942a5454f814a153a6cac38f1741143e056850e97271cdc5c94b9f808e2e7a253c047094d12ae02384aa8953011c2544051808201422abc0ad0aad03be01880ee809f010402741d78152075a56cc04715b10436021810c845b00cc1164253808a094a242c035090908ae019822a844f00cc1134229806608a2112c033044934f60548d3c99e7141c67948518d7a1b1c364800f041e214448f889e9b270c7c6984d9189c617c26c7c4e30ee936360e9844a9b171e444194d8989c61db26c3c53f0a6220026c2c7fb0a66200a6c1c4e30db21f643b64d6b843e09ea43ac17b088921a66b787b9010e21d449088691ad61e0c3c0805e9b031e643b685070e0935fe0d983c69afb155435a4d7b81aa04826bcc7930f2a01ca6bbc177105521ce43980869aeb0afc14f4d37892234da6b9c4b10b4931c62488c709ae312f425f844f08f535be3058d6d87ba20aa6b5c829104e0f741ed860900bd35a632488429acf035c1ee83329acb05dc199486f80be24044374d638c9a156c2cf4d618d5a200a6afc4710969357624385b29ab7074c2234bfd97fa003a46bc90111ad2e965d283c491ab247446a4d59879e0f126abc0d30665234e49088d29aab0fa44194d5383e607c41e24d51890e1cb26a7c601104d353615d83c49a971ec44274d4985d20f323cfc79f010d351e14d83c49a8b18dc41f4d4383fa0cc26a0c66f109d34fe2b788129a7b069c0bd81d69a6f34dc38a4d3b879e20a2134c269089134e6270846e9a6f20142d14b2f86fe0c7c1f18b2e9a6b08bc0788364957b0f341e2817f15792e5e3d28b9690ab033c42a4d338dde1bcc36084769a6309241af4d2f849e0d9a696c5690c3e20d4695cbe10be20b240bf8ad500e534a624885a499ab182c66a882a98671b746194d27894e14bc692c53d0ff9348e2108ad89a430bb414f4d1f8c6618c40394d1d8c5a18bc0394d1b882e03fc1b04d19806a1c22287c50f0aad345e3a383929a2b08543834b7d808a2df2689c7d51a2310944244d0f8cee2b32686c7d51a1710a44244d09806200d42c84b4d8e8e2d32683c5670b7e163a682c9a10135340e0da85ba9a0319e467fc42b109533f62ad880a99f71af435f8a8499f305fc2fc4cf784121bba439c91f10e533d6186880a99e7))) (q (ReplayFast.packedGroup 6 0x93c71b89790646005c68d89f90096098417b88008e231c447194e2d8f6632ea645c5ff19351c463888c8a993715243484711908620fc5ce8409080e1ec43d98c9b1c5a38d4388893917a62832388cc9b1c720db458587109c731b4c4ae8b488e23326c2b387111a122d22388ce030f421b942e087111c22299c4cd804b10ee21cc55388d51c86150c2a487ff0c060bdc34a82631c0f07047034d198da234643d08bb30e0a38dc241880316460c1c68f88389917322c41f87b11c721b4439684a51c6e3922725c7090e0a0b1c1124e498f421fe271bcbd90aad322e2b38c8b1a121cdc71b4e4782060d82645c5c119161cdc7234e0d87a2081419846039102180c3478ab7024a08147064e478dca2a1c5328a0b139e265c4ab89f3148e0db465d804b0f421ec43dd87b910861024553808711a622ac72185430ffe0bdc722c26304c2076c11e4e438d2217fc6b84c8b8e6e322a388c7970e2220c461c8d1f0b0600cc3854e41874e33ae2df8cea97a71e5c3888d1f10611c463d686d310660b1415e870b0ede1dd4240853917a50e9e1d387111c7f1d0c5864e3d83d230cc3978e3b8a7a129a71cc9591c6f27445a44e35949225144de8630991725644e8863115091c461d386e51bce322c5358a77144e2a4c52e8a11152e156c18687111015322e6458e33927a26d45a44c8b9916388a717c7a10e0d388e4f089691691381e1028bf69917379c64589c1129220fc3d8863114b21ecc7118a569917379c7178c8b127226c435d883f0f6218c450686c514161cdc3d08e069917379c6458e2e9c6327644b08b489c1715ac240846e9917201435d86e5107e1ec47168c8b129a27143188a670d8a29942cf87371aa1322e1b68b0b1086101c204883f100a1c444c789c712a227243188a730d961b343ab87b90bca21dc0a488588e230db45858843080e102441f88050b3e1684701803f08b61c442938e0b10ee07fc64588ec9c5f0c347178cfd140938be186880b0ab615742af894b1316270c4a689c5108620fc20484070f6218c453387b30f72299443b87370da2216439781ff050608bc0f34e2d907e1ec46ff87b3150e388e3d087370da2381e38287f90e5a120c2978556874f379c1d38a81143e2a0c7038a629c3729fc4aa89cd107e0e0c318881b14fa1ecc39e8a7a9c0f29542ad830d14de272c4c989551412254c4e6880b0b3e1684421883f0a4e116c0d0840710ee382c31881ff14fa322e42c87571c0d0e9e6f38c8b074e29ac53b8a2712c629745088a970ab6082471143a79bce0e9c52d894914be280c4a389c1137e261c50c836d04120c343188331108620fc52c83d307a2102420386bf0f722fa63778aa70efa2ada1d3cde717d228a450e893b12f626cc50d855b1c3632ec4058313062a167c2d088430a4e068420383a710ee179422b885897d3379c1868be91c4e29b44a5898b1386253450289c514d208241b6863114ce1bbc1988e2b908620fc3dc877d0efe0f4c714c409080e2ae2713c30d19f937f6407836097d337f46f386bf1c0a2fa44a689c51c4b18c45334be98d7e2fa470ac9b112723852711c59f0b42382c4214dff92c227643188a8c97d3210c20282090d7e20141868e231bfe18c405480ab13b2111c1b68be89bff210c0128dfe9c47210c4ad8dff8b3e382c2d04dfd861a25444e48a610ab637f2645cde71916252452f8a5d138218c452c883f0f660e0c6038a569917322c536894d138a29ac3188dff14cd388606c885d110937fe41f87b30706301c5324c8b8ab6322c6ff4e1d9c2627e2645cc8b1452289c4da893d070618c440d8e1d1445387e07883609c3b20fc3d9873d1441386e4da893d0d7e18c45114e1982922ac2645cc8b1c2f28444d88939169138563188a0c9917322c70a830d0ab6202c35f88431c0938565b28a969c2717345944e1193ea26b449a863099170c342ad8c8b1015383e441886a9c170684701803f080e20fc293886d10e6221444d8e0d0bbe1a540a28e0a9c1b0c3430185ff17ee0f4419b8c7f01620dac06c4c8b8d7a322c5448e098706301a645c6c30d820824186855b1916177c0a2814907460cdc63f802906d20dac40e80d90b9a21fc4b98ab4991717f435f86bd0412322c1c1881d103617347068631106a24d41e78e089c1b1cf45424e0b8746070c704c36b18fd381e05b85e49c0b25a44f0863115212bf648c87c0893700fc203883f0a4e2bf424d4e03814a028434c4e018f2220c26ffca7712a2272450e830d1bfb18c453986bf101518c66fb86330c621e7459188329bf7271400d8017003224126fcc84314d937ae6f5814a9bef20c441a83fd0f3937d62038cac9be70c841294df18386218444d4def943618e450c4ded879e31fa6f5c891154d379e6f38de914c219345294de98c7a190c5284de794f2297c31c8a6c9bcb0a343b94de38b22117c2db4de194ea18045344ddf8cee19e400d4ddd85362af26edc0ed07ee0d1a6ecc1b302c9375e1b8804b04c5375653c860114d9374e0d681d69ba32e5c03984830e15373e17682f103f5093612687349b9b0a6c6bc876e9b9735e43b64dc9813214dc3bb898d0539371e29d853708dd371603580670c6a33926e1c047008616da60fc6c5183d3706539860114cd36ee6dd8dbf95221dec5414dbd8366058a6ddca9117862a0a623cc471399) (q (ReplayFast.packedGroup 6 0x39963c7870a9cc71ec44b287b31cba2a2407186d10e6e1cbc384824f0902011270ec4ed0ad2174c70e8e618b2618462388611149a070c2a48e5f809612fa70ec7b10ad227744b2862100e6397454786d30f361dbc15c828d052226344ee85ed09c613944bc83231c3939764ee89650f662a245cb8e598da2394e39b870697a72a4c2b4836d107e1ec442184051c22258c4ed89a3061a0e741048e43066a2f4c1e783d301a62a3c7298a890db2204c190832312f213943b6898d0eee1de414e86f305c6094423884430e6a16441c084a30ba12c2e10486bd10a61efc5854be98d7e1eec5f44e1d802e2f140684ce38ad2187c6728ce31caa0db470e4e5599c6187c41a83cf1062390c3d085690c3e33944e68bcc9c87082463f4e1d93b22f326ffc77908e21bca6f6c2090de52b561fe8b2315aa144c2fc8e590b25338e30f856919ca26c45e64b298462338c54b8b290c8633e65a18a5c96532ca471f8a8096532844594836b1c392ca65088cf914ba384c4fc8383149a012c5b28405041237b459484428c23258c4ed86950d3213e402f88fd0c2133e640a8e431bfd338e1ce8ce313c233e2695c8351a5620c2696c79d1065338e186839d0c3e20d467c8e5519c533e630f883510620b242b48ce51a5a33e43cb87ab00e605fc0c485f90b26396e29b8cf299c7338c4e04cf98c3e20d441882c90ad233946968cf9031201cc56a85f91cb303146de4cf9859215a430f8ce50b26144c242807308c233e272ac3cf0b7e341c40e80d306d20cca71ace3f143d35163d88d449c671b345fe8aa7080e1eec4204e258f8a1cb2708c36d1c1b0c347064b2985ee098a4e2c74313e10e9e081813a84af171c5944231874e159c12b823114f2263c53b894f138e25444e48a0714c229bc50e8209061a2d0c53a836d18fe0f4c1e8863114e61afc5e988570dde194432985c10efa27bc521886b17ee375c72a82d110e508c611886339c66289a301ce4f101608ee2b18858846308c412b83a7047618cc6ff8e25138a08241b6830d0662159c42184050812101c1d18e1114d6180c71a4b0b8de22a9c27f8ab68c07276c4d1836d061a0cc41e78b0b0b8227e4526804b1bae0bdc22381bd16f21a6434a8aa710e615243014e35866a034c2c788570bfa20142ef4e1184120db419883cf066a159c2cb8e590b82380c71a8e110096375c06a825f05ee00f422381bd16f2049443b888b01f1396619a80d30b2211c43798e578ef220ca729c2090d7a214c37884ff1c0638ae3c6805f122138965408e15939a25543188a7c938b18f44a689c51c4a29aa24ec44f093937fe7158b431bfd18ce11d8e15142108ee11882570c6628245028977126e26bc7168cbb1ca61eec587823b1cab1afc186880b1c9e158c42c82030506079a729c63d19761eec3dc88771ca3102442146338462095c1d3863314d62a0431e8e4392c6276c4d18bd31c572d0c5494bd384121afc1b686ef1c5631fa319c30d0ace2f4c319863d14c629a435f82090b7e20741b488569c3716fc40c4e05939e265c55c4d19860e1ffa319cbd31c36082435f830d10161bc42298d19066a02d43194d1986d22d04718463384121afc378802d0dde1dfc3be87790e960c342b3839d10ae31fc2df85c1079e0f4c4b089d9133e275c41c886b0c66347c42c830703b208a416582a3012a10540eb844697a70c342cb836d17a618f4531894b13861afc104880b0dde1bc41988335016a1df43bf845307a621c45fb4bd386da0c342cb8843107e102420387b917a6298c4c589c314821afc104886d10161bc419a80b508e615925e9cbd306da0c3435f82090dde0cc43bc874f079e0e8c41c85fd0bc12f4e4e68955169108c612b83a7152e29b451482310c7618fc7028bd315061afc1868a130412277c4d389670ace0db442b86ef066217043be877f07a627ec5278bf70096375c43982d104bd08c65148a9704622f4e5a18a9490af1bc442b83348e23034c2c84231861a2a0c509820913be269c4b3836d066a0cc470283cf07a60f4435f8e4f0dde202c37887790efa158c41c886b17ee21642fe888311aa0a0c348869501b211dc0f38547037e08c44394257874e1c4412b8a7914ee25444e48a0714c228745e986510ca629cc4e489c7129e263c7218d1914e139062b385c10ee3040c2da42578e2218dc72083a70ee218f43248647140a286c5358a69129a27145e98a6706da290412b8a651a331cdc68c4257861a270c4c5894b0f661b1460f8715101608d41198487091621dc42c80bb016a315c19a85c104ae048c4f647718e220e9c4b489e1152e29b45148bd30c7618fc5488a1313be269c4b38e430ee22a2a727c6cb1c9b15844054e4983861a6a721c30d0d8a202c2b185611c721c5c3db887710b20a0c0ff81e69c7308d41198aa88e231c44711ce23152d381e18385430ffd36d60df887311a11dc639b89e11a311c461d3871114ee25444e48bd314e61dc464e8a708ee31cdc4e48d188e2339041d38711144e268c4ed8a1115260db471c8a89108620fc5ce84050812101c3d887b310e62a9c547878f12c6276c53586e50ace0e745268e0713f217041c081030b6e0d842da83210ee214ec6da4e0791a20db40258e430a8615243ff860305ee1a547038dd69c731cdc36889dd107e1ec4396872f149a1294251822f04a2) (ReplayFast.packedGroup 6 0x31cc31b86430d1635ec5bd89471c8224ca707ce0f01b135ee18683d518e635bc1d588430c12192473f49c58462102420389c51af6283c1c18b0d103a16fc5018d6f12ee26bc73a8e91154d326e3048c9a9d2324dc4d783d518e620a43048e91156d39d63218e75107d3a463c38743141139d63de873d141535ee2e98d7b06d20dbc2038409080a278c6d083d518e620a43048e75107d3a3e2e08e969ceb1de46b789e31b4225dc49c8937136226bc3d88869141a39d450181c3156e0a943c38a090da61db43b784dd131201cc38381cf01d21cdc5058da9140232be6578d289b4f16942cf80bb01ed368631b86431c82280a6bdc977126e26bc2038409061a0f546d08c731ade20a463f83330c120ad406a8d7b10c22fdc437883f112a22b44878869029a1e2c1d78203050d36864bb8937135e0f546398d6f105231fc30482b51be127161188da11b4e0dac1b4881b9d1e2c1c40d85cd1d22190c49989ab080e10241ea8c731ade20a43048e9d0f0e271274fc0b10abe16826f8cab71be22a9a74ecab703853a6e3d98a869b4f08c46d0836d06d60da46d34e9981a6163a74bc10306c22cf41b283210646162c22f80449ceb390408186710cda0d841b2880f06421dbc17486109b4f27dc74a856913ae267c4ec895f080e102420285d3061a0f541ce8cd5038631cc414883f1cea17f430487790f6221a455b8a8d05561e1c1d78a7f028605343698da717c217e4057876f0a6e25c40f8829706ca03fc00c4e958c6e190c7208a5a9d272c1c748c5bf0b9a27aa6f8c647098614743048df10d3139c63aa8286804f00a40138001024535ee2038409061a191c321868b10da2a9c5bd8895111a2adc15583af029a39c46bd4e8f9c2625ca09ec1030279368663985fd1d163682746c5690b1d3a2e18683d50ad23a2604f80a50666034c2c984711cfb12fc4dd4da1861a2c246d08c730c120f544148d6f080e10242e9830d1cfa00ec00380391c1a39fc092886f075e1a2c459883f0ea20a1a73ec5d31cef31cc3048d6f080e102418683d518fe383473f81ff156e21bc1d78aa71166191c1438869107d368663986091ade39f46d089731266101c2048e769cfb0c343218e89161239f2744c03f0076169273ecc730c1235bc73e4e8798fe3834742c1ff156139f63218407081239f2741c55f016e16826d0cc730c1235bc20384091b42251c4c38e779c1a2adc55386470385368663985fd080a0f542b78e831cee390c1c085c10206264c1b08321064636842c54e839c8617041c0810312a60d845898e818902162a73fc30d1c1a0ccc43080b3112a053273bc409080e35bc63986091cee39f60e18e7b9c1a2ada73cc009001a15920e1c89903862a9a73bc6371c8139d644a888f10da225c32381c38a3a070c34c4e73832e1a525afc65516bd338e32a8b9c8987191c67142318462130c7394ad58c3e20c441a856915aa34aa3d6c83510661eb455f4e73944e26d449e8bcc898708c42618a77139225445e64e71816e03e2737c6d30e0d37d62048df49cdb0c84191896e9cd7093c25286109cd300e401e825e9cc3027c05182629cbb0b5416f825a9c670b6c55c4e1d88e21c2a671c51d0d2112b6256869896531e844aa48798dc20a443b744c384622ca467184c3152d1a5e0d684468c23006c00b8044898718445088a930d2e190c32386490c6e384418684c314ba2844549836d1c3a0cd43d88a5d0ad2174c72089f901aa21e454786d310260c84191897909ca1e3c3b6487994ba276c4d187bb1c662a9c00686cd10f2202a70eca1115260db40fe81ff0ad2284470e8e339c8227e44ed89a30f661eec4398087116a22ac52682f9047a2f4e0258260898729745088a9306da38442e9896313b6268c1868841080e2a9c43980871c8222d445589f917a60cc419981ff01aa035c7308bfd156e130c365880b0eb2116428084fb0e2a0be434d823d023209825e9ca5d1c8227e44ed89a31082101c553840514222a4c708836d0ad2258c18685d307a60e8c1d08ab717a60cd406a8e33151e1b4c4098321064625e422684e51c162ff443c84a310161b245444e3396ba1b2c7194bd38ad20c340fe832f17a6387654786d310260c841918979090239925e9c96312ca276c4d18b5d100a1b2c3628e33151202bc06080f10b7634bc251804696bb1d6c27a87608d2f190c52e86470c9218dc5088a930ad20db4708896313b6268c54082091c860f4c34b87b117d22c2c5478a890db2204c5268e4106420c8c4fc89790096128c5ae825e8d2f29744ed89a31082101c43988b51c820be44fc8dd7149918465088a9317a62a04508836d1086101c204883f1c22174c4ed89a3061a39a43088331066607fc06986971cba2a3c3698e61154e2e7470e8a889cc322444578287075e02cc0a64e5d8ad2258c4ed89a30ba61ee472e8aa710e6188455b88971cc11a5e4218407081220fc4ed89a302ce05dc0b4816f1cba0ebc34b82870a3a22bc55346119086101c20483cf07a61842734c7b10ad228444ee896503fa0cd40698e69151e1b4c4c487770ede13743cd870300e618842c94e698f62276c4d187b30f722a2443987370da222d439782f91ccf08bc12d4611907e18445ce87b915122a3c729c6d11c3b1e3c729461192c6276c4d185d3154e21cc55b88971c3a398c54786d30c22)))) (q (q (ReplayFast.packedGroup 6 0x1e5e0ea838108890ff61fe86d30f2e00cc01a870a9e033c2c7804f0d806200d431485949e1702a405686930d713c263148f078ace163a782c1c51d813c0e0ea85c518cd34b66fb8d2d07f63472780c0a9015a1ada77fc62910692d3e27b8e2884c7098c582c25f05a20be21fecb0507fa2d3a77ec51d0a4a12f22cec59d02493bee2488ef98e2a20142cf4ef78c160f644154ef591aa21aa779ccd519362fda16ac2d505be0982778c3d710510ab6130825f055a0be2777c4070812218c714891b07ae1f04776c78310513bae36482330e2d3ba62c58ee788c23b9628384849dc73ad42c94ee189123b5a76fce9f1c413b7606985929db715a430f858e9db3159c2b48de69daf15742cf4ed5973e1642769c02900560cda768c3d518e635bc41486090f0e2fda73dc36b15ba39ea767c53509d13af675e85f09d9b1e3c3824ecb97fa070a764c5771d8f0c8c4094e2f8e6e1b447174ec586423b0e37088129d83012c5e5812501aa03e2567c321159d3afe2ef84f30bc92fa63dc8be89cc7034c19a81fd0412398c5404ebd836617e275dc04b1ba93ae612887349d6f03cc5fe855d1016116c2cf4eb582fa0314077449d809612f424e84be9d6339044f64ea59c8226fa738c1ff1c93036419a4e35861a38d25f4c20917d138d61e98d649beb121c25e89ba97ff07fc19a4add861a0f4c5ff49a59bea1682118c27d0edd064e05280a10d3504ae1188193145204ac50e8a1b0c7a18044d9897b127620ac1ec8cae90370f5c41482ab0751070e2048407154d04ae0c982311452070c4d9897b1276287440d85fd0c12182c0958843161a101420484071c260e0c71f881d143e16fc56e89a51051375628e8527097926964d9897b12761e1c4d24add879e0f5c2228ab71a7a2a9c5f08519035a1a0a095c5fd0c6e190c3458a190b7e2b94683881d01e2034c1b4812b0242279244bc7871301206e4d9897b127620ac41383d707b2206c4218b0d0812101c44b89a5956e2a9c39e8b9d1441206e50e8643168628620e1c193144a08c41ce8a29136625ec49d8a1d13fa070c40d884319aa10242038caf0bfa18246ea8a29107e1ec44218405143a208c28c8b79173a149c3dc81bd1442288c36c8add079e20a43bc876f057a100c0c4817f17c226943418095036e34bc14e49a58db226d449e8671138a094439a85ab13492b7636c89b5127a111c1808307138a38d450c85a501e234bc14e876f15ba35e42728153011e038c0c74e358ad219c408585f117c234bc272815d011d32be4218407081220ac413869109860f5c27d8ab8903727f42e989b312f624ec3248647103618243058e35108232bc5538891156e0f5c41482ab07520eb418a814c995f0dc46574e35936625ec49d84071bab2a9c55b83d710520ac415a8dd7142d206e323864913fa0dc44d9897b127620ac41383cf07ae0f6440d8841195e2a9c55b84fb09fe397c50b4caf85aa0b7c130804b142d206e3bc86470c9215a44d9897b12760e742028407154e2adc27d87850f021a6c50f8a23037a1b4c223881306020c1c1908323053a2acc48f41c393ca15a44d9897b136a24ec49e8a1d103617f4304860b1baa210c41f84050812101c3d883811d1e28640e18ab7054a0f5c41487790f0e1e0c50f8a230da61dbc4c487071ba21cdc0e780e91b52285c6578a20903726cc4bd893b143a20ac41383d707b238d44218409080e206a71ac9e51bab18dc3218e41143135ee2828556938b26d400b801b0032247a44bc7851c69206e26188731be2225c27d8e48832708c40c9881b1baa31ca40dc193046235ec4c2819304620db41b5881b138a29d44f78eb1108527164e28eb314d1206e4c2836b06da3a944c2836b06d208c440d8e709d67384c4f64e71930a0db411881931ce13ac612b8de69ce337846394985832608c44c28d7b940e27145024985832608c46bd898514c236861ea830d18e6175e1d585d7108526161ea8c7f03fe0c341998e0d1c8629844e3894f131e0e744c28c730a02181c43788b3121e36847438e4f0f1535ee0c982311ce227144a589c31af539c64e28e709cff159c2c84e778702391a738c9c31316252c73b49c58c0231ca0c9c9c51426064c1b6836b1cfe2a520c9c9c5142629e42e982311ce2064a757c19b016e053273fce1313f5064e63983d5061a0ccc7068d6f13be259c304886b11060eac5278e7f0166066c0c980d91d5b012c0924e71938a29e41188a130ad239c2755c2d304c13aa62a3848d09793a9e0d08197024919060d28641154d39c61ea8c731ade20a42fe860907aa0c344ef89a712ce31fc706833303fe21ac43780d3110622cc2c98471149e368406c8e87009612ec22d84591015368605980b5075e202c16c8e70938b174c11889c5140e36841b6836b1d4b29d4751ce1313dd36864e3894f1b4229d470989ef1d430c341ea8c73105214047068d671c67183443088f89b430f544e3894f061a31cc4148d6516f7140430688fd1c22017a4e2c231138a2dec7198da110853a762e6881c9d2b00644844da186d2190c5018da11682283a6d0c36f1b42278a719c8430c8e19246b78977126e26bc1ea8c73105218241868c7f0752210415a8e3296f72dec1b6836b1d22210a749c01912e13a463218e931d2a27da745c9ab1ceb03c40924b7b8ba631cc2fe8e8b1086) (q (ReplayFast.packedGroup 6 0x3aec70287b30f16243c46b88e90a9a35c24a6c9bb1306291c7148f1d173911e6095889d07aa101423c88f50e9a2d3c72148f58256227447983d506d60c3434389a91da638341998a7f1326272c52280d31862163c4a68f190ace3bbc52a44798256227420288f5134a2d3c63985fd08f11e5e3cb89f6969f0da41b6844503aa27da23cc30d07aa3b4c202896508f22bb419981fd01a630c42c7880d0ace1c1c56a81d5088e1fdc35c4ad592e626ac4f689eb0c9a3bba4d2c79713d1259601880350b2923d644e88f5006200d44798594921b154c5de48f582560dac44e83d5080a0c343438aed1da6383419981fd03fe034c06a8c31121a11e472c88f51237159c186880b123626944b2894c934b296c4c38a57137e1b1c78c8bfd173a070a4b2c64d0b3e00fc2488489091a273c765494d86d6270c750491b948226ec4c18a47147e1b1c3258eca88f33c045cb862b08f124362ac88f58b1e23ce2fe8c7291df1de4414489d8256140c005460f88e2162a281c5c9160d002e095800b0c1e140c5498e1106da172c44e89f88a07140c71848ed890632ca44dc0a5013e39f2281c3cf06da0c3419881ff1612390c1ce8757132625544e589cd0b7a172c56a8a5513e2298c44d8503107d1d5e31487568c1f101477f8a930c1e0db4708889d95ba258c4ed89a3080e10242de8a4d14ba012c44e8491091a21dc0438b0f1176234617c8e44913b12f425d851d169d226e53185bd10f7193452a405183aa0e0422482c308060624028814090bb155435c478983aa0e040a047578f4220c23a6c79713e111e65cb81d308f1002e005896113b22d24549449b818603ba005c12b0936002a2a7c5550d5d126e24d854f13b6268c31b836d080e102418686870666034c6188a6b0ca219344368a5d111a226c72089f915ba3c14526449b880e102420283d307a20f3c24d836d0d0e3bfc4ed860f149a012c77e886d010e226c45d81c505f2049c1978dd68017002c268c92f013a2d244ed400b8256002c202812b073a13442a789650e9a27e40ea838108920b0c201862b01d21ae43598e97186204ec2a980ff0d091d361b689631346101c204830d0d0e29340258add06660cc441f8dd501a607fc4368c31111a226c53581c50a063b022a7cf0d1e022d22268c405061a126c268854f1dfe183e3cb89f88a9f0db4721830d06660cc441f80d303fe1ec479485031dfe25944ee8a8114ba159c2c78591149a18ac3138471009612fc5cb8e0700e5140e2ad85a10b3e3adc29381c280170c341e7849b001613461b68b0889373bfc4d14479888e1fd435c400b879e11e441f83a307a20f4c1b6830d0016126c0e18e2911023afc2b1856101b22ffc5fe449b86da1ee429185e50bc215642ad85fd09360824791449b9b521b3c41c87a11c29002e1e78479107e0f441e9836d08120c34343854f1e4e070c477860f0016126c5f48f2909a2398a24dc3cf0e99002e1e884070812021c45d82f907a638a41e7836d061a1d5c79480d3066a07fc41f87b3080e102443b8b0f10da22346d3800b093621642af8e45101612c425785028017002c2ae89a48eaf21b44468863123620fc3e0887b149a12446d3454f907e0f3c20487b90a4e153c3a6c87b1b521b3e52e8f0313f1153e1e9836d061a369c2cf8889111a157c2ae88811ce2217223cc83f07420e8c1e883d3080e102418684790a9e1b3c0e18e2910c6246c75f88050ac615845fe81ff03ce38e43e084c50ebe14042f046cf907e0e8c20485230bca17842ac85630ac217f474c83d306da0c34343833503fe2ff444e454f8ab6167c2f285df0a4e13cc7144479907e0f441e983cf080e102434388d10d9e070c714886310da234c46f88ef11e223ac446889b0c1e0714795883f07a20db4204830d0d0e11e2268c8391caa1e845314479866a08245e581210a9e03e400580bb08f2202c26885038e9a1d5c28144d18f12134428146cf879e3cac3674887847a0be412d487b9e022532367c5230a3e1ee43de836d08120c343438ebb10f61b3c405487b8d0e3c9c79246cf861a0cd410481ff07a20f4c367800b10f623b446b88f510de243423c88f28d9f0c3419a820903fe0f4c44e86cf110d3c96186833504120f441e985590b1611c444380bb0242071444c88ef11e239ec479c60f11e5221e186833504120f441e988870c1e22744788e7b11e71e24281489d91122264792488791e623f4443889d1e4b03e40e2812091a30f441e983cf06da101c204830d0d0e23440e1886d113607147928f2b81a63ca67938c31106a29aa792c335024207fc75b48d1907e1ee428f85230a4e3aec2d2859f01e615642ae836d0d0e3c94468833501a6163c793c6290c2a29aa468c1ff0412216455a890d10d623443c484790a053c962fe860f11e62ad40ff8f239d320cd2790c1dd054e0a1a78fc1e1041d3a5e2b38e969e3b38cc3288e289e370ea43a888409e3331cc1ea88290a020db471a8e290ca22dea1d3c1d5074d1b3e22a86ce874f0e041d34eef8ab631cc2cf883f02ee1814248848d1ddd3c5e0ea86b29bef117c2424c318ad218542c7487d90fa19624a6c94d1862299a4a6cd2d106a18644a64d2d9bee18bc6964f158cce198c308449b8812126a789c039007a264c104825e9e23034c2e5858e9e1f02a4056846d0d693c2e73082091395) (ReplayFast.packedGroup 6 0xe5c4a64f35806a00c430f8f338ad2164a798c63d1086177c2028143078d3cbe1f08861118534262b38d08929b00c4017894c885b0d24216834a9e5b148c795c45109993ca664383c69ce719147394f27802a004c0088c731e4b17f46cc8ce58ad23392791c86111860f7a78ec4a90b753c6633a85f09e1b19d44254ed38cd6212a765c3f9069537166db893c9b130f8c1e24d69881235a2594c3971ba520be3f1809a8d4f0f54414434f848a10541b2433b898620fc421892f124e009441e82e119aa371434a426f89c6026a035c2990edd01a6769801500260044185806912d201ac3e687d50fa61f1c48b809b12ba1b1420e8f0d109501ae1a7884880d3204467285fd002a004c0088ed3061624bc49380250d4e01a44bc861f1d9618a44828843107e2544170806b0ef220bc594879112ba1afc3dc880b1c9e158c34a81bd032e111c553830917fa242410086ee80d70054009801110760da44198d550676250448f837f130901a64088d090bfa00540098011101e00d40198823104e20ac3bc82b70e1625543bd8785124a09bc6c4883f00d618dc407803500661c2c4aa88111a12005400980111da60da4497802512a201a432187c50f92008c48b85c10d7a1c5c254891d0e2a0b742dd8ae701e205c40ba81209b13204468485fd101e24bc49380250f6220f4170876d098236244a88695098633546e2c197157136262fe8015002600442de8615129224141a8c55b0bb909be4088d09002a004c008884310821ec4034806b8b7a18544a4864d120901a6407876f0eda00d4019870b12aa20446848ed3002a004c008835112e201a403589511b8a190c27180230b8225142ab891d0ffe1fe417b826f0602242414e8dd70632082448f46a7902234242fe801500260044769880f006a01ac01984050866210c4208ecb0f6225e441387790e161ffc4aa86a70ef637142ab8d8912493b4e00a80130022204401a8031062e247c2c985fd1e3225e46398ed29e330c5c78c8969006a00c440885930bfa3b2c314895110861a5420281bd0892111418483e90256250278cc41900220054009830b1092212c3e687d50fa61f1c48b809b12ba1b14786c6790cea252467e89049e0f10645a54f0583aa112254dc02f00662a6a77fc1b903660f22765c811006a00c400a80130022164c30f8629120a18f44a84e978d821b0c55a43519d2e0d42760cbc112d104f6018802f02792a6e184827a86a30d4440885c91a1124c635e86ec86a30d444a489510022004c00a8ec112f224c4765861f120a25142ad8c0717d6245a1a8c94912a2004400980151d8225e44988ecb1022187c6848905128a156c5f5859f12b2121c4078351102e1cc2498c811002a004c00886370c8618e44b48905108e212c1798931084e0efc77f809a9263211c42582f3102224c4034806700d610ac04d8a9b1dff14e42fd4efd8826212a760c94912a23b2c2fe806700d6208c31a88111a12005400880130b9a24747608b0c9da70c7c4834ec19d821cf44aa80150022004c48b89451da625a4321892f124e00945ce8cd50d2a326c413883f108606fc3c382e115713bbe38c80f51c713b4e76986730cea343404d4ed390220054035884715f2212c3ea87d309d2026c0d885fa9d9720446724ec1901e00d401987430e113ade26085dc9d4314dc2fc4e99806200bc0e480ff026d3a5e40885bf1a1130ae2de8f068f37082c61547998f361e640394e8981d60d1a73ec06f00da1eba200c495092e2aa21ffc3ff080201ca738c1590bf1398e1e382bd07990b5e16b81e30509395611087069c631bbc712c8070661385621183c49c0f272400c801712e92fa636c8e2496f70f6c3c3882896b31b0c187880a969f0df41af4ae7807e2adc48d4ad58db61b74492491b8a4a0694553490f8aba12242d148d781aa0c44199489d8b1e16440c68b5888f3376c5734051913a0f540958051169e11e446b85cb13ed23d600c801b0085235e2de890e8f2f12242468eca88f31e5c2e58c7307aa20a4280836d1c6a0c341998ed31c221a1c4b989ab13d216f478e8b7b1dde27aa028c8d702560e7444e882308f23c041ea840511ea01445f448f591ea235e095839d113a208c23c8f01080a235c48d805113ed246e46b812b113a36a448d494d83aa050248dcc7307aa20a428087790bfa0db418686871da62bb470683331c6a07f40698e590b1e30c42b3894d0f122b5246bc12b113a235c48d4cb38ca22e7248dc9d7133e257c3438c7307aa20a428087790bfa0dac1868add15da38341998bf703fa07fc71980d301aa2ad472c85d30b1e158448d48d7825622743cbc68711ad11e644e83d5025611e43cb8b4f969e172c5f4c9f713e22ef61b68e42969f0f54186868706d616f44d48ed31c1a0ccc53f89931396291452a8f191dde3a823cbc3d5080a0c343438bbd169e1e5c2e585bd1c2225cc49989ab13d227ac78c8c7310520ccc71a8eef16f52ef634385bd11ae243e4878a5a934b1f14397490f86d62b7463983d515da07f44148e0d13ae267c4af87790a0239647148ce3150d235e1b586e507aa101c204830d1c2231cc4148ed315ba2bb419987790a0207f40ff80d51cb2253402588d7107e3bf448785590ad2246a487c30d07aa0ccc0698c73105214042fe8ed31c22164c74484711c5200fc25d48d78096))) (q (ReplayFast.packedGroup 6 0xd9a4a6c419006a255435e855b16b2202c18889510b4203d44a64951883218dc425494d8e1e01a44978927002600942d0859f01e210041b382cd04a5250601a8955002a004c008803106ee247c1c0891d125e249c012894d108620fc1708941120a156c4ae8b590b3e03d40798400928300d44aa801500260044018838306ee247c1c0891d06fe242410486bd005e33dc671894d162e13fc497802511e2250407a8f611a521694090849508ee035c77a494d802a004c008803107060ddc017837f0702247432a864d0cae2414478c03512aa005400980110d7a247c4848cf7125e249c257894111e21c5c4208945846a01624a0c03512aa0054009801116f624e679a897891e324bc49387bf154e23c43d9803512aa082458b84ff004a2c2c3c6882f87ba035c19c44af90760054009801112e200d44aa8909123e24bc493802500a22b747088b0b10810cee01a89550412214c3bc8f63106504f609e825284d310645b5413d85e23d4a018c031002a004c0088db7123e0cec68485bd12a204f4202840d083225044b488430c7a241479a8f2712f104f668485bd002a0044009813d1b6e01a4033836106be042c2d681d7109612bc4bc8f3502ca24a44a08269025512be00a8013002211141e78f2510550cee6db8069095e253419d80f1105e0d8219dc4af129a254474c8015002600444a48db7123e2514034833b12d210641af8f37127224124a6c5cb129924e620c8945109618dc3398d29013609444ac433b921e043c017803512aa24bc493801500260094008895d120a3cd44bc8b7b067625942e589510c8635bc2d08ef319362184404855f156a22141018e488677004400980151e6a25e401a89550bfa185441389510f0a190c19d44af802a004c008894900d22474257893901e204346d7835d035e26144948979109625a44ae890519ca17f479449858026004400a8db7123e25047608015002600444ae89051e6a3394479897892bb156c7b94939802a004c0088db7123e00bc01a895500d224bc0128b5b06c22504202841915ba25a47a2890516ca3cd44bc8b7b07aa20ac7b586a6895f01a4008803386be0d8c20b810c806300c454d8938806301a401880331ed22514017803512aa0054009801104123ddc7bd8475095e2bac37789590d7e3df44928b7b1efe1e444bc44af806a2554104832904aa251403487791f0225742578959130a0d841af822f04a2096c17b8d85089206a404d49858652103420a84170832250404d89690f9e3dc44c244af806a255403484af045e0d7c202841912d23e0e3d988409f03004400a8013006a25544a2825500d23dfc48b8f8106be08bc257cb89095e097a7c0c40d082a105c20c8941013604ac3e48f709eff251400a87c50db22fa4397822f04b6097c17b804b1a4e04f449a4f7d806a25544978927002a004c0128011100a201c36186bd0d7e0cc419a8959124a05d45f48bf7090e2ad406a80b1126a168c011813d8b8204f27bdc03512aa082400a8013002237b43788b170ef21aec35f8959124a1f145f4872f090e08bc25a825b1ef3150c17b87fc9eef11cc36086f09eeb249c0128311061e2ad2581c0f116053dce32685a09ee3154c3fc4f6f8a3a15327b6c48b09753dae3c28e329e8b19344214f378ab618e42d0402f802a004c0088f4512e20da46db891f06de24d41b68939006a255401780331e6e245c35e830904e208bc38c8f6b0b82251424889489ed700d44aa8015002600447a289711e6e245c1b48db7123e0db449c86bd005e00cc1b78935061209c41178719027a252424889209e6f0da400a801300223d144b88db7123e0db449c836f126a3cdc034882f1a613cde2e58f369e8b0da400a8013002236dc48f8e131e8920be20c882e9e8b24741b58f45127120be206894112a23dac09546039092004c41786029b6f01a46db4f6b9d3201a40338015002600442028419081a10544b481630136210c5b288410c7a008c482810316aa0d8c4ae82490f66245a7b4c34912793d9e2f88f658a7e1db27b0c1970332210a7afc3811e83040c5ad4b75820617145ba496185de094a01ac0351c7e2582301c2f104a500d601a80330c063d02732c22f06cd371612983668c07005400980111ebe24246e28f650c061aec40687150e2e2514248848b091e008c7328405083221044b44e65845e004c00880151ec2247c034892f124e00d4018802506be0d9c1c080f1123a012c091812501aa38e40df85910b7a2542301c015002600447af89091ec2247c7b28eeb006a00cc3858e650ef21e844ae8979128a1b14413882907aa1c5438b875907b60f74245848f09e6180a7b2c7b11ece39947b24f678f621b4c7b2c95d0f662fec4b44f63879e0fa463f89409ec301a4018803306ee0d226e2c06906d20db46e24f5f86fe1d1454d4603925e249c012886b17ee22b446e82d70ec2133442c83110c053d760f281db06613d6e28086908a37146c2a64e65806a00cc7324f598cd2211a73fc5c11cfd3d5e14c83cc9eab149438a482f8fc220ba7a9c2e90edd3d4614c87769e9f0a6421283cc9d0b08147424f4d8caa12342cf4f4b8d8221627a4c035006216f42b3858c9e8f0bb41e64f458e8e2a6a7a1c7b910e53d064ac8737179d3cfe0088013002a395c4bc4f3d8f0a37b479dc4fd104d3ce6059814a9e6f) (q (ReplayFast.packedGroup 6 0x77c4de8ca792da02b4055809d125a12445f585a51df220142af855d0f621ecc3de88430e3227540d0878f1c72329c3fe41df939a077c78085fd162227247c289dc8c1f190c4e48089011602343268dfb015218dc05686150d61077e78089c90c86273478089c903be26b43078ce108f1183e35e860f0de23e044e486bd040633844b6809d125a167c2d287191df2157c2ae82df0f7a2d9442c83ef834221da0efc9cd1076165c044808d13921a0c7c38f890c1e043c35e896d013a022c044892d011a1bb43788779056a077c6fd83ef13ba309c66a878519c62d943df805f156e23ac55381a11ec234a454cc54b0d310fbe0318065106e2f8454c83ef1d69077e35e896d013a24b42ad8f4512ba32ec405859f05c203d407981df08013e262c78f8792da02740458089125a02342ac856d0ad215ac23c85a1120237ec07a80f303b23d1465d82e108013e16321896d013a24b466a8827184e338c5b287870f0a1efc7398ab89f0326d47bfc0eb0b1d3df6378880706693dee6708b889eeb10347b9817d15593dce1bb83469edb0c243fd4ee5954a3b927b5c36312c20d827b4c29b0ee93cfe1a4834503123cfa7b1c319068a3d4e1f583ed00e53d2618d86d706920d1438387090312144c79fc2c900e53bbe77c859f0b4a1ef4402855d0abe3bba794c5671e513cd636b870a9e5316fc2c545ab8ae617e42f880c50b561632793c515031a01ca11dc56104753c960bd816490673c943178ce516e20fc44194deb8bca17740ce816d1bd53c9641a883107e62dc2712ce250de13c5639f82470e5d30663c28c189e1b3bd422281c700e53bd618384429daf0f541ed88c78816231c5fb4ec199361a4434a854702e22ae2750c7e31a153a6618488029d1f18546154e6b805a00ac3794e4980be24443c54ddd8dce38926e8c0e501da05926e6c5691d422f826e5c9ad0032006c00b891c806720440194dc5831203ba6e1c44f1dad11e60458089011a15642b4859f0c7237ea008c01108f10ffe00883fe9b6f004478a48f5802223d23ccc0110f3118c60088630913b004444e4d2b802234aa3d6c0110f5936ce0088e8e9b3300447354611802218426cbc0111ba1364e0088dcc9af300446ee409180220242696c0111b65347e0088dca934300444d0408f8022023a021c011008534760088d9681270044049404580220112684c0111b85011e008804697a300445e84cef8022347a5cbc011172d33960088d1c957b004455e4bdf802235e25e6c01117bd2dc60088b70969300445a44b2380222c8a5b5c01117992afe0088abe95c700445714073802201ca3cec0110f392c1628984849583193441f4abb8a0e139a54dc01112022d224c2c17f02c525a6314883092cb0aec14e495587f225543d4883292ab0fe44aa883492b3060c22349558022240468f4951830205924a4c6d90e6924f60088d2c926b08d472e871690430dfc2068d9280d30044022804306160c3463e890680cf080c1878334806b1064018c37f06c900be0858360804b1d1c4104011806200441c08934802b1b643ed806a80271f5c4244011806200441bb893c8023009401a8955041600c40178015002600441c1837f12e22424708890700ce2dec4bc4067881a01a403380111e6a0fa44948165035e069c1b3822f1576096a4a0c1af021924be0d78164924f1f9c35a409b8e7e2e1a012c011002a004c01a8955006200bc497802506fe2424104809b06720cc406b88070dde1bc427f8964813700bc00a8013002200c41c18971006a25541bf8909041224bc0128941066a035c06a809b100a1bbc37884ff08a609be55b886b116e235423b804b160a375a04dc01500260044018837f1212026c4a88011002a004c4bc8f35120a00d44aa820900d224bc49380251bda1bbc35d86c30d82217c42c88c510d60f8427e84f11026178c2ee8567074618dc4a48f451d81026e017801500260044018803512aa0dfc4848209013625644978927004a26a4483840d04de1bbc36186c11e7a2ac2137c011002a004c01a89551352241c1e780690ef220943bd8925078e0f143e286d902860a643b684c10bc624140af826e92830f3c00a8013002200c401a895506fe2424104892f004a201c37786f10ef213fc4a083dd12cb2fdc7ba8f77124125060098015002220cc4bc4603892212be2ad8cee8677012c7b6409b806a255435e870f006200bc0348067002a004c008838306ee0e041bf891f123a242467b860300460cec04d8905095e241c206894102ca24a41e38979079e20ac2fe8f491b3125060348013012a042c6e244af92d232cc00a80130022242448f8051095e24e632988428137026c00a8013002224e204dc011002a004c0188377123e0dfc484803512aa1af467b87790e1e1dec492894100220054009803106ee247c1bf8909006a255401789a9120e103430180230e1e01a4129809b129b042c1b3494186fe0e0c01a87cb060223c63a487fa8137004400a801300620ddc48f837f121200d44aa8383005e26a4483840d0d7a33dc19d896907022474387806904a6026c1b3851901e223c47b081250096248219dc419006a255400a801300220cec4bc877b15822492301c015002600440188377123e0dfc1c0891d0b2e25044b48603129a24124a8c3cf1e7d180e20c8f0d08320044034810d0c06) (ReplayFast.packedGroup 6 0x111c3bc8d3a8d0b3c042de89c10112022c0468dfb0ab602b40548c2f0d6a1a144de863717d63c1c4e84cc5908632fe0d085a099630d846f98364992f07c41e64c8d8aea204a644c0f50cae168261cc37f1a612b1e2bb8ac6981f183c2fa88130632334a5fcc0cd19a60c9448048a989ca17c22e1cf010b8627644548cb10b9626b2454cc8917f220d460789cd17f220d41e78c390ef238c43c888a899131e8461c4a9f8e762a7a2e1cf010b86270461c8cbf0f22336a61cc83117f3186461c46938ede2752307cbf913a21b6434989cd11521aec377860f13ba2c446064bf98d26273430789dd16222fe2635c1bf0d29313e23584a8988702bc4804bf990621de43c88ad791522baa37ac37904e109ae1b3826b06c11a4e30789dd0d2602b405587a110051a4e36889d10d7602b405586f5137a1a4c236849118861c52349c60f10622772307c60f0d261c3c36888668d27183c61c861513922fe423685970d2617f4407880d011a01944e88c4f139a1b4c36a86d709d224042fd8c97018a26e44158c7315ae0f3c4da8591068e0e342e84c4f8c1e11b42fe8f85189e27823b2c1610795183e032880d0eca162c3078b6f101a162c232808d0da212a462b8ad713811d96044808b011a203430780650eca1b4c36a84e90be237ec63589c10ab61b444e886d71202018c14f89d5101e2bec56b8593018a03944e2830d137210341e64ad78da2274435d89bd09221c543d88ad698d70224045808d101a183c03287650da61b5427485f11bf61b4436b890100c60a7c40785bd139212a430085bb1056030c06483cf0b260f2c37e89b9069631cc4e24c618f0a209a3b2c08d0116022463089c50eca1b8463586d913a21b7c480860f101a1aec2c980c501862f846fd8c8d1382156c405830d191226e265bc605104d323636f86d9101a3c72644c80f0d76156c67087190b3e08bc326836708462782635c06516dd31863b286df0dc22404406806501ca32325ffc92d013a21ac4b68bff188f08cc42c4c3d87ba35dc19c4bff92da0274496886b17ee2164456830f0512079a590c593018a17d23b2c9cd0d762ffa307c6bb0c1e2c844e687650db22ffe4ea88a918791d9630789e11642273431b80ad0156274441f8843173a1ec43d989d50eca1ffa5f6c80f06fe0d823b2c405101e1aec4b6809d125a1de43b2882710521bb437783cf02f20acc27e83c51c5226e2590c9e10c6e20fc36886d319892b5e05680ab00ca2dbc37b86fb0ff9183e4118ad71642274430789bc9643018c03286d90da21eba307cad70c6e022c044808d17da2c8432f860f198637ea5f6c779015a02ac37a88010f6218dc4138efb188e2702590cbf915ae1de4411880d00c601943d78b6f0dc21b7c4138901188e162c2c980e10ba12b5e56b80ad015602a43ff884519112b5e4de8bff0c6e203405680ab011602240468c471382162c2c98ad70cbe37ec3ff855b17d92b5e5fc89c1101e1aec2e8813501c204b456b89d109222c82627cbf1104d3126473854a988f022c044808d0cde19946fd860113912ffe2328065090a1bdc6354bf997f227343a180ad015620045fc89cd0da21b4c045808d18c21f925fccbff0786203c35d80650dca31244e885bf196e27044de8c4709221b8436f890101862fe462788170e8e3daa5fcc08d0116022403283c317fe1b9465b8c470dc21b7c48080e5138a31245fc4c4f815a02ac62787fc98931aec36c873d115231225fcc9d10dc2018c19486e504561de44298bf9136132de4068c8d96de164a63ac1610bf12ffe40c8743078620340328b6f0b152fc605680ab0ef21dec6464b6f88ca12123cbc0ab01522fc2358c4651609183e4e086651e1d12261868c7483bf077c4e8860f0e6e12222cdc30f17fd12263cb84890b3615742af8809100a15640ef89d10c1e273443386b1137a210c41f82e10342022c044808d196e27145b7851f096a11c439f858d1362034c6654b6f92da02744968aa710ee2ff444582031b4e1bc41b7847100ce034c2c6448983be27444e688670d622dbc4de8797108620fc17087b1034225b404e808b011224b40468f4d0b3e21dc2438489196e1cd44e2824916b226c442c836d041202c41888334996f077c43386b10f2e210c2028c3781e22ce25b7c1df13a201945b7460f83be2744032860f16df203436886db10ce2652307c1df13a2165c046860f10ce1ac441f87b10e5a129c2b58b6e8c1f077c4e8860f0d6220fc3d88c37188315ac7404c378b2e0234253872c8c1f183c4ee80ad015617f44138779186e312c41f4c379872190c676460f8f42077c4e8879701e2183c2cb808b01120234382870703fa30dc4e28481094e32dc0698589188132de0458089011a3b6c6fd864d196d30de383870504361204480856d01ca163c76d8c388c1f02a4053860e8f2f336405680ab0f2e17f461c86150c3e27244ee8643107e1ec461b88268f2f33640ef89d10d6216842d28559100a157c243883f0f623e04124872d13621b443cb4f818f621cca66cc1df13a21cdc0ef89d110ce1ac42d285a10ab220142af8cd90f2f077c43386b110861e5c2c54ccb86da332a3cbc9bd139a25b404e892d00ca11c424286f108ca082410089b50f2e26e418c8812986f1de43fe46b1815a02a431b86430d622722307c369027e30dc4d641df8c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x12244334061982601944e6874500c13146081838119610186194859708da01944e6860f00c601842b3870b0b16164c11285c1184700740774c1380ca27343bc87a1182530863d88c850e2d304e5d689dc981b191c5ce439181d60e441a44bff87160d121cdc39b103d2fe65fc881297e70acc157825a975b2eb4307881301160224046831f062e26e45f8c6a713892eb6063882696c30c7c5b94b0b8e86207a57ac1eb044d2b5e14d876e918f09041af48678c1e327a063c5c31392022c044808d0c023e12032c0c713ba01944f0808b011202345f888c710ce2712480c3cf11ad231e06389dd00ca27845f880ab015220a41e78c1c8f2f0f8c3cb48678d4e219c41440c7818e2c4403289e113a231446068ad690cf26e41e78796891315cc2b8890088f31064009426f8d86076c37740c780ca3c1c4f040c188322f52053c73f04f10196046808b011211e44e2806513b2027449680c1135a0dbc05389b10412031c402880919ee1bc41988335056e13fc22980d704dd031e046808b011211e44e280a7136208242e189c912da027449680c713ba35bc5bd8f3d16b221ac244831110b23ddc4de4489925a027403289d9011a022c0448479138a170c4e480c1135a0dbc06389dd16f635bc05389b11e7a21ac5ac820912da0cd440580d51e95031e37280c710ce01944ec808d0116022423c89c50b8620ec053812b137226c410480c1135a0dbc1f48489066a034c41b8dff0af3164c2ca85670ba11226046808b011211e44e285c31076029c09589b907d202ac0548489088d031e046808b011211e44e285c31076029c09589b91362214c3bc80c713ba2c441f7c3e91071031e063808d0116022423c89c5014e26c44298209162e13fc35e80c1135a170c4e4896d013a24b46b78b7b16b2202c5fb805f06222ad4475844f1eee1c543de8b0b0a9606fc3248698818f0234045808908f2271405389b110a6082403289d9162e13fc06089ad06de1af449a85c3107604ac404845306620cd41e782b701ae03545ff80c70ef62772053c08d0116022423c89c50b8627244b6809d125a0fbc1ce830d1ad2231c05386bd101615642bc89dd1da2265634988728af30dfc38780ab01522d8458885c31392022c0448061011a18dc321863d138237ec2fa85f102c6042466c85ba814f274405580a70af1231e2e189c90156029c3238b9d13a215e639f8bdc87df0234045808908f227142e189c9013a24b44dc857913ba35bc5bd83ef010602145b684c30c12231a2f9c8cd08150fbe03289d9011a022c0448479138a170c4e480c1135a0dbc2bc89dd16f635bc12a896d013a24b42f9878500be21bc55b88eb11560dfc206831f07de34c41e789d11bba1a4c55381bf0c921a64421854b09673a9c25984b10de21c6410182388d271efc42082dd1f0d17ce41483cf07dd15e61f483ef815602a41bf8bf281830234045808908f2271403289d90b86272437280ab014e018c2bc85c1138226f43218ee107de17cc1b4836d1362030434981d90d8608ac611827113a208bc61240c180c6157c74f8e8317d603044e880f10492308c1b181ed04551a4e03289d9011a022c0448479138a17cc1b683690b8627242bc85c11382190c4de8ee1021e25b44968ab517fa21940268ea90d2627745b2896d015602a404e8405038630842204693811a022c0448479138a170c4e4809d125a2dec77945f38b862724046808b011211e44e285790b82270432189bd1dc20fbc08783810be50fbe2e189c90c8625b404e892d10120c441878b65107e2d7c2d0885905c20fba2f9c5c31392190c046808b011211e44e2883b0dca02ac05486930be626c4095820913720cc42068c828d2702340458089138a25b4031892d03fa08ac198833503b205d476f45f38156029c611827113a208bc7bd457980ca276405480a703be319c4e0447995ea27742e189c90c1e022c044808d08f218046fd8569193d11e657a89dd10560f3c1bb8af513ba170c4e4883b015602a4045808900c202342208405062e2d94421834708da18dc31e8ed901ca11e46fd81630be911e62e189c901160224046840510822d9442187b1138218dc31e8dfb0ade17d41e0860f104e339c3bc8692878707f437740c79622304a032c3c30dca018403280c7132a3e3c2ca858f0ad61212063c5bf1382031c2bc80ad01561cf43e28800818f0f0c372860f00ca274435e8b0708f2007c2b684850b26031c409447993a23e344e085c3139226f42488bad08f217ca5d6c5c3139202ac054838f175a11222f9c5cd1f1a022408689c10b8620ec0468683078602ac054808b00c201944e280ef0b261214230838316b611240b184890be6202c2ad8dfa9f1f384c59f80ee932b007c2b689949f1b0f0c03080651a0e16fc7948257167e12147c5c01f01dd336e2e189c90116022404686370c7a37ec66d85f49f130dec1a24cdb89ca336a7c3c6bd0e2d3e162b48dfa969f0c5c5a74f818ef61afc6088f0f8dde0f3c780c1fd06893b6e3008ce69be707a41134d779bf62704676c31f1a7d33862bb85751201336e044806119b6007414d816299b7022c031890102c20a7266cc4670951334e05680ab0ef21dec3fe8737139930be2ad864d17d51a1600e81628b8730bc2e189dd015a02ac05486b50c6e1a1432f89e1107e210c3d884050ffe) (q (ReplayFast.packedGroup 6 0x1847b1483380c220ca7a4c0611e9124f6030893c8023018400843ff80c20ffa6dbc0611b6d1e6603087988c63018431843fd80c20ff244ec061113934ae0308d2a8f5b01843d64d9980c236626cbc0611b2d364e0308d929af301846bc4d1f80c2347a00cc0610031005e03080168037018400d4cef80c233ba5cbc061172d348e0308d2299cb01846724abd80c22af25efc06117bd33c60308cf092fb01844be4bcd80c22f325b8c06116e12d260308b48964701845914b6b80c22daa55fc061157d2ba60308ae895c301845704ae380c22b8a027c061009d2b660308ad880e70184039479d80c21e727cdc2b71e4525461e583c5036225427ccc20b15d60adc1984f9780c202a400b801b0032011c3994f9580c2188430e80729ef70dec7bd4f93858a08aa7c8c3851c8d3e3e36a86d712e13a4e030801b1d25341603086730cea34127c6c84916fa0d9a7c2c0610442395438485131e7d3d4e0308f529ef701840088e889b57039c1c68daa9ed301843ce876e9e9713642f84e9580c2006c74a4b9380c20d8c3988b930e5d3ce60c08c289aff06e46bf4db59ae236d434c4f15891e151c25e4f09890a164a775c0610c4e18ac0394edf8c3a17e276ec7750eda0bb414e4ed780c2006400b801b120d3a0e3b68e830ee53b4644088889d071b8471cc2eb053900961cc80249c2b14d423384e69c170084270829e9c0b04241b34dcf842a373a6ffc01f0219378e3f1884e985306bc6144ddf8e6e1cba6eec6bf18221dec67387bb0dde30640bc82b310c22adc47c8aa70c92194c3064dc982b20f2a6dcc7b3144536ce0ea86b69b3b178c2ee819f1e7135ee183844a9aef01843fd87f9060e15546728b231071041e083808e99c314b46bd4cdb839a1aca66cc12b1429335e03086a503a62f7c3ff4cd3848a2f5265ec0bd029532a6128872e994f2fdc4568284994b195c42181a10b4d326624887b316cd3216421883f0bba0b842918be499070e0c1af4c638a1213a262cca33041227fa621c5fb0be206040b14c298192058a47ac061002e23d2610c24506bd303e2148c0e982719dc3ee8846981f1f7c4244c098fa62eb603080190036005c4bc4b93836a2b625bec2f101512c4608585b4815301840544ad58ef61f1c52c49e180c219e46ef8019002e2776022804306cd002e194800a80a30ca402849c9865227224ecc74b1b711e6e3bf879a93ab0c8c6ce49d180c205f4039400b9076002a4e6c3dd1dad014612a8050880300fc20049c9907604aa4e0c03d1c7126f60508ca4937315ac6f149b592ae3812476c7a311d926c62b38db2935b14fc6e4496d8d8a30a24b2c7d11e29246e01f891a849b1b7412649498dc23da24a0c7d712910d3e1bf834e925b16f47844797863e3852358c6d51c15184629a8cd88c1f1bec35845c383d62592244c6d915a911b60308019002e006c48b42a1819225020efc061002e006c00c8bd0815b283c1248a86815701845be40a98032184204ecedd066902361f4883481170ddc044c41906bd018603089bc80cb0df41a34063864a204a030cc1300c2019465e89cc80c302a44da8065139a01842408c09091227745d687790b862724044860f12da02b4055809d0116018c49687ff10061e5c66b87b1190a1f1c380874513720a844e889d513621e043c18ef70e2a30847758bf7091608bc55a81fb1885022660980a9136a2bbc4f089d90b862724030808b011202344ee89ad13aa33cc0ef846d184e20fc4e086370c7a37ec2b785f088db2eb43d887b319a627420efc46d0b06077a4d6c5c31392278403289cd172627444d68ddd08d926b603289cd172627442e189c9175a02a44da806112da02740458089125a02344d6883f194e1ec43df89c1162237ec300882b0d2a0adc5fccf611d812c46307856f154a32a24d6c5c31392022c044808d0c6e190c31e89c11bf615bc60749018c7a180434840a981522774244cb11182620c2054c5c3139201944e6896d015a02ac054809d011624b45d68779091231643ff880319ae1ec464287c70e8a27444ea89b10f061e0477587151ade122c2488bf7156a270420c8c51088e24044d644898b8627841948bf9025626e4631832913c2170c09589b9175a1de40308065139a183c05680ab0ffa1cdc4e88dff138211b464187b313aa1dbc14d848919bd320e5d687790b862724307808b0112023441f8cbb0c6e37ec2b785f119e6336c3b74c638b862724307808b011202343d88c27197635da5fcc5c3139227845d6877900c201944e6860f015a02ac0458089011a1d143fe87b1184e20fc65d89c108da18dc6fd856f0be217d42308bf880c3018403289cd0c1e304c382406180ca2734030874313b1018603289cd0e6e0182063c31f08460d7a030cc1300ca27343a2806113822744248860f011602240468c831bfe278467089c50e1607f46318989018e277464c8830818f183c57689b91c2a204c1e780c71055338603089c113a2170c4e48065139a304c307808b01120234385821b19c237ec31c8e8299c3183c6708c9e9d07183c5f58559193d37fe2e189c900ca27346eec643194d320e4d889c100ca2734307808b06d20db44da83170e16086c12985c313920d7c1b1841901e22784433c6430b49018603088671369319e18b810306f60d8a433c065139a183c609870b0436) (ReplayFast.packedGroup 6 0x3f9e1c083649fcb1f544244fe3848a0d9a7f0c4290856006a7efc591031603ba7eec24506c904b62c9812d0b153f6e1c2842b1fb303fc1b24f9f8946011a4a6c94d06ce38147cf8fab1fa2010a4a6c42b12993f5e5be8730953f1b4454f4fd58dba1cd43e787d100313f4e085841706cd3ede2528417082a3eda7e8c4a30e693f3e1bf8dd89f9b09241bf873f172630e27e5c2e70ffd3f260c181d69f8f005c00d896e9f8b04242b985ba9f87105c055831706ee105447a83629f6f00647db4fc18fb61f6447a4fbf8f9e1f4447a4fbd914221aa7ddc7cd10993ee618b83791a613ede25184a5002e011a7dac01b002e00640114fb3862e0de46ec471f9f2e077c38f880d0b753ec61288d990b753ebe1fb81d68a3712ec28d84be9f5b01cc241858a9f571b7436d80429f530dc402581229f4f0dc4025825e9f4b14bc2534fa38b963bac2c74fa184360d227cfc7e10fc623d27cec423109d3d6618e831b12dd3d0e3b9876d03f20a72798c7bb1e853c961c08b5a9d331cfc74c4ed39a2621243e988f49c77039c1a34dd984920d8a6e8c3f707ea01ca6acc5691a972f842f8815909ba01ca4cac5750aee245a4a8c5bf18ad16061bc83171e7d00ce019824100890ffe5e683ff15dd15f6109834487ff1e9c1ff454f8e5e38ec39843f389060aa610d870a8023159c1f98a5f169229741548a2d102a15b42b580230ad22944408880d12a207c40f480110482280c0288a1906ee0d146ed83cf07ea26546cb8a548023159c2b6856b004615a452882a9145a2d2452e83f314be25440f488111676210c6d08a530c6e28641bb8345069200442be85810a9d25462b383f314be2d2452e856914a20aa451688150ada15ac011881112a2101420a84171676210c00c8a530c6e154c6d08a1906ee00cc56ac5cb1b65254652f835f17aa0ddc5018a1907aa0c3463980510bad24be3038ab887e7159c5a48a5d0ad229441548a2d0ada15ac011880d07e6294c3008b1b1a9e31cc1e78a1908321de442588490a7e1f5456a801914aa06b410d84470fda1c1a1f9c3f30faa1f4c00c841d1da515ee14b801887e7211c42481b90cd20ece20d80188553159c2b48a51137e261c4a3880d055229544978a5f12a20f3c1f98405076621045b688431ab21ec43298a5d105220ac3bc85010c0e1dbc52c87830f762ae21f9c567055229544978a5f12a20f3c2b6856b004626fc4a38811101a15ec0b383f302fe29741e6882910560a6c0f587790a0229643838e590f061d1452b8ab714061ecc60f896d1f0620fc11a891a8af7159c1548a55125e25441e7856914a215b42b580231022352c1e68d5902ca376452e81af034e20ac2fe860114a615ec0f483668af72e5c406870b0af61aca6a5c80d1ba125462b38a5f0ada15ac0118569102220344a88d4b078a37460f5828f1b2d352e20288410f62352c1e581b102c925462b38a5f0ada15ac0118811101a01b44a884051082210c3d886371db23bac6a583cb036205ec58a8d9b883e00626a5c29b03e229647c18dd092a3159c2b48a510ada15ac0118811101a0f141e38d53052a0a6c0f5818102a205ec52c801912a229746a58a53162a14fc6cd49518f4225426cdc6370a7620fc39a87b314ad352e40885590c023cc2497c567055229542b6856b004615a452888110ab224bc6a58f2500e6108c1e283c7052a050c0c08151011a006452e87d3109e18dc3348d9b0bbd37466ef8a569a97108c1e7856705522954497856d0ad6008c2b48a51102220346a583f3031a05fc0c28a5d079a20a441581eb0ef21804385870714a615ec42487eb0d71352e0118b9700e6374410c82bd14b239640fd83cd14ae08bc6ec86c51a961c5a497c5670ada15ac01185691022203403780711b2e07a40f5842306ce24bc1e64f2580da0a3c1e283cb084e05926e8c29b0ede25243ee84e699df0f9c1f2807292a3203438584830afe20dc1f8c3f307e201ca154c56719de297c2b48a511ba226fc4c389470ada20444068d5914ba26541e7895107960f140d8840502ca3c944208b6d108601bc0b387b10c6e3b643298f5914b21afc3bd8ce70f7618142ea88730ebe0aa45fb4f598ace15b42b580230ad22b7c58a84e6932b26fc4c38947182220a44158a590ef21e1c3c286070ede2fdc3d887c5108220fc52b81a50ca226526acc56714be15a4528856d0ad6008c408880d1066294c6f38b3b107e10143d883c5079a35e41f98a5902ca1ecc0d78d2f14ad33be2b38d5914ba02345e683f119dd35666e885670ada15ac011856910223d643e987d515aa006441484271ab13d665288811101a3d6452c876f0f262b7c2738537108d3d66608877b079e353c1e583c514a606c42128f59003137462b3856d0ad6008c2b48a5104fa0a5414d8a590d7e374452f8f9d14ba1dec6a7875b14a61ec44248847084e19a400c4f9d8ace15b42b58023051e3e7a6e8c5670ada15ac011828f1f3a374452e8f9f99de02326e8c80d0f62159c2b6856b004607c414d8a590f66295c39a872f094e025c51f873f14061ee42b481eb137e261c4a38811187e30446ee8209079e210c50c840516d237441a54f9d9076159c2b6856b00460a6c52c86bf04fa1d6c41f877b1db220cc52e4be590822db45f24f0d8f921f2c00b406180c23c32793c0611e4d3cfe0308f3e9ec7))) (q (ReplayFast.packedGroup 6 0x1dd263ac46518e942663a28484a12329643218a72a0d719b447a4de58dee204a1abc40d06ad363e1928228934319bc81b43bf863242421dac1b511e90d5e1da8de50dee0efc825835700420ef44d681b900350d5e2b483b50b0610641df8de50dee412c30a8f9506ae06e44d08d8f0a7e41ac341435788320efc6f286f70e020ed42c485831f2a412c64f90a12132363c1bf830310260c8c1ab804104e14286202812b146228f45b28841145a1ec420b887920d1414e0958ed6a08f28e46398a24877b15d400f84e50779211630d8072877f411c1da8f950c2a0efc339905f10890efe1da83bf003e15d4829508f86f22ed21dfc3bf208f0ed46f287010e8a1cdc20286151f96144481a4fcb825628dc51a8f8314790efe1da8de50ad21bdc21483be886b10d435b4d9186f62ed21dfc3bf1b22204a6f2c3b51f96423c0dc85e91bca411c552853f003521164228d189b1f0a4400c86e11b1d416618b9058a1333b140da81b1011e0c8c06850738a2242627e5d08f0c6e3f2c1da861f20e5427e6fb85b71f7e2dbc39a50998ad23b9c84c8484a13b092439a509b825628dc5198a3b20de30fa84cc01f07793f2e1da861f0c2a11c4847867320be19cc42281b91f96425e5d690958036006400b892512161dec5e150938d761cd467d508f8ad20ed4823801f20a711841de5047876a3a0e28884849b3721540b14d9186420c8c04943bf877e33cc00b83bd877a17ea1dfc097036233cc2fd43bd830206c40b143b5880a366c1da8d911d061bdc825848120a60ef41df90470126423a1dec569077e21143b783bd10250efe2b48be1077e2dca848cf5306953a0e8498d9120ba42441da8d9b20a610147738e830a7e006c84750939b2241741da88451dce3a0a848c41f1b2142363d888409d071db43b9880d078217e26c8ce830902366c82983b50dee412c38084831b2226b4202908d211f005c845508da0a60ed474186f72096366c3808481090636444d688450cbe1dbc82f829d05721ffa0cdc19b157136462b4904b080a2f842f88d910286058c271890702fe20dc4bc9035175627126c8c5771b22005a772c1b1011e15dc2fa4e83882a0ed4829905d1dca007c00b853f1d053b966cd83b520a615a477385f902c601bc0368b6f1db93a0e772848500e23a0a6f2c2f31bca3a0a845cb9b12dd0ed620683b4a113210c4b75071958e41c42f85047802e14dc2964c75863e3232296c57718e90ed620c83b50e8a120c8238701080a10542968637206a210c51e8fc70cba04aa81ac317206914b66cd83b5090615a42f88ffd19e614e4296907102ae421e68c8072a10b1ecc5bb5079949e284c5458a5f20f227ea83fd07f108236e48418f8321022a22841ca49141a2a1452c907913e942067c18a35061a0f5478d86a6a0ff28f45488a97149e28a45458a5f061a0f5441486c509221c543a883a8a0fb14fc298842f0ffd41ee6e8834a9d8f3b1c048503fa07e327a83cc491199141de0138932a0eb1bdc64f5047812e33cc823504d825628f2818c63720610ed62b4904d1b363ff40b090710be20ed441b84230c6e41ce202903188e240c2838ccf308c2024a826c831209941be62c8a14a0db16f48344db99b72288282cc37713394136826840508e2416482e506b8cda006c00b8d08a0d316d462b88f50212127c02350678d421ffa832d0491ff9418e22f84a6a0c32a3c3d98a88a09b3ff40d8905d0ce610a400d80172099417e2868556a0bb15a477385f09a5b34246964bbf862e2efa82dc5750aee024a82cc6372061415e4c28836a0930314822503f8aea15dc0484d9ba09240fc8298d9aa0ab085c165504f8ffe14342425049a07e414c00c82eb0156413c36b87012091414e0dc81b117c141462e48682a09f413c370904aa09f0254010801d1ffa41360b1806f0909412e17982eb0edd412619081faa04f409c54a5047837206c42fb43b388560eca814c9c9147627fc5199029146d41160be8162a07f40fc2b48acea08714e43ff5041825628ea81fc097081a008400e848500de058c6e6503d94be2a2c6128a4e97570c345d5503b8642204a81cc6c50e2d40de2b785b2a06b3744819c377068940c64219024a05f29f452a8a7b148a40b6248896ca0570e3474450298ef633da813ca8d1f062a1a812cdbb152d3a6e74d8a8ca04729f43d98a7aa01b19cc8065021952e29743218a76a027404c52a501f94e2190c52b501d8e3629242488a5899f733ec53e86c514f5406e52d864314e9406618182caa02f1b744095015848207ea809c64314dd404635f86f0a01f1b74031500d8ad217c227cc4f91c65402e03984dd1a3d37267a98dc8a01306d40d783cca00f01bc0388402915315d44544c4f901a1b442db85b50a76313a802c1bf0d2a400e0d18124a00308d43db87169f8f00647e342fd85fa3ffe20a8448814f0c240534625957e0fec3128619125210340af8443088e0e040eb4ffd8ad2373467985f89aaf355c2c94ffb8f921f2c47a4e3b80e6374471d4ff98fae213a7fbc80f06913fd60088ff38b823dfa73fc0eb1cfd3fc6368873b0e5d38660a28e1895370c8c1908a9a9fdf06cc18f83cd1afe0af414f4fed809611da4a6c6790cee3fb4128894d101e0c847cf8734929b09441b3894d0b6209327f6c323002e09447024feb8642023a7f4c88f0295) (q (ReplayFast.packedGroup 6 0x39439080d3123a26642838edf1a7a1d241f18b7e93330c647a98073078a0a3c1499101121524762b483190dee1c0424187451b2e3d8c7a982a506d20f14147829312e2248401b88cf11f625e44ba9071123a245c48489250c6e1b140258fa91de63c548008999024d1c862b4858f01ca3dfc066831906ae44148838ee7051a3c4439051078ad2163c88280e51efe3b9c3a4804f21563af432e910701220de487c51078632084c00c8295047e0bfc1e2834104e1441607280ed0ad20c642418f5300e60f14149828f124a41c431b865f12de20fc3d98737122d440e54b8a8914ba2a3c8168a4ca20324944ec8978a1d31a4c55c507f8cc217da68ecb5706fa347485a48558f8e402a066c0cd0e7a2152788cd1d0219215687480cd0ad23c4483f90a51dce01bc038851121fe16fc2f885f91d7a36f4341801d10aa02643e4829d0ee543fe2b490bd0b1d43f6128835ea1d303342e48c311e2218542b48ee7217942b686d8f6a99e715a485e8ffd19e6025c824507f819a0d5c7888569214a212c773806f1dbe212433a86730faa3c6283cc31706fa2ed440981ef13393c463a180cc9b3720442fc8ebd19a10336066861f1b361cdc78880cd0b0614446cd87010dee11c43a285fd1f2a185483c856910260c841918d08a0f30a9444d90350256413449f897f145628ec5188a35145a20ac6138b650c861efc83ace731d813f2e5218a5314e231c45394f1186ae03342c18f111f963e5431085fd20f21ec43e39075190e2a2452e8a4d18e22a3a83ac307088e41d422150799a322134298905ea0eb0e04832cdd317813f2e4d08d410a7a12a2788c61501993c3607f88f495372a6c40940cd96d6033247fc9c10e310a362b7865b0be103360668d9b0e6e1d14786828d11fe4194788812b1f9625fc4db8a3713fe28c451a8a3d0f661b1441f81a50c8e400402c4f119b3623fc2b7907491ff03346cd87370e8a0a34380848311fe40d40958a37145628c451a8a3d145a124432187b31df123fe23887010e6e1d142b48483206a3c4481384710e6e1d142b485d30e02120c81a8f110d0e226c83c88ff20fe210c2e581d50c6e1aca47fd0ad11971ecc362896d183e20fc01f82dd0a4a069443688ff119619642058b771402014450b50799136256c51b8a8f14b22a145068a49144638441b684910d4e31cc25a84fb21d13c4651e8a95152e284c51483d5061a0db41998f1120f143ee2e58f7ea04f28e4507902700a2289287cc0a911ea0d9287bc53b095141968328e8ea1eb28d43538a20a1e741dc87450f1946e307c51a40c98192010a786c28d012e33cc78650bf9cbe27ca80dca9115161b1481e4b318ade2cc2786c5691d7934760db8d1c9d8f406c54a4d1d835e17da146cd9b0dee15a47b38483019a1d1438083571a3a0a3481a812b1e1a3b5c8618ec6851b15a47b390351e1a1dbc861828d17c242fc68c82bd060e1a9422350bf853a42fc18090670b1d3c363d887cb1e1a3b5c7e38e95138a0144420428da1c6365c1468f189a3b366c37b85691a3943be3308be12176069c3f586b4a1db03a47d14f6789c63d9a7b2c4e31ec943ae518864314592ffe18b8bfea1d338d471950e796fa0d92066c831019943962fa85f90ce633ca869c19d02992c4e40883670152439402240cd96260332741c3af07560b641434d1d9fd6204a589c67506ae212a066c3570ad2033432f85f10cbe3254741499186fe3472066c0cd0f8e0d5c424487582fe21d2066cd9b0ad23ff4824858f0dee0d5c86986370cde174408787450e6e204c66880cd02ce0c2c64f83211626264448f8979122e241c01188fb12e224244928d2907aa0db435383330f061e040588e0ea1a715a486950e59022092c1b3495983122562871c06d02ae024414e50e19c06271a86fc443088e0e5c69e4e8399e63a0c339884ca1bb077c1268bd0a1b7030c02150d987160d2286bc76d05da1dd286ac24505e905760ae808e9fd70c8c7f550d3909e3a0c2f850d1843a0d12867c6a714393a0e29c8cf29b3715a47418d9aa19b03b40728dd100e6415404750c7825628cc8378b171469366e6cd8357218e426403780710a0e42ac2fc8dbd019200745f68edca1970f541d750c986d20d92863cc651b3543162db80c31a11430e370857b0edd430637082910ee942ee0a9815d217601ca85fc073053a038c04850bd8be242cc2fc4c659dce1d243e28c64a17721e404750b98f8e2fea85bca5d15122fac5264d9b8ad2366a85ac36106be010c12588f49b372dac6cd50b3836641226cfc7210e920de4847826706c91c86409872106cd366e8558d9b0c2a0d5c242806f1b3d42c63e890a69b3f197467986611b3e1d242fc8c29069e3c626cfc5f91852334478c825106cd366e8558d9b06ae367a7f1c3772135367e31b84711dce1214812806f09da3b7c6de8c29036603346cf873f215e19b47f18f189b3f1d241b387211b3e426a857ccfb1136210c41f90230de21bb401582b520c227644cd8a3714b22a145398ce319aa38a2856ca0b146a014451050ab9dce121428885f09b3715a46cd50a98412289a853c3010ffd425e3398675212d3c6600b81629b370d5c5a58ee7090a01bc2888edf1e32366a808c2092021150632e8540a0d715a44a8906b0b6d363e18c8d8ea14b1d0c24250a3884a19cc00d50a18526) (ReplayFast.packedGroup 6 0x7e41ab884b0bce07e40bd85110e86429400f8b6f1dce18547ca86210ad217ec15e8cdf02c6025c04a905f0fca346215ec5e70e863b9c2b481f90bf605ec2888b6f214a3e541ab8aa51566435c3e487ed057a006c0d384468bcf0d5c2f381f910951a5e36287188bcf05ec2c181f90a22179c34b8df7206d1a5e2f386f7090233b406645e9808e010c2dc45e782f6187c23286151f2a15a40fc85fd06ae11c42f384610bf61d242f490252206209c817877b14e629643218c4716c917a61838ab3057a437a2f3c46502f63e54288835708e20334390909919de179c18f83c7078a05841478d4c8bcf33bc1498d4704520d6a232c5690902367c066435b860e33bc165435399de0f220fcc1f902f6179c28883570e8642945b785830b1240341ad89b910260d4c40e435b82f607e43a185110c2a187c2c4874716de1cf42f3847106b6337c83c812b1b7a41021adc17b03f21d0c28886151f2a2dbc8528357154a2acc7b287ed057a1a5c34142fb888e2ca42214197832e3b020fccd2d02f618547ca86210b0607e4240846508be179c28883570bd22684338903105f6327c23885b70206204c1a9835b009e374c84f90c704e20b1478845e98bd205ec30f8d2d03f2120430a86210a220d5c2388c750ce6425c82f909498eb120463a873f213637447b38dd320a30c5c8154d2d86ae05ec2f58f95063e398a623d0252206311c41545e983f205ec2f4846521ae3d9400d8ab31f2a0ae415e81ad06ae111a0fcc17b06ae03340fc861f0bd6160c2f38f950c2a4144731832708e2367c6965051864a0a3c1e64d2d8122425c69641f982f60d5c066831f0bd60f341498f9482f707e42ba846102f617c2827c5c90d6540c633686710035405e2df906aa02340445e18a22a0232f0c6f68a0c92130f141718442902f0a2c039417b83f21184484817b0aea007c1ab8816a01b19cc33a88490faa006a6deca3713b228ca40bd0ff102e17e443a8dbc82f707e4230857502f617c27f1c4470fee1ad20bdc1f908c215d400f890902f617e475e905698eb11c48128637206242bc8818c4710561404414417b82f6197c339905f03f215d42308ebd212a006a4c2c2ff21a905ee1ab81f9121215d42308ebd08ca0ee42fc801f130a36f40bd848118ea3d9e2228f670e7e3f8a63ac65d18e93d9e3a48f1186120dfc2204c758036314e1808446988b2c3c11c4ad38f82244c77949dda04620fa4ccc209141d242663a81f88bdf14c429f87fe877315d475e8f6721ae006a0fcc569019a07e46cf90aa83f303342b485ef1cb63af44cc890903f219cc689801883f317bc1ab80cd0e4215a44cc81f91212396c2fc83b902b23af4296874313ba14fc827843919be07d41af49dd9c2603bc2c78d0720a107e62f789990ad203341ab8909064a0f140fc8cde92131cf43a186e319bd17be4cc85690bde17c428390a48bdf0d5c06685ef13321d0c0668ee70a5a242c3a389090e7a245c238872118a6247a4cccf1106ae03344cc8ad30bde15a44ee45ef929217bc48e49dd988a203c3b5852d13b91dae40785ef0ed531166228507188a17bc18f83cd05260f9c0394f1195a618dc4cc8569019a0d5c6a38f11213201bc03885070a5a3af402280430122024c42a900b901e0d9a42ac855201631347e34d47864a351a788cf110e9226642b48b61019931162fc83bb0ee92476192891c95a715a42f8850721322b4c4cc80cd0ad2352c149835707ca0f145d28d8f18892b4e06689990ad2352c14986f70ede1c045698c458fda0b2a569c999019a15a45698b72933326646224c4799f6226c817883f0dda1bc44ec82e10f0e2094015899b14b2292483a8a72988b429c84c850d188e403480886371e2211c41848c4515062a444ec8a96a023033480883250ad20d5c80b828f07ca0f12854c24106be09b40fd500da022311c2b480cd06ae43940af90a71dce403400c87d5052a08fc17f82f4a14f311c7888748a12b1f5485350119e2215a406690710c6e396c2968917124a40440668569188e41c472d852d012211c44189096988f15a406686f700c6311a80bc5f10bea141c0ac8072988f1c0437b8f110ad2033439090710c6e396c29685f9123e245c49281590e8a24244908c47202332744b74c478d8a23ec46780370c6e0234337865f00d225e401189750922202c6cb8cd50abe157415287191936311c435500f808601148644c658e7e3192788c5691e2203347b1c6d919bd3c462b48f11019a3b9c390873f0a5a403c2388d4c9e2b14ec29f87349e2303342b48d9f8dee337a6a6c91f1216242480889249a3b42a4508499987de033248ec29b07991c86066835706321c8428885891f2a3d4c6a683be8e4315a406683190e4224744cc8587102e12141a4881300e207bc3a38226933315a42c780e5019a1c8448e831906ae3b9c85589990cda34724ccc721019a15a448e8f7f06ae163c77380e51e222d5a48ec3191bc91c86066856906320d5c23887210b0e2474773852d13323c540218d9e9e2b15a418c901697330c641f1902a93331d244cc8cfb173207f410986f112152e66847874893330c644a4890b122e1af437881fd21b124763808483077d1c860668b990ad211c42c780e50e4231747738ebd0e7e319466f86dd012225e404990948e4303342b4847106ae2e647bf858f01da)))) (q (q (ReplayFast.packedGroup 6 0x4241bb8f6a8cb3174c3d986c512da307c7c19001107e00fc2438525081218dc5d18b5d105620a428087830cb231c42cc8495128626ec57d83151381196620489bf128e218c71489030c1619625aec525007e1b143d9839f07422bec3b08b5d0b32116426689bf11be070a806ca2b146a28dc3d9896d18e220fc2438a2d0c6e2e8e2b78ba3193d3f9e37f82bc9197008c3a285d31196277c4b38a95147a413454b8a1314521a1c7f1c36d18e61a9c7088e351f97140471948cb8ba6232c4ed8a89151e3f2c82048cba04e174c46589b3142a288c7f18a209197174c806812b18e61a9c34385011fce40dc4d788cb141940de18680511c220db47c18b091c6a274c719500d927e26dc5158a3513fe28dc87887b3210225b441f8c71090e14942458637034a28b44e0856f062216ec57d80f1020602d47d489e69fcf282c542805121013f8e0958fcb8d0e232a3b3c3cb0ece14b42fc88110aea0f2c1e3829b080a422215fc3e5057e0f12011c0230f462e5c0ac8f8f99de2e3e18f8b8e9ecf3e545f04f658f62249463889209e3b19cc5664eed949a124452e4e938fa61ffa739c7d3109936d62a887fe80472dac0114d459086407c7c190908ecb0c9c3b248559f2a164a3cfc5f50be2056426c807286af17f426085f0867f05844b88ac6804703343a28023067e1b4c594806b1f8e36d43698b2900d63f1c0af8421123a1c2c4c4835704490cfe3cf80230da601ac3a280cd1a8a0c6438582230436094c42a81b9036e35fc19f836490ab18dc369806b1652006c00b908b080a21540ac83ed16d136f61c68e3a9a8b1b4c5a98d450edd36d618c870b043636d26cfc0171d251e7e0118d9f0f3d36d65b985750aee023a6cfc3190ad22dca3cfc0230da601ac5948745019a1b4c3cf870a9807300c420479f93121dbc3d88841080a26246cf815f0f3d367e4c48019044a0b14637406b8f9601aa422c6171089353630885ba99db006c47a8f1c9653138c3e4876c877f3ad41e64023877e293c3a28a1315222a2c4b389df004618dc5948a5f20361244694822f01e23be47708beb0f6a157c4e080f513f631d62068fe6965319b43388fc7063e33b420f86d50dae25bc0b08d491c09065e2fe8f9510561a541528196877f008c3a280cd077e2ca463a4d2d881e314a594c6370ad211944e7899712ae2a245238b2914e204b46234c75877e008c3a280cd0c6e15a48818465139e265c4ab8a47150a288441f884305c210145948a7110d204b40c8858b0b261a0c2e881350a6214dc099851717f333bc2224b298c6e20fc3d885690c2a1974330858b08da0c048334465907e210c5ce87b313a6256c5248a59141a3b842488d291a5a2faa22ac3db1dd90efe0668745004618dc32d866d0ce20efc2b78c74877f0efc5438a8d183e08bc18f8ced1f1e381420f8016877f15bc1df89cf132e255c5448a0b148e2a145108a7108da0b3441f8869108604b40d0858b0b2617040698fa913e50efe372856f107e210c5ce90e105c236e43d9899b12b62a3c5248a0d14e6335464d812d0b16164c2e080d313ea3ea40258bcb034236d4553868f156e07e61ed882a825b210c41f82e10bfa3e544158695054a2fe2011c0cd08aa008c54b8465203608bc18f856903f2162c2c985d1026a04b41b141f9863e15a42fe882b079e10341e3881306ce05840fc402388aa15a43a280cd08ca2ca41df8c471f2a088c38586d50dae245c49287b30045311e2c5859301d61742011cf9504461c2c36a86d71242008c4ba86431df52ca65948a87151a296c6748a749653440c2b48b29139e265c4ab8a0b150a288480f8a5714e20db4421883f080a1eec43481a11ce616842fe88090b16164c6ab85d1026a0f3c0998444965315a462385f109822ca44e9895b149229645068a7316ca190c2488ce31a522fac7708d2d834220142af88fe96531b143d987590f062ca2623c5fd1f2a209c1528b2913a6266c4ad8a4914b229cc5b28643188e39cc6718ef30f7e21ca594c7b312da307c7c187811f96311c41f82dd137e251c50c8d6f15cd0efe18c8569003a058456380e51652187411183be88cb15a467686d50dae11945d1cfc5174525c67318f94916b21cc45a82f88f3f2f841e482c51f2911562b48745019a1a1c30a8b2b158e17c42c5859302be13042e585bd01a6043475a897108aa277c4d38a8b1522284c5278a5f13f61b142488371009612f425d87152002048c28f84f701ea1e7c2a649719f1e1c2c111821b13a213644b844558e8a1b94069868708aa282c52389f306e2012c09381bd07c610347f1445581a634b44e9899b12b6292452c8a0d210627d4671849100963bbc25e84f71ede239447388d308f60dc409181a310e611543df87149a5b0c6436287b3183e3e0c3b0822f080a09f41b28341078931d61bb8c9f0df22e820f3c1ff061e08cc0f34c6589be006a623cc271f952e8e0fc85ba965317ec2848f5313432da41e582eb053d232e4658f82903b2d7c4da44358aa610d2232c6111746011a1abc2c5079107e636a86d70085033615e873d03f20d5c42580cc82f715d400d815f0bf503360bd861f057a07e40bd835708ca20740668c650a2215d423085fb0302007c0b181a70c2a1cfc84d8dd11ecd20762b4817b0a2211945b78cde8e431aac22345e7a0721c6c2488a48857b) (q (ReplayFast.packedGroup 6 0x43a26a5c5690c6e01ac30a8b2b158e352c0ac86150ad22afc1828293019a3cec1f2835b04da112c0ea80ef1e1101ae36f84e5165201ac0bd4dc98632372403950998dc2084419290149ea71b8403580189e77155479d4abf87d60c14149821d05951d9e18c8f530ecd189655f83070c492d560af8e631ecd0cfe0b08327067e2d541e686710532005a6bcc6e1064a35e261dc05f156e23ac61d44978f7a125c38a4c3b954e152c61d5097954e3bdc55b509180161d226accf951ab1422e677840d206d42266b78ab8a1070294050869b138d40de18f9036a08b2f8445489031e6642ec8225075802e3a52835cef71c51419e51883d91c51417e5ef9086a0af1f2c180840f19ae111a81fcf53063240de1e383c502b23f8a72ece5d10820b4c16e825aa04f1e4c0668f3aa03703c4090500d846a1efc7c350038a021bb27f1c29300e53cee3c984dd1dc7185c28b4eab8f0a3cec4984e3b807e00f438c4d7193660db47854c618c1231826a1c05f156e23ac553854b1ec21a62634c47118d20af257ac2bb15e934de43088c3107e210c3dc8e2907bd34d62908f2a999b3e044088356974730fc4ec8ce7182225b43498f83056613f40bc8ae696eb0c5c7c04b5d862e0ddc7c04b5391b211da54cc8eb15312b2e1048c3e86af339c1ab8ada953b16f42c5499586ee15543fb85531ba23f0c22149459f860d82487ca350f6628da481c0e51e65002e5b5800a91cb1e8430c883091a703ec02148cb8d8e1c5242dc5691539179e0c085fa83371a9c57687791595008e7b38f951dc5002e0118fe703361b4c3c7800b0bce1c2c111821b1dba13740d1807290ab012c4fd45e7952e28f43a2878f0da63f9c514830d07aa1c2c54a8a1314520db46a1400b9fce002c0cd878f0da61c2c01185e68df31b4c64f45e78da6088c3c7821b0bce21043d8876f207e170a2f3c6d30f1e3b742728b29080a11942bb8c9e88cb023c048837721f1068e2b480ed10a9002e011819b0f1e1d1400581a315250e7e43188eb073d068e5128a39061a0f5450786d300a20ea4420827d1999002e011819b0f1e1b4c59487451fce002a0ccc1a30331002e2e9800b0bce04ac3438465139e255c5448a0b1fc62882232c6d30ba611944bb89af142228044fe8a0307aa31cc1868ce30df21ec43b7827d0f160ebc41e81c302da34a44488eae8df312444208b770e36101c20486c910b5119636984650df11e2e1ea830d07511be64208405081201444d9893b142e28642488b7719c634dc38d86c701e208bc4e0836501e60e044f245e78da625fc4db8a2b146a27fc516846519c6124469b8841107e1c6c0d189448017174c2cb85e71346276c5448a3b14222934513904100160db43438b7513f2012c420884316da1efc43e8f612005179e2e985e7139e282c5108a3506da04ac3438b7518e61a9c706850121e5179e2b785970da6174c37c812b0d0e196c5ba878b0bce1ec43b684e50c223f142dd810b2186010a3c5c9fd13c60f54186836f0666034c74745e7908201442f38a168ea30db41b889e48bcf101c2048051136625ec4f2804b0bce20fa37cc6d308ca28544ff836d145626dc4bf856f107e210431b84050df228c43a889e7020616ec30890d718a11d4632381a506da012c23d80588df306944db897f0b2e174c3438b7513ce012c23d85e790fa147424784bc88f708d475544658f622d4c3b743ad86e2012c07a85a503330664092439f897612f427b854c8337232c011874508ca277c4b389a715162a5451e8a971522284c527847b2036297c11a8c710f6a0e7c2f3882b105214043c1875107520eb4404816d033632aa2f3ca5f062e0f3c1eb83d906ee0d141a381fd0446034c2f386f91d1227ea37cc0f51f51179e4d3896713be2a9c0438ab7117613b417c8e3b1bae27ea1cfca5f046a08bc51e89a712ce277c202839f105620a428087830bce03c40d08365154e0da41bd8ab713f605dc0b98bc88bcf12442d1890f1a52157c0d289c0873f10141178a5f062e259c4ef83cf073e2bec1bb855d0abe0d941a38e891382030c0c8810c88f71d1423d446591961d1423283770bce440a32cc5690c2a43ea232c8cb00461d142328a87151a292c3d9847b18e2296a23dc3770bcd11963a284651416283450087b312da20fc63884870c6e2e8c5014465a01a0c5c3a286e508ca291c54283770bce295c37c87b90f76196441588290a021e0c3a8847b10860eb432b816d136911ee2fe87b912ae265c4e78409107a070c7148f311dc2234c30588e508f629c47b7856921f642fa32cca57079e0f5c1ec8345068e088c10d89950cb2210c31b8657203e26d442284ed13a217d232cc3d907ae255c4cb89cf080a102441e8e291936196453846f994ae255c4cb89cf0dca210441f8c27080a101c204901f0caa218c46c88eb0cb220ac41485fd0a023dbc6b8804b0ad243ec4f94659879e0f5c1ec8345088a26d411181d309da01ca2f3c3170ade327c36a86d70df242b47fb4465a01a1b942e9865913a6266c4818a5919c61194321865716ba20ac41485010bce1efc43188fd12221e2c02d860c8bcf29241bb85e696bb29244ad899b13a60c5c1e783d707b20ddc1a281fd0446179c3df8087154e22ec55b82f909da375c71d89f48bcf21042f38d37080a34d2481c3170ade327c36a86d7124a) (ReplayFast.packedGroup 6 0x101441f87b10e961af458e8e3b173a31a44a484b3144e28ec53b830d06fe26c44fc836f15ba3e6471484750a923d6c37644b3973a1af471d8b1d21c220fc42182e1080a09547558abf0f5e28545bd8ef31e7622947b0869906fe26c44f3836f09652afe5188ddd143925262cb85691fea3ccc07690bd17be13748228dd11ba62dfa43cd0e1107e210c1708f950f2a033443c8197932e255c544819714e121e67ca8795107e1ec443c862110860b8420285690d7a2c7471d8b9d18da1d9c4bc837f13a91d9e7ca82a50bfa4384755819720ce20aa1e0c0c5108620fc3d89091080a3c12146c615051a3b9c1e0423f8ad2139463681590c4217e2077c0ef018a252484841338ad20c243b3823f0ba20e5c677844102663cca54ec6df09ca22a47a890309293210c202883f0f6215a41848ba30ecf1e4c26e8edf0ee60eec86f40ef818a002c0779090878318542b48a9c81df15a430a82bd01de20fc42187b1080a0f0411f452d814a027c4df849109790af615e8ee71ce22f7a0d1c0c5212229340d1852d142e28ac52389bb1306250c3a58b9d1bb914b65158a471376260c4a18f19173a210c2028abf14863bdc8358609195d068e8488a4d148e03140d18a170a5a290c7558b7b1ade250c4dd8a4313062e7441f87bf1a8514b6077908a87830c2467784470d5a074c82f41a38ad20c642928f9503461e4c26e80ef019a25242968c4712421b7c69f41a39f2a40fc6e480730782068c3b382bc9e0b0dfc18480ef0892110c0e981cd03aa01cc82f804f058a154c13882450151377618683d51d5631cc78c8843038638a4457817702da0cdc1018e82974733bc81b4abf81de1e7a3d7cf1920d51e7e184838b1ba2110a077c555204d031600580ef14fe2a4c0628ddd1519160618b835e8a4b1e5455f40ef8016424412a85d3018a33ec07789cb132629ec8118a450a4a29f2077c0c5001633ec84882550ba603bc4d189db15122a3c52690610a4b307c4b68f8305ba149448d848b034a21dc46f8b0f1802078c11c40ef818a002c0779090847f15a42c540ef8ad233ec31b8c69047e1de441385fd01de1ebc28585f081df1de441486ef03fa16046ee80ef0deb288c1ea8a368b0301c42c0423f98d2174c11f879f0dea3c143bd90f50ef639ac60887b317463e0c3ad83a1136d3c1651b8f1906123c1237acf95034601cc6ee8a371e320c2437a4f198f0e3bc237ac9030ad218dc37a82131e9624923cfcc69047e174c15283050f3e3c143bd8c3f182207f41e782cb04fa1d6c6dc883d21013c164e9899b12b62a1451b8a231d561a4c7ae8c73061a0f54755895b13a61a1c7198e3502da0da41b783ab13ea1014782479f854a08746ee86f593a6266c4ad8a85146e3aac34986f51e32191c32490968deb292454285690cb21854027858b0b7a29642488b89045e1bd211fc5690c6e37744e9899b12b62a145248eab0d263fac7ca8f67158e17c43cf815902be2494039850509aa006417f823f2112288c5bd8f5d0c6e1ffc35787b10b7a2ddc52c508984263ccc075804f0de93fae6ee83eb01dd37762b486370ef60d5c73587b30f72273c4cb8ddd148d03be15289d31336256c5428a4914463aac34980ef1ebb3c643238649211103be511895b1336274c182806d054a15a431b82550c2a2b1c1f290a501de27d42c6836f0b7a296432a8657092221dc4398b89161e2fdc1ee8f5d04710fae1f5821d17fd3c665388a73129e271c5d1417d812613a2062c0c517be1e5431b800b0ad23e547b385f102fa3b9c79940c5818a033431b8dc58ad23e547b385f109ba27447994c2996f62fda4bac6e1165216ae00c87cb2185031606689750e9618dc0059091054a03144a989cb150228cc8578a6f0c8e3bdc2d58a1f18e61a9c3048e488b5728cc4c989cb12a601c415285ab0bfa1824822906b211916ae10e90ba818b01b406689750c6e002c8488569215e0314544902114761af46368dc5144e0c3478c897902120c8c2da85bb0c2212a43e485ab0ad216140688a3b028617b461487731a3e09f41d8840517d93c66370829110f22ca43d887cb10822eb42028feb2151371610e8dc512f203948474c6d8dbe13942378c6d1a3d37162b4867e818b18dc4ba80cd212242fc5f08f19122e0314799491797c222a4182806d019a058c48b81b1034e429c22483971b8a3cca78cc5690be2138c5f088a9060a01b403890450f961da479990cd1e3142fe005863712ea42bc15290910bfa42fc41588270f0a431c32386491e7631cc1ec8a21136624ec4bd90e89e7724fc79d50c7946231cc50e4f3b942a25fc4db8f3b146942fe10e85fd2177321c5ff50af8ad201c430a8b2b115243bc8248f08a15b30a46a64917923e023c4838917061a058c35e880b0ab217d2853c21105220b2a852c397213f0754225509b8dbe13944c64f53839a2cb24bac63712ea1e546ac4d4b830a1ad24bac637001642440358975150215a46ac8d4b0bfa2b1c5f085f11ea6242a84cc4dd1291352e038829310560f3c1ad87650422242a4bac63700d6002c84885691a9635641498975151242642fe8ac717c217c448b8f5382be138c7a9509980e220ac1e7835b0eca084448b49758c6e356414990990c6e356455f8293054a01ac4ba83e50ec925d64ba891f006e233c47d89790c8e19247558f3b9ade))) (q (q (ReplayFast.packedGroup 6 0x30c20c1c98d1ab1031614d81fa80d7060c0c2834680172dac0358637001603145418a8b0d7a2a544d3896713be174c54b9091149e0f0c53c8c69047e28f466a833f14520f541868c7316f6304440585fd1de6223c456858d14be40f46948ee10abe3abc55a81e32195163651485d30cda19c47e382cd06b60da41b78415136227ea1adc30d07aa2bb419982031e4202d474190d30f150cfe2b4830915061af41c5858d188e39fc799866d0ce2013c0768dd3067e36fc377882903fa0f3c13880ab16fd0cfe79980ed17be0d6a11fca8315161af454b8a4f0c6e1d94514823f14be40f4694822f01e20dfc2068364847f0e745278a83152e1af453c8c190c6e259c4ef85d30cda19c47e382cd081e08fc6df8a91204a2dec37784731de6080c45688dd13b908fe11f87cb067e35e44b747658ad21af41c5858d06322e847c089031bb6084c3b28a908ed302d406c435b8ad2311c79989030ce203b41ad476598da25ba1e1c0c5212201ac32e86611f8e293c545865b14be124431b87670b490d6e636897512dd01ae5b5800b018a2a0c54586bd152e01ac51e8569212231a41ad8a290d4e31cc3bc8dbf0bfa3714590891686b7002c0628a8315161af41ad909118d215a40358a97071616347998c4701da1d947c08a9107860fd46e247659b3642b42fa458d871615a435e85fd0c423e5467383f521a22a446368f5887872f7c3b4435b818a01ac51e8a9700162a0c54a86150e92293c1ad8a29078615244fd43c3861a0f5430a856915161af44d3896713be0dbc4058c6918323e6446b8add15da0ccc5fb820301a62ad42c6855d0b7a297a1adc6150ad20f0c6e883f70aaa1ad40e6835b003e42ac48143c387160c2430a8f53165a110c0e98317082a43441a38fc700e6412426a85f686b7058c5954211890e2e22035c0c5152e002c54583c3145201ac1088dbf152215a42f884c106b6293c5418a9715221e6c6df839d0d7a259c4ef8a79204a11d4377820306ae35bc3af87b7194d0d6e5278a830f362a2c35e896713be174c343882907ba30647198ce684232b1c4a488a919de25bc3c9909880d7031454b800b0bfa3e5430e88c707ca1e54149806b0eca0d6c4e8896f0422363c1e543c3818a2a5c0058a8306320f8c54e89491b7e2a0c54586bd0e920e2c1e18344953b2a2c35e85fd0c423e546348ce7152208fc5ef8293079627462f68161218225ba3b4c5690be213745f088a9019a41143f687691e66240c4e8905512dd2776142875b0ebe1ed42664949958e22a44b7829b064a351c1e581b102b22f7c4ba48c79b7e209a457c32507951fc63f88d4b16e12296066851691230f9467788451af92236206844690f32f34700883116e233c40bf8ffd1e651d9e078834e85fb0c243e58cd706fe0bf22a4c5cb1e2d147e00d8e06896733bc207844687830e2c10e827085af22bc46f82d7180103165b580c4851b0dfc0cbc12d13aa264208dca3f0c86290a077c6f109fe1e32062c0ef018a002c4ee80c501de046c0059091018a03bc146819719f60f044e7899712ae291c5428a350ef630640998c110d4e0f6469b43c18016424406280ef051a065c67d8b9d1d562c740998e3b107e210c18487b10f66243c4e98ddd0f5e38a45118a7307b220a44ca8c76851b440c8178cfb051a273c4cb8957148e2a1452b877b0dde30640998ce718223b840bc8d3717ee080c1958ab5057b157c405428d83460a342488d2901e22e24421822f080a00c2146cc9d14b1068e64e8a48832f03bc062909100162774005828d02360e7467d85d3032e273c4cb8957148e2a14538877b0dde335460c89d90266304441f8d3708e63bcc3dd87b9040622b446e8285099a1d7a0cbc00b051a046c67d883f10862e743d887b30f7e10144e9899b12b6292453981331de621cc0c88f610d320c7c1bf89d50a862f54096822f048a01145c480a918ca40c456241338f0e1bbc15988288237418441f41118d7a2e7408d40ef822203bc51c83c1018a2a4c0058a7f14ea292c54386bd173a275c4cf895f0237046c421412d8642231a08dcc190f5d04462b480c5001642442e9811b12a6272c4c98a7b148a2a040888a6f19aa20fc4218b9d193604b43d88405026628cc0e18e2911220f5c4148779056a0aac066819714aa311c5f58d29143e202475790ca832f0dfc51989b1129227c450f836f15d904ce005811b150203148488a45022229bc4218405107e1ec44c989cb12a604b42b482bd026635e419f8a9d121504465228a7b1326272c4a98687051a29542488d2901e23be44218b9d17d63b843df840503420e7c40288090abe21b443b871910b2223411781db1b4e044408b8365066a0de450f411b81de068c3a580c5212220fc42182e10782046c87081970966265c4ab8a89146a295c5388d691dee3c6464d89b51be2149c7548b79022a1692259d0e1108610142b486bd18d2311c2598b9d0d7a38ec58e88431d562afc3d78a15145a2dec69481a11e75065e870883f10860b840cb883f10860b8420286bd163a38ec5ce8767096729742488d29171203c4117803082370f0407780c5107e210c17084050f62068c84890e1061221e4259899712ae2a2451a8a711ad23bdc78c837f193626d46f8851f0a4e2de46ea84b5037a046c08c8471088225241e78a21061a0cca259d0e11086) (ReplayFast.packedGroup 6 0x143e400850f0ff5248600b801b00322482757c2c30ffd381e5a6812a9c0b013c13d4641900a1902434c7bb10d12536214894c9b571a1c4e44d998372381a5d8c3f71b552e061918e0487db0fb46cc48ad8fae22b436c80131702211c33c81df05d61ddc825850b0156385439a4b95976233945ca4caf9c0632ba61dce0318753a567018ec0922f15a448b4d339cd634ca028c83b00a10ece1bb83b28fe3352c3f848b5814622d2484c40f1211268618c89a09ce3159c8344e0b8ace41b24a6c7e312991c7e47a871e9c0f02547f749e18cee27826d5c06d1b550bee33982fa88cb024c2324cf38b1233ca700c1b91dc93776362900083f7172c0fd49d18fbe27421e0c3030781079e36481e69bab056487147a98f5234626e9c30d21950ef61de88a89b9f06e48514c358dba30d26e4c5971fe90e9e2e283a69b8b1b5c6e74d9b8ad23b7a2cdc36d0b35366618b8f749b2709446cc4d358dc2364a278c4f11a692efe1bb8bbe9b1f0c6c7d04d618132382a6a6c4f11e5523b636888ec9577118455d4d4b85923c9a594c78f165117a60598e828aaf200c6c28556819715bc2da86d30f1e204c38380cb03da17a260bc55f182d173e10d8f488737173c1cd4d43a1ae170c3ba4ccd861209e413d81e91f2608ac22582c71ac127665b5811092b315a430a85c90b15254686d899c8237005c4ec4111825e1d0c3a3811115f2046c4a88a34823704440978af90e8e1d0c08d856912b2068c82649518ad225644a8411b825e044408d89590ad22be43a38743199a25445154ccd825e25643a38ccd127e26dc51689ff12fe28c469b8e1313cd34de32184911ddd3336097811112b215a457c87470e8625460d1812a87670c5c7e190b483470e3c33f831720f2204c7b586df21b504461d9812f0e861d1c6a18111146a29ec5428a89034604aa088cd43076604bc3a18cfb0e8e044451d8a97149a41844a88b7714b925462df8d4c8223350c1d9812f0e861d1c6a58111152241340d1c38f16e9046e2b48ae51a6e2542088c12f0e861d1c1d98d431a96363c08d81a3146e256c4cd89d314b229cc3218110834704bc6a187470766363c666811b8236068a666c7b3025e1d0c3a383b31a86352c67d8d8f1b3604ac1c78ccc9b372ddc5164ccd8f6633326c7c5bf12a2121c4b68a371a9b2cfc0954d4b950628cc0958b3f0b7e40ba6a1c12f12b315a430a8b2b0b92413c4ac858e9a7f0fd477a4d378c2234da1adc35b0ecd34ae8178a82964336e45144ac5a0462a0a1d9c12f108e1f543d88f1d158a212c3a1842b07663f842368fb5002e2c82162c2c1058a111a3d5c5690c3e34aa311c7ab0c4620c269bc5f11e7217ea678c6c710b1329e110908e98d3042c47a4bf189fa400a58eca1f0d7a2882320c6c70d922ff420086410b3d240e58e884a86af1f5420d884c825f002c0978357120604ba594c6d3165104be005812f13bb19bc33a86730c6e27745fd4b7f88921114183840293bb1ec43ea8fb5002e11b400c801b1df62482097c00b025e212a4acc1a72091245e1118f95188d04be005812f1fce2b143b2842b08523c744238fb5002e11b400c801b1ec9231e4e283d51dad1d963e3878f0ec9222618b8f7a8ecf2f8479981b120911d96369904b0ede170c38545e7864e17aa17dc4e305f6179c557418389c6060a097c12f00161d944258d0d1a091d9620c800a86b741cc82e42fb97be2ca2097c00b158a0d6c0978a7b05f629521abc6730cea0c7c5f842fb948a31c43d88bfa825f0d6c0058569158a04bc32f8615165617c477382fb0826057c42687d316fd0bee0058b6b158a0d5c5448a4d14ba2224638412f8e920d6c0058b6b0ad22b144638cfb061231a409782fb08261d945448a4d14ba31c43d888488ecb339c60885fd079e110c2c583970ba104be2b48c47025e17f41178ce7151229346128a5c85f7002c5b58ac506b60bec5448a4d14ba31c43d88765178218dc3398d290ece2eb217dc00b16d6231c67d8ac518d20c241ad877b19ce30442fe83cf06ae19cc33a89dd16fe106c4ac82fa86af339c2fe856906ae22263d88765122d0d6e0058569158a231c53e8a8514b20d6c32f86150be229247738cb90f621d944268413122d0d6e3a4800b16d6231c67d8a7d158a29645398c69151e2a1452484911972306438c87b1045e1d940978a23191e2a3c4ad89d3146e35bc1ad412f861215a41c58c471f2a0fd410e83c1165a0d34097804e86b70b7c248883b0ba60c346398b7b101617f455b886110de245c4448915112a22cc31b87c306b6020c1b78da698db273c29689ba97e3108c7698f8c93b3006400d890a92e3339c4ec8c110ef630fc01684fd079e05e415983c517ee09f446e875b1e5a1d7a2f5c5eb12e12e8e799899d0692085c7ca4b7f8f621f542368019002e006c7da8b21924232e44854ac58ade19bc4568f1d10961f545628cec963b1f542158bac958b19bc0da81b11a9a17ea55fc1d30d6927764ee8bac92b315a400588ad12b2163c2e88749039e2a761cb844893bb2fc476b49d1884a35e4048498da0ba245a4b7c0171dae271474a890b12930f545de49178ad217d4824859287731b7c27283b892073bf400548c7a172002a456c66f108d1d9620e86751099163685e8f32878728541b789e6867f0584049423f858a0b0c13841fb81d2)) (q (ReplayFast.packedGroup 6 0x4c85c8a669fb7270c00989de9f8b294c52e860114a136fe6df8a969e97298c535877b14cd3cd639e8afe818309140604ae5a1a201ca061c5670b223f7c061801f15ca43dc2db4f1d844601ca785c48b091e2aa273ec4a70b0e30aa72ac1b70cf90c0e13c8277060608aa6f1c6d1170e2a7c20b8ad897bb0c245ee467d8cfa004c3414ddf8ac6202a6e7c36f0622035419a4d6b987e080c3cd86bf19ce30445f8832b07ba202c435823b1c6535360fe8d430d761bc26a0c5330a7e1ada688c38f1bb52d562da810116a93416407909c995b28bc3538a1a8c3f187c3148a2f0c7a28c243cc61910f132866a682850ebd320e0a68e8298c71cec72a4a9d8f021e0c43549258036005c00c89248e83072454e43938e820e4a621c467094d058e00b8c631886005c0b184e898cb057c6314c4b8f4a1ff25b5c6d10e6e1cb25aac0171fb92b860a681dd075d2b263e68f9c955f04bc3824aab8dba26724eec5430ff925be15d829e85f70c5c17d491f953e092448b8fdb15c1245e1248ff085f703fc17d485b8da2377a3f1cae3043e01ca3f0c03b19591f76221844919de3744164818508051f5e8318e4a8ecf0c1c3fd4131888e04c422144298852092c19083668ecb26cc78589ae8dff2c5c540467595022d9c544416380de136404781628ce7086c79a466f89fa13dc348465f951e1afc54042e385c6170a2f3ca4d14ba2e2c54043bd8bfa311a1add0d3075d0cfe77384850ee6143417187fc85f70dec1b0421994f629145bb8a5483630c0c6b541838a86312a009c013178105f636b82190e0d032e075834c8027004c4ee408d860a09ec16387fc8027004c337808d1ff205f41de81b103061cdc3b28583019506c6009808d0db215a417d866f1ff205f41de87d7215606c43108bdf209610ac38f41b18ece3fe20c1cff90db215a455785f50ece06c419f8fe682fb1f5c36c866f1bc6060c564871e811b004c3378569011a1b443e687371a822ecc2f38fe6811b004c3e68d410856004c337808d0f9a35041ad861d0ad205f4214871e82fb19bc04c84a51f8a05f21adc08d00261f346a0866f06b509365408a2719ee2842046c0130cde1f82009c24d0db202342b480131ff20ef417d84a7128210ac0554013849a1f5c36c86730cea245c32f84e5094e250405580128cbf1b6481382eb0025179e04b885a867f1bfc066424d964a093439b833e849b19d433987cd049a3e5c3f184a7200509365b586730cea093432f85fd1d421f742f3465f8e7e2dac3398675049a197c0468c830ad23a8468287dd002e2eb448f8c4712dd247e0668ffd1cfa058a19fc6730cea0934368833f090234420bdd0cf146102360bd808c922f19cc33a81de811b02343f044258db62aac00d408d922e1cdc3398675049a02342fe861f123e10942f3c01702362eb46738924884b10942f38090923f373c5a5408d8cea19cc126865f122e1cfc39b87cd190615a40468b55094e344c00b80a903be046c83a8bad124a424c67f877b19ee311c48f4b558ad21b6c66f4917922e1f866f18f9d08460c7c3f08b5518f92f460e48ca0922f19cc33a87cd18c91f7e5468a7f0ef62a4a19fc65f0cea19cc64186d11e961c246888f8d122e08943ee8ae1048e3fc20bdc56915861f5c36c8ec30fbe0c9c19f8bd10fba05ea688c6730cea40da632cd111f2d216e42781b118c617ec2338dac82fb310c6328fe102f9008e2b480228fbb19cc33a801a867f15a433987dd09c6060c2fd86df067d0e562e6839510b6033440f460f9dce1dcc773860f0eed33fe30780cc99073c7481f903b101e33fc00b841b10922df4641503f99fe15a481f86731dfa211c29c8c42a07741142b4903aa08b3b2467f8569207e19cc04984df1dfa310a81fce1319fe2f0420c83830cde21246d790e6a07b10641c18cb0a04b1cf48124cff8cea33fa81bc4a71f1940c67bd84671f19409e3ed8776a04b1f347cb47e384a21b6c397424d8042006425387e30499378e2128de2a00709443995001812a023c19389d097af2f5c00c4ffb85720a7a7fac53b0a7e1cb24e8c9d107993fbe1048a009fd70a4c3ca876e9fcf3e340558ad90e5d011602280470e612aae2508aaa9fc314e429a8c349fbb006c00c8f2a9faf026404b857518ca17c27d0cfd721b93e363988b7d0e593dee29c85350e593dd6397853d0e613d961c38c209ebb3fec5ef8772835706ac35b4f5b8d8a1d6a666cd5b172d0e6e3a38ccd0736013a7acc2c704553d4e0108e4a9ea31b4c14987990ee93d3e7a587050a1601ca589c57520b6010c5894f4b8e120b1c3824f49812a025c0bd4f3b8daa327a782c301082a3c1279cc95b1336274c55c4f2d92a6264c4e58ab89e57011c02185ba9e2f040c1c48f171c8d0bfe17f824504f1018e36b80629e4f1dec5114ec3864a3b0a631c5fb18c617d2610c31f083e30825dbc103176d3c5e05583629e0b1124221818503ad387e2068e1e9df701b41118ae29deb1c2c066870698fb02a447a831f18f92746731829e91970c7c1af47ad892a232a3a1c4710975188e3a186f887e31eb431183f08fbf1f7c19381611e9d05ee272817a8fbf1f7c14c89d10dbe13943bb4ee5908620fc20287b11af1323636f8c8c9d9b2f7c3ff46f98da63b320d1c6f903453b7e180878f0f961fea760c3851fb933361cc8ccd0049) (ReplayFast.packedGroup 6 0x28a218dc31b063a023a334c66915752e0e29f867c957719ac00b4327864e023a13bc4a71f4a2e0a07dcabb1cda33741bf808d84921cfc6988dd9036a2e4c7df8fab0dba1ccc08480fb1f4a013c046822b04ed337655d8e6d04921cfc1bc8fb31f722e4c7d580fb18fb013c0534abb84921cfc36d8abb06f20c5c5c98fb895771cfc12486db0e5e16340108aba979b0e147ec4abb84921cfc184837f0606105c47a804f1f262f422a7c0210dba153a06dc125024e02c406d42e38ff21fec2a98abb05c61dca5d6cf750e62153c8318f5296d31f243e58016968f105c00b45738ede14e43ba450b8ede1ddc28584e68ae315cc2b8808e966f0dfc5ad4ae5883e3d5a563c679002d038e071808e938b33bc1e349a591522b1c047499181f60d82289c31706fa3dac04a81b504a62d3a0ebc6d1179e1c1c2898f3e80d701ac0eb492f9d5620a441586930f0e24ba457c29b115d25e63df8407108125563638e4c9283107420d800a924b3bac7d649218e0e1c14111848300e5242e076862b0b1d241e7fa8f8c91831cec46049059cd6254a3edc7d90fb6005a47fc72d04ce1cd247dce3905d6104400b48cf9f3e1cd446780aa8aef2a5452d895d14d115d62bb8575011d233e0dc8d0291831b447c24033862e024c2898515119e0e2c460802104261b741c888130ace00ca47ac73f061209ca467c0e50ada164a460c3170126144c285808f0db615ac23784a101233f0c7dc408f811e0242049c38b1bb6374457240918126024400b45058f8a1b643c987fd0a0a1db23e8c1530bf11d4e3c985550ff11c7e6778411088d1196124873f08c916363e887cf002d147e6db85ba891316f42d9446d96461112234d0292099119636c89a487ff20fc54a43b386f6391a033c2030012019c19881751c1d08063008805104e077e3a985dc82c73e542c640a9907e0b844214069872e2d1a023c64d0b3d00de289858a8037153c234873080333404829401782363f1c00c801b002e011c005846d166e00d483a87cd16d6242c01b897900d20ffc4e2406980d2082419883cf179900de8298d9f006a41d4054811b1f8e006400d8017008e002c23689210f9a2dac48581df101e20344a090930e66004c6fd892511f6233c01b8edb08ca339c61f877b1832304428f89c50bfa05e40fe82070402368c1e78bf710d611cc1a58ab5047643ec069880b1b9602e47d4411b96922eb401a907502c60ecc4928acb0236002c23686d10032006c00b80470e6e3e82232c7371596242a1efc781104d0ece005846d0db21f140ef4163801611b400b83b310821ec40b1848903bd058e5a48bad0766210c005846d10821ec431b871f1f6a195c00c801b002e011c054873302c60e7401a907511f600dc79888c10e6e242c6088ce7187e05e410383de87670ecc4e24163a0a600d483a801b0032005c4838163080a014423289c482c7006c00b8019001611b4023884110861ec431b871f1f6a193448290dd001611b400d8019101a1b640b148c7866a0cc40ba82b71e5d0ede025839e8017006c00b801900160edc483400ba0a600d483a801700360064005897912aa27144c88fc70c62249402889911f063f1a1dbc8f5015216621d9c01b0032005c202846482d3201c187831110b2270443b87bf0e2d002e00d80170032002c8298d9f006a41d44c88fc711f6233c47a80a9076627141b683b7100e166448388c71b5601446d08bab1c1a31cc353833302d23f2a2ccc40d19b90ede4058cf50616241c20683668017201401a907513223f1c00d8019002e23ec467800b1f6a338c2af855d076e195c2cc88fe876f264400b80190036002c7da855d0abe3f1c01a907519c6201447d88cf10860edc4904b3d967204aa1dbc4911a521c640d089c08017414c6cf89911f8e00d483a8c7d124a156438780190036005c02388fb119e00dc47a8d09167a3cac2de89211b9618dc28f868100960dc441f884300161ec43df84051d4e412c152889702363604369878f00e61dbc40987071baa0a741db8b69044931f62ac89911f8e1c3c64e896d0c6e16646768fb4966f23d4054904e93232d245d68c7d002637ec47a9069166e3ed42ad80131bf6264430386050036005c00c8907006a41d447d88cf006e23d4054904f171a417c4e288c7070201a47068aed0666372c405886b03fe035467849918036005c00c890711ea31cc4c85069802637ec47a851f16362e34463504f86d2417a4c8cb8d1389010622b84ce806b010428f80351f8e006c00c80171322101482749bd898626f434a41bf837e3a52020c0411f6a16f40208fb50036006400b8d08808301047e3803591ea02a401a4041a0d2006400d801700822f7639f8bdca0d324842369069185e37ea834c83b20a6002c184801b0032005c02080a920cf0dfc13c505f88320d92593c747164d417639e8be8a0a72d3447a80a907060d9420c8b5b15e6140c8294d098ace34220e8c0e903a204e282dc779126141562ae86cb1015413e00d8019002e210c5b28b3b0c6e3ed4482856f1e55412e64d8cd51de637c475d88729d03172c7405045862e3e1281fc10101fa2f5c0214dc590120dbc1994045953e128c124873b0da23dd448b8b81008a0c846978dc518d12c7e1fc8b1ea07700442c744c989921ed43ac50038ad612042c98d4b0e153f7e2988fd69fbb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d5650889f91daf0dc43ef8b4f1be6302a712cdd1088a110c0e9830700e52776334884c910f1f3464745e58bca06bc00e45e5819206bc00f43518b7a12942d94105839a0412020c041146e2f0c3bd84ee8083010485c8a3c80832d2451d8f0516f60d443728329127e26dc4bf804107ba21ac5fb8b0f0bca28d435e86930de207f4837820904060cac184880b182e08ec11c8a2d145e0dfc5c4812f090e09ec62f804e8bcb24fc5a48a3b1e0a28e45bd8351136e01041ee886f117621ac58786e506521c3c23289ff20de0db437886c31cba221a020c04108ca1b941948f05147227fc837836d1c4901065a48a3b10521de44158b7b06a21b94194893f136e25fc51a86bd0de241bc10482031966010442088430f623d5478b86530c9238ca020ca350d7a32cc184869310521de44158b7b0e9624fc4db897f1dae06447b081a5033a2da47aa886b17ee2c3c46e82391712277411d80410bc92776782893f136e28bc719812f13ba1a627aacf050c0e28bc0978f6c9daf1af4659869300b132ce5ce87bd1ea9187e659892e86a30d44376878509df2d2451d435186a228f43728f0514720ca440386bd0d7e28d451b846513fe41bc1b68f3d1bda0cc451d87790a0213ec1e78c13106e28c430f869086a3004c5178d0d057e28c42ff8bc10c6e3b5c3488a2d09de0d425c9cb9306bd3efe7b081c49f6b1cec0974aa18b8a2a827d8c7bd16313ebe1c0909e9f5b1cfc7b64fab8b9616527d2c1d500d10df61be831706be2bcc0da8dfe9f4306d40864f9f8cfe023a7c6c5c915e13c167048f049f0b07a41124f758212042c5eb4f59a08a329c2e78f578daa023a782cf571eb228c4686866910963c144234f59946a3d5c5158f59168628b27acc0130c0628ba7abcb43145a28d451e893f136e25fc2818b4d1c2628c44ff89e71a6e28aa602c1fd18093d4e0ea838108913cfe1848419171a3cbc5d781a91f5d3b5e33b86791dad3cbe20c8f2b86fe110a78bceab21d13c1621587d31dad3b263248f610d2931ae3248c6a9d7f1cec6f18c389cdb1b6c36e90da9c9b24940be80e09c73010c0a780d099bb172c2c78c4101c11dc62e287708f973374510433f8f960cfa28fc5710a3d383e40a805092a30c6c4a844c98d8a13225dbc321176d38360ad9000992715c48624ae58aea41c22b6cc93064d0ece18f8ae486470c5c1d941658ad60c8a072c32102c9023e072808e82ab0554047414f829e023a0adc15b011d0426084808e81bb037404740e181c2023a06fc0df011d05860b0808e819f033c04743238ada023a0b2c323011d02be057808e803f007c0b2401d803a0592086c01d021937be5088fa7149937564fc8a111f522932138c04f04e1372e5358a770c7229720b1c1631d923b14047415782ae023a0b1c56909ca12040b14db796e60c9e19283269b23179475f84ce966b203c1b181f51ed52ae60b881790d2927560758d90919f051c55c45c781e225722d8c08101061f0207ec0fd1f550e261c481030b62204459a85708b630e242e38771154212942d881b9119e203c78b45b193aa16c2467c5c7154212943b881b91e2e2b641908323119d36be7db84170e62241c1ae8fb08b633e7c2d88d2e9b3f06e47f34bc7901e2f1c6cf43038a9e0c0a6d1c58d0e6508ae7ac822b00e2155a6d0c2490e65367e36d86dd011d36062518dac9af71b5466f4d03884e005a5c0cb81011d33765f58a188d530d841af8daf003a094a161c6a90585314600b80ff082e32c2589c1b71da52abe2d4881293231e443b7497194be156c53648e18db640c243dca0d140240b450140d181a2023a341c0170cfa0d5a082c41d088d010e08280428c4b21ec53142e585e20b943fd44f18a420a1445988e1010e194c2784425812a3c1215fcd0d19d904de09b89fd06de278c1b482bf13fe04ac20c8425140634347838c50884b10642cb8bc11fca337215fc137140e10341b489fd06de278c18f8e4714060afc5028f2501e23cda15fc13713fa0dbc4f18369002604ac4ff831f081a264409b8a070026284c4fe812b13fe10341b4836f13c60c7c7238a030c86174c3128683171e0f140ac815f057e340c506897121fa2abc183828f002e16348078b13084a03347ef87fc92e3004c5098c9d14150afe206831f135e2dc415f8bdf172e28445068a090d7e25c4557d0fd06be093c14f46838c4a04dc00989fd025627fc206836906de278c18f8e47102a0f3c67783e9142220a43bc868309ba141c26c8a0d011e1dec50488ed0dae2aba341c7790ad2004c2f885f91d7a1a0c298853f0776145c3b984831a6328343bd8a088c4b04dc009812b13fe17f43128a11190e187409b89fd002604ac4ff840d063e2e3c0ac85fd140e284c1b4836f13c6391c501864300e60c1c22081bd0d293426240870a9a07351c1dc900e88db2f0468d83fb9706212209bc9fd06de0da44f181d519e204dc2e58eeb060e112c2248d4b082e005c2a985ef0d6d0b0e1fd8ce4826f0754678846d1a06005c20b80ff088a11241618da9026e062479284029a070754681446d83aa33c423680171a07154c2e586b887f70fec6bd4d01a0fa20e2236c1d5082e11b431687a7106133c61808ffe99db19a45e04cdd97f61f343e98e551961304e3148838981f0fe441c4abb9826303c6808016863b28646f786430026) (q (ReplayFast.packedGroup 6 0x2d1c4118d93002e0d9c1af82cd01e2234408183690e7a1cfc7e387df1a62012c7d484bd024a3a9c27d851d02dd06662a08041094603942528487168e208c33c8d93002e0d9c1af82cd01e2234408183690e7a1cfc7e387df1a62012c7d484bd16da210c09284fb033205be0b788448cf301042a0810b1a5e15c439445419f6e0102234cc3502120d7436d87348607198c333801684031cfc6d0404185f630d45a38823008203c408181091f8e1b6c04d87351a62011c117835506ba012c130812505ee06f4224404185f630d42b88779104616ec2db8303022a01042028945083219b46df8b3b1e9501063bc82fb186a15c42dd85b70606045431b882316723c9c3128bdb1e96010400b86791b7e1504682831f1b5611a41008a368a83064459c8f27168e208c7e78d1b1fa60d846988fc7045e0e0c3ef8fa7107e082466a8ebb14fa02a42a040418ef20bec61a85710b7616dc1818115104618945ed8f4b0c022ce47938637168e146433b8dbf00823f3c1b083671a62011c1c18381045e1f7c7e3804b1f4e082466a8a7d015240142a0cc8b0a8101064078d0501ca0c7c6e384711b560104519462584a2402c75c43038cce198c35090b1002d0bee3e7858d05f63b5c0858303022a199c31285bb0ae22514697462585f63b5c25180e510461f346df858d05f63b5c08587b10e56300a181c8230f9a36fc2c682fb1dae1ec4312810b01ca128c18146259046163417d8ed702161f346df87b11fa61cac181cb3119763d2a17dce0910461f346df85970b1a06443e787b1168e1c3c3ef86250ef61e1c4cd89d3184e2104560883f022a10147a586370caa2cac51b840710ee2c3c17d873f04922f347dc837f009e0c0a17dc407080a208c0c88d31008e014479388b505f63f1c0258e449d53358c7a54ea18b1a02ac3994be1882e2f32312ced7108220fc20286370c4a404c32a8b2b17c20734504806906fe092463e4b2b82be2caa5f0ca7d0f021e0c4e58953132620545198e2907b201444158f270bfa0ddc08881af17c13a763bd87851336274c4ad87af146d36d64118f4b197616f408a4d3f88320c8c79f4bdb8ce219b400b4b4b8ff636143f2442b969a0ca43438823085636d47a5442b90462d34023842b168e34c439e8b4b16863b5a215c823169a011c69883290d0e34fc009842b1e962f6c70d8ed69b6b004c0954dad94f61dec5424d3f969a0ca4343812a97b704547938b47169726a43018a7a88571de4095873d1d421f345928b4b0ff210ac298902497472d340958f0495a70c1c7754aa38b1a3dc4551472989463edc072872906cd2a8e2c68017120f0c043fd48d1894612947ba40fd91a216dc2d9810101fa241a468c80d154615c2452c4a3094a40fa2e3c04f17b503de2e3811521c2335464d80f70986229208acba314dd03de2e3850121c220fc30588a501061ee45af8b79091a256c53e855f0b4a1e1c4358ea91116045407b48a5907e02a442188451ad23d840d086990b4a34a425888a514fa254c53d8a330f062a7455b8821161e22dc4688d30914b1dec3c3895b15a521162a08a7d0f0e3ce22a0c7830ef63cb2094c5530a82197468c84d50251171e2cb86431b6915467718d19025301cc4228abe808f011c0308d3f1d3a0c8c76b83170b8e346c1b490fd002e163459c835f049e234c2508dad01e204a41e78dd10aa2134c4528b4b1b7d22963bc882b12ba17f44528f4a9d3b171c0308d3f062e346c2c683690ef23f0c2178e889b6b2e8c809442f9ba210bc6da45c79a7e3a7403083690ef2171c633832312c207a404483171fbe10bc1a24fdf8e9236122e3c0611a7e0c5c1b485c708322e341af812907ea37cc4ea4ba38ef629ca094c445088604a41838ba28b8f011c76b8dbf06d2018469f831713aa3a240fe83cf07ea3f7c6f9856906c6171c7a54fdf81d633ec41585fd0b2640bc7ecc4710de13d563bd878713a63c5c5424cc58cae331276bca590ef6295274ece1300c134fe02380611a623c9c1b687df06d23a725a3ca490ef62912023c06106d228440238a2706da3a743ef4945882a2d1a088c317128902267e18322808f011c0448f07152d02260308369008e022418b877902220d7c12780eb1339044652e83171a3616341b484051f8604442a987ff085e3a225d1cdf3069904465b28a7681130c8c7db8c5e808f01845478a89008e0c8c20284191f0636fa023ca8906d201845408a4d062e297424889d51d1203ac0fe83f51be62c5c2388ba31e96156c0238089152d018669f8fc71a620dac793831706e21f7c1b48779161a2c1c6038aaf16ae03c403085031dae044421283e30ef616fc5428a591eaa2922030c07107ea01847e541119a7e34c47e383710fbe0dac5868a4506d2301c53d8f270ef22abc5ab80f1160e0c5c2818ed7084a0f8c2df86a902222952793cf27143d2abe20a8417002e2c1c18b8aae9a7f0da43bc8a1113f20dac1b88a270fbe0c5c59f8d3f1f86105c557cfcb03de302c2169035085e15442c285872086145a0f7c317044e37cc0f78af3155e04327e5c31707ea0c1c60e850300d534fe4fc8a1106d6289c1b48d3f142227e41b887df06d6289c5ab80f115fe293459f83691e6a2a2418b85031dae10941f185bf14ba3d563548111892204442d1855b1e953b5e7aa8d311dae3f1e4fa877b13e1) (ReplayFast.packedGroup 6 0x1ffc1848748838306fc7e38625020a04545a382d71086101474e81a1063e34a41c08e471dad06fe0208cfb0c4a208c0828115168e38ec40a8b330ef206fc3bd82fb074a36fc0e0883f19aa1ec47aa8f6118d61a646e08543059907063128823020a04545a381bf074a36fc349877b05f6274c0208cfb1c76205459987790c7a19247a58f55025e182c0e08ef710561a6c0ba854307821ec43fe83091a62011c5e443c19c76016442043a5837e1dec16982e58c6e2b3417242d38082041408a80131b8220ac1e788150ef21a5434881bd0a860b4c77e86f505ca2cb43e987490ff10bee08a8625008233ec4118fb1091e151c6df8715002614a46e08690837f010467d86251046041408a8b471c762ccc53e878305ae36fc0098f4b0c0220ac17d81bf010618ec74a42fb94fa18944118105022a2d1c16b8dbf00263d2c300882b079e377469883091e5d06fe53e86251046041408a8b4705ae36fc0098f4b0c0220ac3c1804119f638ec59982fb037e1a5217dc823020a04545a382d71b7e19e40098f4b0c6e18fc77e88451dee016a16bca7d0f06272c312804119f62ccc33c8fb12046307c4b68c9d1f0632ec16e848b15ce246c77b82d6817318e430080b885cb18944a0884a85a718dc08281151046004c7a58601008233ec59986790ef242540ca8ed7017320ac15b80b8832b19dc56340b98ab6168455c86950326202c2ef819501722fdc1d28fe8820b0b945a382fb020a0c241728637168e208c17d8dbf1086101441f87b1020a1de43ff86a505a50bee31b86251046004c3328f4b19863b5a172c2bf05ca04145a342cd825e1fe20edc783193a3e0c573896c820b0104411804719f636fc3128cb31c7634c40828fc70d0e205459986790ef2012c3a482cd05ee0c1c1808dd704c2076c11a82fb0ff21ec441f884116ee1c540d2884500a63c2c43e8059062a377a17dc2b50a8615542a98e5f00e6005c375816703223cb2166c1051f8e010467d88231b7e189465986790ef2200c3fd8b4b0aaa1ec416682f3107e21040d288450a823c9c1bb8e2485cb0bec0e681d305ca101418488231b7e041440a8625008233ec5998779009e38ec42088431f061ec481189d31eda1ffc09785550aa63d2c03980170156194c20783c10dea187a172c2fb03a6073418488231b7e04143438625008233ec59986790aa215542a980730f3e2d1c0278017054a3c9c1668e3b19661ca44e98a7d0a3a010467d88231b7e18946598e3b102a2ccc172812f1e9624bc395893885cb0c243bc82e520cd1cae4118dbf0c4a2ccc497840900b60dfc61047298ef632743d98f8312da272c5bb81a515ce21f4350c6071ad918960208dac8aa30c244118dbf102a01043bc87ff10061ec40978f4b15823b5c6da86af0bfa20ac28ec3cf1e550bee18482d3080a0c244118dbf0ef221043d887ff03a3154c4a2410583aa172c0e8848d0a9236cc18385fd0aa6041417d894500d10bee02088150ef21d2441587fb16960f3c1798446820b07442a485cb1b66154c2fe848d060e0d5c00b8c87020907460ea881500821de40e886690602106c03482fa83a31de402081d50c6e172c40a88231b7e147441f87b103a21ae468c8eea83a3172c2aa85530e9236a43fd8307060201cc00b81b703a114763bc81d5061201a42f78944891b3bac2a442fb8faa23c2169c37f089105be2a98e928033343468780188253058406840f79a2619a4423407d839a1fbc2aa871e80b728dc3bd8a3280831de44118b4705f6010476b816f1b7e19640238e090fbe03dc02d81910cae2a8c4218cc5080a06842ad85a51e96121c30a80cd0252005c75c86251cda3cca02dc07d10461de45a382fb008219640238d311dae05bc6df867901ee016c79387651e261474246884507ba0b4c41586371c6a0164421448d902a123432a8b6d1b4e0144205888b1191147633c804b0a822114246851d097915061ee80d7105605cc5e5405b8ef22d1c17d80410cb234c4411816f1b7e011c76b80f700fa19e41bb8541108a016c2a88fc700961a840fe8dd704be00f445a455186ee0c5c3bc8b4705f6010432c882302de36fc0238ed701ee346c0ea8aa319e2265400b8ad50c6e19744218f4b0a6b101461b895c80fb208c3bc8b4705f6010432c80471a623b5c0b78dbf059a01f407b80a91cba18dc32681fd1e960b4c793831706ee1a847e38d1b002e2a8c09485530a6a03342a846a180960c5c1a28bb5079e034c415859d82e6049a169c3dd105617f40b981770a922f2c7e3407d810a01f403b8ed70cf2208c07b859d1e4e02a431b864d1e96397401582b504122fdc53e8f311082101471482d305ba28cc130804b1f8e1d340ea88908cb31cfc04d830904021b6c693459d9dae0ddc18b808500fa01dc33c859d0f061dec3dd8953108238a416982dd1466096c1f18f008b3b208c054864d1e9603dc34380770cf2256c53e8787156e226447381c51ede19647e3804b0b391506411848d0a823aa233cc7850f0229f22a0c48d0a3a12f402586591f8d066629d85350be105be17d8bfa80830bec4118041094603942a0816f1b7e213c4a689e082df010425180e50a8205bc0858367049234c4393848705f62d1c072810b06ce08bc1b083690ef2066468d8fc68333012c1308f79097905be0cc85410082128c07284a5090e))) (q (ReplayFast.packedGroup 6 0xc341d380d306660dbc4d5805700a601dc03c805500ea07ec7968337040607f41b48949135e20544b5892b0d4e20ac608877900821b9c2fe880b061214a44e185d9047622c4741452987721a34070824104e50e9e02b805300ee01e402a807503f63cb44a489af07aa0c3429489c31636271c478836f13560e9c4df855b10161af435f89cf08ca274a478c3d50a52270c58d89c700ae014c03b807900aa01d40fd8f2d061a2bb4478880b0ab623cc4df48f18dce1a9a294c3d5105617f44978f3283f720541ea830d073a14a44e18fdb0ad21a9c41587790bfa07ec4e48fb511e224bc2c948f181a60cdc0fe8ef50e1a1b4c67941fb87aa14a441585fd0d4e1de44e18569102a23c41b6836f135e26ac7da85cb1d0207ec7268c3091e314a44dd83d51fb620ac2fe807900ee01d402b805300aa0c34199894101a61aec36886d3185626d479c9085137d14a61ea8b1b138e23c42ad89bf07aa0c3429480d311e723cc61545298b7a15641998dc506da26ac29489ae91e31a9c186880b0d761de463985fd0c0223c44e34941833624be238889a91e323c41b6836f135e26ac3a283091ea636144a248f19376027c03c807700ea015c029805507aa0c345768333033607f406984711cb230ac4da8af7137d23461b6836f135e26ac18484191ea5232671f89ca913b1b9c78f489186d60f5446b8add04aa0ca473d8e871132224403d803b06d6071409248918d0e04ac58d884f8026262a422c4ff09fa20b240cc60710551fbe18b8c6712c2391a3f5c3171ee51f466d8808e80472d3401143cb82c20f2a3cfc4b3002d1dae02781b08e9b008c509836d15291cce2c4858306991cae2ba8ae51cb617e2394c737025d1a3639f812e8c470c5c81945859d7a19f42f8442f8d860c4c405418d8aea06340c487d109ca03421c7d0fd1e1a0d8216bc17102ea049a0edc78103b50666072881282530dfc1a7836117b625140cc85ba80cb0c9c4094023804628a45098a4f0a062d0c7098e3f13f63cd45458317071e344452f8491009612f425d854308e22d245838b0d152e109416b81ef128a105c5ef87c9085e3f2c03280730b0a135c28b402380462d2454b8e3f03dd008e0118a13149e384c4fd804b1686297c39487430c45008e5278b4314be284c2818e1313f62a0c1048b490e522a5c583836b0652012c53c84bd097611c439587790e6618dc76c8de70d1a2bb4093812500463c1406980f1052615b45598ec502511cce5278b4314be1ca4704850314f2293c5a18a5f1516180c5f5904d0b4a29b42ac8ec319be0c7c2a880f10dbe1614094472b949e2d0c52f85030e521cac6f389710b3d1cae5098a830ad21cac4298a8a8e570ca428186d910260c7c8264729890e124482e8a8a8deb073438f46958ede1dd429c84e68cf30f1431fc421083e005a31dc0f501e62aa2312c53b0e65187e04783468bff203c36e86db011e2aaa2f4c5c9167d154618f8c8d0ad2337c76289a502c20ecc2fc8dcd002e38043b545478f8a1dba294c103022a39041a78663002d0d361a68223113a16441a3848106350d361a485290699151606c80090bd115061938c5a80cb0c5c0324529901e400c18d451d9f522c0c7d3450d8dae3d5a0fcc60103f110ae31d85ff0a8a1a421e0c31b10250ed6303886a85f701cc77586af0a1a162a0d5c2fb0b9220641da884b05e61f4c3f581ab002d0ed617d83a58faa19a21cac0cf18590df617983b485f7211c685866885cb073400b41ef9c26140c5868b07169a1cf42df8cfb05a634ac0f78a0b141a28045019085142507be7098503161a2d3458385bf05a61cf40f7899b13a6256c5428a49152229cc4fa8d3714b10b4e39e8383084a40f45e08bfb0a7e39520f7cb0d0e7a2c1c2df850305a607bc5658a2885bf103446541ef961a1cf47098503169a0e0c2128b070b7e0b4c5458a4f14be124416b84171f9607bc5da8b8b045e2bcc1be810d011d0b5e18b8a5f07062d3c5ab86a904a607a40788d950b4627644b842d387060b4c5ba8acb14410b4e1c182d319322dd45658a1885a71ecc5218c27147d0b36681884a84af3ad42c842198ab6193c07a85a08383182c41541158cce2c4202dc71905be1c52020c6250082208c02d87df018607047938b47043216fc2e485cd1dae0454248842b1e0a0e0c5a6840d084a324465842199046016c58387de83832d1c411805b0fbe041476b80c30c4a1de45f581c10ab63f1c1ca8f4a8383043c411805b0fbe0e3c06186250ef22d3459f8aaf062e0d842df80f11a523b5a0dfcd130cd23bf2061c82300b61f7c06185030229030e411805b0fbe0b946df80410ef218f43218f4b1dae095c70d85bf019a2cfc06141058b7e2cfa02dc625008233ec59986791046041408a81c10c6e08643d8805b00263d2c42680b91282343c76b405b8382086429481bf1f8e18944118105022a010433c8dbf158a1a4c32488451ade3bdc7938b9900b508660e08637037e010467d8625168e2ddc38a8ed7090e3f1c2e08c56838306fc7e386251046041408a804119f62ccc33c81c100260b4c1668f4b0ef61ec43ea80b904321c540ca80110b8235720e0c62510462d1c0208cfb1b7e3ec43128823020a04545a38cd51b7e0b5c0208cfb1c762ccc0e08f54859b208c0828115102a01043bc80131e96180434885430ff2) (q (ReplayFast.packedGroup 6 0x1e2c167826085571ca4346899914fd05164cf802b04123a1453f873712aa2a1a097c55305561a1c2a28025133e146404b8035005607ec1ea86a710561de428082b5025e29a43038e29028a2a347248b6904121ffc1848a0e8a8b146401a802b004a07ec1ea86a71056140415a812f067625cc4f685470c0e392443582090d090cee01a86a7056a0f544158501005600940fd830d06de359c71985d70812014471484070b0a38ec4bb873f136904be3bc8729025e360c02042ab8aa600d40fe86a70ef21fe43e4853f0082154c1558d850e1a0c1c2418eeb157e01ca19bc30905c70dfc70242ab8f4a2e5c7758abe82c70754066909e8237176471941138612251422481cd0236013c17f40cd8aa636144008d871a96249a01ac30d07aa0cdc0148c7f03f61a9c415850102ee00d43728113019a2184724888502c60dbc4058755075e02cc06c4163861a009408981fb07aa20ac3538501066e00a401a86e502ee0334724833b0e1e31fc1b4816313ee0dac50780ad18f9058e087819b004a2a541ea882b0d4e14041868337005205dc0fd80cd156e22f401a86e51c92044c63f837502871a9c012830d101601443aa878a819b0c341ea83370d4e0aac1d780b30286206c0ce8783022600d441581770ef2034c63f83690652058c1b6836f101604dc06c86bb10fe223c0a685d316361d141ce80cd0e0e1c1410a848101ca0344469804313de27d45b482e282c70c341ea83370d4e0aac1d780b3103620ac0bb8c7f0336009454a816301b2220445e805106e9058e3538779006a00943c18a8d0da60c3440d819b152a101c1ea833705560ebc0598143033a044c0698c7f06d207ec087836b009e283c0f0874508ca033410a870505fe2a1c240880b0d921b1c072852901a214640218016822700d418683d5066e20ac0bb86a718fe066c01281fb073a156405a8113054a1e0c155881b075e06742ec814d1126220c06c836f151a29a43698162822702d42ac86e502ee17f4280877901a600a41b488611c9222143a580d9021e0dbc1b58a0f06121d142c9848101ca013c75f80d585fe2d2a01ac30d07aa0cdc41581770bfa1a9c280877901a600a463f819b004a07ec02080d5016a151406c836f02260dac4cf8a9514fe283c5bd8465150e00d41d58e291192174c6f08c2b0aed23266068e32806b218444a85590bfa050c2ec8e33029a29a43438191077217d46e689750cfa00d4084834e8a8b0f5441586a70a02066c0fd830d10fe2214447886116f60aac40d8a83075e10242ec814c81ab0c341ea8337105605dc3538501005231fc01281fb101615141b780d5133e29fc74b8c288a8b0c3440586a700821d2c1ea8337105605dc280802918fe00940fd83290a8a29fc4c98e4906da0aac09b8465075e29ec05986c90d8e38822a2c3d5105605dc3538501005207ec1868b7b10c221bc44288b30a890336406881102ca08540669014913b1a1c71946cd8da63bd2342c3d51056181c353850103f60c3434286cc91233c843c546cd8b0a202a2a3c1fb07aa1a9c41586070a8e2a72341c6a70f060f54608882b0bfa140434381fb061a2c2457683331c6a38cc0698a9d1c9e163c45085cb0a8e001c01c89731122083a2a3c50103f60f5418685470d0a202a2a3c6cd0f061a0a0cdc2bf033514a64cf895f1551116e3a28f6c828b00944af899f03f61e2c5d58281028a233a19dcafb150d07863a2830906fe09ea0cdc547002600940fd83d5061a1a9c41587790a0217f46d28de10336252c5308d6f03c22a743c1888311422fdc22d8aed066607f472c8a6515f6034c2ac8d57016a11c42c780d91482043c2e8859710e2003419d820e88b7004c194836d06de04dc4f68745061210647b68d850e821f546fd41e19fba066e009802507aa20ac6f085471b4a208c2fe86a70ef20c341948b1b03360da41b6836f026e27bc48f8419136229c47e2855b15f637043e3852883370f5458d894f131e20ac30386a70a0207ec1868aed06660ad4437886b1166220c342880b0d7616140f0819b08e2290c34185451d06012c22d8e188d07393c3aa86828d0b176411d81dd1ba5116e22d84ba8a8f1b9435380410f8e1de42a346839c320eba2a3cabb0a5100960128e3f0d4e01043bc83d5105617f42a34585856a3ef444e45298a52211a2a3c1ab15f21f1c424840503721e2c13e87730c1e14dc79486828a53212420281b90f1619f413e85370ee500960128022867f3fd46cf40cd84fa07c466383a8804b140c1ea80cd1c7e29bc0128c7f067e2d34503433f86d63a8a012c1fd0412009450340cd9c7e0f5441585fd0d4e14043bc8d6f163607ec18680410e960cfc53189531c920ad419b80d31e660334586433f8d4e01043a583d5105614046b78b1b03f62dec19f894b10de218445988850a5207f41048025140914a61ea830d18fe0cdc2a2836b169a281219fc6a700820f5441585fd0ef20c341ce8569077214a419b80d30b26341c06684851dce0cfc855806f00e216146cd8ebd0a7e1a1414e860e8a531a9c3bc83d5105617f41dc856916f61d2c2808d6f163607ec186802b040621bc43088b3112a3a0c76280af029a020420482870f150e9e36c854683f707ec4eb83a715da07f401289af04122322012c0250e8e0e6418485cd1c090e9e7098b4d13560dac4d741fb87aa) (ReplayFast.packedGroup 6 0x3da2102c16d0e6e08140ee837106da26ac4d983171a36276c4e390e1032618dc2fe860113862e644c6420593b605b41b482550e7a275c1b8836d135626cc2e583171a36075436c82050ef226546788da91b66005c3c481491e29081618b8829079e40aa0eec73d13ad05b6051809f04c208bc36c809f014a1f146fa8734829b1b6439a8fc106c5052636c8725049e094406f801709c21db20a3c09f014a12f20a2ca9720c219d20a1c59308e23532097cdd10fd504a60e686ab02372da43ff4113871a427a055c38b174101ee2b488a90be20c6c26e809280a30e641848747164e345c13d81e9045500265cb87a521d9001e1ea830d0652066c02880070e9a04ac19980d300122b744fd85cb1b521e22012c5cb0f11002601283290336014454a800702561a1c1ea8035142638444a489a7005607ec353882b0a02218472488f90a8e1832003c07b023609540cd8051006a00ac0fd83d5061a29e458d86a710560ad428088610b0a22544058113000e00240ee835a80f7066c02883090236009454a803503f60c3403d836906de27ec7d28945080a058c3c58bab0d1a07741538a6d029204a203dc19b00a200d40fe807b15060aac0cd805100f62a0c3a283d5006a07f4186833301a60c240ea83971f4a058c13980ab036a172c09d407b833601441ea8035004a0c34199812f01660c2408d81fb0416080c094814313f60e5c03d8fa482870c340fd8025033600d4028811b04060f54199812f0166082c09481fd0612043c171412f87aa0c3408d819b00a2009401a81fb0756374c20281dd054e3e944fd88d7025210147d2830903fa0b8a094c255134e00ac34687450e7e29b45418a4f151621444aa8c191561046e0cd8051004a2a541ea830d10563bdc0b68e3514f20eac1b784051f4a27ea089c3d5105600d43c58bab03ba1764003407f8c2a152203dc163128901a62a98db280a30094002899f00fe00d401581fb07aa1a9c41582b50a0201a4028878b03ba01ec12a82091c9200d401586a707aa20ac28082b503f6066c1948547113a04aa03dc6a707aa20ac2808035056a00ac0fd886b004a267c18685850d0a001c4054051806a00ac35383d51056140415a81fb00fe00140348861117e2214012810f061a01442c2837506661da44054069804a0f54411830d06520e740b3860b02da38d453a83ab06d207542028b7e800b01fc01a81fd004a0f5418683290d4e20ac3bc82b50bfa1404002860b0c0e05b471a81430756374c1b48137080a07741848f53131e298434689b104f6294c0248a43022629bc107870d114611c4474851a800b1a9c1ea882b0a0200d415a802b03f60c34430886b10de225445088b300d2272412a8585101600140a38007001207741d483af08120532003c0350d4e0ad41ea882b0a0207ec015886f116621ac4508861112a0c341078c111d0602fc0a68081033a2242002c00500f6001c4c7820f163630446414069806a00ac35383d51056140415a81fb00fe0c34194868703aa050c2c28145101604dc034840502362eaa089c2b5005630443738e83101622cc2af855d10bd01fe1ea807f0226272412a8129025e2c6c4c78146825f0f5441589c904aa1a9c2808035056a00ac0fd830d13da29841b78d6711ae2184435812f112a22846088204825301fc4e4803503fa04a4155c04f03c108161078d6915c104a62b4802500fe1a9c3bc83d5105617f402083b90e96044c4e4868d0ba60c242808035056a00ac0fe81fb061a0dfc0728273048202bc097897313de27c46b782030dce21ac42c880b0aba27ac0848128825f1a9c1ea882b0a0200d415a802b03f60c341b78d6710c221bc7198e49112a22cc1018e831ad20532089c02500fe0f54415803503fa066c6f082ab02260cdc507411386520954095407f806a00940fd83d5061a04bc03f82cf022627dc0fe820914fe0dac19980d31496235c6b3820509da0cec41685fd0c0a13cc6158a6914b63a3479984811cfa0ed454684e90a522e5c37d902d150e30cc0ab907f206d14a63838e590d762a1c3d98758876b1e3c366433b8ef21e0419d4205841229fc102899f0d0e00ac0fe8e85076a29a47198e8f105a296c82a8e48876b25547278a871ca62a32089c025059e01fc0978a0f06fe044a19dce6f15190b3e03f812f0d0e0f544158143059e38d40a242cf86520da40898136828b0c340fd803500560f5441586a70a0216144058559056a21bc45986871c66051c2ec80070d063a0a0a1c0350d4e0ad41ea882b0a0200ac0fd89491c1e0db45d58e351c92046c0a1407f8d0e00d401581fb07aa0c340a286a71056140415a807f1292383c1b68e351e36392203fc02500fe25cc4f181470d1a27b20a3c0350d4e0ad41ea882b0a0200ac0fd8685076901fe01a86a7056a0f544158501005607ec186836f1ace0cec719886b00fe1a120a2c035005600940fd83d5061a267c4fb82ab14d2051450787450e7e29fc5258a870416080c4aa86bd1016306411d8e19116221ac7418607182905160128035055629a40fd83d5061a08241b58a7f1ace235c39b814514962a1c302882d09f613d40a3848f0ca21ef42954147804a00d4155830d07aa082453f8a6903f60dac6b388d7028a18144168781040a00ac4cf81ff0e6e2a1c4aa885911623a0c0a38bfd1496012c0e189c10a52)))) (q (q (ReplayFast.packedGroup 6 0x284102840d128a26dc00389db041e273c7e780f1024a26ac08181d5137e25744e186190cba3f5c35a88d30a6614bc61a420f816226cc20689b7000e276c03489af06fe1c3c35e8cf50ab20c2410787a716e22c8c6c6420f928a154c03489af0612105c3ff85ef18da2b64244420580d226bc1bf80b113662d244ed8069135e00144db8309088611241e78cef039a20a42aa81ed8ef2046c020419381ce271c03489af018233b2073c0e7023b02944ed40f98a762512052c0a1014a1a6431b8bc10f560aaa073c069135e0dfc05889b300f6027c05080e7135607ec4db8e1f0249039e05080a501ce277c08e8698816301a44d7809f014a0de418b80b1137612fc23880a31d1203ac2c983cf07f217f441589da816326ac194807b013e01d405080530326165c093812501b602c476880f883bb380c31c86431fb5064e4d5807b00d226bc04f80a118da39d47d94089832a2e0a03dc089138e01ec4d9836f1356380c31b8bc113be047631b86431d49039e03489af061220ec7978fdb079e2c6a03dc07b011201a44d78d3f062e3cfc20c846c80f701a44d783690112039c08e89db062e271c40a807900ee01d402b80a100a6029402a81930bfa18044e1868d1eb23cb47c089d30d3218dc03d41938112420a08ec309177e0fe45dc844b082e3f22073c9df0112271c03489af01ce10141918fb918d9039e44d8b6508e239fc4df408986d202244d5836f1366047403489af057e039c4ef89db0186064a048c7cf0121030e1848841107e10145d78e25088607341e78b691052030c0ebc7451721064e03489af057e277c07389db0612047442084051c4a110c2aa83cf11de1ffa08ec069135e1ec44dd8317013e01e403b807500ae014c0528055113612f42388487040226d46368491002216f45dd809281cf0c2411483f9043a307467281d316e2303a044c369011226cc40a8069135e01e403b807500ae014c02a83091f4a427c4688405081a25141e789df136e058c18687450e7e1a3479689b513861af467a83ab0bb6210a044c069135e0c5c04480a38722084c0b2408980d226bc18b80eb072208747d1406981ce31b40f689d701460dc44d5836d136607741b4820500ea01dc02a807900a6015c07389b504aa319c081832301121fbc1178b35080a07a410789db183e210c4e986370326171403440a38146039c63640a3840a01d403b805500f2014c02b80e7136a09743d989d30f62028c04f81d713b609841178255023a0ddc4d98765000e1e3c36989b7063e10346bc8abd0eda3f4c1b381090532138400b411d84e626ac051809f03ae276c130822f1cc207f405082df136e001c4d9831706be0d8c078811d01a610b2139c0a3013e075c4ed8261045e0e0413989bf18ce3d044d98007136d09ce073827284bb039c12e82738b2e31b212ec0a3013e07b44eb820504c226fc41f863710821014117883b04aa028472080111356049407883670b6a0c7c18b85bd025626da0ebc1d713660fe404f83171cc207f4050834506960dec0698127135508a618b83f92065075e12a80a3013e0ca41308e610eca07f4102825503ae271c6d589b707e2270c31e90e083af07b44eb820500ea01dc02a807900a6015c07389b511ca20cc4e189b7045226fc12e89ab03ae034c496425d8f421714081889b189e3872114c55b1ac61c4c67a420589a2277c0f689d70146027c10289b304520dc44d5808b045e09740fe89d4845308144d989df0146027c130822f01170c5c045420593be07b44eb80a3013e0db40038261136e08bc211831f06ce2c4c77e41ed80ea01dc02a807900a6015c07389b5160e26ec2df852c82930c646058b4f03d2094c04c82e90cf1039e15a89b301ce015403c805700ee014c03a81491e72095470489d704e63cb456589db040a07b41144273856a26cc0738811101e09cc3d089db000e337c4db427384e60a9c72c42b5862e039a139c0e703ba275c1b48c0683bb0db418b89b281cf077413989d71ae20ad44ed827313ae039c0fe8e6106e226ac0758bbe856b015402b807500ee01e402981dd1e5a039c0fe8149187e3ce2139c0e703fa398439e82728557270c31e89de84e70da40ee80e703fa0954051809f04ba08bc13986dd0db608a44a88af284e7027c0528df50e61077613989d71f1a09cc4eb82ab03ba2bc2155cb4913b60284052883b03563f6c4e386010d3509ce13980e7054f07f473042738e6e039c368836d06e226cc4d582231a3636f42c68bd90f461fe2115c2c50449039e02a807900ae01dc029807502923ce407389b30456276c56589cb0e6e24bc5e7422b81ce26cc70489d7040b0db402a807900ae01dc02980751c5e3cb41048e6083af027c0508371024d039e02a805700ea01dc03c805301ce3cb40a4822b13b6081479c8c11079e0d14069809f01420da4093837b1355039e10280d3013e0284368873703ae0da4571812701ce26aa115c20f040a034c04f80a1024e26ac1fc8f88841f0da41fc8344840b081476589da840b05241a583cf10521de472c80408293052404f80a51bea2fa20c9c9c721c2064c31b85fd0c02270c2b488a9078107764e389df21c2190c2df89be82db21d42f2414d8f1e0e9a0a4c1dd040a05b41b487370db209541b8836d135626cc1fc8bbf17620c5c1a2879d1a362bd40a4814d0e46) (q (ReplayFast.packedGroup 6 0x38ca10ec035000a37c2102c035195d003e01a800e83f700d45fe41c9806a21620e3c035156906d601a8005154d061e01a800510ed053e002803510e5047e01a800510c5041e01a800510d9021e01a8005010d0406002886081cf0014437405f800a017a053c00510d5026e0028ab680ff00145fb407b800a270203cc005006a21a2028c3631f420d7a01fceeb185500f63bb85370a1500ee0e48101027500e601a80a919aa26f201ac051133e01e44cb8035007e25ec01989771692268c01c836906e225cc18b89d51bb607f45cb8bdf132630fc4cd403980f2265c01a803f12f600cc4bb803d0072097c0fe803f12f600e401d837713aa029c5da403f9692268c03c8997007e01ec4bb403f807e25cc028899f06da00d45a489a300f2265c01e8039000e25fc1308f1305ee23b45cb840d070233bc0e78440807f01444cf898300f2265c01e803f1f4e07f4104899319921b440fd407b800e20844bf4035930600d403d898f007200ec01f809b130e12f425d85a30b4a150c238855b0c6e262c30a8f3300fe1ad40698973037a047a04dc983006a01ec4c78079132e159c2de809b039a199c35980550b6a315c775862b020206d42518307088e12140838dd11846164204dc983006a01ec4c780e70136005a073c56700f2265c3318350813701e44cb8983006a01ec4c78aa30e7e25dc2c685bd0ace42c42a1855501361a742c58b6f1bee3ae204dc5bd0ace01444cf89931692268c01e8039007e315c0738df70b1617f4413825f0dd612e203dc9931692268c03c899700f6261c04d89a7002622b44c5811d8082353a04dc051133e2d244d1807b0022261c01c803f097a150c25d8471007a026c3fc811d12ee053c2fe88270dd63e9c0c389731cfe25ea0a7c051133e00ec2c585930b82034c7d4897281372d244d18079132e1ec43e2883f13361a246734035930601e44cb8039007e1b4439b870508e200d42c6809b0a8612da04dc079132e1cdc3fc4035813601e44cb86d10e6e1c142408e5911da00d410281c712f6053c49041c783fa08140c38977043e01cc0a7c1c7029d00d603c89971cb207f44768b4913463744677897b006a25fa102c1fd042a086c4bb818712f5053e071814f031d061e0288205133d026e03c89970da21cdc382857f0b12160c04d84811cb207f447689831692268c028899f007a061c4bf8aed12f63bec631831b1b7a25dc7d38972830f01e44cb88ed19de061a04dc051133e0da41a6897b06da0dbc4bb809b12e508161b68e68830f01e44cb8e5903fa1cdc47686d11692268c0c38aa31dd607341838efb08961c7c4bd836915da25fa0c3c079132e1b4439b87050b06162472c81fd11da260c028899f007a155c184830712ee36a40398fa71cd2061c660897283f711c439b8708813701e44cb86d10e7e092404d8de3179a163208ec0790e7e265a03dc03b007e169479b8643023901460288987007600fc0fd89a70026262c2ad807a83f701444c38079132e3e344c7803b007e219a08ec84f134d014603c899703f6013c08e820507260142102c9770b7e04740fd8973167e25ec1b58f1283f701e41c48996823b0e0c03c89970e722d1203cc079130e047471d86bd19d6264a08ec99f00f2261c08e89a703bb2f046868194832719dc739411d80f2261c38781dd020604744088571041e25dc6d48193040a0da404c8cb1080a3c0c110898e823b077403c8987023a09744c78221080a07ec190820f1c8e25dc1b4819283f7047403c898703ba09744c78221080a026410e8977070a391c18f81fa84bb198c3b84221807a00fc4b6899b17122cec4c98b29131507ee03c8987020600f440780e5093e16ec4d681fa843b077403c89870e1e09540c9825306da319c4bd411d823a25dc0c9820506da0c5c4bd420f870a2eda102c1dd00f2261c0c98369128a391a0fdcc1f133507764b9811d12ee0dc40c9c03d007200fc130871d17121c6c17b899b13261ec43c787ff1306051e2a184bc823b00f401c803f1712264c38e899b0e8a260c3a186f881cf0dc43b88972816308845ff838b0e8a0884184827b0b9e0fdc57186d51fee037c02740a781a6048c4b940a596e61be4050c48101c901ee03d85a6813f00143008d4f105617742ef82b709ea05ac724407b8c9a18e401181ab131d01e64c1803d007600fc38c8805195501de18e8a1c80d30a6c149815b02a2136c039405187360142002c069135e00145a689d680eb20a45f7884080af154c00b40558c4e217200dc80d0035014e0aa8072800b00144df805303ba271a029c053000a26fc03489af06fe26ec0278055139e09240534053800a26fc0298069135e26ec02a89cf0e76378c7d240558922051a002c069135e0dfc05889b300f6027c050800513b607ec4db8b5b1e823a2a002c005014a271a002c069135e0dfc05889b300aa276c02b8075063e09a4002407580d226bc03d809f01420d847c88e8a80af02c44d9840d083200164db800513bd01563ab8053816226cc03c807700ea015c02980551e5a039c408831f136e001c4ed811d138e24f479c86bf19ea083c4df82690326277c1028359128a198c2dd420f8ab621e44e1411d81ce0c7c4db80b11366001c08e4193890e051c4dd40e780aa015c03a807700f2014c796819313be039c4e380b1136601ec03489af013e) (ReplayFast.packedGroup 6 0x29b242fc0b1140921466d48f0281871ec406141a790a2206c0d3801914d228141b8885994c60c5c4f68a6112962e64075902b13aa41645178dd103d213b40458c6714da379c66a8f191ad202a410e4851803229a40d38a0506e227b440d836910a20f3c6e880eb0906363c0b28c1b1055214640d801914d2069c502831706e240ac4f648339fba29b20d3c1a7103602c45318a4114c20da418b8f8114ce119453286bd18320954194894b021e2e647448373145e0f3c45f8ef710521e1c08041a786d2206c0588a63062e3cfc5368833145e0f8c2068f11155a069c035484f9a7a3c42419c81b062e29841b4894b1f023bdc78c8a671ad2119453288238d7a32cc1f8481b86d200645348a1b06da0dbc50289ed1036286c4118a611482001c5178f4114a220cc5368de716ca303469480a90e1120ce18f840d16b6346c769432d8dde0cb4414482394ca20843f0481b803229a41b789ed06da28147d287ef881a1f860038a2e859b0b3453647d5865208941848d2d0e3e361400b47a388461e8a3d7c101000a230c41383e0818b0c9406245eb82ca17aa3d5cec90986016201ccec90071045e08b83748adb40142b641df8c02353c0ef80b88f531af45c4805b0d610cde23986ec840b335434888271056081427d83368f4b0c5c56143fb87f62f023d1c7d3170639540d9831f1b32325c1b347a186e22f4a3cec23d161e029a3c5c3010fd227723c4c20f0ae11d961bb85550aa6251471247558f5233923a6c30921491d1e3a28309199a3db22ebca0b193a28321efc60907bd05a67bb81688397193435e82ab201a125c64485dd092a175a09fcf7b1885037e36e86db01be2aaa07fc1cb01fe04fa0b6c383081a05b41b0835f07ce179448e83b304a50b366898d0f032a0b323a1c63d108602a460685df033a01623a0c98907911cf61ec825c8e772d24389473982b60f1a392ce9f06b11c4e392850314ed154618f8551026a15a464686211f2a2da47628bdf05261c4a392ccf91c122a243928e1313f22a5c4b185970c863bb45a682ab14211cc602f88ea8e57329c7b5472983d2094a392cb0d03561c9452e80130032156c6e5873d15123bb42cf472597f61f4c3ea81951205109e04a842713a1118636a84610e090f2e71f81ef0c6e2be401183cb1c123c1441d8de70c6e276457f8e06879720ec6f3863707951c8e0bf85e4834715a40d1471d99c21dca389c77302c2138c1d980168adb053c25f43cb826a15a46ac8ec316d21e54149909b0ada1dcc1e58ce11d5d1c3620e874081970e3406547098342016237dc49f1a71003e403830f06221bc40078b528deb0be407388ba8b9b222c0c341498c7a18dc7588de8803305247ee80190b9a286a00cceb302922bfc0d58b4d021e0b4c00c81498292140c53046eb8ffe154c2aa86f5002d05b61c18b5b081a05b45c745cd9c7e298c5a48a6b169a2b2c50241498d0e2d340a48f0502561bac4f685cd167d1bae0118f3514ca2d345028687129604145208a511bce12441554149969a1bac50d8f3507c610340a446eb9c2627b45a68a0506d638fc53182091482012c5a48a6b12962dec6b78c61013622dc13146cd8daa1b5c4068b970df6038c0aa85931a960f1a364c3191b111b1e04c80950cf91ac662281868d3740e480e468d8da238f4383459d82ee1672342cb2310711a0e6ff808e8cef07a4028467580be2362028c32100a1194607281091ed5144e04785131bfd175e2eb84ce8c83237403f463b82ca164a30cc567193d17ae047858e8bb7026404a90368bb3164c2418dd08147204405145d791be06d22dfc1650ace006e127801a8b4f128c358454f82ca090c2a7458981ca0d54068458580da312c1608ae28aef220c05345578ace03ac1bd85c10699151e78e90348a8b155428b42a9901a0aa40b245339766163465480168a5b120c28b452ba03616d2140c281050600d2294c31b15d1146e52e85bd14ed142e0b0872a89f31b5436b80de89e3084c05544e985660b260bc8220826b13a409a85691e92139436f8ebd1f2a0a4c85082c91dfd13a609a802102be025418f842113a10d060208826826b057c09a8f67064e1084731418d95063e1c5454135826a0c9c2b481b9036e17ac0c68ebc826b15a4193809718ca06e42f58ebd09d201bc0af83cd1c1a07c46bf856902be3ff42c981b7037204d41a08364826b15a40af8ffd0b16164c0db81b9184604d41b2418d82be0f1c73184dd123a063403944d180c636dc70644bf8f061e0403f44bb94ea296c7638639002629a2148c29100e512e657a876e896f29945f58a4088db28642ad8a1a885b071c03f440199de110a002c0051c910fde00284f8806b00d4002863a83b700140ed4059806a001402c43f1800a00d478b43c1806a00142784067800a019a0b4c005006a05a21dcc005006a35aa1dbc005118d0ed601a8005076d0ebe00287e0875700d460b43a7800a38aa1cfc005006a1eba1cdc0051e450e6600280350c810e4e01a88b4872300d461d4389800a00d443e4375800a00d41cf435b800a00d45f24359806a3a5a19dc035000a3cc219bc0051f350b8e01a800519090b3e01a80051bd508ee01a823a856b00144e642ab800a00d477742a7806a3a5213dc005123509ce0028ef284c3001420041c3806a00140e1425d800a00d47144221800a))) (q (q (ReplayFast.packedGroup 6 0x2e5c2c68a6714c620a45328eab0f360b221d2c0690c6e0ff41d28a6c87fb313403443898fce1fa43d38b71164618bc0e984470d6a0b6617981b90a7e005a166cc7b024d05be41f8a6c824f29040b7812714d60b6453182cd14ca1af403487b10186286c3148839079e0fa4517830d06662ddc069892d14a10b660618a1b003229a41b6836f140a27b47d281d50c52251468082c2859b01a40618a1b003229a42c682cd06da0dbc50289ed082e3e92166c16f024e29ac53180c3143618a441c8685079e0fa42aa8a2f1d32390c50242c39afa1a12093ca6300d21ec434382c314da20fc1668a650f8a049a166c841034a1af465c869319660e22161c0690f9a1f1c53282c314cd05be0b7875714d5075e18481d682df05bc53380690f62030c50d82c314ca1f3439b8aa314da073441f8637000e28bc03e86b515a6200a161c6c500d21ec40618a1b0d0e001c5178c7120721c54528848f059a20fc42081a505ba0e220b7c6e500d21ec40618a1b12961d2c1fe87c70da62da45358a6d039a20fc31b8007145e104403e86b50bfa20ac1e783dd07b61ebc2238d4709da1fb418387d50e0d01a60618a1b02de01a453582c308361d1c16c8a670f1e1b4c0038a2f1a8e2e943b6898900a60f1c1938aa50e150b6620e82d914ca05bc161841b0e8e28140348a6b0186286c0038a2f086629b442689dd212a1a9469644339bba1b146598f83193a069402c42d982de0b0c20d874700d229ac0618a1b0e6e2a8c3fc87fb0aaa0c1c0398007145e05443a08e588337210416c819a883b01a4535816f0586106c5cb81d3088e1e2c53687f30fea0c043bc874b0186286c0038827145e17f435a8637193a299418f83c51afe35d400b8d530c49106e0348a6b0d0e298c520841b024f049c533441b8186286c0348a6b02de298c0038a2f0586069c20d8ba5083a0a6414985530aaa005c0398151171d10765d28d4714c600643fc87ff05ee0c2450287490412096c36c822f0eda014c1e3832708ce1cd220dc0c3143605bc0348a6b05862dec343894b0ef22f7c414882703a6111c1848a0505cf3cf416442c380d229ac0618a1b0586155467787e085870f3c161877900d220a453542c3879e01a453581a702de030c50d868712961fe43ff8309087a0c0450289dd14da20ac00385fd145e1ad46778637060613b452882c314c608245bd8c3d04410b0e421894b0e6e290453284b71a523b845ce8491100a157c0d0807b0e3101a6034875714c501a60b7806905ce106c16186a50fea111a20dc2e702de030c50d875510721de43c88b7114ce074c35f8447061233dc50242e7803229a40618a1b079e0fa45918a2f0aaa1e9c3ff8309177a2812034c069164618b42aa87a70d6a10f43ff406980d20b0c5b887f51ab50b0e2aa8d770d0a1fdc39040698eaa20e455f8b7080a70a641498069002e135c6b0805284bf0a641498191002e135c6b080531f1d066e3ad875d0d9613cc2908641099905be0618a1b02de29ac0cd85530c7e1f820cdc16f14d6097c06187ff0ef21034656416f82de29b412f840503a21ffc3aa8b7117362afa0b7c25f0826107420d8669145e005c0cd855302de20043aa87f11069066e0618a1b033629aa12fc25f05ce030c50d85530fee1fd400b8d7708221f84535425f85ce101412f86370cd237e212fc4370866030c50d86b70d6a0b0c3f78a6a8187030c43041278d7e298c60c894b14ce0d0460884e9187d030e093876508f60c2406187ff1002097c39f82d1165a299420281d31f062f7c533447b81ea049a1dec3b50f7e11ec42042d186120e2c22140c38716030a163c2b3055e375a12fc3cf1ba220a42aa8c76838b1e1404d41c18dd6074c5ef4127972a29aa091cb3907da179455640f586ee0c5c00c8ddb01ea048c4f6885913aa40ac2ab821b0a8e0f3c0b28483077a20aa091c0f514c20ddc18b8ddb140a290409381fd038237442a380730fd6298c57a82c7042e034c091808e8383006453481a701ea29845028a410096049c0fe825f045e022c0d48a6d1bae0b440878377129613b40e081c5105617f4241810f062e15e4069851c838b0bdc19483cf055e05cc1cd809b0a3235a40da41c189da01c416881fd1296298c11381d9038220a457582af0f39070615886f483530b5c0e041278096006453481a706ee0c5c4a5834517422ed481a83cf145e034c276882910563ea4093877901e21a3c3458b8d1cbe29b42388843107e101475d8dfd073e1c2c531417386ee0c5c4a2844100d606a408840f586ee0c5c50280f51d121fac1a280d302e5048e00c8a6906ee069c0258fa7187e08bc53386df024603c41b2894509c21dd20b9c1fd13da0ddc18b801914d2147452040f586ee281440d8dd1079e27b42ce80d3148213b407a81a70096049c0de805481eb1a1c0d385bd14a229040258127024603d441581730c1a248c0e2459d93da13b43438377034e0064534894b176a07f4520804b1bae20a441582b10b3a08822f5cbb50cee17aa40dc1d50b9636a464041a79036069c1b4801914d20afc536886313da0dc450283170eca0c24058809314c6030c7c087ff0f26299a434c3170126189c3b2885d0d5e21a4218812d0bd705945a885ea90d30c5c049830908860d144a282130bde059401b486383aa172c02a8c811ba22cb46d44861857e) (ReplayFast.packedGroup 6 0xd2e2068f65070e05b418f8569102604d4096836113a2058423590171c260a82190c1f1059a354a0b6c16d0e75031637080c482db0e0c63c8e09063e2d340b681ee857b159c18f8db11d86042214dc6d119bd0a5e7828a3883c7008c54a41a789961314216414981363122092c6e115ad048e13083110579030e11c81e3001a3002042c6d70da213e4469837b0e5501a63378476808b1b54684401986220722005c12314ca01140058b2514d9002e5a48a6b0016299c00c8a1b00d2048c5328045000e28bc41d80850f7602a44208de7080a20845028acb14c61b4439b853312fa042c6978e0c810b01a45308b4914d6069c0918a650032286c0058d6f1296299c1ef845500be23ac07388bb014e2c3c04d8007145e0be40428191010619247b088430d320684410854b140a2b2c7228a6309621b4439b85a50a662942042c1f70c8e06d2005c01914362d245358069024629940228007145e29844a5874b018629b46b78125001620a41ed80e71232097c04282b506b502160918a65008a006450d8b4914d601a40038a2f0186252c0928a611ade29b4005882907b6029c46d8297010a02a4321868914820524410849d1409097e32485b1107d002e0348b490016006450d8a6b024629940038a2f0f8a1b647f587790eda097c5bd8a630e6e33841a5425f8032286c5a48a6b00d2048c5328045000e28bc0618a6d0db21f143bc876d00161dbc12f8a61024a35bc3a5894b01ce0014466829b08160d6a14dc01914362d2453581a7024629940228007145e030c3e28a6d1f5a28141048e5c852f048c532801914362d245358007145e1f1436c8827045320ac3bc83cf0eda1dbc14d8053171d04960918a65169229ac03487c50db22984276860918c2209c53187790e6e1db470a872c8187104c7fc4045969229ac0918a650032286c022822914d901160928297037201a40918a650032286c41d867b018628bc02289c8818701a45a48297032218dc5358019143629844a580c314ce07de03c883e818704940918a650e6e0a5c0dc80c2824b0a5c0c8863700d22d2453581a70032286c530894b14c6001c0928209064229b463088431cba2dec6b780e70be5049600c8a1b169229ac0038a2f024629945028125110e29b2092c01914362d245358069000e28bc53182970372064404b863702462994530894b1076318433d8b7b1ade20fc03f87b103ee0c2439f85051b0233bc09242978c6e01a41908a6d0d02146414b8a63024629940348b4914d6006450d8a611296210c41f82e1000e2dec6308d6f145e039c48c8821140a2b2c3e0429780d20c84340853f052e048c53284a516d50c865a48a6b0032286c003812308f6299214bc069169229ac0918a650032286c33d8229800e11ea092cd47064e0f1c1e2815b053237ea091c2970032286c3f08069034e006450d8a611296048c5368d6f181a08a45318c6116f60fc404d86491ec2239c421840503420c7c34c854b1a5229447af89ed024a12c40258b89199e2812114c12314da01a45308c0d073a08a42b383210c920c7c5b98a671f06307c16ec2dd00b1030e00586d30f1e1be42408483064e030c0aa89c486971c1c3fe830904490c963b68ce10ff90c861148567024629b464e8b6114cd08a60348123148229b45308c0d073a29441928de7184e34a4170870882df02a43d5412383ba01a47ee8bfb1dfa1d2c3d140f587c60c641a583470716089a00cc019064229ac1148a6708ca03d200cc229106629941908a6b024610142068019145d048e1908a6b14ca01a45308c0d1296048c5178ef71ad205bc20e432184520c845334229873e298c1148b5d14d508a61cf8a630d7e0fe411481fd1cae1bba1cfc39f163e29aa220c7831de101ae18b837706462ce4220810b00d5006600c841d94c60e7e42f825501e90c861fc8d8a842b0ddc2c041f794ce0cec41f400b83ee106400541f7801610141908a650dc201a4530894b14da07dc14d821514d621047728b6d0f62192469a876f02ce1de43c7882914c60fc41598aea864b01a45308b6514a108560fb829b00161b842108b69132107de1908a65001610145368a2f03ee298c14b801980d229844a588430c92191c77b816e8017002c64a801914d20854531832114ca2d24535806914c2252c5368eab181a0c9450d867f00223b645b28ee5073e28ba192c06914c230344a58b7b000e35bc51783f10c923b9210ac00b192a0c84370802100d2298453681f7145e0c946bc8d47123a1ec40bf801d0f32030c04a80711b2e08543948c271fa629420fbc1f7052f2d2453541f78dc2001c50d821b0f1e1c2c241903482df3c641f8403d82fe0072005c00b0f6218dc3e3816e80171b84010803d03ee07ac6bc800b0a6e1db43188779145e29ac41486a7079e40cc50d400b8dc2008401e81f103ee0a5c1908a65001606dc1b343219e0e01a45368321080a210442187b11bce3edc61a43218dc200841908d2f049e03c41af84b714d6123c5178d790536107225bc01914d201a454d855900223b642d0448f800e0ddc50d44278366109a23dc887145d10768048fc088371e243b843fd8b8639621d2c4fb09fe397a1c4c31f0cf20b3639183cc824f0e0418f838e81873f8c34a406980d2030c50d86871296049c3bc87e7071229ac16685fd074a1ad455f81cd17be)) (q (ReplayFast.packedGroup 6 0xc8a20dc3030835019e36f806680070c3c001419f9012067a029c12500a5021636a808486a3198c1a845cd80da3d422e4c5d30c6916be2e98680803b174c00e401f8ba6007a275c5d309d5139e2e984e6801717e400545a18bea002a0aec15d001505860b0800a82af055c00544df89be002a2cfc61d00151676310800a8b0717b4005415382a6002a0acc1590015057e0af800a89b3136400545818ce2002a2bfc661001515e632e800a8aeb196c005456f8c36002a2b5c617001515a630a800a89c7138c00545518cda002a26ac4d500151396272800a89bb1374005454f8aea002a2a5c56f00150d2e2b4800a80cf15ac1a540038006019a29bc6d117591486010868c8a330f5c39e43fb88320fea28ac38b10d10a0640786cc8003000414045139bde0cf2285c38118a1141e6ea833c8a0b1d143f1450386e22f2227cc0e51c7100d6000803489e70afc79f44e98606382a268c41519a5021618d8084824f251409344bb871a218a25bc6df0df512962b3854e893b15fc399448f863e19e21a8c56706a104461bb811088f71b442ff446d8ad63a021c2c6d9204d083e1c2820e87871f3442d42d987860a5a09bc137071102362c6808c841f040c107857105b111ae85c803c885b17c400544298bee002a213c7d310910b661248dd906ca203c07284a31fa20b642dd44238bf6002a20ec4911df2369c3de87bf0b990bae081820f0ae21dc45508303048a3b0420e82eb05e6203c07284670eed023639f824904023fc45c3846b101e023220fc5bb0a5e12a220ec103070a0d8a209c6d50dae04221afc35f06ee0dfc095402380463a6a205c02309750ffe01185788797008c1ff43bb80461f7a1cbc023188d0e560119046815b008c05643898046283a1c3c02314e90e0e011895e86af008c546433d80462a4a190c02314950ba601185d085cb008c52d42d380462892166c02313ed0ae60118a86852b008c53f426b80461d22128c58b08e224c20fac275072e013a0f7c34f082a2cf20cfc5dd0bc6067c65e41cb944e180450e41ab8f0a353a02dc49500b61eb209fc13f0e5906562e080e91371052e0a585e0818f1b1c7a1405b80b61f0a044c2130679004e009800b0c6e06546518a5c807b031c211831f002600f404a808906ce10a41748251078a0f341ca817f003d022601e80130132108c1c482ed17f500f601e8c8f1dfa06dc334808881ef33ec3ad8a0d14fa33dc511403d966e0c7c2118367007a204c0fa888704a500f618f842306ce08bc0638013001603dc12981f1007a0f340d981bf1f3a1ec467d87171512047453840f7863e108c0098d2f13a2033c0d5829f078a05fc07b41ab884634bc18f801300da03de00f84271591031e063831f08460d9c0d58d530f2e0ba46ba829f00e201b415c831f08460d9c07b826b0fc6203436a84d1002e1f4c7ce85310ff906ae18f8423018e0d9c0d581f105d20eec4e841ab818e2cdc0ee81bf063e108c1b381ab01ee0bc43638f9c83570c7c21183cd002600f40d9884a81ef094c3e68b6b0e6e3e7429d8d991f2d031e211831f0026031c16683c4818f031c211831f002606ac1768f9d01ee1b1c08485af1af506ae4e8829f00da1792063c423063e004c0d58295018d06ae804803c818f09f40df80c71f3a06ac08587d3002d06ae0d580c71f3a004c0f78fc5039507be3d880f10026002c6518f3714e6072c2ea87610d8a1f3453841cb90560f3c5c287d3035e005a063c31f0026108c19080c7036e06541c0810c8357323c0d58423063e072c0f782d31e8e2742169c0130bca01b40bf8d210f2d07be211831f06ce1f4c5be41cb8356108c18f8013039600f61e2803d0799072e0d582ed181106ae04b81ab036e240c7ce41ab88460c7c1b381ab1f3a36640d98c9683570c7c2118367045e2a3c3d881ab1c1a34bc81c8a888357025c18f8021084e240a0d1c3270e71014e3b780530ed9064e52e90210b3d04d614c841f13090416332837f061210645f3835703260b92011c02316921c4c09a8f351a2e32d40d181ee804704d40828f350356008c00585e916921c4c1e58329039629c44ab86010409072e09a81050356008c2f48b490e260f2c19481cb128e294c7e28204839706ac011800b185e072a0d5c1351c26345c57f81050bd20b4a09ace09160e06ac5a68013026a3c142e4812a835720541c181e31c262d0c0d58687161a2d341694383907606ac3438135174506ae5a1800b03960e1c0d5802307062864236864d0f950e1e50e8383826a3c14003873a8397072c5a18a3e8397072c2818a4283972d241c18c071c262d345008597148e1c4c4a183830d0e04d478289e91c7e291458682d303de008c3a5812b070e068c02881e9001640d42ad860109da072a1cfc01300150cf619e87d081bf203c06f4387862e26742898f6a8497092c181435b83d625ba01bc515006d0d2e3b68aa509b6062c039416d8a0e164a09ac16d0aa20e0c5a0816d063e15a4409835b069604d436b86d10daa2cd458590db070e160c285438782da0c7c2b488130dae1b540b085930c3a3e3a1adc5c912b233fc40f413582da2d24389831f0ad2204c09a835b0dba1b6c0b08387083e414c6e685fd06810e1e18f90fd13a10d6e1a5816d063e15a44098135166a0d6c20288cb03ea1b8c7098dfe86b705b40098d450045) (ReplayFast.packedGroup 6 0x14fc3fc429f857219ac2bf866703c60a3e17281f1985e0c820dbc6d115460cfc0e681b7167234bc0f8822b0e0d07c61248030819f1cdc176401f90720cf414b801f019e251200fc01f052d05f62a98539157e421a00fc839067a007c00b80cf8aa62afc2a3817c803f0734222837702f900760978779063e10341f783bb003a007c2338b8f078a05640678073060e0a2c14786eb002e153c29f85390859033e206831f003e0f145c7846700e21554064829f002e354c2bc84d506ce1abc21685a90541007e1f7803d081a0c7c6778555003e0f340af80cf054215d42a58355085a0bc426a8016819f15541b08367087210ec17880cf0d6900763bc83ef077604bc00e83ef007a0c7c0f88ebf0e8a0c242688b4a83e333bc2aa81f106aa0bc418185bd0d5d0bc618082f10ffd0d566778555081a0c7c16f8367087621742d686b483e333bc2aa83ef007a078c172855b0c9a07c485882ed85ea0ae20f8c52f05a60b341c4836b19de15541f7803d03e21ad40de81cd087610f42ec810d16b507c6677840d063e033c21c8b5b0d5206dc0d7c7371545033e2aa8b910ffe17bc39b87e4803f33bc2aa83e5081a0c7c064829f003e07c40288367087604340db86b481930c0417687fe803f0f9414f830303e21ad421d82de803b04bc3bc83ef0776103418f82cd06ae2e3c1e2801d060e0c0414f8d530c2a0d9c21f81af0542005c1818b14803b103422381d3039a007400f80cf01910bd65f5832081931034221837f06d2111c0e681d3037a176406487ff0aaa01cc14583c905ea007c11783550d4a1fec39b82b906421b14612841f05c9032604c831f16fa0bb41b383c9003e03222ecc389081a0c7c37580170f9e094c1b3832101e23ab2297c40d06ee0f8c5d084430446086c180829f0d9114862a985790d69119e0af857f078e20442d043fb825e01041ab83830ef21ec4011873715461fec3fc8191060e155419d807302ce12fa1a6c745061207345c8871e85e7119c76742758e9a1d14184845b009e2d2c17882748303203c36a86d703ba0fec6868253069904be09781e3073e06042ad85ec83030d5c0c082f315f60ae224ecc5f21ee39021a6c04306cd0bce0978f0703c507d64be85810a6507ae18481f511e9069e3a283f282b71d144018b4b0ff60bcc17683c9078a05644078bd90a0904be41d85f7052a0e1c3bc8b4902b60a5c0978023034e07ac3a28c270256186417241a7867a069c41d812b101e2034042834d0c2d07ae1e5883b067a069c095831b12420ddc6ed41a7816205f600382d2825f1b444768737079604bc25283090a0a0fcc071817d1a4e2a7a0bec73707e61b445d9896509f2005a097ce59052e20ec097821b025504be39b83cb11da0a5c41d812b011e04ba0adc5f7052a1de40d386d111da1cdc72c8cef07960fa40a8cbb30c7e05440ad853282a3396439b817d03d62f5c03981510791056e04a815b06b60f221f4c8ed0e6e0f2c6778e590e6e1b4420685db0a420d6c1e4815b02aa163481b807316d614bc2c241a78bee0a541c3835705720fa40d38ce905c908de3628c1f092e08dc06141a7834e0ae21f9c6d71a29069e1a58c1f045e103418f81a719bd0fa615c8e2d070d0f2e36a84810e09069e209836683030fcc40485f7052a0e1c1ab83830ef2060424e85d917320b4c18783111ebe102c1e58837067a1e0c30081a6879717dc14a83f3030217647af840b07d233bc01e81e311da008c1e545d986160a5c186838105a63a240758dd11b1e120c31d449d830217dc14a83f306160d2c24e8297061a0e041698e8901d6176224ec39f03c60d2c0c083f31ebe10342f9418187e60c2c2fb82950ef206042cf82bb052e222418682d283030fcc2fb82950ef2060414b830d07020b4c24e80850552327a0c0c5fd07e620241ab838317320b4c18783111ebe102c0c08929067a1e0c0d34181969206042fb8295070e00f42e481e311da008c65d45f98c7a08121f9c5f7052a1de42fc83f3069b0ddc058849d055219cc30d8c9f05520ddc28682e906990fce1bb830b0ef218744068ddb02ca0fcc2a3461d8616185a30dcc5d1e76194230bc3771bb6151c24185930b16143430c82e88bf317e419e85f7052a0e1c1ab82d3061a0a5c01e81e30c36185c300834b00c63e3c2d088ed0c6e327415c46178c3617e4169830d052e00f40f185f7052a0e1c1ab86170696018c7c785a111da18dc011883e80c70d2c75a85930902018c0b0461b8bf20b4c1868297007a17dc14a83570bfa0b4c186829706160e1c3bc8617057710342cf859d19de3e3c03983c505760a3c02281608c2f078c188830f067a1e0c40483830c7a069e30b81a70bb9185e350833c8bf31de46aa85f9052d185620683c505be24242218d531ff517fe2c08551002d17ee1b582cc8bf30c3457782d28bef1b945a483ba8beb10b4859800a8be70c7c1c3835705ca33a415c8cdf0dba1b6c0b089d10d8e16822f8c23b014d17b60ee82e486f712845b540df8dba1b6c18b837b11a6376406f45138a2627e2182c6c50f6a2c62151c745060a05f43fd82a3043e4062151c2ed054517a655284b68bcb0e7c15f90b914462d2451381dd143a24ec50c807703bd109e20c842683bf156c0ef87811a9d174e194836f05b2001c4fc40df8da2037a2e8c6dd049e2e4a177cc6705de))))) (q (q (q (ReplayFast.packedGroup 6 0x7547818cf1083636a2356c40d052d1a96081834f083501ee02f807f11d6071c2a68473091612d2026c69319662dec248836d0aba157c5c488090d2a0fc40a7837500f61884432836f00991a5632b8843034234a2348c2610f51115e5ac869316f63aac003864d0d423d1403f83f1059e071c22b8ca4875f15742af83ae8c430f746b2882a875f017c03f88d9038e11dc310436d8d2632cc5bd880b16b23314188826107e2168c3d483af04120db4417468f96921794186803d14651a360ac824597be058202bc30906fe17341388b69048a015c3ff468b87aa20b2344c4890862129c0728c350a9e2b0a342c5750a9616d22e3c3e70b8d1a0e184837f0b9a0232340cb49152e2a0c5098acb152119ee09484468aef082435f802d0de231fc19a847507a615dc3b446478c8e1ee441f467994a629c453c8c2f148519de33b8a228b9b073420b84488b8f18fc223457386fe083c2e342c182b20d4a0b9c2c10ae605ca296c6d30a5a138c2e642ef85de1ca4633438f928a0e3a33bc36f13e919c610188568cdf152c2ff866a8cdb086402c466b89ce16840af80168cd3184421642118ea204da103c31706f22302015c54b00560bbc2ff402d8d7e1dfc10386ee8057319c081822f042216ea014c02d005200ac7be893a8ccb28645908ac08cc328645108b2116ee285a32ec6db04ed196e0af857f0b410b760d282dc8c83152c2ba85b2817b09840da80bd11be36420f2c1e5047118ee00c83308c6b082473346318afe005a161c54f0585030e0618c1e8c5f180c52f462d94b2330c5244019861e0062314cc2f14a5189627c858c8c43080c378461f82921a6230ec08715f9186677385f48c2b1b7c26d876c8bef1374005816182c2057c5b445f382b217642c9858b01d20ba22f6ca17143230bc51041898aea0d2c774842c82ff0d2c0c4817f0bb2164a2edcac1107e18f452945d98016396c2d045c58c7218f452f446396763d1452943ff85d20ffc2c784631609090626e800a8147159c7f940518ace0594051824100a116de26c808e815b08bc60f80ac8b5b008c65c82b88b5307542e580548b07069465f457d849e01422bdccc500b103e672089b101f2317a275c10111f1139e271842c80df008469a8adf00de139a230c6d51e9e1184037876309d510de0e984371d9915c63af875b0f72133229fc31b0afa023a29cc80f0dc21b7c30f4533902215f40b241b3801610b40d98cd08a5f014c556416182b210c469a81608863139436f876c86fb1e1c10586ee82c71cfc1848fa51eda058c2c6837d0cce10c20c7c48909ba3b74005842d0366063a296c293214218fc2c18352870b17141c241a3802a1b64092876d09c6139426e863f002e33bc0d144898db21f64244438586062d520c1c83f03061a4207ec0fd114a16d20c7c0170af60e1206ec159115e063c2a780dd09ca002a28fcb97039e0f9c222448d82a61682244c4e30ed911a626a842c88cf138c2bc842c887f0f941f38924807318f430080388877137421644318b8a159c2da43fb86520db409b43cd807a28ea1b0d0fd06c1092e2db83670b72092c2b8436198d20d821ddc6d10e6a11a461a8eb90a3d0cfe33185bd1856162c6208b9f159e324a161c1610b41088e1e58198836f005c2c68eb8825f1ca438540cf8da21cdc299401f89522e7c022859104463e2a00ec12f0ef206dc00e86291dd60eec183801f1ea60b0c06781af8c56189c2a385670b7a16d410d8115093606bc76a40cf825e007477583070c520eec2b4877905ca156c15f81e30c9a033c19f82c4858704bc00e8eeb064215a40db8779159a154c1e681e31a320ae429e83fb0437159c244401f825e007431483bb0c56189c2a382d3067a10341aa401d836e04bc3bc8549003a0b0c10d8415128a10c421b855318261ffc1dd85390a5a007a10dc12f0ef225a410d43fb985e0b9210dc12f058607340db8779077606bc10d85bd18ae1abc62085530951086e1fd812f058607340db8549003a0a5c10d80170602110c14f837705a5086e1fd8779025e0eec16181cd035e06dc2a4801d052e026414f82d306ee188c16887eb0e52086c341836487f704bc0db83fb0d5e16f419f43fb8ef204bc1dd82c3039a06bc0db85530d5a0cfc62084a918ad0b0e0db812f0a9200743bc86b3058616f41dd833f0d6a154c4a28555088e0c0400f42c59006361435582c487f315ac2b7807287df013c0d8807281ab013c06a43cd825e154c3bc87cf0eaa1fe439b83ba867f0b940db812f0ef20afc0f1833f079a0fe43b28dd10776189c476848306421ad415c82a9039a164c61790490b410f3619f8297025e0b4c1e68629053d0f36169833f052e1de409783cd0d0a0a7a1e6c969200d0cfe0db812f19de0f94313848d00390a7e003833c836f04bc3bc81b707760a7c41c8ce50d3e1a743aa83070a7e0b164a28446853f2c8c3168830836f04bc3ab812f057e04bc19e81b70e6e0ae414f841506023d4c3bc82c507de0bc2162c33d036e1cdc15c829f067e04bc20a83011ea61de410a83cd0d3e10542b38eeb058a01145678b80867f078c1fd832106ae1b145bb82e4853f0c8409786690606078c172829f002e30bc2bc429f985e15fa0dbc779025e0cfc4a2833d036e0a7c00b83011ea6200c1f7c7650d3a0f36169801d06ab001c14b433f8aa6) (q (ReplayFast.packedGroup 6 0x1e4c5ef840f05320b02142d011141a1ba423986470ae2133414287bb15b508767f78d3283330d2c3bc80410db21f14218819883932d240958043069600b45088d1d147607241268ded100e197c2388ccb0d6e034c5ef859d0b2507265a48a3b12c61de435b8a8f0efa0edc5268f7703472d244b1801911723d7c4fc804b1bae0ac41314069804a04ac021802d0e1e07245bd81a3104e20a40bc806900520adc164807f01ce0ad448988bb1406082456582631cba097c025821c856f318479e8a06856b20a4413817916f60b2403f80a70c863b8400c82b50dde1c9419a42b5984e2d9417082030756331415a42af86560eac40540699052209c0bc8b7b005201a450182091e7a19d469940699052209c5bd80691bda1bb4503880518c22d946138cc505c20ad2034c17909fa0b24053864311aa370c03441a396f61c3c3bc80410f0a1f140d18a3121d627fc5d48cd501ad07265a480250256010c016870f1a3a2974810883f0152210c0e4824d100a1afc6628b5f0c3907265a487b11476258c3bc81a3151e1df43dc83b7101215ea012c043069600b42b480250aea16f42d985b502ef1abc2a486b3094615540e98485093616520acc1a3002a1f6c2bf866a804b00940e4882716f6001c014868702ee20a436b83cf05921aec27684751e7a40444ff87c51fd601cc0ac8b8e83931de402087c50d1105de5bd8007077228045248a2b04123cf43e28c3d0346088463d4025969200a46d48a111a3a29347bb8025056e27e42898dd71b9e05dc1378ded1c62072423a82af014d0ade2b486e082ef375c15883a502ed00965a485690dc200944fc8c5500960b5a0c1cd4f0c021de40c141478ab619345608b5f198a02a430e406f8e7e1de402087c51ed9010e046802d00862a0c0378b4914122a044a9870f000e209c51986010c0a181c5378829079e0f6c52280e7013601fc45d88991f7e02cc52a801106a2051c4f8804b0a060cbc131414783aa34b41c240b38ab6051c2c18f4480df2d2454080410db21de43e2800714661db426086a11fd600543a589530e1e01bc53786010c7a32ec0fc8b3b0bc202a4002819d08561872037cb49150201043a5870f1dd629143668a550b7a0d441818cdb002d010e5a4802d00862a5c4b38a1304121a845bd8f3d01ce029c45d88d500de33dc41386f31a9e34cc13188070bfa11c453c804b199627ec0698faa80df2d2454b8a1315962a4436c87c50ef21db42608f3d16f6259c35080e7117608241318a4f00073cf45bd86a102022254053800704123ddc02580190006332c198823b104a3672021c02d008602cc38788270bfa18040038e6b10520ee41e780c5140e27fc50687c50e1e28043668011140616f41a8806f045a16cc2da86af0946436c2aa84850b2908b682b8302818b209c3038e6b0c0a2dec06b40b39692010c0168a111a3a093437988070cbe1afc36186c1199638c41168b4914220314059422d969211d452640c59692284415283d117e608b451d822f018a05947b140b3969205d44b180e700fe22cc46281c707c202cc70783b110820b6c143425b80ba13fc28084f50de23df440286c30d8236742f18893016607220b5c7870d421e1406bc0e71176029c46a88ab0019010e3bc802d0e1e00a402186a100821dec3c38785000e039c05388ab1176233448c88d5001a035c503863d1676097c5b1400d8412397417c825b047a003400186c31bae11dc37840d78f8a1b6438789ff14020c7c2068053002a1b343b68b8f1f1e1bac50184d708720d82021cb490052347402180d7025629dc31e816f1675035e5a48a110e1e0adc5268da901ae05dc3bf82b10d9a375c36740d79692009419c833502d605c440485df0a06193436740259692034c06b802513f10ade5a48a1109fe13ec27a86f1100a17745268da90c9a397c367417796920e9c07380a70d7e22ec1318a4d1eee012c00c83b70aee202a021cb491a3a284401487790a0205dc15b812b14ee28ec1db863d19762cec404831101521ec42758a8f074e1b640928053002a0ac43b68f8f04b6135c26d822f002e010c2cc44eb8c7a191c3a782ce856f2d240bb85010d0e29347bb861309d623dc15b863a82ef05dc0bc833889d713ac309448d8afe1232163c1d30b8d091631e8cd481b7012c06d41478d9a0cec560402d811a2d245148a1f1276289c4fe81470256287466c8c61063e103416388271052353c30583cf07360f1c0168159048a288a163cb49144e1de402086d90f8a068c02981cb190e2e3a0a3cb4913fa287c49d8a270e1e1a1c0a38827105217f40bc8a171b520b1c36b86e113ca1b743798dd708ea0abc11046e1870207542e58cf10a4203fc00b46dd82f20acc37483f71cbd1b5e0bc86ef17e20acc11042c79692285c0bc86871276289c30286d714323c0c4f2804b058e036a36bc6cd1e8a2b0401687b904ba0e6a0ddc301002d051e5a489fd143e289c387877900821dec36c87c5142e36a40a385970d9a1a220dbc15d0375051e50b8a19002216f41a88f03022a06dc4f28017090e012c0a390b081b7026c053889911063efc06d46cd8ab63d145608cc51e9a0b8430e46cb9ebe27c214fcb49053d02361bf808c8a63213c5c7424993de3d7c518408d97ba013c1248be10119143e39f87cd0612143c4008531108d1ade3e281a28837) (ReplayFast.packedGroup 6 0xd640b48dce834b1e14373807f1b9e0d620c4c007146a255c60c8189014d068e2de8bdf0c56074c1f3822d0d6506260a289570312202c0cfc671047506264ab80191eee05a60fe805682c32bac10184c90f3630640b08311065601ec303882c82c32bec6b385f0808716f418f84d1008505163a685a919dd048e0268041028a159c2de8123104e17f41284145809a01040128cfb0d0e048c413825915d62fc441482b30592051451483b915210516659866502d60ee452c4123809a00944ab8a21150a1a1c1dc40f78ace15a42ba866900b903be2de8c5705fa0c0a06ecb490d7a258c08f8187122200644058f990476080c0778aea80bb16f4320404d96920094513800316921a1c12a8a890d7a2a5c349804d01ba2d242de8a4d03122d243a58a890d7a32cc349805d15d61bc47bb877909fe036c0c8865302460364421826d04ce102416f8a3a81b72d244b1811f030e244400c80da80bb2d243a58a890d7a258c0fe82030246041c0c380f7112a08ec02e847517e2202c67a819f09ea1bb2091cb490612194c42182eb06fe015c20281198f261f7207bcb490416080c54486bd12c6047c0c3891104761e344058337003103765a4868704aa2a2435e8a970d2601345a48a5d0e962a2435e8cb30d2609542f38a4d0d2a047c0c38911161e1ac40f2820304de1bc427f80db9f321e32062cb4914ba19342ad90b6809b2d245448a9712c641845478145107e21042438637034a09ec46f804d14ba146c62b404d9966061c5878ac1046e048a001c0db01ee037401280031516284c4298779000e28f412c874b018a013452f80110b7a05a2062c34b0ad2196c13580d8809b082435e89351e7a2dec2ad86a1101601fc08c89130c961f0a001c0dd01b603dc0128002805b1af402683af06d9000e5bd82590d0e000c06286bd19663aac0b0826b01b21de45ef882715d620a40b3822104060cac01680a682c316f45bd8191039a199c1f886b30d4215a206ccb690ff21fec2a981ba818b000c2de8259141603140c4400384b21a1c06c86bd0006280c0268a008007096406c8eab0d7a32cc003874b0412214c3bc81a3002228b41358a3f1eee000c2b48160800708245bd86a100fe026c46e88b7099e000c13141a390a61de412c80070d0e05ac1a5856904d6068c0b0c65b02c22da42d087fb0af206ea0d1c6bd03370134515416b8d7a156c405831108ad03665bd8007141628d452b82091e7a3974062834b0ad2196c5b48a471eee30f415a809b014e1de445b88830032049421882f9199602bc6eb80d8818b05ac06241898ad206220ccc66d1e89036e06e8a29004a28844fe88971d5603dc0cc85bd0ace04545b489fd12761a1c012826b1b52285c3a98f0313ca036c0b38bdf0ece01ca0ccc025144228a458e8a1913fa32cc34986871b52285c2488c2f0d2a15a40bdc3b50dc2279207bc0dd004a1a1c07b804119f633dc49b83b9141903de02080251452288451189fd1b723e1c41f80f7046a08cc498898110522b6c42083a1078105a608a8b69024a13a41358906823b2d245478a8910a61df458b8963028a113c0d1800e82331af45bb87ad001d03765a4802515121af454b8a11144e093408c8b49144e28445448d1d162e13fc3a580dd147611c43bc8963076e04742b385bd1ebe04545b4812509d2095c1d9411d9692202454486bd196628444b18a5d1dda2934652816881bb2d244b180dd1c220e9a08ccb4915121af454b8cb30d26418441f8841034a383c02c4029969228ec4b181a304b60eda012c02521722d24012839f00522a0408c811d14dd046601290b9169200a454080250bca01045a48a81037e1a9c51940fb96920662014c0fb005204640124029804a03ec34380290bc904661cf90b90082353c443817a8053001c01483b9217206fc51b40fb804a179407d81190a1d066667a83cc82b31f347d64119969242e432f839f037e28ec7138b4904d2297207dcb49004a020685c85e5142202041e680dd87a62ef2040cb49217200f45a4896321722a3c32f824d0efa1dfc05388d50202221407388bb0bca347450886f1073e28ec131830d19ea332c7278fed0ed1010e1818c56805b08ec4054025969200b40218025152e020453c8a4f000e35bc51e80fb16922a5c5418b7b12ce284c34082091e7a039c45d826300d22152040cb49004a259c5418a97008600b43438569000e0ee45bd8a3d152202042328779142620a4173882681031f142448431002a049431882c2804b023401240698d6e1e4c5ef8cef0b3a073c06e4025808600b40128a0900d204ac5198b49150202745378953104e17f4304860b10520f6c07388bb023229141588a7d00f202040ac82f9065e375c365407996922a0441483db104e182c30489530c8e07dc03c819b1e5905667b085030d9504664a98101110a039c45d807f14de295480980a905f205641d5855f03fe166c06c826302322de46eb839082b333145af8f2c813b1de435b804080d32d245048a8112a60d2c3438569148a001c5198069104e20a41e783db07ba0b241fb84fd1cbe27c40ea85490a4234b431840698ef205640204025804a04ac021802d00d207240cc88270bfa20a41ee83db069600a415b80e7014e017c11088b311aa238c10e82850de61bbc238880701390a16104820318b20a14158c6b70cde))) (q (ReplayFast.packedGroup 6 0x1262068b3702162da4024407b881a0c2c12c86bd014e039c04d8019123211341468a130d02082449a844d00f606d42498b8916ce08bc3d883671af2042203dc74b0322020c5b487c31af206340848e64805b001c35e8133004a09640018eab19661a4c0168d6f1046029c073805f020201fc3248f6111062c3c46d88b311c620fc4218c9d05121ec420281a1033a01ec2cb80bf01ae03740828e79015e08e40208b89126211642568498820b158430084cf0bc102be2b385971086101473c868d01de08e46778b89078e116440780af10e1037651b80dd13fd035e4048ccb01ae1da206ec37f032e113426780dd0c02178206ecb490612046421840bf8006009412c86bd0266001c7558cb30d2600b46b788230c923d8442181a100f6029c587880b0032036c05f825503ca2e24245861e817f0c2c2b38843080a096405f80dd0d1a2714077c59f0f2617da06ec04119ee175a06dc6010e8502fe05380190616316473b8f770722279a03dcc9d10861eac34c860102920d2c6948a5900f628b2016c6931d56001c35e8133077228c4539802d0ace02fc310880b1046039c03f819111662da41448249081a035c503804986fe04d40cb8049002d035e10481e7162e373c22981c6817f001c51886bd026602fc1ee86a110561a342fe83b30cdd02fe0038a31081a0c2c3498eab1046029c0738191003222ec5b4844d05f235e40848b3706ce18d4503402d8d7a00b45294081801e0034001802504b228a450e807701023bdc3058a15068220ac1e782450d1a2e3a03bc6bd19663aac50e813300ee286466a88230177017c7b08695153102d627184228103287451486bd0266208c3248d69107e28545908b491d560e6c41585fd039619bc34683b2801b003c0128a8b004a000c510808114e202ec4ab8c6116f635bc05388d500fe223c04d8915116e229c0808007146a165c0068a0b017e0dfc2068f5f032e27cc59b844d01e2159405a88d702420f3c0de8f10817f18f465d8edb0ac6180405487c10a4616c40a540bb804a000c510808114e2159c4ab800718c235bc5bd8a35013601fc05389150176282c05f80d710161aec67d83590d1a02bc31b842309ba3e3a057c83f1dca1ec405784e50eee108c14c85fe81af255c00c844d06fe10340cb40bf8c7a3b6c300825f05c502ee6308b7b1ade035a040c95714e2407c52b8cd518c22dec0548029101233545bd8c6100fe0eac10183310ab62014073891901520ebc15a8c3f04be20941534029998a2072007cb49000600945138a89152e003c014808116922a241bf82df16b608bc7c382bd20c102065a48a3b16922a2435e8cb30d2629dc6b480871166041c2b3808110123e642cb825501861d2c06d8e790f520a1c243845918be15944fc80b5017e02ec46b812107620f3c0de84051e21036e2b080dc81872d245448cb3030e2c3c08f88e3151e418471680c281032d2454486bd19ea28ec1bf840d032e308416f8b5b045e042c7c380170f624184024c4b708e2416c552402996922a5c3498a7714ba33a45b28a8f005215642ad855d0abe012451d807b8d1a1eac2fe804d84823e3a024cb490d261af465989631ad2070c0fd820315d61bc427f80da80531af44058b5906220122007cb49152e009454480030d261af46598a77144e258c5088d1d049a04ac82086ff0ef213fc1db8809061e0c440248567023a003c3468f8f0b3e17da007cb4912c613fc1db8311101218f459d82cf08a200a4007404996922a5c4b18a5d032633141304003800600942f2804d03ba01ec85c804100921af41cf8687000e096457589310102202c2ad8a59147e28b40b0814513d502065a48203041642e4020839f06220cac41688450c0e01fc0e3833708d628aa03dd0b9008201245a4800710a611ac4ff404d800600942f280490d7a01345a490b9073e03ec2ad810514b901365a48081000501265a48a89000e11ac51a402d805a1884404836c805b3aac5bd802c8007013400180250612048c0c48049145201ec1a58569149e03dc52f8007147a32e432d868d0f62069203dc049145206240918003009a259c35e8007147a05144fd80ef14be00442de81a3149e30640b4837d00f505a64fd8169105d01ee35e8687014e05ac5ac880b0622006403d84730916131c22e416b9012067a077c6bd04aa156c5ac8b0104321ea42488a4e80930624091800306120134343802504b203bc1a5856901ee012400381bf0d7a066c51640498d7a04cc659869306121a1c50b8a19092232e45c486950f6208bc411837502ce01245ef87ff0aaa154c039837f128a08fc22140ef8d7a04cc6598309044205c4350816b07e200440c88f610ca62da44218405034205d407781a303831ffc3758555053233bc5d240ef8b7a3e944f3812106fe03bc069819708be16420bac309145a0dfc09a81c1089105c611086bd1966285c50a8c2f028a286400889e5034605c411983f082e316f4303882b079e05d40b8822d0a5508ce184819116d204d43754221839208761ec881883933c6435e8cb31d560fc412e89388313048c0018309009a00945108007031228d41a58569037f196c3468b69034b16840058cd70af213743cf4189809a00945458a210246000c0038a35028a27cc3508b7b12ae1d2c52386cd14ae00442de81a303120694413860500fe) (q (ReplayFast.packedGroup 6 0x18040b7415580061d141848155145228740cf8a19184e1ec46dc86d30f1e0c920cfc155144228a42b38a1d0c6624ec0018745025a285477b8c0d1ad225e40da819f014b0294511419f88820f7c04d41558612000c3a281551c46035c0cf8121193a20fc08087b10f1e1be43fe84710a8602d40a584b4833f055471180030ace02fc184874506fe04b4277819f09020a3424e804f080a25140f0827916761544381835d0b76107c692419f81ae1d1412a86f902021b146b489790185062e22a807e82ab000c0cf81a3032e04b4206837f06121d1402782e904f20bfc0f081e906b605940c586fd09061204677850502aa0f220c5c7450b22062c5cb849b17da1c120d1c31f081a0dfc3a2851f07e60f2c0b288d301c22fb4068870502aa120c28241978e8a1b4c3c786f907e60f2c241850502aa3e3a096c31f081a0dfc3a285671ebe065c610812d16e60f2c6ba8b9707ce3c4469e83c8833f0c243a28007146a28c451e8c0d001628dc369878f0df20fcc1e5848302ca141407184f916d20c92005cf83193a0b7460f400380060afc0054177881a07542d4838117f1010e021840d02be127c146406f87923ad4615405f80be012202ec30906fe25147a9827106ca110c2e6810d1f25000e001805c802b10346374003800600540f1874b000605dc037870f028e0b92037c00b00060b4c073819b052e0f54414829501ce01bc4d48388833715a4026417780060ae417281770c9a066a0ceceeb060e0f9433d419b80060b942ad82f483270a3c15c41778006039c00582d30ad201341aa4015802a017600182d30706002c343805d0529017e2de85690aea19040bb868480bb039c1dc8356802b017c00585bd00060b4c0c982970346017436c87c50029017602e81938d4e039a02fc00b0b7a000c16980e70ef2017c36c87c5000e0a5c00ac01500a63fac18186eb171e3bac21e86b280bf002c00182d301ce001c02ec05d052d002e001838701ce002c1cf860121720074413400b8006017c172840b03c60e1c14a800b030e0a5c073829505a60b940c6807b06ae02345658388831b039c3bc801d013a1b643e286010ab63adc3b6400b85a6039c15c8025001601ec0c4cce906ad01ee4138d4f0bfa0132005c0e7003a0e0c6b7840d001500361a5807a80171dec1ce8ee502ca0034005415f863e2cdc2688c68801b18f460680a90019017e0018387052a017c15c818d003a0d5c0c48003052a0b4c0738ce71a9e17f461f856703fa08241c4873f03d6091c12185ff0b4210b4161815f11c106260018188831b000c14a805f05720e1c073818d00f2353c1c380e70c021f1436c8228831b000c14a805f0572062614b8187811a04aa0c1cb490a2505d65a485c882e32d24235416b9692174a0b4cb490395004e5a48012807b2d2401e41619692146a0a5cb491dd9011e5a4804680c32d2403041499692141a0a2cb491b7d04d65a487dc82472d2432f41219692408208ecb49208104665a4906082132d2485b41079692401a082cb4912c504065a48a8e81cf2d2419e40dd969227e206bcb49151102fe5a48a76816b2d2452640af9692297204fcb490805020e5a48a8080bf2d242b381e3070e0cf4387805f003a0d5c0118d4f0d7a339c2fe8c9d0c6e10b4260875880bf2d242b38387067a009403c80831a9d003631e88430f0a1e1c300805f001a238c0da819d020a1d0a041cb49067a1de41c386010e1e20ac1e7840d063e3d7c5c78d47078a34f414c8f1104a60d9c7e9810916d217a400b40798ace002c346863f0aa202d2012cb4905a60d5419e400d8f0e0712001c003001a42e40128cfb0d1e01e41cf8cfd14a902065a48a811a9e29ba03cc1dd0019016e1a58569085900365a480031502287c003805b001a29542ad8a830c9a009453d883f0f7a1efc7a2857b14a900365a4805b00062a045418025001a2b1467d8a7d008220fc41385d50eb100365a4800d00062a040128a1f000e28cc02ec1a30b7a159c08a8b69024a068c2de8567022a13a406c813504d5016e0068003004a287c0248b490ad22a045418007146640bc026c34b0d1a0132024c5690b7a01742ba86b30d5e15240e98553173e12a47c58594801b2d240018a6f15022a0c0128a7b143e254c006901314aa309c81187b3000e28cc4218ee5080a0594005855b013d002e077868d19de0d4c1e38293064e01cc272859d00150036001800d14dd003e31e8182801b2d240018a811506009453d8a1f12a635bc0068d4f03f238b400284fb120100365a480031502009450f80071466159c03d8b4915022a0c5628a7d008220fc324807880072d240128003001a0e7c0078a8914e200b630090b90681003e5a48003001a0e7c2f290b9004a096400786bd01f6156c0ee8a5c801f01046a783b914e500365a48003004a003c00686bd04b204cc0408007005a29e451e8d6f18c201fc0248a5f00b636fc377882904060aba02dc0e71232029c35e874b00b615642ad807b8d1a03bc7c7405b90162c0402d8018809331846b78007147a1af409982590ace01ec04180af1426103418f804917aa2a4411787b71f0d02be35e82091269020e5a486bd101604cc6b78c6100be238c07388b3014e235403f8007010636fc5488dbb0dde353c229847704060c1465040838d7a202c2b38883147a1d2c14480d71426) (ReplayFast.packedGroup 6 0x209c41583d912f2076a024c009009204fc2f68a28827f006c0628007019f28d45168c2f1455012603180030ace16f42c5890d173e0cfc62b401b8192388a004c0030092042c00482d30006012400d85fd01ce0a5c1ea814d003a20b200dc04900c604fc0678003003615fc39b86d1029a05ec0e684170a6e1acc1278e4b045612042c384f915c504fe00180490e6e018c09f856f172e2a8a09fc0490b1a000c39b86d100c632a400b80030e6e1b442a98bb30af21cbc48b813f0e5a093c21484a102ae16141128ae280130124004810b0005006e39b801b0a9d042e1a5829a8013056c02480630012033c00187370da2042c4f2868313fa0d2c50b8537045e093c3d08fa71c960bdc0fe848104ee2b8c07186250e59042e0ae80028013018c02480cf021600220bdc56911da1b4428281d30a420c241a5873702fe1684216844702a60bcc75040098006002406e80b50ad20d2c39b86d10d0614dc70b822f049e3e9c3d08e4b03fa0bdc2408ae303a6038c0ab858901a100262b4834b0e6e07542a4800908da3374290857f1cb2129c0f48da28217000c0678007021505762b4834b0e6e1524004857f1545042e51585690e6e1b4434189ff0a6e36a4117824f0dc2392c4f384710f423e9c72f82f703fa150c72c8ae310021de40e987b100e9033e00187370da22ecc2ba80cf128a07d40e6810b1a5e06da0a6c737029a1e3c76f83fc82b7388c0648a2880cb1d1418485cd00c9052e0038a3513fe04e62198a36809b035c05a80af023231c4080404980c6000c02680250006018c02680490ad21a1c09c81051c4618cc06b80b5015e13bc0a5896d0202057470b8da91c221b8406e804b05562b7466484bd0caa13dc398854c8193001c51e404d8ad201340ad80c88273018c024856900061a1c09c8da90192066c5148a21142a286450b89fd12f2338c248869502f5066e0038a3d0336062a064cda9034215a41a5865b002e0c0416386e1081a0c7c5cb81bd0aaa120c06483bf0b2506f667780730516123a0d0c5690696154c2bc8abf085a2e5c26a817c833715a41a5868703361e3c23381a10b961524236858f0afe16ac07041a1800e28d45158a2d13fe279c67184910d2a012c1de413980c604e4001415b8612075c677815b172e074c29085c68317001c51a8a2b145a243c6388a3682bb1d140eb856906961b4c032848d0a0904e6184874503ae15a41bf80d103aa074c1f740d18a42251422440658f1e0362031c0d10006018c53c8139011a04ac0de8a73129e02fc50e87370da21c3c52186a108aa05440598a5300ca2ecc2d38d81090211820a8c4bf196e01fa032c5670da20194518413981a2018c001808d025606f40ae8a3081a3034471181510c7a000c03187370da220fc3d8808d027202bc6a884ae827336a470b80b511da1cdc3688bb310b62dac71b84870b0a01cc7c28bcf08e2332406e85c1039e03a4452813882a303440318003011a04ac0de815d09dd03460c5800300c61cdc36888ed037a0344677815d1a9e1de41f483cb02a23962013c6010c7a00e441f80a91d92130c013861d03ee08120aec34b02ba0fa45cb859d0be5057639b86d103ea1502068c00300c6062c0de812b0e6e41344ff8cd9127e28ac6b78a3707be11540b7809b116e03448758a2d0a6e07dc42180a9045e3d840d082ad1ae61a62068c7370b7e1b440678daf03ea042c2c080e51a5e16d4725815d0b0e03420dec14d1312394a0c5c08d00c5055621989e2829f152c59b815f025a0a342098cef09be127c23f846e825b10347af8530823b09747c14063823a000c169812d02560a5c15c838703c6018c172840b008a0622031c297057207141ab801d052e0e1c0738d4f0ace000c7c1840500c501163c786d3107e0114421412d85720e1c0f1814f025a0b940cb8188825b04b40a7c35501cd04760aa811d037a2a2c7118a7912ce28a452f8a13209a35bc0e38a9107be37745278491060a1a5c11781cb029e062a0e5c4910c8a0eb469489fb01e231d205cc0b91a9d071e5278603001906f608e81550256000c0df81c7017e06f40cf41c782aa04ac08e81bf038e29c452181e10c5200320e3c003037e06f46a281c7143236e461341c7838e35bc4ab901f148e295c5428a0b0152326c22a81f700fe026c0148f6103420eac45b86990b4a07fc2588262838f071c219895b1492296424886950c860aac20e41c7941a33a450141bd8f1e06f41a5804d01de14b42ce8072837f43ac51a8a2d108602a45ce8a2b0d2a016208ec155025604745148633143a071c50a411d82aa000c08e8a8b1c4629e4509904d149e35bc0e18a91060a37744b38a791c46159c001840d1ebe27ec0258063036b18042b68d4e823b055409581b5023a02fc06b8c0d037e002c08041bf837e01e20dac003036a07140e581e194e229cc2198a068397000c0da81c78ace000c206816f00c7018c1408cde80c73d7c206831f0ace337c56782bb0daa104c16180630b3235242ff41c58006070e2b38b60837f000c0dec63d0f1e1b4c59d883f008b3b9420287b11fd6014c11280451b2e0c9c1f383c6836b28c40d2c9ff146a10cc51b878f0da6159c0d281b50e1601140728de4836b07f472e81b51026350c27280e4836b18043d58b3a834b1e3c36985670445067e06b8121193a04020b7cb3b0c7a)))) (q (q (ReplayFast.packedGroup 6 0x5ac1dc832d081a27d43bc8b690381003e1848fa50e9a07544a285530b96350435c8d4b0ffd0036004800f03c60e1c17282d30572039c0038297031200342ad80da801f00240018369001e24ec5148a1d14420c7450c801b143e00fc10889e506121d140278a1704f2124434a8d29045e210c079871901520e6201fca19143a0c74514810f0017002c50b401b8c6624ec03b400f8012000c1b7800f13d627bc4fd89f30c86002c4f4400f801e000c1fd836f0012068c01f801b0316009201fc1a30e8a0c24369878f0df20f2c38381a70906234c070821f02ca14141a7829d09f22da438e8048801f000c004800f1506388c5458a79149e297c35e80070c060cb451e800d0289003e1b78025001e40bc0208cfb0659009609080af01ae002c05a400f8e96001c0078a3514ae291c366800c801f003c006816f004718a4521400f945a43ac515800b8d2a1072004c0090016000c1b4841b05a60b341b5838901ce000c1b4841b0086001c16c400b8012000c1b4841b04220c240058a290c662884007874500ca075c590804f05fe06c45a580730ef2074c03a400f945218cc49d800306d2106c108805f143e010c11082d88017000c004836908360844021816a8013002c1c381e305a6000c1b4800f059a0dac1c48023007e014c18f815f05be0024056802506ad014e0738601072900fe146829f0d59008e1698003059a0dac1c4856701ce001c14b840d02be04b4146855109be33bc2cf842c801f159c0f18369020639042e08c5f0a76003c2d78095035a06e409d89b11c8e0d946fe8cb101d20c7c0f982550c2205d40568071006e3b741ab400f9c8217fc0818f5f03de0a5a005c0030016008c10887450612014c01f8a290c66003c50e40538016008c0298a291442152c001821106121d141b4804f04f208bc60f80a480a7000c00580230422014c206814e80a705ac00140498f1e2da43fe400b801600fc49d8a290c6628740b485f8807f000c011821106d20dbc4fd89f302d60c7c004840d02be0b7c146822f183e27d4012c6df16d2138468f83e70259002e012893b1452287c3198b1d143a28840998c0d005e28540058079144500be77b8d6910450096011800306de27c406e89f30d7a0cb40b580790081008e0018369020639047af80f918be14ec4a28e4701ca065401185ff0a16005c0ba8309020e2f42011c34f03de0fec50a40198922007a002c04b0369000e00285e503ba000c85c839f0032035c05781010ab61b1407d40038006001420c87cd0da21cdc1e18fbb122e2dac7fa824f0fad006600282bf000a17940ee90b9007a0e7c0038ba9146228dc51680118c72077a002c0110006001439b86d10b7e2b3c40980a11c95004604680048013108401740058012004400282e503c607c415c40058006018c004800500220ae40f182d30706039c2b385bd004a10fc01f8357003a008c02485fd0c563bac0948b97060e0a94362882d1eb61d641ee827d098a132c16580a7003207f43808711066901262de8567087e0094615890d0b16005c31f8483060204c4163881700dd01160628e22807f16f42b3878f16d20114092803f124a019c07140458da62da47f54011800a0024031868700060044545805514be01140c8834d1426293c248864b003e05dc4fd404594be156c5458a4f0c962fac3278a8b14be293c248868702ee01244fd8a13003f0ed4025823505aa1c6a008c0050012007c5108011143230bc50b401f800a00240318055003e0314001834d0d420e740bb907700fa10441a681cd0da61e3c022819d00a62fd200fc00900aa03140028063000601240018177073a1a8483b801f00fb01f452b8a47150a02cc22a815080fb21ec2198a590c9a18b200fc6d30f1e2da4022801f1fd61db431b8eeb09ae05f2024c1d7032e0c24677807d0c56074c259804880fb075c5cb8073043e09d2024c3090e8a075c00b80490aa6361c55f4055800a004603180250021014e2aa807d00a63e3a012c667039a16f402a86b315a61c7a008c0110009007e5b480170c7e0c041638b97038100462cb8063000600442de843f003e18ac7758b97060e0094446869f0d561ffc0d7853d043500960ea909f1a5a111c00b83030869007e2cb80110b7a10fc4868c412076005c31f832709520c0409882c70936092a002c02502b600140048063003e288450b8c2f143200442de8114803f00140318009003e1a1c00380d7016a30bc057816100220452024cb970e8a14143698b4a803f13bc0e680970006033c33385670b7a1acc2fe862b1dd620ac5cb8307079e3ebc5e2801f0b710016012800900c6000c02480051c46032431941299dd60c1c3158b970796200c6c2869d0952086a064c0d7016a30bc05784ef0ace16f43158eeb172e03241e781290e8a36a470b8e0f1082210c78187b10c6e346410d8553003d04a618382c4819318ac5cb85bd0ace0c3419980d30b22052c37b87451c2e383c42083a90f6208c408c4005809217f4004806300061b94064893b1452288450a8a17104e20ac09f877907ae0f64511800516d213fc27d8c2f08b628644fe8eeb1cbe34644f2869d1c81032606480490252018a0a5c5670c563bac2c88b97060e200c6c2869d173e315a094c5fd000618ac775882b172e0c1c1e7814b16d204a43ff81d1088d052e151814a827f) (q (ReplayFast.packedGroup 6 0x21402d40598006159c02c406980c6001a02bc00f00ad018e00180b10ace0c5c1bb8ddb0a8e2e5c24186730c3500be001804d0ace0c5c1bb8ddb0a8e167c30b401f800e00bc5168a3519c606fc06780030d0e28b451a834b0ad228ac87d84910d2a279c0018a350162007c4ff405b993e000a017c003000e159c0178a3100b316f44858925000601c42a3404d8aae000a017c0030162069200cc003069615a402d84e509ba3e7c78440078032001c71180c5000e006404180d71c461af4659802900de0132014c003015e13bc711800b01ae25e418b83771bb6020c35e8105017e04840cf8ce9107e2f7c3d880290ab6358c405842f092a02f2014c00306ee0c5c01b8dd1012640d429c84b88033001c00c8029150629ec52a8c2f148900a60018377062e376c003801914aa28cc5418a7b069600a42b4897919c6002c08f88fd005e10140328062805f000c343837700d23894413882909da0f643064029801e254c0038a5514662a0c53d8a6f2026309c3d887bd0f7e408c5ef8cd5040a002c2fe86091e5a0a9403984dd018e10b200cc00700b2006454580290006295c1bb83171f02051a014c00306ee0c5c7c08a8500de000c18b83771f022a1452b800b1e32376c4ab8a71203e309c77b8c6116ca02a403f89b5080a00a429383ab0b4a2f7c0ec80f1006e0d946fe8093027900660018007005e297c12c86bd06ee0c5c7c08a9100ce01d40018377062e376c52f876509762f7c4fd82190c9600642e6811a8033000c25d89fb0d0e297c1848a130032293a03ac003062e0ddc7c08a9100df000c1a5856908ce25141bb83171bb62f7c01b8e2480cf000c18b83771f022a446ed8a7917be318405c80371ba2024c81a807320a214e457a8172806f000c1a5859f09ba17d40a18348805f0164003825904423aac35e8133005e00dc020834b00ce15a40328069800601041a5856908ce0ddc02f8e250602137400b857f00b5019e001822106961af465986931d56294c00583f1023e0f64475882b0a9a17f452183970922357a032c405128a210c31b84e680b3000c1bb8317000e28d45168a3d0d7a3aac7c08133146e1a4c24b805900061d941bb83171bb62f7c25d89e703320d2c2b48467128a389426e85170bea11c46a6834880b328b449f8a3121d62d9466a80bb00b1018e7c18a7c80bf000c3b283770b9a07b201bc6bd0266209c1648828800f001c004c0030ace16f448581150012251420a8663121a39c417d8627042e40d2004c0030eca0ddc2b385bd121608547128071006e0bec1788302800f159c00380d709de388c04180bf0d7a1a4c0048e2301ae020c02f801b0231017e00183171f0e2104117840506bd002671184ef1ad20954061800306f2388c18b80931bb613440048cbb16761ec42028bdf0c2a0a32004c59f0bfe0022003c0070ace014a02ec00f150629bc02bc6010bf1014e01f805280ab000c17789d4807f000c12c831706ee006c0208cfb068200fc4148a7b150629bc53e83d907ae32cc304811c8037000c18b801a80a7000c18b8a35147a27fc2198a3700373b146d8808f20b1001e001825906f20c5c024800700360f3c5ff834700a6010467d803f0101014e0448002800f001c51e4049803a000c12c8379062e024c26884ed0b3e17fc004804119f600fc4148a7b150629f41ec83d71966047201fc0031f022a145488a73026600ba00ec00306f20c5c519809309a23e042cf85ff001228da00dc82b0c02181c538894f14f20724537400f8652000a006c4091271002e32b8e508013152c21d400782de28c2001c009000e000c341813700161d442fd82d28017000c00380090d060da40ea8cf10b9616a46d4814101fe03a42c6801700e6154c1838d190d72352c84f4009800e3c1c0048003000e023409b82d306d60b341b4800b0e6e003414b831f024e3c942e887cf06f6234a006c009000e023416989c903c5002e00481e30006001c046813705a60dac166838701ce0a547488209030e0a5c7af82e5031a01ec61f83568013001c001808d07f617940018007011a0fec50e8633026e0dc4108836902562854514812705be3c943e7824f11a61b6c2508b6b143e059401c806909be02745689010800f002415f80068013000c00390b9007a17941cf800907f6039c1c3801d052e1804345400980060da420c90b9007a0c247978449020e061409a9065061207745e0870d0bde19f2003c00306d2003400582d3001e0b341b583890612001c03281d70e8a03545cb813503a62514066844a800f003400582d30006003c166836b0712002417281e3052a0c842d6800306d20c242e682d301ce2da40038297081a00fc3c981c0801f003400582d301ce05dc1aa400b801a000c1b4800f1452288400582110612006c03281d70e8a19dc01f8f83080a112422181d30ed6027a00dc00306d20034005821106121734004800f143227945148633144224ec50f8b1d02661a4c24b801b0c9a195c1a5856907e2059c3308bdf08ce036402b826700b9006e3438003142e124434a81171a51002e0068009001e2864514800b0c6e19342b485488017003c510810f145200240058a18801f0034001836f07f6003c4f9800307f6003c18483690036075c0b5803f881a100200dc00306de0fec00789f10d7a0dbc49980dd06d20fec18485cd0d0e) (ReplayFast.packedGroup 6 0x23401a808d04b20da4013868700de018467d83410dae20a201aca0906e227c2013c0030eca075467880270d6a15ac1fc8dd1060e044a013c5790c61007606782590441003600180b10612003c003800100be0074011800d147a297c0018a8b01622a0c3b2831706d2376c5278cb900062a2c4fd80b11506156c18487b10ffe2f7c54887b50f6e124435e880b066e0c4c01a85a2801b000c058830900be1d9418b809309da033c12c8829004e00341e783d700fe2cb4168840510823d143d8833b086e2962011c0030976001a00ec007000602c4184805f062e1a1c04984ed04b2209c41482c907ae0acc51a8aeb14650066509837113f5003e0048007800e00040078019003a293c545862f14f1007600e802314e1007601c805706e224da00cc003001e001c05880191516259c53c8a5f15061af40d580b88033000c003800f0162095400c8a7114de28c44a78a530d7a156c326880b1086338c21783150812101c348401984b2015a007c00700f2003c1a58052801f000c003800106d202c40078a79003200fa007c0030162001c0008369003a2a2c5418a3d0d7a3bdc099803f001e259c12a810f06e6293c45e8c190135007600180b1000e00041b4801d007f000c18b80510126167c17483970c3217aa00ec00106d20066001831700a241444ea8093079e084c2cf8829072e010423e806511a62ce2003c0070002007401f806300aa096402e80490032015c1b88a12807f007400380690a9600fa024ca0706e227ba00ec003000e02c412c804900ba087400e8a71039229e200ec003062e024c03884d1004202c43008341003a1f24033c4d71e85013e00185c101263dfc2888e7e8093000c05880488043000c6348110803b1de46a74019926627cc4fd89ef1dee0722003ca3d000628c451a8007016227fc0b7807d0271001e0018317146200041b4816f0a96019c409867f0dbe00743284001800e3c1c000400b8006388c0058003040e388c00c8fb7080a210459d87b1077602fa00cc00306ee0c5c59c8215064603c41178149180a060a000c00700021cdc00180070da216fc64f400b815e14d47a24001800600840418e2309de001c05a8011108621045b6863701460d2c05080870d0e12ec2b4801901ba013c080812317861eec238847508e6162c2c9816101a6002c08f88e317ba15c40008148810f000c0078e2301062db442088430e1e02fc0908d69013a04040918bc306761eec377847108ea11cc44f8087023e39fc45588e301ba15c413f82830726083411e87a081472cec7a280bf001202ba008c003080a0c5c61c8377042a2ce412780f10022267406981488143000c1a58779000e0ddc04a809f8e7e0c242b980a0812f025c2be8164812f000c1bb809588f6016a01dc0030b26163c38084810a5100860018007004223b46e8873700f6027c03940278c0e0252010c007004e0084001803302b1009e0108003000e00cc0508007012e009c001873f094a00cc1c58e7f1b9217040b180eb0a2203f401d8b6f1fea16ba04bc097004300840208829079e000c8288088812f000c1c58097069600840208007068220a42fe83cf004e2f1c07584bb2056032c2c9831b1dce176422f81b3085a23fc0a98b828143000c0488658812f000c0108041068220a42fe83cf0146009c044c003062e0ddc31187eb03fa034c0448c3f148a282428e89f08113000c18b8a4913ea14745064067808224141a0882902f228dc51986bf17e20222013c04f17ba001a010c0030142001c2328097014e025c003847900421d2c38780a5004e353c30085c512ce2a0c5278a5f0f0e328c1398067174e02dc1ac40a780060ddc18b8ddb0f8a12ec3b2857d2162346482c829d00e6023c26d8772814b294c52186cd14f102863c98bdf1ba2027e07687ea812f001c00185670f490086003809f00061f141a58465012e1e4c5ef87951ba203b42ce8bb107fe119c2c98f0903a6183c010829d11f6314a04bc0030db2025c3b7843115ea0c6c83d80ed0522023a04fc007013b152c3d28002812f0d2c36c80710b3e063a00dc34b003501ee00186d11df501d6001838d0b9e059403a401381162e34008c00301d62f8c82c4007800e0afc008800700062e340ee8bc101e21b1c0094011800e0afc03d800721722a144ab839f14e2004404b8a5680f7001c15f809d00f6027c0034005860a3774002409f800602c485c831706ee106404581dd084a08bc35488470f621a6a04ec007057e01ec00380030162022c0ee8bc10d8e1ca44ea409783ba001a04ac3d9105901ee03d80068113003c5198133073501ee00190b900820e7c18b8377057e209c3008a6f1f0229ca00fccbb017d001e003808d003e388c03d80bf0c7a001c03180af0ab6042203ec54b0da6016a00fc01f1516001c03d808d00c629e452f85c50ab62fac527406980fa00be0178078803f01a400f800700f60224003808d80060c5c1bb87651bb62e5c2a384830c4e0aa433985930a2e143404784d30e1625141a18445088607340dd40898006176c231883d062e0ddc6ed8b970a8e13b424182a9072e17f441583cf074641442f090770a46146203dc00700f601f6001876506ee0c5c1a58ddb0ad22e5c2a384830ce6145c2db859280f7001c034807980060ddc18b834b1bb6151c241859f072d01de352885080eb))) (q (q (ReplayFast.packedGroup 5 0x159c00780f70b3e136402e8d3d085a3c442a8863e8083009c206804300d5000e020800100ca1de40078029004e005c184808900de023c0018093012211f426d861508de348c5c7805f109d02662b38001004e005c0498cde80a30d2c000802901de01ba026c071009a0144107824f044d000e2998002812b14bc00140938a72000a048c53f0005023e07a800280d701ac001408b8976000a044c4f10005021e3648002810b1fac00140838156000a03fc623000501f6286800280f34144001407788f6000a03ac08f000501c64ea800280df024c001406d87d6000a033cf8100050196292800280c30e5c001405d9342000a02acb990005014e82c800280a3319c001404787da000a01dcb2f000500e61bb8002806f03b4001403581d6000a019c317000500b61a2800280570d1c00140298632000a013c3e3000500961fa8002802f0de40014011871a000a007c00317320002003c001073a293c5008a4708662922000c007057e0004008801706d2001c00784250006022c20c83171bb6151c5cb88ed09060604097400f800e0afc00080170022001c0078049005a0e7a008c003004a005c003800106d203ac6c7800302ca01340758b8d01160214008807511a6120c01d850908de1c9c12980990955009600b80070027004c001402380063c3c41440178006001c279800700060c5c0608d1b084e005a008c003062e151c0368dbc800f000c003800106d200440048025062e023425d8ddb00462f7c0534023801e011c69d80888023001c0008023004a00447118a790032000c18b8369071e1f3c04c80df20a227541e78dd10b8620a458d88ed09aa1ddc023402580060c5c39f8fcd0612024432e82008023000c18b800700020da46ed801111da151a008c0070046000401281210022210a012c00d06d2025c001800d062e0da46ed838f1a3603ac82889d520b20f3c57a824f1fc20d8c7ae80471051008e003800100060da42b3800d0129003e70b837101b900360018033013d001e0008369000e003406e83711c2e003c06b8e23016a00240578c2f003b000c18b80930c4e145402880090612173406886a3003a0d3c2348016803b04341508dff21b605b4214400f8006001c000800d01ba0dc470b80d7017e02c404186bd1c461a4c2778d690186303418b8369012600a40388793006e134465d80210f62019a006c00701ae00041b480b51c46003403b8027185e02ba006c007001a043c71180550049003600180bf01ae043c71180b1004a020c1918405167600aa003c00300460034007800100320c5c01c800706d2023401a801d1f02051c52b4039801a001c0008369004e) (ReplayFast.packedGroup 4 0x601b8005000e000c000800b0215001e0038005000600040138e23081a011c0468085172e007c03e87b1012a0462003c069000500160028003001e00041ce803b00320234024816f005d0016001800500021cdc476807b008e01ca002c001000600ec011802900d2005c0079077011a00b433c8005000d00a60018023001e41dc01440058096003c83b805703522a2c0028a9080530164000803b002e009c014806900fe00e4042802d03fa034c28e80068047000c0158001007600040118027001e01fc01c840d171e1ca415083648057000c0e18000802f003c000839d13f627cc0aa89f4800701040288001007a005c00180511c4604640158009008900ae001801e802f000400a8001004e01440148017011200ac03a8043006101460008015013200c2001c00300830104410800080830054000403782e20002001c00100060052016ca1300ae281a00ac027002a2bd403f4023881e0a64043400380060004016803c800700b467d8041000600040148017004634aa016c051000201940018029002e00b47758829079e00ac01b809117be01cc23e84db0a8900b6000802900ba20a40fe83cf005901766a7808115d629c2018c001002e020c013800f081a2e3c150803104ca110a020c00106120102021c00100da00a40378089004e)) (q (ReplayFast.packedGroup 3 0x16a002c00d00050006000808b070e004401a8003006601e4038800d00a6346c0128df3002601347ea836303c60b9424380f110cd000e00182bf00020014001839f05ca156c20582ec800b0774001c001000a078c15c800300020a3a001c0630005001603480038002001c0f181930012001c0008003000a078c02b8386800f000400381e3000203dc1728295064216b401c808b003a006a003c00700aa009c2068b8f109e0052003c0010572001c0008003052a00e4019801b00ce0d5a003c34b007200cc037859f000e00fc26885ff08d20082003c001052a00cc35e804f00e201840fe8fd8800b00041c1400381ce) (ReplayFast.packedGroup 0 0xc00086d10e6e16fc02d4001800a00040018039012e000c01c80770ace)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2453191 : (runProg 6 (evenMask 217) (s2453191,get4 s2453191 0) p2453191).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h32 h44 h52 h56 h58 h59 h61 h64 h91 h96 h100 h106 h120 h122 h123 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u42 := (R u106 Z2117 106)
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
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2453191 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R u120 Z2910 120) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z849,(R Z4036 u100 100),Z849,Z849⟩,Z1526,Z2332⟩,⟨⟨(R u7 Z295 7),Z3413,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4151,Z1019,Z1019⟩,(R u106 Z1727 106),Z2432⟩,⟨⟨Z507,Z3756,Z507,Z507⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1925 6),Z2583⟩,⟨⟨(R u70 Z668 70),Z3952,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 (R u91 Z1407 91) 96),(R u106 Z2150 106),Z2761⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3104 u122 122) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z4057,Z886,Z886⟩,(R u91 Z1572 91),(R u106 Z2362 106)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3491,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1054 u69 69),Z1784,Z2466⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3868,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1973 7),Z2624⟩,⟨⟨(R u7 Z703 7),Z3974,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1430,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z926 91),(R Z4104 u100 100),(R u91 Z926 91),(R u91 Z926 91)⟩,(R u96 Z1634 96),Z2387⟩,⟨⟨(R Z391 u137 137),Z3598,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1095 70),Z1852,(R u57 Z2496 57)⟩,⟨⟨Z579,Z3912,Z579,Z579⟩,Z1307,Z2005,Z2682⟩,⟨⟨Z752,Z3996,Z752,Z752⟩,Z1468,(R u106 Z2253 106),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3327,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4132,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u65 Z1673 65),Z2412⟩,⟨⟨(R u106 Z451 106),Z3668,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u7 Z1130 7),Z1890,(R u121 Z2532 121)⟩,⟨⟨Z625,Z3934,Z625,Z625⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2081 57),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u1 Z802 1),Z4014,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1505 u32 32),(R (R Z2300 u61 61) u173 173),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2928 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z860,Z4041,Z860,Z860⟩,Z1550,Z2343⟩,⟨⟨(R u71 Z301 71),Z3424,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4156,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1748,Z2437⟩,⟨⟨(R u91 Z516 91),Z3773,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1940 70),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z676 70),Z3960,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u91 Z1411 91),(R u106 Z2161 106),(R Z2775 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z895,Z4062,Z895,Z895⟩,(R u91 Z1578 91),(R u106 Z2367 106)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3501,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1065 6),(R Z1795 u100 100),Z2474⟩,⟨⟨Z554,Z3898,Z554,Z554⟩,Z1269,(R u7 Z1978 7),Z2636⟩,⟨⟨(R u71 Z717 71),Z3978,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1450 u61 61) u157 157),Z2200,(R u120 Z2794 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3259 u123 123) u125 125) u128 128),Z141,Z141⟩,⟨(R u91 Z933 91),(R Z4108 u100 100),(R u91 Z933 91),(R u91 Z933 91)⟩,(R (R u96 Z1638 96) u128 128),Z2392⟩,⟨⟨(R u65 Z405 65),Z3609,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1103 70),Z1866,(R u57 Z2503 57)⟩,⟨⟨Z599,Z3920,Z599,Z599⟩,(R Z1319 u122 122),Z2022,(R Z2697 u100 100)⟩,⟨⟨(R u96 Z771 96),Z4000,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1478 u125 125),(R u106 Z2261 106),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3373,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z984,Z4137,Z984,Z984⟩,(R u65 Z1681 65),Z2416⟩,⟨⟨(R u106 Z460 106),Z3694,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u71 Z1148 71),(R Z1901 u69 69),Z2551⟩,⟨⟨(R u6 Z638 6),Z3938,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u121 (R u106 Z2096 106) 121),Z2742⟩,⟨⟨(R u65 Z821 65),(R Z4020 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1511 96),Z2304,(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2944 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z872,Z4046,Z872,Z872⟩,(R u96 Z1563 96),(R Z2354 u42 42)⟩,⟨⟨(R u71 Z309 71),Z3443,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4161,Z1037,Z1037⟩,Z1754,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z529,Z3817,Z529,Z529⟩,(R u57 Z1226 57),(R u70 Z1949 70),Z2606⟩,⟨⟨Z686,Z3964,Z686,Z686⟩,Z1415,(R (R u106 Z2167 106) u122 122),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z899,Z4082,Z899,Z899⟩,(R u96 Z1616 96),(R u106 Z2372 106)⟩,⟨⟨(R u1 Z370 1),Z3521,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u6 Z1073 6),Z1806,Z2483⟩,⟨⟨Z565,Z3902,Z565,Z565⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),(R Z2644 u123 123)⟩,⟨⟨(R u71 Z726 71),Z3982,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1454 u61 61) u157 157),Z2214,Z2806⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3317,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u91 Z942 91),Z4123,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨Z417,Z3632,Z417,Z417⟩,(R u7 Z1116 7),(R Z1878 u5 5),(R u121 Z2516 121)⟩,⟨⟨Z609,Z3924,Z609,Z609⟩,(R u91 Z1350 91),(R u120 Z2040 120),Z2704⟩,⟨⟨Z778,Z4004,Z778,Z778⟩,Z1486,(R Z2274 u100 100),(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z998,Z4141,Z998,Z998⟩,Z1693,Z2421⟩,⟨⟨Z474,Z3703,Z474,Z474⟩,(R u71 Z1155 71),(R u6 Z1912 6),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3942,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1395,(R u121 Z2104 121),Z2749⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1516,(R Z2323 u125 125),(R u120 Z2897 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z4053,Z878,Z878⟩,(R u96 (R u91 Z1567 91) 96),Z2358⟩,⟨⟨(R u71 Z313 71),Z3470,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1045,Z1768,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z538,Z3824,Z538,Z538⟩,(R u121 Z1249 121),Z1958,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),Z3968,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u96 Z1419 96),Z2181,Z2785⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3210 u122 122) u128 128),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z4087,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u96 Z1624 96),Z2383⟩,⟨⟨(R u1 Z382 1),Z3547,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1086 70),(R (R Z1822 u52 52) u164 164),(R Z2487 u128 128)⟩,⟨⟨Z575,Z3906,Z575,Z575⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),Z2675⟩,⟨⟨(R u71 Z732 71),Z3988,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,(R Z2221 u123 123),Z2820⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3321,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z972 u148 148),Z4127,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1655 1),Z2404⟩,⟨⟨(R Z443 u42 42),Z3641,(R Z443 u42 42),(R Z443 u42 42)⟩,(R u7 Z1124 7),Z1883,(R u121 Z2525 121)⟩,⟨⟨Z616,Z3928,Z616,Z616⟩,(R u91 Z1360 91),Z2064,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z792,Z4010,Z792,Z792⟩,Z1491,Z2283,Z2844⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3386,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1002,Z4146,Z1002,Z1002⟩,(R Z1717 u42 42),Z2427⟩,⟨⟨(R Z500 u27 27),Z3746,(R Z500 u27 27),(R Z500 u27 27)⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1920 6),Z2571⟩,⟨⟨(R u6 Z653 6),Z3946,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1403 91),(R u106 Z2144 106),Z2753⟩,⟨⟨(R u65 Z837 65),Z4030,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1520 96),(R Z2327 u125 125),(R (R u120 Z2906 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R u120 Z2911 120) u128 128),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z4038,Z854,Z854⟩,Z1532,Z2333⟩,⟨⟨(R u7 Z296 7),Z3415,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z4152,Z1022,Z1022⟩,(R u106 Z1736 106),Z2433⟩,⟨⟨(R u91 Z510 91),Z3757,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u96 Z1200 96),(R Z1926 u166 166),Z2586⟩,⟨⟨(R u70 Z670 70),(R Z3955 u100 100),(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 (R u91 Z1408 91) 96),(R u106 Z2154 106),Z2762⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3158,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z4058,Z889,Z889⟩,(R u91 Z1573 91),Z2363⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3495,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R Z1056 u69 69),Z1786,Z2468⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3895,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1974 7),Z2626⟩,⟨⟨(R u7 Z704 7),Z3975,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1431,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,(R Z4105 u100 100),Z928,Z928⟩,(R (R u96 Z1635 96) u128 128),Z2388⟩,⟨⟨(R u65 Z396 65),Z3602,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1097 70),Z1858,(R u57 Z2497 57)⟩,⟨⟨Z580,(R Z3915 u100 100),Z580,Z580⟩,Z1312,Z2011,(R u120 Z2684 120)⟩,⟨⟨(R Z760 u32 32),Z3997,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1471,Z2255,(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3328,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4133,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u65 Z1675 65),Z2413⟩,⟨⟨(R u106 Z454 106),Z3670,(R u106 Z454 106),(R u106 Z454 106)⟩,(R u71 Z1139 71),Z1892,Z2537⟩,⟨⟨(R Z627 u69 69),Z3935,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2083 57),Z2729⟩,⟨⟨(R u1 Z804 1),Z4015,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1508 96),(R (R Z2301 u61 61) u173 173),Z2850⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z863,Z4042,Z863,Z863⟩,(R (R Z1555 u27 27) u32 32),Z2345⟩,⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4157,Z1032,Z1032⟩,Z1749,Z2439⟩,⟨⟨(R u91 Z519 91),Z3811,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1216,(R u70 Z1941 70),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z677 70),Z3961,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1412 96),(R (R u106 Z2164 106) u122 122),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z896,(R Z4078 u100 100),Z896,Z896⟩,(R u91 Z1579 91),(R u106 Z2368 106)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3505,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1067 6),(R Z1797 u100 100),Z2476⟩,⟨⟨Z556,Z3899,Z556,Z556⟩,Z1274,(R Z1979 u167 167),Z2639⟩,⟨⟨(R u71 Z720 71),Z3979,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1451 u61 61) u157 157),Z2201,Z2796⟩⟩,⟨⟨⟨Z161,(R (R (R Z3260 u123 123) u125 125) u128 128),Z161,Z161⟩,⟨(R u91 Z935 91),(R Z4110 u100 100),(R u91 Z935 91),(R u91 Z935 91)⟩,(R (R u96 Z1639 96) u128 128),Z2393⟩,⟨⟨(R u65 Z408 65),Z3610,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1105,Z1869,(R u57 Z2505 57)⟩,⟨⟨(R Z601 u5 5),Z3921,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R Z2034 u56 56),Z2700⟩,⟨⟨Z772,Z4001,Z772,Z772⟩,(R Z1479 u125 125),(R u106 Z2262 106),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3375,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z986,Z4138,Z986,Z986⟩,(R u65 Z1682 65),Z2418⟩,⟨⟨(R u106 Z463 106),Z3696,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u71 Z1150 71),(R Z1902 u69 69),Z2560⟩,⟨⟨(R u6 Z641 6),Z3939,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1389,(R u121 (R u106 Z2098 106) 121),Z2745⟩,⟨⟨(R u65 Z824 65),Z4022,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2306,(R u120 Z2891 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z873,Z4047,Z873,Z873⟩,(R u96 Z1564 96),(R Z2355 u42 42)⟩,⟨⟨(R u71 Z310 71),Z3445,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4165,Z1039,Z1039⟩,Z1758,(R (R Z2457 u44 44) u176 176)⟩,⟨⟨Z530,Z3818,Z530,Z530⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2610⟩,⟨⟨(R u7 Z688 7),Z3965,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R (R u106 Z2168 106) u122 122),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z902,Z4083,Z902,Z902⟩,(R u96 Z1618 96),(R u106 Z2374 106)⟩,⟨⟨(R u1 Z373 1),Z3524,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1074 6),Z1812,(R Z2484 u128 128)⟩,⟨⟨Z566,Z3903,Z566,Z566⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z727 71),Z3983,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,(R Z2217 u123 123),Z2817⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3318,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z947,Z4124,Z947,Z947⟩,(R u1 Z1649 1),Z2398⟩,⟨⟨Z421,Z3633,Z421,Z421⟩,(R u7 Z1118 7),Z1879,(R u121 Z2519 121)⟩,⟨⟨Z610,Z3925,Z610,Z610⟩,(R u91 Z1351 91),(R u120 Z2045 120),Z2706⟩,⟨⟨(R u96 Z781 96),Z4005,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1487,Z2276,(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3382,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z999,Z4142,Z999,Z999⟩,Z1696,Z2422⟩,⟨⟨Z478,Z3742,Z478,Z478⟩,(R u71 Z1156 71),(R u6 Z1914 6),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z648 6),Z3943,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1396 u27 27) u32 32),(R u121 Z2106 121),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1517,Z2324,(R u120 Z2898 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z4054,Z880,Z880⟩,(R u96 Z1569 96),Z2359⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3472,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1048,Z1769,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z544,Z3825,Z544,Z544⟩,(R u121 Z1251 121),(R u7 Z1965 7),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z3969,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1421,Z2185,Z2786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3211,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z923 u27 27),Z4088,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u96 Z1625 96),Z2384⟩,⟨⟨(R u1 Z383 1),Z3550,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1089 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2488⟩,⟨⟨Z576,Z3907,Z576,Z576⟩,Z1296,(R u71 Z2002 71),Z2677⟩,⟨⟨Z735,(R Z3991 u100 100),Z735,Z735⟩,Z1462,(R Z2222 u123 123),Z2821⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3322,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4129,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1656 1),Z2409⟩,⟨⟨(R Z446 u42 42),Z3645,(R Z446 u42 42),(R Z446 u42 42)⟩,(R u7 Z1126 7),Z1884,(R u121 Z2528 121)⟩,⟨⟨Z618,Z3929,Z618,Z618⟩,(R u91 Z1362 91),(R u57 Z2076 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u1 Z795 1),Z4011,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2289,Z2845⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3388,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1003,Z4147,Z1003,Z1003⟩,(R Z1718 u42 42),Z2429⟩,⟨⟨(R u91 Z503 91),Z3747,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u120 Z1193 120),(R u6 Z1921 6),Z2573⟩,⟨⟨(R u70 Z661 70),Z3947,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u91 Z1404 91),(R u106 Z2145 106),Z2758⟩,⟨⟨Z840,Z4031,Z840,Z840⟩,(R u96 Z1522 96),(R Z2328 u125 125),(R (R u120 Z2907 120) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2926 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z856,Z4039,Z856,Z856⟩,Z1534,Z2337⟩,⟨⟨(R u7 Z297 7),Z3417,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z4153,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1742 u100 100),Z2434⟩,⟨⟨(R u91 Z512 91),Z3767,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u120 Z1202 120),(R u70 Z1935 70),(R Z2588 u122 122)⟩,⟨⟨(R u70 Z673 70),(R Z3956 u100 100),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u91 Z1409 91),(R u106 Z2156 106),Z2770⟩⟩,⟨⟨⟨Z35,Z3178,Z35,Z35⟩,⟨Z892,Z4060,Z892,Z892⟩,Z1575,Z2365⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3498,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1057,Z1789,Z2470⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3896,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u121 Z1260 121),(R u7 Z1976 7),Z2627⟩,⟨⟨(R u7 Z706 7),Z3976,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1434,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3257,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z929 91),(R Z4106 u100 100),(R u91 Z929 91),(R u91 Z929 91)⟩,(R (R u96 Z1636 96) u128 128),Z2389⟩,⟨⟨(R u65 Z399 65),Z3603,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1100 70),Z1860,(R u57 Z2499 57)⟩,⟨⟨Z590,(R Z3916 u100 100),Z590,Z590⟩,(R Z1317 u122 122),Z2013,(R u120 Z2686 120)⟩,⟨⟨(R Z763 u32 32),Z3998,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1476 u125 125),Z2256,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z978,Z4134,Z978,Z978⟩,(R u65 Z1676 65),Z2414⟩,⟨⟨(R u106 Z457 106),Z3689,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u71 Z1142 71),Z1895,Z2541⟩,⟨⟨(R Z628 u69 69),Z3936,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R u91 Z1373 91) u123 123),(R Z2086 u42 42),Z2733⟩,⟨⟨(R u1 Z806 1),Z4016,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1509 96),(R (R Z2302 u61 61) u173 173),Z2858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2942 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z866,Z4043,Z866,Z866⟩,(R u96 (R u91 Z1561 91) 96),(R Z2351 u42 42)⟩,⟨⟨(R u71 Z303 71),Z3427,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z4159,Z1034,Z1034⟩,Z1751,Z2444⟩,⟨⟨Z522,Z3813,Z522,Z522⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z679 70),Z3962,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1413 96),(R u106 Z2165 106),(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z897,Z4080,Z897,Z897⟩,(R u96 Z1614 96),Z2369⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3517,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u6 Z1069 6),Z1800,Z2479⟩,⟨⟨Z557,Z3900,Z557,Z557⟩,Z1280,(R u71 Z1988 71),(R Z2641 u123 123)⟩,⟨⟨(R u71 Z721 71),Z3980,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1452 u61 61) u157 157),Z2203,Z2797⟩⟩,⟨⟨⟨Z162,(R (R Z3261 u125 125) u128 128),Z162,Z162⟩,⟨Z937,(R Z4111 u100 100),Z937,Z937⟩,Z1640,Z2394⟩,⟨⟨(R u65 Z411 65),Z3611,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1110,(R Z1874 u5 5),(R u57 Z2506 57)⟩,⟨⟨(R Z602 u5 5),Z3922,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),(R Z2035 u56 56),Z2701⟩,⟨⟨(R u96 Z775 96),Z4002,(R u96 Z775 96),(R u96 Z775 96)⟩,(R Z1480 u125 125),(R u106 Z2265 106),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z992,Z4139,Z992,Z992⟩,(R u65 Z1685 65),Z2419⟩,⟨⟨(R u106 Z466 106),Z3697,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u71 Z1152 71),Z1905,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3940,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u121 (R u106 Z2100 106) 121),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z826 65),Z4023,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2311,(R u120 Z2892 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3052,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z875,Z4049,Z875,Z875⟩,(R u96 (R u91 Z1565 91) 96),(R u106 Z2356 106)⟩,⟨⟨(R u71 Z311 71),Z3446,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4166,Z1041,Z1041⟩,Z1760,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z532,Z3820,Z532,Z532⟩,(R u57 Z1235 57),(R u70 Z1951 70),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3966,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,(R (R u106 Z2169 106) u122 122),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z905,Z4084,Z905,Z905⟩,(R u96 Z1619 96),Z2379⟩,⟨⟨(R u1 Z377 1),Z3545,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1076 6),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2485 u128 128)⟩,⟨⟨Z569,Z3904,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),(R Z2646 u123 123)⟩,⟨⟨(R u71 Z729 71),Z3984,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R Z2219 u123 123),Z2818⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3319,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z951,Z4125,Z951,Z951⟩,(R u1 Z1650 1),Z2399⟩,⟨⟨Z424,Z3635,Z424,Z424⟩,(R u7 Z1120 7),Z1880,(R u121 Z2522 121)⟩,⟨⟨Z612,Z3926,Z612,Z612⟩,(R u91 Z1356 91),(R u120 Z2051 120),Z2707⟩,⟨⟨(R u96 Z784 96),Z4006,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1488,Z2278,(R u120 Z2841 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3384,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1000,Z4144,Z1000,Z1000⟩,Z1705,Z2424⟩,⟨⟨Z481,Z3743,Z481,Z481⟩,Z1158,(R u6 Z1915 6),Z2568⟩,⟨⟨(R u6 Z650 6),Z3944,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1400 u27 27) u32 32),(R u121 Z2107 121),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z834 65),Z4027,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1518 96),(R Z2325 u125 125),(R u120 Z2901 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4055,Z882,Z882⟩,(R u96 Z1570 96),(R u106 Z2360 106)⟩,⟨⟨Z315,Z3475,Z315,Z315⟩,(R Z1051 u69 69),Z1772,Z2463⟩,⟨⟨(R Z548 u140 140),Z3854,(R Z548 u140 140),(R Z548 u140 140)⟩,(R u121 Z1252 121),(R u7 Z1967 7),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z3970,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1428,Z2188,Z2787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3231,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z924 u27 27),Z4089,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u96 Z1627 96),Z2385⟩,⟨⟨(R u1 Z385 1),Z3582,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1091 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R u57 Z2490 57)⟩,⟨⟨Z577,Z3908,Z577,Z577⟩,Z1303,(R u71 Z2003 71),(R u120 Z2678 120)⟩,⟨⟨Z739,(R Z3992 u100 100),Z739,Z739⟩,Z1465,(R u106 Z2250 106),Z2823⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3323,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z974 u52 52) u148 148),Z4130,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R Z1661 u161 161),Z2410⟩,⟨⟨Z448,Z3661,Z448,Z448⟩,(R u7 Z1127 7),Z1886,(R u121 Z2529 121)⟩,⟨⟨Z619,Z3930,Z619,Z619⟩,(R u91 Z1365 91),(R u57 Z2078 57),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u1 Z798 1),Z4012,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,(R (R Z2297 u61 61) u173 173),Z2846⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3390,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1004,Z4148,Z1004,Z1004⟩,(R u106 Z1724 106),Z2430⟩,⟨⟨Z504,Z3749,Z504,Z504⟩,(R u96 Z1194 96),(R u6 Z1923 6),Z2577⟩,⟨⟨(R u70 Z664 70),Z3948,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1405 91),(R u106 Z2147 106),Z2759⟩,⟨⟨Z845,Z4032,Z845,Z845⟩,(R u96 Z1523 96),Z2329,(R u120 Z2908 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2927 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z858,Z4040,Z858,Z858⟩,Z1549,Z2339⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3422,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z4155,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1746,Z2435⟩,⟨⟨Z513,Z3769,Z513,Z513⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1938 70),(R Z2589 u122 122)⟩,⟨⟨(R u70 Z674 70),Z3959,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u91 Z1410 91),(R u106 Z2158 106),Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z894,Z4061,Z894,Z894⟩,Z1576,(R u106 Z2366 106)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3500,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1063 6),(R Z1794 u100 100),Z2472⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3897,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u121 Z1261 121),(R u7 Z1977 7),Z2630⟩,⟨⟨(R u71 Z714 71),Z3977,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1440,(R (R Z2196 u59 59) u171 171),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,(R Z4107 u100 100),Z931,Z931⟩,(R (R u96 Z1637 96) u128 128),Z2390⟩,⟨⟨(R u65 Z402 65),Z3606,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1102 70),Z1863,(R u57 Z2502 57)⟩,⟨⟨Z596,Z3919,Z596,Z596⟩,(R Z1318 u122 122),Z2016,(R u120 Z2691 120)⟩,⟨⟨(R u96 Z768 96),Z3999,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1477 u125 125),Z2259,(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3372,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z981,Z4135,Z981,Z981⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z459,Z3690,Z459,Z459⟩,(R u71 Z1144 71),(R Z1900 u69 69),Z2548⟩,⟨⟨Z633,Z3937,Z633,Z633⟩,(R (R u91 Z1374 91) u123 123),(R u121 (R u106 Z2093 106) 121),Z2736⟩,⟨⟨(R Z814 u145 145),Z4018,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1510 96),Z2303,(R u120 Z2888 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2943 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z868,Z4045,Z868,Z868⟩,(R u96 Z1562 96),(R Z2352 u42 42)⟩,⟨⟨(R u71 Z308 71),Z3441,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z4160,Z1035,Z1035⟩,Z1752,Z2450⟩,⟨⟨Z527,Z3816,Z527,Z527⟩,(R u57 Z1225 57),(R u70 Z1947 70),Z2594⟩,⟨⟨Z682,Z3963,Z682,Z682⟩,(R u96 Z1414 96),(R (R u106 Z2166 106) u122 122),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3204,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z4081,Z898,Z898⟩,(R u96 Z1615 96),Z2371⟩,⟨⟨Z368,Z3519,Z368,Z368⟩,(R u6 Z1071 6),Z1803,(R Z2482 u128 128)⟩,⟨⟨Z564,Z3901,Z564,Z564⟩,Z1286,(R u71 Z1991 71),(R Z2642 u123 123)⟩,⟨⟨(R u71 Z723 71),Z3981,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1453 u61 61) u157 157),Z2209,Z2804⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z3263 u123 123) u125 125),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u91 Z939 91),(R Z4112 u100 100),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u1 Z1644 1),Z2395⟩,⟨⟨(R u65 Z412 65),Z3613,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1113 7),(R Z1875 u5 5),Z2511⟩,⟨⟨Z607,Z3923,Z607,Z607⟩,(R u91 Z1349 91),(R Z2036 u56 56),Z2703⟩,⟨⟨(R u96 Z777 96),Z4003,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1481,Z2268,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z995,Z4140,Z995,Z995⟩,Z1687,Z2420⟩,⟨⟨Z468,Z3699,Z468,Z468⟩,(R u71 Z1153 71),(R u6 Z1909 6),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3941,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u121 Z2102 121),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z828 65),Z4024,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1514,Z2317,(R u120 Z2895 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,(R Z4051 u100 100),Z876,Z876⟩,(R u96 (R u91 Z1566 91) 96),Z2357⟩,⟨⟨(R u71 Z312 71),Z3469,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4167,Z1043,Z1043⟩,Z1763,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z535,Z3823,Z535,Z535⟩,(R u121 (R u91 Z1246 91) 121),Z1952,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3967,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1418 96),Z2170,Z2784⟩⟩,⟨⟨⟨Z88,(R (R Z3209 u122 122) u125 125),Z88,Z88⟩,⟨Z911,Z4085,Z911,Z911⟩,(R u96 Z1621 96),Z2382⟩,⟨⟨(R u1 Z379 1),Z3546,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1077 6),(R (R Z1821 u44 44) u164 164),(R Z2486 u128 128)⟩,⟨⟨Z574,Z3905,Z574,Z574⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1999 71),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z730 71),Z3987,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R Z2220 u123 123),Z2819⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3320,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z4126,Z954,Z954⟩,(R u1 Z1653 1),Z2401⟩,⟨⟨Z433,Z3639,Z433,Z433⟩,(R u7 Z1122 7),Z1881,(R u121 Z2523 121)⟩,⟨⟨Z613,Z3927,Z613,Z613⟩,(R u91 Z1359 91),(R Z2059 u100 100),Z2712⟩,⟨⟨Z787,Z4009,Z787,Z787⟩,Z1490,Z2280,Z2843⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3385,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1001,Z4145,Z1001,Z1001⟩,(R Z1715 u42 42),Z2425⟩,⟨⟨(R Z495 u27 27),Z3745,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1163,(R u6 Z1918 6),Z2570⟩,⟨⟨(R u6 Z651 6),Z3945,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R u91 Z1402 91) 96),(R u121 Z2109 121),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z835 65),Z4029,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1519 96),(R Z2326 u125 125),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3102 u122 122) u123 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z4056,Z884,Z884⟩,(R u91 Z1571 91),(R u106 Z2361 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1053 u69 69),Z1783,Z2465⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3866,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1968 7),Z2623⟩,⟨⟨(R u7 Z701 7),Z3973,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1429,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2788⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,(R Z4103 u100 100),Z925,Z925⟩,(R u96 Z1630 96),Z2386⟩,⟨⟨(R u1 Z386 1),Z3585,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1093 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R u57 Z2493 57)⟩,⟨⟨Z578,Z3911,Z578,Z578⟩,Z1306,(R u71 Z2004 71),(R u120 Z2680 120)⟩,⟨⟨Z746,Z3995,Z746,Z746⟩,Z1466,(R u106 Z2252 106),Z2824⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3325,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4131,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u65 Z1670 65),Z2411⟩,⟨⟨Z450,Z3663,Z450,Z450⟩,(R u7 Z1129 7),Z1889,(R u121 Z2531 121)⟩,⟨⟨Z622,Z3933,Z622,Z622⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2080 57),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u1 Z800 1),Z4013,(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1502 u32 32),(R (R Z2299 u61 61) u173 173),Z2847⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3412,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1013,Z4150,Z1013,Z1013⟩,Z1725,Z2431⟩,⟨⟨(R u91 Z506 91),Z3754,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u120 Z1196 120),(R u6 Z1924 6),Z2579⟩,⟨⟨(R u70 Z667 70),Z3951,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u96 (R u91 Z1406 91) 96),(R u106 Z2148 106),Z2760⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,Z1525,Z2331,(R (R u120 Z2909 120) u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2453191 ok2453191)
