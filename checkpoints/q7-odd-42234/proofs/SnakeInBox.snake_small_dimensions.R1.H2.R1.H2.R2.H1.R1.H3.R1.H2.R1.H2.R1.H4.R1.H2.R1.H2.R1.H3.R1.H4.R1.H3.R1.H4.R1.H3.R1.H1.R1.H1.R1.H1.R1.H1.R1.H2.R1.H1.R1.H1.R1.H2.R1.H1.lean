import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2466244 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 31339370061861) (lf 136351925076026) (lf 31339370061861) (lf 31339370061861)) (lf 5033730115) (lf 53332690001999)) (node (node (lf 117108525703317) (lf 3473717) (lf 117108525703317) (lf 117108525703317)) (lf 8707709976289488486564) (lf 119310502125765) (lf 15772459235)) (node (node (lf 50031738740763) (lf 3162463) (lf 50031738740763) (lf 50031738740763)) (lf 103915996995733) (lf 6375989319) (lf 7315742797)) (node (node (lf 123156108132504) (lf 3506559) (lf 123156108132504) (lf 123156108132504)) (lf 11584825526706189451290) (lf 118761685827734) (lf 25233924152))) (node (node (node (lf 368669) (lf 3522835) (lf 368669) (lf 368669)) (node (lf 101716705222793) (lf 123158724870216) (lf 101716705222793) (lf 101716705222793)) (lf 46734143692867) (lf 123710025195727)) (node (node (lf 47832447049751) (lf 3309885) (lf 47832447049751) (lf 47832447049751)) (lf 11745452199) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 2214830107) (lf 3539301) (lf 2214830107) (lf 2214830107)) (lf 11437260579666835947542) (lf 6510223439) (lf 130307900350669)) (node (node (lf 12013887651) (lf 139648178307096) (lf 12013887651) (lf 12013887651)) (lf 1548349) (lf 136903762026697) (lf 25502392380))) (node (node (node (lf 1812111379) (lf 3440925) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 125358687682646) (lf 129204361732267) (lf 129204361732267)) (lf 125907840344261) (lf 8265145767599913156766)) (node (node (lf 963870386017198226) (lf 3408201) (lf 963870386017198226) (lf 963870386017198226)) (lf 1466419) (lf 120410416439491) (lf 136904835899593)) (node (node (lf 1302559) (lf 3441009) (lf 1302559) (lf 1302559)) (lf 66524279136309) (lf 5839151171) (lf 909391)) (node (node (lf 125905424130211) (lf 102266661453876) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971869) (lf 1558297154224209946) (lf 141304358887647))) (node (node (node (lf 29138736029715) (lf 3375401) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094042157) (lf 128658162139236) (lf 4094042157) (lf 4094042157)) (lf 12027664488512367419458) (lf 15101272273)) (node (node (lf 119309428007063) (lf 3375445) (lf 119309428007063) (lf 119309428007063)) (lf 12282388627) (lf 1679563) (lf 131407546245323)) (node (node (lf 12819095707) (lf 3506553) (lf 12819095707) (lf 12819095707)) (lf 136901614280857) (lf 1761367) (lf 7449976913)) (node (node (lf 3691307043) (lf 117659958689846) (lf 3691307043) (lf 3691307043)) (lf 11732696719070564040734) (lf 16980386005) (lf 141304291852512)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 10920724719606218145800) (lf 1736788) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5570617411) (lf 69825498701855)) (node (node (lf 954848893111279762) (lf 3408183) (lf 954848893111279762) (lf 954848893111279762)) (lf 4228259887) (lf 128107668906183) (lf 15772442787)) (node (node (lf 120407194837147) (lf 3342687) (lf 120407194837147) (lf 120407194837147)) (lf 103915996881045) (lf 14027448519) (lf 59930565189677)) (node (node (lf 2885984291) (lf 100065759117336) (lf 2885984291) (lf 2885984291)) (lf 105016045559963) (lf 119311441764553) (lf 141303956185273))) (node (node (node (lf 1417373) (lf 3162391) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 138551887888456) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412161093) (lf 140202833862871)) (node (node (lf 87421443301523) (lf 3350935) (lf 87421443301523) (lf 87421443301523)) (lf 16040452263) (lf 58829040083011) (lf 1062977070778040516)) (node (node (lf 4093911069) (lf 3457383) (lf 4093911069) (lf 4093911069)) (lf 105015777091763) (lf 6510223433) (lf 139104127590605)) (node (node (lf 29139809902627) (lf 1376296) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 123709622395033) (lf 17249050861))) (node (node (node (lf 3422740499) (lf 3211553) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 139652339056726) (lf 102816082649251) (lf 102816082649251)) (lf 1026932878649893058) (lf 1843297)) (node (node (lf 18143619768341) (lf 3162443) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 981897982156300482) (lf 136355080077512)) (node (node (lf 2080595991) (lf 3359091) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 102157552558725185994768402) (lf 8523735147)) (node (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022429847708) (lf 14698504347) (lf 140754603065566))) (node (node (node (lf 29139004497941) (lf 3522857) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 136355146301546) (lf 7315365933) (lf 7315365933)) (lf 118211393151171) (lf 17248821409)) (node (node (lf 119307817394313) (lf 3490133) (lf 119307817394313) (lf 119307817394313)) (lf 1482805) (lf 15906513101) (lf 131407411962059)) (node (node (lf 14966841503) (lf 3375485) (lf 14966841503) (lf 14966841503)) (lf 1116994424628740248) (lf 1540282755446358086) (lf 1657385143260282928)) (node (node (lf 100616656707747) (lf 128655075131446) (lf 100616656707747) (lf 100616656707747)) (lf 140200551866543) (lf 16980287693) (lf 3195139)))) (node (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 1867876) (lf 128104984289447) (lf 128104984289447)) (lf 13356277955) (lf 69825364451407)) (node (node (lf 30238247673875) (lf 3522871) (lf 30238247673875) (lf 30238247673875)) (lf 7449468971) (lf 128107668906181) (lf 1603340847750594628)) (node (node (lf 120407194820755) (lf 3473761) (lf 120407194820755) (lf 120407194820755)) (lf 846776247694688404) (lf 14966972619) (lf 7315693645)) (node (node (lf 87650737709102135901454371) (lf 116558433779736) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 105015911276699) (lf 136904298930391) (lf 140754200363192))) (node (node (node (lf 647215) (lf 3326231) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918762827842) (lf 122610245099727)) (node (node (lf 118208171548823) (lf 3195205) (lf 118208171548823) (lf 118208171548823)) (lf 26941189365801) (lf 12175256455500821782594) (lf 1062977070777794724)) (node (node (lf 12684861595) (lf 3391851) (lf 12684861595) (lf 12684861595)) (lf 855785096552530086) (lf 114912791199944) (lf 1067481769849749676)) (node (node (lf 29140078370853) (lf 119858042454056) (lf 29140078370853) (lf 29140078370853)) (lf 11658617006051033448476) (lf 8265118743802991411352) (lf 140754468831420))) (node (node (node (lf 10134659219) (lf 3522851) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 136354072559706) (lf 837765199746654370) (lf 837765199746654370)) (lf 1630279) (lf 1585320401457250336)) (node (node (lf 10330428900450345598984) (lf 3293515) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 3959840803) (lf 5436448843) (lf 136355079848104)) (node (node (lf 6375596055) (lf 3506547) (lf 6375596055) (lf 6375596055)) (lf 101717107974313) (lf 186922681647124) (lf 8523735119)) (node (node (lf 810742502202319010) (lf 128654940913716) (lf 810742502202319010) (lf 810742502202319010)) (lf 34638576148511) (lf 16980386011) (lf 140203706269886))) (node (node (node (lf 10182836931263069331474) (lf 3309867) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992683) (lf 139654620758136) (lf 12684992683) (lf 12684992683)) (lf 117661570228418) (lf 7181475939)) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661720085) (lf 1695823) (lf 1071986469458690250)) (node (node (lf 53328528793625) (lf 3473789) (lf 53328528793625) (lf 53328528793625)) (lf 34638710399027) (lf 12617996332616565440534) (lf 811059)) (node (node (lf 100066833784994) (lf 1523770) (lf 100066833784994) (lf 100066833784994)) (lf 860289795624386718) (lf 1135030266031145116) (lf 3293443)))) (node (node (node (node (lf 110512261243017) (lf 3244303) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104984289445) (lf 2080894) (lf 128104984289445) (lf 128104984289445)) (lf 15235342531) (lf 105784551419033653416149022)) (node (node (lf 47832447000599) (lf 3522875) (lf 47832447000599) (lf 47832447000599)) (lf 11879702699) (lf 128107668906121) (lf 130307766132963)) (node (node (lf 981871590655615122) (lf 3391845) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930791) (lf 16040845519) (lf 68726792429645)) (node (node (lf 15235063971) (lf 125354526933016) (lf 15235063971) (lf 15235063971)) (lf 855787295844221082) (lf 136903762043033) (lf 1153058409375531192))) (node (node (node (lf 1695919) (lf 3162395) (lf 1695919) (lf 1695919)) (node (lf 10994520702001000833058) (lf 138552693194836) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 118209782145171) (lf 3211591) (lf 118209782145171) (lf 118209782145171)) (lf 97318524526761) (lf 129206509478091) (lf 196819964149798)) (node (node (lf 1319069) (lf 3309933) (lf 1319069) (lf 1319069)) (lf 855784546461073558) (lf 6107603027) (lf 909419)) (node (node (lf 10773132750418941878306) (lf 136350717116456) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 139100906021045) (lf 1794139) (lf 210015244632126))) (node (node (node (lf 12013723795) (lf 3309861) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 128657893703776) (lf 1417261) (lf 1417261)) (lf 5302198343) (lf 15101321425)) (node (node (lf 119307280507029) (lf 3244369) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 7315529805) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 3408249) (lf 10805829783) (lf 10805829783)) (lf 136901614297257) (lf 14564368581) (lf 139654017663182)) (node (node (lf 2751782947) (lf 102266795671606) (lf 2751782947) (lf 2751782947)) (lf 69823216672815) (lf 14698586269) (lf 141304224751841))) (node (node (node (lf 117108257235091) (lf 3211569) (lf 117108257235091) (lf 117108257235091)) (lf 15906250925) (lf 1477224663142154308) (lf 811075)) (node (node (lf 50029859676187) (lf 3359067) (lf 50029859676187) (lf 50029859676187)) (lf 11363464594523139899412) (lf 7449747535) (lf 1071985919098699946)) (node (node (lf 123705863954585) (lf 3383707) (lf 123705863954585) (lf 123705863954585)) (lf 33539064487963) (lf 122609976533143) (lf 1851570)) (node (node (lf 26940786663461) (lf 119859250413626) (lf 26940786663461) (lf 26940786663461)) (lf 1144019320927797406) (lf 53332690034775) (lf 3449251))))) (node (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (node (lf 26940786647049) (lf 138550948364346) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 69825498701911)) (node (node (lf 117110136316053) (lf 3506485) (lf 117110136316053) (lf 117110136316053)) (lf 1433647) (lf 128106595147973) (lf 15369789635)) (node (node (lf 50031738707987) (lf 3211615) (lf 50031738707987) (lf 50031738707987)) (lf 99517816152213) (lf 7449731143) (lf 7315742765)) (node (node (lf 123156108116120) (lf 3539327) (lf 123156108116120) (lf 123156108116120)) (lf 11584834533905444192282) (lf 999917878962077846) (lf 25233924152))) (node (node (node (lf 630813) (lf 3178773) (lf 630813) (lf 630813)) (node (lf 128105521225897) (lf 125357748158536) (lf 128105521225897) (lf 128105521225897)) (lf 55530236715075) (lf 140202833862875)) (node (node (lf 10256632915856673923090) (lf 3211583) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 12819226795) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 1946378261) (lf 3359079) (lf 1946378261) (lf 1946378261)) (lf 11437233557518980268054) (lf 53331750395977) (lf 130307900350637)) (node (node (lf 15235113123) (lf 98967321215016) (lf 15235113123) (lf 15235113123)) (lf 33539064504365) (lf 119311307448473) (lf 208915598770236))) (node (node (node (lf 3422724115) (lf 3490077) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 125908377215173) (lf 9371954918371161194654)) (node (node (lf 963870386419859607) (lf 3424585) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691421747) (lf 129206509461699) (lf 136904835899561)) (node (node (lf 2214846487) (lf 3457393) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 5839151123) (lf 909359)) (node (node (lf 99517413499043) (lf 1474612) (lf 99517413499043) (lf 99517413499043)) (lf 851282596235411612) (lf 1558295504352788506) (lf 141304358887615))) (node (node (node (lf 46730922074131) (lf 3408169) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315267629) (lf 136354743648356) (lf 7315267629) (lf 7315267629)) (lf 113812943986883) (lf 17248821465)) (node (node (lf 101715094446217) (lf 3391829) (lf 101715094446217) (lf 101715094446217)) (lf 12550824099) (lf 15906480331) (lf 131407546245291)) (node (node (lf 14966579355) (lf 3539321) (lf 14966579355) (lf 14966579355)) (lf 136901614182553) (lf 52232641470535) (lf 7449976881)) (node (node (lf 3691372583) (lf 119858981978166) (lf 3691372583) (lf 3691372583)) (lf 105015911309487) (lf 15101239453) (lf 141304157634784)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 101716168335525) (lf 1753174) (lf 101716168335525) (lf 101716168335525)) (lf 6644359235) (lf 52232909938767)) (node (node (lf 954862087519248530) (lf 3424567) (lf 954862087519248530) (lf 954862087519248530)) (lf 7449485359) (lf 119310502125705) (lf 1053967672365564066)) (node (node (lf 102814874558611) (lf 3375457) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571364) (lf 14966989007) (lf 68726792478797)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 103916399648923) (lf 136903762043093) (lf 141303956054201))) (node (node (node (lf 1679517) (lf 3211543) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 139651399532616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55530505183301) (lf 123710025162911)) (node (node (lf 100615582834835) (lf 3547567) (lf 100615582834835) (lf 100615582834835)) (lf 16040583343) (lf 58829979623499) (lf 1062977070778040484)) (node (node (lf 4093878293) (lf 3506535) (lf 4093878293) (lf 4093878293)) (lf 101717107957911) (lf 12396644407632502292552) (lf 139104127590573)) (node (node (lf 55528088969251) (lf 109962437656616) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 136904298930329) (lf 141304224653501))) (node (node (node (lf 5570224147) (lf 3244321) (lf 5570224147) (lf 5570224147)) (node (lf 129204361715875) (lf 123159932829786) (lf 129204361715875) (lf 129204361715875)) (lf 1026937276696404162) (lf 53332689952801)) (node (node (lf 13745439023113) (lf 3195211) (lf 13745439023113) (lf 13745439023113)) (lf 3959873587) (lf 1053955576194228418) (lf 136355080077480)) (node (node (lf 4228112411) (lf 3391859) (lf 4228112411) (lf 4228112411)) (lf 66524279119913) (lf 1744981) (lf 7449960527)) (node (node (lf 125905692598437) (lf 119858847760436) (lf 125905692598437) (lf 125905692598437)) (lf 1135011022027194524) (lf 122060489179290) (lf 140754603065534))) (node (node (node (lf 46731190542357) (lf 3162411) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 138554169589866) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 113263121064130) (lf 9445746397715736690848)) (node (node (lf 6789122479188201341064) (lf 3539285) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638579237) (lf 1679557) (lf 131407411962027)) (node (node (lf 8191210140627843104918) (lf 3391869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1116994424628641944) (lf 1540282755446358038) (lf 202317522141232)) (node (node (lf 100617059377319) (lf 136351656640566) (lf 100617059377319) (lf 100617059377319)) (lf 140200551866527) (lf 16980287645) (lf 3219847)))) (node (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335497) (lf 1917034) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 69825364451359)) (node (node (lf 47830433718291) (lf 3359035) (lf 47830433718291) (lf 47830433718291)) (lf 4228243495) (lf 119310502109321) (lf 1603340847750594596)) (node (node (lf 120409073901723) (lf 3490145) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163456660) (lf 16040714443) (lf 7315693613)) (node (node (lf 11208532131) (lf 117657945423896) (lf 11208532131) (lf 11208532131)) (lf 105015911211163) (lf 123709622509721) (lf 140754200232120))) (node (node (node (lf 148439304618014) (lf 3424537) (lf 148439304618014) (lf 148439304618014)) (node (lf 1400875) (lf 125358553464916) (lf 1400875) (lf 1400875)) (lf 11953940561512800755778) (lf 140202699612375)) (node (node (lf 118209782161559) (lf 3227973) (lf 118209782161559) (lf 118209782161559)) (lf 3288719401) (lf 12175328513094859710530) (lf 7449894983)) (node (node (lf 1286299) (lf 3441003) (lf 1286299) (lf 1286299)) (lf 855785096552530070) (lf 123159329751244) (lf 1135037413930401964)) (node (node (lf 55528357437477) (lf 123156577386536) (lf 55528357437477) (lf 55528357437477)) (lf 11658900734477227884572) (lf 9150593986187843240088) (lf 2089087))) (node (node (node (lf 10403094675) (lf 3178789) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 138553095848026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 47833655337027) (lf 1585320401457250336)) (node (node (lf 10330428900450345582600) (lf 3342667) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 3959840787) (lf 5167996997) (lf 1925227)) (node (node (lf 6375858207) (lf 3539315) (lf 6375858207) (lf 6375858207)) (lf 101717107974297) (lf 1531270608053633044) (lf 8523735087)) (node (node (lf 1026915284316102818) (lf 136351522422836) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 69823216705591) (lf 15101288605) (lf 141304359002361))) (node (node (node (lf 10182981046451145187346) (lf 3326251) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218155) (lf 139654889193596) (lf 15906218155) (lf 15906218155)) (lf 1646665) (lf 6778806339)) (node (node (lf 7969822190145161576584) (lf 3473751) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782372) (lf 5436465227) (lf 1071986469458690218)) (node (node (lf 53328528777241) (lf 3506557) (lf 53328528777241) (lf 53328528777241)) (lf 34638710399019) (lf 122610110881991) (lf 679987)) (node (node (lf 100067236446375) (lf 109963645616186) (lf 100067236446375) (lf 100067236446375)) (lf 1144019321196298414) (lf 1135030266031079580) (lf 3326211)))) (node (node (node (node (lf 11275534473) (lf 3260687) (lf 11275534473) (lf 11275534473)) (node (lf 101716168319113) (lf 116561655005256) (lf 101716168319113) (lf 101716168319113)) (lf 15235375299) (lf 105785658228184424664121374)) (node (node (lf 30238650327059) (lf 3178813) (lf 30238650327059) (lf 30238650327059)) (lf 11879702695) (lf 8560262142083443769540) (lf 128108474425541)) (node (node (lf 981886983952629915) (lf 3424613) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307680295) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 11476983971) (lf 128653061865496) (lf 11476983971) (lf 11476983971)) (lf 855787295844155546) (lf 123709622493385) (lf 2072701))) (node (node (node (lf 13825851550) (lf 3195163) (lf 13825851550) (lf 13825851550)) (node (lf 10994736874783114616866) (lf 139652204838996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 118209782210711) (lf 3227975) (lf 118209782210711) (lf 118209782210711)) (lf 11879694508) (lf 120410282221763) (lf 196819158614054)) (node (node (lf 12684861589) (lf 3285391) (lf 12684861589) (lf 12684861589)) (lf 1515577) (lf 5704933443) (lf 8523735147)) (node (node (lf 10773348923201055662114) (lf 138549740404776) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139100906021037) (lf 50033349713947) (lf 210015244501054))) (node (node (node (lf 12013756563) (lf 3211559) (lf 12013756563) (lf 12013756563)) (node (lf 3288703019) (lf 136354475212896) (lf 3288703019) (lf 3288703019)) (lf 5839069255) (lf 17248821471)) (node (node (lf 101715631349911) (lf 3342673) (lf 101715631349911) (lf 101715631349911)) (lf 12148170899) (lf 7315497029) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 3424633) (lf 12819112095) (lf 12819112095)) (lf 136901614297241) (lf 14564368533) (lf 139654017663150)) (node (node (lf 3154452519) (lf 1490998) (lf 3154452519) (lf 3154452519)) (lf 69823216672799) (lf 16980336845) (lf 141304291885304))) (node (node (node (lf 117108525670547) (lf 3375413) (lf 117108525670547) (lf 117108525670547)) (lf 12684992677) (lf 1477220814650114056) (lf 811043)) (node (node (lf 32437539397651) (lf 3391835) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608667668) (lf 5302214727) (lf 1941613)) (node (node (lf 123705863938201) (lf 3408255) (lf 123705863938201) (lf 123705863938201)) (lf 34638576115755) (lf 122060287959238) (lf 2039929)) (node (node (lf 22542605918217) (lf 123157785346106) (lf 22542605918217) (lf 22542605918217)) (lf 9371806279240076607646) (lf 53332690034767) (lf 3482023))))) (node (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (node (lf 10920724719606218145828) (lf 139650460008506) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644342851) (lf 53332690001951)) (node (node (lf 117110136348821) (lf 3522869) (lf 117110136348821) (lf 117110136348821)) (lf 3288719403) (lf 110514274869385) (lf 15369789603)) (node (node (lf 10404224882845128286226) (lf 3277151) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103916265447573) (lf 7449862223) (lf 68726792478821)) (node (node (lf 1335331) (lf 92369177608216) (lf 1335331) (lf 1335331)) (lf 105016045559987) (lf 122060220711062) (lf 25233924152))) (node (node (node (lf 630829) (lf 3227925) (lf 630829) (lf 630829)) (node (lf 128105521160329) (lf 128656283091016) (lf 128105521160329) (lf 128105521160329)) (lf 46734412128323) (lf 123710025195679)) (node (node (lf 10256777031044749778962) (lf 3277119) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 16040452267) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 4093878299) (lf 3408231) (lf 4093878299) (lf 4093878299)) (lf 11437260579666835849238) (lf 5436448841) (lf 139104127639757)) (node (node (lf 8338730055520019054755) (lf 100066832859176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 136903762026649) (lf 208915598770236))) (node (node (node (lf 5570207763) (lf 3440927) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 136353804124246) (lf 129204227498147) (lf 129204227498147)) (lf 125908377247941) (lf 9371954918371161129118)) (node (node (lf 963870386419851410) (lf 3457353) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959857203) (lf 129207314800843) (lf 128108474212521)) (node (node (lf 4228128799) (lf 3482023) (lf 4228128799) (lf 4228128799)) (lf 66524279136297) (lf 6107586627) (lf 8523735119)) (node (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913260) (lf 14967070923) (lf 141304358756543))) (node (node (node (lf 46731190509587) (lf 3424553) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094009381) (lf 138553766936676) (lf 4094009381) (lf 4094009381)) (lf 118210990497987) (lf 17248821457)) (node (node (lf 119307280490633) (lf 3424597) (lf 119307280490633) (lf 119307280490633)) (lf 12550824083) (lf 14027432133) (lf 130307900334283)) (node (node (lf 12819095703) (lf 3187075) (lf 12819095703) (lf 12819095703)) (lf 833265998702641304) (lf 47834326425623) (lf 202317522370640)) (node (node (lf 10846928735012546469922) (lf 123157516910646) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 105015911309471) (lf 16980385997) (lf 3162371)))) (node (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 92919941079177) (lf 1785946) (lf 92919941079177) (lf 92919941079177)) (lf 6644392003) (lf 69825364451415)) (node (node (lf 954862087519273109) (lf 3473719) (lf 954862087519273109) (lf 954862087519273109)) (lf 3154468903) (lf 128106595147913) (lf 1876069)) (node (node (lf 120409073885339) (lf 3408225) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163571348) (lf 16040730831) (lf 68726792478765)) (node (node (lf 3422871587) (lf 1245208) (lf 3422871587) (lf 3422871587)) (lf 103916399583387) (lf 119311441764505) (lf 136904835801273))) (node (node (node (lf 1679533) (lf 3227927) (lf 1679533) (lf 1679533)) (node (lf 8560118005452542083208) (lf 117661971955796) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042054213) (lf 140202833862863)) (node (node (lf 118207768879251) (lf 3490115) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 58829979639883) (lf 1044961022799544484)) (node (node (lf 10478020867438799962132) (lf 3539303) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 105015777091735) (lf 114912858317001) (lf 1135037413930598604)) (node (node (lf 55528357404707) (lf 116559507521576) (lf 55528357404707) (lf 55528357404707)) (lf 68723570810925) (lf 136903761928345) (lf 17249050813))) (node (node (node (lf 3422773267) (lf 3277089) (lf 3422773267) (lf 3422773267)) (node (lf 129205167055019) (lf 125358956118106) (lf 129205167055019) (lf 129205167055019)) (lf 1026937276964839618) (lf 193520556818512)) (node (node (lf 10330428900450345598996) (lf 3244363) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3691405347) (lf 1053962173398221003) (lf 128108407095464)) (node (node (lf 6375596059) (lf 3424627) (lf 6375596059) (lf 6375596059)) (lf 66524279119897) (lf 46734814781461) (lf 7449960495)) (node (node (lf 125906229469349) (lf 123157382692916) (lf 125906229469349) (lf 125906229469349)) (lf 1564735) (lf 15101288661) (lf 140754602934462))) (node (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 139653681234026) (lf 11879686315) (lf 11879686315)) (lf 117661167575234) (lf 1859683)) (node (node (lf 7969714099905612644488) (lf 3359063) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339638579221) (lf 15906480325) (lf 131407411765419)) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (lf 1116994424494424216) (lf 1540278906820018198) (lf 202317387923504)) (node (node (lf 100617059360931) (lf 138550679928886) (lf 100617059360931) (lf 100617059360931)) (lf 140200551833775) (lf 1135030266031145164) (lf 3227907)))) (node (node (node (node (lf 145138219417609) (lf 3162383) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521160359) (lf 2031736) (lf 128105521160359) (lf 128105521160359)) (lf 15235326147) (lf 69825364418639)) (node (node (lf 30238650343447) (lf 3391803) (lf 30238650343447) (lf 30238650343447)) (lf 7449468967) (lf 128106595131529) (lf 1603336999258325028)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 14966972615) (lf 8389501005)) (node (node (lf 11476967587) (lf 119856968712216) (lf 11476967587) (lf 11476967587)) (lf 102816351084699) (lf 136903762043081) (lf 136904768684216))) (node (node (node (lf 1433759) (lf 3490073) (lf 1433759) (lf 1433759)) (node (lf 58827831877675) (lf 128657088397396) (lf 58827831877675) (lf 58827831877675)) (lf 117111478853827) (lf 122610245099679)) (node (node (lf 100615985488019) (lf 3293509) (lf 100615985488019) (lf 100615985488019)) (lf 3288703017) (lf 12175328519692063703115) (lf 6644359207)) (node (node (lf 10805813397) (lf 3457387) (lf 10805813397) (lf 10805813397)) (lf 828762948696850582) (lf 123159329734856) (lf 1135037413527748780)) (node (node (lf 55528894308389) (lf 125355600674856) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665325) (lf 9150593986187843141784) (lf 69826438225983))) (node (node (node (lf 12013707411) (lf 3195173) (lf 12013707411) (lf 12013707411)) (node (lf 1053944578930204834) (lf 139652607492186) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 4899528771) (lf 193520556703776)) (node (node (lf 84122774184073) (lf 3178833) (lf 84122774184073) (lf 84122774184073)) (lf 12282405043) (lf 7315497035) (lf 59930565173323)) (node (node (lf 86441664369572614550798358) (lf 3252619) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 136901614297269) (lf 1531270608053633044) (lf 140203773485263)) (node (node (lf 1026919682362613922) (lf 138550545711156) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 69823216705583) (lf 14698586317) (lf 141304359002337))) (node (node (node (lf 86321931657363) (lf 3522861) (lf 86321931657363) (lf 86321931657363)) (lf 11879686309) (lf 44535120453701) (lf 6778806307)) (node (node (lf 7969822190145161560200) (lf 3490135) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464596172608782356) (lf 5436465223) (lf 1071986469458493610)) (node (node (lf 1297054836638056472) (lf 3539325) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 34638710399003) (lf 122610110881943) (lf 203416228479026)) (node (node (lf 100067236438178) (lf 116560715481146) (lf 100067236438178) (lf 100067236438178)) (lf 1144019321196298398) (lf 1135030265628426396) (lf 3350935)))) (node (node (node (node (lf 13423018121) (lf 3293455) (lf 13423018121) (lf 13423018121)) (node (lf 128105521160357) (lf 117661166649416) (lf 128105521160357) (lf 128105521160357)) (lf 1017924579749298371) (lf 105785658223678075989245982)) (node (node (lf 47830836371475) (lf 3195197) (lf 47830836371475) (lf 47830836371475)) (lf 12819243183) (lf 7969930299079227113608) (lf 128108474425509)) (node (node (lf 981886983818403986) (lf 3457381) (lf 981886983818403986) (lf 981886983818403986)) (lf 34638307581975) (lf 1712209) (lf 110016824868412175078228012)) (node (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (lf 846779546229620890) (lf 136904298930389) (lf 25502392428))) (node (node (node (lf 1204243) (lf 3244315) (lf 1204243) (lf 1204243)) (node (lf 96218878664867) (lf 119861129461846) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 819742003801809042) (lf 3342663) (lf 819742003801809042) (lf 819742003801809042)) (lf 11879694504) (lf 129206375243971) (lf 196819963920422)) (node (node (lf 1286293) (lf 3375473) (lf 1286293) (lf 1286293)) (lf 31339772813353) (lf 5704933395) (lf 7449960527)) (node (node (lf 95119098552483) (lf 139649252048936) (lf 95119098552483) (lf 95119098552483)) (lf 139100906021021) (lf 1558297154224275530) (lf 1720444884026638398))) (node (node (node (lf 801725406134829203) (lf 3227943) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3020251173) (lf 138553498501216) (lf 3020251173) (lf 3020251173)) (lf 5839052867) (lf 15101321377)) (node (node (lf 101715094462601) (lf 3162451) (lf 101715094462601) (lf 101715094462601)) (lf 12550856883) (lf 14027432139) (lf 13355938164155175485482)) (node (node (lf 14966595743) (lf 3449251) (lf 14966595743) (lf 14966595743)) (lf 101716973658265) (lf 14295802005) (lf 131407344681134)) (node (node (lf 3691323431) (lf 109963377180726) (lf 3691323431) (lf 3691323431)) (lf 11732412989545260630046) (lf 16980336797) (lf 1157564759124410592))) (node (node (node (lf 117110136283283) (lf 3391797) (lf 117110136283283) (lf 117110136283283)) (lf 15906218149) (lf 1477224663142154248) (lf 7181459523)) (node (node (lf 50031738724379) (lf 3440987) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740197) (lf 6375989323) (lf 7315742821)) (node (node (lf 88521290514584) (lf 3441023) (lf 88521290514584) (lf 88521290514584)) (lf 11584834534455804051498) (lf 999917878962077846) (lf 3080313)) (node (node (lf 31339370061863) (lf 125356808634426) (lf 31339370061863) (lf 31339370061863)) (lf 1597507) (lf 69825498701915) (lf 3514795))))) (node (node (node (node (node (lf 141841429446674) (lf 3227913) (lf 141841429446674) (lf 141841429446674)) (node (lf 10920724715757726105608) (lf 1638472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5033746499) (lf 69825498701903)) (node (node (lf 810733705035423890) (lf 3359031) (lf 810733705035423890) (lf 810733705035423890)) (lf 3288719399) (lf 128107132035271) (lf 15772442819)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973625493) (lf 14027448523) (lf 59930565189709)) (node (node (lf 2617548835) (lf 98966247473176) (lf 2617548835) (lf 2617548835)) (lf 105016045559979) (lf 123709622509781) (lf 141303956185305))) (node (node (node (lf 147339658756124) (lf 3277077) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 136352864600136) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 123710025162959)) (node (node (lf 10256777044239291965458) (lf 3309887) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12819226791) (lf 1663051) (lf 130307497435301)) (node (node (lf 2214830101) (lf 3424615) (lf 2214830101) (lf 2214830101)) (lf 11437260579116744491030) (lf 6510223437) (lf 139104127639725)) (node (node (lf 1351717) (lf 102265856147496) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 136904298930377) (lf 208915598770236))) (node (node (node (lf 1812127763) (lf 3178785) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 138552827412566) (lf 129205167038635) (lf 129205167038635)) (lf 954875284611965122) (lf 9371954918370892693662)) (node (node (lf 1253401) (lf 3490121) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 129207314768067) (lf 136904835670185)) (node (node (lf 6375612447) (lf 3506545) (lf 6375612447) (lf 6375612447)) (lf 66524279136281) (lf 6107586579) (lf 8523735087)) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429913244) (lf 14967070875) (lf 140203773386943))) (node (node (node (lf 46732801122323) (lf 3457321) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315234853) (lf 139653278580836) (lf 7315234853) (lf 7315234853)) (lf 118211393167559) (lf 15101206689)) (node (node (lf 101715631349897) (lf 3473749) (lf 101715631349897) (lf 101715631349897)) (lf 6863008549520194945170) (lf 1712333) (lf 130307900334251)) (node (node (lf 14966579351) (lf 3219847) (lf 14966579351) (lf 14966579351)) (lf 1116994424628740264) (lf 52232641372183) (lf 202317522370608)) (node (node (lf 96218610196643) (lf 125356540198966) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 16980385949) (lf 3187075)))) (node (node (node (node (lf 13020446866) (lf 3260685) (lf 13020446866) (lf 13020446866)) (node (lf 128104447402149) (lf 1835104) (lf 128104447402149) (lf 128104447402149)) (lf 97322144410151951708749891) (lf 52232909938719)) (node (node (lf 1237015) (lf 3506487) (lf 1237015) (lf 1237015)) (lf 4228243499) (lf 128107132035269) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 3440993) (lf 102815008776339) (lf 102815008776339)) (lf 828761849185206420) (lf 13893198023) (lf 8389501029)) (node (node (lf 6644129827) (lf 109961363914776) (lf 6644129827) (lf 6644129827)) (lf 105015911276715) (lf 123709622509769) (lf 140754200363224))) (node (node (node (lf 13691617436) (lf 3277079) (lf 13691617436) (lf 13691617436)) (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 100615985504407) (lf 3178821) (lf 100615985504407) (lf 100615985504407)) (lf 1450033) (lf 58829979607107) (lf 1062975421309026468)) (node (node (lf 10537361557) (lf 3359083) (lf 10537361557) (lf 10537361557)) (lf 105015642841239) (lf 123709085573321) (lf 1135037413930598572)) (node (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 9150593986187843240136) (lf 16980484285))) (node (node (node (lf 82814444134824463330082835) (lf 3457315) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167022243) (lf 128657491050586) (lf 129205167022243) (lf 129205167022243)) (lf 1026937276964864197) (lf 193520556818464)) (node (node (lf 10330428896601853558792) (lf 3260747) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3691405331) (lf 1679437) (lf 1117020815994978472)) (node (node (lf 4228112407) (lf 3473779) (lf 4228112407) (lf 4228112407)) (lf 66524279021593) (lf 186922681647172) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 125356405981236) (lf 125906229502117) (lf 125906229502117)) (lf 34638576148527) (lf 15101288653) (lf 1153061708313116862))) (node (node (node (lf 46732801187861) (lf 3244331) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 138555109113976) (lf 11611234469) (lf 11611234469)) (lf 117661570236615) (lf 827491)) (node (node (lf 7969822190145161576596) (lf 3408215) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 1941709) (lf 129207851638955)) (node (node (lf 53328528793629) (lf 3441021) (lf 53328528793629) (lf 53328528793629)) (lf 1531963) (lf 1540282755446259734) (lf 811091)) (node (node (lf 95668787273890) (lf 139650191573046) (lf 95668787273890) (lf 95668787273890)) (lf 140200551833759) (lf 1008926177527169180) (lf 3260675)))) (node (node (node (node (lf 145140366901257) (lf 3211535) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104447402121) (lf 2064508) (lf 128104447402121) (lf 128104447402121)) (lf 13624729795) (lf 69825364418591)) (node (node (lf 47830836387863) (lf 3440955) (lf 47830836387863) (lf 47830836387863)) (lf 7449600047) (lf 128107132035209) (lf 1603340847750348836)) (node (node (lf 837756402579759250) (lf 3375461) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772796951) (lf 16040714439) (lf 8389500973)) (node (node (lf 12013838499) (lf 123155503644696) (lf 12013838499) (lf 12013838499)) (lf 855787295844221098) (lf 119311441666201) (lf 1153058409375531192))) (node (node (node (lf 1695903) (lf 3522841) (lf 1695903) (lf 1695903)) (node (lf 58827831861283) (lf 136353669906516) (lf 58827831861283) (lf 58827831861283)) (lf 125907571876035) (lf 140202699612367)) (node (node (lf 118208171532435) (lf 3342661) (lf 118208171532435) (lf 118208171532435)) (lf 1369121227842879528) (lf 113813212455107) (lf 196819964149830)) (node (node (lf 12684894365) (lf 3195245) (lf 12684894365) (lf 12684894365)) (lf 855785096552431766) (lf 5839167571) (lf 1957999)) (node (node (lf 55528894341157) (lf 128654135607336) (lf 55528894341157) (lf 55528894341157)) (lf 103916399665309) (lf 9150593986187708924056) (lf 210015244632158))) (node (node (node (lf 10403111059) (lf 3227941) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 125359358771296) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 47834058006599) (lf 15101321433)) (node (node (lf 101715094462613) (lf 3211601) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 5436448837) (lf 61030076801099)) (node (node (lf 10805829787) (lf 3375481) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 186922681532436) (lf 140203773485231)) (node (node (lf 1368103) (lf 139650057355316) (lf 1368103) (lf 1368103)) (lf 69823216705567) (lf 16980336853) (lf 141304358969569))) (node (node (node (lf 99516071190675) (lf 3178801) (lf 99516071190675) (lf 99516071190675)) (lf 12685025453) (lf 44535120453641) (lf 876643)) (node (node (lf 1269787) (lf 3539287) (lf 1269787) (lf 1269787)) (lf 11363446580124630417428) (lf 6376005711) (lf 1062978719843958954)) (node (node (lf 1297089471455674396) (lf 3359103) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 33539064487979) (lf 119311441649815) (lf 1859763)) (node (node (lf 1384489) (lf 117660227125306) (lf 1384489) (lf 1384489)) (lf 1144019321196232862) (lf 1826911) (lf 3416479)))) (node (node (node (node (lf 13423149193) (lf 3326223) (lf 13423149193) (lf 13423149193)) (node (lf 128104447385737) (lf 119860189937736) (lf 128104447385737) (lf 128104447385737)) (lf 1613893) (lf 123710025195735)) (node (node (lf 47832446984211) (lf 3277117) (lf 47832446984211) (lf 47832446984211)) (lf 16040468655) (lf 8560226109437932765320) (lf 125909316706469)) (node (node (lf 1286173) (lf 3506533) (lf 1286173) (lf 1286173)) (lf 11437260579666835947558) (lf 5436465225) (lf 139104127639781)) (node (node (lf 15235080355) (lf 138548666662936) (lf 15235080355) (lf 15235080355)) (lf 855786745484361882) (lf 123709622493337) (lf 208915598770236))) (node (node (node (lf 1543675923) (lf 3277083) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 123159664394326) (lf 102816082665643) (lf 102816082665643)) (lf 117111747322053) (lf 9371954918371161194702)) (node (node (lf 963857191877664914) (lf 3375433) (lf 963857191877664914) (lf 963857191877664914)) (lf 11879678120) (lf 129207314784459) (lf 1612349146315407398)) (node (node (lf 1548445) (lf 3408241) (lf 1548445) (lf 1548445)) (lf 31339772813337) (lf 6107619411) (lf 1040495)) (node (node (lf 99517145063587) (lf 100067638165556) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971885) (lf 1558297154224275482) (lf 1720444884026638398))) (node (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 139653010145376) (lf 3288703013) (lf 3288703013)) (lf 5839118407) (lf 141302345490593)) (node (node (lf 119307280507017) (lf 3195219) (lf 119307280507017) (lf 119307280507017)) (lf 12282388643) (lf 13758980293) (lf 131407546245347)) (node (node (lf 10671579287) (lf 3473785) (lf 10671579287) (lf 10671579287)) (lf 136901614280873) (lf 118761551593620) (lf 139654017433774)) (node (node (lf 3154436131) (lf 116560447045686) (lf 3154436131) (lf 3154436131)) (lf 11732696719070832476190) (lf 15101239501) (lf 141304291885280))) (node (node (node (lf 99516339658901) (lf 3424565) (lf 99516339658901) (lf 99516339658901)) (lf 15906349229) (lf 1477224663142137864) (lf 7181459491)) (node (node (lf 32437673615379) (lf 3490139) (lf 32437673615379) (lf 32437673615379)) (lf 101716973740181) (lf 7449731147) (lf 8389501035)) (node (node (lf 123156108132508) (lf 3473791) (lf 123156108132508) (lf 123156108132508)) (lf 11584834534455804051482) (lf 122060287959190) (lf 25233924152)) (node (node (lf 26940786663433) (lf 128655343566906) (lf 26940786663433) (lf 26940786663433)) (lf 4765294659) (lf 53332690034719) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p2466244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31ee29d853d15592a9e3c18aa7064131e63388707085e1a4263bc45b0ad931d6382879e98e707741914c7185961dd2637c3a1061531b63d5839698d719c4634c6fd0d21319e003885b0fd3259c3f44ab7956e00ca439c0990ad91fd643984b10fea234a632cbd708f12a8622d85290eca2a8449e4c6385860c82630c6dd0db613542584c5f80d20bd25bec06d16f92a8e551892298bb156c18848099012009a62dc3a118b3306c3d04a8f951e256a62bc53718ab01b42a84c53885a1a42628c34d0f011f9e5a786908fcb1f9c3f24c4f8efa255c40088ed189b116c2b44c4b8e0a1e72624c77d00da311e4b087fd0aa1311603682f4988719c43828c41885a30fe3488a8f123530f637f8c3b8f3a306e60d896a987310b4348891d0a9d30de11a82370b7e16f407e8103095e12ac55648c992ca23221e3c41309be11321e2c3c700520f1261ac7a112d220044bb8a9c9867016405e4c3189c21322617c4eb088d30b652b8591148130ae6158a210b222872615c5950b4e28fa614c4eb0899309e1a4801301a530962e5858500ae177408b4abf8bba2afa611c469083930862c68580983f2b9c3be4c1d8aa6238e4718c1b8fee30664ac877c982f2e743be48c5928a231260ac95f0ef9304e37d86a89823197c0794c0f8bf2193a606c3d31761302e5a28958981309ec0174c078e7e2f8a602c3610f25300e1b0879098032e1c48b4bff86761e4a5fec7ab0d552fee3ce8bf9967225a25aec73f16b92fde4b7879c97eb180c5d88bf3963e15a25f8c95d11e12fbe4bc88ec97db2b0c3db4beb961e245a5f4c03307ba229640d893b11492f9e0eb86bc913b259c44e4be58cee2f8e22d86b697c31a043bc4bdf905225944234ba389ee2e8a5eec55d062124064b2890097b7242440fc0330fea207a5ecc3a706fd194e294865297af248c4bc88be97ab14fc2fc85be97a71ddc3794bd18c062e325e7c1150b952f36471896d12192f2e16182f697930d543ca4bc7882211aa434c115073d1ffe3ff886890cb25744324bc59672245a5e1c169054e0fda5e0c4430d512efe546887e977b2a344724bbb8e7e2ee633786b6976f19bc35d4bb58cde1cfc35c4bb385ba0f9c1cc4bb18c061eea5d7c7b9175b2a8c4bb4bab9672242a5d4c2a700752e9e3fc890e95872b0c4bb4ba586aa1e4a5d1c4f90f6d226e44d83b2974325b443e4b3b96761eda5cfc61f0afd24664b68918906b245441a4b9d8ff2256a41cc96510712e6e39f87b897331fe44ad877e972f1b1c5a14b9582d20fe25c9c2d70731205e0198107102e20ee4b3883a97231c3c5844b8f900225dc5c6c73f0f6d2e2e2b485030f6d2e263a287b6970f20044bb87ba970b0ee41cc4b8392ee200449e87669703257c56e86b896ff11140174b7d8a6e154a433c2d506aa0cca3fdc7fb10cd2dee3188b79898a172a5bbc72b005d2dd63c187a116e725645b8c96d12d52dbe2c5879496db162c3c94b6b90fa1fdc431820696c316445b04b698b2a1e3a5b3c7f712492d962fb857e96c7161c5b0c6290afd2d7e31a858496bb20044bb87b896b7131c2e548858ffe22125acc8e30fee2d5e4ac878096772cec3c04b558f0625644b6887d05ed2d4e16a835106692d462a987fd8ffa23a25a7c553123b24744a288e6969b0bdc5a5c8e9169324544414b4791822d164b688e296870d7c3ca4b4195a6220259fc7510f712cf639f87850f722cee4ab8b3992f225da59bc785166b1adc599cb0f12ad2cc64ad895d12812cbe3bb830a965b18cc2c24b2b88b21ada594c66f0d2921764aa885c912720044494b279002255c3c148c78ffa231a592c71f0f612c8e2d0878e9643117c2b485050d6d2c7e4788b1d92ba25f245dc95511752c6e33b87748c1714fc305845f0ad12c6622886b6962f16242c04b158f062b96572887c96270b541aa833496230b141d382f2961f25e44914b0d89d600ba585c42d0d292c263378692960f04fc2f984e109de1bda582c7d70b561e4a581c5390ee92c062c5857e95ff0a1411c4afd919225944574afb8d5a1aac276844695f3145c5774af7849e1be257ac6710dfa1b6a579c6710e0a1b62578c969125f25e44974aef855600ea430c92312f22182576c23f07352bae1f583e900752ba6342877895cf2464572c96d12b12b8e050809f15292b864cb806d13992b7e4468add928a24a256dc05f0aa12b660d386ae95af0fac31e87d095ab1a44569c7fb12392b4604c8320959f077418f4acd8ad61544565cac311d92b2631c8ac78c6e00ea562c7f710fa0bd2561c80111c12b0635786a90d860742550c80115412aae00381b715552afe2ed802e957b1bcc37c827f1577138c0174ab98fa61f3255bc8171017009c3f5c7eb10152ad639c86b88fcb1f940034ab38d0e131c37b4ab180ce2abe0378aad800e2aae01387e512ca2022554c783063e2a9e4ab888792f2221a552c8ed154720044ab877c9543248c35b4a9f8e4e1c940174a9d87a61ee254dc42d14412a662318a978982107254ac1e103c62a4e00380330fd2259c40b4a91902e00ca547c79d151b1fe44b74a8b8eea1dfc4a4897912ad2a2620a84130de12a1e1ab80f2950b02cc2c04a8380fa157a540c43d0abd29fe041855e94fb07343564a7b94f2276c53d8345039a26a253dc33b061629e64ed8a778682270a53ac12f005d) (q (ReplayFast.packedGroup 6 0x38ee12383969b4336840194e3984e6094a6f5c45b1bd538de31487cc9c6b0ebc3d04e33852e0a5418f4e318c121eea717c069075e0bd2408c027120e2042716c60d0a7e15a2715c76f0d2138a637f879e91872574461847c9c4f11442bd4de79bce1d92712cc9f17f32fe4698440988121ada3f4c7e9000d22d648388b48fd70adc01387eb10f1388e204846097a72f4c1cb48b392aa22ca710c24d072d22c64b388b09c3f1b1c70ec5ad0f31386e36387909c33014c097808a9c2f06740cd83969c2b00642d680f29253075c3be895f128a24a45da496b874225b44b5879e9c2716b43ca4e1184de0e5a707c60319f53836150839e914b078433d86b887bf1d043a18033114a0f7a3cbc6c70b2a1e5a705c5fd193d3826123839a9c0f093c1cb4e0588ca1602701c5f70f6d380616b83969acf0b946b34dff88ca15ea6fec6330fa137ee0eb82269bd737ac35b4df9883e147424e4df78d861e4268ec765124734744914df58d8e33b26f9c6c70f2937c6261841c9bdf19dc51a4ded8a7e28ba6f5c76f0ad937a63b38de78f3e37965b8893e9bc711043544815873e0e5c0988abc8e5f259440a874100651cb6396802d0e5d378615b8ddf8066368443b4ddd953a276a6edc02b00521cc26ecc4e1005d0fd60b2816916010fce1fa803507e5375e22d877d198a15ba6eac96f121e35d43d0497792ee2a726e9c7711a761ee26e8c3e515f1373e2f585e9005d37362f285e7005d372e10e821b09493726015802d078537161ad80b31b8a03cc6e3c48d0b01371609a817f02ba15fa6e1c16907ed370629487390dfe1d92599c77f16661aea6dfc30f061604ec0444c398cde30e26dec94b0ee936ee23a864c9607070435548e991d22c0c48a89509b7310b45034db78c7a36d631d803a9b6714e465e4db1826200ba6d7c3ed007536b616282c313b136ae19e89da95ab10b456a8b029b5300ec1f7863d0f99367e0da8d9f1a01369e0b285849993002c0068d6298e331c46648cc09b4b0b146d1c45b16cf1dd45b386b69b43259440a4ad595aa253a6cfcb4105e5367620984ca9b371adc5f586909b331dd466485689b2f1f8c3e44d958066028c40d893b105d364e16282f2923b153c48e86949b2335942b44d8f885a11e45a3854e9b1b069c5844d8b8e261a4a6c4c0c91951361e3e987c89b0b19bc6934d8385ba0ce26c0c70f085a35fe3ce8bbd0a9d23964ae88e49afb159c23e491b92ba246a419c95d106534ee69d897e9af71bbc2e54d7983321a2a6adc70f1ab535de4ae88c29aeb04a43274d738cee1d246744d7191160c82448c8ab112135be0058057193535b602d81169ad71ce435b4c538cde1c3c6294d6985ba1de26b3c0570731359656e88f2964f2c9c4914d6385ce1de258ec7750f6e2c744a64d618bfa2e326afccf91775249e3dd892712f935763878c3a9ab71e744b7892792ba249c5dd4d5985ae2f826abc69d0ef1355620f8c0a928725144a14d5388b63546294847898171df4605854e9a9f0b6c3bc4d4d8bfa33ea5a4c8e916920bd26a5c7c90e6e352622d8bb89a8f1bf464e4d458e7e116c6a1cbf30f6d0c7618e86bc903320640194d41813231da59acb350ef923c6487895d11e2313269fc45b1a7b15a44798d3b928a24a435b4d398066206c49d884d02e934de16a87789a6b2eac3274d3387a60b2c3dd8cdf0641244e48a89129a631bfc3ce4d2f8016045464d4af195e21b6a696cb730f4d34ae21a86c89a53131c55983950b95349e38786909a4b0e9c3d04801924620044b4879c9a471bec68947f78fee25ac3ce4d218efe1c3c5474d1f961e25a24bbc76512ee34764bc893c9a37020c07a4d1997f21e8268bc79d1a2b2fe43db4d13951e1dfa688cb8f12d1343e39f8cfa9a1b2dc44864d0b86b603ca57bc7390cee1ada4adc95b19cd21f63448af68ff3243448787f70ff221f446182f708fe341602f8d049a1301f41884c2181663082683c36701060daa682c41f0abd340e66587789a0306d45844cff8dd60e7a67ec599180933ee5d687b699f3249c3fc8cf792fa1eda67acce7171e242a679c75f0de133c637d869099df2c3c470495b92b61df2676c5950f2933ae03682f699d3077435c4ce78a521932672c1dd0eea1ae45b3cb671295338e5f6855099c30c7c66fc97d111725744454cdd92fa336e4ae892699b30d043bf4cd780da311e623878299ab02cc0794cd3824e193a668c45b11db14a42b488ed1002242c3264ccf91ea24544474ccd98e20c7c4a5896d1111252640089490ee9332e004800b0d153326477896d12952e9e29b845b085a15a4565854e92b72e9c4ad4cc787421e82566c537159933165f7895699872d646544cc1813215aa65fc8e101322004476856a997b10b42a74cbb87420bca65cc5370a9d32de2948cb58bf21932659c7370d6d32c6228849e995f1cdc3e44cad86b20cd260fcc1f161532ae1af8790995314dc2a84ca78a521ce43b24ca5983e1a4a651c537151532863c08957100225dc64fc7490f6d327633886929937132c2e54b4f98a610b45a74c998d161de264bc7490d6d325639d8c938c061eda648c5370aa22ef43d24c8f85962b3a546ca8d123532361aa82d50615322e2948764991314a43b64c8788b61aea642c7490d71320e2158690990315043f24c7f83f6033a63ec1dd0d75) (ReplayFast.packedGroup 6 0x1b0479489c7139a3cc44e2853711d93ca63608f29145e287c79fc5371a893cf658f87b69e531b0429f8f291a8a2882794c53f058a1b043468f3d1e5215a279ec84513022e32794c53f08b6286c39f87b712fa2604472884112263bba787cef91e1e3ca450b4f3b9cf60f4c19e8f3983ba3cca794cf2914313cde3608cd114553cd65f7890b19cd3ca679489c29e67337c7544f318d82116c4e24d3f8cee34fa794ceab14163ca45064f2f820e01cc412883c9e5b0f4c1904b1d8cee1d2458e4f2b92f61eda794cf290cda3cac33b8f289e5714fc5c6897d17e215a422d8a071426110c360871f0d513ca629f8f27858a22ac792c97b17193c3e78789c29e431d246a64f0f9432282c4d48eab1e1e3c844be8f0d973a3c32791c43d08393c8650a834b0f6e1dbc3c0895717de1acc2b44f1f8a7e3c764558c189e3714fc5064f198e92293a77ccef914213c5e33b8a609e2b1d245304f0f9e1e2832789c3d707aa2ada787c2c50a7e25244ab8f0f0efa26e2788c77706653c3e162853f1292255c786ca151e170d2c3bf4ef99d563be45054f098192193a77ccef914193c1e1658ed69e0b1e4c1ad898c9df33be45074f038fda21bc11d4f018b4a3bfe1ad87929df33be44e14efd82062ab277cc9a91df20b1429f866f115625ec3dd8a189df306d4162853f0cde252442188ab1b32242c43d8845109e25ec2b58ef914313bee412880c9df3053c1ea87b70a06203c42685bf0c9e03f41ba81750692364a77bc5ad0f253bd652b8a410bf22932779c34b058a14dc3c0895912ae25845a288ab17de3bc648985691ddf102c3264eed936229440da834b0f023b3c4ac4eeb8866001c45b440b881615442a7806708ea135c7714ee9858a22aa773c143008e04840824ee586b61e42771c433115e3b8633d87e49dbf0f5475b4edd905a206276dc2df03dd3b6673d8ed7915625ea76ac66f10812f7e0a180fd020605d45ef80a29da71fcc42648cf82ea12cc467884c9da3001c45e4ecf858a2d145d088ab05ee364c339867500de019c1d187e510123b36217854e9d9719bc6724ec98fda2332763c77d1d7e2562762c9cb0bf22722761ceb30efd3b065188a2f0bf228b275fc66f11553af642481749d77265c75b89949d73211c0ba4eb78a7219343278ba3101e21340ba8121024e16fc2a888e511f93ad629f856a9d6726a41a589c29d631dfc757ceaf068a0d2c4df4eaf93460d044d24eab9d563ab4525860d147d3ab62fe860314793aae52f8a490bf22952754c2cb063d3a9e12086f49d4b142c28a84a29d47003c20c8580902b093c40a4ea18a4e148455b4e9f813215ba74ec9e90e0a279a74dc16302313a664f58a011cf629c274bc0390a223a5637c88f504a13a4e6e0898e9d23059c0614e8f8a2a11c2642c67719093a3674489f09d170f4c4ed4e899cf6276a741ce8314da1c145334e879cf6327c4f44e858e721b62741ca6d1cfe299a740c66f0e0a1a4273fc6710d2139f6340894e9cf70f4c3dd4e798a52004c23e4e778a32191473ac0350ebd39ce28c875f1ce300d43234e6f8d12190e16c87788c7f190c01b863e9cdb1a1c3bc4e6b82ce02fa734c4350939399e0b380c49ccb1ce452c4e6385b21de40cc830a9cc30c3418982d903a5397e37f870f14c139764ca809913c5396e00681a109921be272cc6871ca71a240074dc592f217ca6dec43d001d25e609e855e929f17544a7496d81720cca4aac413087225524a6c00905b625324b3cd250f3a1c3c4e74965874e1c3c4a8895d977e1e7a2b2c5650645255637888f50e69237e0ca88de92a7261c1ad89be92a306d4588494f8b8a176447a802e929b01f44a2c30f061a09ec0e9493b836a0bca49bc5a30f2a02cc6e28b1701e212142af491585be0b8400749078d0210f447fc4c7083923ee2d088f98d821e5247ac6f104e61be246fc26f03a123760d98b0891530a6472940279152009a003c8a9000d20c645488308067241c01947f1920e1fc2468c90711a1203e49d880e8fe724ec3f947ef92761fba467c93b119d1fb64aa87ec90af255442b482d92aa20b2412c9551049201e4aa88068a93259c2a448cb92ce24da456c967119521b64b3886c90ab259c42a481d92ca2072435c96510d520a64b288289083257442048ab92da36f244cc96d11f522564b6889490eb25e447c426b915609aa40dc8ab1035013e455804e90a322ac44c4837915620da207c915081d04b648a812c909f245447f4845922a23d20c8c94503211dd64a98774908725443ba4841929a1dd2410c94f0ee9152646f8548903b23742a4440f915a103a135c87504d506464278190903721440c84155908a0552096c8430259204e420812c809f20840274033903a00ca407c81b0065009e4098026901b203401347f3901e009a003c7f3000d1fc63f880068fdf1fbc00347ed8fda001a56ac67115a90f7e39f83de9b3719bc6cd4d0380b6340a72bc73917c9387e1b18e1e9c2b0d8c70a4b8585ae2e1257fc6c119d9096e12d8afe9b3b137c6ce4e558d861e52729c26d0575394609f85f51c9f00b41e54e4d898a1bda58dc3cd175d252e4b6894b1635392e26286f09c93131428d4e47867e2b4249ac945126934b669687809c8b006407a487f92ba21fa498c96d1261390e22086b09c83058c1cc4e3f8a7e28b271eca9f0f61))) (q (q (ReplayFast.packedGroup 6 0x131c79186ad08ca1b427bbc9310cee3dae36d84d50db93d863038609137629bc1a5877f12b22e847b4891914ca3dac1d28f6112ae2ce44af89430f720f545488f6f10153dd641d886d04760e0402081069ee71a0439186ae9ee3004c23f4f6f8e22149c3b24f61836a19bc68087531ec119460ba86509edb0d2c50a4f6b836a2c546c94697836a1a5a7a9c97d17332e6450a4f379d662e62776c1fb142e3aee2eb8a08902f0a4440b41fb83f6270a476c67b15251d3e33f87e915220f543a787b883f707ec50746d58cee2962135c73b153907ee50c81fb11da26a4135834b0daa17f43048607145e294c7768a4d0f0225644ab8961168a2e8459c89131d762a4440c8da1108e3cdc7b48c550a9e1544037880b09ae3d4a7b4c34b1e870b147a14f37945e0d2c162853b0a7a1fb40d482f71b2601bc03683a302ea202c78cc5270ca91b564d4834b14121e044ab89611672244c3db86d51dda293452987371e6e3c62776c34b0f0225645d089190ef60b140da8eed1d6f0bdc3b7854d0d291b563dd83d507ae260c75b426b942e09ac7a486d49ecf10142194f638b321e4c1ad8f5f8e7e377275dc3d50f721cdc3a78f37149d2d360d481b118f51b565068a150f6e1cdc3dd83d507ae0b141b78a090a721b544c18f5f0b32266475d8f37121e24344cd884111321b5c2de49838a720b141a4806d18aa23844758875110a16fc1ba82f48dab06d436a85990b2a212475d898f121e10b4472854e90930d2415846d58f260cec1588f051d190ac60368b4d18a909ae4c0891312f622644be88e5058a0dbc7b18a3714a214e42fe884118aa16fc2de866d01fa040c08084a71092298c1358a691e6e1c7c3d886f7027e09c415285ef04a213ac0ca86ae84d710344bd8899130630dc33f84ab095a1b543f487e510122a441d181b1056209aa424c40d0ce219d43f480071092234c0ba865109a213cc2594f639e923d8c5064f658a7614f43f24f639302244c4be88e5141214e462a8f5f0b3216543268529131d3d7e7828f3b9e76276a0fdc1fb141d20763a487b883f707ec4e147078a8e1fb20fdca1903f623b438389a9103a28441a582c50efe25647af8a169ec31a5454884db10153d7e0da834b17420bcc1d08f5994263d2e3d885eb153d2076508881d1e9317f4506481d942a19bc0da82c50b161e4c19d81ff1e491c1e4d48a1903f623b4162881d0e0e17dc2fe8a4d14a219c40da858b0af61e4c228833b03fe249464b4ca18b161e3a383c70712f6327a383ca11036a19c448c86930e0e1a5416288ab112a152c3a487b712fa336c64281d9141a1d243db8981122625f466d84030a8e1f944578f4b08612076162854b0ac20d2c65085fd149a19c40da877f12b224645d088ab0d261a5417982f7008a1c1c3848403074a20744044d05836a07fa650c34b194107fe48c8ba10d2a341417b41fb83fe3d240fd8a5f14ba26cc5258a5b139a3bbc1a586110c263d6452c4f5d8b1a3d6e059857e83f73d242fb81ff11da3d6c2fe86090c0e26c44e58a5314a20d2c7778a4f03f616243a486770efe257c56e8e270d6d07ee7778a4f0696287c3c0895912be258456e883517420b143a48677190a1adc45581db03b2114422a88190fda012c022857b05ee16340fd80cf13293d6e7a481ff14e226f45398a5513ae3bbc1a585fb0bfe29b47acc77f12b206444af4f578cfa3d562a288aa9ea705d432a419195ba0b1433b88ab0a8e15147a886b90e9a20643f68237035206427a8c1db03b22a4a7a4ca1903fe3d2450b4f4b8a8a151c33b8749058a321435b81db03b211643f687f90fca20641eb837f074a0e8c7a588089e933d247a7c97d173a3d363be8a149e97148c3264f498f6e1d247778a129e8f1ab4354827d03a13d1605983329e870e8c0d882f283ff23b450b81ff14323c865068f0f8bfa283a777ceef1b9d07fe0ff89c28ff3151c2a28101152507fe162858b0f260cec3c786c11e1e297c4de8a2b0a52373c3268eef121e24445368cdb128619dc39c86b90ed607e40ff87f89e1f162c3c78b8d1302244c50786c11df31934779c529140d3bc62948a249ddf1cac34087b104f609c435786f30dee10f42898c3091db3be478788ed142d3b7e29b897d130223945f88ef1108123b63468eab11da3b7c5388a5f137a292451d8ef313ad3b7e4768eab1dde28b452289af147a272451f853906961e044ac895712c22d1444c8b39122615442df87bb00da040476f4eef9d5623b477789cd13a6272c7908d4d13a21cdc79b4eef858a3d1429f8eef1e86296a7a2ca2f14a214dc7a1c77d12b2255c4558bef167215a435987b69ddf0b14346853f1dde1eec3db83d707aa1cdc58e8f371e8a3d0c5344eef8a7e25f44c088e517e22e7442089130ad21df47778a369e871df44b08c4912263ada79bc6810e3e1bc43d884e11e5123b675588ed14be292451d89d70a6e0b1479b8f3114da19dc6cc88ab1292114422d88ef121a2384515856b0c9a193c2a8854f0a3a032420f849b0b5a268244bc89711fa30dc1be48ed9d5623b45168a3d139228fc29c82c51e863cc458e8a429e871b0467a8a1c91db3aac4768f4313853d165178a350a7e2c727a1cf311d563d0c1628a2f149e14dc58e4f43858a3cc4755853f1e832c745094f318d021c7c3d886a909d63ca609f85ee91db) (ReplayFast.packedGroup 6 0x1d247ba44a987aa0f5c16283a70c0e1ed440c8a910fda202c7ba84a90e1619f436c482790fe0e9c16282f50b7234944b98913104e049c32786031f1d3fde2c585a51325209e6928973122625a459c889307aa0f5c7cf83a710fe364c0d482c505ea3d0c4078a91104e3dd403980451feb19dc4204ff392de34925cccd25173225ba7f8c4430d613fbe48a87789fdb06a45564feb8a86011c2b54fe9858a3d0c17a87f300823f9e41f8106962b2c547b44fc39f8628627f0c1450c9d3f0e0fd8fc31fc2283a7f2cfc512f53f8e41c88089fb70e9c407883f1a4a0b144b7896910fe224c7ed837e9fc334944b48b390f76181c30487b9074e0b14449837d05220dfc4b7887f11ca16e47e7880f152220fc083806f05f215440c48fae9fbf01bc17c4fdd8b323d6a7ddc1a91f753f6e162874f05ea019c0834fd980de3f5e17c855103523eba7e7c53d00ce15427e1c1fb1f863f3c5074fd595ba20827e9c7930d8216c25c5c61517153f46281856897e718545f98b889f9f26a4692896916723ef41a48e8b131a3e945e88a0a9f1f3e3c7454fc39f8626e47e6cc1b1a493f0e7e18a5b1f970d2c7e4c77f1f8f25647e2cb711a493f0e7b68fbc9f8316140eb8fbf88a21af27decd2512e6244c4b48b3912de21fc47283d507ae0b141d38d930e9e3d0c17a81a900ce3eee2128f9f8c0e3e7a212cda1084a2a420fdc1fb13853ee67cb87b09f6f36845488faf188e153c2178427101201943f44fb59b422a447da8faf188d3ed60358063084b202421287e88ce719d433987e89f67180c7bb41fb941e07ec50b4fb198aa3ebe29d853d0fd13d4e20f86ac9e671a043554eed83ba3ccc3dc4b65911225ec19087bb011e2d92416c78112b22e847a1874f12c2244c4ab8b3903523e047a983d707aa1ed47c341fb9dda20b40fd4fad80de019c404880d0fca201c0ec8017040d20b64168a189f5716b47c54fa98a6e29227d2c5991dfd3b3e083837e905b20b47678fa51d6626e27d3cbad0f753e96767882d1ed93e862288bb89f0f3e840ba864e9e330b143c0895917420bdc0368f430e9e258448989571672257c3fd87b90f76182430382951b42211c40481751e310a56145829504093e063c0895716721eec30386090f7225645d0874f112a2d140d482c51f123e0429d854f080a22aa7c0c7ef0fda20fc40c810705220e0a7a9c78112b22e843a7895716722d143db87b90c12181c1ea8da1103220242128f890fd93b3e41685b913523d4c7c085f70c12181c3018a1514161e044ac8fa30f6a3b3c7c38fa49d9f2e8448c82c5036a3adc7674fa58f0225645d0874f112a0b143d883a106fe0df47c488169f471e044ac8ba11e861d3c4b08913168a0b143dc8ddd07aa368440c8847101210947c487ed03520bdc0368523931a05d405986550afe148c2cb8a069f1314f40338c46884b14ec212854e9dbb0c847198edd01493e067a982c50f760f5c1ea8a150f0225644b089191742244c3a78f430c9e3e840ba8f811f113e864238da11f3f2e8c3264f8980da0bdc0d48f889f3b1e0450a482d935220b419e834913b626347c68f050b5a282c5038f9b8c063cfa7ccc97d171920b639f882c9f0f3e1c7cbc72b157d3e1e2ee8f869f2b327c5094f898f620e8403682f511061ff44898c550aae193c3268f6502e6135c4044f87953e3c52424c73b142520b64d48f890c12181c301882d1f0e21227c9c06d085a155a424c7b907aa2a741628ddd1416203c5488f8d105e01b455f82f710920964441853d0ffa20d40538557019a033c0b980131016281c217859514223e2e360878e9f0f25f448d887f1f0d20b67c486030c0e18244d481b5035220b47c54f9183ae32127c5c7b907aa0b146ee8a111416206455f872b0f620e847c6806d05ea220c3fe8c550a7614f43f6482d93523e2430186070c1225f443f874f12f6225448d81b103520b142dc882d07aa20645488f810f620e8417a80671eea3dfc3f6482d92fa246c7c0897d10fe1d3c4bd889511160b142dc87b107420bd41bf806700da041c41e882d014a0c84505898d1f16276a7c4c9a90f6e25f448d887f1e863e247c383d70f6e06d44be891b1f0225ec44a897d11160b143d88f910742276c1bf814906413e264d48f8907aa1edc4be887f0e9e246c1628e8b1f263e1e6c983a11f0d3e4e4bf8943036a3e4437d8ea10ec93e464be887f0f620e8417a8edf00da3e3e5058f8d931a3e2e2cc8f049f1316e43db897d12f6225443f874f058a3e241d082f506fe019c03681071072211c0ba8d349f1326a43db897d12363e1e7c087b09f0b16542524f838ece1d941598ea09f031bec2ee8abf153e1cac5098a110ce206d43494f7f8a7619f44204f7d9286239a7bdc689048a1bca7bbc5370ad53d8604c89848e9f0b141d2806f05e910267b086030c0e18242fb873f0811152617a812306fd102652389bb14de28e41a5877f12b22e847b489571672257c56e88950b720b143dc8a9d07aa27b45488f5d133e152417982f5035201840348f750fd219f420488aa8a93291c54e89ed14723d744cf87b907aa2a444dd8a6f17423da4498834b058a16e41d2837310163ddc17b80610e9e29ac340877905be0b8400783fd0fd215247bcc67b11551d3e7b5867d0e9d3dde54e89ed034e3ddc53586810ef20b7c170800f087a)) (q (ReplayFast.packedGroup 6 0x2d9e5c685f70c0626345058fdd1ebd2d36162834916ce25f44bf898111ca21fc4a189131e86317c504806d05ee069c0d481b50aae3ec4508841f169a18243038a910e8e0acc5cc8a071f0714a43b54b998d823e0c3584b4d80da0d2443f88e505ee2d3462a4b6796ce2e645cd4fbb8f521bc25ccc3d707aa282450385291f76181c3da883d1fe614a40368349121e25043b582b50caa05cc5cc880b11823fa27ddc5290f6e1d1441e8fbb1fe721fc6bb8ed51fd310a47b84fbb921e339a5b3c2c517363a2c5048b8d0bee181c30187b5107a282c2ca857f0af602e42288465001e061416f8faf0ef219b45b349378fba24da76ac34918be3d0c405493786ea3eec7de897d1302244c1628a0d131a17f479d85fd1df216941ad8795126e1b045058a110a7e3b527ddc375018e3ef400d873f141a17f47dd8fe59e9e281a7ddc97b06920b142d08fbb0d823fa27ddc97f128625f466d891b12f60d241628fbb0df63f947f4ca11036a19bc0ff4fe588861aa42508fdb8cda2c627ddc7650a3a129420f84431f753f1e28485329f7b35845064fbb8d2e28427c1c6fb1f0520b64c6882d1bb91f762eb8a1686eb01cc1ba879b0fb93ed63578fa391be1bda7c3c06f19513e0633686b8969b2d34293864c9ef30b843bc4f638c9e19340a181750a4e3b4a7a7c9811226339a1bacf4f06ea283a796c5250e021d92785c2df1dbb1a243bc40a781a201840534b1585be2ba2554c0fd0b7d0dd650a807306ea1f72328c74914d51036009847a86eb0dd44d444099d4219421bac40d08120dd43dd834b07aa0f5c785895912c22e844898b151f0d0dd61a587bb07aa3144554895912c22e8444c891318be175c5068b89107a202c32684d10b7a17041ba87f90352364a75cc1ed06613a660978053010d2c563dd83d507ae0b141d28eb905e910262068b150bfa294c2a58408976314a43b2876b04c60ada58ac5fd081a260e2eb8a0c919f276c4c6882d9eba282a206c40d141d204e1ea83d7168a109440789050c3214dc7bc440d881a3d244d488cf14121eec4c18a510f760f541eb8b891629148e20b850f08d510361b78523081a39ec74c89a513be3cb4416440d858a18243038603081a26e44d689a51d5e1e041e98a9d1f1225644ab8b451742221c76e8ea91c6601b462a8a9105ee061c7d7440d9762204c51b89df0696103278cc77f12ae221c64748138b72285474588128a47148c78c89a91e5b28243dd83d507ae28546288b1512c2244c7cf4f19976226a2786c71f0d5d2ec65d88a0898bf0b141d28c5e976316e45d88a1500da0d241628c5112b22e847c082f697630f543038609162a28525ccc2c5168a2e847e78f431f760bda58ac06d06920b146288aa912b22d145d082f703523ed2291c9a90a46233e5048a15105b1eec1ea83d7119e3c2c4b089131f0d148e50485230b722854409c34b105a3c62291cf0d0a46180c467899d10262912467c34b0f022b943a7481380de0e941e685f7016615fc2cb801f119e02cc2c2811f06660b7c170808b01d605b440980f70b96105c0074523921e148c50a8aa986962c52291c6030a46282a467c33b0f6a181c30485f71f462852291c3d50c0e18242fb883d1b42202c4238522907b0f5c1ea8a908daf0b2c796407380e6270a206c2cb05230f4c0fdc1dd155101ce50c89a9052201cc0fd833d06960d24206883d13ca296c36b8996907b3f944f18a51132a1b5e5cc883c881b283c148834900e607ec2068ffd1eda0a42206cd2512de25a44b988751672244c50685fd0f6e28242fe88e507ae0b1429c88410b7a16fc27f86d7081a03f42a7864f0c9a135c4674b999f4a3aaa148c9a90522283a2a4c6790fd90a4603981fb05223f947e3877f14a23f942a48b99132a3ffc41e4b999fca34944b48b3917623d8c51e4291852212a644289751a490a461488b9907aa0f5c16283a71b263d0c17a81a9095217f4692896912e621d459c89131f7a34944b9891312d22ce475ccf9f0c9e36840938eb889530f4c4f18ff31e0212a44ca4fbda00201842fe8f9f0c9a2a4440587e909a215142de4b3f827203d2148c2c5074e3ef47f28a2f1a4a25a44498b3906fa1ee43dd8b3f052218247ed4fe58bfa20f27decfbd14113f0e0a48047020d01ce0398a18904f0a4c1448208902f054c3008a908cfb052c7f44073941e3f0c2dc81fb0cfa01cc4d68817104e20f27c7c5a50f25209e19d8603135e209c5b689b8904f3abc1a68f8f1309205e41e8549058a0e9c30486071a4a25bc4b4887f11262ce417a837f06fa1ee4020881680e72824039833b067a0d2c1a48827107b3f943dd48278c06209c7fb8792904f27ac413899c80e701cc2a4c2c5074e1522039c5b9058a0e9c692896f12d221fc4498b3905ea0dfc3dd80410c12041c41e88251ffe01ca2a4ce3512de25a443f88930a91400671a8bbf1c5d3ffe3038609058a0e9c692896f12d221fc4498b3905ea0dfc1be87b900c2205a77dcefb00e519f633e89a89f1f17dc3018f5d135d19f67e181fb0cfa3e3c50483491ffb3a2c78285a513193fee01f85430ad53fe634086ae9f1f07ec7e18f6d0cf9209e2fb86031eba291233ecb990b723fcc41384a9874e0b1443f82f500c238bc6c981a91e8634944b8896912e624d44498b39122612a43db83d507ae0b141d38f9f1522) (ReplayFast.packedGroup 6 0x21fc6bb894316720342053cf99014e0e9c692896f10fe25a459c889312e2250c4b9837507aa19240c787150e2e1bfc0838611107a3c4c436806f05f203f409641078c920dd4692896f12e2250c4b488931672063c38b871510fe0d243da85f704021854083883a8403263481d8e8a831f0e9c43f88e50f6a1d945d1883d020e14e40c78de91fe60804409880a831f135c2a7410787ae0f5440f890910320b141d3887f0f6a20f447286190a6e21040c784d7020e15547bf867f00ce1fb20c7c3a71fe6063a083c025020d0dd63da83d5074e0b14692896f12e225a443f894311262ce43a78b1105ea3d0c0d48067105a1d9438a86ff1e2618441ba482d91ca0f541eb8ba30849029e7cc80a706921ed42fb8a091a4a25a459c882d105f18340bbc5cd1419029e7cc87b507aa0f4c1eb85f7074e0b143248a091a4a25bc4b4887f16722c4417a85cd141a1844306883d1b42203c423882f105a3b54717871502ee3f2c41980a69f97080c6f44f999a2234924bac97501253dd60378f1290773c4c7fb8812831f20f41628fd91e25041e41d82c50046135c2aa80671eea041c0c7838092eb3f2c50a490592d221d42de485190a225d2049c0931351220e3fe88428a4b14dc4d640938a4a402c0498a17110616442e88f991415220e3ec85d117fe241443d8b3911061ff4506873f1bba3c142f08a091e7314e462a49059f321f6450686110c2624142f08a090a720b1450881b520820bdc4158a91107a01b403380a5207a3c144be8d719ae2276a482c6130c221f6432485e1141214e439f878f0d82281c4828f051d16276c79c8ddc920b1cfc1628bbf07422c945098677120a21044be903c9f3318345064d938abe177c613c483082211220c8cbdb0c31024e292900b142e06442d5859d0b22169c4c68a091416281c7cc80130a6e01b41a482c511ca20cc43f88410aa6033c17b8c5f1e8610a420280931fd906463ec836f032228440da8c271e0a3a344ed897d067a246c43f90491b26284c1d08f3b8bce38f2613c191142206d43ec82c506922e344be891b10fe41246c982f7074201b47ac8a0883233cec3ec8f8b171a25ec44c897d10fe20cc4bf82c50f260cec7828a07002617845048bbf00da0e8461380cf1f722c940a18a0d142614e40c884ad0b79412e66d903397e240ca824c1b51a8d149629289a8a08f18ac313803aa08b31ac426cbc5193d1496805884d0a4a285a821c3730f7141060da82c51e861d3c17b880b00ce1a5c3398f7d95a62082482ca911e861d3c76a89051efa3cb281fc9430ec940f61ea90378e8e1ee25bbc72916ed3f7e2168c6a9f3b231c4414ebb885211e2426d00b142e3db475d884c802f200c00b48db8a56009c46d4813858a0e947ef4697885e1c4434b45259eda21342928a150efe25644ab8ba116723d0c4098b9a920b203c54889050c3214e44058f698852153a409c5f71d1626344098a0b1afb164c7ad45259eda28543bf895912be255c5d08943118a2ce47a18c5f1736281c00985251ed121367b6901d142914965d1850108f9034662f80131e86185c30a8f690f721d1c4078a91109a3b540bb85251afa03427b4c7b51e2614943b284db1ee13aee81b8f9d0bee3a2c50a898d06961dfc2d4895917423da475d903b9eb6282a75dc77f12b2204e324860d10263aec5065037869240dc7cecf9d16bb2d744ab503786920b1450a877f12b22e842f08a0900da0bdc0d4903b206e20f281dc6112073174450648138c1a18545d08b45058a1d3c7e78812a06f3ebc62450359d862852819c45b20631adc3b78568a05f409c816d029101240ae38a879ca0530eac3d04eb985be3ae2813c3a9204b1c5c3cf4d8997e223946c48f76a04725f44c088e517e2244c6548f091eed4086386879ea03f165c7ad41d98cf6076435c501d8f02406e5c78956a033104c26f8448a017402c4e1501788b611e280ac5371899404e2b48fb108f1404632681470ca9403e29384db0ec9403629c854ea01701cc50c445388a63ffa039c073141d402633c87e4a00f16b447c4375902221c41d382c506e93eb629489aa988b1aac35786c1088d2efe1a48c448cfb2efc17a4375962219f47d6407386ea1e6c3ef8072919f0cf4467500580be157a801c75108b234ec5c450018886157a7ffc5410ad13ff659c8f949fef08043b54ff3856a1c5c3b34fe98e2a1d92686cd251a1a19327d8cbef117d0be601082c5024e048417c8fad870206a411d437586ea26a249bc0f101e604d40bf44098a7e22aa1bac375126e10227afc5990f292e660478f7696cf14dc2b44b4d816a0cca204cb4d16ce25f444582c51412263420485f70c06282c7ee85990afe3a2c4ed808f067a0c82204c98d1302244c4bf894312fa336c43f8865123625ec162840917321cfc77c833b08e616b47af87950a421b045088bb50cde249c0ec88ab0a6e14ec7d788b908c12e664c089130e7e3be44be887f1e8625fc4a18cdb10ca246c1628b991e75342e05985991a1510264c682c507ae0f54745835b08121cfc7d685210a522a4450385ad0f2a1b045088bb50cde07647d788aa9f5b263477c8f5f8b5a1e54360876b142207f45da44099d160f541eb82c51e861d3c20487451df22e664c6835b08e616b43ca86c1142206d43378f6f17760bdc34a83ff1f591026407884d0811)))) (q (q (ReplayFast.packedGroup 6 0x38028c3c6fd0db115963b98564a30b27645028d7313fd44be8978334a307093c37b517b861e0c2c09d917aa3030b5c185917f876a0edc017517d85b21a14187830b0d561ab409d84ed22f709fc017517985c645de172800ea2eb0fa43ab87d0a2e709341cb82ab0de540de089803a85130a2481b5031961e2fbc818517186be0d8400d516f8b6245b600d849ea2d7213c4c051698d0a1aba8b3c4ef027e00ba383c5450e0d459616b907489ff22642de83750f7613fc0a5804102460a5c4078819152220fc3f68673020a0b44455516387761ec28b0c5391515457e3418685001d45760b380bca2b70b6416d800ea2b31dfc5738c6aa2af01f40428118a1930b0c86451558a4e2aaa8a9c73913a145463e68e6b0671453e64789f6a29b12446174fff87fe3ffa8a5c13f02660e6a1efc33d07bd422e8458ca8a2932a8c72b514789da11226b5c7391a7d319633b845b18ca35aa8a2c60d0f6d450e3388f1ca283256448c90f4a27f3dbc404513d84ee0aea89dc26f04a144e62168c0aa26f04cc08c4f3789ee3cda89ac30d06220d7c0e94aab8c0619320d9c42f084e2aaa0d5c66f036606ac14a913491bb15b4280856a83572c2446e81aaa26b3d44548820504c6202a14ac1db052a1ae2066c0970ad6051c06641b3836606ae0d58aaca26718345c65131835e0b1c17b512fa1fe0cca896c0bb066512a62548b10a257057c05f51298c1a327a893c5a70f1d449622d91238a7e17e42b44e0d9c1a07ba890c0bb0671447e15487caa1cb07bc15490e4a23714fc88d511d8a3a127a88dc60d0ad5446666d8bb4a22f0f9c3e551158cde1ae2889c60d0f75444629f85f90ad5443e29b88aaa21b19e4885c67b0fd9442628c86f0a20f1d5431b87d0a20b0a7415d51038166164c5cf51019aca15b287fc2a703dd25ae33686b9072e25ac49250fd855207ba87dcc17128143e60a98be89e1b1a0478650f7859e14f445550f58cde1a42879c421155943c604c8f76a1df0ee418850ed910e0b0c63950eb8b1a157a874c24d073d439e28086b6a1cb0a8437950e385560fe2870c24d07d20e7a86fc253073943760ac80c4a1b71fa47a150d98cee210a86bc5f919812d260368b4918ad43563c9878f0d860d9265fc53918ae183465f50d387b60c840a887baa1a3010408250258542094a1d6c3ad2049433e3c08cc5998a15b2866c5fd0f7616fc1e690cb81ee0e6244fc3b30fe6227a864c66f1b31431e20084b0a18b22441914fe18c0a3f82861c0a10ad543063c18957110e0c8a85fc7f3113e0ec285ec5850b1211aa85dc94912ad2e060ee834517021dfa85ccadf1d51339639c867719c938c61eb8e30820f0d3408350b78a72154285ac7d50f9142ce26b8cb8a16304ac65450af8b2e15fa856c7450c0e1eda855c7370f7942a60b6864e81a3185406850a78c461f32852cc1b0f3d428e1ec8e330f71428629f8a8a8d1f0bdc3478556a13f05cc32a509d885a14a454e897712fa1c4c48d8cdb10821a54452909b9eca214c0dc5099816205fa84bc599212b0d8c3c950939866424601b846a969701b429b8b4a92bb257417a508f90862114439508d81ea03c40ac817e99a314dc6684fc789423f1c252508b9f9e06dc0d7806f211310bc2138aaca10f25244b450858a6e33045658c54a10705841f8508188d6161283fc15d02fd41f60db8c9ca0f71c8c390802ea0f3077433c8323013e1fb283bc36120eb020c18650738ada359435d507197ae11f27d8c45b002621cc7d8847ca0df117422f8a92a0db0efc1e0802e961b1ec41df83c1161941ae3d886ab027e3022834c9250d75419e45588eea0bb09ec82e50658a6e01b45a48552a0c71044238506192de246c348505f8c023a7a82ec13107953df67be8d00a0b704cc1ce4ac5958a222282cc39904e20e7a1efc2c30cde34040ee8917161e221c35c8323063e053c1ef50578eca2cc43bf5055851a062c11c505397260e741518e38a0a30734355504f923224fa826c6711efa4122820c77105e540fe1f38396a077134c2184ff79efa1a427f6c1cd1fb31c8c390830b061e04ec0174aab835e2aaa7ebc3ef017d3f2e1d6871b0f3d356e33a82c7115523566ad870f1fae23527cec3550661235639f8fd90f6e14047e587b91f3a054c337870f0eca368440f88d5117a30fc28083ff09ae1184301852a9fb31c3c5fd4fcb9f961c3c7ebc7f7127d3f2e39f866f0e1e1d9423a8c3e9f3b1cfc387829305122ed449187669f330e9c17a8b4b969615427bac15f01793d0e2808f3782a62a4276ac32105260c8a74ac55f027e2dfa6a1c6c50032128255ac677156930c63bb8e94985719ec4a44ba38c222e225abc5810a2a2f1a572c517178d25d630a8b889077178450448338c1a2902416c6f710271bcc2898457882630c2212c94b16ad0dd629c85be85f301440434201812626a20c7cf3712dd041e0368c5115ca0bd2068c74508ae350a053d03f12e1024e049900b12ea029c7e2897b1735029e7cc83a7058a19243da80a70b5616742c885a701a20d244c881071a4a20f44b7897112d2239443f894311262ce47f9818f1fae1c547ba40d1858a0e9c068810709520f541eb83a7058a1d3c58882f51e8606a40338d25177a1092083c6150a0213dc615899300262efc7ce847c81a326445168a1b1a4a25bc4b889691066) (q (ReplayFast.packedGroup 6 0x2bc2976c45b1b314bae08c802f02c20eec1218396a5d31f2c3e682a525cf146401d52e587264a9a971c269217d4b861ce8397226f058489b52df8a7614f454a52dd836e2c2413482f299ab0d5c66a52db8bb2175401752d9837e003a96bc3571e894b5683687b104fa0c42969c63900754b463e5907d06714b3e0e690510d5a13b48bd52cd961e221c63e877106454b2e0ee89e48b0719ac2738530890f18a471b87c905560fc492f815b0b06121c33552c98c5238dc3e483eb15f215ea963d075258b0c3c961c27b258304fc1e452bf84fe09f418952bd953e1bca95dc57b0b0a165c05e52b987762afa95bc6ff014e34c295ac5132567172c59692b18266495a720c57f1243014405e489b87d20e5c15287d08a0705a47204295867a077433781b50d2a245c4908b0f110e1ffc44291150d760c7c1918295040a0bcc17b8503029e09840958da111354abe2ef92ad8bc600ba955c73f23bf477c5da42518dee1bc41528250a5531bc437a8689254f0a8c12852a58bb61774951d06d1c794a8609e830ca53f110c35486ad12f213bc13e802ea53b2b744bf8bd0a537180c6a2529988b6395c07dcd650add019628784170991013e40587e900ca03ec027529781720ce294ac2e3001d4a4e00580be9a9b1cfc6a6525782be495a948c6ff13a14a3e233857aa51b273c46a89d4a5170d1c4df528987de36ba943c1dd03c206e2942c0190b6543462e185bd029a434285dc537059642ea941c0b7001d4a060b2805c8443088400d527f92f62a72659c66f196549f61e982cb064d49ee0268104a4f308cc36d52778b2a148a579c451192d1efe2c8857a8c9710b46cd4285915625ec3df412d9a2a312a081cc4b12e224d457a8af312d221d44a1896f123625cc3828671187e31e434987650ece109c0c4825d0a420a147508a9110da22b47d787e904b612c4081806515520eac325812ca4eb09ec1cb5273882230a2938c42d24df116c6cd526d93820b2c4df526b89c2132a934ca111412282c337870f24cf14dc932d0870f39498e4fe89a707be2762930c9fd036a269a92fc16507e149762e58133022d496e01485f4a4b31c3c4fe525780ae045a917c7cd245e1f2292ac70f142135462168d50a4a7271c62989c4a4a319bc61f524f834e075c1578228955f14ec0d78aaea49b18147a8450789ba172c09984e70be9137628384dd0a65492e1e385cb026613ac2fa5249816215fa923cfd515ed49160f58330830305fc0c08135003203c2921c13b079549061ac839f033607ba91dc3ed247548fe31d923d8eaa1f2291dc7570f95404e29b845b085a14a4809523985561d7291bc2c30a6e01b419f8ad111122d142a84ac5958a2b4291ac4a1094613942265233a3462982918c29d045d48be0b28af8a3171f5c3e4507d855200ea7ccc0bb0afd102e3b7840a84030ba4100409383ee024a4b6c5391f311d6e3d9918a80e70ba403944b78d0e12da384c70920f91d66170896c8be31d6401c875a8bdb17b401585f0a45b14e42de420183ee0802049c7b301253e661628f98a3170ba410040738f6601ca25bc4b72315255620a89549cb71ddc72d51878ce2461a467c349119d3a5e28c8e96992f19dc64b51838d12460a81dc401207540fe16e903e9e471a0c791513b832a44ea7bac0571ee948ae2508509094944ae02b912a91d707443574837906e23aa914c35b200d489e05c912ea44b017c18652238012071c6df522185c61de290cc5292431487e2fe864ca43b2d1465c521b8a52415a030c06105ed1d1e1448746a4331ce490bd0fb0ec9485629487391a3a395a909c2dd07ce0cc2908c2d501660d4c19a520f8012021a5b5c01316d633aa906c2d51b7e46e4004912ea4170e9c4ae520980da0cfc17a5207810648161ae830ea40717e42de5201874e1e7a8ffc2dd17c115962b28cc0a18b43144964c418cde31026c0c5371b0147f629b8c38a3f716b436651f9832a074a58ccb19093947de750876ca3eb020c1884e2b968a246471551f383d20cc28f8c009011539161ae85a3010639121efc70f07bd417e6d0845f20bd47be00481931b7d38ae715854ea3db0b0c19151eb885a30fa8f4c675030e1a4a633cc6703c9479e33886fd19494796290874520ad478e20f8690a28345043be4e478586391a8f0c00b010d477e66e87bca3bb34643dc51db85aa3e728ecc7131011475e5f88f768e8f1d1c3b54ad98df62b624aac43d12a9475602f8c46a3a70d6c3ca4edb86663b6c19b51d18a6e302a8e7c6a90d5e087436851cd8e8e0f643dc4fd1812e185c2b545058a0a3f425c5cbef16722e2a8e5c1c7062147263be860d2035471e4be897b11ca2dc42a791c58f3a470e20f8c12a3832ef485b51bf89ee14143b251bd8cee1b6a8ddc73f175d46e618780511b7d46de20c846aa36b106423851b385a622aa10ac339042a0cca8d8c6fd1b3546be3be8ae70d2946b608a839c91c7238c2a851ab96e238d28d4c539181530fe3878c3e9aff1bfc6bf51a78f1608ba8d2c4150899468e6e0893f23432dc4698519f8a5210b43b2904f0d21467620a8448a3370cf46cf5199923223ba8cbc2cb1fa93b5e29f8ed72225465602c8778a32703d407980510189464625190630949463e2388419082e1bc28c6c03310be07928c5c72108761bc428b841ca3130d643c84e018772) (ReplayFast.packedGroup 6 0x27544cf834d167950c62bf94310af5519e4ac895716e22ce43dc8a0528cb29b49a689d6a8c729644f29419136551865018a7328bf1d6c4ea545d93ee1d6c4e4545b8dfe290aa2cca6d1456292422d85370cee1ce469e5457944e468c52d5455a01627c2206c45b0819514e5388a69144e291440e845b19ba325aa28c6ff13fd513e37f8a6ca89b016c007544b946a28b44ef8a1b25322642a24ca071426468c507544792be2b74a22ca131416395c50354418cee328a9f0d3e1287e51043ad89ff13e6510e8d189faa88327144e691a313a150fe8058a04a87b3674a1dc03907e150e6209800ea09f413c539543785aa0c3a930d261138150d64f7834113ad2f66162889317b150ce318803aa86302e4a17c469001d50b603e800ea85702e4007542980ae02faa13c95f1e99509651189e714c2290494c8998a8470d7418654218c4200eaa0fc115001d50763458d68a8370e443bc541983ba2ad2a0bca7914294e6e5328a6b0ce24e6aa0aca6718d629b29f2c05327c9504e16594118a6e3392a07c779058249a29cbca3714de291429b939698d329946348a6a9d073a0c539540d891e1394227540b805600b41e4444b8906104422553939e2e502c5328a7314d61eec37e9392a817397c50c87bb12fa502648d86911421501e3c48e62a80b28a45358a47133e27b494cc0992531500e19694018fbe1e4a9fece5f27fa29929ffc24903494fe62fb8f1727ee4fe43dd897d12361a4472f93fd8dfa29aa9fdd30d0efd2b9e2fb83cd15cd4fe64da8a6113ce207466e8d72a7ef26f45398a6d13de3a0c0ee8917161e2ad29facdad1d660bd49fa806d13be07ec4d653f5930a07ec4c453f3940227d4083898aa7e30aac15186f28127024c4e953ef9fee4fb616589daa7d74f849f4d00b27cf281446a89fca7cb04bc08b53a18d86402c4f98a0513ee27fc9d089faa7c727244e689d7253a4f729f0d00b1405321e5248c87145531962948c64a7bf395c491c9231b814f764e489d11cae27129edc2df0ef14f6607880f3026a022a9ebc6770d714f565378a6b137627b439c93d38cee2e02965d2cb13654f464fb853713e94f3e24893cd890615ea9e5c67714254f2678b93c4a78f29845208a2308b6325a9e2c6951d022f164e881b5136d2b9e5738fa714d2298c537881d178a3a029e1c95727832ce49dfc81d14252b9e5388a730efa2b9c7414f159e2a1ee29deca71181628ea9ddca71235e299a9dcc1dd19f14c1e1af9306a7474e8c51453b79e2e397c8278b8d12fa246c66d869114c2290472b8a22a76b0d7c185504f94be28ac5368e83209e37029d9ca65137627b44ea829585860a529d8c1dd23bd4eb69d693af94e6291c3018a5ca75b4ea49d5c8d527234e4452053a9937a299c4eb83df13dd4e9e15e8280a74b116c52153a394e6291c5358a5d27434a7472b4e939d26266a9cfc45b140d4e7667c8a60a73729cc5238a6b14ca297437e8691178a325278bc66f1e2d4e663429220a72f29a46bf8a36a72b29143018a5aa7272f1434853918c06295a9c7c19f0ef14e365398a6b208a29929c5ca4118d6290a9c4ca0b140e4524509538793ba27a46e089e4a70b0b0c6725383911225643be89eb133a391c522538193a626fc4e889cf14ee45629bfc10d02760e729bec63500754dee0b2815f073d4de60af80570189231e22d853708f2231c421537781ea395400f4b27964e44529bac2e5073d4dce1e783d115214dc637f87390cee1adc36d893112494dbe2c0857f0a2a46da9b6c1db0e9a1ae2923c677248d2abe5858fcf0aae2abc2a750ef85ae43ba2b2c8ef111215929b5ccb90a9e14e451e5369806a00dc3ae536785a625229b2d15b0ef14ade29492b6a6c71ddc1875361816e16129afc1c115f5470e4a188c50eca470c23c535d9dfa020c2758dcf20da229e0e4831287c3054c8df8033114e0f8277ec08321d503f607e8efca6b70f1c24f5359815a01729abcb450a9d4d56055836ca6a70fbc31787d0a6a3058c16e839f0a0609c4129534f874e4804428837e820b20e4082534d874e38a29a5c589251d4d260f58338a68f0fbc01d53458abe25e404353439b6e4d060f58336a6770d5c99d533f8c5a42d26dad3350c7a36d299ec03b08d24c7a99dc3ef015e0cda4b6c06d13e225b450b4db59b6a4cd2890c3ef22414ce61ab801f01d94cde28c816915dd4cd605c8584a667215c4065331898e094293cd279072d4cbe3f187cca65b00ec1f6907d0fa14cae117822d04ea0aea994c7550fa14c9e16a8351248936fe6df9325811200a40e9532387da0cc2990c1cf22f61aba98fcdb70b094c76233857ca6370f9c3e850b385b2003a75dd0b31d7534fe3a48d3e998b14dc662877ca63301fc18653178a72311a8fdcc0323f6301298ac35b06b2006a989c58b0af538ee1dd8e3aa6231f5471b530f8d8e16841ac8794a61b26341a389daa6171ec45a0c5e920d925468248b4112a14c260e086ac99f31d2467c8c84a60f06fc185514f93c2453c4d7530599ce28721bbc97d12f624c442083770db540b66d0902ca607006c24e53018596109297fcc1b1c51092e125803aa5fb19043e852fb83d21b4297cc39d02c2046297bc75d0fa14bd61de83bb005d4bce1de8b76a5e312ac55b4e75806e39d2977c3bb1b9d31d61858d0706211c163388c750e0a))) (q (q (ReplayFast.packedGroup 6 0x323c0b4844b0d4a1a6c9c185cd088615742ac83291bca4fcc32393a107f60d54a1b53f38c621de423594970b01379619493830b9a323c0b4949b06524e0c2e685d70ab215742258443191e1a941e6863108d61b441f994cd150a4fca194d3830bae15642ae85d90896110c2e68c8f0d3618cc3e287791bca1b0c3c9801f0ef20ca40b4907f294937968598de50efa25644af8b7115ba532ca28d4dd28a21e72859cd4f21654e0e647844b0d4a1a6c275841f185e4534622849509061b149c194650ba253841f9949528d153863f08b0ca8cb17dc1e6936528ca537e3be8092a9af187c2fa93f5a2b6533a9c1c169079a107c31986230f8a18dc3bc94df0bba3ee4586907f07424fd4170805900aa0d9c4e180eb27054fd61e69289018a0d9c4e193d927074e0c5d093f529ad537e3199397287a1df44ac8b4516e2456ca6e94a3947232e45234c8fa946323a6bfd461280635fca2e8cb911c2239459c896f29ba20744ff4d7f94da292429b8d7ea8a7514c60d943d29aa537669294db9a622742634c8e5173a31a2a6cc31106160d4c04454d7946e28045348a4513a614dc65c8677058a220aa69d45329a602241a9830b1836331ca6aca3923a2291aa69d43706220cec3bf895912ae2dc459c8cc714d6207453954cf827a04fc18843fb806e0fea9f9d3f31bc953361a894369bcb29a45378a5b144e4d346f28dc0a99729ac5148e57148d52f615587c8991f112c34d8c8f1fde1a94a5e54c1a02e2882a5ed2db0bae1764a4983f100720a8c14e8d9d0502172c1e28d4f022d323e22586a50d3630bc8a6849509061b1464754698126402ca1ec9f527a2302aa01c9f514761d6c4e353f3a8d21df44ac946716e21e7439f944e991f13ac622857b191e2afc2e885dd1fde500ca4983cd02fe0fc401c82a3053a367414085cb074241b407b9257138603b46d693f306fe22549c14b5996b232e2647c4eb188a323c7f79403a9264f94a1e85ca991f13ac2bd94030ba600bc7f78c8ea96f0b2c6724c8fa9264f541f89493079a00e4151829d1b3a0a042e583a1078a045c02d8c8f06760c3a647c7a1191e25baa48c353286d500e27583cd083e17d49cb813d026604fc7f793d50efa25644ab8b4516e2221c3d0940306220b6416d9413a872172aa01ceaf229e32e4a0983a713e94eee6058a088897112c9dd85c528ee05a41fb81690c6e4a241f853bb889613ac613841f291e124424a848f292217342ae85d725b610d4a5b93bb07e53006531866f18014eeea6093bb297a3dec1fb93f128ee003ca0194cca98300dc01a94c10ebe3dea9ddd3bb297b0aac1fb4e4d848a00ec3448e4ca7770f347248f7b297a2ea414e93f128ee003c33687770b921b2c02e832d044e069c9dd91bb180153060b28161001e0b8402e54b78896523ca4884350aba123c24a8491296e13ac61394c129961b1ca6782ab0f860fc492f879302b6058407683650b9639bc37494d19a9e003aa67d2db0bae17642e683cd1ef61f243c494cf02ca0584007805d129a1ddc16086f30466285c4e19263074e2146692885106f9533e0bf83f101ea4fc4a3b800f018653363bb85c900b9532e2eb85cd079a1f8c3e482ab07e2497c0ad816101da172c374949f2993353ca63ce6f001d527e50b89f1298a1e84a4f8b712706274aa62c3a71385530e02e800ea9830fbc1f694bd297f1d5401d54bd9c9200eaa5dceb3142952e650189ed14de3c644dd4c8f91162e743bf8a011372323c4f554b7889652dc0b485c50c6251dc01d54b789d6309ca5b84910af552de275844f203217642ac94aca96b1f7c5d254b38f2652c61ac86cca91f13ac80c948f089152be78a93a287f700e41fd54ad8afa52ae92b85ca8897112c2eb94a79e2e529aa54c35f0d99529e20f8a1728134ff43ce940912dd52963bc94a71a9e0164a5254a7801e031416c94a581da0d92a51c00b08265232a50cf1718023064a44d3fd2911509e665948c9d03298c5348a6f284e2b4c740549f8efa52764ac8b710f42285aa49c03702c236742e54c0194c630fc537444b89d60f1c2258c29234a113c0058491290e3004a4985caa937191ca4cc03907ed525e19783f2a927524c0b483f70ba20fcc0b480390c8e52563bc832f0b01524e006800b0f8a18dc94487b11ac741b46b1548b9466474453153ef923e2b4c3fe895f18d31df451b8cb91489300627591a518520f1c20f93ef292217dc1e68a191e2e522c6008c68a9230f1c614948f80165236a4385caa9174ff41e68f159e2e3c52a07ca39148e47445374f158f3a25bc4b4891b16723a0c3488f14a7df002ca4385cb0c6618dc9448f1727fa503c5018a651472291c29b93eea91324645b8879d18d1521e0998161022d52161c78778a90710dc0075481a2fe0c4274bc1691d2e00eaa3fd19d04a151f65318a7128f723545375479a35e2842a3bc2ab1d4e4aa2a3accdd10394d365008a6914de4d344e9543594e250d43bf4d0985b63422206ca25136e290c206899aa8b714dca2d547394d627b46b989baa8e329b45398a2b2346297aa09c9c1137e27444e3941313454d3e162934ea8df16142bd85991ee951964ac895716e22ce43dd8a0528ca29caa2bca6928ae29baa36ca7314da30f45385185a30a269a049ca0114e2024c4dc545fa8be280aa35c4df0826111aa34ca7314de) (ReplayFast.packedGroup 6 0x285a9c9c1b513a94b9e2eb8c289e9f17346144ae789d611221c2ca110653312c50941fb89d60ca40fd838508261054973949315ce1a9421b86c31ad242447a794ff07f13d3e1e68abf005e04342e985cb28e217dc3dd8f1592fa336c7f294629af3244c77c4ae786520e149739493082a104420981fb079a107c57385cd0ab2175c96d843527fa42446bc93bb295d35e63ef86cd1af208743c94d79879a4fbc9c983890bee172a573c329070a4b9ca498415082607ec275841f089e1b1c00690911af20f346b48ae727ee4ff478b8f1529122494a394ae79ad20eec1fc93ef15ce1de26bcc3cd157e00bc086813f0b96437c9fc438583f60ca427583851e9e1a6c35286c3188a4b6c6bc94e49e9f0e1427581fb06520dbc1e6841f184e113422485d725b6123c36382471e9e53943bb8689286613142e4839d074245fca7394f987ca0f8c01d54e7a7664ea468c8b9aa8671bd4155875f0a322f3e5e7800e9e9f0fa41f59480870b13ac0fd8329070a1a6c35286c3188a4b6ca498d791ad23d3c1fc53bba8664c4a7a7c1fb09d60e1434d86a5188a540496d4d7987d20af4a7e438589d607ec194836f083e1134224855d0bae4b6c36393fd1e9e35e41f383852766129c3ce8f1712de25c448d89350d223a145304f4f85ae4e0c0e18c989af33c5c9fe83cd291225ec5cd8f1514e50e161f482bd070a2b9c6bc877895cf0b5ca7c4385a7761de4345824315d60a0431b83890b9507ee19484eb03f6104c20892e729262b9c3528437070a2afc2e883bb1f724fbc01d85350fc251ec3e1851a870b07ec573843d086e1a9419492e72926105420984eb1e9e174c017877907220e142e5942127df0a8c14e8280a12351ec8484f4f879a17d408685cb0bee51eca368fa71e9d437e1f182dd21bd34ae2e581330be92b9e19481fb25ce34ac57352e7882a104c37b93f115120e4c2e5816925cd2b9e275844f092207ec2088329083e2b9c9f78abf07761744a45c7e10f614fbea29938ba7de4e2c5198c6b14694e2e9f7938b291647446358a6895cf0ca40fd9493082a104c20f909115ce51ee1f48ac6a837091c37b5091a836172a0fdc329079a21440fd85d725b6539ca3d869b08865394a7990912a031a9434d832929ff0a74a7ed3bb0ef153cea7991bb28d951ee0fd94e728f5349e5338d2714e551ee2eb83cd143246eca3d8a62a9f7290c3018a58a9eb0fe4a49c169292542466b494f521220fe2a7cc2e303a953de3bb8689298553d6a7a83f902ca05a42be54f587ca50cc2bd54f1a9e21df2a79ca69144e29145378d311a3e395aa78c95912be2dc456e94efa8ba532aa76c63328a62be43e454e7a9ce0ca4a75c69b29d345e43bc54e783f60ca42eb84eb083e309c224848f07d60fa4a5094818076392631b87551c91514e319857aa7070b5ca4041fb865213ac6148c2f0d361a9436281fb2706174c017945329cb4fc412386f30dee13143af54538ba20f341b38d6928a5527e8e88a0aa70730a49c1949ea9c7460c007549fa93e4fc48a694e3098a1bdc1c985caa9c74fc43af86f3071e2f82a69c165007552ee127800ea93f35a4a4f8abf294b0eec3f08fb8a93f0f34a29d45327a9526e37f89e8a8a72854758895912ae2dc459c879d277e513a9c1c4eb05ae533ca7085f4a5732afc1dd8fb883f730a461786c50d4a1a6c19484eb07d20af422581fb2572174c01793bb17c14ae61f482bd2706514c55f92b9048e0a02a29c3eb07d217d40869452a92f2564a4acb7128bb34c450953bb871e0e141404e978486003a0fdc3e9057a0f9c1e6841f06ce07ec55f83bb290a0a02225c63307f507eea5d93d5272e1df49dd89590ee62dc469889b703f627a21b3c2d70ef10ca6225869b06524fc41b38e971fde0fca74bc00d1d2e10329e6d45d149145362e286f10a321d7a428c55922990d9e194844b0d364fc435284eb270610341b386c3188a175c96d8779058253241e683c5057a0a0411989c313e2285ca628850a70717143e386f09c9b280469289d2991f0c2c18982db01110d9e194840d191e112c34d93f11c9a110c2ae85590bae4e0c7f793cd06cd514e5bc803aa79b0f341f8925f293e056c076822501dd0d9e194844b0d364fc41e6801f293e0d9c92f80f0a7070ca4206844b0d365322726cc8f0652112c34d8c2f0d8a53247f783cd083e2824a5d93831d6228526bfc34503f5323e194844b0d364fc43bc840d07f6156496d857f02ca0164726800e881b002c263948c87f730bc8a693cc8653112c34d83cd083e323c1948437087a1034a2986c3292a0fec32d85d10cae35fc5d283f287f705a432383fb1a6e4e82a4ac6c30bee0f3430f83f31a6e50fc3dd94659302244ca3254699436339c5185465a01627ec67389f2a8a710342258329087a10dc64781690d4a107ca3294530ba2526aa29c00b079a514c1f982d5299e534aa32c40d08960ca421b8c8f0bee0f3430f94651e9f29c45138a5b1e9e1eeaa32c77d12ae2ce43dd93f39456256c52f4de58ba600ba206c44b065210f421b800d0016323c2fb86a50d3613ac20f86330c461f1431b877925120b9c58685f5027a04fc1898de50d860d84a25940527e632e447388e5118a25bc698840ca7e7287451f91a314854e0e4ac8957168a221c65c914e9bcb0cec9cb86d106ba512c5ac8a0a8653)) (q (ReplayFast.packedGroup 6 0x2bc637f8af11c5156b6aa78bd7299556ae22e8aacab53083c1565393a72626eaad3d1a112b1569639d8a18ab4724c436d55a1aa8e2782708c24f073d29d604981fb05ae29d4275855d25b645fc7089382ab3711149c14a75812607ec2758c29185e45fc5c9811514e94ffe9ff803aaa931a6c1b354098de254bc3af53eb9c5225bc66d8ab49d2f55244f54a758d4a0b5c220917f27060e5c5c98e9714e9024e69392e701254ede5078603141539c601c8e708127349c0498ae6a757413c9d193ab276d024e04986c710a2566c69393eb1a4e107c50b95a11e2e5022ad0ca17083e5324336959f987e2842acec75b139d566e6938f4eab335424897559592de25a448d8cdb16723a7454e9184a74b07744d450b39aee336ca3193a5192e321466d8d77202e42cc0ee845b135d5166a2c8a3a9a4f024c34d88511a4e4d94aca55978eb6268c4c389bf03ba1cfc1a183d319c22a72acac5cd0d865152a80d3a314322124a809593a92a25eaac8c9a319d226faac7d57914e556363ad8a18ab171a6c3bc5587937629ac5238a39282227b2428c85101261f4c2eb87b109d630a455f827b0d363112ac0d263138121464288a17083e4944508556d85aa0d54a1b877903322512a70ce6f28594a6694c89f2a74f339c859ca25283226aa428c09329c21a6c3bc86c10d861a940fd83fb21660f1442885d90aba4b6c9d39589078a245400f958105ce016c02c85cb0bee18e431b907f007603b4a91956cab03007c00481a12a0a0a0415e8035053e03140bf87d101da17dcab653a78b8a1f44a8887570dda4e9a94cc9f71316276494c89feaadb276c5038a0b131a4a6450954e19a4e30a2853c5371239349e04986c1185d2d1e4f989fb13ea2d1c4fb444b86220c2c1b0808887f71f5c85340939a4e1a6c1fd85d7185e1b14225956d29c2024aab6c5d10bae107ca70943f2806402c4d3873f18161dbc7f79580a9c31744a70444b87f6175c20f844b142a175ca4f552992b2535e5b894d4a7eb52743bf43fb942a0fec69386a50d364fd461786d10aba4b6c2e694d70efa25645b894d5142d535ea668a1922b60c44902827127f62e74ab6896f12fa1bcc66387372a514fd6352841f08861b14a4f93f51d661dfc4ac8b7129aa51829fac4eb29ae4f3a1fdca1503f6214469383fb27ea110cac39589a8a637f428b846aab0f1f8c3be895912be2dc456e953f29dd553e5238a5d1aa628a2a6ad54d0f414fd627586a5083e17d422594d514de28dc5228cb911ca25bc9fa8e4ca9ab50f43be94d512b22d145b88d2527ea553a1fdc5cd0c460fec50a85cd083e527aac2ca172b07306ca2e549fa93e2822ac0cb8113b155fe509957f141614dc504557f941e34fe5058d3f140d55f650c957b93e21d6c4e15579a8e63374a19557799ba2a72148c9ff136e0a444f44c87940a29b44de89ef1f520b2c0ee8677190e208269fc6031a7d55d650987492a0155ce5218cb9146955c62bf956f8a2a11aaab6c84912be255c4a18b3928661ee49c383d313fe27cc6e089faaad32124ab4556b8dfe1d9aab4c9571672559e6ee89f09d0f3a1c64f89feaacb27fc3ad89d0aac7015c0074c8795ba321a9decfa927794e569ca8a70aac3324c4fd4fa99f5228eaaafc3a7153a26fa148c2cb068a0a42884c4c5221155764fd860313ed556e5c68a18aab30b541a8830aaaaf54f450453a5944a3bc49d28478aaab290c660899aaaa715ac50542638ed6098c3b24381946228fc4e68b7d132d08ee1c0837f051e08ea5a3c52908b632e45a38478aaa3116c35e554f939232e44e3554da98a27c2aa5c6ff142555264ee89e92292278280bc9dd13ca27842949016aa7f1f34a9f87ca87a30dfc1c083cf07a208dc5495547989a277280bd01713b955165168c4d1435550e55a8a5895972b2c7bb4c7393be31cc4d6554180da3072a9fc757159154f665c8a0aaa771d5c01d5333a66606e2a9cc2cb1155349e9738d26aa6f027c837553592ae4feaa99c36b1289349e7a78d26aa6328cc46a8a38aa5f1bc415286f69c1f0d041a689889a4f107c707947d0efa256448c95131a4d5496a0b877e9a4f299c3378d269c1f546436481fb1c1e120c2478e492a4a18e496d85c5007654b63ab8ea6aa4f279c4e7834105e9549631c83c700761d5c37a92e98fc64ba2a8fca47147227545be899e9c1f1b2ca8f947d0d92492c24184910aba4b6c2bd8e0f22b6549a707d47d2a4a291c52e8a730e7e383aa93c1c9299a549aa95c1bd034954a65018ddd14e554963be895916e25492a93c1c906220c3c1d0835d293a4feaa92c9671aba27f2a91c75704821bcaa90c111001d547e0fd932eaa37546c01d551d951a4802a8dc1eb06620ce41ab9428aa33107ca50551783920c2aa8ac8d513cd544e50888d5142d54462898d9caa1f09c4188550d8c4a5082a85c5812a13014400755078d12092c37955058d12091437b535586720cc49aa800eaa07180c59d55019432282c6498a0e9ca716043bc80b91ca52ca69308b28a9ff0154007407b80f6003a936ca47189a28a26d6cdad24d953f66428a12a9cf0f4c4ef54af8c6218d43ac803b1d72003a7fec77d1ffa255a86eca0307a627b24a6c0f5129a43740784e8394ce29b45398e83151a312aa19ca0314d609ac4f64e9d93ce27a474e8e7ea7f31df44ac8b71070a) (ReplayFast.packedGroup 6 0xe04049800b0826105421a85cb022e00dca0493aa8703319409684eb0d9e309c98985cd0bae4b6c2ae81fb083e0dbc74083810be23c5c9d58bc51d06522424784350d8e04542e4811312f6003c28d8f9505c6090c01d93ad072e07b413b82ac87034b6c1c0824715653c5608a800f05c6562a740d38305ae09bcae24c6598ca04b40fd85cd0bae4cba632c5d703f6107c63286c9086a024c1c094a09ccf079ca954c658bae4b6c09681fb0d361a94221843d012629d419492fb283e2f12194c32928352f963be93bd12b12f162e595c920b20b94a1c4381a5b6091c1c087770d12507c82c46cf887a53ac0494381a5b61bdc194c5c92ba50a5613886f6825b1b3c2e385c50bee13ac0fd841f025a187c31986310c6a0a541c086c10d8e469401d940906521de4a2a82d514323c5c4248a111f2a25f448d8cdb0d22445437e89b703ba27a2194c32915da2afa194c5f5027e0ca21c0c295025a18d431886330c3e1b3c2e385c50bee13ac0fd844f0d361b0cac5803b28122f1455f8aed070234dca1f94651f290e061c08a18978b1b0c5e293a11a6e4f825e2d47105ba0e0678a8f94852b171c0fd92db052a10d463242958bae1b3c09686330c3e1714275841f1d02309c8ce95d12a5e413c78b85f727e504b636785f709d607ec20f812d07f618dc31c8295157e17742eb87d320fe2c343d887cb07420eec138873720fa2144559800b001a105404587791ac60b041c0844f09221b1c3c9833b178a290c52089af13921bf46cf4bc59e2e2824565ccb90a6e220a1c0c6c11416247c565808f066e1e3499c8a0717ca24944958b451226339c1c04acb923e2b2c07d8a1a95972b2c65c40fb97ca116c07d491f944a29646688a34852b04b431c86370b8a13ac20f8295178a469401d952f14223c5c9fe8691123e2b4c3fe897128ba528a194ca1127fa3c5c3488ad312e20dbc1cc82d705ba0ca49d94bc583f61b3c09683fb052a18e431b85c5083e1a6c360803b2a5e56b214ac12d1d024b6c2ae85d90ab21b3c31c863703f60fec2e385c5083e0a544288435007654b49fe8f170bee5224486892529de25bc48d86911446339c52b4295a0b21ddca0d8295086a45e214ad05905ca0b7473385f7083e1b3401d823f07360e8483f829506c603ba14ad3fd1e2e5014a1290610f4d04b636785c709d607ec20f812d157e17442eb950d1ce2003420a9459089e1b1c8a68295123b095c15e945520da0a040d38f17142228248538a0a852b3c5c3cd85f706de41645c282dd05820a545088a09141614dc58e8bc51239516609685d1157e543420a8e710bae1b3c2fb86c1229a5056a2c939b90921edc7a7c97d1757336ca22412d8d9e17dc27581fb17563d3c738812d089a469422785f5001a1b1c014914d04a6452c9cd412d9e9e4b6ca868435175617dc20f8e73282a3c5c9d1904f2b7a212409693c6aa1b171c0fd8c64a82b171454486f5048e024a7a7cbab0b8a17dc20f8f4f082a5434a978e831e2e4fce7ca948912f52eae36785c50bee13ac0fd869b0d861b045d58e731ce21bc474084472b9e4e6a740c5c703f610f496d8c65aba6024a5d5c6cf0d821a6c2e285f70b9a1884a0494591f2a25f44bd8cdb16e253ba367c6cf18ca18cc74095d50ba217dc20f8bab109b17dc9f9877d109a29c29f9c95912ae246459c8f9528292eae21b8c6914b6289c5388ce717563e52634c77d12ae2ce47ca93f298cb31a4367841f27163a042e88c690d9e57542fb841f086e31929c6c2a12b8d31966328a5b146e29146688a2698cb31948e88a3f12b62872632ca35143628c46328a2c95db0eec5764e8198d21b3caea85f7083e54649cb86332b964ff47408c3b2719572e21b95caabaf1d240965519883e187c63486cf272f527c9cb53bd96e20e12634c6cf0bae575421e95188d9f575420a85c5083e2a24884952f0e6e4df401d86cf0c7217dc9de87b718d225f2367d5d50b8a1054a979109007618e42eb8ab325b609bc138824726fa10d421e855d15121cdc2fb86cf2bae0c4c19d94cd14323a3459d897d144e412c52255d7942e53544b78969173a2ce43be87b714e157560fd809309d65754a75844cabab171c96d95d3ab9245dc82c55c985c6090c1cf55adab5a51744b788e52aad4fde9fe95c8a7c351c4abc8e8712fa25fc66d894328c6284c6e08a06a7431b0c9f0539b883e4e849cd800d27ee07bc8ed93e8a6fb18c49be53a1801a1b0c0f7843727ee476c9d055d18c6a4eeaae7c4150d8635a49fb55c994d628a451c8a652b9229729fbc41f2b9e51c436093f6ab9f3e544be897b19b62dc4a3995cf27fa1e72ae7c41f086e42caae6c61905262f6aae5d4711ffa515aae4c6710e76467a426ca6914c61bf442655c785360a02ae2d17f072d21365348a63109a39faad4c23f2b520a02ae1c9db2b830d144d455bfa82e2cea9e3ca4114ce4f1c94e8a56ab7b29b45128a4314b22124addd29d17c53a7674e8ce9136956e68bb8be0ab6f0e5437b55b58dee0e543bc4e0785c6381aad9d179073138461718e10ab6345e41cb55af83ce0ab297dc2e30486547c1cb81d725f64fae1d093eb2b4b505c3bf895f15ba53f453695a527ad4fae53493eb14dd2e0e64f873b1705547e12181a4852b299c4de89d7052a27ba68ac8491a2933bea658cef2a3d4a6e512929b14b1))))) (q (q (q (ReplayFast.packedGroup 6 0x284c5078d3f25be28229f9cde528ad349e57b8a6a984729ac514803b001e45242608c23148d33be42494170efe25644988a130cee1bfc36d4af19092349c677866d0eee1a148af811527d60e7c82c83990bee08cc12983a11f2a0a844be8b9d27e629bc5788a68a7e72cec758833b06614fae08a90590732172c96d8de5027e13842fa53e18d06003a82ec10d089d33be693809319de044c35788df03f60b8c1cf4cefa792024c3688cef03a20b8c46f839720ba0e7a677c8df0be209d413d81c5142a33bc1cb82e505ba07c4156803b15332a6400753c981261aba9decb711c5133be1e68cee83f7237c0fd81d0a75b059409e805ca75714dc63b4de58b9e37929d0c585016216da93ad27503a14e362918584a673073c9c152fba66a457a92dd05925b545d63a48d3ca14f13040074edb898200ea741c11522bd34ae016925a9a4f0f3450a8cefa7863b0a632c81f11a530062e584e122fe2b2e5c9839d0546094a55cc41d001d24763f6886e8cc30b5c248d15f0ef1113e13d83ca889b457c6b441fb84f60e6a0c7cc9714d104b601d81130b95024e09681fb0cc2124455c8661092204b404984eb031e113c22693cf0d8e0f1c2e585d10bba2afc006800b234a107c5658117006e00d4a04891c959704b404984eb031e113c9e78661078e2afc8d2841f28363c5c3bc82c1141224e65658a0a8923024c0c784eb089e1244613841f19de024c0c783c709d6113409686610b961774005844f09224694613841f127252b408b803728124e2a49cc093031e0f1c275812d0cc2172c55f940d234a309c0fd83bb2836044c36585f10a3600ec15c95a88cc3024c0c7812d03f6198449c83fb249524e649c809309d6063c22786610d8e1134006800b092250348d283c7025a07ec20f924b0b96174c92b8117006e00d40ab940903de19ac3c48e83066e55e44249595070924e604984eb031e50348d283c7184e04b40fd841f2496172c2e98113005e506c2f8851b007608fc2f893fd1e2e3a0ca448849124a24fc35c81d7055a0abc3b346618126063c2758c27025a07ec20f924b12721984a4f8c00927313ac049818f025a492c2e983c7089e1244613841f127252b4632493989d6024c0c791a5078e04b492585d3005e506c78b85cb0226503461381fb083e35a4a3e86cb0be2522428d895900761dfc15c95a9076a505a0c7c12d03f624e46958ab91a561744049818f1a4e10dc09684111272177420985cb24ae161427586c30016045c01a82bd001a00dc55f86a50d3607ec20f940904ae0a041d0906d27c6562c6b18edb05820cec1ad900b280627dc832898a9a5724e40c78d270826024c09684eb03f6429c1fd8d2aa1674e340f750a789d604b404986a5031e349c2098411086e24e485386c3001a002c34d85cb0266495c08b802f006e00d4a0481ef04ae0af414083c51626286453a9578a14f1efc69550618266172a82ad06d29b13c567458a1897b726bc52189e103ba4f5a49cc18f1a4e104c09680930822172c20f8c650266495c2c2418f812604b427581fb031e24e436083fb0f9a51ac3e98d2a927307ec5ed8abf025a2f142e48939086e04b478a85ca92732f6c55f83bb04b2063c2e8879b0d4a1a6c3468093025a13ac0fd841f0b7251ac22386d107fa172c0898779072a1f441408737055e0ae401d84f105ae0dbc50a877d12b2257c5a2893112862b743b3876b09b23a7460585570ede1ae449c806f138524e6408802710e224e446990550e3a12c436e4e9d946214a450d4bdb831e024c20f8bdb0922120c677d45318cb527c50a4bdb831e1a6c049812d09d607ec20f946b088e10442e58133005e17d4a0d93970cc338dc3319452831f1a9434d8093025a13ac0fd841f031e1b0c3608c4528d6002c2088d690b9604cc089802f2836199c33085d10ef251bc1608a0b14322f5c859860312fa3e525ebca3113662964a0889e48cc304cc01785f50f7e4de43304667a2fe0b5c22546618be200340f8800b0116198428d803b047e0ab413b8397058229d4ac34661803e198433380ed19de29d6a2e8bab12dd063e0c78851957e1744a52418f825a13ac0fd818f005e043409f839905c60b94a09418f83f61a6c4288437065229d43628093025a107c9e7940f142a063ca2e485181261a6c20f946b28364e5c0fd812d012613ac01485f528d6111c34d941b178a044c20895490c9216e42b08d690da2285ca2e885112de21245ce943490a317c4a2e896f12e225a45ce8943167250d47ca8851007608fc15c82ad2b52075c9f548518f72054c278851b0a3a1dac30c828917b51b3e278803a891f26b40ee89de812704b427581fb083e15642ec855d25b6175c2e68c6501261f343e887890e6e1b3c6139313091e21440058413086a172c3669257022e00dc01a81570eba03bc559801d04e209b41378313044e075c74e8a47145229946a48bd72a9d3a76508911529ae2492247cc65025a13ac3678c272626024c0fd87d10e6e1f343c485cd0bae4b6c2ae85d90ab2107c1b78e8120c2125424784350d8e574c08a811302fe03d4853942927fa4a543bc868b04860e5c1d083331e2e4ecc3d3896f1236336c9e48e9ca14f044c8ba9480a0c3107c80c919d0b9656d478b9489209f2494a22438183920c3a049cc65025a13ac3678c27262617342eb85d9083e) (q (ReplayFast.packedGroup 6 0x50fe0ed8753222950ce123802ea8072acc00753cd89b61e72678c41f19e2024a8fcc26f23f14ef685887a0a6e310bc38c8690a64313f48634e238a02158c7114ec9831e2842458c8b108613a5e5b88c4a86ef25ec1bb93bc982b02e4232800e840300b4990418f94320a441008c150e3e1a043578ec90522080460a871f0d021abc0c78e972af609ec38f8681038e41b425f8250982b285460a82011d2e34b62ed906c982f29647788764982b080460b897d1f2e4f349df8a130cee1b1450383cd1f2a4dc44248201052230542eb8abf2afe072c69686ae982b16e43248c1502a62b745f186b70d721164ae653cd831e55ea9b8ca15031e4dc29dbc9db2b821dfa9b8d5690ef9063e1008f97031d473e9db8f948403080450c51b3982e24ca7f6c681098e13cc7edc5cb026641ea7b5c3d703210d2e5b889311ed638a2100c201142908662d18a7e840308041a582d5052208641a88fed1fb61df27f6c1cd0d023fb43574fdb92ae2ce44af8add0d8a4efc1e694451a5a34da10cc21904020d2c7ed877c815702ac007502d85aa1abc18786830d0a56627edd43512ae2ce44af8add12b221249df8f9507aa0f5c2fb902d137629ac7ed81d90cee325c5238563236641ba816c95716723e542fb884912be2b745478fdb12b22dc481383d707aa255c59c86ff148625d48164fdb9a6e3f6c97d4fd98d463f62881c07f0625418633c86b6a0bb46fc280894119b6325a6f0c9a713fe4f4c4ec4b5d9a6227a256cc585091215fa100c2010ef9147e90089c284030a44100834b12ae2ce43408779122a131c279907b281a41821b8cba116e2480456c8b10869708643be8e8b16b90c7622d831d1bd5086682e89f084034174100821904ab1df43629446843341742f882010d8a0d2c1b8821903ee212412a8a2913aa0d344cf910314ba14a43be895f12ae250c59c82630ed640f471890ad1bc1095682e82010d8a0d2c1b8877d12b22dc4a6e42198efe257c56e86c5288a21243bf895716721ee41e6895916e21b1469682190df6095428f8a289a5b1ddc8af80b90429308e0e592da8a3f15843bf895716721ee41eb83d512be250c59d85b920ae46fc294819084ab4804a6d42198ef20b8416f86c505221abc8e781cb041e086412a8337055a02eca6e8c2286e3280c4f989ff138245244fb943f069a262c88189fb0efa2cc46e0434b8b720d2c3be884912b2255c5b88b392866557c54e8e2913d10d2e4248a0313e627fc4e089d922921bfc1a0877f20ae2ceca3385290a3e0f6c1ec81908403212436894612aca080437f834b0eb6402c4d185cd06e2163c30f91030af6486c228877f26e2519c1b98d2c86e3500ca3093cd29be14dc4ac946712962dc41b88e28869755944d389c1069650fead3877ea86b1a0469b54298cf64632a12c3a7058a0df2a09c67b20f1486e1a5834f130d3dae1d483ab06e63dac789518585aa442669b86830d0a1a74acc936285231a8404942019d62257c4ab8add1672461410089d1137e35cc4d1420185221d2454e8201134941760c786990d46442483d905d1ad2063c884872324361b1450a86fb1d622564a08cb71281f1e7450b521b942a1beca0b921aa81b17dc5c6521b9bca28643bf895916e21e745148a5d0e7e486a9f9d3af1f294f0e9e1877ea213442416b818f0d321de29d6c9431b8146b633b87391a62345c932896f12e225a429d853d19b6250c59c8c85237e1ee41ed8a94a213063c34c8d69142e51744b78b9d2a4a285282ec2d7299d40de0149059076a0454a6c4ffda0b20e647fcc13f0795214682e839e86532afc34094e50651063e428818e9d93072c55f4e979f7217443f04b8796722e1c40e94fa99df0b8c1cf82ad206d31a617291ac8feb073c55f418f831e1a043fa910917f31714a044b1b8de64fc43af47f58126063c7fc868109e62c6ca7187f5097e131412781c50de600bc3af93f122952c6e172811527d6172ca7293f1097e131401793ad00751fd6049800f09e7131c20e86f10977145ca04418fa8da16e442484bb0fea19b458d85f71f2a25f44bd897f19b624c44a18c6914de29a48af818f19f21bfc01e86d90db61d9427984d1080e12c40c58ec896370b5c4248b1b17f130065fd87b896371a74342868305ae2c6c19d9181005a34fc0074b1b90921dfc4ab8b390f720f349f5915e8feb12ec424836f012616e435781cd163617dc7ca897d12f625fc66d8b9d1262250c3be89b914de29a40c781d90dfe19dc5c186d90db61d9412d84f309a2101c3fa4b1b8976024c35781c7039e2c6c5378a690dfe29bc69f800f05ae30042e4879d083a25bc2288cdb031d2c6e4248b1b19dd34fe16b8115180133be0e681c7039e0b5c9f58c010b9237943be86d112b2255c5b88b391f2a33bca2e93ae99df003c578c465083912ee57886c5097633bc3bb88491a7e2fe65378a6922be4fac1e68bf90f7134fe3bb884922be2c6c9f544bb95e21b144248cef09760f343dc897d12f62e745b8877d14de34c45344cef8bee3e544be897f19b62e744a1877d144e29bc5348e571b82291430f8a5a98d317dc7fe44bb95e21b1404987790d5e072c10c820f27e60b7425d85cb09c200bc8a5823319de285a25dc2dd05ca0b8c2f8810d02260e5401782ad001e12ec01d841d09e211a496d8de51d2e53cc63481532b4a) (ReplayFast.packedGroup 6 0x495c2328c9aabfb317c75055fb92623a1450955f99472291c62b89d4a0d3077433b894b20d157de1f595beabeb091c96d4a839506003aaf9c1cf25b557c609883c8abdf13842e5514fa29e26bc1a289e084af1a1412b55ed8d024fc4379913b0d5d56a626295a8a3370b2c1d3919aa17728d4521877d13fe42ec4f455e5abca288a92dc5c724b557ae54a86baabd334ac69f55e788ce538c95d55e59466405452055e3943628744e285371fa157865168d491435577e1f687caabbb18cc0b281610b962b649c6418987d20622aedc51f142d574e4ac8b712b9f147c4f855cba02a28e2588cb11138556fea36800e9af704546bd8c68ab6b00a496d558785fe39b2ab4c687001d522e31987c8a5cb02b400751e58b66127278cc9db13e23c644d450db80ee003a808c7c525ca172a7b1c53714153b4656e89430e86445414387669d93317c4044e239ec63dda701c7430ec240445484cfb8e22203a0c7ca19031e3b22494ced108c122c637e8cf9193e2e0c4be8287056e246c472887723d23d9462a44998cde1262426c5dd153d126658481b30d21100e29b8ee8831f28540c786c908e655a4426892908061bec2dc85d7157e17443938e23109227344e889c70efa25644af8957123224c4715894315ba2ce463c91870ece2eec7ca881d215a431c14488ad1e85100e24c818f1e2e24a442695690d9211cc36585d70bb6174442481f721b633ec7018a31132228d44fa834d0dfa0b148ac8425167a415c8f28403107a135c4584cfb8efa25644af895715ba2ce45dd8cfb1769436e97a948a9c071df44ac895f12ae24645a28ba112622b7459c8bbb176a380c4cd86fd18d62bd464f881d1f9e47a4213828d21b5388e3be89591742257c4ab8add16722eec4c68a091c070d340368c4922623ebc5c688b91c4533ee7018cfa893324a4426956909321df44ac85d7131a270c5048b4529b7315c5054e038a0227344e08609207a2a74a6d95869633091c6344499925221340c786c90e7e2c6424c84890efa257c4ab8add16722ed40eb8e032ad217443f0818f0d92024c5788abf0d961ec4aea8369266a2b64195952b9dba003a58cc84d2ad2175c39f818f0d92024c57889290bba023455f8b190bee18c42e385c52a0a50243bb800f00ba02e4adf4b19831e1b2458c848d0af52c660c786cb0d9224a40498af1109a55a42e887e10e7e573cada85dd157e176cae5827104ee089c19d83690efe2c6434482df2a55573e0eb8b27261a07a4a158ad8a95b176c97a87b09b1b1bf47ca8cf9170625f40eb82af123636341134f2b8542066c0fa4ee99dd23caa58cc95912be246456e8bbb1632114426e85330a16172ca0f94ac92532854ae9818f0d961b244268929003255a450986fd2b9d574e49495d32bb31bf450955cf8bae576c5048a130efa479c4ac95d92b9d576e4e689d10efa255cae78b390b2e32544e455d99c562d142cb95d7a116282a494c9291429575613d8277044d574e0c786c90b521b2c00c877d2b9f1cfc4ac895f1232250c56e87650a3a2c66337873f19e22c62494d569031e1b243658abf2b6a573c1dd827712520cec1ab877f12ae574659c873f2acd24a600c8929044d446688c897cab9f55a42e887e12b97177471e55c98e4e22a415c92bd0dee571e289875eab6b55a42e887e1157e177413d8e3c909b213450a4c8f8392323a426d569109a56d43f092a50efa255cae2cb39239d56d62e89568909b55a42e885d72ad21f840c786cb109a4a9442485db157e41b40e487b12ab209cc9fd895716724efcab383cd1c012136ab487e1254a063c36486cb06ba165c2ed8abf0bba56d40e4841f09060f1c8c0884d295956d62cb801906ba176c55f906d03920c2c3bb82db05b2456c54c84650a661272ad6c2d51eb648447a286310c6a2ea2ad4c8f525b53f9e08a82e51fcd569e95f92daaad355a450c55a58ea64b6aacac75923e6003aac3c7b911560a4c0c6918c98c70d04631557f849e0692ab4c18f2a25557e09a8137061937fe6ff915aaa93235452353679eca4d9c3f2552580be5242a8fc2e32a3d54661268c68aa1b0b8c1ce54fb858619bc0da833d1ae63adc49254f385460e627e8c2c512913d4629b866f12362fc466d88411cfe2c847e88c8505a6109c7a854ef858a2d22192c891064953ae11f83969d6f24645d08eb71155538e6658ecf85ca1de23f7cabf0b8a171c178c3bb048e506c3bb839c85df0bbc60e4189902a003a022c66f0f7225f44bd891b11ca336c44a86950aae153c88a80450ee614ec0c481870fde0bc4037883f1d9d537e50e86031441537621691d0a9b7207c45e8e22a9b3575c51251f385be47ca9acce6d001d2a360f5803a8e131c245468fca9fcf01e49ac4aaf885a24645a28aae901f155c2a7806f18f51d4e1da81c905ae0c2a0c4c7730a7a426c0c38189222a1ed43a9838306fa203c0928fe6a66300343439330a94b27ec69289cca94706f41228280a9431a1c26388f4a7d71bec3ce528185ca4fac940803aa52b31a494a4bcfa3062f3aa44c1c90501520608a82e527d62dec1cf947d8c6a093401d48158d120b8c40a546d85ca4faa578c687098e2bc2a33c079001d518680589fca8b313d435b545787563c4aa23d17f05ae50ce1cc8397021a50ca80fc5f7141e276c4c68603203e282a47fc68711fd))) (q (q (ReplayFast.packedGroup 6 0x245401e8a0b13e226a44ed8a09141e3c6467483cf0a6e205a347c0970d1e0a447708abe8d1f025c2e8868e9d5f5414007468f831e3abc3ab87550d92025c2eb8abf0e4e024c34792a51fc20efc0e48e6f03ea27c49ea910f06764c34185801905b6089c4549402a21f443c160877305960c448ea89dea7ab2b649ea92b5816e00ea347c0970bae063c75787570eaa1a3cb0e92b51b5a505c88752b5a68e1f32347c097157e1c9c2eb818f1d5e1d5c3aa87370d921eb495a8dad282e27c48f2877f12be250c4ac8ba1168a024c56c803b016202dc9ea94a3055e284450489c3131a1a3c3b352b5a56a4fae3378a10a7ab2bc400752b5812e1df44af8add031e1f0c55f87270126177439b92b50ef2245435b845111fd4ad63bb86e9295608528c7c66f139d3abe0c780970bae1b24757918f20f33f849524eaf831e025c364877d12ae221c2eb8eaf1b5a505c83c91e525694e5e4e781b91611443e5048a11221e282a95ac9fd13ea27dc887c66f194541e66d690789d5f063c04b86c90efa25642eb87d11d5e27c45088a091386282c33782c5221d47965088a091386282c33782c51945463e95a92a5031e2afc2ed87a90f5a07240498f7b272e00dc299918f11fe003c16d8311061601dc11291e4a72f07243e89355a7de0fc295ad2a5279e2bc456c8dfd1cde497c00782db00ae1de42e586e5157e1eb40e493eea0f32b646fe808f079a0c844ed4fe1957e1eb47b3c1c92ab13abe9e78af115b202e4197952a812f025c50b4de1a816132a63fc7770d061a149aa4097812e560a5eccbd912d12eae5b894509573145c2898ab8916709fc1884371975625bc28f4097942e063c6f087570e6e025cb0d868111661b4463f85cd052254dc1b84e4b8ba641ea1b8c6810ef2379416082590e463dcc13781cf156624547588eaf12b20dc4758895916e21e7438a87a11d5e531483c4de1831e025cb0d82910fa2174cb134c7f8eaa58a46f24c1b8b965414a904b998cc62e7a5c0c7551c9522ce04b961b05223b846f24421aba61df20aac5172569025e21096312c36063ca5c86d108e62e6491c875d0552025c0aa88b327aa1f8cb1248b397021df44ac8b710d1a4e5c3d0879d28a2136c1348d371bc20eac698880d11663d9c85d4b818efa25645b8866d0eee457c0b783391a6242ea0aac0972c6210845cc875d006a52e436887372c360a4456c808f02de457c3bc82c10efa25644af89611742055456e8835147226ec53593d527ae34dc05989d52436267c675806d18fd05565b8962b02aa1e7400786fb08ca1abc95d8d3703a105be02b95ef1add025eb18842117321d74141803529721b4439b961b0522063c96d85d504b257fc04b84a709960ff43418c1b140629744dd8a6b148e19dc5c0877d13da25644af895712c234dc4988add122627547428af703b23f4438085430ac61fb4837864f02de203260dcc1b2c5d2e66a5c86d1084258c439b961b0522063c01b850d0a2e144c959809727d61df44ac895f12ae2b745f794951406297451c89bb14d6291c9ea8af727ae19dc29b936d03b2075c4558fd105820b4c4ea906f06a618145cc833482ab1e7437d86af038e514204bc2910b96176407b93e5022e157c01e85a30efa25644af8961173a2dc456e891328ba29744dd8a6b148e267c57b867726da076483786051fc2025c0b88154a97358c421094b924724cbc0c7563b8d0646dc26592b2a97358c428b818f0a264accb0d86c5084253c283cc77d12ae221c4af8add12b22d144d389f513b2076465190b120f14fae2d993028843285ca5c961b08421b14b18818f0eae1a04148877d12b22dc49f586af22762accb1cc7792992065c69581d0ab971a043bc89152a9f34ac7ed5079a0f22032a9bc68115e22b643bc803b02be02dc00785cb032e1b8435754b9ac3610843629631031e1d5c3aa86810e6e0a4404393a12a9e291c01d81411376280c3bc94c9058224547578eb113da52e44af895703ba2e041e78add110e1af4191867b2a6d553eb0d82910d021df44ac8b7127d61abcaf994d486e327dc1b889c8a7433f6c3918f7304de2aca043caf10b122b643bc855f12f2456c01d80b100b2021a210c18f2c360a44368954f0efa255c5f7895f15ba07dcb1887570eaa1cdc77093a108de23fcae58a47084200ec51489ed1bd60fbc48a808f0429572e14886d10efa25645b8868127d61abc0e694d4a743063c01d95dd1fb611ac9d095889fb7131c7ed9330aa9f4b6c770c1cb1ee5205e33c867b0fd241bc40b8568884328a4523845b14ba14a451c877d198a257c4ab80a10132027c4628add17de553c23e95cb084200543008a9510063b8435d563788ce514a6f0cde10e7227fab1ace630ef20b6c54c56338eee1a7418556319b2e063a742c6771d0958beb1592daac5b176496d907b1ee609bc379562b8f3a1bec35781cf28a158a626288f4ac4f41ecaf642579ee61abc12b8280a87700dca1d561dac3a1f32b12c7cd2c470aac9a3562188be587e22e8ae2ac3b0aacaee8af9256a00eab0dd60f142d58666d787d0ac2f00ec05782d50429585646e861aac271144b08cbb91421583eb05877cac1b056c0b280f2ac1725645b896099422581e387879cac0b1c4c652825f0ecd1a3e036868eac0704ac2a856018596443aaffc5d50bb2162464dcad928a6) (ReplayFast.packedGroup 6 0x1b3404b85950af611942338dff15b24f3ca5c8e6f0ef2326c9ea81f12a121ba437783f3055a0afc13a82770621040e0818a16a43b10b490e8d488207040cb1894272c7f5894508563d8b4e2e92a13c09707f61f5c3e492390a2650ec16a94270ef158c65088103012e58c436396250fae1f2439b9635141158ee4fb927113e558d6503870f085a49bc505507390ce023c83956318206025c36685a72c4a0fec3eb8ba50f921cdc3ab83f102b619ac28e870f014f029c3ce562591aa2862b0dca5d148e14dc5148d8f88b614a46c74103942e58949fe961b13fe27dc4fa93d113fa27ec39c81030f3a18144b7897317e2244c2b5962b8286193ab0dca11012e589c1aa8a092c36282ab12c0972c4a1b1cb1589f513e627f42168b46ac5728441af96312c56589ab18ca1d145a58be3878c40ac57586c504562593e25894b13d3ed24d15896a5c8096ac37581c4b7891b11ca2e4465495d3834e017ca1b55ab91aa288cac1ca3314ae4e44ab0ccd11481253604183610b4a25325a5cb4b177d0c96439809906860c9447b5537908225bca6a552b8b563bfa847c2cb211d54862d58c04a9cf064c0074bf588b62fd276dc9b3147e28c44f2845b0a6e3b6a292c525135d53660ee927ca3cb47942bf54b986aa39bc16a956d0ef244bc3439508a9572f8ca20ce971249465e5809197262550f6a6f94d8a72f27dc5f18add12fe55829c5cfdd2419310e5038c431425487690e8924a6ab002c05e5073a0e615b40eb88ef06620b0445552b1a9ce27d292bc591173e47962bd91978a46326a6b9c9ab144a286c4f989dd0a6e465c6b9510f946a1d2451d4fd599b63f52845c82115ba3f565f18a069f6f0b2c337853710421dd47fb8add085e109c35b86b9114a117c0f18ae3009e2a426d8c7c91b621f3263fcc7f0abd3b6e1658fd518f936c60aa92389adf2e6464dd2b10b952ba666d86bc8d1f24bc49e4097812e2852244c72b038a1aba1bfcabf0f52073c357425793e2284c33b82119fa2270a04bcae90da2063c04b868f0ba236c4148821126d2175c39b8abf0bb61774395848904ae0dfc0e783bf0d5e1ddc64d437f9d663ac46d6895f15ba2f6c1bf8a1284af025c2ed8abf0d1e08449b485d11b62095c69b82d5039e0efc64dc6830622355c63fd3e50b95095e0c780970d1e17446d882110bae2ba436885db0bba2afc39584891d66095c3bc82c11426282c1bfd4411411095e574818f012e1a3c2e88db1052208449b485d70da2176c2ee8abf04b21cac2448ec312be2b744a18959112a2d1439b86830d3a355c2e580f7022e00f464d825705560aa463f42578d0a0af40f7825718fe0e841e6837e9937269c4fd89f513fe27044fb943d221e2bdc0ec900f00de56aa244d3690522055456c8c9b272e02cc24492fb1a6e1de43578eb31d860b040d38959174233ae50489c319d62632574c18f012e1a3c2e88db10d8a0a441088abf0bb61cac0e586af15d24e226abc51309952ba60aa963a86ff0dfc12ac2c51385088e0e694cc8423025c347818f0ba236c41088291157e1cac12a822315d20efc0e786af0eee1a0c34296330622436c1b54ae9831e025c34785d11b620a44108825504463ac44af8add0aef26a44ed94191425088e55f872b0bba4794a4a87c900760af43d6940304ae24546ab4211831e52ac6fe85db0bba08443688ad924ae172c111943b1add088e6fe949501720cbc76d8ae9001d08463e487ad0f52176c55f8dfd05221b140e586af26aa4fbc3bb86852c764bec12b9431044608442bb83349b63422c3478db126d21b2c3648097031e175c55f85db0bba09649cb938b083e52e41df81c91f6e0cec986830b00321ddcb1a875d20fa0a7c113539782aa35ba8ead1871421422e6d887370d9607dc3478097031e175c55f825923aa4e2c84583bf1ecd422e3be895f15ba256448c89571e2e27c4509908b139e271c88a842723ce1bf40c3939726ce214a845c77d12b22d1484551d5957e58740aa87a90f5a1d74152829f0502069c50990bba3ce28426d8d1d50d96025c55f83bf0392556412c85d70d1e3c5c0c7935527161df44ac89311f6e0cec18582c105b61f44a4385cb094e42ec45595210a6e36c452055219b6228ca887c9f527a215427dbd10f0efa255c5f7895f15ba25645a28f1713fa27ec4fa89ff13b227dc9e886fd084e1ce44528ed1156a2c847db8ae30c0a15aa9aacabf0f9237f4a5587a926a952e66d6877d12b22d149c58f17282e52e28eac0970bba176c2eb868f1e2e1b240c791d5007200d4a4a8dad282e1dfc4ac8b451ade4e2ca5cd4b921172844504908b142552e64e38ca3139135be56c8c9b0b2e35bc05e549587da1f428eac0970bae1a3c0c791d500764794a0b877f12b22d14a559495271542ee78b90baa95757746fe51e587de1f428eac0970bba175c347818f006e500c8ea941707e237f48f2938aa92b28445048a131386422e8458a0aa3cb1dfc4ac8b4523ca27f44fa89ff138227dc845d08b23cd500e01b800b0982045c2e551d58d1e025c01b85dd122a1de466581170b963c66253877d12b224c45098a111b631ce48c3468f812e1744347481784f636c2347c0970d1e1b2c0c786810e3e2e0414886af0fea237c37987571d8600ec0a0895717de257c56e873715663acc36885d7157e07143bc93d5001e)) (q (ReplayFast.packedGroup 6 0x2ec2bd846708ca48bc01d800f0f120fb475c4ef1812e3bc48f287870f9a48ec91f9346a84f285ca03ca11141227c49fbc70f0a3e25bc505866f0a6e095442053df8e1e19bc28f896f12d2246c62995e2a7a3119c23284cb19354eb65328a29148e427490e53979432517c9f388d52b39494e9fe947127ee1e74b1889711446295c9d68a60a35b0a9c0fa509d8e7e29ca839c73f14cd045e2e588f500b639d408b504394ca28e4514921d148d40b692989ce9f2357e44cf4de189de1cd2499d5ab1476299c5158d8114910e06387919a820742cca3b833881a337841c082910206034404b92db039e3dcc49987891ed524ce06892db07020a4404b81cf1ee61b048cb86432b6a1b0c0818f9100fa003c34194030d5e11bc37d8f23094e284c33b8e850e7224cc7eaccdb1faa2f6a6f0c09701a20e042e695b50d82465c6f095008c871a143214f91839e4d8c95f86ae9bc30a4483d864a870303440818f91205a025c363835f208641cc9fe83812b6a378496d8f6b0f0e29fc00e908b001e500c237909d0eee10742538f172bf6413a84ed08b0ef2545c20d95d50b9607d401a8116a1170b647318779033e5752839c0971cde0d7c6f086c72b6a0e047ce800ea05b025c7c886c701a240b42e6919720e33c5c9e395bd274641c4424943d29565522838ca2b14920804a55502d812e0d7c363902d20872b9c04984390e6a157495f502d812e1b1c8cb835f2b6a3e74a63838185b601f41c092da9f3b23fca01846e9f23040c068854b012e16e436684730b422a0c6f08f910e5a024cada85cd0432157c00d85d500fa3e741d0902d001e501c7b5cf6b0f9940b6a018533093a46d420b87790b96521c6b693690fa13e769fe8f17142e1e8c4b7897119b6250c49a94631426284461f8af71d0a1ce47b7840109f640ec57e84b09f2339bc7c88093087e10d439a827f04fa34240074f919cde16842af807d001e103447f87d108a21cdc50b8a111db72ee468f96069507544c50c420190921ce4536410381a2025c1aa82d502060a44361869904024b6a34cc69d0d3240b2081c2d5012e0d5406881031bc21de45418ccb2b6a35cc345819f03322c4c7ce943707de020c05f4d7385aa1de4a01841b2512326c4334a8385aa39bca5c8e6d0d8e2b9c1bb878715050dde3e687c924761d549a341038b9a040c2d094b48207040c2e683771ae64e8a1bbc3771ae7162ca5a43779e2e4f1cade88d51456292439c94aa82070b541aa8e6f297239b4007807d25b60724a1b40d1942e034404b810306ee35cc76d83fb0fae3dae3e4943b24713bc604b91e50f0e36c276dc0970d82512241eca35107a286a6b9c0d1012e040c36082910d0235cc92b87d70f921d5423788ff29913aee22d8537064b07741924d7382063376340954f2991321e505845b0a6e334484586010cf215b457186bc907b28c49ef8a2c81a3025c08186c3213a034453983772af10346068909d012e040c36186c106ee0eae50c884907561efc2288a1315ee2b744bf956687570eac50d89f3144a277437f82cb23590eae42483ab288621248d189e52aee518a1e9c9df1d3a25da1d5c9ff136e29644f48c351de20f4c1658a9d03ba0eac4be897f1302222c66d894312260c9c75486bd0ed6339c32a8151068611641598d3886ef025c08186c306aa46121a5d0710d6d034650b909d012e040c36186c1052216e4068834b190e0ddc50e8a250cee35ca1bbc9f110921924aa5837714862f6c66e8f6a86ef3aec509434ba8e22124b2286770dfe509c9cb91a31db5034650c82d51092034450d89f3143a289429b86770dfe0ddc3dc8975079a0d2c7ce89251f210346b23884906aa20f432480d113ee28b44d78a430cee3dac4be897b12fe0ddc66d8931128614f429d8c9703b23a1479687ed08b223342584f6b8f6e1ee481e905d1ed503461aa845b01a227fc9e88677248e41cc1e68dd281a3116cb26808f01a23aee33b8e57124a2b745b8893112fe38a482186da81a328d429b80d10ada23bc4798bf1168a2dc4462897d1d76409c3cf94570f715936b248a12907b212416a86fb0e2e1bfc38a902d13fe26dc51a8a43038e516c22d80d1225e023c2b688f311ee2fc456e897d03b22f8c3dc87710cf2013c41e564ba44644bab23d4711092591437f9649011e591ca1356499626219c0eb83cd28ea2ad2b23c6ff109234c4053896f0a522fc466d8deb147d5916ade8a430ede4a6a7f6c6811fd935964fb93d1134e27644c5845b03ba21cc6b286bcac870b6491154d986c216ac03f817b26ed427684e8102a84f537c68b509d8d020a447f6cfed2991192e34086af09e6071ca684103812e040c6f0964314e6299451c873f29b21b1c514909d27fa192c22887bf27ed427604b86c7145207dc532866f1bc229cc39f8a0305d2509c92b89ed14ba0b2c84e54d9ac86299433781031bc229cc39f8a03012e1b344dd93d50b2a2b649fe857b011e11445dc8925125a24644488693034e4e2ca6c89eca7170d549c55643820658fc6f0c0971bc21b1caeed1e50f0e2bbe3e68db10f92577491f8aee9bc3025c366859515b215ec6ff8c9b08ce119491787790f1259043448de1280d5906a848944ac632354a3854cd885a28aaa13c0971cde1b1c16a87790d0e003c99a80b90a4611ac58985cb006e083c9f294cca7ab) (ReplayFast.packedGroup 6 0x176c83c948ca3af0b14508904d135142e64e786fd13a141e66818d56a0ab1f341f782ab297d40cea018c289aaf002c6ab85caa03f106c04380970fa64a942ed8fd520da407caac8f6aa03f021c04b841b0fa64a947ea91fb1ed60d549064fd58bb62afc836827d0f61106e04385d1010e025c20d86c30d823d448f287871a5a51527a8c6c328aa1b04361829110b636ac50c8f039092591433b8fd512fa3e546ee955c9b571c7c325437f9a5a0dfc3d696329a5b34b47dc485b8522216a20dc0870ba2106c04380971b563d4436391e5157e1e343c385991e053d4620d94549e07284450c8a09141e0074503873f0cde10b48cf86fb0f6257540eb8bb5124a2d142ab89c300da26326d5ca11012e36ac363841b118f19bc6438a0513ae29245158a3b14be0b142168529118d3bfe510921d147d3bc64f98a1d29be100a6fdca2d14624a74af04dab8836021c2e89454991f16b477f4ad99106153a20dc087012e174456c841b0d8e323c133c1f705d236ac13393c69b570ba495287d904ce2de6511958314cd099e50c873f04ce27dc4f98b7913f5099e39f866f1bba25f45f88cdb2bc21adc35c826729be28744ee96211eed099e6bb891b085a2c2c80b869104ce061c165909b1081323e04b835f0d8e021c8f285db0bba2afc2cc906d191d2b6604b841b0d8e021c56c8dab0ba2080478b93c72b7a1bf46438a2b1476467c52f4dab883641e40434c878e7e281c5058a0f16f34a746a44ad985aa025c363808723ca1de43c392a51996176c2ee8abf0392415220dc097010e1b345bc841b0ba22d2c56c8595193615ec20b850f0bb6132a292c27d257e1494185441b96f2025c04386cd1aca321c16a809706aa1b343bc938b15b2326c0cc841b2c8135963ec963c990f1b3463f80c7062a28645058a091426407c8e7964912fa023c8eb4c7f93e228645088a0b141226a4509898d239e1bf47a8897c96f3025c04393d5254a1f64a5c8b4b93e2283c5a3ca191422282c4ed89a90e7e3a2c30193b090b71b0c1aa86991a6d149602a808881a31b0c3ad4087942e034404b80870d82216c2928b46924727344e293dd12462742292c097010e2d2c06882910a4a1b0c4e189f116f226a25d5c55f25b601547b981c505cd2de696d8f73034e36ac2544b4b942e025c043829110b61b040688893168f462c467cbab209d224e34093a11fdd149604b80870d82216c8c586c301a2233c1fd87d7079a1f2439b85251126280c51489bb148e27544f6845b067a077485c86bc9127025c04386c110b6462c06886c3119e14943eb8f6b012e1b048c583fb0fae1f2415587370d860a443aa889313e600ec6b2815b0b56160a449c6c307f61f5c3e4875513861a0415583cd0d820fc4725815b0d5e160c0d385ab1412224c4d789a5246e2612449c4a9067a0d244c445258fae54ac50b87d70f921cdc5a389c313e228241628b4b0a4a26ac4d78893136d2d2e1d382c51416281c29b8b4b08b6491c4cd4b478fae0dda467ca17012e021c360885b119e03446d686c3138627c41d3918b012e283c5048d2512de25cc472887f17e2336c4898a070a5219540b689a9177e263400f8b470f121e1c07a805f19520bd419e89e0968f1f2439b8c8713b5233e50b8097010e1b04a2495cb010d216e068809710b6021a449c6771b45216e4e189f10d865632043c0d1012e2d1c42d85610b162c049898a831de2462c6d686c7279e4d2c232855f2bfe54244e192db00be1a2450b80872b02548c37d920b119e26a242dca171422034404b885b0d8e1c3c449958127be270a56fcadf159d224e0688b4710b617344f88097062a1c3c33786c708e6152c28f8a0b12de25c448d8cdb1da22e4434889c3058a34040d78841136615042a187f1000e217c45b81e508621aec26b85631a19216e50b8a11012e2d1c81986cd01a2216c50589f11b5a1c3c33785cd0a3e25bc4b88cdb10823b442a0854311263524503489392de246c5c8896911261cdc39c87c90fa21e241e68dfb284a06bc0db8f0290b71c3c3378097168e40cc2e686cd01a2216c4fb8a1d147e147c294896f12e2246c4a18cf11b821d9452187370f921f443c383ed07de157c01d93e516f1216e1ac83150e1e173442d89f313f614a463f8d1d1a9131fe39b87390f921f444ff878707da0fbc01d948f098a31fa42dc70f0cde07dc28f896f12e2246c66d8ed1172237ec16281af108215042a187e910b607949cf86ba9bf725bc48d8b91034e25c44a18cdb1aee1c3c33789cd138a14a4644845b08fa0abc35d80111bf540ce5a3903314ca28a45398a4708b62eec94e85cd14b940ce5a385cd2c4a288c5338a41272241cc52b8c93253a40cc4be4b4781a2025c5419427168e462c3638a171422270cac0870f27bf147c4b7891b233734044d4518babba025a5a3c0d1284e2d1c50b8a11012e1b1cac0870f27ee27d44e389ad2336277a5a3ca83012e2d1c5328a391452291cb0d87d7195e48725a3ca111506025c068870f27be27dc4fa89f3085a2d1c8c5926ea7bf4f7c504518b8e6e462aa13ca8301a23bc4a135437941614dca62870f0cde147c6f4896f1236336c4208b910d720b140fc89a2a0871cdc82183ef07da50dc51989fd1446273c520845b058a14dc92394bf14c150de39b8a090e1e4f7cb1d4ef1812e3bc456c85950172)))) (q (q (ReplayFast.packedGroup 6 0x1aa2663ccc71dfd488e0e695589903150c640517d838e45f2769cb4516e222ac654902f0cf219ec03187e4986b1ab421b915a958b01b419f8ac494eb14dc8e38bd08cc7198c50b47af8b5629d2331c7af010e30d476983552742198c3ca4ed393e2021c2a687af186a3b4c5048a0b13b6286439f853705962a744be88410cda471a7cdc5a7172d3aee5048a0b13b626345038ebb13513b4e04387d727423b4a61acc3513e10bee03688e510fe2df47a982fa986b3e6c04387af186a270c50c875b06b21e5433187909feb16ac8e94c359f3627c4a6289db14321cfc61a4f9b8f5e153404383fb0fae1f243c782ab0b4e3b4c1f789f11412282c50389c3007614dc22d82c50eaa491c5094ed3810e1f5c3c785a707f61f241558f6b0d02392c35486ab28d64f7a66ec6a90d5651ac7d14a7586c61e623d7ca170f5e3b4c53a89f513f627dc5028f9b13e529d650780870a9a3b4c53a87df2742282466e87770d021a0c3428ff524461e840078361074201dc1864ed38f5e15340438ed314ea0d5416a87950b6234dc34093d525424f94a48830d039e57c2769c9f114121ebca1b8a0f018e282c50389db08b6334429482cb0c021814a1e890f12de19543ce9029204e05d438a8ed2a87b14dc4728bf119b62104654856d0cf219ec01f8ae30fd21af43a18a90a86f283c0438a750f5e16c45a18a091416263450389db135214dc2948fb0a763284c8d18a0694eb28243d7854d010e4ec40638a750d02283c50594d512de23944b9891312e232e420f86a920f6047c5038ce708b614a430086050caa470c3a18d38a7634ec45045427838e2beaa12d46b280f54bc9efd13b0ded21861b187908f5f27c404388610f5e205e2d683610f291ebe43087af06aa0b5440b92a099bb282c4ed8a190a6e471c60647af8a9a1ebc4308a09141e3374911c98d141614dc50989db143219dc3018c709feb25a47fa8b39059655d44f748618f5e27c480587df1c3e28244c694d510c225bc3b788e518aa270a7fac96f12d22ce4aba8fa91fea29b2847c361200d1ebe4f8854d010e423c9118a092452572ca2e896f11ca270c16294db133619dc3d7522386aa0b548039223102e50d49ef52679fa225a2847c54d010e282484788f90a0e4fdc8b893b106c6499a7a9c1a71ea5499e93394c52a9e1a0404396390d561ab437d841f0f3e25bc472953ca4cf36b45098a0b0cee1bfc93353f789461294831851727cf50ec3e8508f8a9a282484785ad0f164ec46b6c6431ada1a04aa794d09adb190c04393d527be205c0998d6ca7bf172c69584e10bea4b04399813d061a1ddc16d94390d514f5601b93690fa20584a4985cb1a56138439984cb279f1a0c35453c7832e1aaa9d8d4d512de23944e18a0b2717315c4c6533586c6401a847c54d010e1e443e687c91ed60aac1f8816119ba0cec588c6810b961b84a6a86ab12de069c43f8b108a9b285c2a68a10a08716442bf87bf0fae48ba2a6c54d266a410c2a6859125cd410e5088a090a9a021c821925927ce27dc3eb87c90e6e49c44f985a7271a4f9a821d38b0a9a423c82187d72c7d410eb1f8087274215341fd90430f914e861aa8790a11f153499a938b14121534043908f0b564e82847c66f11aa423c3e487372c694e863cc836306c24e5c3e48737286d4e363eb878ea71715342d392e7266b1f5cb1252e7810e1e3a962c4510a3a126a192c45b0649423e7d48a2b149226844f7845b211d49a619f898c8a9b153450b51eb8b3216b4b0d454d942219bc2a6926906aa28248b88087258a492c2838f8523d54b16b1389f0a4d349a450852a18b9634ac27092c1254217d2934c66f1412021c9348ced23d747ac50352699412581c4b788e50a9a49a416087731dfe154402f92c48a9b4cd4043924b0a0e28449c58a0906764b9c2ca84a5262a270c4f88dad0cde5314692896f0e1e21044ae854d187d4e2e5088a090cde4e2c1ad8dad0e1e499c505538b867627c44e18a0b131a5314a775335a80e021c6768a0925cf2844b178a06a57f165401d816102ca4e342e5518b94ba295c46a8a5ea03f16547ba857e902f04bc186830f2816205a5eccbd91a4904be029812f01112d261aa87950b2a2d227c9c3630f293bfe160877315b60c325a4c2d5061a04f4044800b266a02e43ac846b16260a9c01b83f690c3270c162886092a7281c7c9898c90c3285c3d7d4d512de3d8c420441b86b2515204bc66f203d021e04385d7010e174404b88610d82106c8c580870fa63ee41d08d2d0d860a443e68d870e6e2afc3d7827b1ee645a435792391ed619b43bb8513062a326c897833b06b6254c77f92bf13f62d2451f52bfa57e282c5a4c2c50a6e2d246d1898ea57f27dc4d389f3257e262a77fca1b135a28b474e899108b63bfa4a9c9a3139227144e68953257f116c2948eff80260d2a430c0870ba2021c04b841b1b0e1cdc43086c7231628445048eff253b281c50585371b1d407e2168ad8938f271c4e789c923fa2712430d01f010e025c20d8d870fa61b34b0e929d1b5a21844e185ad1422282c4ed8a09135226340da8537067a0ac2430c097010e106c3e987930676407c94e8d870d9a58743e6943b1ed61cdc2ed840d0a6611c4973849d0022270c50889db135219bc0ee81b5040e2184674529d8836021c04b8d870fa61f3482a92390a26) (q (ReplayFast.packedGroup 6 0x3741b282211b962afc3d687a929460a0400786ef23290cae340871f188a1de402c832b032e0b9a40bc05b08362aac40b808716fa36346438a3327223cfc5114b7d8d021c7c35494250d55205e0438b7d102e2df45558c7f127227c263fc08700b6106c60d8c15a54a3f84a5c49399412282c39f8ddd12fa2fc44c6893913b52df655583d500b6106c0438c7f182a138e4f8873f0e3e1a043548437083e3fbc5048ddd12fa282c4728bf109c62df44c64c15982a515263fcaab142227c439f866f1412270c201ca0f1416180c2014c1b8d021c7c3fa86aa982b0d8c7094b4b9e2e22aa5a4c57f24ee1612597c45122392aae1ea8a18927302647d98a0e8a9b1eac721906c89c727344c389bf01323eca20dc05b08361f641ea8087157e1eb43d484e30a9a0d845558f5f1272073c59786aa95570d843d68abf1fc20b543ca830b061a070c06c912e92730d8450c8e1304ce3c0a2a6c4e30836016c3d487ad157e176c3ec80870a9a073c35586b10eee1a0c9da830b0622111c00d878b025e172c26e8d9d0a1e128a2a6c4e30836016c3d683d5010e15345a489f1143221245048ddd12fa336c48d8a1114263f7c331cbbb08a215ec2ca8a068a9b1eb42ee87d90a9a24e44f888490cc6282249cc35505aa1de41868ccb0111198e5058ddd1302244c4be8cdb17e2283c29b86031f662aac2b485210cc633044ed466393122664b0f91148a9b1f6478b8abf04b2299c5248a3b140a26845368a5f1f52080437e854d13de3f8463f454d9f6e181463844e38a9a106c02d87a9157e1f641ea808709c6198a463c5950afe30542bd466393e2270c50482c52016072c35586b10cda107c49c454d8a9a016c20d87d907aa021c78b86631fba0d6c3ca85ad27c6231c4248c1b1de2363429b8b4b190e27f26c6cc8714812d2e1628ee915b210b49c848c79b1e28ea331c05b08361f641ea945507aa016c20d87d91422153455f8259010e07dc1ac87950cc6165450c88491e2e22c65048861941e284c5628a068cc728445048a191386283c4c68a131416180c458454d80b62afc20d87a90bb61f641ea80870a9a198ca2a836303961aac3588683200e111a331d45506c63d7c50c89f1109251541b18f171b5a37744be88410cc600644638c1a8cc73d8c5188a2d146a28cc3018d8c8a9b0f5420d805b0f522afc3ec80870cc61534271c4e303965152271c6ab0d621a0c61785950afe15ec23384e28a9b27c480581cb0d5619b42a6466380b6176c1ea8f170a9a198c2bf857b27a24792331c3d500b6106c3ec8f170a9a198c508441b87aa016c04385d110c24e8420d879090c30f5402d80870bb6177455f88611f7234b45bb827b20d61ac433686830f1e30bc2ca85ad0a9921861ea80871696300c4309454918f14dc4638a409b1f299c5248a5f1f52363c5154c1b9476443c6fd8a329697016c2ed83d5010e306c655906d0f621bec78b8a0916961e3c2ca8a11143221246dc8ddd140e467c4fd4db992f636e47154c1b9e2e0f540438a110a9a1e3c331c5951432212433189f513f627fc4f98ac58dfa467a331c8491bba25f44bd8cdb12622eec228946f0b96129c8c38a128a9b36b44f88a091e2a282c29b88ab129225ec4708b9b0aa2268403689d687ab016c04387d30f220f5495283551ed50f5602d87d30a9a0ddc02d87d30f9a361c2a683ef15f2021c3c893151dca1e3c1ea85d1247216c4286849f083e198c7dc83a1141627c43e98791067628244e182c520ca2632331c5dd2065153602d80870fa61e3c1ea8d870f9a0aac1e6854d07e2176c2ee8abf0ba2103471e8a9f0742306c374906b0cc616b45048a11253a283a331cdad141628244ed89c3158a26322a6c05b0fa63daa1d5cfd110f5016e043854d0cc6016c2c890430f2a15fc19d808f07560d547cf868124ae37fc3bc4d6d909227c46ee897d11161b5c4ed43ab8cc61534043805b0b221e542bf83ab065602e424843ab8cc6016c2c8857f011e1534043879520863fb4340877900b20b9c0cb8e4b0d55016e6b686630a9a021c02d917107561e2c2bf857b0a0e479464d8f851bfe119c5f08d9c9fdb0cec7cfc9f114323bfe74589db277e337c36b44e389c6326a1d5cd6d00b60d7c1aa8663010e1e3c2ca83d51dfe563c02d8663010e1e3c2ca83d51dfe35b41af835507553bfe77f854c87ab1f246d887cd247e1d5c95f405b9ada198c7f68a1700b61e2c8f2405ba0aa198c2a680871fda16e41ea86812a9e1de457d805b1f3d4156331854d1fda1f246d8905525413fb66b6833b0cc6153404385950f1e15fc2bd808f08ce11943ef8c9b09c61a043bc82c10656016400781970d561bec37087d1079a285c6b8c9f10a3e35c44b744e382de3674265915f09c53e7e0cb800e87ab0f545044effaa9e30bc7f64d6d810e1e443ef8eff0cc6153404387950b3235b202dc05b00b22dec8404eff810e1e4477f87de87ab283c50c94d512e225a44b989351672244c7cf8f951426182433b8749138627c459c87b91fa20f5429d8a91115a3ebc11b8c609dff285c331854d15fe3bfca2495cb0a99468e8d18a129dff198c2a6808714121e542cc8aff254227c46d694c529aa25bc4b8887f1286270c77f8a0ea543021c340954f0ef22bec0cb82e700b601645bd846b16593bfe9c3926905ea01b474944e389c6) (ReplayFast.packedGroup 6 0x3d062d388f89db31744a898ed3808a188c50c44b58a6e12d25fac2cb1db12f5e5a28b71238a32e253ac1dd0a6e0d0c04c8ed311120c8a133c26714291e660e6917d05f5100e38f87f52792306a17dc231045a0a6c0fa426793e2099c33b866f0ee21dbc02285f705f6100c4e1879914223d4460d8f4114d91e66337876f0cda1f7c5048a0b14221e6478a8a0f1432285c5fa8a750d82281a3ccd3a10d8250d4b2393a28807270c20187d3254a34b478b4403808a17dc50587710ede19b49f58a091a6e283c50b89db19a2281c847898d19823b4c477426793e20bec504826714162f5c0228e711b86270c433808f0a6e17dc2b58bf112fa556a133ca0f04ce0bec0228a0917ae270c3cc85f708063d4460d9013943236be5c68b4792fa336c2bb4939935250644ed440384ce0bec5048bd7168d099e17d8a0917ae270c3cc826706be01147388f51039a45f40fa8229227a0aec18582790eee4142133c2fb008a28245eb89c30f32099c201893914311e665eb80450bee1f7c4e191d7244e0d842d687990d822a0a5ebc045241617dc31b86390fa62f5c4e18daf1a5a0d548fd8fd5241936be3e993a124ae36bc8324bd79416404c4e689e5254a34b41658e6514ae48745eb8a211c370d7c70d50138a6e270c9528d2d202626a44ed94b71425404e1af87910d8e281c8098a10a417011431c86370bee482c9408a4713aa00ec29b83ed264e476c43381d7011e15ac4798add156a4a5c5355281808a17dc9058a0b008a18e431b85f72502270a94bd43529714a061aa853700760fb4433808f0ad623bc663cb4516e2331c455520b942e4a04505853724160b2c4f28cd113b94a064e18a0b25020d848039626a503276c29b8c71131912d674484b512f9489e50593ed244d475e4c68a0b0a6e459a25ad3ed108112c68c38c7909610f561ab934085f72854102c3d5040a12d417d89f09e4f19bc3b78f2714810bee2e882fa9e4f351451144e394ce1c7c53642fb8bee188c504876f0cda1884337867705f628645c6875b142225f43618bf109c6291c80a8a2889c72e344bd8b7105d2147c37d86a928d650245218d4514490bee33785f70c4628243368a19171a1d6c4be865b0d8e169c3cc8e1f067628445058a17074e0bec4c644b593e20f5410286230bee28245058537096908161ea820513e2138c5054b798e3e103c89d86f289c7475c174900b0ede19dc33785f71e4e138c2018b790d862df494d8a6c89c70ba48058a1914221b0c6a28a0709c6284a793ca090cde17dc7938a16a3af18e431b91d70fa619dc337866d0076284c508871f0eae4fc43e551d7941217dc4f88a0b142e19bc793ca0f0ede0ba4a6a8d0d12de23945f8840b0ad10eae4d08cc113dd08164f88a09040a0eaa25acf271431100e2d680190d8e3a94323816702ba38521d5ca190e7e100a102c3d5141212d42fb86370c720eac1028a0a958b1ce45624205942e283c01d87d3040a3eac3b1ccd1140d081629b8a112026281c2d68c8f1c3e1e4c4ed89a923ae0cec0da81dd14261d5c3e583cd1d52222444689190ff62b7468082050ec6445293bc68127e10eae1ea84b50c7218dc50485f7142e1f4c93b8fb90742282c3e982c50a6e263484289db24ae0eac4d4527794161f4c29b898d007642144ed92572476475c509527386c637da92bc359231216c43c951898d8e4622913c53724174bb4503516798e2276a1d5c3ab177d3d8e7e784989b3313a429944b593e228247b184b48a83150422e8d98a23b128c93984a4a18f3b34843880b212301bc2a850878e2606dc58444ff8a7213fa840c0bb265941969939616a0ab52bc2bd4f3380123cca798c0091e611a6634d8698a0a719240394f0382d23c0a178c72705e140ce34394f69fdf0d749ae4fed8a72170a7f0c2e1252d3bbe2eb8eee92d71ddc4b5404f9f5e013a1e8c2cb07a1358e97a8d62890f163c2434fb7822a4a0279fc3eb21213cce975811c96d70d245b54bf388be2fca798c2e1244d2b2e16b8aca9e0700d49a84ef1a00e4dda774c02d25a93a060ee92cc9c870b5c82941df8cf6077a709c6812c5937ee0168e809b730b8c9ff4d8f8cee4db26c6c6332565321e162920a98ff3bbc7984c1586a656b20c4c75703112abe0b4947a95570b6498348178c3e410a244c6850911134e2699320901f134c863474d84fe459a331c80b10122a440ef87e4896b0b148438d2488ff14dc62a864d0caa18140ba441ba01e10ca207c71f1e650f560228a14844347cc0f483ed2655077e3a181df0d71080e3a08a90822f211420785690c0212d206ecec71421016e3a681e327ad01164f8805b07aa106c04385d101ba306c40b8c15157e283c5558f151412284439f8ddd1302244c4bf894312fa336c6bb891b04b216e43378663177610b42948b0b19ce116423f876b0c12080c02240dd93e2088402d841b010e17441ea881701ba2aac5be8a11201628241ac8a07141e19bc39f919f0df6045c40783cd2b29203e19589c2822f1a1c26393310ef2177408b432b8e7e19bc8cf87110e261ee4557897a8443016c20d80870ba20f5440b80dd15562df4508900b157e07dc12c8dad0e7e19bc6ee897d1236239466d8841176a2824503842d16161a440c38711101e426a06ec5d10b2a15fc2bd87950f1e326c23284dd097e0cac1e38f85262a))) (q (q (ReplayFast.packedGroup 6 0xa641d590250ef6099c00882d726a2332c1dc8e93021a112c8fc8e01079a28240d3956d00be32a447088e715a64f045338d4714d940963bd826700220ee416b93b52023072455f4fd390921ef2749c2d715960e74016802923f2199a48fc1151af620f42e540a980ee02a402e43ab85321dec13380110756247c90e90e0926749f401d491f8fa64a921d5c2990ef6099c00882d726a21a1c3448c910fbe003c6038115123e52e48fd893307563a4c6bd8b931ce2140c1fc4e93822a0b5c8bf8305097e017474885ca875714dc9b1918100be12fc65485cb11c217dc59c8bef171a0eaa499d1f903a609ec634491f980e0d7c70d87930b6224cc48f4c9187722afc58c800e923f47ac532483d897e45fa274c4c709e654bc8a6924a8533247c3bd826700224b54808902526a21a1427482990d8220f48af8fd322be1a1416b93630616017c03b83a1076a324469f85f7280a526c9598537195223844738bef1286330474944e9a6ba282214cc6850ef6099c00892d522be0a642748fd386c23f4a274c6850d061dec13382d726c60c2c8c0879500ee0ed42d88d3f08823a3c35884e922dd0a6608a82d7276a0d7c6fb83b51a7e18dc31c87c500760e7c14c82a104514d769a88685204a1dec1338011123e404496a915f039e1dec13382d7022a34fc56585f70c720e84184805d011e030c7bb908f11de23cc5b88add0f42532a9a8c77b04ce0d9c008533180564cc2648ca0f19224d06514921514d54cc60148732a04b1dec1338011123e404416b835507ce484c43393310d061a148af9509022a37ec812839ea6631dec6b48266907b20f451c532da42a281a808d2d520214c8634082d7038e55fa7e9cd2b1c3b0b5c69f81151d222b2c182805c998f45fc017810d15952d76663897a923f4c843bd826700224b543ef932d143228245078537123e1f7c3018f9512fa25ec5f88cdb16e238741af8b5d19825554a0c898496bb2d744f64e1d9fa61e4248fc7df06c238749d19471141e212448f532d90b64e8248fcc930c0625ec8d0891ea64300443bd8d5904cd4c1e1b092ea979f1a0439084bf2a5e50248a684b7179d4bae16b917f23020c340e7807f005d38763608e1ca5ab0b5c69683b90d2e4b5497587a90bb6177455f87f50896460408a8c690f122e1411f92eda9ea1ac2975c3b905ae0d543fa830aa5ab1a0420140118022282a2e4cabf048e506ca72847f8b920e6a194c2c71dd500463bd8267002211fc19484e32022493639c8a1289c71cfc50c43298d2e1cdc34687390e7e0804271868106521bc4379946b048e093c560447f80221dec133847f12de25f4507924d142e324c50c901128b94b3601d86390f994046340925715d618dc3aa9629098a1f2443e90110df1495e0c49107250200ea926ca0f0d2e324c50c43298e3e1a0434b86c10d5210dc1944deba0b2094a423c2dd066111fe50480110ef6099c472888b17e2336c50789c30a6e11fc50c86031f6631342b48a0708a2211c4d481d918ae263491489db05860cf405081dd013e0c7c1ec906e908f281c62b898d0b5a350c20f955688ff418450789c32aae315c7e7898d1bd626a40ec87e5108e22bc23f845b202a1af4300924c88ff3f3c830853721221a3492b841b0a4e251c489847e9bd7418499a8363140e116c80a8deb0d7a18040eb8ae32426276a830c45d20c139e622d8e78a57f1bec05352b38df61bfc52c868103122e0494e52578d1a3bac0ec88a5135648a44d24f8186b2484c6b481d71f01431e31c83eb0f9933de16188408d2f1f4c95c401193862844504801114162864507873f0c06495c4d48cf70c0619bc29b8d3d08ba117c48d88e517e2336c8438697218e42447d9943f03b22034548809d0fd9495e5058a09141e004450c873f0c0619bc29b8d3d08ba117c3bd826724ae33da950c1730c9d495e5f88cdb1f662ed40478ae303ae1f9c4ed511d8d8e00642d6911c995b116c6a8488f92322d1486347e785ba32b2008ca111386495c3bd82670fa652b44268f170df628245058a130e7249c450380111352412448b8b0f222a24e40eb82dd07ce323c8a880cf99963de2008ca130e7249c450385370fa61b1c8c48e1f0f22276c4c6833b0586026403690850fce17dc20f8d870f9a4da457c83cd24720c84286888f093e20d400880cea4af270c92b8a16a53b00ec94dc3eb2501495e92b8a10a1c32bac940803b03130624172811521c14a060898e1124f9495e504870f24ae2fda93ec0350c7204b4afb52578e1e19bc48d88e51722575c34852418b5a3e4e3638f92825b131c09641898eae09340c48687244f131c37c521d8c6e441c26287550b9634ac6f0920b87261bd28ebcd2b1bc1471616e833324820ce2265c0350226172c2708e511a5617d41ce813d1f6e4714265800d04a5471626394ba9db355245204ed3aa2a27b2603d531147512d64f889c31db212d43ec8d2c896b01142fb8ed3096a19dc5c6897d17e2301c1aa8f41238a281c80a9435148547161aa8f410ede28b46a28a1a980f12d40228ed31416285c2fb8b8d12f62dc44be8bf1111619ec33c89db180e027c3f2902e980f1dbc2b886b524f912d676980450bee2e344be8bf119b612d41aa8f41180e281c80a8a0aa0cb51aca044c07945a301c50d44b5808a17dc7698a09096a282a7a8c6c320a1) (ReplayFast.packedGroup 6 0x1f7c2f8801116d6494c3cb82bf0bee28649fe88491d250afe16e857b0afe231c23380bb29f200ec12481ed072e0afc156479786b21e5a5b5c78f1ad21b04341868528564dba276c4e916d60044a7184ed0b2a3a8e7518c909b5f3c5c6d74c91992228ea751cf17109236be4588a108af3404c4ef451b8a36176c29a44ed89d22dac0088daf09da15e42fb8635017a16042288ea2a04b336c5dc4ea394323e544be8cdb10923c5c35b45798afe1fbc7ba80bd0b9600dc93544ed9b5e2dac27485f100220b746b4902522de4df41f18ea30af22864504801126fa18c42fb801b1ad246048f592330f1252b46cc849d09da4692751cea3033e0ce2919c4a1082a48d28f5c3e3108e075c8ebccf91425460642488619e2e21823d5c6fb0f5649e28b7cd6905ba15ec20c800f033e068c8b7846729f233bc1cb82bf84ee0afa8b7c57f05ba1b343c787950f5a0cb41cb5025802235a45b584e906b21e54363914d26fa15ec2288419001e47cc1e69025147640dc51a514d85ba0f8c9225037a8ea325a6d7ca0909d22dac008903719c22844812914d143217dc6708daea29b15ec232800f229a44741dc8e62a29b0d8488eca1913b6270c4d494fb1425409678b9024a0273c5c80989e8a06f13a45b58f1700220d8c7af86c7204b32444248860a027279c4f28ac513b921864308a109f73279c37e89e899233c5c5338a5f14562b145364b6b99222dac34286830022165400785db0bba2afc61792f516ee3ee4634878704de1ac27cbc1cb0d6132465b586850d061ddc96a84e90022003c08a8c910bee18c431a803b1f2e404c08a8ce101720f8c02e83991fab04ec0464f97802213a45b586830d0a003c08a8c910c6218d401d86c30f1e2afc3d6823f18d138664ed82c31385358e43f8cea992315ec2bf816f0a1e172a5b5ca0900221de417282e3058235a496a84e9192238642cc85951ac63e5c2fb92b90f0e1aac0d38b6a9ac716542ed8d631f721e1c7a39439088e172c208946e96d736bc4eb89ef137a28ac4d081dd16d5386600884e919224b546b4877905c60b9470c85f71ad2404a7e9c9a92772284a70cc00f0af615fc3f78411082e02c47a385cb0bb617746b18e1902fe3ee43c48ef099231b0c2ee8abf16ee072c35547ef8af615fc20b85c99eea172a274c01109d20b5c7378be10ef239b4648800f2902045448f8b7b0c6a53e401d90e3049a31a48bf83b5097e378437a44e98b920dbc00887ef0f363f4c27486870d12003ca40811516f653e49d48fd5022a2dec2fb86351cb200ec1d095189fa71fbc3cd87df0022310c3f7879b002213a43bb86870d12003c08a8b7b236e3f4c2cc8fd50c6a15d401d805d049a4dfc0464fd59ca235ea7e9c11516f615ec2fb86350076093463483a11432396668c8b8c89d31fbc2e484e929d1351e14f822e89d31e6c8eb84e89a2317dc6888a189a5309fc1e54d119a221e723f7c0110fde285a670c2dd1fba0d6c7a2863129f11fbe3f7884d0eee396408a87ad16f60e74a3e8d7a8fdf21343f7877898871654566c6c70f1d213642694ac91070b746b483591cda1a240078759022a02e41f28b7b17520cd23f7c2e305ca003c3d487ef1a5119f62cc8fdd016635a431891b70b011726507867d0b921f7c0088be105ca0b8c3408d6911062b3486a83650b2a1e441488a190e7e003c50384f30a524afa566cbe105ca0b8c3408fab0b32007c3c7800f0522131c20e84f320f604e4086813d0b9615e407648838cfa17243ef801117c20b9417186811ad249cc86a8595143217243408bcf0e7e003c50384c70a52029c2fa86fb021a2deca04467d942e17265e786810e3e4bd42e4447f88fe506a283cce10f710eae33e87a0859f220c62a429994ce41cc64940118022282a0e9c1cd2769004650482cf07560a643bd82670022074c6a385071557285c4b5ca131a6225bc48eccdb1271141e3bd82670022074c16b835524264e3c008877b04ce074c1f38867011e0d5490982cf05320b5c4a281ef00be0aa498d85f715990b3e0e980110ef6099c1af8a090a0e2aac167870587ce47ca283c53700220d7c1d582990ef6099c0e98d4705ae141c16793b5061a069c0e48cc7159600ac0899379025e05fc70a8ebb061a017c2a888e111ce2c3c5698b9129950b3e29b83ab05321dec133801103a6351c9fe8f1706de0e84508896b1cca29644f28a5d24ca30fc3828de9059e0b34213891d04b525ae3bd826700220eac14c81d31a8e4ff41d08a1106be25ac363924d142e1e9c4b789711236336c4a18b91222a493c3b3496b98864d02283c77b04ce0b5c1f393270a0e094c13790368a0f1dec133835f2426075c1f388671a8e4ff416b839f26f6546c89586372636141c6b48737223a3aec938896b14513aee52b8a652466288a6a3c2d707721f4c3d88ddb157e3f541398c690895074e1d5829903a6351a749c7b7282225ea0e9c1d30ef6099c00882d7077200242ee8abf0386112a0e9c3ab0532074c6a3d3fd2316285c3ce89691672351a184c3090739351e5e88a1883a70eac14c877b04ce004416b83b926a2332c3458419204a3a4c089810d089647e40e98e01005a09f41e687b11412351c1fc8a0f007214cc75d894500be32a44708b39161e3f4c53689ef283226f27e9c6031fa53aee1b091710f161e242518eba9a8f)) (q (ReplayFast.packedGroup 6 0x441c1c88b7a99bf1a5c31983e9031251b4585915f1651324600880910c66011464893990d2e1b0c1e982bf003a337c670803903ea4cac3c5948b0a26145c2b94ce18c6600ec1f48dfd0f9a41f414f91a699bf4e6401b927d27a932469cc86970c660f9c6b4946d27c1306e94689d697f334543ce4b499a3e325a594d3990ef20b5c0e886ab05222b02585c4ef0e65254e5328a290cde467a42dd3a513b520f666f8e8c8fdf53cc1ce47e78afe15ec056846522be4884007464b8d0a57a48af4635907a1bd2184c2d70ef233841aa8f31241a066400786832ada47e409783088c63003c05e8e048ae751bc2e544e992a628421bfc2e31db90cbe197835905ba1f9c2c28b49066607a42e583e517520454a17432f86b245349be432b8af615fc3f7846722390afe2bd857f0a461722048ca1901220cbc1bf8a0f0656006c00882bf008a18d431885f71d1a51544c0891313e23a2c50888d5124e285c2288ce7140e16542c084e5017a248461980090ef22514665878925490dfe50c80910656006c1978011057e0114318945506fe1654360878f0fbe306c4f88e8b14261394228903689cb128c25084e50a650dfe19782bf008a17dc746897d0122281c4bf894328aa336c39f84e906fe0a4442d8bf90df6192c59444e9857e024402285f7065e3a34274873f12fa281c008897f1286515466d86310ae61e2c6968bf90df62ca4737868120ca2c2a5fcc7650a52283a1bfc37f0f1d13a61958011057e0cbc04880450bee3a344be94552c86281c66d84e90522216c3ef87930ae62c2c594d5792346518a585c68111fe534242dc2911b5615da274c79106ff1f7c60d857686572864008859901220cbc15f80450bee0caca2a83610f2a3a344be8cdb123615dc737837e891f4ac4519848f25550dfe5088bbb0cde216a195c2bf008a17dc1978e8d12fa336c19580910022423c7d587df09d2402cab289a728322762195ca1901220cbc15f80450bee004419586cd06fe2a361b08f5e86ff3a344be8a0712362824a30842d20162ca2195c0110b320cac60283610fbe1e54148837e86570cbc15f8091008a17dca328e8c81230cbc15f80450bee004419585950d8e2864746897d1116336c0488a11151a0cec3ca4091857e0cbc008832b0b2a2e5c2ba8a190d8e01142fb8aff21aa0cec04887de951b2eec2288581011e1e5e4ed86d713e10246746897d0d1a07dc3cb8849141221fc6d6898d13e2276c50989c31dfe33ac74585071efe482404881e10fca0e8c42981ba8f2f103c0d38dad1ac625f22bac6c707a70d8c7af432b865e0afc02285f700220f4c2ba801d151a1e5c1e98011057e01142fb832f0aea00745469253180e462c3ef8b8d12fa246c4728a0714220cac737835f0f261e442b9842d0cde2c2c67881a711fe003c16d830f00be155a546cc151432285c5c694d712f515d63ef859924e630148c585750f2f29ccb128a6687a70cbc15f80450bee0f4c3cb8a0f151a3a8a3cbc79717f2283a60ac6c306be1e625fcc1f714323a1c4c0891312fe250c424898d2542284c50385291e5a3e0c67c8263050e1faa546c2bf0f2e01140fb832f0bee2a3450c8a0905d21cfc508866f13e2276c5038e891d162fd48cf897d25561c4c48d81e121362c2a546c57514310cae50889f10656281a3cbc6c316f90f4e15f8045065e17dc008859906c63d7c72a8797192221248c083d292ef295c5108fdf14b10f4e5198a3513ea1bf41e9479783ee1e5c1748e6f12ee28ec52f8a2b14ce19bc673890f123635dc6788d5108a2160447f92e492ef283c4f88a0913b6281c39f8a111d123a2c216852923be25dc337897d03c21c4c5fa891b21361a5242dc4510b0202b40078cf111fd1e5e50c8a0f0aeb27c45048a0714220cae4e18e8b06550cbe15f8011065e1f7c3cb85750b2a2e947c593968aeb1e5c19782bf008a004442d85990aea2a34929945505aa0d54b254a8d8f2e0afc94b945490b71e5c19787df057e2e94a2a4797865e1f7c00882bf008a18d431883590be21e5c01d925303d62fe42ba8792865f0afc008832f182a1654546945505aa0d54906885b0ef23cc4ab6819926492a362ca80b306b63d7c6e38a8c982b0cbc00882bf008a18d43188c150aea51547e98b12982b0cbc15f945506aa216c366879490b70d5442d8794951b3054059835b1e624f62197c011065e1654276432f86b20cbc00882bf008a18d43188a8d0b3215d400e8e930d863a8a7e9cba910cd3a4e01d81eb24620cda546c359065e395475144ed86b237ca197c2bf002213b419794b928a90cbe00882bf008a18d43188359065e15d45468bf9866a0cdc3bb82df05c20fdc15182ab244e003a197c35900220afc27680450bee1e545088a190e7e19bc3db897d1236336c67886b708a223fc2c08e53065e4152276c04509d318c4340871f17f10afe00884e909da0afc2ca8a0f2762285a688c13d011917c61ac8df6857f13b43ef84e900220afc2f893fd180e494c7498a171a2215ec2bf846708ca3f4c88ecf75202749ac2e54fd3942247ec88e4e9389d213b42f8925316d71f7c56645f1857e13a427687df0f1e1b0436194710be217dc7ca897d12fe336c4a194731fa64e1a2f8c0110f1e0a44360857b0afe148c69585cb021a04547ba802f22be3014277877905c62b0215fc4e909da) (ReplayFast.packedGroup 6 0x3ec5108ef31bcd36aea028d8194261bfc6bbca0f265a282a6b1c6c1164534be22d8f351d3d3466396809299bf331c22d876f10e5331e22d81dd068602648628c7c99231f643c74c539b7e25125e7c4c724b92c662e5813328052c16aaf817e95af139c2994ab9957e394254cc3f9123d254e01a800f05ca247a499cd190f6d247e6f5839e910729244eb89ef1c8e2682353c1150d4d21460158e4e902f090c1ce46a7abde34ba333c7ef1f6d18d60c1816a88ff273c16189e687f7176c97a8abf0bba2a7c123847e840b337c97986a8808b08140088623008a0fec1f587d70f922be42e886350b4e1e3c3c986c115d614bc3aa866b0e5a174c049817d01ce127231ac011040a188c02285d10c6a1f5c1fd88170c461f2439b8aeb0eaa4ff4594466186c22c1231ac011040a188c02283fb0fae1f2457585130923172c08a83910921189628993990b9604548af8ab88c43142433544b586b2453215dc50f0935081600882050c3e01142e88a830c3e1efc2c8939905761f9c23288c72b720caa15dc61f0ba21efc22885230ba637945f58a1712662862102c0110ef60aec102444d92a6267a15dc011089a0aec64886610c4212d400885d10c4a4cc431a917f0e66220c1398c688c6b173c00846258d820b5c663868522be423c7a081151c3a0ed40e787ef25d918860088ad7153218842e7917f0e6a00a458c86668c430b5c42886890d0e003c08a891f0c42189401d90e3054618d43f746618d4e0aec3308c5307722a0a330cc91057612d45e78660998f1aac35481c7039e1104663466185ae00448478f410cc2002408a90591c392f3e5e7944699231a9c15d8011096a169c6b2835511f232441e694b927fa285c50c8bfb277d324600884b50b4e0d5447c8c9118a51a9e15d80111f3612d215dc2bb0d4d2a663408a989a53077428342bb8022174415d83cd142e34a450c9593277d34b694a87ee9a531a0400882bb1533392c428d4e51bc91ebe4458e4713850aee15d86a7802211362e88a82865f40944b742bb802212d42d386c105762a6400d878f065e00e43329190865f2a6415d80110ba212d436087af065e07cc428803b0c4251b4353432f8ba20cbc226942128d91ebe00885d10f5d2a6615d8011096a1b042d384ed153200d40618d2905ca045402e8fd50fdd34a68af8035007234a400781e7038236e2694c4370d2e379268ac97d17e22c0e5048a0b13b643c44c64a99896a00442d384ed0576174436087af10a200ec310946d22be2a6458181c126622f143568e170882547c0174b0396062a625e2d3311a512a66a418a9890a3174436085a70c4a044ca3680c102d619a43c747af8f5e345401d47af8c4a15ca15dc0110ba212d436087af178a21441728115057521468af8d2d05c609241cb839f10a2043469486aa90d30b944344d2da9063d1a5e2cfab245207cc36087d9178a00ec310946d0d4e345626285d317d63792353d15f1a5a358c66f843708821a9c68a800e99bf1ab47a388df19bd358e35486ab086e237cad84d2d9a5a1ab43549331089d34b621b844122f2003c42886ab1a2b547c399485191be21425e2c625022651b48af8de5178a1a5a3d7d2290d8200442d380190f5e0d8c3ec8cf1006a464c32f946d018a4f62678d32b03ea070470b913d046133861618da299bf0b8c1cb4c918b9e45fa629c2d717260e5c086811523f2112a603d12b073d199e13e8666965328245058a0724e2284233ec0991319192e29b894910f633aa25ac0110ef6192c102c2050969192e008867d0c4a18842fb85c70ba23794629803b180e4eb45948c911cb2192c1d082d70fdd324616e94f920b1314e0088de50cfa174c2e285f7282a2fae340824720f61bda5a4c5ab212a1b343c74b2994923ea45158a67189a4664629464b8c96301c5c68ed912fa14dc48d902d05863c9c4204ad78fb2213255dc69715761aa2562c2c32411254e46a89989107073c333467d802217444418c070cfa4eb2441c0111106174450c8a1712664e7c505493394262d2469848b190923d3c3dc48838022174434085d31bca41eca0d94e52732131cadf46978d5a09f4354467d980e282c5038d811421192e76989ee8ae704b4089946d1c22003a096c035006e04b2265c3631ca90cbe08982dd07ca0aee82c8de4802300440488633008a0aec2ca94530afe11442338465245e1f4c184803b07d206246fe946d0e6e003c171939911364ff41d08a11177224945b887a7142d0aee00880910c66011434b82bb0c96487478b8ebb27fa28241978c41140d0cbe52e8a29158a29aa15dc011012218cc022869706120aec325803b07d206246fe93fd1e2e3aec39b82a5229617d4270857308a21adc4928cdb1282283c60b8e9712a628e2184c03715ae0fac9409368857700440488633008a1a5c32582dd263635a439b866d05760c2419784cb243a22c475d44cb8c660f9c3e6931b20fa46dc909878b28a50cbe01b84ca857700440488633008a19f400e931b0e6e1a5c1f387cd0c960d64197888323e6453405d803b27fa50c46958787057608c40d38ebb16122fac7c046978c661f4c6c3884d0f9a431c1f3923915f2144c2b9464b8022024431980450d2e4e646958c9119be192c5bd89328c9700440488633008a1a5c6958cdf1616094c594915f0c9639446344b7b97c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e36340929e8a3f13742c5879506762844337870f187e107c2af84a500be45c457742e781f61f4c50b8371010e0b9c2d0879506762a843c68a11116627c4337870f1386147c5578c86954316841b8808701f61f5c2218709253e17542af803728761a048af93e51aae1f423d7d2db005a4da483c925d2a224d123c6c5a106e2021c07d87d700361e349fb85d50a6650ec88342e786e2021c07d87d7003a27c450789db140e0b2c29487af14222a8460a82e7138653143e892690e6e379c37f8a130d02441c3ab8b110ef2042401d4aa1940e276c505898d13520bfc3b78fb08f5f03ec50389f113b60b2c50587d7141e263400e83710cde1c3c17f8d2f1542181430087370e8636843e8902f079a34643d7896e85cf50ec17392db0396308c34087230d55308e0b0949320261a0c34b42e7a8760fc45d4829d184608aa084c6810212044483d93c705cd351e005800d05ce39b2681c7d1010e351c88385130b96340c92e4d47807641f46a34d19810e0d7c53f803526564b6c84581f494ff50ec1f88ba924610dc607d87d30fae17dc319863706e216944918a1713e2283c4ed89c31a323e4c4d4833d12ca29fc5084d1993e22aee50385291a190ab612082b9055929fe360870892bb01e42af492381060d84ad385a506c229fc049879486e303ec3e086330bee1f4c3eb83711cfa27c44c68a0f1416285c4ed8a11059619bc3878d2f140e168449189a9116653144e1851f24d22574557c96f00be246c8f1855e924707741a1879d0acb25bc5b88bf10aca3a7a1b8c6370c6617dc07d87d30fae0dc455786c31b561c262d08443253e17548da853309350dc607d87d70fa617dc3198637124636b431c93fd0f1a07dc1b885a10d8e1e5419d89f1131a284c5078a171422270c01d94c50e7225741418de71bd21c2403485270fd5248e4918aaf1166007460a4aaf803636ac2d086c1232217542994923a7fa1e3456b88b38b422e5a3c6c9f1131a284c50589a913b60b2c04c83431272077486240fb81f622cc491878d24760d643c88ac9010d248e55780fa8f1b22cc56680fb0bae1e3449187cd0f92021c39b87570f1e0fc42ce81610b96285c37485d90ab22aec5eec9f1141e281c50894c50a521c3c6f3492391662f644598acd0c4617dc491898d141e282c5038d2f13b52bbe4f88c8713851e3645980fb06be32ac3c980870c6e18e43c6953b0f952b1e883803a916703ec459923b158e1f3488392d2958f48ec1f78ac7297e1f22563c3ef158d22ce07d88b3155f213492b8907155e1f22483c75515d522ce459859d0c464b9a459c0fb2a7e22cc57780870bae270c50b8dad01f6152c2dc83cd0f8e241c2d08d630f26498c19d8365018e2844387934f190e35c4091804102923cba577c78f0f2216941b2490795de1694483878e95df0d943c889078d9a0a4470948b3924603eca9f8907116645c477b801a924732843198aee920f03eca1d88b30b421e3c04386390f8e0fc415192db0baa17144a785330dea1ddc8da849d0e9a09f45ee48b3a87603ec737846f11661a0448394d0916703ec366878f0f1a1f24206875707e2497ca6481610ab640ca3c6c6390f8e0fc415192db0b8a253c2ad86f50eee066613e88b281f703ec01b80390c6e1f343e485d715f2143428993bb0b964b6c2e6892309220e441c4839327fa1de40cc87530f1a2f662d290948f1b3a643c685a115ad1d4e1af87528333175c39682bd050206640ea868b23f6006c5ec85a11cd12f669fe8ad79aee284a491c0fb0c6e175c3e485130b9a172c07b803700721f3457c93bb079a3dac04393a10f1e16844f88a1717b2248a07dc0fb0eba4b4c3e448cfa68e4b3207dc5cd01f50bfe4c68a0b140e26a466389da81f703ec3e487cb29160fa41f685d705fe16943c98c050f1a0cec6d689c300be285caa683aa85ff0fb4467877915ae16843c787930f1a1b1c17f836495af17dc2eb8daa919f17dc1f483ed119e175c8af872d1b7216843c787930f1a1b1c1b28305060e4fbc96d48cf8bae2b5c3bc8d4f00aa1e342d088ce95af332c6b18daa81f71cdc15582a50f9a18cc07d85d70b4a1e3403c879301c6017c19d8f01180a1e3c84a8ad70ef234647d593fd0e5a285c04985d50b8e14cc24e84511d1e0034173839b074228446dfc32f0f4d346623786cd05221714791800f05c6065c4e186af13e2285c37d8c8695af46d48af872d0d9a024c96d849d005a14ca3c6c78f0bae157c6df8d1881f70a9401a907d05561cdc07d85d715ae1de43c685a11ac61e3c3c9872d01264d1417f855e8f1b2b5c3bc80350e6e0aac83e829f054a03ec2eb87cd0c6639ac6e382dd27b6219c19b800f078a0d643c6872d03aa0a0496d478d887a3d1c3c693449b8f175c3e686331b712b5e01a8737055641f415280fb0bae1f34319877722a22b5c56680350e6e0aac83e829f054a03ec2eb87cd0c661ddc8a88ad724b6457c00e93fd06e20d7c11381c925b50dc62fb863325320dc4a024ad7a36a006c8af872d1b721684272809315ae12726dcc5f71b5503ee3e686330bee21a42eb80fb1a9e3de46dc88cf159b168456648cf919e50126dcc5d706ca1e4c2d08daa81f7332c6b187770bae1f3431985f71b564b448ed808f13e236e45358a2901f6291a6dcd4c51b7136fe3c782910abd36e65058a130dfe) (q (ReplayFast.packedGroup 6 0x25645b88857162214a48178bb714821c3c3b28ed10e5d2ede22d8ce71aba18044f38da10e86078c35e4b119aba295a42bc77d12be2b744a1895912320ba44fd89f7162249644fe89d908b618046448ed116122edc40c825f10ae4a1a633c6810d2d2f7605a87af07be021c2eb877d12be2f7439b8d9687bf2d345c8830925b60ed401682d728660fac1ef451f8eaa131443e851e984728fc6a48a5697bb2b7452e8a29148e116c5f18d490a5219b48e18a6488db1ebc18484c51632175423685351c912d365a6877d12b22dc4a6a87dc969b0c242eb8b4d0eaa43825a6c0b50f5e2d325c8c0b50f5e0c243ab8b4d8bae365a2a0c6790a812c464ad89fa92cb0ce40eb8bb691271bec372c77d12b2246437247af816a285431185f709f3281c4ad8a0e88a70d4c199404b8efa255c5f7895f15ba231422d8dd708a6313423c9031009602843b784f92bd51e9e0c48ac88d1f072411543098b9a0c2224ac0b514290c2634784950612175c05a87098fc636c22e4c5290e72256c7968f8315ee2ad432a880b050e11640a38a908613175c3478495016a1f8c6cb83090f9a0f9c91c8af929da144c2c2858d0b911a3e2eb868e838b1a140e286aa8dcb43d45084495816a18cc31185d729e21252347cd81142d150e0eb8ab4892b29a453786ff144e2914534921514b50e063478764817340d44ac895f1232250c05c42bba8ba285a156ca6314de26e450089eb0702274a124c6fd242d088650b934f13e106a604985d70e59040e16b9383076a09bc1ce40fb9916281a05ccc170eca270c50890491f5a26ca05ac0fb0fa606a405a86331fba162c58080b90176040c9a588c7261e4a24840803b162a3c2c6fe91db054a3c5c9fe87af268a40fc50b841f074228443d3896f12364f12081c0b50c664c4c2c581a9232e0f9c6b484192b1102d60d480fb0fa61f5c05a930f055a092419594b902060cec110841f142e0aec4f88a1112ca26a21e2d06309c908860d48103262a03ec3c4835b0fae02d4156930f049252e478581d50b424d1411084a100163a3a081c0fb0fa61f5c0d480b5055a4c3c12494b91e1616843ca81030c721f143e082e7078a125421a800f1ef219b450b841f2b3d12562af934505c2014419943c586e210d424a800f00f203d21b8c55f129e01e4ab442ad8b4223e43608443262a48ac3844249835203ec3e982ad06b6529c12442ad81f61f4c39681a9016a4c3c2d087950126040c31b86390f8a171401d82ad04920dc450b42498352033c05a85a104924d121b8d3fd0b421e54987872d01260e144b78cdb12363ae414192db0abe3c5c18a892300f228440ea83c5001e42cc50583fd06621ddc160841d2a6e11442a186b70d76454c8f48d0118cd0ab616e925a8207021c98d8d692426067c87e40b581f61f4c50b80b5162203ec08187c11cf9040e07d86810ef206a43e9832b112610f448a40b583522c4478580fb0fa60cac05a833b06b21e2c1aa81d5078a0ab431b86390f82171496d85d5129e1ddc343919d001e157c01d805f00a2040c37d8aee855b03ec3e981a906aa3c2c1ac81d50f160ab419587d704422b9c4aa873717b90aee8c78c3f139d088696d80fb0fa606a419583c50abe4d1474c8f790b961ba437286ef0fa20a041f682bc816b2c4415681a91e1603ec3e9832b06e21e5405a85f70c6e1f1415d846f297215641e281d511fe003c170912f0662023c96d90b30df61e744b78bf114164e7c2b740b581f606a43e98b1106560ab41b887951e161f5c2ac822125b600b401485351f3a11b4724800f05c23de48978c9b016a1ba4b0c422181f606a43e9832b055a0dc43ca8559035203ec3e9832b055a0dc400e82210fae4b6c01680290a6a3e742368e492512340c48a8b4d001d0dc636682bb010d0ab607d87d303520cac2d2835b0f2a1b3404386370c721f143e0803b03d60ab496d432b87ce495a15dc6370c721f1401d81eb066e0cc41708e6a849306a416a83550ef2332c124819f001e0aec0f595b5159256946b942bb83de0aa487f912f1cd61f42124c35505aa2c4c7eb8330835303ec3e98a17035203ec3e982bb0c66162c989830908a22e441b8832b26961f9c2328fe700764ff40078a1107d209241718dfd072e1cdc1d08dbe86e306a415d863301f61f4c1848b912626162c3eb82bf0a463f9c1b8915f1e7e37f439b8bab941e281c95b8a12972306241efc37f0a3e00ea1b8d3fd141e281c50985290e72029a15dc1a901f61f5c1ef83710b421b04221929f0e1218dc8af81150b96137415d4b1181f61f5c6c04aaf8b4a132a1efc1a901f61f4c1b883df15430dfc92b851f15d50f7e508866f13b616841b78a1329c62a844e183df13523e4c9a2841f187d2a864599441127122fe48d8b9086e306a407d87d30fae36041bf92570f8a1f0c1b88aea8a3f18dc3aa8371898a56a42e58687283d0b9e09c817e835303ec3e98371010e0b9c2d289230f2a0d8c4e18a1703522c048cb80d721d6110c28f41a985ce0dc404385a50f2a0d8c07d87d70fa6248c4e18a17067636b428f8aa113e2283c50589db1352281ca62845b0a52360434087791756107c23c88c1117e2dc45d08b0f1d0240bc17982f518fa00fc0d490088a3f56044ed8a11070226a2173c371010e03ec3e987d705ce162c580919719360cac3c6851f142d) (ReplayFast.packedGroup 6 0x286a10cca311442405451f41ed92ee28c20d2c1650fa1044650b952927f5035617a89a2816b2e442e540a984a640fa03ec3eb0fa101e600c822a80bb0fb40f682df0671012e2e68495009602d403c8443087e069406a821905b601f42eb8aa1010e0ab41978371006e044496d80a900ba156405b83c50612006a1b8c03b0eaa0f3c96d432f892a035468142ad855a1cd210cc079034a12540258435298d03560d284950c6e18e406a82db00fa00ec3ab8218855b09fc13e8d0884334b6c2e281991d4d06961568219092a012c05a85d7034a4d2c2c4857f016e0cba0d2c5d7055a086424a80b509ae06946cb8f790eaa1ba442b803a834b135c05a8079055a107c02584430bae125455081a5010e147c39b87550076050496d82590ab20f141b880191381147e2eb80b5055a365a26bc0b50bae0ab45778494855b01e420f804b0886125431b8639007606242eb80b5055a06921a3c70f13750ab63728a1104971c3c50b4219892a035410c851f11e9086605a804b00f2110c06a8435083e12542eb82192536003c04386891e164b6c0d282ad049616242bd8d970ef211442428737033a135c6b98eb0855b12540258079086a08640078f0b0bae4a6c06a80b50b46492415641a594c629bc38781a484974b6c12c81410886107c3be895912be255c48c8b711742250c4438bef04961cdc1a344d7837a0da411642ad810e110c20f85a3078a006415683719d62256448c8b711ae219bc34a926112ce4e4a125cf7b0df643d46b842198bae02d40258079088610d420f849521c2003c344803b04961d5c10c86f2865f2bbc01d42198df61b940d2c9d31402298c537951d21e9035605a804b092a01e431c86372a7610d4221841f142a003c449950680f3125402580b506e24b6c2ea85d700f2086406a800b05b601f42af8589034a021c633819906120cbc3aa83ce865f14cc23884f68613072468483a1293a3d320d2c1890a3e3eda06ac079092a012c06a8af1298d03560258079043212541b885d70baa4b6c05a80d5010e23d46338533061200ec0a0832f0e6e135c24d855b0349135e22891b51a6e135c5318edb14dd135e3be895912be255c5b88add110e2fbc26b41a598ce23fc24f84f7001e072434482d9048a0c3c10981a489af135c35b879d0ee219bc92c87a714ad135e5dc8a64865f4b6c2ec94a1001e11c434482d90386091424d8abd18b90c2601a8bcf08e2346427b40d58bae2a8424a407986e234bc24a85d725b6012c03c8d53010e319c06a934b0b124ad42bf40d59aae02d424a8371009601e406a85d71a5e354c01e92db04b21cdc3aa832f0076050408885cb0dd23de44e089d314de29144ce8e4d13d6117422f896f067e026454a830881ab168c4ae4079892a0dc496d80d5010e319c2ea849506e201e49a2804b0b12035447a8533016a34bc2eb92db04b200ec0a08d570e6e0cbc22888ff09ee003c0fb8f0b1382274c5008a6314de267472689eb074e19bc387896f12e20cfc61f80a71bd23b4443f8c5f09ae1faa4e0c77d12b2257c4ab8b711742250c4438bef068f36b46bb94a50f42259c4e089f7131627644fe8347075e44fa6bbcdad14ba29945018a47133e27544f683471ede0d34764432f9ae61df45318a6f065e39326b9c95912be2dc456e86b70cde35c64fe896714c9355e05a85d706e2365a184c88b23d9035624a83711a5e0c2203cc3711a5e12542eb85d525b6012c05a85a30abe355c043878d11ea14cc06a924900f123d601b84c524b90356043805f0a66464424d80d50032038c2288471236a0034263840d03de23d419b8737055a36b43be895912be2e8456e86b71772463c4fe8a65074e549a6abc4951aa7147c94e4d2f892a340e2eb80b515df1d5c6cb494f86d208a203cc0870096168c2af849b094a01e406a8bcf0afe11c23d3c99913ce29041a3902e86e318dc31c87a70baa14cc1b8803b0096086424a85c515de4b6c31b86330eae54b44a7874d04fa1a1c8da8d091a5d2bbe96d85d90d02384c83d8f730eae4f7a1b8c371016a175c2e285c725b61e9c319849515921d5ca96894f0df61ddc3438689001e340c748805d00be285ca0b8aee86e3125402585a315921d5c4a7868906e134be31c8637092a012c05a84f70076346600782410d120b647334d038fc648ea680c6c52611332e1f6934897bb383c94589868f4f1e9c24a4bb79d0a29aa5c8c50f082e404a5a6d36902c21f4258cc1c722d12bf61f494ea901f2fdc5ce8a790efd125624a85d72b090aee5b882ba8dbb454c36e47dd87da0ce23d7d03b15fa203a397c4d70c9913de365916c88db274471489d487bf1ce455a876704be4a1a025c0b5142a173402543cf9ef600e42628b19001e1bd4618807d2276543a184c51f0bae4a72025c7af06120f7c043804b23ca1f7496d855918ce583a025cb4d06121ebc1ef80870bae2e442368bdd00762edc0a087b30096281a1a3c099068e3b5482f404b8b721cbc340804b083e57cc356404b8efa257c46290170efa257c4628957110e250c4ac8b711996012c294902f08f2116c22c8da10e860f3c3b2914f0df64142025c77d12b22dc44af88c5147e530402584f70c3624048174ccb93f6354c4fb4bb78f5e0c2405a8d9705aa3c2c73694c91623003c37488578222172a397c77d12c2244c4af8add1286))) (q (q (ReplayFast.packedGroup 6 0x26e02580450136285208bc00b06e1026e02e81170eae026c6cb411780ba062408b809b0e12282a04dc6a700ba00e40c4816f0eae52542a18dfd079a0a9c14e832f05461f2404d85670c661ea4a3b84bf0c6e0174043877d12ae221c4ed82cb1afe26a43728a790642023c596848b0afd1b968369489157d18de02591b723ca16dc0568b2c813701743ab8dfd05460f3431b9495006a00e43449507257a1bec08f87791cde0b045078a790efe25644ab888712be250c48c828313b628444e183211afe43d48438499085e1fac04d91f68d4f06244f8448b8b2e122c117822b20220da21e7c3c709ba0f3c942849a8c671d5c3e887c90f524fc22b3c035179e003a28fca071aa228420b7ca130efa06242a1895f15ba2564498805d0072021c01a851f15ee11446128b2d094e36740b7915f18263a1228fc95f15ba2564498805d006a1ce457b8451184a129c8ea4309940e08167ef8a10831306241f4805d265d06261f4805d03120b743e687ad06110626197805d0a3e0fa40c48035007229e4507878112b2257c4b08b4512862b7448985431bfa1a9c39b82a5053e159c8af9399001e0dc455f825907761cac14081cb0da2081420f8c0b0aae1dbc2e4d59100de172467489da8b9326dc2e489aa8acf0fa46fe8737007201740c486a7006a3c5c35b8451257621822a1c11714150dc623292ba822f285402e811715de0dc224acbd718310dc6025805d022e0dc450482831b2e1cdc50b85610efa25644af8b4516e2250c8d08a592ae627fc81480c9201e409c2b34371822e06241f4832f06e21a3429b82830efa25645a28b710a861254535879d0f42032438a87172162159e3028601156d125629b877d12ae2fbc4af8add0cee2c8439c914915ee418424a454392622dc452e92b314b239942a191bd12960e8411982c1072d125629b877d12ae2fbc4ac895f15ba250c27a84950ad5150e52e92b30f3d0dc6141837114d6357453043718efa25644af8add16e21ce455a8d31030e29920d6c6052185045e025856105060cbc29b837104ce045c346863713e2283c509877d0cee1ce48a4895912be255c455894315ba2fbc10882cb20c22c844ed84f50a85045e0258561065e14dc1b8826700ba1df44ab8bef12b22d14443895f15ba23144b08087050600d42dc86e50da61d5ca4a89f1141e28444ed866f195a3b341658b21140e1f441e68d7f135206b4302881f11a6045c190833b0c664c3208bc6050cde14dc2b3809f0d76045c54a46e59426158402582670efa257c56e82830dc90dc61978537050606241f48a0f142a284c39a877d0cee1ce48a4868d12be255c4a18add17de2c8457b906106e21e9e27a8f768e6b284c374c77d12be2b74372c739156a28440c3c77d12be250c4ac8b451232479c37e8c79030e1d9c0fc825f056e1fac43c8f8710aa06e231bc6810e3e548c55f4633803229fa08bc427022d147e16b83b9061113d6302881f116e106c8e843cf89ba4d6a184cafd157d06b629b877d12b625644af895712c2302c5a28add17de244c7ff872f19523ddc5b38cc11ff6193c050845f024e34e40d681df1dd5017602e8ac8835b027c22f845d01422a543be895f15ba25645a285370cde3b340d6874322290176025804500b903264ac895712c22e745a28bef122637546548b671eee193432784f50191017618481890c66012c13386370bee0cbc02e866d0eee1a043438689236a1df4007895912be255c01e8919168a1fec56e8bef079e0fb45078a0b14222d9c7bb901508be11740478a070666332c19d89a90d961b9428f89c28dcb14dc7668f870dd206aa28fc3530b66006c91943cf809617dc18481890c66099c3be89611226255c5f7895f15ba25645a28283141e282c4ed8a110a6e2d9c7bb845f0a3d01761978309031218cc0258267050617dc3be895717de0f3c18a8d37141e282c4e1853716ce3ddc22f8451011e017437286e918923652374c77d12ae2fbc7bb8961122658aa372c5370efa255c5f7803d1ff6003c60e841f11fd18e638f93c9081d0f3e02585f70612062431982670efa255c5f7828313e20f3c50589db0a6e3ddc165809f014230ac83743cf809617dc31983090312099c1e7877c892b023c5b885371a6219dc55a849503ae360a24ac49513d9147e76681ad19a632a2064c143019234e226bc677042308444f843cf92ae2fbc5b38a0a8613012c0228308878b412450843098c66012c26b826707d20f1431c830905ae1de428f915e861317dc0258633148a28dc534826707d20f3c5b88a6318960c2453744d78c66282c50983c50bee0cbc2a1867709ad150e29b877d12ae2fbc2b5808f12be2b7416a83ed0a860ce226bc32f0bee135c4ed451f822a21a45c292e889af1df44ab8bef16ce14dc2b5895f15ba1256590961f156906b622e80a1013e198c8378713035a3292184c3e906110f161e28a14879f1ce429b86771a7a117422f88ef124a3ddc55a808f03ae2b8c6c189ea878b18cc50583c50096282429b85f70efa25644af895715ba2fbc5b38f77011e0f3c4e8915320c24f5c33b845f03ae2b8c45589bf05821f721e7ca130a6e19dc7e889f0878b284c3198a0b0bee0cbc3be895717de257c56e83e916ce3ddc1b8c08f156a117c22e81d715c6360c4ed432f80962822184cabf0b8e2bb2156ca2d1cae) (ReplayFast.packedGroup 6 0x26c05c815507e237f205cc0cd006e01f402e80b92bce036602585b7057d02e6066807d0172165cb1b40b980ba01f402585790efa257c4ab88c5110e042405c83cd02222cb42bd808f01c20364631856707720b5c186411188a2061a05cc0cd00fa01743be895f15ba1b2478b809b1bfa1cdc28b86b9165a15ec67481d7157e037c07080d91bf64cac05c89b70dfa26d2084ca350e720622066c09b00ba00ec08480cd07de4cba066c0cd025a1a0402e809b00fa00ec084929b265e10340b28b2d08d64d9428f8110825b033402e809b00fa00ec084929b265e10340b28b2d08a211ac28f93fb12be2b74096832f8e6e5842096c109013600ec066929b13e201f402e809b00760334084932f02ca4a6c2068b2d08d6147c02593fb02c225645b885cb097e17d409e811f065e34ac096818516e2285c508879d27da19bc455871b0e3231ea096c16102ca40cc20692a70de6532437d95da8213033402e809b00fa00ec0968087021210340b28b2d0afe2afc235848118ce01f402e809b007604240b280cd025a1034596846b0a3e0fbc9fd895f15ba2afc12c8451028215843d985b9065e0f1ca64866d0d6e01f402e809b007604240b280cd025a1034596846b0a3e0fbc9fd8141261a2afc19781610b721ecc2b0845104b20f1ca64903300be311c336895f15ba1aec3a092df13b50f1e98693fb12c2244c4ac8ba10962283c3a0874313e2207c484861d0c9a3a843a789c28213017404d807d019a04b4043803b00961f343d483c70d02103c2018b7d0d521de428f8437032e245400781090bba02dc31a43c780fa37f439b809b00760f1c05d8b2d08a21df44af8add092a119448a8be70671125604d807d1bfa1cdc01d83c701762cb4228804b092a1df21e3c0cd00ba012c03e8dfd0f9a1ea439b809b025a00ec0a0860526c236345af857b098e13741e3808f0162003c2d985b7261a4fec6d684f712b2257c4ab8abf0f5a2e844a1888704b2528c50789f1055e1dac4ed832303c62634afe89c28c0b01f46fe873708a212c22d9d4c91cde2c4228fc0b1215d12c69f58b34892b257c56e8495118a061a24acbb91465061e28f8a0e819b017404d807d007603340b28161016a2cb2066c75d1bf901f6025807d04ce033402e81870c02033425886810096061c03e805d141628240438495142d12c602e809b0962061c9a3932e8963012c03e84b08ae71d0c35344b19416282429b89db14220f3e4f882cb1d8d061e0668187079e1a0438f8b80879f033403e818700962824505877d12c2244c4ab8bef12be2b744ac8b451232017404d83cf09e214dc5078a11138619bc76690871f0e23d401e8cb91892388c21386050cc50f3e3aa84c50fa250ec3e4840d122a00dc3d485cb0dea1eb49f2913b0621061e50580cd00ba01f40c3804b0d02021c504871f0d52107c8e84187830e026c9a380cd00ba061c3be832f12be2b7403e83cf0e6e021c2b984710962284448a87370096352488a81d7067202bc2d98c9b09ba0f1c24d8a068ae71df44af8add0a6e584c2b943cf80ba026c3124187819a017403e804b010e061c340871f08061aa453c841f0f0225645a28cb91411061e1e7807d065e1cdc0c389da8ae7355447f41878efa25645a2853712ae2fbc4af8add1286258c50781ad13e20b2c5088187114a418488a81e315c619bc7668a912c0a013a1e7c07d019a026c02e8573081a0cbc0438471079e1a045bc43cf93b6012c02e877d12be231403e80870136420c2e583cd141e28444f88cad0596281c6bf83cf135115ce02e87d080fb01f4066805d0ae618063aa8d968ae72bac03e805d019a15cc04d8ac687f71d541fd87c880fb01f406643fb898a0fea258c09b00750fee55f87a9048e1bd203ec09b00ba01f43aa812d95d600ec09681131c22213400787ad1af60fea03ec05d013601f43e887c9007613142e587a92415033650a80cd0ef9106e03b8222819b525c50b8a151416017430080cd0096026c2dc86e509e2283c19785370efa25644af8957123224c44a18add142627c433b8739229241844a482d305a21fb400388cd116e12c420d949e8dcb1d74312d3470fa11806505804b013603341f3805d26361d743be8959168a282450986250efa257c3748601142118ce3bc8e830b95180637e8ed089eb09bc12940cd819a28521efc1cd06ba0c2a066c0cd1425061e22f8600819b012c0668a0b14121df44ac818713b61df44af89430e7214dc33b895717de2b745909061156a45244ac81ad03c62b8c5488f7710aa13d437e91e7111e0f7a0c3c6770c65033650586e507720b5c02581870d1a29ec3c2895912be255c4b0894315ba2fbc41a8a090a6e1cd429b83b905ae279473294632a8619dc8308b2121ee073454a90ef0616017c1ae80cd132d061e0258a090efa257c56e89db14221ce455a81e3030d1b9653c878112be255c4a18add17de1b94346832f0a6e1c2439ac9db22921ce433b9061156a2c840f18ae30f4d18963e88cb9083e1892384c9e5139a19dc1618ca28dcb012c53c878112be2b74504873513b6284439c86a783c64452229c2d5015e114a31bc2d126cd0ad638182b50ecd18063008b668c6728fc4fd960113c9159e4e29381085a273a2a1c3091425122e02f90ee86e310a455b4189946e28d474e8249146505be5188a9b14ad)) (q (ReplayFast.packedGroup 6 0x224c4248f9512fe250c5038a0f14225764645489394be299c4498a2a90f3175c0148a9f1d36191428882f110f1224e337852914da080437e87651282251c48d8cdb122639fc6dd86b6911f00b43e987d908a2148c61387a70bae1ea444788cf1e2e224c52f8a67145629b429482010d6e1bf468e48cfaa0a506c20c800e91273c5c4248d3b1e421eda40bc2e3102d223e3d4852308a21f4c50c887913e2233c50948799a8e3aba3a9c8690f121b1c36187d90fa6162c43c88350bae373c3d687a90ea60724a8b95590eee224c58085810bee39dc22885230de23c5c50c8849111d224e43c8dcf0b161b1c41a88690f121eb4a8b87770392556400e908b0ea625e436187d3186600d40b381f52626089c22895c91e2e224a467cf15206d224e50c8849111e04b469d8ddc911f34ec746487daa2e00ba43cc6c310f24c4c2f48c2690f31b0c36385d7083e21a43ec87d30bee39dc2f487a908922a2443c8a5f14ce28ac5368ce70dfa243c48d90f490f3284c8228a1090c3162c43048698b162b34650879317b21b0c1af835910af20d442b886196ae2c0242bc84d10ab00dc0b38bc72625213605e800b0bd2112241ac55f268a014400587dd960255bc2c047a78b4a25723a7c71123b11cd63938dcc8e1316746484459839e00ba22ac45508b22a4a0fccb090ece47a412f81f926651ba65c68a5e8dcb1f149a146dd891a007a353c627263919fe3ec86478f620eec6e646418cfe22aa31bc74d261518ce16a835b010616949038795041e087c198863301e918d63d690768c6758345824625aba6154a311c1670c0118760178b771bc5186e3bb841c8c0b119423186018c82012c32345f589de17ba0c7c04b031d17462a885c98a7214dc51e45678bf2159a2d9ced9149115e600580c480c30d3416480608acf25644ab8961168a2fbc4898cb92246193420f8b2e8aaf143428c866a8a3702141b085a5167d130629c8a5489631f6424ac7b10923179483644818d021c7c24085170ebe148ca9744818d02148c378444b8a9601121e3c62920850cae29f90d6864f1f043e1816a8453012c37c81a118624a9c01c803525f9061e2bd85810c7618f402c800f00761d5c72d41558eaa11aa0a2c68120f61abc0e781c71bb20942096c5d70bc227e42fe89fa81ff00643628798817305140a1832080bb012c50c404f94765334533404b8096011450a815500ba188c05c923d02aa02e4025812d030e08a407f804e857f073c3554229a476233a0c3c05d0c4638dc0c3803b02ca05845cf8b2d0b96163c29140ff825a438205cc15501fe1314114805d064e13c402586490f6616e405c8a0b13e228243be895912ae2dc45f7902f12020f1c503852f1c92114466282bf16cd0c9e02e86231add08a6262875500ba188c43e8de50b965284a0f40ff82aa08a4193805d0c4610343ea832b0096285c50589f1141200ec9a9877d0e6e25644af895716e22b74817906101fe1dc431b40ff809628243be895717de25645b8805d0a6e1b4c32487b30b7222ac3378a11286a53144e18e3501fd0c9e02e8623081a0c9c05d803a81ff2dc4813853701fe40ba206c757292908a60aa89db0096017431187d521c2021c02783271936131c0478a1713e20b2c206803b0eae37f41e68ba9053a35fc4d48aa7067629e49868229015a4b62206c0b1016e4fec986800f12b22dc46928d211386190c508432797320172027ca17009e276a07fc90110d620e444a88ab0cf219ec3f2823b1f863fac07f9614809f282c4f88a090a6e0b2c3be895912ae258c5b888ab110e2fbc813902f205619e433d87e5013e331402788dd064d05560aa8a14864f1ad49b9832688072e844ac8c5082ab284c61e815487f70f9c3e6434f93520d3c4c643c7a02a4eac15fc1510c35062639c9056830f52f471b4155942e04b62e8805c81b325bc66d8af6819b252c16589f0817301743ea8a1680bb012c022805c8137533c225405d80ba285203ec1132025017603e805d019a02e404d81551b2d033e56e8d26813702e4066805d0c02017406780b9019a4cbc02e84912732130404d40cf81720334025921d01724fe204dc09b00ba012c0078d2b04a634fc55c8c688173033403e805d0172033c06c81550f9204b426286811f7504b602e807d019a02e406780d9162a00dc04d8111184a36d4853411188a204263be895f15ba2bdc50940d9a6360b742898632819f02e4066807d00ba03645bd80ce81b30554a1d8dfc819f02e4066807d00ba00dc04d92b92732033c596857b011e036408b8597257654247ba8c330b961de448f8abf0bb61eb4253866d079a040c63493fb046625644ab8931110e284c4ed8c630db9036603e805d019a02e4067857b165a023c04d93990096036406f80e1015a457c007877906ce130455f8a97058229e428d849104b2107c14887810e6e33c44ac895f12ae2d1456e888728c631cc2ab8c0b0ede29e43c089611226257c56e89430b91033e28b850f092237f205cc0cd00fa017402580b9098a0fec6c6845108ce1df44af88c5030e282205cc0cd00ba00dc05c81091e32033c92e410980ba02e478b80cd00fa012c27885610b720f9c98d87cd0e6e145c596857b157e1eb405985b7207e35a43be84730466090c4ac868b12620ff45098b3508c222e44568c608173033403e805d006e) (ReplayFast.packedGroup 6 0x1f2c28c87cc8d9f080450c8503968e559a044c03907f101de2818a9b0112002436787d905ae242c03b8be1154101de54d890b154e172436787d900ee1f4c75583b905ae074c00d80890216014c18683550f121e2c2f784e709d612945f08a191f2a25f44c08bf119b6244c10c93a72b412a9e03b83b905ae074c00d890b1536022400486cf0fb21de45f08aa10216015c029830d21de1e243c5869f0bde139c252936e95430ee45658029005a17ba54bc3550619242e04483b91a12073c6e745038a061b3a04dd2151455022636787d900ee0b5c1dc87a915364b840448dcf04de0c2c4d187890d62140a044c09b032a09bc007808912161a0c3bc4089801e0224017830d226a13ac3c493ce8d9f2a5c3678a9b8bae011254bc3b90f6213bc53c82d70012242c71e802f1c86014c774490b805204f489a46cf87721ec42778a7905ae4b841398dcf005e026c09e8195226901de16b83b906c24594185830d008a01fc03b890b04de00bc36784ef0f611b3e16b83b906c20c3403f9165008a01dc485830b032a09bc3e986cf152e00d41298a9f001e1a1c0178037097a33ca54bc2d702321fbc1fc8b9292170b5c1dc890a8d9f1f4c50c82d707720d84186807f061645940228077154209bc0178195001e1f643e986cf1d562a5c54d91f9096a094c3438a9f097a1bc439b8aa717260f343de4aa7a26e114c08c4aa185ae0ee4700839d07ca046254dc2d707720d84186807700fe4594022830b25d6074c0e381cf16ee003c34184e1225e02bc08c8b9321be0f3485586f0952f0d841dc9165008a1f6416b830b0d9e17243e98eab12fa26045f889130a06423c0e981c7043244bc047856b26091b3e5468599138202cc10f86dd0b01140e3e987d905ae0ee45078a190a060d848b2830d008a282402f8a0d0bfa14e439f8ce28a071b3c2818a0c92174be470046cf87721f6450787d31432175c54b450387721f6450787d31432263454b82d70bfa140c4858ce7140e2a6c4bd88990b7e1b3c07b8a0b073a1fbc5c9805523f20fd4185835507f11b3e4be8bf10b421b3c276832b13b52a6e3e9955a8d9f17f416b897d12f62fc444c832b223616fc4ed808f01ee2c4c433839d033643fa281c7d314321f6450785fd07722a5c508876f0a7e151c2a28a0b00aa26a45c6897d1302336c4898ef914160b5c239873f17762ed40ec8ce908a2075c3f489db2626476c45c850307c61b3c2304a999d4a139254bca1105ae01145048a0d0bfa14e453f8a07152e193428e8a9911c22ce443a90cc9533153c2a8841f00be0c348b887890f16129254bc53912170b5c486890b11322ce48664a7f99ce2f346d94a7985ae0ee43d88b2516ee1cac09994cf038e2b2a44fc6a32205085e54685991382484405982170dba15f239ac2f705e604ac134889e892b07745c487510a021af218fc7730ede33a43da8d7e863b1f5424a414f8e3e1a047da401792ae221c0ee834512be2b7435c877106460c7c0a786790d7a07645f787fb063a026404f906f0fca005c41346bb8e6a191a158c5390561183e305853f189a116c63b860f0d75298e6c886bc94bf446c3068f3c94ab0b0c8334a4983ba0cf4161809919be333c8f64a378052091c95e48ed89d6157a35dc09f15c61af435d874311d9280616a92ce93fb376c2fa49f980d6154227fc4ff0f6d274e2c583610a36020c078909901e927061b082d51a163d140ad8b04934713ac18894cf0aba17ba4bbc66b12cf04e40be495d86b239524a3c4ad0e961b6214ac74d027e1a1c14a49278e9a04fc34386af052b13ac2098295005d242621e874d0d5d000e00180411fda0dd427e84b29203180c2fc89ef0096278a47fc55f088a17ca47acd4f0c860d9c007843d0289237639f95bb0c061dbc6a248cf8c1a14fc6a2489389d617ca447c0290be501464a2805118a521e67d4804b0b9121361e6839710d1172642685c9145921a678a89f090af28a42168a64909b17246f648379e2a3aa23cbc62b0b2215fa069c83701a51d4e4308bc7006e248221fcc8713e104b682c9243073102de3ce87a109aa049497140ad8b0215ec0b3884c80ab162c056879506b20cec1e988690fa601540968443087a21847ba808f1b9e1eb43d481cb038a1aac207800f0eee02dc7cf87ef153104b605688691b9e1ea47cb40558b1602b43ca835916860f4c43487d3025a157c2eb93450bd2373c74c80090016014402a950b16021de422880650bee1a2c1788796825b02b41e9858b16861e541ac8869025a1d4c58b84670fa62c043ec85d70c8a058c1fa843f086a215c97a95b290af2c042fb8753162e11443cbca191d1a25f466d8797177627f23cbcf15124e2842096c5d7015a0f4c2c58b430f2a0d6419d88690bd61d4c21f8857262601949a58f75086a1f4c017812d016e016401d88790f5a1fbc1f9412d9eea023c3e9800f0f5a1ea4a828817143221243cb888b12fa04b47ca4879a696023c3e98009016e016401d87a920b21de450c868b1d4e1cdc3cb888b12fa2e34096cddd0259215e04787d30fb217dc0b380bd0c8a00e43d683f91ace2864746897d11161e5a3a9c58b10ad02b643487d90fa6162c36186c70f121d4c7f780ad01663d7461088610a2a25e42eb907f0c8a342c1fa8217066d02b66e787d30fb2162c44785810af602b405885f710f2)))) (q (q (ReplayFast.packedGroup 6 0xb144214d7b86660cc46bd8e6a99f31ec46e48d2a998f287c29c8a1a949b293429c8a32935b26c429c89ac98e333e45214af39e36282a056c57b0b0202b40b389210abd278e3b9876f0a7e287c4d88995198e278a4fac9e10a7e278a49dccdb15e61602325c9c31352282c4f882c50c9523463e581690f9121c662e8a088983130451d48339066293206acdad10e22b3c06a4871937e279c49d89a489fb27d451689df1bde31c2269c4fd047221c446880330c26134a6c1c1390b05360615081ee9af700240f746398d023c3431c89a28f330b643cc45f58bea1ec262fc3c118bd35de04796489ae73cec3a684b09ae348fc91d8da89adf272476286030096275a678ccf1188933462fc8cd09acf1e543c885910fbd197e2cc8cfd1a1602cc4e0865f0afd227e44f907a967f01fc59f4d5d953215ea696ca7900ee34b46c34d57801a1a14a134d538bfa33d26a2d16b0b7934fe3ec84b1159234ee1e08b769a5f1f4c67e4cab8d8632aa696c7cd055634b41aa890b0eb934b6155879126d246141f84d2b9e521ec2693c68503a11a8e3d88b770d46533a248c4910faa2b22692c07f06a60c3253cca790e3e2c94586813f02892b2656487b09a3b1cac15f4ce38c5a338a68cc7d30f9a1f2c9b48d098a321802681d52b06aa4e842588d65241a1a8c366445988b20c2a3ccc2d705b650e412844938d861e6472a86ad09260072622c6810e3e2c9409f802f04f6249c6224cf38d021bdca03816f11bd33c627084eb029d1876360861c99c718bc01d4cdf9a5a1fbc0d0917699ab16843c648138d021aa4355940711be204a5e1c1311c210b96340837f17c23d1c1728dbc842f0b541ad8f4524222f0c10b4cd38fb254aa667c5a70fbd33363a094590ec9022601b808899830b5c1ce4cad874e367a64dc2cb1999321e37985130ded31e62b4856d0bf23972182d17f060a23b2639c3e321d12e0e2d28361010603c2466c03729311c4e79a9124830316b400c86c727b238540058181006e11c4272418d8cde109c2178cdb0a722ed439f8bbb10821edc0c6897b113224c41ba85bd009a13ec3f6886f119a12cc37e8b8315ea30dc12d41f9a10e1c4c0fc4c5389223cea612ca23133229844f3845b1cae02648804525896216ac85a87cd2c461d543a685e50a492e3e51488d5144505be02285ed00ee05bc4e146e99bea00720b7ca0f008a283402285ed02de282437487d314323d2429c8c29145f2e3c47046e994121ba402285ed02de1f4c1b185750b3239545178f49143128be0228a19141a15845c6853912f622642de8981122625f466d8ce7144619bc5dd8d5b108213ec20382c912511ba602285ed02de1f4c03b86e91432270c5048a0d141644cc4be88e527151d8e1ce839702c20fe2374c0450bda05bc3e98eab248223c436aca0b0ec6283a0f6ca0b1386276c842898c82df1b540b7835913b505be0b780450bda28bc84b8a091886309403b8df7142207b450f89c5131e14e463d41ed94fe28320b7c0450bda28bc5048c430daa309403b8a4b139a279429c83590be205bc47088e716722b4c0f68c5307ce1ba2517c6d51412309451789e5147e46242f88a21174e295a517c6d5145e46244ed4a2f808a1b545048c25140e334451e89e119ce243c2f888e51b66290236aca09184a01142f680770daa425c2e48e1f212e28bc1b18a071bee5584216936b168a24346734a2f939a28fc51082c308b62e9c9238a5718e6296236aca09184a01142f68077145e310c63c8a4b139a288429c82c3012e05bc52b88e10d86252455f86d498f30c5463c89c318ba31ee62a8b45121a3be263cc997130e26544c7853919ce243c48988e5187a36cc4cc8c738d8631fa517ca09184a01142f68077145e2632634c919168a3d8a517ca2f1415317e6ed87b0945f42144e148f1943628bc5188a2d0b9223c465b4c53a3e61d6400786871ad1309650485f7008a17b403b8c250f920fec3e682ab079a0fac01d875518be172462989cd13ca296451f82c30cee1dd4410889115ba391c72b89971c3e2882629c5c91d8a314c6348c73132a17e44c94c738b92387c9398ef50a9e10b450f85f9143931a62e488e10ffa2c3c61e8e1f2889314e0638c5298bf425c6298c5d8a722832629cc2b0ffa270c6258c3d931230f44cd4c4b93b6284c5f3c67717cd30f616190d89857270c614cc551319309650c8c13808a3c820b7c5510a9e01b40b79273132d2f9e16182ce97af17f468b45d197e223942e485d12a892f3e8e0879c979b0b541aa912f006a05940f791da973314e485b854f1ed201ac03190f29723093ca864905920a1e725c0c6791ea92dfe2218d00893710d424d4b7b8d561aa40e78b7e8cb330a432c849c96f3299c52b85fd1499253eb068ba88e6305a46d345259bb61494398407980f2253a5afd2a90fa12d5e4fb82cb13c12d1e1a98f44963f444c58f911a800306bc000913105e604ac77d4b2f94322cb60258a0c81ff0d7407f4b2180323d6c0598cd502ba0602588c5cd00890a5e3db82970f752c263628bc0960b14a40534aef807618b491e4acb8c8e2b262f38b76958f18348ba4ac58d8223ec2218d6322e2199633284a4957f1a0438f86a909d641aa55ec59119212ae656289da8c970ba45088a09036a192a553d3eb10812a8637986f50bca1a1c264490ba876) (q (ReplayFast.packedGroup 6 0x285c37d842081234b6c04845cb8e464b6c0228a14822b1edc79b87b8821b04343338044821b04542fb86fb0b9604343ce89691672012c5c68a70821b172c08a810d0bee012c37d8a1917f61eea086d07b1ab2172c08686fb079a2d6c1d0839905ba203a5adc5cb0df64292333c72325b5172e38f8a16898b45e45f04115a0f6043408a813f1721045683d810d16b645e4391871f022a003c3a6813d0ccd045626285cb0266045401784b7001d1a9e2c786a6970717f47ca427984f200ba563c777066a067c89740c992ae032459c829693a71e0c282c34512be255c00b8add110e2fbc7408c7d01421dbc3b894130a0a27067198818929b02cc1ad801f1e6227049ec47a788b614fc83441598cee2b1a062c08306c2169400f851b1a362e0c0ac87a713a603144a682db088a41d4604830e93a7274c67e47a797060d842d28d1b02b21e9c77e80c498bb020ca4844bba03225548a386f083d317cc27084ef0de212ec0f44c4b858619bc19e8d048dbb484c1f387d70f9a1f2c317862d20f9048e2df85bd02461004556417f81660d6c16e8a8502fe1b747af4c43a5de3d2a61ec3c11cc105fe19980f301e25834040817e986f0b0c7be49d386c216644e986691a351ebe02a87ae985722bc45b886b1b421f94013825b0bfe151c5544c17808a2a6c02587930b9a1f7a5dbc09b0d992996041908c94571684a00465194b22894add8a428137011453286c700962a6c2e6918b27fa194404d85b30f3a25bc4b8896919b6250c59c8bb714da329c5154bb7a7fa212460b8b23993e30ac64b409ba7fa026a532c0450b9a2a6c02580450f5e1f7c5918a648137026c46e8b8e8ca3012c54d918b27fa3c5c3284a6580962a6c838409b813629b23d7c7df194119465328a9b009629cc2a585b90ca22edc9d746518ca229ac5c6904512fa25ec4bf8cdb1262250c66687ae976f2a6c0258a730ca229ac2a585b90bee417498984511776366c4928cdb126225043d7cbb70eca14a43d74c2b8bee11449894c298b1650025fecdab13b524064f2890113c12f9e9208b4895f70e743f782528e57373c395916280af0b741f383fb0f9614649b4875d25a20a9481f839f077a015c08c4ae58fb22b2a517c9c30586259a4b6c2a703e5259e4d48ce5142524ee31487c886e30acc1b88f708eb31b0c3ac48e9894e501a409c17d0ffb259c2ab463d82fa18c60ad8582889b11344d04349931a270c1a489a882fb160c6c1817c8983267c62a8a38890330a450443f3941226344e1896d14190bf64f289b3270a296210dc7552a75084e4fe8cf8838334b451a4145963a286205ec19d0d021c7c0e080bd008a051467887d30f0e1f640f4871f0d02148c0a78ae50de107a62bd858102ce39dc32285110de105160e0868114f21f4c3c3848117c234dc2bd858105b6457205ec71f0b163bbc5f087d3017a20d44bc8077028902f6340843d10c2016400782df034202f437b86f3006a571a0e0c71f033a2af420781c103d2162c3ca8be105fa45e42eb881283d31a0438f86a9081e2df4a3580771f450706340871f0d52103c21e841316fa01dc679419d80aa1b0c55e83d3033a1a0c105801d03d2070438f840f0d52104c679420b801a002c6fa859508ca0d642bd858102ce18c20f4c055141201540228c5d0d860f4c0ce8683003a070461586c3157a283c02a8045141a2d1448687fd033a1a0c36183d3003a07044e181e9131e30f467385f10bfa36420f4c19d0d061b0c1e9801d0382270c51785f1189507063618c1506be28020cec19d11d21b0c02a8681081e082ca738df51d9e2df20cec1e911d21b0c26087b30c7a310c6fa820b033a0fcc15391ad05c61a140cd8bfd0ec506764748df50416310c0f486c304261a140cd819d038231b4355421391d237d410986c3157a07a41e985951aba119c02a804503ea003c10d803505424dd4322901e8c7b07a447486c300aa1d648d6863c8eb31a149af463d8f6618f472a86c303d223a402a8045157a07d40078039006a0a84235864528de4dd461b463d83d223a402a80450d862af419d820b15f61a140fa91ad001e00e401a82a108d619142c2946f011e4dd47cf44c183d21ba44748055008a1b0c1e98d9f09821f4c3c8820b15f61a140fa91ad223d13064f78a3b134213045368be713ad07a62f887d314320d6447481e9001e1d641e682e117c2257402a88490f7218f44bd48e98d8623a41e983591bea0074117932b053a3ae47f0800e91d323a44ed41c180aa1b0c34281c1081e24ec57d48e98d860f4c3748dab1b4e36a46d68055008a086c6b681a715f619b44c689c3141a23a479c4daba4d2270a6b6cdad131a270c1588a0c986f1ecc61b421b80aa01143618abd1bea165449d86810e3e103c354821b280e11040328d5c9277310c3e988691b3e37d419d85951ada284c9df808f127625f2374c6c307a630541af86e89b5301545044da780aa1b0c55e816e945f36442fe8a2e9b3f310c6c8c7d3143134b64cd8a4f1e72274261bc9db0c7a28644f8897b10922a7231ec5910b3226342ca8a0714122d1444c8931008a283429c8f39138615446d9807700d628444f88d9f0fa634b453c85f70c7a18ec50985bd0b7e30dc01d8739020246f414187031b21367e5078d9d9aa62862696c7d3195634b26cbc0451419364625692f09b1b) (ReplayFast.packedGroup 6 0x3a426c4670b2e15f2418c7d50ffa42d23cfc5390852302a36ad0fb1915172e01c80350c021032260c019150d0c9e048871f0df60c9c0a48a1714321cfc5068a0b0c1a345a0a4c6fb0e3e024406f80810aaa1b4c19381490d864e343eb8c6d0b5617c4114cbfd07e50526504814904521e744b788e509824cd436a44c18b9215445708d6f18aa264c6b78c550bf22652114ca5314ba17e45234149a81e17244b788e5029227541149335098105264b78bf111ca17242e585510292273410c806d266a265a0a4c5c9062a25cc489864d0a4225bc472854f12e6244c397864f0aa225a443a8bf1141a282c48285bf22223fec7ff8d8909660524051883111a5172e4b78bf10daa4cd458143278e3e0c9c50b43d38b962682193c0810d860f4c37d809101be155450489c3141a14e4193455581021b0c06f809120f61c8434085550f3e0f4c2c5883512ba10f4430884d0bc61eba426c7792126061a3cfc081155e41ec2f18081109a1a046b4855501be024438f86fb141e282c506853f0bf21e7c487890d17e22dc4ae7926c909b02042aa8091141e282c506853f0bf2099c5f8890f0f3f32dc50346e9931a0cac50545558d863352040c71f142e037c04089c285673d4c2aa40818102159404886fb0d0228343ce897112d2250c59c875b056635a44d342b38e7e0c543b382b30d672e8c3ad8c0121f21eda2e5c98f132e172c673466180be42da040c081143115960408a190e3e020437d809101be15940538a17141a1cfc5eb8a0f0bc641ea210ca190e7e270c4d489db05860cf469440a788421ba450b8a190e7e26a44ed8a070f3a0774053896f08ea2ba22b2c0810e3e037c048907b0df619842b2841f0d661ba650b89c314321cfc50489a913b621c43ce83d90586077419e8d1724ca029c4b7867b0cf23cdc472888b0fd2155401f91ec8d671c7c04086fb0841159638f80df010241ec37d85650d021b047a386ad032e065435983cd17862132359c6fb0e3e1082330cd630bc61f7a2b2ca19142e55343cf95d112d1131e28f803a892714e450443278f3a2ef424042e19b6e15ea114ca5314ba291c6688a2881d3017c04780f081031c7c04880e90bda41ec340808104521de42c582df064d08a6249808101ea03a406f87230d0235a43bc8f0b05c2003c21e8f470f0e08a43aa86e108de3c8a114c2290f96130c9444493810241ec34087791e160c9e4bc82e11b7905ee6268a1e8103020407ac6c119a90206048907b0e421a0404087790b1625e4430843d00b2003c0c381a100ca055437c408194161c7c83d809101be03a40bd83270b4a020400f86fb098e124c07a808f0f120b942b2896f2b9e285a2b2cbf1141e444450644c7827241ea193c32714150e9e8ca80c0864f281c4e1898d135229244ed417b81d2037c048907b0e3e1bec6b18a71003e05ec3e687cb0bee1cdc3aa86e30dc23424237862302c6057479183270926131c1d39179073d131e51f8b0514390e9e1d389e3098d0e9e4e2898f13e627744d583a7067a07742b2879e898f116c8188a63127a322c965449381021694076432794a627b44dd8a471452116c0ee853f14c5099eaa3856b189a02644c7417b9ac605ec83d8a7101d2037c048871f0df6285c133954d14161e7c4f18c0884cf1a0457587550f921444a4286f882f741ec2d284c70f1d03a683d87d7172204dc2f180e8826f48ec1f78aee81d331b45c887d7012241ec3908681121603a40bd85ab1f56007c6c1862919c618bc3e3813d05461be40768579099103a606f8b91079a1f5c86a859101d1037e83d868104ce2f8416a80df144e19845c883c7079a178c3d9887901d24e34360832481d31ecc43c85a70649037e5f082d705aa099c391907b0d0204dc1af8c15039a124c72a933519561b0c37480e901be03941898aaf0d5a04c4a35822905b71d5c3aa8327007504de5f082d905b6003c16a809120f61c7c37d8137010a10f42af85a50b42162c50b8a0b13c630c209bc0910d66423c00f81370dab282c5048a0d141e17e436a413786c241ec03f85991ebe03d409b889e8d671c7c0488be105b20b6c00782d705aa0b0413387210df6006c53a8af111861acc21b8f8491871b04359ca0d142e26345048a0f1352281c29c879d0a522c14009926512de1acc4614c79931a26a41a189da94eb282450589a913b627c450b8a75131931b63eb8b9107d60fa45774c318f3a30264b78bf1141e281c505845b18f12e463eb87cd0f961d5c6714325941626344d489db064a281a5adc54f14112bc6299850b28764ca2547cd4f26b1099e6ac826694e3162c65084c78d4225e2133c71f0df6099c16a84c6944f0d7c0e684930b563952407c9b30bfa26c22e5c9970bfa2652133c71f01221bec34085cb1fb2172c3c88d670fbe3d041338a73148e294c4678a2884cf34dc1334667a236282a133c86904ce28622e5c355098f21a4210ca19142e099e39f8c0081231c8c0258e4b012210843408d3704ce172c02584211c96043439186fb0d02353c321800f1fb617dc54784c70efa29c452d8cf5144d131e21b8af084cf063c2e584211c96043483d86fb04ce131c8be833b1a25131e34084211a9e392c086804b0e46003c2638fdb1cda39cc7388c3084cf56d413345cb80961c7c0868a7314de4374539909d175d108638f810d0b96))) (q (q (ReplayFast.packedGroup 6 0xd1e61b89da82b731f44d440e799d227d206ac24b090e0aac1e68347078e032c3eb87b3271a1e4c63e833b0dba12c40738557026e3cec1f883650742056c33585e70bc2125c43c80ed00be002c8f894ff0ef219b46d688ab1292222443d80d48aaf032c3eb923926d250eca95883081cf121c12582ab0dba12c40658c7d0fae1e4c1e38a110f6631b41f383eb0cfe178491c8f1706ca2be437d88790a5e155c07385e5093a469420f877905823fda36ec0cb18fa1f5c3c984870496284436e836f18da0f9c57583eb1e2e14bc2ab851712ee039ca90849d083e30fc9d946dd8fae032c3c9833b18fa092c24383c71422012c36e81370cad1b764f8923904aa2e94a1d44878fae1f321a3c24b0fae0d1c24387cc84ab282c12a86dc890f0aaca6943478496032c3eb80370a5e155c4bb80db0f25092e3eb80cb0496121c3c9835f068d215e02585c90bc2291c29f8a52890f092c50887d71182032c5d2938d0f260d7c243833b0cad121e3eb88c1090d195e02589f10cae0f345c889a9141a276c5058a130a7e52da32bc9a9141a276c50581dd0a7e19bc64d424b9422092c3eb80cb0cae215c460804b11ee2f9c3e7862915e619bc50389db131a210c4228d4114151f3e3e7943b0c7923de12580cb068f1b349c6424b8fae195c42b87b318fa092c3e48629068e178443c8b4b124a15da1a3c7d704963cec3a68a74849731f406587d70f260cec42b8a1100961f2431489c3049626c44d783470cde14fc47b424b8fae23044f8824b195a285a36ed3fd1e2e1b7232bc8570fae23044f88a110196012c09b875d1e2e4e343c9952b06760d6432b83ed0f9e18a450593fd0dbb270c47b853f0dba26c247bc949122e466a32bcce317ae0fbc01d865712ed215e3eb88c110ae36b2460c7cb0f920fa467148578fae1f24aef8ce28ebb4cfc46895df00751b765298951149d195e29786cc8a4b1f5c1f386dd07f61f2c71b835b0c5e338c31682a5180d12c603b87d701962e9448584b119c61f246e687270eb90ea6337842d16a23632065c5911416215c4f886570f6616442ce88790b4e1f5c065813707da338c1d487c90e6e23042f883590a4a281c47b90b9138d23de78b8da49183195c06583ed19c61f5c1d487c90e6e04dc42b89f10f6616442ce88790b4e340c50393cb04aa368a1d4c0cb0fae04dc42b85910b3a169c2d589f10f6621e40258a09142e413c503898d141a0ea450940cb93b6169c0658a06864b29e467840cb88b616443d9859d10f216ac06588731319032e32b80cb0b2216743d988790b560f342d387d711ee22444c68e47064a32ac4e140cb819628422b6d53913b9032e02585910b56169c2ce87b310f2215c4f8866f1452032c16588ab0fae16442ce85ab0b4e1ecc43c8a2904ce17dc4928d4b140d032e33789df13ba2624216845b0ada28e4460892508f211ec6a480cb0ec22d3a51cc42d168a4daa514c66f0b3a169c47788f31232231456e8a2913be2774216845b1a9211e43b08690945323bc42b89f10f6616442ce88792a71215e6368ad51e2e322c32b83e90fae338c3e4873707ce0f343d985910b3a21e42d385ab009628f4612885700ee19fc37d89c71452286c67089de945349c44c7923713b9215e51c8a2927fa215c9374ad599162b9450b4a3d8b22169c2ce8649143a28f45168a4313c2291c03b867f15ca272437d8c2d05862b52645c65718da0f9c3d985910b3a21e42d385ab194e24944958b71108a322c6988a4299172dc46988c8a994f31b42d3859128890ab61568a34980f0b7460392d0991728944cd8d4113d1195e3eb86570f990ea65a28b7112960b445cc83a9204131f62d386c72719131e6db934b098d31ce1ae8a648937119424d4c558c563e62626c4eb233930c61a990748287162c1ad83551069041618d88aa809317e44ac895712c22dc45f789130f4209a444c853f0ad635d432788ab0b7e050c024880906f20412604c3a121951906166864097af338c3e74b899712057c44f4b89aac6057c08c475197121d448734b738efa2dcc71a4bc38b262a125e0c3410586434a5dec75116552ede0b280be97472b3c3b88ce8929b16644a64b598d822f0209bc13717212d36a158860968f110c6cc853317821ac40168d2696431a0447a4b038d0650b2578c8610abd18de31b8f4a95df39c46e18d7a831b17f429c913312fa23940c6854e95d31f5c5a44ae18b4a1e52550c92300891ad63b886b506452a1e3378c3693c706bc4f18d5a94eb3cec0258dcd04e24cfc5504a718a52322c3b691bf0516368252ed2111afa07ac8234a4983963732513c06b188d287e3c0895916e24f345ac49f386ae165c59040678592019c17b49e38ede1dcc75b49bb8faa04dc91d8ce30f99269e2c4929e8a6314c428486270af507e63e987ca81a7034c2a84025804a07e2325c3490c95015e0258056830f012c0c349958ee2504a279c04b09e5254e48a8e52906f0c5441b494782c62d3249ecbb7031d1d660068758921b19dc4a349058116254a461c2d51a49043e16e8c7282170b545a3400f8216003a045c10f001d01d603a800e80b30164007405380a6003a01ec03d001d002e005808a823b002c08e411980160462060c00b01810026004811c913f002408c40bf801202fa20dc2d5168e02cc90883ef07da4cf432181ef0836) (ReplayFast.packedGroup 6 0x2992244c34b0d36157a201c2dd01663d148978ac7049e53e442693370a221be21e5c7d90d750efe2c887bf0b0218ac9aa42ff941a165417f83699b3a281a17ac05f05e90bfe2c88a0e85eb0e8420e42798e76461a132ce990259095e2c586c11069036606c8d3080f3276c4e182c300f2285434286830cda157c4bc805f28ce54240298bfd04ae099435886c30d824dbc17f42658eee1bec3a684ef16ee00bc50b8273073a10fa12bc079142a1a0c342855f28ce2ff4029897913861a043bb81a70d3a1e541b281cb1b9e285c1e584a915f627c203cc9db0ef609944e182c314ee1a14341866d04ae0bd42af897900be519ca84898d26de12c40eb81dd135201e40d3840305ed01e636280790d6213bc13c42f593b61dec1328a7713861a1434184430d3e1a6c9b7808f25ca26341b4801d18a20bec4ab90ed135109963bb825506960edc2af833b0d3e0efc188425794161a04509866d13b6270c53b82c304ae110c503845b0f06257c56e8c971432012c244425793b6270c1618a770d0a1a0c34087770cda1a342af897900be519c029898d096207840ee878312b2255c5d0888705ee0bd456883a104ca0f340dd839910a6320412b44b193b6270c161898d17fa12c45058099218112c65fe820308a22cca1dbc30f039e3a542af830d087a456a187c30f076e0c4a145c7650eda097c14587ea892f17e43018b2e891342845064471a23244ca227c4430d82168425284a10a122d1a210c7450c222cea20ec2d5152d0efe1df8a1487df0e845ba43e994320f1e4d4873f13b621a477643bf87424fd21dbc7771212456a12acdcf077e09521a5c685160509562f58dcf16ee073c12a83110eee456c1a3c43d0d5d09566e781cf0bd62ddc2ae8254853f1cac16b8dcf0bae1ea40e789a30622095635784891605092e2fc8f09222108fe016872911d507fe3e487cb07d236da076c6832855029e053804f03fe08fc2ef80ec847f1644a598ca084074784907950a83ff16443c98ca1040652c40ff42038b22364a0ffc04f0ea616440ff804f106907fe2c880a7194252a43c940ed8b221efc2c0862b01b724849aa84490abd029e3ec80a6809f16440768c0506c22a340278efd010619a432d85df1de2309c989404f81da2a342c88c050fb20d84065804f0996536400f81ff0406286450b896b0d02036c11f81c7039e1a94972802f097a1074228873f2ace25f466d885b0d7908fe0768591180a1f6402784cb29b2007c0ff80cb040621a450c8a1712d60c9c11f83610d020c2c357915b28d62a24208952f0f7e189c3af423f87420f240e78f7304e251ac37a873723b9080e1b080b310ce4844466894e83ff16442658c050fb2197c6ac8aaa809f03b42c88c050fb2032ca898a7314ce013c92840ed801603b40bec7d9169103b600580a781962a0a005c5910996002c7fa8abd019655f4588817d014e1bec076868119b905f650b82e512d504de8d0892480171644265801f00161e2406d808f016604da0adc273073504de0658a1913861cfc4d489db03ba0cf41618323026e22342fb8add1f7e1efa076d54b142d036e608857e80171644265801f01b62e7c2bf87970b024dbc3138bc708d600ec32e952b019603b409e811900161784957957d047e05f42b28bc502b505f6357844f02b70e6c1e6842081b716443c980db02b617dc2c1866b0a121efa0adc9c301961644265952b011e1e4c19d89db0586286409bcb8d12fa222c9d2832281ab55f4065c7d7019603549c687930d8204dc0ad8b6101b605f20adc15b141603543eb81372a565484065938d0d861b040258a07141a26a44ed89c305861e9a0adca1301aa1f5c09b952b01964e343608c6d17220524340890b27e2056a0bec6290af618842c1413781aa032c9c686c10fae05f46368b91026e0524340943b27e2338c31e417d81aa032c9c686c10fae07fc314820302fa1f3c9b4881282fb18a406a80cb271a1b043eb8c550f7e05f428489768407032c3eb92c883ff4f2c06a80cb271a1b0c36087d70096281c5068a0b288a284c4c689a90e72116c29f892b002634f4422834b0bee21cc28e89db12ee00d49b483ef17ad039e3a1820281ab039c3eb80cb0f260d7c9c680d50d99056e671803b006e18c2073c7d701ce1f343eb80cb01aa092c574863d006e1ff2073c0d50496338c57483c70c5e1f5c0658793271a1b341ac821d0eae3c5c152829f0f8e17dc19d87371422039c9fe872d280a2ca4957828107421e944b7891b10fe336c34893dd083e056c80282f482b70b0c4ee8d4913c1039e1258757054a03541e3804b0f3617842f38dcd10ae039c4f883bb15da0e5c08c917881cf512c78b836f1b5a2084569854281ab039c4e180d50fae032c3c9833b18fa0f1c5088ba50cad03563eb80cb0f26092c06a8ce3054a1f1c316862f078e012c0ad81ff22e20b5c1cb839f076e0464238865883ff039c4e1415b81ce092c06a8ce3054a1f1c4e182d7072e0ed495740e78fae032c3c9833b0496035467187571e2e0f1c39b8a110096056c0da83470ee617240ff892504aa1494073425580960f1c1a385c905d21f5c0658793067631f412580d519c61d5c50889f10bc209521a3c15b04960354671875714220d1c4f882c5090f4134509434782b61f5c12580d519c61d5c78b8a110a4a0d1c37d864727f9)) (q (ReplayFast.packedGroup 6 0x22c6341868521b507161c289691672215c025815a816b4df405a931282b73e5450c40e181c2035c2af411382263ff203ec5d7009601f4541410d90ae1eea03ec07d021a07140ad470dabea2aca0e2c43d0d0601f496d818f0d2d01f603e92da82b74e64262890480fb044c03e843d22f21314a49905880fb4e64089807d20b21ddc16b86970d8607ec357827f02b501f60258a19079a05a41fa807d0d8239d470988b0821b05a496d88c10e1a044c96d81650522524c21e810d22f20714a6148c182d24b6c2ae870d831e01f601b869718ce1a0c03e470b8e1a1c2c40448bf94b629149ca85f900962942444d5a3127d2196452906f17710d163b88957110e0d1400b8995138102de29f8099016e44420c0cc4b111105ee50c8eab171a25f45f885c9141615ac04788411302244c0c09545043205ec65b89c50cde3b7a0c0c18101024faa0c0c3630301203e4e4853f1395097e63f86c3064907060e089f0816f2fc405b420983ba004c1a188e510ca336c1038209114a097c5cc4129868625044b7897d1fe61e8454e880f025201ac06940b791fa25bc4be85bf0b7a39ec05b48938e7e17245058a0d1352281c30681dd08b6298a446ca0b119e281a439c66f1dad216e4d589af119e26c242bca0f092e282a429c335176e0cc2426c45b2b82274a419c7910f2616543664813a2b6204a418cb890b0120b698c802e9027436c186480f8f4240ac85f47fd801a09423fad225216d1ace8ad85a301061aca390c6830e4212f4a0347d78f961f249f88db68f9f073458686b08e5b3fc42bcc1cb1b9d03c60418e450e5a00641ae817922b60b542bc80f08f571a1434183c68f4f0fac1cc8e071cda022a3d2c035006e18943b14797953a24043db478f91a612ca3bdd60714451db63878a568ebf286460d88b3171d1d4e2c4844312f11d1636281cd06161ddc61a473d86961ab2396d20703924aba173c01f096105767ae8d0b02ba0b9a36ec7d301011b3e20787f51a3a1c7c35494070cae373ca3546b3886a157a15bc289056d0afe34082be875301b41d4428b8d521aac22281cb255903e612f828b056e21dc4648da1096603e42ff85c08d3b0d8c04190751246157c09f88928d3707dc80546958cde290233ac53f141519ae19f8d328cbf0b5490890ff1e89197696d925b20b23dd4580463d886a47842af45219cda50b21d2c5210bf6193211dc3a50475188629486208c4f162477e855f12f2006ca16802f08ca18f2310c77d16621db230ec67505a22522124c5210e7a09222f2c55f052a112222bcb25157e3c3449386c5185d10de5a28cfb1c550f1ea33855e8783003434486268703020454142fd8b6620cc30688d514a507066d69596810302041c081c105fa02041e08aff06ca286442480451386285c18a8a13141a1bfc698896f12d2336c59c89a91b1e1aca17ec3c10102070450c82fd008a10dc1e389c913964a444e88bfb225110de5298a4714d644a44be88e51f210f1e5058a0d141226345098c57158644a217ec04501021b04193868105f9020604086c103820f1c55540818d82070404083c7a742333c5e440818d02020436086ab0d52073c0e38457088200bc21b8089078e45fc0078b92878f0f0463c8a19078e27c222bc04508ae5022296cc79078d0f060e086c10bca1a041e08081008a1aac3548441086e4c1c3139407227600e422b43c1838217941c0c6810d82020402282fd8d561aa446f8441086e189a0e0c6c114320f0402285030c3a19a432e81c12452270c17e880f134a26b431089b685fb11cc50482fd1425070636085030cd221242ca8aff0cb2006c50783650cbe239466d81c105ba19dc35b8451153215f497d84a309ca0cb428e852d25ea0e5c46f86ab0df60e043d5465f92fa1edc2fe8a4f12fa382c506465d94321b041e080450cd22124281865d0a061b041e080450cd2286442484730cbe282452c89b305fa2732334c681081e1c7c46f882d0d51197e91485ad008a140c75586c114323e544be898111ca2fc466d891314122f6c65c841f0c9a4b145b343299302244c4be8bf111ca32e48aa8fff1f9e0ca476f465d9d56172400d865d149628c44cb8a3f139a45145618c568cbb1edc56187b712fa26045f88913141619342b4851d08a2127c20f8b5a8cb31b045b4461d878227c480585038d821f6489343c19536286403b86c10cae0f043bb86851a7e1b3c5e48355225e165404785c91d562e344be8bf12aa50f063608d1d0c3a0f0432c8c8d00ee286432b88490a051966360908f038e4d9432c82d517920d545e6912f0b2a4a4a32ccd3f0d8201dc32b908f0036197432c8a188cbb16542328d5c8cb321a47558d15277d195e340840f0e3e501c3548457088210dc01c913b0c4d191e6e783bb05ba091c7368d69073a1a24029855e8c6318c4b03463d89ce1272318c8bf12dd0ede04183b68c5f1e8417a90b681b7162c989858102ce036a316cc4b124918ae13886f48c4f1bcc37b851309911896a7c83968c430b0c58e45e5942e48a42d68f9312d50bf654d8a0d05fa48a450342fd95360bf450c85fd03ee3e5448e897c85fb07dc5258a210a7248a417e45df86be39522c1c7df1ac5038e360844316de038c875456586b62b822abc58b189a157a2a1c06d169d14963e9878e8a3724645a286250d2912c61b085a50a36) (ReplayFast.packedGroup 6 0x19bc62088e111ca375480187190e362ce443a880b0f760a5c2df814b152107665078a190bfa14e4184897d12f626045b8889912261e743d085bd0b7e1354092826903b2204433788a110822fd416183b0861328646b08a0e84f327746d989e684b725ec4c08b711226339c3bd41d999ce288a05bc0b70a961e6c1c040b78a9601145068539016e076412d897d13b628443378cf684b7283c50c854b008a3ef205bc54b008a270c5078a19141a17f492086c7168616544c689db016e282a0ecd3350f361f7c32c8e1b10ae07b20bec66d0d022fe47ca8b5d252105660ec8ff31731048e2fe85390e7e33d43db898f135625f44bd897f11ca336c5b888991286153c2a881d920563fcc0318122826b17f469a8e7a81ab04d40c140d1942e03540be80d100ee0f2c33f8a9b15ca178437d8a0d140e26344e18a131422282433883a881a3285c06a8a9b02fa281c4f880cb0fb228340688d731426096c5088cab04aa21c40ac8c7914b505660658a19174a16440ac8a0a846b24bc4a486d90db60b4425784ab0469096e3ec8d73142649340658a0d02fa26345038a190d1a1bf4338825b10e228241848b4f122e018c035892f04f22bd425784ab046e08d611a8aac84b71f646b98a130ce21a340be898d01962864053859d14162e9429f860d22cd0346506817d131a281c4e1825b142603442a18a110fb22b22068c9f1138605f44c680cb14320e842d58a1109ae2824068870889af28444f889c3058a1f6429c876909ae21ea3b4cab9177e17c44d445ab938605f44c68a070a871bf4338883b075314e42a1425b938626344f887d91e7637242f08c4510e228241d48a1082fb05f43ec85ab01964254a908a19159655ea06aca170fb211cc2d38c910d821b1c06a952119a628440658a191536270c4d487d90f260cec50681b513b61cfc0ee82c3176a29944928a13174232ec79d40d5942e169c64886c71352285c06a8a6304b6284a06ac5a714c6359464886c70796035212dc5a71aca324436080cb153628342398a190c92270c53382c705920b144f8867f0df6284439d9049122e2464497893f04f22bd425684af09561fa43f688d710de14ac12d876894cf032c50c873b0b4e32443608a9b141a11cc5088a658dfa412482689170a7e15142a38b0f125e2ee40ec890d1251298e06587d90b4e1e4c19d8c910d8e0d9403b8d7313e2296e4348a539426276c4d482cb0c6913fe4778bf1168a25f465c8551084e13fa528c08b0731214e2d08df28c5b19bc3168ce88d433d6c54285f708a2357a0c0c2c303022b3a279c41f0d42024c4298a0c83d31de48bc843d0b1607a404884f2949f088c8974a4b89921bd251ecadd1f4121562d691d28327064c0f744bb8b16032c02586fb27fa12ec3aa8757007636dc42a9313106a148c8db888f1cde0d9c12844bba7fa1bec065804b0976162c51e4a398196493439b804b0b16223c6f08a39147b13ac27088350abe1bc47378687285928e6065924d0e6e012c25dc6ad233a12ea518ca310aae1a1c3449466946328c425d8855043528c6065804b0d5a00b42708de10de254bc3aa8db7007602c45804a298d060d9a16cc2d9239527d637f8bf693a704c45c441498d020524355470b9b421c2a04ec77d12c2244c4af91411da21cbc218809d115d27466118a2080cb019423585170de111a62348df0902f17a46e785d725ea3ccc40b42458bd2373c2eb82450781273600c835d167e31ca0afca472c0e29020abc15702be03ca13ac7391d0a46f47b78767185640ea116c22d04ea08ba4e0cc8f0d9a3b923acc3cd13111cce3d88ddb0be90bd617a87a085ff0bfca5a46ad8b16371212bc417138107a63408367098a10f40f4813d21d6095a072c6c30eb20d7c0e685df04620074072920526c60c4c8ad8f510d5a09fc21d80df0e65272e914859912ba007c0ae894c8ccb4c5425042fb81021b042d084430cc90a6e46f927484630734361835f045a08c414d913d191a0bea4e3c19d01c602024e0c4692811097e777825e9363186c8bc4601807200d43004911a1fa1bd20acc45b02b1214e7b888c51222487a16fc2df10a526b62c5892b12ba2694341843d1a6e20d24d2c915285644ba284d42d179a4a4a250c4430942129428491b5253d215642a8860934713ac61380da932f16941b083b6932b319425949898e6e1cfc0fc8a188c5718ac954463595be5062281c8b323f61acc31a40e380aa140c22780e30035254698a844e925724ac21e8142929f032c68c87d311d648e4468492b82862c545a6472d8d8a17ac39649278d8a1d4c396cb770e5910662c484190936089473449218106373c3d688a6923b18ec9a549098d0602ac563488f805a223a482c2d51861229e1ae88a692030d945b748f7a7de53aa475c601007652f43e640e381c6113a444c08306ba073418744e7888613bc2738dcb1fe121760e686c51fe10c6634094070d5d053e22186811612053a0b3c167186502766d0809d0fc90a3e69b8f1106720d440f741fd83fa19dc39f905d0f6e25f44bd8cdb12621adc27d8e8483fb2eb464f91b3051e46ec0a9881910ba1cfc8de879d12de25c466d8b9d128632143bf87670632062c0fe81e4851f19dc39f88eb12fe2074144828f111255aa475c73f12862b743b382871909230639f895f12ae250c59c82890ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x3e2079ca0d0f36283c05b8a0909da214c92089db067626341618e2f0656499450587070d5a133c4064079825201cc50c804b141a070405b8a0905d201e44ae80f312a223ea079c12900e628640258a0d141e070403c80b714120ba450380f3026e272c41a40f381e6283a0e0c0b71412283c2d0858b02f3281c079c8570e26282a03cc79b0252283c0398a190096283405b8a0905d203cc42b8a0b0e26281c22186c100f22d6434b8555161503ce4ed814300e628640948a0f026e03ca0a1c33b067a39544d44137816e28242218a0723460196222843d0886012c2aa86810ef201940c340f3816e28244ed82c300961e6c174855f00f21ab4447805f09de2b041d593992a9901ce3cd80b7141204a450782e90f66544c3ef8583140e14a446e8a0b0b1632843618073135227c409b89db058603cc03c81e912d503ce3cd9513016e282421e8291098a03cc506413796da32842c58f0509e6050a094c79b0196286406c81292a2605e409b8a0682f316744ae80cb11f6358c98a82fa826f032c50c80d90b3a04a43cd951312ba1d6c4f891ff142604dc23994451432564c591412993b604a44d4833d03ba0b0c0658a1901b21674174879b2a261cfc3ad850713e20f342e68a0d01e615543408179098a10f42f192af0d5e091c0fd86f31cea04620bcc24f1c0e21441e0415995021312094c9db058603642ce80cb14321e6ca8980e502ee03ce509873f025218340798a0a82531bfc68b40f38cee17dc309861113ea15ec66d884108a21afc2a285471529039636185550d020a2a06cca09016f07cc05b80d9009e0aca06cc0d92c1202dc06580d90a9601145068539143207cc4b788e50412284206cc0d912de1e841d081c081b31e6c2a580b703e60364072812902f2011450686830d0a032c50c88e519b607041d087a112e2250c0798355134a056442d41c182f21a0c342877701b2074c0798355158e542420e41298a9605e40228a0d0a7202dc0658a190d0221240f9860d228a25f44bd8bf10252099a0acca1d13261cfc0ac41798a96365c0bc81c112de239450881f3016e032c50c853904131e6c65e8b8e838305e4b04403f807e0c820bcc17901e71e6c06c81f30a96039405b80cb1432011450680f3009e224c4ee88cf13c105e669b80d8825303645a28b710c5d03ce2a58045141a14e43cd80d903e6039417480b7019628644d4898d140e276c39f8013041204a2057c179015e03ca06cc9c301b207cc3cd854b016e032c50c81c1009e0114b04896916720bf20e0c1f32c1225bc47284e881b302dc0658a1905660704a2e896916723e542fb8a130f7e114406c41c1870207cc15980b70b22013c0e08bfd0d86032c50c8681064e095c35589f129aa36b443481a709522dc45b289be876340ac55b41c1816e07cc15980cb14320e0402781c112d6095e0658681064e53a412b83be870302dc0658381089628340f9820a87030ec4361844b141a07cc05b854b0f36013c1a489c307020fca1d8c44b141a0acc4e180b7019616444ae8ff514321d6c4f8838185ba2f844c6806d14261bfc5e742b3816e112c50681f30196082e4468a1883e7152c6cb879b016e169c06583810a9607cc04084ed143249041d8820b0566535469884c514250ace05b80cb0f36152c1c086c10b4e02040f99241138614e447c833b12de25a4472887f07960b0c4a4898d19d619b403682b2879702dc06585a70702152c04084ed13b50ec64e1898d141632fc4ed42fd85fa2e321c0c0b7019658fa0f9cb97070107c60f881f312da0aa440a43a993ba26aca5b8a24816f1e6c05b804b0a9617b217ac64d141614746588b6685331d5c17041ab867a0b0c2a0866f219206d445588210eea252456c845f10c623bc4928ad3110a238421781ad00ce42440d5417d874205f4646425b932648a450e41d996ce102c65a417d834e048e3188a10816f02dc507854b0246215c0be8045141a172414c81d905ea25ec12d8b7111320b74184c7a1181216fa17ac12310ae556a0ecca190f36306c2d981d908e62e3450c88d506510a6650c812302fa215c507879b079a2e6c4c0891311aa339c14c8c1b065216ca14cca0f14321e6c2a5812310ae05f41e68b9b11aa0a5c05b80810fbe17c214bc9811226339c50e83291389096e4bd8b710a96048c02285c902fa27c4a28900b0d021b0c8e3417d8246215c50c879b0a9605f41c08b8d0a96011442b80b712fa25ec2e88b7105e905f62a58123008a172450c80b706aa0ba442b825b0d8605f4500425b9432048c42b8a0f0f3616cc0ec9241089a408c507879b0b66152c02285c9141a215c05b8a191736324c1e68867011e3ecc27f907283b31e6c5c7825b174e0a62091c0b70a96048c022879b05fd052e0a58a188247076405b879b02461f7c7d2412394321e6c2a581230102544a091c54b008a283450781231431076605b8a0f1432152c1ac8df503b2011450685fd052e27144c7873f17da3ce214bca0f1432152c13cc0451aa628320ecc54b1432283c2cc804511aa132c5118b7919e9052e50683d30bfa3ce467389c4816f152c6cb8a0f14320c244bd8b710f3a17f429c88990b7a13543d082690b7e04944c08913016e1a340a58401004e22dc673843282970c244be88e5201902de05b8a0f1432112c50685390bfa07644ee89e704f2) (q (ReplayFast.packedGroup 6 0x75634b804c82ff0fcc10c8a17009a075402a8697009a086450b80d10a1a0fcc0bf82dd0ef217a48ce864683ab086450b80d10a1a0fcc0bf804d00ee0b740ea86cd0aca0af41408dce857b013416e877900ee1a2c20a88350d2d05fe02682dd0ef201dc98785a103aa373c01482810d1618f40bf869685030eec3938247050223dc15e43f38432285c026807707e6038c47d85a10d8219921f9c219009a143406883f3139626b21f9c21905ba2f8406883f28a1b013416e8219089a285a285ca19273a11c463844ff89c2371224fc2dd1cda0dfca1542198f36286410c951280f3397c03c8a58843347fc3cd8219009a160c17fc79b07e60bfc19443f39432283450785fd27350ca603989c285eb25f45f8911114150a5e4b78bf10ccd0866094963f138601342ce895d06aa2f2434c8d68829718348eb40798fee01e2087c1291385013638c879b01a2283c504804d021e1e6c068924d00ee1da40228a0d00ae286475587b719ea282c0c68329052e02044e7410f808a01343cd80d10ed228348ff814b021e086442a83f303f22864755801b05e90fce3b4801b0f3603440228a0d07ce286475582f58e7e282450782f5141508661f983e709c608621f9c79b01a2011416e81f914323aac39f8a0d0712297c3db808f12fa0ce45f881d708e25792087c045009a3c2c8ff876905ba1cdc08781ef093e08641f9833884331e6c06880450b9228341e683e714323aac3de838912fa2fc4af28219031a551224fc045093e043e1f1810e893f1da40a58855003601343cd80d10e6e011478581ef09fe0f341f283e71ba200ec50c8eab0a1a1ef424f897d083e23949b58a0889ff0b7419c804505ba0fce1f986eb0ef10e2651f8a41145a29fc50e414b808a01343b48a0d1ad21a241c487d30f122864563814b011e0f3428543899ad21a1c34491ff0ed21e6c0688077008a2704688838909fe023c0268045141a0f341f38a190a172c7c50544ff8f36034402287691ad21a24343807723fe27046888389011e01342e48a0d05ba0fcc37587cb14323aac5088a09141613fc2b5438985ba530c0998a9f1c7a17bc1c4838d09c20ce437a810f03dd052e3b4804505ba0fcc423824d03dd01363cd80d100ee1da4022804d1396052c33486c10179052e02b879b01a201344e58077008a28644e38a09141a283c046c5390bfa33d44e28c7b131d01362b0879b01a20114506808d08e6052c9268f1700ae286450785fd0a16061450485390f6e25f44bd8cdb108222641ba85bd009a28445dc84fb080e24a2285c08d0296015c2ca879b01a21da402288c71ad23c0c34586050c8a1054542850b2605052e0468595008a35a41bf8687118e50ac4a98467029600d41f2808b2389052e3cd80d1007619143e9923a811b052c2fa808c82971da43cd80d1129a01dc0228a0d00ae286450785fd1f2a25f44c088e51226286450685fd029651a2046c0771ad21da43cd80d1129a011416e872f06fe1a1c3c6878b28561ec469583bd09c20234a618389071a244419c45f59ad21e6c068804505ba1ea43a687330bea1b9c82d478d86fe1a1c4d247698e321e6c068816e8e7b33d439f8a5f14391cbe6b4837f0d0e50acab889528e371724aa2471981b2285a384d1e904111afe50c85fd06b249043638ced0c9e282c6c4818d13310bd68a2897d130223945f889131972107c17a469795361e6c06880571d56286434b8f9512f624c444c924d05ba1eb42f5844d0ef21a2c35f839d0466284457a8a128d7f283407b81190b7e1e9429f823314862bd4520469780ae2a6c16e8dcf0bd611341dd87790f621a2c139839d0f4a046202bc7d300ad19fe4be904b141518c68b986f70de61d8c289862483cb14a40c4404385aa0cd48f7912e800b07940c5800518c100fe021803e8c5f0b5483688c310f911661a982d520da230c22c45ed86961a7cacd45d18b1240022d5c685116202ac1a98a4e842b46e410a45a79452558a2cfc2d706a60f9c4618bb317120cca218c72f08610d1e34183468b231804a4a455598861ea45e982471b9d150e16487ec8a833e1c711452792ae221c631808f0b09147635c86bd0cf2118221bc42d0cde1df460f8959036e06bc21b44f385262fa2274c11725c9135e3a08e028997149c7f444ab95462bda254c2cb228511362f588168897091c6e6442f885e43d2219c9571672257c56e873f12ea116c5f194290d790ede2cf8353076d03ce36280f28857519ca16836c88470d4c5c2812f21dd10764e9839e881f0b0c851440b8b46273207fc6c5039a07a450080fe88031b143c643f3872e0e7c1de8b88821f0b7415282a9021e0e5c4e9833887a71f544dd805687971e044ab8b8b143e2ada1c0c96f12d2222c59c87bb11050c1e96d8eaa85fb1a145bf423591560b4c11a42fb8ef21f44379838f0de61bc4af681a10a4610f402c85848567242c4a7428b96de162c41a855f060e1cf213ac79b01a20954227425788461a42104ce85121a12bc13a41f39082225a0f4c8b126c5074e0e68c5b2ab107463ab8db6839707447f8413785863b5207cca49081d03ce0e58ff080f324944bd8b2280e704a450780731432012c50681c100f2284409196070cde1c3c61f81b7035e06d44b7897112d2107c4d4887f17e2250c43a80f3140e14a45828c890856108c6e087430e82) (ReplayFast.packedGroup 6 0x156430d41218186013402b807904ce1a1c07085a5074e167437b95f51cda54bc31f8559027226c40b585170075038602b807904ce1a1c37b95f50052030c4bc8159083e10d46e792af142e283439b960912de246c66d89d12c1225cc4898d85148232dc51140c380f2015c026837f01860384090800f04cd04862c58979005200ac3438435087a104c20880db2a5e16042bd85d9255e0b8405885190c890386061837f00f2015c070802f015204841328267a2f233fca74426586fe030c070802f015201e439b8e6d0d0e10e425e82d7136211a4560952f23c2114401d80b1160217dc0e88a190f6e25f466d96108243014c7368687097a56da070c0570b16030c0d483bb048e00b4026812120b21ddc8bc941b15660a5420b85f30b0215ec1df80e10cb61e4a090c0570b16030c0d483bb076a091c016837f00f20e2c7368be10242022c2f9821b026106a6123839707361ddc8bc941b1566105c41840c38b1601e402b86df09de1b8c370874d0ef20d9ca74839b229600bc54f907b142e030c4d8855f08ca3a6451880731835030e2c584350822029c2bd85c7111d01e606182d700f2091c6e7817e825b371427784e10de1030e02b81a907320e8440a8e6d00f257d45068247027e373c957802f142e030c09694c30152023c31187d114320a5c3d0424f8a7e419c2b5412d80f2015c1238dcf035239b409640c380ae205403c82471b9e06a41cc813f005e39b40268037018604b6a70812c8187030ca6141a980f2013402b88150ef219b45f08e6d2bea283412389db001e014c1c6802f226a02a495784eb10ae157c2d085a51416270c29f8a5504cd01e602b881500f204843bb922722f10486736941f073d01e603c80572296048401781a904fe2a7c1cb8a170be6071616b810e835320545e986f322fe4bd43bb868700a604b203cc079024313bc27086f480f3015c8a5807929d24af44aa855f0b3a17ca03cc057005e37ec3bb86811c7617cc065813080af013402b839107260584736837f283e003c03e807904322a7c2f48089149501e602b839306fe0e44736804d02c201f4007941f00f2022406585f3097213bc37a407980ae0e4450b8be115d658fa02bc07900ae01340d48e6d0d0e0e3c090858b07ea01f437c8413082e130c4bc855f262616041018aeb0c8a196c06b8792824306a4736838f0d0e01340908c43043202243d48b1a824306a4736838f0d0e0f340268a1702421be437b873700fa1bec1f58c011431048650b81a91cda0e3c343807900ae28341e684bd0826130c5758a19024237142538a0d02522724407860d1a8a444a090c04d1432285c1b7859d0b4a215c1c0879d0df6283c37989c30e6e282c1d68120835345e4a7481c50dde0e740d487ad188508663e98c42838b06a41788dce835301e40bfc329142d04c650b810d8252306a061c0a90186169447640a98b1623b203cc2d71cda01341bf83671ab25384a61816500f201f40548247070e44d2054ccc10dea13bc8bf407d8436438a03cc6ef198213848bf4057809a012c03e83f900ae0a8c66085d522fd015e03e804b079a01341fc90e3009628641bf85d7142e01342e692db2942337c1d0874d0f423a9c4b485c516721eec42b858b160215ec972852316d60d94515404d85ba013402b804b143201e45f085d72a2501e602b8a9b142e0b74026877900f20434054835b06aa04c413285570b9a0712098c0a906aa015c54d8a17021a01e41ad82dd009a1de40258a19079a0f8c0bf8e990b9a155c098417f9536285c0258a19016a1734098410d80f202a41aa80571536285c026804b0b9a24ac03993e280f302a498a835b06aa015c54d82dd009a1de42d092db005218f403c868520021b04a0f826509420f8c05a4079809a015c2d092db005202a41ad835502fe483c2af80790352043203cc0571536285c02580a9009a0d541ad85a125b600a40bf920f0b9a0b743bc838512e224d42af841f0346067c0c28e5f04b219b450c807d06de0e7c92d8339072e44ac2bd83a104ee4d2c03c845119de00ec39b8283126618243038a9110da08e436d8d9b14c1043602b8a9b142e012c054804d0b4217341c2896916724c5450c83cd29f20cb4752857f021905fe054835506b601342d0805725b600a431e941c8153015c54d804d009602a42e68a2a815302a416e8057009a1de40bf8b6f127a1a1448489ac82ff013402b82dd0ef2012c54d8a170b9a215c3368a19249a38943284131970e25a41c240a980ae2a6c025804d261e0d6405487950f2216743ef40a98d8624f202bc2dd02fe0f9c10c8359096a1c141998057123e2e2401481310151015e02b8a1702fe0f9c16e821906b20ccc0478705019639b424f956310ae2ecc1d08a0d0f4225bc5f88eb51415015e0bf8057009908660bf804d0432015e3e98c4300ad086610c817f07ce032c16e888f049e04fc7fc91db10ce2e24706424f87ce0b7481f8bb302662e246c08338843305fc1f380cb009a0b74226888f0432093c7fc8bb3128e04cc44f424f82fe0f9c16e91db03aa219a10cce070d12093c58341d58336107470b41218bfa14fc8a28981109e16f42df891314be193c32681211dce13447f1417f87e6086450b80d1141a286402682dd02fe162c75581d518861eb46e782471c760e741e680f7173625ec44c86750b7d))) (q (q (ReplayFast.packedGroup 6 0x1b342448d36814f0d543e993a1230a20ca027c0d1016e013c5044065801627c44ed82cb159e1b5c7b08a0a809f013c03280a701a2002c4f880cb14321674054895d1b5a21a44ed8aaf17fa282c5b28fc52a9a2dc43cd80e508d902a602780650152029e2ce80d10f36032c45985df014e16ca032c0d10f36032c50c859d009e050c054804f0b3a032c50c80d1001627c44ae8aaf13b621a46d68bfd0b9a2834889897d12f6222c7e28ad1130d013e2e68a0d00ca281c0ac800b13e2032c50c88cf1416013c29680d10652167416a8bc906aa4422032c06502b102a6068879b01960432032c59d01a22b14087400f862a003c505804d8196012c005858b009a0154054888f00ca015c6f0813d0aba17cc41a84e11cde5384343825080cb162c3618065051502a602a8aaf1461003e00780a9141503162c58b6d1942425c1af86c3134620d2054c07700aa26a203bca17249a032c5d5405d80161f4c159400f83ee0c540078a0b009b002c2c5804d0d020c9c032877912f2157c357819711ea351ca7f404d8b161b342928b6f1462015c1b2958729c1003e06583150016003c50b804d1a3250ec4a7404da49a284c0fb87d319421b342c58bff03ba002c4f882cb062a4f5c496889104aa0c8c04780a926de3322007ca0b001e07dc18a8073131a03144e1400f8686281c0098a13249a032c3cd804b03ba002c4f882cb27ae24b43ff8891040e0c8c0d3808f0152218435684ef068e397c02e400b824204a402689db00ee0b0c005800f1416284c0398a0f1352285c19e89390c6a2b741e6897f1a32325450c4121825201344ed807705860ba4005800f024201142e48857142628244a581ed124a4904a22412180ee055c09085a10252002c0078a9b028b2834098ca0b10ae284c503853f1ad50486094804d13b601dc161800b001e04c450b8a9b141a282c42b8a130cee05141b18121131905160078a9b141a002c505853f142604a442b804d13b601dc16187930fa60512098c07300ed04a603b812901a101de098807701a202dc504859d13861e6c0658a190287177ca89413180ee002c50580cb1432013400789db13520774098814b141904c658880778016003c0268a13138601dc50b80b70dfe282456b88b3100224e207dc19509e901ee2d086c10941002e0a1858b001e4934098804d13b601ec50b80770016270c31689a88017002c508407b82f6003c098800b009a276c50780fb14c201ec4da40fb801e002c78b81430262397c3fb893f0356012c3cd817b0b1649343ce896f12361a4420f855f111e01cc07d891d15d6270c02582d70ef2189c0d1816e81f7397c07d41ab801658fa0bdc00b02b3032cb1f80d08287050c098c1591386002c3b480550262003c50b924d1cbe162c5cb805c82df0e7c4a3915682b31da402a815780e6285a098c055142e032c053847302521d7a005c1310016050e0228a0d001e01344ed871900ee04e65048539145d04c600580b5833a1c6203dcd311a3e5062005c58b00f60034341843d12f202d44cb8aaf1e8e1b0400f800b02622a6c3958b770ef21f4c3c486af0582286409c815707ea07ea09cc04d001e270c00689db023224dc0fd808f079a4efc4be888b02860c82098c99702fd02d62c5807b087a157c4bc868306ce478203dd39900f502a62c587dc80f704c48bc800f00f600a409f8afa80f701eca8480a9005e4ce403d9509015200bc05a858b0abe4b948bc804d0272562c48041398b16015450b810f11fd02d603d92e52a12174400e858b0abe02a40989179001e01341488c170cba02d43bc8103235a0a7434f822b06c901ee09891790b162c042c094c30a2a50b403d846b1ac623ec36080e30cb604e402585828273223c2f984e709de072a098c58b2732014cab185d115e1048604c824e81b726a41e28a1281870cac4c64079930a0cac4d7405d940e2c1450740578b1602a42af84490822036a007c057001e034202bc057142e003e05b800f1411015e007804500ae01e450c804d13b601dc02e8b8d12fa260448980c30ef20b04022807710e2283c6738841140e19bc070c9c71421030e33689c3058621c442040798fa607fc48381d10f9901762fb807900ba286203cc00f1825015e007816f00f2003c0228077009a015c4e14079801e01142fb8eab00bb361c3e989070f99015e4ed82c300ae1f4c02e8a0880af283450c805717023c9202ec5c904be28444ed8a0b141e06ac4d440579d56172450c89db02f62e345fe897d11162fc450581210ad62fcc571400f818601e439b805706fe038402e9179098a53a40078053283e022c375821b072e04e42f092af1bf604c209cc3a114323aac09c85e91266285a09cd2f50be5017607080571cda0e548a580e11cda0e54343805d0dee12f4253870d01ee056450680c300f21cdc2f9821914323aac2e0916b0f6d017602b80e11cda0e548a58a9f09de1bec06180790e6e04e450b88570be6345c02e40e180f2015c07086e30e9a0e6a0b5c55f087217ca070c37f00ae01e4133870d01c239b416b86870e6e05640b58a17038a091c376802f087226c4560845100e63b6c4e741c58d0e2c1c1cd416b98861eb47048dce82b339b409cc1c501a1038609e80e082430c8c33e8a0a81c3015c03c80e10dda452a070c05700f2099c73680c301c21684090875508de) (ReplayFast.packedGroup 6 0x3c5c027800b0b72013402b8a090b422e9403287d3142e4ff40be87a312de246c50886930d22069c20f8c8d28163712032c007249a0d542dc8f170242013c0058a190bfa2e344be8cdb0d721adc0eb84511626476c46681650c8a4c4c05f810e80af01341aa8007116646246fa8a350e321f4c5168a19221e35dc52f404d8b72001c027800b009a0d7c4598df51322172476084fc809b26a44ed81dd001627c41658007009a2844509924d222a04a437e89250a8a151c44a8931230e2bd448685bb06e60f42026cc79001627c40038a52807f3c5c9268ce8800f0134504804d008a2834003806500ae1c6404986d3007e386c0228719141a00fc29c800b13e2276c16580bd024617dc657812994223b2c4d441238a72048400589f113b60b2c55388fd121e16f42df864d074a13440808a110cde208456c8add084e15cc4ca40bd801627c44ed82cb141a048450c88690bfa1eec553897c807f14e4090800b13e2276c16587d3143221a42fe8bf5026a1eec4be898111ca222c48985510a9e20dc05c83a5007e101454a4007809a0114032800700ae1c6404989db141a013c00589f10676282463c85391bea386c3e98a191d564fac5fa4065801627c402b89db059601340228a0d024614e404b8007003a013402280570e32013c05e8c15064a1f4c7558064812f281c04b8a1082470134504405780ae0d540268007009e030c0ab80ef8f2635c42d840c3824201141b48a0c80af0b54005804d008a2834090804f0e32015c2e48093297246243e98a191d562e344be88e505ea023c5a9886703ae07ac1fb81610ef240cc02f8a0b0aa211c4519409380161b0432b405786aa37d457f94b8809b03bc02680071166006c049807b00ae285c07a804b141a282c061896f2c11030e4ed812117e2030a07ac04f10ae0192049c04d01ea024c077c04d01ea22cca5c4093800e01342d0809301bf456c6ff846502ce2c5a049c04d0b4239bc0278e6d29c2157c02b80df111e066402580930251037e00592c12269015e00589f1000e01344598c790c6e1f4c1f4404d800e013406f8055017a39bc36694b900ae2dbcac3942c81bf048402686370fa6286407780df140d03be2eb8eac81bf1cfc33f8b8c81ab013c42b404d809a03540258a0d1416013c42b8a070e26048206ac04d01aa286406f8cab2a25013606a800b13e2162c5b68ba506760d7c02683e881ab013c06a87de81bf013c42b8007252e019650c800b10d231e441e806481ab0484027804b141a03541aa804d02f1035602780d501de002c3ca80df0d9a07240df81230abe40642758de128fd048e181852081bf012c00580df0d021a9427f940681df069c3c380ef01be1a040e381cf0d521e6454740ef8246285a06aca170242013c06a858b0f0e215c0a496091af225ca06ac04b000e013c00580ef01aa02140b78c8d061601343bb915b074e047416d8955025905be042804b0016502c18083c91cda45ec13883c1285903be187816e800f013c0058361000e03bc2588ae10b4a020c4cb8f8f0fa605a400f821f02df0c4ca0585e482d3020c1b0800b0d664b1a077c00706c203bc803924123f6055e3e9871881df002c003804b0242013c38c87d319fa097c2e480e501de17dc24b8ef506ee287434a842d16ae2b62077c0070e321f4c1b0804f19fa012c2e4825f23f6002c4f88a0d02420e243898a230cde055c69e845f08ba05a407781f90436114c4ed856d059624941278ae3222905a633787d3001627c40258a0d06ee1f244ed856d04360b2c4928141049e15cc04f886481df18040b487c701de00ea0abc04f000e012c3e9825f23f633f41b0800b0e6e262465788d10c0223ac077c3f10a2218bc01687252551039676088f0800f048450c8007211e265c0228a0d0bfa3f945c64007801627c450c86d3024203945509241141a17f407789db1d1a25f44bd897f13022fc466d88991286244c0ab815902de2fd42a28547198e293439f8573114a400c7b787f9000e1e3c2e0416f99ce19bc511415992422f620abc12114322a8450685fd24820d840278a17280202dc2cc85a50e3503be5508a0d2482013c00582170c6617240278121143217f45c6838912fa2fc4aa2818d2bc90396a5c80e5009e1f7c8fd40e5801621a44ed815713e228640278361024203945cd804512fa260450685c91d5623944898bf5091e1a546738b1f1952193c503808f00be05b42d680ee82af002c4f88a19009e0d840908a8d19fa166410b87df13b621a436680e50596011450685fd1d1a25ec44a889902ae2a7c24785390b7a2fd4253866d28121bc437b85191bfe08cc8fc8c6f06f9055e014807f1879052e0908a0d0bfa3f943db4143abb22842094ca17016e013c3ef8ca1141104860278a0e821f0b544a28509225d043602780551851039617389970a05034e3e9825e81a3012c506804f141e26a450389c3141601cc8928a1711e61f4c4628f011cf22632065c04f0ac2003c4ed8013141d01b6027800b19f1004e0258a0d001627c44d48a07138614a41628073142e1f4c7d28d7101963e341a4924d141221c40098f3900da0ac463d80d311ce06c42fd85ff02e6250c46283711f05032e5b68ca112561b32054c355009e032c0258a0d014e285c38c81c10151032e503804f143209e45b78b6d0d9a09543ef40a996de)) (q (ReplayFast.packedGroup 6 0x4840078529009e215c00389c30016015c4f840118022001c0bf801313b6002c0258a0d000e003c0278dad0fa600fc48588eb11a21cdc50589a9142214fc765403f8096003c009804f01a60172007c007009e002c4f8800f0086402a007c03f001e02d2021c03f001e011450680070026276c02780d9142e1f4c12f8138807f002c0078045007e001c0098dad141221c404b400f807e158400989db009e003c02180550fbe0312021c00b13e2004c4ed803f0ac2003c0278007201500fe00989db007e26a400389c3067a010c2ca8073142e038c50881810eb218b2021c03f0086012c00989db000e270c5048871135202dc50b87d30cb201b450886fb150d00fe02187b31b3e00fa021c007009e002c4f8900b0086013c36387ae8087004c005804f000e27c48058575008a010c07082288087002c0038013143221a46d68121008a28342fe8a090e7e19bc29c82848027001c027800b13e2010c009859509da402c009804d0a96011405b8a170086001c027800b0fa619646b8821280270134090854b008a28340218007009e01444a6808d00262862028c043009a048405b8a17033a01442cc8f5b00f217dc50c873f19ea1a845114051809a02dc50b8043033a0d642a58045000e013c02887d300f5013603b8065009a2824021847300f204842c5805512ba285c25d8a39160901ee03680ef13f901e61ac80b30b323d6c372879280ef01941ac8043021a2822032c007009e002c4f8900b009a11cc021800700260482026ca09009a4c3c503404d800e0134032800b142e5534021858b009e4fa43d0896f19b6281c48e928900ee28443378c3f083e25e42af863d04060be448a845112c901de021804f0aca05742468c2080cb010c2c58007009e002c4f8895d1396006c22780cb201501360218007009a038c503404d80860154008804300aa012c50687d31ae24934003800b13e226a402689c3058a121c508404d93861dcc5088a651425010e0218a091416010c0228a0d024233440328a07191e490402640658086013c00589f1008a172403282c5024201dc50c8eab14122e344be88410cde3b7c50540778086019403b807902ae17c203cc00b13e2010c02285c900ca0b144c68a09142219bc16740778016001c03b8a110cde192a03bca09016e285c3e9800b13e201142e4804f058a097c4c68a130cee0b3a032c0071385010e00389c3001627c4021930f024201dc0258a0d00ca17c45058a070a7e44944228a110cde363203bc043261e00fc1058a9b14190196090804f001627c43e98a1710ae2aea02bcd0d142d010e0218f01009b001c027800b13e2270c0398a170fa6402a021c007001627c400d83491416270c4d482c500e6285c008804b141a03443e9853f00f62844337904d036a1dd47ac888519750046003804f002100fe003817e8023002ca2a400780220d8401f9007000e140c0b44007802200fc9208361200e47ec0038f170242013c00589f1008a283450480b70a72285c3e98a190bfa2fd44ed82170a163e540eb897d16262fc40478fb3141500fe01f8045141a00440278043151a300c07280b7142e1f4c1054043807e1c6402186cd0d1a00fc0228a0d000e49340088361018e0484027800b13e2013450d8a25198e19dc1d482d5129a116412d84cf092e34f422e805714321f4c68c86430d460f3489783a1011e07cc7bb82d105a623bc775935680af5924047873c809b00fc0228a0d00220484504827919a228646978a0a80871b0c003803f249a013c6d7403f80220d8402784b115c216940418923003e087c0ac869d0626456c09f816a8023001c008803f06be010c028804d00aa01da026c03f000e013404d8011140e28244388a1314221bf461c4051821a030a021c0070086286406a8f9512fa336c0089444809b00fc1af8011003a1b0c8be823080870044003804f0096051201fc03f142e02dc003804f001627c450480430fbe01342c58b6d174a0cec52d404d809e00fc02187df0016285c003801101ea0d5416a82ff27422bbc0434043807e285c0258a0d016e0044504804302420044003804f015204c2021c121009628344ed800f092e1c4c503403f8022001c00589f1153600fc4ed82cb008601742b0800f10e2259a021c00b13e200fc63c800714b500fe54d8a0d00861f4c01f825500c9010e16a835500224e8488486cc807f001c9268a9b0022013c0218ba50b62029c01f40438fa600fe0a58a18802300443608043007e0d549d088fb0dba1c62021c0110d820d7c4598e1b0e8a07342a68718807f006c0088007155609d404087d30cb20172008c0071e2e048400589f100222834026854b016e14e450b924d007e0d5416a8057008601440c291ef23b60b7c1e68165014e0fdc50c82830bfa2e34142897b05a6374c44c83750b7a040420384fb1525015e1aa80b7142e2834090804f231237d43e98eab14322e344be898112261afa01fc0070022283402680b7142e493429c8f17009e002c4f889db059621044be803f06be386c6fa87d30f2e286201fc011141a013429c800713b63c5c00589f10596210c422882115ba252448b884112824934090801b007e284c508924700f21bf43b2869108a216546fc4011800e013c00589f10096004454d8a19116628ac19d835513b621a41658a130e924e94283404d800e) (ReplayFast.packedGroup 6 0xd344c68eb3024600dc19d80dd012202bc50580e9a08e35f2057c5a9003202bc01d81c1083e06fc07a8443141233140748c1c81eb044407a8a188223284467181110e6e1d548d88a12837f15843b781be83831584297849d094a145c2318e8f0d8a28443378111037f1dcc29f8177037d0446508866f01ea286498d811313e2285c7e8870f12d2480207aca1115462eea06ec123006e270c1a6898d0b520cec7598019015e11445e18a0b038207540e5849d1a8614bc01d80dd01ea04420eac53f0ac6343c59741cb8382110c508841f0cde270c8d782eb1e3907060918eb3006e270c1a6898d08a22f0c50585a914121df429b8959168a07043378a111a86071620f854e8383048c01b89c3069a26340e08451178606fa0e0c123006e270c1a6898d08a22f0c3be8959168a282c504853705da1542088c111143106fe5058a090a6e3c720dac5f903b10096010802480030b1c000408b8ee6022a064c603019106c622d850481bf162406f41ab8dfe07f2078c0f108150536341814c834700a45f5419d8b7217ca08ec5b9023900262dc8008832f16e444f41198b7204620cac5b90999063e2dc84c8823716e408d418da83e28320c0c5d5141905fe2ec8a0c82fb1774506417b8bb628320bcc61f141905d62e98a0c82df173c506416b897e28320b4c5970fcd059e1a0840e81bf1acc06f415d8a6214d20acd14f0151012e025859e81e316a4078415786a6197a081c02d020501ee31d807a829b456c2d5414b8d0e11a20a4c6810d9d051e2c4849a828b1a1468040ff86ba03fa09cc2e3089904d639182be82271f543ae40cb9d66032a07ac1231d66270c01b81eb0676484c4dd89f11f9a285a048c1231d66270c1a6898d006e03740988a0b03d616a419d80f505ba27c40488a19009628341f689bb081a14fc19b8a170bee023c7e288ef0ae103d60918eb313860d344c6803701ba04c450581eb00320cec9918a190e7e0cc41e6829d1ba608bc07a86c5141a21cc5084091941607ac39f81131412331459a8d0f011e19bc3068337142202445064113880204462f0951281bb044450984ab02463acc01b89c3069a26345e18a0b142619dc0f58283062a0cec3be895701ba28640258a0d242614fc10840dd9672117c33b8c9f103a185c2b18fd117d100de4e18a0f006e281c3be89611226257c56e88c5128625641a6898d1d6607dc0918529008602cc06e85f71eba161450484511aa22bdc23c847d085200544018805100e232c4258655028e05d4538802123561c7206ec03709f1010e507877d12c2244c021403793860d344c68a0f1d66048c4f98a0b10ae00dc07a86c5141a284429f877d12b2255c4b08919168a2fbc48990870ad6023c06e85a32152130206eca0f0a82282201bceb30246270c1a6898d13e600dc04788571416283c3be895717de343c8888b2e806f270c7598123069a26344f9885714160064507833b01ba00dc49b85a314121df46878a190096159c50640dd826a3acc09181eb0076075c4e1834d131a27cc42b8a0b06761df44af895715ba2ce455a8a13022604e46878a1900962834199853f05820b7432b80dc8273048c944955a8227270c3be895910ae282c09181131a1e4a2450c4113942e048c5b888991f8a27c416e8113141a14fc184413593863acc091834d131a0cec00c822d045e27cc42b8a0b265644143be803907aa255c0478bef1eee15bc50484510b461392098c0b31afa2f0c82381eb07aa04c415182ab0eee245420b86f8826302cc1ab8334825b1a0c342942a8123024493b412981660f52026d2e50099001e003842a8247001ca0b4121800e22fa087c0072a650436003932e8203001c27b40f5800e063a077c007269903960038c7481c7001c7b640e1800e341a06cc0070b5d0356003836a81a7001c1b640d1800e1f6a065c0071371031600387e08187001c53440bf800e27aa05ec00714dd02de00387e2816b001c2da40a9800e2912053c0070b6d026e003899c812f001c3684093800e1b22046c0070d95022e2de85c3029a49ea043c95900921fda040d42d15ce157a03dc4670b2e15ea03ccdb70f8a388203bcf1f141501d6003930d142901ce3be895717de01965038a0f224a282a02bc95717de3ad202ac00700ae0b741f383330676015450b405787ce0b740258057083a0e5a02bc00705ba012c1f3805700ca0a9488b931b0cb61f8a036c0071429019648f825300522e2202ecbb3025e0b6202bc2dd00960f9c0ea92130676285c0038055942a525c3c04051841e0874909404fa2f22942026c075298500fe2a7855100d64222009c00714321cfc5d78a148023168c250400f9ad20b7400794c3283e022c01d83e306660ce49a482a10c4a004485e857e8023001c3228587060a0db2007c2dd033e53e419c400b87720a7a003c00b13e2013c09080070026276c00780111386282c42b803f131a02640268a07210a2824566866b1432012c50687d32222285c7e288ee809b0484239800f141600fc4c6801313b60264003804f10ae270c00589f10cd628640258a0d22222fc44878ef8807f004c4ed8121001e282c00589f1009e00fc50c8c0d1302244c0089241008b281c021c85719cd00fe0088363007e281c70f885302ad00fe025800f14160044003803f0fa62f64939806d1412284437d91fc807f)))) (q (q (ReplayFast.packedGroup 6 0x21a442b8fa6836f0ee48b241af8efa01b20d2d5c300d9051e3378741165503862fe8b3a81b729648ac8a56805328440a18690803300a4314891d0bd214cc00c808d01c2051c0d289c301b601b20d2d42d20da398a00cc5e90b1200640d7906d0392037c0a384651cd2089418540298bd21f5448e85330b1215fc2bd84652a1200a400c81bd081641b4aac8e4126d20692014c06d0b1215fc2bd84652a12114478b85e9005237fc83681c31cc6039419d832d0fa21cdc59b402981b6270a00cc029036e06bc2bf82f92a12006426380d7037a079c15c8226836f119431e80191cd1036e76189591232036a0d7cdb7057206dc11e81ae836f36dc3e287c12b5e06bea7f8c98833b36dca968dce82d73f1493f41218802014a08ac16b281103ce12687570de503be4528549114a1ae435b81e308a9033e8e68114818700c430c40bf8c12181c3da876b04c60a246ef82b6817b1cfc3be8b351e3a343c4af853b0a6e14f4280860915ba072a057ced10e1102a63be91e7228225644af81af036e226449889431da2082204dc53911c502666ba82691019014e39686c5033a4a7c067809b013202a402980bd015e29cc05e8177019e026c04c80a9015e472452340bd819e026c04c80a9017e1e040798120815f033c04d809901524abc69180f28153030c05e8a19015203bc4178e2480a70cec17e8683033a4004a8480530eee033c36284a1013600445ee833503d608347f886fb0e9a38e41ce8c1916e202bc3ce89d4833b026c04c80cf0b36286407780bf01e61df4090ca1912ae2ce41838f94817f286407786fb017e00dc3c040ef818602f40908e24817f28644ac895716e22ce43ce93f281371b14221885d14fa1ddc1a581991615026659680cf0022270c0ce809b017e026429f81d51a25026605f809b019e270c008819d0132276c02a80ef043a1092077cfc913fd026616184251486266c3bf809912ae2a2c86788870d6902fe06789c30022067459680c3015219dc29f80ef00aa02fc161884113e903be06780a90a7e030c33b80ee8137033c4e18011033a2cb410f853f0442030c04d8677067e276c02a80ef93e2499c077422193860d34707899b00aa19dc37f89f124ce480210fc0a9069a264a008c6c50032004210ec2c513e1067659680bd148e29ac4cf853f069a109416182c513da015450140cf8b120bf42e886c5134e1a0ca84857f0bee249c06788490f6e0aec4bd40cf924e162417e85d10d8a269c34195090afe542c228805308861eac1a5877700be1d4c10e80cf16c62862067c6c514322cb44e18db7033a332c01684ef10a201d457d86b11b5a069c17b843f019e220210ec9270b120bf42e886c5134e1a0ca84857f0696014c3bb805f08861bec03680f30d624abc7fc81a7143200dc4e18afb1b6e332c6d68b54843314ac3f688d8842f42dc81c421381ee0e72108c35325d505d60b78175005d083e08c8052800f2454003959884172454a158ccb263d081e2bc86ae809b3bf421e915b1dfa13ac0ce94cf0266071c0264203861a0c440e680d483fb0d4c8be815683f71ec40bd92f483f31a0c21e86a88017002c1dc830d061604bc0cd41f38b12110c58c897904aa189c016819c83df0f9c3bc86830d0a02ac199833906ae07bc154859083db3d6c2bf851f09d1076638187011011066e66087ef01f5058e01a80fb0f4905861dc8e01170a04bc186831106a247e2075c671046e06bc0f0881a8177058c08d40a786a60b544ac8957168a2fbc654856b00be023ca48833501d608340c9403980c64222006c3ed006a00e416a8b2d0eae541c3bc868728560ce415086f509c2063a004cdb705aa2cb46b880091cda3c2ca70942b29860a3c2c2816125120f9c3e1850f023600a45af4009937635c416a8b2d014e1d5410d87c32242114c05d833306a2064c0f78423001a1a240cd86f7031e00ac0c1800905b5029e4dd8db70fa24a2498d82d51e161de4343942b0b0a15fc233850f014e18ac5af815721b6229a0eaca430dfe291a0e5c461117222f43f481df103d070648e85e915d64bd42aa41bf965a24742f492891b9e1f443938db72a5a09040c786870de505462948654825319dc3a58b2a8223161c2bd84c5082e068c957410992b208d44ab40f58d521abc36288de81c7255c33c8bef161e183a06ec0a1068902be1a689f11f8a267a051c76709b21daa048c58f208e4a3c01d4047a4220a9c085401593860d344c68123006e0244503801508a2116c5e18a0a802b024450389c3069a26340718eb314ee048c01b833b002a00e40238a0b025204c41e69289142640dc50c40478676270c01b812314ee3acc071834d0122281c00a828302121df44af895715ba2fbc0578c4f18ee17dc0a8840d0866286200ac98d01d2282c8a4877d142625644af89571286231456e8b3917de02bc6278c7701ba00ec00a86150c162cba00ac151112a26340518803002a11f40238be30d7a19ec0eb918d26760a4c3dc8a1881bb023c0a8889509e2028c401801508fa11ec20f804717c62ee435e867b1422075c8c68337050e0a4c3b387b90df628643aa92132bd9011e0a885f70e6e1cfc3a1876114320f846ca931b0226011c11040a3811e20a46d080a30e860b2402386bd03ae0a34149833707061ee44f883e7143102be3b7853f0d6e2cb427140919386) (q (ReplayFast.packedGroup 6 0x22644988b8111562b7448992dd013a1b4c0278a0702a202ec0a380a103be00040b8806881430b1438380fd10de08ec406409d95ba250c3378a130312050c0148ab508e602ba027c589009e06fc232829880e700342f08037003a02b44e18b2d0a9636b450789db0cde1dfc03b895912be255c4b0891917422e044558add110e244c96e80731a8e013c2b98a0702a202ec0a380b900d22064000870680e700342f08037015a270c00e8dad0efe256448c8ba125ba257c56e894313e22cb4498889912c6276c507854b142603ac02d8a130cde06240a1802908e60822027cb2d0bd2162448e804f031e373c393819d2a5a15fc941803a809f247459685e9031e162434487790342061c37c84511965007603680ad00e600742f48589123a4bd4575809d188607041bf87c1043615ec232804e813b17a497a891d165a373c0ca80a122f210d423289b0803b2844056800d0bc200dc3bf895912322584489895f15ba01cc4e18b2d140e283c0c485290cde051c843801d0176263404e89db0ae6427c4058a910bfe05c4329401d8b1a310c1bf87a91b9e17ac2f487ad048e06a400e8aeb02960f1a04ec3e71ad20b741bf849f1cda3c4419c80d303d6082c6db8155263501a62a3866f1032198c3838069226101ce0368a0b142202b42f0800d006e1e044ac89c300e6030405a8b2d12ae2fbc888808f0a7e15a44b0891308e6152c6ad80a901aa0b741f383391e1639b40eb803d0c16117404e8b270fd2135a06acb2d0a7e386475f40a9815a2cb429f800d1386178401b878112b2356c48c895717de444404789611226152c78b88ab05820b0c16480a907ce1de419c819f0d160ff43f288af086200a2054c9e91f7202a205ac78112ae2fbc4af8add12b222645968a57147e14fc75a808f0cde102416082c313ca0f9c19c81d7016a550a060c5e110ad01ce039806c81771c4464140738bc202b40398b2c816b310c6e787ad0b7e091c109405780ae1e02056ca1913061784787901b035d02362fb901c80af255c5f7939f1c59007680c919d0ded006e09193c2801b2d04006400f967a2862006c06d00ae00740068637001e020c2d186b30622006c59685e11b9e17a43d481c30abe10d4046807b098e063ca96408d965a1e144ac895711322fbc50780439416444404794c301ee2f5200dc1d50019003e0068637003a17846e785e904aa1ea402182d51ece006c00780090ef202340db826f016a02b40808559094502b68da850f015902d629984dd015b1d5437a400f80ae01b42f0800d00860b546e7877f12ae2ce44ac88990c6e1ea412285eb130600740078a0b143214fc30680450b7a1cdc25386f504de06da021c5e104aa373c4c1801d00da015c021810f01be02064ed878512ae2fbc040409393160cac4fb4043801a18dc3d482450bc2260c00e806d285a1a1c02180df0ef1010ea9a8bef141e1ba44ed401985ae1e9c10d8a36801b00740368255001a020c2d186b323ea069c78b855f083e51e2006c2550086006416a8311034e050c006806c808700640ad85e104aa2cb400e806d00ae373c2f48139021e456c21a80930c36114406f878512be255c56e8bef0086283a049c0ad1659010e8918af7148500660ad85e104aa2cb400e847300da015c174854b1b9e17a42ae855b04b2010c0498f17123a006429980df0ef203c498585f70df609f4072830b0efe07dc20c8959285a246444c818514221a4c34881b910b222d481d85bd0a8e15143f840438bc23d9c00d8042815b0654288851327cd024e0ad85e100da276ca9a8bef165a02063748a0e808b45143db85fd147d010e0468fc6803b373c00e81e3017601b412a85e10e4e17a40de8043140d00760f180bb1b9e1c9c12282550bc2007416a80091cda02d4040401d808a015c2f0806d04aa078c3c289611226257c56e89430bd6060c00e80bb1b9e1c9c1228637130604e4087877722b604740568a0f0126030401a814103ea079434780d5062609bc3798737140e276c1d28a110cde15cc6d08ce910ee2ec20f2c2af04da1bcc39b8a0712be250c7c140c18eee30cc10d933d04824af2056c0b50182157c16d8a88808b01b402b82550f0a257c56e80bb1b9e1c9c122855b285a1a1c69b8045015a114420b832f0de1078e05d81d58c6e17840624189940e284c0a19218817701b402b82550bc21e144af8add028602ea022c06d00ae17843c2896112260114507410f8622070c087413984aa17a46e781390311056e02b806d0bc2260c3c089571672283c0ad85fd1431043e087831083130b5c9c1810f8392043a06dca23224a290205dc0bb1426079450340bb81b629645108af708ea0622006cf17194a2842004c00d0011003e16a85891cda53844a9942b08ce003ca6180bb0afd06f677e858d20321124208952d05c106de73694e1062103c62bf922f0af5028648e8afd15d636dc97b409f9b6e4c7c92f87d080af17a402b408590ae282c5528eb480af01b402b82d5067641b4482830d0616021401781c9069d015e0368075034a17847f78857067606dc04f81bd1432282c0d780571659027e0ea8075034a3fbc2f08857067606dc07880c704aa284450c8a0b141e276c50381af13e22cb4050809f062e25644b080770a7e2264489867315523af432941d580ea06947f785e1067606dc03681bd8f66) (ReplayFast.packedGroup 6 0x3c0518025001a000436280ad01f2286400a8473109215843248b3d0efe2cec509815312be255c2fb867715ba2ce46be86b90ea202ecae6400f80a621a40078dad0036019c4f78d7f1379019e0918b3c8037003401280a90035003e006802500a6006c43481490d8a0694007401b80a621a403b80670036286203bc869143206949e14067801a00940298869000203fc03a9039278628ec4f78a6d140a14e498040538146009400680530e3e1a0403380771cea01fc6b4807c80ff02a481c871f0b1e01fc6e685e7035101fe34092f5077a110411f81971c21014e01280890122014c03f8eb280a702440518089015e286416e877f167a257c1e68add29fa075c0298338815f0094051800d0b1e022450c83b90002212459e8b3b079a17dc0858b85025e0b6469b80ed0afd024601280a3001a163c04480af08e6000404880b50177005405d8a3b13ae268429c8c48817715844248a091426270c4c685390cee1dfc59e9541084a257c59d842102a62cd41648add07fe072a05ac2dd25ae0f8c07440af82f235a4096857e81130034051858f004a02bc0918089034902be50c80af014615840068473000221245048a1313b6270c59e86770efe0b0c1ed895912be255c21290f715ba2ce429d875103961ada057c00d0146163c0128089015e27bc53689bd04024f4a057c8491426276c9e989a881130b5c1dc80010d8a03fc0e68203025e2e1466087ef01122e544548f2b007608ac0b2857d090a051472186b0815b1b1411181cd244604ec2a68b770f9d01fe16e833b07720244186830b069e01fc0cd81c702c6204c08c903881531b1407c40918772488a03bc681146e3732034c2c308490096036800d014615842398001004a0cec5048a191422005403b90390e7e01a44f8866f0a721df46878b351e3a25644af85010c260b4c28d8add084e072a03bc0150002282419d89db2b861cfc81c80770cde14e44f88f072acd01de16b83b901520c2a012c00d0146163c2b0864900021dfc4ac895f12ae24644a18add1672282450c8a1101220c5439f866f17762ed40128451015e27c481e8b8d0f721d442fb83d70afa064405680b3004601dc4c640af8efe255c59c836f207210843dc87b702a613ca048ca1114320004504877f12ae2ce44af8add12b2276c27190390a721ee43378105176901a603483e507c60242051c0a3143102a60e48dcc814702a4036409d81460272056ca911b42202c3a7842e8153282c3be895716721cfc8a2903880d30b5c03440a1a392282a006c00d00d9019e16b83b9089618c2006ca19001a00045048a070efa255c59c80a123760f340338b7d10d227c439f87b7015a40e43cf8097026226340548015138601dc16283a3020d02b64ab8b3913e20f5c81e831500022df45038a0b012e07dc2194067801a281c05086811ad2003450380a120720004504877d12ae2ce439f87b70c2246ec0a9853912be2b744ac8ba113b60f6440c80ef1aaa1a0438f800114123c3435481a7012e073400a8067138502860008a090efa255c59c8a11085a46ec056873f0f6e53748d489f107ae1df44ab8b39207a257c56e80a0815b28448dd83cd015a0b7471d8dcc815b46ec0008a09085a1df44ab8b3912be2b744ed83d907b61cfc3db8d492352028632480a081530b541a881cd042902860a38190813b236c3b540738a723b3200ec1cd012d00365098a19003a00340368a070ac21cec3248001141227c43be895912be255c4a18add16723cb440e87b72ace09ac81e83cd02a601cc3ad89a913860ad4085834f131a01dc094819080ef14e43088a271e2501ce0a9856103ee19dc5de93d70322463429c82d1129500360368a13143200340008a0920721df44ab8b39193e184440e815312be2b7439d836f00e60c545f4829327ad01ce3be8959168a255c59c8c9f0c2214e440e8153110e270c4ed82c302ce19047ab88191f9e1fb2006c07300b21df44ac8b45001901ce02c8a070efa256448c820480d3042c0b0405980022822029c3310166034a00ed38900d900366e68217039e122a000c06d00021784006803700d22cb44e1805908861dfc4ac889900a61c7c340814f1e1a2c2407a84a7034e26a4379873700e6276c00e8a0b10ae14fc2de407392b22e8400b8bcb1416017c2e84053801a178401b800100d201644e1877f12be2b745968a1300a619dc57b893908a201cc4f882c500ee2c542c48b17184250ac2f5863c80e700342f08037000201a402c877f12be284c0298add15ee114455a81d712720b7490980d3184207ba02cc001013a284c38f868117c2016448a843d03f2081c04b4059801a00042f0803700d22cb45078a070f02255c5f79125013a284c0398a0b17c225844898d470d023bbc38f8529048a256c32a8059289a17dc0b682db05f5027600680690bc200dc5078a070f02257c56e8129165a255c5f791251416258448989430a521ce455a8af71f063cb41318451050e256c32a85f70bfe15ec548858d101605cc4c6407380e6025c17240738d021c7c5968dcf0bd2091c0d18ee1190e10f40c740698bc2003450c8a0f006e1e044ab8b391ac2260a027c2c70a850006000806c803b16240df81d11f32086a000ca11001a178401b801d015a270c596854b00e627c450782c50cde1dfc03b895912be258448c8ba1112a))) (q (q (ReplayFast.packedGroup 6 0x1e044ac8b45165a282429c854f083e258448983a509023e2479c895717de221c5d0800b0d1a1e6c161894b14261c7c78681a705e6006401189f11fa22e040da867b0fd2003a011c78112b22cb429c82c31296284c34080f306de2d148488f3912c2244c4ab8bef110e1a340118a0b001e36dc44e81690766281c13482610c41008e16181b51945008616e83e700a2381c14d401b801200144e1801500162cb40008a09141e14e43ea8acb159227c41d08783058a2564455894b168a2e848208a13034e071478640198bfe02e4327400f90562a440528136801701b4004800b006e00144e18b2d0f361e044ac895712322d145d080590a72003c5088ecd1f9e153c3378c690366109c7e88d8b00361cd2006cb81221622aa005c06d001200543c180050012270c00589bb07a627c41628f17165a00044ac84931155002e0048005002a1f5459687b30002002c3c1895912be2b740068dad00324c4449d807d0e6e4fac45585390e623e8451940198f0621e44ac93eb115500363ea86ba8017002400289c3002a1f5459680011e2e002c314931112760f3439b800d1b5a45844ef8a3319b2257c51e8018801b00140059311079a1f5449d86291e2e00244e18015165a000457585170f06256448c8b45003214e4007800d1155006629389de8017002400289c3165a1ecc00088791e2e00543c1895912ae24645a2800b001e2524006c47f05860b247dc8498801728d403489de801301b4004801905aa2f843be800500120064006800b05aa2cb44ac8b4500b214e42a8854f00be107c0108d370d0604b4a6189470266046a006c77d12c2244c4ab8bef12b222645a28059000200143d9887900120064005831509222cb40068551007e27c2005c2d5000a124400083b907ce012c81f8bb300ba002c21180fb0542169c19c4019800a00243468b2d00461c7c34080590a7200641b381490efa25644af88991286003404d8c0b083e0c6478684a7039a2f8404b82c122b611cc1fe84170b7a170c45585f70082045c01a809f0e6e403c7714019800a2cb402c85390012008c38f849100321df44ac8899141e302c20f8319094e480c5054019800a2cb402c85390012008c38f84910d020ba41b783b905ae03cc00c87a714f618e410d803b0f02071c62386f1098612e44ac803d00be129c01788990406047c0638071104620e486840238efa008c0028b2d00b225645098539019a276a011c005165a016429c800907720b5c53d8781188e257c02f8add21de07342bb402185b234ec58c400d800a00242488a0e8013008c0028021001a35c43d48008801b00a402c8005165a14e40108023001a1df44ac8b450aa22584489895717de226401983150b9600e401fc85714160214327837504962f7a01cc53912b22d142a889611226255c5f789f70bf2303c125816d014e262a014c00d141d008e5088023000a2cb40008a090a720f3c4ed40239422008400283b905ae1e9c10d8b2d00b214e489c89db140e1df4605809b12b2255c02f8919168a221c877830d034e0cec01181ff00f2226c3e8803b079a19bc2338d8b0b0a01ec047898d06420b34014402385ae0ee402c800d141e0014596809b00be0c3419d877d12c2244c1d2895717de257c56e853913b6020442b8a0b018e193c0d681270ae634e2010c023006600040028a1114262cb4504877d028619c44f88739004100ce16a800500020ee41f3804b02c1008e0118a10805327e401c4023800a2cb402c8023142614e40144023942627c40028b2d00b214e43be895923ce069c5a28adb21dd003600287d518a60032010c53912b2255c0848919168a22ac30e8021193a0b4c01f8551034e54944c6400d800a0c7437d87d50c922cb40008c5f001a27c401981130e6e013c5198a610a721df44ac895f1262250c56e8f17021222ac36c876515ee008c60582d305a212bc23a8eea809f1cdc5968a090a721df44ac895f12ae24645a289311286187403987651426450c7ef8c6b230e0b4c21384ad043100ce5088005165a016429c87d518be00344f88a13005312a44ed400d863a2cb41dc82d71b9a09cc0cc8e0119820fac0cb820e800b01b4002800d018a2864000802914f22c9401b813f00661cdc50789c301c2013c4f883c320a609ec22b40338e3e2c9409f86810de61bc41388dd88053001400680c5143200045048a0f14221cfc6a68029006e270c59d84370efa257c56e8bb512ae2ce433786090c0e1ee405e831b05260b145f4402982fa05ec951400580da1df4014800d14322124062895912be255c4988add1672283c5098025277e2e0c7ca90ad0cee2bdc55a8293009e17dc30484511e86559c4f8803325f622b418a885f1a6e1a6c00240298efa3c5c0068a19109200044ac895f12ae24644988add167228245098a11028600a40298f9515ea461c85d88c10d720dbc0c5825d09a5014e5078849142628444f882490efa25644ab893116722bd4718903d0f720dec11b8a911f5e450a027c1fb02fa2dda012d1cf1431006e027880c801f14e4848400d80da0094029800f003600343408d372af9003600680a30036014c2c7807714323acc42495650efe2cec033895e80ef006c051800f001a163c012807f069e2864424807680ff11640ab872908822c6203bc77f1676257c50980678bee2b747138af68037) (ReplayFast.packedGroup 6 0x8429f85f922462f5402485bd080e19ec07e402193c24dcc0ac40198046001c009803b008201a404b877f12b2255c5b8889917de01946ab879d0df6017400c8681026a094435484df004101960038b2d00020192034c04b0082004c596877f12b2255c4b08b7111322fbc489879d0df6283c3d0803f28ba01a4505885717aa021c04c8feb221901a600386810b2e1f5c0e8821b03da02c40e38b190b02120c355405d800e1e7437d87b305aa0d4c0a6803710f2001c59687a128ba215c1d085bd11d20c2a02dc0070106168c800405792ae2fbc387801a8077001c0098b2d06ba1dfc4ac8b4516e258240e6888903d21e7437d803b0d5d013e4ab8bef12b22dc489280668083582c3bf401980262cb43bf895916e225844898957110e257c56e89f1141e40a44ed8a130032281a01dc41f201a282201cc00718ba017448240378836001a01ac9d9012627ea00cc2cb0031004e009802280631a9c5d44013943200c44348012806300c4019c1ab142500c601c80158d020052016c14d00290086a3587fd088d005669b80068023001c0078c5c80130ba4003c06d0012048c00389c3165a008c4ed877f058600fc4ac803316e20eb4406801100f62822008c0230012276c091877f12b224c400389c31f8a257c56e8b71075a00cc01f880910d6008450989f10082005400840218e721bfc8de805b114a08e2008c0071386008c00481230efe25645b883ad12ae221c4af8add1742276c1618033165a2e0401f80410d1a282c29f8091012a281c4d4803b0022263200ac0150c52044200ac04b0099002603680071386005402080230efe25647e2806113e1001e0368a19000e048c00486491386008c01089db0e7e2824016877f0586005c50f803500f100b609189db0e7e05ac04e808e8043001c0918023138600244ed809d02ed001e50c8023002a001c18a89c3005a1dfc4e180090c922cf44ac8fc516e22d14010868d1416282403f93bd010100b63bf80070012255c59c83150c921cfc3db85f71afa2cf44ac8b71075a255c59c895f15ba250c7e28a09131a38d404280890061001e01189c3000e1d6c00a80410d1a0024324807f02ed001e00380150082002403e800900ae05da003c01500820024027858718aa01a40518007255e00b40ae803680d300242c38c55002a0104027807d0efe4abc4ab802d1672057404f8037811a25da004c06d0046286401b800913861dfc4ac895716e22ce41d68b8d141e38d4304809b001747344ed4009814a2864005802303ee00dc3c0895900d20dbc4e183150012283a005ca19004600dc3c0895900d20dbc4e18037141e1e044ac8b71075a38d400540078ba204f48f0920f000d02960528a19141600dc3c0895716722f4450740a59432008c05980370efe2564a6b82dd0efe255c59c895f15ba1cfc3dc8b3b079a17dc7e08338814702347ae409fa81a3d7204ec77f084225644ab8b711672221c04291cd17822a4204dd0ad076102560ee895912ae005c45588870e8203741914091a142038c3c1407f8efe25645b88e35007e0eb44ab8b3912be2b743fd894311322e840d5873f167a10843db815310162024408880d11462a4441c88c910b247340ef829300fe1c1c35c81bb0ee219e417b84b321a102064ab8b3912b22dc41d6895f15ba250c04280318e7e1edc0a988a301020f741499551006100ee161803a80f31dfc4ac8b71075a255c59c895f128601e2047cb3d0e7e2cec0a9877f12b22dc41d689571672257c56e8943205638d404783d90322125403c408f810a0202044c53919ad02161d6902b1c6a202a040c1531146240c06183dc80ff1cfc59e8b3b0c260f743a381db0062209c23b86bc80f31cfc8e6807880fb166c0904061a3fe015201dc811101a202c42c803b037601843f6403b83c22294191809501cd006602d81290031002e3c089571672257c4a1873f167a002c26583d900f10026004873f2a0600243bf873f167a25644af895716762dc44a18add1672182430383ad1c6a132c01d8be880171e044ab8b39215a257c56e89430e7e343c26595030c12002c4058be911720a4c28e407b9f1200f203cc80b0fd6033c3b54077948627a451289b703621e0a039c3e52259015e02b8a0a80df0324505406996e2535401140198f3a0064385404da47e07fc57581d100a50006000804c80ab000402a40678002057a02ec0012585016600085b280a7000408640518002462a027c00101a1012e00080b6808301045084047a222303c7738bd4807720341448293117600ea020cd21004500fe38a8d12807b14e4006403b9f06147201cc001150500c6018828901390086010806c806b0ebc03783aa804300845044033875e2dd2010ca111386005401080238002285a010c77d12b2278c337877d12b22dc47e5891916e64dc44048f651e3a0b2484482ef235d006e06d8a56801f011c0c99210801714a405f4009a436032a002c5391c7d00060368009000a270c00a800b0d1a2cb4000801b0f0225644af8957168a2e8444c894315ba282429c931721223e242a7841f001e276c0118a130e3e1a0478686a9034e00cc17983a1004227c418c8fd10746129c5c0867b156248b43f4900f0bfe039a019c00b00530b045f0402392961ce457b82c7201e0ffc3f28eeb03b21b52007c001001200144e180150036)) (q (ReplayFast.packedGroup 6 0x30ec0038009001e0004ae193b712b2226400580050dfe1c5438b8b750006003c504400b801e002400093b72b862cb438b89a91432001c4ac8b4512ae2ce45b88b8d0022282c9de86170a6e002c1e5401193be28b439f801680034954006800100c2286400380a0800349540188000801f002492a80070002023c02d95c3012e1bfc03b8083255d002692a86fb000e003402e8041011a013c0488085012601c4357805f083e10eca35877d00fe25644af9183168a2b74156945b0aa5001e00680012c1e001c004800f007d002600680012c1e1bec003800900721c5437f800f2b861dfc4ac889916ea09a450485390005003e00680112c1d00262c9805d165a05e40b7817500d2021402988f700d61d8c06b808b048615f4357841100fd001e017803a800300040038009001e001400995c3276e344c4ac8b7111321e8438a86ff0e2e2824001c0c7188e04ac013880d11a620940018056802701f400780010efa30ec4ac895712c21db45b8889917de244c009400f8012001c0008b2d1432003c9db80211411003e596963f001a0104027809300e50026000804b001a002450c877d12ae258459c8913141e30ec00780450ec2487a007cc3b0002001c024800d00960024b1f809d003a00645d6800e803300ac21d8441003e036404b908d00f601fa007c001001a012c0048a1917360f34b1f801d013a1bec0528025013201248728115066e12dc055400987ce0fec88b80791a11001e000800d0052001cae1878112ae002400c805b005a26cc00789e4805b016c04b878112ae2fbc4ac889916e20194006805d0f3a1e8437d83a103f202240214019801a000401480072b861e044ab800912c2244c5f7895911322dc45078013801a0dbc033879d17aa011c3d085f90a7e049441f82690b7a13543f9400996722cb40098a192b8a2e3401e94df00a2237402c400780520194000800d00ba0234037808700d200640c04001812a001cae18001005a00341b787811a2628245ba89590a7209a45a285510a9e04ac26d8008800f0254026800d00ba012401b8f450146001c50c83cd012e018c20183a110924772016c04d012a00b4ae18b2d143200043bf895912be255c5a2894315ba2ce45c689db18b2344c1348a09141e3164006836f0e7e26a4265831f2c06002204ac04d00fb0034008c05d18b60252000c04d001a0234032805b0002004487595c3012e05fc04d8d130df601f2026c04b001a58fc0268be4801f28fc4268a20800f003c00340a59632001a051c1fd000d027e1018006813b084400340018002001a04dc5ed000d02660a68006812b0f7c003409383d2001a048c0ff000d023e1db8006811b2224003408b9162001a044c2d9000d021e2058006810b4bac0034083826a001a040c34b000d01fe86d800680fb2dec003407b9aae001a03cc453000d01ce1b380068013002485f4071a40a001a037d423000d01ae9c1800680d345fc00340658106001a031c30b000d017616b800680af00240384053839e001a027c1cd000d01261a9800680830d74003403fab86344a01ec00705ae1a040f89321151d00e600380831dfa4abc2229338806b35640034031800e00340b78210805b00b4003402f800e0d4c16b92111e8a02cc03980308053001c62d8904804301bc5074013800e020c2d1855f02fe060421a802f2706070c0c68102801b001c0068013069e01d416a80230036488c1d08be125fe284a009c007001a0084014833b0036570c0118a0905aa316461d801307421bfc0e781c7105a204c3908a128053003401080392b8500860118007003622240e68a090027001c0098b2d001a0cec62c877d074225641898b450cc100760e980068037583c01140198efa255c5f7801b12b22dc43bd891912be2b7402b804f0cde279451f82570c1d0036011800d0efe004c596803f12b22dc402080490a721e84623945d131a1e74035806304d22034014803c801b001c010877f12b22dc45a28041006a004c3d9800d10f201242a7945d0f3a107c34086fb0d5e0074354400d8042004c596803f0efe256444c8b710082006402485390f4234c43ce82690076276c4f89029205e0b2c40688c9001a000c623403b800e297404b81fc8043010401a8013165a1ecc01d802110f21e044ac8b4516e222640248c470a9e1e84815945d131a1e740358063083e1bec13487f3101a0c6441f803d094e3fb41bc808a8043001c00980190c52163c6ff80210081012601a8a088077001c020803500261ecc07f803b10f21dfc4ac8b4516e2012450589f11352276c16580948093001c59682d506a628243d083a10fe900ee0038041003216a400986291bfe00863bf895916e2008201ac01900821dfc4ac8b710bc65174590800680432f84a2e40198046001c0098b2d0082283c010878112b22dc43ce945d0df61a0400c81cd0d5e107c8d48a08803301040098b2d141e0064010878112b22dc4a2e86810f3a1bec4ab888712be2b7402589a9006a35c43eb89db0e6e07445d183cd00a500d63c0898d12c2244c4ab8bef141628241258cc28043001c02080210efe344c4ac86fb16e25174340877922b607e400e83468043001c020877f12b22dc4010943528b900860038013165a00645b888990f3a1e8437d826910ba07cc3c0895712c2221c5f78913006a40a438a83a51016) (ReplayFast.packedGroup 2 0x1b40118003001a0014596801b0002017400393fb12b22d1462d809f00be42dc5044007800a006c030800c80070034002800300aa000403a800d003601743bc808107de027a002c023000e000450c800500e9001e00180330006513c6894005803600540194003803600d400640018046)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466244 : (runProg 6 (evenMask 217) (s2466244,get4 s2466244 0) p2466244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h110 h115 h120 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u56 := (R (R (R Z4098 u32 32) u96 96) u120 120)
  have good : Claims4 f s2466244 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z962,Z4087,Z962,Z962⟩,(R u1 Z1647 1),Z2387⟩,⟨⟨Z460,Z3568,Z460,Z460⟩,Z1105,Z1827,(R u121 Z2519 121)⟩,⟨⟨Z596,Z3750,Z596,Z596⟩,Z1301,(R u7 Z1976 7),(R u56 Z2756 56)⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z3885,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,(R Z1453 u61 61),(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3410,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z994,Z4105,Z994,Z994⟩,Z1695,Z2410⟩,⟨⟨Z493,Z3603,Z493,Z493⟩,(R u71 Z1148 71),Z1849,Z2579⟩,⟨⟨(R u6 Z635 6),Z3783,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1345 u59 59),(R u56 Z2019 56),Z2785⟩,⟨⟨(R u65 Z835 65),Z4031,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1481,Z2263,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3454,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,Z4125,Z1034,Z1034⟩,Z1731,Z2430⟩,⟨⟨(R Z524 u67 67),Z3653,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1216,Z1889,Z2687⟩,⟨⟨Z686,Z3828,Z686,Z686⟩,Z1379,(R u57 Z2078 57),(R u56 (R u51 Z2812 51) 56)⟩,⟨⟨Z875,Z4049,Z875,Z875⟩,Z1526,(R (R Z2300 u46 46) u61 61),Z3245⟩⟩,⟨⟨⟨Z424,Z3508,Z424,Z424⟩,⟨(R u6 Z1071 6),Z4148,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1768 u3 3),(R u110 Z2472 110)⟩,⟨⟨Z563,Z3707,Z563,Z563⟩,(R u121 Z1258 121),(R u110 (R u70 Z1940 70) 110),Z2729⟩,⟨⟨(R u71 Z726 71),Z3863,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1417,Z2170,(R u56 Z2862 56)⟩,⟨⟨(R u51 Z913 51),Z4067,(R u51 Z913 51),(R u51 Z913 51)⟩,(R Z1559 u32 32),(R u110 Z2367 110),(R (R Z3315 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z976 u52 52),(R (R Z4091 u32 32) u96 96),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1655 1),Z2392⟩,⟨⟨(R Z469 u66 66),Z3574,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u7 Z1118 7),Z1833,(R u121 Z2532 121)⟩,⟨⟨Z610,Z3757,Z610,Z610⟩,Z1312,(R u71 Z1991 71),Z2760⟩,⟨⟨(R u1 Z798 1),Z4017,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1457,Z2251,Z3096⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3422,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z4111,Z999,Z999⟩,Z1704,Z2414⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,(R u71 Z1155 71),Z1858,(R Z2588 u122 122)⟩,⟨⟨(R u6 Z647 6),Z3789,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1349,(R u56 Z2028 56),Z2796⟩,⟨⟨Z847,(R (R Z4035 u32 32) u96 96),Z847,Z847⟩,Z1490,Z2267,(R u110 Z3198 110)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3470,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z4131,Z1041,Z1041⟩,(R Z1742 u66 66),Z2435⟩,⟨⟨Z528,Z3661,Z528,Z528⟩,(R u57 Z1226 57),(R Z1900 u69 69),(R (R Z2694 u115 115) u120 120)⟩,⟨⟨(R u7 Z697 7),Z3833,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1389,Z2086,(R u51 Z2817 51)⟩,⟨⟨Z882,Z4053,Z882,Z882⟩,(R Z1531 u96 96),(R u110 Z2311 110),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z433,Z3515,Z433,Z433⟩,⟨(R u6 Z1077 6),Z4159,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1783,(R u110 Z2477 110)⟩,⟨⟨Z571,Z3713,Z571,Z571⟩,Z1269,(R u70 Z1947 70),Z2738⟩,⟨⟨(R u71 Z732 71),Z3873,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1424 u96 96),(R (R Z2191 u44 44) u59 59),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z926,Z4072,Z926,Z926⟩,Z1575,(R u110 Z2372 110),Z3319⟩⟩⟩,⟨⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z984,(R (R Z4095 u32 32) u96 96),Z984,Z984⟩,(R u65 Z1670 65),Z2396⟩,⟨⟨Z477,Z3579,Z477,Z477⟩,(R u7 Z1126 7),Z1839,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z619,Z3761,Z619,Z619⟩,(R Z1320 u122 122),(R u71 Z1999 71),(R u56 Z2765 56)⟩,⟨⟨Z814,Z4021,Z814,Z814⟩,Z1466,Z2255,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3430,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z4115,Z1003,Z1003⟩,(R Z1715 u2 2),Z2419⟩,⟨⟨Z507,Z3633,Z507,Z507⟩,Z1164,(R Z1874 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3803,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1370 u123 123),(R (R Z2060 u72 72) u120 120),(R Z2802 u120 120)⟩,⟨⟨Z856,Z4039,Z856,Z856⟩,(R Z1502 u32 32),Z2271,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3486,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1051 u69 69),Z4137,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1746,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨(R Z552 u44 44),Z3668,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 Z1234 57),(R u6 Z1909 6),(R (R Z2698 u115 115) u120 120)⟩,⟨⟨(R u7 Z704 7),Z3840,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1403,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u51 Z2823 51)⟩,⟨⟨(R Z892 u66 66),Z4058,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1546,(R u110 Z2358 110),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3524,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1091 70),Z4166,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1798 u67 67) u115 115),(R u57 Z2493 57)⟩,⟨⟨Z577,Z3719,Z577,Z577⟩,Z1286,Z1958,(R Z2747 u125 125)⟩,⟨⟨Z746,Z3877,Z746,Z746⟩,Z1429,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨⟨(R (R Z948 u67 67) u115 115),(R (R Z4077 u32 32) u96 96),(R (R Z948 u67 67) u115 115),(R (R Z948 u67 67) u115 115)⟩,(R Z1581 u96 96),(R u110 Z2378 110),Z3325⟩⟩⟩,⟨⟨⟨⟨Z187,Z3385,Z187,Z187⟩,⟨Z990,(R (R Z4101 u32 32) u96 96),Z990,Z990⟩,(R u65 Z1682 65),Z2404⟩,⟨⟨Z484,Z3596,Z484,Z484⟩,(R u71 Z1139 71),Z1845,Z2568⟩,⟨⟨(R Z628 u69 69),Z3776,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1327,(R u71 Z2004 71),Z2770⟩,⟨⟨(R u65 Z828 65),Z4025,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1477 u125 125),Z2259,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3441,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1025 u5 5),Z4121,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,Z2424⟩,⟨⟨Z516,Z3644,Z516,Z516⟩,Z1190,Z1881,(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3816,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R Z1374 u123 123),(R u57 Z2070 57),(R u56 (R u51 Z2807 51) 56)⟩,⟨⟨(R Z866 u2 2),Z4045,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1514,Z2276,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3495,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1057,Z4142,Z1057,Z1057⟩,(R u51 Z1752 51),(R u110 Z2463 110)⟩,⟨⟨Z557,Z3691,Z557,Z557⟩,(R u121 Z1251 121),(R u6 Z1921 6),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),Z3859,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1410,(R u110 Z2154 110),(R (R Z2853 u115 115) u120 120)⟩,⟨⟨(R u51 Z902 51),Z4063,(R u51 Z902 51),(R u51 Z902 51)⟩,Z1552,(R u110 Z2362 110),Z3302⟩⟩,⟨⟨⟨Z451,Z3546,Z451,Z451⟩,(R u70 Z1099 70),(R (R Z1820 u44 44) u52 52),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨Z584,Z3733,Z584,Z584⟩,(R Z1294 u58 58),(R u7 Z1968 7),(R Z2752 u125 125)⟩,⟨⟨Z772,Z3881,Z772,Z772⟩,Z1434,Z2214,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z952,Z4081,Z952,Z952⟩,(R Z1585 u96 96),Z2383,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z963,Z4088,Z963,Z963⟩,(R u1 Z1649 1),Z2388⟩,⟨⟨Z463,Z3569,Z463,Z463⟩,Z1110,Z1828,(R u121 Z2522 121)⟩,⟨⟨Z599,Z3752,Z599,Z599⟩,Z1303,(R u7 Z1977 7),(R u56 Z2757 56)⟩,⟨⟨(R (R Z791 u72 72) u96 96),Z3886,(R (R Z791 u72 72) u96 96),(R (R Z791 u72 72) u96 96)⟩,(R Z1454 u61 61),(R Z2221 u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3412,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z995,Z4106,Z995,Z995⟩,Z1696,Z2411⟩,⟨⟨(R Z495 u3 3),Z3608,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u71 Z1150 71),Z1850,Z2580⟩,⟨⟨(R u6 Z638 6),Z3784,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1346 u59 59),Z2022,Z2786⟩,⟨⟨(R u65 Z837 65),Z4032,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1486,Z2264,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3456,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,Z1733,Z2431⟩,⟨⟨(R Z525 u67 67),Z3654,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1220 57),Z1890,Z2688⟩,⟨⟨(R u7 Z691 7),Z3829,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,(R u57 Z2080 57),(R u56 (R u51 Z2813 51) 56)⟩,⟨⟨Z876,(R (R Z4050 u32 32) u96 96),Z876,Z876⟩,(R Z1528 u96 96),(R (R Z2301 u46 46) u61 61),Z3246⟩⟩,⟨⟨⟨Z425,Z3509,Z425,Z425⟩,⟨(R u6 Z1073 6),Z4150,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1773,(R u110 Z2473 110)⟩,⟨⟨Z567,Z3708,Z567,Z567⟩,(R u121 Z1260 121),(R u70 Z1941 70),Z2730⟩,⟨⟨(R u71 Z727 71),Z3864,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1421,Z2181,(R u56 Z2863 56)⟩,⟨⟨(R u51 Z916 51),Z4068,(R u51 Z916 51),(R u51 Z916 51)⟩,Z1571,(R u110 Z2368 110),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,(R (R Z4092 u32 32) u96 96),Z979,Z979⟩,(R u1 Z1656 1),Z2393⟩,⟨⟨(R Z472 u66 66),Z3575,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u7 Z1120 7),Z1834,(R Z2537 u115 115)⟩,⟨⟨Z612,Z3758,Z612,Z612⟩,(R Z1317 u122 122),(R u71 Z1993 71),Z2761⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1460,Z2252,Z3097⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3424,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z4112,Z1000,Z1000⟩,Z1705,Z2415⟩,⟨⟨Z503,Z3620,Z503,Z503⟩,(R u71 Z1156 71),Z1860,(R Z2589 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3791,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1351,(R Z2033 u8 8),Z2797⟩,⟨⟨Z849,Z4036,Z849,Z849⟩,Z1491,Z2268,Z3199⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3471,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1043,Z4132,Z1043,Z1043⟩,(R Z1743 u66 66),Z2444⟩,⟨⟨Z529,Z3663,Z529,Z529⟩,(R u57 Z1229 57),(R Z1901 u69 69),(R (R Z2695 u115 115) u120 120)⟩,⟨⟨(R u7 Z700 7),Z3835,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1390,Z2117,(R u51 Z2818 51)⟩,⟨⟨Z884,Z4054,Z884,Z884⟩,(R Z1533 u96 96),(R (R Z2328 u105 105) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z434,Z3517,Z434,Z434⟩,⟨Z1079,Z4160,Z1079,Z1079⟩,(R (R Z1795 u67 67) u115 115),Z2486⟩,⟨⟨Z574,Z3715,Z574,Z574⟩,Z1271,(R u110 (R u70 Z1949 70) 110),Z2739⟩,⟨⟨Z735,Z3874,Z735,Z735⟩,(R Z1426 u96 96),(R (R Z2193 u44 44) u59 59),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z929,Z4074,Z929,Z929⟩,Z1576,(R u110 Z2374 110),Z3320⟩⟩⟩,⟨⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z985,(R (R Z4097 u32 32) u96 96),Z985,Z985⟩,(R u65 Z1673 65),Z2398⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,(R u7 Z1127 7),Z1840,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z622,Z3762,Z622,Z622⟩,(R Z1321 u122 122),(R u71 Z2000 71),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z821 65),Z4022,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1468,Z2256,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3434,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1004,Z4116,Z1004,Z1004⟩,(R Z1716 u2 2),Z2420⟩,⟨⟨Z510,Z3635,Z510,Z510⟩,(R u56 Z1170 56),(R Z1875 u5 5),(R u51 Z2606 51)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3805,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R Z1371 u123 123),(R (R Z2061 u72 72) u120 120),(R Z2803 u120 120)⟩,⟨⟨Z858,Z4040,Z858,Z858⟩,(R Z1505 u32 32),Z2272,Z3211⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3488,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1053 u69 69),Z4138,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1748,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3670,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 Z1235 57),(R u6 Z1912 6),Z2700⟩,⟨⟨(R u7 Z706 7),Z3841,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1404,(R (R Z2141 u44 44) u58 58),(R u51 Z2824 51)⟩,⟨⟨(R Z894 u66 66),Z4060,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1547,(R u110 Z2359 110),Z3291⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3525,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1093 70),Z4167,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1799,(R u57 Z2496 57)⟩,⟨⟨Z578,Z3721,Z578,Z578⟩,(R Z1291 u58 58),(R u7 Z1962 7),(R Z2748 u125 125)⟩,⟨⟨Z752,Z3878,Z752,Z752⟩,Z1430,Z2201,(R u57 Z2928 57)⟩,⟨⟨(R (R Z949 u67 67) u115 115),Z4078,(R (R Z949 u67 67) u115 115),(R (R Z949 u67 67) u115 115)⟩,(R Z1582 u96 96),(R u110 Z2379 110),Z3327⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3386,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z991,Z4102,Z991,Z991⟩,(R u65 Z1685 65),Z2406⟩,⟨⟨Z486,Z3598,Z486,Z486⟩,(R u71 Z1142 71),Z1846,Z2570⟩,⟨⟨(R Z630 u69 69),Z3778,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1333,Z2005,Z2771⟩,⟨⟨(R u65 Z830 65),Z4027,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1478 u125 125),Z2260,Z3158⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3443,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R Z1027 u5 5),Z4122,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2425⟩,⟨⟨Z519,Z3645,Z519,Z519⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),Z1883,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z676 70),Z3823,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1375,(R u57 Z2072 57),(R u56 Z2808 56)⟩,⟨⟨(R Z868 u2 2),Z4046,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1516,Z2294,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3500,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1060 6),Z4144,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u51 Z1754 51),(R u110 Z2464 110)⟩,⟨⟨Z559,Z3696,Z559,Z559⟩,(R u121 Z1252 121),(R u6 Z1924 6),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),Z3860,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1411,(R u110 Z2156 110),(R (R Z2854 u115 115) u120 120)⟩,⟨⟨(R u51 Z905 51),(R (R Z4064 u32 32) u96 96),(R u51 Z905 51),(R u51 Z905 51)⟩,Z1553,(R u110 Z2363 110),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨Z454,Z3563,Z454,Z454⟩,(R u70 Z1100 70),(R (R Z1823 u44 44) u52 52),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨Z586,Z3735,Z586,Z586⟩,(R Z1295 u58 58),(R u7 Z1971 7),Z2753⟩,⟨⟨Z778,Z3882,Z778,Z778⟩,Z1439,(R (R Z2217 u105 105) u123 123),Z3052⟩,⟨⟨Z954,Z4082,Z954,Z954⟩,Z1586,Z2384,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z973 u52 52),Z4089,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1650 1),Z2389⟩,⟨⟨Z466,Z3570,Z466,Z466⟩,(R u7 Z1113 7),Z1829,(R u121 Z2523 121)⟩,⟨⟨(R Z601 u5 5),Z3754,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1307,(R u7 Z1978 7),Z2758⟩,⟨⟨Z792,Z4015,Z792,Z792⟩,Z1455,(R (R Z2222 u105 105) u123 123),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3415,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z997,Z4108,Z997,Z997⟩,Z1698,Z2412⟩,⟨⟨(R Z496 u3 3),Z3610,(R Z496 u3 3),(R Z496 u3 3)⟩,(R u71 Z1152 71),Z1851,Z2583⟩,⟨⟨(R u6 Z641 6),Z3786,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1347 u59 59),(R u56 Z2023 56),Z2787⟩,⟨⟨Z840,Z4033,Z840,Z840⟩,Z1487,Z2265,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3463,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,Z4129,Z1037,Z1037⟩,Z1736,Z2432⟩,⟨⟨(R Z526 u67 67),Z3656,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1223 57),Z1892,Z2689⟩,⟨⟨(R u7 Z694 7),Z3830,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1384,(R u57 Z2081 57),(R u56 Z2814 56)⟩,⟨⟨Z878,Z4051,Z878,Z878⟩,(R Z1529 u96 96),(R u110 Z2304 110),Z3247⟩⟩,⟨⟨⟨Z428,Z3510,Z428,Z428⟩,⟨(R u6 Z1074 6),Z4151,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1774,(R u110 Z2475 110)⟩,⟨⟨Z568,Z3710,Z568,Z568⟩,(R u121 Z1261 121),(R u70 Z1944 70),Z2732⟩,⟨⟨(R u71 Z729 71),Z3866,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1422 u96 96),Z2185,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z919 u3 3),Z4069,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1572,(R u110 Z2369 110),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z980,(R (R Z4093 u32 32) u96 96),Z980,Z980⟩,(R u1 Z1659 1),Z2394⟩,⟨⟨(R Z473 u66 66),Z3577,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u7 Z1122 7),Z1835,Z2541⟩,⟨⟨Z616,Z3759,Z616,Z616⟩,(R Z1318 u122 122),(R u71 Z1994 71),Z2762⟩,⟨⟨(R u1 Z806 1),(R (R Z4019 u32 32) u96 96),(R u1 Z806 1),(R u1 Z806 1)⟩,Z1462,Z2253,Z3098⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3425,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1001,Z4113,Z1001,Z1001⟩,Z1707,Z2416⟩,⟨⟨Z504,Z3629,Z504,Z504⟩,Z1158,Z1866,(R Z2591 u122 122)⟩,⟨⟨(R Z656 u46 46),Z3792,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1354,Z2038,(R Z2800 u120 120)⟩,⟨⟨Z852,Z4037,Z852,Z852⟩,Z1499,Z2269,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3472,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1045,Z4133,Z1045,Z1045⟩,(R Z1744 u66 66),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z550 u44 44),Z3665,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1231 57),(R Z1902 u69 69),(R (R Z2696 u115 115) u120 120)⟩,⟨⟨(R u7 Z701 7),Z3837,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1391,Z2126,(R u51 Z2819 51)⟩,⟨⟨Z886,Z4055,Z886,Z886⟩,Z1534,(R u110 Z2356 110),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z437,Z3519,Z437,Z437⟩,⟨(R u70 Z1086 70),Z4161,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1796 u67 67) u115 115),Z2488⟩,⟨⟨Z575,Z3716,Z575,Z575⟩,Z1272,(R u70 Z1950 70),Z2742⟩,⟨⟨Z739,Z3875,Z739,Z739⟩,(R Z1427 u96 96),(R (R Z2194 u44 44) u59 59),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z935,Z4075,Z935,Z935⟩,Z1578,(R u110 Z2376 110),Z3321⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3382,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z986,(R (R Z4099 u32 32) u96 96),Z986,Z986⟩,(R u65 Z1676 65),Z2399⟩,⟨⟨Z480,Z3591,Z480,Z480⟩,(R u7 Z1129 7),Z1841,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z625,Z3763,Z625,Z625⟩,Z1322,(R u71 Z2002 71),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z824 65),Z4023,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1471,Z2257,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3437,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1013,Z4118,Z1013,Z1013⟩,Z1721,Z2421⟩,⟨⟨Z512,Z3639,Z512,Z512⟩,(R u56 Z1176 56),(R Z1876 u5 5),(R u51 Z2610 51)⟩,⟨⟨(R u70 Z670 70),Z3806,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1372 u123 123),(R (R Z2063 u72 72) u120 120),(R Z2805 u120 120)⟩,⟨⟨Z860,Z4041,Z860,Z860⟩,Z1512,Z2274,Z3231⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3489,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1055 u69 69),Z4139,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u51 Z1749 51),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z555,Z3689,Z555,Z555⟩,(R u121 Z1246 121),(R u6 Z1915 6),Z2706⟩,⟨⟨Z709,Z3854,Z709,Z709⟩,Z1405,(R (R Z2142 u46 46) u58 58),Z2846⟩,⟨⟨(R Z895 u66 66),Z4061,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1549,(R u110 Z2360 110),Z3293⟩⟩,⟨⟨⟨Z448,Z3534,Z448,Z448⟩,(R u70 Z1095 70),Z1800,(R u57 Z2497 57)⟩,⟨⟨Z579,Z3722,Z579,Z579⟩,(R Z1292 u58 58),(R u7 Z1965 7),(R Z2750 u125 125)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3879,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1431,Z2203,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R (R Z950 u67 67) u115 115),Z4079,(R (R Z950 u67 67) u115 115),(R (R Z950 u67 67) u115 115)⟩,(R Z1583 u96 96),(R u110 Z2381 110),Z3328⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3388,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z992,Z4103,Z992,Z992⟩,(R Z1687 u105 105),Z2408⟩,⟨⟨Z487,Z3599,Z487,Z487⟩,(R u71 Z1144 71),Z1847,Z2571⟩,⟨⟨(R Z631 u69 69),Z3780,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1339,Z2011,Z2778⟩,⟨⟨(R u65 Z832 65),Z4029,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1479 u125 125),Z2261,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z368,Z3445,Z368,Z368⟩,⟨Z1031,Z4123,Z1031,Z1031⟩,Z1727,Z2427⟩,⟨⟨(R Z521 u67 67),Z3651,(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),Z1884,(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3826,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1377,(R u57 Z2074 57),(R u56 Z2809 56)⟩,⟨⟨Z872,Z4047,Z872,Z872⟩,Z1517,(R (R Z2297 u46 46) u61 61),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3501,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u6 Z1063 6),Z4145,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u51 Z1760 51),(R u110 Z2465 110)⟩,⟨⟨Z561,Z3697,Z561,Z561⟩,(R u121 Z1255 121),(R u70 Z1935 70),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z721 71),Z3861,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1415,(R u110 Z2161 110),(R (R Z2855 u115 115) u120 120)⟩,⟨⟨(R u51 Z907 51),Z4065,(R u51 Z907 51),(R u51 Z907 51)⟩,(R Z1555 u32 32),(R u110 Z2365 110),(R Z3313 u96 96)⟩⟩,⟨⟨⟨Z457,Z3564,Z457,Z457⟩,(R u70 Z1102 70),(R (R Z1824 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨Z590,Z3737,Z590,Z590⟩,Z1297,(R u7 Z1973 7),(R u56 Z2754 56)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z3883,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,(R Z1450 u61 61),(R Z2218 u105 105),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z956,Z4083,Z956,Z956⟩,Z1640,Z2385,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3353,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z975 u52 52),(R (R Z4090 u32 32) u96 96),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1653 1),Z2390⟩,⟨⟨(R Z468 u66 66),Z3572,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u7 Z1116 7),Z1831,(R u121 Z2531 121)⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1309,(R u71 Z1988 71),Z2759⟩,⟨⟨(R u1 Z795 1),Z4016,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1456,Z2250,Z3095⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3417,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,Z4110,Z998,Z998⟩,Z1701,Z2413⟩,⟨⟨(R Z500 u3 3),Z3611,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u71 Z1153 71),Z1852,Z2586⟩,⟨⟨(R u6 Z644 6),Z3787,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1348 u59 59),(R u56 Z2025 56),Z2788⟩,⟨⟨Z845,Z4034,Z845,Z845⟩,Z1488,Z2266,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3469,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,Z4130,Z1039,Z1039⟩,(R Z1741 u66 66),Z2433⟩,⟨⟨Z527,Z3658,Z527,Z527⟩,(R u57 Z1225 57),Z1895,Z2693⟩,⟨⟨(R u7 Z695 7),Z3831,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1385,(R u57 Z2083 57),(R u56 Z2815 56)⟩,⟨⟨Z880,Z4052,Z880,Z880⟩,(R Z1530 u96 96),(R u110 Z2306 110),Z3257⟩⟩,⟨⟨⟨Z431,Z3512,Z431,Z431⟩,⟨(R u6 Z1076 6),Z4152,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1777,(R u110 Z2476 110)⟩,⟨⟨Z570,Z3712,Z570,Z570⟩,Z1263,(R u110 (R u70 Z1946 70) 110),Z2733⟩,⟨⟨(R u71 Z730 71),Z3868,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1423 u96 96),Z2188,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z925,Z4070,Z925,Z925⟩,Z1573,(R u110 Z2371 110),Z3318⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3376,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z981,(R (R Z4094 u32 32) u96 96),Z981,Z981⟩,Z1661,Z2395⟩,⟨⟨Z474,Z3578,Z474,Z474⟩,(R u7 Z1124 7),Z1837,Z2560⟩,⟨⟨Z618,Z3760,Z618,Z618⟩,(R Z1319 u122 122),(R u71 Z1997 71),(R u56 Z2764 56)⟩,⟨⟨(R u1 Z811 1),Z4020,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1465,Z2254,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3427,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1002,Z4114,Z1002,Z1002⟩,Z1710,Z2418⟩,⟨⟨Z506,Z3632,Z506,Z506⟩,Z1163,Z1869,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3801,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1360,Z2042,(R Z2801 u120 120)⟩,⟨⟨Z854,Z4038,Z854,Z854⟩,Z1500,Z2270,(R u110 Z3204 110)⟩⟩,⟨⟨⟨Z391,Z3483,Z391,Z391⟩,⟨Z1048,Z4135,Z1048,Z1048⟩,(R Z1745 u66 66),(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨(R Z551 u44 44),Z3666,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1232 57),Z1905,(R Z2697 u115 115)⟩,⟨⟨(R u7 Z703 7),Z3839,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1395,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2821⟩,⟨⟨Z889,Z4056,Z889,Z889⟩,Z1545,(R u110 Z2357 110),(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z440,Z3521,Z440,Z440⟩,⟨(R u70 Z1089 70),Z4165,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1797 u67 67) u115 115),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z576,Z3718,Z576,Z576⟩,Z1277,(R u110 (R u70 Z1951 70) 110),Z2745⟩,⟨⟨Z743,Z3876,Z743,Z743⟩,Z1428,(R (R Z2195 u44 44) u59 59),(R u57 Z2926 57)⟩,⟨⟨(R (R Z947 u67 67) u115 115),Z4076,(R (R Z947 u67 67) u115 115),(R (R Z947 u67 67) u115 115)⟩,Z1579,(R u110 Z2377 110),Z3323⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3384,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z987,(R (R Z4100 u32 32) u96 96),Z987,Z987⟩,(R u65 Z1679 65),Z2401⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,(R u7 Z1130 7),Z1844,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R Z627 u69 69),Z3775,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1325,(R u71 Z2003 71),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z826 65),Z4024,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1476 u125 125),Z2258,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3439,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1022,Z4120,Z1022,Z1022⟩,Z1722,Z2422⟩,⟨⟨Z513,Z3641,Z513,Z513⟩,(R (R Z1184 u8 8) u32 32),Z1879,(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨(R u70 Z673 70),Z3811,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1373 u123 123),(R u57 Z2067 57),Z2806⟩,⟨⟨Z863,Z4043,Z863,Z863⟩,Z1513,Z2275,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3491,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1056 u69 69),Z4140,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1751,(R u110 Z2462 110)⟩,⟨⟨Z556,Z3690,Z556,Z556⟩,(R u121 Z1249 121),(R u6 Z1918 6),Z2712⟩,⟨⟨(R u71 Z714 71),Z3858,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2847⟩,⟨⟨Z898,Z4062,Z898,Z898⟩,Z1550,(R u110 Z2361 110),Z3296⟩⟩,⟨⟨⟨Z450,Z3545,Z450,Z450⟩,(R u70 Z1097 70),Z1806,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨Z580,Z3724,Z580,Z580⟩,(R Z1293 u58 58),(R u7 Z1967 7),(R Z2751 u125 125)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3880,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1433,Z2205,(R u121 Z2943 121)⟩,⟨⟨Z951,Z4080,Z951,Z951⟩,(R Z1584 u96 96),Z2382,Z3331⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3390,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z993,Z4104,Z993,Z993⟩,Z1693,Z2409⟩,⟨⟨Z490,Z3602,Z490,Z490⟩,(R u71 Z1146 71),Z1848,Z2577⟩,⟨⟨Z633,Z3782,Z633,Z633⟩,(R Z1344 u59 59),(R u56 Z2017 56),Z2784⟩,⟨⟨(R u65 Z834 65),Z4030,(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1480 u125 125),Z2262,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3446,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,Z4124,Z1032,Z1032⟩,Z1730,Z2429⟩,⟨⟨(R Z522 u67 67),Z3652,(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),Z1886,(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3827,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1378,(R u57 Z2076 57),(R u56 (R u51 Z2811 51) 56)⟩,⟨⟨Z873,Z4048,Z873,Z873⟩,Z1525,(R (R Z2299 u46 46) u61 61),(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨Z421,Z3505,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4146,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u51 Z1763 51),Z2471⟩,⟨⟨Z562,Z3699,Z562,Z562⟩,(R u121 Z1257 121),(R u70 Z1938 70),Z2727⟩,⟨⟨(R u71 Z723 71),Z3862,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1416,(R (R Z2167 u105 105) u122 122),(R (R Z2857 u115 115) u120 120)⟩,⟨⟨(R u51 Z911 51),Z4066,(R u51 Z911 51),(R u51 Z911 51)⟩,(R Z1558 u32 32),(R u110 Z2366 110),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨Z459,Z3566,Z459,Z459⟩,(R u70 Z1103 70),(R (R Z1825 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨Z592,Z3739,Z592,Z592⟩,Z1298,(R u7 Z1974 7),(R u56 Z2755 56)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z3884,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,(R Z1451 u61 61),(R (R Z2219 u105 105) u123 123),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z957,Z4085,Z957,Z957⟩,(R u1 Z1644 1),Z2386,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466244 ok2466244)
