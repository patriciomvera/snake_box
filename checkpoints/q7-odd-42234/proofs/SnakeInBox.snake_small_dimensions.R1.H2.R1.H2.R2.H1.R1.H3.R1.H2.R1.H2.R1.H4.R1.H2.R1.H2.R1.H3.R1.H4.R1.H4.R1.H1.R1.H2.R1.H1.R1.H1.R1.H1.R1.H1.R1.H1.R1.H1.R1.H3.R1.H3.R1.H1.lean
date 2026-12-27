import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2448729 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 70927023841377) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 17046683655) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 139103053766861)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 3288703013) (lf 138550545711156) (lf 3288703013) (lf 3288703013)) (lf 13893165251) (lf 1859683)) (node (node (lf 711652314142883974) (lf 3490133) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 14027448523) (lf 131407411962059)) (node (node (lf 2214846487) (lf 1089543) (lf 2214846487) (lf 2214846487)) (lf 11584834534455804051482) (lf 1108007568621060246) (lf 130857723101360))) (node (node (node (lf 1597603) (lf 3547567) (lf 1597603) (lf 1597603)) (node (lf 335911) (lf 14630469649) (lf 335911) (lf 335911)) (lf 7121298999747529801888) (lf 53332690034767)) (node (node (lf 1812111379) (lf 3408183) (lf 1812111379) (lf 1812111379)) (node (lf 8707709976289488486564) (lf 15302393956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12175328519692063703115) (lf 1876069)) (node (node (lf 119309428007061) (lf 3391845) (lf 119309428007061) (lf 119309428007061)) (lf 103915996995733) (lf 14027448525) (lf 68726792429613)) (node (node (lf 12819095703) (lf 589829) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 52233044189267) (lf 2089207))) (node (node (node (lf 1237127) (lf 3277077) (lf 1237127) (lf 1237127)) (node (lf 8560118009301034123428) (lf 102264782405656) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 14967070927)) (node (node (lf 29138736029715) (lf 3359043) (lf 29138736029715) (lf 29138736029715)) (node (lf 11745452199) (lf 128657088397396) (lf 11745452199) (lf 11745452199)) (lf 6241755211) (lf 1062977070778040516)) (node (node (lf 120407194837147) (lf 3178861) (lf 120407194837147) (lf 120407194837147)) (lf 1396149972701069334) (lf 1728707) (lf 16980484269)) (node (node (lf 1335331) (lf 17046683653) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 122610245066907) (lf 2072701))) (node (node (node (lf 1679493) (lf 3211553) (lf 1679493) (lf 1679493)) (node (lf 102815948431523) (lf 119858042454056) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 12987084341976316379168)) (node (node (lf 99516339658901) (lf 3342667) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460909) (lf 136354743648356) (lf 12953460909) (lf 12953460909)) (lf 14832738501) (lf 1925227)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 101716973658265) (lf 121510330671253) (lf 17114718383)) (node (node (lf 15235113123) (lf 589831) (lf 15235113123) (lf 15235113123)) (lf 9298010295745849426076) (lf 68725718605853) (lf 70927023726655)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 125906229469349) (lf 11274616849) (lf 125906229469349) (lf 125906229469349)) (lf 9371810785588751483038) (lf 123709890928797)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 7315365933) (lf 116560715481146) (lf 7315365933) (lf 7315365933)) (lf 1477224663142154308) (lf 6778806307)) (node (node (lf 31338296188951) (lf 3440987) (lf 31338296188951) (lf 31338296188951)) (lf 33538661834789) (lf 13893198023) (lf 1071986469458690250)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 15101272277) (lf 811059))) (node (node (node (lf 172037) (lf 3244301) (lf 172037) (lf 172037)) (node (lf 92370185240710) (lf 15301640209) (lf 92370185240710) (lf 92370185240710)) (lf 869299194036617376) (lf 69825364451407)) (node (node (lf 5570224147) (lf 3522871) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 17047224446) (lf 4228259887) (lf 4228259887)) (lf 129206375243971) (lf 1603340847750594596)) (node (node (lf 7969822186296669536392) (lf 3539301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103915996881045) (lf 1728595) (lf 16980484331)) (node (node (lf 1318945) (lf 14630469637) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 52232909905995) (lf 8590925880))) (node (node (node (lf 684626317392527492) (lf 3375385) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8560118009301034107016) (lf 119856968712216) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 29139004497941) (lf 3227973) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 123159932829786) (lf 16040452263) (lf 16040452263)) (lf 7315529805) (lf 1062977070777794724)) (node (node (lf 102815008776339) (lf 3342701) (lf 102815008776339) (lf 102815008776339)) (lf 8120639541) (lf 1744981) (lf 1957999)) (node (node (lf 6644080675) (lf 1105937) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 999920078253801626) (lf 1711438235534458972))) (node (node (node (lf 918828892453732484) (lf 3424547) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 136350717116456) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 123710025179345)) (node (node (lf 6641530511650192507012) (lf 3211601) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 434227) (lf 138554169589866) (lf 434227) (lf 434227)) (lf 1695823) (lf 59930565173291)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 136902151184553) (lf 990909030104334484) (lf 16040960233)) (node (node (lf 55528088969251) (lf 14630469639) (lf 55528088969251) (lf 55528088969251)) (lf 4228341791) (lf 68725987057741) (lf 1720445434923434046)))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 12482723857) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691421873) (lf 139103053717661)) (node (node (lf 270353) (lf 3309873) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 128655343566906) (lf 12684992683) (lf 12684992683)) (lf 1477224663142137864) (lf 7181459523)) (node (node (lf 10330428900450345582600) (lf 3318163) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 31339638464533) (lf 16040714439) (lf 1071985919098699946)) (node (node (lf 86441664369572614550798358) (lf 11274616837) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 103916399583387) (lf 15101272217) (lf 2023635))) (node (node (node (lf 1220741) (lf 3162383) (lf 1220741) (lf 1220741)) (node (lf 10920724719606218145828) (lf 16643981329) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 123710025195727)) (node (node (lf 10403094675) (lf 3440955) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 15301640264) (lf 7449468971) (lf 7449468971)) (lf 129207314800843) (lf 130307766132963)) (node (node (lf 32437673631771) (lf 3457383) (lf 32437673631771) (lf 32437673631771)) (lf 846776247694688404) (lf 6107586627) (lf 130307900350669)) (node (node (lf 106113677910169) (lf 15301640197) (lf 106113677910169) (lf 106113677910169)) (lf 68723570810925) (lf 12765570287955624935450) (lf 136905775456441))) (node (node (node (lf 630801) (lf 3490073) (lf 630801) (lf 630801)) (node (lf 58827831894059) (lf 136349643374616) (lf 58827831894059) (lf 58827831894059)) (lf 1613893) (lf 1843297)) (node (node (lf 83417800140907063963435012) (lf 3457353) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941189365801) (lf 138553095848026) (lf 26941189365801) (lf 26941189365801)) (lf 100344827939109294114947140) (lf 196819158614054)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339638497305) (lf 1531274456545771588) (lf 69826438324303)) (node (node (lf 11208532131) (lf 11274616839) (lf 11208532131) (lf 11208532131)) (lf 139101174472877) (lf 53332555817045) (lf 139104127525053))) (node (node (node (lf 253959) (lf 3227941) (lf 253959) (lf 253959)) (node (lf 1053937981860438178) (lf 12886376500) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 954875284410613892) (lf 123709890896033)) (node (node (lf 7822230220957885309060) (lf 3195219) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483379) (lf 139654889193596) (lf 483379) (lf 483379)) (lf 7449747535) (lf 13355938164705535475754)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 1116998273120764072) (lf 16577716441) (lf 16040927409)) (node (node (lf 55528894308389) (lf 15301640199) (lf 55528894308389) (lf 55528894308389)) (lf 8523341871) (lf 105180088500219139439820828) (lf 140204310257855)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 2751782947) (lf 589841) (lf 2751782947) (lf 2751782947)) (lf 106115691323553) (lf 9298167940976811278492)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 15906250925) (lf 1572936) (lf 15906250925) (lf 15906250925)) (lf 58829979639883) (lf 15369789603)) (node (node (lf 119309428007063) (lf 3440993) (lf 119309428007063) (lf 119309428007063)) (lf 11363464594523139899412) (lf 53331750412361) (lf 59930565189677)) (node (node (lf 14966595743) (lf 12482723845) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 136903762026649) (lf 1728691))) (node (node (node (lf 188423) (lf 3293455) (lf 188423) (lf 188423)) (node (lf 101716705222821) (lf 17046683665) (lf 101716705222821) (lf 101716705222821)) (lf 5570650179) (lf 17114603743)) (node (node (lf 12013723795) (lf 3277117) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 17046683720) (lf 11879702699) (lf 11879702699)) (lf 1053962173398212802) (lf 125909316706469)) (node (node (lf 50031738707987) (lf 3391851) (lf 50031738707987) (lf 50031738707987)) (lf 1396149973103820838) (lf 14698586323) (lf 16980484325)) (node (node (lf 123708011454617) (lf 16643981317) (lf 123708011454617) (lf 123708011454617)) (lf 106115557187765) (lf 122610379350219) (lf 136905708208312))) (node (node (node (lf 1417361) (lf 3244315) (lf 1417361) (lf 1417361)) (node (lf 10994736881380318609451) (lf 102265856147496) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 55530505150531) (lf 12987084341976450695248)) (node (node (lf 117108257235091) (lf 3195211) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702697) (lf 136354475212896) (lf 11879702697) (lf 11879702697)) (lf 15906480331) (lf 15638241449)) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (lf 11511308765289616048152) (lf 1531274456545656852) (lf 17114718443)) (node (node (lf 11476983971) (lf 12482723847) (lf 11476983971) (lf 11476983971)) (lf 7084401006900703232156) (lf 51133398294605) (lf 139104060407996))) (node (node (node (lf 1302673) (lf 3424553) (lf 1302673) (lf 1302673)) (node (lf 3288703019) (lf 123157382692916) (lf 3288703019) (lf 3288703019)) (lf 1026937276964839556) (lf 1013431976714764448)) (node (node (lf 10256524826167014998022) (lf 3375445) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840787) (lf 6375989319) (lf 131407546245291)) (node (node (lf 14832607389) (lf 3473791) (lf 14832607389) (lf 14832607389)) (lf 1531963) (lf 16577716375) (lf 15638077617)) (node (node (lf 95119098552483) (lf 16643981319) (lf 95119098552483) (lf 95119098552483)) (lf 140200686117051) (lf 123709890977949) (lf 140204243140798))))) (node (node (node (node (node (lf 155655) (lf 70927023808609) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 17046757502) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299262110) (lf 139103053766813)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 4094042157) (lf 139650057355316) (lf 4094042157) (lf 4094042157)) (lf 113263053914246) (lf 827491)) (node (node (lf 1253401) (lf 3539285) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 14027448519) (lf 131407411962027)) (node (node (lf 4228128799) (lf 1106053) (lf 4228128799) (lf 4228128799)) (lf 11584834534455803985946) (lf 1108004269683425430) (lf 130857454665904))) (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 319523) (lf 14630920282) (lf 319523) (lf 319523)) (lf 869299194305118384) (lf 69825498701915)) (node (node (lf 3422724115) (lf 3424567) (lf 3422724115) (lf 3422724115)) (node (lf 1433647) (lf 15705047146) (lf 1433647) (lf 1433647)) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 6789122479188201341064) (lf 3424613) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916265447589) (lf 15101206735) (lf 13429720636300764741676)) (node (node (lf 14966579351) (lf 1089608) (lf 14966579351) (lf 14966579351)) (lf 855786745484361882) (lf 52233044189211) (lf 2039929))) (node (node (node (lf 1368199) (lf 3211543) (lf 1368199) (lf 1368199)) (node (lf 8560081976655523119240) (lf 12886147096) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 17114587355)) (node (node (lf 46730922074131) (lf 3391811) (lf 46730922074131) (lf 46730922074131)) (node (lf 12819226795) (lf 136353669906516) (lf 12819226795) (lf 12819226795)) (lf 7315497035) (lf 1062977070778040484)) (node (node (lf 102814874558611) (lf 3195245) (lf 102814874558611) (lf 102814874558611)) (lf 1515577) (lf 1728659) (lf 139104127590605)) (node (node (lf 2617548835) (lf 17046741118) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 122610245001371) (lf 70926889492573))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 123156577386536) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 123710025212121)) (node (node (lf 117108525703317) (lf 3457357) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953460905) (lf 138553766936676) (lf 12953460905) (lf 12953460905)) (lf 15906480325) (lf 61030211084363)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (lf 136901614280873) (lf 990910679573217476) (lf 140203773485263)) (node (node (lf 8338730055520019054755) (lf 1105992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 53332555767885) (lf 70927023595583)))) (node (node (node (node (lf 548883) (lf 3195139) (lf 548883) (lf 548883)) (node (lf 125906229502117) (lf 11275477032) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287591070) (lf 139103322218701)) (node (node (lf 927837191354318982) (lf 3522861) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651620) (lf 119859250413626) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12101424440460528091144) (lf 876643)) (node (node (lf 10330428900450345598996) (lf 3490139) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 33538661834773) (lf 14966972619) (lf 1071986469458690218)) (node (node (lf 4228112407) (lf 1187973) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 16711885013) (lf 679987))) (node (node (node (lf 303109) (lf 3260685) (lf 303109) (lf 303109)) (node (lf 95668787273862) (lf 15302008932) (lf 95668787273862) (lf 95668787273862)) (lf 869298094524989600) (lf 69825364451359)) (node (node (lf 3422773267) (lf 3211577) (lf 3422773267) (lf 3422773267)) (node (lf 7449485359) (lf 14227767368) (lf 7449485359) (lf 7449485359)) (lf 129207314784459) (lf 1603336999258325028)) (node (node (lf 7969822190145161576584) (lf 3359079) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 846777897163571364) (lf 6107603027) (lf 15906726093)) (node (node (lf 53328528793625) (lf 14630821978) (lf 53328528793625) (lf 53328528793625)) (lf 68723570860085) (lf 52232909905947) (lf 991288))) (node (node (node (lf 756683911430455428) (lf 3408153) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1400875) (lf 123155503644696) (lf 1400875) (lf 1400875)) (lf 14161633475) (lf 17114587343)) (node (node (lf 46731190542357) (lf 3342661) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040583343) (lf 125358956118106) (lf 16040583343) (lf 16040583343)) (lf 6241755205) (lf 7449894951)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 3825541145) (lf 51132995625029) (lf 8523735147)) (node (node (lf 2886000675) (lf 1187975) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 990912328639266970) (lf 1711438235534458940))) (node (node (node (lf 253969) (lf 3457315) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 138549740404776) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 123710025113761)) (node (node (lf 7822122132367603810436) (lf 3244369) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 139653681234026) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 59930564976683)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 136902151184537) (lf 990910679573102740) (lf 16040960209)) (node (node (lf 55528894275619) (lf 14630838362) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 68725987057693) (lf 1720445434923302974)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 12483436602) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691421857) (lf 9298167940976811344076)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 15906218155) (lf 136351925076026) (lf 15906218155) (lf 15906218155)) (lf 1663051) (lf 7181459491)) (node (node (lf 88520954929301) (lf 3342687) (lf 88520954929301) (lf 88520954929301)) (lf 11363464596172608782372) (lf 16040845519) (lf 1941613)) (node (node (lf 10805829787) (lf 11275378728) (lf 10805829787) (lf 10805829787)) (lf 105015911276715) (lf 16711884953) (lf 2023603))) (node (node (node (lf 1351813) (lf 3211535) (lf 1351813) (lf 1351813)) (node (lf 10920724715757726105608) (lf 16644186232) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 5570601027) (lf 140202833862875)) (node (node (lf 12013707411) (lf 3506491) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 15704342600) (lf 4228243495) (lf 4228243495)) (lf 129207314768067) (lf 128108474425541)) (node (node (lf 32437539397651) (lf 3506535) (lf 32437539397651) (lf 32437539397651)) (lf 846777897163456660) (lf 6107586579) (lf 130307900350637)) (node (node (lf 123708011454623) (lf 15301910628) (lf 123708011454623) (lf 123708011454623)) (lf 68723570810909) (lf 12765561280206010400794) (lf 136904835801273))) (node (node (node (lf 368669) (lf 3522841) (lf 368669) (lf 368669)) (node (lf 58827831861283) (lf 138548666662936) (lf 58827831861283) (lf 58827831861283)) (lf 46734143692867) (lf 53332690051153)) (node (node (lf 83418980732527781374738436) (lf 3490121) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1369121227842879504) (lf 139652607492186) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 14027432139) (lf 196819963920422)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119913) (lf 1531274456545771540) (lf 69826438324271)) (node (node (lf 11476967587) (lf 11275395112) (lf 11476967587) (lf 11476967587)) (lf 139101174472861) (lf 53332555817037) (lf 16980476124))) (node (node (node (lf 385055) (lf 3309861) (lf 385055) (lf 385055)) (node (lf 1053944579064430763) (lf 12080185396) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1026932878448541828) (lf 123709622460577)) (node (node (lf 1237015) (lf 3227987) (lf 1237015) (lf 1237015)) (lf 417827) (lf 5302214727) (lf 13355929156955920744490)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 1116998273120764056) (lf 14967054487) (lf 16040730801)) (node (node (lf 55528894341157) (lf 15301927012) (lf 55528894341157) (lf 55528894341157)) (lf 8523341855) (lf 123709890978005) (lf 140203773386943)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 1187912) (lf 2751782947) (lf 2751782947)) (lf 106115557171377) (lf 9298154428528259072156)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 12684992677) (lf 14228652116) (lf 12684992677) (lf 12684992677)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 88520954912905) (lf 3490145) (lf 88520954912905) (lf 88520954912905)) (lf 11363464596172608667668) (lf 53331750395977) (lf 68726792478797)) (node (node (lf 10671579287) (lf 12483338298) (lf 10671579287) (lf 10671579287)) (lf 855787295844221098) (lf 136904298930329) (lf 135255098540210))) (node (node (node (lf 319495) (lf 3326223) (lf 319495) (lf 319495)) (node (lf 128104984289445) (lf 17046839422) (lf 128104984289445) (lf 128104984289445)) (lf 6644392003) (lf 15101321375)) (node (node (lf 12013756563) (lf 3309885) (lf 12013756563) (lf 12013756563)) (node (lf 11879702695) (lf 119860995244116) (lf 11879702695) (lf 11879702695)) (lf 1679437) (lf 130307766132933)) (node (node (lf 10404224882845128286226) (lf 3441003) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1396149973103820822) (lf 14295916739) (lf 15906676941)) (node (node (lf 7084274890716363292816) (lf 16644087928) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115557187757) (lf 122610379350171) (lf 1121531562716496056))) (node (node (node (lf 1679505) (lf 3277083) (lf 1679505) (lf 1679505)) (node (lf 96218878664867) (lf 12886278184) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 12987084341976450695200)) (node (node (lf 99516339626131) (lf 3244363) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 138553498501216) (lf 12953460911) (lf 12953460911)) (lf 14027432133) (lf 136904835899561)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 106115288703145) (lf 121510599237829) (lf 16040943823)) (node (node (lf 12013854883) (lf 12483354682) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697964) (lf 68725718605909) (lf 139104060407996))) (node (node (node (lf 1433745) (lf 3457321) (lf 1433745) (lf 1433745)) (node (lf 3020251173) (lf 125356405981236) (lf 3020251173) (lf 3020251173)) (lf 1630279) (lf 1013431976714698912)) (node (node (lf 10268893331) (lf 3391829) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 7449731143) (lf 130307900334283)) (node (node (lf 8117414157133615939732) (lf 3506559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064487963) (lf 16577519767) (lf 130857723298000)) (node (node (lf 99517145063587) (lf 16644104312) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117039) (lf 121510733455565) (lf 140203706269886))))) (node (node (node (node (node (lf 286727) (lf 70926889590881) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 10200743953) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689390) (lf 123709890928845)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 4094009381) (lf 12886425658) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 7181475939)) (node (node (lf 18143619768341) (lf 3359067) (lf 18143619768341) (lf 18143619768341)) (lf 837768498751226002) (lf 14966989007) (lf 131407411765419)) (node (node (lf 2080595991) (lf 139269) (lf 2080595991) (lf 2080595991)) (lf 11584825526706189451290) (lf 1108007568620961942) (lf 129757943038128))) (node (node (node (lf 1089541) (lf 3178765) (lf 1089541) (lf 1089541)) (node (lf 385063) (lf 15033171985) (lf 385063) (lf 385063)) (lf 869299194305118368) (lf 69825498701903)) (node (node (lf 5570207763) (lf 3473719) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 16644571256) (lf 3288719403) (lf 3288719403)) (lf 129206509478091) (lf 59930162520101)) (node (node (lf 7969714099905612644488) (lf 3457381) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103916265447573) (lf 15101206733) (lf 13429788191944845393964)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 1548349) (lf 51133398278219) (lf 1048697))) (node (node (node (lf 1630343) (lf 3227927) (lf 1630343) (lf 1630343)) (node (lf 8560118005452542083208) (lf 10201137176) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 14967070879)) (node (node (lf 29139004465171) (lf 3457347) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 138552693194836) (lf 16040452267) (lf 16040452267)) (lf 5436448837) (lf 1044961022799544484)) (node (node (lf 120407060603027) (lf 3244397) (lf 120407060603027) (lf 120407060603027)) (lf 3825639465) (lf 14698569923) (lf 139104127590573)) (node (node (lf 2885984291) (lf 139271) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 999920078253867210) (lf 70926889492541))) (node (node (node (lf 1679517) (lf 3359011) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 125355600674856) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 123710025212113)) (node (node (lf 117110136316053) (lf 3359055) (lf 117110136316053) (lf 117110136316053)) (node (lf 7084346957107568115856) (lf 139653278580836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15906611405) (lf 61030211084331)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (lf 136901614280857) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 1351717) (lf 14227767303) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 68725987057749) (lf 69826438225983)))) (node (node (node (node (lf 548899) (lf 3219847) (lf 548899) (lf 548899)) (node (lf 6641602578041397330052) (lf 12080021521) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196232862) (lf 139103322218653)) (node (node (lf 1187857) (lf 3178801) (lf 1187857) (lf 1187857)) (node (lf 11879686315) (lf 123157785346106) (lf 11879686315) (lf 11879686315)) (lf 1477220814650114056) (lf 811075)) (node (node (lf 10330428896601853558792) (lf 3277149) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 29140480991253) (lf 16040714443) (lf 1071986469458493610)) (node (node (lf 6375596055) (lf 10200743941) (lf 6375596055) (lf 6375596055)) (lf 103916399648939) (lf 14564368537) (lf 203416228479026))) (node (node (node (lf 565253) (lf 3293453) (lf 565253) (lf 565253)) (node (lf 95668720124038) (lf 15704342545) (lf 95668720124038) (lf 95668720124038)) (lf 1597507) (lf 12913153249393756454942)) (node (node (lf 5570256915) (lf 3359035) (lf 5570256915) (lf 5570256915)) (node (lf 3154468903) (lf 14630469704) (lf 3154468903) (lf 3154468903)) (lf 120410416439491) (lf 13134568224772871192612)) (node (node (lf 7969822190145161560200) (lf 3408231) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846777897163571348) (lf 5704933443) (lf 15906726061)) (node (node (lf 53328528777241) (lf 15033171973) (lf 53328528777241) (lf 53328528777241)) (lf 68723570860077) (lf 12765570287955625001034) (lf 8590925880))) (node (node (node (lf 237585) (lf 3424537) (lf 237585) (lf 237585)) (node (lf 58827831877675) (lf 125354526933016) (lf 58827831877675) (lf 58827831877675)) (lf 15235375299) (lf 17114587295)) (node (node (lf 46732801155093) (lf 3375433) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 128657491050586) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497029) (lf 196819964149830)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 8120639529) (lf 51132995624981) (lf 7449960527)) (node (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 106115557138589) (lf 999919527894007962) (lf 1711438235534327868))) (node (node (node (lf 385041) (lf 3522851) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 139649252048936) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 123709890961617)) (node (node (lf 7822230218758660702340) (lf 3342673) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 61030076801067)) (node (node (lf 14832345243) (lf 3506557) (lf 14832345243) (lf 14832345243)) (lf 136901614182553) (lf 14967054547) (lf 16040960177)) (node (node (lf 29140078370853) (lf 15033171975) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705583) (lf 68725718556749) (lf 1720444884026638398)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 1572881) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691389105) (lf 8265136760400524181660)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 11879686309) (lf 138550948364346) (lf 11879686309) (lf 11879686309)) (lf 58829174317131) (lf 15772459235)) (node (node (lf 101715094462613) (lf 3375457) (lf 101715094462613) (lf 101715094462613)) (lf 11363464596172608782356) (lf 8781650092566125297862) (lf 68726792478821)) (node (node (lf 10805829783) (lf 12080021509) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 136904298930389) (lf 1859795))) (node (node (node (lf 1613957) (lf 3244303) (lf 1613957) (lf 1613957)) (node (lf 10920724719606218145800) (lf 16912449553) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 6644342851) (lf 123710025195679)) (node (node (lf 14161191059) (lf 3522875) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 16643981384) (lf 7449468967) (lf 7449468967)) (lf 981897982156300482) (lf 128108474425509)) (node (node (lf 50031738724379) (lf 3539303) (lf 50031738724379) (lf 50031738724379)) (lf 4228325415) (lf 12470404363979179180050) (lf 139104127639757)) (node (node (lf 106113677893785) (lf 15704342533) (lf 106113677893785) (lf 106113677893785)) (lf 11658617006051033448476) (lf 12765570287405265141786) (lf 136905708339416))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 139648178307096) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530236715075) (lf 53332690051105)) (node (node (lf 86321931657363) (lf 3539273) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751783085) (lf 125359358771296) (lf 106114751783085) (lf 106114751783085)) (lf 13758980293) (lf 1612349146315407398)) (node (node (lf 981886983818403986) (lf 3473779) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279119897) (lf 1531270608053633044) (lf 8523735119)) (node (node (lf 12013838499) (lf 12080021511) (lf 12013838499) (lf 12013838499)) (lf 139100905971885) (lf 68725987057755) (lf 16980476092))) (node (node (node (lf 647199) (lf 3375401) (lf 647199) (lf 647199)) (node (lf 1053944578930204834) (lf 116560312827956) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1026937276495052932) (lf 1013431976714764496)) (node (node (lf 1677910035) (lf 3277139) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 6375989323) (lf 13355938164155175485482)) (node (node (lf 12684861589) (lf 3408255) (lf 12684861589) (lf 12684861589)) (lf 1116994424494424216) (lf 16577667271) (lf 15906709713)) (node (node (lf 88253503491431971867082756) (lf 15704342535) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115691405487) (lf 123709890977997) (lf 140204243271902)))) (node (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 3154452519) (lf 14227767313) (lf 3154452519) (lf 3154452519)) (lf 106115557171361) (lf 9298167940976408625308)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 15906218149) (lf 14631305306) (lf 15906218149) (lf 15906218149)) (lf 12175256455500821782594) (lf 15772442787)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (lf 103916265447603) (lf 12396576851988690042896) (lf 68726792478765)) (node (node (lf 12819095707) (lf 1572869) (lf 12819095707) (lf 12819095707)) (lf 855787295844221082) (lf 1117015867454554264) (lf 17114800375))) (node (node (node (lf 581639) (lf 3178773) (lf 581639) (lf 581639)) (node (lf 128105521225897) (lf 92369177608216) (lf 128105521225897) (lf 128105521225897)) (lf 97322144410151951708749891) (lf 140202833862863)) (node (node (lf 7748434236364146507923) (lf 3350935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819243183) (lf 123159530176596) (lf 12819243183) (lf 12819243183)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 10404368998033204142098) (lf 3457387) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1396146674166186006) (lf 14295916691) (lf 15906676909)) (node (node (lf 8264866511433774596240) (lf 16912449541) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 106115557187741) (lf 121510733373595) (lf 1121531562716496056))) (node (node (node (lf 1286277) (lf 3440927) (lf 1286277) (lf 1286277)) (node (lf 102816082665643) (lf 11274879016) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 106390194929471084095471648)) (node (node (lf 117108525670547) (lf 3260747) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766697) (lf 139653010145376) (lf 106114751766697) (lf 106114751766697)) (lf 14832771277) (lf 16712016041)) (node (node (lf 6241361947) (lf 3449251) (lf 6241361947) (lf 6241361947)) (lf 106115288703129) (lf 121510599237781) (lf 16040943791)) (node (node (lf 15235080355) (lf 1572871) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697948) (lf 51133398294557) (lf 2089087))) (node (node (node (lf 1695889) (lf 3506473) (lf 1695889) (lf 1695889)) (node (lf 4094009387) (lf 128654940913716) (lf 4094009387) (lf 4094009387)) (lf 4899528771) (lf 1013431976446263456)) (node (node (lf 10671562903) (lf 3424597) (lf 10671562903) (lf 10671562903)) (lf 12148170915) (lf 7449862223) (lf 130307900334251)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 34638576115755) (lf 1108007568621060294) (lf 130857723297968)) (node (node (lf 125905424130211) (lf 16912449543) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117023) (lf 139103053766869) (lf 1148553160883421374))))) (node (node (node (node (node (lf 548871) (lf 3162371) (lf 548871) (lf 548871)) (node (lf 125905692598437) (lf 10201735192) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287689374) (lf 139103322218709)) (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 7315234853) (lf 12482838586) (lf 7315234853) (lf 7315234853)) (lf 40136939708425) (lf 6778806339)) (node (node (lf 13745439023113) (lf 3391835) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 16040730831) (lf 129207851638955)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 11584834533905444192282) (lf 1108007568218308758) (lf 811091))) (node (node (node (lf 73733) (lf 3195149) (lf 73733) (lf 73733)) (node (lf 96218610196643) (lf 15033573472) (lf 96218610196643) (lf 96218610196643)) (lf 869299194305052832) (lf 69825498701855)) (node (node (lf 1812127763) (lf 3506487) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 16913006716) (lf 3288719399) (lf 3288719399)) (lf 120410282221763) (lf 1603340847750594628)) (node (node (lf 7969822190145161576596) (lf 3506533) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101716973625493) (lf 1008921229322190992) (lf 15906726117)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 51133398278171) (lf 8590925880))) (node (node (node (lf 40134926082057) (lf 3277079) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560118009301034123400) (lf 116558433779736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 46732801122323) (lf 3195205) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 139652204838996) (lf 12819226791) (lf 12819226791)) (lf 6241787981) (lf 1062975421309026468)) (node (node (lf 120409073885339) (lf 3309933) (lf 120409073885339) (lf 120409073885339)) (lf 3825639449) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 3422855203) (lf 1187847) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 999920078253867162) (lf 68726792364093))) (node (node (node (lf 1679533) (lf 3391779) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 128654135607336) (lf 102816082649251) (lf 102816082649251)) (lf 97926681079912863791333380) (lf 123710025212065)) (node (node (lf 117110136348821) (lf 3178833) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 136355146301546) (lf 1466419) (lf 1466419)) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 106115288604825) (lf 972894631594852500) (lf 1144045712696787118)) (node (node (lf 29139809902627) (lf 14228185172) (lf 29139809902627) (lf 29139809902627)) (lf 4228341807) (lf 53332555767837) (lf 1720445434923434078)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227907) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8412490009117514285188) (lf 12080783412) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691421881) (lf 139103053717709)) (node (node (lf 139273) (lf 3211569) (lf 139273) (lf 139273)) (node (lf 11611234469) (lf 125356808634426) (lf 11611234469) (lf 11611234469)) (lf 1477224663142154248) (lf 811043)) (node (node (lf 10330428900450345598984) (lf 3277151) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 33538930286629) (lf 14966972615) (lf 1062978719843958954)) (node (node (lf 6375858207) (lf 10201636888) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 16711950553) (lf 2023651))) (node (node (node (lf 1122437) (lf 3326221) (lf 1122437) (lf 1122437)) (node (lf 1384489) (lf 15704662122) (lf 1384489) (lf 1384489)) (lf 4765294659) (lf 15101321435)) (node (node (lf 10134659219) (lf 3391803) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 15033172040) (lf 4228243499) (lf 4228243499)) (lf 129206509461699) (lf 1603340847750348836)) (node (node (lf 1269787) (lf 3424615) (lf 1269787) (lf 1269787)) (lf 828761849185206420) (lf 5704933395) (lf 139104127639781)) (node (node (lf 10625473221738958618640) (lf 15033475168) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 68723570860061) (lf 12765570287955625000986) (lf 136905775456473))) (node (node (node (lf 368657) (lf 3473689) (lf 368657) (lf 368657)) (node (lf 58827026554915) (lf 128653061865496) (lf 58827026554915) (lf 58827026554915)) (lf 8338874188302428700867) (lf 9371954918371161129118)) (node (node (lf 46732801187861) (lf 3408201) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 136354072559706) (lf 1450033) (lf 1450033)) (lf 7315628109) (lf 196819964149798)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 8120639513) (lf 46734814781461) (lf 7449960495)) (node (node (lf 87650737709102135901454371) (lf 10201653272) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472885) (lf 1810525) (lf 1711436585126035516))) (node (node (node (lf 647185) (lf 3178789) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 102266661453876) (lf 837765199746654370) (lf 837765199746654370)) (lf 125908377247941) (lf 123709890961569)) (node (node (lf 7822230220957683957892) (lf 3162451) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187603) (lf 139654620758136) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 13355938164705535475786)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 864792845361676440) (lf 14967054535) (lf 16040927441)) (node (node (lf 55528357437477) (lf 15033491552) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705567) (lf 68725718556701) (lf 140204310388927)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1573009) (lf 1368103) (lf 1368103)) (lf 106115691389089) (lf 9298167940976811344028)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 12685025453) (lf 139650460008506) (lf 12685025453) (lf 12685025453)) (lf 58829979623499) (lf 15369789635)) (node (node (lf 101715631349911) (lf 3408225) (lf 101715631349911) (lf 101715631349911)) (lf 11363446580124630417428) (lf 1712209) (lf 59930565189709)) (node (node (lf 12819112095) (lf 12080685108) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 123709622493337) (lf 1859763))) (node (node (node (lf 73735) (lf 3260687) (lf 73735) (lf 73735)) (node (lf 10920724719606218129416) (lf 16912621692) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570617411) (lf 15101321423)) (node (node (lf 10403111059) (lf 3178813) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 16912449608) (lf 7449600047) (lf 7449600047)) (lf 1053955576194228418) (lf 130307497681093)) (node (node (lf 50031738740763) (lf 3359083) (lf 50031738740763) (lf 50031738740763)) (lf 4228177943) (lf 1745107) (lf 139104127639725)) (node (node (lf 123708011454621) (lf 15704563818) (lf 123708011454621) (lf 123708011454621)) (lf 11658900734477227884572) (lf 122610379350227) (lf 136905708339384))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 98967321215016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 46734412128323) (lf 53332555735073)) (node (node (lf 99516071190675) (lf 3162443) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702701) (lf 128657893703776) (lf 11879702701) (lf 11879702701)) (lf 14832738507) (lf 16712016101)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 66524279021593) (lf 12544200348022960848916) (lf 8523735087)) (node (node (lf 15235063971) (lf 12080701492) (lf 15235063971) (lf 15235063971)) (lf 139100905971869) (lf 53332555816989) (lf 16980345020))) (node (node (node (lf 9961593105864873607174) (lf 3408169) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1417261) (lf 119858847760436) (lf 1417261) (lf 1417261)) (lf 8412670172895966150788) (lf 8302034753247350751392)) (node (node (lf 2080579607) (lf 3342675) (lf 2080579607) (lf 2080579607)) (lf 3959840803) (lf 7449731147) (lf 131407546245347)) (node (node (lf 14832345237) (lf 3441023) (lf 14832345237) (lf 14832345237)) (lf 1116998273120665752) (lf 14966907031) (lf 15906709681)) (node (node (lf 88255274378863047984037892) (lf 15704580202) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405471) (lf 139103322218715) (lf 140204243271870)))) (node (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 14228267092) (lf 3154452519) (lf 3154452519)) (lf 106115288670369) (lf 1826911)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 15906349229) (lf 15033958496) (lf 15906349229) (lf 15906349229)) (lf 12175328513094859710530) (lf 1053967672365564066)) (node (node (lf 119307817394325) (lf 3375461) (lf 119307817394325) (lf 119307817394325)) (lf 103915996995749) (lf 12396644407632502292496) (lf 68726792429645)) (node (node (lf 14966579355) (lf 1572997) (lf 14966579355) (lf 14966579355)) (lf 855787295844155546) (lf 1794139) (lf 2040055))) (node (node (node (lf 1122439) (lf 3227925) (lf 1122439) (lf 1122439)) (node (lf 6789194545579406164104) (lf 98966247473176) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 140202833862815)) (node (node (lf 1220629) (lf 3547567) (lf 1220629) (lf 1220629)) (node (lf 16040468655) (lf 125358553464916) (lf 16040468655) (lf 16040468655)) (lf 5167996997) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3539307) (lf 102815008792731) (lf 102815008792731)) (lf 1396149973103722518) (lf 1794259) (lf 16980484301)) (node (node (lf 8265006124671624773776) (lf 16912523388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472891) (lf 122610245066955) (lf 136904768684216))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (node (lf 129204361732267) (lf 116559507521576) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 12987084341976450596896)) (node (node (lf 117110136283283) (lf 3293515) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879686313) (lf 128658162139236) (lf 11879686313) (lf 11879686313)) (lf 15906513101) (lf 136355080077480)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 119311307415701) (lf 17114718415)) (node (node (lf 12013887651) (lf 1572999) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401632412) (lf 68725718605901) (lf 70927023726687))) (node (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 7315234859) (lf 136351522422836) (lf 7315234859) (lf 7315234859)) (lf 5302198343) (lf 1013430876934635680)) (node (node (lf 10671546515) (lf 3473749) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 100949364644900102929465414) (lf 130307900137643)) (node (node (lf 2214846491) (lf 1105925) (lf 2214846491) (lf 2214846491)) (lf 11584834534455804051498) (lf 999917878626533526) (lf 1071986469257216176)) (node (node (lf 99517413499043) (lf 16912539772) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 121510733455517) (lf 70927023841401))))))
set_option maxRecDepth 524288 in
private def p2448729 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16a63e78963104624dc4a786ef0b521e325f4c58d17d131ee31b867498f306e45eb4b0f82e6139458748d1929a234263bc7130d8131d64da8715136131ce14d80688f7b0d943dc433793720cdc3de4b9197221b32638cbb90ab10cde3cf8337131a164c637c3430f7131ae1a187b698d31f2460bcbab12c51ef63de89b8912b1d645ac47bd982e265419b898d005600a42c9879f112a1ef41748c6b062d225619b898d182e2654015802906da26441748317112a206443b8c6898d731ac44c4c6d92e6247a634c02b004e31a2635c81d124a3132634c2210465305e3cf8337131a0d942c98c170f75319e5ba891e989b1b5c6334c178dba26440158027182e1b5c1198c4d1361319e62289b098cb1e3c631c2090db21b0a630c74107aa1f5239bc3d707aa1cda62fc6950f3513c634a87270d8513be27784f098bb0d6c5f94c5b900a1ea219bc33717ea26e262cc35b17ad315e1a787a898ab00b40148bfc98530bec1dc832a97eb0d3c3d5491386b62fd241dc913102f01dc40b883a984f0eac1c04c21925625cc4664c198f2e1c2a607c87504652e560a785cc972714fc6134337866e0d0c3cf87b70dba0d2c4c8481f8f3e1ee219bc3370b1e162c4d689a5133a207c4c3802d005600a401285590b9e17944de87d70fa60e941e783d307a21c4c4ca806906361d0c2aa889913621e1c40e89250d59207e47d89011032207c44d879f181e1edc5c9835f1729303e43b802b004e305c6074b9585d2265219bc79f01e600b40158029004e2674616899505d2306419b8b95134a0c5c44a889b1032207c42588cf120204446148559134226b432bc65709212e563cf802d0056009c29b85830f72268423d836913222e541194c1998323082629c43f090531463aa87e6989f0ba418b4c29805a00a46144c4d986e311243fc73b00d12086410887e90f3257443c4c4b9756247a624cc3f0f992d565aa86d0988f2f145b84c45805a00ac5cf4c438e761e12620c73f161d30fe580889697232e444994c3d960223f261dc6830d9930e634186d0986f308c43b4c358fce30ce5d58914979b1fdc5e687f898630b1c0454c2f965a25c245bc6390ff113c627887e6876f22dc1db4c2d86be1ee2615c96711292e4e0158029172530a62aa8b870a5226a4613c62f0b0130663cf8c18984b1b743db4c2392ce2482610c02b004e1e7c3dc835f06d226544c882e904660ce460fcb1110e9214648e8850983b1e7c5b54c1b8e961b5242ac95f10a930663da8c178dba08844c84c158fd613f43f44c138a7e190c2e34c1180ee04f4419885792c2215a607c2330dba2642606c75f0a461e02605c6d70f693026237806890f7207443d4c078f1a30164498973129d300e32084b10b993006234856297ff1d140344bdd8f422f725fec5e50ab12fee44a881910ee08ca5fcc2e3084d2fde30787d297eb0b8c2104bf385c610a25f8c96712c92fbe5d5889297db162c3dc4beb8f3e163c31c867d0b0216142a0850309052e1e0168029170d2fa629b858297cf0da436e8bb697cb0fe45854be38dba2ed25f0c81912592f7e30f858097bb14dc2c486390b012f6e322858697b30f143ea4bd785c610aa5eac5390be6171a5e9c82111392e8e1b48ba297a3163c3da4bcf86d21eda5e6c64d0ec2022a5e5c7390f092f261e88068978f207c4804bc58aaa2f0e492894d11fd2f0618b8bbf92022ef648e889a9777233c5dcc96711f52ede3cf87b6976b0d8c3dd4bb3862e1aac5d8cb3b11312ebe2c78bad8f3e1ed25d5c97312e12ea63cb832a974f190c2c34ba58baa1f325d1c2e3048d2e8623f86cc973f1a0c3554b9397261eda5cec6d70f6d2e6e1bf88ad904622b25ccc7390fa92e5e0158029062d2e5624688d310f92e4e1af831713292e4624688d3903e234a5c7c72f0fa92e364ae897697170d7c3db4b898d161e325c3c52b0aa92e1603b8831101222341694b83879e10aa5c0c3cf0fa92dfe42d88879296221a5bec2eb07560c4a5bdc7ff0f4d2de6174834504420c5c3688b7791262dd64b9892a96e713840344b7188c21aaa5b7c6830d512db6295878c96a3135c5a84b6b8a6e162c2c04b69854a09525b3c6c50d86138c39e806896cb1b1436184e308e12d6e2888b5a96c709b43884b618d0a1c543774b5f92c62d764b9893696b70b2c0454b598f3a1fd25abc26707452d564958b5392e621d25a8c4d90fa52d3e3cc838f0b8d2d3620083ff01152d2e3af87f49693292c0668a78968f0ce43678b45914a2d0e4a689309683088c1128b05960a003a59fc0bf0aa52cf60a785c6967720744924b3988c2154259bc22106712cd61ce87930fed2cce324864701152cc640c889506292cbe3c78708965b208c47c4b2b8d8e1b0436d820c9627003c0f98b12965318040344b2787921cd2592c3010606008a591c70b0e220a7c26c8068964320cc58fc055101b20344134b1d900e003a58dc69b09661c3a58cc69b0d3a008a58bc0cf162b003c589c055100e257c4124b1192e6227a587c74100d11cde39f80688e6b1cdc39a8068961b12c432385c496170bec1dc839c96130fac3f44b0788c22aba582c077101625844194b03906601da580c81b12d12bfe22284410e112bf62a0854300452bee072832e95f308243624af7869229c257ac151002201a2579c031016205a40a8807900d1) (q (ReplayFast.packedGroup 6 0x354e2e7809d0136026403e807b0dba1b5c50d8a0b0ece28ac3c087130fa234442154bcb94762f2c6a8c74b0fcd353e04e809b0f052f2e04e809b12e2208c48f87a51466353c51586d71795353e370809d013601f403d868514361d9c23087811a9b1c4c3534d17819a0c5a331ca1f0cc618bc511852b1a2e28cc3cf87b51a7a283c36b8d4d0dba282a6a6ca2b0d0607c450d8b711a97247c411894f05d21e326a4c2e91a8f08843c68d458d9e2f865f089509a870ce46a0c9771a7f25744514d3d985a285a69dc6d7145534e64bb8d3792ba24ba69ac1f106262ec45b84d1188c20d7c1b58a0f140e07c40668d110d5d345e68b8d310f5634ce04d809906862e0c50b4d3180b6015c30e862f0c35075602c898b03aa0832697cce1067225444b388a09a5b007400f869e9a570ee42064d2999c6283a693c36b142d34961b2812c9a470d5c3d54d21884e285a68fc7b9081e01ec03c8d1d878a100a68cc09d01361d64394878098af1d243bf481d8e921b32190c321140e164c5198a2f10320c845038d19143e02fc62b8a370d0a286c2308b71124a207447f85590b9e33a45078cd70fad346e4b988929a3316640728a331a2f33a45074d158e261f4a686c7490f0133a61a487aa98af1a1438a8c57143e16642cb8a3319ab289c645c8050f49315e6868a3318ae16445134c57900a17943e489691036248c67443218d420c8462b8cd5191628ca689c3630f6d34362c78a270b16337450f86ad0bca3442645c09b0132285c21587b31915335604d8099142e3324215482580aa127446b882498af1a84081832118ae015c4c587d70aba03c4075801d003e02d417f869f0f421e6a62bca2f0d0a20641908cd51a1a02fc3eb85cf0aba287c62b8a3319ba1ab4688cbc30ab1315e5138a3b1006315a686cd0d1446343e2fb87d69a1b162405f8a1f0a56341450d4d0b8d0a1aa2684c4b70b9933561908713145e1c543ea8a36864328bc66a8715146e335c1904ba78f422e9a190c3211466283c683c3550f5533561908a33074a02fc40c8a2f0d0a3354507835519620c6a66ac3a5145e1a1419286a91246206c4b48cd719aa28dc2e787ce9a0b32fc2308bc48643040c02b898b0f3e162c07880eb0642007400f80b50d421a7c3cd4d038ece1e0a67ec221141533de3a586cc987b25a440d89230d51206640c8a16965b30f43e748fb965a253a40cccf7146620641b4835f141607c4507481983ca33dc5198cfd141607c450786a10136026402d805908560f3c3a38a0b11f620644968a2f0d0a027404d87810e92340611086ce99fb026c04b86dd04912c06580892299ef23ec40c892d142e33dc6648cfc99ff0f941f58427077e284a67ec09b01321eac21583cf0692283a67dc74b0d9d33de0f28a2f0d0a1a8402d80590e8e33cc67b8a0a99f30d0c3d44cf7813a026c04b87ab068608fc10b878119eb1d243674cf3869a1eaa678c45f0d4d339638a87ce99ab1a84517809d0136026402d8059146e1d1c67388050ffe289c50b8a3b0cf610a43f9878091f7339466a88fa99cf1c543e54afb84421b4247dcafb141633945198921145e1a1447d8a370e2a33a4503835719ce1624677cc5b144d33ae65f8a1a99d31634673ca1b197e287a47dcafb141607c450781e903de248447d81e5145e271c4c3808d19ce281c2c685911436287c513846119d233ac05f85590aaa179c676c52d0a5e2c52675ccd70665339e57d8a0b03e2283c0f28ce719ae0ccc2ae87d699cf040c0f88a0f03ca335c6734ce98d0a1c5c23186a699cf015c4c5832b06660bfc0754ce595f6282c0f481ef124223ec517868519ba164c2c58a07143e1a9c38987150e2e28dc3e985cf0ab215442968ce49093227c4b9884899cb271c4c3808d0186032c58a4ce386be285a670c2f10f19337e1b48a1699bb162c50d8461143d32f604e809b1979202e4b0880a96432c8403b4cdb8dea1bc4261849c99b30d8c1244afb945e027404d8afb0e261c543c28a370dba28cc3ea87ab0692283c66bc3cf142d33566648a3295f724840f28a2f0d0a026c04b86a71436118450f858b146633541a1823f068601ec4e5822d06920d3c0ed8a0f15f6281a66aca1b08c2287c2c58cd38f5628ca668c0c11681333e3a487f6999b187c2e34ccb904a0152664c3430f55331e30f87ec963b187c3118b1c998b0d543d44cc387f2109a660c0cd0aa532fe23086a6963b1714511480990122c7265ec7130f0932ee04d8c8a9973033418a4cb788c232d63538bc30aa1300e29f8c029967093412985af0b5a04d409c849b092e2c52658cbb10d51235e4af88d687bb110426a847687b70f7403183da995f14e42e34bf7995a2f2439f8bf6995b1f5c3ea8611188132ae3e68ca992c6208c4b88b08988714946214ca7817204025e4c3d31791329626f84db0d81328e29f85370c35327664e8ca18c161d0c3e94c9d97fe327264fc1b70c1a19e264ec7d30faa18345e44c9b96a212d264cc4e500d218343a34c9789c211c264ac58f15a9324e2c78aae9923138423b4c8f81320274513858f0cf9323602080450b0d322e02c805b013a1d1c3c24c8799061d0c3a28c869913320c3a0873f190f2ca40348c8587a61f5a641c7d30faa0f445944c8186a2011c0884c7f8b162b1a63ec1950342109a594c603165124de28685010f05) (ReplayFast.packedGroup 6 0x28cc3cf8b250b2634242c38d7b0cc6359c51988231a122c9468f8663104614fc4518d6714661e7c68485870f2e1a040798b251436164c50385fd143e262c4e585cf16321a5405b80af1456173466e8d4f0df6227c5b881e519ae283c17480cd068e0cec6c1855899af359c5198b25013a026c19787b30f09227e48f892512e6253444f88ff0ab21544066878b141e0cec1a18cd70659347e29f879f0b0e164c03c89cb00fa016c6ae4d09939601f46d48d671466208c3cf853f0cc61e6c68485cd1a3e0e541c7809b01323482684c9cb00fa111c241484d92ba2132647cd8112f12c9633188230a7e359c519879f114617f450f85810afa11ec50b8079139601f402d8b830f72283c1b58369140e04046538a0b019a34243cd86810d2a28ac0f88b789147359c519879f104614fc3318079139601f402d8a37164a16044518c8f100228ec50b8d850f721d641b58d5c964b359c519805700b6162c2c7861c914728dc6b38a330f3e208c29f866300b2015c2e7858101e6362c69e8a0f1b562c9450983e1179625a44ae88a31ada28ec6d683e50ff136b61748c6f067535b65098bcb12d2257445182e90136026403d80790fba0fac206833b142e0d0c2104b259046359c51986630f3e14fc2c0857d013602644c589cb164a111c21f85cd0ace0e3c1ca8d6d0842285a6d5c8231ace28cc331879f0a7e15f44e5807d0f3636a622484829a7b359c519879f1a79367638385cc9b17198c04e809900ae016c33e861c9aab1a0c6aa4d7f82be196a6bbc68b0e963402454c8bf1151359e6b38d339a661eaa6b3ca3719aa198c04e80990cfa16446bf4d5d8202342600f80b71a11353e3cb882300f601644c589cb07ca353c51d83eb1426285c1df839d0736053c0f08b1904e1353e1f286630ff1347e03c80571a3702ec0a848238cc6027404c805700b635dc411867d0c29208e4118d6699fb120c00f8021089224be182879a904736746c58a2b1aee198c4118a3b0f3a1fe43dc87b50fea0d0c49786dd0ed2282c3ea83a51a3e283c0f882e904420c4c68d892a9047208c50b4b8d8dba33f2411cd9d0c0e289c6d38a230c461f7467f87ed171a248c6ce8b83141e362c5158d77013a026c3418d4f0faa1e141d283bf14260bac411881e9a9f2e0c507809b013201ec03e87d10e5210ac3b383691a9e282c3d88d5c9b4f027404d87490f021ca43a58a2e99ff026c04c8cfe9b4b34e43f34d9d8cc635dc02b805b1b39368e1108da1808e08ca6cfc2fb18bd362e6bb8d8b00b6015c3318d9d813a026433e86189b371ad43cd4cfd99fa1b3a6ccc7a10af9365e6c88a269b2b1ce46c9c09d01361b5c3c24d9190061e926c5c739013a026c3c286d70db228cc5058d8b141e363e1a987aa9b1b14dc2be4d8b8e72335c3ea4d778cc635dc3288c8f1b1316446bf8a32977b24045de83149b0f11442a84d858f421fd25c1c09b01320d7c5c14d83962223e241ac83500ed34ce1a48d33141d35de02b805b1aee18526c0c94d12621b326bfcbf5140d35f603b88371296218c0d74d7b994e1e6a619cc330cb535061f582f10fd6350419d4d79877e285a6bbc58b1acf28cc6b387aa9aeb1e843fc491b923a246a6b9c01f029e34225afcb5f0de135be3d085809ad714a43cd4d5b813602642154d59874a1f325e5c3ab0f992d56384879707392d4e51787590f0124be3ac868b145d206e3c6823316a6253a331c6630a6e2f2c51d8d5b146e206c40087ff144e28cc50b85950f3e1ed436e8c2d0f721b5c5058a1b141e0d0c1b58a2b04421a0c0f88a071ab2011c2c1823308f62d5240dc663103624bc5198bed8f3e2fb2497c6631ace1e9a40dcbcb1ab628dc51d86630c3e173c1a1881b0f4e28ca40dc5370f3e162c3da8d6f0b0611ec69d881b1ad634a240dc977103624bc36e8a0b1ae31a0c57d4d6f8b161e7c3da85370dae349c6ac4d6d80f2272c08a80af020135ae1748343013602643f583e5142e109c1b483a514161f340f8896f17a60c4a6b4c2fb0739359e04c809706860d241a78a0f140e16346b2c0e50259358e60b87cc9ac31f246afcc170fcd357604e809b0f6a1e0436b871319a628aa6adc66300fa01e42fe86070c9d356603c89cb00b6262c080801f015e11cc2b34d5787ca1fda40ec47b1039344605f8d109257227c4958339199f1b3c1f28cce9a63037c1984bcb9796285a688c4510acd334e0f88b6e9797016c32180570c72186468c8a2f0f42027404d80991796353c3c087f70e261f4439c83e507f210ac50982f114561a141a18cc914661b741af8a0b141e08840f883390d5231b6636889e9797190c02b805b0c72186468c8a2f013a026c04c87490fe610a42138343074a1f441df83cf0d161e145098a0f05d6334c411c3430dba1b5c5058a2b03e208841898b770d9d198e02d80570cc618e432186148cc734c450f861f1476198c5138bcb0e52344441188031466285c3cf86dd0dae1f5450d8a0b14560e941df83cf0d06284c50782eb1a6a0d0c1a887b912e3164c50348239a221ca404e809b0f021d2450b87e712e2208c48f87a514661b7436b87d51436282c51583cf08c21a0c5078d5583e21aaa381c7030745354e2c987bc9a231ca404e809b0f092f2e5178bcb1476173c04e809b100628cc50b8d53176e1e141b487130e72282c50d8d111455))) (q (ReplayFast.packedGroup 6 0x154447d8ce0863f1e7c6e28d21011619340d0831d0a82120c2c2859316d6065c5f583fd169a2a6c3cf8d21082222746e2808b0c9a1fd444a8925063e08ac34187990a521e546bc874918261da43ea81790c2a01840338afd04e6078c0f28b2508c22a1c52e82211a8a3382609c7b706de2e445f0c7d50f0a0f541724b918d061c4c3e8873f0c2a05dc19881e5164a1aa4230891f150e25cc4a78ce0924b1a0c3d187d30fae1cdc38987690f6e0dbc1eb8c411346266c4d582f11b510c7e3d185cf0fa61f5c39b87690f6e0dbc1eb8c41135e17444d5431d8f3e19343fa874903422dac44a83fd1a4237145a683e5113a33442c085870b2611ec629848308921e6c17389250faa0c7c18e8daf0f6e1b7455086831722298452f86cd17c22db25c8ca4315322a6c2308047172124963a487130e721da43db834306c6304c34189251b59304e56f8a650d1624961108b190d9922763cf8dc51a42190c29f87f90fea22546468761011606740d085c70b9a161c3008c1288231e7c6e28d21060e1044321853f0ff21fd46468b4d0ec2022c0d08cd088230c1c3cf89250822006400d898313e61b5c39c87b70f6a1f4c3ea858b0b1e05e464b889d078e18546d784dd041a08e43c244118f3e37146908bcd082224943cf8dc51a422d346e0889d0b16164c3eb87d50b9e1ce45658adf151e2afc526852b0d160bac480c0cd1202154a618c043186110463cf8dc51a421ca43ac87d50fee10441c48b4d0e1a006c64d49258f3e371469089250b1636f46e083bf1b8e277c64949258d061e7c6e28d21124a1c4c3e987d50b9e22746e382e91926278c4f589e708c214ac2a8890192022db448e8956924b1e7c6e28d21124a36e46e3c76107fe1fda6dcc2e91b7e324a492c79f1b8222746dc85930fae1b742e787b706d224926e2c64b1695249654d8683124a370e2308a98924b1a9c492894d11fe15442ac852b019a29226dfc6831b8536e66e0858b113a1f5439c87130fae173c690879f0d0636fc6e387f916960ba46e283fd1b7136fe3b08dbf0fed371e326864b0d060ba46e2c08b1b87278c4f58da913cd370644e87d50e721ca438987d70b9e34843cf87b50dba1da46c287f70c86192c3268dbd1b7e022c4f189eb13a627dc4f989e703e21a2c2958db49b7f0fec1748aa11b731a0c6dc4dbd8a6e32b46ddc031006a159a6dccdad03e21aa4492894d11fe2a7454d8a99180b14ac59c489d88221d843af87591a421e7c44e8c050c8614fc30087f9191a022c0ce81a10b9a161c609c447096d301644e81791a4210443af8761180a019c1e889df0f3e022c32687f9032e06845f58b6b0c29301644e87d102f2173c60284110ec21d7c3ac83071a420f64609864d011600644c189e313d6274c4fb820d17922fdc34584e113ce14ac6d789f31b6f07c46dac461164936be36b86c898271e7c690875f0ec20ba41d287f9081e0ff43dc87b70116162c36b89e313a6279c4f9868315eb0d1469a489d8f3e348420882e90fa60a7c39c873f0ed21edc3da83430b262274321853f0ff2171c0ce816b15e930163cf8d2108221d7c17483070dba1edc3da834306d20db42c78d791b5e0a7c3e8873907b205ac609889c926314fc2e3489d8f4624c43ac83a5113a2b2c5268adf019a1a2c5b68c05062936be3e9878502f20a5c1ec4d798ed635e2208cd210f3e36143fb86390c9619342088daf08060af46d9c77d0f061cfc2934daf9a421e7c3fb8d850c96193420886390c861b5c36e8d8b1b5d36c64ef808a9b5f0e9420182bd0f021c4c3e88d4f1b560ba45508d811b5b1a0c52e8a611b52297a6d5c5370b1615926d4c46116da1a9c59d89549b171dd46bcc52709ba1f4a208c3fb07a20f4c208808b1306310403487d31a7b13743c04d218f3e026c04e86fb1b2a34643e987d714561c4c1d28d21142634f43fb87830dba282c6bc8a0f05d636061a28d829af301ec03c8b83080534f63898a2f0d0a1e7c3b487b70f6a0d0c2c98cdd1032281c50d86ad124224944b3894d10ee226466b8a0f06c6368c5054d218df635e43eb4c9381162d34599c64d0ff122763e987690f6e0d0c3da876d0e261a0c1d2889d08c234d4353891f124a25cc4a68899062a0c4c06681e5139e263c51e80490486085c495489d8fa61cfc1d287610ebe1d644d18c9313c6291462080cd02d60c54599889d155a22fc29585d11206154a498c75f0ec234f449887d31a9e36043b487a11a41360e0f88d6719a536063d089fb011614dc2b4807f0c9a314c6bdc7f919fb06842c349318d060e9418387610ebe1d2456189e7134e28744f289a50f42022c3e9817d0c9a1c4c3b48c410ff21edc3da83c903420d0c2c98a89148e2aac175893119c214a4668ccfd0b0d24be00f8021125d24c64aa894f129a25cc492893111261a9c36686cf062a115423f8cd096672ccc225c5c70b92112c25b4d6d82d6172a61bcc37046520c64af88309acf2ec41894d5d888212da633c6cd18ce1a9a6a7c03102ea310269ecae1157e1e743e987691a43162c3da47378fa61f5c39b85371a12310468fc031006a15a2684c53702ea0f5c2b2858b14fd1cde53a89a70e6d335e1758312964b15445e186aa96332d1419c49238f3a1ed247ec7150f91228e4ae88fc913f2f0c353482392ba248a37dc8230cc601e44e5853f1ace) (q (ReplayFast.packedGroup 6 0x10f2145c88b0515073e43581ce90bb219c0e7483990d2073a41bc86d039d20be43281ce832321740c84077907201da415c83700ed01564178054905320a402a481590560152007c815001d204e409800e90232044007480f901e003a5b1c69d16c5382e3428da898cf1a0c6334b4180762d02704c7a915b12c3e04c8b0e9ae7151c6b948078056201a60dc68b18352f3e36d8bce9bfb0d243d440f9807203e2169c09305a506be04881ae81a700a406941f5805607d20fbc02b03ed119e016846688cb00b4232451f812a147a28ec0950a39034601480d0880f1e7c2034ce186be30a2653c35b19c1137e04e84de98a701146294c97806a325a648c03519212da60208ca6890701142414475806a11d2025c03f0095149e04e852681d300c407440ed806203b2075c03101d503be01880ee85cb026c17241bb813206ea024c03f009109e613c8b68837b02640de4b5b808a2d6a080c041020108ae021822a88e300d423840f1806203c210ac033042906fe04c81be8453010c114422d808608b223bc03508ed11ce01a847288f300d423c42138066084a107c033041d08460198210841b00cc1064cb5813232d26aec4d51ab90f7601a83dc9bdb1b6c3dd48078d061a34347800f03ee201c4af886e992705e430e806707c52e2650f89a719260fd41fc8ac717120b8c6f68ac5077e1f5c3ea8dff18820da43068ac310062af26f6c2e313ce287c4d387ff10022b0c55e83690dba37f43df4b89971237b2702c4b10b892e263cf8b889bfb166c0248247049207441164c25837219fa5c4cc2506d23324561495192ce25445c44c259bfa0b8c64983f9158e287c4d38c25157a380c7028ac30ffe2b141df8c410fa930964018c251585381e31b867c9c0b0ef40db842a9c070da46124dfd9bfa0d0c1b487a91585380639487d49bff0efc587842a9bfb30946f64dfb836a10aa6fcc5130a0a1e0a6f0c77d0a0e1e1249ec94d1279225e4ae88969273259c49c483382ce1092413cde50ea201dc4198961104e378438e871b00a937c612e82cc9b93067c1ce4c93943e269c5f38ac3192637c43ff8803158a2af41718dc89bef149433d4b0f8faa2c3c3eb4df197ce2b0c6f88367148e0d6c6628a749beb1cac39680689be709941cd4df199262f9c56182e308460ee41df8a75158a37be1a48b7a9bdb1e945614831906201da6f5c4a50e1137a6149827099272b1c4f38a1f1925379e27086c6916f1e8445b4de58bd6378e1d987cc9bc31f2c3e483b3076217a402a4ddf856e0ad419c4ddd87e6376e31387ea9bb303241d983149baf0fc45904dd582c60c52416c055122220b26e9c7870d4d37462ea8aba8ce719cc3c24dcf8dba0da46e6c79d0f6d372e079833c9a3b34742be4dc9877e1f541df8c411b8b06dc2134dc18d062afa405c80b001d324e3d08c929b7f1e843fb480d80aa20344474c1998320e6a464c95b119136f605f8314918f25844634db9877e1f520edc1db03b20e6a6d9c7970d2a1a64138839a9b5b17543e44965874a259c4b287ca9b170a3c1cd4d7f873e0c041384d7984461a3c3674d45972616042a181529a4309b41cd457f8f2215fa68ec61f0fcd34263cf87ba99c308246144c938fee1fe432587611925334632187fc996f14fc3cd4cb58326059c0de4c8d8db61eda609c4af089d2fae1d1839b02d62c8a43fc73d10fd2f8617883eb07012f3629c85fd0fae32bc5b5c5c5053e05ac5a88068880f06840d28b6a880b101c0428404972325a448c85eb1afe1f325b2c6110c1e01a25a6c60b0c1a01a2492c06500ce0f62490c32f065605d4075489d96ca15b601a86c489bf137c29344118d0632da18ec79f1a42104444e831d00fe02044c189d70e6e15b449087d70faa32b43898741188205dc39c8983003227cc107833105ce36fa490c3cf1a3915b618e841113ae1e7c3fb856d0ed21f541e789de8adb1e7c3fb8749063a10444eb873713a61d644fb868b04421b3c496896712a224846908dc50ff218e46bc80810036006444e87b70f6a0d7c2c5856d17c2279c389873913e61a7c49282e70f351cde36e8d12863b1e7c6e28d21179a1e7c6e28d21063a1d8415e8d850c7236cc36e8736925714ac65a47379a421e7c6e28411113a2d3418e8761057a0fec6c286391b66304c6c587811256266c5378a5918821cdc1eb82e70f161f5c65685cf17222a22495cd210f3e3714208889d063a1d8415e83fb1b0a18e46d98c131b161e043d182f10e6e24aa5b6c9510f1924ae38989931b5a310465681791a111cde18e83fb0f3e1cdc1a1834b0f72164c521473784420c7415e87611a42361431c879f1b8a36cc6c587810d061c4c1fd83e5113a10443d18339125622844b98967123e254449287370fa22a6c2c58dbc924b2db4353831f88c22ab218ecd210f3e37145a6808b0c9a0ff40cb81a10fea2fac6bc831d0a82120c2c28593063e2494609c6d71541303e1108afd8d162d1a492c411124a08ac3cc87950f3e3714690808b0c9a22543db834306de2f8439c874113662ac456f8a8f149a29941398afd05e20884023868b03c624ac0f28973181d24963ca879f0dba1edc1b1899714f62bf439c88fb83fa1b0a18fc79f1b8a348404581a10c9a0c742948b6b032e2fac5a6889d08221a0c18f86dd0f6e0d8c5398a6f14ee29e453a84610ba2) (ReplayFast.packedGroup 6 0x2c7a392c72500aa2522733ce4f0c4626ac5118e6715a139867378e6114d539be6d18e731cde299453086231c6629a42c5879f0f720d0c3cf858b0d0a0bac29b874b0fce25dc69f8d370d9a11ec2c180f31cf539be6d18e731cde2b443118e4e9cdf0bac29b8e691cde187c3118acb159e1a140f8858b0f3e15f43dc847b068634444968cf69d43162c5d64e6f9cde25d46a84e6f9cd23a840f8868505d6308c61588f10d5610cc7378317014a3ada737c34317da39ba75bc1f10d0a308c355802d0d521c6438b8c2b05d614dc6888cd70b160ea44fc8a311052203c757c25304322172750cacb13e625dc4ba897b1a6e22bc48d8ab1145227c44d882eb1d4239e272cc1f11a21368e7398a8315e229b45728eaf15de396455c85370b161e7c0f882eb0f720d0c3428d1110ee2aa472f8da314a93ad624286589a23308c61586ab1a220c5a751c0bf0acd39ce7498e731d453ace7348ad89ce739cc7498eb30c46298453b8e69159d3ace7498eb195de2a0c757ce6914d93ab63488eab8a6223c2754c1af0cc139d610f821b160939ce73a8e7315e13a9e28b87809d4b16342b14ea394c62b647348a789ceb3a4c73a8a811d3b29ac7348aec9ceb3a7453f87a91cea38d2750c5310a661a2c3a582eb19f61b3410f821b08fe203c7478809106a0fbc1c083a9074e332c74fc5d31d353a763d28e4f14d13a6e28d86589d331b14360829d04193a5e65285269d2b0e9c0f683129d27162c748c79f18153a3e2998531026e2c12746c8d719953a1e34a872f0e121f4c3ea8b511d0d3a2e1b58aa89d130dac54e4e8782f21852742c0cd0ba2154a741c5991cf93a0636b86c29cff0fac59b4e7d86d61efa727c9f312ee34fc17583eb1c9d39ee1f5833a9cf31a2c3a588f112ea1f9a73bca711ceb265c5078bf69ce728ec4e18bf7155139c639c86c09cdf2a9451989bb17ed39b63458ade9cd70fbc1f68b209cd30d4c3d44e67959a394c54e4e619416264c730480d901a0b4a732c97705e22312731c139162939865338e5314b5397e2cc8e489cbb0d1466b4e5b907e20a272cc9c314762bac7298aa89caf0254048865e9cab1ca43e94e539c861844307873517921f52728ca230036005c00c89049c9f0d1459b4e4d8d06230a725c2eb11e139261b587b89c8f1e743fc4e458e322572721c7d30fae0f4c39a4e41975627ca71fc8f112e9218e0d7881510c538f64ba89f29c770bac5dc8c2b11e20c5c66b86870d12033c06383a71012332c2f184630aa138e624f880f11b538de34188f097df2fbc3f54e3594b60d4c5384e338f5238c61a6834914ad38be17883389c5b097c3864e2b8ace10fc2c14e2995b217545674e278c96193400d4e259c1e11242c14beb84da2faa711c0e7079a0cb2710c34f069a28f270fcadd0baa2b4a70ec1990379386e43f806908de1b1a70cc2c50592078a70bc26d1bea1c2a70acdf50e11384e044850b1c231c444b3826e9c1f0114020858299f71a2c67d4e0d95ae17545664d7193e62a124ffc9ff16db2bac38a8ae49407067c0a849ff95d627dc5724321864228aa4fdc6830e2a1a9a4fbc6850d4d15b6019856c93e70fac3f549ef95ca35c453649eb806600c419749e78d3a0bf43cd49e38a761a6c3cd49df85fa1e6c0eb832a93a70cb419982fd041d012e04b804a92bf257c4e987c893b7275c30c856293af159c0bb856293a71f2c1d58a790baa29da4e7c06502a1272e019803106652726363896183a625820efc6950e161b0c0ef8960937f07c45be4983865e0cb414d820e92ff14e425984ab0b7211cc2b1495f92be1f224b9c4b3089d259e38482930e212586147820c92bf2a342ea8a8a92bb07bc5b7495b8df61f4a011c9a7004525664cf895892af26fc4ab4955935e25524a9c9bb12a5253e4e1894e929b26dc4a6494b9346252a4a1c997128524764c7891c922326cc488490b9326242a483c99b120d24164d589048117262c04548f7931623da47ac98911e900fe017803e917b009445e404b805e012a024c02f0091022e4c1808a8037006c04540198032022a00bc0170115008e4f3802292b3277c011495793fe008a4aac9ef0045254e4fd8022929f280c011494d93ee008a4a5c9e30045250e4eb8022923b273c011491193e6008a485c9d30045241e4ed8022920b27ac01148f79396008a47ac9c900450206040802280ff01fc0114045808a008a021c043004500fe01f8022917b25fc01140838106008a020c0410045015645e8054801f22f40074077922201da409c9111025237e48888de9057252c415481592962052408c94b102123764a588dc90d3256c434480f92b6203a438c95b10e121164ad8844907f256c41f488b92c2222a479c961128523664b088d891072584441486d92be21b2440c95f110123164ae88c49073257441c48f192ce2db2433c96710cd21764b3885c91df259c48348af92ce22ba461c973118513fe4b984fe90cb25cc432482f92e620ba45fc97312090a2e45f828a906f22fc41b48b5917e22d2429c8bf10a5239648e890a89a32534268443d929a10f20e7c94d039d1e364ac878c91c7255c3c648c592a61e32461c94f0f1923064aa878c8a6b23d429a488b91e214d2436c8ef0a6921ae47b853490d323cc29a44ff91ca13fa268c8e309a110f6462843c90cf230c21e48659182)))) (q (q (ReplayFast.packedGroup 6 0x3b1e34e82630e153b163018c409d3b0bac1d480cf06292fbe52d8993141632222ecc1af0bb22fbc74e4ec38036005c0214ec1862a05641c04ebd90ae220c12b8385014204f275dc6950e661b1a688c04709212fbe6888bee9d6f07c43418cd30eae3ada688c5390bfa347c6888ebb06a628cc6448aa49d770de475d87a90a7217f468f8a3319113aee2fe87d70fa60a7c29c8d1f142e0f645b5816b02ea172c2b4850b0e523572759c1f10d5d34462fe85391a3e282c6448a5a8bb306bc2ec8ac514d62bc429c8eb30c3e162c7508c1d01e6344436b8ae29a230d1417581f107d60cec45086831a213ace7278a6a8bb30de42ec8a3b179a2b1a2ecc5d917dd368e1588c1096d71f5c3e98b6b0b8d33366858ac097df269c50f8c8915352bce39a87d48bb30bac1bc85390bfa1f5c3e9829f179a016c6d585d915e633325e6c5fd0fae1f4c14f85391a3e2f345f7872f0e8601a40b581750b9615a46b6c50b1ab92fbe2fe87d70fa60a7c29c8d1f179a2fbc0ba806916a2172c0588a0297df0a7c29c85fd1a3e15a4271847300d211046b645d9853e0e9468f879f0b1636ac2b187b9017e05d4271834307b201a418a8cff17dd06be6d181af15062a042ec8e719c6629fa2ecca7514f229dc2e8852b0bb229ec74a82f11ce13a5653c8a770c4627ca738c977114623142a8868108a21b5c73845d985e2176271cc8e70a39176631189d5132a27cc2e8852b12ee25d44bd88a3118a23bc48d85510d0e1a2434285af0b5a1964231813909d638e20d7c1af0bb22f065e08ad89d0f1a343478b04978339a453145d99b4606bc55e8ac90a56298c56d8add05d639bc5e08e8715aa3a2452580cd0bb2224c44d88c3178e154c2e78e550d162b5a2ecc52b05d60c541d28b8f15ae17642a988f91d171a2c46145d985d60c541d4862b0c5217642d18a25135a27b41758317062a07b41d28b1f171e2c0c56b83ed04a21d4c1c387e9116a25f2743ca6305d63a1c72688929d0f07c4737879f05d60c5c0668a9f1d66292a737c79f06860d443dc859314952f067278a62851711442aa41af9b4606bc5368ad3051639a4577428b958e17442958a6d147228044e082eb0f3e0a2c5728e8914aa0d4406682d119822f040f288f91206187c46188530d022ae4023810d01e61b5c362889d0a8210fc2c34bc18ba214ac17582d11982079c0f688f9177222fc46189170b5e16b432c8135027210ec25e8b1485171e7c17581f110c229542c98e8b0f7106be6d18e6f051606ba5d9c5e70bc62c7a463c2eb1d29153e18b84358f0e153c355428b9cd239ba0d7c28b158a2b445768623035e27ca18fc5930f7106be3cf86230ba214ac4de89fd05d625dc4ba897b11462314477891b198216b42d78a53026a04e409b8593035e302c571428b85d60a2c4f986230c4e189455d89a913d22884567831f15962f045818831118e3a245248351019a2ecc21a8861198207b447f890311a22f4c18a83a919962ab4023845d0a36124221ac0cd06a20bac32a85e70bc6332c1d381ed0636224c44d88c3178e21442aa8c81086a119a5d9c6270c460bac296852f17663a1a744c79f0b26302a743c9e91352202c0f3885714420bac1a880cd062e224c44d88ad178e21445568559190211740d68b1f027a0e9c5f04bc187da1fa43a487531d0e2b325d9c7870a521e7c51089e91352187c32a854d0bce178c4278ebb1492164c2be847b16f1213e0f381ed19d9152e468884e863f1e7c31182eb03e20c7c2a588611765152e18f879f0c4619545d981f1144227a44d48351019a38ec4258bc0863f1e7c31182eb0a960c7c5d9ca490b263a243dc431f83e20d44066831711362f1c18f85588a971e1c0f8879f0caa15342a58ebd1492164c3dc834317653afe5d883169d7b07c475dc351062e226c4288bc199022ab2511cbbf0ab121861a882d1819a2f04660428b92f6246c4ba88ef12ee228c175837914462b0c4dc89f914622b3c29585d10c46231466085af0b5a1a0409a8139026e124c0d78ae105162b9c743872f0faa1f4c387817905220b1430a826f09c2074c363428b887625d4477897d19661a4c24b84990dce202c4048ccb16060e9c0f682d1051506be21d86850d12202c007886111c206bc32e84bd09d6127a511c9771c9e188c55d8a2315961b5c51089e913521e7c44b884d11460bac3da87b70b260d0c5248aad019a0c5c18a8c8103ce07b41d486551982156475c845d19953ae6296852f101139de2f18e9a9447288c4d5879f12ee228c54e8e770f0e1a145668e430b9e33045248eb38b26392273bc1f112ee208c5b88aac967314ac2e88b389cdf29ac73787a514d139be530862314be174429589d1132228241758e6f14ce296c73b88f9117e2eac46185af0b5a1fac3f38139026e10ec1f6874909ee3a1c41a8a650d12203a73bc79f1d661ee41b58e769d67164c73bc5531ce7033451e4e6f93a2264450482eb13e625dc4ba88c5115e23bc7568693196616bc2d68135027204dc24b8499101e20a441a83a707da0dfa6d1ce731b462b6c5318ad514f23acc51389af0b161e7c3dc8e6f15ae394c54f4e6f8686162c1758a6303e22b7429b86851a2222844ba89f307d60cec30f80f31839368e6d18e771501399e299880e9cc30fac1108e2e9b47368c7378e671cc13ade3558b03099a) (q (ReplayFast.packedGroup 6 0x17945e58969112e0bac1d587a9062a26fc57780cd15ca3a2452a4861835e0fac4308a6317823bc473782eb07563be43f58ef712ed3be617583ab03120e044588ef7912e0c544df80cd15aa3a245254ef194c6167c77b8345144a26b417583ab0eae3bc43f44ef794c6167c4f689ad144a0d1417583ab1c9e3054778c97712ea225c5f888af1d3a231c5e583810bda3bc442a8cca9c9f0bac1d5882b1062216c7278bcb0f9617b42f78ccb1737231c13f8b9b1125393e175896912c6225c4568ef10701218617583ab0bca2f2c4b188ad17560e041bf87e90fd60ac443085e51796258c5d587eb0c4a189c3f483ab05d622b41bf82b1070225b448d8969112e228c5f8859f18aa3bbc7278a0913a220ac581885b027a033c18c8553038a3bb2727c34511463bbc3f586270fd20ac444b82eb19ae3a74463831503ce03347278ef58a7e3bce3cf859317bd2186312862710c238cc53448618b3e2182778c2eb1d3a0c54063813c90c317945e58969112e228c17583ab18aa21841a989f914622c0c42b8eef027a033c18c855303ce3bb2777c52f018e154a430c5e5179625a44518c5512da246c4b18bab112e0bac1d587a919ae3a74463831513f228c40f380c710c13b3e3418d349c9f28144e6886188ae17663128e4e88af20c422b8b02835f06bc2ec88609d4f173c7534ecb8fae1f543a28b289767118424649bd8d062dc2430ca8110c229c222bcccb08ae202a430ca0f132e3222423c6890d0e202a2ecc1af0bb22b6c54f8a27135e32222ecc1af0bb2211c5358af11d9e294c6628aed019a0d444de8a3513fa0bac2cf8ecb062a224c44d88ad17562f1c43081e703da27cc313862517662c0c1f6837f05621fa25d9cbb319823bb6296852f1015218606682eb06a2167c6628aed1d960c5444d885111262eac4568a3513fa0fac1c0837f0fd61fa40c482b10c4a2c0c42b886119022ada430c189035a195409e852f10c13b8644d8851178e22644688b3b019a011c2308ed30caf195c6404ecb819a0d441d48ee107d607c457186d703ca26f451a89fd05d62adc7658eed0fd225dc45188c50aaa1a0422886c49ddb1d2c2788ae89dd71a543614ecb85d614b4297884f1d96178c22e88f90ab13b861a880cd05d60c5c44d8bc711262eac58883a7075226f451a89fd07d61fac3f486270c4a0cec19c8ddf01ea08644188b03106a203c6658bb308ad3b3e5358345154e1ea418f8aec97bf22844ba833b0fd603cc5ef4ecb962222b45d583390fd61fa46ee82190c4a3b3a423c5d9108e06ba641cee10e6a320a423c8471d953ba6461891f0d513b2e5548a3b13863222423c8471d963ba4505899314d2322471a4ee99d96211c1a98ed99db22a92773c4610aa93b2e4238ecb0f523b6276fcb8f136e321c37d87d69db328cc4dd8c889da711842a8878716e13b4615582b504613b3e408880f10b620d409e82b1070d3b2e4238bee88af14b422b85509d8b154434084510d8d3a9e1d287d69c9f13bc32c4bef8f522a92423cbef068a211a726c5291185390606385549c770c7c527484797de3b3c7278e4d1c76187c31386250fca211c6d382eb1c821f5c1d28cd7112622b47684e419d7a1c4c2e78c89063e263c0668861062e1e1c658484785d61f543e98edf074a0f442e786fb11262ca458888ad004a26044c4838106fe0ac44158835108e0cec19c80a701f20864407852d10c138ee7208ebd1c761bec67f87d70fd60e944bb889719ad38ee72089f30e263b84175897712ea25ec411889712362e5c35487870d0a395c71d89810e6a27d2720c7d5074a335c72088929c9b2fbc7678e4f05d60de47738ea70c3e1f947268ec511623b2c3eb83a51da30e0409789309c9b0de43a482eb0faa1f4c1d289250c06335c1ec8893052e22b41c0812f1da62a843c085270a0217342948e4c9d4f0de47738bef1c9e3a9c762897713e53b1644b8cd7074a3b2c3eb4ea78e920de43ea87d3074a173c3018cd707b2226c14b891b1d4e1962727c1e503e2393c75e8ed09c9f393c0f8837913e6187c7738ec51db13b9e02b80590df60f643eb4ec59d9a14fc7628b6a9db307c43a483790faa1f4c30183d9052e2a84769c6d70ef9393e0f882eb1db2393c1f78ed29db325dc44b8edf1d7b3b346d38c889c9f393c30f86251d793b3e76c8ecf16113b9636b89b29dc7033476ac4610ab13b3e4bb889719ae0e943eb87d50df63b2c7678977112e335c1d287d50e261f5c37d88231d960bac5cb8975191226044c48ed49db32c245f781f11db21894313861f05d625dc4ba8897115e3af476f8ecd19121bec3eb853f074a171c0978cff07013b863018c849dbf1f543e983a507a21bec18a8b291dbb033476dc31f131d3af64bb88971d3a25d445781ed03ce00ac175859f1db60fb44cf8a17142a277441a8b030a7e2dac76587d5074a0c540638ebd1d92203a76dcedb133e285c765853f16d53b6e4bb88971d3a25d44578d3f05d6167c3ea83a5062a0e0406380cd027a216442280f906753b667278bee9daf293418fc36b0f3e0c7a76ac6a90f0e38ea768c7d30df63b42769c1f115421ce44ba88af12ee34fc17587d5074a0e040c2833a9d9f3b4c3eb83d31d9d3b4e3018ece9da31f543e983d1165200d46d789b29d9f3104766c73913653b2e301899f18813b2629686911189) (ReplayFast.packedGroup 6 0x2e6e3638b3192c21c3a32ac5d70ca927a6573868515c1251e34e879a8cab04d42d744eb833e172a0efc169016203a2082c2eb020906be3a087d882171cbc3ec410587523752003c1af000e2a0c52b810514ea042c27581df1d2913ae3d28a7e8217001c0d78a83020a29d452b84eb0216077e4bb8d3f03bd194e1d687cb04fe0dfa2a5c3ef07da2c0a0efc79f0b161ee41a18e608217001c0d78a83020a29d4275853914f2077c4f985cf0c3e1954329879f0b1630746d58d8d0f72158c07980bf08f60d0c08a8451147e29cc085854b0911077e0828a7503be25a469f894713e5257e390895c928f187c3cf858b183a1ee4079834310bf0bc473d41df93e6077c58444eb800e39c210ec7eb07da0fbc3e687c90cb217641d684c916410416506899514f20de42f2810514ee188c2958e9512ee25d44bd8bf111de246c4af87cd0b5e16b414484c3075e0dec02a88c511c210ec373849f09d61962082ca57020a0d2c10e8a71147e0c7c53f41df8f9a1f241d683af03bd087671881048433134c293410594f2179450689d5132a295c3d48a7f07d604144b4896317e2228c69f8bab0fd21fac60a8627043a28fc178833b1c5e377c07a8219160620d4776880f14e6114c2a8421d8f3e14fc2c982f117bd041653c8a570f5229fc1f585e5141a27544ca87cd0f920eb41d7885f043a1fac4bb897b114634fc48d865b0cb2132466582f1067638bc08282191d72154a22bca0f002e006c00c8942843b29e452b87a914fe217c2f287cd075e0eb43e483eb141a27544ca86270c4a0bc40ef87e912ee228c69f833b1c5e03d410c821d08ad077e53c879f0a7e18943138713141a27544ca87490eae2c0c58f871f0e3629ec53e86d70d2a077c3cd485f947e0c7c53845a38bb220c4431885f09923aa203aced308c21c7c0f48ced0aa1001e0d7800700ea29b41a28a6d0b462b1c70f8bcb12d2225c4df8ae50f523a4c57748619cbe2aa22d1cbc115b901d600381af0b460d1403a465f8bca374203ac007035e01d42d1ca6314c20fac32b4075800e0bac0d783ab00ea2b241f5865f11262f4c4568bab12de0e043f585a31795197e704865f157a26fc7498ad48cbf2b2417583ab0bb62f2c77b896880eb001c0d783eb00ea195c4d489e914421ea4567865f11262f4c5d5896f128e1faa32fc657144227a44d4807510c20bac1d5837919ae231c4df81e715963a245248f110fd625dc4ba8bf1115e257c5e5865f07020dfc2678529105a3be4462888900e63c2a4c8c5370acd218617583ab07d6195c4d489e914422aec2f28bcb12c622b45d5837f0fd21fac60a82b10c4e393a32bc5d50c462f2c60b87ea830b13dc21d8b04800f001c53683450cad029e0c280a70279195e4308007158e29b456e81af0f522bbc32b8969112e26fc5984657958e29b429c87a915de0eac5e589911132226c46888510cad2cc67498ae48caf2b1c5988a5518fe173c2b28563017e114455c80470cad2cc618f8aa89323173c1758f0d0629001e430859f035e001c53183eb068a28944d689ed05d60eac4c8896912c6225c4568bab062a0e043f487eb182a05640508757031230424c8c2eb07562f2c3e584cf173617c40ae816307020c54486c897116117c62f888151219001e430859f035e0fac0038a5f0a722cc44c84ec1868e28f240fc599103d368e00c890a96630d0c7188bed14d126464c88a0905d60eac03a8b310fd625dc4ba889717e222bc66b831517960e041bf827b038a02842f48829105a2054438888910b607dc09e8ce700e6095a598c07513a2282417583ab0c4e1894598896912c6225c4568bab062a0e041bf87e90142368a598c61f05d60eac5e585cf0ca61ea4534879f0b1636ac2b18d8d017e114423d831514ba22644688488800f0d14003484d8032254a003cef50a72167c17583ab00ea001c32f896912c6225c4568bab19ae231c18a838106fe1fa43f581e701420ac4313813d10b6221c3a582568cbf2f2c2e782eb07561e7c2c58dab17be02fc598407585d60eac76040078b3e0bac1d5807512d2258c44b88ad17562e5c66b88c7062a0e041bf87e90fd6079c05082b10c4e04f442c885b107e221c06982570dda231443480071e22331451840758b3e0bac1d58bcb0f9617a45cd8f0500ea3c3c6fe89b880eb1fac4bb897512f6213444b88af12362e5c18a8381163e20540508ef911d2210403a818502fe034c32f810f008e1472787c9470f5227e277acf0f068a0bac1d58ef51d8337944b48963112e22b47604ef5943a26942cf82eb07563bd43f5897712ea225c69f8bf1115e0cec5e58381030a17a477c4ef593ca28744d2859f05d6251c7888bf11dea291a788c6250c4e0bac1d5894712d2258c44b88ad17560c541c0837f0fd203046d149478c4a189c17583ab17961f2c2f48b9b163e20b458189471e221fa44bb8975112e22bc77c83809e230bac1d5875305620dfc39188b1112e26fa5cdc2eb1735396e72d80d29e1f39a45614e9b8bd23a6a431cb1f10c62c0a786c0bf1b55218e31285d909de17a4431865e9e171ba412b4f098ea2095a783cac30a721592782c7a914613c0e2488a189e03226c428810c9dff335c4638efd83ce2c5277dc46d0ac53be617588c7062a20540508ef190b604f2737c009001a14d2430c1af10c22b745368bc1868a))) (q (ReplayFast.packedGroup 6 0x3e367c687a113953e8e045803100660f3c19849eb81160d0c1a489eb132d3e4e1af832e9bb70ee41cd4d1f87de376a599c015002600442e785f7120a14ac2a949b784d61c2a2b6c015002600442e785e51a3e008a045c99f0f2615b44e189b70ec21d7c04589cb87fa2cca4dbc7931f521fd22b6c9cb0686005400980110ada254c4db8b7b12ad3cbe5f886a30f9126de7c98015002600442b6895305ce3e8c3ff880312ae26bc30385f7134e24142958fb1136e3cbc389873913661a14461891f1f553ec63948f2e9f5f2dc44a546a3977223c435185509f5732fc4a549cb802a004c008856d12a6272c4a187ab002a004c008856d0692254a7d3c02f00663e9a7d1c015002600442b68f9d8f4a254a7c7c1a5033e0e7a4e5c99f1f1e270c00a8013002215b44a989cb079e255c7cdc7ff0f493e3e3c98f8f0c96193404587610fee0fec4cf4f8f8f261fe43fa87610ebe022c1fe899e9f1b1d847ce456d8f2615b44cb82fb13363e341f283eb13861fdc3fc87610ebe19340454f8d9f3615b44cb82fb13363e344d38793002a004c00887b70f721cdc36b85931346242c4d9891d06963e3a7d0c58f18593e7e75c886f03e93e6e2b68fa1132d3e3e02384611dcb1a0c1108e2f11422294611887b11a22d0c353823509221b3c38982cf1dc3145c6864c6b8d0e1a2440447bb83e23b8418b456d8022004c00a87bb12ae3e344d387930f2e3b942b687b50f6e26cc2c983431346247423080cd18d63e3c7cd89929f1f268c1738ea783e23a9a772cf8f1dc93e664c48981004a0c5c74e884e98e331c44964f8f933e3b6c7cf89a31f1a269c4cf8edb019a11840088013002a1eec4ab8c6b0d061a9c3898f2f9f1e1f52753c46116e20c5c3c38f2e977b2ef42ac4c6b85ce249c4948bc717a60c5475385588f770054009801112963e344d38faf136611847d58fa30f761e4c1738015002600443dc8f9912b23b6c1b480cd121631ac0f887c71d7e1aba7cccf8d134e3ebc4d98fa30f760b9c7cc4faf8dae1eea7d6c08709053eae7d187bb1f1a269c1738015002600442c9858f134624744d780cd0bca31ac7724fa98fee193432583fb011531ae230855912062f4c18b81f118d53e8e7d483431f453ea63dd8015002600442c9891d1f3f0d44635c6dd13251eee3c98c6b0f2e15b44d98f8d134e1e4c4d184611f52226444d8b3b178e3e7c7d589931f5a1eec2c785590bca26ba7d6cf8d134e1e4c3cc8015002600441b685590b9e176c2f28905135e18bc2e3858f1ec216027d5c7970ada26cc7c689a7134611840f886ab0f0e15527cfcf8d134e1e4c7cf4fa99f1a269c3c98fa91f3f03344c785931f3e1eea7d4c7970ada26cc173802f002a004c0088033062e07c44ac899306d23e9e17182489f4b1b5c7cc89b29f471e4c3dc4fa186be267a7cfc36b133d3e763af808a9f370da44cf4f99802a004c00886dd12163b3c4d14f9788c6116c58a4f959186258a7c9cf8f0fad3e4628585ca9f1f004c00883cf077e0c127c6c7990b1636ea790c199037d342e2c48f208e6707cc68547318e661cc40344f8b81ca0cb27c4c06500c61d1a610cc21091d3e1e1ea83d700d12dce3ea87d307aa0f5c5b94c738faa1f4c361817918e53e1649686d09f070f1c1e48b6500d2138c3e94e858a563a127c0c1470b953dfe0b683a09efb0e7414883a29ef70ab40e582549ef335a41d082c31bd13d3e34087951e9e1a9a7bbc823112e1aa47bac789062525fe29c8f330be6077c2e3897f0b953dce0cc81ba9ee312fc2324f2b9e561a9a7b7ca270032005c4aa4b1383d62c4a7b6c3b10e421f2a7b5c68905da23c27b4cb1111860cec19c868d01ea03dc5a04f678756176c7b2c315177f2efc2a94f6386ba30a27b0c19b02013d7e27c818f16053d7619d82b306793d6e06082ef062930262b2856702f23022708c7971c213d6600c801b00813d5e0dc812c9eab18a46284f53806200d42b54c7b8a4631ea7a8c5830a1e314a7a7c4510ac53c0e04a808f1e053d365cc89b2999b1c4c3948ccc9e97149433f4f498e721f4a7a3c2e1084d3d1629585ae9e8702bc0744f0185c21e024c6c1c504f6095a19bc1c903ed009e0148027066e2e5c780898c9e83258c45f85ac9e7f22d44b74f3d8aaa3cee5e388e29e7306e433c4f379b56159c3028f35887e11ca799c5390be61592773c0cd1dcd20ee41d862c9e6318142394f2f977e155264ecc9d0e5e256a796c5950f713c76721860d1e393cae59d88c09e5307c41194f27819a320264fc099013a1bec33d4bff8e862ffa64ecc9d0d2a1cbc01980350d8d198e3318c9e9e4b00c401a89a70c0e15aa331c099013a198c33f4f238c0e3c8629b85649e3b390c57983d11699327e04c809d0cf926ae64f8011135617dc29f8f1d0b8e06cc0a84f1f846e08cc15382d29e3b17dc3178678993b2e3c1e98c9c9e3717ac78cc3af0f993c5e48c8b911d36332a15ac2ab056a08d278ac3ad0f953c4e11a823305020b4a788c71d0f953c3e347821b0d9d3c2e2208f0589aa11ca77cc52b0aa13bde09783849deb1a444074ea98b1a159274ac1cd1e153a2626a85ca9cf730fc5e54cb986a232e2738cc3f0629323e3aa847f191e3142730cbab1c9f35445514e098b2634226eac8bf1229374650185ca9823142425b44eb89d617125e0c7270d81) (q (ReplayFast.packedGroup 6 0x2c4e589835f1992254a64ec17303792f160b68152962723dc1e78b1305c60b843ea801118821ce44e981770fad2c4e00883cf161e10aa4f5c32d06620d8c10749c380223c724d9c46308b62c4a4aecb6f12ba26ca4ddc21f1da21b3a4d9c1e9162926be0f582ed062d264e0668992934f1b743df49a39cf62df24cfc0471a22061424649978ed619ea4c9c461178a262244fc047113d264631587ea931f1d643fb431b8766032418d498983e23a9c3c48b7092cb1d2c3f4490588aa1a1c355489f88fa1232358c5c50a261c2233bc6810d9e0e6c4b2892c8b4706cc33b40118022267a276c2f50a5e23c20c2c4ed0a3d022e2298b1480c3176c3e6405d8a56176c2a940358b1a2642019c4f90d9900c61358710805f0b2c205402583da3bf200ac45b101d004e3dc87b50dba0dba008c015002600440198185132e26ec670894305d200944ab83bf006233e44f58d0f005e241448e852b019a1e7c2c787b9193a0da4461890b11260c5c0f88f4c806306140088013002a00944ab83bf132e26ec3eb8db9006633844a180350062168c18f891d13220d1c38982e90116017400a801300c200444d38615019a1e7c29f87b90f6a1e6c1b486b10d02242c4d981f119620c5a2d1c9af077e1f5c2e78db90026004400a803319c2250c174808b00ba018476d879f0b160d1c4d386151346033429f879b0b461edc1b4890b1d9a1eee06687ba8b471a0438986b11366118444f8558804b004c0088015132e26ec3e080250046168c2c5805d006a00c403085671ea614e430c45a3806a00c42ca8990804b265c4dd85a3136600944c089ae90930434424833c93031b5c5d740258026004400a8033030a265c4dd8ce11286263c48e80cd068e168c4d985490f823e344e1805d00c2194430e879f004a265c4dd879f1f1a270c045801500260184008861f0c46241429f85c518be171c25b8f6100bf14242c340258bca20040098011002a00cc670894305d2022c4c48981004a264c5d58b111bba1f9c3f58ddf0e920f9402f8919122e228c5f88553104e14a462f894c80bf152402f80150066196428b86d70f0622743db841b05b636ca4c9c5e5006a00cc4b187c90e2636ba4c7c997063e26ea2d1c013002200540198185132e26ec67089431f1a270c1748989130200944c9891f124e24a459d8c2317562f1c48d8bd312d636ec485834503e20c5c18980cf019a0ec44c789a308c200bc4d788010bca37742a887c90b4614a41f88ef2805f166c01749938026004400a8033030a265c4dd8ce11326250a599ce710f95264e59989931b770da436e8fa696671a0c00a8013002207c47d74997830a022c018803319d2265c1dc833093571d44418499b87e60cec0c687ea93171c7c75984cb0f9115b61f980f70675134636c86c8892b14e42b443a78c461fac2d783e5025e0e720c2c56d030a0054009801112a6255c7d18ce9128506160088013002a15b44ab899b1f1a270c7d18943135626bc1d38edb030a008c2c585371b7506161a3862307d60bc44c48981004a17442958cc105a223e45d58b11117e230c3f6833b0b5a07246ef80f701ea06121d3c011002600542b689571f46250c7e18011002600542b689571f1a26ac4c58905179a269c7d1894313363b744d789c31db6004c00880151f46250c48283eb05e2022c5998315074a1f5c3ea85cf0e260e9c66088f911861a043cf8cb6874f0bc418a83a7062e3a743cf89a3092a22845dc855908ba11847cc89b3179e264a24ac52f0a5a0bc44c48981004a0cec19c80f703863bb475c88111026332c42d888908ba146c053855911f223fc45684d1070e0ab44c6849516052cce0098011002a3e8c4a1890507d60bc404589891302009444c8893113624f45d58b11115a2f1c19d833901ee03d43cf853f13461e6c34088c30a5a2ccc1d283a707521f5c3ea85cf0e26156422e8461105226cc75e880f1dbe072c3784b338a5a26244c0802507020dfc0e582ad1dda20444098b0310b6222431280a70fda014c78449ab93360bc44d5858f0026004400a8fa3128627ac67c802f123a033464e88e311862f1c4498315074a2ccc3eb4c9d8026004400a868b129a327434189b2805f0dac01749ab93d6005400980110a5624142c7862f135527ae00a80130022008c2ca8f248adb266c7c6856d1c9a265c4f58f93137527ae7c689c313d62dea726c9c3002a004c0088cf91c9a2dec4a94e4d8b1e33e41788f57002a004c0088369121633e41788baf075600d401880150026004436b8fa51366008c4df85670d0639344494f57875600d40188015002600443df8fa50046159c3c887b8805f00c40178f5699f300c40178343068e0d244c789bb10af166c7ab456d9f1a270c4cd83eb05e226244c08015002600444d7880119f2250c32b83ab120a15b45e58cab12d2258c44b8d3f175622b46ee8c1507020dfc1588b0310ae3efc4dd8fc11f870d1c76d4fc1862a0cec0ac80a69f7f27ac62d456d802a004c00885e50ada14e40114cf99f1a270c400808b00620054009801100663e4c1978cf912a53ef6197840f06613eee218849c9f7322a419e4fa985b6109a7c6cf8d1f721e847d44fb99f1a36127d5c52b1f553ede3c887f49173205445c83b49f6b120c2c34fb38c9217127d8c63f0ff13eae0668f669f27022c01880331f25) (ReplayFast.packedGroup 6 0x3fbe174833c8643158c19085689fdb271c046898701ee03d45824feb8a6e15a27f4c3bf0fb5365e3128c5096332c6451986631b2d369e2b585650a7611ca695c09b013201ec03c8d2a983f0cf460f823296332c6450f8a170d42369a695c4291a5610aa7f3ce5f185a03a26d3c6fb00ae016c3cf8dab0b163e0c18f8c2d08e633fe00f80e897070c7c0804b1980fa01ec03c8a171fce28dc5c1845719fe369c3ee809b01322c64214842b077e103258cc3431f920ba458c8fe09fcf369c50b8663144e01ec03c807d0bca3f9c1a1835f06d20dac22b8a0b140e0ba40f88fc91a2e2ddc7f04fe78cc6289c400809b013210a421583e5074a3f966b187e89b4f1a0c3318a27013a026c3a48da7146e20043c087131f96286a7f1c5e50f913f8634186ce9fbf1c543428ce70d520e947eec1e506553f6e3cf879a9fb3026c04b824903a2091a7ebc44709053f5600e81509fa717bc3e64fd18bda11742a84fcd8132025c02b812d025602bc0774fc58b5a1f2424987130e11338e67187b688cf3cbc2334d958a8a1e6a59ec54716793626101833098ef25dc4ba88a317e231dc2a84d1d83ca08ca681c7990a8632f60758330963b12cc2e246638cc63f146c44a2f8356196a507c449090525c63e98a3692b7053c1d048e98e2a1aa2078c12101e101d6507807510331e94519451d91d2147237bc5db0f9101d603a8a2b0dae027404d878300ea28ac34a8d95146e01ec03e89710ecd01d668e858b143e286c68e8a0f0d0201d4517881916e2247c2c78bab16ba289c37b895b146e1c547e546f79a3a163c5138a2f0d421bec507868100b2016c3898747063a28ec3a587e70dde124c58e40759a3a283c340809d013601d43c087130e5228dc7e5858f144d01d637b86dd1416347423086fb141e1a044e3808d130e1d243ac87690e0228ec3e98a370b1e289c7e58b1d0bca1c843f38fcd12ee228c2c9855900ea032c50346f79a3a283c340809d0136163c5138cbd0dee1dfc38987291f9628da37bc09d01361bdc3c24cbd9a3a163c5138a0f0d02027404d807b00fa32f47e58a37063a340a7e7c44508ed2c763ca8b1c9a53053c2e54d1d8f1e1ed436b8a2b0cc6289c3c787b50f721bec50787950d02027404d805b0dba282c50d8c9f0ac6287c2308d1d146e3f2c38987810e923f3435581f11a513f3648f8b75171934767e68a3b0f1e1bec50787950d021f4c6d3871318ce1a9c23d891f175634727e6c663144e1e3c3da86fb0f2a016c36b8a2b1436327c2b18a1f1f9a0c7451b4fcd941e1a045a98fcb8bca330a5a9c09d01361c4c38a8b52998711843538b3b12d61f2264fc44508e52d1e04d80991985283e5078a370df61f4c3948a0f146e2d1c5198c9f1f8f0c7451d4d5b888a3a9a64fca0f146e2d1c51987dd1b2a28ac37d87d30e261f5c04e809b00f601f43b387830dba282c1d2807b00f201f450b8b83077e0c7c22b8a13140e0bac1a88d82968f283c6998a36941f3f1c51d8a0f146620145138639193d283e7e38a3b12e3285c3c7809b01322d1c507835f185a1cdc21584290f6e282c1dc83e50dae284c5158a1b12e20d2c0238cdd1dc92d1e3e0809b0132016402b8307168e356c7a7c42907f20f825a3c31f140e3f241748347168e01e403d807d0c8639443c786fb0d02026c04c836914163d3c21387f7074a1d24367892d185632e418a8f0d143d3d3e1a382e90df6027404d83e507f21fcc19c8a130f061e044508fab0dae1ecc3898c23143e3d3c5154b478f1e1a046c287f90e920f945a34fc98136025c10b822114160da436e82469f8f1ffc4008a33144e3f162c786629df714ec77d4c7788a231dc3e44fc381ca15927e0c6ab0f120c5a7dfc2e30ef93c1657f8f049f5f2a5c6bb8a909f4f05dc64b8fa5803e03aa7d1c26d0e1d3e8617d832b07870f041e180689f330bf434c832f06561b0c362817509c60a7c03447fd8ffa3e4e3c7870a9f231e4c1ce83a302f20a440344f8d91ca25ea7c1c5371f053e1e34c86c69f07162c2b14f7589ca05e40344e678a62399a7accf530c1a2d346208f57878e1f527a9c7d70fa60f2462043d78e6a0f5c3eb4f4d9046225c7ba86aa99e31c7c6784e9b9d36196432d851902be2c82792c79f1f413c761718784927f22d449f4f098be6342a77ecaa71de71ffc55446af805a00ac3574edf80aa25243914edd8a723e446574edb940e006400d8017123903b605a80ec96e70cbc05a8920802300445b94ed180223e0a766c0111f0d3b2e0088f5897ff00445ff473180221cc2579c01115e5394e0088e5298e700446394c09802230225b5c01116d53b0e0088eca990700446414ebd80223b0a70dc0111c35390e0088e429c2f004470b4beb80222faa040c011010138560088e1480ff004403f404180220102041c0110105010e00880429c1f0044707404580220112712c0111c492c3e0088b0e9bff00446ff4b6580222d9243fc01110fd2d360088b4c9beb00446fa492180222482656c011195932660088c98988300446204bf780222fda643c011190d2f260088bc8991300446444b2980222ca25b3c01116cd2cae0088b2a80d300440344b2380222c8a39ac0110e692c9e0088b269d6705e40b6839e9d4f138c2394e7b88e615a2726c4d5096936ee0b5815099f3181c3e94cc9851e09ba658c16f084d))))) (q (q (q (ReplayFast.packedGroup 6 0x3f827fcc5fb0b953fde3878709058a09ba7fac0570032005c00d89069fe71c24386869d1fe30b0c13743d780ae0f5c3e94efd9dfa2bb27f6c05710061ffc53c89c315013f6e3ce87b8934f0da44d34fd98a12111c25a4fd7804212bc1384fcd80ae12ac03485f90282171a7e5c3030602250a6b5c19b1ad53f263a58a7c9f8f06e433e4fb985ae1e027d5c2171fc13e8e170842a81ff03fc03f4f718a0208627b3c97516113d861f582f106813d7e0d986789e9f001c5374f2d80ae19ac0db8df50f0102ae055813a9e471c4c2084ecb91463be275ec58f0af93a562308c669ceb0fac715c8f112ea1fb26afcd5f11f938966118bb90d4e1f0c2a84e1385e229ba6e9c4d7096d36c67ca87c89b4f2a3c0f88a589b2706842014d7d80c618726b5c0b702a1338e02b87f919c61fd26adca89019a290269dc057002e3b2a32fc65f157a176c5644b178a5a07ac58b4d2b87ba17342e2816d09c21872693c17507c5340e32587630fe933de3b287f699df015c00c801b002e255a671c1a116b53356164898780ae261a431c80110c51eee1a887ba997714ac65d46579002195a618c3071861332629b8d028e671c643994a338f1e28ca30bc05702d201a2309c61300ca185a661c683198526ce01589b299770bac7b3484f8056213a618c7dd000d2fee01d8e74971b0bac7d54b47812235f2599c53b1c5528ee2898e12946f1a2c67b4a338f2a3892515c03d1ebd289e34e8fa294471e747964a1f8b123c8a218c4311ee1286e13f8e94942f14247eb46b78d6e356a509c1d31991282e05b8f60940f015c6d849c780ae30c24c3c0191d7923de429890290270efc3eb466387ca1fa205cc3eb1c5d02761d280bf0659016e180879a80af015c5c6805b1b2628aa04dc7a10a6e1e6a046c6430b8901f631185d50cb101ee6ae85c480af016c51587130e72015a03cc04717f6345a02bca370172285c02b805b14560d7c02c879d1a55016636b8b8a80af015c02c834300fa01ec03c845701360d1c04e8a0680b301f403d807908ae0d24519405799de28cc0468a1300b201f403d807908ae026c50f8663144e17943e0890311462f4c4b48075142e28ec65d8a0b168e015c17483a506d632e4503407590021f2202cccef146601f403d807908ae016404d8a1f0cc6289c2f280750f3e204c6b58cc0902733bc519809b1ba6281a0eac6d7124502366778a3300fa01ec03c845700b2026c50f8663144e179403a83ab0f9e25a44518897011a14a47ed408d85d60eac18a80c716fa079474e8663144e179402d8a2b00ea271c04689870aa2114436286db1436282c7e884531dfd016602c80b999aa28ca059c3ab16650166173809b143e198c51385e500f601e403e81d5003a007c059830301720bfc509845707561f3c4b4889700b2281c04cc0cd012f0d1c18a405980b628ac03a8099012e0164091812506da1ecc106889c83ab016c51586d703aa1e4c67141d59b4e198c513809b143e179402d8a2b00ea01ec03c807d08ae07547a78a07019a34ec36284511446369c5058f4f140e026c50f807d00f601e422b8663144e0b9c1a880cd0bca271c4c38cb91a4e37641d583b103ce284c18088f7085a3ee447c88ff12062c4443d88531436011c086822101ea0ce411a8813055222441694d3b80b634ea7dcc0cd138e02344c38cc10ab2213c22e8a1a9e9f026c6e9ca1706d602726d3c79300b628ac5e78a169a4f0b9c66fc3471a2d32ee65d836900ad02762c98fcc8137016c5158cd51466027403d86db0136025c66f82471fb208b265dc05b14561b6c04d8097197533660728361065d33563318cd49977082466c4c4f87561f2a5a9c35b065502765058663144e0274519880516330d343d3409d8b1602724b8cfb91269027602d8a2b0dae016c515809d013601ec03e89230f0a1e0c39387668df71e7472f43218d063f2a02dcb8d0642281c2c98b8d1ba60c84503805b1a4e3f3202dc97100fa01ec03c8dd308ae2d4c65d8b8d0dba282c58c8a3b19a624a45e981f10f3a1bec350805b1b4e1ee405f8343189d374e58c8a3b171a1e741908d53140d2d4e5c68b191f8d25c637d871316a625c26e7c1d3041d34ce1e287d89a3302fc1994ceb84da1c2a5c6ca330cc6289c5c68c8b146d2e9e29f8ba680af026c04c805900ae3d3c2154b8d9a6628ca40ccbb91846374a19fc01d01dd0c8658c8a3b0cc6289c1908819146e322c519879d1252208448f8b1116ea1a0c50b8cbb0dba282c50d834b1f922e3402386d10e9213ec11a823308fa0aac0f48fed1aae0cfa66ec61f11292d4e58c8b531475206640c8bf51465206650b8b1914761bec3e987d71fe20e94389807b00f201f41e7845705d2360c6e78a0a86431a0c1908819146e2c6451d8b530d5120661908a3700f601e403e8cbb1032115c0f88a0b0dba28cc1aa8cee90331a0c1908a37163228ec5a986a708a233ac3318a2719ba28cc402881899bb1bec7c14819864228dc58c8a3b142e1a0c5a986a719ba206268ac75907f21fda677c66319dd0c866758683163228ec35086fb1a321f4c38986a708a214dc1904ceb8df6286c50f8ceb0d06345465f4ceb943e1a0c58c8a3b146e2d4c6754cbb963228ec350809d01361e0c3ac8cba99bb2c6451d879d19ba30b27f8ca1700f601e403e83cf068e115a6e9cdd30aa1) (q (ReplayFast.packedGroup 6 0x19426a90d921b706940ce85c8a1b3007400c89c702a20b0c2e5879903c542860b4815084e7021c850808904e61032866d0ab15de4334578509f93fe430c4008ad4a13b29e44008a8284e7427429c90a10112021c00e8647161a171476e84a30a1a05440318273213d43261758c26a13f008423986bf0d321b6484f87930fe94276010909d2191435e094812b02de03ba86ac68b0d9d434e3458ac0a1a3088453150cf8a7e3662864c08721420224864840ca19b201456e50c9a142021c010801d2192432e0a8806508e1426684c8abea193191c2e450a181120c048508edd072e432434c86bf0db2427a864d0a10a72008423984d5218f19042e250c58112021c20550c39cda430635589fb217f29f40f88a66a17b1e945738ae113f62bb285dc4150f0142ae85d90ab15d942ee3ff880315b53e2e1ae8f8a9dfb3bcc77e4c4b95ce2b845768965189627ea858ce6d21621e9485cc74b15cd42de3a58adea143190485050b59c6a1eb2850d0b3004211c426a86d90d7e1a64180808921421722859c02108e942c63f4897710461aac3d28ae0a15f022484f50958c8e4252856cadd15de322c57850ab90022b62854cae713f62b82853c2e50f0142961108da4a1472b8c4fe8a3514d62a04141c2e9050542861cb909f8456078a736c6831cd942762518470a1371fac62586a6a133179456a50978f922a6c2f28a9ea12b17147b4c53908e93a1e26d847091eb051c0ba83a0917b3da446183f11d0d15e60a3879f0f260de429f85c70c3e18bc32285790ae2417400b8f6f109a200c47a839d0fb222f467748f5802e00fc1e1817102ea115c0928cc51db522f682e8803002e23d445e815707ca1fac4ba897b17e2246c84a80230aca038c0738edb198a115a84ac8030bca316c80087cd0cb20d24264901ea12701a42558e14a12306840cd83a2a11f019403383e0963b151458e508d87ce0fa4581508b841242261ad8332831b1e542c185810a1e283a087c1ab0cb606340875087843e1d3c36750858c7618dc82ec01920b92c5e5b88eef0ab22c5c2a850838a723b746ae85caa1031e043bd82b9051a1b64172507f874a41043e68ef39de62a922c2c06920821612651c14d195d055629f854302da328c0aa84e509ae289a83ec3af0f9d41ee17c88c2a0f302fc09650778f2e0cba83ac1fd113941ce29b858d1f8541c61028332a0df039401a4e63826a398a836c3ab189e3cfc1c0506b8ec21fda834c049047d419e2b389d701d141962598708a0c703345428cbb154d41865e487daa0bf0af43c0505d802e006c4a7505b8f061dec14c82e4a0b321c4414449189663fda0c2c48d030a124282bc06908de158a82ac92101d6018c107505397e236b21abc3570f5941462cb8ffd0ac9413e101832e9f9b18d47e6504d86ce06e40934c35986a1972825c2ff05fa253a824c4e52092109c211817306d601a4149839f073632d40c983030bee054a824c4e5053201a40b68eb3073a0ae4180872904e1411e386870903c209ba4d5c753135541164018c308b0b0384196457f8afe1612821c5db0b6541061e683cb00d140fe6d58f8302ea138c034503ba076171a81ec539195e40ee2e28147095601a281cc79f0b1636326f9c3c71be540de1a78a429ee719fc7b98674a05f32b481787d50fa6183c7664a2386be288a1c1c38707060bdc17c83af075a2c526d2c74b1b4a33ea81ac1fb065540ce3eb87d3205f1cfc7664fb18f2240bc3b0875f00320ff47d8503184d20062817c7911f6e1fdc0d2863d07f60062816c3bd077601a2815c3c9078e01a2814c4971641409e7a98cad078e2d925afc68519ce1c545af502584c20e6a811c75b0eba005a810d0210d361a7448550218e121c3c162875b1b453dd656c85d1159d015e02b8f749f23015c7c84fa180ae3e827acc0571eb13d4e02b8f529f33015c7cc49c380ae270a008c05700213b4602b8ed09d9b015c7664bff80ae2ffa398c0570e612bce02b8af29ca7015c7294c7380ae31ca604c05718112dae02b8b6a9d87015c7614bcd80ae2f32641c0571905386e02b8e1a9c87015c7214e1780ae385a5f5c05717d5385602b8e148033015c00c401780ae005a00dc0570035389e02b8e269bff015c6ff4b6580ae2d9243fc05710fd2d3602b8b4c9beb015c6fa4d4f80ae353a656c0571959326602b8c989883015c6204bf780ae2fda643c057190d2f2602b8bc89913015c6444b2980ae2ca25b3c05716cd012602b804896b7015c5ad406980ae01a2591c05716451cd602b8734964f015c593501f851222e25e2c3a1073606745e2501d8a5a14bc5a0501b8e521c3280cc0570bfe17ec03448e98d0a23a280bc29b042540560b58152a0271a5c34c8952a023015c76687d5053a0cc2426c05700362132806c057201a19343258016a01f1c54661500d80ae193432580191c4e254a805c79509c613942b4500980ae18e445b8d8508022d6c6cc85850a8604021e1c0570785401e070835d13a540162f288fca007015c39a870aa00320047f14da380ae006c6d14ba78a7e17345d385c51fff05b46b54dc9815e040261bc1a51b9126ee61b8b9e876f11fc28c848e85070d14110868303e21aac48f892916ea2c444108bd31fc21b4419c833d137608c4189831709f6062c141816110620eda7fec0570c0a18240344ffb9a72) (ReplayFast.packedGroup 6 0x2246ae847721b544b6044840ca25315fc6b585cca23f01ec3f785f309c244340d287f30c8e444c82f801b08e544363f7853900f6436c00f844104e5436e03d8fcf89c211ca744c087033a35742e647ef80f616fe270847888ef007c139c5cd021705b40ce815080f709cc03d84771d121acc35f90e1021616fc23690f30fde3f3c8948083227d3f3e81e8caf04ca0e2c38587f18ee20a823f7c5390fde1fcc3f8870b07261e6a3f7c539207a32bc13283950e161fbc62f410b82160f1c1e4838900d2135438745bf9f9e069423b807b1d121acc87085bf04e644ec8968513003644fa2dfce890d6611dc03d8fcf0fe61fc4896870b0b7e0e4c62f4fcf88ee01ec89d8fce9fe30f0c1984e8988ee3fc429c90db0fb20f1c1e4838b1d1201a286dd10d1fe211dc86d914300f609cc87991290a723c2c89685cb0a260e5c00d870f226e1e3c88f510d88ee436c03d87f32219450e23b807b05964436785912ca1b7443c7f8c47700f609cc1ee90db1a523f3c7f8912d0a264432896c7090e1a1e541cb85ca9fe30b2c57f80809f9f17142e48795072e1c3a23bc7d308ee3f3c236827321e601ec35990e11fe228ec896913f8dae44de00b80baa25b3f3c879807b08ee1acc87082731fe228ec3f986330e16444c1379105851a1e027f8d0e1195e38140a880631fe21c2c3ac840c9f9f01ec23b86b321c209cc7e781a51476006c4e74fcf80f611dc3598273163a273a702c5471c0a005a782c19d00fe151c2e349cfa27644b423844779f9e09cc03d847721e61034139807b08ee43cc7e78539161a006c88787f31e0a273c2394fcf80f60b2c782910688ef0f7486d910708ee44142e28a3b0a263f3c4e7c0671fe511de1ee89cf0036172c23b8795225b019c7fb5107859638b47f9407b8fa601ea05dc95321961e9203dc07b0dae02ea7cecd3912c902ee139807b0d7e02ec89b912d220e44fc8a190cb225244447ce854508d6172c1cb838b028e01a417082a0a2872cf48a0854512a6255c7cd894ea2832cf488885c4a27f441c896840aa20f0fe4883513781120b0c15e91011aba34a42e580810716051c2359132a253005c2858d298a8e34a2883d12d07fe441c3238a06a20f0ffc8968b3d2222441a05dc7d3017534c682082ff1a6102ee03d86d70175449e5748d7714d5431e175906ca167161c2be8593141502ee05d912d081a02246ae8273220244a403d86bf21661e4c2e285cb21423ef489350b3817601ec13990c72166449e36c862f2213433487150b384e601ec05d90c7017644b420680891aba09cc88082cb225201ec35f90b3221242ec3179112a2130ccc85085caa18f44b420691010d66431a7d7cfaf14b1432e866863120ba006c00b910919dd02ee894807b04e6432c29c846f210602ec3f787f10b8a35742809111028a449a05dd12d214244a403d86bf0d6609cc863879b0c8e1fcc31980bb22260c1482090bb0665432e1fd912d0d66432c89b87f1227b171489dc4d5088211c289cd0410661432e2a28547220a44444ab86d7109a432c3198c8b1edd432e86585c8a26f190c8635129a252101289aca9314fe0bac1c05133854201a2898cd39146d44a689487f3225a191c319911320be100a897c5450a8e2562896c0871aba436a71fc68b1c7e2592895c965154544a613991290a8a151c880807f080544a62e385c5033a3574890c0890805431e3cd85c70b8a02ec888407b84e60f9422890c70a7243cc03d9083029e0e2c3ec91110b8a44841fa83f92135449e7808068a137187c317864120ba006c6778955129a2444400909aa243431c29c807b04e6420c0a791110b8a43cc890840b005e022415e9122a24b1d2c3f651238c5e4452890c3ff220d447e2c58e0ea17b114485e51119aba11040414da79b4e29ba03dd0c721e6444403d840ca23b0d24541509b8d0a1c5484d511b81120b2c15e9114a17b433485687eb12ee208c85e51198e962a8a03dc2cb057a01ec044911521f6420c8508f32a22f4284841407ba18e14e4044807aa1531ffc8545115a2261e02888d0c72106067488886470fe618cc889905f0036005c0a8806508e5444e26d8526a223431c887c5391e16171286cc2110541431e86c83dd21b611d42a290c70035443600d8474a217255c4a791098ffe254a883d107140d436616582bd21b12bde57b8aa4a1b343643c051078c8e1714882c5450a8e020a4e7c01b002e273c23b51039b761f62850c0b12141309e61388b50f1944062a28547010143f60038a84a1e32b945638ab915e22db41908adca1b3136c23c50b3857a0b2c87a904084e709cc85990f30032436487e86990d7e43c287fc8230d4d07fe0ff82a0a1fb09cc85990f300320af4165802121f311cc87ac4db0f01436613990b321e6006416182cb0a72436434c846f0e1643d46ae85c500320b2c15e90f921f719a43c050f98a4e1e02879c1a5033a32ba86cd0d921e543de0db8068a1eb14e400e85652142420a879c0852166008400e847300ca054484150d98d3a4382859c2730042436485986990d7e43c400c814d034a17246ae84ab08e143c618082c721df099c0f150ed87fe100400c50eba06e1e9a874ca6515be439e4b290e59a7235da86cc27321b1438e0038e331525438616582c30e15437e4578c26a1bb312c57750d9804211d423886990d7e))) (q (ReplayFast.packedGroup 6 0x1acc4e785390d621afc334911321f5052e64886b3139e14e4358846f0db21afc03d919922260f6c0a58e8922d5052e042822b0a7213ac35884830ee21c148b5814b0336064c899807f085241040f183750f262fa21edc6d9010a08ac29c84eb23361dc438283db22d7191465743db829644cc03f83db05fa078a87dd16d233509be1378f0105220b84335842684df09bc8b582db21f61592334c5390d6245b43858fcf231232bc334856522fe281a334c669233546268c48e1b04be446a8cdd0810e15466631a8caf1d12064c8cbc76f0cf5273e64886b32276273c384870f0eb640c429f84eaa2673a240a08705226546560b38d1a8177279c04080ba8d6312c4358519384be0b5616a82a0a32305ac68d518b896218c42e2513d8b8e172c3238d5c86e33da41b84fb3870a0e0415782569ed31924043807b0ff21e447d985c709aa35743ac8e8886e301ec89e853906e218cc2e286331ed22c363ac87fa86e344f429c8371161a444c64886b30eb23f3c385878121020b8416d826e906705ac4194371a27a01ec321918a82470dc4091518b8a723da42e2513d80f6462c89e518f8f4a21328c5c643231546364028ceea3171e443fc4cb182ea32c28c4c063028a020413751879cae28928c2c423084e0d9c65a4f699aba3da432387faa27b190c89e41f5a0b207d28c1c0af008146061ad832ea2ff45f42558fcf0e16097c8b5517d8e120b14387517b96122a3a8bcc349062945de0fc81e2a2eb097c3855173840a0caa887d10f2106067c2b24f698a1a3572648cf69192145c68668006a2df0eac1c251158b0602bc70751058aca45a42588fcf220a45aa7e7c69d20621c2a648cfcf19221b7c8a3806500ce135423a915b0b9645a42758a03003a408c386826f0aca022416c90fb22293a260a0814b1d1201a28b6c75d140d45ae034826f01ba02028b4c5c5033e172a744cec700fd384e1748e1299233da4648419f833e4282648ce8919221f4a744d15b0c5e3a2486ed0cd08a242b43d290dca2cb0fac54a516395de45765fa8a54a2b73c2c23984e10b89437654983eb21b93a267b48e88992317f4648513f85b61e0288dc01702a142c665a84269d133c2c23984750dbe019426d84e11ff242547d98151002e1d8416c87808fdf2a84204c8fd154501ee20486d700f5026e1af832c80f701ec3f7809b081244fc2a290b11d1210fc2f9911b0ab6436a89fc40900f6138484d50db8a7240e43cf90db0b05084617d8210a1371b5c2394409813601ec2048fad9eae2ca2204d09b0d7e026c7d6854521623a2421f844100f6138489f85f900d210242a285cd072e0e2c150877922b944fe84d807b09c2026c7d68441087e15148588e8908da44fc30e81470b9a458c1fa8641003544fe2a283ff22b6006c28285230b9a05b430e50b1888a11042a2870f21c22bfc1cb85cd034a44fa84dcfad088a110404d807b0fde40648b08fad0fde01ec80c855b087e11042a28021003e026c2288e89219e1b7c16f916520320eec1fa83e50bfa17cc866909b0b9a0e5c15081e5216242b28b3c34914f5459603d87ef1f5a10fc2f9855b0a8a3a248679163a236102a8b0c2650e1d4576150905f0ee2145400d515b87fe100400d86470ebe14527d6c07b09c23eb48a3c6d908e5436e3208d3a9d1306947444fad80f6451c2fe85f322b6433480c8561013613841f290db0d7e3fc47d683bb05c20a841328eb11c662b9c8738a689f5b01ec8a385f322b63ef488d915d1f5a102a8afca0b0afd08461808210a2bb102c0d081a50afd456e03d91470be617f404d83f922b6455e8ab8aa6a2b7026c1fc91598f4a2a928abcaa522ab201454f50cf8c86433a7f8c2fb1fe1453e0d08d3aa17b0dd42154a3b96521fce1e38ec2813701ec85e86b30136438451d86d70fe528ee01082731476069400d47f380f61fcc29c8c968fe701ec8a385f30fe53ef62ad8c968fe71fcc04d90bd0d66438435f807b192e15842ad85fd080a10340d081971f7a1b64866804b000e0494549914d9c421e9a7ded14d0f263ef23f9c09b217a1acc03d914f0b721fcc384514f813601ec139914f22a717cc64b515195262f2c53f514f80f6026c13991472032026c85e86b30eb21c2438584b1051a4452139c54504e545363cd89e705fe01fa139c01f096609ca891ca6d150632e452a5109800e2a5a204c6310cca417c00d409b8812026c0d2864100360af4165912288ef17e40344409a17a1b5c23b807b228e17cc2fe8561217a026c35f84e10c82444c0d286d9081244246988fbd05fa0204206447780f6451c80c85f30136191c88987f3034a3c0482f8a068137026c2a2844108ee01ea8a5c7ff229329546838a82a25b258c5d587a50fd22bba886c17702f20cc2085c0872259026e04d807b228e17f42b090bd0be614e435f84e10db21b5c88484051a623ef408582fd2219026e03d90bd0d66451c29c8e890ab617fc8678539142e026c68d85cca28f325c03d510da222173285ec07b217a44340d285b9220e436c57f913f8a26006a88fc3ab14e142f689f8641034a01ec2708f350fde14e42ad90bd0f3e160c69d82cb0be6444c88f90191e02101285ed13f0c3e447c03d87ef0bfa17cc1f290bc8813102482fc2cb20bd4516553914390022a7a89fc7ef223e14e489f8e89081944fe03d87ef0a72) (q (ReplayFast.packedGroup 6 0x190c6b684eb0c3e1ff418091a6966b2b5c56e898fa1a236923fec6dd1a5225344a790a512150f760ed853f07ba15e62e284d521350f7603d80bb1a4215e40ed853f01761b5c78585cb07221c343ac83dc8fe30e6438747d98e1e0e643cd457980f602ec2bc81db07ba1c163ce898e87bb076c36b80bb1e1634a448886dd12161144046894303e22e7c4948821123e2eac29f915b0c3e253c3f3874904420d1411882cf21f1076e0ed90950a7e02ec03d870507ba171c81d87d907220eec3fe8efc87bb01ec05d853f212a076c3828d210fe20f7469485cb09d602041c8870d0fa61d6486543dd89aa0f74768902d1dfa18cc8ab47f180f602ec29f909503b61c1435987d3169e362c77e84d520591c162bc87db0e0a2cf481d895312ae09943ff87fd129d1c162bc87051a5213ac4a9895701022014865863312a91c162bc85c3073a0e7c181826b0e0a01fc59a90ca83b701ec05d90950fe2348404681da9a43289c2e1814a83b7076c8a384d51a52254c6fe89428af30c0469041db8dbe1b6435f86b30fe2425429f80bb011a01ec2bc9021060209b40ed81e2a04340842e190930739408669484eb2042254c73489428af31acc3f890950a7e02ec046807b169e362c26a85c3029615e4849c3031c66254a2bccd8b0b861ac462f83a304ca09ac2bc80689b17172c1c8870e969f14fc35986b101761d64319870b2226099484983bd2335052e180814a8fe314fc2e284d5228e362c0469095017614fc81d82650b8e05342e284b100f62d3c1cd8c1904221fc25a7cb3d169e0eec14d90af0d3a2fac70c8018a15f42d44a947fd8eb21ff26c5c0bb212a14fc81d82650d661c2c35f87f1212a02ec29f85c50962171c0a6903b04ca1acc3858cd50d7e2cf45a783bb1b16256284ac7d3227a42bc84a91178c5e4332857d0af222e11d45fb9158844f089c16651178a7e02ec89e8d6d09d6445c180807b2342469e1cd91a584ce468e3208018a34342bc228919f874a1e948ce513da15e14fc8ad51119542428c7b19110a12b445c857853f017601ec89e814d233e3c2c84a80190ec2099c11382d90599467e85786dea27f1d8489f519d95ce2bb47b18ae0a15f1acc35f91170db202ec29f90af1ada13ac1808e890c82462688982baa15f0c042e291811aba098485751818b8a171c26a814700d1445e29f80bb011a45046b68d2909d6254c4a180810692190c3d387d321951f6629f80bb20760f1c3ec511195ce37f453e4d8b84c2078a3d8c9390de1052e13683a2811b02ec03d82fb011a052c270856120320f0c6c58ff08297023429c80bb05f6052c3d891110abe1ecc3d78473065e1e6c03381d70dba083a888c08d0a723f0c05d814b0f623c2c239915b1ff21e7c32084831416160a3d8c2fb0d661afc237879b0f623e820a5c0bb1a6602340a5855f222e3c2c694918922213e2e17d83b91f15444617d86df230207ec88851818dbe0cbc8c0834322ae2fba8c7d12f1541462604685890295445e35f8c5b88de3fc20a5c14b011a14e42b280df017634cc88880bb011a14e403d8d331f86159407380df0296316c88b84d50b8a012436f84eb0c8243ba897c7151545445e17d83c300d20e6c130911192a6255c645895498b70bec35986bf08de386c7d083c306860e6c130895312ae316c4aa414b811a02ec699807b0a7215940a58f0b1d1143be17d81fb0032099c11382d907360c9411f414b81be039c29c82fb0d7e11bc7d083c300d20d0c1cd8d6904ca0974130814d12a6450431990cb0f4d023664b80bb05f601ec888808d08ea1acc29f814b0b89429e19881210655023604684749ed317945604f6393f62c0467342bb80322d5c70c82bb0f0132f63b390a6811b1b5c0464b57a1de0062046c6bf0d6602ec03d91111a5234cc17d86d908e2019403384db0b82023465e853f0b8a19045ab87671c3202025abd081214e1e045ab8080997b34a45138958811b11c426d911722ae02322e0c2fb07723d8c65e408d9ed202ec694807b0b8202325abc2bb03c517063c8912f0ff2191c2e08b57231d445e3198674a2230bec26a83dd07861afc1cd8d691fe2053c30b826504c2444205dc0bb222e346c84d8f0b09c2162c29c91690ac943a61f590e8a2ff340452b516d8b3630b28a9cb010d4d445e23a8d1b8dae02ea668c33106560d940754c918f32172c2758d1a817702ec64885fd192d324605d8cd11922454c8664c9199a202ec2708c910d7e1b6464b85610be61e945499171154a43ee698913905fa254a856c4830afd334605d8fbd00f615c25edc3710f9915c63d090cf19a214442414371a23e2a120a5c5710f3502ee3e98371192202ec0a586d921f62f6c86690ad22d62f6c88250fb99221b6405d837122763a2486690fb222e45ae5498ae714d21d2c899cd771a722c2288bd13b1d12441686687a4a1f744ec74490aca1c71e945774e898a7e18bc2e24be98a1e120a5edd1171e112d4e8208b5287b70e9405f8330816f02dc020414b8176021c6ae814b09060f6c4e7c53f17b50f6e3c884ea84df2a5454685e51511052e0d1819b0b9102ee1b88c910d7e1acc03d86d9139e14e423786b102960f6c334870b1f9e4624657826f222614e435890cd0cd21c2c882857121c614e469880ba8cd31d74811801920ba33bc6d18953069a2dea1edc14b1922) (ReplayFast.packedGroup 6 0x16745d380ef0db2048a6f8c3eb1551048e0258122974f3b34853407b8422346c22081db087e2e9c03d4dd18442435203dc2111a3611042a281db0b9a007c074816d02a2064c04684e10c3a01a421f86bf00f61b646f88aff16361dbc3b882910cfa109c77e84e102da18746b585870b221e4c7d38dd09be317340b68151010a021c3b384e102da18740348d6b0afe161c33685910f263c043c08fa71dfa0a5c6e8c33105751fce3cf8ebc85af19c42134211811a076c07484e100f61b5c36c87f308e21fe40108f91042208a40b6814d003601a43b082d71be11fce04681db01d2138489d8471003e151421f85cd02da01a479087f31ba13c8635f8ff11f4203ac09081150afd374604680e909c244ec0ed84710a8a17340b6861d00d21b6403d8dd11a423bf26e8c08d01d2138489d81db08e215142e6816d0c3a01a436c807b1a420aea694c22114bd3486170902d084e108c0dc8374811b02340ed80e909c21b5c79a903881773fc417d828f1a51023604680e90ab6138405d8f35219d15c63ac8afe84231d7c3fd40bb81d211b403d808d0ab615c2046c0e90be617f480c85ff0ab614e40ed84e100f6084479a808d0882173489486df017643348ac40bb85be40b48c2408d8a72076c074855b09c2084479a857d0f261e3c2fe85f3219a406403d8451017602348a383791f22053c2de8d2522c209841cd83a5205a4442108c0e90be640642ad853903b6138403d86b30d7e1b6423680bb1a4217340a7814d04221e4c692826103c608ac04491889a4b0114020857e9a4316f450b8f910af91ff6170902d054108466e883030ff9076e07484e103b60844599c6d708f1084610881db01d213842ad85610bfa17cc3cf86430c8a42bc84d801f17062cca324c2910e1d16de816839e888b2b7c85f8b248423076c07485bb0b7216dc27085cf00f6114436b86dd21363cd464f84790096007c010855b0bfe158480c85fd0be61e7c32290db16661e6c8be8211060a30b40808f211a4908461bc825d05f60844851839f05aa0e9455087cd1ec634844b48a67068a07c47a641db81d211142fb81db0c92362e6448fb88c931114644915883b703a422285f71652076c32386492226362c00d44458c5e190c86681db184a03a427084450c3a05e40b9807b204115e61628780888b15e407485f30bfa156c0ed846d088a10fc86790dca04b2c044744f6994fe2bb454983ab233915e603d80e90b7640647be82fb09c217cc2fe855b03b611b4222843f08a2433c61290cd04ba0e7c1d2902d0af111160ed844501d216e48be8c2483b703a403d80bb09c211c427085bb1f223ef42db90191ed2076c7be4f69860209841d14dd18ffa0c0470741db8606383a074c0e903b611042a285c49b77280c5404c258c82191400d4b3585f61e6a501cab7158a29ac5718adb0f76294a3d7cf6915ad11d617d83b906be0ae61cd82b908450b5681682d500d1102612e806883b7102423a86d701d2110422281db0a8a007c3d785450b161b5c88747af88f201946e844098fa618bc23a86dd0dae187c07484450882151403d845106f2172c27581db1b76280c59a87b30f5e1e6c17d838f2146102484f891f16ea30945548593196a1092204c7b30b2632d4212840915352cd607484750a8a11042758dbb0c5e2cd481290afa28a2aa259ac4750dae280c0748545088213ac6dd85cb088a076c31786dd0c3e10fc22890250f3e160c1bc8a0b15361ef4204caa11cda428c8608b35167617944b58408a04b11d407484410a8a13ac21f801f0f3e2e0c2c14a0388ea162c07484410a8a172c0a3846900d2111423a84eb0dba1b5c21f8a029b77191c1ee801a94071e7c86d879b05ae0974319c38f04220a8223ac0e9088215142e280e90882151400f84750c66172c27591028c67409423a80e90882151400f807b0b9613ac5018dbb0c66059c86690af1df942d605f9138a04b01ec0748475204942be3189095884e0b6c00d5025803e11042a285cb1406059c2758dbb0c82006c810cfa922b13ee65528aa910062a7a23acf5308e93b4653a81f114bd11d607484410a8a13ac23a91170c67191c319801b22ae444c89f4d8b8ec23ee2694c3c307350b5612e82d49a4329ec5408f6314f91c161a68a5a88eb03a422085450b9613ac22281db08ea051c69082fb00f6114436f864100360b64382919f0735348631780e9088215142e584eb088a076c23a8451233e11d436f807b0c82006c16c91850d6125fe28285130f0115e62bc919c8e0b097416290f500d11ac6552857995ee1e9a23ac1470d7e1b6423580690c82006c12e82d705420f0c1dd82bba16a2a920edc54509d61ac48be801a81d314fc0ed85790c8602ec29f81db011a0aec3e987051ada34a44bf83010b96051c275807b0dae1b7484d847500ce136c10a91a5073603a41f14c2590022d3e56b90d119f525fe4ab894f100218bc4aa470580f6076c382807b0176348415d81db011a1b5c84d8f0b08ea136c6948957129e20044ac89550b2a30944bf42bb83b614fc2bc87d305751ff6359879a87bb1e746e342bb87ba02ec046853f03b62d3c3fe8d6d0b960e3c0a384eb1a521b5c36e909b08ea019c26d83e3042a03a632082bb0f1e397c0748daa8ffb190c6b6861f0ff92d3e1ee81db0a7e02ec03d8b4f228246041809024969f)))) (q (q (ReplayFast.packedGroup 6 0x2e541bb82fb16160c9c61b83f523450dde816814706ee06941fa84330a7240642e58edd003612da219c62f219a10ca5cad02d028e366c0a38c69126205cc23b842b219a0d0c75887a717290dde2118427036a0dd215dc2bb1fe23e8407083768867187c21990e29b370bec886893098d3406465742bb9dfa0aea323c647169512b600d8395095a173251dc75f0f01017e02f8a3b0fa5256e181895a939331a43f448f5a03215a22bac2fb029e15d459e45c38b8e17140a384a700d116fe2e784930b89048e0a78b3d1efa0e742e6901908ee05e426b861c80bf01ec36c805f0d2a35f44db812320ba191434a8d7d136e41740a685bf05f61b1c10582030a7e171c62f85cd095612cc0348f9111ea253a2dfc6951afa26dc82e814d0b86052c2df45c387ee3bf4758412380be1a544db8d7d0246170c322884c8b7f1b1c4b085bf0419170e091805f0d2a1b6403d85c30d8e080c3228695136e35f400d91368b0b0d742c245c38d2a26dc6be89c916361c3c2e18d9b034a18d40a583a3219a424a6cdc019002e115c8658e691215048e02f8695136e35f436c807b1b3621340a6812305f61b1c10582030a7e171c2e68c5f1f9a406425584b31f2218744a988f58342404a091c6951afa26dc42686c7029a1a540f2896116361c3c81084ab041a01a484f8301029623d481e909107ee065c0918ebca13f2584810820d00d20c040bc83a0a0430a6c10083a10606254a426c0171099366e02f869500f6366c363820b04061e9486687ff08ee2cf458e8956a02705dc05e4d9b80be1a544db8d7d0f4a433477e87ff1fda33bc0a683f70366069c07e8d9a936f1d744db4fa987e220c223bc5f508ed3e9e2c88fc69e43285c2c34f11803634ec7da4d7d89621d6c384405f80be445c6be90e29cef0fd47d44dd787623c426bec6d900be187c31790cd0f4a29a48528ae690d30ec43e644338f4a26e44fc8a31158629a455a8aed15ce29fc56c85e50e9636943f3821b12ee25d44bd88a31a6e2fc448d8eef01d23f8c6f28e7708fa1c7458a405f9afa433402f90e2837f1d5c418405f80be14e403d84331e42375c65785c50ad221a40df4f2185f614e400e814f167a037c2ba85fb04163fc26ebc2fb0a7217ec80c83c304160cc4363855d0f1e375a434cd7d219a017c03d843320de1b648a6443380be35f486685490db2167c79089f9146229a455a8ae714fe2b64345834505d208846bb8da5125a24cc49a86250c4e23c446988a91fde0ce405483f1106a211443480f90866227a790cd7d2209375e10885809b673df480c4d7d80be14e403d8cbd8be61ad62c48562837f404c363820b0406185c253895280bf06fc02f90cd0db21ad487183b905f60c1c86683790b3e1e944dc89f914622b0c5348aed15ce2b642f2868b0e9608846bb8da5125a2d0c312862717722fc449c89791fc61f344b2871b07ca0fc480f839b1606058412588d90ab23eec37a46b580be4334871805f219a1b6435a8b95937227e45188ac314d22bb45738a7f15b20d1417482211aee369449689350c4a189c5f888a91bca400419c871b0e3a375a35ac05f22090d5e0338d7c83b71a5c34c80811b6506fe02f86d900f614fc0df8b3d0b8a171c50b814703b60d5c36386b18f1e08442c343578416080c03484a3094e134c0408cbc837f14fc02f86d900f606fc0ed82fb0f361a5c34c86b5221a18740338575029e0844022858683b7433415d41bf8a7e4334025878f0f26076c3638357040615d40df857ba1d62a922bac5cd09ae0f0c193cd6907420b0c13841bf8f1e14fc0a7816d0b7a053403481bf09ba0c9c2ba844f0102020c65e43278f1e3494227857b024a0c9c0954357a19a1ac202fc3571dfa017c59e86d900f614fc7448d210b8e285c0a38b951e99366e3ff8d0714a52e563c786c703ca2e54105820300d2129c8854b959d7a38c43d545c18ffe449a1abcb9500be2cf436c807b0a7e3a242e38147029a348479082fb06ae366c2e04f219d12285c29f85c71e423d3650585869e431e3c36381e51c663af65618a69156a29fc5288d73868a0ba411080789a43164479c4ba78e3a2c825cac05f167a1b6403d853f1d12171c50b8147029a1ac417d83570b0e08443cd43578f1e1b1c105820300d2128c253808112a63494485859106ae3b6a02fcb9500be3bf2337c14f1615017e2fa85f900d21b6403d853f00be14fc2fa902d0bf201a43c787930d8e080410589610cde34841d083f5029e16f45d38d24972b2e542fa85f900d21b6403d853f1d7a017e79082fb041644e42e0814f1ae602bc02f85cc9e4314fc2fa85f900d21b64337857d1726285c2e6814f04221e6c1ca8d208cdf17d42fc806905c240b4337859121793af629f85f5205a17e4034878f0f261b1c100820b12c234841d083f5029e16f475e8ba7974e113a75ec9531632242a5cac07b0db217d42fc806903b614fc75e83c305f6082c3cd83310d2e1a648c18587142e2e540224ebd8db20aea68dc53f0b9a053c130825d008a2e9e240808c8b7f0a6c1cf42118d2e1a6402041db8f1e1b1c10582ba81d328dc573408d8a8a006c0a685cc80f7023403d85bf01d105463cf858680f701ec07484e1011a2cca03dc0e909c21afc1088d1b088201ec00f86030a8a076c2e681511912064c6b585f7087e02342c391290f26) (q (ReplayFast.packedGroup 6 0x187c17b84fd892213f21c1c4610d06424c2f283210e4219a40df896912c6208c4518d37115a0e0a334c4610d0625dc4ba8823114634dc457838396e20e0c2a844fd80f611dc33442f78f4a08ec5498ac315da187c8488063040a0bdc56c83570bca14fc2e385c51ad6285c2bf85870b3a1e3c3c990a7074a0a44591874919550bde13b83071526424455a805f15c22b0c2308683146227e44dc861f045e167c331896912c6208c4518d37115a33c45b883830aa223142f782f703e90e0e7cf852d038607147f087e509fa0e0c0c48ef08cc7081416f806300ce41fc7028aa484771e945618aed156a017c5708a3113f226e430f823b14fe2c5c56c866322071dd439689311be9198e331823c962f118434186250c4e424c2f2832122061c844b4882311462c5a881c6831eda3eec66588310eae2cf4496897519db3f8415987e8967b11846118bb9162d08f67d0807b047a11dc034903b167a051c3ca8953029609b46be8197232e1c2a331cfa121220b7c1edd09f07762a921bbc5590aa2033c676423b8f4a2b0c5769091156a017c570861f219e08ec38987751bea0c841bb8ad884770bec84887a5156a017c5708ac308c22bb4341861f04762b6484985e506421c84331897712ea208c4518bf116e215643e681e507b5433e39690ce837f18943138f1b2096332c0df87e8a13f09944ad81f912a519a611e8069221619a44a9486588c21a0c7dd81eb19963ae446b88c305de202423e886509ea1282331c61f1f4208ec56c86250c4e14fc33184ab213e173283fc5cf20fe440c5524f158e423c5265ec539197916fe29c861f0e9616fa498c4770cf6059c49851138b2219e2778c78b0a5e3e7c0e181c51fc21f943ab838706fe20ac0ad8ef0a2233db4665510b9afa05044984d7d8d3a35f488580189a33079468c449180421a6c24846698a8e19a2887c4611535442e3ae8fcea2070d6c62c90eb066643d4075481d8d3612cc227881d1c2943e629c80670be62f5458e9199214239ea86dc20500ce41fc0fc808121b5098e3c7858683f307e413182a09c0b081416f806300ce0d6c82090dd21d6464c1998e0501d53b1e34e826305fa3b1a87ac1b30ce2408c3c050eb86ce438e0dc842aa1bb06cc62c50db80fe020c01f8043047e0d6c5034377828e11dc1bb8fd382e219ea7d5c3e507453e8634d84b31afa26dc0464f05828e1732763cec722ee1d247d5423b80f608f486783c300d208ec0db8c58847b14947e9423b9e0a08ec11e8fa0a19f0f0416f90ce9e0b0bec7ef83c3219e01a423b8147163a0e8413682c31e0a102a867c265040a0a82865c1830cb94306573874b146226e427987e71a7203a24aec7150d0635dc4968c2317e213b44fd846311fa116c2f7895ca0cb2fac4a9869b20c9048e29f814f0606048c60183a30c8a09ac00b4beb8d3a0c045f550bf8606048a7f1c95f0e423f8a85ec3f507ee213284fca27029e254a331cfdf0cc628c44fc89b90e921d5c5818b1f02ae01a430e8ec7167a254a849c71f08c63f8e5808fe2a123017c36f503da03240f20ffc26303fd23d647a80689b47005c6d1504b9e3639aa796c75d05b60fd479684269fbf0f0c17d839d0736051c7ef50218e5601ec7e949738d3625ca809c21f0eae3f827f6c4cf0d4d3f7e13280689fa71cac25585f509cd3f3601e803b0da13eee1d98fd29a9b11446a6807a9b9f0a3c6e7446388c61c7c3534e8d89ea3eea279c7e712ea24e45f889771046357c47489fb19ce2d84265828502ca13cc7468fba9f233e443cc85be9f23308c5f88fde9d7b3dec37a4eb78eaa3ada758c1f111d1363e6808a648b7f24e45f888fd0b7e2d82643c74b1521243e06f849480bf017c6c78c87121e3ee2734cb09150938ce24986ee9b3724f44bc4d8f8f4a3b6402f490f8e7217dc3e94811900e23c2316c0e1066517061a48a7480bf017c35d86d90b821a54393862d152e29b455c88110d8e079410582031fee12ac25980692096253c2a3814501b602f40798aef05e208841a680fb183e011c52a48118db22bbc5368d8f150518b62e087270d2a1b6402f86bb0c5a1b1c0f2820b04063fdc25584b300d220445348ab51526254c2a382ff028a036c05e80f305e2088407d8a51008e0d2c60f48118d7618b42e087270d2a1b1c105805f0406204247ac53911e920467fb84b3095601a440887a491eb039c47a48118a7e43343ff84770c5e255c334c1450b8d18b602f85c10e4e1a5436c8d9b0c5a2ad2246c81711da1232316ca9322e2194453f82eb15da0eac53489f9137235f42cf822107d60d1471788a1114a34fc61588af168625dc5be8315226a0dfc0f380a104962c6c38587490cd21b4c3f6817d08fe11f43168811121d366e2e086d91c663bf47f687ff1b1e29aa61bd165166d1af61d582eb06fd170636c805f0d7a433477e85c1186d1236246848f098a147a61bca6d19e62bba2e0c6d9186e2bb45358a950b82459449a834d044222a47174c378db2012c3ff8a9314d22b9c1788d7704420fac49a88a906720d041a1834b01e629440dc8b198b2204aa35ec6d90d7a29b458c8aee8d7b017c36c86bc972b12ec03446ff91b2152a35ec7a522d51aee35d807a886744743d54377a07617243cc86ff07410aee1dd82930735017e02f86bd0e4e1b6439e873b10fe1ddc0a382bb205a) (ReplayFast.packedGroup 6 0x362a498c6ef16ba247a330cb570cc22d7c3e98775126231025afc7410fa52d5e33080e90ffe433477e8d2117ea294a3b4cd6b0b0d198607487690cc12d4e00d8f6e8cc31984487d11701d123d66fa875d1c59219e81683f5084d198607486610ed317dc6c5466180be1b7c33085cf01d21ffc8668efd15c62adc56285f508ee0b8c230876915d2219c8208ce91501219e875804914a6341c540835b040a08fc1998217017e31c467d476985c611dc2fc8df50ed22a046838a5306ce43ac0dc8429052209cc432c53f0b223f1c085876f09061c2c3c7857c8ed317e46fa82e308ee17d4134904118b209cc0fc90f512ad153e6118c2b0a9e23c2330c0e910061ffc3308b290bee3184331cce914f1198602f86df219a3bf42fc85f508ee0b8c81690eb0092294c6838a8104d20d6c102823f07ea0ccc11684fd803a03aa11fc35b040a08fa279cd2d06061e6a250c8811ef503a63d28ed901d108f654682eb14f1025604a80910cc103a602f859f01d208f43d28ae121822bb212bc9a114322acc3a587e709e644c211ec7a509422a4c3b48ad921222ad40748aed00be2b843418c8f146227e44dc823d0a721524370859f09fa27cc4bb8975104634dc5f888af0cc635346788f151e3620b440a888904ae29fc24a890f01ce45a440e84ab00d237d4763895284af216c17590c90d7a2314056813d0a6a01cc00682568cc7308c5f88cf1094513f654985390b9e40642fd85ff0e5a0b7c552807b13e625dc4ba8d3717e220748a882051a62436a250c23d0f4a017c570868310ce25dc69b88231a9a128427e812312a6198c43244fda122017c11e87a515da219c4ba8bf115c21a0c4bb8d371046353425088f509fa1d6c3ae884d034a328a27ec05f047a1e944338ae10d0625dc69b88231a9a128427e8953029e300c85e8aa491eb173c80c87cd0e5a0b7c1d2909e90cf1e9411e80e90fce1fac3a483e5024621965f5853920ca254c3968df5096640647c04769847a1bfe02f866f8be63a247858cbc8cc7052c3b4814d1af913f634e826d16c60c0470b870b0962018c389903d16de19140f289c716ad128629c84b3103a051c2ff85ca847b1b84074805f2122167c3d289b913f228c45708ab515da2b0c3418c8f047a29fc25089750fce1fac3a484fd13e62a4a27ec3e515862bb455a84fd15b20c84389866e89fb0f94091862f22064192250c4610d06308c5f88b7108c63db47dd81eb199620a446b8eb9094223c4177880f08fa219a11ecaed158608f45498e3d15861a0c55a846118462ee45f88b710d4e079438984fd15b217943e68559154a0e9405f908889fb18bc33184fc847b2bb411e89750fce1fac3a483e51fbe1cac337c12320c908f68678379060e2ad43418461146226e46118bf108c61a9c389866f12f6246c11e8ad90bca1f3432d815f203d08f6317823c8cdf1f9c3f5874907ca41943378aa48cd307ac7d945c3861a15522dfc23b04d1128e78a904a85ef17bc78c426985c60d6c820842284771494810422797122a6a074c05f2122167c3d289f914622b8455a8aed0d06089c57387150e9608ec561826914fe0bdc5498f69189e117c22a896912d6258c69b893d175603a437787e909f21bfc24e42f795ce0f6c3a58683156a28c44fc89b906f216fc496897501d233ec3f484f90566063c03b883111120bda1edc73316023db217bc7151ef62d7c37883b31276332c4118cf084d31d2c576861f04d22a4c552835b1f223d9a134c5390e962bb430f85bf12ea1fa41f290bf04d2406463485c32302171424a814d12a641bc30b8049094643ba134c2fb00ce08145a98aa484772b9c3a58ae115da1c5451889f908c20c8474a8c4b13f613e40c7891f10762dd41598cfa844f1e94576861f212208ec29c82f714fe0f6c54982eb0cd240646348b1d0b8a04bc25584b100d205040a2884d12a61d7416c8269044e35f41f2871320d919a65498a7f00be2b843418ab5146227e44dc861f04ee1cb487c8ad90c4a189c3348969104633c447a85eb10c923d64b188ad12d2225c56c86270c4a09dc3708a3113f226e443282eb07560fac6558be10d7a1d5c0ac8077063222244c646698c4a29fc54982eb146227e44dc861f22a2173c2f48caf209606fc09790df12e90f6e30f903d0e5a0b7c7d083da85ef08ec29c861f00be0bdc80c8b1d0b8a456c25588f485ef1e94848861f04760bdc5498aed00be2b843418ab5146227e44dc82770e5a0b7c87c807b15b21894313906f14a219a44b4896d1046246c6788865035a38142f58ee10cc138161f5912c90cb332c73588310eae44b2334c6690fcb17a438f87c88cd33c6c3138625146227e44dc81bf199625dc4188d370eae08947f042f7a19e40f211dc7a515da017c5708683156a2b0c230823b05ee29fc3348f6d0e42454a334c9b913f228c454982eb0d0619a44b48823114623146788b710a5e14b40f5880f105217bc0678ed48cd32a4c17583ab08c21a0c3e685ed0cd21aac48f892911862f4c2a683188cd328c47dd89b91996220442a82eb07561184370868313f2167c43281eb11f23ae446288b11f660624720813c85ef1e9411d8a9315862bb48488ab500be2b8451889f91372187c117859f060e0e0c56c91030f4a167c848822f00be26e44fc8a3115c22ad45768ac304762a4c183838315b2))) (q (q (ReplayFast.packedGroup 6 0x1e7c1af89e712ba285c2e685c502da0d5c6fa820f09223fdc02280b120ed257629f879f13ce34ac0a890b30e6a35f42e3918309560d5c30e817913a506fe0df821c8557010c36b86dd15622b5484c8043154220045328a8f145227c476b804707d60bc4110834b1c5e228445288a71a7e2fc4457887b11a2214448d89770ca608d41db810f170a0aac8bd443388661da4021895d152a2ba4578879f0b16307481c87b901e611ec1a18a37126a22a442f495d88663b643b480430dae1b744ae8c67152e1e7c2c58f3916da29b45ab8a829e7330b45544c6780861b5c36e87691db210cc4ae85390f3e162c60e903908f6319c5488ad71002001c6168aa298cf162c3cf87150e9628dc633892d08a22fc47c189d70ace173c05780751fce2a7a790d005097b2c044fb44339db210cc55380430dae1da485790f1153639b436e853f15422a6425e8aa288671da402186d70dba10cc54a8ac5156e2b8c2308a6b15e227fc18f8a528867010c36b8ed90ed21b74219895d95ca2a3c56a880121d110ce02186d70dba1da476c8f21086629744d089e114322acc55c8aaf10022572219c0430dae1b743b48ed91e4214fc73684610866118425e8a9114ce38ec4ffc04707d60d2c77244bd88c21e7c38a874b13f63a5448f8927167600f423d847f08fa2dd45ae88d312d615f467d8b610de240042c981cb14c626b454684bd149510ce29f80430dae1da436e8a9716da27fc56e8927167617945e3896b0ab21f3c05f83a507562a0c1af89d3065a018c1ab84329e432af45448ac1157e297c5638db31002001c1af8f911e3324b46bb4ef192d21f2a25ecd110b7e12f4473851e9dc3007c0804ed99726010a763c3eb15112e4e3cf858f0a7e2e4c744c57d142e35f2720cfc9150538f6559874b1571381685b8ae49b672b043a58ac69b3b0a5414d84269b171e3c3fa47438e8618043e94d81868a29fa6bec5c51ffe17326a6c3fb07fa21323a2c74504021b1a698c20b0d8d34b628684b69a43021c8904b7f96fe04f2683c4cb1fd932f63418a7a9957065c0d0812a9947088434589511f0932463b083fb0ff531c62a390be989710a421282e107c12dbe3458aa296af0bc41d58d8088f31a0c2f287cd12d2208c2318963115a228c2308b71064215442ac87210f1614b41c0837f02b2071423c40438ed2010a593c3fb20d52c761a989be92e7006400d891092a73d4c59487411ead16ee2dd8db28aeb0d5c2ba47af8f5e2ba2201c08701121d7c20187fa8ed314fc32187a10ed2191c3fc87611e22190c0d0819d12a617323f7cbf1154e1fbc84c87af1536401454f49538f423c82498c1b70cf5243e1b38428921b2df453848658f2a053c6ce895a904b1e4c196481d8cb62a7a3b4c6431b091cd62a2897281f703ec02042c18e6a180c59387d683b30b040ec822c8dff34dc67d427384da078a02fc16f02e20cb2021c043191209ca021c04315de017c882466f814a034a10cc78104321c3202fc62f04e6322402f44338f2632442e38a170ed1017e0218aef220a10cc0218af104e62bbc02f8d21150629548a58cc480bf010c02f827308661b7c57787ab0cde4104292867b0372458a337c27305c6010c57790eb0cc30d3c52a44798b7e332a219c04315de10cc0218aef08f244122dfceb920f6202223cc04304e617d423b904105c24244875916284e7010c554426386020e82021c6611db2010a12fc5f70fa61dd47e98c4084770ba434181f1068a35dc2a7892c81d30b0c1ce404381d243343178042812f0bac461404380860e943308aed01d23bf4866805f15c228c44dc859f156a025c573823b15ce1d2c5708715156a1a0c1dd866f08ee2b0c2308e892152124c498423b952608ec3378ac284771d2c38a868308c23a54854847f08fa247c59d8b5d12d61bbc37887cf049a17bc2f68824812f03a477e805f0cc2433402186df05c608ec29f8097037206dc0d98df500d235f41488b1b12a643d48118e890b8e2c8c5058a1704c5025e07490cd1dfa010c29f823b205a025c33d8e890b8e1dbc50b816b1ad601a42c381f985221e3c59140978cc2017c57080e9219a3bf40218ab516ae2b0c11d902d1526410453f82eb0dbe0e942e785f908ee37d414881f914a2033476a890317a6025a0fccb1b05c60d9c4328428808703a486686ff0cc2010c573874b00be2b845768ac301d23bf486686df156a0b8c875846100922944854891f124e2dd45ae8bc719f62d8410b84931d12173c23b8559047e033453f404381d2433431780e9219a08ec3308ac315da3bf402f8ae10d061b7c55a847905c643ac230804914a214fc4878a9300863a248c585c7142e04bc0fc8a7f019a09cc0db81b31bea01a46b5911b04be161c3ae8f9284e70bac1d5842b084e0d0c1f28315121a43220fcc2e3047616fc62c90dd138e06dc11f806880870b8c4878a9321d629442e785f908ee37d40fc804314fe0eac06682eb0ab223e44818b7517a6207418a8953068643d4215404388ee0b8c2fc8df503f216fc62c823f04e643d4021490f921e2c7481d872d213d243e2fc84771bea3e8484f46618cc2243c24ac5fd195a39543e98c411a9e05ac841849496bf165c79c4b5784762f54816904102d60f846fa90f8921f03a4866805f0cde1986074890f1b1618bc330490f921e19860748b570cc2) (ReplayFast.packedGroup 6 0x40fe4009092a0771a84861407986a201e25c2c09317090ae61fa82b8864f0bec19347d18fa24122808c067202140263d09008a00f018c8034f7985f63de223ac3f508e91ff603387fc8177019c05d50218f3e42ca80bc68b210d01f6400807c81670bac05948f580c623d211fc2dd047d1ac63ca86b09fff0bac8b74ff9853e40fa0c6c78f03193fb629c8ff89c2f1a7470b47458d321d12746c4bf1d193f9e1838af69faf18e48424fcb85fa413a7cac0891fad3da61c791909d87064c8ca4e8785f63f2a726c4411c99015e14f80569a1f0bac2f28f951795319e3a7822521a92dae0508fb28e8739b44784433889a1a7a16fcf6915c9097e219825f05be3954280c5f71fcd0b7e2198c891afa0b7c2fb8d0f0fa624946338c4088973b0c39c87430fa61a5c594829b052e36bc743878485bf10cc12f82df1fce32243e98b6b0fae310439f87910a8a05ac3db85c908960db469680890a02416a7f3c6010c062ca462087d51edf0a5c64342df886632246be825f0f3e14fc3db8b6b06de18043018b2905be3104643c7851bc2149a3a1c7430e7231ca61bcadf156634d4533443384be1e7c5e884328bb32d1436944339ede1764219864706d60da41af834304be2e4e7098b93190e2bc45358ae9186e3f8e5a28d76990f384c643909d1fbe3f8c1d58a8d10022a5a7f1d09d1fc620045258ad714c632e45bbc68b0e962dda7f1cadd140228e452a8ab915d629b489180cd0d160884023889900f2212443d88d1168607b407b8235076e421c5c24fdf957a20045634c879c263d3c884800714222a244ec8a8d04de29045488a87190e2964066868b044201e4680892d17722fc44a885591bca117442745d984be10cc2ec8f6f1d3a191c5428365155242bc62a45d984be10cc5c9859f0c8e2a9c85785d9153531560248f9f15460fac345874b12ca25dc52d8d371a01176654f8aa90bca2f6c4b4896b12c625b4451893d1756246c62a85d91c9e2a8c313868b0e9629c45428bab0fd2025c1f68a1513ba14b458188d91dda3f761298cda9f33080c7cc4fd389c21b027e4c2cb0ecd2e4e5c98b309f8f166c7c84f9f84120d8c16ccf99048b092412282d904592cc634a87270d821b0c89d8b309f230db43df4ee38e7a1b0274ec6950e4e1b04361913b0416080c7fb4b938d2a1c9c36086c32276081c0fe8ff6942745f4509870e88672e4c2194e7d8b3639f2339c3511325091e17182470492074480b821308560a743394bb7868e290a5bbcb771a0110ce21986478f3a2d6472386470ec21e7429f8f11033a068461085cc837f0fac2f28aa1133a28544ee8a5b0d063f8c11090931c5e22844538d3f17e2246c4bb8f1b037d10ce2198d189753179454c900f15452dfe2f28a9a967f02c40b480ea89230b9c3c58b3f06590e0e34183070b3e267450a89dd1532403c190838315461c4c4f989e7092225dc4ac882305fe3f745b84b7995323b8c521490d95ca29b452a868316f110ce12f84330b9e2edc3cf87b50b26167c5428a9f06862ea41b18aa10d062a6c55490af154e0fac7098bdb223e25a44b18897118a2eac456852f12ca347c3f4837f070229c44868757131a3a745bf4ba995362aa45508a991752296a7c2c683179b118479c44338b9e2f347b7834306be0da41b58e1308663e0656a8abd15ba29e4531823b15ad3b3e2728ece9edf097c5db4bcd84be2f3417183691ede05e40b9842a9edf37d430e8ecf89ba1e125e6c25f0b9e2f34709879f063e1edc1a18dbb08662b5455e8a8d14f2298c5578683075634d2219cdbb08663b3c54b8a8f10023b62767c00710023dbc84e8ae514da3b3c55c4f6f87564272219cac5151210cc5634e89879a05dc4124bcd84be0aae3cf8b8a84bf0aac5e6825e98cf05ac0b8844b0b92140433d425f80861b5c155825f00861b74021879f1d120aac6338c890b263d5e5508e1315363d5c54f4f6995062ae453687bb14a93d5e54c8a5b14e21eec5214f399e76154276cc683000e3d3c5448a59150e369c5468a4108c21eec3c58b2484bf097c6874e89855635f66308b29206534ae2308f2a9a331e7c29f85c70b8a285c8594c47858e08b2610ca1702a12de60f880cd16f12d5e1af8fda95eb30843664a0388c22ae24b9c01712e510ce40080068557010c62380431726010c36b8433112a0aac5728ab9158e1a0c5788a970dba29b45018a8305d60eac57a4a03808610cc44a82ab16ae2aa2155c043188e010c1558d191726010c36b8a950866225436e90af16ae2a041758a030b261e7c6334d1980862e4c1558043152a10cc44a86dd000e2a9c5abc0430dae10cc36e8b568557010c1558c478f3e162c63342ab80862e4c1554ba988c22cf64ff8a4292bb11844ff43df88c20f7c17388c3123e23e45b88d190aa90f7e230832d065602fc0f28c468557010c36b8433112a1b74155868307be450c4008a63155e2af4546879f16ae319c84e823d0b260eac69a835114950f7e15580430dae10cc44a86dd0f3e2cf463387b321fa14fc3cf89e712ba285c2e685c502da0d5c6fa83df041e2ea47fb4c678a7e3a242c04b3d80861b5c21988950dba2d5c00389991422296454489d9151a09bc5378da7150e060e7f186832126118458b8b3d16e22c946478917125a25d4411878b0cb6404c3f58b910f76060c5a34b578a7e)) (q (ReplayFast.packedGroup 6 0x1e7c29f804108921e6c04683f707ea12b2046c53f0f3e01040468c9d020230842c385cd09023da484a41bf863e34643cf853f0dae1edc16c841507ee0fd47678f110c3a24dc7824041808a01042c3412387060c14075853f090a06fc0ed81230f3e251c18f80231216252c488891d048a08841a58461008e33840f289ba82471914320812307ea005a122c0231216252c4888955123a1eec4a141bf8f3e14fc1228947037d091629f8244837f06fc255872b21263e8402241bf8a7e06fc68c4383991203aa182cbe701d50b6629f879f00b60d5c638808d020230842c385cd008a051c224843f0c3a1394360408d810e02140a6807f011a09c426b85b6848b048c0a783f707ea300c78841bf8c3a051c2e68c2109660102075c0eb04be187c1828d7d048a06fc36b8d591afe42bc5428aa90dae31520dfd0af00962aa454c81bf0b260d946b8897b123625dc4518aa7153e2a6c2f28aa1103a11840d490790ab106fe54d8aa7150a2a7c5218a5b069606fa122c3051afa42bc075825f0c3e1e7c29f86dd06da0d8c02482d9155235c412287ef12e9091654d90af00920b646b88a9912ee208c4f38245040a07942258a9f1ae225d45f8822f0bca2a1455087cd074a0e0a225c9bd15c50c16075825f0c82187c3cf8e130aee112c2ba8e6d060a180c2808c410dba1f545508f57074a164c3dc8343153629c461b84b714da34d455c44b78476296a182c53f0fae1f4c4928c4102d6172c25b801f004211341828cb686db1b741b64577a15e2aa45538a9f1ae225d45f88b7f17b515d6075825f0c8a190472a8b290b7223d45034325982e4262160c53f05f61e6c4a38045029e21943228577002e02f419280e880b71a6402d40e981d20e820edc69b096630943ae803081d72aa44a982c101d6076c29f879f05f61e6c8578aa70aea2ea454d49598f0a1dec15f82e48893113422490928aeb15d430f91008aeb1a6434b8575008a1ac2160c1db0a7e1e7c17d8953215e12144a38d951f5219043228aa715362a7c54c8aa112b2281c190902304d61c4c4ad90dd0e19076e55482c11b962a7c54d80eb14b62a8c5da86d721ca076a6e5c2c112a642bc075879f0a7e164c52d8aa314e21d2c34582e9068a08846809101126a187c4548dcb0b01407654f8bb59532290c52d8aa114e21eee17487ba962f2b145298dbb15022b8c5358ab70f1619ca160c2c1215e1214075837912422a7c54d85e5133a277450a8a9914b62a84538818383e2060a490cac515c62adc23090a284231c5453e40eb95521b7485f90af04221e7c29f8b1705f62ed41b1836d0f3640742798921040a07ec86d869f00ca113422480eb065a0e9455390930c3e4264730ce6112c542663e687cb0f5e1c5484c50938a7e40842e6501d809214fc17d89e71b2a09147d486410c8a15cc17d8959140e053c05e826b21bd3ea617d8d950a7e279c3cd88652126020403f8f10962f084436e90bf215e2c5a5d4cba9153d2de6551900515412c5e54d86dd06da42fc54f8aa70bca2c5c4bb88a315422de45384f9f96f22a8258bc99d13ba285454c8aa114e237746618b79162e1c8445187eb18a23ea478b49478602251a5d4cba91541324e5228a4f201e2932108caa90dba0db422580491f3e1214860910903b625dc4ba897b1146225c5f8891b1926187c69b88a304222a7a649c343089634642e78a9b154e290c53887c905d203343898d170ab207942288dae8fb314fc3ec41db890a076a3ecc57d0b02285c87e44858f3e14fc34a90bd0e4e44ec4db87d90b9a172c6128c968423121488c8210890b2a6c2f28aa68423461c32d86591536267454c8a43154629c428c8cc103561a2c066901d0ab2121436a41dba182393c30f844b21821e7c29f8d1906ae324c89583e518e2076c108879b0b0e308418080450b9a10fc0a3910b90fe1b02884c79f19190db61b68e089aff0d9470445758a7e15d468c421194160844080879b010a06846bf4dd38b9a374c2e35105984a1a7a881cac11f3b3e7451b510194b6429455150fd941617327d6c53f0afa285c2e242c185823eb26a1cd430fd139c673887cc9e773cec66047d18fa2204a87ccd291b4943d674b8784802b228c462855105ea0bcc00a50ef8f3a1cda219d12f154d0e4613883912202172c219879aa1bf0ca41d04865829e1e5443285cd21bb12ac1e142738d2a0bec1018272a1b70f0c0348147064d433e363807b0d85430e7be8270a183112c85750bf8a023d4a85ec6d7178142ce20087f88bcf179c854c1ad0cb53eb67d687d2a14f12cc046509f89661c42849c4b10eb636545b18082a1231fac3f383e50e922faa6cac69b1b293a76450833c85b3082416c4bc18d2a2f026acc6d71d3912465dc8bf111e235642484e659cca27ca844c2db0e4e1d743be508795ca1cbc5754f918dba3e42123c369048e269a26fc78309be1df2842c683154133de1fd8cf6a0ff305c4f9507b8f3a2c9a82dc0170036416a836c017003600644a5506586da323282dc0190045413e34a872721c1112e36b844aa09701241245049927a230210ec8010439209e3a98826a08b194482247d18fa236e2803c3cd200d410e29590429ff3015c7fc4d038f42340a72bcc61169a40ca650cb9919422f2210ece5704393a6e72b8e9a8cef1e5c33b44a39002128a413c801104d) (ReplayFast.packedGroup 6 0x3be45684e978196154a6a9c3a500c12f9e3cf8d5292930f3c5cc41bb8cea19f40b981ba8d2312643a686ee8c93015c0bc869b09c21104324806888cf14ec236856900ae1b1a051ca210ed228e2005cbf1177214ac03087c90aa20a240b084cd1996205402a88411196252474b800b01a20c2c5f3869111e1002e00580a308cd3a5e5dc852b0aa21334477846108a61c8c5f380d10146028447886e720852f9e5dc8551099a3bbc5f388089c3f3ddc7784e1d80c618626f8c6231539379e128837e997f24244b489770b5a16bc10e8cbe9ba73f945544dcb9c3e2bc26ddcaa70baa2a726cdcabd121615424a9c953154535fe6f88a8496db2db45784d7d95962b4438a8acc8aab01742aa8d63956e1184571489d9d4222726accaa70bb62a6a69ecdf11c5d34d631d858f0b01349e47b81109a3718e433a4d199906314c0438dc899a33df4693839c997f1f243e684c3196f056c80f4cb598e2372262bc58b015e315c6414c9d8b9e3e0a649d17300d1320e2c585370f3e3d4460e4c578b1614dc62b8c71810e068c629903898af37240808565003e183c2394c558dba3a82057c5370f3e159c83380af003e2fa660e8be90b0530de5728aeb0d2a2e3c8438e431bce2f22612c47d08fe2c12610c2e9123e24a4588882117a63fbc1198107062d305e2eb90a89807197c5688adb0ba22b12348cc6b0d221c8a5f3cf6b05da1c8c5dac69311e12ea6733883497271e5c3cc844e96ff08fc0344b33a08241c40344b3183421032399cc2311d207ac3998bf10d0a23f46738d0706120ecc47888291cce17c258ac1e514261a0435545078a0e144c33e4b078146058458a42bf9466022415f8e970ef528ce6f090f4940714ac56940b3952602cc53f49df89ae01a24e0cac714062b92486c90d15850a6614c829f084d26f609e8fb2931f32fc54c49838e361c74414494d8036005c00c894c92b722dc1658d8492ab1e3c86749538d0a2a82487c1b1121d253e8868cd0929705346e94943827a07141c24921844208d248ec28f04e1243655a846115c1242e55e8b0715a921961788f2e903b2d9c40cc20700d11fbe0eb82128f77108c214902d20820a7c0b883e08f672b544028ae2823b109c08e84228a1314242e647af86920d3c51f4735840e0902284c509088e374a35bc2031f0d131626584c50cb119de1058eba8c8f1e2c1c046438a2e315a100c69904021b0a319c0e5066516e68c68b52886710cc550457795ce2b8438a8aec8aeb3c2c3868f0b0d6e1c422b9c71320bd15be44e8e99041a019c2384501a0aa260a25bc66b10cd12b66b187e6890b430c1d1447784ca1cb438544758dde366c3f4444985d229ea1c8cac715722a0c5368a550ce62b9212fc6dd1f8d045e078862f04be1e7c317853f0b1e16043f987b50f723eb450b86d70dba11dc2e68d1b0fb2045c33e85230eea1de450786330f350e0e59f83a0864b065c33e43058d161bc216cc92d19f5091e36e82471f8e012215cc7eb182e1f2a137c29d0425095e0b7842a848b1a5413287310e1d078677186c109b201a204cc2e90131076e0428087214d048e105833081e301043218646808303c4020825f0c8a190430f80eb0f3e167c6448e03063e048c0ee81db054607847ef8245152e2b744e08a01147229b45728b6d14aa2ae42f28221008e0d2c2088461137614b429788191dca07a446783e9101e0edc41a424590022a345258a63155e257456a41e183b643c40df81e10f5e17944c741e183c2324c12b900f08c22a444ff8a6683c343a4547412381d60c7c3cf8e031912010436b80590f6e0d0c5c940f181d6320c020825f0c8a19043cf853f01e2380c18f812306be279c5c58c2d0ade07740f0879705fe0204259873522fa138c59941e19b2a07844c141dd83ba416a0f0c75d05b6020406d8df51c3a0864161842883bb3fd4836905d1b463b6c4ae897283b72b145788a9514d62b8c55b895d14a5048e7098dbb024642747ef8245149643445318aaf15aa07c403c4123800e09bc76c8a8e81e30104075879f1c06356436b8b30808303ac09180410f3e14fc07881db05f60ee41af84750f36277c88241db81d60c141c181230082187c18f86450a7e1e7c07884f3020219041bc89211f0209140ee822903b630941fa82db03c20b3426f82b9193a219c2728d3c85730fd43cf853f05720e341cc84230b961ecc50b85828573097429f879f09e61e6c1c88a330f660ae20f0c3f50e920b140f083a521620e7a0eec30100321e6c1fa82db04ce0774166839b0e920e940f04245a13a3f7c40082e905bd078687883250fcd03c607583050706048c020861f063e1914320879f0a7e016c36b80590f6e1ed42b980f103b6309434b83f505b63a6474b878308d60b144338cb50b6d03c6181814f002e02f4074817501e1076e4a7890b129a255c4aa8801214906fe87c8ac0830726d44fa8a2d164102364d889f114522c82020c0eb070634641ab85cf02460c141bc879f0a7e0c7c0df84f300820c043cd81d703c23384490808d07ca0fdc080858708f6060c5638fdf2205060e7c081db21e23e744da89f5145a2b7c53e8a6703062aca046c37912420e6c1d183a5204211ec0468fdf158236cc6948abf0e2a19da046cf81011a076e84e88011219023673690f1213225a469b86d1146e08845334041863e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25dc6bf87ed15362f34702495994fa3904378461587d6449220dc79f0fa61f540bc87b5083601a414b87850cda321a20dc7b702f2019c767860b0c1e137420d89590c2a1cdc1ec49078dae1ce451989070f1e1edc3e987d502f20a5c20d806909c213746d7823912b1241e39c86d7120d28ce39c86d70f0a28cc39c86d70f0a1e3c3da87d30cda3b3c6434a33994a31ca15fca33057e1b0a46fc4f504aa222446f80770c563a327bcc2db07f610a27b4c75f1b093d5e533871514c93d4623686c69e0b2d341e88fa29db706e41ae83cf18b210ac80382e118822d3476d4da194be3b446d0456f8ade291a316c3610c593bc61c38e9d0b653b6e1e787da9a7334e46804d139f1a16ba4e9cb3714c10b9636d8d1284af0f3c62087410eee095c4e942bf857e0a5417242ff85fa0bfc03f463f969a1f4a06dc0db00fd18f631e863e9d8b1e3c5194ebb8f3e394459a4eab8d2a1c9c740404596a21384022463f8c7e005a74ec8e511650c0e181807e9d3316545d642c18e4e09b434a86c1058239345134e878d2a251c62f8e99060611b403f4e2d8eb61d7400b4c6d868a31b2707c80b08b22c7a636c2e919a631b459b4d2f85f60e823ecc2f11a5d102e564880115a50b063ca870b0a1a1c3a14ec40b0f3e0bec044826b01d20e6c1658a0b0fb20cc419684d9128e1e6c160820f053a1a6c2c580671c5a045c25a44d98f2a150429f870b0e22136425a42c181120bec4a3879b0b06083c14e869b0582019c25a8e2c8fb30bec074879f01622cfc29b858b13c6251c707440b8fb21e7c17d8e871b9e09b41988e510f361a6c03f80b1073a102c00b8a0f0101102e0438d0308153a1e1cd83a11ac2067468180168fb31e7c17d8ce107720d7c6e7832d07362f141d083f5002e02c40b48b3f1416054c29b858b0fb2160a72dc31f14961e7c7018a63155e29e472d8117157a2b2429586729cb70c7c525879f1c06298c53c835103e22abc023858b015e434422889ba9ca3150c2a0807e996f069400b409d9232245c4518bf10aaa02740304b878a56246448b88a317e223bc75d8c05170e3f4403a80610b5e28a465b430d9046228c4628b71061a155a6b0c3a1073606742054615822e184c0bb861517af2a6c1b68a9f14e22a7452182e90a563a1447c890311862f4c04c83a50faa1ca439c895292031a2c17489008c2b045c3098369077e36e4272861502e62f5a66fc8010c4635820dec16d00d1037606e807e81870ba466f405f80be06f2045c52b00ba15447e880cb0186022a5dfc79f15ba2b6c5649143063e016436b8a4b14f23a846018abd0a5602640668bbe84c709b41314da38baa3d046d6468d8d1a3aaa69dc3fd07f6005a2d1c63b0b4534967fe905699fb1b0c360820b08de01a2677c0e719d318242b2429d853a083a5b9c79916e5324e3118abc98ff2b9456a862315952cb602e85db165930de3c9832a978b0fdc1cd454787ee005a2a2c5470a8a01fa040c1a519f901fe03f808081070d6c7119041192502060418081002d2ec60a085ca974740b41fb8426931303340f8834505d2345c5d8898897370dac7044041863e1e7c52a8041158e31fc75089a7185a1ee436b8ab914da2a0c057834315ca011c110845103e226ea020c2f10f3e2b742a4804115a614ac2e88b9b1506016455c8f8515c92e6e2e8852b05e20d1c79d8019171a1a0c34581e5186e2bc221dcac30bb62b3a0e6c8b1121225a41c0837f0b5a1f3c0e6843b098609fc7314b2395da12b45774b1381e63a72579c1eb001226bc18981611cb5281e2ea878717e223bc03a86e70b59261e326864b002d25ce01c803b1fdd0ade3f382b70fd5256e1b38bf292af1b6c6e6494f9106202c488c1391f651cbe34a872f120f1f4c36084e118e521363eb860d15e5185e3868b230f02113429184b48b73421446244e389c6158a2b7c46114890e0e1968dcf070514063cf85410b0107762b1856509c6185a0bbc3c50fae05dc28085fd022d05de1e287d50fae13940ee82fb003a05dc57980691ef202c4808417780c605dc4f54501878a1f543eb84e503ba0bec5e2829316ca01a44a7817703a627aa262c63912b51236262855088af011c24642ab98a21d5427c86d283bb0f145cc40458e5e1a545cd401b97723b144784017802e281a00cc5d10a560b4200bc0450046213400d8019002e1eac3d2834908ae2c4c2dc40458046213400d8019002e01147eb8d250b222fd476d4045804621344ab87a4807f228c7424023940e006400d8017007e261c35880450ed21e7472881dd1716115c1748ea1063a008c677852b0bb641b47c289730ade0c7c3408f3b1db50776022801b0032005c36b89110d0641b43b48e510f3a0c746748cef004614ac2ed84611e722c9417482f103ca115c6708906808b261c00d8019002e00fc358804508ae0d7c15586d70f3e2f9c67481dd1d0e1402155c9870036006400b803f0d62011415584568d631b745d14045a0da006400d80171de2008c08b8e510a56368c183803f1a76011448886731db60dac2c990d6808b006400d8017008a1b5c2b78baf0d613bc63cf801b0032005c674c58b19d11ac632786b099d314dc707495790062d4c00c801b002e1ffc4ab8e5719d2115a3ecc50f0fb13b962b384e11b553b8e7018aa69db305e430d44db89b6138433d4ebb9ac6) (q (ReplayFast.packedGroup 6 0x1e34450892d17a63ebc5be8e7f14ad31fe70980171ca21e6429487951c3213643a18e6d125a25d44628faf11620fac3ec87ed042e39040f1824b0d792e0e0758baf0b1e14dc29f85430afe2e0c0ca86790cfa14943bc8ed918f9107e29b853f0a86021c31b8523020215fc33e86750a22107c0db861b09ca1e025adca53158a2d6c55b426784ce0fd41d190150735121e2c7879f090e1b745d74b5b950229ac3398ae2920f15044838b5b18fe163c26286392012364c69090ac98ff03ac63f4c99949229146d48a4c98ff394429f8537120e2d6c3cf8c5721da31fc36e87b706862eda63fc36f0f6e1b5c80e8a9a98af192c7b44bcd953633045214b5b96b6192c723428385062b5a5adcb5b1c8d2ede54d8a4314e2418c54e4b5b8f3e1934835801689b3394481884d8968b1d8c3b28016920f241c326864b20f6005a575c2e90031274e5248abb155a29dc6b98a6092030ba448049079f6e206c723428385062b02480c8f1118624b447c8d0122fe28f47428a6090371d7c69d47d18d3241d224acac715a629545018aeb15061744480445f976e29c218ec6231aa10a0e5278acd1d0a29f212bc499205103ae12b831f01d5095e4e980eb850640bc075417787d61f62075c28302ee095c22f80eb0dba241c55f8a5f148e2a24694868306961f6418e8b448507095c22f80eb0dba0a0c24a90271556297c5238a751da234a43418351008e0ba440d44959c260a0c12b845f01d61b7434184951556297c5238a751da234a41a88047103512564838c568507095c4838c57157d095e22f80eb0dba241c2a48283063a095c24a8f591386384c736874311c622844968bc71f5e1f441c8879f0b1e1ee41a18b5b1c0a363a5adc3eb166e297452b8b3d9dce28f23e8c31f05051256141831f09291c967c28a72892b1f4412b828308be125470982e9102636e453985cf1e45125648380eb0dba117c12b87d10d060c742a48391092a256414188f10e4a24b42e785d11c862d3a3e8c2570fa11c96483845f04ae152424a88e31e722f1c48587250fa1095e07582830dba241c12b49538c162f22392c54908c215bc5568e8514e50a0e18e8282890f0dbc3dc428395322aa43928283090e11840bb80eb0dba296c59e8a848e4b2f9c1414487920e2a82141c0eb0dba241c3e08aa113ba285452d8a7108c208841a284871a7a0a0a22fc49508be14ac392831f15391c9622f852b01d612545ad831d0dba241c4ac81771325117e075849516b6241c63986dd1536117c768825786be0f3c12b87d488bf2d6c07586dd092a34a44d28c7f120e31cc5eb831f179a0d2c023823310ee308c22f8ccd1702254a22fc49516b62aec4f28a1d01d61b745eb890718e607c41a88c7f0f161e1c3e08c231856334c3558313062e117c6668289019236e4544878b0f0e1c944148eaf1ccd324e6498aba98ff2ab42958aaa98e72b2c2958abe97af29842958a5e979b291c2958a4896b72fdc5ad89d397ce274a5adc907205e315a5a2cec7158d2ca671687808fa3274c4838a7b08921f4418e8ae48fa3241c07586dd14ca0d141108b2906720f941f587d1151d2ca648380eb0dba2994110834516522b5424a8acb114222945dc8b431aee2b7c76b8e531d0a2afa594cf5913862a3c56f83eb1c5e2d1467d49d3920e274c550461785220a5c30b49d381d61b7418e8a990f82274c53889dd142a296c11083451a7a2a141419027221d274e53880eb0dba2a64243c8a5168621ec4508c230d06296c1108afb03e20d141198487173d125624a811693272b4c5658aad14c22924545895d157525665658aad14c229dc52489891575254e53b852b14e9137e5378a89151e29644c98a868837021c042876681d71e7c3db87b501d6106c62084df0fae0f4c819859306dd03ae3cf80ea89e7026452140eb8836137c3eb8d4f20663d4c39f890712a614a427984df083631043eb83d320662f4418e80eb17ad02f605e807e92a7106c62084df0fae0f4c7a9872920661c4c4838c5512a62a847098a9b1a562a62279c5691d4e327c49744df863a106c26f874116ca2ca448387291932173c389879f0f6e1ed44e983430b26256470184150fa2384c16f8e1316b629d476384f296b72d6c6398a7a96b739b45ad852b1e762f345264b5b959a2b2c11d8a6092b31e7c4e9841b0e822d9459489070e5232645eb879f0f6a164c4e9836f0f6d137e20d874116ca2ca4483872919321e7c4e984df1c062f5a281c3fd084d137e18e84de89e72afc6368a5e89bf106c39489070f3e274c3da874116ca31040b9816d1652326402b85cf0e7e1c4c2c984df14060e4226fc7b706de109c26f810b07ca0d0c2798c7f1cb6188c53b8c6d14c1137e7e484de89e7109c1f288671746005c6fc89590a5213cc08085870a062d6c3c149599cda370c17383a1049625643f682e91c8125664ba893905d225626e1c3911cda23c44ba8bcd1c0a31fc3f64bcd91822cec3548ed1179a31ce53e8a771c1629ca5e6cbcd14ce28f43428f3a979b07c41688a49149e382c52242df95ba0b7c56349d38f6e0d0c20d874116ca2ca44838729193231045c581770e6e0c742e78a3313a60b9c88681e51cda2a6c5508dc3164928ce54d852b1539280e5018ac693a739b46bf88e30f1a2f1c4548d9b15522a64519862313a528ce7368aa9118a) (ReplayFast.packedGroup 6 0x269c7ab843315be11241108595015e320c6bb80f312e12e0e2ca881f144618e45c180af1a323cd43028daa9c33011c67b481f8f46164c40f89a71541207e3e08577103e0dac550481f8f8215dc40f8b6d0b263f6a40fc7c10aee207c08b8c731cda3d5c85b8d01125a2f9c22488f09c1f0b847fe4bb585e62ed2702c4dd0a4d093e1278cda9b4f369c56a4de79bce2b7c39081829bcf1c7438a808c8867379c7ab8433069a15da3d9c7b3100a369e38a8ad6886710cc18f8da69be32b0438a8abe95672acc38a8ab09bcf29ac6f383451501379e5358da7069a2f9c2bb4211842229ea6d3cda714d60d2c5294da79eae0d2c6d0ca4f0e2a29326c7c2e100d13426684819b0039342605b819b02a5140e0d98502806731443aa8032997f07ac3554a918eaa2e82546c1b912b5073e12c81ce95171c844144a8993ce01fa537c59b0f79290659b87891a01006600c8a848c9b163c60540198c9a1b5c5d7864d1a12045c5458a8901d62a542ed86d70a562a346ac8a410f3e01643db8a6f1c2632fc1a180190d1607947558a909ae716546054d099d26193254bc58b1a112a3e34b807e950f114405749998f3e397a326c64d0b161e7c5478683150a380c18f8c2d015e29645208a6f1b4e11441108c210d55193608b8a8b0c9a2a5c5438a8f151229044cc8d731e4a2a126b9c52b0d06368465fcdf114dd266654689991002363a4ccca8d0ba2188c542852b0d06266450889d91bce37747aa82b7106a03ac00a8a95123225a45c88d73197e37c67098f3a9bcf188c2e8852b12ee25d44bd801511de13b448d88591e8a179c6ad813a950f0c7c542464d951e045c5458a8901d62a542ed8a8708c21e7429584110aa21c4c38a88f9152222fc44a87590c3e1fdc2d68493220e19326e1c2e91f0936862ed8d8f81d62a526acc36b0dae3822426c1eb1ab23daa30bc7690e521d6472a860d169a182c30b884c9ae7176c2958307133228443e687c911fa1c7c548901f02c2056c2a988f9117e3d1430f8895152e188c7928a8c8c9b192c3268ff49ab7189c517400b9772002c02e4d598f0e1e2c2a74847908e1aa435381eb1c1d063e0c4818f226934f67fe85629a57313c693cf3f0d793486178880f101620d48468de699ef349c2a94c2186963082583c029160d31de2a08c7697072e0c3f947d180421f42348c68b0d212d6e72891148a7b15148a041e385fa078a0aac53916b503be0aa8e5081bf14ec077407f81be01fa0a1c14300fd05260a4807e81ab035403f40d981b201fa06bc0d700fd053e0a7807e816b02d403f40ef8a7a01fa058c0b100fd027e04f807e803f007c0774153803e054a00ec01d02a5040600e810099bf291c524806114a5333653085db14bd31fe6ac8a9c82e30c0462f416782e2059c1314c779c4e15f2624c26b05992f6e3ce89872166008a3b1c79d19ee1d8c681864d00451d8e3ce8cf70fea1fe43b183fd00452f36521834b14b505be0b8816f0661078e10181e2977f088469f8879069608cc083833c860717946604145828a01fa06dcf9901b60cb2180c30106052e1e025885696f303cc7f74b5b81c617fc2b24b218baa337a58bc2e90d060d1472c42ab844221dc450892d12ea08c44cd901305562e12575c221068a3ca2495c1371641241e17481f11dd123d61fc8424913b3124189456f8ba2118449544879aa228dc30f839188f640e2137c3471495084e137821300ce321a168c2c704550b06076831f01da0db454f879f17a21b5c52d85370a522a6c54c8a711542099e17484610d0607c4461891f173d085631c8d8481db0854483853701da394429f87990a521e541338a9f153603ac5548aa71be203ac5388c03153a2f3407590af0c26300c47c8bb9114622fc48b89690b5a16bc32d8bdb212e1f34249812f03521c4c1d28a2702f60e845bc81d30dae2d9a133c2150a7e14dc0758c03120e394429487950f3e380c1c886d7058229dc53c8a7515062a0484e862318ee099c6a8909114f90b063cf83910dae1edc1a185410f2a22740f282150a7e14dc0758c030a520b0452982d115890b0629f8537120e08541c885410f2a1b5c44e81e50f3e1edc1a186571c0603ac6018e510a52121c47a82c10ade31dc1688a491482188c6a89091149d0b066498a891a5236941608ac085a30ba4168465795ba2b1c32b8ad291eb3f7c205856f1002195e5758a548adf292c5578a6321a20ba403c44878f3e380c075853f000e01041d58801177d107e531867315a90e4629b821501d61e7c7018b170a52241c1c8853f1806256420f8a0d13aa265451f8a7914ea29cc84e8a7b0c46001c6028b871146179c65f441f8a7e1e7c701853712b208540758b170a52241c1c88c03090e107c1a28a5914c6150e1f58656890f14fc3cf8e030a6e256410a80eb162e300c4838e510a52150c1c888010c46121c4bb88a310f2137c5238aab1a522afc1a38da089bf33042a8856f1499121e1c89091090e1f9a20fcb170722107c1d584df1481150e72d8ad4890f0e4471e8e050e9636cc5338989149d107e7098267083e001c6ad8e70883f20047ef8a4b171a2a32133d09d1e9d085648385370a7e150c2a08e510f3214a43cf858f090e2ebc3dc834306d203ac36b839116b6107c2418b830c3e18ec00b82671c2631fc0f2821500ce12d447a8e6d0e86))) (q (ReplayFast.packedGroup 6 0x23c442d88871435132e26684cb0f9d131e0238d11030a132426387ce9ea70b6c0dc90e30852015c82f4f3780ce018c30d4f239e46045a794c9a715513c8e3b48c5500813c5e2a481169adb0d34536453d8a8a14f46b685ca9dd31e646c48e509daf0ea47d94e9997e23eea64ecdcb0f9a2bc25d8c54502f205d45d884b301792ffe2f9814d0c6a32ba5ddc0d90acd1c3e010869d0e1d2b7614d817500d12ae606e8564901b0c043cd42a7854e1c7c390880c937711b40b8486181d642ba32bc0e517fd0f7e07583de892b0454641404195520c7c02043df863e42ba16fcbbb1a2101064dd8041060e218417482df14aa29b41a58add022e195c0f28eab0929010655489bb158e2184541811714060d7c3cf8ab900b22b94020868300320ee41ef49bb8a6e162c4dd8c9d0ace275c0578a8f0dae442a64ec9bb08de11b42c5879f21361ed24ddc5370b161e7c4dd8c9d2072160c0d18dc91dc932764dd8c9d155234662c58445015d32762708d191b5526ee4dd89ef8a6e162c3cf90390b06068c64e49bb88f629b457285370b1626ec54189ef1a972c5c49648619a9621844ddc445155121865368a831a963a6436b8ae503e2165455c879f0f720d0c4308a55015e011c2288221137521866a5879f10c1352e76b8a83022e280c2c78a6d0f3e302c57289c103e21a0c6a58b9e9daf3c945544ecf81b21592248c49112593b1e0d98ba29d7b067400e4b8786d606e42148425211e0a5c0348175170d1c3e385870f0a1a12d2723c07f06590f7629b858b1b560f742b34d05819a3412721c595185938ee35985669be3038c2b54de78b1e15043cf87f30b0618ec7704db787560262078c58f0b1603c432f4c09a30606325ffc467041630242b3832d08da0bfa233c32f08ce0cca5b5c0d300122daa3a2d1550f49119e3cb846705fd0f565b283d50e892a3e34c8a8e8e8b18445b28bff04161d1419887971ea20bfa3a2cb65041618445ff85610d8e1d1454748698baa21a26d3c7a11b0a1fdc1ff89869b4318f485980169afb14dc2c78f369a4f14dc2c7879f0fe6160c31d8c9d9b923b84239856698eb0f0c14e4c3582ea0e7a60bc5e110510c9660b858f124630d472382cb0ebe1dbc1928016986b305c3b0863c985f0b2c8a74c178f3a18e43fa4bdb9dc2120a5c1c1b3002d2ace1a2834b147d293e52b8a6114be2e3451e4a2d955a29cc5558b8d1489288e5668ac1149e29f453383511719235e1788e0a8117176c045484b9492033455d48279a4e2f2a40fc80112d225dc6ee88268ce7220c447451998463ac226fcc2317e21a9c3e484511939002e2ed800a88673af460d43dd89c2327a108c3dd18ae2f6a087cf390aa20bcc17a88ff1012234444f407ba31e1f045118577021e162c55984df04221f045118577021e39b463a8e430e26269c7ab843304420ba4750831f1b4202bc023807b190635f40798fef183e22840f88c2b11e21a344f88a291bb214cc01244df8f82288c2bb810f088b1e7c2c58c2c821f2db43e08a230aee11147218df1022e35f42ed84df0ce6369c559851915be207c6d0879f0e6e3d5c219804711ae212c4678917125a043c1db8c1718ce379a46bc7c1144615dc26f84451be20d7c08b8d7d0a56176c73684908a331c5451687210ce6369c3e08a230aee137c6f881171afa14ac2ed8b6d088a31d47218461180a38ec47c88ff1772228c3cf88bf11a2245c78b87370b5a196446b8f570a32227c24f46738f82288c2bb8f2509bf1f0451185771dae08446f887c1144615dc08b8d7d0a56176c5b684451cda1c4c3398da717063d5c5598db715be207c6a88c2f09bd2e0e3ee86dd06d20b8c7638fbf0f0a06a43a48517186919ce10887c1144615dc5c182470ce52e0e3e08a230aee2e0c6f881171afa176c7748ab28ce73d5c3e08a230aee2e0c6f881171afa14ac6d0867315652db63e08a230aee3c8c5b68ecf1be2045c6be86230bb614ac6d38b831e4a2acc10882471dd23d5c3398da09d9f1f047918b6d144615dc2228e6d1e52369c5c185950e2a1c844d389f51eae10cc7678f3f85d207c415588f10a522c5a794c7c1144615dc7918b6d0e26188c6be831f0f3e3a842c5807b185a02ba791c7c11446272c2bb4ee798ae34ea763c2e31f7e382416584289bc717846f14a23888a1e923d9cffd16bd11163e084450aee288c3e084450aee1ffc5b687b31d8e18e46484ec78e261f0422285770f661ffc5b682e3181a005c1fe88b6944710cc3d544458f8a39b43e084451d8e3b9c2ca8b83134e3d5c2198a2316da3b3c543c2e903e20c4c44c889316862c4468087e1166d288e2ca89a71eae1f045c18221086636845118ab30422011c0f88a8713753b1e4cc84458f8639b43e08df1022e35f42958ec7103e2acc38a846117ce111436e8b9a9dd311841b5852b04be012c42b80bf0aae23fc59d8be720753b1e6d08ec704223c94773c7c11b4e200476bcb6d13971e7483d8c571396008a767cf2504213b1e6f887c1022e35f429587c51cda3abe1748c070131396e6e3863d0fe91dce0d987730a4a2e8a72cc14d1615390e38f871b15bd390631b863b002d389e3228641002d38263be8de10ecd31ce704836b154d2e0e3e08e6d103e36845c18df1022e35f46398f250422033422488c311f201725c1cf250f822e0c5b6881f0b2a) (q (ReplayFast.packedGroup 6 0xd245be831503d62dac7338f5b09a50dbe3e080230392455c6158ad9163a298c17189ad13da1a8405188af07560bac389807b0e421c7c3ac87811ee20d243868b7d0d1a092c0f5826f9cc60e120e4c76900462fc41d587cd1bfa38a2011cbf107560dbc13781c90f9e01ec01185718ec62a82011c1c917e209bc1b783ab0f9e01ec01187630b163a8429b86dd162e296a0e4c26f05d60eac61580230f3a173c2c58dab03921ee2269cc6b11e10cde1439059066d09be011826f0ae2134a279c6dd1759008e13784f30046134e794804080471e441b788af17e20eac3e083250f3a300c3e7871300f622543ac87f707ca069435e824b0e161c3434d850b004612d4269905e89e71e441b7826f17e22ee41d587c112220c9460187cf00f613cc3b18a9a89e72ee4137836f0f2224445f883ab0f820c9460187cf00f630ac3b1859309e524465698ac71406176c4e085508f2309bc791457184de30ac2cc8a550ae201021b7c26f18563a441b787690082045c2cc8a550ae30d1c5be81e50ae22aa22ecc46f190d16ae4e58a9c86df17641d5826f1d2216ac3ce83070b26272c1b78b9c8bb30eac1378e910b561e746158bcf20ca290c04c858b153516ae5f887c100821b6c2c78dcb193a1f3c857871305c63b1470142b18f2a38ea156cb3704421762145c3691bd909be145826f0b2a30ac1d582eb055a16ac55086d70f7e0d0c5be831503ca02fc15845ab85160ab46158c5514b60d144df42ad84de0a2c2ca80a3115e30ac1d582eb134e266442b8b7d062a079405f8f33122226fc1588acb0d1a27c45f083eb055a1af2158c5950dae302c3c7879119d22d9a156cc2b0b2a269c4cc8857062a02840ac81e7017e07945cb8bf1004a203c25d85df110a1f3c389871b131a0ab415883391a7e25dc3f685ab11e21a0474089991afa27ba488cc2b07560bac42b831516fa2e5c05188af17e228f44e88a6117c20fac060868d0d7a09ec0e28e631012177c43787cf0e3e07da42bc30715663b02137c28b18560eac42b8a9f12222b544a28cd7068a298c36e8e8304dd25160f281f10ae2298a488ce930515215e14580a3115e2fc41d587c105d620046f28c4f0f9a1c4c26785cf10ae1a8448881e500560a1c6d78eab105a21cc618822f0ae207dc6dd81c51dee420a488c8570dae0eac1458c2b19ae0d0c54b485797e20eac40087cd189e133c6f280a3115e0bac03d86e110ae26c476f83eb0ca5215e5f88801189e01ec37083ab0f9a133c6f28ba50516028c7b6885713522a7441688151112210448881e503e215c453049118a9222bc61583ab05d6335c18c834716d5215e5f88801189e01ec1d587cd0b9e0a2c61582eb10ae3c3418c485797e2200462783ab0f9a173c14585391eda1b842678de5174a028c45782eb005607ac352882d102a222442d8fb3025e171c30f83eb1cca1af40568856910f0d1c6a04857931a1a8e039813c8517045c1454435948e10d41a88a5e886b0eac175831516fa0c1c4df8e731da10a2e3ee8c2b17e20a2c21a8abb15962a7435188571b6e292242bc6d71cf91a8e3e08c030d4510d61458435157e1b5c2a18baf157910d65f883ab0a5601844008e4b0d020eac29585db05d610d456a8aa118560264526836b04be012c5328857068a36f221acbf107561f3c3898bb90dae361c360428b8fba2fc41d582eb0d0623c4519828b157610d45eb89a701e2163c351c40b179510d66158c2303e210d418c428b98562fc41d583070a560a2c5e58fdf0b1e269c7688e5d14bd0a2e29588af18560eac3e082eb060e0de460185a701e20e044d383e51da233345c38cd706a2291a0e4c3431b79028e50a828b143a028c5188c2b03922df40f28571141207c47498a288ae3269c36e836905c6166482541c993320d1c50240a398560eac17580a3017e45e2051c28b143a2fc41d580a30e26313c3e788050b9e342c51240a387562fc40518a2106062894028804d00da01bc027806b039202341458a1d05d61a0c47885290b12342c2b385cf09c21f3c5e5807b0ffe28e42b884728147167c05141c98392028e6f780a283932fc41d5830303922892181c8051749072650a81c9051628742c4852918562fc41d582eb060645e405f8d0b0ace173c7fe8bcb05c21ffc51c86390f4230346298d8c86071624389873d10fe313c7fe81b70ffe19e431c8a3883930a2c50e8c2b17e20eac17581c9189e1f3c40285cf144a0d2418a80bf1a15072617588f10d4227140288985009e22bc61583ab06922df40e4868d12a21c8c4a0888112222022145cbf107560bac14587cf17960c0c51887ff014614ac351852b11e227140288985009e2ee434689510d1e3bbc391880f12890c0e5f8828b17962ee478b8a210a56221c51283031002281450a8a3906d628646028a290dae3732443cf17144214ac17588f10d062604514428b8a92176c510828b022e28c2145cc2b07560bac145854d22f10a2e44382eb0756176c05187ff17e2313c38987a3144230ac5dc88f11eaa031c18c81e50d4a28a4021828b0d913d5617588f117e2028c3ff8c4f00da01ac02688af1eaa2164442813d14363ffa7aac2eb11e2013c61583ab10e20cdc688c34919ad0cde3528336910f2fc42ed80a30ffe313c036806b009a22bc61583ab05d60d4c1f583150d7a4324063854d027a) (ReplayFast.packedGroup 6 0xdbc41449b58372256c0d089978b2241324c2c1c900460bac1d58c2b19ae0c6405286a315de028c4578c2317c20d1c0ac80a115c21a0c55a8ae1005226142a480d3107e1aa46788a8a930b2ad45708b711585058e0dc816321c5260e2d385f08d470c1c3ff911c82c7148c6f087831bf2015c4cb40a598560bac1d583190052335c05188af17e2313c3e684cf02c61a8c35080a5130a205476f885b108226d41aa88f10dd20dfc1c281870142260c09e49b581462fc41d587cd189e133c61582eb063200a435186a102c6261476f80a50392008c45789b515dd27165f88c4f115e0bac4dac8f107d61ba435e498598560eac66b834917e2008c17588af0ca607241f58aee814b30ac17583ab06322fc43e68163189e335c05188af0a9a02944c2827f0ca60e140c385a7027a216441f89b4930b02942a68163099e00a440a884113691a8e61582eb07560c645f887cd02c600a466b86a30a9a02944c289b5868e034a4c2cbf107561f3462784cf0392028c45782eb107a210442a88151eda09fc3298ae5070a0fbc2d3813c8d4730ac17583ab06322fc43e68163189e133c0148cd70046028c47886a306aa03044fc8ae118d64442351c2eb17e2313c03d86e118560eac18c8cd700460c1c351916715c1260e03080d28d472fc41d587cd02c6313c2678029014622bc1758f6d1ed62054416885b108222245b58fb30bb61a8a4a6c6510be11e7634a90ce8d472fc47dd83ab0f9a313c45782eb0a9a031c478813d030e1af486486a31435192e5f883ab0f9a178462784cf014622bc175879d0c9524ae4c686bc8c970cdc478421581462fc41d58c4f0f9a178410a898286df3bd4478426f97e2313c2a4871d0756339c3e685cf099e19440518c2b05d62e5c5be8315020a17c405f89830aca21c42cb8215000a273469181f6842b133c05188af07560bac10a879d11e10856349871d04dd07260e48bf107560dbc38987cf0b9e192c10a85890ed6346a325cbf107560dbc38987cf0b9e07243b487c10c7231fc648864b0ebe2e0c4cb455b9f62037a1b7c64b0ebe1d8400b836f03921da4175855b185e0ff45ee892a8ab722dc0e444d38ec218f4269875f002e1b0c2ad86c6925728cc4a848c793f226e45824805927222bc4fc89b9159e3ab409b81391cc6348438d86908c9708540e445158ff634ec606852305c210647fe867a86df07241b78aa307f71d6410a436f8ed2008c05188af18562fc41d582eb06de0fec03d8acd13ea26d456f85150f9e2df42ef85e103e620a43ce874287f707244578759116e0f941fd86bd0c7a092c7c987f486df008c61583ab060e0dbc0f28cd7138a14561a48ae686df07241b783fd07f6005c31e8c0d0a461d7c17084190cf619f47fe85151b161b1a28acfbd227610fc28a436f83921f041b78c91161a1fec3af894d0c96156c26986c28ab706cc26d87690ee21dbc281867b0cfa156c76c464b8d8e134e3c787f886df18e40e4c769004622bc61583ab05d60dbc3258ad915aa201451481c915ae1a543ac84d30e16092c1bf83e5130a2c320e4cc2b07560bac011864b15b224ac5318353062a02fc5be81e7118e07244d689ed0ed2244405188ef115e2fc47568a030f9e1c6c1378e6311e20e047ff85290a5614cc1f286eb157a00942d880c90c3e292c3fd858d006a1d7c6298d98940726b44f680a3115e0bac2ef85e1140528a6325892b14c630ac0118ad906a62df4463836f15aa26b44f687690392244405188af17e20eac17587130e4e21fc3e78e0d02ae177c501c8290f3a2542495c0230c962b641b78ad5135a27b43b481c912221f048ab80a3115e30ac5f883ab05d61b64171892b07ca0ff41fd86bd21922d4c09b8139069213a46f08b7d0e261c9c0e287cf1c1a3ab4690492b8f82008c0e4915705c60dbc3258ad50db230ac56c88050ed224440518939115e2fc41d582eb060e0d2418a892b0e261c9c39d87cf1c1a1eec756836714963d6c50187fb0f0637e42934a03935a27b43a4875f0ec22d4c348830502fa094c690492b85c61b647df8de1128a1d845a98abd121e2d22402c3ab03ca3442325c0230ed2072448887c122ae0dbc5f883ab060e20142ea8ae10f9e1c4c325892b15ce271634a87590e1625844e0c6d91f7d24ae5f883ab00461da40e489110baa1f3c40287c122ae1c6c38e89c500461da40e4891109d21e441f289c08f23008c4dc89f9014622bc35e90c904a204d4495464b97e20eac0118769039224442ea87cf100a26e44fc87c122ae028c457879115ce1c6c4e284e90c960f9435e90c904a204d409b8ba68c971d7c32587fa938b35344e0cd751b7e1d84806479197e20eac0118769039224442ea87cf0e260dbc4028ae10f82455c34a87910eb22c3438489858a16393436349458db20b8c2ec86c892232b3c4028ac884df22bc75686e904dd1e762d38e67038a3ffa1b7c76900460dbc5678ac9100a37f21b7c6a100462fc41d587c10392455c1b788050baa1f3c03d87591b7e1e4601186f398ae3532269c70d0e12092c3c78d5706fd0dbe0118c2b07562b641b781f31a210dbe5f883ab06de1f3c2ef85e1135a27b43b480a312720bac41484d31c1a1a1447885a51cce094c37944d3935a2fc41d5836f0f9e177c2f080a3105220fc41688891996176c0118ad913da22bc61582eb0dc2)))) (q (q (ReplayFast.packedGroup 6 0x2fc40d186790b9e1f3c38986c908a213fc0f381ed13f200ac5dc8377004902de01181c9014e1f0403890cd037230ac1d582eb068a0c5405f822f0096164409640718046000c4fc80a7014a00ac05188af17e20eac62787cd050e133c03883eb0d7a071405b822f03e23b7c37480a500562fc462783ab0f9a133c14380a31996072401187c105d60c1c10a88f122e23ae44a640b797e2313c1d587cd099e0294143802b014620a401189f905d60cdc325800511e101c601188af18560eac3e082eb060e0de40ab85eb02ba041456c8381068606e41f28c4a800730ac5f883ab0ffe1f3400183490209000e5f887ff189e0eac3e684cf014a0a1c01580a3115e0bac40a8829105a216c4388889016e30c4117833711e2000c2358005001207141bf838507de04f2002c0a517e2313c14383ab0f9a133c051802b105a22244148871102a216c45782eb03ee339c7d980ad027a01cc0c3892a8007000c038800513da07dc1818ce7137902de052802b17e21ffc62783ab0f9a133c14380a3102a216c66580a7115e0bac183865103720d4c19b826f11e238c44ad83e50d7a43240e280ad0b4e17c409e80711d71029e05b80230f8242ac0538c3117e20eac3e68c4f0e2602940f281fd0d0e251401187c12156122a0fec0a717e20eac01187c1016e42ac3e681fd09161a1e2f28cc51495122e6628a4683fb2fc401187c1016e42ac627807b0dc2029c1d587cd099e0294143802b014622bc61582eb0a920d2418a8105102a20b44208889198a2daa053cbf100461f0405b90ab189e0eac3e684cf014a00ac0e480a305d629447148ad90b3e37940fe833711e202940158bf1189e0eac3e684cf050e028c40a885b004622bc183837917c202b409e80a7031e221a0fec307045e45c205bc02303fa122c52880b700460eac5f880a503ca07c45708c2b05d632e41a88315017e3d6c6ec80a3004a1a1c56785df0f9e13fe389871b09fd1a1e7848ac2804b2b0c4fc802b004a1a347848ace816f008c2458a51068e122c0118a5118560eac1758315019a3d6c6ec89f903fa02dc32880a50056028c4578bf117c20fac35e81c504f61e0c3e78791105217c4438880f0b4e07dc34388f08f232fc41d582eb0146008c05280b703fa122c6158a511bb23d6c18a80cd158622bc5f083eb0d7a071413d87830f9e173c05f830706f212ec2ef8acf0f222164442813d00e6063c2b6898d1a7e25dc30a47918a7227e40158871101e07dc21686a11cf51e0e53482e313f207943898fbf0092090c66a817d098e1c7c38d8ae109ff3bac57344c780562054414833710b6203c47885310279122e3288c2b17e20eac3ff87cd06a60d241aac10504df0bac05180a500562fc41d587cd189e133c19b88f10a520a1c41688890ca222bc61583150a9a17c423585a7000a27941378fb286a702945f887ff189e0a1c1d587cd099e00ac05188af18560bac58e83eb06a6432418a81051dbe27142a6898283fb07f41aa446b814a2fc4627828707561f34267802b0146192c60b4355814a00ac01180a3115e2fc461183ab05d627e45288043159e0d5453486d915c22ad40f981eb0d1a1a0c4788cf11cce398c44288291f6617846724355804602940218acf014630ac5f883ab05d60d446ec8f5b08d62ad426585df008e1f3c26484c306aa11fc314875509fe23342454355804602940218c2b05d60eac5f88acf01460d446ec8f5b08d6177c3e7871b03da00ac4fc81e70d1a203c44288af1f6604dc40488e710162ad402384cb0ca2152c5fd88c70d7a0a9411a887d11a6131a05bc02317e20eac27480b703fa0d543e7878300862b3a3c1c02313f2029401580a3115e0eac17585e10bbe14341c08fff04f639aa286c5df0bc2008c4fc80a501460bac2d3813908d629a436c8ae103e62042235c9f900561a3401243558a4602dc0fe846b004629444fc84e9010e30ac1d582eb0e261f0c0218acf0a1a04d41aa871b0e3e2b9c5708e2d0db23c04534835119720c5456180bf0d473ff4685450d814a00ac05188ef115e0eac17583811ffe1f8c1f783ed038a2ea42d74355814a0a1c389802313f200ac051835488d7008c4fc84e9010e029401580a317e20eac62787cd0e26133c1438043159e17841aace6b0f222b9c76f8e2d03e21e041718a6883fb0294015802301462fc41d587ff189e1f342678287008607f44e68a49042a178476f882903e2192a0fec35516f502de2918087014a07945f883ab06f21a8c3ff8c4f0f9a1c4c2e78de10ef60b843ad85130a1a144403d893103fa1b24034846b0f0617244aa853f1faa02dc2c3478397e21ffc1d587c1198a337a351c023185629443518db715851a8e0118a510a4602940f280a3115e30ac5f883ab05d62f841f58347025e1af40e2827b0c6e07f457089bf14d20b8c49b87850f061c4c3ad87cf15ce173c2e4880483fb148c4c28de10d920b842378ffd126201a2052c1c9004630ac1d58cd7014a1a8c0fe834714a1261639e887f1ffa24c20fec1c900460eac6158cd7014a1a8c0fe834514d107f63e081c9004602948668ef30372261417583ab1856335c18c80bf0d4627e41a180a3115e2fc417186d912b6058c1f286bd2192056405089b5002e271c16590890e6a09043be8ae703fa1c4c12682530f9e0dbc56180df20a10dbe01485ed0a9a) (q (ReplayFast.packedGroup 6 0x261a01ccea10d821b0c89d89610e1900de01c8fcd03a227c449a88a91266234c0e48037007a079c1a1897280733f340e889f11266234c0e48037007a275401c836303cf27845f68bb313c900e64ea8fcd126a27440e48be7139a22a4410803b006e00e41a5821283a324d4454882103921e7c01d8037007207444ea82e513a2079c109c23303ca0cf4178801919c227720f3c1c90f3e0d0c5ce41d1926a22a40e4879f12e60d0c1a28c8d13a107264fc89dd039228043d081d103ce07f6593898683cf07246ba8a0083a307247738a00839307245fa89cc839307246c889ec8393072401d803903a222947b089d903ce0d0c1a4834d13aa27744e883b918f1079e01c803b16f63fbc4fe8e5713a9074601d8037007a21ec5a18c1b18721b4c4fa89f10e921c9c3c0877b059e1b644e8834d0469072628b852513c2072401d8039114a3d844ec81d10ffe3d644fe41d18f4e27741a4834d037240b44ea8c5913a1072601b803d11a2123a08dc20906b60b8c36c8f99049209040ae908b188e012408d891282bb0d6c36c820905c609247cc83cd16ce1a5c83b80d7009104ce4b886d0824b013440085d51b5a1f342d685af0512130c0ad8ede81e31a6434b8bba816f09b41328149027e12a4034409d810a3582022c09d0e522e040758ae10fa62e3c3978bc90db2011204ec0eb0e522ad43ea80eb1ca62b0c23086830e522e0453f83bf15263224175806f0a5602dc04e82e3118629a448f8d54816f03ac1df8a93179232240378e53158614ac3948b8114fe0bac23086830a4a3dd479c409d809a03ac1df8a93179232240378e53158614ac3948b8114fe0bac25d83a508c21a0c37089b913f202743c08aef0e92392c461878d125a247c45a8a910d9a1b3c355847d038607cc731894f0a960e0204ec3d117920efc3948759227e2d44823406f81d62b3a026ca1500de28c40268a09013a163c4d3409d809a28240378a310f3e1b745cd8bcf0092008a04ac7350f65024e3028f4a8123396c6e3875f1b41023e0a1806880df1eac50a806f06922832037c06f144a0134504808d191628d2046c3cf161e3162037c343009a28241a4834f141a281450a81b905c62a3405083e5074a41041e783b90a4a28d40358a390ffe01b433d861f034a0ae42b9840c80db173c2728d0d1fc901ae2928f7907fa18f400b867b09ca28ea028c6d91885013e66c81fb01bd01360268cf31461013605b8a15012201345068a19009e3c0c228831f1a32281450e8117019a288464088f700b9013e0268a0d11aa2084049808f068a2482026c06b00da013c037804d00a2285450c809d011a025417d89cb14222f9c2228a39140a257450e409d8f3e016204ac06b00da013c037804d00a202343418a1514321e7c7928445185a289450e8117012a28843b1807b0add025651c835f0f823c9422280f1144a287408b8801012a2884295809c820b181c39c9060816f03ac51a40a78ad2114458a40a585fe020a051c1b30ce22ca2050c35d21c501c613283a080830d6c614402580e2010436d8baf004901c6020879f004a1cdc1238aa8804b010479485930f3e01240208aa9179e0104011c36905c61b7435887370492074410940058392000c0118aef060e44740e4800300461eac5774003800a00945f883ab004607240018ef30f9a30ac18390451c6a30c41a98354800b2fc41d580230392000c77987cd185608bc0028fe7020900165f880230392000c7798c4f07561f3426780a5050e00ac05188af05d6205419b885b11e201c41f789dd08d60014004894280e32fc41d587cd014a22bc35e90c9038a169c002402580462a94001c0a5005607940e48023014622bc5f88bb907561f04175830706f2029c0018071219a06e40128a6905c60d9c4ad90e307ca423c35e90c9038a09ec05080b715c207dc36c886f10e6058c12089c7034a049441684cb026602b409c8acf02ba2b0c2f6855682bb17cc5af41338372256c17183670db209040b189c702fa21544fc88090d1a04f2092c9f902ae04cc09a887f10122b3c364842d08e217cc87940b7915e008c0dc8a6912b60f94864812f06ce0b8c87180a503ca1f041838379024a02dc0ab813507c22b3c14f804302c609043be8591138e30bc82681a5188e2f5419f4125915e0f9486482eb015a38da05bc0a5115e008c0dc8a6912b60f9435e827b038a43240e489f901462fc41d582eb06f2049405b817d034a05743e785cf2225057638f84c6816f06e4534895b058e1032050c0a5115e008c0dc8a6912b60f9435e827b038a43240e481e506f202fc0ac80a1016e2b8409282c71662265a092c02314d20d9c05281e505c627e40518bf118460eac1758241156a010c5678807026e143467884c70f9d02de05f81b912b60d9c17186d9136a058c4e38240804b1f040e4802300e24334053859107562fc40518023014a079401580a7000601c43e081c9219a07c40f68c2b05d602dc1a18315017e22bc5f0815907d61af455a824b01422b840f381b902062ee40128ae702ba15240928acf08761f3c0fe8ede824b07c457086950e4e010c38581251c5907f62958fd082bb1c9c4fc80d30f3a20f4567868d1011009605f81e703da27e45f8815d0f9e173c1b78f07004a177c567415d93f21c6c3748025109e23c2092c22f009604940f88ae103ca) (ReplayFast.packedGroup 6 0x38b41fb81b30a9f153c213487d82a2122c15386ab153a1c3c11b8ac91022153e16786ab14ee122c530834505d208dc5648151159607c43418221046221dc611854f11e22e7c55d852908a2165469e48118f02148c2928ec7002d1c3e03382e104ca1c3c86c46ab82a2122c11b8ac9153a0e0e17d879f06be0ee4670916d1c860e0a153c23715920a9c53b8f2515390a9e56681511596102c568848b14c23ac448f8b751aee009211bc87315762a7411b844514ed08de3cf887315762ab42458a611cbe2924023815115961e8c0378ad1135207c41a886ab104621e444b8233046e0c6c1538cd28d5700944398abb0f3e397c524848b14c20d440a88acb03e22ab402387a300de2b4440089a912d23db46f287e505ca223c78f88771846241440886ab08a23462408c3510f121a2440847e590021f92439c7a300de2a740128ad110021524245815115962ab418f895913260c841dc829d00f5211e7c188471b5513ce2ca84f290971e7c39b48499ff61fa228dc7570fd1122e3cf8e031539054654e89cb02a1102e3d1806e82a31b5c3d18ea1159e1e7c6ac8059159e2604567879f179e2b240378c0315a2102c5568abb14c229dc1a282e904420094524884b13a6011c4248e7103ca03cc1d980ed10e6187c0a8847b1d562b343a5868b12022bd428d848a90e736947558acc90e32e4c180486385f6376a42cc34b166d095e128824d04ad213e1b48956908f32d46414701810e021424180210459195e6388c828bfb13842bdcf3513dd14f6236909a8a1317ac32d44eb8c1e3dbc5b244d18a6e3aa2242c36f1c71119e0338e1c889b0824268436186c241c220dc07f0ac9101e07286571f96037a147c2530db5013e3cc804e851b03941b0820908cd0486237812084e31e7c6b941db8d2a1c220d7c0e7151e34c403441a38d2e1a6406b41218e761b2208cc1fb0081010e29c8769010a05345ff81a300420464090804305f612140d28caf18d217342fe83c1089a42bc697879b051e1e7c61b834317dd010e09081a30042053429c80430bfa13ac657853d094e09c481581ae808702140a68121008614e471385092071010e3b4812102322ffc85781a30042053404285391c4e31a428481db0f26106c0218407074237a4146877c880f04843b4814d010a389c021841b18d20a5c14f877c83b7273c07e857a8243068c29c81db09661a6c275901904ca458414f8f8e8233068c010814d010a14e41fb8407090a1e4c0908509023206542c345bb95ce0d2453e411987ee05340908caf0bf616dc2dd8c68822b046408a85668243101c1fb8e59034600840a6853903321c04275853d094e15a42b18271205a16dc031828d19fe0484210470183320fdc0a690190bf616dc2ddc28d1745101e1fb81a3029a14e425984eb1fda406413285b687c701ec3e441a3908e05340d18c6904ca32bc3b483011efa0fdc04e805707c61e3c38587490bfa0e945ff90af07ca173c6e98aa687c705340d18caf060231a47be83f70ed20f8c4238265013a0a5c02b85390b9a1e6c38080430ef90f8e0a681a318d20c042038f7c8347211c1808539034a068c2dd83e309d5211e29c80870c8a252a420caed19ce2b821f1c14d073a3df4255814b176201a2138c021010a14e480c827109d615a47c784a7205605d481683e2907715140a785ca906b085446148338e3a1c6c16345d78caa095a2dac5b50b6217c42eb8302906338c46c08a68905b03ec2c0416f8f263194104887f221a05bc33d4573868e0ba4400897712ea25ec69f8bf1123615b443487cd0ae60fc46ef82251a8520ae58b88a090532dd45888a4085030a043c8481f82be032c67b4817879a0b1a40ac36f058d20460f88c2317e230ac4c58317060603041f0404d809a231a01bc04d1dbd002e01b804d00150a9e02682a6901f00dc79f410f806e043a405c037009a207a12bc04d006e095a404c04d006e211a155c0370555201e01b804d11bd20160268af28fc700dc0268c24839b00dc02681cc811700dc026808a8f6f00dc0268b068f4f00dc0268f968e67013401b873288af00dc026845683eb01340fa4015806e00522dfc0370b7d128e026803709451e7602688b888f3013401b84788f2300dc5c24783809a00dc41d46db806e013473146b1806e01344d54687806e013445e464b809a407a2f8c0371ccd15ce01b8e9a8a9700dc02689b28a2f0134515450d806e3bb227fc0371d71133e02680371dfd131e02680371d6d123e01b804d0a95122e01b804d109d11ae01b804d10c510ee01b8b46843b00dc10e400f806e003a1fec03710150fe601b804d1d1d0f8601b880e879b00dc4044385806e01345814377806e013441a436f809a00dc4184355806e013440b4353806e01344154077806e013403b433f809a205219bc04d1059015602680548607013441442e5809a2c7a163c04d19950afe0268bfa84df00dc0268cb2849301345a0423987722f1210ac2f11525084e55088e9154507465778a9315c21a0c73241c9975635c455440db836203f4093403d9a12160a01dc0fb024d00763b4835d07720bec5f283f9007620cc0d88153003a035c196403b877223d201cc2ff01b500de0e4879f007600f401b86810d161a0c4fa89f10e4e074436987490dae3aac5e8877d0f6e08e415f80590071079e3fb8d8521c2))) (q (ReplayFast.packedGroup 6 0x384c1688bcb0f9a1bdc4ca8a7b14e628fc52b83af075a1c7c2308047066e3ce479788910d4a21dc78f42d19c2600640118325004a25a46548d3f118a1b2c05c401380461e7c168858f00250b460118a710456152419280250b363e4408b8aa102a21a0c29585db11721f3454c896908c20c32141c79f002508ae4c0802283af166c7244183845208ac16882c917d5041e34a8ebb04da09cc38582c90455009e01680290aad008e09d802721de1da40a8879f04222f9c00c80230ec622543ac8bcd130e1fdc1f2904f14b614ac11090850fb1008e013813b17ce084400c90ef0ed2054429580230bca15240eb8e6d00f60bc446288c30f7a1d0c4b488f910ea228449687cf0aa60eb4083818314b9041e17882210696216468086d1067a0f9c1f484fb020e1e4411a41d78276009c8778be70f3e01645e6821100321da40a8852b03ae1a043cf82f114b623041108b43199e1f620ebc6d7004e1e7c02c813b17ce084400c90ef0ed2054429580230bca0bc40eb81e50d8a11445b78f3883af2f3429581e714b6075c54c41e785e221dc4a88aa283af088411980471485009e09d8027139629c2013c1d70276079c427831f10ae008c2a487630ed2054429585e50f460ba4108802700320eac65d8a4f145a288c06780c70d16025c6518f3912c6224c23e84cb099d079e0eb813b0ed215243e081d50422164c22f8bb683b7084400c41d783ae04ec3b481510a56008c2f281e705d2076a0f3c76902a21e7c3408e6d0ec622543ac861f130e369c0f387f705860dc438987110f9e124c7a041db82761da40a8852b0046179446288c312d223e4108801907561f3c03d81db180a15c20edc07b0ec62a620ebc13b0ed2054429580230bca29ec1088e130e49060e6028a6482771524011813b022e21ca09dc18312f6246c4bb88a312ea14ac1da80230bca154436b85e5004a2fc403a86230a5623bc2d684c310021f3414485af02b61c4c350802d08a20b1c0928daf0d82215450381d70d2e231404f837b027628bc005418380460094311852b0b3e0ed440085490bca1e7c0c1855108a242f47278059083e0dac6a8828283070094311852b1002179447c88a3117e25a403a87cd051216bc0ad87130b5a130c24987eb0fce0adc0c387490dc613dc0ed8182876b3c5c0a88023004a188c29588010bca127c4bb897511462fc4477807507c61f342d685af09861b840ad828911a630144d083370d0622ec4628e6505d20ed224fc023004a188c29588010bca1fac3f389f307ca1d2400c849f11f2228c45f89690b5a16bc03a88cd07c5127e01280231002188c4f980190fce1d243f583e50a56179446a849f121225a42d685af00ea23363e68493025e1c4c1d28b54893f008c2f280251002188c3f388d50dc2377415b852b119a2ac47e88d970aa20e1422988d911e6127c2d68da311ca1c8c4b682890f9923366ee8623056e14ac60289a10d06365c46648d59c7a301485b48d3936200da2dcc97517e21f344bb837b0b71233600a8376874f2eac45f83a691731a0c1d88a5b05d20d140f888f10555223e73083e2883f1e7c5ce402380460c7c54f4023953e008c53c854914962abc4d6879f00b2380c56a890b022e298c0a8865f0d06011c2958d9b164a104447c88ff03ca07a438f88d119c2061444f80190b7e239a011c0230a92045c0a84023883e009454f8a4b019a1e7c295805d004623e44818bcf16ea2f4c06181e51d562d3a20fc9cb153d008e0248a4b155e1e7c011841e910f188c61989f28f7b291c52686831931123e075806e86fb2cf452e42f98dde1bc424c849b092e0944129824d05f2230c47c837d05ca177474b437d891e0e143158e2a85f30be41be83fd0fda18ac1c2444b8a5634121afc3e1110905de0a4839c80f325d44778977114617742a981590b5d01be0bb859302ee163c45c811700f22b8c55b88b9158a223c5358a5313122a046b1888715e201bc5538c0306be301447f8b3b089627fc0f28c29152905de466879f02ee29ac3de8be315011ef645c8ac5110e045c037852b00f22b8c55b82e91f0a097c601417791722b14443811700de14ac03c8ae30d0623345788d63045e08843de8a8121460d140bb47bd8f3e1ef2466ca53154e2adc45c8ac500f22b8c3cf89a7185a29ac4c48a80917301e445c8847154e13be2fe8d18890b13bc24248c78d06352c68048bd9ffa15aa45cc79f1cbe2a9a415c2e910562cda03cc6d718e62adc4478a6b110e1e7c36b8bd115b6294c5538b8b1d422a041108ac5022e300c174807910e614ac0f28f3b1d561a2c574488f8f3e3b8a443c9cb154d0bf617e8d8890fb1cec7e9481b87ca33d43fd47f591060e12355c0c7019e205a319c36f106518467368db08b571fe440d87f489170d7431944819fb2120c28887088817120460942a78c223102078c79501e108de6569156845b08b40ec875d0e15066e0c9819b025505462d5806f953a08dc564806f1e4a29da037c2a700321e8c0378ad107560542153c2a7074a1aac53b840b15a20546012848b14c20544565854f8d0607c417483450626360c5438c2b0e420aaa153c6ab14ee122c5308151159621f438982a707ca31b2153ca9d046e2b24153887d1bea06dc396854e90fb1aac54e82a709160544387888710fa0fd41358c18910f2a7411b8ac9054e) (q (ReplayFast.packedGroup 6 0x108a1bdc71f05c90dc672b8ad080d701ac19142df81be300416f432983f60ca406f8564861b06e42cb80931aca410462c804a80d70c341b8834302a22b3c3ff8a9d15a60d3c1a68a4914c206e454682e318b201ac820430d82a22444186437186e229da187c6a9061e1f2a1b8c15106922b3a191c151061b1e94567416182c21e7216fc0df08350b464c385aa858313bc423421d923225a44bb8b910cb21f243e6821d0992192a14ecbf111de3f1214ac22110b20d2c02388a1114a22bc43d8b4307020dfc11a9017026e09343c842678de62a9212fc97f0805091e20083ff002e1d7c394825f1696142c123870c84bf1ca43c7870b048f0e243ea422b8f42315c6e38017130e42ca0f7cac30a5625420cbc5230a4a09a48208c59032e06dc4e38b7e8347068c83b41db8eca261a0e4c2e91eb906ee1b38dfa832b16447a5418585c643aa07fc5e90e3601d2043c0131536162c0098a9b0f3e021c52d80ff03aa1ee4550834303e20614109892917a626fc0ed41858f3e1ee41a181d515421d643fb83e50a6e20aa07fc08700262a6c29b80fe821f24b44ba848681ff008c3e090af004a30c400c8a5b00262a6c183810f030a2a842a783b101fd06163cf86d71d0d043e52d8221068a009401187c1215e1e7c55191011aee187c49a858111522de207fc3450d06203a043c01318aa2a6a011c325004a00542ca802314b60d141388aa10d06153c1d8880f0f8a31b448387e10a52231a011c0150b2a0c1c12f8282802b2a6c009c7c10a920054115807b010e2a645508aa30d0a11840118013004e29c44938b3b178e25ac08b8151146631fc6d4855706161f3a011c023010e2a641158aa108c20054551868500f61f042a481171096097c5198c7f14e23e7c47f88a3167625a435687cf06123ce2043c549022e008c7928015045601ec0a8852b0bb6021c539841114f5021e0118015045601ec3e08e6d02a20404174852b0a921ef446180cd11f21552018c3e111b5005611580150062008c79280138f3e008c0098a6f0f8215243288a99133a2a8452d8a4308c2011c08b8a3318fe1a0c0434031802a008c2a4811702a214ac018859b01fe040454c8aa104ce296a080c59b0f3e392207fc79f1c9229c2018c5490046004c00a811702a2176c2958651006226545398a7b197a28fc52b8461008e021e2088e250e3e233c0c2810f11cd00c601180150f82152408b81510a56176c328879f010e2ac45268a65019a011c1a88555171a240c00c8853021a325407982c1032a160c2c08d35142e18dc7168031002d021e2a4811702a214ac3418087148a29741a881f105d2301c68b408788c21a0c2a4811702a214ac1748f38802b212c2a4811702a214ac2ed801506d229c454c8dc31541005601186dd0b1e1efa009c0230f3e19343cf8023002629bc00a87950b1e065407f8101010e18ec50787f2832b1e542c185810c6e283a07fc01300460c942c781bb002a1e5c3ca8549022e05443cf8a6f0f82009450581ef01fe02240428a0f1b923b842be83310d3e187c1d2806112c62eac0e487eb04d63eaa07fc58f032a148c07f41ef8b1e1e7c5378a0b0e6e08a43dc8bd10f2e045c19283231b9e083c1d08063052a3cdc2028f730ede148c16680ff941e005c6f380fe8377004c7928022802b004c0118f25002a163c011401583de004c011879f0e6e29bc3da81bb0a4a148c00b817d048e208c6268015053a31d4736898f15410a760118325004a152408b8151037614940f78523002e05f43cf87b5048e208c62680150dee2fc469f863b0eea1ee41a185db0a5600646bf82f10c220bc419d8bdf01e61504240857e802b004c0118549022e05442ed852b0f3e29bc39b807b18ea006400a897510ca2a8200ac023064a35fc0128c151cd2008c19280250eae091c1bb8549022e05442ed852b15421a0c00a42478026008c1928549022e05442ed879f14de1cdc012896912ee1bdc03083e3074a0a2414e80191afe2a8473483af182a1c7c3ab899d102906ee0f7801300461e7c53781958376021c31d867d032a140485641bb802e18dc0dd41ef8026008c3cf8549022e05442ed8a6f064a009404281ef0e9238b41f1896317561f9c30f858f17a23c943b781ba83df004c0118f25010a02242a480130046045c0a885db0f3e29bc19280250b1e07bc72882470c3e1fcc5ed8580848f008c1928013004a1e7c1238b351ae1091e2a4811702a2176c29580130f3e25d447785af166a16e400c41ef810a022401081010906160c2bf84d90c3e223a0ebc0170a4618dc7d3402788c227da009c0230f3e004c0eb80130456008c12380271566215c52b40279e2e05442ed852b0456008c009824705a225a441188a305be009c3418cc11499009e2ed852b004e29ec5398a3f14ae1a240f78ed285bf176c29588a3004e208c462844905d20bcc5398a3f14ae2dc40f7c1ef01150b4611580130046091c78b82d106f205442ed852b064a009437b806105120b7c186899514f629cc51f8a570e3e011c40f879c861b0f8c3708fbb061a0ba446288c311821e344bb891f11f22d0c454899b06fa31142638d00861b26c42248037099a3ce216fc0231e2e054437b8061051208ac2ed83e30dc2004c1238cbd1f761a0c34789b11562293453280370116133426482de85a305442ed852b0032) (ReplayFast.packedGroup 6 0x340454d8abd125a3c943998a74817703ac037801300b6035c06f80bb157d037e06b805b016a02ec55040d781d601bc0098211004a00bc88c80b51b6502ee075806f04220094009809b005e02ec5608a5f15363f7c6bb8f25125a146453a40bb81d601bc1088025005e016c03d809b1cda0de45f68343016a2a8c0438a5b153229c46bb822117ce24b449a8a43184624e441080470d523914378823503d20a94169867304f102d602d80b1863e0b0204dcc55093d016e749805b0136121c5c4409b9d26045c017898101d60844037802502763f7c64981be80b73a4c00ac0eb002a01ba021c58b0a6e1e7c5f4403d8b1614dc1c4857b0acd00be01e8981091e004c0178227091e004c0178a9b007a123c0098325004a00bc55f8a5f1a5226941c18a7502023b4455582e9068a153c52383b30762011c6108aeb183e21d407b8b75098e3f8201ec02f022e01ac37083790f3e03ac0378c030026269455e803d1712297c694805b157e010c3418a751da20ba41a28d15004a3f7c649854f07660ec41558c2317e230ac34688f1173e1f9429982c700aa22041e688cb10ba201423282590ae60ada02dc6d701d601bc009802f007a2e2439381070f3e2e6c04d80ed00b5026e075806f002600bc01e8b890e4e1a5436086c30f3e39440838c5f01760832021c0eb00de004c017803d1712045c17d83b919c2026c6e78d2f073608e459f816902a63af406b403d81d601bc0098a9b005f010c017879f0a6e251c05a803d0162050c08a40b18a6e162c4eb806300ca1e7c34d846d088210fc4f7917d0b0615f40aa80e320a231dc07e85130c9d00f605a879f0a6e251c021802f007a01a41c480b101be045618087031019037e3cf8537128e02d401e80690712162c021874913c61a6c23484a905f63e0c438840b165645f467f8ffd08f6005c07e8c1d0c3e076c0cc802507be1f9c1b68977009634dc095836b18762a82058c0b113c61a6c25487f0807b02d43cf8537128e162c0178265007a158c6d581a101771e5c180844122c100f63cf802f0a6e162c05a803d078e099403380bb1efa1e5c18091611636192422386190b06379c08a87b881771e7c01785370b1602d401e83bb078e0f041328067128e0e3c4f18c5f017605c201ec26507360e7c3cb830122c22c6c223803c816b14dc2c58043005e1be47fc839f1bea018c75981dc808700bc3cf8beb01be02d4132826b008601ac141879706020e342c5838b0e260e4c03489d708da10fc2be8c7713de39041ef80e309a205cc5b28e4108a201bc261896915421a0c87f439389ca138a1c5c70915fe12a44eb806882e7394c3cf839308d22bfc1c580690aca05cc3da8777084d0e4e2b189db09ca135c384438b8f3e11a457f806919621ddc3da42838f3e00bc5f589e309b200bc141839d17d6037c05a826502f201a41c480b50f3e00bc5f5826505060e740bc806909c2037c4f18a8901b215740574283816a1e7c0178beb01be278c132814301620e24034404384d60994021903d2032005c2858edd10760e646ca40b5805e2fac3cf80b501761e5c84f83008177278c0a783a2816b00bc5f5879f016a02ec0d0c9e301620e8a05dc0bb016a00bc5f580df0f2e0bec18087110882158c2cc8cff03be30d205dc0b5005e3acc0d08df517d6306438583c3205640b43cb869b0162334205ac0bb016a068627284d70e1902d601780bb1d6602d48168df5183102ee0178beb01be1e7c2b489bb0ae902d60348477005e01a405d8beb01be1e5c34d86951be602d40b8c1a10c3102d62ba8568805f0a0c05a83970f3e0e544f1817101be053c0588143033a00bc6fa870d071612d472684d70ad10e2e862850b16b10a0e3cf80b5072a05c44f1814f01be317c0a180b1072e0e2c1da809b0eb6380c6fa85750e1e1c344ef8568816b02d40b8c79f0a6e251a05ac0eb02e202d4265806e8343037c2ca8283099e3cc45dd4171834205c42078bec83430ed43cf89e30d3612bc1c9875b0e2105c61da80df0f3e0c040b8880d0742099437e870703420f721c4c58b1dc906863cf80dd230601a460e85050a1e06842ae8b5a83431e7c273855f16b502d63cf82fb13c606841dc809b04c602d454441a18a6e1e7c17d89e3128e2cd46cf8a89017a068426f802f09ee09941c489ea89ef34bc386900b078500be5a2802e89bf1c1c69783c309ae13542b444d9908e133e06f85991d9d132e0438a70898736b454f410f89be043a252cdeb00d1127e075806f0026089a243c013091d034e0698318890300645494461804a2bba22fc49b092e205a224c2e50a39107e39386950e161c247b8908088371a746754401951e1ae462d43c9801e21aa191c6971ea100c6018849c85a31fdc5a88b2e848f1d6439487d5048e1fdc81583c90f1e2d4470a420f85de0f82035c06b153907f61dc82fb06620cb41ad820e82a31e840fe87a10b5501ae0358ac902a22b3c191880308020b42202cd7b1e210b4656987a105a110060358ac902a22b3c4018ad30f422c9a1e7c3cf1c010ffe3b5876d0e7e31045e4860d036e109c33d82cb034a144c00b43719bee4182028c2e300a102de42f856d01ea0922047c26b04ca02dc00b84a51f2a023a035c151159e01ac53b834906e10ed61fa854686e305443d58ace80d70544567837100d61eaa1bec2e306b6))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa1b4c5ff00d50d96301806a86c716f40354141828201aa0a3c14700d505360a6806a86a3129c03543258c0201aa18fc64500d50c3631a806a85df18c403542d38c5e01aa168c5f900d50b362fb806a858317d403542bd8be601aa156c4b100d50aae320806a854b12cc0354295895601aa148c54500d50a2e29f806a850714e4035406d89ba01b2140c53b07150006000880484f3328426942758d5e202203cc52b00f109c638a8f2083eb1b6440e402980521aaa04ecbc5013900b601687a6805700ac0fa426786ba0c3211cc2fb0471097e1ad8b3283c71a640f14257a2ce02c2123c5c101d908f688e8460846f171403542298b9201aa0c0c1810875089e2e6806a800727cc00189748027004c85c42198026099a0f7c01303dd085600982368427004c2dd421180262bda0f6c0131061079e009884083bb004c41a41db80260852026c0130099074600981d083ab004c4f4418f8026063a0e9c013164502ce00980b2837f004c48641ab802615da0d0c0131a9906660098fb88323004c87d4177802643320b9c013226905c6009915082d3004c8ab4155802642aa0a1c0131df904ee0098a688267004c56c411f802626e208bc01315cd04560098372821f004c1ba410780262bb2080c013156903de009859c81db004c56140eb802629fa05dc01314a102c60098ae0815f004c36f40ab8b5a16cc0c480aa811f3a9c2b44043802602bc0478042815f1d6412387291caa1f5405883d1015e2f22058ce5501621ca412387590ed205e41ec82970522097c801869b1936406a058c729048e1d6463087d507ae3b34057c2d109ae3fca047c15107f61d14553406f802640dc55240598026010e0a88aa4807b004c552402f85de117a012c30102ed0066385808f0e11004e009803d088a00f45f3848701da010c009803d060e00bc00c879f134a2af452380eb00b21cdc0378dc1157e297c08b865f015e00947ef8c93191e08744118d3719e2257c809907f005e006478d84a305ca1fac1c2897b1236356a057c1510025010e0098f25007b00f408b879f0026397c68c8bed1d421aec2fe80b0807b1e8c0358487007a19440218a75015e187c311862108c202ec55f80130ec600bc00c879f01d601bc60183ab16da0c7c70187cf187e10d205dc0130ec6434c560802f00320bac076884f063e297c52380eb00de34a400283ab052a24b440d40af890e00f4328804314ea004c01780190f3e02ec55f80eb00de300c1d580af0ec601ec3e789691046334c7018a5e815f121c0218a7500de02bc01e40bb890e00f4021848f14ea01ac0768013005e00640028877119e24b40578763063e213c5118a4714be011c1a883b71a52319c05d8235046607b43c840af805e006432880130f3e009470180f68087004c3cf8e5f005e00f43288043004a01ac2c5801300321e7c05788471906195c2708ee108e60a2c075806f0a8620047a740438b16004c37d80af108e07542fe403d890e1e8c0808abd007a010c230403d807a2664009403d805e00641f5858b047a29e4009879f149602bc423834719061584079803d06760a2c45088a5000a2d0c0378e53169d04062c78101090e00bc00c848f14ea0eac192802500261e7c60589a7157e153c52f41018b1e004c3cf8bed1cbe3a8405880af0c0a14f42fe40ed81da121c55540ed8086004c0128445005e006453980ed155e004c5f68369091e03de4008c3081db004c01780190f3e123c7928e5f1c2629cc5f68a4507d600141b488a110b22972009c0eb00de004c26540df8ed201aa00aca991f0a2a82009c01517da0d8c00940d78b6a174c2d840238de2095c377401381d601bc00980231535021e3128c8e8047008c0218086804700bc00c879f064a123c0098a9b04e213cc2ca80231542296c3dc8a710d060d0c1b28d7f05e22cdc45288471686181457d847b1a4d021e017801910c2021c06b8bcc810f21840178019004a021c06bcbe7000d021e42385cf148600bc00c83eb05e22a7c54c8a5b044221640238d43114a229c3ab875510f6246c11982351ab60a02021c043010d02c62c585370aca3e0c24a8846810f162c0ea892301621b7452d4043810e010c30f858b183a40e4079847b044200bc00c82f10f3e07546378e6d0265021e66e80438086021c192879f112a1d64681841f0fee14dc2c5898705860af42ba821913ae37d2043c7630087123c1928043010e292c37d8a9e810f0c94081858b153e075416040438086162c0ea80b1010e290c5f38a708087162c110876900d600bc00c8103069602ec06b804700862a8c5ab8a7d015e001464188a116f1035e2c5802f00320bc454c8b57015e29cc64180051625010e06b88470b1608843b4806b005e0064021874d03aa0dbc1bb84ef111a26745508f1310ee079c61185f103d2084a021c3250f821da44238467044208bc017801905e2435449a8821115208d419e8b37059e03cc1f28c1d0086261c010822904ea1d8416640d7805e006417882a30e9e0f9c4c38391055902ee17881ab01ee0fa409b833d1a7e064205ac0471e25026e0e9891c80bf047c02f405b8fea0952017c05b016a2a8405a809b017600bc02d80eb00de01ec10880251cda043c55140b5816a026e05d802f00b603ac037807b00260844012809b1cda045c6d98abb134a2b0452f8abf1642) (q (ReplayFast.packedGroup 6 0x37741f88384857f25dc69b8d78850f00f42408713026202c40ad8009037a086c08b868b00261f740768133049e0a1c08385e5023603ac0b88d0f075625ac297852d095a3f9449e86270c4a09fe1f6827e850f1c4c1ca427f86aa01344708fdc849f0e540bb421b822e1a2c00987dd01da04cc29586231cf238ac0bb839907d612020dec03d037a12043ee871304360e640bb421b837a120409d81170d16004c00480ed02b604cc110820707ca0fcc1f88d471b4a33ec295852f0a5a18944968935070a0ddc0268c2b127222a446c884519b6092c0e2886301d607b47f780c301f1081e09d90e7022d06f609d811700260024076815b02661c4c0de803d072a055489941bd8d16047c29586230ba223143c68e2b07b224241f783ed050e09fc7a285ad0272126c24c82bf106e0132004c1310162045c01e8397001212040098155020e06f408d80eb038300147b341bd82aa44cc09d41ad87d6303a004c39702aa00f409880b102b604cc08b8013037a041c38d871d0e2600240e0813a80131a2c1bc8549023e1c4c08d86d901d60f541808009001a027c0a7820712ee25d40d688c4840f0a0c3f389650c3e0f941b6839d06d640b20d6c68b0e361c745f889391bca20cc19f88810a6a10e421b8432801b1a6447d400981d61c6c38e8549023e1c4c4968bf112a237940d688330012003443641c18d16041c6e88b431182152408f81ad001200340e041ad968625e43f386271b2e259449689390d160de40d6805b08721bd20d6c2830d160de408f892d16862fc449c89790fce25946cb861f0c4e016c37a8cdb0926238411b8055035a3794075405b855e016a0e0c68b0a6a0f2444588dd04363c3c6d2892d0c4e189449c824f070906f63458155020e04cc18e897712ea34dc4a8868d0a5214cc0de8d01027506f618e897517e202c408f871302361b640758de510660f340e0820707aa0c041eb810106ca0e0c05d86c10b1a03642378565037a02f21ebc5d50c46047c07d80bb0ae604021eac69708da1b021b2c5d50c46047c2b94207823603ac2ea8623023e019c031820703ea0404191838301f60d921c1c1010baa188c08f818d0b1a0d962b980ba864b14dc75242a98db2082463184010d9109861b2832482b700f40ed87131b720ba407581310162056c1ae8ca702760984076878b0f1204cc08b81070bca00742308177092235da130c1db02b63e2c17480ea82b70b9c09880b10e26076c17480eb07720e0c0ad85cf07aa06b41f48713026202c40ed82e901d60e0c0ad83d5035a0b9c886838b0e2604c405881db05d203ac1c1815b07aa06b42e783b900ce138435b83e7064d06b61b5836900d2082c3fe82611fe20c8c03f415b870604c405881db05d203ac653813b07720bd417980bb05ce04cc08b811f0e2634cc083871d02b6037c141846102ee0aa40d685eb10660f3421683d7073a01ac1b6850b07690f5e0a3814f0d32080c70d82610ff90aa669980df02ee11841a581330c4e18941108d77020224d45a18047104225e411a896505521e420d6c1170e360ba41788133023e004c6a884ad12f6192c48d81ad0a11056e0a8811703b60ba407587131a66041c09985d50e360bc408f846102ee188c1eb8013095a056c325438381da04cc17480eb03b61c4c1c18d33020e179409880b1194e04ec1dc82e7081e0f7c205833107d3026c1f3c12f07af04cc0a8846102ee004c1eb43df81da04cc17480eb0e2634cc08385e5022e1c6c38e813105ea0bcc17880bb0162047c06f846102ee004c11083df07ce187c313862512ca0db41f883e8881f0a2c17480eb07723ba4205c0ed0266041c2f280eb0f16047c05f8b3f0aa62f94451846102ee0fee311821c870704c405881db05d203ac653813b07721c4c1c18b81020d0e0e2e780ed02620ba407582f505e60bc405d80b10266045c08f87c10e3a1c6c1c180df08c205dc009822107be189c31283e712ca0f941f88d6907d3013459f842d05fa053a1f3c78b12ee25d44518d3717e2154c2a88c1b0f9a10bc3db43df8e363544256897b0c96246c2f343dd892608da1ebc78b0c46344c3f341318e261a840d5813107321202192c32500d1026e69780e901350276042809b01390e666dc803c82631a8402c81ab0e2604c409984610c460e621d4c31f0556005a1ccc03d072b1f543e98325179104c638981170d4206ac02c839907ae118400983950d0a18544ba84ed115e25dc69b83eb1c5625f438c8717023e03ac1ee84ff058e0ea45f0837f0262094461d87e302010f76342825303d6088c41b43d98a5617444628e2b12120fb41f785d70b590f5e01e82eb170203aa1ccc6a1073206aa1d1c6e507463a741f5837e851f1fb471589750a6222bc1c0828f06fd0f1e0ed8e74833f08dc0cf806a876f17c418143a38ea21d4c37185b1026e04d440a43a191de22bc32a81350c8d0e66076839797ee00f21cacb8100790e460a88a70871f1a2c3a68ba0871b23bc5da895105ea117c055429d8bb614ac14e41758f5e2a340f6412786ce10ac0ba8126839b1e240e642818d360a021a2c345150d0006176800081571e2c055401988360062122c06304890e2e2cf86188713167c30d41538b3e054a1c1c59f0c250dd62cf84b486e7167c25c406b8b9601aa1b6c5c700d5053e0a7806a828b0514035436b8bf6) (ReplayFast.packedGroup 6 0x3b408f821b04aa0e943e283b30fd2350c41989771a7e3b2419d82070176030c07a81c30799081e06f8461030a081a151c0eb03da0d1c36c82e3017637841da8a8c84ab0ba465081070e3a086c04c80bb037208c62c882d30cf1086e06f846106f2047c44c8893127a2eac58887ed0672187c74581ab8a521e1c297852d046e124c37a8f7b03960d7a0c8c03d012a00e4004871303560b347f441058546095204ac039012a041c7ac8008819739dc00b4095822e00d401c80ed0e3a025408280cb023e20cc42a8190835b0fc41b74191822e0de429585db08c204ec08f8221071a0b62065c09508c200f40098009020a04ec01a80ed0bb6045c38e87c10a5600e408f871302ae1a2c0c880690a4a032c6bb8d47020224b417482f3177203ac04583b9017639dc7208fa6819704ec06580ec8323055c076852b00ce0b841c4818d019706a40dc80bb0696032c05d80ed1c3204020c6c8671746382440880170ede25fc33d4179819e3d920aec6d905c606cc6218ba2820b01ec36c809500720024389803d05c6310c704902d1cee04140db8818812b08ac01cc03501da002408b811f0e2612040ed803d031a06ac083803901be14ac34588c311c6224c472809502ba0b8c08d8c0d01d606846db8a8d0175057607680df0a56351c09d40958e9a1d3c371821b208500e608b818d020e1c6c38e81db090200d4076811f08c20fac0ae85db012a25dc01c87c5075e2c244f98c1510661d4c315836e82bb0574240846107d6045c0c681070e361c740d5803d03b600d407680090ca2004c3458e3f12a238ac46188c10f1a1f143e1892d11f222d45f0837f03121bac12982510f0613e436a82210276046c08080eb02f2114c014855282f3155c21e802882df41042928fa682bb002401a80ed05a61e1c294848108c20fac0c68107035600f40ed8117023e1c4c0ae81790f1e004c0c8823706da124c097816f035a055c41984ff04a60e1c49f86f4835b12046b581ac82df149426a8fa70d8202ec36c816f027506b61f58117046207d42bf813b0b223f8c42c80ba83230fac16082d100d207d4170813b1fc62cdc42c834321c602ea0bcc2d30a5205e4113836d05820b44034823105c2161c2be8c7d0b2219b47708d2d1e0105e6169852903b605e403281b705a219e411b859104623d320bcc48107d6045c0c88d6b01d6160408d8591002604ec05d816f869606b20aec0ed05a614a424083eb020e045c1d28179025e05ac6b58381116234fc69b816f03221604075859102ba02ec42c813a82df0b4c3c782b10a4a423c0b7828e82f30b4c24083eb020e045c113836d058205e4820823101d60014450892d04f21e3c158c1f5051f35dc09d42798b0e09e42be4287868e02ea13cc59101e602ec1a3833a8463111c6084191890204bc6b590c90b0222c42c888971b6e02ea0c6c03d00121c4c3ea83d10c7d02562958ec9118a1a4c37486e70db63bc201cc8b112ee0e041bf8137026a1b9412882c70fda18a41b74035807a0a1c00487130072025401a806500ce14943028d250cea139c77d82830a160dca01ac0950e260a1c01c8009006a063419186c70d921a6460482b0831b0a6c56e88bc806b063405d80f104ce061436380eb027607b417481e503720c9401a8ffd017e367418b83e511262c4459b418d822e040c29b856713ae02fc0d78f4301d62f740c682e9068e118436381f503ca04ec5bb8316812b1624004403980121624143846f00121c4c04a803908c208c460685030322005c35f87610ef908c617082db1ffa01a431e81b70cf1064660685030342005c13c84270ff619ac89f403988de11b408b87dd002600e4082813b044235dc49a8b43115225e411886b3051e0b1403482a1057e15840c880eb03da0ba459b835587ca109c21181b9021d0afe15f81b3037202ec1a580b90902097440880170ede25fc33a42c5836e182415fc4270cf20f94663428f85c21de47fe8e1b036e19fa118c46f08da1b0c3ca869904620b847fe8ab900d108c63be8e0905960b1421382a121ed04160c286d905c627040248e090592090a01cc7dd08de1afc35c803905c627040fa8e090596371201cc6b90d7e07943ee846f08da045c09d82211aee24d441080390efa38241658427084606dc0dc8cfd021d00e616782e1046201a41a1803903d9025608b8009050e04143458094820b11bc0828107208203ac8168481000a25d408b80df05060af423085650c2a187c33a8b5f0a46077c6ae8228812b1c4c04a84610c72156c6cc8c530ebe145204ac46f020a041c82080eb205a12040028975125a22840ed83a5023e1c4c147861f012a03cc2bf847b18a62bec28889c1027502560758f6110be085c1a181ed068e1b64171809501750a3e1f5871b0e3a0a3c4f987c307450a1e004871319f206aa004c00900b21182127c6d905c61764360421b826a04dc31941c58b5a375432d41bd888624ba0adcb8d01750026004803c82631b643c28e090efa0b2c162839f0736051c3cb8ca503e90026389828707321c4c09880b102b600240de821b022e03b43ee824f050e329c07580130266041c345811f057e25d44b28d971bba0fc41aa836f070a23844198fbb0766033c4b4896b112e3b24462893d063214340e28cda857f1c6c38e811f17e225447dd883305ca13fc15f89651b2e))) (q (ReplayFast.packedGroup 6 0x34e1a480d301c729e41a483911b222a0a06ac7e70c861962069c34907222a0c0d0821102ea06e410380d2815b02b40f6834907222a0c10881a103c6034a056c21103da06840f180ad04ae1c4c08381f7046204cc06a80df0086084c11484bd1b590356118813303ee08440f681a103c6041c05680eb04ae1c4c11e80d50376091a06ac21103da06840f1823102ee08f40b58133020e03ac1a180ad05c61c4c10c872b1bea06d407182ef049a0ae43f583a5075625d4240905306d20352126c61f0c4614dc1b482371e1615aa10cc21103da06840f1823102ee08f409981f7020e02b4075811f04ae1c4c081821313ee247c4938b3b10462eac48d896b10163db43f28de50fd20fc41f9846a8377179480089691046228c2a885590f0e0c44356416b846204cc10881ed0342078c08380eb05c61c4c1a1821900861cac6fa823d02ee06d40dd83bd02d60bbc1d2805709020ae42a1861f0561086611881f7042207b40d081e3020e0d0c05682e304ae084c10c8423074a08a47b14219815a07541098231026607dc10881ed0342078c08380eb04ae1c4c10c824d0b1a03b2126c5e5200a25a441188a30d5a0c442ac4219843205da118c1a1068608440f680ad04ae03ac17481f7053e08c4123859105c6438c02b81b90e2619e4169852b0d063caa118c1b90b2e024c12d806883ef0d0c0f681a1015a08441718451037e07dc0dc90e30b2e0a7c04980571be201a20fbc0ad03da068410881bf08a2078c11880431f12163406f853703ed08c611e8231034202b40df805708a20c92118c343042207b40d080ad01d60b8c11481e3020e095c389842303760f946fa821303aa25940bd897483c70b8c0f1422985c605440f1817683ef0e4c1c5856283431ebc14380ea831307ac403417b98462fc418740d5828e098c0bd829101aa0a9403540ad815a0d241c88a830e72034e7cd8a80815b08a4350871303da08441a180eb05d20d1c05d81a1047a0b8c36c87390e7a21fc39d8727020e06d41778213015a05540c283a500ae05ac06987cf0312187c3d982470bb60b641b641898e72041c0d0823d042207b411480eb068e21fc39380bb036a084c4ad83b5090200144ba861481a71ce408380eb045208440f68347017621fc0da83430d420ba40d0823d0e761c9c17182ef042602b44ad83b5090200144ba8155030a015c1d2811f12d2258c45681730d7a094c12880d30fda1d4437688c507f208c2069c0eb04220d1c05d81ed030a015c30f9112815b055c05d811f0e2608bc19383b5090200141d58c4f218e34ac4ba82b912d20624126825304a21fa460a889706de0e14376883d10de23140fb850d015a034a193c1b517e5068639c8211045206840f6834305c61cec3dd429f85ba0a7c87542e78876197212dc06304b50b663e8829084531c4c0f6821106860b8c36c873910fe1cec39382d904520b9c0758133068e058c05d42e783da084417183430f5e0d240b18a78845308f410981ed04220b8c32881550f4a19440aa834301d6041c1a380bb036a0b9c17782ab0026259434589c912ea11d42e78005092608a40a3848085df0f941f58421205a1202173c01316410b661a18391069208643dd42d580d2051c1b642c9812a0a44162c2ad05de08da12dc0e30d4508d61dd83bd1a49086e14a8236840f2f241e983bf1882254c292810b20be32dc1b8419b81fa06c4655819b063e069a0f1c73f18822f240dd41e1876a0e720d5c07f19de078c12d8d2483530f8447541918a5214ac11b4123829e0db207acf5909010286033806307110266076897712ea228c4628e4b0aa60b9c07580bf1d9a048a04ac2c105a201a201cc2db05921e0201ac2db0af100260048713006a00e404a80df08c200f40c8801301320ee407a811103520282088c2c105a2363c06140a1817603d406f8ca70276088408b810121aa24cc49a8851104206341678c43014103d6653813b07720bec06f8461022e0a3c08089350442208407a811100ca019c0d480bb008e0d2c11981e506622cfc27e832683530ee40dc835d04aa0ed4212418d808e0d2c11a411181ea045c06f8461051e24cc42880a105c20b6c03482bf036e095400b40a18202329c09d83b905f602840c680bb035206dc023834b00d2044410590b481eb0ee417d80df05820b4403482e10416028489c82d5167e3e9427e88111a5a0a443b3897f044d026601e8009007202540c880df08c2004c08b871301d60ba4151809905820b44816806905c2030c36c813b04420d5457e40c39bc21e141da82d6813303ac04a80df08c200f40048039032232840838013022e1c741bc803501da047c38980c307ca086c10380bb013222645a1893d01ea06dc147868b1d5e14a4169836d046e06ac5058c1b08f6161c3c7913b03c10a3e36c828e81eb0afc12a80f5002e40b416d8c4308521b6408742bf829a0c34158c28b06d9081e0dc82550562005c18682070cf6149481642b183720b6c0ca886684ab148c177867a8437025406f846101860fcc1f883e501d600f40048039032232840838117023e1c4c1d283b310660dbc27480f5037239dc00b8207829a0c341ce879906d903d607a801702ba06cc0e1c10f084903d606f82db084604c408740c38e26002401c803d032202546508107054603ac17480df08c2004c08b871d006a) (q (ReplayFast.packedGroup 6 0x178c2464199807a08540cc87a4842b00f472b8213803e1eaa0f6c14d061a0db20decc23177223c42e18b70837705141b6411584da0092047c28b046d02060f680810432084a040c1ed043240bc0dd8215204e249462b85270f4214dc04787d316ca13ac14d8297015e1e043b08987002e1fe40c880810b1a1c0408a9068811f0a9c6a7808f037a3faa10cc1b103db06ec0cc81ed143d084e39c87a10a6e3d245cc8c5716ca183c14d82970a4e0c8c3c084830ec2261c202420f85da083a0decc9f0379081e17585f10db6221476b830283f30a54035806580ca053471641ed8c0e1f5c6a78cf8837700f4817801f0f5106c629b87a10b1218e40c841a185be01a2047c537011d06564f18a89066106466b78ce31b3105ee3d2803c82cf1c1401e41638372165c049414f9e1e013209cc0ed0a561b84004811f11822314715893d12120fbc37880230bba09ba09bc3c7090104160768411020102663a586e100121a2c08f81050176040409b85cf059a181c3058b4d01da14ac20880b11eb2120404c82f91276076c4624137826e204c0ed413799420404058874b0dc20024345813717ee03b40df8da913ee247c1698b5d1c66064209bc0b10dc200243458f2b08a206fc29b86b4826b247c5ba8d76820b1a2c0828bc9030a04ec5fb80ed0e9604d43ed873901623b6c11d80ea826b2fdc07681b9059a3c14295835d1a9203aa082c1b90c160652081c2ad046d038e29180210602385c5b1826d02ce0ef42858f7f0cf5036e03d8461026602c408b902520010366160809520820b8439680a3085501fe17f903500fd034e3cb869d0d36391a062c32b0f2e1e64363913b033d02b600c8b0a80cb051c0b58e17029d007e108815103da084417180d301d60ba405681a1068608f40718045020e01940dc8c79151a16441d283e5003e095c01d87810a4a148c8168481000a2284039816b05a60a2c241867904f2025416881f880e7040434180eb090200144968a9111420f94174811f020602f406288b1116622d441188c511ca25bc678852b01da0364039875704310366298810301b2036c0be862b002e0b0c38684931e1616c42e7832481b709241bb8f61108a03e206cc137026a169c1c287cf0e420b92062c0eb090200144968a911142047c0b986bd026e092c10c870d0eae0dd41bb842d108a092407c8f60817b14cc09c8c26807716445468c7905c638b43ad8c2f0c760fdc06d857f1f4e423c56e87010ede090200fc591151a06e417186d9138200ec84481631c5a30bc72080db0afe049c00f848280cb034c1a1821103da068405680e3008a041c370823d02020b8c075811f026605dc08280650db2095c3418087031e014c0628157017a37741c282e51eda1c840f98c3c817b02b40b5828b01a60844022810701d606844bb897511460014240841b060203ec0a780bd017e036412381bf17f905ae152869b0e11055e1f88757044a2122062cde512c62eac06283f10a3503166f28963175637744b6891b05d21a0c4b488c51a6e225c41185eb0766055c043838506ee0d4c0bd861f02d6241418c8b71018a14d20b5c8830dc2047c0f5898d0a1a03b42c6816b09020fac413416b851605aa0bdc683023e27cc3f58481066a106c0918c390d3611f475a809f197e0f82029c683010e041c174811f0baa188c2a1817b00a60ecc6f181d312d2258c3ab88c5175614cc2988ddd009a0e1412481eb105e220c12c417b8c461a0c0c7808702f625a44bb88691bba0adc40a417b8d06063c411817b0e4207cc354417b85d21a0c4628543066e0c0c0bd88890be21d5c12c81eb044620e20c7c7e5160233c20bdc62316421f9c0bd897680cb0b8c032877e82f734dc341871f118a35e41db403b8db200ea082c04502ee04cc08387491c5a1d6c0e081b101fa12041da8421074a04140d3814d0baa188c0e9410582ee04cc083861f063e17540e94065808a041c17180eb1ee2321c03280670a4205ec24081c10e9204120bdc2e3076a04144878e2c820b1c3470a81d90d2a1fbc12040e3847a084c0698211001203ac17481a100261a2c0718481020a1f040e080050756055440089750372164430a861f0cf2173c3e785a912d6258c0bac93d115a1bbc378818f09ea09443c1410581a602b40d081ed0422041c08281b90376081c54641058422034c083848103da0b8c05681a1068605d42158423036204120bac0d3026608440838213047a004c004811f015a0e941ca83eb0d16188c30a8975115e24e41d08be1026e008a082c413021610343ed8e0520bd038e069821103da0b8c1a180e31bfe041a071c23d03da084417180ad03421f04071815503722a342c883b507ea141c40840e3847a034c00982110012084c07580ad03da05d405886d901c60a8c09940e382ea02c41bc868b05d2047c590817b12ee25d44628bf11272375c6f280ff0f924004378833f066e038c7378889020a0ea20bdcb210fd2354419a861f01c61f245f8892d21a9038e2e785e501c603b20bac68b02f624b44ba8174845309948b083b506c616da10ccd790d9e1b3411287e283ef0ab41228a27059100ee1ea800d01b200ea0ddd0eb0fb60b745a64175a1aa0cd43f4416b9c2e048c3c7869b1059048e3848477052a01a2071c28307aa003409140d383da0d240d0821106860b8c06990e301c5) (ReplayFast.packedGroup 6 0x441c441878022079a0bbc01103a505a600887ba82b300441ab4155802205da0a1c01102d1041e008815481df004407740d78022050a064c011020d02ce0088a528157004430e40a380221d1a03ec01114d5014e008853702ee118409980eb020e047c34180530012045c00983db038201f44b4896b12c6208c69b893d175627ec3548b61060a03d40c487e680fb2c841ed86830fca23f46f285cf066e0b94444807d0c3e18943138237070a124c23a8b6105661bfc49d407d9aa236944ba8f7b0f61014e00884610d0605dc09980eb020e152437080b30182188c03e90531b5a2c8448b897512d21d543ab87eb1046028c35486a703d6014c00881071b5a258c45f811f097e11646d180d70a66061c026407d802204cc23086e102ee041c38f80ab12d2258c4b68d371756246c07a80539bba014c0088107090a01f2055c011020e1c7c39081330baa0de4370846102ee047c6f287cd0492014c19f885b0606188c34180ab122e24b44ba803301ea1fac22490cb070902ae4648683184602ac34688f108ca32fc2f840ab91de30ac61180ab06160c242188fc0818314dc1238065076a0aac11e40b380221a0c0758107023e12041758005075624b44ba803301ea347c1bb8077070a20fc44480c101921f2c0598e1f12d2258c4c688c5115a3ffc0ac866e81930eac1758721049237942f589631ce2227445681590cd10306008810701d612041d5811f019209243e580b31c3e25a406081f3104609d2124c72106f503261d582eb0bd603247384247848a019481685b7073a09941808069054a0da4035401585d21a0c18183370be222240f58014848b0dac39581f8848301941ce80e9076a0ea411ec2ad044d08ee1d4822684631e04408852504d640b460c42298e421f2c14286a8843316246fa8609036e0ef40de8678842706140b1902c83e3162415e82d316be06620f1c0af019f38b43bd877d0a46033a089c1130cf1073e1528710804b009400b41cb9ebe005a0decf2d1c81062e58486f104fa1e7206dc1b70135033e16d801681470ec40f98f768053007c014402d83d60132014c21301da02c408080cf0022028c109813301da040408385e501d602c408f817706420ba47c2852f0a5a00a400881070266179417481771ce20ec41d581b508c202c4341811f207e055c06d802d058e1b840f589af044622040e7889881b700440bb8107026617940588009022e075406d82711b6214bc2a5414d802205dc3d440f9873616dc3c98b691a89028e10980b101da03ac08081bf05d2033c00f80a2819f004408380df008614ac2ed80090821028e0088683020e047c3288461014614bc29680cf01f207ac1f0814d03e600b42f68302829b0ecc2f78bbc81f33afc5b840cf8022194408f810708c2028c29582d30a5a14bc34180cd0a9a02ec2c8802919861a9c0a18b3b1f4e06e44b585230cf21f3c04a83a507560b8410c84808053033406787210e3e0b940148843109a088c4508fef0672062c07c40a38d0606f47c2814d11863cac79e88cf125a17b448f8721018e2a445b881eb014500b629784ff005a0b1c2ac8bc308c506d61d985ef019e39c20bcc3b103e6387a0a6c3b30bde05e207ac75719d9028e02a82c711da0f3428f845508fa1222032c1471bea019204dc3bd043101160088aa68063053415f8f7d0129004602280111942011472b801117ee004402289c30061026605184268063084c05881d5045203b4075852b006204ec02280f503e2025c48f8b71020102361da801703661092022c08d008a00444a48098808b026c0088045036a026e118801101322524008809901360f3c114803119e629945318a6d14ce297c52c88030c461a142958e64813700441e7809a81330234118821300220114109846101d60ba40998099090208a431181398272045a04cc1cb0e7202620e5c2130022011410981b5816207540048133045203b42b781008273004c3458138813336e4008403f807e2422046cbf7002100c600882e30462023401887390db23c7404c8739190e13747a4409980221b64397873904762702046c08d002100c60088bf7046200c41098460806302640188d910cc500c60da80310132002408b813301da02c400881e3020206fc4fb8927178e2ce41ca4031846200c48a48460806306d411e82131cda047c05880eb020203b40df8009022e02ec00989f71a0a033474a891f124e14bc296847f16ea2d745e38cfb0de21bbc76a81cb098200c211ec1b5042639b405880eb020203b4004844b017506d600882130089026604c80110372078c1b385911e0a3d2c8304099846202648a481b48463054400841b5836a118204cc2310426026211dc01105c60ffc7048f1d059614945e482d720c102660088099022d08c64e18010845300441ca8741188209846424219876a109a0dac01101d6037c6508617036202c4004811701da0ba47058100825b0d740da80e10259084634a8229055a0912081c28b0752040a0e4c52b0ba20e9a081c10306da053400b4199851608dc1b68a1722bd0046008803c82cf41243784011802208443d5408187fa210c1c280f903910056111825910b9004601e80150e72004422681670f5500560cc80430136066481985cf01be02045428a9b0a560bc400a409ba0660f1417d8bd9188244340b6809a842b)))) (q (q (ReplayFast.packedGroup 6 0x118401e80ed026603242f2813b001a045c0048013200227244b4896b12c6228c69b893d17563bbc1828d971aa20abc313814f05d23b22006c13301921794240811f0d4200344bb897512f6228c5f88e99123640043e683a507620092006c4810e4e1a5409980c90bca365c1748ddd036a003429586230fce0adc3a48709092607142d6803f087500361458065001a0ef48168123052a1d7411d400d851600b400682db0751002e0018155029a118401e80ed026603242f280eb000200a400581170012004c345900113922c844b4896b12c624f45d586f10dde365c6a882af0926187c31383850516089c11b82e911b2051c0ac8ec900d212ec24e400b85c604cc06485e5023e1b6434a872705d2015402c897712ea228c742800a80b3188c2f287e701aa1d2414e891680ab1c9c34a828b005a0e94816889d03f2079427086c8805b0a2c032800d04c60aac1d4822d076a1d746244029826603242f280eb00021b64240817105d60eac00289a312d225ac738897503ca24f40638d1f1b2e13c408b80130d160c744b28ec904fd009637080370992133432c85510c3e14a4295800c803301940a5870b0e12048c0b5826b055a0ef4012400d80ca089c15282ad06020782001c14d007a05340aa800101d6000c0038461090204cc075811f0192006408b800900261a2c014897712ea34dc5f8893921aa375c00684a10de100a609980c901d6047c2a4802c803304ec000810101d6047c06486a10dc2030431185d505d200644bb897512f615cc69f8d3717e223bc829891b166e3794434812507e60fc401b878709922a4417340198e4e1a543f380190fd5000e01e846102aa000c1bc8133023e03242a4802905d2045c00480130d162c84016897712ea34fc4628bf11272379407f8dd7001a1bc43778055110210e47bd886b01520cf2016cb210d160ba46cb8ddd12ca079c1f88353001a25a44b58897118a24f473786f100b609ec1d88312801b379407f802c800704cc24080c90006004c0e040038a6e1b6434a8727178200341ea846f000607d430f862306d206ea029c36900d1006684883e50e9211dc00c820d0646386c18083bd0739013629b858d01e2275c885403582aa1e92016cdd7058d00a634a8727049d00063d5803d02a2000411e401588ee1292000c7ab08c203ac05880c90002045c00a813b026a3ac200ac7ab08c200040098117001202c4341802d00a603ac064811f00520054240821301760ba401a85cf1ffa09dc080804d127625a434883050dde1f3c24b83b3058e22047bd8afd07e606b2026c8971bb2028201cc29307760a6433380f8806b00a4029858918f60ed402980290b12084c3d580eb05d214dc17181170162032402c8e410c7600e433f8035036e013403984e3014501ce14982bb01020e7a026c04d005100e629284b6806b162410980591c8219fc01a803900e600ca040c153060101ce17183a5083a41a40f28d6711d1016663d86790cea06dc0d98525002e40b4034825d01f101361c9902c80670e7c0ef8d0a802b1eac06480eb000a24b451b897511420bac0588683023e04041c7847d07d601346bc8615017a18ac04040018f561184000805301d600a4019858900b2120410c80af019e06cc31d83f7002a19e202cc13b01621a0c06483ab068900ce171805300521624019821900ae0ed41188e2d0ee600542d1405781121d6c40840338f5600a4029810105c6118401680eb0162032408f84810756013405d816306ce43ac54680330076042c02b8072809b001445080b9044a1a0c4968a9105d615b405b83850a6211544618f2b1126376412440338f56120406480eb000a228442f80f3075600a4029858905c602c40dc816306ce2d7c5468127007618dc6fa8072805b00a40f88052802b3ff417083bb013100063d58461000200a43d580eb00a602c4064800902f207542a480eb023e194406481170e6625d4496800903e2004c4b28cfb006628dc07a8d510c56145c1bb888305d20fac6bc8f7b0be2059a000c7ab08c2000401480530f5603ac0f880b1009a03240bc868305d2055c00a87c91b6225a44b185330a62208c69f8d3717561aa44cd80330059005624086e10192047c2e785df0bc2016400a80ba809b1b84064811f009901660b18b5f205a06f2026c68305d600141d58c4f125a25d470f896912c600cc07a81f303d6208c46288ad00b2341c10340018052014c3d580c9016207c438f87210e261b84075811f0a921a0c123825305d2055c061896912c6225c69f8d37118a2eac01985330a62266c1b7804d058e07ac18d800081870de437080b10192047c6f187cd074a06f400a80bb04262d7c3d980af05c2030a00ac2c702ae0ba43418251002a2284496824c84a703ac064811f090205c417589a312d2258c0f588c5115a081e2988206848f02c434180c90e3e1c84370811f0f8e178412482c7048e120417481570a9e04ec10980bb04a200542d088a112ea31442b6838484a31e3446088f111522d0c126c9750ada00cc1b742478d0600144968975006603d41f58991070901661758db10be20fe44428fb280a71eac02c8053047b1eac01e41e78d620dbc1f887e88007000c06440538f5602c402980288143208c67886a90d4e0c0c0f584550be2083c46240118022028201dc0110075074e008838a8313) (q (ReplayFast.packedGroup 6 0x840d98093014902f6000859103722a3463c80bd034a103482085251ea63d2a05fcf9b0cc102f6000816f18f102e600080d9058902de000858500c60152034c0010516012c026858d1f8641bc803819b0b9e0dac7858c9f00d20f8c71689668157000417f82a50f2e0b8c70881cf0e120b0c395816881532a6455088d71535029e2f0907c814705ac0a08fcf028902868038000813700041ad809b06da08dc59f8141052a097a04dc001052207ec5b9409980021c9c34a816b0e120bfc3cd829122761ada04bc00103720d7458c408980021c9c820806904160b8433b919303fe332489d8471087e39047d291390f2638442c38c7d1c5902161b682a502890206000802104060bf417f910d167e0db2039c73100b203dc055819880cf0a947fb40598002019c1458695052a45f47fb83a900421adc64b823680ab000482080690156082c00080c50665014600085370b1233bc69280670796082c43f82e106460a8417f81d9227206ac0d78e410ac231ec0e5400b800e002a026c00106ba1634203403380020a0c1b58295033e029c197402f800e01840b0805c805307a444f81a9133d009600082d303720d742c880d90cf1007e000820503f63ff40d0401780020b8c133835b0b1214dc134837d18ba14943028393065206cc63d878119aa41a2008c00106b6034c0088793186e020c14a8a12802300041ad80d305c61e6c4f382ff045a0a94509848b20d100361b583a90005002e2ea83fa800f0c1c000400585160b4c04a82d500070a2c10d4001803e000c01e8003008a0004002822b00060e4406f800700162a6c5428b8d1485002e0d88000800f0004002822b000618e43d08591080622dc26281911b2639442bf80210905001600181430f59000e0a880018f5600f400187ab08c203ac0648005001619440008101002e03b42ed800d0176033402e88f911fe240c5ba88bf10f6234442980250d2a1c9c4db80071c8205f40d9815d07ee014433d813b0022011c08680f3034e04bc09f80ef1e8a410c03486290926136c02a8a2708f6113c0a440258192017447c8b5d0a56047c08b800900261a2c59688c30dde0ec41d982ed005d001e45f852b023e032434a8727000e009471686d909d2038c384813b092612bc7939043013e05fc1748686801b03b429582e9001a07bc47881170d021c9c4db81d707ee0132006c92d11420ba4006813b166e35dc1f28117009a1a5439389b703ad005e0008003001600143d5846101d6047c06485370b1200fc11a8059022e002400980170b9e18247fe802910fe0b84019892d051d00ce13b868b17e230ac49c87cf060a1bbc1d9824b092e126c1508303041e079435f8ea3062d005e2c48537046a00fc6858c7b0ac6005c1da846f05b6047406d8409006501662c485370e4e38b402c841b0d46349414080dc80b7035c3d240598d2a38b423b405588ae011c10f82b50da501461fb81b30a4a40b40e1404d8c7606cc2c880fd1f4e19e40d3852502da062201fc63b0366162404986791c1e2e8a012ce2d002e0ed416d80db10fe08c2002c7ab007a1eac24080eb004a002c00180010366032400288a105d6118431d803f009a16447d380fd00a219e429282e3024e062201fc63b036611840428589012619e43048ffd1cfe0b8409d887f0db207d434a8e08804b1eac240803d0002000c00580eb0192001445083ab05d6118401280ed0bb6014436c803e80a339fc09d404d81da056c06440258006000400580eb020203240028975125a0eac1758461004a173c01486d90276013408b800900261a2c80b838f146e16a43e7847d0fda25a41f788c50a66053a026c60910fe3ff434a8e2d1e02148c8ba8016804b162429b80c907560bac68585631df631ec05f846f06ea0c5401288991126225c08b8009002624f44b4868b012e1bbc2d287ce807f001c08b8009002604e434585a8805316247fe82e10c1221fc00387850efa378470480290ce23354165804908523674121810e80533ff4026820107aa1e146f080fb0cca314c2bf4025802e1a54393917c80330b441de825501950036028902d0309002e3d5803d001a1eac23080eb0052000c00080190026002c09d80190012045c07682d3051600b405d8f19019a1a2c5dc8c2b12720c14377824b092608dc2e782d1012a154c43f87fd0f16009201dc68b1e322fc449c87c90dde173c1ee40198d2a1c9c03281f7076a00640a58e2d052207b416082110129002e02886d9001640b4168887f022100b616981b91f4e164433c85250a46025481683b51e8d00a601487ab08c100a600680030f5600f406480eb090200144ba892d11420eac17580ed0ca2000401481170012004c34583eb0fda00b405d80cd062a22640ba8892805b0b4c0dc85910cf2025459b80b9051e0b8409d821706ce1cd2014c0ed05160b4c00080eb090204040648005125a22841d582eb023e1a8437086950e4e0fac01480bb019a0c54449889b112e22b45e3896902e61af4097824b06da1c2c2e780950e923d942ac87cf04ee1e1c296845d0e4625046bc85be805300043938b3702761b647df8367007500960f28d16801b000c15e82830b12342c169800d046e285c089857e801b0af42c482d30331002e1718051205a04c443f81b704aa026a003c727019d000e0aa80010006002c003814d01d6) (ReplayFast.packedGroup 6 0x404057818d059e1df2003c06d002d00160378071003a000c0588461026605542ea8623000a001c1bc80a500f6003407681c911f2258c80087e50e4200ba006c01d0266188c058868301c602ec006813b06960884008874900de01c400e800f01221e3c006813b01c602ec03d80a50a6e002c080812510f2011c68e40119a721f9a007c06f0c461c4c6fa872d20a6031c4ba90910235003603d806d021e034c0658e2d07ee03040c98bf8800f00740aa800302661184311800701da14ac0e84007803a1204230800302660554003813b03b6004405d80db009e028427081d2800f01bc038801d090202c40aa8003026617542308623045e076c0e883eb13e614cc298897712ea34fc5f890530fca3c6c78a8249058e22ac1e682231c5e0d040598109110d001600e806f08c2045c0098d5e80070074037807101621a0c2308007001a03b40018005022e0024009802b027635dc4968b43184624e4276897911d227ec37786f103d2116c125800f021a23841f28e8d0fd900ae00e80050026002408b807b030a007403780b10d0606fc02489fb123e2dd45ae8cfb0dde085c24980e5004f025401a4003803a003400384610902000c09d801d016203b40158117001235dc4968c23004e0402015c01d0162009405d8101037e27fa001c01d00de01c423080030026002408b806d03b60034076800701621a0c05e82d3020206fc0248e95023a3cac4fd847f08fa14bc48f8b7516ba33ec6bc86ef042e0f8407288db012a12744988b9480070034003806d01b202f414582d3006a02e41b6800301360a9450590a101ba039c7da400d83e2001e00e806f08c204cc0aa800d000e03b42f2802b12ea2fc402283e2805701ec022801d00de029408b800900260f8c4b2896b07ca24f41cd824b0609001e00e800d02aa04cc230802b0276014c08b8d771a6e25dc00e807100de02c44b487e512761a0c08b800900260f8c0c385eb000d00ae006828300f60294036810f0082020c054836b048a048c03f809d00be04ac032400d803a055409984610902076c006801d00de01c407685e507d602c43418101037e0c84043818f1f0a11e40ab87210a5e0ebc1728303070a20fc6ee897712f6228c48d85591ab6024a006c01d03b612040aa813308c2003409d8221002202ec00e806f018a016c240858d00d2012c094896901e634fc7b04011803a01bc03880b102ae08841f5834b10b2350c4508d3f0eaa308c5f8897712be1f9478d8d1f102900360aa801d00de01c4117854908c212041f580b10d06003408b8009002625944e4802b12e90036036828300221e4c07c80cd054a02ac716875d063e003411380dd1d8606745fc4011803a01b414184810162020c1b582950e5601ac0088033025e0e9448f88ad17c101c600e811e80df00740644019836e0062032c36b06a208da00fc06f0db2049c090887f018e0382002c005011e019200ec01f003a01f43d5405781ae01ec036805680cb0294032807100090346052810f01061814091403187ee00c2065c4770122046c0638df4812311dc056841b076a046c0638014803f007c00e8e210f55014e29b80a5048a019406880e901ea040c132805280430864010404380f603fc1fb8114804300fc0f1401f803e032c07d802100861e8404840fb80420074052807b00da03ec59f80a8819700743d287ff22b9015e06582e3011a06dc6fa805681af0fd4135810c803f00841158021014a1e9406b815500da0104067801e80572fc43e5816518461aa41148d0700560cfc73781c711e104ae5fc82ab0769007e2c4801e800304b40004007800e062a093c2a90001036606c8000824b065400040ad815a0002069c0d3000101fe03f800080bf017c000412385be000208ec1970001046e0fe80008233001c10e41139b3e0002088c2670001043e08c8000821b218c000410b82360002020c041000103fe11c800081f72f9400040f985fe000207bccef000103d669780008107020c000402b800e00aa078ce89000103be139800081d7001c3ce40e7904a0002072c23f0001038e7c5800081c33fc400040df9f96000206ed0410001036e837800081ab001c32540d187860002067ce23000103364f380008197316400040c781ce0002062c0e50001030e070800081832c2c00040bf86560002059c00706b102a61968000814b0bec0004093800e0342047c3c1000101ee1dc800080df0824000406d86b6000202dc35d0001007600e822b0041013e8398000806b0b4c047401d80b60004010801d06ba0ee401a81b91cee10941fb81d6808b000414583b905f60902010c7ab00da0084037404382861e92010c7ab00da1c140008043051a1eac1a18209034601b401080df0db2318c0228b6715f21c4c3168451074a013c2ed87cf1d9625a2027c06d1535010e3d5806d0e0a01b4022802101be010c551807b009e02a4542404f800201b4022807b01262a8c072804f0b2e41442b2856706c2173c22883a50f9e25a441189f71541024e036814302f501b60a8802180b61eac010806d00fb0d3c059406d80421eac1a1834d00fa02f401a4021800200d43d58343004238846b6859103721ffc025812b01fa075c16d842b08520e9482083e500da3d2a010c0350f560d0c05e80be802f000405e82e30a6e1624677801f002e41a40858c47138e))) (q (q (ReplayFast.packedGroup 5 0x120409981550c46002c4518d3f00ba154422886c703ca076c11089f31ec2221c5df80790301001e00e803d003a12040018051009a076c0998155000e02ea002c01d007a00740018461021604ec0068107020200140528045005a045c0048013017600c43458d7704420d2c0238019125a24d443f893910421bc437782330496124c0f287fd004d001600e8003021604ec230800d020e012c002848103b608841f5800f022e004c6bb8afd126a0d2c45480bb1ec203cc04b400f85a60a2c393802500b2037404482d10102021401a400d80de00740028003021604ec1458461001e01ec02281170012004c345800d02660b4c01d400d803a01bc05280ed0bca40044e4896b07ca24f4006839a801f0074001810b02761184240800f022e004c899400f803a01bc0388481000a03b4001810b02761a8423086e10d2a1c9c0ed822107d600445848d4312ea0d0c1a58bf1115e02ec17b8653004a04cc8008037097601540078063018603e406f80668023007400187270d2a0014085813b051611843a487550eae0264385870902d61e4c12582ad052a0044169802501120b44051836c80230074038806f01ba12041f581db01da0a2c09985e5001e02ec42c88a1114e34fc5f888af1236046478d83871ab6187c1a9807310b6020404f813c801f016c05b4005803a000c14581f1009a04cc0aa80050175001e00e8003021604ec1a5822108c20fac7178d43114a34fc3aa875710f625dc68f80770202224405a4005803a01bc001810b027611840028045022e0024009868b000e272403a83e512d6043449e800d84961bc2003c06f00e21a2c1bc85eb0bd2001c4ba8bf112721f2c378827d01d5001e0378d510c3e00ea002c06f003a000c085813b06960884230848103b60fac7178d431142229469f87550eae2fc4457887b12ee194c68f8791031a0402001c01d007a01bc00e8003004203b429585db016200140038011001a002400b400d803a01bc03881bf020203b429585db016204ec3288683005202ec00b800d1b6a3be438f82f5001e23fa014c07b037a035c02d8fa70a460232010c01d0162000c00280070022118400e806f022202c409d807b014a1a0c0108589007e14dc08b8009002603dc6bb892d184624e447489fb0de20794228824b017e158c7fe86050ffa00e41da84170a46381a008c06f003a015c004801101da176c2958017803a0412008c58901a1003e4688028800f000c003806f003a03b429585db0162076c006c01d01da3e140804007803a001408880bb090202c434184610b1214dc0ed80f707d6001c09d822110b2229443d8b431aee340408b87491bea) (ReplayFast.packedGroup 4 0x258c48a82152002018432d815f01a9001e00e803d00de0074001800508c2001c0048013164201440994007803a0004001801f0276038c05d86950e4e0404023800508c2014409981550c4608841a580070e9238b43f3804312ee0c8c43c8d1c800f029438480ad1ee20ed485d80cf0029000600e803d003a01bc0388005000e03b4295848108c2000408b800900261a2c0ed81dd026e23144b1862b1276029c011400180de0074001810b0276001400380ed0bb614ac24084610e4e002c00681db0202012c1f58221000202ec023834b10b220a445088751a3a006a000c01d00de03b42ed852b03721644000800f0c3e19e47d385250311003600e806f00e21b8407685db0d42118409981550c462c843f38177051204044bd83af006e246c74f400b803a01c40378003021604ec002800701da176c295848108c2002c0ed810100960fac110800d0fbe003c05d834b10b21f644508d3f0d1e07345dc83ad0115003e037807107d6016c0dc809701e603f47b081d7114234fc16d88f108560e940e6400d803a01c4037822107d614ac00680bb069621643ec88a10d1e2ee45f888af0ca6022a006c06f00b606e404b80f301fa3d840eb88a105b62fc46a9842a801701c4037801d08c21d5c3aa80030e4e1a54085813b000a001c07685db0a56)) (q (ReplayFast.packedGroup 2 0x2fc449c87cf0de21bbc13e849709361edc02e400180060014000800700161c9c34a807b0216060c0778e51022606f40068e2d07ee06cc3b980c1084e19ec09f877110fa0622006c0d7015a20441da8419082a148c00a80f10cf5002e00e806f00e201ec07685db0a5602941bc84610266055431181c911f2) (ReplayFast.packedGroup 1 0x1d007a054400e803d003a01bc23080050002002400981170d16000c085813b000e03b42ed852b1a8e35dc179892d1772)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2448729 : (runProg 6 (evenMask 217) (s2448729,get4 s2448729 0) p2448729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h52 h58 h59 h61 h91 h100 h107 h120 h122 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2448729 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3267,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3977,Z878,Z878⟩,Z1576,Z2363⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1069 6),Z4061,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u107 Z1783 107),Z2488⟩,⟨⟨(R Z521 u91 91),Z3713,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1260 121),(R u71 Z1988 71),Z2738⟩,⟨⟨(R u7 Z691 7),Z3897,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1451 u61 61),(R u107 Z2219 107),(R (R u120 Z2909 120) u128 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3339,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u51 (R u27 Z907 27) 51),Z3997,(R u51 (R u27 Z907 27) 51),(R u51 (R u27 Z907 27) 51)⟩,Z1634,Z2384⟩,⟨⟨(R u1 Z373 1),Z3574,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1105,(R Z4095 u32 32),Z1105,Z1105⟩,(R Z1876 u5 5),Z2541⟩,⟨⟨Z569,Z3776,Z569,Z569⟩,Z1301,(R u120 Z2040 120),Z2771⟩,⟨⟨(R u71 Z729 71),(R Z3915 u100 100),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1479 u125 125),Z2277,(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3417,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z4018,Z999,Z999⟩,(R u65 Z1673 65),(R u107 Z2419 107)⟩,⟨⟨Z424,Z3621,Z424,Z424⟩,⟨(R u71 Z1148 71),Z4118,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1914 6),(R Z2588 u122 122)⟩,⟨⟨Z610,Z3810,Z610,Z610⟩,(R (R u27 Z1348 27) u59 59),(R u121 (R u107 Z2104 107) 121),(R u120 Z2794 120)⟩,⟨⟨Z792,Z3937,Z792,Z792⟩,Z1512,Z2315,Z3158⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3470,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1035,Z4039,Z1035,Z1035⟩,Z1707,(R Z2461 u44 44)⟩,⟨⟨Z459,Z3670,Z459,Z459⟩,⟨(R u120 Z1204 120),Z4150,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R u70 Z1949 70),Z2700⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1415,Z2161,(R u120 Z2841 120)⟩,⟨⟨(R u65 Z837 65),(R Z3955 u100 100),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1532,Z2339,Z3220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3318,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z886,Z3981,Z886,Z886⟩,Z1584,Z2368⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1077 6),Z4079,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2497 57)⟩,⟨⟨Z533,Z3737,Z533,Z533⟩,Z1274,(R u71 Z1997 71),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1456,(R u107 Z2250 107),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3375,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R (R Z948 u91 91) u115 115),Z4001,(R (R Z948 u91 91) u115 115),(R (R Z948 u91 91) u115 115)⟩,(R Z1638 u128 128),Z2396⟩,⟨⟨(R u1 Z383 1),Z3579,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1118 7),(R Z4101 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1884,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z577,Z3783,Z577,Z577⟩,Z1312,Z2064,(R u120 Z2781 120)⟩,⟨⟨Z739,Z3921,Z739,Z739⟩,Z1487,Z2287,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3432,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1003,Z4023,Z1003,Z1003⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨Z433,Z3635,Z433,Z433⟩,⟨(R u71 Z1155 71),Z4132,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1921 6),(R Z2593 u122 122)⟩,⟨⟨Z618,Z3817,Z618,Z618⟩,(R u27 Z1379 27),Z2117,Z2806⟩,⟨⟨(R u1 Z802 1),Z3941,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,(R Z2326 u125 125),(R (R Z3179 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3481,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z4045,Z1043,Z1043⟩,Z1724,Z2466⟩,⟨⟨Z468,Z3690,Z468,Z468⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4160,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1958,Z2707⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1419,(R Z2168 u122 122),(R u120 Z2886 120)⟩,⟨⟨Z849,Z3961,Z849,Z849⟩,(R u27 Z1546 27),Z2343,(R (R Z3233 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z3987,Z895,Z895⟩,Z1615,Z2374⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3550,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1091 70),Z4085,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1825 u44 44) u52 52),(R u57 Z2505 57)⟩,⟨⟨(R Z553 u44 44),Z3756,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1283,(R u71 Z2003 71),(R Z2752 u125 125)⟩,⟨⟨Z709,Z3905,Z709,Z709⟩,Z1462,(R u107 Z2256 107),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3382,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z973 u52 52),Z4009,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),Z2410⟩,⟨⟨(R u65 Z399 65),Z3593,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1126 7),(R Z4106 u100 100),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1892,Z2568⟩,⟨⟨Z583,Z3789,Z583,Z583⟩,(R Z1320 u122 122),(R u57 Z2081 57),Z2785⟩,⟨⟨Z771,Z3925,Z771,Z771⟩,Z1499,(R Z2300 u61 61),Z3087⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3437,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1019,Z4029,Z1019,Z1019⟩,Z1693,Z2435⟩,⟨⟨Z442,Z3656,Z442,Z442⟩,⟨Z1164,Z4138,Z1164,Z1164⟩,Z1926,(R (R (R u51 Z2618 51) u52 52) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1389,(R (R Z2138 u44 44) u58 58),Z2820⟩,⟨⟨(R u65 Z821 65),Z3945,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1522,Z2330,Z3204⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3491,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1053 u69 69),(R Z4050 u32 32),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1741 u100 100),Z2476⟩,⟨⟨Z473,Z3699,Z473,Z473⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4167,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u7 Z1968 7),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1423 u91 91),(R u107 Z2202 107),(R u120 Z2892 120)⟩,⟨⟨Z860,Z3965,Z860,Z860⟩,(R u27 Z1552 27),Z2351,Z3256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z900 27),(R Z3991 u100 100),(R u27 Z900 27),(R u27 Z900 27)⟩,Z1621,Z2379⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1099 70),(R (R Z4090 u32 32) u100 100),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1866,(R u121 Z2523 121)⟩,⟨⟨Z563,Z3760,Z563,Z563⟩,(R Z1294 u58 58),Z2016,Z2760⟩,⟨⟨(R u71 Z721 71),Z3911,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1471,Z2265,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3388,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z988,Z4013,Z988,Z988⟩,(R u1 Z1658 1),(R u107 Z2414 107)⟩,⟨⟨(R u65 Z408 65),Z3602,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1139 71),(R Z4112 u100 100),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1904 u69 69),Z2577⟩,⟨⟨Z599,Z3803,Z599,Z599⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2096 121),(R u120 Z2790 120)⟩,⟨⟨Z784,Z3933,Z784,Z784⟩,Z1508,Z2304,(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3445,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1028 u5 5),Z4034,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1699,(R Z2456 u44 44)⟩,⟨⟨Z451,Z3663,Z451,Z451⟩,⟨(R u120 Z1196 120),Z4144,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1941 70),(R u120 Z2686 120)⟩,⟨⟨(R u6 Z638 6),Z3841,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1401 u32 32),(R (R Z2143 u44 44) u58 58),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z830 65),Z3951,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1528,Z2334,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3510,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1060 6),Z4055,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1745 u100 100),(R Z2484 u128 128)⟩,⟨⟨(R Z496 u43 43),Z3707,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1235 57),(R u7 Z1976 7),Z2730⟩,⟨⟨(R u70 Z679 70),Z3884,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1428,(R u107 Z2215 107),(R u120 Z2904 120)⟩,⟨⟨Z872,Z3973,Z872,Z872⟩,Z1564,Z2359,(R (R Z3260 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3270,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,Z3978,Z880,Z880⟩,(R Z1581 u91 91),Z2365⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1071 6),Z4062,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R (R Z1795 u100 100) u115 115),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z527,Z3715,Z527,Z527⟩,(R u121 Z1261 121),(R u71 Z1991 71),Z2739⟩,⟨⟨(R u7 Z694 7),Z3898,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1452 u61 61),(R u107 Z2220 107),(R (R u120 Z2910 120) u128 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3341,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u51 (R u27 Z913 27) 51),Z3998,(R u51 (R u27 Z913 27) 51),(R u51 (R u27 Z913 27) 51)⟩,(R Z1635 u128 128),Z2385⟩,⟨⟨(R u1 Z376 1),Z3575,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1110,(R Z4097 u32 32),Z1110,Z1110⟩,Z1880,Z2547⟩,⟨⟨Z574,Z3778,Z574,Z574⟩,Z1306,(R u120 Z2045 120),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z730 71),(R Z3916 u100 100),(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1480 u125 125),Z2280,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3424,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,(R Z4019 u32 32),Z1000,Z1000⟩,(R u65 Z1675 65),(R u107 Z2420 107)⟩,⟨⟨Z425,Z3623,Z425,Z425⟩,⟨(R u71 Z1150 71),Z4120,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1915 6),(R Z2589 u122 122)⟩,⟨⟨Z612,Z3811,Z612,Z612⟩,Z1375,(R u121 (R u107 Z2106 107) 121),Z2796⟩,⟨⟨(R u1 Z795 1),Z3938,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2317,Z3172⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z4040,Z1037,Z1037⟩,Z1710,Z2462⟩,⟨⟨Z460,Z3675,Z460,Z460⟩,⟨(R u120 Z1207 120),Z4151,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u70 Z1950 70),Z2703⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1416,(R Z2164 u122 122),Z2846⟩,⟨⟨Z840,(R Z3956 u100 100),Z840,Z840⟩,Z1533,Z2340,Z3221⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3319,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z889,Z3982,Z889,Z889⟩,(R Z1585 u91 91),Z2369⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3534,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1079,Z4081,Z1079,Z1079⟩,(R Z1822 u52 52),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R Z550 u44 44),Z3739,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1275,(R u71 Z1999 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z703 7),Z3902,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R u107 Z2252 107),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3376,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z949 u91 91) u115 115),Z4002,(R (R Z949 u91 91) u115 115),(R (R Z949 u91 91) u115 115)⟩,(R Z1639 u128 128),Z2398⟩,⟨⟨(R u1 Z385 1),Z3582,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1120 7),(R Z4102 u100 100),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1886,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z578,Z3784,Z578,Z578⟩,(R Z1317 u122 122),(R u57 Z2070 57),(R u120 Z2782 120)⟩,⟨⟨Z746,Z3922,Z746,Z746⟩,Z1488,Z2289,(R (R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3433,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1004,Z4024,Z1004,Z1004⟩,(R u65 Z1684 65),(R u107 Z2425 107)⟩,⟨⟨Z434,Z3641,Z434,Z434⟩,⟨(R u71 Z1156 71),Z4133,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1923 6),(R u51 Z2607 51)⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,(R u27 Z1383 27),Z2122,(R u51 Z2817 51)⟩,⟨⟨(R u1 Z804 1),Z3942,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,(R Z2327 u125 125),(R (R Z3180 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3483,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z4046,Z1045,Z1045⟩,Z1725,Z2470⟩,⟨⟨Z469,Z3691,Z469,Z469⟩,⟨(R u57 Z1223 57),Z4161,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),Z2710⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1420,(R Z2169 u122 122),(R u120 Z2888 120)⟩,⟨⟨Z854,Z3962,Z854,Z854⟩,(R u27 Z1547 27),Z2345,(R (R Z3234 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z896,Z3988,Z896,Z896⟩,Z1616,Z2376⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1093 70),Z4087,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1852,(R u57 Z2506 57)⟩,⟨⟨Z554,Z3757,Z554,Z554⟩,(R Z1291 u58 58),(R u71 Z2004 71),Z2753⟩,⟨⟨(R u71 Z714 71),Z3906,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1465,(R u107 Z2259 107),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3384,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z975 u52 52),Z4010,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1649 1),Z2411⟩,⟨⟨(R u65 Z402 65),Z3595,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1127 7),(R Z4108 u100 100),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1895,Z2570⟩,⟨⟨Z586,Z3791,Z586,Z586⟩,(R Z1321 u122 122),(R u57 Z2083 57),Z2786⟩,⟨⟨Z775,Z3926,Z775,Z775⟩,Z1500,(R Z2301 u61 61),Z3098⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3439,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1022,Z4030,Z1022,Z1022⟩,Z1695,Z2437⟩,⟨⟨Z443,Z3658,Z443,Z443⟩,⟨(R (R Z1187 u32 32) u56 56),Z4139,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R u70 Z1935 70),(R (R (R u51 Z2619 51) u52 52) u59 59)⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1390,(R (R Z2140 u44 44) u58 58),Z2821⟩,⟨⟨(R u65 Z824 65),Z3946,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1523,Z2331,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3495,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1054 u69 69),(R Z4051 u100 100),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1742 u100 100),Z2479⟩,⟨⟨Z474,Z3701,Z474,Z474⟩,(R u57 (R u27 Z1231 27) 57),(R u7 Z1971 7),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1424 u91 91),(R u107 Z2203 107),(R u120 Z2895 120)⟩,⟨⟨Z863,Z3966,Z863,Z863⟩,(R u27 Z1553 27),Z2356,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3333,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u51 Z902 51),(R Z3992 u100 100),(R u51 Z902 51),(R u51 Z902 51)⟩,Z1624,Z2380⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1100 70),(R Z4091 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨Z564,Z3762,Z564,Z564⟩,(R Z1295 u58 58),Z2022,Z2761⟩,⟨⟨(R u71 Z723 71),Z3912,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1476 u125 125),Z2268,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z990,Z4014,Z990,Z990⟩,(R u1 Z1659 1),(R u107 Z2415 107)⟩,⟨⟨(R u65 Z411 65),Z3603,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1142 71),Z4114,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1905,Z2579⟩,⟨⟨(R Z601 u5 5),Z3805,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2098 121),(R u120 Z2791 120)⟩,⟨⟨Z786,Z3934,Z786,Z786⟩,Z1509,Z2306,(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3446,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1031,(R Z4035 u32 32),Z1031,Z1031⟩,Z1701,(R Z2458 u44 44)⟩,⟨⟨Z453,Z3665,Z453,Z453⟩,⟨(R u120 Z1198 120),Z4145,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u70 Z1944 70),Z2688⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1412,Z2154,(R u120 Z2835 120)⟩,⟨⟨(R u65 Z832 65),Z3952,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1529,Z2335,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3512,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1063 6),Z4056,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1746,(R Z2485 u128 128)⟩,⟨⟨(R u107 Z504 107),Z3708,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1249 121),(R u7 Z1977 7),Z2732⟩,⟨⟨Z682,Z3885,Z682,Z682⟩,Z1434,(R u107 Z2216 107),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z873,Z3974,Z873,Z873⟩,Z1569,Z2360,(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3276,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z882,Z3979,Z882,Z882⟩,(R Z1582 u91 91),Z2366⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1074 6),(R Z4077 u32 32),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,(R u57 Z2493 57)⟩,⟨⟨Z528,Z3733,Z528,Z528⟩,(R Z1263 u91 91),(R u71 Z1993 71),Z2742⟩,⟨⟨(R u7 Z697 7),Z3899,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1453 u61 61),(R u107 Z2221 107),(R (R u120 Z2911 120) u128 128)⟩⟩,⟨⟨⟨Z35,Z3372,Z35,Z35⟩,⟨(R u51 (R u27 Z916 27) 51),Z3999,(R u51 (R u27 Z916 27) 51),(R u51 (R u27 Z916 27) 51)⟩,(R Z1636 u128 128),Z2390⟩,⟨⟨(R u1 Z377 1),Z3577,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1113 7),(R Z4099 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1881,Z2548⟩,⟨⟨Z575,Z3780,Z575,Z575⟩,Z1307,(R u120 Z2051 120),(R Z2777 u56 56)⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1481,Z2281,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3425,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1001,(R Z4020 u100 100),Z1001,Z1001⟩,(R u65 Z1676 65),(R u107 Z2421 107)⟩,⟨⟨Z427,Z3627,Z427,Z427⟩,⟨(R u71 Z1152 71),Z4121,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1918 6),(R Z2591 u122 122)⟩,⟨⟨Z613,Z3813,Z613,Z613⟩,(R u27 Z1377 27),(R u121 Z2107 121),Z2797⟩,⟨⟨(R u1 Z798 1),Z3939,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,(R Z2323 u125 125),Z3173⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3477,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z4041,Z1039,Z1039⟩,Z1715,Z2463⟩,⟨⟨Z463,Z3680,Z463,Z463⟩,⟨Z1210,Z4152,Z1210,Z1210⟩,(R u70 Z1951 70),Z2704⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1417,(R Z2166 u122 122),Z2847⟩,⟨⟨Z845,Z3957,Z845,Z845⟩,Z1534,Z2341,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3320,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,Z3983,Z892,Z892⟩,(R Z1586 u91 91),Z2371⟩,⟨⟨Z315,Z3545,Z315,Z315⟩,⟨(R u70 Z1086 70),Z4082,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1823 u44 44) u52 52),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R Z551 u44 44),Z3746,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1277,(R u71 Z2000 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z704 7),Z3903,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1459,(R u107 Z2253 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3378,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z950 u91 91) u115 115),Z4005,(R (R Z950 u91 91) u115 115),(R (R Z950 u91 91) u115 115)⟩,Z1640,(R Z2404 u43 43)⟩,⟨⟨(R u1 Z386 1),Z3589,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1122 7),(R Z4104 u100 100),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1889,(R Z2566 u58 58)⟩,⟨⟨Z579,Z3786,Z579,Z579⟩,(R Z1318 u122 122),(R u57 Z2072 57),(R u120 Z2783 120)⟩,⟨⟨Z752,Z3923,Z752,Z752⟩,Z1490,(R Z2297 u61 61),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u188 188)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3434,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1013,Z4025,Z1013,Z1013⟩,(R u65 Z1685 65),(R u107 Z2427 107)⟩,⟨⟨Z437,Z3652,Z437,Z437⟩,⟨Z1158,Z4135,Z1158,Z1158⟩,(R u6 Z1924 6),(R (R (R u51 Z2615 51) u52 52) u59 59)⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,(R u27 Z1384 27),Z2124,(R u51 Z2818 51)⟩,⟨⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1519,(R Z2328 u125 125),(R (R Z3181 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3486,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z4047,Z1048,Z1048⟩,Z1727,Z2472⟩,⟨⟨Z471,Z3696,Z471,Z471⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2713⟩,⟨⟨(R u70 Z668 70),Z3878,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1421,(R u107 Z2197 107),(R u120 Z2889 120)⟩,⟨⟨Z856,Z3963,Z856,Z856⟩,Z1549,Z2346,(R (R Z3237 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z3989 u32 32),Z897,Z897⟩,Z1618,Z2377⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1095 70),Z4088,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1855,(R u121 Z2519 121)⟩,⟨⟨Z556,Z3758,Z556,Z556⟩,(R Z1292 u58 58),Z2005,Z2758⟩,⟨⟨(R u71 Z717 71),Z3907,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,Z2261,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3385,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z976 u52 52),Z4011,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1650 1),Z2412⟩,⟨⟨(R u65 Z403 65),Z3596,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1129 7),(R Z4110 u100 100),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1900 u69 69),Z2571⟩,⟨⟨Z590,Z3792,Z590,Z590⟩,(R u27 Z1327 27),(R Z2086 u43 43),Z2787⟩,⟨⟨Z777,Z3929,Z777,Z777⟩,(R Z1502 u32 32),(R Z2302 u61 61),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4031,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1696,Z2439⟩,⟨⟨Z448,Z3660,Z448,Z448⟩,⟨Z1191,Z4140,Z1191,Z1191⟩,(R u70 Z1938 70),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R Z631 u69 69),Z3839,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1391,(R (R Z2141 u44 44) u58 58),(R u51 Z2823 51)⟩,⟨⟨(R u65 Z826 65),Z3947,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1525,Z2332,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3508,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1055 u69 69),Z4052,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1743 u100 100),(R Z2482 u128 128)⟩,⟨⟨(R u27 Z477 27),Z3703,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1232 27) 57),(R u7 Z1973 7),(R Z2726 u61 61)⟩,⟨⟨(R u70 Z676 70),Z3882,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1425 u91 91),(R u107 Z2204 107),(R u120 Z2897 120)⟩,⟨⟨Z866,Z3969,Z866,Z866⟩,Z1562,Z2357,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3335,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z903 27),Z3993,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1625,Z2381⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4093 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1874 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z565,Z3763,Z565,Z565⟩,Z1296,(R Z2034 u56 56),Z2762⟩,⟨⟨(R u71 Z726 71),(R Z3913 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1477 u125 125),(R Z2275 u100 100),(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3412,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z995,Z4015,Z995,Z995⟩,Z1661,Z2416⟩,⟨⟨Z417,Z3613,Z417,Z417⟩,⟨(R u71 Z1144 71),Z4115,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨(R Z602 u5 5),Z3806,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u27 Z1346 27) u59 59),(R u121 Z2100 121),(R u120 Z2792 120)⟩,⟨⟨Z787,Z3935,Z787,Z787⟩,Z1510,Z2311,(R Z3103 u128 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3463,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1032,(R Z4036 u100 100),Z1032,Z1032⟩,Z1704,Z2459⟩,⟨⟨Z454,Z3666,Z454,Z454⟩,⟨Z1200,Z4146,Z1200,Z1200⟩,(R u70 Z1946 70),(R u120 Z2691 120)⟩,⟨⟨(R u6 Z642 6),Z3861,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1413,Z2156,(R u120 Z2836 120)⟩,⟨⟨(R u65 Z834 65),(R Z3953 u32 32),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1530,Z2336,Z3211⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3514,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1065 6),Z4058,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u51 Z1749 51),(R Z2486 u128 128)⟩,⟨⟨(R u107 Z507 107),Z3710,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1251 121),(R u7 Z1978 7),Z2733⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,Z1439,(R u107 Z2217 107),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z875,Z3975,Z875,Z875⟩,Z1570,Z2361,(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3317,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z884,Z3980,Z884,Z884⟩,(R Z1583 u91 91),Z2367⟩,⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1076 6),(R Z4078 u100 100),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1803,(R u57 Z2496 57)⟩,⟨⟨Z529,Z3735,Z529,Z529⟩,Z1269,(R u71 Z1994 71),Z2745⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1454 u61 61),(R u107 Z2222 107),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3373,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z925,Z4000,Z925,Z925⟩,(R Z1637 u128 128),Z2392⟩,⟨⟨(R u1 Z379 1),Z3578,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1116 7),(R Z4100 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1883,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z576,Z3782,Z576,Z576⟩,Z1309,(R Z2059 u100 100),(R u120 Z2780 120)⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1486,Z2283,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u188 188)⟩⟩,⟨⟨⟨Z161,Z3427,Z161,Z161⟩,⟨Z1002,Z4021,Z1002,Z1002⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z431,Z3633,Z431,Z431⟩,⟨(R u71 Z1153 71),Z4122,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1920 6),(R Z2592 u122 122)⟩,⟨⟨Z616,Z3816,Z616,Z616⟩,(R u27 Z1378 27),(R u121 Z2109 121),Z2804⟩,⟨⟨(R u1 Z800 1),Z3940,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,(R Z2325 u125 125),Z3178⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3479,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z4043,Z1041,Z1041⟩,Z1716,Z2465⟩,⟨⟨Z466,Z3689,Z466,Z466⟩,⟨Z1216,Z4159,Z1216,Z1216⟩,Z1952,Z2706⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1418,(R Z2167 u122 122),(R Z2858 u115 115)⟩,⟨⟨Z847,Z3958,Z847,Z847⟩,(R u27 Z1545 27),Z2342,(R (R Z3232 u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3321,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z3984,Z894,Z894⟩,Z1614,Z2372⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3546,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1089 70),Z4083,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R (R Z1824 u44 44) u52 52),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z552 u44 44),Z3754,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1280,(R u71 Z2002 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z706 7),Z3904,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,(R u107 Z2255 107),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3380,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z951,Z4006,Z951,Z951⟩,(R u1 Z1644 1),(R u107 Z2409 107)⟩,⟨⟨(R u65 Z396 65),Z3591,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1124 7),(R Z4105 u100 100),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1890,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z580,Z3787,Z580,Z580⟩,(R Z1319 u122 122),(R u57 Z2074 57),Z2784⟩,⟨⟨(R Z760 u32 32),Z3924,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1491,(R Z2299 u61 61),Z3086⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3436,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1017,Z4027,Z1017,Z1017⟩,Z1687,Z2432⟩,⟨⟨Z440,Z3653,Z440,Z440⟩,⟨Z1163,Z4137,Z1163,Z1163⟩,(R u6 Z1925 6),(R (R (R u51 Z2616 51) u52 52) u59 59)⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,(R u27 Z1385 27),Z2126,(R u51 Z2819 51)⟩,⟨⟨Z814,Z3944,Z814,Z814⟩,Z1520,Z2329,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3488,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z4049,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1736,Z2474⟩,⟨⟨Z472,Z3697,Z472,Z472⟩,⟨(R u57 Z1226 57),Z4166,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),(R Z2721 u61 61)⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1422 u91 91),(R u107 Z2201 107),(R u120 Z2891 120)⟩,⟨⟨Z858,Z3964,Z858,Z858⟩,Z1550,Z2348,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,(R Z3990 u32 32),Z898,Z898⟩,Z1619,Z2378⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1097 70),Z4089,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1860,(R u121 Z2522 121)⟩,⟨⟨Z559,Z3759,Z559,Z559⟩,(R Z1293 u58 58),Z2011,Z2759⟩,⟨⟨(R u71 Z720 71),Z3908,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,Z2262,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3386,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z977 u52 52),Z4012,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1655 1),(R u107 Z2413 107)⟩,⟨⟨(R u65 Z405 65),Z3598,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1130 7),(R Z4111 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1901 u69 69),Z2573⟩,⟨⟨Z596,Z3801,Z596,Z596⟩,(R u27 Z1339 27),(R u121 (R u107 Z2093 107) 121),Z2788⟩,⟨⟨Z781,Z3930,Z781,Z781⟩,(R Z1505 u32 32),Z2303,(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4032,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1698,Z2450⟩,⟨⟨Z450,Z3661,Z450,Z450⟩,⟨(R u120 Z1193 120),Z4142,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1940 70),(R u120 Z2684 120)⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,Z1395,(R Z2142 u58 58),(R u51 Z2824 51)⟩,⟨⟨(R u65 Z828 65),Z3948,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1526,Z2333,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3509,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1057,Z4054,Z1057,Z1057⟩,Z1744,Z2483⟩,⟨⟨(R u27 Z480 27),Z3706,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 Z1234 57),(R u7 Z1974 7),Z2727⟩,⟨⟨(R u70 Z677 70),Z3883,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1426 u91 91),(R u107 Z2214 107),(R u120 Z2898 120)⟩,⟨⟨Z868,Z3970,Z868,Z868⟩,Z1563,Z2358,(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u51 Z905 51),Z3994,(R u51 Z905 51),(R u51 Z905 51)⟩,Z1630,Z2382⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u70 Z1103 70),(R Z4094 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1875 u5 5),(R Z2537 u115 115)⟩,⟨⟨Z566,Z3775,Z566,Z566⟩,Z1300,(R Z2035 u56 56),Z2770⟩,⟨⟨(R u71 Z727 71),(R Z3914 u32 32),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1478 u125 125),Z2276,(R u121 (R u107 Z3028 107) 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3415,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z998,Z4016,Z998,Z998⟩,(R u65 Z1670 65),Z2418⟩,⟨⟨Z421,Z3620,Z421,Z421⟩,⟨(R u71 Z1146 71),Z4116,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1912 6),Z2583⟩,⟨⟨Z609,Z3809,Z609,Z609⟩,(R (R u27 Z1347 27) u59 59),(R u121 (R u107 Z2102 107) 121),(R u120 Z2793 120)⟩,⟨⟨Z789,Z3936,Z789,Z789⟩,Z1511,Z2313,(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1034,Z4037,Z1034,Z1034⟩,Z1705,(R Z2460 u44 44)⟩,⟨⟨Z457,Z3668,Z457,Z457⟩,⟨(R u120 Z1202 120),Z4148,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1947 70),(R (R Z2697 u100 100) u115 115)⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,Z2158,(R u120 Z2840 120)⟩,⟨⟨(R u65 Z835 65),(R Z3954 u32 32),(R u65 Z835 65),(R u65 Z835 65)⟩,Z1531,Z2337,Z3219⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1067 6),Z4060,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u51 Z1752 51),(R Z2487 u128 128)⟩,⟨⟨(R u107 Z513 107),Z3712,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1252 121),Z1979,Z2736⟩,⟨⟨(R u7 Z688 7),Z3896,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1450 u61 61),(R u107 Z2218 107),(R u120 Z2908 120)⟩,⟨⟨Z876,Z3976,Z876,Z876⟩,Z1575,Z2362,Z3265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2448729 ok2448729)
