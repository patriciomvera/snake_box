import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2474030 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 16107233392) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 53332690051105)) (node (node (lf 1302663) (lf 3506485) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 11275075624) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878448541828) (lf 61030211084387)) (node (node (lf 118208171548823) (lf 3277151) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849709) (lf 131955623329876) (lf 132503030849709) (lf 132503030849709)) (lf 8707854109071898132676) (lf 69826438324327)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 136902151184553) (lf 1540282755446358038) (lf 16712016089))) (node (node (node (lf 873787397950718084) (lf 3260687) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6912548903) (lf 1573009) (lf 6912548903) (lf 6912548903)) (lf 106115691389105) (lf 106993846205060452603936802)) (node (node (lf 1204243) (lf 3277119) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 126455917625396) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 1941613)) (node (node (lf 88520954912905) (lf 3408231) (lf 88520954912905) (lf 88520954912905)) (node (lf 483379) (lf 15705260138) (lf 483379) (lf 483379)) (lf 14966972619) (lf 131407411994831)) (node (node (lf 10805829787) (lf 1785861) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 121510733373595) (lf 139104127525053))) (node (node (node (lf 1368199) (lf 3277083) (lf 1368199) (lf 1368199)) (node (lf 31339370061861) (lf 15704662122) (lf 31339370061861) (lf 31339370061861)) (lf 1597507) (lf 129757943210148)) (node (node (lf 29139004465171) (lf 3408201) (lf 29139004465171) (lf 29139004465171)) (node (lf 15906349229) (lf 16644522042) (lf 15906349229) (lf 15906349229)) (lf 113813212455107) (lf 110016382146554406048989228)) (node (node (lf 1270031589472165906) (lf 3457393) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 11363464596172608667668) (lf 138553766936676) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132505178595533) (lf 132507192107241)) (node (node (lf 106113677910169) (lf 17046683653) (lf 106113677910169) (lf 106113677910169)) (lf 11658900734477227884572) (lf 12839492374438441746460) (lf 17249067199))) (node (node (node (lf 1679505) (lf 3408169) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 14630977560) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 132506789404901)) (node (node (lf 117108525703317) (lf 3227987) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 14362001480) (lf 16040468655) (lf 16040468655)) (lf 5436448837) (lf 139104127590605)) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (node (lf 1396146674166186006) (lf 139654889193596) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 1531270608053633044) (lf 9445818464106941382832)) (node (node (lf 11476983971) (lf 1105992) (lf 11476983971) (lf 11476983971)) (lf 139100905971869) (lf 53332690001951) (lf 141303956250817)))) (node (node (node (node (lf 548883) (lf 3178761) (lf 548883) (lf 548883)) (node (lf 125906229469349) (lf 16912539772) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117023) (lf 12986944728738600452128)) (node (node (lf 1695903) (lf 3424567) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 131952670539816) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 13355938164705535475786)) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (node (lf 106114751766697) (lf 14631485526) (lf 106114751766697) (lf 106114751766697)) (lf 7449747535) (lf 69826438324271)) (node (node (lf 8117414157133615939732) (lf 12080021509) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424494424216) (lf 14967038103) (lf 141303956185273))) (node (node (node (lf 303109) (lf 3178773) (lf 303109) (lf 303109)) (node (lf 88859811084653856798556166) (lf 14228267092) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115557171377) (lf 55531981545509)) (node (node (lf 5570207763) (lf 3391811) (lf 5570207763) (lf 5570207763)) (node (lf 4094009381) (lf 138550545711156) (lf 4094009381) (lf 4094009381)) (lf 1035945575395639430) (lf 62129722712109)) (node (node (lf 119307817394313) (lf 3539303) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840787) (lf 17047437438) (lf 3959840787) (lf 3959840787)) (lf 16040845519) (lf 9372026984762366017742)) (node (node (lf 10671579287) (lf 15301640197) (lf 10671579287) (lf 10671579287)) (lf 855787295844155546) (lf 999920078253801626) (lf 1153060608667254972))) (node (node (node (lf 79790579942186610048679940) (lf 3244321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920724715757726105608) (lf 2031761) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 6644342851) (lf 1892455)) (node (node (lf 46731190542357) (lf 3539273) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288719399) (lf 14228652116) (lf 3288719399) (lf 3288719399)) (lf 129206375243971) (lf 132507057873101)) (node (node (lf 102814874558611) (lf 3391859) (lf 102814874558611) (lf 102814874558611)) (node (lf 103366442524820) (lf 16644882534) (lf 103366442524820) (lf 103366442524820)) (lf 5839167571) (lf 141303419363537)) (node (node (lf 864779649611399312) (lf 1187975) (lf 864779649611399312) (lf 864779649611399312)) (lf 139101174472891) (lf 121510733455517) (lf 17114718399))) (node (node (node (lf 918828892453732484) (lf 3195179) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 128653061865496) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 46734412161093) (lf 132506789404841)) (node (node (lf 7822122132367603810436) (lf 3391829) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 15435874376) (lf 12819226791) (lf 12819226791)) (lf 7315497029) (lf 8855504637150434525356)) (node (node (lf 4093911069) (lf 3359103) (lf 4093911069) (lf 4093911069)) (lf 3825639465) (lf 119311307415701) (lf 679987)) (node (node (lf 55528088969251) (lf 14362402902) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808194401632412) (lf 69825364418591) (lf 1157563659344281792)))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 10201735192) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019871287689390) (lf 7181475939)) (node (node (lf 139273) (lf 3309881) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 102266661453876) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630151028807) (lf 131407546245323)) (node (node (lf 31337759285257) (lf 3195235) (lf 31337759285257) (lf 31337759285257)) (node (lf 7084346957107568115856) (lf 128657222615126) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 6375989319) (lf 132507192090855)) (node (node (lf 4228128799) (lf 1572869) (lf 4228128799) (lf 4228128799)) (lf 34638710399019) (lf 136903762043033) (lf 2072701))) (node (node (node (lf 1351813) (lf 3227927) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 1786001) (lf 127005338427555) (lf 127005338427555)) (lf 141300197728417) (lf 1603336999258325028)) (node (node (lf 82814444134824463330082835) (lf 3227973) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 12101424440460528091144) (lf 68726792478765)) (node (node (lf 7969822186296669536392) (lf 3457387) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 29140480991253) (lf 16107044960) (lf 29140480991253) (lf 29140480991253)) (lf 62127843434569) (lf 1974385)) (node (node (lf 14966579351) (lf 15704342533) (lf 14966579351) (lf 14966579351)) (lf 33539064504365) (lf 53332555767885) (lf 69826438225983))) (node (node (node (lf 237585) (lf 3457315) (lf 237585) (lf 237585)) (node (lf 128104984289447) (lf 17046839422) (lf 128104984289447) (lf 128104984289447)) (lf 5570650179) (lf 1612349146651181094)) (node (node (lf 83418980732527781374738436) (lf 3260747) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243499) (lf 15302393956) (lf 4228243499) (lf 4228243499)) (lf 129207314800843) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 3539315) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825623063) (lf 16644915306) (lf 3825623063) (lf 3825623063)) (lf 5839151123) (lf 141303419347121)) (node (node (lf 3422855203) (lf 11275395112) (lf 3422855203) (lf 3422855203)) (lf 139100906021037) (lf 139103053717661) (lf 141304359002361))) (node (node (node (lf 253959) (lf 3178801) (lf 253959) (lf 253959)) (node (lf 58827026554915) (lf 139648178307096) (lf 58827026554915) (lf 58827026554915)) (lf 97926090784102505085681668) (lf 136904835899561)) (node (node (lf 2080579607) (lf 3359063) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 16912449608) (lf 1450033) (lf 1450033)) (lf 14832738507) (lf 1957999)) (node (node (lf 6241624093) (lf 3473791) (lf 6241624093) (lf 6241624093)) (lf 1405154423310975000) (lf 118761551593620) (lf 2040023)) (node (node (lf 55528894308389) (lf 1106016) (lf 55528894308389) (lf 55528894308389)) (lf 4228341807) (lf 140202699612375) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 1597575) (lf 1597575)) (node (lf 2751782947) (lf 12080783412) (lf 2751782947) (lf 2751782947)) (lf 1144019321196232862) (lf 6913024067)) (node (node (lf 1187977) (lf 3522875) (lf 1187977) (lf 1187977)) (node (lf 1417261) (lf 117659824472116) (lf 1417261) (lf 1417261)) (lf 98530627489893313900199942) (lf 130857723322538)) (node (node (lf 88520954929301) (lf 3457381) (lf 88520954929301) (lf 88520954929301)) (node (lf 434227) (lf 139652339056726) (lf 434227) (lf 434227)) (lf 14027448519) (lf 132507192058063)) (node (node (lf 6375596059) (lf 14227767301) (lf 6375596059) (lf 6375596059)) (lf 11584825526706189451290) (lf 136354006220952) (lf 208915598639164))) (node (node (node (lf 319495) (lf 3522841) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 15302008932) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9445602264933595545760) (lf 130307766132901)) (node (node (lf 84672462880915) (lf 3211591) (lf 84672462880915) (lf 84672462880915)) (node (lf 12685025453) (lf 125356808634426) (lf 12685025453) (lf 12685025453)) (lf 1663051) (lf 68727060930637)) (node (node (lf 17044376608787) (lf 3309935) (lf 17044376608787) (lf 17044376608787)) (node (lf 11363464596172608782372) (lf 126459138850916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62128917192781) (lf 13577312605488510795824)) (node (node (lf 53328528793629) (lf 2031621) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860061) (lf 68725987057693) (lf 1720444884026638398))) (node (node (node (lf 630813) (lf 3162407) (lf 630813) (lf 630813)) (node (lf 128104447385737) (lf 12886147096) (lf 128104447385737) (lf 128104447385737)) (lf 13624729795) (lf 16040927463)) (node (node (lf 99516339626131) (lf 3211601) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 2031808) (lf 7449600047) (lf 7449600047)) (lf 1053962173398221003) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228276263) (lf 138554572243056) (lf 4228276263) (lf 4228276263)) (lf 51132995624981) (lf 9445818464107210014928)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 1135028616360984732) (lf 141304358904001))) (node (node (node (lf 9961593105864873607174) (lf 3375413) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 11274879016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 1117020816129425576)) (node (node (lf 5838725143) (lf 3490135) (lf 5838725143) (lf 5838725143)) (node (lf 11216124826914795126800) (lf 14227865684) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15906513101) (lf 62129856897103)) (node (node (lf 12684861595) (lf 1089543) (lf 12684861595) (lf 12684861595)) (lf 101716973658265) (lf 52232641470535) (lf 139654621610198)) (node (node (lf 95119098552483) (lf 15436144742) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705567) (lf 1004422578034032798) (lf 3326211))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 125906229436579) (lf 2031623) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 53332555735073)) (node (node (lf 1433735) (lf 3522869) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 125355600674856) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276495052932) (lf 59930565173291)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783081) (lf 16644735060) (lf 106114751783081) (lf 106114751783081)) (lf 1695823) (lf 61030076833871)) (node (node (lf 12684861589) (lf 10201636888) (lf 12684861589) (lf 12684861589)) (lf 136902151184537) (lf 1540278906820018198) (lf 16712016057))) (node (node (node (lf 1089541) (lf 3293455) (lf 1089541) (lf 1089541)) (node (lf 3154436131) (lf 589841) (lf 3154436131) (lf 3154436131)) (lf 141300197744825) (lf 1876069)) (node (node (lf 1543675923) (lf 3350935) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 128654940913716) (lf 3288703013) (lf 3288703013)) (lf 127008023044291) (lf 62129722712165)) (node (node (lf 101715631349909) (lf 3424615) (lf 101715631349909) (lf 101715631349909)) (node (lf 417827) (lf 16107913328) (lf 417827) (lf 417827)) (lf 16040714443) (lf 131407411994799)) (node (node (lf 10805829783) (lf 1785989) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 122610245001371) (lf 140754468831452))) (node (node (node (lf 1630343) (lf 3490077) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 16107044881) (lf 26940786647049) (lf 26940786647049)) (lf 4765294659) (lf 127558718357668)) (node (node (lf 46731190509587) (lf 3424585) (lf 46731190509587) (lf 46731190509587)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 120410416455883) (lf 110016824868412175078228012)) (node (node (lf 87421711769747) (lf 3482023) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 139653278580836) (lf 103916265447573) (lf 103916265447573)) (lf 114912791199888) (lf 141303419363565)) (node (node (lf 106113677893785) (lf 17046741118) (lf 106113677893785) (lf 106113677893785)) (lf 106115557187765) (lf 12839492372788570325020) (lf 141304358887615))) (node (node (node (lf 1417373) (lf 3457321) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 10201333784) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 136904835916005)) (node (node (lf 117110136316053) (lf 3277139) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 1785928) (lf 11745452199) (lf 11745452199)) (lf 6241787981) (lf 139104127590573)) (node (node (lf 4093878299) (lf 3473789) (lf 4093878299) (lf 4093878299)) (lf 1396149973103722518) (lf 12544200348022960848916) (lf 9445818463007429755056)) (node (node (lf 93469629776035) (lf 14227767303) (lf 93469629776035) (lf 93469629776035)) (lf 7084401006900703232156) (lf 69825498701903) (lf 1157564759124410608)))) (node (node (node (node (lf 548899) (lf 3211529) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 17046683655) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866543) (lf 1585320401457250336)) (node (node (lf 1695919) (lf 3473719) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 16644374568) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 13355938164705535475754)) (node (node (lf 18143619768341) (lf 3473761) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 14362083414) (lf 132503030833321) (lf 132503030833321)) (lf 5302214727) (lf 69826438291535)) (node (node (lf 1302559) (lf 12080685108) (lf 1302559) (lf 1302559)) (lf 1116998273120665752) (lf 999917878962077846) (lf 141303956054201))) (node (node (node (lf 565253) (lf 3227925) (lf 565253) (lf 565253)) (node (lf 96218610196643) (lf 14362001425) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728441) (lf 59930162274341)) (node (node (lf 1812127763) (lf 3490115) (lf 1812127763) (lf 1812127763)) (node (lf 7315234853) (lf 139650057355316) (lf 7315234853) (lf 7315234853)) (lf 1035945575865442438) (lf 68726792478821)) (node (node (lf 6789122479188201341064) (lf 3359083) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1482805) (lf 15301640288) (lf 1482805) (lf 1482805)) (lf 8781650092566125297862) (lf 9372026984762366017710)) (node (node (lf 12819095707) (lf 15301910628) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 120960977551514) (lf 139104060407996))) (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920724719606218145800) (lf 16912449553) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 5033746499) (lf 61029808365639)) (node (node (lf 46732801155093) (lf 3162443) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228259887) (lf 14362869846) (lf 4228259887) (lf 4228259887)) (lf 129207314784459) (lf 132507057873069)) (node (node (lf 120407060603027) (lf 3424627) (lf 120407060603027) (lf 120407060603027)) (node (lf 101167217803412) (lf 138553901154406) (lf 101167217803412) (lf 101167217803412)) (lf 5704933443) (lf 141303419347177)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 103916399665325) (lf 139103053766861) (lf 17114587327))) (node (node (node (lf 253969) (lf 3244331) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 131951596797976) (lf 1400875) (lf 1400875)) (lf 55530505183301) (lf 136904835915945)) (node (node (lf 7822230220957683957892) (lf 3424597) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 15704342600) (lf 16040452263) (lf 16040452263)) (lf 7315628109) (lf 9298240007368015970476)) (node (node (lf 6241394717) (lf 3383707) (lf 6241394717) (lf 6241394717)) (lf 3825639449) (lf 121510330671253) (lf 203416228479026)) (node (node (lf 55528894275619) (lf 1785863) (lf 55528894275619) (lf 55528894275619)) (lf 9298010295745849426076) (lf 12913153249393488019486) (lf 3162371)))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1597573) (lf 1597573)) (node (lf 8412526040113556504708) (lf 11274616849) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019871287689374) (lf 6778806339)) (node (node (lf 270353) (lf 3359035) (lf 270353) (lf 270353)) (node (lf 1053944579064430763) (lf 12886376500) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 56630687899719) (lf 130307900137643)) (node (node (lf 10330428896601853558792) (lf 3375461) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 8855234388183685070992) (lf 131955757547606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 7449731143) (lf 140203907735787)) (node (node (lf 6375612447) (lf 1572997) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051498) (lf 136903762026649) (lf 68726792364093))) (node (node (node (lf 1613957) (lf 3375385) (lf 1613957) (lf 1613957)) (node (lf 783718705347707014) (lf 786449) (lf 783718705347707014) (lf 783718705347707014)) (lf 141300197695665) (lf 13134568224772871192612)) (node (node (lf 10134659219) (lf 3293509) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 1477220814650114056) (lf 68727060930661)) (node (node (lf 7969822190145161576584) (lf 3309933) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286629) (lf 2031712) (lf 33538930286629) (lf 33538930286629)) (lf 62128917192783) (lf 62129856946257)) (node (node (lf 14966841503) (lf 15704563818) (lf 14966841503) (lf 14966841503)) (lf 33539064504349) (lf 68725987057749) (lf 210015244632158))) (node (node (node (lf 368657) (lf 3178789) (lf 368657) (lf 368657)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 97322144410151951708749891) (lf 1612345298024710182)) (node (node (lf 86321931657363) (lf 3293515) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468971) (lf 15436611686) (lf 7449468971) (lf 7449468971)) (lf 129207314768067) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 3252619) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228325415) (lf 138554169589866) (lf 4228325415) (lf 4228325415)) (lf 12470386349580669698066) (lf 141303419314385)) (node (node (lf 6644080675) (lf 12080021511) (lf 6644080675) (lf 6644080675)) (lf 139100906021021) (lf 1135028616763703500) (lf 141304359002353))) (node (node (node (lf 385055) (lf 3211569) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 98967321215016) (lf 58827831894059) (lf 58827831894059)) (lf 97926681079912863791333380) (lf 136905372803241)) (node (node (lf 47830836387863) (lf 3408215) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695688745) (lf 17046683720) (lf 62125695688745) (lf 62125695688745)) (lf 15906480331) (lf 62129856929895)) (node (node (lf 85837127663781805736280084) (lf 3506559) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288703145) (lf 120960574849172) (lf 2089191)) (node (node (lf 55528894341157) (lf 15301640199) (lf 55528894341157) (lf 55528894341157)) (lf 4228341791) (lf 122610245099679) (lf 3227907)))) (node (node (node (node (lf 1335443) (lf 3162383) (lf 1335443) (lf 1335443)) (node (lf 56627600613411) (lf 12482723857) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421881) (lf 6913024035)) (node (node (lf 1319057) (lf 3178813) (lf 1319057) (lf 1319057)) (node (lf 3288703019) (lf 14631206964) (lf 3288703019) (lf 3288703019)) (lf 98531217785703672605851654) (lf 1071986469458493610)) (node (node (lf 84122774184073) (lf 3506533) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 1785952) (lf 3959857203) (lf 3959857203)) (lf 14966989007) (lf 132507192058031)) (node (node (lf 4228112407) (lf 14228168788) (lf 4228112407) (lf 4228112407)) (lf 11584834533905444192282) (lf 136354006204568) (lf 1711436585126035516))) (node (node (node (lf 581639) (lf 3162395) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 15435874321) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 128108474179749)) (node (node (lf 1220629) (lf 3227975) (lf 1220629) (lf 1220629)) (node (lf 15906250925) (lf 126456320278586) (lf 15906250925) (lf 15906250925)) (lf 58829174300739) (lf 68727060930605)) (node (node (lf 32437673631771) (lf 3375473) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363464596172608782356) (lf 128658162139236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 62128917192777) (lf 13577312605488510795824)) (node (node (lf 53328528793625) (lf 2031749) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 68725718556749) (lf 1720444884026638398))) (node (node (node (lf 9887797121271134814212) (lf 3211559) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521225897) (lf 10201137176) (lf 128105521225897) (lf 128105521225897)) (lf 111063963566275) (lf 15638257863)) (node (node (lf 117108525670547) (lf 3342673) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 16913006716) (lf 11879702699) (lf 11879702699)) (lf 1679437) (lf 132507057823917)) (node (node (lf 981886983952629915) (lf 3375485) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4228177943) (lf 139654083887216) (lf 4228177943) (lf 4228177943)) (lf 46734814781461) (lf 9445818464107210014896)) (node (node (lf 87650737709102135901454371) (lf 1572871) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 1826911) (lf 141304224751857))) (node (node (node (lf 1302673) (lf 3391797) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 116559507521576) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377182403) (lf 1117024664621465768)) (node (node (lf 84023517438318590189256710) (lf 3539287) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914660876304) (lf 125358553464916) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 14832738501) (lf 62129856897071)) (node (node (lf 14832345243) (lf 1187845) (lf 14832345243) (lf 14832345243)) (lf 136901614280873) (lf 47834326425623) (lf 17249018089)) (node (node (lf 99517145063587) (lf 15704342535) (lf 99517145063587) (lf 99517145063587)) (lf 8523341871) (lf 1144036915530023070) (lf 3350935))))) (node (node (node (node (node (lf 548871) (lf 3547567) (lf 548871) (lf 548871)) (node (lf 99517413531813) (lf 2031751) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 1585320401457348688)) (node (node (lf 1695879) (lf 3359031) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 126455112319016) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 59930564976683)) (node (node (lf 963857191877664902) (lf 3375457) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 132503030849705) (lf 138552693194836) (lf 132503030849705) (lf 132503030849705)) (lf 5436465223) (lf 61030076833839)) (node (node (lf 14832345237) (lf 11274616837) (lf 14832345237) (lf 14832345237)) (lf 864792845361676440) (lf 1540282755446259734) (lf 16711884985))) (node (node (node (lf 73733) (lf 3326223) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 1187912) (lf 6912532515) (lf 6912532515)) (lf 106115691323553) (lf 59930162520133)) (node (node (lf 1812111379) (lf 3547567) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 131953475846196) (lf 4094042157) (lf 4094042157)) (lf 963883583311200390) (lf 68727060930667)) (node (node (lf 119307817394325) (lf 3457383) (lf 119307817394325) (lf 119307817394325)) (node (lf 417811) (lf 2031834) (lf 417811) (lf 417811)) (lf 14966972615) (lf 140203773485263)) (node (node (lf 12819112095) (lf 786437) (lf 12819112095) (lf 12819112095)) (lf 104466222637226) (lf 122060556427466) (lf 140754468831420))) (node (node (node (lf 1122313) (lf 3178785) (lf 1122313) (lf 1122313)) (node (lf 10920724719606218145828) (lf 16107315312) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5033730115) (lf 129757741613220)) (node (node (lf 46732801122323) (lf 3457353) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 139650460008506) (lf 1433647) (lf 1433647)) (lf 129206509478091) (lf 132507057873125)) (node (node (lf 102815008792731) (lf 3506545) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 128658296356966) (lf 103915996881045) (lf 103915996881045)) (lf 131955422773392) (lf 141303419363561)) (node (node (lf 725166411895472272) (lf 1187847) (lf 725166411895472272) (lf 725166411895472272)) (lf 106115557187757) (lf 121510733455565) (lf 141304358756543))) (node (node (node (lf 1679517) (lf 3522857) (lf 1679517) (lf 1679517)) (node (lf 8560118005452542083208) (lf 125354526933016) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505150531) (lf 128108608659625)) (node (node (lf 117110136348821) (lf 3342675) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 786504) (lf 12819226795) (lf 12819226795)) (lf 7315529805) (lf 9298240007368016167116)) (node (node (lf 6241361947) (lf 3506557) (lf 6241361947) (lf 6241361947)) (lf 1396149972701069334) (lf 1531274456545656852) (lf 811091)) (node (node (lf 1351717) (lf 14228185172) (lf 1351717) (lf 1351717)) (lf 9298023808194401697964) (lf 69825498701855) (lf 1157564759124410560)))) (node (node (node (node (lf 9518817198302440767492) (lf 3227913) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 17046757502) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 1585320401323032608)) (node (node (lf 927837191354318982) (lf 3506487) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 138549740404776) (lf 129205167022243) (lf 129205167022243)) (lf 56629748359235) (lf 13355929156955920744490)) (node (node (lf 18143619768329) (lf 3490145) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 125358687682646) (lf 132504104607917) (lf 132504104607917)) (lf 6375989323) (lf 69826438291503)) (node (node (lf 2214846491) (lf 12482723845) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 136903762043093) (lf 136904835801273))) (node (node (node (lf 1122437) (lf 3277077) (lf 1122437) (lf 1122437)) (node (lf 127004935774371) (lf 14362484822) (lf 127004935774371) (lf 127004935774371)) (lf 106115557105825) (lf 1603340847750594628)) (node (node (lf 5570224147) (lf 3178821) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 12886425658) (lf 7315365933) (lf 7315365933)) (lf 44535120453701) (lf 59930565189677)) (node (node (lf 7969714099905612644488) (lf 3391851) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 33538661834789) (lf 15435874400) (lf 33538661834789) (lf 33538661834789)) (lf 1712209) (lf 9372026984762097385646)) (node (node (lf 14966579355) (lf 15435874309) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 122060489179290) (lf 1153060608667254972))) (node (node (node (lf 684626317392527492) (lf 3391779) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10920724719606218129416) (lf 16912621692) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 5570617411) (lf 56631493189671)) (node (node (lf 46732801187861) (lf 3195211) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449485359) (lf 1786048) (lf 7449485359) (lf 7449485359)) (lf 120410416439491) (lf 139104127639781)) (node (node (lf 120409073885339) (lf 3473779) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366241058964) (lf 139653412798566) (lf 103366241058964) (lf 103366241058964)) (lf 5704933395) (lf 132507057856689)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 103916399665309) (lf 139103053766813) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3260715) (lf 385041) (lf 385041)) (node (lf 32438613270563) (lf 16644243480) (lf 32438613270563) (lf 32438613270563)) (lf 55531042054213) (lf 136905372803301)) (node (node (lf 1237015) (lf 3473749) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 16107044936) (lf 16040583343) (lf 16040583343)) (lf 14027432139) (lf 9298226494919463764140)) (node (node (lf 4093878293) (lf 3408255) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 120960776315076) (lf 2089209)) (node (node (lf 29140078370853) (lf 1785991) (lf 29140078370853) (lf 29140078370853)) (lf 9298023808193998979228) (lf 12913288357932668928030) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 1204359) (lf 1204359)) (node (lf 8412526040113757855876) (lf 11275477032) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371810785588751483038) (lf 6778806307)) (node (node (lf 401425) (lf 3391803) (lf 401425) (lf 401425)) (node (lf 1053944578930204834) (lf 12080185396) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 56630687883331) (lf 131407411765419)) (node (node (lf 10330428900450345598984) (lf 3391845) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8855301943827497320592) (lf 16644751446) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 7449862223) (lf 132507192090831)) (node (node (lf 2080595991) (lf 589829) (lf 2080595991) (lf 2080595991)) (lf 11584834534455804051482) (lf 136354006221012) (lf 208915598770268))) (node (node (node (lf 73735) (lf 3424537) (lf 73735) (lf 73735)) (node (lf 1035920284480454790) (lf 1187936) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 7121298999747529801888) (lf 1603340847750348836)) (node (node (lf 10403094675) (lf 3342661) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 14631256122) (lf 15906218155) (lf 15906218155)) (lf 1477224663142154248) (lf 62129722662989)) (node (node (lf 7969822190145161560200) (lf 3342701) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538930286613) (lf 16912449632) (lf 33538930286613) (lf 33538930286613)) (lf 53331750395977) (lf 1657386792662171728)) (node (node (lf 8191210140627843104918) (lf 16107044869) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860085) (lf 53332555767837) (lf 210015244632126))) (node (node (node (lf 630801) (lf 3227941) (lf 630801) (lf 630801)) (node (lf 97318121808009) (lf 98966247473176) (lf 97318121808009) (lf 97318121808009)) (lf 13356277955) (lf 1612349146650951718)) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243495) (lf 15705047146) (lf 4228243495) (lf 4228243495)) (lf 981897982156300482) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 3449251) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228325399) (lf 139653681234026) (lf 4228325399) (lf 4228325399)) (lf 1744981) (lf 141303419314353)) (node (node (lf 2886000675) (lf 12080701492) (lf 2886000675) (lf 2886000675)) (lf 106115557138605) (lf 995415378645057692) (lf 141304359002305))) (node (node (node (lf 647199) (lf 3244337) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 102265856147496) (lf 58827831861283) (lf 58827831861283)) (lf 97926681115943859833552900) (lf 1117024664621465828)) (node (node (lf 5838675991) (lf 3424599) (lf 5838675991) (lf 5838675991)) (node (lf 62125695672361) (lf 117661971955796) (lf 62125695672361) (lf 62125695672361)) (lf 14027432133) (lf 69826572574827)) (node (node (lf 10805813403) (lf 3539327) (lf 10805813403) (lf 10805813403)) (lf 106115288703129) (lf 990910679573102740) (lf 2089175)) (node (node (lf 88253503491431971867082756) (lf 15301927012) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341883) (lf 140202699612367) (lf 3260675)))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1597587) (lf 1597587)) (node (lf 3154452519) (lf 12483436602) (lf 3154452519) (lf 3154452519)) (lf 106115691421857) (lf 7181459523)) (node (node (lf 1450129) (lf 3277117) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 12080382004) (lf 3020251173) (lf 3020251173)) (lf 98531217821735768159698950) (lf 129758144315562)) (node (node (lf 119307280507017) (lf 3539301) (lf 119307280507017) (lf 119307280507017)) (node (lf 3557187619) (lf 15302606948) (lf 3557187619) (lf 3557187619)) (lf 16040730831) (lf 140203907735759)) (node (node (lf 6375596055) (lf 14362001413) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 122610379350219) (lf 141304224653533))) (node (node (node (lf 1122439) (lf 3195163) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15436226662) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933327044768) (lf 130307497435301)) (node (node (lf 29138736029715) (lf 3342663) (lf 29138736029715) (lf 29138736029715)) (node (lf 12684992677) (lf 128655343566906) (lf 12684992677) (lf 12684992677)) (lf 1486230763086635074) (lf 68726792429645)) (node (node (lf 32437539397651) (lf 3408241) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363446580124630417428) (lf 131956697071716) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 101553310987325458780586000) (lf 1657386792661942320)) (node (node (lf 53328528777241) (lf 16912449541) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 68725718556701) (lf 17249067247))) (node (node (node (lf 1286289) (lf 3227943) (lf 1286289) (lf 1286289)) (node (lf 128104984289417) (lf 116558433779736) (lf 128104984289417) (lf 128104984289417)) (lf 1613893) (lf 15638257831)) (node (node (lf 117110136283283) (lf 3162451) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 17047224446) (lf 11879702695) (lf 11879702695)) (lf 5167996997) (lf 139104396091597)) (node (node (lf 1286173) (lf 3391869) (lf 1286173) (lf 1286173)) (node (lf 1396149973103820838) (lf 16913465468) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1531274456545771588) (lf 8892402629997261095088)) (node (node (lf 11208532131) (lf 1572999) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 53332690001999) (lf 141304224751809))) (node (node (node (lf 1433745) (lf 3424565) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 1117024664621449384)) (node (node (lf 87421443301523) (lf 3178845) (lf 87421443301523) (lf 87421443301523)) (node (lf 97318524526761) (lf 126458065109076) (lf 97318524526761) (lf 97318524526761)) (lf 15906480325) (lf 69826572574799)) (node (node (lf 10805813397) (lf 1089553) (lf 10805813397) (lf 10805813397)) (lf 136901614280857) (lf 52232641372183) (lf 17249018073)) (node (node (lf 125905424130211) (lf 15704580202) (lf 125905424130211) (lf 125905424130211)) (lf 8523341855) (lf 1144036915261587614) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 16912449543) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117039) (lf 1585320401457348640)) (node (node (lf 1433759) (lf 3408183) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 128654135607336) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964839556) (lf 61030076801067)) (node (node (lf 963857191810515078) (lf 3408225) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 132504104607919) (lf 139652204838996) (lf 132504104607919) (lf 132504104607919)) (lf 6376005711) (lf 69826438324303)) (node (node (lf 14832607389) (lf 11275378728) (lf 14832607389) (lf 14832607389)) (lf 1116998273120764072) (lf 14967054551) (lf 141303956185305))) (node (node (node (lf 172037) (lf 3522835) (lf 172037) (lf 172037)) (node (lf 6912598055) (lf 14227767313) (lf 6912598055) (lf 6912598055)) (lf 141300197744817) (lf 59930162520101)) (node (node (lf 3422724115) (lf 3359043) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 16644472884) (lf 7315267629) (lf 7315267629)) (lf 1035941177349128326) (lf 62129722712141)) (node (node (lf 119309428007061) (lf 3506535) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959840803) (lf 16913219708) (lf 3959840803) (lf 3959840803)) (lf 16040714439) (lf 140203773485231)) (node (node (lf 14966595743) (lf 1089632) (lf 14966595743) (lf 14966595743)) (lf 104466222637210) (lf 122060556427418) (lf 140754468700348))) (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920688686960707141640) (lf 2031633) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5570601027) (lf 1062977070777794724)) (node (node (lf 29139004497941) (lf 3490121) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719403) (lf 1572936) (lf 3288719403) (lf 3288719403)) (lf 120410282221763) (lf 139104396091627)) (node (node (lf 120407194837147) (lf 3359091) (lf 120407194837147) (lf 120407194837147)) (node (lf 103366442524836) (lf 131956831289446) (lf 103366442524836) (lf 103366442524836)) (lf 131955422757008) (lf 132507192074417)) (node (node (lf 864779649745649808) (lf 1105937) (lf 864779649745649808) (lf 864779649745649808)) (lf 106115557187741) (lf 139103053766869) (lf 17114718431))) (node (node (node (lf 1679533) (lf 3162411) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 126454038577176) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 136905372803303)) (node (node (lf 6641530511650192507012) (lf 3375445) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 15301640264) (lf 16040452267) (lf 16040452267)) (lf 6241755205) (lf 9298240007368016167084)) (node (node (lf 2214830101) (lf 3539325) (lf 2214830101) (lf 2214830101)) (lf 1515577) (lf 121510599237829) (lf 811059)) (node (node (lf 29139809902627) (lf 14362001415) (lf 29139809902627) (lf 29139809902627)) (lf 9298023808194401697948) (lf 69825364418639) (lf 1157564758855909568)))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 10200743953) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 864796144299262110) (lf 6913040483)) (node (node (lf 1187857) (lf 3522871) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 139649252048936) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834058006599) (lf 13355938164155175485482)) (node (node (lf 18143619751945) (lf 3514795) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607913) (lf 126458199326806) (lf 132504104607913) (lf 132504104607913)) (lf 7449731147) (lf 110620845065368920025317422)) (node (node (lf 2214846487) (lf 12483338298) (lf 2214846487) (lf 2214846487)) (lf 34638710399027) (lf 119311441764505) (lf 1153058409375531192))) (node (node (node (lf 1220741) (lf 3211543) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 1785873) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728433) (lf 1603340847750594596)) (node (node (lf 5570256915) (lf 3195205) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 12482838586) (lf 11879686315) (lf 11879686315)) (lf 1477224663142154308) (lf 68726792478797)) (node (node (lf 7969822190145161576596) (lf 3441003) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661834773) (lf 15704342624) (lf 33538661834773) (lf 33538661834773)) (lf 53331750412361) (lf 9372022478413690945710)) (node (node (lf 12819095703) (lf 15436128358) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 1810525) (lf 2089087))) (node (node (node (lf 756683911430455428) (lf 3424547) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447402149) (lf 17046683665) (lf 128104447402149) (lf 128104447402149)) (lf 6644359235) (lf 1612349146651181126)) (node (node (lf 83417800140907063963435012) (lf 3244363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3154468903) (lf 1572960) (lf 3154468903) (lf 3154468903)) (lf 129206509461699) (lf 130307900350669)) (node (node (lf 102815008776339) (lf 3506547) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 131957099724906) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151171) (lf 141303419347153)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 139100906021045) (lf 139103053717709) (lf 1153061708313116862))) (node (node (node (lf 647185) (lf 3309867) (lf 647185) (lf 647185)) (node (lf 58827831877675) (lf 138548666662936) (lf 58827831877675) (lf 58827831877675)) (lf 55531042086981) (lf 132506789388457)) (node (node (lf 1677910035) (lf 3490133) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 2031688) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 13758980293) (lf 9298240007367613317292)) (node (node (lf 6241361941) (lf 3441023) (lf 6241361941) (lf 6241361941)) (lf 31339638497305) (lf 120960776315028) (lf 2040039)) (node (node (lf 55528357437477) (lf 786439) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 122610245099727) (lf 3195139)))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 1335431) (lf 1335431)) (node (lf 1368103) (lf 12080021521) (lf 1368103) (lf 1368103)) (lf 1144019871287591070) (lf 7181492323)) (node (node (lf 663569) (lf 3440955) (lf 663569) (lf 663569)) (node (lf 1053944579064422562) (lf 116560312827956) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 56630687948871) (lf 130857723322570)) (node (node (lf 10330428900450345582600) (lf 3424613) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 8855301943827497287824) (lf 138552827412566) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14027448523) (lf 132507192090799)) (node (node (lf 4228112411) (lf 1089608) (lf 4228112411) (lf 4228112411)) (lf 11584834534455803985946) (lf 119311374647448) (lf 208915598770236))) (node (node (node (lf 188423) (lf 3490073) (lf 188423) (lf 188423)) (node (lf 1035923583082487942) (lf 15301640209) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9445602264933595545776) (lf 130307766132933)) (node (node (lf 10403111059) (lf 3162439) (lf 10403111059) (lf 10403111059)) (node (lf 11879686309) (lf 12483035194) (lf 11879686309) (lf 11879686309)) (lf 1477224663142137864) (lf 62129722662957)) (node (node (lf 1269787) (lf 3285391) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 17046683744) (lf 31339638464533) (lf 31339638464533)) (lf 62127843418185) (lf 1657386792662171696)) (node (node (lf 1318945) (lf 16107217008) (lf 1318945) (lf 1318945)) (lf 68723570860077) (lf 68725987057741) (lf 210015244501054))) (node (node (node (lf 368669) (lf 3309861) (lf 368669) (lf 368669)) (node (lf 128105521160357) (lf 102264782405656) (lf 128105521160357) (lf 128105521160357)) (lf 13624713411) (lf 13208364209366475784230)) (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468967) (lf 16107700336) (lf 7449468967) (lf 7449468967)) (lf 1053955576194228418) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825524759) (lf 16644964464) (lf 3825524759) (lf 3825524759)) (lf 51132995625029) (lf 132506789224625)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 106115557138589) (lf 1135028616763703452) (lf 141304358969537))) (node (node (node (lf 647215) (lf 3309873) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 12886278184) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 1080992019110461608)) (node (node (lf 5838659603) (lf 3473751) (lf 5838659603) (lf 5838659603)) (node (lf 11215841098488869093392) (lf 14631469140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 14832771277) (lf 69826572574823)) (node (node (lf 10537361557) (lf 1105925) (lf 10537361557) (lf 10537361557)) (lf 136902151184565) (lf 1761367) (lf 1892567)) (node (node (lf 88255274378863047984037892) (lf 15435874311) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705583) (lf 140202699612319) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3244303) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 1572881) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 7181459491)) (node (node (lf 1712273) (lf 3309885) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 125356405981236) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 130857655943338)) (node (node (lf 119309428007063) (lf 3359079) (lf 119309428007063) (lf 119309428007063)) (node (lf 3557187603) (lf 15436824678) (lf 3557187603) (lf 3557187603)) (lf 13893198023) (lf 140203907735727)) (node (node (lf 6375858207) (lf 14362386518) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 122610379350171) (lf 141304224522429))) (node (node (node (lf 1237127) (lf 3244315) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 15704342545) (lf 26940786663433) (lf 26940786663433)) (lf 9445602263833815416992) (lf 129757943210180)) (node (node (lf 46730922074131) (lf 3375433) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906218149) (lf 131953878499386) (lf 15906218149) (lf 15906218149)) (lf 1486246156383649867) (lf 68726792429613)) (node (node (lf 32437673615379) (lf 3441009) (lf 32437673615379) (lf 32437673615379)) (node (lf 11363464594523139899412) (lf 16644866148) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 101553901283135817486237712) (lf 1657386792527724592)) (node (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658617006051033448476) (lf 12839366271999003951132) (lf 17249067231))) (node (node (node (lf 1417361) (lf 3375401) (lf 1417361) (lf 1417361)) (node (lf 128105521160329) (lf 117657945423896) (lf 128105521160329) (lf 128105521160329)) (lf 46734143692867) (lf 1071984270166769830)) (node (node (lf 99516339658901) (lf 3195219) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 14227767368) (lf 12819243183) (lf 12819243183)) (lf 7315497035) (lf 139104396091565)) (node (node (lf 2214830107) (lf 3416479) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973103820822) (lf 17047683198) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1531274456545771540) (lf 9445818464107209818288)) (node (node (lf 11476967587) (lf 589831) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 69825498701911) (lf 141304224686273))) (node (node (node (lf 1695889) (lf 3473717) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 14631108648) (lf 129204361732267) (lf 129204361732267)) (lf 954875284410613892) (lf 1925227)) (node (node (lf 118207768879251) (lf 3277149) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 128657088397396) (lf 106114751783085) (lf 106114751783085)) (lf 15906611405) (lf 69826572574767)) (node (node (lf 12684894365) (lf 1187973) (lf 12684894365) (lf 12684894365)) (lf 106115288604825) (lf 1540282755446358086) (lf 17249018041)) (node (node (lf 99517413499043) (lf 16107044871) (lf 99517413499043) (lf 99517413499043)) (lf 11732696719070832476190) (lf 53332690051153) (lf 3449251))))))
set_option maxRecDepth 524288 in
private def p2474030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf641a4487b996e21ea603c18109fe31625efc2eb04cd26064a188c492331a8431f48e987ea319a400c2bd00d10d464dc8801180e0d9c62a87710ede26744d6835706aa0d44474898906d226143388919135123a63b689c10ede26b43b8899d192e26044748bdf133226942a4802b004e177c2b088e7100e23c44a389690afe1dac32587ba91d300ac01285930b2226644ca89a5133a23a461f4c5586ce325c4c087710ede1db43c7899d135a27042c98c6b133226544d288e70a92124c2ef880711e215fa603c80113721dbc3b689ad13820d544c887e1134a26d46038994989f1e5461acc0312b524664ca860f092631e46548652900326e461a88009007201c48f86529003313c4c48c97130200a40138771133a32cc3b789ad06320cf443d887f11021ff4400880310c224644778c6b0f1e31e44d4867118aa2612474c8e911da1ff440088c11232316c25b4c6b8b2631aa61ac9b919122694627898913221f5c3f089c1136a177c01480270ede26b418c86f7186932de4af8860991332244dc4c5b991e316a65ac96b122532ce1c1899098ab00a40128c549963177c6338caf97e215fa62fc95511e9313e6448c9713020df401480251322317c6578c4f0ede2f7c4d68999187e23a447687fd1002218448c8c79135219c44c28c5584420922627cc9713020df46578593133226544d28c4f18a932be3c7876f0eda164c4d689c1133226544d284930a9231542ef8cad974a15fa655c96b11e1317e4c88c89192e26043ee87d70fc226944de89c1136a177c62f837d0ede2f7c4d689990dee30fc5cf87b298bf164c4cc8995187e16cc29d88eb18be1812627c8e90ffa313a5efc97b0046038c5ef8349057a0d2a654cbe11225323e333866d191d228641089371141329e30b8ca58926193a651c5c70f553286104866f193f1b1432045098a0e142264bcc971371308e1b98c22993b00ac0128c86993700ac0138c3699330f0c1a3482586e60c3c21a47fb80f21fec41245eb90421fdc48085ea992f03d46444c95876a0e52649cc7f0f65324648f896b117d323e4d68c7913513236474895f120d301e0158025180d31564bd802b0052009c01185650b5e16cc4de87a70f460ebc1ec83dd07b61a844c4806906821b842b0887f13521d9440089190c65313e4608861005600a40128c55049212dc4c2853b189d322e43e83950ffe225a301c603096d32263b8899c990f14ec25b4c85879e1eaa641c6d900d121961ec87a6900b20144324c818e161eca63fcc03122531f663a879898f730545ed4c79805600a45ff4c778dba316263acb6b10f931ce5b588ea98e31bdc637c60f0c9d31b6307865298d730fc4cc4c698c1e1bdc3284c678bbe1eda632c7b318c7300c4824c6185d2023262fc7ff12112e7e5cf89688a1314243d9489b91360f0262ec95f10f53156015802518aa12dc62dc53b136924564af891498b31b7c0344837921e20da5f7cbef0f69315e38086569077255c41d4c558cce19cc4d682211309314e3db85150f6920f64ac883c98a31acc5ec4c4f8ce626d2626c57f0a261eca625c6fd0f65312640389690f6d311e187843c988b0f3c1d34c43868a191261fc02b004e30fa620c47d00d130fe2a4856090c720044314c3d8bde13442d64c3b88ee15b261cc6e300d130de2d98564986b0cf443c880712d21eca619c83d12b220ba618c5cf0f4530be4af895c985b300c43c4c25910a201c6124c2b970221e2614c40516ed309e3fe8920984b217c1244c23861e10fa610c4d30b59307e19e8883900a220a60ec381061e099a60dc80712d21ed260cc3db00d1305e40188ee982b1584609c919128623b2608c33d181f23bc606c90f1101302e4608c0992be23a2603c53b0dee12dc3da8c03117d30165d5887e980725ac4b44c018a7626925ffc60f0c6121764a9885c97fb0e4c449c80711252fee3ea87a297f300a4013833c8fe301e43f8881c97ef200c4634bf58d9a1e925f9c4970afe145432747f18fe220f40a04bf191ea2fbe4aa896e9177254c45d4bed87b210fa5f5c7d517d30f643d2486d926e21b25f3c31b076a0ce25f2c31906d2088419e865317c721e45f0c96b123d2f7e2b785710692061c5eec4fb00d12f6e236863097b3183c3174bd78d721aec02d4bbf89e22efa5eac2c704ed2f4e22284dd097a11cc5e8c8cb12ae22b25e7c6430c8213f436d8068979b190c32084fd08fd2f2e146869e97931844351868a978f18443558688978b256c495c96b12552f0e3798b2c978313cc2d54bbf89e61e8a5dec27d07512eee07c80f717692ee64458bb7928624925dac225044e2dc65b8800c976702ec2af4bb1874e2ebe0d985a6975b05542d34bab900224625d4c0f506bd2e9e110835c974b2e7c4784ba389fe1a5a3dec7bd0f492e862498ae4973f201c4734b9d8c8a18fc338820c970700340f98b829737172c0344b9987a62df25cbc6990d3e0b042798068972b07940f14b93903a2e4602d8b8f8fe220425c6c6f30ca12e2e3f5800c9713134c34e4b87819a2e160068b8380b61fac4ab880e970325ac4424b7f923e193a5bec6d50da601a25bdc4d116f317d42d24b7787860e9a5bac3f50f692dce266845a96e301e43f7895910392dbe40e807896db1e545b5c7ff12c12da622b869696cf03742b84b6583f60d2a5b1c0e30ae1) (q (ReplayFast.packedGroup 6 0x37be3278ca90c593786017818318ed375e3b58d370afd373601780330ae536ce18d83389b5b157460986309b1b36fc2bf47ff8eda1ffa6b7cbb906b934e623684af181615723ffc76f147a1ffc5228a510dee28d46eb85df0b5e1ecc4b4896b120a378451248c5821634723ffc76d14621ffc2e38a291b5a28e46eb8a350ede28f42d78a510bbe34e23ffcdeb118a29142d78dd70ede28d43ff866d147a293404f809d1ade376c3b14d6f8d421b145208701189e34123ffca4d147228f43078a2509261ffc327892312aa25bc6828dea918f1aac3ca47ff947228f404f809d0de21db45108a510fc2177c3b08d6f144a124c3ff48c58ede28f46f68dd7146a16bc5128def0ede28f46eb8a25092616bc51a88c712be257446248c791e6241c4e2808f12f6195432787650c3228946c68d4c918b16bc6eb876f147a293451a8ded1b9a2714047897b1b66289446388c3118a124c48789551286249c48488f70c9e19546a687650c3236362ee8d8c9b9b37343ca86b3147219c45128a15092637bc6f8c2210ca937be48f896b120a35342ef8dea9b9b1e5435086b31b9937b637b8deb8eda29426f4c6b31bd131ce639855c91d725544754de988da379e5b6855c9bcb25843ca4de38e6a363e6c7893c9bc329145288ddf8bbe35326eecd070f29376e3f08a209bb3255448b4dd79aae28b241ac9551069372e6e589709a7734ec4634d898d6636246384dd592c2374e4aa88c29ba305a43034dcf8c2e1c0467f488f914a223a6e6c63f1471372e5db864e9b931bc434c4dc788da15926e2c37f0869370e1f787b49b8315fc3278dbf976e23da6dec09f013a1bc4380875f0d8e29026acc09f013a1bc43af8d590d8e28f43808a40943b027404d8a1c9b7735143d94db99b4e28f26dbc6f51af2349a6dac943128136ce22e8a251b63124c6d7c53b095d36b636b809f013a1f6c606c66d0ec523be4778c0d067536ae2498c6e9b531a8c68c4da78dee124c6d2ccaf0f65368e69e835e97db027404d837717d93686332863e9b3f0d7c5dd835c903f207c03c4d9d8cc218fa6cdc6f10ebd36666318606921b243c4864d978d4a1e5268bc01d02aa345a5e2cbc50d1536365dd85828ffb1ff43508d8c98fb079431748f198fa0ce2403c8f1100e256c3cc4d839b0e360a6cac6a10c81364e1da87989b231f1c34b4d8f8ffa36364ae87949b1732ac4824d89923e201c4ad87949b0f1db45244d8584420d826c1cd571af701fc03d85fc99c71bdc3d947ff8ffe35ec67147ff92d225bc40387ff12b6248c3ca86b3148a19cc3338a15147a36063078cec9aff2f844ad4d7d8ece19426bdc31906ce027404d87b707de288421d8381075e28543cc81f112ce220c19c4d798e6a35de4b48d7592d624ea6b9c72d0d2d35c607181349adf027404d843d087e0fbc1d787b71adb30d43cc4d6b8f2a35a661a87b29acf20141264d658c0e1e646b1cc2f120d358637986170c9d34ae2448d2a9ab702ec6ad4d5f81ba0d326aec38701c60e2a6adc45d0ae132d60f88bd8910b32d44424d59813e02743ed86670ec1355e3b88a489aab198c3964d538d4218b26a8c0cb0679353e3078cfe9a9b14ec3024d4b84421dac3288c27984e25226a4c35d1a8f25bc444c955111135164b78d4392aa248a6a0c1670c0d34fe249853b0afe23c440389050c0934f647c8d3b921e223208fc127023e02e269ccba51449251e40389470ed534de479895f12912e962a4849308da15fc5d2855c9a6b0ebc3cc4d3387861062656ccad1a39338e6718a189a4715240658d1d1a46239a694cd29067534c62498a249a5f1bc46824d2d8a921572695c6f10c9d30ae615835e9a5332ac43c4d278dea1eca692c5c70b49324e30886a30dea324c3174d23900e23c4690c0f50b01347e1f787b69a3b15242af4d1b8ede28f268cc6110c5d345e26b85ac9a2b1f4c3d24d138fa61e8a688c7711459343e4b488071a1b244c3174d0b8e02193a684c6f51a09341e4b087ff122e18ba682c5df0f65340e5b58ce89a03027404d807d00f610f43b684188483090439b4cff8442194267ec23d0e6d2dae5b5891699f714ec39a4cf98a761cfa67bc4930ca528761f783f508760f2450e4cf58e021942679c46b0c591fde2a787ec8b87016c40a87f711fe170a678c5b30f2933be35087aa99db08843294ceb8a9615345c24833822a22144b5883299d31aac3cb4ce78fb61e8a672c3210ed5338e1bb8a2099c30e045104cdf86ba2fbc4444cdd8c22336e351862c8fdf25643f74b93972601e266cc0f50b05335e07a836099ab32442574b7f892614ec39a893b12d62dfa26fc68f0d16137c25e4cd3818e0cea407c80f00b533462a48b8b8196157a3f6c7ed1715333e249857e96db2db44754ccd92ca305c2af4ccb81960cea664c62d16da245a49cc46d0c5a304c2ae470f80f21c3c41189031271232e4ab88ca87cf115c277848487cb0f9c03183e498631f7c6638c190dba30c2663c7a70f4a174463b4cc58c1e18445a4871116a1330e3cc8cc192b6201c4b48b7498330f7460c4cbf89f213d431f4cbd89f611fa65dc4fb090932de64b86e10dc632da65ccc970dbe1b7465bcb9b00d232ce1ee87a6992f1e8c3d283db173532261b78047022d31ae58c858d160d316e0d181af08752e6e2e68b9a98b3148c28b876098ab) (ReplayFast.packedGroup 6 0x12e04b853c804b00940254049804a012229fc0970a7d033e01380ce9c771f747264e3386ee326218ac09d062938261b98e3a97db1f745f64df3813e382265ec033197932ee0198cba8a8b027c2a244a580861292254c043095112ae02184aa894f010c25344838066120a027c03d009d151e04f85468a87027c2a140e7805e039a074c02f01d103ae01780ea862702741894311813a0c4218bc09d062d072604d81c8809b00f40264bd585362f520e2c09b0389040e01f8102820b00fc0824237808208da119c0410465041e01f810688ff00cc23f4215806208520e3c09b038d08d602082348473010411c448580661212240c0330901121e0198486842700c4109420f8062083a108c03104210836018820c92d3026c719495d805e392a4a0c4ef1be50f9e01983e6924707ec10282908fd7183c30c861b001a07dc3f5895710a50c561578314922f061c2ec806707d9230e3ef8e9e8223044458148b389a21a72088c111080a2c1c4f28a290802100c04683ef13360e043b88af511660c3c3f0867318b214743508e991d3e2c1457c8c6712da257c4ae8e5d0f2922ce57c8b01118622cc58248c39602230c0888405160e0fbc3b78afd0dee1dc457a85df0f7225a44b5890507921e9c2d78d4d15bd22ce4618111080a2c1c1f7876f15fa1bdc3b88af50bbe1ee44b88943128225b44af895d12de255449189170476289c4cc88b315f619c456f84931c9d230e0888405160e0fbc3b78afd0dee1dc457a85df0f7225c44a1894112da257c4ae896f12aa248c461891707022794200823b144e266421387dd0ef62c144598afb15be14ec7474ea18d8e1e9274fc3c9180e10fa74ec4d10d2d3a6e0e1843e9d3314a428d87608a3b1d6c28e87629d2f12b439a4e9589a21692749c4d10e421a5a72ec5af1cb93a46268852a9d1f1cd4350863f0c8211740fe84b7047201141334e8d86d62ea2459c6f718d2183c3598bd918e2089c39a862d0f2e0aa429d88b29263250c4984e8b87f61ed2744c8cb09793a1e34985aa90fb255443e4e85840e1902496c95f125939c60ba84389c93177c731481d842e3922408ce730e0e01e440e8959102239c435886af00b53a0e367869709de18fa740c1ad074d301e3d28c070f4d39fe36486cb00d139f65be87a49cf70a141d2481b903601e273cc2b5052138b62498e2c9cef14b4305411182222c0a73ac4b5096e110c23a4e738b720ef43cc4e718f2e1e541de83bb0b6e016a737c2d905ae0d72736c3fd1cd717943db4e69818e0ef419d4e6787f62e4a732c16f067517ae2f580789cbb169457b4e3583be0e9240bc05b1206205a47ac7650c591f5e3528796822328a44cd83810ee204443eb876d160e3974580830f086e0ebc1e183c7078a2a5c034830f09f21bc418c8af507022b7c3b78e6515fa399c4b7849312aa195447a887d042e0d5c71a4e6589f21bc47324e67924625544b78e659a0a2be227cc75b09f21d8272ec76d160e1dc457a81110ede2bf437b87d715be124c7278af891eb23d44918e2c9c9f14ec6828e3912de1a84727895515f6230c31f845d095d38e629d8d791a092f5e4a089431215247e0d3843c8faf266c514838102223974582877115ea2b7c338866b0ce62bec57e8b0109261db45838c711242247c4af896b12ba24ec71c41118ee22bd41c08adf0476289c4cc89e30fae1f843ee8b0716022c1457c853b0bbe3994682896f12e225a44aa894312d621f44618941120a1cd430286a10d6616e43c98afb17ae38ec33886410c7e204454b81e508ba256418c833f096e202c19c8111009139963eb8b070fc22c0437b876f15f9398e18c80f506d60d8469e85849cc330bc4794e5f92aa230c25a4e5d87921e943d3843708720aec27f818100d1389e71387349cb7349c72ccc351b2d395e3078afa9167110c45947ef8fde0032459c7370e6a0bdc270887708e2240c4594e5585ee2e3e02d8b8f10e522c64a988b09ca70b2c164835c9ca31bdc68248af92b222ba727c6a10d662c14726c3c90f49392637887b11c91392e05a817701d539262c284890cbd391e6bb87369c8b2fc46904e43986a1e5a720c2b107492286112861b0ca10ffe37c86fb00f222841ff4e3f8e021eca71ec28d074938ee1048c989c731bdc35987370f2e0bc41d784369c6f0f0c21c4e35867207941314e33834205d40e24e2d9c5a193a718c7351aeb35d448f4e2f899e116a492c9430de2249432a4e2d8eca160a715c96f0f6538a639b8e278f2e3896617893c99070eb41d28179172d1b9e36d8c828dcb1b9403386e6916f255c45b4e238c5e18d430984709c430c841fa83949c3f019403186e89c3b171c3d384138b4e16941608179177e01a2208c413010e10426e8c961121216e46e887989c370ff42f487b69c3335e45ba4e178ece372c3da4bef97de248a70ac4a50a32149c3ae4e1385ce0a42708c5d10b9e01a2707c06500ce0f8a706c53b0de61a9439a4e0b86960d1c0c180e8979b2f3401986429c1313e42a149398c1e24e24a4c9490ed5381e25686049c0b07f43204e03844235bc3274c6180823182700c02f006615c26ffc9ed011937f633686469bf716342b74df9940a02326fbc76d0eea2c526fac60f0c222d1269bc1790b5533966728d371a41309e18d84930ed6309c327481b92ae206a6f9c45709ad))) (q (ReplayFast.packedGroup 6 0x3cc637b8c651a993c7676e8f3115363cd476e831b15ee2c842a48f1c9e73158419e8f3788ba07943214f358d9a1e8c3d2863f09f63cce0c385d49e63198c3368af715c62c8c58f8f2f8a92369a4d1cb2513462c9a795cea307ea0da41108f2a9e5b369c57849a39652268c54d4f2b9a8e3b6a794c6171e4f124c6e04f258cda1902791c66315d13c7e1c1878e93473b744d18b089e370da45d349a38636268c5664a3182820344415883e934728c44d18f0116423a8c4b78d431e3a1d9478f8f1a9e430fd41af4f1f8e02193c2498ae29e3b3c6478dc76f163d3c6630b8701114a3c5e4b687b29e2b219c3f6861d04f13c4e23d845a9e23300c7514ee79dce2c72785c2f30e793b9e1c68f0b1dcd3c3e1fc83f717253c364dd8a491e022d42785cedd1612155459489a113d6268c53f8a3115362c9c0f8831b159a3c0459086111d4625bc43e88891152153c2a883f506d20d741af8db3067a086407a83b301a21fd44164b8f971e0be2784c3211de93c1e41588129e0b14ec25a4f03812e024c3054f019df217442e78eff96fa30643d24dff946237fa77ec90d0afe113c302449b88e6003445a444f889e14142af855d018a12b4270849a9df70c6c4524ee7964a1db455a8a9b1dce2bda77cc7a30f4e0f745be4ee79dce2c7224dc473115a22dc3f6861b09353bde418881e9deb22944b64ef3977e116c27e84fb0f453bc635087a29dd71854309860f0076157468e846d018a3baa777c1bf1ddb1fe44254eeb89363ba600688bc9dcf3b745948b1b14fe2c241b4854903e228bc4f589a11dc63b964b68ea29dc70c6c6048c5d114a0cf46d986130c2a033406283b10fda203c770c5b108de157276fc845037d3b765948b1b0bbe2c2276dc32106b93b6613f869a9daf0a346414ed58a7214cc5c94ed38b0203d45344ed196222c4c58786f30d153b3e07283d706913b3607a85849d9715ac22b85aa9d93069c0e24ec78dce01a423e86449d8b0b9c17581e29d870a3473f86989d8339fc34b4ebf8116148434f8977051d3af6292852108b53aee5358a671c1a296a75cc1b102093ade7518a5699eb185c67a4eb59d462ab2756cead1d672d543558b429d631bcc3444eaf835a055a756cb551d4a2d0a755cdf51d531aac3164ea7928623e4752c6110c5928265048b4f0d562cf2751c3f50f6d3a7e5388b37151e2bcc29d804709693a3e1fa83929b032d0c5478d8116993976294872d1c9f021c2fe4e4b810a02042fe4d838e8a1d2c34b4bc38362041a506cbc3165d013e04c804e94131a943598b3a940b006c171828f00be0052500c571030a15b24eacd830b8a27524fec313057627e6157869893eb115c23b89e093a3006c4e849f1876a1acc4ec89ed98ea1e5a4f4c06502ad27962bd836093c31a5c4bb86ee93bb19144b5c1df12d527660f88be693ab16742e4897700d1274606e89cd86960d2415e820e9393063c40d49c788f626fe269845a92ef1a5c15a869e92d70ac4106495f96d211f426a869692b307bc5ec49578c122f5c39f4021936e00824aac99f12ad254e4cd895492a3264c4a9494f937e25424a6c9a7129d252e4dd894c9293270c4a549439366252249bc997128524464c58936921f260c4884903935e243a47cc9ab120523964c388f891c7263c47248e19346238a46fc97f11c1228e4be88de807b00b401e43158046228a046c2db0629013e016804e809b00b4026402581220092024c0910091009601a8024809300d402440198032023200bc0170119005600a808c80432804010495793d200824aac9e50041254e4ee802092a32824010494f93e200824a6ca050041252e5068020929327f4010494393c2008249bc9d5004124464e68020921f27e4010490393ea008247cc9d1004123964ec802091c727b401048e19392008246fc9c70041020e041802081030204010404380860082020c041004100f601e8020914725dc0104085810a008201fc03f0041016e451805a801b228c0064079920601e2469c90311a5205649b88148ff324dc3fc47f5926e1fd2468c93711a1210e4a988428fe7254c3f9485592a62152418c953106120ae4a9882a901b254c406462192b21882428c95910a123364ac88cc90d32564434484f92ae213a433c95710cd21664ab885891532554454481992aa2062452c95f1291114e4af84529043257c410489592be2252411c96b104502c645280b09133229444c4839914a20e2413c90f104d05ce487817291bb243c47c41db9286076a3b5c9510ed522ae4a7876a9153252c3b548a7929a1daa310c9110c41154e471855290a3237c2a9484f91ba154a426c8e50aa5210e470855288a722a422948279156114a411c8a708a5076e42881da904321340ed4819909e076a0b9c84302e502c641380b080f3208c03c4815904201e202dc81900b5204e409805a8ff3205402d400d8ff200323fac7f500191fce3f9800c87ff1bdc1ff4ddd8d6637726f7c60f1bdd2eee01b8bba976b00e45da4c078136301a70ac0431c2932e63ef8cb88fd700a43f54c578de6329a5e9c61718ad03ee01b80fa85f3025417c42fb812a0bea0dfc093037d034601380d085ef025417b41f5805207d20fbc02903ed08a601c8228893300ec24c449d8076127224dc03b093511ce01584728a7b00ac5e94471805611c223ac02b08e9) (q (ReplayFast.packedGroup 6 0x1ffc1f187a69f473ebc7d186e31736104a7d1cfaf0826173463b8fa29f6b07c40f28ad11eb219027d9c6f715a53ec63b88b129f571b3436b8fa595aa349c56b4f5995a23d5c33686f715ad3c560f8802906363d6478a83f90bca3eaa7accd591f1e177c7ac4d599f5e3e9451c8d590d9a291437a8a409f5f26ac36686d713661bd44db4fa5996632dc65c8fa396fa2cf437a8b3a9eb325bc62f87a31f1e16bc2a4857f00763bf278acf590bb6178c2ef8f149eb307c45688f590d9a1b5c7d0cad50dea2b5a7acc1f115a207947ac864080e318a403885e51f5e2dd418d896f12e2376443e8db517f23c3479f8db3075e1e9c3d287ff0b9a3e747d18fa51f413e8e4b7887d1b660ebc3d286a10f4e1ffc6ec8f9d0b9a0c6c79f8f0d17f225c46da896d0c5e18447d8897912fa3e8a7d8c6a119722df45a789fb147e3e7a7d7cb750c5207b40f8802900e2177c2f185e50bb60c6c4b7896d12e221f444a8db51e1a3c547c78fa519663e843ff87a7075e169c09b8a1d072932ce2e68cb29f4b1a844bc897d13561b5c7cf89b69f1f1e943d183db0ffe3eb45cd4f1592de21f4786896d112a37640f681e700520c6c78a83f71326288450f89db103e2dbc2098f9d0f4a0ebc19d80c51f1e3e643f94f1592de376478a899314423e742094f1592de21f4786896d112a222418d87a5075e0cec1ca80c50196050441f883101f60d7a038c62906361ecc4b7896d1bb221f45fc8f3f1f4a01ac0388f151b660ebc3d387a50b5e1ffc3508f9d1f463bf47d48cb71f5b1dc44cf4fa98ee22c327d1c62f0eca3b8a78ac3f90f6601cc038806b12de21f479f8f0d06362fe44b9890d12da22540f38fab1f523e8c3d383af06760e541c980c5031a181c2d88559101e3c544544fa383e21ecc4b9890d0b5e1ffc7d68fa3196d3eb64d58cb9167a35345734fa987f23ea27d5c1e703e201c4035896f10fa3cfc786831b17f225cc486896d112a37645108ad11f523e7436686d70f4e2b5456b83af1f320cec1ca80c5031a1fcc40985b10a7218227d4c96d112a25bc444831b0f4a0ebc1ca8fa7832a0d7a7d2c3f50c521ecc4b7896d112a21f4786831b17f23e941d78db306760e540f881e7018a032c0a0883f108220ec42281bf1f520f6c1ee8fa7138a1ffc51c87f30f463e643668a409f4f07c44b7887d1e1a0c6c5fc89711b6a3eac0f881e512de21f4786831b17f200cc4be89ab0ff216c47d386449f573e845cd87a29f5325cc4868a1f0ff216c43034fa58c521ecc4b7887d1e1a0c6c5fc8dd90f4e1e942d787ff0b9a3e747d3833d01961a844b9890d12de37647d2863508de3c0c77786069f4f25bc43e8f0d06362fe40f88fa592e624344b88db51f4226ac7d1c6d7136e35344cb4fa18d4231dc65b89f3146e2cf47cfc7370e6a0bcc76a4f9d8d4217344c98b9b16fa1b8c56a8ad10c2207c43174f9b847a3b6a7ccc54b0c3a22a2314c6290bbe3e5e3b88a7c9f2b0a0c34c46298c5229dc4c38a1519722a2437a8f949d1f15242c046298f6625c46da896d112a261c50a831b0c520a641d88b9b0f463a3c350829b04de1cdc54386c7151118a63d98973121a261c50a86290b6a29dc65c8a891a9a29e2649c549115118a64c38a150c5229dc65b8cb915062a246498f959c3a2a1a314c6290f653c3618d83b3019a0cea314c9711b6a25bc18d8a7711d6273c4c38985142a284c65b8cb915062a240f58f81101e204c7ae88a90c26184431487f3150e031477c85af0ac525d64d189751e1a2d727c9c019002a01027c8c33b02c20e527c7c83d10d209e41cc8f8d814a05027c5c6c51f053e2636886449f0f14d47c2c047096d3e0e33086409e1b2d7c7868b029f031ad429c87349eab07c43078cb50e1a3d527bfc1bf0c113c362e38dcd1516292456c8f0d082632dc65c85db167e2d5c0f88c929efb1b344a04f7983e218d24bac9a312ea2d847bc85df1ef71dc458b4f79951a3dde7958eff8ede2d2a4bac38d12ea294469b8b0692eb25d453d8eff1eeb177c3b88af49ee70b4c3f844138f4e104c3d14eff933628a477f8afb196e2b22518c0a514613bfe4cd8a2903e22b2465c8b0119262bfc70ecef90b96173477f497586360e3469b877112e934de2e387a70f460b046e68e1d1a6e1b34370806902f2060c2d585731ee314844a049758b8e1e9c3d182c1075e0e3402e8a2d1af60f8c2d38a1d026e319c4ba83949a6f171c3d387a30582373470e8d37030601a45df85ab016a3aba69bc2c10b8e37342b984fd090201a422b8d369edf1bd45ba4975913225d27b6c6630cda2cb437b8b309ed707c47714f698b6a16c45c84f3f86363cfa7b3c33d1ecb1d942ad86309ec71bdc5ba4ceb83ce07b46754f6186de30460658c1117153d7e33186429ebb152c2a687ec9eb716c47a24f599e563d5e568866315a53d563188b6f09d22e426dbc6a30a7636da7a9c53b0dea1cd27a8ca3b13ee2e4a7a7c1f11ab7245462e86311ab60cf24d1c9a316493d363808b749e97087c10d8b709e9311747a3c58f0ad93d1629a86049e87190c31f82bf04193d0665f85429e7f0ec40f6833893471dc44d14f3d87062b7279dcbb712e22dd279acb4f0a762baa78ec8cb101d3b9e331866d1e4614ec5a349a39dce268c78e8b269dfb15244b7897311d6317c77e88a89e3b2c945948f1d1611) (ReplayFast.packedGroup 6 0x3dd43db896f12da21f44448c2f112a0d7c6c98395032a16dc7ec4ff79ce631d47344f738bc6179418d83b51fea25844ad887d1126300c19d839507261ed405e8f729feb178c2f2831b076a364c3cb85b717fa2e4440b8b6f12663fd43da896f12da21f444a8fd907293fd618d83b50e120b4c37f83930d82225c43e89d897fb0c6c5fe4f079e0e03427f9c965121a181a7a2c5b71e893fc605d833e9fdf2dac3cb4fed814615442c04fe597223f945b74feb8e022d227f4c84716de06fc7f3c52f0c153f962f186290a123f8e2db8eef0c153f8634182789fbf132c2a14fdd9b663cfc0f38b849fb711ec2b64fd986363cfc19d87f9014a3f5e42081409f9f001c0058552934701c44d18b37151e0da47e74fd38322181a7e7c5b31b26258443e88eb149e282c4e0831b076a36cc7868f3f06762d7c0f380c50ee22c642a48d2d115211243f6880f1f9311a457949a3863601c41da83f5134626945198b331f9201cc3b88b0b0a9217a47e987b69f932ccc5408fcf06d228cc4d2831b076a3f547e487b49fab0c6c1da86ff0e1a0b4c5988b2d0726199c44b889910fa259c6d989d90f2e07946ca8b2a9f9f3f3c5404fd392de25b44548c2f112a364c3cb83930b7616f434181d90542205c43782789f9f27bc4d28a3306d23f3a7e8c31b12c2256c43e88a911260e541c981d90d0e09e402b81ed0282031419f4fcf86360ed47e68c531f9325bc4b6887d185e22547868f3f1b260e542dd8fc91076203a7e6c31b076a205440d88411f9a364c3cb85bb0b7a203c5fecf3f05422ff443c4fcd863625844ad887d11263f241ca49a386360ed42d98d9312b6224c601839507261ed43db82d31f8e16cc6c9895b18061edc2f185e50f6a0ed418d889307260b4c1ca8965121a258443e88eb19363efc4d18a13139e20545b788410282033419f855f039e3e724d1c36913453f2e066833e934723ac7df87b70bca1ed41698c6710fa36cc7868f3f03ce1dc44d14fc78bc617947e38a8a9f930c6c786833b018a05027e3c5b31b26258443e88eb06360ed464d8a03148e2dbc41e8fbf0282033419f855f03ce3e727dfc54d018a157a7dccbb7114d31362f38c4c995f179c6578c809f371afc35e8b849347279c515898b848218a62f186288483206c7df8b6e80e3268c0388aab15522a745398aa707ea3e6c5498a191316325c65c8e1d0d422a9455186f50f6a25bc4b88dd91b6a09047dc4f9b9f8a1edc4b789711bb222246da8a931432262c64b8cb91c3a3ee43508aa515461bd47cd87369f8b177c7e1c77115313f063d387a50dc62e6a7dfc80f08c61fba7dec6150c261fba7dcca19131632dc54f8c971c3a1a8468c8aa28ab7177c747407193460e340388b35146a156c69b8af88ab72a042ad8ace9f6f1c04597455b946a269c18d8cb7165607c45998c971c3a1a8459786110c5e244c4a385490ee22c2a038c0710ab62d827d5cf6917163e762a5854d0fdd3dee0cc81bd0c0205042a68f609913220441b8c1710fe26045d580cb008e11b47de86038c0632227bbc1e1051d343643c8c0312eb319c7bd455b951a2d743b88b170bbe3dda038c97500e2268a012c025049101c6038855a9967152458c455b96be1dc458c85490636156c56e47a991de34722adca8f14a2270c65b8cb3192e2d0c3508b7d03e22d5430889471a1901c60388a8b06d201c47ce8a8b07ea156a136c26d0731156e7db8fb90f6e1ed463385db0bc617943d48fab0ab621fc5d58881182e2bbc7dec46d0aba1d945ed455b948e280c18d833d018a032c2ad88871ded3dae16682d70489156e7d58a47140629244dd89b9122a156c7b547a9948e280c4dc831b0b5e16d42d885a7026e1ea443c8893072a0e6c1d882d317251ea62d78a47140626e479f8db31ed20ebc5b787a90e121bfc5a886c716ad3ee67d58a47140629244dd89b9063625bc4b68dd910fa3dac2ad833c9f6f07c47d54fb1889222927d5c9bb149232dc59f455b8eca156c31986a1192d3e8e2b28f5d08de203a7d0c81b16de203c7b4846f0ac93e760388ad888c7152c231855c9f1f0c6c5018a471f1e21e45c0889306be3bdc05583949f1f0c6c786833b018a280c5238ef71f1e221a77bc35f1cde3bdc07d4f8f912a0e547b983929e2b157422e86448c53142430240718c520da40384ee3818a1582707c9071a993566256860a80e318a40388f151c1e35642ef8f8f1a223eb46598cb916fa3ec437a8771162135667ce8d591dc61ffc50e87a70f6e0ebc4b7887d1b653b8e7ce8ea30d4232cc18d896f12da25cc6ec887d121a2fe431787650c223c0c771897916fa27ea7cec7a5075e36cc78888789c1f18a40388f1506360e347db8fa30bb61ec47078f9d112e3e843d383af072a04dc2d34fa18b9a3e82707c38d0de20c6c3d287a3075e383c2e68db307c621e415c82b311260e5409b8fab0de22b5c37a869915a93eae3af85430a2e16b27d1c38d1f6e18a478a8fa31f3a25bc7d085cd1f723eac5684fb98f4e0ebc6d9887f17563ee27ddc46d0c693ee635086351f6b11b45634fa1932631dc5be8fa09f3b376443e8db3075e3e743d34fa3871a1e941d78db310f2300c75a4f1583ca07c478a8d590f4a1e8c1ed87ff173600cc4d586471bfa198c4db86f7135d3c5678a81f1071a3a8c2ed8fb71f463ed27dbc05d00be)))) (q (q (ReplayFast.packedGroup 6 0x1e5c150839291b329541fa832118de1dbc550822106ca03e446c4c6f87062a4a46cc5b71312285c2dc880f10ce20ec5c888d9108e0fd419089d30f1e1dbc550822106ca33d405581bf072a0e6c30587931e1601dc63790070a7d3c2e5b782790e162282637cc6f154a14ec37f8f0a98df19b43338a9f1542124c3868c6ea00f1bfc7cf500387f20fdc5b74ffd985e1e643ca83b707723f147fe877115320fd4190836d17513ff650b89890ee22a643b7832107ea2a84110836501f23f563038605037e13947764edf800a2aac76f8fa69f9b1afc4ac4f2186423c8276fcedf1d453e9e0028aa69b0b1edc1fb83f90f321e543028629076e13945c9453594e636141b68aa7153a16cc50b89891f4e25bc4b6897311d6317c617890d0f321e541db83b90ee22a642ef85490a693e9e54e83f51f4e2a9a7e1c4ed0a85361654e8aa707ea36144ad8c031f4f319c7e14d85953a29cc55383f50b66285c4e989890f321e541db83b91b0a3e9c3db896f12e623ac444890d0c0e1814272880f06420d7c76d810b04323d742af4a199432005400c801712213e9e5538edf9f8a2a726c2c5b30f320ee41db879507ea285c4c487711532177c2a48c6712de25cc4758c5f121a14d669685810c0e13a43fc884b031e06fa002c0051652001453f83690a69268e2d98af68a6b001453f80051636001403883f5164a14d44d1895b1806319c5fec7711611268e2aa80748c073c0c31486071036059c76f453586360ed429a89a113d628bc57b85b31b26256c4498c0307261ed43db8c5305a617947e6453595ee0c6c1da85b31b26258443e8bf91b663c3479f833b03ce03142d98d9312ca24344ad8c0312c223ac1fb83f913d628bc4c54005800a2a3c1b489a3000a2a3c52789c1166e0c6c03883b50c063e4429a887911062e044498967072a0e4c6c98797054216dc3fc884106be02ae0ca80ab028114d65838b5f1f22293c4e0831b076a36cc19d89d91686209c4b0895b1112374c449839517fa14d47d38fd897fb0294068882910760d7c0ca8140904f0ed418d833b01763e445278a0b1382364c3cb85af0b6e37ec2b785731632164c22e8a7115e602f40238fdd0a9e122c5fe8f3f102e21bc6d981e706360e541c98fd900e606647f08dd68c07268c0028b07151e2cdc18d8071076a2d7c301896112b621f44448dd3112636cc19d89d901762d0c6c28a710a6a3fdc18d887d067629c405e8a8f1b66079c79f8a4f1416270441388171fba0e6443782d104f21874454854f1be31dc458c4535817607945838df118d62bcc02385351f0e117425b4f87896a124c7af8b4c9be315c422e8f8715e536165478593009e2b741c1876f02622d340768d848c072c1c5478b5f076a364c73987970b6e1a84342887f1102218c4c08bb7106e180c35886bb0d7e2d545ad8b430cda19043b8896b16321a6457986f10e222d342498df08c0716bc5838a4f141627045c88fd514e2180c6358af3008e3ff480182d50596092a801cb6f1fff14bc24784b49ffb066c0c88114896314bc24784b08c0716bc2b7856d0176117457980470c053f565278a0b0b2615b422e8af307e61dc458c83f116de123c29784ae8d0b16bc5278a0b13820c6c6d98f3f0676079c40b80bb10de37ec2b785731632164c22e8a7115e602f40238fdd0a9e122c342882707322ff644b8dd318be12c42ff857e904f065c7ec468585a209e47f08685104e22aa002c9a300e2001454083f506d21fc651989a513de0c6c1da8b3317fa25844ad887d1126300c19d83950f6a1edc6298161014a3f540cc87f097fb0c6c1da8d930f2e13ac5fe8ecb02ca05bc1ca833b10fa225a765c5bf0ff223fa43dc1ed1e7e0a9c43d824c800b268c18d8071076a0fd40028a7b20063ffc3db896f12da21f461788951b260e541c985af026e09ac5458ecb06d6294a765c5930ade15b43b787711d9602ec06b85a70b5623947fe833ea00b005c4725003930a284c18d83b51f223ffc3db896f12da21f461788951b660cec6c9839507260a740e780a50b6e204c40b87f910aa21bc42081f7028233a4800c07304f13ffe2ef8a7d0ee22a2a002c36900093ff629081e50bfa078c04382369ff70cfc05280d09857005c4a5400586360ed47c88ff900ea25844ad887d1126300c5fc8db31e7e0cec1ca839318ce1ed43db81e7014a0b4c2f28141107e2104415886d01a209e434388a9108600147fa8f7280eb3e4418d83b51b261e5c2db8bfd00061edc4b7896d12e620d443e8895121a2fe46d9833b072a0e4c0f380a51e062e44409881700e9000e18d85df1856000c7fac771145530ae1a88c2b17f1000e2f283b50f2e2ff46c985b71f220c6c7fa87f9000600dc420835f0282221c44a83949f230c6c1da8f909ff30c6c1da8ff912c2256c43e889318062fe46d98f3f06760e541c98c670f6a1edc0f380a505a617940a0883f108220ac43680d104f21a1c4548843000a291c7b94ff986360ed46c987970b6e2ff45238ff91ff501d67ec88d9105621bc03a4ff993723fe27fdc7b712de25b44b9883510fa22544868bf91b660cec1ca83931722203c3fc81e7014a3f6446c8867105a01d60398075032a063406882790d4a182c08a80470a7d3fe65018ff49eeb0da418d83b51eea3e46739896112b621f44498f909eeb289c4cc831b076a) (q (ReplayFast.packedGroup 6 0x117a25dc7dd0fb612ec5fc8ad71592155c6774f0b86d20d7a677c3f506d2276c50f899112e624344b88db512da22544b7888910fa0c6c79f8f0d19de2b1c29d8d4d0c161cf439a85af1ed20bcc3508fe90f5606341d7839499df276c50f89910dfa1bfc6778ac70a763e3c3054cef96de20547b4884b1e152fe675185578bbe1dc456544bb86360dbc56b84bb12de25c44b988eb10fa36d44868f3f03da2fe45648a1f13b6032c19e81e71f56155c2f285e316de1bfc1798ac710f714ec39e455781960dbc43e8bf913b6287c475833d1cca11740f88ad103ca0cec1d78557171616bc3218cd31eae3c6456a44bb86de0c6c25d87b718ce1ed462985e50dfe1bd437b887b10fa374c79f81ed17f22b2450f89db158e206c4078ed519dd21ee44b8ac91322287c4ed8ac70ff62dbc023853b117a002443f898108bf3e1425a845f09390026065836f06363c3479f8009067912ee1fc83f71592264450f89db158e14ec43d85e30f62400c7be853b01960dbc484893f0e7a0bd47b4860d037a12ec5c888c119dd21ee29d804706de1ecc37e900310f63df643e8dd31dfe33be2348f8490f714ec484893f1a9a3da417a887b0e7d25d64ba8cef164d3bfe1b781ed1e7e2e426a0c60f115133be00280710fba2b32645c1bb172525d6038831b07ea322c4ba896f11120da41ae82211dfd322e1fa8071063600143ee87db0b8e3fe43da896f12e225cc43e88891b6a243456b8c8b14b2164c2b780bb06d20d7419e833b047a0ebc67787369917287c4c8855506360e341b781ed1e7e322c2c68acb158e177c29d8d4d1a821cd2645c36f0212171c2b7856d191602ec76f833d067616ac0f883af0a422b447be87aa9ffb3abc2d54ff9800a01c43ed87dd15ae1bdc7e3c76f15a53d867b085a480e301c454583691f8d3f56362863e9f8f2ccc1da831b1faa0fd458185b31b26256c4498c03072a0e4c3da8fc70f6d3f565998fd515153f1e1698fc69fab0fd47c8855507ea3fe2038cb3315160da40384fa78c8a3dfe4b5869c81df25ac3204071800a01c40778a8b16ba2c0c4b78f7f148e280c4dc82418bc6179443e8f0d1e7e2224475831b07ea0d7410c821d16de3da47df82408aaf33ac2ab85390c093dfe5458b0315b21f7c5ab896f10fa3c3418d8f7f16062a2c4b7887d1e1a3cfc52389b912e62434444831b15de353429d8f690c16211c0df83f91f1f063c1af4f7f948e280c4dc89711b6a25bc43e88eb01960cf40f281f1167e399422e86450d421b345778f5316a139962b285610b6233aa077c07112de374c18d8005071a03bc2ed8a8b16ba2c941fa85c715b239942d387df02123b7c5ab857308ba2bbc795c53b1f093bde5a88611167d262e3038605031e06fc29c8eec81df2d742aa807112de222418d8005151626e45018a471efe2b643ef8b5707ea0da4795835f06ba2d2410e80ef0eee2c52077c96f10fa0da479f8973121a25c46da80f901de3e3c4c586fd1ded3e8629d8d4d02d6182a7c7cf9f1faa350627585c281df25cc486896f10fa0c6c1d980ef1a820cea7bfc00500e2291c50189b9151615544b9890d12de374c444887d06360dbc0f68f3f15b21f7c5ab83f506be0d74078821d1daa2bbc3028f8509ce170a7bdc5370d4e1cd2038c0711d453d860d685aa9e173b547bf4f05837e3bde40a884a9dbf05dc05a80e680e301c400285db16ba2c944dd8a490b8e16942d383f50f6a2b643ef8b570dea2d4426584d318321eac6698b7d090205dc2b94e65964a177c58a85db14da0da42c78c8b10f22e041ae877704422d2201ac03b006a3c144ef4c8b8b8e37342b6856f0b4e169405d8177016a055c22b84ef0676022403d83af09ae2df43d540ef8636322a038cb33164a001407780711d45334e36687aa99170ecc732498b837e3b54305407180e22a2a46ccf6916dd01c646c8b03148e0dbc2f185e50bb616bc18d8b5d1372280c2d3813700e21ed456c87df16ae1bfc5b78f690762322c79f48d99606291c2ef85e30bca2d744dc8a0307ea0da45ba8f8f07622b647b487df16de1bfc5ab40ef800a3a8c54588d916060dbc2f185e50636032c08b8b5d1372280c1fa80ef16e923665818a470bbe178c2f2831b16ba26e450183f506d22dd47c783b307622b643ef8b570dfe206c76a8845037e1886306890911d622247df8ef68a6b00dc01c836484db1b3432241ed86360ecc66940ef95b21f7c5ab86ff01de23ac43e8fbf1e7e3c3419e81e7048103be2ed836f0196045c4dc89bb1492280c44b85e50bc62dbc0f686f106361bdc37a8b5104da05741d98b7d01de0e4a136cb5114060dbc065811716de20f4484889713720c6c76a860d00120cf47bd88810736305c1358fa10d321b3459f400990d220f418d81f103ce09e47ce8fab0736239c0a089470012188208bc097012602443068117106a24220f6c31b05320ec40f68b9b1ec2169c7ce813704d912ee18d8c0918ba3efc79f833d03ce262a077c26b0d3101c63d88b74800b00140388aab0a6a2a5c50b89d313122a745398fa71dbe25bc4b6897112e622246a18c2f112a24b46da890d1ffa16dc2dc8fc506420fd46378b91101e20ec43388d906da0d7c76d80f101de02ac10c821d072a0e6c3f68b6f0f2609e430e870709761a2246cc32107ea31bc52a85930ee2236454c4c6f876e) (ReplayFast.packedGroup 6 0x2d7c1da8b3703b221fc43c8881110626044498837121a259c6c98e730f2e16bc59b85b3160e1a8452889c300ea29c42c989cf0ada035c070847b08fa252403482010ef6190203acb370b660ed4547831b0a6a31ac59b8af3151e011c0848add00ea1f843008b5b022a15f474f45358b5e2cdc2d98b070a6a1a165ad87e115b901d659b85b3160e1a842db85af149e270456e87e116b61aec35287f9102e212c437807514e2164c4e7856d01ae11ec57989490a76072c30581bf00e6064413c839280eb14d43c380750c7d14d603a856c83b32d7c59b8685160e16cc6c98965121a258418d83b5151e28c47868be7149e282c4e081d9104e2b7429a87e116b5209e475831b067603147868a4f141627042ae88a908923f247ee41d9951e16cc6c989611e1a3cfc1da831b12ca24344448a3115ba1f840ec8b5a8d0b332c547804f15ba2d7c5f381e5076a0c6c19d80bb15e6155459b87e116b614ec6e5859318d629c42f085dd008e1a146c989611ba601d47c34685863639a41da833b01762bcc5278a0b138216bc2db85731dfe01d45b788c117ee0bcc617894519f21a144134dcb966e273c2b88d9312c225946e9890d00ea183453881b7070604d2665ca8f19962b72677cff31b25332e5af87e116b62d7c1da831b067602ec5798b370a7615545278a0b13822fe42d785b70b72273c2c98c6b0ae629c403a80bd117e3f7465580ee939f16bc2b74985800600145b089850fba2b7222fc45f095d26160018b5e907b18140c9860c8fe314e427487348a6b079c6758f5d0a7221143068193037d0b4e09b839883b3293c4e0898b0c0e181429c87f9109606fc0c8835e81df122c436407588ba3cac57940718b1e15ba004c5c70add000e0028071000600243f08ace8013000c002807100122cd41da8a81146627bc18d8b3107ea01d457c81d90f6e314c3da80ef12b6224c1ca8199199503be37a8b2f0de20ed43cb86a10d662cac34c8f6d01dd076657c83b51466269418d896f12da21f461788951b261e5c1ca839318de16ec2de86a10d4a1acc1358b1b0ff2205c5978b2b108221bc5c4869d099630cc0f2833f018a15640a088a900e6045e0ec8fe080eb0da42aa87f080131f745674003863600243c883b50006284c4e7807514f616cc6c9896112b623ac4498c0307ea0e541c987b718a61ed40cc82d30bb62dbc41e8a7f026e29ec2d385ad09e217640ae8fbf028101d6001800900e200141fa807515121f8453b407580ea319c7cb407594fe261450983b5063625bc4b6887d185e22546c98e730f2e0e541c98c6f0b5e16dc35086a50d6604dc13588130ff2205c5438855108221bc34c85a70b56148c03a8141000e02940fb833e80eb062c03985fd04f237ec0e78ff0800700241da80710636001400183f500ea1f8456485b31b2625844ad88891126300c1ca87b718a61ed40cc8535143e332a03ac3b50636045c03a85e50bc6177c7ba85b31b2625844ad888918061ed429a8ff519970c6c4ad889307260b4c1ca896110fa3b5403c881516de21bc4208fd10a9a3e740a081e71f9501d61da831b0f6e25bc4b6897310fa30bc44a890d1daa364c7398797072a0e4c63780750b6e16cc4d186a104d6204c580882b0d4a1acc57f8afb17121a742658c3303ca3fea619c47f0c89045e1da831b18661edc08b85b3146231d663a8d92822f0dbc08b831b1fee26644f18f7298670dbc08b831b1fee0ed44b7896d10fa30bc44a8ed514622f9c79f8d930f2e0e541c98b0103ce16dc35288171fb221bc8004a3186de332a310cc750675045e51385b30196045a03aca270b6633ba001c009076a01c418d8555000618842f283f518660da47c8807512c2256c43e8893067628c41ca4c338aaa0dbc03a831b06de3fdc1da896110fa3b5450f89db1ee525d638584911b963202436c54f0afd000e0388009000a25d42ef85e5076a0c6c43683f506d2000c7c8896112b621f4444889306760d7c1ca80a501f630cc0554f0b85ea1aec39b4ed5804e00a419f4d0d8d721cd2436c5e50fc20ed418d836f1fee34341fa800312c2256c43e889306762f9c79f8395072602f40f38141108221b460187b50dfe1bd413c4e65812a1cf2686c31b06de3fdc4ff89b514860fd47b94cef812e024c3044bf99b26358c302497580e20024310cea312da30bc2aa83f506d201d225dc0971da9117e65588be84833c0c782860a801301c40028009151a1f7453b400980e200144ba84bb160a2b6c59387e116b226f45258a07001225bc22f83690481117e4b9890d12e236d44b6889512de317c44489bd1496281c18d845f14de0e0c3108af10a7635347ad873d0c1616d417982f517223fa41fc818f1e15188653789bd1496281c18d86f10dfa1bfc37a8b5307ea013c578853b1a9a3d6c30585b5036e3c140c7818d1d1e0e541cd8b17076209ac2c888170d3e04cc43784d301fe09e40e5894e8aaf15242bf445f92e236d44b7887d11d626f45258a0706360dbc06581ed067a07940f88e651682117432286430d42198c5788b4b0a761bdc39a40098fc22d644de8a4b140e0c6c75185e50bc6177c00483f506d22dd468686ff1e7e3c345b78ed51ed23c1431040098bbe178c2f287e116b226f45258a0707ea1ed437f86f50dee2dbc3fd88bd15e214ec22f88c118ba2254004445f808e))) (q (q (ReplayFast.packedGroup 6 0xd32287c50f2117111425e5089911e0d827e9c5e11fa5421e07c8580877f1fe444e83bea10b17dc2d2508382a6169a840c0130022003c4a5507f870604aa83cc02f006241e283ec3c9074941ee017803107b20d3283cc377069541de3b689baa0eb0f0c1d250738de6185c6a54e6b87f239aa838ce530e79138e27084e31a5936962f38da4a0df08bc18182eea0c725f44bc80230f620b646e890630c0d41b61458698a0d7004c008800f0b5e16cc6e68952a0d3171c2b95067985e18943ca506597b624da312cc09114a18942ae506383222e4a825c953006600bc825505d805a00c482e5061836606b41d4505f81da06dc095504ba09615ca82ec30f04d1416e7ae885303e9366e30782211db6221c445891510c626045db862d049612dc32886a105e214b46cd50598c2618543f64c8983e2322419e4c0f83e211b45ed833d0eca303a82bc089094d41562d989a693db27b419d50538b4e04dc7104d298a92032c6948d209a7f152469f505198c63532707c549002600440078ba508da26bc2ae86671812383c010504f88da07c46d6504d974a26aa825c5c711c1412649388dd1d993d2e74f8d4c81e7194c0798f4aa08f3efc0f981eb019a411623784671709410e4a3895a9f5f06dc30349b38026004400789ab1f5e198c36689031e5226ca820c6171b8140fe29085aaa07b25fc0098011001e03d41af888d11ba3a3c4a98d3711c140ee0d381c69a3307cc68c50398da21b3c0345037844218641b080f70fe540d61be903381c60d22818c5831b7e194a817c493008e194c648cc91096940b624a849716e140ae1ef83e100d12f763d287a307be0f845ee48018f4a1e8c3208187100140a64908652a04f34dc2e387a70f460f441e984fd00d134ee0a685aa87ff2bcc56e877116321dbc5a6849307fe117418c836707060e045388a8f01ea088402383611a7612ca812c9610f2d408e4b08dd90c5940862ee8ecc9e7b143425f43ff9e7a0ffa80dc0f514e10ffe3c28a7107fe1dc458c80f506321dbc5a68367203621e45c0836104422a3c80fc38115b940761d383ad05660fb280dc3190f060d9c19e81e50c862b745a1838103e22a3a7d5c3a705660eb21ffc0bb019615c458342cf8632183c65a822112262f845c0865106c20d740cd83fe83ab0b3c0ea82769cf30e9c1d582e51cf13a5e10486409b13245449e4cfd8c223eac6d44c019bb221f43178767067111c626e847097073eac31648b984121b4436783470696060c03448af946a005c00a894c913f07ac5c145ff87761afc3cb43598c2a0c74452404b8d66183c37b8cfd0f6a406c025864f1bde36244908d430056139c48a8c2f127e2f643cb8e650e6e05c4154881710ee227c17b8cb507ea0efa025c6f719fa1ed43d9860f0d6600ec6008511009624fc49e8dd91a8630bc5ec862d18f231a43ca84430bfe22e424c857906b117fe27381cd115e1fbc238854d06b30d64454404b8dee33f43d98511180200ec3da901b033e183c3598e650e6a206c3fd88d7117a3a5c3168bab12c61e5427185ff00953a5e288844309c212642ef804a99fb1bdc30786b312de25b44b88dd91a8630bc6da8bd90c5a31e46348cfd0f2a1e5c73287370552139c16481711ca9300637b860f0d6630043d9896f12e237646da8e970c5930062498c011456405e3b88a4698031bdc35990170e6a300480e501780761bdc30786b3127e24f449d8dd9185e300c5ec862d18f21e543cb87b5055211ac0b8901b1722405a80ec03b0dee183c35987350e6e14dc256862d12262eac60189630f6a1e543cb901b202e05c41528b90a0371bdc35982d5059631a46ba8736a0330dd464c41038352040a80bc511202b067c5b7501386be0b541b050118a9e122c2c1500f817a0c7c19d4c418ade15c40c38c40971b185c5c6500d8c7218ec280500b802e006401f50098a9e1fba6cec47d1b39401e186875ea003073c14e82789b4b1bf42478da49ff7074c0fb4ff998be160a7fbc2b90625259e3598734913322644b34ff5982e22aa7f9c54914f53fc622a84809fc315246904fd98c3e1fca6d4c1f11b51303e60785609fa31ecc69386f716893f2e66e8fc998fe349a7e2c3910f693eae5d588a69f2f36d439a4e65812e39927c8c3f71f0f1bfc3da4c398dc230e27bec46d19b93dd649e87349ee700ec01b858293131bd43da49858c2e229246dc05b11b501d618d83b31f9500160028075130a26243f08a929edb124c7abc64f0eca15fa4c4c98500ea2aac54e8fc513113cfe77f8a31101e16dc35c8794946316e450bc3b90f3126265188075154a26145558a9d14e62a5429d8f570f6e25bc4b6897112e6374c61788951b6a243477f8f6d0e7a1cd44c48a170d721acc79f82f30a76274c7d08d4d0c162e443c98fe9031a38827b6caa50dee1dbc5504c8b8a7635347a2860b0b72322a7abc07507ea2aaa79fc53b008e3e146a684b5088616e42d984751162204a795c9091ba23d144074eff876e3b5635d8796918b317c47588c51d1d33f663486b319fa2f6274fcd630f29372e1db879699971ac43cb4a3180ea001455489850fba2a4a4f8c2211db5273e30d821b0ca1261603a8aa6910315b4413c45709de1202342c5a70a6b3b7c2b94075800a000c547898506d201d20eccd630c1101d65478b5f00ea2d0c4f8868480eb) (ReplayFast.packedGroup 6 0x1e52059c133026a02cc08350c18bbe28d285fc5a51bfd42f6071856ea17729340258a44a1731b3c23c86970a4e116a85bc30f0eb542d61e783a4a1671a8c34449e58ed22792858cac51b9e2af2857c185197a007407450ad851a1a72852c34b068e060c85250ab868e42a61e583cd00d1429e1a583470c82190c0c184fd214b0b0403450a385161c9c34c50a185160e9417686989f0f0b2c7c3509f8f2a1e6435c83b9101d42761d383ad030e0acc03440f397c232ac7ab857f0b0a1c2c3b2854f0aa203ca7abcbe119563d5a84dc58d0ad9426627f818700d1425e1e887a4a12b1e9c3d183d318ed424e5be83e10f4d42462b9863d069933ce35e8cf2a11f3d1430286070a5e05a45c95081805600a431a493592fa0c8c3f946c180b624d4360503fa07e169a487ca11002e006400a890e9c1f0c64707507b8a7216c46e650778306039a835cbdd06ba0d7c11080f514cd2f7658789f1156521b6221886c801f003c5ee5027801e409a815c00f2055402e007900a9873003c61c5039801e40e273ec00f1cf93c060078f009173003c45c4801801e2002620c00f1881104e00784129f83003c7e04e1d801e387264bc00f192d3e4e0078f929d8f003c7634ef9801e3be2761c00f1d853b5e0078ed68107003c0414e4b801e392a760c00f1d81275600789d48103003c040403f801e00fa042c00f0109010600780408087003c0214c07801e301a461c00f118538460078e108dcf003c3734c83801e320a73fc00f1cfd382e0078e0a998f003c6634c77801e31da618c00f186132de0078cb69833003c60c4cb9801e32e25cdc00f17352f3e0078bce973b003c5ce4069801e01a25cbc00f172d2df60078b7c9733003c5cc42cf86d20b3a823d0471a39419627e8480a0c71bcc794505d82f2055a82ac2970585412e158828ea02b05f421d4fff82f605627d6c50720293dae00788df1ed62df27d1c349069a0dec1074f6b9ed625427cdc6f70a7638627b5c3e112960ddc3ee87a71ebf06141a44dcd8bbe181244fc46f08ce227a4accbd912b23732700c21f1ed619426e6c1e9170932260f5831d0679270e2a480cb138531d6339878e982b31d45f34c0f8e4641b24e1c46d182a269a4cdc047133526ee2f38c80936f012c01049b398be156a4d7c439086a1d543f149a783e2303c3b38bda933f1c043da461388c2184c318499b891a12ca4cbc5b31a59264e2a48582930f16944c1c5290d2d064e0c881930f6d25fe2d7879492fb0c942a688a492f325bc07a888906c523be1e7834c801f003c4c9460388160e922e0c58f0ae11646288864e80670bb420b40318516102c1d6402f8bce123c2bf402d8ff223fc2e04023826204d4009c1a3020d004606588ef19a1003e4bf800f0022004c011894f079226ec3ee87a7006238cc4889077138600cc017802d2122243c2b889a70b5e004c008800f130e266a016c9a7005a3eb2078c0cb191100b61e487dd0f4e16bc008800f002600c47198911005a260c2c9899b1366265a016c0130022003c301904a80470044007801312fe26ec83b89c30b22254c6e68011001e004c0188e33122238042c9890f06d6269c2c6899f0bbe03d44cb83190b5e1e0401688e5004624244b0896f1e8a18a43cc8c671a0a0eec8314023808e177c07a897d12f2008c41a88891ba6317c08980f106c2404c7ff8581202202a410c8b70805b00b40098011001e00c41c0906b04ca008410b89b71a9916462c889a69357124c73145918022003c009803112fe26ec71989110b22243c83b89c30b66261e84786038bbe348a2c8c987135600440078013006225fc4dd8e33122241dc4e1831912f2008c08489a70b663e6c2c88997133e15242ef8efd1cda319c1fd89af11ce2414301855e935f00cc0188cab199e3d7c4d74f9ba12226ea4dbc361170224124c3c011001e004c4dd89871236305c4cb846d134e16cc696908e930f00440078013006225fc4dd8e33122226dc4c18383132e11b47cd898720d60084359862d0eca41546f44f9b88da0c644be897900460da40f88bdb181e3de430a8613019a03147cd49b78022003c009803112fe26ec7198911063241dc4e1836b019626dc4d78fa311ca303c49b4fa381960dac18c897d12f2004c0088023001e0e04335905d00421acc4f683bd0776419419e81eb20aa1e544b088eb1f46157a832c87d12c241543ca49b7809626dc8328987070241ae339905ca0cb183c0098011001e07c4832503d8e0e206a76ac7df0f4922761dd8ed481e30ff4078835e87830f043fc889c92ff25fc840498f89162dc24bfd0771386003c008801320d6253c4d3907b12221f744c7832112fe238469b899b207a0dac4c18fad2126424281ec00f0022004c835894f0fba41dc4e189a712fe238469b899b131e0c8481e8fad2127177c2a489970066004c008800f00621dbc3c08643120626ac826c4931c1f183c6eb49b38bbe00cc0098011001e00c43d387a50b5e26cc3b78643209a240a4d9c5490bbe383c4d9503d8022003c009906b129e1f7483b89c3134e4244487908f131e0fd419085df20794246017802d001e0e0c3b8813502620704083508f8ee2255283cc5bb0f2941ae83b89c3131e0fd40098011001e269c83c891120d6364c4ad8c0318ce25543b889baa0f3004c008800f20f2252a846c34b0836)) (q (ReplayFast.packedGroup 6 0x64481409d80ba005c00a801912a1026e06b80b881330174630408f802e3e4a03fcb0516c2156c58b407d87921e9a02ec05d144901ee1fa8eda80c3177c24984af1eae22fa02eca21146a29246c3805d0d4228a404d8a45148214ec3b8897b145901765248a1d1472027c04e805d0cda1f843b1405d94921ffc522805d1482018451e8a4c80c31a9404c405d811e29246c3807b00c211fc03f807d1a621cb43ff8a1d147201fc3b8869912be35ec02e4a3d8fba1e8a50acc631b9901ee50a8d8714921ffc51a86a11452026c5228a410a761dbc03d8a3c942b023c6c38a4900fa01fc50a87e10fba291452680990d4a29445204a159b0e2924047807d00fe303450a8a5196d21dbc3964a15946a29246068a450a76023c22e876f147a285425784931a2128566c38a51148a22fc6018a14981b287451c809f013a30326f5c2210c2e40ba6abc3d91da9285651a8a411aae342451649c592821692047c08f149101ee30b8a450de601f403d807f14a21cd449e893b125a300c3448d2709724382047c08f1a2125ee52289c51469023e51a8a1d1472023c31f8a29148a14ec04d8a410d4225ec51e8773138b294437a8d791a1125ee0478a1d147228d431f86a11452026c5228a41047f14ec3798e3118ad023e50e8a391aae28b4524866d0ce2198c5228a15147a37ac2498a350a762714047897b0bbe1bdc7ab8905127622fc7d0860b0e7a1cd425a84af05e60bd42748047047e2e4432a8fe9176e06444b887b8a253196434c409b943a28e435086cd013537962c28bf118cd36e600d80e69453287451c86a10dae026a46cc6fb11b1026e5268099949228846f28377013229143f0876d013502666ab8a2d013228a451a85490b66287451c876f0eda28f452886f71b72449e8778d0496db16cc5b64de5813228a451a85b31bca292403f807d00f6286404c8a29146a16cc50e89c512f6355c51685490ede1db451e8a510632177c73088a91dfa192c6824ce1876a27b2508c0cb06d60cea46fc36b1aa1026650e8a391492284403e86711a62027404c8ce104ce237c11c51258bc63202891c0e322430de41a550c581c6166272fc3b50f2d37b61048ddb86e60d1a698c76f1491346e2ef8ecc9423292450a8d311422346a119c1dd046528462c68a2d146a28948628a11008e124c6ed8a450a76397c6f64ddb8c92376a88fc319213742244944ddb943a28e4336809f013a01f403f876d0efa447a698ca1d14722854890876f147a34c4522866d1bb61e3a7c2cbf11d9934c651a8a25218a284402387ff0a7637b46e98f85096a1174698909b145937b651a853b127e37b439a51218f061db48908a4514a2289451a876f0ee228f451686f71c71448650e8a39013e027403e807f0eda28843f0876f223f1d8c3b086c50e5d3c7e3f08f1ea18b164c51083832189434630790d0a23b0da40f88f79180a36ca88dc1df041d4466146869891eb302448a88f4859f1acc1675021892e408250eca49143a37aa88bc7d510c944563598794a22716cc35988f4a18f0c641b050bf88da16cc66450bb90f22e0476d4f118452216443882f680bb01742d34ef18c2a07343174e8d87921eaa6b7c70d1a671ed416a910e943b28745244d0186ea40ca50ec76f14393096788895a8137027404d807d00f634ca5f6cc2506c128765128a1d1452288451a8a3d17da1dc451685df092635bc2c98d01142134ce21e8d33087d340604e809b00fa01ec03f8785087a10fc6808ecd07de0f0c47d8a19111e36f618c8e8c9adf188c50e8a290ee21ebc03f807b0bfa1ffc03e80610ada120422b90be97db28843ee87e121752f8e6a287b891eb23d42ae4a1d9a3628745228a3514422f8c52687dd1b7a183c3ff8a251de2434a50ec07f00fa01ec5108be3149a2fb450c87dd143a36f43d7809d013635bc21e843f079210626b7c367218e0c646b7910e97c736f45108a3500fa01ec03f804b0b6629143f0911306ce0ddc1c0838314322854508831903e2431c6a88be3221d444e04e809b087a10fc1f783af222335b43da4dbd8c1e288451a809f013a1bc437b8dbd148a29343f0875f0d4243445124e618bbe15242d9857f1cc21e527f3c5e31fcd443e3078650a21b1aac3088ce90c5e442e1d781e5068d44264b78c5f1d1d36f637b8a450fb636f2883c7810ad9237e04e809904d20774133405f84d2099c0ee821280bb01ec02e805f00360a340ab405f80fa017c46f8155051d441622c84a6a2071b1c3d151018bbe2ea469e8ecc93eb11ec4fa50ff8036055a87ec7b70336160287dc89d172543e62de879888d316ec234855ca18b1dc486250f7976a194a87ac63f0c8a095c33d50f3924233b26dccdb9144943c637f8e8a989b32ac6018c4ca183080c1a64db98cc643046dc50ef92de25b44758c2f12321572876c0e90699141e28385150e6943ae26985a4837706ec30350e982aa0eaa873c6ab0c5d439635e879491b7236c29f4cc98d663322871c5b31bcf1a946f350e18bb642fa86fcbb712e23412793c5491e4d43762d98d96a1b705542d550d99a8633fa86bce0d0b6624f486acc2f1b2d434e29d846d0e6a362431650d18b66433e2368cc8a19b24346a650cb922a23ca864c3211f71431e04e8099042e088450a83810ce6099a862c09b013201ec05950c39806312a48cc45d1232) (ReplayFast.packedGroup 6 0xa9476551e7829a060c1d551e5829a1dc42d385f323c7005461549b7936e23e28f0c06909963b028efc6990d9239fc89ed0a9227906a61748416816f06a405b8106a3bb17246fd51db892615242578bf7115547663f783f387e20fcc5b751d7841247561b9834ea35b005c8d64d2997b63efc2b28d290ab9474e1ef86df0f49474681f89410b55473e2e38fc10f461b3461c81790306473681f85ab128215ca8e5c75f0eb20b6c157866f062147260349193232d0ca61948946a38f19940fe8bcca38b163c85e51c3840a0d3a8e0c0e30b8146fe1da8e5f11320e525fdcbfb237b1e9c1ee8c38a3770ed43eb51b98ae2280407351b78b5e15b28dac4d30d2d128e2518042a367243430551b19d9210ea8d7c2df0ebd46b600a8019129146ae42a8812a353134c8a451a7a20a0e928d2c019002a005c4aa51a389fe01a28d0c18501d1129628c84a4a33f082c852864498cb319430443c19a46354451c85b30b6a16c40f983c0a33b15246eb519b89fe1f748cd843b086e06041c18069056a25a41d4519b89fe0aec034817b074d46661c0843708720c240c08068a07b1c2481e4f298e023ca28cbc0df069146563aa874b0585464e1eb83d500d146462d385a5029a132c034518f911222a430c8d9ea31b0f4473d432787360e5c193832907720edc5c2518b87b20d1c3d2918990ca0afc27f86e89b771c046dd8cf4a30f1f74780518583f60d1a8c1c7a70f461b7481551819a9a2b828bfc71d002d45f61448016a2f70eac0d58158a2f30f1c1e28068a2ef1eac8bac3d322e70f4403451718f4e1e8c1e98c38a2df1f4c84a516d868e35741a64bc58c2233a43558bc4a2d7124c6eb516992da459e44a8e20a2cb0a041d250998e2a1c5c00a405d80ba426284ec05d2139429602e90a4a1570174855509580ba4252853c05d214d003e02e800ea04f0174813502b80ba40aa61cc05d187140e602e90389cfb017473e4f0180ba3c0245cc05d1171200602e880098830174620441380ba104a7e0c05d1f8134de02e8d369c3b017470e4c9780ba325a763c05d1d8d3be602e8ef89d8701747614ed780ba3b5a760c05d1d81005e02e8016802b017400a401980ba0062461c05d1185384602e8e108dcf01743734c8380ba320a73fc05d1cfd378602e8de0998f01746634c7780ba31da618c05d186132de02e8cb69833017460c4cb980ba32e25cdc05d17352f3e02e8bce809b0174026406980ba01a25cbc05d172d2df602e8b7c973301745cc42ad855a0efa7ffc3ab074a06ac7ff51638a9615345da516180ba17242e28068a2bf038c8aec1810add04ee409813b103d439e30890e6a2b7017481587a5057e0d32615c05d003230aa6fcc05d0bea17dc6fc4a4d8d5629328acc05d04123a5c32184fd2149455e5f08b8119da1d9c1b04d6184422cb25dccd6117720d7a854c05d2151455616082bf069d454e06f8375069145462d988c6a00b01745be86989d03017400c90049c0305ec6ce489b83663a02289c3690442183c0f88631122624745f08b81100a220c887865306ba0d84700824506720cf4289819b054a05b440d889aa29f1ee48a6cd45221d2f8e37b8be318d1452e2e285aaa2931a7434b82e7051d238e02e8017002a006447151478f921a5a8a2c2e5051d450e02e85cb0b9a40ac73e509380ba424c3d1514180ba1f7470e44e392de24242ef8d050b6639b44dd870d0c0a37443cc879516de138c1568b909ca32edc4b88e50a27f177c6d34c7587021f8463a4dbf8926315c28fcdbf0b0904f628f845909a9030e00f84cf052102c65c887ef018604f40584d9d8352367249ac1b3126923fe3088ce90d56231c384862f19e605c415487f9172223fc5b785e50b7d44f60a683aaa2771c0455149358356169a0ebc93506ba0d7c45280a303ae1fb289cc217221d44de0d780b8a26b1a84296875891b716cc2ef8ba50a9225bc4b6897311d6317c617890d1a5a34742bf87950f323734237816d092e1afc46d51338ec21d6c29686a11d3e18127e1c5171f8544c64b68b749b470fd41908da2a25f0fd41908364a25b03f4040512b800a2a42882c26b0d1543862368deea19f0fd485cc8a5216725b43dd504b9ad2231a817c2bd074940b6249900b8e0237ba754c6111d513fa624986ab1bdd3eb62368f93892637ba7bbc54912713d461908a909e0b13c426b4eeb8a923b5682187949d7f2ae40f88a749d5706bc2074daf80c617626cec0b702ad361e2368dae9af7017400a900a9a63183c31649a393462c6a694c54b03d62e1a68cc3e70b5a16940bd84fb0bb134462a48dd70ed6125c24a888f1b3d117e2a4849308da14ec22f8cce9a17017400b8019002a253a675d0d716753186175808f80ba023a227c765089d30362a48eea949308ec52440f186de03c2001c32b000528e618c8a3894a319fc755472b8d5a3462394c05d02ee01a22ebc72901161caa2e9c5d300ca175a4c5cf03131524d63b38934949b183c8674a498f5e001244fc029113d291601d902c94830cac0024a3d805233aa001c7af0005130626090b894730dac6944a3581263c12516c9ad1ea128a630890b2944b1b646ce4a218a523afa50ec6171a1511c604b8fac888b111423843ff8eda0ffa08bc2a1022d25ee1718f7692bf147c88247ff83be412a081c0b70205027e02e8017002a))))) (q (q (q (ReplayFast.packedGroup 6 0x480295acb43160e2d545798b6116b62cdc30890bea567124c8ce52b18bb62d7c3db896d185e2c0c59f8b5116ba454459952af8fbe1d7a956d05d0f55336e5af87b712de376459f8b5119b62d5a94cc08707ce4a642d54251816a0942955c3212553152483950e396062d7458a854921c54a9e3e28410a54b37d494f87b712de25b46ec8c2f2546282490f52a396822d4c66d8b58a54328243cb529f96862c1c5798b61169a3acc8688b36a53b012c5ab529b9d5a2d8294cc483090e00744f4529789ea121a947c4f50ebd4a36032806707d106a60d48935002e4a34949927b251d4a4e31d928aa51f4a340d48935002e102c8e8839f0f5625042d285db071a100416f82ed07de1174947876f25264a566fa92950ce64a5c5a08b6116a62d643db86a3241d4a5e5048add0f6e25bc6ec862d15a14a562898add0f6e4a0c4b78dd9249d4a4e3b7801f0ef64a4491b8676a5231d7c27a8480a51f4a340d48935002e4a2c20591d1073e1eac4a085a50bb64a3a946c1a9126a005c1728099251a18ec0f14dbf81ea36fa934cb5d24d22d5a942ca09250a2d02947c1e507de2d7c3db896f167e2d445ae8dd921cd4a3693d8087003e006c8e8815700ca1202945c2e925130a1c0f152878816103400b528596a61a8c5ac528395062ce459d9281933e49fe6a28dcea4fb1edc3da92290dee48aa93dc2ed05ca1a6293cc895192949de9228b5ea4eb244c60187b716bd49ce0d981ab0b5109460bb8156835302240d4808b04a21062938c66d0ce200145578ac515662aec55e8ab724462afa937caa115322a745558aa51ca24992936c005158549ae0028ac099ef2c645a68cf715e509460d4808b0112006c2fa8b7b0b4a40fc261815700c605e40ba829304a147be18d8c94a23b0ed488e4251803e120431d91ef0ee61db4128867aa4d32d245778b5124cf2c545998d7598ae35d4706526595422a645518c57152909460f187c104a6094421f840ea4c7185c328526196021524589525f95fe185c57e525d9ac22a028fed1fd1631496e60c87aaa4ab2acc2a48ab0a43f18b43ca9207a40e2bea8fbc7ab083e1e8a81ac5f50b5106a604581a9207e0e8c81a863b23df19bc33091eca06b47dc81f839f0f5606a400f83ef08ba47bc33986670902019c27790ad16f216942ed85ef243e079410a903524ae495492ccdf51bb2350c318924ca4af2bcc5478b5516c22d0c58c8b4d14e2124c528822101ea0db48ab8912a43f199c339808b243d406e80d925324ab25bc3db52539bb2350c927924ca0372c6480d90caa4a3022c0448416a49f37d48f8524d96762c3459c8ae72437124c50e51f18c62294455181f1150d432e5798b6116322d342498ead219616128f7d03f073e1eac0d483ef08ba47c48f78521215a2d7c90d86692489486e81f839f0f5647bc29090ad23e217bc5af83ef2436491e0f29246a4972d4459f8ea916b9486e90d8678a493108c210875ea48f2d4459f8b5d162a2ccc8738c7f18cd49165a88b3f16922d744cf8c7f14a1490690687b4a43b37d49208feb9fd62d42906cb3b0e022ce28fbc1a9003e47dc3368482a3ef06a4906866123ee48742f78778a43b06a4906801f08fe13bc330866f0c76022c90e85a8a48736ec5a452418f6a25bc6ec8631167d48fe04591eca3f30c443f2875e8353022c0d4903f07461dbc8fc863b247b19c48f651f983521dbc81f839f0f5647e422e91ef0bb617bc29090ad247148ee1108dbaa47348d4912523786f64612912caf1244a2d6291acdf51412402c9188fd112de37646a1862d16762c3459c8c5715cd48ce1bd8346a4632cdc5798b55169a3ab46c48e0ca01728245ad8b47169e2cf458992212015144e5a08a0714962d2c5468aa90632144a917cb61162e177c59a522da456012c904d209161948ae59685df161d0b3e5278a0b151e2d0c5a682cf155548a65ad8b130bbe2cc2913c493162148965b08b1716a62cd45a592239ca2315a820cb5b168e2d3c9108701208147f659b8af3160e2d342d98d3ea0c72d6c5a38dbb169d3aee1f791fd20c61edc4b7897118be36d42c080f514c63aec5345221968e124c576506395e62d6c5aa90631699487e2d5921d874647b2900cb5916c22c5c5a98b41166a1a8c3168c7f1a1137d66fa8b3b0c2e2ce28f6c23703c506a68fc808923da18ec900903f08fa0e8c1cf814d03c601a432e81a905860c2433d5201a3da18ec8fc92010bde148490d8778a1c7438c5ab521b8b5619741d181e2a1c72d4458190e31665480600f85a5098611fa8f6c01f23da480290ccb150bbe2cca90bc3090585480681f839f0f560e8c8fc83ef08ba42b42d285ef2401485632e81e2a4271edc907cc7f0c59480633a867d045a078c0f28b5d16ae483c5048ead240218d459d8ae71656484637a8e38a41f244c6018b5113122d7a906c01f0905482e3d587a307921f9a904c5df1655481e2d98b2aa40b0d1c1a6837901d1480e5ac8b6116a63f2c5a05201961a2c4c66e8b10a3f31db48fc51ff87ce16928fecb0b15ea2c4c8718b10a3f716a41cf87aaa3f347c431d91f7207e11f41d1839f029a1dcc33d81e300d2094416151f78bea007c23f84ef0b4947d64438a6d1b7a2c528f9c795159216cc56751f18bea47be2d2801f23db130c24051eb89ea11fa8f4c7370e6a1e5c3ca853702e2) (q (ReplayFast.packedGroup 6 0x46442d38085050a0e7c34c82c30e8e196439651458f96464414287c90d31355697581b31d2a1094962927b23fe06a497491450a5200646aa92f4a3ff1f2c8ff52cfa1520d32962ce95084a209c2d583a30d394a761678b5aa3ff06a42128e95175a43ac2028950a28b1a6c1d185aa9d2b24d4212927b083224d421281a90f9649ec2d38e9502ae018c8a286990f9210626aac66d1aa93a5674a80149d774ba475d847ea3f72cfc5af8b5d253a2d228fbcb3f154e18c448a91f49d77019c8a447c585da1a5a212c1a9084a18ec96791f725be3aec3d187ab07a20f4c1e4806909de47ec3e284169d7706a421291f707de3aec23d91d125da05543e5894b0cda198c33893029d7706a4212863b23ee4b7c96783ef08ba47fc33686630ce2013c97490db258a105c719930300324bb42d585db0bde2f0c4ae92fd24fa3124912896f11ce24143c187811a8604c49738ebb1b7e265c2d9918124c14c0e4a489430042239448192fba4b24be66a2899ea58b101496251ff8352109431d91f725be4b3c22e91ff25f24bb494b9277129611e42d583a3073e053403482c3061a438a97cd2ed0bde006497ac01512954bb65d692770b4947fe8ff92cf082d47fe20291fea5bf022c17282df1282436c2d58083073e053423c92dea52f005429090daa3ff102c6fc840b259e2eb493b92c4a3ef47fc8fb91ff259e109431d81a925da4bd423d847d252e10640418d5f0cc61dc49385297884a4bd423e847b25da47fc967863b03520fbc97c84190106357c94b85db16be1edc4b68c2f23772b045a88b5d16ae46ec5535297a5da4a5a97cc42525ea11f423d92ed23fe4b3c31d81a90cde1064041926b1abf464c6af5297a59e4a5c20c52f5a5da47fc96784250c760fbc20c808b12824bd433686630ce21dc42d5813704a2423497c52aba5564bea980cb531696373c54652ff8f3216cc57f87d716014bf65aa8b61160e2bcc5ad8b4d21ae2cda701c3691c054bee5628b55160e2d6c5478aab169a2c6418d92a8a5f34be4955d2fb25562a6297dc31900062af492a8abb14ea41cc55f52ab954a2a445518a9714e64aac55052f9958a2d8455592d125ef0c6c8df52f5a5da4b3c20c808b128247fc212863b0b56094484692f525ee4b665818b5125b22d7297bc66524d54bd6337926a9e5315247944deb96a22bbc5a48a8b162a37ac53652f3869e09442d552f196ae2ccc3528f52823b047413050b1957642c453a52ef8a8e14aa976d1ff084a06a4976847d23a21dcc3e487750eda1f2c3e085a51282145c93b814b00d2401c93452ed8f964bae2d292e989de115c23f4bdd97ba29f2973cb31165a2cbc92c8a80a5cb464c1a652e39fea34b28ffd1ff08214b865608aa706360e5296fc2c300d14b76559800315314b6e5aa8af316b62c645a684930a92185c3798dc0a5b32bbc5998b4921ae2d5a96bc0d901714b565af8b5115de2c545a4899f09264b4e6a28a1ca5a32d543528b5aa3ff1f2c8ff4dbf95fe2bd456f8afd14ba36fc58052cf8112250493952cd8c2e3bd44cf52cba4da4b1c965800315622af45578abb157e435c55b52cb954a2a8454a8a9d1546435c54b52c7800a2b128ffc5a70b4a06ac4a0808b081d10960d483ef08ba109449a91ff23a205541cf814d0f5649dc2d292c70802101490992a72473176c22e85fd1c9614a428d847700d21dbc3bd900724714a9e2ed92a6a427176c2f79212a58f47fc0d491d102aa49dc2d2839f0f5624d496384170066022c16f85fd0eee336c3b892c98fca1d7c33a52c788164b165bc809ca42746b400c9212a56f0fbc953c45d249549de4a08457010947fe8ff87ab0f46107c41392a70b4947fe212893523fe49dc20c9297126a106404585fd256e4b12918cb6124622d6a962c9350832022c2fe92c38eee19d275fcebf15214b0631a8ae716762cac7a98b3ca57f37646a1862d24994af655e8ab915662adc55f85df1f9544ee89d8aa0a5772cfc5a88b5d15de2c545a4902d8d5640b295ccd470f75484e68588f9128618443559212992b0c6c4498c94a5332d0c5b08b1915e63acc7c98b4ca4ef4ae48ff8425126a106404582ed05be4a642b49276a53324d494c52b9a3fe104294cd2990add4ade6fd929984a2474294bc08b13894a5650492a112c2376431a8b3ea4ef0fbc22e8cdb0ebe49243c3841f069249ac3349276a4eb2d4c3808b4aa3ff1f2c4f4501b95ce2cec59c8b0d1b7e2992746c3790691336e27a854293d3209c2d2442587ce49cc4f48cdb084a47ec3d187c51d1a1f7420b4e8d93d20f9c212901b1d1a47ec3d187c50fcd406e4f483e7084a47ec3d187c519b649cc3ef8416884b336c1f7845d24ea4a5421291ff0bb61dbc9524425835227a466d929524ea0e341f39273252e0fbc22e86730cce120c243804f0032019c2d585a50bde14a410785db0ef61d7c18884251c66492405b895d0a2604ac80d5295a4ea0fbc95891fea4eb0f9c9398b790032120a92cc2211719336e4f4838d07ce0fbc176840108160b7c2d585a5073e1eac94b845d0bb649d494c8cdb0ede4adc33b92950f6e48cc4b781e524b14ade5aa8b5b25362c645a68af312262f8462b4cdb9dee336a94cc5db0eee4a9293ac75f0ef61f92925d275249527a694c83e724e610641f38b790b56006400a89e9090948065a08b530c22) (ReplayFast.packedGroup 6 0x171c22e825f1166115c22a85c90ad6159c8b0930704b20fbc8fb83c5061a1ddc5af92a70b5a0e8c92382c2a3ef1f94990841684b300741f7840b080a1dd49248019038e041c3ab851b0ee616b433c8df507460e7c16181e504b2081409691f6a65b0a1434e51afa32a0b0c8d78747252714ac00c52498816103400c85f50e3a14aa459c25f035213ec2d783ef265a171c8b092491166415c9898665211a2d7c5ae8b5116922d5c38093311b2d162612f81a909f6022c949808302aa02e42c48d16a0af19bc24048b383524cb42e3924922c2097c82b933b0802100c33d877726823a4c45992f4a6832d7c5a88aef16ae2c545998b5d267f1bd43528e38a67b2c442ef8b2ea677415c92481a9265a458412f84fb262619ec3bb933b22530a14894533ba5f64c9e20b930783664c1a97dc08b010e4a4c2fe8d170105415e0d4932d2492458412f83ef262618ec3309057078a0c34161828516be2d4454592811691415e0d4932d0b8e4c4c33092490f961f94990877925f6415c20b53218116336c8d741038206162a97dc417035e06cc2c552dd96a22bbc5a48b57162a2d746cb8d7f18ad492612f840515b1490658b8aa91b7a29ba748c5f50e4a3a42846d27b050a1a6434e8d7b89a21cb23e2c69d074616b2212c1af1af510565af8b5115162d2497d8b5688232e6c1e88fc087cb30bc56a8d9715ad097e0d484fb0f8a18ec1f2927b04be10543e584250cc619c4619804f0ad6104420c81af034a1dc4846812d23eb00144d5cab714ea2b145488aaf15762acc52b82210bbe26aa20ac01f082a28840d98018884b097c1f2927b084a06cc20c4eaba5ba2c623e6c59d0d2e14a439647cb8ace32f2212c25f07ca1f1493d863b035216bc1f78cbd0ad6159c2e39161082247fc20c81af034a423493586650cde0c24253872d0fc6162c34c8aa7056610fc1bf91f5185e103c5ae425f87ca06a4212876d04bd10962ce87cd0d2d103e5608d93154d097e0d483e5082a1dd493d85af265a15ac2b385c722c210943b987cb04be1024459914709a24bd212fc3ef081e3aac99381a5025a097c09747cb87ca49ec0d485af07de19ec02787130d2e1a6426882af19b61d7c3ec9327070e3aac098442583520f9420a932d22c215ac3e284fb0ee6109433d841d0f924c82212c7c507ca18ec389869905660d3220ac01d09a610921f2c7c50c7606a427d83e5082a11ec3e5924924814ce63ee8cb6a49306cc99c86710cc619b42ec8185030e4b2c1a78377082149063e583e524821f2c3e2841507ca06cc0d485db0c7616bc1f785ef0032336c17282df24922e6c161879f235e4cce5af8aef16ae2ccc82887b6a4931f2c99d87c5249249ac3379308a49306a43e2841508f613ec1f285d9030e06140d985ef00320bb466d933b0f9618ec1a7841106e6492433d524183664902987cae116162c4458790d7162510561f281b30f9610543b89240882b1f2c1f281b324821f2c99d81a9265a171c2b587c507ca18ec27d85ef19b64c3c0d9866f2666105299dc7cb07ca06cc3bb92408f971f2c1f253399736104420c8cb71832109c17282c2a62b020c8f143e583524c541f24de78a92379a98ecaff263a2c1a99bcaa51b2e2a8a99acb0315822d4458a8b49154e1524696861706363fd2998c95b18061ed45af531d933e2bf220dc185030e0d321f2c7c50c7606a499685c90ad6159c1f293310836198c20891ff211a129c98e92708837171c2b584fb08364c3e33d930f082147fe04491fe883715ac31d866508354cce846926aa6630f940d4932d0ad61f1431d866f0cda106e935908d08210f96996841b0eea1db43b981a922c2171c2b587c50c7613ec33d83e5261f1074984cb5116ba2ccc5778b4916ae46ec712ce251c19499655980f514ad37ae9328aa497732d4c5788b171696315c5ac441da326475a1f2d30707de103c17282df05860f941a5836706f22b045a88b1515de2d245ab8a6d09260c8407a8bb8883706a43e2932d260e45842b585c90c7619bc330866d009e1dd4984852d19b61d5c0458517081e16b40ab8d9d00360a5c161841d083604ac6f55309a2c24cc4203930f26114cc6983840f05da0b7c3e0875ea65f1dd4254532d997a06a2995c1e301054c5e5588b0700062a5a95bc7d5196d1f160d492b7262e06cc2ce87c526262da4994c529003122ce14188b3002d4c9e56d8aad264a1e6461791f5154d4c961da8a92a6433e548a3927b0b42103c7559319817202024f8c88915822a2c4f88b489d2b13ec74a52b7a6324c840d992410ee24ada991d19306914ade99085db263206a496f85c7256d105620a87e5235f0bb48d75321a6324c8498384189d2b209c74a8480a64306a404589411d2a4c4a98fc7e1200d4c7698d858b128206bc8ff531b8b1636742d653198f964c5e0d49313262b007422b8424a62706a4988c4fb09014c3e3ec871d200d4c36617930b8f322b6a984d307128200542125307811206ac4a085aca60b2cfc5ae8cc916ad4b7e0d492c589f6121a920c5fd23ff022c20c51e59236305c8a2cb031a5a2c5274ac01d084b10942d64d559bea1e544b0895b1bb2300c94d862d248110960bd81ab02ad06a60d484251d2a4b1431d927b1aaa11ec49a847d228a47fc94b808525ea19b4331872d0d320a1403491e50bf947fe8a2927b175a))) (q (q (ReplayFast.packedGroup 6 0x47e12881570ade05e40ba825d0b3102365bd87e926b200543939353261e1a643e7897b0ade02342d1811d8b32047c08e80b8a6b34d6404e5377a57a4dfc5bd8cdb04be18ec38993330d324ddc2d387bf0ebe472c1868307051d4dde389869926664dd49bb8ec6a6ff097c95e863b23a209442b7937f0ee61dd433d859922424c22738c1791ce109761bf812b04ba10d29bfc25f257a19bc02791d104a215bc31d81a926fe17c42fa859919b61efc3e380b70ebe4e0c9c083071bf14e0e76383011aa94e060bc8175069a0e1c095537f8b4a4db49bec7d915b14dee2498ceca6f32bf457a8ccf15bd4af695e8b7b262940560c19014a6ef4d4c6aa537580c6052c041828ea6e73c0c5195371961616cc57a4d919b22169298ad2e91d764d8c00b53118bea4c5295ed31125794dbe21b936b88760dfc4b452bda57a4daa9b6c941268a17d43e7536b88ba438a988d2e908fe16942d5806509ea17d46aa871f0f7e1d7c1838ad8a57b17c497541f5a35607d2701c3211149121607b8a4484bf097c33a848504be19d49888e0313d2176c12f845d0ee61eac8e883af026e2d7c3bb92bd22d23a8a9b4c5b316594d9e1b9834aa6cb055c8be85290b514c3e9b184cb26661a6413f930ea6c71a5c173869ca6c32dd455c535fa6ba1bdc7518abea6bb3a8c55d49b7802a342c04f8017136e46b29adc27f26b6020a76cc7271db14d6e11581e2a6b31c9c9998082a6af07e40f15355810e1cb497d531184be4c442428674a6a71c9c13f869899771acc72f44859d261214413848120fe1a5c8a580650e4606b46aa44859d2632ec24283e700ce1a747b0917d22914c4612f9311269211744f493518bb6484a9a7c205068d4d360258ad698ff31fc4e8534b9cbe2a729a4c7730ce94d1e4f491d1249215ba9a2c52312814d0e8159321800a2ab212fd31104be4c8482b806500ce13bc83f85ab1d5e006c8a4533b876a0e6297ac56f260e1344999930f04fe4bd2999d17d0d314ca6141869ca5f7051c0a892fb00d14c86981825ea6272b745658d05159d4c3e034828f01b6020a983c5a5249216aa981c8270cf21c4434b52fb9f2a020296fc25106994a6e58b8b4b199e2bc27a8c3191ea149260d6825084bf492470189e90bb6097c41384830b561eac6188137075e2b7475a896d112a38845605249a0fe097c91cc5db08ba484e5af8ac107ea492a754c3f5158527461fa8ea8802704d44e88013026147de5a18b5516c24a6c5b588c69e9b2b0c5a58f4d16a53aa655c8ea9157946be55c8abd1d7e1844318507f904e120427d85a49c07171c65d4dbf860e1d7a6aac01502ad22ce8c98d0112d210ea2c4cdd914a22d4212fc773104e1204241867900ca13d427d914b16f242142d28157002a1c7c18282598f7e1d7a0d4c45d035213ec12f82590b12115c9239307116618ec23d866d0cc619c43b68d5500c636fc20b8e3b0bb1377e6ef86f70dea2d126efcb470e022d3a6dfc401265242a41e889169aab013c00e85af07de2e6c034814d030a06042d692fd0bb61edc4b788eb1a864b9c9808d55080200642f7810720fe36fc4cb930e9aab25cc4868ad71a9a2b1a459c25f0b12491c12c81a90b5e0fbc22e92df0b8e22cc942876d0ede35543b892249167097c12c858903524b7c8b0856b248e4c1c00f86730eda22cc20b83c51bbe08441bb83489bbf06a496f916104be09642c49247260e115c22a876d1166105c3b885c70b92007c00e9239235d22ce3bd93208b13096412f81a909f61f0c2c493130c76198c61991610eda42322c4c1a909f609643e1825f0b5e0fbc989863b0cc619c4619856b22c24c1c967876d0b12105c1e288b30ee2168493783ab1c060a0493e930312de25cc05c88891a86243407692e706320d7c1b48a7d14f2377c54448b387de198c33885c70f061dec8b08417078a151c2d788b30ee2489493791f70bb6167c1d58281055e4c0c21f80b9036e03b4701927d189225bc4ad89051112350c97383190c120d9479a8ee70442365c5444e03969a2bcc5ad8b1916aa2a3c30b84930de60c6470151f78bae14ac68b80172605162612f8259035213ec989863b18661db42b5858925f522ce3b884a88f8719b4240425984be06a427d85af07de22cc22b8455248e4c1c12c863b23ee2e6c1e88fc12652006492485470f861f9c21382c3074616b42ed93328f87484c3e1852aa49322cc12f9247260e096431d81a923ee2e6c1e893291972345420b51f79166096423d825f248e4c1c22b81a909f647dc924532985ca0b7c1614de796062d445ab8b151bce2d72924c5af07de17640a685ad0bb6484c99951af8b5a0e8c1cf82c30eae46ba8fbc2590cc206a427d825f1166115c22a9247260e11ec92483ef0bb205342d691f70802006496ac5ef25a9492620592490032146c982c5ad254f05ec2ec425984be22cc92381a90b5e117412c92df0b8e4872923c4570d3a49ec5b483a30b5a06cc9944cdda3ca2cfc5a88cdd16ad487659f8b510c224c12909c40b0bea006212cc8b308ae097c0d492df22c24cb445992df035245842b3856b0b92115422b801f003a097c22e930704b2491c33c830b254e1de48b083c508020fbc2e392130b5a0e8c16181e5243a2d7a953c1a925be4584459845d04be115c22a85c90ad6159c2e3930704b247da923c1a925be) (ReplayFast.packedGroup 6 0x250404493afa3a209443c0856ea6cb13443c087710f0615bc1a380e526aa0fa42d382b31cba1a62955c0610cc619b431d93ad186632f49b292e9197a19c4331866d0c764ebc95592e90c760ddc983834aa75f19c4331866d251a4ebc955c77125554ebe983834ca75b1db4030511d8d6644729d5caeb24b229e29d4c5491b594dc656793698b662b6a4e2caaf15862adc55d8ab1157e27145594c5b84be2bf23e5d371162d10765ac85b31661097e9b48b4a811b0d341a3837d01d1018604680610b8e32f2030c08d09f6097c31d80610cca32f42b587cb0ee6018620e808d09f6097c31d80610cde32f42b587cb95820014253d2e515b1018620e808d0f9606a422e8b4916be2d5c37b8cbd15de17248b08b330a7601843f1867b16922d7c5ab86f716ba2b042d78ad90612129c1d78cc280c32ccc57780611629129e9c4843706fe0714764808918b6129c2c5534384fe2b6a20ec1a9011a097c65e877522c215ac27d85af0c7611745778b5d16922c54249841d0cde2a2c1108ad9274a1bc49a18655232624849d3cc2f081d10765a48aef09262ccc5ae867b16ae14ec25788c1185e103c20e8ad8a6870c343ec843b086e0b0c972934303820e229d2c7d9200e1f3c28d8cdaa6871c7c389871d002e0a5a8b4cb4b162e2d6459a8db115e109fe08e8798811b02349a1825f04fe1eac8b4847d18322b628b4cb5f16a24ba48b493a399722b628b4cac1075e2d5c2d585a5026e176c8b48d26a74315245645343a686097c330808d04fe1e8c3f3925b09de4e7e32c8696a687097c046827f268619bc9b2847d273b1e8c3d58c190fcd4e3e7d987b2a6871e8c3d5867b1972360c27793429e9b4c046a28f4c9d7703d4790427f84be3aec337866104fe02345af938395822d445458b490e024d0679d8dcea6132b145aa8b4d151e32cc19082210c2e4e0c4534f2996922d445778b031e522c52978cb5316222cbc4cb8afea5d72b543808ad29d773aec13f808d04be06a49a092eb25e249ac3329308a5e31f8c9ce847d23264bc49c4938f23a14e76978866515ba377c5608b5115de2d745ab8b330a764e6e3528e18a5e31ddc33d52eb96be4bac2ed89fd12e236d45a88aef25e22d729ccc6a50e6d4e5e8c98dda83af26e45018a4715822d445ae8b5f16062d5c6f38b1524d60c841fa86f50b7a15249988b750fae3bfc4b7896d075e203c40988eb11123e642b080bb03ae0d9c1a749fd9d4627f455e5395875e02ec1a6441595820fd420a5393957e000c5525391957a000c5515387a4564d729c1cbb719ed4dd65618ab70b662ac275dc27f1d754c3e90c8b5ea5eb341455b4cb399662c1a84cd35f0f653aee04489411ec127f66938abe84ff023412f863b13fa3aec23e8987261e426434c933304fe169c4c385fd21321a642c392f4a1331c5c84c801712954c3e12f8ebb130e11f404689fd0cc219bc31d81a919b64c3c9ba92fb0b4e4dfe2f98778a6eb021c11b8f610e8e1d1434a93750b4e069c9c3843aa61f19bc3308087046e3d843f293150de21a549ba85a70bb617cc987537582a2078c040427fa6ea3b1c13f8d54a62b472c34c530fa62645b64b78c5f1a862bbc5a48f6d16293aee4fe92e91d761a5c34e87151ec245f24fec08d04be18ec9c1930f0cca3a4c98a847d22da27f43bb86590bfa1a6499985a726ea01a49c68d5493fb097c31d808d27064c3c3328e9303524c5423e916d0fc6196404392fb13f945b68b69320a61f02349c1825f0c7606a433d936508fa261c987937f0fc64e243bc938f0b4e161c2b7817d00d23b24184837f086d4e3e128807112d14e264d7825b08754c3e9bf9389261e17f29c0c0e10add4c3e9c08587002a15bc9b180db261e01a434a82e105854e269bf85a7270200540a59388a70331849c0537fa6fe1de24c3c4d1130d4e3613f82ff85fe0b0a4fec9fd0876069c2d34c61a2fa31824c1c4d113054e2e2ef8ab29f673ecc56b5355a6aa09429c4c06904fe0bf41615383811a097c56c93830cca3a4c98a847d270f464c935538585720faa98ad2e91ec24c529c1cad9011a097c9b2847d2706176c8c98f51075e19fc4dc8a4715822bbc5ae8b3316922d7c5ab853b0dee0fd47518e19266225bc4b689710d763cfc6a188951b6a219c45083930e7a0b1c13c5383a3260ebc2d3813702f24e0c1f55365a5d211fc75d86970d3a4d8c032801b26ca0224396538385661a643788ac116be45a45ba5381810602729bfc08926aa17cc2d3532b9cba1692630c69918c24cac396408d84be02349bbd2b715b1489e5a28aeb1e6a489c25753598b4e16ac2fa8940a57b0e4c0cb8140a10b2cb46528ae49da72c3c6908a669b233b4c5884cd594d2299c8398a52854f1cf4153873498170e641ca82d104f128160a38068938b14ec2498997181612ba4bdcab326e2364a046c08d0bee097c12e897b0ee618ec22e90850b4e13bc0a892fb01021bc434a877503c6085c5778b3316922c545ab853b0926335432a497b8bee02244e2425d8bee022484285a709de250438992fa823f00540a5935300d104769928aac811b097c95e847d0c7606a49bf8b7b26ee1dcc3ba8d910cf6023408f80150e4e4d4c98783030d3201a42b78a050296047208fc1a904be18ec95e937f26ee1dd46c887730cf602345bd8107023e169c3e393331295)) (q (ReplayFast.packedGroup 6 0x4c6611587790bde023a981c5a50b4e13bc94ac14d00d1483e1409311074a085c1d7920ea42b0184804863b04b606a49ac8153242a16942fa9289002e08ac33d5215a6b2053431d84ef00d20a0498883a5042e0ebc1e8920f878a47e65a88b57275e2d72804c06125da3dc48944e938cd24c0a12dc25b00c206a474986591dad3a4e12d8061181e3a4c0d49009225213bc2d183a7075a0acc03483c7030602740d89318a253436c4a5500984b60184894919084b701843e391f904b619a4413848123a2436c0338215129640243d583a1242940268fc806104b641fc4138f610f8e19a486d8773129612040338215046217bc28181cb0bb611745af924b16a22e564dc8a03148e2c545538b5d167e0c641fe83fb0d5618445c18b6f0aa2402212dd1f900c206a422e91d102aa1dcc907867d045a41fc2ed920b250a2d7c90187e327960bc456c825b075e0e845ca929484b7096c21b53cb96a22d5c9b5cd270dea391a12dc25b26d62b62907c45d25da176c9074231a51208c400b520f91f200844a18fcb129147e6030863b241e474423e815302aa0534034865d262247e29e3c3d10f554c4614081e2a3f302148fc520f80c2198422e877324164c428fcc65d2512252a89fcaeb169e44fc597501b8cc6120a127c24f05dd390618c88a4883b10745804e37925a1a2a459c28d07591f1e03081a90f8e22cc27d856b22c226be8548e41259d22ce459878111661dbc3e3856f01ba018445989af20fe1db43b88e4b1166117403087c7190a26bc85e81a90ade41fc2ed88270eda42b480d80e51d9212040338f610bfa022c29486730ef61e0c9488e370621406e6fa9231250a377c3b887b3241e406c59e49af8c7611f43c190aa916701843e381a9116615a44d78827090241fc86d806709ea4f2c9e691f901060a441d283c312a147e67b08c85278e1dcc2cc86590bfa022c9e791f903f644828fcd1f90cf94f3e1e18d00a79b3d847498773278e17f29e5c679279607ec4a553cb8cf24d9e9b38ad89abb4f4456849af8c7611f496748b380c232143e381a908ba15bc85e80bb01ca4f2c4598827090241fc7b0806709ea3b246ae8669260619a43b987770cb217f404591f9078626bc1b3938995162d745778b3f162a2d4453680470c221aac07a862d022620e448e4d5d8f8e15bc07290bd0352018464293cb1166037483f8ec9104e3d84240914b1aba02143bb87730bf9357633e81fb045a1dcc0f187e307424e2456c48b381ca18ec23e86610cca1dcc85590a900d235743f183a5074e0abc45953cb8f8e15bc06e894b00c21f1c0d48c85217a15bc07280dd27964f3427785a5229625a402686791ec213d49e781fb25822de429493d3104a0d1c12d92c8a7a70f0c56c53d18d562b529e5d3cf0c7611f476390a927954f3e33a847d279b42a403493cb874a4f26140894aa58307ec00b828704560c141d2834304c11f1e65e806103524b043e393c70f0216529e3c5870b494f161a68127068d1f1e3e38482a78716cc57f4d039a0629428f2c01725123b1416e875ea0772cfc31891e516062d74705c5b316651f1e03081a92582436c31d87c70ce230cc719804f00ca16947b087710f0640ec0598e0aa773350c5c6539f92de25b46a18c2f177233d43eb8b468f8f18ec03081a9258232143e38f83273e1174988c77721c54a2694480168f8f18ec03081a92582436c64293b90cde11fc032806709ea43b43e39311278a16942f793c30e5e3b1404153c38fca472c8fc875f2786020a9e2cb5f261e3ca2988d0db215a2542876c3c3203243b23e3c25d08fe13d431d806121b616943e385f50f7e4c443af91cb002e4f0e16e81e2a7831c4c8f053b980c232140d492c121b64ee496c93bfa15a02149dec69726c61cb29dcc06103524b0486d8c8508fe13d43ba84a925b23a449b190ad010230aa9d7c7d712c2350c5c68ad2a58313bc1f390a90c760e941d392cf02aa1ca4142828124ed442e4fe896f12da25c46ec8c2f1b6a4a8488592c09c9f022c727528386424eba91ad28326262b5475a87012455018603093b92556209c24084fb277948b69189225201648b491a53bd8f024eee983856e936f020c0428081136d4d963c19365057a0d229c8c04b15714a0e7a6896f1bb2350c8588ad514a24a0a88ed11d13fa4e444b78dd9235e3a940018a9ea23b2d0c5628b6116b62a3c88e8aaaa7734aac241528387ea4a0a955c06125564ee43bd91cea7734aac0308cbd275b1dec3d153ab9bbe2dd49aac96f15a6489e6e98d4325ce489c50e8cf526aa488458953559a864eac110849314f94b6e96d8b06a557018433886630cda18ec9d692ab26aa15ac9b287711d5529560018aa5154229cc52a82210dee0db49d8c3f51a922dd2755d2c71d5600145578a75156e2aec55f84931ca2088437b865487cb489456e8ddf26260f944b653658f060d2a9aad2ab08fa018433886630cda4eb49b293b926aa4ec49da856ea6ab4d542c9858d23e94d562b78771130e4d542d3804f0bfa069c0d891f5070604ca9dcd36500c219c49d69320a76f3d345b053b5a60e47444a093b3811209429d8c6630b1a49c29b2d2ab08fa018431d936506ee464c1a353af86da44029b2d2ab00c2198c33693ad26ca35cc7b093ae9ae74d8c4c38d72a6cb01849d6863b0cda198c955847d26ca) (ReplayFast.packedGroup 6 0x95e10a845704b63d842d582571b7e1d549e984570cc23d8422e8e8908ee2d7c5a887770bfa2cfc2818b9525613a268bc87e48eab36fc33486610eaa053400f801d03523a241d2902d00ce11dc10790ed15b140b622e8069090e0ac413e834700324b3c1b385ef0176038c9c44e899d12019c8f2808b205947a65658ac922533f8452c502d8eee17f2744c01f0422176c220845d00d20a64161826b04fa006428189b9148e2a9c5ae8b51167e2bbc5458b330d5618447bc891312363764495890d1e561a347a28e889b7f05340d48dbf07424f943aa8745003e11ec33793af0032407611a82eea0372c1457a8adf205a2bf26dfcdbf0eaa1d140d4901b203a0064127806908ee44a43f251658a92333a894c11116ba2d445778b4916662cfc81dc6ab21a1093e13e824f0585407622e93e8a03719e46dfc63b08f611e49d78069003209f48ca4257842a115c12d85ab029a3d840d4825727a636fa7f4c019062240726dfc3a51b7e0b6c80d4dbf803e44a4148425784ae19a410a84570b563d8412d8fe9029a06a48b2903b00321c6c8f4806709ea36fc1f651e984ae085422b8f610b56053412d8fe90cd206a48b2903b00321c6c1d0806905721974177503b8bb6117428185ef203a2d7c15c924b00d211dc59f8b51172b2e543088aa703d640ea8b2c01f0422459403484f523ca1c6c3af82db0749479600f829107494596894830120360b0a894c0192197407415783a484af085422b85ab1ec2096c7f4845d27c63fa433c814d0352095c0348477275e0064182936f15b1095e185901d003209f412b82c2a03b146c294875ea03709f4173928f00d1095e12b843715b13fa60a6863b08f6198423c8069275e006413e830105863f461e28ad89d8b25bc30b87059a86329212dcf61130e4d8c00c4231860608aa10ac25b00c208c438282150b4a169c976930312820e843b782bd011648f483f421584b64eb410a4ea7961a2cf45a1924d1ca22caa6f7cb4516aa2bac5888b2f169e377c472ce511949085612d876d00c2096c38282311ee216ac1d788e50ede0e847b085db08ba08546f78e7b9bea4f846ef87b312de25b46ec8c2f25424a8a6f7c63b0cc619c48f68c618ee2022c2fe4911a0c62b747e8939f15a9085611880610f8e096c38288e51ee216ac1d0814d1ec219b433986670f86019c27a83ed042a48fc3f091e491cb1db47b885db12222392382c23104b601843e381a90f561c14976916526051c163b68704983f124c3788dee8e0b3dc42d5814d1ec2176c22e870511ca0e941408287002e17bc3b7922d0ef601a422e867108fa0c4c97e87831bbe10dc9aa87b291cb3dc486d85db08ba250c18a88a3129e00844a486f50d4a23944db8ea720362eac48a89370aaa258c49e8f5323d1239686d89490cc619c447247059ee23d842ed838d08ba19b433986670f86120c26d8911074a0a1c00b85030bde144c3c0856f01761c145428aa11672493c0f8891d06320da460f47058e0a2a7c5558a9515462a6489d8fe88e0b318438292531cf625bc71f8a868e0b293c4e08a0b16aa47dc9f090cb16324a642dc83bb01f21c145c94e7b9bea494c4b787b3241a1c040f88aeb1622124c5f24c61965e2cdc92e8dba9223199c33990db1207250c4a488e5920648ec472423184b601844888e7b175a16942d3919102a60e8415e876d09de1f0c26880611d8a08c46304ec589de1f0c26880831d8a1a6273dc25b275a244403092eb104e06a4030825b0f8e4bac97484ef0b460eb48bc82850f0240740c18c40922301840d487ab122239ec8c84ec58e5a198c413491184b61db448881a900c238f412d8ec5104e436c3b789b69d8b24440d4806104b6198c9e68d72922306a40308e3d04b61db412d866d00c2209c86d88f90ce62394333890308ba1f1c48881f117fe2474402891318060214041907f0bb63d844a487b30de2027411083690fc20914178929084b7096c03081a91d8a4f9c0d4806104b63b149f59129035201849e68ec4a7d742b42d188b2a7cf4bac2779243a5d6168c45983ad050a0a2c03481831296490c94b53dda77a4f362d183a6a5d716ac1d0869ca48706c405c4ec584b601848c882850b4e054c2d284d103520e945d682bd12963b5c762801684bb0c443af425ba486097412d848318622b62804d2eb0f6508ae11582ee84b701849ee8f711ec2096c9e6900904ba06a422e93e7074a0a1c00b93e98bde4aec5af53e784ba096c9f2c45d27c70ebc90a53e196862d546818b60a7bf2b445a88d0316b94f7612e907ea49f2d2c9278b38a7b72b442898d0316a14f662a48f18a7af17bc87153d59bbe1eca9e6d00904ba01840d4935902a6490c9e6882716f2005c38f828704560c1417753cd84ba096c33c53198e3e1f646df524384ba096c33a521596a22d746818b3e84bb096c030863b20124854337825d26321eac1e883d31d8e4c0c97485ab0742078c10b85db24854c6612d863b20124854337825d00c206a498c8f710b563d849e68281074a0f143bc85ef19b61f948f253cd829a3b1c2ed93af2512085c921cb5124862d7a9d7c5db275d0976030825d263217d43df93cb99b6479298cc5a526062504140923ea42b0184804825b03524854905863b0cf6483c98185db1ee216ac7b0814d00d211f498c9289275f17bc794cf2916bd)))) (q (q (ReplayFast.packedGroup 6 0x165463f85af08ba33742ca81d70eaa176c2d782150ee62ccc5818b1516922d5c1c3cd3f15dd085656c8c7f03ae0e1c72781a909f6085400f89fd052e18ec5cd8c19196e0b0c1848433068e49aa4fec59f213916569d1838687170f445de43878eaa31fc0eb859f0bb613ec2d781a908ba17640c3838721c617c45af83a713fa25b46178b5d16a2365c5ab438783ae13ec3aa8487070e31fc10a905d03ae13ec3aa85d9030e0604031801f0b3e06a41d382951d110e1e0eb84fb0eaa17640c38181030a31fc10a85db0b5e339c2fa85f719b6006498c8487003a117431d866f0cc216540278387266a0d3c5e1812d07150e1e02785950bb64b3c5e1838702622a9c5818b151a4629b2673c4870cc23ca23aacc7f042a117423d8ce70cea176c3b9875499cf31fc0eb85c719ce085473d85f51bf2336c6f34f4d96d6439a757caa716ba2b041da92149cf711ec91c4ce783ae167c27d81a921391d563aa8b5e98ff08540eb859d08ba2da44c193630de2417400c8c7f19cd382e29d8aee99cf17dc2ed85af16be1ecc4b788eb228931fe10a81d70b3a4d8c4c180190bee069c5c485db0b5e06a48b085c7050a0acc1578c7f0fc610ec56e8eb512e62ccc57790cd16ad31fe10a81d70b3a4d8c4c180190bee2e248b082af05660a1482e81a716d21bc42ed81a91b061c4421d82fd95ba45b475a421583ae167c27d81a9213a01820ebc21508ae075c9d682fd0b4919ae55b90d715610e465618af116962c5c59a8b050926177c190919c871f479455442fd83ae1db417e8ce70bb6085422b825b03ae007c00e81a9071e021c7578e7b08ba121c1c8866b256a382c9528c7f27a90e460338065041e0e44946808d26410e4695a8e0b250a0e441bb910a9c174a147058b589cf7115c31d86630ce211e473d911d25fa3d344fe896f12e2350c6da92e715aa2b5c5698e0d158d44761bb919325e539ee3318671259531866fa92be87234a1488e438f8bb61174757905d18c24804791866b256a37d46ef93d5201639ec4e28def254a25b41c78391125a2f24816505d8bde17cc00c4eaf88ae007423d845d0b563d8498393471d5e41748ee87870f1a39c48d78349264147965788b05151a2d0459a80f114dd31863388f2285fb075c3b6821508ae3d84673825b03ae0bf463091e49c172d4c5788b051682382c59a51f1a7862cba8f2c5db08ba00642f78f230ce246be335922c9e471dbc97e845d27aa25bc4b689731bb2350c617890d26023c8c9428df5243d3c8e6a192e708ba489c5a38f2315fa097c6a642fd842a115c2d5814d1ec2339c2ed825b03ae06a422e847b05fa00642f7876f245940761e18377203945ce5698ad1269a2b6a17ec45d08f611dc03491730cd60bf42eb824f075e39ea8b9c76f0ced40761d282db086d270e5758a8716222a8c57f89c314d13ff631d84791fd345e417f806899cf075c673821508ae096c7f481d70ce6199c33685db003e00740d4845d1ffa4074243806500ce4a34757820f26b24a7c0469009000a25bc6ec91aea03b075c3c0901ca19748d456e501d83ae085422b825b1fd219b49a3501b95ba407456d4ffd8cda1f8480d848700ca3ff281dcabd1a062ae280dd3bb0f1a16ac7388eae9fd3075c67381d70cda40ec2438067042a115c7b0876d20361dc433985fd01161dec7f4501b83ae199c336821508ae096c81d876d0ce6007c2438067041e11747198771253e0e342ed85131bea494c4b0896f0f66483480d91f11236305c978870122a22cb281dc21508ae16ac0a6847700d2075c7b0876d04b606a422e877120762b743d7838d0cce19cc33685db0bfa43b4854877b219543b680e8512a07701a43f09179061a1e0c21b501ba0362bfa816cae715f62c349598b38a03b494c4b7900883af085422b81d70b493f268c98257069a0d1c0a3837501d1095e82e92de83af085422b801d04ae075c2d58f612559075e10a845704b6075c2f88fc90ee619d422e847b21c53f260eb85f519b6085422b8f610032379e98c8ad883af11740d4821504ae115c12d935108ba18ec23d8fc925b219943bb8b5d1606379c2dd81d684a70c0c21a825305dd3f2623d801f003a115c2d58eaf00c60a540ba8f6120ba19849d780191d132b643378661060e10ec3a2901c9c17184437a90d29b7f2a5c0f88a7a8eab2d4459f8b570d463f2212cc7ab08ee45ca12bc25704b219f61e48ad884b31eac12bc21508ae096c2d5814d1ec2095c2fa85f10032336c33e9349042a115c2d5814d04b6095c2f88f610bea006466d87730cfa09645ae8b3f16a22d245778b0320762cca12cc67d0e3e11dc33c806905fa096233ec45d08f611e403490e30e3e0c0412c4257842a115c12d85ab1ec2176c22e82570eaa36fc942867d1f922b7233ec45d1b7e3a249eb80190352382c1d0867d045e0c0c32c82ee9c1711746df8e8927ae00640d4867d0606382a744cdbf08ee11742ed9203250a3a241d791790f2e2b74816895a9d13053423b80691b7e19f422e928503523a2456e85db1f932d4459f8b571f923a92816cc031f493a261848e0b8fc64dba6dfc47b16be176c5ae8b5116062d5c35286f51c1635aa5cac3c505ff09f417f475584ae47ec10a845704b6095c2eb85ab029a3d840d4847b08f219ec9d7806900320bf4127827d05de0ebc8bc821723f1) (q (ReplayFast.packedGroup 6 0x4c3c6a6429787ea4cc2108c77708ba4c3c909412d81d6209c09681d701d645842d7845d04224cb490e4211825a08542d681530086075c27d80eb1fe206a48b0856b135e16bc749866920fe007c1088ad922f20c3417f80190e3214ac2968753087606dc5458b3f16ba2ccc5a88aa703e218348738dd9121104b609680eb83ae06a4254916108f601846f381d70952010c23d806122c218ec10a85ad02aa1974988894a8087010c075812da58a075a075cd830eda075c3e380430e8e4aac10a8d830b9a115c2d68d9d0ee213ec64687550ce200740ab8087062e007c0d08089173618ec22e93bd052e0b0c81580eb258e013c3c0812d275626aa6bfcd7f24c53a260bd85ac9cf717745dd4d839b064ddc3e34d8383ae13ec31d87472556007c22b87c7173600742e682150b5a055c044808715b232e460c867b277a0c2482a4cdd87ea2b7266dd02b27891f1e3a392ab08ae010c10a81d709f64c123e1ca7d161e2c443dec22124c51d1e3a381d717361f1c3e18043042a13ec0d492e908fe151c22a85ad02a60f443de8e8907492ef657c853b15bd1f1e021821503ae13ec3e392e90b5a05ec03492a707a21dec7e049fd95f22a049548b2e922342a404647c78f8618ec021821503ae13ec3e38b9b0b9a0f447e087e71fd24ba423f8547265a11542eb85ad0a56054c00c47c783ae13ec0d487c700d2053484e47c78086075c27d8dae8f8718ec021821503ae13ec974847f08aa16b40bd815300d21d1c1e88fc10ea61d1474491948e8f010c254c1d709f64ba410a930485fb088453d40b7a4c619542498aea8087010c3b680b6849f08141a540b7808608540eb824f0ee202dc2e385c90b5e117417e8061003a115c2d6815701124ef46fa9225201633244fe42fd8086075c1278771016e171c0d4845d1cf648b2127c04303ae02dc2e391610b92085427d85af035218ec23d854700c21f1c2eb8fab02aa16840a9877109524894127852b01063fa413e9289074a085c1d78ad312221e64914896127722b52127c5d7095214ac8d68017013e22bc8d28ddf004224dc4a1861711c902de021821503ae13ec33687710f86007433988270b8e45842b585c90ace16bc0d4845d0b5a093c05b81570112021c66d872f263e432a05bc04f071a054c05b82fd038e04b44d7925715a22b2c289925321da25842ef88c7165d0bf63f0830d22f210ec21b838312d1093e021866d104e08542d681d709f61dc43e1916103522da45c493630de21c543a382b3003206845de931312de350c5658ac715a636ac568404385fa19d402181d705fa171c8b0856b19ba19e41278d831e4608149b34f2388ba3aba6c1c71316d1093e0d482150086075c27d82fd1fe2337422b8d8322c219e418585ad0b8e1174996815300321c7c9f1824e9b071c743e787530a5533760eb84fb09020bf602181d70b8e13ec2d781a908f61dd403082fd25ba458466e932c85fb075c23d81a90086018431d91610b9213ec84e815502a62b649d28fe90e3a30aa021c2fd0cea0bf40eb85c722c2159c10a85af035218ec23d80610f8e483c7d5815500864b723e3cde726590bf60eb91610b92159c10a84fb03520bf46c18ff10f8e115c2d6931b0cf2054c56c830b22f24dbc1d287530e8a3a2613e92928f8f0bf410a81d70ace13ec6c185c722c206a422e80610f8e415c1c6909d02aa1684021932d05020e941d7917927b5360e17e81d70b8e45842b3821509f606a431d866f08f6018466e85ad02aa054c021828103c6339c11b87e501164f2a021c043007e162a66ec5a121390bf60eb85c719ba45842d7845d1b063a24791845716d24cb4378930f05f93a266c181d70b8e33748b081a908ba018473d8fab02aa252c14083a5075e4f7a73dd161050a39ea6c1c1d70b8e33748b082150b5e06a422e8e8908ae16b433c8d831e474aec8fb4d83861a2e246c182b326dd3a260eb916109f606a40309179074e0e940aa93c899bb075c2e385af035211ec0308cdd1cf62d741d283af0f3225846a18b4916be2c54577921b16a139ee8b0869d1bcf16847d54ce7861a45e41614cdd88f6458427d8281213a32de0aa894a991b19b4243443395122d1c1109062842b08543b8843298ff45e41d44433842a1db42194c63991a34b228fcca70926147a5e1caeb165e2d1469f8afe8b2b2abc55b8ab11a7e2aea219c1d709f616542e38433090d1d563ee8c968867075c2ca8e4f0b8e10cc10a85db08ba198c33887cd25b6377c3aa87b312de350c99c93ab21611d560eb85950b8e10cc10a86630bb6393c3e692db0ce2117471d8ad3244e25bc9ea459583ae13ec2ca8487042a1dbc3aa4bbd88761e2421a475583ae45842ca84330bb616bc22e8e5d0eaa37d491292311bde377c82589fd9d4e2ce23aac1d70b3a2da434d828500c11656219821503ae16742ed86630ce2397434b8f2303ae167c0d4847b22c23eac0304433842a1db43b881d7042a19b427d84870b8e45842b587c3003e19cc333859f0bb606a422e8e4f0866427414b936520360844002830d058649b41d7903a8867075c10a866d09f6121c8b087c30cce16742ed81a916d22e244c18d830de21d1c15985fd034e10ec989896f18be350c5658ac71eda2b4a10acc7f042a17c40eb85950bb616bc3bb8b3316ae2bbc5af8d4d18c64f5210ac1d70eaa) (ReplayFast.packedGroup 6 0x2b648bc91910b561a4c2688c7f20c210048f147e78b5e1e5459989630a763e5a28cc519095219ec7048ad88eaf377c3da46eb878a0ad41d24519895214642ed8b5716be2d447918d268a3312a417f85190dd613cc27f85a48a3312a433d8ad905fe18dc03183c505760ad48748b4916ae2d745a88aef25b214642d78d971c4a2cca3a9c6170de6365c6b58ed512c2258c4ad854b0a9a350c6da8c0319ea141c3da83fd176914662b9856d01ce0dfc09287e3087d12a617f86390d8a19bc36d86d90dce1d2c3a6814d15b245e4254851916ee085444d83ef08024b5400b4519a2f205343ab81b308021d4c8b085ab207e006426b44a9829a14640a6848709522d7a3abc4370876070c1c447538bb61f9c5af45198836169a243d1610b4d0e8611a8af0862f124c66786530a920bf212ecd4319d908d656f85b315c9075e12e82ff001e19140eb8203046a102c202840d062e0e7e94b8bac862f121c04e4235801e19140eb82030416097417f839f21520f0c18b87530a0208d43df85a6846b42a426183c3040605540a983a104690c5e17f8519075a0c5c27685aa8a3305540a983a1090e08d63378235013a1c7c04182ef098e1d5c806439f842a0e940aa814d0522121c0348083098e116c3ba84aa83af003c322825d0cde0bfc4b58ffd041a14641cf87d903ae05343e083ac873f083400d896b122e102c202839f18560c4481a871d0a2e1d7a48bc1dd075a05340a981d71fe2005c2fa89169fe31c7c18382ee8a3314647f84ffd8cde25ac17f82bd040243a424383a51857102c2068c2a890f121c5bc425d85fe4df412e47c995e2124c58b45198f820e9212ec00f0c8a16bc33782ff16ba1464105820304ba0ebc85483c309ee0c5c3cc89611a861f24205840d0622478c38e875e8f931f2417f49178e3a1f3a3e4c66f075a05542cf81530f9e1dd4378871f0e3a1f0c740809f044202da12ec215029a167c03484f7122e102c20287c904b9245e1d287cf0e3e0a4228cc66f05fe25ac28c820d22c23fc40c3891700d2101427b83ad2632167c0a9917f0f9d3fc61d583a5029a102c202928700d20c4438e85410ebd1466337896b05fe0adc15e820108fe43a47f8840b081a252c00c871d099a1d7c28c8f129fe325ac1d24fe98cde1d144b58698882310443d142ff85fe003c3228fe91fe2081c5cd920a9fe319ec7f4d3a305fd384e6018c492456267c99e4d9d990a082c5cd42ff801e0bfc7098ff11b3a260c7f4927b0366478a7f8d0ad051a3f2426584d10d320804034872d029a49ec4594d9d8a4e36744a54fe993064ef4269859d0996490c9ee4d9d82aa399c5d685ad211a49ec26584d100d2367400a452789a6116c34b852727793f26856828d03c6134434c82eb0e59384e7098b5e989f313c3da4f5ba2c215ca709c2ff1c26176c9ea8f2392e236d45a48aef16ae3b165ae8b511c1a2cca709ce1305fe003c762864503fa3c8c5d6894b1e53169c2d2814d098e01a2791d16125b13b16709800f040e1912749c5af09721692733c155175a3eac1d385ad22c2061c27885d89c270bfc33d4daf801e191217fc2ff1b0626ac6d7937f23c5379e1ba91c89b5f0bfc6c189ab0cde003c8f181531b5e191410582030b4e16b48b084cb09a642742ec894b1b3b06bc6ce4daf9356360c8f1864502a625ac34e8daf099646444b58daf00d2061c1d54daf857a0eaa6cec1850171360e38b906c99970fbc1d44c8da05e08324d5c4d10e2a1a5a17fc2ff16bd266e1dd8cca85ff19bc17f85db16922a2c91d8b508fcf26e45018a4716922c0c5458aef16ba2d445538b330b661c046dd87b3043625bc4b6897311d6350c617890d1f7e04b46788e731eb612343588b8485ff2d7c17f87e690d715b486285728fcf2d245778b51162a2ccc38086599d8a3412295c70d10350bfe295800f0fce0bfc43585a70b4a19642b942ff803605545d680dd05fe171410592ce90d74584421c20b0c891f9e29585770aaa19bc5018a4716922a2c5778b51154e2ccc30b8369063208846e78dbb1242249c49485e30bca22945fb888f218e0d7405683fb103e20c442180fb088e266a3e3cfab22c10be640d887105f11d1e15e91608cb3191410582030e52131c4a5452b95b219bc2958b5f07860cac1c689b91406291c5a48b0315162d745a88b330b66185c38082211b9e36ec4908bb70bc617946048c2f125a25c46788799133e1abc1f783fb055a0e945b7816d04d623342b2908b0d1d14ae5af866f095326e45018a4716922c0c5458b5d16a22a9c5998369063208846e78dbb124224a42f185e5185e223c7398cf106ba1abc3588e66890f1334042447f80ce36ba1f6ca811b9e2cba18bce1323950bfe2d684f1215208561d383ab05ca0a42108c7f310d5075e15e83ec835305545bb412d969228745a840eb86ee2732007c0430ede010c3b9800e80c300640a985ac801f075c07585c709f6121c0eb80eb0b8e010c0968061042a115c2d6801d09f618ec330866524d6003c7e487e6825b075c07585c709f6121c0eb80eb17360f442e385cd0086085427d86611f82151c974847f0fce16b422a8ffd02a6006432c852a81d7010c10a81d709f616bc0d480eb025a018400e84570b5a05ec0ab806903421ddc1088b6917123a4c37882b3055e1f8c21d931312e624345778b571666))) (q (q (ReplayFast.packedGroup 6 0x43ac2d2907f09963a0214bd0e50bb60c9c28a8ac116ba04fc59f8b490c1e2bbc5238a0313720a6403186cb061608140078b33261e178c2f291c114da225c4b089651bb2350c4868cf31a5634a40de82970b721834378852d00ce04fc7ca92c91abe252a694c80f1e1e206c3869330912f40dc51885e50bc6291c50189b90a56203c4b7881b1a861c34411c227221d14568da90cc864f2d7409f8b3f1692183c5778b0308da34a41938aa70a2a17fc35f90228a2b26e45018a4715820c6c307851512c2376447588a919e62f6c2a6854b03d61fcc40985bd019a371a28acac106360ed4236860f0f3216ec28a8631122624744a388830ab20cfa28aca47207626e4407886710760c6c1da846d0cfe183c501882303d6239c7ae88a9112e302c0cc8ee302810c9e6948ac116062d748728aef027e2cfc5a48a47140626e411d832b166611b430790f90b66434435f85150a5625844ad8dd911d6350c44983268a2b11b4307896f12da37644758d43112a0c9e5ed855d20b6152c0e681cf221e1ec428a832703323f5a694cb0316ba2bbc09f8b3f1692291c50189b91b862a9c599846d0c1e178c2f290f90b66434469986bf12c237644758d289a67183c2ff903b101e206c3869231124225b4699523188da24546048d289fa33f4479e4dc396062d74577813f167e2d246e186a121a22cca6e1caef027e2cfc581846d16ba2d243078b3321f216cc86886bf1b8625bc4b68dd911d630bc5ed85650f3207949ca51b58d9646d2295c5e30bca28c4858880f0a561ed279ec28521d2483c4a5482388da183c81d81eb101e3d744658947063e1fb42468f3d1045370e2ed91e51666178c2f28dc3099632de65b85aca45b0f2c9a74dcb8d7e372a47fcc2f122a15542ed86ab1d2642043808707147627dc47f8ae8a44f209c2b9521f8f2a397c9ba4fd78ed2153482d81cd039e443c3d8870d07360e4c40a81631fad2fb68b084870b4a132c5f6521d8bfe203a90dc9ab2436005a8d4c01f2351486e38b93329a57134c22d8d2b1d8141de83b8572a4272adc6c98a9c8083081469a920f01060102907c1f905060b0a901c049096d48062698976a243035489040418102021401e804104c20dcc04e51f9899642b289bce67226e00528fbd13d09961a728f2c4d31356360c03051dd9ebe01a28e5c14d0b5944f689e8068a2733e549ab86f1227146d61e5830b050a081416151af9242373a8cfcb4916a21c0452389b91e3a1ecc6a2812ca32b2614490517fa3c6054c7d58486a2db3b5c8da894aa28b05547338c3d075a17cc1458014a23b1c2c24b864ea1b343644b750ed9f9a1afc876510b8802100c8f14cb7a15a32da6e1d0631b86291c50189b90de21c345b78b9102ba01a42ec8f95175a252a87cc6bd205e43b65b58cf0a1cb04fc33c50cda2c24642740c9f100d1235e0028ab88a7f005474041938c0e18140c9881b11ae14fc23784e50c59432e81587aaa18b192c2bf50b194623c3a836c8d70a7d285e2de8a16a0c742a482ec3a7074a053482e421f843e1c34887506189d618b282ec28500d1415e01d80390ca541565cd9190a0971c34745503b877a43e281bc5b721c9354e22e8d53008540d6158911aa05f11bc35e862c8a1b14348454f1d8f6625b44968c2f12de376482590e714a233a45e384e7055205c42858f1d2115406e48a8c2f221940362888579089a1262805c3c90f59400e65c8ad29ffb07543474f558e163d52749c92d185e231c7498bc69d8b019c8cf4ccb95761c0455e44158996496a09fc13f16bd0bfe06e857282cb1054665413f82ca245c17f813f0d9a191476281fd040e45245cd84cb24b62b62762cac115b200141ec8ccb84162e6c6694415857a1b34101902b099645221d9cb4f165e3cd439a413f9d8a377c17f891716922d5c560841516a20fd411d861716ea2bbc4b7896d12e2350c44a8db5025a19444508f7b091a124409f8ccb0d42386429d8b32827f089c5608a47140626e45538b330a761cf415382f710e221cc40d87ed172204fc1d992e09997082432243d396ea2afa17fc16505fe30e41e9814d1d8a1b343508ddf16922d5c5778b510c2e2ccc29d8735127a24ec4968c030d161ed41358cca9eb724c44b84ec5a74605960b28b5e9c4b16f42dd880e9203134c29390eb095316b40bd903882cb2d244808b570dee12a4560891707ea2dd44b7896d1a8630bc44a88a11c4a05947628ad911730dcc45c4ec595de2b045a486f716ea25c46da8ec482cb2b045ae8b57148e26e48dd8aa7081e3bfc33f8e5f23de3fc427586a102ca09ac34c869d102e1344437872d058a09e2712c9010cf522e610488b90c8918e631c86cf2149372630c864e8a0f141c288893f1a8628725f6c7290ae514d624391610a6924065af8e250d8a19bc2548917120219140f2820b0406452426584d300d22a2c5778ac11296052c06c80b901da2d243bc8321044203fc536804706da2fb24f8c0e51eb524062548e250d8a19bc4f88b5c8feb1fd448049f1954e2b0418d83b507ea3724545836913e1372644b896f07261ed41358dc89fe30ed418d83929f2f0fd45ee4f238c3640da712cb5f095219bc9c14a73919a400a48bc63700851f9e5518aa11b9e29ca28cc3b5198512a617f851920721b4436784a9029a1a845a48b5716be2d7457786f70fce) (ReplayFast.packedGroup 6 0x48fe2d382510ae53f7e7ef85f50a85451e032923e9fbf1c4c3e7914713563f7a922c5430ebd096e269825aa487181490949f180c627c291fc067278148f606f8e8c81ff10242fb87ce807f03fc01f52398a922b2a91acbb71b6a1bec88782c90e6d20f64c58e8e8e671bec399883d16dd20861128820a4630a148b68b89129147e6062889ea3ab171c3d387a3079e40ac27e84f3239b4c1c2b94ee99dd212628dfcb7d0b9a2e643d3519f8a923c5a8b6c28521d145162e591750f49450e5cd879d061210da171c2e303c208e289ccbbb18d13c5e77d8f16a21712545dd50e59a8633d2870c5cb0f4542c65be87aa9d0f0534743913ca1270dcc1ec934f1735423e9c58acea107450c849502392ee4332318c3310c613f5e8b0856c827f012c5984041808204fc33a4fd1851a078a7b3c17d02fe0d2279ecb0100962c1278ecb1300962c5a787c0a901a13b8e3818bba9d871f7c3d6843f038631da020c04116bd0ca6194880e9d5f2c1c58c8cb325c50ca67ae83290fd9376e36491f89b8f083c0ef91f69b87486c8d68949051643a26afd10b074d34ce18c860f03e20da46e78d2b912e2482172c2e5074d34a618d8946998f24a44478362987b09f41d24a738b8e331c88187a318ee37840bc91cc925724ac48948af803222ba44bc91518ba3d9c45245eb803603a2130c373040a0982020d3a30081144643381d483532ba471f8aea832b2adc18d8a9c825b2b842ef8ae4808304fc0968041167e467c5ae4043932a288c57587010f663c749694041825a04fc0d489b91406291c5a48b3f15de2d7430789751666010c5608041162a124c1158ea312de25b46ec8c5f1a8630bc44a809b1aa633cc7b685851b9628c4435870d17222a9c5b7819523dd08ae24985af22c20a64751896f12da25cc62f8d43185e24347b685850f32181c386818f211d01060218ac116664394577812d16ba2d2409f8b3f0c1e25d45238a03137206a42aa867f0aee0104751896f12da37646a18c2f112a026c6a98cf31b9628c440b87f910de08ac553857305fe03949838d2b099601a473f894b050644e2115c841063647bc7f888a9015e05042a98073001609e204dc915185e33cc1154041958216bc8b085c50b921b2c1858ad9001e3a8c4b7896d1a8630bc695840f040a357c020404396664394577812d16ba2d2409f8b3f0c1e25d45238a03137206a4021896f12da376462f8d43185e354c6798511013617ac58a886b1eda333c0778aa70e1a154473985ff1026203c3f9881b0396062c4a5839f1c9e2eb22f5c1a9169204fc59f860f008625bc6a18dd91aa614442f591451296225c53945eba1ca04fc0d48b5d008625b46178b49167e183c4b78d431bb2354c288809b0bd61c5438b91e30366420a2f5c13f0352010c5a48b3f0c1e25bc6a18dd91aa614442f5894b02aa30f48858ad8813716bc8b087990d960c2c1d78f3c808706a4096813f0f661edc37883ef14e6055473391451f56393c8b0839f008606c404d85990ad929ce76b916d12961b2c73f84d322c234ea47fcc5f1a8631b40778bbb0b09225e459874102a6486a2f5c28d17963b0c34c84d100c61a848668bd90be6079404c92888a23134c695814d0b9216aa25fc097012228ac229c49309690c9e2498ecc8087010c4138d3b1cfd0a5e8bc905c835319fc096813f21ca26e45018a4716922cfc5778b5d1606183c4ba81a9154e0a5c479896d0f661edc37883271d462b02193c3ef16062d745778b3321a245943508b15228a45b214bc46d0c1e24546178bdb205e17fc81d81eb101e204c4658f5d097e229418f87f3091a114a0d4cb5d160606a45608ee51606183c577846d122a30246178bdb03ca2ccc2d987990aca2b641d780bb23a906a65ae8aef035223cc4b687b30f6e1bc41f790630d9245b48b29145162906a61c6832b15de183c2368a4713722454617902f0c5a1a840d48973121a2ccc2d987990c0e05a415641a98f661edc37883ef22da06a456c428983d6302a115cdcb2161067e1e18dda825b04fc8728a03148e2d2459f8aef16ba183c1158b510d561c041448b03052e2a9c0cf8ac11d5e397c235846112c2258c4ad8d431262300c09686890f6a144453984bc833f2d4428a8b490e02183c5778a47140626e41c688ff124225b40968cf50f6a144416a819f00f2206c43783268a2b1cac5b585fe864f1aac0ea8bc50d160ef4497880f1bb233ca14bcb490e022d742ed829715823a4c898429796921c045ae8aef0bb623fc490896d194e1ed458a83ef1cce0a5c8b084871e524c0c2d2857302a6252c8e08729009a130c960429780ce08149cb8ad885132d245a88701167e2d743558a47140611b486890e1248a29447c98511033e244c2f58be105aa33d2115cb5d0bb643941938297154e1454560831b112e458424390eb0b4a04dc26584d100d2051c0a591e312961c5c18282890456486c1f786a1237d225e5608aa7027e2cfc5a4860f15de291c50189b905322ccc2f185e5112e25846ec8cf31a6616e46944d3392b6224c4b0887d166617942f182990cfe2d245238a03137234a418d83b507ea330c7108ff10e1a058403c833f10de400244bc5e3154e2b0418d8a47140626e42ed840f0b5e16dc2d390b10a5604dc93c896c8a2b176c86686cb061647947e84297864e176c09f829722c2)) (q (ReplayFast.packedGroup 6 0x10242ec88b9030205ec20781b512c203b47fc4253922e1ff4020840704a53bae06691f89d934bec08f91e29d630c8474ec5b31dd5324e6498b149887310c3d54e958b8e48fa6cfcafd13c6289c6cf8af4899b022400e84cd02ae16b2748ccd30b4e0af46aac17900d1345e27390609a2b2a7c3078aa09a2703e45b74c95992a256a653c6b9170930ae30c847297db43ac23f84a8974725ec54c44a989a643ac25491a893db2fb44f0c2071f11047e999811f0105094e33d8303122e06842ec818102f6061c12984350b5a1a4c87a497f8eea01022a3c08b09a21f4c34f8697051e1b3c00f8547265e3a42471c6171d611ff62e4916120723e2415886988fa713444bb4745816e19d2376c4d113c119e624b910a87d32e5c15983e88b130dcc9914411968e2ce462d911483af498470141a189962e8a073c309086902de02080e716922bbc05b841116ba16242ed85f11bf2068458a8b331d3a2c0c8b285b303ae1ff447945898082039c05b84110b121bb461584110e261b1433c46ed81ce2bbc5a48041016e1dd458a849308222d743378a8b1d122d440eb86170d421b9c676814d1242169c617897e8b130104208874b0e8a16244f68679a146479434c91e3051a27a22c4c74b0082104465389ec816f039c02080b70bea37e438f85890dae1f4c6898d151736172c15c92448b13039c5778b49008202dc2f88b15092637e416285f70bea176c560866f1516245c5ae937d0f8e2d4430b832119da2b644908927185e243474a84070cf221ac2d788e2816f1bb45818ac101ce2bbc3378a8b1692245c0208d550eea2c5424985490b120c841108ad91dc6478c07f86f10e2602dc8ca8b508b132b0438e87cf0b122d4419082210c2e261481446ed80821bb43a0c7d314e51bb65a4804101ce245c68b8b510c2e2b04577866f15162d747648d550eea2c542498ced15b2248462e8ee323c603fc3a0864503ca1bb4553836917cd3b8e38f84070f9d3b265ae8b490082039c48b8d1716a2185c577866f151602243ba923f162a16bc2e484930dce33b432289210dda4e9a6aad37d0081345e38986c50b1219143e787750dda3fa20d0c0410be2104433789170342075c36d86e722c228042b980e10b31104636b84109857075c36c87411a2e30ac3e749ed8e96075a4f4c40d1cce0202208c7d30821238e18387990f2a0ebc350843b086e4c641ba854300ca07123e3c7130d8a451c7ef869926664c548039319051d19e63e386790b5e15cc2b68599024e0494070843d08720c341f546798f321e5492186790d4214b498c47c7880e478a0d0c5f10e261b1434c89d510d627720bac1a102ea3552376c20b22c221aa346c61715a919e650c83b511c5162638986c524f6143e34c87ff0c89039e02085890d1a039a091cb9b0dbe425a073c58916922cfc0208b5d13d2176c2f88df908162b643ec83071d921f1c33c8123154e0c64073412387864f3c8d840e7808227a46fc8ad9060e1f645a48b3f16ba176c2f885891d3a102c76487c70cf22a9c09186eb0dda13f427985730ada436c0738125024e10f2091c0410b1227a46fc840b15b22d2459f8b5d0bb617c474e8b51148e183c2878ec90f8e248447986ab162a003c2b9812315de02ec1d7849313da16141ab86529d932ccc58a8b030b662e945774e9d9b0639fc0a6803093d32d742c48b3f1692010456c87d9080a1dd44f48b148a1f2454617892d0a1d3a26268928d1d122dea65bc4d12045329e26891e5196d16269d18ac116922cfc307804116ba2b643ec8775162a16245818549194e27a42ed8df9058a0c8474acb030a92229447988a91212280c59985b31bae374424b86071d1e34840c78a34994f2b04204840723c60c8438e8b5d115225845818b330b66454476a8b510d423a722c4cac100822b645a48b3f16ba1f643ba8b150b1227a46fc85db1d2a2d44764892116662c546538aee9d932cfc35580411bf22d243078915185e354c6748795075e16bc0914ca786422d2459f860f16ba124c6eb85510a9e2d445238a031372329c6368703044a48545dd87ed076e161462f8f2a9d2b01043ec871f060e275433c8e7f26a64f024f4c60f0f9e4a1c3898ec9124116265998b5d167e2b640208409080e478c3ec8df924964a345a886ab0a062b041908775162a2d243078a4713722bbc24989e9247e49e42d788f312423b544638c6d0a9e15444b08bb50b12178477149e99d2a27a290acb4909262d445ae8b3f0c1e291c4dc921519d211844b08bbb18be22a42c2928f8aa217845da528d9cfe26aa764cec916a14a260d5923e8653183c2d9879912c23764817895b112623ac2368bdb21a215742b286bf0ed2152c1ca839302c2073c19452878f9e1bc46528aee9dc72c5452389b915de124c653846118da3b8c2c24ec99d261bc43e7412380821f6420383070cf210dc21d8ec9024615ca93ccc2f118e16bc74986f101fe48fa8b7ca3b097e288a465c017003223e2346d16f17361b7c1e88d148a1f231c5288ce90d56439c01584e7075e05c415483a5101e09ac465868b0a1e1a32936d25715cd1f1e2cf87c6a3e347c45a9525796722bec8b28b0ca4a72aec5598aaf24aa333a80acafd15ea36ac56f467980821dd480a856f0b3219e40e1924f86fe10f2925c5c9249549362058ed70105492e2d3814713d2) (ReplayFast.packedGroup 6 0x1dc44e2402d8a9211b46d58f9312421adc35a802c998f317c6a1918f0b060d5c32a452b8a562b124e2c0f3138a2d0458288d9966a2c5c2a4860f16b2292c50389bd15e211b4249853b08be45a469c85dd0bc2230445f891517c22f6c3168dab0556236252dd0d90f65271652d80f30462331c5588aaf157211b44e24cc78eda2a32465c01511952a365468b42971f03cc33b4a8d8c1e2d6c5838b19166e1acc7584a5b81e60d8c295d391157d0dbe72c8d0886c70d8c4d48b3d15f62cac9039209161a1bdc2a48ea31ad6330c4b789730d760ee462f890d1a4220f21b1c7af1e3a3cf402589b514862cc4914852a81e708c43368673009e1db40798abb150a2d341b1877124560014009935d07ea0c84533896f06da2224835436381e62d2c118877115fa08c45748b2d0eda2d343368b3908da48ac587899711ce300c9ae40f384621db4339804f0cda03cc5798ac506c61dc458c8493258e2c6454780131b020c841108a7112520db407a908886c708c43b680f3160e2d8459b85b315e619b45a1846d0c1e2b143b883211d5d03ce11886730cda03cc5618af10ee22c5c2498b351682183c84b8a8c81e708c43b6866d1c061dc40798ad10ce619b43078363156629d45578ab70926177c8308eb486c7013c002801315962b1c53b849307ea2964190836d22022b3a009c0e306fa164c00940f38462380c3b8876d0ce619b40798ae715722a0c5958b0d092600147d48a6507ea4a0a079c2311c061dc43b6867301e629e45728aaf15c200147d48a5b07ea088407a836d11d2351c1b140f38c1e08c470186730cda1cc4663898d14362acc53a89d7156e3ab424985df0e1a366c5488ebf01e6295c2c98f5106d233b4126cd5b124103ce2ef84930c1e011c1b780f31226256c42f8cf31f9a39cc5c7824c9b37124c53a8fa914ae41246764cc784621f84701876d0ce600147d48cc7161629f44ce8a5f07ea366c1b6846b17ba221c4458889122a30bc5db896f1f9a28c48114cc78926331c5298a810bbe3e144744cc78926183c7f483f5044233b407a836d198d3fa6249909714c53ea60718593217a4d948b04f9786ee464c63dc46d06920d1c05d81e518f532c62498cb09c0708c47d49007062e212e5598ab1155e2adc9ba8b82862f1cc418b899514462b9456f8ae1025a14ae46d8ea2862f183c33982c30a563fa418b89611112317c8648a7d06da3e5a18bc6730c1e0b0c18b88f321450c5e339860f058628c46e589151c06323c6798ff32046212c814896f0bca1f2c62f83169fd319cc30782c31242249c5db8915185e380c5fb88dd121a25c46478cf31fe645bc0238fe90f96124c68d4fe99462372c7fc803b1fd10b0e5408b0b15f2124c2a482c28a57183c339852b12c2256c4b28dd91ba6317c6a18c03121a323c679916f20ae39ac8648a7d15ea087c7e683f51fca0ee4194452b8c1e19cc29588f31242428e4b690a30f9643262ef8316a14728c46e5860f0f2a1af4811802b005226749d489988a57183c33989151c06323c6798ff30a561f2c249909791d241866a28cec8a5728c46e5852b20513fce7f98a7ca053408c4b9890d12de222442585e50c0e063c110912ea04739ac42588e914f9212e3079057043e33b4249849114562e4a295ca31124e2edc5fb890d12e245bc73587f9109606fc30385df13ce14aa803c77104613fe65188dcb096a12cc04b846d13c63fa62958d849f5308c433689a913e62b9c51b8ab91656481c7d4920924ae23cc62f8c2f121225bc6e88d849f5308c42bb8fa89e572b5438093129d9332947498920808704b40214ead956632945db897125e938068a88b6b1d49366e02383f506da366a5c1c5df1749026e6fa8af915ea2ac44cc8a2713c62b7c57d8b070ffa177c682897512da026c5c1402d981200b46964bef93a22b8458b8b1115ea2c345c3846d1e5629424e8cdf517de4c247008ec91d5232944908bb7122a27447ef854908da3ab44534fdf87ea2ac2016c02d0ac13cae4898be10f852fbe2bb8df5261238045f78ec994f22bac56f8aaf0a9243246e74bef97de3292756c321157138063fe89e119961c042a4849305862a1a5c3cb190e022c425c1cdf5194a24845db891512e21ed498e846d1d5927b689d8aaa93c32bac3808af292ff48345a147fd95fe1c04583476b8eda08c2237cd43194a2b1a058c3210c1e1524453876b17062edc23784670c9e19444508497044e2eec0588b6e8feb171c20947458dc24382016c16f005917b61b48aa685870c847dc8cec846302dc1188b5716a20b0c577897f16ba499c5a445478b4a38042d6446981ea0db41b042c38e8a4ddc0204253840e0b0a118c74500824ddc05b867b0082094c2d284cb0b4e2dec8758ad90e8a245c118872723c6051c4f080688463132c76490390d26051c0a591e31296101c1184253816e094c33d440986d23052129cad90082094c392872723c6062c37885af15822d743a28917016e2d5c5a48a0313721ebc4f68aef160625fc58a8549092622e4553840f08120c6c4b0895b0a6214ec47588a91eae17b47df861b0c321fd2204c5491582291c50189b9154e103c18d896112c623ac4548db51a3a11a47df861b0c320a9c5c34253816e19ec3a289170ffa2c0c0d085af15b22d745a480b700822bbc3ba8b150a92124c2a3825323c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10c1cb830f0702151c4aec187030210fa2a3ce7f0bb2109627b8762872f1dc41cb8043009e10941c191f4884b11fc3c78597084a176494691e109e21c5c2d6854702ea257409544258386061c0c28439087e04ac8ff830708490e5e0218377072e1e3a35ac3d71ebd0e5e3b8837708fe16bc02785972392019436484f103424a348a493630d3a16b42a386f1003605d4135911b026e023409583af01760e5c55d8b4b19862d321cbc231072e0b0e5958ab715ca183c1614397872e1ad455983f516311ad668e88e718062f8468286b516850e5e1cb8ab3162e267451589e7161a0ca457043979a3a239c60188931a0a0e5c5624787a45e4a6a118cb051562330c58340438462010c0d28d370b8e1e1c2b785a70ada05dc0078b7d276934e6249853b1a71332e2368cc6899b13345a341a584621db40d24a158b962e6c81582bf0f4906960218231034a4ce433893210ef610420cecddf1f0a185c0ce896f1f4a2dd484744119f821d1481541a584621dc42084099887e47fc0d280988cef03c46ba441188223d4402182310cee19cc5c78a1515fa2d3459c8b2d15d2309c5694a159ea22e3c0968ab915ce2d0c57d8b2b161a0fd450a412d825a1dac56e4b8f968e2c0459e860f199519de0218677171e400a613c7310eaa1f7470e86a11bea377c869412d8c1e1cc43aa87dd1c3a1a84937866b025a2b1458c8af31966309a096cd7b0c1e04b423690d31f262c2a096caaf15c204b48cf4d7b95ea2be472890149aeb001455d4ccb962648a4910919c81e303c446b4cc79fea1572078c60f000a44ac5588a75155e3afc55b8a5708da03c43b48dac971f08c402186770fb6104446b860f258e2e3c00285af156649545578ab72206124c2ef8ccb1b8131e65558af3151e32cc8274b8fa58e00145598ab1155e2e0c55b4411808608c45c7841106f6401c31c8abb15fa2d3459c8b2d15d22c3c91583f508da14ec2a48c6712de25cc4758dd318be24342b084b71da6156c30580bb008a417a31cc23b01e60cac33c8c790c712e3e118804301e62afc5a38b3d0c1e401c5c78aec8c7318e47534c798fba424c4324679998e0cac8a0863915ce2d0c9048afb1e5e2c3231ccadd0dee19e45598aaf0c722ada33cc6f70c1e2dd44b78dd91ba6317c6a1916f20ae4054327865118f235d40968ae10cf23a3a6bacdd908da2f6c31682ab039a0c8482d88a8998f03cc55f8b3d15da183c5c7c0f31602075c58988f32452459250ac549196124062ef845e8ed71bdc5638acb159e18e67288daa882308c402180f30ced0f4e07987dd06ee462a127cddf07a503ce3ed91d31736460a021c76b0462010c55d8b4d049e19c40798003154103ce127823100862cb477380f316962d3455d8b4708222d146ef939a8823093c11880f30ee218e2127c0f300862d2c5a68b47157608c459c86b3165a093c5508e5f12b6300c3b89386849f010c5a580f3168e2ce43598b4d08222e3c1278ae9168a377c29d8e931ee91046118876d00862aec5a683f501e608c45968c5b08223b9c3b88b0f142a49f2208c043165a03cc115cb4b15fa2d1c59c841112c237644758ae908da444a021c76b04621dc4118822b0ce2010c0798eaa8ea72adc9ba85df0b2908ae11887710ed603cc1158b5916822bc45b08b170926380c63846b59b562bca115c0431ea203cc29586b504562cf45738b43161a0f9459583f51ca21d4c3b28ca484573d44307822b0d66012c4e08a4f15562c645798b371cbe124c4b08c5f1a8622a46528cf70a9e154437c8bbb176a17842c2422b96b62a94914822b076a3a8c2d3896d0f1b04dc8b3422b96262d6c4da89ff14862bb4914822b16611d4e2498a3713e626a49b0896f1b4a331a266cb1316022cf47bb8aec88df0ba411c43e996b21bdc5b043e5967a1bdc5a142ff89fe1bba021c2310eda010a0cecd4308de1f0a021c231033a010c48b80f30ee218e417f878d06ee46dc1f242ff8086245c0ce82310f023b147eb404384621db41188b8f033a03cc12787711bea3a9c6f7922505fe377c0218ec91e390bfe5ad8af3163219ac764424f84620dec079824f104e41fc00785a508ee1bbc2b59154849f08c43b8837b01e627c4266824f136e07ec91b87810ada17148b09193214a4d6c9948d7b07d1093e17f80dd049e4582266c9bf099a12aa335cddf0de62d520cec2310eda067211acaff15be2be46ba8af4833b08c435a867112024edc48082310d6a19c407992fd1bbe0f4c0ce899514462b7c5578aeb046a1a941908752833b377c1e9819d0cd61a946ef8f3521ae3cec9734f35977a38620cec3d3157a27ec54391f1165e330c79a83f506422dd411083b912de25c44b988891a8636d448683651db6195439e8d4d0c1a06741b6849105e628d21e9cb4f151249fc1e94eb1a3263d9c21c4c919922193a756d2fd1d62377c7c286170d4a396475682c31f8a435c57a4fc58c2e315c4908bb7185e24b44b887d71f8a1a2a7c2cdef16221d9489f4eb1962649849149040920308c43b889009c07394459a49018d6a03cc31cc2310ce2013c48b87830f02240476286390c8a080c8a484d10996380c034808701063d9c06c814b01663abe08280b89cb304b411a8d6a9c071cb42874d9b9a86317c57c8af50bbe3db26adcabf162649845768b31138b0fd465846b58462) (q (ReplayFast.packedGroup 6 0x2d8491785491e59026e021809b1b5a08c41bb876d098639143268b0f0f962c4c58c87538dee279c515899d1566330c5ba83b7077225bc4b68d43185e365c3ca8b110d421ae474b8641102629f41058cff139e46a430c895501421fca326cd750086026c2618ee71dda1d4c6ba80430136130c773864d1d8a2cb2326c043013608c42618ee71aea3bb432681090a921bdc5ba896f12da25cc4758c5f1a8630bc4868bf106422614597804315ca12a4249925d0ca93b9e3b68b071dce2bd23fbc5510fed391610190a697e33bfc2d985df193628c441e464d8a92193455d8ab7157e295c2ef86f71c8a1eca326c5490c9a2cb49158ed317e223a2326ceed0dee2dd4190896f18be22242a488a91d8a298c1fa80f50b0619341b24eed9d8a2cc2773cab115fa2be4764cb0111d2366e4b78adf0dee366a6bac76d09862d345628b3719662c1c5ad8ec906422c1c59b85b3149e282c4e08b4d23fa2bcc2ee85e10a76124c6ba4ec98642293c50589c101ea02fc479858309262bca05fc5b3181230bc4528d1d1e7e186430d80bf0fd9130e021809b1b5a08c41bb876d09861ad437385d91d4f13ec31f445388a62d3260dd06b14a508c61188b4b160a2c5c2a48ea716b21db45b0922f1e5908c604d80431d4e1db41188ab1156e2acc7628ac484633a9c3b68231161e1f2c5898a9916321bdc28c423181363a9c3b6804304622bf45968ec5169908c604d8ea70eda3d4402184530462152476289a514662cc454e86f707ea1ed44b68895185e25bc1da8cc30b7a16ec60d4ec58a9216cc2ef90ef26be3412118caf9152e2c041da88e90dee08c44b685af112a414a229c00504762cdc65989c114162c1c5558b5b0b66364c4b088eb1ba622a46688fbf0c32186c3f6880900922bcc29d84529d7f2cdc9688b550c2e3a7252eca5d160d3a9e7a8809b0c46010c3b68da51d4e2aec4d689f715fa316c5968b0f15422d342ef8efd11d1297657c8a971fbe29744748d471b793a9e7a8876d1d4e2adc5599255158a3aae55e85df1e313a9e021809b1b5a1db43f08ea707063164187800498b30e5c2d285a725d2316431f8f410dce1d8473882ed0e5d3a9e00287e1061e0e041cb85a50b4e31644b48941087e18fc0bc86e69b4b36946f44e0384120dec8534c1b913a306c72f4de98d8a18fc32092e91efd36b656d8ad30eda36b46f48ab1156e4dd45598ac5155e2afc2ef8d3e9bd32b3c021809b0eda1a345644dad9bd21db404d80431bde36b455b8ab3158a177c7958bf124a536b6021809b1bd21db46f78ac90d1a2c2c2a483211b5937be362863f0c824ba41058203229137a63b68de90136010c564868d159d37a655b937515662b1413f85df12c2317c9294dad966e3cac597898512d93696362863f0c824ba410381fd229135d6051890912c218343ca8a311dfe06fc35c8eec814715244758c5f1a8622a468e85830c32186c0518bbb0fde195437d8b6e979b1bec51a44a984123a5c5e686d1095134469748cefa6c61ffc34e468d8b662b2c56e854921de23a2278cac9159e16cc34684f10d8a1d9431f845d18e51a362d9868d09e131ce639827e992b1a34454438f8a92183c1c74c1b8ff2205c420886f11120c8471088a9072602ac08b8227225d18ae315833e9707183c443888b111222945db896f0a9e154488e8c6d1c362ed21c7cfb9170508ae1b58a5881371db404d822b027f2cd45958b2d027e2cda115c38f013608aa606cb4d135a2c3c91585491d3a15fc3148c0c949b42fc3b28de893b30c6c1b58ce0871f026c3b8838f15862c145a08b61162e48bc1f4860f0a92212e78487b2871f026c295836386c62a32075cf3d15f5026e075809b159d03ae04d8ad30ee203aa0cacac7149a2b52078c2bd00d103ae04d87311095026e07584c301360d9c1c083831aea03c459a8b2b156e2cdc54e8a8124ba27641fa90ba81e33d4498b838f0b6603c204dc0eb09861f84021877101362cd45958af9156e2cb454e8b0b032a183c2a48efb115224844b0921307422e0e2a4860f114e2eac2368dab23b618b4378913489db1a843ac409b81d61dc402187e10986026c55d8b4b15fa2d3459c8c5b154235d4587922b063615241879067226625b4697409b80861f8407584c30b4e169404d84ec92bb0dac688409b81362572276c1370fc213b44aecb4112ba2d82276cf5109da36945c1842507ea32546c94b8395322e0c54f44ed95622c1c57a8a9709da177c0db8cee813716cc98b809b061e132c26885430ec61a443b044ed960a2ac45838af5262e0ed42ef830f0f3244cc21e895b0de20fbc60d44c38fc2010c1bb87710f1e169c2d2859704a2464c26584f309da130c3ac876305c21cba074c0b502ee03a2128c349024a09440d5843881d703ac3f08ad3159e1dc46d64bb38ed22ecc1a44dad8e6203ac3f0884a89e32a4c18d84f115b52e0e5c18a9489e309fc4b09239115103ae07587310ee213c26d2cb431966332e5798bef8c1e332a4aec60f072113c65678aad09e22b4a425caad09e32b2456d8add07ea2b2c6338ad11322287c46d442590962ae2075c5af01d60ddc1c083830ced03ae02180eb061e0e5e0ab895d0bb1055e27f842481d71dc41cb80eb17de35d2075c043072e1ad42ec84ff09e213dc2d687590ec60b84397808904a2055c00d80ea872f) (ReplayFast.packedGroup 6 0x281e1958ec508a525762ed8b0716021bdc3d9896f18be4de248fccb90bb60cac403866d09e20012403cb41240e49b41da880689e31f841c0830f1d3217f40d9891e84ff2ab413f8aca88271ffc34c427f8eda0cac27880050eca185c307827f082619c466d913f16a9104e5a18413167909fe564860f0bb609fa46bcda715c909fe13f8ada89e31db4307832b09e2130c6fa88d70ce635d2278c32b000a19cc1958ad109e22b6a47ad339228237d213fcacf0eca0cac2d9827f18e62fe44b0802b115b23ac62f844f0afd1dae3b08df30eb5141623985db0a0a27dc5968afd135a2c3c55d854906362b4c3b68b4d1df622a4455890712da258460b8f9f0ed6097c64d8b4a8ed7450465c8b451a122d1a282c4730bb60cac69488ad0eda1dac5598b19133a279c57a8b0b16261bdc3d98f1712de25b44b8854d0a9637646a18c2f1b6a2e8c58b93390eaa2c343508c2718d231c439a8ef10a0a3ba23b5c76d115a176c3b58ac50b2a450418c88f48b2b2afc9ba85948ed725742a4876d115a176c18d876b228222a4452896f11e645942ed93d515e51dae2ed876a92bb1db445685db16022c1c37b8d9b0f6522b62ed88ad24aa494c72088f2915b0cac503895c8ed70c6c3b588ac940f0e0c3f0876d000a0c3c3398e990bfa06cc7c9495d865632e42ed876d14ba257458c8b17184a25ea4aec95d14c62cd41da8a3892bb0c6c7eb89bd1496281c5b08a6f1d5225727ebc5491a213f166908a7094bb297457a4f7f802a00647bf4937802a006400b89369eff005c4a94d29955a11cc56585db06362b245d0c54922d62b1a456d2b315e1130e33684c28ed70c6c2a48d111742375a297c54f092a375a239c09916062b045a48b15034a1dac307861716a23dfc1f9cb331406291c4dc8b5d0b660ed430d86190c1e15243cc896112b625944758c5f112624344cb8f9f1f7e1fb43f987ef108a22b441f8c9509c2113c23985830a5e02ac1f991ee8ed702645818ac11a521daa7cfc0cd0b6a157a7c9c1c1087934a65998b150a922d2452389b91a222d74694891311ce3e4c77d89211f724adc59f8fb51f3d3ee65af930f0dee3c5a7dacee10d6e2e447b480cd0abd3e7e2a48a03148e23cc69c8bf31f3e2dba35bc6b703e62f627cfc6fb044e19427c9cb33162a15246888b5d19722d5a7c2cb5d1eff336c59f48118e122042331c66324e13df677f909e9e071ebc93e47a18f4238ea6c2c3d722a519ae398866a99373c0c6c243c186d60f02271cc9b09c5256684089589ccb39947cf4f758056411a6cfc9991b3d1f1e09687c69d0f3a1c0344f5f82aa44da227c03b089d388e8408e2284a30dd41284f3d8bce430a657c497195d0be604a82f88f431e848cd4f3b80ce456a79ac22122ad29261958a489d1317d47444f2f88024072673c06719cd26be03389ae9e5715ac9da4ee3803e471a670c31b19c13b4e393924c84c30c24130466b8c9219aa755c31b267536b63ec8ee28a1b171c2b644dd89ba1432061c08b018535ee26e908a9a9f15ac857405d8582017269cc8f30bc203e47474d11863616cc8218d92992b15245c586050c1a17840df49018d9a19023b5c09915b119e60c681408c9b177c71f412d8d8a26aa052c0a51815026e7a888a881331dc404d809922822b4c326809b013245043b6812d0086336c64a914115ae1dac37b8b7512de350c33c8d4f15a11dae5588ab715662abc4808ab88827104c3b58afb24123cbc5734cdb8d9a18fc68886409967317c7694c9595a23d445568cdd159249f4565896f0a9222a43078ad28c731b340b28640825b1db404d809922822b7204cc771013602643ee812d15a506766fa88a4825b18e4021809b0eda193404c87dd192a2b740968cb304120672659c5a525d2190a31cc09b0c9a1db404c87dd0c72325604d80990fba1db47a88add11ea026404d87dd15a6026404d87dd1596026404d87dd0eda193456e8ddf16ea25bc7a88ac90a9232525c7d261162629ac9148d2091eb2aec55b8ab324aa3aaa33bc4f30dd118e656e8ad70c720672096c12d0132026c3ce8b9b008619dc3fec20b0c8119de04c809b0fba19343b68aad15ba377c56b8ac916ea25bc6ec8ad115aa3df45634413961e1dac586424f960e19dc5ad412d81362e6c04c879d0fba19343b6804308261dc456e8aad1bbe37d47a88b7512de25b445481d7025a093a209c641040e4c8204cc09b0826026c02185cb0b9a026461c88008133026c2e5864d0eda010c04c87fd06fa285466d878e8ffb16bc7a88df50ee22e3c12786771bbe1ff45ba896f115204b62a48b0f025a2c323fecf51171e2aec0968ab88cef2d0c58c8b4d166e32cc69c8af2849f2bf458387fd1af62bea04cc09b0b9616bc326876d01322854815923307a640ac3d286a11bea2b24568824f15ba377c33b8b75158e434c55b467792da3ed447a424f96b6093c5a340998b5e1db404d80431b5a19dc5cd875505760afc2e58c190702450c04c82629b5b37d43b6864d0ee236b2773c6a321a536b67a88aad159233745658549114a251c4b688e724fa157c53880cb155535d63ed8d752205130e3ed84c28c9b026c3ed80430c9a35d62e585cd173631dc3d282b917e31d8c28e85428c9b1f6c20944c38e8a1b5c400409b8ee2026a118c27509bd026e3b684c301362d2c5828b1716b2))) (q (q (ReplayFast.packedGroup 6 0x3d405f888706c1097e2d9838681ff1f6438980ff0f8d075e5818b33158202c495b8b5d0b6615245a48a03148e26e419088a5128e331c47989071242239c4ad845d0abe02ec0eb8b571d3a1e6477f8a310d720ebc5c891d715162fcc3998cfe83af2b045818549064222944438b4903ae176c0d286430c7e082410586d91516464c6f38221069229b41b38cd683af152419088a507e502c65a48b3f0c1e2c0c2a48b331406291c4dc832103ae1f5465c91171c3a325c5ab8b9b16a21a8414c86f30162229469c41d786422cfc3078b030a922ccc5ae85b3198e11b457741658412391404c410b8d9a059431c89170c89026e03f8ad8813309a413282dd047101fe13f80990bb611cc03f88f501360ddc0858afd161e097c5a5876d169a075c6048c2f1a3a1e6405d83af0691075e4b6935c821711cc13f809b00fe23d404c85db0c1e185c3b681d7162e2d045a9810b14b9075e13f847300fe075c3b686170c1e1d941618ab315622adc18b8ab885871db404c8e5d11ea393c30b87650bb60d8c1618b1916261f2c58886f71ad61a844c193bd0a1e2da434c84cb0ffe30ca161c2c30132176c18b8b371d460e464b78c5f22ca2b9218bc0991cba393c2ed884b1ab61bdc6d3913f1d8a396448b86a10a1d0b0e1c88af483af09fc239807f01361db430788f50eca075c5598ab726ea2b1418b8ab883af09fc239807f0136075c3b686170c1e23d43b280990bb60b0c33683b716321f2c8778ea2876f19b46f78aeb16aa271459742c3961a2d0c59583f519622b9a0ebc60f24be2bec085c66d1bdd026e03f88f50132176c5508a9115322a5c54e868d15522a942d98d3f152901fe04c85db00fe2bf458785490eda2d3455d8f0926b901fe04c85db01360f4c085807f0b2a2aca03fc3d30eda042c04c85db03ae2c5c5828b35137a292c5b083e90a921ecc657896f18be350c03f8a070afd075e3b68099021639741e98e4f0bb6075c5158b19133a279c57a8b130f963c7437b8cc31ad60c847518b0d076e0ee435086b90d4a25bc4078b1111523d7428781cb001e1d4a0ebc76d0132042c72e83d31c9e176c16183910a92109433889171096075c756850f0dee369c3508e58884b1524212884ba3fa2d6a212ceed0dee212a1c8caf91d922c1a161c13f151a03ac2a483211dea23a2085c76d07a6042c5599255156e2b0c9ba8ac505860c5e558866d21de19346f78abc85871094562410b81321db408585fd0a52146c5d187e11c9e0f4c2ed841913a20b0c58c8b0b162e2c34751831712da1d6461786a119e10b0e1e9876d05860e424e8c66d0fc20ddc3ac86d91d621b9a161c10b01321db42fe85290a361f841bb82c30cda1e3c74c8759061a1b646f3859685872e8c2a4876d0132176c4e8867305860c8445589471bae22a460b8bf712b600ec249916f09c62bca4e8c10b01321db42fe87e107a60ddc278878f0b2e361494689d082172e8c3f0876d07a60ddc04c85db036606c40d38439087a0ebc1eb91931766042c58c8b170f9630943cc410b82160e461c88b60976719b4373863f25d213ec7b0410b861e02642ed854902160b0c02785b302561e6405d8ccc821715240858ce514c5042e2a485b30f3225844ad896511d6317c601890d1a3a3a3c7e2860702163ada5d1c76d07a602645838ba30bfa2c1c04c85db1fbe1edc4b78c5f26f202642ed8b071fbe1edc4b78d4311120c8457a8bb315f619b409684f115fe0bf45e9857b06c92ece58285db160e3f7c3db896f1a8622241908af5062e13c417e83650af6194a5d1caf915ea1f841bb85db0366069c21e8fdf061e1edc4b78c5f1a86432456f43d3a67245041e94ba192c2350c3e141d783ae2a2491090f2813702642ed8a9115322a5c2a4868d154a1db404d8aaa8d1b1db4002867309e111ce5698aad08e609fc3468765159633745678add19622b1a346c68d15262e843e89083082237d25d0c0990bb62b2c5648acf15b62b5c2d98d3f158d1a363b68a9301e62b243078ad10cda2b3c3468ada88e72b4c2398aac940f12545dd8650936726cc4b7497ba4b229da239c473159100b60168ae492bb23cc4908e8f17762e32239c0990bb611ca48fcc09185e229469a8bb291af358c6a648ad9e123a8a239cacb06422e8220ac6a10eb50fce479916515dd09fe13f8ac116922c545818473123e183c30b8b3f16a2235c4568e4f07e61b3465c8983277a1f3420a48ad967e2ccc2a48ac11372176c19592b716ba16cc2078bf9115a25823e3c7d90f8d247e13f8b3315822c0c58a8549169211cc46b895d123e32e47dc8b56923f247c599495d86362c542ed8df912ba4adc65c8b57167e0b142a48b491406291c4dc88ab128e375c60b88dd1226125c7478fb51a25257658a8549123f34445ae48d784fe2b62403cb430d9a2d5204dc6f70f66026c4b7450598c225ba229c3ff0f1d09fe239850504fe114c47a8ad288a709fc5878afd165a2aec3b285db04be2d2c5fc8d9312c22ba44758c5f132e12b42bf427f8ece176c195860f0c2e1db413f88f508a6275c559898d15622adc5628ab9157a4dd477e87b30dee2afc3368da488a7183c3b6827f123e176c2298b1916262c5c37b8d6912f5114e3b2876d04fe183c48f832b000a25743b385db100e19c452e8453140e235c5984a5d8eca2d8451ccf2d16b1) (ReplayFast.packedGroup 6 0xe7e68e858311ce23b42448c031756116c22e839d169a2ffc5a1439d9bbe1ee21a1c2150756019c03190351221018603f83cf246608145cd84c3042a321427e84f302a616942ca8e4a806701fc085803301fa1db403040fd851a0f2c8ef8715002e054c1d58ddb21510186085803301e602c403f83cb0a7a01840aa839d05d2022407e83cd01b20e7c3bf83430f0645b41d383110a8e24d21cfc3cb073a02240aa80fd079a02ec855834709960ebc1cf90da8b071524656453d80fe042c01983cb01e60dec8da806102aa0e7404480fd068a0f3491990ab01760ebc36484cb25d60e7e2d78ac91a3a23ac4b0930a873b055420b8015073e0e9c02e89aa868b055404480fd079a0d14874889b07390f360aa80b91d723d7a07ec0d501fa02e2030c07f021600cc1e58951274201821e5c7170516477a030c4d3021600cc079807f079602247b080610b5e176c44d83af215213ec4df84890afe4c3447943cb8032105c946806520c500ce3b68032868705548548343099602e475c85ac85d340d410782bd21d100ce058807f021614f414680331f92078c1e5823705d20bac64143cb80fe48cc1e583cd00ba2e5c72e91908137026c57e403380fe042c058853d0b0604fc14681e503f607fc6e3913d0d420bfc2798bcb0de239742d48153006638f41d78adb0f2e25844ad8dd9180634145a68bd91685160e146801b079e42d491b83ab029a2df4046908d1b8d14f603f810b0a7a192c31c8347069a0df407483ab074e0a1414584170b06022404089350e5a03640d0c1a100d118e685483cb0996160c4db81550c7216b44c193bc8c9701fc325820f206a0afc15e908d0749192e03f837b040a160c4db81550c7247dc1ce89830bfa4ef444d84cb215118e637782ff17810e760aa91911cce16b41ce84cb23b9160e26985830dde0bfc27e90eb1ec2165675e85fc8b07134c6b9852726c61f3468c453d879e420c29e857d8efe0d1a29ec53d041e0afc846918c8a7b08145cd8c850da63a1a058c76d016108d65ac8af1047e2d4a0d2c23f158d02c603f810b01620694336850f046a007c1018bcf00ca106c1e6814d227a0e9c14384170112135c93942358a1e08d4261450f80c6082c5e744c3a15201a40a68214846b1b6411a449b923e25b211ac63f09de126a0d2c0b100fe042c0d28add159208d456744a99b22496452942358bbe3e944b78c5f046a177c894423586fa489497e84a915fa08d458044a9959e15246ef8d05095216cc4b68b47169e185c48f44a99a0a177c2d9896d21aa2f0a058c07f02160694058866d025a0b743628d830c82080c10584a920c642a40349247082e226c04080d91ebd12a6265849b88f213ec86d89508163042c03f8411034a109483183ef08e602c41b387830952126c56444a9966e497453189791e05126e9b48ad30a922b5c56e8adb0dee449a058d0a920c642ac1a4820b01d244f4034828b030a036420b80b10b5511ce1be840c884b1b3c2659363277a35cc3e684c10b5a05549df44118ce2380a206d0a921560d2410580df00d1069620883cf034a1034212879d0b9617345cd8d9d011a42ac0aa90e90f12311413e93270c8d10961e78c8518721b84371814d227a311473c8287175e105a206c6cd1b3a0fce322800f0c81042e565810b15a50e1e18e849a82172b3c03f810b070e0fcc5648adb15261db450f89910de215243118add0bbe1c343808fb31eb22b54362812d05ba360c34b869904ca027422e88f3031602c44cb857f0142239c3258a45063a251a1f9c6f1098606942068b5b1bbe1b341f9440d834a1bc431186f30dee19ac40383f38d2e1a649748285051a2e721c3c38712de2b3c68283e98eda2b721dbcfab05210e1e5648c5f1a862b3c1b18a1f13222b1c24991651c5a39ec32a4363892a372216ec66d1fa907760ee8238834b1f447e0874522e9042e5688acb15a6042c56b8ac9159e069456e8fb30bbe183c2a48dc1092a125c16e8e2a862f16d40de860685bb287c4c88c5f1a8644e42ad42c3922a30247da41a595a2069403f87d104fe46fc350810b15922b2c5698ad715aa1bcc7d68ac684ff45143d141a59526069456d425f881a09fa0d2c25f15a100c60d28155006109fe0a988b304fd097e0858ac915a62b5c359825f12c247ca13fc0870bee075c4f4425f8d66183c6ec88eb18a218b45658acf13b6287c2d98f7483af134c03041a58e4e0a2c76984d30d3d048e29e88e2821701fc08587db02464252085ca9315b62b2c564876d15ba2b44569873102162b3a0c9c7b70f660fbc3788ed6821716cc4c889db143e03fe46d8c670bbe2e942a48caf0c1e0c64454894707f62424489819281d73bac19c40bf89a2472c94640b189a60a3404040a39e3a2c3204dc0eb160d01fe13f807f16062c545a48aa71666152404d8b5f00824c3c051860f0c2e2cfc5a8810b16ba16cc13290ef11e643143d940a380fe026c5af8ac1261e2c5458185491159026e04d807f04fe2a9c58a8ac101624adc5a481d70c2e2d4407f8b570c3618643b38b5d160615245998a03148e26e412f85db0bc206942548a8b044202fc53680a304ca221c47983650b060b0c1ba8e44858726e45238ac107e229140508bed129509962d98c09185e24644cb40a38bc217742d9857d01ee028c3f689611e7d02fe110854906da)) (q (ReplayFast.packedGroup 6 0xcc03f87dd00fa1d545cd82bb0b5e06a4064824f0a921f7403e85af0bbe0e841c187a107de0d0c11a8cb312dd08d61c183810bbe15241a1823512de317c6a188c509522e3a1d0c7dd00fa16bc1e48437087e0fbc0db82358bbe36641a141a98eda03240199141027e026c0ca85b3049e16cc2a481a915422ce45a383190d66419c67888f3120e25b44b088eb181906a62d981a9167a2a9452189ff136a03fa0d4c5df0b661bdc0258d05135227cc54f83191df90656064809b027e2d2c5a0922f16b2117c578410b8632152469088f318ba0f02064c03300fe4ce40648e3307860ddc101820b021619b43f0876d1e5e065410a84c302aa1b6465f863f0eb211e4042872e832b19b41058203025a0b74362845d016247ac3ac86f1032a06a411a8d0512de23ac4cb8953068a3dfa11ac94d068a22ba0d4c949068a370a0cac94f068a342a085c76d006603241bb807f07860d24719820b1c124ce40d4810b046a2bf2085c033267201fc0648e091c66080c105837707860d240d4821502aa042c26180bb032a0e7c4d289ef14662cc459b8a0d165e2a044a686a51ac227f422084c708f236ec19283230fe6116c2f48507103e12241fd8e16873f16cc68e88e711d6300c4b0879525a20e462ef93d482172d2c58289bd16c248bc5258b53129e1524657810b08822eec6dd41a981760f0c212905d00d21ca41f78403080206140d48d0b235a22bc7bf82fd8b66177c3db8b9f1a3906a626885aa81931db401980c926720dbc1ce81a915fa2be454b8aff14f62c1c17e83190c9a0da42ef896f1e3222246a189e517a506a62a481a9165a2a7459b8b2f0632261449083ec8353152431183910b6606a44d689f714762a845a68b4524560c6477e8d051c361c1c3848811103e258447588a91f323efc7ec41a9872219b42d9854904ca43bc47989210352177c5aa8a8f15e6185c9bd41a9999e06a4579439d80661f843369339061e0e042788c58872315245a58aa916a60c6430b88ab11ba1e1a1b7c66d025a1b146f487e10cda0c3c079cf410ec503263b680c900664ce403f819501e60cbe088823595f2084657f8b070bbe0bf46dd4195965a2d1c5a68b451696316c1b740f380664ce406480f3153a26944f78a3316622cdc5978b350d4a185c2a48319259a3c644548ed507fa0fec2f389610b7616f487d410ba21238fa079c0f315562d8418c8ebe81e715243118ddf0bbe1ecc4b7896d11d6317c6178c3f1ee603cc2d992ff266e34741978efc81e7177c2a48aa916a60c6478c40c98eda01fc01980c915fa2664513811115f22a5c5808a7b160e0bf437b8369063234140ca896f07fa0fec4448d43218e273c2428654819300cc03f842522f24ce431180c9135a27dc5968aa1169a316c91583191dfa3c0c1f7905c819300cc03f842522f2417407980c90a9200cc03f83ef080610040858aab166e27045058a4f16b62a3c8d685b306320da4110850306ba463c4438961181222943ca903b113a3efc30c861b194d042e03f80330802100c1f780f30a92042c7818a9d134a27bc5198a81115e25bc18c83690a06463a0cacd491e05042e01980c902160fbc03f8425052d042e2ef85b30a923c0c658896f12da25cc4758c5f185e243461f8d1d0ab633c454a8aed019a032c35d898a81e7032403f8033267210948bc905d08061004085884b235a176c079410b8192042c019933900fe06542ed842522f241742018401115e03ce26880f2832b2cc437b83910f65042e33885490b6609942ef90ef11e634142bf86f7244103ce2d285ad029a1762064c54900664ce45b0922f147100ce0198aca816311e4923906280c32c3c1108b131e061bdc4b788891a8635f41ae403395921db410880b102160184079803315a62b6c2a48df5159e06541be8ad10b664f4474e879512c2256c6ec88eb18be300c4cb8ee11a3a3dcc23380a7046a293c5478a710192256211ac64d15a908463b68ac902160184079803306f602c456781959bea06541088adb0b661e544b08dd911d6347405d8c7d069508460ca93d115b506562a48df516562d0c5a0897f0b66126c682406195922b5c0ca8033016201fc0858061073a2b4c5678adb26d22b546cb89611a8625ea0cacac90a92042c1bd8033016201fc030839d250a37d40ca923303ca084411a841d099908d61a480bb046a157c47388ed11d62f845d589611772365c6288b44846b31ec1d04211873e2cf20cac549006602c403f810b00c20e749428df5071a0ebc5689371032a26944f78b31141a2cbc59a8ed519922f1471483250646119c1088bd4832b01fc0858033016201841ce928515a24dc4569819504690f2e19287f2873f2ce45958b4119d62b9a1cec3cf0fa21e943d38e1f1736285415a90e90119018601980b1073a018403f810b079e0f2c1cf8adc8797006c2e68b9b03fe02321cfc0b100c2042c03f83cf159e00cc568801b1bea32143508e1f011a07940ef90b507de343c1a14061806602c4030839da50a04fc04d8adb0b661e544ad8c0315ba177c9c743438bbe0e72030c07f02160f3c019806102aa43a410a8e79056215f43d2406180fe042c1e7803301620184564834302a6053404681e5206a083c85a82bf07de105c64287a5010616bc2d08acf0efe273405d839f1a3a177c91488e7169a2d545478be124b1) (ReplayFast.packedGroup 6 0x126c249876519b112a629d8da91b121cd224dc49304420db407a909b19d91216391869e88e73d9c0e344258c223b9a20ecbbf21b510566b687b2876f0edc1d643ff96322aac6de8a7087db0a14365869887a71dbc01643cd832a3d7a1e0c6f50d4618441d0c6891eb61ed21cfc1870b4d0e763ee807c872f27845744213842629ba1c8c6170d150dbe5868ae716724dec541434593862cea1a1ce430f6d0cc61458c8283af02240eb872e865f42742d3428787fe2aaa13ecbad050e09f47948082862b2ae455d8ac5157e012c56142e982fa10fa172c28520721a7213fc04d04d10976108863f09e601a2122cc031c35028e0518b0e843f0c64508421394ce29ac0258a648423190c15f863e83af075c0a98e67116602020ebc0870112075a0fcc9b113f628fc5c941a9935227cc51b8b92832b0b941d541658ec61d64170831081931aac55140998426026205fc67106f60592058c5ad1e0a169a04dd2f9143901865698a7724762b52016c771005900ce8df827e805b1db40168b0b161e2bd4019807f00c22c3404d8cb9162e02c454c80c91c6603f405f82e912aa40d410786cb171102c60168b0b0066026c65c8b17161e01845868af50162032658886ab21a22b82058c02d16162c64019809b19722c5c3988b0f00c22c343078af513ce01fc18c80bf14fa07c487683690442225c430892112da0914887821f1cda1c2c17c409b805a01845868b1916162c3c57a803316263c746138ae080c300b4019807f2672026c71983c306ee080c10580610cda1f8479780b1042a130c0aa86d912aa11e431f40b18416080c09682dd0d8a4694058834501010186016803300fe026c7048b1926722c5c3e58b0f16261bdc0308b111742365a030ce0914fa2c64212906308e60fbc52f836d00c1026e0168b0b00664ce458b8af50f9601fc54c809b0e620dbc1ce80c8822318843cc40ff9fea2e2a064cb0f14fa08841b48b110c2e2e1c18c8b1913ce28ac3e18dbb124224a42f285e3185e2294402888f19e239cc1ae86af0d6228f41fd82f90489026e5858b1926722c5c58789e714562674589809b1622185c35290d71b2e25844b1895b1a8624c46018ed11a4e3c0c16885e50bc6207c45d8319128e458c8068bd281374ce458b842516162c6414b83ef0806100478191a512da13446178cf10d42260c3e2402d8eda026c019837700fe0f0c1a480bb005a32e43f080c915fa2cb45a68b4b18b648ac68e82fd18120fbc4838faf0871032604d803300fe0f0c71980c901fe044457c8afb14f62c1c81a860f074a0fbc6338adf12de124c12e40ff806600b465c80c9032a2cac59b8b350c1e06a407f8b2e83530324595807f0a9200cc04d8e33005a03f40fc820f15ca019c7cb41958a92026c019837700fe0f0c1a480bb005a1f847978e33019232e4108824f074a0fbc0d485b31a3a239c6018315032a0bf4579431592fe34145a1424f924640d2108c54906ee0f0c1a480bb1c6632e407e81a90b66084468e9035041e239c1d286cb2462300c11ac3ef18cd06a65a08af1032b183c63d409b8eda0324019802d1972093c6fa809b15fa2cb45508b39168a2d2c35581948137093c019802d1972032403f838d065e026c5958b37165e2cd407fc7010d5606a204dc549013616cc11a80ff1d6624e457940ff8b661cc42ef8ba501fd08d611a8a9e849f0324019802d19721cc433f824f062902fe65c87e1061e19cc1c084f1072e02fc8c880670d96150c3b142358b661f844d489f3168608d418c85df061e19cc77e8d2f22650c564fb8a3b15fa2cb45508b39169a2d2c62d85490632419c44388f3120e25b42ad86291a0a39b463383551cde1c3a127c02d019200cc65c807f049e044454b8afb160a29ec583831915f2177c1b4860f13c6289c4cc8adf0a5e124c4ba8b8319da367c4908bb71a860ff448a89711ba23f347aa8d04849f00b4064803319721cc403f8549049e2a744f78b2b166e2cd43078319114a251c43088871242244c0fc8a8124ba07c41b4821f1f9a09141ae911d07fa0be20fcccb90fc20c3c339838109e20e5c5d690eb129a464414681f90d96339a127c02d019200cc65c807f071a026c2d98211046a183c12785df18f1093e2d98ba50e6203fe2d989df152a2bcc511899501fd08d62d98549135227cc51b8a9f16862a0c18c85df06d232bc77e8d051c361c3440f926d205a23ec4478f22842332e43f08731061e19cc1c084f1072e2eb487580bf2322169c03386cb078a054c82e921b0eb6360c6e188cb07de228c18a86f10bbe236c3dc409b8a921f845a0922f0c1e2bc43c3846d11e6144c7938915061e19cc37884150c5900b63b6802d00660ddc03f83c3069202ec06483d30422026c09f8b39168e2d2c62d86b316da3472108c0c9006600b41e9809b027e0ddc03f83c3069202ec71981e506560e3410885b31a3a239c4768c0911d6300c6558bab120e258411a8c510f2a1af491489610b661e643ca8e8f26e60d446e882ac846b2d0c1f28d04842300cc01683d30192026c46c8b40805b1db401641a99f5a2b920cac3191d3900b606481a91bea00b4942813f0136065474e839f0b661e544b0895b1bb2300c1c88aab16860cc4317402d835203243c88211165a2be44d28a3316562cc4506802c842300cc03f81a9046a2bf40888210846b)))) (q (q (ReplayFast.packedGroup 6 0x438c1ea86a521ba01dc4b18931246a048a058c153065e02c426385ac87631fb43f9880f107e09bc1d884e182820e62091d0d70d4a048a03fc0430ee62b6403f87d5080a0f243d286eb173601f225ac2b1052112560a68c38888b00ec01b899313cd0bd635482f50e6d04b6577846d167d00c63b68df7058a02dc0218577025a1dcc5a4807f00620f546d68ad887ab2d745a88b031666291c501857716ae0f5487190dd0d4a17742f089630ff624c446a8d7b11c5102e5e7820700d105462f09086825b010c2bb877300fe02dc56c83c9025a05445cd40b78eda37e405b80310be2010c203c77300fd0c063668daf120102de02180b70ee600b205bc7bf080e17d42f885db00861dcc5a4807f06020f5438f87d9060e02dc27c875b22f21bac94a8d5e87ab2d445ae8b03162a2ccc5ab90dd185e0f520bfc437087a45e48c982c102fe0faa180c7d5080e0f2418087a6881316cc3ca8965121a353457743d58de6152430b8dc1092a125c52389b912b90e2e5de8b0086032e6c2cf838a84fb2cb457c8ae522ca2c2a12bca05090d071e11c826282eb080c3224151881630f2096c27d0c05049e3aa8aba823f11145e88d7a821b139c27086048087049c08f87130ee604340e3804302a21b140968f410d3219043ae82db0ffd05463b68127021a047c38981c70ee6010c0a880890d3617242e28e7f0a864df43ac41518eda049c086811f0e26071c3b9804302a217248b085c51cfe3a2418091e282a3049c08681c70c71047e3b681c715821dcc0868043024e047c0ba81510b5e17248b085c720722d7432081e50416081c55384091515054687585a50b4e132c0a3815100d240e4399894a82eb047c0c5876d15de2d5c599853b0ee62d240e38ac1148e280c4dc81270cfe2cfc30781750b5e45842e3829916ba1acc664870f0f2a378c235895b12ca1be437d8893121a2dbc4348b910c1a0c8480083b902be0e620bac7730eda2d2459f860f023e2bbc5ab8b330a76071c560810d024e43ac2d2877520fe2c544358493154e0c6c0ba86f10d222dfc6d586b31242249c5ae8c5d17ee41a43d584af01760ebc3154175824e0434875876d0b4e05444a585a50996051c03482830ee602243ba886b010e071c0ba81ab25f61f3c5cb900505760afc3f484350d0a0dfc8f6411f824e047c5bd87250fa6458208fc127096a1db45778b57166614ec3b98b4923c61dd458a84ab0926271c08f85c922c240e49a9411f8ee604340e38043024e1db48f187271d060f545ae8ac115de169c91f811f08ba095c35084af154e375472f44b58ee61db45a48b3f0c1e2bbc5ab8b330a76071c560810d0086291c4dc81270eea2c5424983d50c722d742d786b3199213347a587950642118437c85e112c23b546a1855121ed071e08681270eda433401881c7096a097e12f91e284af047c81c863d0296095a34dd0eb0b4a169c26581471cfe4bea31cd0eb20fe48fa2fbc3ed219916761058f888a5f190476581e502de0cfa25ac5c70daa4f1a23ac81b1e7d0f562e38e9521d641fc23e8e91120104363df85f50ee61db46fc810d16ae02dc3d0410d8eda2bbc599853b0ee62d240938df900622b042f88b1509260b143df84ed16ba291c50189b90bb6155423a84af021a1174553886b0b5e45842ce83d51e9511d646088bf130230bc6558f5712163cfc2c286f91392182a086c31b0a2e14ec5fc85b90b6e124c25784b508ea25844ad896518be3d5c48685850df2043223aceff1cbe204c35988b108e9145e30c852e89db1f5478043d58d423b620c7c0e525c90436305818f021a28d2128c82709021a6c27a82db0eb9049e3ba86390eda2d443b98b490c2e2bbc2fb8b1524d202dc3df87d90f8a2b04093832104a245842e2830d07aa2fc468082bf14da4e5c24d8a8a84a316942d3886b1e5613bc2b782510b31049e2fb876d0ee618e493487bf0f8a1f6405b8aef16922c542498b5116ba185c5998a4713722a9c18c81270b5e17248b085c5081e0c344b08bf118be350c45486e70a9e154459f87030bc203e42c241278eda17dc3b9863924d21efc3e28ac10fb236b405b8b5d0b4a169c093813726da4d144a083ef0a2e13b497b47c58eda1f646d684050f9e1c748bf47bf8eda2b62381c4931b5631b43818bb48c7317dc3b6863915b11d4e185820504d11d06027812a824f17dc2d3876d10d64a243ec87410b4e1f3c38e8175247e15cc2b681471dbe049c3a947338402190231cc7d50fe90c0618086388bef17d4399876d0ee617dc05b91e315b21e8638f87d9060e1daa3c4c30b04d20afc3ae4787968a2c44575937b150d09468c982508eab2a841da8b4a8ea710e49c2843c8e6717c43b9876d24d21ccc3df91ce8e671db43b985f116a22d5c59f86a30e651d1659c8b3d15ce315c59d473395de2c545a88b3316ae08fc5a4472382a202c2387cb57167e37745ae46378c6e003a384c7951036258c4388db505ee33e234fd34b156d1a361de8eca8c9707046e246398a861d72310cb51167e1aac5ae461ba2f20e922caca5913b22a4a0bec17d0165071e2fa8725196d05f60e3817d22b90936307831919da07c412645838de6389a2bec0d70ae1151e3598cf88a7b209c34f41a595ae069456a4513a04e1432278c5c723aa1e9c8139076834b2b4c56781a5159513367188ca48987) (q (ReplayFast.packedGroup 6 0x1a42698143802a050c7b5494d8dea2d5a2c4c669061e098a041c083078615f427f84f30b121dbc251d3071649020e1b98349068e03740fd84a301030204041475392de23a2251c57d09fa0dcc81984f309fe15b41a480dd068e07ec22d84a30ede16622bec3731d9e464c2be4085809a1d4a041c085010600522c4c3730692162402e84fd0ae524de032902b2479243e3ae8fc30d2d240e06581f106d20c646a88c05134d07763398593009a077413347198e361c6400a48f996ba10545af48e180622c8a465c031164922be15783129073007c03384fd2291208e1908ab282db07ac0038c89067205b47834801a2c2473216cc7b305b21eda3e8c37f188d1ee63d1863f09f62002392c4fd0ad91a6e044815b1d5d0fa63dc86f7164508562b6856f09fa1ca2046c215079e1e9c1f4808d0a7f171c1e943e9879e1e943d384ff0246006c1f48e7d00d239e405a8f3a87d3018c0c28fa2811b0f3c3d287a709fe048c7ff82b51c2201a4046818503be3e8a126c3cf049908563ee8215159909368bd90b4842b0f3c3ee87db1046171c64286a1042a0dec3b8869b0da6093210ac7dd159e1f4456e87db1046171c64286a10ee22b2c2ef82150e4a2df4126c76f034908562e38c850fba1f4456e800901ca1dbc5be806082470f3c3d287a717ea30e4371817b0836080c10a410d86ee2b1c52c837b14ee011c1b391e9159623dc47d80f510c620e408980bb021a23bc0f2824904423f1a086d1e911f6223c52c8acb01ea2ab479083e8802b00548f1409f8d5e1e5204ec10d0ab9023e3668fa6807b302478a4019946a181a00bcd8d0ca9005645789370ee2469400b8015003200f4010876f013e253444d91ac807b02744a6808f0032005c00a803d129e14fc1268a190ede048c336893711f2232c3b891a49197027c30782210032005c00a849318da249c46e88e1005a3ea4487849b0ed23362091c08f0032005c00a803d129e093450c83770ede46b43b891a5126e048c1868dff005a458476788af0bf201a42ef85a50996240a091c08f0032005c00a803d129e093450c8771234a0ddc3f0878f0ede027c8d6853f0926048c49388dd11c200b42c9890f1a3622ba091c22118da373c32a88cb02461bc4362875a929f19cc60e424d849a0f4c6ff424d8a7e1dbc3b8809f234a24dc1b487e10926130c48783830b261e3c126866d1195130e1108369063203d42618d3d218d25360188dfe9297018c142900492871f7c75049358926394463841dd83ba09a2491cb070b662d8248cc37322b12446072909091eb13ec1a6841b0ad61752476c05d0c8923661b9922c918b1f842c983830ee21dbc3c78c7516322bcc5a6866d151e124c1268b42914728bc0188a4e91371bdc43085df0eca369a430d0df1949212e6009024908f00c43e9482387a62b32403c3ef074a1fd666e8aac8fd33acc5b047d3963a2c9c3558b208f9f1e2c57b414382864b5a3e6c377159d1f2e8ba83a68afb4d3c03441398f96164c6a18add02722d6c3b78c75169a36043b88493163104e65b087cb0b262d0c6ec86b3027215b422e8d310ede2d3209ccb6116861acc18c87cb0b26350c43e8dd9149e27042d781390ede2d343078cb50d6e34c40198cf308ba2cdc29d857101760cec1de8e551b1e1cfa0b9c5930af904e62d78b6116861acc6a18dd906d21dbc5a6860f18a21adc698803319e607ac19b833308c2293c50589c10f362cdc4b189650a7636d439a873f0df20bdc72a88710fda206c09c81b902e51f2e3488b5e8f8f00b459447c58d2e1a64146828b050a25ac1898b9d0c824ba423e847b22f201a44a480db0ef61e048ae843e8f831ccc034449183e21acc600448d891a12445b847bf8c3e22922fecac515662adc5488e4914ad06c60d885f98bf200c42fe47a196ae2d245c68b50808300c4020478b8a922c223bac1fb07b248123aac9a3164d1c9e8c991c300d1028e0518b188d1b24543958c2f0c22231c6748d170d19029e053816d17091c964f880e500ca409c815878b06911c7e6c585808e3b0ddc767471381ca0df42c9915f02691c3e18882db05be0e9228ec0f301160b847a0875881e71474079470387b21f743d2469b869242ac07282bf00d11a461e98b288c73073416482a31e2118ae0168ab48c0700c455a45f5904e4eea2f8cac119c22a9a2cfc5c71569063656c8b5d0b3e2c0c0188b5f16ae176c5a88d2712e624344b88db512da22544b7887d0dea2bbc5998b5716be291c4dc853b1a9a182c39a82a70b5e16d43508f690f56482c42383af07b22b045538e21043e06340df459f96ae176c5a88b330aaa00c45af8d2712e624344b88db50dea291c4dc8e0b0b3e18120c8c1911f1d167e39a860b02d6167a2e1c7770b31167e35386a90b8513e631a873f1ef20a8c72a44e780622b72203c12d16050f567e58ad0865f1b2c4fc875a84bf199474b41a1840e2f3a091c019002a005c4a140eb8d7241e205bc1c1249d00c63b680308163085c1b2408d88360232021c45d0ac900c63ba80430062101a03fcc0918ba03ac2ae40779dfe38947be40338df6208a018c077006202dc021803304be1c942688b790b5a11fc0a681a0806700cc82a87c1231901de021840715b201fc01880b7008610143b98b4900ee1f643e7871d0162478a03bcb5d16a22c545818b3316ae) (ReplayFast.packedGroup 6 0x1c3c0ca83a70756108420182910f1e006c083874083af2a5c7ef8afd15f6075c53d42879bea42e48168cc708da0e5a07fcdf5163a229c5d5862f01fe36fa12acabb155e24e455841c995ee2a6c58e8a6115c6240c53f40ff953607245438a530c2203fa0e4c1f1182229820c3c07f18ee061436f8e11173601743b687711dba04343ed82550ec21bc403f86df1c222e6c3b887b90d8e1db43b78c77030205ec02e86dd0d420a1c3b887cf0ede37d43b681870e5e0bb417381950876201c7a881c926110a1e3e78edd0f7237d42d783e91ea222a445583e312de23743dd83f524a5095603f86df1c222e6c3b887cf0f721b1c3b68edd0ede37d463b8185030205ec02e85af0dba1a843ed8543011604340c383e907c63d448ff8293115210ec403896f02c9061e3b887cf0ede37d43b68187087e494484e8f5104aa4c220c3c76f0ee21f3c3b68edd1bea0a1c0c3838324a242747a882558fea072677a8164830f1db414383670ee21dbc1c2834508760fbc8ff83ab04d61dd438087bb1eb60e42086c3ff021a0d220b2c76d0ee23b743b787bb16421c0458f415786f60d2203fc7710ede1db43ed87a30f4a061c2d787b91306019c26d8bbf02ae172c2e784f70f9e1d64170807f0e0602340b2837b0f1e0f8c12a847303920224092872f085333bc1a543e3958a2d0c5838b4d0642332a12ac76d0fb61e8c3b885cb0ede2c7c04687db0f46172c76e87030fea1bc43dd896f0b9e1f3c3dc825510463504586425598be23ac1bd808d0e061e8c2e785cb0f9e3b745df87a5030e16bc2c0857f01da1224779825501763474564425585c20d2c67781fb04aa1cbc040812b0d3501fe3ed87590de21dc43e7876d1dba1dbc1d785af0f720f8c71d8429061e10b43c7807f08cf2d0c5838b4d0c1e31e203fcf510ee21dbc2338aa115fa2c3c59c8a3b13ee2a1455d83690f520fd403f90b288cf119c54f8a8315720da411083f525723b6a233cf510ee2183c4558947114a305c46e887912da1eec7ef8cc70abe111401584670176262c54c8a7d14562acc1b48f0d1f7e3f724c5c7710b0203b43a0c7410b2d0f8e0c3816507d20f8a4c1c7db0f461e940c3806905721f6c5f847b98dae19b43ed87b8910b03cc442864082ef0f3c47783ab016a05dc12648d384ee21bc46984dc92f72a1c3558a8292f311ec32246eb89fe017437547c1866e1582180c6cd04da0c043e0495d8dea38622eac3e10ba9256654c8a9b0bbe00c4555495581ea0db46d18d20929326cc6844919836617e2174c3d918ee1d34174834891eb1e8c79987a4910b147415b83108f8b010459247c191ea1eaa06cc0d901011e6e07483488af314a42fc448b9aee349a1ffc37d232d0b7e3628f2483a710e421f82df0625043e4b2890d14e22bcc5ad853b06d629c46e9888910fa2b141da831b0656293c50589c117ce0cec80780bb0ae6117425b84af021e122c247860b0af222a41ff81d323b1149e38a8717002913e65a18b4d151e075e1b481d688cb1fbc2328b9083af0c6465a8885174d05a634c85230d3904e607081870add04d62c9837d01c604c2059cb070b263c7c59b8b5b0ede1dc458c8b070b262bcc5a684930f2214ec52789c1027224fc0598e0d0b5e16e42db813516aa15b485e856f08ba2aac06b80e1095e230445f891517c205a45a186b3006613e20b4c56d1fb611f481c87c1129104e62c98b4d092614ec3988dd31a8612bc62b845d16522d545b181730ada2aac8b081390da23e242938201129104d62d78b290ada18dc4aa8b4281672c1c1c1810915e62d344b0893f121214ec3988a0b1c1a2d540598771163235343068b290bb617842ee81b7026a2d0c33889191556364c56290cd078a039c368908c826b183c359879b16fe05a45e640b3960e1dc40278b4d15e624fc7068b550f22164c1c18961121214ec3988d4d0c1a2ca42ed81b7026a35c40708aab258e364c94e80b320721f14043840303ad25565a6860f0926117425788c1122a354c594495395da2bc4573804b15d1105e1d583a50356105a2eace1f0f49174e5eb860487d30f4c56683d30ba60e041e48e3b0fba13fc8cc876f0baa0fbc2028181087e0bc41878b1f16522c6c1f487711db90fa659186f707d225c46da887b15c525462e4802c8dd70e9c375817b00d124de06d808091bf45e41d34775805a2c7a374c31911bd11d62f284748cef43ac5d680808cb72bec5ec8afc838b3d9c0e244a3851a0eaa1f3c48116ce02021a7c6410c7e082c23e806884c30afc107424fa10226a20c6c4030749050e201801481bf050c0c680df126e2df20c6c3d906e60c3c3ef8c771846060476140df86e60f641a482610f3a0dcc0a1876f07b2020c06f80d50eea30e43c88347057e19dc2518e79049e06342d2424f849a0564043824e84c30984332837307b246241a3426182860d3c15f820904c21ba21a7c3d906e60d3c06f886509fe01a41848269024210fa0a1c3d906e6050c1f383d906e60d240a18083234221921f3cc55068e036415f806904c313fc43241438eee1f543b78951009a19943ce87df07b2020c1b9865d0692196c1a3826101d207ec59285ab0b4e13cc1f386771c9e148475c8069137e050a4a8c79d0fbe1f543b783d901060dcc3bb834912320d1c07482bf03f62c942d585a709e619dc72785211d72))) (q (q (ReplayFast.packedGroup 6 0x43c55d8b4b169a049c91583f50685043e018837d158a2d8459b8b191556397c087896086fb00c41ce837d071d0e7637b8b35245e2c5c5788a5d11c90e5e1fa92f6871f2b145578ab711362aca1bec6f716ea25b44b88c2f1b6a397c34f8cfb15290b9e5ae8b5f15822d2455386f71982397a0a5c14b01010a1e269847b1001072e5ae8aa716be2b041fa83b50685068e0d181cb07a5068e36281a30bb61a8412681cb16ae2ccc2048b028397068c81c814d0da2072a126c6cd16b9072e8b085ab207e1a4c1d683ab23ce06cc62085870bf1068e81c814d03460e7c25141a3a072053461086d10d9a19dc0d1808100ba06141e641a38cee13442d6817b02aa01a4260808082e7061470885c701ba0ac4126416589fe10e421b8181057601a209ac66501be3a5a083cb5700431dbc1438ad71646008c2c98135004211ec23e876d0ee22cc4576876f168e2c4c0838b5b027201a40b29039169e377c32c416587e61ccc15e8207056202048749392827303842e4856e826b1dc458982e700461174576876f168e2c8c00789170d422cf43728c1f071d008e09c804f02e6164c09a80bb004504d609c804f02e6164c09a802382ca008a09ac0e10eda1dbc0838771027204d45768b47151208845528b132452124c21990390c8a07944b58be50d321d94378801680471704011416587062b5a09cc5930ada280409a86710422468c31f413580422b5a083c59301c615c4078810701c60df42c9912320660594102808108ee04e403441078b26006c00e8173224242f410484fb07cd03c6071837d009e1c4c0838771002611f481980f10695041e09a837d0b2635c40d181732382041a010c2e716b21db45ad876f168e2cf43078aed0b261dc45989229162621844ba849304261bc4386838502e615b42b8802101c6383c55240218b5e290c4ff89b50a9e15445919161240200840e58f950fe61a8440f8795186a386a1c2c82707090b9e2c987dd05cd0e3e00789f520c90e164fa90650d2d0d7e18c860f06d23d3a1a2c8e116b50ba617483d1173238443d142e98f4e174473e42e78a262c8a00cc5df11ce30244758c03189a241c6e88e1b05b20062148c40508710a1e0168b2284ab2cb47db8b36847f19cc1c08c750fc20c3c0ee808b0ed508ae1bd859301c642f47468747069508664d28a331616421454e868d1241084e9428df50256377c4a988611c722d1a095cb5502562d6a0ebcfef0c6907261b58a62833b1c6432f4089811216b493b91b881130074044872282cb0dec5b2400980120f4a095caf3047e2d32004c12b1a6e0594795877d00110596095819d1a6d04ae0958165033b1df428641658b8e0e7456a8acf00222b5c0188add0ee22b2c2ef845d23a205341ea847d187245da095c53f07a6144c3d3859322ea1074278410d9b1218ba04cc21314e101fe1158a9280230434008809918622bda008c1d70eda01fc333810d025602643ed816503921dc41c18edd033a38ec3d18f510b5e00445508bef152907263dc807f0ce6075c2aa80990391075e03f810d0fb60ddc1ec82e90f49067636e874d1832301c21f412b813204ac3b887ce830f2c3c6dd8b10825730c408640ff8ed21d945718a7f14c2126c58f4011821a30c408683190eda01fc33380ff0522059404c86730f721f6c0eb80110b5e3be40ce88f302564de2008c7db0f7201fc333809902ca0c643b6810d01fe075c1488673030e004427c8ef9050d075e0eb8af3163241345a641d787ea2ad20c3c319030e29ec78d8afc830f0c64312812b86322304479916f04fa061c2228369174e2f741ae835f135a2ba45a68151005e15fc10e821901ee263a008c7b900fe19cc333809902ca0c643b6810d01fe16bc1a282910fb6095417388f509ee119c0eb83f500220da453c8a7d1eee2a12008c943075e0c6403f8673009e199c5ee835f00221ea407680bb18360e0c095842d0382149c95743458d421b1c12a82e7a6120fd4143c28703ad03fe04c807f0cce19cc3dc839d1c7616bc35086c70e9a230c1b3838301fd0a460b2810d00fe199c3398887111a245460488dd05220e7471d93790b5e1a840c3855d196a11b4574429182ca01fc4438915191e223446e888b1302317460486670632043433987b90fb6067477c894326f209f42d783af22de494c0c38fbf088a3e7c770855d1df60da42248fdc830f29e453e8ccf150905963dc80991639055e6768a7e821b2b3404cc07f0cce1f6c539802c80ff026403f8c770fb604343d38de107ba460c84a86c70d421ee43b6876f0ee21fd40ab8a730ae62b7422e850502c9055e7a8876f1bea1db43b8802d05ce1f3c45288a712422eac5698ac706de18bc1c78dbe813301fc36387db021a42543b691831ea21ee436f87a71bc202643b78df50ee200b43e788a912de31dc1ee87f502ca2ca204cc76f0ade15cc3c28593009a419400f8098817302e4040410d8eda061c03f8c77030a1b7c7088b9b0d8e01743b8810d061e0fa43fa87cf0b5e1ee43b781571bea3d44454896f02ca0f8a086c7b900fe1b1c36f8b9b0ee23b74708818718ee06140c0817b00ba1a843ed876f021a16bc1488edd165237d43e788a512421f9c45288f324da229c5d583451b7e196a1a2c8a71756331c2368a79196a2ba2173cb1915322bd453e8b0d161e34cc58842919ea2) (ReplayFast.packedGroup 6 0x461c5b082870ef602ca143c12b0d2203c45558a8f06d21dc48c392c7071a2d845798b5b0632164c58c84530ede2d3416782870442124c2e186371651170e2b88645017607944b5833d0d32249443f42cd81c60b322c8c8c515b91636850872c89372c642c687650ed2126a2c6cb1901ea124c1108cd9206223ec3b3888f0b21148e48f892089ab1a6434e852309a904ae2c68b61166e2d543b78b5b0d4a04ac6f8459188d22c622c6c00916510d163b78ddf068a1644018858c8b2319ac5a6458d963e1bcc59043459bbe0d12259c7110d31036606c80b8894f129c0ca85a70b56148400a44a782a62ec21a5c6f514510b361a5820b18820d22151c7350e7e0a8c1668e54814b034400380a481fb418c07e84cb0d9217142d5825b02a90f861f083df9c220f7c25343e1896630e407283e1212112ce2c684b3188516362b984b388fa432a253ce1104160d34708820b0ba230e42b5864487ff0ffc6c9447392c225bc736881088db37d459c897f15ce2d0c2538b2a86df21a443941f99ffa2f4a064cd5d0bba12cc3c8862108e60dbc2c684f10926164c026846d03f203242c88a090986398c4bd8505842e253a1b7c7910c42170c3c8862108e6282463a897b096607e406485dd0cb237d424984c319da11b4490835f06dd07e625985dd0f2218843b884f10b2218ac32d8c5f12de1db43f48e1b13760b642828dd103f1199e208867301e1196e50487910c4211cc350865b08da1f4c2088593001e2d8a32dc5dd0f2218843b884f10926164476644738f22188432c84728b2314143c886210b221fa42ef85c28bbb177432cc7910ede1882315c6bd0d5e2cea301c23f07a517f62f985ef0029177659c86ab1689170e3b884f08b231e4442345899d76161e6a388e886df1e4431084730ee213c4504876f0eda25fc3c887e90b261414682896f1a860dbc63a8d5c86df37d41b7453f800a0922295c3230f7d14660fd85888a2709c426f45058a0a2caa0fcc51316761afc0fc45138d621aac0d445058d562cba27cc5e921f913c658886ab161912ce57586ab15cd129e4308b0c88e700b43e940c981922a7a236ca690d562992233cc810e161642232c6650081113e1248ac0889319a41878fc30eb9076e13d81da84931dbc12444459ace24721c7c5e7189509263158abb0492111455f424988922a44227866d15760e3c53a82210ee22acc55780f10926295c932836d008e3cd442f88bf04923cdc2594449889e19b455d838f14ea2ab43b88ab30822295c2618aae8823164c78f438f871e0e04556438f871e1194224438f889e2abc3388abb0f1e1dc43b684110b262acc02684930bfa2ab410b838f129e2afa232c7e11559113e3018ab7155e1dc45598ac50bbe2aec55c860f131a286c249897511fe2b1455d844f00222b0c55c87711566183c430870d0de2177c4ba84930c56263450d89d7121225bc6e88f451d6a39b411f8b6f14ea2e446768ca91f99113e55d852b15862ad406e8aac88932afc55d84458eda1dc41c7442d83d610b41ac44338b8e4e720ddc5e5037510b63b28769112d10867de862f0c5a07ac232441da0720d3a204ce5f07ff22647f843f19fb6035a1f3c4ad0ab90f8e02588da87ab1d9c79140a7804e029a1e8c5df1bc9094638b825082b300c46b940dda2820022040c0dd010105260a48080829f053c04040d381a6020206bc0d70101035606a808082ab055404040b5816a0202050c0a10101007600e81588037006c0ac43cd9aee33ea1cfcb2316522c7c571889b16110e2e0108a6a850f036c126c76d16510906362876d01b62ca45918b1b15c62c7c44d8bfc83970a2c177410f8406078a06dd03901b6043c0e5802d12a227c4072863d0ade1e141a541cb8ede043a0d1c3ef0871043e35086c50346043c0188b4916ae2d7c5608b330dee2dd44b88db519f62bba093c923166d043e126803101b6068c81c86cf0d421ddc5af8ac116664864751896d185e33c458189f101ca18f425340db84821b3409381a3006240e435080db0272163c5af92190395036e01881a324d61b440939161021e068c06d81fd045a1ddc0f186930b324eea06dc6d10346049c1439161021e40e404080db0b8615ba093c6cd03461a84093824116ba2b045538b03071629b21cec5b317150e2e06589d884831dbc0874127821e1b3436286a1024e09043b78b5c84831b3408480310d8a068c81c815d0d42487c4b0896511d624341208a0b16b62d7c5628b3712462c1c3b88b1915e63efc29d8d4d192a18342f085dd108a28d441d814107e24bda120c2410ede2cca120c6a10d9a068c362921f12ca24344ad8c03021240e40ae839d16062ac458089e30ee22bd41c58e6b1f22177c79e8240873b1a8436681a30d8a487c4b2890d12b6224c4b18db5021240e40ae876f16ae280c5608aef0b6614ec6a6860d0bca178c51a86ff07ee1cec1638ff085cf39846e6844f1d39049e5528aa9154e2a7454b877119e216cc4ac88d71529043e01886cd0d8a068c350810f16b22d6c5ab8abf154a397c4ad8771180648a484c410f80621b340d19039021e049c01881390b26163c5778b5f16922ccc44d8b14821f043c173437d9d524902173c0310d9a068c093c02d16062d745af8ac116922ccc55386f70b661462087c0310d9a1b140d186d10d42458417387710062)) (q (ReplayFast.packedGroup 6 0x2a42ac816f09d6009c3fc882d0cb5029662e831b076a0cfc617879902de009c6d980a50ab202a432d8c2f076a1e6472f84eb049a024c44a831b105220b441d87f90bfe0a846378b4307320fe40a040a598ba0c6c1da833f185e1e640b78e5f09d6009c0078093114a029405e8a03167e416490e40a5863630bc72f80c90cfe31741da833f001e2cfc61783b50f3205bc72f84eb004e024c44a831b0bfe0d643fc8817108220b443780a50826302a08bc38d065630bc007824d1cbe1a8435983b50f32045c2aa84eb113a1f5c049889518ba0c6c4dc8b25167e49ac232864103ca36cc19f816f0ff2205c416886f0ced045e6178093001e26e41268b0300ee219c41d903b16be0ed43cc8e5f112a317418d8a4907a60cfc2ac80c50826229408b839487a700a46178e5f0d660ed43cc84eb113a1f5c049889506361fe440b81c91082215c43788a503ee0f4c05781cf2579104e617903b076a1e6472f88950636156406288a50282065c209411787ee0fe408b84e088273fc48f784cd022d0f968008ff087a70ed418d83951d560b4480042d38c1e2c32147ca0313722dc2128c53b1ce909360188b25001f1db400741c9855646ac223400f8392003c59441c98ede0454007803101ba0e3401681c90bea15b20e4c115001e2d0c62e8c2f039232ec5ad41c98b2629c412880b2822b003c62e8115039200c4059876f005a164c538824d025609461b58be703ca09fc56e424d806200b42c98a71076a09041f981e50cb107b623e8bf08393003c126412787260e640cb8f8c822b003c62e8c2f076a1e4418d876d016619c472f87990d4216bc32081e5067e02ec2b78126801f0f4c62e83b507ca003c5678115165607b46d98369150219cc20881c883db07940f8827f150104561f2800f159e26944f783d3112a31741da866d08221dc45728a63161638841fa80f506d63fc46de8be703da403c0e7888d03ca20dc46e827f20222a043f98047107e19e408a400f87ca0f4c0498895185e0ed418d8e731cbe1e6435084eb0b5e003c311825103ca00a41558dfd05be205c42b8003047609fc0fb8acd039e0b4c8e8425187ca003c61783b50f3216bc72f86a107a6317418d8db3067e02ec19585730ade11f42c9807f0cda1f845f8830f0005003e61783b50f32397c2758e7307ca1cc404988950636032433f800f13521b041fa8c6e801f30bc72f80c90cfe0ed43cc84eb1ce60f941e980930bfe003c4d08acd102e1fe4437882d04a207940f8827f14fd09462aa889518ba0ed418d8db30cee0cfa007cc2f1cbe03241da87990b5e1a841f283d318ba0c6c1c6825b08260cfc05d85731bf6003c240882704a241fc03280670b22452c7b0852921fe0a3c29e4413985e397c1da87990b5e17fc33f84eb1ce6024c44a831b005207ac31388170ff221bc4208c0b026e169c2ed83f5115a3fc4057862a87cb024c44a8c5d185e0ed472f879909d60f9465d85ff19d22cc41c589b50b72205c3fc886f108238841fa836b1fe22f9c807862a87cb30bc1da87991cbe13ac35083d30aaa024c62e831b07ca26945958b31113a000c338852e87cb1dbc61783b50f5e1e642d78e5f0d420f4c62e831b071a0f9400186710ee20e7c2f0857308fa11ec34683870c82397472784128d1b0f4c61783b50f5e1e642d78771073e0c6c62e8e5f0d4217842b988951c4204dc8e843e5985e0ed43d787990b72024c44a8b3913522cf41f287d7113a3cfc41d8867076a0e349b08e2107ea25bc0558ff1111244bc112822704f119de1b580a48cb30dac6d943d387a6196232dc36b01a1196661787910eaa364a315d001099b01cc0a04093943e13345138a470122024c62e86590c562f9c0f2827f142607c451b866d0ee210445158a0f114603d44198eba84ff31d43398381061e164c13f46598cb202ec52184cd144e291c62e8c2f076a397c3cc86a10d6616bc51b865b17ce07941f98a2e8cb70dac50785930add19662668a27148e01bc036806b00aa01440298c5d185e0ed418d833b067e07943158a4306d2284c3b7876d145a293c0258a371cbe19c46ca462b8eda293c0018c750b260dac50745f98cd242da2f0c0bb067e07941f944e789261c0464844cd985e364c2d98a32888f189c7fd422b888e3ec206ec03104562d6c0d08b4301ba171c5b086b3166e458414c80b3047616bc50588a30ede2d34307877116322bcc29d84cd0df61be47a585e10e110376018822b16b606845a185af160e139c06e8b61166e2934579422b87a61dbc115428798ea2b72115c03103422d0c5a6860f0166458418586730ee217e40428aab050e2c64538804d06d603d41338217223e33da042c673045602122fcd01f0165068632d81a10062010431580b283430684018865b0bf21964016812b22c2036c10383f2834300c432d8b5f006202cc01691610b9206822fcc0310bf119ae0aa83aa8cb700c43b78b5e8cb300c45af462b8ce201022fcc0b316bd177601f80b88b8730bc81d4387870e0fca2c8cf610bf2169224dc01f09a9114e15e818300d10e1e0fe820700d2052c24342cf81ea2522078c973121a25bc62f88eb1a5a30fc83d886d1f7e0e1c77e40b395e62a3c0598a710ee21dbc24d8b4c81672a3c34880f115560da42c880b2850f104456e40b381662b7212ccb7d04b102ce34885550256) (ReplayFast.packedGroup 6 0x147c6dd835b013504fe6a18c5f064e36ac532406181921db405285df0ede37d404c8771005a11b403080a3201225bc4b68c0318c230bc059845d0f2a1e5c2d783af0ae615b42c981970239028e3398c750c060e04187841103ba01345ef40618eda1dc43b7846d019202942ef8df50146092409f85af0f2a35ac4b0895b00c2300c0ac413f8eda02942ef876f00c2014401a80c90eda02942ef876f1bea1dc409f87b70f660fbc0ac89610f2e0ebc1d290351c6627b4109891317c21e1c32689ad08e5084e0288035019218bc12781f108e62a1a0acc0a51bb2350c317878703ca19347198a8503e227b209fc0c90ede37d43b8802d0eda02944b7896d1bb23184617862f08ba1e5c0f285730ada0ebc7198593032d028e3b687710ede11b405285df1bea23a4002896f12da01846ec8d43185e0ddc8868786813302fc3b687710ede028c09f821300a200d405f876f0eda04fc3b880a3014a254c2ef802d050e09642c9809901ea45cc0ac831511d20fd41e8896f12da25c44b992210926123c4448c2f1b6a243429d89ad16962ce48978dcb19160b5c4b341598ee21dbc016876d051a019c265914b232205642c88e5d0a4a13f45e5857316e602d2146c76d0ee21dbc14b84010806005437684d126550a1e3b680a50bbe1dbc01685af0b8a09fc4748249271e347c14b427f92de25cc62f890d1a9a2d1c193838a84b302fc3b8876f005a1db42b68385104e4caa05fc76f005a004400485c7017e1df4286882702b216ac36a8214849b08fc63a8381061e1c5c0ee4247803e4192102c387040e07f40d885a300d224dc05c41c98cda071e373834e83530204795876d082e4a2c1d24145835a15e2099c321158104be5af8ac116922cfc30788ac82572d5c5a48b3f15162d7c37b822107ea453a055c1c1020204ca00ec1c1020204ba00dc7d900620dd41e18c29080a02ac73881c1003a006c090c0d5069103f616d88ae81570f0c148409787b23614858403b87260e6c0b180aa80731f7c512866118322fc43d6830d1c2100d650180350ede27da01ac03513ce1dc4501403784120dcc187866f1c8a09a4131803723ae11bc0268121104900de337820907ae2f3a01ac9eb140619240168031141600d401c803b13de177c04b88f711f6317c5db888f12de2f4c4fd8ce313fe04ac4e58c6707de00c45058039006e00ec731912f13a603f4124412b8b263c7c4ed40978062282c4f785df006e00ec2c24035807200dc01d803513e631b449388dd13d600c450589ef0bbe161201aca03007200ec33689ff13de00d445f8be11956194c3b28f7281230c8c1e5406f829602e2036c7010136112c1d0406b851a0a140a78145099201a202ac087082d014e3988cb916460044592400f84922dd44b7896d1112003c1be4051948e04ac517802d1146405c515806b00da014c037805100aa28b40488a131466025c9b989051806341437886f7148608fc50f407d879201f437587a48153052403440978bbe228a04ac6a50b050246523877114560244521806b00da014c037805100aa04ac5168a231466226c451409180d601b4029806f00a201540958a2d144608840d4806b00da014c037805100aa04ac51680950122025c3b68771149e28ac25f80a9119228fc40282df03ca091a0d4c06b00da014c037805100aa04ac51681a90c1e08845118771145612fc2498803117d068636284b282571dbc52341279f0e0bda08bc0a516bd0376102920f271a071a059c91312b618bc3cb81e5075e48ca052c76f0d22045c09580a5016603745a186710482190431f81fd040e11ec23e8069126e15bc0d08b2881bb1dc434881170256029431181271652037428688270b4a16ac9dd8e5d029a2f2c12c8154824f2ca408b8b5b16c21acc5a6860f0ee22c6434880a5166e03742b6845d0c5a246c5fb8db115e5045e05980a5050d02fe1748d36814b1dbc3488593009a02cc56e8381014a0c3c4a7823f05d60772052cadd0d2215546358af3169a164c0268a71166e02cc11d89c1149e2d6c095853b230e2d840528aab017e2d0c3598b2901ba045c2ed83271e9623cc47b85b70b7224546da82a318a1045e2d284cb0af902965a68a71166e2704527855518d62bcc08b8879117e049c0528adc824f079456e849314e20dac18c8b37065602cc13f8b5b0256049c29d9187095e2d8422e833b075e0ed45628b2901ba15cc0cbcedf094d02963e3855518d62bcc2bb8b4d14e20dac059838106322cdc4e08a4f0926165c08b8879117e0cf419c83af024e1f84187823f014a10da093c0bb166e2d6c29d84af08ba2ca406e8572822f124c07a836b170232ac8638cd920220c9c810928e814b0bb40ee4093849a024c0078b5e8127029444a8c2f076a1e6409383f51fe2073c049823b049a2902049cc2f1cbe0ed43cc84eb014a00a4049831b0392045c4524127801e16e45994117814a30bc72f82ab076a1e6427580930052205c437881310aa1fe44208895063607dc6748c0b015e0504039819707c902a630b84e6814b317418d83b5067e009c08b8093112a30bc72f879909d605bc052862301520a843fc86c110822294341812685430c6c617824d001e225463783f516bd02a662e831b076a0cfc617879902de397c6d98093112a15640548359054231bc1cc8197028220fc415865a86b3))))) (q (q (q (ReplayFast.packedGroup 6 0xfa4338841923fe06bc26c857f0aba122422e845b0c8607f405c42b38fba0ddc5f488650d6a30e2157c7dd0eda1dc40048edd014a1dbc6fa8ef90b5e0abc159837717d21ad45be42b39a2a2c7c4b78c5f0c1e45940788b2a855f0b4c58742ad89f623b2155c0b300450a8e04580228543183c1af90f2851f0024566409188fa45e201ac03501210146028828e852f0144360429380a23bba078c03501e10a4601a805108e50a3602880350841006601a801882db01440b64287806a014423a425d806a014424640a7806a0144053425b806a0144822425980a200d41d841f580a207d212bc051058501de0288076821701440854255806a1fda127c0511ca9093602883be848f014401a8328846f00d417c4219806a4162109c03500a240f209dc051006a04ea108c05107c5081602882ac840301448b141e3806a014427141dd806a014444f41b1806a11c20d4c03507a9069e01a80511915069601a8f9c832f00d47ae4187806a3ef20bec0351cc905660288eca823b00d40288fe4822b00d451a40f3806a12ea06dc0351935003601a800c817f00d43f740b5806a1fca059c0350fd9026e01a805116dd026601a8051103d022e02880351035022601a80510ff5021601a8051102901e601a805100f101fe02887f880df014440b405b80a2016a030c051102500b60288b90804701444074021806a3bf2009c0350fd5003e0288035102100263b8876f005a1db40078013001201bc01186a10db60b0415a82bf057648940108347069a1e0c1bb821108f606a2010c3450eda02943b8876f24de00841d5824916ea04544b640218ee21db43b7926f014a04dc0108397049100863b8876d0ede49bc1a280a5074a0fbc62785af034a008476f89690ade1df43c2843e804301443b680a50ede1dc4709895b0f2e0ef43ab896f1a8622241a28c4f0b5e24ec4828319053204242c980210ade3f6c05a9311042e0d941a883b3171a2ba4587922b165a14ec07c8fe2804701bc0098009001e1dc43b7802d0eda02941f981e5040e082c15882bd00c216bc03f863f0cda1e041a2866324de48942b883ab074a0c6405d8edf07de008c7098c4f10f21a9419e8369150d01fe030806f001e0fcc103804f057a080415882b70416019c00987710ede00b43b680a50c6e11ec2b3856b00fe0eac05c8249010a2fc43bf808b1d720224082408b8ee244b4208817c810b000c937407f8ede00b4007847b00de0fcc103820104161db40aa853e80c301bc00783f304020adc105820700261dbc016876d014a018431b91d108f602d40aa856f04923d443be859301e62952037c013001e1dbc016876d014a4584037807f07e6018431b91d108fa11ec0348729029605340a3856f03fa09247a8877d0f0a164c52a851d110a1064738407f801e004c03787710ede00b48b080090d4202148e8847d08f618f410a80690efa1e142c9814b029a01fc4a0859080ff1db4052824907ea3d4409b876f011647fc1498e7103c62b6c03f821725ee27b466f40858d42003c009806f0ee21dbc016916100121db42b9856d01761df43c087850b26190c3428edf1c9e16ac81f801509e6135c0d981a708a6007c1db84390492165456d406f8ede00b48b0806f010a16ac8e884f31d0102163b8876f005a458410a87810f0a391404289f10ae6097405a85911d7a1692042c47d0c7a4292037c76f005a0fcc10180610c6e474423d814b069d0186883863e8027003c3b8876f005a036c1f9801322c2096c4c38591099601a403080e5040601bc0a581b1090d01863b8876f005a003c06d801322c2261c2c884cb04b60fcc10280690eda083429f90cd029a24644594013801e036c1f9876d040e082c1588201057a2e24335853e801f1dc43b7802d0eda0264030809b0e2a12ac00780670d96150c0428591265a1a74994824919de0b8c15982af0166013c0028013069a353c4df8080816719cc3b1877f04c5021604c80610136149c37880bf0eda02943b8876f0d2a02140a983ad07560fbc0d983af0b4e16bc8888b4b162e48bc5a08af10f66028e6a28daa810b018404d8695104e134c04c8715001e019c2a186cb0e2e1bc405f876f005a1db4052824916ea25b461780a30ada15c42d78085000a09349a140858ede00b404081ff03c608dc1bd808481471db43be87810f0a1d8c18582b705720d1c002400f8132018404d85270de202fc3b8876f005a1db405291611ec2132c4138695244e01a412b89f101c2479c2ed8249001e3a8c54c8a95154204fc4b7409b80c202643b8876f005a026c0519161016616442d286971002091c51040b380c2026405191e10ede00b48b0876d014a026c12483f5017e3f0c4139227140227c4070877d0f02001429a8759049a176c3508adb264a0d0a051c6cb12ee1a647e182af0ebe1dec3ae409b8ede00b42fb83ed13aa47840a685ab094e060c9134061817e1dc43b7802d0aaa1db46fa809b00c22cd45968ae5165609545978dab043224843e6901a8137026405f87710ede00b43b68b0f16222c3458b8b870136176c74989210f86028c565409b8ede1dc45878b0d017e2c5c278876d170e2c446fa8099005a02940c38e3f044225b46018a7d185e24b474980a3016633a41c88e4f075e0474135841680c302fc3b680a50ee21dbc2ef806116962bc493a8b530f92) (q (ReplayFast.packedGroup 6 0x16621fcc00916290fce004859a87d3002458143e580122a9a1f1c00914d90f5e004877887ab002433d43d380122d221e5c0090ce90efe0048b3e876f41741a243b3a0ca15ca1d8c0091a861e82035c69900d61a5a1d4c0d301710e7e6518344847b08f431c417382e610f2086c10d19f50a1e2f182868733171c1a2439798be036a1cad08306890e2e2f1897483bf25bc1488d04838b077c25a4125824a071209ec13d04ed0e1e0188116870717241a2403180620d121c0cd3b06890df627f872482ab05541a2411f823e18ca068c0d1067d0dee1a280090bb619f43d584950b4d0de67c08022801b00344264283850612f21bbc1eb01690da618f80b486bf024c772435b8526182a1a0c6510caa186424c41d38faa074c1a043599142065a1a8c5391a190d160048b24841f0f0c1a6834906e6083a1a0c7d517f50cee05d89ae8187012405f880a815324b4347406b85160a140358015098a030c05441438802050a194c6b905450c9e35e802c856b30ec15a43158c5e0ccc3cb430d9de208a207ec0fd07510c2e23e91791c79036e484896112de374430287950f32036c272820485c70c6480942d380f221da159c37f1d350ac621a87510871027e2db809e850702d446740f192e624346a68ae101e22a52130c8e710f23ce2085c9550215053e0a783a6843b1bfc10e8cde83c31424045906c831f161c7904177822a182a0b9cff70871056e36c8ea6827b21a404d4139818a0334155411986ae31b2020cf01008204643ce86cd16fa1b4c072818f0ae6120400f857d04c104ae0958ac0823301041ec8ca3230e2c92083c3d909da3c048c38c31020e04649058e11050a46340bb842302e6315208ccf010d9a2df43698ecf01ca15f421188ef206a42d2020d18700820f2459281078b8e42c40a684a68083461c5928119020e01348c38c310b8e01043d586a116662d5c5778b491f362b02020cf0109da461c6188041056249ac1ed842f0856017a08cd18709da2d7a083c4ed230e30c40838b5f1862007408c918718622cfc3e282b08233461c5a4918715de461c5999187126a2c5200ecf0109da163c15981191c22173c2e3879f02720074002859e82730a14996894b09aa133c3bb858c82333c0415984ed230e482c00e80e7800a113a00ec37f1e02461c00e87ab0ada15bc2178c1908ee11f427780d70d3a33bc0f092c304c500761bf813909da3c048c385d11c22173c141879f061200742b580d702b60b4c00a85fb24f64d8c073813d0232162a169c1010c9606cc2c5877705a5056e24f8e2e803b0c241bf85c1003a056c2ee847b08ae1a7467787770cea0b8c13141398b8e04e49dd90b10996306206fc3d901be1eaa158c4ed230e1b34480863f08fa11ec60c843309aa334c1588e1085f3174463b42838b9e38442e38283093508e611c82e30e2e1a62176c5b70b720a8a175c6fd01350ba6127873885bf3a7c6e642dda29a1ed2169c45905a50b5e4b58c8c85a7127c9de42c98d4612a2161c8b908fa15f215fc36d174d0af660c921680731b5c01c42bb8b72181a15cc06f12661b0a15bc0e31c221e7c1bc91c2856b02042b742b38f3a4e045be42af8a76174c67d42ad8bb6349459242a181ca210c034428f81c2062213fc63d0ae509f630b86f70a0e1ecc4b7896d1a8624b4327850b11c5061630b86f704fa25c44c48f8705a206149cc427d8dee36d45db8737059233d2120c345048107ee0fd819e82b305c40ac424981921e52120c94d16a108fe5ae8ce9167d078e01087b683931ac43578022835f232c98741859c6e24f20abc8d50772016a07fc5ed1515029661683408023080c80c4009851e00243b8801116110236141806880fb0b6404c401180fa0c643b6800900221dc476e80a50ede2c6c58f8b27011a1f3c3aa8af71e32348c59080191a5a117458f8ae3073e2e9416e8b1c811b00243b78b1f163601f43b687711dba2b8c1cf8493011a2c74336841114c201342618e630a0a29fa046c0090ede2c7c571849316361db43b8839f00fa3b74052860f1c1e2184378823f01fe29fc2c982a080fb1db43b880091dba02943b78a9b011a01f438e81c9163a2c7c3078b1b15c6199c2498a611d9a218447b86f1176e08fc0ab407d80220024593876f163e2c6c3b687711dba02943e78af700fa23cc62f8c09185e078a046c0090ede2c6c3b68771073d0046004801106320c84124808d153501f658f8ccf15c5004614780110eda1dc40048edd014a1dbc3ee807d030a1f3c8c381af068a1eec4b7896d1bb2350c4968b0916460d143c587650e8a2c6c58f8b21126a1a8c7528a29223a047a0c2c07d002200243b680a50ede06141a2918716461bdc3ba407d8fba1db405283ef07ea01f412441858eda1dc40048edd014a42e43dd896f18be09040c28fe1161109063b782411bea461c72b8afc84831f743b6877100123b743b79379035f06bc0e9c5cf1c22306437187a4830b00441c58973121a1f743b6877100123b7415781af0b5e06148c08b0a835f46f43d141858566188c2aa8011071625bc6a18c5f0fba1db43b880091dba02943b7818511ea38ec3d28bbf055a33bc13e8deb04fe03c20c2c01107161f743b78c390dc209043718185030205ec0d78381070633520d7c05d0ede09042aa8c5f11d61db43b880091dba059421f81d30606) (ReplayFast.packedGroup 6 0x111c1fc800d1c120c3c0c68e0507ca38540a4893703be0e9c05c888907de100c07680b1033900365128661052a45e47c1800d0806100438c8233033a129470a84270eb100363308f831c6a0a5416b83a702920d3a005c0390826131c21984c9077e0044225842b07a6002400583f9035e19344b78889001a4f3c70483e308a60884234400d8c9a25b4617896f1a86111c1f28e731e320724450825480170f4c20986af0d621a842bb800b001a114a005c3d30c2e0e342aa84470d4200dc33783e5052a002c70280a102aa08144b7896d03f222a2102c7b3133e176c1f784c5074e130c8bc41f98c2e1abc3588c2f125a39cc0e4807f10ce154c228844d03f1002e1f286af0d62155422386a1124230bc4c28e73040a0724003800b109d00362bb861708261ef45db800d114d086e1359074801b15542238205000e002c0064205976e25c43d985e5224a267c490892d0c2e0e34102813d08a21a3a102c617071a111c4908bb7185e24b44b887b3133e44942ed85e5027a1a3c26f84b911aa129c02d82051ce60f9209ec2d10279003630b8553001a2144468821b139e36ec49085e50bc624b4289809a852b11ec31f403988661a8401c83c9073d02961e98421085649642294039886610ac26483bf0d420e6414a83d30072108422787ab075e0f6460c83e508fa15cc31f8645017619940f280ff014a3dba14ac399086613241df87af0022112c21586a10c9213443ef87ab0842175c1ec83db18320f7420f842f08fa15cc14a83e31e8e104491183f8852b0f942158701089e042476f8db9098a0a542ed8e3f12de22241fa836b19be2ea410b83f905de126a167c6651d090b2e3bb81ae838b12fc26a412181d20712078c7a5081645d2053c4e509d613a46318dcc810f1aa4353802280371cc419581af0896045c22c8d270b5e03c2008c4330266029c26483bf0d420c641f283c306ea1034008840b0f55004618c83e509920efc05383750786382435080110242103423c863f08a60b2c1f487690ece112c2158413098e16cc00d81170a46021a165c0a702664f3c0dec31907c9029e26483bf0d4204cc18c83e5014e06f41ef8413098e0816261838300d2082c6738281259e25e404041bd814e13241df813306320f94704845307860c9419183e3089610ac22386a1190a104c26386a50d6200c408b8205037a16e40e480b308820b2c1d38345098a14840a142cb829a05541018ec70502339a102c031022e0db422585db035e17942f184c50eee0f4c1108205010e10444948bb7008e20144b8824b133e0b2c11b4205829a0d3a0dec42b0d5e0c6419087690896111c06d8c5f1a420fe43bb83d3001238fc20a8973040a24340de82ba810f198404340a786320f9409982cf09920efc704845307860fa4225831907ca1a8464284130b6610ac35786b109920c94191832107c60efc2238031022e0e5c3bb83d30012088418b80a70bb617942f1899f098a0fec22142cf87d20f8c26483bf02660c641f28e0908a60f0c225842b0d4213642098beb1aae045c210833b0eee0b3c1fc433b884216bc18c83e50ed210ac1e9822124b20ec4490896f18121d5c20584bf0abe0fbc19d806889b316bc1f484c906320f94192832306420f8c1df844b0856111c35886af0062045c1cb877707a6002411083170bca178c053899f07de0fec1d3844380a203a422090c102a9029e3b4896f12da23ac6a18c2f0abe15745e987990886029a18bc6af1c7e10544b98205121a0c5a1cbc3190896111c1fc81af072e3f8226bc4b9094d13562058068838b0eac0ca81c4810f373c1e94055810e071402a42718fbe402a111c61104e207ac11188188993188c239c4c908e61a8421984d38fbe13463d287a308163062267c7df0bf1133625392490689132e7b8894127661312051c42b07a60024051864c899310ac21086a3077d131e21586a508410bee0d68014821715240854127824e0bea000c31d000101ae88c806a85cb018c17243458b560d12262c5a70689052e0a58344898717141a244bf8b9a0d1225dc5a10689051e0a38344829b05341a2415382a60d1225ac4c70689102e2e5834485db17cc1a242bd89a20d12146c5ef068909662698344830b132c1a240958d4a1bcc29d8735127a24b40188117030a24ec60187b30bca449449f8dd3193a0e4404a829f05da378a0b6c31b04b1042e2ef810a800300040b6421d87f6087212dd081051907d63558e00831b19bc205413980ce0af2013c027027101560c68054805700ac12d4029805207d20b2c05d02c912ce2778838895f0dcc39344ab8da21ff2254c45523d5129e2d28344893f16a41a2449b8bfa0d1224cc5ad068912566ef842107a610ac1df8e3f1eb62f22246c421089621ec20844878b6629321d4c03f075100260048fea81ff002407f41af801206ba156c009055908fe004823e825700240954133801204ca028c00900a104be004812e8903002477b4477801223e223ac0090be1101e0048406825b0024096447380121882238c0091f0911be0048c9288db00244354465801247ea22dc0092375103e004840e88b30024905445780123312229c0091515112e0048b32888f00244dc443380122b62215c00916a10e260048388884300245ab441980121f8a20bc0090fc9104e0048b5c8823002457744058012))) (q (q (ReplayFast.packedGroup 6 0x102460182d304d61ed400a906f0011051e018811707ca0dac1f1831902ee1a8407f843306ce10841828413089610640a381c10386005481c8303085607244ad8c031cda349c19085db02fe059427984a68393104c3cb845b075e050c21b4147860a00c420c841307ca05dc350843306ce051c4b68c2f01261e5c22783af0391051e18280310832112c2098421022e0f9418c817701fe10cc1b38e6d05820c0c00a832102ca10e40a383f5089e0f1c8bc903909e610ac69385db062d051e4c487b70856176c0a3903886431a841f7814313121ed4629844f08561bfc042809b076a397c97b84092072210443489612002057443e8320858310fc21e805d05820fbc0a187b707d6176c0bc84c4828f051c26243219f1a0cfa182c6cd00620c141f7811704821084350844b0f6a25c46da8cfb08210c1601881170d9a10ac21983e506d60f8c61c81c304820f7421086a106ce10e421a879d05e2391c174cf6f0f660dec22742d38382192c08082c11aaa06d20bbc03108220f941b582d30842112c08b86a108660d9c0bb90390d9a104c20c82e90bb60af424c817b094d0ba629d815d0a060ba437f83050f2a256c4b28c03121a39b408a8608860b16bc15e8381068a47fc73842e99ad61ecc15e85af12da024c1c0844e82ef112c16984210a760f941b58447022e1a8407f823b08660d9c215824102ee104c04a83d30596396c2dc830505d10c5e1f78165094d0ba66938e5b12da25c42db8c2f1b6a227417443058a76111c03983fb0f6a313c4b689730b6e30bc4868777113a06bc1ad4177884214ec1f186a11872070c18283cd0f6905461fc815102ed0c1661c83dd0dc21a841f783f5051e10e422782f10f3a1cec1bd848a85fb16bc26b42ef87ba0aca16bc2bd094d0b4e35086d70dce1b6436280310896045c21580ff08660c3c1b383e508260dac1f181c3051e0a04146877707a600244cf8617189e25b41d085af012612e424f814d089d0a3e1f783f5086a45e42274281835e0fe43db834312da0ebc19a83b5185e0bf4227879507d205342d7828e84ef053426242718bca178c3d8873d054e3e1c169812684bf0534147424b830a129a117c2bd0d2d07e61f2836b07c507b60a183a683c738140aa84c4839f1c1420841c9828610e20d5c04706da092a053c2c504ed01d61fd808a8077176c26240118356127a005c66f061e07b431f4003870e0044215800b07d200ec00183e5014e072421082cb0eee112c1fc854900ea24146a6841083931324008842b00160fa401d800307ca0efc35086610c7e117405382cb0eee0fe42a48d2d00ea239a053c44b0d4216bc2d984130f560f6421940038076002c1f4842b0f5e13243508003089e029c263842108261ddc00d40a78076132421580110016000c22787770e620fa4225844707f206bc2a480a700ea239c48281c91a5a04ec01086051fa61ecc16c81e1095a1a046eb41c98d4216bc2d9841304e210ca03acc03128e1a043d94003800613241df803b0cca1a840e484c70c7e0b3c20987af00ea113c22c84fb097e01a203ac42b0392108435084c9001600ec2638413039e26244b7887d077e199432081e50c7e1a9c354825f07ca0fa4223807500c220342158421131225bc43e81e507d208ec22586e9009210ac210898908ba10444b78dd3190e10820e7c3e90f5e10841df825f07ca10ac3bb83f50036113a0e4c4c9007610cc00583e9002210ac3bb83f9035e15241df86a104be0f94332844b088e18fc22e84d3082616cc0108cc70d02341209dc44b088e0fe40d781e28153126c26240878cca1c6c11783050cbe1d74254863e807710cc35084c9077e004400581f9007610ac1e9861700121ebc1f482d7010e0f2426987ab0bae12fc2058069040e2e5409c849b04d60a0409d83ef0746267c24c896d097202a209dd09d0c8a054c0aa84bb08aa4bbc00a408789920efc008800b03f210ac1f483d3007638241f280090896104c30b8447010e25b44cf91251cda0fec044808b013623540e4903b077a03344b0896310fa3e644548931067e06940e784de810f1abc3588447185e261481d81c9005a065c043899f224a39b41fd809a810f25bc6a188a0807713241df8011001607e400483d307d2112c215844f08662dd44b68c2f0076104c26385b3006e103a01dc6170d422dd44b6897d112a25bc4548f9911120fd4225844709a21f7c21086a90d4e00ec710839304e609d40cb80b5010e04ec2da815f05dd00ee1fa86a1075e1eac25f840b00d2081c09c826b0736058c043883b032e00ec112912e85df178c2998c648463022402888d5046107e60fc843281e303c48b842d787f206bc9ec41f983f2113c229842b07a6185c004800b07d20044225822104660fbc1fe83fb1a9636ec67a854d0a9615242f189211252026c04c805118ba24b444788cd1062137c13581cf20ea0f9407f90c70dd203ea119c45307a64a0421541f988a610ac1e9803980124d02005c4c9077e10ac35084330072104c263800b089e067400483d3082607e401b83e5040b024c89841f9a682114a0cec44f0826112c512819d0afa0f94049896d0eee23a41fc419d8cc2289422787af08961ddc1fc8005069e143c7678de706ce16241f1400b8072104c263843309920efc008844b0d42002c3bb80b18cc20a5451291790856) (ReplayFast.packedGroup 6 0xc3c20883e50632111c1df86a100761f643a5811700ba0fa42c783f9035e017c215848103be01164548dd91ba6153c2a8863303ca0ccc0f58269068602fc02283fb07fa12c404d405f8d420d9c3648e7f03860a3c140405d8b6633c44b08dd911d615742b28765066e18ca01dc43301fe07e4086823d08260c3c350836700be00c43648e7f022e070c1598179051e0ebc02e803b0685017e08d843301fe07e4086823d08260d9c057830f077e10ac09687d102fe10dc0948067075e017c3348d02825b02bc240842b0896046c21980ff03f2043411e841307ca111c1df86a107de04b41f4858f07f206bc018811703be0d0c6ec83330c6504b62d9915112c237644758633066e159208dc031086603fc0fc80af021a0f94203844b08220efc235845d047a104c22386a10212045c111858f04ea046c1148e7f0856120428a80d3025a25b42568e071cda182c2dc8292823702bc1b380ff03f20434203822304de1d2c3a7874308ba176c3bb811b0912257c0968e7f0706129a08dc58f0b1628041be85c100d2046c3c44275815e03fc0fc810d0866101c111858f022e0f942258411077e11ac22e823d0826111c3508907120a30bc4968c030bfe1e547398e6d00b616bc46a857501c239fc2158481001e1ecc26e86888447045c21980ff03f202bc08683e5089610441df846b047a104c22383f9035e088c4848907120a317c6178c03048a17fc7398c6705b200b41aa809b04e7123c2c24223835e0fe408b843301fe07e4057810d07ca0c642258411077e1184235823d0826111c3508223036e070c15d8e7f085612040ef851511523764030855106ee18ba111c43303f202bc1df810d01fe08f41f283670822104c2258319022e06bc139827507f2118423584470d42042415883ef0686319c1e883bb077a25bc14080f901ee01840118e7f052602d42158fe70446022a13ac3f90d420d9c256860b036e0ac41f78c67050225b473f848101a509ce0d783f904de045c1b3843301fe07e4057810d07ca0c3c2258411077e11ac11e8413088e1a8408483af08621e5c1a1828f12c2256c4b2835507f60ff43648dd918be300c48685850856381c39585b9023909be08b843301fe07e4086844b047a104c20886a104de0ebc3cb896112b6259462f8c03121a09cc1fc81af18ce0fbc1aa87d10b0a06dc6ac427383f202bc203805d1e9109be1b3843301fe07e4057810d07ca0c3c11e841308220efc350843f086e0acc0db81c107de39fc215848104de1ddc1e9899f01a625b2137c44b07f206bc0518c670cd21c644b98761121a39da11ec30f18ee1f7c177422981c20e0c2ba412d83f204340968413015e120421583e5077e1a8408b80d3124228740e4c77707a504b617c8f46821b04b42bb8031022e02bc208842102120efc35080ff047610cc0e487650452112c29d810d003a0fa4203854b21a618b437b86fd12362fdc6c384b7093a012445b8808821b104421080af089614ec1df8031022e06640e4876507ca1a84215824112ba33ec086893f127a24ec0f581f31bb224b4601862d0d160d2c4698d26845304b401880af045107260968031015e08a42088421086603fc0578031022e04b4225853b02121a8411d81990392230449e896d19f639b437e824101160074404840724050726219812d015e10441f28319077e1a844528481003a0fa420381c884531ddc23241d7802a45f424241c9922a30243e08fba82ef03e407b8050825b00c408b80ff047602bc1df83e507f2104418c8421088e1a840cc81a5025a0ff42f48e1b01f225bc4b88dd910fa222462f8db506ca3bc40e486f70452216c42c817710e21cfc17b823d054a18bc19f8fed030d072621086a102ee1cd20d2c5310dfa35e41c741998d421bfc87889711b6a33ec225412d8062045c07f823b015e0efc1f283f9025a0c64210844702121a84045809b105221c40bb8199034a15242a78551017e07ac3178913123a24546018883127a1cfc09382a500ae3c3c19f41a5914e22a45d58db512de18bc39f81f3024d0666084809b07f2111c3b28481030e2df407b815d022a0fe422581af0e3e182a0bbc411084214ec225412d88220c6421084470d42104c025817718062e046558e1b071e43c40458099013621c442e812d066607ac0f987970452049c4b08e29033222a42a7855100a106663b2818701ee0d943d88580825b10841c7808b10e2026c2098411088e1a8409681d70c6a0eec1de8915024e00b449e85370e7d04b604588fd0826104421081090d4204b42358461034a015c2ff8199022a16fc4b2853b0bbe46ca0d2c08b088e008c1de879712c2376443e862f067e1854223808b00a2030401141998d42104c3ca8965121a108414c82ff0dde13cc25385db1a9a112a0bbc91312b624ec2ff87950f2e0ccc1de86351f7611ac0ac802d1c7233e443986ff05ed05960f588d2828f070c25f80d081a72454617831481a30534251818901a609641a240af82ee188c07f843306ce0f9418c836b07c600c408b8147061e1b5c37386d90d8a104c0e1828f085605741f184470d4208ec0b28143089e024c1da8e5f25ee10244b6834312c20664137827504e61ed4629887d0116026c343882910a622a40fb81a5015e03420b2c1c3061e1a8421a843d075e0f1c3a187970686113c4ad85db035e)) (q (ReplayFast.packedGroup 6 0x29e3bb80a6802313dc0d98010814f045c1f28009014e113c10280070866046c20940a7800e10cc07f830f06ce029c4618412814f045c00483d3000e000c21583e5007603fc08683bf0cde112c08683bf071a185c2bb8319088e05a44b7896d115230bc496899b1ce6027c3ca8cf10d1601fc03780af1f9e21bc053849a82d31ed471f83530bb602bc6bf8794815f16bc2d980af07d1043630b80d3124225b40864163830a4ef20a2c8eb115230ac2b1413982d20762003c0070895030e08e818522920d1425381ad03ad001e0188117000e1044210803b03f210cc29d80c307d204e422c87ab1832058c215801d030a1a5c1a28145094d058e227867f0dea000c70c4139800e030c1cc83e8818700c408b84210186001c208803b01fe058c25f840b00d204e42158241084a0b3c1df4139886603fc1f284bf081601a42d78555063200ec08e81d9089e0fd409c826b039a0b3c20381e2839b10cc01d840b097e01a408e81d9089e07345ba41e392de25b447588950aca0cd41c941398822155429d83e5063200ec07f8433027240140f282070de20efc2038b751c3225bc4b68dd911d618947b2856483b30a149968143097631fa0e6c40b097e01a4378894b089e0b2c7514163818600c4003803b01fe10cc0b180070aaa00c408b84210186104401d80ff0856090421283bf1b420ba422c87ab25d225b422783af0f1a0d120b1c55508b204742a287ab18320f6c0c28501229212cc7718482818700c408b80070822108401d843307a6112c0b1844f079207341f480c308b106fe15e8142818714ec37b879107ca111c0fc810901fe08ec2d7817f036a00cc484896f1a9a09c43da40338dee14ec0da82a710f606fc4758dd31a8606e47df88a1019a00cc3f88463018612da0dac53b0dee24fc4a288eb1a8606e44868fbf019a353430685e5036906fe29d86f719f60abc49f89450bca23ac6a181b9121a3efc066860d036b06d442481be82ff1bdc223867f0c2e000c7988cfb0bca24fc49e8d4312fa05fa0e6c03b073d06e66a188eb0dee3efc2af87651e6217940bf4163882214ec1e986f70f220f9418c844701fe08ec21983f51ec638644b7896d12e2000c4758d43112a36d433f8041114221ec15381b907d20e6c1c98163066a00cc2d887f10ac900ce1278033057106e670c873d054e000c16382f70cfe0dbc13c40078062001a0dac8a102fe186405a417f91421944327822704b904a687887b303621ed2054c1fd045a3f4202bc309078a0a141294007822e104c208842107ca00ec0fc843301fe0d9c225853b02520fe400380570bca178c05481b5013643c44b6897112e6024c6da890d089e183421084110a7616bc2d9817f07d106d6219803b07ca104c08b844b01fe07e409483f906ce001c02b80a90842104429d8447036a16e42db802d07761aec71341b5886600ec1f28413022e112c07f81f902520fe41b3800700ae02a421084110a76111c11d8de30d721aec01683bd1ce644444b1895b1b6a300c138418b82a606d209bcc0f22321a5c15e8259030a050c00a9179029d02a62f285db08421bc412087b102d61a5c34c82bd030a09ac05483ff089e01ac0a188de8153111c2d785b90b6e1314016813700d61aec97b844e80af1084208844b0a76104c223805700e616bc2d985b707d2062c01683bb113a1aec4ad834318060fd469387b3089e10ac37886f707a6303c03580a883171084208844b0a76104c0af896d12e2024c6da844f02fe1bc412086f702d60f4c0c58c0f045e00520bfc58f0e6a259c39e8003077e0bc47ed8f4700e211f407080d700d245e4907416b8dfe0baa0afd0f11cda0bac3d9407380ae18246328907120a1bfc37e8c2f180622743ca8e6d0651015e73985b903b1001e20c844b08260c64084823b036e01cc02b83bd1ce606e40b5815f02ce25844b1895b10fa22246da8c0311260cfc710844f000e11dc3db86f104820fbc21c8697030a45e2003c421180643c4208853b0bc601e443b812719f2300c87885e30132215441886b303ee001c0e680fb04e20d92039c44b08261084223810900e618042f285e3022a1bfc1fd8c4f0d721aec14940738896104c2108109025a25bc4b6897112e6374c6178db5113a24342108411089614ec2238109047601ca096d0f11cda1ecc37e8114825310842088447021208ec2ef812d0a7604a43058907120a30bc6018f3d048a22748788079013621dc01681270d7216dc4ab412d9f42358c73941298bbe14ec094895b120a24ec45f889d00e735347a2802d00c216cc149880b10e622c4039804905ee151c73a412998063cf412290f102290476390822e823700ec269410da4c60d4c3da40d18d2e0fb40c28068815f0a540f140a382a6149c035405d8816116201dc0310896046c21980ff03f2043411e8413015e0f941df86a1007601741f4403b886603fc0fc810d047a045c01d841307ca0d9c057830f0d42028c3648e7f03860384147811d06860ebc1da844f0706034208ec5db0706129c4138574814710cc07f81f9021a08f408b844b0236104c05783e5088e0efc350810908563a94489891b17563764601890d12c60a442ff90371ce61ed402fc3fb07fa0472022c44b08220c64223836707f206bc05181df0cd2011201dc44b023610cc07f81f9021a08f42098367015e) (ReplayFast.packedGroup 6 0xc408b86f708220f2c86986a108660f643d58373038a0c2406e4033806200cc08b801d089606241f4877707a6104408cc2410856000c210817f0b5e046467d41898066045c00e82410856000c22584210247104467d8399023324ec60182e8806710841df8117003a0904215844b00660fa421284108067007408b842b07320efc2258421082204642ed8db6803b00cc00e80438246039a019c3e5003a114c1df81f1022e10840038319040e0fa401983d30442183c6958c68806700740fc80e6803b00741f4823b0cfe045c22583e50842001c3bb83d30312188c091844f1ec625bc4b888eb10fa36d478680430212104421086f7088e1e4429d803319f60a9c2d882b880870fa402183e28313108408b83d30dee0c642258447077e183c09c844f07ea3d8c66f896f12e208946ec887d115236d435b8f0d032e0de200ec433003a07dc06940f181e210cc1e48c390f3a070c0a6818881a70e6409c84330082034c105c7770809081e21981d98eee010202ec43306ea1034370805c822b082c1a340598c52181430381e100b20452091c6cd0866075c0e2840b03b1023e1cc843303ee334c60c847d030a023a021c0cb043e1ba41d78042824310cc1ec81230242108c1d380e9029a26bc61c81c508b107f666981c504160c020ecc1d9057a0b92021ccd303ca16bc021826c83f3075c25f811c83ef1b3421980af0081035681a80d504b21a720f7c43307b203941cc90b080fb01f421940df88663c0402082b701bd04765be843308b2047420581d900d1051e21983c9028d054e24d815283c7262437a83ef04362f220efc43307920e540eb84bf081601a4142918d0756108c3cd415385ae13140a98014824310cc1ec8c9902423152081c4a7098a257c081413983ae10cc25f840b16fa01a4142813883af10cc1e487ab21620e0415e8693028641f205fc551017d011621983c90732011413b90b083a7061c31640d38ada034c2b741cd88660f646f64135826a10ca0e0c4450c5d021e0d080870ffd06b62ed81ac813b16c404e41b38c221ab40f7862e835b102c125419d879e1e92078d17101e212fc61c418b829613120c1c5eb01d239e20adc31d06d104660ad84c5094e163c08c4179830a028c1a24169829a03fc2b9856d01c210120adc881094d046676f92268203060c0bc80ff0ae5035e06b856e81ff0d147b884c481af1334265856c81a7209c26640b99b6e045a05bc4050add02c62f38272815f3684167847d1c22496a053c9cf00a101962278133219d017e618807d00be30c421085cf077e00c408b841100ca10ac6db81af055a13bc7a3406580ce01948588b7d0792030a03ec3d91a01017e2e781d30dc211f46d0845901cd01161cc87ab21621b4c0a683810a42050c3e5403f8192112c1df842b1e9a33c201dd185010100be1e1811d181e050c00a8153074d0046378842104821bdc09b83d2800f00bc01f81af0062045c1fc80070822011437880110e2201f41e94011808a1bc4017803f035e00c408b80ff0866001c18783e5007607e4215800300be0f4c33487190f6625b4617892d0d1212e400887df082608143cb844f075e0402008c1c1061e1d8c5f880110fa1017e0188117008a1bc4208802f007e06bc03e83f8808b1044017803f035e00c408b83f9000e00ec0fc810901fe10cc02f842b008a0f4c004807d892638ac62f8d43016e1612022c00308960fe418783e5063219a4267875d082614b474e83e9008a0efc058819c808b0fe418c844b088e077c4548551035e104462f80ef1bb2011423580a70b0a123c31780d303d625b405a8e6d00f9029e1aa80f918ce0d0c4b983bb077a24341ad405f800e00ec07f843301ae00c4219800700a6104c208802f007e06bc225811707f20f94223803b03f2042407f8493015e19bc1df810d014e24244b0896f1ba217fc02f8c66814f317c6a181190b0900be00380ff02b6029c337802e814f00c421984110eca00fc0d7844b022e0fe400383e5088e1bc43d9896f12da317c6178ccf0b0203bc1e980f70e2210ac053861f1336027c73982aa805f001c219803b01fe42dc3ef8413061e1d747e1815b017210443b2803f035e112c018811707f20f9422386970856187c30e81df18be16040178177094e0d14162851b05f5056e003803b01fe10cc1df84810c1e115c06bc3d30183112434b40b98b5e1d942258031022e00fc1fc80ff0866001c187803b03f2042431f864102b611741038bf100d21f7c1c1841307d2006600c8996816f0d5c32b40a780a6104a01fc031086603fc0fc803b000e029c3bb83d300a6104c08b841107ca111c22580b7015e19bc1df860f07160434060811b007e39b404d802d0bfe1afc0f98d06807f00ec0ae8433000e014c20983e503f225bc4b688eb0126113c88c803f02aa02e405d80d707d2101c61b415d84b21a5a08dc3fb0e1a089c16e40c19ce6256c601904b1ce6256c6018e6d0632183c4b088a910fa37642dc83bd02ba0e2c2bb809b010a046c309833f17b603042a9411b90d219fc80080d1089e0fd41ff410da06e2dac67940af861e02bc3ae41018806192a05bc05308261bc42938715040a0704080844f02860bb40c540af80a6104c18783e51f8602bc0328541016e113c10286f11d8102de18781431d82149c3a480b6815f3f0c5f887490d2d)))) (q (q (ReplayFast.packedGroup 6 0x104c223844f0636024c1da892112da119c6b78e6b013201e404d882b10de02bc052879708ea212c4b0895b200222a44498eab02c23c3a052c3b506361afc0528e730b72256c08888f11126058414440af802e104c1f2844f076a111c05180a50f2e11d44258961017a07cc6ec825a814b1afc19340a3876a0c6c2dc80c70221025e00e807d037e0d12047c7b707de01f201fc1eb007d01f600e88df00cb130c364817880bf09243cc83af00bb00741d381950286126c029c2bd0931014624d8498808b1afc3cb82a90c5d010634c832f0eb60b6c188403f865a09544524015829e005201acb750d160a7c126402b8d4201040644025877607cc6004019800e00c400b844b07d2104420985b307ca0efc223801907a64344012857706322fbc2a6854b006a00aa00cc11707d2101c1f28777002e104c22585b307f2010c2a480188057005c209844b0b660c6408883bb076a00cc08b83bf0c1e111c87c811b007e00ac011867f03d63224112886703b621fa021c0170826112c2d981af1a460fe201fc0170826112c2d983bf000610ac240803f03ea3b542a681dc80831c4409b40358196033435f86bd005a009c417842d044a221c863835d033603ea015c54d032e00ac0118565182640ba019c3bd0b7a03340884025802e0fe42a4811707a6183c2098447195e0094479892112da13e46b7808b063211bc4a38961122617fc81d902f0045009648a8c09185e10b445285ff20760c7c01586310ac100760a68e7f0145006e1e380dc802f005c00e802507c201f41f1801b035a0ab40f78399219609641d9401b802e00740188433004a30c408b8107089e3a8c4b7888907c2006c09583f508a604cc1b68ba900a1009600b801d07c2007401880330842000c21581170dea062200ec433002e0f6401281fd0062045c2258003085600742278033084200d47b7401d804a005c00e803100ba0482012c3e90036114c21983bf00a610840188117008204cc2278043008a0f4c3bb81af0049011637b860f1a95009600b83e9004a10cc02980310082113c223801b0896108408b804302563a8c4b7897311d6317c48680450212025c2d781c50abe181c14c8167107a01463bb83f8808b114c1f1877712aa0fe2021c43300a600c408b801b0842114c3b2854907f21ddc1e986f721b23d8a020c025002e006c219839503ae077c3ce81c506ea40640ff80d518a9009601884810856000c1df83e90896006c2298447002e045c0198421004a04cc22783f512ba3dbc1e085330a7225bc4b68d0f1f3225f40f48282804b10cc1ec802503ca40641a3834d01d2311421185d503060672012cd0f0c5e24ac0f140178062005c012808f004a045c00b844b000610ac0bf84210482048a01ac9711b6a3d4c2084025802e006c012804501cd00961f2801b08a60efc08b8017089610ac0bf842104820b2420840178062005c01a801b01ce10ac0018117002e112c00e8421004a0fe49088410804b112c1f28017022e10ac00e84210632006c22980070eee0f4c83983e90a96153418c801b08a610ac00e8421043a000c1e980a50466088413e8119124224a41fe80510132317440281e7101a1ba4012401d88661f7c36b8040802f00c41df83e907ca112c00d8453088e10cc08b804300a6007421083f9035e039c2a4810b07c6051c5be811d00220f4c1108be318d2005c1fd83fd1242125c12b809a80870fa41f2801b000e00cc08b842b0902000c22983bf03e20c6422584470842090410e8cfd1b52343c44b8e6d0f6615342a5891d127a178c028888305ea3224066817c8083393421940358086006e00d803380a610ca00dc387006a00cc1fc804107d2152402f842b048201941e981350cca0f94003831907f20fa42a487af0c46111c210844b035e34244a4896f12da300c01080f901ee03d47cc88950a5609842d885b507c602ec0b6844f01e2006a032c0330866185c0d780651e3238240de405f808200d4311879100be0f4c332813908e1017e01981af00820fa41fc80b922ca1042020c03500660fe40fb842b082201041e98135000e19941208003084210cc1cc80af08960ba461c853b12de25c40b488891b6a113c06b807b0e76101410b82f106fe038413f82628083108462b8e51089500d61c3842100be0f4c020842b0de6000c1df803307f2111c11d844b035e34246dd811b26d612544b782250536350c17b836310e221d412a80351e31010601983bf00be0f4c1fc84210866104402083e9089606bc22f40b98066112c0e683f880bf00cc0d7844b077e1084208805f085600c405c405f8822112c1df803307f2111c21084330ee6045c069810903b2017c06f8c19000e0e6402287ab2162113c350819901c223a40c781a50ae625bc07c80f708ba37640e9809a83b3112c21084110a7600cc0d783bf07f2111c11d83e9080e07642a480f70272113c47488ad12de08646e988092405034e3b9811700660fe41f180f501a60766225803307f20fa42ad81cd8272317c3a9844e82ff30c421940338866014c01940dd828610ea019c033039a00c408b80dd000610ac120817f03130efc22584210822062467d82ad127a12e4496834a83130efc2108db7082105fe06e84810062045c1208003077e112c21083e921a6104206ec43303b200cc22583e90eee0efc1e9860f0842) (q (ReplayFast.packedGroup 6 0x124102844e80930f9418c810901760014210844b07a600042088095085614ec2aa823b022e1bdc3118447009a39b487891250f661ed4044808b04e222d4404893f127a25140248dd3185e243400c8250809b1084208844b0a76111c05d896f12da25c44448c2f1b6a0134739889d091a0d44127400fa1e2003a026ce6f20e1003e44e800e807f0a9c093873c801f03ac012816b001d009644e80eb207600b200cc4db0b6e45e43ca86a109ca015c30280690bb6053400c401587e201c2007c02d049e04a439e4005800e00c4002400d90fa0cf41f2400b8c2e46bc617892d0f2a0bf43444005886602ec225800d07d216cc08b83e5001e002c3988015000a113c026877700060fe40d78cf10a9239844b0895b12ca23ac62f8c03121a265c66884f905b2381c02c40158176112c1f485b307ca111c0078623004a000c678896112ca23ac486877707f20c64173400d8866003c08b800b002a001401f800d089d00560078a2507ca02ec187818d002a0e0c3bb81af06be05a422740418e220102026c7110d8a04da006c777001a1b9c1c18168807f06844b58f8a804b1c443628137010e3e2a00ac6610e220092005c00f0016016c00283e5022e10cc1f4844b017616cc22983d3002a10ac001800919e2313c4b0896312b623ac6a1893118063efc1c891251c7e0b442f280a706323e6200ac44b017616cc22784470c4600544b68973185e170c4868cf10f320ebc1dd804c802b113c362844b017616cc3118319007e0fe409d80151a0900fe00e803f078e45e406881850e2e014201fc06b007e0c1c24d405b8016045c21983e9089602ec2d983d307ca003c02d80750856000c004861719e2313c4b0896312b624c4601868b0d12449471f82d10972176c2f2809b0932129c18c88cd029a034c7cc806909b612f203ac30f089602ec2d984470cde188c362831900ea0fe40d7813b00421ecc00ac3ef0de2005203ac6c500d60ebc8bc88f102f2079427d864680d7007401f84a3051a126c11c81430e2e072a02dc44b017616cc1e983e5001e19bc227840f06360ed40498c1512c2258c088896d03ca24c40628e6b224a327c21580090c2e267c7cc83f704610136398867f052e139430285db007d005600e88b30d321a5c068815d05160af41e38014807f007400cc499057a07b2005c433001e0f940058005089e0f4c225811700320fe40d7803f085600243268617039e25ba01fc6c5007e25bc2088c5f1a863db404b86f10706034200cc44f07a6112c1f28447017601f421580030012185c026896f12da350c617892d24c6266c00c85110d15013622580bb0aee0f94223855500d500fe36287b3007e1eda005c433022e0f5c026838d07a6112c22380bb0aaa15dc00583190856000c004861700d625bc4b68889115230bc4968e73013e266c00c868b0d12016c433845103aa2134056836080d7185c18c91251cda267c03a83fb010a00644b0896310fa22a44988fcf0d1604f414e83bb06710066739809f0031013622780bb009a0024102404d8cde1b147ea8e05052a11f406b818d0bb60e0c0c5404b870601a201fc19307de1bc41f6806b041a3b1c1e383a6804b1b14487400b861e19bc3628fd50016381414a847d047245e40c6814907520e9c026842304cd00664cd802280171b14005400f8062000621980a507ca0efc00c800f0176108435983f9035e045c22584470aaa00fc4b0896312b625946ec887d1112317c0128db51806243416c838f0632057c70d800103e21244317833d077a1d940c380f3017a0542000c38f1c36026442e808b10e20c6402586b3024e0c3439f83610a7203cc07a80f70b7200040c380b50a9e3b5201fc0bb0842012c35984470aaa17fc81b8e73004600b402d8859116a00fc4b7896d12e237644448c5f1b6a0c6403c81f11ef208743178e2304561d9430a81a502ee160203cc87300f21cdc72982f680f31bfc0b5830d07fa0d7201fc0bb084217fc22390371ce600b40af400f814a0fe40d7811708960f941df80bb088e006403c80af089e0374047842b0902003c4b0895b1bb2300c87382d90f6607ac38383191c36251c04d854f017d003e1df83e5017600641fc80dd011e10ac28a8481088e005c81b8e730046003c4b7896d1bb200fc873400f81760efc81b83e500320374047842b0a2a111c739800f0045037601580ba815f045c06b83e480f30f9405d84470aaa0f4c03c838d01ba023c21580090c9a25b461780ae811f023c3ca85af012d037600180dd011f256c601808e81bb02ec35e86bf0d560e3430784471ce6008c4338319023609ec06e896f12da22a412a81eb104103768928e1b011501e61f280bb089e01e43808204814b02943bb80cc80eb084c745808a801f39b400787b30f6a178c03a40d786be02ea052c019077e02940e44017802e08fa06ac0170709034e00b847e819b005c23240c9802e1062063c017082d02ee00b84128173005c2ec40a5802e045c22583e50826111c324860f014a000c21580090a2a0814057896112c6256c6ec8d431262300c528862f178e0e446b781650f6502be28a860f206e231c73985af00de00b443780af0bb6178c2f284a7013612e41d08bc705aa439449740af9c7e36ec4b681d51c6d029608b844b0aaa19fc03c807d80fa00740a1828d00a501e600b860f07ca) (ReplayFast.packedGroup 6 0x39ac151400d8176111c099844f08960efc08b83d3047600341fc81af11d2145c097896f12da15444448c2f206e372c518802300de02cc448822500f644bc07a8088801b02ec223823b0aaa045c22783f507a60efc3078577001a10ac0018009133e313c014896c801b01d403386c90019008604880208083198406286c5018e010203fc1850d9e058c856849909820552031c099076d012e26184b5094d00be03e8075017a019c01784c3018600ec2b484b500c61402022c065003a02640ca83ab02a60a14025403588020a2c05b4029985e1e5c0b889150c5e011468b802900fe3f3c0e888a4805f02ac0604005800a00d2000c02f000100ee01d80008197049400040c599420002061c2b5000103061078000817f001406d40bd83f6000205bd075000102d68608000806f00dc00040b1833e0002057c4ab000102b620e80008107020c00040ab91b20002014c005005102a6002824c814f11b400040a5a79e0002051d1930001027e6f38000813342a400040979c120002049c825000102460728000811b038c000408b96ee0002044c00506e1021e1a4800081030014067407d8786000203cc209000101d61b9800080e70dd4000407187ae017600083c300b901ae000806709860ad2033c57d0001018e00084f709ea11b202dc0d900010166444912e80af00041168518802b005400040518002013c007858f217a47046c280ab0b5e130c41380690492149c4bb40338002244481c4011800200cc8c9805100ae0044860865d01ca0234087405780021674150804b0ae501460008641052a0d3c255820301020e0c3bb8de7016d01360008a2523261984013806901ca0e0c1a4856f06ea082a024cd010001010e00080330d32057481a92e501ca0234040403f80021c4404180c08067019c26180c2804f143c0004025829603fa008c00108fa11ec31d80108043071c000401f8002080c860841b01d2131200cd03900320fcc05c8102802b00540318de680330004033818526c6452424d801f02ea32f425340158002464c08a806880270b0c000401181024b92007c00106ea163c166400d8002130c0c284cd0851001e00080e3238a0e0c26184ae800b0cac000c433000e00c422580bb001e0fa42d980010c46001408b842107ca111c00683f9035e0c64021813b006600841fd83fd025a01cc6b283bb01e5003e00086230896001408b842107ca111c05d8555082214ec00a8453001a0fe40d7800f1a0a38e44b7896d12e225cc35c86bb10fa374c62f8c2f1b6a24340778e730e7a353403087931162056c19c824304a1003e22580150176001421080010822045c00683f9267e10ac0d780e70a7603241f284470de200640078389080a00446a68073120a06dc0d18c48802316bc00880130da208542514019878e45e45cb903908fa2772006c77700190056225800508420034208853b022e0f9422380bb0eee0fe40d78319002a34144b7896d12e6222462f8c2f121a39cc44e860b1e8a064414980f501620b8c0d3401587ca0014000800d0eee06bc05d811708960fe41af844f0cca104421086f1048202a47419179001e0f8c20280f50026353448489051112317c624881d218d004e12085af0ade3f6c00889372071003e1f280050176045c1af844f084214ec2238109001e35340398907120a30bc6018e730259003e12085af002240e40e1825e801b112c002811708420f9422380bb07a61bdc0068453001e0fe4682896f12da25c44448d43185e36d44e783631ce622741a8802300c209540ad81a91151003e002800d01ce114c08b842107a61bdc064844b07ca02ec00783e300260fa42d980cb063208841c4811119be0ebc1f78439086e25a407e4013801e001400680e708a6045c21083d30dee0324000844b07ca02ec1c483190442337c1f7841107aa0254215801302e625a445983a701223d0a009c33105160b841d689690879003e2bb8005001a039c21083d308a6045c37b80010c46112c1f284470176042418c8221043a337c1f783fd001e0fa42d9803300263cc40da85e31e160d44151401384421bdc009896f12da350c61789cf19fe22740758619004e015a009c6f7224a012404c8025117625846a18340801f001421083d3017610441ea80950856003c37586410c7e25ac23e861a801f163c7a3830b0029003611d801907d200fc1f183e50196112c05d85b3022e001421083d30dee111c18c8033001a3cc40dc804d0bca24fc4b0800e801b02ec1f2844b0b660014065831902220eec019811708420f4c37b80010c46111c02886b901d635ac62789610bca178c1fd88eb1a860034044839d1f7e004c45e900d0402195a02bc5b30dee014435c85391bc5014637b8023005a018402488b112de350c1ac8144807f112c05d801907d216cc11d8117000a10841e986f707ca111c08483190066104429d8f311bc6179435c86bb052600b43068873121624146da8c03007d012673690f1224a026a00cc3d3000a1084208844b0a7608ec08b86f707ca111c05d804907c6006422780a3012624f44b6848d054e0d447c8824e8033000402483e301760014210844b07a6104404a842b0a7608ec08b86f707ca111c18c804d1cda43c489287b30f6a022c138893f127a251443e8c2f121a39a444e80190045012608b800508420f4c37b83e50176))) (q (q (ReplayFast.packedGroup 5 0x1c1f1800b07f203d40d7844b00120e3408b83bf000a00ac047842b09020054229836d0822011c086801712c2256c4b28dd9106a317c6018245121a3a940d981130b0a34141098e0702de008a00bc0bb088e0efc3ca80170b7202a415482a503810056041802e80130024229844b089e045c00383e306da002c2c483f88013001c219800500ea015c3bb840500d5001e21980310176001c052844f022e0fd4004800b035e0d0c1d7804880171ddc0024009800a1a8423987110085001e05d8005007e000c08b8073014a113c1fa808d000e06bc1a183af010d001601883d70866002c08b83d3000a01f402e842b0006002430b844b01760fa42d98cf1189e258c1f78931234d0016002803708a6045c1e9844f002a00e421540158176111c227800b07d2001401b84530c46045c1e987310cfe04cc11083f500322dd466f896d06da30bc44a83e3142e31bc2258cf1052e136c00a4019800a1b14005803708a6045c1e986f10e161c3434c869702ba09ac0c284470176028c22783f502660fa41e9844b0b6600541f182bf110e22344448c2f112a243405f8a31073606ec2ed80850032210400f80a102810056039801480170014007844b07c602ec002803708a6045c1e9801d00e210ac00180090c2e002c627879507de258c05b89312209002e05d84470c2e0e342dc85b7001625b4617892d0f2e1a2c14f80a8801702ec71f85db0015007605d8005006e114c1b683d30442045c398844f02660fd476d8cdf110e222c444870b0e1a30bc44a886312de31bc735823703561042006c0bb088e16ec2de802c800b10cc22380bb077e045c1e9844b001a00141f485b3003a25b41088c2f00be0fe200ec07d0052007402e808b046a0fe2014c0bb07a610ac00180090492267c4b183ef12620e941358390800b0034225811707a600a4229803b0856373c6a1896f000900ee02283d6800b111c05d83bf12c240dc49783d30c1e10ac00180090492005c2dc800480530034052855500fa0f4c1df860f022e01d405e80b100ce021c0f284c300ca030c01d842b0006002402a80cb0096024c2ed83ef02861edc1d08503051a25bc1fc8dd9027e047a006c44b07a6045c2278133001a02ec22383e90b660fd41df860f0822101c868838b021a2fbc123811b0d7e15341dc802d00c2026c4158e6d12de25cc475890d0aca06ec040400d8266113c22583bf022e0f4c0068453044200a41f1804f07f206bc474812f12de22246a1912f0af631b2027c0bb011a01cc227858f00a2013c098896101da0162014c0bb088e0efc08d822107ea0db415f8cdf110e22243858915185e25bc7e690371462) (ReplayFast.packedGroup 4 0x112c243853b07d21ddc1fc8e390de2035405385af05bd002e3bb8009886600c400280bb000e111c1e98411022e1bdc00484c70856185c04a800b08a6296c6e78921176e350c6178971127e1d5c8788f0b1ef61cd46cb87d7036200340ac400b800a001c05d844707a61044004842b022e131c13e86170dee033404b844f12ba3d8c1fa853712da01b41d08c2f097a1f5c77f81568013001c1e98411022e00241fc889b08950026003800507a6002c2298221019a0f5405781170dee00241f4800f006a032424d8153062601fc05c818102f6014c00d400f800a001c05d844707a6104408b86f7089e3d8c4b6897112e630bc6da890d091a112c17985b3050e3532004c00f015a0f8c1c1836d001200d40a9400b8176111c0038005019a025c08b807900260fa41e9844f1ec625b437b896f1a8622846178077032e112c05d8c2f0b6633c4350803c8013113c09993b0800f1084002c031088e02ec00383e9089616cc00280090cc21cc408b800b07f206bc2a48265017e43bc479890711d60b6427c85571b9a02741f381e0801302ec2238031022e001c1f4844b0b66101c00583f9035e34b447580be800f00c40028007144a1984013806900420e0c2b9847b0012009408080b4801300240028041000d0026002804d000f00c421980bb088e)) (q (ReplayFast.packedGroup 2 0x2ec005800f00fa003400086a10d9e40e4368844b035e018c0a6809f07de100c0a184a3020a0af402d8c4909423c4c4ad8cf107d1003e01884330176001c2258117089e104400783e90b66002c1fc81af20a223a2007c009001a0044367903901460e0c019400d8062002400380050176104408b83bf0d66) (ReplayFast.packedGroup 1 0xc400280010012000c003811708221ddc1fc82411c72112a001c003000300c408b84330012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474030 : (runProg 6 (evenMask 217) (s2474030,get4 s2474030 0) p2474030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h100 h105 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2474030 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3335,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z878,Z3972,Z878,Z878⟩,Z1562,Z2439⟩,⟨⟨(R u71 Z308 71),Z3569,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,(R Z4040 u112 112),Z1035,Z1035⟩,(R Z1742 u100 100),Z2701⟩,⟨⟨Z507,Z3754,Z507,Z507⟩,⟨Z1193,Z4119,Z1193,Z1193⟩,Z1952,Z2817⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1419,(R (R Z2193 u44 44) u59 59),(R u123 Z3086 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3386,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z907 27),(R Z3990 u32 32),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1618,Z2511⟩,⟨⟨Z368,Z3610,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4057,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,Z2753⟩,⟨⟨Z564,Z3786,Z564,Z564⟩,⟨(R u57 (R u27 Z1229 27) 57),(R Z4135 u45 45),(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1999 71),Z2844⟩,⟨⟨(R u71 Z714 71),(R Z3921 u45 45),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2311,Z3204⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3446,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z962,Z4006,Z962,Z962⟩,Z1640,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z427,Z3653,Z427,Z427⟩,⟨(R u70 Z1103 70),(R Z4087 u60 60),(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1879,Z2776⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3829,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,⟨(R Z1295 u58 58),Z4151,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2040,Z2886⟩,⟨⟨Z771,Z3937,Z771,Z771⟩,(R Z1505 u32 32),(R Z2353 u45 45),(R u123 Z3244 123)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3509,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,(R Z4023 u45 45),Z998,Z998⟩,Z1696,Z2674⟩,⟨⟨Z460,Z3701,Z460,Z460⟩,⟨(R u71 Z1146 71),(R Z4103 u100 100),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u6 Z1918 6),Z2796⟩,⟨⟨(R u6 Z638 6),Z3876,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4167,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R (R Z2141 u44 44) u58 58),Z2910⟩,⟨⟨(R u65 Z830 65),(R Z3956 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1526,Z2389,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z886,Z3976,Z886,Z886⟩,Z1570,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z312 71),Z3575,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4044,Z1043,Z1043⟩,Z1746,(R Z2721 u61 61)⟩,⟨⟨Z527,Z3760,Z527,Z527⟩,⟨Z1200,(R Z4123 u45 45),Z1200,Z1200⟩,(R u7 Z1968 7),Z2821⟩,⟨⟨Z682,Z3907,Z682,Z682⟩,(R Z1425 u91 91),(R u123 Z2215 123),Z3096⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3412,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z921,Z3994,Z921,Z921⟩,Z1624,Z2551⟩,⟨⟨(R u1 Z377 1),Z3623,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1074 6),Z4061,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1796 u100 100),Z2757⟩,⟨⟨Z571,Z3792,Z571,Z571⟩,⟨(R u57 Z1235 57),(R Z4139 u45 45),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2004 71),Z2853⟩,⟨⟨(R u71 Z723 71),Z3925,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1478 u125 125),(R Z2326 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨⟨Z162,Z3471,Z162,Z162⟩,⟨(R Z975 u52 52),(R Z4010 u60 60),(R Z975 u52 52),(R Z975 u52 52)⟩,(R u1 Z1650 1),Z2594⟩,⟨⟨Z434,Z3660,Z434,Z434⟩,⟨(R u7 Z1116 7),(R Z4091 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1884,Z2782⟩,⟨⟨Z612,Z3835,Z612,Z612⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4155 u60 60),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2067 57),Z2893⟩,⟨⟨(R Z791 u112 112),Z3942,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1511,Z2362,(R u123 Z3255 123)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3519,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z4027,Z1003,Z1003⟩,Z1704,Z2680⟩,⟨⟨Z469,Z3708,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z4107 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1924 6),Z2802⟩,⟨⟨(R u6 Z647 6),Z3880,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1377 27),Z2158,(R u57 Z2928 57)⟩,⟨⟨Z849,Z3960,Z849,Z849⟩,Z1531,Z2401,(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z3980,Z895,Z895⟩,(R Z1582 u91 91),(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3586,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),Z4049,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1752,Z2729⟩,⟨⟨Z541,Z3767,Z541,Z541⟩,⟨Z1210,Z4127,Z1210,Z1210⟩,(R u7 Z1976 7),Z2833⟩,⟨⟨(R u7 Z694 7),(R Z3913 u32 32),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1430,Z2259,Z3158⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3425,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,(R Z3998 u45 45),Z937,Z937⟩,Z1629,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z391,Z3635,Z391,Z391⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1821 u44 44),Z2762⟩,⟨⟨Z577,Z3806,Z577,Z577⟩,⟨Z1277,(R Z4143 u112 112),Z1277,Z1277⟩,Z2017,Z2859⟩,⟨⟨(R u71 Z730 71),Z3929,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1486,Z2340,Z3231⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3483,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z984,Z4014,Z984,Z984⟩,(R u1 Z1658 1),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z443,Z3666,Z443,Z443⟩,⟨(R u7 Z1124 7),(R Z4095 u32 32),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1892,Z2786⟩,⟨⟨Z619,Z3841,Z619,Z619⟩,⟨(R u27 Z1325 27),(R Z4159 u60 60),(R u27 Z1325 27),(R u27 Z1325 27)⟩,(R u57 Z2080 57),Z2900⟩,⟨⟨(R u1 Z800 1),Z3946,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1516,Z2374,Z3291⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3545,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1017,Z4031,Z1017,Z1017⟩,Z1715,Z2688⟩,⟨⟨(R u27 Z480 27),Z3716,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨Z1163,(R Z4111 u100 100),Z1163,Z1163⟩,(R u70 Z1940 70),Z2806⟩,⟨⟨(R u6 Z653 6),Z3884,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1401 u32 32) u60 60),(R (R Z2167 u105 105) u122 122),(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z860,(R Z3964 u112 112),Z860,Z860⟩,(R u27 Z1545 27),Z2420,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z900 27),Z3984,(R u27 Z900 27),(R u27 Z900 27)⟩,(R Z1586 u91 91),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3596,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1057,Z4053,Z1057,Z1057⟩,Z1768,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z554,Z3780,Z554,Z554⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4131,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u71 Z1991 71),Z2838⟩,⟨⟨(R u7 Z701 7),Z3917,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1453 u61 61),(R (R Z2274 u100 100) u112 112),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3439,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z950 u91 91),Z4002,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1636,Z2580⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3644,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1097 70),Z4083,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1852,Z2767⟩,⟨⟨Z581,Z3824,Z581,Z581⟩,⟨(R Z1291 u58 58),Z4147,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2025,(R Z2882 u52 52)⟩,⟨⟨Z743,(R Z3933 u60 60),Z743,Z743⟩,Z1491,Z2345,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3498,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z993,(R Z4019 u32 32),Z993,Z993⟩,(R u65 Z1679 65),(R u123 Z2625 123)⟩,⟨⟨Z453,Z3690,Z453,Z453⟩,⟨(R u7 Z1130 7),(R (R Z4099 u32 32) u60 60),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1902 u69 69),Z2791⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1333 27),Z4163,(R u27 Z1333 27),(R u27 Z1333 27)⟩,Z2124,Z2906⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,(R Z2381 u112 112),Z3299⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3563,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),(R Z4036 u100 100),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,(R Z2697 u100 100)⟩,⟨⟨(R u27 Z493 27),Z3722,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R Z1187 u32 32),(R Z4115 u112 112),(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u70 Z1947 70),Z2812⟩,⟨⟨(R u70 Z667 70),Z3897,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1415,Z2181,(R u123 (R Z3050 u91 91) 123)⟩,⟨⟨Z872,Z3968,Z872,Z872⟩,Z1550,(R Z2430 u112 112),Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3337,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z880,(R Z3973 u60 60),Z880,Z880⟩,Z1563,Z2450⟩,⟨⟨(R u71 Z309 71),Z3570,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z4041,Z1037,Z1037⟩,(R Z1743 u100 100),Z2707⟩,⟨⟨(R Z521 u91 91),Z3756,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1194,(R Z4120 u60 60),Z1194,Z1194⟩,Z1958,Z2818⟩,⟨⟨(R u70 Z676 70),Z3904,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1420,(R (R Z2194 u44 44) u59 59),(R u123 Z3087 123)⟩⟩,⟨⟨⟨Z35,Z3388,Z35,Z35⟩,⟨(R u27 Z909 27),(R Z3991 u100 100),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1620,Z2541⟩,⟨⟨(R u1 Z370 1),Z3613,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4058,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1786,Z2754⟩,⟨⟨Z565,Z3787,Z565,Z565⟩,⟨(R u57 (R u27 Z1231 27) 57),(R Z4136 u45 45),(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z2000 71),Z2845⟩,⟨⟨(R u71 Z717 71),(R Z3922 u45 45),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1468,Z2317,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3456,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z963,Z4007,Z963,Z963⟩,(R u1 Z1644 1),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z428,Z3654,Z428,Z428⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,Z1880,Z2778⟩,⟨⟨Z607,Z3830,Z607,Z607⟩,⟨Z1307,Z4152,Z1307,Z1307⟩,(R (R Z2059 u100 100) u112 112),Z2887⟩,⟨⟨Z777,Z3938,Z777,Z777⟩,Z1508,(R Z2354 u45 45),Z3246⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3512,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,(R Z4024 u112 112),Z999,Z999⟩,Z1698,Z2675⟩,⟨⟨Z463,Z3703,Z463,Z463⟩,⟨(R u71 Z1148 71),(R (R Z4104 u45 45) u100 100),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u6 Z1920 6),Z2797⟩,⟨⟨(R u6 Z641 6),Z3877,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1347 27) u59 59),(R Z2142 u58 58),Z2911⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3957,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1528,Z2390,(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3352,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z889,Z3977,Z889,Z889⟩,Z1575,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z313 71),Z3577,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,(R Z4045 u60 60),Z1045,Z1045⟩,Z1748,(R Z2722 u61 61)⟩,⟨⟨Z528,Z3761,Z528,Z528⟩,⟨Z1202,(R Z4124 u112 112),Z1202,Z1202⟩,(R u7 Z1971 7),Z2823⟩,⟨⟨Z686,Z3908,Z686,Z686⟩,(R Z1426 u91 91),(R Z2218 u105 105),Z3097⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3415,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z925,Z3995,Z925,Z925⟩,Z1626,Z2560⟩,⟨⟨(R u1 Z379 1),Z3629,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1076 6),Z4062,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1797 u100 100),Z2758⟩,⟨⟨Z574,Z3801,Z574,Z574⟩,⟨Z1269,(R Z4140 u112 112),Z1269,Z1269⟩,Z2005,Z2854⟩,⟨⟨(R u71 Z726 71),Z3926,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨Z163,Z3472,Z163,Z163⟩,⟨(R Z976 u52 52),Z4011,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u1 Z1653 1),Z2606⟩,⟨⟨Z437,Z3661,Z437,Z437⟩,⟨(R u7 Z1118 7),(R Z4092 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1886,Z2783⟩,⟨⟨Z613,Z3837,Z613,Z613⟩,⟨(R (R Z1319 u89 89) u122 122),Z4156,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2896⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,Z1512,Z2363,(R u123 Z3256 123)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3521,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z4028,Z1004,Z1004⟩,Z1705,Z2682⟩,⟨⟨Z472,Z3710,Z472,Z472⟩,⟨(R u71 Z1155 71),(R Z4108 u100 100),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1925 6),Z2803⟩,⟨⟨(R u6 Z648 6),Z3881,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1378 27),Z2161,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z854,(R Z3961 u45 45),Z854,Z854⟩,Z1532,(R Z2404 u45 45),Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z3981,Z896,Z896⟩,(R Z1583 u91 91),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3589,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1054 u69 69),(R Z4050 u32 32),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1754,Z2736⟩,⟨⟨(R Z551 u44 44),Z3775,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1212,Z4128,Z1212,Z1212⟩,(R u7 Z1977 7),Z2834⟩,⟨⟨(R u7 Z695 7),(R Z3914 u32 32),(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1450 u61 61),Z2265,Z3178⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3432,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z945 u91 91),(R Z3999 u112 112),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1631,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z396 65),Z3639,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R (R Z1823 u44 44) u52 52),Z2764⟩,⟨⟨Z578,Z3816,Z578,Z578⟩,⟨Z1280,(R (R Z4144 u60 60) u112 112),Z1280,Z1280⟩,Z2019,Z2862⟩,⟨⟨(R u71 Z732 71),Z3930,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1487,Z2341,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3488,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1661,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z448,Z3668,Z448,Z448⟩,⟨(R u7 Z1126 7),(R Z4096 u32 32),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1895,Z2787⟩,⟨⟨Z622,Z3854,Z622,Z622⟩,⟨(R u27 Z1327 27),Z4160,(R u27 Z1327 27),(R u27 Z1327 27)⟩,(R Z2086 u45 45),Z2902⟩,⟨⟨(R u1 Z802 1),Z3947,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1517,(R Z2376 u112 112),Z3292⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3546,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z4032,Z1019,Z1019⟩,Z1716,Z2691⟩,⟨⟨Z481,Z3718,Z481,Z481⟩,⟨Z1170,(R Z4112 u100 100),Z1170,Z1170⟩,(R u70 Z1941 70),Z2807⟩,⟨⟨Z656,Z3885,Z656,Z656⟩,Z1412,(R (R Z2168 u105 105) u122 122),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z863,Z3965,Z863,Z863⟩,(R u27 Z1546 27),Z2421,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3382,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z902,Z3987,Z902,Z902⟩,Z1614,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3598,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1060 6),(R Z4054 u45 45),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1769,(R Z2750 u125 125)⟩,⟨⟨Z555,Z3782,Z555,Z555⟩,⟨(R u57 Z1223 57),(R (R Z4132 u45 45) u112 112),(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1993 71),Z2839⟩,⟨⟨(R u7 Z703 7),Z3918,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1454 u61 61),(R (R Z2275 u100 100) u112 112),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3441,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z4003,Z951,Z951⟩,Z1637,Z2583⟩,⟨⟨Z421,Z3645,Z421,Z421⟩,⟨(R u70 Z1099 70),Z4084,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1864,Z2768⟩,⟨⟨Z583,Z3826,Z583,Z583⟩,⟨(R Z1292 u58 58),Z4148,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2028,(R Z2883 u64 64)⟩,⟨⟨Z746,(R Z3934 u60 60),Z746,Z746⟩,Z1499,Z2346,(R (R Z3237 u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3500,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z995,(R Z4020 u100 100),Z995,Z995⟩,(R (R Z1687 u105 105) u113 113),(R u123 Z2628 123)⟩,⟨⟨Z454,Z3696,Z454,Z454⟩,⟨(R u71 Z1139 71),(R Z4100 u32 32),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1905,Z2792⟩,⟨⟨(R Z630 u69 69),Z3873,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1339 27),Z4164,(R u27 Z1339 27),(R u27 Z1339 27)⟩,Z2126,Z2907⟩,⟨⟨Z814,(R Z3953 u32 32),Z814,Z814⟩,Z1522,Z2382,Z3301⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3564,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z4037,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1727,(R Z2698 u100 100)⟩,⟨⟨Z496,Z3724,Z496,Z496⟩,⟨(R Z1189 u32 32),Z4116,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u70 Z1949 70),Z2813⟩,⟨⟨(R u70 Z668 70),Z3900,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1416,Z2185,(R u123 Z3083 123)⟩,⟨⟨Z873,Z3969,Z873,Z873⟩,(R u27 Z1552 27),(R Z2432 u112 112),Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3339,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R Z3974 u60 60),Z882,Z882⟩,Z1564,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z310 71),Z3572,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z4042,Z1039,Z1039⟩,Z1744,Z2710⟩,⟨⟨(R Z525 u91 91),Z3758,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1196,Z4121,Z1196,Z1196⟩,(R u7 Z1965 7),Z2819⟩,⟨⟨(R u70 Z677 70),Z3905,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1422 u91 91),(R (R Z2195 u44 44) u59 59),(R u123 Z3088 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3390,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u27 Z913 27),(R Z3992 u100 100),(R u27 Z913 27),(R u27 Z913 27)⟩,Z1621,Z2547⟩,⟨⟨(R u1 Z373 1),Z3620,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4059,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1794 u100 100),Z2755⟩,⟨⟨Z566,Z3789,Z566,Z566⟩,⟨(R u57 (R u27 Z1232 27) 57),(R (R Z4137 u45 45) u60 60),(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z2002 71),Z2846⟩,⟨⟨(R u71 Z720 71),(R Z3923 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1476 u89 89) u125 125),(R (R Z2323 u105 105) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨Z141,Z3469,Z141,Z141⟩,⟨(R Z973 u52 52),Z4008,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1647 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z431,Z3656,Z431,Z431⟩,⟨Z1110,Z4089,Z1110,Z1110⟩,Z1881,Z2780⟩,⟨⟨Z609,Z3831,Z609,Z609⟩,⟨Z1312,Z4153,Z1312,Z1312⟩,(R (R Z2062 u100 100) u112 112),Z2890⟩,⟨⟨(R Z787 u112 112),Z3940,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1509,Z2360,Z3247⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3515,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1001,Z4025,Z1001,Z1001⟩,Z1699,Z2677⟩,⟨⟨Z466,Z3706,Z466,Z466⟩,⟨(R u71 Z1150 71),(R (R Z4105 u100 100) u112 112),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u6 Z1921 6),Z2800⟩,⟨⟨(R u6 Z642 6),Z3878,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R u27 Z1348 27) u59 59),(R (R Z2143 u44 44) u58 58),(R u57 Z2926 57)⟩,⟨⟨Z845,Z3958,Z845,Z845⟩,Z1529,Z2392,(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3353,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z892,Z3978,Z892,Z892⟩,Z1576,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3578,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4046,Z1048,Z1048⟩,Z1749,(R Z2725 u61 61)⟩,⟨⟨Z532,Z3762,Z532,Z532⟩,⟨Z1204,Z4125,Z1204,Z1204⟩,(R u7 Z1973 7),Z2824⟩,⟨⟨(R u7 Z688 7),Z3911,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2252,Z3098⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3417,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z928,Z3996,Z928,Z928⟩,Z1627,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u1 Z383 1),Z3632,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),(R Z4077 u32 32),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1800,Z2760⟩,⟨⟨Z575,Z3803,Z575,Z575⟩,⟨Z1274,(R Z4141 u112 112),Z1274,Z1274⟩,Z2011,Z2857⟩,⟨⟨(R u71 Z727 71),Z3927,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2328 u105 105) u125 125),(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3479,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z977 u52 52),Z4012,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u1 Z1655 1),Z2610⟩,⟨⟨Z440,Z3663,Z440,Z440⟩,⟨(R u7 Z1120 7),(R (R Z4093 u32 32) u45 45),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1889,Z2784⟩,⟨⟨Z616,Z3839,Z616,Z616⟩,⟨(R (R Z1320 u89 89) u122 122),Z4157,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2898⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1513,Z2365,Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3522,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1009,(R Z4029 u60 60),Z1009,Z1009⟩,Z1707,Z2684⟩,⟨⟨Z474,Z3712,Z474,Z474⟩,⟨(R u71 Z1156 71),(R Z4109 u100 100),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1935 70),Z2804⟩,⟨⟨(R u6 Z650 6),Z3882,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1383 27),(R (R Z2164 u105 105) u122 122),(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨Z856,(R Z3962 u45 45),Z856,Z856⟩,Z1533,(R Z2406 u45 45),Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z897,Z3982,Z897,Z897⟩,Z1584,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3591,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1055 u69 69),(R Z4051 u100 100),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1760,Z2742⟩,⟨⟨(R Z552 u44 44),Z3776,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1213,(R Z4129 u60 60),Z1213,Z1213⟩,(R u7 Z1978 7),Z2835⟩,⟨⟨(R u7 Z697 7),(R Z3915 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1451 u61 61),(R (R Z2270 u100 100) u112 112),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3434,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z948 u91 91),(R Z4000 u112 112),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1634,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3641,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),(R Z4081 u45 45),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1824 u44 44) u52 52),Z2765⟩,⟨⟨Z579,Z3817,Z579,Z579⟩,⟨Z1281,(R Z4145 u112 112),Z1281,Z1281⟩,Z2022,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z735,Z3931,Z735,Z735⟩,Z1488,Z2342,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3491,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z989,Z4016,Z989,Z989⟩,(R u65 Z1670 65),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z450,Z3670,Z450,Z450⟩,⟨(R u7 Z1127 7),(R Z4097 u32 32),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1900 u69 69),Z2788⟩,⟨⟨Z625,Z3861,Z625,Z625⟩,⟨(R u27 Z1328 27),Z4161,(R u27 Z1328 27),(R u27 Z1328 27)⟩,Z2117,Z2903⟩,⟨⟨(R u1 Z804 1),Z3948,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1518,(R Z2377 u112 112),Z3294⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3547,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z4034,Z1022,Z1022⟩,Z1718,(R Z2694 u100 100)⟩,⟨⟨(R u27 Z484 27),Z3719,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1176,Z4113,Z1176,Z1176⟩,(R u70 Z1944 70),Z2808⟩,⟨⟨(R u70 Z661 70),Z3886,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1413,(R Z2169 u122 122),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z866,Z3966,Z866,Z866⟩,(R u27 Z1547 27),Z2422,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u27 Z903 27),Z3988,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1616,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3602,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),(R Z4055 u112 112),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1772,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z562,Z3783,Z562,Z562⟩,⟨(R u57 Z1225 57),(R Z4133 u45 45),(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1994 71),Z2840⟩,⟨⟨(R u7 Z704 7),Z3919,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,Z2304,Z3198⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3443,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z4004,Z952,Z952⟩,Z1638,Z2586⟩,⟨⟨Z424,Z3651,Z424,Z424⟩,⟨(R u70 Z1100 70),Z4085,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R Z1874 u5 5) u45 45),Z2770⟩,⟨⟨Z586,Z3827,Z586,Z586⟩,⟨(R Z1293 u58 58),Z4149,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2033,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z752,Z3935,Z752,Z752⟩,Z1500,Z2348,(R u123 Z3242 123)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3501,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z996,Z4021,Z996,Z996⟩,Z1693,(R u123 Z2629 123)⟩,⟨⟨Z457,Z3697,Z457,Z457⟩,⟨(R u71 Z1142 71),(R Z4101 u32 32),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1912 6),Z2793⟩,⟨⟨Z633,Z3874,Z633,Z633⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4165 u60 60),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R (R Z2138 u44 44) u58 58),Z2908⟩,⟨⟨(R u65 Z821 65),(R Z3954 u32 32),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2387,Z3303⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3566,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4038,Z1032,Z1032⟩,Z1736,(R Z2699 u100 100)⟩,⟨⟨Z501,Z3742,Z501,Z501⟩,⟨Z1190,Z4117,Z1190,Z1190⟩,(R u70 Z1950 70),Z2814⟩,⟨⟨(R u70 Z670 70),Z3901,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1417,Z2188,(R u123 Z3084 123)⟩,⟨⟨Z875,Z3970,Z875,Z875⟩,(R u27 Z1553 27),(R Z2433 u112 112),Z3331⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3341,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z3975,Z884,Z884⟩,Z1569,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z311 71),Z3574,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z4043,Z1041,Z1041⟩,(R Z1745 u100 100),Z2713⟩,⟨⟨(R Z526 u91 91),Z3759,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1198,Z4122,Z1198,Z1198⟩,(R u7 Z1967 7),Z2820⟩,⟨⟨(R u70 Z679 70),Z3906,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1423 u91 91),(R u123 Z2202 123),Z3095⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3410,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u27 Z916 27),Z3993,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1622,Z2548⟩,⟨⟨(R u1 Z376 1),Z3621,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),(R Z4060 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1795 u100 100),Z2756⟩,⟨⟨Z569,Z3791,Z569,Z569⟩,⟨(R u57 Z1234 57),(R Z4138 u45 45),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2003 71),Z2847⟩,⟨⟨(R u71 Z721 71),(R Z3924 u112 112),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨(R Z974 u52 52),(R Z4009 u60 60),(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1649 1),(R Z2593 u122 122)⟩,⟨⟨Z433,Z3658,Z433,Z433⟩,⟨(R u7 Z1113 7),(R (R Z4090 u32 32) u100 100),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1883,Z2781⟩,⟨⟨Z610,Z3833,Z610,Z610⟩,⟨(R (R Z1317 u89 89) u122 122),Z4154,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R (R Z2063 u100 100) u112 112),Z2892⟩,⟨⟨(R Z789 u112 112),Z3941,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1510,Z2361,(R u123 Z3254 123)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3517,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z4026,Z1002,Z1002⟩,Z1701,Z2678⟩,⟨⟨Z468,Z3707,Z468,Z468⟩,⟨(R u71 Z1152 71),(R Z4106 u100 100),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u6 Z1923 6),Z2801⟩,⟨⟨(R u6 Z644 6),Z3879,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1375,Z2154,(R u57 Z2927 57)⟩,⟨⟨Z847,Z3959,Z847,Z847⟩,Z1530,Z2399,(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z894,Z3979,Z894,Z894⟩,(R Z1581 u91 91),(R u57 Z2490 57)⟩,⟨⟨Z315,Z3579,Z315,Z315⟩,⟨(R Z1051 u69 69),Z4047,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1751,(R Z2726 u61 61)⟩,⟨⟨Z538,Z3763,Z538,Z538⟩,⟨Z1207,Z4126,Z1207,Z1207⟩,(R u7 Z1974 7),Z2829⟩,⟨⟨(R u7 Z691 7),Z3912,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1429,Z2253,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3424,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,(R Z3997 u45 45),Z931,Z931⟩,Z1628,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u1 Z386 1),Z3633,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),(R Z4078 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R (R Z1820 u44 44) u52 52),Z2761⟩,⟨⟨Z576,Z3805,Z576,Z576⟩,⟨Z1275,(R Z4142 u112 112),Z1275,Z1275⟩,Z2016,Z2858⟩,⟨⟨(R u71 Z729 71),Z3928,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2329,Z3211⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3481,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z981,Z4013,Z981,Z981⟩,(R u1 Z1656 1),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z442,Z3665,Z442,Z442⟩,⟨(R u7 Z1122 7),(R (R Z4094 u32 32) u112 112),(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1890,Z2785⟩,⟨⟨Z618,Z3840,Z618,Z618⟩,⟨(R Z1321 u122 122),Z4158,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2078 57),Z2899⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1514,Z2372,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3524,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1013,Z4030,Z1013,Z1013⟩,Z1710,Z2686⟩,⟨⟨(R u27 Z477 27),Z3713,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1158,(R (R Z4110 u60 60) u100 100),Z1158,Z1158⟩,(R u70 Z1938 70),Z2805⟩,⟨⟨(R u6 Z651 6),Z3883,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1389,(R (R Z2166 u105 105) u122 122),(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z858,(R Z3963 u112 112),Z858,Z858⟩,Z1534,Z2419,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z898,Z3983,Z898,Z898⟩,(R Z1585 u91 91),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3593,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1056 u69 69),Z4052,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1763,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z553 u44 44),Z3778,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1214,Z4130,Z1214,Z1214⟩,(R u71 Z1988 71),Z2836⟩,⟨⟨(R u7 Z700 7),(R Z3916 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1452 u61 61),(R (R Z2271 u100 100) u112 112),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3437,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z949 u91 91),Z4001,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1635,Z2579⟩,⟨⟨(R u65 Z405 65),Z3642,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1095 70),(R Z4082 u112 112),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R Z1825 u44 44) u52 52),Z2766⟩,⟨⟨Z580,Z3823,Z580,Z580⟩,⟨Z1283,(R Z4146 u112 112),Z1283,Z1283⟩,Z2023,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z739,Z3932,Z739,Z739⟩,Z1490,Z2343,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3495,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z992,Z4018,Z992,Z992⟩,(R u65 Z1673 65),(R Z2620 u59 59)⟩,⟨⟨Z451,Z3689,Z451,Z451⟩,⟨(R u7 Z1129 7),(R Z4098 u32 32),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1901 u69 69),Z2790⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1330 27),(R Z4162 u60 60),(R u27 Z1330 27),(R u27 Z1330 27)⟩,Z2122,Z2904⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1519,(R Z2378 u112 112),Z3297⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3550,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),(R Z4035 u32 32),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,(R Z2696 u100 100)⟩,⟨⟨(R u27 Z490 27),Z3721,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1184 u32 32),(R Z4114 u45 45),(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u70 Z1946 70),Z2811⟩,⟨⟨(R u70 Z664 70),Z3896,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1414,Z2170,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z868,Z3967,Z868,Z868⟩,Z1549,Z2424,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3385,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,(R Z3989 u32 32),Z905,Z905⟩,Z1617,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3603,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4056,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z563,Z3784,Z563,Z563⟩,⟨(R u57 Z1226 57),(R Z4134 u45 45),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1997 71),Z2841⟩,⟨⟨(R u7 Z706 7),Z3920,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2306,Z3200⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3445,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z957,Z4005,Z957,Z957⟩,Z1639,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z425,Z3652,Z425,Z425⟩,⟨(R u70 Z1102 70),Z4086,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R Z1876 u5 5) u45 45),Z2771⟩,⟨⟨Z592,Z3828,Z592,Z592⟩,⟨(R Z1294 u58 58),(R Z4150 u60 60),(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2034,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R Z760 u32 32),Z3936,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1502 u32 32),(R Z2351 u45 45),(R u123 Z3243 123)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3508,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z997,Z4022,Z997,Z997⟩,Z1695,(R Z2643 u113 113)⟩,⟨⟨Z459,Z3699,Z459,Z459⟩,⟨(R u71 Z1144 71),(R Z4102 u100 100),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1915 6),Z2794⟩,⟨⟨(R u6 Z635 6),Z3875,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4166 u60 60),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R (R Z2140 u44 44) u58 58),Z2909⟩,⟨⟨(R u65 Z824 65),(R Z3955 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2388,Z3305⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3568,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,(R Z4039 u45 45),Z1034,Z1034⟩,(R Z1741 u100 100),Z2700⟩,⟨⟨Z504,Z3746,Z504,Z504⟩,⟨Z1191,Z4118,Z1191,Z1191⟩,(R u70 Z1951 70),Z2815⟩,⟨⟨(R u70 Z673 70),Z3902,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1418,(R (R Z2191 u44 44) u59 59),(R u123 Z3085 123)⟩,⟨⟨Z876,Z3971,Z876,Z876⟩,(R Z1558 u32 32),Z2437,Z3333⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474030 ok2474030)
