import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2445588 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3219847) (lf 155653) (lf 155653)) (lf 1351717) (lf 1564735) (lf 69825498701903)) (node (node (lf 647185) (lf 1106040) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 125907840344261) (lf 15638012073)) (node (node (lf 6641530511650192507012) (lf 125356405981236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 7315497029) (lf 1908913)) (node (lf 4093878293) (lf 31339772813353) (lf 120960574849172) (lf 3309861))) (node (node (node (lf 1597603) (lf 12214902838) (lf 1597603) (lf 1597603)) (lf 125905692565667) (lf 105015911309471) (lf 1859683)) (node (node (lf 927837191354318982) (lf 13422960712) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 13893165251) (lf 131407411962027)) (node (node (lf 12282224791) (lf 116560715481146) (lf 12282224791) (lf 12282224791)) (lf 1482805) (lf 5302214727) (lf 69826438225983)) (node (lf 2214846491) (lf 12416639129) (lf 14564368537) (lf 3227961))) (node (node (node (lf 1122439) (lf 1089656) (lf 1122439) (lf 1122439)) (lf 3691372583) (lf 5033730115) (lf 59930162520133)) (node (node (lf 5570224147) (lf 1187966) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 128107668971721) (lf 13429720636300764741676)) (node (node (lf 119307280507029) (lf 119860995244116) (lf 119307280507029) (lf 119307280507029)) (lf 6936804533563976614036) (lf 1712209) (lf 3227913)) (node (lf 14966579355) (lf 105016045559987) (lf 122060556427466) (lf 3211591))) (node (node (node (lf 237573) (lf 12214919222) (lf 237573) (lf 237573)) (lf 128104447402149) (lf 46734412128323) (lf 1062977070778040516)) (node (node (lf 46731190542357) (lf 102265856147496) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 129206375243971) (lf 8523735119)) (node (node (lf 102815008792731) (lf 1015904) (lf 102815008792731) (lf 102815008792731)) (lf 279253416822489110) (lf 51132995625029) (lf 3277077)) (node (lf 3422855203) (lf 33539064504349) (lf 53332555767837) (lf 3342685)))) (node (node (node (node (lf 286739) (lf 1106053) (lf 286739) (lf 286739)) (lf 55528894275619) (lf 69823216705583) (lf 12913153249393756454942)) (node (node (lf 647199) (lf 1106046) (lf 647199) (lf 647199)) (lf 129204361715875) (lf 8412634141899923931268) (lf 59930565173323)) (node (node (lf 30238247673875) (lf 12080627764) (lf 30238247673875) (lf 30238247673875)) (lf 3959840787) (lf 14832738507) (lf 679987)) (node (lf 10805813403) (lf 66524279136297) (lf 16577667271) (lf 3309863))) (node (node (node (lf 172037) (lf 13422862408) (lf 172037) (lf 172037)) (lf 125906229469349) (lf 1564857) (lf 6778806307)) (node (node (lf 401425) (lf 14630920282) (lf 401425) (lf 401425)) (lf 11611234469) (lf 40136939708425) (lf 1071986469458690218)) (node (node (lf 13745439023113) (lf 128655343566906) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834773) (lf 7449731143) (lf 3162371)) (node (lf 2080595991) (lf 101716973658265) (lf 1794139) (lf 3277117))) (node (node (node (lf 1122313) (lf 1089662) (lf 1122313) (lf 1122313)) (lf 100617059377319) (lf 5570617411) (lf 59380406698052)) (node (node (lf 10403094675) (lf 102264782405656) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 8560262138234951729288) (lf 15906726061)) (node (node (lf 88520954912905) (lf 14228062292) (lf 88520954912905) (lf 88520954912905)) (lf 846776247694688404) (lf 12396644407632502292496) (lf 3260685)) (node (lf 8191210140627843104918) (lf 103916399583387) (lf 120960977551514) (lf 3162443))) (node (node (node (lf 630829) (lf 13422878792) (lf 630829) (lf 630829)) (lf 8560081976655523119240) (lf 55531042054213) (lf 1062975421309026468)) (node (node (lf 83418980732527781374738436) (lf 11275075624) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11879702697) (lf 129207314800843) (lf 16040943791)) (node (node (lf 120409073885339) (lf 15301836900) (lf 120409073885339) (lf 120409073885339)) (lf 135802102669479) (lf 50583239802948) (lf 3277079)) (node (lf 6644129827) (lf 68723570810925) (lf 68725718556701) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 1187973) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 11732412989545260630046) (lf 53332690051153)) (node (node (lf 1433745) (lf 11275477032) (lf 1433745) (lf 1433745)) (lf 1053937981860438178) (lf 1630279) (lf 495455339820105770)) (node (node (lf 100615582834835) (lf 119858981978166) (lf 100615582834835) (lf 100615582834835)) (lf 12148170915) (lf 14832738501) (lf 1859763)) (node (lf 10805813397) (lf 66524279119897) (lf 16577716375) (lf 3309867))) (node (node (node (lf 1220741) (lf 14630821978) (lf 1220741) (lf 1220741)) (lf 8412526037914533249156) (lf 1548465) (lf 7181459523)) (node (node (lf 1450129) (lf 15302008932) (lf 1450129) (lf 1450129)) (lf 12684992677) (lf 360328107062231048) (lf 1941613)) (node (node (lf 2066179465188917542920) (lf 116561655005256) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 270246767524986916) (lf 14966989007) (lf 3227907)) (node (lf 6375596055) (lf 34638710399027) (lf 423388948615282714) (lf 3277119))) (node (node (node (lf 79791760605864921497911300) (lf 1187975) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 819750800968704134) (lf 15235326147) (lf 128108474425541)) (node (node (lf 12013756563) (lf 10201333784) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 58829979623499) (lf 15906676909)) (node (node (lf 7969822190145161576596) (lf 125358956118106) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 941365585509941392) (lf 3211535)) (node (lf 10625473221738958618640) (lf 102816351084699) (lf 53332555817037) (lf 3211601))) (node (node (node (lf 1679505) (lf 14630838362) (lf 1679505) (lf 1679505)) (lf 1400875) (lf 97926681115943859833552900) (lf 7382777926)) (node (node (lf 117108257235091) (lf 11275305000) (lf 117108257235091) (lf 117108257235091)) (lf 11879686313) (lf 1679437) (lf 16040927441)) (node (node (lf 120409073868947) (lf 15704506474) (lf 120409073868947) (lf 120409073868947)) (lf 135802505322663) (lf 121510599237829) (lf 3277083)) (node (lf 12013838499) (lf 12685107381) (lf 121510733455517) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 11275378728) (lf 1335431) (lf 1335431)) (lf 95119098552483) (lf 12819325087) (lf 53332622934096)) (node (node (lf 1695879) (lf 12215001142) (lf 1695879) (lf 1695879)) (lf 4094009387) (lf 12027628456416746422278) (lf 130307900334283)) (node (node (lf 12282175639) (lf 12214796342) (lf 12282175639) (lf 12282175639)) (lf 12282388627) (lf 1695823) (lf 8389492828)) (node (lf 14832345237) (lf 12416639157) (lf 135254830153878) (lf 3309873))) (node (node (node (lf 73735) (lf 15301910628) (lf 73735) (lf 73735)) (lf 2751782947) (lf 1450145) (lf 15369789603)) (node (node (lf 1812111379) (lf 1187960) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 128106595147973) (lf 68726792478797)) (node (node (lf 252219172996677640) (lf 128656283091016) (lf 252219172996677640) (lf 252219172996677640)) (lf 270246767524872212) (lf 14966972615) (lf 3326211)) (node (lf 12819112095) (lf 279256166205636650) (lf 122610379350219) (lf 3195205))) (node (node (node (lf 7379454313395251101828) (lf 11275395112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 252227970163589156) (lf 1017924579749298371) (lf 125909316706469)) (node (node (lf 46730922074131) (lf 10201563160) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 113813212455107) (lf 7449960527)) (node (node (lf 1269787) (lf 14630764634) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 6107586627) (lf 3326223)) (node (lf 725166411895472272) (lf 846779546229620890) (lf 68725718605901) (lf 3227987))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 10994736874783114616866) (lf 117111747289283) (lf 60479716769830)) (node (node (lf 99516339658901) (lf 109963242962996) (lf 99516339658901) (lf 99516339658901)) (lf 3691421747) (lf 5436448837) (lf 1941713)) (node (lf 2214830107) (lf 9076626847213796245654) (lf 120960776315076) (lf 3293473)) (node (lf 15235080355) (lf 103916399665309) (lf 121510263619740) (lf 3309935))))) (node (node (node (node (node (lf 286725) (lf 57349) (lf 286725) (lf 286725)) (lf 24741763391523) (lf 34638576148527) (lf 69825498701855)) (node (node (lf 253959) (lf 1015815) (lf 253959) (lf 253959)) (lf 129204227498147) (lf 125908377215173) (lf 128108407095464)) (node (node (lf 7822122132367603810436) (lf 128654940913716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 7315628109) (lf 1071986469257216176)) (node (lf 6241361941) (lf 31339772813337) (lf 14967054535) (lf 3162407))) (node (node (node (lf 873787397950718084) (lf 12482723845) (lf 873787397950718084) (lf 873787397950718084)) (lf 125906229436579) (lf 860289795624386718) (lf 827491)) (node (node (lf 1187857) (lf 14227767313) (lf 1187857) (lf 1187857)) (lf 4094009381) (lf 927851487757353094) (lf 131407411765419)) (node (node (lf 6715326495144419672198) (lf 119859250413626) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638579237) (lf 6375989323) (lf 8523726942)) (node (lf 2214846487) (lf 101717107875993) (lf 14564270233) (lf 3277113))) (node (node (node (lf 1237127) (lf 1015813) (lf 1237127) (lf 1237127)) (lf 88858040197222780681601030) (lf 5570601027) (lf 59930162520101)) (node (node (lf 5570256915) (lf 92369177608216) (lf 5570256915) (lf 5570256915)) (lf 4228243499) (lf 8560262142083443769540) (lf 13429788191944845393964)) (node (node (lf 88520954929289) (lf 14227865684) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571364) (lf 53331750412361) (lf 3178765)) (node (lf 12819095703) (lf 105016045559963) (lf 999920078253801626) (lf 3227975))) (node (node (node (lf 368645) (lf 12482723847) (lf 368645) (lf 368645)) (lf 128105521160357) (lf 55531042021443) (lf 1062977070778040484)) (node (node (lf 46732801155093) (lf 109962437656616) (lf 46732801155093) (lf 46732801155093)) (lf 1369121227842879504) (lf 129207314784459) (lf 8523735087)) (node (node (lf 120407194837147) (lf 1032288) (lf 120407194837147) (lf 120407194837147)) (lf 101717107957927) (lf 51132995624981) (lf 3162391)) (node (lf 6644080675) (lf 68723570860085) (lf 68725987057741) (lf 3277151)))) (node (node (node (node (lf 548883) (lf 139269) (lf 548883) (lf 548883)) (lf 29140078370853) (lf 69823216705567) (lf 14967070927)) (node (node (lf 647215) (lf 10200743953) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 8412670170696942895236) (lf 59930565173291)) (node (node (lf 30238650343447) (lf 102266795671606) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 15906480331) (lf 6577340466)) (node (lf 10537361557) (lf 66524279136281) (lf 16577667223) (lf 3162411))) (node (node (node (lf 303109) (lf 14227767301) (lf 303109) (lf 303109)) (lf 125906229502117) (lf 1564833) (lf 876643)) (node (node (lf 663569) (lf 786449) (lf 663569) (lf 663569)) (lf 12684992683) (lf 44535120453641) (lf 1071986469458493610)) (node (node (lf 18143619768329) (lf 12483231802) (lf 18143619768329) (lf 18143619768329)) (lf 29140480991253) (lf 7449862223) (lf 3187075)) (node (lf 4228112411) (lf 12416524441) (lf 52233044189211) (lf 3162431))) (node (node (node (lf 40134926082057) (lf 139271) (lf 40134926082057) (lf 40134926082057)) (lf 100617059360931) (lf 6644359235) (lf 59380406698020)) (node (node (lf 12013707411) (lf 109961363914776) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 8560262142083443769480) (lf 130307900350669)) (node (node (lf 119307817394325) (lf 14228095060) (lf 119307817394325) (lf 119307817394325)) (lf 846777897163456660) (lf 114912858317001) (lf 3293453)) (node (lf 1318945) (lf 105015911276715) (lf 122060489179290) (lf 3195211))) (node (node (node (lf 9887797121271134814212) (lf 14227767303) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118005452542083208) (lf 55531042086981) (lf 1062977070777794724)) (node (node (lf 83418980840616371454885892) (lf 125355600674856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11879702697) (lf 129207314768067) (lf 131407344681134)) (node (node (lf 102815008776339) (lf 15301853284) (lf 102815008776339) (lf 102815008776339)) (lf 135802102669463) (lf 50583239802900) (lf 3162395)) (node (lf 3615787041520735256611) (lf 68723570810909) (lf 105180088500219139439820828) (lf 3178861)))) (node (node (node (node (lf 1335429) (lf 10200743941) (lf 1335429) (lf 1335429)) (lf 88253503491431971867082756) (lf 11732696719070832476190) (lf 53332690051105)) (node (node (lf 1695889) (lf 12080021521) (lf 1695889) (lf 1695889)) (lf 1053944578930204834) (lf 4899528771) (lf 495455339819909162)) (node (node (lf 10268893331) (lf 12214599734) (lf 10268893331) (lf 10268893331)) (lf 12148170899) (lf 15906480325) (lf 16510632114)) (node (lf 12684894365) (lf 66524279021593) (lf 16577519767) (lf 3178801))) (node (node (node (lf 1351813) (lf 786437) (lf 1351813) (lf 1351813)) (lf 8412526040113556504708) (lf 1548449) (lf 7181459491)) (node (node (lf 1712273) (lf 15704342545) (lf 1712273) (lf 1712273)) (lf 15906218149) (lf 40136872591368) (lf 68726792478821)) (node (node (lf 252219172996694036) (lf 119860189937736) (lf 252219172996694036) (lf 252219172996694036)) (lf 270246767524986900) (lf 13893198023) (lf 3252619)) (node (lf 6375858207) (lf 34638710399019) (lf 423388948615217178) (lf 3309887))) (node (node (node (lf 110512261243017) (lf 10200743943) (lf 110512261243017) (lf 110512261243017)) (lf 819750800901554310) (lf 13624729795) (lf 128108474425509)) (node (node (lf 801725406134829203) (lf 125354526933016) (lf 801725406134829203) (lf 801725406134829203)) (lf 11745452199) (lf 58829979607107) (lf 1067481769849749676)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 6107603027) (lf 3244303)) (node (lf 10625756950164884652048) (lf 855787295844221098) (lf 68725987057755) (lf 3342673))) (node (node (node (lf 1286277) (lf 786439) (lf 1286277) (lf 1286277)) (lf 58827026554915) (lf 112713432342723) (lf 7382777894)) (node (node (lf 99516339626131) (lf 11275321384) (lf 99516339626131) (lf 99516339626131)) (lf 1450157) (lf 5167996997) (lf 16040927409)) (node (node (lf 837756402579759250) (lf 1015928) (lf 837756402579759250) (lf 837756402579759250)) (lf 7010591510958326464662) (lf 121510599237781) (lf 3178785)) (node (lf 15235063971) (lf 12685107373) (lf 121510666338508) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 12080021509) (lf 1597575) (lf 1597575)) (lf 99517145063587) (lf 12819292335) (lf 53332622934048)) (node (node (lf 1433759) (lf 12482723857) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 113812943986883) (lf 130307900334251)) (node (node (lf 100615985488019) (lf 12214829110) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 5436465223) (lf 8389492796)) (node (lf 14832607389) (lf 101717107974313) (lf 135254427353238) (lf 3195187))) (node (node (node (lf 188423) (lf 15704342533) (lf 188423) (lf 188423)) (lf 3154452519) (lf 855787295642878112) (lf 15772442819)) (node (node (lf 3422724115) (lf 1015825) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 119311039013063) (lf 68726792478765)) (node (node (lf 88520954929301) (lf 13422755912) (lf 88520954929301) (lf 88520954929301)) (lf 99517816152213) (lf 16040714439) (lf 3350935)) (node (lf 14966595743) (lf 279256166205636634) (lf 122610379350171) (lf 3227973))) (node (node (node (lf 237585) (lf 12080021511) (lf 237585) (lf 237585)) (lf 252224121671548936) (lf 1613893) (lf 130307766132933)) (node (node (lf 46731190509587) (lf 10201579544) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 120410416455883) (lf 7449960495)) (node (node (lf 10404224882845128286226) (lf 15301640288) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 279253966913945622) (lf 6107586579) (lf 3178773)) (node (lf 1335331) (lf 855786745484361882) (lf 68725718605853) (lf 3277139))) (node (node (node (lf 918828892453732484) (lf 15704342535) (lf 918828892453732484) (lf 918828892453732484)) (lf 10994736881380318609451) (lf 125907840311491) (lf 15638241481)) (node (node (lf 117108525703317) (lf 116560312827956) (lf 117108525703317) (lf 117108525703317)) (lf 3959857203) (lf 6241787981) (lf 1941681)) (node (lf 4093878299) (lf 9076653869361651826838) (lf 990910679573102740) (lf 3178789)) (node (lf 12013887651) (lf 12685058221) (lf 1826911) (lf 3342703))))) (node (node (node (node (node (lf 155655) (lf 1105925) (lf 155655) (lf 155655)) (lf 29139809902627) (lf 34638576148511) (lf 69825364451407)) (node (node (lf 385031) (lf 1106044) (lf 385031) (lf 385031)) (lf 129205167038635) (lf 125908377247941) (lf 1925227)) (node (node (lf 7822230220957683957892) (lf 12080578612) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405331) (lf 14027432139) (lf 811091)) (node (lf 6241624093) (lf 66524279136309) (lf 16577716441) (lf 3211559))) (node (node (node (lf 1089541) (lf 12483338298) (lf 1089541) (lf 1089541)) (lf 99517413531813) (lf 12819341497) (lf 7181475939)) (node (node (lf 139273) (lf 14228267092) (lf 139273) (lf 139273)) (lf 7315234853) (lf 1646665) (lf 129207851638955)) (node (node (lf 1253401) (lf 12483035194) (lf 1253401) (lf 1253401)) (lf 31339638579221) (lf 7449731147) (lf 8523726910)) (node (lf 4228128799) (lf 12416622761) (lf 119311307448473) (lf 3178813))) (node (node (node (lf 1368199) (lf 1089660) (lf 1368199) (lf 1368199)) (lf 96218610196643) (lf 6644342851) (lf 55531981545509)) (node (node (lf 3025491222364862709779) (lf 98966247473176) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449468971) (lf 7969930299079227113608) (lf 15906726117)) (node (node (lf 119307817394327) (lf 125358553464916) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 53331750395977) (lf 3195149)) (node (lf 14966579351) (lf 103916399648939) (lf 122060556427418) (lf 3260743))) (node (node (node (lf 368669) (lf 12483354682) (lf 368669) (lf 368669)) (lf 6789194545579406164104) (lf 46734412161093) (lf 8707908163813707907236)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (lf 11879702701) (lf 120410416439491) (lf 13503584176538449985582)) (node (node (lf 102814874558611) (lf 128658162139236) (lf 102814874558611) (lf 102814874558611)) (lf 101717107957911) (lf 46734814781461) (lf 3211543)) (node (lf 2886000675) (lf 68723570860077) (lf 68725987057693) (lf 3293535)))) (node (node (node (node (lf 548899) (lf 1187845) (lf 548899) (lf 548899)) (lf 55528357437477) (lf 69823216672815) (lf 14967070879)) (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 8412670172895966150788) (lf 61030076801067)) (node (node (lf 10256524826167014998022) (lf 109963377180726) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12282405043) (lf 14027432133) (lf 2023651)) (node (lf 12684861595) (lf 31339638497305) (lf 16577716423) (lf 3195179))) (node (node (node (lf 565253) (lf 14228168788) (lf 565253) (lf 565253)) (lf 6641602578041397330052) (lf 1548473) (lf 811075)) (node (node (lf 1187977) (lf 1187936) (lf 1187977) (lf 1187977)) (lf 15906218155) (lf 44535120437257) (lf 1062978719843958954)) (node (node (lf 31338296188951) (lf 12483264570) (lf 31338296188951) (lf 31338296188951)) (lf 33538930286629) (lf 14027448523) (lf 3195139)) (node (lf 6375596059) (lf 833265998702641304) (lf 51133398278171) (lf 3211583))) (node (node (node (lf 79790579942186610048679940) (lf 1187847) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 783718705347707014) (lf 13356277955) (lf 55531914428452)) (node (node (lf 10403111059) (lf 116558433779736) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 8560262142083443753096) (lf 130307900350637)) (node (node (lf 6789122479188201341064) (lf 14228111444) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1499191) (lf 14027448521) (lf 3326221)) (node (lf 53328528793625) (lf 105015911276699) (lf 1810525) (lf 3342667))) (node (node (node (lf 1286289) (lf 14228185172) (lf 1286289) (lf 1286289)) (lf 8560118009301034123400) (lf 97926090784102505085681668) (lf 7449894951)) (node (node (lf 86321931657363) (lf 128654135607336) (lf 86321931657363) (lf 86321931657363)) (lf 1450159) (lf 981897982156300482) (lf 1958125)) (node (node (lf 120407194820755) (lf 15704457322) (lf 120407194820755) (lf 120407194820755)) (lf 100617327796375) (lf 46734747664404) (lf 3195163)) (node (lf 11208532131) (lf 11658617006051033448476) (lf 105181121517887267174711324) (lf 3195245)))) (node (node (node (node (lf 1597573) (lf 10201636888) (lf 1597573) (lf 1597573)) (lf 88255274378863047984037892) (lf 12819325111) (lf 53332689952801)) (node (node (lf 1302663) (lf 12080783412) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 5302198343) (lf 486447590205374506)) (node (node (lf 100615985504407) (lf 125356540198966) (lf 100615985504407) (lf 100615985504407)) (lf 12550856883) (lf 15906611405) (lf 2023607)) (node (lf 14832378013) (lf 11511025036863824265240) (lf 135254830153926) (lf 3211569))) (node (node (node (lf 1613957) (lf 1089632) (lf 1613957) (lf 1613957)) (lf 8412526040113757855876) (lf 1515697) (lf 15772459235)) (node (node (lf 1204243) (lf 15704662122) (lf 1204243) (lf 1204243)) (lf 15906349229) (lf 43985364631560) (lf 59930565189709)) (node (node (lf 252215324504653832) (lf 13422559304) (lf 252215324504653832) (lf 252215324504653832)) (lf 252230719546621972) (lf 14966972619) (lf 3260675)) (node (lf 10805829787) (lf 33539064487979) (lf 414381199000682522) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 10201653272) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1384489) (lf 15235342531) (lf 130307497681093)) (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 12175256455500821782594) (lf 1957999)) (node (node (lf 7969822190145161576584) (lf 14630715482) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 5704933443) (lf 3260687)) (node (lf 10805829785) (lf 855787295844221082) (lf 53332555816989) (lf 3162451))) (node (node (node (lf 1417373) (lf 1106016) (lf 1417373) (lf 1417373)) (lf 58827831861283) (lf 117111478853827) (lf 6577242150)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 1450153) (lf 6241755211) (lf 1958097)) (node (node (lf 981871590655615122) (lf 1032312) (lf 981871590655615122) (lf 981871590655615122)) (lf 9076653869361651925158) (lf 119311307415701) (lf 3211553)) (node (lf 11476983971) (lf 12685107357) (lf 121510666338460) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 12080685108) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 12819292319) (lf 53332622835744)) (node (node (lf 1695903) (lf 12483436602) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 13490512067) (lf 130307900137643)) (node (node (lf 10671546515) (lf 12214845494) (lf 10671546515) (lf 10671546515)) (lf 12550824083) (lf 6376005711) (lf 8389361724)) (node (lf 8117414157133615939732) (lf 101717107974297) (lf 135254830006422) (lf 3178809))) (node (node (node (lf 319495) (lf 15704563818) (lf 319495) (lf 319495)) (lf 3691323431) (lf 1597507) (lf 15772442787)) (node (node (lf 5570207763) (lf 1187964) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 128106595147913) (lf 68726792429645)) (node (node (lf 84122774184073) (lf 13422788680) (lf 84122774184073) (lf 84122774184073)) (lf 101716973625493) (lf 16040845519) (lf 3178761)) (node (lf 10671579287) (lf 270248416591036442) (lf 121510733373595) (lf 3342661))) (node (node (node (lf 368657) (lf 12080701492) (lf 368657) (lf 368657)) (lf 252227970163589128) (lf 46734143692867) (lf 128108474179749)) (node (node (lf 46732801122323) (lf 98967321215016) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 10404368998033204142098) (lf 15704342624) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 252231819058266134) (lf 12470404363979179180050) (lf 3195157)) (node (lf 2617548835) (lf 1548349) (lf 53332555767885) (lf 3342675))) (node (node (node (lf 253969) (lf 15704580202) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 125908377182403) (lf 15638241449)) (node (node (lf 117110136316053) (lf 119858847760436) (lf 117110136316053) (lf 117110136316053)) (lf 3557187619) (lf 7315529805) (lf 15906513073)) (node (lf 6241361947) (lf 9076653868811560468630) (lf 120960776315028) (lf 3195173)) (node (lf 15235113123) (lf 12685058205) (lf 69825498701915) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 1089543) (lf 286727) (lf 286727)) (lf 55528088969251) (lf 69823216705591) (lf 69825364451359)) (node (node (lf 385055) (lf 1032199) (lf 385055) (lf 385055)) (lf 102816082649251) (lf 7822338331541218279556) (lf 61030211084331)) (node (node (lf 1237015) (lf 12080611380) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 13758980293) (lf 811059)) (node (lf 3394471143134332141588) (lf 31339772715033) (lf 14967054487) (lf 3227943))) (node (node (node (lf 73733) (lf 13422362629) (lf 73733) (lf 73733)) (lf 125905692598437) (lf 1564861) (lf 6778806339)) (node (node (lf 270353) (lf 14630469649) (lf 270353) (lf 270353)) (lf 7315365933) (lf 44535120453701) (lf 1071986469458690250)) (node (node (lf 18143619768341) (lf 125356808634426) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 6375989319) (lf 8523595838)) (node (lf 6375612447) (lf 12416622745) (lf 119311240331416) (lf 3195197))) (node (node (node (lf 1630343) (lf 1032197) (lf 1630343) (lf 1630343)) (lf 100616656707747) (lf 5033746499) (lf 59930162274341)) (node (node (lf 10134659219) (lf 100065759117336) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 8560226109437932765320) (lf 15906726093)) (node (node (lf 119309428007063) (lf 128657088397396) (lf 119309428007063) (lf 119309428007063)) (lf 828761849185206420) (lf 12396576851988690042896) (lf 3244301)) (node (lf 14966841503) (lf 103916399648923) (lf 999920078253801626) (lf 3342663))) (node (node (node (lf 630813) (lf 13422362631) (lf 630813) (lf 630813)) (lf 8560118009301034123428) (lf 55530505183301) (lf 1044961022799544484)) (node (node (lf 83417800140907063963435012) (lf 119858042454056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11879702701) (lf 129206509461699) (lf 16040943823)) (node (node (lf 120407060603027) (lf 15301804132) (lf 120407060603027) (lf 120407060603027)) (lf 135802505339063) (lf 51132995510293) (lf 3227927)) (node (lf 3422871587) (lf 68723570860061) (lf 68725718556749) (lf 3318163)))) (node (node (node (node (lf 9518817198302440767492) (lf 1089553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894308389) (lf 69823216672799) (lf 122610177917086)) (node (node (lf 1302673) (lf 11274616849) (lf 1302673) (lf 1302673)) (lf 837765199746654370) (lf 8412670172896167501956) (lf 495455339820105802)) (node (node (lf 10256632915856606773254) (lf 116560447045686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550840499) (lf 14832771277) (lf 2023603)) (node (lf 14832345243) (lf 66524279119913) (lf 14966907031) (lf 3244331))) (node (node (node (lf 1122437) (lf 14630469637) (lf 1122437) (lf 1122437)) (lf 8412490009117514285188) (lf 12685025441) (lf 811043)) (node (node (lf 1319057) (lf 15301640209) (lf 1319057) (lf 1319057)) (lf 11879686309) (lf 43985364631620) (lf 1071985919098699946)) (node (node (lf 18143619751945) (lf 12483280954) (lf 18143619751945) (lf 18143619751945)) (lf 33538661720085) (lf 14027448519) (lf 3219847)) (node (lf 4228112407) (lf 1531963) (lf 423388948615282762) (lf 3244351))) (node (node (node (lf 79791760533807327459983364) (lf 1105937) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 819747502366670982) (lf 13624713411) (lf 59380406452260)) (node (node (lf 12013723795) (lf 119856968712216) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 1663051) (lf 15906676941)) (node (node (lf 7969714099905612644488) (lf 14630518874) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638441930791) (lf 14027432137) (lf 3162383)) (node (lf 53328528777241) (lf 105015911211163) (lf 53332555817045) (lf 3178833))) (node (node (node (lf 1417361) (lf 14630469639) (lf 1417361) (lf 1417361)) (lf 8560118009301034107016) (lf 97926681079912863791333380) (lf 7449665575)) (node (node (lf 99516071190675) (lf 11275272232) (lf 99516071190675) (lf 99516071190675)) (lf 11879686313) (lf 1053955576194228418) (lf 1958121)) (node (node (lf 120409073901723) (lf 15704490090) (lf 120409073901723) (lf 120409073901723)) (lf 105015642742935) (lf 50583239688212) (lf 3244315)) (node (lf 11476967587) (lf 11658900734477227884572) (lf 121510733455565) (lf 3244397)))) (node (node (node (node (lf 1204359) (lf 11274616837) (lf 1204359) (lf 1204359)) (lf 88255274414894044026257412) (lf 12819325103) (lf 53332555735073)) (node (node (lf 1433735) (lf 12214255633) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 5302181955) (lf 495454789460115498)) (node (node (lf 10671562903) (lf 128655075131446) (lf 10671562903) (lf 10671562903)) (lf 12282388643) (lf 8707854109071898132676) (lf 68726792364093)) (node (lf 12684861589) (lf 11511308765289750265880) (lf 122060287819926) (lf 3244337))) (node (node (node (lf 1105927) (lf 15301640197) (lf 1105927) (lf 1105927)) (lf 1368103) (lf 1515681) (lf 15369789635)) (node (node (lf 1543675923) (lf 983057) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486564) (lf 43985364615176) (lf 59930565189677)) (node (node (lf 252219172996694024) (lf 125357748158536) (lf 252219172996694024) (lf 252219172996694024)) (lf 270245118056103956) (lf 16040714443) (lf 3293443)) (node (lf 10805829783) (lf 34638576115755) (lf 423388398255423514) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 11274616839) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 2066251531580122365960) (lf 15235375299) (lf 130307497681061)) (node (node (lf 29138736029715) (lf 10201530392) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 12175328513094859710530) (lf 8523735147)) (node (node (lf 7969822190145161560200) (lf 14630748250) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 5704933395) (lf 3293455)) (node (lf 10805813401) (lf 855787295844155546) (lf 68725718605909) (lf 3195219))) (node (node (node (lf 1679517) (lf 15301640199) (lf 1679517) (lf 1679517)) (lf 10994520702001000833058) (lf 125907571876035) (lf 7382548518)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 1466419) (lf 7315497035) (lf 1941737)) (node (node (lf 1286173) (lf 1032316) (lf 1286173) (lf 1286173)) (lf 9076653869361651925142) (lf 121510330671253) (lf 3277089)) (node (lf 12013854883) (lf 103916399665325) (lf 121510666272924) (lf 3285391)))) (node (node (node (node (lf 1597587) (lf 12214255621) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 105015911309487) (lf 53332488618016)) (node (node (lf 1695919) (lf 13422362641) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 13893181639) (lf 131407411962059)) (node (node (lf 12282159251) (lf 109963645616186) (lf 12282159251) (lf 12282159251)) (lf 6863008549520194945170) (lf 7449747535) (lf 68726725247036)) (node (lf 1302559) (lf 12416639145) (lf 14564368585) (lf 3211577))) (node (node (node (lf 581639) (lf 983045) (lf 581639) (lf 581639)) (lf 3691307043) (lf 4765294659) (lf 1876069)) (node (node (lf 1812127763) (lf 1032209) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 128107668906181) (lf 68726792429613)) (node (node (lf 101715094462613) (lf 13422805064) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 8781650092566125297862) (lf 3211529)) (node (lf 12819095707) (lf 279255615845777434) (lf 122610245001371) (lf 3162439))) (node (node (node (lf 630801) (lf 12214255623) (lf 630801) (lf 630801)) (lf 252227970163572744) (lf 55530236715075) (lf 130307497435301)) (node (node (lf 29139004497941) (lf 100066832859176) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 120410282221763) (lf 69826438324271)) (node (node (lf 87421711769747) (lf 983136) (lf 87421711769747) (lf 87421711769747)) (lf 279253966913847318) (lf 1744981) (lf 3227925)) (node (lf 2885984291) (lf 33539064504365) (lf 68725987057749) (lf 3277149))) (node (node (node (lf 385041) (lf 983047) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 117111747322053) (lf 128108474212521)) (node (node (lf 117110136348821) (lf 12080382004) (lf 117110136348821) (lf 117110136348821)) (lf 3557187603) (lf 6241755205) (lf 1908945)) (node (lf 4093911069) (lf 1515577) (lf 118761551593620) (lf 3227941)) (node (lf 8338730055520019054755) (lf 851282596235411612) (lf 53332690034719) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2445588 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc38c86490b9a116c2c0472b847a19d2394c37f109a203405187190b9a17942c0806b01aa1d0c09a872b0e52003c1cc810911311c7e39788911172083c44a8207041a080445a8625109a203405188bd0d66192422d8a71111a0e4c38f859f114222b4025846708be268438c871b00d617341ee87430b020d0c39580d5061a1ca409a88990212003a38fca71114a29a41ee871f0bbe22b2538c5a30b42228452688a494df15542ab899094db0c44189802294d7189435a846b0c9129a6036881106860d2c189810294cf1acc38d4a65909a203405180d901c22642530c23d06b926862f287188e5b2004396478793420232399c2f906b51cbe10088b50c4a298444a82090422230436b8255109a203405880ad014619cc338823704d21a044508493092a1c8c39282c7036602343a887530e5e1ccc396878d0f961e1c007824305fe101c38582770ab6298e34b869109ee1352530c8b5074a189405880ad04ca08dc33986d71181297e06f833294bb09a436a82370ce5296e1e9889c94b31d0c0354a57816202bc1bf83850876105444c4a5587ba1c724cdc72b1335294e359871894a3038c2b54a4f81c60cca526c4690c911f263ff87c89497113c283848c819f033c0914a49873e0dd2523c511090d2916288848c94870e34520c04b027112ee2cc84bb0b3928fe2d0859a947b11f40114a3b88ee199a001c385000528e6122826a9433091c1bc49ff90761acc41b49fd846e0de24fcc12d10551ec604684110eaa1fdc3d847a7846e19da3b1c2290cfa198a258c8010f4d018631a87128003041c41f800100c2207c1c88715005600a44ef833510460bdc5058415073e0df440b823713f9018641f8391000700ac0148a2e800320fc001881f020e206c38a8a05108e10040008393102e1c944f786d7106e20ec114867d0c6a1b1433140018006207c083881b0e2a2814423840100c2202c01480270002200c3938139036212c408781d30ec61ffc3b947598a3a2862001c8430006211a096c02d00520d4a031c30f07e20d0a001c027005220fc1c581390216206c09687590e1e000c1ab840713fa208c40b83f1074a0d0c11489f48007018c03080030e4a1c9c4fc86e30dae1d3c3a8872b0e5e1e943c6883304f2184c38e83ed06020efa3acc833004e00a441f838b0272072c08384b10e4e10041ab840710460fc44ff8615874a0bd421d44b1805a00a401385fb0c2a184c2b7882b0b3216742cf849109611cee046873b0eb128de1f183ba946b1c443544a3382e2172a518c7090ad928be17c8334945b11342514a2b8d9e01ea514c6e10e45289e2418660944b0c541ea4a218c4619c2509c6230ce9282e20a8a0a825b04b40d481070002200c509834d0e2a043c3b387330ea620fc5108715101a2014405880314220e4c1c88817103627dc1248a05083a211c0508519011a288e3718724896312c44134a21880228841bf839106ee0c3440d4a21825a284250fc9d31055287616c80a09427284c40f4a1b8c02187450cc51f0e45285e2fd8722942704b45094a15871604e2509ca11071620fa508c029004e04e233cc6d70cf11dae3ff876a941f17ec3934a0d861e0f523b6c8010ed9282e18a8376940718ac33949ed890a01ea4f0c60b09d2172a4edc4790af10d4e2ef856e825b27b420089db025a041c015802913fa205c1a9881f0e2a0e7c502837710360bdc19a4353825a0d4c015802913c210040ac8847080e262c41149d3805a00a44e949ed93b604b40d48001100627b408787670e661d4c5014a098bfa1c9a503c5fb0b312816186839906ed280e4fc88469403277440d49ed93da27fe40b89fd8056009c12d49f99016200c39387250a5627e24f6c35905ee1c1c17c83011036208c1d283f113da20dc114834293f71d444fcc6e3011927c617a826c93c30cd440d49db93b6205c11b812d0352041c0308001100627c440f810f0e2a1d94397876d02b627844fbc30d07360de24f8c9db025a0d544f849f593de20da4f9c6e10e4927c640b8237005600a44f7883705ea19f419a881b074a08a413349ef8c4627b6016802b0c9927ae2e9871c93d3125433849e78c4619324f2c805004a0c6418b802293c71ff43c349db825a06a40008803047a043c3b1872b13b5278640d89df85f6277601580290669276e01580270476097c3c9806310160b8a4ecc7fd0f85275e315870a93ab124433849d38aa615b24e8c59f0b35273e17d83e306612736234864c9397188c32549c9890a15d41a483fd138f0fec03d49c58aa61c2a4e1c6670cc6144c368807a93831894359868e937f05a40b8816f137e008c140828700f6136c05049bf82d205bc26f84e500f609f405049bd89d60a3401149bb8c4a1a5a1e3c3c70b8926e631c8712936f234407188fe936b03542b549b3866226c61008668935f035419a49ad82e217124d5c41907a926a6248853e934f08f41ac498f801e08444c749a586360c7401149a38d521abc15a850b00f526863a8899f80d62676397874493371ca400749998c7613ac35649978d5e265631d863d0045264e0728991801e263e03587290ffe1d0a4c6c74f0ffe1f3a4c5c30f07e20f524c4c4070e49261e2348934930b08fc1208983801e023439688010ea126063a8808c92ff114422786a692fb0e8c0aa497b892219d24bcc0fd0afd) (ReplayFast.packedGroup 6 0x151c4c6808c965f0a341e94b2d87aa2c7421d4b21928a01242d1805302aa10e4340826d04de08dc1008b2096470c3c1e94b218c4619d42488b20809301245914b2b84020cc2024c67f15ca243c59388fb05f2041c59588cd07060d7411b8b2505ea09b421d8049039604da595cb2711f619fc2d1805312920e1417c835d046e09b41358439040226bc0ab4b29934a11dc3304b2587ba10c45924b278452018a591cae5121e25144a4894d0c46041c43688a5105a2c8c466838b05ea1a0459381cb036e10cc0ec81370246033c03a8191009200741a2823304dd2c9e34082f515ca243c58b843b0daa0f741f886730e4a23ec11b8351164b0cc4100826695cf0c745734b23928a188c436882d0b46014c08982f50d0209bc136820103da008c24e8b218992116c3264b1f893a165258ec1b503120762572c71515c92c6e250859495cb0e7c18a8375046e253457286730c4618ac4a28061128d2c66273845895cb21b41cf83151416047c41686d715c92c5e452882d08760f741fa83f312961c6c03d86b1162b153c3814b1389ba139c03d802307ea05941ea4b11890219824d1c3db07a606344d14b0f87e210ea515c6d114551efe3ff87be95cb2b944a3437b8602101c1dd437386f61c3c1b94ab18bca2ac438e4b0d8a761c0a585c3470686065c0814b09883a04541bb4b078c462932582c21d0cc52c0e2a98a50943b011450e4aff8aa62a024e2c62b13892b5617d82f912152b3644080a095871ffc3a74ac1889e13ba55cc031006a1602555c2fb066129b652988b4947b08dc33a4a259022214453646eb8dae2aaa0fdc8b9117a1734460871d07ba1c6435886eb0e2a2b3403680710bf207ec44a8abd113a0c5420a83d507a605c4389809100de20444288afe83f702c4057809100de2044428830d073210ec1a2840101ee1c9436a86d7116a26540fd49bd88022b02375c899118222f45668a2500da204442880710b9a26f42008407113a22b42fc87190e3a1ac41ee86eb157222c456a8a3d0c4218ac3898ac311692b56048806f1022214436a86d7116a18d40fd4ab9854e0f7444c8407113a10342078401109a028c40686230d7a28f43708721011a1d44400874500d62ac60bf861a947b02c4057843b113219cc338823d092222442ce83ab15d11bae3588acd113202c405780ad012201bc40888510e1a1c3c1ea83d30b7a05c437588b10c461acc45a86a7051a1b5437782530ce608f44488615046609a2375c8c101222044428809315621bac377828d147a1982558c0b301621c0c353867d116a2244545c62b0dae2a4a4decab1020e226445e806d00e22b542fc870d11822b3451280b30162214404985cd0e321c7439286b107ba1b5436b8703116a1a9c35485bd09d626f42b985970922128c3408ab9151526f6275870f1022214406989bd004622740f78abd0692225256ac8c1117a2b34512809100de01b44088851012601c42e6859d0b3217e42cf84a308aa1c6439286b10daa1b5c0fd88b49563226456a88c1117a2b34048806f00da204442880710b9a17e455887190e3a1c941af835b0d620f7436a86d7047a0bdc17c88b5112222541d281fb068a03dc4ca4ad591321c3c38688c1117a2b34036881110a201c42e685f915621c6438e872506be0d6c35883dd0daa1b5c11e82f9060222d44488895113a1a9c35483a5137a03dc1a241fb8e261a9c35484eb03f62b52580c6a507b52bfe0fe899505212bf6114826495f7023c0368af981a205ca57bc0e30add2bd618a871295e708dc5244af18daa1aa2577c81110a229b43894aed875610ea575c4010e492ba604788510246033c573c0cd07a92b964ca871295c71c5444c4ae18dae22d256fc6230e152b76025825a95b729541a14a8d95622a3444c4ad9884e0d0a56bc6d50e492b564d2828e95a719ec5134ad18bfa1c8a567c75301192b3603680710bed2b2e04687550fee1ddc0e84ac9861a1c4a563c4070e4d2b16200835a95870f444d24ac1820e0d6a1e8c4eb13320f442e54abf8b9a1c7255ec3e30e392aee3588718957319ec31188b0956f188c3954a258126023c30785bb0b72289444c88bd118217ec2e68ab7085210b4048806f0e461c9c38c86d5080e1ac444e83d507ae1c4418d86a705212ade45e88c10bf6173405880af0e4e2ad638e8ab388020f7421d4ab1815e02b41bf8385071622544468aaf8b4203f40ab4a25917a23042fd85cd016202bc049808f0e4e1c7420083dd0c1e10ec2dd8399112a0f8c512889c955b105444e4aab8c5619c2554c2f906612a9e18a83d2954b124453e4aa381ee0d22550c119147d2a7e10789ca953b1bac3814a9b8daa1c8a54cc6b10c912a5e0718334952b188c549c23d0ce52a4605780ad151f04641d08154951b02bc056837f0722223408c815483e301bc40881f104592a2e33a823d11212a2622a8451098d2a1e2008726950b083c19c4a83841e279a540c4690ad129fe36a870294fb1b543384a7b839a187253cc6d70e4529de312864a94eb0c044d34a738dae19ca538c5cd0b011cbe23386488e5317ec2e0471f8e5e224410788950e3e0e9c38f872f1122081c106820f116a1ca445288bd0d6629a645689a18bbe1c62394c88d11222254456859f1142012c45a89a10aea22f431286b30e32192427f845f0e51268645a8625117a)) (q (ReplayFast.packedGroup 6 0x1d1c03547398e9201aa007c739001d1cde39b800e8e6b1cd400747318e62003a4e4c0351391261601e898496b718d45ad46798c5619e2584c3a11611043601d810c85c702a417141d1814e07420e9c0a703a503a601480e881d700a407542178056085a109c02b042508560158214821f00ec0874243807a090a24cc03f093111be016846e88db00b4236404f804e013a026c0270099152605585488a8f02ac2a34051804e0142073c02901cd2cd61548b34964f0e945934a2d808e28b2523c035148d291601a8a44819f010c06744a3808e128a245c0350915016602080588aa302cc2a8410180620402081c03102050416018810480ab010402a40578082015a0ecc0af03b1048e021812284a301141284487806a121a11ac0330469093e022824e84a70114129424d808a0932246c0350919122601a8488891f00d42474233806608ca117c033045d08c60198230845b00cc1164b1d815e2c7259bc031166d2b062838ac0949700d45254b6980a605525b3c4e90b81265e27486ac809301244a6886d114a105c20c80a1080220b44a187250e4e1b5436b85fd128e250427489e1079e05c44cb4b6589d214fa5b1c05302ad2d4e113826e8ea31a742e4474596ae1b74046875110021d145a986bb0d7201aa5b0c47708b12d7e240866a96b71b2c35385070cc12d660e083d495cb035c0994ac38d8e1b2403d47b9850a0f4a3a7c1830e391d0e561808c82530ab4148404995ca243c4a4804912620bd44a6894b12861ee41bf83ab074a233447d874316ae0be45968255114620ac43581290e4a1c8c2068601011a1d4440087450efa2d645ad871d07d201ac27e85010c3e12dc095812f06ba0cd40ee821482530be459681290e9e180428f85290c3212d438b812f06651d3e17c8b510daa1ac45ab88a3105621ac046875110021d145ac8b5b128a1c7433e83e90e0601ac2a085010c3212bc390866f06b11d0e59688a3105621ac5a987430ffe1d3c5af87250e461034300808c96bf20ac4518b530e861ffc3a782f9165a21ac5a886e10119265615189ca8f732b944878949129a250c4a58b2d05ea228c415886b0f721c94391840d0c0202343a888010e8a265447d82f9070a2d5c5a98b5b0e3a0fa403583dd09fa10ec5aec1cb0c3d2d6e2f1871700d626fe1528330932b0bd4572890f10da22941f8830f0c2a2c9c4ca898b07a6251416b81b5137e1acc05086e7128d1ee6572890f129225344a1894b009224c459682f5114620ac43586d5132a23ec17c838516a22d5c09481cb08760f7438d871d06660cc42f18617054a01ac3a187490ffe1fdc3a78777011a0744294812f096904a65ab82f9070a2d4436a8b2d04aa228c415886b143602343a8874f10021ffc3a287b90e7a2d4c3588b59128a19f438185410c3a187c39085e30e2e11c41ad833302520132238c4b5096e10fc2384b598d7a1afc0354b578bca2d561f5871c96a71c6c38c83eb07d2178c0354b5185960b241ac4b2d881e2c4e3018726932b250c17a8ae5121e21b4452882d07e20c3c30a8b270396251450d89bf0d621acc4a38a35165a262c142828d051607540508b130d4e26540648344937f0c3c1f8894310da228c43588a5105a1c642e685e30ba62504596898b07a607544df817104e217042fd860b0e4e0284206840f05160a1c046894700461d44312843d10021a543e584d4969f037c1f58332969b0fac38e8b4b83060cca3a5c06b0fce1d2a5a4c7050c912ca62e98940933b041c1ae4753889219c2396c62312890d5e396800e80931d4c4a2867f009210b421a886d114a20b44ce83570e1a1c3c1ea83d3129a1c8c2fd894315a225040b489bf1456170433084810bf10d5e02483ab119a2b9448783a511f610d4216837f0ea6251433f899d05f2129412a88a3105621ac4a689430e461c943018601081a0234594874f06ae1ffc39e8051026a035c4c2862d168f19c45a1c4490e152ca61ae8677020e124439185fb0b3926764a686d510da229441686d7128e18d436286a9050a1c0c145854f0a9a01ec050816116520f523e1c06b133a1e523a9c68100922b9448783a511f610b421a82f9094a228c435894d1296250c5a187250e4610342078601011a1d4c3fe87c3168b188c338870b089212625a1c6d5094a21b4451882b10d6229441686230dc21b8c36b870b128e2d0c35886bd0d7e1c0c2a7854d146a0a2c14280a100f6067c0bb8786946b28d41e94b438e361c6432483eb07d2178c221806b08da1d1c3ddc7fd0f752d0615e82bb06b12cfe1ee8b3d81aa0cca59dc7d1167320043dc4b378192062c0824b3583de08ca598c053029907de0fb81f507a52c9638886350c720a441e94b218ba61c6258bc5cd0c35269615483d288730b4c1ed4049809210e45904665847e18bc339443985ea19fc59388fb15ca243c17c8949070a10e443688a310d62294416894d128626941ee83f508660fcc592833114562c5c03d823704021b5424086730c42199221cc5a300a6054c0aa80d508720cd4100826e96432c844a2804915ca243c340894d05ea2cc2599c5fd14f12cc64a1894b10da228c43588a5105a26941ee83f508660fcc38e8a6700f62c5c2e685d3128e1b544a08a1709c617024d2c4a5165a10ec38789a50396127450d859d0bf61c8c393861d0c361b8c20784fb131b) (q (ReplayFast.packedGroup 6 0x15a25e4c35b16a22f240864bf38e2a2fca620c545095d30fe3b987750e86306461ec7590c3130ee253861c987311a42b74c378c7a0a0c3544c2f85f60f840728332968b006c00b80448f37252c5a286010c0617ec17d879b0e4223c44b9838f185e1b5438a86d712de18d438983170632213c2758c338d8a1a9a617c9a712352d1e025825c8f3723c44b9894b071e305c2d488431176220c17d87251312102448d89810e2a2fd446c879b06620ccc10280d701be30bc1ab8631168d306e097825c8f37262448d871512962fd446c88bb11061c94204898111e225cc60b838f10860bec2d483e10766267c619833501ae306c4b786350e260c5c18c884f087a0d5c3cd862f0e15306e6188631183530ce4c4891b0e2a0804619896f0c6a1c4c18b8319109e30d623e8c28986718ac618c69109ee1a5a5a2c6010c0617ec4788973071e305c42188bb11060bec4b4820f184a0f845fe88bb11061c944c4840912361d0c39d87150f261f1c5fa82e311b22e845a24c2f8eda1e3413c83bd01720572616c6d5117a2114100833501aa1b5c4b7863510ba1abc35484e30d9a197c03d85f10b0130ae11b825898531b1433445ed9296116c24185ed127a07442a28c27809612da5fec20f0c462a7c3718bfc984b083c5554c23841e193a2f6c8431176186c30e84fb00d61f842f64c218a6a2b0260fc6d5142d3076316862f1305306e31983571302102436f8724983317842ee899e982f0e3c5efc2fb17bd305619a85658e0a15943264c13840a082c5374c11820e04ca607c20f066905e65818178981b166c2cc84a10c1e026c1264b038b9e2c0a605c5550aae266a604c5dd17c5301e2a985cf1501301636b872498072fbc385855b8ab61cc2600c40714e92ffe1078623153e28a45fec64d130214044cf4bfb8d8601ac3f94bf984ea07aa5fbc75714b12fd62d08bf3823216625f8c7150b292fbe31885590e152fb60e8861e97d708ec11c898297d307343a187b697cf16842bc4be594f225722e8c5d117c7151430c4be182320dda5efc3df04160cc25eec5cf0ad52f6e20389a697b3101c1ad4bd78c5625925eac6d712c92f4e20584090f0d2f4638883768f871f0c1714bcf8156029c30e48a99152006c00b80190fb92f36237800f0f792f2e17d870a977f2efc0ad4bc98ece2b3a5e3c31704992f160e887390eed2f0e2ee8bc188d615a20bcc5530b9e186430d87590e921ddc0e881790b612efe3b68980977b186c50d85dd0f0d2eee5dd8389071e23d25ddc8dd070a237a5dcc30106b12ede13f86aa976b15fc226859a9767257c2e98954976314c429c84ca975f2e4422a859a975b0a344d14bab81fe2ea61fe8344974f2e9c46f8393118d2e9e1c5838911852e9622785c89747245c359891497430e4c025825e973f024c047860e837706ec0ec4b9d945601ec2428668973724644958ac712e92e661468ac30d512e5e56186a6972b027c29a8b938d5e21841474b91808e010c2cd4a738c5629ca5c7c95d0ba6254a5c4cb89171b25c4359896a971707040b94b8992e22e0c4b54b878c461acc3244b8590021fb45c1c6250c912e064b588f3156e24725bfc03300620d1a5bec63d06221c4a5bdc6ef0dee1a9a5bcc63b0e252dde1a2834b062208ba02cc0ad00b12db60b985c890b321645b6871896eb2dc42fb857896e700d423e8b3496e315fc0cc857896df047c1bb4b6d8e360f8c47f85d311f92dae3ee85d3106121c600e831310e12cd618f8043008a0dca444c07702e522160198031069522060fa837481971c4c2be857905ee032c06a847d06661ff418b88f490fb1aa443cc66910bb07bc42e4875841e273a438c0f710db0d1c1a282b1045d21a60d1874290b3216438c486589d61162430c6a7055a1aba42ec2a90459216649285d31245215610689ca804720b4011485190422162427c84510a920c641a885090232104427480590922012400c83d10011ffe41487fe8ffb20743fe47f7902a1fda3f6c8390fd91f9e40c87e68fcb20943f247dd90621f72050c81101411f6e40887da8fb3203c3ec4041805e010201bc807006d1ed601287b4901300cc59a4059805e016202ac02f00a9015e0178056809f0294027404d814a0132028c0a500a1013e01c804e809b00e4026405180720142050c8090141006e00d80a0803300640504017802e0282011c86d00452166430802290ab2214011485190ea008a427c881004520164448022900321f401147ff90d2008a3fec85d00451fde42a80228fdb21e401147e790b2008a3f2c86500451f7643880228fb7214401147d9909e008a04bc0970045025604a8022808f011c0114045808a008a020c041004500de01b80228f6b201401140998132008a021c043004501ae3da806a801f1ed4007408d8fce023239bc7e70e6d1de63f387788faf1f9c3f247498fee1d2239cc7f70e711cd63fb87348f8b1fdc3e2474d8ffa1d32398c7fd0e611e863fe87a08eff1ff43bf47678ffa1d9a3afc7fd0ebd1d063fe87408f3720043cd430b90020c2a3eac8010fd91f2e40087ca8f1b20043c6477d90021df23aec8010eb91d5e3ff87568f571ffc3d5478b8ffe1e2a3c1c7ff0f0515763ed855c8f371f5c2ae47578faa15723aac7dd0ab91d363ec855c86171e6c185408d8eae02323a4c755011901ae3a6806a8e8f) (ReplayFast.packedGroup 6 0x61c47847a78bf61c5408c859d0922100439083a10f4e0dca0c3c187195b252c5e78ca512e5329e13886a8994b1c9c204840b071e305c65389df177b220c5de41879296061c6558ca4830f061c655c0ab014e187a654c5990b3a114c29985a3094532962d48973188f0e3c4ef888304af0e3c6238256830f3294653818711ad329e1c78c2e830f1c5407283e1080217ec08c85990b4601641d08715023216740bb8377062e0c64082814d0396061c0ac85cb08a6213a652cca517be0e3c4b94ca5994a00b4014856e994b1c84652803f007a19da652c4090c02180c2fd8ca10e86267c3b981d10c3e151446c8715023216642d1893c99470f9438d829b0771328620584091301327e3ac852909692f661808bd8993b1c9c204840b0e3a1c6430c8c3d07ca13f43c340cb8726224c42d881b080e102447a89810e2a267c1f2871b0d7e1aec15082a51202240c5d0863511f2167c0654c9b874231e264cc3e50e391546282855098d71c7438c83e507ce2fb2612c895002e006c00c87fc9837267c5118980981b083435f89ca97df177c4c0874318be267c3c98009001a13f428082e30c3e15bc5f58c1a97db30f43a18bc50ee613f45f64b358e2a04641b98377062e0c646068b349653177c594485997662af23efcc7111cd16ae3ef894f07c60bec55e83bb0b561c9a3efc3e31556081417d833317be30944a788ab106621cc1d78859157a140c2ed874b0f221fc43ef8c6b17de1b02641c82f114e320a64bcc71167932561d08c9382321c541bb4b3d914e21bc4178b3c992331944a08c718ba62af20d4c1a9017e05720d0cabd07c60bec19980d517be2534612896b16ae22fc42385cd0bc616043a384830ebe0eec49f8c71017206a40d080e9009604da647c2c7057a09725a1c1af034a04da225c3e3157a2d5c38d85cd0bc60f8c4a68c2512d60bec45f8887108e2aac5ef8333040a1d1c3a580d50ebe1e442c0845b090624fc3ef80e918d6012c259844b16851f7e05c80bd077a1c2c161868a8bd717ac39c87de8fc30f8c455883305f62af438d8b4b0a0617ac3f08c1700d5323600c87e699172eec1c88c531185312e1f18abd0e36178c17d8aab07721c941528c4a959b22e44208bf518f21834305841b1599322600c8810990f222c508c107026d279650885a9157a17344f28c83000720fc001881e942316a455e85cd13ca1c9c55e85fb0c26320c5088bf510253216451882b0b5225241c78c8385f60f8c55e8b5707761c9c2f1860318e12f8e2f18be29903237c4618819157a173463cc5a118f12b9642b8817111e102420582fb07c6320455e8b570e362aac19985e3054a035c572873914b21d2c39187710f161fc43a2815d0d820ef410482789903215c40b888f07c62af45ab871b1556178c1528bc5933e2f144c04c7f81aa15f263ec6d712d931ee2a1861c98f31c5408c8377147e0dcc18b83190af211340224c538bf62fd25e2c601187a1d642f18bc50c391a2e3458278800300a4013800102692b96204840708160bec30086130e92260450887710ed2267c14d83bd02ba314c5724c77890619aa5fac71517e931d608c81528d0f2af42e6868713cb0bec1f188a3184a22bc05280ab066603542c0845b0906277625b889e8d0f0bec4ee89e5157a178c1f1871b16ae102420585a905f631d401d800700722f7c63881370e960ef430987910e461a1c13c4c758b522cf655e85e316ae102420582fb07c62aac5ef8c71040a267c3a583bd13021e4430082790e8a1c8a4f2cabd0bc62d5c4f28853102610242058b3c98e7120c2bc4c6b95562f7c5b9c20513212cf65ef899f1302180463549e5957a1734203840107c60ebc4f28b3d10d6217c61283a10b421c5408c887706ee0c5c18c8b730af12796415881f184a16841d08715023220dc1bb89e508fa15e2638c2fb17be0ccc39c80b918db1dc40ae4b3d957a173420382fb07c62cf4205840916ae2af42f18c6d18d62f7c4cf4b3d921e168459e857c98df0024006855c98d71dd4635898098db1c54204840b0bf618045fa89811292305c4cf4c6b8eb2074430e4c5991d20bec1f1895f071e30944ad871b07721c94358868704e21b5462c86a912b91a36346827898d30e3c17d83e3157a1c6c60b8aab185e0ccc281820501ba158c52c87470e621c2c3b5878b0c62057413c83bc98cf1c5408c83730b3a08dc248867698cb177c55e4c6398ba30f63008c3c98bb1d0c62e898081b71d0c4c08c1918aa15ac2b4846b08c6296406d835698c331542b44c5f8e86260460c8c5f18aa15aa62fc0e101b2317652c846106ad316e314862706ad316631a8c578dae257262ac5550aae0d5a629c0bf021d31460fa828e940f041c5034c4797be30bc10289fb188e102c2048721177930fe31189cc977b30fc0e88bbc84af0bec19a80e301ba2f7c61789dd0e4a1c9c3018601189a31143a189810e7a1dcc3c98a590eda30640e8815d0c3e0efc2a281e5009e0b8c12b4c4f814a02a412f4c4d857e0b2412c4c4b858a1e1a4fdc7270c02180c3928c2f040a00ac17d8c4b041600ac60c89fa9897310c62585550ad21116222870a98971cd43988771159e057416283be98931d0c4c08a59183211ac2b74c47985e1c8c39286030c021024622c743159e260452c8c1908c21cc4621c55701ba15aa230c55508c2)))) (q (q (ReplayFast.packedGroup 6 0x2e4e3888b92996311fc59e4caf8032006c02146058c0a28a2656c45b0af1277605580a513b932a62a985b0994b031c0804c7f841e31fa64fc2e304b131fe63f83349937077c14b82789933078c10a4c9781c604d2648c4b9089a1222645cac712292b7e2a98ade990b313c10788ae9907068c0e94c8184be096c15d82e298d701ac3e94c6981c615b2625c5e5185f0f9c38e479b862e1e6a42ccab117c62962065cc2f0342242447f88dd120a032c42c85fb0c06180462588f90e4a320430086030bf6224c42d881b0dae1b8c4c087430faa1e4c6348c83118a2fd447d85df18d5320e1c9804b1742097433784b3096a13e4308871d0e320f9432386c09897241447f88dd0e4a312c640c8f5177629d2625c6d51126216c40d88dd0dae1b8c4818c4b11f6177c38e871907ca0f9c5f6839317dd312e38a859f0b2a166424e849f023e04843fe8c2504960bb420d828905bd216639380cb920a224c42d8895103623fc46e840b080e102447a80cb0bf618043908ca10e861df43c987151896231402a839310b223e40258c69174209746168c810c46085c1f282a50e35320602586710922124c2ce8beb020e0c2409a80bd0e1531a617182a118c70f9438d485991ba1c54449885b103630b442c88fb0bbe326462f48598b3e165424886710c4618ac48089030cf61b1442c40cb880e23d420089051126216c40d881d11fe23746318ab1193a17342ef88fb0196326c46240cb9036224c42d8ab1193a177c47d85cd17c61c8c20587e30195318e39188f918c623fa633c25d04b60a741714c639126216c40d8ab1193a178c2ef88fb0dae1b844818bd307ca1c6c35886bf120219ec31a8a2698b31aec38d4c4b8bf61004203872111ea0e846334c478b462fca617c1a1120d30b631782390ce5305e227844b8a0e12220d0c08511e6305c4ba8abd12c60e3c63285d30896068260cc7410e8d18ce319870a982f02144bb4bff934e24725dec333173703542c04b758b9a2cf62cf857895cb02dc0864acd840226ba550c5a10af927ee2ac862d0e151a2e2cf8c7283d307a434549e5890615fa4eac3e3157a2d5c38d85e30d7e296242cc4830cc2132431089d48fc32e2c2e4468793ce25a22d5c9fb0b81021604285ab0d0e2524632895e8d0f16ac042868710b11f7e36286608d0f021455e85ab010a23bc343838112320e3446b837f0b9a2b32343c95f0d0e31944a4468792be23bc4f28c7112a916ae042868710e620cc45588e9071e16ac2d487df12863164205840918d11f7e2af838f0b521f82343c0850d0e0e3c3ef8c6511c91f7e3438085071e322c1c8838506fe1c9c2008c808d0f021434387df10ae205c44785a915ca1c9c4f9860316ae312a343c08518ca2a843438c71190a2502343cc9118ca1a1a550c085154217f44f28b3d190527962af868713c92a862af87270d0e325a4efc715154121164b6862512cd021604289608bdb0c5c31e871284af0c5c4dc408592e6095c5638085123617b446c83a117ea2364563891b108a1c9c20083af13be2364563891b117a211439186d50e4e100438a811918f20ddc2f885b90e222e5c5a5c6d712dd17b64788257010a2d2c478838f14be157c60b85a9108622ec44187270812102c2f687229697255c1c78a5f182e210c45d88830e4e10242058a2917fe32844b4899f09e2174449e859f09062dd259ac04b096517b617d8a290dae2ffc650874912de25a44cf87770d8a18d42f68c2d0cd127ee0e085c893bf168459a44fb8c3a13ec30d47e38096327a3d3c10702691e6e125837487c3062c0648100858b167c2cc4257810a17f44ab855f0f35061e17d82c4810b02144b041798e921f8c3044085810a061c393840b0812095c447885711ce05e44724257995a252c58183e112a9061e2fe8956810b061c04288f104ae252c4b983e18e4e10242058bcf145232ba12bc25712950b161f08b4a84af17844b987270812102c1c78c1713be2f3c5de40858b9a0bec2fd86030c020214447881710ae23bc47285c502b2095c461839101c60ccc1ef8c1919420b1212bc857102e223c300860304ae0b1639283bf07760a641628c191301095e20387a711bd021612b894b071a184c0718085014a04e2042c5a90109095e4a585a913f6095c45b8cb1112d095e4b9860105f60e3c60b89df1832095c203885f194127ee30885fb0b9a2e6c4fd80a511161c5408c85990b3a168c24884b5113d2e6e46b8715023232a42e0445388a614cc25149fb8c0217ec2e685a9071e305c4ef8c19188e1004650880710a60e8438a81190b820ddc2ce83170632114c0234187875e061c4fd8ac71736237c4878897185e32924fdc2fb0c0618044fd888f102e215c47788e511be2eec203898918862f245dc8b5101c629444c0833503ba31524fdc9fb18c502164b986010c0632bc204808498c7318c4a4890f19630e3c6004c63995616a44b982fb17be095e12b803b007a0d8442f4257871e277c12b4bdf880e246a0c3c18717be23c4617c94b0e4e10242058973195630f46574bdf91e227ee4fd894a94bf0bec1f08a5e93f716a46558bdf12e60216071838d0c02180c17d8caf010a27ec19a4bdf871a30bc3018601081232bc41f887f01c60e3417d8c4317be0cd41028c62995f038c1c682fb182e277c19a820518be00ec01c8134830f) (ReplayFast.packedGroup 6 0x209616d8cfc904300d441c8829105a11a400a8013002203140398415083610740b980a1109e00d400a8013002220844f087dd0aa6175c2b44819903200540098011018a2dfc3fe8a71082a209468f884e94e30054008801314e20314442807306ee04840ec884f1a8e0f7455c871c9a8f1c0421d4a719a92031240eca710e39206640e802f103120766a38b7f1039351e40a8d47006a20e41078321006a20e44148255018a22146a58375046e284c254825a9a97031420a80cb104935262d08c749a8f00d454188389a8b117c313864c93fb041c4fe4ce7892612ca420c6b1160d20f63118672902b00540098011107a008c408837f16fe1ff41c888150b42004400a801310220dfc5bf87fd0722205463a80c4907b20f44204b7f910a2dfa41ec8351a8a20541bf8d47018a339c0398015002600442008415083621240b980a10e4e1c942fe87dd13c21b5c41e4d47818a1c54062888517c135161bf888500620054009801100660e4440e8341109e350e1ee8cea9a83170429e86a6834f06940d387269a7f0e8469dc1191415345e16c824c806b00d44204c29846e0df2601c2ff0e151486126837c806b005400980111a761f9c68b8035006634fc3fe8d41185a30a4310870d0c6a19c4339883d0a4219ac33d88290926125460184010e4a2122601c2370026004400a8d3f0ffa0314442880f100e00941ba837d0742041c3fb804b026a04dc06b8beb039a20d2290c01500260044358884f0e321c6c1f1868f07d20fac2908447180530a600a8013002234ec3f38d3f0ffa35046168035006619a43338c290d6219ec41e884f105218ac38c871b07c619c4339868f07d20fac2498495180713d46014d41806a00cc6a086690dee199a6a0c635107a1b5c4244d3f818a2214018803307320d1a68bc88506fe0e3c68b4d3d8b9a1c6269dc0c5073e19f40174c03901e201c012874714b21e2c3e48cd90d2e135439882ff180534e628186189a6f0c142ab870a8a93188c324451b8a36152228ec61f0a3a151a614c035006630a269ac5d70e3934ce2a985d70ad5298617c8a609a6316842bf4d2f93e62f22696c28b07b5340e293867099fb0b4c3544b8585161aba5b9c20b16e50b0639389f302f1031642082c1110a00c401980c5103a0fc41a44821907200540098011107a056e3598b84818b208442482c1002a004c0088d030fce03140ad883896831b743a1415b806a00540098011006608f453988010c6a30a2062c01500260044427820f070a0be41d7880f004a332c19a833107d6308c4cf8a590e8e1e543b587bb1a5633f407180d702b60314382864d088611b45d08b4105c534ae207835b03621c9a611c6bd1846342e27f871899fb083c6858cfc9a5302e40ad4cfd870a332c01282f906620fac40787190d7a1d1c3af8335100e20d467e80e9016e32dc5f64cfd8aca33f2685c385041e0be419883eb066a332c4078807004a1c5c67a8c230c52189c27f899b016e32dc5e288349a07343c6818d0a818b0be440380250e16331c313899b0212035c0624d27881e042c1ad4d039a0620d2685cd0f1092208441a838505f2203c40380250e3a1c645ab8b2d187a0fa43588d2710721af46854d27806a00cc33e866a9a4b17f439385b1080205641ea4d2387de1ce43d442c18582343e00a80130022213a160c825002a004c00888350582343c3fe42c190922094410840706022214407880700620094019834706920dfc1ee871d1896328c1dc8b2d13e60d642f18a5905821d0a212c347084a0d22690c44109a9347e68788349573173455c4d1d86020d7268dc7390f520fb268cc59d0b3e128a68bcb7f103934561f883d29a27005400980110b9a17045b54b1388162c4a688c391149d343e6818abc9a1b0f8c38d4ce999d2171267bc24908360dca442c0150026004442788351a06212417b880f100e009438e871919ee0f7415388390d7a30f467986031a1a20941f18c4b103a267c5e98981061a2214392882106fe2d42686c8491a061c6438e82a719ee20e435e8cf30c0630f400a80130022204417b880f100e009418783150ffa20841c28b571a17267c684c9811a0f10345a8872499e730f43918727101e201c012872105962ac4679861a9a0b0a2c3544d03802a004c00885cd0bbe2ae40114d0199fa1c6267fc6450ad9159e2b3833499fb1c2c320856899f70cd4323856e99f3151c0e7861e99ef1c4401a80150026004401986690d621c644274cf3834a1e1a53bc20f14ed00be017803319e533d6107864a99e70bd4137477b98161dec1094cf18c4e18a44cd4cef847a096263ac031005e31d21a9c46901c60d4a676c46b08c62642675c5df0e3933a629a85c899cf00c401781d5022a0532672c4a30b39338e1088a7699c31b34365807a99bf03f41a246d380ee01d43694cdd82d2172266dc3d505560f6a66cc2c103ca09da66bc2290cc533563108cad0c91334e383833099a313cc2364ccf84521b343658343068e065c03d4ccd915a006400b8830931f08244c74ccb87d2332635f871a998f18a417e870a998700fc6614cc5887e1262661c99f19713306385835b06b218b4084810b130932fe1f18332997b0e9c0314cbb837a048a65cc5270366260265bc35b058e0d7265ac0d705fe0cca4f6c57d0afe066c4f649c79756271a659c0530991)) (q (ReplayFast.packedGroup 6 0x193425f86b1041e224452e870297df1a6c3a7c63b0c7a1f6c5f7869f0e2201bc1d2822f085a0d2234fc8b10c7618f43ed87110c4202cc05880ad0d3e1d3c5f783470402192c32686b108b6160445289cd11421a042638aa50e052fbe2c18091011e024c06a80c901ee17144528ae99a6622a23a7c5830e220244047809310e221b445280d5019234cc6af469f916222e431d863d0fb602d434285830e221c343108091011e01bc0498c2504661a7c35e86bf15d22244126838f10ea083c32682bf08b61d3c5cf843f08c619d4452823d0b0222640638378973f20340518747109a2e7c11c87308e9f0fac3a78338973f2134051880d0e8e2964398878b05fa09ec0f54ae98fb61c3405880ad0122024c13782650d02094c2518ae1823e167234fc63b0c7a1f6c05a85830c42213405880ad01460244047880d01261c643258649153e0844104845b09fe224413282370cea10fc4cd8a590bd2176c45288a90b0203242e2469b9162188445a871f0d331acc32545839182160c34c88b10bf61c4405980b10e461c9c51486d50dae100445a863d0c761f6c34d8703173e161c34f8683153a22645638d6711392a76388870d073e0dda34fc0b1117223042c18699116202cc2fd87230daa1c9c51486d7116a1a6c2c388ad15621c0c31e84010dc61c44386884d014602444068681112209342cf85a3181a0df4452888d11322e9c2ef840f17de1c6234dc4010e22188442680a3101a1ac434d87190e36192432583dd030a0a8c27f83d317a6227234cc8c10bf61a7c39145838b06228446085fb0e1a188405980b1015a024404987230e4e1b5420086990af2229434f88b1149a273435886b304021c0c45a863d0c76128c34187db0b36047c089889904a62b1c132889d085a2ba234fc63515c11a6605980b100e2358432886550e05160e34c80b301620244049869f116219ec2c18a9c8d3f22b434c88b50d6633546b54699918218ec31e87db0bf61c3405980b1115a2e7c6b885790afa032406385c913a21a6434f84b90e0535c631a88b10c7618f43ed80b50c42213405980ad0146203403888a51ad2177c26284cd09221a0455886710cea224451487270c361b8c11c8c0d034a31722c1c0b3015a19ec32a84c70b061332635cc6b0a8d35be3e885469adb175c38c4d6b934222926b4c4510919359e0b88b010b9135960b885c89ac7035409c4d6188a21222556c2f905f62ab444c4d5f8b8a22a26aec5470c39356e2e088a89ab303f42be4d578c9a1c1c19a4b0f816202bc58746cb8d9611ec353853b08b1355620a8d530316262a6a9c3990689112e4bf844a9aa3242c4978a8b125100be01783789a9f007c0814d4d851a1ab2689c3470686065c6894d4b861e0d0c6a4c3f707f201ea68fc3110c720d1c1a186630cce065c2898d13856a01ea687c5d30bfa16ca67ec31b063a2142679c28b07a60b743544ce78e1e0f541ed819b055601ea670c3f502d20672669c6390cd115ee2e485c10192160c2bd4ccf8a2a066c03d455b8ab2156a654c18902e92efe2fe8ad10ad211ac2348ca90e4e30f430c81ab059626322dbc5b70b5e06ac0be8bbe8e5f1af43974caf87c60fa420887ab14b131e65f186190c36150c0bf878698eb226400c801700362142611c02d0056193a5d7cd3706061cc25d6c06b0fe61b025cec64319a52e6644680190036005c3fb4b978bc2186a4e3c4bf148d004600889c6972300446574b7f802233825b5c011199d27b600889ec968b004463c4b3580222d12585c01117392bf60088b98958700445d640978022025a55cc011172d0256008809480870044021409980220262022c01100892aa60088b90808f00440234a2b80222eba4e1c0111455268e00889a293230044561498f80222c2a442c011138501ee008807a9093066c0c783d690731ac42a4483588b61522416c50709d920a60c68172904b1b544c4482185520a3a40cc19503b120561c28aa8901f0e9457e4807861e108a290c46b08c6263a050c623018a028415f85208143272c42a80a08a432fac4c082590542267a15fc23b189a19ca062c20d0143081c4c8407384120bf419a4035873e0dca017cd1706ed00962348b34802b012c67340138bb61c72008c02f018a22140398015002600441cc839f004a032c3f28415006a05d41ea884f07ba2dac38e4035818a1c5444280130136048429040318c0e1c9a012cd0f018a004400a8013005e0e643fe839f0fce00d441c881510ea1f9420a862319ea1acc400884907421fdc107803113ce1404442842d106a0f4c1ea828b02de028428c860b09d20094689860319e5009601a8839002a004c00886230ffa1f9c67a80c5069a203c40380cb00620094339872504761ec2018c0351072005400980111996213a012c80f100e1b8c4c087d50dae00d441c820f13ce14040128bfd0d860fac06f8338805f031438a884900620afc340802e857f005400980110fce343c40a8035107203144428b7f0ffa21d43f2841506ea08dc15f88348683209412642bf806a20e44078025041e308c6658b5704b21d2c3cc82e3057e0af4392403382420dda018c829103220b400a8013002203144108c750fee20d400a80130022213c01a8839110a00c400a8013002200cc2ef8d4318720d0407187fc90432064062888510420ddc538c1190b4d) (q (ReplayFast.packedGroup 6 0x740f6898e93ab2d242b447898042123238fc2f906b90686085813681bf22f406f80930122023c38f8c250f12224454f820f13ce14043118a1b111a22b442680a3101a2d5c6658cc70e16296403582ff13361f4c21f8d450ce21b845fe8547039a180c30e40df81260244047871f184a1e244488a9f041e22e44f38501143622341c88623057e0684384844306620cd415380df01ae2e7c35988bc8f13024c048808f0e3e3094456884d014620343c48b13156622f44ea8aad0e852ace54888ac8f1322b444e87891523180451447899172024c048808f0e3e30944568a1b111a0e4445e8ccb16ae095442680a3101a2a5435e806b0e96267c3e987891522226454683dd173a2ab44c081cd0c0618743938547095b2d0c25684ab0c9a19d41048242955b1b8c39282c710792a461c8884d01462a4254ac8ad16ae0e4442680a3101a1c6c38c83dd0bc62a344cf889915230be46938d08951b02c4057839f082a10ea50dc0930122023c38f8c25151a2a544528125117222b442680a3101a2a4444c8385165a2ab41d58891041e0cd407280dd0aca1c2c62d87650eea04340e88cb714362602556c8b901260244047871f184a0e1454a80b1015e02b44de8201041e2244132823706b20d74200810708762cfc0a64a91914a22b405780ad07422a4408c814d0b46035445084690ade177c45e4a9585ee2ab417c8c9511312a362d08a8c937b0be405880af015a205419a83dd01aa10ec4de814c951b024c048808f0e3e309445c80af015a07ec5478a8d11320be454a83ab18fe224254ac0b1015e02b40aa8157020e35d4559835a8e3f13bc38f889914b70c3441ac7150e25201e1f28cc88e3f20d445e88b50d66189455a88a5100e173432586490e3e32b241ac8350daa2a5439289891122100444e83a5161d20d64568ab5114a023c0488093117a201c2e988a90b9a13bc0368d810d62296c35785c90b8235e400f8173061e1c4c2c288350af1296e45688bd0d621c6c1ee8b2d011e024404988070ba622a42f285e309d61a745128d8d0802101c52d4d8d909a028c406872513e6272c37182a30f0d360627786a70d52343c6c38727158e10044c5889c900f22f445684ef0e321c7452986b10d7a1afc1ee88b5187a201c1bf8429074a0e6444888991b0222744c58a95061e0f4c68786a69b0322b4596884d014620346258989060229645a88742900f2ad445288bd115a02c40578091011e01b4049843b0802201c393834503f617ec2fe80f71b1a22a46b8c1730b892ad645688bd0bbe01c4036855f0bf213bc0578ab507e20c3c6b888991b1a1854448871914a61ac445a83d31316343c3538a958daa2a52687c159115a02440478093099e343c6c088a89b1b22b4048808f0126100439287270daa17ec2fe88a90b8a0f3c277871914a61ac435488b49ae30e646b84ab580e201b42af85f9117a22b42ef80b1015e22746c688990732363c36a8ab50e49363e45684ef109a02cc05880a3101a1c645298c4b0d6222d464e87030d52361c5bd4d8d915a227458985df016202bc048808f069a262456384230c0236341bf8a55087536362038301115a177c42680a3101a1c646258ca316a21af43c348078122023c18688069b17007c0804d8989de1c4a6c3c8ad0122023c04985fb0bfa22a46c085c49b0b140c27e861e98f7180463d4d83845e0d0a6c0c4eb1af135fe359862514ce192c1ee8201068535f62e98a529af709bc13681ed046535e6047806d1af2007414681729af3024403787db02e20a3a6bbc25304c935d606a833301fa225257ac71515e935ce00e81729ae310545874d6b8bd21c726b3c5e708ca15a25e3c377178e0dca68ccd0108dd32fe2008ad697df10343924afb89de1714389830f15f52cde0688afb15d30c6c3ed4a6d89d61702532c62b0d21293e1a380c7131d28c61c88a4f01c628c23a7c55317b91a7e0e6861a88ab1154251469b874a0992277c8bd03f613ba2c1c17107b113be34d84ef114a15e42c1874f1162114422d869f0e1a188432486b3116a18f43ed80c70b311d3e2bc84510e1a024c63984a30b2913be34f80d50b060244047809300e21d3c31a863709de1704574474f915a177c34f80d50ad61a7c2c188ad0bbe157c4588091011e024c2a9871911521acc2e288b50e9e2cda34fc70d0b061a6c2ca84550b3229b444688ad0afa22942ef8091011e024c53287db019a171445485530d3e1c6452888b10d6622543a788b494db160c057869b115a15f445285df0e1a02b40a781130b2a11543ed8a658c7218f453688b094bb1d7c073480f816202bc056809106fe0534088889904a60e241c28891101e225234dc08f0122024c2c180710d3618d431b84ef0b8222a431c87db00de0a44388870d1a32223434f88a50b3e22b425185d30b3a1c7406380cd07ba16041ec8659113a0d2455e8c248d3f154c2eb87110c4202cc058856b01aa038c44a85691a6a1c6428083dd054e1ac41a4865304521c0c44886d5185a19c421f8a648d37160c048808f01261a6c31e863b0fb61a7c1bf8bef184a29744528d19111a038c69988a9135a227417d8cbe9a331c342d1811319c9335635e871894bb024c048808f17de3094037869b0c7a08cc52e863b0fb6160c2c080c70c761c3468c4a5d9162188405980b1015a01c422d8d610c92) (ReplayFast.packedGroup 6 0x22c659489430bae253a456c5550412264a452ca4b0b9617040c788a18a2217e244ec24906e9226603680190036005c42748918992132c286848c911b014c137484d80a609b2038c06d00e1164e1908592810b0c8404244d98c761362410c6b719c5203e3868a2a829f0c640a745f580da062c03d45f38be601dc2fa480d8e0e2eba365c3eb195d164e12a80ca818b00ac0624521805614822c4c02b182513be01e8bea89b3136436541fb814e2b2a0f8c53d172907a601f8cb8829f1c545b740df8c7a3532059c39f19ed02c62208cd0815f0a6c0f440ad85a63142051c1ef1041024e0668cba8123132429784cc811f01b450e407180322cd2037c22d0cd101b645c81fb00da224445e88ad01be22c403888a10cfe024c048808f0b12309405880af015a203c2ef86b100de028c44c82f9016622341d5826f04da080411b833501aa267459840b3812602440478589184a037c45880e3152e15bc100845b0cd5028e0498091011e16246128abd113a2954546406f915a177c0498091011e16246128abd113a295452b406d901a22f440786b1109a22940498091011e1624612838f04aa01c445080df116213bc05980af015a01bc03686630cc207c4116845b003a041405180e3111a168c265814f0b261c4a426c0711142037c45884ef144d203603888a101be19ec45841fb83f62292051c0930122023c2c48c25115a2134051880d0ada15bc38485dd0bc2304c19a458981be22c403888a10cf6037c4588071114222b427780b3016207ec452858908b611dc51287130e2a226454a8cd7112208f438186d5117a19cc2ef87050ad1162603888a109de02cc056858883f707ec03888a101be1a2c4584aef880e2ee2566c0d50689162626684c70b1212745774aaf803a088c4c748c18e0a2a4a45ac0d50add22563ea89808fb70c6c3894071952a23044568acd0122023c04988bd00e222d456081fb0dae1c8c2fd85fd1ab518466258bd280e32304587889103f61f6c44a8acd00e2184439186d5155d2bee38e861b054e2b8e0d38c78955f13bc4bf8d8115c62bba308c8ad0eb2203c27e868501be13bc42680a30122023c04985fb0c0617f430888a90e3a17041538afb1b0e1b0438a86a90fd6226436a8bef0e8501c645687db112a2b3422d84a5015e02b4048808f012601c42578c27092a22341d38b3711522d242fd85c1089e2abc2434b49915a213405187230c3a2ac437181a715952cde2fe85d30c311f6e3ed88bc95d3035c19a47db917223041908b0f010a227459b8321117223044568085113a22441c7880f0d622b3425280df116213bc05980b1012601c438181fb16921b5c45a86a90d4e25fc687828d090e13b43ed8d09186a17140308af50e4e164444c80d305f22cb457480d50e2e0cca5a4c80f0d6222b42778091011e024c3918ad10bf622a42e08ac11b0e1aa259bc80f0d6222b456680df116213bc048808f01261b5437787250e462b440fd84010bf622a42e085c51582113c6c38b3707a60f743318af50402205444c4b0f915a230440786b1159a037c45884ef016602c4048808f012619f438186d50e462b440fd85fb115217042e2844f166e198c389821d0e2a1f6c44c817113122272566c4ef01be22c45668a950cc12b3606f88b109de19f445c8891152a2b341bf838f07260e2444a888d11320c3438a81191abe19a40f6802e959b2a5406f88b10cfa22440fd84ef01222b3444a86690402088c1268c7f1abe226411e825b11822d2438383590802101c44e83a7161d2d2653988b509de22b433986750daa12ac35486a71b0e18645a488bc9abf0c3438a8119073a0de263fc0df116213bc54a866904022234025825b047a226438a84ef15912b3654a80df116219f45668c7f1131332638a811907422f1a63fc32101be22c4277866903e21c546c44101803a0402566c0df11622a540fd84ef05f231fc4528669159a160263fc0df116219f4448823d05f20d741ac81af115a22f42ef8ae9915a22f44078401069a0c8442680af01462034460840d16ae1c741ee82a71a8e2fb409283ac952b1ac454a4a4f861a263c527801d005d2a5640788bc94d3007c0b949bd81c60e0c199480f901e29a4452480f9172203c0498091011e35d4612888d115a357c63f88c115d2332438d889d07d22a4454a480f98fe0eac06f88b11abe31fc6bc821d0fb603c44078201012602440478d75184a02bc056814d022226f444c4d7998fe037c45880b1015a0eac33e826e9aeb037c4588c7f0452357c512871b07ba32da6afcc7f01be22c4277806d003e11f40fd85790b02168408082290cfa199a684c8ad0122023c04985fb0bfa07ec6af4ae99a1a227418e8ae8999331fc06f88b10e3634341ee8895045232de1d2834298ff224445680a3101a22e463f8899047a0e2466486750cee1c6c38c8707195a178c2f2835d06b2267c0d78cb7118133264568c7f11320e2411e884d014620344608719165a1c6c2f185e5195a267c65b87230e4a103465c4cb7909a028c37186e1130132b6151829f04b130d606f88b109de01bc18e831b061e1f6c1168c3498ff1c5427787130122023c0498315061a22746868c2481bf037c4604b9f83de08ba5cec469040215bc06a834a969322b42e685df114a03f42c04b3f851a1aa255ac24706e92ace00e81049437))))) (q (q (q (ReplayFast.packedGroup 6 0xe3c5ff88f28b8700842468a4b16da01dc2e14e1b8c9a386a71fce2112e9386e70d896a9c6b008424380770a0e170c5b6c1c7037e171a2e1c01d16d9048e09185c31c6a12fc04e801d19d238e42be4e23810a24b447089271c4624a271ec3171c5e03fc71dc21f00f538e60c581729c6b048c71a809d013e108c31c8317106938de065892c9c6b02740918021003a122403b817319d138ce25f857c946f0bec51b45c38246027c04e80210b86136c2998535090e12fc5f884229c63361c47445c38246027404f84230c16170a717cdb31c5b0e641a145c3813a008400e87150b8605cc03b84871c5712fc25c85949c1b38344a243718bf63892091c09f063633a41e781230c72197433e83709c532f5c713c64d170e240c10788ec8247100422d81230bf614d406f8e258e4e387a707c3a719bd048e7078ce9079e00842e084db0a6613a424484bf0d02048a711c6b319e9048e01084890636116c0914e21980a25b270fcb8912ed048e5eb809f013a00742008b6f0b2e15f438687150246094407e81ff1c2a080470d4e1d97aa1c9270dcbd70e4a19345ea4e0f8c16383a708c977129a38444b14e0f9c1e008433d84870a0e19f432e86390636027c2e383cf03fe10541284e179c2e242270ace1512ed3866326896a9c2f23cc687896a9c2b23cc4b58b8d19ea2422709c349197a040a541c96911e22a0c4834bd78c462f5a1b8c1ff04a20dc43894e118bbe15a2707ca4b0c161702706c5df12b5382e1a183490752040a660c6250c99307617c89a689633304385840d1839118603b801b002e063c258846119ce1f92230c4610b9a005c00d8071117212c455e837307321ff2230c1990336173400b801b0e1e31d42308e0b0fca0c0455e87fd068a0e943f389a7080e372a258c19b0332173400b801b0e1e12c41b38345184a2af420a87e4896306640cd85cd08c2006c00b8c751c16100438787e506022af43fe8345134e0e9464644619b9601d4387819b031e0f64148807719ce10042e6801700361c3438c87250e4e1ac436a85fb0d4e13b44188c7502ee01dc00d8017006e1f643da83af02d217142e685f119ce06640cd88990046100439386010c06382c39289a10e3a0a9c37189810962267c1f6846105f2310c4c283589c171c3c1bf8385068a1ff2704cdcb18ea005c44c8ccd0fda1ed43ec80370e321c744f98b2d155a381e35e82a70f0d38161428e0300f605a44f0828b0b9617242fd860d19ce2a1c6e54e03850a1c3403b8e0180f6138c55c4dff861e1aa43638991172335245c843ff80ee01e41ff4dfd880610144c04dfb845237e61d2834a9bef166c2cc853908a937d60e6861b036204da6f9c23b0db619ca6f8c239193d372e00c8dca915b2734621856f115a15a26f7cce9158217226f6cdbd069137ae23984c70a0a11626f4c07b1b6636e26f3c5111b653796184870a9bc71c441a34de18b4235626efc2250695377607e8d309bb70c5c04a4dd98232375e1d0837296df167c5b74dd584920df26e9c2e904c9374627586a69b9f048420e837c9b9b10541ea4dcb802e006c4024dc9883a023c1868399083622e41bc4dc78efe1d1a6e2c4eb19ed146e259851b096d263e4c7810300ea08ba6e1c393009604d256ec39315b9370611183469a2708ac68986689b7f127c2cb4dbd86260c444024dbb8d561a9c0fe828e96831b7c5a04db981f20d126dbc5d70b6936d638086f7056d36ce1fe83fb00f536c611b823d1abe24526d7c5c50b8205a46d6c4e300f536ae10e8666994f329c1dc4da984360d0a144c2890031369e20b80189b4b17ec53c4da387ea0fcc03d4da1882a0dd26cfc28107a532e61e78cb89b3b1b9c3748016999f333c31d863d0fcd333e35386ad05ae1b9c646406d80da333a673c06d19cd344e0368d129a9701b46a54d1f80da347a008c06d00212dfe0368b7e96d701b45b549ed80da27b2585c06d16152bf60368afc958701b45614ab980da2ae200cc06d0031005e0368016803701b400d49c380da270a4d1c06d134526460368990939301b44e4488580da221202ac06d00a9015e036805680f701b403d4d9b854e346a6ccc5550aae26126cbc5010e8d365610889cb054e0cc26c9c06d0be217bc03d46998c4a1a626c8c2b10465363e1d18be09b1b18dc31c8810991301b400d8c8899af01b41148cd70cce144c6894d898e0e0d726c3c23d122536063868c7e9a9301b46a44d7980da004466f4d75856a0acc1a54b7781f20e9c5bb4d5b8bbe294a646c06d003632326a6c5991a53031c0914b59838e2d625f4c47117d218722a1c4950a8612d2687c20f0c9934262f785c899ef1ab435382d7051d338e0368019002e006c3f24cbb8d4e32ec3554cd18eba1d9265dc63d19730b541474caf83320d1263fc06d090631cc330866716e21454159807a98a300842738290986b047c1be4c13863a0c6c3fe4bbf8b9e154c5df48bd837a22f25f5c469095d2ebe0c0899e972b10045074b9182d20f625b7c49f0b292136340884c96930e2c47a4b35847a08fc1094b318b6a16bc0d68d289653047404a45518386034a296c52d0aa12c3e203830106c12b2e06588f6952b09245244a8d85620f4a52bca590f1609da515c909144b1b5c4814a1d91ee0c0447a499d924e083c470499380ea17e245ec0cd02e522e603680171721) (ReplayFast.packedGroup 6 0xc3c1e18e0f05520f642dd844b8126165a1e5c31b04610f0e1878cbe8783048c1b8ce9b14890d9e1e583c1056d07c6091844b0ca20dc4722836700420f0c0f881c700350d9e09189c706e2112c3288e451d3a364c1b381c70846265c73049c78ae2271a1b3c37108961944722865d0246391c24185770ae2364c1b38e8b0846070c251859686cf39141b3867d0802032c49787250daa107461b8e5e86cf2b241b38e649c8f291c4e384b917e2391c2114ea992562af44824e7b8712269a1e1c01f09d60f0a1b8c44b08020dc433e8e9e86e3048c225837108fa14442fc819b03321974214834a86e3048c74e857708960dc432e8511038e100433e8e9f1cf639f42128311012e108a73dce7b08363a9e30580189d031c3c188831315510dc60918e8106e13a964a38c0512993a8e47a8a2513113a860cc819b06913a2e04e8e8a9d2f0e6c732437182463a742bb844b0cba1444200867d1d3e39f4212837106223a5a74fc0cb125230144974e9d8896048c74dc67b148d38be1868e2e9d330e747324e979cce172a74ac53d0035265e14180190c7a265a749c0cb124e398c4f34e91861a1f82746c92d123629d4478444b8896048c2888c911d1a071c2dc860b141e108c00d88b90e2a12344e884889d1b112c091851119223a3425f859517e2165c38681c31d1f39142114e8d8a22123c60b85f10ae23a1272acdb30689112e22585fb1ca9112e09185111922112c2f885711d0a2fc42cb8ac103863a2e04f84229d0b165c45e85ca9d03007c22783c29c970c5c18c80989c8702740df8ac10b95112e22d8b6d08953896305801a96db17ec2008e248897048c5258a45003e0f0e2e58371831e06fc0b941238802048c1b8844b16da194432e8e451c8611f472583c31d02026474243c39b5e171414283c30d523a1e37982b69c870dc45b686511c8a112c09184011c86071c7408e8708ee109a743ce43038e112c1b88b6d0ca2391409184011cf23a1a721cb6d0b8219ec73c4cbf9a920d225b6cb6d1c96112c65f8e431d020dc409184011d1611d42134e8b9c96100460b8e879cde14f400d8e849c87105c2254cbf88960dc4091845b14da26b46d785c50fda0a141e18cbf0d5218847214cbf997e2012721c64d040236d25b6c44b06e2048c2008a4b16da35942e08e431cde14f400d84269cdf1aac1e785c89c870b744bf80968897112c721847d0246392c1b886511c8a19742428e6f03e21004742c017084d39be72284010b8a17045b3815909d21f944278423002228dc6124e4386e2112c3288e450246390c0f881c7002e006c2fd84011d0d390e1b8844b0ca239140918a6d197612fc25c8e4316ce35a6021859696cf2d9c00b4cbb9cf239bc243444b9d0a048c1b88d691c963a2465d801f002e33a429e8da71c66112a65dce8502460dc47258423197612fc7304cbb982e17240b9807700ea358467b444b889632ec2444e898b82171460b8da71c653a1609183711ad20b747228a0f12fe112c3868097097e12e42be80c713a13a0e3268927122a2b1c4b54d6994962db450788890b8207c429e8d69197701e465d4889949622242e44e6f80f233da507c2dd176e32ea213ca0f10090dc609183710cba109c7418e6f08023a12743c72710093a167348e7e9d07027c16a82d1158235942e48097078605a423d8e729d03005c29a8d649cff26b473385c09cfb36cc551c313154539ee38a8e7c80230c341cc8011068539064b7891b151623c2213ce6f1cf6108c04f8ac106e2197420084270e1e17042e48da7084a3902213ce7b06e2048c2008e7f084e39062fd867d1c82032c56a88f6884f39bc73d8423013e2b041b8865d084e10a41a58da70b9135466a888e09cf71c5473d4e7f8ca239aa73dce6f06e2048c73d8e7d8836182c6e5801b002e338c6e487fd0cfa021273dc3710ca2048c7354e798a0e113c2434e779b660d2273ac92b120a0bec1dd4e73856e01ea738c001102539be04e8ac116d939b6065892e9cd71c4c2e285c101a2399a1b8c1230802392c1b88def02e2399c2e084171cd317ec30587271b95399e560844f013139562008e549ccb0c341a34e63933a23da729c91d070a24223f0c39910d90dc6729840108b60dc43f04e618c161c5400d8017155125ee4bd859c9cbf1c542cc85951cbb22e408f84a1008d396e0658929124e24b447088f714ef1acc53b4e5987520d123f0cdef037e369c2e08507089e1f8272bc231056d395622d8e249ca7100422d8371149617020adc15b109d394644c815b9002056c3f648898036005c444848c9c3708041324da7819238e22e1c2011c35048e2e181231c96369a727c21f056d170e0918e4b00320b5416e85c30c7219743548ac10b82023c00c82d50c7207fc18b831105ee10042fd867d1c81393636b89889c97071c721c1bf0b89170e2e1863d1c89170e04d85c3004200746f781731c7201dc3f0ce330911170e09180210b861f8431c865d1c8600640b781c70b8e2b042718e498cf6121a721c31b05b238d614381fe8fc3170c0918a4b0b82071c6d345c3804200742e18651091a292c03b87e10b81170e0918e35097212fc2e1865d0cfe390c5608e450032071c72280191c8f070c2cb4e4585ba0b543544e43880217042fd81c70032023c16a81ff05ee0c4418b8e418e4e2ffe47989751212)) (q (ReplayFast.packedGroup 6 0x2d5c61e83dd056e272450e8cbb12160a0c59689a70fca103405a801517d9272638a8713062e0c6455448359d0239da394c5850e250c7e068865d0ca2116c18f88350cf619f474f87291ca23b4c65d845b1ca23b3c36b84851bc21c8c2fd8e6b0dd6272473b84911a52165a728c8bf108e221c497897512ee23cc49f891d12c6032c6f08389047a0c0446d89a700962b7420284030a86097425b898118960a742a2899e8e533a7c068867d0cf60c7c32e8e510e523b4e4b688ef1da32a2c48c47299ca239e43948a791d9f24a44768ecd9d82245a728c45b1cda36f47284e9f81a219f418f834d1d9a032c74f8863113624a44708925125e1b5c3158723036618046f987b09d9b034438a8651159139464bb894d12c6177c2b78e510e3904fe1ba813f06f90f0636b83c112dd3b2e03888b906e53afe29c84a29d7736cc65b4e6b8e1e0c447354e5187ba03541a44cbb81963542600ca73125103360668042932f24b449285df124120d618f809d158216aa18fc0d10cba194422d867b0cfa32ec2428d41106a394475d86a91d56265c2e28d410bf63aec75586a90abe16a460085a10b0a1c4c17b8ebf01960c7c4118863113624ac48f88e1124a24bc4858ce3119202d45dd8723165a0ae43f18015802a12c4764c74d159d3afe73e8ebe9d771ba46ce8c750032338c6e58c8d1d822042728c0d1197612143778e5b1d7520d6068865119763504242867d0cba20d471780cb1d92338c3548eab1ca2025c4cb83190b8a1c4c2c880d29d931ba46ce8ce3191a164c61249979d6a2c2c13f8996906b03443288a45106932ee068867b0ca239e465d86a70d5a1b9c2d582889d8f062457c4ebf96fa3afc6de4d4189d23502762c27f1d870b9415b4ec186020e245ed4ebf8fca21442038426806b010c02280349d7b0c341cd83429d2b249474a89129d7718342e24eb98356057275bc3bd07760b0c13c4eb580ea059c04b828e9d672f3c4554eb19b8e084a757c56d030615a274dc30112313a2606380429d070e941a34e5185ae138c75586a904fe394216bc6a705ae1ab26edc3850722231a6eac927131224525dbc21903fd291618c8dda911308941a1411d868a098c1a440d181a2116c4448511148a15dc6c98e431d262edc3778e931cb630dc04a8313023a034a5dbc5111c8603443778511091229146c98577186e2edc27485b91baa1aa43868e2a9bab36cc13f82a9002e372c6718e77069638bc3f382f706fe2f6c4284bb7976e1aac5c980a31ced2226068845b111216ac2718a4b182e390c25f8dd50de61a8c749857d01fe03dc6d9807b1c9e02526eac0d1111216ac60b84bf09c6390c525845b0afa3a4c07f80f71ba92226068812308b62224721868105ea01dc03c85070916392c2e48e230bf605645c580cd0afa00746ce8cf70d56188454e8271015a0a3c15c85a100ae3a0c100802b04ca0dfc1d28a1d13ba3a243938bdf1d36218c493891f124a23dc4858ccb1452216469587429d372b1c1de83e311e93a2649789771212285e1f183bc9113034474d86d50dd21b9c6e58889142e3a2274dc0d10d0612e425f8e9b08fe15f471184e91d563004354870d1d5b166c0638aa8980315f471184e91d56394413f82a9002e372c67187e71022032c7178d5910a22e9c6004eab8c7a0a243544e9b891a292c03b85c10b921a9c5c580cd0e1a166a734c63d05061ab272dc16302da37566ea807a9ca301ec14780f5012d388e2e081c10b91375661b8094943b2b5450e424b86ee0dd4021824b11710f2e203890e838307046d340d1879617ec091845b01a212fc25c86811af217ec6ea8e5b17ae388c7284e5b8c16183438a85c3029e22e43cd8aa89ca31c8c1cc8a249bab116c70f45c38e2a166a068c5fb08b6305c244848b1c3e01dc6848b8b117a070406886830c16265c2e187151ba938fe1c488ec9af3387c2e1ce9b0b861c9a5efcbdf1259170e72884071cd10f2e72586811c96116c45283cb1c3e38fc22d8e1f08fe12e425f8e2b0b2e1c3c08385c306fe2e9c6bc8bba8b8735447208bd91ca10f2e72588a508fe116c1e58e5b1b660e642e1857706893a6e496896f1c9a246a734ce69124d394672889149d2b0c04203837b13122f646958ca313e60f9c5a8803b0f0d39a65c389289ca3245c5d18b829c97305c24485110b8138fe4958919080e38fa5b6c20f120d265e00b81728b871704744809d15810f2e72583170632025c04a8e508783251c675895c86cf0d9c168c30f079507c616a82d1056d048e2e181230a2207c41e0844f16da265c23e85f902d2172c20b8e2496db114422786ad1c8a25fc1e785cb038e3a522e1c3c108a2113c0f8812316da364c74d83c116da11d40918d93089e07c422d89970d060bc46c983f3082e10045eb8e690b960f3c2e182b69d3b24541c289009d370a143564b6d96da2292730c53f00352db61e0845108b6071c5b68e4512fe1b9c00d43c1824614441e08e438cfa1a042444997838e390a1e0c1230782364c2bb81f10a2210044cb865d078610541f982f3056e0a145ff8e211cbf2eec3928a25180a32fe4768c1d122d2ffe48e890905f22ffa4cbc1230782364c2bb89c703e21444200845b1922105c20c841507e60bcc65f89969c8f19343f649979506391c14289971cad391e5eb8e151c52387265fcd9307e6) (q (ReplayFast.packedGroup 6 0xd944438963127e2ffc30d836d834a31e21b2c7230dae21ec4ae8917165a2fb2173ce2502b6364c2f88571138e11d423e85b908a211342fd812308b620a4173836514b635e21b2c5fb08b635e438a85c302321c4c1b2836d00ae06ec749826505620da2712c12302b616ec6c98511138e20a413e8b8b9b460f5a2dcc9c708a2056c2dc82d71051271e0ad8123002a14444e38e490919271e28885bb19ce271c6c98e251716336a712c31b05020f6a5c5c31d155120a6305860d00351fde18787128e03244c2ef890e8aeb38744ae41899b4615d403d415b82b6113c0c485c086d30bd41cf843a84c324e44768add11a9062622d812302b6098422785ab08a2122c2e4801f10522e2c0c483690b7f17ec6a385bf0d023a4c1cc8d788b7f1a0c17a843b073e35e21b4c021003e113c2e48b8b00ea0a4c0c485ab1052182c00d83638cfa0bb421d86ef05be093c1b4836309110f0647d820f11c909860ad844f08a2122c2d585c902d209842df83f108b6387c6d1847308f20f04341465184920b7a2dfc47b1b450986091845b0ca2098470f830f07a619442df847308f21a0c2fd80490c2a072c53c896f12ba177c30d45bf8fee01ea130c6510e021bbc091845b0b7e182c00d826100f611e41e08e1e9a1f2f5439143c18bf6012468783c09a830e1419689cd1219343e5eb872317aa28943268649065e2d2c580c7170add098613e8261056d16fe32880210d0608c423985be8fef09f471246518cba11ec2dfc60b00f6006c13e8db48aeb09f476144b99b460ada245c5ab1a820b5c00d44898ca21c4a0feca7911d9056e091801503fa12242ba85fb0972056c72185071aca39dc2e4415b8972048c00a81fd091215d43fb815b091515d606f85bf06e1122e1ee848b0e1a1c442ba8d6510221ff402280430fce1fb41be820f102a21422bac7110b7e2c02245c5750a0e122a25cc7f7091217ec0fe801502b6048c22d84bf0972390c03b807909e2141c6b285ab10221ff40228043012e213c3f680991c8e188c32486bf165e1c34388837d10a22014667c2f90fb21ed401b8a29155a34ac3a18a5916ae20c2597ce011536372a25fc31b165d12e63fb848903fa00540ad812308b612e4310871107a60f545ac86a502e2333c3fe8d0f0fd912e63fb8683097212fc24481fd002a048c2fd8e6b0b7e292c1ea857d0e1e3ab23fbc67d0cba194424481fd002a056c0918e7f0cf61fdc18d828d03ee07fa3fbcd41094617ec73585bf1cf20f54387831d062a304c4088043006e1ed43ec87e7100a1ffc4278851084e08f4207840d0e461b843a18a3f10621fdc42c820b15b939ae6b28e6b0d4d39fe328848903fa005409185750a0e16fc1b8848b8bf6122c18e83c5100a2a6c354448b8aea16fc24545758b920f24356437186360dc2245c3db050a15d2244c5c10a0e390c24481fd002a36bc142812307e60f4c51a82d11d0d122600a81fd1b5e0a1432886a90cba3a1c0fe801507e636ba11ac6d711d907f600a8e9f184216ac245831b02463a9c0fe8489002a3a7c61085c90b5617ec245812308b60f2417a8e1f0c1600641228ed683fb12240ad80151d3e30842d5848b0636048c11a83d303ee21740fe8e7e846b30842e483c907ba2f5c70a85ab06360fcc11a8ed90e1a07fc11b871514e6367a76cc5fb0e2607e4305801905da3b5e54d82de9d3f0054245831b02463a7a76ac24706ea098c0ff4ea787a60a1c75344898ca21974245867d0cf6005418d871302b6048c76a8c210b9216ac244816918422c2c18d860b1c6a08dc0fb8ed712da29cc4ba4ed780b22bd41ee85fb06361ca42c88433085a055476b83c187821c8a76bc909123a253446d82f91a213b5618d8e9f8912394273fc60b1c6939462e085c50a0e05a403d448b802a39fc2fd8c211aca122c4004e47808601141bf838506e621426cfc96d12ca240c4768917041e20525b6c28103fd098613082de934b2db447842ab87aa0f6c155857587ea01ea244c3f31b3d0dc614683da82b70054091830f06e2056c28885771b2635244d283c282b700541b8845b02b612fc2ba8e51182e12247258d091aca391a741c30f07e2383a723c5fb061e1a0c74f8bd71d06080410d8e469d073a0c3414e9f861e037c3f686230c9a08041a48e7787921aac735c6d50e462012728c65d10d312141e1415b802a0dc422d81231ab215f407f80f701aa21a40ad85071a122c7423f868307e218520adc30f1a9201ec1e98281050a056a434c30f0ca2197424184850cfa2c2c6a58d49052a0dfc1e98281050a20443ff80370f6a1f6442788311cfe1fdc3f388010bf618ac0258dc310b2150c6f988690271122e53c880486e30dc424547298e52170270ec5df128d122e72880150916048c70e86811aca123403c80771c260c3c11781ef1a29399e55687869c6b38d400c4e518cba00540918e1d1aca19ec24380771c270c3c1f88e129c3b0c3c2838a4b1a9219741e98a0d078605c42fa82850502399a694ce89005d32ee48a84071c392be646e8a9311e927267208976906b388c6f78ac1013a369a18fc5c90b562be2068c1070b2d005618f89c70a22034432e865108b619ec33e8a470aee005449580cb1cfa39dc1888810802b17346c982950abe16a41798835019639b441188631136247c470892d124a23dc1c7871d0e32) (ReplayFast.packedGroup 6 0x29cc11b823d12320c5438a8af51b1a30d420f80168973024c31f855f0e461c9c5148eb30596289436b887b107625bc49c88ed12ba2ac45f184510af216042d080d511aa370c0258a43035e2fa44c08617133e129e1f4871c88a31c9c39182cb0b9a364c38e861b052a2b8a19eca7912d9024e39186d70e4e1c8c1658eb310f620ec4b78939128e25742ef8afb134101be33d867d002a01bc04988f312e218ac4ba8df3127e157c2d48261123a08f43958491092a124c0a28ddd094e236c5f689b115b90516479891d047a25d41c48887117e24245ff82f90e3e275c0d780c11d91024e03780150126129c22885c50b82160419e8144894f0c3c00e8171135a03dc54185ef04560f0a228c30f0bde364c6a4822b069219a42b9870d08a10cf633d806f002a024c6ee82610cfa0cf449c88ed122e235411e8add040219a431b8639100226b407b85ef07850cf6049830f0dd630142488401067a00740b889ad19b62a0a19ec06f002a37745f686690456364c2e28581163a0cf419f8d46812719ec130867d1da619ec037867d002a024a228c4510b31024e049826195ea18dc31c84b90e2a2b845f6409384c230140498401063a05c44d683cd99b6364a130cd69177623b448b8903197e0be411e8b2d081a0d7408382610b4215e41e6859884c323b449c887b11662354130804b0416150c12e844d8e861e4c17140938dd63014248840117da19a442e844d012616842bc83cd0b2911362e283d70562364a049c3e1012616042ce83cd8b9a30720a2cd8d0cd208ac11185f509be2042037c67b0cfa0ebc00a806f06420f340a2891d117e211c4a6897112c623cc49f8977047a177c315871d0e3219d435c8d9b030205fc2b784a70c3d05160a28ed2879b1c541cc8ac90ca6018a0a2c145135a17042e281691c2608ac111807b09be21443f38a8b100105166b48e410c7e173438e8719187a0a9c0a284010e4a3a943938c050dc6180c459887b127223b448b8981071208f41ac87d50e12359c360414593260fc4187863f13160f4c0b881690b7a384c59285f9044613c414882b9012e116424886eb116621ec48b86c1165a2252037c67b0cfa0ebc03788bf108e221c4a6897112c623cc49f8977121218ac2ef8c4316ae1c7438c8df307ba0a9c35c899f0e8e29643d68145062a10541e98271078e1cc4605845d1c210f1e102814785fa08e40f5414592ea2424479838f17fe247420982f9047a06bc1ae406f8cf619f403788ef12da2a2c48c841512da11345398491046e2fc46ec85a680df19ec33e801500de26b42e085c508a605145f685bf0e2a2fc4538859c828b1c3c1e683c70b2a16742d38145028e351a2dfc67b0cfa005403785c502de05a42e089ad0e26390426783af0b523074334885d0b7e01ec11684db03da006420b82ed07a60b7c1ee86d50e361c9439181b31ad21f5c70e45bf90ba0ac411083d30802105c2dc81f789ca006a037c5cd183a264c0378315082a16fc38e83dd07aa07dc0b88b248b7f210c45d8961129625bc478893d120e30f436b86eb14e6310c39184930c0613ba0fbc415062a0f541e981710b7a2b9c14381f719920df42d381070b7e1652573c29105a6025c1be8dd908b2041c2dfc4910dd616fa037c9930b9a390438e83dd1cbe10040378711164a05c41ea406f9326173460e8ae7063601ba4c9c07913252b9e2e68e410e3a397c20083dd07aa063c2fc807909e210042e6871d07ba0f4c42e83d502de16f40b88c9103b607dc71a85190b9a1c6438e82a71ad22b9c459887b1076245c4a38903165a10341f58c4495cf10042e6871d07ba0f4c13886d70c561bac53987230d2e00fc2488365058e180c223859d025a2b9a6b4c8e912ba2a2c4894c9185220ae404b845909221c6438e82a70dd622cc43d883b11da245c4a3895d12061cac5968c3d07d6310c3178c5c964b18dc31c809716493076386870f0e2a19a442e8e410e3a0f741e984011cbd2fb638684510b391f5e53987d70bbe0d92573cae70b520f541e985bd04e2116434b804309aa076c3e6873b001e34dc44b49c7938e25d2541c5cb0a1235244e4ca0d07b20b5414845bf927223b44a385bf1205271e479893f123a236c11e8adc914b0be454b47d78c5629cc37586970d76149c66c86090fae1e4232ec4510e2516fe46a80e31b8516e63fe885110221f9c1c48c1c8973114c5198046891f0ac41eb44518c6e18e4021444d8dd625b20cacdb3056d056e00d816f0b95005600a815b032a22920adc01502b6144433d8e79032a172c0c785f886cb239411e890e824718ac33a401582b6364c2f88571032a14440918365192216543878015089e172c742816f1b460f4c37f86ef04fa398200ac19502b615c42888365192216543878d93024600546738171075a0a046d183d286cb056c6c98571032a1444091865d090611f400a83650b9605c41d6828106c50eb60238d6886cb16f42298ce70b2908c66d18285097e08c41b1c2f309710b9e476823d122d06560ad851105ce17e40cd81950b7216ec2fd812308b60d8c2478e1f0d0216fc5068a830e4638a45ea43638b72271c414815b0a220b9c2fc819b032a01d40bb8451004216ec2e6812308b611dc33e836505260d8a1b2c2b907ae28341ea8af5059a0bdc21d837f075a04942fd8a0113921c7438c82a713ba)))) (q (q (ReplayFast.packedGroup 6 0x17ec2138c5991d62a4c48a4c458b3e2fc2213ca53084e2702365c7190e3a294c35c88af0d96240261ac49d008d30c66e48376983f01e46894c1d8dae24a2600c0f70b012fa61bf8be9174d2ffe267868e92f316944bc4b6b845218d45b58668822304440214be981f20d2a55dc5cd15752cae1f18d0d0d622fa243ec5f50b01194e47c838512190dae47d8385121d01be037865b0cfa194c31a86c506d624bc479887d0cd208ac1118cf709c613ac03d8dbd100a059c07980d314b6041c4ba891d060229d611e838906b921f64bb892f0cfa1b1431a865b12120bec1f1866912ea23cc484838f16550dae32986c50c6a19f4037865b10fa19a4115822319ee138c275807b14ea23bc49588110626059c079871301a60dac0838919060208f408988d7070e0d7253ac65b10fa194c36286350cd208ac03782230cf619f452d8a74975302545ff436b86d62ea25ffc09707323b2a53ac20119ee13ac271807b17fe29d446f87e70602101c189816701e6034c0838113174e0d6a53accf709d6138c53a837f174e0e2442883131bd129d667b84e300f613ac1008bff1802307453a890c94e303fc5384c1d99ee138c03d84eb04023a34392872713e6313c36a86e30bf61aa40518eb5012e2b8c2e2831301e61734069871d020e044c1f28bd9118e39c442f890f12262b74589823918bd300603d8bdf080e10242058db310be207c44b890d10a20c4c0b380f30e260d1406983a70b1616444638b710b8a243c2e68add0e3a244c11c83e5187a317a5ffc91f11c21f944858bed0626059c079823d01a6044c12d804b119121f6037867d10fa2cba5f4c3b90e4a2bc61388af090fb01bc32986c50cf619f432d887c93630f8c17d83b890fb26c4065887c964b0e3c1c988c490fb18d443e88f711c2247c44d88630e2a0d3439187250bf610044928b25119204642ce845305ae3322592c60103660e3c0258c8f0f6126c64d8863510fa262446f859311e926c650e8bbb140218d4431889b11c223dc485823d134e0d7420689b110fb1b5443e49b18e4619cc616867703d218b41ab80b713620cd2329cb2500de19ec33e8be9125e2ffc33e865297ff25c4315893f11e625d44438847117e24741808389047a269c202840313ae280c395835d0db2124c0608dfd011a2b3c1ab87990ece09d40f58203021a0b8c5a34be9964a01bc33d867d0cb6194c5f443b387ca0f9c1d98c3117a5194e1cc830d0e2a2b2431b86390ca634a46f14be997d23b4a5f6c8e10712242a5f4cd5117d23b3c54586eb14e6301440f8897121a1254249840b09de0c244eb8557017a03041b28dc31bba231a32dc65b00292fa64768e4d11bd2c96037867d0cf639b45928b2f91de24142c9892a964b2b2c59280cb1046226c48f88e11252300436b8c050dd61c8c2488527092617ec0d984ef0e2a0bfc2ce89d7020e046405e8dc311912c966a88b25120623d454588dc964b3b3c36b89890b26237a3a8cda315cd1a763a883d88b73368c2e4869d09d62e2c1ec858308020c6c2dc42ad87e60ab41e94afb88023012037c6f700dd2b9e18a8dcc95c7364c2e24a8d927a2a0e49885df1269160e18e858294e3364c2c047c3893a1162247c5c50b8205a426f807a884f173426785c0856305c44d68cdb07aa172c6c9819b0a1217e2130c27107a501be00a867d00de18d404987d704c2372c306863501261f5c6e5816f05620c3c334822b0446171403085cb09c613ac03d8ce70f862012158c63501261f5c6e5816f084e0dc41584427880210845ff42b18cd22174247822c84c3098403786350cfa005415886690456088c30685fb0c6a1f5c049801b002e109c2008b2f02d20fe45064879874e37a2158c63510f2307c354426180de18d43eb80930cfa005413087ad02de0ac418786690456088c2e285cb00c2364c27184eb19ce17e440887c3838629c2158c63501261f5c3d6866902de21744cc82b1045a10641b842b1856208841ec831d10211eb600b8c8884c301bc31a867b0cfa00543d68669040208ac111830f0c6a1f5c04982611b5e1f0c478893d1132246c0b7823d0b962b7427184eb11b201ec04a811714e3066406947ad8f5a01ba44ac31519f91f5e3748d048f8736bc2e6830f00c218d4049863f0e321c7415383dd19e61f0c0b7841914191f0e6c985cd0d0a006c00b8ccd18ea11843ec8037187a2cb42fc8e0109e21b5436087250fd610343a147ad8cf619f400a86350cd2024c42e86a90d5a1b5437484e30e4a10043d6816f17151eb642e814500321c3c0e6ca8d0459051600d88b919c9024e27486e70d4d01be049867b127e19f44b8806f002a05140e645bf882a375a0a2c55f0c5625dc4798975108e22fc2fd85a90c1618344b18dcb05722ac45f185bf123a0e2411e872b140614a424981451bba236c0258add04ba0a743e145bf862a1c5457a841f0c6e18e44028171087230d21b6c5cd1b261c7430d829506d90736479862b129a37cc4bb8887108e22fc2fd83af0c1618344b18dcb15622f8c2ef871d0e32186c1ee86bb039631e40d281cd1b36236c20b83211a8e0e845ff44b987d23162049c06f0bf619ec33e80150c16183425c830f012617ec39186d70bf63acc43d883b12de24e44ae84510af216042c280f70e2618dc31c8800812719ec03785fb012512e625c88ef12da) (ReplayFast.packedGroup 6 0xf543f0c92507ce2f4a2c3c7270802188c54c84a5197e182c30688990b0e241c71b8a9f1b460a2c3588a348b0f18342008bf117be0e6438a830d15c22f8450280550b0e1bfc26247b780de1a0c25280650e4e10043118a990e461b5413087b700ee01e427886c709c6153c70085170e2218f431d85cd0b9608bc58b884f0562032471b87e117bd2c5e31189ef18c21c8c3708c030e3a0ec41ee88ff106203241a447b780de1a0c25280650c4627bc63087230dc61b84393840104c21a1465f896119f2241c71b89a5153e279c358850108c608c43db8daf034a2c5a67cc4011b662fc45ef83990e2a0c346a38c93140a06dc58e88190b8932fe39384010c4631844f78cc9181a300c1d888ff17e232464928c4d97a630be2f48c2e97e335241878baf87aa0f4c0b48d04970f0a5436144c1989a1c9415e82c704b1028610386470ade15a40c08a6e80cb2ebc0378683094a019440b8857111e239447888e90c02180c2ef8cc913422ab435f89810e8613044cf87cf19f101965d786230bf601bc1308683153201941c48393170e028448d8c4711b102866898c0d014202ac0538d28970f17ec4878c4711990286664862318c227bc2fd84a50142130630086030bbe1d0c5e2871d04bf1f3c0bf820d8a8e187a050c913188e2342032cd130c4631844f78685094a130445d894b12c218043018cbf13021d0c567806500d2215410682a10e7a2764326825f04b23244231804f046e08f462a87b70142246c48380d90e2a0c341cc856b06f2184c60844c19aba30346648d130c4631844f784a50982250c300860313021d0c4cf87cf0bca151c38e886582fe187a260cc0d1a26188c63089ef0bf612942d48cbf06161c944f98b870daa05e44898c03033e23fc5708bf109822192570c399061a1c5424f849d1b92053c125486587320c3438a8b6515c23724125863b10c9335638a8bf10b32127c24e811f1d560eb265fcd130c4631844f786010c0632fc66a8ace9abb02ac05388a31a5322ac2ef861e9a2708ec371883c9a17140c3244d05850a01ea664c6bd1a161522630c03f007a19d2601c62317fa30344f7820f19ca19344cf8a590e8e118c3e08c911816300c398430b8c462ab439081b3107a19c401e830a98bf224c1c78c84975f01bc130868311d625a4664894510ee22bc41b8c5f0c421c14630895b1c1a180430189a10e3a15a42b58981054e14045d74c6185721b8c3928401081210344938915061e0fc44c58d55073205bc4c880931d95317e4a28877115e20dc34284a512b63834300860313421c741538c5f0dc6023456789810fe227643608c910a02318262fc877115e20dc6168673047636c462f88d2999325a44a28877115e20dc4808cc90e0a18b43178ce512b638344d08c430e3a15a439883e91b2d33961f58d6a9993251443b88af106e12944ad8e0d16ae18043018c430e3a0fa466486e3159e317466ac9d919213326616867304763172185c52702f10986037868306162594476826112de1c8c3718a29107621ec45984a5181a25745588c89193f178c66a4c8980d6267c3e989810a8e069c30e4a9988b62a6400a4b9f85522e7a1d8c9a10bbe2ac464e8d9b0e390986185806f12ca09845eb868312de17ec47683b119120e241c9891717ea2352644c5fb11da3224476859f01a2245c38a8c451c56166424e85790afe047c02185ef1c79034611e867506be12440684c898e422a4c6448916876317ec1d883890726245c62388d48763251c5568c0d107621ec45985a9076227cc4ae8603197e023410382390f32327a65fc60301b52e1e4d3823d06062e1a1d8cc0d076132460068239093219d25fec46b0d7a19225c3c35f036232421d8c947107621ec4598721197d0c2e130806f0d061b5c18583b10e46223c40b88f1076f1a645c38a5314ce1bac5568c05054613fc0c28cc287632f5c2528c050dd627bc36b883d047a1c8c1db81b30a4e08f411d803d011a2b3c3d989d9082226ec1d8870a9377149c2248498876f225c45d830d073235fa1d8c309076e13bc22389ba861701bc47586d704c22f5c34185a90616322462c430b864212944a2896910ee22bc41b86d717ae1c8c3758df3151630b4602852703d206cc62a8acf0e1627645fe830b076233ac0bc4bfd801612623dbc38f0e861fac36180651b2a0bfc050469799b21a5a130c06f04c2220c45d896912de23c45a589070e4620f411d823d19921baa130c06f17ae1a0c13087b712ca240c4768ce517f933ce3de846c99cb33d435e86bf107621ec45984a519121b844ae8b570d9601ac0d386030fa63572644c72319e619c23dbcc89069a157c5eb84a50b521b5c6728e270d3227bc5298a67138213fc151818501621edc3de87c900d602046904cf3892217ec6224ce58dae22bc43b88eb12021c8c3758df31993301429381b30b261ec2130cbd704c222cc43d883b12ca240c4768947071e33d410786bf0d7a389c43a82bf08c625740a3c5df16ae310c3a587470f221cc413d8146997f1c8c3388c2d0e4a149c0d98c9181b605e25fec8ed12060e3c4b28bd719ea1afc41d887b1166367c48b8cbf07d62a4c20786cb8dc22ff2130cc8917ae1b5c1a680cb0d961a6453386b31cc60f743488315082a0982365c6d7106e23ac4ad8e0d0e46180c6f986cb180932265eb86d70e46)) (q (ReplayFast.packedGroup 6 0x13a459747c38bf62f8414280790f8608641b147c38bf62f8434e8285052a056c3e183f30b051f0e41887fd006e1ed43ec884f0c02180c664855196ae399a06dc0110d0201bc2fd87c31722036c6d744618046177c41840db8c4631844f785fb02b63114146828b056217e427185cb02e21ff401188310ffe1f6442786010c0627345568ccb0412036a158c19902d2172c27484530562213c04a804308c21672158c31d0562154400b4c458bf6056c0cd85f909c61aac35686e70dd21c342e5816f0289066e2e6817702d2066c42483d90b061004388831b062a024c3eb80951c112e4600886810bf61f0c0ad8b911b5d056e31d84eb01261f5c0ad4b9180220bd431180110d0217ec3e183a500920fc45c8828d188a138c51987ff00820114646ce1b139931161f8830f195e01ea5c8c30f16ca0f4c271840115ae1aaa5b2c30f172201ea3e1c99305e229b414280790c461f0a597c63d0fae00623e1cda30f86012253dc04d09fa12da3e1c2b70b06080410c89cd0ffd1a761fb82f1050a089415b40118dee00422dcc30f1a921a72118c9a112bd00460088231067a01bc4b389730b0f17ec4b683678dae109a118c0110b722cbc0378683002216e42c38231002a0d9a130cac3102218ec6e8423187a200542fd80cb125608c46d18261097e1f0a2c3c0110b7201bc00a8683019624ac2c38a7b0f871f0c40889e182e20c7415889e107b618341458016958718f418d8ac294f7037c25f84e31b4516e6008806f002a1a0c5b285b88fa701ac4cf87d31302151c53d4b6587a236cc2cf87c3167a15fc6c980f705e62e1c40845b9802225cc037896711de25242dc892b16ca28a46224c5f8e2a0dd2622cc0d0c46257c5fe88b710fe20fc308872696cb0044037896711de25cc4a4862312be30342dc892b17fa22dc43f883f0c02180c68988719302312c4cf45b9861e0fc42c38bf113160f4c27180d102de0a2c31d80930035161e13084e90dce037c73786ab132632e44f04261882e10643d642318dce153424f8b6481a3037c0b8881080cb2fc457588b710fe20fc36a86e31302267c0bb807b0bf230dc4d68810802301bc341826100ca0f4406880110d621b244c889691b2621c44808d0d0b72249a008c01500de034403282610d060044065892706ce01bc068801104c201940658927002a1a0c1e885fb0b0e1b54392840104622f866c98dae80230344037826100ca256c4b4801510ee22bc41b868307a22f845588a290e4e10045f88927193a2b1c2e685e3122a160430880111c7a0a541174be187a236cc2fd859f167a15fc6c980f705e61f0c1d68b878506393a3e1c63b09d61f0a068c6f701a116e60b483f515ce16e2438cd9314e203fc71940d180de1a0c130806507a2034400a887111e223a45c380cb11c20d9e39186d506cd2e1e4478857102e12945588cc9155a28a46448295135f29c403d487180de1a0c130806507a2034400a8871135d26ee38a8d3e935f032c1e884a518be1c8c39386d5080226bc1b38e371a26188c63089ef13750d9e1e88367167926be47f8925041e0e3c6d18baf06ce0bdc4d7858090e312946d986230d0a27bc6308d1314521c9c2008bf110e222ec4b0892d17be3284186839900221f546a38bab0402072c03d89cb09f62e1a438c7271452332460688711d6626ee6068cc914522ac4644487188022fc44558925158e2f4c48981770732004403d88710552087c4cc883092f32d5c3c346cb8b9a364c38e828507ba28d2068c06f0d06098403280d107a31b1c271854f08fe17bc28b40d184c201942fd80d10d92364c57185f50c462a642c040d1802a01bc341826100ca034447888e90b3e180c300888f10ae205c6648aad1302023456787b313b20f444708c4b133e2dc414a807a87a3188c25283af0b0e1b5441e87250ce210441a8c9bb04bf0d4438540d1802a188c037868304c201942fd85a913de318468983d101a21c843388a9309222f846068cc904be311444b425f8a4e06cc04687b3082218440bc40d18c4631844f7872501a2032c71b8c5f11ee24946068b570c061b2a068c7250daa344c3118c6113de17ec4bc8c030b9a364c14a8c3701a2097c58bc0ab014e187c45540d192f217ec46c859f072603442bf8be101ee30d212fc7250daa27cc2528cc90e3a097c4688393162d097e30189810e86097c4cf4b178bf624941f3899f1302067c0d68e950b3e33521e8c5fb1b46161c36a8725152610045d7831507a233f22c3cda30bf62c5c1b38daf05e60a1461b8e5686cf368c6c9858704620bcc1b34c038b8a29b460085811cb638e25f0c5fb188a246a58bcd49061e2cf42c3cd93050a161c3554ae1802e32322c3c5bd07b111ae30d8619034e1d0c3e7854708d613f4324406580ca01bc34184a50b0e20dc4578877128a25a44ad8e0d1562268438e87231452186415386e309fa32222c3c06500de1a0c2528587102e215c44788e511e223a45588cc913422ab451486bf1911161e0328eb300ca01bc34184a50b0e21ac4a5882b128633245588c0d1a2628a4644498d94522f4c39347b78f9e151a2c3c62300ca01bc1308683094a1c8c36a86e10dc62a6463087b70b0e01dc03c84f10d8e138c2a78e010a2e1c442e685bb15c2258430d8619034e2632570c7270802188c63089ef181a300c38e83b107ba) (q (ReplayFast.packedGroup 6 0x17ec14188b310f620ec6648aad04fe364c57189ad0b82123c0b4816f100201ec26d801905d60914185890319960652185c21b0b0203f402b869a84ff0a0c0b6827e850717ec1b3427f852a22cc43d883b120633245568195876e1804301897882db01e4112830f1d75047606d806f17ae004434085a9023a20dc457887717aa24dc4b28969128a29cc3758c05058e149c24981b303d205e43c687cb0bbe268438e86bb0d720ecc26a8696823b01bc06d8bd700221a040b6811d1086220c45d896f127a252c496819b14e61bac60289cd08d229ac35b8194823b2f5c12a851b023a2f5c28d8bfd06420a0c1db86010c06312c6ad89a1025a22cc43d86bf1ccd05b606d806f17ae0044340825502da210c44188bb12de24f44a5819b14e61bac60289cd08d229ac35b830a82db146c13f811d823a20c42ef893912062934665816c84ff146c5fe83af06420edc6ad85df134204b445989390e3a11a413f8b00876f257441988ab076d20c63598c23149a227c1db4195858e07742938cc3032a328228dc947114620ac1db430b858e077466181e9032b3154757416d8d661af438b88b3107624e44a384690bd228c44cf873f0fa2013428d411d94a61c7449c894712062734234832f0add036e37b80db0bf601bc0b68aa3032a04746c9830b15c5047606d806f032a249c4b4811d0ef724047068abc823b065406d816d154617ec037811d0b8a0c2e2e084e300f6058c0b380930fd90476008806f12d238341d2871d07ba0c2c189811c86172a8c3f6821b06960664522419582da005406d86850bf60044340825504c606544218883127a252c4968623139a066c152830b064215ee17d820913aa1c2c60585030fd61b0a185c94b127a188c4e6819b054a11a449688bb1106210c34285a912c21804301830b17863abc5fd430b8e12155c3bd81dd03be20f439086e3077e0ee43a4817b18d9098e6c98ae30b82138c43e419581b605b455185fb00221a0412a819504c617344cb857b08c218f4049819f0616180462585df0bc621ac451882b11f62ab43a187c399962962185c5a9115620c417d830b1655098e38e8719054e1f0a0cac16d01b617ec0088263032a15ee2e285c102ce36b20cac68106420a0c55185fb04aa20c43008603032a118404985c50b8206fc0da84e31b6618520cac2550d022a8c190883118961c7438c83dd054e1af42bd821b062232da049c63d0126065400c4831926a20cc4a188ab10e620c43118cc908d2076c52689cd0d7e084c3bd87810ae73abc3a54283923e24844cb8b0705061c72131c01101b605b455185fb0b9a15cc38e831307ba047608e84e300f606641318ea0823b0c4c2e580c90239098e13183449547008431d8dc48ae7036c2e6871d00221a04190871905060f9c35e82a707ba15cc30086030af6086c1888ea1148b0c4410d8e0a8af700dc3ec87b51ccd15ce49a8833128622ac439883108d229640ed8c0b0ad10a0e35e891f1242208c44d84690ade09fe0c08d9a832b1ba4755416d802a036c34285fb00de0044340829505e205b441b88af12d2249c4ad86011896065413f8901157a34342f18bac84ff249c43b88af106e01e414a8ddd00ae09fc2e685e31806184456b427f844a295453d8ec51d7a0e946bb419580de249c4b48e0d032a2af4480416d80ea0a5400a80db0bf60044340816d04fe24f44b0892d0c4618043018aa51546241c17d8283109e02d45b3811f06321c542cc859d08a6128c373857b0ae629140694b67925a0bec45d88831086246c5ef8989070a0d645e486e314be19bc4c2898108be31044cf4a45925a05642de88bd0d562ae413883bf08022a745ef42838c7a0a0c61b80930daa1ba4392889908022f7c52287151da92a8e03c8225154639f44274aa58c7613ac22c8aa515712a8e112807906223aea13fc5fb01b605b400a827f02e717140b980c90b0105ce2e28a6d00ea01e40b986ef1cb509fe06d816d052a00442e6827f0f871c7438c86bd0f8618043018551157a0f9c449881b10b6399a2a8c8230aa11f0e4928abd11fd154647b88631136154213fc5cd044a295455185cd05e21f0c31d84eb16f505b603a829501b617ec008868104aa264c0b68843110622ec49e894b12c224b431189cd0c02180c2e285c102b222f4229859d0b2e1c542d3891b17be049418089891a6e0dec1df8bc90e16077c6a0877a82db0044340899314da01d413f8caf0b8a170445e816d08a636746228b6684ff0bc431e8283186e29ec04986d50dd20f7400c871d132e26243808a45048e2eda0cac99314da00441788079044a32e42e2816d16ce09fc0ca4cb98f8611841fd8a7a8f87089452a8a7b0f8532be04a8d70988b09fc354870d0b3929ee10c8283056d27564218883127a252c483862308d227342b482090aae15543988c0b13aa1fbc39e856f0d86038c53d4b2f8c7613ac43047c38082011434d40db8bf601bc008868101b61ac43648be10562066c4b442b18d621c642e68dae833724f4583894a81b717ec037801102b6036c4b4819b17c21f0c2e689ad0b8a170459787ec833701bc06d896900221a042fd815b1c1a1c741ee87c31b5e066c146828b0fda0ac40b885f909c6172a0cdc19b0b0617e43f68b9189c6037a3e1c079050a1c741ee83630b0608643f640db80221f0c06d4b2f82de) (ReplayFast.packedGroup 6 0x1b5c60e88b306162572008c0d100ca0044340806f1a1e01bc06d8bd70e461c9c51486d50dae1b8c20088b310f620ec49c895d06da21643a1819f081e069c48b861d062a1c541cf814f0a822924130823704920114509807103ee20a44d4436d8d7e192c0b1c2a30e35036e5a5872281a3036c068892b002201944b9806f12ce257c340893b0c4628a445b887f107e058c3934261862e2ad20b1c72f0615034606d80d100ca1c8c39386d508022784561826110221b244c884eb1b26337206dc0d100ca01bc008868101b620dc4578877126e25a44ad8ab10e461c9c5148be308a21b542008163124e2b1c5e9891507ca1c6c35882a5002a0e7c4938b450766234c4808391139d058e03780db12d201940088681126e03444ad872708021c8c36a8877115e20dc2288ac313c20edc3f640db81b601940b180d100220db4759872708021c8c36a86850c4627bc6308a2915320ecc1d88907125a25845ef82fb073e2d1446c839114be36545e984670a8a34e432443b19452188c63089ef1d661c8c39382cb0802095466483b1061623dc66588590aa21e0c20781a7121618741cf8b4511920e4425643b1924a0ec447f43b39bc2160407f8e231322138c6018db3037618521b6cd930d9200546c986c90e461b5461b85f10e4e0b2c200862313de31845148aa506da2f7c427839f029d0db66c982950b9a3acc664836d0fc21c721b3c7151a75036e068806501b6188c54c819b0e461c9c36a840115862784427419b89d62a940b485f10b91036e06d816301a2019403780110d021c8c39386d508020ecc0cd8366876f18ec2758a6d170a20a21b3c7270802278439186d507662b0c165862313de33241b385790b420edc36384e30dfe145a1dbcccb1586368c5d783150b02376c1f085c909d6333c42843b39b261b24365436798c23acc47f87fd06da13ac66e8aa481b70344008868100de065406d8d9300ee1b1c2718d09033616ac28b8de103b21bc43558e6f079218520cdc015182e33744c840db832a036a0b1c06500221a0449e81630d02247c44f8867104e201c5148727126a312c30885e31939058e0088681127a0344032816311f224d46648ccb16ae209c44f893510ce28a439186e31911058e340830f032a364c06d86c709c6005406f8d650af21ffc31d872881b7364c5f88b6500f60f3c53885b900290346032806f00221a0412a80db01a2058c4b4877b124d058e342862302c6210c441893d1296066c4968907139a0a942bd41638d0a0d9c514816310d6228c415892111f60ec617d83e319922af4403872719422f4c3c6818302fa0cdc1048eb682c7188c5148469139a00ac6648a4d13ba318439386bf02c6313447b4367904e219c44f891f126223e4664880719ca2632158c5290a3e2faa068c0d112d21c8c39386d508022b0c4f087ed0c7613ac43086a70d5e0a2c41482b081a31a1434082550c4603444218883117624f44a5819b120e11a44e682110412275428186c30fd61fc4605857281a3188c34089ef155a31845148eb301a20124664862308d2273452682a502c60ec447f40d181a224c20b1cce504122964605870b023b0cac2b640db8d0a019403780110d02036c08e8883117625a449e894b033624b43118a29139a0a943938ca10faa258460486c2823b01940378011023a0c843408837115e21dc49b894512b630241d8411d81b60c840328623023a28a466489ef18c21c9c759816312862484185c8070c21058e3938cc90c46293435f83b119210476311832100ca00443408931113e219c413893517fa0ec206dc06f00221a0406d893d129625a40cd8623139a0a9445d888310861a140328a290e461b8c4b08c090d861fac3f887430e96069c5cb40db80ca01bc06d8321106e22bc43b89450e4e10045f884f10762256a06dc01101b60124311830f139a08041f88cb681b7004403286811262227c4338623155a28a4068ca8d08d624d2032c06f01b6259c4b9858701b625cc2fd801100ca0c2c48280d1125604746c98ae314da1704271807b02c6059c40880930d62343208ec29512be24ac45b887f107e3aa42f1811c81a317ec5f086c905e2056c068430b80ca17ec008868100de0c2c6c98a6d0b82392c27189ae8617036c00885fb00ca0a5c495897300de259c14a895f193e22dc43f883f02390a5e0ca8be080cb036c032892b129225cc0088681127601bc4b388b710fe20fc4af862317fa2c1c35f811c80cb036c4a4897300221a0449d806f12ce22dc43f883f00ca24144af862317fa177c3118ccb050711a445640d187e6034213fc56f0ad20394537406581b625240088681127601bc4b3884100221a0406d893b00de259c4a489730c462ff458386bf00c90656364869c823b18043018c4b0c22306a068c2850b0629ec40840658bf6056c4af86010c06019427180d10b95036e03780110d0209542d480db17ae0474457887717aa24dc4b2896914e61bac60282c70a4e07a424981b3159e1e343e589e314c60794121840719b21aec14c871a823b036c0378bd700221a0412a85a9023a220c45d896f127a2d2c53986eb180a0b1c29381e9092606cc567878d0f96278c53181e50486101c66c86b7052e192a08ec11d01b601bc0088bd715321a040ca82831252201c459887b107624a46648aad076e18043018870832b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec50b486b8e1a37da420c7151b9d20c638a8d8e905b0c346aa48298c7a2bf2413c3111b81204604f8c5089e713cc6904805836a3b1a3fec30f18251fc60da8ca88fc3113c416406d856a01b23eac3ab11191e2e36d824114051e0e05c8eb68cbb047c32e477b8e5208a4399c26f04d60ba412947298446347a37fc5110cc1040e100834a81470b5c05186ac819303240c581028de723cc5ec88de8de30bdc38489b506891b2e6b489628d470ff40cc83d08d3b0b64129469b9baa25aa34bc311155d1846234893e88a3005c228424b861a372412543cb879624822decbd512d50e061c08904856f089c15b45bb874e0d122dcc22b0cd116ae1148e968b07063403d457b89fe342a2b9c623120115464c985c483870e945b541b98372070c0aa451b874a086c1a54517874a3952247c2ef0875122e61283e319c50fde1fb85aa88cf0e3c43a44518032006c3f643cd8b760f321aac67506aa1c2a213c57512dd0fee31d84eb09150f463878344876b044c021431f9c461602131c8f707222322112c2d303ea094a0ffc7090ad506ee22d864e8337089403d41938b4637740c984751d01064e6ee84ad1bce383a0c8c2451ba5056e392834f1079051e1c2873281630a340ff40a18322064c1a2406f8e1e2c7c7404011816217ec037801112d6188c4ba8847117e25dc0508681127e258c54c8263129a051c4978ab102b624241f182fb157a332c533870b0b9a21643b5878b121216a4305860d1b960ae40cd837f1ca60e4420d8b4511b5066e17d83e3139e0ccc1048c9b017a3adc75c89b082b70bd44b58623074a0ed46ee85810c16183402b80ff0376056c5c6864b0e3608041ee8265011e18520adc58101fe26440ad414792d6188c4bb893f12c6098c4a6814712120ebc49f896b12ee188c4b1872f0bf6211c45f85a90c1618346e582b9082e066c5c689711c3e332c325845f10b208243c587c90a35066e0cd86e913c22b0c40241478c460e941da830f00c635fc6008bab0436051c4b842638bbe11a44e6871d0ade08041ee80d5065e37e44844173817a03a20adc5811802183407f8172828f2a9440240a1802225dc037896b0c461a0c0a3892f0142119c0ad40a192c624bc4a685df01421c720a3c06f0d0600444798977016225ac3118963028e098c4848e1519ea0f443588da3002a066c305860d091d098e4b58623061e0fc42de815b95322cf20a3c3af016201bc008896b0c4625d44a685df1532294c4b8815b12120e3c0a3415b861e0fc45ac815b02d205c44c88173954a024c402415b861e0fc45ac8a0d082e182c6e540b180de00444b5862312ee056c4978427153202c44848d0d157a1ac45c685cd02e6098a058c06f002225ac31180b10d022a64213815b12ee0e941da858101fe0c7c6bf89710a2e0fec131431f8e1e0c7c2e2845308a10ed61d286230b9a17c46c98a5307f622244b88aa51b7902c600884270abe056c497897700de25ac311868311e6032c2528467153230342c080ff01620f446d985168163258c4bb8c4b108e22fc5c689711c3e1c6c38c85e30e8e1eec058846d0d2a110c1da870a8a2f26442a844ad8b4a3562233c06f0022032c341897712d6188c2e685f11b260bcc1fd8a9914a61c644b886b1154a119c5c3880488cf03dc2cf857e884f00440ad892f12ee01bc4b58623129a258c2ef8abd0e3a24241ee80a10d020e942dc40a192c62534625896b0c462ff442388bf07ca29643df8719110e1a0c47984a50142386423182d106c708e46168a130a521262168cc0b1bca266a141c4911425056e008806f12d6188c2b9890902b60a0c70a86810b82133c49f896b12ee25c44108b8d075e188c42388bf12c6387c233864b0412109c5ab86950db6295a141c9ad0a2e29b46d1880504331b1c5c8415b802225dc03785cd050625346c985ef095a0fcc364828502b6160c1b1857b100a086416883d885071734008897714aa1734008857312120ebc4bb806f12d6188c4ba89631532294c4b881471ca6105457384bf031e05c45528e46828f25ac529862317fa24244438847117e332c141893f0d0223cc70b820f08c60afc0a34573875e00444bb806f12d6188c42388bf06420c3c1f885730b7a145c5c6897112c61c6c32582a31c3e294c27f85e51a3516f631185cd0be2364c54c8a5312e2066c4c882850af60f622b9c3f106420ebc008897700de25ac3118847117e25342b98517171a25c45fe864b14a6299c15185e91a3515ce008894d12ee258c4c985728b7324fc5ce89cc8ae700442e6806f12d6294c4b8862317fa0c842dc8681127e2c1c35f857319d516e6037801112d623cc60685cd14a625c43118bfd06421c742b9c3af108e22fc68d81771322056c0bb807b0a122e442b945ab8502087c6da458786362db22bdc5bd02e239a44024573946620122a8c5c109c61714536801518061bcc3518581180217d472788048a3709dc34886950db2135228bc9ad14da2014146831b097e0f640df81691322024a256cb8d0e31123e0498dcb100a0a2c2c1446b86360f6216ac2d507a9114645e859c879f006c66643b7982a1c2a1d9c01d02050ec63c687cb029f336453140db8e2a0e7c068c261029e00d2032c64d0a021b0a008c0d100ca01bc687806501a2036c037806501a200445eb8a29199227bc63087230e4e) (ReplayFast.packedGroup 6 0x381265cc2f91a562d5c3ec87b5006e008c23089a10e3a1ac41f486a7178a1b545f74b6996d2372c2008c338e1e006c00c80170e4e17ec56b4b698e1e0bdc00b8019003630941e78dcb006a31d444c8b571a562d9c5cc83cf0032006c00b8047006e22e42fd87230e4e28fc165846116052aa61e78dcb0036006400b80370b5217f4504860f0e461004165803518ea0be46958aa9109e17f42e98b57160730f40fd861a95530be46958a090bfa1c8c16580190036005c02387d90f6a00dc45c8b030baa008c2cb859f0ffe18142e8874314b22264253c5d3094d22962d18b68901f006c00c8017008201c4136826906fe0e941cf83ab0402309463a88a51731170e00c801b002e011c45c857d0b86203c1d68579155231d42fd84850e1e372c5638a790fca20046d187230e4e1b542008b6b0bea0f523f8c3f107a61c3400d80170daa1b5c40087f11c062eba3f8c98b07e205d43f880770316185427683c318662e7a4d4c01b0032005c39385fb0e2a2b5a3f3c71504950a5e00c801b002e2ab437087d90f6a00dc59682970bc617944c0899f0d7e265438d4297965a006400d80170fce31043ec87b5006e294c38c871d187a200415386bd155a26044d4899f0bf617f45ab8c4b0fba309414b87e49883005c00c801b00461184234871d0ad215bc1ee80d50aca08041978df91849263e5f18ab110b22f143f1874290db005c00c801b0fb21ed401b802308c21c9c596840d1562268438e8c3d1c0d20b64a685df12ed1ef61868cd68d1303842b5458b87ba34d2286c70907220cca22ec47d0b0201b433440bb8aa634d438c8569054e06042808a590e7201ac3b087bd0fe6117405d80e7065214342c5870a8177002c05d8d1888bb154c2b4850108d21174360850d01ce02ec05c870b0d1220b2286c5690a02310c286899a818f21b4063898e986b1c0448d4ba39746246a5c6cb8d12ed2d8e4a889570d66254a57ec93d08d225a2444c88900f52986530891c947308ac03d49cf892612544c145d58baa273a399c8b112ae25842e7894a8b1733c431886c08a1b331c17e86330d81066e0568afc808b168c02241918e221162089c3ab00a63104136404582260eac029815316d203bc0ea8045033606442cb849d0759066e02281131b7d011602980450d022ec2022c11316d2075402983ab02a603bc0c88c3500a60eac0898b6903aa06440a980ef0a1a066c02241918436064400c404580a60eac089815301de03f40228d5f0d021dec448419b8042006c40780b30c1e00443998deb033514361d580f905d3075c5b141138d02045c2d18a390a1a044c24f88b88227168c286858b05d21f5410d8113093a163c56b4a398b460eac02980fd01f204ec51c8e89197212742644a398042086c3948a390032127c4484cb99d1211cc6d9807b05de023c136843b06de094a047c09f01360ba4136808f087514361d5805316c6132c26481d70a1a32de6d98ddf00f532ce2d18b628b17162c1d58caf88660f422c5c3ab00a605342c58b6295d30e4417f8ae899531a6410488210c4a294c533857b064e0fac38587470ab617aa64ec201014618843264c918aa625620d2c90b1a1a23d20d1c1a503460d6a644c4f304ee1a52308c94d0c2225aa609cc1312913216115866298f3057475b4c6d8d721aec3a348018036005c00c880098a31c3400a4b67802e2d9a626c15d03be0ef2622c399061a2b32620c7d503da094a61fc15d077930de1548290983708a41d48342982b11a42b64c13927611a44b349879286261c4ad4c09910a089c03d4c038a9a1c0a600c5a519652fee1d18053155d19464498c85111d0bae175865097e30bbc1344beb944225a25a4c67f1b5523166ed8b4911892fa60a484c4976f089c1334b6987562da25d4c22319a513fe27f84f90c312e764b7862512d12e5e5b58be0945b1154516866097233ae41de4b5385de2d4a53fc54114fd2e1e07e834a85e30bc413782b30e052e164b4890719ea23c2576c1d515d92dde4b689670d6625ca5b6c63518fd263e4c7886c93ab026c04a831d07b727541ed4b6b850a1b243544b678036006456b41f7813e02740fb85c096cb240417c891484670acc1194b2b965619845acc50b00f526f617c89bc9657199c1598660963f03241a44b119976249a564c63715912c06071833695fb0b6c3574787907621ec459878695c720dc43b88af0f0d2b5e02380430b392ad61c18a96955f0bac124826c954b30fc4b447db8c721f6a16ac2d507b12a8e35989029533048445c44278e3a1c6c21386b31c192a36119873294f7270c330489d862a107c44e4a1982322862538c3050e610866187863d051a29c46ff86e7003205bc1ec82191a9129c6374828b1bfd29be3678b1094af0b4c1334a458c6a0c3c11180b0946701d41158884942f352403d8169131927861878d491a960d1411580f900f5005633480150cc5275666d8290939f073c30d49c98e4e1c8c20086d515851f7e31a87de8fff005c00d80190ffd26d631a86c51c8926be17782270fa91d1607285e10ad51b7e36f874492f30ff44bc482d8aa636da1fcc3f9105926b65e78c9c8fa72f3c3e949a9979e31e2125c39904951136054844c931b0c3c4e4497980ea2dda456cbe91775223604c8ba8906b15dc41a487d8c5637ca1e3c62f078d21d60b48eb490e3)) (q (ReplayFast.packedGroup 6 0x1f643da803700e21c9439389f30dc608ec1c4823d1cf60d7c0e18707101a0d540d8843f0e7615a43f485d7052d01c600c801b002e22e4038828f0f5a372c01a8ae1021628a439186e30036006400b87d9006e103c4c0823d0712011c4ec87670082008c3da82bd0cea34dc1d6870918aa15541ae8499021a012c56e825d040611321d6c03515c2006400d8017004608f433a87b5006e1c2c406843f08c215a215ec0230f6a00dc38287070c5e18b41ae8731016e11842b5410b808e006400d80170082008c3d6803515c2372c3ec87b5006e1c840d98c2d021608ec1c4823d03862a4c1e287070c5a1cec1ae87310fd202dc699856b052f177c304423b8036006400b88b900e20a3a085c7ad006a2b846e58c2d0802011c3dd80190036005c02080230f6a00dc45c80711a2608ec206867310a21c14316888d0b7e1cc46128b99164a03746218c8f0ada179c025846e808f006400d80170082008c3d6803515c2372c3ec87b5006e22e4038810b184a0e3c672824b075e011c14b872303660eb411d840d057a19cc42882590e0a16fc1058b990e8e179c52843ad8f5e2b3c208823d07890a5e6e580190036005c085824b008e1f6401b88b900e21b843718acf081e0a3e42887150289092e612803515c2006c00c8017051d042e0238dcb006a2b8400d8019002e1f6401b8401111a31d411e840d081e0f1456740479b96006c00c80170fb200dc392872713e61b8c5678603079d01063d6803515c2372c00d8019002e1f643da803704960e2411e83c500821c1c17c8301060a0c0c5498c250fca1b8c7418b99008e1cc4567840f02160d7a023c01b002e0064125804106021f9417c8c25006a2b8411e8dcb0e0e19d454982f7008e22e424987ff13a2167c3f88b95075901063d6803515c2372c125823d078a0e24020801b0032005c3ec87b5006e1c2c73d8d2b0c4618bc316840d08a22b3c14b8730878b28a437085270ced0a5e01a8ae10f5a372c00d8017003239ec20387e5080208f41c4835d008e22e40848b99147e168438785c3075a0f34307424b8036006400b88510e2a006c00b801910a200d457088b900e2092c6128145051f164c3f24145882a22541be4041806a2b843828145051e010422486750e2a08f463a428f8e1200d457087ad01821c5453a8c7480830514387870d0f5a372c01a8ae100822004384801b0032005c3ec87b5006e0a3c3918a290e4e1b5437184010e2a31d41c48d2b158e2b3c3f2873113461fc413883c718490a3e3d6803515c2372c00d8019002e070c38a885083871c243828a930e4239ea0a6ca05019505163d68dcb006a2b8402088010032006c00b80470fb21ed401b88b913a228fc56b87ff173217ec1e7860f00960e4c391872700221b5437184011686263c14a8c0d08a22d6c31a86c500f61aa4389866310ea0a3c1e28a0d045901066e5803515c2006400d8017008e22e45458a7910a217ec38a89d1028900d6020801b0032005c0a6842f0fca2c9c3f683210ffa0fc40e183cf1b96226401a8c75074a1c9c43684011756076430a40418036006400b814d079e372c1d2804100e217f414b442f879e372c00b801b0032053401a8c75074a0104038840714120a5e3ee801113e1070e1e78dcb002e006c00c814d113200d463a83a504aa010402287ff085e1f944c484071c9a0a5c5048c33100211443ee81c30cb61dea217c14d008a1ffc00b801b003222645938e8318821fb20a6c7ad0036006400b8c25029a0e1401a8850829b30941e78dcb0036006400b87d90f6a00dc55487dd006a31d417c814d1a4e10bc3f2848b07e6368c1ee889909e20cc44de871b16ae008c35882a514b219b440086df0e4a1c8c20686010e8519b66c984e317c217242fd83c90e461b54355448b8036005c00c8dcb184a2aa401a8c75029a10bc3f287dd091619b44008dcb0e4a372c39184010022006c00c80170bf62d9c38783d3050a0bd45f0880f004519b6612814d0916006c00b80191b962aa401a8c75085e1f943ee804100e21a143928723080217ec5b3870f07a6004414882a917e1122e6e5848b0dae2002245c3cf1b9600d463a82f916a2006c00b8019155210bc3f287dd1a4e1f6402087b5006e01c424584010e420bd400888990dc209a44078b570e860804011833107d2296442c84f119921ffc5d784510e221b14513448b8daa0d6c08483591a4e006c00c80170fb21ed401b872713e617ec5b3870d096236645cb8022885f0be4693801b0032005c3ec803713122f642038a5f17722d444f989810eda1e340d48c05047e0efc1bd829904f10536612803518ea0be400b80190036010445c80711732122c1d583dd06620ccc10080d504ca10bc0a640359b96006c00c8017006a10044d4448b8032006c00b884f17320f3c6e58c250032006c00b80470fb200dc45c848b08021c9439389f3135217ec3018c750b2e0be41ac8bc90b4219b469b80228917372c612801b0032005c3ec8037006a31d417c8d2b151a1f942458a9b1312101c19980b91a5d2a365b48b990756006c00c8017008201c41e98a8d05220bbc15482649537006c00c80170fca122c1bd4a8d8032006c00b803518ea2da45cc83ab184a2aa43ee8dcb00820f4c5d7828509e2138c54d863500222a3254dc285079e006c00c801719722f8438985fb1536) (q (ReplayFast.packedGroup 6 0x21641d6483b8b3e377459e857f16e2015404a807b093a20ea50ac8270769281e31b80ee93ff18a4183c3070e1526ce38882f7136527f60bf8181027127c6078857e93db008431e84ec91031c541cf80b306ee2d9c20e8b990b3920ee28784c48443088403d453781fa1eb2276c6a90d5a14dc27647fd812a0d123d6c45d045627b42bf834508fa0c4a22ec34708ba0d2a3c1c0e900121e0a22ec71108ba0c4a3bdcdc313fa2b72368c63913e11a7e23e8668892b199c33586390c6e270c36883f502ca1ff2080cd8b02023ab221ac5db0e8d10be46780e312810ec62f2871c86a3127421742c98cea0b2433841e996ee1a7c0f4852b086a2a341a88ae116762ebc5c685bd155a180c55485e516ae312c38e8aa3178e06047418c39168507a634f8435151a2f5c1a88ae1167631845d786730ce212545c683b1155a180c39286b30d7e2aa441d88b316ae312c0f487b115461df459a8e83139a2d0a34fc35116762f5c5c68a0706a22b8459d8ab1171a0ec45eb8c6113fe2d2421a8a8d06a22b8459d83b10e4e2cb4200883b17460c5464a443597ae0d445708b3b18c227fc3588be10d662fc45c6877b0e462ac439386d516922e54200883b034e1a7c5d183150c3a2e3c2a080110f5a1c0c1e9871505e60bb421a888105211dee1a88ae116762f845c68aad0d662fc44598bd718c227fc35885fd0c062d8c5a480110bca073c625871d0c3e06042a08a150daa1c0c17a877b1536290250acc610ce21c942558a150f612fc65eb8a0717192f861a88ae116762e341d8c9650d7622bc5eb89ff175e281c5ea8a730dd629e46028ad1058e124c66181e918960ec20a9c0f102a52f4624e847518012a3e2d1805317f62a3c0ea8bf31762005a1a8cb8d094a2b845eb89ff175e31845488bd112ca22bc35d8a7914e630143758603058e330c39d8c4b0f8e0d443d84bd195c22e3454884a513fe2ebc35986bf116608340d389a90bca05fc38e420d955a2a445e8860313521d0c2f287cf04192f465588c6b0c392d562ed8b54972b2ebc5968b94978f24a43598926975f1af435c8964973314e429985c0972b01c4554483b8d661af443d88b310760c2c4944b698132145c0cc85f896cf1834305801696b7175c05d4633860618ca139c27314c52b865ad895a95532aa44b286bf0f0d2aa635d86b315c52a6e5708aa90ef62ddc1c48ba3061a2a6c1bf8ad9820a357c68b81ed15b12d6e359895c96931acc35f88b313512b86554877b15c22a8a5a1c9470d66251259dc9390d6624da554c8f11552241c570c38f16ed2aa64788aa917460e245bb441d8836107400b4ad7861a30c255ac7151b920412554ca9b12de04142008c0517192a6e5548a8d15361dea551caa312012aa647888d915370e4c5bb4a8d91aa1acc4694a7585e601ea537ca6f037a0072537c0cd037a05d251fc70d17a128a651486e11a051cf623487050c9a293410782110412302c39e8a590a0613f42b784b701c601324dfc3e9137e1c6a50cc1a703a528361c282f91a55281e37089e885130a2408f4645869a24ac1c2838b17da23dc02288c88acf19142b347bd8f7a16ac39489f18c6e025245cc2091172331a4eac57b178126f62378b3b0a8d26a66648e66931f069c0e8497d8c06069c30d469f8c061a7a05dc0bb1a6522e63828709076d06b60d681b31ce9149e2cf8c7e82bf010c0af80d2828b0d340a24317862e286218cc16b13a9092e18a8526820b0c3412540f7862e041204ac0f7012905960b2809482bf057c04a416b82d6025208fc11f012903b6076809481e303c404a40ef81de02520b8c1710129041618c8094816b02d404a401f803e04120bac01f02e9007600e8174913323c456e893c912b087413282670cfe015a446c05312f9222618e806090eb0354699486d85160b7a42cc82d12c521462ef8a5081a31c54068416782ce0252427c72901e60d12101c4eb08fa080a18ec31b0639158638287190ac21922407c70d0e220de40fc802e901b03f474c480183da093a3ffcc5712c51ff61ec82d505211fc616c82508fdb16f462c47e9802e045420e8bc68fcf08e45fc47e591ce154c47243cb87962532069c0d30129046e54588e68087046c02147dd992225323ecc3d505aa0af23dac67b14dd1ebe3d780cb11c11ebe46e839111862eec1bf83668f5b10c4381477b91da1acc475466d862219b2189c31106260252079c0f3012919b6187831319ee113c04a431d863a0252075c137027202dc075465b8dce1ba400b4609861e0f622e1c6a90a6e1ab22dfc39f1415149e20f8d2c89ff05fc0fd40f581ea02520ecc2f91569028605081d888d70a34235448b8dc61024392446192262b1c492445189062d22217c47509850f3e33186610456121403d43cd856608ba1d6c71912ed0d7e611883686ab1c3c1a1431f88320f4a15ec419002d025e46d838b1239025604a809681330e945d58db31111025e04c8097002d0a5e47a8ab711b90a3e391897484970e74649423b940e2f62101cd93063d042e01d803d0e3e217a038c72305961c9a023c5130af101062bc857d0a2617d201bc5e700471ae438c401b866a0cc40c082a71a45006627f8568802f005c00d8019109e372c01a8ae10f5a006c00c801700461f941258ec10fce2142011c0470032006c00b804100461eb401a8ae11b96) (ReplayFast.packedGroup 6 0xf8c38e8043136228dc0ef85ad000d0016002804307c61c7401a80151362077c2c98d0d07c61c742818043054a00ac233874710fe0bec3c78835000e1c2a00ac043005634341f1871d0a060a942338015000a00d439c87a30ec2049417d84070b261e3c1cb83330e16158c0b940358bca257a002c01507c60bec38e85cd000a1794672817d030e0eec1bf840102b22d144a140059a1a0f8c38e850300860a94015846705f61ce43a3874b0ee21dfc3c8808504aa1e3c385800501ae001c00481df07720ef4205815c800f010c68682a507c61c74281846700561d2c3c887470efe1ce43b882fb042a299c75b80c302ba021c0d58b94800b0014041800710e608544f58a6718f100561f18035010a095400a818313d621cc06b418387c61c74399855f010a0954686850300860a94015846705f6233c4a78391169e32d439c874703061dc43bf8a67066d005601a808505ea0f8c38e85cd1a1a1ac402182010b5200440d6863f0cd6116c14d8203002a31dc23e84850cc6015c31c826904de21c46f7842d04a6059c1698e728407021412a8d0d07c61c742818043054a00ac23382fb128623341018b57072232d463687390efe1dc419bc215162631320d6c5a9006a0f8c38e8d0d008607a434281ad1c1a191c101829b8bbe28c4468420387c623341c88cb5030506b668681e90d0a16a401a808504aa0f8c38e850300860a94015846705f6157c0d68ddb0666061c39c874b0f1e1d843c8870b0f0602f40c141ad9a1a1ac41f1871d0b9a07a41fd808500220bd40218201073e03dc1338247023e22020c1cd0d07c61c742818043054a00ac23382fb07222d3c39c874b0bd62eb43b8879104123adc589815c806b34341f1871d0a06173402182a50d6200ac100846705f62ecc4af85a9002231945ab89490e961e442c988ef0f1e0bd4385818312320e7c137826700ae091c63b896716ee082453383fb1d6e02d401a4183808600ac68683e30e3a140c15284670e721dc419083af06f6030c0ae81ad158d0056362801481af010c68682a507c61c74281802b08ce20d421a40af819a1672021c2fb01ae119c1f1871d1a1a140c19b8029015e18fc0c18b6305f60f8c19b871d03063434555829b19460ef40d580b90086175c580815d0ede1e842c88975080e080a2c8c2fb07c61c746868ca300862c042ef86bb0d622aac190838f0f5e056446885df0abe10042e6873312ba0fec07b883082b30e14489404385f60f8c19b8d0d05360ef405c8159194606ac06b80af0e3a060c35880d515560c84021838f070a0e4438587af01d218843ad876b02ba16a44f589130e6619f43318661043a11f407b80d302222342021c2fb07c60cdc686829b077a02e4651871d03062aac4ba8949080e010c074875d0f3e080e2c983968087343435880af0d7625b431a8ad305f6328c4ba8407123210241f1833705360ef405c81590356035c06a8aab06fe119c092838d00ae23bc438867d043a1984557847d0e1618bc31680f71306034c28c8043002d035e05782fb07c60cdc38e81830b9a343435880d51556119c1d78563017a035c14a86bb0536328c1de81ab02b216b40ae876f0ebe03a41c88383071a25b44a48955123223bc31a8203002a03dc38985c5043a164406940d7817a158c0c185cd0a060354014837f0e721d84074812507220e0c1c68949123223bc17a867d0b0211f4242848301ee015c1378227043a01ec5d98167023e034a057c2fb07c60cdc38e81831a1a140c35880291556119c0f48685015e158c05e80d701d20e441c1838d12ce24644778ccb0e961e4401a8eb7001a2fdc2d48bb2806b1ce43b885cd02b216b40ae8955033e0fec6748093006a047c05940d787c61c74686850308ce0bec3ad87610ed61ce4665829b194625ac1de840b0b5a0572057c2fb07c60cdc38e81831a1a140c0148aab08ce1c2c057839101ae21fc4b38cf10f8502be17d870b1a1a07a434283e3066e1c740c185030052119c321887712d62eb414d8ca3077a02e4317862d0e6a1cdc3b887610f2202bc69a80e88c870f8c38e81831a1a140c014846705f6332c66387390e961dc43b087910f063adc2eb8642802b18d400a464399ca0f8c38e8d0d05f6158c06e870b02ba06ac32140af8812102c0578c3e8c8726c451b8643015d20d61f1871d0bb63434281846705f620d45c74b95993626c25c7c78f0e152d8e4eb8bac930721fc41f898290e319f417a839f04dd20d62d6855b03be21c23c7c2a51b8e2d8a321c08702b9119e45b83e305f62e5406a83330722222c1c2889700be016c03f808100ba01f441a8ae3066e0824100837f08ce223c5c788a31096202c686871d14ce1ac40f486430b9a1c2c17a8b99114e16b42ad878f1d6d2e661fd801101e2091c1334b95971e228c1f1871d0b9a15f42c0845b0b3e277241acb8f11460f8c17d83af1732229c686871d0d6217340088835172a160241ac0d5066e080400a866b0c6a20d25ccc3e313d622aa5cac45b090627725c7cabd0bbe22aa5b1c643193111162218444817725344bb85d7117e211c44380ba96930c346af8d1719252d0e5bc80949677116c45a4a07940e19822bbc91d071223ca2b8c5770ae21eb2194c32903fd07de4c981f6935705bc4d54b3586261c4a570c10906b92aa62d1801109992a8e1868e2c951b)))) (q (q (ReplayFast.packedGroup 6 0x2a442b818b0216219c01d82010456029c0d6847709020c4c03d884f06fe096a0d6c887007e1f7c375887a814f001442d810b10ce00fc6d984310d9e153c3da87030c4229f201dc10b10ce001442d80a70075062e00a863f1106221c439803d100619ec008886710de17f42e98a7315621c6438e85d1054e2eb201dc00510b6042c433818b08ee12041898e2f0686217c1bf803a8317199c33587110c7218dc4e180f30691042e443803d007200fc259867908b61f7c43d40a984520e9417a867d0e5209bc13380a91bf63af40d6869d00ae052430a40a9874a19f411482f504de1ca46d983fd0d9e221433586371bc612040778056814f36cc3678b5e807700f401d8d8918c10016443887f014e0e1442f837f0722214c1b38863000a220a053c03d007e284c43b8883000a218c33c810b062a21ec38a8060810301843ef847d01ed01fe509887680fb18e431b89f080bf0c0c538405d924224b469a892280b70a34142816b02c2138403d4043901208cc35440358bce2f02013c015004e30640284015916e005411b805d00be01f403f808100b600d43c38a73117d00d601a8015046e09a444b804311362bbc45f404380ba017c03e807f0102016c0538ae3006a005411b883d0daa09a411288970152223c02184010d3a0d6441482f907ea224c304818b0a35010e45d805d00be01f403f808100b6029c5718035002a08dc41e86d504d22b0c129809b013e089444b829b07ba368c1f8871d0d8e224c2e686ab00860be43f088a7177a34d4451429b80ba017c03e807f0102016c0538ae3002a08dc41e86d504d2188c11283d707a628d438882f7063a1ac436389910d921abc385844f0bea21242b08581114502ae16d8112814f22ac45f80a9111e005411b8269112e00d4040807f00fa017c053805b015601745e785fb0bfa229c30f85cd15de226c59385c50536224c0b785c113860be402183590f0e1c84501429b82d21712052c59f09062dc200ac8ab058a227c05280ab002a124425a4015858a2f3c2fd80ab014e187c2e6801513ba116c14d83fb11450a6e01a80a5014e16542d0829b0b010b1645d80a9111e0ab44458035014a029c5088015014e02ac455861d0c3e17ec2ef82c511450ab617a8424835b19fc11483430e2228ec1894015917e0ab444d81ad113e005445188ab19560fee2ef88ba802b02a44478269112e101c34083010e1e020403f807d00be016c02e859f077a2b8c31182f50e1622ec00a8989180a224c36a88b301321b1c58a41ad917e09a444b8407006a26245dc866f03590ab6156840107f510961d5884c855b0ab41fdc8ab11761c345e785fb195622fc2e985df180a1c9445388a311661b545cb43bd8cfe36021cbc16500f50ab645f870f014e02ac455861d195617ec2fe87210b9a229c00885c502d217041cb82ad16b10e5e2e085c502d205bc38680a9111e0e5c4578c511656089c7284397899e020403f807d00be016c02e8043117627043c342698e2a02a4447839f04d2224c01a80a5014e22ec233889b14160d9c64342d38a721072134c0a9111e0294040807f00fa017c02d80ab00ba0e6c1868269008a227c25b845b072e2b8c16988a319be03f42c083dd0b9a1c7445d43978152223c13488ab04523af440683dd114633ac45d4269806a222c05380a50152223c1cb8269115d0e5e4458321069a00d4052807d014e016c1cb889f05a604e409b80eb016e33440874397911600d405280a7094a04e409b80b700fa017404080a9111e041c190834d1096202c38a810f13ee1d943b482370efa316c3e28a130932003421f82130c990b4e05280ab08d212da134cd630b5504c61cd867f0f7900d645d803511260e1444b8391111622ac1bf8eb318a6228c1b385df157a226a01ac0a9111e0dfc098888b0716225c45d830d1156020403f807d00be029c02d80ab00ba2c5c2e685d30bbe229c45180110f7a2b8c6bf88b30c3a17ec01a4131915602a444780451176029c05589dd0c3e116c2ef8ddd114502a645b80a90726222c1c48897071e224c1bf88bf04aa1c546af8119046e203c45d8a7304d222ca054c8bf05a61b5c45986d50152029445d825d047a225c11b82550e2a04c41cc88930ca2001c362863511360c5420a8ac313461a9c420837d023e0a2c273801682630e5c44580a9014a22ec12e823d112e08dc6278201014e0eec44d800711260c341ba8379020e04c406a842487770c546d043978152029445d825d047a225c11b83a11abe0d9c449800711350b4e45f8725080202a4052825d047a225c11b8715072e228c6ec888b0152029445b825d047a225c11b80a705a604dc071810711260c341be43978152029445f825d047a225c38a87230bf61c94200823704aa029c5fa888b026e041c1be8315061a032c44d429b81aa0a6a19bc4750af10b4e05280a7072604e214dc139111509a64558eb3195617ec2e685d3114e29b459a420388ea15fa0d6c0a5015612d20c3c97716962faa0c1c58108b632720acc6351909035e1868d52810f147430d404389d2010c3eb801681070e9403140438c7618f40b887110d4a138c6d183d8806b29b42e0831309c60262003c321019600d412a8005008600ac23383e305f6258c4f58d0d0e3a0a9428187390f1e1dc43858015000e00240ef8b90806b00146258962802b) (ReplayFast.packedGroup 6 0xe9c01f83550696029c2d1859b027a024c05dc3130685024e23984c50a0a06441a1403f814e01e402283a7012608bc01f83130405024e10080a7032600441d38311044607bc0f980bb0276024c2c68712812717ec2d1812502860524049854f17d105262a784c28287116c28985070d5a2f5c70f864d1a1d04ee18885ba819b075408b815081770c441d3834503e607bc111831103b6008405380770022064c03f803b008a0e9c09280bb003a0f64066829b09220a1a066c5a3024a0f3414d84910b2e04f44488d470d8e3a3a05dc5a3024a045c18f81f10b2d029e00885a3074e029c09d81ad017607543078bb1028605241e8859a817706b409d80110b460e9c05d81510b3603e4387835500f60abc154821f08760c0c0e3817503ee183a05dc1ad0276004405381930be6168c02283a7022e183c5d885310a7a04f4261834b043201ec05d819d0e5211dc0664219874e0d2c1578d750e0507de1ec8e8a835b04ec00880a70326168c1d3806f050e165c08b8345068621e407c813d04020aa4159822b055e29bc264843b07b2116c5258423141e2f5c70f864d162104ee00880a70b4601fc01d8045074e124424e849f03ee08640eb807b027616641e881ad06a904ee09d83b5043e0d2a10cc3a7024a0c0c394829b0432045c00b841705da10ea10cc1510b3203e471d835483ef0e9c307858f03aa071c0a8843b01f229d205dc789045d029e05381d7017601ea0f8c491053502ee179867b0076064c00881d50b4601fc02283a7024a1bdc21586ef01760a1c2fd860f0a6a07c415486ab17ae07dc5918d5083ef0c0456387dd0e1507c61a583550276166a05dc6ef0cf6124424f829b002e0fdc13e824f05bd029e2d183a7014e127424f84bd060605540ab811701f2005c03d82e5043e10ec37b81f0814f00440c985a300fe00ec02283a7014e01bc2cb8595020e0d141a188790e1a03e415482b3055e29bc21d83d908021bbc1ad86a906023542053c3a7024a17ec049cd4708021c9c05d8958802300442d18219058a36cc13483fb00fe00ec1d38093060607dc00b80a705ee1c3c2cd810705da2b1421d40a7874e08641628db30b4609a41fd8093060607dc00b80a703260c5c2fd82ed0876100416e83b91b7201ea1dcc07513262cbc53485c91582115c60f872707710c5e1fd8db3074e0d1443c8da70aa107de2d181930c1601bc0fb88788127168c10c82c51b6609a41fd819300fe00ec02283a7024a00840ed83110e521234261831701260f321fdc1170c1a165a049c6f901250f366a880bf07732e3454643179356029c2a6801684d3168c03f803b008a0e9c0928491093a004418983030e520a6c4d58268858b0864162430381de0b361da8150858b01e42d183a70022153c16283f1061e26ac053826916ce130c2888e50858b153c00885a300fe00ec02283a7024a0b140a882cd0986124424e8a1505350b3603b88bd0a0e14442e442c58a9e00442d18125058a0a6c24884c30a0e144471142c580f201dc4e187b509020834335429b802a00145c0829b060226245638407017e34ac295800917910a6e4938ab711c102fe00a800506022624563840717b2341c695852b1792023406080bf0f221c2c1bd83bf05321a3210cc07f008a0e9c0eb81d50022086414d8491093a127c189801705da0b140a480ef0e522e04166854f1552144c0498703104a3542166cdb300f6087c1a142c5893a0c4c1d3843306890a6e00882190b460e9c14d854f0996050c0a48caf0b350a6e0eb85a303260e9c6d985f900f60a6c1a583d1043e166c0a188bd076a2e94264429b8b46052409d84c90b361c345198a4b1c450a1e2d1806f0b2e04ec1a2421983aa09a41438b67002e153410c4287861e0fc41d3841705aa2c8c13e828b050e285c1a281710a9e05245448dea84d30c3c1f8849d093e005c20b82d516460a1c0b842198b46165c0088143099508360f980ef0c6e08ba101c0ef0689062e002807115622c0a0bdc02119ed042e1dc83bf02f606a2053c41716460b3421d407f80fe17342568c3480ff0014489891b103e1c741ee807f061e242c1f385a3014e01ba03fc3a71236011446f8e0f186a244c0028015121e207c0928b5b1222247461e871d13421ac40088202807700ec1c4807f074e042c707818b12220e24489891d0022243c092891b186a268438e8c3d0d62080e1a280d50ade116c28082030e52281a101c015000a0a9c40f84a5122a344c10681a709fd06b610f80ee831700ec1c4807f1c1e243c1d3891b159a34ca085c19300760e2448d83dd186a1c7203fc00500760e2401e8045061e2fb440f807f12261c042d1806f1896029e2fd89ad123901fe01d8389123500f618985a500fd00ee2d180450076237c4798045007901fe07e8202807b0c3c4708ac70bf601ba01dc04511e200f403f8193008a23ac47281250c46029c4798a290076001400a88eb11e6205c38e8719054e1ac40f480930432067c47083e71351029e00a800511ca205c5ad88e6807b00f41d3834501de0354022807f007a064c1d3834304022e7c1e688eb0c46192c47480a713322a6a053c8e511ce1f945ee407f807a0e9c1a18345044608ac0778879007f18dc3da403d8326011447883dd11ca1c7401dc5df11d100e638a83a3062d001601e803f00fe001442d803d0072)) (q (ReplayFast.packedGroup 6 0xf74081864108d225645568a2912fa1b2443284bc820715a42b780d502061592098c11512aa04c4488838b119e117407e8951036a1ac40f481bb0e3a0f7472c83a90e2219b46ee41bb8b9a37820dac0fd0e321c6c2e683dd0ca208040dd8580826306d408a858f12a204c4499894f06fe0c34311872f069a0954190882f024a3a0c66f839512460f743d18c4b0e361afc0c841b586fe04542c78951061a25643b2892307e210541b4898b036a0282098c11512aa0114467838b12220c34098895112b21d9449183f1082a0f543b5cb1d06d11d964a7882f1896201c3a5cb1305d3188c51484bc822b1d2c47e40918b4a0ba404881d502291d6e325832d0e351d2e4aa8391119e0e14488837f06ce12c6003892288df060422743278cfe2db20f1c4fd0291077e003892319ca157c193832f08de179c258873f0eea077c4dd88ce83bf20bc4aa8ce502a21eec0ba8781065e0c9c0ef856d088a078a0efc0071246157c18181df0e2a239c02887a70b7d11be003892319ca157c41787190ad615bc67d87150aaa140469f8151119e1eec0ef846e885f244400389230abe1d2c38b87151a7e10bc0ff83348eb318bc10c474b8abe22c438e429b85f226fc4aa895905f2341c5068ce50abe20bc3a5823f0eb207dc2588c4305351d664ac8a91129d1d2e417895512b20be46838a0d19ca1c7c1e2855f03e207dc0d6814309621da438c8c430a022bdc08640b1863602c2228c63908a11a564be8c3d098517ce20884c30f6631ec3bc898e8b5b25f40c541a58d62270c38c8b21034a03ec0eb85cd19c224422b3cdf50ca914962d689b28a1f188c50982c90be50a1e55886190e321c7414384fd085514362d2850e89e727144a444b1896217642eb882b029112c641789410bce05220f1c0e3072215ac2f485e710a215b4193870b0ace078c23782151486320c6e141df905e25044aa80e30e9625441c887050e1215542ab850d169e0cd41f4875908ca077c258867d11cd077e100882f08b61194335815100d61ac436282190f9a254c0ef86910d2a149427947599282038c399856e8e9711a42b68c390bd213223a4c393168d1d1e2ad8de28e87295475e473d811a1e6237dc6fb08751cde261820b047a1cda39dc22718ed008e2f180228e73240c07188d4803f007c1da42db8a0215a2127c24f04a21fc416d8ac28e6f113412e4735959216ea2d8c5fd0e4e01c454885b10356130a398c3e705c91bfe2fe8ac68ddf05ac1ea46df92961ccc57f46c98eb207c43db45ab8b5600ba346c1ed049919be3cd80c681cb1b3c37f40dd81ba039427f465583e21472328c3a7170d191e2508b1885d303ec174454b8e0e0bf417f864d001e33ca287c48300fa2b4a1d1c38f181d0ba61d582e884d7094c11286e90d5106f6171815582ea1e620a9c1b5037a0552048c0530746024400b824904d601ec23f84cd0a1e15e208ac1151119024602983a30a9601ec048847504d6091c088815284d709ac157826c8a9711fc2a584cc8c87179402f41cd90ba0732036c6370c72270c32a80f502ca160403683d48beb0c3c68a45f383e6278c12145eb870e269a2e8c5391a9916ee07b811f005d166e2cd84d68b731f240a143a98752377a2dbc0950af916b623e831c8b371f2c0fb445d81fa0ea4114845c8aa312142a845938c6a1a9a2c8c0fd073a16843d6458f8cfa0e6c3de4589947238ba2b1c0ff0da216e403d41c581f60672067c1c5019d156e31b863901dd1546367866a8417082c1f488148a7b086c041453192da240c1c289168a4320f44b543198fb6222418c451d8d761ae40a14381977623bc1c089188a270ed42cc4507844632f2282c25b04ba0a7422644ff8406050a277c469139a1924152846680bf07c40a14005800a017a00ac0151305132e00a8bac8993001400a873c898b001400a8b5a8583001400a82c08987001400a87b0897b005400289a8896300540028b72895b001400a89ce891b001400a8cec88e700540028ca88037005400d4467802a3ac222bc01518d90b4600282d086170054002830a889f005468d444d800a113221ac0050fa505e600a800502f109fe00a800504fd10ce00a80051bf910c60028015168110b60028015096110ae00a8d9a884b00546cc4423802a00145df43fb800a00542db43f7800a156a062c005002a03121e6c005002a14821dcc01519850d6e0028c5486af00146054317802a00146244311800a00546504303800a00542c442e5802a00145e942dd802a17aa162c005002a2f120fdc00503f50a6e002801518b90a1e00289ac84fb001400a8bc8801f00140074269800a0d5a10cc0050e61080e002899a83ef001400a898083e7001400a8ace83e300540028742838f001400a873a835b001400a8748811b001400a808c8323005439c4175802a1d2a035c01500d5054600a8746829300544cf4143802a296209dc01509dd02ee00a80050dbd02de00a8984814f0fc418f40938d3225a44a58b9d15fa193203fc0df0a1227b202ece9b125500fe34084c2807707a438c4011832601fc01d8045094a004401f83dd1b660fc4278805d0c7e0014399871d12ae210c4a58961125a1d3c2a9830113f61c2c2b480930c5e02dc5e6405d87ba1ccc38e805d12ae252c4b4830115bd024e38e835d047a23c201fc3a7007e024c24e80ba8127) (q (ReplayFast.packedGroup 6 0x1804301807f1282040c00288fd105e2d5c38c871d0d620fa425e895102d6244417c811503ee06b40f8877d02921ddc28e84fd0a02254c31a8ad3126612dc6c2898f184e04bc09583350e3e077410a416b80fe25044a789590b9a02bc301800511fa2d5c300882f0e3a0fa425e895107ba17ec1d78415062a2fd438a806112a60b8447383690b7e06dc40c40af92b20ebc00288fd129e02bc393816180e21a52057c959015e046e2078726815f253c4178ab10e321c7454880710c320fa40f181f680ff253c00288fd0206177c38c871d07d20a6c03f81df122101fe081800511fa0a6c2174025821210b2002c0af07e20ebc4ab8103004a244408d89530642253c4178959165a2a4408a81f103ee07cc0da801d1d06233c03f86d50dce196c332829f13162c740b58615087a239c1348005047a2b8203fc11b12a60074057807f0e1a05845b581bb13221b1407f81da83770fc438686a70d52139c02d8095131610a41e841b592ae253c4a087331342018c38e4115881a288a031c2a70f4a1f3c3f583ed00ce06040bf80630d8102be0128911129e248c4ac8b2d1522045203fc0251222046c4a9894f12b22cb4548811512460c3c1f8807f0cb60c7c35087f680ff25644ab80251222253c5968a91022a248c0b083f10236254c0da86350c7618f405781bb050a076c04a89410e6601fc38e41db87e20c3c1a48345074a08ba0ddc6090d5605944c840af8c7a18ec35285350a6602bc30441b58fee248a0b0c3f10236254c14f84bf0bea262c145805b115205ac0b0863b157104564ab8955004a24444a7882f18963b0422e811480ff253c4d082a7061e20bc3fb80610c4225445fe8aad097a07c40c0817f0f9e018e2b78469010d00964ac834d004a1c541cc89570376100420a841b124601fc4a880a900c606d43468a4e8377255c4a78a91069a009438a8399105e04140dd892318962c4c22e89510152018c527868d1282027c1678d4306cd058e35d8162837b1aec631411b92b20c840de895703b602a408d41db929e2cb40118685105e254401d8a670d3217941518143089e10c44c441bd804a08dc5398958822b04544a8402592221c544ac821d080206f44888959129e1c5410e840107320eec6af87270bf6248c589841d061a0de4012895700fe254408a863507321c5412a80630b2a1a5c2d3811f08ee191a012c519119e244424884a1093e047c49981db003a250434b8951004a143a10ec399061a0dd20c6c2cb055d007600e84010c7a253c4178959031a0a344ab8725139227cc36a860310521aa40bb86b10d8a1c6c4a889950979063600e840112b2248c23a895112ae01fe4a7882f0e4e180c3008c4b08b900764a7882f003a25444ab8959152201fc47e818d1246201c5898c4b0979063614685f480ff253c548882f1996001c5ab8923097a180c4e4401d8c7a00844aa847512460c6c14684bf06e20f740c6801d16fe0ea404d807f00f20cfc58588fd0402087434688151082244223ac95912ae255431e800711fa088c36287630cd2239c2428ec11c5e244222ec80709790cfe6a484850cd20cfc2c043b18cfe1cea19bc3370b6d0ea668284ec872f2f646938109016d0dce17c8d0685c321f43158a291516301453c81b309850af639282af85860aba02dc28b050a016c00b84dd10220e5a15dc28b050a25540cf8a0d002e244426e8811072e1d42157c6910d2618c427a85230b72135214fc4170579096e150844c843f1af40a441bd980a254a064c0c915cd06ee50283f914de262a0dac1b50e0a357c38a8119020a08dc20089590e4e17ec4bd41b580c625040dd81b500c61cca0ddc0631282350c4a741b5988a15aa031c063119e16440dd4063929e0e641868bab11ce0abc4998063040206f46d9858900f6035c4a88b9f0566087c06a81b5012906f64aa8103129e239c15789330096018c100825b027225645d082bb024a0e6441784f1037a0a7c38e85cd090a0c342c080d50e2a1dea14fc2e106420f7414f8367089e052428c8b1303ed06f627882bb040220bc4a889cb054206f209cc9fd0761018e025895502060e64186882f0686018c7328e2f07ba248c06a84f10e361c746e181390d62041c30b8613184e256422d87270e4610043f18a3f061619a44a842af87320c3415783431c5e0f741b942af855e035c1ee8db306e71c7423f8b74855f0e6418682af03da256462f8401083a1c9c2fd871516dd0abe19f809508ea0abc115883a855f11d4100812512a208bc34c82af12a618ec1b3849b16310d9e1cc830d083a10ec05081b701361a341b941b592aa0e64081804b15ba1a6411b89530c7604d40838373083a139c356413193b616da08ac0a911cd040e1bf89550262239c1c98389119e24441b381b512a20454098895511ce0e4c1c48911037625041bf8733129e350c08187190c82118c35e86bf119e20bc4918c4b02860b440ed8b488377233c07e880d1d2207b46af41b592aa04c44738393119e253c08a81b507ba36cc675894101fa121440e41b5822a255409888e7071224441868393119e0dfc1a18223169104c608a837f12aa04c44a08733036a254411481bb12220e2c46787470e3a1c641ee86b11bf62cec33441bb822a06d44a8822902621ccc3a141b582621ccc38c86bd0d7e253c09889410e6604541bf882f0e3a) (ReplayFast.packedGroup 6 0xcf2309c00712e51836329892a8bd7015c136457189b612ca279c04b070e0972204c40d03e10f6e2f588d6879f0e1c5ed439d8706235a1bbc0071255005600a89748623277c75f8bf484eb0e7439485348297048428a40158c1a259c0a583cf0ae213cc4b68949002a2c9c482895f12e609d448c8315082a0e7c38a8377113a098420f8121023e18241ed801709ca05a425084b31142116213ac6b90d7620fc6728149180a2a44596840d03ed0056495814b079e13cc4b68c7d1292257c4eb85570aaa29e460286010c0618ac2048311002a1f2c13a8a6289e713cc4b645718ae224ac4b6860d1da6105418a8a730e2a259c11b865d06f915c6477896d1da218344b380cb07320c3438a89b906790f3e0a5860d12ce25b43588613125615c41e7867d11de032c5458a5b123115c64b9867f11de032c76887110ae20aa21e7c64712e619fc47780cb06260f3c5d5837f17b60e6448c467f8152194e00389048c2718344b3896d18fa194c33f861311dd1a2614f81cc8cff1ac433e8647063a19640b8866d8e4630142fd84010b820f542dd8da28cb318e458246138c5629cc54986128ca72ccc4af46478c6e11f43304613846e246420a8af5062a1c5420f837c83c719f4114876303c619aa0a5c96d0296184c495805d12ea0bec4828afb0209184e323891905f22414306861312cd191e4dd814a8c8304bc04a414b8c1a259c0a5805d12320be44828613964e23bc4b68a8b12e9163e2fe8286829718344b386b102960e6430985710d2e02a419e45718732163c2b8863197520cf2309c2f7073202a4154860f8d2e0cf638a873485530e645d58589090a16043688a5a829725cc306896712be25b448282fb125625d4154814b0ba6177c4a4831f1b4a17020a5c2a9120a0bec495897511ae1c24306896712be25b40a58a5112920c7c2e085fb06790c7e1f0858108fa05c431c8af48577133c25942a9920a25cc46b87090c1a259c4af896d055221444a442a98b9a241417d892b05ee257c358814b050310542dd85b91b461d4403d83d305520a040978170829725d417f82fd12e61aec384883f0bfa052c15d85ae82972d544b9409b8136052c18f460d8c7e2dda305c4310e49182627584e3002d17de2f08688838312cc0e080048be30fdc0a845ef81b212322d2c5a511b1172e31586d913d117264bf85228b8f18ec22c42d986420e44131800711b10a0e6af82d90209024e3428092807b167c01e405b8506016a088c637022116a62d485f68b8b16a430740058b9200122e0c5c5000905c60b8800482cf059c00244e589ca00122ddc5ef000916e62f8800482d305a4002416f82de001226fc4df000913ae306800489d313a400244e38c16001226dc4db00091256275800486c7138c002400d801a0d8a049c63f01250dce1c2837286171f7c24a406f993e0c2a01ec03d00dd16de2d486de8b570f94398406d8e2201b22d2c89912e50e861d087e88b2319f460444f989f226f22adc3931481151e38a85ba81bb00a406e415f81ee057a29ac39d169114ce3408a8e891b00b424644678056119a20dc41b1529044618981108a4718ec32340a7861e029a1a8c59f06a114561cc8ad68a1b1c4433644ff8cfe26ba27ac3a5196d0566366815884c7098c49544ed8ca624ea269ce9d12cd0dae1b5894889a32fb449544bb9ca625d225bc7af11dd12ce2e080048963171c002449b8b96001223ac50d090616945b889c2885f167429784bb0945107e31b8639023d0ed648d87010e3103b61da80ec86eb0dd41cc839f01950536059841b02990fb648385d311fd0ea611f8665142614a437243798b4203ec5da433f876a167219dc31d0ddd016e354805b0d4d03b607680d286371b940e387fa81c30a2c20f82ea819f15a42b580e1091901be189806f093a033c4e841ef86762d0a0a5c1ef186d02860a580a0859f0ed443540478a2a011a165c5150a121aaa058c63d01610aee26984d109fd00be1868379143600ba157c1491add0a6e52e8150850718f459f41e594e6090c0f2800d14c509fe2ce8237050509f64f98301017e002413e41e38da2196443441df8b3e2792088c6390e1a156c088839d0b5506ee3828cfe836b09e4085400f801e1d52097c6370d3d040e17f8218815f02ec3914005800a255a026c6730cee18b424c401d8c4627341078469003a01341c88c6914be132200ec623139a08241088a4d08d212dc25984fd092609fc06e85e1099215b2002c00511fa12c4081800511fa253c417895916ae2a4400e8951193e332c25e81490c062cb40d387d10e4e244420081af062a18742a387151a7e233c09b84ab0096284c57988e6803b25644a78a91075e04bc301801d12220c5438a806112a63014539807f858e130a00ec94f12b204bc301807f128202bc34589331522001447e8b57075e040c4aa882f022a07dc0da8725080206ec473867d003a254c01184b90291007600e86350d8a1f7c23e8485063a0ea40b282aa837707dc11e820b0e6e19dc0a484ab0096178c0dbc1fb0c3d06d600288fd05f2255436a87210dae39ec4a988e70c6a1b1417a867d02d71a9c2968702825f01fc4a080af0d1624cc4ac894f1522001447e8b57020620bc53c872300e22f8c4a986d5003a18d43628af50d521a9c48882bb05f207dc4df8148815f25644a785cd015e))))) (q (q (q (ReplayFast.packedGroup 6 0x7261898da901290636388863d0c761ff20adc3430e220c4c33481c108ee39e209ec05b131502de0b482f1105205c2047c0b703e62c3c3b3810c808f056c1bf8381011e011c09e82cd12e612ec482883f031a257c0e481d50cfa134c5488c9f16ae045459681f719960522178c4950c761a9a177ca210cca12442498203016a12544bf85c6851f25cc41f8b550bfa327c54884a7165a01c402f41d585ea0bbc38140f18cfa03c20e4c95f12e61b5432d86e7000e075408b892b053e0bc40e4816f0bfa0a3a178c5fb051d0bbe17a852d0dea1aac11282670b262022166c15b120a0b34495800702b625ca166c15b12e612ec0ad80150a6224140238381059a259c33e895f059a259c5908a790bf61c642e685df04662522166c62b0eb504f61c082f502b62414023808f06fe1a0405582ad12be044c3ea8703044a091434e86910a9e25cc00f8d91059a0054590800712560f5c0b88bd102790b3651a8376803f1a0427f847500f6075c00f42c78cca19cc338824109590ade33284ad0ced0ad6306897285670bbc1f98285056d06e618e82aa81e3191c32c80f10599056e0c683851212056c2988a2b0566280a0adc381031a0e1448481b9011e23fc02381250d0a056c269867d0c6a241c2088a91165a0454151836b0c8e1f7c32c80f1090a16442dc8aa08547071c3f981f10bbe268415380630d82312c0fd8d8482b71a140c68385121206e447f881b02b60dac4838cc90bbe26845568a91165a1afc0f8814303170f9c031415b831a0e1448481b9011e23fc40d8047024a241c2088cc9155a2a4459681f10546062c36a815a85670d3c39242a38e32272c2f282a30589062e47f881b024a1c5c35f818b028617ec0bb83e70b4223dc41481ed0e1a18ec28941ed8d4e2dac1b1807a837306341c2881b121207b40dc84d311fe1b8c370890719921c6c38e8b2d0d7e190a137c71b0e3a2cb435f85e5097906e61c0867d011e06e4023864707021964078818d070a241c38e85cd154108ce32386590cb907b60c68385120e06341c2890911fe262447b881b008e023c092871b0e3a1c943918b2d0a0617341f685e5081a17ec30081f1058a147435f85c10a62134c0b7865b0c6a016a0dcc18d070a241c1b5818d070a33ac47f41a58e4629fc30c4047831a011c1c288ff008e0e040c683851212023c483881b0372134c1bf82f5032e13b4358812504aa104438c871b193e26842e685e506d6055c22d845f034a264429886990546119c0a880090e9a18ca0d2c0fb0b01055e324864f0c520a8c233413d93420daa023c1b909a620e41bf8381011e06e40c6890505ea134c4b986b10976011c09e8991108a1d6a09ec07703ae0694393404783720dfc1c0808f05ea065c60986f70df21bb425d895f08b617ec2fe804708a6055c4c885b90965011e2d0859716e2011c698807b027a0bc20cbc0530d0235ec159826e82af25cc0dc8845120a134c358875a811f0634462839d1209007e2d18053114a07b40ab8017003e065c04741ed822e22920e2c1d515da045c15a8583039106e635889c30d9e1b140dc895f031a0e1447f41b9897614c40bb838105ea06340dc83850716241c40d8a2500461c6c532878b165a0a6416241b986fe24141c188d703ae30140d2c401080e10ec6d1892a831b24740f681a50702063433e82f503721b54381852d0dae164c29841b992320e040c688c506fe071457581b8838b1c9448c88c503aa07b42768913123623d41c881c5002e0ae40038b570be6180c39141c5834a07b427689191226246c47a839115a2001c5ab8723036617cc1638a730ce614c431086e709d21a9a0dcc2f508760f7448d88f5000e1c7448585cd0e02368c2428be6834b244c48c818d118a1ac448d81a50769063648e8919118a0dfc0dc838105ea244c47a83910466246c003890b08221a4c21d83c908321c040c6832d02d20712349c91911ea0e444628913123610440ea81d7065a196c0c6803a882317f42e985ac865b134c48c81ed09da244c47a891b065a0e445ab8c9f103e332c0a48775131e31ec3528693150d0cb647a86b113221c6c298832d0d310636489891b0ba6134c64f881f11ea332c5ab81430f56001c36a865b0e4a1c8c2988ba30366063420846a589a624640f684ed0372244c47a82331236001c485839116ae327c40f8ccb02921dd44c78c7b0d2629e42988a35050a0a2c03d86a18c121a7e1b184b28d27207c30184bc8467134c0f684ed122623d440f85cd0792072c63d861b0c0608cc48d43c989a60dfc0dc838105ea244c47a881f0876100448d89f312fa08ce6658b57097906e6269891312360f7447a8a670a62001c38e871b121617342e986b11b460d8c002816f0792196c3554153822e07540dc815309d6072200fcab3003d07b648c88c50702014c1bf82f50d020ab413781ed04661a7c4e181d70d261a7437d4693923223141c0823306fe1a7c4e181d70d251a7e27f80ab0d020ab402982f504de07b4381854f00f61a740eb843b0d27065c65942338702246446280ab06fe1a04156805305ea09bc0f688f509a6364440482330d2502ae156868105ea02aa349c2ad00a60bd4340826f03da080434e891b139607a451a800712151a4634082f5013e044a33fc16900090e3e190838f096d19760b885c0860f0c1c16846538446) (ReplayFast.packedGroup 6 0x140400d82f9123602e402985d10ea216ec1c140539086140400d82ff0e1217f450483fb0882014c2a541978316004e1f380128317201c3118a29199212f41728030826b275c5a785f080cb188c42181c703e61fcc081870b1b2a0fdc10480651395047615f891d14c20be411e89a7152606bc1988259195a1b6422640b992de2a7c35a89e71086061c21f80b90a95014e49688430172014c00d4113880e08ec39340dd92d21c6c1f487190bca178c41b83cd015e02ec15e8ae28173210c17c810312361e5c4dd88d900962e841508c80816f012c4fe40ab9642174c35881a480e70cec00b405380ce140428184f70c9a355c38286290c4e2cc42da876f01720862015c04b005500d6145816e805705240a887750ebe2864075401d8aa613b200cc01d008e00644b9894912be177c4828967005624ec01a88d713763aa201ac35312e500ae00c8975003a011c4af8949120a00d4299802a806b011c1bf890511ae0e3447780530c2600d2029c9730bbe00ea00ec01912be252400e893b12e6177c4828967160e2a042aa80dd00e5007600c801d129100ae4dd808512550076252897312be177c4828967005623bc34082f5003a246405b88d70156065c02982ad0756044c3ea87031af6091434e8d910a822d7424740b792ce257c071813500e725cc4af85df0e3a0fa4672896700e617ba00ec01d1209013e3b58ae6803b25cc4b3895f005623bc1cf85df0e3a00741f1803592562bd420a863b01a100ae31185df181a083c1db870905fa0bfc672848d0ad1007611889728033006447d894b000e24842ee8019128a250c0278931129a252c47d8ccb16ae20ac64f81490f2a05440038921009223941e08c810982351402582c5020625f41988717153d006600c8047003a25a4480839111a6001c4dd8926803b0064023804f023a00741c88ce5000e27d401485df03fe3404264891f1376232a014c58311a1007600c804f008e0474311893d072223644b08843154a26ec1048323125a00743854019809e00a441b89691c1a256c480893718ca249c672803b0e3a1c6434283dd07d21ac4265896b08ca36144be8c3d003215bc05b80e315ce07ec1b989148053013c08e802b08d200a401a897712c2188c556843b0e12132425d85e112f90476483881b11fe242447c85df134211a44be86bf0e3a15bc61e81810979013e027811d11f6252c1c78049000e248208ec04f008e0474480838f072214cc469411d809e011c0c5838f072204740dd853311b506ee027804703160e3c1c881bb0bbe07fc29988130c4625f467285c70e1608242b28ccb155a2a4418b41ff8bbe0c940ff41bb8a66234208ec53311b1013e08e8943128a12944a6894b11f62d5c64f882b199605243ca81510e82001c490804911ca0f042608c81009e2a4425e8603086904760c5811d106e25a4706895b18ca249c672871d00761c641ee83e90d0a1ac426584fd12d614046c28b3712fa30f42b780b701c62b9c0fd8115122904760c584a5005700ac01acccb023a280401a85ce823b1c1c384811c8057210c4bb89610c4622e4556802b09761c2c6ca8603034e25f41ab84fb0bc2050a015c97712c22a4438482fb05f200ac496891b0d0a26ec2b688d8806b1c143148627006a06ea015c7090e0e00a408e8961005625ba0c5c90711fe268448385df121230f438e89010d7e1acc4be881b155a12f40f8818a81bb1afc35e88b901b9065e17a83ab032d17be2ab848d0add047645c870b1996339408e45dd80920e3a2e8c169132202da2e7c8b90b8d15b61c888b90c46038c421870b13aa15b417f8463020609a43f787850f82331450982c903ce33d454282a70d85171e6658ce517fa050c1ab811d0e1507863268549054a078222fc45f0989168e4bb896b11e629dc4b8459b929a2a2c4874593951625b2015c74500550f3630086dd0e4508465eb87ec803b00741ad873e83b324fc603894c826b038c52885dd0bc215b40ec8211079a009c08481348b0726ec49245318722325a296c429176d14ae141868d1abd023e180862309161c2c69b8555011d144e203827d131105be304836b0b8205bc00b44ff924e2484526891e889712cc2e08453089500f6387803c896f2c9425b41a38bfe068c30d44ed93f61d6438541bb81ba06ec19a44d98bee17ba038c5cf003317f42a9897d003215a42d780710c0a11042cd431b8a560c6a269c3dd05a912ee3118a9111721c2c1ad81f6895b17ec30185c115ca17342b54207801a081c4e640198bba0062195ce7b11d900ae01588210c4a22e4195427f84fe0a0c304432b86ae1c2c17f848d0ada0cac66044478aae15540a180c50f7e0d5c4e6800c84bf109412f427f8e2a357c08c827e805729ac2234029805a00a40158d571035117e001881a823b0bfc246811d0c99111e410814280ff06cc03f4307860e050a0f3c1e7048510ee385811d139910661078c2a879306cc0bc410385fa040a1dac63515e90abe157861c873b002c22383fa870b18ec27086a687070d8c00280b7816e05bc32d4381982e358435641e183c2119a1bbc0051842170204ec09d0ba10c9e2cf8c73064e173400a871912e50b4e5fa8b4505a6277a1b5c4e909650d3e010809f09b20a42118c1e904610cb63a78960859b2514396864a84cb18d431e8d8283ab0994133868100ad)) (q (ReplayFast.packedGroup 6 0x17aa074c67d0b3e1a2c05280e913860f8c1d88925125e01ec02185ba81c3006c03080e0820719f42bf8b711386329454e866080c30c5420a839f0cfa1c544dd80d1113a098403086470252270c1fa8369163a0f5a074cabf18e503861a682f50cfa001c492892f152201fc49486350d8a1f7c32c8647090a289c2c880f502be196c0b5407f980a29e403f8a7281bb105455340bb88622fbc0f840ab965a02ec39187250c021022044c3150e2a16fc20d8a988037006c033c967003225d44af897300ce00544b68c7d1642188c52985cd14f217ec5ff84b280cf257c4828973056a009c59089730d62257c2e989750e3a0f741478919082a0c544dd8ae70e2a12fc1e98b1d05160da4126837d1082047c32d85c9002d009e01385d1053e138c03340658d7e087a029c9691642256a013c2770ba2368c5c583d5050a0c7403d84950b72001200dc01b004e256a021c5fd0155009e00d896912d6240441b8b57004e2c842538b33099613f459b4027803625ac4b48a911202001c4938019106e019413b85d100a6368c235891516ca010c08a8d2b0c4218b431781f704d202d411d802680cb25a44b585bd12ca07a4391860301b9014e13b85d10ea1010e00d8969120200642af891516ca010c1f4871b054a2052021c9690e162a4408a8d2b035a31bc0fb877d0eba2d5c57185e30e3213f40218215145e02f4074855d089218646c281270ce1010e0e186188037006400d80650086258c64f8b57000e24bc311836d13ea0384044810311e604cc48e84150e2a0c540298a4912e208dc36d883c82672d4412085208207188c10782be8113188c385836d16ae327c03587cd02ea1fe43d9879102a21eec0a180070abe02245c689711712192c590844308da08242e58c888113188c385875f125e157c342827b02e623cc029891d0112100414f8359028e146411f80c10dca1d4c10c40898112104c1ac8147047e03041fb82190ba209dc21e81b881131a144ec8623033e022432d86e5158619c4332844909320fdc10182ef016a264424a85b90cfd014e20a87150b7e048432d805281c30be448e841505ee27d4311815102ea052408187f9087a036c47985a3041e0afc21e871501c207dc24b8a13144208dc36a837d1586047a070c6850e2a067c044865b0dca2b0c290811f1851010e003862306da27d400c855f199228a455680e116ae0ba40a8817500d606440a18603034e2cb43af89e313b21e443e687230e4e29e413d86d5080206ac09981730086079c63781bb048607a45098549089230ec24c41e78ab2174c26b85b283771c9c200855f18de174413b82431b46284c1ea84490e22009c3ab40439252242c02188e082e71c241d181bb02e5010e38a839f01a2098421e84d70086174c2d940438c760bd424a8b7900861abc5c98b7b14ad04ce00c89f50c460db40038cc914522ab40708b5705d2180c0d38b2d02a2278c3858103048a04cc12a81e71426124c157413385ee0064393840113ea04cc12585d1055609de2dd86c70705092e0f48cf503f909162e985b08267054408182f7143a267464a8d45086a2322070caad1992001c311836d0abe11cc492895d02662d3438582e902ea050c0cf8a0d0f22196c489827b005210540dd88e900a70e7c07080d100a6005a0ddc20f078e279c5748443040504ce00389250c460db417c891302660fac5aa871d0ba21734125816e82670be44898715000e249420a82f7155a3324174815102ea067c08187990cb610f41718ac3023e16fc1be841911d1019600d862306da27d400c855f121223fc5148aad02661c240328c4b0bca23dc01d871d07ba061c2e88ae708d623d469581f7035a06ec3be8c6f04aa084c32684430aba02d4143823b892a08c62fd849a837723d438488dd052e08f41ae8449018215720c3c5fd156104ce47f890913ea188c00d870b05ee019462585e511ee00ec38e83dd1a4a02e62e883d505aa0a7c304806789d2126a032c8ff1212188c1b682e90c062c4c39188f71456332447f82e9089e2cb438e88f50b9a0fb40b785d10495009e39189c90daa02d424a86af09360a2c304401b8032157c483896112ee188c5148aad003606ec3848d9502660ebc01380b9123634ac0d681c7011a31bc3e6879104ee019434285d100ce1524221855d017a0304199814707ba100423583d7016a0a2c24a81378c12126a033c62314522ab43848d2b038e1fcc0d68c6f0f521d846ca88430d86019c2bd84fd07de0ccc05e8173001e11246c286191442049e0938721028d01964bb896f1696061c2248a62804f1c246ca8255155a188c5148961166617f45048065034e2cb40d7891b073e26ec38a83bb11b208dc09b85d509f6187450984ab004d04ce0dd87091b2a2ab43118a2912c224b458981ad011a1dc43c8813312362f7c5778bd9180a28240ffc23f036904ce3118a29155a2584589808d0f2206b40dd87091b2a09542af834d03ca1a140328c6f0a1e09e4248844913be157446c80bd0186030465a8133077e0f740e5840106d101962ac806483cb28a40f989e3038e1f344b78b4b166607920ddc62317961c2c49682f9123602e61cf84150e2a034444e83bb141608dc090883d002e1b545a580538a46116c41c897e803725dc55686231452258448388430032157c47889a5170a032c71b86870d62) (q (ReplayFast.packedGroup 6 0x1e443b885011b0a03c42b481cb0e12155c1b4815d080210741df82710b85002e00d86c50c6a1a1417a867d0c7e002c17d8007129601c45488b13091602340d681f30f021dc43b4874100b61c5400f816b0dce1ba432d8609024228b42ce401f84aa1294028801e80b7246c5ef8bd913122bc4085401f85f609541a6853311b234442988a9707be043c00482148017006c36286350d0a19f449089970fbe198c32c807108b6089c2b78cf701c639e4274836311920eac00f40038006006c482800b019625d4495895f00b625b400a892b12be25cc5908905107e006c602800f080201b448c400b92ea002c4af883f12e60c9c03089190252003c4b6407d96ae008c07a400f96ae02aa005c6131255000e00580cb0006242448388ff11ee016c4818a25020218ac57c40038016157c00d800312ee258c42388f31cda01f449f8b5701c225c431585cb10fa0434530891d023a0be4395820502e6275c24980c1001d0436423896312ee006c20a89bb11b6012c03680fb8ba6159c59040e192ee2d5c423863f0d0a18d40138b21094e2bd42658a6109fa14045f18107184e12bc2fd88db092216842cb40038016032c0018e3712c223c4548805b016325bc545807e80b7016c013400380360384058800300bf257417088e88007006c07080b1020203ec00186b116ae1c6c38c8a9102060fa42f18b2d022a017a07dc01b01c20404058863f16ae000c5488103165a04540f887eb021a03ec59084a7166e2ccc27e86c0821b07c418e8525025e0fa4100844d0286008c67788ec81f72a440818115165a07cc17c801b0abe03ec31086370c721c2c0b880b50e9a11240a3872b11d9040e48b82e111bd02ae25c80230156050a07dc01b16ae2a4408182f9165a04540f880fb004204bc0e684011cf6301447640fb85f2006c389810d0cd2121407d81891616094430482950b0e19740a1817119ce008c200832a821b080442e881507ba0fa40a183d909e205c40b48220820701fc48b410180360d3420a809d00db04040368af4820326ec20a83150e2a2bd412b82810c6e107c32e831f028a10e430440b1803601f431a86c5004e2bd4127805b126a244c4748e3105f2082c73d840d081e0f141ae844d035a0964279876904020434058812f0169016e00d85fd0d8a18d450487231392100436a8b6b00b608b40978b0b063a0fd41ea407d890619ec2cf81df00fa149c6c08b710fb60404388849f0d120c2a070c823124a23845ab82e1152224a431a86c515a6247c040890b047a2cb408a820b03ee052422685450bc613cc0db408185c224a436286350e2a02040708669025e03dc24440e1869a080426080e10e26028c24a80f681c3174c34a8a0881031c54040409d941217f42e981608017002c47f890712120bd400d867d01c223d404e88f900862a4408a8b2d011a071c0d687910f9a1dc407883af004e240c512862b14e61bac011849309aa298c34786bb19b103c647a890711ee2874751840715de2f643428ca303fd03a611f8278813b23d4484801b013a167c47b83bd0225038647f89071036006c33e871500c223dc6258a911626122c0fb80a5017b020448140a5837a008c0a440918e2a19f424180910b3e02940ef81030202127c20e400b81c225844bb884305ea006c33e80e912360be4078840717be103c206809d127a04a44b78b4b0c560f3456886730e160b1c04681c7001602f43c887cd14c60ccc14c8cd881e303c42418c050e4a25bc36a86350d8a05aa078c7df180a25ba074c96105ea19f41cf871500c224b4074847d0906036c188805708021074438826d1412138c32f836f0b3a10bc58640e9869a19f412a87df12de18ac589848b03c90386093801b01c203a433e812902be121423e80f100ae000c09a896312e224fc48e8b5705f21e2c2e5817301f6270c32c816482e72c842e981a30ca9059623e831d090a368c07d817107aa01ec2148b52826b000c23e848501d20bd433e81730d62270c38c871b07d203ec02181650bb223444ae891300120c1409a40fb82d203ea0b9c31d1b460bd433e8659016a05940b883d905aa0f54112852d0521059602187ff17ca257449a89130c0e18ac16340fb8b720dda078c3ab0b4203c433e89c30b22196416740f181f6075c5508abb01e1057e00d80e101d2049c094867d0006057c4b18971127e24745ab82f90f16172c01181730e2218dc31c830b0402089c32b881502ca0fa42e981a300bd05ce33086670d62270c1008b210b722e6c517415f824e006c33e807d01c2000c074812905ea057c31087110c6e18e418580b50402089c32b816500861ffc5f289351226181c163416582e205942dc85bb00f505962c0823301aa1824269833882bf006c33086670d62080438c85cd0b0203541f08a2f066a244c48b82f70086051e36b866c80fb168403e8b7114f504a617a867d0c6a1b143ef86590c8e1214135831d1b4616440b280ed07aa015c214826c824f006c07080e9013b114423a867d0b3e149c34580a503be0ef431b89c3194a3ab41d88599013a01ec14f85bb06321712074c00701d22b544118925125e242c4948c1d0e462a445a680230c0602ec07ac4b9028503a617a80e90cfa18d436287df0cc6196432384850402164400380f505ea2494497890b102a010c1ee85b902ce06741358aa1086e) (ReplayFast.packedGroup 6 0x53449540078006006400384b70cfa0bd403980331212241c02188fe8067000c003803280e7000c1bf80470032001c25b82f5016619f438a80b11212024403980570b4e2abc30485950b32048472e40738006011c25b80af06fe0bd4059867d00fa01cc20f81210116047c23b803709ca107400b8249176e198414986ed05d502ce12388948117048420f86c50cb6022c17886a90a9a0a22039c0470e2a01cc304859c8123000c25b82f50cfa011c38a837f0122015c136823714e602f2058c003008e006400384b7016202be20a80ae81630b64001408b8d8a196c381407d893a127c20e80da800f006400180470e2a0dfc08c89bb00e6001c484890711fe2b2c33e82f50086013a003c003008e1c544dd811900e601f4092801906fe0e3c027800712c220cc2628942800f001c4bb894b01132b4436b8070800f000c023834d000e0274497404f80720bd433e81190e2a18242ce804f083a14ec250852f01ee1c0c4e1816701d9013e2998715023218242ce845305ea19f406d8a3f094212cc00b8a2d01ca071200cc08b0032206c484890711fe0fb42c740198006006403e8033896e011c38a837f0722236c16c83150066105404483bb01b608dc53988d50c76196c2738ab907ea013a045c0190006011c1a6808b1036242448089070ae623fc1b68a91015623dc03f8027120502ae625874a8117006403e80030722234c46c86230eb60b6401381e880fb000c023871506fe04645fa89bb05a6277c29c841d192603dc1bc80730c120e8400b85a905ea0ffc5764073808e02cc0a6838f11ed01b62e9894280b719ec2cf81df09061a2c0cc84cd0a9e16a2026c04b01f500de24e8b608067108401940359a6625ca014c62b00371c6434785cd0575003e47282e1128d002e17089288007006c001800b0196003c4ba894912be25cc055892b0d8a18d44af89730bbe00a400f85530bfa1c8c36a86a7099e16ba00fc5d1003e0fd46d181ed06c61ba409b401f803e022a014c34d0052154c2d8401f803e0bb4304400f8016000c00d863f001e25344bb8963108e20b448488f31cda339438c871d054e0f74194803712e2008c4eb887d0a3a05241ab83030f2a37c2007c00b0196000c00d806d001e23fc4b08833124a017c31a86c5006a00a44898115141a01f201ac5d70aa62944262400f8006002c065806d0036003c71b890711e22a440588a9110861a1431a86c5006a01c448d85d105f208f473d8a0d1a0e1c7c20081f103ee071c0d680730f261f1c3b486d518ce30b43918677009a0d6c2548c690959003e001800b019601b400d863f0bbe2684096871d07ba030400788dd050e0b842fd85fd003e240a007c5df0e3a0f74153812d0c7e2d5c01b85df0e3a0ca45ab82a7187a25f431f80f1001e271402d40f196ae177c38e82a7187a04b41a680f50ade26ec07840f58c7e140403f84ca81e3038c39c80e185c2230a060c5df0e3a26841538c3d12fa04b406588e111ee0b845ab84cb0a0236142b4856f0e0a038c19782bf03f501b600d88fb129620ac4a1892111ca2d5c1708a91128e00744878365022a2834105871f03e2050c22687730bc6097438c8d850256074200ec34d013a00a2005c003001625d44a4895f12e6241400d801d00da02ae00a89a080db0bd44af89730cfa1b14036891905f202ac2fe85df034902ae362863501160f746d1833107060804288866a8117174400f846b09c61824135829f0dd221b200ec95f12e6177c754400b8006006c31f800b129a25dc4b18847105a24246328c43125e33941d6871d054e0f74194803712e218ac28e845713ae1eac3e48357003a1554027891d047e0d6438f81af0826022c36d8272806f1a1426584fd0a0218642b485fb0aa6007a014c6350d8a10540144035882a1a1431a86c500e200a603985d10daa1d4439183630461002e0058003009200d4055895d0ffe20cc4b088ff17ca1c940d98ce5006e12e40c881430eee074c014891305f204544eb83b906ae08fc33c4029875e1c544dd85bf005226dc60840ab809200d4419896111fe006c31a86c500da244c17c8115141a01f42eb855308be1814621842c80fb1744160840100e61ba4304816f0156007a039c5d106e21aa435381ed05e20a2c27483f500e501b636282b30c6a1054044804f01b6170c1a78da2806b0bd400d867d0c7e01f44218a91006a25bc3158a79166630143018401015e01b448d40af8e2a16fc044804f01b6107c6d184e5094211ec22c40358d0a18d436280710ba200d42fd801f0b8202ae24d85091b4500d639181a50daa173401a86a880fb0ebc17a80431342177c09686b112fa1c7461e81a507ba17ec00f804f001e240c47a862b180a01b612f8a72801f26842ef871d054e30f44be812d19ca0ca402d862b0dae30144eb800f00fa130c2aa87c90586298a02dc12d0bbe132c48b85011b0a04542b780e303f5013e20a89bb009d007e2e8849b092a13a418e87d88017002c47f8961000e2492005c0030016007c40d88fb120e23dc48185df13420a1c0de86b90c02312c028c2e51809007e12a801f000e25bc5a5862b1626122c4c481e4803f265c4968823125225f400780af0c0201fa005c2f5003619f4001863f0d0a18d4362800b103623ec48388f70bbe2684021897d18961c74548848b07ba0f9404681ad0996)))) (q (q (ReplayFast.packedGroup 6 0x18c31a81f1022a296c4854019800a24940218823015e000c5488081119202ac48f8019180a1c9439389290dc6180c054863503e2238452d87930096242c05fc23d18cd006604080191191020600183a70b4214da00cc003152202a447080810096242c00c8c8f047a1412055c00309061a2c0ef80411576158a033c0030b760d8c0e08183068d013e200841d0e4e17ec1b54005800a013c033406b880e0c045638d0713e6033a012c8c7017e08fc5774007808634d42378d32800b010c0278005000e25ac4ad8927106e245434d89451c1a122c5968a9106022bbc5ec86d70e3a0a8c2128024800f013c0028007129a258c423892f123a188c6ad8c4b193e0c041b6806b028604cc38587fb07520d5a003c04f000a188c4f78aad06da28a400381970156244c2308301019f34ac0bc40c18aa6175c69989ff01b2033a027c005009e24b44bb896912c2252c2458a91162607cc4ec81f70846188c421871501821b545a580c311e2019410386b113220d6c42a817717860522061c003073225a413f862312961c54186841b05ea182406180e30b2a1ac42d3864b0a9229343408201198a28f413340c384aa25a4311834d092201f433a850f127a0774552404f8086000c02789f50e2a0014061896b12b6249c4a28e0d13420a1c01d86b10bfa019432d86e70295030e021804f13ea0014061894d12c624bc4798859181a188c5fe8c4b0322111c3b089ff0e1615ac2b4830909b2039a061c04f13ea001400388070e2a332431180c10156065c36a87ff1286019435889910a9215840bb8463060d019600183990e2a0c3417885470c7a1a9c35484e903ea10741ba404f80061c54186841b000a27d4027894d12c624bc4b5885905ea312c6ad86230e3200ec1b686b100ca1fd406180e30aa61d3c26289ff09b215a2071c0030e2a09fc30485950b3a169c09086810cb6300c00b40c38c46124403e8671059224fc15886e4809f000c002800713ea013c4ad89451c1a122c4d08c4b16262a4438e81f707ba0f940a48501188a15ba027c005000e27d4001880705ea1c54186841b0182065c05586d50ffe09fc3048943009e16542ce85a70242005c2a6808789d214fa027c0030c460e6c248807d0cea015c49a82371919001e0218921124a265c4938aad13422a4438e8a5300c625f40f84005800e019c00289f5010e013c485892f11c224944938605181a2cb40c384bc810f27d404380c3123a258c4b588f31702188c1808c9f1896303454989a70292032e2948432818727d405988eb1d822452059c807015623a47608912810f000c4fa890b125e238449289271aa2045411e8c0d193e2cb4548883d097a07c436a81770bca1f3c4c8871d05e20f740bf81810626383c464855b010d019e421892d12ee25a44b0891b17be188c180811514121c944f98c0516262bbc5ec808d035a09f41cb87910ee211140858c9b0c99001600380cb000a013e027896b12b61bfc48a404f93ea013c1f283e7032e24744b186230602327c6be81330e1605440ba83f70ff20ea2020c5bb1961001600183a504aa001c00480b30e1a1c3c04c80790b760d8c045869f000a0b5c2c28040801327d40f48bd70076002465d896a8013010c38d83e507ce157c03386490c9615ec17b844508ce050c38580090ead02ce001804313ea0e9412a855f0d0a038c48e896312d6188c1808c9f18960db4385819102a205d40a18c6f0efe1e4410989cb0c9a1ac422280b30eae0f740618eb681c71a144fa80e312b624542458a9116260c045778bd9080e07dc11f8ca30eda1e340da40e38006157c07183dd07ce063438982f7100e02ac1748d2b1225038e403871d0e36140c055891305ba05f41bd40db800603f46f085b90b7613d2065c823121624bc49289270c460db45148b2d097a05dc2f2871d00760f744c881870167000c1d2818d01661c3c1aa809906c6028a059c003074a063417a871316fa0c4c1358495014619440ea40078e2a001c496897712d225843118aad016625dc4b480c1010a2d2a060c003061a20f439280bd846e10041ba40b392ee24b4589834d04aa0794001839b12ee1c5418680991756106c0458ad114121b542008991070a036a045c5bb0d41001e0038715011502c6021896b12b602be2e9858e811701440454091800614ac4064051800627d41868399010a07a45eb803b00ce1c6c4b5895b12ca0f9c1f28a290bc60142042c003061a0212045c003061a24bc47082e1125202162f68b79012a3a42003c00313ea0e6c186834d00e6001c02783dd1d7a0d1404281e917ae019c02940858006086c38a81ee800f001c497407380c2000c4fa839b0e2a0c3404c841b09e216ec304869f03d22f5c033871b12d625941f383e514520142033c0031afe25c44ae836d01550186001839b0e2a0c344938099083635fc2dd86090d3e24a2027c71d0ba6176c41989630316256a023c0030b3e1c54186841b00fa18242ca40438642000a01ac3f30f7100ce3588b208063102c0184019834e0682003c09d1249000e0018047000e2414019801911ae0e344778043009e018402480e30069013e00382b48087000c023890511ae0e3447780af0c26098a00cc033000e241400180470032257c4b989bb18e224aa00cc37f12ea26ec00c892b009e0212019c00700cd006608c87151376) (q (ReplayFast.packedGroup 6 0xc3402880470a32138c07386e709d201941b5849b031e264203bc8e907262342023c515083a19bc0754039800600cc38a80910506357c08c8ab50a5614d405e8609046e07e40fa859d0922114c29d86af018238bc36780768067000c00580010152011c4fa80390162004c05680af00660762056c18b12c500ce001830d013201e438a841b01d602a42e9803b00661b9c052c4dd1b7501ce00185a1013235642888ddc8073000c05480010016011c1868715083603ac17a837f0c1201cc01c85a70b2a166425080d1023e0dbc10d81d48073000c1868715083618240758d5f023200e411b859d0922128429d80ef01a6059c27a8079015a0294060cbd70ce90296165869e808f000c1868715083603ac28c80a905ea09541a6868100fa14cc023803f00da0294074894312b620cc40380c081d300ec01980e881d7000c38a8a990a2903a62a686e70e0500fe001859f0132153c23f803e808f000c299807d0d0202a418687150836011c304859d0242005c28c854d010e03a436a80e712b6258c5f28aad07921c92074c003010e0bd4381853f0da6142c27284f507663a22073c1e9189600ec38d882d0bbe15d42f183e5162620ac07340878dce021a052c04311b6234c4688395119a1e742ef897d155a07c2030c00306fe1a0401e80990a9e11fc1a88b3d0afe173452a81c8807b00f4001404f9026236c4688c4b0315002e00180430002208c49789250016134448580a90716191449388c90c462a4408a841104de036c0528b2d1242265c27f868503e2018a005c003009e02a447080310015013e0018715061a0d34492800106fe0274052871316fa18ec2a3811f01a2106c0308515009e1b9c274899316d21b1c6dd40e782860b9430540e38e3a265c61a8989080e0c0436a8ca68197010c38e846f0add02960f4835f00761c6c0c28929124e18942bd80a480db175c03640bd89c6311a026c5cb10fa013205ac9d309890296021892701130db4227406980061b1431a82f1166900de5688960800b252c4bb808912c100060028001125a000c05488f112ee3b0448d8003061a25dc38a8031169625bc39280bd14e500c631a80e28003000c000892f000a18fc05488f3006e00c4052891c8063000c0008037000a02a4479892f0c7e00c201bc001000a00dc4978069000602a4479891d047a0c04040805500b639ec2018405016a3472034c06b000900de0018001125e001431f80a911e600dc48e8069014902d649f88f3123a08f442388db138e1d24084804b053a113415b85290a3e12d2052c94d047a0c04423896310b239ec38e8719080610141f383e5014a132c27e85010c3215a418d88c0814b029409180cb140501a600180a911e624741808e7b080610144798963123a08f404080ab11b624fc4e3874900960a742a1844c806f000c0008005015223cc497863f01ca00c6001894d07320c3442388590e3a1c641ee83e707ca035c1a186f101aa08042b7856b0a021114382814309961f9c16840259226207c057401987ca050c26585ab0c15000601280690032001400180a9006e00c400080ea806300c42088513122500de0018399015200dc34b8547016a39c41fe80af01ae21d44a140b5800639c40578d4f1286162c06b403780060e641868ad8804b000c05a8069000a006401b80a90916039c07d8e71004a03a431a81010d8a03dc03a810b175219a467b8201092a0c4c079816701a6041c5ec86f30e02244c5d0897d187a096c38c410b9cf205ec24341018006169c4e180f71b6601ec2fc822b020103a624586cb189603a2080cec50c12112a07dc003016a01a40028019006e02a409283a701f618d436280f701ea01d407c8879104e0c4c24a8cf681f7122c3658c4b16262a440fb8513103e029448b40f7800601e431a836305ae33dc30480211752291c25940f5800636cc03d85f90456000c0ad834a816b000c0348005003200dc0088e710152015433d848b01e203b40bb80b50d9603a65898a9103ee1db43c680a51d9a03a205ac00300ea19ec05486350d8a1f7c33180a308b611dc28682010446200427480b501e6059c069810716522f6437980170cb61c04489890f136a0bb416f897d187a15a413881f70e0a1c242aa835b027607aa078c67b09021ed42a787df0c42131c24886eb05ce19d2076c003138636cc03d85f904560564519866b0e222c7c1bb4037800600bc1cc80a9006e1b3c3078077800601dc38a830d02220a0c55a852b0a6a2c2430484db0cd200846b98a47096100de00183990ca638ba017c00307321c54054867b04ea1ca402a8a4f005e151c20f8477093a00dc3da8661098e13946d986fd06cd01a60348003000a020400c80a91ce201ac075c0af122638c457740af808602ba035c00301520c341cc8bab0b12270c242863080d3001400c8003010202ac738855f0c7e02a4072802501ce01a4035891280d3010c2458c4b16262a440fb81f10eda1d743be878d167202943c980e90096319c075823901da01a41f284710c2e1c72076c043042e3202074c6f311be06a4180840715de0efc65180e881cf238c760890c81cb000c1868399175616242dd82a8819f175c69a8d6d0aa60a9c16d80068033001400c80ce81c7296c00140d998ce0f1439e40cf924224944cb89a10e3a25f40218003152202a447082e11252) (ReplayFast.packedGroup 6 0x2ee021844e817335fc00140b5832a000a059c98d000502b67418002814b0f0c00140a39bda000a04fcdb30005025e34b80028127010c215409187f2000a047cb7d00050226593800280eb185400140738732000a037c0ff000501b6186800280d70d240014065868a000a030c30f000501161f88002806b08a40014021874a000a00bc3a700050046001801700023a0c4a583a7061e0fc41a280d5065a000c00083f1061e004460d801712ee26ec0238e40802f000c1d38001061e0fc41a280d51d06049400b80211a6620aa00bc003002200041f8830f18360e9c4f083450a0e03bc23d807906860834741812509be1c4c22c84911376011c2c684a1013612cc00b85cd0572000c0008047061e0fc41a280d50c7e00d438e856b0e0a011448e872b11e501160218001075e017c4be8c3d0dd60a8a01fc001075e24fc47182e1127100d600083af11ca25341708047128d004600180011d060e9c01f803511e225a44a5801115fa000c49e894b00020fc44b085b700b225bc0498a6b04020d2c06a8c150ade15542ab85e10189004600180011376004201ac00300023a0c092803500020ebc0228059143e008626280211299011602181e90076109c1af8e0d150606142ba862506da1cbc22740358006000401f83a71d060fc41878011082a0fe40228035097e26441178265068a0d541a0813e808b010c4fa8001075e07a401d8bd70e3638342bd8185011100fe00180011d060e9c1f88125008a012401f8061108625dc4b4891b127a258457e85b7165a011c4b783cd170629ac04986b7017608040a1834b0bc222d2030c0010092095403080b500b10186021842703d200ec4d08e0d0bd2179c4c3815680b30004023c00307e20c3c05c403f9376000201cc641000500be0c980028043131400cc0af12850026478839311b100060018009004224f4000801911b20e4c47880a912d2188c1c5891b12ee24b44b08a91155a2c4c0e381e50f8e00bc2db80c2805f000c0048001003223641c5891b072623c44b080a912d2188c4bb8aad125a2c4c0f2830d06fe026403c86c70e2a019c20d8ad101d61b54052402180060024000801911b20e4c47880a912d2188c1c5891b12ee24b44b08aad15222c4c0e381e50f8e00844a584230185008600180090002006446c838b12360e4c478830d00fa00fa00cc003001225dc49680010032246c5ef838911e202a44b4812512ee210c4b08a9114121c9c30180db011e252a00cc003001225dc4b080191abe041455a8237080229cc504872512de1b5401940198122000c4b08977015225a40828401141209fa005c8f30726236a004c001005e00245d381250aee0064208800a803323a41c489128017000c004802f00022e9c008837f002627e40058c4b004218fc0928b13007217ec300804700b21c6400c86b91c7e245a02cc5750bbe166c47240198e32006438e4051800621e403a80f4808f000c0008ba706fe1b1431a80f701ea36cc45680f90446028c1e8806a80430024017800b13ea00844ad80b312c500860018009005e00045d3801113ea1a0c1bf8013024a002c625806f007217ec30080e7008e1b54010870d00ca25e41b1807b13220bcc0b540478d3601443924021800600cc02380210c7a128c03285950b3a0d8c08b81411b663aac1a586b104022684166404780d6018403240138006016404085a11ab237744bc81530b9a16ec60b8d6100f600ec32d88608013000c017800b000202a40368125002200244fa8013098a01cc03783cb008d01ce001800106fe01cc2d08d5901fa377438885cd019a305c01d87190cb62184358850c80db025c036891307162342036cc4b1626027c1c5881f00da245204fcb131896204c469806d95221172004c003008600240548255005e002c092801113ea01b44a1895b130e258c49a891308c2188c5148cc9185e023c0f084ef080e06c411f836080db000c054802f00220494004800b189601bc01c860101ce000c005802f001204940548011189601bc01c85fb00020dfc036870d013e086c1aa83dd07fa2644071409f80061c3c386809f09661a8c4c9899119ed027e0018363092a03bc28b406f808627d44b58859123a18444a6862306da34dc2b78bfd053501b600180a9005e00444fa81250012002c01c85fb0c0201b404f86d50d3601bc392409f800618f4010803300ca128c1b185950b3a36cc0a0851a80db000c035849b096617344c9818f0e3a26441ee8cf70e2218ec0778e5880d71254229833e80cb126c259818f1571018631d8455067d00e62d68ac7186900ce04f84e309d2126c1b58993031e26446dd4009800602a412a802f001600041bf80db012e00cc02b800913ea00e43878b7d009e1b5434d87230e4a262448980518c0201ba027c0030626125438882f517261a9c430819b0dee09b201cc003175602644c885bb0d3e019c2fd8c8a8067167c030402f8006002c0008033005e00e4035806d009e01dc38e83dd01ae03543a7882b015e2532027c003061a00041bf852b15b500e600189f5007204940488105098a10044a680479412250a01cc9f5016201dc02780af072623ca017c00300661c54005800106fe00e403b804701ca00c434b8a4f005e151c2d38051083a03ac10e82ed046e0d9c1ee871d10b229cc2ba405189c62c6a023c0030e2a))) (q (ReplayFast.packedGroup 6 0x24ac0188919080e01741ed801700a1002e00080070102235c000800701ca25d4005804712da005463e800314f217ec014400b8002001c05488ef12320e1c11e897515de24aa003c001000e00140018975001302bc4af40078002000c4af8007001225242ef80470076000a004c001000e25d40048919001623bc01385928017001c0228061004203a4041809900ca16ec13b80f501ee026c0508101001d00260568045082a2b9c07f8052800f00044af89751256001c48c80091292000c00089670c462ff408a8b13152207c40008003000a259c617880702850026000800700ba24644958975001223bc1e788d70006005c01780128013001c0008975125624642038e210012036c02b802100161c3c062808f092a013c32d86e909d6022c24d809f100a06fc03a400b800200844b380990d8e019a004c03d00820262003c001000600244af80071292177c01d871500e601b400580cd01d61074063879b0181002600080071292259c004893b160e2ddc0368715083603ac005c6e700650026000800312be25242ef800300da01f438a841b0c1203ac2a680870075001e00387150002000c4b3807300da021405c896c800f01b404c85bb0e2a106c304857101d50016000883e800725cc000c0030012002c4bb8007000202247208005008d002e00680098006001c4bb8009001600445a580368023000404488f1123608f4022801100c218d4362824f15a602f42d28201007201aa005c0090006001c000804512ee105404880d7138600dc06886d501fa2d2a004c003000e0004044897701ca009c7204003800600240038011000202240068ba680070024003801100020ebc001800b174e0d3403b809d01c9003e2dd84df0965000e01a867d000615444e1806f0149003600080450022032406b40098032001c0008089075e002402f8962801300440038001011200342af80190012003c00e8e710c7e0ebc2ef801b0e321c7425282a7003e23cc4b8891d047a008c50181230126032c36c843f039e13e430f401f8bbe30f44be80070cf6004400080890abe007402a83af020603c408a80ed03e205dc28e8062803b01cc04b80f8803300340008047001f00447388001075e033a006c007000202240068009001e004473880550032007403d805b007e1b2c02580111ce202bc09c804d12e100760038001011202ac365801b800e0004044803f00120044738801b11e625c44e3891d009608f443e802302c604e40aa8c66803700040038089075e040c5488115165a07c404681c70f261e443e6801b009602fa00dc8ed03fa08d43158a730dd617ec00d84930d76053a00cc001011200240088055008a018407280d300e6035c38a807b00b6080406a877b007d003600880071ce20074006894d00020064023400d800e1b1431a8ad3002239c40008089008a011c1da807b049e02f400f800d004a24d46c38115016a012c06c401f938e080409780390145007600888db11a2003631a86c500020ebc00e80af003d00260088001075e236c07088d4800f001c4bb800d12de2d2c00389690c4625dc004894b108600041d78961145220f453c8c0500fe180c12f400d8d0a001c4bb800912962584038805880130034003800912ee2d2c0038036801b001c0048977169600044b4800d11e2014c41e823d1235003600080450012018401080e900ca02cc04a4009800e010c478800100a6246c11e8011001200ac4bb896911b2210c1d7811514260f1405a81f303e227643c98c6712c2012c2fe8a09001a12641fb839c8057009c000400f80020ebc007894c800f0004003802d00a608444fa8bd703d200041d787190e360db42bd81850175001e000802b008e001c4158019129900ae016800100a627d41d7804700561c6438e86b101621af40498177014e167c03c8048814f00445d3807b00020ebc38c80b10d7a024c0bf80a7015e187c5c088db127e12ac4fe40a791a202dc49a407b91e602bc474402b8002011c0088053174e157c2e685d30bb2176c024859f126a256c474896311a2303401540798b5201e4284851101be038a029c04501ba2e7c0694049800215e42be806f13220124414828d014e196a024c0f501e601ec1428380800f175c0038718805b00040298049005a2f5c0f48001075e1c642f485e713ea1c6c05d836d053225ac4b28bd514c900b60008053009200b46b68001018634f40b740c3882e0a2c073402d8002014c0248059000f154c2eb8001075e1c742b482a7005a1404003405381f60004022802101d2020c077820101ee010c5eb80b30c96014a059c0010186018404c80e9008a00442dd84df01662c74259810180ea138c14f40438002018404c86c7008503be06180ee81ff2c7403a40fb83d21ac402140b58c0e046a021c001016a0044030804500420bd4074809901de03ec07b8af50fae11e4270845904a6127402b8b7b04d900ae021802a8007078c00140fd827a000a07dc18d000503e619e800281ef072400140a18142000a07ac131000503ce19b800281df076c00140638086018a074c53d0005039e2fa800281af035c00140e39076000a054c0a90005020e041800281a72a8c00140a7814e000a068c6d10005033655a8002818f14540014095812a000a062c3130005026604c8002818705b400140c1818e000a05eca450005) (q (ReplayFast.packedGroup 1 0x40058007001b00544af8001000626844a44007800224ac0038975006224644c48001000e1b1431a800b015223bc4ba86d500d21a9c38783630002) (ReplayFast.packedGroup 0 0x28003000225d400480010016001c023800c800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445588 : (runProg 6 (evenMask 217) (s2445588,get4 s2445588 0) p2445588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h51 h52 h58 h59 h61 h64 h96 h105 h107 h115 h120 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2445588 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R u1 Z5 1),(R u1 Z5 1)⟩,Z845,Z1534,Z2390⟩,⟨⟨(R u7 Z287 7),(R Z3974 u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,Z1035,Z1731,(R u120 Z2692 120)⟩,⟨⟨Z468,Z4056,Z468,Z468⟩,(R u57 Z1229 57),(R u6 Z1924 6),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R u6 Z650 6),Z1377,(R (R Z2168 u105 105) u122 122),Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3910,(R u65 Z33 65),(R u65 Z33 65)⟩,Z878,Z1572,Z2488⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3992,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),(R u107 Z1783 107),Z2739⟩,⟨⟨(R u107 Z519 107),Z4079,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1269,(R u7 Z1971 7),Z3231⟩,⟨(R u7 Z688 7),(R u96 Z1407 96),(R u107 Z2253 107),Z3583⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3934 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u51 Z916 51),(R u1 Z1647 1),Z2547⟩,⟨⟨(R u1 Z383 1),(R Z4014 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),Z1842,(R Z2776 u56 56)⟩,⟨⟨Z557,Z4114,Z557,Z557⟩,Z1316,Z2011,Z3353⟩,⟨(R u71 Z727 71),Z1455,(R (R Z2323 u105 105) u125 125),Z3644⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3950,(R u6 Z258 6),(R u6 Z258 6)⟩,Z981,Z1698,(R Z2588 u122 122)⟩,⟨⟨Z434,Z4034,Z434,Z434⟩,Z1163,Z1884,(R u51 Z2823 51)⟩,⟨⟨Z609,(R (R Z4145 u112 112) u126 126),Z609,Z609⟩,(R (R Z1348 u59 59) u155 155),Z2122,Z3417⟩,⟨(R u1 Z800 1),Z1487,Z2342,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3898,(R u1 Z15 1),(R u1 Z15 1)⟩,Z854,Z1549,(R Z2404 u43 43)⟩,⟨⟨(R u7 Z296 7),(R Z3978 u127 127),(R u7 Z296 7),(R u7 Z296 7)⟩,Z1043,Z1742,Z2706⟩,⟨⟨Z477,(R Z4062 u127 127),Z477,Z477⟩,(R u57 Z1235 57),(R u70 Z1940 70),(R u57 Z2928 57)⟩,⟨(R u70 Z661 70),Z1384,(R u107 Z2204 107),Z3505⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3916,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z886,(R u128 (R u96 Z1620 96) 128),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3998,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1089 70),Z1803,(R Z2748 u125 125)⟩,⟨⟨Z529,Z4085,Z529,Z529⟩,Z1275,(R u7 Z1977 7),Z3317⟩,⟨(R u7 Z697 7),Z1415,Z2276,Z3602⟩⟩,⟨⟨⟨Z141,(R Z3938 u127 127),Z141,Z141⟩,Z929,(R u1 Z1655 1),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z399 65),Z4018,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1129 7),Z1849,(R u120 Z2783 120)⟩,⟨⟨Z564,(R Z4120 u124 124),Z564,Z564⟩,(R Z1320 u122 122),(R Z2035 u56 56),Z3376⟩,⟨Z735,Z1462,(R (R Z2327 u105 105) u125 125),Z3661⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3956,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1000,Z1707,(R Z2592 u122 122)⟩,⟨⟨Z443,(R Z4040 u112 112),Z443,Z443⟩,(R u96 Z1194 96),Z1892,(R u120 Z2836 120)⟩,⟨⟨Z616,(R Z4151 u126 126),Z616,Z616⟩,Z1357,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3427⟩,⟨(R u1 Z811 1),Z1499,Z2348,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3902,(R u65 Z21 65),(R u65 Z21 65)⟩,Z863,(R Z1555 u32 32),Z2437⟩,⟨⟨(R u71 Z302 71),Z3982,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1053 u69 69),Z1746,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,(R u121 Z1251 121),(R u70 Z1949 70),(R u121 Z2943 121)⟩,⟨(R u70 Z670 70),Z1391,(R u107 Z2215 107),Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3922,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z895,(R u128 (R u96 Z1628 96) 128),(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4002,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1100 70),(R (R Z1821 u44 44) u164 164),Z2753⟩,⟨⟨(R Z548 u140 140),Z4102,(R Z548 u140 140),(R Z548 u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z3321⟩,⟨(R u7 Z704 7),Z1429,(R (R Z2299 u61 61) u173 173),Z3610⟩⟩,⟨⟨⟨Z164,Z3942,Z164,Z164⟩,(R Z949 u115 115),(R u65 Z1676 65),Z2570⟩,⟨⟨(R u65 Z411 65),(R Z4024 u112 112),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1144 71),Z1860,(R u120 Z2792 120)⟩,⟨⟨Z576,Z4133,Z576,Z576⟩,Z1333,(R Z2059 u112 112),Z3384⟩,⟨(R Z760 u32 32),Z1471,Z2331,Z3690⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3962,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1004,Z1718,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z451,(R Z4046 u126 126),Z451,Z451⟩,(R u120 Z1202 120),Z1905,(R u120 Z2891 120)⟩,⟨⟨Z625,(R Z4161 u127 127),Z625,Z625⟩,Z1366,Z2154,Z3446⟩,⟨(R u65 Z826 65),(R u96 Z1508 96),Z2362,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3906,(R u65 Z26 65),(R u65 Z26 65)⟩,Z872,(R u96 Z1563 96),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z310 71),Z3986,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1065 6),(R Z1768 u43 43),Z2732⟩,⟨⟨(R u107 Z510 107),(R Z4074 u124 124),(R u107 Z510 107),(R u107 Z510 107)⟩,(R u121 Z1258 121),Z1958,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z677 70),(R u96 Z1402 96),(R u107 (R Z2219 u105 105) 107),Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3926,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u51 Z902 51),(R u128 (R u96 Z1633 96) 128),(R u121 Z2523 121)⟩,⟨⟨(R u1 Z373 1),(R Z4010 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1828,Z2761⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4108,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),Z3327⟩,⟨(R u71 Z720 71),(R (R Z1450 u61 61) u157 157),Z2304,Z3633⟩⟩,⟨⟨⟨Z190,Z3946,Z190,Z190⟩,(R (R Z973 u52 52) u148 148),(R Z1687 u105 105),Z2577⟩,⟨⟨Z425,(R Z4030 u126 126),Z425,Z425⟩,(R u71 Z1153 71),Z1879,(R u51 Z2818 51)⟩,⟨⟨Z580,(R Z4139 u127 127),Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2081 57),Z3390⟩,⟨(R Z787 u112 112),(R Z1479 u125 125),Z2337,Z3701⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1027 u5 5),Z1724,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,(R u57 Z1220 57),(R u6 Z1918 6),(R u128 (R u120 Z2899 120) 128)⟩,⟨(R u6 Z635 6),Z1372,(R (R Z2164 u105 105) u122 122),Z3473⟩,⟨(R u65 Z834 65),Z1513,(R (R Z2381 u112 112) u126 126),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3895,(R u1 Z6 1),(R u1 Z6 1)⟩,Z846,Z1545,Z2392⟩,⟨⟨(R u7 Z292 7),(R Z3975 u126 126),(R u7 Z292 7),(R u7 Z292 7)⟩,Z1037,Z1733,(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,(R u57 Z1231 57),(R u6 Z1925 6),(R u120 Z2908 120)⟩,⟨(R u6 Z651 6),Z1378,(R u107 Z2201 107),Z3498⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3911,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z880,(R Z1586 u127 127),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z315,Z3993,Z315,Z315⟩,(R u6 Z1074 6),(R Z1795 u115 115),Z2742⟩,⟨⟨Z521,Z4081,Z521,Z521⟩,Z1271,(R u7 Z1973 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z691 7),Z1409,(R u107 Z2258 107),Z3585⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3935 u126 126),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z919,(R u1 Z1649 1),Z2548⟩,⟨⟨(R u1 Z386 1),Z4015,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1124 7),Z1846,(R Z2777 u56 56)⟩,⟨⟨Z558,(R Z4115 u112 112),Z558,Z558⟩,(R Z1317 u122 122),Z2016,Z3372⟩,⟨(R u71 Z729 71),Z1457,(R Z2324 u105 105),Z3645⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3951,(R u6 Z259 6),(R u6 Z259 6)⟩,Z992,Z1701,(R Z2589 u122 122)⟩,⟨⟨Z437,Z4036,Z437,Z437⟩,(R (R Z1187 u32 32) u56 56),Z1886,(R u51 Z2824 51)⟩,⟨⟨Z610,(R (R Z4146 u112 112) u127 127),Z610,Z610⟩,Z1350,Z2124,Z3422⟩,⟨(R u1 Z802 1),Z1488,Z2343,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3899,(R u1 Z16 1),(R u1 Z16 1)⟩,Z856,Z1550,(R u107 Z2419 107)⟩,⟨⟨(R u7 Z297 7),Z3979,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1045,Z1743,Z2707⟩,⟨⟨Z480,Z4063,Z480,Z480⟩,Z1237,(R u70 Z1941 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u70 Z664 70),Z1385,(R u107 Z2206 107),Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3917,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z889,(R u128 (R u96 Z1623 96) 128),(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3999 u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1091 70),Z1806,(R Z2750 u125 125)⟩,⟨⟨Z532,(R Z4087 u124 124),Z532,Z532⟩,Z1277,(R u7 Z1978 7),Z3318⟩,⟨(R u7 Z700 7),(R u96 Z1418 96),Z2280,Z3606⟩⟩,⟨⟨⟨Z161,Z3939,Z161,Z161⟩,Z935,(R u1 Z1656 1),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z402 65),Z4020,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u7 Z1130 7),Z1850,Z2785⟩,⟨⟨Z566,(R Z4121 u126 126),Z566,Z566⟩,(R Z1321 u122 122),Z2038,Z3378⟩,⟨Z739,Z1465,(R (R Z2328 u105 105) u125 125),Z3663⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3957,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1001,Z1710,(R Z2593 u122 122)⟩,⟨⟨Z446,Z4041,Z446,Z446⟩,(R u120 Z1196 120),Z1895,(R (R Z2858 u115 115) u127 127)⟩,⟨⟨Z618,(R Z4152 u127 127),Z618,Z618⟩,Z1358,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3441⟩,⟨(R Z814 u145 145),Z1500,Z2351,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3903,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,(R Z1558 u32 32),Z2439⟩,⟨⟨(R u71 Z303 71),Z3983,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1055 u69 69),(R u51 Z1749 51),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u107 Z504 107),(R Z4069 u112 112),(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1252 121),(R u70 Z1950 70),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩,⟨(R u70 Z673 70),Z1395,(R u107 Z2216 107),Z3545⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3923 u112 112),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z896,(R u128 (R u96 Z1629 96) 128),(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4005,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1102 70),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2758⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4104,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),Z3322⟩,⟨(R u7 Z706 7),Z1430,(R (R Z2300 u61 61) u173 173),Z3611⟩⟩,⟨⟨⟨Z187,Z3943,Z187,Z187⟩,(R Z950 u115 115),(R u65 Z1679 65),Z2571⟩,⟨⟨(R Z417 u105 105),Z4025,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1148 71),Z1869,(R Z2804 u126 126)⟩,⟨⟨Z577,Z4135,Z577,Z577⟩,Z1334,(R u57 Z2070 57),Z3385⟩,⟨(R Z763 u32 32),(R Z1476 u125 125),Z2332,Z3696⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3963 u112 112),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1017,Z1720,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z453,(R Z4047 u127 127),Z453,Z453⟩,(R u120 (R u96 Z1204 96) 120),(R u6 Z1912 6),(R u120 Z2892 120)⟩,⟨⟨(R Z627 u69 69),(R (R Z4165 u124 124) u126 126),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1369,Z2156,Z3469⟩,⟨(R u65 Z828 65),(R u96 Z1509 96),(R (R Z2376 u112 112) u126 126),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3907,(R u65 Z27 65),(R u65 Z27 65)⟩,Z873,(R u96 Z1565 96),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z311 71),Z3987,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),Z1773,Z2733⟩,⟨⟨Z512,(R Z4075 u126 126),Z512,Z512⟩,(R u121 Z1260 121),(R u7 Z1965 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R u70 Z679 70),Z1403,(R u107 (R Z2220 u105 105) 107),Z3555⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u51 Z905 51),(R u96 Z1634 96),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z376 1),(R Z4011 u126 126),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),Z1830,Z2762⟩,⟨⟨Z554,(R Z4110 u124 124),Z554,Z554⟩,Z1303,(R u71 Z2003 71),Z3328⟩,⟨(R u71 Z721 71),(R (R Z1451 u61 61) u157 157),Z2306,Z3635⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3947,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z975 u52 52) u148 148),Z1693,Z2579⟩,⟨⟨Z428,(R Z4031 u127 127),Z428,Z428⟩,(R u71 Z1155 71),Z1880,(R u51 Z2819 51)⟩,⟨⟨(R Z601 u5 5),(R Z4140 u112 112),(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2083 57),Z3412⟩,⟨Z792,(R Z1480 u125 125),Z2339,Z3703⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3969,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1028 u5 5),Z1725,(R u120 Z2685 120)⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,(R u57 Z1223 57),(R u6 Z1920 6),(R u128 (R u120 Z2900 120) 128)⟩,⟨(R u6 Z641 6),Z1373,(R Z2165 u105 105),Z3488⟩,⟨(R u65 Z835 65),(R u96 Z1518 96),Z2382,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3896,(R u1 Z9 1),(R u1 Z9 1)⟩,Z847,Z1546,Z2396⟩,⟨⟨(R u7 Z293 7),(R Z3976 u126 126),(R u7 Z293 7),(R u7 Z293 7)⟩,Z1039,Z1736,Z2700⟩,⟨⟨Z472,(R Z4060 u124 124),Z472,Z472⟩,(R u57 Z1232 57),(R u70 Z1935 70),(R u57 Z2926 57)⟩,⟨(R u6 Z653 6),Z1379,(R u107 Z2202 107),Z3500⟩⟩,⟨⟨⟨Z35,Z3912,Z35,Z35⟩,Z882,(R u96 Z1614 96),(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3994,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1076 6),Z1799,Z2745⟩,⟨⟨Z527,(R Z4082 u112 112),Z527,Z527⟩,Z1272,(R u7 Z1974 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z694 7),(R u96 Z1412 96),Z2264,Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3936 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z925,(R u1 Z1650 1),Z2551⟩,⟨⟨(R Z391 u137 137),Z4016,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1126 7),Z1847,(R u120 Z2780 120)⟩,⟨⟨Z560,Z4116,Z560,Z560⟩,(R Z1318 u122 122),Z2022,Z3373⟩,⟨(R u71 Z730 71),Z1459,(R (R Z2325 u105 105) u125 125),Z3647⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3952,(R u6 Z261 6),(R u6 Z261 6)⟩,Z998,Z1704,Z2590⟩,⟨⟨Z440,Z4037,Z440,Z440⟩,(R u96 Z1191 96),Z1889,(R Z2830 u56 56)⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,Z1351,Z2126,Z3424⟩,⟨(R u1 Z804 1),Z1490,Z2345,Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3900,(R u1 Z17 1),(R u1 Z17 1)⟩,Z858,Z1552,(R u107 Z2421 107)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1048,Z1744,Z2713⟩,⟨⟨(R Z496 u43 43),Z4065,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1246 121),(R u70 Z1944 70),(R u121 Z2936 121)⟩,⟨(R u70 Z667 70),Z1389,(R u107 Z2213 107),Z3519⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3918,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z892,(R u128 (R u96 Z1626 96) 128),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4000 u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1093 70),Z1812,(R Z2751 u125 125)⟩,⟨⟨Z533,(R Z4088 u126 126),Z533,Z533⟩,Z1280,(R u71 Z1988 71),Z3319⟩,⟨(R u7 Z701 7),(R Z1425 u124 124),Z2283,Z3608⟩⟩,⟨⟨⟨Z162,Z3940,Z162,Z162⟩,(R Z947 u115 115),(R u65 Z1670 65),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z405 65),Z4021,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1139 71),Z1851,Z2786⟩,⟨⟨Z574,(R Z4122 u127 127),Z574,Z574⟩,Z1322,(R u120 Z2043 120),Z3380⟩,⟨Z746,Z1466,Z2329,Z3670⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3958,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1002,Z1715,(R u51 Z2607 51)⟩,⟨⟨Z448,Z4043,Z448,Z448⟩,(R u120 (R u96 Z1198 96) 120),(R Z1900 u69 69),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z619,(R Z4159 u124 124),Z619,Z619⟩,Z1362,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3443⟩,⟨(R u65 Z821 65),(R Z1502 u32 32),Z2354,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3904,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,(R u96 Z1561 96),Z2444⟩,⟨⟨(R u71 Z308 71),Z3984,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,(R u51 Z1752 51),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z506,Z4070,Z506,Z506⟩,(R u121 Z1255 121),(R u70 Z1951 70),(R u121 (R u107 Z3041 107) 121)⟩,⟨(R u70 Z674 70),(R Z1396 u32 32),(R u107 (R Z2217 u105 105) 107),Z3546⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3924 u112 112),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z897,(R u128 (R u96 Z1631 96) 128),(R u121 Z2519 121)⟩,⟨⟨Z368,Z4006,Z368,Z368⟩,(R u70 Z1103 70),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2759⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4105 u112 112),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),Z3323⟩,⟨(R u71 Z714 71),Z1433,(R (R Z2301 u61 61) u173 173),Z3613⟩⟩,⟨⟨⟨Z188,Z3944,Z188,Z188⟩,Z951,(R u65 Z1682 65),Z2573⟩,⟨⟨Z421,Z4027,Z421,Z421⟩,(R u71 Z1150 71),(R Z1874 u5 5),Z2806⟩,⟨⟨Z578,(R Z4137 u124 124),Z578,Z578⟩,Z1336,(R u57 Z2072 57),Z3386⟩,⟨(R u96 Z771 96),(R Z1477 u125 125),Z2333,Z3697⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z3964 u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1022,Z1721,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z454,Z4048,Z454,Z454⟩,(R u120 (R u96 Z1207 96) 120),(R u6 Z1914 6),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R Z628 u69 69),(R (R Z4166 u124 124) u127 127),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1370,Z2158,Z3470⟩,⟨(R u65 Z830 65),(R u96 Z1510 96),(R (R Z2378 u112 112) u126 126),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3908,(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,(R u96 Z1566 96),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z312 71),Z3988,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),(R u107 Z1774 107),Z2736⟩,⟨⟨(R u107 Z513 107),(R Z4076 u127 127),(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1261 121),(R u7 Z1967 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z682,Z1404,(R u107 (R Z2222 u105 105) 107),Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u51 Z907 51),Z1640,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z377 1),(R Z4012 u126 126),(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),Z1835,Z2770⟩,⟨⟨Z555,(R Z4111 u126 126),Z555,Z555⟩,Z1309,(R u71 Z2004 71),Z3351⟩,⟨(R u71 Z723 71),(R (R Z1453 u61 61) u157 157),Z2311,Z3641⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3948,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z976 u52 52) u148 148),Z1695,Z2583⟩,⟨⟨Z431,Z4032,Z431,Z431⟩,(R u71 Z1156 71),Z1881,Z2820⟩,⟨⟨(R Z602 u5 5),(R Z4142 u112 112),(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R Z2086 u43 43),Z3413⟩,⟨(R u1 Z795 1),Z1481,Z2340,Z3706⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3970,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1032,Z1727,(R u120 Z2686 120)⟩,⟨⟨Z463,Z4054,Z463,Z463⟩,(R u57 Z1225 57),(R u6 Z1921 6),(R u120 Z2901 120)⟩,⟨(R u6 Z642 6),Z1374,(R (R Z2166 u105 105) u122 122),Z3489⟩,⟨(R u65 Z837 65),(R u96 Z1519 96),Z2385,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3897,(R u1 Z10 1),(R u1 Z10 1)⟩,Z849,Z1547,Z2398⟩,⟨⟨(R u7 Z295 7),(R Z3977 u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,Z1041,Z1741,Z2704⟩,⟨⟨Z474,(R Z4061 u126 126),Z474,Z474⟩,(R u57 Z1234 57),(R u70 Z1938 70),(R u57 Z2927 57)⟩,⟨(R Z656 u142 142),Z1383,(R u107 Z2203 107),Z3501⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3915,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z884,(R u128 (R u96 Z1617 96) 128),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3997,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1077 6),Z1800,(R Z2747 u125 125)⟩,⟨⟨Z528,Z4083,Z528,Z528⟩,Z1274,(R u7 Z1976 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u7 Z695 7),(R u96 Z1413 96),(R (R Z2275 u112 112) u124 124),Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3937 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z926,(R u1 Z1653 1),Z2560⟩,⟨⟨(R u65 Z396 65),Z4017,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1127 7),Z1848,(R u120 Z2782 120)⟩,⟨⟨Z563,Z4118,Z563,Z563⟩,(R Z1319 u122 122),(R Z2034 u56 56),Z3375⟩,⟨(R u71 Z732 71),Z1460,(R Z2326 u125 125),Z3651⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3955,(R u6 Z262 6),(R u6 Z262 6)⟩,Z999,Z1705,(R Z2591 u122 122)⟩,⟨⟨Z442,Z4039,Z442,Z442⟩,(R u120 Z1193 120),Z1890,(R u120 Z2835 120)⟩,⟨⟨Z613,(R Z4150 u124 124),Z613,Z613⟩,Z1355,Z2135,Z3425⟩,⟨(R u1 Z806 1),Z1491,Z2346,Z3756⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3901,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z860,Z1553,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R u71 Z301 71),Z3981,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1051 u69 69),Z1745,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z500 u43 43),Z4066,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1249 121),(R u70 Z1946 70),(R u121 Z2938 121)⟩,⟨(R u70 Z668 70),Z1390,(R u107 Z2214 107),Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3921,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z894,(R u96 Z1627 96),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4001,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1095 70),(R (R (R Z1820 u44 44) u52 52) u164 164),(R Z2752 u125 125)⟩,⟨⟨Z538,(R Z4089 u127 127),Z538,Z538⟩,Z1286,(R u71 Z1991 71),Z3320⟩,⟨(R u7 Z703 7),Z1428,(R (R Z2297 u61 61) u173 173),Z3609⟩⟩,⟨⟨⟨Z163,Z3941,Z163,Z163⟩,(R Z948 u115 115),(R u65 Z1673 65),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u65 Z408 65),Z4023,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1142 71),Z1852,(R u120 Z2791 120)⟩,⟨⟨Z575,(R Z4132 u112 112),Z575,Z575⟩,Z1327,(R u120 Z2049 120),Z3382⟩,⟨Z752,Z1468,Z2330,Z3689⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3961,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1003,Z1716,(R u51 Z2613 51)⟩,⟨⟨Z450,(R Z4045 u124 124),Z450,Z450⟩,(R u96 Z1200 96),(R Z1901 u69 69),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨Z622,(R Z4160 u126 126),Z622,Z622⟩,Z1365,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3445⟩,⟨(R u65 Z824 65),(R Z1505 u32 32),Z2360,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3905,(R u65 Z25 65),(R u65 Z25 65)⟩,Z870,(R u96 Z1562 96),Z2450⟩,⟨⟨(R u71 Z309 71),Z3985,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),(R u51 Z1758 51),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u107 Z507 107),Z4072,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1257 121),Z1952,Z3178⟩,⟨(R u70 Z676 70),(R Z1400 u32 32),(R u107 (R Z2218 u105 105) 107),Z3547⟩⟩,⟨⟨⟨Z88,Z3925,Z88,Z88⟩,Z898,(R u128 (R u96 Z1632 96) 128),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z370 1),(R Z4009 u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1105,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2760⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4106,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),Z3325⟩,⟨(R u71 Z717 71),Z1439,(R (R Z2302 u61 61) u173 173),Z3632⟩⟩,⟨⟨⟨Z189,Z3945,Z189,Z189⟩,(R Z972 u148 148),(R u65 Z1685 65),Z2574⟩,⟨⟨Z424,(R Z4029 u124 124),Z424,Z424⟩,(R u71 Z1152 71),(R Z1875 u5 5),(R u51 Z2817 51)⟩,⟨⟨Z579,(R Z4138 u126 126),Z579,Z579⟩,Z1339,(R u57 Z2074 57),Z3388⟩,⟨(R u96 Z777 96),(R Z1478 u125 125),Z2335,Z3699⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3965,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1025 u5 5),Z1722,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z457,Z4049,Z457,Z457⟩,Z1216,(R u6 Z1915 6),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z633,(R (R Z4167 u126 126) u127 127),Z633,Z633⟩,Z1371,Z2161,Z3472⟩,⟨(R u65 Z832 65),Z1512,(R (R Z2379 u112 112) u126 126),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3909,(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1571,(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u71 Z313 71),Z3991,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),(R u107 Z1777 107),Z2738⟩,⟨⟨(R u107 Z516 107),Z4078,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1263,(R u7 Z1968 7),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z686,(R u96 Z1406 96),(R u107 Z2251 107),Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3933 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u51 Z913 51),(R u1 Z1644 1),Z2541⟩,⟨⟨(R u1 Z379 1),(R Z4013 u127 127),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),Z1839,Z2771⟩,⟨⟨Z556,(R Z4112 u127 127),Z556,Z556⟩,Z1312,Z2005,Z3352⟩,⟨(R u71 Z726 71),(R (R Z1454 u61 61) u157 157),Z2317,Z3642⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3949,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z977 u52 52) u148 148),Z1696,Z2586⟩,⟨⟨Z433,Z4033,Z433,Z433⟩,Z1158,Z1883,Z2821⟩,⟨⟨Z607,(R (R Z4144 u112 112) u124 124),Z607,Z607⟩,(R (R Z1347 u59 59) u155 155),Z2117,Z3415⟩,⟨(R u1 Z798 1),Z1486,Z2341,Z3746⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3973 u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1034,Z1730,Z2689⟩,⟨⟨Z466,(R Z4055 u112 112),Z466,Z466⟩,(R u57 Z1226 57),(R u6 Z1923 6),(R u128 (R u120 Z2902 120) 128)⟩,⟨(R u6 Z647 6),Z1375,(R (R Z2167 u105 105) u122 122),Z3491⟩,⟨Z840,(R Z1532 u126 126),Z2386,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445588 ok2445588)
