import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2457897 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 140203773452495) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1785991) (lf 11476983971) (lf 11476983971)) (lf 12685058205) (lf 121510733373595)) (node (node (lf 647199) (lf 140754468700348) (lf 647199) (lf 647199)) (node (lf 8560118009301034123428) (lf 128654135607336) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 9371954918371161194702)) (node (node (lf 1237015) (lf 3293455) (lf 1237015) (lf 1237015)) (node (lf 16040452267) (lf 136355146301546) (lf 16040452267) (lf 16040452267)) (lf 981897982156300482) (lf 130307497681061)) (node (node (lf 2214830101) (lf 3342687) (lf 2214830101) (lf 2214830101)) (lf 3825639449) (lf 51132995625029) (lf 131407546245323))) (node (node (node (lf 1089541) (lf 17248919729) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044227608580) (lf 10201735192) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12819325103) (lf 12839492374438441746460)) (node (node (lf 401425) (lf 140203773386943) (lf 401425) (lf 401425)) (node (lf 129204227498147) (lf 117660227125306) (lf 129204227498147) (lf 129204227498147)) (lf 8412670172895966150788) (lf 141302345490649)) (node (node (lf 963857191810515078) (lf 3277089) (lf 963857191810515078) (lf 963857191810515078)) (lf 1466419) (lf 14832738507) (lf 495452590436827174)) (node (node (lf 8117414157133615939732) (lf 139269) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622825) (lf 120960574849172) (lf 59930565189677))) (node (node (node (lf 1368199) (lf 2023603) (lf 1368199) (lf 1368199)) (node (lf 1368103) (lf 15302008932) (lf 1368103) (lf 1368103)) (lf 17248542897) (lf 139103053717661)) (node (node (lf 10403094675) (lf 17249050873) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 138552693194836) (lf 7315267629) (lf 7315267629)) (lf 8486466157489704943750) (lf 6778806339)) (node (node (lf 119307817394327) (lf 3178813) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 6375989319) (lf 9076870068535266164902)) (node (node (lf 12819095707) (lf 1785861) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 135804653068487) (lf 16980484325))) (node (node (node (lf 1286289) (lf 1153058410315186360) (lf 1286289) (lf 1286289)) (node (lf 1035923583015338118) (lf 14630977560) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1153024871049330848) (lf 123710025195735)) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 17047437438) (lf 3288719399) (lf 3288719399)) (lf 1044949476048404616) (lf 15772442787)) (node (node (lf 1270046982769180699) (lf 3195211) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 846777897163571348) (lf 14027448525) (lf 136904835899561)) (node (node (lf 15100813469) (lf 1187847) (lf 15100813469) (lf 15100813469)) (lf 68723570860077) (lf 16711885015) (lf 13503516619794991923246)))) (node (node (node (node (lf 548899) (lf 17248936173) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 15301927012) (lf 15235113123) (lf 15235113123)) (lf 139100905971885) (lf 999920078253801626)) (node (node (lf 1433745) (lf 69826438225983) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034107016) (lf 102266661453876) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11953868503918561476612) (lf 9371954918370892693662)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 139654620758136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448843) (lf 1062977070778040516)) (node (node (lf 6241361941) (lf 3342701) (lf 6241361941) (lf 6241361941)) (lf 8120639513) (lf 50583239802948) (lf 131407411962059))) (node (node (node (lf 565253) (lf 15638077617) (lf 565253) (lf 565253)) (node (lf 99517413499043) (lf 12080783412) (lf 99517413499043) (lf 99517413499043)) (lf 17114325151) (lf 123709890977949)) (node (node (lf 1450129) (lf 1153061708313116862) (lf 1450129) (lf 1450129)) (node (lf 129205167055019) (lf 126456320278586) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 141302345474265)) (node (node (lf 31338296188951) (lf 3309861) (lf 31338296188951) (lf 31338296188951)) (lf 3557187603) (lf 15906513101) (lf 128108608643271)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 1531963) (lf 52232641470487) (lf 68726792429613))) (node (node (node (lf 9740061023700435124228) (lf 16712130791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628003282983) (lf 15704662122) (lf 56628003282983) (lf 56628003282983)) (lf 17248526521) (lf 9298154428528259072156)) (node (node (lf 12013756563) (lf 17249050849) (lf 12013756563) (lf 12013756563)) (node (lf 11879686315) (lf 125358687682646) (lf 11879686315) (lf 11879686315)) (lf 14564335815) (lf 6913024035)) (node (node (lf 119307817394325) (lf 3277119) (lf 119307817394325) (lf 119307817394325)) (lf 33538661720085) (lf 14027448519) (lf 15638257893)) (node (node (lf 14966841503) (lf 15301640197) (lf 14966841503) (lf 14966841503)) (lf 105015911276699) (lf 1108007568621101254) (lf 16980484269))) (node (node (node (lf 1417349) (lf 2072701) (lf 1417349) (lf 1417349)) (node (lf 252227970163589156) (lf 128653061865496) (lf 252227970163589156) (lf 252227970163589156)) (lf 5570601027) (lf 123710025162959)) (node (node (lf 117108257235091) (lf 3211529) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243499) (lf 136354475212896) (lf 4228243499) (lf 4228243499)) (lf 1663051) (lf 59930162520101)) (node (node (lf 102814874558611) (lf 3211601) (lf 102814874558611) (lf 102814874558611)) (lf 4228325415) (lf 15101206735) (lf 1908905)) (node (node (lf 2617548835) (lf 10201653272) (lf 2617548835) (lf 2617548835)) (lf 11658617006051033448476) (lf 136904298930389) (lf 16040943823)))) (node (node (node (node (lf 1597573) (lf 16040927441) (lf 1597573) (lf 1597573)) (node (lf 55528088969251) (lf 15704580202) (lf 55528088969251) (lf 55528088969251)) (lf 4228341807) (lf 53332555767885)) (node (node (lf 1695879) (lf 69826371108926) (lf 1695879) (lf 1695879)) (node (lf 58827831861283) (lf 123157382692916) (lf 58827831861283) (lf 58827831861283)) (lf 15369543875) (lf 53332622934096)) (node (node (lf 84023517438318590189256710) (lf 3277079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11879702701) (lf 5436448837) (lf 1062975421309026468)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 121510599237829) (lf 1071986469458690250))) (node (node (node (lf 1613957) (lf 1153052362329948336) (lf 1613957) (lf 1613957)) (node (lf 125905692598437) (lf 14228267092) (lf 125905692598437) (lf 125905692598437)) (lf 12819341497) (lf 139103053766861)) (node (node (lf 1812111379) (lf 141304359002337) (lf 1812111379) (lf 1812111379)) (node (lf 1053944579064430763) (lf 139650460008506) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 14430036163) (lf 8302034753247350751392)) (node (node (lf 252219172996694024) (lf 3162411) (lf 252219172996694024) (lf 252219172996694024)) (lf 3959840803) (lf 8707854109071898132676) (lf 131407143526599)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 279256166205636650) (lf 51682885648406) (lf 16980484331))) (node (node (node (lf 368657) (lf 16577781975) (lf 368657) (lf 368657)) (node (lf 88859811084653856798556166) (lf 16912621692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12416589985) (lf 69825498701911)) (node (node (lf 46730922074131) (lf 2105569) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686309) (lf 138552827412566) (lf 11879686309) (lf 11879686309)) (lf 15637995657) (lf 15504023779)) (node (node (lf 7969714099905612644488) (lf 3195205) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 252230719546621972) (lf 14966972619) (lf 15638257833)) (node (node (lf 53328528777241) (lf 15704342533) (lf 53328528777241) (lf 53328528777241)) (lf 855787295844221082) (lf 1108007568553853078) (lf 1957999))) (node (node (node (lf 1679533) (lf 8389361724) (lf 1679533) (lf 1679533)) (node (lf 252227970163572744) (lf 98967321215016) (lf 252227970163572744) (lf 252227970163572744)) (lf 3615931174303144902723) (lf 140202833862815)) (node (node (lf 99516339658901) (lf 3244301) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 128658162139236) (lf 7449600047) (lf 7449600047)) (lf 129206509478091) (lf 59380406698020)) (node (node (lf 120407194820755) (lf 3277139) (lf 120407194820755) (lf 120407194820755)) (lf 4228177943) (lf 1843409) (lf 61030211084331)) (node (node (lf 3422871587) (lf 12080701492) (lf 3422871587) (lf 3422871587)) (lf 12685107357) (lf 136903762026649) (lf 16040911023)))) (node (node (node (node (lf 1335443) (lf 17248919785) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 16912539772) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 68725987057693)) (node (node (lf 927837191354318982) (lf 141304358887647) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 96218878664867) (lf 136351522422836) (lf 96218878664867) (lf 96218878664867)) (lf 14295867589) (lf 53332488618016)) (node (node (lf 118208171532435) (lf 3277083) (lf 118208171532435) (lf 118208171532435)) (lf 11879686313) (lf 7315497029) (lf 61029808365607)) (node (node (lf 14832378013) (lf 57349) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 120960776315076) (lf 1071985919098699946))) (node (node (node (lf 319495) (lf 811059) (lf 319495) (lf 319495)) (node (lf 8412490009117514285188) (lf 1786001) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819308721) (lf 123709890928797)) (node (node (lf 5570224147) (lf 17249067257) (lf 5570224147) (lf 5570224147)) (node (lf 3020251173) (lf 125358553464916) (lf 3020251173) (lf 3020251173)) (lf 15503909063) (lf 9445746396616225063072)) (node (node (lf 101715094462613) (lf 3309867) (lf 101715094462613) (lf 101715094462613)) (lf 12148170899) (lf 7449747535) (lf 9076870068535266394310)) (node (node (lf 10805829783) (lf 14227767301) (lf 10805829783) (lf 10805829783)) (lf 279255615845777434) (lf 135804653084887) (lf 130307900350669))) (node (node (node (lf 368669) (lf 136905775325369) (lf 368669) (lf 368669)) (node (lf 127005338427555) (lf 98966247473176) (lf 127005338427555) (lf 127005338427555)) (lf 1153025970829459632) (lf 69825364418639)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218149) (lf 15436824678) (lf 15906218149) (lf 15906218149)) (lf 15637979273) (lf 15772475619)) (node (node (lf 7969822190145161560200) (lf 3211591) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103916265447573) (lf 16040845519) (lf 16712016101)) (node (node (lf 10805829785) (lf 16912449541) (lf 10805829785) (lf 10805829785)) (lf 1548349) (lf 119311441764505) (lf 69826438324303))) (node (node (node (lf 647185) (lf 141304224522429) (lf 647185) (lf 647185)) (node (lf 101716705222823) (lf 14631108648) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 6641530511650192507012) (lf 3162383) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 128658296356966) (lf 12819243183) (lf 12819243183)) (lf 120410416439491) (lf 130307766132963)) (node (node (lf 981871590655615122) (lf 3342685) (lf 981871590655615122) (lf 981871590655615122)) (lf 34088618868758) (lf 5839151171) (lf 495455339820105770)) (node (node (lf 11208532131) (lf 14228185172) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 16711884953) (lf 131407411994831))))) (node (node (node (node (node (lf 286725) (lf 140203773452463) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 15033171975) (lf 12013854883) (lf 12013854883)) (lf 16980091061) (lf 122610245001371)) (node (node (lf 647215) (lf 139104060407996) (lf 647215) (lf 647215)) (node (lf 8560081976655523119240) (lf 136350717116456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412128323) (lf 8265145767599913156766)) (node (node (lf 1677910035) (lf 3326223) (lf 1677910035) (lf 1677910035)) (node (lf 12819226791) (lf 138554169589866) (lf 12819226791) (lf 12819226791)) (lf 1053955576194228418) (lf 125909316706469)) (node (node (lf 4093911069) (lf 3309923) (lf 4093911069) (lf 4093911069)) (lf 8120639541) (lf 51132995624981) (lf 130307900334283))) (node (node (node (lf 73733) (lf 15906513073) (lf 73733) (lf 73733)) (node (lf 95119098552483) (lf 11274616849) (lf 95119098552483) (lf 95119098552483)) (lf 12819325087) (lf 123709890978005)) (node (node (lf 663569) (lf 1153061708850118878) (lf 663569) (lf 663569)) (node (lf 129205167038635) (lf 14631256122) (lf 129205167038635) (lf 129205167038635)) (lf 1630279) (lf 123710025179297)) (node (node (lf 1253401) (lf 3178789) (lf 1253401) (lf 1253401)) (lf 434227) (lf 15906480331) (lf 56631426072614)) (node (node (lf 1302559) (lf 1187845) (lf 1302559) (lf 1302559)) (lf 16711622809) (lf 990910679573102740) (lf 68726792478797))) (node (node (node (lf 1630343) (lf 1859763) (lf 1630343) (lf 1630343)) (node (lf 2751782947) (lf 15435874321) (lf 2751782947) (lf 2751782947)) (lf 17248542881) (lf 9298167940976811344076)) (node (node (lf 12013707411) (lf 17249050873) (lf 12013707411) (lf 12013707411)) (node (lf 4094009381) (lf 139652204838996) (lf 4094009381) (lf 4094009381)) (lf 14027382981) (lf 6778806307)) (node (node (lf 119309428007063) (lf 3195197) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 7449731143) (lf 9076870067985174806694)) (node (node (lf 14966579355) (lf 1785989) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 122609976533143) (lf 15906676941))) (node (node (node (lf 1417361) (lf 1153058410315055288) (lf 1417361) (lf 1417361)) (node (lf 1384489) (lf 123155503644696) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 123710025195727)) (node (node (lf 83418980840616371454885892) (lf 3326211) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 125359358771296) (lf 4228259887) (lf 4228259887)) (lf 1044953874094915720) (lf 8634112179769926238370)) (node (node (lf 87421711769747) (lf 3293515) (lf 87421711769747) (lf 87421711769747)) (lf 828761849185206420) (lf 14027448525) (lf 15638241449)) (node (node (lf 15100813465) (lf 1105937) (lf 15100813465) (lf 15100813465)) (lf 68723570860061) (lf 14564384921) (lf 13503584176538449985582)))) (node (node (node (node (lf 9518817198302440767492) (lf 16040960209) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8338730055520019054755) (lf 15435874311) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100905971869) (lf 120960977551514)) (node (node (lf 1695889) (lf 8523726942) (lf 1695889) (lf 1695889)) (node (lf 1400875) (lf 116560312827956) (lf 1400875) (lf 1400875)) (lf 11953940561512599404548) (lf 9371950412022486253726)) (node (node (lf 5838675991) (lf 3277077) (lf 5838675991) (lf 5838675991)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 6241624093) (lf 3211631) (lf 6241624093) (lf 6241624093)) (lf 31339638497305) (lf 50583239802900) (lf 131407411962027))) (node (node (node (lf 1122437) (lf 1153052362330144976) (lf 1122437) (lf 1122437)) (node (lf 125905692565667) (lf 12482723857) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 121510733455565)) (node (node (lf 1712273) (lf 1148553160883421374) (lf 1712273) (lf 1712273)) (node (lf 129205167022243) (lf 128655343566906) (lf 129205167022243) (lf 129205167022243)) (lf 12027664488512300269574) (lf 123709890961569)) (node (node (lf 18143619751945) (lf 3211559) (lf 18143619751945) (lf 18143619751945)) (lf 483379) (lf 14832738501) (lf 128108608643239)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 34638710399019) (lf 47834326425623) (lf 13429720636300764741676))) (node (node (node (lf 11342651529) (lf 16712130775) (lf 11342651529) (lf 11342651529)) (node (lf 6912548903) (lf 16643981329) (lf 6912548903) (lf 6912548903)) (lf 12685025441) (lf 9298167940976408625308)) (node (node (lf 801725406134829203) (lf 17249018081) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 11611234469) (lf 126458199326806) (lf 11611234469) (lf 11611234469)) (lf 15638077639) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3309887) (lf 119309428007061) (lf 119309428007061)) (lf 2213861519564692815892) (lf 14966989007) (lf 128108608659625)) (node (node (lf 8191210140627843104918) (lf 15301910628) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911211163) (lf 999917878962077846) (lf 139104127590605))) (node (node (node (lf 1679493) (lf 68726792364093) (lf 1679493) (lf 1679493)) (node (lf 216195324652584968) (lf 136349643374616) (lf 216195324652584968) (lf 216195324652584968)) (lf 6644342851) (lf 140202833862871)) (node (node (lf 99516339626131) (lf 3227913) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468971) (lf 138553498501216) (lf 7449468971) (lf 7449468971)) (lf 1486230763086635074) (lf 55531981545509)) (node (node (lf 120407060603027) (lf 3342673) (lf 120407060603027) (lf 120407060603027)) (lf 4228276263) (lf 15101206733) (lf 16712016041)) (node (node (lf 2885984291) (lf 11274616839) (lf 2885984291) (lf 2885984291)) (lf 11658900734477227884572) (lf 123709622493337) (lf 16040943791)))) (node (node (node (node (lf 1204359) (lf 16040927409) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 16643981319) (lf 55528894275619) (lf 55528894275619)) (lf 4228341791) (lf 68725987057749)) (node (node (lf 1433759) (lf 69826371108926) (lf 1433759) (lf 1433759)) (node (lf 10994520702001000833058) (lf 125356405981236) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 117111747289283) (lf 53332622934048)) (node (node (lf 87421443301523) (lf 3162395) (lf 87421443301523) (lf 87421443301523)) (lf 11879702697) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 14832345243) (lf 3252619) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 121510599237781) (lf 1071986469458690218))) (node (node (node (lf 1105927) (lf 1153052362061512880) (lf 1105927) (lf 1105927)) (node (lf 125906229469349) (lf 14362001425) (lf 125906229469349) (lf 125906229469349)) (lf 12819341489) (lf 139103053766813)) (node (node (lf 3422724115) (lf 17249067261) (lf 3422724115) (lf 3422724115)) (node (lf 1053944578930204834) (lf 117661971955796) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 15503777987) (lf 9445746397716005191840)) (node (node (lf 252219172996677640) (lf 3195179) (lf 252219172996677640) (lf 252219172996677640)) (lf 3959840787) (lf 1695823) (lf 135805726941351)) (node (node (lf 6375596055) (lf 12080685108) (lf 6375596055) (lf 6375596055)) (lf 279256166205636634) (lf 47834259308566) (lf 15906726093))) (node (node (node (lf 630801) (lf 1144050661371723990) (lf 630801) (lf 630801)) (node (lf 96218610196643) (lf 17046683665) (lf 96218610196643) (lf 96218610196643)) (lf 17248493745) (lf 53332690001951)) (node (node (lf 46731190509587) (lf 3162371) (lf 46731190509587) (lf 46731190509587)) (node (lf 12685025453) (lf 139652339056726) (lf 12685025453) (lf 12685025453)) (lf 14564335813) (lf 15772459235)) (node (node (lf 7969822190145161576596) (lf 3227973) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 270245118056103956) (lf 16040714443) (lf 16712016103)) (node (node (lf 10625473221738958618640) (lf 15704563818) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844155546) (lf 123709622509781) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 68726725247036) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 102265856147496) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 122610245099727)) (node (node (lf 117108525703317) (lf 3260685) (lf 117108525703317) (lf 117108525703317)) (node (lf 4058562945784431853606) (lf 136354743648356) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 120410282221763) (lf 55531914428452)) (node (node (lf 120409073901723) (lf 3342675) (lf 120409073901723) (lf 120409073901723)) (lf 34088618967078) (lf 5839167571) (lf 59930565173291)) (node (node (lf 6644097059) (lf 12482723847) (lf 6644097059) (lf 6644097059)) (lf 16980091067) (lf 16711950553) (lf 17114718415)))) (node (node (node (node (lf 1597587) (lf 15906709713) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 17046683655) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 68725718556749)) (node (node (lf 1187857) (lf 141304358756543) (lf 1187857) (lf 1187857)) (node (lf 102816082665643) (lf 138550545711156) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 123710025212121)) (node (node (lf 711652314142883974) (lf 3178785) (lf 711652314142883974) (lf 711652314142883974)) (lf 11879686313) (lf 7315628109) (lf 61029808136231)) (node (node (lf 12684861589) (lf 1105925) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 990910679573102740) (lf 1941613))) (node (node (node (lf 581639) (lf 679987) (lf 581639) (lf 581639)) (node (lf 8412526037914533249156) (lf 15033171985) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12819308705) (lf 139103322218701)) (node (node (lf 5570256915) (lf 17249067233) (lf 5570256915) (lf 5570256915)) (node (lf 4094009387) (lf 126458065109076) (lf 4094009387) (lf 4094009387)) (lf 127007486173379) (lf 1859683)) (node (node (lf 119307280507029) (lf 3178801) (lf 119307280507029) (lf 119307280507029)) (lf 12550824099) (lf 5302214727) (lf 9076870068535266394278)) (node (node (lf 12819112095) (lf 14228168788) (lf 12819112095) (lf 12819112095)) (lf 105016045559987) (lf 122610110881943) (lf 130307900350637))) (node (node (node (lf 630813) (lf 141303956054201) (lf 630813) (lf 630813)) (node (lf 783718705347707014) (lf 102264782405656) (lf 783718705347707014) (lf 783718705347707014)) (lf 1153025970829459616) (lf 69825364418591)) (node (node (lf 46732801155093) (lf 3227907) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906349229) (lf 15705260138) (lf 15906349229) (lf 15906349229)) (lf 15638143185) (lf 15504007363)) (node (node (lf 1269787) (lf 3227975) (lf 1269787) (lf 1269787)) (lf 101716973625493) (lf 8781650092566125297862) (lf 1908965)) (node (node (lf 123705863954585) (lf 16912523388) (lf 123705863954585) (lf 123705863954585)) (lf 33539064504365) (lf 15101272279) (lf 69826438324271))) (node (node (node (lf 253959) (lf 139104127525053) (lf 253959) (lf 253959)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 15235342531) (lf 140202699612319)) (node (node (lf 7822122132367603810436) (lf 3211535) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 136354877866086) (lf 16040468655) (lf 16040468655)) (lf 129206509461699) (lf 128108474425541)) (node (node (lf 1286173) (lf 3162463) (lf 1286173) (lf 1286173)) (lf 34088216215574) (lf 5839151123) (lf 495455339819909162)) (node (node (lf 11476967587) (lf 14362001415) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 9150593986187843240088) (lf 131407411994799))))) (node (node (node (node (node (lf 548869) (lf 9372022478413690945710) (lf 548869) (lf 548869)) (node (lf 15235080355) (lf 15033491552) (lf 15235080355) (lf 15235080355)) (lf 16980091053) (lf 122060556427466)) (node (node (lf 9961593105864873607174) (lf 1153060608667254972) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118005452542083208) (lf 138549740404776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55531042021443) (lf 9371954918371161194654)) (node (node (lf 47830433718291) (lf 3178773) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040452263) (lf 139653681234026) (lf 16040452263) (lf 16040452263)) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 3825541145) (lf 46734814781461) (lf 130307900334251))) (node (node (node (lf 172037) (lf 17248886993) (lf 172037) (lf 172037)) (node (lf 99517145063587) (lf 11275477032) (lf 99517145063587) (lf 99517145063587)) (lf 17114325179) (lf 123709890977997)) (node (node (lf 1187977) (lf 1153061708850118846) (lf 1187977) (lf 1187977)) (node (lf 102816082649251) (lf 123157785346106) (lf 102816082649251) (lf 102816082649251)) (lf 47834057990211) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3195173) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 14027432133) (lf 60480052314150)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 136901614182553) (lf 1761367) (lf 68726792478765))) (node (node (node (lf 1122313) (lf 16510632114) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 15436226662) (lf 56627600613411) (lf 56627600613411)) (lf 12685090993) (lf 8265136760400524181660)) (node (node (lf 10403111059) (lf 17249050849) (lf 10403111059) (lf 10403111059)) (node (lf 7315234853) (lf 14631485526) (lf 7315234853) (lf 7315234853)) (lf 14564253893) (lf 7181492323)) (node (node (lf 88520954912905) (lf 3277117) (lf 88520954912905) (lf 88520954912905)) (lf 33538661834773) (lf 7449862223) (lf 15638257893)) (node (node (lf 12819095703) (lf 15033171973) (lf 12819095703) (lf 12819095703)) (lf 103916399583387) (lf 135804653068439) (lf 15906676909))) (node (node (node (lf 1679505) (lf 1121531562716496056) (lf 1679505) (lf 1679505)) (node (lf 22542605918217) (lf 125354526933016) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 140202833862875)) (node (node (lf 86321931657363) (lf 3350935) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449485359) (lf 126458870415456) (lf 7449485359) (lf 7449485359)) (lf 1044953874766020744) (lf 1876069)) (node (node (lf 102815008792731) (lf 3342667) (lf 102815008792731) (lf 102815008792731)) (lf 846776247694688404) (lf 15101206735) (lf 2040041)) (node (node (lf 8264866511433774596240) (lf 1187975) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570810925) (lf 136903762043033) (lf 16040943847)))) (node (node (node (node (lf 1204357) (lf 16040960177) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 15436144742) (lf 1351717) (lf 1351717)) (lf 9298010295745849426076) (lf 122060489179290)) (node (node (lf 1302663) (lf 8523726910) (lf 1302663) (lf 1302663)) (node (lf 58827026554915) (lf 117659824472116) (lf 58827026554915) (lf 58827026554915)) (lf 13758931139) (lf 1843297)) (node (node (lf 5838659603) (lf 3211543) (lf 5838659603) (lf 5838659603)) (lf 1369121227842879504) (lf 6241755211) (lf 8707908163813707907236)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 46734747664404) (lf 131407411765419))) (node (node (node (lf 1220741) (lf 1153052362330144944) (lf 1220741) (lf 1220741)) (node (lf 125906229436579) (lf 12483436602) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 139103053766869)) (node (node (lf 1204243) (lf 141304359002361) (lf 1204243) (lf 1204243)) (node (lf 837765199746654370) (lf 136351925076026) (lf 837765199746654370) (lf 837765199746654370)) (lf 12027736546106338197510) (lf 123709890896033)) (node (node (lf 252219172996694036) (lf 3227943) (lf 252219172996694036) (lf 252219172996694036)) (lf 417827) (lf 15906480325) (lf 135805726957799)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 33539064487979) (lf 52232641372183) (lf 13429788191944845393964))) (node (node (node (lf 6198790635083801870468) (lf 17114783975) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 6912532515) (lf 16644186232) (lf 6912532515) (lf 6912532515)) (lf 17248526513) (lf 1826911)) (node (node (lf 1220629) (lf 2105593) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 128657222615126) (lf 12684992683) (lf 12684992683)) (lf 14027382921) (lf 7181459491)) (node (node (lf 119309428072601) (lf 3350935) (lf 119309428072601) (lf 119309428072601)) (lf 270246767524986916) (lf 16040730831) (lf 16712016103)) (node (node (lf 1318945) (lf 15435874309) (lf 1318945) (lf 1318945)) (lf 102816351084699) (lf 1108007568621101206) (lf 139104127590573))) (node (node (node (lf 1417373) (lf 8389492828) (lf 1417373) (lf 1417373)) (node (lf 252224121671548936) (lf 138548666662936) (lf 252224121671548936) (lf 252224121671548936)) (lf 5033746499) (lf 123710025162911)) (node (node (lf 117108525670547) (lf 3178765) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243495) (lf 139653010145376) (lf 4228243495) (lf 4228243495)) (lf 1486246156383649867) (lf 59930162274341)) (node (node (lf 120409073885339) (lf 3162451) (lf 120409073885339) (lf 120409073885339)) (lf 4228276247) (lf 1712333) (lf 1925227)) (node (node (lf 6644080675) (lf 11275395112) (lf 6644080675) (lf 6644080675)) (lf 12685107381) (lf 16711885013) (lf 17114718439)))) (node (node (node (node (lf 1335431) (lf 17248936145) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 16644104312) (lf 29140078370853) (lf 29140078370853)) (lf 8523341883) (lf 53332555767837)) (node (node (lf 1695903) (lf 141304358953183) (lf 1695903) (lf 1695903)) (node (lf 10994736874783114616866) (lf 126455917625396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 436900847076114464)) (node (node (lf 118207768879251) (lf 3195163) (lf 118207768879251) (lf 118207768879251)) (lf 11879702697) (lf 7315529805) (lf 1892455)) (node (node (lf 10805813397) (lf 3187075) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 119311307415701) (lf 1071986469458493610))) (node (node (node (lf 73735) (lf 1153051262549885104) (lf 73735) (lf 73735)) (node (lf 125906229502117) (lf 14362484822) (lf 125906229502117) (lf 125906229502117)) (lf 12819341473) (lf 123709890928845)) (node (node (lf 5570207763) (lf 17249067257) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064422562) (lf 14631469140) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 14430101703) (lf 9445746397716005126304)) (node (node (lf 88520954929301) (lf 3244331) (lf 88520954929301) (lf 88520954929301)) (lf 12550840499) (lf 5436465223) (lf 131407143297191)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 279256166205571098) (lf 51682885550102) (lf 15906726061))) (node (node (node (lf 237573) (lf 2039929) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 17046839422) (lf 127004935774371) (lf 127004935774371)) (lf 17248428193) (lf 69825498701903)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (node (lf 15906250925) (lf 15034171488) (lf 15906250925) (lf 15906250925)) (lf 15638077637) (lf 15369789635)) (node (node (lf 7969822186296669536392) (lf 3342661) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524872212) (lf 14966972615) (lf 136904835915945)) (node (node (lf 10625756950164884652048) (lf 16643981317) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 846779546229620890) (lf 14564384981) (lf 61030076833871))) (node (node (node (lf 253969) (lf 68726725247036) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 140202699612375)) (node (node (lf 117110136316053) (lf 3293453) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702699) (lf 138553766936676) (lf 11879702699) (lf 11879702699)) (lf 129206375243971) (lf 486444291670442020)) (node (node (lf 120409073868947) (lf 3195229) (lf 120409073868947) (lf 120409073868947)) (lf 34088618967062) (lf 5704933443) (lf 61030076801067)) (node (node (lf 6644129827) (lf 12483354682) (lf 6644129827) (lf 6644129827)) (lf 103916399665325) (lf 15101272217) (lf 17114718383)))) (node (node (node (node (lf 1597603) (lf 15906709681) (lf 1597603) (lf 1597603)) (node (lf 88253503491431971867082756) (lf 17046757502) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 68725718556701)) (node (node (lf 139273) (lf 140204310388959) (lf 139273) (lf 139273)) (node (lf 129204361732267) (lf 139650057355316) (lf 129204361732267) (lf 129204361732267)) (lf 15369674949) (lf 123710025212113)) (node (node (lf 963853893275631750) (lf 3211553) (lf 963853893275631750) (lf 963853893275631750)) (lf 1450157) (lf 14027432139) (lf 60480052543558)) (node (node (lf 14832345237) (lf 1089543) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 120960776315028) (lf 68726792478821))) (node (node (node (lf 1122439) (lf 6577340466) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 15033573472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17248542905) (lf 139103322218653)) (node (node (lf 3025491222364862709779) (lf 2105599) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 7315234859) (lf 128657088397396) (lf 7315234859) (lf 7315234859)) (lf 127008023044291) (lf 6913040483)) (node (node (lf 88520954929289) (lf 3211569) (lf 88520954929289) (lf 88520954929289)) (lf 12550824083) (lf 6375989323) (lf 8781695141208057757862)) (node (node (lf 14966595743) (lf 14362001413) (lf 14966595743) (lf 14966595743)) (lf 105016045559979) (lf 135804250415303) (lf 139104127639757))) (node (node (node (lf 630829) (lf 136904835801273) (lf 630829) (lf 630829)) (node (lf 1035920284480454790) (lf 116558433779736) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1153025970829394080) (lf 12913153249393488019486)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (node (lf 8707709976289488486564) (lf 16644784248) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044953874766020804) (lf 15504007331)) (node (node (lf 10404224882845128286226) (lf 3342663) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996881045) (lf 1712209) (lf 15638241449)) (node (node (lf 15100813471) (lf 17046683653) (lf 15100813471) (lf 15100813471)) (lf 33539064504349) (lf 136904298930391) (lf 69826438291535))) (node (node (node (lf 385031) (lf 140754468831452) (lf 385031) (lf 385031)) (node (lf 128105521160359) (lf 125355600674856) (lf 128105521160359) (lf 128105521160359)) (lf 15235375299) (lf 140202699579599)) (node (node (lf 7822230220957683957892) (lf 3244303) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11745452199) (lf 138553901154406) (lf 11745452199) (lf 11745452199)) (lf 129207314800843) (lf 128108474425509)) (node (node (lf 4093878299) (lf 3277151) (lf 4093878299) (lf 4093878299)) (lf 1515577) (lf 12470386349580669698066) (lf 486447590205374506)) (node (node (lf 12013838499) (lf 14362402902) (lf 12013838499) (lf 12013838499)) (lf 139100906021021) (lf 122610379350219) (lf 140203773485263))))) (node (node (node (node (node (lf 286739) (lf 16040960233) (lf 286739) (lf 286739)) (node (lf 12013887651) (lf 15301640199) (lf 12013887651) (lf 12013887651)) (lf 16980091037) (lf 122060556427418)) (node (node (lf 1302673) (lf 2089087) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034123400) (lf 139649252048936) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042086981) (lf 9371954918371161129118)) (node (node (lf 2080579607) (lf 3195157) (lf 2080579607) (lf 2080579607)) (node (lf 16040583343) (lf 138555109113976) (lf 16040583343) (lf 16040583343)) (lf 1679437) (lf 130307497435301)) (node (node (lf 4093878293) (lf 3309933) (lf 4093878293) (lf 4093878293)) (lf 8120639529) (lf 51132995510293) (lf 130307900137643))) (node (node (node (lf 303109) (lf 17248886961) (lf 303109) (lf 303109)) (node (lf 125905424130211) (lf 12080021521) (lf 125905424130211) (lf 125905424130211)) (lf 17114325167) (lf 139103322218715)) (node (node (lf 1319057) (lf 1153061708849987774) (lf 1319057) (lf 1319057)) (node (lf 129204361715875) (lf 125356808634426) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 141302345490593)) (node (node (lf 18143619768329) (lf 3227941) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 14832771277) (lf 495452590436827174)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 52232641470535) (lf 68726792429645))) (node (node (node (lf 9739988966106397196292) (lf 17114800375) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154452519) (lf 15704342545) (lf 3154452519) (lf 3154452519)) (lf 12685090977) (lf 9298167940976811344028)) (node (node (lf 12013723795) (lf 2105597) (lf 12013723795) (lf 12013723795)) (node (lf 7315365933) (lf 123159664394326) (lf 7315365933) (lf 7315365933)) (lf 15637995717) (lf 6913024067)) (node (node (lf 101715631349909) (lf 3162431) (lf 101715631349909) (lf 101715631349909)) (lf 29140480991253) (lf 14027448523) (lf 136904835916005)) (node (node (lf 14966579351) (lf 15033475168) (lf 14966579351) (lf 14966579351)) (lf 105015911276715) (lf 135804116066455) (lf 16980484301))) (node (node (node (lf 1286277) (lf 1153058409375531192) (lf 1286277) (lf 1286277)) (node (lf 2066251531580122365960) (lf 126454038577176) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 5033730115) (lf 123710025195679)) (node (node (lf 99516071190675) (lf 3178761) (lf 99516071190675) (lf 99516071190675)) (node (lf 3154468903) (lf 128657893703776) (lf 3154468903) (lf 3154468903)) (lf 1044953874766004360) (lf 59930162520133)) (node (node (lf 120407194837147) (lf 3178833) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163456660) (lf 1712335) (lf 16712016041)) (node (node (lf 1335331) (lf 10200743943) (lf 1335331) (lf 1335331)) (lf 68723570810909) (lf 15101272277) (lf 17114718443)))) (node (node (node (node (lf 1335429) (lf 17248936169) (lf 1335429) (lf 1335429)) (node (lf 29139809902627) (lf 15704342535) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 1810525)) (node (node (lf 1433735) (lf 8523595838) (lf 1433735) (lf 1433735)) (node (lf 58827831894059) (lf 14631206964) (lf 58827831894059) (lf 58827831894059)) (lf 14295802051) (lf 53332690051105)) (node (node (lf 5838725143) (lf 3227927) (lf 5838725143) (lf 5838725143)) (lf 11879702701) (lf 7315497035) (lf 1044961022799544484)) (node (node (lf 10537361557) (lf 3309935) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 50583239688212) (lf 129207851638955))) (node (node (node (lf 1351813) (lf 1071986469257216176) (lf 1351813) (lf 1351813)) (node (lf 99517413531813) (lf 14227767313) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 121510733455517)) (node (node (lf 1543675923) (lf 17249067261) (lf 1543675923) (lf 1543675923)) (node (lf 1053937981860438178) (lf 138550948364346) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13893165251) (lf 9445746397716005191888)) (node (node (lf 252215324504653832) (lf 3309863) (lf 252215324504653832) (lf 252215324504653832)) (lf 417811) (lf 15906611405) (lf 131407277777063)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 33539064422427) (lf 51682885648454) (lf 15906726117))) (node (node (node (lf 237585) (lf 17114783959) (lf 237585) (lf 237585)) (node (lf 6912598055) (lf 16912449553) (lf 6912598055) (lf 6912598055)) (lf 17248526497) (lf 53332690001999)) (node (node (lf 29138736029715) (lf 17249018081) (lf 29138736029715) (lf 29138736029715)) (node (lf 15906218155) (lf 136353804124246) (lf 15906218155) (lf 15906218155)) (lf 15638143175) (lf 106993846205060452603936802)) (node (node (lf 6789122479188201341064) (lf 3178821) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986900) (lf 13893198023) (lf 1908967)) (node (node (lf 53328528793625) (lf 15436128358) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844221098) (lf 1108004270018969750) (lf 9298226494919463764140))) (node (node (node (lf 1679517) (lf 8389492796) (lf 1679517) (lf 1679517)) (node (lf 252227970163589128) (lf 139648178307096) (lf 252227970163589128) (lf 252227970163589128)) (lf 5570617411) (lf 140202833862863)) (node (node (lf 117110136283283) (lf 3195149) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449468967) (lf 126459138850916) (lf 7449468967) (lf 7449468967)) (lf 120410416455883) (lf 59380406698052)) (node (node (lf 102815008776339) (lf 3227987) (lf 102815008776339) (lf 102815008776339)) (lf 3422871575) (lf 15101206733) (lf 61030211084387)) (node (node (lf 2886000675) (lf 12080021511) (lf 2886000675) (lf 2886000675)) (lf 12685107373) (lf 14564368537) (lf 16040911055)))) (node (node (node (node (lf 1597575) (lf 16040730801) (lf 1597575) (lf 1597575)) (node (lf 55528357437477) (lf 16912449543) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 68725987057741)) (node (node (lf 1695919) (lf 141304358953151) (lf 1695919) (lf 1695919)) (node (lf 10994736881380318609451) (lf 128654940913716) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 125908377182403) (lf 53332622835744)) (node (node (lf 118208171548823) (lf 3244315) (lf 118208171548823) (lf 118208171548823)) (lf 1450159) (lf 6241755205) (lf 61029808365639)) (node (node (lf 12684894365) (lf 3219847) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 121510330671253) (lf 1062978719843958954))) (node (node (node (lf 188423) (lf 811091) (lf 188423) (lf 188423)) (node (lf 6641602578041397330052) (lf 1785873) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 17248542909) (lf 139103322218709)) (node (node (lf 1812127763) (lf 141304358969569) (lf 1812127763) (lf 1812127763)) (node (lf 1417261) (lf 123159530176596) (lf 1417261) (lf 1417261)) (lf 15503843527) (lf 9445746397715736690848)) (node (node (lf 84122774184073) (lf 3260715) (lf 84122774184073) (lf 84122774184073)) (lf 12148170915) (lf 6376005711) (lf 135805189808295)) (node (node (lf 10805829787) (lf 12483338298) (lf 10805829787) (lf 10805829787)) (lf 270248416591036442) (lf 122610110881991) (lf 139104127639781))) (node (node (node (lf 368645) (lf 136905775456473) (lf 368645) (lf 368645)) (node (lf 127005338443943) (lf 92369177608216) (lf 127005338443943) (lf 127005338443943)) (lf 855787295642878112) (lf 69825498701855)) (node (node (lf 29139004497941) (lf 3195139) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992677) (lf 15302606948) (lf 12684992677) (lf 12684992677)) (lf 15638143173) (lf 15369789603)) (node (node (lf 7969822190145161576584) (lf 3162439) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996995733) (lf 16040714439) (lf 15638257833)) (node (node (lf 10805829789) (lf 16644087928) (lf 10805829789) (lf 10805829789)) (lf 855786745484361882) (lf 136903762043093) (lf 61030076833839))) (node (node (node (lf 385041) (lf 141304224653533) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 117659019165736) (lf 92919941079177) (lf 92919941079177)) (lf 15235326147) (lf 122610245099679)) (node (node (lf 117110136348821) (lf 3326221) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 139653278580836) (lf 11879702695) (lf 11879702695)) (lf 129207314784459) (lf 59380406452260)) (node (node (lf 837756402579759250) (lf 3277149) (lf 837756402579759250) (lf 837756402579759250)) (lf 30789681332246) (lf 5704933395) (lf 495455339820105802)) (node (node (lf 3615787041520735256611) (lf 14227767303) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399665309) (lf 136904298930329) (lf 140203773485287)))) (node (node (node (node (lf 873787397950718084) (lf 17248919761) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274378863047984037892) (lf 10200743953) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 11732696719070832476190) (lf 12839366271999003951132)) (node (node (lf 270353) (lf 140204310257855) (lf 270353) (lf 270353)) (node (lf 102815948431523) (lf 116560715481146) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 141302345490653)) (node (node (lf 963857191877664902) (lf 3244321) (lf 963857191877664902) (lf 963857191877664902)) (lf 1450153) (lf 13758980293) (lf 60480052543526)) (node (node (lf 14832607389) (lf 1106053) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 118761551593620) (lf 59930565189709))) (node (node (node (lf 1237127) (lf 2023651) (lf 1237127) (lf 1237127)) (node (lf 8412526040113757855876) (lf 15301640209) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12819243169) (lf 139103053717709)) (node (node (lf 10134659219) (lf 17249067233) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 136353669906516) (lf 4094042157) (lf 4094042157)) (lf 127008023109831) (lf 7181475939)) (node (node (lf 101715631349911) (lf 3309873) (lf 101715631349911) (lf 101715631349911)) (lf 837768498751226002) (lf 7449731147) (lf 9076843046387410583718)) (node (node (lf 10671579287) (lf 14362386518) (lf 10671579287) (lf 10671579287)) (lf 105016045559963) (lf 135804250415255) (lf 139104127639725))) (node (node (node (lf 9887797121271134814212) (lf 1153058410315186392) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1035923583082487942) (lf 117657945423896) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1153025970560958624) (lf 12913288357932668928030)) (node (node (lf 83417800140907063963435012) (lf 3260675) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 16913219708) (lf 1433647) (lf 1433647)) (lf 972891882010476680) (lf 15772442819)) (node (node (lf 1270031589472165906) (lf 3162443) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 846777897163571364) (lf 1513254010252525584) (lf 16712016101)) (node (node (lf 10805813401) (lf 17046741118) (lf 10805813401) (lf 10805813401)) (lf 68723570860085) (lf 123709622509721) (lf 69826438291503))) (node (node (node (lf 385055) (lf 140754468831420) (lf 385055) (lf 385055)) (node (lf 6789194545579406164104) (lf 126455112319016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1017924579749298371) (lf 140202699579551)) (node (node (lf 7822230220957885309060) (lf 3260687) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226795) (lf 139653412798566) (lf 12819226795) (lf 12819226795)) (lf 129207314768067) (lf 130307497681093)) (node (node (lf 6241361947) (lf 3318163) (lf 6241361947) (lf 6241361947)) (lf 3825639465) (lf 1744981) (lf 495454789460115498)) (node (node (lf 15235063971) (lf 1785863) (lf 15235063971) (lf 15235063971)) (lf 12685058221) (lf 122610379350171) (lf 140203773485231))))))
set_option maxRecDepth 524288 in
private def p2457897 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8cc624400380ae0154001888d111e2f3c3ef87d311f223ec46a88d911a2250449989c5052a1a3c43883e906560ee25f9cbf311a227125ecc88b0bb62f625f9c023004a2edc4ea838902660734080802718aa223c2078371082a26d41f68bf318af0e4c18f845698ab00a4012864d0d1e163c4dc897d8baa1732472c08511ca240a470c8ff11c225f432e43af909e0eba5dbc10b176d314e1ef83b298a3163c4dc4c4f90861e4a626c1750c19312e4e68c49925a27225dbc9bd176e17841be884b10ca1dac1c289ac976f26f42f08bb6988f20ec2c64bb7919a2edc4de4c45938219d42e64bb79096306c4d88323176d310e32685d098830fe44414c3f82ea0f5a61ec7c300e530ee201888098731ebc4174c378fba222a000c10b000130d624e870898671f0c41a4c318f8e3072617c6bd0e3930b635e8722985720044514c298da2309e25c8738984b0c0c04c4c238e9a217a000c0011379308632a86970a7314e44454c1b872e218a5eac6610b992ede4258027004a2edc431400197aa000460d837d070a0e244d689d51096307e3b58860983b1f240394bd5800200a40128c1b070a0e041c489ad1362275446788c3138a27645ea812913712f5642585d717a9306e012802302652e0e4258b82983319ac4534c178eca217a393c7d30e4d305624c8598922726544894c13911e15144464c1187b22202607c33507a124564cb8914981b229c33a89c08003042c0004c0b8ca2223a604c5af0a86222a603c31f08bd301613389ac980700a40128bfc98031d8c3854bff893e01ca5fec5730b192fee33984fd0c192fe6249859897ef268c01088b3110221fc31f864117eb1f340394bf384da26b25f8c75517df0e8443041298c26163a000c001025226f25dac64d11152cde3f688a4825304a4080840f02b6009c012836d166e213c4ee8415136a2c6c5da4b37804e009459b8bb497db18fc43e4b37881e056c59b89dd082a2c6c4da4b37881e07340ad89c11346266c33a86070c1a17440e588ab08f214842a78b370a052fae2eb886297d319344474be7872e21825f2c5e110bd2f8e013802517c30c8c1a84bdf87422f763b58bc497b7109458d4bd58ed62372000c00102522f525ecc64d0b992f565ea89ad17af009c011826c979f26844cc888f111a15145e74bd586e60c8441c8323065626c45e3c9b507260fb45e389c904660d7a5e9c31f08c10006085800097a313fc3064bcf8fbe02125e6c3a117970c7c1434bb1880a01ca000cbb1025206ac080836f06e200025e2c84b173b178443248dd873621921d7c5cd0cc22702000c9bd135a09040138025000221444e6892d13920c7c3ae835113620d2e1c98233050100064de89ad0482009c0128001136a0d2c5ce89cd125a27241a889b107260fb446e4001937a26b41208027004a00041d78b9d139a0ec41a883d913620e4c49688dd139124b635e8bc691bb266c010823306be210c19c83370e1e124400f43af935a0d2e1208bc4800326f44d6824100ae2684001899905ce0ebc1a589b10726000404288fb11fa236446e8933125a0a5412886c5178e2724119876317930c7c1404bc78052009c37949378cea1742000c2e700ae01540018001178e27040af891911c224dc14a86c50faa1c7425185410ba2224c33a89dc978f09045ce89cc978b2e744e68029004e1d8c4e48bc38d7a1bca5e0c99312592ec60858bb0977f0c945dec027004a0d425ddc4b9173d2ee624e84e6975302145d488fa976f0e5c5dac35113612ece3a3885e97630404120824b139a2e744de4baf8f6e21fa5cec8510052009c01284b9173e26e42c688370de62e725d6c5ed10bd2eae25485af0a8a1c725d4c8d9122a057a5d3c397119a21825d2c4b90e7d2e8e47e8ba19326256a5cfc5d50b9d2e764e486d10e921cfa1a5c027004a0d2a5cdc40308c12e66465885e972f214425c85e10b9d2e564c6893697270c941ef834c97231b1c5c7c57910792e36191837f06a12e2e295807297131af43784b87908e22dc2fb8862970b0ffc0394b698a422da25c1c5d70b992e06387870b0a5a1f140394b758aae2dd25bfc2ab0f312df63f7809896f71f943cc4b79909221125bbc6bf0f3a1dda5bac30701312dce42388b511452dc636e801e96df05b40ba817316de007c14f82a500e613bc04c4b6f82da05cc27984f900e60a6c04c4b6d89fe0aac00f4b6b8a460b3c0394b698a4621f25b3c3c30c0d2d962c484a3090211fa5b1c6dd10892d863f988af11452d7e087810d16b52d7653180db15212d6e126824f162b2c540054b59819a162a5abc34d041a1c425aac0c710892d4e066835096a30f440e48606969f05d43034b4d88460f425a5c10b06e92d261258372968f14bc3c84b4587a221044524b438cf619e404c4b41909a1b644224b278016086c5934b3f8c6201ca59ec3fd0f792cee19d833d003d2ce63c9879905b6148c0394b378ffe1ff404c4b3591f62cce02f88d911dd2cc6469800a965f1b7c27f8796965b1e64595c6df0dc2007a594c00b164f017c469899511d92c9642388ad11452c8e47c899512cd2c86472896a8f7b1efc3de8072963f13f458ec6790c092c6e19a83ed07a12c6620a888c962f12e42e44b15810a235c4cb88fa962723ec0424b1188ee11d43c84b0f81ea167a586c02d0182063c0bb808700e5) (q (ReplayFast.packedGroup 6 0x341c2fe850308f2100c1b28841018e1742687c5d51469343630784810b41342e3cd88829a0f28946838d0988060d92683c9e5134e210c19b8339003e11fc25184bd148a3416125872299ff040c0974cf98e42289410c8a29041a292467f8a510f3a17542f18a3119f20f6443a85db0c2628f267fccff0bc62882681c5750aee2ca267fc721144a0864514820d19fe100c1b385931a03231c4404cff82460864514820d080633e267ec3370672007a67dc6bf0f3e121c3774cf980c2269c1af8367067203ea677c6bf0dde163c2c4879f19f5216e3908a25043228a41088217041a292435f8cef10b633e451a85e50bae288451886ef0f361e743cf8a5119d2183c2c7858919f715d46754cf9949221745188a490d7e1bbc3cd879d14a2334c674485d8d7e15cc66f858d019a0d8a42dca490d7e216c42e86ef19ef02ac0548cf58f3620d2679ca5119e31e744374cef8e422894108821714921afc4f089a30136178451a85ed0be617e45188a3d1442121c242857319d6162c30a805f11da23544698ced80160cbc41e4ceb93c2268c04d80d101b22ca2674c8c110f9339e1fc8ce5945a338e195883c99bf0c8441e472b915a21f2390c20d015202943908a450e5629343aa83a10511333e25184e08e571c84522872b14921d4435f86ef015602a43cd879d106a231c528472b8e4212045228ccf0e55235e4cb88d6999f02ac052875709721382395cccf148a083405480a50e5609043ab82828e5728d410684810dda1cac0858a21073e337a59acb3501093386326869299bf02a4052875705111cae51a8a3d19be288467085b10c9a194452a872b06fa0e641bb832314511cae42680a9014a09fc144872f0e5622ac422840f06420dea670c0a9014e20ec1bb837b06fa0e0c2078a2908ae0f64201886f14a1337e51a80ab014a0e241bb875709c220ec25185b2999f29143ab8481041a02ac05480a505060a241208ccf0bea176c2708a21146a128c2b98cdd821616ca667ca3106fa17ac2e98a21146a042c1bb8323199d038e48280e299b7042c1bb4cd986460dd2390c20d14921afc39088bd14aa1f4c05480a50e3e090466bc7690505143e3bf87790a1e13aa390c0ab01521c843cd8cd58ed220d2669c62d1471334606b834e97fb036c5fe4721841a292435f86ef09021c82667c393145133364f089a30136040c0838b5a8e4302ac05480a50ed220cc14184e10fa20904251872099970a0c3e882410e3d33263138a38998f28d4662c6751471330e3ab8738998323b402f4cbf8c9a1ad265ac64d196932f605480a7117a117265dc42508b932e62f085f9146a288465bc573195532d63028a389967199451c4b3191aa2cc2658c40f07b21172657ca35195b198451c4cab81b6162a654c0db069d329e446888f0a8a195c652c0850fc224044bf898e92bf26544af4ca388ea147c2504bed918e32845d887c717d93286440887f0c8230c2619c56f1865031e063811a9763101c5d84c9f8a5214943844c9d8fe2096439d4c97992e326e31d87cb10f9325e5fa8c969933078431e86b2992f21f443f863d176132565b4850098b312fc62c4c938a5e01cc31e87ce99232144647c01d097a1ce439f87f104b5323629584a099171fc44194c8599021f2c3e68c8499131b443874c8799021f243e38c85967e01cc641c4071101320643e887f080a2cfa63fc5cd0992174263ec1b9038a117259fc633167d31ee2a98547106531e63f98c778ace20ca63ac39f03c6055a639c5f50d6d31c6201836098df12dc39c4c6d8bb2173a587c5ef161d31ae3f88b7c98d312e42e74c678e9e1cea632c497003d30760cc852f1839318e18f845898c312443874be387062f8a62fc22518bb094c1424c5b83f20d7a62cc7ef0e7131563cd870898a31f444454c4984821d0a622c49d0b45303620a8c0a97ef27443ce89c897e70b5c0394bd7893a167a5e7c39d10c52ede2fc8864934317e4431497b8fce2dca4a4c5f910cd250e60189b88003042c00048d991fe26344a44539846630021d7c9971285015e369884480ab18b4441400180022edc4ea838f17c5000e29b853880032edc4ea89b100060e244de89a3004a008c01080011082214442789cd13ba015c4d681330726073402a89d9080621fc440846106c214bc18c819d00e501560e68bb713aa0e2402b89ad020e01544d08bd7111e2f3c47c88d517a6246c1ec81d50d1e21c2000c101176e27544d88003000225ec4ee83af13b2100c440860f11b200a40128bf318a123662018029004a24b44e48bf718a10ebe4de88d9075e2712602c393180d0ebe2ed83ae91b326f409489b917e623642078c0c97e726f45dd89cc92f726c4001897a97a70e4c5e9497b804600945db89d5071226f408081070266073402a89a117ae2234447854518aa075448d88d512f619725ebc0270046103c1b88415136a0fb422e845b06160e4c6024003937a000c46389d88007040400189dd109e22fc4e281291372175462248d98baa2362094c029004a04a246cc3891336008449689c900ae26b41c9823311b22f1c4da83b307b20d7c19c83370b9e12c400f4bc7866a0fb41af48d98712015c4d6832110720cac5e3405784962f5a001c023004a2edc4ea83890266041c4d8800117e6210442889cd00060dc420a8bd7136a26b41f6839306be) (ReplayFast.packedGroup 6 0x192234dc08b010e235434d868891ab019403088d50c96199432448d5946228d42b9864d0c1e022c04389e5134e1a6c51e86831a8e17f42ff8cb9107e210442385fb19ca2d942d88d2b0202033446a80cb03ce007a46ac341024615cc4f089a30b6216bc2c48d2b015e119400588d311aa241406f81810d25339609185730c9a183c4f289a716ca16c46958101019a032c00f81e71aa932e6043808b0d361a0c2fe8a31146a28f46a3864d0c1e27944d38ce5108632e42fd8d571ab60ce45b2801e9ab7048c421864d0c1e27944d38b651676356a5b2c57316ca16ba6adc5730c9a183c0448063145a0ab46aa8d5b14921e5c3db8a410f321f443fb8a450d7a093438f4d5b8d9a338a6abc69b1a8e17ec0918a31146a28f4326860f03ce0cdc6aaca290ae627844d1809b0b6216bc2c48d2b015e043c23280dd0016234c46a891b03a61a4a65cca310c1e32e46ab83371aa9355e45688611086183c4f289a7099e135c23f8d57003d352603189a703fa08da65cca31197235226abc3391aab32e45144ce5908a1aec043808b0d361a0c2ff8a31146a351c2b9864d0152029c4f289a71166355c6aa86d50dae007c6ad85fb19ca052c0a180ca9ab728d45188573010e279403089a71ab60e8c1cb811f01fe032a6adc8b30152029c672c45f084a33926aacd551ab61d945264d5b946228d434d88b31a8e15cc42a85fb1a82290435d80a7014a215c6ac8d5b029e0e545148d5d864620f26adc08713ca04826acc01900361b8a6abc845146228d42b98b410da22dc45208857019604042d84d199a321c8a6aac0ab014a354423d847709c1354605580a50116279403289a7098212842704b7193ca269c36d8b708d371a6c6a3ca31146a351c2b9864d0c1e35446a9cd2f1441354605380a502a203346954d4f87b221c26a6c2191785352e25184de9a930e5c5144d47946219340808d45946a350e2b985b09a8302ac05487e70f6220c2476ca490eca038c35f88ed0de134fe3e8882e9a7b183c35a4d3b8ae6162269cc1ff108934c63e8871c9a5f042c2d84cf7881e223a476c79d19ee2304528485790ae28846988857144234bc52480e310ae288469c80cd1a6a294451885730d7e27844d1809b1a5616343788cfb0c1e1854242879b0f42017c4768ce711aa29544ab8651111616bc3ec87d3095934e669a8a510d7e02ac05485d90bd6164c51a8a3d0de21e6c6738a550ca2222c3e88d37918e20c269ac6bf1a671e743784d318bea28f2697c5e3146934b61cd88609a5715cc2c54d29839e1a5a693c32b1a4b15cc41e4d1d8c4e220242bc8571a39348e281860490af29243ce8a51118e215a690c5030c19215e42b879b14921e7443f8a5099d322bc43f4857949234743ce8a510806215a49bc84f126d339e457887c90af215c52683d9019a038c514838f06a9215e1ec81230dca02ac0548061134e339c68e879b118220d467488570e9a164c07f80fb06ae347e00c801b0dc6211268ec0e31492346e35f86f09a33092c5124d178fa61c7268ac6511115343605480a70112021c430845f108e10ba677c32b06e933863e88cbd84961c7a42ec40f082a117442dc3f314591c863e9871e81c7292435f8721144a0864514885d10b6038c1ec8359080629443ce86ef1a1a21d2071c721144a216c10c8a2901c60e5451040e399c21c84512885b06fa21742bf8219145208441068a490d7e27844d18cef06ca0c8466f85790af6042c1bb800b197a0994469813111aa06040714cef99c21c84512885b10ba03340858cbc99db15e45984cbd86fa04bc13285e7147a0ddc1bc883b081e16c43288cbd14a9216e42e885b149a33842d28721144a0864514820d19da28841c88cef06be0d9c19080cd02160ddc132812e99e7100c5144cef87b21c8451282191452100c6734ced814e029404389e501ea0d8c0a783390241339e6798a4890bb216c6708721144a08645148211042e083452486bf146215cc67d8cdf10ba339c68a835e99cf29243908a25042e084410c8a2910b633845188cfb10ba1afc2b98cdf041a022c0328061134e33b45288ce7144233bc3078d1706ca03ec00d80c10a06182c51c4cef99f633bc2c5848519d5345e524820d0e42289410b8211043228a442d8ce10d7e28c42b98cdf19f6217468acced1a1f100c5284cf9918a21f2676ca3d146233ec2b986bf13c2268c04d8061134e1e7437784850bea2884675858b0c3a017c47688d511a6002c05680fb06ca0f64678485d8d7e28c42b98cdf0b4a083434685fb10ba16242c586ed019a0d8c1b28ce707b221cc528485d8d7e15cc66f89e11346026c309861514a2017c47688d511a6339c42e848519d9339e0a58ce706c933863908a25043228a451a8cf9072a28d45248d0f14623384528879d0bb6344e51e8d078c2621b2670c721144a086410b8211146a33e46878a31144228a4524808b00ca01844d38d0706b203ec00d80ad0182140c67085db14793446462888499c333ec4f089a301363444242800b11a62354476805f0c2a074451c8ce10c19344635f86ef19de1e6c30788829a0f29243908a250432085c1088a351a1e28c45108a290bb628f4683848119de183c6804d078e42289410c8a351a1e28a46838d0188063402683c721144a0864514868d1492083435f808b010e279403280610c8a))) (q (q (ReplayFast.packedGroup 6 0x29545288a390d3601844d389e500ca183c52286a9081e105451688d1147a192c43688710f360f646328ddd1482378c6dd86bb0d8a21146bf8a489bc7022403189a713ca1f443e98a490da636326eec2c707b21054516841b083a103c4f0809b13461af43d38dbb0fba222404288fb132e23bc02f8dc983061a4a6ddc0a9014e115c38f871d0496128c51285d1073e3722632c79b1472291405480a7014a022403189a713ca20fc42083d1079e18040ba8c6514821af43ce8a490f220aac3e8880f04c21c7c1258a2518ae08f41414c65948a295404489a713ca022c6dd8805101e0aac63287089b7702ac054882f0f221d745248a251b0b1b143e98cbc96db01840328d771a311aa66dd810114a2018403286a916da3466468864a96db20fc5228d8714aa28e434d80ab0152183c4368871111a1e6c1ec87d10fa620bc52487910f2618045b685930b96128c3b48d851a312db627f8841134e27940658b6d003e28b40fd8d7106ca28a2354c69b00c201942e686a90baa192a6ddca451b76361c52a8a51147202240318061134e2794032860f11a2192c6bb886d10e222341bc83750f360f643e887d304960c841918a49144a28a41c98d8d06c203bc5954dbb91a2210441f8d8714aa294451c8061134e2794032860f0c9635dc4368871111a0de41ba879b07b21f443e9824b06460cac5248a25145228b43c8879307262db46d7c0ef06c1050e51a8d87028621446b3ca55118e21746d74b9b8152029c5cd41439472189c51e8a351b0e295434d80a9014e359c2e485d10202050c6dd8ddd17370df41c18a29118e2e6a6eec71513c2026c0458065111a0de41ba87d105de09041958ca70e8628b43b68d9916e136ee6c38a550d36359c2e485d10286231c6d7ca4514aa36ec4464d679b0e359c52a8daf0fa237744638cb89bbb29142518d850e3936be52284a31b5e21dc3e08dbb185e29026d7c0ab015234da6c6c8450f221e4c27f82071b5d359e51c869b0112018c4d389e50116019425e8d67108a2cec6e9860d0a061ec43f28793040e0ab26b3c7290e62359a6c3c69b1bba22bc6cd8da5148a361c6d287d1109e1c746c684a31bc304042e84ddd9bba213c51c869b0156029c04389e50116019445d86b71b4a177c3e887ed1b0e1f9c522871d094637842e84ddd909e28e434d808700c2279404580650c9637743e887ed1b0e1f9c522871d094617242e885d91bc3046c6efc01b018a34826eec69b1bb722f46d24dd9996222326ebc78f07ad050e20780a9014e105451683f308ae050c6e44dd5846609fa6e9c08700c203240bb4dd181b6163a6e7c7d10f2537364d389e519fa21126e5c40f1119372604389e51b8f046c0638dc5818a0f426c6c8b3114e2d946c64dc390a22c5a6e0c21906a1366e45787ed1b3536fe05580a513ca022c27284e7091e13026dec33f108936ee05580a90fa21f4c41887b1149132e605580a90112022c6b38cb91069308e4248c229acb02ac05487d1106235943d88db9948a1f4c524485d8152029c42e4db7815602a43cd879d105e1f945244db58fa222326d9c33500ad36c63af8bb9815602945dc4daf96760ab26d6c84f0b9136ae19c88449b531f0405580a911821d6441a4da78da208cc3a5870e9b4b213c4514da38152029c1cb8b9a9b431d6c41a4b5f97220dd45af837296cb0e0c5b28a289b3f23f40424d9d8e8a1c226cdc84d1145366600d81751a41365e24086ee9aff35fc59d4d958f36364e307886c9b231c8c5af85b29b1f04041ba4d7f89fe2cbc1e6860c9af70f6430788709ae30f7c438489d913a1e4234dcd7b117a1a6a439c84307a11a6e3078d71146a35ec34d8a51015602a40538d7f1b1e117c23088a107b220c43cd88729b1f02a4053837d072a2884085887107b211746c6c40f084a33bc5164d7f94a202ac0548a291afe22842128831145a1e6c1ef88749aff294405480a71afd362e12583769b1329243f388309b0f1fb43f38a450d8a29226c2c74f0eb6291435e8a408d3735c434d808b010e18b431b86829b03188c51c4d7b9ae21a6c04580870d12188c3454beb90962faa6b8cd7b198a35c45288a550c9a183c6c04d838d7a341209cc08713ca04e405f811a9b0302a4053888f081e35fe6a7845c9afb2c6c5164d7b998a022c043869f0d0e17fc2fe8d7114a22954326860f1af610f4224808900c6222c447886d0fa210543cd8a2d07a20f4c421833b0f220aba6bdccc51ae2294452a864d0c1e02a4053888f10e235e620783d908ad35de05380a506fa0e0c1c48a291442176407a81589aeb1e6c4364d738bfe0f426b8c69b0116021c31686370d0d35be191834c9adb103c4524d69894634c246ac0cd11a932b6077836491ab12042cf487984322e2234dc06500c21a6c43c866b0cea191243cc8d50c9a01940308a55195a19142fe85ff1ad21ec405580a910f2314441848799ada1ec4044806310f2203c3ca87910412210c1568cf707a135b63d880ab015235ae46388349ad3292452a888b0fa21f4c522874f1acf02ac054883310ee20ba6b2c0ab015223043a688329ac723046b0c76517cb212c5f24d5f8f361bba6adcba30109355e05580a509721d4c2f084e49aab08346a3c0db06a1339635e8cbc995b32b434d4cb98f6220125b2c0a9014e0df45cd48d58d360194030864b0cc2) (ReplayFast.packedGroup 6 0x2acc3b488bd15860c7c72e4e5f8fa6222a72ec8d1156e231c56089f9145e27dc51889bb1cb60f641f8844f07de21c467880731c4e183c55e87eb156a38bc27b86049cb7395c22b8841167607342588c210ba21934445888f0d2e1a4c3ef841d0a262c8e2af8b23010938be4fc8a311c5e026433b8ab49cb30aac1e74e559082395272bc3d11c72115a72acb3b0962173a71dcab916a62acc4dd804b1caa178c025815708aa1da414382890482083471d4e47866a0f3a71dc6bd0e46128c7234b539566040471d87631c822a2c1918bc5157e2d4c1c1837704820c7c22c828107b2394e106834c96a71d8c7208a8b064604045a98a5d07020ddc1208e49063e0a1c22b8045039a04c25a9ce4115161d8c2f1804b1ca62afc1c1832306ee0904143828508aa08345a981589ca7212c4324e519676393e24887089c930f642268e4e9c8308cc5e34e3b93f228c455c86bd1c762afc7208ac31ca6392452e83891cae2b0418f87691ca211640dc83d907e221bc0f2879b0ae220d272bc3f308b637140dc811a9cab0c7c3b4845905120a1c1f683ef03f208f2729cab91c762afc7208ac30d7a04044fc8a311376392452e8389063e1da44688e51039a06e422781e50262046c063806d032a011400c8361047a0a22728c769063e389c22b87d107b20fb438f888d151609041b58e4f869a08341404e4d8372113c6e34dc5867a3712725c64d0b91392655c86bd156627e44dd85e30096045418f876905120a1c10681f9003e12c4723c4e309021bca722c20104c1390e25885c89c832acc42788bd1c3338644534e3f8cea22aa71ec24104fd386e3e88e1a9c772f745594e39836e06340f24e37839a1a5a716ce2d0e3938d65e38a8a9c671d844304e3187b221ba717c673156938b641b85b29c572344714c5711065389e51889bb08be115c46383d907e20fbc560886f00e61e6c712c56d105d388e24d87089c430f5c1e781911671387e1be8383151638761f684569c3722ac70cc675156930f63e28c3c92af26544ab4e178de21bdc36084889c2b0cac20a83b29c2718b44408e118c0e181416d819116d201ca6e4c6191b9221c2707c41d0cb6223a706c301055d382e320863f00e5382631d863d00e5381e362883c9c0b00c43874d2d8ece34b2701c8b51ac13806113870a984b01046124dff8fea10ac4524dfd862a1fd44194dfb805a00c42cf4df9940202626fbc7590e2537d62eb859c9be7149c43e4df1942a02626f7c8a71bdb07142e84de98d7a1afc57c4da9932a23e26c8c4750a05359e016819b186132e601680310b412d9652286a914a22904307886d123f1d3c6db46a994821aa41e68a390c4e04e43168a310ae6169405580a50c1e162448f8481144217ec26f84a319b9247e5228139147218b451885730c4e28f43078589090a162c48f865116ca295248fc12313c2026c2d785b10d221a4c29a81a5030212b44ad8993123e074a5b2c69b1b351aa651c862d079a04e430786a90e2a359c52086bd149a2d944598d4101c61bc43cd8ce907b2100c1f98a29145a2e36192834c96cb22cc5b246a9948228c435e857313c2026c4d18589090212146a58bab1b210f363548da9118229041e68d4111da2e321e6c6a911820f343b28cb8971b1aa4423876517191aa635485ed1bd137ae42388b510bd37a609c83cd0d5216946f3c7651b7d378e6dd8a489a9702ac0528d4a9bbb092c39246a98d3602ac053806100ca1aa43254cfd86e222325b6c9a713ca33f21e6cddd147a2db436c8a39109204e434d89a713ca21141e68b3b145a378c6068a54879b1b6427f860d1ba60f345bd4de58e1215cc2408588987302ac05487e51871378e5b688490d361fdc6efc8bd114536c62f68db09bbb1a6c05580a70d5317cc3544dc38fee228a5b6c75316da36364248d19919a217a5c6c8c110bd2db64668b8d14a2183c5b6886c971b36a44768a4082870c844224139946a050c52685e10d3628e451a8143149a04e442585cd0c5a28c404389e5011601944618da310c628a41d183a11442046c0638a2501b6377c42286d314822cae10c8b8c827304e40a18a4d146a018403285d70bba192a09cca510c1e34646c68a29165604e46b88a2c9b0f22e443141399472050c526869b146a212c2e685c90152029c4d389e5167611e4239860d0b3e0f0c1e4813908ad2cae3078a3902862934528869b146a212c2e68d191b1a269c4f28d87022a21145958a491b6229046ddc79d10d9361e514832310961734080808713ca022c0328a2102360e040628dbb14aa0dd404580651b0d36ee42585cd018a21146ef860d0f1222e46d24d8d828629346c68a349b0f103c20a8d871459363642588cd1835361e6cc83d7108a1e3c3064d198d36050c52680ab014e0184032864b0d53233c35b4143946a050c3544ca78baa370a354cd8714aa294430786a918cb02ac05480a710da21c43cd83d910621f44446840f08b92db605580a90f3620c441a87e50e8a363452446a994a201840328b6d0d5234646c38a551472188c51e860f10da329c6328a2c994f1e6c38a89e1015602a404d841506562c641b987d105de20bc65387451b1b1e745204c658f36214451c808900c6269c4f28c6514821e746db8a49101e1b646c64d7f881e363a632c9a713ca1b443a288450e12125c59d46a99b0e)) (q (ReplayFast.packedGroup 6 0x42c4fc8a2f137227dc51888a5114e193469785b50af215ec55a8b4310062aec72d84a900162d6c46981a7132a04c4473804891fb2acc4278e1890e71f4445288a9109e21343268ab31576042c1bb871b0b69114e022839315160c8c1d0839f14ba0df44398ab90ec6114c085837706ea22f45618b5304821f445d188fc92b7033c05e445390e62ae43b180450892114c4fc8a3113762acc4ad8c29107e210442783d1079e2b0c6e2888b11a2193455a816d16de30f43028e1b8e12126c3254dc593f228c44dd8ab516de222c326860510ee2cfc165870a985301141cf8a5d07262a2c229844906fa21cc55c87631566256c1918263145e26e44fb8c29157622f456188d1156e222c44686570caa106c0428c4311f20dc44ca88e7009204bc0678b5b0d8e1c74237883c98870ddc39281010946310c4454c298ec612e4368873f0482095c5ce495b985221444278abb12b62b0a614c7d11c362b0c4ad8c291575256e3e889f9146226ec3e98abd0da61ebc3c982a3105e0aa42b6856700e602640b28e5107a121ce022837d07420e4c5458323073e2974439895b02160ddc1ba8dc5174709042d2883f117a2b0c42987571cc5256e439804507262a2c1918a2f13ee2acc428884f15762b0c35e895b0e3e093c4688ab71116195c32a8085174639aa4adc873109e2b0c4288abb008a0e4c545844908a60c8c3b488c711a22b047198ab690e701141be839315160c8c1cf8a5d0ed221cc085837706ea256c6e2c8bd15862d4e4688b5292b7090408587d1117a2b0c47ec8890b6a128c38d8e1e90e71da4022837d07262a2c224845306460e7c4fc8a2f13ee2acc45e88c711a22b0c5608ab71c922234445841b083a193432a8ab5010a23f44c9895b1cd62aec25c85d1020237141bb811b048205cc439873e9cd71af438e883d08de12aa724ca2f13721f447198abb09721ce435d86d9107a2af43ce8bb69c671f444fc8a2f137227dc51889bb0d7a1f743ef87d3107a2af45db879b0f4e1ea4417856d0ace313c15482a3013201cc0d1817b1669313e62783ce976f21bc43686ef07ce0f9430b846912a7017c24488f11207264c4a9445585c60b841b94045863e2edc7208a8b1cd629741c084550ec6240c51889bb08b2117c1ec83f107de0734039849b1c92011455f8e3310ce20fc42085f30e121c3c71c81e50f72089c1eb8093055d39c61ec8e3d819a0d3a5dbc90308aa39ac52e810b176e2afc1c4831f1c7939164b48951932e254271ec45908be0f641f681cd15160114191834d1c7a0dda5dbce6b176e210448189f9146226ec424876b10ce17cc18f845908be0fb41f883ef1c7207941eb80931cc239141404e6b863e39aa737c3f310fd39ae4818949157e012c22c83d907da2a2c1918e6a92931dac4a44bb7863e2eda736c377107616ca5dbc455176e2974085890308b2117c1ec83ed039a2a2c1918381183e2afc1a68377008a38f61068e3c976f0c7c025890308b20f641f68a8b06462edc55f8e6b87060d34106876905112ede3b58bb69cc71f444448e629cd303040c780fc9ccf2adc5a98e658ca21f44731c5b509461cf2730c1fb0479395e025814e92070c7c4814e53840608041e74e4d855e0f3a724c3231ca60a2271dc60f0d25387e3a08aba920711543b4890307b20fb42278a8b0646233455f8e1f069a3924106824105120ddc0258b2182162972481c455145e27dc22b81cd117a2b0c46388d115822adc68a86511842383c60582f10d2e1a4c042861712062c842af4045808a012c52e810b071204c2717c2cb079d389e3fb88aa96a7345455b44559566115455d84b90eae21445a986d11c822f1439f8a8b157e090412b832307062e761bb81011c752d4e5598455157612e44288a31173a2d4c2e785d10bc6176c71383131c5d389e22c845f07e206f40f24b5395662e7451889f908aa2aec4dd831f09721d5c428845908be2d4c1f683f107de06e408d81e50032176c11e85c9050219a412b8098973b2acc22a8abb097221447138313173a38ee71785d0973b389c22683131566115455d88510eae12e44fc8101173a2afc71d8a5d0712371408d81bf07a2210c190873f04820dda71dc9f91462178c025811709ca02642a585c89c4f2ae4559845515761d5c25c89f914622d4c71d8e4d1582234472b83d9089e33c471387e51579395e3ab84b908ae395c42888430e7e31642e88257037a0262726c85114620fcc4648e5710861cfc2e882571c5d38ee51889f91566115455d8b530eae38ec5608e4d1c4e115c3f283d919e22af271dc3f31c9a115a5cec8510eae2e725a9c8510eae12e42f1804b050e139412b85cf0b92045c2a580988e1b38c422b445595662d4c71d87631c822f145458abf06460e0c22a870d18c5396e12686c90e3d1c3651889bb07b20fcc1f883ef069a2b04039820d093621bc3cd871288ab0c7c3b18e4115160c8c5e28abf070611544fc8a2f13ee28c44dd88bd1586234455b8e5b07b20fc422783ef1c920d3461e8e2700e6090410687d109361c7c35d870c9cab26ec4fc85db1caa28c41e785cb094612d438e80990d8a0aa455e48d9810a236420f44558bc6012c0aa8157019a11541a8820d051138ee51889bb1c760c7c3b4845919eb0f641f983f107de2b04039856d19ea21ba72ece3907a138ee71d8ab916a6) (ReplayFast.packedGroup 6 0x236a493c993124d243e4c9890e9213264c48448eb932623aa4b6c99712e925864cb89609267265c4994925932e2492483c997120d24064ca8900928f26544a34931932a24c2367c9830d9d15f64b8857c920325b42be48ff92e615f247bc96f0af90216480808491e723fc042405f91ee017a478c8f100bd238e479805e8017238c00548df91be002a46dc8db00152dfe3708b7e9923005c6484c8f802e323a5adc03916b530760538c1c9a3f032468f4c87918e321a6f3c5ed1bcd1c9e362872692930e944a44b37909a2cda5f7c76117dd327636e8c9c9933232464c4111806e0442186c0a106192dee36c8b7a83a7027c0e941d5813e0752070c02501c10876013821c8443009c110421f804e087a128c03904a112ae01d84aa895b00ec256448b8052122a244c0290911011e01180468abf028c2af40498046012206fc02501bd39a63af8bc49cc30b2c7304e41918639ba71cc397178d368e1c98e409b23230c6d14c398e8a30e26a0c8af1a8132360188c8c818f00fc0634bbb90a22eea260c043098103e601680f881f700b407d40fd805a03f2026c03d0099079605381e496eb010c5ba411b807e046a08fc03f023d047601f811c84bf010412f425b8082096a090c03f024103fe01680fe847f00bc11f425d80820972130c04104c1128601884a0847b00bc11e4239805e08e211dc02f047508de01782369947029c71c4c6b805a39a262cc51f1b212cb60188ca291a7089411782ae808b2cb4022843d063e31642128ac313f228c421084230132103c469885118d61d4473f8ab291a701142128ac3165a0e4c545843d081e234a596c31f18b201142128ac313f228c421084230132103c5968abb10a231ac3a88ab31d1a39fe41985691cfd3a3662c8b2d157621445598045084a2b0c20788d11cff302c55b4b2d808a109456189f91462108421180991cfe3a345964e838096055a73fce7f00892cb655b840f165a223263bc4fd0f2d316602289f914621084211809918b23a0c18f8c6b0ea231da747c4bf0e853a0e55d8c59008a1094561840f1d062adc74683931516234e446832311a62aea746c9f9146201142108423013215a418f84251586103c746888d146226ec3e887d3106238b455e4e8d87e207842304e8b8f6221fa744c4fd0f213a0e02284251586103c4468abb008a109456189f9146210842118099165b1f443e98abd081e27e44dd8c0b165a2aca740c5590a9620ca71ac82d0a9a20d262cc045084a2b0c2078c59157238d44464c59808a109456188d1156e3a043a889f9146210842118099081e1b4462c4e35808a109456188c71582234455b8e810ea228c44fc8423087a108404c840f1c6a316662c8e829c6b01142128ac3145e26e44fb86bb0db22af43ed879d0de22edc10688ef1c693a1e12083729d0b13f43024e8398162aca740c045157639fe2128ac313f228c421084230132103c4dd88d1156e223460587d10fa62acc55e8b2d956a13f45fd83cb02ea2cb273ec4fd0ab539ee1c08b4a9cf309dc2704e778836223273ac04b02b139ce4288c58984f21446134e678f0e182a72ec851108939560c6845a97e321245f84e51909a2292621c847114923ee1208e6291df33d43ec808511f6265c4778c430f4a1e8c02f4e4b89361c4a724c1c307a138ce2b786b4983b21fc60e88809c5b1ecc3da80729c3f1ef443f4e1985460f3a6f0c18910e136a66d480849b8f0b3c1574c19909e30626e2c1cd0d3133f6162834c99eb18641f38870988721bc43683e707ca185c02f4c2985e20bbc1b94bb7883a2e8e32b888e973b035c1f3834e96fb06241a74b539a5e20ec1bb48e191c2021247ac05f12fe23d25a1c82d0a5220ca47cc1bd08bd21ce19a884488a7212c2f2886284f304041bb404584c628bc4dc89f7008a0df41cf839314ba2a2c191845310e62b0c13c810b06ea106c20e88f9111601141cf8a5d07262a2c191845304c60df44398ac304f2042c1bb82410ed20c7c51887d111a638ac55d8b531cce210c5a148f98ca2196404288ff11f226344ca892111ce0124097813101ae075213cc04506fa0e7c1c98a8b08a60c8c559827915761d5c18f84b913f228c45a9845d173a15c471581dd19162df25cec851146211745a18e3910860f4c39c873f060209045ce48d99bc20dda13ccab304f2098c022837d073e29741c98a8b08a621cc56188d910820c7c3b48a3116a611745a189f903ba222c3268dc71ca92366559827904c601141be839f07262a2c229831f0ed2236259dc46f0e39236652e887315862d4c59d85db11b12cee72d8a5d10e62b0c1918b3b18852d4e51889bb19e92cee52e89f9145e26e44fb8a31137611745a181cd1676118c67e8b5291b315c446c883496df078422e48d98f3623641ec83f310de2b0246cca311376117446c81e10e3a30f447ec6bd157123662518e4b111509e6131804506fa0e7c52e83931516114c4398ac3064628c43e888d3157612e43ab88510e821ce413c88430db21b444198e2b105a14a45a183f307de1f3a469c7d1145e26e43e98abd063e1da4715882d156e1e6c3d787b115722b0435e8bb7107921ce19183a9145e26e44fb888710e623f4085837706ea0bb4469884d1576396c71684a9094e2d4c0d388d896a704c40968049019e23a446bc8d700152d0e72e845c91a7)))) (q (q (q (ReplayFast.packedGroup 6 0xea442e8a551c262b0a42ec85d1e552ea61758ba89c232204708887c9e5726ec5188c869e3b3c7431886331e55217619283a90c5a22047098f4710b93d9e2a88c5890bb28d442e8c0a9c2718b4440887d05b632e47098f67033601cc5b4860b01823b327b3c62d0bda16727a3c3d91096175c6fa8863019a0df41a743db951e0f6c56a4f3f8e923222794c6c70d922c52791c7db11193c363f2873891ab12042c643db95c223547868a791e463cfc32b8655156a27044ff8a3715be3ca456b8f671626367c6d4891b12760f6c7a08f45195616242c580dd166614447a84f458c2a18445994f41871a14261928f4487b723ac55a8a3713fe27041c68325106e15d42bb88db041e0d445c680dd01b6160c1ed81d316661a642ae8509008e0c343ad82671e823d1c0f78adb0fa21dfa79fca79156a222c7948ad715be1f4479f8adb0fa62b647b6c6d11ed71d146134f29871a215419282191e523da61a88f61906e16143794f23956a2b744258f231ec22b5a7b3c417111a1f443ed8f3f15b53d9610782151a053c8e42583251eca29842f28f229ecb08641c58d469ec7212c7b0c5e11e8532562ba85771661235654788d519293d7e3798b130a322cca7aec7ad00be262264ac9c314722b7c3208ada91ab29e464a8f0d11aa2b7a7adc5d71096217a7acca4314162cd27abc30d04e123567ab8ad704321afc192883d0de611a47ac8351016a23527acc37d17d6275c5268bec91ab086435f86f300521bc43d0879f064a23545c685d707ba284c52588f111b60a4412181f69eaf0c942bf85a5071a2b5c4e08a370d7e086441e86f10de60d341a880b50f3e1e8423483dd120233027aac21911ab1bcc46a8350992b3ccc3268f0d15c2270c51c8adf192a2b6c6538ad91ea71f4c58c4f5183a61a627a7c249048a2c527a6c55d0d213d2e0e6845c9e931c3c38482d9046d3d1e3e0882a9e8b0f6c10a834c9e871d7c42f4c958f6e3254705887c992b1f34369887f05ae0b3438887930f2e125c2a98c949e7f1b4c3db879110fa21fc5b48f3e9e831b4c3db887d10fe1c242958f3f833e191279ec7590e153cee1d188669e7310541ba4f378d960a5279ac419082e2cd2799cebd15c13cc63a688609e5f17c47914d5b8a86356c2564f2d8146027c34b46419e3a190431f8f2b8f7a2ec443f4df9947237e2794c9c113fe28dc53c8add04320e3478a4f278916002c4aa4f25864a20f2791c3a310c53c864478ae09e3f211c4534f1d90fa220420387bc9e37243c6cf4f1983a6238c490453b807614ec2568f178016257278ac325107a0d445c686c10d86037406a83db16623304789c6111e23121c2c44f0f8d7a20f2786cae11e0e3af2785c6931842184459a4f09870e0e0c5384f0795c22b54782c65115893c0e19583729e030a743ca4eff8a9615542724efd9daa11ec2e74efb8556388277cc5b11def042c5344ef589a6135c4174ef381ee10041b04ef1821616d2777c389070e295a776c4750c153bae0e181789dd3022c04386869dcf06f40f24ee5987a01cc24f87109dc70c04182820a9dc309643a14edf855638b43c94edd9c5a1e4276dc0970aa23b663cc8a0105593b5e3a787389dab010c01f85ce9da7071c08f4ed18aaa1302390c6c50e413b2e7658ecf960a1e7457b4ecd838605da765cb051d7e2bda764c08b010e1a22763c85714813b166f48ec38f3a1bba760c99713063afe35f86ee9c0b00bc7024ebd882a223a75dcaf7150e360c57f4eb981261a2275bc02f005a0d8a342c6e1066e2112340c685012a1a0275ac091011a1a22759c80f10321e42758c6df10893abe24c84de9d5b071c0904eab8db61ce2754c337108a07fc1af4ea786c20d9c19b82389d4b090c1bb4ea38b3a166407b8c591d4305dc3054e9f801a003c19f4e9d8216298274dc01d040e14043cc4e979d2e2a8a74cc59f033a1662648c69b0c56324274bc86f07be2a3a74ac2c90f25323e00c8339191d3a4e03781769d2300bc01683669d1b010c02087429cff1af41258e61907a1c8c2d5c5ab06ed27f60fd89fc992f08645c94c918bfa18bc5008072991f03bc50ec36306c20b5c11c4a198bda28563a9886494231b4c24b8a0d89fe11fa504c5ed140b1d7c4324a018f220b3c3cc49fd859608da4fcc217171127d636d8c9093e3232464b49ed8db6323a00fc9bf003d27a64dd89ec93b7276c4f449e5938e27924f1c9d713c5266e4ef899a932f274c4cb4995936626524c9c9ab132526364e7898c9307272c4c1497f935e25fa4bac9b712e925ce4e189728133269c04c4971934e25c24b7c9a512dd00f6015803c80672674019494d804225324cfc02f1cc10136015804c808f02740234049813a0122023c035008d012601a80488133267c04c4017802e026200ac0150131004e0098098803f27f400f49ed93f2007a4f4ca19003d2796502801e93c7285400f499b943a007a4cbca11003d26564f8801e932727a400f498d941a007a4c1ca09003d25fe4f6801e92eb27d400f49739402007a4b8c9e5003d25be4f1801e811f023c00f408d811a007a021c043003d0106020801e807b00f400f40338066007a4a6c99b003d0246048801e807f00fc00f405f929a017a005c94d001502164bf808492c725fc4b148f3931a23ca471c98d11c5237e4c688de91ef264c47b48db9326) (ReplayFast.packedGroup 6 0x2a4c3d3879d16662a5c58987df152a1b647d84fef8c2621b47c6887107b20f841f18feb111e195c4468a2713de26c47d98f519f1a36a4001891b0a2a3d427f5c79b0c26289c4f789b10752103c20c841716262ccc24187a70f46145428c8a93152e1a4434c85890da622240e688370aee3e7c22e81e7063a0c5c15687930fca2a547a7871e9f7b184c55a45098a122a1c1bf8fbc835706ac05b815e9f7b3ef42848feb07b53fb62f68bd69fd72fac5434fe985c609ba7e9c1b1034e04c26fac1b50c9e2c4a5f5cd710c1e0f7c5618f7315ee0c947e845099f7a0f6c5f58a7b082a0dfc51d89c5064a0f7c6b8886f0a36142430f817f0765187e30f88e312ed25e61ef8a3b138a0c946b8886f16fa146c30f89791e82017a5f5cfbd07b610546fa8a751fa62fac4474fe78702295a7f1c01512fd2fae1be865114ee3c245f58a829fa7223c32a865719ea27ac4d68a231f430f7c6b8886f0c2e3e827dfc4c70b913e861928b8d076222341628fa09beb0dfc6fa4e3d802a278a6facfe31f8a223c6b8860f064a0f7c3288bbd1f7e28cc71e8df49f7f33d41928fbf006e0dd27e2cd710c1e3f4c7e28be313a93f962af86969fc70dfc67a888f13ee28bc4dc8fbf8caa195c6b886170a122ccc7df8b129fc328bc4dc8abf071a3f1619283df1ae233d41d9888f0c2e195c7e24fdf815e15ec2d840039666000c5894fdd863a20d27edc7d315f53f66066859c800719547c680030c2e3c6434b4fd78ee60a52000c025004600040974fd5893a1c4a7e9c32507be28bc7b98a3f1fa30d3c7e7c0cd1f9b12742d04fcb893a16627e4cb8d0a123f1e1078b289f8b0c94284834f11c602c448c815e9f87001c004857c9f7b0f6c7de8fb515d93f060d386929f7b0f6c20a8fb51f7a223c19283df035e0eca7decfbd1f7f223419283df05d60ec27deca7b1406271451d837f182636a46b8861b0c3a14246604fa794f60c941ef8ae9071a3dcc571886f076222343cd877105161f447d3879315cd1dd63ba8294981319646044fbb8cb230da7dac6131ae13eae1c6832507be35c44378f41171a3cac1a7851b041e03542c18cc111e2236c41e891312621b2c0af8295076d3e3632a8f8c8d9f36a47d58b1287b70f6c3678fb515353ee642487429f6f1afc54b4fb5945226cc6434fb385de3c0a069cda916263d147cf858b0b12121c2428cc101a6235a7d8c74f184d3ebe7cf858899df178c2e6810119dd3eb66d48b131e8a3eb47cf858a9f5b03640688fab9982120c46b4fa98d861b0446b485d8ca2350a367c3db0d9e21745754fa78da21b4c5728f978fa62b9a78ac75b1059217651e89c7190d1b3e42e86cf150a2c2c78a8f9714d93e967a28cab1f3f15d42bb88d69f3b1b4c3854f9781b60e2c5278a17064a0d4420a88de9f1708041564f15950a0dfc54289d9149e285c0918f0b082a099a785c5091e56083c46f8f970832105c4448f0a8d9f217436783da9acb037406a8cc111e22cc44758245008e09b2367c3250d9e2a1c6b28b091e2a0e2c7c58a6e9e8717e47a14f8b88a63e2c7c8c57315a53c565438d6516123c545698573064a3e2e52a89df190a3e2c6408af70f7a2c147abc6bf10793c561928a5513be32142298af714de08646a34d6594aa294c50d89dd13be0e3478a8c8515ed1b3e6b286cf1eae3c245414f5786fe1b3a634c5e318d11b3e1928b830d9e2ef4795850906a2036c7d28f9d1f3e099c20c84171e1619546d488e71276011c7ab4f0b9f22074c7854267864a0d4406d80d50a123cac5de888d111e195c32a82e51f2a36a458988e7127624540af83b903de011c18682669f4b0c945de8fa31e2a00d401c826c9f470274050827085cb0b9417782689f430bac59a46cf864a009c10c820f042a3cac7ce8f9f1f2e237c4448419082e3c2c7c881d301b63e540018c370fb21a443088f6511ea20f42c6846b0d9d3e7e4ce89e1190a281a46fc88f0caa195c4468f2b041e009c19288df042a083c10c8027064a18447a28f6511ea2c4c41e87db0fbe0bac367846b07620d242c64f9d934a026c6428a3e91bf3e4c46f85750b123e6e235883c91bf237c46d89191b3e057c17583b89f33162c2c78c95090e33027cbcf2b1116223432b8655082e3e566d48d9f162633047a284831f26236a78ac32504323da478a4f938aee03542c544838aea120c2c44f1b86ea30a478d81109f23246c48e8da91e8a3e3600186909acb2e0c1bf8b8316323e3475e86511aca0c9464389bf08a6351c4d54f8f8bc2308a7c6c20d04323e3443f887d080a0f3459f80311bee272a7c6cf8d1aca321a7c6c7c113953e2e3198c8288a70e8c2294f898bf2308a7c3c6bf1f0b08643784f7f8dc20a843c94b83935e2e0a795c32507ba03741a7485d87b621747958f7f16153e0e0de845c9f03005c00980409eff3af47bec6510c9a0c9458c888915a22a14583838d15820dcc1258ca715f93dee095826e9ef302c40af4f478da21ebc7a34f778da61eec3884f758da23d1e3a2870a9e573d1c7954f5f84321af443c87df1ebd3d1e3168cb91e8e3dd41c68a4d190d3dd67a3862d11020f6443e8f730f8218b465c8a41190d3dce10c8b8c9ee31e6c24086f69edf086437b4f478c5a32e45c1ca25190d21761ed885d15822a145858ebd0c9a19445688b8302020dfc1928f3890bb)) (q (ReplayFast.packedGroup 6 0xbfc6e3508b84661c2a844c6bb20c21bba843c6f1210b20e41a650838a161222840ca3d002a004c4f24b2784262c9a786c6d91e1941fe1f287a910dd41f63618327107941ee01d8b3320e141e641e837506e61b1c081810716b541de1ca8bc6a0eb06fc08d50738db61b744cb50718a8206d4589506f86ea0bb41bb506d819e0ca41a74bff8b3a167c0cf8bfe970b3bcc5c2506b8096138a76cc8431db141a624c9006a0cf005400b803ea0cb078c0ac4f73871a3dca831c7e50e7541862408598a0bf127c6ce49c38c4e28e44e18e08a0bb15bc35c505b863a117282cc31d1061415e18682689fb33f641a842b983d60ae414a5055895a16ca829c1ed043d4146346861ea09f0ec43b8888ca09b0e34795865917522232825c1e30d6541262b98a74a08b411458950478c461672822cfa91079410e31389c2976721245d950418fa6223281fc63d110140f62b98d2ea053233c81487b7079a21f281dc481019a16325fac0350072281c10c826c8f971f2c5fa50399f46086451f5035a0522b6c4e98c84a05340a436987b7005e00c4388502da06a40b281bc02d006226ec31b85a2a06b029c055869b0d7140ce42885c8a05b029c05586b69933326400689c30c4e40b430381dd02ed40c601d80370b6540be473804685c309c413682e1061940b631386610d6540ae02f896aa0532ebc20389f0a04f179c3118fca962f176c58b4cef876a2334677501f8c323eb61f1887099df407c5f58a9d1522105475e864d0cae19543288a8d1532289c4f789b1152229c44468f0906563c0c6148cef1fde092c1218a59152a3eb46538a8aa04b0b14437502387c221ba810c7a510dd099e19583751e3615dc05780b704ce162a677c88f181619345468cef10a23fe454a501f97d60ed44638a9aa03b1b24122871e9fdb181c7a2cfff0b412fae03e8a871e8a0dfc5438beb192e2bda5f5caed17d63ed45614beb950e2fac58483df064a0d3c0668feca037183c2ce4beb95da0e347da8beaa03323ac478501791e2240c24550158d9a20f2809c6cb107940462c188f1201f20f436588da9e8b01f47a28b0aa01b1274803500b869e402606685a0a00f17542cc50058bb216727ebc62d0b3907d60fa8fd6940b17e45025003871632a27fbc6131e153f862bc85ae80fb01f446683b49f8b0e8c50ac84914293eae2b985ae942b17e450a4a19909228627d0c5ed1f9525e6801860480fb01f44bc8a8306fe3e827d3c7af0e113e865748fa11f6a2afa7d0cae91f8a2a0a4bcc07d1f42280c4e28a3b14f625e455b8fa70832105c7d549798afe0e344bc4fa1870601f47f089eb135a288c20a888f1826195c67a8fa09fc301f47da8ff7082a3f827fbc07d1f8b15fc20a8fc49efb06941ba4f378e8a1b443e0870a9b1f2c0435f8af280fb0c9403e8f7d15d629ec574838d1d7a19348028a631e6e3c1c2ec8415200e21446c785cc9e6f298c3268a7b071a2bac19283a91e6e17647fb4f378c9a2bac316860702b629ec1c68a3b138a280c1928ac70cb619647a08415163230a41ba837307722c4c08685a9048624cc46b8f3710794016326900515a9401e7fc8ae4a00b048c574862d0c0e3ffc2d08481200a12745715005871a3dcc7b783d91a153df67be8ebca007070c305492183a623cc49050018d2e144c3494fff831e030407c4ffd831e16827bec07d0afe3d147be4ffb882a3fe61258f029fef18b465c85990b3a181c30280cd031e03040bb84750a3e0d3c04a808707b2140c3de88828d1f0c943474ff190a2173203ec07d15d63d1646383b497530c941a783b3076203540d78ba880fb0ed403e88c715bd01f61da8ff100fa3af2347c3dd16f901f630783250c9a01f453a860702b627ac4d68a230caa195c20a888d04cf0ee41d982bb05d63d14589407d84ce3fe41c5868f01b601f404e813284cf3fe4328832504ce292c50f8a33071a10541ba8f030202092c5218ff590a231a27f8c3b51d7a0c9432b86550ca23fc451189ad13d62a0c53a8f09082a2c647c98f1b1e0630a406d8cab16260d440f48f9e9fe33fdc7fc8f0b00fb3fd432a86571fe2105c03e4ff79fee3fe64638ac09fef3c2c133cff5064a1054133803700720dea133c38d177e099a7fac8c7160d3fce107835099a31edc38848df864a0f74668407d81b60e2c32a8657064a3fc403e88df06a13fc606d838b064a3d045df8351041e3eb401b8035025d3c2e051809f0d31099e1c68f0b04cd3fbe1f0886f057a0ec27b5c419082e2c4a79cc7a913f10f6e1958f38876b14241ed8a9d1ed62a2c54883b51d793fae4478417083221c443686911f1a0f8428a8b34876b289c4f789b10c9a195c32a8651151a3fbc30b8619082a22347f58b13122a2ccc1f0886f057a0ec41da833302bd3fbe3288a8d0caa195c3268a2713de26c4438886d07c20f8c3cd8415111a1f447f58b1316661e9c3d18a93152e1b4c3c989fd0eb61c2a7f5c7df194e2a527b5ca711ed60e145488feb082a296454c8c0b08a62a327f5cf091ed53dee5148013002e00544ca4f6b94e22a443098a2713de26c4438886d1f1a0f641f083e31fd6302c446888f151a1f4432b8fef1fe23dec3ef87db152a2a5c36c8f6a9ef7184c5898da9010a3eb4599893b131e001c00487a30a2a146418687e10d32163c7a78f7a9fe31f4451389ef1362) (ReplayFast.packedGroup 6 0x7c33090d10dda163c0c38349198226cc64a8393042225fa868c00d0022003c2b9801f03b60df442083211ec20d442b885db13661adc2e6839503ba031a859c7e51f613e9641e86e70b1139ae0ed8509137642cc3078011001e00343cd87b112e6189c4e3837d0022003c0068f8d064242dc4e589d30d7e20f42ba85770ae626944ce802b004200bc76086f119f6161473590d1135e0e4c1cf831f050626544c982411a36084c5db8fa506e6106c58950d1934a2674008800f004200347c28211042e26cc7cc88d7072a25a44c98f178abe074434c4e6b80220034007899d00421d3c3b4898d12fe1f4c735901d1e2d42de42180310022003c006802f0e221e6c3e0886d13b51426008800f001a434c3078011001e00344218031005e21b4438879b058e1c444e587a7216e4344284888aa1a3183c4d2899d0042222417890d1138e1a4c7c68dc921b3069c59a50d18022003c00690b0a16f0044007800d111e142628490b18c4625ca284cdfb0022003c00689c70ca2175400f41db8022003c006897b13c6210c4d28031005a008401790b7132a076c4f48dfb0b42183c28489df2162276c43688711ae21e6c16383d907ce25d438889cb0f3a1e9c1c189971666434420783c71b9e2232868c60f134a2674008800f001a116422d830b063e1aac4bf89c704323e345db8269048e2c4a858c00f002200340ed8e9f93d200c401690d08a1342dc420850921b243cc0068011001e21043f990c9114514260068011001e210485841dba16e21040ed89df0a12381445288a70fea1fcc40688f9013138162128e9e8a1314244218031005e1c444e5800f001a004485b899512f6278c1c18321069a08644d7876921e914260ed89df001e003400890b7132a21041ec887f13b60f7c4ba84251bfe2294453845b0fe606f404c41db8022003c006897b13c642dc4ca838303b61da4007800d002242dc4ca8321108600c4017897f0a120f641a6821913961c443cd87c110de276a284c00f001a004485b899503b625fc2848459081e0c841b9824b0e9e273a284c321108626740188021005e0c2c40e8711139608641a8827101b603547b0883d1f5223a402341db801e003400890b7132a0c84421802d005638144e590f512fe08641a6835107b2036c4d590f906160c5c134850903c6116c0ac814f03b6177c090450984820044007800d12fe221c2bf89951082210c034806700d614244ba824b139e439439d87e50aae203415780990a0621fc4b990f70c96181287cc011001e003487a897f110e42dc4ca88410642210c22c8461081e078c0ec850912ea108404c825b06e6092c4e787ef0e7543d6015802f21e943de0e481c307a543ce04c8dff1d3d076e016802b03b607140a750d9885a3a7a868d0d10b4142de86c89df21e60044007800d1d220f6419a89b7080642dc4ed50f5863e0a2285bc011001e00344388e150c1e42da879c335136e43b63268ebca1b3210486c90ed0cfa19fc04c90f18fea43be21388a4a1db210445388a30fea1fcc2148098a1b30044007800d108201ac86c88a711461fd43f987e70132140c0e0860d12e543664df90d91d222104016802b001a3ab487390e91356053c21a88a521d71fd43f98098a1d30044007800d12f6278c190810b07120dd2873c011001e003486750d9866a26dc008800f001a2104207841513be42c645288a70fea1fcc867809892f743644d9800d001e00448738e910806276c1ec897b216226ec42090e9217a271a85bc15b216d43a62ee8c1b919e306a873d0d9072e26ca872c8411086438e39c873f0fe2096a870c6c10d862cc2859d0b310fd437e1258268a1b31d9486c50dd818e173a86dc8a50cfe19f42138098a1b3210c70289cb12f642c44dd88410bc2219486c80db074626aa86cc011001e00341d08b2b12fd25ee420897b21ab232c863c765134317cc42f497ba1b226fc006800f0022431c4ed89a10c1e43544bd89cf1082435e3a98cdf918621824bdc9c7137625ec86b875f13961af466f50d9937e00340078011218e276c4d090d11376183c008800f001a0e8c4c990d9072e0cfa66fc57319bd4366008800f001a0cd465b8994a1af271c2b98031005616bc2518f4d9e9a138286ac9a1001a003c00890c721a7276c868c62d12e5433e33d8972a19b092c4bf50cb8022003c00690c98cf225ca4bdc011001e0034326865113be25ec4b950c79342019c03588690c9643162f68dfa92f722d44bd50c3884a22e4453497b908200440358b7312f6229c3fa87f30a0602640e0860ca1833e4c10d821301ba42fe24390bb890a2ca24d0c8cd197226ec006800f002242ec4ed89c70c26353c4d050bd8c2621c24d0c011001e003485e89a1132942f61cb8e90934326fc3098cb7135621041d189a0a177230c85cd0b3110142de3038972a16b154430550b3801e003420183f3067d42c62eb8dfaa15f174c2ce4d1b8436346a856c7bb0f7201ca855c24b0d8e0ddc08688daa15303d41b050a780de01b43e750a58eca139a851c4a709522c52850c409081601ca5c5c87f10fa10242058b8a97e721fc43e870b033e2fca84fc16d0c154276191884915fe212c569837d07460e845378a872137042c6c550998ae2139284bc473098142568238ae0a127193c778509183260f52847c3d1059a0f5a846cc0f07aa))) (q (q (ReplayFast.packedGroup 6 0x26fc32689d30dce264a592c8b3109e436a373c10b006200b4008800f001a350c37349d3801e00340089107132a22cc035864d00ce00c40168b25081e2294426884f131a26fc86590e701320b7c4e98b87864626944ce80210b6216bc087810d21461b2441e4b25801e00340089107132a0c8c4598b25114a2d7e213842921920262592c64d134a26740158011001e0084006802f109a213c4c689bf06e60dd4120824f04960934087810d214626bc2d7839f04fe439c2bc8313013214cc5ad406b80ce00b40158011001e0034017806b132a0c8c45e88a9081e109c2148b5f13b62c944518da513c621344df81211d6e2634130837306ea092c08589af13560e7c13f843f029d2d7e007800d002201ac4ca8e91138e2d7c1c1838113ae2e1c4d54b5f917a22a4007800d002201ac4ca842708520264299840f064626944ce80211bbe2134427898d16be26fa7e0c43b0d652e1e1d18b869d2322f44548425136e003c006801100d610c621889949bf7194c7e04cb9821e16c22c2c9c708630044007800d1f6a35c44f4860f197101ae034802d005e0d8c1b2806b086222a2033d0eb00ce26cc008800f001a44444f184291bf626fc7488585222b01a40168011001e0034017884d1d6e0d8c1b2898d07260e541f6897f132626dc889c24b0216442e19583769d2301ac4d94dfb936610a4427867f00d6229a3c0c8e3128a0fa2035c069005a00bc1b1844906c9019e008800f001a43ac2148067003e213c33f910c80cf43ac8858e91001e0044006911113c60e0c191842903461f444d2899d00ce00840358dfb137622f43c0860f0c8a32ac7c9867b1356229c0ec884d131a396c88a91130395445672d81d9034626944ce802d005600440078021001a06fc0b9814f136e0e7c4bf824b0e4a3c0c20890a28f03003c008800d012a44544ed887d0f0225cc88cc67b0c091e06008806b0f02140a88ac9c70022003c0068fb512ea381433d81730c0d37ee88881a306461f440348dfb222a273c4268845222f1aec41e51159cb644542f789aaa22b003c008800d13c6271c1c18323134a2674010810b1a5e41bc1bb85b30c9e092c8518da9019e239c024812e9d2343ac8858011001e003488889e308521f4445f8671114e21344c691151d2227a288ac3831cb607742d28323034626944ce8011001e008400691150bea264c08e810b01b6072c83785b302b602f4851511587060c8c4d2899d005a00ac01086b30c1e32ac7c989ab02a2444e080906f214616ca888c4290022003c006884711721612887c02d00560e8c0a7510380d200b40179102a21743ac21490e70fa2068c885910d917a229a885c837134a00440078021001a2134427898d137e15ec2bc871d0e3e12a45ad510987e60f3a883c069005a00bc6844eb780d20df41c18eb6a20b01a41be837f1d6f3adc4d95103872e0d8a880c3ed079d2e8e20c8ba2a19b0e3c6545043a086433287fc4b90ba1144e28885131a7543f60c581871a5543ee20e8b12a1a7210421288bf0cca229a866c8c9110142de1ef886ea163178c2e64e918022003c0068031005a42c42d04e6b8ec643344c6497b8f0e0f4a034c011001e0034034897b118e276a4bdc06912f623444e3497b9f3239ac4ef8321134a2674010887110da42dc1ec82c713961e9c7c690d30cae25ec4db83df203e26cc5998f3516263a44446837d185125ee73589df1f3221b443882c7216e272c3d390d30cae3e34008800f001a25ec4f18321134a26740108335132a0e0c67a90f3966643a658990d9883630a444650d39f1a222c44789a5133a008444482f11b92436434950cf85521e4a7ccc011001e00343078613197227a2735c8bd00d13816006800f002225ca4e9c5730dcf25cc4f4862d0b411426008800f001a19944b941db98262382034c1db0022003c006884100d2277c28487f50fe602642148585a19e229a284c8410022003c00688a3114a07242078e05084e0e5404c89930cfa43a44df406983b60df4008800f001a0c8442189a5133a00c4010802f0a1232e44dd8e6b13b601a438889cb0b0a26bc1c9839f132a264c83f80db173a0d4487982130c363e622c2c9cb06fa0c844e9876d0b0a20f487c86e721a621ba373c61d0c361b0c360837d064226944ce802110d61ea437486e719820d342c68b31136603441ca89aaa1f33e944364585864226944ce802121f621b443887a90f4e43e4376858506a226cc19a89b707c610547cc82431e0543e641b89a5133a00842c786f3030e43e287dc837134a2674010861b0c3a160437786f30f5243e61088d0293a7272c008800f001a274c3ce86bf10da3b0487bc581107901a6008800f001a0c8442189a5133a00c4010802f00d2272c38787af0eba1d144e9897f131a1c8436287d30e3a0924122883d111a222c7cf907080d30044007800d13b60df43cd886f10da062c30d832100d201ac37287cf0eda43cc869897ea1e70df44d2899d0022003c010800d07260e7c4ca899320fe036c66083510426325441e90e58dd61632869c18b0c360c844d2802121a226cc19a89b707c23af420a8b19166615147818c291316092c3f050d19ede086485cc58706a139ae85c85098c1e0044007800d03b60c844d2899d00ce00840358509137642dc4e58e6b13b61924325886d10e20b1c3d38fa50ae6) (ReplayFast.packedGroup 6 0x440178e39132a1b9c008800f001a32dc74f402b801e0034008802113ae00ac86289e8805700844eb82e7139600ac4e388cf006200bc3af85f30e1e20fc42f402b801e0034008802f00d600844eb8e39132a26ac4c982e7139600c40158613196e007c425875f0bc21c4c273881f10bd26ae17389cb0042275c2fc802113ae0e8c006802d005605540ac81d91cd20482173c02113ae0b9c4d589af874617e44d2c8cd0eca219a173c00f001a0044017806b0042275c71c82e71329267646785f310cd0b9e04c89af07421d9c87a409981b62caa010c06b00d200b4017802113660fb41b2406784b61cea010c06b00ce277c008800f001a0b9c4bf80210132272a179c7d91b510266018802f01323cfc4e7409980620044007800d005e092c39089970da61ebc388402187520044007800d0132276c1f98021128208641c1832306a20d340c383eb00ba0afc16382711f0a3dbc360894f11ce011c06d848880430034007801113b608641c18323133a00841a882f31f0a1b0c3608b3101aa3a7a179c00d001e00444ed879b02bb231c43f409984320e0c19183a9134a008483f8351069a0f9c4ad8cc111e2244c48189b70132036c067815d05e620dc3798b5f88d212224dbc41d06ea06cc447495b8f4e3dbc2cdc51710d9026610c8099070641fc0108323069a0f9c4d2886d0f4e23c44848351133a166c4e3895b01c202bc8378f508b37166c4adcf611f49166e4d58031005a0044007800d13d217ac4b986230b3502664d5838304320c8c1a683e707b20d4483f8069134a2674016802b0022003c010800d10d63e148688f6f0d7e1b0c36089e90a2e265c5988b33015e0dd4837840f00062c4c1e783d1138e14cc15481e30bd602640df815085e70c8c4ce8021107a41f43608b310206256a173c2e7136e0bca4dfc41d020e0dd247dc8fb06ed26de3078383064600c4016802b0022003c006802f063e1da487a8283073e09044c983770216007c4db89c70c2627a42ea859a936f00c401585710bb6139a179c2e700ce277c018802b001e00bc18f82f3138e1da42b882831c561384182873504c10bce1c18323134a2674010887110da33d45db8f8d07ca1e6c17989cb0f4e43ca179c031005e1d7438942e784c601ac03389df0022003c00689db05ce0bcc4c949a7830617762af869885e70034007801113b60fcc1d489a7138e3a7c1c18323134a008406d8ca906a20b0c2ee82f30c2a18441da42f3976e0b0c7c682f311ce250422a81d107d51156024813285e726944ce8021192a36a40f481eb0836115461482f2934f003400780112086276a2eec0db134a0084655858d0316145c1dac3eb11c62512173c39f00d60fcc015800f005e0c7c87a826704fe1d44210826084cf231c631406b80ce26dc03582e7076a26ac4ef8011001e00344f189db220e26541c185dd04ce271c0f188c9001e00340089107132a0e0c20a832b005a00ac1ba8101029e05441cf85df12fe26fc20a89a5133a0044007800d1d7a41344b983d91a39099e20a89a5133a00846058ba3111a304c13345dd801e00340089107132a0e0c4ef8415065600b401589e90bba271c03e839f06ea04040aa85d9181626fa2eec00d0022003c4f485eb206d0ed6008800f001a276c74f89df001a003c00889db13c60e248838995082a0cac018802f01b60dcc1da89cb0f823dd47358712876b0d44120802b005e08644d7831f19ad0b9e006800f002201ac4ed9107132a230c173838106fe26ac4a489ae85cf0034007801100d6276c46189a712e6384c4dd9107132a26dc17385dd01b61b9a173c00f001a004403589db220e230c03389df05ce26dc229899316be007c425886307420ed25afc9b7164b10541958b4a88a700b4015800d0746114c0ac89d382aa076409045dd8bba1b9e2fc89aa8bbb230c007800d0022441c4ca832b069e0f64440860f19560044007800d0ae610c62f0801e85cf003c0068011220e26544db841506560b9c2ee8431107a003c006801111861b9c4cb902913961af461189ce8dcf1afc36289cb1766273a2eec6e711860044007800d0ae6007c4b985dd0cc23262373c011001e00344f485e9206d01ae4db806700d61b9c4d989d32206275a4e9c0670dce26cc4ef8eb7082a0cac4d2899d111a3af4609837506e630a40d9808512720cac20a8fef00d200b4008800f001a00bc1b1836507260f644bf886f0762090c82782948dcf1a344ef82e707be105419589a5133a00844378d711fde223475e8c130d1e146c5d4861e886317742fb89bf1696264a173c02d00560df41c083831356275c2fb906480d726dc008800f001a271c218806713be26dc20a832b00d226944ce802d004200bc1b1836506fa0f64438901f1fde0ec45db8c1306e6185c66082e71b51019e008800f001a01ac5af80668b0b14fc284c46709d5019e45e800d001e004437389db00ce01ac4e989e300d200c401688a5109e26fc28489c71f3244544ca858512ea381433d867901320b7c592857310e227a41ec8d730b412c96007800d0022213c4df884d131a44544ca864d170d274e42388b911491b9e03388b30dce3adc4eb8c4300d600340338b251d5a1b9c75b89d7001e00448838995070226ac88788b3220a26bc5f8837d005600bc2138261087e09fa373c00f001a0044033806b164a)) (q (ReplayFast.packedGroup 6 0x45ee0ba8dd70c1545e60ba860aa2ef20fc60b4d89815602a43cd879d1b1145d605480a7197545ce22f8425081945c605480a50482092c51283a10ece0a1a8b7ce5304b545ae3328df8a2cb169405380a50112021c04585730c26162c0668151020204842d880c50c9a45a26dfc0a7014a021c6df4bb98e922ee27f9c3271fe5457e7298da304b531562408c5510d9352e12085aa8e8320fc3a04b0d961a29143a78b0d1a962d948b28a410b4a02ac052806509ca139c25184730942457c2d785b5107604048b58ef1144145ae05380a50112021c045815102ae033407a8f7b06a208641cf8a24a2cb02ac053864d0ca21ac451e515f814e0294043837d071228846dfc15702b202fc0904d4b961a291405580a50e922ee427284e71462128c24085730156029c2d7864d0ca228f4358860f0b112c3605580a51a962c346df8a310ae616bc251875b09c92c365208b0d22d6183c3548a3d1bf629426dfc7150b4a1d6c6df4d4b8ca228f40438089011637e4053864d01561ac43118a310ae6189c528860f0cb2196c4f0809b134616242408d4b0b1621b443881870a320b1c5998b130fbe1c94176888c961b45ac51e8651148245ac2d288870116021c3448b0d1442459435e90610de6457c38a85a522db086451287691b7d45ae468902c961b290444385a5010e022c51e868922ca16748308b0ca2d3181c6fc4b0d82461af44f0809b0112021c4d1808b0dde1bcc3cd82c51bf22c345288d151b921e9c7dd87df22cf017c599896b162626ec7f24b0d80c601944418607161a0fe47ff51658112021c0458a310ae616bc6a58b2d22c718146fc516185e2428a6fdc65113c2026c4d18dc910da34547dd8c0b0f521e9c3ef8dfb1669457e514915d81ea16728adc6f310720d428acc4e5212e139a8abc4811a95387605480a71c39455618f882c98c7213463145ab907616aa8a9cab11b0a2aaa8a8c01b01f5453e1558796a28f0d8c1af819b228d453619a835f22970fd41fb8072a2930cdc36b836306be1c2c387819b0a5a451e16d8072a28b0bc4328885d0ae606c42d785431949450e328888b0b5e150c2565141907e1e4a89fc75511b944f642083d107ae067c1668072a2770b141a3805f198220f44c486e903da1eac3658b30a273175c2cc51378a5e067c0395135831a05e2899c3fb10fd102e3de840b110144c62d0870706c944be2b885e70d5d44b63a882570e7544ae466912b08b6075c039512b919a0c7422c512989661cfa893c429114d43be459880321dd449645c8bf0a247231c18f8834a24315c446886b8a23f00a401386f6a23b218c19688daa237017c4c487aaa22b1ba48424c49882a2c641b987d1189142d685a8606a223288400a80170026264a887cfe106e60dd4125810b14cd3f865658ff915412e2e2328fe0801b00345c54b85801a2e12850c00d2141419e00690668f9700343e550ad801a42b270fc00d1c3d1906006864097e700345f94bff801a2ffa708c00d1c213c760068f1c990300346404f81801a3e02772c00d1dc93b7e0068ede9df7003477d408f801a023a75ac00d1d693b760068edc99230034648408d801a023201fc00d007d02460068090808300340204ed5801a3b52021c00d00853a360068e8c9dfb003477e4c1d801a3072705c00d1c1530f60068c3c9c1300347044e21801a3882716c00d1c5932860068ca0992700346494c31801a30c25f6c00d17d932160068c8493e300344f84bb1801a2ec2643c00d190d2cfe0068b3e96d700345b54b81801a2e02039c00d00e52ce60068b388f7b00343de4b3d801a2cf2883c6751bf144160cf819307a543068608d2aa20720f44368cf508d2185c3098952a1eb033468e50f38bde03e2875c5ef02a1439e28f8500a1b706440bb50d18c6e33e2865c7d11631432616582aca18b065422e506583320792827c19302f141360068971190e25ca821c403118e2eba81bc3831add37561c98dd4a0531b6442687429f8f0d841b2839b04713e6619a842e9ea321443a14f3f877207bc1284eb78ca21a42593c487090a2c9a735c62d110639c42d044ed8db21f9439e44719756129c27684709c0b1af47028b29035239aa756c5711d3f1d3c2704e918b6615042d84b29971227e45944e6b9e9e2c4c13482c1166506a612482e50e3d04b608485b1035204b237cc5b10df204b2702c217165308445944d7384260c9c1a84d1d821604b266bc5f3184533462f989a4997f1d9c4334c998db21fec8674c638fee2292621c80b0d6930462ae8dc497670f9c06b83549753077422f4b8798220d3a595c5691055277e45c886093af184c69d49cf8ae616ca4e5c605138f15643c849bb834e06a444749b39156203c45349ab865220f20f8c1f103d20d324bbc6d319a1218e1978577107914de34c85370abd1be60e68cbe8dcf183c35744539196308a218c71b0b5d0b9e06a80bc83b717642cf406b98263c6a034c927043d00c62a0871c805f0aa421583d6805b08547e3402b8d82236a010c8e312ee1882008c75510c9003e0ed888e801b01ac006800f002200ac4ed83f30042275c46188811c8200bc71c8995006200b417384531326167c1c0860f064601a4008800f001a26ec06d8cb7003e212c431885f108a0e8437c897f1b82272a173c00f001a004421883f311862204307800f001a) (ReplayFast.packedGroup 6 0x1b4c2db8a510eb61a6a37ecd3b14611a6e05580a90112022c3e0882f106a22bc40245b799661b5c36a89710b6e1a6c51c806501161b4c281860d01823664516806110d23314635864b0c1e210c05580a910e221b46b883d90f3628a41b288d10dfa20d2659c5b7027233146358a310c1e15cc5228a4100ca0184434864b0b1245f405580a50b4a022c6dd8a490dbe130426f85f5144232ac514858b019a36e4421806310e221b41ec86ed06ca32cc11c4cc58e2a1b445b24c6b8b6e04e42d2808b1472188c51e8a4518d6290436a84c10156029424e875b09c131ae2db81390c1e37ec52a86a110d922660ba83d48d4322f46c445b78d42226451885990b6e3f2c52084770902332c41f86bb0112021c04586f30dde1e7452486d90dc225c405f80ef0b9a45b47bd48998b6e0224043808b00ca331466585b7014e02ac35086b1147a184c2bf8a410112021c045886d1bf21e743038a49113231aa665cccb144216dc05380ab0d421ac451e859d1462184c0448087011601946ea8a350ae6162c06d8a290b1236e46f18ee90da61e12774c6a11bc6120405580a511321b8c3a784e69bc7120405580a508f6137a6eac83f0b6e1a842e4847b0b9a029c05586b1147a167451886130112021c0458db912e234ce0629168999716dc05380ab0d421ac451e859d1462184c41f80a502a204046658d33146a172423d89711b731b5c3708de3148134ce2b985b322ae34ea665c5b7014e02ac35086b1147a04548b28a348d4316dc0448087011601943508cc58da61b543c2c50322c51bfe05480a5011209841c38383144a375451446a18b6e022404380630116290435086d90dc21b7c5228971015a1e141be8cc51ef608f466586ff146236e46998a350bc6288406d8df9169e28b46f0c3251aa30f7c1a74d33a0fe34cc06d8d509b73186c6b2c7a710d9354683f8d3301ba15cc4f0809b134635442428b27196635945124d5181ba1aec4f0809b13461bbc89d86f29a6715cc4f0809b134635cc695858d0c3a186c85d40ff829603fa37fc08b0112021c6628f7b00c61a84370823d19961b7c4b885b70dfd332e52086a10db2291435d80ab0152029424086ef0de6135c3cd8219144a332c4174cc58d42226636f86e112e222643c285b7108602ac0548089010e018c045839304720d946fc86050f061e24224883099671aec05580a9014a1bc43cd8cc48f0b290436c8a450dbe1b844b888430d7602ac05480a50f0a32cc44c8363041a1bc4379879b090233163b484e11ad220ba44cc5b70112021c0458898996716dc4218089010e022c50e8899818245a23c2ca410e56293436c8a450dbe1b844b880ad0eda1aec044808700c6022c7bd823d0f0a1e9c3d48899144a0e3464b82190de606a4657893108ca3412498c9a3013623c44f08931048a236a657c3e71bc20d52498c9e10136268c4788cc111b624c4193829703ed226605480a50112098413f47858db2291436f86e112e202b42db86bb13c202a4052809b0112021c4d1808b10da1bc437788790436084c2408517144a09fc120872308ca2cc4660861d14621bfe6fc85a10182181a350ca410d761e122dbc6bb0dfe16dc44c8a410d421b643c2ca4901c634ca350c6ff14aa16dc44c8a410c9a210c05580a9148a222c4478c370fa21f4c2078a490dc21b7c4b8878510621a847748ebd22f628b23c2c40f10861aec4f0809b13461e6c3c2886d10de1bbc37883d903160b0c28b83cf1e6a28b244cca550c9a222c36886d31b7116de44c86ff015602a4044808b195e2904368875b0b6e45fa657ccaf147a2264524879d2112341c5184caf8e56293437f8a55161a32ba476c6611bf1226605391210dfe295436f86e112e21cac5268b0d146a193441f80ab015228f477488990b32167406080bf0c162e7c3c18789098e20ba44cc6d9148a1b4c52086df0dc225c405686bb13c202ac052809b13460194518917d0c26137c27384a30ed2372438e8723144a30dc44786930fbe091479c81a70d9d1bfe434806300ca226447685b70f9e1b8436f878312e21bfc6a88cc501560294043808b00ca130434184df0c1645f4060859c8dff2264434806500c623b42db87cf0dbe1b844b88a410f36193435d86ef10da1204662916b146a28c45c585e71f4228f22dbc0ab014a1b543ad86ff09c2139c2db8ed091db018c03286d90da21f3a44cc8ed113202ac054875b196645ac8c34cb391da22643a78a450ed228943ad8a41015602a46598a3d230a461e51885990b423b1c3f388bd1061461632686bb0136022404389a301163ce434886931bf219d451a85731a56144c5d59177830240ae815855ea2d70224043808b0c2645ac51e4fa18a2e026c04480871346022c3098619146212242d080ef12aa3dec83f805e91db11dc24086bb00ca23b4520917d11321da426b8a250b3a1bbc379879d0432292451486e101de25c26a8c8bb205923b637d8899815602a4417889910691cae05580a501160f348bb88ed14821b4436a8fa10bc217cc3af8a31146a130451e857309c2120437f8d511d921cac52891838c2616226a8c8ed14821b4c36a808b079a01942818089010e458a476d1770bda23b4372917701560294032917d0bc21d946a8847b09c146063c4860491db45dc36c88eca2ff20144175177919a45da8bec4770941))))) (q (q (q (ReplayFast.packedGroup 6 0x36a23c1cdd5146232cc5288455147a221c05480a70112021c030808b08ae103c6df8c0b111e0d8409c864d01de1e0c6fc81770c0d375622a8a3d19662944309806500c215fc325847b014e37541f683350f06315c512886d1b761e6c52483cf163635143c88de38fa21f946728a449a8b0224043808b1a8a37e23c1c089010e022c207888d111e1f443268df90c0e0f2c23d886d1b761e6c3c14dd59966294422a8a3d145a2e8c30988870152029c044808716323af421786551baa0df46a784569bab10541958455147a184c4f0809b134621b480f8fef18521e9c59a4dcb918e11726dfc089010e3e62659c6e5196536de35e86ee9a171b943548d0a9a1f021c35e8a4510a243746874d01864639ea5f8c01b01f128665f88a31143223346b08de694332fc451885ed08aa28f405580a51aae28643a98a35074613943288a2109463bc25f8c455147a36dc5228bf114a234046834bf19b6e29144248089010e022c4618d9117e23dec512874d10c208641be83a3144236e61918d469b6f36dc8b88d329b6f02ac05487d1119a1d944194d818112021c045864d1bf235143034d538a36145434c4d4589fe3312699c6bd0e3d343e23d88449a031d346db4cf98f3a1afc6788cf38de20f64106835e99d707e411c4ccf8152029414481f9050d3326144828703f208f2662c08700c2331400c82ab02ed3316044806312e205d41564cb58f6221f222ac8d108a91e16066834f01ea28a2395c01902ed1a6e1e784151459115634d845514a202ac05480a70d6a19343c2866514aa222c44787d1081e20c422e879b1c611a6e34d8d8114611a6e34d85f50e5532a644781b10b6128e63e88dca8e5728e452a8089010e022c81688cf0e562932634c61d10e11cae58681390e55311e4258dbe96e3029c052806102b2055c05f80fc947322fc34d85f5205923b63a388608d37115452888d111da193405580a70d6a183c34d85731442162408585b308ca162c06c809b134621c44368519058e017c6758955065a43e424548ed8d3615cc6a9465f91ca260432f41098212196c2d848e9845a0d92395c72b1bf11a6e09c8a350156029c044808701161a6a42dc84f10891a6e2ed869a88ab232422a45b789fe181222ad02d11da293422a83890bea288222ac0ab014e332435a8089010e022c42d84550b6d216e3e0885a88ab33244408cf3148240b422a85e7146111562b980ab014e332435a864d205a16c444083d90ae6278404d89a30bea288408280db196e16341aa8d73090a2c9c10c88d7030a23a422a48ed8be640b242dccc910f91e160448087011637e2395c0ab014e1cac35847838f262922395c661161a28d234dc8ed0d6116de4768a3488f716dc23d8a4500ca1a6c3c1917d01560294273872909bd16de032808b08f6291436c86db0a0616dc528869b0d521e1465a872a8f0b11ec52286d90d36290407186bb0de216dc528869b0d521e6c67c472b8e56288423d8a450f0a20fc634869b08f62914032878322fa28c405580a5146a15cc3a78ccf0b5d1e1623d8a4516e21e0c5188101022a3512395c47b148a019434d878322fa1cac05580a5024617ec25c8e9e88f71a6c520847b0b6e294435488c719891b8e1c78ca901b6311a23dc72b149a1e0c34d806522fa16dc52886a90d7602ac05480a509be128c391824108f621f444183d90892092c512827f041a40dc51485b71a1d11ee35d869b0f0601948be80ab014a137c251871d0f0a11ec42d8089010e022c37186e114921f4c51c46e38d361c542db8a510f621b8a3c2c85b107e17242e6847b1a0216dc528869b0d520224043808b00ca25c437087849a0316dc528869b0d520224043808b1a65216e045871517361a6c3c1806522fa02ac052885b09bd332e0628606998b21f43cd87b101c62e225cdc47b0981216e42d872b149a16dc5cd8a5090b71a6c51a85b714a21aa442d879b110633cc2db8a510d361aa43cd888307b21cac52690370d3629043c18a310ae61aec4f0809b1346038c37682c504261db469d858d0a36037406a88f11982236c4af847090b71a6c5208783146228d435d89e10136022404389a301161bbc5c480e30dc21b7c4b880ad198a216c7bd4cc58b6e294434d8cb38d52340242dd0c1164e161c0c58cc48f071cac526869b148216dc52886a90d760224043808b0f06120423b8cb30b3a033442d86e112e203a40778a211ef60e3c377879b11060f64662c323069d216e524885b146a331465980ab014a139425c8a45094616dc52886bb015602a468b871d14aa1f444578832998b216c51a85b714a21a6c3548cb30b3a1e0c41f84c7173e172405f8769144a32cc3c184810d3629042db8a510d521aec043808b0dde1bcc3cd821910fa220c6738a29118a1a1c1fc8ea290b732cc3c184810e56293434d8a410b6e294435486bb161a216c52a4cb38d361e0c2408a410d7632cc07186f299671a6c3c185d50bce135c2408a410b6e294435486bb015602a4044808701161bbc3cd8cb30d1237e48c0882e996716dc528869b0d5229043c184810d76216e37788578f36339a3c1c0870112022c6fc85b714a21a6c35485a11482166442b86e10dbe25c40748a210e5629340458089010e03bc7bd838f0182182c3c18e6b11060c9442d4c6b8156029424e84e09473441c52a469b8da2) (q (ReplayFast.packedGroup 6 0x215c51286e50d5221f4440879b07b20f3242bc0e314420e7c0458089010e32cc7bd83830dca1aa442b80cd011602240438f7b06462e1a50cc01901f9215e0458089010e1b9435480e31442029c0528e5702b204042f785e3146228d46a1864d1bf2332c09046a1873217bc07a8e74879b0e0c10c9086828700ac6c48a5481c7215c528802b14aa0224043808b117a36240718a191ef5038e0a18a450d7a215c528802b14aa22f46c486ef09021a840718d77079a29341c48d78879b1f9c22a847b010e018404583cd108e44e45b98dab0d063b346a0860a9af3215c528802b14aa22f46bb8a2d028629146c480a9014e21bc1ec845d17a6103c7fc8a249aef0fb48ba4d578952424a6a0c47b09fe3732689c7e7117a10944524a19a16e21bc51683d91a251a8642b8a51149228643504d13917a45d250cc79d1b251a8642b8a5114921e7437280e30286291435e86a090af038c0a18a450d7a00ac52a86e50d523504457887d0f361a8637784811431038e37286a10d5200ac52a86a10286291435e8d410156029442b8b890dde038c24084e70ed2289443c891f1451215e015885714a91a865288a31005629543508d0f88aa344a685ca2d07b245d2666ce3108c12fae1018844923f22cc61d4783896237320a1c74f0f06050c0158a55109a048c37287ed17d51e0e0158a55199a1e0c48f4ccd864211ec5bc491f9aae28d448f8cda98cf00742504c6582162d925f5c45508f602ac05280650e72309c25985fb0942139a0a1c91f00562954426847b0f06035c0a1837696cb0c8c1bb4a198b323b1c2d049318d8607a4378491f8056295423d82410d351e0e1c28389144a4494526469b909a1fb463340d78202042c5dd8a348057022c04480870d363dec50c8a4d0136268c3c18a21071e31945128219005620dc41d8f850de60d341a88d47058e146423480d712a500ae4988a4501160224043869b1ef631945128b6514a200ac41c891f1f0900ae4d1809b143229340458089010e1a6c7bd8455147a1e0c510838f16ca294483f8cf518ca28944ad88f120fa08644f08351107a033c0154b658dca24c45b28a19149a022c04480870d363dec22a888718ca2fac5168a2504321e0c510838f07e633341a88d47019a28c44418f710b4133360458089010e1a6c7bd8455110e31945f58a2d07e6289441c8d0b1f0924c60458089010e1a6c7bd8455110e31945f58a2d144a1b9443c879b126229443548cc587e6220a498c93101160224043869b1ef63194512887904322f0c28c86bd0f06288422a8a3d13c2026c4d18cf520fe41f441e8cc100be0ca4598896b08ca1c743ee8f5f0abe073c32b86969263022c04480870d363dec6328a2510f2086450c8a4d178614643c18a21071e1af40d48455110e2fac41d8469069a0d441ec82c701ae033c4988d0b0f3a2942632ca19149a31940458089010e1a6c7bd83251a1e1af441e8455147a33143c18a21071e237c5d189e10136105458c83751e0630a43e98ccd162611a448a89330de606ac15c83b89a1f115451e8a19149a319466287831442022c04480870d363dec1c788df17460c9413189e10136105458c83751e0630a45898d9f122a2f040d58f3e998b115451e86551d7931963c18a2108aa28f423d8a2d18ca195461b888b148a1f442a187511de2309c51a4c65943229340458089010e1a6c7bd8455147a1e0c5108c6514a241fc67a809b1346343c3d38b33198935163ef888d05da34ca662c38f13c2026c6624d0f88aa28f467a838f13c2026c4d1886d0c2e2ccc662c323137e43a2632c08b0112021c34d8f7b143229343c18a21071e1b9405480a707e631946e586e50d5210f44404c65811602240438f7b07e60c8c05480a7014a018c0308457081e2d2c1b98a35048209fc106823d133e0d446a3801906760f540668a3102f217547eb478381160224043869b1ef61e0c63283231462048c50c8a4d08aa28f44f0809b13460e0c5db8cc5073e289410c835101ba03547b0883d1f52243448e811103a641bc6108b12998b2864526808b0112021c34d8f7b07060c8c05480a7014a1e141068219144a09fc120837306ee103c08084571ce2053a632ca3108aa28f43288d4318160db42b98455147a19444f0809b1816222c41e86bd0d7e45123c2c3230152029c052903706a20f6406684571afe053a3c1c5ef01160224043869b1ef628645268b0d146a04e46bb83230f060e7c51282191fb11e0e05480a7014a055c0ac81010f0a35e41ba469b8d3632cc5288a490f3a1afc6ea8a310f06183c37886ef01c6418234dc69b0fa2378c4468b19144a103c51683931c391a6e22a8dd51462021c044808b196629443c18df90c1e221c23d80a9014e0184632879b10de0f6434d87990c161814662864d1d92006c4478177081e0cd422b8845072a16e42e085991a1e365a34dc455147a32cc528879b10de0f645db80870112022c3c18df90c32185c23d84ff0f0e2db44228d45081e1a6a6a2c455147a278404d89a3111a302c6098a3510a229145c487df05862cd2632c47b0f221e4c6a28d81111e3af42078d7c8f0732cc5288455147a11ec43688711b761e6c3d387a907b229246328f8d0f060df421e8393144a36fc5168b1b1bc60cd41e78d450f2136fe22a8a3d176e278404d89a3203e2c641958cc11852) (ReplayFast.packedGroup 6 0x3b6a42bc6c51a2d1bf63f8912c8d5300ec83845c78dba3b8223dc6e1229d11563fb902884f3119c84141f5908e42720a8c2bd03e904e617e8f8a818707ec86440ab818a41d2054c6d920e5029e01580150026005c4c6408b98de02260158013002e0054746408780563092032c0151f01018e5608b0b10ba2b42030d00906a100ae0458089010e01947bd806300560e04510402b80c60df40158a4100c229343af85f910ad018e0458089010e01947bd802b148201845268db114621d7c23d806307462884191897114a2030c3cd8d550e1502961f9888080c700ac5208061149a1d7c05480a700c629444618d0d07e61182031c02b148239a451a875f198d01860158a4100c228943b18063146228b44d1406380c228940318a51005629043b186fc80c7115451e802b14821d8c0458089010e01947bd80a9014e029406186130f36018c19180ab14420e7c1448287041a09041a880cd04f2395a055c08b0112021c0328f7b0056290406d8d470b1e026e10684810e25018e0458089010e01943544061827225c452880c30f36268c518808b0112021c0328f7b071a098c0158a4108f602ac05380a500c6018438587091a9208dc240801901fa026c66380db146a28842f184e502a2171c42249a38056290423d8c3492e304e437e46ff8d963f2237ec0ab015228b46b545bd8d8a32f209cc02b0eb6290204dc08b0112021c0328f7b08aa28f44f0809b134616342c7883b0c2218547b2835080cb00ac52080651b221d7c1cb8a511cd2331c51a4065805629043ad8a4d0056290422a8139146a019452a8b0d0dfa12742488a310b7a17ec5b6857312e20e541168cca8dfb00ac520847b0df901960158a4108f6019437eca2d0e11019609c8a3500ca247c6638a5080cb00ac520849d0902115403080650dfa192a2deca4d146228d422a8a3d014e029458685fb072a039c37f814e827300ac5208455147a11ec05580a9027228c42de848109222db4422884f10a229545228a2d211628941258721149220bc82187d114a21c7c30988370b1116f623d80ab014a16f209cc5a5027200ac8068a40999b0cac7034783882a3c0a2dec4e709c216f43c14cc781861e6c0158a4108f61c24663849d1461332e0158a4108f61c3c81d8362998f00ac5208455147a11ec06186130f363792635c33b10891bf6307813919a61bf2623c383069d30e60678350979f083481b40f9803203e2516c02b14821e6c3e080c314a128a600d81768ec31d645d346ff82022172101c0db07020d3a061c0c31a1e28c206bc3811a8d030e0158a410186293406b80890ec2080c05480a507420a1c6678260818702240438061011628a47bd86ff1b2637e45e780f91ffe030c43790b707b228b45a783d10c9a103c212888f14a92f3e0158a411b263f323c2c655186d1bfe06b839f0056290406b8bcf044e080c37f820d011602240438a290f0a3dea5e7c0d70056290405480a5073e1d8c1444bb981ea0e641b14a298056290406b823314522db443783d907260d7a514c02b1482125c06b847b145208cc3b1870e945300ac52084971b2616842cc801b00c243ca354c3831ef5080e06b802b14821d2c22a8a3d08f60224043808b1b622ee424e8c6b097229342f7870f1b4e128c2598a35144208341138f7b071225c45c98a2d067a038c52a86511de1038e426884481af289422a8a3d13c2026c4d180e3149a035c522824b070e080c35487230e4a21bc43688390d92284430b861906ee0dcc59988f1036242ac5148a35109e2952354c455147a0e1c12589e10136268c3548a35109e29544368bb710de185c30c8a11166628a4445888d083641c2514c9e101361f7c3ee8b1294230b0c15f82688d53128c0158a4108aa28f44f080ab014a026c4d185ab093a137c2f78a211a5e042c329837706f220e4196832f22c21c7a101c0e3149a035c5228a25070e092c23d8089010e022c437886d108a183c1908df906e6103c1018a490d8a1c84703871f0e4629542d587d1198e22aa101c47b108a1aa40158a4108f6018c19e833b066a25c411b849714221c3c267859881af035c52a87ed0112035c52a884d08f600ac5208845040627b63a4873a8407080c12d46a9945a374c1ef860b1a8228a206bc0e310da21bc04380890116115451e8df907b2186430b860f149a28941c38bb70056290423d89e10136268c3a28c39149227b43e887db0fb21aa45898a2116660b0c15f82691f62035c1208e65146927b60158a4118721d1422a8a3d0116019468a888b146a193442889ed1a451aa622a8a3d005629044f080ab0152026c4d187d10fb623bc4178a2901ea1aa41ca870706cd2dc60fc825a915b1d1c424886490af311c4324143919a3cea071c02b1b622902015c857005629540a1884701c6288445688b9179d22b60718a210bf2050a42bc02b14aa050c42380e31442215c4568f2f074617e45b84857828600ac52a88b90286038c510802b14aa0e8c42b4cb383f608e20a1c143005622f452a4b878bde1672354c455147a183c3098a3101ea16821e6c2ab0f25050e52680e3144202a405383cd14a2050c354839519991aa60158a55011602240438f7b070629440718a2110ae0e7c3548a2490af02a4053806300c245cc23046a9828600ac52a8c971a1621ba1e6ca4d011602240438cb31ef6))) (q (q (ReplayFast.packedGroup 6 0xa8c8e6807302da2fec154860d0c16193433b911d19ee465a8e6c2a3107e01bc8e5c07309ee3b726fdc3350f261ecc71690291bf547260df80c5024137364688dcca38f1d6c61a51c58822104c589503f84660e4c1b349f1919240fc4f851c384921f5c38f51c1848a415a8cbc015232d4176468905ca37f149429586b8a37b0c7c3a88286881310243e4887ea37742d462c860aa37342d43058c590b4146de69d8ac4a36b1234270851d08fd46ce039916122c935de1128d76a36314ac8b04c738ae231ca8d1c5e7234546be199883ca35b210c1b151ab8da21ce43a1874b04b546a6117836683b703d40ed51a7897246028d2c30304b545264579148a26f1b4489b51a38da21d2474d4de78baa379a844c75721114686189827ea1132004844519f897a010a8ceca490e7d466e25e8742a3330be441851978026005c4cd51958fde1fc46675193924e23c28c8c7ed117a22a28c7c4ff1dd1463625e84bf0026010a8c5c0170026005400f4729a106022439485d0a313239c0245187809a13928c2c6dd0db600fa8c0c7570c8d45fe2f58efd0b3945ee1168362a2eb08d48838710a2e712d42e54e658cce39928b8c339066e266a8b6c52f118645b422e845903320e8c03982cf07a60f3c65181b7067a189c0bc516d8a5e0b540398193220a0f4417a833b0f620aba8b5c7950f22082415642f38fb60bca8b4c429114945960788360a2c7209c40c82dca2c310041ff8072a2af181c302816d09ee01ca8a7ca01027145364668d609c330fec70c51499942450c8a4514b8bda1d946f5514990fe21f431f90a085630b3415850d79092435a8a3c2270e1d4516112835ea2871f1c85042a7854e005289ec803114944ee3e98acaa2730fc41f78072a26f1d2404543fd87fa0fec039512d915e0292652c88d18263292895d12b0dbe1b844bf512b8f221e5c18087e91f312c5e41f8b16805700ac8955125805644da88ec02b2279441e0159146a1d300ac8a650dd80564522006c02b0019428601590a08f9700ac3e55035805640d2856c02b2159387e0158e1e8c8300ac3204bf380562fca5ffc02b17fd38460158e109c2700ac7094f1d80563c72640c02b19013b960158ee49dbf00ac76f4efb80563bea76ec02b1db900560158014802700ac00940178056005a705c02b1c1530f60158c3c9c4300ac7104e2d805638b26b3c02b1acd32860158ca0992700ac6494c31805630c25f6c02b17d932160158c8493e300ac4f84bb180562ec2643c02b190d2cfe0158b3e96d700ac5b54b8180562e02026c02b00992dd60158b7480e700ac0394b3980562ce23dec02b0f792cf60158b3ca1930b1c3c0504f87aa0f3c0e0904ea18315d42bb8b5aa1770d341a886f3030e146447850a384362e24163834ca13b1d3c3f79089896e191a841c02b00ca004c00b80150086191a83ac02b0c5e18ac039507385ae08f2838c02b214221fc16c83649c7b00ac00b8e3c9be300ac33c867b1be1419e015823321161c3c2969146a0c320e41bb505f84962b92821c83f1d3540ee015866b183236942168b751b5940b64658d60a05300ac8a54b8580562e14854500985b60b641b34fe381e20e54753491d8ae6162c3498fdf030204940e980df120e24727ecc85d0ca215cc3098d1510da16242c586931b92223c4388519024a0bc416380029f9300ac3de87929f4317242e885e30235310e4048c429f3300ac00b8fe29f17154c30689370c0a064c6694f81817e046a724c1c91c913dc610c86f29ecb2104421873f1d560c1412d4f5980360064250807104793d3e37988370d7a3ea4360895922853cfe2f3859c9dfb00ac31a863900e53ba63cb879106020ab2770c11d03953b6e01580150026005c4ba4ec78f223b1c3ca4ec980561f9c76e8795114a3b1e3708ec585fe0ab2761c02b0c6218cc8508e1e881700ac205887c9d4706741b04e9f8056230c78e4e9b805612747e587090e1e3a6429782d900e5004642480109b0f211c6c34e718742233465f4e6b8a9e11e42804e69803a13ec1574e65805613dc039862902ce181a5d2c757174938c619e833b1329334e0df8cd29c3b07246f14e09830e2cca6fdc16d07a9379e25a85c89bcb1f4c54b4a4d8ed229326f1c1c10c0d375646891549ba7092c126821c9b9b078c35b4dcb8fe6228a6dfc429084e3dea6d8c31d08c1365e015882d10560c742b78e09176222126c8c119011936260e280ca9b030e9473a4d7f882a0cac1bd4d7d99de2a226bcc02b0d4a078471688309aef09541424d6b8c2636ea6a4c2d7079d350635f8ec29a4700ac3b285710be6269435783a30742013485284e508e6323268dc32b1511345e29085029a1f2a9c10c8a729a1b1834302819302ed342e036864a99a703140bb4ccf8056004c8334ccb9f7a2b52663c5270c9531be596860d0c0a064c624c52b0c95309633e87fd11452db63ff88a4964f00ac00a80170026276a586c4c114ab138c2728525094129460258288949b012c1434a49860a01960158064948b0cac624407d868201f2520c76d1d8928f63d08d1a8e8320fc77e473d8056063c03946478e821cf2321c64300de191a51ac839223928c60138b26945b00ec8514a25804e3d9203ec88700f9288601c8f4e9243027c49049e190863a6a4d1c9cd1eb114ee3e1905e88db11b429d49718ab2) (ReplayFast.packedGroup 6 0x16dc5a791570c0e023c4c1809100e20a8c1df84d709aa496c93187930d7616749129266a4c728e44cd525b884a1152912c6f3041a458a763c455190234e42078b2d244a45e430286b11bc622842ac801724b9378e3ca83cb0c151ac61838b11011d115622a849d1902115437d922d1a72120435881c912e2126c6f19217164d378e0e48013002e1934207925b0026005c4f486750cca007c4eb90808d63320422a86fb245a34e424085b709ae131c26a849b1bc63a1401f85cb242e1ac2742ce8500251ac64f489db0122007c2b985890c26420435884430d5d11569318e1d085e34e46408ec71c3a498c58f80170026260c043804308aa029c35e8481247e228444d84d509ae12642ce9267802e004c379876912fe08647bd80f724cb4164039523fa47e181a931cd3919023b1c70e8097060e48b4588883f011e135c26384d50b3a48ec05f8607173e109c34482f9060e48a2930c6f3154e3af457b4ec7965a489492f8de70c0a25c42ac917d00e23b1a6f3cb2d1bcd497e1838f011d8d49765f4899aa4b7223c4cd5259969e491c3025257802615448bc4cada2c20ce4656525596062bf46c28a84a4a72aac90a8e071551454e554915314e548ae558832b24553f0621e8fc0a4a3334c3044c818eb632027f0cfe114ed493e8b08364a49b2ab454c83250765000600089a8a497485455092499a5e296a913ccef15612efe5df89b4990334e42078c81237605d41df8883248e181421292268baf175c76a4ec1881e3b02923cc5908ea0242687cd0f151137966f28a94a48b0e0c54e524399de2aac5538aaf14e62a247c3c79d1f0d490658187d315f9320664091bb038248fe91d921e99033204463887ca47b08ec16e52278c9a3b062409234990334e46408ec1165a103c24092370c093b06596922509022c7400b8013164e3a4e4cb89830f3a3b02640cc81165a34e4207842b05fe0be43058175077e05b40478481091a01cc16e820d0e9e489a640cc81165a48942178b2d163a379e305801700263a4c2504c819bce320421b8882a1b7436c4414de7965a182c6f38604a47703049095231955e2c0c5608afd15a2480e19585731c0d379e04984d909ae0be4183809709aa131c418889b0e9e1da46f4922923ee110c21b86892462173c420920323ea33bc6f38a88a4630314055921302b1480e6f4840f090213548fb835f041a480a750c22905b934e67508d391c3a48c2750cd391c3a3a8400a522183c201ca750cea10dc248b2750c0931d42006491091ba9d431d6c7505239854a082a919c42b085a0052750cea11a722cb49198604a46f193491ac88f240d48ce0e4923188420052448cde90de64804448522f95ee47645824ea18eb63a82916c30705fe1e4a915ca8716122a741c68a8716922bfa750c01d09422cb40378ea0a45323444185209a4122c22913cde924071bcc9018af69d433a84912c1c903821822750c0191d41379e03e8aaf14e62a9c6f38aaaa44708a40395213831e05da85accef155d34e69098d39012a006485a922182ee063c90fc4d70b39314e1928c5297d721345f58742a4271d6c909521d864a381a90dc6c50e3d486655e86c51575417e82f8a7aa42f2ec44415215954215cc54f4fbf89ae3efa909cd39012e025400e801909422cb40378177242610ba8eed1dd1571484e33c86089a73025c19d90b5079634e436b87050eba1d148f34d398eca34e2908cde9241f1bcc5208a9704322a0269cd0b5077e220c69c855108f61204212920da40e482e3268cf6a3ef10f421c8830a1530e548544d39a3ee42d41df842502da0f2c30284ef0a9e13f426b874f0ed234e26f3c79d1f0934e60398883067612046f3833b063a214c69c82dca4132c048208afaa40f3b2c5854de79bd2025c04a8019081e379c2e5859d107e046c12f80f5041647d41069202a40b480444652039bd2223437992009fb73f6c580520195e21f4c57751f78eca47da8c1cb0b1586460c57651f78eb6007424084a1165a01bc3a7876923ed47fe3908afaa3f347e454e51fd812e479a8fad1f5161547de23d860b0c0a0efc32686730cf247da8fdc6f315ed47e65438f7115ed47de19d8019081e220c8fb88531a7247ca8fbcde923e2223c8faca8715ee3b3c7c28a9ca3e70d9483b80faa3e32bd457e8a851a9a2a6a8f7c7d3112147b65858ad10ca22baa8f0d1e1159147ae5728651159547a636e8b789bd337a457886c515dd479e12f820aa3cb2b3c3288ae8a3c70c6416e51e18ca22b8a8efc853108947763098ae2a3b70d7c1b2839901f5476635f86f2a3af0c8c1b951d386462d2284dc3231c0d30ae4268c2aa0f321442e74f298c4623448974483a0f220f420d8f28875f06740cf860f0026005c42083af23a625d41958d71132a0d841ca8393222225fc2418415232e213442780a72136007a241c013002e2d245a58482875f064c037911d075e10948cb43af80da21040cf819307aa0abc037911d081e183c0098017107e21b4446888f0f361f4432687910a020ebc31489e4875f01b40bd806f002e004c019896f129a0ea40b686070c1e2cfc317911d033a067c59389e9081e223c32a865723a622346838871058e0ebc3288483931a21448c543af8fbe2c4c1d78b3307d2120c1918f9323ab2d6c1b951d390820df41c18361132947461638b34a39f)) (q (ReplayFast.packedGroup 6 0x1a24468912120b24882951c5cf017e3b52875c59d1fae13f494890eb053a0b240099197014e3b6c914897f13c633bc8ae8eef1ff54a4e20a8b48a5231b841538792a4c71284596806f00e2181430587910f2a3b34062883f0dc20ab42e78097062e48a434452438dc20a843cb51df82ce05c44e9c9d300e5346e6778d1aa1d701cc15680ed011d3f5e30292430c15356606487e71ab2323483a84d524c5356606487e7077e2c7c26a88bd1152229482c88310cf620fc18b8793002a0ab268dcaa71a1e2f0c55449d39efe02320e1c3231a3503264e992972546135c7eb84a100e22cb4305806f1d9a0064159874f1ab203248758769077e09748ef81c30ce64a6c43e880f25213f5e8dd8fd72487070c91d52358b561c8a5c2cebd1559274e4e9864d21d612043a79207254e2e144475209a46a2e146a0c415155d2e1620a8d4093a743ac3a7876913a6234494a92aa93a7136426b848118de4a4c2cb920724122e1492192a9072a056464789d2a55348246f492a8970b12049038499098e135c7df85cb10820404956837d1dde2e1478452ad87b6454a955c4d709aa1aba954ceef22a60cac20a8ebd07b620f42d48fe0a54f2abc57e8f53160535066a08aa6a54b0cac20a8e1516320f6c4db8fef18260f8c6148037166935066a08aaaa54718149498b2ca543480458c529f8a561812904caad082a482294ec219153543ae8758ce7252f18b464650eb89ae135494b83bf090222f487591c90fea4a6618b8830a39319e433d922ea1d722f426b84c725021da426c8c6f136622a424c88410fea1fcc409929318b218bc2cb860d23924a6494d81b708be43ac1d3529b802605da94cd1612152328c22e52978cca22ec35792958c463232949c605247e025462c5291904e0c22947cab91592477469d528d957a42f45735287843247621ddc3c907750efe3b283be87930cd494343bf877e12441e4478985fe0be416e43cb88ee11d43cb922d16220f2c30681c90f114a0e55c8d3b15910f261df848f079148361c18a92886f0a8c3cb43c9990e1d3c21b83bf08ea11cc26a928309ae11dc9068c6f07921832945cac31a762b4a944c55b002d0f261e488451b9a4a24429520d886e0efc23a847309aa4a0c23b8481039248349168b110fd2005a941c42b085a005c33c87f30ab50efe3b483be9a3f072468f527f90a2211419e833b1da931de57c91d315010efe93f849d077e49fc316928320ea165c26b84370a56103c24084c70e9e108421183ef063a31dc19a845525160834165822910a60f5442281750d764816379898298ef47c490282a318ee48f2902cde923ea4844902528ba0ea0fbc19a845521520b2c1ea85ff251302ac2e55287867608ea934c8430dc249a2942c67525022dd46d25283884a10da940c6751b59115619a8454a4ff0efc93ec75b19190f1e0e28cce87770f1c1dd82dca4d7214c935527b955a35c454c5279a316340488852779a7627a293ac0131ef63b6c939d081164e3ed44f45271870e2d22763c01b09fe3b1a642c8c3190949be3148072a4db2b042b98ad0a4cf210419b83391da9496e6f28b18a45721c45578ac1160e2a6c5368325219940fe0ce819f06c936f604a8dbc9d832a840858a5a92e3458481f44378eb610da450ccef153e48542c4443d887610f435b489b916632123c4c559002d10de21b83bf0f1217f492f81c912e241d426a81c9085e226c450905892e314ac646917d003a25c400b47899d8210dc1df848109ae136426a925b0b2e123c93387889e9f30345854c77854200543708c768f13188c20787650e9e1da44298f4f0fd610bc0e0860d0f1249ac677922b1542302c5524f4f8c4641d42078f7f20b247dc221815924da02340568c8f19de48ac4da89f3154e2a845528d0f1e9d49b6217922d24be023c08f88430c02032a935cdab0d0a0232934c0cb0119499e1df843709aa14ac3f38b11094241d4931c8bd20b148965578afd1ff22a12760c4c71d82213c33a84d70b913b0621b83bf1d8207242fe925f085d3b0621b84c709ae17242e5883f038a3206916842e912345841b04437886e193464083bf112218b47605199860e466221bcc81086e347c2174437877e224426a8c8120ea18b424082ff060e10dc3a78de8886f481c207874f20b2481421b9224a4bb172c669860c99030efc448862d0902320426a86791142226c0e49199245f2c9c749c017002a004c7494c8191220efc83a84d5190248bc45e87f320b148be68f8c5900263b1a68fc095038231643064c81877e224426a862f012e024c18382f918b218340bb8c810e9e347a640c897106122461df852b09022cb42638c8d22fa006c3588c81112218326dec097085d22466de81c9112210ba69bc31d1a6d22463138b3f0c9a0c1c18181c9012e1a247a882f905fe103c5d882dd041a22449174dbd803a006c44d889f10fe42846de52379a762ae2640c3bf191a1354596840f0902320491b83bf24b72cb4646801b1d8f1ac43064d39958234ec5684c8180361ac430681c91136228433c9199002d1ac60c981c102ed0efe3ad83be88ab40a41b243bfa4b63b1c70e8455077e1ac492b8d39081e123c92e46b1877e193422a8c811a72103c240830708560bfc91686b11bc61aec421817509ee0f548148769111e47e21dfcec71c3a11546408d390902) (ReplayFast.packedGroup 6 0x1bec1df80c9040a1364647875b0e9e38bc1e04c8f88f6180c38243c187b20f042e2917913c62654984897e8b8b210c3018dd687831204647851f0b8a323c301864d07820f5c15183f100e51bee10280c9077e33143b486fa998b0cec72c46fb8eb6136410280c91c5e0efc24086fb0d76210c1e783d11c921e3c0ba912b132a3dc44c146fb8e9e1d6c26c8205019238bc1df8481198a17162e286fa998b193424093130c060f4419e86fa87830cf41e0899b18a21e4a647c60b078a1e5a382c33b248d171633d833d02ea00bc92b44d98ed2136471782050192455c151860702e6181427e874f077e120438283cf189e0f242e24705969e2d9c16b86fb0dc23bec77180148df726544c1898d1a9a25fa26cc0c9040a455c15186fb0f261c1426c85c590260b7226cc20501920fbc8ab444984a60c22102c205198a0322104cb011cbe2bea102c769191e1d6c71780c9251a3d9c305816d12f219343a785c5067637a41df848123ea135c26c84d5040a0f3c72989fd053e082491c80730ce6198c24c92dc840b3d9c30583c507b237a48fa816d12f20cec24083ef047e01cc24c8205107e082c120844923fe4bf2102c64d108a081496c92dd0ce6005418b8c5106114b66326905d08963144914528d8192171419d83bf262e0a7c1f783ce991f1da42e2875b0e9e13546478ce70902472488cc7f5117a4a62647c0c906760efc6479317107e0a7c6a491188b8b1d3c06492590c9a3d9c8bc898d132e4c54064875b24b23d9c8bc808f0902339c8e4444987b2193419d885325b24b942e2867325fe113c224815726324a344455319953a2b0c53791fd8646433288cc0c90676211488c91fd0cf2225426a92fea3fb0cec302931718b20a7c8fe53178c0a181c28f816d00e54c5672f899aa61b4c340395313a2f21e44628899aa3b3476475f879d25394bf65808af1152e4bf454053118aaa15643a1530f86761b7491c825900294c361fd8882a6170a7c1055287932a260c4bf9287132d4a7694e8a84a613260c97ec219206d491e15583d69c5f03241df8335248e4bf4295859720ea40a47178454a5fb135c97e5307866a0fb48545305893e115297ec0c91882491c1df859d01ee03bc97e8745066a120424c902900e60f3c607829f05460a6c0b989db01223a4a97ed2470b3a03bc07b80c918820efc240849d09320cd48148073079e0a7c15192fd130549f63268e5ea48f49f492353039a76007a972d2e50c094c063098abca5ff005491c8ee305ee20c2947c6f3251e2bd2923c75b094201c403780c9077e491c8bc876923e60cd411c81fb22014bf64cb8a4113b54bee6a28b34a47348e400a51f3866a0fb48f952f98fce472a923c3350a3e2cb48148705079e303c22a81750e7a0a8c14f9246a5ef0cac8a94eb9812e3ae297acfd70b394bce65e8a70a5e33f5c8dd8c59012a48ea928d2510b994bbe2fb8c1a81931d9406452eda4422aea975d2a915a148869108afca5d30d941af839d01f54b9e41b8cbca5cb16e442252e394421c8a970cb011506361457d52df8bd6457296ec88b25b61f4c57e8acb1576275c57252db96062b3457389d715794a3694687d315fa2aec85e8ae4a51b4a3458152d98cc2181296bc363088a0d9296ac0cd06c94b4e062803ea5a32abc5528613153d460e7c89182a3cb47945844f919f222b0a967c6a508b945fe079917e939713f44e552cd861e0b72965c32b070e4a4a4e3c4fd138d4b26552865115410b4e169840ca54b4a9455252c78d1e187a962c6fb10894b0e27e86630c094b060d6815ea57f2b2c6978a669df33be456652bd876e0ecc1748294a5772a849548d70a23319ec04a91190c0e147c62c87e723bd4ae63f388a8a56f2ef44d84e558322395213dc27b08ad4ad65608d4315a143160cd90c4a5672aec6c58a74a56303ac92752af80da05ac04782aca55b3cb451d52a9958e184c559489d913a1812953cc59037a19e445440c98eb6032294ad193043949ae2c681890b11171e04485c71d1949a60868a2ca4c32b4c561903d14dd02fe05f803ea443184c572520987260d8a902c79106021e5a780cb19154d389e75e8aa89bcf1ffc7804d5995a22b0454d8bfd14d90a763ff829d0f25346e4268e26991f22ac0de860493a708bc1af41bd8aa6316208cc64d2412481a064c0c9077e12046ac89d30a56135c646859720ea4a542638769063a1d3c68d91611bce0464407845d18fa06f40db92690b9649aa08ccd1b23be3dfc04683390196323c656811906fa083416587930d7649848fd91eb0de62a9c3798ffb14f9379e29591610e9e323483a831d0ed24a5406483bf1bce203c76cc45d08b20e548324de78a56458464690750b2e12047bf8de709fa17f43008ed90f260b7435d883f108608347df90a9023e032c9024ed9a2c20a741658013232e029c76d924f06ce25fc190837d2525379e78087951db2030c92749d39ab203242408de712f213dc596876909ae1d3c4e988130f1a498c68d92210b39498e0ee9120a44303dc077916100e63a8404649d38192379c4bc874f09ae13dc3b48b2d1ab212048ef86070b3a199c68d80f701de274a6f3c7691bcd43ae1ef83b69bcf356406490eb0fa21fac3f491971bce2ed491f50eb81921d3c26a84c709ae35649318499247e16747eb84fd252243ac3c9883f2546)))) (q (q (q (ReplayFast.packedGroup 6 0xbcc32d865715962b949a3c5db0ae2234435753418a7a14225c1c7d326824d1c4458b83144626b45428d35148236ec67888571a8a41041618517031641ea9a3c7d319c94d162a085a7268711bc25553418eb6361453e533f91a238160f18c72930b186c2454059871a36a44c287ad00b2428c1948e04a66f15c42ed86ae98ef321c3ad8c7715fa2bd4542924119c931de3ad933718ed4cf6311912e9fcb25ac7f2533b8b4a4cec3e893389ca7184c67a8f9311ea23c449c88db052e394a99dc8d10ae2176c330905924de1aba99cc88b0e3a40744468541036a4bf606988e098ef2a0454b838d15e237a47c287a915f227445078a4725fa31dc1f38cbd083a3d7e3ee8f5ea66f4cdc53f8a951f0e2bba99bcde90fa6222c32686fb259b36ec9668b76a66b040409853338962010a8bac07122e94cc655487d315554cbe07785a0a65b13a43bb532986fa4ca4777532b8cc2176c2e5532981e20d9a993c6c70e394c962e884cf0b994c8e1c18a8aa5ff03dc97f532182020f6a6e7c28b1b9d4c7e1ef8325076142ae36490aa9fd309247f4531d870e29ca98dcd8514e1399e73383d4a63344e4305878709fe0f041ea8899081e0cec26a531587de0b3c1e7531388b211740ef83a6a61b41d430353098fea4c0e18b83089b9719e46e553018fe620c244cc33d11314bfe83a85a0a5cb12c423f52dda59a1dda96cc6070c0a05b42798072a59b183c2748604a58b05d45a7908f07a2183483a926f033e148432550f38b4243cc2cc5297a4de4a3e35a84db0d6546ce1ca91b2a51b0cf44f14e3d802638f2941d26f22ad433e3f590cea4df189493752818bbe37326a4cd49046d497627e87e90f210b2621082c8a3a7188c2cc502187ca40828e4d0c910e13ace8479074927736a449d830c9d27083c729c327048a07da69cc4f9002d342e0388d0a932b29ec6c28ae6931b19444f248a1981e0f5417f82ae89af30244d144d5932a26344f1897f070e474a1dfc397143908163068173245d046600b81730c1903263a7800d81921d6c102852b023234e426b84c70c1e0efc26a9281094212048e488af0ed222a400687d11d251356064875b165a081429584a1023234e4306801b0c6613540bb80930c4e131c26b925d167e45f430788a1165e0b3475948a18ed2128400e84811bd20ad4450800d2142458c10686f325051356064875b165a081429584a1023234e43068173167e0fec26a84c7077e1da4729887e9d2737a494392371a760f0c3794e53901e3a4c7294d39840a14ac064875b094204646378629165a183400d84d709aa34e40bb81b711a21ada69cd28d040a14ac064875b22fa2cb408c8c6f0c5201cc21b84d50c1e12043b4831d24521f4469c928f14ee2b2c6728ac8a51f48dc52091f0a51b03243ad8b2d023231bc26b84d5098e172c3068dcd01554a2682d8072a50f29dc56585bd159949de8f88acca48f1ab422e5211849629d28f8cd3b157947263f38b10a3071b143914e9385364a22717c043007e172a064c48f093a081431690750c5e14ac1df8481019238bc3b491391ee23a4c1e883cf02ea0a7c9434e9387920cec19e8e59012247c40468e929ee344e41518cc50476271e18e913905b91a7e3288e5e8d3b092c54043c1a2720f4a08ccc87040a14ac8e4869d0c96067c4e385ff0c9a0efc24083c10cea491c903874f0ed2046460791f11116484490043c1a3921a744e383c10c9a1a7c33c867b09aa3dc234fc48123061d3c96e469d840a14ac31480730d3a1a7c1e091ff138e120418888310fa2491c332864d1116481a923c4910781271e1e08477040a17f458889c7240a1f4492380170cf64724326860f0902222c9454eb39d6621fa8e4c48f078308142ff852b0c1e0efc24080c909ae447493b83c1252e2cfc31692c523920cf44f48ed526050f0629583c10eb612821e0c52b0bfe447426b90750c464724847833d090212741e051c986760a7c1eb43c1811e47241e05277840a14ac1df85ff0192447426b85fd0c1e1204647928d10860cf43cb8ed50546007c83a9276a51b14ac2ff911d07ae4b1415190751919491e3398677002d47fe3318667002d44f69808ae6a1b70cd41f683971dc70f3c17a84589cb344e472c807285930c5c22e4205840a11d4302820508ea006c1648ee30c1625e486d512b909a44f266dccdb14b93b8e771867909aa081423a89791ee3446400b4ee3840a0b2423a84771396124424081188593081424682c887872a2c10c8a748593081423a860b02da4c3410284750c1605b423b89cb059219d433289790cf2005c26a874f0785394e72991628787124423b84811bd2123c947820d091a1fd4039829b062220c416e889507862112729c3c9079d0b26102847508ee272c4bc860b05921d3c0b68e53091a44e212ec25d0611394e1df84810922394c9038335079e1234326848100e60a6c00b86730cc6123c96e4e538ed212446f4864d003a120411d91f5091a123c03991630536005c339866325b90b2610284750c1625e40b683bf1ca60cd4246807320520f3c14d82c91bae005a729c20508ea182c4bc849102da1354246876900e644e400e823b1ca6005c72cc29b2599394e2ac90589baf152c2ac8830939725e44e59205002d112618984488df732f453e44d9908e22d46ff43c19daa3ad2102c7650ed2) (ReplayFast.packedGroup 6 0x15b42984431a142220a004c05d0eb62e0c00489c9147e281c55c8af508622b8c8ee8dc91a0e21c44458c370d220b1c3ef851522cd10c62b882c11116223c3e88e090cc22b242b9934b0e2e16ba004c05d170600244d689eb144629d4542843114f637242cd8d071a8a30dc3d49166886329d435e85710582222c3e88e09111e19849a58a768013017421892ad0862017400489f7158226e455b859b1b923ce48e98c3722cd2c8e80f8f3480b31a5c4b3855e801310c435e805d1706222c3e887dd0fbe00344ac888f2696016463b806f00e2141c3d984f70ada472c29888430c1e17fc0048aeb0d261a444dd8b228013223c20786bd12b224b479c800910e247241ec83d1154a0f8c79a4c77911e103c63b8ad10ce619dc5938fad153642d443c913905521e6c62740598eb60174218888f081e1af4006888b0fa22e0c02c806f00e2141c3d984f70ada472c29888430dc21b7c307860d047243ec4ed92c51a8143ee35e892d12b2222c3ee888f2696002443891c907b22a444f28e3b81820d9202cc75b00ba10c435e892d12b2222c3ef87dd111e4d2c2078b830eda31dc5758fad153642d494e887917861e6c28c84851ee201648ab81a71c753eb620782e51a8131de447840f0d7a2564496859b1e7200248e48a9105ca2a9479a89a78c3a3eb2218c387170615c416086bd00ba24b44ac91d3134e198433386630862222c61b888f18ee1f44560859b1e72234478b817b166643ea78bce2d24c935ee3f58317084235e422e4c778d7a25644458c37111e1f44207934b2316234418b8d7908ba2b440049161151910c604e80a1145e28cc13785730862222a4d3cb830ae20b0402e888b0fa23822172d029066a03461e883cf02da364a02ecc8700ba2e0c0688a431416273453f8abb15fa269c57292211a0e195432b88710f4e1ea463b8d03070e0b8e172888d05c60bb41344d0384221bb42c78589030e340a63bca0b148636a42d689a2934f19344c2c5710582234470487d110261fa43f5888d014e103c0ee845d1af61ad2160c7b301922612068c05d17060b044d689eb144629d454280d114f6195432b86130b36341c6a287a9162636a44d38b3312ce3c5a068ca750ae21a3451186bd0c9a00344c288d11c1237743e882b701a22232160d29700ba0e1c16049a78caa195c3098da9000621c42d6c967134d0b062d68a4f15822bac63b89f9042e0b0486f45ada5563ce42cd91d30d7a256449685ad156e195432b8b131b522ccc4b386190abe21c40c186988b5b3ce48e986bd12b224b463b85ac941b1b7c5064c77a3a61af44ac892d0ca2195432b933918ee367a955c0a3013e28bc51d86130d3116b60688c130b594a5e2b8805d0d7a19345c1800d130a48de6708e08a3a709243ef8d32a0af146c3774faf81420274125826e9c1315c44688ddd0f6a41626eec07303c24a5a6c9c2a300e526ae1518f7f165e007a4c2c7b309ee1894298459b8f4e166c6db4959807600e439140098d7a121c79c892d043231a43798b33198223c42428959001232544d588da81a31af42438d45125a22240da8d330e3a00e42a080d086f7289c1c6903881a34cec470405d8eb62e0c5778a7d190e0172059cb3f22ad017657a8ab9140e28fc4e480b3106e254402e8ae323ba195432b8d0710e216242c58b13058e1464704405d92a21b24363883701a20dec02e49518fbe39da1bdc5451b25034641c81b50366223438c837a80bb15c43468ab9140e28fc4e4864d11c2367c4a8890311b60174245858d01a22612059cab9140e28fc4e4876d01662b8c8ee86510caa195c6838871058e32f43ef80851b3e2c4c4c38ba10f56002428c8fae816719342b880b30722261653285f51b9902ce4e48a3f140e2ae434680b3111a1f7c60985710c9a26144a882b724de234494b92ab03c238b403984f70a6126163268ac90bb64d224a8cab9140e28fc4e4933b0c3648dc354c51910d902ce44481b5203a1c7c38e82490a821aa447089511f3e28b4253883d016634ac4c2858c98d30f9c6344d938a82377263bcba100112e0e3ad8de918ee2e0c5788a8120ae364c5f68b0315f2222c3ef8c3713a2283c5238f39001a357c5738dc922ce359630b8d649abf179c8e9400d8902357c0064d9395022be45788de9190e364a9a6c2cb1965364e55e8b0313a2283c5238341090e47245738a47141e2744447888b0fbe364c566934b9a860db469251c99a0e184c6e48feb2391364e3308d92a0af2e0c57c875b15e237a46438b031502415c1c3864d1e522b9c3288acd150247c454085d52693092c3918379094604042e551f1911232f282bc387157a121c6a28f390c9a27445078a4723e2304c99d8acd1b262b9c32b9339010a0844122893f20ad4cee32d8b1325fa2cca6c9c8d10ae23ce499d85db0f36364c35753398cae034a2d6cb4904960cb42d651f1957a3ce44e88a0f148e22248f8933925fb187487e88708013002412284ab0e45121e24387a70ddd16b639183790b5a06cc97e51f1957a27445078a4711121c7499c907b090e186c8f84b8398ee1d6c5c18a7f15de4d249a589cd1416290c1a08d35148236ec67882170a2e062c47189451116223c3ec8f3507d14d2657793492697321c57e53498c9a27345058a431a6a29046dd8cf10586183c28b818b00be33044b2934116ee)) (q (ReplayFast.packedGroup 6 0x458422c42c18ade0b02004c769001139f63cd90b680bb1ed402e4e6787ea08bc19a835e9c771ea48114de3a0fe33026c4c6e124ba362400a4ddd803a1b7c8c74d898fd64a426b4c8d117a534a636f84ff08fe35a476e4cf7954a35c45484c8f873e078c2304bfb8dbe13fc5004b85867238ea5c1c1970d69201e27b847a8d2b27a430989e487770cf49628d8900250dee36f84ff24ba433c08c42099d4601ca030c16d0c1901761fa831b054608bc16e4009990e0024970800900c21d6c02e880715e62bec3da8e2d0f662e145568a830c9a08242d68f2919dd08265568b070d7a292c50989d5157e082457486550cae121c79c8cf684131934704406180122c1c3ad8af300c2002402e87b51c5a1ecc10490750b5a3eca104cb070f362afc104816d24de3ecc19a90291ccd08266838ae880bb321c004875b15e62c1c02e80618412193457d8b010fa64b3202ec00900ba01841bd83bb155a323c67743bb8eb6002402e806106f6032479a83ba86f73d7c064864d1e5233bc8f28aad170644e473e8cc506f50186004805d15322c1c3ad8af315f61af45418a4b1426275455f80611a522ba430984871e721a521bdc37b13c605d419e92c517f60f5c33b82a9002525ae370833b1df51a5667a8c371116017c59987df12d62c4c2af89bb0d2934a602e875b00120184647c88f191e10545564c8f8ae20b0489c888b111e1f4420792291c12323c068831723fe4a32030c0c90c9a018467791e5155a0dec5c18e7d130a278c639c47b198a13dc89c4985867a4b12030c64d15322c1c2b882c111a238246ee87e90fd6018471e8aad03ba0f7c9478c730c1e48aa030ce7d1ee1017600480c900c2017455689851d792c8e02f8b3312d62c4c2af8d28930b357c32691e50baa0dec80392670b3e41d40778e2f0dc20a841148f7f04161fac12f405d9ebe0cd481482e51cfa13f43f4805d1bc501860048b070eb603245798afb0d7a2a0c55f898500c22ab48b38c371e721af457484871496284c4ea8b23111d459e0048afb0eb62bcc5418b07157e1af44c28ae91e7203240308aad090e292c50989d50caa195c67bd1d31626407c5994061866a0fb48b38cf705ca2c6c1e784f700c205cc15486df24ba005a8b3c64d23ca0dec5c18e7d05ca2c6c27b80609cfb10842118e3c97071fa42b384b51cf926162b888d1130a199c3318e3d0fd64a624c2c571058248da030c47b02ea278a004c75b170600247af8061130a1e6c3d887b51c5a2bd483a85ad152642dc7d98aa6930b03243ad806100122e0c79a916719de2a9c1dd875b00c2459c5c180091e6a33bc55380c91ebe19344c287d1111a103c7b891c9a0ea455a8b3c0610eb62e0c0048f3501923d7c8b3888f081e0b9475e8aa6a2cf3d7c8b0864d23c21754803859f20ea03bc18e837b1c5e43ee1508ea086f71b7c27f92e480c300245f68b8300123d7c03087b51032206c716907506f616b467790fb1f662aa287dc5ad19de41d43cd86bd1f662a247c28a729f6705b498c45ada0ea4bfc07b921e86f7179c35c8195208d01862d6875b170600247af80c91e6a01841bd8cef07762aa21bdc88f081e0b9471340618eb62e0c0048f5f0b5a032479a8061150a29ec1bd8cef14e60eee445888f0fa2103c1dd437b944627ac4d68dc90b36351461b9167056e4bfc03940618eb62e0c0048f5f0b5a032479a8fb319de3d7c1bd888b111e1f442078061077642d48e986bd12b224b487d43bb9ebe44e406883bb1ee23314421833d200e455c3c884ff1d6901865488aa504320e3489c80d107760c840304fb38d7a24b44ac91d3111e103c1728d41111e3ecc95690fb9e72166c61b8dc922cd3ece20782e51f5b3af45524f358192357a2d6cb8300123d7c3268f290b5a47ac2ea8f350f6a41d4986873d0b393cd63ad8b8300123d7c2d68a7f0c9a3ca48f585d515ca195c32a8afd139a282c52180c91f5a2aa4677901f161e3a642cc8a6700e6183c1c882b710da1e9c4d18f351f6622327d6c0c90c9a3ca48f585d51ebe261489c87d1101e204c3f487eb111a029c2078c7d02e6173488e85989ebf1ecc27b856d093218ac29845ad9706002432685ad0f6a41d4986873d0d7a00342d045ad81921d6c5c180090c9a3ca42d68a8514f6194453b85d50cae195451189eb135a166c6a28b131b3e2e847af8a73203e2ccc74c82b700e53d7e35e89850fa234cc446871d13574d141b5c36b107916b606486bd0eb62e0c004864d1e5226ac8f886bd12b224b444685ad19de42d41bd8a89154a3ce467a86571ebd16b644687d123a61af44ac892d0c9a2c3c4c6860f20ea0adc7d685ad0146027c34c8a3a9f5b2c3c32691ed14da17541c893488b5b304c2cd88710b5a298c1c88fac8b5b195c5898da90b5a2cca7d6caa507c62ccc58981af254926ae6708985a27219344c283bb22ae0c741518f7f24790eee89c907500ba3dc418e83ba931b181c2db932f0b42477c90949858c9a40a419a805d0b6e2d3c8ab90071efe26344d5405da0ea0a8c7d6879480132e0c3ad805d00122bbc6438afd157627345058a43130a2b949108cb19b92341c445888f1f1a1e9c3d482f122cd2616468898521f61e6c40e8807111e21bc6bc8cb0a1f723442b889850cce198c44580a70fa24a62004cc87001142860098f989f5b18041ea4c7789ee) (ReplayFast.packedGroup 6 0x1a5434851fb872a118422c81cd03b2109c593801700261a5434c9080a3f3109468982e5107e13dc44e51a1907639fa412c0091366229471f8ed1104a46825c2cb85002619ec30344718ae640c48ee92210c264b4451d84709c130b04004840b0fce342c45e91f523f2067c0cc8bd31c121e4c3c885fd115247ec7625237917a2f4c1b3845b047247ee2148d88a3f3342c97c8ec90c9547d621288a90bfe2c6a205c8af081547c62169233002e004c4f451b1822a00fa764c83f09ee3b228d0c5fb09bd382642186e1047240fa160c0090fce19941608e08970f03cc5c3510381aa28c24d5cfd70b410bb632b82ed11ca25744d550fb8d7a43ea59ec7bd0c662cf444050fb971228c43774f35959e3ca62b98f249d87397c55e4ea19ffe46ea729c63107fa21fa721c2fd04020982694c1750121340e2f7859899b320ec2c54b2989de13cc260440b9d86102a4c6c22f00e5255e43783432205254e436860f22b9076e2f181db12a6123c933495383b645748d890a8923b094c8d0480787063362351c195032e0d821d6c8411c86499a13cc6250ad61aba004cc870ed20022111c0b501c100260048b0b04461d6c57b8aff0d7a2c2454383ad15621a8c67788070afe3ca48ae8a6f0722003479c8ea1200e168413c80f71ebe38b4694916100e63ad418e90fa900f2bb45588ac30c26255c43846a395ee2bfc35e86610cc6199c2b891970d46201c0068d5e900f2b4c57f8a1b13ba294c5618f910d7a20f479c84871b6e0ccc238848510ea0f8c59443ad8eb600245438b0b0446193457b8aff0d7a2c244ee8a53075a2bb4403857f123a2a748fa8219071a3e147af879b0f4e1ea489c80c90de63cd44c68ad3171632bc4a9498d8ce619dc915491d95da0ea43268af715fe1af44ee8a5306820cd41f68e49252e003479c932f200e1a242a88559123a3b3c6e4886f10da185c3c0491d9e6a2dfc4cd48078752088c326875b00122bdc57f86bd16122b0c309800d1b761a4c5828807153a0e347294807866a0fb4724880702da05d47168d291b12266a403c33507da39241a0864d181e103c21083870496465c1bc8673034a247456943ad80121d6c58582230cc6199c4688571232e0c5c3518a8715ee2bfc1d6887915391a8e18b879b1d9e1fac91443ad8cc6199c8cb842115ee2bfc35e83ed100e1a8a111cc8704450dee463888508c2077c61842238ed20024681837b0afe088c5588b0b0eb62bdc57f86bd150e33bc794800d1e72168407b82791ebe45844c6427995da2c2c80f89dd14a63b3c582920710de21b430b88f1120609e4244877d08d20eb441e498d9c5a26328aec5ef22b93ca63ad800919de2a1c5858af715fe1af4584860f0c5e41d418e83ff001a36ec4368b0f160a1e6c5378d2907223a8487d899a9d432a1c57b80ef0b3e17541958e7f15a5340e794837b8012088c5588b0b0eb62b0c1bd8aed0c26340a1bdc37b0012088c5588b0b0eb61da475051af871229ba750c8d115862bdc57f86bd143627745298a87251e15c40f186af14de176c5698f91107a121c79c833108e24a2c695848501b2353e6268cc088e31af441e83310666121c30e8cc112be4a445988a4108e10dee307800904462ac4585875b06f6340e438876912af2bb4561901f15ee2bfc35e848713ba294c1f08cc112ae21b450d8a871a0647ec2428c4d048a0cc480e8c2d21f2150c2b984aa989b32548d78b3086f71da4468800904462ac43ad8af715fe1af42b8837b03c61aac026800d09be201e2518eba86f71adc2ed8f9119c5088e004875b15ee2bfc35e8c4d04460dec5a792650b6e44e44cd83c98f66201a1bdc76923e9088e0048b0b0eb6183c6a78ac320ea18ac91b83ef0f6a0a8c1bd8899138e3a844cd822307920f526a7c60f00122c2c6a7860f001231341d48b0b0eb62bfc58491f115da4914729caf71b761af42438a9d14362774529907f0ed22a1c8fc8219090a06a47294c4d87520024585875b15ee2bfc35e89dd14a60d0419a83ed189a4a5c9328ecf160a3ca4576886f0de20b0c9038dbb0a2e18643c0529795fe1af4307862f20ea00346dd8b051e6a38b41518ea107a931361f6834107520024585875b15ee2bfc35e89dd14a62b0c62692651d9e2c1424386f11b7633c4161861d0f0131360048ac307da2c2c3ad91f11a161da43ad800915fe2bdc5438f390c1e36ec58286bd090e0d0443883a913ba294c3c0817b1c5a0dec0bd80730a42201c62651f18c1e2c2c8f89236a52312142c0883d06660cc4598528d910220644415163853e08a48b1524386764c2a750c60102ea490c4cd4c4d989a266a4c6c60509ee181c2db80c9131a204c3c685a1265e1cf4750899aa4cb2d3c2db899b05560cec66283d5038205b47168d88a46f3b3c436522b9b12465c4cd82a9113147c6314926f1c5a47c4151837b0fd21fac44c9197133605cc909c33b07a947c6151837b1efe22644cd4b8390362e0c6184f8383923e0a8dcc2ff07a135e618b87eb1af1359e4098317063a38f403984ef0ab532d63168ca1994232d443e8c311ace06448dc46a388ba1a8c0f1804d001a137a8e9c7c9080a22128e5c0172101463e89c842108b93da67b4883ca2cf006407d4347868e16327d9c7a90de23dc6161886e9e6b13fc694816d0c5e182a77dd13901a13a8e18f839311a2))) (q (q (ReplayFast.packedGroup 6 0x36ec678820d0c1e0f64357928f0c0a17d421d84e91dde2ddc7f087d1114621041af81c31a4a0f0a238cabd159a349c55540d3990e00242388425081622f41e382c11bd2136c8878769132619349568ec713b2285c57e8ac115d62a142b98d43170a470c5d58387021e39fc19680d29d8f161469a8a411b760c8419a90f70785264e45e899315fa3e6454244db917a37a457c8a4713a22af45668b0315ce206c24385730b161da45d58a811e723e64326869322ee1a42238cc870816002445e83c7058237a426d910f08e22abc6938ac088e3443c3ce8d351b7633c488f92d1058611c455d87691a9f207453a44db948e283c4e88abd159a2c0c573881b25b62aac243857310da121480f90f90f520cc46a7440b801222f41e382c11bd2102c26d8aef1cc32b2451f89c9117a398455384250ed229f47bf864d23860e1c1258ec69eff22a43e886fa9cc31da453e881d870e092c1958e6089b7002445e9081001220742128769081622f465a82c11bd200347bf8afd150a3e6433c867b164e37fc42089b309b647d43cd83ed1f0a2a6a7cccce111513dfe0048425075222f43ce8d35148236ec678911f0c1e145c0c583d90586264c33c867b23ea495c00b80151f3225bc10c878093274b343e888a8903b0b0400488bd196a1da4205857f078e37a4006881d15fa2abc5688a85170a264c587912d14d9264e5428a4f13b2476454d929d071a3e1419290bb0f3e20f448185790911207600488bd196a0b046f4800d0ed2102c1e3879d1b7633c440e860f07b219e433d91f51db6462c05380131efe005c00a8f99161e264c7779112a3eb002445e8427062e3fe422c845d1dce051c2d0481d9b76183c96687d1099633aa205c009117a42041608009117a32d458183c7159a2be4578857f1bd2221c006876923f210948fd83ed260e2c6c651845d103a204c414831d115247d420586030a6147ee57c8a811e7227445238a97241e0e3410c8f85195e06a43d38b3300be262c4aa848908d211945d587e30e3947e654088bd196a2c0c5788aab1bce2a5c5878a69225b0e441958e7ea21f2acc5638d6b15a14206332933c9d8f1c8c2d58e070b623ace196832f021e28b2690c015002e260a674d12d167e1f241fd8ce8878f19d41e34b858f4227e22c2cdbb148233c43ce8d350052145c1ec818b05860f3c660828b12be1de42c2877c936717fc759436f8e460dbc41e481ba27a2c0a1e3c84f170a4c946e589b30fea0f1a2e2d29b002e3482160c0090fce0b042e28819103a206c3d88e2d0f66420476384251a2644e442080d0a10319943148f1783c21ad2763c009099605ec5c2879b1d8e193433c8f171efe109c7fc92ad21020f644378a1715fa2bd45608a9b15a2350c08690faa103116422e9313031a09f4305878706113dfe7bf8b269ff3431490f85a09f930e7c22f4f7f9db642dc7bd4f178332067c22e84271e2d3b1e26588a31152109c7638b1f1e2f3b6c6df90b7164d3b1e0c9860d09fa2c9c1d7c015075d2276317889c98ef00bc4208dfe939710ac4b5808e913b181c0b3923f19d5171616085c50ed231da2e2c0090fce22f42658d89113a2fb406482c10b8a272c58f876909b63b1c59344dba232136c2cc4ec780263b6c7bd8f991306379e1ef8f7299d73dfc30345c5801222f467587e7099636245f6860f0c5e41d478b87690ace17142fe8de71db62c9c6b88f7a8b8b132c454840f084e3b1c2e24f7fa476168244ec769113933ae037807110490b361668f7e93971b7c27f89ca913b0b040048c77190e1f9c45e84cb1b1222746ee8ceb1b96229420784270b8933ae45e88251bba1f9c2658d89170a20fc42087931d8a0ab495788a922320c5c047864d0cca157486280cb02024ad40e18f0919d64bac6a192b299d71a4467b489d8fce22f42658d8920b233ac2b3889d114a103c21380170b892276038806d0c9620fc44e829d09fe49d263bc0090fce10946898c77107e21043c892f909ee0fc40684f7f967e339a704c20710890b3603687e7107e3f241668ce899d71f9c33288bb0ae2228c418883f1d2931de00487e71efe0a8c59787930f2a13f42d6840f085610b42e2c01309a916b641f85c513650b061608c771c5a1ed42d64c778ed231da659c06d25fd31de06482c100121f9c7af8d5f161e102c03688bd0996458463b831d20b22e140f2856709b6118422e859f06fa103c21380ef1f323b6c195910e881716b403942c180120b043cd8819103a38b43da87b30ed2102a44fc84106c1102e63b87e70996102c704889f19d608e40ff8cb30f3213f400a8ec9884e4c2244fc4010996227c4528dcb2652103c21380131f323b6c7fc80a6913f2104927818f218a227c3034e098802183c0cc846108ba0df4207886d244931de21282e4970b19d46d242c180121f9c45e84cb1b121da41604825a5f23b2403944cb885219ec45442c18012102c16080c91c1231dc8b084cb170a01348fc806d1bba1f9c11c90810f263b141568825011e21049585081917a20fc421835f114a372c8fb855d21012e16036839501e2077c91b44cb8192382463b9161001247e445e82c108161f9c78b80730aba20a42b384cb1efe47ec5c28a0d21012e1603991610fce20fc4208793053a0b2c5c280fb249d420645e9169114a228c777840f084e193491280132102) (ReplayFast.packedGroup 6 0xa24142831304c10efe94786e7072e26741df4ced8af633b2840c22d21b9386e11990670e1e12448b843bfa51e0efc373839713be2e9c98c883f258a30f470d49df908e277a7a7d2ed1ae11b9e1df928f03863d3c6a886e7155e2bf45608ad1153629b42b9838102164a5c1ed8b0a9ea7092c5b24e7b9ea62a5a373d28f1aa2070c73d86e715662a845468a5f07be080a73dcd510da61ebc64887090be615c484b92f9230d1b9e0e19253119e4a3c6a890810dce070c8968a9514ce105473d512da51e354484088cf0dce44b42b981c32676381c54b533b8ae64a3c6a884151cf6381c534512d9516499c6808a5c8dcf2b0c54e8a6f0be615c43738cb69e9f070c8968aaf15fa2b045758ad10ae63d3c94bd2971c0e2c0a6c0c5f91b0148de55b8ac3246e34528fcd2e1158544b61df928f225a4ce48fc8aa915ca2b2c6068afea6731b4c3d7870925ba4be46778a5b153e4b4490a932999562a2297cc8cd1ce20c7c2698834a5c3303455b51f9838647e490a8e07155547e694783bf225a47e496ec5f9028547e66778bef919a2fbc18f83a1107e4c24302860718f6328c62c84610e12064461e512d919a211c78f8cdb10c2372c21483a3002e36fc8c580150026444434a8cb713d13cee2fb8f3aa10322dc42389a09e770e944334deba40a030c3cb4d51919e17dc79d43bf877e348e4658d2297cb20d441987b510090efe1df8847251e22d45b98f1f1b9637ac2f0912c978b0c941c08d50877f0efc94788cd26322f141be83a107464ad45f28aeb15c62a945488c9714f52f965f292dd25c2184c97c4bc5877e4c645e2908115c62adc5528ae5152247e45635081877e2f1498c908115522bf455d8aef25da2a54565832525ff15cc87c4bc5a51e2f12840d28f119a219c1df93190c0e18140e192ff25d617e4651932921022b0297fc8cd10ce4bfc2fc831f194631ec230845f03220704206808705ae0a02994c61315864b7418f845f264b103c6055319919a4a3c5d3839710ce181c3029329264a4c62994c0fb113e4c968b084f70a4615b4277882b106a0bec40240fb8182063c07d5319913e052491d81c108b50efe46683bea6270f6c543530d864220ec5ac8360877f183c1df839707420e8c6b092f8a617265457643bfa51e0efc18f930998de4c343254c6f8a5e4c221dfd28f10c2212c30792ff251e21844208c6f258a192c29785210a4e1834415883505f6201404a923b02ee00641df4c6fa51e31bc18f83a126164c360cf819908c14c2e716864b2613149c41a4c6f9ac24a3c637860f25fe0e8c97c52e1a5c22b4297fc8670bf24be696e8cef242a2a246558a5aa5c3070c840d08115e94b766778a9e98df4a3c6858ba7072e20fc425886718de17e402692c51c5a192c2388ddd0ada4b6e26084e0a58b10040ce889ea56b33bc5545143a2862202959c37f192d4ac61818260a55f2b0c5698cb714dd361e1cb8d869e033c0457b52ab8c4617a42cc52a5a2c21a8c22d52a1817e287294cd2a115ed4a5e42388b91e3e228c3fe8d669a43004c6905291a3c23af2947c76500194a2e0fc8040a093412453b5275a5422a9a933c415153d49961958aa6a4bb2b4c3e98acca4af379454e523fa4022bda91bcabd0fa62b0a912c37f1531487e1ca8360a2070374881520f846a1c42708c1c3107922c631388b11c213c764598f1ca0af145c82b51fb95261af454a51f98d7a3ca28fac5570aa611fc04851e7917e449a744c7fd1d113e2e2ab8f8aa3b3342c303517785962cba6fac6c70d92235c5168df50b5d458e27e8a00a2674b74436512d860e444e21490bb9db6029c00b80152316004c4f48983065642062b98f0e9ff306ec0e281569eff0e4c11283669d8f043c4034e618726224271fc39306c12d1e27b8b469acf109c2148b2699d30c6422b400d8eb6003265ac8af1969336e3fa8427115132b6216898501193246369925c98ef44641564b858c0e1ad45b5c1b7031a4a6a4c9c4ef00e52276290860c904b2aec9088cda8b5b3dec1ef8eda81a7181c2d081c124750036004800d19d2034a205cb3f0f9244ca069c00d01a62bec57986bd14960024583840b1be210ac2d68b01117a37fc42085848b5b16b440c8e2d02da31da2d6c2a90fea10ac86785ad0f29102e069800d15e62bec00488bd084a102a1e3c3f522c50036643800c859b22bc3f387b1059a228a006c0d3155a2bec57986bd001222f41e38acf001a0cac26dcd25157d0a766718aac801b034c00488bd15e62bec26d840b0cca034c0048afb15e62c1c45e84db081637c414e8b0101a62bcc3ce80091be22bec35e800d19e221b41ec860f23e90a7600488bd0fea229441f831719223fe4716829d1049102e35e840a89b71da40698b0715e6002421484271c7a22f46f8889d1b9620fc2388b010f3a2bec35e8a83049621e454c84db09461c8a26dce3d0ace002445e8dcb107e11c442087f31be2156c6b38d3909de20c43e78b6b05b2479c656809088e338b492e443b838233aa205c8a90fa21c7c125876915050b064278e3e81a700241608de9117a0f1c0698aef1cc22bc2069c009058237a40698665190e102c212843b0ed2264a21dc8bd15f23e643b48a808817002445e80d308160f1c1608de908e215c43b488bd0cca0f1c4c9843b15fa2abc568881d150910ee20786651a6a)) (q (ReplayFast.packedGroup 6 0x2fbe3ac8c8511f24b745f752678ae647b4697926698e71d6464286d31922450c3d78481219e1c2c97c89fd1c46124489c889926164c644eb903518e627a298cd1cb18e62792985cb2713b631ce2118c72a5f31d6497c5269957a2b0c9088720940b0e8c5024ed3908e49a21e5c49507960b92696c847116a34b21e4c32f11b50eee19a86e105564c2c6fd87e9002a05cc1ea83c9205108260ba8335012a4c641dd835d1132392410443bb82ea032c76983baa633039c08980caa6171fac1548dfa877b4d3411c82d7113108260ba833522ae261430683bd09ee0822962c56d1069388e3e18e22a54b01b411a8b80a52f40a4039816d114143a619a902921d20d8411a80f100e549ce38880c90e1549a626c88b51b963e9c8c552498c020f4a910d08f055d485e2539326a3e3239c6608047042a09c28eac84709b222d46e58fa72221440e4239102a2871d6404d510389b222d46e58f7b1f4f19ec79ac42d114d3ca60fc82608857211c26c88b51b9610ac81a867b1e3d3a7e20783749ca7394c43e49cb885a3a7a017c9cb067a05d40174e9f82e61c14049867b195a384627f811893971ffc15489cb0dbe13fc3cc442b885647c2205c8c1081602926c3c88f1116103c3e8896a99cf1af46ae4471a2060d32030c4fd00c211c25accac315da2c2c7678d06915f043c93444db95ee1af467143bfa52e0efa015c02b09b62c2455691e51d79136e0158acf155a136c57d88af0d8a2d645804c558c2631544eb4b59917a1f9c64884cb258a38f2457cabf1a4e2ab226dcafb06562bcc35e84da881322bc2048b3f2286339a04dc6d31f4d00ae04d8e110d7620dc41c8e9f00562b9455d8acb24422bf487c89d71a0e2bbc240879b0eb21c22015c09b1e52384474f86bb077e1af43628d8716b22bd4581839700552d6604d8e111e52361c35e83bf0c9a2d645508aa5156249245534b59813638447948f351b0e1af441b91d5077e19341cb876116b23af45764b598c2642f41ec8b59113d47565648af7181a2b8a79acd870d7a0e5c35d83bf24322ae4015c7af19221d643848689093607248b0802a9b0f1b1435e88371b0e0efc33c867b072e277c42388b9242e19343af85f91a5e2992794c3bf1e522a22713ce2715fd384670883bf1e6a4752924c8cd072e1d643b08867107e1a7c68a888f15561f4420787af24e6134c38451d59542485432689af24913cd61df8f350c9a475475e8ad2a4e71d644668397174e20ac42087c3254a30f28eacd2723a9499e4d78a6ca3ab3cd456183bf0c9a499c4474f35872e1d944ef4e11951a2a2c2b98e109e5349cc33c867b239e3dea04dc09b1e522afc57d8aad23aa199c33186651c7a002479a86bd0d8a2bcc58092f191a20c5c3d787eb105947567948aad157e321c8ea52c58ffe22f418b8f158f5e3c5265fc3a1197d4aee2f9875f03eb07d442f4f2981363ca494bc663135e1d948fcc5f30ae239c47a7c04d22b107d60fa88669e53026c7948e9f23f22aa47a78afca3f30d0435e86c523f23a7c94b8aa715561d6499c5297a3f20d04939c76519de23e646683a1063e3a0434481c911f147e636288470cf219ec45c927323f23a7e6428e9f1bd149ce5558b6d1db5485e5668b6d231547e642388b90d8a47e421388a50ffe2c0c40d8d70a3f3004c00b801524e53ca6794809a96db109c5b64f29990e3ca45508a9f25a232dc4d78a5a9e5326bc643921723f23ca495d8ad0a3f347e455952178c9a19e433d91cf2316444481e9034a39f211c21391cea06b004c00b9034a39f22d43fa88a4a06b00544f4409b877e4a3c57d9217239e1af457986c516021ebc4688aad206a2c1c1ef8325159e2afc04d8e0514d5494e18c823114a1026e06d8bfd01360d4a91cc7af11761f9c916c5711055485e1df8abf155a2bec9478341239e1aec35e86c515e62c048ea889b0f6e3e746778709093608c459f9216a3ab2ba47da8b06a39f0efc55f8f3515593f8e06e86150b15255e01389569beb20dc6fa48ef8fb623ba5c1c81917051ca6428872890f721ec7204c9b88023f8a173c32905cd30964278c24918b231420489c3187527c646489f119362ec27dcc7f7108e22dc45186650db219bc45281c9010e3ee404482ff0f3248b42918e6aa2db0dd4087810d23a93fae7968fea96473cb459143bb82ea0eea70bd11f1c2d2e0e8928b829277028449d4ee388423b8a450c3351141423642791ce97d71b745f54729999e1ca243dc87b22d941c603890709fc701b47f14d79866a4232353c6a71af1436e21090da938f01c44e351e78b2e4bc28e9c33b2471470e36291c29ecb00747b24d9791a2365a173c57705cd2e1e3178b8693971ffc4e551878ce2479a749c6c91d2534de3e48d36a1d70c9487549ed8da227b25d2c85117493fce1c68ff2a06b232481a4edf8dc23b7a8bdc8c723a5336e45e8cda91631994458450b8a164d028b8c33722f539a604b8e688a13142c28450ef909a43ba29dc6d10a7538c619a8e30a26b06dc89a50e788ea439a892c2db224929461cf8a509f3b1edc7ce471791161c5c692512d8d8a3c4c8518bab198236a487dc7d7049e486a648c7af192143768518f5d21f5346605892bc90bb2a4452c810b10b90efe64383be96434c2c572499d96422aca1dfc3bf10964a3c68c85e1077d1b9e8408233050b) (ReplayFast.packedGroup 6 0x44aa5bcc75f175922d61c28d8a81171d3404545bb917219ec2148f1e89b34c6423c932681ff10f4424806701fe19ec86140ff80ce10f4424874d116a13646e5808b8fda420a033c43d0116019c36d86dd0db203fc0b981c9225103fe21e874d00ce1b7404588491342233460f8ba710c2217c5bc8b970ce616ec07f4b978d123ae412d909c96f31b7436d9185172e3ad24d0c43d11f31d3442489a080cf022c5bc8667087a1d3433b88f9039205cc049884918d61f94382806698d710f45bc80930116199c33b817303921d3447c8c9d109231ac894c093011a0cf46484c9d8e9a212400e825b2251322e64e801496f310f43a688cd1092022c770932716f212e43444b799dc2322c00a8b7899171fc418b8c8b16861a948c751e9958234ac5684ee18aaa156439c4d9989e6182a648d22107ad2de633391ff00263a324f2c2fd06021cea045c43d1092022c3a689a19196268244ecad3153a34045374899a506102e15187b50f25022e21e840b01161b7436c89e502ea2d3c223860d1a16025c2778898888f05d444e8b4e811710f43a6884916f2327422380950fde022a5e8c735105d2de621e874d1092111c3f793190e72183425d8d28888f111c21e88490e9a2de244cc64b055e067c44c489d913a36625bcc42316cf4c9c0438b750e75111e21e88490e9a102c4c28447267639cc8f48b66888f102c4c2843d0e9a21244f284470fde1ce425d8b790121279636d86dd0da202a44f289e913b635ac4c144478816261421e874d109223345b3833b193a00540b983d110c20e8c2238ee096cf102c4c2843d0e9a21245b38e8d17a2342c64884b3264d3a3602080430e7d2f46302860702e64c9c23c804296cf26145b387e51c5a3a340b68bd0a3d30cec8f44b7986762de29a0c017002a394a99dc6db0dba394a8cec097012a34e43024f6586462a4a5b3c9852206326400b801500861ef68ce85c687fb12cc7b240618c620ff459f86330f7a0a8c03047bf908a02cc5b387bf11054ce655c8ac915ee47847d553278e7e292439c53198aa6153c39c51f99a463bea79dc8cb0ece3cea79ec54f09b9348e038862522ad10f600f902d077f007c1df801f0be626944d787650ae20e5c8fc86631a4610f479e530b81f60f527a7c8cf0be632fc6a88f4e9e7b17cc467875f10be210441f8cbf04f244e492e83cf02da27f403993151e794c263858709045a08d424d9296a5f31b143bc52dd911e498296cc86d161530fe19e8c3ea4d32dbc61e5267908220fc1548e20a4bb44743035249969e0a9414d92d9011d48de0b6860694af361452b522b861e463a8eac6d3054642b43cb51cfa2861c248dcc52300e5080e1918202a2871c3c16c8708a20738440b989850e0a0232708c093012a384286dc0fb06c903fe19e81750026032c639819b01fd27464e88a0f148e2cd2769c9c9140e28fc59a469d8e46215c34e4e53808600fc2e8401fa29a007a696ca9b06462a6c06b8a6c983f0e844668c1e9a2f09841434c91812a024c0b9808d02320abc29083c090f7230c43d4c858dae31aa639d1b907a926564ca8ae497df1e7454b4b3d90e221bc40d879d23b9234e18a8286904b08f4142447781b604ca1dec5c90b9a0ef425a84768ec330f43844477815610ae3068d170c0d0f2e271847714a90ef62e485cd08f202ac3064209967a394a030d249086d007e42a802b08563b4c21588550056082446683cb151a0cd471c83ed072e436c1b088d31c720eec03083bd003e4d3411c87b5165d0f2e2158ac7190e2b441048ac915660f2c6b58acc879710ac565820915921af4559885500560c8c0308a7704320dfc7b44061990e233418f8767074223e49848b4f0b6e007c3708060841310ac42a802b190a209471c83ed072e08b411a8759119a1d8486d883f0412228494b81750f86007c24a8708841308d41168c9122861ebc8c583cb04120232412c42b10aa00ac4128bef1596497494348258eb21b4c64891430f5e4be4867870b231627f4711842302e60f02215c855005631cc21583351c720fb441284251a5a4d341e7482588560e5c42a802b066a0fb41b088cd21b638e4639882511a721741ea89af01f52176469934c904b0e5c19a83ed06c238e44d7876501f62e9c1ea883f00c24d32215cc87119a21540158825108e10ac8e78dcb22063e9c59391cb0c2632dc4d791d4904b31cc643882510b9018664388cd063e1d9c1d088f9261201848ab860700da1ed41f78173219e11840328a4d03c9217655d8a9515de2bf497685732455209642a802b10ba01145458a7506fe0c8c4d7882490bb31cc2b9885d1522339c571485d98e6321c93392370d7a15cc4d78d5d10ba2a7291bc613152632dc4d78a6490f721ec052522b864643e2639c855005632146398e3907da0e5c11682350eb21d8446689df107e436c91588a1252e05d43e18c9f0e1220ac24a8091100948ae3ac8867046a08b464891430f5e0f2c269882b0fa248ac68a89e50412472a915c99b041248aa88bd269157531ce642885500561d644668c73108e10ac8e7910313be372c7d383a3164e472c888909b8c2632da639cc8510aa00ac639909b246e2aea84dc573222e2b94548909b15cd445e9339117139a282c5218a9515fe2be468a8e0f11dd445e9338759222e2a7434f8a96a22f15cc191911718a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d7c3f38b1f0c0e477c8418e3d014e052c8ae8ca3117a45845e988a92142103c212927106563b6a0a5c0d3163e452c08f80e30fce477c65a8b27002a11248418e850b6e3dec45e88a9081e109426a8edb1cfa455208fccdb01c7452c22480d30fce193433a86790cf622f40718df11b96004c8e58015231625344b7811f0c5e41d4716813f863a20b208fd14b0892038c3f39083014e3d7c08f8f7b22ba44441c48d2f1de220ec2bc857b095216ac5a58b5b081e104c1728eda823f452c2249083014e22f408f8481093a348435e8db70de61e6c10c91552141047e1c19083039e029a071c8bd1ebe1f9c18b842701c620cc31790c50b42134c2ce40e39c5a01cc188882c81a732d48a58449027e047c66d88bd01a6127424784990296458410286050c1a18bc83a831d18f205c45b586b108b9034e09f88bd19b6047c8a5844919662c3c12c80d30c1e41d4315831d07fe31e41ac83bd0b8a1f443f68429114e117422c883f108207340db83932286183402680e31fda13842ae84470d322ba2223d2870d322b9453d881d15490d661ff8335084a4d84832845c81a704fc45e811f161e09646598cdb22961124302860719460d641de80d30fda111c8b09288888f15b42918b29106a138418f804c86b32c3c45e8cdb084a0fb40b98c57232222a422e8d39009a1fcc40b92da823f04fc8a58449196a047c24e849919b622f40a582050c0a1834307862f20ea0c7463c929b0346347c2659191114e1f446f4884f088d081645e81bd18b2159c63c882b063a1f3a0a5c8bd19b612742408cb5084a22a495387f30409047e09f914b089232d41ac811f117a0ef43e887ed0fe6052c307862f20ea18ac18e85c50852229c41f884f2286068c2248de9088f070c223886d10e233dc3cd83d9106a304422e444793b2293c57a8ad115fa34cc127824d107a15ec516936e8297052c30343bd917a132c675862f20ea18ac18e8c790b8905c60b885c4829b3fb4306411f86b204fc8a58449117a109408f88a9114e1fcc4208d030c5e41d418e83ef26c211749198459002e32740f28043029a138a08fccb5023e111c0ba860d0ace3cf21acc13f19b5096642785d50779051e2f7906a827f0d6433c867b028e004c3fa914b0892096431790750bfe165c18888bd084e20b445291251082117422c80cb027e3b9a12cc3591ece126433c867b028e004c3fa914b089246ec12c816b00e60c4445e883309a64bd2224c74f00190d6633c867b028e004c3fa914b06b218bc83a8311225622f4213800d105a449422e8c2b1dcd0d6633c867b028e004c3fa801b2296096489588bd062e00345a185031355096600d91790a0615b42919118828f19ec33c8cb504b2120424e922f04b2126424781470cf619e4047833726be479c1ac90750452493a1acc6790cf61264247808f26be3d9c24e8cb523763b3497a90a709a6446212cc1470cf619e48a58cb304b2372c8e58065002a010c64e8997129a25bc14c800d09c215b40398d3f0cf219ec0538b0f222219d48c58cb5164e452c6f8864d1a420e246dd860f039d0a663f6874f0c8d09660a38cb30cf62c3c0f2825920ea0c4445e842707fe117212cc147196619ec58781e50b4222f418b842708be0d6422e41478cf619e465a8147090212749178147091e12748a58cb50fea023c12c860f20ea0c4414c912b117a109c224800d1bd220b43cd886d267509663fa81471ece126424e8cb5229644ac45e8317084e003441988a5105a134c42087cf262a4bd20a3c67b0cf2193465a81471b96472c5938015132e010c64e82591a421d6c270855d0ada140c348860f0c163ff48794259802a32740218f7b0d7e1e747c2897f0ed213842ae886f07b216b434b81cd117a0c7c65d41478fea452c9b9862f20ea17f41888259001a22f4213882d224a116422e8ee7029a051c2cf4259a6ae096281cca272072288a12cd3590d3609640475373a1e6168445e8317084e4312263c08716ce131c3a1537186320a0a9b7caf5185e2bf2615c5ef185531965688a6d15360e3c632536d812a13f468651478ec6451a9b5cafd152a42dc554536987060e2452c41cf8b3216842f780cd222234bc7788d1d0af611bc2d584a9039e2d6a9b3c14509bd4d963a486d122853fb62a7847908553a0e1cf8e8282ef01bc279808d02ed340e6818feca6c720fc453411f8baa17bc00c811ea6c310b40b9908ea6934d24554535fa05248ca9aec5170a221a429adcb030d7e2bd29acc4b308fd038e35d80e31bd14d5e36d86dd011d4d5621387ff1151272e4e58e3ca6a7102c8e451df8b6e181430384f702ce38b48ef4f77846a3dda9a8cced107919064598640a5834b041db504b8bd6412a69fc2350f8a1c4a18dc31b045e0a2221dc55d1a7d052e21d88bd196a181c45487f316d633ac2d0859902ce3ffc0a582d2a69f03d41b3534b86360a2416c882ea4670cec00a82a524660f3a9a4ca9507be2bf2169c45b05a6117a99dcaf515363e14542417182e210aa910c42901110b7618c845704ea0b72895c8bd172d430e1f3861e9e3f2c04579879d160d3ad612b8646995b0cd422a83f505960f522c9c7ed16e5047e00d833d02ea32b408f8b4f0b26032a6e5c6790cf6005a64ec013002e00f2635c6d31d3530ae074859e916b0cac08588b4975b19e46154b97884e) (q (ReplayFast.packedGroup 6 0x199421681731f4e497431286068a1300ac332884d175a359c453447198320c1c6d244478056199466d442b909a200c451440d916200aa1d7c83f24e50b0645f802a805f07647e4402b805e00ac06985930879081681f92e8834b005c00a8177802610ac686801302ee140a015c1a5005608140178f8b1bb5082636887450e71081610281a5012a00ac427802f041210944c28fa0841306940158557084a0b02102c02b005e213c5b081a5805e00ac0d28205109e103403041c1822e42c20d2c02b005e08144278061221a05360e281c1029a24da030c013268100ae06981a500c20824015884d0fee1b641d784fd22c61e6409c84b70e850ebe0d28061005e034c104802b0db208141d7431188e21622104c209034a00bc10280610ffa377c156c4fd107e458c3cc936d00320ab212cc15f03d60eda104c1a5040a00bc104840d23150826069802f040a0694030820904b21b4c1d78447251e142429a8311081e10a476d8015239632741958fb524e236fc85083930dcd14d60178d67059914263698ae518aa2bf2223d035081b10a416643af909a346c3fb922084b3034c030820504b2444c188c1a5005e0b3645e92b884b30694102802f109a346c3fb86d924410806100825a8413069401782cc80c30694102802f01a60c4403089cb0ffa13f45bf8b1d0c1a342c0b6817500e60ebc4f140618412096471e8e11085a018429a43af8dbe2d1a188c425034a103441f884106221ff47448b1f224a2d1c0684311881a0c4401781a501a608143f39103164e210441f8e210546455c1d78b470c95103601781a50fce22aa12cc2090ffa0964451406182e61c14030808d0f1630fa030c0610f7d082642082090166225c70c425989fa0962188c02f0ce9096658e80b310ee0a8c3ca41a581a600bc0d282590d6200aa0d2c7cf01a6321c102802f04b24a3c0d28ab3158e2b445668acb15420cac7da88bd151a0c444578a7724e2103c45487d1250d0c468878ac8834b1f3c12c928f190e034c102885d0ae648c420681a515f22aac1958d250d760c421accf2914a106962b985c51806275c3098f0b081234ac43688710f461e940c38b3300be25a44b283590d8a381c22381a50646142458990c9051e1f5c3bf43598c2615cc5549349113622bc1ac440d9bd220f4206832b15551036206883d1ad6499242ec02f251e08140698ac1157a2aec90c8a9f10ba2ae40de8d4f115f0c7c1c9834b210209820dec0d3117a2a2c99183df216e20743cd8a7522aa21c45c9860f041a18140de871290bb034c54f88bd040a00bc3ce881d14ea21b443790b7063e183c1ec8a8b0c0a181c5e98c7b16d50966102802f084a096445e88a711521fcc45c918a84b3034c0178c870f9e22bc2128985040a25fc4d5800d117a229c454883f0fe62ca442e82590e11217621288bd11521f44453884101a62c3c1f68b1b079e05b442e91f29653034c62c860d0c0a05b46244b0f8c2615cc6f48d2b107a2c3c4388345152d2c3e41e92cd1ec926ae2128205005e22f445388a90fe622e48e5497f884a081401788bd114e22a43f98b27117305cc92e842b09e61832457c425157648640228a75117a3e6244dc32b1a4a1b2c366887110da407c09f83e10f4613523ffc6bf077913564788cc111b61354086906e8f9f00bc358c84d0fda377a33dc6dd143919e60b689928ceb22cc21283f3114e21fc4209315167e02920d2c55f034917fe232858c89530b2c15744478952111a2e2cae50d8a103229ac173085a22ac92e86310c0d06963298d43034a1a5a26acda91662043474844478c9e3eaa206cac71a4e2a92204c03b006e273c4fd43bd864634921acc38714fd0c462b98c55154a33345734299865643e212ccc3d0f8605b492e4205805e336a0dbcb81046201ca09fc6531971022e0ff823c805f034c33c867b005e04fc045843c82971d1c3689326827f19ec33c802f002a372c00991cb0cea462c069864d027e052c593869501a640d400a8013008600f400685730b1212047a6414b805e19e433d813f014e37c48e5886901a619e433d90350cea462c00a8dcb002625bc4a680330ae619342048f7b07060c8c7f18d43021a043c44d8d211e2644b486e413f805e19ec33c8dcb00ca00540098043053100be0a5802f01a610f409f88b918c504fe069843d0db2211c33d86790ea62d9a017c14b0cea44ac78e84270ffe193401781b7158d00be09f814b005e44ac78e864d04b20b7c102811f8c2615cc6e48d2b1f56350c81886910d2614d408f4205949e2bf44ec8205155d096609f814b005e44ac16f864d15ca271451d8aa5040b0cac0e7c573107a1b247d588af1a8504fe069814b1e3a2b048958ab7084e1ffc32688bd062e003409f414b81a6052c21e88b9172d052e8958675084e19340a58ac7190e1fd40dbc8bd062e0034568813f905a20cc3cd855d027d052e89580d3084e0b7c3268c870fea22f418b800d105a20cc3cd855d029606dc573881b0d21065e22c845f2272458416d8197081906de2b98c031a8640c47d592ad036e04fc5728eb31c0d06de2b98afd15d612a434886971a5e043c30a892082972adc560813f90de1a5c1ec8f4a823f0694092892081c71d5c75a40d381a6199445d933c81a7034c3f3914b0892038c31790751c5a22f409f40e3823e038c8a5844901a6) (ReplayFast.packedGroup 6 0x12c0a08095022e076437386a10a9a0074586454d818a0e7c0a081d91cea044c02581c5050a0d7462b4141822603141cf804b028222c42a68ccf096a048400c82611795153606288b1086a044c1cf804b0626294414382250b7e045425885c31ca5050608980c5073e012c07a80e701e204d42a680bf0282138c25881208a9b0074112908118ba005409084b514a9050605f848d22c201cc18c88b8822703141cf804b0eae35dc4698113199e12dc45884e509c603d407380bf0a9a12441e58c270241044e3ab839f009635dc0628113038a07640468e75096603c427284e30a4a04ee8b08ce900e503161cf804b112e1d5c6bb80c5012a050442e9160818b012c1cf88970eae234c09d85e30bde333c062875711a6333c25b89710242006c250856709c1031644b8757009603144cb48d384ae234a42ec113011a461442e41418276225c3ab8435073e012c6bb814106ce22dc6678113038a02348c28457096609cc39f4997896e158427040c58276225c4b88757073e012c6bb85ef0bea1234295803f067203146388361165a0f64305897e92e325c424d8da6932713844c2c52d105d25fe56f8ccb10e124de3b186e6912f05041cf804b063e1da45268a5103f222e48b0839f00961da42b68897044a1384296831f105e0a1c1828260925f332c56f48b99a2e22de04b809306260a1c043845691630e7c0258e7509ca138c0ef8525113745848d48072912f0e7c0258897022a12d42588117007e317c6674897873e012c18f828714a207e42dfc261012e024c44d4435873e012c5e5839f10820d8c112889f1cc220fc0258273086a39d42df82570e661cdc8da889710ee01942b084e10a5a3bd22dfc39f10820d8c11285bf0126098221ac39f10820d8c1398225113e398402581e303b210d42278949116205542f188b704c2025c182885300561a0c45448b7873e2104730836304e6227c2278733168522c602581411162095c39b80650ac21392458c261115f0c145a1489b8982226600d81208b7f0e7c0258d81029e39d42df85f510a6098401580970d06336a44bc39f009600fc9458e5708960a1a43bc11303b2395a42ec4b32369200e1c7832918711ff651e86bf1b7633c482b90c28f9f1b446ce47bf8a9a156435b46798ebe17b482146658806230c43f46278742004421e45bb8ed60e6c70d45939186384c86b843c8b0b03fc57044a584a224ac49788d7010a15e432784a50b5d132e103884313c21e4c2918798885b10f4551442b80562a8a1ccd1771bb90b063688e5c855b090432341a79f2204fc56941a5834e3df20c6c8c90c4e32820a6c41d1d8d034e368874b0732419c4209326805705340158665116e034c21e8bad08563ee407f85bb034905360a6802b0cca0b040c680970ffa10b415688a2831b0534160802b0cca111c0c680d326aa1f9c00682cd0996109491c90ba8a6b1ed474a882c8a1320fc44c4471846a1c2a0c6c02b0cca213c60c847100c207140c64447909a370a216c4fd0ffa00ac3328b7f250618345fd8d28831b176c5ea41678e96422a0a6c02b0cca0534160818c829b059c223802b0cca38f4160842d029a3062216c167088e38f4160842d155a0cac0698b01157e2b3c2b985091c0e2bea284c167088e38f4015840d909a461a0b3c02b0cca0b040b3818d975a4a3c0c641678582111c015866502ce213c60c814d00c1059e28482c1088e00ac0b38acd0b8a10a40ee840d06fa0e1c22f831f150110362e2802b1556461c4268af9065619942068a8104960ddc7028ef6881b171401581dd0852034c55e8665063e30140178a9714d232dc30785711709059e16084470b0a059c8c58acb0d8a132c3e8840d197a29da206d18b0056077421480d315660c7c602802f08ba2a3452f83d923f9059e2848585088e0b040b3840c837b08c45c0416781a600ac29a81a5107e06f426587d10cf2480c01581a503ba10a40b3837d070e117c18f8a7e82cf21a40d284290056132c3e88679065615cc332928f1a4a37a43df8a7f0b264a9493786050c0e31640b391ce8b27282c52189cd10d24dac54a93490f4631a42c947bf863e22bc0178a952692080c5334679a51e2aa4362802b0cca34940e192cd0ae22a9c5c292a524dd06960158665034906f694780d3153e40d426587d101a62aec90c802b0cca20749668a75157222bc0de45358a6a461c76d9203014d1616015884d0cca0b043f688a28a6b461c81a45098582111c0158665085a14d44278c190a12369229ac2c1085a103443484470056199406985850b8a109486988a71152261441f85530a6a18141f7860f079e49dc14f848123e914d601586650a6919d61f691f309520f3a2c2c2c10cea1efc160802b0cca111c216842511521f44453883f081a034c33a80170026005400690d312de40d48c58573014e1b1470385850cf20c8c690879b26123dea3dfc02b0cca00340c6c5690fe620ac41982d524de1ad43028607031a264a37fc7a30f4a23c233cc02b0cca44ca33ac02b0cca213421288a68b8b005c0098015132d164e1928f25069e035437f440d888e00ac33282c1081a213c60c8da5029a14260308b750aa64a1449b860d0bbe02aa206c2c1081a034c2849231088e0b04206850900561994006842d164e15a43f9883310560b5429ad26f0c0a19e4303442d8056))) (q (q (ReplayFast.packedGroup 6 0x351c8884bd5887a37e25d6c5f317592f460158df8941319e45044bad8eca42625c2c56b1d5d2dd66a888cf1ffe0e5c4334741802a005c0098043199e462c2ce874120f238bc2cc8ed5014e193424f8841109e465c75e8e5f12ea171489c888b111e1f44207840b0e7a0f425b5c7490c8d2d1e4638e8a8cb3005c0098015110e215442987d10086019432387491a410b9e8c582e70cb2222a173d18b029a17141918b670706004c00a801712de253401982e706ee0dcc086841b1626235c366883d0b52222a173d18b029a17141918b67070621040098015002e25bc4a68033168e20dc3668e771626235c086880707b6103c4ba8c9102b602f417380cd019e27a4888888b0ca225cc8e585eb208d2d1e5b3883d168e2c4c20d906f0b52224a5b3c57920252d1e4b0883d0a1e15ec0f788d69653214405383ed079e20fc00b80130fa21f4c2e28b29239a0342594cb1b07da05e489a806f031e315c2808455269a1ebc3c84b1fa31634543288bb7110e004c00a801712de2534019885510a61c547ec89e9215244446978ef10af2356a58ec68d0026005400b896f129a00cc4f4869519612c3e2ed8ff0961b067c32449e38a4a14ac35a49e19586184c58549d786562aba01fc117022a322c01f49d390a2170c0e3932693973b8499381c720f126ae06c858a93273fd47d881172329263641d838f069d261642080f72261057620187c102b925c62ab84e4926f233c2f98cbe923b125c2d091250e2122e61c98e66916328dc0158a52915f17a482348ab8b7e21de0158564851f0a3c1d844738db611cc871485d958e15cc55b46e79f2200ac28146a199ba29822dfcecf1615159656b8adf0f3a2b6a2b0ce9d158915363a68849174d140e2a68ab48297212410487ef029513be33586ae899f198c2b286ae895f1984775447f93a601ca21ac43d15c10fee1208b6487971f048e3437b919a305a1acc87f10fa0fec4e142dda1c21b2c3d54171a0fa0c9c80a87aa81cb21243aa886081a711e498c8502818b12cc24884e0805f012c1cf88d3003e0c7c8de8a5104aa01940ec80c5005e01b416c82cb05ae08c416e84611ff207142118429118e23442f785e3029e03f47ac80d30e6a13249a540d38036192c0e4840f09c220540728f0d16b205c406940e5881e20fc3c98e1d16b2034e783888e805f012c00f831f073e46f45288255018a0764039823d01a64a2c259849109c203940178461038a066c0a740e5903e1f3a069c39f01ca21da062c06f00e215b411e849b187a2f44270401f873e012c0628359003e1d5c4698d77117201cc18f91bd14a20c4c03281d9029e039c06984b325150c4e2b689970fde2612142c6db26b1010624684e0803f007c0204273908611fa0a0c8b30852116a00fc40306b2007c2f785f5073e0c7c3b48c8718620dec89185270c8901061cf8141019a010419c8769063e2934189836080831da41cf8141019a012c14282251796010400f85f5018a0e7c0a080cd1cae076421a828504e60f2c1ac889b0bde178c0aa83051d72034c2b6882f08f21e6c297860515be332c43643cb803e178c2fa8155012e0c14181868311550c4e0a080cd050a09cc062839f1cae0d6444d844f115e0552142c0c5073e395c1b3844b14a1050600f85e30bde17d41cf804b0282128c26784c9126e0c7c5268241050a22f46fe8154850b0a145658c2d15910a161428ab9185a2aea142c5730b164ce461692ec82830d641898141012e0a121acc0c5073e03c40ef8e568627024c142c01f0bc617bc2fa85f90d420c7c0aac39f00960d641434141803e178c2f785f50bf20e7c025814101ce004c44d83130d420a1c524856d13250506025839f1162007c2fc8141001a034a0a0c01f0bc617bc2fa85be81a70e7c025831b00e60e7c025831f0ada2934270848d0081007e062839f0096055463a885d1d06033407a80e703b2050414283cb116212bc27780d30b7e007c006856081a713bc1e580c51d060764025839f02aa03d43ab80d311a6005c52a4561a2b2138c292831b00e513be0628e8300960e7c0aa80e718ea217407a8141050a0f2c0ec88b1095e010c259847909de03342df44ef803e00343028cc722b112be2e584b11c5d0f2e14280c522e62474142804b073e03140aa80f510ba31d4373801f001a0f2c18c80730ac213bc94f84e687972474062804b18ea0e7c0aa80f5003e0034073885d050e29440fc8041046608bc25783cb236a01ca48ec85d00961d5c25b84e50ac201cc117831914a11b9e0a080c500960e7c0aa80f5019a31d42df428580960a143b48efe850b031474181d900960e7c0aa80e718ea1a0c458933300960e7c0628e8303b222c463a868302aa039c42e82850dcd22c6112891d00291b9e025839f018a055407380f50e8201045d286e70ed600344b946e78dce2952142c683003a1d0483c85cf109e212c3438009050a46d44c64689896212bc341c68300561a220a0c04b073e03140aa80e701ea21740a0904d08063a0c0ec88b1095e005c1898a4d0606099a458c04b073e03140aa80e701ea21740a0904d116201cc45cc22f06321da452848b1891a1da427148978a5e191242ec39f01e2077c73a46a1801a16fa062c769018916fe55a854d125e162a2a6c5731589050611283370806476a089c3d912fd031608980c5073e) (ReplayFast.packedGroup 6 0x92c1c383770086333c08180af22220d3c63685d907b221043a08e2f07a2064c4d984af0d0d08464db90ab1f76367a004c06b214220dc108800908de3412108c83b00d642840a58e3d01720e1c6c540098012210441f814b1c7a2f448cb806b214209fc2e2883b0e2a005c00a801312de25340198211111630dc44787d10fbe103c4298387136e3af46cf897511b63884594828b1d263dea108c14b1c7a01ac8508bd1232e00f641d8837197a22249384009906e01ac8508bd1232e005c00a801312de253418c918b1f7615ec2bc80090cb6169c97140098e2a2f440a58013002a005c4b98009232e010c01e833f23962edc00b801500261c545e8814b0632462c4b980091c7a465c4a6896f00d6428441b8fbb0af615e444587df04fe17140198d9f1442236c10885ef22220e4491a4211808600f42718c6b0902260c1088bc2867f179c84c4319802a005c0098043199e2e7a13fcbd1232e01ac6c290a0847b092c1c3871f10720ddc1b981b10d8e1c9480e810b021a28b4598902f1fd1053e3a586d10e7d02c600b801500263dec7188c9102f201b41fb8e4c80d7005c00a8013047a472c5e8919700d64134593827f12ea0fb46d1898301621934328814f231625cc4468061259a214418c85c48163005c00a801300d609fc4ba8da313060d0471883ed016208f48e58bd1232e41345938393111e2c742078ef303ca315a0a7c017002a004c035823d23962f448cb814b0fa20e4c01e80650ca2462c4b991a7029d09fe0a5823d23962f448cb8013002e00540358393007a019458c8ebd181a1f44326918b12e61ca40a7c009179502c600f806b829638f47bd83831ef608f48e58bd1232e005c00a801312de25340198973064601ac4df80b112ea053c1f783f322720f645938507069a080c4378cf513d21e6c1628cc104fe1714477888d1116106c32a8da884ff41d427b91c90c1619341e2888b0fa21e520a7c0170026005411e91cb17a2465c7bd806b016225d44b9814f04fe171419f86d90b5a34548c545ad80ca2e9219fcbd1232e223418ccbd1232e222c2078bd1029600248cb823d2396005c00a80130c9a19448c5806110820f3c151831f23922f344f4427f9ef601ac0a780170026005411e91cb17a2465c0a580b112ea25cc01e80650eda2234445840f0c9a19448c58061108221441e78009055e0b2c9b8414f97a2465c00a80170026010c03287d1029e17143e99181014d053e11e91cb02962f448cb83231852005c0098015016225d44b989bf008625bc01e894d006601940a7840f063e13b464380a700122c9c3ee8283179a33d46d4820d13d20d341f28cc10a0e166c0688d2110861ebc61a414f8fa22d2c8c5837502060dcc4df8017002a004c4b7894d0066223c609864d0e520184053883f090643049a989e881630c8c4df8017002a004c4b7803316320f6c20a8ebd11be303478187d11852304c326918b16261ca448a8933014e06ac820824d0772385415d829480d73dec1918013002a005c01e8ccf00ca4444035839f07b20d341a7820d019a09fc225814e80d7005400b801300d6276c0588f7a84cf1d5c00640b1a2220e7c133823d23962f448cb8bb717a2103c8cb823d23960c8c1b98375002e0054009896f00662234605888f18261f448c5864d1e361ca405c80a70e3220f2035d111047a472c5e891971ef6005400b8013008625bc0198ccf00d6103c4468c0b111e304c3e8918b0c9a195c2e5872906460dcc78d85d9014e1c6443189e880d72f448cb823d23963dec00b8015002625bc0198323136e0c644ba85ad18222c6420a8c0d069e02c40354319867e44441cf8017002a004c01e8065079e20941578319059609fa608c017002a004c4ba85ad1c2920963b68015002e004c19f9111073e3dec4b98bd1232e08f40a5803d079e0344151850709ee304436980a900122092608c2a32396005c00a801318224724422864d0d0631448464c11864626dc67a896f129a00cc4f486951a0e21c43cd83e50f22000c3e88e76867f004c00a80171ef625cc11e91cb17a2465c4b7894d0066210c1908841067e306467a8c17136e106c60880612316194468a811f0fa223bc4f493530b89306600b80150026321c4ed4c179082005c00a80131816223c8c5864d1ca5304688891cb002a005c00980430066333c32686831116223c63682f10d2a2f967c689210d252f562b8876909c908f611e85d6850f0c7c3b48e2a847b221c00a80170026010c01e806517aa08f43ab864712e61f44445864d063e23442b88ead267a20d429684a0847b00f418f88d10ae21da4143828317ca0e4c11e4bd59bf21d8c00b80150026409c4f4831f179913b63a884ec979b005c00a8013007a0194143828306fa0e4c1cf820d1ef636e488845d797a2465a0a5cbd10eca019400b8015002600f42eb814b1ef62e9c425918b072e233443391970a9a010c5d689af0bda472c888843d0a063c1469745d78ece2f320a5c14b0bae019c6fc45d7a142005400b8013008600f41bd8849014e1d942f684e30cf212046a6898286f717b41bd414ba142465c4668015002e004c4ba841502962f542eb8f2f24f12f5600b8013002a25d420a837f064621245a480a68297052c4248bd48297005400b801313d242841bf8323119a010c5ea814b0e9a260c43082190746)) (q (ReplayFast.packedGroup 6 0x1b64584884110a21e445698547005e29bc1c4810b06f20ddc207832b15c21c6677d8ab085070c7c3f28751105e1b642768793099a130c8de828301360e4c4cf46958fca1b643d9882f0ceb14743c8465991a20c7c32c465d8f6615bc41546598ea21f947144603a272108c22e45e58746179443345ff8fe21fbc00945d78ae21ad22e3cd8314e1171636c87ef117a21342238d130aa24c448a78b7a8b5b12dc76b45a78db2418a2a0c6d91db914260158adc895f22fc5cb43f781c6004a1e2c32b15410ed607b8072867f3af42d483da85cf17d40258bd485cb41d48ae421191ae3e7c2ff42058cfe19f40044177806e00e45b2414d91160bc4447414b873e301a060c397119e219a054c87d0e1214ac5f940a7866a0fe41ea88a100da01c41678645188101961b0934d261500ce2cc859d0a5a1cf200bc8c307f2220400b8033005618b4033401787f221fc440852f002e0cd400c80431c3e01cc6bc80c120e1010e036819d1f8d00ce1fc887f110214bc00b8335209e0b3c7058073040a06740fd8fc6802f0cd41fc887f11022ebc3e587cd032640fc11688a0802b212436888448027175c1088b2700d6428405480330b8a01947c38d210296002405386d1002a005c00980430e8a1ef20a5c009014e052c71e885105cd019601985c5015208445938009014e01ac8508015002e004c02180650fa2191c3a28f87130502c630d80898f4621b2019c009014e1b6401987e5011100ce019888b0c9a223420781770012029c00b801500262104428918b1a2a472c8fc89728067002405386d900d642840a58e3d01520e341088b27002a005c009804312de253401980650fa2171c7a8918b029a0c8c61480b105ca256c83f8219195e0d445998cc111e23f7c589890921c2150c7b48ef101c10b963e88009014e1b6400a80170026010c2e3814b1c7a01947a886588163052c71e806b21420e341918c292316053400b8015002625bc4a68033111215144038b13021a16a441e8fa90cb102a60bb8009014e005400b80131ef638c4058888d111e1f443268729231619448e58973067e171417280a901110b961f6883f2506348c1e2806d14020b943c983d50c020b645e391f30bce3f0219fc211164e02c44478009014e22343e8864d0e52462c32d8015002e004c02180650c8e05dc1d4806b214225bc01982f312821d144c18cf11b7634d40c5821707d102c60bb8f7b07da005c718814b1c7a08445938009014e0054009840f08360cfc3e8888b0c9a02c441f8851163e1cb41e791cb12e60f142e282af254a0ed21e2c2a3250502c61088b27067e1f4400480a702ee103c445864d0fca1f440098015002e0024053806b008602c43a790e28163171400480a7002e005400986d101620ed69668982867f004c7bd8015002e103c0bb83ed1c620ea41088b270012029c021896f129a0cfc04491ab0d7602a436c8983079e0abc6788dbb056e062c82b8780867f00240538015002e004c02180650c8e3dec207841b02ee0fb4718814b1c7a0844593883f10a22c7c58d83cf23960cfc0588dc702da03246af8674867f004c7bd806b1bf20a8c94182e502da180c3c890ad0a5a4d346af91f282ef005c00a801312ea105400b8013002a25d40a58e3d0012029c03590a112de00cc446888f0fa21934394918b0cb625cc0bb876d070e0cac6148ca484ff0d441a68187058e0ed2108c013002e005482640af87e62d1a004c013002e0054004904d13b500265e8919700d642840a58e3d002e00540098009259625d2004c211002a005c009800913d2052c71e806b21422f448cb896f129a00cc057888d111e304c3ef8387049649c41bc803d10720cbc1968a3506de06cc2328a2d11ca16244c083c4815f2f448cb827f11161f7c00a8017002600244f4896f129a02bc6a1836d039d02be0a58e3d17a2465c03590a104fe30dc4458017002a004c12583871cbe17143e88211174200244f4918b015e1c8c19f857509550cfe03590a1002a005c00989e904961c8c021894d0066333c41e8a3508ca162419f8694815f27a44a680330d7620dc41c86c90d8e102c1bb88db015e162c4b9860f0d2a19848ab427f8422005400b8013001227a40a58e3d00d642845e8919712de25340198889036a407413f8387049600f465e823d063220e436388e506ee236c4c080af0b160f16309865c84ff2f4420d919684232f448cb8015002e004c021896f0066333c13f888d111e304c10887df12ea367c5d1865b2396462c19fd32b12e509fe5e8919700d6428400b8015002625bc019824b0836107418c8d9e84232f448cb8017002a004c4b78033111a223c8208c130fa21f7c32685c51b3e196c32b918b239625cc28480608013052c71e806b21422f448cb8017002a004c4b7894d00660e1c1258319001220e4191832b065e0cb465e8f7b12ea1f7c98391110422236c6cf841d020e0de2108c01700260054004832b12ea0c8c7bd806b2142092c5e8919710721c8c65e83210086333c253918b173e1754594920b1c5d00260a58e3d00d642845e8919704960c641c38009002e0054009896f129a00cc41e9271136e0ddc35e86c90d8e106c20a8d2112ea08446cf88db020609fc88893071ef50c6661b87dd0a821c9213fd18b00d642840a58e3d17a2465c00b8013002a49c420a8975081e) (ReplayFast.packedGroup 6 0x2a418887b10f92324c59f8d631c16005c618819d03264494460804309920e5c75344c99e0e183c2648de910b3140c41e44c98642070c1e8840f087221844338a210bf22c7c8f78acd14d240f455e404381520c443d887c919262cfc6b18e0b002e183c4608b1d0a9a3c1c2818439074621ec02181c31a5e1322269cfb7152513265328f5714d10e7625182ac80872a345598cab14bd005e00b8c1f002e230405483110f621f2464980431c060e7426480130d061fd45b944c99862066489284c1885211721cece8116c10bfe0c9910507a2081c15740438622010c00b8ba70f6202a46f488c110be1f247058c3103322cfc649860f0f8e17842fc85031e0e01344a4918f0c06004c2b388330aae20f4270832122fa2112021c017174e230442f8311186206643e48e0b167e02a43d88c93224a183c7c4845d0bc2010c41984c91dae191c36e91a48087103c3e887ed1e0e224c58f4017862230c40ce87c91c1602a489287c710820bfc00b8043073a0d84269801d009a216425090a4802f0c443e48e0b167e212c05487b11926211c4248c3103264494307879b12c6140c78388c1002d0bfe18887c91c162cfc05487b11862230417f83110f92382c59f884b0a0602a43d88c93108e3c1c4248841186206740c991250c1e1e6c4608567002e258c021839d06c2007402688590982138a4b1c84b0a06211c7838849108225241e8840f12c628d454e4a2190920c8c54a4963908e212c783884911262b6c3e98ad8929326bc92592bf1df22c7c332c41523dd005e5108949002e492c95f841523de3be2269c39b06c10bfe4258503109221040cc8193224a183c2408c8d0ace007422e82ff07aa16244b1431189a6230443e887f18ba31bc31d86310c7e19944258503108e3c1c1ec860f0152390418f8311135e4982188c1c31096212462f8a9515762b2c5778a43141629fc1bf83111a55317e62f8a9314fa2a9c1bf8ffa98bf070c7874c5d91822fce5d8887e89a7230443e887f17622304430844518dd02a646087590f82134c054883f10c2111443f40a98f821d6446080a892c72a7c90c8ce289a71f043ac88c1106a258c3e08759118220d441f885f10fa21fc637819f00e6134c16b8df692c7327c5f942f7860a0bdc416450b852624e44b1850a9893078c4688460987f1d6c7114c39805629e2615c317084e117a613c15d193630c260cc82f089a20aa60bca810f3a29f2608c4970e2127a6297912513d110164e184051b61301e0f185f50d7118de31b8d1097930cdc5e44be7870a2d2244bc881112e21fa5eecaf700562b5a5eaca8d151e19440158a9c8ce30cdc19c808c81d703ac046466f8cde19c25e6cbcd15852f462ac8682979b00ac55a4bcb919e2f9a5e4c33506723ba423a808c873b0e748b246718ce2004a19ec33d01192e5e2aa81c700252e1e2f488cb03e92d3e2f68c6a8e5f007400c928b0e5e1c2a594c7e90fd6004a593ce6512f12c7e9578a9c963b21247984a3595ee2bfc43c8a8691870cd41ea476b8ff23a3a291c7930f32148c28045bb8a9e1e622c9c1c90025136e2ce852b0b3d019e24e8e98802f005c54e806715861dac2f688c303e9019e1d0857f15c2019c2c940178ed60e6c00b8bdd1562230c072886710c22bfc2f6883f0dce16ec26d467f8cfe004a510c0ff0c86005c30780450742230c5478bdd129228065628cb714c127a61e89315032601ca076c0ed0119276e89c83d081af0c8c06b49b38b6e267e5a7808c93371b44644870b0a5a441a351c6a303c9260e1559212882f1f7c20b888c9303234478b40098852109c0044975893a451a4b9d0330cd241e44e9903292df1c2c3848235093e01ca4a6c6390b39209636887490f991fee16c82388f9b3b8499340918e9602423ded19f097e004c1f6842302de303a3a0d11f13911cb6139835e8e5321041af471988460f3a2a4c7fb00250bfe76282ff09db108c00944c5839237b2048c6d120cd023e1c9809108fe14b4291852f265e023c201835f044a1522047c09108fe14b4297932f0a460e4c3cd84c507b20fb4047822509da0d8a32cc75117911526142808c89db3f5c26cc86f15bd1316048839306c20d7c0778225011f1314046c08d011d1316048847f0a5a148c142447f87263bcc8b0847e8123210c420833706721d5c746848f0eae210419c833710863a342628bed0eae0c7c4208339066e210c746839322c212cc9ac873909b22024276408f8122023c00944ed88c206ec0cb44c790da2b7a262c52326b10a0e36c87e50cb22bb426282830f361ec47168b0b09da2ac485b886f10da2b8454e83d913c20c7c5e9839308b23bcc65981d71b7a210426344ed850613143a887e5063e1ecc89c87b11c5a1e6c36c8ae102da13b463d8787005e37ec1e98fb1081e2272276cae125b2183c30544c5918e19645768b0905061e6c71687b50a9221044288b0b15c213144f0886c898b2b4c3a8831f0d2a41d45c38a6f0712042c38c848f0e5239842ce8a9d098a2d9412084ec8e53033407b80ed03362a7444e899b1bc2103c6628ab08e33168465980cd153a22746f0840f0e3115263a887e50db21ce425185a704822c242d6872c85071d4418f87e50db22c24417828304821ca439c84a30a921cb60178fb114de2b4c1c4810b1cd91ca61418241063e1f943a8882f0d2a)))) (q (q (q (ReplayFast.packedGroup 6 0x20b2611c571223117c62b48df08a4f21a42938f1f119a21a42938f1f1b72338c6ed85f11845338e43485271e3e36046af88690a4e3c7c7c78ce31b1a362c6e3892f196d36e6434852711f23c7a6c0c54d17dd2c5e33788a291572c5c7d845279b0236ac43488ab0fda16fc3e885270346384443485651632222c4468e1d0caa103c20d8e1b1b6233d45f74d8190d222ac3f685bf0a4e1d3c0ee88d10fa21e6c4348b19111638743268dfb102f077446888170ade180a455c74f0f3622ac6d588d1245922ae43488ab0d1a149c43488870aca384c30786131b16360470e8db91b1a19dc6534d818126108c0b98e1b0c0e2fbc6f68d811b19384e4348565110e1a34293874f1c4221c470983d9084605cc70d83d117de210419d8d8110c23632710c527012a1d3c4348d63071200bc6af452790d2149c2b24e139c3a0cac20a8dab0e2a436470945278f361d3c595802b0a4e38746dc8d8d10d216fc20a85ff0972191c1208e211ac63c0a710c5ff063e038c4178df78ace004a6dcc8690b7e30346d545278f361d3c2ff85270842004c2b38df71a7d149e015879b0e9e2cac2ff852717de36046c6885110c2387c19d83d1227215b460c4d8190d20e0c2df8dab1c22360468a8be31c1e37240a681771e5a36c4477854315e23bc43d480028a4f1e6c3a78b2b0bfe0cd41f68b1b079e05b470f8527012e42742b38db922dd149e0098683062e0a6c924882f0a4e01ca70fc5ff10a2218407e86dd1ce6322a70dc1731635384e609888f1c22195c6d8804f203e386c7094e1d9556386e3ce8aa69c27283c6524e118f4e1e8c57846698cd219b40094e038bfe021c3234dfb8d6a20d418e926f0ac937de220882e9be322f49804ded8cee19cc0094805905a38d44024de195de1e7457c4ddf90d221da6e5c8f910d2372c6b34ddd872e33426e5cdcb0bd239c402688cd0f3640b43b28571175a3d3c2ab882a9bb7371c2b24dcb90aa21a478f83a310d23c7c6b385f11349371e015843d0a9a03fc4b18cef08552cae46885ff165617fc009831710591f3619690148cb3089432c411590a241e42e48117022a1f3201fc4bd097e214401f4dbf8bfe20ba146c28d0a1d36e618f882e9b5736ac5714db19b5e2bc43d489d09b5f1e943ce8ed29b0316943288dae9ac736046b18c169b5f47846d5c79d15cd36962fa91209b3b1e743d48a47197e2be2654c65b19513636566879d1591362e55e879d157136065428d639ac60e1c4d78f1e9aef00342b24d67887a15925f7cbef1525358e6b18a85070a29b26b1cc17070a357e534879d14c9356e468916108b611640f08d4f863a01ca6a6c66f115134fe3a78567105534e645e87ed084a3942694cd29037e0062694d2d3037e05e2260c1dd0981349e6e68c37a23219ba018cc370fba00c267ec3e519fa21ba0eac9bb03a9348e3a5800c9a43084c3794d1f87060c8c4db4b7d87ce2df44384d0d8b4e14d409c4cf783c623440a548a78012081445346eb88562ab41c18389263a2a2400f8a5a885b1bac85c442b99ee34342f09215085a17e452d8a9f08561d344248ba72651114e2f48452973317a45cc4d178d0a0232216c42d153e34362f68cf788561d346c64ce38bda308a216c57f085a1a3400b92d0941319c4422442d954a23e4215c42b08591d7e3ac8b9888572824671842b0ebe454a5bcc67916f1050e2f8814294130e845048ce299d71b540464ce3885a2c7c53985ed15522a9c4d2839718ba2a2266ec5f110c9333e1098cb520f933363b48dfc998f415c788455f891639142af406b863e15c43b48287106a1ec43e087c91862324c4c081e10ab23e0c22e830700d526ae30e89aa8d53186c3548d3a997f166c97d4cbb8cae26ec3494cb9865203541a84cb5906e20ec7b44c458db61b7405f4a21835e06d492647178baa3a6a16ec7171f55001600282dc88e7007423945418ce24a820bac16f225103be3f28540811b03bc046416982d202320b1c163011905be0b7808c81d303a404640e781ce023207ec175011902b6056808c8037006c07e4179803605e208ec01b0239006600c81788237006408d41218032048231cc393144103ce079863918892d3e3498ad48ebf1d7c5a7430985520c225aacb55023932ce6d58eb1011932c64f08aec9943007c5114bc581b62f12593d26f164d327620489f682d705ac0464c75a10203ac1b04c6d882a0dca19ec57318110cee19d833c83330fcc052819910fd317e41b886d0b021bba0ccc52f08b611640cc82d500e5047e0a6811e82cf023c0b34c5d86461af41bf8f5496e701fc04087e0967f109422d48ed909223b208ac11523092886200845690cf41d42cc859d2376126439e43a5967e2b921cdc76712c617a4465886712c60e941cd8a20967f3e5c5764b1f8bda39c243dc8431b5e21ea58ec5ff0c8d28d62b384e4944322bc95586231d41258e21e89499092307a449c5f3112523064218339866e0ce2449c849227d21ee36d86dd0119218625e8eaa8df70f5463982ae86070c0c12f46ab8cd63692322c67d0fe636920f7c1ef0a1d0ce619c919f21c513267818aa2802f1d9400b4405a47e1bea188c6ab0809067631d8bb0819701c4036864522f502a604a80931009010e065808c802f0c4461888c119060c444608017101a010c42388a508722182021c017063e) (ReplayFast.packedGroup 6 0x1fd433793630fe6004c38585910e21235650989d51629228e45288a3084e19ba408c02b15b607d445d87e71022308c6a64811881e109c98f866f0516450445147478eb620aa2c8c8bb03ba278c01588131022130435a86b70b222c322fcc75d1fa907d60fa802b01ca0f7c434832510e2183c4978ad715ba0e0c7e841f5917a00ac37280e515ba2b5485b85dd0fce0f7c4388fbd0c1e1e6c19281f50e8e103c98f828b0f2620fc36c85f915b230940044747805622a42a890e70706402a0fac7950f220a2c41f8d6d076103960fa914b01c9189e16291931c8917e62fc88a283eb07d43a38ae08bf3229420781c9263e1a0c14585510f2907d63a383df005602640fa8627158600ac10185f914dd07d6015874703e91d7e1d883b7035a3de23a3c74701ca17a41ef83251ce226bc46a8b93069e0834066904714f2325c56b85e90eb21d7c41f894d170123561a08bf71fcd1d1e0728b1f00f903961ef83250682039421e884911aa1d1c4768fb515c61b4485b879b24e608341a98a0516b923b646688d50dca039421e83df10d223b436c8b3c91db039421e874d0dca235442483df10d20ea485b8b3d0f361f94476474791aa039421e884907be21a41d490b70f361d1c3728b3d0db21f94466874d11db34343c9474787be42dc3cd843d15721d1c368870b041a2e341be88cd11d926861c080e091ab2684072cccb11aa233c072874d1aa1039655a83df064a29845f79003069e29e41be80e491ab235455a8ad719962e545e28a60972b1d646a848d595b20f7c19286bd107a140c55a88d517be29e246ac2191ec20d4a456c6d91acd1ba603f815e8bef17dc51786e9149623344568b93163e288c10c8a3f0eb23d6c0a18a33143e2c9445848ad935e0e0450f46e987be0c9437480cd188d1ba62fb8a2f07be22c4438860f0b3a1ba42f38a3a8dd33cb42ea8651146517de6b8857f0c2628ec51b86e9149610f442488ad01b6287c2fb88d50ebe28fa46acf3b2566288a456c57f087a01e403b807500a6013c02883df064a0d3c1a9837d178a287c2fb88ad1da6086451187551aa11ba61ef83250dd2160c62346e9972a288c19283df216e1e6c42a8a37107a393406a8353041a1ba451f8d2311aa1c4a726c325107a42dc03b8075009e393448b893502be05448754e4d864a20f402883df124e3914724c383171939163749052972b22c485b807700ea013c1ef8325071a10541a7931f18a603542c1815f107a24645ca81509c8312742f3859e9c7b00ac4ff4e3188d23e6a717c31711a2078c624845f224a4662324c07100da19224a4c949013106f683a862f037938a604c8a87071a2c22711d2591ece182a66cc34519b13886685919c969b05cc5a64dcb871a3e4c10c907f10da32d46e58fa49c3b040470dc85121fd384e08183769c23178c26f84e70972003208dcca71776071c08d4dfba2e246c26f8ce49039525e64bc86830c0937863a4800c9bbf1b4c3d792729bb70cc441e4dcb90760c9c85f858896af210c1908b569b73060c0c381329b6303a42cf4dab803a1b846c54d9d85ae066c03940c18be603026c6c6d31f3a1edc6f5870921ce126c24880970186362a04cc09903eb17b46c68a9d0eca23340fa45858676211204cc0991b1a16149134d8d8a9a36321fec3fd0ce136361cb867f086908ae115807297ff03d45ff4b8783ba180a04cc7650be603046a88a9d14de2a1c3b288cb170e4aec561809915ed362e3c987970aa6140266bc24b15b1217e2f98cd710be212c8ac4d81a0ae187a665cccb1ae13376046836087470e8c66e4c3998722a1a4efc39713bd35de36d86dd0119306e2f48c1a9acf1f943c94b5196a231cc303860b0aa2004a5a8c17316a1357e1f2902521092ffe48e823517fe167c1b084970ce124761b1891d06cd346607080071a312476421891d0ce133ae36b8cea97e309043b546fb8e1e1c4c36b86d5187a1f141f881690df503e65f880f92545338e378821914f1305e0ee801297ef0dfc1c28a5897df298406d8ab48e472edc47742ef8e460bbc38e40c981924aaa2eecbf717de21a413c8f1f0bba23346dc89af0bda35846af8e711b1a305c6b18c3782163d4a5fbc5dd10d209e478f8877872e19fe2f689a48bbb21a413c8f1f0a4e359a176c86904f23c7c1768dcb1b550bb643482791e3e377c2df88cd0ca235846c641478962123c0a342799bbe21a42df82791b5636e42938de912b21e142ee8af1147e397c390904105da215a2eec2791b5621a46ef85bf1b721e145fb8e110f3a1ea452385dd137632fc30c818310e117766a287850cfe195c65f8da90c32259c2ee467f9b9240ac34b467d8cfa19fa13cc79b04f215c461b879b0a4e23442b8886904f2193442a8d9d0b7d09e6434887704f13356468831f19a909e646888550a4e1e6c434857104f20c746bb42799b0215c429388691bd216fc6dc8031182e338c6af88d110aa1e6c13c8d8b1b6236766ce888a9b6321543cd81b5111a36762b287d1001a20aa6c5c5271bd236e44ac8bf71c2236c46ce91c315e109e66e38d8b10d205ec03989ab0ae636342b285db04f1371e77e912e99ab15c466a4d818ae236026dcc5271bc1360618f886911a22154293879b1aef35dc41a4ce3a67e21a42b2864d11a22154293879b10d200ac00686670cc616fc009831718a2)) (q (ReplayFast.packedGroup 6 0x1dc03c804f0d563b4c51386270d1f0904135c2190142027413546278e9e1f9411f8627149e289c36c864704161e4c5bd879b0f6638b4735847910da05ac002860f16a228aa11fc6d904c627f4347823f05b2359a355c7af11591a3e13189fd0e9e026c38388ac8c4f1d3c46386d90fca1ec43c8882b0a3a2ec45a3459f891e167a2fcc0f5145d174e04f80cd01ea347450f45b7961649049b742a7964e0a9a238c6d308e114de338847e886b1b6485943b78a6e1a4a1c5c1dd0d5a2ca491442d3872a312215ecab1000a2a720afc4fd02be433c00941eb85460f520d6c393178d057e36f86e101fa210c3c784f722720f52067d07512f1026604c8e710bda033a0a5c5b70c0a19c427b847e819f252421a407b987a1f148bf400587be0c941a0817100f6052c7148cef069e033400288df1e5629bc56185eb212900161ef832502e201ec0a58e29069e03340728b09150e379c57b834119de033c1068ae1000a057c43a861b1c822b0a0afc7a31bbe2c12002c17100f60394584814b150e379c57b8ae11bc20f7c1928e29069e0334067820f1e820d046778a1b004e08342fb8cc102be21d43cd80051586411c2e9870b15a61aec9a84005804e23d44c38cc1041e325406a883d000a00b20afc0cf004e05c4072807b1612052c5438f410bee238c48c88f5127233046f38af715c237841a08cef0d1a0f7c1928e29069e083c50d861f192a035441e802d057a1b1c58292bd15fe1ebc0af81a31655052e0d68263019e009c2fb83df064a42dc43882c50a36238c3138919107a05440a5800703d64b02133ccd5224a09662f39120835b05c403d80e516120f7c1a08871248a1a3a0a8c0cf263e07ac0a5407b81ca01ec5098259019e009c2fb83df216e21c4162851b02a2105498f81eb035a098c10c911b0ee6033c01390b707be21c428d82c50bee33040b88325068220f46778c9520a106b685b83df10e2146c06780270bee0c94313814b1079054607283df10d20c941a083a902f618640bf868f15d20ecc1be88d103c6103c169407b87be21c403d83830d1d01ee85b83df10e2146c06782c5004e17dc19288e3123201ec03e82630c4e20f40a5800703d605441d8414b819e42dc16283df10e2146c2fb802711ea24e4478892711c62464192821f19e24af405d815f00fe06b4408407b819e009c85b83df10e2146c16285f711c624646608259064a0d0434688d103c60edc31386ab107a3c240a5840f263e314c0f580bb0c3e057c03d8c9484b30e2c374826707be21a4438892f0afe01f413190b70a36033c16280270bee0c945308ad5071e2e7483688e311e223b448c892719e20962133c38b01ca1ba403e83df10e242dc3cd80cf041a099c37686e50e26120437185f900fa098c85b83df10e2146c06782c5004e17dc1928ab714ba245c67a838f20da1bfc47189271232096610f8ba304b11bb637483df071621c485b80cf0bba1db448491dd0dda245c371c6130dc6298a48bc3df14ba0e3c83688ec92130e2c85b85dd0eda1ba403e826307be21c428d80cf058a009c2fb83250afe0e0c1a7868f11c623d4313890b127220f468c80b511db42dc1ef88710a36033c16280270bee0c941c78b9d11c623d430f911b123224e410992bd1746057a374c0e5071642dc1ef88710a36033c01381710bee0c945748cf50dd2189c41e80cf004e42dc1ef88710a360b142fb88e3123203941a083a91c2a02ec0af8a211d791ba61a0826319dd0e2e07286e914d623b407283df019e0864579832520062afc1c5834f019a3902476c0e50dd229ac1c083df064a03943748a6b069e036c55f88ed10ea183c0668f3e91db2a0c3afc79b19a91ba634683df10e20edc1c1868f0d570c942fb80cf004e0f7c43890b70a36189c41e82c50d1a1aac1a743b7819e42dc16283df10e2146c01385f7064a379c1c6834f0d1e446c35586e886a74b4c2e842bd804a186c808418983c631242b48e3510663a048928c42819f0c941ef8353004a17dc85b88710a36062406786e5057a0edc471911b123220f43b9875e8dd342dc192883d082a1dcc98f43b7864a05c40728fef076e0f7c72443b7882a2c2215ec32507be0d4c4388189216e2e342fb8583016a1ba415e8fef076e06b40af891712122682374c0b50b06062428d802511c6242c4d040cf864a0f7c1a98871031200945c680cf0b0602d44d083df10e242dc28d81710bee0c94482890b1226238c83f82bd1fde2bdc0a8c3b70832057a067c32507be0d4c4388189216e146c0128b8d01ca17dc41e8151071e033c5098af321c2378a0a8c325216e17743b683df06a62e34072834102a24834579415187be21c40c490b70a3600942fb832520fe41f447188f51232242c49c8d19257a31a41ef8871216e0c942c180d5107a057c0d6931f18a61ba40a8481185724c7a0fac8bf109a1fdc451417183ea00ac2fb83df064a42dc438879b0a3620443b687a50bba23b45028bbd069e1a3c37f805f1312278c0b889ff064a2ad42c180d5201d05c63d2851b02e2160c55a49e383ea42dc3cd88110eda177447689e3140b22ec1a0837d1e120c7c3ae85f1105a1fd400984291751278e85b857f0f4a0f7c438851b0d1a17dc1928bbd258d2536615866e8d57160c30f44ef91761aac2e9880b09dd23b607285088d5722ec35545919176) (ReplayFast.packedGroup 6 0x287c4458473026219345198101161d0d2e00a82871445052e2b8875711761fb46fe8b1682671da42b88dfd0cde0a1c66a831f0fe6004c0ee84c1224a1ad2035c14b14560bb400a8a23013a027c051826b143e0d2c52783f3118e2fb40358a2f147604cc34c80db0c1e30ec513434b802a288c1358a1f029628ac176809d013e4cd400a8a2304d6287c050809f01460d2c51d86970d3211cc3268613146625f4517434b802a288c46882870fa2287c2398a330bb640ec5ec8a5284d70c7c135414b802a288c04f80a306b2293c3b4834b000a234445e8a271476294c34b84150d3219348208a370c1e184c523814b145d0d2e00a8a23063e01e403b807500a6013c0288005144e0e4c1a582811da608345c4879b04f245543e887e71632294a1acc8c706b22ec4203801514461da418f8c3125890d6600a8a2306b2294c4598769063e307463c800908b90d665f6835882a31d8c119835f1086318433840a191620284515807500ee014403c804f00a6189c4d18855110e214c0a88359945e00545118b190fa20a1c51d8f0b146e184c6438a4e82a3005451184150ed20cac420807900ee01d4029804f00a217542f28ed30d7a0c7c5f6883d149e054458c9041144e1f44523847f0f663892059c473143d0286059840f084a294c1d180a084d70e7c52640b3875e189c03a807700a201e40278053134609ac519884f14a621048208a470746293c1ac8e19255a19340598a368747005451183a3111a28ec3e8828684d721542d2826b10a5189e4288a33213a0054511875708e600bc50f43a3907e01e403b807500a6013c0288f2d0c9a0e8c5198851109e3c2c4d18a530c2641044468a37145e291c3e893528bf30fb471f45e58ec6410a2c0c16900e50ebe1d788b088e70bb437643af9082215404f80a308e628ec34b8f0b0c9a0e8c444860f146628dc428800d0c0e05b430283af262a46e21d7c6050c0e05b40b9883f002a288c2c08a3f075e473c11893168b0313a403c807700ea014c0278051190e057c5278b7713a111ce00a8a2306b2293c23983d90ebe21ba239c8d110820f4423982ed002a288c04e809f063e33dc22c8a1f072604c40998a271ffe042c06d8a33215e28ba239c84106b2293c00a8a230c1e27a4436831f08ba0e2c35685dd0eba20d21acc84111920fcc1ac89e91101114e79683a38ca222c219ccded146d0bb61c18389144e287c11fc015194108ee468831f111a222c2078c051ab611640ee83d9165221bc17680c18eba30ca00ac01514960e1c11d40158182289c03a807700a201e40278053002a268c4d7914d143e0dfc61b8a328183027c0518765018245344ef8a3b1466294c3288696847701d403b805100f2013c02980151f5e268a00ac339144e0054028807900a601dc0278075047e2744131845314960e8c7698f87149e17940fe823a87471d1419c8a270746005442082630b021f0452780051f4628ac106833b08e632222c0c3a30c4d114e1d18339144e005c5278453147623347e28a1f002a21046b0837b1466426c517433986720e5413185810dc6293a2c0c339047e00541d1832100a201e40298077009e01d44e88fa3041a1ba47ba8ed31b5e0a9c35f86ef19e220f41ec85810bf20d9a374c07900ee01d4029804f00a21e6c43783d906ce03d40788a2f187a3b4c35f8c5f10791b8e20188c70d1f309c43f45d3891e166219cca1f002a0e8c131874f1082210c04e809f06721a3c51943a387460e1c525837d1429005600a80a1949e321c51b401580a2014c03a807700f2013c00a8ed30142083411f8d3513a10e8e1c28a1e802b0e8c00a8a4a8747028410683871f450286028807900a601dc0278075047e27442e98a270dc6293c7c38a3f0da21d145c08f7519121e6c368823f0746292c2e98a27071a1b8c52780a1013a09bc120909d0bee28ac436886f0c1e0f6451b8b4d02da474c71146e38ba6289c1d18a4b0bcb0e34028807900a601dc02780751e6e3b4c10c8fa287470e8c00b8a4e8747174c513809d013e0dfc1d1874d119a17947ad86e287471d4c51386e9147628cc7fb8a2f06fe21241d18a1f0ddb027404f868e8dd30dfc229c74d013a027c6a884530dc7287c23b8a2e8ba70144029807500ee01e402786ed1da608fc3718a4f0ba6274467883d906be033437446ed8ba6033404e809f0da21d144cd837d170204cc0788a1e8dd3027404f837d072a1bb2371c6e30ba6033404e809f0266287c201839506bd1b8e1be840306bd174e2e98d09149d174e11f836507b221bc3cd8f750bb90a9e2ee886c847f028404e874f047e1b8c52586e9108221344288a5314660e1c7d1820d0fca09bc120864709461b6451b84b709661c1c2e986ff145e0a9c7d5865114751c1e92792d70d291bfe04e809f019a039c376c133143d0a9e10582a1054d1ba63a7823f0dc6292c36c80a1013a1f9439d8241070e09ba371c849072e277c5e588650bc328ec52992ad0ca21784519468f821604c2313cf75041a3e8a135c887116108fe11f826b1e8e28fa135c26b144e098c37286271092292c1c690388c4f1d3c36c82630b4e2794100426b944e1d3c03c807700ea014c02780510d563b4c10c868f0c4e0f6413582410b4e212481b8a4a8d1f0144029807500ee01e4027874f0d563b4c420868f0b4d189e028805300ea))) (q (q (ReplayFast.packedGroup 6 0xdda08cc17514260bdc4f3811913d638f450d8039006a00dc1c48d7f02ee0ddc09789f313de0c8406685f885ef27dc0598a0b023227ac08a8408844f1b441fe8c3f254a46ca08cc17514260e1c01a803904da38f450d80371afe2d941bb89ef064208344f983ed006a00dc1b29077023104563ab84b90bc604520bac227140605d401d89fa844f02cc505875310922e64113423fa04e27fa113c175193900ee01b803b0b6a194411341758166282c0a5c8cd1f1d02ce0a589fb016605d44ac86bd1ec6281a059ca13044e00e401d823f07060e1c4f789eb069602ca11fc2f7047e27aa17bc03b007230b4503803716ca0d2c4f7423f82ea00e401a803b04de1c9c61687250616283c50387d11e2905d601c803b016608fc4f78039006a0d2c4f5835902ea083411a82f70742124424d867100e631d41be826c874322f450d803b0136215c50742f7847e27bc01d9161089a1f0c2b68c3f105e1aec6984175847e27bc17b817486b323346f089fe82eb08fc4f78359092219c41af837d02e90d66387871310861b5c36a8c3d01d60d921a5c39302a21d7411982f7a2c21f0c7254175807200dc0ba42ed8baa2f5a08cc0cd023108fe4668a13070605da113ce3d143505d683089588297052c4ff415f9faa08c4705414b806e00ec0158a1b0296280c32885b4829700dc01d814b139e27da0a5c0390076409c0594119825e279a072c8cb087a188c2f48571099e3d3a059cc2d140d028e36b86d51b61027e19683c8813b00446a1810d067a223c0a6836d208901e65ea8a9080ef0aac151816f02ca13d403940758ed24552035c01715b9014e30d8f1080a3042c1bb8379107606d4697404f8022008c80c8048802b00440118035166900460278a4b002228dc21e80510bd20052028c051013d00560278a4b002a39c45114051802a288c0278bdf149500464588887002a288c0278a4b0eaa21240088a2711ba17840278a4b002a288c0088893144d00464588887002a288c0278a4b0eaa21241d0805117321784008405180a2293c0278a4b146e03fc0728a2a80a30054511804f14961d544248cdf002a288c02783a11495013e035801514460904176805100a601d403b8079009e028c4e888b10e42290c12a8257063e02cc04e840f06e60de444783230202193451383ed023228cc229810b14760b4c50f411990a21ef42e8409d802a288c035824105da0144029807500ee01e402780a313a222c43908a430ea2095412b831f016602741b9888d06420c8c3e88c91144e0fb462b814b047e328a04ec0b3075e0054511831f0166027452788c707e6307422e409d80d60054511824100a2014c03a807700f2013c04e8ed30146274445887211486095412b80b302be1f443f785ff11162ddc0ba864d09d2046451b415f80a2014c03a807700f2013c04e8ed31b76183c67883d9002a288c3a8806b04aa095c18f8a37029628ec2298a3310c237b44cf414b91a2117441981dd029502ce035824105da02ca051c2ed00d6090405180b394561e0c45840a380a2014c03a807700f2013c04e8ed305da01ac12080a3134634cc3e88e43002a288c059840f25620dcc76f832307e2289c461818f1efd02ce0578a4f00a2014c03a807700f2013c04e8ed300d6090405189a31a661f444b582610126390c05991390f661e540af8a3681670144029807500ee01e4027809d1da601ac12080a3134634cc3e886bd1c860f4c1e78c4f10860c8419d879b0f6638b43da8799107a11d439e910518be168451740a3814601ac12082ed016628ac3c18f0314a6103c45e8b36816700545118751063e1a5478687e50db201ac12a8257081644e403980b31476114c5198861231a0cec0b4842303ae36446f840b391a2078441986030295028e3f2801514461d44035824105da21344288a5314661e0c2298a2b14760c7c468865d2272323c059409f869628ea04ec09d145e028c00a8a230eba01ac18f88d11866027c1138a5306b217c48aa82f714921fb4214826103f216421acc0a3044e294c04e8a2f0f8a01ec77e8a1f09de11cc519422781460274517801514461d74468831f1866027c527806b04820bb4113879b187a078443783d91ad21174513840f23ad0ce66ec886e844f234400a8a23063e01ac8aa8e35106a1f445248817163228aa04fc7c1176218da04ec0a3002a288c3ae806b04820bb404e809f063e234461988b10f0628ac6d19139144e323c23b8a1e814728ec11388bd14a6114c519801514461d74035824105da01e403b807500a6027c02780a300a23cb43268a370d32183c3c18a2b1b46181c91b8a2702e6181461e83231c3e057c1b989a313a2222490d422794760d6452784531466089c61e8ff7145e019e2ea8066844f28ec00a8a23063e0d6452783a308a628cc3ae806b1c6a455417b883514920ce4260883f0e661c2c1138260898331fc63e91612272289c2fb8a2a8747114c519801514461d74035824105da1f0c5a182f7106a1494389822704663cb41308a270c9a1cd4428832311b10d6600a8a230eba1f048918df317e5052e2b48012814318d482e406b81420054511806b1486052c51d845314662e948d384b90db21b7436d85ff0fda13146c88a5302ea17448768a2a8697114c519414b802a288c0358a430142052c52982ed013a027c1a587d104d6) (ReplayFast.packedGroup 6 0x89e008803521b2383c692833d0ae6300c36686c511ca367c4ae83c911b5084640d92eb107630241138ab704222baa113c83b0ca2302c1b685b08423004401a832f065a20ec70781230682300c309861d044e106c1b68da9162616cc48280df04210d8e0088035065e0cb441c823d08da1dfa113c011006a0cbc41d8855003e048c1a0888d0fb60bcc1d28449120a089c06f844d0b190d661ac836306560ebc1ec83ed10e22aba16fc2df07b245841f684f707320d6443889d706c50e6630792d10656105475e83b30c9a056c30442df87760b7c5598ab706b21944606888f25a2103c19a8b4d1b0e03441e889b301fa1a242468a0c85bf0eec1d782df019a0d841b38335066e19c41cc87af0ff50b7e42a92eb067a383c60185730b1a120428b840906420cac9688b4d05be11346f0809a85bf0b7c20d814d0026223432684fd0fa22dfc4d9444d802200d4197832d1b3e2c4c04f8211090a4ce2204c011006a0cf47078c030ae643646928e311b522394589894f12ba122c7d486bd0793043482a43bb8c1e0d641d7d30d06c700d400889b721b20d8c5638aeb138a0cf4354887110da4bf48e84363802200d486c89b71f1a36a46cf8b13129e243c1b189bd14ee2b4468383af0aee3e7c0888ea4875f162487c8e310a32122a1b1c011006a43644db8f8d1b52253c6928eb70ae6300c69d865108d6144c04e848a86b32acc55b8ac11c1e194415842d7990e06020ccc123190e00445698ac315da27746588b0b1a7621c496c92fd034e0b1c28c8b331e3225a41db418181523c1c0c08ae11e0e048c16b88c703310d5e463815d1936225a0ccc3951d7a223c207819915450b5e783892f111e107456f8ad5056300d40a68dc917c906061ca85ef01ea4c1c0c0823f18e20f648b084990b46183c1058871161509b62f7823e84cf162c55a420b9d7a2a8a054c8d1015106362078f2082432ad44388267158902ce4458ae081530e5416b88c506b215ac059818d04da301c290852f0bea078c8df86b700e2048460c84dd0f7e2e5c345815301521f945cd8ed1003a3ba2054c35706ba0ac405484b30e621cd410580e6824302cc1ca826d118a0d642b58c070c6a078c2fa86b70c9a1484297860f00e2007c3a7875b075e0d8c0668153038e22640908540875f45ac59488130392117a059c39504da23141ac856b03c617d435b8c070a5e01c400f885507da116c21180130ab234fc41588530eb602ca1b1c3631a562b0c7618aba86c72b4c5658e5f159902ce1f68395016641da1acc5f522c208fc16b81e3072a15c4890818d0c920cd48d942d785ae4cfa17ac3b1077205f40d542d7872a198c333826d002509e62108e4705ea115a136c5f503c615c4717912084cf00444a186a921fa432211fc181215100de1c3803682ef08a40734175917e078c4a68e04823319c42f78174806f007c01b833514e6046453d81770bde178c53a8a772092099c542823f181a2a1a133c67108c60cd45398321135a0044309858921f2407c43688710a320b1c80b4177803e00dc08c8a7b02ee30e211fc40311661a3a0bbc01f066a29cc6068ebd14ee19341d641198ce20cd400f839503c617d408c916108020d5c0a98cd314f218946cc4119823205da0c6c5f503c623448908dcd1c5e116c01d866f1b7a072434541818ce205d607a859e823305d433840b39d5208e201dc5711b9a38bc3344037803e00dc5428c8702ed00de0598119006e00ea098c6dd10a212e462d873e807704c436e801f14fa29d453c803b10da177485983bb20920a64539403b807629d2098c01f14fa29d453f86bd14f200ac5438031007600d40088a7d00562a1c4d6887110da0b1c3cd85dd1b120eec0d18a7307c632fa059c0b3072a04c41b04177803e29e20bac5f505a615c46e6831723fd04c6073801f023202cc01b8a75072a0d7c9a682390ff60b4453c8b2f05a6321c53d8a851ac6341a08cc0b3072a0d7c1b0822d046a039c8d980e38daa30fa059c037003e100c54283d914ea21c401dc60f0c2629ec01cc1e31b4900de00f839501ea42a41b182d705ca29e201ac175142600d40bb8387071227ac00f89e6806b00dc01a835913f6063450b8175142602cc505843504f100d600881190166282c01b89fb194e19341ac84b9031a285c01a8a03007226644ff802b1bda286c436886f1116223c6e486170fa2038c4f58bf5142210543c04037806a00ec5014035823208fc13389eb007200d4137830b006e063450b8175142602cc50582790e9e1f94715403784ce27ac5fa89ef031a285c08c803712a6279a01bc26713d6281c01a803904da085c106811917ea27bc2f3868d0166282c091804d006e27ec25c8bbb194e2e1433691611f02031c1b240378022063450b81190afe00d401b8999206204c409788370302360443642678232179c0598a0b063e23442b882870bfe077413383a39f061ada0bbc9ef02ee05d41c18a128743336c00942f78ce231d20c6c18d14060bdc01d8359823227ec0598a0b0da21d2438b418d823206344ff42f782ea284c17b8359070e27aa1acc17514260d641c189ee86b304640598a0b0806023c02a89fe85ef0bdc0bb89ee85ef00d401b82f713ce0d64066812e86b300e401b837706f20c84195840f18e234244f9910907264d3217bc403023200e401b90a90642)) (q (ReplayFast.packedGroup 6 0xd840ff81fb045a0cdc02c885b01be0cdc0f3801d01e201bc006805903b6169401b801f072a048c754813510a200641ea804102ea128c113413d917a19141d040418bc6169409182df02ea128c2e5813714aa01043d98c80826b178c2d28123022e1c642e584a3097205d2078c00d00b2178c1ca8157031a04d40bb80f103b21a1c77f813d028a227c2e740f182ee04d402c800d031a178c1ca81c102a6173c07888410e5201cc16882cb0452115c16b81c902f2084434341c182ee04d402c800d02ae063406f81db0c86178c00f8395022e1a1c77f854b0ab204dc26e836704ba01cc0e081a121021244969425d872a0d9c1689009105d08461ea8dbc82ef04d406f8059001a055c0c681db0bc60e541d682272066172c08b836106be46cc0788137041a0b2c16c823505a234a4271845707aa1204596842f24be37a490386f324e904d602c800d02ae06342f18037003e0e5425184b9096212d4108825d03be01cc09a85cd113e05dc3944135826a46c4114836684bb16941ca812305ae42040ba825d022e004c210831708ad09760a985cd01e2488c3944211872a1a1c2e181d90392054c22b80f11a9d06361ca818d0cfa109c12e81df00e60c3c108425d8cfa109c1ca88bd08b507066338238831b213c2f18dad038209e20abc0590bc6055c0ef81d900e6063412e8dad04f312d41d0425d83be01cc1ca867d061e109c108c8bd08b106360ec800d00b2169401b801f072a048c3a7875b063a063422c82110d0e004c1138421094605d2108c5e3096a089c10882d91bad063618e874f006e016400681d90bc6007c1ca81231032110c407818d044e1934343855104220b2c3ca8f331c8e454a108c3670e5204d42e7418d901e1d6c3a785a5094612d40ba8013078e0a6c12e415780b2178c1ca818d096212d426882d702ae056408b80f1002601cc187822908ae118440c8788831b003402c85e3006e007c1ca818d075a36b481985cb0b9204041b0835f236620fc07882cb05b20b44694845708c20f54207880f06ea1e4c97b418d872a1934098867d084e0102098c18d0083116c4138456801b215422480590bc6037c02082a522c200341ab8037072a04c416b8211002609e419088410b9e040418b8e9f08ad09e61ca8041054a458402c85e301be00341ab813105ae0844009827903b60b94326831708ae103c183835922ca01ca1acc02b00da342c5fd8a290c16316423e9175111e2d62172c35722c20e541b091b324764762108c5e303b619cc1d68e21236504c602c85e301be00ac02082a522c200341ab81db0b4a00dc00f8395024600740f38337210204c425084dd04220b7c2b382e486af045c33b85ca85cb004c6c48317103e118216fd153016e2d62108cb4d04f237da006c02b00b2178c2d28037003e0e540918855094612e4258800d0ce20b5c8408175169a0842152c04105490b5e07391b102a50a9603880590bc60e5442a84490ada0a941f68335169a09e41088ded09ba14ac98b42a5803e016442a8449054a178c4c984b913ea41e436e91b0854b15b442a8449005601642f185a5006e007c1ca8123054a054c16b84dd094612c46fd817485af01bc669851f0a56182a152c56d10aa112401585e30b4a048c15281750946137428f852b1fad0a96038806f187a30fc24d80a90e2505d600880351d7605d41958b191d7a105405b89b70a8a001c78d417595522a9c6c18a72816f004401a832b16323af420a83db21b226dc2a28f1b010a02e405b8939107a38541dc82bb0ee9010606f88550056016400f839503be0764224804102ea128c25c84b1096a19c40098317054a051407390811d760b5c2b68e110a5a362441790cb22a50b5e8b0807304520d7a152c059096219c41ca889103b2016425a8013062e12c43388855089201040ef85e3003e0e542b682a505ae19342e6813d1c22147c295925085af0d8401583d9089e20d45a1879b0fa2222c4378b0a854b12d40098317096219c441f889f0b8230fc50e844f0e5631bc3034175889201040ec85e3072a05d418b82a50ada139426e813d028a14b42e78835089e227a152c1df0bc6076c1ca91610c9601cc1528367113e08a42e7813d19a646c477684e2854b178c0a2813509c6173c41f92a5165a3f5a113c5e3075a172c09a836080830764108804102eb37b4009856702e9010619a83ed072a10846398e4705360aa4152929706c203f42b681450081084619a83ed096212d4009842118e6391c15280fc82eb178c81985cb001a04f427240df990e100c02c81db003e0d5a054c1ff01ce1b5411c4059803e016401580a901be100c462835681bf00dc02c80a90056007c1ca8123068205d4497818112fe084420784270852004c5518035002214cc281832b1e060dd4120909d20be3f8409f810d044e36a44b380df04cf016c11fc183076d037e00880351b52241406f8266844f091c1278a7e842300ac4bf83d9117a24bc22d8459039a076418b80130fe622a43268b4e830322f4015839507da0cd45ed8425030239540ec817900320666073836082eb0e540ba418187da2cfa054c0f50bde08fc26d916080b3060402c85ef05ca0ffc11f4059802200d40c080a9006e007c1ca812303320b5c16f835925d6206c707821121b22d9c1138ab71582194468a86190c2e1f64179892100b1) (ReplayFast.packedGroup 6 0x15fc2a68cef01fe10aa347c57f12c6005a0a8c1511b4e126c8b040ff81fe005a345c16f07a119fe1798144887b0e8437942fd887a005a100c2fd040111d636a84750e1119e619b88e88cbf24cc0ff464381aa0374277463f8056005a222d0fb061d0f7e1ca934e86ff127405191c6854318fc705862d054236aa130c38d1b8101ae1308e430fd61e4a032c4b71469005e00b8ad50cfe0194215885500d62b7c1ef865f14f2190c1bf8ad680cb019489c801715aa19e4345844519a10dfe10c832306fe0d32345c7b30ade233c3b2883480cb0194547801715aa197c53c864315ae1a2c3cd887911f22b62345c6790d161a3c21082a9189d1a2e00b8ad5119619e459487e50846077456c845d06161a2a347c01715aa232c344830b0d162b643a6922c8d170194547865f14f20dfc3218ad70432437a344d2290ad215bc5c38012872f01c418e82a31b5648f2032c643002e2b5432f833501920e5c1f68e3925de306c0324679802e2b5433c867f9bba2a3a33ccadb0c862b5c33c8adf0cbe3e1c53c467990aa01aa292c61909c5005e00b8ab506f703241bd4017802e4534562868d0afe24bc33c8525151d19e60648765174d197e0648c1e8c872334321464993fa3522321c0c910aa01ac3ac8ba7151e431c0648b791e863d8c55a892f140109ce139833a8c6f0cd48804635812e024c341436f90760dba1e5c6d10795189e5d88d108c3f2ec48f146099f62329c5dd874f0fde274a2fccd2f14c117de5d081e68be7017c4aa45e992be05120afc763201a019c3e5815e8bcb0cdc5b145e1811a16722e7c4970675172e07b8ceb241e01ca2e1c6d31bd61c420e3c75b1fa9031e0e380c6842b08541f290368b8308940d645b5a05231ca2d1c2c30b3f062c1654405880a2bba2c8c841108612cc76b456b96020e0c54b455595ee34cc57f454b960e33c4579454990da407c2a0c7a50f460512284c50923c9149e78492251505148e8d885cc89bb08b483b44db983a2f4a1b7c36f0b650326064884b158a148c064801709ba136c4978ab50a4b32dc4d78a6089b7148c064884915b217b433c84db15ad148e0648a8f072e19fc26e80c9156a212c4238f07135e40f4530451f844e079a28ec8fd157513764d7851d04c6212c424804d0be6233c3b2857119a22eb426e8f4f0aaa114435b451d819224dc53c45138496042c1c2809f06ee107420d832d065e0c3c2d944ef84220512271c1e50289137646587650ae22eb4715855710bd136e7388c5d14f1027e085838506f100d601a809e813b00d404e40118022235226ac0112235134601a80111b95133e0088f18801f00d4008800e898300d40088722894b004401a8cbe805b004401a802c847b00d4008823c890700d400890be88fb00d400884a488f700443fe427f802209fa0e7c011039d11de008929488e700d400884d488d700d4008865e88bf00448b64453806a33b2227c0351e4d11360088f5c889300448f84443806a3132010c011004110be0088780881300444ab43c9802200d46fa43c7806a24ea1dfc03516450eee008803511c10ece008803519490ebe008803523890e8601a90e085e700d400882f2873700d40088482873300448644359802243021abc035002228c2187c01114590c0e008907a85cb00d47cf42df806a325216bc03500223e52168c03500223daa167c03500222892165c0110c3d000e01a801100050a9601a8920853700d400886ce84f300d47f5425d806a004478d400b806a002a114c03511ad089e01a88da842300d459841ff806a004458941e7806a00446cf41e5802200d46d441c1806a00444724199806a00444794085806a0044042418d8022238a0bcc01111e9017e008805e82eb0044478415780222cca0a2c0111981050e008803511dd03960088b5a8193212c42483bf108220fc0a18145115e4aac2f480e52376479c064803305b60b6416783cf25560e6c1819243091e03f2064c84b10920efc0a192ab028a03948dd85e9115e03245ba40e58286212c42481570ece03920abc9af109621241df92ab028a4b0c84b804d1759050e4258849077e17b40bc8847108205d40c68cef085644e40ab859d16a23ffc3b2814282af055c4258849077e17b40bc8175108e0634677842b227221045a680d10842004c2078099107e41d46da9162831b212c4248b1f077d05e63158c1482eb21244258877077d055e4258849077e17b40ab817482ef183c1534175935e1d944258849077e17b4433806d00e2211c420831d119a39c40268cef085644e45a681e52456004c2b389711065055e1cb89a482a7156434541458c460efa09bc3ed0e3104d6293886c826311ec2908daa82270fe4848889681e30cac55640e38f32154429140df90a21dac2a440598db61b746c8404196322a8a01dc3db155d00361ca8059001a00660f185e300764482006c05903b6037c006811300b20e5400c80410962038a020c39500321ca41b380f100b2178c2e781370082038e338835e8083123426f851d0e5900660788071003e0e5400c823901c600de338819880330834078805901be00341ca8337045a07ec0fc81ff003200dc72e80410b822112020c64d0bc6010409a8145026215b49b341458ada137209ac4810a5a147c3cb8de9240e1bcc91f888a80833b2433e4037866e487a00cc337072a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3c4e086b70d6a0c443078efd15be2ad4090886d18d21e6c268882b15ae1d140344121884a06f2084c1f3158902f64688265031e02f4570810914f2048456c824b026604d4326866b0cde2b143fa8317052e0b4c0f9ca610ac22d4a09ac8a9059a1f4490d8ada8267103c21284c88243042446880bd15c209940fa87ed109a1034136812102660c5c3378d4d087210cc21f835f0d6a2dc430789ed026904ce05e8ae1081a04843f688d10e9e20ca090c8d10ad215bc009916119b6109c18b92ce8213234405e813315c1041e55a89c1158a140c08492fd029d02f64688265017a1f44446840f16322a8c1f681b314f2222c3268121020e21b40ee88171a7906ce18f839308b105860b483d0824302f41328161024229e20b0c39303e5048613280bd0fa2222c3268b1911a20d042b8810703ba1ad435b860f0bb6179c0904107965217fc0b040bd820e06cc2b88265031e1a3414b82d304760cd41d48a6111a220cc914879b10da21bc05e8ad71b461d143d78a7902c32b646c28ada817b062c1a089c105360834161842f07d2415c4a0883710721b0c36089130422058408192d501790a6e5c4874f15b10a5e1ec916110de15bc3cd922883670c7c53c8317063a23442b881b30cd2176c45586b715b207840ee8d8500e6004c56d84f1096a156a0d9c01715ba063c346800d04760ea45308571063e29e446889c1158a06cc415874f0eb62b6456b91a10a2506ce00b8add001a2984562831f14f20c74132834113821e6c436886f0c1e062c0d980731c5a30f42838adb15ae10bc10b8d34836715c40f0898104b219342818d2e820f107444781b3111a1f447078ac50346063c1ed83791546090414b8107002610841549302852f223c326888d0fa22b6c82088ab15b1041e20e888f0c9a383c56285692502298404b81b3031e0f6c55183ed06f222343e888d1020e2b641258a79063e35a4344827583c238b2083c6d91c1e041c562837910a22fc2136c84d117e1cc425791871002004a0a8c39302a109964628ade84b70d2c53c423b9546005c56e873d065643620fec86913822b54497827883f32fe42f040a183c617ac050916104d907ce3e8823a831f005c0c78adc83db1af401884a4837b0014551411395c222ec089419592620cb41b94187830e10ba0c9c76318d504be28a815680d32b641918cfd002e2b74570832321b2347c634857f13820654126806903fe07b47c9829a80d306544e0801715ba2b840c98a790646436468f8c6900621e146098837025e2b54207806919ee29820cac9c1002e2b74570832321b2347c6348b65063215fc0f281ff033205140f689110d5221b47c985191ba204420c9c32321b2347c63480050afe08541258d85063207fc49981ed052e3e4c749829a831f0e0c1c48a8f001a29820a7cc090d52138a097c37103e6223c60981e505ae051435483ba81a70c8c86c883d1abe31a41bb837500d2297c35485b30606350a034c32301b6035c2c5812f04ca01a2067c7490da230d43d7803b80761d4c24e8da70e921b4474d85ef0bda468c38b8c89041a4d9461a879b0f8230f40fc80cf1082213406981951e0e063c1e886ed037a053a0c7c193031e3f320dec2b30ea9065606987490da230d401d8c3d03f212743a98c89037a3f34076819509661b3c18f845d04ea2024323414f9d7a2c2a069c7490da230d43e080cf109a210461e853b00761d4c24e8da71d3617bc9b28c890f36034c7e680ed09664d640a78e030a0a0724681414f9b7a39a43b240d38c1e18bc26340cf8e921b4461a803b187a12743e0853b0ea6468c38b93650f36053c25b84b301a603b40678fcd0c1e131a0a7c03b0e92127464486d1186a08240a7880b1cf107e60cd91251f9900ee3a486d11d3617bc2f691a30e2e1274644820d186a1e6c3e0853b187a1ebc01d822d03f607e40fe869b04b61d963b285a1224a42423b2cfff1b3a0f523acc64d1e0e41d4681425b99de489c96486ec80771d243688c350f5e30f43e08e9b0bde468c38b879b093a3d241fe80f70b42183c892819306c20df412d8d7910da2b44536810b00762c2a157c9e5055d1bb65568ab115122abc5558aa114b62a944da86ec8eab21bc1ec83cf1d2d1d4e36b89748c8b16642ce849901da01ca31ac31f0fca1a5423f85910a6d06ee18f845917a645540dd85fe8b9f173c5ab42799b921a44436887104f214541cc425b909a1fb44f691a504b618d48c8437f8bde0dfa1fccc3d20b1044e42786451bfe004c33e8f34814f0fe419a8897022640fc0c981fb014d1d3628c84d483db270455a861b02ad01a630e861b0b1a0d441a7842d03da0f940348174871f0e3c06d8d4710060d54193821107ca0512138cd1f03c9008e011802704e11cf65308aa307122c9420a832b0e6b26fc007473391760c5c4068d4c8e632104451472d863a180a395c32320dd1c8e2b885e7223219bc6e386b7063a07742f880128e370c8c71847078eb612742f385710dfe139c118804c8dff179c77e8fca8ddb0e3c4378d15195e0f943ed87d901120efa374cd3713851b8e18f8c8e8d9f115c410845a8d5b23443ae831f24d2455234bc2311fa9022630b80888c7f1c6c778454d952e036c53440e78dba1b6c073867a8037006c8d840c98a9a032486a454d8c7e1532347c9fd07a515362bf82fd0d1e) (ReplayFast.packedGroup 6 0x896201891f11663b62103c25b15ad05c62018b4681672b6c179888a807702cc3208adf016600ec1038ad702e210945514171831e005c56e80b30076103c17c8ad90dc205c41958a8f24e20dd419b822d14f2216c5dc8560840f063c00b8add016600ec20782f915b21b8435e8207154605c4547833710b62b14195881d06ea29e42b082251771081e0598425007502ce01d840f05f22b64370802d15aa270457080b305562fb456f888d1b0e304c3e886571dbe1e4c0bd879b0f5e21bc56b84a505862e220c8c02d15aa302c56240b385f22b6401d840f15c22a8c1038ad7016604c65f68ade816700b456a89c1111e195c32a901f01c500ee17c8ad9005a2b544e0803b15ae2fb456f80b315c21e140988a8f03222a8c71d8ba3203e12920c8c2ab0c6d02ce05982cc826300b456a8785138241fc0028cf51546129432b8d86807702cc16686e1003a005c56e820715460aac662870507b20644856803b026201c414b8ee5179e2a3a103cae1040e2b7c3d7830b054208b4218849f12ed0c2e016875319dd081e00b8add05f22b643708005151e1ebc29c92cb14f1038e71d84a48167038c3e8864d0fce02ca071c2f915b21b8400e802d12d6038c55181fb040e0c2c1aa835d0d022254188435d8c9a213c7994311831e2a8c56283110f221544280832b21ce04cc388882b15ae1da473f8a7886ab2a8c32686411e650c463cd8aa315be21bc85b83d9151e0d7c1ca839314c222d453c430b8dc2007470480e285f30be43fb86e116822fac10385bb09950be638a86e10eda00740168ae105f2103c4478f0710a216141698aa285f32b8438a876d05a62a8c3f2896a85a70cac20a818f005a2b5475e8657056743641d9429b81863dd214bd029093e1c441ae85a084eb174c32242718ec61a5a0a9c5d30bc1044e2b8875b106502f62bd883c8077364c6c5402d807602f4547868d13822344016879b1016054c56f81130c1e09c435a898103ba38b461e85ff15b62b5c6f4886f0de22b642cd8a3d1b6e167c1a190f684e300ec326827115c21fd4337427198a200ea0a9c80b101a23443e38c31176218f40f0845d0d6a0c1c0e485590025044e6ba802d805a183c1388adf19aa15c446880bd151e0014551815302263bf418e83ef10da20d43ad83970bb9054e2b8803b0fa24cfc2fa8d270c9a02ca089cab5002e2b7453c838d0ae229840268bef1956163c41d85030902351c2ed84e704321d6c56b402d84ea2b642b888d1180e09c456f8cd514f200ec05e8a8f000a2a8c089802d0e46096489781dd02a500b653080bd151e2fbc01641138ae2234401d87d10bb6044c5da86ae805b005c56e8ab5017a2a3c1c6803b0fa227045628503242e34ac37c861b0c3a0414016838e84eb15c4468803b0fa21fb42ff8ae103ba2ed435a4271817a2a3c66a8a790ae223441388885180e0f641f98a6117da2a8c55a8325200509c666a8a790ae223444e1831d106a1d6c3a78ad715b21af4670803a84772344719862681830c7c060413587b626fc08180e482430c8c86c403b817a2a3c090813515be09c411d86ad00762b6c3d786d3000a2a8c6628c4f0f2227f403b83d106762c4438841f58ae21d1a01dc03b03ea2b64090827104761ab453c813515be234405e8a8f000a2a8c6c28ae11152353488c86a5059107d6090827104761ab409a8adf11a202f45478745165620ac416856f063a01cc0028aa302ca1a3c7ba4107911a0ba40fa403b826a2b7c09088d104e208ec61e81e108ba1ccc5708823062e1e6c3b680bd151e21b430786b520421934334814d1cbe2b6401d8c07020e298211dcad704e204d456f818f11a2048405e8a8f0d1a27042b8828714f208640028f8715462b6c14b8ae105c6256c83f827504761174185826905361e6c84386f11ede21b441c842d0b3d0a6e415874f19ad08ee00b8add026a2b7c0c780bd151e27040f181dd14c2004c5d98533047509d64688317059209d4914429791a222a46bd8d4c84e304d456f80bd151e09c42b79139037909c61ec82710f3604d426c427187b204d456f818f11a202f4547868d138220ac418831f14f221c40028aa3227221bc283875b15ae086483f911506aa32bc3798587059504d609a812104e2234414d82b3052e1a94411845c85670a6c4688121017a2a3c37488850f361ec46188adb03c21afc22e831f19c50a6e468801715ba02f454783d907e62ec4551856f0f8e20c418f8f7314f109c64688271176218ec2b787c70d6a112c418427191a209c414b8c3110462dba14bc56f11a2365c3138829248d09c646886e9110a2604618407785520a8c03b801309e239a42c0426d802e347c56e4265819e2b5a11dc271028907d63bc877b0d96143429e85e909d504ce29486748243005c56e80bd151e0e0c05e8a8f03ea2b7c090856903e606f2090c8d1002e2b740998ae103ea2b7c090840f017a2a3c34692290f3621b4307888d111e193435a8323136e201c61481e31d3a003a0fac13315c20484207857124521ba46188be9130107ce21084ec826b27c456b41338242109421484270cde2a8c0098133117e15a42f888330dd22e0c9464133817a2a3c0b88ade8243048417c80bd151e15a441488230026365c21181bd15bd048609082f90cde482c5704121863e29e418e843f0872110400b8add017a)) (q (ReplayFast.packedGroup 6 0x2b540048a8f15460c94281806f027a2b82097c12f00d22a8c0208adf026604c456d413391661edc5d78bb116d2126c2e1413180122a3c19286c5107a04f4281412f80822b7c0048a8f15460c940168ad515c233bc3b18d8d15b601be3e986c5107a1c7472f841717461e142fb934480d304c4020c009151e06f40168009151e2b544e0806915c233d43c2804115ae41fc5db84a48083010455a806900de2b84016875b093a026c8038adb1e0e397a037c06915c200b456a860f00de195432b8041156a002454789c119ea21b4438879b07ca129456b895103ca150456d81098da6471a037c06900122a3c570806f083a223a037c02d15aa27046e4886d10e21e140a6869107ca04bc0ff4069805a063c0048a8f15aa270409e8ac5064601a467a8133021201bc091860f10da21c4349869107ca069428a84ce826715ec2bc864f0ca616a40728b6480df01a441b818f027a010455a8009151e04240378adb005a21a456a85ef1f962b5c2b28d351b6e41fc2044109958a15ec2bc802d15aa270453081091a02355c125824d014f039422991891fa501be3f38d13107e102c0208ab5007601ba034c009151e0c8c09e8ac5084a010455a80690c1e381c56d803b059a344c3f3864d107e16c4205856100df17bc13a4069884a22f40208ab500122a3c43688710f360f641918e07107a2b6c35d803b0fce1e44627807716890106053802d15aa00245478613008215fc4e0887107ca01bc0348502814f00b456a861310da14648db8069827a063c38a800900d22a3a037c83d0b161b24363864280833364438403582060e6a004c13300822b6c01a87e7027a10940048ac5059a140c0c0864d0bf100d609983ed075201bc56c80a7031e010456d8341005a2b544e08ae1176e1e144a881e503fe079c0b3803b260e298400487d10fd22ca472d81f31636328c0b78c5708c629e411480350496384a004c04115b600ec0998009107e05c420581691c5a1ebc07b819682d30fb441f87910f26151c27d8077011a2c6c8fb889e82cf2b7c0168ad5156a24bc683887102bb0b1c4a0896704ce0fa2099c06f15b200b456a8aa302662b845db878502cd04ce551832b014e2b7c0168ad5203e01044e0813d02662ad44978503217a46dc43690f907c21d32099c13d158a22f4551832b0012210441f806f15b2063c0208adb007604cc8548a610ac22d2c1bb840f049606cc53c41338fce10048b083ff167238b40998c76827f1244388400980de2b640208adb005a2b540048ae1176e1e140b38aa3066a0fb409f8b290e321e2c439413f80122b840538adf005a2b545db806f15b21e140b38aa302e20fb409f804115b6060c36986df0dc206440b482a3032e023455a892f02ba21c20cbc3ed066a0d941b08393047105a6461879502d238b20c8c6e10dbe1e3c2a8854f06a6230a0c1c873154505c61f6804115b607cc662863716360aa403b8df902de059436f8edc82cf01bc56c80a715be005c56e802d15aa270480f92cb01c6081a0aec02d15aa341c1638335138221cc02b86bb15ae121c6a284a503ca060c4b383b6827f2b840378ad9014e2b7c0c78341005a2b545628f071a2a30340fe8aa3260e298431f8108801301bc56c818f00822b6c4e08d130fce22f409e8aa3114a2b14195840f00122e44299845e80df010456d87e500de213489588bd0b8a45a46fc406f80822b6c3f286d90e2a029c56f8341005a2b544e08ae105a62a8c19a83ed027e3c1c0c881fd04f2361c20793070c1e18dc58d8cb300ee328c76e879118ae01bc4c280f70ff6115209fc041086a2b6a053c04102e22b6a020c02d00822b143b6834115aa270409f8ad7014e2b7c0c782a719e234d40cb8089125e18641ec820d07be10bc2b0832b16ce0ddc0f48208814f04fc56b802d00821afc562876d15aa029c5518c0d06562b8441e91490a0504fe09f815d15bd04fe372802d00822b141a08ad51382063c044813f04c60e4c6d1823315460cac80f806116ce05e4494822104121b343e682910a0607dc48e824d19d6059c56c4209a03e01840a2832b08a6082209fc01715ba00b456a818f0112010456289c114f200342b082250f9a04fc551832b16ce0822112c83b0a060ddc0678cd6827f010400b8add001a15845308a79005a063c5628ad5027e1a846978e911e0e109431b828b040208945b38e0720de17dc25642258946005c56e89c1065e0d8c3e88b6b088a2b62104c13f203e018423941978f4a3dc2030c7a5204501060308adf032e0d0409e8ae1044a096c42886d10e8a08243e887ef0fe21cfc02083ed03e6457a12dc34100c22b7c1128ad90696361453c4225805a2b545db80890eda270456b82a719e234d430c82c3028a10bc102c2f3163104f642788bd027a43c433e413d917a213c893813c80c3005c56e802d0eda029c5518197044a29e41c3825b00c236141ed8ad9020221442e84061918e2b84102884f16c237bc030425b8c9a3af457082050cf90896463840309b5029e46380a517da029a102c093005a2b8442784270449065e0cb8ae10946215c25c8ad8832f0814049802d109e109c0cb82259166089417d88a4832f081421384a309722b6436291830e3a092c3e88317117a29e403a8393199a14a40cb4205894612d425c8ad90d8a215c38e8ae10fa2081445e80091151) (ReplayFast.packedGroup 6 0x22015c02b0011042684f800881fb03f4004410188562ab206fc099161103563d78108817b1b841e640b7861e0ca405e40af98260cac05b800704b902966758703260901be41b90e480d30a5417a400b801623fa020d35d091100b636a8c10802f0ca4113400980822b6405280090d622b82004c009151e063c090802d15aa01a456f8009151e005c67a89c115b602248108157176e00ee059865503fd005e0048a8f00d22b7c00b802d00822b64052800515462b544e0876d0db202bc5708cf50fca03540a0886f07b20f940bc8157131e00ec716813102022dec154813d03fe000c1d985331842048c207806f002607340b281cb0d9e047406f83a6820300b456a804100d22b7c56c80a50eda00245478005154602bc57080d5138233d40a0886f07ca05e44c7813102660402098c65716e6222a080c03b0f0e010456c80a500122a3c0348adf005a001455180af0f66270406a8ad519ea2b840a0886f07ca055c098892f0c1e1db40ff8003076614cc091840f21ce3d141e0403b938203540168ad500d22b7c0c7804115b202940048a8f000a2a8c0578cf515c2050443783e502ae0f64098892f00761f9436c876d19321e443c9807704da0c8c86c81ff076614cc610840f1bf201bc0e683d1039611e4420810107f61d0a0a0c02d00d204c44978009151e2b7c0208ad9028241fc132414180122a3c0348adf005a063c0208ad9014a001455180af15c21b643f2879b0f2204c4497803b0f2609b403b8c9910d62b5406a8cf50eda27040ba815709aa2f0409e81ff076614cc610840f1bf207346b781cb0432084c080825116c904f60048a8f00d22b7c016804115b202940028aa3015e2b84099c14d086a3c1a098c0d500822b640528009151e01a456f802d031e001455180af15aa33d457089c1197621b44388f8d058e055c09081fe81ab010456c80a500122a3c0348adf005a001455180af0fca1b6456a85070c2e35944368ad70f3614543a287910d2239ac78388510e7102be2128d1a814b02bc0528ae0815f00b44438681015e19340208ad91116032e3e88f6c8167050c44540af815e072404a864d002e00b40348adf031e010456c8009151e2b5456e89c115ae001455180b31f0e086456d86d9014a2b843408d6505c641fc67a888b10a205e43e8893f061a09a481b824107b2466c03740b380122a3c0348adf000a2a8c0208ad914f202cc69c8ae081670024547806915be00b40028aa315ae02bc0e481a3012a19340208ad915aa27044438d650d0241fc67a888b028a21443e880b3063e1d4434a8861227201ba057c64d005a029457086870a6602bc56b802d00d22b7c0048a8f15aa2704447888b05e241fc6b28cf502ae2edc0ff40af805a02943438559015e010456c809710a244da052c06915be002454780050082029456c40af805a01a456f804115b200245478681000a029669c8aa280d3010456c80af01962b1406a8ae100d200b4098813303923af455183cb014904ce0208ad9015e032c56280d510a200b434384bf104904c60208ad9015e032c56280d500122a3c0168ad7118e04c456d86bf02661a1c2ff813d14f23e143cd8d3e827b0c7c3a88e808267231c0208ad9015e032c56280d515c201a4099831f1f060fcc105413380822b6405780cb158a03540048a8f005a29e46778f8515461e6c737413180822b6406584351589037e25e88510e86218413e827a81ab43bc33e40cb815e010456c802d0b4a1a0445980cb081e2cda065c01715ba0024547802d00822b6405785a50d020e0c191884d1382201c1b9810f021a090406582470486035421486830a664c440ff86bb171e08a206ac02d00822b6405785a50d0222cc59b40cb80822b6401680af0b4a1a040048a8f002e2b7456a8383100e1584086810f06460dcc42688b3138229e41cf80cb114a318c5e88adb03b205041ec83f303e22a8c147847c8197010456c802d0b4a1a0400b8add00122a3c1c1832306e6090421490890d0502be0208ad91b362b84034802d1d7a2a8c447840f17da0292034c18f00822b64016864d1b363c1c653804115b219340168d9b1e0e2b840348adb156a0024547802d15aa195432b89c1064643640ff81e7121e02bc41b86cd0d963f8c16b822901aa32e4161834e815f25840048a8f06462ad40168ad50caa195c328864d1382218c41e857505ca02bc091811106ea2d9444481ee815f2ad40208ad910a200245478a6121fe035c08081e916c901a6326804115b200b40348f071166111a034c64d00822b6442880691166370a034c04115b2214436c864d15c201a455184b9148901a61f9804115b2005c56e8009151e0c8c1c18069015e12fc25e806e815f0e0c42886d90ba204045b282410e861cfc06f81bf07a20f4c3c68fbf04e501be662833b07a20f3c0b782a91bf101a642886d9081e07cc743876a8083010456f806f00d2103c2128ae1208202bc56d406980822b7c034806f005a029606588c707e6225c0528b47183a0b2417f412f8e3e1c9436384aa80df00245478aa3064a04bc56b86bd00d221640168ad500d22ad40378adb025e2b5c35e8aa300822b7c0048a8f0b4a04c45708cef1e4a105c5d187850aea07044ae88c70f6212ac6988074826322cc4278c2516da229a037c069025e2b5c35e8009151e2a8c192883d005a))) (q (q (ReplayFast.packedGroup 6 0x4a14fc41b03c9091e2b88da08347004446885dd040e082c3cd87d101321d14595882d1056068c18e856f05e601cc0bd8540840b1d74468831f03ba30cc301417d8056037c14f81fb048e03c40808011040e1e6c20187451656068c1058449082a0ee41d8817d040a1502224c7711631100e08080df082a117a1fdd041037d0f2e5f381e886030e14949429f802223443cd843e82df1b341a9415b82b6109a0b0c16b008504f6207845d08b2078c0fe407d80221e6c03e90d1048d01f60798011827a0f2c224816f03e20a7c00881ef00fa06f40b083010e9210aa1e5c44902de07c414f801103de01f40de82c106031e6c18084810f9d0c0669d81f680fb08843cd860f0c2607ec201888280230a7c2248207002205bc0b0807d0602040201bc33b0026322c4f2803686ab19341d682830d2217fc2ae8274860306f43a286d1060221444fa8584860307c40fb82690ae620f43b7888a80fb01f40b0c449037a0a7c3cd8301081e1d2c368841502021c2461f849122720582180c301062b09a44474301837a032c44642578e961b443f88257062a191c41784c30e1106de3ae8835100a20b4183830107a60f3c0b68843193e06da14fc79b089206f41e58495040e06fc24b83f311060fec1e6807304620d5414f8477081e410223bc477107e300223bcc01108611dc1e84497889206f40b783cb040e07c40df84951b4607bc11081fb0f461e941058c6902ae41043c28bb7083607fa24ac0991632040222fc1bf2082081a1e5c22508be081a0b7c449037a081c0b783cb0202033c0df81fb08e20d2c00281ee88e3361411243cb889206f406783ca82c30cec3a286d1036e0ba40b043cb889206f41038099037e0f2c2de822487af07cc32443cb837e1e6c3ae818106760ba407e837f91164104326840f084e0f44200913885d31b5c700414185d205020c0c6d5092e1c2202ac3f300a905be22481bd02de0f2c0df416f82de11240de879b1106100c5d8849f0b4206041bf81e88303081c0918fff24fa109a054c3fb08e100de07e83d6802303c419181ef089206f40089077046a0e541f6832106c2368c054879b09ba00dc87484950e1208941038181094e037a23ac32303dd004622481bd0f3603c419181ef002211d4200813300e608d44e3829f08aa00b40464475802211240de80f1064607bc1f6832f065a0c84110820704161e6c62081fb0056037c23a84a90c321504108846309560f4400484270aa207ca255c16d01fa1b5c1168ee5053e271a23ac64d084e0a3c3ad816d08ea25bc36b80fc89530c8c110820b04f1129e3a2845e8907459c33c401181e20c8c0f783ed03e2112419181ef065e0cb40f48321037a0884103802b01be11f416081bf1cbe195c32a9041081e106c607801101f6118c33c80fc88fb07dc134903c88f313a4147447781fa1b544224471879a01ca0b2c8c318e6059222fcd85037d113e60981fe8897024c0b2871888931b94223c2470f361106463843f90fe21f41e68bb086ff17bc60a42b58dba49fa0e3c301056903ce0e380f3187a0dfa0e3c7070dfe1f140e34439821a08a2219d36919ee09b2073c6d101cd10c612b8b1c83771d440dd436f90720dba08fc651023d10b641c842c818f1754063419f80da067a03bc0bd00ed10ae42088c0861b210c186442980da4752004c60b0011109e303800882d705ac00444258bfa0022206c4f900111006315800887f718cc00443e98c0200220b6c16d001105ce0b9800887bf13cc00443cd8c6200221d6c67700110e9e33380088737198c00443978cc200221c7c62900110e363128008870f188c004437b89fa00221bcc67300110dd627f800886e313dc004402380461122090c383024106ee1c981ba8473026c37d41198ce208e2063c119018d0bfe3b48634831323440c4419f833e0bfa1b1cc6503f506de3ae81b686bb14442af435580e2187a1a9c0250c850cde36e872e86271d3c189402f8eae00ba09dc39302750c460148482861b1b4433d430b804e11da17ec07119590be6014844e80cb1d3c0324137866a04da079c5ef01e50bc64218bc885df1fbc2d642d78ec6494a169c393113503163a480c4859b01c491542ab8f7611c212dc02b04b50a8690681bc853b4c8c0f84297a48a037a148cbe304150a3e3028008850737b4004427d8c1a002213dc37f093a17bc74c8c3c84eb0c5c417423980e603ac9278e610471026604c8fda84e702642b5426d8132149a134c0990a11099e04c854a84cb026414e40f1813203c2008c0990021097604c8d8e84b70264141424781323c7a119c09924f5089604c8a8284430264574420b81322752104c0990bf5081e04c8b0083fb02641d341fb81322c1a0fbc099159d07c604c8abe83df026454c41e9813229aa0e4c09910a506fe04c8afa837b026457940d181a200220c8c4a70322485a0d2c24d1cb630b42a187e283230bbc3f1418f9bd21de45408af11f0a2a5a0c1c33b0d1501de3c980770f2105c63f1814b8382264207fcad123da16ba064c5890b160364241405580aa002204cc02b06f6052c17e88f906f60324559809901fe4b84215414b82960bf2063c671075a12c40638b9e82df18b400440e79086039a0b4c2430a3d059e2608d1481ff0dec07f416583f612a20a4c1490d45050632f8292827b00ac06f41338c5e) (ReplayFast.packedGroup 6 0x52c3f043e996ce11ca1c5d16701f635e200bc327002d0d7e1ba81de856b214481985cd097a0ad48d842d786e2002403ac07502e62ca214ec8510bc90a5e0048f67084d0a06206840684db3ac468b836483270f7c046415f8baa3f2c0af81930c1e00441f441df891e0a120ecc851139617220acc38d05f6458418e87b5071611820a3c769050104fe33891450119045e42186e10dbe3372045c35f108604fc338407582da025c76f80fc80ab015403a811704d20884015829704da0c7c0ac849706fa00bc3b4830504d60554528882f04a64ac42ae888b013201ac369808b20e638dc674411782b23354136409786ea1b7c3c8407584da0c7c02a81ef02b2125c1be8019005e1da4182826b00ea045c110815514a220bc72182532562231c04b856d03f6006c83981d90022001408083d301fa051c683829c83b3313c25f401b8ed20b5c13d807303be006a08bc1d9022d0fce68a822087d321b40fd43cd90861b7c07e83d487630a8c21b81f307d20f021c0c37b03e50bae30a861107d606344a242a186f610a4255427399321b6405e879106f60dd41b881f3002644e40c1419b8676276a0adc6d90ff2129a02ac26d00aa056424b802f805e025404b4055870600ac54e8a9500aa09cc92b82eb24350156136838300562a7402a83d906fa125c18f8c4915220564091876d02b60a842208a9b0f0a2edc4a8819b06d307044c481e50c26341c163815d0f56407c1528d5282b709b41c1802b153a01541ec837d092e0c7c6248a91136205640ad829d08822a6c2cd86131a0e35143c28bb70f5207940a282b187c605720adc26d070600ac54e805507b20df424b831f18922a444d8815902462fb454d859b1a8a1e145db81e50562056c3e88d3305d70da444642b190da2e2430c82c30005056e54889b1024621ac3d482b1028a193403c817b07c617645448edf01d220fc36f852281d31e44205837100e501561c189b100562a740ad805501d20a841758a9107022a543ef87dd17da2a6c2cd886f10e22edc3d485248703056c136849700ef012c2f7807685d709b40ac80550fa2375407482a100aa056c1c189b104da00ac54e84970ea22a543ee8bed15360bac54881e30bd610cc468840f111e19341c386b285d721bc4388bb70f52186425240e984da1d7424b815b02b2060413682e901d201543e8838300562a741be831f105a20bc46888c70aba2a4454d88710c1e1684802849f151a01e471b845680ef0194017405580aa0e0c0158a9d111a103c219405582b60e0c0158a9d02b22c64544807700aa2a6a03bc38300562a745488b19151226c40ac8497024621bc438888d11162edc28d860f0c32106c326865503ca000c2a087a9084e09cc150817316521b4c03b419d867a383c0ff415b853a09b41c18159092e0df418f815b18922a4422090bd1535056e1c1802b153a067454d8bb107e62a2420a888f0c9a0f340ad8e14833b0a741c1819d217a2a420d7c88b08761a420cec29d070626c40158a9d092e10cc46881e3081e067454d886f10e2183c28d861d03fa07cc0e18a89111e38541d88fef111a304c0d782eb09c50b6620d841d000505661be826d092e056418f828980961da466482d90511062660681f682b31ebc136818907024da41c1802b02b22a740178de4833709ec14e415982b209b43b18381070609b40158a9d082a2a249b4818906fa012c18f8c3d005e05540ef83f1116d05661c083830981006e2f1804b095e045c0ac80130036066c45b44c18056223454e4381831209b41be81ef07021f0461e81fb03d213040ef831f0f361c32260c1f3097f00140804117822e12be2f18e8288f31ddc307847887f70dec14741898f3609b41be831f0eba1f0461e87c30f5e00ac1fd84af03de08841c0818903d112be136831f06fa4da41c1818915210fee14b827302f609b43ae831f07f64da41c18389153612fc25684ae897f077c14b837d151a115e6058c0d081e2a2489c8456895f26c454a8de5011221bc97c90fb176e0aec00143fb86fa07bc1c081e903be12fc25784ad07f512fe207841508ae44e408044af8d1a0c52256c6d11ce512ae17d84a986f6101e1cd828e84770dc4147419d91a22ec420383f3186206742b78dbd2332164c11d401b9432006a253c37b0f210c161358769063e0c140aa87ef005d025e3b4831f012e159c6df8154892f4da40f7838103d112560f983d088ef03f4213445f874e175a221cddb0885111e18e82fb871a0e3c039420389ca155c8ac417d83ba17fa09ec3a70736004a060c3a7165501f646880c0802300443cd817d088e01f41f6875b027a068e1c6838f1a9e068a09ec75b11a208142b881f5106a0bec009839b0aa60a3a03ec01102fa111c468879b03de0c8c23b807d071a0e3c89c8073063a068c3a2875d037e0894125813d06e5068e4688e35106a07cc923407d83de004403e81f1034600e410181e883fb15a41cd86b4834700ac06f81a3083a106c20781ef002205f422389f103f62344103820b0f360f641f3854103ca14cc0fe81e30592004c102c173074e109a0fec8d108be004c10281dd03fa116a22fc02b062e11640fe8257036d068e008844713e207ec01580df0346117a23bc1ef11a209b41c0875d063e07a471a81f319ed117e015888d01bd05be365816e88931d1458e44038592)) (q (ReplayFast.packedGroup 6 0x47b420d8ad0804701540118049156e2ae40548ac1151633d46b289b920fe055c49e817511d605140028a9f008a29d41e182e1008e200c1d086f30e3602fa011c0a900920a2401189c915ea47745718c6910e20a9c43683e50eda00ac26a8af70d5214646a98cbb1f1a2b242c7843501b62bbc4a882a48047012414480230056027483f80dd256e014c21640dd907220ec108409d815227645858afd15d61af46678d450646129c41e90a30cae26ec65d82df200218540a24023805602a4024828905ce4adc0118c69000a41fc029883d013a10d4153881b0b0610da029c8370d86014a04ec0a91a4a4bac550886d054e1e6c037c7e504e5008e05482e70046012495b828916162bac0378435022a4d6c5368d2d107a433409089bf0426086c172802903fe0bac7c6406f81522bac58591ed013a2b42011c049256e0a24011806f086a177421e82b080df41fc66783470992014e360805306a601bc1a8402381524adc5758a85253a333c130834d1ed2351c65a8cb901ba1b0478983a100460afc1a942e780920c8c14442b19a0e29ea144c0a915362a4468380a91536184c0158a9d1f1a21c454987a90bba32ec4d8811f151a10d454a8d45094a0794158404980aa0122069c31f073e0a22024c04901a607c40df81bd08ea0b9a197c5770622163a173c0a903de07ec83f80a903f607bc63480a90d7a07ec1058f0f0aee15d42438175199e089a108cccf107a41fc63483388093012454580d30a3a4c8c55c8abb179a02a456089b9040741fc0188d5d10762df417341238af215ec05fc05f028a255410884891a410126015804880eb05b4716807480930124069832f017e2b2421d80a915ea31a44e48a6501b6048c30782fb10da0a9c2c782b70eda1d32091c397268d02fe0548af515de27242b98c69077a1b1c36483830d52357c02f835312aa122c2c6404981a60cbc0248203017e0e0c268838301a6312c83f8c69087a048c35e803105cf347c25241238bea15c453f876900960b9c27384b1191a00e205fc0a916162bf405486bd13b216941c18123199e00c4191883d0aee0b9468f80be84070cbc024838301a6080c1ab44d193ba2bfc35e842d999e0d1a101cccf189610f410186bd068d080e2fa857114fe1da40258203050d0d5e05480d315fa1af49368d5d065d012619780d300aa10b405489d914da2bf406d86bd064620f47b48ccf10c615d44c682df0432086c11388e7009236e40ba835720ae163a216cc4b0859132e2ed8571266e1ae4353866888db3eec65484a4885b41fc6348ccf068e20dc41c86bd00a643e42168a66868f41fc6348487028a0b7c41e833986520c441a386f2865f2a4c54e80d3152a0cbc19c843b872e4cfa19cc0a901a62a6c54a8a93065e11b421d88d119aa0c7c143879b1c5a1f4459481d7067110ee06985db0ae22a548fd8a93009a171c97988d109461f4426f84811b6e1e6c4188b11062e323421d446d81522a4c54a8a9b1a8a166c8fd89b10bba37941538b8910de2234445871d0c3a0b0c181432f81522a6c4d88a8d05fa3eec97e8ca9094a1ea47b88b88856b183c0fe40d3856a2a2c069832f01521f94560874f0ae2234401c8d95105510f610c8ccf20fe31a44ad8cb9028a0c4421e445d9952053a220c6a9067a32a40ab812103fd0ad619680d308da0154265845d01520ad4581403f807e0e5c2e642b581522bd44ec85df08822abc1cb82b48997132c22e80d2899702a42368ad126b60ef2236c0d301522a6c22ec2a70c1e00e2069c02b01a510de1918863107a02c46b9857509dd0cbe054832e81a71074069442d885a0512219c3f108b9034e38a80d3065b23443f286d90e9e15c4715865d0a6a0c5c03982fb03c226040fe840c81a702a419680d3065f2ae455e843315821e747c28a75216e011454f40d3865e034c57b8b050dce10da069c5dd00aa21bc23083e507ce0a9c30d814508da299456485730216034a236c42d14d21ffc52f442d81b635cc16f858d085a132a197c0a926b649b46ae432d81522a6c4d884d3152e2a2c52c8a8d05fa177408586a9135621bc69285b306560cbc196842f057611b43be44cf82e6081484782fa899720f44d5832706520c42220c6bf199e1104792445b83e6004c0ee845a8993412410c8cb4887f19543ec888a880b37a420240d798fa3e0c70d404f81b632ac30886150b1a035c10d8357009e33fa054c8c7087e1f2461880a9190511760f9845c885305b41e043b18da60ec41bd842887f70a0c1fd41698b5615e42bd8168813b15cc5db809c87f70fec2138173002500a675e864d0051131e75e8ec111f62a82063c47f1082031a260cbb5051d12f6420833b0966330a203c1b506d50cce4b688390666331c1148485080e34ea17eca8b0ae62a3205fc90d03fe044439540ab815602fc17e88a086df1b141b744af8d56095c06141718a8a05c2253c6bd0f0a333c41e82e503fd11169388a8086df20f41b788630f9a111210bc6bf0f42085a24bcae71cbe2b9210bc2170de10dae1ac836a805338741ed402785520a0a012c029004a009c8ad89b088c30a444d84457980626f2220ccfb147a3cac16f8144887719a499b41f58fa207d221bc6bf1ab910ce55e86bf157110762ed84b910a20e5c2e4441b8ae60272206c3a70025043e32d810f1a85101e93586208297) (ReplayFast.packedGroup 6 0x351435e803115d62abc5d18199010a246449c8d410f060f6c82080e5849a01a205ec0a919ce2bf201dc0a91616351435e803113b22b4401d85790af6383c072804f8b5630b201dc6bd107a41f419480a91616276456880ff19520c3a012c02b004a008c027803b0bba000c6f4868d004615fc05e886d18962e2482b85a310dd02f601d8003004615fc4e68a9515f21a3423d40b7870e0e5c897403b8152000c54d8025004602a43468afd0d7a2c2c6a2803b009f0e1c2f3828724c62ca201dc0a915fa2c2c01889d9248216dc445888d036a0eec72d80b6804b009401d804f000602f4011404991a22ca4415882d0ad2012205ec00501da02f453940ed81da08645e18481070e179c2cc40ed800a02f4554404f8076008c0278a89017b23441c38205225e09641cd86a70025013e54e8003152a4b2c538404b8c9a44ba01dc02500061a34011857f007617746f48f85135a11ec540403b8bba000c54e8a95152e29c46f28d331116063c12482451b6e27e44378b77111a0eac28540258152000c57e86bd150a2a6c346933b007602a454d8a8515fa4a745e185190eda00944ec8252804b02a44ec80251e82113201dc0a915fa1af458580311a8a276492085b71116223480e81b5016e0eea017c5e70e9e15c402580dd1dfa0b6c16a88330bfe07741d140038056000a012c3dd1ee5000e0548003004a2bb44ee8af71616013c011857f005e096c0c185dd160a2b4c43786bf06460f941f3883d1b76185c091402f8152000c0128aed13ba2bdc585804f004615fc5439227043241fc67a895b02ea240c0298e16804b02a400189dd15ee2c2c02780230afe1a341c3800508f641fc5588b05004a096c3cd8a8710de21b44ad859e804b1f940ad8097193202f420684768007013c01180250006060c054810715c62bd44e48715159247849488d15032a21bc70781671b920f944368c0b0242052c30b82d90a86424a001c025009e05040118183020e1184002907f032a21b4437860f07ce00bc6b2814502ae2edc090800303ca00ec32a8c131116103c2a1909315422b3403787b31c5a04240b68210805f041c002819510de0f64436860f20fe1184011857f158e167c68f850d0a2e0c8c5528751004600bc5318b4b0216103c095837715ce090436c87e500de38b4662835f0e76191c25e816d01da11dc9338b97008506563a885dd00a61b645528aa12592070c68a8c0b005e131a0a0c025020e008c0a081838ea2182465384b9177601642188282828302a43a891ed11161f4401780a915a229b41b1839d1de104ae35f8b770dea1df43ec82130281041e011838703290096011804f004a29f40c18cef154e02a457a805315c615fc436860f0c2e186443783e5025609ac5788d1f016702a457a886f07ca21b430c8617139210fc0598143020e3b4a095c9c9031a242c0bc893f028a2b8c56491e1029a086c229857b041e3fcc07082e1025630841df421b995230247694025843600941308155004509ae03783fb0f6638b421082a9085109860548cef0046013c542929d155e09ac99d8f6f10724d6c240826100de033471681330b4109ae0548aaf13b21e6c037826a804b086c677804f004615fc13f8289004901061a1845310790096437886d031641fc012804114ee08644ad85f31c2d0106437886d031641fc02086f71ede1bbc109834314f620dc3608d65195211ca020c18b0a2e167c0ba865112062e2c0204289a0fe1c543cd85dd0f3a1e9c3f28273154a2a8468792c914e62efc6e48d15029a05e449f898f05c204c43f08003184204ac5f0427f8152086c677804f0e2a4a7456891ed1116053413f933b106e1afc6548c09029509fe05487d1155e27643cd827304d72c0c3cf8253864609fa10dc02303070e1c0254155886a18242ea8bbb054e311480d41158306004a06ec8d10e9e012c2b88fdd1df9013e08a8a9d0ea2098c18f80a9152626c454d871501ba21b4437860f0316013c5488617176e055415b82c31c7634d43788a89152e20e43f2869521b209cc03983b302da042420782118f0e0f02027c0a9153621bc1ec886d152626c438a80230afe1a34468804f0d7620e426986bf136e43643f28695076614d4039840f16dd065612c817d050d05560ab842f12560cac20a878321b20654128411581522a4c5388a9d13622a6c38a80dd10da21bc30783d9031604546778a911512185c5db842f0586085c1718a9707661f9420782731c5a05b44bd8108822b02a454d8a9310de0f64436860f13621c54011857f0d1a234402786bb1072134c35f89b721b21f941d98415151209cc20582051c5a12ac00981e1059103760548a9315361c543cd85dd0f3a1f941398a890386034e20a89b7056502fe15483fa80a71e6c03785dc809f062c378905705860b2a025c74f0bce00e4931804d0bfe01947158049862e004a011c055004601240f880a900a606fc0fd82210c2607bc0de80bf044a1da418f804f03d20c14069804b04d60e7c0aa8a51105e332412992b120e615746e28ce8809f06f411080db009e02a40fd82210c2621c41f28c69037a35cc19740bf8d7a184c79c82191ed220ec193832918d20c442c4405380a607ba017c0d3005d014e05481fb0442184c0de8053013b10d4153405381520c8c0fd82210c264bfc0fb404781522bac5858bb713b2)))) (q (q (q (ReplayFast.packedGroup 6 0xc8c001884501f21c4424f80a71cb23b9412f8283056e490c23b814501fa4474044840f088903e610689fd206e0f641f2814507aa141c07e816d0455019e24e875b0baa0bb4033871720863a6464280f9108612d41eb823883032aa45398d8501aa2aaa02bc75d0f5e015c0c0833a802f03840da8e5f0245002e0018017153a2a440058a8d1a2a03546f240e5952a042454481c324b610543c183db0eda3fbc0724219849a0a520b3c0610112055a00bc003002e02d4070800b036a397c06a81228017002c00140a782da04cc14b40a38fa60dfa033c5d901463a643b0401780061d74131849d04f6026c0058291002e2bfc5768a6f160a2b4c44e86c50216355c1918377107a2d9c126857b014d005e0018017001607243ae849d0ea60c7c03388430daa08e407e82310e021d64447888b081e1f441e8882f0ada44e2033c49d0eba30d43878845187a083419081331f9e0d42011d0210289005e3ae849d0136002c1488005154a2ac455581671541002e8068067187a09c420080728007000c005868d03de06f4088820b004615fc00b847b040d005e0018111001607bc0118387007612fa005c02b0006005c0fb80df044206f4011800b0432040408881bd1aca07bc0118229048a081c51e820b19ea050e0a181448453014c0884219843207ba005c1ef022206fc0058229048a092634f8206848b21b4307803a845304443d387a9041633d40a289510f0a383c0f2422385e639dc0f24143976e050c445888d0caa0a7a10cc0050221005e00181bd0046005c0df8223040e000c0de81ef0222008c69a821903060892111c023002a000c005421f897e0442054c0a904cd086e05491e8842702a4658421181524b62107c0a924d9080e05489e083f702a49ad41b5815247b20cdc0a9216906560549240832302a492a418f81524baa0adc0a925a105060548d40826302a46ac40638152018a095c0a9214d049605489d8824702a45814111815207ea084c0a91535041e0548a6c81db02a456040e181522bf205bc0a915d502d60548b0a816702a456840818152192a03cc0a915e901060548a84807b02a455740178152037c0fd8715002e004410380990d7a36ec3078e5f0c9a4cb414740178016005600b807503e60de4076400b815207bc25f81fa800700ac00a800b00062a4c01180a9070e234457a8af7000a2a9c01d923f0096222a01dc075002e009e1c08008804b234405b40158152002c5718af515ee000c5498023002a47845648d1524020014553888f081e005e05e807522720f041e882a3067601cc1ba8133001100560058ae30152002c57b8af500062bbc3c28a93000a2a9c01185a51392005c05e80752272260c7b2801512a226dc35d86c70d9207fc11480ad0222009a00bc0a915ea2bdc91f8af10bba222c32b80b2802b02a40058af500062bbc54980230afe3d9400a83e510de0b1481b401581522bd441e878512a226dc0cc8fc303fe24944838cf51da6185c4368515002a087c5f080b501c215f423786911aa6041c38e4015807a1a42005c02b0152009400180230016005435e8c4b1f6600ec03c8aed19ea35940a2808115a6005c2df86f110de084c020401782f2263c0ba86bd0afe1db4091883d1756064400b408198960c8c04080b99852093c2aa40818d7a20f47d98cf51aca05e44c7894b02ea240c002857f01022d7c76540818d7a20f42d28ab10eda020420781f306e6201c299824d01721f8c59d82268103020420f8373100e093405c822700ea02f4231819a81031db45d086bd01021f8c9a1871c80f3000c6258078817b10043d982d680f31af4101403b8016005435e80251f66000c62580230afe2a7454880311a8a00ec41d80790b4a02f480f861915120a9c43883d900ea260c4db81ff033204244928fc304c6087437984690afa02b413c811186ea193413e4109907629c42e3824b06ee11bc05c857c80f31af4018859b15223ecc03c8dc903da017c4dd8fe4807700945488a9d002a000c62586bd001620f4190803b017a407c30c8a89054e21c41ec80ff80ea0f4463981f3050603b61bd827c817b2a7435e8fb315222edc0f6403b95221af47d98079151a372423640158016000c57f80bd004615fc0018025152a00ec57285a5024241fc4e68d6519ea055c4c58837002a04c43ce8a41081234d200ad07f139a359467a818d02ae262c7e1892b127a0054128890d107620dc4d18377017204442be8e311f1a3084377812510d60d3a00ac83704323e1c1708f85206e0b8c098801510d63e3205ec0230afe000c0128a9500762b944e680051aca33d483f8aa902ae05144c58323107a1aec6f486bf074201d409880270caa04844d140279116361c3e880ad06ea1e64013827c8077273457291eb159637246b2907f029a00ec6e4907f1aca20dc091403b9952135a005c0a9004a000c011857f15362bf45758b0b0d7a00c46a2803b0b4a02f441d90a301da0ea44db8199038202147e1896512720a4c07f876d00ea002c6db84690afa02d405c834f100e0f64207898307a602b4154837500b70a0c13e400b81521af40188d45107626dc0e0898903323f0c4a2890b214627643d6805b20ae14541f5834f016a088c005846f1aa61a446178107824a222440340ff81522c2c58192410b6e11bc28740ed81522bf405e883b2146) (ReplayFast.packedGroup 6 0x15c05f8037003a2b9a02bc0b7000a2a9455b8c69138a1d14368805b15ce005c00ed021158e2174220400f801e042405a81250006002c3a286d1005a03b400e8cef007a02fc01b8123016606d41078063067a053465481e706461f340868b67044d007607680b5024a1d14368805b0246007401e81210646005c059820f00c62d9c0ce87cd0871005e42886fd0506005a00ec029181a02ca007c0030016003c02b80bf005a1d143688037003a2b0c1018a9d160a1b9c2c5887110da1e8c1a282c702de20f200ec01d01f22a2a00ec09308c20072049cabd023e2b3201bc8511ce627d40f9803701260eb400b40bf8fca1ebc13940578006002c00780bf19de489c02b8d7c817f1aac4fe8f46801f000c00587450da200b40078ac304062a7412d8d7110e221b463483e519b22c14558879b0f46095c05f89dd0dce2b4c0d387cd07d102fe1aa8016801f000c18f87450da2016c007804508c2184c683811f0f36095c0d7864d002e2b3400e8a8c802f39cc0f9801302e609f4213819f0a420202007c00f1512407c00b400f977e003a02dc7e50f5e09cc2578f46805b002c011c0cf0005005e230800f15122a5c5d18b1900c2022433f400f800a008a005c0030016005c677800f01be07c41108111042204043d786d3044200b40fb8315039e3452016c075005a0fc489c80e906e21fac02d402d8302028c18b8282801f005c00580030dca003c57f8ac3016a2bb44ee8203153a2a1c9138c6910da21c416383d919b202fc58280891c0e470c2a0815705be0b3c49e91c0801f005c677800b0006049c0168ae5152202dc4e28aa514f631a44ca86d30f5e417c4a88d1f042a0c6400781e5028a1aa4563402d802e000c072819b02120384020802d0f0a049436987af0646092c9388d1f21b2103c0e0811512ba1f4411e812e81cb002c00b812700061b943098d07025221c41ec814301ca2a5453882791b0a19340518a9681cb184c43883d9058e04a43728cf5017e1b9407241a981b6295c2a641438c2621c468382c71f1a32ec0948cef14e64ad45448d8519ea135428c8d530b12163c41b80db069206a41524127951603b44dc8ab7157629d467a87852422254468f821516ca07940a283c71236185c137886d1aa6049c0e940178016005c06f81f1044204440f78003028606c4108c0111a0d06c618f875d0da61ebc19181b104d20c5444581cf881e1f4408a41b18f5e1b4c0c083d922720d3416b820d0a561c4a0c0c0750146260c1bc828300d607cc3f583088287088408886130465005e00580030dca005c57f8ac3016a2bb44ee8203153a3ed45588c69042221c416383d919b202fc58286c50a82381c4a3895f05be15d4126837316ca06c420f80830fae0a3205fc76d09aa14540a18690803703b40028a9e802f002c00d8045017e115c00b8ae5152202dc563885d02bf32a46348951077a357c0a74017801602fc00d8045063e000c3ae86e502be005c08f80e51519057e22b87af02be038405981b500c6302c0a6836d039d057e3098871035e0f640a1c64d014502fe00d800b008a02fc0a18ae7074a271405b8a9115ca125c4468c69016240840a2832312a2381c18182df049a1c9a0a1c045017e2a4457280030da61ebc4a88d1f001f169403a800f081e04543f5828307f60604051411580ea1c143c9879101d2025c154837b07e2045205fc31f00061d74372815f024a03843c280bf02461b1472f90410cae050a05fc6d30f5e01d405f864d0146109c0c0c27d0a4244e205fc88b035e1f4430780bf0f25057e18f8d070c2604a43cd8cbb10e23e340d783d90c9a028c0728a97152a1b14820814386d61c82072cd070c2621c41638f8d197604a46348143003a04a430984d50a32354c4a8858f01b60a92051c07504fa0dd41bd833b0929006e00580a3003602b40728a8b021203e608f8a8c81cb0c9400280e1016606d416e80ec815b2a7c01e811f1541028e54880b7000a2a9200dc01b01462a5473d8a888147028c00281951631028e01e8057936a008e00e8aaa8037002c00d8a8b02122a54544861319761e1420b8085033224e448c80e48037000c3d786d300360c9400280e10f0a2e8c20b8199123205041ed8b191b9e0bd200dc0030f5e1b4c3ae8a9f02b6026c38582e9090208c42c78ee901b60dec1b88a5b073e006a005c00b000607bc02b8cef0202037c0518101037e00541038221022207bc105802280af06fc11080df043e057c0fb82490392015a011c785176e088c67a80890045007667a80f88017002c001801d015a028c91340d5826601ca056c003001633bc00e8067014707243ad849d190a3d2442186d5047203f44fe823707de0f52033d2c911160354998401d801633bc00e8a9d152a2a2400a8a971bca1b14979401d8016000c00e8067244d00760058cef003a066c0708041002a00b66c28122803b000c0c08015132a000c0c08015003a0a443cd8cf5028621bc436878507ca185c5db895109c500760018181002a33d414881430f0a2edc4a8801d03ca0cec2e7802d07ca08341e381450112437c540401d82861e144a88bb703ce0c8c00185a50afe007435d86d50dae20f407e80ad11ee11bc0518d051501050e67a8af901f340840448142803b000c67a878506462edc4a881e501f200740168649081e49c48208a8081f3)) (q (ReplayFast.packedGroup 6 0x1601a868d000e017c57f8ac313ba2ac400280c680bf00d434685a500be2aa420a832b1c4e01fe86c8c1300fd017e01a859b00be1a34625859b000a02ea02fc0550d7a3ecc6258035000e2a7c002886d10de1874217400580060e5c2ee88d10bb615c400284cb0d6e03042288158806b0154003805f15de2bdc5718aa713923c0455c91dd082e2edc3c2832b0f060f6c3e9887106d20d6401a405f800e020c57f8ac315da277455886bd1ad6407c6b2832b1f66017c0a280b9107a26440d282de8107001c06d8aa915ca2aec71d8613203e2edc6b28f8d0656020a06dc0070b4a1af44968d451f6600c4057800b1f5a0cac03f40c78d7a121c05d40c18f361774594883081771af47d9886d10de36dc1f1859f090a051462f8442815f01545548a9f154a056c5538d451a0e1e14438815d1976079203fc9b70775001e01285a500e2001c03ecc4b00fa01fc57f8aed17ba2a1c75d86bd0656359480f8f39197a2d240ab80858a860eba03fcc4b00fe2bbc9658a7c80ff38ec03f8ae51c4e359480f8ba30656436432a84e280ff38ec00592cb14f501f66258aa9156229cc5528aa712a23ce46b28bb70f0a12940f2861912ce08fc4384071824a038401e80b500f202dc0a086bd065625444468c1320822e8c3c183db010a066405781351272246471882f505721bca003c00700d5015e0638033880241a2003c0030726098c2d2800700fa20fc420847f00e210041b8805b0476002490285b90065001e62585dd1bd20a9c94c805510de0f841f1857f00ae1bbc3789057064238c41858145107a001c480407d80060154625839304c615fc3b6806915fe2bb45ee86bd0656359480f8fb3107a06340ba8179028a3f0c4938939043a2e24379879b1c62018c48083d901764af2034c76d189601f45778ae3082e1e145d1832b0f060f6c20a81ff049a3fbc48a893300d101f6001876d0afe38ec03e83d907c6045c422832100fe2b947138d6517461954041d0d9134501fe71d89b703d901f671d887110de146c03e901f001605e4713898f0caa0cac86c87e1163101f6165807b82fe3852035caa9136a2ac45528aa70d7a3ecc0188bb7094a05ec30c8871054e0f64716806380060e4c08b806310821ca423f83711bd5018e0018393022e0c7c42286850ce201ac1ba8deb028d016e20082830475015e0018cf915f22c145738fb3001501561a0800280931b141cb8048807f4bf422e402d840a12a4009401d8cb61064447400380aa000a005d01f174607b2001c02b000500160ee88d10ae219b42ed86b68007000c00e800b000a008e20e803f004607741d3842302e6133c0e5811d0675008e46887450bfe00b40f08022807f23440f1802d040a0e3439682fa805b23443a285ff0036008e61e882b105a15bc6a7401b91a20e3c1f881fd0805001602d801d0016001400d8a8d1512000c0168a9700462c9452c4023951a04244d8800300ae2a2c17e806125fa32a40a784151e45006e00187450da21a342d2801b14b22a240e1841521b21cd2002c00b000a007200dc8510bbe00fa002c003083a0014059801b020e0504680401b8ae2234499f8039074e0e3c17d85ff07f10016011841d000600b4002801b08ae31a45559215154202c4810814508ba01fc041822280af0e1c4688745209601ec060403f807e25ca016c7450d561ebc978829a803b00b400e81bf01be07bc02b800b000601f404c81f100c607dc03e820700221b9407281e90ae61b147038bfd196e1ddc19383290a2e119c17c406380fa004410381f1072e018c0f480db0d8a4be43bb828b09d20a3c307838f05f6162c61e89c71076355205fc6c5009311e4436401d80ae00b4005800300922a7457f86e500fa2c1400e86c5150e00dc56986e71c0e0c9c19491c317561b9c56980b515861a340728a6f255e036c5fe861b025a0be42358b8a8093012402b8a950016000c03e8a97003a4c6a024c057005a002c001807d009227340708af9157600dc56585730d520cf463490211952088c0a24049805a015c001800b00fa007405f80490dca039407481070166083c02081950246036c362821b107a04c47f98329242e145c17c40e98006002c02b807d003a0394026802d00921d6c2b880bf11a21b940d480e91fe636145668a690ae61aa46958bfd0c1e120437c84e1020a128c17c8fab242e19340fa8981187903a605f845714ee41240af40e591a24cfc0f1803907360e9c17d82cd002502fe53a8d85157901f636987af054207cc08a8b29040a0e341d882fa803b01f43ae801d22720e3c61e81a280c70e5c46881e32502177c359856f0ad20bec89c81f320b5015e02b805b857a02d202bc049005a002c001805b02120384107803d001e4874091400f91a21d6c2b887af001e091c0ee83a7063a015a02dc8d100061d6c2b8805b13622a2c54a8a89151a0bf497e8ca9082e053c15b806105f62a5c00781dd074e1ad202dc005242a2aa44da8aa102be2a7a02bc2fb0d6901260058003006f23441cb9337006e0e3c61e403791a20e5c99b8447048d00b600580f30005007618f807d11a244e40db8c3d03c207f4219400f8f5e0122005c00f0222088401681f10006002c00e8cef020202fc108401d822208840f8800300b60842007c00f15da271405b8a910006002c3a286d1005a2adc0028c69154a) (ReplayFast.packedGroup 6 0x1fbc2b1882e80b3000c00f8029063e1d4442884b90306016442186710dfa39cc99384c50506386c0dc8639027612341ef828480b3000c00284b906fa02bc18f875110a202ec04a80b9038a36440dc80590c722e9409d9151236a09dc904409580060c7c04a82ef213a3e048d68e6104ee0c4a05dce1b09720de41d680b98bfe0fda057c00304aa196200fc01f0005026e0208391020d00a6002802900ce01b61c481068053000c036831f00522344002837d00ce46bc3af85710ed2026a056c00322c23a8c6b48dbd060e305a04dc86f07b220cc51c845881230e2452e4029800600a4036c00500af00347774043800646cc03680428053000c01480050696019c8d7805701030e24531405787122e8c80f8a67135229943c280e2809f1d6c727403d80ae000a014c6eb00090076001839301210016015804f003a001401e80b500e202dc6068b19019602ca00ec04f010200f400280ed00f202d409280290d1a0cb420e812303f602cc1078d2506620cf400e833305a23c8c0ff402981da01e405a8029008d020602780b5000a026c3cd8081005f234401740818006013c03c857f007a001438a80b7174600340a0832b010230341ed810718263d5c86c8ebf020611a40cc857c8137013c01e80050136335406e409b816a3af43268ca70369025e0018f770b9603542d0408b881e4b72042c05510e2061c2c7408382a2000a040c32b01a501fe241800280fb08bc08c407b80061b44952407180061d3c36892a5187e01cc1c7807c809f000c002804f001a15c40388151009a031403d879b10da183c03ec0030e9e1b449528c3f00e60784468806103fa17fc0098317022501ee001874f0da24a9461f807322c20bdc0f08b2b1eea08b41ad816305f60682038c003000a013c006832d0bba0a9c437860f07b2017c026806100d31d3c2ff8b2b1c5604ac18b831d00e6004c296899680c323440ee845e80bf000c143817d1ad100be001802f011e3352027c02b000600143a7804f001a0004030805f00d201c4368815100f601f45928aed18aa2b0a03ec32b15a62b1c9548acd163226fc179854880f71d3c3f286ab1e8e1ebc04d820101862dac261827480e301c45928aed15ee2b0c10186e705310186001804f000a1d3c42884b9086a01843688f6d02a212b461f873f264e438c8b083371012203406b4061800a0a9c109802902b5013e00180050e9e033c006804f0002017c034807102160cac5928b4b20de2bb457b8413203e01ec15385dd160a185c43786bf00c20eac0ab87790efa14fc0ff407ba03e442c12087e504b6191c9898d650946090c2d98453106e3ecc0a2407195a62b1c56483c51c762e8c6b2901f082a43640ab844e80d329bc5318c0d14bd017e5588a5b25922a844458d2f1de21f4425182ad0b55013e0678154800b00ac002403f9f6610ba01ac03f000500160018035016a00f4070800506963fec0204035800600d45588aff000a1b941a58a870656013c02f80370dce381c0078b0480bf2b0c125832b13ba2bb4109927110e221b4208841307c60f8402f84d50a2a1464348858902e24b9a02fc1672306021490d404f80060d2c0798aff150e092c19589dd15da49c420884132216001c569810d0792207201ac04f006a2344002857116321f440fa81130f3630f418b886d03c20e3c4c082b5081900fe36987af012e282201ac003006a01c40e480050696013c3ad800d0002017c36987af16aa471c01f40638a62064c2d0403f80061b4c3d782ab013630fc385849105e2018c11680eb02c100d62d2804f006a00fa033c00d0005017e20b8b21203e017a021c00322c201cc11a808b000500fe001804f001a000401f8ae51c4e407c5d1865506562c6486c81ff02ce052a01fc003007e0014027800d00020d2c026875b082e019c031817b00862c8402fcba30f0a07fc48a893302ce4b2c02f4043800601b43ad86d30f5e026c385849105e208b4075816b2642010a033c75b093630fc2b6809b0d761384251869c80c7000c61e916100e6020411a82ab254a1c4c42190db052d017e98981ab065610543c183b91fde0862027c005009e017c00180ad154a2aa41a58a731b0a003c555405f81e6019a027c005007e00dc54f8aa502b6341c4388cbb00aa2aa43c2815d12a2079201fc0070009002e00183950bb22ffa003c003093a403417680331b2a172a002c005000e038401e80b500f202cc35e832b067e20f2003c003000a001c57b8aa715922c940068a64800f0154002800715fe27745698ab10d7a0cac692881d158620f45438fb30af615e4027824d08a6089c49189351ba62e2469a879b0bba1e9c031814507b221c40bf92bc800f01a4002800715522b2c55d810f0656105469286bf0565001e03480050d7a312c7d98d450062002c34680071542485401f8a9e8017351435e8fb318960014057800b00bd01a6001800500d20e1c96f807b15522b2c5928a6680f701a41c3868d0d7a312c7d9803100fa001e003801d094a0f8c03d887080fb000c96f80051542296c2f382590b3a073487a406b8006179c0a940698006001403e839300d601a4038d1eb1c4d01a60028b191c76072449687d300d2002c573405f958e2adc42e803e800b00142d2803d016a01c401ac68d000d00162d280350d1a001457b8aa7000f1054195807f1d79))) (q (q (ReplayFast.packedGroup 6 0xc4203404195022b34125903d047a222404f403f964215fc01f8aff160a2b4c0d386e706dd00fe2bf8093023e44ec9434037800600dc0108003000a036c59080670006001406d80070042003400086e50752184c4368871058e00fc57f8a87160a092c044921b2306038c04287d508ca07441ae8698807f184c00283a919763e3401f8af90162088c0718967011500fe3098f8d197600141d4895103ca015201dc013007d001e001800501b6008488b80070053072408180a5023a01f42d040078006001406d8021222e001c00140218006017400bc03f000900360338a6f14ce295c53440038056000a004c009017200ea001c029010e005c468868d001a07ec0918067000603b403c804500da01044318cfb042e1074033810701da0494059820f0f9a0324010818501b2347200bc00d00f2000c0768029024633ec05b8087016a019c0838125000a011c5db843f0446259c00b8041042e051430a808b83a20eda00bc09101761d4402c8017015e1b6c06a80fd02a9021e00680e10052048c05a8195010e01e469981910482016418f8147041a1d7c5c44087801a01e435e80b5000603b409280b7006234cc72f90410cae0daa014c005012200a401dc0bb00ea07ac0044029801a000c076802900f1000e0068067010e00ec001808f013601040158123005e003405980b500ce041c7078125016e06d421f8d2f029a05a4778403381220e1c0198137029603f414081f2810f003401d802b016a06540708079010e33940204087800a0244006803b005602d40ca80bb00b204dc08980c1080202341ef84c0807700ac002801501d200ec04880ab014604cc21280ee801b00ac00640658846133a022c0050122019c05d87510276016418f812b02ae3b8c22d81090fde2d0a019c0bb18e604f4213402d8176024402c81370226056c09f83df03bd000e002806710a205440818bbb00661b6c89c8002801b019c032808b008a013400682a70c1e0014016820500d100b6032808b0bba00b4437404580ce00342ee886f054e062c3a0800501220ea43a88059008a02bc30d80f9056e03cc07d817301fa03dc2ff86db1d560abc39d84bb010e04ba045c065000a004c0454065801a023c033804d000a024405d811703e610843a7909d00ca159c25b8b7109c216540614117800a003404780c5025e4d34100809582e61d3c84e8b1d261e12cc07e408f800a024403380bb0ea2044c18f808f012a04ec0f988d1022e0f42006c02b02b200342028c4b1bd2177400283a910da21bc7d99057031603e2055c0bb012207240818153269a02aa0acc00500ea019c02e800d0122028c062864d081e223c5438aff14de2b4c125809e801b00ac0068005008a0564006815d01170014033809100ea028c062864d01150576002800d008a01740accde90bba00141d4886d0c3a186c625886f01f23ecc15d8aef15ee2bc490092f8821b1084154812e80bb004c002400d80560174002809100b204dc0ad813f0176044c0ac8de9000a02ec20083df051e19340068aef15ee397c578405d800a02ec0488059026e056c09f805d1d6200ac0e4405d800a024402c813702b604fc02e8005021a02ec08981370122019c012840107be03cc651828f01a60de40f9415b821a050208bcca301a50176002805d0176024402c81370226050408b813f092613d497241598bba03a600280bb017a044a03ec401026603a403e807281571b841e640038156000a0abc38b000505560b2800282a709b40014117822e000a0a8c29d000504fe09f800281cf039c00141498292000a052c0a50005053e0fc8002829706cc001414382a6000a0a0c1970005015602a815c827706ec001413980aa09e2050c0a1000504de2e08002826b35dc00141318bca000a097c637000504b633c800282530d2c0014127835a000a090c13700050476675800282330ff400141158856000a046c08d0005023e0478002822711fc001410d9172000a084c2d3000504161868002820721cc00140ff83b6000a07cc055085d03de44f800280bb017400140f59ad2000a079c8a1000503ae983800281d3115400140e380aa0e6206ec6850005036e6d1800281af303c00140d5978e000a069cc570005032e07b8002818f03d400140c59636000a061c365000503061b0800281770cd400140b987ea000a048c3ed000502061ff800280fb08d400140598726000a02bc395000500fe0e48db30005002617d8003066a01d4004402d90da477489e80550d7e21b40c580050752447c82b803e8013002401683710b6900a600280470027000c1f6833501fd00160158004801b000c679886e800b000c002805700520034001805f19aa0a1c8b0852f00c217fa006c0030052020c02c800506fa0034031820900fa1f94009407d800a020403680910c260a9a009c003063e1d4434a9161002601f42598f0d0c8e09dc394407d80060c7c3a8869522c21b64057808300fa3b5c2d384cd04ee20bc1b380eb1c5901f6001916100fa1ca2009c003063e1d4434a91610db2020c8de88d30636019409c801300e6075c5e980b909661e4c250881f09cd02e6272881f1159018e00180af0ea2023c17f806322c211fc29b887b037621042598591091e205439f84e1038e09dc8f183b506cd018e001856d0932100403140598006001402c8056812b) (ReplayFast.packedGroup 5 0x37c0df800d0039005600080071a0e07c2006c0010202037c58c800100121ebc3698129044a037c3e880350f2221041b880010202105407881bf0796015c021400b8002002400581e90002002406f81bf001a00ec10380110132001c72f864d017d00360008009025208941c281bf0496037c08080f118d9002600081bf01be003400a80190012081c2388009012202ec4688059063e03d4371814b1dc607840f9813d0ed2335463d8157051e0e340844019800200540f8800d037e06f435e80df020203c400d8225003234940fb4019800206fc125841506e60df41c2801903d1006e000801503e206fc0de86bd003607dc2b98264803700341cb88d1050e4cdc1c680ac802b000400688d101be06fc00a8009006611c41034015800200341c388d101be06fc0808015040e012c3324015801a00940e4838701ba01aa006c001000e037c110801b001a07c43098001002a01d400980c5264a07da00ac2a7000d0036000801b01be06fc0068225002a00766c28206802b0054055400d8002006c04880bb01be016409b81270226030420080bd029e04fc2258149001a482c069401b800208840df80df0202006c0f88007000206f435e848712a22e8c3c281e50002001c00b81bd134e38ec0a2401b800203c4080822101be06fc00d8225060207a407f818880370004080822101be00f40c440178002082a003c001022100160f0801a80071b5402740018056000c0008017003a03b40338107000a02ec1608007016606d481e401d800202d4001800501b600ec0c840178006033c0008003000a036c05a8191000a1ebc086801707f6016c03e8597012d001e011800480030004001800500ce036c7774001800e000c00080271586001405d82c115a61b443a28c5500e22bb2000c007000601c400380030e8a01ec013800501760b0400e80910042019c0008031158e2b9c5318a7b156e2174707810b067a1aa497e85b3044615040a284a3123621bc0ea8a111a3a09040668647089204b470681208063000c3a286d100ce024c018811f0ca234546058a5d133a34bc7788d4b1cc500c604480670006000400283a91566063c683879b0f4a1f3c2408084804f001c06780028043001c002800300de1e6c3dc90ad10da00840b6860f004d008689c80bb01a1003620083df051d001e0018067000a036c003857f00420034000803700622bfc5438b0515a61b9c125805106dd00c6001800501b6001c0108067001a000401b803f11a21a3404880bb00622be456580b125fa0cf4087903d0446193448d814503aa0adc68e82fb019a175c06081e108a230f412340318082397c36287212082)) (q (ReplayFast.packedGroup 4 0x243a286d1001631540fb400b800600240418745022a0b02004c001001a00140f8800b03ee15cc00480030e9e0cb412e800f009a0464034806504c9003e0048003065a017c1438cd5010217fc6498060801b002402b8571267e00e4717813c8017002420e80028013000400281f1001207a423e80070002000c00281f10442184c04e40098002005c00380030e9e00140f882210c2600ac06f8057003e039c0048269027100262f184b903b1001600180cf0056002c0008007002e000c004802d0442014c1228207075206f46b2886d0152183c30c80f9056e003400280730196029c2d0400580061d3c002804d012202ec24c856d132e13840f9873701ae0f3c9a68094801b040c09881350281002e01780028013000400482250202037c00281e9070a002c59281f6801700140018435000e175408d817702850026001805900c500160158001000a03ac08080df082a028418a80c70006015c0828608800b01dc001c02b0002002c006800901be06fc00782070022000400a8221012202ec3ad80e500ca001472f8c3d00fe193400181a308ed002e004800d001600a2007c00100261f44004800b01be003c00083f303ed004e004800b039200d2005c0070002002c06f81bf001a004c1038011013200540248220801b00040048129044a) (ReplayFast.packedGroup 0 0x800900e2000a000c001000e00140f882210006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457897 : (runProg 6 (evenMask 217) (s2457897,get4 s2457897 0) p2457897).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h100 h105 h120 h122 h125 h188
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
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R u100 Z1799 100)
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457897 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2849,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z830 65),(R Z3962 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1519 96),Z2311⟩,⟨⟨(R u7 Z296 7),(R (R Z3207 u122 122) u125 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z999,Z4043,Z999,Z999⟩,Z1693,Z2429⟩,⟨⟨Z474,Z3388,Z474,Z474⟩,⟨(R u71 Z1152 71),Z4159,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1900 u69 69),Z2574⟩,⟨⟨(R u6 Z644 6),Z3757,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1378 27),Z2122,Z2729⟩⟩,⟨⟨⟨Z35,(R u120 Z2900 120),Z35,Z35⟩,⟨Z871,Z3980,Z871,Z871⟩,(R u96 Z1562 96),(R Z2353 u45 45)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3257,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1037,Z4080,Z1037,Z1037⟩,Z1744,Z2467⟩,⟨⟨(R Z526 u91 91),Z3472,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1216,(R u70 Z1940 70),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨Z682,Z3899,Z682,Z682⟩,(R u96 Z1419 96),(R (R Z2168 u105 105) u122 122),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u121 Z2938 121),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z898,Z4002,Z898,Z898⟩,(R u96 Z1622 96),Z2374⟩,⟨⟨(R u65 Z399 65),(R u120 Z3301 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z4121,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1798,(R u57 Z2496 57)⟩,⟨⟨Z560,Z3598,Z560,Z560⟩,Z1269,(R u7 Z1976 7),Z2645⟩,⟨⟨(R u71 Z726 71),(R Z3921 u45 45),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,Z2213,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3100 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z950 u91 91),(R Z4023 u45 45),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1639 96),Z2409⟩,⟨⟨Z443,Z3324,Z443,Z443⟩,⟨(R u7 Z1116 7),(R Z4139 u45 45),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1848 100),(R u121 Z2532 121)⟩,⟨⟨(R (R Z604 u5 5) u45 45),Z3663,(R (R Z604 u5 5) u45 45),(R (R Z604 u5 5) u45 45)⟩,(R Z1318 u122 122),(R u100 Z2038 100),Z2688⟩,⟨⟨(R u96 Z781 96),Z3940,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1490,(R u100 Z2257 100),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2887 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z837 65),Z3966,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1525,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z302 71),Z3231,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1003,Z4049,Z1003,Z1003⟩,(R Z1715 u36 36),Z2433⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨Z1158,Z4166,Z1158,Z1158⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3817,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1385 27),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2738⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z2904 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z876,Z3984,Z876,Z876⟩,(R u96 Z1570 96),Z2359⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3261 u125 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1045,Z4084,Z1045,Z1045⟩,Z1763,Z2473⟩,⟨⟨Z533,Z3495,Z533,Z533⟩,(R u57 Z1226 57),(R u70 Z1947 70),Z2623⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1428,Z2183,Z2771⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u121 Z3027 121),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z905,Z4006,Z905,Z905⟩,(R u96 Z1626 96),Z2380⟩,⟨⟨(R u65 Z411 65),(R u96 Z3306 96),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1086 70),Z4125,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1830 100),(R u57 Z2503 57)⟩,⟨⟨Z566,Z3610,Z566,Z566⟩,Z1286,(R u71 Z1991 71),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z732 71),Z3925,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1466,(R Z2217 u105 105),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3158,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z973 u52 52) u148 148),Z4027,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1649 1),Z2413⟩,⟨⟨Z451,Z3352,Z451,Z451⟩,⟨(R u7 Z1124 7),Z4144,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1852,Z2548⟩,⟨⟨Z612,Z3690,Z612,Z612⟩,(R u27 Z1327 27),(R u120 Z2045 120),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u1 Z795 1),Z3944,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1502 u32 32),Z2261,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2891 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z849,Z3970,Z849,Z849⟩,(R u27 Z1545 27),Z2340⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1022,Z4055,Z1022,Z1022⟩,(R u100 Z1722 100),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z496,Z3427,Z496,Z496⟩,(R u120 Z1193 120),(R u6 Z1918 6),(R Z2592 u122 122)⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2154,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2909 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z884,Z3994,Z884,Z884⟩,(R u96 Z1614 96),Z2363⟩,⟨⟨(R u1 Z373 1),Z3293,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1054 u69 69),Z4089,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1774 100),Z2483⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3517,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1234 57),Z1952,Z2632⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u121 Z3039 121),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z921,Z4012,Z921,Z921⟩,(R u96 Z1630 96),Z2388⟩,⟨⟨Z425,(R u120 (R u96 Z3310 96) 120),Z425,Z425⟩,⟨(R u70 Z1095 70),Z4130,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1835 100),(R u121 Z2516 121)⟩,⟨⟨Z575,Z3633,Z575,Z575⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1999 71),(R u120 Z2680 120)⟩,⟨⟨Z752,Z3929,Z752,Z752⟩,(R Z1477 u125 125),(R Z2222 u105 105),Z2806⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4032,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1661 u161 161),Z2418⟩,⟨⟨Z459,Z3375,Z459,Z459⟩,⟨(R u7 Z1130 7),Z4148,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1881,(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3703,Z619,Z619⟩,(R u27 Z1339 27),(R u120 (R u100 Z2054 100) 120),Z2704⟩,⟨⟨(R u1 Z806 1),Z3948,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1510 96),Z2265,(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2896 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z860,Z3976,Z860,Z860⟩,Z1550,Z2345⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3245,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1031,Z4060,Z1031,Z1031⟩,(R u100 Z1730 100),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z513,Z3446,Z513,Z513⟩,(R u96 Z1200 96),(R u6 Z1924 6),Z2607⟩,⟨⟨(R u70 Z674 70),Z3895,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R (R Z2164 u105 105) u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z894,(R Z3998 u45 45),Z894,Z894⟩,(R u96 Z1618 96),Z2368⟩,⟨⟨(R u1 Z383 1),(R u96 Z3297 96),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1063 6),Z4116,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1780 100),Z2487⟩,⟨⟨Z556,Z3524,Z556,Z556⟩,(R u121 Z1252 121),(R u7 Z1968 7),Z2641⟩,⟨⟨(R u71 Z717 71),Z3917,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1454 u61 61) u157 157),Z2202,Z2785⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3088,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z937,Z4016,Z937,Z937⟩,(R u96 Z1635 96),Z2399⟩,⟨⟨Z434,Z3320,Z434,Z434⟩,⟨(R u70 Z1102 70),(R Z4134 u45 45),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1841 100),(R u121 Z2525 121)⟩,⟨⟨Z579,Z3644,Z579,Z579⟩,Z1307,(R u71 Z2004 71),(R u120 Z2684 120)⟩,⟨⟨(R u96 Z771 96),Z3935,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1481,Z2253,Z2820⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3200,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z982,(R Z4039 u45 45),Z982,Z982⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z468,Z3382,Z468,Z468⟩,⟨(R u71 Z1144 71),Z4153,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1889,Z2568⟩,⟨⟨(R Z628 u69 69),Z3749,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R u57 Z2078 57),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),Z3958,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R u100 Z2269 100),Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2850,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z832 65),Z3963,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1520 96),Z2317⟩,⟨⟨(R u7 Z297 7),(R (R Z3209 u122 122) u125 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1000,Z4045,Z1000,Z1000⟩,Z1698,Z2430⟩,⟨⟨(R u27 Z477 27),Z3390,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1153 71),Z4160,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1901 u69 69),Z2577⟩,⟨⟨(R u6 Z647 6),Z3773,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1379 27),Z2124,Z2732⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2901 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z872,Z3981,Z872,Z872⟩,(R u96 Z1563 96),Z2356⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3258 u125 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1039,(R Z4081 u45 45),Z1039,Z1039⟩,Z1746,Z2468⟩,⟨⟨Z527,Z3488,Z527,Z527⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1941 70),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z686,Z3900,Z686,Z686⟩,(R u96 Z1420 96),(R Z2169 u122 122),Z2761⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z900 27),Z4003,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1623 96),Z2376⟩,⟨⟨(R u65 Z402 65),(R u96 Z3303 96),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1074 6),Z4122,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1826 100),(R u57 Z2497 57)⟩,⟨⟨Z563,Z3599,Z563,Z563⟩,Z1274,(R u7 Z1977 7),Z2646⟩,⟨⟨(R u71 Z727 71),(R Z3922 u45 45),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,Z2214,(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3101 u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z951,Z4024,Z951,Z951⟩,Z1640,Z2410⟩,⟨⟨Z446,Z3327,Z446,Z446⟩,⟨(R u7 Z1118 7),Z4140,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1849 100),Z2537⟩,⟨⟨Z607,Z3668,Z607,Z607⟩,(R Z1319 u122 122),(R u120 Z2040 120),(R u100 Z2689 100)⟩,⟨⟨(R u96 Z784 96),Z3941,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1491,(R u100 Z2258 100),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2888 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z840,Z3967,Z840,Z840⟩,Z1526,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z303 71),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1004,Z4052,Z1004,Z1004⟩,(R Z1716 u36 36),Z2434⟩,⟨⟨(R u27 Z484 27),Z3417,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨Z1163,Z4167,Z1163,Z1163⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3820,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1389,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2906 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z878,Z3987,Z878,Z878⟩,Z1575,Z2360⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3263 u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1048,Z4085,Z1048,Z1048⟩,(R Z1768 u36 36),Z2474⟩,⟨⟨Z538,Z3500,Z538,Z538⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1949 70),Z2624⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1430,Z2185,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u121 Z3028 121),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u27 Z907 27),Z4009,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1627 96),Z2381⟩,⟨⟨(R Z417 u105 105),(R u120 Z3307 120),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u70 Z1089 70),Z4126,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1831 100),(R u57 Z2505 57)⟩,⟨⟨Z569,Z3611,Z569,Z569⟩,(R Z1290 u154 154),(R u71 Z1993 71),Z2677⟩,⟨⟨Z735,Z3926,Z735,Z735⟩,Z1468,(R Z2218 u105 105),Z2796⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3178,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R (R Z974 u52 52) u148 148),Z4029,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u1 Z1650 1),Z2414⟩,⟨⟨Z453,Z3353,Z453,Z453⟩,⟨(R u7 Z1126 7),Z4145,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R (R Z1874 u5 5) u45 45),Z2551⟩,⟨⟨Z613,Z3696,Z613,Z613⟩,(R u27 Z1333 27),(R u100 Z2048 100),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z798 1),Z3945,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1505 u32 32),Z2262,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2892 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3973,Z854,Z854⟩,(R u27 Z1546 27),Z2341⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1025 u5 5),Z4056,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1724,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z501,Z3441,Z501,Z501⟩,(R u96 Z1194 96),(R u6 Z1920 6),(R Z2593 u122 122)⟩,⟨⟨(R u70 Z668 70),Z3854,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1412 96),Z2156,(R Z2748 u125 125)⟩⟩,⟨⟨⟨Z88,(R u120 Z2910 120),Z88,Z88⟩,⟨Z886,Z3995,Z886,Z886⟩,(R u96 Z1615 96),Z2365⟩,⟨⟨(R u1 Z376 1),(R u96 Z3294 96),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1055 u69 69),Z4113,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u100 Z1775 100),Z2484⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3519,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1235 57),Z1958,Z2638⟩,⟨⟨(R u7 Z704 7),Z3908,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3050 u91 91),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z925,Z4013,Z925,Z925⟩,(R u96 Z1631 96),Z2389⟩,⟨⟨Z428,Z3317,Z428,Z428⟩,⟨(R u70 Z1097 70),Z4131,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1836 100),(R u121 Z2519 121)⟩,⟨⟨Z576,Z3635,Z576,Z576⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z2000 71),(R u100 Z2681 100)⟩,⟨⟨(R Z760 u32 32),Z3930,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1478 u125 125),Z2250,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z4034,Z978,Z978⟩,(R u65 Z1670 65),Z2419⟩,⟨⟨Z460,Z3376,Z460,Z460⟩,⟨(R Z1132 u151 151),Z4150,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1883,(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z622,Z3706,Z622,Z622⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u57 Z2067 57),Z2707⟩,⟨⟨(R u1 Z808 1),Z3951,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u96 Z1511 96),(R u100 Z2266 100),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2897 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3977,Z863,Z863⟩,(R u27 Z1552 27),Z2346⟩,⟨⟨Z315,Z3247,Z315,Z315⟩,⟨Z1032,Z4061,Z1032,Z1032⟩,(R u100 Z1731 100),Z2462⟩,⟨⟨(R Z521 u91 91),Z3469,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u120 Z1202 120),(R u6 Z1925 6),Z2613⟩,⟨⟨(R u70 Z676 70),Z3896,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R Z2165 u105 105),Z2753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z895,Z3999,Z895,Z895⟩,(R u96 Z1619 96),Z2369⟩,⟨⟨(R u1 Z386 1),(R u120 Z3298 120),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1065 6),Z4117,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1784,Z2488⟩,⟨⟨Z557,Z3545,Z557,Z557⟩,(R u121 Z1260 121),(R u7 Z1971 7),Z2642⟩,⟨⟨(R u71 Z720 71),Z3918,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1455,Z2203,Z2786⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3097,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z945 u91 91),Z4018,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1636 96),Z2401⟩,⟨⟨Z437,Z3321,Z437,Z437⟩,⟨(R u70 Z1103 70),(R Z4135 u45 45),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1842 100),(R u121 Z2528 121)⟩,⟨⟨Z580,Z3645,Z580,Z580⟩,Z1309,Z2005,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z772,Z3936,Z772,Z772⟩,Z1486,(R u100 Z2254 100),Z2821⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3204,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z984,Z4040,Z984,Z984⟩,(R u65 Z1682 65),Z2424⟩,⟨⟨Z469,Z3384,Z469,Z469⟩,⟨(R u71 Z1146 71),Z4155,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1890,Z2570⟩,⟨⟨Z633,Z3750,Z633,Z633⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u57 Z2080 57),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),Z3959,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,Z2272,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2858,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z834 65),Z3964,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1522 96),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3210 u122 122),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1001,Z4046,Z1001,Z1001⟩,Z1701,Z2431⟩,⟨⟨Z478,Z3412,Z478,Z478⟩,⟨(R u71 Z1155 71),Z4161,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1902 u69 69),Z2583⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1383 27),Z2126,Z2733⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2902 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z873,Z3982,Z873,Z873⟩,(R u96 Z1564 96),Z2357⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z3259 u125 125),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1041,Z4082,Z1041,Z1041⟩,Z1757,Z2470⟩,⟨⟨Z528,Z3489,Z528,Z528⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1421,Z2170,Z2762⟩⟩,⟨⟨⟨Z141,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z141,Z141⟩,⟨Z902,Z4004,Z902,Z902⟩,(R u96 Z1624 96),Z2377⟩,⟨⟨(R u65 Z405 65),(R u120 Z3304 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1076 6),(R Z4123 u45 45),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1827 100),(R u57 Z2499 57)⟩,⟨⟨Z564,Z3602,Z564,Z564⟩,Z1275,(R u7 Z1978 7),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z729 71),Z3923,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1462,Z2215,(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3102 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z954,Z4025,Z954,Z954⟩,(R u1 Z1644 1),Z2411⟩,⟨⟨Z448,Z3328,Z448,Z448⟩,⟨(R u7 Z1120 7),Z4141,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1850 100),Z2541⟩,⟨⟨Z609,Z3670,Z609,Z609⟩,(R Z1320 u122 122),(R u100 Z2042 100),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z787,Z3942,Z787,Z787⟩,Z1499,Z2259,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2889 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z845,Z3968,Z845,Z845⟩,Z1532,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z308 71),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1017,Z4053,Z1017,Z1017⟩,(R u100 Z1720 100),Z2435⟩,⟨⟨(R u27 Z490 27),Z3424,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1187 u32 32) u56 56),(R u6 Z1914 6),Z2590⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2742⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2907 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z880,Z3988,Z880,Z880⟩,Z1576,Z2361⟩,⟨⟨Z368,Z3291,Z368,Z368⟩,⟨(R Z1051 u69 69),Z4087,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1769 u36 36),Z2476⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3501,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1950 70),Z2625⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1433,Z2188,(R Z2777 u56 56)⟩⟩,⟨⟨⟨Z188,(R u121 Z3036 121),Z188,Z188⟩,⟨(R u27 Z913 27),Z4010,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1628 96),Z2382⟩,⟨⟨Z421,(R u120 (R u96 Z3308 96) 120),Z421,Z421⟩,⟨(R u70 Z1091 70),Z4127,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1832 100),(R u57 Z2506 57)⟩,⟨⟨Z572,Z3613,Z572,Z572⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1994 71),(R u120 Z2678 120)⟩,⟨⟨Z739,Z3927,Z739,Z739⟩,Z1471,(R Z2219 u105 105),Z2797⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4030,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2415⟩,⟨⟨Z454,Z3372,Z454,Z454⟩,⟨(R u7 Z1127 7),Z4146,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1876 u5 5) u45 45),Z2560⟩,⟨⟨Z616,Z3697,Z616,Z616⟩,(R u27 Z1334 27),(R u120 (R u100 Z2049 100) 120),Z2700⟩,⟨⟨(R u1 Z802 1),Z3946,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1508 96),(R u100 Z2263 100),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2893 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3974,Z856,Z856⟩,(R u27 Z1547 27),Z2342⟩,⟨⟨(R u71 Z312 71),Z3243,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1027 u5 5),Z4057,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z504,Z3443,Z504,Z504⟩,(R u120 Z1196 120),(R u6 Z1921 6),Z2594⟩,⟨⟨(R u70 Z670 70),Z3866,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1413 96),Z2158,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z2911 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z889,Z3996,Z889,Z889⟩,(R u96 Z1616 96),Z2366⟩,⟨⟨(R u1 Z377 1),(R u120 Z3295 120),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1056 u69 69),(R Z4114 u45 45),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u100 Z1777 100),Z2485⟩,⟨⟨Z554,Z3521,Z554,Z554⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2639⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3052,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z4014,Z928,Z928⟩,(R u96 Z1633 96),Z2390⟩,⟨⟨Z431,Z3318,Z431,Z431⟩,⟨(R u70 Z1099 70),(R Z4132 u45 45),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1837 100),(R u121 Z2522 121)⟩,⟨⟨Z577,Z3641,Z577,Z577⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2002 71),Z2682⟩,⟨⟨(R Z763 u32 32),Z3933,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1479 u125 125),(R u100 Z2251 100),Z2818⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z4037,Z979,Z979⟩,(R u65 Z1673 65),Z2420⟩,⟨⟨Z463,Z3378,Z463,Z463⟩,⟨(R u71 Z1139 71),Z4151,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1884,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z625,Z3743,Z625,Z625⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u57 Z2072 57),Z2713⟩,⟨⟨(R u1 Z811 1),Z3952,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1512,(R u100 Z2267 100),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u120 Z2898 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z866,Z3978,Z866,Z866⟩,(R u27 Z1553 27),Z2348⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3254,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1034,Z4062,Z1034,Z1034⟩,(R u100 Z1733 100),Z2463⟩,⟨⟨(R Z524 u91 91),Z3470,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u120 (R u96 Z1204 96) 120),(R u70 Z1935 70),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z3897,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R (R Z2166 u105 105) u122 122),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z896,Z4000,Z896,Z896⟩,(R u96 Z1620 96),Z2371⟩,⟨⟨(R Z391 u137 137),(R u120 (R u96 Z3299 96) 120),(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u6 Z1067 6),Z4118,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1786,(R u57 Z2490 57)⟩,⟨⟨Z558,Z3546,Z558,Z558⟩,(R u121 Z1261 121),(R u7 Z1973 7),Z2643⟩,⟨⟨(R u71 Z721 71),Z3919,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1456,Z2204,Z2787⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3098,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z948 u91 91),Z4021,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1637 96),(R Z2404 u45 45)⟩,⟨⟨Z440,Z3322,Z440,Z440⟩,⟨Z1105,(R Z4137 u45 45),Z1105,Z1105⟩,(R u100 Z1846 100),(R u121 Z2529 121)⟩,⟨⟨(R Z601 u5 5),Z3651,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1312,Z2011,(R u120 Z2686 120)⟩,⟨⟨(R u96 Z775 96),Z3937,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1487,Z2255,Z2823⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R Z3205 u122 122) u125 125),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z986,Z4041,Z986,Z986⟩,(R u65 Z1685 65),Z2425⟩,⟨⟨Z472,Z3385,Z472,Z472⟩,⟨(R u71 Z1148 71),Z4156,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1892,Z2571⟩,⟨⟨(R u6 Z641 6),Z3754,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1375,(R Z2086 u45 45),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u65 Z826 65),Z3960,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1517,Z2304,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2886 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z835 65),Z3965,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1523 96),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z301 71),Z3211,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1002,Z4047,Z1002,Z1002⟩,Z1710,Z2432⟩,⟨⟨(R u27 Z480 27),Z3413,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1156 71),Z4165,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1905,Z2586⟩,⟨⟨(R u6 Z650 6),Z3816,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1384 27),Z2135,Z2736⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u120 Z2903 120),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z875,Z3983,Z875,Z875⟩,(R u96 Z1569 96),Z2358⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3260 u125 125),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1043,Z4083,Z1043,Z1043⟩,Z1760,Z2471⟩,⟨⟨Z532,Z3491,Z532,Z532⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1425 u91 91),Z2181,Z2770⟩⟩,⟨⟨⟨(R Z163 u36 36),(R u121 Z3026 121),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z903 27),Z4005,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1625 96),Z2378⟩,⟨⟨(R u65 Z408 65),(R u120 (R u96 Z3305 96) 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1077 6),Z4124,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1828 100),(R u57 Z2502 57)⟩,⟨⟨Z565,Z3606,Z565,Z565⟩,Z1277,(R u71 Z1988 71),Z2675⟩,⟨⟨(R u71 Z730 71),Z3924,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1465,Z2216,(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3104 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z972 u148 148),Z4026,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1647 1),Z2412⟩,⟨⟨Z450,Z3351,Z450,Z450⟩,⟨(R u7 Z1122 7),Z4142,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1851 100),Z2547⟩,⟨⟨Z610,Z3689,Z610,Z610⟩,(R Z1321 u122 122),(R u120 (R u100 Z2043 100) 120),(R u120 Z2691 120)⟩,⟨⟨Z792,Z3943,Z792,Z792⟩,Z1500,(R u100 Z2260 100),(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2890 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z847,Z3969,Z847,Z847⟩,Z1534,Z2329⟩,⟨⟨(R u71 Z309 71),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1019,(R Z4054 u45 45),Z1019,Z1019⟩,(R u100 Z1721 100),Z2439⟩,⟨⟨(R u27 Z493 27),Z3425,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u96 Z1191 96),(R u6 Z1915 6),(R Z2591 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3824,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2745⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2908 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z882,Z3993,Z882,Z882⟩,(R Z1586 u91 91),Z2362⟩,⟨⟨(R u1 Z370 1),(R u120 Z3292 120),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1053 u69 69),Z4088,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u100 Z1773 100),Z2482⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3505,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),(R u70 Z1951 70),Z2627⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1436,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u121 Z3037 121),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z916 27),Z4011,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1629 96),Z2387⟩,⟨⟨Z424,(R u96 Z3309 96),Z424,Z424⟩,⟨(R u70 Z1093 70),Z4129,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1833 100),Z2511⟩,⟨⟨Z574,Z3632,Z574,Z574⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1997 71),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z746,Z3928,Z746,Z746⟩,(R Z1476 u125 125),(R Z2220 u105 105),Z2804⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4031,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1655 1),Z2416⟩,⟨⟨Z457,Z3373,Z457,Z457⟩,⟨(R u7 Z1129 7),Z4147,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1880,(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z618,Z3701,Z618,Z618⟩,(R u27 Z1336 27),(R u120 Z2051 120),Z2701⟩,⟨⟨(R u1 Z804 1),Z3947,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1509 96),(R u100 Z2264 100),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2895 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z858,Z3975,Z858,Z858⟩,Z1549,Z2343⟩,⟨⟨(R u71 Z313 71),Z3244,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z1028 u5 5),Z4058,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1727,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z507,Z3445,Z507,Z507⟩,(R u120 (R u96 Z1198 96) 120),(R u6 Z1923 6),Z2606⟩,⟨⟨(R u70 Z673 70),Z3868,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1414 96),Z2161,(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2926 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z892,(R Z3997 u45 45),Z892,Z892⟩,(R u96 Z1617 96),Z2367⟩,⟨⟨(R u1 Z379 1),Z3296,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1057,Z4115,Z1057,Z1057⟩,(R u100 Z1778 100),Z2486⟩,⟨⟨Z555,Z3522,Z555,Z555⟩,(R u121 Z1251 121),(R u7 Z1967 7),Z2640⟩,⟨⟨(R u71 Z714 71),Z3912,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1453 u61 61) u157 157),Z2201,Z2784⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3086,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z931,Z4015,Z931,Z931⟩,(R u96 Z1634 96),Z2392⟩,⟨⟨Z433,Z3319,Z433,Z433⟩,⟨(R u70 Z1100 70),(R Z4133 u45 45),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1839 100),(R u121 Z2523 121)⟩,⟨⟨Z578,Z3642,Z578,Z578⟩,Z1301,(R u71 Z2003 71),(R u100 Z2683 100)⟩,⟨⟨(R u96 Z768 96),Z3934,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1480 u125 125),Z2252,Z2819⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3198,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z4038,Z980,Z980⟩,(R u65 Z1676 65),Z2421⟩,⟨⟨Z466,Z3380,Z466,Z466⟩,⟨(R u71 Z1142 71),Z4152,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1886,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3746,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u57 Z2074 57),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z814 u145 145),Z3957,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1513,Z2268,Z2843⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2899 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z868,Z3979,Z868,Z868⟩,(R Z1558 u32 32),(R Z2351 u45 45)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3256,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1035,Z4079,Z1035,Z1035⟩,Z1736,Z2464⟩,⟨⟨(R Z525 u91 91),Z3471,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u120 (R u96 Z1207 96) 120),(R u70 Z1938 70),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z3898,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1418 96),(R (R Z2167 u105 105) u122 122),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2936 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z4001,Z897,Z897⟩,(R u96 Z1621 96),Z2372⟩,⟨⟨(R u65 Z396 65),(R u96 Z3300 96),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z4120,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1789,(R u57 Z2493 57)⟩,⟨⟨Z559,Z3550,Z559,Z559⟩,(R Z1263 u91 91),(R u7 Z1974 7),Z2644⟩,⟨⟨(R u71 Z723 71),Z3920,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1457,Z2206,Z2788⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3099 u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z949 u91 91),Z4022,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1638 96),(R Z2406 u45 45)⟩,⟨⟨Z442,Z3323,Z442,Z442⟩,⟨Z1110,(R Z4138 u45 45),Z1110,Z1110⟩,(R u100 Z1847 100),(R u121 Z2531 121)⟩,⟨⟨(R (R Z602 u5 5) u45 45),Z3661,(R (R Z602 u5 5) u45 45),(R (R Z602 u5 5) u45 45)⟩,(R Z1317 u122 122),(R (R Z2034 u36 36) u56 56),(R u100 Z2687 100)⟩,⟨⟨(R u96 Z777 96),Z3938,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1488,Z2256,Z2824⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3206 u122 122) u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z998,Z4042,Z998,Z998⟩,(R Z1687 u105 105),Z2427⟩,⟨⟨Z473,Z3386,Z473,Z473⟩,⟨(R u71 Z1150 71),Z4157,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1895,Z2573⟩,⟨⟨(R u6 Z642 6),Z3756,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u27 Z1377 27),Z2117,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z828 65),(R Z3961 u45 45),(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1518 96),Z2306,Z2847⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457897 ok2457897)
