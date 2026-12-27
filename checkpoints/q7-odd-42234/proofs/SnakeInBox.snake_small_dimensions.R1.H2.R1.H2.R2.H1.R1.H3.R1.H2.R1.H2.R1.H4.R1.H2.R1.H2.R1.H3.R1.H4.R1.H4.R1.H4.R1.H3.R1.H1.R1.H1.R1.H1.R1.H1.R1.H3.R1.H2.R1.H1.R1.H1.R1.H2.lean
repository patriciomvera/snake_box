import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2458048 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 140203773485231) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 3473779) (lf 1335331) (lf 1335331)) (lf 12685058205) (lf 123709622509721)) (node (node (lf 385031) (lf 141304359002361) (lf 385031) (lf 385031)) (node (lf 97318121824421) (lf 139271) (lf 97318121824421) (lf 97318121824421)) (lf 15235342531) (lf 123709890928797)) (node (node (lf 117110136316053) (lf 3473689) (lf 117110136316053) (lf 117110136316053)) (node (lf 11745452199) (lf 92369177608216) (lf 11745452199) (lf 11745452199)) (lf 120410416439491) (lf 123710025212065)) (node (node (lf 120409073901723) (lf 3424585) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639449) (lf 15436775508) (lf 3825639449) (lf 3825639449)) (lf 5839151171) (lf 8781695141208057757862))) (node (node (node (lf 1597587) (lf 140753059315888) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 3441021) (lf 15235113123) (lf 15235113123)) (lf 12819325103) (lf 12765570287955625001034)) (node (node (lf 1187857) (lf 17249018081) (lf 1187857) (lf 1187857)) (node (lf 58827831861283) (lf 14362001415) (lf 58827831861283) (lf 58827831861283)) (lf 117111747289283) (lf 53332690001999)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450157) (lf 11274879016) (lf 1450157) (lf 1450157)) (lf 6241755205) (lf 9445746397715736690848)) (node (node (lf 10805813403) (lf 3391829) (lf 10805813403) (lf 10805813403)) (node (lf 16711622825) (lf 128657491050586) (lf 16711622825) (lf 16711622825)) (lf 51132995625029) (lf 15638241449))) (node (node (node (lf 581639) (lf 141303956185273) (lf 581639) (lf 581639)) (node (lf 99517413499043) (lf 1089553) (lf 99517413499043) (lf 99517413499043)) (lf 17248542897) (lf 990912328639266970)) (node (node (lf 5570224147) (lf 3449251) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 17046683655) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 127007486173379) (lf 123710025195679)) (node (node (lf 10330428896601853558792) (lf 3375413) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12550824083) (lf 123157382692916) (lf 12550824083) (lf 12550824083)) (lf 7449731147) (lf 15772442819)) (node (node (lf 2080595991) (lf 3342685) (lf 2080595991) (lf 2080595991)) (node (lf 103916399648939) (lf 16644882552) (lf 103916399648939) (lf 103916399648939)) (lf 121510330671253) (lf 129207851638955))) (node (node (node (lf 630813) (lf 16980345020) (lf 630813) (lf 630813)) (node (lf 96218610196643) (lf 14630469637) (lf 96218610196643) (lf 96218610196643)) (lf 1597507) (lf 68725718556749)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 846773498580123812) (lf 14630469649) (lf 846773498580123812) (lf 846773498580123812)) (lf 12101424440460528091144) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3522875) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 138550948364346) (lf 103915996881045) (lf 103915996881045)) (lf 1712209) (lf 125909316706469)) (node (node (lf 8191210140627843104918) (lf 3424613) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 12617996332616565440534) (lf 69826438324303)))) (node (node (node (node (lf 548871) (lf 17248936169) (lf 548871) (lf 548871)) (node (lf 2886000675) (lf 3375481) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 136903762026649)) (node (node (lf 647215) (lf 17249067257) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 10200743943) (lf 128105521160357) (lf 128105521160357)) (lf 1613893) (lf 139103053717661)) (node (node (lf 7822230220957683957892) (lf 3195163) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 116558433779736) (lf 16040452263) (lf 16040452263)) (lf 981897982156300482) (lf 123710025113761)) (node (node (lf 981886983952629915) (lf 3195211) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639513) (lf 139652204838996) (lf 8120639513) (lf 8120639513)) (lf 102157552558725185994768402) (lf 1908841))) (node (node (node (lf 73733) (lf 203416228479026) (lf 73733) (lf 73733)) (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 17114325151) (lf 12765570287405265141786)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 15033171975) (lf 129204361732267) (lf 129204361732267)) (lf 954875284410613892) (lf 69825498701855)) (node (node (lf 711652314142883974) (lf 3424553) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3959857203) (lf 123156577386536) (lf 3959857203) (lf 3959857203)) (lf 13758980293) (lf 6778806339)) (node (node (lf 10805813397) (lf 3539285) (lf 10805813397) (lf 10805813397)) (node (lf 1531963) (lf 125359358771296) (lf 1531963) (lf 1531963)) (lf 1531274456545771588) (lf 1925227))) (node (node (node (lf 1630343) (lf 140754200363192) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 11274616837) (lf 125905692598437) (lf 125905692598437)) (lf 12685025441) (lf 53332555817037)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (node (lf 368683) (lf 11274616849) (lf 368683) (lf 368683)) (lf 1035941177349128326) (lf 140202833862863)) (node (node (lf 119307280507029) (lf 3506485) (lf 119307280507029) (lf 119307280507029)) (node (lf 29140480991253) (lf 136351522422836) (lf 29140480991253) (lf 29140480991253)) (lf 100949364644900102929465414) (lf 7047258211)) (node (node (lf 6375596055) (lf 3342687) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 138554169589866) (lf 105015911276699) (lf 105015911276699)) (lf 972894631594852500) (lf 129207784521898))) (node (node (node (lf 1679505) (lf 210015244632158) (lf 1679505) (lf 1679505)) (node (lf 783718705347707014) (lf 15301640197) (lf 783718705347707014) (lf 783718705347707014)) (lf 6644342851) (lf 105181121517887267174711324)) (node (node (lf 83417800140907063963435012) (lf 3490067) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449485359) (lf 15301640209) (lf 7449485359) (lf 7449485359)) (lf 12101532530700077006856) (lf 53332690051153)) (node (node (lf 50031738740763) (lf 3547567) (lf 50031738740763) (lf 50031738740763)) (node (lf 846776247694688404) (lf 14630469704) (lf 846776247694688404) (lf 846776247694688404)) (lf 12396576851988690042896) (lf 1044961022799544484)) (node (node (lf 10625473221738958618640) (lf 3391851) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 11658617006051033448476) (lf 119311441649815) (lf 17114718443)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248886993) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11208532131) (lf 3473785) (lf 11208532131) (lf 11208532131)) (lf 4228341807) (lf 9150593986187843240088)) (node (node (lf 1695889) (lf 2105599) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 12080021511) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 55531042021443) (lf 9298167940976811278492)) (node (node (lf 47830433718291) (lf 3211553) (lf 47830433718291) (lf 47830433718291)) (node (lf 1369121227842879504) (lf 125354526933016) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1053962173398212802) (lf 123709890961569)) (node (node (lf 4093878299) (lf 3457359) (lf 4093878299) (lf 4093878299)) (node (lf 66524279021593) (lf 15436791894) (lf 66524279021593) (lf 66524279021593)) (lf 14295916691) (lf 66527500509225))) (node (node (node (lf 1122437) (lf 15168323762) (lf 1122437) (lf 1122437)) (node (lf 55528894308389) (lf 3506559) (lf 55528894308389) (lf 55528894308389)) (lf 12819341497) (lf 121510733439179)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 1884167) (lf 102816082649251) (lf 102816082649251)) (lf 1026937276964839556) (lf 69825364451407)) (node (node (lf 1253401) (lf 3162411) (lf 1253401) (lf 1253401)) (node (lf 417827) (lf 136350717116456) (lf 417827) (lf 417827)) (lf 14832738501) (lf 13060772240729089523746)) (node (node (lf 14832345237) (lf 3490135) (lf 14832345237) (lf 14832345237)) (node (lf 11584834534455804051498) (lf 138553498501216) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545656852) (lf 7181459531))) (node (node (node (lf 79791760533807327459983364) (lf 2072701) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8412490009117514285188) (lf 12482723845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 17248493745) (lf 68725718605909)) (node (node (lf 14161207443) (lf 3178765) (lf 14161207443) (lf 14161207443)) (node (lf 368677) (lf 12482723857) (lf 368677) (lf 368677)) (lf 57729259987013) (lf 122610245099679)) (node (node (lf 101715631349909) (lf 3424567) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 16040730831) (lf 6778806309)) (node (node (lf 12819112095) (lf 3490145) (lf 12819112095) (lf 12819112095)) (node (lf 855787295844221082) (lf 139654889193596) (lf 855787295844221082) (lf 855787295844221082)) (lf 52232641470487) (lf 7181475885))) (node (node (node (lf 1417373) (lf 141304358756543) (lf 1417373) (lf 1417373)) (node (lf 1384489) (lf 15704342533) (lf 1384489) (lf 1384489)) (lf 5570650179) (lf 123709890977949)) (node (node (lf 86321931657363) (lf 3227925) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243495) (lf 15704342545) (lf 4228243495) (lf 4228243495)) (lf 58829979607107) (lf 1585320401457348688)) (node (node (lf 87421711769747) (lf 3227973) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228177943) (lf 15704342600) (lf 4228177943) (lf 4228177943)) (lf 15101206733) (lf 128108608643271)) (node (node (lf 10805829785) (lf 3211631) (lf 10805829785) (lf 10805829785)) (lf 12685107357) (lf 999917878962176150) (lf 16040911055)))) (node (node (node (node (lf 1204359) (lf 140753462165680) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 1794139)) (node (node (lf 1433759) (lf 17249050873) (lf 1433759) (lf 1433759)) (node (lf 58827026571307) (lf 589831) (lf 58827026571307) (lf 58827026571307)) (lf 55531042086981) (lf 53332690034775)) (node (node (lf 2080563219) (lf 3195173) (lf 2080563219) (lf 2080563219)) (node (lf 11879702697) (lf 138548666662936) (lf 11879702697) (lf 11879702697)) (lf 630859) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 3342673) (lf 6241394717) (lf 6241394717)) (node (lf 101716973658265) (lf 139652339056726) (lf 101716973658265) (lf 101716973658265)) (lf 14698569923) (lf 16712016103))) (node (node (node (lf 1105927) (lf 25233924152) (lf 1105927) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 1089543) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819308721) (lf 120410684874907)) (node (node (lf 3422724115) (lf 3293443) (lf 3422724115) (lf 3422724115)) (node (lf 837765199746654370) (lf 16643981319) (lf 837765199746654370) (lf 837765199746654370)) (lf 47834057990211) (lf 105784551419033653416149022)) (node (node (lf 31338296188951) (lf 3457327) (lf 31338296188951) (lf 31338296188951)) (node (lf 12550840499) (lf 12080185396) (lf 12550840499) (lf 12550840499)) (lf 5436465223) (lf 15369789603)) (node (node (lf 2214846491) (lf 3440987) (lf 2214846491) (lf 2214846491)) (node (lf 11584834533905444192282) (lf 136354743648356) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 117112149942421) (lf 61030076801067))) (node (node (node (lf 368657) (lf 17181941980) (lf 368657) (lf 368657)) (node (lf 1368103) (lf 14227767301) (lf 1368103) (lf 1368103)) (lf 1153025970829459616) (lf 68725987057749)) (node (node (lf 1220629) (lf 3293453) (lf 1220629) (lf 1220629)) (node (lf 12684992683) (lf 14227767313) (lf 12684992683) (lf 12684992683)) (lf 57729259986953) (lf 140202699579551)) (node (node (lf 7969714099905612644488) (lf 3359035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 99517816152213) (lf 125356808634426) (lf 99517816152213) (lf 99517816152213)) (lf 14966972615) (lf 57731139018789)) (node (node (lf 14966579355) (lf 3309923) (lf 14966579355) (lf 14966579355)) (lf 1548349) (lf 12617996332616565440534) (lf 8389435437))) (node (node (node (lf 253969) (lf 140754602934462) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582308) (lf 16912449541) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 13624713411) (lf 139103053766861)) (node (node (lf 117108525670547) (lf 3277079) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 16912449553) (lf 11879702699) (lf 11879702699)) (lf 129206509478091) (lf 1585320401323032608)) (node (node (lf 120407060603027) (lf 3227975) (lf 120407060603027) (lf 120407060603027)) (node (lf 1396149973103722518) (lf 117661971955796) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6107603027) (lf 127008828350631)) (node (node (lf 123705863938201) (lf 3482023) (lf 123705863938201) (lf 123705863938201)) (lf 139100906021045) (lf 123709622509781) (lf 140203773485287))))) (node (node (node (node (node (lf 548869) (lf 140203773452495) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 3506547) (lf 2617548835) (lf 2617548835)) (lf 16980091061) (lf 136903762043033)) (node (node (lf 647175) (lf 17249067261) (lf 647175) (lf 647175)) (node (lf 101716168335525) (lf 1187847) (lf 101716168335525) (lf 101716168335525)) (lf 14161633475) (lf 139103322218701)) (node (node (lf 117110136348821) (lf 3490073) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 129206509461699) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3457353) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639541) (lf 128657088397396) (lf 8120639541) (lf 8120639541)) (lf 5839151123) (lf 1044962122311188646))) (node (node (node (lf 1597603) (lf 811091) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 3506557) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12819325087) (lf 12765570287955625000986)) (node (node (lf 139273) (lf 2105593) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 14362402902) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 125907840311491) (lf 69825498701911)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450153) (lf 116559507521576) (lf 1450153) (lf 1450153)) (lf 630853) (lf 9445746396616225063072)) (node (node (lf 10537361557) (lf 3424597) (lf 10537361557) (lf 10537361557)) (node (lf 16711622809) (lf 136354072559706) (lf 16711622809) (lf 16711622809)) (lf 51132995624981) (lf 136904835899561))) (node (node (node (lf 1122439) (lf 141303956054201) (lf 1122439) (lf 1122439)) (node (lf 125905692565667) (lf 1187973) (lf 125905692565667) (lf 125905692565667)) (lf 12685090993) (lf 999919527894007962)) (node (node (lf 5570256915) (lf 3482023) (lf 5570256915) (lf 5570256915)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 127008023044291) (lf 123710025162959)) (node (node (lf 10330428900450345598984) (lf 3391797) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 837768498751226002) (lf 125356405981236) (lf 837768498751226002) (lf 837768498751226002)) (lf 6375989319) (lf 15772442787)) (node (node (lf 4228112411) (lf 3244383) (lf 4228112411) (lf 4228112411)) (node (lf 103916399648923) (lf 16913318012) (lf 103916399648923) (lf 103916399648923)) (lf 990910679573217476) (lf 130857656139978))) (node (node (node (lf 9887797121271134814212) (lf 140754468700348) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 14630821978) (lf 127004935774371) (lf 127004935774371)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 46731190542357) (lf 3260687) (lf 46731190542357) (lf 46731190542357)) (node (lf 1433647) (lf 14630920282) (lf 1433647) (lf 1433647)) (lf 99135754491495030974873608) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3277117) (lf 1269787) (lf 1269787)) (node (lf 846777897163571364) (lf 139650460008506) (lf 846777897163571364) (lf 846777897163571364)) (lf 53331750412365) (lf 128108474179749)) (node (node (lf 1318945) (lf 3457381) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 119311441748167) (lf 69826438324271)))) (node (node (node (node (lf 286739) (lf 16040927441) (lf 286739) (lf 286739)) (node (lf 3422871587) (lf 3408249) (lf 3422871587) (lf 3422871587)) (lf 139100905971869) (lf 136904298930329)) (node (node (lf 9961593105864873607174) (lf 141304358969569) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 10201653272) (lf 128105521225897) (lf 128105521225897)) (lf 46734143692867) (lf 9298167940976811344076)) (node (node (lf 7822230220957885309060) (lf 3244315) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 117657945423896) (lf 16040583343) (lf 16040583343)) (lf 1053955576194228418) (lf 141302345490593)) (node (node (lf 1286173) (lf 3244363) (lf 1286173) (lf 1286173)) (node (lf 31339638497305) (lf 119861129461846) (lf 31339638497305) (lf 31339638497305)) (lf 14430150867) (lf 66527500738633))) (node (node (node (lf 172037) (lf 1859795) (lf 172037) (lf 172037)) (node (lf 55528894275619) (lf 3408255) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 122610379350227)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 15033491552) (lf 102815948431523) (lf 102815948431523)) (lf 1026932878448541828) (lf 52232909938767)) (node (node (lf 963853893275631750) (lf 3457321) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3557187619) (lf 125355600674856) (lf 3557187619) (lf 3557187619)) (lf 14832738507) (lf 6778806307)) (node (node (lf 12684894365) (lf 3359063) (lf 12684894365) (lf 12684894365)) (node (lf 34638710399003) (lf 15436873824) (lf 34638710399003) (lf 34638710399003)) (lf 1531274456545771540) (lf 7449960547))) (node (node (node (lf 1122313) (lf 140754200232120) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 11275378728) (lf 125906229469349) (lf 125906229469349)) (lf 17248526513) (lf 68725987057755)) (node (node (lf 14161191059) (lf 3178761) (lf 14161191059) (lf 14161191059)) (node (lf 3288703013) (lf 11275477032) (lf 3288703013) (lf 3288703013)) (lf 1035945575395639430) (lf 140202833862815)) (node (node (lf 101715631349911) (lf 3522869) (lf 101715631349911) (lf 101715631349911)) (node (lf 33538661720085) (lf 138550545711156) (lf 33538661720085) (lf 33538661720085)) (lf 14027448523) (lf 57731139264581)) (node (node (lf 6375858207) (lf 3375457) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 139653681234026) (lf 105015911211163) (lf 105015911211163)) (lf 990909030104334484) (lf 1071985919098699946))) (node (node (node (lf 1286277) (lf 210015244632126) (lf 1286277) (lf 1286277)) (node (lf 1035920284480454790) (lf 15301910628) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 83418980732527781374738436) (lf 3522835) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3154468903) (lf 15302008932) (lf 3154468903) (lf 3154468903)) (lf 1663051) (lf 53332690051105)) (node (node (lf 50031738707987) (lf 3490115) (lf 50031738707987) (lf 50031738707987)) (node (lf 846777897163456660) (lf 15033172040) (lf 846777897163456660) (lf 846777897163456660)) (lf 12396644407632502292496) (lf 125909249589412)) (node (node (lf 10625756950164884652048) (lf 3309933) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 11658900734477227884572) (lf 118211661586583) (lf 16040943823)))) (node (node (node (node (lf 1204357) (lf 17248886961) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 3506553) (lf 11476967587) (lf 11476967587)) (lf 4228341791) (lf 1117012018962530456)) (node (node (lf 1302663) (lf 17249067233) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123400) (lf 12080701492) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 46734412161093) (lf 9298154428528259072156)) (node (node (lf 2080579607) (lf 3277089) (lf 2080579607) (lf 2080579607)) (node (lf 11879702701) (lf 15436283928) (lf 11879702701) (lf 11879702701)) (lf 1679437) (lf 123709890896033)) (node (node (lf 6241361947) (lf 3178833) (lf 6241361947) (lf 6241361947)) (node (lf 12416622761) (lf 128657222615126) (lf 12416622761) (lf 12416622761)) (lf 14698602707) (lf 15638257893))) (node (node (node (lf 1220741) (lf 2039929) (lf 1220741) (lf 1220741)) (node (lf 55528894341157) (lf 3539327) (lf 55528894341157) (lf 55528894341157)) (lf 12819341489) (lf 121510733373595)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 1884295) (lf 129204361715875) (lf 129204361715875)) (lf 1630279) (lf 69825364451359)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (node (lf 417811) (lf 138549740404776) (lf 417811) (lf 417811)) (lf 990906280989769924) (lf 15504023779)) (node (node (lf 14832607389) (lf 3539287) (lf 14832607389) (lf 14832607389)) (node (lf 11584834534455804051482) (lf 139653010145376) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 121510599237843) (lf 7181459499))) (node (node (node (lf 684626317392527492) (lf 8389369917) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 8412526037914533249156) (lf 12483338298) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17248493729) (lf 51133398294557)) (node (node (lf 12013756563) (lf 3195149) (lf 12013756563) (lf 12013756563)) (node (lf 499757) (lf 12483436602) (lf 499757) (lf 499757)) (lf 40136939708425) (lf 140202699612367)) (node (node (lf 119307817394325) (lf 3473719) (lf 119307817394325) (lf 119307817394325)) (node (lf 11363464594523139899412) (lf 117660227125306) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13893198023) (lf 55531981545509)) (node (node (lf 14966595743) (lf 3514795) (lf 14966595743) (lf 14966595743)) (lf 855787295844155546) (lf 47834326425623) (lf 8389484621))) (node (node (node (lf 1679517) (lf 140203773386943) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 15704563818) (lf 22542605918217) (lf 22542605918217)) (lf 6644392003) (lf 121510733455565)) (node (node (lf 99516071190675) (lf 3277077) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 15704662122) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 1585320401457348640)) (node (node (lf 102815008792731) (lf 3342661) (lf 102815008792731) (lf 102815008792731)) (node (lf 1396149973103820838) (lf 16643981384) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1008921229322190992) (lf 128108608643239)) (node (node (lf 123705863954585) (lf 3285391) (lf 123705863954585) (lf 123705863954585)) (lf 16980091067) (lf 972895731106496662) (lf 16040911023)))) (node (node (node (node (lf 1335431) (lf 130857454665904) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 3375485) (lf 12013854883) (lf 12013854883)) (lf 8523341871) (lf 52233044189211)) (node (node (lf 1695903) (lf 17249050849) (lf 1695903) (lf 1695903)) (node (lf 58827831877675) (lf 1105992) (lf 58827831877675) (lf 58827831877675)) (lf 97926090784102505085681668) (lf 53332690034767)) (node (node (lf 5838659603) (lf 3227941) (lf 5838659603) (lf 5838659603)) (node (lf 1450159) (lf 139648178307096) (lf 1450159) (lf 1450159)) (lf 5436448837) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3227987) (lf 4093878293) (lf 4093878293)) (node (lf 136901614280873) (lf 123159932829786) (lf 136901614280873) (lf 136901614280873)) (lf 14698569875) (lf 15638257833))) (node (node (node (lf 73735) (lf 206716307046456) (lf 73735) (lf 73735)) (node (lf 95119098552483) (lf 1106053) (lf 95119098552483) (lf 95119098552483)) (lf 12819308705) (lf 999920078253867210)) (node (node (lf 5570207763) (lf 3326211) (lf 5570207763) (lf 5570207763)) (node (lf 1053937981860438178) (lf 16644104312) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12027628456416746422278) (lf 123710025195735)) (node (node (lf 18143619751945) (lf 3178801) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148170915) (lf 116560312827956) (lf 12148170915) (lf 12148170915)) (lf 6376005711) (lf 15772475619)) (node (node (lf 2214846487) (lf 3490139) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559987) (lf 138553766936676) (lf 105016045559987) (lf 105016045559987)) (lf 121510599237829) (lf 13355938164155175485482))) (node (node (node (lf 630801) (lf 17181941948) (lf 630801) (lf 630801)) (node (lf 2751782947) (lf 14228168788) (lf 2751782947) (lf 2751782947)) (lf 1153025970829394080) (lf 53332555767837)) (node (node (lf 29138736029715) (lf 3326221) (lf 29138736029715) (lf 29138736029715)) (node (lf 11879686309) (lf 14228267092) (lf 11879686309) (lf 11879686309)) (lf 57729796874309) (lf 9371954918371161194702)) (node (node (lf 7969822190145161576596) (lf 3391803) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103916265447589) (lf 15436562490) (lf 103916265447589) (lf 103916265447589)) (lf 16040714439) (lf 6778560549)) (node (node (lf 12819095703) (lf 3342691) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 1540282755446358038) (lf 1639368545190641708))) (node (node (node (lf 385041) (lf 1153061708313116862) (lf 385041) (lf 385041)) (node (lf 89464347826474012186542088) (lf 16912523388) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15235326147) (lf 139103053766813)) (node (node (lf 117110136283283) (lf 3375385) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702695) (lf 16912621692) (lf 11879702695) (lf 11879702695)) (lf 120410282221763) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 3342663) (lf 120409073885339) (lf 120409073885339)) (node (lf 1396149972701069334) (lf 119860995244116) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5704933443) (lf 131407143297191)) (node (node (lf 15100813469) (lf 3359091) (lf 15100813469) (lf 15100813469)) (lf 139100906021037) (lf 136903762043093) (lf 131407411994831))))) (node (node (node (node (node (lf 155655) (lf 140203773452463) (lf 155655) (lf 155655)) (node (lf 2885984291) (lf 3539315) (lf 2885984291) (lf 2885984291)) (lf 16980091053) (lf 136904298930389)) (node (node (lf 385055) (lf 141304359002337) (lf 385055) (lf 385055)) (node (lf 92919941079177) (lf 1105937) (lf 92919941079177) (lf 92919941079177)) (lf 15235375299) (lf 139103322218653)) (node (node (lf 6641530511650192507012) (lf 3522841) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 102264782405656) (lf 16040452267) (lf 16040452267)) (lf 129207314800843) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3490121) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825541145) (lf 136353669906516) (lf 3825541145) (lf 3825541145)) (lf 6107586627) (lf 1071984270166769830))) (node (node (node (lf 873787397950718084) (lf 811059) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351717) (lf 3539325) (lf 1351717) (lf 1351717)) (lf 17114325179) (lf 12765570287955624935450)) (node (node (lf 270353) (lf 17249018081) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 14630469639) (lf 96218878664867) (lf 96218878664867)) (lf 125908377182403) (lf 53332690001951)) (node (node (lf 118208171548823) (lf 3375401) (lf 118208171548823) (lf 118208171548823)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (lf 761933) (lf 1859683)) (node (node (lf 12684861595) (lf 3473749) (lf 12684861595) (lf 12684861595)) (node (lf 136901614182553) (lf 138553095848026) (lf 136901614182553) (lf 136901614182553)) (lf 46734814781461) (lf 16712016041))) (node (node (node (lf 1237127) (lf 136904835801273) (lf 1237127) (lf 1237127)) (node (lf 125906229436579) (lf 10200743941) (lf 125906229436579) (lf 125906229436579)) (lf 12685090977) (lf 1810525)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 10200743953) (lf 3020251173) (lf 3020251173)) (lf 127008023109831) (lf 140202833862871)) (node (node (lf 10330428900450345582600) (lf 3424565) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 15436513332) (lf 1482805) (lf 1482805)) (lf 7449731143) (lf 8634112179769926238370)) (node (node (lf 6375596059) (lf 3277151) (lf 6375596059) (lf 6375596059)) (node (lf 103916399583387) (lf 17047535742) (lf 103916399583387) (lf 103916399583387)) (lf 8117540287063797563540) (lf 130857656139946))) (node (node (node (lf 1286289) (lf 2089087) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 15033171973) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 46732801155093) (lf 3293455) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288719399) (lf 15033171985) (lf 3288719399) (lf 3288719399)) (lf 12101532526851584983048) (lf 9371950412022486253726)) (node (node (lf 32437673631771) (lf 3277119) (lf 32437673631771) (lf 32437673631771)) (node (lf 846777897163571348) (lf 14227767368) (lf 846777897163571348) (lf 846777897163571348)) (lf 53331750412361) (lf 127558718603460)) (node (node (lf 53328528793625) (lf 3506533) (lf 53328528793625) (lf 53328528793625)) (lf 68723570810925) (lf 122610110881991) (lf 1648378493627121710)))) (node (node (node (node (lf 548883) (lf 16040927409) (lf 548883) (lf 548883)) (node (lf 6644129827) (lf 3424633) (lf 6644129827) (lf 6644129827)) (lf 9298010295745849426076) (lf 1117015867454570708)) (node (node (lf 1302673) (lf 17249067257) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 11274616839) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55530236715075) (lf 8265136760400524181660)) (node (node (lf 1237015) (lf 3277083) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 119856968712216) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1053962173398221003) (lf 123709890961617)) (node (node (lf 2214830107) (lf 3260747) (lf 2214830107) (lf 2214830107)) (node (lf 66524279119913) (lf 123159664394326) (lf 66524279119913) (lf 66524279119913)) (lf 14698586323) (lf 66527500738601))) (node (node (node (lf 303109) (lf 1859763) (lf 303109) (lf 303109)) (node (lf 29140078370853) (lf 3441023) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 122610379350219)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 15301640199) (lf 129204227498147) (lf 129204227498147)) (lf 1026937276495052932) (lf 69825364451415)) (node (node (lf 963857191877664902) (lf 3506473) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3557187603) (lf 15436415016) (lf 3557187603) (lf 3557187603)) (lf 14027432133) (lf 7181459523)) (node (node (lf 14832378013) (lf 3408215) (lf 14832378013) (lf 14832378013)) (node (lf 33539064487963) (lf 128657893703776) (lf 33539064487963) (lf 33539064487963)) (lf 1531270608053633044) (lf 7449960523))) (node (node (node (lf 40134926082057) (lf 136904768684216) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229502117) (lf 12080021509) (lf 125906229502117) (lf 125906229502117)) (lf 17248526497) (lf 53332555816989)) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 401453) (lf 12080021521) (lf 401453) (lf 401453)) (lf 1035945575865442438) (lf 122610245099727)) (node (node (lf 119307817394327) (lf 3359031) (lf 119307817394327) (lf 119307817394327)) (node (lf 11363464596172608782372) (lf 139650057355316) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14027448519) (lf 57731139264549)) (node (node (lf 10805829787) (lf 3408225) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 138555109113976) (lf 102816351084699) (lf 102816351084699)) (lf 990910679573102740) (lf 8389484645))) (node (node (node (lf 1417349) (lf 210015244501054) (lf 1417349) (lf 1417349)) (node (lf 1035923583082487942) (lf 1884165) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 83418980840616371454885892) (lf 3178773) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243499) (lf 1884177) (lf 4228243499) (lf 4228243499)) (lf 58829979623499) (lf 53332689952801)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228325399) (lf 15301640264) (lf 4228325399) (lf 4228325399)) (lf 14027448525) (lf 127558718357668)) (node (node (lf 10805829789) (lf 3342701) (lf 10805829789) (lf 10805829789)) (lf 12685107381) (lf 122609976533143) (lf 16040943791)))) (node (node (node (node (lf 1335429) (lf 15638077617) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 3539321) (lf 12013838499) (lf 12013838499)) (lf 8523341883) (lf 1117015867454570648)) (node (node (lf 1433735) (lf 17249050873) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034107016) (lf 12482723847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55530505183301) (lf 9298167940976408625308)) (node (node (lf 47830836387863) (lf 3359011) (lf 47830836387863) (lf 47830836387863)) (node (lf 11879702701) (lf 128653061865496) (lf 11879702701) (lf 11879702701)) (lf 5436448843) (lf 141302345474209)) (node (node (lf 2214830101) (lf 3211601) (lf 2214830101) (lf 2214830101)) (node (lf 12416622745) (lf 136353804124246) (lf 12416622745) (lf 12416622745)) (lf 14430134467) (lf 136904835916005))) (node (node (node (lf 1351813) (lf 25233924200) (lf 1351813) (lf 1351813)) (node (lf 88253503491431971867082756) (lf 57349) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819341473) (lf 122610245066907)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 47833655337027) (lf 69825364418639)) (node (node (lf 13745439023113) (lf 3260715) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840803) (lf 139649252048936) (lf 3959840803) (lf 3959840803)) (lf 1695823) (lf 15772459235)) (node (node (lf 8117414157133615939732) (lf 3359067) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11584834534455803985946) (lf 15436906596) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 119311307530437) (lf 7181262891))) (node (node (node (lf 756683911430455428) (lf 208915598639164) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526040113556504708) (lf 589829) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 855787295642878112) (lf 68725718605853)) (node (node (lf 14161240211) (lf 3244301) (lf 14161240211) (lf 14161240211)) (node (lf 11879686315) (lf 589841) (lf 11879686315) (lf 11879686315)) (lf 57729796874311) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3506487) (lf 119309428007061) (lf 119309428007061)) (node (lf 11363464596172608667668) (lf 119859250413626) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14966972619) (lf 7047258181)) (node (node (lf 10671579287) (lf 3228003) (lf 10671579287) (lf 10671579287)) (lf 846779546229620890) (lf 52232641372183) (lf 8389484589))) (node (node (node (lf 1679533) (lf 140754603065566) (lf 1679533) (lf 1679533)) (node (lf 57727112241189) (lf 16643981317) (lf 57727112241189) (lf 57727112241189)) (lf 97322144410151951708749891) (lf 139103053766869)) (node (node (lf 117108257235091) (lf 3211543) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 16643981329) (lf 7449600047) (lf 7449600047)) (lf 12175328513094859710530) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3162439) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149973103820822) (lf 16912449608) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 1728595) (lf 128108608413863)) (node (node (lf 15100813471) (lf 3309935) (lf 15100813471) (lf 15100813471)) (lf 103916399665325) (lf 999917878962077846) (lf 17114718415)))) (node (node (node (node (lf 1597575) (lf 140753461969072) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 3391869) (lf 15235080355) (lf 15235080355)) (lf 8523341855) (lf 51133398278171)) (node (node (lf 1695919) (lf 2105597) (lf 1695919) (lf 1695919)) (node (lf 58827026554915) (lf 14227767303) (lf 58827026554915) (lf 58827026554915)) (lf 97926681079912863791333380) (lf 69825498701915)) (node (node (lf 5838725143) (lf 3309861) (lf 5838725143) (lf 5838725143)) (node (lf 11879686313) (lf 98967321215016) (lf 11879686313) (lf 11879686313)) (lf 6241787981) (lf 9445746397716005191840)) (node (node (lf 6241361941) (lf 3277139) (lf 6241361941) (lf 6241361941)) (node (lf 136901614280857) (lf 125358956118106) (lf 136901614280857) (lf 136901614280857)) (lf 8043744303020015894674) (lf 136904835915945))) (node (node (node (lf 188423) (lf 206716307046456) (lf 188423) (lf 188423)) (node (lf 99517145063587) (lf 139269) (lf 99517145063587) (lf 99517145063587)) (lf 17248542905) (lf 999920078253867162)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 16912449543) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027664488512300269574) (lf 123710025195727)) (node (node (lf 10330320810210796666888) (lf 3211569) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (lf 7449747535) (lf 15504007363)) (node (node (lf 4228128799) (lf 3178845) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559979) (lf 139653278580836) (lf 105016045559979) (lf 105016045559979)) (lf 121510599237781) (lf 131407411962027))) (node (node (node (lf 237573) (lf 140754468700348) (lf 237573) (lf 237573)) (node (lf 3154452519) (lf 14362001413) (lf 3154452519) (lf 3154452519)) (lf 1153025970560958624) (lf 68725987057741)) (node (node (lf 46730922074131) (lf 3162383) (lf 46730922074131) (lf 46730922074131)) (node (lf 12685025453) (lf 14362001425) (lf 12685025453) (lf 12685025453)) (lf 44535120437257) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3440955) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103916265447573) (lf 128655343566906) (lf 103916265447573) (lf 103916265447573)) (lf 16040845519) (lf 13134550210374361710628)) (node (node (lf 14966579351) (lf 3375461) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 1540278906820018198) (lf 1639378441197944876))) (node (node (node (lf 647185) (lf 1153061708313116862) (lf 647185) (lf 647185)) (node (lf 89464347826477860678582280) (lf 17046683653) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 99516339658901) (lf 3408153) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 17046683665) (lf 12819243183) (lf 12819243183)) (lf 129206375243971) (lf 123710025212113)) (node (node (lf 102815008776339) (lf 3375433) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (lf 5704933395) (lf 1071984270166999238)) (node (node (lf 15100813465) (lf 3391859) (lf 15100813465) (lf 15100813465)) (lf 139100906021021) (lf 119311441764505) (lf 131407411994799))))) (node (node (node (node (node (lf 286727) (lf 9372022478413690945710) (lf 286727) (lf 286727)) (node (lf 6644080675) (lf 3252619) (lf 6644080675) (lf 6644080675)) (lf 16980091037) (lf 123709622493337)) (node (node (lf 647199) (lf 17249067261) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 1187975) (lf 128105521160359) (lf 128105521160359)) (lf 8338874188302428700867) (lf 139103053717709)) (node (node (lf 7822122132367603810436) (lf 3162395) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 10201137176) (lf 12819226791) (lf 12819226791)) (lf 129207314768067) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3162443) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120639529) (lf 138552693194836) (lf 8120639529) (lf 8120639529)) (lf 6107586579) (lf 1071983720075411622))) (node (node (node (lf 1089541) (lf 679987) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 17114325167) (lf 12765561280206010400794)) (node (node (lf 401425) (lf 2105569) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 14630838362) (lf 102816082665643) (lf 102816082665643)) (lf 125908377247941) (lf 69825498701903)) (node (node (lf 118208171532435) (lf 3408169) (lf 118208171532435) (lf 118208171532435)) (node (lf 434227) (lf 119858042454056) (lf 434227) (lf 434227)) (lf 14027432139) (lf 7181475939)) (node (node (lf 14832345243) (lf 3490133) (lf 14832345243) (lf 14832345243)) (node (lf 1116994424494424216) (lf 139652607492186) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 51132995510293) (lf 1117020816129425576))) (node (node (node (lf 1368199) (lf 140754200363224) (lf 1368199) (lf 1368199)) (node (lf 99517413531813) (lf 10201636888) (lf 99517413531813) (lf 99517413531813)) (lf 17248526521) (lf 53332555817045)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 10201735192) (lf 4094009387) (lf 4094009387)) (lf 963883583311200390) (lf 123710025162911)) (node (node (lf 101715094462613) (lf 3473717) (lf 101715094462613) (lf 101715094462613)) (node (lf 33538661834773) (lf 128654940913716) (lf 33538661834773) (lf 33538661834773)) (lf 7449862223) (lf 1876069)) (node (node (lf 4228112407) (lf 3318163) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 136355146301546) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573217428) (lf 130857655943338))) (node (node (node (lf 1417361) (lf 69826438225983) (lf 1417361) (lf 1417361)) (node (lf 127005338427555) (lf 15033475168) (lf 127005338427555) (lf 127005338427555)) (lf 5570601027) (lf 105181121531399715726917660)) (node (node (lf 46732801187861) (lf 3326223) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228259887) (lf 15033573472) (lf 4228259887) (lf 4228259887)) (lf 12101532530700077023240) (lf 1843297)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 828761849185206420) (lf 14362001480) (lf 828761849185206420) (lf 828761849185206420)) (lf 53331750395977) (lf 127558718603428)) (node (node (lf 53328528777241) (lf 3539301) (lf 53328528777241) (lf 53328528777241)) (lf 68723570810909) (lf 122610110881943) (lf 16040943847)))) (node (node (node (node (lf 548899) (lf 16040730801) (lf 548899) (lf 548899)) (node (lf 87650737709102135901454371) (lf 3449251) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 1008925627905638552)) (node (node (lf 1433745) (lf 17249067233) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 11275395112) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 46734412128323) (lf 9298167940976811344028)) (node (node (lf 1677910035) (lf 3178785) (lf 1677910035) (lf 1677910035)) (node (lf 1450033) (lf 123155503644696) (lf 1450033) (lf 1450033)) (lf 1053962173263995074) (lf 141302345474265)) (node (node (lf 1946378261) (lf 3342667) (lf 1946378261) (lf 1946378261)) (node (lf 66524279119897) (lf 125358687682646) (lf 66524279119897) (lf 66524279119897)) (lf 14295916739) (lf 57731139051561))) (node (node (node (lf 565253) (lf 1728691) (lf 565253) (lf 565253)) (node (lf 55528357437477) (lf 3473791) (lf 55528357437477) (lf 55528357437477)) (lf 1144019321196232862) (lf 122610379350171)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 15301927012) (lf 129205167038635) (lf 129205167038635)) (lf 8412670172895966150788) (lf 52232909938719)) (node (node (lf 963857191810515078) (lf 3522857) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 483379) (lf 128654135607336) (lf 483379) (lf 483379)) (lf 14832771277) (lf 7181459491)) (node (node (lf 12684861589) (lf 3424599) (lf 12684861589) (lf 12684861589)) (node (lf 34638576115739) (lf 136354475212896) (lf 34638576115739) (lf 34638576115739)) (lf 12544200348022960848916) (lf 7449960491))) (node (node (node (lf 79790579942186610048679940) (lf 1153058409375531192) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6641602578041397330052) (lf 12080685108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12416589985) (lf 51133398294605)) (node (node (lf 12013723795) (lf 3227913) (lf 12013723795) (lf 12013723795)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 44535120453701) (lf 140202699612375)) (node (node (lf 119309428007063) (lf 3408183) (lf 119309428007063) (lf 119309428007063)) (node (lf 11363464596172608782356) (lf 12482838586) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14966989007) (lf 6778806341)) (node (node (lf 10805829783) (lf 3440993) (lf 10805829783) (lf 10805829783)) (node (lf 855787295844221098) (lf 139654620758136) (lf 855787295844221098) (lf 855787295844221098)) (lf 1761367) (lf 7181475917))) (node (node (node (lf 1679493) (lf 1720444884026638398) (lf 1679493) (lf 1679493)) (node (lf 1035923583015338118) (lf 1884293) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 6644359235) (lf 139103322218715)) (node (node (lf 83418980840616371656237060) (lf 3195157) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449468971) (lf 1884305) (lf 7449468971) (lf 7449468971)) (lf 58829979639883) (lf 53332555735073)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4228276247) (lf 1884232) (lf 4228276247) (lf 4228276247)) (lf 15101206735) (lf 131407277777123)) (node (node (lf 123705863954589) (lf 3162479) (lf 123705863954589) (lf 123705863954589)) (lf 12685107373) (lf 999917878962176198) (lf 17114718439)))) (node (node (node (node (lf 1597573) (lf 140753462165712) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 3187075) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 1117015867454554264)) (node (node (lf 1695879) (lf 141304224751841) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 55531042054213) (lf 1826911)) (node (node (lf 5838675991) (lf 3457315) (lf 5838675991) (lf 5838675991)) (node (lf 11879702697) (lf 136349643374616) (lf 11879702697) (lf 11879702697)) (lf 5167996997) (lf 123709622460577)) (node (node (lf 4093911069) (lf 3260753) (lf 4093911069) (lf 4093911069)) (node (lf 16711622837) (lf 138552827412566) (lf 16711622837) (lf 16711622837)) (lf 14430134419) (lf 128108608659625))) (node (node (node (lf 1613957) (lf 206716307046456) (lf 1613957) (lf 1613957)) (node (lf 88255274378863047984037892) (lf 1105925) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17248542909) (lf 122610245001371)) (node (node (lf 1812111379) (lf 3285391) (lf 1812111379) (lf 1812111379)) (node (lf 129205167022243) (lf 15704580202) (lf 129205167022243) (lf 129205167022243)) (lf 47834058006599) (lf 69825364418591)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840787) (lf 102266661453876) (lf 3959840787) (lf 3959840787)) (lf 5436465227) (lf 15369789635)) (node (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 11584825526706189451290) (lf 128658162139236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510330785989) (lf 61030076801099))) (node (node (node (lf 237585) (lf 141304224522429) (lf 237585) (lf 237585)) (node (lf 8412526040113757855876) (lf 1089608) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1153025970829459632) (lf 53332555767885)) (node (node (lf 7748434236364146507923) (lf 3260685) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11611234469) (lf 1187912) (lf 11611234469) (lf 11611234469)) (lf 44535120453641) (lf 140202699579599)) (node (node (lf 6789122479188201341064) (lf 3522871) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103915996995733) (lf 123157785346106) (lf 103915996995733) (lf 103915996995733)) (lf 16040714443) (lf 7047258149)) (node (node (lf 12819095707) (lf 3260771) (lf 12819095707) (lf 12819095707)) (lf 855786745484361882) (lf 1540282755446358086) (lf 8389435469))) (node (node (node (lf 918828892453732484) (lf 140754603065534) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89462576903014139050622984) (lf 16644087928) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13356277955) (lf 121510733455517)) (node (node (lf 99516339626131) (lf 3227927) (lf 99516339626131) (lf 99516339626131)) (node (lf 91277957943850287122169894) (lf 16644186232) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 120410416455883) (lf 1585320401457250336)) (node (node (lf 102814874558611) (lf 3211591) (lf 102814874558611) (lf 102814874558611)) (node (lf 1396146674166186006) (lf 17046683720) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5839167571) (lf 131407143526599)) (node (node (lf 10805813401) (lf 3342703) (lf 10805813401) (lf 10805813401)) (lf 103916399665309) (lf 999917328870719638) (lf 17114718383)))) (node (node (node (node (lf 1335443) (lf 1153052362061512880) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 3416479) (lf 12013887651) (lf 12013887651)) (lf 11732696719070832476190) (lf 52232909905947)) (node (node (lf 927837191354318982) (lf 17249050849) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831894059) (lf 14228185172) (lf 58827831894059) (lf 58827831894059)) (lf 97926681115943859833552900) (lf 53332690034719)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686313) (lf 102265856147496) (lf 11879686313) (lf 11879686313)) (lf 663629) (lf 9445746397716005126304)) (node (node (lf 6241624093) (lf 3375445) (lf 6241624093) (lf 6241624093)) (node (lf 12416524441) (lf 15436824666) (lf 12416524441) (lf 12416524441)) (lf 1744981) (lf 16712016101))) (node (node (node (lf 319495) (lf 141303956185305) (lf 319495) (lf 319495)) (node (lf 125905424130211) (lf 1187845) (lf 125905424130211) (lf 125905424130211)) (lf 12819243169) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 3416479) (lf 3422740499) (lf 3422740499)) (node (lf 1053944578930204834) (lf 16912539772) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 118211393151171) (lf 140202833862875)) (node (node (lf 10330428900450345598996) (lf 3309873) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824099) (lf 119858847760436) (lf 12550824099) (lf 12550824099)) (lf 5302214727) (lf 15504007331)) (node (node (lf 6375612447) (lf 3277149) (lf 6375612447) (lf 6375612447)) (node (lf 105016045559963) (lf 15705358442) (lf 105016045559963) (lf 105016045559963)) (lf 119311307415701) (lf 131407411765419))) (node (node (node (lf 630789) (lf 140754468700348) (lf 630789) (lf 630789)) (node (lf 10846892702916925472774) (lf 14362386518) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1153024871049330848) (lf 68725987057693)) (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 14362484822) (lf 12684992677) (lf 12684992677)) (lf 12101532530700077023300) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576584) (lf 3506491) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101716973625493) (lf 136351925076026) (lf 101716973625493) (lf 101716973625493)) (lf 8781650092566125297862) (lf 128108474425541)) (node (node (lf 14966841503) (lf 3391845) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 1540282755446259734) (lf 1957999))) (node (node (node (lf 253959) (lf 140203706269886) (lf 253959) (lf 253959)) (node (lf 89464347826477860678565896) (lf 17046741118) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14161600707) (lf 139103322218709)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 17046839422) (lf 16040468655) (lf 16040468655)) (lf 129207314784459) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 3408201) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825639465) (lf 125358553464916) (lf 3825639465) (lf 3825639465)) (lf 6107619411) (lf 1071984270166999206)) (node (node (lf 8264866511433774596240) (lf 3424627) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685058221) (lf 136904298930391) (lf 140203773485263))))))
set_option maxRecDepth 524288 in
private def p2458048 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c7c259856109c131ee52e8c7b112229f2683c02f0056341a6a1c33907da0d8a63dca4d18f6229c5324c7b805200ac63b8a75071220e450988c5120605140f18a111186260c4958a091192289c08689c910da103c1b8841514a20fb46a08c7b149135061c9832308a931ee016802918f5272601780290d2e1bb434e8a610b2617dc2598d5691cf272445ec08b117a239a63bc11718ed349e1ef83b299cf20b43e24c838b26350263bcc7711460df442487a51905323e4d08a1f1399320e1c28a4898ef29744518c770bfe17ec5328a59190600bc01585b10c8a196442c8a78990b209c2d64c83934e23144a48d2f1092323c1cb8327149931de4518a5d021a00bc016802b00523524526832718ee29f46738371190629641a88943129222fc46288fd12fe269c0a28d430b6229545328c138dde304c2744c83805e00b4014858b0be6212c4238a5509660e843c48a49190a09ea63bcd49149a0c9c017802d005631dc52c8351129223144d38c750b5a29842ba86cf0be131de6a48a4d064e31dc46189471905339e6a48a4d064e00bc01580291a4e320c52c89411286252446488bf118a289c47e89a7028a350c2d88ce714c931de42387890b1617cc259802f005231da6b7c477099135b619383509a8700bc0158d429ad70fe44304d6983060f5a497ca1504f6231e463892e9253283c4944d67994227726b2cbe310a9358e4a083509ac332e462c4d5f80ee129c3b54be397c625126aec6a310d9356e36b8d59900621d26abc4e114a9355665089ca9aa70c1c04f4d519182273a60bcc17144d353e3cc88469a8f240c4628d469a9b1a9c37b8d4b8a7a21a26a4c3971095351e50988389a8b287c4a14c8f805a00ac6474d438b5a31d42ba8a611a831aec2f84c83805a00ac641884a9a4f00b40158c4f0d2e212c1cb8d27149934fe3d288489a7b287c4ef4d3b8806218a69ccbf5124934de5098d3593a6240a699c4770b8534c64608a0c920f285c4834d2f8f3229b2696c86d0a8e21aa695c33907a134a6045816f11be242650c89089a4f0d4468f89409a4b1a8c691c839194621b2690c5d70a8a21a268fc8c9144e21b268ec2771491346e017802b1a29346644d88589a2f129c03b4d158aee16b2689c8c31255344644288589a1f1fbc40c4d0d8d9a14143214d0b87e6216a684c4a10b85341e32c85b09a0b1e74681c3a1109134063f7887699ff1a1c42c4cfd8646117267dc83b19f3215467bca0b19eb287c50e4cf38bf62132678c5fb109531d6017802b18e933be1cb884899db162c2f94ceb97ea2502674c3a10f4a31f2673c6eb10d933962128bf099c71a744364ce18d2e17c266fc58b0bf21b142f84cdd805a00a4638cc7104f5325e64b892a98f731ec13d4cdb8da217da66cc3f910b5335e649894c99ab1ccc669c24b0ecd3346191845e90fb28fc51b887d0dae1b6404f487d947e28dc2fb84c50ef6027c214887c999b16346664ccf9132216a666c66b0c79252e463894a99970e846574cc98bfe318a661ccc31341331e1a88cc59286330e45f8cc1941620e265fc40500ed32f641d8a0b143e250c1a84cbb918a269a65cc5ad196f278c4fc89a4996b0d44659c9a71963274c4a44caf86460a4a656ca1f134132ae1a8875d195330944a34ca78cfe170a652c39304960a3a651ca09194328a45134c9f86460a3a64ec6cf0bed326e32588549933260c64bc9f9142132565138c939192324650488389243281c4904c8f99062122646c3b112b323244ac4c8b910e2162644c329190f00b4015835098e331c44954c8589ca26144964c83872e0d4452649798f2a211a459ca3d005e00a40018a35011623844598979107a12f450984e5130b23144c24c81935e283c5164c7f872e31f6451884898f71e4452a4c79940e25e263bc98309ca295263ac5790b5931ce4c18c719186284441d4c6f9192282441d4c6d8fde207a635c83b185b30b44a14c6981162374455893b06213176017802918b9319e2bc8a5898cb100c22f4c639142211a630ca7918bf221c201885a98bb139429c84e8926b27cc49a4c5b86520f7c1a64c59892e1d7262bc60b1095315625385bf06d210041ff807698a715e44144c518a562162627c58b0bf617c2626c13306e931162ad8c449897098c3ce878298931fc404f4c478fce1f2a622c30b013d310e444887498831cfc0124c3f85620f5a61ec5db022e2c3a61dc82f078618f261cc42d0856027a61bc5a9096612242434c358fea30ce44188749863220c42d4c2f93be30b650f8a0a9857033c4184c29885a1b6443f4c27830618f2612c8c313c5308e08b83749843125c2d44c1f8bb616ac60b89aa983b22fc4a1834e98371cec4184c1981be16aa60bc8c9133d305646489ab0bad304e3c4884697fb00441198bfc982319e403b4c0f867e0d040124c0d8fd21f12605c8df1813018c457c8af11a5301e45580df180b22a40084c038e82141c3e44c018e821d0c0124bff80222ff603188a9142e23425fdca1711512fe61b98bf794122fd6514894c97e71414369863a97e30ce41f683d097df10544354bed892e2daa5f5c501090d2fa60088be7811622b450c88de97cb237c0454be3918228825f0c9fb145228225efc47b08f21f0a5eec5950b2e00925edc2630f052f66112876a97af12943b54bd5847a0d9a5e9c1010b91) (ReplayFast.packedGroup 6 0x1e3441a48c595e638045658231159e388c7008acb1bf608c456788c5072a2b1a462ce1515ee386c7008acb0f1a37ec1be883b142623144818a0911922534705859f04622b3c11489fd044a2bcc3938a83147e38bc1b483251c0e16042c1811706ee004470f82731152050c45581951bf938be70a8af71c363804565878d1bf60df441d8a13118a240c06c81171c3d38b62c08c049c571a5c31d4e1f86fa05040268ad69bf7382c70a8af71c36173c7008acb0f1a08c456782251c3e2b1c1c8883b1412284c46488c5129a240c6fd836306d60c9406c811706ee09cc0a04dfb9c022b2c5798dfb046238a62018ace9c3f02b4055808d150e04041b38157067a04ba70ccdfb15e5384e439881c9c17386c7008acb04622b3c4fe822515e61c9c56d85771c0e382c71183629c172bcc4d089fd1c022b2c117822904622b3c70d8adb0e4e15dc70382250f9a2bec7058ac71c26383e3e78e190b5612447074e1395e626847008acb045e08a41188acf1c2a386c4fe87cf1c261f3457d8ae70c8a3462709cadb0aee173c11286e70c22384c3ad85a89c271c9c2bb8e07150628fc05086590cb62bec03188d1115622a47058e1306c612441fc801115a60cdc4144e0b82aa382c1b44e1b9c022b2c1188acf15be386c1ca8af31bf638045658225046208bc1148e1f15b62b3c4d08ac715e62b5c24b8e190c8a389e20188609c3f2b7c5678af31c46387c2de87cd15f6389644e88629c3f2bcc1b48dfb1c3e16ec4304e1f8b16024403485cb1c3e19d42864e23880637ea70fca87148620b419d833d004a121c2618aee9c372bcc6fd8e01159608c45678229045e26841128af3150628fc0508e1b158e17f43008ad715b62b9c24b87cf1c3e03642d885ad0cb638862bd857d17fd387e201836a9c3b20ec5fb83749c3738045658231159e089470d840306d616f44304e1b826208c4567822508060194521836306d60cf40834e198b6216a43e78e189c2b38045658231159e08a411789fd13420894579875b1c22385456f86030bf62b1c56d87cd0f9e2bec70686450b6216a470cc57b1c1d38565798e131c2a2b6a70bc94d145223ea70acaf30e4e1f3457d8e0d0cea16f457183670afe381a709c7270aee381c2d680d906cd384642188451bdd383e5418a3f014203740718bfe9c1b225442c4e0b87f22b4c704c32f1051381e19288289c0b19d442c4e0195de38045794e038fbe206a700c79b1bff02c405787cd1042227457d44d38bba134c0a048ad943222b2605cc0b011537f647680ec8f770c9c1ba44f38f7614642794dfb8f9a2bea6fcc0e1069d34560728d1498db02c4057888318d937de57787ef103937d646880629be7201c40e4df18d2e1c7a6f7c0b1015e20826f6ccf7107137ae05880af0fde206a6f4cdd515e5379e2bb8de581ca16aa6f1c38f107130164558c049bc3103c6efc3d908b537761ec845e9bb720d40728dd9942632ec2d54dd781ca0d3a6eac7cd15d534362c98d0c9ba721ac43685470d5236e604587e511ca271c4fa46319062120c6dc863110b1374614d82a10c4618840b3816b09e213b45ff4987942e261a6e7c4790a5212ba6e6c58d0c79372e44e8cff90b633fc65f4dc98e4e2f043f38bc69b8f215450d8dc59192289c5f74dc38ae22082067c0cf025132fe2038cbe9b8314b43b24dbf8b26162c3494dbd8fe6099c3bf4dbb9b761a0c42c4dbb90b2216c3428cbe9b7331442844d81898a36026dbc531095136d601184c30efa1e0c3f982689b6714c42574db18fe6207a6d7c0ad01622b7c57385ff0e4136b6559809e9b571fbc5774da996ee1e3c5de4da78f1200d401b8a570f1e29bc5358da58e661da26d1c85910b610146084da18716367e02681449b3b2e642fd8b889b372dbc3c78b2c9b331a745d14d97839e076c22d4c118cf630426cac5570a96207a6c9c40306c933b62fe8cec9b231b0c38c4c498fe631226c7c32308ad363661788349b1708fc6c4c7390ecd361e5168d859a6220d26c1c9f9130536063f8877c9aff1ccc3b24d7d9ae2346a6bdc4a50ec935e63f7877e9aef10546ae4d75995a282a6b8c9a71aaf20dc4628a129a970b7c03b4d47873a212a68ec39d109133466508a1a98f729d463d8cd099bb0f6442d4cd1800629141d18d2f1091331e3f48c4298f7228c53a4c779192289c6ae4c619902175a51eca0f135d28d651489aa8007045c00149c991c627cc4b249978812216a495c7351061217e337885e8007000c63b8a75071e22de016802b064e331a43ec7350ecd017e29d8d4a8007043463b8a75149a044c63d800314fa31841c48a5d005600a46a3814503c6017c532887d107122ce1c98cfc90fb337c52c86c5005e00ac0148a0b142222fc46189a1130635c202fc02900560e246a38145026220e45058a11117e230c4d08d0714b229742c581e3147e28dc0138a6d14aa017c0298a4907260c8c3cd845d0526109c43e405f93061e4462e8cdd04ba22ca001ca4d18f6000a02ec39319a1000e014802b18ee29d41c48a5d021a044c6a3814503c6017c02e8a3d005e000c51a88391412284446488c3144e24ac4c18d1d10d621b42a389c903d6243c48988ab116e25d44cb84bd0ad6355a68ec02d0052103c1b8841514a20fb422d8459061e0e4c68e4d738cfe218a6b8c5ad0b6229542ba86450bee)) (q (ReplayFast.packedGroup 6 0x22544628aeb1be71e7c41048c58f5202c40578091011e37cc4624e6f906a1e2405880af1cdb22744104e6b8fbe21a2734cd511069399e112888581ca0d4237dc6fb0dfe221457b8e659a9e2bba731c8c913f60c9c4144e6186e6397e5168e5d941e254272dc231069a32a462c4c15946232ec2d4488595fe22145678383064e0d5c35d8ae315b6191460a4e55870620e2661c0e51927330c2d54c3781ca376441d4c158af21a5c64989b513f6289c310882910d213ac39287b70fbe1f0c57948a98e761f0a442c6ff0c222bfc3b78697015e02b464888c9144e21b4207840308b51dbe05780ad06fa3192308c35700d2019434a86bb0d250d5e048808d06ae3954371435780d201941ab86950d7e1a4a1adc3f307a10d5e04680911caa1b743168adb15be2b9c442835b0d2e19145438a430ede20b460a8af70c22396c454833d004a04bc61b8839015e02b4055837d02ae0d5c443845e91532b3c0988af7105a1a5c3228a8714860e0c41c8c37181e22a261bc5771412282c46488bf1356268461b85d691532bdc56783830aee1a5c322808f00ce2b4c15c8839141222a446489fb1cba1f245794e5d8e5e382272dce55110a18440988adb15ee2b7c57386970c8a080419d8acf070620e4454cacf0aee2a0c51f80a11412282c50688c9117e23044d589a1139e176c2eb85a91c6e02d408e846301ce004445488ab121e07a43794c158c8a02b4055808d150e01945218881182a396c00f833b021204bc0ab860e9cb72204424879f15d6278c72d87f915dd396e416808f00ce21dc3e583c7057130564168adb15be023c54388450c1e34741d28ad71cb639741348c150ece2baa60ac577092e2bbc2d48783133e12cc60a4e5d905a024454380230436131c3c18aee9cb7019c5218215049d39664d889d312a91dbe1ad808d0122395436e862f110a1a5c3b78aee9bd738241b989fd143e253a461c01f00421d123b7c88710621c9456d8adf0aee306c3998c4115d6230c06b810d1bd61dbc43b842515a6176c7048e57935a287c4fe4c41950e290c39e8c409cab1bec4424e4f9bfe2b1a707c15f158d37f61c48838910b2b6c56f8dfd15ee22142bb86970c8a383c56383891072393c5044e0f815a02ac0af8159073e0df406c8acb1c6e268445f8a0b1c1e20ea725c8390de635466a88a0c9bfb0244046806900ca37f437f86e311021a526fecdfd1095391e1ec88549bfb2b7c56d86970c8a37f41d18ac69bfb0e5c60f8ace98a733741a74c1f8aee394a442c10d15b62b7c2bb86970c8a02b40558c53159e307c57b85db110a26ac06c80e511922b1c5048dfd02c1307e56d86450d2e314c567810d15be15dc7238ac701ca307a723c0ad01560234543812f018e0e8c0b04c53815a02ac0468a8718a6391c57b812d073a0582723c10d15be15dc05680ab011a2a1c2ed89ab11922824096816106fa0e647234e4987220fe2723c83b1596383e3c88ad698a7043456f80d9110b15dc60f435b8122023403480650c561a4c372868d110a0d6c42d4631946a28221fcc79110750d6e315806900ca1a3437d8693011a024437288851c922b8c417882b15b62b7c34b8645015e02b47238e4b158e117404886311c9a26ac464899f06b6379c567435b8aee023c03383f906b62b4c15c87c915e626b445f89fd135623244cf85a909121dac575872718a60cd43e88e0e9c9b15dc6ff4e4b95b602b4055808d150e39347258e549aaf355c4d84e4d95be02b4055808d150e39542bb80ad015603647264e4795b62b7c2bb8697015a02ac7238ac71cae03647258e4d9c6e0d744cf815f119204347264e57815a02ac0468a871cab0564068812e9c97019452180cb0211391e7258e4715ed394e0728e371ca3267c727c117119239364d585da9c970f642018acf0712045c19380e50bb638ce719834e9c93008c00f862b00d2019434686c50b39391e218884a9c8b02c40578e438fd22072720ce0310d138fe1ec834c9c7b15dc2d44ceb99d60dd2719ca351281384671988209bff045c2ed49e393c62bcc05880af0122023c462883f1be71e646f949e39c2222247198848918b1f347208afa91872314579872701b237fc56387cd15f638f456d8e3f0c062b7c56b8577092e16b44d288c313c631643c48e41912a37ba71fcaf715e623146ff8ac71c7a2b6c3938ad71b1b1e2c6c68c589c7b1f3457d80b1015e18242fe86070b7a2bdc56f8ae715ae1e2c41a8a091192289c6458aff0d4638ee43487df1c73227440e439b8736212271bc5770b5538d60f286f69c671e645774be190522f8441d4e3180d201942de868c9bff2bcc3e68afb113a37fa70cc50b0c8537fe6ff8af30f9a216c57d4dff95e61f3457d84031c322bdc1ec80d9118a2b3c1c78355128622fc505883b15e61e246ff4e2f815e02ac3c4878d052a2b2a70cc1310e8e02c405780651486386444a88211c1a1e642de810b020e0d5c00f802101961d144184e238a16190270fc6a310d1380646489fb1c1123164628af71c020e841cb8acb04622b3a700c8c515ee31f45798225118a2bdc7008acb04622b3c05780ad107e388c22f4e1b822e2b1a70ac32f06e9380605780ab0f4a0a52462c8c5117e282c7004e0b881e105422d83f315a5381e3c488349c03089405780ab1bf62b2c41a8789052a37f61be88389bf7) (ReplayFast.packedGroup 6 0x1a52705cdab15fe22747058aff1bde3acc3c488351d8f28345078a2d10d5255e4b489569d8b1cd43b24e4f90621f0c3e28507043e393a3bbc35b0b260d5c047806714862a1c048806909861ddc4188c0f1d7e190c28587e70f8a087c15c47778ee21ddc7394ec3821a17da6d5cdab1d85386601080cd1c313b0e1ab8ec1912221d275fc08d00ca3af606981849d1f008426181290bed3a163ef87c49ccb125c2d84e29873e1152707c7cd15e51c3e1be83891c1d0d6e1ab80b1015a0194034835b0e1e1a34714869298db3a3c1a8470f8e1e2bac7328af71d0a19fc5738ae306ae2bbc75c8aff0d3a3a046364ebb84620d42636c835141a283c6364eb991063ade3f788749d6b328c4344e6d9cda21b2758c34310613996758835b1cc93ace05880af1d21382e05780ad1c153ac644c8e849d5f2bbc756c0b1015e1f3440d87e715e53aae131877e9d0b0d5c1ad806500d23a143484ea987b233e2742c0b1015a3a12753c8a50e413a963ef886a9d470ce44954ea18f2a1dfa387c35701620d6c056806500d21c3c3488e85914e1c82736cca3106d394e27587c29c9f303c15c4e29913e1c82708c8351be735d42d44daf867a20c261bc0b1015e22546f9470f816202bc57787931cd918462c585ee86b72b8c1ab806500d20d6c373870f0c222b7c6d785f915ee1a4c38786450bf22b6c3008c37158d32c6399824b0f2e1da24d3c9a719620d3a61bc579071202c4057882110b61e2461b8e2898cb282c41d48e19cb20dd2308c61115ee01a4032835b0c0a1a4c3058ac715b62b8c2bf870f0c8a238457f86ad1ca6319456748e186b6184457b860b158e01a403286050d262b6c38783570c8a21e42078c65159e0e044704c65815e02b41cb8c6491c3045c07283271c6e0dd45fa899e91932384045461195c623243568aff06b61c3c30849a199ee20d2464c35b0e1e268457f8e11119138ee3998e318f261d92708c9a115fe0d6c3878ae30c8a384433f8adb15ae0df42bf80af015a38c45078a2d1d4221b2718c9a3135e28342d485d709a220d2708c37d06b61c3c3228e8515f526861ad806500d2268470886930c0e0e245634e118e1e1dbe1c1876f159d26861ad8ae30afe1c3c1ab80ad0156191441c8a0b1412287c51489a11356176c0868e110cfe2b6c71b80d91c62055c43c843110b538c65048a291356393a708cae30afe282451489ab06b6019403486930c0e393a5f3c01104ba2f9a1adcae306ae02b4055806500d22b9c34686911c620d6c708815706fa38ec7518afe9c77182457b85fd15be1a6444e88c89c2302c40578e3b15ee225470849e38f2a278c5754e3b9c762bfc1ab8ea3910636ac43a4e9f8afe1a646ff4e3b958e2b9c34e8ad718da283c5068de3159e02bc056889d0806117c02e837d07f22b2a636c0b1015e28b471d435b821a31b457f835b0d3a2a0c0508645026217f456f857f0bb626b44d589b1143e28a44e989b7139628c431186f30de23574434818d0372017c17a8e458116238c4f9891303d10d6e6368aff0d3a0234543812d0b6617ec44e8af7011a2a1c1ad8ddd819e20c26aacd550de50d6e57f810d011a2a1c0948e89019a37741ad8ad31c3b1054197886d1cbe0dd21adc82d06b53776047808d1a1610ba636c3570c8a3a7c5698ddd0bf62bdc7448c6d021a221c43c832f081e3872637cc6f129931b63c48c6d15dd377656f86990afe043454180af015a02840468a87147e04b4197814f0bb626b450f895b136e220c7228af31ba23a8c6ee83b09d4702bc0568ea1881e117274fc3571d3b109474dc89110f13a6666b837493a3274c4e84e978042060c70c4e95821a0dd2749c82f0a0e190c1e68c029d1f08c45654e7b905a1f0a721c57f1bfd384e3ca8bfb8e661d9a45fc3df10a90d5e1ab8891117d289e3e1882d07a122fe1ab80b1015e384c6d588768df7390c57946e580222fec48743578df60d5c048808d0dc619ac37246fb944e22fc37d8e7b15f62bfc34b86451d09289e45f86fb15fe0d5c34b837d1d1e2bdc464c0b1015e37bc3c488371412232451388691d231f7c40e4e8f8bf63992746c08d150e051c0638128917f22fc4518af6917f1bec048808d0dfe1b84317862d15fe0d5c34b8e89117e10f42238839011e019c50488c9144e21a443687df082a2b4c1e883d3105a0cfc3e182ba917f0d5c74486fb1cf62bec57f86970c8a20e405780ad1412282c46488bf144e287443688551d17103c1ec84549d1302b4055837d07060e245678ac70bfa3a1e08081609d0b02bc056845d08be103c1ec886d1d07334442a4e818f162b5a73fcd8710d139f667a89cc9cf70d5c048808d0cea19fc3704e79864e0d3273bc40f10ed37de06c8df69ceb08c41938cdd069939c649489ce9cdf03ec1b44df789121722455c8c310611bee03486cf00ca1b1434888830c2302c40578df686af01a403283570c221b14367868c8c23184456d86970df62b9c45580b1015e227440e89df8fce2bba462c7bd07ad23063018d4691572bcc57f8645150628fc05088c510d221b43ef82f50fc22bbc7388af71cde282c50688bf118226844ef89cf0de606f404588dd1156234473987890f262bac56b87270f9e125c62c85b105a206540314e73816202bc40d4e71816202bc44a8799103d231605880af144e23245048e6f15ee))) (q (q (ReplayFast.packedGroup 6 0x28741918ad914b22a743ef8c0116760c9c1c18f651ed225bc0f1845507b221541a7834d0cba1bbc168806311a2235c50b89f311ba244c04581e90a8a04ec273496f906a282c50f8a1d1ed22824514894d064e0e0c7b287df141a283c5168f25139e28444fc8983128609c456c8a59153a353404588df11ba286450b88d312de232c7b58b7f0f42206c2b086f70df2219c32e88531eda0dd41a78135009d3db627384e908c6127a7b5c7d70fb2018a7b4c65f1ecf0f9c42a4f6585ea0bcc1b94f25883a3c26354886c98030c8c54f8adb14b60fb419c8d411e3e2dfc3e68b831e923c945f882af056e0ad40f8809f1e121f0c60080c906c93d8e07083e7069d3d8620d8c0a93933d8435286a113913d8637b85df03ca12dc4e44f219e421db27afc19d069d3d7610983ce9eb7049c0f048d980c6271c46c4f598d5a15fc2eb4f578c962dea7aac71710413d4e78f8b3a9ea31d9424484de9e9f0c9c08b838106ee39642ef4f4d9a0a2e02761cec306ed22b64568010915f018c457893c9e971cec7974f4999ce0f3a4b8ca0712e13d1e17382e506e53d161ec80d9069d3d0e22b8f2305293d0650c896e935f283c4d785da9e7b1f7c4338f3c9e7f03240d181089e7b177c25987809e77084c12a4f39843608641e74f37905a1cd439c82bb079d3cd608b8b089e670b5c1e74f3184b20dda797c7cd1705272604589c9083d3cb66858b869e570abc1e94f298d3a39fa793c2b7079d3c961e88f1b08a93c8e1ec8f21844a0d3278fc24b1a8530e643b88790dae1fdc61c4f1d8d9e21fa78dc1cd034207fa78cc8a710313c5e0f186f69e2b07d40c081e09e27158440d4f1186462062787c5030f853c3628184869e1715fc5bd4f0989f2140c03b802507e205dc1e848ab86fa0e0c59d83ed08a9035606a88aa92eb285c4ba4f07865e10541d94ecb9442273c32f8ecb10a93c1620e86b710d93c0e263854d0ab6206a780c30505753bfe616834c8d131a2434380768d0b1a0c34280769dfb0d9c1b181af020d3bee01b876897bb00d411f8bdc87371e941cd49fd93fa20a277cc49716d13bde11f87669aa7011c6a94ef58fee3bce2158876880f101c6184ef1806600dc2e44eed96a22d3c5aa8ee38af23082203c4070fee1fd43f78ee31dda1b646d64cb78462125c65b4eef8f3e1db2776c8891dc61fd43fb87ef10f210a46d6440791123b8c43b88750dae1b642034eeb85fa2072774c58b0bf6171a773c52f10b1101e2138405080e10cc04f8a3b00ee2164772c52f10393b8e2e78777191530e604f8c390db221e2770cabb013d3b7e0ed85f6890718f431f84830a15395e3938bbe9c13382472b8dfe9dbb285c46e4edb88f2142a76cc8291cae175a767c033006e172a1abcaef1d9e2bfc1ab8ed78fde3b02767caef1da62bec4f08af715d61ddc1ad86451db22b9c3358adb0aee3b5c7674ed99da62bec4f08af715de2bac3bb80a1147e19143518ed9106a282c5068a1f141e28744e78a2d10aa1bc43798e1f1aba065c16987cd0fae017c17a80630fca23444f7ca1713dd3b6657d8ed78f123ab2769c9e115ee2bac74089e115ee0d6c3bb867515b615dc3228ecf9c22125c56b4ec986520d323b7c8870edd32de2d48cb70eb93ace44088749d1b222442349e193c22bba70cc2b70f91382e3f3877c93c327843cc8def816202bc6eec7e71035268e50789a29b57141c3e14c418ff221d24f0c79913c2278e451884693c3278c4518dee92a3283c4f0477786b60d5c0468a8715be164c6d58af71c16180c3bb85f71bba0d5c1ad8adf0b261ddc2fb8aef012201a4620873b1c311dde56f8a8701222544240877692a30d6c56f859306ae20c474686431d7e0f241e18dab15ee254405780ad112a116a746cadf150e024423e87778eee132247fca0f11fd382e1ab835b15be36ac57b89510b2617c40468a87012201a444c884b074604a40678e1910621cec577495192a236ac57b8adf00ca01a42fd85ff0d29254657d8adf1b562bdc1ad859306ae019c03286450be204347058eb3159e3b247468ad3081a22fc5108a0f12a23b3c57f8ed3081e3b5644688789da70c9c1ba837d1da322344254ecf95a622fc5108a0f12a20c9c05780ad011e02344328415085e0dd41be84549d1b0d6c1ab8adf0b2617c42f780af015a290c5438c0f08fa11dc32185c907860f2474684549d930d6c1ab8adf0b2617c470585ef150e024476481231062310424084c89d9b228c6a74ec98b2617c40468a43150e02440348129018e17242c985f1004220c470c873509553ace6d58af71d4f228c6a44e0b86ae36ac57b80b1015a01940348ea70d2937a641385aa9303283c4c04dab95be382c6d54dd390121f0a6d5cdab15fe2bec3228dd31bd220e4727c0b1015e02b45058a0d143e283c50e8a2d10aa0f6440e87df10d6103c22d4de99ba60d5c05880ad00ca01a474483890d2a2b1c30087209bab02c4057881d10421f9c3c98de89ba72bec03280691d922bbc7598dab15fe20e41ad866b15ce28345048a0f145228b44a68dd31c9e2b4a6e9ca83016202bc0508415065e2fbc1b987df05e6206c6e987931ba9393e1ad8593011e019c5218a871d9a2bac3e68ead15e6202439d8e4e9d2b103c74a4ecd94862a1c399879310621d942528c0e9d97065c3794ec980ca01a47448eb3914e) (ReplayFast.packedGroup 6 0x2e041918c490f36207c2b7854d0a9e2d945be87850efa098c41587330e7a34145bf8025170a1e2c41a8a0d141e28b46ae8b790bee17bc09186169e5b13143c34d858e3e1c640fe8612981f14143e14bdd8aba153c40f4a1d903215444104943943a250c5bf4a1d827610945c488a716fa2e043cd88a3170a2a7c56d84210846027c20787331ea636046928b78928704ec2128b89113a2e1c4538b7d17021e6c56d8a9f0846228c5c28421013e103c7a58d8116f235745b28a2d11bf1e2c6c248d38a0a1cec3fd87c291570e04611413b86462d945c08c0f02761e2454f8adb14b6234c46f8b850f162dfc3f88c490e663d4c455839316760c9c41c8a0b143e250c50e83d907e20fbc1a68077044a2084296876c943b2b6c22d81f5104237042b948ab981e2d945c0813b11be2e143f78b890f162dfc7a98adb153e312446988ab0f12296c22e81f503a6073c0f88f7700a6185c14a8bdd0be1237e7a688d396ca2e0460788ab02762a7c56c8a59153a2b6c7bf8b7f11462e147a987ef0fce312444e88a717122e0c0db8b8716fa20e45058a0d143e283c50e8a2d10d621a420d86a70d3a022c5bd88df030228645f888d316763da47964f7f8f16228c5c24f7d883621aa7bdcd3110713de63c48f109eef2df45c28b791eb7325470f4c0f8646303c4a6813a981f22ac09d8789153e2b6c52d88a3170a2d943c58b7f17022244453873317122df47a98839141a283c51688691c3e1a5c34e8b7916f636043bf877d181e099413184c3089a027c01281811eb53d4e1be83831ea5303e54f8adb14b621a470f869d16f22dec6c0877f0efa0994261809f181e06041e84945941e25127bac59310613d0e124876693d3287c4f448ab864622aa798c1a108b13c863518f4e915704ec45587df129b1e2440c48ab8fbe04ec3c48adb14b60c8c4518b85129a0f641f683f1089a0fbc59d88ab00ee0c9c5b2878b16fe20e4505881b143e14b44a18f20929b22445c4889d170e228c5c288a716fa0c8c3ef813b0f122b6452c8a9d15b62d943c58b8116fe1ccc798837d072620e459d8a0b141a28241938a1f141e28a450e8a2d129a3c947b28f731e862e0a7b9cf690fc23dc604588df1432234c7964f438f86206c2a585270ae53cc609d88a3170a2d943c58b7f114e2df44488b89113a2e1c1918ad914b22a7422a8f1f03c62cec19383831072282c5068a09143e283c5148a1d139e28b44a68f691e4a35347b2808b11be239450c89c711a627d43f28f2d8faa1f4c031496f8f8614a43b2490383b20f42468c57f16f104ee4688f2d1e620c8c6748b8516ca25bc1cf8b0907262cec6f18a0d141e28b45058a1f143a0df448188d115b6296c434869702762df47a183d907e211141f7885500ee19147b5c5710e3d3d0e5b28ce9170a240c4b7837d073e2c241c98b3b064604ec5be88d1153e2b6c52d845b03f607d47a18a9f15b631245c04f43903a20642b8856f051201dc04f82a705c13cc63ef832311a22e043cd88189dbb0abc1e7496f91a233a45c28a9f15b6296c4b78b7d0646115c22e83ed03fa2cec0298327070620dc5058a1f12863cc47a14c39833a21524b7cce9170a240c4688b6515b2296454e8adb14b620d45058a0d143e283c50e8943139e28b4191845708ba0f641f683f307e20fbc0f18b3b170e01dc193838312de0d3428982d11e4a3da44358d4d1ec1272676e808a935713e43e1498387e630c2481cb8911a233a45c28983073e0e4c5848b3b1bc6282451489ab12062df47b58b79139215fc5bd8c018d7e21e24e4cdff0d2e21e2481cce9170a2d945c48983073e2c241c98b3b1bc6284c4e98903141228a44d5894d141a283c4e78a0b143e250c1be88d1064e2a7c56d8a5b00a60ea456c8a9d064630e45bc811706ea0ddc1788259139230041ec834d044a0a44798c79b1701300622d81e310f2050c34b84d70bbd260e4688ce9170a260c59d8383106e282c5048a1f1452250c4a68c0116fa3dac5bc83231e613dbe298876a9e630c9c54f8adb14b6115c22e83d903fa0d345848053044a045c798828c9ed71b1443c4c0199d22e144c18b3b070620dc5068a0f139e2344191845d03c630043f78b80980321ec40e86970ac21bda4c1c8d107da363a468cce9170a2d941918891113a229c5c48b8716fa23441be839f07262c2459d813b906a282c50f8a1d1ed20c9c5068a0f145a3c945048a29129a273c50889f91306250c1388ad914b22a747b7886b10d2106c353808b11be286446989191ed6300442a83e500c6147c29186f909d204dc09d837706a2080c11b4f6f864e20d45068a0f145a3c945048a29129a273c50889f91306282c50f8943143a25bc7b786a70a7a151437884e710a604ec1a74f6f864e3d947b48ad914b22a7404588df11ca28644e388d313ea300442a83e500c623763e987e491a333a45c288911712229c5be889d170e20d45068a0f145a3c944e78a0b143e250c50e832315b2296454e88d110d621a420d86a70116237c50c88d311ba2cec19383831ed2300442a83e500c60f6428f845503c61be2600c65d10a6018c168834c91bb2a7c56d83ed0672350478f8c0117e20f3c5bf8305039a1f3404f87eb170523466748b8511222e244538b7d113a2e1c5b28835141a283c5168f25141228a44a68a1113f2260c5058a1f1286)) (q (ReplayFast.packedGroup 6 0x8c42bf88350c8e0e341948a0b1c2232b46a289b1136a126424885ab069a188c39580b7031e3f361ed8bfe9f971ca439586230de602dc0c780e5180a05a47e4c90f03d13f1e2bc86470de21bcc02f88d7122607a40c681950c4616ac4d189b89f8b07040b6853705ea3f0e4848be48e97191c5468a49159221b44348419082e1f7c7e088350f123f0c4e789a312d61d2c2d44fc38de2158440b4fc18c8e282c5098cad136226d44e885ab0c461884394872b0de202dc29b8be89f7f0e3459d8b4116862cfc3c686470af220d47948a0b1412284c65689b1146a32844e8862310da05a420b8b3b16822a445668b3f167a191c2bc85d70b561bcc31185db0a8a065405b813317ca23bc0744fbd8de6353432b8c0a9f773cec7dcca2d1f6f34c47dac8391f670e1c1c18b1c9f5f3ebc7d88b9b0d5a2e327d8c69d0d462e2a7d7cbb317321a645d34fad865e0dca7d5c2a90f8d3ea65d7864b17453e9e36b86d900393e967c184810be53e8e4eb87cd13f53e86081840106c93e7e08b85de9f3b0e241c38b009f3707640c34f998722013413f4f979766192c5d34f95977a1e3459a4f9383a607fa7c8c3050612088a7c7c2670f0d3e365af8f3b179d3e2e5dc87cd178d3e2615b87c49f0f15543e14f8580de01ac3488ece9f07012402285f29f0307640c24f7f97961f345de4efb806a3bea79dc41510d93a3e01a803306cd1b7e3a1833b10611b6e36f809b0db536ee04b80930dc536d62c7874110612b0e0ee812e957f1cf43be4abb86ca0dac19d825080ab02ac02a4ab780aa0582107c20f12a52ace009801506852abe5d4864b17392aae08b8b0c954f192c5c64aa3953e1a442e14a9f8b9206c42e14a9b867a16444184a9785aa1f12549c9c70c96280251dc01f067a28ea547c07303092a2e01a803306d52a1e02480470f0d174e2e98376950b1f1453dc76b143f084c50f4a738e6a1f143b3821f143d290e1188c5a947703ec51bc36706ca0b7c1284a298a0e121a50fc2d7049d286639e8db4942f227c6dd4a0f8b2a3a3a012ca5f0049281652d8a04940729ec5014a0194ce28024ffca7713fd27f653f89fc93f729cc4fd49f994ae27e24f9ca4f13e5276e52389da93b329bc4ec49d794d6275a4eaca4b13a9274e52989d2938f298c4e3409f9486027a4ddca43137526de52089b6808700c40214039947200e24b3c02712cd281e01a8f3a80ab00c402a40538062014a028c0a300a1013e051804e80a300ec028404f8076013a04fca3b013d007600e809e8037006c04f40198032027a012caa30049281654f802494072afc0124a01955600924ffcabb004927f6561802493f72adc01249f9953600924f9ca930049276e545802493b32acc01249d7955e00924eaca8f0049274e54b8024938f2a9c01249bb950e00924dbca850049025604a80248127024c012404980920092023c0470049010e0218024807300e40124967946e009204bc09700490116022802480c7259c031401192ce0042045c9c7011522e64e388b8922b27cc48a48d793e6235a45dc9f3117522d64f988b4931b27cc4c648eb940e23aa472ca0711c922c650388b09237281c48d48f7940e23da478ca0711e1233e50388ce931328644c4491994322462477ca1911dd24c650b893092d7283c4b549b5943e27f24d8ca1f136d256e50f895a927328a449c48e39452238a4b4ca29136903164b480c492c325a44b0490592d2241223ac9d308e9236e4e988da933b274c4dd499b93a626c22a4c9f90a910bde4fc82f6841f27e41074829940a20a24c8ca03105125ae4ff8828927327ec4144917940220a2398c9db0e6124564eb873091d7275439848e993b21cc22c4c99d0b1123964cd85888a9326442a4447592d611d217bc93905ed083e48b820e91c7245410740c591d6031246dc8e90189022e472808a91af238c045406391b6018a46ac8d500c522ee46b8062802322ec00848b99172004245ac8b5002122c6458801098ab00dc62a4e5b8f1e396a6dac01d1b693dde41c8bae9e07012478140d581a60352747c01d1d1d3a5e2cd8e969ea722746d1496f8e6a25ba681c7a31a0536f639f8dbc916f0e0c45b411f807a047a188c0a70621311e39d8c4683d302940f441eb814a07aa075c02b01d503b601580ec847300b411c4235805a08d211bc02d046d097e01f825e897b010425e44bb808212ea24ec02f0939126e017849a893f00bc24f4c4b8e7e312a028c02900a1013e014804e81df00ac077456b815215aa2b4c0a90ad103a601580e89e770b5c79d4f4d9132342a7a5c3971a853c7e1c98f1e9bdf1e4c6f74d6f809235ba6dbc0371b6d36ce01b8db2819f011406744c78092131a265c0490995133602484cc8993012426444ad806e12b202ac04300a915ce0588572820b00cc08241078066041a084c0330211014e021805283ff02b40ff4c4580923112094c045025104b6022812c82570114095426d808e09b2134c04704d104be022812e895300dc254410b8066042a12bc03504ad09ae023826a84df011c13744af806e12ba255c037095512c601b84b084ab00d412a4251806a0942129c03504a5093e01a824e9e3702b478d4f3f80663cfa76dc5291db5373e01b8dce98931e8c4264a0d913a342a4a1c5050c7504ee09d842517122a7c56d84210846027c2078a5b1286) (q (ReplayFast.packedGroup 6 0x284c65689b5146a26364e885d7097712ec37845178a2e2c8c5bd8b7916762e142bf8329071a20e450589b51fde21d228bc517172a2c9452e8add15422e2c59e8b8d071a08c42bc8e548a2f15dc7fa898d163a2d2459f878d106a282c5048a13195a28d44e885d70a2e176a4c6c577131a3fae5308aa515c22c9c5d18fd984620e3472ac8391fc6282a4c6c3290aee26345988fd91272282472a4fd9931a3fac43a498d8c8e15dc7ec898c9feb2ca45d78b41071a0ca441c8a0b136a262c43a4fcb9f962eec75c8bb4897711bc29c85a9099e146c25d4fcb9f962e1c75c8b809fdf1c9c5c087f917053f2e7e58b9717162cf45c68eb30af20ca43238fe9133e24e43938fc49f97103c2bb8fcb14c22a945708b27167e2e9411883291f9f3acc7e789391052267c4a08ff70b5212441bf8ff504b6255c1b94fcf8e4e2e7c3fc8ba09f9715dc7e58fcf16963acc7ff8fef065e26d27f7cacd152229343238577135a27342eb86f10a723fbc4cf8cbb12d2188c310816702d611ac28a900513213ffe3938b450ff22d1a7f7c5a9092e2ce27e7c6470aee20cc194898d16663acc7f5899119763f3a7f5c727165a1fe45974fcf8aee3ffa7e5c577081e2aa45d88a6515ca2ca45a08eb304620ca47f3894f135a175c4c58991105232ec4ce894b1fee18842358fbf86fe0dcc12d8ff493171c9c7e5453f9f5e262c29f8fcf10da28b45158a31134628f469889d11fd63fbc805900d0afe175c2ed851716463efc5c24517936231d432385ab0c4216a437886f3032a02d42358517092e02a4803500d972a3efc592500b97723efc59550078082401a7fcc32913693fbe5938ba31f7f3efc41c4feb96522ebc7df8f7693173ebc805453f9f5e14fc5c48b7f14b22a745bd8b7916762e1c436857f065228b45158a3d12d626c4394872b0e4e216432286230c4205ac458898b2006175a29fcfaf0a7e2e3c5cc8b8b171a21b42bc86471fd628aa4b6c3a3109514fe2bb853f174e2e6c5ce8a61154a2b845938b3f10da08c4515837f1fc514fe2bb853f17522d0c5de8647065221b45168a2b1462268c51e896b136227442d485d708de18843788517099e25b229fc5770a7e2d345a08a4d15222b344368647145a28ac51889a3147a26c44e885a91c6e175c2ed86210de6125c24c8491032a02d4803453f906614fc4368bb3131a2cd229fc3290aee28b451589a3147a25ac4d88c750bae3f9c32386210a7e3fba7f3cff917613e367c688791f5e3f9c805cb5716a22d8c5ac8b5516a6191c8058cad1dd93f0e7e1816c9fe3175c2ed8ff1038226d40b6832b1162242a805cb5116ae2d542bc864715a22a544d689cd1456175c2ed86f10de621b4434853903760bd446b890d2012188c4dc89a31dd940260dd80bd031a05b27f3cfaf1fce2d3459d8b41168629345488acd167e2cf432385791fca32b44d885a90c46188424b8499092205a40b3816b200e175c4cd8a3110da21a420b83af0a822f944da872b1159401e29f8ff1136a401619a88b1131623543e884f49fe31cac7f84fe786523ebc7f38b8916fe2de45c38b7b0afe2a7456c8a591fca26c44da87290e561c9c42c86450c4618840b4816b115a22c44c590030bae266c518886d10d2105c2a08be4a00714fc28c84f49fcf0ca47d78fe7155a2ba45d48bbd171e2e74323857f1fca32b44d889b50b5238dc311862108d203940b48517200a175c801896d8a7e12ee24e896d12ea12ea802c99b146a28c44e5886d1f8f105c7e350038bae133c37889cb2003328479d4fed91ee23227f3cfaf1fce15e47f68b29166a191c7f28cad1fff16a424b8b209ffb3cec7fdc9b514553fb62bc8faf10663fb44c68bb317623f947fcccad16d6125c2d48ff78c8a21627fac32906a23b2407380df07b20f6c458885d11aa19147ef498d8af2191c4c689ad139a175c2ed86f10de631ec0dd837f015214e402082310af23fd4394872b1fde267c4d489691296188c3108ec902ce05ac28a8fcc9fdf1cac39480410b5238dc24b80df1fdd3fd605482310af20ca44b58991105226e465d894b0c46188471b8ec902ce145407283db1fe707a445d8912931b191c2bc8329195a26c44da8c750b5238dc31186210e521cac39384970932039c07280df02d23fc42eb8a3513961bc4379853703d213d44c689129fe3010429f8fef897600444bd4fed8af22e645c686471fca3fae6568fe98b52125c5b34fe79f5e2e9c5cd8b2717160dfc2bb823115c22a945308fe31fcb28ac79d4fe3865232b46a289b506a23b24394872b01ce037c1ed8c051bea3f8632b8fdf893216a27eec4f51fb722c44c54fd986520e343c68231107235f47088a0b1412284c24c8491195a35144da8a3513a238dc1a6872b0bae1bc407380df07b601040548bfe9f1b21e47c64fd796823f5659f869916793f4e5be8b7b0d322de27e8c7271f8a1a647e5cbab0ff22eb27e2cb930ff22e427c6cfaf1f8a2e1453a8baf15722ee45d18b5f172a2d24323857906523e345168a2b1462268c4b589b113a23f2c71b4fc59f9e3ebc7e88b5716a22a545688b1f16b22cdc5aa8b530f1a191c2bc88351e52282c5048a13195a26c451a8ca113a238dc31186210bb621b437880e701be3f127e8cfcf1f5e3eea7e7cfaf179e2ef45d98a7d15822bf459a8b6317323e545c48ba7169a) (ReplayFast.packedGroup 6 0x2bb45588c0a9fdf1e445b64fc7a01620da7dfcfbf17a137de69e8d450eba37dc1a84ae389763fbc7e384bb209a1a745718ba49b8b37145044ae395c62e7c3c99040a09b12ec5e8904d1789414639685851369413e0f486f89f8f3f1c5e88aff14fe372a826c79315fe41027f7cbb11fde2eaa825ceb5106d3fbe3c98feea09334c4823c8370f222daa7f7cae720813f1e7e384bb1fde2d2c822cb33179a0e3479d8a2d1a6220dc818c79116e93fbe8188feea087192481fc5670de140c68188f3b145a34c481f8fb515ee41063998efb1b021d9481d84a7104232fc190868910c540fe5e0900d165940f62448764a07737042b950318f2640c281cc3db045a0d32818c7891782402c41a4fc78976261e2fd853f8f3e211a28bc4f5130e37d225dc5170a7e12ea72acf3b131b15dc5168a31134628f44c6896a89771d1c7d7903109762f3c5d98b3517322e245d38e55169912ee8188faf09762de45ca8b2515ba2a845c58b3d171a15e4323838d1072282c5048a13195a26c465089d10b56188c43680e502d23f1a25dd0311f5e12ec80acb1d16923cec5168d31070e20e225dcfaf2062405425d8b29175e0e348058f76a02b405459344bb86521d1c79d857f145a28c44d18a3d1a6225ac4e885d7207220e41c684bb164540e625d8b84a06f20e42b090359426274437844bb8c8e12ea819c7350f862164810c85b18a24082818c79f108e40be424902d8746183a815c95d137237441d850299362409e3d88620a04b10547d650238e6a216442d87650a6240860d9868ca03f09a480ec2110ecd23ae07286470b5514fe28b8faf11d614fc5d28b9717a215fc3cf8f3b145a28f46ff88470c122c6229fc53f1f7d298e11287668a7f3fbc531853ea00b1e7c3b34fd38746213a531cfaf14c640122a4c11304b2096c2a44c37882a0dd41b98113021e09642a4c25d11621dfc3c188c90fbe12cc27785650a91298e61b8a629fa310541ba4c379fa630dc3928fd0a037156c2634fd18f3e1d9480c8d4f0b76216261bc57f065220cc2cf8ed9136a24e44c889ad139a28ac4a0899d0bb621b463d8fd1044a30da80cca6f15de33fa7ddc7330f2a1df261bcc371dde00dc6e548eb8b3e145c3a38faf1f762e945d88b4b179a2e5c5998bd10afe0ca41c68839141628246a289b1136a32844754fbb9fde3efc7d790191f762cc280ccfaf1e7628b4698900d200d405e2c784a5090d3f362b9882091d70e34644886d082e10644348823107228245098a3513a2175c2ed8eed008211bc2a28fd11192089c7e688eaa02b2e8c809c38d202320e4805d00114113e362a685728a2f1b6c1d485171f1a3f3e5dd8a6b15d633fa7e6c8b10f6e3f3a7c6c6db0752145c2cf8faf1f9a3e345d28bb116962f3453c8b9716662f442bf900d0462402a7c6cf8d200b297c8024ffd97ca1f3c6044f8d9fde3ebc7c68ffd14c5403e20c841718153ff6194857f127228247fe8bcf201a2cd27fec3290afe3ff2806c38d10713e3629f8faf1f7e3e34531ca6315c633fa7c6cf8d1fa531de63b8a08a017282c5048a131a8a26c451a8ca113a2175c2ed8fd110d93e36803838d1072328c7c6500794ee2bdc67f4f8d90da103c11888230652167c7c68d451362401c67f80ad015e2bdc22d838d1c7d401e436802714ee0e3441c8a09200e284a7c6c86d083221a43938823135a27342eb8eed0a8a3e32803ca3513a2175c7e885da9f9b3ebc7e68a5f172e401656f8cfe9f9b3f34801ca6315c633fc5d248af915e0c427ffc79910913f364c58fcd1feb3fbc5a54ff1945a0cbc4b54fef959e293c67f4fe782d62ffa7e6cfcd1fb72ccc7e9ca4b159633fa7e6c3290afe20cc7e98fcd1fce2f446ae8a2d1fb625aa7f3c3290afe3fbc4da8a2b1fcd3fbe4198fdb1fcf21b47df4fdb8e4e1cac394857f145a28ac51e89b10bae176c3118621008231ec0b58fdb20053f36194857f0b3e3f3449c8991139625044cd8eed1fce176a7e6c6490c9a1914118857f0e521cac42c8abd15f229e45e88d5d145a3fa44a28a3d1632176c1c581111f9a3b227f4c60912d93f9e4198c7b04620ca42bf864d0c920dfc6ff811b1d920d4407583db1fb323c446a4fd1838e3bb4020841710d2151446b89c911e6244c7ec86230de6059c7e84fd9865219343248df507b60d4c76480b5071603aa7e9cfd3082a2f427ebc5251be93f4e20a8fbe9fa30eac0f4838b1d913f3e05e86289f7f29fc57f8cfe9f1b010420b8db910d13bb605480a50ded262e5d8853f94ce2b9c67f45179f1a103c29f851716ae2d445288a95163e2d6459b8b5516a62d8432385790d32262c5af838d0f1a20e47088a0b1412125c2488cad146a16ac07380df1362188c7f886209d670c9c4da498b9d66262c1938b5116aa15e45ab86471272267c776498b8e4e2d6c3fc8b5c8a2f145c7e98fbf13163f5c7e78b9b171615dc7f54fcf8af23fd434c8b95164a297456e8aa11fb13efe5d48b8f0d322e724c5cfd70652262c5cb8b8b171a3acc2bc86471fa224e44cf8fe893170ca4207857713161a645308aa515c22c9c5d282311f9d262e194840f15522ec45328ae516523f9c7598231129e262c49c899f12823fdc2d484911f7d3f2e571801d0032006c4e345179f96145c5bf8bb916562ea45a18b8f173a39561c683290aee191c41c8a0b1412))))) (q (q (q (ReplayFast.packedGroup 6 0x2704334498b8652313229fce050a7d1ede1778d288a7f296c56d8da28977155476d43af931612ec5a68b3b163a2d045268a91159a2d2c59f853f16923f045a18fb516762d0459f86470af21a745058a0913623284311862110da21a41d787df136a40cc3db8b469f83191c2bc869d0f1a20d45058a0913623284311886d02d2105c1d78fc08a7f2cec5a08b3f0c8e15e429f8b431fba0cbc7e34fdd96822cfc34e8f3a9f8f28b44d1896b0b521c94791c48918a71e7c3b2453f865e1a745488a4d1e76191c2bc8a2d145628c44d1896b136227442d487290e561c9c31186210de212640b585371fb912ee4c5853f17622ca425d8baf071a33147fb8b9b16fa2ca46298ba9071a15e41948839141632b44da85a90e4a122442d8f230ed5314e1c6857915ca2994554832904621e3441b8a0b195a35144da901306a21ca439580e701be30146fa864f1fbd12ee4c5853f16fa2e6c2bc8b29176212ec7e3896d161e0394629894919763fdc2d54fe38f2a1d92629c32918a528ce4b08a329f8f0df41c5884b0c062c3a2a4c4890b5914fe194898b097614fc53e8ac115fa2cd45e88b89174e15e43238549179e0e3441c8a0b195a35144da85a90e4a1d2c5de8ae31e8312245ec474b84623f8a2a4cb890c8e15e459a83290a922ef44b68b1b071632d46f28225133e24e439290048a930ca4118900312da2c6a29fc98b09761d2c29f838d0a921a7435486a716f629845528ae1174a3d045ce8839141628245098cad1a8a32844e8905317ca23244e4890f1f8e404c8118de50b5216ac0738c090a36413a811c65b0cae3022809c38d1fd70ca481c4fc796f62b845528a61071a0ca42bd857d1162089c1a88ec901ce03942d183db03d2302437c856716d13d061c688391416351469e8833065208c43c68feb19570d4461bc8230b4a1d722a4d0130e9514fe29f8b87174a2f3434e8f3b0d3a191c2bc8a79157a0ca45168a2b1462268c4b589b113a2379431086231632059c0b581690c0630dc7e3453f8652173c2a48f3b0d3a1aa43538b7b14c22a945708ba319562e748298be5119227247a08c790a7e2c341c580e5204641548018de5045a267c4d289a91272360c4a5834f07ba37d45b4804d0926159c270846f09794156072838b06521bac32d86571bea0f6c11683551282252449c8cbb1a6a16b46d084690939408e354869d065215ec2be902320a914fe301853ea0ab2a9453088ad044e24245708329071603941a889411292256465d8d3516d216c46d0849303ce30240b783db1e0d414e20b886b0fbe1f8c8198ba0a0472b845528a610dd6168c32d865719ba414c5868603108e1e545cf4cdd844e08b471049019b062402655c69d065208c4655902320063372811ccab0d3a1bac66e823115c22a94530838b01ca3f8c47e902299571a741948cab19ba08c41c580e506a2252465d8ef90b6132ae41182310dd6168c2d09055161a180c423884b0f120df465550558462414e1c58351129234d4811cda116d1401e323857906520e2c0728de5133e26a44b4894b0c460eac1a75003871632d60728cb51bc9152651889d1145626c451689a306520ea42a48b8514ea2ae45d185790c8e1a744b58de50c461884392816702d605a42758c3717721ec45e3903310b621643e481b305b20c1434682b90a62084c3b54c3788e61c9c39588ad002224444c781e90dea145429b84f48a9328b42a4869d16f630dc5ce879f15c22a94530894511fe268c19488471092180c1be8b0d16d203941a8834f1b42089c11683dd0dd637942d88fdb092637d22a4c54916f630dc5ce8ae1154a298451889d1145a25144d183290a7e180c5868b69071603941a8834f044a089c11683dd1f9e37d47ed85ad173e12247fac7951b493f6e2bd857d18093f3e32b903e986f28b44d18c37104621643228de519bb2c344b6c60312d930de1188a2d12a22da4517c78f18b1152651689a319ba152461b85790c8e37947e38603162a28bc5884fc7908e3f6c4254c3796fe2e0c517c79f2045152651689a31f8e180c2a4837d07163f3c4244549945a268c515832920a228c44e889b1128a321c2a485790c8e25ac3118de50de61cbc0b3816b02d22a2437281e88a9328b44a28329190e28c44e88eed1456414472e8a2f16fe2a745848b650a9225ac392872f17021e5461b4549953a28c44e88eed145a397451783290b0e2e043998795082a0dd42a48fac9f8f211c4258fc70af2191c6f28fdb87463f3e588879516253f1e5bf87951701337651689a319ba0df41c5884b0c062c245838fb98af2191c6104cdd846228b44a28ae399ba3b223a5c32916662c8c593869d15c62cc47dc88690fbe1d2c5958b2d0e661e4c6c0903b102d1d2e34e85790e952b8e593869d1646191c2bc8a8d14922b241948ae3165e3f1c4cf8969194224e4311862110da21a40b5816908e6105c3ef854120662324595872b11613f1e7e7884b07463f1a7e7c6031f8f16ac6e8c0e516012b8e5468a4915920ca479d8a2d145625ac4ad89b120a21cbc6e886230c42059c0b5816909da13bc45888d511920f6c20b83b09317262c5718ff49f7f161c4584ae39f7e2b8c25d8fdb200e3f3c801838d0f1a3f1a3eec7dd00c627b2801c69d2005401e8038bcd2033414c5e15007a00e4064829c5fb1a9d41362fd8846a083) (ReplayFast.packedGroup 6 0x286c6508d31128a0ca41ef88391d9240c47f5834f15722bd411380df20a5348635a8d20a14315142eb509f8fb21f5c5ff509d95422b74829509b958a2a248295093871a0ca41ef8a0b141233d46a2895b117e404c7649031069e149411380df0b4637d446a88b11272241c498872d02de0a8c1db50538a7e400e35390528a7f27248498be4875f0ebc29f9002a1331c9c5a35097892e1392801d003169542564e48be5204642548478c92a12b038c06e90939bea123c456509193122f92846c72b0e5222b2801cacf149e368a334c6a320b114fe1d7853f0cd22ec25fdc7670e971ccc5d5466995ce299c6d1453f875e14fc3348b3317a21d2c58c908d179a03941c58a7915f22af41948bfb069e25044a48959194232ec8018227045a3cec35486a721222f9420b83b105de21aa848d0231bca423e2bd857d1159400e0728329071618648468bcd17f60d3c4a48d35128232844ac8af9157a10541d983b110da21ac0e282ef0d4e2f9448490031b422dd2801c1c503ce1bac0b7857d20051bbe4a48d351976251c6c18c2501ca013424b90851b421bbc2744bfba11e08c45dd879f044a2fec5e1508f871603941948351129232ec4a08ca117ea0f6c1ee8a7915f22af420a886d10d61aa4353837506e63d94087825b13922f9446488b11bea408c247508d81ca0e2c57c8abd065218646f18a0b1a8a0d4420a9078a117086415c474b96660dfc3a5507f8b2641d6301907a8e9718645999075179a0e8c3a5823120be2eea3a5d07f0e963b2283fc619166641d45e68941194225b46bb8b968e97186459990750e962f3283dc94f14560dd44368ce1821a33823a5c3db07ba29e457c8abd065225b45cb86a30aee10544368a2d1456397451e896b0e96176c2eb898d08de195c6fa837304b6046c602507594f22be455e813111f2105484448f99072282c6a28feb2062284c4e88a091942089c83c90750832105c4338fbc8cd314fc1d7866911f12b8e2bb8b9891f32bfc53f8da28cd319a457188f9071a41ea834c4970b592b8e47c866920fe41ec41c8a0b1a8a2b8a7ded06903d23ef2844c3291072282c6a2835101ca037c7f59031190e284c4e88a0919422844689895b10d621b435486a7211241cc4e48be51196243c49d8df51212408c0f4816f0df20ee42b3820900a20c4413b508985d20bbc1798277077209e40b787911216233c02850878146029c13f5085892e1e3c2d4882318b1420e17482f304f142061778c0aa0ff0ca430c802d0462089c116907b1072282c5048a13195a351465089d1206241fc840907520f2219c20c84171f7a41a40f480e520e6017c3f086f10cae337446c88e9936a16b423488e8a0e720e45058cad20e5420651c8a831b4541e641c8a09194221b435386a910d6282c6a2903112b632b4113802d065241e44ad8cad045a089c118802d0652195c8118cdd11b22f944da87e305de23a423483b1069616b283fca410142368a83cd07120f215ec2d4907d88d226d283cc8b511622434464816f20f141ee53b8af71b4541e617783b8a0ef20e45058cad192616c47ed84991be941d641c8a0b1a8a40c45048ca1195a21a443586a90d4e105c839c9c911922f946fa9023091e22c4838c57d01be324a247c57b091e16a27f6c3751eca3fb408f506f8b521c94836c4890ed541a648789111392408c829c05f0de123e6334837f0cd2414c836906f0d521a9c35188670652216c42c906907b2101432289e1128230445fa8959004e28e452083b307620bbc46b88c911f20dd41b980bd023e096c458857b200541be42d83d91d9240044a0506d844a08c442d8859080a278460880371dde29aa835c7271725414e5f790530d460ca4516894520d3216c42c83d9080a27841a78c1101ca419e52f896d148d414e829841910d228ac4ad8a2d1cba0ca442d83d9076641960e08374a0a7105430c866910d228b4515895b128a40c4194885b07b23b241a783b301be05bc485840513c2414c1138231044a28b44a28329190e00dc51c8a6b116215ec4b590638e4a1daa830ceed1fe61bca82fc79f109141762bd872d12d5416e3a182ad0f8941662bb85daa0a7304442c503186520f74073834e8cd3292c5658da28a7f0ebc334853f20622f42822c1d308b540ce00e8019008d40c65e68b33208a04d68188b33179a40cc35386a9071a20e45058d45202628245fa8a111b06256c194905310ce04d41ee9057869e063c1d941358fbe35145998bcd071a29e457c8abd20b20d441ba83731eca02d412c8be5178623bc60487330f0e03ac5ba84b3026a415a82cc7df16662f341c68a7915f22af41b98f6504b209cc5f28bc318121ccc3c38b750966415e2b384e6a0ab013413e505396662f341c690399b8a20e2819c6a70d522ccc5e6838d1072282c6a2901314122fd453c8af9157a0ca45dd8c4d07ba371463590199eca36e27fec7350ed53f1e02684e89f831ccc3c9876698d71f8c7fe4c4d84621e3455bcc6b1d9119a61d786190a7e2e1c5e886690d4640645cb498b8f322f0a334cb3306fe19a45dd8f3b170e0ca45168e5d13162e5c20a83751fd2045c58c498ba09a1e545e1466996660dfc79d8b33170e08c41948a2d1462251472e89d11d920d441ee83db0cd2105406c8afb03c6262c58c860907462ada334ca7915f21bcc37b851d00c6)) (q (ReplayFast.packedGroup 6 0x2b94532832907be24544df8a1b12b232841d981c510d926fe19483df117e14948538f7b0cca25740c983b28ccb199445d89be922b37b41ef8c4d15ca299419488bf1ef6257448a819d137b33141a749158a4a0ca41ef8665137a27044df890700c63fac16487d512820edc0b7800b001a030c48a89388013414c30c8329075e0f7c20a800916462b24524858d21020df486c886d145a28ac4a28d3119ea256c45f8f6907660ec432e82c911aa23c448d90db1662437c870c3811601437e304884aa1b70e3c86d8834a1bb006c4ea50db859243740758353040a436a86ec00b016e0d4c86dc757046d43661be86a3164a3ecc6788b30a1032924564832907be415c840886d145a28ac4a28cf512b63b241a788bf07660ec41628205016e197446a88d91176246c49b890d046e05bc3e680850545420682b8a8d15920ca41ef86a90d4e42045108a1b128a2564650834f07660ec443580b70f6d42063518b250d4e1aa434b9057151a2924564832907be22fc322865d0dd241fc41c8b310bf63ba482685c30c2203643c4848909660d3c59089471b06137a83fc329141628246a2895b19423b241d8886b05a24202004c37f0011239600d89fe801341fc2c6861906520f7c82b90bf19d6288450d894512b232846438ec91fd60d3c52183b307623574435886d044e02dc17786a902de242c48688f1126a03ac15187b912d6239400490d515ba2ba45768795209933ae82b832907be22fc32e90a719d621b45168a2b146223fc4a2895b13a2321c1a783b3016e3bb460490db11a933ae45f864510660ca41ef86a319d6436456e85fb1dd241ec06c8c1c99d731ec6758c86a1b31aa41ef90a7117e197482b832921a622ec002803d121a0dd40b7894f12b60eca82bc32907be415a85fc61906520f7c85f8a211436251469889591942321c7648feb069e0ecc1d88d5d10d621b411380b705de1aa40b7890b121a23c449a80eb05461ee44b588e5001243546f18af4a17f186419483df117e191432e90a7217e436486e50dba162265447890daa1b3436445b8a74a1bb21b45168a2b146223fc4a2895b13a2321c1a783b3181222ec05b90b1132a23cc86dc087038206e407586f7028601342b450d9a19e434c41c8ab8a0ff43441bf832907be41fc82bcf691442286c4a2895920ad41fe56c8a590c320ca41ef907f10da28b451589451cba33d44ad8375117e0ecc0e0865d216141fe54e8ad914b2186419486a321a643545bc8cf520fe2c2286bcf6917c63d8a86ac6a70d520ca41ef90d31442286c4a2895919420d3c1d983b110d6036c3db50d38d4e1aa419483df117e19748538c0911b22f944f590d310d628b4515894512b642c41d950d386520f7c3f182ef07621f6c4ae89451485429e19490a69fb33f6407550d195b2296430c8b85071a20e4867c32907be282c5048cf51a8a256c65088bf1ed20ecc436865d0d5242c281fc65d207d433605a85830bb5431660490c517c9432e06c85c6a19324445f281e9218f159437b50c58d4e400c02f865d1fe61bda861c7b30545000e015802900060502860c4ff0ae542fe19483df15ea2b642c680a3015220e45058a111a8a360c1a780d90b96122456a879109d142f64a48d35028142ee516895d117e19747b4841708320ca41ef8ec91fd642c41138c0911b20edc5f289370d4e0a8c7b98868a1733b247f590b7844e2ffa85ac583017a176a859c4a50b8542c61948feb069e22ec05b890d02dd003e005800f0b1142be6629012a0a70ebc8298bb3166a428e1bf90a2a15706f437950a38cb222fc5108d31128a268c57e8ac114fa0ca41ef88391d9240c47f5834f179e089c06f80e5163625b45cc85771c7a25ac2348c051bea124c5bb505386520ebc1ef841520a629945728b290e96428c04290af07162c3c4b68b8d0aee1adc855886ca15f0ca41ef90af10da28b45158945147a33d44ad834f117e0ecc07285a303822c3c2ed896d171942be19483df038a1adc1d98b8d12ba25141a780e5215325b458750a38e962ca430c90a906fe2b94532832907be42b4851886aa15b0ca41ef87e305de2eb45d583b10e761e644ae89451d92290c1128767175142a65948619215142ae5168a2b12d633d44ad88bf0762198433187b3041a0b2446c8937054542a65548a6515ca0dfc19483df214a34b4851ca2d1456251467a895b20623fac45f83b30cc2428c4838df4a14b0ca41ef88d71392243485288bf0cc2198c6fa90a79fd60b24646cc8d128142961948a21143625144ac90a307651d2e594832907be2ebc1c68c4d17523ddc5058a0912b632841d8886b0f5e0a5c3ef874b0f8a2eb2829c32907be196445f8a1b12b232841d983b110d621b417790531f6942763dc82a2a0a7196445f8a1b194221b435386a910d60f7c194895907620bbc1d98a2313a228844a289a319ea18646838c1920a62b2454688d717ca24340b780e706a616ac102908ea0a70dfc829509b81ce0d4a829c9a3183221b4354886b05de35744a283291d9240c47f5834f044e039484d907f21393ed635386a90cb222fc5108d3120a63ed459850538c32414a851c32920620d3c06f816ea0a7196445f8a21128a268c19483df1a0e414c1c68ab915ea2f944848c1902de039c1a985ab044e423a60cc57d1831414e32c88bf1442268c6838a2313a2) (ReplayFast.packedGroup 6 0x23745a484150a7e288450d8cf5134639746508d5d10d621b46968b3d0d52429c581832f06ea3eb47b2810f04b62f94464908f11622ce424585a8a14f164c301832f20f514fe5a08b1d11ba2d2420a8659159a2a44526885507c20f8c853853f10da28b451889a31cba274437986f10a3e37d419783751f5a04cc12d8fdb0b5542965678019003a006c4f9453f96822c7446e8b49214e196442a83e307c210545668a91149a1aa4353832f14e621ac51689a31cba0dd47d6810f04b6097429f4a7396821a8c59e85930d4e1aa45668a91149a1f7c8528be518121f5c3e98b43168e1e7c39a8a73106142963ef87e3168a2d1c39d87992149429e581865910aa0f8c1f08415159a29344b68b3d0d4615dc6ae8a2d1462268c51e89d1214738f42ed86f30a4622ec823c913037607a246ecb410cb22b345488a4d1072282c5048a131a7a32b467a8ca113a2215480183d907c20f8c8238d5d10d621b459e87df0d52428c46e87e3168a2d1c39d8793214b1f0c40b8d81218123765f2808b181227d446e50a3959a2a445268b4321462ce2827d00313924314487851f209d428e84284970fae08a471085a8a08f19645668a91149a0ea42078419082e2f9460487d70fa6147c2918b43168e1be42d4873503c6423c22d820106420c6c15c87c50fce2d12004c3af0012411c59a837f166a428c5c48f97117e28846988a3d128a2e9c5218bbd10722f3c8528fe916361e7c8268e431731428e8518bb2a08f00241d7904706fe2892824ccf5117d3d5e32c8f56944b00241d78a25208f2ca45938ceb882a2a02512c00906520ebc1ef8ceb173610548238941129625646508a25076621b430d88bea08f1054694904716fa0ca41ef8ec9069e290c11280d91752412450d8ca110da42963cf904d1f5d41265cd8329117e19147748faf171a21b42bf8a2d12d61c943b387951755411e5cd832907be194445f8a2114362514650834f10da03948548fae9a532e6c5d78d2907be0ca445f88391b33282c504895b19420ecc30d886c97f72ebc5fd894b142a411a5fdcbaf17f634a68248a2097f70f7c7648227044a0ca41a78feb175e31345d48b9b15ca299455488bf0a4a195446c893713d62fec69490b920a21f6a5fdca0b106e1e245fd4d2992b634a2675c009075e105482b8a8114c22a9457090cf10722e8c67589411296328451290d310d933ae5408ae1154a298482b8d990b3e0ca41ef8ec91fd6089c7f48b0d21aa21b45168a2b19ea256c45f8ceb07660ec4292857511b242c44b58937010a430a7e4ceed20061bcc4e481951f91145686b80db0a2942062c585c88a2b1a7480186f117ca302445685150b0a18827bdcba31bda2b845528a61198a3dec85d50538f121d9a6ccc32907be10545408a61154a2b845bd8659117e286c4ac8ca1076221ac4368d2d05de1aa48524a818c961a7445f8cd110d911d632c88bf1442286c6988ca110723664436427589ea263c0318a81002100260048b3506fe414c0048b890b1a2cd457e8a7d1766186419483af07be11d482b82751282252c5fa8959144a0ecc1d888bf0592197445d890d06ea07060e080bd02dd09d65c48987179e415c57e8a7d06520f7c764834f14862ef48408a211436288c72e898112b227441d990a704ea419485850a7816e03ac476890706ea07040b7508187be0ca41a780d920ae2bf45608a7d117e191432e8ee90b8e172c5cc860909122c6c5bb80db009a42e42c084b5214e3fac46c89371d92089c19483b3076242c404281c521863b624c3ccc5130e3fd66f688be930f0f7c194834f1fd6415c57e8a7d0cba3dec46a895d11e20ecc41c8b77216202dc50981c1037203ac69a8755809a050a23ad05300122e242c68b351766186419483af07be11b45e784751442286c51189451cba26044ac89d11d920d3c5218bbd1fd22c6c13a90d70ea909d632e82748eab0ca44a2834f1636036c59a8ec9044e3fac57e8ac114fa420446c90b9076e24dc17682a30e5a25ac2c08987173109d61128b77009a159c37c81330eaa1224274827506ed1d567fa8bc488eb2e2459a858d08da2f3c30c83df117e3da432e8475128e25044a48d83146a34d43aa87d50fb22f2c5de873518271e7c3b38a1f0f8a1f9c5e247558c8a2e2457e8ac114fa302446a8971215a2c6c6098d9d16ee0134871841121b22f942b284b721b6175c273875508ce127a871c1c7037a050a86dc565096e138286cc1cb0d422f92609c6450b8e170c06c848916ee01346098da0a15b2bf456086090b8612245bb8413074625b44278b9908222f943c484b70aca137a23ac64515fa2b0453e83291d923fac1a7822711b2036449b8ee90b8e172c5cc860909122c6c5bb80db009a42e42c084b508ea42041db90a792ba260451e84e10dd2175a840c1c3216111d617682a321861ed423a899088db37b445f8f690c8a197466283df17120ca47bd895d15fa2b0453e8ec91fd60d3c11388d511b2036447889370b96122441c8b77141628443c88d831a5203ac85c804d09ca11bc23689b49a5302dc05d83b7136a0bb48614009a0a618641d78009165210541bf89bf95ca2994554832907be26fc5d790811442286c4a2895919420d3c1d9886b10da34b40c780b7215a0714694508186520f7c45f8525214e19940c9819d07660d3c4a2895c937f))) (q (q (ReplayFast.packedGroup 6 0x2fd4650886b1f660cbc1ba8fad1eca42b4086825b17ca272449d90c10be217dc2598919160614dc2fe8b3a923324643c8804d1f32043c2728239091a22b2860c2cd062114de19783751fda15f405a80bd0a6e324a85fc3af001222745a54ff588f211b629484aa875f002404083af08da2cd24c3c72d0fb511b623688a3179d11b61c68ff517660e3484a8b891f2e192c2c6846d130d3dbe39a8f6f0e6a1dac3b3880917be12a285dc489216315e42d450af8e5a22c21d7c081075e2f42849c4b51f6942262fe85c6a0ff104c5f2420d841a430a82bc4a90ed52f8e5f188be9baf0e2c6eb4feb97c60d3a7e4c58b0b1a3eba7dac5810bad39f645f8e7d0de13dee411875c9a53180c4264bfb821a41624dfc5770bad24560268fc709ce122c25e4901871635447f58c088103020445180088e973e0432045158aa6142a20bc9010c750206040874b16620dfc20b44759f822f0220bcbaf07be0ca420b8415170a11d432c88bf1436256465083b3076221ac7da886c882f2bd455c8a75175e2cc41ef832921122e8c7d4869d150222fc20c84171442286c511894512d232844e88c5b069e3fac11385151f911d2e0408f7b155229945728b29071a26fc30c891516fa3ddc3a58419082e424a4dfcbfb1a5124562cf838d0c3226fc20c89149f6b0bbc7da4f7b9f6632540408f7b151a2924564841510da34b4354883920ae0f7c5058cf5117e197483f4f7b810242547bd8415150243445bd50958cb23fd27bdc0811e761a748448f7b1072298457090cea113105482b859f082a42fa83cc76b200f287c3e44fdd83760dd266ec64d19b93ede5e38727177102060408a2d1a620ebc599900d179902060048081113a2ec26fcc743106133760b386228103020479d4c6b809a1392539c7e118d524060ec86408a3b07a437b851d0de523e63c8804d12011ede0d180c902091bae47c8838810300240408fdc826b068c2e540818102167c1d7813516651ba619486ea810302045d883af913a0022179c329069e0ecc1d880df038a1eda040c00901021ba4179889d16650bce1d7907910da401c6fc8ba30cb6195c17943afa0f23f7480683af11f3284c4e88eec8dd31a7444e8ba48103002437480811e7523a63ef88f885e703941c5886d082e106443483291bc60bcc5058a13195a35144e88c8906a23bb4118822714e6236404187e119ba23a2375c3dd1ebd020632283290d2e1a8c0408b3116462c942c9863d02c62a345248ac90d4e1aa420a886b0a6e3edc4ae453787720ecc16382ef20462f92040c53720f20e2c37580e50102028c57a81451a6e4032040c619010114de83c86190a6e227457c4bf98966139a374c0091e760ca435486a70d461ba45648a49151a2cc45918fb3107210545f79071141628246568d4517ea3fb47d68f6501ca37945f283510406423a374c6e920f20e2c30c80e517f202067ee86a70d5229cc20b80808dd31ba483cc89d170d1ba637486190a6f3f74194900d14122fd420a8537007a00fc1bd4537871a40345058d45191214da6fcc86d082e10646fc8fdd913a2f327dec22706a137e61c580e517f2378c5398a1313a2400a6a8c32907ba37e2040c0e507161a9c35483291bc629cc50580811a8a41e41a84bf98152029405186f9028a23fc4e74a7381ca0e2c1948de305e6282c5098cad1a8a34d46448351044e425401e803b028123e614b87c4875f21b420b8419071a0bcc1d7900d1416284c6a289d119123ef444e8abc8dd302a40528af50df235448064537871a23e484443af871a20e4616903085e70e348574009875e00245a68b1d0a6e2cec17986e914e63f72374cb1d16923f745168d3117f10bce00483af169a14dc59d8b1d05e61ba4539ca2d1cba29ca856c3e105920ec2854c419082e2f92853c565096e139a539ca73214e2cf420a832f070a308a853c5fb1a9e2d12539cfe916051ba600483af169a14dc59d82f30b1a2d0453986e91e75240602f854509cd1ba632286970d461bac3748b3d0bf6313c8268ee90c22212c2e1810d0f120364259837d028e12245818b39027e240426f4a738a6e2cec5a08a731442397479d86970d462cf42fd8c4f109604341be8fd1865e3f42539cf3b14e62fba179c00905e628b46988b49163a2fe65fc883485e700245a483af169a2d0485382f31e750ed6436841708322154378900307c2147c60542f3963a0e4441c8a111a26282c4ad8619159a2a4452686a90d4e42a432e865f082a21ac1798be5121230241f082c907620ed419b816e85e70e445fc82f2a1531a9c3548b1d072220e45088d831a26282c67a8acd1522293442a83e107c62fe420a886b05e62f94604851f0a463f1c59c42f385d20bcc13e804d1671429e5818b490a6e2cec2c68b411e761a5c3518b3d0bfa3ecc1978415107228245fa8375214704342f84e699cd2413a5fcc791167114fe5fc88368a6f2b345268b410cb214fc59f869d0af23f745168a2b146233d44d889d110aa188c31082d30a320f8c1d6806312d6263c23987b109ea14dc378453f963a14fc1c290a716922d0432c8acd149a2c0c8548a2d145628c44d18a3d19ea274442a83e107c625b459e86a30aee428a854cb41214e10545818b491aba25b459e4a7390aa0f841f18a72a14f3ecc29f48dd8a4e15ca29fcb410cb22b345488a4d163a) (ReplayFast.packedGroup 6 0x1da44ff8325022e0e2474c51918d2e297c00b801500261da44ff8325006600c436a81d3138e055c2bf89db1bfe045c1c488e0a31f0ce45298017002a004c207841514fe463643b917d8fde27623b4c8a30ed245f28c5c5ff231322946a447698ed20e5c5275187905a460e3be91818f061fcc134517b8e521cac60247698026005400b8769140622648bd46ef84621bbc1a850ed892e31641a8882321d945ee0098015002e1da48b2d16714051da68ba87689ec321dc36c86d7084e027a3b4c769002e00540098f6106fa2134301838113b53d864168efb14d61da48b28a5b14ae125c7b089471292309465d917b2302292c8c1884d0bfe16c432c8a66a3071da48b28a5b105e005c00a8013074a16c432286510cb2271c53386bb0c7a17fc8a385f0a30320b477d8a6b0ed2459452d8a57092e08c46d3875d104616b28bdc76922ca45ec52d517f8fb21ca43958bfe9ec31da48b28a5b1ec245ee0728a470c0645de1d1884c9ec320b477d8a6b064a00c401a83510462292c1d08bfb86460a523b4c325002e00540098a5f17f645ec8c08a5b0aee45fc4f9918313b603943b48a6b114245d44248a57092e16b44d4894b074245dc1a84769802a004c00b882d006e00d47b08768a30b1c7c41f871aa17b42f41a8518387462fec3058013006600c40b0815d03e604ba8bfcbfb114a45fa8c0c82f0c0a3bc28bfc39722fb45d4424517b8026005400b8bfb22f6293c4528d490c16276c1c2839b149545ee1be8bfb006600c41c08a4722f3182c89a4e338aee03947198dfe97f7004c00b801517f6280c44c9167a2ce216a8bbc23113a92fee5fd8a6714be01ac03788510d2245e434b86a314fe22248bb4ed5884a3b528bccbfb00d601bc4288691105e1a5477880170026005430489db22ea236c4ec8a6b002e005400991790f9a1f9c4fd517994be20bc416806b002e0054009877f0efa096425984c7013615642a98643030a0ce47a789f2a2ef20bc00b806f1886331c43c87f70fea142c04f81d70c85236e41688daa2eb005c00a801322e31e644ec516f893212445ff4bfb91462fea8b6c76b14d52fee52f882f1d9e296c0098015002e45b45018a670cb245bc1ec8bfb149e0e5c4248a5722e645c451051738cb221528b8c577002e005400989a30b52125c5358f618f2a2762711c93914352fee533882f1d9e296c0098015002e45b4501916f07b2196452f834506860f0c1dd8bfb14fe21e471186970746307c4ed4bfb8cb21a8c42a8c1f1442291c51e8bfb1ec1388e4178ecf14b6297c0198031002e01bc009887910ee1a5c561855d183e291c0ab81f1013e1b744008e22a2df196452f80330062005c00a801322e227cc1a1916f14fe109443c88770d2e2b0c2ae8c1f148e0e8c0ab845703e20bfc04f5171872e2a2a8b7ca5f0d46196400a8013068a0d0c60f8a4707463d8409781cf084611627b0c6a30cb215dc5208a39006600c401383a302ae078c52b86f3139e27344e589a3147a33d465085a90bae21547b48d5d1e4a124c25b82d31ec145b644c916710b945ae0f186f2a2d315543205167802a004c20183f30685459641785fb1de1458e00b80150026045c1ba8955133637fc82c857f140a38144e350d98bf243628b0c10106c9102e204840b00ed352e42d88590ece06cc6a5515f8af223aa8aec57701ca269c2d6515b822e2c6a8acc375183b30744a7515787a20b641eb5155904a0d328a9cae7003600645004517936226d4311862708e61ec435885190a2d2ff61158bfc9c171cec70551518e560cac4da514f808230248a1514d87be1944659c34f196616aa8a5c3951a854526446896ca28f075409451458e7a1cfc4fd51438a86072c5f2514186ea0bc41bb513f8b0212d42ee513d81b60cb41a74d178b8e17240d98d16a2771d8c29951398f1a20da89bc01b003a011289ac1fd02c131361c68c4ca2671f9c3bf5131806600dc2e64d918ade3642897c5f30ab235ba896c735100d44ae16d87669c63129c71851298152028c2748ad4a24f1ab45c751258ae21c8a891c32108b544862bc8622a23f0c8440e4d73913635ca865c23121960d4288ec5811369446e0728de3185b30b41a75119840a0b141515117840e08da88ac5770bb6444e3188838a223298c62d510f81ca0502886c8a51fd144264ae8a2d221131ee015802918f6321c85e8a44a217050c48289b2a2130ec43d7886aa20f191445f510599762642881c1fd0e3944062bb8b22a1ff3ba42e4867d21fb11dc25550fba1ee2f9287cc58d0cd6171a834c0e520d1239e47386b8a1ef423449c50f59ff621aa879c47d21e3154c26350ef8e5e22c2876ccb30b59245e6128916a1d700ec01f8aad046209ea874c0e51b41439e843823115d1439684689b4a1b700cc01b8a5b0cfe173286cc58b0b8d435e337885891b700d401b876a82d715e419480df02d6236a86ac041007a1772869c27f213709ec17283108e630ca41ee909a8023004439849c591ae2f944e286b90af23024249864f0b51434602f854309cd3aee0728ebaa19f0c3c22a49198012228c48c50c38f322132860c65f202b0f8c42a449f893e25c446a493b939e3b2c81f8df4923342fc1d78b4d159a2a445268b41163a2d2420a90150d2e1a7435486a70d462cfc59e859316721e4441a8a0b142228244ad8d131b06)) (q (ReplayFast.packedGroup 6 0x27cc1c18f69231b30245f2918788363d94435517da00621a4436916d948228e4013886705ea3b2c8c386f2a0ef005c00a801323193e1644880089d330ad43e24ab3905e169600b80150026191432c8ecf1409014633a85ca8013002400b80150026014453f917d002e0054009887510ee077c2078ab3084e0e5404f89db0dae3a6452f405180120df400b801500261da44ff8325105e20b45208a39006e009c01a80511d9e296c7c28a031072282c5048cad1a8a1dac53585a514960e4c1cf89f313b61f640728f6306a2459c115866120ed16965358017002a004c3b489ff06fa20e45048a0b1a8a32b419285a512723bc433186610e561ca41be8325148228e401388530fb21d443a78df5069a16b46028a4f01ba0e5452345a5802e0054009876913fe1e3441c8a0917ea282c6a28cf5195a34f41928a411472009c8c788550fb21f5c8b6875b0b4a0d44527833914a60f8c20a907704b63eb28b6c823148228e401385b10eba066c8b6518f9046290451c80270cc2198c2d0875d0fb245b61148e20a2cf0df45208a39002e0054013801307260e7c4f989db0fb203946fa835104563f6c49c87530b5945962d383509f0b2164028c645002e0054009800906fa0c945208a39004e3a145058a091a7a32b467a805114b6236c53591671406215416987d71de23e148b2875b0b62066c1a58df5149e3f6c1c9822913a945960098017002a208c62c89f89f0b005c00a80130ed227fc3c589f89de332b44da874f0b513a1600b801500261da441c89fe80a3005c00a801322ca32844178ef10c8a005c00a80130ed227fc004837d105a00dc01a88511072282c5088a131a6233d468989d110aa0b4c3b58a6b0f9a1f5c4fd8f8522da21a47428017002a004c028918d8fce27628b6c969194220bc7788645105a290451c80270fbe219c17a87c309d645b453386f320063b2c8c3c1bd181545b63228017002a004c2fc866b14be271c2bf86209f0b20bc7788017002a004c436886b0fbe0144742c5f90cd6297c145c6ad138d014641687c50f8600dc01a876b14d620bc7788009002e0054009876913fe01b40378a671f0a1a8c28280250bfa295c2b989db0f16207440b830f05160c6c4ea82b91f320ce411889f28013005c00a80130ed227fc417882d148200dc0198027006a463c4f98051140a3bc42e5864522da29fc8cd8009140620d45058a111412284c67a8d131942274442a88bf05a60f641f389d30ed629ac3e687d7070627ec6049187081e0f1c742886aa30f19145208a39002e0054009845708b20c3c191871113aa299c11890031e4a09e412e8be48013005400b8013231e0144502916d14fe466c3b489ff006e00cc41785cb0c8a464433f8a67106a28245098ca113a221b4379840f03c6117422c832307e60024529516da31e2acc77dc013002e00548c64ab3884a2aca028c051105a00dc01a876b14d600540098017231e27cc3b489ff0706466c00b801500261da44ff83251076282c6a2834d0462292c5128bfa80a3014453f80150026005c8c789f307b2216c50183df13a6109477a887710f211643fa81d3013d381e0fe845c80a3005c00a80130ed227fc8c789f30706005400980171df60144512c79b13b1014600a8013002e463c4f98e0714163514192882d006e00d44ea805107b20d34118916c80a300540098017231e27cc8cd8e071416284468989d500a2284c69a845f03c628944ed80e51b4227e2512c0150026005c8c789f323361da47038a0b1422344c4ea805108ae117c0e8840f14122fd4432859f064a20b4019803103fa28944e9842104d2027c1ba8a6f021a1fc40ae8787098a1832028cd45195a34f400b801500260c944168a41147200dc0138035061e1dac5358231069a0d4413f83d901ca037c0738c3710b6280c3ec89b522a21ca48468c05119a37d4028866121093bee00a8013002e463c4f98e071422344c5058d4523360c94416803300623bec5358bfb13aa08c41a6835107b2039452391a3061e0c6c13c918703fa11640b0815723321804097518784b2005c00a80130ed227fc432859f13e620bc416806d00d601bc5338a2513a629bc8c3877f0fbe1f9c2ad8f290576027c285885b138e467c34a863aa347005c00a801317f621948c789f3105a115c22f81fd03e228944e98421013e09a453791a18fe21dfa5fdc031006a2fea8cdc017002a004c3b489ff105a00c401a87891df629ac3c6919a9c0f005c00a80130ed227fc41c8017002a004c3b489ff006200d41c68a4b0646381c14a519f83be07641e9519d8d9230d28ccc033006207cc8c9c1db02ad464641780370066005c00a80130b9619d433f89c70d3a299a8c7d18f232229fc8c98017002a004c3b489ff15160f6419c8a53006200d42018a032332282c41c8835070e1e248cdcbfb1495466600b8015002620bc67a895b10aa3c1c32281631d9e18f452d8651138d464e19c8a53002e00540098a8b07b20c944178a41004e1a5c2018a031e7628b45158a3d19ea256c85688551e0e19140c985251d9e37d452d89070cb2194453389c703821aec82c8a5ea32346448c986d70db2027c8cbc7f7232b109c43b5191a322464e43c88750fee1fd4214809ea323297c8c78a8b006600c40098ac323223a645238157086a21dc3fb87f5013d3a6600b80150026) (q (ReplayFast.packedGroup 6 0x446a747c41d02260dd22d9c39f0b6518c641c86310bb9363e540806d14fe0c8c6c78a67114e3a3a6c7c383064e290451c80271072282c5048a1319ea32845fa89d110aa3da4792900307ca363c53587d723193a3e7478d8f14d53a3e00b801500261f344fd9077144a20626c7c037006a1e843b64a8180a2005c00a8013141a280a529c89d10b51d664c88829136a32ec4a58a0b0b5a0d443ac883a90bf16342e545378d3a21b4311840f02c60f42179c3eb1176258a04fc89d1b1d01460368a53013e0bcc0288a4714fe005c00a801313fe280c8cc89f30706217c29b8a6719ae07f444f80150026005c8cc89f3070610541978a41147200cc018802706ea0dcc086815702b20e7c52b860113aa297c6d3825b04ba15dc08e811b107628246508a35150221bc2eb854518ef12d45f44a81802e005400986ad21ae271a29bc415148228e40138839141628244ad8ca117ea3574784886b1a5a14da42fc0150026005c8cc89f3070629fc20a832f006600c4502885f14ce02041cf8cd706ea04340ae85fd107231dc52f485f8026005c00a8a050c0e436a028c017002a004c4ff8a0314fe1054197838910be28140288a6721b619fc2fc8ecf14be15d42c68117138e0dd43568955133637fa42fca7f0026005400b8a0313fe0e248cc89f3082a0cbc01a80e519ae0dcc42f8a6b1f82276242fc031006a096442f83511a8a282c41d87890f1a46b242fc259148228e40188027006a080c119823114960c8c14887891076295c5058497195a35142d685b120623f6c7eb405194fe1b9c01b8033002e0054009919913e6378c5048ca11e761a747e4805085e7004c00a8017013e280c44c806d14fe0bcc8cc8a53234e2462179c0150026005c8cc89f31132294c20a832f0b4a0bcc74785ff0c162a0452f89db138e045c072885f06ea0f6460e4e8f9132353c5374a8194a610541978017002a004c2ff860b14be276c356916291c30e8c2d942f3802e00540098a050c0a436a04fca5300da027c1798a4f11c245f453b48e180da0bcc5278a7f1d1e10541978a41147220e45058a091a62256c6508bf510d63cec696837506e63d940e4808b126e0cbc20a90ad001200cc00b8015002600d41b3836907260f644ea83b104b6442415142f38dce29fc00b80150026169447089ff07be10541978a411472009c41c8a0b141233d46a2895b194222fc856886b1e7634b46cc86e90a4a0bcc33248e18b4a0f7c53f8415065e005c00a801311c217fc302860b14be296c4ed811701ca4562470d17518c516ce019803122691696019803106fa0e041c18a4722f229da04fc06d14fe294c20a832f148228e400b80150026299c04f89f315020f7c4e3859d117e371c5108a1b128a397465089591e4a357469683b307620bbc5f289090b4a29dc2d983811146419a2d9c34f06ea063c0e045a59d1e46c22cec017002a004c32c85a50b1a281204fc06d14fe294c20a832f0012290451c8033002e00540138013006a45f41b3836913fe0df41ec88391416282467a895b19422fd442a90c1215a0ec47928d2d06e619746fa82eb139101b6004806d0066005c00a8013006a46948db859d140616cc2078871084a109c21482b9013e23845278d3f86ce10c41b448e18026005c00a86d3138e1b5c52f857f0d922a4c2aa855914a61a5c69f83df11c21f1c4fd48e1865e290451c8027205639744b583730e4a09643c38a6e8d1b0e0c84a45b391223bea2ced1a5110e21dc8db8013234a3d84561859d1d1e29dc00a8017233227cc1c08a472346221c8c78a4b1a0a0df40188035084e09bc21f828c8b3b46948db8f6114be004c56188870d2e005c00a919913e60c9c34689ff237215d443b840f084e10a404f86d30b3a16cc4ed885d822e23846ff45b3806600c48dd885d0b66057421d8158a37700cc01884350862055a346c0150026005c8cc89f3064e3d8452f88870d2e01ac0378877081e109c214809f0da61b248b18a471fd2468c346843510b93d864438f60a373221c8db91a51cee46e2028c051138d46e600a8013002e46644f98327110e002441888770e4a109c214809f0dae15643698a5f138e15fc41489b512ae282c1b9883b04b21e243c28a6ea36f4694760514d8af2453269fc37d07060dfc53b8d3f149546c63738ded236146d635290aaa36704742ed51b194ce005c00a8013212a22fc50286451526163476743e99176258c1f451af899217da8d6ca4b06460a428d5c6d50c7546a63658878a34f34144ec51a58fde29ba8d1c03300620e8c0ab514d81ca45328bec009006600d48be519b927228228ccc009006600d48c8c40306d13a3e004837d07063a3a8c7c00906fa0dfc747ce8f149d45f61cb83669f0b0fb41e74f0988323c22742c5790b552ace44f885a9517067c0cd8e3691b70f0415c431784ca0c5c1864769913e2172004c017002a004c0048769113a280a3b4c0090ed2229c5334769802e0054009876913fe236c742883506fa466a46dcab31f0a29fc1928a411472009c5058a09142634c467a8ca117ea274442a88db07b20b4c53587d7200645f4354918f14a60f7c8608a4f1812403c5f28a8b10d60df47b2518f9f0a29fc5598d311412328450989d1141633d442a82d311b629ac3eb917d0d52400c5fa8017002a004c3b489ff064a290451c80270672) (ReplayFast.packedGroup 6 0x102a89bc009226d33fe0048cfe9a9700246a54d178012345a819c0092065357e0048d5e812b002404a4dbb801236ea049c009012501160048044812f002404b40478012011a7c1c0091f0501260048048950f00245434fa580123e92344c0090d111a1600486849dfb002477e4dcb8012372a6d1c0091b4532fe0048cbe9ea700247a94c118012304203bc00900ed46b60d981a707a5469e3568868a34b14a428448db85b2236a8d1c1a50309346633f8d18a3330b5c15c518f892e38428c6c1ad03fd45f62018a529dff0e0c1938eff106d45e639d8786a2eb0ce42174a178012285a8b6c3b90412097a5fec6a30de1126624c849117f91e0639d87e70f01150e2ee85430bb5459e117822917fd458e115832b06a144d608b813ea26320ec876cd750b59436e2bb90b781ca32e284fc7a5109d2f8e5f18c5aa12b1cec3fe8e98a1031fe443b5077910621da83ac99520cf01347e38a4109c932e63c784971972293a831c57f0d32175a827c1150d5e41627ebc49718d53d86359886c9df70f9c07083549d9f07d422e4e518ca2384270bc459102611526f0c57f1bc1293e1188a4f104a3162246c48d0e521d726f0c6ad0bb5369e2b788169b1f0b3413f4bfb8d5a21b25f4c88310f12a4e2bf86990bb52a0632c8e3c94ff15dc2ee4a778c7629be2ae87c294d71ffc369887e837f06f40df886c94cf21fc404887894bf03943724a5b8f5e0ec2105c20b04060d3252bc3330afa26d2520c5390ad528e637c853b0ad128562458bfe934f07641eb48e1809a253c4a98955195a360c69a899b1c7a3f1c0a190590c8a15840f18df08ddf194442a46e58af219442d545c59142353a2d2c659117d134e2fe908088e71e6c3bf422d923608da037c2b50f9501b615a842b07ad01ae11690b680a31ad425b85d6806f1ca44584035839e04ba018c79d1099005e4368d2d11cd0056072857722ba0d3c4a08949146a34d4269401381ca269c6f34009802e00540098051006229dc0048f4d140500ce2bc8de70d5a3942013c0e50ddd002600a8013002e00d4028803114ee3d2c4f9806d14fe002442885c5140a11cc53380330bf6182452f89db022e1a8c0138ecf0aea16342ed89c7152626b451e8cf5136228b442a83d90a6d009e00a8013002e00d47a589f310a211cc019860913b60e0453385fb14be1a8c52b83270c8a28544ea8da7004e273c5108a2d207e400c42a8d5d1c3e0f948b64027809a1a8c08b8a411472009c47f8e5d130228f40a08e8f06ee450485385db227e02ec12d8be8806701ac01b803300de1724898858d0d2111ce1938a39006e00cc00b8015004e004c37385a50c0a238445285c9226243e44ed85750b1619144e3884b14be1ab41d0811713aa295c0268dff135a26cc6a289b1136a24144ab8f630c4618840a081431d1e0ddc23980b703d6096c3724a4b8282385c1bb4a2583c60c3c6f045c5806229dc2e28a2514d5291e2a985f6944b00dc01a8eee8b8b00540098017006a01440188a771e9627cc0368a7f064e290451c80270b8a27744f289e71a7a328465d89d1129628544ea837f04620d441a680e701ca0f945238a57092e29bc53386591e4a16a471e904f0aea009420d90748b8b00540098017006a01440188a771e9627cc5128a470746295c52d85c5149529be30588e094b70c9c5208a39004e0dfc118878f18b2293c395872901ce037c84f4a25802a004c00b803500a200c453b8f4b13e60c9c1c080e514de28944ea89f9149f08c43c790ec944b0e843ce8bfa942b0e842e2c7a517f500c60288009006600d40188a4f07da0da2062c2690f0d00c60368a7f00a2005c00a80130062275406285c514d523363f089c88b8b00dc01a8a6f0a2f1ccc3b540c5802e005400980c514060fcc0098015002e294c50140c584621e341c18327075229040138837141628445048a151a7a35146898ca117ea1f641a8834d07ce1f5c6048df511aa24f448389710b3a145c07280db02da0314411875d08ce126c7cc8f470621167620e8375039221b228bc38304620c9c3c68837141635141a683e706a20ea4483859d0a2e16ce05b816c8a2f0e0c41b8a0b0fb2009c1938d45069a0f9c52087d711aa23c45048ca106a2284c4e88bf51472145c53385b301d602d48a0904e8b6734f42d945179a7a145c2d9cc371de1145e5238a41006e00cc00b8015004e004c50280eb0c0e02ec28b89c70cd616342e2459d870608c4193878d106e282c6a2828b90a60d32018c017002a004c5408d8f0062299c2ce8a92818b0c9c51c8027136a45443948c05021e036c06240319b1e19140368a7f15020e0c00b8015002616cc41c8a09146a00c42fc860714be276c76785750b1a0a2c6ff403180da29fc5408d8f0b6600c453583831072282c1938017002a004c52d88cd1df6276a466c037006a180452f857720c626d2018c383107228245fa8ca11422360c5058d45195a34f452b8271064e290451c80330062009c3c587d9144a296c3308663092e459c6048fd7119a291c02781fd0c0213a40ab8a5f00be0434782914117c928961c1883914122fd41938031002e005400980350bf2181c52f89db022e0ddc12c8323144a0a422d9c017002a004c2d98f6113b53f5e5208a39004e198407290ed092e37d41158fdb0b593d8619383830c8a44c452d8efb90a6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383e05780ad0156057c0b0810d244e3a2c1ba40678122023c04689df214a278457b8de3158e20d44ef89e115ee1d1c03387890f1a2b2c1cf922d1c5d277e4f08af713be282c92049dfa47a2bec707923d15f63abc4ef835b15ce278457b922b15b620d45048ca1011a023c048923d15f645d43258fcb0b1a19144d891f30f861f148ef923310da3cec2078bf115a545d64d88cf5247a2bec1ad8ae723e621543e687d70fb20f64579923f1412284c7278ca117ea2744801917506fa10f49218ad317e2277c19c83cf23be1f0a921c35b15ce3c9454180a1147e43045f7832f1bea3d944e45175a4562b6c91e8afb06b62b9c43280af015a023c04680650122115420791751aba21b41b287770d2e1a747e480fb24863f2c0c2863ca47f278491f8af6a45748f457d89e115ee48ac5168d31247f20d4757c7891d5d48ae4f08af706b648f457d806900ca167c34a91f3015e02b491f83ed0672490c22a837d1072282c4d887cd15e60f3c5f891df13be1f0a8efc16306b62b9c047808d012213ac8ef922b1f95490e1ad8ae7011e0234048840f10d6357443687df15be1a5c34e8fcb0b2618f41e591f30f9a1f14579523fa47a48fc57d4ea99d5220d291fc35b15ce278457b8ad31e12196443280af015a023c0468bef1e7610bc353923f06fa11541ec8855144234c4920d21d15ad48fe20a832f06b62b9c4f08af71506028451f88391416282467a895b17ea43048568f650fae302a91ec4031da545d6047808d22e93b4e3a38ed310c134e61bb8d3904f522ae19388aaa4773fa46a48104a4730084082523792da04a291ace8310d548ce1ad8ae7011e023404886970d3a3f2c915863ca463149428f86f8a18f1a9c863522da45a0952915c507245548be2c68fcaa45b02bc055829504220a4a915c08d00ca48ac00f82b7030948ae04780671376060c15c522988fa1322913c0d9069e0404567522595de02c405787cd10361e4c5755223803e0612910c86d243f071c2ed521d815e02ac047808d012220d441c87890f161e441be8aeb15960a5412583832149486e2bb8e10a433198c42a52178cc2124c2d452159ca61882909c79510911276778849c86b7229c1ad8afb24233754577520f8b3220c2906c1150d6e176a850c5472141348651a8ca11a41309e2cd8c26a41709141b45209945a268c903d03d0b513afe0698ebf067e26ea902c33906d10d6e44f835aa3eb141c31d435b90b219bc1ad51f3a3e647d457d8ed32407227442c4c85871e446c0728c8483cb0794379520189021322617c835185e1d728ffc67506b547ee0c183d49aeb35d441a410b82aa042a61ccd4519ea0f9c61c8354a3f309bc14651f5a3e62bac577873b1c1d47ce3998aeea3e3282c50489b1194218843d68868a3df03d430a50f78af238427fdc47b095d3ef60c186408df702c405787cd0df539ce23d84aa9c833b4c42c4e1b936a34ce4a78c2298db15fc7fd8bfa98573ce413440d181a230aa387c4b31c1517561958fbc86af2bbc2ea87930baa1e248f7810d015a02ac047808d01222bac1ab91f3106a282c5048d45194221b4387882706da045c563815f02b20e541cf80d918da4292387c5d50f122bac41a8a0919420d5c8f98ad723de28d4436886905ea071c54180a100a22f945418a3f02360dbc87b45d5a3de043457780b1015e1c3c41c8a0919421754399835723e639022eacad715de47bc086870f107228246508a0b195a173c04885d515d60d5c8f98e1b15b621a43ef877d098e163c6994e1b821a02b40558577092e386a2ead1ef021a1c3c41c8a09194217548f988690fbe39ca8f5cf391e3e09a22ead1ef021a1c3c41c8a09194202c40578e4123de0434387883914120d6c51a86a30baa2b9c3358adb207a47aa70dc5ad01b2056470d470f815a02ac38751efa3e22b6c8fa85cf015a02ac04691f923de20e28fcc57715de282c5048cad146a176c8f9864506ae16a48fbc733207947c68fa80b1015e47c41ad866b15ce1a8c8fc8e031d6947c68fa8aef0b9e47cc8fb85db0bbe12cc8fc8a091d6a2fd48f891fb23fb09642e951fb8fbe1e128fcc5cf23e220e28fbc0b1015e28f45168e40a3eb2bbc3c9878915ae2bbc1ab91f3106a3ad45048ca1146a44fc2ef85db20b215d4411858315b621b417a91f50f362b2a8fac835141232841ab8a0b1a7a170c56b84b715d62a0c0508a3f09121d7411488ad1e0a2f928f9c0b1015a1a5c351871b15cd47c605680ab011a47be1be8389158e47b60af8161018e04ba8f5c577016202b405585d70bba1a5c351810d15ce1c6c32285a9195a282c3878838a3d304042e351e78eba20941a845d3904e174a236cbdf08d9479619c836323c70fd41fb8076a3c30bd435186690aee071c2eb85451b71477e325869d0c4947764ce8a30a3b3162c8ec51db8e721daa8ecc5fb0b853efe2c28fbea3af0ce48b051d58fe21b0c2af51d390b21a148e8c3fb10b53f0e31486210386064c7e151cf8af22f828e6c79b239709943bf51c9a07e1bc43798565032e302a8e3c6d9238b10a443c51c3910e46564029194a383223468251bf913a46f61918820a37719ac86c51b980c627b43ed51b78ea245528b4c58d22d237328d8cac70036007400c89da9f6b06bc0824efd97220dd408b8b1288c70d9c0658efc8817118c7da40098012) (ReplayFast.packedGroup 6 0x7d438e519992322cda8bcc709103945d62ff85eea2db26d4515886ea2cf0b7c1e7514d994225a443688690c420bd42a08db8a28f141428384c6a28b1f345a151438f9a2d1a89bc32f166d446e295850aa19b2d641188b1ea19701c434a50bf819a061284dcb5101ca2c12846c037003244da7abcf5716fa19445cd508b9b9e190c31d81a70a621a52820c3030f8940ce36b90178ffe21d27e2c80110ed307660e8c229f4b00dc00d801d0032280a7ccc3090eef00dc3bb4f8f8f9a3f12013c38b004d3dc61c7911a81030d140404e33864e38ca347c037034601da345c68b00e61a3a527c78f149d009e3c780269d7f00b48b34499805a1262040c8650101393e194914c9c670e047194e45814a3912720ca6d208138662ae8f869bdf1e447cc4dad90563e926a9c7f323992bfe020914295f71cfc7c74af78e863862579c7f922f10836164820c95df1cdc80b4aeb8602422a573c5532451236e10f88da95bf084c8cc4adb819a451a56bc73b22892b3e01b8dac950700dc00c801d00362a1a4f0c0371aa51dde00d90328edf2e1c5e88669172d0d6e127876a86af24144d440a18cb232d2048c22509121db201bc03715ad023e32c903d1c79023606c85b080d30cfc418403793c200da032c58b106100de0328afb150600da032c0370ede2bda01bc0a1159e45f457f8af706b62b9c84d808f011a024457d921d1412328401b8af31db601940348e1f10d22b7c34b869d1f96164c31d40698fbe4892032c35b00ca01a43bb86950b760d5a01bc03715d637bc5774ad390aa1bcc16980b1837e4722057c69d0c961bc2050caf7068a028457d876f15f600dc575835b016202bc44e88210f4242fc6858ad28edf426c244876f191619143bb91ff10722b6c5058dd5995a38f2050c0a11507224490849bb87060d3a056c0db06a102861ad8ae715ee2bfc90e8a0b19ea3da45048ca113620d1484d803715d647cc05880af015a023c046809101422a0c0408ad31ee21f7c75f8e1f10d621a47948e4f104237543bb840f0d2e3f2c32c8e410ec6201c22d863d15b630ec31d91df03061294136822313753dc601b8aeb016202bc846881a9d7f0d6c573909b006e2bac8f9808f011a02443ef88091c3e21ac4348f2915be1ddc20786971f96164c31d863d1db611e49198ebf079e0f643b382251dfd2a0e1ad8ae715fe48745048ca1213600dc57591f3016202bc047808d01221e8440d87df1c3e21a47948adf0eee1a5c7e585930c7618f423c8767047e26ec0c18bef15a528fe76d863a81430d6c573803715d62a0c05880af014228fc3c4881b15de1f7c6f7886b10d22bcc20d86a70d523dc268ecd1d0c1d426e84d803715d647cc3b250c98b960d64418509b806e2bac846c79315dd3d1600f81049da71e7c63f4eaf81ca0e041a74ead894a172a74ac1011d170e641b3421b843609a2744c79510993a064468fe88df7084c12840378df600dc4488afe959703641b546fb95961bea64ec59319391bee57d80370df62bfa720c35b15ce023c04680910cb2192c9178ada9c1f1fa44488d3b884a21da565c7471c812b1e4438d3a93bf0c9c1bb48ef99ae0dda1d7c113028502ae01184c6806f278457b8e81006d019e19f83ce806f019c5088d1314163514048808f011a277c85289e115ee028451f80ab158e0e3c7078acb046200dc4118827185e0d341a8888505a6148c23380e100c623644b9893f0936013484d8f98806f0244047808d13be42947078acb04620d6c5738067141633d469e8a83014228fc1d78afb1ed21f643eb915111aa00dc19688b1091a2b5a01bca3f0142278457b8091011e02344ef90a506b62b9c0558ac7071e019c5058cf5075e2bec3ec8f691c1e2b2c3eb88d522a208c46a28a8306a226d406d8036875f0244047808d13be42941ad88651c1e0ebc4778ad29c5f0fcc4304e0f86b62b9c4f08af700ce28246508e0f1c5e02ac5638a0b1a8a0244047808d13be42941c78d511e120ca41388bf512b62a0c05084151e762fbc1ba8fad0d3a3d945f288c9121224840e0916c9c5f0d6c57386a71e75383e56988ef15f62bbc3cd8eac91df0fcc76940ab8122023c04689df214a23bc717832715b604c40338a1313a228245fa8ca11416351469e89e115ee0d6c5738a83014228fc1c18f2501560e7c565823106a2039c06f8c37136a423447a8911023e07a48a08d4d17c902ae4f08af70122023c04689df214a0e0c193806714122fd45058d45015e02b40558e0f044a08c4565828d04b20dcc1bb840f021a11547a281569c5f2b6c0338a09146a32841ad8ae70d4641646ae836f0aee0d6c57386a300ce282451a8ca114162a0c0508d5d10d226d439391e091df0244047808d13be42944f08af7070623bc0338a0917ea282c6a28091011e02344ef90a513c22bdc05780ad01560c9c707822504622b2c146825906e60ddc207810d08aa055c1ec92269c1f0c9c05780ad01563bfc1a883d901b2115474a815691df0d6c5738e0f0bfa2b7c35189e115ee019c5048a3515ae424c2cf8131142627445fa8a0b1a8a0244047808d13be429454180a1147e0e7c5658231064e3bfc1a8819b219a03ac47688ef180a096c1b9841b083a4322707c06714122fd45058d450122023c04689df214a278457b835715be1ddc2c58e89064e383c1cf90cb1595)) (q (ReplayFast.packedGroup 6 0x4a9e2148876a54b03f41b252a38ca2189a950c81305c14a3e20083ff00ed4a362bc864719254a26944863ca51716346e692898c7605ec8d4c4ff00ed406e2cc859b13b11a1e2fd86108013216c42c868700113e6e16c82bc99ff226467f4d798efe406c3c14bd5848a1daa0d5cbd50b1635e45cc81ab16a610542c581ab16a63e6c50491a904b22fd47d651a99f3628245fa8ca11416162c6bc8b9903562d4c56e8aa10aea20ac8d487df065e10542ce8f65136a2e44943877f0e4e1e4c5c751d7941633d41ef83291b3222fa8d4cbef17313e6e5ea928d106d3e3e3e68b8e9af33e3c5108d311af22f5441b4f8f9f1e2f561be858b0b22163c012882f07060e241c38b3d16162c940808bd49f1f162c6e58b970b1a2e2c0d58b530b22163c0128575105622446bc8aa7171a192c64d88bf07b22cf47c784270852006c19788370fea282c43a89b1136a1a5c2aa86210f861ec45c94f8f912221e443b855d0fee3e3c00d8b8f03a6091422d880d0ecd2a9e4488aa70fee1fd400d8429235135e62c5882b0f124a2c6bc8b9085670acc00d4aa790ea21dc0ef86c9084e006a2dac88719fd14de430843710b10ff640288768357162c2c68b8b15ba2a8452e882b2512282c5048cf5136232849478b8f03562e641fe83d90a6e103c1de886b1a5a21b46e587df0d662e5c42a85250caa1f145c987d50fc6302a29bd289141626c45048ca10b164a3c5c781ab07fa16442c78025105e14dc0d283d704264a8a29bd289141635144d88a091942162c9478b8f03560ff41ec858d171633d48eb85910b1e0094417853707ae372c0c38f9b172e073442a86450c962e342da8225048a39e459e45b590561d9c3b58aa70b6a4a6e408871c8a6f20ac94d43fd8b162e642c8858f004a1634417882b0a6e0ff41e7929b84260aac6af43fd881e21ac3ef83fd07aa075c0c345378b162e642c8858f004a20bc41580710a6e103c435886d0fbe1a5c7e4925d07fa0f540eb81a125364a7e210801aa53715bc453871e87fb08641fe45378b1616345c585910b1e0094417882b079e0f4479c82b10426069c0b981a100364a6c5cb8537171a4a842ae929ea54315bc553529f8ab21e1c5c84aa790561c6c2da876a8a6f20bc2ba864b0a6d06ae2c5928f171e4a2450589b10b22163c012858d171620bc2ba92a103564a7c03b8425079e0f441588163034e05cc645801b172e1fd443f86970d922a9c31143fda47e2e420d5c42507b2162c9478b8f25424a245058cf50b22163c012858d171620bc41592a507fa06cc0d281ab172e0f5c42a82130c961dac3b38b8d0b6a223c43b880b0e454a96012807704864a8e7e08b90a543162c4158e3117214a7e03882ab079e0f542168186a53b0fc41f78076a53720ac3b584a70b6e21841fe83fb00ed4a5e2768c0aa51f162c947882b1b964a5c5cb529990561f1294bc7cd17261f143f38b90a52b216c1fd8688a51f162c2c8858f004a0adc5c9928f25271f345cb528f8b164a3c5cc85910b1e0094155868919154a3e2c585910b1e009415b8b930e4e16345c582ab251228246508a0b13620ea456e8aa10aea219449c928f0fc21f8c9498b970d12474c5c68faf1ad6338c59e832d0f5a3f0a949c58b0b22163c01282b725231f345c9528f90ca162c2c8858f004a0adc5c988690f9a3f245cb91d39136474a946c7890b162e44415928b0f06163c80d877ea517162c5c885910b1e00941318b250f222d9a944c83923af162c1c18b3d06fa0e2458583ed23ad4a1e4358d2d1b714a163f587ed00314a0e94187410e862752941c7c30f920c143f590dca5032ed43c68b2ca3cb2eec3c68b32806f00dc8f251d3806e474a004c037001133fe01b8cfe9a9700dc6a54d17806e345a6afc0371abd006e01b801a803300dc00c401d806e00727d3c0371f4d1a2601b86888d0b00dc3424dcb806e372a6d1c0371b45285e01b8a16997f00dc65f4f53806e3d4a608c0371821315601b8c5480a700dc0294c45806e311203bc03700ed49fe16983e8a4fb15dc93dd19b107149e601b87770032007400d80490f0949de01b86770ce601da93ac101035606b48b0882f0b8d49ce16f8254a4e306940c348e5806e00744724ee1806e1b4c36a8ee0a4df32545fd51e3806e478a936c835142627445048ca1141633d435185770cb2387c7b486f31bb6400c43681bf05ea391286ec037003a4372935c55724d3164c3218c9d0c76499e0d390bea4cb498c2f8858b0b2e041a931c0c70251240e0ef8902a4c320b43c18abf061209a292fc4ab0b95497601b867d0d0201da92dc6730c8149663e487c3060a0ae292bc12b03c1495601b801b003200744e952518f8649443e352538fd21f0c3e3887724a31d0c927c3030571493601b88991b45427e1d088a3213d492e2a9847d0a11492601185030575491e01b84ff00ee19c40ba863ca48b1e743bf524386820cfc4f95241900a21fa85fc1d5217d4756262856f23a948fe3c9877e89bf1e2c24b84dea47b013c272523382f60f52917c2af0f8948b64538f10a45707f43904931926237d22d9c6270c4207142d952298fea21d2913c72717c14896214842721494876190845ea42300dc40c8817064215c43428cbf10c5049e0938092a3ff076c06b51f38a9623728f0ca2b17dd477e20a832f06f504860908092a39b) (ReplayFast.packedGroup 6 0x4ef69ca930ca7771e249b153b98e4e2d729dbd2c9177d28fe992858d013a28fa9dac477098d4ebe20784890f124ec440e935f107e10dc1b293710f364d6c41a8a0919423dfc4369359044a0a3402985fd26854e869928951261a075c9d786d310e621c435f93b11dd64e829d9c39906c94ec62968572a75f4c949d6c58d1fea18ea9d5c25305c14d2e5de8bcb0e4e4d2a992d3251b9e12b42cc847b0c824ea61e48830a74f3e8c501539788f620c29c9cf7f10da28b4698883726b54c966e7937912a24e4c992842f1b9e4de49d28a8f272e18fa992cdcf26f210bc6e793a5151e4c929d2c6d30c764e8e2cc859b012d4c9699293a1803a4e7e00c939d9f463e929cdc7cd13ad2a3e00e8019151e12ba9ccd1a310c14e5e4388858a727373c4a89391272619029cac0c926654e4e04c938aa6e33dfc48c9371166d4e462cc859b01294e3e425843b0e454e2e25684b100422a3a9bbc2fd06164a3c21b934f8a5a207294fc24105c125469bb934f12a24e2494f5383945a34c49b0537792a24d3c9c4801b06060c2c2c693770e721d8c25387c527063b6c31d879f13c2006c181873904460c2c011938d15f60cec17e840f27164e3c96886e2a71f1a5c3c486bb0f422f144368ca326f94e362f284c6a7170bf418588710d7e15cc40e538983be075c6e6538783f601da9c1c58d003e4e0a9c2c7cd177d4e0e2e3933326194dde9bb874320814dde04c934f0046007c986818500e612aa9a7c95100464ddc9a787390ec64e0c00d818103be18fc76d84ff09514e0e19f830727030ac4111537f885610b400d537792a24dda9bec91926c22d7a820c30b20814dee453881ca6ef008c25684a90e721d8c039852926ee4de60ef81d70c7d4dde00f801b13c206141818641105e088a9bac09b26e70274217537181022d849b7cb5926ab1f345ae5333834606124a8c09b12a2027421793330b1a1b4c31d85571d81349e1948d26a667008c9999354a1db43b441a536d82ba057c0d48108a6d715dc5c68b950d1a2cf29b4c5930bdd4d564a8809d01364d54217536796a615dc5a8535592a2026c011801f264a4cee0c2807309514cae9958b7ea64b1b4c31f53238d2e4d8a4a8c09d067e4c948b483cb12a21ce43b187a10f264cea4a8d32522d20efc430858d0046103c244878926aa1e64255852915ee4c8c31d869726ce08947bf9369267a25443ae8bb4a6cf163431d87990d2e2bdc3d29169077e218420787891e964d9a9b4ca2d10d94d964a8936517694d9e7bf886d145a25445da8bc326cb4cf49abc75d0f9a2d1c1188b2ea6ab4c948b483bf10c2103c3c4935726aa1a5c2aa8af726c73dfc997935aa6c33ecc41b535f887a10e440e535d872a45829aad3250b1a008c9aa863aa6b72f1c5dc87cd17994d6699e8bb5185e2f029abc02326464d5627b84aaa67f223c38c532580464c943cf84aca64b008c2448789269e1ce43b187a10f2612a40399325267e1b3435e8f53067e027400f826d044620c41de8575268e4d249a8535390da28b44d18d31106a2e145d786590b514d465e78bd117124cdc5d9533fa69e008c25485290f261e843b18739067e027499f863ea66b20d45e053258da61fd499a9324a69f008c256534ba6962d329a4d34917853dfe7bf8bd0a6471b4c991534d979e30bc5de534b979e2cd45de8231185d4d265588bab17822e045a2926d17214d1e1b4914b020d4d165e88b970d462ec2996d32d171d4d0e5d586a317214d0639f8830a67f0f2c99d533d9cae2ed299dc26d04454ce65cc8bb315022e2299bc6591c214cd601185930c764cce27b84a8a6632e543518baea65f361c436532d8d462ea2995c65917514ca61b183690732041a993c727185d4c963b18739067e008c25485290a5a18fc2af83cb09961dd411153238c764c862c684aca63f14b4254531d80ee13fc3e15233a3c648ca98dc1d5019a04ba98ccbc30ca22e7a98bc07300ea1032915c8a7245547d62cc91f4a0ff104483f531584964c4e1c9836aa59f006c9675125914e4492988c52d0a621c8a987c3230f360a4a986c58d22d23b6c320530ba55a0da24dec5cb01b226f2984ce3d0b5215e45c552a580ee4a3c9524337866e24e2983c7f910fd4c16418833b067a0122981c82d06cd4c06399877d0f0e1e5c13452ff8e661e5c77b52fd891232c297dc24b0f2e1d9a97cc1ab25ef17f48f452f5848e0daa979c5ef0be21314978c12521194bbe08084d2a5db048c2fb52eb8e661e5c3bf4fe782ce3f9a974c30704d14b9636c92e4a5cf220c00452e58dae1dda7c7cf8f17254b8e483816ca0ef1fdc83b52e1894a1cdc3b241058b922a7c08252df970e3cbe7978b7e88e71fbc23952dd8986012296dcf990f054b6639f87870fe21fcc00d52d789861e1a96ac3211f26116a969c68910c54b46382870310394b3e00c801d13f94b362b0881ea597246c46a52c98f9a2ed2963c7ef112221ea962c50724b14b0e26184c500320122960c01d0032006c0124771a4f22a0c3b8882b0bed29062728a4109d14afe03b84a70b854af639f873d00894aee3e68b709a6f0e44026883d1a6e050295cc391009a31c295bc54d098d4ad6303925d0b8d4ace1228366a56309343b552478d82491a957c39f03fa056a956c33d067627f2955c7c70f86088415c48cd8fc62332954c79b237d))) (q (q (ReplayFast.packedGroup 6 0x2d4a9e5c91924a921ce23693730ebe034c9e5862d10e61f0a9e5c46d01a621c49e593ff8cd636da9fecb5f117e2d229e5c0d308da21c49f993cb24ed33e667c8834a79711b49b9875f0fd21f0c3e2850505aa4ec4448881c90e316644384d3fa7da2812547c8310dbe0cf404948718042141c547446d90e211b40698d3f27954fee35e86ff0dfa3bac00e53cb83be4dd421786e306160bf437e937a9a7f4dcc69f846d03be034c3b186cd0d7600749d8830305fa4f2c60882e110ae3baa9e5c46d0d7621c49fd937327961e849fb53cb81a64dcc69f84a50a6211b435d8695036606c40ef86cd003a0c2c9d8876327954fe6338807690e334fc23681df0d7e21c4369801d27623baa69fd3f927f6034c9f9866b0b824dcc23687630a62077c3d093f7278a34fc19d8095085d4fee3c99372a7f3034c9f992770cd611b436993b110e621c488f53eb970e15dc5cb53e386760cf47c14537812a14da236c0d308da00842cc93eaa713268c6989388a74306c40d9836888db4f8c06993f30b824dcc335858d0ec614c43d0879327ee4f1469f846d06764e829fbc91916b54f965a9811716094f8e06993f30cd64f8c9d88551102221d29f1d2770b1a109c9f293e2a7e736dc069443b887610f43904da3910e368a9f6cd711c794e869ac8642a6e7034c9b993ed03be18b49d093e917be4eee2ae801ca6f334c441b8bc0a6e7034c9ef866b27e64de40ef937326f21b340ef80d30a6243f49ef858d0b764eec2f9908d061619ac9d893f524ed4eee9bc869727e6034c9ef8675081e4eea775c30b1dd54de69ef93f30b1a4de49f0842ea6f3034c9ef858d013a3b6c9bc93e8a7eb228c88f53f381a64f7c33a866b27da1b4c9d886d310e621c40ef8eeb27e33e947d1c01d003600647d153ef8e4a1e1c99e53eda7be163406993e900424fae23c8a8ea7d3034c9f3c53109554f9644887f5223d4f8e9f08edb00322a3a9f0c09b03ae3b6c32153df81a64f7629884b0a6e74dcc37153d9913225b29eac3211c714e2641a8b851c7a2e529bcc021151f11b43214951970e2e5c90d8bcc88db069c0eb818481a7103c3c4895101a611b49bc875f0ec6410454784a527124f549ee93d3012e4f629eed28b1b9a0abc1df87c527b7203417053d58b1a4f5443987c5078e20c29eac58d1b9a0f244954a8f951e077c23680d326f21d7c82093d512a2103c3c493cf27b6157400e93d98f3e4f62547c0d308da4f3c54753ada3c60da29bcd37908da4eb49ee80d3271216347fa93db0c8215741e587c90e762b3a9eec46d01a60c2c7fa93daa75b4eb49bc53d5884a11b29bcc46d01a625446e793791f7a2a3c9ea93db0aba007425653db8f861f1c41583cb0c814f561858bdf01292a3e31d863f10560f2c3e4446d88da2a3c9c480d30ebe41049ea842ea7b3006451f53d5951e4e24069846d0ebe41044a893d51c3221c443986bf0f8a4ec415c82d510394f568208dcd12860614038924f0f8a1fa42174a8f81a611b43af904112a22a3c0ef8e19003a12ba29bc01911ca007450286cf0d7e009429b9152951f034c236875f12a247d425749438b36250c00c44afa79e4f54254446da7b2254406984af271210bc4a880d3095e4e249ec858d17e600749d6887308da2a3c25553d981a60c2c23693a0a0030e245884ffb906a30bc5048b5920022ef2257cdcf26f24e8425793a30c7638642ae8ffb151f01d492844af9b9e2a3c00e8641095e20ac9eac07524b14e861858fab24a128fe4fe869727b1034e51f879f12a228fc3b180d327aa4e842078789084a4f6c34b93d326b24f742cc84a30c820f2c1df817b00ee0c8417053dd93fe4cbc4fe53db984e4f5c2cc93a313fe27f402488351412328443587df26022b3a9ecc86d1b0e27fa9ebcc2726b218ea9eac09d06060bf49c88edb1f7a190404a83bf02f6128c9e353d3803215547dec59b1f7914de2bb933681a714dc06953c5a51e39be19e8e6ea6ef2d6c19483df2211034e51f879f01a54c962fb85ef0c062b6a069c0d3147e2544207932526ee1a5c3c487a10f264e0e5e28bc1270621b29bbc951147e034c992879301a64e84217809d1db625449c88a3f0ec6103c3c4937727a60df49e253d386d64e543205325a74210bc9c8875f26494cee85f863e81a728fc4a8933b0b1a129c069930ca7a3447c03b40d3a7424e5451f87630ebe254499288310da621cc35f80d327620d0c94793cba6be0daa99dc42727421d7c99d93caa79f14a423c84a8a79b4a3c1b4533b8aea16642cd93a326b2280c502879f09121e24472933b0d7e4cdc8a9533ba67618fa9e5d3a1264a1b4c439801d00322a0c4ec53c996be2d2419483b2a78f0b8403b53c58d2e2f0441b8a09194221b45e253c3800629129e0c5750b32166c5018a0514024cdc4ff53a181363b6c9bc539d92322d8a644cc8914a14c96418863d0c76034c9ac4a3f92a24c942c69389147e4c340c183bf079221849ac863b084210949ce93a1277f4e5c6dd539d8d9a4e729d0c6bd273b00749ce53599db611e404b4a3f8a6e28fa866d0cd166d28fe9d0932527124d64217830b05fa28fc96893bea75f0e0c5a65359a7424c949c484890f1210bc04e830b060e0bf451f93b10dc64d7c40e88a3278216fc2f285fd275e014c41687870f4e0a341129358a7834e249dfc58d0b8e) (ReplayFast.packedGroup 6 0x11b43d0879305da1d7c06984890f124f3c25484af0f861f246e9852d0fbe20343f58297056651dca3c84170aea164c9a8851307b24c5c61e863f0d2e074c434845d145a28ac1be83951a6233d45fb8b8122e63dda61ed3510c1a01540b181d5039a11741be839517ee4d4c61e883528a2282c5088a09005633d44ad8d8319422fd442a912928be1a8ca37547988b6074c0e6863ea8ef1b0431f81cd0e3d51c636f9471255929de2828a76a8eb0aa4a39c31305c151c64e98415147d29be2828a6ea6a74d4c5af5451906a43b45058b5112b65142a37d41f16ad51b61c18c2ca8d71ba433254698a0a1af431d42ed99160bb2a33c1c302dd51965c885379bfe2c4a176d4590a6d0a8e1db83b305da0a8aa2cc6d52887034c5335419803205e4a218076a823321c52645378a6e1fa406994109e630694798453788da14dc2c6930d0ebe034c4188ebd034a0684448845b101a21da29bc0d30a6e516299bc8e50036454c7d29337140914de2cd8a6709121e2436985372832006a61ec835141228d45c090ed1c220364a2f865902b230f2a31c07102f2025415c54619dda2b92a2fcb8d0cb22de229bc6d30a6e280aa2ec45708b60e7c78d545b9db64d34369887aa8b311b43af93cf095219040398ebd106108d69658234a8af43b40ce8e10a337466c41a4a8795062bec5434c2d985a20daa2acb991712393458d5453818e0112a28c32f076d513e32c8baaa89b0e4c1b35353a66210549a9544b8f860c143e4544997de2d62a23cb97170e2d2c68a8b18a88b32846bb544390020aa43e2544182fe024aa1bc24706c550b61b2828906d14d362ab8edaa6430b641b4446da8524c84236529fa6f228b2236d3e708d9359e22d8457072a4632236c46d1fea105a519c10301f64a3c03b929f012511b6a16846d09121e24a1b940b0f360c8c03980750a5212b4a0d864128661a5c0b18f810b8e007c94292d124b21f1c392829715d60ae404e86e30bfa014c6b38225051a0e4c89b934d16be2f345e78b49082a3cec1ef8a3307614d3689b8835141628244ad8ca1269a50fe79d8b5aa69b2d8c5e88b4d1ff70f7c1db4d67a69a3fec5af8bb90eba359c79d5387a23e4e1aa1ec5f3018e3e0aa1dc74328730acc3e2542f82ea05fca178076a86f50c4236543580ee0ae407c8094a86718eca158640a8633fd43d387e7115150be82d8092a85b11b47fa84ab00ea22449295137864e44da236d32108d950ae0ec939488db11b4a14cdcb0959509e3f9831b26f511b62368a3b283550961c38b2ea5232e3c9488b96a70b2ed49b1d385178528ee3c48f7f0d2e28ec9b15423a72628ee51d9421882a2d8251dc41526dd00d60b08a3b006a05727c5cf7f1f162fde5b08bcd172e2c641978415106a3e745fb8c229f173e2c41a8f9d141628445048a1312b6360c6508bf51a6a44a49e1936f283f0cbc20a8f0717de3f442ce90ad1a5a0f8c7b2803d1815507615f830ca8373fd425585310c7511b6069846d0b1a299c6d98c8b27be50663fb9411912221daa06c23116954fce33a8db2a7e30c6c40e53df8da61b549f853bf803206129b9cf1b08b546ae3358db28ee71d14110801b043a1fdc43b8813061911b6069846d1fea12ac25680730a62496c8d580d5030911b63f78ff5095612b443b887f00e601d492d88130daa1b4c0c28ebd003e006415f830d0ee620c21ddc231264d034e9b9879f08da4dcc9f980d327be49dc2e080230f4a0fbc1dd93a904a64eee1cb83648777034c9ef927708da4dcc9f9859908f64eec9f0847908ee50343359419064216ec9d6802300420eec9df9410a8331e9417e883127520eeaa06c42b281a505c621855100394fee35e855ea7e74dcc069853127054eb62c6868727e617ca9d4c33927594e0e3cf84aaa6e73d4c9d4876308da4dcc2cc93bb27c211dc23c80d30a624e0c338807727f650462cc864307960efc170881528214e0e9d4879301a614c4236937308f211dc2cc93bb27c21294a0c87a10ec6103c3c4869502f606c432191d10d2e4e0aa0cc5990856503400e854f0ade190c0d38694a77711ec23c85990f9241045ef83cb0c86077c9dd541788561b4c00e53a9a6e611ec23c846d01a64f7c93b941326e64f7c069867508f611e42cc846d081e1e2421293232752190aa0ac3831685504e15787c8a8234a841708eeb101a503e2af801ca81b10ac216801d0da61fd42af537381a614c49b9940b8f4212aa9f9c6cd21194f860ef93e0a7d320c41a0833f1f0541ae8358b8ea6e7034c9f986750cd64dcc93b82c30b8211b42988645081e1e249f487630f2647441f7832105c20abc5e28bc128134d845058a0919ea32845e1886b10da34b442a8b4507ce2efca0486a9175550263e994078fc63902a02c9d7185e27faa01cadb0be94eb619f8252a6fb2e5c5a588ab16314dce212846ca6d31b3c9b451d186724eb282bc1db211938661d3845e90e7474460843bb878e0eec170446d81a614c49b9875f0ec611b482088731c324df43ca87a320ae1634335842f151f2a3c9fb4e1990e238640ef801ca6fb034c9be858d1b6d4df606993f30cd64df2a00c5bb1b6d4df6439846d26e61d7c82080d3081e12243c48db70b8216ec21781db03a22a3c3d0805512324df40ac8b57163e2d8c5a78a1114122c146c18ca1009a13946ae84b30be6)) (q (ReplayFast.packedGroup 6 0x275c4ea83bb13f527964f28cbb0f9a51e2799d40d166535f61188efe8e0b1e4c3824c3f9afa2962382d01b01aa1d8c61f858d263e4f3c2c9860d261620bc41587051a2b229c6c24c3f8f261d8c2cd85930b1a09842448789095201cc0848c3f1e6627fc0218a0513e6011401283831076282c6568d1513b607f40ac4f3381aa16349e7930b095214b42c9882f1056229c6c286bd266d30fe2c9858d04c23ccc2448789187e4d249984c3f9e6616349e7882f187d3cce71780d48ee7036487642bd856e0f5a130c0d501a60ce415e82610a62170493b91e31e664742130c2bd0b1a035419c826127821dcc2df884509560d9c4188075042e1e94128477384c21e6415e858d0b8e03ec8f493e301aa4f040698ff50956506c92d8773280a4ffc6dd54058d9a132456d85f2a7ff098406a82bd0b1a4ffc10b8f4aa7ff0ce441847738b1a105c2e380fb06721b4c41889d915ee1dca9f1c2bd04c2034c2c680d527823fd4255941b082e01d435e93e30f4a09447a553e38672006c1588f84a7830ce49d3c75f1061098606a8d6b057a163419c848904c216fc9e08ff51f7a4f8c60d93a70b1a0ce49a0535d86720fb49ae53e386721e243d393e3267a4ffc112823d28094ffea2687a6a7c72bdc4ec53c58fbe412a9e0c76306bb129c8e8426181aa35ac15e858d0b8e47a406c80fb04c21e4c7fa84170f3650c49e0873f012a0d729e0c79b0f124fa49c0d35b27022ccc5cb8b750c6a2c629c0d3810f9a2c445b68b2b0c6a2e3a9c0cb7117262c5431a8b2e86bb280c04b8fa284c3035415e858d01a635ac8f485c7020603ec130835d270214a492d8f1b0f4e0fb46a053818672478c03b83cf05560abc9d3435d86721d7c3b184a71abe478c1e782ab13b1098615e858d0b8e03ec06c91e901aa034c3c4938104c21e6c7fa941b082e51ac1ae89ff13f2276c4ea80250c6b045c69b435d8d7a18d2130c58d0b8e4e0407d91e91fea1e9c029941b082e1af44ec8339047a006c158826106320f3c1ae828ca70303ec0818339094e478c03b83cf05561e4c4ec42bd9b6e0af29a3d21b00491c1635e8705266d0af615e84aca67f19645c1463586721cfc00d82b107ae18d44185337803646ac7c882fb10394c2e0c086c10c7d46ae9c0801a857b035406982bd0ec612a40398fbd255930fe254852d235630fa956c33907da4d1a61fd4590ebe03547de80d3091220c43c485752782299c3698635187e4cda8d5c6bf267d373e3f4931c857b0ce42948dcf23c61d8c1e78d2b23a2060c34782af05564d6206ac2bd0f3246ac15e92ad0b1a4a7c98593831fea01cc03a8531277a17ec31d8641082e3e04371801f01aa02743f582b90f8d4ef62c694330b8d46ae15e92ad0c0a43e494f91ab0b1a3fd4a1953778b1a50cc9868edb01364e5299dd33b0be14c2e06982bd255a4a7c2c693831112299c7fa807324b621dc36a86d30fee4efa956c4ad253f1e7c15e4c018ace2e02571d45f172d159ea278bc288db222c60042bd857a11b433a8db688db11b43c98567057a5004298846d0ec61e243d08db70b8219ac5718b5f12324f149e6833b13fd2b8e3358ae30b1a4fdc9f193cc95c72b8c9fb4e07a36a4722571d28f15c64c2a2b3cbc101a60af423685671b6e49dc33b86450ec61e243d08835141633d494f8e071c8e2f0a703c3211122116c22b82e11c0e3f1c0f883a6a53f224488f887b0a9e4ec27e3c7f70fd21fd400d82c09c0f0e547c98a668acf4ffc15ecf53057912be3ef8bee85db1a5c79d42bd85da11b43c484af057a1e4c3d08e07178212242c6929f277a2f142e793f725f23e745ad8bc3177e2dbc5968bab162620d420a832f141628445048cf512b6360c6508bf5218242b47e38bef0b3a34b42b39406a53f2f1494f8ae317814a7e5e08bc5253e51f49b08d3116b62f0c5df8b45082a4dda94fcbc51f3a20d45048bf516b62e445898e2b822e3f42703c46d0f421e4c17687630f12381c5e092ad279e164c7158b2d287e0e1c94f52ad89124f3ca358bcf273a4ab4a314e0788da1e4c24487891c0e51ea571c835141232845714e0788da1e4c5e0878905da11b43c987a1178a12a429682bd01a6229c6c286970d7a51dc18d937b0fbe412c1be8e071f39518e5e88b891766196441a8a0b195a33d42d8946310a951fe40a845ca8fb181c8f4547ba66a282c6568bc317222e045408baaa8f32f245c98bad15022e0aa3bc01b00322762a38ca0b07f151be2ac84c8993320d464c8fc6a77b4ef48dd546b8b261aec31d546387b24d4e06c8368a2e74f0ca3540cd819a011215ec4af05da11b43b1875f0f12026c76d87930f4245cc15e4ae3a68650fa15ec09b1db62b8c2648cdb013212242548075057a09b49a9809302fe18fc34b86c126622f04a28c835141250d6650943ea6a7088c417841699b7164c66d535196c22d5c32c8b50a6632a3c9a851738b1a105a571c1dd15c53dde9988bce95c7075431f4a8f95c62e22257c2ed08da1d8c3af80d30f121e4c3d084af0b1a129c53b8a8f26a61f14a1d8f771b9a45cc2c6883127ee16349e29470a2e7229c8b953538fda2b3a547c46d0ebe12bc2c684a705da1e4c3d08c3d151d45ce8b9911f05b20c84968c70908b545ce15c943506364b442e34f77a8c6357c15493be987b1b046e6942f039a2024405871e895f) (q (ReplayFast.packedGroup 6 0x29dc3cc87a50f3e12b423d84790b32034c244864111b648ec9ab883106720f0c5e18845107e1e244f286031e3611629abd36514ee1e643cf84ad08f211ec46d923b0b32105c3d28023096201d41288477004212243c488a31e964d5c91b85f2a6af2f0c4f2d33d176a27949ab523b895a29dc2cc8479082e4e64320817b26ca128403b923b0bf620fc371832127b548ee25684790b3219040bd8a77004248ec2e353998da627f400e538b87864ea4170523b914648ea9b2ca77114221642568a7726ca11e42cc86c10f3e4e649c58640a73318149de5365895a1b0435e801d14ee11e42cc864102f6034c236847b28961e643cf86bb0f4a1a5c01184890f124e643848707280e12c403a825111420c6c0fe8f4b103a1f7c7bf8869145a268c9b29446a80f2284010923b0b8d4e6623c85990c821b0423d88310786501a53bc4ad08f2166453b863aa5371f3499651a3a5361c6a53bc4ad08f216640108a772346190420b9398a8672e142bb8b94a8471a5c5e0945117894ffe20a8b5aa347468c35f86d3276212b42cc8479082e4fc400e51a381a612b453b859908f2105c23d88db0c8200848d18f8103424ffc34b94059c2e1e24a025407914e1af422d831b003950161be94231efd4ffe2528023004211e42cc86411f0201c415f81a1082e468c24487890f2651dc00e92838f421e4c18d845b10124a0a9cbcb3b04622c8a53bca7707e6218453bc4ad0b3211e453b86bf082e1b4c00e9393a7624fc29c0c11713bd4d2e8f183ce9cff0a9ca394a77895a11e423d88db0b32105c3208a771cfe11e42cc864107864e5a73fce7f0f361e4c409817b00460084069878926960ce41e7938100ea128412892aca70301dc25882d7054e00748e886cd01b204049c0534b88f61664244934f09425164171935b2696229c9b08a1313a228246508a0b1a8a34f434b8fb3272620c4192941127fe501439394070eb950165788ab517922dc45c18bad1afa1f6432c8f2523914ffea198bb6a69f008c1298697091201dc16182e1054e007429a86cd0d7a4c8c7bf935b106a28445048d311b063284894886905ea4d3ca068a7117922dc45d687e513de24ea9a7c835141232844348a0b19ea2edc5c78f05280939fe0bd80d31cfe0f149c288131012008c2448789094a1e84a3b801d250709ac1864e7f9cfe4e128a1cb4322862d2a73fc4890f121d8c25284a328ee01dc00e82a7254129de256847908f6236c2cc864102f6105c0698e7f0f3629dc19c83ed08f60f3c94182f9269d4a0e0119283057529de73f84ad0b3211e420b864102f611ec53b879b01a64ffc1e18830a7ff008c129847b08ee4ffc03b852d28b21fcc40e82fb0f0d5166011801d04d24cda9ffc47b25060c549a782e0a50700749ed82d5079e086c99b4e7fa50612b423c85990c82105c23d88db14ee05ec34b87890f4e3dfc9ad93ff003a4ec418c8e7f103950a63e6932aa7ff1224a3b93db09420c7c03b53db8a9e157440e5283895a11e42cc8641082e29dc34b86bd003a12b423c847b11b61664320817b01a61e243d3831925064d3c1e7935b1efe518c296929ca69f0a9c182934f00ed4a0e3d383190f120f0c1e68f7f25060b8403b852d28c64d6a941c28908ad29de0bd859909121e243b184a50f26128c03b9477003a0a9c18a82e107864e9a46dc599082e29dca25801c895b236c70684ac93fb222477a44ad895a236c3cf8799270914a68a18b42895b236c25689fd0c7614a49c151719f0636ea4fec0d301aa4f4c4fe4fbd879a1f224fec8db0f3e03547fa8fbd22e1236e06980d528524f6c9e98697095a09843c4928311b6502c2948fbd0c8227fc4f983c507061f1c3ef87e9209627f29e9caf70c6e0af2941d42927fe03540698f2711b6502c29494589b9f373c98e8e6b259d3c9e19f8f2691b74ffc3d387a10ec61d7c9ed942927fe12b406a826101a61e2446d9283067e0adc79c8222a50729dc9e98697250618dc1e8834113b14a0e7de84170f864a0c4ff89f313fa1f7ca2653d38fd21b549e9943b13b1236e3af93db285212b406a826101a61e2446d945f0c6e0af434b892b278b0d041e089ff13fa3ecc9e287c4a8bf19041e287c891b712b43af8a7701aa1fa436a93d30f8a50ec04a88db12550af619f82bca7a71b541a0818300da4f4a9edc4ad0c7614a4a05945f285203542569289055e18f40c0863b0a0a4ffc0699483079e3d249d493daa907309c61d82df13b21d0c7c48f91003552063f4887ea8bf0354a1484ad25120abc3af87c50ec64f6ca1480d5095a0fbc9445429a8be50a4a404e07a67a20d45088a091426360c65089d122522ed44348c2f0f9a0bd43ec8853005a2ad45c98b711c0e2eb2a40d45f27fe4e12a31d37b1cff1f7c73f53f18fee22449f8545f8ebe518ca2f54778d9a1af4a3d546381aa12b4034545fa7fe12b406a93d7097651667de89d8a7ff4ffc3c994318f3650c2a27c341106151361c6904aa7ff12b406a82610f121e4c3cd8ff51f7a4f8c9ff5433906a3ecc5058a11209633d46c19129281a1074a02540da64e501e3e68f32a80b1f8c5348aad16862ea47b98bba9afb2f1c5db8b471afa2cba9ffc48907754f8e39f8068a66f15642ae8786a617099c00d47058556088a256c58d095a1e7c382515d86fe4572382c58d0e0a12b21ddc9ff13e6) (ReplayFast.packedGroup 6 0x39025fbcd211c812b0e27d89d8948f19b433880770f421e2452382bf0672093401b914b255a184c0c18e9722ae29be2b7843a857f229c15f840f0842108c5e08bc51f6620dc5048ca110d61f7c88f856f159d291e336867100ee164c5378339049a4f3495681831d2e031c523864294df164c336867100ee1e8453785ef19062b9c321818301a620c41e482be94df19b433880770642229c94e87110c023862258c5930c86060c15582a7009212fc1e140d585be0f4a069c7370e720112062c2610f3203140698a6701a90fee94782e08787166400e81810c8503561e180d50cea14c41fd84b081ab098406283c301a60fec53780d5286214c487e859908f2190c0d390bf0042061466d81cd02c612243c484b10b7617043358f7f0f3601549b88159251e50149968f8b0fae2fda537c3fb1fea29bc2c680c50c86060413083c30a620fec87e866b01a649dc2e08a770c8a12243c494310f36506c0118253253a0c8473f801d0fe2157c2b0881108b6078c9ad88351426274437c8ba9281a2eb2537c3fb27ba0f0a1fdc79304c10b662f78601141d0b065c0921b172109861e1853104c212c41fd929f08f21664062864300420f0c0d38185039a0984298807700461d8c3af80d305823dbc5ef8c03101a0b6422d42c18c86069c0c280990a6201dc160832105c24a3c75849ff8e26116a1fdc79f0ec6098406283c30a624f3c254859908ee190c0d3818100ee4f0453783fb10b6204440489ff254129be13083c30a624f3c06284a90b32190c0d3869500ee1e8406982bf914e0c8494e845b08ae07f41d34261818a034c5338261018a0f0c298879f270600847fa866b24ee19dc2c680d30c860afc5378185013602649d8880727e929de8e8833905ae4d2a537c8a306424a7422d845707463c6a15fc2610f3e3fd42c680c50c860f0c2988e73270649dc0698bdf1806512c3f5880d05b200740e682be84c3098406294429477501c5d444ad8fd22f7a130c3c30b761634062853104c212b487e85ee93ff0a9ca074261878619d4256866b24ee1634062864501a612243c4826108f211ec32187a713fe3dfc5e1935b106a28246508bb50f9a2eb45c986a31c0e35724ffc3211806374c16c945c84c312b41e1867524ee19dc29880d309121e2406a826128164a744ff8a3b07a20f3c0c182ab077528ee9d4833f068229dc04b8bc301263e8a4ffd29d055e3c9c1298840895b163425284ad01a92106190929d05c112b62568341274d20fe6478e3c857f116c4208454818b00941e1862b0a62034c3cf87a5270643f473984b10042008c2dd8677057e031436893ad106220fc7538342907f4ea453b42bf911220fa062c3c3004a1e7c29884b10cd619d493b86770b761e9406980c5057e3a9c9b842bf91464a747f492d4818b0f0c012879f0a6212c433592771ce64e0c31680d317be300c5378dd3101a0b6482286e2804b3d4c1e18531018a12c451d8ac313fe00949cc83c30a62031434a81b3035a01c40c580230c5e191406984890f121e843c98d3f057e4a0a69fc6cf05c60f4c69583d105f20c9422a837d074e04c45e0869726c2282c6a2941117864d845058cf510aa0b4c5048ca11422360c8948bc5209634fc3e987e117563c947204d3f956a2eb47928e6895870f0c29880c5147612c424487890f2651ea51dc0c5078614c4258802526ca0f0c37f86fd0a6219c403b8315103a1fcc35f878928460f0c33880251f024d92062cac3078619d42dd8025094a27fc23b80c526d228ea062c9ff078619d45618025094a19ac29880d31a7e129423d847700461a5c9c2879b26e24a3ca0281d30dc602742ae80c49587034c1e1862f24ee14c40128ac327320a9c6d9d29d07a52b0e1e18675004a129433589ff158634fe369939327bd2b0e012802101a60f0c317927722ae2b0c19c85310cd619d42e085bb094a27fc23d847700461a5c32284890f124c8c69f809903a6381c3cd929d1b65381e7bf8bc326b6381c67c4db380aa1e9c13481590f0e0e9c40484589a7f0f0c298929d078619d4069862f24ee455c19c8677004a12944ff85310f120f4c16a93850f364d3a4ffc02508f6008c1e1862d0a6212243c48bdf180629bca2587df26ca4e6400e89ff1a7e496403882d90d2a374c42d4d3f8daa1a5c32282af18224cc44349389145927fe01283c30c5a11eca258a6f003a300c93b82d505b2074c0698dd308b500961e1862f0c56191406984890f120354a0080251a7e4fcc6088675274e36cc1a08a0513fe3e0c9a34d3f8a6212a431794010c5649dc3358db322ae0d042568d3e9b670cfc15583d69a7f02549ef9170895b4e9c3c9833f13b100961e180d301aa5004130862d0c561914244878927a612b4416834124861f244ff8f8307060abc01292771a7d12b6317862b07ae4e9c15792771b650f0e256859908f20f0c31d5451a65a501e3e68baca6af4d5c5a553bd8c0a468a9ccc6cd0da200729b2c6bd0d8200729abcb75170e2ccc5dd8bb1004e2c6295dd2bb16d94cfe99f8baca4770f3c17c8456a1b72dc45978b93168e2e0c86d8b149f031d8c2518a77a53a39fc03b474b8636116a1e1c4ad08f20f0c53b85990042034c3a5483f8da61b5443b87f700391d2e3cf88a3107e12c4039874a93cb1f345ac483fa77a21143208f311f010f0e53b8e0d26ca))))) (q (q (q (ReplayFast.packedGroup 6 0x105485683e315da2ac45368bbf0fa60cbc2ce8bef119a37d27bad2771b993ac62128a670da61b544488eb09d8f0c6c1864e699cd24e92758cef5159d39fe36992289b9f1fd440e487390e6216268fd3431a3d1c161a091fa81633d4c058462b8b3218f431d817b09f601da1fbc183184e455c1e8864324ee323c0d9852b0d29034e1f78f390e0902c65e280b10e6a385c0a687a1018a034c31588e50302077c15e8dcf067234ac8ab83f69b9f077c51fc76b01ab287c06a824e8c57034c05887350f4203143c48e7f06721dac1268245147e240c1fbc3f723c64c7427f880b0a6618ac4184a3f8d2e1cd470b814d003a006451f840f106a28246508dcf02f60fdc6954e99872a4a9273fc7351c2e053453d869718061f143e487df0c6e39fc0ef919f057a4f141eb4e7f8d2e006c00c90a5289a2752069c0d31781239600c88e481a702c439a80c501a61dac12283391cfe24ac2cc859b012539fe39a8e17029a2b3a069c0b10e6a385c0a687a1018a1e240694e19881e1f7c76340d38e6a20d4069876a86b7323c94440d3943e1f143e487df1d8e103c56780d3030220bc1eb40d389fe287c567818101a618f41ad91ad0d29385e3f68e98991f19b49fc4c3b8c0248aa569d167049d291e57385f68e97007484691ae829b14143f587c281a7060406a924681632f1406987a1018a1e240a68ad301622f0231ac4210e9502c634b8a470b1a2bb45588a6d17862cb45b78b91106a282c5048a1319ea32844e88635175602c456146358b1a19aca3e86350b95291e1a286970752291c35e86c115da2ac45e18b6f177e2e045c89335159e15dc5058a0905c634846568cf5194228d490b886910da41640e388cd11da323c0988c3b1c6e21540cd80b501d1323e5c8857728c92b4e0a680d30f422f0406287890d2e2b4c2c68bc3106a282c5048a1315da2ac45368b2d16de2efc5a28b9119ea32844e8886910da0bd42078c8f17563dcc05881b70b86172c371861502aa153c2aa81530a664a7470b4c8f8b1a19ac2e185cb0c0e18d606c863516252b4e5e08835141628246568cf5194228d4434886d177e2f0c5b78b81168a2e4417a87e10aee416490b81c715a630ee3318c8e95a738dc42a80e707ca39020a6c0d30d2e1e8406287890d761b34368814d06722b4c5e092ef0d761a5c41a8a0b1412284c6988cf5194234d44e8886910da0bd461d87e117862cb45b78bab16263b2c81f8391009a438c6474c3b8d761a5ca308593156a29c45e48b71175a02c42e580fb10621cdc39c89fa95a71e2406287a101a61a5c35d86cd0da205341a283a91782291e41a8a0b142634c467a89d128c229b45e18b6f17022eac76585671f9e134e93f8854829b2f040a6859315da2ac45368bc3165a2dbc5df8b4517562b3c1c682e31076412c5058a09142633d465089d11ee621b405881c70b86172c2fe80d91a6e2c4a15fc3e510a902c6436886905ea191493b88550de60b0c058414d978220d45058a09142633d465089d110d221b4a3082f5168a05345588a6d17862e045d58f730ace42aa0a6c86d10d20bd4a308ab514e22f245b88b83175a196456940d3978a0afc0a6858d0f42031406984d3148e2b0c93b824d1c321daa561c5c30b96040430a44d397821e245e1858d106a282c5048a1319ea328451a89d115da2ac45368b2d177e2d149a18b9117560e3468f8869081e1f8c7b981c7236a176c32288270b86172c4de861502aa0f640a98e1681a7053406284d301a6291e19c858d003e060c61380fb148e19cc12691d081a716340698dcd0c76172c5738d3f0ed609341228ac30d1d034e19c858d0ce649dc8f1824d06d21dac2de80d289a72f040a6858d057e1e8406287891f664d845058d45168a0c9c73f8dcd184e134c61d4e7fa6c228246508bab1e4a2f0c5058cf5168a3da45df8a1313a2191493b900305861f4c758940889a7134c2fe80d906a208943b580d381a617c261dc78926c22f0c5058cf50b1a03141d387b71e36172c322927710aa0b0c1ec9409081e385a5f3d15724ed0d6e6e683d305be49da15fc14d0b1a03143358ccd184e170c2e586070f6e0ce470c8830829b1e843c482bf029a0d6c9a48bc4829b0afc3d08789029a0d6e5e28bc1106a284c4e88d35141232845088d13141633d4656834507522f0c5768ab114da2cb45b78bbf17022eac2b383871e4a215480187d324fe066c0cb85ab0b621be42bd857d09ba0514589914b044a09ec12d8be6829b2f145e08593057e1e84062878906b6309c31d863d15ce053469f8f74829b164c1e48c3b0bde17dc30b814d029e385a734c501012d0d6e7b78645106a282c67a8bc310aa0f641699409081e0d6c4168e6903060f421adcf6f1cfe0cfc1ad4f6f80ea432a73fc645106a282c67a8bc310aa0b4ca04840f07b20f440d3869500ea144c2079361141633d4322885507b20f3c50f83d103020b4c5048ca11cfe3ce48d58535168a2eac1f38f251d63106c7204e7fa6c2282c67a885505a6284c4e88a0919420aec1718b4517560f9c79290031c8139a639b8739012a3cda70cc7370e72276269fc0d30bed291e321852b23c6120e69583d506060aea15fca47184e1e843c48d3f1a2a15c42b7848302f601dc15f824d255934fe5238d3f28d62b9c2c9863d1c0f2b6c2fb4d3f8c0207f48d14c8f8faa) (ReplayFast.packedGroup 6 0x16845bf8835141633d431c8b43117e486433091b88c73168418f8071048e48cc3228e470726229c02e91ff06d6481408342a997861a5c1fb82a9018a4ccc31c8dcd1466374c064885e9ba737348fa831f00e201d4062818513b250bc0eb81cd0476202422e839f1f6a217a519c58d0c7614146e691f5063e01c403a91af0fda1efc42f8a33277d18e634b83f705524ccc3c486450c7220d45058cf5187b2d6c4d0c8bf1689250e5ab88bf168118e63228789048e20d45058cf51c8e39bc32280b10b42163418f8e470c721d0428388711ba6517432145a18b1a01d43358ccd23ea30f49ca925e85530fdc34b85a117861e24999883514122fd46508a0b12b633d47b791f500e20fec4d089d90b3618f431d8163217e05fc573928512860aa43e28725226e24e42fb936726d62b6452c8a850fae507a4d0c31f20b608ec3ef83d910aa2fbc9a843fb9ede47d4999831f00ea091c4d0859b0c7a05fc4a182a907f5268631c935124da12bc82d4639848e391c11d86388b431e245e189a11c2e0fdc9998789106a4a2418f80710d2e1e2430c8a0b1412284c69e8d4512b634d475492a50b3618f431d946902c642fc0bf93bf15ce4a1415487c50e4a17dc453913712724d9c2d083d91e0d168637382c328ea47fc112875d0a46168456c8b3b150a45ca952c69723ea229c4ec874320b6053440587ed0e3e07d400d4ea9a3ea0c7c038885507b208ec754859b0c7a18eca3490bf02fe2b9c00c9285055251d43e29137044a1c9449c85f726ce22fc59c8d8d167508ee11d82ad05c14a2634b9233848e0c7c03880750726229c9478e1923fe51d41b58943020d385e1fb93330f12191470b8bc31342191418f86970f12215445383d9106a282c5048ca124661d042838871029a512c22d81f5003948ce322831f246607d4389920526f63aa43f587ed003548ce656831f0c8a229c42a83d923fe1a5c22d845f081e0a244359475085e4dd43ef8d9709924dec38685f517222e045a28de7162548160fa8713250a4dea8ffc39f03fa117a754c9d3117e27ca70bc78913424ccc5e18247063e391c70b82e10e820aa40a68e190039385e123831f0d2e391c17082ad055218e42cd8e170c86141400c8e19914e07d402e4e17867a4a9231cc043008e0e4c14643f78d2e02c4999878926c23aa45dd83f70b1a4a2c41a8a0b19ea38643228c271b9a18ec9b489d687ef02c47548bbb26662ab434b9361018a1e2441a8a0b141233d465083f70c724cac99688550b260f6470c92891c2e0adc15a89d723fe060c34a84ff0c85385e70b87050d2a275c27f8af69c3301d415792048c7328246508a0b19ea2eec9b092830c72323c03b8c27251205ec70c89d68c734d841578639240a1914613863d28d2275c0c0934aa40b21541ec88410e0a08ec4eb43f797761a5c9b09347240a4cac99688550b260f649449233056e0ad44eb81830c8634341fb84ff036201da902c8a726913aa634b936126661e24754858d25160abc5e18835141633d49028645184e373431d89d926d30604282934aa40b01d442a83d910821c1411d89d89d531e247548835141634f46568cf516de2e045e18567092e21542d485b107b2036461b8225069648145a2526d940a19645004639905e20ac3e287c90fbe18e4435840f07ad47fe0d8817b0c86141457383f713e628145008a030126011493685f725810fde1a083f723fe006270bc17b03660f54382882d067e053470b8093159d4d863a08507029a385c1e15233867248cc1e784ff081e3a943e3534f82f6190a919c339246601da754c0c50d2e4ccc3c49283106a3aa4647807723ea309c944817b13b238664158e189d532e045b78bc3092e4a0c157831f18063aa461389d904762102754c2af180620d45058cad0c8a16a44118ea89c330adc15e8e190f894d2e3a18e1700353aa675482e10e0a089411d8d8d13f14d260629283268e478c03b81fb00b94a0e2b89282a68f0fd418f82af048e0b8299ac32712d536ae3a08daa9f13164c0c1834107ee34341eb86d1056a006271ac7431f1126661a083f68ad3018c604899917ca15a471a528ba4ee4a2a999c0b10f4d4cc6322927710aa0abc1ec8f48a35f37348fa91af10be50bc99950dd80324372991d0c1201d4b564c98568a55b4a7415a8f48a54b03241b442f1a3c60ce41e883cf02f64a7a173d08310d60b9c1788278a54303149414a298e8228a294fc2af00ed4a0e27f92478cda14ca90cc3e724311bee16b86fa89a7196476583b509a5490e3318a8b10a948ae3e68af8a437284c1fc51fb8ae201da8d7c0fb10bd3e061be8f811f39406e1c48b0281633d4c0584f8181fa0daa5e9c58d17a52f666a28bd891d334c41ef88e89b5f0e0c59c4a8587062cea058cbc504c22a147c087350ed60934058824524b2141c80d8daf13b146ae0bc863c950b02c47c087a10f122a148d58bcca15722f44cc90aaa3572d245af832907be1cd420a91ab11d12f665ec8c5aa3572cc41bf937891d3257451683b111d221aa542c0b11f021e841308789150914ee29d84e6a2cf0f7c19483b0a1970e341c88b02950b4d845048ca116b61cd45f787df150942ae27284e70a3615aa7c0cbc5178602c43d0878917823e0441a4f8b870e2c7a7c0cd3116b62efc197841522122824650832f165a0e1c5fa8a0b12b6)) (q (ReplayFast.packedGroup 6 0x2529bcc30b26e310a456753338ffe303a991c1d103b6057a944c393047a0daa92fc42708523e927e3c4ff285d3ac65c38b971bce2d2a702c8831c09054e0a98bc089231fdc213887a82a712440a94999885a024c4a1c59b1331124675880b083ff1cd40a641538162497c36986d50d7e054c4418c8b1862304433c82dd0ae64c8c40e41538162497c35f84910daa1b4c34b82610f124a240a98bc3106a282c67a894326e22b3c600831b10aa0f6422d845727e20e542b9807303fd250e41a8a1313a2282c67a8c011285054e5e1858d0d7e1b3c36a86d30d2e20d45058a1319ea27440a98ac3266649dc339832107fe15cc1708fc71039054e2c693711286191442f85c30c2a05540a980ff081b117422c83210819250e42a8943252615849f85371884e2b3a92fc0b124be299a9b4c63d0e3e4d8e0e681a1277d4d2e0e69394a667093493b8ac2a4bf02c49448429084e497a98ec52b0c854a4e85283df24a94a2644880b0a3f3373442f81d727293ed656f876a9c030d04317495191064a22248cbc1176a4ccc0588891263a47e42488f53177e1afc448878912a2191468a880b10e912467a980b109224ccc448931d23f22efc3d387890276159c4a844919ea64ccc3c480b1112220d45058a09263a47e499e849125261f345b08e01170d124667a8cad15e22ad45388b8317262f245d6932928f22d743eb85770922430477887d9066a3ed2999d33317694d263e68fa4a66702c44488e0517861f348fc8bbea6630e345214be7803600744eb462f8c5e2f9a994d33f179125463e68b8716ea125c4a853238fee2b3a98ec5930d9e494c73f8a670fee1d2c36792c583b6075c52386429c0315dc70052a583f61c7a950c39f08b94a1671a8094a507163431e93950b9547e605887e90f4e4a0c4488323103a47e494292890da615ca8fcc07300ea47e2942c7e911224a12944c7e910e94a1635f887491b71d0428388da92871bc44a152839c1e02c292fce7f159d494e3678874a3f347e403b4a298b3228a2919c42d26fe007400c8a04a40b048c02251f989fe494a8d7c88f10e946ae44f90d6a3530c0410c826ea2e72fbc5a949c18306025a333c0631382199a3ddc3830f75454e15b8222a08b02ec0755015903a23743e34fcf87122c6a7dacdf5066f3f6c19b8c04816302c45e24fab867e0f52754c1df20893a2e18183d09c8f0ca449c4e2187de4a746478f6a9c2f0c6c3f69178995713dc2994c3d803a454a519c7ed1f5527be94e842108b5230e69e8d45195626d2408c01f020d14f61c9824705190b06461944e81633d4c058428996ae0ca45a041ef8152029437c40b183de02c49c241ef97821e246c3828903de50fa144c7891b0e2f0c29e82c103de4ccc3c4886910da1f7c2078835141633d4998826113de16341918811051218541cf929d08aa054c42f49ef90d21f7c436840f19ea4cc471a8f8913b21d0428391f500de4e62408c4ff24b614cc3e383c51022517229ec2c103de4ccc3c48d870cd60984178886910da1f7c20782890646229c94e845b0e2e4e1a160cbc10f5207bc058878905822bb45368b6f176a2e045e18b45106a282c5088a0919ea360c65087d9243221a443682f50fae37d44f787e50a8a14f426f44d3869216b2160cbc3058207bc05893330f12134c5768ab114da2dbc5c08b5b106a282c5048a1319ea32844e887d910d221b420782f5083228cc2b38bab23922152269c3450f1229a45748aad16da2dfc41a8a0b1412284c6988cf519422744436840f14662ea47e784d294670bc41fb48e98fb24c8a347c66320290fde1918393114e4a3c22b42f18ae24a82160cbc326664d1c0f780b10f120fdc5b78b81092e20d45048ca110d221b43ef840f1c6a0bc4039931d018a1d0494189d90ace3e2416043f7868a1e245348ae9155a2dfc41a8a0b1412284c6988cf519422744436840f05e2144c062928309a62ea20f7c1ef17810aa62d885a901ce3882144c58d0b8507be0588bb526c60aa40628697051207bc5e142898b1a49dc7ba863b09fe1a3c42f41ef8f1220d41fb82a9141633d40f78289187a2eac31cc65917010a266e980c50d2e4a0c64780770c722d6c4ec8743168a0ca420a88e883df0aa41fb8697266607bc1448a330b3618f431d8179235128ce6e9869717561a8c5198ae324da164c2d0863d0c76075c0e684ff251e3502519ca0b19ea374c42a83d913b208f419d839306c516863a1814d0b42006a144d33307ee0aa45058cf51ba61a5c3228a3310aa0cf41ec8e1709fe01dc0d882892741385e19e859b0c860324a16428985120d92565c2251595374e0118741258928ce5058cf50c8a215499983d913b208f419d93a1067608f499441ef818a1a5c9418c8f00ee07bc31cc59b235507be34b8c8f23ea031494180770c7227640f7880910161c6438f81f90c2507be3a1814d067608f4a1d81ef2346184c07e8e8a8c73323c2c9863d034a06841fd45a18fda50ea1fdc8a700b90aa606283f70f521a5c05893330f120b0c18f82a914d22ba45dd8b590b422ea499686a7106a282c5048cf5194243041fd8639168622fc32e91b88c732d645568ae914d201d416192ef00a618e4322865d235e4c8c7524639848e391c11d9475072647e21fdc0b116b22eec99583fb117e2d0a2d0cb5915d229a416187a90f12) (ReplayFast.packedGroup 6 0x117c94782f110313c8e947845e8acf159c5e0408f995a023a770c8911e4639fc770939528d13c8e44888791cfe4e522b3c0150d2e3fc43928823104a49345d58b811722159c5e19485178a52246568ef115023c8c5da5489945650faa43c79f28593fc600a869717022e442bb9485178a2d6c7f8943ea90b1b4c36a946b159d520e3cf947f9146205aa3acff11e75513e1848876a3db229c18d87ed103138ce0fe860b23d9388ea278e230d821a5ca3a8b8117222d6c1ef93b11c662c4aa3dd42110dd4ec647081fd0746182c3d2805523d939f61d093b1213d388ea278e23249a2e445c08bab16b6208c34b8567178639f445f8a2116de268c51e8a81099e175aa3bc3a31091388e5c88b8116b62eac7119475a49a2f0a7e2c4271f8951ce6f38b1a9c4715dc711546b884e51aaa2fc019003a517aa35c88928d31fdc43b54638032007400d89f8a8bf006c502545985ba2072a27c0151781505e0298294a7e7039c32d85aaa783039c2d54f738fc63dca60ec32718390b662ca82d8a5731e4495c52a38dce02024cbc5792545226e44d89970d0a2162820c7f9111621d439d86c910ee077c8208a82876b3bb41da45699dda15a28e4ceed23914ec645393b0a677164c99d523ba7822382710c8a71c4131a60538c6885b3130c16c5179884248ea241c3390905034e19f80d29a6f1e4469b4771a11a1dc2385c70b22f1385e3858e169f033e047d9484180ea210253bc07514ed4dde2e09376a4c3008c93052698d9e49a2908c8a724214a164009284a70f1b2c9c3453d863a14f269fc82b1a7d3fee1948ffa90e321c48fa539383be505a97cc5cf25f1496e2c6925a8bab0e342ea4491912212429c6c73927254ace2ac938ca4930cec95951a5813a4922718c7331c61435e23c91a49c470ca432c8e23117d06e60dc816e9c1b02dc1514745890a1d12608d3f31779005600a889521ae005444a8a291c1a19e4608885b05ba510e4108a1d0ae55016483816e9e6b3cd45bc4015945200546649443002a5014962c88d10ea21e473f87f72589510e5148c7ca77f3e641495225914a33ba716c5831c5939561228d88802b28a463f801488db14c43b240159452186489b80150dce23842368b6114f22be45c38b9716962c641c081171caa2f44a108fd1183a253c1ed83dd195a379ca2385210ccd11b65c88b5b145223842368bc5226e2e045a28b1307be105460ec0e507023072236c8e1114a44dc23693870922212473f801b00324a4c00e837d244a4b048d88a05277e27e200ac0151785395645188791cfe497a00ad137002a1d1c514944316b62e046008bab17222f143518e54a89b253c4555443914621e424888491cfe10a41be83a32526007491292c1003600648d8926d00262812a1ac60b2861401e39a87650ece4f3c8035431874a213aa17c22506d550b639a87650ece4f3c126824524b1508e39a87670eca4f3c9bcd44b15be1f227e9c1ad03c1005600a8bc291c322943058fd2802b4de451488e106fa2e041cb83a10746332489b941f16b22e3c5a18b1116da045c1ef8014a83f2e445a28b2d162650645b748e191c22d6aa0cc577281f0e2c85b53b186460a4c14a821124e63d5422f48e1a6f228a4450884f0bfe4ec43058053281a2cb45c08bb516de2f143c78415092e2382a06c32305260a54108826f06120c1c40f871708b94ec6450846d198e39fc24893b0a80322344245379a802222462188791cfe4de2962c593258a1d2aa05cfd1166d502616f8076820f03240d18106a803228ca005407892e4412a00d401280b0e5c1d093f6a80328a442453f98a5e208279fcf3f02ad28a60a9924d14514fce5a68b77166a009c58d5105a20a16a29efc4cb0abd4efe08b8014a697164c31e863b15ce4c928edc30704dd3ac67588b18a2bb51245de4dd3848a476a641c49716ed2f9e00c8be69453054c3cf87a500aa4efc6638b5b165a2f14514934b1ba64d0c48c8035287e10541978b13145a0e1472e8efc94532f0c0a993bf198e2d6c3d28a2922ba320c48c515d96b62d141ef832902a61e7c5da8b6f1702125c3d28b2d172224648ae93c1162528a60a9879f176a2dbc5c08497277e331c5e287a5165a2d6c3c48a291142320c20a93c111c32d6c1978b9116260e1408b88e11df928a65e193bf02a61e943cf8a291702054c5b78bab198e2f143cf8bb5092e4d0c5c88a81286a267a01ac101073a182401a4dd38bf6374a4c8c99b13214f0645087a500aa0e8c0fe860b02be1c848f681db28fd35860fe860b02be47b40ed84589597125c6b08325127227744cf8c59159616b26b0c49706ca0d8c06c82251ac1499e1088046a2034404592508b9aee2c926e9c593278217c2514c593072e1b7c5148ae70c8618ec7b782511ba6496402480c9260528a62c986df211617dc9928a2924ce18f4a2984ff1ede1a540d98abaa7bb1634335860527a703142e153bd804204a29a5c58d0cd6333430293bd2696171a9e2c41516a1320e2ff859319064f062f78ae724cd4efe0a9879f27094ec62148fa324bd4eb616d82df08b535c66b88e36a7134e2443d53a98ae24a3a9d2c37f1691499e31d92670c85456608d80df22b14e56213842911c94e4e121876a8a03155c28541858136008428081850c854e2633591f8a70f224c8e2526b8ab649aa9bfd43b2832))) (q (q (ReplayFast.packedGroup 6 0x154c3be401580de019c35f8ed50029052e45087a52869019e03780670d76005435d85930bfe17c48ba88a1108e212c6008ae70f3e1e9464786430962305c0a587210ade2054900938b10610bc61a08d6880cf01bc41980671c462d1470b82f080cf01bc03383391e960fb41cb83651da62764029810707aa1bec3d28f9293b323844ec87a500a9019e0378067084610847aa847b00aa446c7194f5580de22843cf9015159d32ae2b786bd103e0c8421f8c8f0e3d019e037806701324ec4655847b1c6738cc5c04d9b9b362ed2719d41f176932ae18d806f11421e7c6e189ef1eaa211a033c06f23a62284033900708f601545e1911b1cfa38cc757856f0aae1fac655880d018a491c94e845706fa4b2486d4cab80de474c0339007114211ec02a911b1cfa38cc757856f1955436e86d8bb6a00f01bc450879f11c2014c7c99007100e40562b786bd195728744508321191e1c7c227884880cf01bc8e9806708f6015480a911b1cfa250c0958f151d5e15bc45093f5018a323c38f81fb195601da88dd23b0d8227ca80ac06f00ce11ec8e988a111c239f44a1812b1e2a369c7574e7d8d7a1b04757447b91421e9473e943500a5019e03788a10f3e23840298f93102e15c494e881908f60c8450f8067049d11ee3cf847a9f2722841d0940d213d3e2617d88189dcb2e5c5c38bbb16ea2d2c599941916313abe8d890dd17ce4b04a31945f28324292719c09b0d9e201a6b0c703104118ae647862a99a3309c15882a70c56025223dceef0ece11ec2544313862627ba4f9c3a31c65276645283a31ac1225e39a941290e70c9c75746cf8d9e06044a182bd01251b3e04c809b28d1159e44b887280df159c03786cf258912062128878878b041c1b4430386362062160c8a30742427c19187a50c06206402993be80df0b047a9938519d201bc76993f68583159c03780150da21b342c982c1114633a44b693f7072e1b7c5678303105a0cf44f9809486073fc451b87ed0636025407b8f93202a0c0c22e42c180de33a4a43879f200d009ea318c3d28be43748d890a5004e2f9a037c56719d23d3403784810d2e228c4b686d10b263e2416081290d9a2f0c88d826b13b24e64210831b19a20c3440c83c5231a3b944f743c58842164c1e283c1079a115c320884515ce17ca1e2c2a70b260b0441883c51b5a21148bc4cd188421f7c1828cd107b24dcc1e9511b867e006c418842106360ac410e830d079e1f7c1ec8cd19efe33444344f898ace1204451896d0da21b342c980690f3e3b4c42488470bce042c4ec93990e6e108418d87652076207c251830513de3c6c6d9410b8682060c00c80d7090a06bc0854d0d8f9a291e5388ab515e2302a500ca69155a2ba460544819e9a01bc9c28567114625b49a585930f3e21242408439084610849fc874b0d2a36549a749f9809201142fb49f38a0e512a037cf4d0ace164c523806f13e627e24edd1710c06276a4fccdf913b127ce36886cd1f12108400c49db940a27544fc89d71402276c9ab89f2948f159c2c98d0d1bf2291a686c5931a19291e2b38a4709fe446c9b08048948f159c2c98a47269552265a5832716962c64a14c38111094e8e21082b507a5398625487648903159c2c980691ede250c9c881290bee01242408e60a723026c04c818101260f0c15d852b1b6534367c4818308461084686874a948f1a540bd8643148e141c0224e8b8f4a0e92668ccd122d501a639c8068890b3a2c1ea406f8e82141c9cc87ed00dd1206242848122354d5e1938026a6532e1c58c935716962eec5998b75264b209ca07516b90aa50a4994511b8b264c943214df9867e37e2694cb150f9a2c4260bc5930bde17c45738c16874b0e9469450ef8c86446c31e501984921db27f5c04d01ca292a730c4770ec9305e56d86429803164c2f78ae70c75159e2b38b908e8b398443546699fd621522b3c8330ace43bc33483391e960fb460084250e8a1bec1e74c018cd20e5c419856706720fb41b280d91ea6228c5c08bab178a2f0c60093431c6e305c656840f139a45ac22c4669914620cc2b3866928d639fca428ace8cd343bc7a9938521de3d4c3d48ab115da2e045d58b45176a2f146008577064e3bc44a789ad139a28ac33490031c3e3c946ae836d203143be76990ee982f1964351886d182e38da919c50527461902877d24d1066159c3cf88a321de1094919946b2912500473f8879290a0e8c34b8fa5187a46c432c8c1ea1df49349c88b81175615dc3a38bc30cb229b45588aed168a2f145df9343064e263470f8f050fc21f8c7b988c91442268c4b5905d183243ba816d02d108d4e463cf873503fe401c451879f064640ec410474591120e6a1e2c2bb078a4e4432087451061524608e9058a2a71cd419c824522a5523e1268766806f0ce48f1803706ca093407e8076a91b1dac0628766a917455c15d548993fa222473f90a5290b1b542168878a46727f44448e7f2466517c36a8878a907196c942c1e70de52666216899880db4a141a0818300d926660c082bd01321b544cc94698a0e0f0a942c801056a4a143a085070f9548ce2159232a85b2254439520f90d21f7c71a4ff18e82483a70bc0150d7a0e5c45286bf0f3e213ca1687070e06385c18d845d0616207a70bc80729050bc692680150d821af41cb88a5159e4e1418d87ed1c2e) (ReplayFast.packedGroup 6 0xbf4a0d91f90ce64b122d0ce031cfa26f42608beb00da16345b78b4516b62ed43c58835141633d445f864517e647d4567941b0b41380e4de84c112a201b45e148dd8b1a190c7ba88dd2695380631d8fc70c790b060a982c0999b519c1db42f99fea12ac3e3852d05f1300681d881a95871f1c16a881a8b431684561809485f30be440d4ac38b1a39a442f49bd937a224c2c684c10cd618ec666806d1cfa054c2488ac31c021fd49a6936326d24a0c2b8880f02ea10a403b845b07fe3002700c8930b1a19ac31d938910f632ac76d4d958c0e440a561c89309010c7e18f82470529299e2b08e02937b26f4533806d098228a4339927711220c84a214a679cfa26f43399277098201b4212815311220c8443d87f51f9926f6260806d0b1a18ec31e8ae714ce01b473e8153137a1634260863d0c762fac448931b15864ddc76d945b1b2a171c21c8323087e18546c4c05502ad2b0e2c684c10c7a39f45618c0103ae4a0a600c8911c0a163431e887b0fea4d8c941885f0b8605d43db815508192fae2608e9c94cf30042fb85fd15b526f62c684c10c76027476d809925061fdc215887e902704041b544c180da39f40a986d50da62b3c160c7f711220c0a121cb4507be2f0a0bfc2431b1101b603687ef1122494a0a6c17f21dd01b616087f90e7601b4260930710e205342638af30efa2784183879b03ae1f147ba82ad04d1130616087f90e7618dc18642c19dae13043c982c08983381436986d50982490431bc89123290b063998d7f094a48ea036c2c10e761fe4036830d181e4c1c2168a82861b1b4c36a8a8285830b04186842514cd18b63e68ad6862b1cf45f5801c861b0b043c9858d0da61b54260863724ee19d4316830d273e10ac7008094861b1fbc39e9393202a0a9c18a830d018a1dd424346378daa1b4c26082c10f26322c31b939f11223bd231bcc8b0d7e0b043cd87930fde39f49c990151a02204c062858d15861cf43c48831064a3bcc31b847d0f0e0c041e9935b07b23ecc6be89bd228a2d2a779c73d090e19043ba83cd061939a68f785c2984f1ccc2528069263a20c2160c58d1de60d6c3f7887f085a49e4160934f0c76309c734534fa4f2163493b93e3012e060c321854b0aa61e14134934b863e206a160c73d05814c761a080469cd3019c39f8e689c5307c47144ef38da61b543f788911de54b6e3c5878d16414b267998350a58b15cc40d525784ca4baa920d015273d48ee36986d51b7535ee39988310f2a4f8c1a08d7aa39709943c24ef39de649e21fac33923a20fd416b83d4a31b22247ff4fe38e663f8a88dc7ef188535ee6bd8046a02b1b4c36a801c97ff08045ff43438042008c1a18db4a00f03d42e44bd38c120e745e980c510993e4e7fa87c69cff1b4c6ac4e7d9cfa223473f8f3fa8d6179e56787990bcd39f644686d5238936f63fe91ca9b77131c2584afb8ece1d9412780750951276e3fe87ca830b190c31d81a703091b3e08586cf11125212367c10b002a1e6444489fd1cfe179e3f792788983008c00d84c7100a2bea1adc42b24810b0640184c10ef9042e00a835b05821cf439f873b021606040ef8db0821700543cc82c110560d6c36788a319d231fc42488470746276c30786cd0bce042a4edc7330e7e1cf441589db1b751b3e00a879905821ccc1ad86bb1142211c3058ce918fe3e4c73e42c1802a0b041ad86c10da21b3a6d8c09901260d0462246cf91461e648178d4e858300541ad87991d2e228c36786e305e2164c16042f19b7a006a160c0150f32228c1ad8e9709621b3c37185e512f20b04261894318fe36c417889da8d9f3a5c7c9801b0d9d3a0e74188689dab2a3c60b42f188660bc274bc5590aba1df26d8c6e3258612c2622d48b07ad1b3e36093650032011a2b3c2ff05f61dfa219c301060a1dfa1adc01508660d6c2b3873b0e661cfc39e882b188a1b3c80a435b886600541ad8c458f3222844e0c7f11b4d1c1624b8b671bce2c1a315cb8928e62e621adc433002a1e64450835b0c56008c19f8dbd0036060487785931092131c3c1821907aa10c41eb462b802a10cc1ad88a10f32311436780471daa18ac336929d06421c1400e84231b2e3c52382c8a10f320c546d8870d108d0d6e3cc87e71c1648bc1ad862b0b26131a219c015285a10cc415873f0e76446c0c18c270d9e190c7b7809d09ee1c12367c1831d2e309a219c0150f321b3c4e0801f00460cfc803809b0fe236048d0877d04c6084410c92b700aa04bc7a588a3103e10fc21c8433109e0f5479f860ea2e31f9c71a49c1802a1e6462290070fe2019c3be864309822702803c6cf002a1e6421189428e0b1a5415d81b30e093a5e98e8e96988b16642cd8046928712c44f08c450efd1b3e00a8799285a250c80385931c2e36049f186cea00f50b44a180150f32446c80387f10efa1534a3f511b8e7a1cfc399901595ae4e6c5015007a85a250c00a879911461b3c19f8dbd003606041e888490746111492b46cf914650b44a180150f321b3c02385991daa3dbc9c8801d1f270c6c7aac7f31031011e02380490f053b5631d863d030212c423e804897d713045f54e3390e62c3a711c01d003627e270bc73d0e7e27e26b4c3271685305e5c48b77169a2cd458d940f17791b3e4a186cf212a007400d804913b34b6c54344b18f063e643be40678aae)) (q (ReplayFast.packedGroup 6 0x38c2d5518187b21bba5e9c89917a5265e39991811f75261e413838f069d1f6e0d585c6893b2b840368afc817333d465685790dde16a4169819b0a4637d445d806311e625cc4f687db017203a41a393e3130e26d205cc00d017212723edccad0af216a429189b1092e122c3ed93e301d202e405b89b50f62265a9f1ccad0b52148c60c926918094efe2c58ee90b92129c34853b18d3a21a25e9c58b0c123f745e992ef23d214c4348539f9f76130c39987951c2608441418afaa733181487c529190a23cbc8269290a7270f647415391853e0ec26eacdd513594e2e4dc8a21145a188431183b526413e5e7cb8bd0a7132e345cb864b1715011e41585990b36011c1318d78a70b1cf49c2534186764d0256bd39b15ad4e1623b9182a7032e342bb8b7ca6ff1a8c6ae8c81137d2a3e547806d1e154dde2b388189e173c2c8fc8b78a6e72e745d293718f9a2e829b4caab17154d8e37285ad26c32dd424b8bbaa69f09147e04f0ba3f23c2a9a6c79918fd4d2e4d087f10da54cce36385ff0be14c8642a8519263b064493f5305a50a498a950d43700ed44be2fd858b225e313a942c09b03ba35bc3435283912a4132063c58b0b920414063802122b7313ca3785f2a00f18242c890069b3b167c304915b1b3949e63269284a4eb3d5c5d28bb10c8e2e1a935c383064e1e2c8e74987a2f6261a934d15106561f6c92ac72f1369494e3ce88489e432d8c5a98b57166e3c84582524188fa48fe033850aa477077436e4487905a20bc24346e3910e10a422c46dd8dba01b4371453d8a7a01da8fcc5790aee2e2a8fac89100b946be94792f500ed02b61c7832d015943be2a8855d0e413f76081839d0c1249d40b04ccf8806333a7e3c123257a4b743c346a18be2049453544b984be247c49188ad0116160435084b90bad339e10f8ce69e3b14ac03b4ee18e6620c274dc2590f0939fe54786a5173132ae0de8fdc990737f4589449f895a127a54bcb8919062ef24cccfc717091afe54b8818858305bc151406da3ea01b435f8999058239fc51487f5195621ea160d1af05823a6a75bcb0510e62cda74dc06d270e2b3a711c7d30faa23524fdc01d0032006c4fd4da3900a21d264ec73326092666447806c861b07c4950424384321f12036c24300da005418689991d6d2fce23e84c6933322241214871830243ba121c30d048621c44cc926b1d81268639987930ef926664388243084a1fd478e495193422f0a438c243061a164c1608a6b17e62544a4081db133221c46d184c91939368e5f9830d0582090c2c98a6b08524c1a652c26308e52546186895117e70c3412182c10b2629ac74d859303b6075c2608c9c94d7006471142439dc2090c6528da314d62fcc415933297e714143ff806d17e63dbc9284091812222128f7c16f040a0eda6d1c2c123de4dc46d151ef9dc2090c160830d260e21c48f784c71c1547be39d87f90f36131c3e28af31de708641344ee1884a368e186948104853296121830d12a1090e77091af172246bc18691f51452368c16091f917864e145df824310722eac5ad868d070e2d146528b2c8487282c5048a13195a33d45d58a3513a2346c32c81ef14fe215432c857716b6090c8f78ca51de547e60368b80994b0c8c6528e5504dd47d6212830d1d3547be197883924fa282c504872d0e5e33d45fa8a3510aa430435283e10fa6406a836c38320d9406e46a8df51162406c08d9140a36730144588df512160a6c1ed816f076d46be1868ed6a28b1cfc51b51038f162dd216bc2d70575439e125839906c541b6193927c94ff010401e8a7f1541416e06c906d0b61406e4e48c050236150a80ac73325f5380e9608019003a006c92a8be7214a15dc70189fa9f9b125c8764fc796e6125c5dc4bed96fa2fb45d44fa38e6648fa779c38716593a763b38e7d849201da352c6a523651b563928a628da71e5439984b0861b1b5436982c1159e0b0436986d50036405400c80490eee2bcc6d18fa50fde0c343998fa29cdf19642bb8a0b1412284c6988cad146a27447658e37137e416486a86f10de614e473742c180da0b0400a888d23290b0631b82c09cdf06ec0998e449cd32dbc3c58bb49c13382458b4e0586e609649f74e038e4e391a700d3b50ec92fae19088189587050c562415188b6054422b49bda50220da46ec3831689130626086428e972b348738ac88b432e5c58c8b4b071e4e02290c3832035146e124828e8983154c23e90ee8487090c5ad44ad8a42146c37841ff8e7e1dfa0c2cbc90e4e2eea036ce7d1dc213044de806d0fd246ba036c4c1137a01b473e87e902a62fac2d0874b030a1cd40ff8ec5291e25bc3b387c5095a3dd49bf8ade8e97163404d88dd24ee19cc82d857310360b5416e82db180639bc04941858b422fac4de87e90982381493b8e6920b6163404e8505030a025c3e38e7b01f62b7c99045a197d601b473e8153137a1fa42608e9d0b423c744388ac309921d2c0ed8c9c95871fa42c68bf30a0a49dc934854d15851d2e4de84c10fd23c74036858d1c061d2a46ed1f51c0116864de87e900da39f40a98beb1d3a168404d84c112a22d145ad8243176a313459688dd03ae21fa74ec73503fe40ec3b387c510362b7c18c8a1e9cd32fac0368e7d02a626f426087e91c0a19cc2b98891102d38162c691f528364a0a701c58d10e2) (q (ReplayFast.packedGroup 6 0x118a872d2dd098a00241f6842302fa34aa86ec69d16f942965b5869d16ed42365de8ba90d3a2e7283cc423079d1ff63fd87fd001141be2118008a073166c2cc8092a003185c2f84edf83be3b7a64fd001107128162bf8a04812b1e6c64f4093812602527d0c90f03d5025e1c98fa1251e4a8204ac097012a0022819c5cd0b96162c30a5029952e4ce27eccfd906461f9c3cd881b0e7647cc3e145278fce1cec40d85270f85405e0ba86409fb3229c7d24fc58ae2205a7d2c7e71f0f1e6c7884eafa53a108c22d4ca981ca08c41bf8327110a32a45274e758746180c4274e038f3251da6d6c60b0b8935865c286511745352e3f987f10011184e309871c99fb1cec3f888911f0e3102670c73b226532be3938b1520822c4a630cb0b164a2d9c5bc940f171d30f644991948bc3208c020803d0bc12f9e3ef903895af1a7479288e523912b3e44786c510f517466508bf51e7617447e84a8799c23f42541c21104d129ae5fd8c811bc128163568c6117f5280e4cd8de093f708ac0059163069a066c7ec49f992d2286a4ebc78b1069274e32588232051271e01e803f13bd239643482f510d91dc61cf8cfc8bcf4e1c4458fc500121b2480b447f8e6a0eee42c87650a62352a024c497160d00766bc847f0f05006e4468fc5206600668e3802680130eec967806d1f96006c00e801900922b3c2f3803921ba009c47287ef28c626843c889d71076282c6568d450ee2280c44189c7214a216400486451dc628124e3c8831ce91dc64e38acf0e761f9c54143bb87763e943b88acf0fce271e00c801b003a2b3c01c804913f6271c8c187932735271e4fd8acf003a006c00c873327351dc600c801b003a0eec7d28acf00922a0c9808ad685e70d441a6819b05a60bca1ddc3bb0072437401388e50032007400d917d214a40345048ca110d21a5c50b8c3d0d461a749608a6b138d0eee00c801d003645f45678039004e01243bb87df0f0a1e243b8879328c6275c1dd84971b9628123b8c7df0032007400d8acf00921cec54344ad895a16a22f3c03921ba009c1c388e486971cd483c40b1995a41bc4da404384563efc4da4039803a006c00c80390086274c78f89d704e2179c61e8be7259e009c472917d1f4a43945048ca10696518a021c02711ca179c61e8be7259e006400e801b007243945048ca10726010c3bb8bef082a3cec6bb87df19c61a5c96089c70ee202c46574039804e23948528383214a27e400e80190036179c61e8be7259e00e401388e51072282465089c710d21a5c35192c114d7164c53549f98036007400c80490eee1f7c4b38ace8073179c61e802711ca2f9c967883914122fd4650801d0036006401c86190d3a338c3708869081e0bd4193859d1e76274c4fc91b1073e358450183f3013d358634e8a1313a228246508a0b19ea192c7b48d3fa006343e72286f293f3009c47288391412328434e88690fbe28d474f89f89997191c2bc8cb497cf2b3c4f9c32311221e6c68745e7959e229c19185e72582006c00e8019009242343bb879b1b5a27644158d6114d526de34288628bcf179c3cd8ace8bcf179c96787770036007400c8049159e1fbc3c245e78036007400c80490eee2b3c2f389c723563e944db89d58f2e1ccc3c149b78036007400c80490eee275c93687818f361e024b3c79b0f09179e356857f004e239400d801d003201244db896700721ddc8728a0b1412328451a8d2117f621a46f081c70fbe0bd43c28be50f2e27544eb40278bce1ddc00e801b0032010c0858027214a4d34567410b8f4a332a013c01b003a006402480271c06042c7e58d3f13e62f9c9a58ace93e7518c00d801d003228142bc8327068a01240218747092e3abc4f98c3d0c8e44143938acf13f63e0e3cc8e0a9a7f518c00d801d0032380c502802702163f2c2bc90dd068a010c8468d3f13ae503c8d883a30c064db269fc01b003a0064024879f15f6332469f4f539cb2277a701c019003600740248acf26961e6470589d713f6372c9a44027a1ba0dfc1938345259e228c00d801d0032274c20a80271f063fa496091b11156045c4a789551a8a266c6f089c71ea63e94949834f01b24e649e540278036007400c8a0521ba0dfc193834511460124567934b0f32382c4eb884904620e8c8d88027110a380c4a04f838bf63e0a69fc6e11a7d009e86e90a52362006c00e8019140a0394024908d0eee4d2c3cc89d728c636b465c85ff104e009a7c1c58b1f0507e607f81f902b14c3e33f85c6a4db1f344fd4dad9b5a1e0a872c839159e0df400e801b0032010c3bb8387261d275608d836f21c918b62c0872d13690d2e00d801d00322754316878b106a282c67a8cad1a7a1b9c00c801b003a2814936849710aa38442d883d901b230dc112834b262642924fcd2c10ee22b3a316cacf0032006c00e80490eee50d42c589f90d2e21a43ef862d0f0d50d600c801d003601243bb92c11c3e1f7c3c2879b28c6437470f8d5d05ea1a8ca1a8a1313a228446c18d310032006c00e89b712ce00e479287d9286f40fc765893b218a23e44e45435906a1e2ca31530fa61e2752a16c5c90a623ba2964d2c91775507e0d98692a83314b4298871ea81b181c85953f5971219645e852eda6c242c45d24045824a048c17880449c2f1df441592ed1c2d3d562b38f54a7df17b40ee84b0a7c7) (ReplayFast.packedGroup 6 0x4a62cb8595105640842f182570f3e1d9c9338783168a164c2c5812904ae228c2ca882b0f3e1d9c112884906fa40842f1859724ce1e0c16e92750aea2e0458983271969305e5d98b89174e332c58d4a3399d224624fccb29281e2ea24eccb51160a2d3c58f940f16b1095e2c5812905ba33a49948575199e305c2c99275295e095c5668a91149a2c0c5a08b3b16722d0c34e89191dc64b044d194832715095e2c98ce90b1652bc09482dd265215d46678c1724ea276412b837f163e33ac59449d98b2633a42c594af02520b749948575199e305c81085e324ea165c2ca931d105e20ac51987991b02382c4ec87830846086479c83d707b2058c83b869d22d627e43115077961e2dac59493491751408667488a30b1615d44238d4f0f3e28ca7c8cde50b5201245884257a652095c1ef90b7160928ce44a8b8084af44dc8cc8919213619a2094cccf0b16164c2cb8595263a20bc2ba85ff19922294425837d07420b743cc879f182e41dc09484c9089e1b1c00490dd226e3e44112825700ea1424519933d1052252c5ad8c5b16893e4689b8009263a20bc2ba882b1f22408499e896b16b6257420a8deb04b22d14111829722cd113e16e88a5199217fc2c585930b2e17d491b81cf23461c842b88815283e365a094c59701361b0c2b781290bea1c842ad844f103941de58c8b8720ee2dd286ec2b108420f5c93883cea0ef2d2c599940f177541a636b9228a0434c7415992989e7f1ffc4008008999f333c36c86d71e7d332e1938cca999f223443c8429084e48a40044be9841213ca475cb13173e2eac4758b44880f13bc94b42dd880e0b743cc8dcb1701101e50b840688d341a45804407999e101c16e879920ee49345f493d91f5e11a25f4d4a105ba1e943cc9077199e22565da90dd16dd1c46388921c901b1a0c65f4407999e0b74a35880d001230d420386970f3241dc234c4691689203616e87a51e9a167c83b924d294222549538429270e20343f48be92042333c64581d3226e1914a58845d220a0df41d194af280e0122810d24d05ba1e64a5088950e4a4cf442c87e920421f0a86ecb45165a503c58950779b960b743cc924d1fc13fde86e8b7a9fc32e7c2bc8b8098c32e742bc8b7e8e0b15fc5cf44699b96285c44a8ff705ba1e64a5887051e9a3f8423487a518c13f869ff8bc498ef4f145c44c6197020c9c7788327135a2bb45d58b2d14fe0dfc5c8837306ea29b45b78bc50d4a01442eb825d04b6046c63b44699e9a52c416e894f1a5e25544cd8d45195a1e643d28895142e21645298b81175619141ec8aed16b62cb460c8a7f27e63f842d48ff906fe11a485c4705864e493416e8799294222542038dcb1e9a3c2c382894f165e285c3f48cc714a621dc95386dd0aaa10149284b2fa67a26d2382c407249a372c78582dd0f321e947a6946b064e52c4a508705081e10a400485350fea30d48ce854f0aaa4f549288c6106fe2e045978b2698c33c2c1938b9106e60dd45d5811d17020c9c99e882912722d6c4a5899f177e40c47f087d11c8209745964705880e49346e58f0b05ba1e643d294a1112a2fa443b90770aba1b7440687e903a6322c99e845d0c8a24e41d1899f18c22e043828e3ca9630b743cc94a11769501e59794b116824264a038b38965f2cbc5948b210e4e501e3239406a96332a41188ccb16d552be5ce8b69164e2cfc5868ca916f552b66308b3ca16f2cdc5a88b59163e42dc5a754ab8136026440354a9963e1e3c5a740d781ae024a83bd07728be2fa275bceb716a1426684c8b429d3712cc74d421d8f0a1df410e8268a94f15e488254a580121b743fb8c42a947069c8d6821f87a2087c15d4c11976630445c45127a24e2e7216ec89510b2216c0d98847294601dc16e88210e1a510aa51c8951092110c9fc54a1912a1e7ca5088490886216aa50c79f112a208442388590e1a4fe4a214f8986123e22a4fc88d1a7552760fe88a708bd526e38493f0a9330c6c213845c8897206c2258816a92f2cbc3e68b2aa43b487434254698fbe48d290ec405243901260248b0892bf0ceca3446278772257c313549582ce0eca7eacb3d1faa1a8c0368b4c9cb3045c1c28dff1cb23f42a37c5ff28dd524e2618c9ca91710543a2548783be1b72a42c739049d51fe19d833d012508e6101823881ef03dc049545f8d92517aa3bc259285151ce2ae86dca8df222c423546986720cf492c84790125519e39a9004a8c71e741d2434b8a620d2aa2fc6cb0011257e4ce895e86830d04049545b80461cfc6bc54358c0a318a076c143028a02d40765429a34238043c1480b9016202439181d30e314fbe3f587ed001140be3ca902f12f14f2e98e8ee0a7370ce41ea4deb865e37aa9ccc82b26db1f142ab87c89e5b1fec79653498d9e2df45cd8579281d4c762cb859501254c4e43a88771dea4c060ef8008a5db175c2ee869915554b7629885c8a59f03fc0d985c682bb18241ce810102b945de3049176a58315e44e789cd134633d44d892ed1dc631d490b86ef0c462ba498e4d5b9ab621e41fe92bf8db2002207cc0f901254a9694e83d0a5430c9ca144a158af21b942d4921701c6037450a4fab856e3eaa949c8a7254949b639e84c3238f17bc36191b18be64fbc2f751aba4ba4afa8cac7670eca09342538076a267040c34085c689633a5c2584463905e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x244c09b93c4a99b20e45048ca111ca21b4a65c41d298f4fec5db87d9148d4fee3ea87cd14014886453856f27f61af488f84f7244151462e786a328a1530e4539247223e488603b8c8f25252b2ea63949715960e1c9ad4d9b8d6e4882565d4cb298e530c1be88a3269a25b495d933d1b3600d4797801526e619449a680151e16533419784b507da2b2c5da54cd9e16441424b8bb4a997531ca4b837f0a5153264518ffea98f2ccca63837f1695531e599838726b653169a68bc2a987530c59983851631530ea4b83851a515306453928f08b2115c0fd94bf864201daa5ed45f10f552ee19783870e2952de69d8b6117762f2444887ef00da4dcc92f832f296e52e644887ef102e153c76b54b78f361e64599935b070e1c542bf8b970dae21d269dc8910fde34eaa5ac7ef0f263f044488fa31f122a0aa59c69d202152c6a5881d5003d52c606681d5030d52a62fc84c50bdd528624b878b104630bc118823304563f6c4658df50a4a147c2d884e901ca013aa48c1bf03d5520e3cb8152a8db2cdc25a8b5f226e51b267bc83519ee4862a3bc383064e16727afc32707060f9c7af8cfaa8c7338435f8aeaa81f1e6c1918f111036229c8f953ff83fa229c3b85165914e46f26bfc75322c912d66bf84b4a73f228c8174d7f96b631f63cc83a318f912d658284b5169d27669cf8ea0896b12d45a88b5b0f3231fc59b80e511460b745b089d9134a26a4612894b1afe2d643e68b5d0fce3c4458f838b149d35fe5ad879918fe2cdc25a8b510e66503c3b349d9896a2d444ec8b5b0b6239942448d7f16b112d667f8b5b28c61ccc3ca8b61287a2c149ff8b37114633a46a78fff209a44dc5a79429163e18141be8b5327ca013412c8b571496277c07089551336274474f8b5500da2d8c25a86a3207d518e9ff8b61287a2c145ad8b590f32228c6748849209a2d3ca548b1f219a0df489b804d27ca34e412c8ce126a950f64518fe8a7ff4d345ad4bff8dbe024a4eccb5b13b22d445ff8f218c0a17125ffc9d916a22d6c5ab82dd269a2d84325865f0cba2d5403693ff17fe17ec25a4bff9d9a2d6a25ac2dd16c22d6c3cc860919d212d45ae8e0b287a338225acb05169e2c7c0268b3707024f945a9913716b629445688a9513ca50a412c8f21149612cc25a87d501b62ffc8c153ff85ba2d849ff8b5aa89f182491c543d89660964790524d8422093a4ecc59f13b21b9c323924d26a127665ad934d13b147de3ca91f6a83f044406e83578b5a0d5c0a04d478c16351a4eccb5b0f322d5c4ec8cc916a542de0fd90be93b3276430588a5166e2c1407285770b9e167c89b8117166e0e045a78b5b1a0a2c7c85b804d0e6651dc52549d98aee2cdc2cf8b5b11c22294427897907422762a07c2252541318e3cf8c62a8131cdc0495407a25e1722926d24d16a94ffe3998b590e764d529ecc22b118645429ebcca11e494f562a382e913914f4e6e18cbf1f82218c1248684a793198c0718c929be719842918df2a78b06fc0f4538b8d5206fc37940b9995a02e4372538585a646da9acc32d01be0d42461c823104e230a9a4d45f10f14ca6491825ea63307140e593c8a61f07d438f507f865e22c445688c920fe4e42380d30f0cfe03fc08491ab02fe03d237fc6070b8e042407a43138cfa497437f870106254af626785a8996b32d4a27826ca2eb03ec41842f98fda0be28acc02327093e9e19391588b2b16547d3444f889e45d2023c593008d36c60be8db09e2b1b0478a526da63a50f28b0d03927ad42ce19d9160825f163409745998b2a49b218ac59906293a4e74983408b231fe445441098b1e42ca07dc58f0211024e07d809282ef05dc049417182e2024a0bec17d012503c6078809281eb03d404940f381e6024a0c1c1830125032e06580928213164404940c98192024a059c0b3012500860108108830f00840c3412b804204aa00fc01f030d4ace5848b0d0dde2c6294ccb19166634dc5ba52978d5e524294acba517621a645cb5271868224aa933d489170d23ae4758b80a44f19440194fa79f4e17ba068c0d10255458612282229003222c43c88771002517a54dca9b1b6a024a803d31917013f769fa8bb29aeb29646ba8d1a82f305e404940f79caa03dc1b24e6f8aee34826f9c5771be620e21a0c33f06811c563c6922688170d442d6840b00d50e765048e6f1942239219ec197033e1bca0aec64b0d3215fc5058a09142634c467a8a3513a23b2c42a86a520861bcc1f08ff2825f03fc33b85c6806b04041ce860900aa3f74743815d039e401c38a812f006a0cf4253916128120d9a38ac58b0e2a2302803c15d073a182474381cf200e4bbc097524582d2302a91bc10d1bc148762c693d2a42b021404387e49a1f1a8c4cf8cad1346328469089cd1d963c144728d0e97a7109422c412382464af238ac39d0c0647a45e987151d0d35966b2834c932f008c26189969287077c4a1519d8f3e213286ec381161d426e39e863b082e4acc12acd4b0f09053612a8075288504162c6814d0c864d6408250778f3a027413292450f0a1cf4a3184c68b37427c23d860e829b166c010809b0299368e2618abe9ab321e46ac8da3204310b40044f398e660eea440c88119953a361ea84850575332e94a8858996b0c1c1364c4b8f3e3a322cbc6c510e9095e4d8921480634c7462585e30061) (ReplayFast.packedGroup 6 0x4aec69486591bae396c4a48c6119763e422f1c733292e0b7456587250b9e40249a68f211b5a14a47978d2925760ca41ef8e5b0bc540262e788a31ffe0e5c3cc89190fde52e495394a49edb38ac72fce5f1aed110e45187991902352c1818817103202742a68439088630ac3c24c8190a234ec7bf8f8f022e2b2c3cc8c7f0a52026c2118c810046516c39f84c704b21df44ef87df1cba28b470f4c8181321e641348db10e7a460c3bf84b30fbe3e7c6408e1e9b4f3db469483a31b4d3db62f58a3b1e5e214495d879918fe35a4630932b0a522edc3ea8a69155a03941c08de5133e26a46568ca1129627341a783df096a34ec3678f7f15ae4dca630c9eb18c117ae5da87990bd5369ea648bb4980f194405c49eb80da24ee00a934d0d9e33a448c84b489ab424c5db87d515d229a4556857f0c9613544e689cb19ea26c442a86230c42064485a87b11c4622c4198893889ab192c54990630afe1bcc37884d5106a282c69889b11276188c483815d2011113e190925c8473113c42889c50bd64d6c95d85710ac2229c5db87d315d229a478888191596525c02a830f06421e4403b883b031628447118d8312e208e47978f6d0d020134694860703f207746ca4239976e1f543e98ae914d2062c46c89eb1c46246c7c792bb10a22b2ca4b87911076282451a8bf5194228446898df5141601542b881f5036e229c5568577047234a42f6852924d2301c5ac8d3b1efe01441939187298d301e6a283df065218b4603834e8bdb0e5494780fd2326116211cd4970f2221445658bb70faa17b40268def16b209f42f18238938b229c6a58da7060517b61c48f8f10a234ec7bf8577176e1f4c3ea8ae914d22ab441c93c9141237d46508a351cde366ca6388cd1ef917ae22788e1286a34a4797934d0a523e3c428847b0bc612d469d86cf1efe489c9b945e3a92e21445658f8f0aee2edc3e987d515d229a45568e4f07be0ca49b98dd7002601b44a089450cc63dfc6048d2121524422227c8a710a241dc22784c506064aec2f185eb0bd217b4423935a8bdb229c22784c5060607d483b92bb0bc617ac2f487210ae2214438e81251a5227047bf85ed0712497441c8321141220647578ca10fbe51222f5c85113823dfc95d84c3098a173c37385f1266618042fc935b0bd634a24e0c429258d17ae1c48f2f036e2edc3ea8ae914d22ab441c8a0b141234c4656904719422fd44388b5928920cbc20a91091e76151c7b283e31389178e0fa81b7114e2edc3e987d515d229a455688510b164c742f185930bd62a9c79787210e3a4dcc7bf85710c8a1a4c0c581a71bea0784466840f10d628ac82380b8889f41dc2e78851089e4d6c86381ab24aa17d495d8601138234a292ad0c71056360498e82f10b9e214483b844f26b606ac09285ed2575431e4289077089e4d6c2fb85ef257618042fc85eca0ef229c36186c7060527061c490c68bdb34a41c485ed20ee2704863c59317b6411ca389496a0ef229c0ee86c30605270645389c11e5e0c0c0e78edf20ee286419188b308b614a46b483d91ee10c0e6a58303001117b656d8d290712131426185eb0bda41dc6a580090636206440d88a723e615cc41c852f141618fc8235077821a0e2442881db258e3dfc41c8a0b1412411c5fa88711fa22d62823cf2f195a2edc3ea8ae914d22ab4428937318c2194450a8ced8662495266dc23d0129048e5ed85f30bde049409184b097b720ac5ed931c931f14bc2b943a5a63a1e6c694804509862ba45348aad10a20df41d2935b282a51fc07981f101ae056c0eb944103b205f42fe860126e649d49638b591e5e02e47bf908d1fc9233e428837d0f36352c00482f104ca354c18c9077051e20b440c935b282a03cc123836507da10dca0e40458986131402240319a521e2401881251a96368c3c28263240900c6694837d10a21e24018935b119e3dfc44887ef1e2100c601886030be5233e694837d0f12505419188cf114e527446fd3a91041233e43288cf0d2e423402385f6919f0c8c69488cf10da21a479d840f0fbe2d6470b878510360fb42a782651c520022467cd2919da4cac51d8f2f15d229a45568851145628c405c89d126e61bc466d85611a96206a24fcbb70fa61f545748a69155a28eca288139053a197c4348df51e0a233214eca3b145a34c44eb8a690272197ca288a3113a251845db8e23119e1f5451e90930cb2127c4288835176a2ab43c48a2b13d2260472e864b0a4a04dc56582710646327c098804f053a06dc6a5881b0ac21bdc27081bd037612cc2ed8785104e13ce12c837a853b1f5445d891300c6263c6fa9093119a07a437b90c709aa531c2eb88231c5a0a742794139826e514451d88df145a28ac5188a3d1a6233d44e8883513ae2154a30903f0de21bcc26a8a6905a60cf42ef88bb0272411a46fc851026e2b2ca288a3b10da239443487df11be532c81f86f1236a1584a638ecb1a6220d43c494cd8646206aa65ca3b28a221a446f886d11ca214409b8acb139e27344d18d3119ea275c42a8bb7299643047b48a8b16b214a409d935d193d532e3e994ca91bf1f848018bb711be273a09bd451147620e45048a131a6232844e88ecb207e04dc80194cc826f514441c852514262744a308a09194221a451a8a111b06197ca6687e11a9a12dc5388bb70bbe1f643c588bb214e)) (q (ReplayFast.packedGroup 6 0x20cc8c9809b03022fc42948d7d07ce0f64a6383d11856317441683410f0e28ec23e93650785020e04387890f36214456592bb026e20dc50989d1141228d49b982d9001213540418f7f0fde22449638d3b297a1b649b78a3b1f1e3bb40ae408389aa04dc16c8009036e21449b987890f36525c56592bb106e28246508a111b06282c4d88d451066464c472904b1e764dbc23894c700fa020c02f854511f21f846948a71176e1f6426f88d51e5e4d742948d7d064e27ec4298fbf229911c602b865519f60644312862308e215043d684f5156a424226ac13705b200240db885126e6021c3c4879b292e2b2c95d8837142634d45048bf5194228446898a0b1a8a464c34b92c71efe1a743588a3b114e07d408c94c71ebe19542948cfb07b2065c0cd8459072a431a08cd18708360cbc435936f0fc6046216cc85126e6021c16c8a3b09aa1a5c34e92c71efd135616c8a3b10a21e243cd8acb257620dc50989d126e6192c0f78535010e282451a8ca11a623b2c2878f7f258e34ec36b936f1f1e057672184d502ba1f34538450fa3263c9470c42d98fe214d44289373010e1e243cd8acb257604dc41b8a091942282c4d89193114e52f47bf82d911ca21b420e94c70caa33ec0c886250c4613ac2bf91d51f1d0b662b7809b10a24dcc34b86ad1f1e0b648ea850f0a56411c38c42758af204fe24b8e50810f1e243cd8851159604dc41b8a091942103c0438d3b08463dfc6a5800910da1a5c13a87cd027e423489388a70ade0b648ea881d0a1e10fc295871e827f1e243cd8851159604dc41b8a0b1a8a021c69d8f7f0846002429a8275141232846a5840f10da08248c9886b0fc64fec7af85290f9a1a5c5098d3517ea32b406282e914764cb432f84c50b2633ec2fb81970336043409f83751a5237a49ae8f2e85d315bc9108553298509d63c4879b292e21445658137106e282465080871a763dfc2118d4b0012103c436820910d62fd45088d1315e2046492a420990a23c143598f251f1e4dcc51d84c5244104665db92bb230e097417382e9104e0c9c13e82250eb614a402683ed1a520e549ae836b0ee63cba043c40f0f121e6ca4b8851159604dc41b8a0917ea3284505895b26de0cbc2eb8ab515e2021c7d6825d02324a1c7bf4119976e1f64207919310a201b42149373001214d452383e32929021e5db87d914e24dbc2078851232606dc217806d26e620dc0b48087065e282c504895b13622fd41d983b91f5a0dd442983e3041204640e486250c4611c413a45d790a24dbc197840f2326175c7bf806d08524dcc0048535106e282c50485e112b626c45fa816906ea0ecc1dc81c910a61ed431245e18f9a2ba45348aad0faa0cbc5058a0912b641445fa8fad04ba096c9fd8fe707c60eca2ebc32f081e219441b842f141234c40db8ca117ea4424696918707c64fea09bc8510f362b2c3c4919305c604dc2078421084e3dfc41b8a091a6232845fa8d2d26de0cbc2ce94c700ae0f8c88492548a1734b443691930d52531c02b90c113ca495209bc8510a1604dc7bf450b86361fcc95d88510f362b2c3c4806d11224b1c69d93f126e61a5c2b0850b159e1c242b88f8f08b615fc1ec928f107614a489b8a0b142228244da8d4512b6344c51a85e1236e45541039411069e1d2c84985d70bb62edc5ac80b5096e047483f450b9476192c81a8836826f0c6c04c809d10a21e6c5658789106e28246508bf5026e3e3c3aa8f25083a51dc51d886d0a52229ca1386970d6615c416c9373251e142c2c9845b24ca1c5c38981fb26751d5609b8f8f10a21e6c5658789106e282c6a28cf51a620b8c95d949723261d5451d8c5d298e3d7c765865f218214a434e8cfb26e60f642c9936f24cb0ce469583cf10620ac439e8182a4ab2ad49434c5d906e284c4e88a09194228446c18d3100fa020c3538c5d209650dc3f087d9176d1d5609b8f8f10a21e6c5658789106e284c69a8a0b1a8a0c6c17180992576525c8c988a7284e15c43aa94c703163d7c03b852907fe530422d839503c61c2438b87131a52499402687db028a038c7974755a84e15c445388510f362b2c3c4883714123284432831b0132027495d94971a5a495420a88670d2e1ac416c93730a16164c3aa89ef0e2618ea3aad35522b904de428879b15961e2441b8a0919420c6c17192bb292e464c09b8f05284e15c43aa94c70d6a49564538837141232845088d8306363cec82588f90fc234a45ae81fd13dd1d5609b88a7106e284c69a8a0b1a8a062c7af80770a520ffca60845b072a078c69481170ea9464e3eb87d3176d431e6cf8d289c332394a6348df9a9627843c2449f8f222cac41c9415093e0c8c70c88a711bd42d63e687d7156a2bc453888e916b9411e2fc86011e5e34a432885791c22125c82350098646206c9bd87891476192c34e88351412284c6988ca113a23b2c47286f3037e531a6e7c8911b9d3e4636886cd0011178e40c8a1d100d0bee17d8799276d0bee67483450dce3e4469485e305f64eda7c8c91918c30e8ca0045e399d20d14373891885f7222451d885100da4dcc29487990bc61fbc40b88190efa1dfc17d84b30a9a09640048c611f1e1a647a74c61a5ca27022f1c5e305ba246444494b71a01178e16e8acb292e178c2948f8f06520f7c63088891231318651d87250f32353c82686031e5e) (ReplayFast.packedGroup 6 0x4d6c3cc80af26e61b3c8268fff1f1e514422140af90a200c49ad8799015e273c4d18a3d22be3a7c948415d90a200c49ad80d3096a3c849a68f2f0d9e14a49b983270af20574694838101ca1b944cf89a91272252c44287510bd5057642880311b5a4d6a069c85100624d6c0098f7f082a034c51d815d1b5a34a20aec85100624d6c9a6852907be3c847978799183a33247c74137a69a14a2009c85100624d6c3cc8889102e004c51d813701a612d209bc8891ab2153c98940d390a200c49ad879905f631fc294401390a200c49ad8799111201b49b98f21269a51bc05c8f2f0a5244dc7c784b50ca20f7c6d68fff1a520df400940b9911e3bd4041d45f10e900c60ae8a3b10a202e43f78f7f0fbe034c04180312575020e0db919310a2282c504813719ea32849b98bef10d221ac9b786a7081e106c1e194c71ed214a2018c85101721fbc7bf80d30106275c41c8835282a127c1be8acb07123e3c01883a50ef6336a0aec85101721fbc7bf80d30106229c0fa815d04120c8c410857110720df41c1845f251e14a2104c8510106034c05c87ef1efe0574565883882bb07d445387df036e464c4288a0b141232b467a8ca117de21a4435936f0d2e106c08c871f10421914190885524ba323c79793730dca1ac40cd94c6823307d4453880f0ae23aba05cc0d3036e02640418851017228ec4538f11102e2064a4b8acb047215c419092bb0f9a1e2c03b8ab515e220dc5088a091a2632845fa81391efe0464943840f082a4dbc94e8173043e0f4a09cc6cb138102e6069808310a202e47bf806d112227049b98f11102e1a5c3258acb206d02e637380d310a2219405c93730272191432c8f2f0b1a057495d829d281e105a0aec099084606041e1863d0a523e440ae8f8e8273214405c937310ca1b9c0698083027220e45058a0919ea328442a820907b2108c0c083c307a214a41a0815d1b463e3a09cc0d30136020c4288acb0646206c8f985730a5e011c20b40b98dce034c04d808310a2192c09b883915960e241c183231a5214a440d85610ae64aec057852d0272275c4e68f8f155a29a457492ef01723cba09bc69d0c9628245098d311942274476590030a1d034e0418851138a28ec06993730c960a9c7bf81371f1e04e495d4137826e002429a8d4b0106271451d8851054e3dfc0699373232613146c087850e7e09a480485610a9e02bc70b89cf1a5234c46fe41379a96020c4e28a3b10a20a9c7bf813726de034c9b9869d0c960c6c40d8561015e273c698883907120e0c694852926ba4aec9608f2e854f2244a5c8302826f214404189c51476034c9b98d4b0d3a3cec51889d1202228ec4288acb0646206c2b080ae81a7214404189c51a9601b47bf80d326de04dc7c78da325760a74191940f10360a9c5168d31106a275c41c8c9f0712233c2628030854f21440368f7f25760a742c9936f082a352c436869704120e246948e17098a011400485730be2354c132852f213508269b7832f082a28ec41c8a0b141233d4104429d90a24dbc19784151476525c56583f91416282467a8ca104132fd48c3850a826f21447bf8a3b1aee0a7495d40d380da020c4e280d30842002429a8209026e3e3a104cd4b0b26021c7c884c51b02190c3c2873f0a96533413440d380da020c4e28d4b01a614a40ae8f8f0b26368c043834107a24a7422591f30a5e19020aec85107063dfc51d919328a23d6c45b8839141628245098d3119ea32845fa8a3527ae274476588e5138e3bb4a638f730a8a2edc7cf87d92189034e0368083138a352c19c83ed17e20f3c0bd80871f1e034c29a8137a57621447bf9451147604e414e865f0a1d034e00486dd06360a9c668881b0a5e01da043cd4b1b46060c39f8d8105e1020e42891930f121e6ca4b8acb026e20dc5058a11141233d46a28d1319422fd4043808300da03147bf811901a61a5c16c8af1176e11c46a58009062a14d410482e9298e495451d94511ebe42d47c78529098a0572238c2d9176e1f645388af101a621443c4879b292e2b2c95d88371422344c5048ca117ea020c0368f7f0232021c6c18a0b1a8a20cc8c981b724aa10549b783c30a5235f419383e70462531c8a783510d4e1ad402f84df01b228ec7c791bb1e5d0b66069869710a21e243cd9497159620dc5088d13141232845fa808300da3dfc08c808714163514698883323261f3416c81b708e2531c35386b50fc228ec7c7915d114e07d478a8e210786116409283a688e321440368f7f1ebe14a41e1936f082a0cbc1f19108878706045f842d981a61a5c42887890f36525c5658137106e28446898a0919422fd4041806d1efe046406280871416351467a91931a96002418a853504120ba4a638a3b265a3d7c86084c50a524dbc0aec3ed06720f4461592d90305034e42887890f36525c5658137106e28446898a0919422fd4041806d1efe04640628087141635146989193209621b479d841d26de05743ea87cd0fc228040c58f5f0a520fb419c8bf1079e060437d8009062a060c39f80d300ee15b427b92471d9628ea0aec851010601b47bf87890f36525c5658137106e2824650886d083a412c5088d1317ea046455a8af102ba002429a8db882bb020c428806d1efe1e243cd949715964aec09b88371412328479d936f10da107482587df1422344c5fa8119010e))) (q (q (ReplayFast.packedGroup 6 0x1b7431d4d178e560cd619a893899a3247411b4cc5904e0cac8b785a888cb22ec46a890d116211942d94caf9f2e21545e84c81a07206cc0d790170a0e035a63dc66b03021b046e64c2b832e066c0a24c1381ea1722608c0230e8628525ebc2df035e01da457d127162239345c746ed868220c216dcc8118f62f5c608834505b63b549cf8bc485b71bb416e8bd100261e7c1a28bd718222f143998e3128523f04108824f05b6228ca2146ed8dda1cd41a28c128ddb2cd463d8b1b07162ddc0268afd14fa2ef46d4823119fe2f44376892d129209fc13d8efb05cb0b943eb87d9115d1bb65bb8b3517ae31ec58d8da9195e30ac1c5804d176634d44c2899b09ce33143768d9d028533166088b99195e31ec7cf8b1a995f12cc7c18bc4993f12949384c7b9146380c5e24c5d820217aa60bc147225d304660888a312d9304616e8c5d19020d145eb832718222e2458d80e5166a0e147ee8bd118f61b3c60b8c8f844a3f045e24c7b98f612d2640cb4d072e228c7ff8bc498f70f7c33446878bf63b3410480c689eb162c2fd86870be6077427a4c5d8bf630ae7668bc497af2f5c7908bc497af22845eb8d4f17892f5e5e28b3516ee182c58d804d0bfe2a3c5cc8b890f324d345a68ed501ca0e2c39987650912045c1ab4bb781ea171a578c1f51d5d2b3e0eb801e942b1f143e485570a1127f64528d0293d747dc2d4435b813a026436e835a93cb37544df4801971a2e6c5a08801161d2706446902d2801265e0498364843f162c2fd8ee9043e172247cc82b263a1df43bf84c52615233e39e873f0125222e3568e5890eb442c6f048018afe0e041938e1a8f6b18148c447738f2a265a3aac3df10e514a62fd85ff19d23d5c037934d0a511d2e3f387c48daf3f645e246d387ca0b448aa45eb86ce093468b85c906ca1294a3f43678bd60d9a357c0eb0016383234dc6ab0d5e23222f3c73717ad102634484090bcd192639c94088bcf1a2412685e706d217ae4168bd728fd179e344824d0b821dac9c694088bc333141aa42bf8c960afa2b1c69b0c92158c37845d79dc21e4c50c83408b3709647964545a8be0a72294c9190d9e12d2287c58b0bfe43fa285d47f106113d693193bd0956172226ac73b27d110ee0d783d282d705ac631843a893f195446a44718616415a21dc47105ba10ec5e18801002511c60b585c4888707d4004443b884e10a4004945f02d615bc21d8ed085b3004c5dd416b88e24d3424f8443226e11c482082d9081e21942ff8605151e182c445806d09aa1c9427a913702d612d227ac8650bfe1814547860b00da2c345848b110092441432882dd1631135624f8471088612d416c840f10ca17fc3028a8f0c161fbc3cc918d0efe0df412c84d5162232bc6f544d585b211c424f8443226e410425a840f10ca17fc3028a8f0c16222c036816b90663414a57816b070a0e0458e416ba95a045c86d8c231c36253c4aa90990e4e1cb46568d4518f62dfc5748aad1656379c6a892a102d6193c035449f88e20b642ff888b0e661e542138d05074911c62ff8b9108860b6420785ff0c16222c238849f129e340c59684b5065e3bf476983fc893f11c42ff8443096a0b6420788650c0a2a3c305888b065e2dbc5c08b13136a179c5df862d0e5e127c6818b2c893f045c0368b9f14da2ac419786e7009a0e1461189551a6a266c0a18141209e065406e88ad122207aa238cbb50bfe1814305844311160b7425a8865151e01b45b78b81200e125c197910508e24cf44d68cc70d2e14da238cb81195a4c243228859200d110e16c842d0856002444582e9a8be48a216cc2e905b10ff61bf838516050c0e1d2809d01320c0a1d2d01f28510cf63288a148607380436942d985b2222c2ff86050c1612d40368b9f06062d1440082dd17860c56769801286072c4c5c082dd17860d14727838b165a340c2cd42fb961a03945bd42e9911627f49a442d991160ff49a442a7944228b47928f72853b408443c41158afe1abc08a85da8473197c67d421f8a6239ca01ad1770f4a00d2104c5fb1d4d02fe34c864b141628245098cf5146a274442a82d3017d06ee36b92be817f26c42bf85db067a1bcc0f789b50c4606ec05f8df5075a4b8a0aec6551ecd004e00993b6826f191467d40d3a4ba3652057c57f17c100c62b78dce803351ac834801880272144018935b0f3202bc45180131a52238409b89ea80272144018935b0f3231fc294832701a628b44a28ce91596525c0098f2f1d76369a009c85100624d6c7908a3b00261fbc7bf8d4b0f3231fc4518919209a12d47c794511901034e057885100261fbc7bf87df00624d6c3cc8bef10d212d436788a31e424134a288f8e815f214400987ef1efe352c0db87df00624d6c3cc919326e631fc4518529015e34a40698a21145a21a443591a70d62106c7c794c7209a486479740d390a200c49ad88a30f3228f40698f21209a28ec74f8f8e81a725144d1885100624d6c3cc8c7f0a520e041938f2f1b4e03943288579110a1d6c2d740af90a200c49ad879926e631fc29483271146004c3f78f7f0fbe238409b8e751e5e49d46d38f8f23f23bc451591a680272144018935b11462144009803126b61e6440b856101a612d40ae80af10a200c4701935a826f18246a740af90a23dfc018935b026e34a4428803126b633a451d88510062) (ReplayFast.packedGroup 6 0x5ac5cd814b1a8a214419492750cbe19742fd860927122c341c0913d111a340c59390b90c5a2e7c5d087950e664204663850f9d2e250a008c3df018a088c15c816b10a2412493a864b0bf618245548a65171a2c3c5b58bab0afe0ca44da8d450702316c10382250e4a0f7c89e8117044617ec3a3814b12b61e546d284a51af209644ef89551336150c08a913f20fe0042175ca8f13690ae667a8cad10a22e9c65786050bfe182c5c486510c55088e6a283df065203140dc82db1da20df41a780d918b60894643888d108e25e40b5806d0296256c67a885110aa0b44322852524ea1ba445d85cd0b8e24343af882f01f632d4111829707620edc0e180b702de326c5d541b987423122062c0c50b4a3c8445086050296256c6a283df0652427c7f481b918b60d3c11280d921f22cb452182f9173a0bac5568f07082a0ae48b342f98c0a318a175d051176a519c5df42b99a8a181484f88a11fd206e41a780b7031e089c06c8225190e01ac458851312661f4c88c82eb05de0dcc72e8a2d10de187c4da8725200a181487c88a11fd2449c28784f483730d141fe90e0818b16946a283df018a06e45d482b91d920dfc59487a522ee437215cc22504623c5459441b9818a228c5328aa90b4a256c6a283df0f3e45dc8268b6b161e2e347838415022e0e048b388ab18b6354489e820512aa089469a899b1e2a378489f8b291162013448581b9028503162d280c5044a3c5404040c5818a1e7c67a83df10aa191464d85a510ca35141948ec906a60df406c8cf305722e2c7d791771556387458642b990be129c3cf88a328860c8c04040c599ea0f7c42a85251ed2052c4ad832900261ea40628a692372105485640c599ea004c3d483df10aa14947b48c9b0b4a052c3ec80c514c2236445d893711e60ae411282311e2a2c9a15cc59f12b635141ef83291d921d5c1a940c599ea004c1ef88550c8a16946a283290752163446d8e3306a603642e58ee9018a12ac7fa82f9283601cc03a8d2924b6105c2ae922305723e4a719ccf507be215432285a50b1a1f643d485251ed2326c0a5895b065200b4115875111b222ec49b890d0546058c31e8697082a51d48b380c31c6538761c08e1c9c674464498c08502dd1d5e1c086ae8b4b351467a83df0eae00544988f2f1ebe16944518ba924260e8c7194f5f914633d449887470eae00541ef88511ebe1cec8b54f5f8eae005467a87990e8e24c41ef8851075245ac3f38f5e9e5f24c43ab801519ea0f7c42883a91e5e1d1c8b5873b0fce228c3cc8f5fa8c61f12797c3df002a35145bf87950e661d9c1128ec91ba30df4451921298af0e0407549318eae0054452893118ae2dfc6828dad8f2a1ccc664830298af24c43ab80151a8a0d143a3879911c211ec49acb091ba20e2c59149318eae00546a28f2f07be0ca41be83a10746316c1a78dd1044a03947098b108eaf33d449a87571a8a0f7c4988dad1ebe0df41d08c5b044a37447098c569ba30f7c194834f18b60d145218dd1272d3d7e3ab8f2f914a3ffa62bccf50dde2dfa4ddc3a318ad24c64528d451b5a2dec1ef8329161a0bec6eb834f164e0df492947579a8a33d43ab893116f62e7449a89bb0eaa2c324ddc79f11c124d64289275117d24c65c08cf507be1bba3abca6d17022ac45cf8fe10f9a1f5c3ec814b12b635141ef83291ff2454439487511fce0a8c39889308e971cec3a5414b82962b643ab8af51a8a24d44dd8c5a9e2b427c3d283a106461824a0b49bb844a01f403d807900b6015c02c8ce9159208c45748fc11c8124d64518fe907022b123abcd4507be0ca43ab80d913751d5e1c183df19ea1d5c5708c9b15ca351402d805700f601f402c8079126a28040a58ad90652316c3a889b50afe3c5456e475780b6015c03d807d00b201e449a8a0102962b646a28cf507be2154322885f09120e0c62d88390eae152249ac07d00f601e402d805700b2351449a8ae10706316c112948d0e66390249accf507be326c57289350afe2b740a58ad91a8a33d41ef83291376036478ad10721b124d619489b50e4a0e0c6a28c5b17b2089424487670f1220dc2a4ca111b0644a20a5ccf5117e351432c865115ca2b842a48af5126a0394562860b0296318c574414b9a8a052c564837f148524d62cf801500fa01ec03c805b00ae01641ef8329069e0d4c1be8755158a182c7448a0104622b243ce88e08a9335141ef83290a92168c4dd4549926a2b2419483df0ca220cc5708d45195a26d478a80df06a608943a88ae9290615243b64f15865226d403d807900ae256c78a890b126605bc1068ffa9e2b0ca44da80591a8a0f7c48d8eed07063b22776c751222d24d6328849d00f601e402b895b1a8a0f7c194838d082a0d3c8b38d2701be168c0b789b5121a24d4106490187160f7c89e8d5104e20d1448090b912223bb478a8e4915313c5603f803d0716284c69a81eb02853bb6373891919363b560368aa49d771e44272446788ce41f2728c31b114e07f4775845c9c4301b46f44e19a4ee18bc8ab8adb189d38366da80929c071e445bb4e0183060f526fec9ef001137a667482da9bab0e1c59a4db9a072458425d86409b531e4c0a94da7868e37a2662d00d141632b41c690710f1a08c43ec88c3198a3bc26cec79b02a535f6417920b2639356667a92189207240c0f04d29882e)) (q (ReplayFast.packedGroup 6 0x24dc373895b1a8a0d3c2d18665093e18740038a9d12020a8a106c19d19ea0b441ef88550a4a00b40a5895b1a8a0ca49988415071a349c1a786e923722f642d1820c86a71b9c0ce802d0296351467a83df06521e241a988550a4a0b443af9331082a0e343748837237234c4884475f80221d7c5448b01093e3674586449f833a33d416883df10aa1494016814b05d2127a3afc3df06523dc4476435380220d4c598879b17810d4e008819d04622ee43c98bc08593229c2b782c90dce234c0088ab90a6a026c0ce802d029633d41ef88550a4a0b441a98ba30caa403c3af8bc723724fbc118881d06462cc2469c7890a6a06740168011029633d41ef88550a4a0b441a988d30b3e23b45448b0d018a19548dc88d504620ba2476c19d19ea0b441ef88550a4a1e24016814b1a8a0ca41c78f63106e199420a8d9891a7067467a82d107be2154292802d02963514428832925660e3c7b88f63106e2a745bd900f1b310d4e6d4815311a6004a164c56f0136229c373819d044a004467a83df07520b2442a8645143a205c19087eb0aba155c2ad8013252623b43b68077094636141a9863f0b26488c06685f686a7067467a82d107be2154292802d02963514428832925660e3c7b88de3082a3d8c8eb8664859315bc45380111a8a0f7c1948b1705922e146eb835285930044164819c86a746f459842c98ade229c1128353166208c45dc82c911db15bc4538a1d0eda0c84253925d252601da1a9c56f22c90b262ae8816841b1874332419d9a8a0ca41ef835300563b240a5895b19ea2154292819d041a1d1c16488ed117646e448688f3155e0e3c4da87b307620edc0e180b7154e05ba557c14b19ea0f7c42a85251a8a0ca41a9802b041a1d1c0ce88ed23720b24021801112b62abc5e74bd992b60ca4557c9b5082a1ecc8b348ed9a8a0f7c764838300220ca44ad90ad008610545e742c99a8a0ca41ef835319ea21540ce8ec90296256c2d180bb11da0b2485683b7038618740b7890b11e2315a476c0bb0b460674292802b117623cc62b420d9a8a0ca41ef835319ea21540ce802b1d9208342d180bb18ae33d41ef88550a4a010c0a5895b065223b4479890711761f6416490ad177a0edc20c861d02dd08366a2832907be0d4c67a8855033a14940158ec90022052c4da820d071e036c55c917f1771083619480130f5235141ef83531d9200441a2820d282a2ee2553c6ef01d5083667a83df10aa0674292802b0296256c19487d922a222ec46c890d11e624dc35782a30ca20832498c6e70cc9187e39a948c841b33d490c83df10aa256c19485a301be26d40b781c322ce349c498820c85d333d41ef88550caa14940a5895b0652187c17449eda232459a174c2db136903160a58cf507be215432a80c51c45010e021806d0296351467a83df0652215429282e90f521f540098aaf17b2321c62d834f0dd2388c03189ed154e30346248aa50dde2a72624c329018a2dec2d180df215e26d2606c7d50a4a001c93480c50b462dea553c04305d21ea40098aaf17b22a9c4804bd9911e0d141be8fb306461e8401888190fee00242148ece920333d42cf87d507be1f3442a86450a4a1b9c0a58d450652321c62d834f0dd2199406c8e2320a2171c48d8607018a001c01d8a89120208da062c5250296256c1ef8329018a187c4da4aaf99ea0ba43d4801307be2154322804300da00446a28d61155e223c1be8381162e07f46ca949928bd2abe62d8475844a11d2062c72f0faa0312553caa701f52aae44787f7269102ae40b88190efe1df42b78567015609a2174c2e91556004a09cc13913892aae02182eb911e1fa4041c877084e020a174c043111e00446a283df068a0ba41128ec915560baa364c73518190bae1c18bc685d3010c44782eb0852109c174800885d7010c44788791f82010c44788651a8a0f7c19486c50d92517c3fb93f106361bf4381870908ba0df41a780d9155e1dac2e6872505d52abe036895b07be0ca486b8223177d2aae39a87e90f8a287c499c7a11e211d7e0088a751572052c4ad91671a4e0a7c0b392448eaf155486b876a88df1e8419182b90ed9010e021806d0022351467a83df10aa2abc7d4846f0706316c32ec2251f822e7a237c06d002233d41ef88551f52010c557885124ea0e0c1ef8cf51936299455488550caa167c292814b12b635141948c5b069e089416888d911aa24dc478861f136a1c9416d820717b21d9c244878916d620dc5088d83018a1abc151804d08de3f9a062c95b20a21ecc062461f8c3a3efc1028ffa88df11bc75d4043912201b43a3804300261fa44ad8877081e459c14b87c50e762e7a111c7c7052e39dc1d840c59fce0eda021c06d0e8e00440a58d4519ea0f7c19488550fb2326c00985251f52195453287e926622354594889114ca2aa46a28f110f120e0c77f91b700850046062801119ea004c4ad85a507be2154322822285b70b449658eec844705ac4448cc70fd221dc20781df22ce0a5c3e38f930aaa4764a5240c58b4a088c0628cf507be214416d8caf0f4a50d2111c0c51c4100460628d450446004403682db0c3e00543048b1b0702316c1128f148c3f004403680c50446412416d87a31a8a2144399861f0c122c6c1c091108c3f0b6c4fe8fdc8573129ca21401199ea22fc0088a61154a0f7c06282230572) (q (ReplayFast.packedGroup 6 0x39c413b475f906a28446898387210d168e43884c105e2060a237c46f159a168c57a86af871a016403e805b00f6015c03c8fc1140208c43c684468b47168c30fc2dd15f1168e02c807d00b601ec02b8079081a168c523461d8f32028c05288e11e422b1456c80e5028a23f4656814b0dca2b443678ae08b4701f403d807900b6015c70993fa88df11bc2c2d34d15e911be206846f15f23f04009446f8b4611bc06c805900fa016c03d805700f2028c0528585140237ec5098d35028a2b14201839506c5168e1be840306c5161639988391422360c3b5876709121e24894446f88de464457c446f881a016403e805b00f6015c03c8a470f9a11ba13ec38704f913a65728afd28c207bc351852915b9127e3c88ad488eb045c0a1446f9f822ba2206c74b081a1cec1388ce108663bca223c837192e421a206c4470f321032223c4470f322bd2223c4471422344c237444780b2016c03c807b00fa015c2239139140111be3c480a7014609f412c883b1422360c3c4873b014602a43f3878717f22b52223c79515aa1e242238af50e76028c054883b1422344c6c190871e8213a2223c795081b0e1c57a43b798e6139a1a9c86b10d2072c1a983b717ca2b848d38adc876f2a948d38aa086a71ad43588b8a85d31cd4a4742db800e0e3463242c9a8fe025a160ca390de50a8e0fa871327de4dea147c3952939083615783d4840b0e4c6a1416f9cc628220a6c3a111460c8c3d2810b07360a54108814c80ff309c7f140079a8a010c002800700222f3c59a9331177a323c0ce400780fe08341388043000a0674016814b12b633d41ef83291766326c42a82d10a4a22ec16d890d136a05bc003800b040a333203fc043000a00445e78345275e010c0028323033a089403f8bbd0f420a3c02982910f42229c19187671e223e2450e8fc122590a3e021800500fe2ef43d083df033a08946a28329069e2ddc06c88a706460834138802d0296256c65681fd073e4ffc50e828f081e27848b381db040a0b140ad82370c0e180448e8b89151e485c46c407f808600140ce822500222f3c1948b7706461e2c160807f16360e7c9ff828f081e096429f407f8652052c0088043033a0014106822b1a8a0f7c1a782a3016e08cc1608225179e2ddc3c5832304e22b04098805310760a44504825917ea277c089807e85470f7c1948043000a06744ad83b3081e4ffc15182c18f362f12151c225114e0c8c50e805305223c447cc82a3177a1d9c7e0873529550a8e3a386d700250836021800500222f3c6a28cf507be0d1442a93af0dd105be67a83df10aa06744ad91671a4e081430e8006818b3e8c00940c38cd6365205dc6070c0250ca03fc7d70b0900160088005157202ec0ce802d0296256c67a83df10aa0b44292807f082a459c10280c304e208c48dc87b3033a00b467a83df10aa1494168814b1bea010c1948345018a26d448c8fdb1261030e67a83df10aa14940ce82d1005a052c46a801115720ca416d82e9000e26d203fc01112b635141ef885106520d141d4818b0cbe064c3748baf07660df445381fd081e1032002cd4519ea0f7c42a800507061ba2002ccf507be2154292819d05a200b40a5895b065222ec46a88d9121a246c49b820d010209c416d89b5000a127c003800b040a0ec41db841902dd001e0ce8cf505a20f7c42a8525029600b446c893711aa246c45d890d12b60ca411b87cd0546030c0b78085038627b2002c00500fe001c554823719361f34160420d833a00b467a83df10aa1494168814b117624346fa80bb12b60ca41a286e7114e07f410682db0b4626d47d98771081e459c693820501861874332816f00fe3f6a05dccf507be0b241a9808104e202ec2238c9b1552127a223ccf507be214442a92750b3e02041388525033a0b44016814b12b635141948b0d17360e3c7b1913d1bc622ec46a84751412243448d87cd10f902ee164801106a602041918cf507be2154322819d044a32b430c8d9d01761d1c3b684890ebe1abc30f846f094a129c3b38fc100a61ce41488295261a111c137817906024f1a357c08104e233d41ef88550a4a0674168802d0296256c6a2832916fa2c243578f69071e44f46f18e231176282448d890d10fb328411b8f0923dd02ee30c835319ea0f7c1648855033a32b400987a901764cac3ad86af0ebf19646428b0e8d5f35141ef8b09071e44f423a40bb99ea0b2400987a90c320d4c040827107be2154292819d05a200b40a5895b1a8a0ca42cf8383069e1ba445d88d905b623cc49b89b50d5e02ec23accf507be2154292819d05a200b40a5895b1a8a0ca41c78f631176236433291b9121a24dc6f1822b054628240b78ca11e110d4e67a801105920f7c42a8525033a00b4021814b06522c5c7d48baf0c323da41a982db136a06740168cf507be215429282d1029622ec486801112b60d141d48f07018605bc0e093191c390d4e1a2827112310b260ce80110ebe0b24118847517710b26008875f162e0e043af8011162e35141ef8329227a3d8c1a982c9033a052c4ad8f07082a459c10282c516620c8c55c88a7044a3c4402982911f3206dc2c287d70fa62ee443e8bc68b0b00b445d88d505b6243445889b50b0a05ba3afc6e71a8a33d41ef8855041a0e0c37485a38652052c0ce802d19ea0f7c42a852505b626d42ba82d111b2) (ReplayFast.packedGroup 6 0x1c9c00e825900722b441979025136a12742bc8ad91b9648aa052c05900b601e403d807d00ae390401c883714122fd400e82590072029456890251f5a2bf420788911a0102960538ac90f360c8c2938e0b0fce1cec00e826304ca48bc94e8077014a2b9430e8add1b464b0c1a08177084607b40938902814b229c0fd881f1d5e168a023c047014e2b243d0801d0646229c0528afd00623c447cc84291555029602380a715921e8445380a715920c8c00e825900723c4450e88210fbe3e6408c8ad1065e522a043ccbf1ae5011e57280471122227457e8af9028a2b6430e8add014e2b243d0801d04b200e403e807b00f2016c05280570152016441c86eb1412284c34b869d17ea274457086f90c8a40945688dcd0302021c7204145807219640f78838808f2b940538ac90646011c3d09442814720ac80e931c808f187456e80a715921e8400e8259007220647c488210a5a1db411f824b10721bac98e826f159a282434b877b064e2fd4761401d814e2b24476879b003a09dc0d58add008e2b940a28ac50c0223b40538ac90b320edc50580a315d21ccc1298cd315f22b340a593e915a1028e1db8a111b0623b400e8add008e2b940a28ac50c02029c56481230966166413b81ab15aa028c054878b09c612242c2877f08e6329c57c45858e7e304a239c8ed00fa01ec03c805b00ae01643f38d0c876f2b5401c807d00f601e402d805700b21614476801d15ba011c5728145158a18040538ac90246131413b839f0e664ffc19188a71286034e28d80d284ef051456288ed008e2b9456a8039014e2b2456c827710722ba450492eb0e663284239414591da2b5401c80a71592028c05280a9028a2b643808838828b2b54476801d15ba011c57280390146029405481ab0bf224745088a091426360c6508d35028a050c06c810d19be17cc1db85f115fa12cc26286c7082a13840048ad109120c4c2e6491d8072029c5648de3107a2b343c4878b19aa2ba2380c2771422284c5748d831a6a27540a284b301ca138497e8acc876f337c2f883b715f9168e2b7800888eb001c83d440d8cfa44921dbc69710d9007603e807b00f2016c02b80591c82103456a85cf0072028c0548475003a1e241db401d9056007223ac40d1056029c56484b30f361e0a206cad50b9e011c5728039014e2b24051807d00f601e402d8057015201642d18a010f16103441c8a111426360c69a912915da139c23a848909662b14303879b28b61e0c39e8c128b47011c5728039014e2b2441c8a091426328469a8475158a2bb439992eb08e711cc3ef8afd10d6151620793fe84a7181c38040478c3a2b7456a8039014e2b2405180a910721bac5088a0914261a5c6c18ca11a6a094c57485450966139c3c48aed098a1ccc97584c319c211cc3ef8afd17de1a745688ae1008e168a2a2c6eb0d2e00e441c8a111b06284c69a825315d2029c564807d00f601e402d805700b22754720425395ba2b5401c80a3014a02a43c5827709ce2b642598611035617f412985f68173223c05c8ef50fea1512480c007198123b603c807b00b201f402b805b1c81234e08687ba90fb283457c47a582ee01da3afc6511c7911d601c80a3014a11d230ec61d0dd700e437546af914e287230ec6990d4612722c2ca01013f1e2c41d403980720e0c56640398b0a2b9401c8865093a2b5462f8af90ebe192c0f78834807300e41c48ac480732bf42c28ae50c3a2b440538ac915aa0df420a87a5251e00e457c875f0d5d00e6191889d013e117c9ba81f10ae600e23d2cafd0b0a2b9430e8ad1082a029c5648ad506460df43af86af15f2100c44e845708be38949ba81f10a5e00e677580388ebf029c56487890f162ba466a8aec8d5f02940548835142228245098d83194227448948d5d0df2122456e865925de2b6230ec0a715922b5403e807b00f2016c02b80591e3e4d74500827715b116161be80a715920e0c1c48acd158a07f419188a727fe0a3c20783d9251e100c1f6857115f213a457e85490e3e077c775842e8a931914748923489d315c445394990852373c004449f914e0c8c5048ca110d6103c45994c103ea4fbc009846f8f42370a223ce95047a03ea206cad915aa09de3c58835092e15220f7ca1313a207ba129c10d1585029e03c807b00b201f402b805b1c8211bc56680a704e2103457a82770d5e08541294277881a2bd424f840d15ea09dc7e08225088d10362378acd04ee029c20682710f320b744518af90c3a13a42c2801289d30b7457c87991146353c50c801906822bf42748ad1000a27322c2c0a7105a09c4a148f89043511be2c2846f22fa2be2237c49f081a09dc02c807d00b601ec02b8079148e111c1128fc127f509de1c38af511460e1c57a837d1ffd029e053827715ea11bc112805900b601e403d807d00ae28043c6875e8c3f20d432385791bb109de206805900b601e403d807d00ae029c500805900fa016c03d805700f2291c3e6861e814f21f457a82dd269a2be45668dd10c3a21f457a8dd108de08943d288d30f4a4d3456682dd15f21e5456a8733014e028c052827704b250a476684e90bf6180c4e78ad9158a23fc87448d385ba2be449689d109d23b323d2c2dd15f21ccc05380a3014a02a4432816b0fde463424e8ae51d420df432582590f4a1be243ecad50f2211bc112875e8f4b))))) (q (q (q (ReplayFast.packedGroup 6 0x13942ee85df0ac212242bf8697154a19ac42f80c30e3e036454481e3027900fe54c80f7033a2aa445380471562162c2fc803f03ea1b1c38e840d0be2184492e8681024a076c261832108b612ac093928f1e8a172201fca9901ee067455481ff007e00220ffc0470b162ac436194a8807f2ac454c80f7033a2aa44e2879b151a509c2b0801115722ab43c5803f007601041c391391422344c6c1827b0eb6138a0f7c4910011067655680111572011c4eb8a09146a07bc550878b007601045088d8309ce158427284891a2600fc13b819d03fe2a343ad92b906ae2a249778a9084ef0edc55e8ab10fce1f3455a419d80222ae401f803b10360c3c191827d151903de54c8ab10076010439987931f821d9424482df155209dc6a585a301ee158481d84e11b0225f45508a3503dd03de0238ab10e661e4c3b284a51f8238c40ce881710361734191845100ee093ca3f80f684ef2a6416f8277008e2ac439987930eca12947e08e31013640ec0ce85a30b6e2a442c291948b6f089402385a306ae2a3412480770b0b07b40b8419d95621e4c0238fc1044a38c41db8abd00222ae4947929d08962a4454a87ef033a2464505858510710b7e558879304ee011c3998765094a3f041128e3115320edc55e8011157227140fa82df00ee168c07d80f902e24ad4947929d15122a4454a8de3033a282a2d1c225047e09145468357152105c607c817103690d5e00885a315710b7e0fa88a715621e4c023873300220c8416f948f0492117c7548d95074d09de0238ab10e661e4c3b285b70b8216ec1ab8fc1044a09dc54c4357808e004455c837d0bd62a441c68585151909de0088ab9156220e41ab8a09151a2fd466a82768b9b004455c822515621e4c399948f04922a4454685a3871a0d5a1dbcdcb008d0d5e0088ab9007e00ec3c8892f07f10d2e191879b27a5011e2d18a9d1422360c5048a9906962ab45fa80468697004455c803b00820d5a023c03d008e2b0401f91df152a0d2c54683b71e3e09da2d1c34b151a004455c8a99107220d43c58aad0b0b2ac4399879b00222ae41c18cd315210ede1a58a8d008e2b040088ab9007e00f48ef8383152a3c7c548434b8696004455c879115310d2e0088ab9070e0d2a1d5cd8719c50d2e0088ab9106e00ec01f8a111a2609ec5098d3514122fd40238ac1007a477c4ef837715220c941128a9507da00ec01e836922960eda023ca9d00222ae4558803f007601b45528579008e2a342e6838715320fe43c88a0b18e232b411285a90912125c28b8aac808f2a641a580471552168c548858515422ac454e801115721fbc3c58aad0e66495c4d08ca503764b0c6198c29157a1a3454a434b80222ae42d18a9107060eaa0ffc79b1561011e558879b153a2ac42c28aa10b462a44023882b194a4c72023cab10bb2130c0088ab9008e2a241c7834a808f1b1430085f1008e4814402826503fd0d2e01d803d069517660088ab915621b1401d803d17b617bc3008a89071e0d2e0728141069623ea2d1ca9d0b9a01b455285791562004455c803b00822a642d185a9134a360c27287890f16335455645cd80da2a9432286470ca22aa46888abc8b0b01b45528a9d00222ae42e78a7f135a32b42c28383070e2a445468a990b4638f43228651158e2af22d1cab10912125c6588aac8b0b173c0088ab9222629fa1abc78b212d00460088a9883df00f402085df15261a8c2c240118b462a84558803d00820b7455e8357158201b48c68aa50afe07bc2ec89ad072e34ec548801115290d5e2d18aa106ae2ac47908aa90f321a8c8bb85cd151118763e687e48b9b168c5508ab1007e01049a68f4f15210d5e1ab8a8918fa2ac22c2ced515810d5e1ab858507022a421abc5a315422a742bb8ab1007600f42e68aad092e0d5c07287008b9b04c454e85a315422ac43ca85cd15220e5c912860f1d1117362bb803b007a03940a088fb146a43522d1cab1114634142e68a8915622a642d18aad151a18742ff85fb15522a749ab8701a69a2a4230ec8a31a92187454846eb81ca293a30ec5a315322ab43c785cd15120e2c875834b1249173655888a31532168c556803f007600f430188c115220c9c30e8a8d06fe173230ec79d286117363c782311a71168e55887950b0a2a4419385a313c516161cb85848b4716141be8ab10f2a00fc01d803d0bf6180c4218a9d1512292c0728cef15211616a648ab0893b1f7c7bc447387da0ce4240917903750a561c987a104960c8c14a8e550ece1cdc98180f300a50ede06c814115110eae41b8a0906972fd44e34277938e2a42129c01d0c962154310862305a614640c891b883df1ab434c8de902d62aa20a5c82b0e721cdc60941458c460eac43640a9803a28d482c811b194239bc43688e506de43ea053cfd51681029615b82af02fa05cc27e807680f701ec44e885b0fce1cec3e1889d18a232fa03ec85910b611fc65f87a10a560d2a03dc2dd178101e616e8ba280b711ec0a6405985260a54131927280af49d45cb9295170e4d844f2404783764bca01cc6611fbd00a600e80290076302a00ec0a7159200746748af4803b016402d807900f601f402b8047140200743c58ad4803b00e441b80a5141628245fa801d10fa016402d807900f601f402b804714020294686401d80b2016c03c807b00fa015c0238a01148e) (ReplayFast.packedGroup 6 0x274418821b234123be08b8f531d3d21c64158ef701f521162618aee908704041cc824b06cd130626080fa8c5f1cd43e144c184c6516a229d12b1035105e47886c487872ec45cb8bc320c61fbc25989a0850f040c32492b100ed08864158bd501f5073e07f81b4819f07740674155972e17e45d8414f8e6e1ce40794147847a0812082d1e30909009611080230f4631ec0c0858d00da108c1e1862f004a37347ba84c10c8a19d433983ef1b660b540a381f1039e04142fb814f08ae228c30a4153978e0e0c5a3414f83c60df4229814f108a510a0a7c013179a4d147258bb0828f108c1e187a3030200946e686731b66281c7ba82d50c5e19d404d858d0c863b6c1f7822100460264622832503c23abc22a810d06fa051c082884300a60e9c6ce829104b2004c4778bcc828f053c0a385c8804b18bc21183c30442008c0c0858d03a6009420b8db909f6172c2e18ae9253a36cc03882d52472055422a402580da1b4411080230c5e074c34b8423030202646228325105a0f0c3d18c7b01360ea433a92770cee19cc1f78db305aa3abc22a837d02a6009410d8287074215cc40d87df00262f345e88eb51071054e421837d0c2a0e7c9ad883914163514009941117922d2c5dd8f330f9e0bca012c1d308aa0df403686970b1a054c4518871004a36742e4935b01b220e45058d4500264b245a5487186fa1e0c3bf84770fbe172491c839f26b6168c4384153813601b4a5588a302a64b12317c423044206042c68507082e496c93b82af1b6508860c0822106823dd42119156844308841a0858d03be07743178a3f082d21c68258f7e844316341a0809b10e2077c0c083d71b62088441847a38b1a108c3d18aec947f06041e8915709fe0af464080768f471e8c60188db055e49da3d1c4a50e6e008c3d184230302026462283390eca520c51f4ae9804602642c692770576105c8cf84fb25391e8e0c080990b1a01a43d192771eea105c0ef8ae90b962bb427d850700ee0aec0d7919e95db01a49388db095d31634252927126191e8e0c0858d0f4612941a0927127c2455a3d1c58d00d206045749157105a0ce43b287a3147d2ba62c681df0f3e026c3b28ec50e6e21c2572d03903061902570c98d10d92b763ea8ad98fa6184256bcbaf172a3ddc34c806d17452b567d993a516612b4690285f0959b09148a54aa7a80a18421b6c59f0c122c1c5878a4506d90ab6156807686db192c1b689ad147a33d44e78a2d10aa0afc553436d864e192c564857f2126014454986a506da28ac5188cf513a23da415f904320c10db608d83271aba239407b836d117a251447888b1040e45541a883e701d503de4e780f6959315fc63689b512d610744d689cd14563a7c07b4ac5916222f2561cb3d0afe2cfa550c9b9144228b431186211e762a82168c8c90c2108d662c82d104692b0645d8610957b08c46a287d706a21b14054c0db1161004600880a8803b00748dc4ab9802200746624ab5803a3fca232c011003a1192558c011003a528234dc011003a1a6a557c011003a301a00bc011003a005a172c01d05c90a9e008801d054d2ab6008801d20fd101e00e8011080d2aae00e801127a92aa60088d0e8817004400e840a93f700744fd4aa780222b5a035c01d002201aa19ec011003a0cf2552c011003a45ba25cc011003a12e2550c01d26410bce00e82f2953b007400891b2846b007411a4a998022007480d4a95803a388a548c0111c591f7600e87dc866f004419b48e9803a00444744667803a199a1f4c01d07d12a360088c688ad300442b448e7803a00444734a8b803a004485542a9803a00441544a89803a00449434a7f802200747f34a73802245ea466c011003a233251cc01d24fd27b6008801d2299278e008801d1f8527560088fbe939300448e449c78022007475f44998022007424c49a5803a2bfa4bec01d229d250e008908e926f00447ed4931803a408a497c01d002242e248ec011003a41ca481c011003a42a2332c01d0cc923ee008801d218923b60088e44876b00441da48d9802200747f648d7803a004453948b9802222e245ac011116922b600888ac91ab0074008902a9163004445848c980223012460c011003a2f9245ec011003a232245dc01d00222722445c011003a22f243ec011003a235a045c011003a022a42fc01d11751c0600e88d880c7007403146c5803a2352346c01d1811184600e8df48bd700740088f728bb34fbc3e145cd8df61f122dbc3ed20f1168e96d8fef165516163e68bbb170e06149b0875c8a8f2bdc2958c1089cb15fc44544e383b251ca228c32f16bd0edea1f8bc486df0dbc5f78b5686df3ca45f78b5486af01cc50a42df912252620ffd47f03fd0b1e0f8812502b507be448906903dd09f6a5885f2817b0074008895b065e2fbc79d84151fa2461c2ce85471fda022c06080bd126e26d478383b9058e427213bc21701e61cdc128419d912201b41ca83ed06723394212819d1e6207c40c3801f03ff03cc1b2419d87da2f4a09ec8270d4635741b785da81ef00444728ecb1a7d00fe00e8d1b007d030e0119258808f28d45fa8fd11bc22d52020c3b1077206440e0403f951649fa01ec6c30d8e002201dc1f708a9004654c80f7033a2aa4453801115722ab43c58047007600f4020803f154220d45088a091426360c51a8d3509ce)) (q (ReplayFast.packedGroup 6 0x25b42cf81c117da05345c6806f17561e6438789e4838300641d1810a829b00641d18a3b0217228c82f401980322d049a68baa8033014c2cf8b0f16d600646f4814d00361b3c25a83df0b4a23f44a783450b3e006c3678289096a03941c088731d1e3f4420a8fad128209644ac810b1e0e2ca46d0818d038207ac4848910829b2c3c07285790dca05344cf89a90f3e252c19392a10daa24e200cc8a30b3e01b400d8579029a312c00c860e829b014c5878b6b029a27e23b9c69d1aaa3cea234c46916411b664fe83038f2a0c0a301c2dd00ad03860be83d080f32e1c93a8ee280af038402b8015269a038402b86cf096a1dcc424860b19d21b6448c40578ee62124305860301c24fac03c8bbb16ea33a4599878f00ae12cc5e1934d0f322d2c7998e0b064e1e8a424c07917762dd40708b8719d22ccc58c8ca9298a2d2a3d1cbbb1792061448b85848ee72f0c3b983a321851dce58c8b7501c22e1c03c8bbb213e3a9c5998ca9169503865e18079177633a459980e10f1e2dd225fc8cd0c210ff602f88bb25a903863cc8c7f169601e45dd8231064e50f458c83850f3229e4451904d16ea2e5c02681171a7242f412c825b01c233845e4818507fa279c414875d0fa22a4425f43fd96322e5c08b8327068a0e1448288c71296255c0a1827f069a28949be42159cbe3f42094ca3f074901e65e18129172e2dd43ca873319d22ccc03c9435244a23845c38b4b28520ff458c83270ee501e66748b330e661e5436c821500f204a45cb8bb118fe4e7c8bb8b4b28520ff458c825911dd08565e18733042a21243cf9177163204a45cb86d9268a2f4463f94c9169650a41be811704b23d3c4ef84b31cba3eec9a58a2d0fbe1e8ca3d4849a7ba50d210ac129172e2dd45c380150d9e1e54399821513fa229491288e1166621245a5942916320df489b877384b2045c7f5421582524e7c00a41298f3e33a45e18733269a28cc0948ecd0ee617ec3b38afb042a3b82519cbc30c063b32514c73b0ff21dfc4c5c7c512530c0477946d9931622245e1911b1a02463492f843917b9179644487990fde353c4948c4320d21b642f288de925322246804813a8521d942528a3f203d1bae04c842d18890cee19d920a80df1bac10d881310ca3ebc03786cf269a12d400988a31a062462409c697102637a2375c21b062a1a5c3758faf1027446c49446eb99d201b46f4858d0436204c48c84b50dd635ec94d46eb80da4d0c6f44343894a314a10dc697198e37a410d8697198e24ec7d7421b8dd621947d7858d14521cec9a68ce90f32382c1a1821b098d28a625a88651f5e1a5c5148c7f14651bae4328faf0d2e1b3c45186ea9383037c07382d092532eac3f68b90905722e49944813975a2e4c3f6c6a30d3237a4036801a8dd700942c6928b1bf24fbc1578dab1d261f1c70091f328b11a1e214830c89c70e5440944bf892a18421b7c83519460dba240c4bf1e1907561c681d488e720ac2e342e581f6171a137c26f23521fb43e241d58f1a08c465e40a1839a07540af404796f6006c5d18b69092e2c9c1c3878d014228246508a0b195a07f41ca8a6117163c2c9848f0521da191400880d90d2e36246c2810d0ade15c4023928f298218d483740a1803620d45d14043872e22340b58ce5090211cc271949e8037292c59f82dd174a01e444482e5161a006c5c580a11742383c3f484b510ee010c207944c814302845ce82dd1251006e16e8ba500f202845ce801b26e10b9603c914900f23a040b58b9f0f32270203cc2e515e22dec03c8b9b19d22c9c0508b9d173e1e6434388e1128e2da45868c2507161baa578c07917363c845cf4ad999c22e7a55ec7e7173d26169bd856f0ae22bc4004492d80ea0c841578c11275524a63e68ba48d0f33a459380a1173a08c4790879916d22dec4708b0d07164c94442407980f20b965258b3e80f32b4c5bd8b6919d22c9c4518fe9161a01340508b9d0f1e20cc03c8ba514c208c41c586871252251413d827f1df60b92343cde915a62dec56c87a911463fa45868ce9164e0e2c0508b9d04622da4026878f106601e45d286e714c2288451687d91ed21f5c346893d13e2434c493892d1a7a26142468abd0eba12243438b8b1f5e387c85388e50fc92af61c588250e562af256cc0a1106601e49b94ad385ba2b4c5c586e71f5e167c7858ba524ea37a40508b9d14962cfc60f8aa91df22a02569c59f19d20284451896d295e292e9a68b9e8cd3476457f8ee88143228c05042fb943e2b4a050cb9f0142340ca5a40a1973e20cc5d18d030f2a484c677837d0746292c48c84b517ca340c6f4879519de484c1be83a314962c3459f8733014241345c58faf26d250a412c8f4f13be12cc72e8fbb145a39aa050cba51a061e54677921306fa0e8c5258b9b167e0c9c586873314c22dec93a82fb205e19a4094877307ce0f949388afb0ece2e841008225014224dc56c4a4b967e0c9c58687950e662c9ca1a8cc916d20bec9b49429009a09645254be59e9a2e8a5edc48706812f6619c8f8483e7027404c86dc831307340c4412183e604840ac4bd58c4626c44d64bd382822c060a188bb032a3e823b4ccbf0ed1226644c8fe895ff4c148974afda50a44ba57cc53121fa13d257ac58b21110e661cc92f495db024c2e34ae98202317492480fa947f027404c8dba8437) (ReplayFast.packedGroup 6 0x8e21b0c0fb1a122762172c23d06c20b921ccc1fd0c0e1034743928f07f601520a7c14f144a0df400d8ba307120e1c5868b2703fa2da49ff832307f60a549478b9d0ae213a43c58399174d127e97d8b9e87332c9c191814f114e28941be801b174620d440e82238fbe127a0a7c01b1746053c1c38b26829f006c512837d174621441118b7b24ea0e645ce824b07122c340a7895f141632b467a885507b2416c98a495f8496006c5d1905310690e6600d8ba30732210e3c58b688733006c1118b7b174620d45058cf5195a34f44289275144a0df442a83d91df216a42d880d9285e30da111c01b173628941be8ba316d20e24586884326ba04045ce8b5513ae282c5048cf512b632841918013044621541ec93b307324a24416882f28fe257c92c92ef0b9613f45c591af1aee06b48fa8ba684474d745aa832f00362e6c5d1864510a64be45c58d77174e22443f4822323e62072513c6450a65289600d8ba307062cfa4fcc323293927de00d8ba3164e20d4489c79116d10fa60cd83e8916b22d448949eb803620e45d1497d942e2e924b2c11d06ea072c88a46318b5a515c0744273907228246908df31581081e193883914122fd465091871416351467a89b50da648641bb8375040e2c2c6f9863112fa4452103c839142634d45058d45064e03949508c93028209cc103441f883e21f44b249e79a963e8a4ecc0fb15d9236e01288db0682060c1eb9169056a002207bcd310e9e03da4ddc32308ae017478881d11a9502fe50589b10c96409c05f49798fde3e1a3fad47f153510b62448c6a88571e6467089291c161cec76685fb00ce311a1dac9cf144228b476586f110aa0ed428f8a3884af208c3928256877b10b421580090fea30d42aa87c7077a216a4b6c793102d08b663389d4840f198c3308d45195a16b41a8834f1afe081c1f2822d0d8914f62b78571114e0fdc947805d03a207ec4f0853c9277001c1c18cc091df0e4482a48eb961a2d541c48e2b082a0cbc463ce8f002d053e0a79302915f109c2148009111e1fd4041489586423aba424c4d917a520461939140806300c4004464f89da193c310474f942627445048ca12715182e9018a530fbe100c65f83f3168a14bc3418b5b1c722eac19192a288cf32b44118b810b5216ac233849313821cbc5df4397864647fa16aca0917ea3284505902504b602f20a2c8a7126502ae5a380e51629019e0338bf280931cfc39e80f32289006616a859f015600649a68015003619442bc88a11a8e0e6c0b58de919de0e5c753918b002601244dc8a21145a1bbc1ec860b15761d3c1288f4b096a05143cfc6ad1721182e03a83212982182c2078ea526f51d3e08383d9114205ac6f48fab102212d40fd81b1028a117c34b881523091afe44589f70fc9182e38b85711e45012600d86510af2167c00c816b1bd2268c51e8d2f0b5616a445780490e9e1f6406e80e312d60cc455245c5801215bc3618c3a88f7352c9bb80088157006445289bb05aa006423d860b003615e44528013112a1cec2e287990fce02aa305c2d50b3e006445280150d9e17143cc85ff0c16004a055c5ff0155182e39d87e719c2382c35f8aeb228e311a16ac01905aa0cfe2ff8c6285ab1e7c00d86510af200640b58de905aa0c0c631860b10921ab429b89ad147a33d44d88a2d067e1bba424c2d506062e423cfc0190b3e005416a8dac86071ccc18146d98e661e5466486d885ab27f400c426d84624a82135c26b04da0c2471a414d81d222d44794043805e00ac2d7401983ca222400c859f029a010c625879f1a39010e009814d03ca00644448cc70fd221dc0ef94a5198e155444487e910ee1f0c3e393db0e860b54021924e8033053400c429d91123bd483481bb0539053666781e4803321240a6806f03ca01b400d8019168a2dbc2bc8659176a0c9c7718497133e44144b487251cae18843f48e52909321240f2879f18c121260a68b451092053403781e500da006c2bc801922be267c51a94649093053458945e5936a26b429b414d8bca1e640a681e48bcb17942cf81e5111a40ba2f2c5e503c91e8e39989d8829b0534009470f92f2004a36ac78f196d094e3f3801284331f6430842179672039458341e58b3e00640f2893b15a5079636a8a3113a228b44d18a2b0af2086400c86590b521e7c32c8de919ea1a742bc89b10c42146442a82d30c4606443a3802f091218441298eef0eca241c4e982170e6e25ac05983ad02da079455746d5803215e430c82190b3e1b543878ed302160e8c475470f8032086436a85790cb227aa0c7c0b7031e05b236acde90d3a15e432c899f134625a4510833f10a918be50f83d2867f0b4c31181910c421464275886d10d223940e187df0f5a15043178a4684331b5400d8219003237a434e85790cb21c3c5168a2b134633d44d8801310aa188431185190f52064416987a3067d1c3e00c8de90d3a15e432c886d10d23cec20787df096a1c3c4cf89a312d22884310862300262154275816307b2289a387c0190cb21c3a3d1cee316dd1c3e5b78ee3176908664518799002633a43f38ce1102e3e248f9826904321f1a36ac59f1275169648488c0867f29a400e428981ca2aba0e0c73b23061df43c1833f04321f7c3fd8f99272641e20a6d1c1145100662cf801907460534a648014829b228c2cf80191eae))) (q (q (ReplayFast.packedGroup 6 0x2fd45ec8b55065e3eb41bb8413021a0b2c586839501e6055c06b81f703110b2e3c892b911de013416584e70aca2a32475c403158e221c6b3484391d62e7228ecba1119a21a2223c843088e1a5c76b8b9e888f006c5d180311b962e940a78839141228d412181ab0aea2e841008b9b14c2176c2238b3f1072282451a85db1a623b2c50989d117ea282c6a286a51bfe046c19389390c5a1b4c4568a9912221472223c24300362e8c2c5882f0aea2e849b4844702020e549ae8b2724922d54a5d8b9c9087006c5d180311b962e940a78839141228d46508d31048606ac2ba8ba1173629845d38fc91eb6366c76588cd15b920560a780311736006c5d18d251715090e1218b9e800b00147f247a79e4e0af40ec81a5003d090e3d388150b16090c2c8802321e1090e3d387f90e86090c57948158ff2339c60d47a7974e006c5d187a7174a20541c4838707062c345938b3f080608f42714815974e006c8b88b551746205441c8a0900362e8c0188b9b0e8632846bb81ab19ce20c240ac01b17462f9c5d347a78f521e948b88b548f4b0cbc20a814f00362e8c0188b9b202220e43548a090e4332845fa8711a30e2a22375c1d90dd51c264418d008d0b2b7c7e046838fa21f3c308459b8bf246aa248c7910a3e148c64c4353803639b45d142c3a53e2852129c00723c1011e18581df0aba0022018cb69173e011c59f801b17460e0c01887e717420d4c1298ba500362e8c5ce878b114e011c59f82c310c61da41ec83f30ae22d54954859b164d0b0e00d8ba30f162984322867f0d0a2dec16184971076282c65693d90f9e0aa2237c8a71ed61da2129c03104a62e7a1a9c8a70062006c5d18047167e0d4c3c48791164e2e7c191834b1a9620845d2811909210d4e1a9897c86e30c8c237435386e22e8445380310fbe006c5d18047167e1b9c530814f173e1fbc3c989c5174e06dc0fa904b106e1a5c5058a09142633d40038ca117ea34d43ea8b5502321c7c39088210c8a0c8c1908855164e49743e983e716f61a3448881eb21d22c3430083530c5f0c9c8c34371957a00c65cf803106e21a0c0a28b27142e2e944538047167e006c5d18793138a205c40c857106422da403b879105b62d540b9862f1f811a0e50b8ba50026011c59f8a17174a00c45ce85a70bda282c0038b551422344c1b8814f114e3d2434182b5130a0c8c40a892915b11a0e7a48f27173a006c40b881d061e0c8c59387a7046209e439d82590f8602941e8834108fa1e1a2d3c01b10862e8a1b8ca17174a011c59f83710ae24a745aa80071416169c2f6c14f003620dc5d145a7808e2cfc50b8ba506e215c494e8b55000e282c5b4803100362e8c3c88b2727fe378c586437187b2285c5d2814f114e006c5d18047167e1b9c5308817103a1e241918b27106e33ec16d8a0b16aa351494e851306e22e7411887d9236e178461c8c2f0b4e19922cdc231156d029615a82af014a002427c91a50f4913a600d9477174510e60a789ea8063006c5d18047167e0e0c0238b3f00362e8c0188ba5087215bc21f890116a910e621c937a806313a40188ba700362e8c559889f081e32fc21a86830e3e1a5c69144e9956615c465f443f884241ba018c4390852109c0184439887e10e2248c93b16a910fe17e8047167e006c5d183230ade2054593800916d248442118791174a0b6c5aa443988720bf4a2f86970646103c5d3886d194627da21cc323164e0c8421f84390882006c5d18047167e2984390871f0e22191492e8ba516f640345058cf524322ae44b643718f262e7a023cb9f008e020c5d34113914e15bc2b88009251e1244213831b25a1011e4be814f00362e8c64a88a7008e1f7c4358bef081e2d541f6837906e2044a1bcc3230726115a1b8c01b0b362e8a111c17707a1044e02387df17de2d541f6801b174625f4435840f114e053c41b8223164e0de408981f5161a0e5422c42238726088a089c01b174625f40a788371422360c6898a09008e1f7c435841b10d2044c373837116d10de66a58b9e86e3013486888e712be0b345464047914e25f40a7801b17461b9c1bc8837142228245098d831a6a011c1b8828f161a13a49bd856116d2014c29e8b27009a139c25989850c6a078c38b8709028604342fa936886e34a3c2b8937a808f006c5d1897d029e0de441b8a091422344c45386e7061e0c8c5938b690bda0dc45c5895f161a0e541cc804712db2e744b68b9e92bf006c5d181311bde045c27482251a6e0ce41f693528bdb0c8c02a831b0642006c5d1897d029e0de441b8a09114e1b9c2b7857100124a3c03b81f50bda13a40b984231a550dc618d803d0b9e2da41918b27061e006c5d1897d029e0de441b8a131a6a284468981130dce298461d8b0d1bde0134477825904ba005c5cf8371028634dc7d18195173a07ac117891112271f5c346437980360de45d1411380362e8c20e886b0fbe044c1bcc3790646166e4898b2686f31e2478c411380362e8c4be841d10da072443587df036e053c41b8a0917ea3f441bc8b5504b2166c089800908420ad4763459b90d61f7c0628b9e822725f420e886d0d2e3c145c5856f18762c340a78b9f0e763c140898b8b0b360de2449c0d91a6d020e4498083187a4e1c401800891d70a5459344e996aa2fd4650801b174623ac1979186847320e45098d351856) (ReplayFast.packedGroup 6 0x20e45058007059f34ec5aa420b973e0bfc1058b8b06020b3a1adca1f1f810c3e191879b17b90c068e181ba841700c417f85cf0db6221c5cf820b081e3402105c01b1746031459f8031173e0bfc2e786db070620e45048bf514160c9c53087bb06e6047408d82590416097412d830108521b7429a933711821c9488e88ac860300c45cf82ff0b9e1c2436d420b973e00c417f85cf0db6031459f801b17462e6c1c1883914122fd43dd9369023604741938373146a282c4ad8d45110e2984593839f060221dc8409473174207c437183d907e6082c5aa939109710c065cf80310b9e1b6c00d8ba3018a2cfc1c1883914122fd4193837304b210a402386dd0ab2259a17fcb9f1d720b3e5d3801b1746031459f8383059e40445068b54859f0bfc6e58b9f0d2e00c475c8faf174e0c045d08b7b00362e8c0628b3f107228245fa8ca114163514656803117361a9c3548a61064e461c46088bd11ee0c3c411872f0e5a4fcc48e88ad01be4d64167834e861f26240628b3f064e2dec4f48d4500622e6c35386a90d461a5c5308a57136a15d42bd8943061e04c408f837513be219c5f4430f96f6031459f803100362c3480092a1021a080c4ef43018d2e2e7c0188301061e3eba180c697173e0c04187c88718810c060628b3f064e1ea400d8ba30d2e20e45048bf5194200c45cd8ba706021aa45aa84150e210c061f98b9f00362e8c0628b3f064e0e0c180830f098a130c183430f9e4e4c741c1873b0bee043441c8a0917ea277c12c87e70f0d0c1e793834107a20f3c0be82b51f950c0639d840f087e1fec2628f2d0efa09643c4853e85ff031451242e38f42508a161c7d30faa1a32160c2430e6a3b1425284a706820b0c0bb92a484cf1d9c40d8323049d09463e191f3103508de1018236818b03145cf424b87da0ce41b4836507260942120c7410f8506262d88497058103160628ba10fce062431b889119fa4a9c7e54189818a2e843f3873b22fa2e9400d8ba3029e20e45048ca100622e9c3d28b5504823ebc40a920f081e0622120c0c5174245f45d28ba70f4a2d543f3873b212a1f143e182b7281e09a4872878683132f645f8813d814a1f0a05ac0b51159031617187a9027a4dcc00d8ba3027a2e7401880c5106a2824650872717162e6c1208b551aee0cbc5d3919b25ce3c2a09ec01b174600c40628b8b173604f45d2824b16aa06246c38d76849704f41208ba4827b00c40628b8b173629840a785ed1416282467a8bf5146a1f4c09e83931e3e092c5aa832f0c5a099c6768f0b06ce192424f4267a1821f54308832f15220c1a09ecb69164e00c42f68a09146a328450587a9029e03145c58b9b0cba0bfc180830f027a0cbc1338ba716aa0914126842517b20aec1ad8b9e861f00c42f68a09146a03145cd8b8b0d4a053c3e98bf5141633d4530862d060e2d541878b0d25da4da46ff8c23096e45047d8841e861f0fb419c814f10a200c400d8ba3072a4d741b28b7b24ea03646b843078d4a43043ea8a98860300c45cd87d30bda282c67a80c5171629844138f0b0b02160c54888ad06024d745aa90c10faa1842180c0310bda284c69a8a0917ea28446c1814f17162e6c5869369184601348a090a721c6230217fcbf5018a0cc412d872f11c60ddc4da82a126d23c2c9ae8b5484cf006c5d18325065e2d541f6914b06d22c349b48892818b45f45d282e3018a07bc5d38267173e1ccc3c9803100362e8c4d087df0fe21fcc3c1836f07da10fc8f542fd919a2fba0f7c89103de465c0dd41ef912247140f742e380362e8c5b487910f16210a120c89d19b106262018c31174d031606282410f5206245cf87f31f464dca165c5a71739031612082cb05fa0c2c062801b174622744a68834818b0904165842116aa0c2c17e80c5174e062425985cf00362e8c5088d83173e22747d18b6910322e743c4879b164e0e1c16a82e318d50b2e120831b113a00c420180991ace218a062c241013200c421380c5110e23ac17f8876818b09040c487a9173e2e9440280c484832e7c5b48189098a130c7e5947f05961cfc1808b2707260902180c73f098651fc00d8ba3031212cc3d483870f2220f45088d8304820e545868c6b09120c049b982450a2d0c06171934f17390b8e24b8dcb16f5090600d8ba30f520c045ce82e30e4e100c1b18225048236345bd889d25a50c0612290b306c6350c7cd42cb89862da43d4801b17460b2c593838700362e8c25984c30f2220f45088d131b060c045d2931d193a004a180c01b17461e44093931d28fe100c1808395161a31ac44e830723223f040498b9d092e2dea183d47f044a0d7c6f780d7061e075c0e6845a8603100c093931d28fe00c400d8ba31b260d8c04980f3044a40045868def03be074c86742cb872640545ce82e30e4e0b2a171cba504cf1ea4009418989661ea45cf84c509861dec3bc877516d206243bb8267164e0e4c1318cd3173a1c9c9b982cba8fe006c5d184031b260d8c04982251b1a2dea133cb6904b209c4134805500362e8c3c88387107a28446898d8304ce2c34477804d061e3c4c273426780362e8c3c88387107a28446c1839503e2049472a815f173a17f45bd87cd09be2e942b0889d102d06260188b9b00362e8c5b4947f04b2026417182650602099c18388f9164e01541c38791107a28445048d131b06)) (q (ReplayFast.packedGroup 6 0x172c3e184fd0a0601dc7e9802686db0d5c5ef834086cf33fc5ef85c3154614ac3e1435d8c0a49745ef85c286af011c71a821f004a0ad407d8db522ea24ac39d87c106ae0f441b3835d06da170c2e38e730a5a514c33484cb293e0dbc1de86db114a4c421dec55f03c2009a1b6c2dd0c0a17ec02b821b1c6a087c012801b22ea1cec6da836706ba0d5c39280fb078e035c5ff949f1bd20ef45c88605022e0db458143bd8c0a17ec02b821b077a006a1e3c6050bf6015c10d80471c6a087c012801b22ea1cec6da836706ba0d5c392810d025a077443f8bf1077b0f1c325938916820c9c1df4367808e0d5c1e88e3522ea1cec39280fb1b6a087c01282af0c8a06cc344925d00ee0d9c1de80d7083e043491d887f078f37a402b821b0036011c5f883c7149a2cf456189af15410f1e1938b91077f15fc4c885da877b087c15a8367004e011c71a8025055e0d5c1e881b300ee14c492e91750e7603ec6da8bff28a603d42de949f06de078406386da86df1114226884a86cf011c71a821f004a0abc1ab83d1036601dc92e91750f821cec6da809b06de514c2de949f06ce15641de436f81f6109c06b4357843e011c71a91750e761f0407d8db5004a0ad41578177019205f403b8009083e0dbc92e852f06ad0dbe0238e3522ea1cec07d8db50192087c157817700ee107c15a817d00121f0401284730b96181429683578996157c36d888910ed009615a82af004a4a2c93b80090aaa45a457283cd1fe1087e0238e35043e0d5c6da80c907ad0d5e1ab821f008e38d407d882d06720d043e584790b86182491c87b70875087e10f835786ae14ac3e34357808e4a747a4421f9c6a03ec2e58c9f1f25011e02383c9043e36d40c180fb125605dc06483cb077e10fc9dd87eb19d23e4c49687c71e3a172a10fc047079236d41e58df90e8616341ab8ace808f011c6fc82b7273210fa065c2b70a8d011e07d80cb008e006c2078cff087e108c21280571bd20dbc376821f0e4a1cec1ec8437253a10c486f84f9109633c409686050db620041b3864b28d10dbe21f8db50e82140c1e387c8843f10940238cff084610fc07d834124e21bb41ea873b055e1f043de836f01ae109c21c821f025910e6304910d09562a8a213c0fb083e04b430492dd06b9107e2fd942c86df03e4a29807706ce153c2ac836f24ba16f41ded26d0db50dbe29985bf24da1b6c452938e86cf313c2b693de81970ce46da83ed27763eac0658bfe808f16346fc858d087e48cc282867324ee190c94e82af008e0f544168c0e86bf0b74009805686bb03ec3048bb686ab26ac03b4353805600b41aa43078b86513c2e542ff896a2d7a167cde9179d090e27884ed05a102f6696832f017a002c46c420b8c921d841ae41bb90461d4c87640e9995a16a42d8857d01d223cc169885e829f111c07d40c58fd2220c1de887680630cb4458401b973e06ec00d8ed7174d006e1058ba5018a2cfc00d8ba3029e20e45048bf5194218bc0188b9b0036082c5d28ba3029e20e45058cf5018a2cfc1218f6914c22e843e987d50d1a28246508f2505830b2c35388c084cf1aa490a8868848700c410582ff24ea090c0628b3f174a006c5d1814f173e20e4505800716aa1f9c39d922f0f860b043ec8b9d0f2647cc13342c1818a2cfc1058ba5003600c45d1814f173e06ec41c8a0b000e2d541608ba70e761f9c3e18a0919422fd417f927504861f1427480a5212a214c5cd82cf19ea3da43d48a1313a2351453086c50d1a0074490830711822a2429a8d4d081e3f2c0f18e7903c208c4115810d04be277a183c0c5167e082c5d2801b1746053c5cf81bb1072282c0038b550e760b043f387c3174e28246508a111a262da4a07878b164e08c417342ff859e2e7c0dd80c5167e082c5d2801b00622e8c0a788391416001c5aa82c1173633d47b48ba7142627445048bf5194229843a7885520060b4c346862f11810b3e5cf820b174a1f9c39d85130fae2e743c987c324961df2160c425260d06ee00d820b174a053c5cf80c5167e2e8c0dd82ff174d06ee34b820b174a031459f81bb000a2d520ddc031041606ec0db8697174a031459f8b9b14c20b045d084390597282c5048cf5194217ac43442c185962e7c3c987330376077c0ec80c5057a0b043f387c3279e503c06a876c859706ec0ef809b0d2e006c018820b174a053c5cf80c5167e2e6c5d18a61173a0b2c2f68a0b1422282467a80071a2632845aa82cf0f9a08c45d0873b06ce2e9c36d87d705ce1f647b488690e021f7c49f831104f23bfc12c83d925ae0c1a167c0c5167e082c5d282cb0bda282c0038b55173e2c9c1678d3b174d0b3e0628b3f04162e9401882cb0bda282c0038b551412328467a8b9d0376077c0db809b0d2e2e7c5cd8a6110ca1f5c36d87d91ed221a430887df0a3a0c8c3cd85271b464a7418341bb8d2e00c41058ba5173e0d7c0dd8ba70dc214d426282cf173a0d4c3c48e0b00250d4e00d803104162e940a78ba3018a2cfc5cd8a610bda0d4c8258a0b05ea33d43ec87d71ed21c044fa861c859f00c40dd86e10aba0d7c5cf84c5134106ee5cf835f0036082c5d28ba3018a2cfc0dd880506ce495c5938b690f220b6c167436784162e940628b3f173a0d9c0038a0b0b4e17b21b3c2cf173d0d7e00d803104162e940a78b9f1746031459f86db05ff) (q (ReplayFast.packedGroup 6 0x37a410488a3004a12d459c810b01a22d9c678814f87420202085c0d116ce162c2fd8025096a180c8c5910d226e2ce45838415070211d2068c025096a03445b5816b0c06229488687b50c0a37a44258b07226e2ce420a837d000e34ca068d43d19d2009425a832f0fda20cc5908b0714aa045c1c280d1003615fc5498e59135a26cc16789b112ae223466e8c232282103c2098b6f21022dc42da80570c9618843ea840681a3009425a806d042a37a2067c06d0035033651e83b481930d6470640658bde033c2f94049905a0122023c5fb0b16171c8ec8c170cd100960238065172233a40238b2d01a2228c03280cd1e9a015c03780190192011c01283a906fe2efc5368b811fd22dbc589804d022e042c0368de9025223fc51e81411f3e424c06d84b71cba04d61bf832713be3a3c408812f84b62b12094ca2d054e387a085c11700361c143258e9f135a26cc4d8890512ae188c3108141115620440e1818f09de1692068c0cd008e2eaa066c603004a004c17c86030032011c5c040c9808e2d1416e8057004a0c5203fc21305ad0196012835f00ca011c19f82dd053a015c0f28b8080cb019439b834280cb162c0348065068217ec2c5802500fe514c2e380c900e206cc74640c98b1601fca2980c90bf617241a093a70bf64a0c66493be819301fc902858b28a617ec2e385c90682011c130919d1c3210f4826407f8bf6162c023915a80cb17ec2c5804700ca0324066940680cb162c034404780fe034439980470f2a3f8c252810b06820192085c73302510346012835e80ff011c068858b05ba015c012807f0025034616e8057004a004c023879d098201fe3ce807f008f011c065c0190c05011e0128b8314b21b3c00d813b1646011c5b280cb1bd20b749a687991432015c59d832701a22df47fb9275025e1e3c5bf873302161e8c57d87df04023a0c43487d50fa60f9c51586c513a608b44da412f808e032c16e805701a21b3c6f48ff711461e6473a8b09269a04ec50c8b65164600945c187cd16fe1ccc08587a315f61d9c3ef821110d21e0c51684b31fc6260421640d1808e228c16e8057004a17fc38740cb884a22346ad404782760094181835e804b180c00c80250276011c3018019004a1b3c5c0873b0fce22843cc8fc50efa03443bf404785ba015c00c802502761b3c93a8b81019637a47fb80470f2a07043f387950e763a844b780d19252492c3e54047804a0b7402b801917021f9c71a802505ba015c00c8b81008e032e3fc949e808f009416e805700322e045bf813b01a20264134812f04361b3c7858b23008e2cec1bf8327272e006c93a87a91bd235941f283e7019504be39d931d0dda1f9c96b40d185ba015c00c80250276425439d800904d21e648d040cb96f22df452c8b6515921cac39480cb083610744e489ed1395032e4368a6b145a047472e8a3d0fae2a62023c2dd00ae0064012813b0d9e0ce41f68f4b27761bec9cd83cf0b6e041c0d18187159e03ca013c92925d20f4a012c027008e009407d82bd0b1a058c3d3814f0aea04bc10f8cc715ee37a410d87df09d606a43144027808e009407d82bd0b1a3c9c0d2801f039a032c3d38605114a1c72012c21f1bf2009c012817d27dd009601380471b6a1d041e687c908f200948d68134804b009c6da83cd0e821f2423c84fd09d637e4012833902c60344183801b025e087c3ef86450d2222046f48faf0c4a06a68ee886881a3009c6da83cd0e821f2423c83390c0a17248869238804f011c10f836d1b6a37e401381a9036217242e581ad0c0a182406841ad835a332a0d8c4a106ae01da068c025003604bc10d874101a236d410f87df008e19142dd869109fa2f6c259855b099a1fe46f4827d03c621a45168a31147a27447ac86f3171906a6023821f06da009c6da8339035248e2012c025180506b642b8f2b0d1106a610f917710123fa2013c047043e0db43a08df9025e009c0d781b101fe06a41e988db01a20ad43df81ad0b7e0d740e98009101650d20e9c55d0aa21c6a0d6c047043e0db46da812f17b62a7c2ad8605099a00243fc8366804f011c10f836d004e11e43df91ad0b95009e023821f06da36d43a0812f0f920f040e980270b223cfc3ff84cd090e16ec0f681b4804f04bc023821f06da1d040e9860901a218146fc87c9004a36d41e0944b0db6009c0da81ed27dd009e2dd81ad17b607842ad802683a737e4023821f06da1d043e4802500e204bc2e3925d035a074c1aec7e904fb1b6c0f093ee83a704bc10f812b0746212c404884c825f087c023858b1bf2074c097817706d904be2c585fb153e01c40398741094a11e423b84f5289617cc2f7812f01fe4ad42ca81250aba1b820e9c58b1bf2087c023827d00ee107c1ae81d306db0d0446286ec83a7162c13e8077083e17ec6da8741094213f419c8481289648e40048125189e074c74580550746057a1aec0c91b6a1d0427e8fbc86af20b41a08479282509f6023858b0bf60fbc15783cf07a620b41a09413180611f413e421f9c6a03ec10f82af06ae20b41a0835d0bf61f0c5ef84fd153e01da1b3c6db03c10d7610f8357079a0d0419c882d008e38d401282b5055e03eca4f835d0db60d9c30480d106da48e40d481e11e1e00221b6c357105a011c71a80fb043e0abc012834106ba0d9c30480d1293e1b6c1e682b506da) (ReplayFast.packedGroup 6 0x53659e85a11682033c5048a351526046c74f857f014e282c4d88cad149a015c5a385b519da2d2c6e5898316762cdc89b86471c6e3374828814c8b6b2d045268b3d014e02fa2d3c52127fe0c1a2d0c083168902fe2bf87d3017d16561cf845f035e056a2c9c9e113cd012639980488b23015c009458f8f163f322c6c4f710b1102e2bb840a81e3208c07844878f52121a000c32b000111de3cd8476873b1a8c1ce45858af24d8a0d9c0710365011e71a8046884f20b421343cd8d860f322b2c6190d21157e30c86e08abb1864349401f8c32007a0c3c619030d156e30c868a8a1b186428645098c321422288c6190a21006e320801a8aab18ec00d45518c7a006a2a4d4410035060e0c1801a82f305e400d45478ce6006a29fc677003514de33d801a8a5318cc00d417582ea006a0bdc17b003506060c0801a8a3b19d400d44fb89f6006a28bc6790035141e368801a8a0b1b0400d45038d7a006a27fc6bb003513f6338801a89ef19bc00d44f58cda006a277c66b003513b6282801a89d31b3400d44e789ee006a265c5070035130627f801a897340e400d44b58b26006a255c58d003503c641280f088cb00ac23244a18a5e152224fc32915390d4e1a9892e890f1d1c2c24001800227ea240c3830c5d11e61c0911288ef0e4c4dd44758fae23a203cc61900f111ce2be941e88a34a640f641b38366528a223c5a103d900d698e8034888b1e8474e443b8af2193a21cc3911b3d10c601589c0885b1e4464c406b805a01aa215c02f1549109e399914487eb01d41fa4399872a0e6220fc58b0981104e39e92d6880f0ce42db43cd8b1652a21e5c73b1e590f261c991ae83f3181c0fc43c78b1e50321e0c73b1b790ef639d89da875b1fbc7d143a78e7242ca1d1cd7504290e866d781e4873730fc10a438ba82a05aa1b7ca8503610db67c582fe86cf47940f6435f9f2a0b3a1aec8b704290d6623b931e86af3ecc10f43438c7e006a19fc64300350c5618d881a806b481401a415387122c4a00ac01502a50c1e00a8ad48607005456b4301802a40ca17cc01508a10bae00a90008177005405d42dd802a3eda16bc0150c250a9e00a8998853b00549ca427d802a345213dc01527f9098600a936a84af00546e4422d802a183210fc0151661086e00a8bae842b005453a4209802a2f1a100c015074d07b600a8bcc83cb00545b941d3802a18520e0c015172906e600a8616836300545c241ad802a2d220d4c015162d068e00a8bc082d700545dc414f85220e7c029413d9696192c5a040c581f6024c4ec93e70b91019e033877c814b05b43124057802a029402b810b178102963f480c5110621646188405197e21dc295925080db1e2c8c740579c1e0bac0858bab02162d6c08581ef00da006c02b810b03de01b400d8bc3014a1a645c840a582161fa444880a500da006c325813d029e27343c492810de20c8c966414f80da006c41a8a0b178604f64d8862319ea095c64d83ad1369042e0f7889105d61fa476b8cfd254e1b72078c7290e562a6206ac015172a38245af40a58fd201b439a86c90f860294447893301aa5204a5e85550d964fc486b811314f5035645780a581e21b243f48e350e6a1f0c052806d084a22444998ce5290203543ab40f181e21fa476040f183de1cd43f487c30d9201b42aa81f321ae3ed2070d2050bed034600a935a81970394946406f8682038202dc015106a2f32023c13d0f8900d607880d6804b1fdc00440198b5216ac0718aa4802b011c03680191bd200549a6803511460e6c10487b5004a12d45898b2d17562e441c28f6c808f005400c8209269a006c02380578afe2e42023c019002a08249a680471bd21ed416e805700de00d4451839b004a12d45898b2d1cb22e42023c01b00b615fc023405b80320054104934d1721011e16e8057004a12d400c8015006a08243da88a307360cbc9a6806f1da651945898b2d172226b44d98385022e2cbc4ab83750fd239da00cc0150c0600649a68b80802b016c00a804729923b341d1860f199e032a02dc0150db2011c16e8057003200543cc88e11612034402d8b23009a2cec1c58025096a001c4938b7f272e24d43c7827b128e09646128ce10b0a2e0a02dc0150f32238402989fd00b5032e02382dd00ae006400a88a3167637a4065921316fe1e644278025096a0f7c19480531612016c3078529272e2c8c1c58d64819700940a784b4808f33a416e8057008e00542158012818f0c0475c4047914600543ca87331a0641344094015914600540658846802b011c036801519d2009425a80cb018e19ac48c40cb808e0054674806d004a12d43028918818f011c90e8014808f032c5c0883302160b3c2da80c71722031c00d804700ae192c373806f1066042c1678e81004a12d42bf8537135a33d44a8410b808e006c01284b51b96015c6758b44818f011c373810b1bd217ec00d8025096a031c44c805719d6427c8cc40c7804a011c373810b1bd2006c2fd84b5018e19a48978afd0a624ef425581b91b96015c6759198821717ec74080c70cd2312c57c404782162eac0658b810bfe22946788fe9209a011c063867d15f212949c1410b91462eac5a2816b1bd2180c065801b004a12d400389ad172215fc3568b811fd214da068c0d101962d92068c0d116ce17ec085888d1a9e2dba085c0d116ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6b445391df1fa209641be830707021e8419180d3035101ae0058d1901a100863d0832305721d92005c1a3001605ac3998021059e01ac3c98fc1075a1fbc4d080cd0a9a40ea066c45310360a04926406b801605ac01082cf202a1ccc3c98fc1075a1fbc12292e904d216f42b38c008043002c0b581a300d606b4010934f0199008600581a300d606b40b5802128fe04a6399879322b21d92066c00b019a082409481b1034601ac0d6823702d61ccc3c98765091210249e581c10aee38f4141899e846f086c32286591c4e07b2035c1a3001605ac3c98733041203340948021046e0bfc155806b0aea286437642f1867e1544295923e84470d0400482f108660f5a0dec6970a0e0a843788d4b0ac20c52035c16b0f261ccc155821b00d61a7450c84b50dd901ae15581b104360a0c4cf89cb124a06f4516905d12d61cbc1ac816b0f260d1410f87330362086c1838a1903ca088c9f985a9183216ac37884dd00d610c426d8d8e837b0a0c4e5899f036221a443688e50fc24fcc1ac8de50de606f447642ab8362086c0e083030aee0aac141899f13960d6471e83bb131a1bc48da886911ca0ff426787ab1db10d6632286591c5e07b2141cca112721eac434423780420202111c16b0a263982051c34104450086005816b034604a40d880cd041208dc01081c1060615dc0b587970e66086c3b28489050607b432c898d01464412141c7970e66184c95487f12075028e3d58e1e8043103c18c87970e663604004841505fe0d643b387970146098c18c87331b020024191901505060a146d884c3236206e471481f1024a0fc4010815686b31e5c39987830986053c11f8db0829f0c8c0a78094846f05ac18c81b104360d6432c82370777086c0e0830315c108de10d8659064605ac80a81ad0f2e1ccc6c08009046e1f7c60042378faa09c410a886b246a28b41ec83df07ce251417f8a950846246c71481a907024a8411b874486b305ac3cb873303da22741dd43198f2e1ccc3f9826506321e1440d83590ec90f3e3d08d8a84271e8441085e310320c2c18283d3079e05ec4168dc1088904a6005816b1b9604a40d182ff03da086c718879325c2084c1648323035a001c51584f31aee0702279c7930e66360481d84af1035084e7e082ff10ca084c122891884270bfc43287930e6603ec9709183193a2462094cdcb03da002c0b580cd0436068c3998e310f263f0494e92e10252360421f903b088205ce2798fc10f2605fc10982f100ee05cc1e944f3a30613cc04c817d00fe0f4a279cd4b062a4b0a220c3410f261ccc2228d8b044504a63c992e1068238c494e8733041208540e082fb1e3e107c19184451b1606b4781817701f204a41e880d71cba103c211810d09e6095217dce310f264b8494e8fc105f6108c2108d4b1506095495b8f030882205a17dc79325c20d047e08f5d25c20d0439982fb07a205dc8ca45658e661e5c7a14409a7960c0a1ebc18307ad0dfe25a8ee08557147c2928523107e2ff2066c2f9064e06b4005816b019a452c126839507da0c941b28f1f04ee2b340ff80370946156c3b240cd801605ac19381ad019a0aac12280fb06fd0aae005816b05f20c9c0d680cd0bda1024155832527421594005816b064e06b406685ed0a6208841bf42ab8a8e14fc03b824d10820aac8e885e7012517b606685ed095617ca2f6c327035a0be46b581ed0352209c10d864b0bda07bc67281c10606058c5ea8e9e8bdb002c0b582f9064e06b40668d6b03da086c32581a9104e0854167869d076a28f46ff81c10b160dfa2adc7930345033619381ad05f2156c6b5800b02d603342f9437f864a17b2066c1b1043607b432c81a9019a06c410d81ed0cb20c9c0d683ed0352209c192860f1afa0da40e0830306fe39340b18bd48c1f06c410d81ed0cb206b4413821501b2041c2d58ce513460b3c306c69d0769156e0d48327035a17cc8be8645036207b42ad80cd819e12d406682ce8be7002c192816b0bdb3b840d140cd864e086c10a81c106060334726437fa736121403f400b8e8e03440058a0d05fd0dee44e83f30c264aa443187f1131d002e3a385ed059e034410d800b0d3a083a005c2090e8e03442f685f30c1a002c0d142a18a0e13a4004420f913a059642d88590a2e32fa005c2cf0fa21f3c3938215082a45f40d6800b041e0a7c3d7916d10de15f42bb8943126e28b451588f5123e18444a28e5d12b60f748188f0710e60dfc0b2825f023e0dea107c00b035a10543938215041e21bc3ef87e10fc6184c10f830704620a841ee8c8d0e610a863468611118224dc4b5882912ba255c83283b8841f28b4515905d12b6295c46483b107ba1842005c1ad082a1c9c10a800b054208aca3a85790c1e083c309c89d1f0d083e10f830704b6083c7d6460f8fbe352c43781b7145a28ac4a2895b0e622a9c1dc460d87520be2304c65b27c517ce3a385f301a118167c3821e8c071554a15801a8bff1cfc9f445fb93aa1b122f6c74701a217b42f9cdcb036117b63a3820901a217b40f781c08bdb033c2bc87270b9e317c0d681a30436033c32388831d721c243f781f303be00242a781e5102e1b543cd821e8bb7037421545bd900626842ac92c68b6f191c036414b82961d922dac11b11590536448814d035a20e45a28979060d05360f7814c8b4322443f78f872969) (ReplayFast.packedGroup 6 0x38c42b9450189da1f0a27bc7331b0113ce25a87a10e66354c004812503c217c42fb818102ea17f4261931700ee12a480c44dd82c612e426dc4ed0a061552267c3ef07e246aa23ec6010b3111be44f91ff063a26da07bca0919421a7432580f6886713042aa4409914e32fc1f9880d0ae24dd4775930108dd0f5e1918c3b0c0215c42f8871d0b2a32fc6df40a1824a07c499180a10a0e07821e9c1f11a950eee0bd801a871b0d141c68356870314840d6838103510e9e21f83d086e3024c89983a7054a46aa19bc6451d0a13da19ac1830aa10c16970817082fb0cd419b416389ea13f403b4139914e15bc2ab929327a1021e453837080d71e4c4e2403386360c1440e400b801601ac09c803301a2021c1f6855b02fa0eec0b1417d89ea13f4a5f817c87770fb445381fd072a080c21f8458810f002c09c803301a2021c27a84fd253a01dc190855b02fb229c50e8821087e27fa043c033001604e4068806b010e103c0be8163846e156c0b14237914e060428281f50aa212d416b417d914e07f41018237001214140be871f0ae24a7211bc1fd114e0c6c4f78571284e068a101c56f0a061c7a0bec1810a0a0f4441785508177080422c4087801604e40688033142e07b41dd81ad064e033c1678087041201ac0d88215046e02ec1f3886b0e8a2b745168e5d20ba0dd4086817d03524a840878203119105f60fe81a30ab627140c0850502f90eee0d688a7060e0e043d083230352287421f93fe81770c9c4538a1703da1f4c3ea80cf059e08dc439834f035207f40b483bb0aee02ec0e084ff0e390eee19390f482d31cb40b44237819e0b3c4a08ca117ea21bc1ba8697021a068c3c989c5030207d40bec42303c1034601981390016034427b8e2e806704e401981ed23a6002a0b6c635001100ce00580130ab600cc0fa8163938a068a019c20900d604e41d481b10af2004c3ea865102c60b3c11b821515ba241c2ad800b034627140db8033195a26c4676817d03520eec0e086ad0c4618840b687b114ad0eee4e2885120ee0f4a0bec1b1042a0cf40f2403380161b9c11b82090fa608543ea868d122201ac09c81b10026058c1678033043e2b742ad8087034627140db81eb0846214447e89ad145607941dd81c1143241dc1e981a9070a01348748143035a043472a817d03c10f4e2118099114e30ec30085710e3a06cc2ae43bb8af21ab443780510503106c45d42378346062c00588a7002604e43c989c503ea08dc44a8076846f002c00981390f26271421181f50132229c7e08e3b00fe128ca0c8341134d021e00588a70026082410a87df03461e4c4e28819102e06dc1908571119a01dc0c58adc806700cc0e080130f4201ac09c800b010e1ccc18c8d81001206463d088a7064607d46e18eae810f004c3d081630272002c45383231b86178c94e8635057207ec73e40338026058c167806b0412002c356819103460b3c35681b10ca215e480a81ad064e00cc0d480870c421ec42a2916c810f06c432887d30faa15e44dc89a320ba25ac3978431010d064603581b10ca2004c2bc820903461eac3d690150c4206b499a89b882c704e405c800a8273002c14080d10272082414081ed0fa61f5417c82ff00d606c410a82cf082a058c3288167145a04841f18bef1e7634b456e87e30d6622ea0b1c2cf050207b406882f905fe01ac005820902c6068c3c989c5046e1cb439787ab0f661ccc3c9841503222fba043c1b1010e16ba0c8c1b1042a28b451589a312b60ee41d8819110a61d9456e8489119202dc2d74237836e0854414896b12c228b411b841507720ec40c883b385fa2b721acd28f0ae230ea184c1750685058e005806b03620b3c14081ed01a20be41848577038213fc2ba88a702c60cfc2a884f509fa01dc14e83210bee17bc6cb86010e1a4ef4280911e82c715dc0e084ff0aea229c0b1807303f613f438e85550c020a74703416385fe10540b14309836215dc0e084ff0aea0bfc20a81ed061206940b1d0bf0bee058c0d6949303450c2627f82ff082a07b419f855109ea4a3c14e81ad000e253c2fb85ef0c0204340d4838106e90a7623e851482c70bfc0b190bf1a4e17c44ae8601128a1d540d4423792d628b411b4281942e002a11bc7af17dd05a6397843082cf15e482e896b0e5e1ecc3d88a7f0c4d04864ae8a2d07660ec40b481670f5e0a7c308886f0d6222ea066c1630aa1021e2448e3a80d701ac0438e3b0345021e035800b0412129c04381ed0faa1f4c06685f90c0e07040d48121253a4a3c17f81ad000e0e044a78e2b046d04860f282810c0e06a42fc81c10b7616fc25382150ec604841918321043e01dc1c2804d031607ec0da868d122208dc0c58763022e1b9c0d189c5036e05d40f588748243045c4538a1d1032208476d87030e2e116c22f829d087e0c2c1be82cf05fe002471581d712aa280c1a140cd80d6002c066812103450ae645383970f420c8c49980530bc60c241484121894e129445387330f263f044e281f505721a0492e85c1088a4654190817f00aa117c0908200857327140fa8099114e1c743918ea920ee203c19192b705572a0c3c240cd801601ac06684a7095613bc2e38bd705033f040d140cd819a08de16781398346034e3c98138819b129c04381ed251e06b494e82ff000e28ac4a78f3b0d2e1ab40e0858b2146)) (q (ReplayFast.packedGroup 6 0x1dc429781df03ae0d0a183c0150016005418381a3281e22a221bcaa9150110d619188910d0e00943cd81a28813015c0054241899609021f5c3230f360e2c1ebce0b0a4e3e346ee43a18e7e3aaa1c5c79b064607f44fc88a727fe48b43578d4b08e21b1c1eb438183fa11bc20493fe86df227421a9375085e218c4c78eea862f43bc4c2431585de4db414242ef905a1d040c183d48567059c2609259003615540ec82b2850b0abca09843f0a5236ca130c4ed087d071632d865707d6217c4b141718c0238d484a931d0509056e300828481d3005400540cd8c0200f498e847d15a1029e276889715ee137204ad0950e7638d43e184ed0996130421f8009253a01ba00ac0e90706005459b88dd019a0f64183838106fa0c8c053843f1c52352c004831504ca0c5c5038094814f0c1c46e879b06460e0c074815b014e2d0406683d907020df43f8881b0ac215b40b8845503c607dc37b8077139e34c441a856509e505c6183832311ba1e6c3f8881b0a9a0e0c074815b014e05345a6840f265e2684279415b8706005459b88dd07020c1c0ad8423087e1314191879b1a96206c2a78e1682cf1cec3fd850082b70e0c0748b41060e05345a681c51696237406683d9070204c41be815b08aa38a40f18d4b0f36206ca0788f90ac2059c41a84f309ee0c520b3ca1301ee274437c86f70c8a1a5c2aa415b86460c1a074c0cd07b20c1c1c0837d13f100560ad836f019a0e0c0e28b4b07c60c1c1ec8a4d070204c41be8323293a2d0432c83a1002a0e2c24b89d714161f5c074401591ba0e040988383060e05345a681c51696056c1b780cd07b20df4191949d074209843cd8b410cb205c41f0832f082a293439983151c52143c0eb8e3b1b1640ec9e7931d1036377476f87df002a130c5f787d31b6e28b40b3834284c32d0432c8415167a09841ce883526fe2aa42688e3c82e352745a083a9169a1fc49ba881b08aa15842a7854d03c61be470b89cb288a2cf20adc307070605345a684150752237406683d907020df40ad838b019a0f641be8381060e0c8ca4e88dd0f360e0c0a68b4d0742107c3c5932f0d2e029c2fe84b682b70c8ca4e879b1c621ccc9708e3b088a362c0fb80ff08aa4dd418a81db02e216ec0ad41c5860e0e0406683d907060df40e241e98f8648bc2608076819b0e0c5a280cd07160e0c18381e90fbe184ca078b4b0f9a22a400a4285807a1a82066c3070f420e0406692e1060e362c07a80fb050a07a43ef8383029a2d341be83231032206c453889d0ac22d045a58835141628245098cf51942274442a86450b962bd42538b3d014e3c5c2ab428583d21f7c0668307070605345a6838106fa1e2427992e11b1603ec07a8b450aca1ccc95a87650ece2d0425380770646206ca0781f720763e342a784f70f0a2cf4142855702c2055c51685bb021a28f46f0855483d303341c18381060e0df41778789086e13cc30381fd25c2362c68c80fb01ea2d2c0f485c6886f0bbc3c480cd060e0e0c1c084371696113467a88550c8a04f425584f325c2362c07a85cb15ea129c5a285650e6601dc3b381f702f2154400d81cf03e612ec94e8adf0e9513ce1c5878b0741127625592e11b160cd2226c383029a2d341c08a2b10d21a5c0538fc90bfa1e241c18381060e12dc5a244379b960332177c2ef106a28246508383029a2d34435840f0b4d0bbe41a8a09194203341c1814d169a2d045f78b3705de2d2c1f9886127621472177c383106a2824650814d169a2d045f78b37142627445058cf5019a29341c0813110a221544358e1f10d23c942928645027a197c20d81ab0d2e1a9c45d88fb15ba1f642a88015071606049f78735008d07a60a68b4d24ba0c74322925d1b8e48d459b840f07de11520c6cca11cde3c1446040cd86de0c1c1c1814d169a0e04098837d06460334a4e8b41038a2d2c32c88551442286c5118d311942274441a90030f12159c34b80a7031a2cdc0f484551c52078c37c85611036352c5a241e9860e0e0c0a68b4d06460e04207843f246a1f7c40d854d1c2e2d120c6c855143632847928a2313a2256420a832f1b8e3c1c1d887df05de206c45d8561121e1be40c681e8838b0c8ca4e8b41029a2d3444e8e2508be19140f18a0d02ca1dcc59b40cd870605345a681c5168210dc5a58cbf07e62cdc20a844d0f1220d49978a0b0d2e029c34e895b096a145c0668f06889b22741838383029a2d348df8f110a5a1f7c1d0886b145a34c44eb838b1c762d1221bc36f070607145a08307029a2d34191865910aa288450d8a231a6232844e888350f12159c05383a1060e0e0c0a68b4d144234c441a878910a20e044eb838b168a1ccc24e844d086e3604279456790d2299c37844f38d2e1a74279449d86461274788840f061a352a0e2c36f07062934183814d169a0e042d388a703fa103c2048b4b093a1bbc42a86450a4a198c101843f226e2cdc98b8567106a4cbc5058a0912b6328478383b1215a21ac69681c505de2b022b3c3830742229c18387890f163c445a2838b1a961ccc71d844502ea14149e78342893b288450d8d31194220d424e886a896f048c02285f0877b12dc2ef42b380120acc1de455b82ea15422abcd5d1aee103c59b929d08a91486207841508aa4a7417f45158d0e009644883231e222874012431580121e846a58319062a) (ReplayFast.packedGroup 6 0x63e89b8015031e4ee45ac418f831e1c9c0eb8b10831f075c58a40c7a26e00542bf80c7136a063c9f241d1a67a17920c7c94f204905be11d823510ca02ac02e8015041e0cdc1d48dcb08ca04ec0e8818f107241ac0b78b3c83a3372c055820f08ca08ec0e8418f8d5a191c41c874f192a282c50488e5031e24240c64337841e219402e8015046a02ac19b8b8d29662d4a19bc86500ba005411a820f042e44dc11d857f0d5a0cdc393927a866f40445ae41d197522eb4393886500ba2d041938015046a26d450585bd1075017644e840300ba0de450681d106dd08ee11a917d002a285c05586711b962e043d48bab2686404441c8b5b0c7a08ea186c7df1f0d08d603d800a83af105442e40c78d5a0efa055c32303de45f405587a1237e031c0b2c89d1dce510a063c89d0f4211fc499834b018d02ae6e580aa81970f6465f834d0a2608ac2fd40ab942e02ac0f780cb267a05945d982cf177a2ddc5c48a971cd22f2c5a68a7d059e005441d8327141634f465687d118b21f3c11582a90cb61a0c49b89b482cb285c0eb80ab113a182c0b28e691e522eaa0ebc00b0197285c05581ef00f639a410780cb17662ef45bb8b891f7232b4505865c819702ac50b820f00f639a43d481ef01962df409d869d18ee4cba065ce69002a20ec31e8baa818f0c8c44e85e3237e0c2c2b88cbf13fe1da2055cdcb046a19c406380150cea02ac5be8b8902762dfc5c18b6516a244dc393878b107240448cd86a90aea0baa055c2350cea0c8c3cd80150ce2031c44e80ab237e0dec30991f3226e1f7c6a581d7061a103c0658b4d177a2ddc5e5872724d5032e0658217975252cc5ac40cb8af2032c39389b522da282c04f90a481972eb45b8878b1e5102ae338820f002a02ac5d48b1101962d0a055c5790156085c5a085b71671085e00a8579064e49ac10b8758846b08d433f92a90ae21da211ac6790f36005433880c7113a19d411a8b8914b22cec09d8b7f17062c2463b8b65064e2d44393878b1076282c5048d3d1a8a26d46508bf50fa235442ba8e8f1fa240940868259029e08943ae88d710de123c34b92a90e1a17c211ac679002a031c44e8235177a2c445a180e523a62d6433b833710b116363cd88291bd6252c33942358cea19e4338889d04e208d42c64679873e0e2a33bc79b133e26a45fa894b204a19ce95082590ce508d600a8579015619dc11a8b39042e0c9c3ac42358af200543c5809f092e282c69e8cad19da1f3c63a85a924d6194c11a4677968e49ac5b840aba1321c9c5b8878b092e02aa33ac671001519ce112814e8ce322747d2466f872a07dc07e81608cdb12940bc44b18a0e12c2335c38f221d0b4612d82d0850b1cd414284ed112d19a621e851a8ba708ac6fb4595896a0a841f9412f8ba616042c1812e8a6f162c2ca45178c8a15421f9c4dd0aa20604004431d96ae2d645a88fb9169d0bae2e78a09194240445f784150d2e0baa18ac4b50aaa15445739402847738bc1f985370a2e01dc157831d04760c52032c8310986019232fcb910afe51921abd0cb06ad197600a883a87070e0c3568415064e282c5048cad12b626c4676862d19422fd451a8623087621bc94b81eb15321f841ed8aac8caf2c0c58e8fd71671193e0cf86668c872cec2bb8b3c891f1d6c71f886288cb15e446841eb82363782008cb3b167a1ab40084111809a10e40a081eb022222d2121c579195a16ac2d48c191362090c2478464848715e465689b1183216ac4588243121616ca31fc8ad0c7d190634f8cab0de518fe47a88c1023e2042304c43106a206ee3a681ba8bb718242ed463d8c8e18ee34e857914121d3c4f646378e960c6456f46338fce3e8a317c3d9090912b632b84ac831f15e4656818e869315e4671864718290cb634187d1195a1c9c9ec8937136a0cb421585ad06924c9a0c7c9b10b56063c89042eb941628246508bf51fa202f4086813105d500b63e287c3143e4f3c7fe402b805e00ac01691e7149918a61ae8a4c8917346c52e417d8926122c0be86108c4f1f3c3e89031126e1842195c2310af21c9c41d871514160cac1968d3d195a1f443ae842b0c4715e432993c08c3f140c403461d8ad6245230cc7931e71185e5c1872716fd18560c085050aa1183e35690108c0712d427f85ee89a734f465689b509a6316205aca350aee424c82c858f1a2e02d22ffc577002117ce28280088bdb1adc08e91148aa70adc037433589720cd2018c32b006114262a985088b7f08ac617446b81b20752006c00d08d6278a26ac7e71b4613522decba90f162daa2ddc5ef0be2130c2ff92048b5f130400d80e981d206049f745a782f612ec2e585c301fe074a0d7c5cb1fea006a0d2c4ab035e069425d85ca8b2b233c41844bb803612ec2a845658d321a745cc45578f162dda2a7cbb31d3e2e622a6cce317f62e321b0c36100ed14be6da8bff06d114a62c592f68a3b1e2c99743bd8d6a0ef2287c1fd0c0e10320e5c1cb243d140634e904a81572c54055838f226113ce00a883889bb13b42aa44d183da187c5d8447d89ea058c94783210546117a146c053051911be41687430e82265a22ac4c10f91113619d836501f63ab4a3f430786c620b4417876b279e180a0ecc01b0aaa076475e41f1808e2fc2074c2411c6a060a00ac015060e03a43f381a283af07c419188212886))) (q (q (ReplayFast.packedGroup 6 0x296459193970fae30e417380010c222a440288d9b117502ae0e880150156004409880f10c0208d42d1883b1416059400382d116b209b40dd42d183a2005400880f1015608d42d1883b141605940038a111b061804098826d09fe12d430185bb09662d3c26f85611875059602e8d45195a34f45dd8b7527b2059211ac7e70f360f041d080cc82cb01745998f33149e3164842848d22aa1494169843081e3074400a823501e22ef45c78df320da17b441c8a0b141232b467a8d4519422fd473792430da6120450040f1846a074400a80ab0fce18a441c8a0b141232b467a8bf5146a1f6490c816517322a3c01c832720da25940784165914e3e1c41c8a0b19ea48643ec8a0917ea32846568d3d0b4605949ec803909020a8c5928b67046232e42468430854720e45048a351942366c139423580ba074400a8b9717764fac1938b7526c21e2c04f93ed141632b46a29151136a16b43948525270a10c20e8c05d16962d345a18a4d002204c42798a0b14122abc5fa81d10c0213fc25a82070b76043400a940a83a3017451a8bf5194229340988b4b169a33d46568b3d0c86490c6cd8039002a2ce43c584970fb232b436280f111e2295c31840ab846a005400880ab00260742136c8390c5208be5578a0a83a301743008bc9177606140e8879b02462dd4022926b040f13fc25a85f083a301745dd8a790c020d9c59981d106562d840ddc4ff096a16ea055c01300ba08d45cb818520d9004600880570016004402b818f019e02e402b814d0af2004c02e8bbb030a2c645b0838f01ca0ca43ac4011802205ac0d681b1035202ac3f381e51952087c4538f868157002c008c05d002a02ac0088a5916fe2c245c3832716ca20e43c58a0b1a7a351400387d91ec62d4409d8b23272e1f5c05692b9091a0b420c7c05d25bd004602e80ab002a0044103873b0fce063c5dd8b111ad203947b8883907be282c5ac8cad245e1b9471a816309fe12d42aa84cb0669063e00882070fce02ac00a822f031e2914583809f1416001c55780951609063e39d80e5002a18a441c8a0b195a33d46a286e50fb248648b184b510620c9444281bb031e15f449b84990c2219842d8422f80ba1f9c58c936116ea0394654809f1666282c3cd83c1074232b47058da3007a4c742c285b12586152428b420780ba0b640558015002601743738a791792061458c832701ca063c2bc8b75013e282c6568d450f9e1f44732864f10e502ae02e801500221b9c5a58b43169a2cec41c8a111412360c5fa82350e761f9c3eb80ab0f360e846d18ce1263a09643769025166d02ae59c84970f162c0c52685cf163a195c2169067096614e44c989950f0e25d412c84bd257215ec11794570d190046008816b035a06c40d488a700161f9c3028ca903c9004602e801505461f9c00880ab17122c245c38b79022e20e45058a09000e28d45a88de1012902ae02e8011002a02ac5348bbb040e2ef2055c011054600541368b1b1fb202ac59a426d80220a8c45387e71f0e09b2008c2a3002a29345a18b4d16762c0c59e8643107217b4504801117ea38ac59b830f8fce0252151c05d046a4b7c00a80130545081e5888b8f0aee045c10342a380ba2eec0c28b1927d60c9c0c74237830208dc8ab816284db017477285a319ee0d5c41a8a131a6a4f0c5048a35194228446898a0b195a059423487d9007252b411886111b36348417388ba847701747bf423580ba450a094c1291b6e38ea10ecb63042f2c145a9820f822e378202eca1700b9075e151845a83a31c9c41d8a0b1a8a4f643138ff8831f03943ac40cb887e00240fa8458818f08c43938d3d1a8a1f443ae8ec906a212541ee8417208902ae1368d45141644e203ec78f03c901ee5fa8e2a80bb45f402e807b001601766e5889d1a16017406380cb00fa22746859137041e005402e80ab03de322c61894b508ca19141ec8cbf080a144c2988b5b031e1e2441d8a0b1a8a26d4596941120260d3c5c0846702d22dc20c7c765290a1db2055c18f01962274685805d0c3202aa0c7c0cb113a18645d540cb9b96032a0b7c2171779032e065820e82cb440411888c281ab1a9c3f0904a8197005402e80d508ca032c4c18057226e05948e18eb90e121fbc20784290dba156410e87891076282c50489b517ea38120b2d281267a2f8206ac1ef0197227400a805d123220e45058cad1a160c7205bc69d1072282465088690fc2239450589b10c8e15e494691210c421d3c67680b709e22b12063c14d233101f644e807c81572f149518b5a80bb285c02e87a1237e0c8c0b2405d942e031c055805d019607045cc8b8f167a033c6e5805716f241ac9358b6680bb317c02e40cb818e083c065857f113a02ac00a80d502de260c89b818f1d721c241879486831f4cf47348be082df035400a80c7041e032c2bf8bbd17962d341938727136a282c2ab883a81ab031c10780cb0afe02ac167830305ba260c21a80d48197015c36b40c782de474c0b788650702226c00a80ab047608d489b80c714ba2e3c5c98b5320d62cf45b38b0b0f1620ec5058a091a8a26d45fa87d11aa23f44747818f08ca032c6b9418f8182256c6e58f350f9e4f642bd849e818f083c356857f047605bc055886507020c8c44e913703a21e6c0c78ed9018e12cc12c878504aa1f7c0fa916d2552103c2b88cbf08b5) (ReplayFast.packedGroup 6 0x1f5c3ec8a7d02ba1c0449f8a111a2608c42cf90d316ee44e45058d3d19ea1f5c3ec815d10be243436289b11a8a0b6c118848d009a00c400081d5069a275442985b2827b03b400885a3106e282c5048a131a7a33d46a28ca117ea2744015813d00261f343ec87d7000e0574240873b0d1a05c458f87e728ee425471a804715122304134840f0a6a00240c78b290c96400a0c7cb2100b22c94209803d03ea049c0f041718fb220dc5058cf502ba1f5c380893f06221b1434687cd14122fd46508a111a2608c413c8eff28ee096c42988c113aa1ac44f6413d80ba20dc5058d3d1a8a00ac5048bf519423ccc1939477027a24645d882f30d3a1f3c29185251ef627b209ec05d106e282c6a28d6d1dfe066c1698a0919422fd4a3b84811666284468980c716ea1f3c291851f00b22f24544842d172e1f9ca108b19079a05c2063c05d1a8a34f42cf87dd0e021b14393893f21a62dd4246804d00620bcc063893881db2d34076813c82cb14142ad413d82ca3242076c05d01da0c8c3cd8b4d168629345a580130fae37743f38561245a2d0409e869d031e1e2c59c418f906e33ec5048a131942274479d86f5032e28e2076c0ed16862c7489c8a09169a059602e8bf519422d0c5a580130f9a1f9c04a8b37226e03be20a859d0e2103b602e8b43163a44e4698878d169a29345a5801100261f343ec87d701de33ec0768919168228e434e8eca81db01743f38a131a6a28245268b4b0b3e1b9c59c8059167a0f3407683e3032e066c59b843902e22c0a076ca3901da0b52077c05d0fce282458e8a4d1696167c429813d0c9619543628b3911e2016459e83cd01da2c0c07782d502e251b2076c04d01d9048e6508059119a469a078c31b001103b65098d351412328434686c5122223c4a4880ec80b328d4650857f17f6469c6cd805105ea1afa01cc2891415004600a8039081200e40d1805d002200e4167821b03620a9c0f68659035a0c9c02c80f1024615d40b2839f07d6002a0b2c05d0f360b3c0f281ed0362086c32c816b035206e40728e650cee0bfc26a8012824701743cd816b03da16a488289a30e4a095c51083a11b4609ec98e86ec81e301740f6821b0cb2070407880818aee10da02cc05d036207b419382cf03ca05ac10f808100b20bfc0058579061d03c602e81ed043619641818c1f038100e602e803916762dfc5c38b6513ae282c0038b51024600e45bf801116fa2d940c78057171201745c38b3b13ae282c67a87d91ed229643eb868d127a1b140038b51142627445048ca11422344c6a28d3d0f1604ec591939721a60b9c246804d11f600c4145874e8073005402e8011007229a45dd932b17522d0c5b68839141628245098cad19ea35646508bf513a2004c42a87a900ae0f9400e8bbd092648c43a790030b62039424088ec807300440dd8039019e015c2bc801300ba2dd49b081850f16027c2698a0a8073017400881bb01e239a401c8bc281e3004441c8a0b0376059400380390b7a1e2c32c87cd16ee2d3c009863b061d00e641c8a0b195a35143ec80391a7a00ac0784039904a00e20b2c05d002220e450989d114122fd46508a0b1a8a32b40dd8a7917a22dd49b08bb10f163ee40b293d90f363c940e885cf096a0bac5b081c5026208bc0369071200615ec31f422f80ba29e441c8a0b0c8a196c1968bc9078216520e2c05d064e29e458c948901ca3dc411981c50b61074602e8bb117a232847928a79268a17fc5cb41bb80ba05345a58a4d16822d3459c865910721e2c24b806d14162824509874f0fb21f5c67d8827195a32845fa89d10b62400c0cd868d230e23020cfc0570026018201cc8230e5600e2027c30f002500e639480390c11004602780110345039e1f3866301ce32ca027c011009e2e02091c13b0719018e2c0858300c618444b988c9093616fa055ca6d0095013e0088bb50dce00440558e6900c229b45b78497009e208c395872905a2163a030c05d1785013e41a8d8d14162844118822b046632b42698d83104e2ac449b80611196264c1548a41033e3dc402740f1906e282c67a93d90fae1f6490c8611126e3aca055c0111689012e1178834802302ac20480ab036206b4008804b054e0054193805d0c0207b4078821f0f36048c11a804505ba081c32894a681e301740f28601035a05ac0f680590aea208c2bc8e5b09fe0f7c2dd82fe80b31f641188cb900b21cac39481d080b3245c517404b8156070416781ad002203c40f282a7002a0c9c0dd821f00ba1e6c0d683270fce07b445381fd06460e7c9ff83971f8a1abc290881f087e01642b082ff0096001c4a7897f06e6138412c84b30f0106ee02e81e5036215dc0b581ed197206ec395872905a31f640e8c7d7086106ee02e81e502d606c42bb81ed0daa214c72d40f1801602ae05580cf029a015c05c87ef111e00540788b6516fe185c5a8878b065202bc2cb8b7881e302ac0a680150172015c06785790b2201745dd818516c22dd47238a09013d02ae02e80ab170e2e2459d801516fe29640088839141628445048d45000e344c6508bf50fb22d4409d8b23272e1e343eb8c3905ce18440788b790c020154a3b8d6d1dfe22ec06c83d9114e07f429a81590c6a4bc2078c05d16762e1c00a88391416001c5a8813b141228d46508a111a2604c45b2805d0f162e1c59d87d91a8a)) (q (ReplayFast.packedGroup 6 0x33d43ec8a6d17561f5c7b4885f0166351436280290f124a041918001001e001c3c6868d13e2247c12f87cd04ce20e450989d114122fd45ad8a6d0d1a23d442f882705822a247208bbf081e03a41bb80c1023e16242308d4d068204cc1e883d9130d000634e89d5000208bc6f140298b9e20dc5048ca117ea120467a87d914da1f5c7b4868d13e220dc5048ca100521f34133402999ea1f6453687d71ed2217c4d880070d1a27c43088907014a003c48f893d0052097c41b8a1313a228245fa8ca111ea209c72083770182047c8018d4d0266214c61640a5906e2824650869d0a021f342c3864b11ca1f942a09215014900a641b8a1313a228246508a111a2608c43e690d31dfe0b9c1338197005102ce008859f005600c45a28063175633042c580b3064e1d244da40b394da20dc5058a0919ea001c6508bf50fae3da43ec8b5b0d1a18444f881d5064e26d4392933d0e4e29cc074826701661a9c2408e408167412c90787df0166132c3e5833f056a0a820eacca10d3a1f34325826713d9018e5368bab26862e4441c8a0b1412284c6988d451942274476587d70fb22394308818f104e2a441158001069a018c3c58569032f214c8014063904e20e45058d451a623b2c3ec87d70c222a44115834d10461c044fa8a091942239450989d100c61f3413388531391063e51a8ca11b362fda09ec5470b5d00c6018802b033d03c69bd89850ae24ab2056c4151ec100c609e80310646229c076802b00222d140788a0b000e02b45ad84ab09de185407493ef0aa2006c3858503098237f2056c0ed00562f145a2813d00620044734800716b605c45898cf502ba1f646a28a6d0f5220dc5048b6f00b22e440d585f9031e1f5c3a88611015a29ca0c7ca6d0fae1b145368327136a174c4ea4171914e0e5c287929c81e300ac7348836806300ac5e280ed031e04f40158031002103ae45393ef102e20642b780f080634a044de8a0b14da28246508a111a261f640038d3d0b3e2cb45ad82310fae0b9c0b884ab09de18549f78b6f091a30e434686c5127a23c40188e3504820c440ea80b31bde03aa0c7c02b1689059e5f58076827b004c076c061005700ac02b805d05b203b42c8802a81db00ac4f9805d0056053459980ed027a34ec5b0413d87ba3132076c05d06ce053402b81851e662ccc89c8a0b1a7a1d746a28a0917921f443e78a79019e00442cf885f0d8a23cc4b883271ada414449c90450936275412d92b881172fd46508415150e21b2015c05d00562f4412b805d0056022c5e8813d009e4e72045c05d00562ef45e8813d01da00442778b770f1620dc50580070f9a2d8c0458bca824f17e4093408b8fce059c12090951c6a17cc19a402b827a00ac045805d04f6065c5dd408b805604f4045818f032f0c8c3cd80130a4e059c2b98ddc811720e402e813d005603b40c78197176200442558a0b141232845fa8b750f1601742408f251a8a173c193879b14f209c413c8b61061e2f243e780d505e6022c112822b1246053c12f826504c6277c1b982a1021a103c2fb84c31b624b0a13cc4811a8a2fbc20a8d2d151202f445d87d10f9e3544308419780ba03b4191879b17624d1441c9011141628245098d4519424f5c4e88196846701745cb8b19088e3a6c7cf419780ba21a43ef8b6114f20a2c187881b0ace08cc5e485610a4a233437b81990c21063e0e2818e818f0174223854506e500ae02e8011027a03b40158bbb018e24640278b58818f01745958bbb095613bc2d182db16b2031c009402b8056246409e80ed032e004425580130fb21f5c39d830f0b462d5c8668a51106e20c45058a0914260c946a28c3919422fd44e8834d09021a344298278832f017448c813d01da0d9c799805d106e282c6a28b6114f20c3c0cb428b80ba1f7c5b08a79012a065e5e487cf064e0bca015c13d005603b2063c095212a1ff428283f28057004427785a3106e282c0158007002212ac009873b0fce1f0c04a8ff5163e172c89b846a8057017441b8a0b1a7a35140158a09194228446898b331e662dd40cb828b018e2c62145c05d114e13bc0fe8d9504061a5c2828eff1e7600241ec863516c1031e6f782cd0922031a0cbceff033635b209ec05d027a065c3cd8bbd17760c8c13d8ba90d3a08bc41c427b80ba07145dd419780ba04f40cb825717a1049e3cd85990fce382c1e083a1258600f409385f0832f065c12b813c84f351dc80188c084af0c8c3cd81c5046b0f5c009422f942627445048ca10c96159a0e5ca35194215fc35691a71a42366c47286be838b1e6c00987e72459070e0378008832f04f40cb80ec837728242bf86ad23e227b20cbc05d220601740c78bb10d3a0c9c191879b14f220dc2808a0b1412284c3ef8d4519422fd44e8881b28ee3cec2b08b7520861bc4179864d046612fc3ee418f80ba0c8c3cd88a7245a20845ba87df1a961e2c08c88371b8a2d8209ec0ed027a063c5de4123946a32842bf812303962fea0c7c5a3002201745dd80130e761f9c59582db16b21f0c2758837141633d40ae922f212a284c4e88a09194226c43d48a69031e2ea4325869d0a020afc671862511ca00740e185630d7d063e02e8bbb00261ea492e88a716da01645c785f9079a00f48e68008827b03b4008813d06be01745e88b352272282c3e68bcb0e761f9c3e184eb19ea) (q (ReplayFast.packedGroup 6 0x1a5c0d98b93001e2cf20d9cd81096a10fc0048181067e15440d9852b01e1093e41c8a0b19ea094459b90c1049d09465058d451912071a04ac7e7012a18dc7e040f98646000400287930e6638c4222841f1072282c5048bf504a22d340038b63253a4b846c5834101f211040bb840f11a6035a128c8390316000471887930e6600c429f80f5049e05ec1dd85a70aa20a74258424f907228246508629038e2cdc5a38f090765071e5058007001e2d7207ac7930e661f9c128400583462f145d58061000a03d45c0883900024fdc5a28a0b19ea196442a83d905a632b46838a1313a21d1c7b4824f038d03d607a81a284df457c55740f581ea2f12127c7a9003a147c29186f10b521a5c2ba8579029508c60ea800716a103d607a8baa844f32b43288de7155d03d60028227107203d409d832300021e841188061073a071c59e42319072282c50989d11412328467a87a90c7a0184074865910aa159c1ec86971f5612e40a5422781ea001409d82271755070e07482bd0f8a1f0c0f48241056a13b41f881c2844f00043d0883900c2284c4e88a091942282c67a83230062196425a88550ace0f6434b814b168a071e5058cf5141232846568d07049d052e074833f099613b41a083a681eb03d40a5418f873a2cf20a5cb41033e24045ab40f581ea2d140a5890100c1052e0318a5116ba003c41c40f5800a0b8c0004005800a068a052c73510d203d4436400f9416282467a8ca11ed208c2002cbc500c2001448c800f1756000441c8b5b141232840528d1f168a20e45058cf51ed2284c4e88a09146a32845088d1314da4d0c5b78b91177e2cb4472903f0faa0b2c3c886110d1a063c0df81c7152224f437b85df044e135c86940a5829612ac052813d050a14fc03b400f968a2f14002891900c22eac41c8b5b001e282c5048cf519420d74127cf69177e08c63ea87d305021842007c00f1756000464a814b8d3a1cd4671886901eb483c20787df245e011c12785e71abe0d041f883d080fb1e8407a92e1068100165a280610002004441c8005094e12941a080f500fa2f1207ac7a110e224aa002c0051072000400883230f423b145e2823101ea12ac0e9814b0b861cdc2a3807c81eb1e84762883900220c8c11884ab00d24b8403e80f50a8e172a002c001002200141378bc510721294253801100fb0d0494e83230f42362ca21807d03060f5424283d1235219a415d426f978a00043d0803510720044191814b105a1cdc39c876d044a092403e818304de0a4e29f854700ed09be180849d01b20a8431785e082971d9400040358bfa052a002c3230f421cd476280051b164b84253826f06824a742228177006a0f44029843d052508c641c807d80622eaa008c90116b5001639a802080030004002805701a100161a88011000a00040b581ed038a01f410f41f9a45e0d520e7d25d03fa143c94e807703f24c6c0e7406f813a1fac4c2402b864e1e6c19181ed000e10544a7837306ea308c12c810d0352053c303850f23fe2f5c95740118002002c000806f059e000400281ad00220d4414b87e70e761ea40e0816b03da08540e2821f046200ac17f922f1c6a1f0c92e80fb1fea0c9c2e580d90396358a14bc005000206b4008835705fe1f9c39d816b03da07143e2821f052e290c20a894112b2459a1abc4ef0149075e453925d06420fbc0eb406f8002002c00082cf002200142fc858b000206b40b581ed042a229c0378351024e1cec3f3821f00560bfc84a8e35008e48bc01e8985004e4974224871c805708c40038be3082a249c515865510da21ac696802b0d66420c46043518002068a037c8a70bf2162c27784ff001e1c742a890b70be100160008409000201bc0e08303059e086c0d681a3000a0bfc0b581ed042a002c3e6804f0e761f9c325857f0f8613ac31089b91362267451e8a2b144623944348f69005627c485087e4800b0b3c00281ac869f23347be88ba869721b4434840f0fbe23346d183a10c220d040c1851325490a0679285eb10d221ac3538280800b00140f6406f8002002c000801103460b3c10d81ad0696003c34e821b03da192c3f3873b02d608d471a9095008e1f0c10f84eb0462009c1ec8d6510aa209c50d89690c41009e39d80270f0e0f2c20992c3087e01ba1a5c00103da0bfc0d18919046b0c8c3cd823480bb0174268433780ba157203cc05d00f1055602e8154865b01741e1432b80ba121a18ec05d15950c4602e8fdc85eb017422842f380ba499a173c05d0b090b7602e936085b701749f542d980ba4fd20c2c05d03090b5602e937c85a3017475842cd80ba3dba160c05d2689016e02e805a855f017457142a980ba4d42145c05d284109ee02e944684f30174a3c426780ba0d9a132c05d0edd098602e8a7884bf01745e441ed80ba07b2117c05d169508ae02e8b1883ab01745c3419f80ba2ec20cbc05d17a104ce02e8b74823f01745cb40f180ba1a52076c05d1775030602e8b3280c701745b0400f8b16018c074843f09d2003a015c7d912250006000802b176902ce45380f0814b12ac074806304c2006a031c13d01d24a746d983d1055e0d0403b84cb0a7e006a018c69d045d0006015819f000100a607483d1090a10fc150800f89da0cfa000c0ed00562f146608c950166209c0008cd7230d0006008859f005600c45a280630b9e) (ReplayFast.packedGroup 6 0x84412a40859982029c00b8001005a32b467a80070462122c90c8b5d26ce2d4c3e987d5107218441518a09010a0224650834e814f330400080b709de12ac00b802d1a8a001c6448b4f16ba2d4c41c8a0917ea28d489b862d014e2c7c58293e5077a34dc06d8134816f13bc45387931b2a14144e240a7941232845a98f05146a2d3c0168b5d1c621ccc22280b703164f941de8095869e2b7200bc001005a1e4c39984ff096a005c0318133051602544a08d4517ea282c7e8902507f2043412c80c10bee3e8c043814f098649046a58249047e15240b18342812b00040998793114e029c0ea87331b0212d404a83f90182354c0ad8a6305e502561948133096a13fc3738a111412360c6508bf51fa240940868259040e17dc7d1811b0c0212cc3ef8d4b018208ac43781b70f22013412e853b1515005e00b8cc080bf471c0228206802f00043738793114e029c0b280950e66173c67a8d45000e1f4c3ea921919122d3c308868d107228445048d8319422fd4a3b834f0902233400b805f10d2103c4d2818f163e1e447a8418f914e021c191844527fe07ec6ef8eb682cb08c466040a789fe13bc6ca85f921b21664103871d28a607ec7a240958b9e000401686e704be05945ae402d8f261d2c8f68684801f003c01680050002029c005400f978a2d14016800f000a0004053809514da01845df8b2d1702063c5c885771be620e45058a0919ea328451a8e6f24321f546cd834f0c21063e0308b81014e2efc53686e7031e2dbc58983f90f2228245098cf7194234d43e987d50365029e39a80e9014e10fc0e182bd27de12e430a84f5050a058a0d9d0e90d1a2444a48418f89fe229c0fe8c3b0c021c742b8856f02c64a7421f9122805b00b40cb82cf031b2d344808b62805b003c002815905fe002c0008735035a229c0f680071456105443587df126600b20b2c0071456253c194841504a616747b2801682b32d1400880608237229c27f87a1064603fc0fe8601073e1c7428d816281ff014c1158e67052103d627785f909fe0c5205bc3cf0dfd003e00781a280d314149f7400f80c20014000800f00d200445a24069914e13bc25586150062002418d843f00d21bfc100845d08ae133c94e87170e0e129c29984fb066900c627784ab0a0615542738138801f0014000800f1072025401840a396c6001c5a6403180622d1204ac323010e229c94e82128063282c0038b5a801f1e8404384ef09561cd40758165088900160078001000a00c401cc0f9001500c619180f50015003e0078001000a2ecc018803901f22eb4532819f168220e45058a09007733d46508bf502ba2b742409477119a22ec3588868807329940cf8b4100762df43288579107200e4649403b94ca067c5a0800116d620e41938a0b1412001c6508bf5146a2d5c240947700762e3402c857f1a4207ac3168ced158900ee718929d0e661e4c6c0807d0a1a10fc42284408063003c5d98a65033e2d0400080050f261ccc0188b7d1072282c5048cf5000e32845fa8a3524322d5c01d80f904a22eb45c693810faa366c24082728077067c41c8a0b000e2d5c5be8cf5243228245fa8ca114ca1e4c3998095175a06cc3ea8b8d270212041514031801e2ecc0028001006224640e38b56806312ac0008e3114ca067c5a087930e660c8c22280f5031614fc5d68839141628240038ca117ea1f545ab947702f6169c2a886970695003e0078261032e00c401d81d50c8e20e405b863a8077003c0cb80310d3a000400287930e6604cc41c8a111412360c6508bf5146a338c43487df007603043c880a3023e418c259877c8147015406081331c621e4c3998d811f46268481d84b308a601dc9268da5091231ac11585fd03ee03fc02281588077103c71887930e660c8c222828b253a028c119839f0075028e7188733088a1e4c6d183a1014500c6007822f032e098400080050f261ccc01881d51072282c5048ca1146a063448c806301f2094412f811f05820b6c1328e6f11ca366c45e832719da046c31688b0831b20e45048a3517ea328450581d5032e09843c98733012a097c0c7806309020c9c0d9811f05b60994316818d037b33b42da41b39aa60a840d9418f9412328478481731aee047a0b9c4b505d500c60078197000a000441c8a09194200c448c81c700c500c625580011c621e4c3998323088a03d429f8031023e35dc2d38062806336046a982a10ab60022007c173001e20e4505824f195a2e2453e826f1699003e0008005006206f407c81730f261ccc41c8a0b19ea09440078b8905b22d345e58a8f192621543e9834705a605a44da400f9072003c0c78b3a801f20e41408629001d0a065c1839d172509466c08a19087e088c04c8507036505ce0188001000a1e4c3998e3101f206f494e82fb25c23f046c0843f207605ca127c64b1426274469a8a09194234c434e80f710d223943a7900300061afc16583b4838f12ac2eb82fa837b0004002803101f2246441c939d233229440e340f986b61d2a018c001000a1e4c39980f91072282c5048a13195a33d45fa8a3513a200c45c482d9169a3f6445f88551ab20f946d38bcb16c61f4c18c824f037a457c136424f94fa2a3c5cc8e7f19da18b454c41bd837a06ca018c0011072284c4e88a0919420c8c3c9873300620254127813b0c5219641ce83190ace))))) (q (q (q (ReplayFast.packedGroup 6 0xe4052805f005620e45058a0919422fd404880e50fbe02dc05140e58132026c06fc79325c23f0426382aa8057000400280310072029402f88a701be06b401582ce81bf00e441c8a0b14122fd404880a3007220e45048ca1000a00c4453800f061a02de8d3917280bf229c71887930e66181c02f841f072e4b3c222405f81321e4c02f40b3859e087c0d482ff09ca0702052c031000a01ac0004091832e0a2c16a402b85fe00ac0e04067835a019c17f4039800200c40078005014a02cc05b8091036206a40f681ad1c9e0bfc0c8803881230004002800f0062029405980b70122065c5a68b8916ee19442bc8b1b1c9e376c5b1879103222cd2048c001014a1d1c0488a4d045e2ce459d86510af220e464980cd141628240cd8cad155e16a490b8a3905a605f419e872f0039024600080b30d8e07d404c80a5114e1e4c27b8091087e06440758a1901f2144410080cb07b24a742b89419144e033409981d5018208ac2bc87911bb503366f68854812300040598793114e029403e813303aa15e40318329005a097c13080b704560394048894f141628ac1fc80c11f0e0c8c14587df0f760dcc2c6867710de043c12c872d0e5e16ac30d80ff1056250414f8959077102460728cad1a8a02442d6407d920220e4528807d16a102de36381f50132229c3c98601019a1c7497f81288167229c3c984f70e6611ea052c8a70f2613dc399847b0bf2162c45387930e6607d4363871d0be249743b381db275900c601881a2810b05c40598055023101f60888a0a80632f145a280b7001e0014018806100fa20e4505808500c200040c88839141633d40ae8a131a6a2824650805502324f0c06f8423032207d445380a503ae04246f8411983ea229c2878895039d01f6007803100c201f441c8a0b010b29b45c08227172101f6007803100c202dc002800100fa00040598839141628245098cf5194234d40ae93c3010a037e5c88b6f177e021e0918adc810b1cd49f780a5010a48bc3e1869724ba13e409c407d914e021c03e8323253a046434081fb13de037a08cc08700ee092415c40df86461e8404388a70012037c2b78bdd252502ce453860702e207f42878055253a073c31a8321062e0022018c0b7001e00140188423006a03ac0598060822332b414486e48213108c0fa88a70ae202ee94e80ba81d71b1c0fa88a70c02049461d871d03c215c40d38336806b1b1c0fa88a70bf2103438e844f1d5d00c603080b7001e00140188035016720e45058cad1626297c5c04085a7de002421f831b016500d6453860103fa171418d863513de0f646e191250f1204da018c5cf000a229c00081ab0bf2133c075810924ba00d41908789106e2824650811100621c4c9bd87df10d6103c0424111914e07f4a4e863508b6002401e8a6e8213173c0d585f9099e229c6c887db001210fc18d8151010903ae2e781ab0bf2133c45387a102e200d46c881090fb610fc1a087b707a1037e3d084450e6a178a05bc1590345019e0d881ed1c9e06a201ac5f924ba0c840758821103228742f180350e263e64185805308ba4eb41488200806b497401a817f25c2208450e92050dfa35bc2fa40318402117a00bcb631636393c5c4400f800a00040078031002e00040078005005a002a00bc001001e0014018801680bf1ccc1d2403180be00c403380a703ea14142118181046e07840958340814f229c3c98d4b014e07ec05b4067914e017c3c9873303fa029c03384f5112a058a033c1810a0a09f41a1811900cd029e45387931a96029c05bc817103215c4a5f40a7914e13f41f8820302d902264538087253a0e5a018c8a700be38c425584ef011200c494e8615087e352c004814506360216100845680bf1e4c39984ff096a360402f8a19010a060430a82f109fa1f9c0f440858f261ccc2c9822280bf1e4c02f87331b0212d427f8d530012060430a833f02c64f3c80c405f896a13bc2fc8c270b85005e00b818d032d005e0078005002e017c59e8b37000200b45a38085160601ee03d8838810b2cf41178a4d000202dc59d864310721f545058a09195a33d46508a352486366c13984150fc621aa02fc0010f261ccc37385cf00be2c0c41c8a0919422fd459b9137082a461c4634017800a005c007405f896a180402f40178dce00040168017010a098408f806304be029c0ea82db0266037c115811101820a2c33b8c1d05a209ec1ee83db0926199a088c0e5065239243c88a0b1412284c6ed8d450c5a28d469a86e90baa483408840df810a000400b811f005a018c05381d502660b6c194825f04c21b9c06380c107f2282c5048cad1a8a18b47fc8bf5146a40c4809872f00a2036c33384930b5a037c7e89025115a047412e88c081b738dc71e849302d1031e099806306520004016825f023e098445387930e8e09c41cb828b07b23e9c06d894f135a031c7e8805104b204740a782251d9225044ac8e470e5a1cbc55640db865235144ad862d19da3b241d888b9058a3342053c11f114e00043c987331c6213bc09980890456029c72480c1088a07ec715820312aa266c06d86970a0a3e7c6a580090966472a06dc4ef114e38c4399844503f6080c19184ab0f2606942a8855508b605d414e88de814f0004044822b023e01ee03d8a08811313bc25588a70f2607f46ca83c70dfe080c2828fc1098e) (ReplayFast.packedGroup 6 0x19a072c0750e6a130492c40d3906e28245fa8ca1141633d45ad8a6d01a5030e9e780c3095102f65048bf51942282c20a80bd17dd03760008075096a1cd4260944b24b20a840118dd31b6e155206dc001251e01dc078824d00020c1c1b540d397560edc8608f090d4e0cbc5f7918711820b0c35f40c780024a3c03b80f1049a0ba4a47876d105a0f1425d40bb906e017c05d80c7007b00042c585f9226646ac03a83ff049a229c19085e705c251fc8d493cd06e21924143803d0ece17046c884432345031e02f80a9142634d469893c3017f2eac01dc039007502ee41b8a0919422d6c02f80a901ea2eac7848a0b19ea43045fa895b076e1a9c197841517de461c85686bf0fa63902059d47f01264f32054c001072a17f4574409198de38aa03dc32f106e282c50485d11369017e5da8bc500f6017c5ad8b91170217b41978415107249f450487270e4101ee02f807b16b6183c5c8407b8002017c255809109de51f45ad8b9100f62c4a048c05f107202265048ca126860eda02fc06100be2ed2033c415065e32845fa80911e75017e5e280670dce017c2e78a6d16b62e0441c8a0b141232b405487d901122aba054cb5b082a0cbc6508bf5076e02468c38d2d0121029600088a700260e4c191853d08fa4c3c04240a380721bbc1f486e480cf2ed45e28839142627445048bf51942282c67a805f16b62eac5c087d90cb2430479287d720060cbc03340918b3a239a044c5790ca21b9468b80dd0031021600993ef1039020e0008247047a49741b0407d80020c8c1cc83930bf20fdc1bc88b30ae219f417281f51b224dec7cc828c80bf39a45e288371412017c5ad858b0bf2022a02fc06100be2d6c5e289bd141629b45048bf519422ed467a87d917560edc3eb90c11e120cbc8c386a71581017e5ad805f1cd220dc5048ca1178a2eac34e83b680bf39a42c5801300020e4c5e28a6d176a00043d4883714122fd4650859f0fb2017c1ec83e308de20c41928bab076e1f5c78486a700cf461c720405f906e282c67a87d914122fd4650895b19f6149402f90c10e020edc4fa86a7065e461c3f28bee80bf19940c98f0680a3000408085290a7e151c1e4403b8c96183201cc345000100c61f78edc804f4e8c013402b837e0eba012d0d1209500866838a58802f132c57740158c2a136c00440118d6e1064436400f896a10ca000c0150001001e1f1865510a900163258b7c800300142048005001e000404180608003003c002800101a600140a680070022033c02b8a6d177e2e045968651064e2dbc1fc87911416473c3ea8466800f005c002814d00ae033c0088bbf000e29b45c88b6f16262cb419381171c921e4402680af1412284c397872d17ea28d469a91410cbe0504054869a800f00440078017000a05340428b5b16de2cb400394708023003c00086e7002e00140a680cf0056004489b8b5b17222dbc58980070afe045c47e894f135a282c2ee91410a860454424883a80231e840c88024801f005c00280cf00020044007811f03aa067c323869900c21fbc3998793134212cc81e89e4801f005c002814d00ae033c0078005019e053400b801108ca2e043288cc304d9004600b8005019e0004008806113e60cb409980c11336486a008c017000a053402b80cf0022003e69d800e802300043a38005019e015c0a680170062004401c87a1084a224402b8021004a0f3c41686eb10f100e65968a6d16de2e445d5800d07f100c65d68a711726192c34c857f1072282c6988cf513623b2c15f86210a320072015c8910f420c8c28a401783de0012007c839141635140038c8916ae2d745a9800d8d3202fa002c00f007200ac232800d032e0b3c5a68b99171219440028b1b0c562ddc08b84791bb626a42ee890509b219aa002c00d032e2d340078039005611941938b89059e039c3288a7d002e0ea40008031000a022407c8b3517962ddc3c883f9239e282c39787d50485003600b83a9005600e4007803b001a07b40d681a90362489c0e0400d88ca024441c86290d5a282c50489b1194228d469081cb1b362fec4728de11eb200340de88c08077005c0078039005600c40028001011203e4005846500760984117811f03aa030412f83270d5a04cc3c883f9239e282c5088a090e5a1cbc6568d4513622fd451a862308764a5c0f58051081605a445688c11eca097420d8f4705320bda01dc131107218a41368a0b14122cec01d8b82802f00ac01c800f00be019c00b913708ca20e40488a090d5a0a0c0e5405f80020014018802d001e00e4015805f00fa065c1678b4d166a2d8c0038a0b07f22dda03ec131226e119403e81ed042a06b40f2821f05fe06c40e0820907be105432886ad11aa3e9c07389a3128a417490b835280fb119403e8261045e018c099811f03aa030412f838307f101f6136807d1675017e0008005006200b44539137001e00e401584650f260e5c9ff83d9081e017c0cb8b4d17322e245b18bcb16ee1944003894f1f5a09640a78225069a25044a489591c8e32ec8b3829b01b5017e000802d001604c423288391416017c13680c7045d024623281c1023e2cf45858b790ca2330a02fc2311675005e0cb8017169900ae01880011c6200e400288a7014a07d402f802b0322108c05d402b8002001400780310072029402f802b01660004002800f0062)) (q (ReplayFast.packedGroup 6 0x3f445f78f3b07c634b43f181c9158100fe01c8b51007e2d4a08cc0010f26395406b811502360aa2056c001000601b4718928f0f2602fc03b81030676035c41c8a09194228d405640b18002000c03687931caa035c05840bd8f261ccc3b293cf0179035e07287930e66224406b83ac81630004001806d022a046441b8d310f2602c472a87330eca1224094806b036e048409584651c222e240dd8b78825700040728793023b1ccc98e811c82431494328885317062e2452c8b5118ee1f541978120825320dc00290f70221049e207886d28a9046641b8a0917ea3284505895b195a02c4001806d022a1e4c399876509124f3c05e8119023633ec1f1812300e209e499c8bef15ba10547e8832f0f5e241c020412380021e4c3998e550972039408ed4932305046e3c987330eca4f3c05e8311267e214c20a8bef065e296a08cca5116a22d7415487d30faa037a05ec7930e661d9405f88a700d614140fa80bd283201da06fc039106e282c6568cfb07d216c206bcf5504d102c600180b1106e282451a8ca1000601b4056c001016638c49478793017e01dc081833b202a4b84a3f93cb1d320874056806b24ba07ec18240ad80021e4c970947f279603ec05f8e3100ee040c0e980ad0b8e069c06b812d0136026406f87df016e153a059c0011c624a3c3c980bf00ee040c19d80fb202a1ccc059853f0b9611342e384a5072a51fc0bc81d301ae17a48c141158f2602fc3a58aeb0c6501b60368012821700044538395051e07f418d83210406116400481db0a0a055c13e80fd23f503fe000879b083e0e4c97792f90bfa0e2c0808531096e0b1c7398e970abd03d65a78b5104ea2d62036c06d0006042c07a87a901fe11947ec85a31076282c5048cad0212072c02c8b67027e2e3a084cb89152e1d7c5cc405996ca2e2402c8b7881ff00040018fd90b4601b408580f50f5220dc5048a1317ea28d469a80ff0dce0e640848b6316ee2cd45cc8b1b0afe0cbc6ff8117022a01343558d3722822c02084ca3517ea3284077821681ff20dc50989d1141228d45fa8d3101ea1ea407f816f049e192c2b28ecb0fae29f45b18b990fb2390c379832f0c822ad207fcb8d16d601645d9406d81ea000c08580ff0212168c3d48837141628246568ca117ea04642bc8651023604745de806d16ed047641b8a0917ea3284077411b969e30845ac4119971203bc5a841119712093c5be40058ca20012084c7e70e761e6c1918d81245a149c96240ff800603fc3f380010b161cec9a087c50fea24a420940ff8b161cec3cd8323024e36046ee85270ae503d607a800301fe1f9c39d87c30f8a43cc494878681ff3f6400140f98fce3f64061c0010e76030c3e282410df651fc9e68103055a024a07ac001000612d43f3873b01e3090428540ef865e03ba075c001251e0e541b580f301fa0ab2073c4b50fce1cec3cd8d530742382c6d182a125861524a07833e81cb405400040d3800212e411e8462818712ac39d80750a8e0aca05fc0010e66523a05ec1630a0a0c2205dc8a703ea141416b40b180ae168400940ad96362c3c6bb8b0a80d315e49034017a5c207fa001c00300c100360258b808007000400b82950086000400b82950006015c0678a6d16b62efc59680ad16260034373832f16de39240268a0b1412284c5fa8a351a6a01a45c0803d17223bf432f8117022a10443558bd280d332b42bc8ced0faa0cf2006c00300ae2efc53680cf175620dc0068069172102b60008891072a02b40fe88af05be4d22056c13100ae2efc53680cf175620e40068a0b17222abc0548b8080e7012c584406983de000a02fcc750095005e2c8800380c2000c5e24011800207f41ca860102bd000e0018b5b00be1d1c008801700d2119441c8a0b141232b467a8ca100e202b45c086510d1e1bbc2d48523003901c62458a5880d3000402f88391412328405b87df00d201cc20081030d020cec07d85cb094a51fc9e68761106101a600088a700d2129c252816728fe1d8c9e685b9274d01a600088a7044201a432485cb0b924974386911e80d30004110876b049a497486440179072282465084150a990046000805f052a010c000805f00062d6c41b8a0b141233d465080d30dce019c00b8b8107361a3c2bb80110e6a01a403980710186374c25c92591062132ca3f406980021cd405880231ba64f3c254852d0a621f0c034827c8163000439a84b901ca20c403b832528fe093405884cb0c8a0762008c57700222efc5f787d50fc609ca00bc001114e13bc00b80bd0166008c6e982450e7251fc2538d5f18aa4a3c19082e1054a02ec2b780090a0a473205dc8a7223e187c38c40b3800212ac27780bd017602cc2e58649017d02ce00084a7094a1d8c05940bf800213bc255876b0b960a1c049857109f644ea05ec00109de12ac0fd8401020606d42e5833b0cd902ee000919525c220b439c864913b2172c3b08c54802f000427784ab0e6a1b7c26d87f5099a005a001c0010006017c14a8042803b0f8430882fd0039010e5b787911659000e00080e7017620dc5088d83141633d465685cf16b6017c3a3829500061b9c5c0868f0ca21bbc2bc83e1008638440258523003a1a348f88977132a2dbc59686b10c39000e5098d351a62173c05e8003017d02f65048ca1015a02f2073c8371412173c5ad80d30dce) (ReplayFast.packedGroup 6 0x3e8a003c0010082000c0318f9d002e0e640fe88a700aa3754028813106fa168c0038082802f000403180031f3a01546ea8051001e0df4024836d0082008400b822d0cde007441a87890b4602fc72a80771c76370425180f303fe05841e9844a803b00846ea8a0919420e1c84540178002000c1be801d0f263954718928f002d007600185a3106a007407c801280c70104007800306fa018c033802301ca0712033c001114e0c8c3cd839927fe27e4947857110324fe46a581df04f9018e020800f01ca095c0cb828b01da0b0428e813280830004001837d00823e746ea805500a2018c45381fd0c02019a031c0010082003c03187931caa0472031c0010006010401080511f3a003c1be80491baa168c41a801d096a004c3f380f080a30e1c06040418002003c3cd83230082014445380530a7a2082028c0030082008c048800e808b1fc42b6881a8083003c072800306fa010402880451fb208ea022c79b00060df404c8063024a01149028d4b157d018e098800306fa026498e80e504e20244031819f051603b40ea813305ba1e2c4eb8349265e284450480e70d2e1aa46c18ca104be17dc5f788cd0966232c91e40998002098c66d409181ca08d2028c0e501fe0142043c4a31c7500fe5058a09195a28d491b803e800f03d441a8a0b141232b467a8071000e2abc5bc8b65010e0162044caaf010b00ec5be406d81820e441154023871208aa007c0610002000c007802300da02147ce81310732010c006c835141632b4038800c810b00040368023001e229c001837d1f3a37540fe80550086020e03d949d08ba0f64947840f094215c46f8932e80f700041cc831b064201ec0b1810b275209f203dc5030be501b60018153000201b414a8023001e04c41cc93ff1cd2103c5e2932f01561ab45bc406d80020a54007807b00d901f6000928f07ee0fec9ba830b088501b60008323114e014c29e806d014901ee00082950646008c00788a700060df41cc89f9251e01ce27a857104fa01b628280848047000400788a700060df40118f9d1baa18040fe805500cf057c09285c50636117c22e83d9251e103c250912480470004007800306fa0a540338041004601b42bc86511cd23844017838900e501b61c48b08804700040208323114e162c2fc9133010601f4146937523b6278401181f5081a0b22020c00127fe27e402081df085e4a3c2b88e5080cf000414a800f00060df427f804100a60292020c00106b227e2007c00f0082000c021883501123752020c001001e0a545e28e69011220d200ecd3101ee00ec1c88a48801f000c0078f9d0262010c41a8dd5004203dc00e4021870e2ca200ec00f00063e740218835141632b41be8cf500ce00845ad90c100821d1c5048ca11e12402c34b806d0c7200743e99424803b007442a406d8002000c7ce837d0e6a037406d928f1f02091404c937880832eac00780031f3a010c41a8a0b14da0df467a8067141232845ad8bc520161a5c009806d0fbe0102036d15d012221aa020c4b5008201b401184c90bee0494a1d406d896a026403d87c280cf000425a8055015217f48f492ef0142151c7fa8e730135003e0008003052a054c098800f1cd229b40258067178a31dc03640678002173c001837d0356019c2fe810125de20b41638ff501371764009400f9756000414a8013178a000414a8e69106a282c5368a09194233d40078b5b20161a5c353809b013a1f7c8ae847510d502760008743004612d402087c3099213042f785f7251e0524944409b800212d404c85550c8a0b3442a83d924b220b43a080f32765026625a84cb15ce038203dc74124020382020c4b5013a13a4276804109b9003e000829516b6000c0288c831f9e28246508013001e12bc03d40918d4e11d203dc00128fe132c73d400f8002025c2a382ed001d01b61d58b7c80cf00042fe809723d214c49774041859a4aaa01fc001073207f40ea815701b20b9a001c0410006168401f806300820cbc07680cf00ae0614099878b015e07bc08f4041807e065c001806700820a2c000879301ca3954937811d023d010601f800300ce045412f819700c60a2c197813304c2039405980c103aa1e4441b8a0b1412256c6508bf51a5a2fbc8c3859d204a3f4443e88c104b624344a180410f7224e2033c03f01da065c031806d03aa04cc3c5809f141232845fa80670af20cbc07787272335019e0768133013e28245fa8ca10f16065c04886e700ce03bc393807a812303b40ea8133013e28246508197033e3c240b9819f194203b40cb8261023e0b046ae80b51cde240a036c03f01da065c03181330f1620dc504828b00da32846718bfb023e05540d5808a80db000401f80ed02661e2c41b8a09032e018c03686e7073208ac048806680db00fc07681330f1620dc5048bf51942282c4ad819700c6067c784828b065e2fbc0778fd11a5a461c3d785a5008101ae00083950c0e2ba2034cb650f222c8a01fc001000601b43c980ad1caa035c01f80e5016201a405e87330eca01ac04d809902564ed4134878510721f7c5048ca1016d01a67018b34807f0004001806d0f2602b472a80d70e6620e45058cad007e00140348110807f0004056800300da1e4c72a80d7107228245fa8ca11416256c65681150e661d94091848904f24ce403887d50fa60464066803f082a))) (q (q (ReplayFast.packedGroup 6 0xc412f80070456000c69d8045032e03040368071026639245048a13146a34d402c804d114e000c028858b0bf200d41e680090c6a078c0a18439021a03642f8831321b101c6006819701da001c1158261033e01c489c869d0756284c4e892790fa2107446b4001801a03b4003822b008e00c4000811f008a01b40609139142634d45048a351942045c067819704be3c1404186e702660bd402683bd02860d3c0ca890f2921020e006811f032e03b4003822b227228246508f05146a2fd4130819f058203546ff88e5025e3e7a038c00d1e52067a018c007001a08ac001805f00ae065c01880470132008c08f8d57041d0166107811e808f003403040318006028c038400d8b220032017c423046d00860018051021500060008002801b003400940178006001c25a84ff0aa2283c56d83350bee131421f8009056203f2006c00d006220d450480030f521cec3f3922f005e008400a801700b100860188835141632b40428020805f00bc00687e70006009e39d8051008e38d401340318062004a000c58b00be04a400080ff0e7a060c05a404580060144003805f0f36025c1918045021610fc453808307a102be39d87e7245e047471a843f022601e40fc40998e76162c07f811a801b1644006801280e312ac02f80510252048437d8122801b00c404c800d000e20d400b8a0916122e245bc8a35041d0036001800d097203a4028814b00e21a5c207932f17890266001801d0062005c5c04085906a005c6988a59010a2e22018c0af00060324028805f1b6a032c9f780091c6a03ec04981210132044c37d80310f8e152c9af40cb80a203c42118552815f004c02b8013005f000c057802f027620d45048ca1146a005c0018007007e014406980e9029601c434b8126805f00bc009406f864601bc06540c988420ad407e402f800602bc09d80c9002f15e43288003075220d467c8e1114160b4c0178523002d032600e8002815f004c00180af020203cc064811281073c6c04140a38956000c02f813d012d01062a3853f0146010403b40b5816a0a4c25581ae8253017c255883082471d0c17740018a6e0002090c52f000104760f880008093012400040c5818a000208dca9b0001032606480008233082c00041158a7a0002089c24b0001042e23b8000807300e41da410982260002082c3990001040e01c8aa08203051c00040ffa682000207ecbd9000103e619d800081ef138c00040f5851e0002079c205000103c6203800081df192400040e799ca0002049c09300010386a3f800081bb44cc00040dba1ca0002066d1950001025e04b8000816f109c00040b587ea0002058c31f000102be9a38000815b120c00040ab94ee0002052d35d0001028e8e8800081434a3c000409f9d32000204ec0391471026e72a8000813328dc00040919e3e0002046cd2b0001020e6a0800080f3040c000407582020002038cbf10001018e1b4800080bf0ce4000405187da0002020c24d000100fe1c98000806f0e54000402980020ce439a826b22a62a6a00dc001001a12e4751401582c6000419c80e9001a12e400d801509820412006c00101d20adc7d5874308aa478a003c00100060674000800307da0ce40038395006e0d9456680f3094638ec0308001000e0e54001803706720fb41b28acd01e6128c06c90e726ba04c471d8043005200fc0fe88a70c6a116421185c5001900fe41a8a0b1a6232b403186e514b100a6000800700060fb419c90e7072a00dc1b28acd00ea0d8c13b84b91061005e6568cf50145001e014804100a200040018041033a00a41ca935d07da04c402a85a3007e07f4453828f0c6a116400b84230b8a01ec0038a5d00950106000800326ba0e541f6813113f204ec02f804104c2065c076813305ba067c3c589d7141628245098d3d195a32844e880790112097c19587d10f9e08941b580d90b62196c498861112224f147928d4d069d0106000800307da0e544fc805f26ba04c4020803f906a282c698808280530004001935d072a0fb4014819d00e2065c06080ed04ce075402a813305ba027c5058a091a7a32b404681fd114e0a3c31a84590846171408f803f00f50236000813303aa000c1f6819f00f2022412f832b0f9e08941b580d90b1e16c42bd857d0cb6271a044c003003a0742038c001000600a40ce935d072a0fb409880550b4620ec5058a091a6232b4650808303fa229c147863508b2103c21185c500e201ec084804b17f62de2041ccad002600840318c7514b1018e0258089171100a6000800326ba0e541f6813113f204ec02f8029107209840cb80ed0266067c16e8a0b14121e2c69e8cad1942074403c8f25003a097c06a87cf06561f441a782250c220dac32d808c80bf000419183ed19ca1094448945c8053000c09d80290083095c73440299072282c656801300be0086000800307da03a400e8bf11f5640a420784b9265e1a5c0a5401d800212d41f683390051001e1d1804a8007008400e800700060e1c2d08b2c8043001c00e800300ae0c7200ec001052a001c4f980610b22001a00bc3871645003e2c5859a800f0004007800306fa01040318f9d0092005c1cc81fd000e1e4c05f8e55003a1fc46a580210ae211b471d827d094607740798d88804300040fe94c100ee11c407e8d88803b1e4c4538fc500021e4c72a94c125d2) (ReplayFast.packedGroup 6 0x6c41538659019e0b3c098801301020702009c003000205ac00d800f0f9a08243f380130826006c3f3803700921f0c3e284c10df603aa009c01b0fce00dc024898a801f000c11a801a801b000400d80131c621e4c05f8077001e039405980a1043e03e407d80d7059e005c035800d24ba07ec0d481c10b9606d427284a502ee0bfa00bc0010036004c3c9800f1c62028407c80d7059e03ec05f807701ca087c0598017035200840e081d3022e13942e38a6b05fe069c207808c8043006c0098793001e38c405080f90255005e000809f014a02a4070926105fe070425984151409004e000840900060004009816b00361f34057820880270004010821f05fe0b3c00981a9002e07042728022802f005c00d80130b1617e407f80c50e7a0192010c01700361e6c19188a7245a20842b8807c802f0004010821f04360bfc1678013035205ac17c8023000600141c284150d3a3cec5168a2b1cba33d41b98e150fae1f64860825b021e184436289d514e651d2009c01300ae005a009c0010006029417f8105043600dc03a801b059e008405b80250c961a7479d8a2b19ea215400983d90fce173407b402580420294011c001003603443f380c28043000400d8fd90015007e00188a7006e07f4008810d024a477c2e2894f063633d48c0845e803700040d140198002000c002816b1f72268c01d40178002002a004c001000605ac3eb80078002000c002816b0d1e0862002c0010429000e0f68001800e00040028003012203043c88132800f001400080ed0f1604ca002c023000e006c7ce80210012007c00183a91072282c5098cad19ea34d49e18005003219442bc8aaf0dca16a437780e3002d008e010801b00d20002002c003003e002400a8d3b00a200840008789013602fc0038005097202b40bd8183010e031a002c00700363e740108009003e001441c8a0b022238ec65690ba8043007c0128008803f006c2d180008037002407280131fb20022007c079001d002600480010006024402140099cd200060018009084a03f407380510002001c02f805703de224400d810701f2018c0558f0100fe21ec31a949b03e5006e004889100ae000c21280fd01ce033c0008007003606840e68f1b003e061c08480330576024c055401b80a2017c22d863506423cdc03f806300f2357a004c00700120084011883b141228d4000801b0f26001c11581970006017c014820f0056047a014c1d5000e08ac001805f06fe006408f82c11c9900860008025003700240304019800e000c02f802f014d002600480010006001c0488f9c801300a4004800300be00040108837141228d43c980191712006c015c09b279500a60008009004b000c07282fb00a21e4c05f8e3100ee01e407c805f279500860048001106e282c01080251712000c02f837f17321ccc3c9808f017a2eca010c0250012000405e800900020094001805f06fe00840038837142634d49e18a091942282c67a8cad00522e345d68b7d1e0a39bc9218094805300043c98733000e20dc5048a3517ea32841408029073a1a8c7ad8d5d16123cd46ff8f9f23fa3cf2014c7d3000e20dc5098d3500024f0c00183a916f20abc3ea8e3b0912037a012c00901660002010c00100120054001401b800e2de41078b08802b0394399874b0f261f9c4948ec5061e1f0c3c2896f17be1422007c0ef019900362c585f901ba003a004cbc5106e00040018091001a006c5098d350012005401086e7141232845058cf5195a2cb45df8b91248639bc2f68117069e243ca488143009a2dba010cbab178a0e745c84015800600340008091003600242e780150dce2dbc5e28019106e284c69a8a09194228446c18b2d177e01343e9802b00421f840124021941232845088d83069e264c2b5891512f631e444589c30d72239200acbab002a006e00680030002006c00cc007106e284c69a93c3141633d46568003075219442bc86ef009642c49e480178a460272006c001000620dc5c0800d002e2f145048a35000e1e7c32f4017895604a408c80ef0082172a006c001001a2e0401e8bab002b2dbc0048bc5000e20dc5098d35278600040018091141232845968bbf009a03547928239012900365c08001000602440144009800e2c4a000c007001a08ac00081d50006002402b80231076033c2bc825f141633b465680ed0172067c02e86470fa2176c8584009801a002412f8047000e00040ea80ed002a005c2bc8021018201b489c8715141628446568d830f9e1f44006800103aa15e43738007045603b4130833106660064329842b0d1a41d40994021914e008200bc8a70dce00340c2825f000e08ac00081d501da0984001805f005e008401180c11076282c5088a131a7a32b452b8d831a6a1f3c3e88031002e04cc16e832b0c8a013452082290b5224dc4c94031995a001c11581d504c2047c16d8ced0032199c0cc80e32269005600680ed00020754004825f00b6282c3e78a1313a228246508cad033e065c003822b04c2008c79280d5069e264c3e886110cb6079c07181888013011c39d8003019201440068197000e08ac07687e7001200540188e35018201b41349139141228d4107811f01b61e1a018c8a70192014401f806e802b017c074820d002900263d4800d032e00040ea80ed033e016c31e8089141100060008047001a)) (q (ReplayFast.packedGroup 4 0x23946cd89bf17fa12b495e83fc8013000400d800701ca1e4c05f800b0e961f9c319802715d5001e00080050006003406882a700ae0b3c0d880090ca215e400381c10d5a42c44d18102800f0004002800302d6006c06887e7001e07940e2821f0f1e00341538057059e1f5c0d880090ca215e401382ff05f200440d48385009a42c48828ef113461d44493894f14562884081827f1d1e2fbc55580068023000c00080d10036003c0e287e7004e0bfc02a8057059e1cec004800d0362004400f812504b20f2ca1c8fc6801f00040688057059e00340d88009043600640f240098002000c06782cf02d6003400d80090dce003c0e08013035207941538053002e087c0278001000a000c00681b1070a0134239878f0aee0bfc17c84151c56386c4a98a731b06264c3eb9066802f229c006801b0f3600fc19181150162207c0b180bb1a95004e001800f0012229c006801b006e019c02a807b01ea01cc050400f8002002c00d84b50e761f9c3e184cb01c220c2004c0010006001406782cf001a06c410d8659054e00240e083031c7a268c01c40098002000c002800d002606e40d4821b0362079432c80cf059e05ac25a800f043e0e143e68209003a0bfc17c8415011641ec4ee899f14363bc484280090af615f411488c880270004001821b001a) (q (ReplayFast.packedGroup 1 0x2c00180070036005401640038036001c2d08001000a000c00681b10436196400d80070f261ccc167800903820c0c2bb808f007248244d689cd1346) (ReplayFast.packedGroup 0 0x2))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458048 : (runProg 6 (evenMask 217) (s2458048,get4 s2458048 0) p2458048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h32 h44 h51 h54 h58 h59 h61 h64 h91 h96 h100 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u118 := (R u54 Z2753 54)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458048 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z792,Z3839,Z792,Z792⟩,(R u96 Z1519 96),Z2256⟩,⟨⟨(R u7 Z293 7),Z3291,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z978,Z3939,Z978,Z978⟩,(R u65 Z1682 65),Z2368⟩,⟨⟨Z463,Z3436,Z463,Z463⟩,⟨(R u71 Z1148 71),Z4015,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1889,Z2465⟩,⟨⟨Z622,Z3654,Z622,Z622⟩,⟨(R u27 Z1378 27),(R Z4117 u51 51),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u57 Z2078 57),Z2643⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u120 (R Z2911 u118 118) 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z837 65),Z3876,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1562 96),(R Z2297 u61 61)⟩,⟨⟨Z315,(R u120 Z3307 120),Z315,Z315⟩,⟨Z1022,Z3959,Z1022,Z1022⟩,Z1724,Z2387⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,⟨(R u120 (R u96 Z1204 96) 120),(R Z4036 u100 100),(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u6 Z1923 6),Z2486⟩,⟨⟨(R u70 Z661 70),Z3708,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1419 96),Z4135,(R u96 Z1419 96),(R u96 Z1419 96)⟩,Z2122,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z876,Z3901,Z876,Z876⟩,(R u96 Z1622 96),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3333,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z3977,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1784,Z2412⟩,⟨⟨(R Z551 u44 44),Z3563,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u121 Z1261 121),Z4055,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u7 Z1974 7),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z697 7),Z3749,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1459,(R Z4155 u51 51),Z1459,Z1459⟩,Z2161,Z2745⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z925,Z3921,Z925,Z925⟩,Z1640,Z2346⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨(R Z1105 u118 118),Z3997,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1821 u44 44),Z2432⟩,⟨⟨Z579,Z3596,Z579,Z579⟩,⟨Z1312,Z4088,Z1312,Z1312⟩,Z2011,Z2577⟩,⟨⟨Z735,Z3778,Z735,Z735⟩,Z1490,(R Z2196 u59 59),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2890 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z804 1),Z3858,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,Z2265⟩,⟨⟨(R u7 Z297 7),(R u120 Z3295 120),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z3943,Z992,Z992⟩,Z1693,Z2374⟩,⟨⟨Z472,Z3443,Z472,Z472⟩,⟨(R u71 Z1155 71),Z4021,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1900 u69 69),Z2470⟩,⟨⟨(R Z630 u69 69),Z3663,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u27 Z1385 27),Z4122,(R u27 Z1385 27),(R u27 Z1385 27)⟩,Z2086,Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z849,Z3881,Z849,Z849⟩,(R u96 Z1570 96),(R Z2302 u61 61)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3963,Z1034,Z1034⟩,(R Z1741 u100 100),Z2392⟩,⟨⟨(R Z521 u91 91),Z3510,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u57 Z1223 57),Z4040,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1938 70),(R u57 Z2496 57)⟩,⟨⟨(R u70 Z670 70),Z3715,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1428,Z4140,Z1428,Z1428⟩,(R (R Z2138 u44 44) u58 58),Z2700⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z884,Z3905,Z884,Z884⟩,(R u96 Z1627 96),Z2331⟩,⟨⟨(R u65 Z399 65),Z3341,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3981,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,(R Z1795 u100 100),Z2416⟩,⟨⟨Z557,Z3569,Z557,Z557⟩,⟨Z1277,Z4060,Z1277,Z1277⟩,Z1979,(R u54 Z2542 54)⟩,⟨⟨(R u7 Z704 7),Z3757,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1466,Z4160,Z1466,Z1466⟩,(R Z2167 u122 122),(R (R Z2751 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z945 u91 91),Z3925,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u1 Z1650 1),Z2354⟩,⟨⟨Z442,Z3408,Z442,Z442⟩,⟨(R u7 Z1120 7),Z4001,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1825 u44 44),Z2437⟩,⟨⟨Z596,Z3620,Z596,Z596⟩,⟨(R Z1320 u122 122),(R Z4104 u100 100),(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z2034 u56 56),(R Z2591 u122 122)⟩,⟨⟨(R Z760 u32 32),Z3803,(R Z760 u32 32),(R Z760 u32 32)⟩,(R Z1502 u32 32),Z2205,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2902 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z821 65),Z3862,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u27 Z1545 27),Z2272⟩,⟨⟨(R u71 Z303 71),(R u120 (R u96 Z3299 96) 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3947,Z1000,Z1000⟩,Z1701,Z2379⟩,⟨⟨Z478,Z3470,Z478,Z478⟩,⟨(R (R Z1187 u32 32) u56 56),Z4025,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,(R Z1904 u69 69),Z2474⟩,⟨⟨(R u6 Z641 6),Z3684,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1395,(R Z4126 u51 51),Z1395,Z1395⟩,(R u121 Z2100 121),Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z860,Z3885,Z860,Z860⟩,(R u96 Z1614 96),Z2307⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,(R Z3967 u51 51),Z1041,Z1041⟩,(R Z1745 u100 100),Z2396⟩,⟨⟨Z527,Z3517,Z527,Z527⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4045,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u70 Z1949 70),(R Z2511 u51 51)⟩,⟨⟨(R u70 Z677 70),Z3722,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1450 u61 61),Z4145,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2143 u44 44) u58 58),(R u54 Z2706 54)⟩⟩,⟨⟨⟨Z163,Z3158,Z163,Z163⟩,⟨Z894,Z3911,Z894,Z894⟩,(R u96 Z1631 96),Z2335⟩,⟨⟨(R u65 Z409 65),Z3372,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u54 (R u6 Z1076 6) 54),Z3987,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1802,Z2421⟩,⟨⟨Z565,Z3575,Z565,Z565⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u71 Z1994 71),(R u54 Z2548 54)⟩,⟨⟨(R u71 Z720 71),Z3762,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1477 u125 125),Z4167,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2183,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3247,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z951,Z3929,Z951,Z951⟩,(R u1 Z1658 1),Z2359⟩,⟨⟨Z448,Z3415,Z448,Z448⟩,⟨(R u7 Z1127 7),Z4005,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1869,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z607,Z3635,Z607,Z607⟩,⟨(R u27 Z1339 27),(R Z4108 u100 100),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u120 Z2051 120),Z2623⟩,⟨⟨(R u96 Z771 96),Z3820,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1510 96),(R Z2219 u123 123),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 (R Z2907 u118 118) 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2276⟩,⟨⟨(R u71 Z311 71),(R u96 Z3303 96),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1008,(R Z3955 u100 100),Z1008,Z1008⟩,Z1710,Z2383⟩,⟨⟨(R u27 Z486 27),Z3489,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u120 Z1196 120),Z4030,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u54 (R u6 Z1915 6) 54),Z2482⟩,⟨⟨(R u6 Z648 6),Z3696,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1415,Z4131,Z1415,Z1415⟩,(R u121 Z2107 121),(R u120 Z2678 120)⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z88,Z88⟩,⟨Z870,Z3897,Z870,Z870⟩,(R u96 Z1618 96),Z2320⟩,⟨⟨(R u1 Z376 1),Z3325,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1051 u69 69),Z3973,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1757,Z2404⟩,⟨⟨Z533,Z3540,Z533,Z533⟩,⟨(R u121 Z1249 121),(R Z4051 u100 100),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1965 7),(R u121 Z2523 121)⟩,⟨⟨(R u7 Z688 7),Z3737,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1454 u61 61),Z4150,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2152,Z2713⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3205 u118 118) u122 122) u125 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z898,Z3917,Z898,Z898⟩,(R u96 Z1636 96),Z2341⟩,⟨⟨Z421,Z3378,Z421,Z421⟩,⟨(R u70 Z1091 70),Z3993,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1809,Z2427⟩,⟨⟨Z575,Z3589,Z575,Z575⟩,⟨Z1303,Z4083,Z1303,Z1303⟩,(R u71 Z2002 71),Z2557⟩,⟨⟨(R u71 Z727 71),Z3773,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1481,(R Z2192 u44 44),(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3260 u123 123) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z973,Z3935,Z973,Z973⟩,(R u65 Z1673 65),Z2363⟩,⟨⟨Z454,Z3427,Z454,Z454⟩,⟨(R u71 Z1139 71),Z4011,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1881,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z613,Z3645,Z613,Z613⟩,⟨(R (R u27 Z1347 27) u59 59),Z4113,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u57 Z2070 57),Z2636⟩,⟨⟨Z778,Z3830,Z778,Z778⟩,Z1514,Z2250,Z2843⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2849,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z795 1),Z3840,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1520 96),Z2259⟩,⟨⟨(R u7 Z294 7),(R u120 Z3292 120),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z979,Z3940,Z979,Z979⟩,(R u65 Z1684 65),Z2369⟩,⟨⟨Z466,Z3437,Z466,Z466⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1890,Z2466⟩,⟨⟨Z625,Z3656,Z625,Z625⟩,⟨(R u27 Z1379 27),Z4118,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u57 Z2080 57),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2926 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z840,Z3878,Z840,Z840⟩,(R u96 Z1563 96),(R Z2299 u61 61)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u120 (R u96 Z3308 96) 120),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z3960,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1725,Z2388⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4037,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u54 (R u6 Z1924 6) 54),Z2487⟩,⟨⟨(R u70 Z664 70),Z3710,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1420 96),Z4137,(R u96 Z1420 96),(R u96 Z1420 96)⟩,Z2124,Z2688⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3097,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z878,Z3902,Z878,Z878⟩,(R u96 Z1624 96),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3335,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,Z1786,Z2413⟩,⟨⟨(R Z552 u44 44),Z3564,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R Z1263 u91 91),Z4056,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u7 Z1976 7),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z700 7),Z3753,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1460,(R Z4156 u51 51),Z1460,Z1460⟩,(R Z2164 u122 122),(R (R Z2747 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3210 u118 118) u122 122),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3922,Z928,Z928⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨Z434,Z3386,Z434,Z434⟩,⟨Z1110,Z3998,Z1110,Z1110⟩,Z1822,Z2433⟩,⟨⟨Z580,Z3602,Z580,Z580⟩,⟨(R Z1317 u122 122),Z4089,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z2013,Z2583⟩,⟨⟨Z739,Z3780,Z739,Z739⟩,Z1491,Z2198,Z2821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2891 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z806 1),Z3859,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1526,Z2268⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3296,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3944,Z995,Z995⟩,Z1695,Z2376⟩,⟨⟨Z473,Z3445,Z473,Z473⟩,⟨(R u71 Z1156 71),Z4022,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1901 u69 69),Z2471⟩,⟨⟨Z633,Z3665,Z633,Z633⟩,⟨Z1389,Z4123,Z1389,Z1389⟩,(R u121 Z2093 121),Z2661⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u121 Z2942 121),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z854,Z3882,Z854,Z854⟩,Z1575,Z2303⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3964,Z1035,Z1035⟩,(R Z1742 u100 100),Z2393⟩,⟨⟨(R Z524 u91 91),Z3512,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u57 Z1225 57),Z4041,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1940 70),(R u57 Z2497 57)⟩,⟨⟨(R u70 Z673 70),Z3716,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1431,(R Z4141 u51 51),Z1431,Z1431⟩,(R (R Z2140 u44 44) u58 58),(R u54 Z2701 54)⟩⟩,⟨⟨⟨Z141,(R (R Z3101 u122 122) u123 123),Z141,Z141⟩,⟨Z886,Z3906,Z886,Z886⟩,(R u96 Z1628 96),Z2332⟩,⟨⟨(R u65 Z403 65),Z3351,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1069 6),Z3982,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1796 u100 100),Z2418⟩,⟨⟨Z559,Z3570,Z559,Z559⟩,⟨Z1286,Z4061,Z1286,Z1286⟩,(R u71 Z1988 71),Z2544⟩,⟨⟨(R u7 Z706 7),Z3758,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1468,Z4161,Z1468,Z1468⟩,(R Z2168 u122 122),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z948 u91 91),Z3926,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨Z443,Z3410,Z443,Z443⟩,⟨(R u7 Z1122 7),Z4002,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1852,Z2439⟩,⟨⟨Z599,Z3629,Z599,Z599⟩,⟨(R Z1321 u122 122),(R Z4105 u100 100),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z2035 u56 56),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R Z763 u32 32),Z3816,(R Z763 u32 32),(R Z763 u32 32)⟩,(R Z1505 u32 32),Z2211,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2903 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z824 65),Z3863,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u27 Z1546 27),(R Z2273 u100 100)⟩,⟨⟨(R u71 Z308 71),(R u96 Z3300 96),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1002,Z3948,Z1002,Z1002⟩,Z1704,Z2380⟩,⟨⟨(R u27 Z480 27),Z3472,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u96 Z1191 96),(R Z4026 u51 51),(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1905,Z2476⟩,⟨⟨(R u6 Z642 6),Z3689,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 Z1412 96),Z4127,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u121 Z2102 121),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3052,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z863,Z3886,Z863,Z863⟩,(R u96 Z1615 96),Z2311⟩,⟨⟨Z368,Z3322,Z368,Z368⟩,⟨Z1043,(R Z3968 u51 51),Z1043,Z1043⟩,Z1746,Z2398⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4046,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R Z1952 u118 118),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z679 70),Z3724,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1451 u61 61),Z4146,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2144,(R u54 Z2707 54)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R u54 Z3178 54),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z895,Z3912,Z895,Z895⟩,(R u96 Z1632 96),Z2336⟩,⟨⟨(R u65 Z411 65),Z3373,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3988,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1803,Z2422⟩,⟨⟨Z566,Z3577,Z566,Z566⟩,⟨(R Z1294 u58 58),Z4080,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u71 Z1997 71),Z2551⟩,⟨⟨(R u71 Z721 71),Z3763,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1478 u125 125),Z2185,(R u54 Z2761 54)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3257,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3930,Z954,Z954⟩,(R u1 Z1659 1),Z2360⟩,⟨⟨Z450,Z3417,Z450,Z450⟩,⟨(R u7 Z1129 7),Z4006,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z609,Z3641,Z609,Z609⟩,⟨(R (R u27 Z1344 27) u59 59),(R Z4110 u100 100),(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,(R Z2059 u100 100),Z2624⟩,⟨⟨Z772,Z3823,Z772,Z772⟩,(R u96 Z1511 96),(R Z2220 u123 123),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 (R Z2908 u118 118) 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z832 65),Z3873,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u27 Z1552 27),Z2280⟩,⟨⟨(R u71 Z312 71),(R u120 Z3304 120),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1013,(R Z3956 u100 100),Z1013,Z1013⟩,Z1715,Z2384⟩,⟨⟨(R u27 Z490 27),Z3491,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4031,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u6 Z1918 6),Z2483⟩,⟨⟨(R u6 Z650 6),Z3701,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1416,Z4132,Z1416,Z1416⟩,(R u121 Z2109 121),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z872,Z3898,Z872,Z872⟩,(R u96 Z1619 96),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3327,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1053 u69 69),Z3974,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1769 u51 51),Z2409⟩,⟨⟨Z538,Z3545,Z538,Z538⟩,⟨(R u121 Z1251 121),Z4052,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1967 7),(R u121 Z2525 121)⟩,⟨⟨(R u7 Z691 7),Z3739,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1455,Z4151,Z1455,Z1455⟩,Z2154,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R Z3206 u118 118) u122 122) u125 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z900 27),Z3918,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1637 96),Z2342⟩,⟨⟨Z424,Z3380,Z424,Z424⟩,⟨(R u70 Z1095 70),Z3994,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1811,Z2429⟩,⟨⟨Z576,Z3591,Z576,Z576⟩,⟨Z1306,(R Z4084 u51 51),Z1306,Z1306⟩,(R u71 Z2003 71),(R u54 Z2560 54)⟩,⟨⟨(R u71 Z729 71),Z3774,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,(R (R Z2193 u44 44) u59 59),(R (R u54 Z2776 54) u56 56)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3261 u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z975,Z3936,Z975,Z975⟩,(R u65 Z1676 65),Z2365⟩,⟨⟨Z457,Z3432,Z457,Z457⟩,⟨(R u71 Z1142 71),Z4012,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1883,Z2462⟩,⟨⟨Z616,Z3651,Z616,Z616⟩,⟨(R (R u27 Z1348 27) u59 59),Z4114,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u57 Z2072 57),Z2639⟩,⟨⟨(R u96 Z781 96),Z3833,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1516,Z2252,Z2844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2850,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z798 1),Z3841,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1522 96),Z2261⟩,⟨⟨(R u7 Z295 7),Z3293,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z980,Z3941,Z980,Z980⟩,(R u65 Z1685 65),Z2371⟩,⟨⟨Z468,Z3439,Z468,Z468⟩,⟨(R u71 Z1152 71),Z4018,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1892,Z2467⟩,⟨⟨(R Z627 u69 69),Z3658,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u27 Z1383 27),Z4120,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u57 Z2081 57),(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2927 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z845,Z3879,Z845,Z845⟩,(R u96 Z1564 96),(R Z2300 u61 61)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u96 Z3309 96),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3961,Z1031,Z1031⟩,Z1727,Z2389⟩,⟨⟨Z507,Z3508,Z507,Z507⟩,⟨Z1216,Z4038,Z1216,Z1216⟩,(R u54 (R u6 Z1925 6) 54),Z2488⟩,⟨⟨(R u70 Z667 70),Z3712,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1421,Z4138,Z1421,Z1421⟩,Z2126,(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3098,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z880,Z3903,Z880,Z880⟩,(R u96 Z1625 96),Z2329⟩,⟨⟨Z391,Z3337,Z391,Z391⟩,⟨(R u6 Z1063 6),Z3979,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1789,Z2414⟩,⟨⟨(R Z553 u44 44),Z3566,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1269,(R Z4057 u51 51),Z1269,Z1269⟩,(R u7 Z1977 7),Z2537⟩,⟨⟨(R u7 Z701 7),Z3754,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1462,(R Z4157 u51 51),Z1462,Z1462⟩,Z2165,(R (R Z2748 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3211,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3923,Z931,Z931⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨Z437,Z3388,Z437,Z437⟩,⟨(R u7 Z1116 7),Z3999,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1823 u44 44),Z2434⟩,⟨⟨Z583,Z3610,Z583,Z583⟩,⟨(R Z1318 u122 122),(R Z4102 u100 100),(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2016,(R (R Z2588 u118 118) u122 122)⟩,⟨⟨Z746,Z3782,Z746,Z746⟩,Z1499,Z2201,(R (R Z2829 u51 51) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2892 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z811 1),Z3860,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1532,(R Z2270 u100 100)⟩,⟨⟨(R u71 Z301 71),(R u96 Z3297 96),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3945,Z998,Z998⟩,Z1696,Z2377⟩,⟨⟨Z474,Z3446,Z474,Z474⟩,⟨Z1158,Z4023,Z1158,Z1158⟩,(R Z1902 u69 69),Z2472⟩,⟨⟨(R u6 Z635 6),Z3666,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1390,Z4124,Z1390,Z1390⟩,(R u121 Z2096 121),Z2662⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u121 Z2943 121),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z856,Z3883,Z856,Z856⟩,Z1576,Z2304⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3965,Z1037,Z1037⟩,(R Z1743 u100 100),Z2394⟩,⟨⟨(R Z525 u91 91),Z3514,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u57 Z1226 57),(R Z4042 u51 51),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1944 70),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z674 70),Z3718,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1434,Z4142,Z1434,Z1434⟩,(R (R Z2141 u44 44) u58 58),(R u54 Z2703 54)⟩⟩,⟨⟨⟨Z161,(R (R Z3102 u122 122) u123 123),Z161,Z161⟩,⟨Z889,Z3907,Z889,Z889⟩,(R u96 Z1629 96),Z2333⟩,⟨⟨(R u65 Z405 65),Z3352,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3983,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R Z1797 u100 100),Z2419⟩,⟨⟨Z560,Z3572,Z560,Z560⟩,⟨(R Z1291 u58 58),Z4062,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z1991 71),Z2545⟩,⟨⟨(R u71 Z714 71),Z3759,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1471,Z4165,Z1471,Z1471⟩,(R Z2169 u122 122),(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z949 u91 91),(R Z3927 u51 51),(R Z949 u91 91),(R Z949 u91 91)⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨Z446,Z3412,Z446,Z446⟩,⟨(R u7 Z1124 7),(R Z4003 u51 51),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1860,Z2444⟩,⟨⟨(R Z601 u5 5),Z3632,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u27 Z1328 27),(R Z4106 u100 100),(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u120 Z2040 120),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u96 Z768 96),Z3817,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1508 96),Z2214,(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2904 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z826 65),Z3864,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u27 Z1547 27),(R Z2274 u100 100)⟩,⟨⟨(R u71 Z309 71),(R u120 Z3301 120),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1003,Z3951,Z1003,Z1003⟩,Z1705,Z2381⟩,⟨⟨Z481,Z3477,Z481,Z481⟩,⟨(R u120 Z1193 120),Z4027,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u6 Z1909 6),Z2477⟩,⟨⟨(R u6 Z644 6),Z3690,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u96 Z1413 96),Z4129,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u121 Z2104 121),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z866,Z3895,Z866,Z866⟩,(R u96 Z1616 96),Z2315⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,Z1748,Z2399⟩,⟨⟨Z529,Z3522,Z529,Z529⟩,⟨(R u57 Z1234 57),Z4047,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1958,(R u121 Z2519 121)⟩,⟨⟨Z682,Z3733,Z682,Z682⟩,⟨(R Z1452 u61 61),(R Z4147 u51 51),(R Z1452 u61 61),(R Z1452 u61 61)⟩,Z2145,(R u54 Z2710 54)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z896,(R Z3915 u100 100),Z896,Z896⟩,(R u96 Z1634 96),Z2339⟩,⟨⟨(R u65 Z412 65),Z3375,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1086 70),(R Z3991 u100 100),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1805,Z2424⟩,⟨⟨Z569,Z3578,Z569,Z569⟩,⟨(R Z1295 u58 58),Z4081,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u71 Z1999 71),(R u54 Z2553 54)⟩,⟨⟨(R u71 Z723 71),Z3769,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1479 u125 125),Z2188,(R u54 Z2762 54)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3258 u123 123) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z955,Z3933,Z955,Z955⟩,Z1661,Z2361⟩,⟨⟨Z451,Z3424,Z451,Z451⟩,⟨(R u7 Z1130 7),Z4009,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1875 u5 5),(R Z2459 u64 64)⟩,⟨⟨Z610,Z3642,Z610,Z610⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4111 u100 100),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,Z2064,Z2630⟩,⟨⟨(R u96 Z775 96),Z3824,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1512,(R Z2221 u123 123),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 (R Z2909 u118 118) 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z834 65),Z3874,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u27 Z1553 27),Z2283⟩,⟨⟨(R u71 Z313 71),(R u120 (R u96 Z3305 96) 120),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1017,Z3957,Z1017,Z1017⟩,Z1716,Z2385⟩,⟨⟨(R u27 Z493 27),Z3495,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u96 Z1200 96),Z4032,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u6 Z1920 6),Z2484⟩,⟨⟨(R u6 Z651 6),Z3703,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1417,Z4133,Z1417,Z1417⟩,Z2112,Z2682⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z3077 u44 44) u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z3899,Z873,Z873⟩,(R u96 Z1620 96),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1054 u69 69),Z3975,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1772 u51 51),Z2410⟩,⟨⟨(R Z549 u44 44),Z3546,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u121 Z1252 121),Z4053,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1968 7),(R u121 Z2528 121)⟩,⟨⟨(R u7 Z694 7),Z3742,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1456,Z4152,Z1456,Z1456⟩,Z2156,Z2739⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3207 u122 122) u125 125),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z903 27),Z3919,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1638 96),Z2343⟩,⟨⟨Z425,Z3382,Z425,Z425⟩,⟨(R u70 Z1097 70),Z3995,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1812,Z2430⟩,⟨⟨Z577,Z3593,Z577,Z577⟩,⟨Z1307,Z4085,Z1307,Z1307⟩,(R u71 Z2004 71),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z730 71),Z3775,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R (R Z2194 u44 44) u59 59),(R (R u54 Z2777 54) u56 56)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3262 u123 123),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z976,Z3937,Z976,Z976⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨Z459,Z3433,Z459,Z459⟩,⟨(R u71 Z1144 71),Z4013,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1884,Z2463⟩,⟨⟨Z618,Z3652,Z618,Z618⟩,⟨Z1375,Z4115,Z1375,Z1375⟩,(R u57 Z2074 57),(R Z2641 u123 123)⟩,⟨⟨(R u96 Z784 96),Z3835,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1517,Z2253,Z2845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2858,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z802 1),Z3854,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1523 96),Z2262⟩,⟨⟨(R u7 Z296 7),(R u96 Z3294 96),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3942,Z986,Z986⟩,Z1687,Z2372⟩,⟨⟨Z469,Z3441,Z469,Z469⟩,⟨(R u71 Z1153 71),(R Z4020 u100 100),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1895,Z2468⟩,⟨⟨(R Z628 u69 69),Z3661,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1384 27),Z4121,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u57 Z2083 57),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z35,(R u57 Z2928 57),Z35,Z35⟩,⟨Z847,Z3880,Z847,Z847⟩,(R u96 Z1569 96),(R Z2301 u61 61)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u120 (R u96 Z3310 96) 120),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3962,Z1032,Z1032⟩,Z1736,Z2390⟩,⟨⟨Z513,Z3509,Z513,Z513⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4039,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u70 Z1935 70),(R u57 Z2493 57)⟩,⟨⟨(R u70 Z668 70),Z3713,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1425 u91 91),Z4139,(R Z1425 u91 91),(R Z1425 u91 91)⟩,Z2135,(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3099 u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z882,Z3904,Z882,Z882⟩,(R u96 Z1626 96),Z2330⟩,⟨⟨(R u65 Z396 65),Z3339,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3980,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1794 u100 100),Z2415⟩,⟨⟨Z556,Z3568,Z556,Z556⟩,⟨Z1275,Z4058,Z1275,Z1275⟩,(R u7 Z1978 7),Z2541⟩,⟨⟨(R u7 Z703 7),Z3756,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1465,Z4159,Z1465,Z1465⟩,(R Z2166 u122 122),(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3231,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z937,Z3924,Z937,Z937⟩,(R u1 Z1649 1),Z2353⟩,⟨⟨Z440,Z3390,Z440,Z440⟩,⟨(R u7 Z1118 7),Z4000,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1824 u44 44),Z2435⟩,⟨⟨Z590,Z3613,Z590,Z590⟩,⟨(R Z1319 u122 122),(R Z4103 u100 100),(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z2022,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨Z752,Z3783,Z752,Z752⟩,Z1500,Z2203,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2895 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z814,Z3861,Z814,Z814⟩,Z1534,(R Z2271 u100 100)⟩,⟨⟨(R u71 Z302 71),(R u120 Z3298 120),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3946,Z999,Z999⟩,Z1698,Z2378⟩,⟨⟨(R u27 Z477 27),Z3469,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨Z1163,Z4024,Z1163,Z1163⟩,(R Z1903 u69 69),Z2473⟩,⟨⟨(R u6 Z638 6),Z3670,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1391,Z4125,Z1391,Z1391⟩,(R u121 Z2098 121),Z2663⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u121 Z2944 121),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z858,Z3884,Z858,Z858⟩,(R Z1586 u91 91),Z2306⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3966,Z1039,Z1039⟩,Z1744,Z2395⟩,⟨⟨(R Z526 u91 91),Z3515,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4043,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u70 Z1946 70),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3719,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1440,Z4144,Z1440,Z1440⟩,(R Z2142 u58 58),(R u54 Z2704 54)⟩⟩,⟨⟨⟨Z162,(R Z3104 u122 122),Z162,Z162⟩,⟨Z892,Z3908,Z892,Z892⟩,(R u96 Z1630 96),Z2334⟩,⟨⟨(R u65 Z408 65),Z3353,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1800,Z2420⟩,⟨⟨Z563,Z3574,Z563,Z563⟩,⟨(R Z1292 u58 58),(R Z4078 u100 100),(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u71 Z1993 71),(R u54 Z2547 54)⟩,⟨⟨(R u71 Z717 71),Z3760,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1476 u125 125),Z4166,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2170,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3237 u59 59) u61 61),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z950 u91 91),(R Z3928 u51 51),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u1 Z1656 1),Z2358⟩,⟨⟨Z447,Z3413,Z447,Z447⟩,⟨(R u7 Z1126 7),(R Z4004 u51 51),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1866,Z2450⟩,⟨⟨(R Z602 u5 5),Z3633,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u27 Z1334 27),(R (R Z4107 u51 51) u100 100),(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u120 Z2045 120),Z2621⟩,⟨⟨Z769,Z3818,Z769,Z769⟩,(R u96 Z1509 96),(R Z2217 u123 123),(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 (R Z2906 u118 118) 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z828 65),Z3866,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,(R Z2275 u100 100)⟩,⟨⟨(R u71 Z310 71),Z3302,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,Z1707,Z2382⟩,⟨⟨(R u27 Z484 27),Z3483,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u96 Z1194 96),Z4029,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u6 Z1912 6),Z2479⟩,⟨⟨(R u6 Z647 6),Z3692,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u96 Z1414 96),Z4130,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u121 Z2106 121),Z2677⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z868,Z3896,Z868,Z868⟩,(R u96 Z1617 96),Z2317⟩,⟨⟨(R u1 Z373 1),Z3324,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1048,Z3970,Z1048,Z1048⟩,Z1751,Z2401⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨(R u57 Z1235 57),Z4049,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1962 7),(R u121 Z2522 121)⟩,⟨⟨Z686,Z3735,Z686,Z686⟩,⟨(R Z1453 u61 61),Z4148,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2148,Z2712⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3200,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z897,(R Z3916 u100 100),Z897,Z897⟩,(R u96 Z1635 96),Z2340⟩,⟨⟨Z417,Z3376,Z417,Z417⟩,⟨(R u70 Z1089 70),(R Z3992 u100 100),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1806,Z2425⟩,⟨⟨Z574,Z3579,Z574,Z574⟩,⟨Z1301,Z4082,Z1301,Z1301⟩,(R u71 Z2000 71),(R u54 Z2554 54)⟩,⟨⟨(R u71 Z726 71),Z3771,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1480 u125 125),(R (R Z2191 u44 44) u59 59),(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3259 u123 123) u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z972,Z3934,Z972,Z972⟩,(R u65 Z1670 65),Z2362⟩,⟨⟨Z453,Z3425,Z453,Z453⟩,⟨Z1132,Z4010,Z1132,Z1132⟩,Z1880,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z612,Z3644,Z612,Z612⟩,⟨(R (R u27 Z1346 27) u59 59),(R Z4112 u100 100),(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u57 Z2067 57),Z2632⟩,⟨⟨(R u96 Z777 96),Z3825,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1513,(R Z2222 u123 123),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2910 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z835 65),Z3875,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1558 u32 32),Z2289⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u96 Z3306 96),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1019,Z3958,Z1019,Z1019⟩,Z1718,Z2386⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u120 Z1202 120),Z4034,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u54 (R u6 Z1921 6) 54),Z2485⟩,⟨⟨(R u6 Z653 6),Z3707,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1418 96),(R Z4134 u51 51),(R u96 Z1418 96),(R u96 Z1418 96)⟩,Z2117,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3095,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z3900,Z875,Z875⟩,(R u96 Z1621 96),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3331,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1055 u69 69),Z3976,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1783,Z2411⟩,⟨⟨(R Z550 u44 44),Z3550,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u121 Z1260 121),Z4054,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u7 Z1971 7),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z695 7),Z3746,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1457,(R Z4153 u51 51),Z1457,Z1457⟩,Z2158,Z2742⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R Z3208 u118 118) u125 125),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z921 u51 51),Z3920,(R Z921 u51 51),(R Z921 u51 51)⟩,(R u96 Z1639 96),Z2345⟩,⟨⟨Z431,Z3384,Z431,Z431⟩,⟨(R u70 Z1100 70),Z3996,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1820 u44 44),Z2431⟩,⟨⟨Z578,Z3595,Z578,Z578⟩,⟨Z1309,Z4087,Z1309,Z1309⟩,Z2005,Z2570⟩,⟨⟨(R u71 Z732 71),Z3776,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R (R Z2195 u44 44) u59 59),Z2806⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3263 u123 123) u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z977,Z3938,Z977,Z977⟩,(R u65 Z1681 65),Z2367⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u71 Z1146 71),Z4014,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1886,Z2464⟩,⟨⟨Z619,Z3653,Z619,Z619⟩,⟨(R u27 Z1377 27),Z4116,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u57 Z2076 57),(R Z2642 u123 123)⟩,⟨⟨Z787,Z3837,Z787,Z787⟩,(R u96 Z1518 96),Z2255,Z2846⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458048 ok2458048)
