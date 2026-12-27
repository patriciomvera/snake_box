import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s2464130 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14630821978) (lf 155653) (lf 155653)) (lf 129204361732267) (lf 14966989007) (lf 9445818464107210014896)) (node (node (lf 139273) (lf 16912449553) (lf 139273) (lf 139273)) (lf 1080961229026328720) (lf 12765570287405265141786) (lf 3449251)) (node (node (lf 7969822190145161560200) (lf 136354072559706) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107373) (lf 195720318328868) (lf 3277107)) (node (lf 2885984291) (lf 8412670172895966150788) (lf 139104396091627) (lf 3424615))) (node (node (node (lf 1089541) (lf 1187975) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 114912791199888) (lf 136904835801273)) (node (node (lf 84672462880915) (lf 102265856147496) (lf 84672462880915) (lf 84672462880915)) (lf 12752191654) (lf 1024085) (lf 3244303)) (node (node (lf 120409073868947) (lf 139654620758136) (lf 120409073868947) (lf 120409073868947)) (lf 11732696719070832476190) (lf 24025874470) (lf 3178821)) (node (lf 10773096719422698307588) (lf 1477224663142154308) (lf 9298240007368015970476) (lf 3506545))) (node (node (node (lf 1368199) (lf 15704342535) (lf 1368199) (lf 1368199)) (lf 1433647) (lf 1531270608053633044) (lf 210015244632126)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 16711622809) (lf 8523603999) (lf 3490073)) (node (lf 12684894365) (lf 1441185969646010416) (lf 59930564976683) (lf 3178833)) (node (lf 783718705347707014) (lf 129207314768067) (lf 69826438324271) (lf 3391869))) (node (node (node (lf 1679517) (lf 589841) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 122060287959190) (lf 141304224751857)) (node (node (lf 1253401) (lf 125358553464916) (lf 1253401) (lf 1253401)) (lf 11584834533905444192282) (lf 1144036915530023070) (lf 3408169)) (node (lf 12819095707) (lf 1663171) (lf 68726792478821) (lf 3277149)) (node (lf 128104447402121) (lf 14027432133) (lf 62129856946225) (lf 1187845)))) (node (node (node (node (lf 548899) (lf 15704563818) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 16040714443) (lf 9445818463007429755056)) (node (node (lf 1187977) (lf 92369177608216) (lf 1187977) (lf 1187977)) (lf 1378133375235407890) (lf 122060489179290) (lf 3383707)) (node (node (lf 50031738740763) (lf 131956697071716) (lf 50031738740763) (lf 50031738740763)) (lf 139100906021021) (lf 15906709733) (lf 3277117)) (node (lf 3422904355) (lf 4899528771) (lf 139104127639757) (lf 3359083))) (node (node (node (lf 565253) (lf 12482723847) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 6107603027) (lf 136904768684216)) (node (node (lf 10182728842672787832836) (lf 119858042454056) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12752044182) (lf 8389304397) (lf 3178773)) (node (lf 1286173) (lf 140200551866543) (lf 136905372803301) (lf 3227975)) (node (lf 15369314469) (lf 1477224663142137864) (lf 7584211051) (lf 3424627))) (node (node (node (lf 79790579942186610048679940) (lf 16643981319) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7449485359) (lf 118761551593620) (lf 1720444884026638398)) (node (node (lf 10256524826167014998022) (lf 139650460008506) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 136901614182553) (lf 69825364451407) (lf 3277083)) (node (lf 2214846487) (lf 1441184869865881632) (lf 1630363545428901930) (lf 3375445)) (node (lf 26940786663433) (lf 1679437) (lf 132507192090831) (lf 3539325))) (node (node (node (lf 9961593105864873607174) (lf 14362001425) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 119311441764505) (lf 141304157634800)) (node (node (lf 84626873552489231146975240) (lf 138552693194836) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 104466222637226) (lf 6376005665) (lf 3522857)) (node (lf 14966841503) (lf 46734412161093) (lf 68726792478765) (lf 3408225)) (node (lf 8560118009301034123428) (lf 1695823) (lf 1657386792662171696) (lf 10201636888)))) (node (node (node (node (lf 1597573) (lf 16644087928) (lf 1597573) (lf 1597573)) (lf 1053944578930204834) (lf 8781650092566125297862) (lf 3080313)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 12617973924) (lf 745549) (lf 3178765)) (node (node (lf 87421711769747) (lf 131957099724906) (lf 87421711769747) (lf 87421711769747)) (lf 1564735) (lf 15906676901) (lf 3375425)) (node (lf 1351843) (lf 5839052867) (lf 132507057823917) (lf 3309933))) (node (node (node (lf 1613957) (lf 14227767303) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 6107619411) (lf 141304224653501)) (node (node (lf 117108257235091) (lf 136350717116456) (lf 117108257235091) (lf 117108257235091)) (lf 8120639513) (lf 6376087639) (lf 3162391)) (node (lf 270365) (lf 1144019321196232862) (lf 136355549880548) (lf 3424585)) (node (lf 2751782947) (lf 58829979607107) (lf 7584211023) (lf 3424633))) (node (node (node (lf 368645) (lf 17046683655) (lf 368645) (lf 368645)) (lf 7449468967) (lf 52232641470535) (lf 140203773386943)) (node (node (lf 118207768879251) (lf 15301640264) (lf 118207768879251) (lf 118207768879251)) (lf 34638710399003) (lf 122610245099727) (lf 3227941)) (node (lf 4228112411) (lf 5033746499) (lf 130307900137643) (lf 3359063)) (node (lf 10920724715757726105608) (lf 663629) (lf 140203773485263) (lf 3441023))) (node (node (node (lf 1302663) (lf 15301640209) (lf 1302663) (lf 1302663)) (lf 3288703017) (lf 1117012018962530456) (lf 3219847)) (node (node (lf 10330428900450345582600) (lf 128657222615126) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1548349) (lf 1876163) (lf 3391789)) (node (lf 270367) (lf 97926090784102505085681668) (lf 68727060930605) (lf 3514795)) (node (lf 8560118009301034107016) (lf 7449747535) (lf 141303419363565) (lf 12483338298)))) (node (node (node (node (lf 1335443) (lf 17046741118) (lf 1335443) (lf 1335443)) (lf 4094009387) (lf 62127843418185) (lf 25233924152)) (node (node (lf 5570224147) (lf 131951596797976) (lf 5570224147) (lf 5570224147)) (lf 103366442385556) (lf 6107602973) (lf 3293453)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 8523341871) (lf 128108474179749) (lf 3506497)) (node (lf 1351717) (lf 113263053914246) (lf 139104127590573) (lf 3408241))) (node (node (node (lf 319495) (lf 14630469639) (lf 319495) (lf 319495)) (lf 12684992677) (lf 6107586579) (lf 16980476092)) (node (node (lf 10537345173) (lf 116560715481146) (lf 10537345173) (lf 10537345173)) (lf 1515673) (lf 6376054863) (lf 3375385)) (node (lf 10805813403) (lf 4228259873) (lf 136355549880488) (lf 3162443)) (node (lf 96218610196643) (lf 120410282221763) (lf 8523735147) (lf 3539321))) (node (node (node (lf 1286289) (lf 11274616849) (lf 1286289) (lf 1286289)) (lf 12819243183) (lf 1540282755446259734) (lf 140203706269886)) (node (node (lf 118208171532435) (lf 16912449608) (lf 118208171532435) (lf 118208171532435)) (lf 11584834534455804051498) (lf 140202699612319) (lf 3211559)) (node (lf 86441664369572614550798358) (lf 13624713411) (lf 62129722712165) (lf 3490135)) (node (lf 128104447402149) (lf 893005) (lf 1080995317913600174) (lf 57349))) (node (node (node (lf 1695903) (lf 16107044881) (lf 1695903) (lf 1695903)) (lf 132503030849709) (lf 1794139) (lf 3293443)) (node (node (lf 119309428007061) (lf 139652339056726) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860077) (lf 128658162860194) (lf 3211569)) (node (lf 88521290514576) (lf 125908377247941) (lf 110016824881924623630434348) (lf 3457381)) (node (lf 58827831894059) (lf 7449731143) (lf 141303419314385) (lf 14228168788))))) (node (node (node (node (node (lf 548869) (lf 15301640197) (lf 548869) (lf 548869)) (lf 102815948431523) (lf 16040730831) (lf 8892402629997261095088)) (node (node (lf 270353) (lf 16912621692) (lf 270353) (lf 270353)) (lf 1080961228892078224) (lf 122610245001371) (lf 3482023)) (node (node (lf 1269787) (lf 138553095848026) (lf 1269787) (lf 1269787)) (lf 12685107357) (lf 195719848296484) (lf 3178809)) (node (lf 3422855203) (lf 1630279) (lf 132507057873101) (lf 3457383))) (node (node (node (lf 73733) (lf 10201653272) (lf 73733) (lf 73733)) (lf 4094009381) (lf 1080978823360118928) (lf 140754200363224)) (node (node (lf 1220629) (lf 11274879016) (lf 1220629) (lf 1220629)) (lf 12752191638) (lf 696349) (lf 3260687)) (node (node (lf 837756402579759250) (lf 139654889193596) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819325103) (lf 24025546790) (lf 3227973)) (node (lf 11342749859) (lf 12101424440460528091144) (lf 9298226494919463764140) (lf 3539313))) (node (node (node (lf 1630343) (lf 15704580202) (lf 1630343) (lf 1630343)) (lf 3288719403) (lf 119311307415701) (lf 210015244501054)) (node (node (lf 47830433718291) (lf 131953878499386) (lf 47830433718291) (lf 47830433718291)) (lf 12416524441) (lf 52232909938767) (lf 3522841)) (node (lf 12684861589) (lf 1441185969646010400) (lf 1630363545496281162) (lf 3211601)) (node (lf 1384489) (lf 981897982156300482) (lf 8523735119) (lf 3416479))) (node (node (node (lf 1679533) (lf 1187912) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 118761685827734) (lf 141304291885304)) (node (node (lf 18143619768329) (lf 128657088397396) (lf 18143619768329) (lf 18143619768329)) (lf 105016045559963) (lf 1144036915261587614) (lf 3424553)) (node (lf 14966579355) (lf 1613893) (lf 59930565189709) (lf 3342685)) (node (lf 128104447385737) (lf 15906513101) (lf 62129856716849) (lf 1089553)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107044869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167022243) (lf 14966972615) (lf 679987)) (node (node (lf 1319057) (lf 102264782405656) (lf 1319057) (lf 1319057)) (lf 12685090981) (lf 14698496154) (lf 3178761)) (node (node (lf 50031738707987) (lf 136354743648356) (lf 50031738707987) (lf 50031738707987)) (lf 16980091053) (lf 15638241477) (lf 3277119)) (node (lf 10699336765825203077155) (lf 47834058006599) (lf 139104127639725) (lf 3391851))) (node (node (node (lf 1122437) (lf 12483354682) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 5704933443) (lf 2072701)) (node (node (lf 10182981046450943836164) (lf 125355600674856) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1515577) (lf 8389304349) (lf 3195157)) (node (lf 4093878299) (lf 140200551866527) (lf 132506789388457) (lf 3342663)) (node (lf 15369347237) (lf 1663051) (lf 69826572574827) (lf 3252619))) (node (node (node (lf 79791760605864921497911300) (lf 16644104312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 14295793812) (lf 141304358887647)) (node (node (lf 10256777027746147745798) (lf 14227767368) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1531963) (lf 69825364451359) (lf 3440927)) (node (lf 4228128799) (lf 1597507) (lf 16040960235) (lf 3391829)) (node (lf 31338833174537) (lf 5167996997) (lf 132507192090799) (lf 3359103))) (node (node (node (lf 1302673) (lf 14362484822) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 136903762043033) (lf 3162371)) (node (node (lf 10330428900450345598996) (lf 139652204838996) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 104466222637210) (lf 663585) (lf 3162411)) (node (lf 2214846493) (lf 55530505183301) (lf 68727060930661) (lf 3440993)) (node (lf 8560081976655523119240) (lf 5436465227) (lf 1657386792661942320) (lf 11274616837)))) (node (node (node (node (lf 1204359) (lf 16912449541) (lf 1204359) (lf 1204359)) (lf 1417261) (lf 1712209) (lf 25233924152)) (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (lf 12617973908) (lf 1024091) (lf 3195149)) (node (node (lf 102815008792731) (lf 136355146301546) (lf 102815008792731) (lf 102815008792731)) (lf 4228341807) (lf 15369543845) (lf 3408193)) (node (lf 11476983971) (lf 5839118407) (lf 139104396091597) (lf 3342701))) (node (node (node (lf 1105927) (lf 14228185172) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 5839151171) (lf 17181941996)) (node (node (lf 10537312403) (lf 138549740404776) (lf 10537312403) (lf 10537312403)) (lf 66524279021593) (lf 6376087631) (lf 3211543)) (node (lf 4093878293) (lf 4228358193) (lf 1117024664621449384) (lf 3457353)) (node (lf 3154452519) (lf 12175256455500821782594) (lf 7584210991) (lf 3449251))) (node (node (node (lf 368669) (lf 17046757502) (lf 368669) (lf 368669)) (lf 7449600047) (lf 1540282755446358086) (lf 140754603065566)) (node (node (lf 10671562903) (lf 15704342600) (lf 10671562903) (lf 10671562903)) (lf 33539064487979) (lf 140202699612375) (lf 3309861)) (node (lf 4228112407) (lf 5570617411) (lf 15772246187) (lf 3408215)) (node (lf 10920724719606218145800) (lf 7315529805) (lf 140203773485231) (lf 3473791))) (node (node (node (lf 1433735) (lf 15302008932) (lf 1433735) (lf 1433735)) (lf 7583703085) (lf 1117012018962530456) (lf 3227907)) (node (node (lf 119307280507029) (lf 131955757547606) (lf 119307280507029) (lf 119307280507029)) (lf 4094124077) (lf 1876131) (lf 3457325)) (node (lf 2214830105) (lf 97926681079912863791333380) (lf 68726792429645) (lf 3375461)) (node (lf 1400875) (lf 5302214727) (lf 141303419363561) (lf 589829)))) (node (node (node (node (lf 1597587) (lf 139271) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 7583965261) (lf 141303956185305)) (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 12819308695) (lf 8389353549) (lf 3326221)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 8523341855) (lf 130307497435301) (lf 3522881)) (node (lf 55528088969251) (lf 44535120453701) (lf 9298240007368016167116) (lf 3441009))) (node (node (node (lf 581639) (lf 14630838362) (lf 581639) (lf 581639)) (lf 15906218149) (lf 102157552558725185994768402) (lf 2089087)) (node (node (lf 14295441557) (lf 117660227125306) (lf 14295441557) (lf 14295441557)) (lf 2039993) (lf 8523604055) (lf 3408153)) (node (lf 10537361557) (lf 4094107697) (lf 1925227) (lf 3195211)) (node (lf 11342766243) (lf 129207314784459) (lf 7449960527) (lf 3187075))) (node (node (node (lf 1417361) (lf 11275477032) (lf 1417361) (lf 1417361)) (lf 16040468655) (lf 122610110881943) (lf 141304359002361)) (node (node (lf 14429642899) (lf 17046683720) (lf 14429642899) (lf 14429642899)) (lf 11584834534455804051482) (lf 140202699579599) (lf 3227943)) (node (lf 10805829787) (lf 1614019) (lf 68727060930667) (lf 3539287)) (node (lf 101716705222823) (lf 14027432139) (lf 1144046262788145326) (lf 1105925))) (node (node (node (lf 1695919) (lf 16107315312) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 6376087627) (lf 3326211)) (node (node (lf 6789122479188201341064) (lf 125358956118106) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8389107757) (lf 1876069) (lf 3309873)) (node (lf 88521290481808) (lf 954875284410613892) (lf 110016824868412175078228012) (lf 3506533)) (node (lf 58827831861283) (lf 7449862223) (lf 141303419314353) (lf 14362001413))))) (node (node (node (node (node (lf 286739) (lf 15301910628) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 13893198023) (lf 9445818464107209818288)) (node (node (lf 401425) (lf 17046683665) (lf 401425) (lf 401425)) (lf 3959840803) (lf 14899962058) (lf 3514795)) (node (node (lf 50031738724379) (lf 139652607492186) (lf 50031738724379) (lf 50031738724379)) (lf 16980091067) (lf 1603340847750348836) (lf 3391803)) (node (lf 2886000675) (lf 43435608825923) (lf 132507057873069) (lf 3506535))) (node (node (node (lf 172037) (lf 11274616839) (lf 172037) (lf 172037)) (lf 7315234853) (lf 131955422773392) (lf 140754200363192)) (node (node (lf 46730922074131) (lf 116559507521576) (lf 46730922074131) (lf 46730922074131)) (lf 12349390998) (lf 1024077) (lf 3293455)) (node (lf 981871590655615122) (lf 12819325087) (lf 196819963920422) (lf 3342661)) (node (lf 15369281699) (lf 1477220814650114056) (lf 9298240007367613317292) (lf 3359091))) (node (node (node (lf 1122313) (lf 16107044871) (lf 1122313) (lf 1122313)) (lf 3288719399) (lf 14497259716) (lf 1720444884026638398)) (node (node (lf 47830836387863) (lf 136351925076026) (lf 47830836387863) (lf 47830836387863)) (lf 16711622825) (lf 69825364451415) (lf 3162395)) (node (lf 846764701413228692) (lf 1441185969645944864) (lf 1630363545496281130) (lf 3342673)) (node (lf 26940786663461) (lf 1053955576194228418) (lf 8523735087) (lf 3441021))) (node (node (node (lf 918828892453732484) (lf 14227767313) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 122060220711062) (lf 141304291885296)) (node (node (lf 31338296188951) (lf 131955623329876) (lf 31338296188951) (lf 31338296188951)) (lf 103916399583387) (lf 778321) (lf 3457321)) (node (lf 12819095703) (lf 55530236715075) (lf 59930565189677) (lf 3318163)) (node (lf 128105521225897) (lf 15906480325) (lf 62129722499121) (lf 1187973)))) (node (node (node (node (lf 1204357) (lf 16107217008) (lf 1204357) (lf 1204357)) (lf 837765199746654370) (lf 16040714439) (lf 24830951474)) (node (node (lf 1450129) (lf 10201137176) (lf 1450129) (lf 1450129)) (lf 12685090965) (lf 122060489179290) (lf 3227913)) (node (node (lf 10404224882845128286226) (lf 138553766936676) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16980091037) (lf 15638241445) (lf 3309887)) (node (lf 11208532131) (lf 5302198343) (lf 139104396091621) (lf 3441003))) (node (node (node (lf 1220741) (lf 589831) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 5704933395) (lf 8389500989)) (node (node (lf 86321931657363) (lf 128654135607336) (lf 86321931657363) (lf 86321931657363)) (lf 3825541145) (lf 12839492371139302883356) (lf 3227925)) (node (lf 237595) (lf 17114325167) (lf 136904835899561) (lf 3375433)) (node (lf 8412490009117514285188) (lf 58829979623499) (lf 62129856929871) (lf 3375481))) (node (node (node (lf 684626317392527492) (lf 16912449543) (lf 684626317392527492) (lf 684626317392527492)) (lf 4228243499) (lf 118761551593620) (lf 141304358887615)) (node (node (lf 10256777031044682629126) (lf 14362001480) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638710399027) (lf 69825364418639) (lf 3522851)) (node (lf 6375612447) (lf 4765294659) (lf 15906726091) (lf 3424597)) (node (lf 26940786647049) (lf 630859) (lf 140203907735759) (lf 3383707))) (node (node (node (lf 1433745) (lf 14630469649) (lf 1433745) (lf 1433745)) (lf 3288719401) (lf 136903762026649) (lf 3187075)) (node (node (lf 10330428896601853558792) (lf 119861129461846) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 103366643761306) (lf 193520355377184) (lf 3195179)) (node (lf 2214846489) (lf 55531042054213) (lf 62129722662989) (lf 3473761)) (node (lf 8560118005452542083208) (lf 5436465223) (lf 1657386792527724592) (lf 11275378728)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (lf 3288703019) (lf 5436465225) (lf 25233924152)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 12349374612) (lf 745501) (lf 3244301)) (node (node (lf 120407194837147) (lf 138554169589866) (lf 120407194837147) (lf 120407194837147)) (lf 4228341791) (lf 130307766132933) (lf 3440961)) (node (lf 1368227) (lf 98530627489893313900199942) (lf 139104396091565) (lf 3285391))) (node (node (node (lf 73735) (lf 14362001415) (lf 73735) (lf 73735)) (lf 12685025453) (lf 5839151123) (lf 140754468831420)) (node (node (lf 117108525670547) (lf 139649252048936) (lf 117108525670547) (lf 117108525670547)) (lf 1405189058262794264) (lf 8523604059) (lf 3227927)) (node (lf 237589) (lf 4228358177) (lf 131957033566376) (lf 3490121)) (node (lf 3154436131) (lf 12175328513094859710530) (lf 69826572574799) (lf 3473785))) (node (node (node (lf 630829) (lf 10200743953) (lf 630829) (lf 630829)) (lf 11879702699) (lf 1540282755446358038) (lf 140754603065534)) (node (node (lf 14429659287) (lf 16107044936) (lf 14429659287) (lf 14429659287)) (lf 33539064422427) (lf 122610245099679) (lf 3326245)) (node (lf 6375596055) (lf 11880072519325024026691) (lf 1071986469458493610) (lf 3424599)) (node (lf 10920724719606218129416) (lf 630853) (lf 1144046262788374734) (lf 3506559))) (node (node (node (lf 1695879) (lf 15704342545) (lf 1695879) (lf 1695879)) (lf 7583703081) (lf 136354006220952) (lf 3260675)) (node (node (lf 119307280507017) (lf 136353804124246) (lf 119307280507017) (lf 119307280507017)) (lf 4094124061) (lf 1925315) (lf 3522861)) (node (lf 270365) (lf 117111747289283) (lf 68726792429613) (lf 3391845)) (node (lf 32438747504683) (lf 7449731147) (lf 141303419347177) (lf 1089608)))) (node (node (node (node (lf 1597603) (lf 1187847) (lf 1597603) (lf 1597603)) (lf 3288703013) (lf 7583965257) (lf 141303956185273)) (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 12416508055) (lf 8389353501) (lf 3162383)) (node (node (lf 120407194820755) (lf 139654083887216) (lf 120407194820755) (lf 120407194820755)) (lf 69823216705583) (lf 1062977070777794724) (lf 3547567)) (node (lf 55528357404707) (lf 44535120453641) (lf 9298240007368016167084) (lf 3457393))) (node (node (node (lf 1122439) (lf 15301640199) (lf 1122439) (lf 1122439)) (lf 15906349229) (lf 1744981) (lf 69826438225983)) (node (node (lf 14295474325) (lf 119859250413626) (lf 14295474325) (lf 14295474325)) (lf 12416524441) (lf 6376054815) (lf 3424537)) (node (lf 12684861595) (lf 4094042145) (lf 61030211084363) (lf 3244363)) (node (lf 11745435815) (lf 120410416439491) (lf 7449960495) (lf 3219847))) (node (node (node (lf 1679505) (lf 12482723857) (lf 1679505) (lf 1679505)) (lf 11745452199) (lf 119311441649815) (lf 141304359002353)) (node (node (lf 14429708439) (lf 117661971955796) (lf 14429708439) (lf 14429708439)) (lf 11584834534455803985946) (lf 140202699579551) (lf 3309863)) (node (lf 12819112095) (lf 13624729795) (lf 62129722712141) (lf 3391835)) (node (lf 128104984289447) (lf 13758980293) (lf 1144045712696787118) (lf 1089543))) (node (node (node (lf 927837191354318982) (lf 16643981329) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 6107586635) (lf 3350935)) (node (node (lf 7969822186296669536392) (lf 128657491050586) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107741) (lf 59930162274341) (lf 3162419)) (node (lf 1335331) (lf 1026932878448541828) (lf 110016824881924623227781164) (lf 3359079)) (node (lf 10994520702001000833058) (lf 14027448523) (lf 141303419117745) (lf 14362386518))))) (node (node (node (node (node (lf 548883) (lf 15704342533) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 14966972619) (lf 9445818464106941382832)) (node (node (lf 663569) (lf 17046839422) (lf 663569) (lf 663569)) (lf 3959840787) (lf 14899962010) (lf 3547567)) (node (node (lf 32437673615379) (lf 128658162139236) (lf 32437673615379) (lf 32437673615379)) (lf 139100906021037) (lf 1603340847750348836) (lf 3178813)) (node (lf 3422871587) (lf 47833655337027) (lf 139104127639781) (lf 3539303))) (node (node (node (lf 303109) (lf 11275395112) (lf 303109) (lf 303109)) (lf 7315365933) (lf 5839167571) (lf 140754200232120)) (node (node (lf 46731190542357) (lf 117659019165736) (lf 46731190542357) (lf 46731190542357)) (lf 104465954029718) (lf 1024029) (lf 3326223)) (node (lf 981886983952629915) (lf 17114325179) (lf 196819963920422) (lf 3162439)) (node (lf 11611218085) (lf 1477224663142154248) (lf 1957999) (lf 3391859))) (node (node (node (lf 40134926082057) (lf 16107233392) (lf 40134926082057) (lf 40134926082057)) (lf 4228259887) (lf 14497259668) (lf 1720444884026638398)) (node (node (lf 47830836371475) (lf 138550948364346) (lf 47830836371475) (lf 47830836371475)) (lf 16711622809) (lf 52232909938719) (lf 3195163)) (node (lf 1302559) (lf 1441185969377509408) (lf 1630362445917274154) (lf 3277139)) (node (lf 31339370061863) (lf 1053962173398212802) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 647215) (lf 14228267092) (lf 647215) (lf 647215)) (lf 16040583343) (lf 136903762043093) (lf 141304291852528)) (node (node (lf 18143619751945) (lf 136353669906516) (lf 18143619751945) (lf 18143619751945)) (lf 105015911211163) (lf 778273) (lf 3506473)) (node (lf 14966579351) (lf 55531042021443) (lf 68726792478797) (lf 3375457)) (node (lf 6789194545579406164104) (lf 1062963875027697860) (lf 1657386792662171728) (lf 10200743941)))) (node (node (node (node (lf 1335429) (lf 16643981317) (lf 1335429) (lf 1335429)) (lf 1053937981860438178) (lf 16040845519) (lf 2039929)) (node (node (lf 1712273) (lf 116558433779736) (lf 1712273) (lf 1712273)) (lf 12684927125) (lf 745557) (lf 3326217)) (node (node (lf 10404368998033204142098) (lf 139653278580836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1135011022429847708) (lf 15906676933) (lf 3350935)) (node (lf 11476967587) (lf 5839069255) (lf 132507057823949) (lf 3457387))) (node (node (node (lf 1351813) (lf 1105992) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 50033618214979) (lf 208915598770236)) (node (node (lf 10268876947) (lf 131952670539816) (lf 10268876947) (lf 10268876947)) (lf 8120639529) (lf 1826911) (lf 3277077)) (node (lf 4093911069) (lf 17114325151) (lf 136905372803241) (lf 3408201)) (node (lf 1368103) (lf 58829979639883) (lf 8523751535) (lf 3408249))) (node (node (node (lf 756683911430455428) (lf 16912539772) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228243495) (lf 1761367) (lf 141304358756543)) (node (node (lf 10268893331) (lf 14630469704) (lf 10268893331) (lf 10268893331)) (lf 34638710399019) (lf 69825364418591) (lf 3178789)) (node (lf 2080595991) (lf 5033730115) (lf 15906726059) (lf 3473749)) (node (lf 10920724719606218145828) (lf 7315497035) (lf 140203907735727) (lf 3408255))) (node (node (node (lf 1695889) (lf 14630920282) (lf 1695889) (lf 1695889)) (lf 7583703087) (lf 119311374647448) (lf 3195139)) (node (node (lf 10330428900450345598984) (lf 125358687682646) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 104466155389082) (lf 1925349) (lf 3309867)) (node (lf 2214846489) (lf 55531042086981) (lf 62129722662957) (lf 3490145)) (node (lf 8560118009301034123400) (lf 6376005711) (lf 132507192107241) (lf 12482723845)))) (node (node (node (node (lf 1597575) (lf 17046683653) (lf 1597575) (lf 1597575)) (lf 3020251173) (lf 7583965263) (lf 25233924152)) (node (node (lf 3422740499) (lf 128653061865496) (lf 3422740499) (lf 3422740499)) (lf 12617810068) (lf 8389353557) (lf 3260685)) (node (node (lf 120407060603027) (lf 139653681234026) (lf 120407060603027) (lf 120407060603027)) (lf 8523341883) (lf 130307766132901) (lf 3473729)) (node (lf 1400995) (lf 118211393151171) (lf 139104127590605) (lf 3375473))) (node (node (node (lf 188423) (lf 14362402902) (lf 188423) (lf 188423)) (lf 15906250925) (lf 6107586627) (lf 17181941948)) (node (node (lf 14295408787) (lf 12482838586) (lf 14295408787) (lf 14295408787)) (lf 1515689) (lf 6376087583) (lf 3277079)) (node (lf 499741) (lf 4228325425) (lf 136355080077480) (lf 3539273)) (node (lf 10846892702916925472774) (lf 120410416455883) (lf 69826572574767) (lf 3506553))) (node (node (node (lf 9887797121271134814212) (lf 10201735192) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11879702695) (lf 1540278906820018198) (lf 140754602934462)) (node (node (lf 10671546515) (lf 16643981384) (lf 10671546515) (lf 10671546515)) (lf 32439015923739) (lf 140202699612367) (lf 3162407)) (node (lf 6375858207) (lf 13356277955) (lf 1941613) (lf 3473751)) (node (lf 92919941079177) (lf 7315497029) (lf 1144046262788374702) (lf 3539327))) (node (node (node (lf 1433759) (lf 15704662122) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 136354006204568) (lf 3285391)) (node (node (lf 119309428007063) (lf 138552827412566) (lf 119309428007063) (lf 119309428007063)) (lf 8389107771) (lf 1925283) (lf 3178801)) (node (lf 270361) (lf 125908377182403) (lf 110016382146554406048989228) (lf 3424613)) (node (lf 58827831877675) (lf 6375989319) (lf 141303419347121) (lf 14227767301)))) (node (node (node (node (lf 873787397950718084) (lf 1105937) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 101553901283135817486237712) (lf 141303956054201)) (node (node (lf 10403111059) (lf 139648178307096) (lf 10403111059) (lf 10403111059)) (lf 12819161239) (lf 696397) (lf 3211535)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 69823216705567) (lf 24025874502) (lf 3424579)) (node (lf 55528357437477) (lf 44535120437257) (lf 8855504637150434525356) (lf 3482023))) (node (node (node (lf 1237127) (lf 15301927012) (lf 1237127) (lf 1237127)) (lf 8707709976289488486564) (lf 5704933445) (lf 210015244632158)) (node (node (lf 7822122132367603810436) (lf 125356808634426) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16711622825) (lf 8523604047) (lf 3473689)) (node (lf 10805813397) (lf 11806195463340117327904) (lf 61030211084331) (lf 3342667)) (node (lf 11745419427) (lf 129207314800843) (lf 69826438324303) (lf 3375485))) (node (node (node (lf 1417373) (lf 12483436602) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 122060287959238) (lf 141304358969585)) (node (node (lf 7895918115861830975622) (lf 119860995244116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11584825526706189451290) (lf 1004422578034032798) (lf 3326247)) (node (lf 10671579287) (lf 1630403) (lf 62129722712109) (lf 3178845)) (node (lf 128105521160359) (lf 15906480331) (lf 1974385) (lf 1106053))) (node (node (node (lf 1187857) (lf 16644186232) (lf 1187857) (lf 1187857)) (lf 797232803100295312) (lf 6107521051) (lf 3416479)) (node (node (lf 7969822190145161576584) (lf 131956025983066) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11658900734477227884572) (lf 195720318328900) (lf 3227955)) (node (lf 2617548835) (lf 1026937276495052932) (lf 132507057873125) (lf 3408231)) (node (lf 102816082665643) (lf 14027448519) (lf 9445818464107210014928) (lf 14630469637))))))
set_option maxRecDepth 524288 in
private def p2464130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac30b4a39895e12d451c4a3d90c628ee1b684fe9473121443749418cda250251ac6110f5a1a243a88a29871e114a4f9c60910f5273e51787c08c8b0c5c32247398f761ce21c0c35907ba0e024b8c18d053a0a524b4c04701e11fae47c846711d51b9623484628003273c00089690fd60abc4b487eb0002030401380230c261ed434182a50dca27ca4b4c7f3000225a40008a29146a03043f087db13260a8c0de8465062205a403e84db12e128de4a68610946b0e8c15e87e6946706ec152497192e2205a518c4410e9628be33f8a2d8f5e1842514c7f3070628a2515c9bf0c2125a64b487fa945300a40118a2a8e671e7c3994969945225a2515c3a514531ccc3418a278f6a1842508c8070ac2200a4b4c029004625a24e7c3a305721f9a3a4c2c70c4d1b8616386248003203c370800107461f9c3a489cf1421287e29189ef835e0a924e7c029004611b423587f70fe61fec4e789aa8fb31a243a884528e930aac31240fd93061efa065c46b0c51000640789ef101e1b8415587490746030400087d9019626a4358866d0e060ad40e1861b07461f9c06087e10fb6008402780ff01fa04fc0ae81788e930e8c3f3862908d61d243fd49cf8e961d3c33f86830e5e1de44e783a88dc31b8440749cf943e273a512c4bb13ce288e4b6845294431ecc3aa4a058f9a1d42370c9ef0dc11d261d187e7058e1d2440b865b102618a42368a048e930e8c3f382c701822784314846d0fee26ac3a489e68dc31fec1d187e7058e11ac31386e1102e196c50e8a051025263613a81d48dc31fec1d187e7058e11ac3138629018226a44b28311035e1fcc3708661131a202a50cc9610ee51b8631d8027004628643f581d10dc219fc3ba8665143f14a44e64a1d88d6286e05d8446943318ec505c52f0cc91c2e35187950e15275e1c7851e92e318443d687af0d1219fc3e587750c8227d42dc880309de201a1d1c3a3101e0ac4012802313ae27fa1f8c3ef07e11a9e0148023141519f6034867d0d4d0e8e06089710745285e20e84ec942b1df43e6872c942712ec4db4a0f824212324e6c9f510050e8e3fd80c10746283c3f982ab0052008c15687eb0c4a14bc296880b100610744fa89cd075128461558626941f278450784670fee1fcc5088a13102d284632d8a1094272634405866114231284409498d8052008c4c64a0f8fc21f6c15687eb135225940de846308c2102c0b4807c87471fec06083a3141e27842338a10941f030450787fa94231fdc012802302ee03c435e86810e2a0d0c25082f10c6e204a507c0250046283c34186bf13fd283e23183830052008c39983a50fe5283618882a2940b12843fb43a387460c4406089a887471fec0608029004a008c50284670fee1fcc0bb80f10d7a1afc34086830ed61ccc25088130cc2202c20e84ed074612bc1c18464940b00a40128023140a205c32f880b02ee03c435f86830e661fcc505c41d075128163fd80c11409282625784ec940f0aec3144a05804a008c0bb80f10d721a243e58461140712bc3214a0186ae0e624ffc17701e127f609082ee93f7163c03246e98d0e1ba2371c7b30dc527e64c1877293ef170c31f49919322257a4fac029004e140a4f9c1af03a127262c989c893df03044b8c029004625943f989ef071e25c43c249f18b5e147a4f7c1af0fe627b61c7852293d716bc29049e9864e0baa4f3c4bb0c85279632089e3926a1f2a4f0c3111351277e4c18766932f19544cb865693bb098c03e49db8d021daa3a4c7490f95276615d862693af1b044eac6850f6e18524e9c4bf09da0fc61f8863e93a3265431f49cf883a202a4e6c72f13971f0c3ba49c98b2a01924e3c7b7138b1dc436049c392d619024e0c5b90a4d26fe34087b08d8b1eec36249bd8f621ecc38a49bb8e2a1a043d886128d8f1ef436349b98ad614024dbc5af0c7d26d630a89850c8526ce22983f90c7d26c634487cb0c8526be18282ea935700a401289aa935b18543da894b0a4126ae213844093530aec15149a78d061b924d2c4d1077e12324d1c375088916662cc806493431f0c3e0499f88ce18a24cec4670c4d266e25a864293331354232499789ba173c03e4995930a18524c9c2b70549264622087790f3e1d3a4c7c7c30e95263620e85af075219044c1872c93170b1431449898b8619024c3c5af0c3219044c2c7ad13071f343e549818a3e25fe4b087ac92fb1ec43d9879a92f7134c2324979871a147a36dc7ab0db525de34489758f5a185a4b9c6e50d061ed430b4971874a1cd6342873492df0e4c22983fb0a3d25b63aa896b8f661f42394c7ab0e5125a61c783a4898710c4261839308a5259e1c1851e92cb0aec1524963872616ec28f49618f9a1df24afc36d0a05257623384608487090c0fe495b8e721eec39049598ab215124abc199052d25562b085428f131f343c449538cbe194a4a8c3df0c65253e2e6865d0ca525363ba87c30f5d252e3cf87829293048424349478d061de23a4c6890e9124ce3448932928b1a7c338c0570ce21a4a4a1c5a90a412506335800a927f13d427b801e927b002c02b866b12771eec34849398cb6195249bc751126b1a243d6861092671df428f458b8b1616240324931877e24be26b8484925b002c034866f0f7a1a7a495c69f00d124a634087c4924f183430987a50f9a1eb2492c0bb0529) (ReplayFast.packedGroup 6 0x1f14533813709421294433846710c621ac54d861b0b5a21ec301865f0b4e1a0a2d6c81d0fc201fc20e86850bce092410f85ad00ae1a44336869d02ee0cec03480eb02aa13b254dc877153621ec20e85a90bcd2a760b784ec9537017402d84fb0b46023c04686051533169c4eb4a97946e140254ac619129a1402549c427124d2a2632d86368ec31d845448636952316ac53e863e951f05dc50b4a8d8f5a1a243e58a8b8b7218fa544c76109f6017402d8a8910fe19842cf8638951328dc54382d10a012a1e3b088770aae158431c888294df0c5c4cd46358cba18d23b0c87705e21d8443f8a6f0aae15842ac888310f60c1442f8a2f0f621a0438a8a8714e2221a543c2b1150b0c5c541c177068529c632e863294df1d8443f82d10a021dd433f87af145f0ac430b476181c201643f2876110d6119c05f8019003613ec27c476185e221dc3b08a2f0aae1564537471b8fae0d0c343c6870e3528be178876105a221dc5388a2f14fb1f2c34487730a0129e62ee860694e30b4443b85010ee61a243a8877d10c60e3c291851f035e169c2dc88870ca612bc536c4590182259252ec38f147f16e428f4a2f8cc2196c43d88870ef316ac19f476185a221dc441856114ce1f1434087770a011a0e443833f897618fa168c87703320b4433f86bb0e261dfc33b887f145e1d8442d8683052a0a4405182f1060a220c3bc8857055a2494060833e8ef311b43a7c4a110cd1a0e0cc876110b6016c02c8a3f0146298c4358a6d10ae11b4079886710c6109c1b684410e9e1a0c3bc84ff0522155c1518a5d061d29b642d8a3f01460664156892501820a44178833f85460c440bb82ad01e2073419f4a6388d6218c42b8177008e0ab40784a3f83320a52517c677057621fa4ffc74b14cd24a60e285e88ec3023404481e703e206bc297894310f51d2e49487768dfb0aec14846c1883a179a342c41d0bd919de51782d0873716e429042d190ee1f041cd885b14c621fc3a582d10572215c17882ab0c2e1ec434087150f5a1a243be8a6711060c1442f817706860d24188831704ea0714443887b0cba1954335c5a70a410b463a582d10572215a168c199052e298c43f874b0556185c3db86850d82028c16889fe88e30d941c383a485a30e6c42d874b147e21dc531887f08e20aac30b87b70d0a1b040518a6d01861ec4340876b0e2a066c0cf87a70eea1d7427d881d0fc201fc0e680e314e20d1c37e82d1110629e43068691085f10cc4a042d1862210f443b881d0fc201fc3158a7d09da04dc1e880570d221a5c33686770cd61c243b0800b05fe12b421782d10762120253ec05d00b612bc25d88870cae18e432e859e8dfb21dc3f0807f059a0a2437e866d0d221c1c53c8a7b826e0bfa53cc56105fa13fc1ea805694db0aac492c17701d51d2e0cc829103320e6c42d8471124a215c5318a7910fd11c65318a3f0736216c0cd819f0f4e1dd43a5887710ce29d4433844f033211c4213881d0fc201fc25084a31106015c348866d0cd60ae4536829106ce0c14005885f050e183251fc86b14f60ae44358a7b14c60e6c0cc8a7d10ce28fc53bc4a1110528fe0cc87750736216c0cf819b14c621ac53d8a7d10ce21dc02c87e5147e0a3405f809114ea20743f0807f14ee0d9c005866b0cda1a44251805694ef29fc27f4a3f90ee1dd4531887f0736216c0cc819f10d629ec53e886714ea215c155881d0fc201fc51f87b10f6e1a0434287150d820a5c1788a77060a0294053885f02ee015c1a183490d220c540e6866d01de1ac40664a7d90ae216c43f843d10c628fc3d887b70d021a1438a86c114f92a061b1844a94ff155c31c4a7d808e0aac40e87e102ee03c407780a301260a5c178834302a60334358866d0d5204d40554a7b8736216c0cd819f0eea1d2c43b881d0fc201fc53d885708d2218c433836d14ea29f40518441094610ac216893c94fb022c04480d501f529ee1cd885b14c621fc0cc829114f329ac53bc2f114e129d62b18a7386de13fa538c2b302ee18643d887b70d021a1438a86c1069207340784a638eea21dc53184ff0aae15842ac888314df297c43d4a6d884e1104535c0a3052927ce047808d0aae15644f94a69871e115a533c5610c5d298e531886294cb0aec14a4a6394b60e6c0cc836d10ce0aec236806d00d6208414a80b701be298615281950381297e330863294bb01b403583050662196c3194a5b88ce218c1b6886694b3156427f4a5780161b64337c7bd0cdd29560bb8348928b05d449dc94500d11b5e02b893b0dad2936111821d06910e6e43b839b10f615642d48a4c94a728541d04a4d8eea0664046808909fe293443f86110f5a1a243be8a518a4206bc527c2b703cd2936431836d10ce119c4358a49871e10742f389330f2d0e6e0cc8a490735292e2a48545079e0eca524c877056e1f04046808903ce07c40d7861b10fe18443d686890efa14842dc88870cba220c2b0862f148b0bc4148439b90ee0e6c2ab85610c66220a1cdc775033213fc431836d10ce291443f8a49073524d649a877c94930aac158892510ad0e6e43b819910c60db44338a4510fe023404486170f5a1ec434486810efa1dac15b81e7035e148429185a70b720e3c1cd888710d611a442b8a478ca612bc0bb84ec948b0234044852f057e07c2521c5dd0c0929063488056947f)) (q (ReplayFast.packedGroup 6 0x1a8a306c7a90c1910ee3a3843a86ab1c7c1aa42898e020a22352c6ff051108a637a82288d471bcc114469b8de208a20c5c6cd03150566365815880d31a9403446978d4601a202bc69b00ad1a5634a80568cf71a5c02b400b8cf6002a33cc679001519d633a800a8ce719cc0054b738b52275a13bc08504ed02ae01280aa8343009c0d040cd806e0332064c037019106de01c81b6872b00ec1ca437380520dca1b8c02906e101260118048883f021c20f404b8046012a054c02501512db60468b6c94c3023c5304ab988d62ae2500c0431401109604784248733010c1cc437f80620dfa027c03d009d108604784208847023c21140bf805a02fa13fc08d04fd0a0e046828282f7022c0bd404d807a0132121c2150485037e01f80de86f700c41bd4281811a0a020bcc08b02f1070602081c086fb00c41be41ad805e06b2584c3dd16110e06018838096e314b43144b6f8346069c1074b6d84560a025b5c3bf09092da63e586408f4f1f0c3d3478f8f3e1e3a3e0c7c10c2915462a8848a8f171f0c3c547c18f821eba5b3c16305d52d9621888dc8b07160c2c2806496c70814174469d8d3a01a25b0c5af0bd52d7e118820e96bb104c2764b5b8982190a34cc0570eca1a625acc4c50862114a5abc55b0c5d2afe20e8abf067d2d56276879d8f3a1e7c3b64b538e660e9a4fdc9fb0bcd1c2e38580688cdf19bc00547238f561c8a5a8c55911c52d3e0c982e8969b13bc279820f05d12d2e07e862e8f831f0c3e0862e969309741774b47896a2a2a5a2c55b11c52d0e2698658968309ac0d781e6967f14b43124b3d8ad62ce23e6c5e70efb1f343be4b3b8862237a59cc5e913f718bc4d087988b3b01a434e868a8b2316444fd459b8b36018c2ce47278f761c9a59bcac10a412cd6030805f0b3d2cce31b8b31890e121411e813d12a20192597c38f138718443a884588f03270c3c04b2d84c2083a595c4b909da0fb42294b2982d20cc2593c41d0b52156c2f34b25852a0a440a180be96430bdc4604a6187c610824cbc997007e01044b249979642298432f8997065a2c923d3c7a70c192c965308b21065e01f24eec04113b92c8e2e783290ca919b6297866c9643136c4a74b1f8b9e2c761968654963714a428e4b1988ce111a530c65f011a023c5388b190ca6181c297806d10422764310845b14c12c6632f85ef162f0aec3124b15860a18da589c3270ca92c46425807c961f05942324b0d89ba0cbc32b4b0b827a122a34ec7bb0d392c261ac83c49433147c50c84fe960f00b40a189c8960b0e3c2588acc960700b4018844a960319a43294aff80d2032435187950d6d2bf6188865895f70c9c1544af98332140257bc65b0ca52bd613a85ec8eef1ecc1b1877709fd1d363d9874c95e71ecc3bb493f8fca208406d893e95e31f4435ec7b30d791e0e3c187d28e631ecc39845538aa60bba2f1c5e3068d2bbe2b58a3a95db0c443204aeb92961d5a4bbc9770ef91c5e56f871695d316e443b496b8c1a18fc4b587a8958b2b142f34ae786220a82572c5ab157e2a8a571c2750bd52b8613a87d30bd62b7e3cf879c95bb0e3c56dc41d07412b56036806f15a92b662c6808f011a1984294860895af12d45544ad589de176234fc3170c811a4e034869f0f7a09cc349805695a716bc1c78a230c7d19de43b85590cee1402350c6a100d126064c0861095a309d442d47558f661d545144acf871e2b3622987570f071e7c3c1851e9597163431a4ac98b722aa23b7c7710edd2b1e2b584fe958b10744314ac3940a1d9a292ca9b0a492b064b087be957f179c3e5c7cb0f9b1f343cb4abd8cc6181255dc5af15512ae6045808901aa2ade16080fe956b16a428f4ab38116022415582b110ae035423480fe956303543724aaf82ee215a556c46b10ad2aae23587489553278c31f4aa78bba180a340c7810d021f4431f4aa58aae13fa3d8c7b10c212a862908a9b8fa21e963d987808d131a243d2860c93b7006400d84f88f63276c3d849d584ea074a3a8ca050f591a0e22a89d50eb119fe43b82d10cfe1a0c28087730d121df43a8808f011a197c30385a71523147c521c38f10c51a0e2ac868310f51dd613a85e88ea3221c43b867f05a213ec047808d00de01b425d8a9110f61a0c28087730d121f2c53c808f011a017402d86610c7e168c2d386028cff0b4443b867f110e12ec548887b14862a84431467f90c61d4430d887705a2220c2b085010ee61a243be87750cfe1e6454d47518c360b443a88501153f155c31947518ee61a2455288630ea2109c54f8866954b186c02d84fb00ba167c3194aa38b5618fa550c5010ee61a243be8a5c952315645484a9f8b5a13ec02e87e508960d6c1be4a4390ee023c046806f00da155c341861b14851d461c7865f0ea21df4229851f095e169c32949f3857e0a92341c56113e6198444145ad85a221dc05185ad10ae1a0c4338a9f08d621ac431842706da264254fc87f10ee0b442d688570d06219c543c8630ed328dc4af46838d06220c236846910fe21ac30887ad0f5e1a2433f87cb0eea14042ab855910f629c4443876189762a2a348c2f10c711a0e2b084a110ce11b454b887e8b5b028c1688a870ec22a5c2d6887e8cdb0b1431245ad90ee0b44441805d00b613ec2d1808f011a14043b987750eee1a2433f86810efa1f2c35d87690f32) (ReplayFast.packedGroup 6 0x115a63fc015002e00fa264c4c913ed31ee2188c7a98fb118c2058a0098f7131451444cd899a27da5f5c08701022faa624c363189131e621489268d07109c3414c778d8a02523ecc613084e1f6263ac35706f931ce3d289d698e30e3c4654c41810e3102637c5b70c8116662cb859898db0db452c436986d20e82635c03b006e115a634c5ab0c81319e4c18bbc981f0ab460745718ae231920b7c41d094a13b4253816e98cb129c2528a408ae30be42b8862e925327ac2b589290a01318e1568177068d31862b785e898bf06c42904c5d86b20f741be4c5b8a52199262cc4a111d5315e56e88da98ab0e3c1d04c538d1a1a52628c4271451313e1898315125931362298c3f987e0e821ebc41b07ae179a625c38718853126051844a988f11a42234c458b860e343c189f6988710cc2294c41810a17aa421c087108530fe502872c987b0b040654c3b884e114a61cc8e5091e23fa55bc0d508d62ada61bc41d0bd530d61c788f682df05bc49d4c2998521212619c09505b530c609884ec883310642ae85e6985f0bc453f4c2d8b722452615c047074930a60b1848a984f0f442764c25837e0a82611cbab10d130865d58892983f161c31c4c1d982e121260dc049074d30662468c1788ca30561ae84050731304e17c862f04360b62608c31f063a24aa607c3171811303616c82dd050e043a605c3db0841302617b8a82980f067c2ba850096db2db43df4c058926300e25088de90370ed439f80571036002a04ac14f012a043a600c38f074d2ffe20a838b074d2ff60ab84b912552fee00a870e97f300543ae4bf78d9a0b6a5fac45908a602640644bf38b72244a5f8c41509d92fbe233846d112100960128023074603b25f6c18505bd2fae1d4886097d31b24087443b800a002421d49b3899a26ca511c4cd144627da3aac7550fa12f9e143894097cb029c0784be387060e825f0c36d07492f7e25d8bca97bb10ac216866e97b7064c1064ba988d62ea25ecc42711f12f5e4f1864297ab020404281d497a7092412881ce97a32efc4954ab990ae2ae44354bcf86da141a5e6c42b0c192f2e21384549793109c3064bc7802e004c02043cf8a8a0f3c2a44bc5808e0ea2599c56d0836179a3b1c0570ec612b2598c637166218ca585c6370c6608f45818b331616161c2cb8065027a050c245844b1787101c5844b0b8c6e18cc11e8b0316662c2c0a1806512a2122c04e8820961708f4581844b07ca0df4032835916152f062e08640977f128c24f8670977b16bc34f4bbb883a2b8a5dcc42b085a25025dbc317176b16e43204439887219ca5d9c57900ae1e4a572c559083a2b925d8c4670c452ebe2d48774975b0d8c2224bab88d22ea606a8460974f06cc0d8892c974b11a42224ba384ea0d025d0c0d505452e7e13a87aa95c310745704b9d922210744694b9b8e7229025ccc8e9091e240a5cbc48f12091f663ec87ac972b109c4b54b9392da18fa5c8c6870fad2e3e2c3863292d716e44b54b8d871e236a5c5c8db04ea1a125c4c5b911e12e1e4f1882e970b1e9c5164b838b72241a5c0c31f063a24ea351c19f05e609c40fb86a28e9311b43a4410b821624f25bfc087010613b25bec8b9091e22f2437c86f002e004c00a870096ef238424788fa821b2ddc08646a38aca1a8a5bdc5650f3d2de646f84b111b92dde363892a96eb10c422a4b6d930620ba427c84f10a712d425d88ec909f23e42588904840308042aa484b89262402423c4db09ba005a421c41b082e24ea41fc043007e118a41dc401084920de44c8af5111120ce24988fc905f0c5c321481f903e20ae48b8561121d209e48b891d104716a42a1482182c6048a40fc4ff121d20562d688729003158427f47c38f8624442b089088feb107402383a68bb7103c2ed87ed80ee138a3f4c02f005a0a523f2c07500e2138a3efc16701bd1f6e0c88290809f022402747c38ab615ac48347bd81b60a8a3ddc295052608e40d647b387820eec1be84448f5705dc15683488f3f067c280401f901a007a3cac7fd0f3d1dc63fc87948ecb20543b8475d90221d923acc8190eb91d1e40487588e771fd43a3471f8fd21cea38ec8050e3d1c3e3f6871c8e0b1fc4387470190021c1203ec7e500f91bfe3f28700807b1f8c37f402b805600f2019c7dd00651bd601086f48f5309545b6404f8056013a026c02b009901260408048809702040254049806a0122025c035009501f63ef807c802f005c03e4015802a01f2009c01300f9007e423801e8f3f20dc00f47959066007a3b8c84f003d1d96425801e8ebb214c00f47599086007a3a3c82f003d1cee411801e8e3f20fc00f471d904e007a387c82b003d1c1641d801e8e03208400f46ff903e007a039c073003d01c6038801e8087010c00f40418082007a01ec03d003d00ce019801e8deb1f6c00f407580ea007a01fc03f003d015e387805680171c3c00546d58e1e1b5236fc70f0dbd1a3e387868e80d31d9403446798eca19e234bc7950d2d19ee3ca867a8ceb1e5433a46a58f561a92339c7ab0ce51b463d586d08d6b1eac35a46ad8f561ab2346c7ab0d191bce3de873a8ddb1ef437646ab8f7a1aaa375c7bb0dd51ac63dd86b08c1b1ecc30643558f660d5234dc7c30d351bc63e1875c8d9b1f0c38242298e3a08a20c5c71d03151b0e38e86c28d971dc43ac46a38f3e))) (q (q (ReplayFast.packedGroup 6 0x216c431841d09de21dc2d484f309e21bfc048881d00fe1f8413a85eb0f361e5c3d28983147e14845518389071a13045d34a4589de21dc2d485090a5a218c42d8a45110618e41788275083a17ac3cd87a30f4a1a1c5b987ab15712916296885b0a1a187427788770b52156c13a8a451671350e20e836d0bce324c27f4d4186b60df269fc35b1a3d0a2633a82889a7b107c2764d3b891e12144374d39860a0ba269bc5590a85201640282a49a630a5414881431a6134d61488d3386020c0c0324d31847a0192637c24718dd32ee4b08a051266114c22c85c3086610d465d4d2f823a121a21cc467088910de21b8438821b12040a8812d021934b631b863306122722695c58b061a18da694c4e719c1262632089891022092449545078052009c283457780ae1e4c2bb4d278c26253452c4d25816e02f40924cb5996a121a691c857002a005c009871e9947059406f4c43856205dc30c87b90d0e1a441a1434d869a310a006c00d194532960068ca498ff003463f4599801a1662598c00d16612f1e0068bc680e7003403947e5801a1f92038c00d00e100fe006803e80eb003403a4041801a010241fc00d107d010e00680428b2300342c84583801a160a592c00d1649272600689c880cb0034032458b801a162a49ac93516e534861be844a9a3f0f941be4d1d8b522b3a529c38f14a62ad268dc4c50c7d34663d789cb09fd34060068d009a2f08d41404d0188ce20fa661c2b1198533d609e8122999712d45eb4cc58fa226fc662470f801a331c3ae86ff0b160c3466586190f721a1c2c0801f001a010401f899305520a943878311057209d4631871e99970aac158829301721c7a663c00d008200fc4b24caf85260a5c16281ac97a70adc0d64b03899e0c6c323493d9032203449e8b02901b14043cf880c96072e9c49581cf044219c249ec1b317a6148240cc19f101b066c49e4805805e0a8a3fec0dd05451fe632e86548fd309c43d5407d82be037a006c7e9056e0032016c38f004310c42588452802306bc007c0c10551003603e87fd0022003c006870f00422014406802d0eba18443da87330ff21c7c380873a901b0044007800d19951c2e38583208ff30ae43f447f184e2067c0e74701871e0db4615407d80fa0044007800d19ea331a03ec011001e00343f48d010fe20aec15c875d0e3e18443dc86870e0201f440c4701995e2a1203ecd01195e0044007800d0fd21c0415d875d05721c7c30887b90d0e134c008800f001a1c3c0bb87ab068609d4188880d1a2e01f432c47018022003c00687011606123c3fc4d17801e01dc06e8d029a2b03741544d1384ca1952686c4311a1934462e783230cb127be06089ee9a1f18543d68983067d343626284549a1709bc5e84a0d81822832684c31b1275341e26286429a0b197432b4cfd886212c422a4cc9871e32b2532c5d109ae1962408c14b029a190a404c29f08c91f8e12c8280806319642f98656805f098c0e0402180422044016c02d005e2992010ccfd0c1e00c401780210fc6155c29c851c8fc70044007800d19fa1c3c68086130f6a2b7c010801f04ea17a42d487dd89de1d1a010c4ef10120044007800d19fa34043f187dd006200b4010802f0c321ed43d687b91296260c3438295052e0ae4178871f199220642dc86410c7e28fc34f831b06320fdc382869d19ea1d943e085690ace290422584ab0ff133266808cc905e20c445414cc99992003c32a865700fa173c0b38d0383820aa2680c2ab0fd133fe515879a99fb00b40178cfb856e0a5267cc24f19f11b5e36b81b699f309141a04caf805a00bc65745e58bca0d2267bc2f1150533d6016802f19e70c1414b4cf1843a0d02677c5c70cd133b610482ee99d7314c0244ce987ee147a673c20906520bba672c5c50c91338e10782ec99c318544de834297e312e45f84cdf84c20bba66ec25d041d336e1b583d107411d463a884568e1319ec38443f587ea33661a783b299af12bc32c4b5b863e2d6a097c347025e0d0266ac13719a704c41a145b58b6a12fc31f4cd185ee18ba667c9cf0c5d333633881551255332e58187709993003400780110cba331e3b28031005a12842258770998b18443ae4cc382ee0d0c38a89bf145d01f62e785cd00f933065dc86cf03412a7e54f84fe997f0b243134cbd84ea073a65dc523018a2e9a65cc333003d32de1b78367127932d6203848a99670e642324cb181760a4a657c2f1052d32b622b8cab95d6148a654ca15074d329e1c8839312593296185830d00c9328e319830706120f940324ca18f4e1d4a64fc11909153276175822f05dd326e2f38c9992fa184a64bc24b030a07f264ac2eb05da097c5af4c9393961e62648c2bb12ca0a8404d832501bd323e19382e899170f2c1b84c83865e037a573c641035e2b9a494c5750c5d0cce2b585af12521904641851f0efe1e944d0879b0c5e0ccc2f44c838b5e24a43208c83062218fc2b58c8b0f361e6457987a5137e268428084ff13ea27ac31781af07aa04dc1118c850c2221f4646c2bb0541321601d8c84991716bc494863f0ad613942f349298b5e15ac3e887cf0fa62bcc3d289a115be140427f89f513d624a43178c41044605fc1ea813719131a6436981a0990f119c22f4c858ce23202641c5af0ad6093c12389eb0efa17a2640c3f702ae24aa1c3c433070e) (ReplayFast.packedGroup 6 0x7ac56845dd8a9621fc277887700b2220c047887b0b52184c3da894b0a4206bc33f879b0e2a0bc42ee885b15c609d427583488bbb023404481ef03d6144c146844a8b4b12bc33f87d10ed6152c43f84f309e21bfc277887700da01ac03785090b46184443d87b50b5226dc4a588870a3e134c1c1886f10c6123c20e886709da036c3728aae8b4318443da894b0b41023e047808d00da01bc2c686030c1219742ee45a380ba01bc27784f1078a01644418a71110e28e42d1863e8b432dcc431457182da0d0a239c12105d9016602e80590942219c22285711a8211141ad854b10fe01bc1cc845f0c2221ac3da894b0b41022e2b0850080b315c42a5887f00da01ac037805d00b213bc27884f3078a1bfc242886f0b4a21ac2398857092e219c058844b011625dc2d0408b8116022415580cf01f511ce2d2805909e213cc37f854b10fe038450f82ab0566216c0d48295016e11ca50fc06b00da01bc2b8805d00b213bc27883c5090a21bc2d2886b0a9621fc27986ff0c2a125c3da8867129620542d0c4ef10ee218c1c78b730a3e21ec2d385a08b4b15c402c84f109e61bfc03780db1965016e0688cb280b3169427a84f70dfe01745218aa709ea13dc37f887310ce290c2b8862b00da01ac02d805900de29140cc8297061e252450f4a458a962a1c43f4a438ae201b4035806f013a02dc2438867143f125c437499790d617c606d84648b4b21cc2a5887f10ee0b442b08a968ae3152c43f8571110e169443984af0c56023c04683330c2221ec3d787ad139626844c1863f0c8627dc2d385b910ee2af4188881d00fe1f842ab854f0c5e13fc28082f1026e088c1ea82e91702217a2d2c54b10fe221c2578aa90b4713bc57445a1811e023402e8d410a16143c30145718ae218ac2d085a310c5168602d805d0b4213bc2d245a3932e15c42d1808f011a142430385a70a9621fc30887b51296275c2f8886a932f15c42ab854b10fe01b402d864f0c221ebc4d085a30c5e0bc417b8b4d10bd168e2a585710c56016c02e85a31a82128427b84f510ce1bfc2f88445089602c423a457190c615c42f884a110ce1114225854b10fe21ac30887b5129611d407c80f3071e287a3a7c743083d17c6036806b00de17c233fc54b145621fa2b8c06d00d601bc2b885f189a61e0a2b8c35b00ba0df41ad806f09de13cc2858b090dfe17c443d809109de21dc435806b00de137c2b88d448be3023c04686030c9618222b8c54b10fe207403f87e10b52156c30887af0f5a26843c589330ae215141c881fb1281152e431805d00de152c43984ef09e20f14036806b0be22b543a788870cfe12bc57b848511061e0e249886e8cff1d3c44385f110f610742a5887309de21dc2d48a450cfe220c32d86330aae179c3cd87a10f4a1dbc5b984ed10d605dc556467f964e1e6c3d28b730cfd1d3e2f8887b083a152c43984ef10ee16a402e806f09e20f14522881d00fe1f8451c863f188a1f443e987d50f4a2b7c3b78b73073610642f385eb09da21ac2af8245026211ac338885702da24aa2f8c54b10e62b644418a450be219fe43584670e9d17c62a5887309de14a443b808f011a0e3c2f886070cbe221c2dc8783067d17c62a58873089e13bc294867f0a1e13cc27886ff148a17c4370846f102b02dc225467f811e0234036806f0c06182432f85dc8a97152c02e8a4509f62054553454b90ce218c521887b148a152c168867f12be21ac3b989830f12265c52f8a76932f21dc521887b09f6016c02e85570b46265c44385b90c7e150c1d58a388a97290c43d854b148a186c047808d14f2298c3024a79948621ec2a58a450c3617bc3198a7694b7109c567454b948621ec522854b10d619fc213838f14b6169c2e38acd0976221a52dc08f011a29e22a5ca4310f6023c0468a5b0a9629e63018a638b0229da2a5ca4310f6023c046854b1a8e182252dca4310f6023c046806d00de12844418661132e29e2521c4fb148a01746a08a4310ce112c40ac815148f02dc27b84f50dfd290e53b8a470bbe13ec522808b011201ac02d806f00ba296c319859f0a9a152c27b84f50e1e290c4438af70576137c245809f013a03ec553846e9487296c31b830510be291c43585af0d3e1f443d28a4313e1296e523886b0cb6221c2d784bb136e1f443d28a90948f2914431841d08ce219c235885714b61dcc3bd89830ede298c6a68d430b4e16bc523888694c7155c2b588830c6618e432d8305110e2ef442f4a5b948a119c433886314b6023404484ff0a062bbc2ab8199110618cc31c861f0c36196c182829503e2221c42f80a310b616bc34f8af114c52c162d789f109761a02553cd410895291602e8a4510ce11141ad837d154e21ec5228867088a0d6c223806d00d601bc02e84ef09e60e6443b83c50dfe218c2d4809d0136122c231886f10d610c45824aa7948a219c22289d9011e0234036806f0cbe352443984ef0a16143c5534d4980ba2914433844506b613ec1be4a4593b23524522887313b2352c4318d4d8942350c44185af0cb6221a6a5ca4510e62764036806b00de15ac2ac888310ee196c27b84f5110e1bfc2d78d4b13e2252c3e9869f10be18fc25784b5129221ba6a5c383148621ac06d8462948b27645228d4990f6351e3308a769a8b217c55cc1210915291653b89d9148a18a432d8887057e)) (q (ReplayFast.packedGroup 6 0x36666c788f69b2f0c246cac30700c9364e31b8633061216626c8c3ad1275363e24988ec9b1b19746964d8b864e2bc432c82a9057a1f7a6c4c5a911e51446113851099e3088c6784d878c2626164c2869e9a6317242e5801280b301646984d3580b234d2696c0591a59003602c800c994b01646524c7f80b231fa2ccc0590b312cc602c8b3096170164585401580b20052009c0590025005e02c8016908f0164423459180b216422c1c0590b052c1e02c8b06939301644e4404d80b20132032c05900c9162e02c858a9b0b16042aa4d8389e23606279875c9aff08ec14b4bf980b2005c5fc4b1180b2135c26c8b109afb195465382a89af70f942254d3380b234ca6bcc05900ca0ee42424bfb80b2005c5fd4d77881212125b3c16916cd35d61c68415074d30fe61f84569ae72a8432348838b5e220c4f5470f80b2004c00b870e98c309cc630470580b2005400980170e0935c62aa84f71adf097c1064d2b80b234ac3194a1392961f4c5094ad389762b4a575caeb08b135b606d82a89ad7006c06f4d5582be35526b4c1691ac9359e08c82ec9acb05842434c0b8b9a194a06cc0d900e10ff61fe8c0a9ac705c44214d6183e6151207ec69f01fa33426afc36d1431357652086eb03f9356e2dc8a1896db2db46684d5995d614826abc8c30ad622fa6aac09f02452b6e1b68ada884701640098c7e87b70ff41ed84229aa706f41504d51857e0bbc0c981c09a9b0cb46a64d4f89b617443294d4d8ba61952626c427071e0db420e8c4c9a97099c2ec4d4980b2005400b80130ec9329e1328bc780b22f1a2ebc059027601922eac5d500f6175a40cc0271031322e01d8ca6974f00e45d34c81807632021a7c34f19152f6e12e8bda8a1f143c69f407d813e01f24eec05913b92f1e00a8bc69a8f23a44918bdf11ed351625e8153179534ee3d689830ef133fe06d8804964b00640d28b2499b71af437180ef13de07424a2c17112892e062538b80999b33fc2f34bbd808e0ab40ea4b69883a16a43e68b7295e30c9c1504ae989762b6622c8ad592da279a568c0d505720a92562c5b317a12af659285ad00322012559c52d14f12abe1d084e514512ab605d8aa785860a52548c2b705212a1e05d847494f311b41648628839f088c10f81ce94ef197c58b4a63975a13fa52fc94709fd295e0c781ac8e130c1431c42ff8e120bfa2cec59d0091291e05d844a948b06ec1504a4386860d241238276947b155c5384a398a6a189250fc2fb0c5d26ce0bf8500932f295c0db498d8ab22a5a4bbc4bf13ed24fe2e28641049e1482494c2f91251221e68c861091072a6c323487f8d721cb40788c49074913f602382ad02ee09d420e84ed0ed61db4371873115be07545e284fd0d0921ee18d89e690ef0884113834890e7087c13b486f81b60282435c4c110cf0c6c3214863896a18fa42fc56114ce140442dc2f103320a4242bc18d035920762b78a408fc31f445108bca8dff16ac5b487748dcb1604319469398e61f4233fc019024519de321860982a611522f2c1531275177613786928b470c9c15145a1855e185a2a5c38f19761cb21f7c19305dd0b465028983136502360d2829681130c642e2864080ff011c156898c80df0fbc1fd85e680db16ac34f406b8782121202ec2750691016e2d789e480b30164441854b10fe168c30887b70f721dbc343807f110e0b442ab863914e20bc443d805b10ae05dc15885e080b701742a5887f011221cc04688670c221ebc4e58059110601fc44382d10aae29c443d867709ee13d437f85a100da01ac03785dd00b517862f284ec85a30224439854b10fe023443386110f5e272c51e407f8a9621fc04688670c221eb44c185a3136e128c431808910e6152c43f808d10ce017430887af1396016403f87e112be28ec24f82d1044a14ec5d9405d80ba168404488730a9621fc046886700b2220c03786110f5e272c43185a512be28ec23181990aae18e406a82f10a9621fc04688670c221ee434385a100b2220c036806b00de215c18285ad10be0aac54288870bbb123c269886e8b5b0a5404d8b2480bb168422f846106be16b4046886700da01ac037805d0dfe13dc1e28d3a8b5b036c2d045a3895e168404488730a9621fc046886700de18443d789cb10c6257c2d185a586be0e622d1c46508be24fc16845a1811221cc2a5887f011a219c40e807f0fc221ac21386110f5e1ed43d689cb131e1ccc4a58a0512de218c4af8a3b06da0e3c51482250882147c291845719b604d41288ccc8a2308841a041eb8aae178431c82f106810236044805d1a8202320efc2a903be0a8a047c611129a140a046c089089621cc2228a470b590226277887700b2220c2a5887f011a023c43d80890b4221aa044c4ef10ee0164441808d011e21ec2d4806b00da01bc02e84f1078a0224242886f0cfe1e6c2a5887f091e219c55985dd0c72155c562408d811219fc3e8854b10fe13cc27886ff09de21dc28485a30c2221ec3da85a91296147c1c1886316e6265a044c67f0fa213bc43b854b10fe022443581eb0a12168c04641eb811221ac2a5887f09de21dc02c8883011e02362d0887a811312bc33f87d10f36152c43f84ef10ee0164441808d011201b4035806f0b4a023c43d85a9136e221c269886f091e219c55986130f6a252c29081af0bba18e42ab85110bd2) (ReplayFast.packedGroup 6 0xac44dd4e8d85720a52745c16502c202840384e878cca27626ebc9db0245340603d83308ec7142c3b14cc586b212124dbcd33052d1d8e7458e5f1d0e399c7468763136e35a474084af0622317474485a7081e375c00b873b198a19243e887a513ae34046e84e8d86463a1a745c3271d0d3a262aa82e709153a1e2858e86998b004c662414f829e24ea743ce891ad20cc43b18d691d1224c400b8e670ca23174743837c9d131d8c62e82009c93242c4908e49123d3a1e0318d708403099c1008d70998b1d642578cc49d0b2a6c5da4e838c2238dc3d64cc5998a190a740c013080e2ae21bdc7590ee21e543a3837b0e7539064a48e41090939e646988ad11e239e444b4dc18942247a1bdc4271b810d661ee835906f50e5e230839708bd39fe2d788c29cfb18444bf89428ec7142c3b14e7b922e236c48e88f9071e109c2d48acc9cf30e3c6154e778b5a0a9273ac9211226235c47a8bb5071e1f9e54d8a3e804b00943f34e73922e156c48e4e6f9cae1d924fcc4a111711d8e72f8763136e37f40908e41090a0b8c31c89f88cc7198c302853093f30c9c4fc835b1a021f92720cb0906b201d23b1ce5f1ad20c4472086391bfa18cc1788e53027a111c6aa861b18ba1214257864f066201ec13184e308d2264c15282ab0ec6190c3e887d7137e1a1c30c8a8311351d8e46489170ec62482736c4d1002e004c41f439781b60e5c0214e419c82397c6b483311cda39bc03d866509c614c429a8e7188ce0afc3134e6f9cbe35a4720833104ce0964736807b1cd2138c30286631632394c6fe4e459c8a20ba736c07b1612121262ac09f01bd251e3bd89470e6a1ed430b88d718aa23d2720cdfd02c2399c26b832d002e004c7204d27918222fc4628d27118539ae16182929cd30f842104e6798ba1212732c83f0fc9398e009801e9cc31d9465c87589cbf0d6c1bf4e5d8eca1d743a3871d0c2225344004e5b802639666a48e5789421dc24fcc31106c627e272ac90f122e296448e4e53813a38c2728c7c719a1393e70a891e8f871f0c3174e4d8e963342725c4a11245392619989189c870184031830e936f390c4db8d691b3d390e4db8d69002a13cc7214e47976a39165c88c0e9c7b1f0c71e890c9c8713dc03b801d003237f4720c12300c20df271fc3290656005271ec9150ab2246a59ec8b51246243c4648917123a09d42d482f7167938ee197832d002938e646488bf0666230a718c13b024526de03c89b700f638c41984e3793062ed271ac8f913da236a718c4d7090a0edc7184e33921a246c52c89149c630074279837c94a71074529477d96e61df45934e2f91ca109c4794e2d9176109c45c4e11894223824fcc4af13f126de27989b7003a38441be806307ba0f840c88485081e32d4171852f00f609fc302861d0521297648388ef14ba2342708ccb505c618e41888363064e384425784f713f338ac5eb89131216247c5da89f9100138ae49089230c22253440f4e2798b2248a70fc291052e0ae405f49b789e632d41718639064e0d8c70884af09a213dc4db8d5b91b2387c48d49b78f86356c71389b70fa22bcc3d284ff120e23bc5b988d09c530b141484e2791b6245c40f8c93164d356e3e1891d122224244798e191ab5384600e8e110909389649184bb11ed388e25d88ee9c43247425d88f29c3f248c47b89151c3b284c5b94e1b923a244470c85b9159938661c788d49c2f248c6d889149a7734ec3084e158942239a709c4a111c938461db837c9c1f12ec47a4e0d8cce18ca705c8ef11e629644784e0989422372703c30900c932e665c871c9acf34cc6b34e0582ca057c1774e038f161dfa205c46308c2102c2d24e01836637fe2de85209bb300546ec4dfd996a2c242454dfb8c6e18cc2c38599027a050c6fcccb509162c242254df7823e121a6fac07700f217626f9c2870d11042e15782750215358e2348a1a99d7069c14c470d82ea05dc67543218e1a0c8264ccd63068d042e64c8684820b04140854ba3855e2e8a6f8c13d024d37b626e8dec9bdf19746d54ded89b62f1a4bec8cd083a18644be8ae29bd7058c1778b67045e083a6f4c32d1af9379e02082a89bcb0bbc12e82a88ff3173c3fc4de38df6290a6f0c1bd0551377e196832f002d377622580f30889376e00b83971b8934561978d149baf375c6ed47298e521a523b1c8b5121e12bc4428817113e183c46d80470c321ed43db87b90d4627143b7868709c211dc0bb8c0908f210f40788c27026a1d8a6edc169081e099c6ecc013002e1d626ebc40f02d2099c00a4dd599e209c40ea4be582e62f9211bc6070bfe08dc13f4d619ac20ba26e9c2751671374600b8013002a1e52066c0930199373e17a88429b9b19a432b49bb937636ba6e5c5cf0b9a31fa119c1ef03da08cc14049c7856e354a076c2b3008e18644e380ec9b93069414a4dc7865a0a826e2c84708c9370e193865887a315540cb820c86d30f441b44dc18b722b3a3a8c4270ea218426dfcb230caa17342114dbd860a1c2414980b9139136ee243848502320eec0324db98a6a1b825b1c30716c536de15b80589b6b0ac444b4db3837601026d8c5b90d020e6a6d7c27518c536b60d182909b5718dc3198da98b2632926d3c5110ce226226d2c9cf16ad368e2cc86389b430bb40b081249b3f0c8c00a4d9d895e2a2a6cdc5d90cb1)))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc7858a2890df0dec0ee8a0f1dfe360c09080b710dd3bfe25786110f5a260c31f85b9089602dc27884f30e8d283e1bd84af1c9e3bfc308437b83ba0dec7818a0f1de206bc222844b08ea03e46ee82a49e0714ac5078f02950f1114543844a9e073c0c46b891311ea16e47acc693067d3c0e78186110f5a28144c187b5129612141d58f5910ea201c46988f1115a279c25d838f099a2cbc5148c4b1e17054c21a8f0a9eb318443d7878b0b72150c2b48f589eb7171434e4f598c221eb44c187b5129616e451f839b176a159c19f863f049e21a43fd84a71909283e27884f3141e3d562f88f549eaf0ef403a4f53877a005a1bdce271ea6252427884f306f612ec3ca4f53890a30547a94f559e9e11927a9c4651ea3117c06a847699c7338c1754a0f982a283c0214f4f89e23d36279803e9e9728fc4894f499de62f127a3c017023e123261bc8db186e24727a2cd5508c93d0e20e88ca9e8334cc7894f2f936e08b47974aeb93ae0e3c57541dd86b60772091c1231ca633d402f8cae943711b450d4f3f8eea22ca79cce3d1e72246a79ec4d109aa005a74ec4671d393ce648a88d911d23ce44864f3b9306281475888db11f22f645144ed384f63b4a79cc5ab1a85365631c83751b293cde36d81b69e1f3c3c4694f358f5a281475e4f2f9a660ba278ccb8315513c5646989371e1f238c62888f09d6b23bc484890f14262972751c91711a623c44888ea51426275a74dc65f1645154e24185529d1f13640908ce71d0139e60dc82689ccb3a9431f4e5d9226247c4ff890a9b17121424383dd023201925abc747126a1cea569c8d315a6244250acf0d142a3a3a3b1cf1511c918863c585448a9724d4465420b9e5e007a02ec91100ba22b2101c20b05dd077678c8ea30ec60d8c38481dd0a16080c22184670c36188462e837d1cce0a5455c8063032206b439d871d0eca1e543f2852f0caa007c1c785a70ad62862101cf19088e02dc0ee850b0ec63174733820309a22d5a101c1dd1e32142c50d8763088e317405b82028a3321d442088d3100e225c456854b1cf1080e75a89a883bb3a8c78c836303ba110c1018c5d157214dc28c819903463a6a28cccfb0a6d080e28c81e586f226da0eecf19088e02dc05e8ea30e121d8c1b18f350a16080c1ee84850a6e07743ae871d0eca18443d789cb10021d1c73280411e1e171c6c541dd9d463c641b187630e12286c22380bd016e142c10183dd090a013429b8c2907c23cd40d18f33125e13442078eb503ba0a440f2866283bb14dc146866303ba0a9a101cd3300ca0ba410182051cb93cd6298851906f234d4699806505560ba410282030eba1cec3b2801f0e8e10742d4855b19353cce0d18015040e06e413d82e9051a079a798c7b5129628fa781c91f124623dc48a88d91e061842797c9350e8d3cb60df82688f8726843e149ff93fe200278fce1112193bb675c82a905723ad276ac93f127530fe20e838f187d2d5e4d482bb1dda3ae2560cac116ad39660388e589d6b3bb406f4ea39d6a3c642858f1f1daa3a8c62e806100c63cac2338485091630a441084e30032276c03d85c904191fb603d87ec9dab3ad478c850b1e3e31741be806100c63cac2338485091630a42ed882109c6006476a89da841b08342aa4f2b9d8a111a794ced910093c9e27b87589e4b38644794e7b9cf623aa791cec51bfa2c24790c0791ca53c7e3b18eb51e32142c62e837d1cce018424584d909ae3b144108ea7088e276c2e9861b0ca93c7615d82951e3706443dd4f198a160dfa78bce0911ed3c56250891a9e270a5c14882c7017d1d5646b892111ea383c3aa89e69e2323dc4eb88d89e1f3a645a1840d07313c3647b891b15ba2362557c6110f5a28143da873311f22f641c78aae9e172e9c2914f09918224544568c0f112d3c1e03d81c09e0b3aec2dc8e949e0716e44bf89d69e030c5c45b4eff8f5a260c31f85b91dfb245477dc4a111c53be65e38423054d3bde2ad85e89deb027c01f4ef38e6a1e8273ac8c5062e39d2778c9210c221ed44a58e3493f327e44634eed82ce3bb2777c7331789383e70789209ddb057c2444bd997b223aa74ac69f1d293bae18b8ee9897622ea75ac50b1d69054616f82d902a2043a773c5eb0442179a72cc0151cb13b9633486549dc7237451488ca9dc304d45184edf84ea22aa76ec1df1db713dc76cc09b007d3b5e0d78aa09d9f238476788e89973004c6a480151972376276ac55500f60832769c1bd04d12b1e0098d49002a1c74563801e98ab31fc0de82a105520af462a4ed1834e0a42767c33311c93b362048b089d9708bc14b4ec3823a3b0a764c4631d8f036c27b803e9d8b121475b848a97b72f6c1544ec389ee01c2760ce53052d3afe6aa82a89d7b23dc51488d89d7723c475489e69d730a8c150803f037e108a75bc1631ca53ace2578eb29d6b399c3b18c5d06fa122c03088211aaa027429b82b719f607641534c7f802631fc5e382a89d6718443d689831d63190c31f8eaf8b723aa2756c317117d3aae18b88c69d530c5c4604ea78026048a752c5af0b72244274ecc871d3a118a751c52906f9338e1918ce29d430ca426b80169d3f12ec4784e9d89a2108a74dc71d011e1d7274cc4d308bd3a5e33386369d2b0cfc45d4e9391d2109c47b4e9184b2079a747c91511b223dc5b9891a9377) (ReplayFast.packedGroup 6 0x20ba3a5cc070e96287a7c1c12d0a6d3e061c380649eff1ebc3da87ad13423da44a58983143e3df649f8a0e9d87020c04283469c63121c035881508963b0c7184bfb80262fea703c3ed0a3d2d8e7b68b631c0d3dee65286389ef31d0420f4f779a663db617582e902323db27bac5110a01287e2ba8a1e9ee703040754a0f897e13045074f71836617142904f6f87b213fa7b6c20500c9334e3dc868705fa334a7b4c9cb0ae60f5427f4f5d807600e42914f2989ee1c72776c3190c813a5e1dd83e6954b0d8c55281dc94af08b452b4e0d895634225cdc63f0f9e1e2c4d087d115e6022c4008a6712aa0f54111813707e62e6c66c4c118f5e1ed43d689cb1342252c4c1808b1002299c51f893f176a088c1ea81371909217e4e589a110bd2fe63c58bf912a92f9606080ee95cf2b9c29049678c26222615782b111110dee2dc88c0825b0dec0968e0d0b320c3474b45e5860a2a421bdc37b124204b4277852b116a0abc46d86190f721a1c3db89c50f6a252c399858d0a2a245c7008639194a0f241a982f110a2205c44282b9051a227c225804702ee1eac4758d7517ca0d0c07782710bc90dee096837b12ce161c706437b9822244c1bd88c512ce3a9434f87d10fa61e9456f839b035e3bb40d48cfb09e6264c2788ed89ddb246409688b104ea17a42ab8e0c9823259c752837b14561e343e88eb11eca30442578ea90aae3d72608c9671c1a04b21bdc967025a0dec2cc83091d2d26163ba88ac8f1f1e3c3e9496789de2614096858d06f614ac407884910fa231445888d7122639d418b85b9176a1f443ea87d70dc61e943b786871e960e6c62f8389035e0d4c4b38ad11b060aac257889b0122011c54281770ce6375417a8c270d292616096858d06f6304430887ad13063ac42578da51d7616e44c24da59eaa114660a8484825b04b422889211246247477681a9152213bc1788da5122d3bb62288eed025a13bc45a89231192247448b8e731ba716a460d4b2794561e32228c4ef08a204b448c85af123e244c6e988d7164e06a415b829105e22b045b9896711e9374e0968451123e3bb446288b11232244c2ad85af18370bdc6e94451983604b422886109de3033c01f4da7852a13c42798f2888a313bc228496792ce3d5260dceed09de30467b68610964301bc1fb879b0f4a28fa534c68d183511467528984825b13bc0964387817a112a0a7c155029d0c7e1598047018a185c3d687b7140a271422c814f829a03ba096ceed0a560c7c442881710a224844648923122e22d446d84511de223e40d986110f5e1ed43d687b713421b344a58a05138a275c2dd838705ee18bc1ec85690a7e0b6416e860b025a053c5344387934223e40d981af1192214440b888506220bdc31783d90ad20e1c0608153054e24ac15582b90ce2227c09a813112d10e1e1c78457070e2cbc21a8157174d114646d852b116a23244288817110a0d4c15582b909e213cc309889f0eb21ed43dc82f70122036c4a586870f8238041ec856908a216ec590834302da05cc49d4b21862a283e49584a70ce11146290851f035e0e341c482a9174e0c442b8431f9dda14ac18f891f122a0d4c1558eab1ed10c7e776852b063e235c46289130b7222c443e880f06a60aac15c8d831136024434f82f7062e1f443eb87a50d0e3d2c1cd8343071a0e240b68ba6863f184429587b50f5a252c4c1831f115a228c2dc8a3f0c7e275c1c184af1eaa229a18fc52b063d0d4e27884f30a1a3ca414a431f9eda1eb44c187b512961ebc18f835311e212ec5074353900e210443a87b90d0e1eb44c184f109e61d1c06d880505560ae45908ea9112e1f041a0834302e60f646d3431f934211e42dc8a3f07362ed431f803b07060fdc18f84af1eaa0d4c31783d90ad230444eb845107221fcc43087a7050e2e9a608c8690ff62e021a9c3f7007616e43c582cd059e1e9c2a483cf08a20d4c1d988690de630427b6c7ad13061ed44a588b7118216e451f89d70c7e0e0c45d8f6b895e3d5228ac51503b93da64ca8bb49ecf34cc2a882ec9ecb3a943204b27895e2464490891315461f4c56f8b269ec71e2c2a14f619296250a776c50906f5120e01884d309b2135c257850d09e613c45438f5f09060bbc107825d055203047278f17165e3d5a241c121090601047764f5f80be327418081211c3d3d5e46c8f0b8942232a740ce8112913bfe7ab892e9d3f135c6054c35986a23626cfc3251b3d0dee384837a945b260c4d88bb51d3d209e1778269023e00521bdc4ef06f63bfc490892309e213cc3ac8a2d1ce61e2c41383ab15713bfe1bd8f0b1dfe25246c14eff929213cc2788f4f00ea1d1c021807100e61cec00f84651dfd3d765fc85429e1712bc73287d10fa626fc56f8611164f235c48c891f164e244a781c487090a04641dc80649dff24d46e84de7922a2ad448d4bf9875612125a4cf4f1bcd0dee277837a90df004c5fc4681802e108c659437b8d02236c29588b51242245c40b888506f612bc713886f11f23bc41c78b2f0c221eb45028933189628a42dd8435174e05240628153113e0abc67082b905e232c2437c4d109aa376419184f109e61d640908b491ad91a06437837b095e14ac77f88d7122623d42dc868113ad3bfe2578a0f8c221ed43d6894b1306281431f864313ee16e443a880711a623c44568c4b071e)) (q (ReplayFast.packedGroup 6 0x245c165878d121e248440b8885090a0eac4aa8547152e12942de81811ab928ae4a4806b1e4d266608e8a2b1241097e12f82ea8dcb07741f346cf8c6e09ee372863313922c1c09e8df88427006405f411d825a3e0c08e8b810426235c48985b904f61b3c2578a8b1b621f443d289d711ea135410d899903ba37f42fa89db19ea18da4ccc1af088a116c4c946cf823a09ec5c08213025a121c2428b3118ba30542fa844b02761c247a28e7484f72e0410989130b723e0c46b812d1216212440781c308f2239c1b6827b095e2a2c6d88c450fa21f3c57987a50f1629d44af84ff1e9605fc2b2838913321b3c462499990fa203c16584a314821bac39c8b9a84f704b47c18b810426235c48588e706da244c424880f03862fac462827b0fa21f3c57987a512be13fc7a5839b02fe15941c486cf834233043678be70f4d09ee5db88c484272e0408e82131d66086e5f48d2c84272e0409682130436241c30887ad13063ab45da421b8596184448388d1170621c423c87af0f6a1eb43c5894b13060e6c51f8a8b176a093c1fb838919021bb4379848514960eac64b821b0a85084e5f5812d1f0604740e184791802084c2dc8999090e399c598844b0c2217d409d8e530f6a1eb43dc86391aaa35a44a589830d0e0bc47ae839b151606bc13d82a7010602141558348933311e430885b90f6a1eb4399894b13063d745ee8a8a842730045c08beb025a047410984871cce12142258611182a04ec72987ad1aaa260c4cc8eba98032e044698beb1e023a0a109c62b0bbe21d440388e30ed218443d789cb04252fae08e8b3117d317d43844bdd84f621941b68bea842728ec11282129737325c5254b81823a16040ee8f7b07760f9c2fc8632925312ec466412b8b023dea08ec12d08f20474095892912163e2448f47e78fe6218446985b90c7e2e6c3f34929825604740968f191252278c31f864313ee16e42e288751082201c30887af13421d742ba8a97044618ba494cc2d15510b9e5528a86825724a417388c5023a04b4485812b105e1f445798aa5102a3e1a528c311054d24a608e812d125218443d689830c860b9c756492993c604740958f830c221ebc4e5864306222a9422584f51db91d76632831b0d390b9e0958f83025a304417383bb0eba2a1c27b8ab9088a13d422d8f8a8f23021c0408c0110d11d760ee8c5d193e160a173c23f1eee359c03282e7070e3d9c0ee412b8256393a37ac1bd178d04c60988de28af324a45c0412b825a04ac46c88e9121a1bd43b482251102204c29d85df0427127c2bc879109461a62095c12d1c2204747ab8c450c221ebc3da87ad0f6e272c4d08f6913061dbc321894b0c7e094c5bf89f51eba129c50f8d08823b04b47c1811d121604ac4898dc111ce16e448f8561042603f446242138b72247c46b84af1a621dfc3e789d70c8223d4188894917ba121c7818d8b090a112c08f875d174a175c02683b71e6504ae5f484af025a04ac2428e6707763e02095c11d1f0612bc5f48c11118a247c109858504fa069c0ee8e0f174a013425284a7098212fc43e8849101e04ac52087d10d3a1e942e28a50982308fc6dd4be9823a393a11fc585047d04ae25f84c1094e2e045208f5b0c8104760968f83038611e408e812b10e220f45c188d117d2241a095c11d1f06070c23c812b109a220448a88d9185a2fa6308827b8f5e1ed43d6878b1296260c1cd8a3f176a093c1fb8c810712055c35086f30db6292c0c281b6825704ac08e8f8304f61842527c3011da109ee3d789cb154a09ec3d78d310f5e2684460892917d109ee3d784af1a6230442438949090a3c0c08c811f0e8e01941db801504f606e40d1844b017601345274c118f5e3044698c4af0b722fe2608c21317d31eb44c187b512961ebc43a8841100e3da47be4bdd860228de0d38a90825704b40958f1e8deb28dc7c6412b823a18443d787b50f5a1bd44e5894b1306204c4268881122a23644748f8d073628fc5da876906da29d42b2812a8deb128447188650fee3042095c24f02fe32146408bdd1dc10476257812d023a160c0958be91e3d04ae08e85830aae1bd4257812d1f06070c0958be9890e121409d869798ba112a095c1290c221ebc4e585070f5a260c3da894b134204ac698862f05f212fc26084a1094a20c44328ed4823b12bc096811d09ea1a5c24384850776019408b8f288d2f04740ee86f5095e3e0c0e18f911efe04ae47488d90ed218443d789cb1f1a08943da894b0d9a0db44638881109a204c29d85df08f212fc260812b093e3b845d9412b8c1610b4660817f0302148431e85c505c20b6434b812b17d13e4624384850776175c2254f7f8c22128441888650fee3dfa698c7ef105221747bf411d895e1bd408e866383ba38c208ec05f0dea12bc08e8e25090e12146aa8c16823b01ac7c1827d00c604b47c88487090a04741df8d310cc53e4627b8e569f1f24347c6c8d9147623a237ac4af025a13d437a89491e511bd627b84af1b76084c27a894900661bd401e8765097e130430887af0f6a1eb47b4894b1306129c76a46638842198a6b3cd6700c908fe180827d047d3e2e0208992847f08140d3823e9f13244c2dc887d101e2e6c31f8a9b1e953e1e27b84f50eb93e160908949134a0bbc26a82090025383618c8e0c953b015c33887451256107c54e4b919722) (ReplayFast.packedGroup 6 0x84613484f30a1a360c10880b71d9500c6114811d13fe253c01849ff845227fc72746cf8cba1b3a018cc0100620cbc4374c01865a00c24ffc11d011614546f94229811608a44ff8483823a136426b84ef090636fc08e4483823a0e5c28a864f090527fe6008228932f25240384229811604741cb811d0452022c26984d909ae12bc28a89ff0c221ed44a58f571e2e2cbc0608997065a377c71d8e5a93ff134c54349979e2e3d5c15481af13d91fe63da87ad12962814008c52300221162114c08b023a08a41cbc58d14e108a608e8229006104e60ad81391d4d0da609e830e84530c44045852b023a1fe430887b50f5a1ee4399894b140a1a1c7ab84ef132e204c4268881118e245447488b3055e3804197832d1a920fa41cb8f171a5a0e3c66a84bd06d224ac338827103ee144467882f30451265e08e832d0ff20474045852b09de18443d789a10f6a252c36683971dfa27e478b8f570622265c178862f090e040c16e853f13ad265e197850d1d82121a1cbc11d18321a041a984f3057211dc1cb47f981161454173c48708960584729408b823a022c6c682e7023a022c3fc84d909ae247c70a8e791b7d20067478f868ff304745f4808a87eb272c4d0878b07e9022e173811d0116200401887f916212006173811d011619742f947c98cba34c2045c2e7123e3854173811d011617cc0188b110cc7173c32a45f3865e0cb474f886e8117198c173891f1216231417b8a670f8a2bcc3d28a2113fe158408e85f301162d0c01884af1622090429b88f51092203c0e188d7071e0d945148523086a26cc4cb408b8cc60b9c48f890b118a0bdc53387c515e6022c0cc87c90d0e27fc1b1880106c62a1a400c11d0c9e0c442fd891f118a30645d2889b18120aac15688b1065a0a5472980b7009a12340f38f531b65198e173811d1226171c3318d310caa0b9c08e832d1621198e08e8e5705ce244c2fa86628f231e4443046d1894223da173c11d0da20b9c40084d709b236fe1938dbf1af92e0600a80170e39200608e8be905cd1b4617386d1023a19745c084af09ae1364269864f1cf239d21fac80114ce1584045802907aa0bc409b822305d229040f987390a8a0fd42a34e758c221eb450287b512961ebc4d089cb0a6e3c546d48e891ce936a66d488d09d13299c1788c5505d539e672b811c970304742f98dc305cf04745c082e69b53238462888ee970329c46d48b809c5b22ec45b8e2d145138c646e89d71195327e74f8e7885cf1b44718811d05ce18443d787b50f5a272c4d0894b140a37e448a8e7509a6327c0188e9f0b9e30646a44e798ca600c42e78aa5865e3522173caa5121a04747188e6f0c221ebc4e582e6954b04747188e6f0c221ebc4e589a1150e0774552855719a222fa737c4d3193e3a7c01885cf0d023066269816502c23062718c6d1023a197471884d31cf218443d787b50f5a272c4d0894b140a37e478b8e6f122939e608e8e311caf134c2fa81dd150d38c6368811d0cba38c430887af0f6a1eb44e589a1129628146fc89151cae39d678b8e6f91d2109c4b7890d14ea2204426881311b23e3c75e838f13ae0db42b284bd0a460944770893a9caf1b4408e865d1c6218443d789a11bf2272c24384850062305c0b0809f1ca633d4474890d0a6e236460a895f08be066423b82c3053138c608e85f503ba37ca04dc09b01bd38ae02382769bf327e47088cd10ac23bea6f9c4870896394c0b080309b17005472b4d7989ee01ca6b3ce671abb121c729844a9a63171c3294d2d98a223a2684c90d12be23a2600c11d17d30c9c01846d198021b442c1850f070d1b4660081dd0a6e0e1c0ee811d1a12018c1dd8be90da13426032823f150e134c7184c9f89a6194a608c64f138d300608e8be709ee13d429b89311cde300401884d9138e004a600cc011cde0cb40094c0189b235925f5c4d9090d2fa60ee85c700ca0eec74b8e890bf219525f3c65d1a552f761958e3f002e004c3b840d181a200fa5cdc94b15be16cc29082450bd11c6e31b8633060a32941f283df0da33b1422545518e362ed2239c20508e50c262c5863884f704642a88d66843718e4735812d8172162a08ec11d025a14c209fc13f02820a4a0dcc8f3066623da08ecb9b0da22e0413d85f503ba112c2fd8f830612047410d828f102a3dec54380bb051a3b1426884d5009a079c1dc8dd903720102368c12d023a243c7c188db124223ac5cd86110f5e272c51d849f0ed2089440b888509461a543688a410d8a1b340e1847904360684464800505e22e0210dc21b17370474096890f0612248430887af13962a947138a87095e236c49086110f6e1dbc71389c5174a227c158817709da112c40a80a301e20e7c5cd8e2a976f37f440a4b9b89ea3c9a557cbb91be625024aac3830a450c264aa8b9b06123294186859303ba2abc243844b1aaa394c1468d6905452abe5cd8955194a0474096890f0612164c0ee86330bf20f9c186892111d6236c60a836d155e3d14243430992aa2e6c18483071af204744a487591b2e04b4243848516620b94171811f0a6e0edc2f985fb1cf237625cdc955170318dc2fa863894570db446d4999835e26b24aac9990f8a0474491812d12aa232466885571056198c08e8e26800b0014142818102a1255608e8a2b025a04744cc87c5124620ac317813705f6))) (q (q (ReplayFast.packedGroup 6 0x11b42224ac195822dca5a2cb45180d39d677983a6960b0e3c5824045808a22e2726ce270ec63ce41998e109837246c2d78922983324242d7890e8be33a942d489168af3022c15d85790a5a0d4a2bcc08b057617c417385791832306c4ed8e1b09f206540c88965191a0a5419780bb01bd386e1b08484983713dc27a8e67144a186c22480b71db201044b24a259836195a2bcce1b0af228946ad45798af228962338e868af33ad47518a25123a236c47c85a90af1386e27b84f51cce20547304e13857613cc4024d8d91c636344654dd3802a398a6c6c77d11b917c604585f11a5b14b415d8352995332a428f4abf9c4e2bbc7518abf1e15327e4b289a9035e0c447428942957f156c7528abf1e2d2bbe4798e2f1c42386a535c7a513ae23722f8c2e715de30645358923193e3ce460c85f09a17066415d8d2c94d72bbc60c8a6b1c21306604582e717d2186c07ac65701ea194c60c8d4f04ce1a0264fc2e70a692bae76c87ba94d70b9c71c8a6b1c7a2bac488891d167b16e407e4a6b94d62bbc2f8c08b09ee0b9c27a8e610be2036c60a839912ca123403c81d91ca633ea535ca6b01160b9c5128b3c9837194c2e985d1065e329c211896495d715ac19988eb15d6236a60bc9a90182305a603cc1b11492bbe1738aef121a23a4562c8f712362204426881311b20db46268f0d097212f4397872d139625844af84ff13ae08945624b41857638ec4d48c8d1d7206340698abc95df27e4708808b16820b141738aee96830b9c5a08e3d1c2612844718dd311492d06173808b14d627e45a08e109703004c5c04b41858a2bbe70484a100892bae7268aee808b2394465841d0ad60e3c66887c50f8e2bcc39887a515be26e41d385230d0a06640228b4094d714640454a5d833229aa512c3331cea24424f0c0a31e3926460ee84448fcf0db41498291014606644c84649871e2892173c08b0a520b9c2978519857613dc78e880509ea3b62173c08b0a32186c1738649118e248c48a88d9185a1a7c3e887a5147e275c1c1845f11ed192628c85f503ba022c30d84451a15146664f82e70116146449188d9185a352c71288f713ae2bac4a580c10fa627843244519993e0b9c04585290a5e297428c891708a2232445a87490576227c42f87130efe38d41568d8d181115e64eb8bf90efd11462288c868a33022c294852f05ce327c52e84791a961f9c73c88c111e212ec6228a1b11e212ec1c788ad10ea210440388970a3232ec1b587730f7e301c2bc84a713ce29043e88a210f4a11647b880c50d3939e623c808b0a520b9c64f8a5d1a961f9c2b085b901fa39e23f3c9290fcd39e67ac88ba9ceb16e45fc8e6f8efe1f3c1cd8bb51b1b06bc1888c8c9a97119c4ec4a9b86c610e252ec90f120e27642338e2314ba2a6c5454c9f811614a4173852f1c4e327c685891511b224347558c2d176a0aec3e88af30f4a257c4eb8f17033234b65d48abc9a17022c29482e70942327e47488b911c6238447584830ac203f260bccad035e0a825f4c45108bd2e265c488f88bdf234c2dc88da8a732e0c487448391c616e447542e78116197c32b86530bde0774173808b0cbe194c2e785a71d3e39bc32b8529193e0cbc71d8ddf1ba2004c39d871d0e8e1dc41c785611abd03d632980f50cad08462cb8632811700c4696808b0422120a07acd771a95022e0458d2d12262fa428a8031123214e446b8c171bea35744738d0b1aee1764653825b01e9342e20e85a910fa212440788f513ae0e3c21387a5159a1e6c25e84b90bd63b9c6854c17811600c4696891917d214e446b841d0386244c2d4851510fa21244078d8d11ea275c1c787850f4a1cd43b7879b074e17ac20c8ee70e1a09bc5f884ed097a24ac5df8a8711cd14e60188538831701ac0c546d58daa06825e4c7890f2d145e5e488f48a13230c07bc7751141022e0188539023a022c0188d2d17d214542848df51aba2cc424384850c9a10242ec8ca704b6315407ac11d090a30542438c171d32355423b80f701ea04f40f385170c7114260458487023a2fa42428d8b1b66142431c8cf500260edc6524e5782ee225a6f9c1a919f5363608e8d8d090a305c6d980db1ea63d3251bc30b146d359e6b388e09b9b2cd431c4db3865a19626c6cc191685362e19786589acf16a469b4d31847234be09e80649a5b13bc5f44c01877612125f4c0310a612a961ea8f6e93ff0ae406f49358b4a1192365c8c3116e22ec49a88c08a67027c243408b890600c404582118422352c6e6811c842335dc241408b89de022a0c5cd2f00e1022e04580310a66070c08e82111236243430887af0f6a272c3c58adf1602169c599850d121a252c2d38521123611e41f485d11c7a24547198b9b1366150c0db818b19b1143632b82671549120e0188b0102390846045811d0cae194c13384830c221ebc28685d11bbe0cbc108450d934237e2241c11d0116195c6b28d66872f3be406981de81ff05740b280fe845315ac66842118026362a0c5c6df0e7d022e3348031811600c4241811d17d200c6045811d072e022c114811d00622c442e7818b0be619520c5c91f1c2a193c2fd88d709a623d41c78b110b9e12bc462847909de244c10881af0a461dfc3c2878712961b343658a2918961294305843505ee21f4424880f1ca2129c2b48a410d8a25040fd80050315) (ReplayFast.packedGroup 6 0xa1c4ac836704960672626c39711ce2b5448f8def1216246447a8c4d11ad2bae4e382a3184a13d45754c9f89ee062a57ccaf9193e33867298486993f062c1978a4495f32be41494ad5872e385255fc65b1a55298655f8d5a8ea712844864397808a0e5c45d88b90ea6230c53087ed11922ca42d78c8d135206bc0608d5917bd298602284d709b21c141968c8d04ca195432d89f88ea739e44fc4397808a12bc5308ad5072e1fb4594875311f223cc646882f0b5e3b5a3a9c397008a1fb45948c8d135206bc0608427095e11543ab8a2112961f444178e34872f2b5402284d709b2327c1cb865b1ba21d4c19689c6872f12bc26b84d90cb608441cb8753842234ac6dc8f1d0c6e276c0a180be872f196c58b8ce10ea60e5c1968dea9a2715642d48427159a1dd41c8879b15e6183453a8501050e128c40c4c9f808a136426b8ad5095e128447b8d491236109c19689c7191a26a40d780c108aa1d5c4a58943122a305e277851895ab011464f8e790fda2ca44d480c1182e23dc4918eab15aa351a60bc2bb1c12109c7ab838f182d327e02284d909ae30063318a6b88462f1c4b24a61808a12bc53088eb105e1f446008e7914d530ce0e081a90b5929ae53588e4980311e461988e109de30044744c3391d223ac23c84fb1865298602284d709b233fc53088e90cb60cb46898c8c94c3011426c84d719fe198c5308c9f11c12986472804509b2135c67f84fb1b1a0cb4303c9c70a3118063038a610c01198e19686629bd7004c00b8015153e313438e4cff8026005c67f46638cbe198a6dbc5a90dc12a7e0098017002a1cea3a9c90911aa0db46288a9f0ea529ae53588ca9b4b0b2459f4cff802a1dc2672c5a911c5338615f846f0c4d2a7e4e58a9e8c0b197c3364235846a1812364c6c901290e5e4e3839699b3006467f4c3789aa39b2386c0830e192a760b48c368be3177c2f8480d96fe2a72283c50710192b1e00b8ac684f709ec032497d855e25f24c4c08513110e5e161839694470e4c5114cc1804e330265cc01719711c36011870c986f01dc6f54b8780c63cba387c0150e1d2b4e0b48ea087970f2c66c41b58ce2290449581b5128117ce1eb837289d308741128a4d09d217b20cecbd10d420674339459d862a05c46704425810602141a443db948a06ec1968232836b16cc0da852087030c64672436989762e1a07ac65d0be63412022c04501ea13bc1b4848507b60e042a68e9681eb36945d48da501c201141b480f501160b041ac8ad3186e10942ce4ad389e601643f3c1a9100a1bfe0678f4e884b30dc75287e7084a23c447786e11199109661b87e71d4a1a7c3e887a5062e109c5698b7311a2156437f8424986f230c71788f311aa0c5c324459d9176230470e88b686b323e44288885122e247446d85a9071e2dcc20e8e7b19521e9425c84bd0f3630dc13a826f0b39016624283590a3a165c02c4da59b6e369404582bb08de18a2709c36109f136de15d8487090a15e41b084f903220a52698c3170aa11f9e47584830fcd1b862ac8d4281eb011432d808b0dc2188c1b480f508dd0da673c8044821f1b1408740458576022c022862908d60da2609c1a9152110be21a842e94d716bc53540459826011415d84f109e6121c3b2809d013e0a540d48e12982734c402284ef182622ec46484bb1e0a25b47164c13808a13bc69884790942300646e88eb11960bdc18b84bb1e0a192479d87cf0c161efc36684a7094a304c6004d31894201140458b170cbe327e47284ef1b190da664f848683eb05140ae817a808b0aec022890d11d207d4045862906d22b162358ac4808b0aec70883690942022c314846b03ea239446e8d8d008a14620fac1f50cbe022c58b4c6d865e37420fac2bb03e930ce45c88e111ba0bdc25d84a7094a30ca0facc6d03e9327e2bc8293052a390c6984c6d811618a4235836883eb11e463688c71026213444088e9124623dc7128eab084e20bc3e887cf14421834366849f1a8e114c1428287094603041c883931352259433a867304c61b2434a8331012a0bcc0a382dd03ea1a82636c47913f23c5c70884a1094e129447584bb05ee30ce5b6857518031fdc4328a410d8a23ac78b84bb105e1f3c36687d114420c5c78b8f571dc60e3c3058c3308b10da62438579052a0a4c78e81a706d115e604e813b017d022e045857906fe2c2c30d8447090e111409d81dd0b163c8a598c38f083a011c654437f86fe022c2bc865b16612bbe15d8abc86ff022c696837e942724cc3cb85ea842318dc1088ca48fcf23745098e3086ff022c74381c30af239e47598aef06fe10962f88eb51d4615642128c9f018230042ac869f0fa21f3c5798a210f4a1e2c2838f5d1c6214844ac8c6d136607dc2808929119a330422a442591b6350c475437f95de3a1c759806b06fe1094468890f1d5a238447784270c9110962bc808b058a1f9c2128c01917622e445b84bb18991f9e46d8bd911d61f9c57ccc011949109673c85af0d3e1f4457987a50a4206bc4b28c8d02ca0cc403d84251d2e155c2c48af91b6d3a5e74b8f7a95df3a1c759808b058a15e473c8aef12113ace045857917d23a9e30d8b3095df022c2bc8e7911ca235471787e7194a12141dd8aee9d1f238c5ef88f09d13156437f4c93922e15643ba8c930a013a1e04585790a6a39e63308daa980f)) (q (ReplayFast.packedGroup 6 0x16941af89f3037601d22eac2bf12e211ac026846501ba108c242836100ea06ec7538232853b1f846ac87530baa03cc4ef8be9053a243c48e88b50be2324c0cc8aee860f0654154429d9d4a03cc4d2832309a212bc29a85a50c4618a4231829d15122b8431f87cf0f162c6c31c8307050609a40cb8b869637155c3188d6095c32444469889709fa22b2544c909120e23444558ae11545277e07982bf12e22fa44d2c4d109aa005461b49718646354a3f2ce85147d1f8623980f28eb3243c48e88db1b6e245a38fc747003e1d6403a807300e21c7c39d868102ee1074257876389da277c545475381e613dc27784f504f639847c28121134a0c8c1928cb884b7096c0f746ff81aa28ca372cba901aa0b045d084d11b3e2012368c2bf09ea13dc30387bd0242036c19289a513ba0a92303c03f00820a92239c46b1752035426885a508c50cfe4878c19067d0dfe1888d7286b312ec73241b98fc22a2a079c60f020e03cc0dc84731e2d06e607988dd03721b42144c1a91c5106e607981b911e22e2447c860f020e39e46ac88f311de156418282bb0522066428087730f122c6c4ac831103e634e20dcc0f311f2183c083828909de23bc0dc84f706fd0a2627b84f504f503ce30781070fca181c0798e790512238447188e90dfe23ac3b082bb10be1f3a144c0f30c1e041c1448e9b0cbe3a7c6088afa851303cc73c86070fca183c08382cb08f20d6425084271026248c712884d122a30b44b587610fa21f3c510878b17be114c2a280970722062414443598ea612842138813124638944408915185a288c31f896b0aca158c3e887cf14421e2c5ef84530946025c1c8869514821a9439c8189149503ce3f286070c1e041c23c835908e638f454480f310ca238447288e311d222942d487750f320c9c1fa405d9cae0172079ca890c0e1f94307810706b211cc2cd82bb064e2bc44d48763003200740c68971168234d455e84d7076e03cc6e1862908061b923b1c60f020e0d6419389a901820aec57881af1512181c23981c104ca370c2578763084e11543ab8f611df92a261ac860f020e0b14544832714892a2630387e515120d625c3c2e51c26122a544c60f020e0c9c4e38a89041e08b47af4a898c1e041c19389a905de38144ed8eff18a911ce1828a8886b3181c3f2835902b211cc7258e3d1d4a12ec31f87d315be128479f891a86b30d643078107060a0aec3ed43598fca183c08383590cca11cc15d88050f7636e42d6807d14ae251e14782ec88e7199423943598fca181c1ac860f020e276c182894702323c4c0d6823b0e112dbe47088e511d6238c74488a49637260c7b243598c0e1f9427c860f020e0c141628e29052606640d38ce30e123c0c2bc8557095e1fb40708b6f06b234e475283110c8e28b43e88773144214046d44ac59d4a191a4a3cce305da018c02f8a571e81181e27b89470fca0dfe27a8e790c1e041c1bf8ac50646181a562ce81064a035c4d4437f86fe01cc72c4a7782ee227a4a3c60f020e29dc3aac7011262251c3aa8afa928f1c0400a8e3f128d29de3f2860f020e13d427b827b0cca1464239c159058a189c53b846e84f70c1413d8473198d09ee384858904f529de2508ac5121929862948a768fcb183c08387e509de0aec1938af1135213c42798f4f1db204845c38cdd05dd1f9e3ba88a28fcb13bc53085290c1e041c15d862908de0aec27984f10fce356c2c784f31d1a2c6c05787e51c812986277860f020e35645304d5b858e34cc69a8293035602e40324d599ab20c1427987090b32046464a4d598b0e1c2257dcbc708462bea534c73314d21a826a8cc9d041d339e2ab876b0e2a13ac31c82f10bc1338615f8b7098c310742ee85ea989b0e4428f47f5871e1fd2608c4d917bb0cac32b43ed87da149a37fce9b0cbe3a7c37f8cff09b2195a598c0c70ce50ce63cd85eb04de0ce426084bf17a10ce63e8879b0ed60ce42764b0382e213b219cc647067217aa1cbc76b16fe0e5a56dc38f15b52bf60bb8c2710192be657a85e70b5222b256ac26f0bd1265e5b988ca8e031c040908ce6928f047c101875580ee13644cb83c11e8d1c0627a8d788dff0ca45ee43d393ae147c599839106e10e5e2138acd07261e6c3e8849f07022c0c34e8c6114810dfe27a84f700e9092e1518d51055106760dc88ee82b33b3c4754107872e231408388f51242239c21383170ea9041e1cb88c5109221f440788f511ce11e456a891f1bde24640ce8211049622c40ac84af1622193c120837f0572226c08384ef1225041e21385a9020e2b3406280c307260e444958c8b0de607ec62f8e0314950dfe424887d101e0a8c06084ef020e244a0acc39715aa247c6f78919033a092c45888f509de244c2d481590572226c59888d682b313cc40286ff00fa121a083c5a904ea109c566845507221d5c5108adf12961dd42f58e0118be128c1e9855f1482210c4a08171062a041c0ac424b842206a415b824b18222c42125c37f00b106761cb88e715aa247c6f7890b123223d462684af033a0aac15c82b7113622c427288d7071e0db43808047128e1cdc65484ff0d0e169c57e81ea833b0e5c6f784af118a067457c824b193e3382125c4f70f750676485891911ce244c2ac85a911ea12f425c884910fa203c27285e70f361e6457987a50a2e1e2c27f85011286) (q (ReplayFast.packedGroup 6 0x45c6c04103950e0d8c72e402b801a010401880f90d9e134c0818a871e4637f41bb8379088e11d407084d909ae134c25787651ba2004c54f801508461c140158d4902722cbc1c78747006600f407d82f70c220aac3d6859d140a24cc51485bb0b7a10d457f476589ae108413c85910a3604f414b42798b9e180c13c8065022e277a081c0f9001a1b3c02084d3095e2a1c1b18f231bfa040c22384750efa1d9447788d1120e22fc1c782f70c221ebc3d689a10d9a28144998cd1145214fc30582de8efb24343b2c08f0e77066474645a38896111423a80b11b0503e626c84d701f22f0c55c85a306ee13cc0398afa8b47134c26c84d7183a0d6c27c819506523ae415482b90fbd03e626980410896111423a8ddd01f2168a105c015040e38fc174400d89a600343b2804104160ddc6fe873b09b2135c334809f1bd2004a3b2c04109a600345438dfd06f20ddc1b184f31ef6294c08b85988e7713cc3a3801f0f2a1cec3be87648417003422584d30082111423a80b109e62b4c1058b1095a7112c2698041088a11d405889de8417136426b84d31822082c6e84a538e8e007c3ca8a530e75003600684d909a6010450a83631bfa3064410c9db19ea37344104a1589a6209e0208a86801b010456984d3183a30dc1b1835b09f2081c17482f1001a285472e86110f871f0c3d7400d80822b4c60e8c3706b613e410382e9032a35040318dfd09a6136426b800d0c96209c62a8282986f010456984d30896111423a8ddd01f20a8a60ec4d909ae304400a84f897d7244c48c890b0ab22faa569c4d909ae134c56983291c7e2c446e880130417082c54f4c199c7a2fac30887af0f6a272c4a58e0b09fe24244688b73120d2fae46b88f512262da448c4bb79236245469b890c9753156466649919226242c2b0891e8217042c45647b3890a0f1424380611aa911460bb889484cf2f2469b404188a20102079cedf112a1eac4554041808213bc02082670eaa1ecc30f80f28f67010413387b3175214623d9c0411cce13dc40a84f50c0d03ce3d98f2a8083099c32d804101e613cc15d84f10c0e02dc14a82930356144c1c3830e81e703cc0908bb681e70c9c079404184ce197c32d859b008211b416089910c512ea626b84d90c9e354c77c40418576276c5d4819500822fac0de8e1b1823135c26c801697d70704132802f100a1f7c32c4ba98576259464182a08057004c00b802a93f716a44fd440b90be1dfa12dc40b194e096a133c26717522fac6a682bf0c4a022c26b84d914d52fae133870117d5300656184ec97d73044532c32714ca2bea509c38f083a284a228c4d308a12f9662e850f0aa92ea660b8266973b11b465f426784ce135c6bb865284cf099c5ce85d90ca6195426c842313ba25925cecb9d0cae13646004b9d865e30025c3c50f03b9099e58e807704ce329c64647cd8f9a275a5b8c11f17d504fe09f817893fb09744fe4b6f80ee2d025a5c3c118512d262d5895896833544177478f8a861e3c3204b1b80f601e47a984848e3f2bbc211871e95df0afc4b8412382462272570c5451221277e27884f300e5269627884f300e9251e68b81f090e32d2c32141ff9292081c0ff8f0300e520fe45f88c911860ccc463412391320ccc44a40f389e613c45a4404581e6048c26980451b8637dc6bb84d3064e195c6e18ca70b4a2bc430f8e988fcf0c9c32b4753923a15ac48746e5900e210443a893a88e7200c41e887112751176021803f08c9048e0918e7901e6117402284d509a212bc15d86e50ea61f9c2398abd033220fc7588e26907f1f443e78af3134237e46848f568fcf0aec29484f30c52116c402475381e6048c22e804509a2135460b86e58a5e1d4c4c5425f84be0bb222ec45d01e61b9415d8cd9157a064430384f11e3a295c2bc89468fc313c427987708da318bc77e85611c2111763f3812301e611cc15f852f0da218a44ed845d0fc211942d681a703463c0c01f47e1857e25c43f047e781e60afc4b884f109e6181c3de83251d01032e16480ca8deb1404281855706c63a5a14ec31b1085048e079829d008a1354268812308b61bd44b2412382460aec3f385350c511f9e15d8d2d0c511d6645b8bbb1141048e079829d008a135426881230ea7116c38fc9930deb27744d4440b978e08ca091c2bf053a102c079804509aa12bc4d28b71037a1d647528e650fa21e9428f838308c6036c06a8e77034613e409183610915102e277851901e60a7402284d509a20afc205845b0dea0a92205c2bf01e60a7402289a5037a13dc4c984f501b6181a14ec753053a3934079840b08d60a74332875309e213cc38f80db0baa0aec40245d5857e2cfa205c753053a03cc72684f109e6102c06d883e853b1d4c6ac80f313b60a743ac846b0baa2c6c3f384af09a2116c4ef8ae11b6206bc1548d9f06463cf427c47e781e63a9457787e70182307258dcb6f06220c1478e857905d51f9e75280f316361f9c46a8899115e05dc156804701de1aec4e58d0b12bd1f9e2ac87e70f362bcc6858500963724444698897115a2e741b68f4917751f9e2ac8db70fcd2bbe48488ab112a23440238177055a10745dd8ca90f360e0c35e8be508c92a2672b8b9d09d9277e4848907112a23440bb841d0ec51d663ac88ea8bab0afc4b8845d0baa1f8626884d508b62f1c4f9445d88ba) (ReplayFast.packedGroup 6 0x1edc1ee89cb131e269c502876f00760e445e580c10c962dfc4d5832d05be128c25080c10a76271c27788b30552243415781af093e1fc45d98506828b003426981cf0e02041c19687f710ca20c446e88e911720bdc30881450f5e1ed41c983911396269c4a584a7094a13d427b87710122271c27788a511c20abc2ce893c828b003426988dd065a12bc3fc86108023073c5f381cf09a613bc19684af002223cc47789c715d6229c15c889109fa2332008c1cf001a134c00884ef09ee13d40398701020e18443d68a05065a353425784d91796030415182b902f620ec72f8e970b1618c408b80b302890b7e04884f500e500460e7870109a6003408384af11ba0cb430887b50f5a252c5028c710021073e0068045039d054617b87af0f5a26843668a05094e33442b48567148205443d38453050e0a1416f41518d8a182c21a842f03f6054216fc3911281073e00684d3039e37bc78b8479001a12bc26981cf1bde0fd408382df084e18443d68a0514523d5a16fc7f710ca237447188b9119623a417b8b2f071e18443d787ad13421b345028933094e18bc771853f0ad2182c16f8c7718c90fd60e78def07ea370400681cf1bde134c78b83f5039e37bc26984af084e18443d68a050a950fd6194800d039e37bc26984af08f2239c43288dd11c6232c4748b2f0c2203043d783f5100223822a5c4a11d790f763d68a0518763c5a0e7c00d008a073c257800d09a623d44738919122616a452d88d6839f134c00684af0dae073c47888f31b1218443da89bf15be252c4a181af1e2e084432789c70542229c155877519ce2b8a0e7c6d7001a12bc1ee88e30c22201c42088751222109c3da87ad0f6e1ee44d3894b140a1dbc34384551876128c060839307220cb415182a907c2277c15582b9035e22b4048805d112e395c0e780c5184e06d21eec4d3001a090426c84d7095e0f744728845101638bc30887af0f6a1eb43db87b9134e252c502876f0d0e25bc22a8a290946030419682a30daa0aa41f082ab0572230c0d788af113205dc57e81f7039e21dc1388a4d0d350f76257854b084e18443d68a0507ba11522f9c3910b52109c30887ad140a31ac3d7898f13561ed456f87a7050e0a144a08c8b0d521c8406280a90be628c22a5c00d0a951b5e269800d095e18443d787b50f6e272c56f894b0ede2dfc36b87fb11ba23c44798d8911de382c6db84a3156a2ea4599855906ce105c2f4839504e61ca236bc00d095e134c12086d68dab0ca46be82a90cd2097469c43dd81821ed44a58943035e0f721e9c6110f6a252c56f87af1396238c47288e10ab2263452c85a912860f4c3ba85e913661c9413986d48daf18443db876f16fe1eb450287b512962b7c3d789cb1b523c3c4fa877d1876128c53a8e190ab216a44a187750bd226cc13986d69003277c4fe82a88f2b3d0c472477d91ba265c472476d8ce20c4c5fe476589fe3344486473b841e323a37ac5cf1b651b3e0d5851c8d2f0cb4796464b865a06fc15445ff8ba636ca079c0f31211168e52a888a8aff15ac44343e1865a3782018cdf500610f7619682a886030d3c4ad83ca84ab3dec6528d7e831716a448441038cd235f2067c8d913da23da020c8b713ae22ea018c1610cb10036067800d006213dc0c58040819f033c00680311b760c040318f6d06562992067c031001a1c0403b80419aba13bc73340318082003408185c70062033c5888801118a1b3c48f84d3150e0d8c12a84f509de07fe62e837d0aaa0f840ff42558aae15fc7288a5f1215033e006804109a6040c36784d70b8e00c450a836304aa136425785a30c221ebc3da80cf13421ccc3828a9f178e108c6e88cd1071e155c1d084130552193c2ff40cf8082134c00683dd09ee01cc05b8447019e11d22d1c8d911ee35241c78b2f0c2203043da832d12960aa40d78522819f0cb4067813887bb13d4006425589b2135c3808afa83ff095430141038082134c257800d0206212443e88d7162223d448c8241071e107413c83a106c607fa13ec6691a9909e620e838f0e5a1ccc50289330eda28a422c85b109da10d40a4817715fd07fe225844509ea11d40588d788207134c0208a87020618443d789cb06c6003426b84d9008219a40ff84ef158d07fe6a6800c820700340818dfb0c6618dc2c5813d02861a5c24541039076010426984d909ae12bc006864f02062a1c1b184ef18ba3b1479584750c221ebc4e581ff11a21cec37a41ff8c221ed439987910f6e1dbc3d789cb03fe1fec41a8dd111e623bc120841d09fe1bd455283a109da08941c6894483ff2cbc060813985720a8a081c64b0c9e2d8c2a985890aaa122c1728638813f19a43f3402b84fa069c0f8400d801a12142438c150056040c0ff8465013e057c2118dcb02723bfa0ffc1ff0082003424288271e46317422384750a263a320ffc00d090a209c62e84f31c81040e015800d090a3054243810308ca027c0af84231dfe102409ccdc309e631746ae4103801a12140208103104e3b345804103808200342428a8707ba03e62878f7a805700ac006848500f62c2403b8d111ab900ae020802b0cd20034242807b161201dc6ae83290cad00ae03d800d090a2c2403b8d5d065207fc69c400d81f2003436784d909ae134c0208031005621bc48f88c505ee040c2d18dfd06ee0de421082790b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148a26bc4df001a138a08ec00d02391066214842711d906760ce88f887eb068c0dd81ec84db09b41898c6287a7066428143b7920a124c491435d8a26112a13ec2931a6a02f411d806483d7003408e8515087201120bdc1fd0a8d05464758a2b121d00ce01988e48293005c6e9413988462f1c0bd4107802e004c00a8746807b16a464d401185e207ec16c400d801a01140084033968a23a2008c139001a239c6e08011126204e4019803d10de03742d2897a802300cc0088149027200cc01e801110de3594083414982a225ec06a814883d317343344151880a121209cc00d027200cc0088485080a0fd20a4c00d08ee2fa209cc033002200f434080dd12f60e0c6b28b430b4e2602083c1eb168500ce0068139020e00cc0088b6b002200f4019800d029203d40358e3b065e396a0a4c0331262052401980110f9223cc01e86110f6a252c6e8832f0cb2169c29081af054225f415b88a6829300cc0a481510c9a34aa0a8c0330022327c01e8c7e8293004401e87c9001a196403581491c760cbc30887b50e6613bc0098cff0e3a2b6c54f41398eaa00ca07ac65919de195a019c03301ea247c0068e14822f02bc6f940f582a21284308801108f200f4019800d02a223dc07a88c703d209f42e6865906220fa42ef89150116127c2518139198a26942438485022e0edc2c886cf00c904e621387af0f4e0a1414389a1139621344098881121a14cc09c8765011e159464441398f5e1e2c1b3835d00161d1409c435d86ce002c337873f12560f2c0fc85bd0a9109f6019803d1a920cbc13e8a2f01a6227213ec011007a00cc6a4832f0cb2169c3da894b1e2107a648a8427109a204c440891b1602176430885a907d21ebc3da87ad0f721e2c4a586870a4231342f14151806603d400684790fee219441888dd11d2238c45c84a5094e09f40a882b1055e223c0f488a482a30bdc30a87c102a215a43b68d2884fb23a44e78df883d306a474680af0fc103d6019803d0022370c19386570cd217345b88afa80b306a428e40338066003401e81070022370c07a84190812135c5f54033807a004401981e900b223cc682894f18d907a64888d05129e0cbc71d8ddf00261d1a02cc033002200f41ae827d07a60c4402c89a5125e121c1db81170b323dea02cc00d00b2253c461808b1016211443c83e91212276c29981e9115d14ce30887af139629d43dc86870f6a252c15786a319aa015c3a281391c022f4209cc7ad140a12f409c8c51083d07a615b8eff034606ec5488d1703d10f4e0088d770cb109f6019835d00f2003401e832704f90d76008803d1bde05246cd41eb9a0a176202cc8e51a0a253c1978cfe8067003401e801108f2177c299808b00661fec41a88dd11e2362445d86110f5e1ed43d687b913961e2c56f894b0d0e134c4a181eb07d20d746bb865906220164453827515c63804157812f825e32621aec8f109a620d443487fb0bbe23bc7058559131a0d9c3ba89b31982178a0f5c5d91b163742019c00d0a66004401e808b0a960fa41e986110f721a1c3da8adf06ba17cc43a88c10bfe35dc32c831103d600cc02c88ad0eea30bc5d14059856e01620f5c2ab055e36d427988ad1dfe06a40578294806716cc30887b90d0e1ed456f803303d60f2420d8af9194a304a2ffc0110a6600f42a583d30be618443da8733120e2b6c46945f388f20fa430887af131e26ac3dc86870f6a252c56f878b0f5a0d7421385df0b52250c6208c4d0d96178e3448287050a313c2f143d3801a14cc008808b0bbe238c1e985f305560abc4528059835201622f9c00d0bbe18643da894b0ef9178e14382850cde002c36c873f149607e41698ba3036d152e2ef85d90cb20cbc71d8ddf00262d5a019c7b90d0e1ebc4c780330f721a1c0b885e3027114ce01e85df0022370c2ec8409125d135e26b848c84fb0c1469c89af0232048413e8e1f03261366116820e89af04844d244198bb2106443743dd87260f72269c2730abe17a220cc32b0cb105261978e3b1bbe398a09cc7b70ede1eb450284bd1796052427640d381a604e21eec4b918750d7601d80370ea220d216fc36d0ed228c40cc80a319e500f60068045007a004419686570cb2173c334403d85be00f400883dd11ea003403b807b1b660cb42e98ca71ada121420c835d07e90b7e00885ff00221bd416f441980f61ecc325807285bf004416f86111b66169c00687b51296147c1c183f59ea225ea16fc3dd00ee004447888f30c221ed44a58943035e0cb416f43dd889e004403b807b1b660cb465382df84fa14cc1544033935600cc495427d854227fc15441cf8832318201ec329007a098469c403d802236ca019ccd51d86177433882f30681007e17986708023003402284d909ae00440068cff003e12846a4401f8022135c26c80151822004c0198def003d00ce0088b11095e003426b84d919fe134c6e886110f5a281461d8c5117962bec382801500263044251803317021f7430887b512960054009803d08462f1c2f98e0102f500ce00684d709b233fc57d8705002a3044009803d0066108c5e384d31ba212bc0e787471a56193c15441cf88462f1c689817b93262fea008c00d008a00420a2c03715fd004600684d300223c5c00684d3039e1c040838611001a12bc26981cf0e02041c008827d028a177c3d787b50f5a) (ReplayFast.packedGroup 6 0xb0431480ff0a69256e69f81dc9293003424988fe928b11b431345f3808617ca392c725092a015a41dc62901f2003462d862688171ecc20589d68f7f00340bb88b5055a03e449189170a720aec42f86bb0bde011c4f080f08f67003429c804501f220ec233846d17121efc48b8923058a217c3bf87b31c6920ee15f83590a5e18a23dfc00d0bde0e3c2e285c30b7203e429c8c2d008a070c50d87bf143e20ec29187b3835e276c3d9483b92961f4c403887510821d763ae89e68f7f12ec3e287bf14421e944c184590a46279c0608289035e29422cdc46702b50d6602280f90b3620ec0ee800d01f20d6421c819c90432a2c4108a3e86b338f41ac483b81f2011471e800d0be606741acc3b506b21cb43e887a51d4a275a1dac917076a2472410c4af0706321a40ac467084103e607c80448b3f2e2c45a423b80c22cd47bd41e19076121207cc0f90896205431c81e1017a16620f0ce7901f2078440a863908963b141ef859f04761bf240ac0f9088a11b40f0844b1d8a2c2c21c8631102a3dec1dc8071032a1eca07cc82106f203e2410c1e11bfa39e462e8c2910421212498c32b002524be73c81e28247048c44f486f89b6302a2e8c65b03c507be2e885d30025032e27885d50cb633840218045089e032c5cb87ea81970afc0f781bb00e21ef418884ef008639e40228ea50c821f443ea87a50ede30e40f784ef035e010c02280cb128623f2065c1ef09de06bc29680cb1cf212d44a18a8883df14b40658e79057e01340f7823304b23094415cd6d00e1209e24788fc875f0ebc6c847df871e32ac51447c985460a843e487de903b03145d3480191f210c448247f9891e22e23fac31711790286050807081af19540b48652807f035c01f47f1858a0a4a3f0c8ad0ac222aa3eec25d03811f2600c81c08f6732346518964898b131441747a991aa234c7808c688f070c4c18a82f31b9d1df66a78d4d161a004a13fc27f0c0502e605c82b9052502ce05980708ee3103c26b476d82ee11ec2764767896a1d8a0d5c1ab0521145625d80c115b102ae28a8bba812703bc0788093015517262e485cb00251d962d88e070bcd1d561918cec8e8f01e4680454b8ade152a396c8d511b20ccc468472986560ca4009470f89ba004a05ac0b500e101ae035894900e1198615d880500ee05940e08c8c863b171418e8640835b08ec0d6461f82d22c3a03ac5ab123101ce47d88fd131a23fa038c07100ea01cc0094115822a122a2ebc49711d5161e6b8865888bb0ae45d0444d9a0e25b46864289857e22b2118c32f0025052667288e4817f0c1405f8149016e08b20a4c149017e0a2422680190af208c4059858b0e1108c618282ed19c608c4384444d817e00641828caf04ab018c12a427b93621d9a0f0c0bf0036006402289491572205413d8bc2817f2c543308149060a1c240f0828905760a4c05f8579166a153c1764289889a1c242c38305051207842ab8b150cc2196c0a4857905da0bac0f9831108ba247448b88b50be215145e48bae88bb3a9432087cf0fa61e2c56f8545130a2b82226c305045b0aec14941e18e122c5418281e10b32165c05e827d19e6187c28d844c83c30784384822d08ba2c5438486610bae167c300c3e50889175e2c580bd088d117658a86610f520524182861f0c360a4413e804d031e295c2c4820f04ba07ba116cb150e12155c330865b02920c1469c82ed0622058415d829304fa34942c483df07ca121421c84af192206bc1168423923a245c47c83b596d2236a116cea515422b1210dc445088e0f942eb41e18e120c1403182bb04f9052618282c7052602e41488cb1008a02bc0a4822d031e078452b8aef0436083a0a4c3050291078618282c7052602e42cc87088293368469c4139987a04fc56881e1009d041e468855911a500565a888e080272f1c009831108460aa2009ca6b10de04e45fd82af002a376430c87ad1306004a00ac3b514d621bc09c8bfb0b421ed456f80150aae1c3c0838baf1bde052200ac13917f629ac43785a10f721a1c00a81390846201415c8d23178e0aa41888a6b10de2fec157845d029233dc31a445d82722fec535886f084600545e382a9100a0c4415c89bb1a450ed61da8d488273070c09c43b5801a1e0a086c431098a043422983510769005e68684c51725004e00b80150026190c4f384af08ba3742210c627141618a20aec601084208da09fc2c7156e2e840ae813e8e3b0ebc2dd85428e0b21b400688848bc7178c3fa44218842018c13f47018dae003436a401f85ea007a37ac16106611b6625d89e712da30ea367cbd9001a1066367841911b91b5e41589228dab23ec481856111f91b3e20c8b3a8d97110c745415b8a5e262a0a0c14102b605e2021c4670086262a351c9f11185181e5f18c86808710e42338e710cb614b430e868101b60374021845f163202f43038ca50d373b44032460787ca0dd40ee87090c0e1384522807b1651010e63a83571402010c1f2807b148a1c24198468188ce31f44ae466f8ada20722ffc8eb091e011448245f38cca2ec22f1c72d140a00b20d5c1ab00c916961c4838d1259152e28085e9136608740e28c8883c730145cc41d9891e23a2080c493123503fe16080bb08da2ab431481d903c60a8408080ff027d14ce52e84408a2b1f2c34f44e382ce135a26fc61112fe)) (q (ReplayFast.packedGroup 6 0x154e27a855293bb165c27b8311140601aa2a9c4f700d604843aa848b196a004c6b4855293b7119c0f149b988ce251e0228c048b3316ac69b45979eee13dc1dd848b09ea048228dc5970b3202f4186844b0a360a5a2cbc1e108960de47bd435d8e1216642cb80bd06ba26da194c6530caa0ca4387493192362d2448a4867837a271c12c81e7034e068c032837501b51f8606b8b1d00251ece29c88d11372243a372c85f1cdd1b5e2e689310cad131e4e58a9b09fd11ce21884c7018a115204cc9470dca18ac36b8099132218443d6898310d618ac37286d70f5a260c04487b512961f244ee84a708e51c0629182510a3d158615c8cb0813318ac2b0809913b6011421c809913b60114233855703ba281a284c17712d1026631585610c561c0415d838f142200340228a1b0dae219c3ae884110ea241c2ba8f59188a17143d985090fc21cc404c804708e11c0625d84b10e011c3e26d870e93df15a45458bb5190a28fa4eec5730ace241a372c62b001a158624986d488e711cc48385750dc911ce2b4856108e519de267867693b723c42b088ee928f234c2b088d0916f22dc4a388b3055e264450d89a5808a078a4a3c8b70fc226941578991143601144a388e093733d6447749a58fc222dc2b082af1322269450d88e2934b10f40228947892e1b5245bc8b70fc20ab443348b791660ab444e4867912e158444a483b9076057c00c483b9dea057c00d481d93ee170c67447c98b8625e2265c4cb10cd1d6615d82a112ca05946b5433582ca037a164c4f700e103de2608b0280831d6402082bb01ee14a45038b170cbe1f2207bc2bb0082230c07b800d09de2694233883a81ef0b2407b80411cf213bc07c83351192196c6968b168ff3036c34040f78082338415f8ab308ce22dc45d80f70f93119c45d88c9097622dc1c780410eba13bc460475d95161f4451087a508b227bc4e044539be6078627984f100e103de02085d5001a181432d88bd118627f4561802c80831d64020800d117a03dc4ee8605118622dc15f800d117a189c23388bb086212c468e88c1092634ac46340f78082003445e80f71cf2276a07bc8a10082003445e8759118622dc29a80f70c462ec423688bb0bc6222a04cca210f4a114c22c852301322072020c1e11176010473c88c7119222fc3f7885d105222dc25d838f1eb231142e286a314421e9422c8523018206bc4b246a38f8a287c284c7d10eb90dee3f68b290f9107860208e7903c20b2214ec2bf084107863ac8467117e010473c88c711920784460837b0ac210e41b184ff14321dcc4c183831b3a117a0f0c75908ce07841e08f2a83c31d6427b84671d92036c4ae84d1073101064648759118638e44638041117a078445d8043128d078658288b68083232425a88c30b5e18fc3e887a51c72231c3ac88bf03c2222c14e80430081078645f88c31c72231c46484b50b5e18fc3e887a50fa62b7c24a86a307062ccc51087590fde217441481e11142142413a8f7118be2ac42b785eb1176210c34a8cfd189a2cc23acc04516f918a623686288593276c45e41e191920b2445e8e7903c21f443d288c30b5e010402187f885930b24006804508da108423680f9088a3cac2778c5c8e17286c0224335917a230c2d781e10eb21f4a0f0c4b513d9067e1fd819e8367107436085ed00de067e124869c82973dec74b83bb03c104ce2b7819f179d03de45f88c3038609d43858133118e355c07b8b390f360bc457989bf137216840cc86fd118904ce4618275038618ec3f7885d105218ac32d88c50b420abc4d687b50f6e1ee40d781b315be271434385090bd62ccc2b78417025e052c188833505fe0a84154813305720304075888a8eb32b7c3ac470b918616c42d98a2b117e20a442e88c30c7623142d087b90d0e052c17882af0b4e19a43858a7f15291c2e414885d0c7616843dc868702960bc43db876f138a0abc00688bd0fde06640cf8291052e0ae4051888b137605dc18880eb0cb2054c257869d092a309c520414b855e09d45d1834902961c2a515c00d117a277632d89db8926231a4a3c51901f10a7646185af114209d43f788290c7e1f443e987d70f4a2b7c3438f710a1217ac24a8daf0ade0a723decf691da916de2db8eec8b9701c4225454b883a246a0dacf5d0369015602a854a83ff18ac4ed41258b9607fa018c1630061046e1ac811c816f046c5b74071816e01c2088c11100e1046e08d807081b7036c03840ad815a01c2058c0b100e102be057807082430484038409d813a01c2048c09100e1006e00d81248033006409240df8032037a019c8b9029200ca26ec94709ba136c4ee87bc928f251c50587bd85461ef47a74a15855a32f2505c32f13b9251e03d8117164a30cc08b804d00f62c94230880503520a4423b8b3f0c0a186c4a3411788ba0354568832f065a376c27981c1022e01c23e5c7cb0d81280648184b111ed27fe2338ce093fb12c420e84ed092627824fac8ff120a233c58288ec93db18fc4178e7e908f211c22f49e182ee22724efca29119d276e66889f8939f248c60d89e493631ef45228070934b232445b8b051175265e21382d0932710fc27f497f889e12c44bf8e209317309c69e4985854a0654402497b92f6011461c413f809e04fa4bfc00d11fd25ee4bd8c0692fb02ec746497b88da0b04314850b08da) (ReplayFast.packedGroup 6 0x1bfc0de81af08ba0c4431d8083010e289c4a5839b10ea18443d687b713061dbc4cd84ed10da12bc03586f5090d0e9630882b110aa020c04387b70ede13b425783b70e0a123c25883a4876f1ed456f83b68d77156c4fd45ff897617ce3d884ec876f02140438b60874b308c43240e9874a03a443e82af12e50e96074887d055e2f540cc80e910fa0abc04080830c260e943db82f1138a0a5c14880a305720eda074c0e908172194022848f10d903a607485f30e0903a643080e9110239e443c8085010e286c42a85e3055a21a414487a10e322c642f5840b017a0c2406b45f381d2220473c88790b5e31043cb89830f361e944f581af15da323227ec63b09f903a607482ad10aa286c4328045092e21b2074c1c301d2109476182f105ee0c4442e86fd191a06340e0807b04ba188a074c0e90e29074e15d8da681d31cc437186bd010a02040418bd503a606640d782bb12ca0a5406080a301d22154568879088170bc421243b781e221521dac2f1074b184c4de8424841b23fc5ac88f28363248c616851e8267317c0d8852307f20e5208cc40b076a0464277890e82330edc2ff840b076a083409981c309f617cc46d86bb088a31742458f2b023213dc1d281208d7723e41c7891d083a214444289051002213c35d802d159a05c40bb87570b6616c453445f388162474491856b076e23e42ff820d088a0d8c27f877b0e6a315a1dbc5ff0816083409985f30a5a0edc4ad8444876f04cc2ff8043076d102e099852f140e08362ff846d113e05dc46d843d0fd6119c2058e79041a1aee482884f005a2b0c413420d8bfe102c73c83b51a5602fc27784f709ea01c4116844b0c620832205c5ff1246124c482840b076a199458b84f709ea01c45c3844a881717fc23689230926241409982c5009a14bc19d83f50816154c27a80710fe2112c7218d40881717fc46d890f02660b1421e87eb0816245a314c8e50ad623822cfc849101e24b22bfc38f0eb913f62498704805f2b440178ba086d7069c14a84f500e10cee229804484d7048417642118562227a0dace411786122a0aac495018606d208ec8db0422248c0aa890f023a13bc739411d82aa243c490891d0c221ed456f859f0352047455381b389e613c4057411d82aa243c4908211123a18443da8adf0b3e06a44918493120a0474342826b009a0adc0f841559242084448e86110f5e268449184fb0f6a2b7c2b5868504e615fc0a8836b06c61edc3b789c5110a205c428862f067604dc19e8a41104e2a1c22581b3174a028c0aa80eb113d08463338921042213ec30887af139613f40a88d2b1ca913f649088db123a199c10886110f6e1dbc3da8adf0f5e272c27d871b1a56241448b8e550ab226341b5859f033213f4556889e89fb247446d868504e6221440b885102ee209c24a84b703662902108c211121d0f061428688822b050c08a83c10141118e2b389ee87f73dc42e283190f01052e19989028267052c49181330926241415d80451b4e144c0a7c1e1089504ce099814b1c4e22d4491814f113e0ab40bb88db008e23e41c78493120a21fc4b089d70a321efa0a5c14f113e236c09988b51cf224741da8463121e13f442785ff11b622d448e890f09fa12bc1fd84850aae31740a544639cf213bc1da43fb91b622d4314859e80ff01fc14486e6874b162c6ca414f943617fa099c13f074a22d40998e791c4d04ce44f82ad11d6236c0238885102e214448e83b5083a13bc487815109fa2f1439787370e62272c36186e90d0e1e6c099814f13aa36bc5dd824f07f62f421d2c8b511b6227c0238467074a118c64380c1095e05dc3a486bb0d7a272c3b588271cf20edc21c881f0a52281a40fc3631246317440f85531e55209e50b891c874b22d446d889f008e0e0c21c83630d0203041d287370d861d260bb82ad01dd08be11785548c470ba419283230025108e15d885e876b188c4758749104e227c419842311b6247445a841d008e035c48b89230ab61b043cd873107520d8c4758917123a248c2ad83b5087223e2211c917123a248c2ad852d0be6108a419c6230e92248c24983591209209e3118a1b11d51d26475874901f2035c50e88268e9303e4475891d01ae227c41988b50e92236a419c043104f236c47c8801109e2b3a3f6c0c5018624b23a4cbbb0c530a243d04623972e128400680f9124517c64678a8f11250a26156804702ee10744e2873501e231245e2410180e20a4a06bc1010b4e17c43f68a190cb62bdc06b8b1d0e1d035e08085a911e204042f885a90c46003447e88970fda286406b865b0c4a1d242f182888c4704042f887ed01ae286432d8623001a11b441342c1858218a23f6c83302033a9406b891d001a23fc080865b162d14ce4e5898f0a66140a06bcea501ad1d2652888d481af1fb44a4865b01ae25ec3a4894901f2209e2d488270291035e2d389490cb6035c58e8af70e1e12bc07c8a530baa29540d78a5914a216a447e8a2b11e1296646a88ff145623ca52ac9f30eb2037c27c4a5385760d4c29a418b8316241a4a4ca19129220ce2f8800d0b5220ca528c5a911a5252650c8ea512922472515c4310fbd286648d85a912291fb62f8891c8dcb0aec372454d8aa613d43f6854d1d8a28462258d7b06f91fb610685db89ee172a106c4f7001a31741be8e670ff2018c2ed87ed0419))) (q (q (ReplayFast.packedGroup 6 0x364c48146d78dae26e44ec46d7908a14a458b465594c2195232bc0411d361b5c329465589de035c47f86550cae0c444248893119e175445487171b5d212627788fd01ae23fc6d288a9119e2eec3cd87a515562dcc4764655895e2122125c3270caa103c3318dbf02ce058c125484994c2175445484ef11fe035c4228aab119e224c20e8bbb02ee2d52422c5d5115223fc13a84ef01ae23b450988ce908730045144841969a32ba26bc07b00ee135a41ecf37084903360bb82ad0e920334078483983f207dc1d7483585de09745a0483381b62012418c0710cc235aa11bcb190872028c7b9868082bb197c4a9815d080208da208c2310c9a193c208482d9cf2010c79247398e72044a117c22f1ae11e764768bef119a1b043ce876c90531e74360482788e605523e5c7cb168d1db620e876c84ff01ec2e6827e8e2f1c5c5dd47ed9baa1fb40494825834633ea40fc2c319d520660388446901b25fc479480191222a3c46647f1895e12d424289008b1f0de42c747ed8d5a07aa3f5c89d13c2011c24a809284630cb411847dd916a29bc45047c785520adc5a787dc8f8b05c42ee40c78842031c27e43cd85460aa415b81c0838f34e445e40038006016e2d78b210c7e1f443e787a50f16147c1f988228007278c5518b270f06016c0ab84250db6102c39f84df0b5e208c2a280030f8a1f1c3d289bf15be0e6c30985e9030a071c0db40038c5e04dc10c83cd08f6074400183b28f0716bc3f587d318d231bc12687831ded1fae2d78adf129617a4122839a836b04840da407581ae01d23dec7bd0025163e2c7851c8f7f205c2dc88068cff058409e82e30cfd02de3df8b4b016d1efe05b801d023e01dc3dec325168102de08f80b7090d04564d68920816f02dc0b48167022a30a205bcdf702d2047c17780b703262d9c08f8dfd0896059c0b4828d054d01d603a89128407247c533890a822b047c1758c9d0776080c08a806486ff0a9415181af06fd1ec62d98ad48f233bc440245678ad2159c089478791ea383c258800d12011e0e31087988f03120421b849503d5043e0ba8171021e044a3aec28f051a07c239bc4fd02250db61b6895f09fe0894382459f8842044a035c06b0b3d15de035857682ab01ac0aa4035806a01ac3f6446380d6118a392c06b0e490ebe0358035075d067e0358035033d1a8e03580350d451cbe03580350f7901560358054803f01ac00f471b806a1e0a337c06b0cdd169601a806b0b490436035803502191c6601a806b196d1c160358c88825f00d409741cf806a01ac0e74279806a01ac13c414580d60512217c035085d0ce6035803506711bfe0358bb2872f00d41cb45dd806a01ac2ee46f5806a2aba374c03519811b9e01a880c8dc700d40358e0c8d4301ac01a8a0e820b00d4035810485ff01ac17f4437806a10da34ec06b006a32ea34cc03513111a5601a806b103119f603580351279141e03580350a0d19ee0358c808cf301ac645467580d632120b7c03500d605ba339c035177119c60358bbe8c4b00d40358bd08bff00d442145f3806a01ac5fe4597806a19e2005c0350015149e01a86748a4b00d433944fd806a250226fc03500d624aa212c03500d61a82210c06b006a1a72205c03500d619f2034c03500d601a21dbc06b0cf50cd6035869880af01ac02b41eb80d61a520e8c06b0ce1044e0358a40807701ac5d34039854a0cd4150403792ca323419780de806b3d7401c883d0f0a1cd401b883503d6044c01a803b03a20b14416899d17c220c20e8c1eb1eba00e441e877f1396044c01b88350576102c4ce81991062257c41640398f0e1ba401b883503d6044c01c80350baa20941db81d10332102e55582bb133a2af21dbc11303d60aac6968624876b2c7c38742e7857a1bfa089c11303d7212401c803b09bd044e089885103d620f401c803b076a21141db85b91082148c73c884d10a200dc41a894b0fa6102c414882f14de12bc41c89b905ce281a205c037106a13dc27a89dd107212d4321831101b626a21dbce79109a00e401d85270efe252c3e9869f0c8218fc0208311095e12d441c8bf90b2e21021dac11310a207ac41e8039066616bc4f5884d129602fc3e9869f10510e963d285228227003432d8113107107ae01c803b03d6213473c865b017e211442888290b5e149434f41eb806e20d424984a1107220c40f58037106a0cae2338a068227124c4264037822620e42188039006e00ec6564113806e00ec00688510226212425d89c2822700344288039007612ec08987571442252c3e889c1108220bc2a980408227003442884bb006e00ec22c40e986560bac0898308810f01e4311408591fe39e4480402380d6008c629804a810701ac0118035127501ae0358869076e2dfc3b587310f2101ae035887d01d2216415f806b10fa03a442c80830086119c44084fd0841020e035840b10f902062258379194a0a5a035c08100d60e940428083010e1edc3dc876f0d0e13b4212834705e20c442b0845d10ca21a424783b4876f12c41dac4bb0e090e960358614810321540748859056e01ac04080830c2e1edc4e280f101460a4c1da806b80d6221400683a510f20ac442a83b710d21174568832d141637b44a78bab03c50ede03587050106021c25885f280d7020c043806b0bfe21a2035c0e910b20ac442a8ad10556) (ReplayFast.packedGroup 6 0x4fa144c00d01620a240f189e11236236444e854b006e0ce419d85e70f321e843c5876f09da1db42578bb70872321c27b83570ff10cee0e98e3c8673074c06b413f9402210c47b40b1801a078c00680370162035c09f8a0111ee30d42188acc827f02c446c854b027e035c48d8e3d0bce1e6c5798a9b1c6502c619c8b1909ea13dc058433988da236448d800d006e23dc01687570e662eb456e4289851222cc44e89e1055a236448d854b001a00dc2f181e311ee08dc21c86bf06c63bba199c00d03c50a2600681e3001a00dc4ff88f70862280446c852d14f23af4510876b0baa003401b865f13fa246a102c6ed09bd077609e883a813700ac01b84b11b1e00ae015809b182e0a2204dc02b0666003408c809b00820c5c17b84af0116011416085b9176a1f443e787a51342299c71182bb09e624a4402866113ae35ac3f28c5f1c021fec04884c10b4900ae02282bf040a18ac00686650a5e046404d8041062e0bdc2578a79009a077427b84ef09ea399c015838700e20c3c65741dd801a04641448bb50f9e2684533833b1c45026e02282050c56003433280b706720d3c30d861d0bea077422489851436026a1a7c2bb008a0b04102862b001a199419c834f032a00e21a7c4af090e01f44024339808a02dc257852f14f21c7c243807d13e6065458d8120866709ac4534205840a2c5a144c8f104d712ec2588119001a00da102c26b023212ec102880d0512156c2b588f109de388a144c80d023212ec427862b008a06742d7880d023212ec29688cd057a229c3d0828914362242102c26b023212ec42784af0a52022c02288ef040a1b94478426b801a124c01b4235808e09b411480cc840b02dc6dd84f70b92161410284f50aaa09ac1fe8234818f18443da888717360f541b880c70e410af63ba86c1114509e615e8ef10549092e19a86fa84531ad4212417f8b52208c5998725069d052e25a84af10a6308446f407f85f621dc3e04049806e1844480403782fe240c0a5807f006e012432d8535162d05fe31581e3143600dc454807f11f6052c47f827502fe15ac44982290d0a233a114c2750ad61e643d189a10d0e08a43178c6300820bc418884f705d213d40388205041221020bfc14b11fe01fc47d856b006e22a447e80d70eea108c3cc414b80fe23ec73c89030092197c01b88a90ffe233c0a5804113b20aec0bf88930496276c476424b82ee0ab417b84a5094e092c38a876b06860d241368bf1062a09c42cf424b871e011c0bb82ad0d7a1cc43d28cdb0e922ffc2388701033600d20bfce791436078a0a5c0490cbe0b2c1258656825f12fc2608085894a129c2cf40498232183c0248085120601fc01b812f0a3223f2097c07f0dca23ea024c11900fe23ec0a5804911be05fc05f812e82ff00dc45482ad1436224a097c1190fea010401b88a904ea01fc47d87ff0b5e0fec34f87d30fae2b7c34387750bd615bc09740cb884219bc57a4049887a078c0248119027202fc020860f010a224c01b88a9062e36bc63387108093046430788ed119e01245828084809310f40f140378c1e0124042807f11f600dc46f81c30ffe233c20e84a3093e032c32d81190b5e350c2b7833915e61e944af89eb02fe0db2065c0490c1e01fc47d803711be02146db8d2b11f901260f18037806e224c53c852f11fe233c03f88fb00920464582833311da010c4814049806e224c53c852f11fe01fc47d88cf173a196c481856b0092292436088ed0f361ddc21c4049806e224c53c852f11fe01fc47d8b9d0cb6240c2b584a7094a233c20e846d03861ffc06b85b30b62032c0e988ed071e05bc25e84210bba1a2c34280491ce9074e21c8b190d020d6c76d416f883a0e3c2768279074e05c4024868d0849032e03f88fb0ad61dac5798a62806f01fc47d87ff01c200dc46782c50cda267447f88ed083a0e3c065811903a60e942d380d70b6616c469589030ca612bc0b785230be205dc3b5884315e6288421989b3006a11620b7c77f0f0a1e944e5876f0f3614040b7821d0d090e9652488fe83a701fc47d85570ad618cc4814037919e0384026807f11f6166c476838f006e33ec0cc844b06c6140c3b9877b12c2281439a8523074206bc2728a6c806f038402682c5119e166c47681d312060e3c03f88fb0ffe00dc297865f07ea046442780711eb231143ac85c5074900de070804d119e166c47681d3120601fc47d88ff13ea10742b587cd01ae13d403881bb006d166e03f88fb058a233c021859b08722c64340890311fe0d8c05e841d0ad60ccc27f886702321dec38787350c0d074e30780850cb6074a1d2c1af074a1a8a0e9c11901972c14467407f919e174422985d11436224c45486550196046432f88ff03a6066403f45d18caa032c2e8811888d7169c66b413f88d6338409f40cb8196240c34e86b911fe14a41608c028d73032c31d86550bbe199234ec6d711261954065863b0cca14a40bb871711520ab4454863b0ffe0aec4cf84f3100a233c476884f0182011c1c780ef0d3a1ae2422c1a90a5a0b140f681f104ae345c37e471788a61b5e46f80cb0942240a065c0bf0fea032c47689e70fa21e9427788fd11da183c0428b73119d032e05f80410c1e021406588a9119e02ac30785af0109195632a81190baa22a430786d71206021446785af0e2e02ac02047178dae)) (q (ReplayFast.packedGroup 6 0x2b2c47f808d182622a2046c03712020ac430c87b90d0e1edc3b787b515be05dc01b89010ffe26ec5cf83110e3613b42358ae280e7008c47d8905006e24041828b1506ba197447f832713d203a42bc88930c2237cc0468cf30f6a22a40cc89a7142a06bc15484f11de9008e039802303c501ce01188df006e24040398893145e1ee434387b70ede27143da894b02ee0ac448287ff021e0bc41828ca506920d0c45e83c9048e0c4418a8def11fe2e7c13988a9056e0a8c15080c1035e03ac2918135014e19d2087ca7f0046237c01b890100e6224c51787b90d0e1edc4e287af139605dc15887ff021e06645268297014603ac27f836f06ce10fc3d38183012e128c34a8704821f00dc54b890081d30ae419380b913d220ec15140738046237c01b890100e618443d789cb1476233a039c90500e6155c1e485730ada240c47f8ca50c6901ce482802311be01cc01b89010c221ebc3dc868701d204b420c842d0c161b343ff81910686144408782db117a0c9c22e419186221172096c0e9004600dc48088df0c221ee434387ad140a1ed44a58073025a2412054c1eb0e321ab4054412d806e240424f87ff057204b44768ad108ba06bc1888231135a0d0c1a0851107d205c40ba82490b3d04b601b8901093e1ffc4b780f1025a0c4415182a1018206bc5e5846b135904b61a0851119aa044c2108cf9049226b2078c1711a8a0d0a074c073120a00dc480851512060aac01188df0c221ebc36689cb0f5a155c3ff84a30e1229c445e88ff0cde1b14074843f0ce6001428140e98a660f040784073806e240401188df05e201cc15788a9152206643b488ce80e7008c602890305e200dc48084fb120a18543d789cb0c7218dc2ab865d0322088c074812d00e5064601b890112060bc431c85570046237c24f84a30c2a1ebc4e587ad0ffe0bfc089819113260f020c8c037120218543d687af13961ffc27f80f186ce1bd2074ce6b0f3e22a2011c037120203a448185150c261ebc4e580f10176008c17885ff052d008e07880bb006e240407489030a2a008c30987af134213ec482862f0aae1b542b5844b11fe31742e3855514ae25f2078c037120203a44818515004622a430987b90d0e1edc4e2843d0ffe224c0bb807f094e12940f586ad0126011c467402381d2240c01b890108da1ee434387b70ede27140e181910a2a129c25282cd06c60c1c22580a30176224c0bb80f100fe008a166c46d0f5e272c27f856b0aea0b32183c03706c6112c54380a30176105c038889301820d7c0bb80f108ca0e7c50442cd8ffe129c25281d10df211b43dc86870f5e272c0e1851509fe140c316819914862ab4238419189f603a427b86d512061454482846d0f5e1edc4e589a1138a13fc6688363117a112c20b80c1064e0c1a074c037120203a415888930c0e253402440e9806e240427d89051bde23fc30987af0f6a1edc3dc89cb15be271434380e9117a0b3415b8607112605dc0c8829119f60bc420b8a0d0685064601b890109f606640c8850300e60d8c27a85ca8c0f25f405d85ff8332106e5408502859b00dc48087ff11520b34449897d01760ae478d42cd84ea26ec5cf82f10e3629fc2f6427d93760b345cf40e99bde0c1464789e904fa295c6798d2501d200c213ec27d0e11105e05180bb124a224a11bc237076500f630985a9007a1ebc3da841b082e1e2c4a588230a8a2ad44a183510766061411b45f5920a12fc47e85b90c820f3c2a48a3f0a42093c1a883b30de619ea17cc56905f21f022f8c44503c5178e6478dc304121c3a21ac13d003109f6182803712020adc548827d03321624039403b919e00dc4808c4b0ffe277c597838f13ee10d40608523035e00ec15382b71151174615c89af0af233ca2d2c4ff11f5166e31181dd83ba0bba236c51508d9152e2b981d08a6b268c40c4515806e240428a82af1151145660280371202114c47d82b1112602ec55681991502023a286cb5b09cb2074397442383ba0ba209ac7ff026a108a264cd05129e08c2238c177112511b601b86131201119e47d800d121d02a62208ee101510b4630a87ad05a212a42cf408183c20202190c069064111263d38287019d10ce29187011079108e2ff84ec87fb0de452343f190de2c8c009870f17b90a560d98294874b174c387438780d21bea1b6c51119e22a5a1a7c77f0f9e208219dc96d16b105b60b6831b0aa10a7626584c9084108de292873c83a713c441940cf8f121a242a18545050a0ec41d681f70e6d02c606780b103c5033e02280b1819e23dc23380b1053a22cc50d889d11b2011c0e984af190e257406087490d7e1ccc1c188d91166119c50d889d175a30aa0e9ca1b113a033c47b846701620a7445982ad13c2248c11b8a8b03a6245211bc7d10d7a08da067c0b11246113c61a833b035e033a19dc965191a0c4428a40cf91b202c449184bb089e385c06787df129610c43e9890313ce154c755433987e210847bc415d9be6201209fc18d038102c605886050672236409f88f7001a00dc2188a0101623af43ab894b0cc62a640ae433991b204fc47b800d006e10c450080b10cbe14bc4598ebd0fbe1d6c0d786c3057625940608289113a25140f14289808e1d2209fc0b10cbe04fc2e685cf0e1e143209fc0b10cbe21bc3f040b191b202c42a5800d006e278414488f70862) (q (ReplayFast.packedGroup 6 0x9ac2188acd105a0e3c1c8888d0fe6234c46884950862022c14282870b2e033c36987730f2e140426981a0811710c405f860d018a1e341b7407d801a008a019c0ff0162091c01f80ff016200cc15f8119057600ac04d8eb10f9e1f443d287d70d0e3c242dc8169008a148442f81af0f662594646875903c201f43a3822d09c6390c1e28488806703fc05884a1007e00ac019814f0cca352c07f814f0cca00ac05882bb04e62c5c1bd808a829f053c07fc03f01f2008c0f2865b033a39e428d80fe83cb0aec73c82c0833b00fc73c80d701f20b8c1d6811881ff00fc06b82bb08f200ac08c84b513da1f443d285210a3e06bc1c18965191a1d1c0b284e1190e037c1a7403f807e0114497803f008a03fc05b8abf03c502de02280230056010408c84b5091e223c472831702ee09ec1a9403f833a00fc0218c16807f067460b80ff1cf234ac32d802b02320b1422984f504da27b43e88a21041a01342d781e51e02220c1bf81af0072323440c836b00e200fc3a38d6f0c36096c05b420d88a634ac32d81191cf220b42a6820c84db12bc4298e670bb507962d789ed0fa21f54639876f100106760a780b1058e09b401580410232305c2ea866d033a07942a68022858f352c136c02b029e199407f804d182e114c15d852f07ea13d4038844b045a390c1be41698602008a0a7c247016103fe50d80ff0666196c1638aab171e39e46dc802b02d2053c49c80d303dd05a632d8a24829f135c0b486510026101c0a780630b1235c209cc1750f8903fe27785190e16008c09c80ff083224bc08c84b5005609b44f643ad804600ac020848f015623921cfc4910f0102ae46580ab11490dbe2a288390a850d4e276848f1e850d3e3dd883110090cae02188148603124c05842e38576196c160cb1706a628e215fce790162251c15f852906550afe73c80b1128e39e450e802b0576267432f8119057e1c4c1a78c171e110afe08c802b00820c5c08c8a1d0162146401580410132131c45588951c8e241a123c00d04e508161c7824683cb0c5c68387d1144218ac63d872c831f063c26c41b5840a07f208dc8f111e623bc46688010ab220a205fc4311942115205bcbe5089500ae05f8553057602fc0f2802b133e2e1c21c402b817e00ac05b84f309e2261476c81b50896079205bc02b017e079405b898502360c44150819509f2286c6b5411b817e03e4058800d0f66026c04c8119145a21c43b982f10a02066437e402b86de0c440f282bf017e046c4cf800d023202dc38f82c1073e28b43b989f3032a03e4058802b07d211e421e8cb502420b8c278809915220664180850111de15fc48343018bde2344469878f060214121cfc07d1969046e296852f02350dbe57782bf017e079405b8a4505462d04090835f1d3a1c2c03e433d968220ec02f813d0e750cee0c981dd169d02fe13980bf01610c1e27a8ec6859b0b8c05042738926008a136c7d11442123c77142478676341a10fc4f709ea20ca0f2c0bf1349071e2478022836705c418d834283570104462419182322482024c3b1075a1cda01ec1d10e9d00ee1cd8037836e06140048a4a804700dc480803b11260ac44ba803b112605dc01b89010562008c3ff898310d6012418c803d120618543db87b90ede1a1c4e9807f025f1084097814b894e309c089403d93060124188803b007a22f44d78191035601f4188803d117a26bc0e3830500761f1c0a541ab80920c4401e88bd135e071c18280230076052c15b81ab19e6295c2778a8b11f906ae18285791a4a01e45b380dd126906464c18049062200f445e89af038e0c14011803b0c7612bc427814b056e06442e88cf3017a349441d819f80f224d20c8c1f30f1225844c18a5709de17d20a5c293054615e40af8d248093008c435803b112600f4321864102960124481414b82ee00dc48082b100461ffc30a8d290f720bec3438347049204ba024c177006e2404158862b0c2a1ee434383470686067c10f870714f500ee0708023006e240402489030a2a18543da87ad1296260c502886b03c610f40a586430622117401d88ec80930ae401e88bd004618ec01b83050c6e36f4333403d804600dc480803d0562224c024863b0f6a1eb44a58983105e12bc427815d81aa2b4423281af12a9053e65280b90d3504d618b8699067a1b1c0e882151819023615c8ca5017206aa01ec03d120600dc4808023062e26d401b8901011a0bd417982f1062e18ec3ff884f098212fc27386150f5e1eb43db87b91396260c4e286870d3e0d1c124819f09be1aa437b81130ce20f641ea88df1ac6224c04985a5183e23f44678c691c55023618b89951a5220ba01ec023062e00dc480851505ee34a44da4023804623ec01e81e303c200f448180371202008c47d846d011a078c25284a70f721a1c3da87330a2a1ffc6f9844b11520ddc467813511260ae46e48790826b05dc604826d008e01fc18a8d750b3d023601e81e3117a008c47d814f00e7078428981e4807b008c47d8073117a0234652812d09e200dc480810f112605dc158803d0c2904b61bc814e821f13cc0d98ef10572057201ec0371202237c3dc86870f6e1dbc3da894b120a008c47d8073117a023427884f3012213bc47e8ca507920bc43ff83490686091c6f788ff04e600f455a85e1094619d2046c905011a224c05c8da2811b) (ReplayFast.packedGroup 6 0x49e23c81268047122c011426b890e008a090c121004509a61de8022823f047c01142678772008a12dc4d50045095e1df80228433134401141338776008a042c55b0bbe16a420e85e70f321e2c249807d00861e0c3cb89830c7e13044bb879b0e621a9c2a286bb0432021202ac5af072d0146028805480130024099422d939e046a04fc09f0235078e31586d0824b11e40f140e99a3e0492006c00d01d108ae1598968805f0ae40174035874600d2014c0290e3108a60138704843f184408d420f856e0fd2106cdb5029d08262428022840f123401142038c220e3c3d68a0512662fd42e185c5045107a627884f301b5079648d8abb0235078605e8a10805700ac5f94115805604520efc02b0f0d077601587f080d700ac03540f5805603d20edc02b1321073e0158516838f00ac543419d805639220c9c02b1a4d05a601588b082bf00ac407415b8056199a0a7c02b122504760158918823700ac48f41198056235a088c02b08e9041e01588f4820700ac23b40ff8056239a06fc02b11350366015853081a300ac48540ad805614da04ec02b1c9d022e015800d17ce0274006802317ce022c123809f986a027a045c08b015a2f9c00680cf03c5022e05685c71b86022c38740cf89ee003415b84f501b60b2405082a3052605846f840ad80562f9c00681e3019e02b427784f50592112c29b8124819f171c3878659019e08c401580ad09de171c20283ff0a6e1554301822b04fd033e38785c70cb2119414d821e81631c3c4048658815b00ac006802317ce02b4058809c816b03241c885270d6d02c624988f7140218442188f34815b1df45f3858309ee13d4067800d0162136c06d850f08c202b422581e2815b00ac05a80ad08ed033e00680d90222028405a81e2816317dc2a784f509ee16142c184ef0b8e004c19680db1da609a442b80b3052e04f4050409f91ee24dc010407981a21192020c041064e003403c8077013e0aa4325825d05d20bbc27c813d0035027e03c807b064e00342cd8261040e370c04f80db08b60d6c2f8409f80f2003403d83270b36098406f4079801a0c9c03c80b1032e027a058cb41019e108a03cc0b100f103e6015800d013b212c48f407980560c9c15182ab055206bc020800d0382064c5a780f905de0bc40b18dc30b4e26b44898b3704050106193809d055201045a78c8f04ba070404e80b080830c9c04e82a90082064c12e82e51681010603c832705de0bc404e82a305560aa40d7804101fe0f84018809b0026169c207840d08ca00ac4d6891311ea246456088d681ff01e404e832705de0aa4006803101f23c1c0158327020501e619382ef013a0aa400680b101fe041c0e0870f003a03e403c8cb2820f0fc404e813d0b220c9c15182a9001a01ec03b826504ae006c1e3828b020e17e428583e71a65041e3018e690a3903fe19382a909e6070413280df89ae370a058c327056e0a8a04ec327001a02740ee82e8813b0274193800d019e098405840cf9682083c02f883a813b0c9c006809f040e027204fce0501f102760158041013a370c3f3809f01ba07a4009409f80820034193833b15e20aac04f86150f5a28146cc80c10157003467e8022813f00ac006884a813b00ac006832706762bc415580c1095e1c3c425800d004618543d68a0516ea3662020c327001a033c04f8dc3008203e410381930e1e0aa457882b901bd010619380ff055220d419380ff0552033c00680ab04ba0ba409e801b013a010419940ab864e03fc04f8b131b86033c0098401020e0ba409e809b0b2202aa083c09f1b86033c0098401064e03fc5898b5f015503fe193800d067a027c058cdc309ae13c406d409f864e027c05880ff19be2d0207fc00d1076017c09e8b2d191d027e0678327001a027c07cc2e9086a0bba04fc02b019e098400985cd081e027a06bc02b0cd1033e193800d00f201dc067815f0b36065c3de40cf864e0aa40588dc3153a058c1f740b180560c9c05840bf805602c62d3891f05460aa41558998815700ac15182a90382077c0ed86030cd1026e0158ee4811708241918ed2809727844c540458056247c0e185df113a0ac447b800d004610c44f08a010c2a1eb43db84950922123c50289c50ede2cac2768a29083e1d0c3a286ab0d1e012c049404380560472020c073089500fe00681c6806704141cf402b805639e402189a4805700fc06b803312f600ac0208043008a008c24781e31196238c0458c3d1556196c08c80ab0f9614b400a408b9196106446e8b79159d010e50d8033807e00cc045809b01f20d6401180b100860c02058c03f013603e41ac802301ae00ac02080b1096612dc2478b77092a232c47187f711ca15640e78bc906dd02c601982c50116026c07c80b1007e0d640f1865b0046035c24786330f2a223c47285570bce05dc3d0876f06a502de08388d481630cac05b409b811600cc73c815b137202c2045c033007e00ac02080bf0232026c0458e7902b602c4237845301322db2045c03f017e00ac08c803301363ac43e88a2101ae033c01180f9016e03fc46a88cd0e5a041c04540ff98f6046a07cc033009a2112067c04508a60d6204dc09b10a603e405840bf801a008c180803f0066181406b800d00460b1432d8b3f0c4e11bc31985570116035c46688ef11e223cc3ce82670d81022e0e1802b0082))))) (q (q (q (ReplayFast.packedGroup 6 0x155c0088191097e130425a81bf029e057c18b802b176a1f443e7860d179a1b343c5842d046207e40fd806a84630b6452582f50e71084e12d82190025004627d81db029e159402e80af0aae158c0df819102be25ac545842d08561f3c36683170946044c31c801109f906fe0c8802b050a0a1c305869f0fa21f5c3a68a210f4a1a1c0df84c1097e128c27d815f022600a431284fd08823dc41a580a302d2209427c41bf832200ac27d815f0426037c2518113005218e427e844105e20d2c0518a8509f220940df421383220ae4109837e845f057c08386d909460e4439b4213818203545ef810682ab058c09340af89f6076c07f805d0aae02bc31c870902aa112c62e82090046058c09e8dd682ab06440d58317029e2ed43eb868700560bc40ec81c9088a084c13584af02aa11a422d80df150a0aac1bf415582aa0642109c1431ca635540b0828d054507661048eb7004507265e18b091e4209aa0dfc2ad02d1065e06f82ab1509055608381190213053c01586930ec10416182856081df105408c40af815e06ac27d81db017f155c38440b182ea05c42cf40af80ba0644057805d03220c5c27d81db029e155c36680b10a8211fc31c82f105b902c602e8191062e12d40af814f0ac6159405f86470fa21e2c37886cd0a9207ec24a839f05ae0b540588118817f1bc436684b50b7e170429f853d092a074426f81090902182c17040b18ac615940f581d105b20b6c2a081f903f60424082843709be0d941c28354815f1f3c537405d89f60b1c51e81da8067026451e809f00f9000600a807d058e01741608431006602c43da87ad0f6e00044a58a05138a1dbc15582b719fa008401280bf0ab215bc2b680af03b2225c0a98b2b0722055205fc02119fa062c4838895189a157c2ae8393104d02c61638619145e08bc44a4033858e0ae4308800180fa1ebc3da87ad1296281467e80c100020a9415181af04620c9c1f4803303161482019ca05004233f437884b1086215642b7856d0f4e230404b83910782125440d803280bb0b1c00a807d1222202c479880d121210c42b185650c2201743d787b50f5a0ae4378894b140a008467e839101820a9415181af064e1484461853d078200ca02ec899058e0ac451787ad0f6e123c50289c50ede0b1200ac0bf0aae01f402e8241065a098c4e380b103820b1c00a85a704ca09846e382a91a720aac06081971222202c44c8909118622bc0bb8617135a15943d787b70f721e2c4e2868701de07241a38349062a0b3c17a83af0a91065e16381971006225445f88ab0c3226ec3da87b915be1a1c571871b173d065e0ec8559015e184c40388ad11821ed43dc827515be1a1c1a4871b0bd500562ab80b103820cb44e3807d0cb206fc154845b002a11141ad8d4109f2018c0cb82830d2d06fe2578263037e13e41b0835b058e22242ab86190f6e1ee43b786870c72155c1788ca501e60f9c0ec8b5c83830cb44e3807700f601f42e984f709ea036c41982a904ba34e42aa826d00c2049c31c828d0141017605f805d016338f406b877c80bb1c3c2ab807d00be0b1c05885a70bb2103420184090382005422f8f7b0c720f9c178836306ea110c27c88251112259c3da87b912961a1c02e80f30ab2023c0ec88af0a4207141a441c18aae117432686328163155c02f870f00fa02c45d58015891e0052058c70f0aae017c0e082b70c720c3468b821301b201343ae8233041e112c058835709f1084e12282131049091627c835f0206211a117c20d0562156444c41d99cae15640bb88988383196418882c700fa02dc2ab888912ce1ed43db8adf0e6627143b78025038202bc0c5826e8383310c44c40af8ab2225c4dd88ac80bf1c3c03e877d015e13d427b82c901b602841e6846502c208c4193864d080a049c02f8586815f1df405781ef0c9a345406e82a3056e13dc0e040af8e1e19641188dc309ee13d406d846508c21014081822f0b0e00bc057881e817f177c045816b013201040ed890d122a204c46385650ac6076421e82890e1e02fc5d585cd113a196446c82b10622278430c8cc30f6a1edc3dc82f5003e252c4e28687076e1be41a386af0126011c13b85bd048a1482144c08b013205ac0ed81d9087a245448685630aca204c2ef807d04820cb413185cf138e227432c88b71166184425787b7138a1dbc24a8289076e06bc35789ad0fd616ec37341d980fa05ac0ec40bf8e1e08c4009865901ba02fa144cad1113a0cb44e382a91166030414488d885c712c421886110f5e1eb45c286f1140a0f0414384951896012401942c7829e04742ac80d0858b009448888f31212203444c8431004215942b18177092a0edc2768b2b0d5e00f41ce8092858323c42ac88ee802b005447242bf829e156c08e42bb87aa12541144139883a285c09c8c3102e210843378684842b05dc0a2416b8cba0ed4264414d862a042416e82db06820d0c10a81fb0c160a1c0b5814d00921202159ccf91bfd0a2e2dd897884ff1ebc22487ac84f70bec0e8426f883a179c2f5826f071a04e425b83d9092a1772137c41d0bd609bc7738ae3074e0e841eb870d142e12dc2598495010504e620e84ed092204e2131cad104c6117202ac4bb00a90146029805084e70adc1b5405d841a0172001c55b0005043e278810e803311e400c401b88f2006a136c4790785) (ReplayFast.packedGroup 6 0x5dc00b808d05e20c1469881aa819f37bc0848190811b146c31c8595139202f40f08297052600745e940818266076201cc4f505920a5a00bc2ab002e023444480dd1bde0204082803900e213d410680cf065e35ac15281af056239f444c40cf854635ac6fa81670cb1020604082ab002e023444480dd0a3637bc0318015019e271c14080e503322a5c06cc2b11129033e00b808d1112013406e8def0556146c06c820f064e0cbc19680cf046613e414f8dda831701840f640dd811a020406e818b009a0aac00b888900c2096428d82670376164c6d5816503db2094225837501b626c40508e8b024d079e2e48d8482cb0a3c0b2821b00e20d841f385f90bfa1d720ddc0810556005c04688890a3609640ad86331af60a3c04340dd81020184182870901ba18da0c5c2ab002e023444480810277013408881c70a6a18041bc81bb0346083c0f380d90bf618ca082c111088d023604082ab12fa02ec2b0808d0346112c1ba8ef10142050407d81d704f1032615788a706d22282048c2af1169023604083fd12fa02ec1558f1a810f013406c80e503da06f468b4081802e0aac652856105260a4405e8065034e222200bc0810556005c060808712fa158411c808d10ae0a92046c087017615844be8c47020e0c34652810501c2020400b80c10386068c15a844b0e060dd43588091014203240a3812700fa062a043c2ab01be0ab40b48a37010e329403280bd0525021e15580df011a0a4c22383050356021c03e813b0221023615580df055a05a404080170182023416a863900c20f7c4e483e3051218dc151835f082107c616e807c811b037c15681690102005c06082ab03e202342218a330a6907c614782ab01be0ab40b48081002e28dc58380c105461f8c072c04d01b207c2046c0df055a05a415583050102005c06080e5054a06f40dd807109ea0d7c1b0814f03b20f9c2098767032237140e34087855a05a404080d103220c5c0468107010e099a046c19102320204102818a8103023404080de839718dc4a8830503b1005e08c801700fa37bc08e81cb0176358c225810706c610c461f41cb802e072c0b48def00fa0aac02682a1027603641ed807109ea0b72150c1cb02d201f408c810708620a840d78cc885430aac0268def1b8e03641194039837600e20e5cdef023a01f408c82ad01be02ec09d810708620e3c656845703961d5c20e8b52802f03441558017020e021c1338169130a0ab406a80de84cf0aac6b1804d04b20c1465282670896209462e837501b6082415281bd0425099e14781d902ca099c038425985560a4c31b863904ab02f406ec9c902b5021e155813b017a02ec06f804d055a05a406e83050e121f6c148830905aa3254043801a81bb064409d80bd0556037414883090332004425a8a7d1d61037609d80bb01be0ab40b4819105560a3c25a816500e2037412c82a481bb05a40c880dd04aa0a8412cc1af1b6213d40a74255853e3a44198416583760594522421b88860dd429a89b10376059615281e702ca0964198413b85560a4c1828ca5061a311c223844b01be0dd41568169104a26c406d86cb024e028200bc1910556062c00b844d06220c5c0d5830505d60a4c09d83090055062e22782ab031602ec06f82ad02d202ec08881c718ba07640118a4f04361c220c5c44f03220464155829304aa112c1828ca518ba0f94011820902c61dc426b83d1021104e60ab8608816f12d44e8408380fa18643d789cb016e020c4848001110d02de46880b709fd020e30c87b50e6610741d083a90f6e271401287b90d0e1dbc56f826f071a062c2d98139011e13fc25b83d9092a13a404142dd823a053c00880df023216a436087990f421e2c3b7876d104508f631d84af02b608f216dc99b0c76056c501823d8c6618dc11e820904d6254469742d984ae082202cc52b00b10b5e2a385450b7e0eca16acdad00e1040627b84f502010b3e27a84f702410b1e0998208858b129c39742bf89fa19ba144c15b0c6d0a0e214820884eb048413542658fa20992126c3c10de90916279802e844f084c13541b589e609ac2788120831f0bc460940f9982a081a077c10703be2e5205fc24d036901ce295807281030ab422981688023063c06f808102d203e40c88011029e057c1ec80ef03560c5c05f8e370e2102fe156817710ee36bc604834305ea02fa077c01101a2063c1ec822701be02040b482ad01f2053c0af835d023615a431684a7022606440bb855102da0c6421084bf01de1d8a113c0f90aae089c15f815b0c66046a113c5df031e03fc06f808102d20ab407c819102ee00440a7815f048a154411383d90942128c05f424581f2064407f8557062e06ac38484a102350206040824504db128407f42658dc62ed2122c01108a60342039c1a900e61472040c01101a2046c12281a90101098609080a0848b063c07f8011023603e40c880df02ee03440af8557035200ac2f281ab062e1a7c54887d705e232943438345079208842518633017e177c0ad40f980fa004406880f90463123c07f40f98a3603e20edc493023502361fe808c831f004408780d0817f015c3c9857c815f0eac104408780ee063c043406b860a34e44d7857905260a5c15b8a56802313ec0ed8011017e06aa02ec4df0de615245258351147d004627d80af029e01740ed85650ac6)) (q (ReplayFast.packedGroup 6 0x2da408c4055802e010c00c811d01fe053c03a80d10dc2046200cc6110f5a260c3da894b0032010c752815b0d3e01546c989ed00da23042578ab507063d5202acd931185006630887ad13061ebc3c580431d4a005c34f810d0032015408288c080ab010c00c87ad130602fc7b24019802e010c08687af139627343d689830f6a2b7c4df8ea501f6015432087790032023419b85e880ab23c448384a300a9006675287ad13061a7c3da894b15be1ebc3c589cb13a2134c3bc8e23011a14844d98018821b3a943d689830d3e244446187610c8202ac47941058b6a16ac63481050d3e0c44158845d1115041643585b709be1bcc2d58aa318d21a7c25a8ead03260f2c2cc406d80863aec082877900d90416406882f118503ee021801711c6239469d88dc809f04e41908253009d03ce2ab89c909fe04a401440dd868e21cc1a140cf89be10840e8866f14e5032e0c381b681830e540db86df0e5502fe00b80ab8622021a046c2c111e5021e22e806a80332a8c63485ab00de055c00c40838dd6044a03dc3831ed501de360817e80a7160431c80351b2d013e1278114806b04cc16780228063050c09e801b889631740114019817e256200bc017011a0064185830d019e00c405d8d63003618643d789cb12fa0ae40cc80350182013c20d88ee809f18643d68a05015500d615182a5065e215c0bc81d701f5006e00c8ca5011a00c46b1830b060a005c15c86150f5a260c502804f1a56056c01a80530622006c15180c119fa01ea029c99b11b600b447c404f802e023400c8ca5019e00c46b186150f5a28144c1897d03320ae41e48305009e014c188801b00ee01ee47c882f117501de00d843119fa030415381af025a1f7c46d40538f5e1eb43dc89cb13061a1c4cd8817121e232446d88f9122e3dd4171404f80620ae44be80191ac602ec067830d060a112c62e810b041205046aa84d7165203ec15381d7009d00d62c481330412008c26b81630b920f42018c019019e023400b803500fa37bc029801500f618543da87b715be271404183630896028c147828d010e261406089250061014e00c80351bde329406782f1011a005c08886190a6a1ee4343805301e613dc000807701870d8c0e34053856e04ea026c3171dd23ac201ac019006a014c03d8017011a18543db89c5004a1ee434387ad13061ed44a587af0de21b34082804d060a0bc4096889f1192236c48b814d0032329418288c9089e164c6d5828b046a1f7415b8165031501ee186830509ee13d416480db00f60282029c019060a32941858105006a030c00b808d0c2a1ee434387b70ede27143d689830f6a252c3d7878b089e177c1e482f1087a18ac04080cb113e232446d891702ee0c54189828b0692108411a86f70ebe09dc02984ac81970c6c18c83171d52222c2d1817713a601a43778eaf073601740c282428187164c09984f709ea082406d825b0426079c1008bda81031ebc3d687b70f721b344c189c50d0e00941a0834314ee20440bb8175026a222a01ac019194a0f2418282f1011a005c088853502fa020430a80dd0a761eb450289830f5e1bc4065810d006a218c18b80c307f22d6445d40dd8f5a28144c1817d0196043406e80359192236c47c83130962008467e8c4b071600d2065c7ad0f72260c3438a83021902060658081088d041600c8ca5019e0c1404680170086056c30c8d2b0f5a260c3d48105039635ec319410d9122222c262889e81870c6c18c831709be22ec3798d0d01860432065c0cb088d049e24a8229043a293427581770bda2262085c023178609aa06eceb11dd6266a065c1d90392111203dc155033e049a018c837111a107444c401b896212d447c401981ba023400b80cb1bde146c31b86390476155c2b086190f6a1edc4a589c50ede059c287844b088a028c00c801b151201ec54b819915220a44018864f08b60aa40d789431132235428488ae8063146c6f7808d002e18643db876f0f6a252c03d87af139613fc54b8a890146113c3dc8687138a2b7c03e803108ca0e0c1af839909f20fa4206817d02de19641888cf102e2148c1a381c50575006e05185570ac218643da894b089e1ee434387b7138a2b7c03e84af096e12cc00d810b02de0e0c23280310fb606b4148410b91a6042c488416f956a226446a88c3046a22ba018c0c1053619642d382bd124a226200dc0a30c321edc4e28561056e2a4416a819906be2a5c232889508a23dca00cc07d13d2323c00d803100322d7a0b3c50f038d01ee468890908a2285a03bcd190c31006e03e807b00ee097c105801b09f104b625a8eb0820b0b6c25a8a6f1d5a3aa457288c281cb05dc11540cb8c6e18e428780ca80db01b445d40cb84aa112a046c017011a34ac07282f1060a033c31880d102be0464082807d1bde047420e805f020e077c218838f005a1f7c4218495159a1d5c510825102ee05c42d88adf0ed6032c0b741058356064418b8105020e279c3eb8687150a037c4be80bb13ce1f4457985ff01a104160c88d6309ea0b2422580df18ba2a140ee8b9080bf070402f40e5811a037628d84f50c72078418440cf825a3292046c011029e023405d8c47020e04640678b690239023604680df002e037418280e503e20642072c1ab05e201d454287111306191425a823c81bb02340f88289011b053c6f7819101be) (ReplayFast.packedGroup 6 0x134031813307a2361427b84d704ba20aa05fc3110c7a3ba44d681af016313dc15484f501b502362c0804c80eb0064002858117ae013e257804d858e3dea014c17505ea0d0a002c029002e03fc24780290032005c0088005009e06440d58317029e03fc0af807500562ed43e887cf0fae1e2c343854503f607dc251804d0ce6127c089404d862e03fc306828705a6127c117808d042613cc131819703a500a60268029002e023e24788ea809b00a42478029002e120c56b4029800a00640148917009e01340478eba809b1f444df861500ea0abc4564029809a001405f80190162232427988170052163400b808d00ea00bc2578213012222d40f4889f048218540bb87b50f6e1ee44a5876f0d0e18e427682f10f560d0c1388311062a19c415484df035e16ec1f640bf809a00a40028019002e1b3c47c804f119201d440b80190b1a024445a861515261ebc3da87ad0f720a1c142878b129628143438e01019a02fc33c87d8819b12f425c810d08ae051431282f30fd101d62c68df300ea016205fc69101e10136047804c816313cc27881e9024209d410983231bc9023e00c80050b1a005c08781e90e12023425782131d621f444df8615055622240de82a4811b07a4087810308c1013602789e3009901d60e481d8809b01345da404f803200142c687088053005c475800509062aa425784bb11ba043c7aa888f07063cc45174005800a005c07f848f000a005c008814f01a20644015802901fe182c077804f04c6084c03a404f800a06440a78017002200ac07f80290c1603bc02787cf0f16150c1d585450faa1dbc3e88af301a210b421580df02ee02342518c270a0e10fc2828181042e1ba2046c4af050501d606a84650706357c08c4029800a06440a78019002e004401580ff01a200a402787cf0f16150c1d587d10c1a15140c481f3093e2bcc104821900ea06ac14381f701e606fa03ac3050c45013e0c8869f0c8202fc0d5402982be041c0ef80ef03721d8451180970fa21f3c510878b093e30ec2a285430722062411b40058c22005c03a88eb091e01d400280098f6a252c3d7801711d6243c15582b1113e02a436781510a65001600b807511d602343da894b121e245c40b8019009e0024464802901621ebc4e58a7509461b340bb8129087e044c27f808f0d8a19cc2ab8691000900a622787b512961eb43d788170f4e0f0414380290163227c054c15d010f098c10940298f5e272c53a87b709461ee434389c502ee04a4089833501e600a435886d30c72023c0d082f106920d0c0e683150199002622787af139623ac4878a7509461ee434387b51296205c2ef862b059600241458a3b05be159409c82ff025a0acc05840098596113c3d789cb11d6243c53a84a30f6a252c3c58817010e05c40bb889f020a22d45bd8e010226108437587270b7600244c081fd07e61522043c7af139623ac4878a7509461ee43438817010d013e3d789cb002e23ac4878a750946263c3d688170d9e23e43d38683012e013c4648111078205c406281290151013e00b88eb0fb20e4434180970f5a28141ee87af1396243c53a84a30f721a1c3da894b134e205c00c862b0596013c44f8105116a2dec067867c809f0314027408d80ea245c08a84af0f6a252c04682b10269023603a8917022a12bc3da894b011a04d209cc42d08561ed44a587af1396044c34a87270ce6257c004408d802e01d448b890f02ee04a408a8019011a1ebc4e588eb14ea12bc40b84a3022619cc0be84f906c20a0a09ac15d113d04a63dc86870f5e272c094412d85fe0cd46f1408d8f5e272c4758917121e29d425787b90d0e1ed44a587ad102e1e9c0ae889f02ee128c04388c9050e0a1404682b7116a2dec08980f3049a0d2c135863909f20c340ca867f1d7d023614282870f1614cc1048029075615940fb8546810f18ac165808706220232094c565149a140208ac01711d6243c40b86cf11f212f4088804f9192005c47587ad140a0f7400c862b009e02441588105113d04463d68a0507ba1ebc3d387b512961e2c4e58287050a0434380843309be2dec338410d872219e429281f90b7a1cf4525404f8f5e272c4878a750f721a1c3d68a050f6a252c40b804f06da335417f811305661082082c2c31b7903ee24788e080eb01d4308408d86da0bfc1a14075811a1eb44c180751d6202fc321408d8f5a260c03a80170032177c0468a8d07021edc3b78a050f5e23c4747842707ba02ae628849f0155033e17f80f0815721ac3d38339012e0854276408d9592238a03ac4b500ea005c04680cf01f618443d689830d3e190405588be81f712fc260801700ea023406789e506220c5c18c808708ba01a420588c111161b74377873f0c220ac43d787b5135a272c3c5894b006e01745bd8c96819f130425f84af0f7e14e431e85b90b8a184426f87b50f72252c343815d041a03061b68670811b238c7418311062e021c45c4075898212fc25d88f111de16e430889810f5e1ed43d689cb0f16252c4c18521176a022434f806d8cf601a402e86ed0de61b7464b8b7b006d016e18d8319019d006600c815b1a5501564d587fa8033056c0218019023a00440a7807500aa01b4227808d0fa21f3c3e987a50f162b7c2a288230eea1b0402d89430f622ad40c283510181023634f8d93035501b60a78011020e))) (q (q (ReplayFast.packedGroup 6 0x129417b844f1ac613bc44f8081122e236c18a828b0469036e00f845301b618543d689831d2a16e4074c4ef1d75036e00f8d6309de184c3d787b50f5a1edc3dc878b1296260c4e286871d62009408185b9147e0e6c5da881d1e02055c12784a50712102c210873f0766150c2538566815b123c067409580aa1fda035c8dd0906343a00fc01f00d6021c06386130f5a260c093882e80d702b4464801f121e184c3d789cb134201246688aa50f721a1c3d68a050f6a252c36682f711f2205c24984a70b3a01ac08986b3012a30246948b8d17e9025636283130be6137c1c9896f0a461164305842f012a2fb2056c0ad117e200c75680c1930e184c3d787ad0f7203044d089830d0e33445da851107b215da056c6130f5a260c3da894b0f5e272c4d08049139a056405640c1862e334a056c6130f5a260c3da894b0f5e272c4d08049139a007c45d887b00c1007e00f80ad01e6021c063808f019e18443d687b913061a1c18e8b5b12ee137c07f80c0815b007c30987af139627347088c590f5e26840ff803b8aea1eb44c187b512960564086401f815a03cc04380c7011e184c3d787b50f5a1ee44e5894b13061a1c40e893f16b6137c01d800d01ba2a14552801e8077031c04386130f5a260c5ad87b512961ebc3c581c3016a00ea056c493027a184c3d787b512961eb44c187b70ede00340a489a119a20f6404c82f7015a0204188831709ee13d402180db0bb603a46814149939627344d088c9117e222c49f8f69143e25dc43581770d4210840a5400d801a25f209ec1c30c261ebc4d0814919a2026405ac2b709ea13dc164810101b609cc050813d016905260a487ef119222fc2ef804c81eb035c07a415d8efa0504137406f82ae03cc02b81d10cea1e4c26f8ab50af601ba042c085029d056e25780ae8033049c05c80bf0032080a0acc4a70a1903de19287fc815f1e2c0578542815725dc05c8127027202ac07b4155892601c627984f103d201c41304153824e2a2c078415185f212940e84001800201f207acd4f06521ca41d280f4800300040ed414d800207920a4c001107d0276000809c813f000404f40418002010204dc0010135012e000804a808b00040224125800204920a2c0010361050e00089308283000450c41238002048a09fc001045904ee00089e08273000474941358002389a099c0011bcd03d600080f48263000460d412d80020562095c0011df9049e0008e24823f0004616411b8002087a08ac001033904460008e32821b00044fc4105800238f2081c0011e1103fe0008eaa81f7000472140f78002351a079c001102503c6000891481df000408d40d78002035a06ec0011139033e00088e8819b000448d40c78002248a05fc00111b102e600088f6816b0004187408f80022432046c0011165021e00088c680eb2a2c6d887cf192e1882035c5750a95018e30989d10f5e11ec7b14061894e139202fc86b09c9014e109804f84ae081a004c009059e1d5201dc001103a109436d840b0e7e24546168b470075013630987ad13061ed44a5893f0f5e3da44e589a100921ee4343804d10220c6c669824b01b9013640e893f09ca01a417e8130809315d431782230a0100a630987ad13060a7424e81128047044c02486eb02f500662678bd702a62cba00bc6150f5a28144c1867705a10036131813f15a1002610982d904d6047c009400588522d92000c001002e03fc01f8004800300042778611000a01f4247800880170adc0d484dd15a239da004c7b70ede1ed43998adf000a00240b5807d002e1fdc472814904de232a004c00500fa123c3088005002e01f446e84b10c761b3c3d68a051dc50006002807d002e03ec002807d091e000469580050c76005c00486cf09ee005402f84f5152e18c42c580b312ad002600b80050002022c30887b90d0e1ed456f87ad0f5e01f400488b9092212544728d2b0782002c00a805f152e18c42c587a703320a4405c82ab111e09f4093400b8012005c45c80050002022c30887ad00fa0f0450287b512961ebc47287f711ba12c40108cfd146a25bc1c887a7018e0a1c15f4001800a005c0048def007e000403e88e311ca22e430887af0f16002c23e8d66801718443fb807d092a16a413f4009800a005c1828327001a01aa002c009002e08c40048017011e00240028019002e123c2c086110f5a260c53787091171002600284ef001200640028053035606442c085df002e00a4155804f009a01841e4813300160b1c01182131aaa0804151400b862e190c3ea876f0fa203fc0af8107039e109c36c864914460a1c142839100161d1420f80f709da05dc031402980120064002819100a606ac18b8581002e00a432187d70d0e18e41788a850366037c046808700c7190c3e88a2101fe057c08381cf084e1b6422a8287050a02d2026c01902560012014c581009d00260268017000a00640048029062216047bd808d0266018c2e481630045018e2c08f7b0266018c02980cd07a209746c24009809a00243084029921e18443dc86870f5e272c02988c900520db448788170b0214ec2ef862b1ef60f2437f815109fd013600c8005002e01d402983170c221ed43d6894b140a0134158888b01523ba4716404d862e014c18880bf009903367bd813300c613d41e884f71056135a026c0530b0227442d384f51ef6) (ReplayFast.packedGroup 6 0x295c01c40058016004c020801300fa125c0178013011601f40e1801900161fdc44788e50c52238451782b109362a543d787b50f5a12744e589a115be252c5cd862f00921d941788113045210840c181470d1207bc2f18004802700bc0e180190062026400985df015200cc0648613002a2a5417e82fb0f5e1eb425482291396060c4c98688802700c404c802f038600640098611199e1ebc3da87ad137e272c3c5894b130627340298137092e12a417d80570e7e0194048804d09fe0d9c54b820d05ae060411440658d9e0194487404d806202640178ccf038618443d789cb139a014c25487ad13061ed44a589bf009a0242032ca9701022e12009c031013200bc0e1801900160adc07b89710026184466787af05e2272c4e68053092e084c104826b04d215e409081a3053100c60178031005e18443d789cb139a070c2ef8053092e00bc00ec01d0269014e00c888f11d60254470403b856e03dc3aa8053002500be017800b01a60102017c0d300ca00bc15b861100761eb448789071306388c54540d3805e333c1788087856e0402032c065010e010400540c99212243c001890680cb00bc043806500c60adc01d40638032243c4838b8301b2018a060c9a10c5e04dc4e5850100922a9411483b70876060c3d34065801600bc15b89710426184401d87af08ce241c5c180ae805f00bc2b5806511de18443da87ad1296260c060809b8bbe002c15b8af1064e06bc335809a818315ac2ef833e805f091c01740ad811603d204ac2b10099021e027800a805f124c017406580160264027c2b709ee0c1c27a810105460b24166402f8132070c00c802d12121d4c019880b009900b60058019047e00d41678d3300ca0bac05e81f480330064016804f015900b6016804f005e184c3da894b00fa021a016c04f00fa031c0168019019e03340e18095017204e408d87b50f5a252c4c1899710f616dc21286db0d1204c40658520812b01f415c804f005a2e84188813e8033002c0168095009e031c0708d63003102fe669859e815323ac00188e2812b010419380d303de026a040c1830451013e040802d0016035c04a810f009d025619387e71626034c3b840818102091404a4081812a0b0c04040958926358c016807d00631284096402d801600b40458040805b043c0278031019e00b401786130f6e1dbc3d68a0513061ed44a587af018e177c05680a9011202aa018c04f005a02ec06380e1057225f43dd818d15a20062014c49709361fdc45288e100621d2c1fd80288123241c17d8079903a0992027c079026a12840274079805a02ec15c85610f760bc427b8078807b0fac01e40618c221ebc4e589cd0f5a260c3da894b114a2384435874b00c100b604880c7005a0384665831108ba0062048c493005b00b430887b51296021e06380e10152006203cc099199d00b6005804518b2007404c86110f5e272c7088f0b1476013a00ec00b059e1d5400e802c809f18443d789cb139a1eb44c187b51296268447088cb143e1f2443582c4808b02ec2b088251a6600d4225810b06ea0482016c00b059e0bac188832517ae004c257804e803b18443d789a100160bc4699803503c5002e03c801d00160ac406e401d805a002c022801d00fa00bc24b8030803b0074022c04500160aac040c1a9052901e6123802c808b00b403e81250ac2358c07d8d41038d00ee667885b152d00ce158812280630abc452402f855e0232016c00b005a024401780c900150076081800b1112158407d80bb05561eec00e8d20805f002c444802f04c6117400e874716520354659402d8062031c07f802d024e2f5a016c03100160ac406e826308ba0b9c3a38b29066200b41af861e8063124c01880330c221eb44c18c591d2a00ec2dc80e91c2100ee30887af134207fc4c78095007500ce018800b00660ac4250888e8067098c22e80d504260cc4232816101f100c60058453006600c4158889f11160da444840318ac225f407d81a700620192019c00b016a02646b1820d0562227c59e888a805b0e6403c401f876e1b2200ac7c30c25002e005801f0102035c06686190f6e1dbc3da873315be03cc03e80bf02ba027a005c081003e022c078808701e601f4005808d002a037409d811b0f6a1eb43db87b9134e252c50289c50d0e02fc023828b005a08d42478315092212543f640158102007c03e8015017e185c3d68a05005a045c05c40158016020400f807d002a003409240158c261eb4502808f011a022c03e80b9006610c42588cfd092a221c54b8927069a0f5404b86948017020400f807d002a02fc30c87ad140a00b400580b8802b020409e813b01ba070c00f808b01e2021c2ef807d011e011430a87af0f6a1ee409489cb0f16252c3438015056e140438e819905220bc406082b3070e290a09ec081003e01f404f8d630249043663c80ce8017114c0054103857225f405d81a5100a112c1bb8ef08103091c00fc081010e007c06384ef023e361a040c4930101036e138822503a9030618a85708103020462c801f09de020427d810f0c261ebc4d081ff0f6e27143d689830f6a252c01280c1118222e404484ab08c5030618b80c08103007c06d88c905ee205c22988b50b421ed43d684a71296020447c859d09de245c700815109be0e4c2dd8932810323242d087b90d0e1edc4e287b51296)) (q (ReplayFast.packedGroup 6 0x129419a81d10dde137c25f8074802b0014249800b056e25c4109800300160644004814f002200ac057877f0f9e2b9a006c005092600140018015001a09b200ac00b00060014022826c8017000c00380050356003c0c880d1013a002c0b4874b07f6005406f8c0f1c8a1c545798aa50d41005600180d10356064418b80bb001a041c4f387d115e6112c1b183d312f9003e00180050322004401580fc8017000c0038005038606ac0c8831705ee03442ef800b01be05dc05a810703be279c5b684a70faa1f5c1ec857503a21dbc34386f90e8613b41a2827700ce09247ac841e8017000c002800703560644249831705ee034408c84a51ac6041c0ef89e7071e19245b684a70f9e2ba43058575003e2fda003c00302bd001607780038006002c00780408007000c00c80dd002a033c063800509f6002c1658a2f0f5e1ed43d6878b15be252c4c18089000e0334098814d027e13bc07881330a42134c1fb867b0dda1bcc64b83cf0a9201bc1a884991495001e00180c7000a0054067801901ba28bc3d6898301121ed44a587af00160b2c27780f1023e0e6c51f8bb5103a0c6c034840b084a1b7439580170852346c3d381870d4a032c00380a5012e03b41ca40178006031c002801901ba28bc3d6898309de002c0128152802b005400c800301ba0ac40078022802b002c0028003018e006406e84ef00e228bc3d6898302a5000e00b8015000a00641088493003222246f9800b0af20074277820d00060ac444c401d98260c0c2c884ef0041005e00a80050032114c4444015802a010c00a800509de184c3d689831cca12bc0058493036900560078015004e184c3d7898f00aa1ee434387b51296001400b891711f212ac4b1802d003a00a2016ce010566063c45a401d8032227c06284bd0d05005e30987af131e015400b86130f5a260c00e84ab0f6a252c5da881d063600a200bc6130f5e12ac00c898f00aa10f43dc86870f5a28144c187b5134e001427d889711e202242668427095219dc00b842105f601fc3908ccf0a220c4401688ad005e036c07380e314621d441c88372805b00640d482b70b5a0a8a014c42109be159c3e084a904f5009e00a800509de002c24b802589e613c40f48121014202cc2c8802103a60a3412f82268043042c02c4015801e0054010806b11d50086012800b000a008400a800f0bbe006440b889f116a245c47c86130f6a252c4b18e010f721a1c00582cb02ee129403f8027071e129c18f859e804f009c25e8321017d009e3db876f094e1b9a012c015001e184c3d68983004e00643db89c5004a1ee4343876f0061009e00c88970ec22242010c1a90a5601cc2c78591017a26da00ac00f0c261ed44a58005002a23ac24189d100f6147a00ac00502aa002a007c4ef000b001400a80cf007e0014063801901ba28bc3d68983001e03c400e808f0f5e272c3da894b0f16002c1658145023e0e6c40e8a8b176a19ec0ab86ed00422dec64b805d08f61522010c005002a006406e8a2f0f5a260c00787b51296031c40e80f1003a2a2c5da815700d21b740a2867b0de60e6c08f87af0f160ac4065810d006d007618c8bc0801f001400c80dd011e005406782b1145e1ebc4e587b515be252c3d689830f6e271400e80cd018e03cc09889eb103a04fc0d780510622016c0b980a7001e03aa00ec5df0016001400a80cf091e0b3c00280c7002a033c00c80dd145e1edc3b787ad130604ec4e9886b091e1ee43438a050f6a252c3d789cb0562023c079800b127e02ac210803b011a128c24f811310ee1e7a00ac005011e005400e807d019a006406e82b10c261eb450287b51296269c3d789cb01e6002c2488027015a026c05c808d0862008424a8cfd08e6130c1c88b85012e19f2013c005011e005400e807d019a006406e82b10c261ed456f87af0f16272c21e80f301e204140a0811109a601da00ec0cd0032037415886130f5a260c3da894b15be1ebc3c589cb00160b2c06381310b6e261c4f889eb0c7e0c4433d81af00a21bb464b81430162049a00ac015001600740208019000a03741588023818e047c05b401d800a0054078808f0032037400582cb00fa031c08f82b10c2627444d687af0f6a1eb44e5878b1296260c49f8145103a2ed40ab806c802b0054002808b018e177c21e801901ba0ac430987b50f5a1edc4a58983138a1dbc49f881d053a1aa43a0801d011a037409d84b5092a012c0238092803b0054005804f013d0056005802d002500161238005006600a4019801d0132001400c800b059610f444480630c2e1f0454b87af0f6a1eb424d849d05e20bec0cc802713961e2c4a5898303d60a5c27f87230146005445a889f122e066c70084370046249c003809701da0dc2019c005003a00cc00c88890c2e1eb44c187af139601245528135000a006444486170f5e272c4e687ad13061ed44a589bf0132333c17d812b00f20182019c01d0132001400c88890c2e1ebc3d689cb1306273402484ff0066030a024c099121e241c5c1803982b62a2a019c44f199e0bec00c88890c2e1edc4e287ad13061ed44a587af139604dc21e84ff01820d8c22580a300be227c07288da806305dc435807f13a60224097401d800a00c400e80298052175a00ec01d0063002c0028493002500be11082251779005626584e4802700d41678d3305da) (q (ReplayFast.packedGroup 3 0xe2003c0030322001c277802a8017001c00584ef0049002e00181ab001e00262778007800e124c0024007800e000c04e4007800a000c0058009020e0b2c0688191001a037c003816900261d2c1fd82ad002d001e00280030322002c0048107001a037c06881df02ee129c0018005000e041c2ef84a5002a053c008802b02121d843b187cf13421e2c50f803d0a85005601a8d33010d003600180bb0036046416781088013001424980050006003406f801502d20ab4068819107f61d2c00582cb0012005e0018005000e06440a780110056005c0b684c1026e01d42528082802f000c0c8802b0022053c0028007094e) (ReplayFast.packedGroup 1 0x1400480030232021427780070006000408a4009800e000c08e4007800a091c00284930006002c0838191000e00240a780110232275c3bf894b0fa6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464130 : (runProg 6 (evenMask 217) (s2464130,get4 s2464130 0) p2464130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2075 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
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
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h32 h44 h46 h48 h51 h52 h58 h59 h61 h64 h90 h91 h100 h105 h115 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u110 := (R u46 Z2329 46)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u49 := (R u113 Z2488 113)
  have good : Claims4 f s2464130 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3922,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1034,(R u71 Z1993 71),Z2907⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4011,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1213 u96 96),(R Z2302 u61 61),Z3333⟩,⟨⟨Z579,Z4137,Z579,Z579⟩,(R u90 Z1512 90),(R (R (R Z2563 u49 49) u52 52) u58 58),Z3559⟩,⟨(R u1 Z798 1),Z1744,Z2781,Z3787⟩⟩,⟨⟨⟨Z35,Z3942,Z35,Z35⟩,(R u6 Z1073 6),(R (R Z2059 u100 100) u112 112),Z3098⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4034,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u48 (R u46 Z2341 46) 48),Z3385⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,(R Z1560 u27 27),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3632⟩,⟨(R Z866 u26 26),(R (R Z1820 u44 44) u52 52),Z2803,Z3831⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3969,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1110,(R (R Z2141 u44 44) u58 58),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z474,Z4085,Z474,Z474⟩,(R u91 Z1411 91),(R u48 Z2392 48),Z3437⟩,⟨(R u70 Z673 70),(R (R u32 Z1609 32) u64 64),Z2710,Z3689⟩,⟨(R Z947 u115 115),Z1895,Z2821,Z3874⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3991 u100 100),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R (R Z2219 u105 105) u123 123),Z3301⟩,⟨⟨Z527,Z4116,Z527,Z527⟩,(R Z1454 u61 61),(R Z2432 u112 112),Z3509⟩,⟨(R u71 Z726 71),(R u113 (R u65 Z1685 65) 113),Z2758,Z3746⟩,⟨Z987,(R u70 Z1944 70),Z2863,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3930,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,(R u71 Z2000 71),Z2911⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4015,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R Z1237 u26 26) u27 27),(R (R Z2326 u110 110) u125 125),Z3341⟩,⟨⟨Z596,Z4149,Z596,Z596⟩,Z1517,(R u113 Z2568 113),Z3602⟩,⟨(R u1 Z809 1),(R u51 Z1749 51),Z2787,Z3801⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3951,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,(R u57 Z2070 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z442 u26 26),Z4039,(R Z442 u26 26),(R Z442 u26 26)⟩,(R (R u91 (R Z1374 u89 89) 91) u123 123),(R u46 Z2346 46),Z3412⟩,⟨Z633,Z1575,Z2684,Z3645⟩,⟨(R u90 Z886 90),(R (R Z1825 u44 44) u52 52),(R u51 Z2807 51),Z3837⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,(R u7 Z1120 7),(R (R Z2167 u105 105) u122 122),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R Z495 u27 27),Z4089,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1421,Z2396,Z3446⟩,⟨(R u7 Z691 7),(R (R u32 Z1613 32) u64 64),(R (R Z2726 u49 49) u61 61),Z3707⟩,⟨Z957,Z1905,Z2835,Z3879⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3995,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,Z2253,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨Z548,Z4121,Z548,Z548⟩,(R (R Z1476 u89 89) u125 125),(R u48 Z2444 48),Z3515⟩,⟨(R u71 Z732 71),Z1704,Z2762,Z3759⟩,⟨Z999,Z1958,(R (R Z2881 u52 52) u64 64),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1055 u69 69),Z2005,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z368,Z4022,Z368,Z368⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R u48 (R u46 Z2331 46) 48),Z3372⟩,⟨⟨Z607,Z4158,Z607,Z607⟩,Z1534,(R u113 Z2574 113),Z3614⟩,⟨(R u113 (R u65 Z828 65) 113),(R u51 Z1760 51),Z2792,Z3816⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3957,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u57 Z2076 57),Z3199⟩,⟨⟨Z451,Z4045,Z451,Z451⟩,(R u32 Z1394 32),(R u48 Z2383 48),Z3422⟩,⟨(R u46 (R u6 Z648 6) 46),(R Z1584 u96 96),(R (R Z2694 u100 100) u115 115),Z3654⟩,⟨(R u51 Z902 51),Z1869,(R u51 Z2812 51),Z3860⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3977,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u7 Z1129 7),Z2181,Z3257⟩,⟨⟨Z504,(R Z4106 u100 100),Z504,Z504⟩,Z1431,Z2419,Z3491⟩,⟨(R u7 Z700 7),(R u1 Z1653 1),Z2736,Z3716⟩,⟨(R Z975 u52 52),(R u46 (R u6 Z1920 6) 46),Z2846,Z3883⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4001,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1174 32),(R Z2272 u112 112),Z3320⟩,⟨⟨(R Z553 u44 44),Z4127,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1481,(R u121 (R u113 Z2522 113) 121),Z3528⟩,⟨(R u48 (R u32 Z749 32) 48),Z1715,Z2768,Z3763⟩,⟨Z1003,(R u7 Z1968 7),Z2887,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3938,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1065 6),Z2023,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z383 1),Z4028,(R u1 Z383 1),(R u1 Z383 1)⟩,(R (R u90 Z1321 90) u122 122),(R u46 Z2336 46),Z3378⟩,⟨⟨Z616,Z4162,Z616,Z616⟩,(R u32 Z1543 32),Z2583,Z3618⟩,⟨Z845,(R (R Z1795 u100 100) u115 115),Z2797,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1100 70),(R u57 Z2083 57),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R u90 Z459 90),Z4079,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u91 (R u90 Z1404 90) 91),(R u48 Z2387 48),Z3432⟩,⟨(R u70 Z661 70),(R u32 Z1595 32),(R (R Z2698 u100 100) u115 115),Z3661⟩,⟨Z925,Z1883,(R u51 Z2817 51),Z3864⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3981,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1144 71),(R (R Z2195 u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z513,(R Z4111 u100 100),Z513,Z513⟩,(R Z1450 u61 61),Z2424,Z3500⟩,⟨Z709,(R u65 Z1673 65),Z2754,Z3722⟩,⟨Z981,(R u46 (R u6 Z1925 6) 46),(R Z2855 u115 115),Z3895⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4007,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1193,Z2276,Z3325⟩,⟨⟨Z569,Z4131,Z569,Z569⟩,Z1490,(R (R u113 Z2537 113) u115 115),Z3546⟩,⟨(R (R Z789 u96 96) u112 112),Z1736,Z2777,Z3780⟩,⟨Z1019,(R u7 Z1977 7),Z2902,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3925,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1035,(R u71 Z1994 71),Z2908⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4012,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R Z1215 u96 96),Z2317,Z3335⟩,⟨⟨Z580,Z4138,Z580,Z580⟩,(R u90 Z1513 90),(R (R (R Z2565 u49 49) u52 52) u58 58),Z3581⟩,⟨(R u1 Z800 1),Z1746,Z2782,Z3789⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3944,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1074 6),(R Z2061 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z421,(R Z4036 u100 100),Z421,Z421⟩,(R (R u91 (R Z1371 u89 89) 91) u123 123),(R u48 (R u46 Z2342 46) 48),Z3386⟩,⟨⟨(R Z627 u69 69),Z4167,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u91 Z1571 91),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3635⟩,⟨(R u90 Z873 90),(R Z1821 u44 44),Z2804,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3970,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1113 7),Z2158,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z478,Z4086,Z478,Z478⟩,(R u90 Z1415 90),Z2393,Z3439⟩,⟨(R u70 Z676 70),(R (R u32 Z1610 32) u64 64),(R (R Z2721 u49 49) u61 61),Z3690⟩,⟨Z951,(R Z1900 u69 69),(R u51 Z2823 51),Z3875⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3992 u100 100),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R (R Z2220 u105 105) u123 123),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z532,Z4118,Z532,Z532⟩,Z1457,(R Z2433 u112 112),Z3510⟩,⟨(R u71 Z727 71),Z1693,Z2759,Z3749⟩,⟨Z993,(R u70 Z1947 70),Z2869,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3931,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1048,(R u71 Z2002 71),(R u57 Z2928 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4018,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u90 Z1306 90),(R (R (R Z2327 u105 105) u110 110) u125 125),Z3351⟩,⟨⟨Z599,Z4150,Z599,Z599⟩,(R u90 Z1525 90),(R u113 Z2570 113),Z3610⟩,⟨(R Z814 u49 49),Z1751,Z2788,Z3803⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3952,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u57 Z2072 57),Z3158⟩,⟨⟨(R Z446 u26 26),Z4041,(R Z446 u26 26),(R Z446 u26 26)⟩,Z1375,(R u46 Z2348 46),Z3413⟩,⟨(R u6 Z641 6),Z1576,Z2686,Z3651⟩,⟨(R u90 Z889 90),Z1852,Z2808,Z3854⟩⟩,⟨⟨⟨Z164,Z3974,Z164,Z164⟩,(R u7 Z1122 7),(R (R (R Z2168 u105 105) u110 110) u122 122),Z3245⟩,⟨⟨(R Z498 u27 27),(R Z4102 u100 100),(R Z498 u27 27),(R Z498 u27 27)⟩,Z1428,Z2398,Z3463⟩,⟨(R u7 Z694 7),Z1640,(R u113 Z2727 113),Z3708⟩,⟨Z959,(R u6 Z1912 6),Z2836,Z3880⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3996,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z2259,Z3317⟩,⟨⟨(R Z550 u44 44),Z4122,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R Z1477 u89 89) u125 125),(R u48 (R u46 Z2450 46) 48),Z3517⟩,⟨(R u32 Z742 32),Z1705,Z2764,Z3760⟩,⟨Z1000,(R u7 Z1962 7),(R (R Z2884 u52 52) u64 64),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3935,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1057,Z2011,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z370 1),Z4023,(R u1 Z370 1),(R u1 Z370 1)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R u48 (R u46 Z2332 46) 48),Z3373⟩,⟨⟨Z609,Z4159,Z609,Z609⟩,(R u32 Z1536 32),(R u113 Z2577 113),Z3615⟩,⟨(R u65 Z830 65),(R u51 Z1763 51),Z2793,Z3817⟩⟩,⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u70 Z1095 70),(R u57 Z2078 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R u90 Z453 90),Z4046,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1395,(R u48 Z2384 48),Z3424⟩,⟨(R u6 Z650 6),(R u32 Z1589 32),(R Z2695 u115 115),Z3656⟩,⟨(R u51 Z905 51),(R Z1874 u5 5),(R u51 Z2813 51),Z3861⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3978,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),(R (R Z2191 u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u91 Z506 91),(R Z4108 u100 100),(R u91 Z506 91),(R u91 Z506 91)⟩,Z1433,Z2420,Z3495⟩,⟨(R u7 Z703 7),(R u1 Z1655 1),(R u113 Z2745 113),Z3718⟩,⟨(R Z976 u52 52),(R u6 Z1921 6),Z2847,Z3884⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4002,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1178 32),(R Z2273 u100 100),Z3321⟩,⟨⟨Z557,Z4128,Z557,Z557⟩,(R u32 Z1483 32),(R u121 (R u113 Z2523 113) 121),Z3531⟩,⟨(R u32 Z751 32),Z1716,Z2770,Z3775⟩,⟨Z1004,(R u7 Z1971 7),Z2890,(R Z3915 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1067 6),(R u48 Z2025 48),Z3095⟩,⟨⟨(R u65 Z396 65),Z4029,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u91 Z1354 91),(R u46 Z2337 46),Z3380⟩,⟨⟨Z618,Z4163,Z618,Z618⟩,(R u32 Z1544 32),Z2586,Z3619⟩,⟨Z849,Z1800,Z2800,Z3828⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3962,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1102 70),Z2086,Z3211⟩,⟨⟨(R u90 Z463 90),Z4080,(R u90 Z463 90),(R u90 Z463 90)⟩,(R u91 (R u90 Z1405 90) 91),(R u48 Z2388 48),Z3433⟩,⟨(R u70 Z664 70),(R u32 Z1598 32),Z2700,Z3663⟩,⟨(R u91 Z926 91),Z1886,(R u51 Z2818 51),Z3866⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3982,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1146 71),Z2203,Z3291⟩,⟨⟨(R u91 Z516 91),(R Z4112 u100 100),(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1451 u61 61),Z2425,Z3501⟩,⟨(R u71 Z714 71),(R u113 (R u65 Z1676 65) 113),Z2755,Z3724⟩,⟨Z982,(R u70 Z1935 70),(R Z2857 u115 115),Z3896⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4008,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R u46 Z2278 46),Z3327⟩,⟨⟨Z574,Z4133,Z574,Z574⟩,(R u32 Z1496 32),Z2541,Z3550⟩,⟨(R (R Z790 u96 96) u112 112),(R Z1741 u100 100),Z2778,Z3782⟩,⟨Z1022,(R u7 Z1978 7),Z2903,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1039,(R u71 Z1997 71),Z2909⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4013,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1234 57),(R (R (R Z2323 u105 105) u110 110) u125 125),Z3337⟩,⟨⟨Z590,Z4139,Z590,Z590⟩,(R u90 Z1514 90),(R (R Z2566 u49 49) u58 58),Z3591⟩,⟨(R u1 Z804 1),Z1747,Z2783,Z3791⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3945,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1076 6),(R (R Z2062 u100 100) u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z425,Z4037,Z425,Z425⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),(R u48 (R u46 Z2343 46) 48),Z3388⟩,⟨(R Z628 u69 69),(R u91 Z1572 91),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3641⟩,⟨(R u90 Z880 90),(R (R Z1823 u44 44) u52 52),Z2805,Z3833⟩⟩,⟨⟨⟨Z141,Z3971,Z141,Z141⟩,(R u7 Z1116 7),(R (R (R Z2164 u105 105) u110 110) u122 122),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z481,Z4087,Z481,Z481⟩,(R u90 Z1416 90),Z2394,Z3441⟩,⟨(R Z682 u110 110),(R (R u32 Z1611 32) u64 64),(R (R Z2722 u49 49) u61 61),Z3696⟩,⟨Z952,(R Z1901 u69 69),(R u51 Z2824 51),Z3876⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3993,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R (R Z2222 u105 105) u123 123),(R (R Z3314 u96 96) u112 112)⟩,⟨⟨Z533,Z4119,Z533,Z533⟩,Z1462,(R u48 (R u46 Z2437 46) 48),Z3512⟩,⟨(R u71 Z729 71),Z1696,Z2760,Z3756⟩,⟨Z995,(R u70 Z1950 70),Z2875,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1051 u69 69),(R u71 Z2003 71),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4020 u100 100),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u90 Z1307 90),(R (R Z2328 u105 105) u125 125),Z3353⟩,⟨⟨(R Z601 u5 5),Z4151,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u90 Z1526 90),(R u113 Z2571 113),Z3611⟩,⟨(R u65 Z821 65),(R u51 Z1752 51),Z2790,Z3805⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3955 u100 100),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u57 Z2074 57),(R u46 Z3178 46)⟩,⟨⟨Z448,Z4043,Z448,Z448⟩,(R u32 Z1392 32),(R u46 Z2354 46),Z3415⟩,⟨(R u46 (R u6 Z642 6) 46),(R u91 Z1578 91),Z2688,Z3652⟩,⟨Z894,Z1860,Z2809,Z3858⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3975,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u7 Z1124 7),(R (R Z2169 u110 110) u122 122),Z3246⟩,⟨⟨(R Z500 u27 27),(R Z4103 u100 100),(R Z500 u27 27),(R Z500 u27 27)⟩,Z1429,Z2399,Z3486⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R u113 Z2732 113),Z3710⟩,⟨Z963,(R u46 (R u6 Z1914 6) 46),Z2840,Z3881⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3997,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1168 32),Z2265,Z3318⟩,⟨⟨(R Z551 u44 44),Z4123,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R Z1479 u89 89) u125 125),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3519⟩,⟨(R u32 Z745 32),Z1707,Z2765,Z3761⟩,⟨Z1001,(R u7 Z1965 7),(R (R Z2885 u52 52) u64 64),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3936,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u6 Z1060 6),(R u48 Z2016 48),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z379 1),Z4025,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R u48 (R u46 Z2333 46) 48),Z3375⟩,⟨⟨Z610,Z4160,Z610,Z610⟩,(R u32 Z1537 32),Z2579,Z3616⟩,⟨(R u113 (R u65 Z834 65) 113),Z1768,Z2794,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3959,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1097 70),(R u57 Z2080 57),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z454,Z4047,Z454,Z454⟩,(R (R Z1399 u26 26) u27 27),(R u48 Z2385 48),Z3425⟩,⟨(R u46 (R u6 Z651 6) 46),(R u32 Z1590 32),(R (R Z2696 u100 100) u115 115),Z3658⟩,⟨(R u51 Z911 51),(R Z1875 u5 5),Z2814,Z3862⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3979,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1139 71),(R (R Z2193 u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u91 Z510 91),(R Z4109 u100 100),(R u91 Z510 91),(R u91 Z510 91)⟩,Z1436,Z2421,Z3496⟩,⟨(R u7 Z704 7),(R Z1661 u49 49),(R Z2750 u125 125),Z3719⟩,⟨(R Z977 u52 52),(R u46 (R u6 Z1923 6) 46),(R Z2853 u115 115),Z3885⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4005,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1181 32),(R (R Z2274 u100 100) u112 112),Z3323⟩,⟨⟨Z562,Z4129,Z562,Z562⟩,(R u32 Z1484 32),(R u121 (R u113 Z2531 113) 121),Z3534⟩,⟨(R u48 (R u32 Z755 32) 48),Z1724,Z2771,Z3776⟩,⟨Z1006,(R u7 Z1974 7),Z2896,(R Z3916 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3940,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1069 6),(R u48 Z2028 48),Z3096⟩,⟨⟨(R u65 Z399 65),Z4030,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1356 91),(R u46 Z2339 46),Z3382⟩,⟨⟨Z619,Z4164,Z619,Z619⟩,Z1549,(R Z2593 u122 122),Z3620⟩,⟨Z852,Z1806,Z2801,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3965,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1103 70),Z2117,Z3231⟩,⟨⟨(R u90 Z466 90),Z4081,(R u90 Z466 90),(R u90 Z466 90)⟩,(R u91 Z1409 91),(R u48 Z2389 48),Z3434⟩,⟨(R u70 Z667 70),(R u32 Z1601 32),Z2703,Z3665⟩,⟨(R u91 Z929 91),Z1889,(R u51 Z2819 51),Z3868⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3987,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1148 71),Z2205,Z3292⟩,⟨⟨(R u91 Z519 91),Z4113,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1452 u61 61),Z2427,Z3505⟩,⟨(R u71 Z720 71),(R u65 Z1679 65),Z2756,Z3735⟩,⟨Z984,(R u70 Z1938 70),(R Z2858 u115 115),Z3897⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4009,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1202,(R u46 Z2281 46),Z3328⟩,⟨⟨Z577,Z4135,Z577,Z577⟩,(R u32 Z1497 32),Z2560,Z3553⟩,⟨Z792,(R Z1742 u100 100),Z2779,Z3784⟩,⟨(R Z1025 u5 5),(R u71 Z1988 71),Z2905,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3929,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1041,(R u71 Z1999 71),Z2910⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4014,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1235 57),(R (R (R Z2325 u105 105) u110 110) u125 125),Z3339⟩,⟨⟨Z592,Z4148,Z592,Z592⟩,Z1516,(R (R Z2567 u52 52) u58 58),Z3598⟩,⟨(R u1 Z806 1),Z1748,Z2784,Z3792⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3946,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),(R u57 Z2067 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z434,Z4038,Z434,Z434⟩,(R (R u91 Z1373 91) u123 123),(R u48 (R u46 Z2345 46) 48),Z3390⟩,⟨(R Z630 u69 69),(R u91 Z1573 91),(R (R u51 (R Z2620 u49 49) 51) u59 59),Z3642⟩,⟨(R u90 Z882 90),(R (R Z1824 u44 44) u52 52),Z2806,Z3835⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,(R u7 Z1118 7),(R (R (R Z2166 u105 105) u110 110) u122 122),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z487,Z4088,Z487,Z487⟩,(R u90 Z1417 90),Z2395,Z3443⟩,⟨Z686,(R (R u32 Z1612 32) u64 64),(R (R Z2725 u49 49) u61 61),Z3703⟩,⟨Z956,(R Z1904 u69 69),Z2834,Z3877⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3994,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1156 71),Z2252,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z538,Z4120,Z538,Z538⟩,Z1468,(R u48 (R u46 Z2439 46) 48),Z3514⟩,⟨(R u71 Z730 71),Z1701,Z2761,Z3758⟩,⟨Z998,(R Z1952 u110 110),(R (R Z2880 u52 52) u64 64),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3933,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1053 u69 69),(R u71 Z2004 71),Z3052⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4021,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1312 90),(R u48 (R u46 Z2330 46) 48),Z3359⟩,⟨⟨(R Z602 u5 5),Z4152,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1531 u96 96),(R u113 Z2573 113),Z3613⟩,⟨(R u65 Z824 65),(R u51 Z1754 51),Z2791,Z3806⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3956 u100 100),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z2075,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u90 Z450 90),Z4044,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u32 Z1393 32),Z2382,Z3417⟩,⟨(R u6 Z647 6),(R u91 Z1579 91),Z2691,Z3653⟩,⟨Z898,Z1866,(R u51 Z2811 51),Z3859⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3976,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u7 Z1127 7),Z2170,Z3247⟩,⟨⟨(R u91 Z503 91),(R Z4104 u100 100),(R u91 Z503 91),(R u91 Z503 91)⟩,Z1430,Z2401,Z3488⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R u113 Z2733 113),Z3712⟩,⟨(R Z973 u52 52),(R u6 Z1915 6),Z2841,Z3882⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3998,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1172 32),(R (R Z2271 u100 100) u112 112),Z3319⟩,⟨⟨(R Z552 u44 44),Z4125,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R Z1480 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3524⟩,⟨(R u48 Z746 48),Z1710,Z2766,Z3762⟩,⟨Z1002,(R u7 Z1967 7),Z2886,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3937,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u6 Z1063 6),(R u48 Z2019 48),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z382 1),Z4027,(R u1 Z382 1),(R u1 Z382 1)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R u46 Z2335 46),Z3376⟩,⟨⟨Z613,Z4161,Z613,Z613⟩,(R u32 Z1538 32),Z2580,Z3617⟩,⟨(R u113 (R u65 Z837 65) 113),Z1783,Z2796,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3960,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1099 70),(R u57 Z2081 57),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R u90 Z457 90),(R Z4078 u100 100),(R u90 Z457 90),(R u90 Z457 90)⟩,(R u91 (R u90 Z1403 90) 91),(R u48 Z2386 48),Z3427⟩,⟨(R u46 (R u6 Z653 6) 46),(R u32 Z1592 32),(R (R Z2697 u100 100) u115 115),Z3660⟩,⟨(R Z919 u27 27),Z1880,Z2815,Z3863⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3980,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1142 71),(R (R Z2194 u44 44) u59 59),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u91 Z512 91),(R Z4110 u100 100),(R u91 Z512 91),(R u91 Z512 91)⟩,Z1445,Z2422,Z3498⟩,⟨(R u7 Z706 7),(R u65 Z1670 65),Z2753,Z3721⟩,⟨Z980,(R u6 Z1924 6),(R Z2854 u115 115),Z3886⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4006,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1186,(R (R Z2275 u100 100) u112 112),Z3324⟩,⟨⟨Z563,Z4130,Z563,Z563⟩,(R u32 Z1485 32),(R u121 (R u113 Z2532 113) 121),Z3545⟩,⟨(R u48 (R u32 Z758 32) 48),Z1727,Z2776,Z3778⟩,⟨Z1013,(R u7 Z1976 7),Z2900,Z3917⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3941,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),Z2034,Z3097⟩,⟨⟨(R u65 Z405 65),Z4031,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u91 Z1365 91),(R u48 (R u46 Z2340 46) 48),Z3384⟩,⟨⟨Z622,Z4165,Z622,Z622⟩,Z1550,(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3625⟩,⟨Z858,Z1812,Z2802,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1105,(R u46 Z2122 46),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z469,Z4083,Z469,Z469⟩,(R u91 Z1410 91),(R u48 Z2390 48),Z3436⟩,⟨(R u70 Z670 70),(R u32 Z1608 32),Z2704,Z3670⟩,⟨(R u91 Z935 91),Z1892,Z2820,Z3873⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3988,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R (R Z2217 u105 105) u123 123),Z3295⟩,⟨⟨Z522,Z4114,Z522,Z522⟩,(R Z1453 u61 61),(R Z2430 u112 112),Z3506⟩,⟨(R u71 Z723 71),(R u113 (R u65 Z1682 65) 113),Z2757,Z3742⟩,⟨Z986,(R u70 Z1941 70),Z2859,Z3898⟩⟩,⟨⟨⟨Z315,Z4010,Z315,Z315⟩,(R Z1210 u96 96),(R u46 Z2285 46),Z3331⟩,⟨⟨Z578,Z4136,Z578,Z578⟩,(R Z1506 u26 26),(R (R (R Z2562 u49 49) u52 52) u58 58),Z3557⟩,⟨(R u1 Z795 1),(R Z1743 u100 100),Z2780,Z3786⟩,⟨Z1032,(R u71 Z1991 71),Z2906,Z3921⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464130 ok2464130)
