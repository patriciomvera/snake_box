import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s2445020 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3457381) (lf 155655) (lf 155655)) (lf 8412526037914533249156) (lf 55531042086981) (lf 130307497681093)) (node (node (lf 927837191354318982) (lf 15301910628) (lf 927837191354318982) (lf 927837191354318982)) (lf 91277957943850287122169894) (lf 5302214727) (lf 139104127639757)) (node (node (lf 10330428900450345598996) (lf 17046683665) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3825541145) (lf 136903762026649) (lf 16980476124)) (node (node (lf 10805829783) (lf 17046683720) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 6510338139) (lf 3178789))) (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 44535120453701) (lf 827465)) (node (node (lf 82814444134824463330082835) (lf 12080021511) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879686313) (lf 1712209) (lf 8523735087)) (node (node (lf 50031738707987) (lf 102265856147496) (lf 50031738707987) (lf 50031738707987)) (lf 136901614182553) (lf 121510733373595) (lf 140204243271870)) (node (node (lf 123705863954585) (lf 136354475212896) (lf 123705863954585) (lf 123705863954585)) (lf 8523341871) (lf 140202833862815) (lf 3408183))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (lf 102816082649251) (lf 129207314800843) (lf 13355938164705535475786)) (node (node (lf 46732801155093) (lf 15704580202) (lf 46732801155093) (lf 46732801155093)) (lf 12148170899) (lf 6107586627) (lf 130857723101360)) (node (node (lf 2214830107) (lf 123157382692916) (lf 2214830107) (lf 2214830107)) (lf 103916399648939) (lf 53332555767885) (lf 3547567)) (node (lf 6644129827) (lf 106115691389105) (lf 123710025179297) (lf 3162443))) (node (node (node (lf 385041) (lf 11275378728) (lf 385041) (lf 385041)) (lf 12684992683) (lf 14027432139) (lf 1941613)) (node (node (lf 7822230220957683957892) (lf 1573009) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846777897163571348) (lf 119311307415701) (lf 2039929)) (node (node (lf 12684861589) (lf 1572936) (lf 12684861589) (lf 12684861589)) (lf 68723570860061) (lf 139103053766861) (lf 3227925)) (node (lf 55528894308389) (lf 6644342851) (lf 811075) (lf 3490135)))) (node (node (node (node (lf 548883) (lf 3211625) (lf 548883) (lf 548883)) (lf 2751782947) (lf 125908377182403) (lf 129757741858980)) (node (node (lf 1187977) (lf 16644087928) (lf 1187977) (lf 1187977)) (lf 11745452199) (lf 7449731143) (lf 15906676909)) (node (node (lf 119307817394325) (lf 102264782405656) (lf 119307817394325) (lf 119307817394325)) (lf 66524279119913) (lf 136354006204568) (lf 139104060407996)) (node (node (lf 12819095707) (lf 128657088397396) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 6510338079) (lf 3244331))) (node (node (node (lf 565253) (lf 3408249) (lf 565253) (lf 565253)) (lf 1400875) (lf 58829174300739) (lf 598057)) (node (node (lf 10403111059) (lf 1572871) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 14027448525) (lf 17114718415)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 1116994424494424216) (lf 999920078253801626) (lf 3162371)) (node (node (lf 123708011454621) (lf 136354743648356) (lf 123708011454621) (lf 123708011454621)) (lf 106115691405471) (lf 1008928926708908190) (lf 3359035))) (node (node (node (lf 684626317392527492) (lf 3408255) (lf 684626317392527492) (lf 684626317392527492)) (lf 837765199746654370) (lf 1053962173398212802) (lf 131407546245291)) (node (node (lf 99516071190675) (lf 16912539772) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 14295916691) (lf 811059)) (node (node (lf 2214830101) (lf 138550545711156) (lf 2214830101) (lf 2214830101)) (lf 105015911211163) (lf 68725987057693) (lf 3195149)) (node (lf 15235063971) (lf 106115557171361) (lf 1013431976714764496) (lf 3457357))) (node (node (node (lf 647199) (lf 12483338298) (lf 647199) (lf 647199)) (lf 15906250925) (lf 14027432133) (lf 68726792478797)) (node (node (lf 1677910035) (lf 14228267092) (lf 1677910035) (lf 1677910035)) (lf 4228325399) (lf 972894631594852500) (lf 16712122552)) (node (node (lf 1302559) (lf 15302393956) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 123709890928797) (lf 3408153)) (node (lf 88255274414894044227608580) (lf 13356277955) (lf 15772459235) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3195245) (lf 1597573) (lf 1597573)) (lf 385063) (lf 1630279) (lf 909383)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (lf 16040452263) (lf 14966989007) (lf 139104127590573)) (node (node (lf 6789122479188201341064) (lf 119856968712216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 51133398278171) (lf 210015244632126)) (node (node (lf 14966841503) (lf 123159932829786) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 8523604059) (lf 3440943))) (node (node (node (lf 1613957) (lf 3506553) (lf 1613957) (lf 1613957)) (lf 58827831861283) (lf 12175328513094859710530) (lf 8120770601)) (node (node (lf 14161240211) (lf 14227767303) (lf 14161240211) (lf 14161240211)) (lf 3557187603) (lf 1728595) (lf 1144045712696787118)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 33539064487963) (lf 53332555817045) (lf 3227907)) (node (node (lf 8265006124671624773776) (lf 138554169589866) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866543) (lf 1843297) (lf 3277117))) (node (node (node (lf 9887797121271134814212) (lf 57349) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3020251173) (lf 7315497035) (lf 131407411962027)) (node (node (lf 117110136283283) (lf 10201735192) (lf 117110136283283) (lf 117110136283283)) (lf 11363464596172608782356) (lf 51132995624981) (lf 2023635)) (node (node (lf 6241624093) (lf 116560715481146) (lf 6241624093) (lf 6241624093)) (lf 855787295844155546) (lf 105181121531399715726917660) (lf 3326221)) (node (lf 8338730055520019054755) (lf 869299194305118384) (lf 1013431976446263456) (lf 3391829))) (node (node (node (lf 1433745) (lf 1089608) (lf 1433745) (lf 1433745)) (lf 8707709976289488486564) (lf 15906480325) (lf 13429720636300764741676)) (node (node (lf 253975) (lf 15033573472) (lf 253975) (lf 253975)) (lf 1396149973103820822) (lf 6375923735) (lf 2072701)) (node (node (lf 6375612447) (lf 17047224446) (lf 6375612447) (lf 6375612447)) (lf 103916399665325) (lf 139103053717661) (lf 3195163)) (node (lf 125905692565667) (lf 15235375299) (lf 15772442787) (lf 3318163)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 581699) (lf 6644359207)) (node (node (lf 5570207763) (lf 10200743943) (lf 5570207763) (lf 5570207763)) (lf 11879702701) (lf 14966972615) (lf 7449960495)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614280857) (lf 12765561280206010400794) (lf 140204310388959)) (node (node (lf 10625473221738958618640) (lf 138553095848026) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4228341791) (lf 123710025195727) (lf 3473717))) (node (node (node (lf 319495) (lf 3391869) (lf 319495) (lf 319495)) (lf 129204361732267) (lf 129206375243971) (lf 59930565173323)) (node (node (lf 46730922074131) (lf 15033491552) (lf 46730922074131) (lf 46730922074131)) (lf 3959840803) (lf 5704933395) (lf 15906513073)) (node (node (lf 837756402579759250) (lf 12886376500) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584825526706189451290) (lf 51133398294605) (lf 3416479)) (node (node (lf 2885984291) (lf 139654889193596) (lf 2885984291) (lf 2885984291)) (lf 1144019871287689374) (lf 1585320401323032608) (lf 3547567))) (node (node (node (lf 1679517) (lf 1089553) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 6241755205) (lf 1071986469458690218)) (node (node (lf 117110136348821) (lf 12080783412) (lf 117110136348821) (lf 117110136348821)) (lf 101716973740197) (lf 1531270608053633044) (lf 1728691)) (node (node (lf 14832345243) (lf 128655343566906) (lf 14832345243) (lf 14832345243)) (lf 33539064504365) (lf 123709890977949) (lf 3260687)) (node (lf 29140078338083) (lf 869298094524989600) (lf 7181475939) (lf 3359063))) (node (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 7449468971) (lf 5436465227) (lf 15906726061)) (node (node (lf 86871620378758) (lf 16643981329) (lf 86871620378758) (lf 86871620378758)) (lf 1515577) (lf 188022797156374) (lf 208915598639164)) (node (node (lf 4228112407) (lf 15301640264) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 9298167940976811278492) (lf 3211553)) (node (lf 125906229469349) (lf 46734143692867) (lf 59930162520101) (lf 3490145))))) (node (node (node (node (node (lf 286727) (lf 3408231) (lf 286727) (lf 286727)) (lf 8412526040113556504708) (lf 97926681079912863791333380) (lf 125909316706469)) (node (node (lf 139273) (lf 15704342533) (lf 139273) (lf 139273)) (lf 11879702699) (lf 6375989323) (lf 139104127639725)) (node (node (lf 10330428896601853558792) (lf 17046839422) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 8120639529) (lf 136904298930329) (lf 16980476092)) (node (node (lf 12819112095) (lf 119860995244116) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 69825498701915) (lf 3227941))) (node (node (node (lf 73733) (lf 3539315) (lf 73733) (lf 73733)) (lf 828755251310133384) (lf 40136939708425) (lf 827433)) (node (node (lf 10134659219) (lf 12080701492) (lf 10134659219) (lf 10134659219)) (lf 12953460909) (lf 53331750412361) (lf 17114718443)) (node (node (lf 10404224882845128286226) (lf 12886278184) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 864792845361676440) (lf 122610245001371) (lf 140204243140798)) (node (node (lf 123708011454623) (lf 138553498501216) (lf 123708011454623) (lf 123708011454623)) (lf 8523341855) (lf 140202699612367) (lf 3424567))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (lf 129204361715875) (lf 129207314768067) (lf 13355938164705535475754)) (node (node (lf 46732801187861) (lf 16643981319) (lf 46732801187861) (lf 46732801187861)) (lf 12550824099) (lf 6107586579) (lf 15973613744)) (node (node (lf 1946378261) (lf 125356405981236) (lf 1946378261) (lf 1946378261)) (lf 103916399583387) (lf 68725987057749) (lf 3383707)) (node (lf 87650737709102135901454371) (lf 106115691389089) (lf 123709890961617) (lf 3195211))) (node (node (node (lf 253959) (lf 12080021509) (lf 253959) (lf 253959)) (lf 15906218155) (lf 13758980293) (lf 68726792478821)) (node (node (lf 7822230220957885309060) (lf 589841) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 828761849185206420) (lf 121510330671253) (lf 25233924152)) (node (node (lf 14832345237) (lf 14228652116) (lf 14832345237) (lf 14832345237)) (lf 68723570810925) (lf 139103053766813) (lf 3277077)) (node (lf 55528894341157) (lf 5033746499) (lf 811043) (lf 3539287)))) (node (node (node (node (lf 9518817198302440767492) (lf 3228009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3154452519) (lf 125908377247941) (lf 125909249589412)) (node (node (lf 1319057) (lf 16912449541) (lf 1319057) (lf 1319057)) (lf 12819226795) (lf 7449862223) (lf 16980484301)) (node (node (lf 101715094446217) (lf 12886147096) (lf 101715094446217) (lf 101715094446217)) (lf 66524279119897) (lf 136354476007576) (lf 2089087)) (node (node (lf 14966579355) (lf 136353669906516) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 69825498701903) (lf 3260715))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (lf 58827831877675) (lf 58829979639883) (lf 8121000009)) (node (node (lf 12013723795) (lf 1572999) (lf 12013723795) (lf 12013723795)) (lf 434227) (lf 15101206735) (lf 17114718383)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 1116998273120665752) (lf 990912328639266970) (lf 3187075)) (node (node (lf 123708011454617) (lf 138553766936676) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117051) (lf 1144037465621479582) (lf 3391803))) (node (node (node (lf 756683911430455428) (lf 3441023) (lf 756683911430455428) (lf 756683911430455428)) (lf 1053937981860438178) (lf 1679437) (lf 130307900334251)) (node (node (lf 117108257235091) (lf 17046683655) (lf 117108257235091) (lf 117108257235091)) (lf 33538661834773) (lf 14698569923) (lf 679987)) (node (node (lf 4093911069) (lf 139650057355316) (lf 4093911069) (lf 4093911069)) (lf 102816351084699) (lf 68725718556749) (lf 3244301)) (node (lf 11476983971) (lf 106115557105825) (lf 8302034753247350751392) (lf 3211601))) (node (node (node (lf 647215) (lf 1572869) (lf 647215) (lf 647215)) (lf 12684992677) (lf 14832771277) (lf 68726792478765)) (node (node (lf 2080579607) (lf 14630469649) (lf 2080579607) (lf 2080579607)) (lf 3825524759) (lf 990909030104334484) (lf 136905708208312)) (node (node (lf 2214846491) (lf 15705047146) (lf 2214846491) (lf 2214846491)) (lf 106115557187757) (lf 139103322218701) (lf 3424537)) (node (lf 99517145063587) (lf 13624713411) (lf 15369789635) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (lf 96218610196643) (lf 4899528771) (lf 581671)) (node (node (lf 1543675923) (lf 139271) (lf 1543675923) (lf 1543675923)) (lf 16040583343) (lf 16040730831) (lf 9298226494919463764140)) (node (node (lf 7969714099905612644488) (lf 123155503644696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184565) (lf 52232909905947) (lf 210015244501054)) (node (node (lf 8191210140627843104918) (lf 125358956118106) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 69825364451407) (lf 3375413))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 10994520702001000833058) (lf 120410416455883) (lf 1621361843262521384)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 483379) (lf 696403) (lf 16040960209)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 32439015923739) (lf 53332555817037) (lf 3260675)) (node (node (lf 8265006124671490523280) (lf 139653681234026) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866527) (lf 1585320401457348688) (lf 3309885))) (node (node (node (lf 1286289) (lf 1105925) (lf 1286289) (lf 1286289)) (lf 7315234859) (lf 5436448837) (lf 131407411765419)) (node (node (lf 99516339658901) (lf 11274616849) (lf 99516339658901) (lf 99516339658901)) (lf 11363446580124630417428) (lf 51132995510293) (lf 2023603)) (node (node (lf 10805813403) (lf 119859250413626) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 123709890978005) (lf 3162383)) (node (lf 1351717) (lf 869299194305118368) (lf 1013430876934635680) (lf 3424597))) (node (node (node (lf 1695889) (lf 14227767301) (lf 1695889) (lf 1695889)) (lf 1433647) (lf 15906611405) (lf 15906726117)) (node (node (lf 87421443301523) (lf 15301640209) (lf 87421443301523) (lf 87421443301523)) (lf 1396146674166186006) (lf 188022797254726) (lf 68726792364093)) (node (node (lf 2080595991) (lf 14227767368) (lf 2080595991) (lf 2080595991)) (lf 103916399665309) (lf 9298167940976811344076) (lf 3244315)) (node (lf 125906229436579) (lf 8338874188302428700867) (lf 1053967672365564066) (lf 3375457)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 101716705222821) (lf 647239) (lf 7449665575)) (node (node (lf 1812127763) (lf 10201653272) (lf 1812127763) (lf 1812127763)) (lf 11879702697) (lf 16040714439) (lf 69826438324303)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 106115288604825) (lf 12765570287405265141786) (lf 140204310388927)) (node (node (lf 10625756950164884652048) (lf 139652607492186) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 8523341883) (lf 140202833862875) (lf 3506485))) (node (node (node (lf 581639) (lf 3416479) (lf 581639) (lf 581639)) (lf 102815948431523) (lf 129207314784459) (lf 59930565173291)) (node (node (lf 46732801122323) (lf 15301640199) (lf 46732801122323) (lf 46732801122323)) (lf 3959840787) (lf 745555) (lf 15973843152)) (node (node (lf 981871590655615122) (lf 12080185396) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584834533905444192282) (lf 68725718605909) (lf 3449251)) (node (lf 6644080675) (lf 1144019871287591070) (lf 123710025212121) (lf 3178821))) (node (node (node (lf 1679533) (lf 10200743941) (lf 1679533) (lf 1679533)) (lf 90673421238059478307651620) (lf 7315497029) (lf 1071986469458493610)) (node (node (lf 6641530511650192507012) (lf 12482723857) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103916265447573) (lf 1531274456545656852) (lf 135255098540210)) (node (node (lf 10805813397) (lf 136351925076026) (lf 10805813397) (lf 10805813397)) (lf 33539064504349) (lf 121510733455565) (lf 3326223)) (node (lf 55528894275619) (lf 1597507) (lf 6778806339) (lf 3408215))) (node (node (node (lf 1433759) (lf 15033171973) (lf 1433759) (lf 1433759)) (lf 4228243495) (lf 5436465223) (lf 139104127639781)) (node (node (lf 86871553228934) (lf 16644186232) (lf 86871553228934) (lf 86871553228934)) (lf 3825639465) (lf 1540282755110715414) (lf 1711436585126035516)) (node (node (lf 6375596055) (lf 15704342600) (lf 6375596055) (lf 6375596055)) (lf 106115557138605) (lf 9298154428528259072156) (lf 3277089)) (node (lf 125906229502117) (lf 55531042021443) (lf 7315693605) (lf 3514795))))) (node (node (node (node (node (lf 548871) (lf 3424615) (lf 548871) (lf 548871)) (lf 1368103) (lf 117111747289283) (lf 130307497435301)) (node (node (lf 270353) (lf 15704563818) (lf 270353) (lf 270353)) (lf 12819243183) (lf 7449731147) (lf 16980484325)) (node (node (lf 10330428900450345598984) (lf 92369177608216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 8120639513) (lf 136354476007636) (lf 16980345020)) (node (node (lf 14966595743) (lf 123159530176596) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 6510338127) (lf 3309861))) (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (lf 828759099802173576) (lf 1663051) (lf 991305)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 12953460905) (lf 53331750395977) (lf 16040943823)) (node (node (lf 10404368998033204142098) (lf 11274879016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116998273120764072) (lf 999920078253867210) (lf 140203706269886)) (node (node (lf 106113677893785) (lf 139653010145376) (lf 106113677893785) (lf 106113677893785)) (lf 11732696719070832476190) (lf 140202699612319) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 3359103) (lf 40134926082057) (lf 40134926082057)) (lf 129205167055019) (lf 981897982156300482) (lf 13355938164155175485482)) (node (node (lf 83417800140907063963435012) (lf 16644104312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550824083) (lf 14698586323) (lf 15839396016)) (node (node (lf 4093878299) (lf 128654940913716) (lf 4093878299) (lf 4093878299)) (lf 105015911276715) (lf 53332555767837) (lf 3178761)) (node (lf 11208532131) (lf 106115691323553) (lf 123709890896033) (lf 3244363))) (node (node (node (lf 647175) (lf 12080685108) (lf 647175) (lf 647175)) (lf 11879686309) (lf 14832738507) (lf 59930565189709)) (node (node (lf 1237015) (lf 1187912) (lf 1237015) (lf 1237015)) (lf 846776247694688404) (lf 990910679573217476) (lf 136905775325369)) (node (node (lf 14832607389) (lf 14631305306) (lf 14832607389) (lf 14832607389)) (lf 68723570810909) (lf 123709890928845) (lf 3326229)) (node (lf 88253503491431971867082756) (lf 6644359235) (lf 7181459523) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (lf 335911) (lf 954875284410613892) (lf 1062975421309026468)) (node (node (lf 1450129) (lf 16912523388) (lf 1450129) (lf 1450129)) (lf 16040452267) (lf 14027448523) (lf 16980484269)) (node (node (lf 119307280490633) (lf 10201137176) (lf 119307280490633) (lf 119307280490633)) (lf 66524279021593) (lf 1794139) (lf 69826438225983)) (node (node (lf 12819095703) (lf 138552693194836) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 69825498701855) (lf 3309867))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (lf 58827026554915) (lf 58829979607107) (lf 8120999977)) (node (node (lf 14161207443) (lf 589831) (lf 14161207443) (lf 14161207443)) (lf 3959857203) (lf 15101206733) (lf 140203773485263)) (node (node (lf 120407060603027) (lf 125355600674856) (lf 120407060603027) (lf 120407060603027)) (lf 1531963) (lf 999919527894007962) (lf 3195139)) (node (node (lf 7084274890716363292816) (lf 139653278580836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 1144037465621381278) (lf 3440955))) (node (node (node (lf 237585) (lf 3506559) (lf 237585) (lf 237585)) (lf 1053944579064430763) (lf 5436448843) (lf 130307900137643)) (node (node (lf 99516339626131) (lf 17046757502) (lf 99516339626131) (lf 99516339626131)) (lf 33538930286613) (lf 14698569875) (lf 203416228479026)) (node (node (lf 4093878293) (lf 12886425658) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 68725718556701) (lf 3260685)) (node (lf 12013887651) (lf 106115288670369) (lf 1013431976714764448) (lf 3342673))) (node (node (node (lf 9961593105864873607174) (lf 1572997) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906218149) (lf 15906513101) (lf 68726792429645)) (node (node (lf 204823) (lf 14630920282) (lf 204823) (lf 204823)) (lf 4228276247) (lf 990910679573102740) (lf 136905708208312)) (node (node (lf 2214846487) (lf 16644571256) (lf 2214846487) (lf 2214846487)) (lf 106115557187741) (lf 139103322218653) (lf 3490073)) (node (lf 125905424130211) (lf 15235326147) (lf 15369789603) (lf 3277149)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 95668787273862) (lf 5302198343) (lf 7449894983)) (node (node (lf 1812111379) (lf 1105937) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 14966972619) (lf 1957999)) (node (node (lf 7969822186296669536392) (lf 125354526933016) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101716973658265) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 128657491050586) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 8523604047) (lf 3391797))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 129206509478091) (lf 1925227)) (node (node (lf 1220629) (lf 14630469639) (lf 1220629) (lf 1220629)) (lf 417827) (lf 6107603027) (lf 16040960177)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 68725987057755) (lf 3326211)) (node (node (lf 1335331) (lf 138555109113976) (lf 1335331) (lf 1335331)) (lf 864796144299262110) (lf 1585320401457348640) (lf 3162431))) (node (node (node (lf 1679505) (lf 1089543) (lf 1679505) (lf 1679505)) (lf 4094009381) (lf 6241787981) (lf 129207851638955)) (node (node (lf 117108525703317) (lf 11275477032) (lf 117108525703317) (lf 117108525703317)) (lf 11363464594523139899412) (lf 1531274456545771588) (lf 1859795)) (node (node (lf 10537361557) (lf 123157785346106) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 123709890977997) (lf 3211535)) (node (lf 29139809902627) (lf 869299194305052832) (lf 1859683) (lf 3473749))) (node (node (node (lf 1302663) (lf 14228168788) (lf 1302663) (lf 1302663)) (lf 3154468903) (lf 8707854109071898132676) (lf 16980484331)) (node (node (lf 711652314142883974) (lf 15302008932) (lf 711652314142883974) (lf 711652314142883974)) (lf 1396149973103722518) (lf 188022797254678) (lf 208915598770268)) (node (node (lf 4228112411) (lf 14630469704) (lf 4228112411) (lf 4228112411)) (lf 139100906021045) (lf 8265136760400524181660) (lf 3277083)) (node (lf 99517413531813) (lf 1613893) (lf 1876069) (lf 3408225)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 97318121808009) (lf 13356253318) (lf 1612349146315407398)) (node (node (lf 3422740499) (lf 11274616839) (lf 3422740499) (lf 3422740499)) (lf 12953460911) (lf 16040845519) (lf 69826438324271)) (node (node (lf 50031738724379) (lf 139648178307096) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184553) (lf 122610379350219) (lf 140203773386943)) (node (node (lf 106113677910173) (lf 125359358771296) (lf 106113677910173) (lf 106113677910173)) (lf 69823216705583) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 1122439) (lf 3441021) (lf 1122439) (lf 1122439)) (lf 129204227498147) (lf 120410416439491) (lf 61030076801099)) (node (node (lf 29139004497941) (lf 15301927012) (lf 29139004497941) (lf 29139004497941)) (lf 12550840499) (lf 680003) (lf 15973843120)) (node (node (lf 981886983952629915) (lf 116560312827956) (lf 981886983952629915) (lf 981886983952629915)) (lf 105016045559979) (lf 68725718605901) (lf 3482023)) (node (lf 2886000675) (lf 1144019321196232862) (lf 123710025212113) (lf 3195205))) (node (node (node (lf 918828892453732484) (lf 10201636888) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686315) (lf 7315628109) (lf 1062978719843958954)) (node (node (lf 7822122132367603810436) (lf 12483436602) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103915996881045) (lf 121510599237829) (lf 17114800375)) (node (node (lf 12684894365) (lf 138550948364346) (lf 12684894365) (lf 12684894365)) (lf 68723570860085) (lf 139103053766869) (lf 3490067)) (node (lf 29140078370853) (lf 4765294659) (lf 6778806307) (lf 3424599))) (node (node (node (lf 1695903) (lf 15033475168) (lf 1695903) (lf 1695903)) (lf 7449468967) (lf 6376005711) (lf 130307900350669)) (node (node (lf 1253401) (lf 16912449553) (lf 1253401) (lf 1253401)) (lf 3825639449) (lf 136904298930389) (lf 1711436585126035516)) (node (node (lf 6375858207) (lf 16643981384) (lf 6375858207) (lf 6375858207)) (lf 106115557138589) (lf 9298167940976408625308) (lf 3457315)) (node (lf 6641602578041397330052) (lf 46734412161093) (lf 59930162274341) (lf 3375461))))) (node (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 25841275035683) (lf 125907840311491) (lf 129757741859012)) (node (node (lf 663569) (lf 16643981317) (lf 663569) (lf 663569)) (lf 16040468655) (lf 6375989319) (lf 15906676941)) (node (node (lf 88520954912905) (lf 98966247473176) (lf 88520954912905) (lf 88520954912905)) (lf 31339638497305) (lf 123159866671256) (lf 139104060407996)) (node (node (lf 10671579287) (lf 125358553464916) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 8523620447) (lf 3162411))) (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (lf 828759099802157192) (lf 58829979623499) (lf 991273)) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (lf 7084346957107568115856) (lf 12396576851988690042896) (lf 16040943791)) (node (node (lf 102815008792731) (lf 116559507521576) (lf 102815008792731) (lf 102815008792731)) (lf 1116998273120764056) (lf 999920078253867162) (lf 1148553160883421374)) (node (node (lf 123705863938201) (lf 128658162139236) (lf 123705863938201) (lf 123705863938201)) (lf 106115691405487) (lf 1144037465621479630) (lf 3522871))) (node (node (node (lf 79791760605864921497911300) (lf 3383707) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 129205167022243) (lf 1053955576194228418) (lf 131407546245323)) (node (node (lf 83418980732527781374738436) (lf 16912449543) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 837768498751226002) (lf 14295916739) (lf 811091)) (node (node (lf 6241361947) (lf 136351522422836) (lf 6241361947) (lf 6241361947)) (lf 105015911276699) (lf 68725987057741) (lf 3178765)) (node (lf 11476967587) (lf 106115557171377) (lf 123709622460577) (lf 3342667))) (node (node (node (lf 385055) (lf 12482723845) (lf 385055) (lf 385055)) (lf 12685025453) (lf 15906480331) (lf 59930565189677)) (node (node (lf 1677910035) (lf 14227767313) (lf 1677910035) (lf 1677910035)) (lf 846777897163456660) (lf 990910679573217428) (lf 16712122584)) (node (node (lf 8117414157133615939732) (lf 15033958496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11658617006051033448476) (lf 139103322218709) (lf 3375385)) (node (lf 88255274378863047984037892) (lf 6644392003) (lf 7181459491) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (lf 319523) (lf 1026932878448541828) (lf 129757741613220)) (node (node (lf 1712273) (lf 17046683653) (lf 1712273) (lf 1712273)) (lf 12819226791) (lf 14027448519) (lf 139104127590605)) (node (node (lf 119309428007061) (lf 116558433779736) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703145) (lf 52233044189211) (lf 210015244632158)) (node (node (lf 14966579351) (lf 139652204838996) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 6376087631) (lf 3457325))) (node (node (node (lf 1351813) (lf 3473785) (lf 1351813) (lf 1351813)) (lf 58827831894059) (lf 12175256455500821782594) (lf 6778593321)) (node (node (lf 12013756563) (lf 1105992) (lf 12013756563) (lf 12013756563)) (lf 3557187619) (lf 1008921229322190992) (lf 140203773485231)) (node (node (lf 120409073885339) (lf 128654135607336) (lf 120409073885339) (lf 120409073885339)) (lf 34638710399003) (lf 1810525) (lf 3219847)) (node (node (lf 8264866511433774596240) (lf 136355146301546) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 1144036915530023070) (lf 3522875))) (node (node (node (lf 368657) (lf 3539327) (lf 368657) (lf 368657)) (lf 1417261) (lf 5167996997) (lf 131407411962059)) (node (node (lf 117108525670547) (lf 10200743953) (lf 117108525670547) (lf 117108525670547)) (lf 11363464596172608782372) (lf 1744981) (lf 2023651)) (node (node (lf 6241361941) (lf 12482838586) (lf 6241361941) (lf 6241361941)) (lf 855787295844221082) (lf 105180088500219139439820828) (lf 3293453)) (node (lf 15235113123) (lf 7121298999747529801888) (lf 1013431976714698912) (lf 3375445))) (node (node (node (lf 1302673) (lf 589829) (lf 1302673) (lf 1302673)) (lf 15906349229) (lf 14832738501) (lf 68726792429613)) (node (node (lf 188435) (lf 15033171985) (lf 188435) (lf 188435)) (lf 1396149973103820838) (lf 5570617367) (lf 16711876792)) (node (node (lf 4228128799) (lf 16913006716) (lf 4228128799) (lf 4228128799)) (lf 139101174472891) (lf 139103053717709) (lf 3162395)) (node (lf 99517413499043) (lf 14161633475) (lf 15772442819) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (lf 95668720124038) (lf 598087) (lf 7449894951)) (node (node (lf 3422724115) (lf 1187975) (lf 3422724115) (lf 3422724115)) (lf 26941189365801) (lf 16040714443) (lf 8523735147)) (node (node (lf 7969822190145161576584) (lf 128653061865496) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614280873) (lf 12765570287955625000986) (lf 1720444884026638398)) (node (node (lf 53328528793625) (lf 136354072559706) (lf 53328528793625) (lf 53328528793625)) (lf 4228341807) (lf 8523603999) (lf 3424565))) (node (node (node (lf 188423) (lf 3375485) (lf 188423) (lf 188423)) (lf 102816082665643) (lf 120410282221763) (lf 61030211084363)) (node (node (lf 29138736029715) (lf 15033171975) (lf 29138736029715) (lf 29138736029715)) (lf 417811) (lf 5704933443) (lf 16040730801)) (node (node (lf 120409073868947) (lf 102266661453876) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 53332555816989) (lf 3350935)) (node (node (lf 2617548835) (lf 139654620758136) (lf 2617548835) (lf 2617548835)) (lf 1144019871287689390) (lf 1585320401457250336) (lf 3350935))) (node (node (node (lf 1417373) (lf 1187845) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 7315529805) (lf 1071986469458690250)) (node (node (lf 117110136316053) (lf 12080021521) (lf 117110136316053) (lf 117110136316053)) (lf 11363464596172608667668) (lf 1531274456545771540) (lf 1859763)) (node (node (lf 12684861595) (lf 125356808634426) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 139103322218715) (lf 3244303)) (node (lf 55528088969251) (lf 869299194036617376) (lf 827491) (lf 3490133))) (node (node (node (lf 1433735) (lf 14630469637) (lf 1433735) (lf 1433735)) (lf 4228243499) (lf 1695823) (lf 15906726093)) (node (node (lf 83573018345606) (lf 15704342545) (lf 83573018345606) (lf 83573018345606)) (lf 1396149972701069334) (lf 188021991850006) (lf 208915598770236)) (node (node (lf 6375596059) (lf 15033172040) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 9298167940976811344028) (lf 3178785)) (node (lf 125905692598437) (lf 42336097181763) (lf 59930162520133) (lf 3440993)))) (node (node (node (node (lf 873787397950718084) (lf 3473779) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802173604) (lf 13826056326) (lf 991333)) (node (node (lf 5570256915) (lf 11275395112) (lf 5570256915) (lf 5570256915)) (lf 106114751766697) (lf 8781650092566125297862) (lf 8523735119)) (node (node (lf 50031738740763) (lf 98967321215016) (lf 50031738740763) (lf 50031738740763)) (lf 136902151184537) (lf 122610379350171) (lf 140204243271902)) (node (node (lf 106113677910169) (lf 128657893703776) (lf 106113677910169) (lf 106113677910169)) (lf 69823216705567) (lf 140202833862863) (lf 3359031))) (node (node (node (lf 1237127) (lf 3473789) (lf 1237127) (lf 1237127)) (lf 129205167038635) (lf 129206509461699) (lf 61030076801067)) (node (node (lf 46731190542357) (lf 15704342535) (lf 46731190542357) (lf 46731190542357)) (lf 12148170915) (lf 679955) (lf 130857723101360)) (node (node (lf 1286173) (lf 119858847760436) (lf 1286173) (lf 1286173)) (lf 105016045559963) (lf 68725718605853) (lf 3514795)) (node (lf 3422871587) (lf 106115691421881) (lf 123710025179345) (lf 3342661))) (node (node (node (lf 253969) (lf 11274616837) (lf 253969) (lf 253969)) (lf 11611234469) (lf 100344827939109294114947140) (lf 1071985919098699946)) (node (node (lf 7822230218758660702340) (lf 1572881) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 846777897163571364) (lf 121510599237781) (lf 17047683319)) (node (node (lf 14832378013) (lf 139650460008506) (lf 14832378013) (lf 14832378013)) (lf 68723570860077) (lf 121510733455517) (lf 3178773)) (node (lf 55528357437477) (lf 5033730115) (lf 876643) (lf 3473751))) (node (node (node (lf 1695919) (lf 15301640197) (lf 1695919) (lf 1695919)) (lf 7449600047) (lf 7449747535) (lf 130307900350637)) (node (node (lf 18143619768341) (lf 16912621692) (lf 18143619768341) (lf 18143619768341)) (lf 8120639541) (lf 123709622493337) (lf 139104127525053)) (node (node (lf 10805829787) (lf 16912449608) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 1826911) (lf 3522851)) (node (lf 8412490009117514285188) (lf 55531042054213) (lf 13134568224772871192612) (lf 3424613))))))
set_option maxRecDepth 524288 in
private def p2445020 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12cc58c405380e601bc02a80530b5a15f437f88e096332c6441346ff811e023404586c30d8a1c7437f83d49647022c044811706362c9a57bc8e90112225c0458af7022e234437584b30afe14bc039806f0da61b742d685af162e155c3ec88ff0e861f3c41b8b0b16462c161ab86f895ef23a42bf852f15ee2cb44684a9f953e2c2a57bcaf711b2279625980c11649225e07288e9096615fc297808b01122cac46c889711f613d459487d9016a03043a188d1104e2c1408c489791d214bc2bf8b2b11b20394259889711a203044f2489781160224037889701f6028c08c8b2d863e2382595c08b011201bc44b8b2b165a23ec07c831902312cb6045808900de225c07c8119062a2c9a595c0e5016a2ca625989e4964f235431888e4964b2c7c5854b23816a030417088d8964312cc58b4b1f96321f3a58dcb1b05a12c7625984d496372a743c94b198e861f6458bc0ed09e92c5634a86c096270c5c3744b118aae1c12587c3050dc52c36223852c961712cc26b4b098b0e1c3a583c2b305e12c1617c86e2960712f43944b0181da040a57fc5430de92bf633186f695f7041457cc79f108e1d9a57bc31311c12bd615986cc95e70c744704a1d85de28743d1442389ee108c081472d906a1cb24e8c9d100d92bc607684f695df03b41794aed8c8a190c228842e95d702f41684a638182298a3a3c74700a12ba617f86e295cf0c2c3714ae589662b8e06084d68e57189447247298e561ca2570c41709e52b7656e883095bf210456eca3b09ad1cee41e873b10561b8a56dc0c105a11f0611582310a2e145408e8121085a109c4e6438d90661f021c5c38d00ae0e2a56cc4c50a4d295e56b8a3d0d16295a56bc7050e0615c453f4a81895a2a0251ec38314792b5623684690c0d2b465688ad38ad61a3c3804ad194be1c04381856d14792b3e239805d0ada1a4a566c46f08192b1e561868f0d222b1a565c62910e12b26561868d0d162b1e4eb805d158b0e0c3824ac38e021c0c1c089d69583188455fc6231249275e2b189d6957b125c24686c295770d5c36b82e094e7057c2398a7295730a441124ab7850e1aea55ac6610c0d2ace1cd8a7895631f444144aaf84d60172555c3190dd529ee18c86e885af221c16b82f901da216c55586dd0dde223c280850314f621cc437887b0f9e12cc20b8587155b1d0c3ec84f295570be43744aa98dea1cfe515883685af221c16b886301da216c013802515520aac169879b0e7e1f5c53d86ee95530c7c4354a7b8a0229ea553c6a3140921163a1884514f12a962c38a791547287c2794aa1905a1f7216bc0ed10b60c6443586e90dde1b742808503111e21cc437887b082e12cc16b8587153f278c2794a9d908e1f6254dc6cf153307e43044a978d1a0e143814a958bd21b6a521c027004a0aac5214a938bd211fe339860888fb11f423f4a91861e29a2547c30f14952976014802514b9215e15e836905bd1d6e18782a5079d1cde03687370eb520061ae83368e7b1b5c32c42d790ae00a401380250042136c297854311161c14380835706fe0e0c1c0866110c6017416b868f09b21e6443f86c70e7a20042ff4a8d8d96136234fc69f0e1d2a2e15582d295130dd43834a87826e0d52542c68700b92a0e3c982d295031a1c3624a7f8d1629ca4dfc9bf0f2d29f64df87d294f7299c4394a798b0e1c4a4ecc9d9108929de29a85b488ff11fc3874a7586261baa3cac83b0f2929ce346805c8edb1fec3b64a1d943a1c42538c6970c3929be39d882a8edf20cc3b7448b8e26122c3884a6d857a0d3a3b8c06d024a1d5441a877094d713cc244870e94d30a941eb4a67805200945314a658d5212ac3604a6389661362530c6cd0f26211c40c4a5f8d22017252ec54309b5296e18e86e894b30a941ea4a578ade1c0252ac83b1071294e4e5879294a30eac4e34a4f8b061c4a526c3750e05292e15283d88f3b13142a985268e831d043ce4a49863a291e1528224948b1d0c422871094870b4c520c7950e7228fe41486e2947b0e0402e4a3b8e7e1f5a51cc2d3146f1f5c51ac7fb0f351f4641d87d094671a143814a31861e28be0fc821e945b209c515c847108928a629a86f8944f1c44512c8450e86209c3714a23866a1ea63a187a89443009c01282d2943f1f7450ec82d1095286e18986e89433177c3664a178976163c20d84f293fb27f43ca4a1586fe1c0a3c5c8150f15284e156835d059d28460b2857908ca11cc32e4a0f86f60172501c46514052836305860908e21a2402e4a0b8c161824238840c9413091c32f4a078bb2198c3204a058dba1c7a501c4670e01280611b835093ff1aa438f49fd907620a24fdc0f101de27e2403c817100d27e610782111387270c00549f7816a135a4fac1d30c1927ce05586da93e30d3c0c8852693df04dc29349ed8e7a20024f5c0ed05e127a61ff84d493cf083417749e589ea135c4f1c9d90fb12786239865693bf105c4bb49dd869e1b4c39049db8e721e5416849d98e861f3a4ebc56100b927561bc868093a7196432f826f08ce01724e8c7550e5f014439787488e531ca400549cf8bde110c32e49cd8016014439488330e8d272e423879e8d031a0c340805c939311042d18524938f0af41b4834e938b0e6c38849c380da1cb441a875493831d5403649bf8e7620f24dec3ed07d6195a4ddc2ff1271) (ReplayFast.packedGroup 6 0x1f8222fc81708bd096e40b825a8387205c0e146cd90461b323aec8210d991d6640e86cc8ea3207c366445f8f92117a140c7910501096e3c7825a83871df40e1474d8efe070a050c75d014101b63ac806c80a31d44028474b8e96014239ac74d00a1002e39a800a8e671ccc00547318e62002a4fcc5f1141102c601c89f8815f02bc0584a43899a2cc2513c5e9176d28662ef8a70895f0bfc5214199810a06620cdc0850335031e01280c683cb009c0f241e9804e07a20f3c02703cd100e0148402894f021c25340478046011a062c0250189107e1898856883b0c3c5be408f811e2d9a018c0311599010e021841c854f010c20f404b807a012a06dc08f095d00b601680da81bf00b406f40dd805a03720d6c08d054d022e04581ac8367022c0d94049807a012207ac03f01e903e601f80f881ef00fc07b42158082085207dc03f01f51036018840c81c700b407141b1811606c210bc041042d103e018840e840700bc10141ff805e07fa100c02f040107f601781fc835f022c0d740e1805a0382474c46316b120e60f581f5049520ae0b2857d0fe3016c1c9475597820eac4c787f1131620ac17c83950ea920ae5e083ab131e1fc44c58bcb130a2e5c5e447f190561b445e083ab131e22cc47483a7075202041ca8875063a0a9455e8bc50dde19845e38a73131a1fc44c285030092089411381c5042d1fc653c8849107620e437a852f0a6a1fc2284c5cf0b9206ac284481b9076206c50c4755944e0a943aa4bcb916623a45e083a7075202041528bcb11d221d430f8bc50be6261a5e5c36d03520f62415cbcd05f20c744c586e3105620b44258bca97a319d43814bcb97820eac4c7839517961c42539c36f14e60f625e7c4410cad2f365e083ab131e0e54374898b17961c445cbc84b105a20ac5e68987172e1b8a5e6c61f13152f2e4c582a517820eac3aa898e97930e5453c4bc7893a12443614bc58d7a124c3624bc385fa27aa5e0c97311d221d431286211316261c152831d0dd20f44367836d06d601742f98ad50d89203e40b880e97072e0c3714bbf87421c425d8cbb10dc52e5e17c82ff172d1e5e4168796977b16444c1480d907620325ddc15307a52ee62c38b8e974f1b7439047558d2a1a5c30f86bd131219cc4c3474997521a6c0368755106a1d245d3866b0cd201425dbc67d0cae118c3034b83970620a25dac18b069d2ece25685ce976320ac416884b161129ce3818a730e092ebe33b867900b92eb611f834c8ea71d4c0364bab84c6092a5d4c54906ca1be25d3c6f70dea0d941b1854700a109f613f827d05dd2e961d18ba38b1a1c4a05ec0bd06ca0b425d0c14f05a11fc629289828e9f01443f8874e973f164425d84f2973b1b641a74b9b8a6a260a5ccc5c70d8911b635e846d0d852e5e5be893c972b0c745c9c6dd0dd12e460c283d6971f0aac07682fd05e616ec27c4b8d94aa1f6a5c5c1a907a91cb6396800a8e7b1cf41a64b89816a0b423dec7cb106a1ef25c3c36f0e051f7641687dd09e90386052815501c12e1629a86f4970720ec41c86f697031a5c3874b7f848e0d325bec1f910ad06be0bf8153035d2dee0d1813503252de625d898296ef212c3874b7586aa0d340ab89d2950b13c417945f38d122a12058c0b10be52dce159839b066d2dc6292826f02ae280c02e43b98b0224fa1dbc3b900f60eda5a3c83d0fee15245a386f896df0e8c2cb871296db15c42b7805c96d715ac2b6805c96d3016402d83889417282c018860a96cf11b42574b6590361b325b1c1ed0c112d8635583b10e412d7e14d86ab0d852d764a8894f12a627a625a89e896b723140404af58036007416343ef8a4e14a41f78446912f2bd444b8b168ea720cc3a94b5987d6111a5abc02d02c229fa5aac6cd112e13ca5a9c2ad059d2d465548b08969f198c37a4b4d8cc21bd23ecc8470fb213da53eca7d09a91f4e41687d28fff20b43ff4b4b8fc21fec426870e8ed720b43b54b498caa14b25a3c14b0b691e9e3dc87a6968b19541aa42c7858e1b6a5a1c6dd0dcd2d0637a883d105a1f742794ab1857a2a5251acab109a91f5e3eb8a3505a12cfe1ba8a3293f70bc44fd82ee8eaf1d5c0364b3d81da105c27b4b3b905a1f7458b4b398976160458b4b3780da1d6440a877b03312cd61cd82b30e262bdc17847f98ff61fe2598c01b026e2c32583c6d90886273c1a5852c91ff12ec58b48e18e8616d246ec6610c111e7e1ae86f880df195c36b834e80a714bc598805300de238239cc73910721bd23a1ca9d0fe501be47f808f011a022c59a806f166e0f5a037c08d01160be4189831111f6234403780ed0df21b8c1ab882707aa1d0c1ca83ab0f3e2c1c46e4b35811e023459a8b378e3a1b0a59ac8d9055623fc046808b07ae0f5417c83570df220dc037874311f61e7c18e831f11aa2344599c0ed00e70834179406f85f21cea029c05300e601bc2ae85670b512cc6029807300de16b42a985ae965f035c08c4b2d8e7e1be2595c6f50e7e1c3a594ca550fe92c9e08d8516964b0e543904b2381a20b922f9c5f30db52c663288354961f03041694af790961e8e41687a2900b20b440245bb8fc21fec3d240538b76014a40cc74310321b322f9c019003617ca44bc7db1076206a37fc4b3082e0ffc27989e309a916ee2dd88e111d22bdc47d88970afe2c8c4688055961e)) (q (ReplayFast.packedGroup 6 0x12cc1f287d10f5e1ee426b84d50a2a0f9c05d844f090213cc54e87f30b6611e419947c58806002c3df44818a62135422784d701760f9c45d887f09020cca1f2c4b3055a14c447988bb10fe1f6c3fa84f309ea16cc2da847b02da0f9440c875d0ea21f3c3bf84d709aa145405d83dd0842114c20187bb071a1d4c39484310416075411681c287cb14c42d9847b117621fc1f282b90f9e1e4428b851502421134199c5e30bbe2f7a15cc3e509ae135405d842108a62fd212dc39504b6249c4c1893d09760ab42eb87b90f420bec4f3425b872a12cc12d8877116a23ac494893f1332078415685d710321b343fe87cf0f26134c26a83fb05f62edc10487a705dd096e25989ed17e6247c2eb825b052f0acc3dc425b91ae2284431853109661f6c3fa84f309ea16cc2da847b02da2fec3e787d514761e4428b8515023a04841f1844d0eba0ae419883330e5a1cc44e087c50e9610c414b81df04b52fee26a83ff12752fce29884b30dc20ab45f285d70eba28ec2598bf293db12cc1ca88b7134621ec477892b128207841568be30f421f6c27985d70eba1d443668a3b0efe27b43a084d30a2a0f8c5fcc2fb05de08245db44d38a5e1c04382866106ae17fc26982d497ef0ab43dc4bed9096175c3ac4a17863e1baa0a4ca1702922f7636e872282932df40a4895512a2257c4ab89530a622f743e88b5c97bb25444aa8953096a14c446d88a50fb61fd442484f309ea16cc2da87130e1e11ec0b6827f00da1dd45ee85170fd21f4c5ae4bdd82da026c0a0812284b7199c12d414982922f4e48f8623128505261568b7d0292263c4c3898309762f4c5ee4be18e021c141c1868082930ab45be8be110fe22ec479899d135a264c29884bb17ba1f443d787b909aa2c2c28b851507c2030405d811f089e05245f68bf588061eec2f1872882931df454e884d0fe61c4c1ce814897db13cc21085b30fe628ac44f4be196fa2f8425a8bed125624d42988bdd0fa22fce26a83ff12492fc644f8bef8f7221225f6c4b516fa1b845f289a517c62f725f5ca0307e611c42378700976f0ab41698b53018602ec1ab83590e621c143a5852f176d2f9625a853117ca1f6c3fa84f50b6616d416b816d05f6175c04381e1096a0ab43ac875d0d9a1fa451d87410a2e14545858b53023a1134060835917d306645f3c7350ef52f9625a8be3855a2f4a5f0cb7d1336264449482fb0966078447588b510ee2f345eec849113d2f3615687d10f2a1ee41698b530bb6177406180bb06b21ca43a38541176f100426a4a17942e24c431189a8942f2edc5e68a17130e249c4c1893d17b70c2425d8bd9855a2f6a50bca17123e18b44a14a17855a2f6425a8a17125626741848bda942f12d4156853117ba21fc49688bb06121b8c414882710621f443d787b9153a1fe42f185df0bc22c2c26a8515142e16cc05d845317bf10c439887c497bb0ab45cb8bdb8dc62f4c4144bd9932618b44944bb797ae2edc4aa858112a52ede5db8bd5877225025dbc2ad17aa20a45db4bd7930a16044c14bd597aa12d43dc85d70b0226725eac99309662f4e2eb87b8979b24843168956829312d429885b30b6a11f4036877b033205040a4851709ae1f4c3f44bcb92460c2449c4bc1913e212c5378bb78dc62e5e18182ff123d2df65be85870b2226425bec9a50b02266a5b3c2b305dd2d964d08535132d2d661238b74966303641be82e0959b03b427c4a738da2138c1f5852a94e3269429a899a941318b449a48cd8be60174205860c9193091c5d78658918b2ebc32b48c180fe125445ec65f105a092245cc499092a0fca459c18f01f122be44f89089157267c29a8994914f227c4a648a39366198c4d6489f87361c4a44dc07b0b5916ae2f882bf0db5169e2d5807d0b4d225626385ef0db522360c780fa910b0b8417382bf03fd012e044804a90eb267429a899290bb03b448848239046217437a486989d2058c27248538582132436d405380a6156c429485d8dee0d744a08535127d211e00c82c1108d216627782f2904b071c412485583c2284a429c51d0abe20b402e484781a220ee17182e104d607fa41ac4c5088610ec28e840f09c9208e41186f49067110c1f9482d8cae098c32f482584be07f2411c9550a6a254a00fc875003d20864368824903f2234411481d90fa208240bc889103d2056448881c9023221440b480b90e220523fdc86510211fae42e880a8fcf22043fd47e590c21faa3dbc8690fcd020642c87e4807b00ac01e403390aa00ca010c0210f6d012e015804a809300ac0244047810600d40234017802e020200ac0150101004e0098080803f22cc00f48259156007a411c8c9003d208645c801e903f231400f481d919a007a40bc8c1003d2056457801e9023228c00f480b9136007a3fdc8bd003d1fae44f801e8fcf229c00f47e5912a007a03bc077003d01d603a801e8083010400f403d807a007a019c033003d1ede429801e80f301e400f403f807e007a028c7b700a1002e3db800a8ecb1edc3b2406d902a01b239ac8150e691cce40a87328e63209439847e1904a202a3c1c8250f051d8641287608f9320d440847c3906a1f0a3dac8330f691e1e41987868eb320b43ac47b990762d923d7c83b0fcd1eae41d87aa8f23211c3f2474d8f721d323c7c7b90f5d02863fd80a08eff1fec3f5477d8ff6) (ReplayFast.packedGroup 6 0xab41ae806d0ea61dd4604879f0dee152c2a6874714470a041298a230f253026156883d106e1e5c3d48aa3066d301e2a1879f108b211441b4c0581860b52551c2ad17c60b4405d812494d712e405d84d690cb165453547fd8b2a2a8c34f447d8b1611f20a4c1490ffa2192601c7050e061a444eb4865929224e446c8865159121f62c38bf28ffb05243fe89a310fa259a600c5e917b71a5c4cf487d91e221f456447fd8ffa2f6a5fec4b709721cb2561c5e90c111ff63fe814892072ff43408ac28ffb1ff4448c971120622445644bff91f622245644861897202ec56e447d88fa16ca3fec8610b0e1ff25fec56315892fee3ea8be90b692fe625b85e50eb12fd62f8823d0cb12186430892297e712cc27a4bed81da24125f2c4b30eb12f8e156835b01860b42430c86111aa2b225f0c18507a9010600b801300812f7e1688143066d2f6e4dc85870ffa24ca5b8c7050e022dc42934bd98d021c0a5ebc49511d12f564a0893f0b06227a56ecadd0dc52f361fa84d885030ab41404a39818228e45714bc1896e12e439444c389861cc25dbc5e516bb13043dc4aad8d221c0a299c533094b12942d948f5832a0f52476c60b0c0e09b40fe442195aa036a140c35903ba0b3a0a4cb7d029217d41408421131a26644d18949118e222c4dc8531055a227c1f2c4b3109621343e98aa107ca1d623b2caad104d10865be8421131e252c25982ad11da26cc2ef8b55082e2602210c5f516fa23b447a8945127a250449f84b30a62227c4258849109a1f4c55087af0ff2135c26a84f309ea145428b85b30b6a024c1ee8427023a108407f8403018a1d943df48f591da2df447a82ad13062654574c4b3091123d615688ed16fa12ec24487fd125d23b62f4867b0e021c0c303846f02ca15d21f3c0c10a62135a140c14916fa0a041f38949126626e43fec89f07360bec10688ec87cf2df41f3899b12e212ec3fe85df112e247443cc50110e10f9e5be83e710f224fa476caf716cd21e625d893911b2219412d8945056612221f3cb7d055a0f9c4c884bb12ce23c443e825b0912267a438c31f0ddd0f9e5be83e712ca23b443c825b132a227c425880510e122061cd82f090e324a4438820d143121c620b897487cf0ab425d83e71246218446a825b125e12262ef86970f72212438743e787ce1222316c77d109a227a1f3c5df07cd1226314896112f621c4472825a87cf12ec15686e1099e2d543dc88190eba1f6c3fa88490f261dfc27a87130e1e0b5c24481d30d2e1a1430484170bd225ea140cb7d050226644a489b5126626e425d82ad06121b8c41488270f7228ac1f34281850224e443288d914ad0a0614089031122295c4b8428196fa0a045e0893085032df444f884b14de0a044b688fb1112295a1f3c3090e1e1b1c3718827153a081e30a84f282932df42d3832d0292081c4d58943135a264c15684bb113e212c3ac8969110223d412d832f8bbe269a103c5a7065a052410383e716fa175c19789290c5a265a199c39f073a2742197c2ad09762064413832f136e0a0449a432f855a12ec5f8428186121b8a103cb7d099e081c4cd8877116a21e449488ed127e26640f082ad12ca096c4ca85d9113e212c3cb87a30eb212f425f839b05f60bbc1788b5305a60824076835b018e1ccc3b1420789760ccc1038395065e25244dc82ad05010cbe1ca84bb15d2252c53c832f07c52ba61ca84bb055a175c3dc88490e2627b63118934889b2c5c48e42078976081c4a58949065e0e6c53c83e390960acc3ac432f91b221942ec894504b624e214ac1211399081e103893311aa218452b8922840f0ab425d832f13da081c4dc828197da29e2103c2ad09761b842eb88190eba1ee43ac8b550fe61df43bf87a110921eb401d87d50b6616d427a85170a2a1c4c23d844d032a05b44b882d7023a04841f187fd0f820cd41ab835907a60f543a382f9052a1d4c394827d040e0a024f6c2ad0976133c2eb88190eba1fcc3c9877d0faa27b427a4a178a02285a197c2ad0976133c57488190eba1fcc3c9877d0efe1f5427a89ed03c212ec28b832f05f62d4a4f6c6e105ae078415684bb0a6e14cc17d8b1701de2d4c16980c706b21d843a5448982f21f5401d839d0e1e122403687530ec61dec5ae85170b6a04744f64b5d855a14dc299874706b20b545a98093060e031a574cae9073626e2574c5d907361ff24f6c32f03320c1c5a947fd9122240c4d9825b12e11f5604380850b6d134e33a8700866726944d1887d11e22504156896704b6267c2ec8bf084b72f842b8856f0d0228f438141498292096c4ab8333126d120615587b88667175c155895112a612d44aa853110321f3c5ae425b84b62f5c1998479933a16044c9433397aa0ab41ca84b308f2160443b88b511d624a4199899888f30ab41ca88b7134621ec477892b06672f8c0f087a10bae20643fe87cf0f26134c26a83fb17f1096e12d8333130e26a443f892d117626744a1899306120ab425985310dc620a441388310fa21ee454e83e58ff213cc15c85b286670ccc4938983127a2f6c4c5433389660ccc1f283e7923e18b44a343e589660f9443b88b511d624a44cb81e106121b8c5e6882887cb0ab425983e51262175c40c882715d10f963168be4866724ac4d0894106122f6212dc25b130e21fc49688bb133a250c4c98531055a))) (q (q (ReplayFast.packedGroup 6 0xe4a625c34f04c20d52119c275037a08ca5d5ca6d06a60a2c5d542cf8d920b3a41ac4c5185e154c2148527106a14aa478c8f1002a004c40e4c4986c619bc37b4c478bba0abc3dc4c4586ba14ec51bc2d1146e135a621c31110ad09ee178827b05e5104e25e841309ed0ac605b82b105a1283e5988a0e917b1b5c45e45938b261a7a541c819150531063428700987f12d428b4c3d85461b024fec0c115ce27f41684c3b8372094411a4c398376079a61bca45106d23760e988dc981b009401182d71442303442d4c35906e1e4428a48438f1e210a619ca3b0eb930c60d585cc985f13142a984e6985b2fbc3884c2b8ada1c12614c5e70e61309e27e86ea94bf1a3c52f4c25807600dc27b47cd80a21f32602c2ad06b63012594cb290de9308e12b86f6984319ac37b4c1f87d63076231840e983310a42754c1398261e7a608c11b06712f9e2f2873097c7104c5d041c1838230424dfc9bf0f3d2b6e1838ada97bf26fc1684bd5898a2df25d0c4bd09e52e6e25984f295d71e443f947ed8fda1492551c6730c0d288e2a18a229127209432e45378a6e224a539c9af0bb226a247fc5f10db5224e08e8516908b062c05947ed831614aa214c155014a00b21f0c15509d5082e156820a867719ec383420b86b62e820a4c2ad06b62baa036c14900da252c48f8941041624fc29a8bd51096212442687a30ff2224a105c06d0292252c1f0893d11ae22844318941123e143442287ed1096212442687a314aa1eac40687f91126151c2a482b307360d7c39787470ede1e1c47f830105e22d9c07580e701360824105833706761ca44e086f3046a179434d84290c8123fe483850111fd0d7e1af86f704a60cd247fc9070dde0c7c49c48d9873e0e744e0489394aa1be437a835f06c2161c449839b05660c044f5489391ae218c159839b041a0bdc07885b50b66066422b8be691030acc440484580da251c287c50f123d1fb603687ed1295208e389839d073e1be437a85b308fa0d7c22b89d08a1f18c449d43e1923e143c18089410a86235c43187ed1096212442687d3154229543fc86f90dea0d7c1b0858709660f823f6cab312811dc623080da8a1f25041cd88451282247c1cd854311ae228443186f90dea0d7c1b0850f0ee21c4c425884d0fa61e8c3fc85b50b66115c3a382b305e22d9c07f82091782135a3bdc8d90026005c00a87fa8ee3161c4a0450f8a861be41b0835f0dea0e6c46b88630b0e12cc53c884b109a1f4c55087f907c32c7427a85b508b61cd43bd816d033101b60a4877100da24d417d893507c2263c538879f107a29bc55087a30f2e266c156835d05a202d437189b716fa1fb447f891c87c30f844d2406d8ee2052428782fb00d91dae2a18b9a80db1dc40a4806d0a1f24ac49482818736224a036c771055a05241ae806d13220e6c14087930e821ea45158843066e1c4c287879e85030e6c1ae8b53050207543b5899111de21ec45b82ad06ba0cb4411879f08ba14fc3a58b7d0e2612ec42588490eb21eac19b81210bc21cc23b5c83714562df4389406d8ee205241cd806d108a224c267876a80db0ab41ae839b112621dc45a88eb1306150c3cf88370f5228ac19a87110e26122c13c858d00d9224e29a85830f3e1cfc389417388621f1c02888930015026e0b9809b0249288e39d879e8ee31dc43d647ed926a14040258971063e045407280728f5b24d431489808ee32a8c286814914e624ac1cd82fb11de21ec45b82ad06ba1eb441e88370f2e1ea451582d1066e1c44389848b0286025435081770ee11eb6156835d0f3e1bdc22e8a230a9e051c0a7833705a21e5c3d6454f8a9e1cd43f64a4194820b42539caa30a1a0ab40a4835d07362f8c49388d310be2f7c17c85870e26212c424879714aa1eac3cf8ba90dee0cdc19a852f0a8e046c11482530e961d843c18c19126229cc60bc2fd120929ce26285010dd6139c27286cf0da629cc05a80cb15b214ac3f28c1705a930661858c18983700543f24c1984a6306c06382d50372306260dc007012a0b5460cc5fb03cd2f7e42f88d3055a0d745ef85870e26212c424879714aa1eac5a982d10f3e0cdc19a8251037202542a3874b0e9e1cd43c1878d0eea079c0928afd00ce08d25f1c2fb17c5305e24a81d30b5a074403d8214982b005440b4be38a1a21143b5cbdf055a0d743cf86f70a8e288c2c3871310962124426876b0f2e1eac3fc8a2105a20cdc04a87d50e5e2f8c3a54bdf855a0d745ef4be397c61f2c3b0806902e605ac06385b7020a01142534bdf975220f441b87970f522f7a511c2ad1445304e42087f90b6912962a384a48127024c25f84f4982318ec11a4b01804a008c5804c0f8876036a606c79b0eda040a605cb53050230260ea89cc980f10242724be3855a0a041688735012a1dd40924aa382922a8c4d2893507c30bec2a1879f107a1e5c3e989011196223c156835d16a62f8c14082d103aa02ec2598b1d0eb20f84394874707fa2602551c2ad02920d741cd8c0710f623bc55180670966165c6058712954724ac2868c0905f623bc43d82ad06ba1a845518710981324ac2868c089817212c424875914aa1eac3cf86f7066a152c2a6863b0382094c3a7878d0469302645b887b11de0bec156835d00da122c551c84b10921e5c52a87ab17c60a043cf83370a962a8c3b7874680db) (ReplayFast.packedGroup 6 0x1ee442487169aab0acc49b4d5388ca111a6a8c5810b65353e2598d4d98ce1bd26a5c95703c224826a4c52d0a4a056409c4d4780ae15f26a2c76b130a14ec4c84d4388de15f26a0c161072527ee2598b550d9a106c20c87a713f534fe356871e9a7b1abc39049db93b627aa69dc071002a005c009881e9a730a44020c07100810ae636382b8988b12d46224d37859234da58dc2ab163515de038815500b915ce2b980590aed075e01381d698bb00ec62e4c45855a311269bc70b00d932061568c8096370bf458d4b37810a2cda69ac32d114d230624e88c099b317c466c4d338dba315a0e0c253038133963008ce4996b071c65a4d3180e2005400980171041010600a804090fb263443e89b89a5f00740fe4d2d86de1c12695c2b305e534a6159881a89b702d426d4d2785861b6a692c6971611340e2c185350b65326e3e88b1c961f1a545844af391d2149253dca7b0a0d23ee412834c91ab1854584472b86ba326a046c0c105fa0b42044c2fd161d01c639588fb11aa01c4046808915e6089468182168b17162c34f4d23862a0b8a690c0d70a15347e1ae86f691cb0c3c16f48d591aa18a44724d1d90b22c5a68dc6dd142d346619086e89a2f071c0ff4d15848e1962628c41b18a1344e3518d1187561c82687c2ab05e53436161834c9a17142c2764d0986de1c225e1c2ab1785341e207802d803600b2682cb2d0e212d062c384b30a862d02681c08d0112089c0e282249a03161c4f585bb159933fe25d859115c133f600c813899f71c4c0bc84f48e731ce43ed4cf98a9a1be21fec54b07fa135267bc5150dea109433086568bef17dc2014cf589961b6a432ca9d145621924f7c4cd13dd33ce42588490fa6295455a84d499e303741724a8d888614924fec30b13fa03045464197832e16d2677c41709762bc2676c13706a5038e08780e28f9b1f342534ceb8f96129a5a8c54316a133a609b852a99cf0fb42074ce587da32fa671c7b919c31e844f549f389762fbc64a40ad815a27ca66fc4c7180d2ad61fa8ab50de9045e08b8119014603ea66ec0d709cd336e15286bc90b31b2c42c4c1d937a307266cc2470cb9334617182df02c2334266bc2bd05be33561b8837300b9334e15f85ed05c60b7c304860b02c211c4668c26f00b9333e3678658999b1b4c1a7835502ca098402e4ccb8bda1832664c47302ca0172261c4c10985331e15e8c5e8adb330c2b68b6b14fe33161bb870299871c14380837914fd129625285b30b6a128c0a589d0991f0a9436248d180a2204c338467f898a19fc56c47eb91a2005400b80130fd52e861558c8e941f029c06f43dd87ba2e82006c00d141d0e1e006838694bf003452f467d801a19f25ecc00d17b1096e006825a955f00345574b71801a2dc2601c00d1805240e00689028083003402048cd801a2332464c00d11912d660068b5880ef003403b48c5801a2312029c00d00a501d60068074807f003401f4079801a01e25b6c00d16d917ce00685f296d700345b54b75801a2dd25d7c00d175d2b5e0068ad6959f00345674a7f801a29fa52bc00d14ad2b1e0068ac695a300345684a3d801a28f2564c00d1591275e00689d6941b0034506405d801a01724e9c00d13a51a06006868093ab00344ea4cc182ca05641a84cbf88e2103a65ec5910e1d32ee23184449973055c09c4cb78ace1c0265ac25f049132ce0ad83d49963056409d4caf85c20b9418b81fe995b161c2d944878116173a0efc4f7090e13d20ebc1df03ae2732080c0ed020126fe4df8a1299571acc2e74ca9882e12ec2c084f2994f165434f4ca583460f5a650c4bb1941328e34b87109943164427a4c958b221c4a604c4bb0b0213d258fc4b309ed05c6292849d0cad05be0b781710e252b2e1fc89cc911314ec37c486d896a14ec26b400d801a21b23ebc2930775136612283b106a907760ee8c08882b165420a84f287f70fec3984423818212cc26c82d10f261e6c54e876d084500ae06087d715c9004625a8ae50b222c7a006cc95001a2222007c6f906ae3242006c00f001a00440158aca95f3040c57c82f2993f105c5c74c9d8a862c7264dcbdf0ded00ae18e802a9933189c3f24c978a5e1be20bdc3a305e205ec38940eb874603ac1784c958022003c00686251015324e26284ea9923160c3898517072a046c1a74acb95961f92647c5d716a932362ef875899170bfc511442f87be10ba640c4b519013226368871e990f03c427a47b18e6a1ec41b34c8581fa142a641c5a10e4532060608c4498ff0ebc3914c7d9032209a5d1c39f174511562298455163931ee0a8814d161531e62cd872297070d745c1427d874209f43884c71848a19622fbca550dea1f443dc85f709a900be2828114805700ac0178c7098ef06440c5835098eb167c4ff4c73822a060407d4c71854a089a637c5db0bba1ca2636c75d0efa2bc258dc4b301822c6c58b4c6b823204540c081b098d30eac3914c67903220da632c1950b6919fe24a852a8cfb19fc33e805c98c708342f082f301de1cc2630c31918bf035c1704c5d8832106c4e14387870a0e1c02e4aaf8e061c043048165155d316e27b8c598f721f6a1f3c4b507cd315e4c08971063a18a449a4c558ce61aea26cc4b301821f5c26c4c53933612ec3ac4c518b0a2b32627c7b90f41276e4ed87a0989b1b4c1a7835504c2)) (q (ReplayFast.packedGroup 6 0x397634b896a98e70e6c4ae48478232211c6394e5b983e103c23785249cb329e4651899e9caf0a743604e55802604e2729c969169e25aa728c31305c1393e2cc849e9c9b33144eb4e4b85160a141384e3387da0fac265865d1bf626f41a4852d032238ca724c2ff1285391e11f865c9c5706447154e4592922f0c48d4e23857a388a721c3490a5939060368c9f92aa24844af8937129e24241068587193d38fe26e80309c7b256c3cf89469c77156402e4e399ac2271271bc16302ca0b92714c07d1c5138d607689089c67127400b4e3186ba24e26d9c2931b6538be52a8e2d8df225ba715c07d031223a42964e2980fe0ef2713c387058d38961598c7c9c4733541724e218d46196270fc25d0d8138760c48075099a149a707c9ef1c1e149270dc013092a33a62668ce896470b045914dc1855a370270cc46307d61032619cc331639385e4ad8947055a0cda580cb0110b52fbe2ef8bef194538562ef8c7c9c2701b44af4c3d987a0172708c6970e2d383e47483eb00f1352e6a589369c1b26c44a4891b0d2e2f0c705caf70e2d382617f894a90030ab43d488009c0f0c541704201840209c2702c9bb12d9380e2d185251c03132c26680789bff105c6d24df7814a37da1e1c6eb0786174a1c7c05900b60e3a6fec3b1076600526fdc293051619626fcc191031214a26fbc155027137d602b824c9be70ab44004df18bbe26226f7c20d125537b625989509bab37544c34deb80fe01f41dd4de98622317a6f3c697135d379634b89a69bc70c5c16f4de19372161c4d14ddf842a0742197c5d7065d37764d28c9d131d376e2c389a09bb3161c4ce4dd58a8626726e9c043093d2cce2a189668ff711a420647e5825e05841a947b782c605942978013002e1b4c6e98dd50f6e1b8c1598829104e29544e5879f10421fec1708311061e1fac59987e49ba7005c009816302ca3754371815900b233346e98db1075634c26e9c0570da605940ac8353049601646668395104e28ac4148a550a5e004c00b86cf0dea1c4438986610d2a15fc32b84451ba6156440e4dd380ae04fc02c80170026020401086d1065a04bc29389d70abe333469d801f072a161c6e94dd781620bba6eac6d305f20bfc17087fa9ba71c4c4258849109a29bc52a87f90a861b8c57f86f90b660bfc22b87b09ba3017421d88c49b9f0af432c8677175e358e66a8d62830f0a3c1dd40a9830e02a407d4dcd80b2016c1c84a8d89962a321cbc39707322702615c1f9061e0b9a568cc2b15a136c600a8db09b9711a423785d29a3b1f6c3d08d1c9b93131433f88e90a55290627580b51481307636788c5175e30726e3c05d1b42368a15dc2bb1031371636b82e29b8707b45054295823a0a526e0c35d1a3e36fe42183369b7b1dbc0914dbb8e021c141c18a5e9b731aac3904db781822534622896e9b6b28f43844db3850a1b026d8c013002e20526d7c49d03220a4c00a4dad8d861aec13481ac8e8b1e0c3a540478e8a011a6d5c05d081613926d4ca551709369e27f8d7909cd00be025802e9acb16746b24da589662d526d1c0d305c1146629d85189b430df41bd805c9b3b36742934d9f898a2b646cec525025e10ec02e4bad86ee2eb26cdc3051215366638287010d160e1a6cbc6d11b2e1aac354801519070ebc6414243848600526cbc6d119121c840c8859f075a00526cac36d06d601726c9c2ab10350de61bc837700b9364620b8b549b1f1a9435380129993187c313892c80e301c46644ccd80e23332668c07119a1335e0388cd68adb01c42b64cc380e2330a669c07119a50e1e038838694bf01c452f467d80e219f25ecc07117b1096e038825a955f01c45574b7180e22dc2601c0711805233603888cc919301c44644b5980e22d62462c071118900560388014802701c4009401780e2005a5b6c07116d917ce03885f296d701c45b54b7580e22dd25d7c071175d2d5e0388b5695af01c456b4acf80e22b3a53fc07114fd295e0388a56958f01c45634ad180e22b4251ec07114792b260388ac893af01c44eb4a0d80e22832024c07100910176038805c93a701c44e9468180e21a024eac07113a91ec612c87b099630d4c1a68189196131f62598c7d0dc5363633a865a9b1701c42af855b00b9362606b815d02be317c36c84e6801b035c0064d8784d6080a6c2c071070e1c0c13682e4982b01c400b8c1496b701c42d185a516b5360e36a847108e613aa6c0c07103f22a64305847119a133560388cd4801b01c462f82e3001a09ac0b2838e910b034c18888849aff150c5a74d7d80e21a0432c4c1b80e2005c60d40f5814603d25dac191176935ee20784ea9af301c42b2856900b935de2ad852a9aeb197432b828d049135ce03880150026005c3db4d718d9e1c6c32b4d6f80e21a8c462865b0e4217c414582489adb058c170490380e2240a6b5c84b0fee161c5848543174a329c35085b3168e1be437a89c108aa09643974d69863a1bba422c6d70daa063c4224d67803a10fc1254d6580e210ec02e85590252149a6b1c12f06a5358634b89449abf06ac2e84cad875e0eb43bd47cd831a02ca200c5430b0e1bfc259884b109221343e98aa114aa1fe458e8b0b09e61bd437c8cad0802053420d866f0f992ca636186bd0942198459485b28ee312343b84d5d909227126adc39b05660bda6acc39b1aaf) (ReplayFast.packedGroup 6 0x24ec2598f849f6b253c6f68ae09f6701f403f86a9076a1c927d8c01b003a0fc41634b0d9caa005c5864e799e0a111a6bfce531baa3ac44b18d7f12cd1bce3798eb31cf13b8e2978ee29f5f06a42e74fad86360f5a3dbc0150f6d3eae2d18fa98b4a34c226cc4d90da62d827d3c82914aa3e964a68fa39c621bda78dc4c50a4e37dc2754d71853634c2607cc0f0b46036a6b7c05900b635ba607c6a30e3e1c943678d711e1a303a6becd7d1e353b1e2f784431d8d2d2636a8137169233b27d0c3b1076634c277acea312dd35f602b86a30d9e3bd46be4f9f8d9e2d143914f1780ae3c5a7cec6d305c13aae1d785a50e4920ce26588329adf3aac6b7805c9f370ecc6fe80170026007a6b7c6cf087635ba7ccc23f1f22273c40a4f979cc2324a7cac6810ac627543824f93885237227c8c23f19d9072e14481cb042d3e3e09b80789f1b1b2c26b47ef905a367a2a8c0510fde15427c5c15b02ba0b8215dcbc105761ca27aec6771eb936c67b38db1102a09146764f8985860d4a5f0c19117c13d3e7a7834e9f0f0a2c1a74f85855a20627c1c7a705e92b5e2ae8ad709a61c0453f8b5702ae37246494c3189fe30c27c0c429192523c600b88f09eff36541d383d49efb2e044bd4f7b92aa0ab44a04f79810e02142dc4f77882e2b327bacecb12f93dce4138a9d1d953dbe1508f6e9ee30a941878da107a13dbe187837b07a109c633c82709edb25141ae89589ed7307c6494f6998921d1a7b3c5f11e1a005435382429ecb25543cf89409ec70c6c7b0c1ab07b13d7e2f7844310593ca60978e3b1e5205742e74f5d88763362788c01f0a8620723e6c2c51e221f340094f5b8bde110c7868c711df135b66b6805c9eb304bc2964d63857a358c02e427186e20a8411f81f504e13d5e15587589eab3c3c09a8f5398963c925acc5f105862d627a8c2c51e213d3e1d383a91e1d367e6c58d9e9e9b3c5c02e4f4b913e25527a4c01318353d1e66a82bd1e8b0d3c1a6812f1e8920ce2f788329e8b08fc02e4bbf8d422efa7a1c45b0de933e61b28cf89a2f097c68b4f4182fe3c4e0a9808a969f203452a8b4f1e26281a79fc69712b13cf679e81fb13ae0cea79ec26b0cf617a40f98387087635d279dc07d0b3a0fba79cc6850aae1c0279bc1590a5927d63ca8a551a3e284c33089f49e6b3c946c58c189e670bfc49d4f3185fe24f278bc4c501b23c5a797c35d055a0cd2631c5e318c53cb62cb87169e570c0c4904f299b3a14a436c864d06a53c9e1b5826306993c966c58ad89e473c8c4bf4c1587660ec40098c149e4725cc2a189769c2b0bfc1558e149c37386c4f74c1587620ecc60a862718353c862d189fe9e3f105c4bf4f1d8d521b0278dc9d70e0139665158e5899db0b146764f19854e0fca554caa90e213c5e6c584ea9e070af409b8f0313dd190678986409e2b132c2938525025e10dc02e4f138a5e10942924f11826e27bc625834f0a5a362c71d816508ca15f26e3c3111b8d3c3e0098c1498e31a9c6384e3b8aaa38ea786c4410d4a195a768c3a71da130861b18c209e170d8c37c4d2189ca34842754f099896362a783c26b1b153c1621e80169a8f016c6a34f038a5a119466a8f0194da0d4c145824a9dff17ac77ec5ed10413bee13583929933326440b483b862620ea77cc4cb002e04d42964ef78d561c9277ac2610e053bce1cd89709de3335415e8ea49ddf17141ea4eed841a249a727c4ab1c9d3b3e71182bd04be3b3a775c6a313793ba61518d9504e13b9e6ca835094030ddc500432b82260caa772c82914aa3b8e729896e9dc325744bf89a3131a105c2c382b31b493b7e2808cdc9dbb13f42e64edb857a1b6a758ceb1133d3b6615e836906263b5e1a6828307a13b564bc8dff130d3996369834c997332e47324ed38966262a768c29d07a93b3e66a834c9d9b258c590890a9d9712cc5704ec98606248a763c4cb0fda05c473e80169d8b1b745b04ec39636245a5a2c6d70a462d125bfc2c316fd3b060b080b2868714ac1a1865c9d6f0b0c75b4ebf835a1b0272bc6ab1cad3af6292852708c63aee097805c9d730ddc3834eb7848e0d526f4c2bd06d237a275ac9691d67198c4b54eb18a862622757c1350b3a14a2678c2bd06d2310c6784ead8b361722755c6a31ba1226e03f889a9cd739747354ea9898a39842734ea7898a39846e488e900fa37da752c2e505be0c6406e4c798dba31e2751c6f91c622532750c0ed11013a7e2948139099a149274ec2e3078e0b92472cda111c93a6e36887ec9d3325744aa854312a1376e6ed89b69d2f12cc4c74e9581aa369a0b8c44102e13a4e4b1896f193a259a748c5270a56168c474427786720cd40ba8124846b0ce419b827704693a3e094805c8473004c096823900b93a362cd8e811d171a8c3924e899442218a5ddc15717753a1e1598b549d0b2b844b94cb382c232ca741c7d511dd3a064748e710b461c9273fc4b312c507963a281e4814703bc62e403f814600fa73ec657051a197273dc9c512ad39e64a18e7785fe0b4273ac98d1292298c48d42398d5e08e432c4133826601d2739c7270a4a39c624b88e89cdf09841724e6d86ba0ce2121c5f104861962733c1290266399c02e4e6b92e239a658489669cc31494730852a9ccf2fd403a4e659bee0b92731cae112fd35561558d549cc3062c6fb4e5f8e1e)))) (q (q (q (ReplayFast.packedGroup 6 0x281435486ab154e0ed40c1818912c60e2c16ccbdd0dba1ba450286a90d562a9c589821505b21b5436c84cd099601d40f98a0d1bea074216cc1891c56149c2968465088e17ac36d82d90c150e2e1c58e3106460b1c36a84cd0996283c03a81ed141a182430581670cc20fd429786fb108228ec25884d4858f149c2968465088e40d4163438f871e3d964d5862112fd304e2818870871f0e3c17c8c131afe0c4c18e831f1aaa2b044ab8943122a25e4076835d0845361e490862f129d35fe4b48c6d8c422582609c98712c60c74560438f871e20064ab8621129d0e3e400838e94c703041ae82ad096620643e788370f26298c68f85fd05a9294e1528225044e07146c3820307b209b45cc480190021bbc2818049051e294c6098987122a25e44d6892d09660e6c60dc4172049304e40086ef0a060124560828f854a089411381c5042e0a4414786c30b8e0f5a529c6dd18f23c847f2900890773a5c4c0891d082e31b21c7c9691002258c37785030bae20ec37486d10da60e3c293852f056641344b0483b8dde140c6aa89391076281e17e890a907738c42eb890b01820b443c986211f09200640086dd140a2f7479086ab0dd20be441d8313063a3fa41d78cad1fd6004c00b8d73002a1e4c60d88550fcd20ee4b7880117ba1b7437482f9072a2a9c41d8317065e35fc41e88370f463f442598819056624843118956907720045ee8a050d561a54553832f1afe20f46aa83b510761d640c48425096214b241dc83d107e1d6440784b3130e281c4c44801907620044b3438f81ba0b84171838f1fe928e6135805c90774064400c83b1f3a200417c831d063e28e44d1899d12aa26944a0892b1bde21541cd8a5316cd28e682090430a8628e2400c83b1f3a20044d1899d130a3dec2eb84b30eb220f47b286211e45291633086ba900320ec7ce86e90da2149c522880093f70bf44fd4a45a0a62912400c11b100229164d5901b137120066aa8a45209e304c6a5839b10021e7a609d015128529164a8898f127a29142c381951825414e79186211ba929164c68951131e41041ae8587054a1be459483d7106e1a541ca8a449f3b286c18986d10dde149c29285071bee368421d846708c210cc35d86c5050e1ac206ec0a502aa03726dfc11b06260acc1cd8df706ae36fc37c4df79f3a04246fb818907a527de15486cb13ee0b82828c939055a41444b75015a02a24ea828cea317ca20f2825c6ff12fd20ee41d904aa09f26b474b90379302175c81b504d87fe12cc619504b92ce40664a6896312de25c41cd8a7912d221ac46f84009a9740644ab483b8a5e20ec17c8313063a352a41dc83b054a412682290490af9411623990449077412c197883b1aaa2b044d68dd91da920ee37486d30da2412c81f857d08e61194235852d0d761b1414386b100fa37dc09c80191075412e81e82a5063a411c824c16502be0f62823cbaf0afa411623586c49a970c7c51ccd55208201b46f689371a9628e44845043937231cc6aa888b118e23f44d589331bc225242eb82fb13f541060368950a07f0df40b18f9ca07b2b044bc8629125940ee80b8976a0733784731503787fe30ca057c0af206b006c2668ff70a5940ce0ab815d07de14a424685cea063300c3478386952f2a5c4eb8d98a05f03b4211502d851e085a815c98f00562472586c07500f201dc5864e7b9cf626b2814c4c50aa613f42725027882e12cc812c20d1f05408e6d08f8b07a5408607c80b2a03f0e6c5524e9f80b2016c21d85551fde3a7a80ec2b31a9d3eee0098fbaa037175c770484781ae0c6428088469f072bc407683011f061f8a636c2b318d92a9620b8aa4a03325444a789551d32405280bc629125540562c386fea0270e6c4a850119ac2252a807c97b0d2e2602806cde51359402e4c48697131d40261d780150026005c40586210fcd401e367871ea00b38ec7ed5003898a15745b8468f8d1e15843804e799fca32247558e789f973f2c3925001895a15542844fff85f6251a7fec0ed06020bca7fdc3ad075e3c3a6a7c5431a9d1a4634881f10c193fe60fd860c9fef125c22342c7803a17ac163443d80fa006c21e81390a593fd6135815700b93fce2eb89429003200441b4fcb8aa63f2a7f8ce3b0a4d2f3e3568bce9fdf38ec6b285248473090c11c80769fdb110441646418c821bd27f5c293075e35cc00b80150026007c3f382b30966175c40c49e1887627827f4c3ad075e34ea7f3c07f00fa0ed27f2c6ab075a1c927f1c3b300ea3d462668f509fc30eac7d04fdf8d1217cc0978f249adf17a47864c0f8d4619cc6b78c0f0d753f761eb83d305460e427edc5270b9e39560bf81531ca93f660fd8d8b1a4139e67ec85090a4a12b42558e789fb338ec2ac85550d120a8c5328b0c9faf177c4b54fd5886601727e9c4650a593f464a88eed16cd3f3e3bd835d1ae53f3635186731f3d3f2e56c8c93031237da7cfc5e91bf6196465a860c89b33e7c5d7812f09b13e7e12286ab076231c47cf865a9e6f11047e28f3713911fbe22087ee9afb19d46be4d8d8516363428e84d29f931a8c33a8d7d0e3d3f1e25f858901613f165d78f0c9f87062478d4fc1872a1c927dfc30910a93ef615a82b701e231727ddc015002e1f9a662ccc313ae1a346624fb99f6e25e2784c51f1e113ac675889b09f6f3b2c4c34f8592e6) (ReplayFast.packedGroup 6 0x14340ccc9b50a860d742f185e10bae12cc37c883d106e21043e98aa10f521fe464e8f3714d61ca4398872d0eee1eec3b9819908a60ae420184f70946026c1cb8df28d1f00ac78085df135e175c4ad82c90d1e1bc46014f018056262c4ad8f011bad3cde061854509ad3ca60cf83d69e03268425985b917fe26d2347c9b50d1e26a26ebc02b12d91d2634e874895a716c469b488586fa221228cc4b50a312b465688ad31479208e17880f101de375a3eac7d5104512963ea84a49ad729746b54ee9898a3f623e6c1370f990ae601d82b89bef0c446fb4ed980ae3ca23fec41b0ff93b5e1d38ed69d9f0af47804d8580b63612442c05711092eae15e8baa9d4f168c79b4e75874e3b62736c05b1dd1389e02d8ece9c3b138c7534d77832238726a8c5311aa11cae156872a9adf0ab47364d67898a35da464c5f111911a462f6869099770b247024c6780fe359a217c44f085d2b8e1f58cba80e309bc03845b9855a150c633879e833312cc57185b30b7216240cc4cd382d6049263fc70f0c2a31f2601c02b12c6259c4b6896f127226ec5114b698ce635ba588c9bb0dc52c0e04a823493b7319c75148db9d4620f46aa8758914b030456e478f98fa25b2347c5e90cf6181c7fa860889a717a433d8f3d0c1102be19787b8805700ac057838f89a6155c1c740af80562b2454b80af0aae2c443808b69206629fa0d3cc030d0a069c38085eb13ae09ac133860f0ff61b12057c02b015e0e3c564870116e21c1453f868b0da2132c0ab86e90a520fbc1908ff700fe12346d6438f8ac2158c4eb8a7f0e06099c163c6c5178a036a057c02b152e35540578ac9129a3bcc16381a70d9e0e3a163ca970d1e01b456482c712c51a3e5b886d1071f141c37342c7865e2b24297856313ae29fc15087030d7a2f141ab826b0d2a1ac4148821f05f224e4815871117ca212a057c02b15922a5c36e8a0517ba0a4c1da8189015e1b546bf81a78d1e1a1455740af9e423f245b8852d058e15842b180af088e29fc00e83f11c4e1c0a023c23115d900ae1c781a700560c4c0238c1314361b3c36886d30f1e36842aa85251c3220ee23386068f1f0b7c17081fb01ba3fc230cc9730c52249a2a8c4bf16050d6e0f98cd286b3186417b4047871e069c01583131726286c7ce86cf207e17cc2be846f0c0d00ae0d3838f0a1a355401585b11826011c4ae888b11fa26344a4891b05fa03b482089b918e622044ed87a106b20d6c3e88ae51cea11642a8427b9f9e263a023cc8d18fe304c6aa883b0f1e236c4a888a51bda24dc4ac89091036030417e80ed0ed21e843ed810301d609ec68784f703be1d4c1068417008d1e3e6098c7f10763f3c2598d550f1e2514483881b01da1f6c27b841712751e3e1ae84b318260e6c4ed89170bbe1b343c78df3023624347c28a5b0c5224124edc0c105fa276a7e7cd5510e6239c458893d20262624805890f06ba2f0c17e87a10f461e543d5881b10960ac45098f2f097a1c5c0dc822f0b2a165c4e1483b9076257a63fcc131aaa1b7463c8c7f1fca1ba4790801500263f3c00b82f9195a1fac00f902f101500ae01581a7071e41044dc8c8d1362177c77050418dba2f747908fe8835f06bc4c7402b871e323401541af930a24f4809890f15662bdc5e1402b834e355401581af12aa37b44af89590b0e12220d7c38f034e355401581af063e1ba436786d1202a0a940365015a09214942938e19157a181c21085f30d862eec14986b0835f06bc0364fd78f422f0a0d7ca5b054a0c7436786d1209214942938abd035e23a41ec860702ae17ca015c6dd17ba3f943748f21075e0be418f8fcf002e32b400a80130fd63c44015801e834f069c4b74c8d9fae224a1c5c5031919069e1c7838b034e405480c894d204f012481289710736258c4858961204e248a812c1f9062e406e6698223844e088c14d8216907726cc2ef883aa033140c18c86eea02b1b7463c871f05260b641da4f138b9e3c4c29441a78716069c1c748938bd219cc30386091c32224a646c3210ddd069e6aa8c8d0d9e1b447c280e10152069c4a689631216258449c8e3101da0bf421141a78a061bbc190804b0226069c0d085f30272181c00d8e19006214927c2c6d10d9e149c2968e3b1c3239ae3448606991b355437486e705f2140c4a689631216258449c8e31205d2cce50685f304ca1b121c5c96f16660e2c1c78d75191a25544af85871cd6287c7da4c8d871e2ccc1c58d7512c6323425982b3202935d62f486730c0e182470c81fb03e635d2646cfd10a861b5c2f485eb0bda32347c286f910420c641ab80c905c12cce1c58b33071d40564d28e6b133e206c4244b33929a01b44b18b331faf17a433986070c1238640fb81ed1ae90e2e1c58a0b8dba29ec5a1438b929a0e3c1c58e311aaa1b745538a050d561aa45ee86e9076a0c840c482c70daa12c426684cb084201d450581f1035a1b14330868707de14bc37d883d1fae1d62804c1f314153fd670c8feb9cfa32d432e4fd18a8625c42598cf315653e1648584b312d625c42ef8587112d32361598c8c9ef7255474c895f1d46161c41b8a2b114d2cce6aa8c8d16663a8a646c83d106e28ac7358e97191a26ca53ec96312ce150c7bd90510bd219cc363860707ea29f27bdc5431fae414253eca7d1d4537d60af819287172f7436e838f0dd2)) (q (ReplayFast.packedGroup 6 0xc4c2cd86ef1aea17042df84ef053a0f5c14986c289df1ac41de84ee814703c405144d389a600ac2cd857f09661ea455185d712f218b476547a9935a26042eb88da89a7261c310897287c70f8c199893d005615fc6098c8d1aaa25142ef8ff087c700ac199857f1fe624f42598c13112e241a199c94d06660f8c015859b2032409a1f1cf3712c600ac2cd83e28667300c015859b129615fc551893c840f0664199898b128e268425987a9136e376c56d85d50bae177c4d489af09a626d42a18ab519e61f6c103870e95b70ccc3d489b712b6376c4c58aa3896627de1598bf08f531ea41998199128e256c4fb8aa30bbe303c4d74ab58a861f4452a8ab519392a8e4c589a112b627dc56389b50a8612cc159881918661f3c1fa84d7016a256c4c584b305661ee43d088af0d9e1b4c305860703f207ec34389311b42371c10682e112320be457749f797fe0acc4d485d7131612cc4d089b50a8630cc1ff897c915f22bc7908b5b1ff636e2457c7231e423fea3ddc1f920351ea6199896c889b17a45514333866606643dd844d1f3e175c2ef87a9135635d44d847a983320ccc22687bb0f52175c7cf86c7115e255474c895f13ee255a457c199066611343dd87a90bbe175c36388af1aea25ec4d9901f133d22be4d6899d07362a944bc47a98bbe175c6eb802a889b1eec3d48a97089a37b44aa895d1d32257c45789f792a2286c3678cf31a4a35d44ac48af9a96257a226ca970f52113445744ef8626286c35d86d30d0e408c2f9444d889a00ac3d485ad093a124418984ef14361bbc5e386bb0da60a8c3438dc70a0d13be277844d00561ea42d68495093a12441898a1b17221bbc5e386bb0da21b4c15185071b8e40ec23985430a562b046df89ac889b13bc3d48a97062600ac0c8818f030a0f4c1eb8357089a22be77089b8889b0a94015857f0966113481d804b0a86044437c80b515bd1136259844d112e244a226c4b30a861be441e883710821f4c5508a2b0ff22c2c5f9844d0b6a03fc45744ef8f5200ac4fb85ad131e00ac2bf90130e26212c5508e85005615fc4c790130e26212c40287a305662b6c4c38b69172226247768a1909de0bda56dcb911417188c49349f7862606440c283d7054a1862445c62912e51ea601585a50b4615fc44587a91e02202c25988db856636423ddc02b126e3dec2d185a51e021dea199c94d066606643dd8939152e258c2eb89690baa259c7e8896e8f7700ac2d185a50bbe3cdc2ea896b192e34c2199c94d03320ccc4b146c98fb616e63e88a550f722c144fb433380560ccc1f1c57f096625c41f18d3486670ccc54b89388667282c4a084b31292150c46d4199866606bc4c5895b033216742cc8f0f0d9216e42eb85df135226bc14e86730d4e1af22dcc57f09662fdc3ed8f74833306bc4ad898b0a1a16e43648ac91342230c47c8887033116e60d7895b131612cc3648bff134216e44da46c9835e25b213dcd8d1b7106be19982c9035e1eec13d85d70bbe3e7213dc59b0afe3ca47cf86c90592175c2ef827b0592304c56d8c8d1d852b6e02482c9135625e448a835d1d961f6c3ca8adb14a624b2794c2c91807175c2ef8969191a25aa3ddc3330afe3ca4199857f0f762b246014fcf9f9e1b9a531c3230ddd1eee1568333035e166c2bf82c9180609ec53187ba9fe312cc3ae8b550efa105c5f98fd981da2432531c59b0afe0b24601827b055a304c53184b30eba1ee45aa877d1092105c7dc8981191a3df2531c2ad09662d545318417121909ee4c68fd9130e3234609827a9fb3304c2fa80490c32294e18e8a531ad13f3e69986ee871f0a6c35e41af866606bc16485d70bbe0e3c7cec957191a25621c7cf9d071e0b247bdcb9100d93b0e4d8835d1d852e4618e82a5178e16b40c88b90871f3e742eb82c9071e255c0d38f7b12b929f665a8658871f175c53e81a7071e0cba53ec2c912d229f44b74f9f958e240c1974dd78b4a168c7808dd69f3b16942d186dd0bbe175c6eb8f3d8d5636e4142808f8d86023c35e4f378bae25a26ebc013002e00544088c0f0fcd325e36e8dd71b7106be19981af192d34f61d68d3c835f15fc0d78f299bda3ed424087da8f53168c2d28f011ae506be1648ac90afe06bc79482ad0f521eea794c31f111601b41528bc70b5a0644794488b8b4616947808e78835f0b24564857f1e6e222c0d749fb95ca2472445c88b1226268c1ae8b1a91170ab479e888b11fa231c4dc891b18e627ea79ec4b30b713cde2bf85a30b4a3c043f58e7916360d745648d3a9e031b741d68db89cf3004c00b8e789017004c00b8015101539e600a801e992f325c4a64dff8bd2375e3398dfa992f0ccc2bf8c03855a258c2598d9112c11eee6ff897e8d83099c36047a9855a12cc2dc89df16a9106625e841916a90cce01583330bae177c4d789a9059232321cbc049044d0cce6eb839700561ea44d48ad1005626d401587a913520b24646802b1316256c15684b30eb2212c40c8837118623e444389af0f7626dc1ae86f719f2328c653866b0cd20cca3ddc3971bae00ac4c5895b055a12cc40c8793106e0d743d489a9011a246464b81ab0b9e25f473c84930d6e3fec1eb8629063624c23d4c02b0d1d1dde40787508d1f18844be44a38ce61a8c39286571c323e7a1cbc02b1316256c780868f1592268446188f9110e) (ReplayFast.packedGroup 6 0x250c4d6892d0556161c17d87fd07ca2c245b786a10eae3ee476a87e30f4e318a040cac9054a0c745c886e9209227bc54686cf0da21b4c46d8d9d0a4e016c33c836b026a3d147b386bd18e236c47dd83950102008434a858708021c5200fc01b0dc2081c56383fb083e0da418981f303f6286c5c986cf1cea007c7678db9026e1a1c56a86070d76101c03c86b0803f07ec0f98b69089a19cc1fa810d0ff61aec34a87cd102a2074584884b0fa6327400f87e71cf1207640e87e711e1205640a87e71b611f3640f87e71a7518462a185870e26276458545b98882380429543fb80362b1c370820707f61b741d58b051e02352c5c98f210e4633d418f857f1a7623c43f5854313c90fee00d8ac707f618442dc8985127a2624493898f1dda0aac69282fb0b0e212c24487a3100a216450c45b9a07616e43e686cf0dd21b9c18f85068f9b150c2598ab519e61f6c3e685870f591f365708f7d1301184600d8ac7054a0c7452d8b910d9e1b4480a45b9896625244d882ab0bbe1d743be903887f717a45b4867311260a94138c4210d89069e3e9875909aa0adc15a83fa821b101c7198f468037258c37082071b2209c408681a7152e006c4b7896712d2150c75986f5106e28ac4f68d2512d509c60d3834304e2258a1a1c6dd162509c60d38a9700360c5c086896709660cbc138896f0a8616e4424834312e109c61388eb312dd0d0e5a08611161109c6259832f133a26b44d5900d0a863234584401b8dc2081c0d380f31b22006a079c2bd0be2091c7178dcf0d4a005409a83531eba335200dc1a70dc2081c15e801b0d9e375c138889b0dc2081c0d382bd152e006c36780f31bae0d0c6c78271026e0eec0098e1b18960d3c24880711d7d0d0e13882bd176a06444228357168a02d46744271826e1b545a48d230a5903ce00d86d50d9e069c3708207057a09c46eb813701e6226c122852d0876358a079c6e1040e069c15e810d152e006c3678dd7026e0c5c07983bb1c363d441a7852f0afe0d5c4b183431b8a02d471643438daa175416e80b301ca12cc5f987db0b72412c4d540f38dc2081c0d382bd00361b3c6eb8137062e1bb436a80f30a0d006e0d38a97021a1b8410382bd1c5e0d0c419801b099a04dc4598d6d00fa03cc3e680cd19ae371c7c88a6d035a411c6bb4cd7857a38bc459807d099a04dc07987cd016a335c16f843b06ae33a67258ce8953f12cc54f43438dc2081c0d38e2f057a2a5c18b82711066133409b88b300fa03cc3f387cd1bc6335c05a83570cee10ec1a18e4b8a5e258c716cb0b0fa620f471648b3826e0eec0098e1b069e01c478647e7826e133415e807d01e61f3416e8ced176a1f9a3e6c137099a02cc45987cc81e7032407980b290671b8410381a71c5e0af46eb88210da239fc4194e2f8d4e09146e748338886069c54b86e1040e0af4725807d0fda3be4297857f176a0d5c66a846f106610442798e2f0fb5392e00b83bb1f8a01647a34dd795462b7c03b80751a61371e09b82bd19aa0b6c21d80b3116614b26b6cd1703fe09ac6764d23887633523f3c137099a0af46ce8f510a5a0cf421d8d6c821b1b841038d9102191ea62d28fe2821b1b8410381a720620af43f3810d1a461ea436a85eb0bda3bfc09b8dc718961a240fd8d4706e235dc7258e1a9b8f0af4781813711663b3c16d80b28f530af46df87a9003a07cc50680591c6e0dcc0978d6314da09041dd807d088e37e23d4cdbf0f5236e26dfc05703f628326dcccd500ba04bc7674d23821a069c3f386e1040e0d6c69187a90d9e141c3764d23857a335466b82e103f6037476747a98d0e1ea2316c1f90f5904363708207034e18b4343831906b60af43d486cf0dda043462e4c8d8b72212262ec923180318a44b0410d83f240940868d228f53181c23187a88fcf1b8410381a720620af42f48b69089a19cc638860903e607ec3f38f4719aa017471983bb176a01d426680cd0f991f9e21d87a9880e11bc67488208c5b0c640694615862e3602069c2bd19aa335c17081fb01a601720d3c62d0dc2081c6468695034e18543d489a50dba3b145028f210b4a23c23d4c6950d2e30044cf867316d2182463886570cb223c412f81350f52374426682c50fce2ed40c78ec08c2b1b84103862d191a069c4b1896f1272364446f886b0d2a12cc4b885870d421a5c4b585e90ce62da42268c710cae196455a8d3107ea1f6c0b487a9193a13cc04887cf0c2a31741578818991b1b841038c8d1096259c58489711b231b747628f211f42363669885a50e4535d6625824a991b258c259862d0fa624e40d38e9307ea1134646896a9a971b747628f210ef633d62d28c9787661c8a646c5df1ead2c1636e8ec51e422c1473c85a517b9300e726870097ff0ecc09a8eb700f616947f18bf788863be25f8c4430cbd2c161d88f9a8c5b1b841038cc50c592b7e22086a5154627e403c462d927225bc4b1862d12e225a456f896695df1c4c38783950d2a2d6256fc86b11be2b6e2008b090b0e12cc3088ba0954717bc67a462d8dc2081c36e8ec51e423ea47628bdd07661dec3168d3a91b711047ac8fc48fcf01ec09a85270a5a11944158d470afa0d4c0b187cd0f52111c00e824a8f53110c12380748c5b3b145ee8aa71bfa0ecc19780131cf2005c15587e710223c4425986631a9913be015859d0b32))) (q (q (ReplayFast.packedGroup 6 0x1ea436e84c514a60b641a18d8d076a1c740c4852d1f6220ca16cc7a91486294c36e903d0dd20c8c16c87230b4a319216cc3b50e3a0b62529c6dd140a1c842d283b49487290c36e8f3c948713142a990290b362bca41cc4c51d22324a3d4c7a90dba3c847808a5b18c91ea62d283af17b910f6296852502b210f21f7c1350766169403d807d0f521fac26582bd0a4e0fbc6a38838941f3e2c0d849fb87761faa449c07b00ea0b143f5483b965a1c3a415cd1706a51fc63ed84f28fd735d41aa46938b7e1b9a317c9fb131d13be11f86790cb1107e09b841f13dd0fbe41583ef09a701643f8441f9fa6290a1f1c2ab128500ae00d80810b3600ac36e8c6918f23c847d04333882e2e82147c43708e906be47f8ced058601da07ac5eb0bda01da06fc5eb0bda01e2045c2c5150d020600d86e1010206bc19983e309de134c40040818036022c04082bd083e0da418982e101be304c02480dd06a60a3c68b40df86d2107c50d8c1303e607ec36880dd1c763b3c2958e1908990206045801b01be0ea41d384870036304c024828f01ea12ac2cc83ed092e02045e286890be638ec0d48caa81eb03d473c43ed8956166436182a3078a38ec2e740f58fd6202c3bd8f4901da030417e80450556083457c40df8036022c07a8487053a006c06f8a81051a36547bf834d03521b4c2f98b990dcd03d600d80f501160fb4243c0e320790fb600d8c1300920a3c44986b10956166424b808115022f146ca83cd971617ca040c2a31c76173c29283cd010103d6045801b01be038c2b68c1301ea3d441f680f716f6121c25586c30d760a8c71d86931e2a10cc41d43ed81ea2d2424384ab0c5e1aea07ac5990b3a121a071ca530716012206fc01b18260124147889301be12b46ca80f50d7a038c15188251a1a07f207ac4ad1b2a1a242f986b91c7606a40978cb302cd038e30783ed0c11037e36186bb05461a1c2f98e3b1b2a06a409781670b9e174c1e98f3b01be03d4507859901c50a3e18e828f1ad1282e389873f0ded23ee36986cf048a2dd241dc0431c9d18be76c8bae8b7b18844b444879e923eec317880a871f06b412e82670699022e0458d7e851709b410142418da23334293408b8036022c2cc859d071e121c69882410b7a1f5c142828b15021af43448d628b7b16f409780dd0be6389c02e84ad156e2a022dec2bd14da0d5466a8283150109062ce832314c61ba42df82410fae0a143614487871e006c045859d0b32140c80c86e711261b3c3688c6504821f5c14286c315021af42de85f3025e14ac70c8447003a23b2120c6d30d9e15b4120812f141a3bec47d42418da61b443678c4d06aa1564120852b1c3223b21c7c01b011616742cc838b00924094698829b15020e3c2ac812f090e0d5c47f86d3058a1b9c06f85c102cd121e00d808b07160124812857f0716258c4858b1b1271038633985e918e1022e00d856d1076121c03f84ab07763d4450580e1011615542ac8e3b0be62f245e2832304ba099c73286e8941712ac1c5808b0ab238ec2f982a11789022e2e78f410116149c0ae8b9c890f006c41d8c8d19ae03846748d31090e15542ac8e3b14862f22243c9ef090e282c0f981fb1a4508de4f78241046e348e78a8076890f33541b984ad090d33a6070856d064634c453186e90d9e1b443698f85025e17cc50686071df6209470c834d0a4a170c6d940e1809615b428190190dce1b3c36886d31f0a04bc05480e10be6283408986071df6209470c834d0a4a1f5c1dd82850b8a1b0a66bc01b191a0e2c0248d3105362a041c78559025e0fba1c7c29b0be601741c781f71a720882646c44d0ce638647ad8031081a12b42e485031e2520ee00d856d00fa01ec09a8f850dce323441d86b10ab2170c2f986ba991b11345a28b491c3200c46fc43ed87da1032632c80b18c718a47a44c0392fe2fde314893287c70f8c49b467d8bd208fc33e865c97bf39ac303846700b90236155808c979307ec7784b919c7636725a4cb45026a3d4475b8074968b01ec03e8bf6968307ec172483b826a3abc2938f3b1c321b5441d4b2986421bb2071c2c5026e004c05988ff02c2038a47bc883117e23dc4e84b0f90fe22ec47989d0960b252415589490112246a56dcaf7114d282e15e8ea5025e23fa16dc2db11fd27662f68d2691ff3e1c1a948db8d8a1aec14381ac9167198c4a24859858623fa422c203044520e61258350906714b46a98526903f09bc1c9410d9f2a300a040c6d10dd1007e5ef86f88037006c3708207003e043415e841f06d202041d583431a2e0d3240ecc6507a5020600d86e1040e020440ac7550c31020600f83fb021a006c18986e1040e0af41b482e1016a39d420f801f159202043f3834d072a3d942a18b0b0f9e28ac40a86210c22260240ad00d161226b23f3c8391a2d020618982bd06d20b8405a841f159203cc7b2854301022c2c68b81ff0f9e0d3433c8f9914562f22086c01b1592007c3708207021a1b741d58b051e023c843918cf51a7615fc7dd88f10a861c5637f880a821b006c564801f0dc2081c38a810d07f726743108976821b3d9408683fb0f9b18844c043fb8a86161c1fd410d9286150c43f88bb135a04341558587054a0f945878b288e2b1d54350ca0b130d1006311892a87f71bfc49d898111c621bc56d410d8a8612cc43f88bb11e6) (ReplayFast.packedGroup 6 0x182432c8eeb1e4a08e465a48bd898a01f4579855f1b16156c5d78bf501b61afc12e826704ca273c5918074887b0a6c410800d0d460a64472855f1b162ebc56b8bf5098a01fc220843d00f2196c45e80d1196a39ba579ca8d0a4a149c21d8129175e399a14dc00d0d46208440f85e90ce62da421086090cb21afc65a829b104920e600684c510722b5e410800d05321a8c4728a7d8abe156c5d780db0d7523962628a8d1cb63c6a46eca7d0c1120e675386cf1e41208616c800d05321a8c6cf868300b619e427780db0d7e1b3c1508c150e4d1fbe2f48e6a8d071ab422089f90fdd10662628f810a4d0cae2ae86831d710a6614c859b0b460b641958c6516b50dee2f0841886570a642cd85a50b4620e213bc22904ed0a6616c841f12d9084e60f840f0cb611a41094237903e189431385e90ce62a64492421385061afa006c4c5042600342a985250f3a0b6411b829912fa22bc7f2882106561aa4738871b0c523f6c64988dd126212b47b785768533003411b84c50426154c292879d1fca0a6419586a91ce239547ed8f1b095a1adc09483af00ba0f541bd88dc865713142a985251f961c941f688e885330eac09a812f1d1a0a6211bc2d912da1314109800d0aa614941958237095a12ac47484471e2e0fc458a805c86570cac2628213001a154c292879d046e12ac4748fcb0d5639542e684ff18310cae109800d0f3a04d426285530a4a08dc25684ab088e3c141d88ef6846f1e742a98ead0b9e13fc7a0400d85b200344be8213065622bc3698821046e2b5c6c5855b05460b1c13688e50c5224c256bc4c50a4a149c6908e1d08c6139c5e4850a846f003416c832b12fa251c11b855f1b16156c15182c70be6291631089a8846f0b640068213046e0cac410895b1fca26d426285250a4e2b5c08d8e811ce223a41ca848d148a3702410c2d9115e1b4c7f283ab0e4a1aa47aa432b85b200344b642378426400a006c2370ab600346c5855f05460b1c2f9881e801b2084109832b046e15742ad8d8b15e62c3441e8a6f001907d615081f5044d003637182f9173a003436b8b159b7e207a586c55b1b16157c29784c51ca61be46df81fb0bda17ac1ab8b2316192bce11b855d18992af62508b14904308dc2ae855b1b16157c297841f0546313416386610be62e6437a441f8c4a2582195c2370ab6362c109832b07560a8c39287230d521b4c06d8f270d890cae11b855b1b16157c16c8abd09ba138c20f82bd19aa389c5798e2305c20ecc05481f50362012c195441f846e2af42ae855b1b1614bc10984c513de3f7c2048b2d104204dc20f90350a5a123435f825d04ce33b255ec2d9046e15742ad8d8b0abe14bc1098abd19aa331c7ef8ee90c1d331e77286e3173a0be46634c998092088255ec2d9042627bc7ef8e6b0c1e17ac77d81f704be33b42f68c9893df26ec379cee50dc508de16c8237098a084c293852513de1bcc0548ad71c3a23a47408abd09ce0f0415283c50a1632e6025811095af1314109852705b234847e188dd95ae131429387250d52395478d8c9309ca04a4214810f1fb91bce4f782d9046e131410985270a4a1bcc70e8c1f1ce223a4231807d091a139c28588dd19ae1b3c3698dbf062a01740d6812d0d7e181465c48dd93de1bcc26282130a4a307c4748ad711ba335e7f38e7291bb1b3c4dd86e3105225bc46e8c8d8c4a24ea46ec9bb0f2a29544a68fa311ba284a379c2d915ae131469089ef1a1a324c05a896f13763554371882914aa1e5472986f31f4927be26282130a4e14940978135191a27bc1d582998e4a1c8c14c86cf17bd32362628c1f1c1e3af42f98b2d8bda07c430449ef898a084c29282370a4e04d4782812f13de2cb477e8bde965b13141098525046e149c09a812f053234c4219848d00ba40f415086c2903f187c312897885331aa4646423784263f9416c8ad7098a084c292807f11d201ec2938d211e361aac03f83b1025e08dc39386d3069a207c1c984d305322cb2109c59b0b460b642d28ce50b36168c2d288390b36168c109855b01b6362c2af852f15ae3eac35582990d7e01c42f9826d1dca1b8c17c8b7b173a035c17342138b3616942d182d919ca166c2d285a3042620e66328cd684270b6441c8ad70b3632cc6868e1d1b92102420585a50b46335c2cd85a301b6345c33085f30c0a04b403b821302ae0afc172421392de3e9c37182f91796084c14d821e9a2f1aac35d4d0d898a324c2728e610a1603540658eff17bd33a630f89aa9073166c2d285a305b220e4672cf0f12da3196355829d011d20e66728ce90e321b4c367859b0b46131421086bb0d0e17cc0978c65107133a62d1859b19ca1c6404785a5207a0a6c66b4ce58b4a168c5b08cd78c4a202a659c61f12d132363558c798c3e3eea632c5a3025e058429588ff150e111a626c62512fd2f266d08df6862b0c546c04b9d9b361b8a5ccc83d14de2dee3718f330c563922596c0db0d7d2ca64d789a90cc626d2579c2bd1c460dc412f8352956f131479a4a878b46169400b4a538a022ca23f7c4c50b461ab422087ef0a5a17bc7c74a438026005c01e47a9819613a238ec50115550ed628083228687307c1a1865a85b30b643d486dd1e421a8c55385a50b360ed46b8808e876b1ea462e4343983e339432f42d98dba3c8416c850116850b663d48d911486)) (q (ReplayFast.packedGroup 6 0x1ab45e789c900e227847a2442f84f606c401080df001a11ec3518b491a761b4c36886cf16ea08fc6ce87b713c215f213dc02101be1a8c39341b181be00847e440df801a06c410381b101be11ec01083ab115e1b4439286a90a8a3c3a0d8c1b10ef6037c23d850d0f3a1f9c40f842f133e25641598c8b128a1e3c49783030dc631f441485d504f510be21786e30c4e18942ef82f909663ccc3c78f2b12560acc2a188191a9e30cc3e788370cc20fd458586f90c0e02d455d4589838a085a217c4b31052209c41887d114aa20342d28a9d0ff2299c64e85431ef21c5458586f50df219a4335814d0e5e01443e587c70bbe206c2c28589055610bc4e087b1045e1a6432247e7936225742ef82b318fa0c0c17f861f126625243c789aa8f3b008423d800d131a37c44a8861f130e0f8c1f7878f854a0c3c518835b042d0f8e00682b3127a3cc41ae86e3170620a4313866114aa1e543dc892719b61be450984b10a5e074c2928e710c1d06c600680210ef6037c28283ab1ea211ec3c7879d0e461c9436786d10d5223741f181b10c0d0f8e1d587250d2a1c8c36986d1001a0f8c1b489c7069a04bc3f38cf091bb0034474852d0a4a04bc6a143e38a8612cc1978b7b10521f445858a550f720f8c37c82cb12890f8e3dc8b4f07c51e761d5847b00421c8c39286d10d521514478478f875611ec01087230e4a1b443548d3b0a8b04d41208833086e14b2282c75507df189c49343158e96179461440ff85fe1e7206fc96d001a1dec06f896b12c612cc659896f0bbe259c4a685430a8a0acc330878f1866276c76483f503f2183a06fc00d0ef61414659832d08f600844b3896f12d6177c2a180ff05f226ec6cd8ec906b61eec15e831507de290c06986cf0daa10cc06f40ff91be21ac371878f10520aac3e88a550df21bd463d80fe907304bc7ea477b959220e22c4c827153a16243bd8ecb094d037e36d80df0a5922f612f824a9073003441c8cc5040d037e09b80de907325ac6628838911b26ec44648398a0a20e42ef8a97111b355463e4839952e26ea2c2c41b0b0916962ef85a48f3b0aac63e477b90621fe44138a9d0b122fcc0b685b68e2b00ec01b8b1e8b0b16145cd45a592aa12cc14b45a392fa0ffc4d4447b801a00ac23d4545a03a25ba23dc02108f6147e7f2896c88f700841c8cfe5083d0a26694896a84f712cc55a89551a52267a0d8c5f30d0e04bc12040ff8cd21ec2049ca0d03ee0172019c589190d00be0e482028043003401585a50b4600bc00a8a87002623c4006857f16b603fc69d8f11001a39e400a8013008234c438a8fbb00421b8c31382ff1e921dec1528a30804300840198829104e20c43e887f9193a2c2c2d984a104e62a741ee809310223b2c0d842738d46315211bc6e30c4e0bfc7a4841d0ef506c6259882910621f4440d87f9193a0ad411c87c481ff00bc5ad85a30b4a34c45638c78805f08dc01784d9001a081c07f8903075a1abc139857f096609ec14e846d0d7a1b0c14784a105f21b8c4138831153a1fe45cd8bf3184a16cc2a181b081eb150c2598829104e20c453787d1153a1fe45a38b0b17362fcc61285b30b6a11ec07a427b805e136400682070c3e303c4ce40a3896620a441387b9153a178c5cd80a317e508de006802f09b2081c607861f130d03fe00680ff005e1364103896312ce25344b78c8b046e24e207fc02f1afa1abc13d402f801a00ac01783ad0b46003407f82070d560a74457846d0d7a1b4c6ca8f271d763d3a07fc00d005e0eb4139857f15921aac14e846d0d7a1c8436186610d9e1b4c25080ff051e0be4371883105121fe44cf8eb10b650a3e1e883d71b2a3684137815d07210a262598829104e20c43e88a9d0ff2299c5f98b9b1d063ef440d41b18966268c20d85b30b6e2c5c0788545166d03fe4c2898d01fe045e371861f05f20c0c79889871b02249a07fc829106229543fc86f70b6e0d5c47a402f801a00ac01740f582da03fc59b402f801a00bc0d8408b8c4a25da017c96d0a0a045c15e83b1065a003454b82c90b4a168c2bf881f0f3a1b8c17c835b005e022c1a6835501ea01dc66a851f08421a1c203828e805f0ec41448283173a28bc017479d896620a4413883114de1f4452a8a9d0ff2299c3798e631d06150c64e8b470df21bd411c87b08a0b00344b14117801a045c0d8c41f040d045e4b68b1103621e7400681170afe258c4148827153a1414379479d8d9e2d82282c57f09662ad473141b192da003408b857f12c627bc4dd8f231ee61b8a08bc3b10f3a330a055c897123100be0258505022e06c40a9815b02ba00bc1a780ab11191e764eb851f14011bce4c28ecb12ed11664b682f90de50cae7478f24860b01f42208d4885b30bfc18289068273016421b807502710a6e0f98cca85331b3c391423988b2114c2d9400d90720034351832b05360a6416c84c50aa61e7474f89c9151a2bcc38f8fcb1e1e1b3c72d8673047120e600686a3065620e42f4867316d2108432c86090d7e0a0c65a4839801a0a6435184c5107201f453e8af28d070eb4357872486570a6c14c800d05b2367c26c8683065620865ff8f0e85370a6400684c50536154c3ce89c9151a149421d86a315e61c7c367843d11ca19cc11c88dc887b13bc6cf429b853200343518821053622f421e85e90ce62da42268dbf144e) (q (ReplayFast.packedGroup 6 0xdc01c8d0e84ff1c3c13f871291e30c6c53448e58dba320c69e80a10b3e34fa33dc5e90cf62376380860708de2aba457cf370eb1228e7f38721093a1c8a09ec07d027a4082238c4e509ce11c42bb442f86ea1c14451842f0aba00aa451c3750e061c142398b3f057a00644518bd900ba2eac0528d849147015c0b18cae885f0dd4381870508e62cfc15e8cb104c62db402e842f02c6071c65747cb86260c5c49182f911460dd451987ca91473b343f187a7121603b44a682b300e5202e33486f4847308e426a447d88fa03a659b85b48143202c00986251e1d010615684bb024203a405b82b101421e6a01ecca10b222d2a00bc7d307cd004e69880131015005655a87da8027010400b8015002600f45248c628f7f13f437345f7982610a42c4c3130ddd14662c4822688db263c2a189b8829b0dfc51940c591d60034480400994aa1f4425a88890dea135412c814d08b61d1c39a80510ec61efc40985190012031416588a308da1ee2004c009012e17da28cc7d1096a135422d87af07fe0fe433888a3018a025c04a87b90c721462451c7d109aa116c53582af0e51120e00480950a3230fc2418430911b11bc2bc483989fa30ba419c661170920ae0158b7c9043326c3ed481794e226e2408c96f0fcf14d44b247cb857a330c1ba870314fe38dc0ac882a8f7712cc4c247b79d2e00342d647a98cc21bda0d8c90b036225a23cec353069a06243eb478f872a0d343bdcef312990bd65b38e3505e91cfe45189b88e2b264c4cc866313291a0e4bf83ff1355190625688da8c27212c5508ecc8b5b12cc5bc45a992de14ec4b145a58e5625322d1cc4b1a820d3a2cdc83d0fd2227c43588df0a6a12ec28b85150a3f1bd437c8451028a1ec226cc50109921ea2251c20d1a1d124e0fd805c88f735144cc89a30a622632236cc6f0bca19c2157cc47055e19c42f387b88847257c4aa893717722422210c18f07d9103670486e287e71b5c36c83f287db16a400685ac87c70a442364391892612742e8430586262cc208cc0d9063214046c48118850706b4141828506990a7e138807f050e108435d4271978a09c2134c8a70e7e3a8a0ccc46500b900862d1898a801b00340158020822f25a448582b303610086010859b022e0c141f6829f0042166c08b800d07c611ec1c88199128e1b4474f86d30d9e3fec34182691e1d0fb614f896c87c700842cd81170d461c7a1c8c29f022e1364410430580fe1ab41c88304853f045c010859b053e0034351871f0d9e128c40f429f8042166c351871f19121b3c2778b9084d300842cd8fef03461a0c0068da107aa0f4c14f826504ba09a474e83111bbe273c01f80dd03250e4622086ad0042166c4fc8e01172214b47af8f8e8483049411a41178042166c12086a90e4a045c1f68fe6822f00842cd8241022e1aa439283ab12d9090608b83911e1e090400680210332251c4b68ffb03462a4411bc9310c5225f208bc0210b36045c11b86a907da1c92181c0ed05e6184c27b4237846e00842cd8fb3022f147c11b83910042045c38a896b075e068c1f182f906060f5c152892e87c725ac1f18627125d0f8e38a802103460ebc4ac82b3001a26241528a91033e3db44a2891701da108c4bd4117846e0e4408b851e827307dc5064117801a00842cd840d0da204e436986cf0c82045c1d781a31d560f8c2ef8e2505f20f5c35b82a320090f8e1f182f914d23caa1f1c5a50dc504e6010859b002e005409c4117801a254473c8eab0d2a003408b800d1be200842cd88290c4e2d3c49389870f1e0f8a320c94d12c60acc2ef8c7d111a0be47648d8119651036206841f190635cc02080150566290c2ef8c7d0c4e0be45238f48881b39e46418962846f08dc1c882410ef61c5211bc77b07220904698840d105208dc40f440d8042166c1c882411a620eac39286950e461b44367851f001a005c2ef8a55101a187c3208fbb0cc2181c800840c8ef700842cd84ab1e421aa435d86c30da209a471d85cf0a4a149c0a98fd48e3719a4335874a8c8300842cd86408e2b005c00980151021147e1c8851f001a1c544c687e712dd1c561c8851f0042166c1208d3b09563c8435486c30d761b441348e3b0a4a20e429342418042166c1d9813519ea090436885550a4d147e28f847b0722008463a8f3918f1147e010859b08f61c8c2ab81891bf2280c79d43918042166c28f80210b360e422d2c4b31052206c15985458c4a253a23dc6d10042166c2ab8b70833f067c7d64021801a00ac010442f9c6e3a9209cc013106635240098139088d06c64b589eb0bb2313a086c1351065037e34486be8043003408682070362037c010847b021a1ab4182c71f08821b3c3688fed0cbe0c1400c824884f704940dc833883630034010847b01be04340d88545085e169438a827b075e35cc00a88f11486322c3138cad1e920c3c3dd471580423fa474545a59cf20ebc745454581be10bc2f4800d036204344b1896f12ce253464586271272248c3398a98885f11ec659827b075e31e213dc0211d16037a086c0df08f60084006827b021a2084356844113f23804701852d1a8e04bc09b805d102e17bc4f0427b81be008413d85450d9e1b4438d842f0882390c32f454581be008421786ad088227e47008ea70a5a1b5c09b8ade885f3f8413dc0df04f61b3c36886d3085e) (ReplayFast.packedGroup 6 0x92c377801901f6159a0d8c1090d1a2db44eb821b0cea2b3c14383c71a3215d452d81b10c27184c4b841b1821219d43468b6d04362b3c1e38575050e0e1c3748d5514b6346417c870b0f6e0cbc3dc87db1d9a15fc5ee83950361170e39081910e3d13ce05083ed0d5628121e5c3af07a90f1e10d903c8713064439043878dce04243468b6d043619d45678a7a850f042453f81630d1a2db44eb821b0cea2b3c03886d30dba2df410e82870d861a54084868d16da275c10d8675159e1b7481e85ad16fa086c197852f0aea35543ac875d027a212c3be871707363ed2143c1090d1a2db44eb85ad043619d456786dd16fa0cbc3698a7f02c6057c038852f0d16036c03f821d207a15d409e8d551c5209343ac83d50f1e212c0f5421d8dfa1f2c17041eb8dba2df472e871683670e6c7084111862e0b82084c8dd0dba1b4c54787010e060594297821b070e016c50190450ad615842b7846b0b5a1aec1438389142a10bc46d83170dde04f40888a0f036601f408486b11fd60b8a09ec95f135a263c159903682231b7436986d1085e1c042b0856b16fa28543bd86950e2e212c55087d3062e10bc50a87010ade15842d6856b16fa280c38181650a5e13d427980e508222fac08880b51616258a088c28705c63fac0f5821d0d6201d4088813c87131aec34a85ad0dba2df4297821b07122e1c1e382a507961bbc2e189350c4626b22e1c5c3128624b44ab82fb041a0e6c7058b668b8735542eb875d0f7228ec3be88490e2e404c26b80b509ea03942b3ccb90a0d0e260b288db0aea0e221c3c8dd0dba1c043818165043601741c38a3d06f2099c3bd86c50d7a1a5416385670aae170c2d686ef1a6622bc425871718da2abe2c88992915f355445748dd8e021c0c0b288dc951f1c0438181650d9e237637388dd00ba099c36285c3058d2376374816500b641142b5856f08d60f1c46d857516260e2210dc685151e237436786e90e021c0c0b28267078e0174237846b0c1e086c46d48dd8d0a2372547c6850d8a2a3c34286c50d9e1b9c38085c3208a0b1a547cad5155d09c61388a8f0c112d3e36e8d1096970a741d683d6967f24bc331892c966310243064ab588e601c455a4b238d2a3412384c5670e110ee61dc8587001a252a58fc01d0bda402258ac19107d92aa62f681fc951f0a7c13281ac857f0afc160807494132dac38040cd819a01d20e6c59f039927be24e83ec93db164438b47e78d9e1b4c30a46fd8632368a0e6c5a1014106be0d788ff039a0b1616280748c8f13f47e7461f8ce617a430386091fd6209457184970cb10ede35286a701410c9e6b287ec821719cc33b8baf0cea1a9c35286b50c8e1a8c05086fd021625bc4d5818307b2188c4998ce9063a26d2145c2bd06a5042e3518675175e19cc32386a70d4a028433b86fd0306062435a86490d2a198408589ad05160c9c1db861f151e27b230fc95f076e26b41ca894b0c4624d418e8b151a3d0c9e35386a30d4a02841d48970851726b41ec83b7151a0d4c10b86d3057a1ba414589b7043e2822085c6a30cea2ebc33986470d4e1a9405086770dfa060c0c881890d6a192434a8661072a187c1db8a8d06a6085c36c86d3057a14b4145810b0dd22aa42978cab19662d92085c6d302161b9c19283230a061404087857302cd0c961908c9882170c941938aa9044214bc08581668c3f060c35a8695072a0ea41ec87e713de30dc330861f1a3e250a30fc6610c3e2c7c18e8d1f128d2c7e31186611a3e247a4f7c9570c3e256c18e8d868fcf1a5433083951552060c0c881890a5e059c6fc8cab01b211ea37ec18303221ad434a866100e237e46558357072a27bc58f8b230dfa36541df86ef0fce14041128e408fcf11ec3f34b2386e60df41db4b1f937226644d189ab0b061c5c2eb884909761ee415982ab12ba0dcc4a44b15906e28ac3888b151cf527be1ab839513de1bdc41b8a2b0e2226b458ac61f136d27be67489b48fcf34144d6894b1336263c2eb82ab13dd1bf61ca896712de1f9c68286fd135a252c41e85d70556314a588c6d50cb2125c32e4b0d8cb2197c233844495e706440504adf89e613dc2c0885c95af11bc2744acb81aa059427341158a020c6406b8114959321e44c74ac78a62266a525c353069a06241dd4575958e15d45258ac90a5e00ac2b9842f127227944854ac9958e00ac2978573085e15d452585ad1a321b744b0893912ca25c467f82ab0dfe1f6c40d89690cf625aa563c57512c5292e2bf882b0dba1c7c3918293076627fc0504575805615cc18e836f170e11cc2ba815f14952aee2c18b2a956b0d3c793815900b92a5e27e8a6909ce301c067c0cf00e9022615580889523188c4c340bf896a21b426a83fd017e02e45654a8d848e3e22543c535186a2e1253ec5e116b929c61d783ad014129a66bc8daa948f182430381fb08160172521c0d9146315a427344cd8b062612265c6d305bd07d61d480a080ef1334265807480ab247402a898e80eb01d403b4079809207d203bc07900ee0282517c6f51371289e094852a8a3336541d483d4844b140402485190449236646c8f2d1381184e3858b7d0c26229a50fc627124528062c18ba504fe12924f7c4b51a99278664a8a1f1941276e3be8ca0939325c40068964937714d43638a550f5e1bd431cc6390a29240e6c58f9691eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52e378800d0b021c5204ec5810a6a20a4413883114aa2a743fc86f904b21ebc25d84f5029616d47bc87b90a2e05b404e8747066236f254bc1cd151f0a745304a7b9af230c2530c6ab0d7928ee1558a61011928e65b081cd0e3d1ade0d186b7095a146251ac135138d28b62c88714941f19b433489a6940f1b8c5168cbc92af00ac2b5808e8d631af45e286b0925b0c7c5c941ad8b022e3a05fcaf71565025e345802b035a1bc438a8953012e242419789a70cd623cc43f88bb129e105c29d80ed15e2316c3ed82b50fa202fa345c4fd08f335a459f8629129d025e04b903d1ad225a20dfc53b0011025e19789a70cd219ac47988bb0de2140c28089d71baa254c015894f08f212cc20b8715125a255c54f87db0fbe025c3e887af100e327428a868b0c6e06fc30e4a0380da005223cc58708f2003439f422d845a2bb24ebc9d71339198e33189a70cde23da331c66b0cc62c3a4ebc663133d27362cb8cfa92af16b4619875d07fe1df449649539312198c4c3494f92f6198c4bc492d88f23ee2459c8b31285242648b86631229240e0e687248797068c1e548e19abe395c0e64801835623c2276cd7909d916ae3048a4703f607cc38e44f78b5601d2211c5010059081e2818aaa802b25344a7820712a200ac4a984b51002006c4ae853b002a304c71a89090092105c27b87db0fa22b9449b90250c52248200ac801040e255400a85071002255400a8d690dde2d0c1898c9e840f081c211831d1299108e400894f0dd21bbc36e87e709fa140402484170846253446ec205149122be2f580748f7b14d42a54207840e24822a5c58111c232a2103c629129d005618f85b10dc2006c4ae887117261ba44a78501040e2df43678951002a3b2a253cca9129d120e2db802a8807100c3de84a680d312d428b85150906048c034843083031b8c4148a550a963d0c0c0458d8b1a05bc2da40098fa20024436417d82ee05f470b48439a3e210c797489789fe139c66f80ca9127034436d468b804a1a2a2cdc5870b35084e353821290a7034454b4847898a240a38ec0d10e390cce00e8332899304c444944c780ee383a08ac4c5022904ee583815081a3131c09d407581a201d2095c12b00e904c609880748197032c03a40c9819201d209bc13700e9029e05380748277132403a40a5814a01d2048c09100e9006600c813a908b24a429d89268b5316a44b247cb933216044d1478f82a22a520aecb051319054e0ae815315191d9629d801081ef1b7469e871f0e461ab41d78012815b02b407b474389ea2b847ec471d8ad22a5a382c90b0602248a357c6dd17ba1c8435781cc8dfb242c4918c1b12c11366429889500e90c9e6398e4485c738ec193412d825a01d2162c4b30eca1b8a161c4b310c90b062718b411b1506062598a350dc5054616182c481eb209c07a8a2b04fd052e0a581510b69045606a855f09cd03ee06b83190a02012c08c8b2f022a060426c80fb108e0b042058c5f14720b8a26cc11506321404597818109b203ea350c53515751a4e03d8a4a8d17145c28a814307be27321bbc68b06ee27545b687008d171c142b88bd881d3161c3e787d10fa628ac43287f5168e2dbc13f80e88ceb1404375461381ae31aa2b5c02b09fa1bbc0158321062e15aa2e1cbdb1349023e18e8d69054a089403f808e8b6f0c5c262871d0a02035c66e86d31c0e3c1c171457580b60b1a2b5c8392052154c7c94567801a25c2278c5b70e862c5a266c35311fe092a1e3ca5b00d90a0e141899e8783258c48589391b6e25921c3c6ad0d5e0282141c28313110cce2f68dc2850f281c49c42858b062e02141c917132a0f9c4a2421d8b22259210dc9290b2224d20f5c56b147906c62668982835b264c25a8986827b12ec4ba81178c5224a2088c4bb0665042625d8964810301f403d86b080370f1c08486750222330c00d86dd1b32355410d868d0e0a2d5c08b832f010216b43ae877d0eb2212c53f83830ef606b41c58b7d03d63a143798ac7027906b608486750222330c00d86dd1b32355410d868d0e0a2d5c08b832f010216b4366874114fe0e0c1ab89631272023448541178da2139c27586e50a02012465f801d1089006e08481110e0a2d5c6cc8cc30d16086c0d684b1050606c40848a7f02221c141c18cc3022e346400d8612816702cc03a41b1835a1b9c27e802b0b5906b60848a7f02221c141c18cc3022e19d437482f91a32086c3bd81b0822f1ba417c8d1902223664661810914fe1c140ae8b5707061a2c33a821b001a08740d6832f050612c41428117072a242c391857f112d0a1649b895712aa254c4a7858106650a0e2758cbf19ce2bd210ec21d1956281210ec1cd0d262d7a0d6c70b0f6e00346aa821b065e1d743be81ad072a242c391857f162d06c608b894c835b355436689670eba1df43d38adf05e213c4766411182121a3433a821b159e2db40d886b502221b74390871f0b861ba41e0828507da06b42ba88a2822306c40848a7f02c61a345b689d7043619d45678071043a15d415281111a32184a088c5750ef616b4297821b0da604441978d550eb2212c0f5813c843b086c08486750d1a2b3c4eb8b7d16da06c453f816302be05640388283070e1b4c10e42838a5e0a0c1978b7d0b5a1ee43ed8fb90d4230cc1ff8abe85070aa46aa828311fe0d3c1a983c10752) (ReplayFast.packedGroup 6 0xd4c47f825d0d610ae60fd82c10c1d03863e8852f001a154c4c780e103f6183c17283f509b5038600686b712e1015600682e70a5e03844db805512961b8c4148a55169a2a640ecc6271269015600680e100aa26da070c00d0f5a04e401540558ace0b2400686b700aa263c09c862d1c25015600682c90ace1adc4d282ab0de20b9c2fa852f111e232c28680c5099e322c371886112be20a4417882710621f4452a8a0f153a1fe45a689ff01c22da4050816907522d242bf851d0b6616d402a865d0f6e377422a80fd0452161457082c507ba1f145f480b1057207640e149ff8de2133c37083148d6f0b9c297800d1c76155415186890d7a1b145e285c50dc620a452a88a70d6e3dfc050462d9b16157c735868906d628342048b2d04be04dc0a883528273362c2af8138862b00344dc89b7131e0c544d242e7801a0b9c4a58e0905fa26dc48e897115920c36267802a85cf0be4006830d0c5a371417380710c110c3617c800d061a26dc3d687e70dd10c360b1800d144e07cc0fd81f900ba24d4239846f061a24744ff8606944f058c17c8a2705be1b5c5064a27801a01c4307846f1b4225c2448c00d1121131e03b84c717ae14aa206c00d081a26e423689b3065a223c28680c50fa2295437a86f90cd21ec40068c7b131d103600689b9005626dc4c78315881a20a45078314881b0b242064315801a26e4236898f0fa2295437c831505970b2c7c64315801a263c4dc89b308da295437a866b111e143406287d114d6232c3db87d109aa1ee422d8314941f295467c494f8bd2253c3044a098fda0fb429249ff8bd6032240bc8170df226e24f8c07702ca058451384430165275e2a981350b3a2b624e9c0cb09d1229e453895e939300742f8877892a709ac0b0805c929f07b40fb805d025a3c9210ec21d1d99242610e870e91cb32d403f8ae291b7054436d48b388121e3a457c9a5003626e44c78901111e232c015899b195206fc3ed48a78f3e252a411c0cb09cd20860c4801889b30af426c824713a62a323bcc6590cba125c222476980b611cc46d472d90422e6a22fc99112821cb448943f787ee117a39fc7cf153a3282396c4bb05fa0aac671461389fa29d208cc3190a020464309408d86ba0232386c70d11fe149c295849501411c3609a89f08b4b0d8c61182ce899b24e42f685eb0daa13942748869016a032c0528287099a183c36b866100e211cc52f805d12de098c1a985a4899b1b3c20f896d0bd617b436a84e901960a1c05284e50a5e21a449c85e90dae074c376832303ee2db44b78393137e133400a45978b02161c4e44595818e001c58142f78b2a0bdc4254595801a25c4396802a85ef2a84006897100560bdc2a989670b0e00ac4b08f771216120c07d42f7900a2a843d1800d12e200ac262886b11be3b7c485873f01da16542cb8961082e104c57886c70d9612fc05882f70e1a187239fcaa1121615c6566841712c103ce2628f4701e615c2396c4c51cbe229c3898aef072a3d1c2b8c43b0cee156c2958ec7026d0e165b683850ae11a462f688ae8ae315c45b68a5f03f61a4417286d716620afa348cb6d03f615c452f84e30c1a1a4445747158a6a3c2a357c1cd192e0282345c16106a118f629f874a8b1f0e0450443c1927618a448f4297852e2d0a084c00d02110ec60d180a0852f0ec400a83c1072a1c2c27e87b70a061b7400682970ed21e843ed874300360acc3458b1314b60a1c72289630c7a2c0435788cf1222163c29d88230bc20fe4619468b8e161edc38a801505661b744f3870514361b220cdc72d0ef2066a14bc3b1002a0f041ca870b09fa1edc28186dd052e0acc3dc85df0d16245c3f180ed0f4e0bc431e830114b624ba14bc297078219cc2f48dfb039a2a9a31ecbc30dfa2c4c49c42978762005438584fd0f6e140c14b8979122a105c1598af10fb602bc4728968852f13f428183c1072a0ec400a873f0bae1c2c3db82b3052e18f4057473f8dba1e84310890d056625844f58a5b0602249231ecaa70afe1d0a14bc7db0762005438584fd0f6e0a5a1d8c3c107660ec405086dd039a27fa1e0c63d07811b2617d8301120d1abe4ba893b12e63204486468b92f62cf448b43c1802a1abc28184fd0dba003400d83c1136226544c489170dd20be46408945143625aa1e0c4fd0a06177c38587b70dba003434586c90eba2e4c3be82f907821c564828b3d12490f0600d8a5b16260f02364c2b300291a2e36e86e90bbe1c2c3db82f918020c4c6aa875d0ea21b343be88070f4e1d0c2bf86638e4a1a541068a850c3918f676281cd17b911e641e884b174a1d220b6c53509762a1c31e8d4c829713f437740979d6a253c378881f1652052c23c84170a020124484816d1166025c3148b8f11ba2cfa23cc6f1103e11e4594416d929e1bc440f8b2902960c4c04b8a0f02da2a844258b930dde1cfc27e8b6f194e09fc4eb8b470cc505b6378881f1652052c0b68879121105b620b80971599052e4a7816d12a61bc440f8b2902960c4c0158715096a14ec04b832f0d923eda0b6c6f1103e2ca44a9802b0e2a14ec04b86fe82971bc440f8b291166254c0158715096a025c19782ab16aa105c4a740978de2207c59480970e7e052c0158a2c82971bc440f8b2902961a2c4eb414b8de2025c2c3873e812f1bc440f8b290296275c04b8621129d)) (q (ReplayFast.packedGroup 6 0x1e5452a835d0de20ab468f86f90a5e11ec5b282e710ee26445d481430e361d8417f82d1103602d426784b10132139c64280c68287295400682e713222ea4027835d0df22d940a188750de211ec4ca83dd05fe17a443b8a5506ba1be468f845d0cc201343d58795055a284c16889f504ae026420584090e8e1de43b7827687bb050c0068a5506ba1be41738991175221dc0278b651a3e11740268795055a1ee417f85a511a10b9e006804f14aa0d7437c8b65028621d417f835d14aa28a443d88b70df214fc68f845d0cc201343d58795055a284c0e982570e960b043dc85d50c110a563d58bb70c760a52160c511098606e46b74143801a17d452a804f0582265c4c88d1f012e1a8c1ae86f90ed614bc33087ab055a0b1417383951e5e08a432c86cf02850d8665d8a4085cf003439087250da2125457182ff14810b1632d865704521b3c5928334852b0a5419c42c1801a17d4027879514aa0d7468f86f91452025c5b286a31f7e24ac4b3866119b5015625d881a809f013c0418a551a3e025c3d5866100a909e612b87450589050e0a1871e80ab1b7414b8aa70d461c841ca81911e5e08a432d849509e5013e1248055009e29541ae86f10c8e205a124c055009e29541ae8249133622244c7424980aa295437882970581050e390839503223cbc1f68229092a196a02ac083009e003402a832d005613140a184e5183e3aa20a1c04f0f2a140448e82490f59020e02787950106050c00687ad0056140448e824985fa284c0e982e712e1052620582c6828705241ae804f0106050c36e897512ca045e52d811682930d74027808302860a5c3ca86f1055a052423d85350a02244c25d82fd0f72284c2ea81d30bbe11fc455414994aa1e7a0a1ca550fa21bc44cd881709fa140c4c7853b0c5d020e7e7804f8106052427e879506ba0ab40a1804f12d21bbc17c8a1305a2074c05a8278809f052404181430f2a0d7415685d70f7209240278922849313f4164838b050e0b4425d80b5185e25920a1c149010613f402687ab0f2a0d741568d691826084c50982d103a602d4617824910aa09e44c98a7d11762dcc1cd81431e5d09e627e86e70d9e1b445188a0c82871e5427e8d691826084c16880950286075405a81d3144229540ee87310a7a1e2437d86610cd230ec13a827905de1e8c42587170a261ee42ea860909fa30bc55742498f2a0d74156821305a2284c510804d0f562954482889d12522dcc1cd80b714fa3cbc12881b9052a1ca429e87810df619b40f3421385921b2460b41498426259c43d88b701061eac3ca835d10f225dc4898b73073603b417e8f2f1786284c0a482b103721e940e9876d0efa0b9c650841312561cc4022877319a60412109c083009a1eac52a835d0de20ab45d48d1f0df2198422e852f042617d412481d3004e095c3078a930e9e1e1469b821905ce079c40881b918223722124c21314aa0d7437c852f1a3e198451480830e161e541568b5305aa02d4124896516fa21e442e83971221092616484c51926139c2058501050e0b1c1528d36842729541ae86f91a3e11745d4804d0f560ab404b8635042621fc468839b06bd084e52a8d1f012e18d41ae86f908ba2ea45148083009a3124109887712ca1d3c39a878d0ec609240e981e105ce24a2124c4cf0f561e541ae82ad16a60b5417e85948427295468f809706ba1be4297866101061e54156832d098a3b1c1b082d5016a13ac2078c1f0426396c02c805b1412359c3f6849d19fa09241a1436194aa347c1ae86f90a5e020c2628c490c6a11745d48a29009a1eac156802703b617e43a787350f1a1dd411a811b0a4e15fc1cd89f71e5e027c1b0439785fa2cd21b0cc3b062b019c092408380561e5452a80831306259418a8c13011a244218ac6f1058311ec3cf408381061e5415682c112c6261c14089851826243c2d682fd1036284c4c481d315250b0652a835d1111020e15685d70b5a1ee2030c6ed09ce0be45c4404d91be0134473805f11f2020c042806110f2233c16080ed15f63a82173cd69063a0a9428083968583240436e8a5b11c618a4469406180c224041738d371ad2140416042e798260b0617e88ce80c31b7468d8a5b119e0c1c469405f8c4a238a026ca550f3e133c29d88eb009a00ac47c404f85f62152026c79506ba0ab402684d11ced013616082ad06ba14ec52a8d1f0cc21e543e887b9009a02ec16a81d30bf223cc5e6860e809b0ab43dc8a551a3e018402f804d0f56013c3b98789024a07046b7404f855a1ee4027879506ba1e0c16282ff16a50b162fc8c388583295429d80c51a3e018402f804d0f561e541ae82ad06120e6c1688f2f1be602ec26881250f721dd43c581c085770c1c1ae82b10292302c31888ac8573016c02b857a83d335a44b84055801a0154070c7cd135901e62db807881bf04dc1a94055801a015444889b880ab003402a86cf0bda03843d6802b1b16156c2a98a5303ee0a840248221042e01fc14880db01bd038600682e7136e1b8c413882f10522954006852f00aa17a44d986f1136e17542fa888f1196143406286f50df219ac33480e11c76362c4d2898f062a10344af82b306c21ee438d8747096e1e0c15d8231041e070c31381e881c3295429786f1001a01542f486f906ae2d344db85ed0bd61b5c02d805701c215f415c88a7026e) (ReplayFast.packedGroup 6 0xab44888991061602f41588ae70e6a1d2c08288270eea1e0c57e819a813303ac04d8d3714aa0d7437c8d1f0cc202540e987d10a1a02642fa860f07ea05f413b8d370432295468f835d0df2117404a8257004e01343d58795055a2614487816b17520c2c1588ae70e361cd441387830eea066e51581e7174609ea04cc50d013629541ae80eb0df2347c04a87d1012e18d404c8dd50bfa05ac0bec54313fa244a0b5c79506ba243c18582b10209026652a80eb1a3e025c31a850d013634dc10c835d0df2117404a8257004e01343d58795055a133c17f82d104161cd43a782790ec61e343dc85950132041652a8d1f06ba1be422e809504ae009c02687ab0f2a0ab418580bd0e6a1d3c2a788d10eea1e3457381db046a209c0928a2b1745026e52a804f01d6347c1ae86f908ba02540138051009a0ab448c8b65134214345d4810504f21ee404a802714aa347c1ae86f908ba095c02687350eea013c3d582c9065a2dcc04f8125013605f41cb41058592086403640eb809e0aec48c80eb009e0d7404a8795055a0c1c4be8045056202f40ea80270f562dcc46185b11d4203b43d2876d0efa0414209816b033503ae02782bb12320bf415d804f12321e541ae82ad05a2030415880bd118607042d88095004e01343d58a5516e60e6c79781b904a20b0437d80eb0e96153c3c187310a22079c2ed87b881d729541ae82ad009a013c04a81c105761e5448c80bd05620b44060898b0f562dcc1cd8f2f0372094416086fb0a5e02d4164832d089614f44cb82c50ee61e24092806702fa03ac61d87a3109606ca162c4c51186009c3c1873103ce0f6c2fa8d7a858324c415288c303a6198466d8049044234e40b482c10cda19a44d48ac3135d0b0601387350e9609e43ba87310f72130409242bb8b621e5452a835d0df2053c17f82af84160a56156804d012a009c52a835d0df2347c22e82790f7212c412b874f0f1a16c43d5879505a213442a782530a22000c45882950469053e04a8a551a3e095c1ae86f908ba009c02687ab0f2a0ab47df839b061237cc168820b11a20b04268814e84a7025452a8d1f04ae0d7437c845d004e0134084863c838312ac04a81d3009e29541ae8d1f0df2198429786bb0d4a127404b8509095607045e2860f0546102c6bc8faf00b9070634485f31af23eba05bc1ab016e3d820a7c5110a9d02de2558bc50d862f1c0388caa812b1e54156835d05aa00945a9804d0f56295468f86f908ba053c05b85f50382094c39a88d10eea1d8c15d830b0f7218ec19a833902ea025415781248577013452a835d0df2347c22e8795055a0b5401280b70bea053c12988d10382014402787ab057626da160ca551a3e1eac15682bb8f720e6c31d8f2e84a71e541ae8b5305fe295402782ad0f560d7c028839b136d07063ca82ad06ba0b5452a86f9029e347c5a9804d0f56134404c81c104a60d7c19c81750a2204943b987610575070604c84d1029e117401287350ec60aea05bc795055a0d7416a8a550df2053c0128b53016e134404c81c105770bf406341c194aa0d7437c8d1f08ba014402687ab055a1d7c3b1876f0e6a3124129835f135a0ce41cf8511024902de3ca82ad06ba0b5452a86f9029e347c22e802516a6013c02687b903820c2c05b88c3135231bc7b441c1855a295468f80970c6a1e541ae82d516a6013c16481c11c9226a2157c889018d070652a835d0df2053c68f845d004a01343d582ad1892311c39a874f0eea1d8c3c68595046a14ec0e042438b62153a0e0ca5519f20d7437c8d1f0f560ab426880bb0f7204940ba8f2f1be60c540e0410994aa0d7437c853f1a3e117402687ab055a0b04084422998763cba084c2790f7102be0268a5506ba347c37c853f04861c6a028c143001a01343ca8a5506ba0ab468f86f90cc2117408480af0cd608a415d8a2114260b44105871b00a2204c16282af05ce22d444488b085cf0ab4121898309a202ec5f387b8855f19ac22e8003055e090c2688982858b050c52a8d1f0cc20424057822905760f1414a42bb85920be45cb82a514ca1af435580a1075e329214aca551a3e133c335835d15fa1be4297845d0b6201343ca82ad1442284c168820b0a9e02d438d8bb709ce1e0c27f82430006226415d81e68487117402687ab06ba0ab414a82c10f7108a652a8d1f0cc20424057800d009e0ab41734109821229541ae86f91a3e1174330800d009a1eac156886b115225943dc85d5081a0a544b586590452090c7e0833484870ab41ae87ab0286295468f86610212013c4b6840d009a1be422e886b115200344b287b9052a25ac16286f10b5214bc2cf85a104862b8c0688360852b179c3358294881b1a8c1eec81b12d50ec67f286a9076232aa1e2cd9701a10eb635581cd08190b9e02a899683c7230c44389c2815f0034027804d0f561e5452a835d055a0b9c1d68097132a22fc44189a707ba1bec509853d0a7e078c3a582c1015d0eb60a187ab0d460eb45478902875b0e541d68f2f039a08a4667871e85cf013c3ca835d05920f140e98b5305ce0f72207c5e91c410f7617f89ae878b050c1ee83af075a02840e68a6509561aa415183c50b9e17446bc840f200e1832207ce3f1c320fa424f43dd87ba103614c860887bb2a5c0a142e78bd21a8c32c8cdb104909de15281490c1d050e006804f009a))) (q (q (ReplayFast.packedGroup 6 0xc741528879044a012455c408f811e35a418e82a50d4e0892129c01d197d090636986d1129e07dc0f684210a46017406780b282e71b3c303840b0812038430484fd0dba1b4c3688081048235e453484e70fca056c0b942418dba1b4c13582650f3a0d341d386b081c31b4436787790cb2044c1db80e1165a0b8a083c107076d07fe2f98a4683f3394430386871b41068620b8a9e82e70e442d785cc8063298c083829702e60e442d7803082e71b3c2e2815f0ed22ccc02e403194c6041c377801b0d9e0e442e880a10d660a34303860902e60ae4697803082e7074c14b852f12c21b4c6bc826b0f3a00545fb82f9137e24e2083c5031826006c14b86cf00fa02040d09019020e17442e686b3022635fc5498607104a2b8c32e41138aa600aa083c6df0a06012c60981a10da616740c8818f0316044c2d189610c3e16f2082ccd908ca2722079c2b312b5033632f8495161900ee15f803a81930da476b4065839203242f581fe807703241704039800209fc5a3847c806f164444f403599420ba464a40058c16183c36b85ed0bd617cc06682e4800707e418782a506b6089c10f8003185640b402481070eb5000e18781f9054a089c1ad837d141a17ac6e280c90091000601a88b5097600dc01d80f3048213ec3f187a70002232c36e8003113a18a445640038dd20be458988f511410006079803b007200d445a84bb006e164427d87df100e28643ed87af14aa019400280030002214408288b70036231c29a85150a2e094c5c286f90cde19b40a2817284a700d445a84bb006e00ec2c884fb0fbe201c08288b70036231c01c8a190fb61ebc52a88510485041601d8035116a12ec01b859109f62a844258105007600e401a88b5097600dc2c884fb0fbe201c50c88bf0d2a094445d8621115909462f48673089a1aec2558ae30cad090e02f8535170a1be428a851704b211440a288d0848316442c08063052e22da01ac03501e7230c31288ac806b03cc01a8c13115100d6015814b05f220e405a8039006a00dc01d889915f2040c36587d90ecd03ce015800d119600e401d88b70b0e09043ef87e31542201c3d3884b143222fc121889914f20e5400688cb007200dc01d8b8f1ab6228407980148487140443888a88483003446588b70b0e00dc01d84f8846b17b42f589d2845301dc09680b284170ee44a041e9848e08fc0988127087201720a3c125003619ec4d4412580361a3a084ca6b01de1cfa062c015138a212c42487a3009e0c9a043c02b1211021623d87cb131a1a0c396402380be008c01a89d080bf017c47c808511d600ac04384fd03d1021e02f88f9010a23ac01580c5024a234c47781471d061fcc5158b090d2a023c46f40858416021404384bb021223bc0a384f08213082c07e810911fa017c47c812511a60a5c480859103d213f447388e3009214ec20b86ff153e23cc060902511ad07a602f81e911f1082e02f88f9024a234c467820b071623ba105c05f11f2233c105802b11d6239c08488fd0a7602142a588e28417017c47c850103d304944698d6911bd042602f810883ab1a1451e8708838328e45b086a90d5d06e60038a3e83371c6455a83b082fb0dbc3698d2d156a1c0a0b5c12b00b9053e36884ff1b4e035453441478b02161c0624133895a2d2c1d781cd0142173c2398f1c824b18a44714109803623e2082ccbd11690386099859d0a4d018e070801b137202bc3d687b7131e2604031838b123a315c37487e70056252c20b899b01822bc44f1886c81d7181c304840b03da07dc38e805c815f191c031409b83da07dc42940638f5a018c0f4409589d22b2c446406380c6140402487ad12e20c741528a49011e0a441124067882e03b417e89cb153a343c57884131eee31447e340638a0e03f4457898080a317cc3448e94800f0144003804f136e01363128980800f001c04d8a5506ba018c37c879505922b4c5e58d37029e0aba003ca5506ba013c03186f90f2a08640038cbb0415001e52a80631a3e0d7437c845d012a095c013804d0f560ab439a82790eea1ee4057839f1152094c033800704f502be52a835d0df202543d58f2f1be606e428880668137013c031896c813313fc7694063809e018c4618099012a009c02687ab14aa0d7468f86f904ae117404d839b1e5e06e4075821903c2234431d8095004e295468f835d0df2117412b804d0e8e014415682c9015e1ee40368bc1048503ae52a8d1f06ba1be422e809504ae009c026874b009e230c15682790212019c3dc409b809e1eac3ca835d0de20ab4164832d027e15240a3820b13420cdc17c81ab072a3f72031c79514aa0d7437c806305fe082a031ca551a3e0d7437c845d012a095c013804d0f560ab439a874b0e9e1dd43c1878d013634dc10c82790f72018c1298067000e06e419a8339073e0492033c09514aa347c12b835d0df2117402680270e9e1e343a587830e6a1dd43d582ad03ce2bf411a809f024a019c0ba822880c700040318003116e079c5148afd0481026e04a802714aa347c1ae86f908ba095c02687350eea1d1c04c87ab055a0b242d881ab029e09e414a87b9172e23c41ca8f2f1be606e404f85110a9e04940318bc0813329541ae80eb013634dc10c8099020a28a445b8252820b29541ae86f10df211ec2678d370432347c22e809504ae009c02687ab0f2a) (ReplayFast.packedGroup 6 0xd5c19d406787163172018c0530da21b3c27e8067055e05cc041838b00a2053c3038609165a102413280cb0d7a00c4273408382e60abc033814b05f2006c27e80530dba018c36986d10d9e012453180eb0ce617cc2b484e7013605840ad85d30b9a12ac35c857f0b5e08845da8205002a1dec17a8e0d0f421e94041877d057d05ce15784fd00a61b746098d6905720aec1068173120e24ec09e84171f0505ce36e805300ce0abc60984fd1ad2006c60182b90576052c17c80630556279c3d087a30106212c00a8173056225d480789ec8577086c48f8905124a2f0c2dd8f7685731b740318053055e304c27e8d69073600540b982bb05720ac44bd813d0bbe1b3215fc93f19fe24ea15dc2ab07810ae627e8d69055e0f043d384fd1ad2304c0a582f90572243449280ed09450ae627e8d690dba018c1cd801502e6304c02982b1827a18a420b8905125e03b42ef8c5a82e70abc033805304a219cc549882502e50abe03384fd0da21b3c52181fe80cf019c15084fd0b123172150c3170295019e033838b18263172033c4fd00ce35a481e40679e6e0a1c0338d790a5e1b7403186d3054224e4485859109760aac6718759072a1dec3f48b271895019e03381e1871640f2033c4fd0da2139c05a82a1097610a4033893912d20a1c48582ab0bae03b415786cc80cf1b4427e84e708521b74031805309ca02d415080671ad22f4c25d821305560ac40768905122a07842eb8a8285630aac15787e30d9a13ec2eb841712f10abe15586dd00c61b4c3a087a705a20bc44408357072a0d3c00a42a189fa014c4c989651ad2188c49440678afe16442e685c912ca06ac0d484ad1a0d017e02f806683c7017c0f141bf80be2342000c00100be06fa14fc00100be11e2074c00101d10026000805f00110a560008a0084f7017c00088d883bb017c00081dc84f3017c28f40a380be028a13bc05f0e3509c6000855084db00043e241a78002069a12bc05f0f610956000805f1ad5094e00084a483af000402f81d6849b00045fe424180022f02114c001166d089600087d480170004005421580021cca0f8c0010e6107be000872883cb000402f89c083a3000402f8756836b017c0008752830f000402f873682e3017c3a7415580be1d2a096c05f0e5d045602f8746822700041f2410780be00043a440e18002017c3e040b180be02c2029c02b0dba1b4c36886cf00a6044c41c902909fa03846e48e1d026a041c238826f04da098c1a6811519be17dc052818703a1041e01580532052044c0708dc909fa20e408381158ad640f2083c1550da2337c5348b2d01490386029802b09fa40a408986cf020e19cc66f840b152603ac2d5882501c1041e01584fd020e0e2c0a583171069041e01584fd205204b408a8107183904b6015902902261b4427e86cf106a307c5218e9b076e231206dc07905ed031672f80798b2e259a029c05300f21a2403c80530d9e1824132857480f301e4029802b0dba1b443678d8b01b618240628dc90816102402e8577025a04bc09484e703da1b9414f8271077a2eea06dc05300f2036c0158d8b00361b4433081711b92102c204860508e201743728501025a04bc0da88e9141106d636e8063002a0e6c6aa811b0da61b3c03f8e29049a2eec0e8896f050e08146e09011143905c6330805300f2036c0158d8b00361b7436986d10d9e324c27280b50dca140430584190852226c295867f0142119c2238191030a254c00e87eb07a600544b782870e5624e206dc02b1b161b4406d81710a5637242338f4c82e300ac6c586d10d9e11c4372835b02e23c5c6498bdf014a282445c852482e31b4c205860519a1036e01586cf0c1207cc0628dc9081204b452340c58d9e181a03cc05300561b4c36886cf0ce62b0c03c8d8b1d8e05c4504843b00ba031406c81f3045204b42108f24818b00ac02986d10ce61b3c03c8d8b02e2282421d8ec71586090402e86dd03fa280c6cf812f162a3ada03cc0530ce62b0c36e86d303ee07ec12f81f104d6273c06f8a0280a71b3c0da80530d4a031402d867901b601e432e825d0d8901e60da8053076e1a5400d86dd00c61b4c368865300f204d41aa8353072a06441ab85270a5e34147b24079836a014c3298c1f08861a94062805b01b619e43538695003600ac36e80630da200544e2884914aa079427284e90a5e01e4036808f1de901e601586d30d9e01d40f781d1042a0c5c03c41e58dba1b4c37286c50542099413382df00d903160da8053076e1a5400d802b0dba018c3698d8b1d3610ec60f86531ed601741958f1701aa1f942bf8015018a227c49d82771095014e0da802b0da21b3c02981e51b16089450485250cae211c12988c0844b1b3c0da81e51ba200ac6c586dd00c6014c00a839b00361dc460f8f6b1e2e03540368ab70d76023c2bf866112de38c450541e58d9e19e441686590ee2387a029c02b0da61b44367843d09de014c6e8812f0a561c340b08f6a836b0fec00d8f6500be000436e80630b0e0cbc01586d30da2025c81e8219044a397c42588490ffe2a8452a827904ae120c1908fa30dea1bdc00a852f0a92151c1ab896909ca0fd460f85ff1412074c013825500fe1d1c52581cb043e0a8412581b503ca1544240427795423ddc13b42798a02095e12b890d04ef188448a42578b0e15c2112cd6912ae)) (q (ReplayFast.packedGroup 6 0x6c4b7805316fa018c370808f12ca02144b380958a6a042449c408f8012242a042c2c900161b74004805300c603b44b2896718122a84425859a801f318406b80951dbd002636e80530036002c5be80c90556038c00489a3001e021448d8f1f0092300c46e81ac810b140423d898d1e3e1cb46d2808507ea177c22689b0801f006c0048d691805002607180c90dba014c0058b7d00c600240a5800f00d3133c280890d1226216c07d400f8dba014c07184bb00c61ff406482ab00162df41bd84890dc2053c00782d701e203bc034827f03a207c42f18b5501d6277a034c84b10921d6452a87af14fa178c37a86f90a2a07c41b2836308a20552007c0c90dba014c0058b7d0556018c07184bb0912053c00480b905f6003c4cf808f1255003e25d82ab0dba018c3698281002a01a43dc875d0eb221243bf883d001d01a625d86dd00a6002c5be806300d21f6c42488d509f501a625d86dd00a6002c5be80630da629543d786f90a2e0d5c08d8c91069e212c1ca87a3154201a205cc0c90dba014c0058b7d0556018c07184bb0912053c16486d302ba0a0400a816f14aa1e543d787b917522e1437c87151d12145c28a845106ae045408d8c91069e212c1ca80b882df1e843ed884905e613ec30d8b0882bb032436e805300162df4155806301c612ec244814f02ba175c3dc8d690f4237bc179415d801621ec36e805316fa0aac03184bb091225dc20b84fb0fb629543ca87af0f721bd437c85a50a2a11441b281be829f052c00480e300a6002c36886cf0a5e22ac29a84e709ca244c06a814f133a19cc66f840b0ef2032c11e805c829f35a4200414b8192038c15586dd00a6002c5be806301da0bf425d84f5007a1f6c3f187b90f4e185c1794109855612ec24482fd01fa2ce40758c0d0fb6175c52a87af048503ee29a80fb0fb62a8452a87f710961be438a829481f70aac29a80eb09762f8c20a8c09006603ec424884d14aa1fe45d487150a662fea07dc0ef055629e413f803905d207443cb876103e206ec16782d306ca031a004c0c901c61b74029801b001611ec00440398fee00e2004cb7d00c603ec25d87fd00122614742897315421ef4552884b168e05bc1d08228801303a443d86f300121f6a074c10909761ff4155837b01d603a452e85e30bae044c0f88b6f04fe074207dc06301fa00442838d690c3103ae25d89f30f721d641d187db0fea212459c803881c7032415586dd00a6006c0058b7d00c626444cc80e30b5a11ec4c1848913ca26540748b1d07ea25d437f844d1325038e029800b01921b745be8975082e21e448880490c522e3c46e89288193014c36986cf019224fc071830503fe264c310897481c7006c02980c91332002c4c886dd16fa018c2d6898301c61f6c55087d114aa0952064c0eb0dba014c0058b7d00c603244bb80fb0e1e212c5508f770de621e448940fb86261b74029800b16fa018c36986cf0d2a170c07d8aa110963d2c389836909de2bbc1ca8e5114da0f4c0ad8577014a10e446240fb92ee3ddc3798913011e03ea064c4bb0dba014c00d800b16fa018c064870f109621245508ae1167225fc437890d10f200044b940c9862612ec36e80530036002c5be80630d2a03244bf900f0a6a052c3fa8849156629e400a839506d220720a5c5350dba014c0058b7d0d9e29543d78515084a20cc32b40c9862612ec36e805300162df403186d30d9e2b8455287db072a0e6c3d78015138e032442b836902362eec1a6851b038e097c1258425118903ae25d86dd00a6006c0058b7d00c61b4c3678949128214d449d8ae1154a1f6c550839b0f5e212c00a8515050a2c246488425128a1a541b688c481c72b844ba40b995421e8c2f185e103de03bc034c35909f5019e25d893e806315bc5b68a3d1559002e00d80530dba018c05c800b043200c40e28c0300ce18a44ba87651219019e314893a8063002c10c80ea801702e40338053006216b436e806300162ef44c6893d124e1d544b98015082e09243f8400b8172019c02980310b5a002c494893f063a25d420b80e30666304c024891104462bc40e987db0f2a0222005c0b90dba019c03186cf0016252449d891f0b2214ec20b8d691d961bfc39685030fbe250c1fa8049100e181c33989451492081450c400b8dba018c005897f124a14ec008838b1219002e36e80630b220aac05c805300ce00c42d686cf082e3b2c5d08da506f61f6c2ef85e30f2a002c4d589b10ce6182460981d302b9002e3e88a670f5e164429d800710da0ff408480c3001608543e3877500d102e6018814f038a052c02985ad04361d0c3ed87d114ce1f8c3d387af158207e4314820d12ea25fc486853b10da1454076830109aa02e417983df089e0ad413641f98062019c0a7903d038a052c02985ad04361d0c3ed87d10da61b3c4948933108a21b426a80b507ea07e210dc6dd029e014c0318591043618a44ba41c59826019a0b9c7e9107a212c28b8515113e09e20a7c0671ad2019c281804906260a945248227038a40b410b83e31ee1052e36e803100ce014c2d680630da61b3c5de8973082e03ac30a8755130e00542eb8e8681d700c430c409b83de0452033cc5d00ce35fa041c01b12fd019e0338053006216b436e80630da61b3c30a821d12ca242c4b189390fb6164400882ab10362c6c29785a912d6) (q (ReplayFast.packedGroup 6 0x3a618681170a7612d4014829700c6002437385030b221d0c3ed8aa114aa1ebc425888901d21bd2075c9390eca242a048c42519b101be55386a30012228c1c484f28053084c03780fd009e00a400681170a8603ac0d08025012103ae014892d12c1024665480010fb501be267820b0053133c10a80eb109a1fe442587d3109212d403782130a8613542a1806314aa1bd42c184b50f5e145422886f904b2145c0a286610bea00a41fa81150486183c303876f137607242f5875901220cc40918197000103ae10980630b0612d4286806f099e150c00480eb09aa0fd42268e5f1436088c18f8b81050503ae0318583096a150c3e787d30f2220f437a86f901d3096428b81450cc2145422884250e261c3c13f81750d2a18dc24280eb11ed01be18681170426018c2c184b50a8601bc42588490fa629543d786f501d21be428a851708a218d40a2825903a227a443781710bae1ecc3ac89f705560d9a037c21300c6160c25a85430e261c3c44f83950d2a00540d387cf0fa61e4441e85150a2e1bd403780e8834f018c1098583113e005438786950e260e5425a8543046a069c3f4883d0a2a145c37a806f8df2109408d866106ae01ba0d3c2130a86018c2c1870f046a18d45d2827f096a069c4bc83fd0b1613540f283f90f861f242188515150e1dfc338884104b21be20d3cba50b0609fc25a89e910de175c2c581a6846b403c4f48de483a321fc0df41a7834e0742113c0c10001088e00486e88437002450d42158056045a109c96712ee002452d90168417141c5a141ff803604ea0fcc1f10f1107b6098834e817f02fc440413b92de002452d8c0281ef01ec1d987ea809f013c07b870b105503de031800900f215fc0f6404f80f2002450d820b00f200242bf80f716fa31a400a804f10061e841568d1b01be07e45ca813b0426177c4f383950cc503de03c800914b60034031857f01be07e4262813b00da005434b820d0c46376410582ab05f628741ca800913b203dc4498151081223b207bc6d703fd037e03c857f01ee037c03142058012296a06fc0df002a1c2c03c800914360f1a06fc70b16fa00242bf80df0055080605d80c3013507fe2f581371ea504ee09d892a83f3267c09dc5870b02018c006811681bf014c2628d9f10b20edc33c823f1ebe04ec32d80df0ee21b020f6c7230e3e1aa453841cf875e067a0e2c6d5046906ee36a84e6835b23ec481418580b60a8c11f89c9040105f612b86f882df002437341698012294a0aec5e9001219cc304860703da10240a8889282ab17ac2f686d50be61804067812b09d601c41a7411792ca1b844ba89970012045a0a7c3f302a1052e28b87af0fb5043e00482bd048e224a083c1070861043606884ea821301d427341078f860792078c0090f7d03ae2f4865681b303643488ff900b9038e06a816680a7131403d813501c6014c00e80f1021203ac15e87eb03222b64792852d0a5e15741b883f105161b6c12f800908b2132a075c10900a6007409a84c5020e15743f68ad9098e10dc07583790d1a1c1a083c10901e2014c00e80e3026a1314083810f0afe052c086884914aa3b8c26384e48297014c00e8109026a01ec08781910fd61b5c083807d098a14040a587ed09ba3c620a5c10900a601f4262851d11d213ac07580570059043e09a8109020e03c44eb80e315b214bc4b780e9106e28ac03c810d801a397c0314107820e042602984c5168a110c2f787ed1b1608fc723826f18ed041e00689d701c603c44b68e05026a05a4083857f1bc22b64297873b01d1041e4b7896d1c0a28944b88e050e1e25ac49c86e3105229544b3886b020d03c64eb8135075203c456c8f250ab63b9c131825d058d03ee4d782ff128903c607883a9146a014c00e8135098a061407d87ed098e10dc27584e501d63654773805704ba00b408783ce81f706141d481351b16156c773825d0a3103c61d48053026a131422187ed1ace362c11f8ee681d3025c37a405380a603ec0744053826a03c456c81511e4a312c1d4800d00a608fc349826700e2131429686db0c9e1af207dc13501e22b642ae8f25001a054462583a900a608fc349835713ae0e54297806312de1be441b8a2b00f21c4a078c05302a213140c8818f1e1203ec3f6405382a204d403e84c5021a06441aa84c9039e03c402986da81e313140a8807d021a064409a83550992073c36d80e9801a1b7a071c13500fa131407180f102a203a462583550d9e362c79287ed031e03ec22384c908ce071c30440fb826a0d3c625843b1d6e27c402e40f181e219cc4e78ec7047e362a078c4090bd60074071813500f61fac15e8e6b1e4a03ae00e807b098a362c12587ed09d631dc21b837902c236541c940e993b21e3c26440e3898a064409a8f2501d2038c09a81911e4a06342628e2b081219cc0a88b2d016503a609a819115b23c9426284e301c701f473587ef0bd6043206bc077026e14aa064c1130e2502e633586690229023e4d08ddb0b0200344cb4085972e3ffc498400f83e6310a005c3ab02f9002600d800912de00240058967010a03f400586dd003600240298b7d00c621ac4b288110976003c4b180e902e62a846548960801f014c004896510d6021407e800b0dba2df403184cf001e24e407d8960801f0214280801b0016014c36986d1001d021600586dd0012) (ReplayFast.packedGroup 6 0x4c402e80a1014a35e423580cc814b002400e8b591126034444a80a5014e08fc095805d048a04c4050865500a606ec27584fd08d20336021849f174e169a029c245047e014c6cf8d8b0142125433f80d706962a8a053c01d16b2002405380cd0dae2fc40a840cd912a04dc1aa40a7803a2d6400480a7019a22540528354819b0334053801d16b2034436b82bd02a2197c1f584e50a0200b4214868a819b029c00e80091982033c02e80cd04de1a041a68351027615e415e8429142e0202066cb590e7a196466a83791b2a1b5c2f780a50b45029e06680a7019f11cc232865a814f00740668cc1014d033600e8b5901a2002427588b30685029e02e84ef003a01745ac80d10dae17a45d680a701e215e2053c34309d50076066801d069200241a38895014e034409b80a5025606241128baf0cb6033c2228ae308ca13aa067cdeb092a2812066c009003a0d1c0538895026e034454a812b014a0d2419f815d1ca21a9452d8baf0686061432d819909d5029e004801d068e22541a488590be2131441080590ef2042c0048859014e0eac2628063003a20841a3815d02b2054c08b84b10be222541a4811b13f20334212848d046a2df428d87af10922bba053c01d0692002442c84c5068e22542f88189044a2c340668aa71bd500760048191014e033c42c8247151a00744e48b1102ba006c269401d819e2a3400e836d175d00760678a8d13aa19841ab82470be200740c88395031a08f46fe86ad019a2a9a11ec13b01be282c031418d819e064412385f1003a0a5c6f5810b1619041612380710209033e00d80cf014e060e09d80231271033e06880a70322045c1ca800904b605741d5813b00c6060c46d80cf0baa0d5c6ca83bf0cea10d437584fd0b4e117c08685351645060e0ae8009112a17bc21f83450d4a197a067c3ab03220ea40ae80d10012054446d8353047e192c32a8651019e02cc43c80f8821f034407c850115ae088a067c0cf00ba0434248810f1af2169a087c00908ea13841e185a6821b12a46e940a780120af444a810d06d2394454680a709ed04360c88117085e04ec0048395031a1b5425880d1021e2a341ab8cd506e6136434a8daf044a060c1d980630e22212452a87af035e041466c810d084a118411a80df0a2a14d41fd423589fa172a0d7c7a90275063600482bd112a216476d8ab109ee02cc0c681af044a08d411f833d195d08d6145865b1b063352112c3870fad06be32a828b19aa119423184ea832300242628859035e13140ae85b90882156c6c5852d1b2a08fc0c883530dae3fb20d7c053001a0e546f583bb0fae06bc56c80f100a60fb20d7c00d00c60ddc09d852f0aa6362c7af81af06ae1be441b8a2b009e1c4a111c0d10a02208a10ec83d1542328210acb8512cd084600281fe8417139421184ea818f031c16a4207802a256a0fac063136d07c62168427013507a60968cea83c319cc2f486570ee21aea0e8c5f11a2907262f58b3080170dbc1d5800b0e461c844f78be10d6a2e1a018c0311b75069e32b87710d7d065e1bf8bd083172dfc75b818b02ae006207bc18b01ed043666a840b0c1a07cc16e810c83230a4c0c8849d014105ee5d98db482eb0a945404171855609f20b5c245047e07a4050843518ce05aa0aec3a703e9050e1528f608273178c0f84117822e265c312897482471b8c4138865036a060408a410981a20422088c0531d8e054409b83550cfe0914050409d90521ebc52a8535170a18e404e40eb8fee20f44258b470b661bd437c822508ae095a074ca550f5e33da054c4270a72145204ac8310ff2209c515858c810f0a947b14061854a0f3466d405f8a8e202a011c05f0102018c4b0800512c6008c20b804f0a02242c7bb890b10d60b243f18aa10f4e212c34f870f050e0aac0bd8b8f06f6185c05884bf16a9017e002896300460204027850112c2259c1648009001a045c25d8ca900be1f6c4b48143002a1ba419182ab02ba0f7202fc00d0222045a011cc5d12c200144b1886b0102259c1648009168605a4031890b050e0aac0438117098a025429785470a92139c02780b5082e017c7bb80ed171e34043c98767154208441d180610206212c1b1869f0045025600289631686021c08b84c5059235fc04a84cd0272139204ac00512c61314155808112ce25840b4890b00c60b24143886b001210240278269082e017c5c7878f1a0220dc3f9821112d60e8c37c8c2104a5021e002896301022d0c03181691216259c16486e10b060252040c0f100f700144b14029928a030448b400581d2133c014829700c600240158117096a14ec0758a1b000a33cc043869504a2164472f400581d200a407580090dd2133c58f8a1b040e2c4c14b86d50dae17a42f580a902e2001403d808105b602ca040c0dd025617cc09184931c4501ee05083bb13f60e3c09585f31789001603d80811b5a12b43fd8cd5149604c4002825f1d9d05c6014829701d2002450d84cf0056045c25a8207162605c2054c0eb0bd21b5c014829701d200242678b1f143600ac08b820700c6039405480f900f606343f5877b13c103ae0748009143603aa0b8c77b0df9048e02d864081d700a414b80e90012133c01581170a76081c031896912c20ffc58e87cf153a0872074c02901d2121c2678029052e018c075802901d20782075c0eb0429))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec002888b0046002450b80530c522432029c20d005a0bec021801d003604ec027803d0556004c0768b8f0c520bcc68e897b0f46206c425813d001a02bc8078b08808700f400e903a804700b401181fe807b07fc016800914b6008a00ec00903fe0204002801d0eaa0c74613401d80121efc00e402d808600b40ff8005007a258c15089388087317401ec02d03fe0014004803d007f1efc49e403d83fe00140048613102900b6004802d14b6086c1e0402d9272036c4b3801312d621ac00d813b009e0cb408b881109762584654854b0fb629543d78da90a2e19a40a0817c8033071c45e40138032004c00ec1ff000a186200cc01903fe0014009875501010066009801b0276001400c8755124e2a4400d813b000a004c00c8755001217a4339802d00c6007434a865903a208fc50d81fd152500b600c80091a25007600d813b000a004c015863503621c3c4248a550f5e00140d885f5130a21cc08b85ad0485006600d813b000a258c009c3770032037c00984c5022e00740688eb716fe046c1ab818b096200fc34a80090e46018c387884914aa1ebc0d780910a35006600e801301a23adc2628b7f02ae00640bf810503163b72009c03f00122164009802d02620eda016c013003a002444a85ef069600f432e83eb005a33041f0402d8026002444a834b0bde00f432e83eb0872216402982bd005a082c1bb8578805b004c0048895069617bc01e865d07d60af427e84e9014a00b201ecbaf007e004c09383b68027002442c803f003a019c44a82bd002619241a8826f00e200f4202840900ba3b9c10181610d4e1ad427382170dd20c941da403d89d613940b084228027002400e803f00ce225442c80130136010c27484eb06ee13f401e4043880a010c02e403d8012014c44a803f09ba15e421c803c8137002442c801d007e019c02981170026225415e82a90bde0f6c0168501014a0ddc06f80a7047e194c02e844b080a053c27286070a5e1a8c20886950012285c03184bb02761b84387884b10922cac41d8aa10eb21ebc12c896909f6145c2ee82d701de051404d40a78bde0d4432e8a1107d61392029c053139d02960048a1700d302040ff40138012007401f80670bde2164009816301aa056c08880ad01e2029201ec14f09360a9a009c009003a00fc033801307d6194c66084ea802700fc3518009003a00fc03385ef007a140405684fd10b219740298117112a0d0473e869500c6169c5be80130e0e059c09d8195076e067438780691099004e26e815f029e064c24d8012807b002442c801d007e019c2f7865d00a6015c2738d7902be00f4052c6a30b4e064c1db403d822e00fc07286a30d2a00f4031406782a22c6446d40438dae05441f58e46807f029c01f834b0682054436b8009003a2d640298245047e03440218657137a10e421f805d002621a427e8501015a27742d3819302be056c27540438086019c1534043814e19343308043007e0d2c1a08151001200745ac8053047e0fcc202805d003604ec05284dd0dcd029608b80090dce13f427080df02ce065410a884100d31fe453b896680cf019c021803f02a20af4053823f003a2d64068806907d213ac5b6818280d3029c3268043007e0d2c1a08009003a2d6402981ff01e2277403181170cc2169c24f8215094221043fc8d0312cd019e00d80a70c9a010c01f8151001200745ac80530276198436b8117118a058c0ad806700120fcc27086e680cf00242088499091e1c9c11a8063173e2e3410a4043814e00fc1a58151057a0aa436b8009003a2d640298117048a096c5a7813b01e2037c2d3816f0a0202b402184e1005a056c0c980a1087e195c0a78661082219cc25d806716aa21d45d08ff28087002401f86d7003a2d6406880a7047e014c0a880f102de14040568b4f0b4e0d2c122804309d601a432b8439087e01746fa801280d300745ac80d1008613ac2978009014e014c078816f0a02096c09d80df022e1984033c4bb0e721d0a021c01d16b2029c11f800900a600fc0a88341057a03c40b78501169e169c12d813b01be018c1a582a9022e091420284dd07d60fa44de805d14b6059c0ce80a1093e128435c83d105f212ec3a180690fc62a843d387f705e6340c6f7403f801200745ac80a700a60914068889511262a5432a80a5069e0334033810909ca139c6738469007e010c00d84d3169e033c0598dcb0b4d02ce24f81930025019e00d84fd0276037c004801d16b2029c0298117112622540668223014a175406880d7016613dc2d18b4f00c6019c034c4fd01da01a4483406789fa04ec06f8067022d035e27e813b01be002400e8b59014e014c08b8893112a033411180a50baa034454a80e501f2063c3938d7f138e019e033853502162502066c01d014a0d3c1ab800916b2034444a80a700a6045c11f852f16da35e409d80cd01ae02cc07284210e4e018c10e86f880cf018c09d80df022e00744e3810b10c6019c3ee817282170aac25d8c5909e9035e0538245019a004c004801d16b2014c11f8b6d014a0d3c6bc80d1112a13dc01f84df0b462d3c06785a70325033e00483c90dd50336004801d16b2029c029823f16da02941a7816500ba35e4449865501a2225403e80cd09ee168c5a785a702190336068810f016502960538009003a2d644498655112a014c122823f0256) (ReplayFast.packedGroup 6 0x8c04d80790a6a177c04888190eba20dc3f9877d0efe1be4654803d0a2e0514215803e8217145457585b481d7026c0378531096a023c5f28c3306f61fdc5aa8d51082e106c08540c98136024404780c881bb1b1435886bd05260a341a8834d025e1b5c56a809280eb003c03a808101ba01ba023c18701661f1c02340dd811e2ba203ac1710096020c0b98075040e001403c80cd000601a4069c0071ab901d60b98079010605c4025800f013602040478d2510961e8c03a8de9083a018c052820d1ff901d6692884914aa212c402809100d22ea424480b904ee09c43f080750c66105c1078a1880eb18a403940658bda2d8a029c5eb0812181a01dc15f02a9003e04180bf055601a40b8804b00a6310c0fd831106d20aa4170841d00ca1984007803b01a6101c30340538d960aa40b8804b0136198403180bf055601a41b4805301ba14bc03a80eb02360062075c66102e2012c05f82ab00d2014c06e838500ea0aa471b816b0cc205c402580bf055601a402980dd00ea14bc1b480630d96026c02d846f0536046c767407582c6058402e81fb1cda08ec71181c900e903760298171009602fc155806906d20adc15a80630552026c04080910cc22a2403c80eb004604440fa808f01ba152405c81ef07b6052c1a7811702ca12540ae414b825e04dc2f681f3119a08ec73640dd85561b2c04d809101b903ae1558069017e1984544807900c61b2c04d853501d6294408dc08f0236052c59c40eb817e0aac0348661151201e404d853500c61b2c04881f50b06037659d80ea80a701bc04d82ab00d202fc3308169151201e42a1836900c61b2c15480dd00de026c15580690cc22a2403c854300a6018a06ec0dd05ca023c00c8b210236052a06ec06f013601e42a180690d96024405a80dd09ae29443e981f50b0603aa0b4c2ab00d219840b48a1500f105a6297806f00c61bc40b48053804607d4155809b0122023c0298b2082e319842fa80ad02e2081c5c3808282ab055402e4019851623fc00c4171811e05c20bec7030e02055451e41718cc202042fa80ad02e205f40c181f5000a061450a8082830b17640d9884b0f2e0e6c6ab884f0cce19940488069030a090408a85fb180906162ec823103b6083c3a64183865a02fa0bec5f502fa02b20bfc0bf1ab105c62fa80ad02e205f6037817394ae020a0b8c08f0136008c29886ff00e503a629d84b501d105be6468068813b12ec414809d0cd236a207ac58701e9006e0e8801a80af015c33e416b8a1a15e20b4c50d0ae5059e2868448822f14ac08b41658a4e045a09bc137022d058e2ad811682c3157c08b415f8ac6045a0adc521022d04a60948116825f04bc08b4135826a045a0abc437022d05562b0811682a7167408b414f8b32045a0a0c559022d04f62ab81168277155408b41318aa6045a095c441022d049e2198116823b110c08b41198876045a03bc077022d04462628116821f0bfc0b8410d8dae0552085c453080502a625a80a88213009410041058b0626ea013c02703b9002e2b6800a8117022c04d40fb9e6601ca07cce49009503ce798806e81e338240fa40ef895e0242072c525022d037e294811681b714b408b4005800a379a06bc00501f503560028e04810b0014042408f800a023a067c0051a1503360028236817f001407940b3800a078a04cc005013102be0028a728043001401040ad800a2ca2055c0051ff5029e0028e3c814b0014498409b800a2682048c005110d020e002896c810300144d7407b800a0ca203cc005136901ce002897c80e30014285406f800a262a034c005128d018e0028918809f001436f404b800a26a2021c4bb1a9900fe0f485b280570014055895a801b003400ac81f000a29144be400d807e17a435186730cae003435d84ab15c600546ff80a107663f3200ac03f0d4619cc01585e90cae003400a86730bd21824472844c807f17a435186730cae1dc4139403d800a003408b84bb011e26d45b28514805719cc207401d82a207b200dc65902d6195a00ac1ad0381004e35580a080130014443895b135e048408e81f0800b007410d801d002600540048005001a00ac52d80f100d9001600d803d003a04ec0048a5b022e0014009801519521f6c00383c0807b08440048213007e045c14b8063002600540ff80070fb633fc002c03d12e60014041403d803a004c00a8009007a25dc14b81ff142e184c27e80630dd624346aa893b07360be40038ce0807b00740048a17007a004c00a82b3124a243407683010086045c60487e30f4e01ca021c013002a003405f80ae807b081400e402d882e12ec5aa401d803604ec0168063003a01a40098015009e24e401e8d34805b00744b08417005a24e200ec01b027601ec00e8069023205a4025401d803a01248128d7e8047003408b401d80d2007400d813b00260054011800d009e04f43a182890fb5008e00d813b00d2013c011401d803600740048b13027601a402780430045014e55080ea8047018c009877b0e0a2b6c011404380120c6433a801b00f604ea01ec007109100b60068117097601a40098015003604ec03c80070fe1008e00980150566279c5f68880803b0a5c03780138086008c00e801b0276013c0168005007a0aac009800900a624bc493885f142e249448282b11eee00340578aa110960a7c58440538036)) (q (ReplayFast.packedGroup 6 0xbc0cf83b6805f196c46281cb0bd200bc10f40eb847e391c0ae815b1dcd039e095815c81b304ac02b8cd901b1038e32b84ef02320172063c70f157a16ca004c00901f2031c31580fa818f0024039862101f1027e2f981a506da0f4a004c00900ff0bfc0b74009801217d404280d505f201a415582fd00c601fc07882a50d0a17cc343867300f2069407680d7027e018c04886610432038c0ae8207000e0d7468f8dc110862124505883d02ee08ac118822f0e22122c3cb81b503ca18fc3af87810eb2079c126809f018d038e0d282a50cc20f3c4008357011e282a055c12902c901fe34280d5001202ac04282f9054a1a1c147407d866601da004c661010a035417c82a50d0a17cc3438673027e035c004807d00fe01a404d82fd016e018a03fc08501aa0a9417c82d905fe02dc4a0407d81e2035c04280d5054a039c16c82ff129203540d280f100fe01f417c80eb1092295437a86f715fe14bc1ab80f301c60f3c1de8da9025d03ae53c8ab3072a24dc6ca83ce81cf0be4034807905560bf403181a501ce03ac076c39507360f3c6ca820681d716c40478713141621241ab82cd06ba295430882070dea01bc097852f01c5039e2c1816d0d41002623b866105f2008c0b786a905fe0a3c361809100f20e541d58073094212ac103809b0a6a2e144218dc1107e08c4115822f0012048408f81e501660fdc0964013854a336c5e2801281b300c403b812b029e039205ec36b06da29a204bca3d07060dbc53f81eb095a38a46d98af302f5023616c806905fa018a044c15d069d00fe09b8164806304ec0a0805c802312ac24b8faf1879003e01f8083011a00440074027827605040184011883a0332007c083001e00fc0088661004e04ec0a08d95006301741518bc50d8a0574777402780d20044041800f007e0234040802700de00c41ca8089012e018c2ef84b31475025e0d580b1017a02840a980970b9e12b46ca40bd83560a745408f7e816312ac0a785ce8113004401181f500620e8c1d0839500d2020c007803f011a2b4403c8081012219841ab8365017206d423b808903563b440508097826a054c1a786d902c9022604480a10082068c03d83d28113008c14e83d101ba01ea018c661001e00fc041808d00222b4403c80ad00d20aac01181f5000a0204335802700de024404b803106ae0d943888a1d0172212c3d18bf905e202c4031808901ce06dc0f740b1810e0332056c069010a0bf41528063178a0574400403185562b4403c86690cd6008c0fa809705a200c425982ab185900c62f28030812f008c0fa832d01221e643c9880f1456272c38b82ef0afe025c2ef8818812f12c436384b9096e03942128645046606f40fc408d8106004401f800f0cc202b409e8d08802300fc00880790ada003a008c0110199010615281a315021462008c097008207d4013806f010200fc007808d0bbe0044034841d010500462c8853b096a0aac0088d570106018c1ca8800811b010400281f4808300fc0078027012e02043308041055601a40e08a9b019901062ef806f0a7612d440c87cf010601bc1d580cd1002000c0318ae500d100fe013806f001e02043308207017e020c01f80ad00f2010401184b50bbe20643c980cd054a000c53280690156023440080628083010410381f50736020405f8bee8083009c259806e807f020c00786610b1e1c0a018c5e70211009e0418031001e198401f8041004e016402d84ad0aca29a42e4847519be044424a8166804f01040408661006200fc00781d500f219a4013860f04d6254c2764027804e018c0e28606804f01cc0408027008901063308031007e01cc007808109fe018c020870900f219a402280b1004d011620b862915e202943ed80031b2601a2013c70900f212c436584bb097a12fc011813109d602d401380d900d1009e076807305fa009c3c9879b13961db44f5810302020e54022819514b20292013c0bd05a6074c01380490149010627f8063008212ec011817d03ea01e40588d951b42081c034839b000e3f5a020c041016318a40ba80a4808313fc03181d51b2a368403c820700d2001c3ed8b3c807f00c4039800f0122198420581d500f200fc27f806301da03ac1ab8d951b42081c05f8069000e0bf43d087db1d4227ac695841303ea0e6401184bb0082077c05840eb80e613fc03184dd01d60a9403a40eb81da2f1435e86c511d216fc2e383d507b202ac0ae829305f207d410380a11d4206243d289db01bd00fe018840b001e198401f80eb03ea046c53283cb14c2028208dc2a3053a35e402e81cd03521732075c0730e1603ac03a8049810e0a9466d80490d620a4411040eb8e16102c3018075054a336c04986b105262e2a03ac629014900fe0078031007e102c0ea80791b4201a46ca8207000e21240408023022204c40fa84e7036615fc2e48c31095610a447480de807f01cc330807503ea03ac0e686ab0c5200fa075c40b03aa01e46d080691b2a081c00387db00e603ac677806281d7238453d84ab04d602ac1d6872480eb102c0ea80791b4201a46ca8207006f001c4248036807f336c0524031801e198465b80ac801f01d40fa8031010205c400780230bbe03aa016c08f005a01ca018c08f00ea07d401184bb006100f615281490c0d00c603a81f5010605c4025803100f20204334866b001e) (ReplayFast.packedGroup 6 0xd601080db023a04ac0a88088805f006c01786e3006a014c49e80f501cd014e3718827153a28ac15681b901e2038463f8b9a806b254407a80c2805f250406f81b912a9006e00d801500d203340418219013607d404880790bea00bc19680370102003c0028d250bbe212c424880514aa20345d4805f184200d4321812d0f0e20241198a19082e18ca01bc04f00a500d65d4805f01f500be152809b00f2081c00388491a4a2c24040869500e1006e00d8971003600d40368015129a1b8c41389671456031401780d117aa2bba017c1e10d2a1a9c38787110afe160c1ca802f006e0084666809900cd006e01a81d9006a01b400d809f8c4e24aa00dc0150dc603b44138a2b00361b8c4138a2b0c4e3494497401b8ce6006c08880bf006e015c0b0805c8037160c33985e9149e1c3c57783950d2a13bc00d81fd039223340a8836d069d00d600a8035129625045d8869503c2358201ac03512e200d401d86e3104e28ac4148035002a001c05a804f018a014e339809f00a6054205ace69016a1a540f040cb81e22e0407540b59e7e39a201ac015054a00d44a5894117621a546b080718bd201c201ac035015f189406a40718ce6069a01ac2a5002a04040278071081610240a8809f009a033c05785f3022200d204fc673152a019406840718dc6209c00a8101054a113402680af1cb2027c088839500e202d408684e502c6033a04fc31b089a1b8c413804f02020a940578e5902220e544ec809f00a6033c065816309d500d60978034819f0a94163403582c200d205ac6e310521e5452a80150c0e182c33081d30dea14bc06780b5151502be37180af0b86281a080c1b90a8903ee61081148017002c78f40f9801628ba079c00b08d903c60058de081df002c43e40eb801626c203cc00b00f1039e005894881c3002c4c640df8016268a06bc00b13710356005897e81a7002c49940c38016257205fc111004202fc0738116817f00dc0108d951dce0d3c11f815100ba04740b08116815f160c057403782c619dc01b4095876e1aec35e84ab012902ce4148007129902be41887f9104e28ac4148a55170a14d433080c6803b007405040ab82a602aa054c1a90031025614e80a0809712d404a403b801625ba01cc3650a9a030c00f403386ca15340618a36804304bc5d78020805b2a744e58a2b0966060416189cd025a043c0f2402b8dc60214000882880330db4069400b801600e456880eb01e1002e06b800b00720534016400b81be051c06f806f005a035401c80af0032008c50a800b096a29fc04788850055006606f80af0102012c0fa80df00de026c06a80a5012200b401d80190a6212d42c180bf040e00cc3ac87510d3a1a6c3f480a90a6e038428a8517085a048408f80b303ae08240e140df81aa00b401c837f1466332200cc039032e0062016c0ef005a051c040402d81be008c077802c8017002c01c40df81de035406f806d040d037e079868501bd03ce07780f1824a012a077c0eb00721a1406a8dbb146628f41c0846f0c0e2aa430740ed8c4e2482075c0d51991037e5c38038802f005c3f440d5807200545688039002a1a1464782a501a9035e52b803881ab1a14163846b188100ee01c817d0d1a29fc01d8ac481a705741ea40ad8812306202bc5e901d604ac02b4099823a036a017c02f02ca04d405040978eee190a04aca7d02721ee200ccd9906ea0af45268a7f1c6e056400c408d8a62160c25a8829104e20c404a87d10f5e28ac3fc808d09aa145413f859307be041a046c54104710216077886280ff04d40a98164807f01dc01f4039883e020a01bc119022e00860108135076d00d608b8bd702c900ce0bf8206805f04ac0724021825e01644648136801300cc01180f100fe002434a8073006a0084047802e801301fc03980350042023c019802301e20024002802f882e2ddc5508805006e13e2004c0210066008c03f80d501e20024046808505f200ba01ac035004200cc011807f00e61b1c04780f10d2a1c3c4258aa115c100d606a8009010a008415286bf0ee2175432b85df01ad0086019802300fe01a41558009011a021406a82f90356050c4008357012e01e401a852f006204c4135826101e612cc0108b1d18661f4c2ea883d0df6003c32e8e190bae183c025402187ea183c010403581aa02140048cdb00fe035417c8085011a050c0d580330046200404b807900d200d46ca8207000e21247148395001203c434a82930e2e02842bf81890b9a30c406f80991c3200e42ea85d70c0e012a01cc69500fe035417c8085011a050c0d580330046200404b807900d200d46ca8207000e200c03982ab082e316c01bc2eb0c3900d609d8dcd01620572019c08501aa0a9403f808d05f200cc03c80350356050c4008a3d0266025a01ac07f006601e40a380d7005b177c03482ab005900ce04280d500fe01a4004808d01fa034c0788037040e03b4056809b0a6a164425d809100722a8401980351092213452a87af020a36a43fc8ba90e2a090c3368bfa815b01fc00480ad01a900e64258591013614d45d2803881db01fc01b820701aa002403482ab015a00b201bc07f01aa0214046800900d2034c01b80f081a70a9402dc1cf0025016608e85ef0cad00be15286bf028e01e415280690ee20b1c02c805b095203b410380d30d2a00ba076c2a502ba))) (q (q (ReplayFast.packedGroup 5 0x20c03984b3082e1054019801b0102003c00285df1432025c40c827504561f3c13d83fd0259006e00a86730bd201a403c800710920e6c388869519b6196432b88251c32183200bc011015e32343718829000e37b4433805f12a100460088083002225c40088001002a005c37188271456006c0988111009e397c4ec857f112e0594056803e805f189c3128924803704c4088807f0bd219cc1db804f00b2236a00bc0110dc624e4059803a8023000400a80110036081c03c806903ea01cc00387a1109201d40988017010206cc750857f1862018a00dc01b015d004609880bf0032004200dc001002a006c00881010a1d0046098811100fe0044050829d015205742f9804f13b2225c03d83d707a202f46ca85c70b82102c23a8157007d004609881110956053c7d780e50be6049c008401b800204c400a80170dc620a400c801b12be001c4a5401b904e28ac00d8e39126d006615281751b2a03742f981a90162006200dc829000e151200bc175026204442f480170156024a00bc6730129000600a801b000201b4017806903ea020c037809b00f2012c04d80790a86081c04885f5002e212c424884d0fa6295450787f915fe1be41ab83630069005e10386730bd2026c03c85430bea162c1558ba50072005c06480471611005e25a85830e1e09fc34a8657084a042c28a8017045100be00081d90002027c000802f0c4e034a017c01b0002014c1f7401f8182189c4824001803600bc0fa808300de026c03c8069002a007c000804b801e00145a84001854a026c03c8543012217d42f486730556000404780c902261c3c023c3950d2a0072000c047109621243e983e70001011e2c185430e1e031c34a80e90fe9007e04d80790a8601a400a8207014e0ab41ae8007137e20f441f801f1092074c40780bb1746162c5498081000a177c1428ca317f20e74023402f803600542fa802f131e035c4d2888f01e6252c51186e310c2257c4148827106225c43e88a55101a283c4e587f901f21be412c8357059600d44d985df017209dc40d87b5071a090402584b7041e0bbc6878179074a01ac34c822c806b18d40df845708b616cc26a857f096212d401a402f805e259c00d802f12c600ec029c0f50dc500be00d802f0eaa1b8c41487d114ce014c4a080df0f76017e3718827153a28ac4e6882914aa33e43ca8bbf01fe1694091405380361b8c4138a2b005e1d54152801500a603d406540538dc620a43e88a6710621fe44138a9d1456295431a8673011a014c07880ef14f209fc17680a280a700842a186f9018e0d5c2bf8a8d00ee00d200ec0211d6e196432b80e300b20914095836d0039) (ReplayFast.packedGroup 4 0x29543d78da9168e1c5428a8451037d00464ac898900523112003c581013900163718829104e001c54e84a712a9000600d8083003607d40348079002e001400080150b220064037853b00e606840608063002201d200cc01b002e000400a80730032010403a401980e6006403a401b883e323400b800100360054020802e803700140578017003e007407e80af003600ac1f7401f802e000400a802f003305d401b82a51b2a007c2b481a91efe006200fc1750be601740fb804880330a940ba80a1003212ac5e38fae803b006c37188290fa2141400f886c80371d5429d84b50dc62b744148025044d00662f980930bd21ac200bc017040e0014034807300f2001c3ed8cff03e9005e6468101015d00460ba8d95010d001600880830022001400080150032005c0664011800a000400a801112e2006400b81d8802300140008015002224e400c80170a1d0046008801b003a258c70a896a803b000400a80050036004401d89630dc6287c4148a5519f21f4453388270ce603642f48c710142054c010807d02ca00c4127802c8037005400080050032005c01740198bd219cc01080d902ba007475b83b700ee01fc09d80570061005e0ba80191b2a05042f98026800b001402681f4800b004400b8079012201a40378207055a001c3ed88031092)) (q (ReplayFast.packedGroup 3 0x4200dc2a510020c6c05b8a70800f00bc00280150002003401180070016005c009c175075607040208d950da6004c0cd8060802f355425d881b0f421f6c31283031219002e312897a800f0a941e2805100b50016000816f001a008c25d800501d6037c15585810015001600a85f50002008c006816f002e001425d80850dc6006c0038984803714ec452802a800b0004011800501be1604000816f0556008c25d800d01d6002e2ef800b16a9001600a8001004605bc002802f00361984371882914aa2e14045401b8756003401e801300ca1b5c07b8298803320a41558054802f267c44185350b0212ec371882914de) (q (ReplayFast.packedGroup 2 0x5406680030001001620f8001103e000c0174001801200140418001004605bc006800b00321b8a002c00102de00540028007004612ec0068081001e018c0228072801f01cc314801b0149001e0118079013614d4006800f01020aac2ef8042800b02bc0178007000a00040b7800d00460054009801b002e) (ReplayFast.packedGroup 0 0x28083000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445020 : (runProg 6 (evenMask 217) (s2445020,get4 s2445020 0) p2445020).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  intro h27 h32 h43 h44 h51 h52 h56 h58 h59 h61 h64 h91 h100 h107 h120 h122 h125 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u115 := (R u51 Z2594 51)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445020 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3780,(R u1 Z9 1),(R u1 Z9 1)⟩,Z895,Z1710,Z2573⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3926,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1132,(R u7 Z1971 7),Z2787⟩,⟨⟨(R Z550 u44 44),Z4013,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u27 Z1383 27),Z2265,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z717 71),(R Z4112 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,(R u43 Z2383 43),Z3488⟩⟩,⟨⟨⟨Z35,Z3840,Z35,Z35⟩,(R Z1000 u116 116),Z1800,(R u52 (R u51 Z2650 51) 52)⟩,⟨⟨Z391,Z3947,Z391,Z391⟩,(R u120 Z1202 120),Z2011,(R u51 Z2824 51)⟩,⟨⟨Z599,Z4034,Z599,Z599⟩,Z1421,Z2311,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z772,Z4144,Z772,Z772⟩,(R u27 Z1552 27),Z2418,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1041,Z1892,(R Z2721 u61 61)⟩,⟨⟨Z437,Z3970,Z437,Z437⟩,(R u121 Z1252 121),(R u57 Z2081 57),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R u6 Z635 6),Z4055,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1459,Z2340,Z3339⟩,⟨(R u1 Z811 1),Z1618,Z2468,Z3661⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3906,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1091 70),(R u70 Z1935 70),Z2753⟩,⟨⟨Z472,(R Z3990 u32 32),Z472,Z472⟩,(R Z1318 u122 122),Z2158,Z3052⟩,⟨⟨(R u70 Z676 70),(R (R Z4090 u32 32) u100 100),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1491,Z2363,Z3415⟩,⟨Z860,(R u1 Z1650 1),(R u57 (R u51 Z2502 51) 57),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3794,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u27 Z900 27),Z1727,(R (R Z2589 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3934,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1148 71),(R u7 Z1977 7),(R u120 Z2792 120)⟩,⟨⟨Z566,Z4018,Z566,Z566⟩,Z1390,(R (R Z2273 u100 100) u107 107),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u71 Z726 71),Z4118,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,(R u43 Z2389 43),Z3521⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1004,Z1864,(R u52 (R u51 Z2657 51) 52)⟩,⟨⟨(R u65 Z405 65),(R Z3953 u32 32),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1216,(R u120 Z2040 120),(R u120 Z2840 120)⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,(R Z1425 u91 91),(R Z2326 u125 125),Z3317⟩,⟨⟨Z781,Z4150,Z781,Z781⟩,Z1563,(R Z2430 u107 107),Z3589⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3882,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z1051 u69 69),(R Z1904 u69 69),Z2730⟩,⟨⟨Z450,Z3976,Z450,Z450⟩,Z1269,(R u121 Z2100 121),(R u57 Z2927 57)⟩,⟨⟨(R u6 Z644 6),Z4061,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1468,Z2345,Z3373⟩,⟨(R u65 Z828 65),Z1625,(R Z2482 u128 128),Z3675⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3912,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R u70 Z1944 70),Z2761⟩,⟨⟨(R u43 Z478 43),Z3994,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u27 Z1328 27),(R Z2167 u122 122),(R (R (R Z3100 u116 116) u122 122) u128 128)⟩,⟨⟨Z686,(R Z4095 u32 32),Z686,Z686⟩,Z1508,Z2368,Z3433⟩,⟨Z871,(R u65 Z1670 65),(R u121 Z2519 121),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3811,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u51 (R u27 Z916 27) 51),Z1746,(R u52 (R u51 Z2600 51) 52)⟩,⟨⟨Z368,Z3938,Z368,Z368⟩,(R u71 Z1155 71),(R u71 Z1993 71),Z2797⟩,⟨⟨Z574,Z4023,Z574,Z574⟩,Z1413,Z2283,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4132,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,(R u43 Z2394 43),Z3539⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3863,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1022,(R Z1875 u5 5),(R u52 Z2667 52)⟩,⟨⟨(R u65 Z412 65),Z3957,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u57 Z1226 57),Z2064,(R Z2858 u115 115)⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,Z1434,Z2330,Z3321⟩,⟨⟨Z789,Z4160,Z789,Z789⟩,Z1575,Z2435,Z3602⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3895,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1063 6),(R u6 Z1915 6),Z2739⟩,⟨⟨Z457,Z3980,Z457,Z457⟩,(R Z1292 u58 58),Z2124,(R u121 Z2937 121)⟩,⟨⟨(R u6 Z653 6),Z4079,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1478 u125 125),Z2353,Z3380⟩,⟨Z840,(R Z1635 u128 128),(R Z2486 u128 128),Z3708⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3916 u100 100),(R u71 Z302 71),(R u71 Z302 71)⟩,Z1105,(R u70 Z1950 70),(R Z2776 u56 56)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z4000,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,(R (R u27 Z1345 27) u59 59),(R u43 Z2188 43),Z3158⟩,⟨⟨(R u7 Z695 7),(R Z4101 u32 32),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1512,Z2374,Z3443⟩,⟨Z878,(R u65 Z1685 65),(R u121 Z2532 121),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u51 (R u43 Z1760 43) 51),(R u51 Z2610 51)⟩,⟨⟨(R u1 Z377 1),Z3943,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u120 Z1193 120),(R u71 Z2002 71),(R u51 Z2819 51)⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,Z1417,(R Z2301 u61 61),Z3254⟩,⟨⟨(R Z760 u32 32),Z4138,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u27 Z1546 27),Z2410,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3874,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1034,Z1884,Z2706⟩,⟨⟨Z425,Z3964,Z425,Z425⟩,(R u57 Z1234 57),(R u57 Z2074 57),(R u120 Z2901 120)⟩,⟨⟨(R Z627 u69 69),(R Z4050 u32 32),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1453 u61 61),Z2334,Z3331⟩,⟨⟨(R u1 Z798 1),Z4167,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1583 u91 91),(R (R Z2461 u44 44) u64 64),Z3620⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3901,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),(R u6 Z1923 6),(R Z2748 u125 125)⟩,⟨⟨Z466,Z3984,Z466,Z466⟩,Z1297,(R (R Z2141 u44 44) u58 58),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z668 70),Z4085,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1486,Z2359,Z3386⟩,⟨Z850,(R Z1639 u128 128),(R u57 Z2493 57),Z3716⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1126 7),(R u7 Z1962 7),(R u120 Z2783 120)⟩,⟨⟨(R (R Z525 u91 91) u107 107),Z4009,(R (R Z525 u91 91) u107 107),(R (R Z525 u91 91) u107 107)⟩,Z1375,(R (R (R u43 Z2195 43) u44 44) u59 59),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z703 7),(R Z4106 u100 100),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1517,Z2379,Z3470⟩,⟨Z886,Z1695,Z2548,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3786,(R u1 Z10 1),(R u1 Z10 1)⟩,Z896,Z1716,Z2577⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3929,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1139 71),(R u7 Z1973 7),Z2788⟩,⟨⟨(R Z551 u44 44),Z4014,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u27 Z1384 27),Z2268,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z720 71),Z4114,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,Z2385,Z3491⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3841,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1001 u116 116),Z1803,(R u52 (R u51 Z2651 51) 52)⟩,⟨⟨(R u65 Z396 65),Z3948,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1204 120),Z2016,(R u120 Z2834 120)⟩,⟨⟨(R Z601 u5 5),(R Z4035 u32 32),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1422 u91 91),Z2317,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z775,Z4145,Z775,Z775⟩,(R u27 Z1553 27),Z2422,Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1043,Z1895,(R Z2722 u61 61)⟩,⟨⟨Z440,Z3973,Z440,Z440⟩,(R u121 Z1260 121),(R u57 Z2083 57),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨(R u6 Z638 6),Z4056,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1462,Z2341,Z3341⟩,⟨Z814,Z1619,Z2472,Z3663⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3907,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1093 70),(R u70 Z1938 70),Z2758⟩,⟨⟨Z473,(R Z3991 u100 100),Z473,Z473⟩,(R Z1319 u122 122),Z2161,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z677 70),(R Z4091 u32 32),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1499,Z2365,Z3417⟩,⟨Z863,(R u1 Z1653 1),(R u57 (R u51 Z2503 51) 57),Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3795,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z903 27),Z1736,(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3935,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1150 71),(R u7 Z1978 7),(R u120 Z2793 120)⟩,⟨⟨Z567,(R Z4019 u32 32),Z567,Z567⟩,Z1391,(R (R Z2274 u100 100) u107 107),Z3211⟩,⟨⟨(R u71 Z727 71),Z4120,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,Z2390,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3860,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1013,Z1866,(R u52 Z2661 52)⟩,⟨⟨(R u65 Z408 65),(R Z3954 u32 32),(R u65 Z408 65),(R u65 Z408 65)⟩,(R u57 (R u27 Z1220 27) 57),(R u120 Z2045 120),(R u120 Z2841 120)⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,(R Z1426 u91 91),(R Z2327 u125 125),Z3318⟩,⟨⟨Z784,Z4151,Z784,Z784⟩,Z1564,(R Z2431 u107 107),Z3591⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3883,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z1053 u69 69),Z1905,Z2733⟩,⟨⟨Z451,Z3977,Z451,Z451⟩,Z1275,(R u121 Z2107 121),(R u57 Z2928 57)⟩,⟨⟨(R u6 Z647 6),Z4062,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1471,Z2346,Z3375⟩,⟨(R u65 Z830 65),Z1627,Z2483,Z3690⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3913 u32 32),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1100 70),(R u70 Z1946 70),Z2762⟩,⟨⟨(R u27 Z480 27),Z3997,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u27 Z1330 27),(R Z2168 u122 122),(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u7 Z688 7),(R Z4097 u32 32),(R u7 Z688 7),(R u7 Z688 7)⟩,Z1509,Z2369,Z3434⟩,⟨Z873,(R u65 Z1673 65),(R u121 Z2522 121),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,Z925,(R u43 Z1748 43),(R u52 (R u51 Z2604 51) 52)⟩,⟨⟨(R u1 Z370 1),Z3939,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1156 71),(R u71 Z1994 71),Z2804⟩,⟨⟨Z575,Z4024,Z575,Z575⟩,Z1414,Z2289,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z735,Z4133,Z735,Z735⟩,Z1533,Z2396,Z3563⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,(R Z1025 u5 5),Z1880,(R (R u52 Z2673 52) u56 56)⟩,⟨⟨Z417,Z3958,Z417,Z417⟩,(R u57 (R u27 Z1229 27) 57),(R u57 (R u43 Z2067 43) 57),(R u120 Z2888 120)⟩,⟨⟨Z619,Z4046,Z619,Z619⟩,Z1445,Z2331,Z3323⟩,⟨⟨Z791,Z4161,Z791,Z791⟩,Z1576,(R (R Z2456 u44 44) u64 64),Z3603⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3896,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1067 6),(R u6 Z1918 6),Z2742⟩,⟨⟨Z459,Z3981,Z459,Z459⟩,(R Z1293 u58 58),Z2135,(R u121 Z2938 121)⟩,⟨⟨(R u70 Z661 70),Z4081,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2356,Z3382⟩,⟨Z845,(R Z1636 u128 128),(R Z2487 u128 128),Z3710⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3917,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1110,(R u70 Z1951 70),(R u120 Z2780 120)⟩,⟨⟨Z501,Z4001,Z501,Z501⟩,(R (R u27 Z1346 27) u59 59),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3178⟩,⟨⟨(R u7 Z697 7),(R Z4102 u100 100),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1513,Z2376,Z3445⟩,⟨Z880,Z1687,(R Z2537 u115 115),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,Z988,(R u51 (R u43 Z1763 43) 51),(R u51 Z2613 51)⟩,⟨⟨(R u1 Z379 1),Z3944,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u120 Z1196 120),(R u71 Z2003 71),Z2820⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,Z1418,(R Z2302 u61 61),Z3255⟩,⟨⟨(R Z763 u32 32),Z4139,(R Z763 u32 32),(R Z763 u32 32)⟩,(R u27 Z1547 27),Z2411,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3875,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1035,Z1886,Z2707⟩,⟨⟨Z431,Z3965,Z431,Z431⟩,(R u57 Z1235 57),(R u57 (R u43 Z2076 43) 57),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R Z628 u69 69),(R Z4051 u100 100),(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1454 u61 61),Z2335,Z3333⟩,⟨(R u1 Z802 1),(R Z1585 u91 91),Z2462,Z3632⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3903,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1079,(R u6 Z1924 6),(R Z2750 u125 125)⟩,⟨⟨Z468,Z3987,Z468,Z468⟩,Z1307,(R (R Z2143 u44 44) u58 58),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u70 Z670 70),Z4087,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1487,Z2360,Z3390⟩,⟨Z854,Z1640,(R u57 Z2496 57),Z3718⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3923,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1127 7),(R u7 Z1965 7),Z2784⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4010,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,(R u27 Z1377 27),(R (R u43 Z2196 43) u59 59),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u7 Z704 7),(R Z4108 u100 100),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1518,Z2380,Z3472⟩,⟨Z889,Z1701,(R u52 Z2554 52),Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3787,(R u1 Z11 1),(R u1 Z11 1)⟩,Z898,Z1724,Z2586⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3930,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R u7 Z1974 7),(R u120 Z2790 120)⟩,⟨⟨(R Z552 u44 44),Z4015,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u27 Z1385 27),(R (R Z2270 u100 100) u107 107),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u71 Z721 71),Z4115,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,(R u43 Z2387 43),Z3495⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3854,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1002 u116 116),Z1852,(R u52 (R u51 Z2655 51) 52)⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u120 Z1207 120),Z2022,(R u120 Z2835 120)⟩,⟨⟨(R Z602 u5 5),(R Z4036 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1423 u91 91),(R Z2323 u125 125),(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z777,Z4146,Z777,Z777⟩,(R Z1558 u32 32),Z2424,Z3578⟩⟩,⟨⟨⟨Z161,Z3880,Z161,Z161⟩,Z1045,(R Z1900 u69 69),(R Z2726 u61 61)⟩,⟨⟨Z442,Z3974,Z442,Z442⟩,(R u121 Z1261 121),(R u121 Z2096 121),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨(R u6 Z641 6),Z4058,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1465,Z2342,Z3351⟩,⟨(R u65 Z821 65),Z1621,Z2476,Z3665⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3908,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u70 Z1095 70),(R u70 Z1940 70),Z2759⟩,⟨⟨Z474,(R Z3992 u100 100),Z474,Z474⟩,(R Z1320 u122 122),(R Z2164 u122 122),Z3088⟩,⟨⟨(R u70 Z679 70),(R Z4093 u32 32),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1500,Z2366,Z3420⟩,⟨Z866,(R u1 Z1656 1),(R u57 Z2505 57),Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 (R u27 Z907 27) 51),(R Z1741 u100 100),(R Z2592 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3936,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1152 71),(R u71 Z1988 71),(R u120 Z2794 120)⟩,⟨⟨Z568,(R Z4020 u100 100),Z568,Z568⟩,Z1395,Z2276,Z3231⟩,⟨⟨(R u71 Z729 71),Z4121,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,Z2392,Z3524⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3861,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1017,Z1869,(R u52 Z2662 52)⟩,⟨⟨(R u65 Z409 65),(R Z3955 u100 100),(R u65 Z409 65),(R u65 Z409 65)⟩,(R u57 Z1223 57),(R u120 Z2051 120),Z2846⟩,⟨⟨Z613,Z4041,Z613,Z613⟩,Z1428,(R Z2328 u125 125),Z3319⟩,⟨⟨Z786,Z4152,Z786,Z786⟩,Z1569,(R Z2433 u107 107),Z3593⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3885,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z1054 u69 69),(R u6 Z1909 6),Z2736⟩,⟨⟨Z453,Z3978,Z453,Z453⟩,Z1281,(R u121 Z2109 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u6 Z650 6),(R Z4077 u32 32),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2348,Z3376⟩,⟨(R u65 Z835 65),Z1630,(R Z2484 u128 128),Z3696⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3914 u32 32),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1102 70),(R u70 Z1947 70),Z2770⟩,⟨⟨(R u43 (R u27 Z484 27) 43),Z3998,(R u43 (R u27 Z484 27) 43),(R u43 (R u27 Z484 27) 43)⟩,(R u27 Z1334 27),(R Z2169 u122 122),(R (R Z3102 u116 116) u122 122)⟩,⟨⟨(R u7 Z691 7),(R Z4099 u32 32),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1510,Z2371,Z3437⟩,⟨Z875,(R u65 Z1676 65),(R u121 Z2523 121),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z949 u91 91) u115 115),(R u43 Z1751 43),(R u51 Z2606 51)⟩,⟨⟨(R u1 Z373 1),Z3941,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u71 Z1999 71),Z2806⟩,⟨⟨Z577,Z4025,Z577,Z577⟩,Z1415,(R Z2297 u61 61),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z739,Z4135,Z739,Z739⟩,Z1534,(R u43 Z2399 43),Z3564⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1027 u5 5),Z1881,Z2700⟩,⟨⟨Z421,Z3961,Z421,Z421⟩,(R u57 (R u27 Z1231 27) 57),(R u57 Z2070 57),(R u120 Z2889 120)⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,(R Z1450 u61 61),Z2332,Z3327⟩,⟨⟨Z792,Z4165,Z792,Z792⟩,(R Z1581 u91 91),(R (R Z2458 u44 44) u64 64),Z3606⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3897,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1074 6),(R u6 Z1920 6),Z2745⟩,⟨⟨Z460,Z3982,Z460,Z460⟩,(R Z1294 u58 58),(R (R Z2138 u44 44) u58 58),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z664 70),Z4082,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2357,Z3384⟩,⟨Z847,(R Z1637 u128 128),Z2488,Z3712⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3918,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1122 7),Z1952,(R u120 Z2781 120)⟩,⟨⟨(R Z522 u107 107),Z4002,(R Z522 u107 107),(R Z522 u107 107)⟩,(R (R u27 Z1347 27) u59 59),(R (R (R u43 Z2193 43) u44 44) u59 59),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z700 7),(R Z4104 u100 100),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1514,Z2377,Z3446⟩,⟨Z882,Z1693,Z2541,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,Z989,(R (R (R Z1796 u100 100) u107 107) u115 115),(R (R u51 Z2620 51) u59 59)⟩,⟨⟨(R u1 Z382 1),Z3945,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u120 Z1198 120),(R u71 Z2004 71),Z2821⟩,⟨⟨Z590,Z4031,Z590,Z590⟩,Z1419,Z2304,Z3257⟩,⟨⟨Z768,Z4140,Z768,Z768⟩,Z1549,Z2412,Z3570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3876,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1037,Z1889,Z2712⟩,⟨⟨Z433,Z3966,Z433,Z433⟩,(R u121 Z1249 121),(R u57 (R u43 Z2078 43) 57),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R Z630 u69 69),Z4052,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1456,Z2337,Z3335⟩,⟨(R u1 Z804 1),(R Z1586 u91 91),Z2463,Z3633⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3904,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1086 70),(R u6 Z1925 6),(R Z2751 u125 125)⟩,⟨⟨Z469,Z3988,Z469,Z469⟩,Z1312,Z2154,(R u121 Z3026 121)⟩,⟨⟨(R u70 Z673 70),Z4088,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1488,Z2361,Z3408⟩,⟨Z856,(R u1 Z1644 1),(R u57 Z2497 57),Z3719⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3924,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1129 7),(R u7 Z1967 7),Z2785⟩,⟨⟨Z527,Z4011,Z527,Z527⟩,(R u27 Z1378 27),Z2261,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4110 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1519,Z2381,Z3483⟩,⟨Z892,Z1704,Z2560,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z899,Z1725,(R (R Z2588 u116 116) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3933,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1146 71),(R u7 Z1976 7),(R u120 Z2791 120)⟩,⟨⟨Z564,Z4016,Z564,Z564⟩,Z1389,(R (R Z2271 u100 100) u107 107),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4116,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,(R u43 Z2388 43),Z3517⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z1003 u116 116),Z1860,(R u52 (R u51 Z2656 51) 52)⟩,⟨⟨(R u65 Z403 65),Z3952,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1210,(R Z2034 u56 56),(R u120 Z2836 120)⟩,⟨⟨Z609,Z4037,Z609,Z609⟩,(R Z1424 u91 91),(R Z2325 u125 125),(R Z3263 u125 125)⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1562,(R Z2429 u107 107),Z3579⟩⟩,⟨⟨⟨Z164,Z3881,Z164,Z164⟩,Z1048,(R Z1901 u69 69),Z2729⟩,⟨⟨Z443,Z3975,Z443,Z443⟩,(R Z1263 u91 91),(R u121 Z2098 121),(R u57 Z2926 57)⟩,⟨⟨(R u6 Z642 6),Z4060,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1466,Z2343,Z3372⟩,⟨(R u65 Z824 65),Z1624,Z2479,Z3670⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3911,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R u70 Z1941 70),Z2760⟩,⟨⟨(R u27 Z477 27),Z3993,(R u27 Z477 27),(R u27 Z477 27)⟩,(R Z1321 u122 122),(R Z2166 u122 122),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z682,(R Z4094 u32 32),Z682,Z682⟩,(R Z1502 u32 32),Z2367,Z3432⟩,⟨Z868,(R u1 Z1659 1),(R u57 Z2506 57),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 (R u27 Z913 27) 51),(R Z1742 u100 100),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3937,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2796⟩,⟨⟨Z569,Z4021,Z569,Z569⟩,Z1412,Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z730 71),Z4122,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,(R u43 Z2393 43),Z3531⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3862,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1019,(R Z1874 u5 5),(R u52 Z2663 52)⟩,⟨⟨(R u65 Z411 65),(R Z3956 u100 100),(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1225 57),(R Z2059 u100 100),Z2847⟩,⟨⟨Z616,Z4043,Z616,Z616⟩,Z1431,Z2329,Z3320⟩,⟨⟨Z787,Z4159,Z787,Z787⟩,Z1570,(R Z2434 u107 107),Z3596⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3886,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1057,(R u6 Z1912 6),Z2738⟩,⟨⟨Z454,Z3979,Z454,Z454⟩,(R Z1291 u58 58),Z2117,(R u121 Z2936 121)⟩,⟨⟨(R u6 Z651 6),(R Z4078 u100 100),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1477 u125 125),Z2351,Z3378⟩,⟨(R u65 Z837 65),Z1634,(R Z2485 u128 128),Z3707⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3915 u100 100),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1103 70),(R u70 Z1949 70),Z2771⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3999,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R (R u27 Z1344 27) u59 59),(R u43 Z2185 43),(R (R (R Z3104 u116 116) u122 122) u128 128)⟩,⟨⟨(R u7 Z694 7),(R Z4100 u32 32),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1511,Z2372,Z3441⟩,⟨Z876,(R u65 Z1684 65),(R u121 Z2531 121),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z950 u91 91) u115 115),(R u51 (R u43 Z1754 43) 51),(R u51 Z2607 51)⟩,⟨⟨(R u1 Z376 1),Z3942,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1164,(R u71 Z2000 71),(R u51 Z2817 51)⟩,⟨⟨Z578,Z4027,Z578,Z578⟩,Z1416,(R Z2299 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z746,Z4137,Z746,Z746⟩,(R u27 Z1545 27),(R u43 Z2401 43),Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3873,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1032,Z1883,Z2703⟩,⟨⟨Z424,Z3963,Z424,Z424⟩,(R u57 (R u27 Z1232 27) 57),(R u57 Z2072 57),(R u120 Z2895 120)⟩,⟨⟨Z625,Z4049,Z625,Z625⟩,(R Z1451 u61 61),Z2333,Z3328⟩,⟨⟨(R u1 Z795 1),Z4166,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1582 u91 91),(R (R Z2460 u44 44) u64 64),Z3613⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3900,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),(R u6 Z1921 6),(R Z2747 u125 125)⟩,⟨⟨Z463,Z3983,Z463,Z463⟩,(R Z1295 u58 58),(R (R Z2140 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u70 Z667 70),Z4083,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2358,Z3385⟩,⟨Z849,(R Z1638 u128 128),(R u57 (R u51 Z2490 51) 57),Z3713⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3921,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1124 7),Z1958,(R u120 Z2782 120)⟩,⟨⟨(R (R Z524 u91 91) u107 107),Z4005,(R (R Z524 u91 91) u107 107),(R (R Z524 u91 91) u107 107)⟩,(R (R u27 Z1348 27) u59 59),(R (R (R u43 Z2194 43) u44 44) u59 59),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z701 7),(R Z4105 u100 100),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1516,Z2378,Z3469⟩,⟨Z884,Z1694,Z2547,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3839,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z999 u116 116),(R (R (R Z1797 u100 100) u107 107) u115 115),(R u52 (R u51 Z2649 51) 52)⟩,⟨⟨(R u1 Z386 1),Z3946,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1200,Z2005,(R u51 Z2823 51)⟩,⟨⟨Z596,Z4032,Z596,Z596⟩,Z1420,Z2306,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,Z1550,Z2416,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1039,Z1890,Z2713⟩,⟨⟨Z434,Z3969,Z434,Z434⟩,(R u121 Z1251 121),(R u57 (R u43 Z2080 43) 57),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z633,Z4054,Z633,Z633⟩,Z1457,Z2339,Z3337⟩,⟨(R u1 Z806 1),Z1614,Z2466,Z3641⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3905,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1089 70),Z1926,(R Z2752 u125 125)⟩,⟨⟨Z471,(R Z3989 u32 32),Z471,Z471⟩,(R Z1317 u122 122),Z2156,(R (R (R Z3050 u91 91) u107 107) u115 115)⟩,⟨⟨(R u70 Z674 70),Z4089,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1490,Z2362,Z3412⟩,⟨Z858,(R u1 Z1647 1),(R u57 (R u51 Z2499 51) 57),Z3721⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3925,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1130 7),(R u7 Z1968 7),Z2786⟩,⟨⟨Z528,Z4012,Z528,Z528⟩,(R u27 Z1379 27),Z2262,Z3204⟩,⟨⟨(R u71 Z714 71),(R Z4111 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,Z2382,Z3486⟩,⟨Z894,Z1707,(R Z2566 u58 58),Z3778⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445020 ok2445020)
