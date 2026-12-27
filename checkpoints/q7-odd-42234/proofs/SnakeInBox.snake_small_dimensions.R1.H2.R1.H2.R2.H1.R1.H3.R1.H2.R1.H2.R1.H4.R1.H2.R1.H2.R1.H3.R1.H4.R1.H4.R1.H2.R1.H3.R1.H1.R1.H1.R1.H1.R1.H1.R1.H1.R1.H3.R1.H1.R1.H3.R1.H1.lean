import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s1821854 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 125356405981236) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 120960574849172) (lf 140203773485287)) (node (lf 10256777031044749778962) (lf 105016045559987) (lf 139103053717661) (lf 210015244632126)) (node (lf 12819095703) (lf 55531042086981) (lf 15504007331) (lf 3260715)) (node (lf 26940786663461) (lf 6241787981) (lf 130307900137643) (lf 3457383))) (node (node (node (lf 647215) (lf 1736788) (lf 647215) (lf 647215)) (lf 3959857203) (lf 14564384981) (lf 1657386792662171696)) (node (lf 101715631349897) (lf 33539064504349) (lf 14967038159) (lf 17249067233)) (node (lf 11476967587) (lf 1468220762757849154) (lf 1062977070778040516) (lf 3522871)) (node (lf 1400875) (lf 5436465223) (lf 62129722662989) (lf 3473779))) (node (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (lf 11363464596172608667668) (lf 14967087307) (lf 9445818463007429755056)) (node (lf 837756402579759250) (lf 1135011022429913260) (lf 141302345490653) (lf 3547567)) (node (lf 55528894341157) (lf 14564335815) (lf 1071984270166999206) (lf 3227975)) (node (lf 3020251173) (lf 16040845519) (lf 132507057823949) (lf 3408255))) (node (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674166186006) (lf 68725718556701) (lf 208915598770268)) (node (lf 8117414157133615939732) (lf 139650796044462) (lf 9445746396616225063072) (lf 3227927)) (node (lf 1026919682631073957) (lf 1044953874766020744) (lf 1908965) (lf 3490135)) (node (lf 3288719399) (lf 5704933443) (lf 62129856897103) (lf 139648178307096)))) (node (node (node (node (lf 13020446866) (lf 138550545711156) (lf 13020446866) (lf 13020446866)) (lf 62125695688745) (lf 47834326425623) (lf 140203773485231)) (node (lf 86871620378770) (lf 103916399583387) (lf 69825498701911) (lf 141304358887647)) (node (lf 53328528777241) (lf 15369543875) (lf 1876069) (lf 3309873)) (node (lf 101716705222823) (lf 7315628109) (lf 1071986469458690250) (lf 3309933))) (node (node (node (lf 1695919) (lf 1884262) (lf 1695919) (lf 1695919)) (lf 12550840499) (lf 1777879) (lf 132507192107217)) (node (lf 7969822190145161560200) (lf 68723570810925) (lf 17114587295) (lf 1157564759124345056)) (node (lf 12013854883) (lf 15503777987) (lf 1062977070777794724) (lf 3522875)) (node (lf 129204361732267) (lf 6375989319) (lf 68726792429613) (lf 3449251))) (node (node (node (lf 29138736029715) (lf 128657222615126) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 14899970250) (lf 203416228479026)) (node (lf 6241361941) (lf 1564735) (lf 141302345490593) (lf 3244301)) (node (lf 125905424130211) (lf 14564335813) (lf 132506789404901) (lf 3178833)) (node (lf 7315234853) (lf 62128917192781) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (lf 3825639465) (lf 16980386013) (lf 1711436585126035516)) (node (lf 6375612447) (lf 4765294659) (lf 6778806339) (lf 3244315)) (node (lf 6912548903) (lf 113813212455107) (lf 16175145129) (lf 3440993)) (node (lf 7449468971) (lf 1744981) (lf 69826438324271) (lf 117659019165736)))) (node (node (node (node (lf 368669) (lf 117660227125306) (lf 368669) (lf 368669)) (lf 132503030849705) (lf 1540282755446259734) (lf 9372026984762366017710)) (node (lf 1253401) (lf 102816351084699) (lf 69825364418639) (lf 140754603065566)) (node (lf 123156108132508) (lf 14295867589) (lf 1603340847750594596) (lf 3473717)) (node (lf 128105521160357) (lf 15906480331) (lf 1071985919098699946) (lf 3408241))) (node (node (node (lf 3422724115) (lf 2080894) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 123709622493337) (lf 141303419363505)) (node (lf 10671595675) (lf 103916399665325) (lf 1843297) (lf 3219847)) (node (lf 8338730055520019054755) (lf 127007486173379) (lf 61029808136231) (lf 3350935)) (node (lf 102816082649251) (lf 14027448519) (lf 132507057873101) (lf 3391869))) (node (node (node (lf 29139004497941) (lf 125359358771296) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571348) (lf 14899822746) (lf 17248886969)) (node (lf 12684861595) (lf 69823216705583) (lf 141302345474257) (lf 3162383)) (node (lf 99517413531813) (lf 14564237449) (lf 16175145191) (lf 3391829)) (node (lf 11879686309) (lf 15101206735) (lf 8855504637150434525356) (lf 1245208))) (node (node (node (lf 954862087519248530) (lf 138554169589866) (lf 954862087519248530) (lf 954862087519248530)) (lf 12416622761) (lf 14832803997) (lf 141304224522429)) (node (lf 6375596055) (lf 13624713411) (lf 6913024035) (lf 3178789)) (node (lf 127004935774371) (lf 15772262603) (lf 59930565173291) (lf 3391845)) (node (lf 11879702699) (lf 1531274456545771540) (lf 140203907735787) (lf 131952670539816)))) (node (node (node (node (lf 1679533) (lf 128655343566906) (lf 1679533) (lf 1679533)) (lf 131953275027624) (lf 122060287959238) (lf 9372022478413690945710)) (node (lf 101715094462601) (lf 846779546229620890) (lf 17114603743) (lf 17249067261)) (node (lf 2617548835) (lf 1026937276964839618) (lf 128108474425509) (lf 3408183)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 68726792478821) (lf 3506545))) (node (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608782372) (lf 1843417) (lf 9445818464107210014896)) (node (lf 102815008776339) (lf 139100906021021) (lf 12986944728738600452128) (lf 3416479)) (node (lf 55528894275619) (lf 14027382981) (lf 1612349146650951718) (lf 3227973)) (node (lf 837765199746654370) (lf 14966972619) (lf 130307900350637) (lf 3506557))) (node (node (node (lf 10182981046451145187346) (lf 138553498501216) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 4228276263) (lf 53332555767837) (lf 17181638840)) (node (lf 14832378013) (lf 11732696719070832476190) (lf 8302034753247350751392) (lf 3293455)) (node (lf 810742502202319010) (lf 1044953874766020804) (lf 15638257833) (lf 3359063)) (node (lf 15906218149) (lf 16174948557) (lf 1957999) (lf 126454038577176))) (node (node (node (lf 2080579607) (lf 139654889193596) (lf 2080579607) (lf 2080579607)) (lf 1531963) (lf 139103322218709) (lf 139104060407996)) (node (lf 14966595743) (lf 15235375299) (lf 15369789635) (lf 3408169)) (node (lf 126455112851618) (lf 1053955576194228418) (lf 13355938164155175485482) (lf 3539301)) (node (lf 11745452199) (lf 121510330671253) (lf 132507192058063) (lf 1474612))))) (node (node (node (node (node (lf 1335443) (lf 126455917625396) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 990910679573102740) (lf 131407411994831)) (node (lf 87421443301523) (lf 105016045559979) (lf 9298167940976408625308) (lf 210015244501054)) (node (lf 14966579351) (lf 1459212463857246274) (lf 15772442819) (lf 3309867)) (node (lf 10920724719606218145828) (lf 7315529805) (lf 131407411962059) (lf 3539303))) (node (node (node (lf 148439304618014) (lf 1753174) (lf 148439304618014) (lf 148439304618014)) (lf 3557187619) (lf 14564384981) (lf 1657386792661942320)) (node (lf 7969714099905612644488) (lf 68723570860085) (lf 17114587351) (lf 17249050865)) (node (lf 12013838499) (lf 1468229558850871362) (lf 1062977070778040484) (lf 3359035)) (node (lf 58827831861283) (lf 6376005711) (lf 68727060930637) (lf 3506547))) (node (node (node (lf 12013756563) (lf 123159664394326) (lf 12013756563) (lf 12013756563)) (lf 101716973740197) (lf 14967087259) (lf 811091)) (node (lf 1946378261) (lf 1135011022429913244) (lf 123710025179345) (lf 3383707)) (node (lf 10773348923201055662114) (lf 14027382921) (lf 1044962122311188646) (lf 3342663)) (node (lf 7315234859) (lf 8781650092566125297862) (lf 132507057823917) (lf 3441023))) (node (node (node (lf 117110136283283) (lf 138553766936676) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103722518) (lf 12839366271999003951132) (lf 208915598770236)) (node (lf 1302559) (lf 139650796044446) (lf 1859683) (lf 3490073)) (node (lf 1368103) (lf 1044953874766004360) (lf 15638241449) (lf 3277149)) (node (lf 4228259887) (lf 5704933395) (lf 62129856897071) (lf 102265856147496)))) (node (node (node (node (lf 1122313) (lf 139650057355316) (lf 1122313) (lf 1122313)) (lf 1369121227842879528) (lf 1540282755446358086) (lf 140203773452495)) (node (lf 117657945956498) (lf 105015911276715) (lf 53332690001951) (lf 141304358887615)) (node (lf 1297054836638056472) (lf 117111747289283) (lf 59930162520133) (lf 3375413)) (node (lf 101716168335497) (lf 14027432139) (lf 1071986469458690218) (lf 3342701))) (node (node (node (lf 13825851550) (lf 1917034) (lf 13825851550) (lf 13825851550)) (lf 12148170915) (lf 14564384921) (lf 132507192107185)) (node (lf 1269787) (lf 68723570810909) (lf 140202699579599) (lf 3162371)) (node (lf 15235080355) (lf 14430101703) (lf 1892455) (lf 3178813)) (node (lf 102815948431523) (lf 7449731143) (lf 110016382146554406048989228) (lf 3187075))) (node (node (node (lf 46730922074131) (lf 131955757547606) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 14899970202) (lf 1859763)) (node (lf 6241624093) (lf 4228341807) (lf 123709890961617) (lf 3260685)) (node (lf 99517413499043) (lf 15638077637) (lf 15638257893) (lf 3211601)) (node (lf 11611234469) (lf 1513262256791076940) (lf 139104127590573) (lf 92369177608216))) (node (node (node (lf 810733705035423890) (lf 138553901154406) (lf 810733705035423890) (lf 810733705035423890)) (lf 3825639449) (lf 15101304989) (lf 1711436585126035516)) (node (lf 2080595991) (lf 5033730115) (lf 6778806307) (lf 3277083)) (node (lf 6912532515) (lf 13893214411) (lf 1908905) (lf 3490145)) (node (lf 4228243495) (lf 51132995625029) (lf 69826438291535) (lf 123156577386536)))) (node (node (node (node (lf 147339658756124) (lf 123157785346106) (lf 147339658756124) (lf 147339658756124)) (lf 132503030833321) (lf 12617996332616565440534) (lf 8855513644349823500462)) (node (lf 18143619768341) (lf 855787295844221098) (lf 69825364418591) (lf 140754603065534)) (node (lf 123156108132504) (lf 15369609413) (lf 1603336999258325028) (lf 3506485)) (node (lf 101716705222793) (lf 14027432133) (lf 1941613) (lf 3441009))) (node (node (node (lf 1812127763) (lf 117661971955796) (lf 1812127763) (lf 1812127763)) (lf 837768498751226002) (lf 1777877) (lf 141303419347177)) (node (lf 102814874558611) (lf 103916399665309) (lf 53332690051153) (lf 3227907)) (node (lf 1351717) (lf 127008023044291) (lf 1612349146651181126) (lf 3547567)) (node (lf 129204361715875) (lf 14966989007) (lf 132507057873069) (lf 3416479))) (node (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 828761849185206420) (lf 1810525) (lf 17248755897)) (node (lf 14832345243) (lf 69823216705567) (lf 141302345474209) (lf 3211535)) (node (lf 125905692598437) (lf 15637979273) (lf 16175145191) (lf 3424597)) (node (lf 12685025453) (lf 16174948559) (lf 9298240007368015970476) (lf 117657945423896))) (node (node (node (lf 954862087519273109) (lf 139653681234026) (lf 954862087519273109) (lf 954862087519273109)) (lf 12416622745) (lf 16980353229) (lf 140754468831452)) (node (lf 6375858207) (lf 15235326147) (lf 7181459523) (lf 3227941)) (node (lf 127005338443943) (lf 13893198019) (lf 61030076801067) (lf 3424613)) (node (lf 11879702695) (lf 1531270608053633044) (lf 132507192090831) (lf 138549740404776)))) (node (node (node (node (lf 13691617436) (lf 131953878499386) (lf 13691617436) (lf 13691617436)) (lf 131953275011240) (lf 122060287959190) (lf 1974385)) (node (lf 119309428007063) (lf 855786745484361882) (lf 15101321375) (lf 141304359002353)) (node (lf 2885984291) (lf 1630279) (lf 130307766132933) (lf 3424567)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 59930565189677) (lf 3359091))) (node (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782356) (lf 15101272217) (lf 8892402629997261095088)) (node (lf 10671579283) (lf 139100905971885) (lf 1585320401457250336) (lf 3449251)) (node (lf 29140078370853) (lf 14564253893) (lf 13208364209366475784230) (lf 3342661)) (node (lf 1053937981860438178) (lf 16040714443) (lf 139104127639757) (lf 3539325))) (node (node (node (lf 86321931657363) (lf 139653010145376) (lf 86321931657363) (lf 86321931657363)) (lf 3422871575) (lf 68725987057741) (lf 15571026104)) (node (lf 12684861589) (lf 140200551866543) (lf 9445746397716005191840) (lf 3326223)) (node (lf 1026915284316102818) (lf 972891882010476680) (lf 15638257833) (lf 3408215)) (node (lf 15906349229) (lf 16175079633) (lf 62129856929895) (lf 128653061865496))) (node (node (lf 5838675991) (lf 11584834534455804051498) (lf 123709890928797) (lf 2089087)) (node (lf 10671579287) (lf 1017924579749298371) (lf 15369789603) (lf 3457321)) (node (lf 126455515512999) (lf 5167996997) (lf 131407546245347) (lf 3359079)) (node (lf 12819226795) (lf 120960776315076) (lf 132507192058031) (lf 116560312827956))))) (node (node (node (node (node (lf 1597587) (lf 128654940913716) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 1761367) (lf 131407411994799)) (node (lf 118207768879251) (lf 105016045559963) (lf 1826911) (lf 1720444884026638398)) (node (lf 14966841503) (lf 1459221259950268482) (lf 15772442787) (lf 3178801)) (node (lf 10920724715757726105608) (lf 6241755205) (lf 131407411962027) (lf 3391851))) (node (node (node (lf 1433759) (lf 1835104) (lf 1433759) (lf 1433759)) (lf 483379) (lf 119311441764505) (lf 132507192107241)) (node (lf 7969822186296669536392) (lf 68723570860077) (lf 14967038111) (lf 17249050849)) (node (lf 15235063971) (lf 13893165251) (lf 1044961022799544484) (lf 3391803)) (node (lf 10994736874783114616866) (lf 7449747535) (lf 68727060930605) (lf 3539315))) (node (node (node (lf 801725406134829203) (lf 125358687682646) (lf 801725406134829203) (lf 801725406134829203)) (lf 101716973740181) (lf 14832722075) (lf 811059)) (node (lf 6241361947) (lf 1135011022429847708) (lf 141302345490649) (lf 3178765)) (node (lf 95119098552483) (lf 15638143175) (lf 1071984270166769830) (lf 3162443)) (node (lf 4094042157) (lf 1712209) (lf 139104396091597) (lf 3473791))) (node (node (node (lf 117108525703317) (lf 139653278580836) (lf 117108525703317) (lf 117108525703317)) (lf 1396149972701069334) (lf 15101305045) (lf 208915598639164)) (node (lf 2214846491) (lf 139650795946142) (lf 6913040483) (lf 3162395)) (node (lf 56627600613411) (lf 1663051) (lf 15638241449) (lf 3318163)) (node (lf 7449485359) (lf 5839151171) (lf 69826572574767) (lf 1376296)))) (node (node (node (node (lf 11342651529) (lf 1523770) (lf 11342651529) (lf 11342651529)) (lf 1369155862660497452) (lf 1540282755446358038) (lf 140203773452463)) (node (lf 117658348617879) (lf 105015911276699) (lf 69825498701903) (lf 141304358756543)) (node (lf 123705863938201) (lf 125907840311491) (lf 59930162520101) (lf 3391797)) (node (lf 97318121808009) (lf 13758980293) (lf 1071986469458493610) (lf 3285391))) (node (node (node (lf 1204243) (lf 1966192) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 15101272277) (lf 141303419363561)) (node (lf 32437539397651) (lf 11658617006051033448476) (lf 140202699579551) (lf 3187075)) (node (lf 12013887651) (lf 15503843527) (lf 61029808365639) (lf 3309885)) (node (lf 129204227498147) (lf 7449862223) (lf 132507057873125) (lf 3219847))) (node (node (node (lf 46731190509587) (lf 138552827412566) (lf 46731190509587) (lf 46731190509587)) (lf 103915996881045) (lf 122060556288154) (lf 1851570)) (node (lf 10805813403) (lf 4228341791) (lf 141302345474265) (lf 3293453)) (node (lf 125905692565667) (lf 14027366537) (lf 15638257893) (lf 3342673)) (node (lf 12684992683) (lf 1513271052884099148) (lf 9298240007368016167116) (lf 98966247473176))) (node (node (node (lf 954848893111279762) (lf 139653412798566) (lf 954848893111279762) (lf 954848893111279762)) (lf 3825541145) (lf 14832804045) (lf 141304224653533)) (node (lf 6375596059) (lf 6644359235) (lf 7181492323) (lf 3178785)) (node (lf 6912598055) (lf 13758980291) (lf 1925227) (lf 3514795)) (node (lf 7449468967) (lf 46734814781461) (lf 69826438291503) (lf 125355600674856)))) (node (node (node (node (lf 1417373) (lf 125356808634426) (lf 1417373) (lf 1417373)) (lf 97318457409704) (lf 122610110881991) (lf 9372026984762365821102)) (node (lf 10330428896601853558792) (lf 855787295844221082) (lf 15101321431) (lf 140754602934462)) (node (lf 123156108116120) (lf 15369674949) (lf 1603340847750348836) (lf 3522869)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 62129722712165) (lf 3457393))) (node (node (node (lf 5570256915) (lf 123159530176596) (lf 5570256915) (lf 5570256915)) (lf 1482805) (lf 14564368537) (lf 141303419314353)) (node (lf 10537361555) (lf 139100906021045) (lf 1585320401457348688) (lf 3326211)) (node (lf 29139809902627) (lf 127008023109831) (lf 1612349146651181094) (lf 3178821)) (node (lf 129205167055019) (lf 16040730831) (lf 139104127639781) (lf 3441021))) (node (node (node (lf 46732801155093) (lf 128657893703776) (lf 46732801155093) (lf 46732801155093)) (lf 846776247694688404) (lf 53332555767885) (lf 17181769944)) (node (lf 10805813397) (lf 8523341871) (lf 141302345375905) (lf 3244303)) (node (lf 125906229469349) (lf 15638143185) (lf 132506789404841) (lf 3473749)) (node (lf 15906250925) (lf 132506252353743) (lf 9298226494919463764140) (lf 123155503644696))) (node (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 12416524441) (lf 16980353181) (lf 140754468831420)) (node (lf 10805829787) (lf 13624729795) (lf 15504023779) (lf 3309861)) (node (lf 127005338427555) (lf 15772278987) (lf 13355938164705535475786) (lf 3457381)) (node (lf 12819243183) (lf 1531274456545656852) (lf 132507192090799) (lf 139649252048936)))) (node (node (node (node (lf 385055) (lf 138550948364346) (lf 385055) (lf 385055)) (lf 1466419) (lf 118761685827734) (lf 62129856946225)) (node (lf 101715631349909) (lf 1548349) (lf 140202833862863) (lf 141304359002337)) (node (lf 6644129827) (lf 56630687883331) (lf 128108474179749) (lf 3473719)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 68726792478797) (lf 3391859))) (node (node (node (lf 12013707411) (lf 131955623329876) (lf 12013707411) (lf 12013707411)) (lf 11363446580124630417428) (lf 15101272217) (lf 9445818464107209818288)) (node (lf 12550660251) (lf 139100905971869) (lf 1585320401323032608) (lf 3482023)) (node (lf 55528357437477) (lf 15637995717) (lf 131407143297191) (lf 3162439)) (node (lf 1053944579064422562) (lf 14966972615) (lf 139104127639725) (lf 3359103))) (node (node (node (lf 99516071190675) (lf 126459138850916) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973103820838) (lf 68725987057693) (lf 140753059381432)) (node (lf 14832345237) (lf 140200551866527) (lf 9445746397716005126304) (lf 3522835)) (node (lf 1026919682362613922) (lf 1044949476048404616) (lf 16175145189) (lf 3424599)) (node (lf 8707709976289488486564) (lf 1080987069898670284) (lf 69826572574827) (lf 131951596797976))) (node (node (lf 5838659603) (lf 11584834534455804051482) (lf 139103322218653) (lf 69826438225983)) (node (lf 12819095707) (lf 1613893) (lf 15772475619) (lf 3522857)) (node (lf 126455515504802) (lf 7315497035) (lf 131407546245323) (lf 3408231)) (node (lf 16040452267) (lf 120960776315028) (lf 140203907735759) (lf 117659824472116))))) (node (node (node (node (node (lf 1597603) (lf 131953475846196) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 52232641470535) (lf 140203773485263)) (node (lf 118208171532435) (lf 103916399648923) (lf 53332690001999) (lf 1720444884026638398)) (node (lf 8191210140627843104918) (lf 14295802051) (lf 8634112179769926238370) (lf 3211569)) (node (lf 101716168335525) (lf 7315497029) (lf 129207851638955) (lf 3457387))) (node (node (node (lf 1695903) (lf 1867876) (lf 1695903) (lf 1695903)) (lf 417811) (lf 15101272279) (lf 141303419363565)) (node (lf 7969822190145161576584) (lf 68723570860061) (lf 17114587343) (lf 17248952545)) (node (lf 11476983971) (lf 14430036163) (lf 1062975421309026468) (lf 3440955)) (node (lf 102816082665643) (lf 5302214727) (lf 68726792429645) (lf 3252619))) (node (node (node (lf 1220629) (lf 126458199326806) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 14966939803) (lf 679987)) (node (lf 4093878293) (lf 1135011022027194524) (lf 141302345490641) (lf 3195149)) (node (lf 99517145063587) (lf 14564253833) (lf 1071983720075411622) (lf 3195211)) (node (lf 4094009381) (lf 62128917192783) (lf 139104396091565) (lf 3506559))) (node (node (node (lf 117110136316053) (lf 128658296356966) (lf 117110136316053) (lf 117110136316053)) (lf 1515577) (lf 15101305037) (lf 1711436585126035516)) (node (lf 4228128799) (lf 1144019321196232862) (lf 7181475939) (lf 3195163)) (node (lf 56628003282983) (lf 1486230763086635074) (lf 1974505) (lf 3408225)) (node (lf 4228243499) (lf 5839151123) (lf 69826438324327) (lf 116559507521576)))) (node (node (node (node (lf 11275534473) (lf 116560715481146) (lf 11275534473) (lf 11275534473)) (lf 132503030849709) (lf 1540278906820018198) (lf 9372026984762366017742)) (node (lf 117658348609682) (lf 105015911211163) (lf 69825498701855) (lf 140203773386943)) (node (lf 88521290514584) (lf 125908377182403) (lf 1603340847750594628) (lf 3424565)) (node (lf 101716168319113) (lf 14832738507) (lf 1062978719843958954) (lf 3375473))) (node (node (node (lf 1812111379) (lf 2064508) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 15101272277) (lf 141303419363537)) (node (lf 1270031589472165906) (lf 11658900734477227884572) (lf 9371954918370892693662) (lf 3195139)) (node (lf 15235113123) (lf 15503909063) (lf 56631493189671) (lf 3277119)) (node (lf 129205167038635) (lf 14027448523) (lf 139104396091627) (lf 3375485))) (node (node (node (lf 46732801122323) (lf 139652339056726) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571364) (lf 14765605018) (lf 17248887001)) (node (lf 10537361557) (lf 8523341883) (lf 123709890961569) (lf 3326221)) (node (lf 125906229436579) (lf 15638143173) (lf 128108608659625) (lf 3375445)) (node (lf 15906218155) (lf 132505178595533) (lf 9298240007368016167084) (lf 102264782405656))) (node (node (node (lf 954862087250813074) (lf 131957099724906) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339638497305) (lf 16980353237) (lf 141304224653501)) (node (lf 4228112407) (lf 13356277955) (lf 6913024067) (lf 3211553)) (node (lf 96218610196643) (lf 129206375243971) (lf 61030211084331) (lf 3375461)) (node (lf 7449600047) (lf 1531274456545771588) (lf 132507192090855) (lf 128654135607336)))) (node (node (node (node (lf 1679517) (lf 126456320278586) (lf 1679517) (lf 1679517)) (lf 131953275027628) (lf 122609976533143) (lf 9372026984762097385646)) (node (lf 101715094462613) (lf 855787295844155546) (lf 15101321423) (lf 140203706269886)) (node (lf 1335331) (lf 125908377247941) (lf 128108474425541) (lf 3359031)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 68727060930667) (lf 3482023))) (node (node (node (lf 82814444134824463330082835) (lf 125358553464916) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 29140480991253) (lf 14564368537) (lf 9445818464107210014928)) (node (lf 12550643867) (lf 139100906021037) (lf 1585320401457348640) (lf 3350935)) (node (lf 55528088969251) (lf 1035945575865442498) (lf 1612345298024710182) (lf 3195205)) (node (lf 129205167022243) (lf 13893198023) (lf 130307900350669) (lf 3473789))) (node (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163456660) (lf 68725987057749) (lf 17181769912)) (node (lf 12684894365) (lf 8523341855) (lf 9445746397716005191888) (lf 3260687)) (node (lf 125906229502117) (lf 14564335753) (lf 1908967) (lf 3490133)) (node (lf 12684992677) (lf 15101206733) (lf 9298240007367613317292) (lf 125354526933016))) (node (node (node (lf 1677910035) (lf 139654083887216) (lf 1677910035) (lf 1677910035)) (lf 101716906541208) (lf 123709890928845) (lf 140754468700348)) (node (lf 12819112095) (lf 15235342531) (lf 15772459235) (lf 3375401)) (node (lf 95668787273890) (lf 15772246211) (lf 13355938164705535475754) (lf 3506533)) (node (lf 16040468655) (lf 119311307415701) (lf 140203907735783) (lf 102266661453876)))) (node (node (node (node (lf 647199) (lf 139650460008506) (lf 647199) (lf 647199)) (lf 434227) (lf 122060220711062) (lf 1657386792662171728)) (node (lf 101715094446217) (lf 33539064504365) (lf 140202833862815) (lf 17249067249)) (node (lf 11208532131) (lf 56630687948871) (lf 130307497435301) (lf 3506487)) (node (lf 8560118009301034107016) (lf 8707854109071898132676) (lf 68727060930661) (lf 3424627))) (node (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 11363464594523139899412) (lf 1777817) (lf 9445818464106941382832)) (node (lf 12550627475) (lf 851282596235411612) (lf 123710025212121) (lf 3514795)) (node (lf 55528894308389) (lf 13356277897) (lf 1071984270166999238) (lf 3211591)) (node (lf 1417261) (lf 16040714439) (lf 139104396091621) (lf 3383707))) (node (node (node (lf 117108257235091) (lf 128658162139236) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973103820822) (lf 68725718556749) (lf 2072701)) (node (lf 14832607389) (lf 105015844126878) (lf 9445746397715736690848) (lf 3227925)) (node (lf 1026919682631049378) (lf 1044953874094915720) (lf 16175145189) (lf 3473751)) (node (lf 1433647) (lf 5839167571) (lf 69826572574823) (lf 138548666662936))) (node (node (lf 5838725143) (lf 11584825526706189451290) (lf 139103053717709) (lf 210015244632158)) (node (lf 14966579355) (lf 55531042021443) (lf 15504007363) (lf 3195179)) (node (lf 1384489) (lf 5436448837) (lf 131407546245291) (lf 3424615)) (node (lf 12819226791) (lf 118761551593620) (lf 140203907735727) (lf 123157382692916))))))
set_option maxRecDepth 524288 in
private def p1821854 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28bc29248e9827e23a251dc58708a128e609285068d87167c361894e946f10844454a3589da179c4dc4a338f6a28c638d825e8e431ccc39049cd800a00fc4e64a2f84861932516c587053528ae02180c094531a6c2fb86908ebf102c29987810ebd289e119864c944b253c4f78682944727bc33f4a2184520e923cac7970f29287e116864c8eaf13d40aa854f0a491c4e3ab8713047528762ca89d08dab1b54011476b8eda1daa50dc5970cc1286600280bf1399285e1ff82fd0a1d28561bb889705221142509c1330a2128462198658941f164c29147b18546199235cc6b90f621982361c77b0d861ebc33047bf91ce1eba3dec7bd0f1f1efc3c74a0d8c2e1622505c9710cc928263308a0792e219fa3b3c9290ecd28162ed84ed0a6528060238a009407018c12a4a0185fa0ffa4ffc13f11c916162c2829a93fb1a8c4fdc567124927e62c9850e8e831d0401149f7865e155c214836093eb015411e491d82d2192429a891d0f3927ce12e89f18f861c6e3d4871a93df1f0c3bfc7a90efd1e6e361879b0c9127b600180050a0d27ae3ad87b30f3927a614e86648d7f1afc3ab89d492cb25944ea49e7827e23f23acc3df00aa27543ac874e93bf277c11d49e5825e19324f1c3df07dd2786092864c93bf258c38549dd8bba19fa3acc6c30eb2276e03d840c93b30a7433c49d784e2195a4eac3df07e1274e234867693a3139c28849cf86f211224e6c37908a1272e34d86749393000c00289c78a0e19324e2c379089d270e3de86c30ede14424e0c5e70a6526fe2ee89bd891219fa334c3df08ae0fc44a8866893771aec4d449b982d214d24dbc1810c411aee35d8772936b179c29a49b38b3219a24d8c4570cc126be2c98678935b0f841f188949357154435186569353166433149a7844a1922479c25d11e61c6a4d2c4e7113b165428746af8f5a1aba2bcc89d0045103e18d840e8aef01ec207437d8af215dc1be83669347014411d46fb80aa1bea362c6c5002526861ef877580aa0fc2356c7750a1d1aae35686aa910322043a9499f8a1e22043b942c385e20e3418c42c185860054160499d8cca1ebc36187bd1119266e0208088933317ec0ba854093070cd44c14997800e0ccc4cac53f1327150c2fd817693230e6418c498f8bf618fa4c6c4f50a49229e23a88a6887710ec26f498b865a14fa4c4c43510f9261e108863e930b19040fb8636930717e429f49818b2614824bfc2cf129125f60eb801a92f70c541ff497984e619624bbc2730cad25d63b785df0d861ef434349738cc225c648087ae92df10fc32d496d887e19624b5c5f111a125a647a840a8ebb1ea43ae4967887e19724b2c8a90815258e3df875892c3239c3b7472f8dae1e3439743a589ee19321d1c3a307491b6e1fc82548d6f008c35b86da92bf02fc228495d856a19e24adc0bf05351bf62e0801a8d831b0437e49598bd619fa4abc9010edd255618a8520927f171449f49538d761c3a4a8c6bb0ea5253e2ef894d89ca14ca4a5c4e50bbe14d24a4c4890d05251e3058690928b0cbc29f494383fe00aa395c5510ca90e961d2867e855f1cac157470d8f661c324a0c56b0cad1dc63d98770927f171c00d46e38eda1b8a479c8f30d0114ee2f3853a927b0b940fd82988dcb1eac37243ad8d060eb4340493b88a60a7433b493984520a52373c7ad0dcd24de2cf88e4926b0ddc22749338d861ef43414931856a0a52497c31700351bee1ef83f28d7b1af437d492d89420dd4228492b8b96006a494c7b30f61249e211865a924b10a432a492388522412490c7170e15247e2b58906923b1ae43be491b8ad6241248cc4850835245e252841e922b17642a0491386ee1142488c4650895243e11e87158d821c52486c42711dd242e35f87568eeb0fcc3aac7750f2e1d52484c23d0eae1c4e3b687128ea31ecc3a849078852196a482c2710cb5240e459871092031efc3de48ff8946107a47ec4e50a2523ee13d87238d861c8a369c32f11e11ac601186b10da523e62a5865491ef10cc32a46b18d621b9c05748f58eba23ce3d487c28e831b543d3874091e3108420e48ef8d4e1952476c32f08521072380c6eb0f1a1c02475c221054608e2474c21f04d205a411e85370e16239e3df877a91cb139428848cd871e2332471c42308351d163a287ab0e69238629285230736170c00d48df877e234a46ec60d077e00aa46dc1b70b2123660b885590a85235e2f7859091ab139c2cc857491a7080c01548d18d3e1a42467c391089d1bde3bd87bf0ded23361c8867291970a1c22548c9834e0a5a463c5010c99231627d864c918701fc03e88c08f031e5c3c048c182d605b4442c885000122fe02383f0917b010432648bb85ba12b434b48b9852a22de082844a916b02fc22548b38d7a1dd2458c07b04bd22be0b4825c915322a43ac48ad8d721c3411d48ab89fa1932454c6c30e9d229e239801a914b0ae42de48a38b1616440ed88a18722006a44fc6990d292276369889b80261b1e35886c69133176c29a46ab8d56000244bc50306ee163a44ac00100261aac3d586c48e2f1efc38b48938d321a422dec5bd0b76006a448c375111f129c224488d859e1a02445c32f08312226192888786e60bea442c0230d5e1eb436948838da6008a440c6610d771aec3da487f85e60bc42c4487d80ce0ffa43dc0cf0035) (q (ReplayFast.packedGroup 6 0x39435986c908aa0f2425c4b518f821c943e1871b044219d414e827d01d6097a5a7c2cf0cfe1f0c3e087250e1e2cec1108b4f053a08ec13e804f00aa02bc37586e50dda042c3e3876b0d6a115425b4b4f8fca19fc3e18773169b19dc5a28674969710fc3a04b4988520d8a5a3c6210c3e08245754b458b2611d445385bd0b9620ac41384e7027e1442279c3e109e61b5a5a1c5bd168314140d6858a881b0f7c2064b3f80f61f2a59ec3df0dad2cee11082a100ae08ea37fc23b018609f2373c6e70dfe069413f802f015d2ce627b85b90a4d2cde27a85490a4516862d083c90c3d2cd62da8a4c8a2b04fc28a4b2f905e2cbc4104b3383d21ac2534c67714d219ca598c02f16112cbe13c8a6a965b0ee452647c98f9209f2535c46f0cee19cc0ed8a6b1656036c00d88cd089e00ec56b4b2b88de2ca621983fc964f17bc29f4b258bba22323e4c7290f9113ae09f84ea9647116422a889a962308845884b21847a190c1f68512935b04d409d89ac921309bc02a89090ee92c7e2148b0e963b2c3458dc8270a9620a258cc4230ca9280609f87710e1a144c500823c962f179c4464b15821612f2589c5250a4207640ac4b11853e04ec11c4b0f8ac2195239dc3df0f861f1c3a9875d0e761b5a586cacf059e09a40b489f115e12c2e2ae8522961302bc02c86df0dd12c1e167825e960b13b42f3873316071f0433f4b0189ea152c29f4aff89ea148257ec2d305a215e257dc5510cad2bde1128af68e83155c32a473d85a219fc1d5874106451cee3b5840b074212d2000c30500021cea1d0c2ed07420fc41f7804f06fe1cf257cc2210e651cf618287350e7a1aac278832295ef1ccc3e04af58f822b3a275c2210ea21c34399823d149213a42758057009e0a7c35586c515e7115418083ee95e3089412e41a983521632577c3b3077a0d82576c1b70df92bae1e483c70af1104603d841095d306dc54e858a95cf2a742c44ae580520ee42c8876503712b8e081808c95c32b3c3e74adf877a0cda4dac4ed13692b76567880c95ab2b5456dc8730b32219256cc5db0ae92b5e07f80c095ab21cc568886495a7293c2cc850e95a3139c2874abd957a21bc2cc8860959f0b3c3414acd8782185c565c025095d2b262828ac784561932562c5030c992b0e183835a958313fc29f4abf84561934092824e957b165c2cf885e957703042274ab98a0614140044ab787fe03741fd47a788da1e9a55ac2f106161eb23d2c003045a1e924cbc2a30b3e1ea43d9c9530cc5102620482608f5b16243b285d68ec304843b047a9827e23aa3d3c44108e21d9400d47a580c61e8e129825103ae056a3d0c4330f3f155c32d479d86ee0bea3c6c4330edb158432d47658b12073c2c847618396056209ec13d11c91cc627f899680271cc400940018e620002011c76500451b2e3c686ca8d6b1e3435a46b38f4e1aca379c7a70de51b863d386e08dbf1e9c36f47478f5a1d1a37fc7ad0dfd1b5e3d486d68e671ecc3ce47258f661c9201bc733006d1ca639987288dbb1db43b046498f4a192236cc7a30c911b5e3cf86488d9f1e8432440378dba00da011c6d900451b2e36b802280271b3c00946c98d92004a35ac6cb0025000635a80008d671acc00048db8a0a236a16cc5df05b1258627289609393010c4e4453b89da14ea545c27515152a0e13a8a82926308a449849998a02266246bc4fd11ad236628088d8956715844834a8783962a1a526c38d14992ac62b1865a881f098c12f81630c8e103c2a24aaf81be120c556c019058d2aae31c83b50c812aa62a1816311e52a9e1ba84fd0c061622552c37507851e5e13588b08f0f1e5c3c34aa38b02113a387c7a90e1d2a860a985228f0b1ecc3c24a9f81fe0a5254ec5b10b66006a54dc5bd0ce91b4636880229533073c0dd4a9788ba0aac3324a9585ae2a4e247868295230144155823a8d9b004c3b286cc951f165c3314a8d92521d6a3d5c2290c991c1e3d5861e8d5f1abc00046c78416004c36387068e731e9c39c47378f5a1cda545c56b12cd2a26118864c950f04840af4a3d878a28f2542c129024e0a4a3dec7bd0c412a0e006843f014d2a0647a89da94ff25c4331472f83960a4a2f1c6010d2d17860b584f10a690b662f085e300461cbc16c4a7d8bce19fa53dc1b7052529e6193841c94ef08a41494a75864e1062539c4a30d2d1e3e2b186568ef71e3c3bd4a718f8619fa451c6210f57198c49487908dfb0a6c14980d11145173e2e186fc8b9b173400c85ce8e7b1eac39e4a6f844a0b3c13e4a6d802e00542e84a6b88de19dc534c44b0892076c06888cd00350b8e080810511c50b86171802505c10646240847f0035063e0c8818f06c5299e24384bb0742102a532c01700320afa531c253049e036c0364a618ad2275a52fc69f13f51e763ce864894bb05242914a5b8bfe0b6c3494a59842217fc31f4a578aba14a252ac42307f9294e1348903827e240c4ff4a51800a001c5134a4f89ca139c43349eb81a2113a4d3c9a713d6276a368c7ab0da1240e4818238949b0bc41bc49618a6625842874a4b8c9227ac2054a49844208e23aac3ef0eaa144a523c13311c9024e04989d4948b1a7c32a4a438b32198235fc0550d7e1ee2520c95107dd1d4e3d48752910322041f746b98c3e1ae43c84a3f8eaa143a51ec31b06c11dce3d48772945f) (ReplayFast.packedGroup 6 0x11c134825d047a08ec0c0829d135e18823b1c22104f210cc137809108de0ff41fd8763008e1f2c11e823b089e04fc14e83b9104e2cd433c49ad88de088413c85d9135a283c3e1870f0fa210dc13483fd008e019411d8b5713b1283e2378683129212145b8844908960ff41fd838d05e21f2c032805f10f603040138009168629324d6c0590d46024441685df04ee1e8441447e98b262d1a39dc43316d91bbe52a87cb089511563f4844887d716b42904323935a0fac1e484b485db1f0c3ae87c107be102c39d873316460bb4377873f141e0c8a1f9c3f507e611544d64a0f8f8e1dac3e1875d003e283a575c5050c99279e07f804493471f2c22747e981fe113a3e5c0cf007601aa3b1c46f07f60ff42258449008e033c01d80c105e20e3411d8027053a0de4388c5bd0cf11bfe2a689448de716d433c42a184420a844d146df95d62c52358c2a50cc6070c13d405980b21fe22bcc5a9027915ce1128b0681031a0c16882d30cca198425a83a3054a0e0c2bc405980b21fd41348080806703ac01980ae810315cc02c87f50442020415186b10f6a1c3c11d87a910ca011c420843312f51ac642087f505461ec4358871111662104219845307f60bf45b6874110ca279c43646b188a6088411d813b808e2ca202cc573010201643f582cf04d2088415180c90f6a1ebc3878723120208ec13e86810d060eb4061802f027603b435840c984420a8c3d88663071223ec23180c5019209f411d870f0e4d118e23186b50ec501662b98081059e01643f386df04ce1bcc13587ca8de710dc32c46df84420a8c25d86df0d061f0c3e0870f12521c94524823b0f6209f413d81c1023600bc22d86c90d9a1ad437987030dd6050c05789a90dd300740d246df89760884151848f091a1b7c3da87af0e1e1c8c480823b04fa09ec340802f16651b7e24487e9090a1ec4229842316320fec2f4c33d083101661348221054612ec07287b50f5e1c3c3918901047609f4341802f091e02bc37486df16e60162072c4bb04420a8c3d8866308b623ec2f486830f861f043e3870f0e4a1dac524827d04f604d444d86cd01c917a62f484bb84420a8c37f40e594ce1d2c381801d003e03940d28597079a12ea37fca970f6a1ebc38787230dfd2a4654b895315212dce246848f04420a8c2f487b50f5e1c3c3918901047609f413d868100922cca2f4c48d091e088415187b10cc6116c47d889b0d9a220c3c485e90d021f0c3e0870f0e4a299c13e45e984420a8c2f481e90bca09ec2d587270e1e1ea247dc22111f52dc621184370fa515c62b881a496df0c542944b6d862a0fea5b4ca49162204d444a4b65861e0fea533c221162208ec35a802f0dd602ba2b9c5731061283e0858a668ae702041678b69104904ee11082a30bca17a42f681e910ae2154429827b09fa154439387290e1e1eec52487a90cc604cc5078850802308843da87af0e1e1b5c391827d04f604742b981a5002204ec057804f047d1b9611082a316d60eb43e187c10e1e24a43928b3b16221ec413e845f16ca1b943624b6b84420a8c36586d10dd62dac3d8866308be118436288fb9622070c47d870a96d708843da87af0e1e1c8c5b2827c96d3115c3d887af12021a0c246848f0d020a8c110872304f607a413e87b50e1e1d4c5b186cb11061bac0578057047e0fc408d8b5296cf015c11f4b6584422cec11d804f015d2d8e1f1804f07e125a6248896912b10e8e24683a2810302043fc4b618cee19d42e588a696bf154c4a24b5d89121032040c825010220ba5adcb230eea2d4e1f083e30d5d2d46214841a968b2a044a44b2f85fa149248cc4f70a451cf609381b88dc31c643e0825f0d0601d448c44eb929213ac3e04081965e0204418467d887e2c3a0f6c3df109d07960f281ed03050e8e1d184b489d313cc0d240818fca09a43f286e10102088427484850cfa1cf45a2872716a219dc14e827d0156112a5a8c47516ad1cf613c85d90cea19cc23a82bf03a6073439e85d9105a17742ef882b105213f42c5473d8ace18e2274c7e501022d4c5a287c316ae11d42748b51104d13a633b829d14921c2c4b187e5168a1f0c34182d30b260884481882916b2208c1ef840b0f3613a439e4b5988521d025abc93f0b7a2d325a2c7730e1e292414e8b450ced2d4e13c8675053a292438586e792022b72040c081027e2b3c2428b530dce172c4538a688dcf29a423a893f0dcd2d4e09f81330bb209e433a867308ea0afc0e9882709722d4c291882d09ea2d562ef882896a7157431c4b518b6a16fc5a7c82b13ba20b225cc827163615742ef882c81030204169848f09711b9e2de88610bba217a040c6e7090a123424480808dcf04fc41386e70b6a16fc5a6c82b0bba20b2373c13f104e04cc58e8b0d0a4613d441446e18fca1b8444687c30ee61c3c5a646e1911a1f945a78489091a123c24280818f861c3c59d87c10e4a1dcc09d81350442020416886d5110629a45a28675053a08ec02786e709e61aca040c7c30ee602045a28a6881031f0c3878b3b0f821c9438d82210cea0a7411d827d009e015405786e90dc2020412f4b4f8fca19fc3e187730e1e2c445a78b51169b292414e8b4c96a30b4c33f84b9826a04fc3e1870f16222cec11087c70ed61f043928773104e2d445a285b50b7e19dc415882d053a13cc11d827d009e))) (q (ReplayFast.packedGroup 6 0x1d8e39082608e87176c276891c85a70b4c549473f89321a5239bc1b50b15142e49486610ea21ccc28583ee8e5b041407f82968e4f09d432c470b8d4e159c37247098f6608ea372c4390ca91b561ef805513be276a361c35f0ec60d8a0a0cb63028204e402b830105fe225235bc79b0f5d187e1dc844e8bab03f416f4571828227422b7c5b90b6e006a274c2730977019c12844b3802e00542ea44878ace0d8a23ec31d063e2212231c2bb057a006a203c6750ce6148c06f897c870b0adc15c8384875b1c8432443858322006c1cd8672870329ac23786770ce60adc15c837f8736006a1bdc0b7089d0c86177833686070f6c27042e9890e104216cc77d0a690ab64568718839b0a540e6829a84b3087c27289ff02d21dbc47387170a6a098412e80ef05b1082e49c829903f62a62011c4e30046143a0f5c4e7166228720f0c4790ce619dc0ed81e100360e5c0f4c4d709c203e408741e181b62c8a0e3c37b06050706598850e823313f459340f3855216a433140cb8b3e13942ef81e10d020704079853312c21b0c3be877f070a1dc4494879311ca198c31080cb038e1b34384872d041627fc16782ac81e7177c0f086810cfe13942cf83a901e61e4c3c887730efe24a4472850f1296198417481190e7e0c8420381e882330e1408c87370d5e0c0c1f181e984b21b5a079c5df03c219fc1d48681038203cc272859f0c3e1b4435b87490e8607a428788b30f6e19841c084b3079507a61d482e906fe0c8424483ca83c3177c272859f0f861f043e287730efe24a43ca88e50a1e252c4d786610cc618840e3838503c2032c36341e3884610620e0c5df0b3e07ac0f1894b0ef6188209ac0fb0111047627f80ed8a020022064c3fd07fe037c49740c58aca00341af404f89da2262011c2fd07f5007e00f87e48043046c0e081a4803f11f43f480c5009e0b3c13480c90546088400f80230192047438580c90f62118422f82a3044228c43e4401f803e008437240c98546088425881e90192008e3da87af0e1e1c8c48088eb162209ec13e85e50d0204d407685dd034a008c38141e98ae20eb2027c0c5059e07a421e842f0fba20f4137804e83d3118c134804f8546088425d87b50f5e1c3c391890111d608ec588827b04fa1a041d68135009e03b40f486d500461acc38184e889770a8c11087b10cc6117c23088fb0d9a226c3c484bb0b561ea43858723120209ec13e8681075a03b40f488828977088425d870f09e608ec0278b6889771c9c3e1856e88c709a441e82a3044212c406487b50e1e2d5a062c2a30442118c16786830f861f0449487250f62198c152827b04fa168c2cb82690e1e0a8c4758135018a12ea231c2a3044212c416786830f861f0449487250f62198c358827d04d203141c486cd0f121b2438782a304421ea4475823b0b5604d401786b309e6118a518c0ed01e209f451887268f930a8c11086e514ce1f242f2411d85460884391890104fa17941d6811c8adf09ec2b7868096b71ca43dd4b578476011c58e447d88fa1f925a3c90b0db111f63f4847d105e10e4352848504f211a426d86730cee035c5a1c1db057d2c7623283fc88fb1fa44178439105a1a9413c8b1d104e04fc56e87c304d21dcc3878a1d149220ac14e8a9b08fa19da58ec6a50a122c7432a4b3587be276a50ec13f14392cce33f89dd0bbe219a4d2c9a512ae2772598c8b30d9d179616885e50d0124ae2e4892a964711e41fe4b1588f219da586c5dd0d011d36009874c8dff13d437f4b07905228dc4114a91885a283e2328b6c93b3154432d49b7854a1174362845b0b46198222ec45d054e1992152c2a50b4b169433140938eba1d4c049840c935f252c2cf89b711c91fa63f487f8935b05a4578416589e2059429a495388961f2c20047e9802220c239cc6c90e720c121c3c3c9070e187a3cfc0ab04fd1d9e21083fa8d9711bc1fe45718f8224a406440118022209208ec0ed16d5039608e857080b310fc3b640118fca0164151822101ca0b3c41084570f621ebc391890104fa1a0c1d6868101da08843d7872304f607a413e87b50e1e008c36588830e061bac00883e316a602bc09a8b668dd3158429146df92a61ec225dc6cd14ce1c0c374418192a608ea072c059054608841f48181091e0b3c36f8269097603943da87af0e1e1c8c11d8b3104f91b7e110826f15222dca150c7b10ece12d20c0cacf0f8224a4167826901c901663f2805903020a8441744eb8856196a191c3df08150bb62ab894485431a8c15083230f861c6c11088210fa20bb42428489104610ac20d82cf00ea09a412f42ed859e09a417643f3887e1e7a176c7c30e1e2cec588871b04422c3412f882900ea23b441183df09d60bb2191c82d159e1214247848d0912088441087d1104610ac167888d0836179413480750da2220c370825f0dda1c3438f8b1116761dac59186de85430884137882d135a1f0c3e287c70ea61c3c3ca876b16220a844108055047a04cc09a813f07e62d6c41382fd0646123c24688830bca15843f4852886470154137870f0ea608f41f982fd027e209c099823b053a0c8c36b877509c6114c29286f316362c1441549ad859e1a0c4a48681090a177c4118829111710a4445476387620f720c0c82f059e088402c86a308de26b434087c30f8a1c3c38d8795105a1d8c3e8843707fa) (q (ReplayFast.packedGroup 6 0x2e1c60240fb81f600fc0474c5d8576171c33a4bc18eb61c645e04c5b8c3e3166526844e88770f6c21d4c57987a1932629c22d0011310e32582528a9f13d42a7854096bf0cbc62144ad895a314a2a9c55316bd3156042804498a712ac0154c5189ea15345b64c4f85462f1c5ad827c98071084601406b87fe2adc03544c5898a13041fd4c2b8c1630aa626c3330011234e1e0810511a5312e31f863703aa0852624c3771831311e06b810e842f0374036419d833a066c0e88216988b006c18b83fa9887156c2a240ad893602b2620c5f5042218ea61fc1290246066261ec22d0456002231ac3df149518ce014801b06ea18cc10c85cd03b918ce31a863303b90dfe52a876701b60dfa61dc44b089202dc1b8801a987310fc4bc4a238866159c52249b58bce288c4da4147828e093a61bc6770ce6171423141b3836600aa61ac60d0d2530ce33c8c3185720adc00d4c2f83560a4a60ac28f182930b62f985f500552eee02f8bba98570cb42a24c2988e211b400d4c2781b20ff2288c4e70a2130960eb815e9847076412a4a9f882e2b8a47fc6a713f51c5e06f82c48d83076c0ec82568c53115c52145378aae0d741ac843f001d0eae3138628855f0eec22888ff089208f60698bde83cb00e404441c585b60a4c0fe869681df041454f40c784d205a4272813f0a261dbc3bc88e70e2e1b0438a8baf0a6e097413081e5030608e411e83ab01de071406386d1055d308632585431582307e100817688ef11dc23d801a983b1a144f78bae983711b42274c198b1e16240fe81b8982f16242c68505182b07ec0dc4c1388e611d42318a9a96e72dcc3394c1181ba09425b6c31516da14842928ab7073a303e0ec801a9137192c08189e6815b0dc400d846b0162112a026c5590a8100de44d86af009a02b401b4c0d8462302e11780089813183434b4bdf81f62f7a600c1051801301e2a48540980b02dc14c4c0386561062600c0fd08952ffe2fe869097fb0404022474d88ae12241ef87c30f821f1c3a9875d12521dac4f189d508161984332813d0602031c18f85a90e992ec65d881938326003a132c2cf044a09925fdc0cb100d024e04984b697f3109c20c4bf7940e290a5fac22517d52fce11287f697e30e3c1bc4bef9052209441688271042208c27284570b3e2fb61ef8beb8d6e19825f4c81b102a1f8c12c881697cf040416f4be588a2112406980c097c700542414be180aa2f325efc03f01812b4e34a8ad30d212f760998163040e065a5edc1b105250ebe1c584510892034c1ca848287170ebc1c583dc97b30b0c228844901a60e642414bd78222044c06a800d01492f5606d82c697a712ac3038690971f080c30942ad855a22c25c5c35f06c20e4c18c4ad38202237a36ac20100550e8632183a0803f19ec00f4011846a00421b4c50306d1184610f86d48b3715b456945718b3615c2307c60f0052184200fc235003d004633d801086d30da45c746d584d61b5255ac2f315692b961e08ae4938313b44e045558bf615520e3c5051715070e17581c681cb070c072473d83f21cf209ac03f0269262e4c5802a97a308bc3264bcf949a11225e6c2a30e112f2e02a826b04752f2613589f4978f0a8c3314bc58a9a15025e1c12902ed2ede5db8176978310244ed47638ec61e0a5dfc54b0cb52ef6090815a977710d41fe42598b3e09625dcc31f05d12ede094864c976b087c1304797843e1e5a5d9c00500d52a3624483df08ae102c54686609763121c1908360975f139429a4bad8b5e19ca5d5c03d0c992ad61878ab487df1f0c3e08753125226041f74ba986ee11225d3c2f7066d2e9605f82988a2316642884ba38b4e19823a6c74d0799267e2cf899e974310fc2198072973f0bcc18c4b9d817e113a5cdca8502ed2e660b1854293030bf44c08660972f029c0548039011d2e5603383fc97270d84190836297230bd42c44b8f8b6e0c342c483bf05f529de15a8a768813191c2044b8d903e28d440c4b8b836e163a5c1c253049e036c5c14b898452093c5c3c2b10566006a5c2c22b09f6094c12785230a4a036c1cd8b8383b6006a5c0c2db0c121a5a2d1c55912090a9e33086650b460a9c3624b7f84e209cc0074b7d816e03825bdc00f06b92de61ce80df003512ee11484ba96bf0cbc3698b5f158202140764b77856e19d25bac6770ce60ae449f4b738b7a0af433b45558aaa2dc60b985408f1728dc3698103011116ae19480088027004c3c585aa8c3f187c2254b6b81b601aa4d6c9ad04ba097c0b4807b0fb126b642389ad10212da60be812915d52d9e06f80d3052d09661348258828305044ea4b3187220de2593c43500d52c8e21a80a29623074c10b4a9381a20302472c25104aa09c40ad413d891212d209bc8e5027a04da0f2c16703ca14d209bc1371129299e21c87408dbf1b7c4754a3189fa181439b49df8c021a4a314c62909b927462f38680935f1a6c34a497d88ae278a497c44907821622074c607094e1a5a073c0e701d21a0a316c6970c5a1a52113c22707c61cca207c71b0eba103a48ec6a70e55109621283fe91f706d42c848ad84060b9244cc1b505b60a6a3e4c5590cb51ece2b482768e27015438989a08f27196432a856304ed0b660b482d88f1310e432e477b82ee150216bc1770a8d03c616b825f01e21a0a2d2c2a90b4901e616b807904bd) (ReplayFast.packedGroup 6 0x25ac31e42e7867a0b9c251897485cf18f405285e9020a110466182e692eb0d3c20c463d85c202944ba846f08a6329c082868d0d1e129c19e8943069600ac67b81f50c7a0bf44178cc59962198466287b499ef138c2a38a4e994f33cc65382de999f32c46674cf58cca20ba679c02701fa29342284ca7814a25d42388029004a293422880c10aae27224bac0a507320b0c4c88b9f000a31ac4ba845105c2001c002868d0cea2af62318a2692eb02941cc8b9f13220d2c19e82c305fa2af4679848508a60b242b3856b0aae32ac5278ca710ea22744ba886a994f32c46534cf3814a33b61618991000a33ae6358450994f0b24647ca4f0cc21ed43d787731202157c2878c8e957b00146358451020a1a3434784a3094e12644a1802b0a8e07d4527863d19622af440e8863107e21341ef8ca6999f1dc44948661113931ae06980fd018102962b080a497772e1c12a40a599d630045dd8ced18d6337c0528cc098df129c0154c6b99da12146758bbb04f231ac05282c905fa080c16d81fb195228c46378ccf0c9602fc1b88299069e0a745c383fd00c2006c15b85670ad6321c64086830f8224a4331882d19e3167c4134c81990221da677c8b5001133b60528c6b177622d45d4800899d72eec63580a5058632945ce844918de333c674c3c10055339e2b385570c2d333e2c6828f089d31be101887f00112eee2b08bbb18020b9c6358c01177622440154c1798de112a5ddc0a518d6305c6008029040607ec0fa8cc310fe0dc4004834f067a0d2c5dd83fd1942018c01c8061089623c467384af0ad605740f486a5199d339e03181f503f61a343398ccf0ad6057260bc2c3194a330c015844915ca0f045cf8019182d330e10181a9182d31ae6358cc30a2e316c672c28d0c99338e4f789d099c322d465a844899bf00ac1dc8b9c99bb295421180390839280e1168a0299b721c44358a350fe53366332845710762a3c41e4cd78442313a66ac41f083210ac09a4b8d902e2e343f14cd390ae214c42a804f0fd533465a389e29987330c1704ccf80c6018416081dd0035333640e8879003e2022665c8190b2e206a661ccc318d6145c2538a4d014a1934227804319930c240044cc7905627444144cc38896112407e8a4d18e700a416f4c6b98d631cc0528c5b017e33061838008996b0bc40044c9580c60022639cc6b18b603f4637cca1192931ae1618ca518e6330c6378c6b0ce61a341724c6f99860b246608567196a31ba16bc55905ad32d624282fd196933061618ca51981013e0b4804e998731cc16182c905b6113c22482850cf20bf42b385570ad632da660c88f005531ce161844918e60b84346867298e70b0c052844f0892121416482fd0ace31cc65ac5570ad632d2651c3df03d5328601d8ca298e7126425185570ad631cc40e8871107e21ac43a87f3109a08941ef874298e7272455e82f300112af6326821d17dd22764318871113a21d255dcabd0cc5157e56a8878858b005c00c82c4814b0294600802b157631cc650855e98e713ec28e8cbe8abf2aec052855f180200ac16d8c5b050a19e45268449090a02dc117827903ea07ec16482fd118e33045278cc30ad2331c431887910e221d4341859518e5331e55e88310d061f0c662c7730a1e209a661cc8710621a0c65787c30ee6324a660c3110036052c0ee4cb38ca22afa55dc0a518022aec0154cb1957a32cc4314abb957632862828ca8957700942af80031942316a2afc0a5157632c427d851d197632fc01580bd020a113452681b70b1615342af8616997f08bc0ff8cbd836204c265dc2db19730b740154cb19576029416482fd0586071c224810500560b6c2ab856b0ace32c465bc485196b293c6558caf0d061f0c3b9850f157a32ce438859510e932c633c8285089d32be3f6885d10be2744656c9ef146932ae3fa887910da21cc43b8ad502d21dbc473804e9577158455d4c7f8d061a0463f85df190532a610181fb0b152aee00383190586005c55d4ca7844a070255dcabb194b041407e844c9577000c55d46338c661fa440f8815102e032c40d4ca3819e0302319c7e9103902960528633004e000c30f8ca18182033c64ac34f07f9029664a84fb0a3a1ba2038c0a5014e03540384c9f907a0f7c4254c9d907613b441c4c9b90220f7c40745e9869e17a264cc87910e226d44354c958c6600a4013800700060c641618017018232541734c978a1e1984636cc6d106d3256253844c9927293c289c5130b363246402813f0fdd323e3408c8d90be179c42e4c798ac631e2645c1691369051e1388146991309c41274c8790c621ac3f98809018f087c0634c1d82d23072638cc7f18e2321643c884d09122162638cc811906032c63888449907214c244884699031fd4432886d04b2202a63fc8771096122442b4c7d90ee21a44da886e8c6718cc63d495790ea21e4426887110c621642ca850f12ae26fa527ca4f10be13b442e4c7b8052009c1724c7982f604c2599cb3318ef213c42d897d108131d627d8bd098e7255c2874c7189122142636c45710a123162808bd08c6708bc46284a718da08bc30f828f050a02dc224864d06d60eec09286910ad618ca637c2c3089131b6635836b186531ae22682850cf131a63308c679042319622b882498c708a43e54c6180360dc45734c5f8452162c2d88a9d180b)))) (q (q (ReplayFast.packedGroup 6 0x162469186168a3b08a41c682c3170e14741498939177602fc43d81ab196906e617e868b0ac206e432f895f0ce61a944f9856b0aae1fe43f488150fc6031c40b49f3837215844af8679057a118c1c68d4d0ce619442b5864d196e357c62141b98aae159c0dc463380522b2a0dcc56b0d1627cc2b086330ac20bf40dc8453105e305c5278cc4982f20bc17e8cfb09c6209c4cf882c9683032c40a41b9869e06e41fe8d1b03720c441a783fd00d2006c031833d13e61a2c60b8b411592339a5a0c009159a2d024f9c5570ace1a2c2b0856b18ce20c44f989ef194d319e0dc842f163a018c2b0887f19f2346a0dcc1b90ad6159c6ad4ad78f862b720dcc5610aae159c1a78319002e0cf416189910d16319c224844f0372272456b4caf859e32ba5c6c7b50f5e1dfc5c64c678ac2155c2b58567069e0c6400c801705860d2c4c8868b014a0b1468e8c67024a056a68ec99105860c6400c8017058a086c633815b0242047c001858f1a4e34743078497040a00aa6b0c1690fc927ce5f9881d10d621d43f98809147205a42ef888d04d227ca67fccff0f81356e3458d429a3732dc62d8a4d004e3282506cd230c7a2832633cd4d196e0952345c68b0aae319a345c69914d619cc33a8991114e075c3454ca797d21fda633c82f18ce15842b38ca705fa2034414882d0ff2209c272859f1a35329e41782fd1ab6114c414882d194e209a6afc1250f45356e1a7874307fa35665648c9498cf029417e856113220c64161833d069e159c2b58d0318ce35646ad8837107e20e4653883c9ab7356c431886b0fe6213440484e5027e35761ef87549ab7352c3da875313c621144238ca71095356616280171a9a00643268cb704aa04944724d57904a355622b882e9aa735343264d259a4a20e2633c73f18cd210e421884c98cf319c4174d5190ea115c42b4d259a4a21aa6a7c255049e09cc0364d4d889e1154515473f8d421cfa6a5c8850cc935264118d4787be20826a2cb550cfd350e4188d41901a27be00f87f8938f336c4f789c69a7f01ec2b94d3d905634ee2f388289a7322344064d3797be112a5c6c901111a2e3269ac81b003e201a699c819003e2012497c81d1026115c40741ed83da210231ec375125d06ce0d9863c96ab2d544164d3181a228aa697c5170c9934b61ba8497089118f62c586d50c7934ae4108d2b105d0b2e16583e5104509fe225844f094e29320f3c84713b61f620d2c27f04fa079c0d2488599ee2032166c59710550b2e13e827f05960b340d188849a5720944be88229087210c22b88329a5308943994d2789363472692c45710a5348e2c481fd0b1d323e64785df159e206a647cacf102d06e64c883190586005c00c844f08aa2f7c56b8003083a2b34257858d005206e260bc44906ea0ff460b8c8f004a185a690c81b0f62201a68fc59f178d347622684d901ea030268dc50f0d762f1a68cc0cb1059345e5e387fe962f08ac46347438e86316c58b83fc9a2b0eec5264d138936125c0154d078fd22032673c41d19cb00e40044cb788922c5c2274c8f889621ec01d8b4100112fce10f8bf2962f03fc6504a39859e20722afc86510e621e42af86bb1485271e40e886b162e21c24afc46f132121fe23289908e87112460b802714990a064138a43105502961408309014902a605485df0bba219a054c8690bce21ba052c0a9050221fc67982f305e202941cc82fd0ace15ac2ab874312be114c16489c7147131be24b83c2947332ac6588a4f191e333c3be8cda938f0adc1728ce91a0e19324afc2c9114e006c05b8cb708a11d0e6378ce485031d0c14080a50732159c054827908a60b2417e833d063211942378c29069615ac2ab81af138e3404325850512be110422281e305320a745c38c871902282c63f495f8b1a080c67383c112be00224e3c2db05ba2a92140c561014a0e642b380a904f2114c17e831907f211bc614856b0aae32c44e38a390502321c1b2866110bf293c3da87b70ee61e1c287885f10c22b6442e49c784522eec0a589c6947332c413c82c9191e321a140c2db04320a046838a390c99341e1148d0685030a043268507035632ec0ee84a7050a1142674c1fb03ea077243fc2f305e2163c654887f051e11440828ce89a23143c45987710f6e1e443108875148621ba637c2db18dd343e0d7858e99cb33942284d0d9092122442a4d0b85ca33ce0828cf29a1330343264d07845e0572682c84d10121e5c3ef4aa58056129c3038aa49a07128c20c4bbb84522eea680cca9035e162c2c783750c2d33fe4948cfd90560a2e50d882c85030a2c14081dc99db04140154ceb888216241e08616999700141bb8cea998711ac00d4b5b96b6332c3304be7907e278c4264b5b8f62201c50d880492eb037406f82548f4b204403d87ce815302a43a1c51d0d17145c374463d826200221a9c80f1082007c3fd42e7844a1d0a054c63d014a02a42208cc3020a0b7a054c2e1014a18f4676830707f20d4c1a782e712ea15ac2ab80a904061a2c16f8be70cb203dc07e80a304ee114456485830343287c00440a9985211bc238846508a60b245a086910ca202a408080fd001201143d2864b043a162c0d0882f0ff22fa415187b116b609ea054c11105be02a46548cc3001202343258445008933ee50f8cf99592002267bc2a30ff1329e272899e92eb) (q (ReplayFast.packedGroup 6 0x4ac1cc8561063217a42b58567058611442348475114e001c0028b9f08a60bf41e180c1004e009430b81bc8787031c0dc812b073215842f4833d0586229c5cf845305fa343c527864d043a0d2e410882307be334219ec1b90ac2031c052833d0e7e2f6219ec33d037204ac1cc85610ad6159c18c8005173e0b0c063845305fa2f64228846b0182009c30b855f138e02a45c68280867b06e409583990ac2159c1a58b9f05860cf40638453014a0bf45ec845108d602f400d8d0f0c1e0f0c01581a70c1e32c4527855f199e02a4414877d0f2214d40b18205040e344431088608eef0b3c418462d970e08a46a7440d82d21f9a0dcc1b9100a031c09583990ac20cf40dc80a50d2e1764316846f18520fe422982fd04f210341a583070ad62b5405f87771962302c326850703560a4c14e8a4f190e19ac3da87730efe324c3f64777817a2e0455241b98eee0c1c0dc4777818e04ac1cc8561067a078c232856708de30a41fc8453014a0bf413c840d0eee293c2af8ccf0ad61f046388d508eef30a43bb81af112d10365dd8229039610323bbcc290d16192c28281cd0eab02fc004468b9a1e111456a42f188a20bc40e682311969031e0958441090a0e6417e8567018e128c2508bf70ac215ac2ab8b9f0c2e20c43458a4f0152209c4148b4f0f861dcc3bf850f175e16540b487ee8d171fc4434816918f9031e0958399018e1d5445386990cea0adc3458005000e0bcc55e4755818e12a42538567025611041cc845305fa1d542b08b9f0aae00ac6918827149e32c428787771166242c3db8cfd17cd1d56063812b185202942218755100b0c1c3454755839a0c1c60640c78ace04ac221839908a6029417e8805114e11a42378b330c66001c17985610ad6155c67580c7037b06f410c8d0708c607740998a4f104e20846ae8822818f293c32f848504f20734498821d1052031c413882110460f7c5828c910ea920162b3812b090a0e642b08bdb0c662fdc18c8b9f0ad6155c5668ceb1009319e4138c2f8cc2167c4164bf7825630a41838b338256110c0528b3297b715842b3812b0882121422982fd10fe0bcc6898d230aae157c5278d51199e1f02599c1b915ab0bc46b381cc95a307f40fc854691930adc4644a938bce2fda42fc281105d0bc611781ab053504ae095800505e20bcc549885f08912aee21b8b94952719e422784550c9a0a1c549485f8ace04ac17882f30366029417e885f0e7e128c18483070aae293c65888270a1e1ddc4858d2a93bb336442a8cfd151e1cba4abc4a1094a00aa465c3c10c29217e09582f10ace0bcc0d983090ad60bf42ab885e913b319c42a480585e60bbc00382fd05ae20142b08caa900b0bf46a887c30f821dcc3bf892919b60c246588a4f192d14563b988270a2a2b44402485f99561de641488271a3220ba28acad10a2a1fba31ecd630cfd145e2738870881b2e1c149434f9046208412dcb350fa106ce22a863d1a4600aa097c807109620f439787590fb904ae0dc8279069e0bf40d9812f053a04ac224844b19c227744658365149a0a2446382b703ae159c014825b196215ac42f8c8684b7145c63c412b825e06cc0dc834f014a12145968b9d089e115405b828705121de415b86730d321a8c3268d2f09c60024463812b0c1e096c250802b040a15ac10d425b856e006c32f827905fa0c442b58829018e02a4413882110460f7c33f87c30eba1dfc36b840d04b62eba3bcc1b9025e06cc596844f05120a1c05b8455069e02943bc88c7113a129c0158d2f0c9a04ac487827912ae2ab418c4957949e32c414e82fd0ad60c4400d81d3040a321c2ec8abb0f6a1dcc3bf850f0fdb356c4dc87ec921f1a7c52d489d837204bc0d98b2d089e0a1c14e8779118e121417e85670ac2293c6af80a90cfe1f0c3e0877312522aec44e4513909218443ed412f836606e41a780a50cf204bc67089dd045e30ba097cb2d173a115409784a7001208bc5ed802a825f2cb422780b708aa121417e85670ef208bc5428293035606c4097801b00560ef41e084a1092e151c2b08cb1149e15ac188895715aa1984636872f0a261dbc3bb890112162cca3bccb2d1ad5111e3bc821f04d2243a0d9c1b9088e35a445a8449089630ec46580bd03ae0dd40048505036535a605281b91ad235ac05281b91ad228b46b7cd670c99111e0dc80a514f6111c6774d6d8522163a223c0a5037229ec2238d6b973a0022223c4471ace0a526b4c1c7088e1472516c64b088e28b253dc22f14f5359e11880088a3b08bc28e4d65920234f669e867e9ac7179c4154d5f90ca21cc4dd88789ab721ac649885c95ab1ed43d7877312022b546a8c0a90cfd217e42f8aba93bb1124225838d016e006a3dec0bd053517764ee85dd0f79349e1de83c10a8d34761178501159605d40154131835604c2063c8650fea031c405472f9aa220f228ec1b705350d3e0dc80a5045214741a7839907f230a45c3872f17750d3e1a785570a3a0ff40dc80a500d234741148311170e006c149864d035606bc2834d1d845234ba662c827197b1664415451d8a3a15844c8451d8372029428e8b9d12ba0bf42b08319002e159c2ab8009038e32f414e8a4f1962209c28788b30f6e2aec4174cbd84520a4c0908d4e98cf115c41d49bb9376166a60bc0bd09361132565ccbd005527ce0e380088c2f) (ReplayFast.packedGroup 6 0xffc031842d1592002456282450d5219622c1c0d31455123643787f1195a324a16cc9711361086e2b0856b0436218c2b3887505b2089c43c85df103a1fcc2148345083201d418d894d0f061c84246421b85b2089c2b388c3043615ac2b3822710ca05e465742278ad610a41a2841914ea08f4195832715a6193432882270a0a3674659422799ca1e8a10dc56b05b2159c0bc8831019621bc43b883d044e1fc20bcc42908320c9c1958a75068a17a4564864d047a367c0bc8ce50b06161c1708205043607460e881d304a90b664178b410ace0b646d988c31b6221942b58cae9b671cfc35086b98d2231cc5c742d9904e15ac16c43c5819620c216ccb410ace10e46d8873f0d421a442ec860905be03dc1aa84df08a60f1440684e505b2167c35c4db18ace36aa461c8c3103d36ae68c883096832d0441742d98fe2213416c4b41901a159c5a04c8d89ca0f7c6d54b41844a2fba461cb4110351b3e08f8008891b05a41324081891a020229ac2cf101d0c066468864806f089427283df0d9e19240e0878106020bfc29985350bc20c7c0b688c3006e220a6d7c46f14d135a62e48d68847b112411e84509b5b1ed46d5c2250dad2fb622b8bec93eb20843fc89f50fa136a61dd83789b4f08843fc4a278fca013c4154373800e13e451340c1804e00141b980c108a136960eb80d10035368e15f8da181a2112a34ec4690d3a29a26cfc3451b3e021c01547018e0202ba6cfc3cd0011367616283789b37009c012861298e7009c6394d998eca227c2244d8b8c1200aa397c4530e5e349443884490b2e362a4e6c03f139a11441c7844a9b2f193467d81230012056405d87ed089531e65d487ed16d70ddc5d48c7916d5362e1b28ad89a5326c44124ad989da2b623b2c3750ec90abe1578694993f115c41042af8406362c46f82af0055029e07b8101014d043622584d917be043409a484d993e34a241fc83f109a26844044d9585ba2b340044d9389ee21a26c8c4ed1055357e1c78450881b203c2068af096ef229c2e38b768d370dd46af45f18d3617c43484d8f8bfe1a4a529c2250546294a44eca9d10d11c16221870490e322744384d8d800a001c17c8a269b17128c08083449b130a04636889d104218a44124d8788a6217a6c2c4a90055360e16d8aed0011360667b86628367140c1bb81b29aff23ac3fc4a3b817e28ec5c04ad5802a2b526bec085001130563468c1508a135ee1ef88229af311bc33b8673056a118c1cd83911aef32dc2004d7588d229a26b9c5bd08ea229433b4b0387be2c0a6a8c3fd07f6291e3e58c5a936b268441145dd835e2e02103c473186219d20cac5951aa226d42ee87c302c6081c3b98a470329252e461894a96072be45814d71863a230a6b4c4730ce5358e1b88c309827019458e4aa3816e2a8c6024b7398262dca6afc7650e91201605f8231100935763608c289ab7032c42b4d2f9202351253aca751879344623383d709ad343641e80cb107d2ff62d88bfc826308bc0984cfd836a2e0266fc22f05312c8610f84e5027e09a451a8b210ef9336e0fd829499b308843cd4b218ee21c34590873298ab27b45444c4f914e110422182b7035e343c32582988d77204c11087fe8ae315c435d80f295fb0b242c98c4e900b017c62a459b8b66166a246c48d091e117457e86c5100a1a02624c2b102a208a41274b6b800e140c62441ad96d610020a2c145035a0772668c50306ee1d925fec371038d242e118890b17fa00aa608cc11003532ae05b8450980b08a4602801a8b370ac410981af02a20772113c59909ca28d43be87711252089c2cd8cab14860bfc2308136999f02fc118890b125a0a6c661c4a5036a00aa576c505045e2bb2566c231121515e62bc85a91599169e2d38cab159b1aec4d84749985230ea1e6c50306ee2b321c1c7e91029039e25b84b501ce1b443a483cd06020e0c2874bbd88c619e257ec45d15f92e8e5c3822913f30a5414980b713f11e76281879c82cf059c2f68bae93f306bc00d439f86e20e7a430c45b174510b62168860814b0bf44fc80a48397072c5de4cab8602169c28740cd81ea03340874511827e14424e3c7851252290c4e388d4983330640ab88a70de530660eb85b509ee053c23183711831325e45386789927223440d4c918936112a643c7870f8931f6230845f0d8931e622880d30add31c62778532868b107c1a2841a95ab01a456a4bf78546088413d451b8a3602925f3c0a90d012f8e614844a97b705a41314ba586f22e725cfccdf11692e362538bfe8d1713dc0eb8d010d161bca499c9011266320c4e88d0c970308c45d24b3392ba055c4534b2786ee0bec2c483bf0c2d25ce4b9868095ab30a420047e7845202fc3f388b4959b0c9c17d4aa58896112405b836d0035271e22983650891242e05f88b5039a0a542288c29113e037c1c78482911330a42008b2707f5136e444800886ab13741aa84da86331d8418c81589167227c61d47378bea1cda44fc467198521a61ba85f30b11218623283fa900b17b43684705839a30a2106c6d10e0a08323f7c37300551fb600c8be28fcf11441c78b870f2324e414c81fb0375157e11483c385ae193219ec1d7058d0c660eb829685af13e427d8008837b155c05241b999e21982095c61505ad031e01580bd08a1029606380a5067a227c19e80c70372))) (q (q (ReplayFast.packedGroup 6 0x9f667b827d05921a5c35d87290fa21cbc0748d8a8e5f27743da87b70ea61e1c3fc872f13691ca60bc8d9b016202ec27b8c790ade002432681230a451aee1648697089611441c784830776036413d84f70c12193401581070082022a13ec72917e633dc13e80ab0d751ca639487bb0f1331946a546bb8896114c6a587b50ea61fe441189a10fa11ae613a80588b4f0dcc07281790cae1a54348836704060b7c07e85a70bfb13dc63c8cfa8b4f099c27b844b08a2114c2be8d4b0a461ed4099870f1afd0dce34f869501ca23442fe85ff12d60b7c07e827b0d3e1a540bc865711a217f44b580fd19e6112c228838f06f213e4517427b889611441c7837910ea0dca072c0e5105d070e213841b17f21a84569416d84e6196a072c1c3104d00ce35a86cd0dd61c0c38d822514de1b5c13d803301ca05b4132448789a21ae41b143ed8892112c16180fb0872003454184d506c5070e41481c308720fb421d86a11b5510ee0bc8654881b0b0c1ac82f5076e0cda1f6c1c30d4e05e41f684270ca90fb60e183ed081a05e42d386a707b610ec26b80a1090e1ae61b082ef10fd169e0bc8a450d4e0f6c26f84d701b2227c0878027004a2ec4320863f0b661862206c43903850fb60e186a702f21e2211bc26b0fa1070e4178829104e20940e1823707da2dfc0bc840d17b20ebc5a4440d9042115c4068821185e1ed4646882287db20340bc8907044a070c5f74237838608dc20688271052208413383ed1026215c35d87ff0faa167c5f0440d838608dc41482750d710fb613387f908ae20345f984e519ee1ec42d387b50b3e1b5c38483ed133d0f8e5f68822846f257c4128829038608dc3228bee846f070c41084571a961ed43a9877307c6191c6d3881b102a1fdc49b823707e10f8e22b83e2838720bc0e1869f0d2a23440bc8a450852195c13382c90bb225ac46a8271149e103440b883910ba349443388470b320f7c5fa440d949e36243da87af0e361dfc411840d07be1e6c11289b90fc523560e1869f0d2a23442ff8179148a10a42ec896b149e36245f982df11aa03f41b2845093672034413882b19ee26ca46ac7b50f6e1b5c3c3886f07be211446a884890df20dc46a883a8387070c1e2c829078a20ba403cb3d0f851f7642c885110a6356c42d469d844209ac5e645a797e6201c3ee8d21054609ac02a818085a7343441b41c39052209441781c30d3a21bc2d3882108ae0b4a2d3c2730af3112c2148135083502061678457104e1f94272857902d2169c57887190e3e1c6c494876b0f86117404041c38c36070a34ec69d1049274657c87c08d3b20a44af869c858b24241288253058a36924afc179120d242601d80cf00d921be414886f104922fe13a865a90df05e4437865b08a60b4c34e817910de196c20c87ed0e2e2dfc53a83271322121c1ca848301ba25d44f088e490df10a434e4855843a191c45f82508d3b186c34e47018ff208841f1882e85a720344108267104e139416943e39a961ed46bd86d685a720c441782cf17e6352c67b87b50f5e1c3c36b89010e460f8c4e882d30d0209ec13e87f91afe17b40108b3b0e01070e412880d038620a23f5c4e507be36b234ec80d038720844178831059e208c4a4874d104d0616428883510b61ffc3f58b2110a905e60e1817914d611bc32783fd08960fec06781bd0b7a346a0bcc1c302f2061434c8a68830b06142ae817903861a645b0851b114e075c59c8366830b070c0bc869d0ad621bc0e1817911261a6434a82030ace0abc5f9836705be03f437b8453030a1fe421f8827104620843f287d1027e0f7c4844185838605e42b3869906ce1a54449820305be03f40c286f78d32224c339857d089906160e181790d321964133886f0ace224c157869518e60d9c2ec847319960f7419b895f06b6002c3fc8829104e1f942728169027e061437b89b8939308840f5c82703d61f92461c9c910eb00146d4845090df070c0bc86990e8a20fe5b98366907b11cc453846303b219d20bcc56102f10d565b08d6908c505e60e18179107a1a9423489d30ce6076c15f80d706a920f62b581791a0d0d163f4881682f315ac41481c30e8a05e438987df068a10a411e841905ea0edc1bc801708e634da389c6a50872274c68884628d8307643608713049d05e60e1874502f22dcc35287df901a20943dfc831104e208c3f28b55059e122460e47458d4631744538c368e2700f403641c3905215840e185670ad620bc35cc8270ff2329c416859f1b021ed43b989ff0fc9199e69a88768bd30cac1938379047916860ff817c878b20b41e28826891b20fc3ef43a7873a175a175c59f14a5089e420884f0e261f820e1c5610385086e27d8ac6838715ac10d83e90ace10cc24682270bd217340de8ad5085a26241fd83ff001e114c236806303860a74175800919660d9e35c869485d703041ee835b174e0bd4326845118d628ac6cd8696838732c4527882f0cce1ed43db877f0f2a1e1c669882b105a209c4cf8a0515b2176c2d082eb074e070c3a283668bd32b242f481bd06220c1c2eb81db03b2280c00445e9959210cc1fd83ff08a6018c0048ccb0f3a1a5c18d85d9105e209c4a687bf185d123610d85670bd220c441380a9105e032c24647f18152176c43945e98ace17a40de8311060e175c0ed81d9140633e22f4c5670866) (ReplayFast.packedGroup 6 0xb4640988111936206c3e7881909122a044df42ad902e204c4088c9b079506561c885d0806f05e40ca816d032a070c019866d0ce2229c352810d02f200dc0ab85230a52192c644824f04aa003c329890908a20e2c52683b706c100de0e18033021a039401b880d106202a44168829111a1f0c3bf8827129e0c6c0dfc429083100de22986a5006e2034054882d1042208c44687c70ed61f0c3bf875d104a0f7c2448b5d027a102c1e389db0fb21f5c6b88bae806f1a9452788a7037e2194427884110da207c3f0887310b607b443b87f10b2a00dc24589a6844f201c41141958066070c352810d01ca05e411381950d72341a0cacd0704ea13ac418880d0152341c13a8a4f17e622343e186d7001a02a44468a4f0f8221346bd8839106a20cc41d883709120652113c0e5038600cc33688a708a61a940868179055a089c16881531a0d0b4629184f90852106c20c832b0745089e40687e902a6148c2718226855b00cc239845303861a94072810d149e089c156841b0bd21062156c0e5021a00cc0e186a5149e10a411341c38066070c13dc4690e26274c33981db1b45070e0198a6901ca0434019817908a611cc23a81c306aa24ac20384e30caa10a421f8226838703940bc827b12ee070a13dc10d01ca05e413d89d7124a1f7c414427b88a6293c072810d02f22494113cbf3101a20843bb882307be1ccc3cd87c10e9e31fc1f887e100aa202a086c03302f20434109c6a3042610fc32a42138d462eb42d78675114e1d140e986390bea19040eb86570caa09dc1ab8b690331043601986a3021a11a44e986731b4224fa086c0330e8a1a8c072810d0387203454587e8830b0614429410d80661a8c4fd80330e8a2fcc07286a302f220343bb810d03472d842df8673114e19540e981d70c820d2452b410d8e8a1a8c0d187e9021a20820d1c6a314d10436527845308ea229c49f82130cea18e4555829d03ae176430c8201032e099c3fc82270d021f0c38786d704760f7c02a87d281cb00cc34c80e5107e00cc0bc86990caa10a4449869504060b2408682df01fa1bdc23a8a9b053a10fc5f9882310421fe415687d0821b00cc34c836701cb00cc3a2869911261a5410182df01fa2e342f88a6908a209ec239847511860de449f800705f22af44e5403382f2039401981a3084e070c32a865b08361a9c1338075021a0b4427b8a750c990b4641880a9101a1c04446410d8066068c213841b00ea03940bc865b03862fe43a584f70c9a010411981230a4a148c19c85b9113e04320d1c2d1006603940bc81a316fe1b94329841b08320df41d7823d169229d419583a514990df60bc80e500660b44372865306fa1a7c20d80750e97099c3a3437d98f20df23a3c80d10621ca61678cc70e0327c42b943a3874608f2372c03302f224920d1c2d104ce00cc07281790852195420d841900ea0cac19381a30d5208f41d184f70c9a087402080090246148c2c9857d0d2e0b24417848f901a28cc6c043a3939a29341bc82d70dc9068e019842908320c9c07281790caa1a7c1be81a3105d0df620d84f70b5a19342918041024600220d1c1a310410b460198ab301c9068e41488251062115c6a587b70f5e1ee43c389010ed60e8c69e882b091e13b42f387f9101a24043408cd905a20f84441874716a6068c1be46e58722148235fc14f1709012e22b875112521ccc4ea89b709de13c402586aa8d5f0e6429046238d7e1ec2104c7d504121f6a156c05504d60ab21f7c3df08ae12241f78c8f13790f2e40c820989122c12019c033105d034e21e8700806720340bc80e501a600cc3728729096220a44168821104620c45aa83df044a22343e187c50e361dfc36b879509c613bc27885a50fca05a4132853900fe01f418f847d0d5e0fbc104874b08be0f2c31145a58872246a120c0550ea61c3c37d872f048100ce3dd8857101a33dc414882d1042208c3fc883116aa0f7c167888d133a1f0c3e0846108be24a439285a500662f1a42bc0d30dcb05e435086e48f77034c394c1790dcd1c0613a865c8dcf1a9c37240d3905e034c414437384ea195a069c80d02f20dcc069816d887e05b22fec457104620c41ef83ef12fd034e07280d306e6208441285fd0fa2208c1ef882b106213b424489a686e7034c37387e906e61aa454588210fa2209422b8d4b0e021ed432187530eea1fe2373c813125e204440f8d4b09121b9c3d7437381ca05e4162c821104a115c162870109ee16b4321852105fa1ca2162c4571b221c0213ec27300b1034e406837301ca05e441082c50eda0ebc1908b7f04fa09d404f80a101a51cbe0998b2e8e5329046a540d38ff20ebc39484f70c9a31e45f98cf7058205e43dd872f015628ac05a80d30466224401581230c12148c57e86968e5f05e4225845108a60dd46a583370f6a0d643a982fd0e5d1eee63c84f702f2365c29185250b2615bc17e8663016203843da84530ea61cbe4f188228e532fcc416882b10462094276859717d90c861b0836306420efc2d3cc730d2d0b1607283731042169c21f865304fa086c16284f718f20682162c21b02f21ca43dd82c50c9608b45158017002a034c2e9872f08911eee22584510fda0e3c24187170ba60374128864b045a1cbe65a85208e53009c6cd869701fa33cc22584510fda0e3c2e9837909f2148235dcd910dad)) (q (ReplayFast.packedGroup 6 0x1aac35982a708be118436443ef8c86104c297826485cf00cc24283eb10420b9c41143db8066125c2ae86a708720f6c32e8b7f17250fae019849910610df621c876c860720a441186b706050d2668c8826860720840198499090a0c0a173c3df05410b4622b8751125226044be419b833e066c0f9817c842713dc1f5404b9052203410984ed09ca19143218033090a05b4168804b0ff20b9c4138561055a21cc69e86bb0f850b9e27284e31042208c4138825106220bc2b083ee80970b443fc804b0d322dcc1aa8a4e809700cc24288230c8a190c35b8821104a20bc416827d0fa2276c025875a85a30b443fc874510421394413855d09c620942fe882e85a300cc25384a909da1adc271882b0be200aa109c829101a2094168816d0066208410982e70ff20d24242837d0ac20ab441688311a8a1f0c3bf8a268bbf013c3f2437d85a205b4410821305ce1efa168c16d0066208410982e7090a0b4407c837d10610b4643b82d11a890b9e10983490d32208c1ef87f916e6144c41687e505ce20aa289c27112810d260198213090a0d221d0c75112521ccc4f48854869320bc3fc8c65104617a41398059104e1fac61742138066084c242882306070f7c41882a195ee2b3a109c2130e8a1fe2109c0330ace20bc25384a90d3e084c113802a8427234c16f81f50426164c31c42139a5235ec6d6416d806605b4150821310190b1623486a50b6a19ca120c6110fc1084e24c8485046a084c23486a513a619cc14e81db057e035c41484e509da0c0c12086a5058a209c2da801f1516144a181cc9d0b6a20da120c8650b6a21ca109c82909ca121424c8821046a0b0432284e3092e126c10988311a8a007c3e187c10ad61c3c49482410992130435b882f046a0a8c6c085930a42148c18983090266054c0a4823f0036002402380b501c109062b584390cba2a2c1338827104620bc15182410fa1084e27686b7042616b44154213842600aa150c829101a00cc0b68499090a0a8418188211af6088439987c110621ddc1a4882c870709dc32e43498bbe1a1a181c6a508d219dc11a867303b60afc06b82c588720c0a150c03302da126424b849b090a208441183df044208d4417879b0f5e360401585930c3a084e353856707b626120b6c03302da20a44068823074208d410987e909da139415080f9046a1fa441888270ac60d2441542a19042139424282a1105d084e1d084e5046a0b140d18a4f070615a410942c5846a1fa42b48235104e0b1441743a18952129c1d0869909da1394271802b1056209c2da860919521a4a1d0c821090a2034411882f09ca0a864128643046a115c6a582a10f6a1d4c3ae83a108151af631187d08d6f139441345f18be2089a0b6c16d1051191e4d087e08747276c3f042278d3e363a0b6c80d044e20840b683a28c3b187441840f9887e00342b58aef095e040c07c8a828c3b27446a243a3906220b42ef83a282db00cc113882102da129c2548647104620bc416802b0d3219f41ef8827087e2a2c32c87e51392099c09f81691056182434982c915e21c6438e87710d7a1e044ff81830c3a2eba323c03302da2084242882f10461a643e886198c2224ec3ac4227844e20322f8c5ad1951089e0198821090a17c41108831044e2b722f8c0331042165424288230bd31f441ef89a683471a8c2ae81a286e71a8c2b483728b2b159c21f8a4487e30e5c1ee416d901a20846bd816d10490f961f2831d1495015e02b845907e10a9e15282a683c31a940f0437f8c360dfa161c18f0585161e30086a109321a42165c647059515e63a183fa899b30c455e44bd9546006a25ac0bf1215078621781e089170c7c4b44487899a121a218c2290f21082e114820a881b0fe468d4407845e2b2a1e5c00718410f1e1108bcc875f10c460943878c12360a1bfc52b0fe10c166658ba8828f08ac0a342c383b60dfa104c4f51789079e2828ae8838711bc1fd4193850e34c20c7c1db16f105b611084570d6e1ec2085c3df0eea12d425e848b021505161c38304821b16d448c40e5891229f201bc5ad1b2500ce019803702f204340b68145055a0394214841b0cb608f45bf838b05860d8a0a2c10d006600dc0bc816d01ca05b4214841b0832196c32a823d064e0e2c0e182c31692026413b81350326063c22588a70ce219b40a281dd0012161c45e41c389ee16d4374864d0082048c119416d8d4a35d2072c179038605b410480e5021a20b4406877706fa31fc41c884719061f0c1ef875d03cd0df641088230bbe22343e1875d06ae1f420e1c20901ca00cc01b810d02f20df40e18349901a2d542da84f70a420bf4410888d0f86208c3a9875d06921bec3e841c38386341a1bec20901ca04341be882687472094411848916050df65f9880d0eee208463f88230f860f7c36b84e510510ab627b85b51832148a104c0e51061070e13a896e806f0394019817903861a94104803709d609d41398d06806f0824156827300b205e4019810d03861a941048037087e11241c5840c85a321343e042ad8066070c35280e517e620c41568829104603940868831015222343e18bf310420f7c35d4209806e15e401981c30d4a0434072820905a2207a104c82301ca043401981c30d4a1ddc4188c7f0f861d7441083df044a0d5c10487d886af01ec5ae882486931ffc3e6807b16b9) (ReplayFast.packedGroup 6 0xda402582290b360dfc05f805d0c6606d42288371180901760258001045201fc1b4874502ca0dfc05f82710ad2140c02e8c2d05ca00ac5cf8ba3159a0a542298991031e0f3c56f829d0c7620840418c43008e0e82041c18d06b90176025800104520da43a2837f017e09c42b4865b0b36009c02e824d010632240cd8b89008e0f641a8829d0b620e9c1cf440b874e2e721f5c3df12c90e9e2298821074327543a987b519e90a0e05f82e500562e7c14a818f10d1093605f8229004e0174041824d170203bc1414083817e011457184b480bb01740418044871b17d40da8c5e86ff2b14004436980fe012c000836906fe17c41c3802b197619121bfc69916e50da603f804b000208a40b285030a0a042c3ee86a900120b4c05f8513187220bc1aa845706d20dfc51d89390c6603bc172437f817e08a45c3824906e20114571845086d30f7c6218b89008e0dc44ea84510e9e121448089631a8a0e8a1aac1cb02b6075c5c0410b856a042c2ee800885a70b4c41c430d86e22e1a16ac5d7074e233a141c0bf045230ec566845105060dc460841f186ee28345938d2319d62f62085c8a712ba16ec25e407f80fe012c000810b02ca0b542b084fb09f2012c000807d05ae07c41868273056600643f68b9d116a0ee41bc430d89f613e402582291886093c5c4805d05621f9c1898adf0a520e5c5bd41f1817e08a464482710f1e0ac43f384a709521a34015829b03e207e40cb42d582ca13ec025800100fe042c16b8157009608a405f87e7086212a4126804504fa02320b2c04b0f5600020a2c017028905562918525073618b40a2c0150ba5042e03e810a80ff012c000807d0452051403f855d05aa05540b284fb05ae02fc15981cd0b86055c3f682b1180233a45cf42b384521f9c05f8ae308620924022416584520c340b28007029e238400b8975056602dc602893903620b94013837919490596186816504450c3600a815711c1088e5c3801b016e10c20aac2d50002051403f855d00961afc186801902ca13e4111831307b205545bd8adf0fce0022186c229170e2e241288157121210c20b2c5c102c90b5613e800085170e843e041658a420e340b242239712082e2e0831314ad01fe0a2804b000201f44188821104a12245a787c30eba01fc244825a80ff1aa4139807e82cb0c341cc8d6a828b0004510804a81cf13dc2db83711a46185c5068ceb06d2114405f89f280ff15844b3407d84520d5415a80e700fa01fc336847308ea229c5998d4f171202fc5c086511262069c071cd0b0a5101fe15a895d125617242e580b7180a24c410581b1116e0b9203ec4f70b6a2ccc37440018002208a016c8a7035e343c680800b888a0a5a000c829104a012c005800100fa208441787f9005a0f6c085882d006f176c415402d8bb20f7c2848831091217b42f38b55097220ac27b85ad006e084c39b85890b160b4401582fd0eb6038c1f5897d081600b43a7852d08fa088c3cd407d8346039c03f887700fa02a203fc0e7034601f41bf40019042002c02580010f6a1f0c412807f105e115c4de8831021620ac1ed828a821713dc0628cbb094e181c3b283750d22236c60a8590818b0e1c0748645005501fe41280e7137a20c203ec5b509ee039c2b0810d0a420c24189868b1862325a02bc1cd03750006410800b00961d4c38d875d0efe20943fc83df000220c42448b5d08160c6c02b87e502ca087c134807f02d201f412e82d508f9015e2b0807500f61f4425b843f0346031417e8d2a8003116441287f901ce20bc695845713422d8c3e886b90fca16540b2882d0d561bb439a8b6308b20f7c02b8509000205141e487990ed6042a25bc275001a10fc54180c506c22f5c189802707b9116618e8c70800314242f0800084271574109431f816e0a6a0a0c4a905ba1a52073c69916c202566b48c308017209c411882901ce20b44108825001620c45aa848909ca0f7c3af831d063e0254538410988b2042425b40958eba1dfc4a58b5c8017209c3fc814100961a641038d73149e164c07388211052208c416882b00161f9450e876f11ce177a005c3df0d3215ac54586570fa2099c10f807b00aa1864356848505fa224c34a8d9b11be0b245c7825f076a1c7c1ae86e300160252103c2070ce505063fc882f0282209a1c3c387046202fc44c4645817a1474322414181ce2084414882d0b3e05043da8c688c8b009425486091b2905062cf84e50ee61d4c49b850f1046209422b81408c8710fc30ec56b117d18261bb80c6870f18240da83870a0617f61bb85908be3129c07483750c0e223c22887ed074e0a3c2c645e98fda0e9a073c04b01ce14be3518b7716e913b611880ef039a2f5402240e78ff220bc411882109da20c441388290c36039c412448b8d0619fc16485d915d9039e22b874d129212241ef848b09ca087c36b879b05aa1da43b780e689e3159c4b744ed80960f6e487869f171a36141ed446186ea32ac44e445f9082216c0f6887915b6115c209c21f17d50fbe01280bd089611441c78aaf0fda120c14c80dd096a0fac1bc800703750fae1bb81b700110f6e34f890f060732e434a42d385a62102173c80d0ff20c0c1ed82e710510f6e352835485cf0b9c1ed803307d620844118499105e1ddc2428d450f821c9449487c30eba1c6c32286b109e213bc41683ef00fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce41fa40cb8832106c03f832b06d101de10983a506123032027cd55104100b64188077021a013c0078001005a00cc25284a1090a341c4168829101a0b3c41380cb144a20bc18d8429083a029404481e51336000c32687a313da19445b9410d906201dc027800f000200b401984a11a0e20a421485610caa1aa4156880d059e20ac052831b05ed02961b0835f07260f72027c831000210ac03b802d006612140278d0704e6196c4168add0f861dfc3b98829144e2b24413894f09ca0292027c02d0066121456e87c30efe01dc000856104fa19f433386a9021a1fa46998345009e1f8a086c4a109ee16d4086864d0c2e048c0ac8441030105ae13984ea80ef00b40198485000210a42b5882d10622b743e1871b0efe01dc413816b04ce196a03bc02d000210a448d810b106215ac019848515661e4c13380770d5105ae414894f0636107403a80a98ae6203203bcadd0f8614240bf81a701522084414870f17e61f44406882b0ff21ca44fa82cf11e613cc5e5807702d61aac14f86f10285069e086813317e60a2c3e1419b84ea13aa052c31b083a021400480a50f3906060eb86f2805b0004214802c80b306ec14b402d80b21aa40168001033632c43ee82d3060220bc0c0841908360cac19381a706d304d41aec45117e2112a0d3c8271872069a180c0590d52056a0cdc0590d522c3a02cc02d0002016462a8429005a0164000819b060212142528089083a0c6c4188d3d0f861dfc0548a4f06ba20a44a7882c86bb14cc42e4301883601fc09a808908a2112c0138bf085e70d7c1798b8a85ef338c4e0419b904200b402c80010336209c0f882f685ff12140b242f788320c9c00482f7034e0ad455f42f784e6069e41888290ff21f94590882a83370004085c2750ad613aa02cc0590852000203ec1530a51016602c84fb09f200b40008009017e042c242807d033501ce06d807280fb0004016805909f213ec00480bf02161284252802b090a01f42b18ab10caa099c13a81a7173a2cc417b41a7914e19c40d38b8085ef2e745268529026620c469e87c305160b5610f87f885171c3c4fa410b8832106c4e683b708a101660008429000200b4085807d0c9a08bc118805903e312140cdc83102cb20a43f28c8b10550166004841900fe0bbc17a8b13089211cc2668b610ca20162085c00100fa10a4085411388ea229c4958aa08217158c3268231045e2ac432a800904ea01bc03f84a50226022420e82ef0a4224ac337866d16f901fe20c841b05ea04d4228402d800200b41148ac9074a1934562810b0012333c05f8083125a129401588ad036a2e045c382b106e20b542c6402d904200b413c800100fe197c3ee845702ca066c2818505001232040f88a3b155e22d20f8c0bf125a121425281f100560a7467e424d83b205820b2c07f0cbe1aa40b2800083e3282c6a2419b80fe00b4684865f0fba07c42c985e9175206062428181106106360ed82c6830326c469787ae80ff0004417818101ca192c55c80bf00fe24b414c8cc314750606072805d0c990596214815b8ad61952072cd73040d01fe3388c3106e22e7202ec22f046200241bb805d0b7a19b41bd405d8366313c50a402d805a1aa4000867d08521e4a016c0e709ee16d4618802d0cf1002e0058d0e80a70604332404b968e1dd201bc0b70add00c62248451016e120a000c823104200dc02583db02ca01fc00080370e8a01740258229105220bc1ef8a4f104a056c139882708ae32f45f686610f6a1ebc3b98753120225f457989d505fe00c407287f50fc2014c09b40e581ca20aa0b2c001006e06340b28820831b1a7c5304165800200dc3a2805d04e201fc0258229104a056e527815b02ca20bc22b86610f6a1dcc3a989d5008e284c129416582b632f4417415b87be293c428886510c60c0422b828b137900de410882d006e017403f804b0002056c0b28829104a20bc6aa882b14361ed43bf85de81f721443348862806f000441080fb006e051a07dc00104e201740258229006e32241288151044610c400b80bd01f624240888a82806f012c000805d00fe056c0b28cb1053a209c6ab882d105209c42b58037105e19ac3da87b70ee61dfc3ca8937175e2f74310416584520ad434c86750cee29b4453883d039e2e046a7415b80ba01fc0b2815b0096000411482b503360634418419b800611d4453814b1a9d063603f815b0002012c15a882500ba209c0018a4f045225742c98a6d1a9e04cc0908a770592270c0cd415b80ba01fc0ad816599621f74169882f08ae19843d78901106212246a2415b80ba01fc025800104520ad40b289ed0a0e0bdc126818d017a02dc6a781cb02b629dc00c81d90592257433a845310420b94412802907ba0d743d1804713aa1d3c48088e7033621b443b8873009e1fd20cdc48903350d765bf86530ca20d82126c05d00fe0594283804b00020ad41148271191209440a888a708622a9407c8908833702a4342418d845210c414c8019002a072c316405d809600041b4818d07b601720c6c2290a0a06dc1c68c5f0be600ac05e829917fa2e1a02ec001009608a40b2837f010618cc1b4804b000208a43a2816500ba0dfc0c68c2d010602fc172802b173e073414a83b3031e08542b3863a831b020c11480ef020a226c14e8a2d008e102a041c0bf14760c34228405d8002) (q (ReplayFast.packedGroup 6 0xdc047c2e509360bdc04740a785a6198a047cd01113e091a006c439001a09d405382e5005205ea01bc037011e01c60008071078904c63ae825a811f023c0128029006e09e40008131033a05ee21c856b001a034c13a8b9309aa2e5a098c0010d4a07140728a8b03e1023e01b8279000204c4038808f0ad60672047c001026201c401b8439011e183c0bd802b092e0f4456681c7001208bc0f48295052603340d5889f09b107a66588a4f188e1364229877903da21e4209880a838f0f4419287ef18dd05ee0388288811f00040988071011e00ac24b8375159a05ec0048a7b0a3a0e4c0e3417b86ea000424b8071006e0c942818ba90f3a114c44f82fd1a1e164c0bd819f853e20c20bdc86b10c612342728a3e826300dc13c8001026205ec0cec82f053e32020bdc0010ad6003406984871a260fb2098cd13038901c621c86a508d219dc15c8c3107ae07a201bc0010872158404a80710262003c1c1803700522e4c26884c7116a067201bc13100e2000404a8561006e05ec18f802b092e2b340cf40378002025401b413180e200042b08131004a02340b78231017e0114039828282df0b5c012802907b200240b78149080d0f66184828b113e2a9424288311a8a0f3e3e1875d069d096e12d882286d30f340044131800201c404a8561006e0c7c0158497159a0b5c19e83cf029205141b48525150a0c4c098801a879f297419e4369828a063219eccc909b50c7e04a8561051310e424d80bd159a022c083865509a6324201bc08f0056125c01b408f8936082a038c001012a1584038808f063e00a419e819d000a08c405f8283039a0a6c1638017113e0de4144419d85ae0e9c11781b105260a6c0ce80b7031a148a19ec02909ee06d419e820106d20e9c1e6c23112b50da61b48a7a874f3324589433d836a13dc37e823106790da6117819d080d0cf60da84f715da164465a8b12863f0c7c33e409588d2025218fc17b0ac21a94047802b092e2b340cf803786ea00dc2358369113d067e16b831f067a0e9c18483130a3e067c00443a78a4a2c4c3b083a6867b148429183090ec23034149431f863e1494290814506790c7e1848313181a00240ce8523033f04c42e9419d8ec20c7c19e408f893602f4566824705ae227c178828a80e315840008439001a034c13a86a5033a00945cb84c9159a023c038419d833a05f40a48a851622067a144c289089d0e9e1178292874308a449c8293016e02fc0e58d4e873f29fc3414393816e06321c6c1d90c590dfe44f8aa484832104427824110150da627b81af0ade163a1a4c6a501c9025635280950ced0d1614588a10a410c3610f8bca806f2ea445a89f3006e1132180c1570c590bde2dc88b285a71ebc4808b550d010a7e1a48828851714940ec8520848f02f4648424384620e92105c207017a2b3428e8008840f0094013860883af09d455841c58d4a11a44e98207057230c41cb88cd09ba135c60b843d021d0006000802d094600cc2148d0308360c6c195832715a61a6434f818100560b6c1c38a73159a1764004822f18ea0714658829d104e20a44a6877d125220bc33589c710e1060601388bb05ba19146cd4085804e0fba040c803101620245fd880080b721ac3f98169193100c61ce85d2805b00c40198485005a000402d8745010a02040c088291566099c214874700ea107418d883115ba1f0c3bf882b1ac214ea0c2c9f115b902062b3816b105220c4410882f101a20943e887e504da02020c0c55d09ee16b432685230852090c3b64085805a016c00085691245016e00080310066121401689fd00b501fe2b4819a80b720c4417882515ba1f044948c9f1a9500c60168567000210a4297865b006208a45bf82730c9a016c179832b064e01dc0658c55105e141c24284a50056049403f829d170e0f645a482fd030221cc4dd886480ff08a46a780b7050501de114864d021a002405f8083094a2a7c015804504920a0a02dc273045210a427b821b09f2032c00484a1094a02fc0158283170e091c1054031805a000421485670cb614bc03f827700ee016c4178185106200c424281d6806310a42b3865b0a5e2f6420d841901320cac1938b4907b20de4018405b8a5e159c21482150942129402d8c75001213e41848b1280b708c405f80850056011402d85cf05062abc19e8b9d149a295a141ccdb0531085620d8419010a0c9c16b81a797a2002203bc001085200b42b3865b00fe09dc2978077021a085424284a1094a0a0c0048231017e0214326841d008a138c18d8047034e21b43fa880b11d221920d3c82f034e2092141c50306ee255c2fa88fa842b2f6420d83cd1af9084e320863703ee0852084c30d0b1901fe418807f0212000401685690852066c4fd86a301962094242882f03af208422b8829104e2a4c415407f800200b42b48429120a066c08689fb0d462094417807f090a12842528089034f333c11880bf00560b240fd82990d060a743e08929193e1992044c009011229e203fc07f001222d4557841b00fe00240438ccf046228ec14181fb170106060c08d650f5d0606332866310e216646364123905618a4413410d845e2baa084c831000200b42b4819b034610a448d80770196121469e85090f8e1dac3e089290f861d4c4128821105e1f4441587f908ae198433281090eea0154154859d07c2) (ReplayFast.packedGroup 6 0x208c41387c30f820f7c36b850b0a2d07a62a8898d0a42061c313865681bb14bc006855108c2003406e816e82c31fb40aac4830376037c5c04085810a00a401382e500650216006808509fa05540f480bf021f357c50c4085821e003413e854b0ab20214126822f000e00343d582411a3a058400c87ed139d0936006827d0a961564042810f045e00343d58241005634741268a3084fb00cc042822f021e003412dc16f04831eac1f74085810a069e2ab800c810b043c019800d02de037410080bd0f56021422882f51819037605e80dc82df038c4a188df0a8103763d5844b08a22abc1c783770906002406e8231050612d2087c00d02de00cc00688c5021d04ae10186148243139c2ba8c870d01043e54481210c9a0a34225845108ea043c00482f50256080c0ff8546821f043c004412180121934121828d08ea114408782f5040100ce00680330aa214bc5668121023a260c4628240824300cc2978acd001a154408e81210bf214fc19881a681f703ec42241218a5e2b340068551048208bc4cc802b017a073414a829b0242096c06f844a84b70b1c12d827301160454083425b89e2298a120c52f159a00342a882410012090c11182f5018e11442fd80b70a82120c0f9839d072a18ea121c449089602f406980e284832b341058a9d001202dc48942238a5e1fb400685510a8614fc2fd86d5037602f43d58aaf052d07c61968536837f0cc44434155823a0032084c22f012b231c0064033801a00cc04a81f102122b342f48bd9023a06fc5538154837f003404a8109159a04740198bd903e217a4105815597a21fb40048c4d05f60e3c2418b6715a206ea084c00d012a07c40848335037d0426239810909fa286408e4109914e11cc005864d143208bc6068109189a0bc40aa820083e322d4225811d021319341178c4d19a9025600680950c9613fc2808009017e2b3445a81cd114d02560848029004e00cc0068557065a262c1da81f1012a2b34111800711b2264429b422397b2136a04ac1f108a600340848029004e155c4c58603011e0cb4019809511b2193410e823109b60bf4415882709ce0d2a0f8c1091a1200a401387ef089104260068109159a04740848033001a07c42f485570446082e1058a31005507c6084800d03e2155c111c20106523422100c5430a7e080430a41f1959a00341058ba900122bb4302802a82130034084816f89fe140427e816f03d3003428084ff19dd067619483ca82ab229c00582fb088a232409541098212002c326803302aa08742398c310742208441187e50ff2209c4168ca3105504260068557021105ee2a08175024e1ef40154155801a055427f850109fa33bc0b7c473143200220aac00d0ab205bc326800b181a0ca40aa854302e6031a005c4731862229c23a85bd035e002a0b7c00d0ab204220b6c8211046209441887f90fa2122430841098c9a112422581091819055645382f5088a14fc4648614821f16f450a410985ea02f4071c5430daa14fa019c00d0a9613d401986a9159a195c07180270052023c196867d067a262c46c811f0c06055413b40e3801a152c01986a90cae13d433e80e30f5609da071c0330d520034566854b09ea144c07187ed155e042401885230a4205246644109959a29ec00480e786520c243ce40e3959a00342a584f5089602f4015817318ea11242a180d385ea0022053c00719c102861dd83b70a7d02562398c311735023e2a083bf0a8500ce006854b09ea00cc453828b06123422019c44b016e24ac2908c7519c100360068001093200cc39f82dd0d421a4446f81c50872195432c85610ace32ec1e8860709ae137c2e6846b037a043c050835a8107114405f828d078501ce353856901a501c61db8358806f00642338c3a801b000400688ff0002003424a8033038a0f1424a8bf9084e31d410a83270196090c004400d800200340b682e6801b000421c800d0ace23ba006c001001a00dc1e286a508d20ad433b4037801a01cc0388001012a020c0a28037170e174c18081cf170100de000800d006e01cc03880831062119c1c882ff0891020e2b08229014e13ec16b827d06fa02fc15982b102ae0a0c071407180020d24047807101062e1c2eb80150bba0e32041c46706e2305c5ce88ad05ca236c0fd80090a061642038c22900e214142818009017e020c24b849b005622b40fd81090505023e27b80e700e216e444f8c05036a160460b82e480e700dc006807307420ad41e24073801a01cc04740a78a4614840a781570626088a047c229000209f41be855f000602fc0e682b280e7039c5d1407199523404172889f093630ea01bc00d0b4a0002006c279000200dc0398071001a067435284690cee19cc6188285119d01c60388073806e0b2400084390ac20254039882f1062023c0f48be708a61f04416824712520b9401481fb059a198c14e8b8105ae0e9c0038cbf066e071c0a680b700360f5c1898358811f13dc164808f040607ec65485910b2615bc1bb80b7014e071a047c4f7011d029e14e80a680e7000404a8561006e0b24006882f02f620c40f48453048e0b9404681fb02de08c405f8b8100e601120f4ccff17cd05ee000803705920254006882f09ee05ec10181fb195216442c985b90ade0ddc44f80b7089612140e3829d073e09020e3c2831702302a0bdc4f70002))) (q (q (ReplayFast.packedGroup 6 0x70a0fcc43702f6019402f8659013e011c13389790caa07e4326821d0cfa32c42e6882f037a0fec229846d08860f741ad831b15be001c1198297053a209c33587b50e1e1dfc11d894d100507e65d382d70b9a06f4444835b00320f720bdc6550d960ffc0fc817a83d3088c0d681e90c9a10cc0e286550cb217340de806b048a0ffa0f4c203044606b434a84a302b62e9c00782d70b9a10cc05281bd06b607a41fd41ad88de35e433b83810359088e0f98a1f0446056e219815a844709dc50841f98caa146c1ff41f7894e251a0f9c9ed038b158447b417b8b9a06f20a0c60516e104be352827a8243028417a80e2821320ac4138b4d024103ee302859080b3003401980fb09520b740a085e30e7e1a6446280bd05ba12a401280570452112c12687ed00b103ee01980fb0d3e243c5c6802a81f700342ab80330212129c2518485025e00340bd81f3000a08c405f802b0506183416d8387186a0a741e6869903f207540e2854509ea0c6c09880fb104104c613983f281f732c405f8231011a011402380fb03ee04c441741f7909221c41f54131935204c43da417b8a0208bc0158cbb0c1a05ea0f9c0330212129c006802b02c318340048329158104260978161034e04220b0c00d006606e400180bf116a00ac228860b06ea0dac449816083730b6c6044109821200cc006810f037107a61ca83dc837300240dc816f181200aa0dcc60b066214fa097c033001a1a8424c873f01df251c65d4033801a00cc00584ff0a0213f407780bd020a03e2077c1b901de14bc0068551001613f428084ff0c9600cc08e80bf025600a42fd8633050607140f48545128604ba0f4c417082a0114124865a838b09045578ba4813313d4197842905e6107432d8099001d06e6006803701df00342ab80ee824723345ce410f89fe0022077c00d0066043c09183bd01dd048e006800b09fa140427f864b0066048c0148193801202fc095c2e500ad048e091894302561512091c12300561514004812f83f20f32091c8cb03fa0da2087c00d0066002c10781c5092e13f428084ff0c9610e432a865b0d4a002401580bf173a0a0c596837906c62dfc12040f9804a096a077c32f095d002e019800d0016154429780cd01f2001c11789990056126c05e810501de14743d58aaf0482271207cc00d0066002c2a880cd0a5e1eac07c85ef0232043c18d8c61016e048c24d84a5025e00241bb85890b2620c4410882f104a2a34411412382de090c01540f9801a002c3d5852f006603e4012849b017a04bc004812305ea11543f68aaf03761cb2091c00d0066002c07c8025017a0414252852f0aa21eac24d80cd090a14fc2a182230bb205dc2278365165a07a413e867f0f8224a43c2882f10de048c41240f98aa203340b780f9001200ac0ea83cc81f315440668005005606e42fd81f30d4e083c31f40cd877a0f0429f400b801a231400680f9151203340198193017a0414004800b0aae0a22005c00b1269064e0068033151219340d380090372038c352846905ea274c0c9844e81f30034462800d0aae033400680f90c9a08c4004832906121e7410041b9895e313407140f983ee0334019800d051203e425780e302de333c62640f9851207dc3d58033017a0414097800906ee11542f48aaf0b120a542ec800d0652003407c83ca825f040c08284ec81f3129424283770f3a115417e845301f204bc41781b90f6a1ebc3a989010cfe31da144c1f7019a00cc00682010512009431981d502de0f346264289801a0334019802b017a0414194825b981a015e02b829a848718140da8591079a0ddc00441f7801a0334019849b02de038c01581d5079a16aa0f9c1f703e61502107c4c3098e19520eac1f903fa15020e2c4bf09821952066c033001a00a469383bd078214fc2ac8bb6806f15443734033801a00dc27e850109fe00cc042c0dd001100ce01981c5001a00dc28084ff004e00a400482e5159900de019800d006e02142a886a70bf20f54050863f0c6e075444f84dd09ae113421e80cc8417213c40587970fc10216084800d006e00cc04281c50416152c2e681bd037e3422105c033001a00dc014808f0142114405f8009066214fc1da817708720d840c5865a82ab2104323884e810b0dd43018d98806f00cc00680370aa205540428007133200ac063c0bd06b90216019800d006e15440aa80dd00120dfc121820b018e0bd4042420b8d4e1544107820b131d021600680370aa200cc0aa80dd04860214353853f01c6150c2ec85fb017a058c326821d1786195c32a807304ce133c0458107059223cc418420b899619520aac5ef1166043e0d785b30b1500de0848036810b31345fc4037801a155c01b800d040203742d54037821200342ab8033038a003401b88b3010a05bc566820b001216e41bb802b0c0a1eb2042c2071add00ce00680850a5e00cc28084fd023a02fc45a80dd08a21fb4014836b02a9037605f810f116900ce00680850aa203744cc8033004e17e44c54033801a02142a880dd045e14bc12d8032849b2abc2254241802e2ab2080c4891049037600680850aa203742fc80a10a7e1144198875481bb02142978033001a15440b78101017a037416487ab048233cc228844b043a08c4229800905ea14fc1e58543122e176441081e9049a09f6405887310ca139c22f424d8d02) (ReplayFast.packedGroup 6 0x2ec1ae409189ea02845268521028a0d12041cd171025014e27f81bf0055012627a802f861e31d46b74023804600bc2518a36805f10cc01185570caa1a6462887a104ce288c017804909fa1804455853f0a820ca41968129001200f450f804107fe0ff419f87a70bc60b244a180f7014620b44178cf1101a208c3e88d8100f6103c3da4049805e008c04880e90122008c2198c510aae195434c8a23196200bc35087a101060bf4183840d06ba0ff422980490086193427181811059012621985570f4231446588083081a0ff4229830706ba02ac06a8a4d04ce06c45f28501118e04a407a821d0456150c18d833f014620344128823105e209c41587d10ff226cc67b805303d2139c02487af17d61d7439182e905950246011843318a2155c32a8699144632c401786a10f42129c254868901060c1c04880090a02231c0948540812310cc2ab87a118a232c4041840d07fa110c04880be830320bc4cf8826817f10cc1fe845305fa314465885570f4202fc325804515c604c430e882f16b614543da40bf805619340718541143e010419f8173164609da041c26708660fec1ff846d008e0f741b18b7f010500be21980230aae19543508a230f422314017818103720704013860b065a30ac4c58ac102ee192c67780090c3a062c05f808d06be0fe402241c181ba06c666083fb08da00241ee832906b106060178023118a10cc2ab8655094e12a4346802b02c208c405f8705024b316c1fd40d5847a0de41ae801717bd00be01188ab021a0e1c11880d5001200bc304411782e61512088c2f5158103a630585a681cb1a7c57d407189fe1932028c5f711a100be2538d84804700bc34c882f00a200bc34f869900461014251842303c6060418d80710196300c10a832701d620140158cb10012209c16d81b1045e29cc14985d9053a09041bc844908a619ac3da877f129a2c1a038c387021a0354015402380a200bc34f86a1004610cc2b0831516da039425382d7017e11441c58070818b10dc0eb402380a200bc34f86990d4220b441288230046043406280d51975008e413859f105213942198279105631542ed80230ff2096410f85710fca187403582fd060e26ec4cf896103820024155845b063a0f9c08b88948047167c2198229018619342ef877d0ee224a4011845314850356253860706ea1a6c22885030ea9024608880d5184d0146017869f0d3201440bc8091086e03ac32d82750ff220bc07488e3012e109418a812481d302440288179086e196c13a802f0d3e1a6407587f9105e03a4092cca7105a20a441382eb0fc902460288179005e1a7c34c86a10122108c4718135047a032c2258453026e0494417413789ee2db2092c38b0846196c1338829105a209c272859f133e0bf41ff8363008e2dfc0294091805e1a64417805102f200bc34f84330cb6099c0748091104e030c414882d101a13942cf87f91b0204941e340e9886601440bc802f0d3e1a8439d831501ca2db423683ff004e31cc27b82d7194221d434b4091886601440bc802f0d3e1a84007809106420e2c224846d07ba31cc0744051805e1a7c34c86a10946129c028843701d620bc416880d0ff218743f28269132e209c2b080e481d710dc5ca806704e6357421b827310fa06f432d4051805e1a2425184850d3e1a64350805101d613dc3d3873a81d720a4416880d0fa22094411882f104e0894272859f086603ac3f280c319ee1fe46c082370e1204963da80470ee6285a075c4e5134e0f9c11283e500f605a413680eb04c2198422e871908b61dc409b40eb8f6a24a43ae8bc10821014625384a3005e1a7c350805101d6158c072c4330e760c545b6846d174e0f741ac4051805e1a8434c869f0946129c0728bf3095232c4048817f086615ac32d8267105220b440687d11056209441788270ff200ac67b85db0e12077c38388a30ae201441e486c681d7003c21985610e762e4c23683dc81cb0244061c43312350246414882d101a1f4441588230fca089403d826d0bbe05a43b1402f82b600ba041c82f00a720341e387f8805f014c01780e5018a024404186908123181c65d4083894e32ea017c02f085e126421d402f80a604940418a2314d61fe44178bf307d20b2421981c50cb22fa4416826704ee0244413859f19ae0f1c24780c3005e03ac584415d886e09da041c15d00a604940418b7f12da003a0aecb1909460abc34841258d2a1a4c07484a91b15020e0298ac914d6288c63984330caa05e4254868f05be07ec04183fb07fa2ad464a4083985211b422087a707ba16343258ba706b6063c0ec86da80a7014c0138029094e2e3434a869111be0ed41dd844908a230a40f98083051a0a14147864d024a05740ee84370e4d07763e581f882bb09c462441259b5e173410c81dd024a05742838c39001e10cc56141f380a6129c5c6836680a7014c51186130d221a4c2548cbb05bd05ee16f868f01fa11446c6835c80a705ec511805283d31ed44d9417b88ca10b424c8bce80a707a434982db14d607cc21b865912f205ec1338bf30ff2011c206882f07f6114c442805283e707cc32684330caa19640bd856b048a09da0f9c2db03e629ac16b85cd0866195432c817b0ad615e413b8249049633a461441f383e6193401e81f9886605ea0f4c5d9040607f434a84a303d210dc0fc82238702)) (q (ReplayFast.packedGroup 6 0x40c66e89430302079a10ec3551405079e10e81e7101908760fe800b0aa219841408593023213f42f78b910439079e33d81e50f5e24a44808949044a19ec0f2882308461b8201bc22f01ca00dc0f38825044e208a0f3c1e7104608be21489d883cf04c411740d3823217bc0f380d315cd08be3d080e5080a20c41a7875d00b22b5a113c489106107f601b81fd04e226ac412882f08ae030c41041fd88a607f4113822e847b14fc3178360845f15441fe83fb162e018c004821989fe0862087c2290c9a231c0874227886607f210cc2ef132907f62298023009e1a8c61b416b8e8a013e2a8800b03fa05ac3988059009e087410c87b510bd086610c880c843b13f467d42198e3607943e887e5044a09b412f807511d9013e027821483fb01646a48131042a07f43e84215806e20920fec1e5104620c42448b4483db008c0f641e983d220320fcc2c9052607920f4c82307be00c20f2c7771019028e57887a504c5002e2a881e5029e2cdc00581e90c4e195421c800b03d217dc2a881e50d7e13d4003814f166e189c4fd86550b7e16b42ec85c1014223842c98273045625d429288250146077e0ef81f9121207f4242844c83fb0f3c33f41f99776208469c87c1125226c441740a387ee20c412a8bbb1a720a740fc400b8636028c353800a814713d42a881e5029e149419d8654801707940a78b370b7e164c2a886bf04ce13d4470822b0d3e194c31380a302c61bfc4ba800b00d20ff20fcc7c11252198c417400b89ea14940ef8825001620840fc877715e21c6438d89290f8626c46428adc83bf0bf443c885b108207b422b81de83cb15440f2830906521d5c0fe42038eee2bc20fec4f5132607a20fcc811101e2a3440e41e589ea0682043c08713ce106a0cdc569120903561e3880c815307345ea829480fb11e406a405d80fa121447180750336352c2298a55008e02a4490805c8337080c3da407d884601f402383fd08a605ea03ecadd0f861c3c417805d97e61fe411d82a3101900e6211856b033600e402e83150ad6056c3b381910cda01f202ec423038615ac0cd8423120a056c0fc81e511e2238c18d848506221a6421186cb03fa12943e58b2d00ba20c456e87c30efe085440d8815129e205a10ac7771052209c512882c80bb0174618893d13f10796211856b120a066c365846f0dde040c0f242038e3602a20ffc4530ecd07f6365846f134507e62b486a3163100e63c586d300721b2a0fbc4e900ce19c4231831108050286050837883e7192c17d41eb804612ba0e0c673072e13820d3c22904a22e240348c0e82f72b744b88d4a82c304a4325808f0a8218142be84550055049e01184a1065e0802048c023106101064d288268063209c3e8822503d5008e018802300b21264006858701221cfc35080410baa1a440fb835d0362001c27f854302ee275c0bd411f846e0972048c023034d010630686908063008c00680310c02024437f8023001a00c427e86010122152c2a081c102c201040bb8127023e162c4c6859305fa20844118825105e25f44a88d2883bf220441040418046003401886010122016402085e3060a058416f84fd0a9615040e0864302e220840048c01143e114c411882f101a1af43fc4091804601640b08041001a00c42f18601038201442ea84fd0aae150422587ed0bd21cf42c540318082008c0068051038201640ef854b09ea0244326844908a2160c011800d0382077c2a5809109ea010422484510fda00c405886af0035077e011800d0082222c0e0802300b2003402081f30d2217dc65881de83eb15644eb41f383821a7c658802300b2077e41088251056203441384e703bd070602086990d2a07cc07e81c1004600344498601128e28a402c816119e605ec228838b0a2614da0f9c023001a010434c894702c200aa0e0c023001a010444986010d321a540e088dc83d7208c41588b109ce0eb20f4c4f50a9214fa0ecc2a518fa0a9a0b7c5010f45058602081610046222c00641618082008c00681610aae07620b0c029004600343068041181207fc01280590412224c4688cb10aae05bc2a284e3063620940b0882103bf20bc11283e282c3326c408881d125e2fac6c48bf30f6a04c43ae85770f9d028e27a8c06808312a4253802b0946208c0518023090a129c2548041070e003427e81df101a14ac1ef882508ae08940b0831b06461d6c2858b1b05a2209a0b0c55701c5028e0208023001a028c4ef8699105d036627e85590281028e011800d09fa12a4253855702dd010601180410bfe0034113869f0aa207fc0fa872b0a8a0d044c74041808207ac41640418046003430684a9094e152c27a8b0103d205bc2a08c3502e605d434c8b13067e0cec326816106262efc0208043007a09dc13f80a301b2120a0f5c82b00460034251805903be07ac2428131101a208c1ef88270fa2139c4d341eb83d618342428173022e013418d84e317e618d441141eb90460f7c5f981eb0ff107a6011800d0952129c27a854d01c60ca462b41df8046208208bc55b022d03a633b80e90ce507763e8807b1045076601280290bc613f40b741d7800a02fc01541c181fa06c60d88450837f0ce431d41b9831e308a0d8c3b705ea0d720c0c2290e0905365328678828b13dc14540f789de0f9207ac4fb029a148a074ca6d168503561c28676817f) (ReplayFast.packedGroup 6 0x1c61c8814c802f01b4352806500820034011803309ea287c3268043089e112c0878b2d002e071a036c065000a0104006867300da152c27a8d6912560284038406d8ce619dc0ed8a69006201040068023006603a40ca85d103ea11541cd839716b207c453384ae80cb0104006811d00ca008c0198d5300820034032806d023a01c204ac6a514cd01c6020800d0a96056c2278455089203440668b610d4a07aa036c03100ca01b453689eb0cf101b60328041001a008c0198d4d00da01c4004406d80ca008c02080331a9a0252032c03100460104006806d00ca0db400481110cf200cc5328c3d118d01b60888023051e010400680330ab2341c08886730ca20104006854b0ab219e45de82bd06da01b461e816f0c9904460188041001a008c1c880650ab2152c2e88a6d03b619dc35286510d8203b60208023019700cc683406580ca044407680a080cb0eec30a8da9004a04740904041808201942068b2a80830104032c43303850106237882b01961a944128031105a008c41880651046122417e8c5b016e048c020406588de20ac018882d00c61fe401c84230ece29543f281ad008e01940918827027e111c50e41ad88de3542091c317125630ca065c023019601641118677086e30c409181ac81df03bc34a423385320a0c0dd41ed8d4e07b2109c01f0f9d07b632a87b30cb1075e2558bfe8113001c0028429064e106420e81030111068e11b87f882b713d419780e3160104664178789104100c62b3803081af14d4420403180621a8c1198c370cae195421f827680631a8c0ad80d7023224fc35182330cee2dd401885af186e03442e2810e808b0114004412f91360472087c02d089e112c1dc837909fe294206bc6a30caa08cc5ba842f025e126c0068497041e09644c3802a80631a8c32b826706e608cc61b8b75023224fc33b80d7053a16bc0878a230061043e08783ab11a1043e157820f14b100c633d8a5f03da1a8c0878bf30346075c10985f7149e192436c87150dba208401882c90fa226bc186848513b61ff2018c031101908ce08c85c7114d084e34981050d21075e01581eb0bfe2342094c27104a1046615a86a30ce619d406f86570caa084c133801b08c630c40e986410c722aac26585d9085210fc2198341004600b408c85fb0a86075c32681290465075e0b1802303ae079424288310d0e1f0c15cc71b01450ad635186730cea037c32a82130036118c0e986410c722aac265843317420d04011802d023209642fd811d1136075a109c6a301be006423f83950426016453082be81c710a42ab832f11160f0407141e783ce14fa159c7fd0912008c405424184821062052c4290ac227dc19786ff076a02920acc4fb02b10abe24e82ae856313dc2d68b0a855f127c01541c78a960d12096c1c7050604b46b342ab87f6293422642a7886604da118c4f7021a0e945898231061e0022152c04916250a7e32d86590ace1aa20aac15510150a3e3528672841708a414c41cb83320d1c1a881f2836f1a044b88d8081fb1ed43d7871b12021a1c105407781fa08a41418135036e094403b842300b101de01482290c9a10742818076836f08a4141803b158a043400440fd845206dc127825103960a4c14c80fd051d06de11482a5039606dc12a864d0a060024672803b052a0a7c015810516a10a7e013829f05c90a961498299050a03f409a802b053f12ac5e9865308350a3e0158909026a108c195841c85131a443498a5b19d909265c3824907fa0e641ff428585320a4c07e82e484ff208c3fc87590fa1097e217825f07fa2d94030c061001109f610f8bc884f706dc66f426386520c1c1ac40e3883a038c20c425f88ee311212ec0b1089d096e543819882ab07b4427815511520e8a12cc5fb0bf200aa126ccb718c6113a095c5d91551021e19784fd105613d4413850109fe0024325867b0aae2d644458429090a196c673841d04ce021c03a803f0cfe1f0c3e0871b125215cc406812b05060a744d4882f0ce2295402c424b8e7a16420f7cc291aed069e33f81ef0d05043e639869307821a52031c063056a19dc01180cb88de00ca031c2b500c609cc25d805880c70ad402c846f12ba018c13881a7073610cc1fd40638d4a209434c883100b2032c4118489086611bc4ae869910621b2c0318069021e16f40b240cb801e11bc4ae869910621a8c352842314aa01a412185bd05fe032a121c423065e155c51b824195de029211ec9590bd60ea429c422f845e196201bc271006d08be32d85690d51089e20c841d094a128409a802b13360a0a10ec3ff0732295210ac84108ae21e2071c4170206038a0fec32f13ee0bb41da820083cf307c2a141819022028c38d87c3129104f61878401031e149a069c42f1639013e048865f006e09c4005867b009e085409e80d3104d04f6295848509122c1a069c67b006e060410a82710cbe013c2198b7f04e6099c0fe8551027a1994521829d03ce1f0c38d882b09fa17bc2a0816301a6079405140d388661cac01b8b7f04e2002c2a880d300060872069c229023a150411e83290d9e095403480d31055079e341867f15ba20ac16485d9045213f457681a1958a068209ec7b50f721d743b587d1104604f451e84108303085401b82710cbe19ec02784330e562dfc13982670aa227dc51b832f0da61e2c1e9862f0a8a)))) (q (q (ReplayFast.packedGroup 6 0x1f92001c5b900460334001803d012601bc01640938b72033401e806f09ee287c2a58093004616d42d680030ade16dc2c986a90cfa195407380090456053c4ba898d06762c042ec857d03be2092037c4f7015a01ba049c4f701260ddc5b5833312ae028e56880fa812713dc037c64d0436314a01ec0d109ee164c2d685b50046033400180e901ae152c076803d199a01bc40f88410fc21fd4405826f00aa0f1a037c7e906a602d449787f7136201543da87530e1e0fd4397827c807b16b42da80230006035c04980cd0b2603a40768429016201bc0b1803c81271aa447c406f90f2321451c868313e2341201ec03d103e085442087e11016188c427403d80de115c4218489007901be33087b50e3601bc159848910221f4c167826b014501be33087b90ed61ebc48087b5007a01bc0498ae08163008c2da80d709ee16e4066854b01ba164c07480d9005615bc05882090bb215f422a845108a612140aa867f0f861f043a989290cc21232076c8130ffe21643ea883500aa1a72074c0d70b6a16b400180e3804603863548b4a81bb0dd4301824b011d02ee0a080ba81af0034068c5b918521cea05ac2130f9902b61bb830f03dd00f640787fb1082035c01e406f8ffa213c40882cf007b0a8c1cf40038b72227c066856f0b6a13dc0378003016a112c12f800d143e1934533803d09920b04070406f8b72227c27b806f00122ea41bb8d1304be00342a581d501f501be056806f04560e92056c5b9113e16dc27b887b01a600342a581610c9901be2dc889f0ade113c69680ad0afa00ac068800d075e01bc06940d182ea0822037c5b9113e1cec03740cd80b215bc05b85b91852113c1bb80c1981a0e9205fc023050609ec68540bb8056180c4c5407580ea2ed2052c21f09ca09a450040a182d21be438c877d0f82060c0788167047a083204cc099056e22940c88672813319dc2408a9a810f155c197812b128901b601c806c80e330a41fd83fd18b60c4443d406588660a7a019c0710ad200cc21786a70cba00cc13a827100c9020e0268d3a80e315ac038406b94fa01ac4e04071806601c413a827100ca005c01180330d5223da038c03300e2005c01184330d521972038c033085e196a036c6a9163101ae242831b03c501360198433008700cc0208559002e008c2d18655009a010c03580650d5101ae2fd85f900d9010e02685590caa005c01187c900e21aa43178043031614f41b040438ab200cc0268655002e008c03886a90c5e098c071863104b201042d1854301061934021800900d60cfc61f40838ab200cc0268655002e008c354862f04c60964020882f0bb2168c242810501fe04942298083118a03e2041c1e501fa352a038c04d0066168c02080d3085a11943e58d15089d013601987c904ce005c2d185590caa0104011804d00e200ac036803f0a8214fc0b1817103120ca400480bb0106119424d82aa810700240118655002e20bc3548087067218ec2c984b3031a2a645c081e50132020c6c08181103d02660f282b90f69021e0048bab07fd01c6196854503160d841e883d30d5101b6036802a809b00cc2ac86550f92099c2d18041002e008c0148173022e2d7c026864b023a021c41786a90c66084406e82e100e2081419f825a810f034c21684650f963162038c3ff008e1f2c054882710561fe42cc80d480db0474280864b002e008c41785a30176010c2428105025e015c20683fb08a605ec418406581a610b42328a46808310dc13a87c880670034019827507e500fe07189448067010400680650066222c5af84a504b100ce0118033001a00fc03281e517e601042ac801702c624344178d890f6a1c6c08f87f880cb00fc01180330ff20794410823703d1010601f80230066005c4188cb1105e2d34020404b8d522d62021c005004e02fa020c1e5036e203201fc00d0b4615644eb80370046005c21c86a8802f010400b88a700ca010c02582bb007e05441388c8904ae08b410b403f802e01040188023006611a401f806503ca20b4410883100da1f0c3e888230eba0d5a021c065002e11cc2348475114e00c4020800d004600cc2a584f50b96148407a8071001e193402180a5010d010e011804305de03041004043814200240218450810f18cc465877a80970104011803301222fcc0188041001a02642ac801700ca209c229882b10421f443fc8b4d09ce012c04381271115012e41183df0095026600b846901d9019600b846900c901c627a8112802f00c4020800d004600cc00b80710d4a10f447c897901d101c600b80658082003401180330262190c683403f80620104006855711160264093401780620104011803300ca001401f8c3d03ca005c418882d019a02ac01d8071053a04a2066c023008200cc018803f03ca005c4188271123e20b403687c30eba112c242834e80e301b43e0872514de2032036cb0d1055005e0208031001a01940368017007e008c0028c3d143e000c038864f0ca61e8c484844b090a026441883cf169d01c601180410066079400685570132196c13381e9104100fe0328071089e1124021803f0c9a138c242803100820034011803311da2fcc4188823169e1f0c6a386d680e301b43528023008200cc00b8065000a00c41b2807106f20ee41db844b007e107c0f280cd053a19e42c9810910610336020802302d9) (q (ReplayFast.packedGroup 6 0x8c60681cd011606bc08c829d024a0b24229883105c620bc33287af120202ec34140c78116303408281030e0a037c22a408b981a02f401380c7020a0a6c4f2808a81bf02f414a81cd06e2147406f801a821302f40128c75021230a45f18455020a04cc200813706da0ddc00d81bb01b61cb209bcc750182022a099c30f0182316a084c0bd02120c3c60680c119e60732084cc75017a04cc0e6864b04520a2c2b183190a4e076c0844133820a1584013828b028a13e40634069817601a2080ccc50cc2208c3d78901020234f205dc825017e208a055c55b09fa02ea033cc3d086a019c0554121884225ea03fc31500fe0ffa08dc00d085e1a940904119804a0a12075c0591a7102be18383fa81570c1c1ff406f8a42148c18b814902a601bc00d40738292054c12f406d8ad601b201aca4707f9008607583771819004e04880350042004c217870d12520a8c11a882d178e1994547859f0b26114c415882716ca13dc039801f0ac6148c0d18149024501ce11a88eb0266148c2b189ee806b00840098035003a209a01ac01300421c341518221006a04f43f24035885e08d403981a316ad007621780d680272094057872512520a8c1108a97178e19942c9838908a6004c284801d0266072452b82b10d9a1bd4008817f0286046c3cf8c5a803b004c15180210e1a2924133878c802724a41518665178e0e2454b80af0c361c941108cc50ada007400982cf0d6100764948bc7198a0a8c332845300421c34110801d027608fa00ec929178e0a8c332845301e615b41c48a970e4a088409c850d0d9a1ad438186eb034a02ac2258485059e0a845fb8035003903661358701159d02be49480af1a3e20b2057c929178e164c1518021105a209c54780d910550086006870d12520a8c32f8221046a09e408c88210042347c41685510d4e10e432e826704761ea402a87e5026e1f42010c00d0a561c3449482a3104e2c6c27a8bc70b26148c0998a4904ce0df200ec021003a02ba09ec2690f5104de039882d0b3e360209acc290e0a073409a88e2825f0c1c5d983fe82571d5414c412999c22cb4227412789ee000c37440df81be036c12e837700890496232824681b313dc06c411f8eaa113c6b180ea814f00342ab81251062029c4558b4c814f003409880b90aae20c402c80a681c7038c08f883081c7038c00785611062049c5a6800d00b204a4053c80d111a1f0c3ae800d014e0d3a094c56109ea07f2093c561001a04941d240e381c6049c05880ca824f158403182ad002d04960ce8c3c8193019c064412380be0ff2090c2230019038e41880e307d21ae40068131023f01646a040e381c6047c410843f141d047e08e883481c712c408e80e30019047635481c4813f158418a8927013e109208bcb4d0121044e326809d89fe140464a407d885e1a9432c847900fa2c5404e81e0821f152c57f40eb81d60a0c225844f077200aa075c0bd117102a63e580a881a31fe427d84f907f60ffc55b804700be00ec0d180d101d6158429440eb8c96164c0c7839d1256006c41781cf05320352068c4f909f60ffc02f81a300760fec2298ab70ff213dc32581330a32196c13b8153032220bc16386df04662032064c0d102ae03241ff8251061e30f2068c253021e095a05fc489012101de18a856108660d8c1af83b101a101a600684331052008c41880bf0f861c6c3bf8069104603ac061802d0fca05a4101880d0452193427181130ace196c1248227063614ec415813700ed044e4148b55137102fe0118831001a04740894069804620c400688290e361d74034842d104a12244c487d10822276c06187e5005a05a420440698ee620a40118831001a0bf4034845307f211942378825105e122418a8307104e1de461e811d0f8224a4332829d04aa04cc47e40699052003455d80690e36008c41887d100f60c44219830700360ff461e8c95017e052c40681171a7e09941278b83005a058c0e981bd032d01a60348471165102fe114802306222e1c08f80b7017e0a5208fc229170e006c274814703561f443f2802d03f201ec5ed411d9a7a2b74341848b05922e8c1b885b108da113c0d987548227351441840a7904620c441684850912124424988250e2620bc053880d02261ed43e185e50da2076441080d3085e196c69c8245169a13f456481a082271d7438d848509122094053880d044a044c41083df0dae138c08b865b087a1f442bb807b06362e64132411784ce09cc69f87d0822712142448825014e203421780eb0b461f440168d3e814f08a402c80d308ca10b448888c7014e00ea088c0230d51043e325813d187901fe27d807e8213073c14b409d9862100c04e81c081ff19ec3f440fd8ee224a4287866105fa07fa052c21f027e029405040fb8eaa011207cc4370e5503d613b8afa81df1a7c07783b3051103c6217891c81db2ea46ac8b1c81d310dc5d940e788661d0206ec557007d03662b0895481af157447740d1862a0fc41ee89550a5200640ac407f89f2325202ec423006201fc0cd81a300b9033621b865a817310a448d800f16b227dc2ab832f0482131c5fc40b588422db2059c0070431022e04580f8806f00dc0b540b1858a005a004c0b30011022e05c800880bf017c004403b80760022002c005011502b62b182a681271584153406f88f6097a016c7d104da) (ReplayFast.packedGroup 6 0x1ed438d81a305aa008200ec009002d006e2a885f700a21a7c487828901de312c072863f077a06242a2400980b20434004875500350026004810d00d5002600d8ac50522002403785d9003a164c03a8b670b7a01e4069807680f3007400d8ac5052201d45b385bd0b26002403785d907f210b403bc82f08a602ec504809080eb2b14114801b060e10041fd80cf01d1006e086806f003a0224562822900ea15fc2be829703b6063c452807706160c3c00d85d702be036c46b85f50c4e18ac31283fd02fa195c0e5815c80ef10041fd80db01d101d6086801d00de0224035c075112d00860ee8260801301bc00e810d004201ac004808880d7108c1838ab6804301dc086806f003a01ac00d802100f201fc044cc0d0b0a342203fc10d00ee01ac00d802100f20dbc60d407980762b14281836f1ad901ae00e8077035e01ac03c81cc80d7007403b807f035e0434143806a80ff06bc1498079912e303203bc06f0af615f43268d09060e0c9c045406f803a2bb40378075836a06bc0028749185200ac1dc861f1ad60a44562406f803a2bb4035864b0bfa3032035cac50eaa0a6a00ec01d051a043456287548043108c10e401d80460014172801d03f6082c5c38371183500760868021105e001401182c918f60b94456806f0896113c1bb80c11a1201ac27e801d085e000c0f68080803b04340108005004607ac211801c80df008c418810d004220bc229846518523344684812d09fa0a740c7866503521ebc22089010d0602ec21188e31afa007600e827700c901ae21b8122803f03f400f401380262bd201ac56500690186057805a804302642378021181a047a02ac00f0ac21e34219831500ee0d7c13b832700fe315a023c24d008d008623780210cde06ca023c37709fa2ea42008ae505de028c015403582a62dba00ec089181a15ac32a86a9015a043403785a118f60b8c0158c2d042206d4095856b184a0b0c0cc863b06860d3467383fe8023000c11a800b104220a400e84331446159c418804710460044321808900ba015422980350ece0ff4377810d19ce01844ab8339153a3102008c00b104210cc00e8a230021015611a800b104210cc2b3806b043e197c511806504ce20c413b808900ba303402a810d00de0b2463d82e30dc200ac49481b50cca0a74095406f815204d41fe4055843e002c410823510560154140406b862a034405a405590621ebc49489010dc229f41648485026a1bba01ac453006a1d9a023c00300162084219801d144620a441888250cbe01941338011043e02fc32187d100f603dc02387c30e361d7403c8bb513b62ee41f388c0808f002c41086430fa202fc4ac81a70cfe18f454a86d1015a209c0238929152e218407986c4808f01ec38c875b176a14c4208401f8efa1f040354011800620a44188011101a1f9400e861b0016208411a804700aa209c04782a9003d01562ae8230808f1f94414816904d220c4001882b02ca28d424280bb0f06106c3908074803f09a4052401d8122197c0058821000619ec08e87788007008c4188829001a10bc00187e504d2007c30d801d104e023c15480a4803f000c0118831001a197c00f8778800700342178023106208d432f803f105a1de40628003034620ac2cb8b1d007a011c06a403f8d4e15a432a40038ac6000c27b806e803f007c406803d885e1194216813316ca31d43aa400b87d2002c0118831087200fc3b680d701c602840068059101a00f407587c100261fe201ec4f50bb22d342a7803d030e1ba201fc00b0e160fa40058023087202843fc83e90016008c21c80a1007e221440680a70c3a1f44416822100aa209c2cf81a30e11029e406801f1061028648d80a68017008c00540978d3e296c0eb84ad060500fe1f48058806f045c503828080170fa400683e91062002c01b80a700b2025a01bc00b07d200dc065400b87d2016400583e9101a00fc006804d09fa037201fc03f1062004c3e080bb159d00fe00583e910622094321800d00b2013427e880d01ba02ec01f80370ff100fe22b80a107be00fc57087d7044a142c3e040a190962114567859f05b100fe56788f51669002e1f486b9016200fc006800b0ff100fe1f4803f046a209422b80a081631ae432f882508ae1aa458f8513014302ec13f4095905e025408d409f848628dc4fb8557041d00fe2b0800109ea00fa04dc8c509ea152c152409781fe2032010c46f0e2202dc010837a811f04fc10f82690472240c38685a90141022e0f98c0c810709b469f89f1164901de18a835f06c60ec45d38b6c80cf10dc13980c8808710cc61c806703ed00e601c8031016201dc021800e80b732541fe4057805219345e1808e8087027c03b40278206266a012c7550251001604d80170136022c0038109017a00940028485020a015c3258433004e1f044948d8702520fea013c023106220ac69e8b4f0cfe020c0bb85511229001601280bd0136031c0118831024a04240458007004e112c22881b108a611c452682f9000a20bc66282810f5e010c21b8115020e0b244b989330bb2045c2a88ac080870a043d789010176008c4188d3d169e010c2a881e6800b20c40028437012e08bc32c86a913b20404642805a818f255c0d881e28137022c10383770a06115461481af1a1e076c39640978136025c1ff408b817a031c225846f17c6))) (q (q (ReplayFast.packedGroup 5 0x1aa458c8820802304c400a801101710056417800b0012000c41980e700220442004c131004620c400480bf000a203456787c30eba101400a8009017e0d3a00ac0110046000c0028131003213f458b864d187a006c237801480370ddc22a80468033000c0118017002b1aa407340118062013c417400980062092003c0051a0d000e04a800b104200144068023106210bc00180f10d4e001c32a865904ce002413981e511fe003c38d87c3159e12140bc400f800a203411289ad0ae62cfc41140098006025407880088007003c061800f0022000c020842f163a119401987cb192202aa008c00f085e001458e8465085a01cc093840c801f025432f802310622a4400782670021003e54880950cbe008c418800f00231e843bc400f801e2a442178005101a0254011883104e620b400888230fca1f440418d3f10561c6438d89290f86319c5678453090a03b2008c00f16fe2a4404a865f004620c404f8778801f008c0028d428007025432f802300060202004c0030ff1001e217803e800b00240078007000a0042003c007012a002c410865f004620c4002803d0e161de2003c007000a01a43fc4007800e209c02c8009000e0054018882f198a025c4188005149e006400f882a8033001441440158012003c0118007000a067a003c059002a001c27c830f0032019c0628561162500662118015061e0ffc55b84f90f562eca00acc75002a33940904015802a303421180050012238c0228c9500be071418a8039098a008c038811d00aa170c01a401598ea00ec0904005800a164c00a84f500b200bc0874015800a0024662800f802e20ba002c0050092007404d8058800b003c00d8551009a007402c8009000a231400c8015124e07ac0428059001e006c002804d001200742a888c50032005449381eb006220bc0668259009213fc059854112a6058c22980210cc1005602c801d0092003c0268015006220bc2a880090ca6009405983fb1b0e209c3da87e510561fe43b98510804b0074024827700b2001400485510036231400c802b04b21d541ae85530c65006601480570c9613fc0c9401581f203d2007c009002e01440268049003a0164004882f017610cc2ab802300e220c407088c50032005401b800f0d8604bc229802480a3002402680230097005c025404d80b203c403e802300121194216803d118a338401285cd092e13fc17781bd0401012602c8229009210bc0898b1c8093018c4178059026208a4011804f0d5200142ab864d118a2c6404e84ff011a03ea00ec05901ce007402c8009007a013200ec01d00b200240118005009a1aa402484f50aaa19340298c0c8043) (ReplayFast.packedGroup 3 0x240018005101a008c00080171062030c032826703ca089441585e71ac223ca007c009001a002400880c3002a008c00180bb001d005621980c300220024002880d012600b400c8015144620c40f28ac51592016c6ac8c2907fe16cc0e8801d0f861c6c00d8828803b159c002880d15ba223424285d9037e078a00dc225115e1f9200ac0110866005400ccc3d14ea0c9c01388f0802b10cc5648061158a35641ff846f003206e401181bd00290066002871711c9003e418800503ca00b40c2800e8023008c139801109e2000c3548c3880230024021800c801300240088031026202e2004c00910450056417800b0006)) (q (ReplayFast.packedGroup 2 0x203406c8090800f190c0034009804600040018005101a1fa40058009000601b2005c00d000200240018005101a20c43f4810b034607945f9808709fa012a004c023000a203400080030fd200c4417800b104220c40028031105e01740008003000a203405d80130ff1001e0018023000e00060048829001e) (ReplayFast.packedGroup 0 0x91046001c3e8807b0002000c05d87f9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1821854 : (runProg 6 (evenMask 217) (s1821854,get4 s1821854 0) p1821854).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h45 h52 h58 h59 h61 h64 h91 h96 h100 h105 h122 h123 h125 h188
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
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u109 := (R (R (R Z4093 u32 32) u45 45) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1821854 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4056,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),(R (R Z2168 u105 105) u122 122),Z2843⟩,⟨(R Z496 u3 3),Z1455,Z2374,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z729 71),Z1710,(R u121 Z2529 121),Z3522⟩,⟨Z952,(R u6 Z1920 6),Z2736,Z3789⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z4091 u32 32) u96 96),(R u7 Z297 7),(R u7 Z297 7)⟩,(R u57 Z1223 57),(R u100 Z2251 100),(R (R Z2881 u52 52) u64 64)⟩,⟨Z570,Z1487,(R u109 Z2419 109),(R u124 Z3296 124)⟩,⟨(R u65 Z824 65),(R (R Z1768 u3 3) u36 36),(R Z2588 u122 122),Z3579⟩,⟨Z1004,(R u7 Z1965 7),Z2765,Z3839⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4122,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1295 u58 58),(R u109 Z2304 109),Z2911⟩,⟨(R Z627 u69 69),(R Z1529 u96 96),Z2464,Z3339⟩,⟨Z863,(R u100 Z1830 100),(R Z2642 u123 123),Z3645⟩,⟨(R u6 Z1063 6),(R u71 Z2004 71),Z2791,Z3882⟩⟩,⟨⟨⟨Z454,Z4149,Z454,Z454⟩,(R (R u27 Z1346 27) u59 59),Z2348,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z682,(R (R Z1582 u91 91) u96 96),Z2487,Z3425⟩,⟨(R Z897 u66 66),(R u100 Z1850 100),(R u124 (R u100 Z2687 100) 124),Z3722⟩,⟨(R u7 Z1116 7),(R u57 Z2072 57),Z2812,Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4061,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1170,Z2185,Z2847⟩,⟨(R (R Z521 u67 67) u91 91),Z1462,Z2388,Z3245⟩,⟨Z752,(R u100 Z1722 100),Z2541,Z3550⟩,⟨Z982,(R u6 Z1925 6),(R Z2747 u125 125),Z3816⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4096 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1249 121),(R u124 (R u100 Z2257 100) 124),Z2888⟩,⟨Z579,Z1499,(R u109 Z2424 109),(R Z3314 u96 96)⟩,⟨(R u65 Z832 65),(R u100 Z1775 100),(R Z2593 u122 122),Z3596⟩,⟨Z1034,(R u7 Z1976 7),Z2771,Z3861⟩⟩,⟨⟨⟨Z424,Z4127,Z424,Z424⟩,Z1307,(R (R u109 (R Z2323 u105 105) 109) u125 125),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z651 6),Z1534,Z2471,Z3375⟩,⟨Z875,(R u100 Z1836 100),Z2674,Z3689⟩,⟨(R u6 Z1076 6),Z2025,Z2796,Z3886⟩⟩,⟨⟨⟨Z466,Z4154,Z466,Z466⟩,(R u27 Z1377 27),(R u109 Z2358 109),(R (R Z3183 u58 58) u61 61)⟩,⟨(R u7 Z695 7),(R u1 Z1644 1),(R u57 Z2496 57),Z3445⟩,⟨(R u27 Z907 27),Z1879,(R u124 Z2691 124),Z3760⟩,⟨(R u7 Z1126 7),Z2117,Z2821,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4080,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1196,(R (R Z2195 u44 44) u59 59),Z2854⟩,⟨Z527,Z1471,Z2399,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z789 u72 72) u96 96),(R u100 Z1730 100),(R (R Z2563 u52 52) u58 58),Z3568⟩,⟨Z992,(R u70 Z1941 70),(R Z2752 u125 125),Z3827⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4101 u32 32) u96 96),(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1261 121),Z2262,Z2894⟩,⟨(R u109 Z610 109),Z1512,Z2435,Z3320⟩,⟨Z840,Z1784,Z2613,Z3613⟩,⟨Z1041,(R u71 Z1991 71),Z2782,Z3874⟩⟩,⟨⟨⟨Z433,Z4140,Z433,Z433⟩,(R Z1318 u122 122),(R (R u109 (R Z2328 u105 105) 109) u125 125),(R u124 Z3096 124)⟩,⟨(R u70 Z667 70),Z1549,Z2475,Z3382⟩,⟨Z882,(R u100 Z1840 100),(R u124 Z2678 124),Z3708⟩,⟨(R u70 Z1095 70),(R u100 Z2042 100),Z2802,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4160,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u124 Z1416 124),(R u109 Z2362 109),Z3200⟩,⟨(R u7 Z704 7),(R u65 Z1673 65),(R u57 Z2503 57),Z3488⟩,⟨Z928,(R u109 Z1886 109),Z2707,Z3776⟩,⟨(R u71 Z1139 71),(R (R Z2140 u44 44) u58 58),Z2834,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4085,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1214 u72 72) u96 96),(R (R Z2217 u105 105) u123 123),Z2858⟩,⟨Z561,(R Z1479 u125 125),(R u109 Z2411 109),(R u124 Z3291 124)⟩,⟨(R u1 Z795 1),(R Z1744 u66 66),Z2571,Z3574⟩,⟨Z1000,(R u70 Z1949 70),Z2758,Z3831⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4117,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1291 u58 58),(R u124 (R u100 Z2266 100) 124),Z2907⟩,⟨Z618,Z1517,(R Z2459 u64 64),Z3331⟩,⟨Z854,(R u100 Z1826 100),(R (R Z2619 u52 52) u59 59),Z3635⟩,⟨(R Z1051 u69 69),(R u71 Z1999 71),Z2786,Z3878⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4145,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u27 Z1333 27),Z2342,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u70 Z674 70),(R Z1558 u32 32),Z2483,Z3388⟩,⟨(R Z892 u66 66),(R u100 Z1846 100),(R u124 Z2682 124),Z3716⟩,⟨(R u70 Z1102 70),(R u100 Z2049 100),Z2806,Z4026⟩⟩,⟨⟨⟨(R u27 Z480 27),Z4167,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1428,Z2367,(R (R Z3209 u122 122) u125 125)⟩,⟨(R u71 Z721 71),(R u65 Z1685 65),(R u121 Z2522 121),Z3509⟩,⟨(R (R Z948 u67 67) u91 91),(R Z1901 u69 69),(R Z2726 u61 61),Z3783⟩,⟨(R u71 Z1148 71),Z2161,Z2838,(R (R Z4050 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4057,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),(R Z2169 u122 122),Z2844⟩,⟨Z501,Z1456,Z2381,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z730 71),(R (R Z1715 u2 2) u36 36),(R u121 Z2531 121),Z3524⟩,⟨(R Z973 u52 52),(R u6 Z1921 6),Z2738,Z3792⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z4092 u32 32) u96 96),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1225 57),(R u124 Z2252 124),(R (R Z2884 u52 52) u64 64)⟩,⟨Z575,Z1488,(R u109 Z2420 109),(R u124 Z3301 124)⟩,⟨(R u65 Z826 65),(R (R Z1769 u3 3) u36 36),(R Z2589 u122 122),Z3589⟩,⟨Z1022,(R u7 Z1967 7),Z2767,Z3840⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4124,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1297,(R u109 Z2306 109),(R u57 Z2926 57)⟩,⟨(R u6 Z638 6),(R Z1530 u96 96),Z2466,Z3341⟩,⟨(R Z868 u2 2),(R u100 Z1832 100),(R Z2644 u123 123),Z3651⟩,⟨(R u6 Z1067 6),Z2005,Z2792,Z3883⟩⟩,⟨⟨⟨Z457,Z4151,Z457,Z457⟩,(R (R u27 Z1347 27) u59 59),(R Z2351 u45 45),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z686,(R (R Z1583 u91 91) u96 96),Z2488,Z3437⟩,⟨Z898,(R u100 Z1851 100),(R u124 Z2688 124),Z3746⟩,⟨(R u7 Z1118 7),(R u57 Z2074 57),Z2813,Z4034⟩⟩⟩,⟨⟨⟨⟨Z141,Z4062,Z141,Z141⟩,(R (R Z1184 u8 8) u32 32),(R (R Z2191 u44 44) u59 59),Z2849⟩,⟨(R (R Z524 u67 67) u91 91),Z1465,Z2389,Z3246⟩,⟨(R (R Z760 u8 8) u32 32),Z1724,Z2547,Z3563⟩,⟨Z985,(R u70 Z1935 70),(R Z2748 u125 125),Z3817⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4097 u32 32) u96 96),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1251 121),(R u124 Z2259 124),Z2889⟩,⟨Z580,Z1500,Z2425,Z3317⟩,⟨(R u65 Z834 65),(R u100 Z1777 100),Z2594,Z3598⟩,⟨Z1035,(R u7 Z1977 7),Z2776,Z3866⟩⟩,⟨⟨⟨Z425,Z4128,Z425,Z425⟩,Z1309,(R (R u109 (R Z2325 u105 105) 109) u125 125),(R u121 Z2943 121)⟩,⟨(R u6 Z653 6),(R u27 Z1545 27),Z2472,Z3376⟩,⟨Z876,(R u100 Z1837 100),(R u124 Z2675 124),Z3690⟩,⟨(R u70 Z1089 70),(R (R Z2033 u8 8) u36 36),Z2797,Z4015⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4156,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u27 Z1378 27),(R u109 Z2359 109),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u7 Z697 7),(R u1 Z1647 1),(R u57 Z2497 57),Z3446⟩,⟨(R u27 Z913 27),(R u109 Z1880 109),(R u124 (R u100 Z2693 100) 124),Z3762⟩,⟨(R u7 Z1127 7),Z2122,Z2823,Z4040⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4082,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1202,(R Z2196 u59 59),Z2855⟩,⟨Z528,(R Z1476 u125 125),Z2401,(R (R Z3259 u123 123) u125 125)⟩,⟨(R (R Z790 u72 72) u96 96),(R u100 Z1731 100),(R (R Z2565 u52 52) u58 58),Z3569⟩,⟨Z994,(R u70 Z1944 70),Z2753,Z3828⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4113,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1263 u91 91),(R u124 (R u100 Z2263 100) 124),Z2896⟩,⟨Z612,Z1513,Z2437,Z3321⟩,⟨Z845,Z1786,(R (R Z2615 u52 52) u59 59),Z3620⟩,⟨Z1043,(R u71 Z1993 71),Z2783,Z3875⟩⟩,⟨⟨⟨Z434,Z4141,Z434,Z434⟩,(R Z1319 u122 122),Z2329,(R u124 Z3097 124)⟩,⟨(R u70 Z668 70),Z1550,Z2477,Z3384⟩,⟨Z884,(R u100 Z1841 100),(R u100 Z2679 100),Z3710⟩,⟨(R u70 Z1097 70),(R u100 Z2043 100),Z2803,Z4022⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4161,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u124 Z1417 124),(R u109 Z2363 109),(R (R Z3205 u122 122) u125 125)⟩,⟨(R u7 Z706 7),(R u65 Z1676 65),(R u57 Z2505 57),Z3491⟩,⟨Z931,(R u109 Z1889 109),Z2713,Z3778⟩,⟨(R u71 Z1142 71),(R (R Z2141 u44 44) u58 58),Z2835,Z4046⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4086,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1215 u72 72) u96 96),(R (R Z2219 u105 105) u123 123),Z2859⟩,⟨Z563,(R Z1480 u125 125),(R u109 Z2412 109),Z3292⟩,⟨(R u1 Z798 1),Z1746,Z2579,Z3575⟩,⟨Z1001,(R u70 Z1950 70),Z2760,Z3833⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4118,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1292 u58 58),(R u100 Z2267 100),Z2908⟩,⟨(R u109 Z619 109),Z1525,(R (R Z2460 u44 44) u64 64),Z3333⟩,⟨Z856,(R u100 Z1827 100),(R Z2620 u59 59),Z3641⟩,⟨(R Z1053 u69 69),(R u71 Z2000 71),Z2787,Z3879⟩⟩,⟨⟨⟨Z448,Z4146,Z448,Z448⟩,(R u27 Z1336 27),Z2343,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u70 Z676 70),Z1575,Z2484,Z3390⟩,⟨(R Z894 u66 66),(R u100 Z1847 100),(R u100 Z2683 100),Z3718⟩,⟨(R u70 Z1103 70),(R u100 Z2054 100),Z2807,Z4027⟩⟩,⟨⟨(R u27 Z484 27),(R Z1450 u61 61),Z2368,Z3211⟩,⟨(R u71 Z723 71),(R Z1687 u105 105),(R u121 Z2523 121),Z3512⟩,⟨(R (R Z949 u67 67) u91 91),(R u6 Z1912 6),Z2727,Z3784⟩,⟨(R u71 Z1150 71),(R (R Z2164 u105 105) u122 122),Z2839,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4058,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,Z2170,Z2845⟩,⟨Z504,Z1457,Z2382,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u71 Z732 71),(R (R Z1716 u2 2) u36 36),(R u121 Z2532 121),Z3545⟩,⟨(R Z975 u52 52),(R u6 Z1923 6),Z2739,Z3803⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4094 u32 32) u96 96),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 (R u27 Z1229 27) 57),Z2253,Z2886⟩,⟨Z577,Z1490,(R u109 Z2421 109),(R u124 Z3302 124)⟩,⟨(R u65 Z828 65),(R u100 Z1773 100),(R Z2591 u122 122),Z3591⟩,⟨(R Z1027 u5 5),(R u7 Z1968 7),Z2768,Z3841⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4125,(R Z417 u105 105),(R Z417 u105 105)⟩,Z1298,(R u109 Z2311 109),(R u57 Z2927 57)⟩,⟨(R u6 Z642 6),(R Z1531 u96 96),Z2467,Z3372⟩,⟨Z872,(R u100 Z1833 100),(R Z2645 u123 123),Z3661⟩,⟨(R u6 Z1071 6),Z2011,Z2793,Z3884⟩⟩,⟨⟨⟨Z460,Z4152,Z460,Z460⟩,(R (R u27 Z1348 27) u59 59),(R u109 Z2356 109),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u7 Z688 7),(R (R Z1585 u91 91) u96 96),(R u57 Z2490 57),Z3441⟩,⟨Z902,Z1852,(R u100 Z2689 100),Z3756⟩,⟨(R u7 Z1120 7),(R u57 Z2078 57),Z2815,(R (R Z4035 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),(R (R Z4077 u32 32) u96 96),(R u100 Z187 100),(R u100 Z187 100)⟩,(R (R Z1187 u8 8) u32 32),(R (R Z2193 u44 44) u59 59),Z2850⟩,⟨(R (R Z525 u67 67) u91 91),Z1466,Z2390,Z3247⟩,⟨Z778,Z1725,Z2548,Z3564⟩,⟨Z989,(R u70 Z1938 70),(R Z2750 u125 125),Z3823⟩⟩,⟨⟨⟨Z368,(R (R Z4098 u32 32) u96 96),Z368,Z368⟩,(R u121 Z1252 121),(R u100 Z2260 100),Z2890⟩,⟨Z586,(R Z1502 u32 32),Z2427,Z3318⟩,⟨(R u65 Z835 65),(R u100 Z1778 100),Z2606,Z3603⟩,⟨Z1037,(R u7 Z1978 7),Z2780,Z3868⟩⟩,⟨⟨⟨Z428,Z4130,Z428,Z428⟩,Z1312,(R (R u109 Z2326 109) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u70 Z661 70),(R u27 Z1546 27),Z2473,Z3378⟩,⟨Z878,(R u100 Z1838 100),(R u100 Z2676 100),Z3696⟩,⟨(R u70 Z1091 70),(R (R Z2034 u8 8) u36 36),Z2800,Z4016⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4157,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u27 Z1383 27),(R u109 Z2360 109),Z3198⟩,⟨(R u7 Z701 7),(R u1 Z1656 1),(R u57 Z2499 57),Z3469⟩,⟨(R u27 Z916 27),(R u109 Z1883 109),Z2700,Z3763⟩,⟨(R u7 Z1129 7),Z2126,Z2824,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4083,(R u70 Z277 70),(R u70 Z277 70)⟩,(R (R Z1210 u72 72) u96 96),Z2201,Z2856⟩,⟨(R Z551 u44 44),(R Z1477 u125 125),(R u109 Z2409 109),(R (R Z3260 u123 123) u125 125)⟩,⟨(R (R Z791 u72 72) u96 96),(R u100 Z1733 100),(R (R Z2567 u52 52) u58 58),Z3570⟩,⟨Z998,(R u70 Z1946 70),Z2754,Z3829⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4115,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1269,(R u100 Z2264 100),Z2903⟩,⟨(R u109 Z613 109),Z1514,(R (R Z2456 u44 44) u64 64),Z3327⟩,⟨Z847,Z1789,(R (R Z2616 u52 52) u59 59),Z3632⟩,⟨Z1045,(R u71 Z1994 71),Z2784,Z3876⟩⟩,⟨⟨⟨Z437,Z4142,Z437,Z437⟩,(R Z1320 u122 122),Z2340,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨(R u70 Z670 70),(R u27 Z1552 27),Z2481,Z3385⟩,⟨Z886,(R u100 Z1842 100),Z2680,Z3712⟩,⟨(R u70 Z1099 70),Z2045,Z2804,Z4024⟩⟩,⟨⟨⟨Z474,Z4163,Z474,Z474⟩,(R u124 Z1421 124),(R u109 Z2365 109),(R (R Z3206 u122 122) u125 125)⟩,⟨(R u71 Z714 71),(R u65 Z1679 65),(R u121 Z2516 121),Z3495⟩,⟨Z937,(R u109 Z1892 109),(R Z2721 u61 61),Z3780⟩,⟨(R u71 Z1144 71),(R (R Z2143 u44 44) u58 58),Z2836,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u7 Z295 7),Z4088,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1216,(R (R Z2220 u105 105) u123 123),Z2863⟩,⟨Z565,Z1481,Z2416,Z3293⟩,⟨(R u1 Z811 1),Z1760,Z2583,Z3577⟩,⟨Z1002,(R u70 Z1951 70),Z2761,Z3835⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4119,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1293 u58 58),(R u124 Z2268 124),Z2909⟩,⟨(R u109 Z622 109),Z1526,(R (R Z2461 u44 44) u64 64),Z3335⟩,⟨Z858,(R u100 Z1828 100),Z2639,Z3642⟩,⟨(R Z1056 u69 69),(R u71 Z2002 71),Z2788,Z3880⟩⟩,⟨⟨⟨Z450,Z4147,Z450,Z450⟩,(R (R u27 Z1344 27) u59 59),Z2345,(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u70 Z677 70),Z1576,Z2485,Z3410⟩,⟨(R Z895 u66 66),(R u100 Z1848 100),(R u124 Z2684 124),Z3719⟩,⟨Z1105,(R Z2061 u72 72),Z2808,Z4028⟩⟩,⟨⟨(R u27 Z490 27),(R Z1451 u61 61),Z2371,Z3231⟩,⟨(R u71 Z726 71),Z1693,(R u121 Z2525 121),Z3515⟩,⟨(R (R Z950 u67 67) u91 91),(R u6 Z1915 6),Z2729,Z3786⟩,⟨(R u71 Z1152 71),(R (R Z2166 u105 105) u122 122),Z2840,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4059,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,Z2181,Z2846⟩,⟨Z513,Z1460,Z2387,(R (R Z3237 u59 59) u61 61)⟩,⟨Z735,(R u100 Z1721 100),Z2537,Z3546⟩,⟨Z979,(R u6 Z1924 6),Z2745,Z3806⟩⟩,⟨⟨⟨(R u71 Z312 71),(R (R Z4095 u32 32) u96 96),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u27 Z1232 27) 57),(R u124 Z2255 124),Z2887⟩,⟨Z578,Z1491,(R u109 Z2422 109),(R u124 Z3307 124)⟩,⟨(R u65 Z830 65),(R u100 Z1774 100),(R Z2592 u122 122),Z3593⟩,⟨Z1032,(R u7 Z1971 7),Z2770,Z3854⟩⟩,⟨⟨⟨Z421,Z4126,Z421,Z421⟩,Z1306,(R u109 Z2317 109),(R u57 Z2928 57)⟩,⟨(R u6 Z650 6),(R Z1533 u96 96),Z2469,Z3373⟩,⟨Z873,(R u100 Z1834 100),(R Z2646 u123 123),Z3663⟩,⟨(R u6 Z1074 6),Z2019,Z2794,Z3885⟩⟩,⟨⟨⟨Z463,Z4153,Z463,Z463⟩,Z1375,(R u109 Z2357 109),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u7 Z694 7),(R Z1586 u91 91),(R u57 Z2493 57),Z3443⟩,⟨Z905,(R (R Z1874 u5 5) u45 45),(R u124 (R u100 Z2690 100) 124),Z3759⟩,⟨(R u7 Z1124 7),(R u57 Z2080 57),Z2817,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4079,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1193,(R (R Z2194 u44 44) u59 59),Z2853⟩,⟨(R (R Z526 u67 67) u91 91),Z1468,Z2392,Z3257⟩,⟨(R (R Z786 u72 72) u96 96),Z1727,(R (R Z2562 u52 52) u58 58),Z3566⟩,⟨Z991,(R u70 Z1940 70),(R Z2751 u125 125),Z3826⟩⟩,⟨⟨⟨(R u1 Z373 1),(R (R Z4100 u32 32) u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1260 121),(R u124 Z2261 124),Z2893⟩,⟨(R (R Z602 u5 5) u45 45),(R Z1505 u32 32),Z2433,Z3319⟩,⟨(R u65 Z837 65),(R u100 Z1780 100),Z2610,Z3610⟩,⟨Z1039,(R u71 Z1988 71),Z2781,Z3873⟩⟩,⟨⟨⟨Z431,Z4131,Z431,Z431⟩,(R Z1317 u122 122),(R (R u109 (R Z2327 u105 105) 109) u125 125),(R u124 Z3095 124)⟩,⟨(R u70 Z664 70),(R u27 Z1547 27),Z2474,Z3380⟩,⟨Z880,(R u100 Z1839 100),Z2677,Z3707⟩,⟨(R u70 Z1093 70),Z2040,Z2801,Z4018⟩⟩,⟨⟨⟨(R Z471 u66 66),Z4158,(R Z471 u66 66),(R Z471 u66 66)⟩,Z1389,(R u109 Z2361 109),Z3199⟩,⟨(R u7 Z703 7),(R u65 Z1670 65),(R u57 Z2502 57),Z3470⟩,⟨Z925,Z1884,Z2704,Z3775⟩,⟨(R u7 Z1130 7),(R (R Z2138 u44 44) u58 58),Z2833,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4084,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1213 u72 72) u96 96),Z2214,Z2857⟩,⟨Z556,(R Z1478 u125 125),(R u109 Z2410 109),(R (R Z3263 u123 123) u125 125)⟩,⟨Z792,Z1736,Z2570,Z3572⟩,⟨Z999,(R u70 Z1947 70),Z2755,Z3830⟩⟩,⟨⟨⟨Z391,Z4116,Z391,Z391⟩,Z1277,(R u124 Z2265 124),Z2906⟩,⟨(R u109 Z616 109),Z1516,(R (R Z2458 u44 44) u64 64),Z3328⟩,⟨Z849,(R Z1798 u67 67),(R (R Z2618 u52 52) u59 59),Z3633⟩,⟨Z1048,(R u71 Z1997 71),Z2785,Z3877⟩⟩,⟨⟨⟨Z440,Z4143,Z440,Z440⟩,(R Z1321 u122 122),Z2341,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u70 Z673 70),(R u27 Z1553 27),Z2482,Z3386⟩,⟨Z889,(R u100 Z1843 100),(R u124 (R u100 Z2681 100) 124),Z3713⟩,⟨(R u70 Z1100 70),(R u100 Z2048 100),Z2805,Z4025⟩⟩,⟨⟨⟨(R u27 Z477 27),Z4164,(R u27 Z477 27),(R u27 Z477 27)⟩,(R (R Z1422 u91 91) u96 96),Z2366,(R (R Z3207 u122 122) u125 125)⟩,⟨(R u71 Z720 71),(R u65 Z1682 65),(R u121 Z2519 121),Z3508⟩,⟨(R (R Z945 u67 67) u91 91),(R u109 Z1895 109),(R Z2722 u61 61),Z3782⟩,⟨(R u71 Z1146 71),Z2158,Z2837,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u7 Z296 7),Z4089,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 (R u27 Z1220 27) 57),(R (R Z2222 u105 105) u123 123),(R (R Z2880 u52 52) u64 64)⟩,⟨Z567,Z1486,Z2418,(R u124 Z3295 124)⟩,⟨(R u65 Z821 65),Z1763,Z2586,Z3578⟩,⟨Z1003,Z1952,Z2764,Z3837⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4121,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1294 u58 58),(R u124 (R u100 Z2269 100) 124),Z2910⟩,⟨(R u109 Z625 109),(R Z1528 u96 96),Z2462,Z3337⟩,⟨Z860,(R u100 Z1829 100),(R Z2641 u123 123),Z3644⟩,⟨Z1057,(R u71 Z2003 71),Z2790,Z3881⟩⟩,⟨⟨⟨Z451,Z4148,Z451,Z451⟩,(R (R u27 Z1345 27) u59 59),Z2346,Z3158⟩,⟨(R u70 Z679 70),(R (R Z1581 u91 91) u96 96),Z2486,Z3415⟩,⟨(R Z896 u66 66),(R u100 Z1849 100),(R u100 Z2685 100),Z3721⟩,⟨Z1110,(R u57 Z2067 57),Z2811,Z4030⟩⟩,⟨⟨(R u27 Z493 27),(R Z1453 u61 61),Z2372,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u71 Z727 71),Z1701,(R u121 Z2528 121),Z3519⟩,⟨Z951,(R u6 Z1918 6),Z2730,Z3787⟩,⟨(R u71 Z1153 71),(R (R Z2167 u105 105) u122 122),Z2841,Z4055⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1821854 ok1821854)
