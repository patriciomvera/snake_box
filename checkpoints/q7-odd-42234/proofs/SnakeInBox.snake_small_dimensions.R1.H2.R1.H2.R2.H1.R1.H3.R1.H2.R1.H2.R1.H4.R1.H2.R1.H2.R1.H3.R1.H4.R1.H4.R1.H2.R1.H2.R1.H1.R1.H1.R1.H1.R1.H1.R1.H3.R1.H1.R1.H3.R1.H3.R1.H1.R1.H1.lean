import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (lf 548883) (lf 1482805) (lf 188022327394326) (lf 3227943)) (node (lf 963857191877664914) (lf 4094074925) (lf 23623090208) (lf 3424613)) (node (lf 14966595743) (lf 11953940561512800755778) (lf 1639378441399271468) (lf 136350717116456)) (node (lf 1384489) (lf 7315497029) (lf 69827243663455) (lf 139654620758136))) (node (node (lf 1679517) (lf 12819161239) (lf 977398781112287384) (lf 3359035)) (node (lf 1269787) (lf 1135011022429847708) (lf 130307766132933) (lf 3424627)) (node (lf 10805821592) (lf 56630687883331) (lf 17114718415) (lf 117660227125306)) (node (lf 1342097980676988962) (lf 5302214727) (lf 17249059064) (lf 1342097980676988962))) (node (node (lf 10403094675) (lf 12416622761) (lf 1135028616763703500) (lf 3162443)) (node (lf 981886983818403986) (lf 17114325151) (lf 130857454854342) (lf 3416479)) (node (lf 29140078370853) (lf 44535120453701) (lf 141303956185273) (lf 125358553464916)) (node (lf 11611234469) (lf 8781650092566125297862) (lf 3547567) (lf 11611234469))) (node (node (lf 117108525703317) (lf 94905178124558541550665754) (lf 52232909938719) (lf 3424599)) (node (lf 14832345237) (lf 6644392003) (lf 1117020816129425576) (lf 119856968712216)) (node (lf 1026919682631049378) (lf 8560262142083443753096) (lf 2072701) (lf 136354072559706)) (node (lf 16040468655) (lf 1794243) (lf 3178773) (lf 16040468655)))) (node (node (node (lf 1597603) (lf 11363464596172608782372) (lf 14967038103) (lf 3424553)) (node (lf 10330428900450345598996) (lf 8389107741) (lf 6778806339) (lf 3359079)) (node (lf 12819095703) (lf 125908377182403) (lf 16980484301) (lf 109963242962996)) (node (lf 92919941079177) (lf 15906480331) (lf 1720444884832075838) (lf 92919941079177))) (node (node (lf 148439304618014) (lf 104465954029718) (lf 1558312547588464666) (lf 3440961)) (node (lf 10404224882845128286226) (lf 4228341791) (lf 129757943210180) (lf 3375481)) (node (lf 2885984291) (lf 113812943986883) (lf 1144045712428351662) (lf 1523770)) (node (lf 102816082649251) (lf 7449731143) (lf 3195139) (lf 102816082649251))) (node (node (lf 1269907) (lf 16711622825) (lf 1135028616360984732) (lf 3342667)) (node (lf 1946378261) (lf 4228325409) (lf 130857387475110) (lf 3359103)) (node (lf 10773132750418941878306) (lf 128106595147973) (lf 140754200363192) (lf 138552693194836)) (node (lf 12685025453) (lf 1513254010252525640) (lf 3326217) (lf 12685025453))) (node (node (lf 954862087250813074) (lf 104466222637210) (lf 140202699612375) (lf 3391835)) (node (lf 2214846491) (lf 1614019) (lf 16040960203) (lf 136349643374616)) (node (lf 56628003266595) (lf 13893214411) (lf 1711436586065690684) (lf 1867876)) (node (lf 12819226791) (lf 22817710148) (lf 3211543) (lf 12819226791)))) (node (node (node (lf 145138219417609) (lf 11363464596172608667668) (lf 136903762043081) (lf 3244331)) (node (lf 119307280507017) (lf 139100906021045) (lf 13060754226330580041762) (lf 3506535)) (node (lf 1318945) (lf 125908377247941) (lf 1135037413527748780) (lf 125356405981236)) (node (lf 128105521160357) (lf 14832738501) (lf 141304358887615) (lf 128105521160357))) (node (node (lf 13825851550) (lf 3825639449) (lf 121510733373595) (lf 3490115)) (node (lf 102814874558611) (lf 69823216705583) (lf 1892455) (lf 3473785)) (node (lf 87650737709102135901454371) (lf 127008023060679) (lf 203417839222834) (lf 116561655005256)) (node (lf 837765199746654370) (lf 14966989007) (lf 3285391) (lf 837765199746654370))) (node (node (lf 46732801155093) (lf 136901614280857) (lf 8523604059) (lf 3375445)) (node (lf 10805813403) (lf 1441185969377509408) (lf 136904835915977) (lf 3506559)) (node (lf 125905692565667) (lf 128107668906181) (lf 1153058409375531192) (lf 126458199326806)) (node (lf 15906349229) (lf 14027423944) (lf 3260685) (lf 15906349229))) (node (node (lf 1252017190694215698) (lf 1548349) (lf 140202699579551) (lf 3375457)) (node (lf 4228112411) (lf 1613893) (lf 15973843146) (lf 102265856147496)) (node (lf 11745435815) (lf 14698537163) (lf 141304224653501) (lf 1884262)) (node (lf 3288719401) (lf 14564368533) (lf 3522841) (lf 3288719401)))) (node (node (node (lf 13423018121) (lf 101167217803412) (lf 119311307448473) (lf 3424565)) (node (lf 7969822190145161576596) (lf 139100905971869) (lf 1603340847750594628) (lf 3342703)) (node (lf 2214830105) (lf 1026937276964839618) (lf 1648378493358686254) (lf 138550545711156)) (node (lf 8560118005452542083208) (lf 5436465227) (lf 140754602934462) (lf 8560118005452542083208))) (node (node (lf 3422724115) (lf 66524279119897) (lf 139103053766861) (lf 3211591)) (node (lf 120409073901723) (lf 17114325179) (lf 1612349146651181094) (lf 3219847)) (node (lf 93469629776035) (lf 963883583378350274) (lf 25233924152) (lf 138551887888456)) (node (lf 7315267629) (lf 16040714443) (lf 3416479) (lf 7315267629))) (node (node (lf 99516071190675) (lf 33539064487963) (lf 6376054815) (lf 3490133)) (node (lf 10805813397) (lf 5033730115) (lf 136904835899561) (lf 102264782405656)) (node (lf 125906229469349) (lf 7969930299079227113608) (lf 8523833435) (lf 139652339056726)) (node (lf 7449468967) (lf 1745043) (lf 3211535) (lf 7449468967))) (node (node (lf 14429659287) (lf 33539064504349) (lf 1144036915530023070) (lf 3514795)) (node (lf 6375858207) (lf 46734412161093) (lf 1941613) (lf 119858042454056)) (node (lf 127005338427555) (lf 5167996997) (lf 140754468831420) (lf 2031736)) (node (lf 3557187619) (lf 990910679573102740) (lf 3277083) (lf 3557187619))))) (node (node (node (node (lf 141841429446674) (lf 33538661834773) (lf 14967054551) (lf 3309863)) (node (lf 1253401) (lf 4094074909) (lf 193520355377184) (lf 3457381)) (node (lf 10671579287) (lf 112713432342723) (lf 16980484325) (lf 138549740404776)) (node (lf 10920724719606218145828) (lf 14027432139) (lf 69827243532351) (lf 139654889193596))) (node (node (lf 1679533) (lf 12752191654) (lf 1117012018962530456) (lf 3391803)) (node (lf 50031738724379) (lf 1135011022027194524) (lf 130307766132901) (lf 3506547)) (node (lf 10805805208) (lf 56630687948871) (lf 17114718383) (lf 119859250413626)) (node (lf 102815948431523) (lf 6375989323) (lf 17249042680) (lf 102815948431523))) (node (node (lf 1220755) (lf 12416622745) (lf 995415378645057692) (lf 3195211)) (node (lf 981886983952621714) (lf 1144019321196232862) (lf 130857454854310) (lf 3441021)) (node (lf 55528357437477) (lf 1477220814650114056) (lf 141303956054201) (lf 126458065109076)) (node (lf 12684992683) (lf 1712209) (lf 3383707) (lf 12684992683))) (node (node (lf 117110136316053) (lf 94905178124557991190806554) (lf 69825364451359) (lf 3473751)) (node (lf 14832607389) (lf 11880144576919061954627) (lf 1049465172316979368) (lf 125354526933016)) (node (lf 1026919682631073957) (lf 1663051) (lf 208915598884972) (lf 138553095848026)) (node (lf 11745452199) (lf 1794195) (lf 3195157) (lf 11745452199)))) (node (node (node (lf 13020446866) (lf 11363464596172608782356) (lf 122609976533143) (lf 3457321)) (node (lf 10330428900450345598984) (lf 68723570810909) (lf 6778806307) (lf 3408231)) (node (lf 14966579351) (lf 117111747322053) (lf 16980484269) (lf 116560312827956)) (node (lf 128104447402149) (lf 14027432133) (lf 1720444884831944766) (lf 128104447402149))) (node (node (lf 1433759) (lf 12752044182) (lf 1558312547386998810) (lf 3522881)) (node (lf 10404368998033204142098) (lf 8523341883) (lf 129757943210148) (lf 3408249)) (node (lf 6644080675) (lf 127007083520195) (lf 1007715) (lf 136351925076026)) (node (lf 11745452195) (lf 7449862223) (lf 3219847) (lf 11745452195))) (node (node (lf 1220629) (lf 16711622809) (lf 1826911) (lf 3178833)) (node (lf 2214830101) (lf 4094107681) (lf 136904835916005) (lf 3383707)) (node (lf 99517145063587) (lf 119310502125705) (lf 140754200232120) (lf 139652204838996)) (node (lf 15906250925) (lf 114912858317001) (lf 3178765) (lf 15906250925))) (node (node (lf 954862087519248530) (lf 855787295844155546) (lf 140202699612367) (lf 3440987)) (node (lf 2214846487) (lf 13624729795) (lf 16040960171) (lf 138548666662936)) (node (lf 1324083581899038754) (lf 13758980291) (lf 1711436586065690684) (lf 136354743648356)) (node (lf 16040452263) (lf 22817710100) (lf 3227927) (lf 16040452263)))) (node (node (node (lf 145140366901257) (lf 103916265447589) (lf 119311441666201) (lf 3260715)) (node (lf 119307280490633) (lf 139100906021037) (lf 1876069) (lf 3309933)) (node (lf 2214846489) (lf 954875284611965122) (lf 1957999) (lf 126455917625396)) (node (lf 128104447385737) (lf 15906480325) (lf 141304358756543) (lf 128104447385737))) (node (node (lf 1204243) (lf 8120639541) (lf 14698504347) (lf 3178821)) (node (lf 120409073885339) (lf 69823216705567) (lf 61029808365639) (lf 3506553)) (node (lf 11208532131) (lf 127007486173379) (lf 2039929) (lf 117661166649416)) (node (lf 1417261) (lf 16040730831) (lf 3293443) (lf 1417261))) (node (node (lf 46732801187861) (lf 136901614182553) (lf 6376087583) (lf 3391829)) (node (lf 10537361557) (lf 1441184869865881632) (lf 136904835915945) (lf 3539327)) (node (lf 125906229436579) (lf 119310502109321) (lf 8523849851) (lf 1753174)) (node (lf 1433647) (lf 1761493) (lf 3293453) (lf 1433647))) (node (node (lf 1252047977422446610) (lf 4094124085) (lf 1144036915530088654) (lf 3408225)) (node (lf 6375596059) (lf 46734143692867) (lf 15973843114) (lf 109962437656616)) (node (lf 127005338443943) (lf 14698504387) (lf 141304224522429) (lf 136354877866086)) (node (lf 3288703017) (lf 14832804037) (lf 3162395) (lf 3288703017)))) (node (node (node (lf 13423149193) (lf 103366241058964) (lf 136903762026649) (lf 3473717)) (node (lf 7969822186296669536392) (lf 851282596235411612) (lf 1603340847750594596) (lf 3482023)) (node (lf 270365) (lf 1630279) (lf 17114718439) (lf 139650057355316)) (node (lf 8560118009301034123400) (lf 5436465223) (lf 140203706269886) (lf 8560118009301034123400))) (node (node (lf 1812127763) (lf 3825541145) (lf 139103053766813) (lf 3227975)) (node (lf 120409073868947) (lf 140200551866543) (lf 1612345298024710182) (lf 3277179)) (node (lf 1351717) (lf 1035941177416278210) (lf 25233924152) (lf 139651399532616)) (node (lf 4094009381) (lf 14966972615) (lf 3449251) (lf 4094009381))) (node (node (lf 99516339626131) (lf 34638576115739) (lf 8523604047) (lf 3539285)) (node (lf 12684894365) (lf 6644342851) (lf 128108474212521) (lf 109961363914776)) (node (lf 125906229502117) (lf 8560226109437932765320) (lf 8523833403) (lf 125358956118106)) (node (lf 7449600047) (lf 1794263) (lf 3244303) (lf 7449600047))) (node (node (lf 10671546515) (lf 68723570860085) (lf 1144036915261587614) (lf 3309923)) (node (lf 86441664369572614550798358) (lf 55530505183301) (lf 68726792429645) (lf 125355600674856)) (node (lf 15503515811) (lf 7315497035) (lf 140754468700348) (lf 2064508)) (node (lf 3557187603) (lf 1761367) (lf 3408159) (lf 3557187603))))) (node (node (node (node (lf 1335443) (lf 29140480991253) (lf 14564384967) (lf 3375401)) (node (lf 18143619768341) (lf 8389107765) (lf 23622975520) (lf 3506533)) (node (lf 12819095707) (lf 125907571876035) (lf 15906676941) (lf 139649252048936)) (node (lf 10920724715757726105608) (lf 13758980293) (lf 69826438225983) (lf 10920724715757726105608))) (node (node (lf 13691617436) (lf 12752191638) (lf 1794139) (lf 3350935)) (node (lf 50031738740763) (lf 1564735) (lf 128108474179749) (lf 3539315)) (node (lf 1335331) (lf 12027664488512367419458) (lf 140203773452495) (lf 125356808634426)) (node (lf 11611234467) (lf 7449731147) (lf 3162371) (lf 11611234467))) (node (node (lf 10403111059) (lf 16711622837) (lf 1135028616763703452) (lf 3244363)) (node (lf 1286173) (lf 4228358201) (lf 127558852591782) (lf 3506557)) (node (lf 55528894308389) (lf 1477224663142137864) (lf 136904835801273) (lf 1736788)) (node (lf 15906218155) (lf 5436465225) (lf 3211529) (lf 15906218155))) (node (node (lf 117110136348821) (lf 105016045559979) (lf 69825364418639) (lf 3490135)) (node (lf 8117414157133615939732) (lf 13356277955) (lf 1117020816129196200) (lf 126454038577176)) (node (lf 1368103) (lf 1486230763086635074) (lf 1711436586065690684) (lf 139652607492186)) (node (lf 12819226795) (lf 981902380739608722) (lf 3227925) (lf 12819226795)))) (node (node (node (lf 1122313) (lf 11363446580124630417428) (lf 999917878962077846) (lf 3522857)) (node (lf 10330428900450345582600) (lf 103916399665325) (lf 6913024067) (lf 3424615)) (node (lf 14966841503) (lf 125907840344261) (lf 139104127590605) (lf 117659824472116)) (node (lf 128105521160359) (lf 14832771277) (lf 1720444884026638398) (lf 128105521160359))) (node (node (lf 1695903) (lf 1515577) (lf 12765696389844702937114) (lf 3547567)) (node (lf 102815008792731) (lf 8523341871) (lf 127558718357668) (lf 3424633)) (node (lf 3422871587) (lf 118211393167559) (lf 1007667) (lf 138550948364346)) (node (lf 12550791339) (lf 14027448523) (lf 3227907) (lf 12550791339))) (node (node (lf 29138736029715) (lf 101716973658265) (lf 6376087639) (lf 3211601)) (node (lf 4093911069) (lf 1441185969646010416) (lf 128108608659657) (lf 3408255)) (node (lf 125905424130211) (lf 128106595147913) (lf 136904768684216) (lf 119861129461846)) (node (lf 12684992677) (lf 14027440332) (lf 3195149) (lf 12684992677))) (node (node (lf 1237015) (lf 103366643761306) (lf 140202699612319) (lf 3490139)) (node (lf 4228128799) (lf 1630403) (lf 15906463915) (lf 139648178307096)) (node (lf 11342766243) (lf 14698520779) (lf 208915598770236) (lf 138553766936676)) (node (lf 16040583343) (lf 186922681532436) (lf 3277079) (lf 16040583343)))) (node (node (node (lf 110512261243017) (lf 103366442524836) (lf 136903762043033) (lf 3375413)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 59930162520133) (lf 3342701)) (node (lf 2214846489) (lf 1026932878649893058) (lf 69826438291535) (lf 1474612)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 140754603065566) (lf 6789194545579406164104))) (node (node (lf 1543675923) (lf 31339638497305) (lf 999920078253801626) (lf 3342661)) (node (lf 102815008776339) (lf 12819325103) (lf 61029808136231) (lf 3539321)) (node (lf 11476967587) (lf 127008023044291) (lf 3080313) (lf 119860189937736)) (node (lf 7315234859) (lf 13893198023) (lf 3326211) (lf 7315234859))) (node (node (lf 10182836931263069331474) (lf 1116994424494424216) (lf 6376054863) (lf 3424597)) (node (lf 12684861595) (lf 1597507) (lf 128108608430249) (lf 92369177608216)) (node (lf 99517413531813) (lf 119311039013001) (lf 8389615707) (lf 136353804124246)) (node (lf 7449468971) (lf 1794261) (lf 3326221) (lf 7449468971))) (node (node (lf 10268893331) (lf 8389107771) (lf 1004422578034032798) (lf 3440993)) (node (lf 4228112407) (lf 46734412128323) (lf 15839346858) (lf 116559507521576)) (node (lf 15503532199) (lf 981897982156300482) (lf 139104127525053) (lf 138553901154406)) (node (lf 11879694508) (lf 14832803989) (lf 3195163) (lf 11879694508)))) (node (node (node (lf 147339658756124) (lf 12819308711) (lf 136903761928345) (lf 3506485)) (node (lf 7969822190145161576584) (lf 1135011022429913260) (lf 1603336999258325028) (lf 3359091)) (node (lf 270361) (lf 47834058006599) (lf 16040911055) (lf 109963645616186)) (node (lf 8560118009301034107016) (lf 6376005711) (lf 141304359002361) (lf 8560118009301034107016))) (node (node (lf 3422740499) (lf 8120639529) (lf 139103053717709) (lf 3342663)) (node (lf 837756402579759250) (lf 140200551866527) (lf 131407277777063) (lf 3375485)) (node (lf 29139809902627) (lf 1035945575865442498) (lf 25233924152) (lf 117661971955796)) (node (lf 7315234853) (lf 16040714439) (lf 3482023) (lf 7315234853))) (node (node (lf 117110136283283) (lf 94902964506261946789871642) (lf 8523603999) (lf 3359063)) (node (lf 14832378013) (lf 5033746499) (lf 136904835670185) (lf 116558433779736)) (node (lf 810742502202319010) (lf 8560262138234951729288) (lf 8255135803) (lf 126458467762266)) (node (lf 11879702695) (lf 1761475) (lf 3260687) (lf 11879702695))) (node (node (lf 14429642899) (lf 68723570860077) (lf 6376005665) (lf 3375461)) (node (lf 10805829783) (lf 55531042054213) (lf 68726792429613) (lf 126455112319016)) (node (lf 15503581351) (lf 5436448837) (lf 139104060407996) (lf 2080894)) (node (lf 3959840803) (lf 188022797295686) (lf 3391779) (lf 3959840803))))) (node (node (node (node (lf 1597587) (lf 33538661720085) (lf 14564384919) (lf 3408169)) (node (lf 31338296188949) (lf 8389107757) (lf 6913040483) (lf 3539301)) (node (lf 14966579355) (lf 125907840311491) (lf 15906676909) (lf 102266661453876)) (node (lf 10920724719606218129416) (lf 14832738507) (lf 1720444884832075870) (lf 10920724719606218129416))) (node (node (lf 647199) (lf 12349390998) (lf 1558312547588464714) (lf 3408193)) (node (lf 50031738707987) (lf 4228341807) (lf 130307497435301) (lf 3252619)) (node (lf 2617548835) (lf 12027736546106405347394) (lf 140203773452463) (lf 126456320278586)) (node (lf 12550774955) (lf 6375989319) (lf 3187075) (lf 12550774955))) (node (node (lf 1237139) (lf 12416524441) (lf 1135028616763637916) (lf 3260747)) (node (lf 2214830107) (lf 4228358177) (lf 1071984270166769830) (lf 3539325)) (node (lf 55528894341157) (lf 119310502125765) (lf 140754200363224) (lf 136353669906516)) (node (lf 11879686309) (lf 5436448841) (lf 3227913) (lf 11879686309))) (node (node (lf 954848893111279762) (lf 104466222637226) (lf 69825364418591) (lf 3359067)) (node (lf 1302559) (lf 13624713411) (lf 1117020815994978472) (lf 1245208)) (node (lf 56627600613411) (lf 1486237360290627659) (lf 208915598884924) (lf 126459138850916)) (node (lf 16040452267) (lf 1744981) (lf 3277077) (lf 16040452267)))) (node (node (node (lf 40134926082057) (lf 11363464594523139899412) (lf 136903762043093) (lf 3162411)) (node (lf 119307280507029) (lf 103916399665309) (lf 6913024035) (lf 3457383)) (node (lf 8191210140627843104918) (lf 125908377215173) (lf 139104127590573) (lf 119858847760436)) (node (lf 128104447402121) (lf 15906513101) (lf 141304358887647) (lf 128104447402121))) (node (node (lf 1695919) (lf 3825639465) (lf 14832853195) (lf 3391811)) (node (lf 120407194837147) (lf 8523341855) (lf 129757741613220) (lf 3449251)) (node (lf 6644129827) (lf 127007486189767) (lf 811059) (lf 139650460008506)) (node (lf 12550758563) (lf 14027448519) (lf 3260675) (lf 12550758563))) (node (node (lf 46732801122323) (lf 136901614280873) (lf 6376087631) (lf 3342673)) (node (lf 4093878293) (lf 1441185969646010400) (lf 128108608659625) (lf 3441023)) (node (lf 99517413499043) (lf 128107132035269) (lf 1153058409375531192) (lf 125358687682646)) (node (lf 15906218149) (lf 14027440328) (lf 3244301) (lf 15906218149))) (node (node (lf 47830836387863) (lf 104466155389082) (lf 140202699579599) (lf 3318163)) (node (lf 2080595991) (lf 1663171) (lf 16040681643) (lf 98967321215016)) (node (lf 127004935774371) (lf 13893198019) (lf 141304224653533) (lf 139653278580836)) (node (lf 1450033) (lf 186922681532436) (lf 3490073) (lf 1450033)))) (node (node (node (lf 11275534473) (lf 103366442524820) (lf 136903762026697) (lf 3391797)) (node (lf 7969714099905612644488) (lf 139100905971885) (lf 55531981545509) (lf 3285391)) (node (lf 270367) (lf 1026937276696404162) (lf 69826438291503) (lf 136351522422836)) (node (lf 8560118009301034123428) (lf 8707854109071898132676) (lf 140754603065534) (lf 8560118009301034123428))) (node (node (lf 1812111379) (lf 66524279119913) (lf 139103053766869) (lf 3162439)) (node (lf 120407194820755) (lf 12819325087) (lf 1612349146651181126) (lf 3187075)) (node (lf 11476983971) (lf 127008023109831) (lf 25233924152) (lf 1638472)) (node (lf 3288703013) (lf 14966972619) (lf 3350935) (lf 3288703013))) (node (node (lf 10182981046451145187346) (lf 1531963) (lf 8523604055) (lf 3473749)) (node (lf 14832345243) (lf 4765294659) (lf 136904835899593) (lf 98966247473176)) (node (lf 125905692598437) (lf 8560262142083443769540) (lf 8389615675) (lf 138552827412566)) (node (lf 4228243495) (lf 1745091) (lf 3162383) (lf 4228243495))) (node (node (lf 10671562903) (lf 33539064504365) (lf 1144036915530088606) (lf 3490145)) (node (lf 6375596055) (lf 55531042021443) (lf 15973564586) (lf 117659019165736)) (node (lf 11745419427) (lf 5436448843) (lf 140754468831452) (lf 139653412798566)) (node (lf 3959857203) (lf 121510330671253) (lf 3244315) (lf 3959857203)))) (node (node (node (lf 1417373) (lf 12416508055) (lf 1117012018962530504) (lf 3522869)) (node (lf 7969822190145161560200) (lf 1135011022429913244) (lf 1603340847750348836) (lf 3391859)) (node (lf 10805821596) (lf 56630687899719) (lf 16040911023) (lf 116560715481146)) (node (lf 1400875) (lf 7449747535) (lf 17249059068) (lf 1400875))) (node (node (lf 10134659219) (lf 8120639513) (lf 139103053717661) (lf 3457353)) (node (lf 981871590655615122) (lf 17114325167) (lf 128108608413863) (lf 3391869)) (node (lf 55528894275619) (lf 1646665) (lf 141303956185305) (lf 119860995244116)) (node (lf 7315365933) (lf 16040845519) (lf 3514795) (lf 7315365933))) (node (node (lf 99516339658901) (lf 94905178124558541550665770) (lf 69825364451415) (lf 3408215)) (node (lf 12684861589) (lf 6644359235) (lf 1117020816129425608) (lf 117657945423896)) (node (lf 1026915284316102818) (lf 8560262142083443769480) (lf 13946306041455445753914) (lf 1785946)) (node (lf 12819243183) (lf 1761427) (lf 3326223) (lf 12819243183))) (node (node (lf 14429708439) (lf 68723570860061) (lf 23623090256) (lf 3391845)) (node (lf 12819112095) (lf 55531042086981) (lf 1639370194458083372) (lf 1376296)) (node (lf 1035923583082487970) (lf 7315529805) (lf 2089087) (lf 138555109113976)) (node (lf 3959840787) (lf 188022797295638) (lf 3227941) (lf 3959840787))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x248628d859a923f1374208854e8c970f243258028923b06bc133491b860a12a248cc4d90a91245e26e88ac922b13742a64913861a12a2488c26f04ce03543cf46b78a0613ca31bc6b70c6d243e28d8742921b05d4111490b82f608aa484c32f0989241e361867511c2159a482c4670b15240e15b87ca8ffb14b43fe4901887e10f401248ff8042008c14d48fd821a0b0a47dc219042a037c033487d890e21f234fc69f0a6123e61a0847e91ef053425548f584921522479c71f0f621c72478c2c108e21662477c0510c3f082c30f862d0cb60faa3f5c1450fd622c22ebc6b70bad1fae3f5820890cf14c443383fc91db168c2ca48eb83ee0822341c3e90d061272474c06d0801239e2ce8594911f154c44748e58aa6158a440c05111021b12471c83507d1195635786548d031abc34048e1819a120246fc51b0b29237618f83fd096e1f8e34786628d131f8c34446618cc21b0a46dc2a50445236618d884c8cc31abc33083fc8b7f16fc1fe48d785de0dd246ac2f110c314d443083e8917b11442ac88bc91a70aac2c448d1863e20ca467c00500120f92466c4cf0951176e2ed80288f1b1e3429a47d58faa14d2404c8090a69190635b864106c9232e01485dd0d2e17b403842c9890220ac164853c8cbb197436586711141208e4118480919308e429c46778cf219da463c8090ad9182e2ab860a918b155c42848c38572165a460c5df0ce122fe42a8566917b20a42c348bb850a22e62408567116f201c33948b584960272459c0a108510b1e1638480916305143e748af882a216a456c4110a9922ae028820c8d1b1abc34648a9828a08243f587d090cf197c360869e8ca7219c32947ab863e0bf4356c3fd0f560fa22ddc23f023a14e424085bb0d59229e1388566914b21241f545c38cba170c3388480914701441f585b98ca616e433988a1823a12023fcc7f907d5227e1ff85bf8b7e199244ec06d1021226e1f180bc913309241134897849e1522434c869093522563dd849a912705ec264489182f61312315c2ab0ffd17062e0862a911f115c2c3456b87d620d42b54089823a0222446c2450429222e18f84ba8b531ae42d445cd8b9a00a2444c05107d9221e11981f704e608222e5c5cb00391e363c686ac8b4f01441f545a58b4e1692442c53500a2220e35988818cb20faa43fc051041521f617e84990d060fa214fc2e7070a0c6214ec29f003e0a7210fc133043e086243dc175033521e61c7838b095121de3de837490eb0e44189487387220c623d1c43b0f4521c619784c090df05940c2486d8ab2162a435c2330a7121a63dd853490cf16e4339848090cb05b4113469b8d5614d231fc69b0c7d218e0bd82269083210435548618fde1aaa42fc1cd00492176125854a90b709442a5485984a2152242bc22d0a9121563f386bc90a710542a646c98b861b244154851850a159a427c457105621363ed83fc90971abc33048498f560ff22efc6cb0cb90e7e18f84b6873b0e741cf45b7805216dc2ef4847854a2042422c6530d8219ca421c2450a9921062dc865307dd20fe148857c8c1b1704306483d8a2a161a304c6af0c1120ee08681e905851e2e3c5856690731fcc3e84837861e12a23c5c78b0c3120d63c586549067121c25b4831890e12ea417c31f07f920b60ba84c29057115c2c548298d92170c3548534904f11bc2928594904b05d43fa48238fce19c2410c1e9006116ee2dd8674903f09142a5481d8c2e189a2dfc5bf0d6614e21cfc39f0b0d185e360861690371fdc2c3467f8d8219fa2f7c6790bdd20662dd86ac8be71adc2f947ed89ba1fb22ecc029015617642fac6b90be9205640a8614902f0ff41d48586902b170c364858a90270a441344811848a0892305c2750acd16f62de860a901f143c012480d8a76202e2b388098d56201e36086be900b103c2a64803881e152a3dfc1850f7e1b22400c175044d1ffe228858a8c0b18140c247fd8f7208223fdc5c10c3d1fe632985b90d5614e23fbc7e90a711fd612082268cb316fc32c47f387da1a0e341869b0cad1fc632c86790c391fbe36086528fdb093c2a647eb8f66186a3f4c6a90fcf1b2c36447d5896e1f5435447e58b6202aa307c5a70c1e0682300c6a70c0118862e186208fc7170c354853a8fc3132c2a347df8a0615e23eec32307fa0eac25b47db8cc21abc367463b8d4e18ea3dcc53b0c271ee430b45b18bf216c430981a08fb3091411347d783ee09ec10447d58d961a223e9c39100491f4617e849c8f9f121c24d444781c6111c1c3839509e91ef61c387bc8f9b12b4255839306251f2e1de87c28f93149c1de80308f8f06bc27b47c582de134c26247c383da00c23e0c16502711efe36586048f7b0e242bb47bb8cfe1ee636086aa8d1f1a6c34747b780960faa3dac2b904d11ece2de86828f630bf41f447ab8f5619723d7c2b90b351eb602783ea8f57170c32847a9895e12a426c815c8f4f18543d2c5c30cba0ff23cbc003028e1e5a3d1c43900491e8614a87948f3f13cc27b81d1071200923cec2b904cd17362ec85ab803a16ac2e645a58b4a000a3cdc37309e91e660018797803a169435b85ca8c97175c35b864a8f2b142c28480248f270a142b24791800600a42d486b90bb11e3e2ec80288f1b158c3c5c5bb0d851e2629885370d3a1b2c354478782ea13123c2c14b0431) (ReplayFast.packedGroup 6 0x96c4b7858b0d9e1b3432a884b1032260c4cc899b07fa0ffc4b186f501961d1a4b1c63107d6109c4b183e893371d5406586f693331dac06586fa932f07dc33249838df21d84065c0cb0a7119ae4ad871f0e5e1c9438387230e4225742c5866b0d9e1fbc318884b11e60fa41f58429084e0cfc17b8053009e18f212dc95b1302096c3a587410dea2054385425b9302256c12d874f0eb21bdc386858b028a260c366425b9302096c3b2875b131f1be440a870e84b7096c388876f03ee162c36786cd0da2195442585dd0c6219dc1f483eb07fa0b7c213847f06f20d04027898e84b7096c38d858b0d9e1b3432a884b12d318c41f483eb07fa0ffc213896385fa0bfc17b80351325096e12d858b12da1c1212dc1f70d9e1b3432a884b0bba18c41fe84270742000a076c9630b32256c12d871f0e5e1c9438387230e42257433587ef0c6223cc1f483eb0852109c19f82f700a6013c31e85fd0bbe1b44338858b0b0e120407683a503b625a4054463d87fa0ffc31e80ef0cca02a40fc89958b5a17da335c71f0e46257432f86730d9a0ff41ff847f0902162c2c3839b01d6076c2db80290c9e17e44ca84290cd6195447983e9067e0bfc1e4499581d600ec06380a890af092c2a4425b9302256c42b871b0e161c44387870d131a1fbc31883e90852109c17e82ff05ee0294053899307fa17f4368858b0b0e0ac412d83a50f1e199424585a893270e8431e8665132307f44bd463d890e122c31e49818ab615743b2485792b6215c3a58741102a1bd217dc3a10c7a0d9417d837b093d215e0fb895b10ae1dbc3a7875b131a1fbc318866507d20fac214842705b6014402780a506f226141fe8981131f0e8431bc3010c6618dc2d2848f064d26162fe86d112bd26061fe83ff07420d0423f86710fce162c15888ca90af07dc4ad8981130a1c144c687ef0cca0fa424382fd092e1bf4379897f09a2215a4c6c6cd12bd262e33286cc930b256c4c2896d930e197c33983fd08fe08bc1cd81451312122424580030ca2196c31687fb0852109c47580a3014e0ddc4b640038916122424383e907d60bf40278002931307dc298c5310ff619ba4c3c6170cdd18f61d08003864e000c31e4985902a1d624c1c1f70fde19944bf83e9090e08b417e87510e6613442a4498192b61d9440a86f892ff07dc3f786170cca083447584890916014c02782770b4a172c4bec2ff07d125ee1b289798b5a19124bbc1f7046e051429c88610d560bfc17b87ef0c2e19941f582090916014c027896c92c716644b149758e1e113438649738e7e113439e4971890e11344b5c51b0ea1258e4ad896f12ba258c380876b0e2e2054395496392de25744ad89630e3e1c1c39187210a6a22f435586a90d661fbc31885df0fce19dc1f58429084e0ffc2c5847f00a6013c4b5496392de25744ad896292df256c3c0876f0e0a1cbc3a587650e36051429a855d046e07dc35588610fde185c318866505fe0bdc1f582090852122c01b80c912db09dc3cc481585562054337496b81de02a41cc81db12d317d43c749678b160acc15885350d561acc3f786310cca19dc1f58429084e1224245847f006e0e643c840cb846e1c3c29a88bd0d561aa435987ef0c62177c3f386770852162c05282b10e161c3c38683fd07d6120421483ff0752032c01b80850f1e178c02a496392c6259611e82330ddd258e29c89618d521f9c4afc2ab0b1519be139866e92bb156c2ac872292b7256c22884570e99256e3ac844d0ec92566237895788e200c21d8c3b107760d7a488c1af1221255618884ae92a7079c0f5813882f305e42644951805e0edc27b86690361253e1df852908ef00ac23d447388ee00b4239494d8aae154c397494b82160202365c8a10db11b0635c85628d7701f411246b98aaa155c391469d800a1a72357c4f10cd21442353c00b026e088a333c1350ccd1a9612586d68d4705143eb46a189e219a42888393072a0fe234fc24b0dc51a7602e86978432085c0e6815e8cf7105c33cc4d10a9919be0fb822f028a0822336c4d70a9919a627881c509ed199e0e0815c8c4b050c3e7401d8c4a0072001c6250005172631285c88b6719bc2d940298d2e00a22dac6970b6916be34b85ae8c8f1a5c32345ad8d4e16b22ffc6a70bfd17ae35385ea8bcb1a9c2f245c78d4e171a321c6b90c85178e35c85e28bbb1abc2ee46658d821a7a171c6c105c504c636081308c631b0433446238d82188a2eac6cb0ba918b636586668be318b42f845d18cf21742317c6790cd917f633c86648abf1aec2af45318d4a14c22fdc6a30a61177635085308bab1a7429844918cf61242171c62f05c5174631882e2826317f409840fb8bf603ea014c5dd005100762ea801c8b9f173c00e45b58ba20072001c5b5000516ce2d980028b5f16bc00145ad8b5a000a484c4cd1211249612989249293154c2c448ad89ae22b24a3c4d90a99251608e8231059d250e01182a292830cdc264493f86e213c249ec3710a3a13c235fc6bf0a71186635786188d7f1afc355493b81ae09a249cc10704d124de3ca8578926b069c13345d78bae00a2499c36909e10a2e1458566926311742c545d3803a19bc2e9492f88be0ff2496c4f9095d24ae403865e9253154c2b245a98b52000a493c51306361302492c015083a0272491c5550ac51afe36086bf0ac9)) (q (ReplayFast.packedGroup 6 0xc260a0820881970f4c05140c78a06031c4808576818f143c2bc81cd038612bc27984f506120ee443b40a39302256c06584930146031c3a487190eae1e0c0fb895f06fb1b3c3688655109618bc2ee40c78926256c4c080c706fa1e0438287590e9618cc38d437d818e256c4c0837d0eaa1bdc17d870c86fb26044ad80c706f91c8e42283e886fb0df438b870f117a1bce28986ca86fb07dc249895f0d9e1b4432a884b1032177433b83fd0a6a0df43a346cb8a0613c42bb85790f7a1a7a063c77d0ea6256c4c080c70d491b26178813b09591a9628185770af212a41c8869f81c6110a34dc7db0b0d031e26b80c7130a0ff430ac31f0e6d031e26587708147032c06380a28bcb20ac4a280e98b821b4a063c77d12b62604063870d055620ac36786d1109619dc1fe80e90a8e106c45086d681d3132c26b8713063e1c22063c95b0ea607dc1f389810c2a1be4155822f04e620ac02bc6cf0d9a1b4c30c86230b82082c1308945059e031c01b80e90156015c2f285f68c2b07dc155827310561b3c36686d31096177431185c107fa0ffc12f8261128a0b7c09780a5014e19aa2d9c3bd0671124626584c08147032c4ad898101461c643bf870305f61e0a051c98101461c6c38b86150e19028e249895b130207dc05187810e0a1d6411b85390d561aa430b86650bbe0ff41ff82df04e6221c105813b027a00d42d984910a060c7c257830f0e75028e4ad898101461c04414895e825310641ab40a392b6260431386cf1032028c352876081471b4c2e0898d0c46185c0fb83e7055608bc13989450416098412f88eb059a028c0538129028207c4307c0570c1e1782313c98112bd083e332869a8197256c239898104ae032c10787110ede189c3b5895f0da617041558273128a1b8c20d869f0a95189e37d82fb92c21a92107c47304ae032c107895b13020bec31387148d4b08dc29c462792b6260431387810e0a18f6337861310d5189e40a87010c2b259429c82ab0d921aa2107c95b1302083c17dc7590dee20543864085810a1202107c981041e263c3b2420f9302083c38a82a503ee0bec2ea86650c2a1b342c5866f0e090bee31382fb0e09189e245848903ee0a94337822f04e6185430b86210c4e098412f82cd014e07c40f985ad0c220682298c41b10b9083e4c0820f0e360aac41586cf0da2212c33b83ff00da089445086a4841f26040fb820f0e0a0bec332898c85f707dc1f3848909160aac139882b0d9e1b3436986190c46170413089450146029c36a85a5083617842a58057045a082a107c1f71302051431e820f0f0620ac36782fb0bb9083e0fb8531041e10fc480866f0f2a18542bc862d0386109c1b184f485f7122c24484870d9e1b34340884b0c620ff42148427014e25e417d420f8efa122c244814503ee20ac36786cd0c32212c31183ff0af609c410788eb04c200d411a80a50cd716a42f480708c7b07dc4c08531130e122c24489810cbe19cc1fe83ff01ea11fc1cd866f054e18543c7862d0b5200ec2144341882e03b62688546819703b415280cb06821c7c37887250e0e1c8c390872d028a1134335872b046e14e443088850d561ac435486b305fa0bfc17b867f0fde16f42ef867707d60ff423f8053009e0e6c001849b0c7a1ff40df85cf0b8e18ec2d68013064e059c0c2463d8c6210a431e84268cd71c7c33587ef11e60fac028825b0db119ae473866b0e461c84226871f028a197c33983fd0d96092c2a5841d0e3a23e434146478bf2191c1b2466b890e146c3934341868225cc4ba875d0cd61bcc2ae86f90ec205144b146f392ea0de4226875512ee1bda335c66b0aba1bcc3b1475d8e9e11343ad466b92ea07dc33587570e9a239c4b885d50ca21d72335c1f7089a1be4335876286830d042ae875b0df21c3c3b181450de61d844b1c23704e61ff2379c8e70cbb07b4320c52106ef0b04018434186820ddc3a0876b0df61c443a78633846e07dc29c86ab0d521acc3f786650bbe18be33b83fd06fb18dc23f437786ee1bd4385874703ee08dc29c86ab0cca243c2ca437786ee1d5437b89770e190dde1bb87170e1e14d435586a90fde177c4b4437786ee0de637c89770ec10dde0fb896d0e020ddc2ea86a910d50dde4b686f30b290d0632e87410eda1c443a7875b11ce07dc1a087ef0c6219941f583e9084e0b84027837906ee0ff42ef867108fe0e644b1437787d20de41f5804f05c20e844b1434183ee197c33983fd08fe0e6c1bb85d50bf6194431783e9084e0b5c1a0837d06021904319437788fe0e6c16f86370ca218b42148427014e0ddc4b1c963091e25ea4b1c51b0ecd18de16f839b07d60fa4027834106fa18da32ec65d0dea1c2c3a481f711ce14c4487c487121d197632e87570e1a239c0fb875d0ca21754243896a8ebb0fac1f4805105fa1b7c12d87328cbb197437c870f0ec607dc335c8e70a62121c28d875c8cbb19ac38c88e712de258c3f786310cca0fac1f48429084e07f40ff82fd05fe0bdc05185a5132617841fe865d00a9258e32f867307fa0ffc23f84810736258c32886590c5a10a421380a705ba0ddc4c885fa92df121c28d871292c70fac1f4808505fa1b5c384841d0d4a152a335c1f712da1c0c47386f30bf6196433546f3890e146c37e466b87d60fa402882fd0daa1bcc12dc41d10b9032e4ad866b1302) (q (ReplayFast.packedGroup 6 0x47416846258a06133431284f2916f01343be45c78b8e173a40ac41d0cd91b4e25584af09ae0c4a360c3d307aa256a349c8c5116e11fa307c69309fd0a2e265854c80af08c402b42778136027406c811e809b1bfc026828b0b3e09dc2ad81f70ebe1b0422882ab04e61b3440a86230c621da412f8427033e0d8c28184f484ef109430786cf0d9a1b4c31185c104ed19e620e8678916b01e420a88b491d7107426885b18496153213bc6190ab607dc3a282ab04e608bc36582cd11d6098412f827703e216c23f2c55b12bd183e2ad896685170f541f387e505161b3c36686d30c321704311855b03ee0aac139822f059e0b3410588eb04c2097c13b811b03e200dc307428b8ab60aac145858a8fcb1884360c2ab0ab605042c546a3895e18ae33384f48c4b199c255460f827a183a310c6d30b8216be155842d84e625121bcc63108590b860be84c885b705dc111427f8a0615f20d9c27304c1015e0fb85ae809b013402b8257129a06cc38d427d89fa18920eac58b05620acc2b3856308fe0e7413e837f0b9906ce12b81b30e1e11440ea86cf0d9a1b4440386310cee1b042b38429084e06fc1bd827f04b200742ee864905c20d941cc847e83ab18ac38740ab81561b320d9c2ab0c1606cc35e40ab900e182a026c0570156013438282db0e96075438282db0e96231436286770d86206429c8781051614c445086ec85170f4c4ad404d8156095c02b894d051608bc026428b8df20aac1bc404d8156095c02b894d05560de44b78539009a1d82053c7fb0d8e2312026c379014e1884370804d051518861bc88c50d7a1f9c41588f30e990de6228828b918a21542c541d5846e08d4145878081571a8c0ea80ca807703bc01d80aa851714c4376427b8f72082a0eac6a300ae0aac0ea83d50de9075612b894d045e10940fb827b014e075446240a783ee09ec05341d58d861af430c86210fce23ac13b820b04c2097c2c4858b027a00dc0ea845d0fc9029e14586c30d7a18643108378809b116c22e81f704f6231436186bd0c3218843f3820b04c2097c2c4804d014d25be3558807118925b633b848092d700d41ff496191d609dc09e8798915300ec1ff46a380ae22a438282db845e231436188190c3219540fb827b04ae253429c88eb04f209dc10586a30f0204ec09e804f0ede0fa42ee82f105b612b42d284d70b960be439d48a980ae095c4a682ab118a1af43f3858b08b611742c4827b03ee188412f81d504c21b0c32a84250f5a00a42fc80ab103b014c1f545b1903a04f42d8481d83ee09e4105804f0155153e20e84d10a9d205e23288168de70ea41fe461d88ca213441e439d88b60e7202bc0570e29186e2bd85790a1e1e8a0d9c7e710560f6c3864167891612242d440a388ae0ffa02bc1f70146015c0b387030f0606cc3758235055616ba131c137036106ce381822f0ab61c0c21281b30efe0aac479875710561b3c36686d30c46170436589608367156c29c86ab0c2e0aac131888682cf015c0fb80a30de6156c38281670dda08d402881b30c3a19642d341b38416083413881450fbe1dba0b3c55b0e0a14ac40e8781045e09cc04181f704ae22a419f841d01da1ddc4b5876f028a19bc3f5861b0c3a13e43d985bd0cb215dc24e87a305fe0bdc0d983eb00a6013c2e585cf0b4a171c0b38013030925ae3ef850309ae15dc25581cd0f4522a61f3873b11521dbc3ef850311fe15dc3d181c3039a1e6c18984ae903b156c38282370a721aac30b866f110e1dbc09d850311aa12ba379c6f30ef916be139881c85eb14e435587ef05e9098e29c86a90fce162c22d845d0b121aac30b82790c461fbc09e81f712d2098c1f482db0cc9098e2d785ad0bf2176c05581d504c50bd62eb85db0b960bd42d68969809e1fe217ac2f507d10e761ce847e8de71bfc11786ff0de6259e4af845707b61d4a379c96705661bca4b3c4250d9e1b3431186d30b8225824b1c41d01d9258630c827903ee0aac13982cd11d6082c130825f03e207cc09e804f0fc920760288945103a082a379c6d30b821b2e1398117059d189e08d84808bb315e421d879484f307dc13c849f80a6082a02bc0a300ae156c06543798416032413043458a0e12ba0d0c00f068904ae0a2849e80af028c02b80cb87aa1d2a02bc3d50dea015c22b83db0e79029e0ea85d880af07dc21282ab04e608bc02b858a81471c5406580a31302029c38287830e9604ac3c082370a721aac3f7861707d206843b7837911d609c43ef437985e204ec17dc503095d06860a2897e82571d2c38281f711e61bcc37640a783ee032c05189810d96029c11b82fb08a2117422d873f0ec60de43ad85390d561aa43f786170fce06842ed866507d20fac16d804f0b5a04ac443427783ee09da1bcc53306f10bee17d86ca814f07dc4c080a70c4e114439f876111e61b84379c2350c2301442d3865b0ff609cc10541a185621bcc2c440a7814e0506228875e814f1d7c36985c10d9a18c431186cf0c3207dc1558273045e0984475825f059a029c09e814103e2068430884270bba0b842d646cb83ee1c0c37a86f908a2258438088290b0e144c4b186cb0df5258e228896692c31be422882ab04e6162c36985c1128a1b54479c41510b91406280801d0d2921de4b285368ebb0f1c23f4633895a12a40e7815c8c5f01e4112427784ee) (ReplayFast.packedGroup 6 0x142c2ba84f90a561f7410d8a350e55178e5028579052e260c14883870bc61d8627a84f103ce06c22f1c5e301ce15e41488a0514f625743978983070e0a5c48084f509e2079c29080310e9b166423888ce8bc7039c2bc8291140a29ec4ae872f13060e1c54140e7940a29ec10089810aba29fc14b89830aea24041c3873f150a1d8454189810b2e15744c085230a4200c429a86ab0d521acc3f785df0cee0fac2cc80e7089611c42dd86270e9a0ffc4b5807100aa178c2f44a85940a29ec4c08a7f0aea260c1c38a830b32165c1df85230062042c4084a8389ea13c40f38640950307940d84a7f8aba281453d89370af203843ef875b09f214ac10d821702760914434876094fb1ca42ae875e94f710e421d8983126d2816502857694f30a4449b857b01c2085a53bc07d0455254e0a6895294eb001c0404a73899a130a538c0b304d929be16089b5857e00c2079c42b084e03cc4da4a6d86e60ce2535c44d08fd29a64cc85628de31c940a286f094cf121c24c43ad875a0e0c1e64a6582e2088a044c05104620222531c19f09ed297e15f8a5e94c311bc290859494bf148c2cb438b86ba0d7c1c58318935313e4278460f82121f2a222c1eb0061081e103860e809b0804026444188820084222404d8afe013211bc237135126de11889b6861308bc1844951877e254252ec51b0991098e0f1826293df04d44f7487190e200c23f9c0450fe5296e125881494b314ac2c34a57800a054c47d4a5585d20f4c1894a5388a211fa528c2b90445293e03c8243044d293647d8a21000a2712525c8cf0c65292622d883c948f018c522c24d0431290e129854c948304d40af480d84660a144064a3f835e13ca51ec27111e528ee0b682229107220c29a4a39848a1522245c005091528de1208214891704cc47d41278916049c24d4949809609c410b41d78a2e25240eb84b8946b04ec434431587f20f5c18a4a338a860892518c2ff10c10b4e0dc81bf05a512161bf8484945f17140094a2d82be085225cc487097128ae2288586945304cc0af4161833a066c0998160944f117c4174a258b1603d41ff4a2385f20fa2379c4cb0b61125626585488603125418043ab87561bca40bc5df0fce205a3c3c4cf0f0d288610c803f11f5287e08a8480943b06e41664a1b8456063411247bb8a6a1eec24e4a198c9a0f2250bc67f0cbd262e4c589ca942b133c2884a138522099a307c8070fde0fa43d680530c1e15b24e2c227138a0892508c00700cd283e0d784f49413086410a80df1411283610a828d851a0a3c0124a0b8432085425584ad01be0e4c504c1d100490e961ca80e3004903c63188559084e10a42c583a501e200dc06481db0052176c3c785f90b5a059c05481fd0cc9192e2ac84510a6a1aac35486b3117a218431887e70cee0bfc17e84290b160e7423f80f103b6192a503c2930af128163ca82990af525ce340861912e612720b9c173098503363ae847f09020f1406685cc8c1f06f41b383810c1d280e02e8065017d28060298627108b21141f549ff808e252a4fec223044e0424040498586c226141ae49fb808601a24fcc219008623ea4fbc2d707f909ae07180d704d527d62ac845f0b0d27ce1c28374839307240fa49f181aa02f24f7c1c1036127b606b80be8fbb085c10d824f02bd1e5e120815e8ba3115c23f436785fe0bdc3cb43218fba0c841b385d093d70fb40a289eb05ee0834108852f03f626cc24d85ad037e173a4f5c13f03f208324f4c0510fe1029e05387d693cf147c4d649e586c6109a4f1c51b0b2d1fce08180808fe30bf43f987f093c30a040a3821093bf0c7c4eec44d07f9276e036822a828707cc0a1818286f712641bd836693b3199435549d78512159a4eac07f0455274e2bf88b693a312f42cb49bb82fe07ac4dd47f1828a1fc429787d0939f117c1ff49cd855e17324e5c55908be162a4e4c44d07fd271e0ef81f4938b07a40bf49c383f619924e0c241043126fe148821a937b15542b3430985020c220dbc1b70599171e0d6826e8023171c00849bb83c613ca24fc1ad057609ba232c283093d0c76232831d07f926e6269854c936f0a1447749b5806e02a2464c4510ab2162c21482a5014209a2365c2a90d9508e611c88c89367033c1f549b18a2616324d7c147050208224d6c1ad09e5234e2ad88d2892b201c2b187ef0cca12541f449ab8aa621424d4c145112b225429b49a78912122c2d247f1828a0bf43f8820c934b10544d1c2530a952686142856c933f1224245879882571ecc09540fd81fa047a4cec1450d05266e17f82f70f3126662ea86bc9327044424049918a0e1414012498f84a226360318216930f10043f1c7e30975261617683af06791e4619083230f21260e14b829900491f4e2bc8577052e0a643e9485f8af215dc25580e310bd25fe172833c92f309a40e1826e92ef05642554975850a08bc0a286810c32126c4b9c52f041125c612287d9044600fc15b808092df141c28282150432037c0124967891607e42ee4797827e1e5a4afc48b03f219924a2c24504450e9e2d580f9874e03e43c748c980a22324309c613041523ce40485648c1f174c307487f8cb217ea407c23110fd1fc63f883ec8d33143440740ab8556156c055858a810b1b3c3688655109619dc1f5808507fd146634c8518916f22dc38a42d18476)))) (q (q (ReplayFast.packedGroup 6 0x73436946f18ece1bf4337871286330f540d48b3705e22d3418c831709ba2d2c38187250de21c9c38f84870d051c0e3a28b530eda1dd43818719090e26725a9c55716a3238c5a24b4b80460f8c5a5815f026625125a6c2f1166e129436983e316961ca45a68b4f87d21d125a6c6550d861dec2ab8b44969700841a48b49843608541288066968f2c840054b458ace09d44288706968709d4142870696830fec5484b3f85561c7259ec3e31671274e4e98728808b01140054b3b85561c9a582c10b020610d2189c2330e3502f657d8313160a13c427a8b2d0042001405e802d0a512ce60188b3300152cde1ea82f10ef221843a24b3589de069421a80af00492cce0bb822a96631d0c39e882f0e612cbe0d483d507c621cc18c8317053e008401184f109ea2cb43b08137017a00b4598852908da2cba598c3db0a36135457a8b1d165f02dc21a40bd817a06ac1df8434965b13c40f384f4965700ac2944b298aae1ca2593c729118a1c52576c03102e2088c115824715d92c962d1859696471aac311825c9643069427a40b7820602dc115813700152c7e1a8821a963b08ac111824313fd2c5e155872c8893069c27a41a987c206a458b844896372bf40d38b1989e613d41b88528962f0f8c2178b11941e002a583c5a10c3511260d48391160e12941f08b19162e2c1c25281a907220bc41ea887509b62c4458985a108912c661ea86d29017202c29a4b1795fa06a4217864109e1112653d8448962b1d2c38d88a30dd92c4e07080e304352c4657b88b710c21c7a587c24304312c3630587249617167c40f4b0787aa2c1c0d44b09805e0b0a583c3e110e5099613f8293052a0994012838509e92c1657d8b05062506a60d4895c8c271cbc38d853703ee184a582c0230ec12c0e1e883c095f70e14173831295ef1cac3c0804d0e2d2bce390804d0e1906ce0fb81b28de31bc43834aed808a0202126c24d042d2b8e09d819486a30104579434f90522bfa1a4c02100460a820d4c3d5069e00241a48351094a20640d480310172043421a836d035e0c4c27984cd0a5106a60f481a90271206615d82bd00610d465718349869e2bdc1a4835105e22bec26684d715fa00c40868afd006204242068a6f0a5213cc09b8109054a089c2d0822d0aee2bb45808aff0d9e206429e8778960325342ad872c95ff2b9c2c54afd83da07942794afb869e002418c829f15f2008400280bd086a29bc1ed847a95ef002418b8313094a0e1457b8af9821a041421a4af7806220840f2813895eb22dc3944af381a602f2578c8b70e590d3e1ea834e91171d643bb888b0e750d3e1b8834e9083210429a406b8136027406c806a95cb1ca438a80570dcd0d3e572802f005a0b0c572802d001200142358aef017a00841898349069e14841e04aef88d610d2576c78110c21d2a553c24f154d2bae127821495d3115c3a74ae78efa115c3a946158c2a1dc2572c371141d2b8e14f8a0e95c316842bb4adf82da04e256ec295004929c61468a708d130424081826e830b05141178184822b1a2425c40f7822a120407b808a8bab07fc2ea4adb899e130a566c2fd11c5255e4a0840b88de2b442c9858f12ae05f41158acd081605e2568c94108de11c428d89b50b2d25061ef89410b362b444858ad892830afc160894115b30f7400545f38be602a2114c17104512b5e160807b04552a162928a8495ab0eec2cd4ad380ee08a2568c07f058d2b364ea8a77058e2b3400549d58582275204bc2470036025a567c2b5056e00c2566c33509911f0e1df810d0f852b2e28f851d00612b261ee83df00152b1e1b98760958b0904486494182f600c4292894080e700d40394ac38b461662560c19b0332071c0fa4abf8a42166a55ec8fb00ce208e00f815e8597054c10c42c982fa0afc11142c78a4a149c01842c588ae154c1648567058a14e435486b30fce19dc163882a858b115c16282cb104620aa164c55308ae1b0c35e86c510321f9c33b82c895771b0c4284ab989ee19a41314ab787c6002a42cc85910b610742714ab58496092400b4935852624d2559c4dd082e09242a64ab193fa05b40054aaf8af215dc21e8982955b0bf43918a6a955701dc0874aa9829a12b2553c14b042916ce26185b309892a960a984ae9547005c1ac41ab835600c23dcc2330f72221a550c14f052e086a54fc4c90986133419c4a9b82f605b4272495595360a5c14c89549537086c54d83f50d3215f254ec26d020a02fa54dc06504350fce257831107e62a662be8a97852a0a4c0124a958af615dc14a869892ab009434c89549527161c152851312212a461e98752951f06bc0054a1d837e28720dbc1bb036d2a3605f8025020a0a4c0d182669517109435c8566951309b413389ed820a27b2543c1470f9e06fc1044a85865e131a541c0d5017d29fe235846d006129e62d485ab03f20c224bbc15912ee12b41c98a088fef1fdc4e54a358f2a13ca307c227098a183c2614939821a24e24c0c5e312bb0f8c3cbc3e10015178e2f187830aaa1d922f1c5530ab21d8a2bac77b01cf154c3be40d7940a178c28185750f2a142c06b80e101ce29e4136821b035e1e5a3a6c52b1129039e0738a0514f6257439785e30f2a10fc0708575072a2604004821b119e04d4530837509ee148c01882c10e9926060738a050bc61e54281872501c2) (ReplayFast.packedGroup 6 0xf8c334800b032a09740a5818d0f2906562cd82a50e8e1cac38b80570dd200543a6802f06e22de40fa84f71572091c4f781948e9b1d344da859a82a3143c0a884ae94c71c7c38380890db10a6e34c857d095e073414d4a1b82b2270241ec7450e2a02243734789857e166a3a6c2c10b3505265be814909c2140c065856d095e222c33384f506da13cc291879b127e13941d683d507b610cc217833d04fe15dc55181cd0b22009401880db155505265be81490ada055e2818157095e2b1c24dc14d156d052606581490a4614845be849b0b9f29ec2c883db0482286c41e449b81962df40a483db08ca0f8c1f081918a4206443ca84e9086a02bc06a8aed0b2215ea0c8c5230a4215dc2be859111fe00c40058b35032111961f183e10f4610bc2858b4684f301fc018414981962df41ea84df07c20f8c2ca859b0cd2052412e87950016052c0c6425d84f22d520a4c6690a6a1aac33f82a507c60f6c1f08561057e0b045bf84f90f2a142c2b880c5138e0524232825d045a08cc41e87110e26005424385ce84bb031429a86b50b821aac3f7867f0d52097429781fd03ee1c44385849b093225f40db82f716c50976311866504ba17fe38884870e25119639287270e3e1c1c2438b6b046607ec3c441498a6a1aac33f83e307b60f840c0857f084a14ac2328149045a20f400a82330b9f1c44005849b02da2b8a0a4c52d0a6a1aac06286b50b82188c3f7867f07c60f8412e87110e16002c3a6897d024a06dc2e785ff0291097613982cf04f6044402580e5014210cc531825c96ff15f4279893f0356070c0d846698f4610bc33441498e221c4c0a487ce96bf1e8c2b98b5e8abf09cc38a44658c2e1fbc33f852d0e4a1c9c38f87070abe08cc4be8a8708ca16d249fc521127d2a8e2118aa296fb2ddc5bdc0cb0a461484561c03105822b0a0abc15706892de61b886688f0326443c04b7791da032a357c3710d5d286e018807714352dd63cf81c305412dce07f810901392b362b382750e512256010839511351e0657e84f313de12ba309c557159a159a2ecc7430e7a234439842bb85760d3e488800a86271d5c305872084f30db427841bb8486085a065c5d9069e1e040dd85a10ede1ddc2438a7b0e360c4c43586ab0cfe09e427c879516de225453380c50e5e09cc30980cb16e3013c1b3427981961dbc2bb8a7b0e3621ac35586170fde2d9c4b482790e5d17662ec834f0ed12dae2438b6a96df1e5421d8b6d8f4215ea5b5c7cf06ce12625b4c3ad079a0ecc2784b6788722a5c2bc4ab18ab6265a2ecc5d90ef1276621c85768bb32d9c2ec8ab1037616842bb87a113b12d9e2ec81bb0b4215ea5b2c48710d12b7e3ca857c8bb32ac40dd87a30bb20a4c4ecc7710e2a1ca424385350ab607dc4ec45d9837616842ec4ab18376168453d418d87c200845aa8299042a086c0c6805b01a6002c21a84ed027109362be824d00be1e5253dca7b140927360d78ade837706ec3be4205840a127241ec3e107c62ac20ebc1af027106ee1a787790ee21da43bd85530a6a1aac35481d70fce20f440384870b0e162c28b877b0376273206cc0d901b6085a5b1c5d50b950c8619085a48bab17542d24a7182be04d45384279910e09e41b383e89137226c21a42cd84e608cc166492988ae1cca0ddc4fd10d206ec4944b618fce1f925afc155146d2b1e0048ac696bb0db45074a7194e20db427a4a7194e2009258cc515064612da56ecb19126a2b725aac9830af92c66134826701662c624e6c807160e27320ebc6ab0d621aa44038b070d1e1f9c47281d709fa275e2a9845b08ba1e3c4eb85aa9633069c0124b07900e13ec4724b018a2e0ab42c44ae186da0e5a520c1c1148127364eb89cc936726cc2b34a8f85fe13ec24c4a3d847a08fc36a488b91162a3a1a7c56d069e140c51e84ae951f056c3d1827e947b140c58381cd15c1222e0e6850302a6260c1b6876090ef1e8c2be434f8efa1de443b834f111614d24b7c0750015222e58083db0d521f9c44587e50b0a2bfa445c6a90fce234a43bc34f0e51128e251896e8f8326ec3e0817716311f0609b89ba8adb128405e434f96aa13e42518505132202cc547834f09b6222c138877910ee1aac40387c10ada1e0a3e0c6ab100e24a43bd434f87b62a3c27c834f0ef22a3c05984f9147a1ddc3c1873b06261c6c3ac82850a6e1afc35886a90d1e177c3e0844b105d28f63bd80b309f2154c51e888a869f02cc0718269054a1de45ae83130aea0d3a547c0b3051a222e1f183e1151e09b23e0c52b086a0f6c4c084ed0f82222a5aec5370d56201c5ae878313421c6a5aec5370d56201c472877a8863073458d843104fd2d6e33384f295c31e8c5704b59907e056c3d14b5782ba0734333826696ab257450781af12f20db41b884f302a2009429480b315fa2cba5a9c4af02a625724bcca0f035e04e41b884f303d614a2224c0bd095d10c6224843112f12d360e184f4963f25d436140bd87c202f24f8c9f1163d2d2e38581450de906460b68223032204e259bc3bb112506a60c88a50817b02f40d483e30016283c2198b2f835e09ba4cec1d70b9902f605e8b2e8ecf2c140404477805e11da381c17d04450c6630a8752817b0f5459b84d709960c6443a80bc86332cdc3818319099613441ea83168e072cdc2ce83d50aee15e41c888730f46)) (q (ReplayFast.packedGroup 6 0x18dc1fe43b18e5211f422585cf13b21df2080c41d002a13741d8847b0216040449249898402282c4c445cf88fa11ac23685cf049600c4534c2bf05b625722e7c47d0b9e11b4235874513e627fe2ce8a5f006127ce0c686ea9333094c48c48f589ba23d24c5c27303ee203c33786d48b9f173c39448fb871e0f32462c0ab0eb1226e29180308fff15fc57f42658a060992397c0050e5d1f062ac898a8adb00142b640c787aa031a397ca8d01811876191861c816f041405b46a587c22cf204cc5590ffd025e04b8098885715542154669818e1a9215dc5230575102620489fe8c830b9c4f943a583a20e922e7c1f70aae2664462448d8a0612aa23ec0a70ef1116651d816d057e2b021e7c11708fa173a190c459062f045c24042ad809e25f4543813f16e200742e586490641053e15685170b19029e1ed80a70c821cbc06289fd0f8229ec47d8251029e12341f0824d062e15c44c182990cd20db444d802d079d23ee05386410e5e03144fe88fb0f831f0438a49fd8a0612a455c84aa8e5f0314534872f11f629a24bfc50309520c345b4850309520c3442f84ab060a0f8c30989fd156a09242a1866706be1adc1de897e94d319040628a6915462bd2534ca6915c3282c3944ac78a06222c2554a698c821df20a7c2510ae61e8c5af854d042a085c0a7808f138928de0ad84aa8f831ca40fb87c094170aac43349898dda063438d46419312029e1ed80a68c3f056451b45d582a6282a24dc0510caa186444486c90421029e053877a831b09cc0fb80510462187a053c0a70ee105362cf8a38814f19042ea80c5158e1ca42ea864109362b840418557168a1b0c4258655018a063438683e307c2029c00587cd045e053437b418d87d20bc425484f907d2155c38a87370c2a07dc3d6882f05e61004534845903192b8606285d50c82126c210854d045a1c54053c557014d126e32085d5018a126c563c3e307c2002c3c9c1530f99126e32085d5018a1c2c38f855707c21f3424d86c30f2613e42548ab995f61f5e59689ef09e9126e09d86190fae08bc24d86f48c830314320872f0c8223ee12288fa8e5f1074128854c8c8319042ea80c50e5e22dc558c59f11e91cbe38f87210e5e1c1c22b88a314b61b62551c41d148527a639e874b0e161b74155887f8b5e03a4415464190fe190240ac251102921fe43f85d48c83190438f85d50e0e296c36c85a7136e195429686c3168919062ea80c50aae21fc3a28a5b07c60f844f4861313fa2ad43208543130a0c342538b69127e0cf41af49e9895a0bc45a8487f848a205447d40a7814e1b245a8474d84a6205211ac23513d117563bd887f048a21fc55185d5018a1534558841d0e992ac61ed88fb10ff1dc4594887f1557121c3b4487f90fe1ca40fb871495472a8c122824915e92a8e2cf80c50a9127663f28ab10d9923ee1f183e113fa184c47d40418082034c03349b5882a290a3dbc7b7042d173e3c883fc89bf07dc4db40cb8e1a032c38c425d89be09742e7487f93322d120abc48705fa21fa065c457015503161ea8157018a032c4c4c59d0c81238e37f87290e2a157c11781f711c5219e572874482af031406582cb02ad15b603e89c48597136457a856d048a0f8c1f0800b02a6295c16584af00be1a623e0c7290efa1dc43b4855b090e219a02bc71d0e122cfc02b86da82af055c06587c109ba1da438a8771090e1ca43be855b03ee0f6c433c75315ce185443347c18f821dc243fc87f07d11f060ab87290efa1da438a86ff0ab61e6e243898882af055c3b8466995c22d520abc79b07b6032c12784dd0ed2121c06580c50e8a1cdc3a986150cd2055c4c1829908720db457c889a8f37032c06283db14f61504246ca7b07c60f843e0800b0a121e542b88a09042e04cc02f89fc818b1dc41ea877b019603143cd84d709b2123438a46418b32165452f864092c3089403b8030891b1ca43a286ff0e6e157c593855703ee08bc36185dd0c3e195430c848d009e014c51189608f370f5406580c50f35261e15f82da8f371e6c3bd876909ba1ca437f8715028a08bc053479b8f361dea3a6c7450e52155c3a64929805a2caa477c72d0e921e0c3758719162e015a471c74511de1b9a062c3d5019620e4062485980da271241cc56d048a128c5a940c587b603120abc81100da055a3e0c7c10fb225140848afd058503163bd80cb018a13743cdc7290ed2155c3a2874d8e6e0bf44718acc818b1ca43a680cb018a1dbc2eac741048a0f8c1f08b0d00161b0c32a83eb0096086410b8133029e0d244a28511127e29ba062c0cb048a1d141f083e3090e155c37f800b159a049436186bd0d02195413e8a8f07d20fac17b804b0baa086410b85cb029e0d2406280248e9b032c3cd84dd0e991e6e3b4857f0ea61d1439b8ae70f551d362bf859f0cd7091442c83e307c2293430989fc8cd30bf410b8215009604ec41c46138266002a2e7cae90155137e49480aa84bb09d415581910c261cf20c8c31f109d055e4c381650445052628689d8819705242b680cb16fa140c49f84af1116055c27286670f3613cc27a852306da0f6c018833d05820f541f18b6900162a8c099807704550636247866a8293052427080cb0a42148c0c683e107b60f8c00581950b9e06420cac7a3085e142c590418d96f6052626f84e10292032c5bb83d507c2) (q (ReplayFast.packedGroup 6 0x52610f81490021127e3a5873b0e361c1437682350edd05261f1851d029111f64f3803088ef0f8419c421f87c6004410f83e10016244428f8030869715341a5819a88af131422284c088ab0ee41da84c08867130c1de84c4886300c4103c249040d0e7e25681cf09510e6e15c8598872f07ac27b434f910226aa1a1c25110a50b7e26e89b48547092448a42618492246212ec249123d081e15a8a6483a315f41cb8a9680230f6c00841b5839a058a0c2c1d10545039e03c8864806b056457540118a66000c0fe80350a66000c008895d030a167c0da89790cd61d1427c8aeb049e09c410c804b0ef6039c2b541b58a66000c008803512ba06142cf814b0cd506160d780050522284c553826d01661e545a48b1b14e100d601a801082d3054c0eb4035848a20e401a413184a202f2080c4d9049e25da05ec28d141a085c0ad805f004900a62818b59095e02f425540118ea6004429980030e8a00a438981fd0a66000c3bb816902021dd42a988510d7a1f9c40b882b03b604c2080c513020105a63bb816904c21dd20b4c50307c20f8c588842f06da2a62080c50309e606bc4ae40298a66000c01481010a260ae41f1814987c20d3a080c745005204043be85150a2e1c54098c4571356228c36186c50caa212c33b87ad01460c8446541018a66000c00880290ef6144c281810109e213cc57d81a7035e1ea2080c5030202135c24684a9061a10c454b887680531c5429980030022097408081490d8619d43a28185063e1dec14289a10ace0c84295852d11ba0e7c4db84550d161a443f785fd103a288c1f487ad07d610041798071040e17a42f685ab0b5200a40da816902610616008825d02921b0c3a2853300060b7c14285670a5a26dc0c286e685bf04043bd425d82921b3c00885330006097438d8457111e163438c82a50a060f8c56e83e116ba002a12ec1490d9e1b0c299800304ba0d0c1cd8783050a26842b384f91302283c1b88433159e2cba12ec7450292004423b86cf0d86097416f83cf8f060f3c37642df911e1dea12ec25d111e0b7a23bc1490d9e14cc00183438efa2b9c1a1858c879f26dc2968850876309244a3439b88ae296446e42df94b61ce2140c2cb0e6d097652d873a82931c54140884b002209740a442818e2a14cc00180110292212c15c8a5b0496089430a88e8829305243a2425d95ce20bc0c2ca5b0e6d052632a85a70dcd04062ce861b02922a5a008c7150ed21d4c3a2825d020214cc001877115ce121c00886ff028a06144178a170fa106161178ae714021df43b8856105be18a433a86cf06861ffc2c6852d030a2874280837f0ba106160a2822f11621fac33e86850d0e0a042ef86590c1a1fec1fe897d115612d42d58a2f03090d0e1528add07c214245ae8ab685bf051411784870d0219543048619109612744be89eb01460bdc027805100da29e437385c50496004c11381650309004612e874515ce28043b8848703020b7c33a839b0c2a1cdc1fe82fd0eba197c331867f0fde18fc24c87d111120d0c0de80108737097457382cb11421b9a16fc84b105e1cdc16f84dd15461b9a1b9c11d001a022a12ec1010a66000c2ce8b6f04b90b7e32a85a684bb2d9c2bb41018e2a0974080877a84c326ac42a888e8177098405d849e8597107426e8a428577148c4d6421f81720f8c10f425d8a66000c0fec1fd10320f8c12e82618a4606b415d837309ed07f61b8852103f9097601880b9043f0f84597800a82031df43a287690ee204043a941fd8f8e2572097ca930b15040622b855310a21b0c35e86c50caa212c4b387e70cee1eb40a7847f079e1202065c5570ab61e0a053c50311161124563400380061de201ac5d512b9000e3b88729025e121c0538003006a032c08081fd05962b1a0fec47711fa112c3a781fd0edd040605384870896167c10f88391471032e05380cb116e17fc16589fd020225fa01ac0a7089611ac236825d0e1a1c2c2ff803103a600d438c859d124900d6247852b04ea159c36186c50caa212c33b83eb07fe0ff419080350f21087e3b680ab0edd07f63f286cf10962274051412f8e52000c3a280a7025e11dc47e894f03fa22dc4a2881102fe001409b821f1296017c047881f146a167a0fec12f014e11dc47e824914762572097c0a70736029c236846b03fa04bc38c41fd814e11ac23681fd025e1c320fec0a7089607f20ffc65f0fde201c45387b683fb155c30586c30d8a195442585dd0cee0fa41f589f703fe07f431384810b4a04742f080548197032c38d425f82ca251212ec0a708da11ac097c031048a29a2001c0030ef100ee40786e2800711f42258425076214ac297825d0e861d44393800304e60e6c3bb8b3b0fca280436786cd1096188c05183fd04c2097c16f88a9007604bc4ca439b88d611b44ff400384ba1d443a1844b0eea1c9c29588510d861a4c2e7865510960ff41cd800284bb1ca431b8477090e112c100894f116e0974462874f0eae1364281848d13de13ca12ec637040222dc29589d9090e09744c481010ed213644fe425d840222dc29589d9090e112c2cf89e90202266412e49e98b9e27ca12ec76d04ba1dba4ecc71f0e7a1d2c45b89e9055604040c887308c6f11b423589ff0c6d2496281852315fa165a31bc74508961ca43a9877b090e173e2958201168a1a4c36186551096) (ReplayFast.packedGroup 6 0x1dec2aa84930496113403880050012059c4c7853100c6106c13882190ace184c35e82230c5a167c213859106c61a820b3c3fb01df109446740718926023c3bd85550496020c22686970096018c02c874500160fac16a86510c5a109c21483eb0cae1ecc32885df114a0ffc45483a101de01c42f4864302ce2a3c1b2408f849611341fd84250926097c047885b0b3a1df42ac82d10d9e195442582c905c21d1446783eb00961a5a170c98f00c615cc4c1830b07f10b462c587e50b0e0a943948513122224d41488a2c811f097c125844d07f61094249841d08360a9c39b87450ca21f9c3d58771119e1a5c02c805f011e0f943ca881105de0a94278851b10da1df212fc44d05961cdc12f841b0e8a1eac3b882cd89a6173a12fc2cb0e6e092c42d89b90b3a1dc430a877d059a121c2ac866303221a3c152825f09750b3e4dc81751002134c0488ac0859b092c165873713be1dc44e4806d10010b26122801b139201b4408809d055b2dcc06c42a7883a106c39b87b10e890a7e13183968217042c114427b86560c141ad4239804a1a6448941fd860600c419481fc845311d4019847a84170e5422141fd87960d6a0f8c75f13921d4a0f7c90d02ea183a0f4c1f1054e0b420f2c4cd0951074e1eb83d9001506ce1ea8010833f051434187f1009e014c4cf419784a626e20cac2a315661044008875914d61d920adc217141a01940e780248177163c2c8810e816f2644257815b02a61d841c38024812f248415f81d280670f5401980bb012e004428d80b70922074c1ea8011065e065205bc09700660f5400880b7029202ec49081d305820dc449e88950bc106561ea8011099615ac21987cd07c6184a068cb13169103161758338816f0f5404b80110066146c47340a78c4606ca04bc3db0ef200cc04b80a70a4223b2053c03301762b0c04bc0a7012e140c49f4097806602ec0fe80a7016e14842cd83d501a2031404b87530e5214d435587ef0d52177c358868f0c2e19fc35980bb016e10943b887690e2a157c243823303ee207413d888681a300cc05d81fd014e02dc29083710b361654152893d01a213dc2b787210e1a067c577823303ee14ec13980a1164502de1b88521005a2de427b83e30f4627bc4f88aee812f1c7c29a86b50b821aac30b82a50e1618f405b80af046607dc13982cd0276091c10582cf03de065c0ce804b0222088400a841f012d03461ea80a70a4200cc0fe83710b361654152802d017624f45bc84f70f2a15bc54089ef07c62bbc44989f106a2034418d832f083e14d435485df080201b404b8866815f1c2c21686dc814f1d4c01981fd017602bc1ea81d3014e0314246813b016e140c46a84a8816f1c7c3dc870a815f02ec1bb80330176074c29a86ab03d21acc2f786b10d1e185c0fe81e5018a02bc1f0833d016e1da428983d511a212e40b28ad70456088c005806d00ee108c11c8195075a0db427784e9053e04e41ab813b110e08a43844195832a2c1211cc66b14c60e2c1208016816f02ec01840af806602ec0e9803107c202bc1b684e9156e02dc114c42f16a902de393851f0e2628ec0c682470dc902be0578465086902be05780b70f2a13d20f4c3d5006602ec0e985350d6617bc358868f03fa079428980c500621d0c3a082c10972243c2ec8165096e0c6c1f0822b044601b403b822d08461b741b9838a83cb00cc05d83770b35074e1bb892082f305d456d413d80ee196205dc68b006729fc01983d5002202ec4f1852302fa130c2a082c881770f54008852308da11ac23481e903ca0ed452e84f709a229b2019c3d508d205e401980bb00060c4c1ea846902f202ec1568002806704f40bc82e108ee0f5422580bb08d2000c26d8753057e14d435a85c10d52177c0e983ff00da1a443b88323006608a438a855f03ee1b2c11c88ca845308b41148964806700cc3cb44db8a6a1aa42ef85328893140c224848c85c30f542348179089602ec00185350d52177c39083ff00da1a444ae413d817611a41ea817900061d0c1ea844b03a611a439e80bb0e3e11dc29a86ab0d521ad417086170bbe170409e4477857e11a458e83e307c205dc005413d863e1cc4385823304e607dc443820b0d9604ec4b58791027e04f43a086f509b61232170c6a90e7a112c3d2417985c211a43aa80bb0e56148c235844b02fa0afc264847706361dac0bc8701163a1c5c3d3866e82f305f429184c308d211b423584d502f10b8629a84690a46112c35485df0a660c6c170447794e611da189c809062518f63a3871f0e821c2c31e86f48d4b091416442ad88da11ac22585350d52177c1ff806d057e1a9213dc2ad04f51abe39b88f90a6505e60bc895c8d2705d45424691857e2cca345c5230f111a1e26d8aa8873f13341cf468589c2005c1ad466b8e3a1c944688720868b056c1a246598486089231bc11b059d186e0ba8ac08c1b1fcc11545ff845e1b522fec4170fd917b646084828a3f1bc439341738a3e05ca2f0c51d0d5d173e0ba82490c1e2432293cabd0d2d05e600480310672149c0bc45c584a219e21a5c24f0695036606c811e871b0e341e6456b8a4a0ccc26045538aa622fc2c3453387fa1d4a25ac7690dce1bfc11a873688af00844a1414992ba0524008821f0a3a1f1a0d1c1a304d90ed622b88210f96130a0a4cacf0291087e1dc83b51125))))) (q (q (q (ReplayFast.packedGroup 6 0x110e3458ac91639082e2bd820b0af10e465308a5f11e200c201cc39100710f360048792859301d4164800a837715dc34f857880bf017c0dd40cf819e15f2140c033088502de1408503140a1f7c3e980e3016d016e02d800a8657143c51b427b877e08a20e6c27b06560f341d984908073140c3ef857701c600940e680390da511b627a87d70cce2a5c12e827e872314242bb87bd072203ea11cc4d7047111ae1238ad288d319041dc84f288cb247406a8b2e84bf08bc0a284870cfe185c458849d13c208341c082f70a5a097a230c24b0c5e293c41d818e88671354558442f89e60ee427a442d87ba0f6c215c4f309ee0e241ba4423848a085410b8a4104da0f4c020441f856a171a200c02d16110d2e2e284dd104a2b140ba8a210212055416189c703da0d2c26343f78f6219445b0872887eb19d43398655100e0fac4a489bc855305240a0857f0e2a0164127859f122e269448c86e70b720eba12ec1490882016438a87450292110412e859d05521df40a083b485531d141548149088209742ce825305be10544a383a302821df21d1c1490efa1d7c2ac83e500ce0a9409783a287cb1b3c32a83af8e6e0b3e3d8876885530524220825d0ae6167402c895b059e2c541d783e50e7e0aa436e43e592b60ed645186e6875f1b5c38782a9823a0aa424042cf840e1d14167814908820b2c12e856f0ebe1d4c047876909b212a41748874859f094c1674399864211fc05483990c8d0976124814908820ed44d2874504ba0ebc02c8919055a0f9438488a30db50fbe15683e500ad0ab615686e287cb1c5417e86e700a2047432983ee876b23d41da84d302ce151c1298420876b1dc43a283af0e6e1d4c3d582610ed10ebe225839b0efa05240a043a38d762b621d0c84b0caa0fac5984397848a17540ac8395138a210c2038080872b09144e2802b021205fc4a24393835e09b20e7c3d907ae002c187868682bf073c0af4383839e14421b9c4510e750db63b784510eb50d761c184f086af1b7c37b87330e7a08d43a743518ebe1d4c38a86e70ef6113408e855511750d36121862e819b0704066431593961f6c4e7424d88be21344e541ef857e0b043498030838b05e40f781750f0e1f2c08482268383161c0ed858a832b140c2bb84a90722217a01dc20104e6082401d898b169500ee01d874082b724041fa8aa0826b030c068c12101c902f617e86da80cf056c2c54059852201641228043042d016602c859d006a0a4405e883f01a2052409a8245042a085c025806700820084136826909d606bc2768a41054a002c15b843107ba0bb44b88473078205d41e183d10ea607043a58845032907063af89cb0da219dc535415b8ab21d7a09ac0bd0a0620fa082c245042d034605e883f00b20a4406886990a1a01940ad89bf0a86129c1fc40d181a202f441f8291020a04d40e081c5004a01940d787dc838b016401a8393071e0f541a8801706ba15041b041c1907e1e542848065062904d602c82910a860d32082c291142609b40828245042e0f5450140d1817a20fc1488023048a056a05ec059006a0a442b7824d151202f448081c1111902f606881350382002c0e280e1017a085c2a082c985d212a20e2c067004a085c3ee83910a8212a202cc2910af6071402c824d886e05220e2c2910af60a040028937017b007c07087dc80b30a442bc857b072a0a0454481c51202009406880e1026a1f7201ac29104a2263410a82170292017c02c80bd0382009401a8579072a15ea01ac59d0efa0a44128821700be08544c6814900b202f40e08025026a002c2ce82c912b60db401a8a410f2a09341b584f10a260d5c13482a50b190d5e4f68372817b0a441ab40358522094410b805900be26340a48215017a00d40a98699001620fc18383870952132c4e28077017e09a415289b109e10e2e038876886db0944148898d06d90dce09e80be859309441648a4e86db1b3c32a829104a2085c02583eb0e890d761488215042e1a74520806506af2a7450943518522093c1a6c50902b50aa633986710c621f9c464428185221f7a0e5c5b305da13120c7c343082a03645278079031e0a04206411388a21f9207dc5030d45029e0e581f4814b10fc49b406f8aba029408982a908c201bc05380fa8673273c22f869a866b007c0d38a34865f092c12d859304490c062cf854a84f31554101c83510a1015e39d870907ce1b6c02b81490e6a114445140ff82f600fa078c55901e2161a06cc251116a18bc07f80d883df1e1c19a8175099e10cc0bc8a770016242c4a98278819f0e4410d8b1307ee110a02ac8c70a6900e61d280e3095e0e441738b4d0049000640387ef0aaa26f42b183e9037e033c1c085cb0b6a00742f386350d2a0cbc0008055040607bc3324001800200e4180432f8fde0fa41c082fd09fd0ca62aa8001006e10ac214832587460d92191c78308a21d8a189c60f044500fe34b803f0a4d0c0e45086de81fb106c04f809b07f2037407e42eb80f201aa16ac35d06c20ebc43c83cc85a30b5c19242c987ba184c10a42ad91461c42140c34d0035097e30b866512be08440fd85a50506172a0f7c9a709fd064e1d28aae82cf134c2a4408f8ee211343d5828080e3092c226807105961cdc04787450f561dc426981ee811f092c031841b148e15340c5819304460ab404f4071811e) (ReplayFast.packedGroup 6 0xed40084071828a08bc142855510a210b436186bd03f207ec340861912ea25cc316827d042213ec0388451089a1df41e7875280e310a421380c905b21e6201aca5b0ed2004c0068561013600d43a981b3025500d6125841d069a0ae4180401380261df4019875f14b61da401a871500e21d4c03c832f031d00d637f872914b61da4006855701361e6c3b84013801a1ca4026871504a215fc2b0841d060100363bd80130ea6003438a88af006a1674230400d8ef6096c2ce877d00261d4c16f86ff045e080420e809b03661d7c2ac845100f2092c52d807507a60894113806b0ed20a940b2800d028a1efc2c540138ef6096c04d810b0e2a0294008875f07f61d143b8859d0efa2b9c2ac861d1402107419f809b0ee2020c1518a5b0dfe1da40a284870d060bfc17b8013079229ac339867104be1f9c078410b883a026c40a810b0ed20b84008812b80e21d7a085c41d103d029610083fb083a026c52d8769049614c4151859d0dfe1df4573814513a601d42ce877d0ee20f5c00580a5035e13e42b883d50f9e099c33e82a50fce019a03ac00500ea2712052c00b035e10bc2798529159e0b6a04ec0a50af5026e085834f0836101404e86510bbe092c33c801b013601b41ea81f0821710140858ae7013a1fbc33986510c5a177c3f3877d0ea6020c05188eb0e6e1f9418e872902921d7c2ac842903820c8445488ca813b05f4095810b03aa14fc04e87690b3e06ec38a85c5006a27f20eac17d03761d1438a85c50e6e094414582ce83771c540cfc251080a1d4c20d83d505160e2c3af417d8402101404e876902fa067c3a28769099608041f482f1059a292a0cfc4cb0256042c3be814913a61d344fe859e82fb106c379409d82161df4202875302fa1d1420d834f049619e400d809b00da01d41eb809d032f0f543af409d8ab2272442586cf001620ac0bd88da8137089404e809b16e6018408f417d87d20bf447587368257042c1258531092a153c3a287690e6e0bf4095877b0aea05f438a820307d105f6085812b0aea1dec12584950ed2153c39b85310e8a0bf420287530efa2b9c1f480710ca21fbc32a875f0fce19cc361890702920754394412b849612543b484050ea604ac038816794f61d7a095c24b092a1da407386ff0e2a05142a7854b0e6e14c43a282fd080a1d4c085877d045e274c0b3875f155a0a9c34183c70cb614bc0cf87fb0611042e09584f9021605f43bd8579080a065c3b480330ebe1d4c125853110ae06ec03888ff14a20ae44e8412b8216258c0738405032e1da439b86ff00661d7c3a9853110ba1d14153807105fa195c0958714832f132c42b417d80661d7c2aa810b080a1d4c12585310e8a05f420e84950ed20ebc038865515761c520bec10b0a621d1412580330ebe155442d87e10aa21c542688851106a0eba085c0330ebe10143a9859d0ef615540cb84490496294415c817d051612f40ba82250ed2166c37f807102161c541db885113522c7a224c1970a8614fc0be42c78e8a1d7c3bd80018fde00041f5417d94a20ae40be822500ee0b1c0188ad50981065e019875f0b3a1dec2028753089a1ca40cb841d08361d1430586c30d8a195442586770d5e0fa20cbc1970de61da20cbc0330ebe16743bd85550e52112442886c30c3219bc0cb86fe889310143a9871504a20a2c1c5442d8f160822202c24b00f2218c56443ef89a20fb6198889115910f3e15c862e876b105c180434f8836065a191c4d30b3e225a175cae10ef90ab6265832a84a709244dc4235849e1e120b3c3d50291039e129816681132a54480850f140d01460288ac904960224073801a815f151c01c84e2811310541e983df04960baa02bcac90f8a10144dc40518e2a02bc1e983db1592015c3be8323055a08d43a283ef05fa1b8402883ed0cb617c4044806d02da2262191c3db07a602bc14d8323079e1d2a191c745076a11441a78322846b015c24f82ad0e8a0fbc37082350df10fbe22883ee879f1bb444083ce869f0d3c37040bd8b4e0fa405e86e2867709bc5418266860f0c1c2ff86d6860f08c411d86ee815f0f6c1e98ac907be27ec18383910b3a164405786c30e2a1dec19d81af09e613e44d0433b8d722d12057c59d08821644152865505720b0414e80c30242039438a833b085a2d1436385c1089202bc38f444987d60fa402882f1017a1e04371442d8aaa1b842d3873e86771bac2d3874883572b240d5842c860f0f7c1ee830708e211bc2048b38860f166c18389d5066f148444d43078b32255c2cd852107ba0cec222807f14661032173cac905ce1644537833711250b9e4138a6e80af015c398429b83be140c17384cb07a6004418380390b3a2b241ee83df08922bec17d8667085e13cc1ba852900420e1c01581ed017e2cbc14d444987ba2b2428180fb141e295443a88ff04fd0c1e1e982e7016e150452b8ac885cf077c1e98503095212344fe8afb00b218aa0efc3d309b2077c0808503091a12a418382e708d9077e0ef816d1591077e26c89b50492245c00c819b1582077c16d8a7700150db64f1851b11be04341148b3712a107ce0fb85fa830f0c7c3f1882e802708bc326864f0b5617240f98013030e181c3f786170f5a29e21abc3570e190ab61b682ad0e8101ee03d800a825b123c332812d097502f605e86dc819f140c17d8449019d)) (q (ReplayFast.packedGroup 6 0x103c2088415050a15842f1877d0dfe1d14228800f019a195430483eb04b2012c1228105043209c409d89bd0d7a1b143f386770b161204152808710de2512066c6750d861b3c2b38563037e0332142c5610bc60dcc39886db114219d43398655100e169c1f585670e1205ce0258284819b05cc22880cc850b09c4082427d89aa21ea12fc4c9045614941bb425b916e0524394425980d2169c38a40d381a6001a128c69713f2010c4118a10807302dc01c423f89a620b211ac2af1261076625d81d9096d08be121898c81d7113435586a90d66201c2ef86770ace06fc31883ff11c21204332842901d600f42e582590be504d629c87e913e901162338a24800f001c0818134800f011408180068423118c157858a81db167c076420395a20db2059ca5b09960ab412289770472175400b80210532073405941f183a607b6122817b04461f640eac10901010576099815c80d7105403541c591f620da0ddc11d032711342e189de813b02740c98a04836710442688842804f15542148427065202a40138364832325540c7c15303a50636583899c82fb0abc482417388ba287a0a2c59d0b2d03060bd81d280d7101403540bf95660d2a02ec51b09e1002e02e800a816302c400540b5816a002a03ec07d0015010e021800a808f011c0054007800e02fa002c005018104d600280be818700140614081800a0202098cac90262089c09b822514de04d44c8842e826b04c411282c107be00cc15c822715921a444ac8a6f07ba184c09b83d3031a08540a28173065a103420989fb026a05f4220418d8262089c564822514de0ae41ef83dd0c2604dc06f8219053a05f62b0813882e72a6c3e64145915a014209cc0e7085d04c60988ac907a601e452b807900da0f4c0a286d7046604e20a2c23f027314e435985ef107904c62038ac907a601e452b813100fe0f741ef86e90e8e1c5c09c818d0e5504e601982b90d4e0cea098c66d00a104ae20082c303da06aa073c5030ef50386017802b04521a2a001c5030006038407380fd80260d42073c04901c20ec42088050813f1f9439440498a06012404f800301c2167c29883d306a1027e281877b01c21c543a285030006012427c85e30ac61b0c32a85a700d3004c37340498a06000c07e844101c2264403480e714b6135c20888cf0c660c1400589fb0092011c4e2854314be05fc1158ad70572048404f40e781c2014403480fd00261082034c013025603f407080031322140c0288ac914b6135c03482b908c901a61ef8069002e110427c829d026a00b447d836105e21dec07386c30caa2d3a07ec3d301c2000c28180fd08360d4207ec50301c2000c07e84a10a9a092c1a8410b8572244207ec10b003626440958061049603f2095c0e10006140c1a8410b94b6135c20b830f002e2612073c6b9168615a2070c0e10202141c2828245094628242ea8395138a011c1cb800b02620bbc07382bf053e110a073c1b10062148427b40e18a060914251814c8137038404a40038196026c01989910a0a0f6c00183e307c2002c0a9817b1626282409c824309da13ac3b38a9f080208aa001c5030ef60f6c0198503013602bc27c878d07aa000a065c3d50a06026c08580e701961dfc39587170e8e137c37440cb8066140c04d80cb15e213e428180330136039c057812b0e3e1c1c36c88810ac504ae01988b70197140c01980cb01ce04ac0a283db0841051628180330866032a095c59f0fc1039e073810b0066026c0098af681cf042c06587790a0600cc2cf80e6821700cc28180cb013602bc283850502161e0c5788a150f0e20b40b983bd006223bc3c3831b02ea091c0e28757109e0a94235410b8066140c27c809b015e1e32065c0330a06026c065877b015e13e45a188f281970f5404d83db000502ce02d8216815f032c4a6872c813f0a74072409b81362644059895d165e06bc3e184f7076e2b3a04dc99101662574597839301c610d41b88ace811f00c428e887080e30fec226807515cd004e0388745001a1cdc00984150ea6026c008875f0ee20c7c4ee865f0fde0fa417c82f3089a1eac3b4884b0d9e19d431888a50106023c3be809f13321d143a9875f063e277432f87ef07d20be4179844d0f561da442586750cc61a3c45282c708fe0f1405780d7007102be3188429084e04b401b897a813f1674163408f889a156421484270c4e1f9401b83988027026c03880110ebe1d14006873700261df41258451013e0ec43b4808f07ee0e8c3a9409f8496004c3be809b00e200443af84510e8a003439b8771003601ac3a9831f144e2294425804b0cea264c04f4013802601c404d800d0b3a268c42d80ae802701c4006873702161d4c04d877100221d7c041801313bd042e04d807100221d7c3a2877b014a003439b877100d60ec43b483af090e0bf432a86830d8604ec4de885104e2223438a406b80f2092c00d856d01b201aa052c77b0aaa15d403ac0330ebd01c620d800d0136092c2a683d900e21c54031803507ae002c0a9823509c501c65488071001a026c1ec877d0ee20fec39b8ae707aa1d7c2ac89df0322212c15586cf0e5204bc1eb800a80e314c4006873701361dc4019859d0ebe1dec2aa88511256277a01ac063161d004e163865e801b107415180350e2a00342b08a5b0ed2092c00986ff01361dc4038875f0066) (q (ReplayFast.packedGroup 6 0x28740db8b64810b06bc48e84570155014e22a80c480930d9407940038092000c029840b000601244a0805280fb0b9c12282cd1022251409880fe80a7012400180330ebe155403e89bd0ac609c427c80850d4a223402989ef0a3613ca042c0030066158407e407d859e01f2024c08500060124019856101fa00cc06940858006012416780330ebe26f403ec6c50cee019e45080688093000c03380490ac201f41518085048a207c06f89871591021600180330ebe0b4c2aa80a880fb000c0338013009200cc3af83e7010a01f438a8279017901f6124854d000600cc3af80d3137a1b0c32a83eb00962704179818b0fb20f7403e408580ce004c02484e31086021a033c0130092000c2b0841100ce150c042808701be100c3454087896a1c52042c00300ce150c0098411003214fc22c8ac880cf0e4400140498092000c12281308093000c033804900a1019e12481308007000c064404d854a1ffc11f86ce8007158404283230ac20f9c02680030d9e1b3432a8807054e159a001c06707ce15840018085048a0b3c3be804d010e162c2c382a50a2620444a280af02f625744b7875f08e60dbc19983c107860fd45294087848a162c0f68421054a0a2c01f8810810b091403382cf0efa15841f3804d00221d7c042800301261ffc15287370ee2004c03486ff0ea618544a28193053e293400787a502ca021c09d860481270f9c1678561009a1b3c36683a1100e05ca042c24501da019c167875301260b2c37380850ac21d4c1f380110ebe0b3c3be804d0ffe0a94408806d014603c43b440938e6e1dc43d5876880cf1df42b083e7009a03241008245063200443af8451063a0aa448b872901261cdc1f287711492019c1fa82b1056612043ae85d700d21da408c85cb09fa21f218ec0110ac2033218cc0c90ac20b341ed80cc81930324169c6c3047f195412c40c98ac20f9c02680a990a21c5201bc037019202a2024c0330091078e0f1817e82af1b6c36e81570dc503c632f884b0fde1b3c1f483eb05ee03c2108c32705ee122424c41e9842207043c7419b883a16c206fc03303d2223410c819b01be0ae4528881102fe001c59741e99482071c4a2859109ee13cc1c48382838f04cc0bf419b8066223410c80df06922dd41508a090a42070c46b84f4820b0354003405380a60412069c27104ea0414394805385721ed40698810809f013c029879880e7003c0f4819b00e5068e21e8901086e2a5c39781a2833717ac2ed41998332071c0cd4239850e0b4c35f419d919e08e20b9c1730acd03360668b0a8127056411f819d0032024c522406b94b610541d883d300d50c5e26581ca83bb29d4023419d82b213641278199033a07740e4888c811b17b44174039818e00e2045c5db0c0205aa039c11d0476022c039808c830f01c40c343098cba0b0a182c00b072a29d2180c30f13090bfe1e985fd06310b0e49482c282b7056c0e942f982be086a179c14b13810b8615c860d0f690b7e099821885b7147427b42cf80e21d4a163c7290b5e1b9a0a8c3f9120205440e941cb83a60f4c0bd81ca857f1f5c2574283850618da156caab0ee100e633484d900710a7e18f88a4851f283c1c380aa83ab089c0ea822284a313dc1db842a84730914128803f138902b615e8267034e09a40568103127224840198795051e0a7c480891d15920ab439f873d089a16ec11c86dc855b247429a86ab0fde0fac02582ad042e08ac12089ba855b08e438a88850dcd0a7e0568ade851f0af413480ad0f2a15e42ce8778816b06bc0d380b5015a0dac01242398456089412389ba83cb008c13140b1816200920e6ca47037f052c0e9414d8f7a13c2014c48d00520cac28184a90fae0abc1c28afb12022d52014c029111504ae56584c8821f1d7c497875281db13644bb40db88a60c5a065cb6d0aed02be38189608157002414f40038b3e000c208881e800702bc001895b029a134405540af802213440a640ab8efa0134009877b01561ca405785130196108c1478245149a29043cf40cb8e8a00443af877b009a1df43a98245037e233c42c40af8ef61df405587290ee21da400985870aa61b3c138868d020a108c25c816512e1023e245812b128901362f18149015d000e26b82bf00060fb4156404989ae012411c4003857e073426b80030022032c0f2895d11220d1c0764003857e07343be80030e522bc4579804d0e1e117c0554003839a178c52d82bf09ae233c11c863309f2000c4c882f1060a02c4023841f011e0adc137826909d609c406d8491021e0c6c2258307059e0b1c356870c859f1d2439e86610ac90b1e16385650d86126c37342c78eae1bac4248888857f073426b814c855b135c0248011047312ac2548667061a0c1414f41cd839a08e426b825b891a140c33384a908d213d211cc25b039b135c19582390532223426b832b0472008440a801702a60ab40e68843048a0e544e2841114e90ab626b832b02a608e414c82ac855f123428187d7095219041868305005e27bc14f42ad80b60412153c17307d5022e08e823b0115094612281ed04a10a7e27984f507720dd214ecacf04cd08fe127894683c308fc43d81e10c3507be0f78ac4821b239c0a2859d057e04342a48031043a0eec26342858b3a151a0ffc621022506fe0ff89ce830f1cdc3b881870ea503363af84150dce) (ReplayFast.packedGroup 6 0x19c3a980910136134c00d80d9005a0f4c03e402d8136134c1ed802c81370d0c1228a39100a01f42cf409183661dec00180670e7a091433d40678122068c1fd80910026019c265884301661082033c3fb0122004c038800d0e8a019c12281ed0cea19541f583af0096134434b81ef017d02460cf83fb03e1021634b8305138901860068af480b31dc43a9873700d200cc0dd875e806309142ce88030062152a026c06904761bfa01cc41709ae0c02006c00d07aa00340e9804d00720ae400680f1123a06bc223404d80720ae40d3804d0216247459781af066e03543448811030a0212026c1d3001900e600681d3009a1dec006805900c206bc09c80390d6d016604d800d009a1dec3af877d0ab201641e9824912b6088c0978acf0d9a18c40d788b30121016604d804d0ef6016405381b503ad029e00680f100b215f40eb850b02c5026e026877b0ebe1df42ac800d02f604dc360812f01461b343d0863111660e4a026c5610ebe1df42ac800d0282167c29886e7023a01343a984810cea19cc338884b100e1f9c4e788510ffe01b4423871480d71b3c368884b0cee2724181406180c20c5a026c3d3001900e605385288063101c0ae402d819a1dea006c1a3029201ac02c800d005a05144ad874500d2228c38a402d80b205243af82a505721df44ad8559017a162a006c14900d6233c016800d009a029c0bf8031007208ac111824b08420a14023892914e900e60a4875f054a0ae43be87530c2a0932018c04d029201ac467802d014e05fc00680390336005c04d82b7120600c41d9835f06b60ba40238873138a150c06540a7856a02a204dc22b029202a4026800d0336005c016806b0fe62cbc13480a7152e011c20482e903fa26144948543073500b6006806b00ee00b43be40778a360432016c1490ebe15fc4ad875300ce156433a867110961f9c49789270b0d003601c814900d60164026875f001a1344467801b00ee032c057824b01ce0adc15a82b900621df4239851d005a039410580dd0135039e065822301ce12f407240af80d600e40068077019613440a48059009a1d7c21083570a9602bc4f1877d0ab2039c0728513097a276c19c40e79276082a072ca970f420532057c1490ebe0a9415b82b505720874018877d12b614744e588d9099101de02684d10036052446780590ebe16742a0853f0efa256c2398559005a089c11284bd097e0a9415b8821066a09dc1ab89cb0d9a18c403b87951266009203bc02107a227941e0402d808e0bb4177802d00ee04ac565822109e202bc2848b02805b01b42ac83570fe629d419c81090a2609a43d084f0801b01340a4806b00b21d7c467800d138a1504065802d054a0ae43be85590ffe02f6367865504b21d12016c22b137605fc3ca81ad04d500360a4806b119e00e402684e3008e0bb4174800d014e092c2a28ab50a8229d41ac80cb005a0e32053c04d029202f411181ad02fd00360a4806b119e011c01c804d09c60adc0068a74812310bc3d0826c807301ac02c804d0292233c01c825b0a06150426589bb044e011c17782e901f501ae02c804d02920244035825b09ae0a6a048c1b708220fbc02c804d0292024407f8ac9035e28fc567828f0152069c29440918a161e840b18ac907ba06bc0eb891d159e1e74110832d081a03b4128404d8492081c0d1805904ba032c0c3853f009a077c48b89b50032024456f857d003e029c0b04091852607240b0404d8346158412e81490196061c29f804d0122039446780e71236011a072c1a3009a0b2c04887f300da09740a481a70196061c29f8059040e09243af80e5054a28ec49a826903ea058454b87a106a60d540e781d100620dac03d40e5838a1df2048c1a3009a0b2c12e81a70292256c06581870a7e1d7c3a2877d0ab201641038249044a0a9415b87ff0862048436786cd0caa18c404881cf0f2a1e841f584290096028407241cf8afa0a4c54b81c902c20f2c1b4835303a102462b081ce809b068c12e81a70292032c0c3853f0e8a1df402c820704921084048804c839f039c13284a8812315840488ac102da088449a81f502c2039c16441878346097416681a70e8a05243be80590492251c15181b7009a01b43af81c5054a088c0b282ad030e1d4a0e2c3150ea501363af85590492013411241b780b201420d3c59d0195068e3bd80030e89064e11989ae82e70a0c2c1862682bb089c24589c482a716ac50c413f93861e42093c487046607e409f8127150e189c3dd83810a01051e2438233150e021c0a381fb0b0a1eec2d482d71065054624089d7090a2392098c17b1591046624b8840800f090c15c805f0f6a001c112410583f616b207fcac9035e10ba078c43f034503b61df892908f1034e1028840819316dc28c40b58486204c02089be816306b40d380b500620da41b780b0818b0e3c1ae40bd84ce09bc14a80068153079c0f5841f04ce04141154061817a13340e780a900c2005c062841704a9031618784cd05a9018603081cf061e0e7c26684ad0152057453985131212199c41b841902a20fe41d2851b053a2bc4360877d1686154a030c4cd106e03140308990818b13340e7830f073e12b4054815d07e2242400b81c506c102f626680c1062502a618781d302a612b2051c4f509e624a41dc84448117121c41881d90115024e2fa8036810f)))) (q (q (ReplayFast.packedGroup 6 0x2cea00ac77d00c2074c36081970ab2000c03585390d521f9c0974005848e0052001c02100c2019414b82990322000c03180a900ea14f435485df006a090c002806d13922a42002c225044e0b04514811f03120252001c3d300ca02a414c812300ea260c0c8829100c20084011830b0a7a1aa42ef809d0a12007c0e98a91014e00144ee89c9063601b4001801b0189008e03280a900ea260c0c88061004214f435485df004600ec284802d15221dc44ef873680470904011406582b6019203fc6e7059e16ea032c0610afa2b7c13f84f90a120194051821b042e0f5c09d82411482057c03f877116ca1da203fc0750a3601fa057c21f05b5028e0ad80a28157255c015407f89ee087c045402b805601fa054c0670139029e12080a8805b017428d802c804308b40308021015228f2011c0a703a5008611680a9015606441168035004628a45208021032e2a44113822300da0a9418a877d14de1e5421740ab80c208b44c1822f042e0854032802502aa28f2054c3d303a60734053c16d03a9028e033857a813f05ec0ea409b8ab2114440d40778a3a01dc278407b899e23dc0bc81750f0e12a429282e50f9229bc03d822a812f2a542bc807d152d02461bf83810e461742020c2911426204c020821704360904520408f8236045c2e6402f84861aac35487ef0bbe0fac1ff804b00da2c3c11380950312071a008c011005700ac0178523035500460088715011e003c1c8408f89f201fe1e9839100ea023c29083370b22275409e807f044a09040e3817f016a002409b84f50116008409180050035023e4ac859b0f5e29bc2178ac909e227bc0d28369004a2c4c5aa40118e2a13e428d801f11860ae40088813001d007e28d84f300ba01d4101800f12ae0bbc00f8a6f012e022c0f28b1c803f146c279805d076e2afc1b4821f15022d540e9801f0501004651f8010800b1094002408d884a030a045c42506e9021621d875e810302e43af407d88721d7a03bc3710ebd01ce4ae875e80e3155407540338ab207a2003c033000d01be06b80a480d708cc38a4015802a13540ba827d0332271c486400380061a12034c00304a9019e00185a080c3000c3bc405980061d5202bc0030e2d014e00186e880a3000c272404d80061dca01fc0030ed500ee00184e68073000c270403187b61d7a016c0530981006617484ae802f062c0d4401380120af41ee813d05d212bc0ac89bb14a2084c170401189e602c4278400f8006168a006c0031649002e00185a313c5000e005800d0e52003c00b8411054622dc00980030ef600440074017801e002c02840138e8a0f4c00740118b3a0e42007c013002e0034394800f00221d7c2ae801903ee00b43be895b00721f9401886cf0da2177433b848706fa0c0a016c017005a00ec03382608077005c00c800d0e5200fc36f873d046200ea01fc01700e21d1400b8019001e00b4006872900221d7c2ae81f700061dec451859d0dca23d40ab402d80160034471400f802e1d14009802d002e108412980030ef60034007859d040500e639e86dd04e600fa016c0170e8a23ac00b802d0ef6003400580390b3a0baa01cc8eb002e134400c88f5007100ee0fb86110dbd00e6016877b001a1ca40058307007218a416380770ef900e613981f70caa18641f4803b0d92082200cc00b0e29005e00587150072005c00c8ab30302002c0068729002601a42af87370ea60b3c30a811d007e1df4019875f06a229f403789df0b3a023432f866304c20f143478769025a022a01fc55b0556179201cc0170ee20066559834f0032092426981e080630034394855b0ea21b9459d887e802f004c00587150ea601c400b8031001a1ca402680330ebe016401f855d00721bf436a86fb023a121c4b681f2809b0034394877d0fca03a4163403f802e00c4006872900661d7c02c855d00721dc43cd87688063003c005803300620d042ce80fc8063004c0e5800d03a603040ea85410405003e030800b80620914007800b0026013401f805700cf16740d140578a960e44210404d80620914007800b0026295c080815d072a068c14d81dc807f00443af877d08a200343a283e5013d00c6122800d001e002c008875f0026068c018803f009a23d42ce877d12b6027c035806d0fea20440b88401058627e40aa82630146142446b84f6809b00440ce403f801a135c15740318026002c00782450346003448b88ad0062057403f808f007d00b6001800d0e52182c36286770dba047416784808017004c007800d001617f420b801707a600e4122881f010a0754099813702ee086444680650f3e0c2440880811252167406f400b87a6003c005802d013a1674006877d0d82027c367884b013a16743be82ff07aa043a016c00b0026003c0c8824509c602142a683f105be0752005c3d3001a1ca43bd827500161df4167802d0d9a201c5458196805b003404f400b848a003c005804d081e00b2026c54d031e06fc271402d8ef60b3c00687290aae09d445c811d00d1002e10c800b1119006e05d833680170194019800d06920a841eb8a09038602ac005400f805a006c00784cb036606441e68ac8801f00b41e9802d00ae1da401681b30e6e1d1417e8067009a1bfc1d78069001e003439486570cb61fbc31f85f10b8219cc0d080f7078a01ca02bc24f00ad00b603387528037) (ReplayFast.packedGroup 6 0x4601c80108027004c016405193f200b2027c13d005901360b4802c8097295c0164049851a00b2022ca0d0059010e109802c80830564016403f805a052c4e6402b8a6a1aac403802b003500f613880328077029c0164007800e1df2000c0010e8900e6100802d80c2006c0168714804f0c94013400d8d56201c03889228007000c006400b8006002a00ac015047100de00a89b2806b00545804033802a202a017c01502f900b600a880c805700545664029802a03ca012c015102d003e001800e804700542b14021802a159200fc07708f9006e001877a802f01cc48e81af015e2b3a000c53500021aaa00ac0030149001e3a9845f00361fdc2df889f03b60ea407a80c8800b0e14045400380c2001c38a806b0a721aac30b87ef003e005401985a707d20bc417d813b110e001400a800700ea000c39486e70572140c17d82bb0952005c0e38b57045601e4077401f802a001c00280030a06146c00f807b00ba189457d401f802a001c00285030a36008c17d401580c21da4019800700d6001438a80750ac214e435587ef12fa207435986770c2e1fe406d896907d20d9c44380150326007c295850110d100563f783e905ee25f440e86310a5a008400a85f70c8a113c024401f8a721aac3f7881d0cfe007c4af820f03f6266c069401f8a5e14e435586170fde25f40c9895f0912013c08c820c800f018400280750006009428180b7015603bc070801f003226ec003802900a200ac252830d1306033a015c2bf068a0bbc0d8804709e6164411540078522001c17040199436056400c8042803f02ac28d801f00ba1ebc14883b7127208a2012c025000a01d401985350d561fbc1f5804b005a0e444ab802b0ae215bc2858795042e086c02f82411452057c4ea808d01a100b601980050a6a038401686b30cee0b3c3a9807f09020444017402d804a001401682028067000c3a2402d800a038401280750006146c00f80ef0ae2142c3ca81b109ee0bbc023805b104a0be2012c00500060a4415c8007008100563f787ad0fde0fa417b895f132a1fbc31883eb006e10a2002c06100ce001400a8513016e01ac29b86a90fce1df404d88d30059005628185770fbe038c27984f103861ef40124005802a1df40018561006601ac01a85370d5619fc35a85c10d6619dc35487e70d621a3c30b87450ed21dc438a8487022a00141fd80391036189c0a781270a5a28c454385d30a02180c11b816a8073121c3ea86170fde19fc22d80390a5a28c43d88173150e16ac280863905a2299a01cc4870faa185c3f7867f12be162458080f9028e20744be83a6800b121c3a285370d521f9c358868f059e1d4c0a78b19000900d6019877d002a1c54001874500d614dc35586b50b821aa43f380670ed21dc432580350fca1ca4065808500fa2a5c49b40358a2e145422e85810b0a257c141808705e9001632585370d6619dc35485df0fce1aac30b87ef0cfe0b3c3a9882f0c4e25f4002852d150e054c01a4005846a0012019c0670efa000c3a2806f0a6a1aa435987e70cee0e74019401580ce1df40018015016e065426684cf116e00e428988bd005b00b439440398a0613cc278866715f60bea019c5350d5618c40378167046a044c22888830852024c0194035811e120a00ac82900061da43be8561002a00d445e8030806b1df43a28067059e1d4c2c3858d0a5614b403782a500d61c5429c889f14021aac03687ef0c2e08ac4be819302ea140411b86fe802b000c3a28513006a14d435587ef075e04c400a40358a26000c3a280670efa158416787530fca1ca429a80390d621aa435984f9012216f42ef8677006a0ff4313806b0636140426481bd037205940ba81830dfd00e628987450ed212c429a86ab0d621aa4359867f0fde16f42ef867712fa0ff41d5862706361324260816502ea1bfc01d823d067e050c2d58639042100d61488578805b2a5404b80850d31006e09a8752802b0cc426440058f1e190c2ed84870cfe257c332813f00420bdc1bd82e280070184001871500d6001401a8015061e0bec09d85370d56185c4438728802b0f4c0018015003601ac29c86a90bbe1cdc0168752806b00140448003002a1c5403a806b0a0600d419b859103a62a441f980ad035e13d4597886b089a04ec138836301421aac3fe8378806b140c51f81d2805b01d44ef877080370054001871503a62a4443586a90bbe006a011c8cd16b500860fc8104802b001403380c6800b01843b48021000601ac00280750a6e1aac00a855d0046121c3b84015802a1ca2011c9970e290086001806b000a14e435485df03a62a4400dc07513ba272418d806d0d22008200ac01503a60f4c002801b035e002400182b902161e7459783370a422a5c3d08103067a0c2c507822b044a0eb40b68069007204a2010c17b04bd005603081d3000a000c0358a910a6e1aa42ef80148037146c085401580ea277418d861514ba146c0b7803b098100163be801500360cfc001819707a6008402b803f0e52016415581f7116e07fc3e08053090e001402640218d82065c2ac81d3024a01ac54885390d561aa431887e70bbe205c0e08587008a24bc1ff878f0bb600842d4863b007a0c9c259866480430b74213401b800600543be8061032e15640e9806b152214e435487e70bbe28ac04c892f0a262cfc18d831f1126)) (q (ReplayFast.packedGroup 4 0x3c15c839b1186074c19b8107165d001e00d8009000e00340008a3d045a01040284009800e08b40068001005628f40208039008a09c4188892d00a9001e0068009000a12c4003802b00e605ec02640098efa1dc429b86b30d521f9c35a85c10cee1aac403800100121b9a002c00100560f4c002850515920124025804d043a2472004c035023a00540a8400580622b2407f800900a60014507400d80360074008802b001a007c02a8271002d007e015800d003e020415b803d04d10076006802b07a600040e981af02f6027c05781d700860a72006c02300ea0034008c01d0e89003601580230a6a1aac403800d004209c415c891d03a500363b48023002214d403a84fb0ee2121c00687528047008c00085350d561ad42e086b30cee1aa43f38807147a0004373877d023a00540a880350ee1008e0128075005a007601582570a6a00cc43086ab05120a1c3f788070c620fac0118381003a16d432485f900520b64013402d80761d12012c03b007e1d4c3a285350d56201c3f780370d521f9c358868f00461df40178025005900fe015803f15910006000801a805b1da43b884fd0319007e27c801e80030004015800f005a0ae41cd88c3009e09ea016c77d00020b143a94001968200c40418000803300640164053954a00b201cc61f0059) (q (ReplayFast.packedGroup 1 0xac00082b900150006004800700ea0034000802b000a03bc0018505009200e417081e30f39000e15c80191376000c11583370026011a004c0070056) (ReplayFast.packedGroup 0 0x61000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h46 h48 h52 h53 h56 h58 h59 h64 h91 h96 h105 h112 h120 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u27 := (R u91 Z1322 91)
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have u117 := (R (R (R Z4158 u53 53) u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1269,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3501⟩,⟨(R Z522 u67 67),(R u32 Z1492 32),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3778⟩,⟨(R u71 Z721 71),(R Z1716 u2 2),(R (R Z2777 u53 53) u56 56),Z4045⟩,⟨Z951,(R u6 Z1924 6),Z3225,Z4166⟩⟩,⟨⟨(R u70 Z278 70),(R u91 Z1365 91),(R Z2271 u112 112),Z3589⟩,⟨Z580,(R Z1531 u96 96),Z2579,Z3837⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z1760,(R u117 Z2846 117),Z4080⟩,⟨(R (R Z1027 u5 5) u53 53),(R u7 Z1971 7),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R Z1027 u5 5) u53 53)⟩⟩,⟨⟨(R u65 Z399 65),(R u91 Z1403 91),(R Z2376 u112 112),Z3661⟩,⟨(R Z631 u69 69),(R u91 Z1579 91),(R (R Z2641 u113 113) u123 123),Z3875⟩,⟨Z856,Z1800,Z3096,Z4116⟩,⟨(R u70 Z1089 70),Z2005,Z3339,(R u70 Z1089 70)⟩⟩,⟨⟨Z460,Z1451,Z2395,Z3719⟩,⟨(R u70 Z677 70),(R u1 Z1659 1),(R Z2695 u120 120),Z4023⟩,⟨(R Z896 u66 66),Z1851,Z3158,Z4137⟩,⟨(R u71 Z1146 71),(R u121 (R u105 Z2107 105) 121),Z3412,(R u71 Z1146 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1291 u58 58),(R u105 Z2209 105),Z3510⟩,⟨(R Z550 u44 44),(R u32 Z1497 32),(R u57 Z2496 57),Z3784⟩,⟨(R u71 Z729 71),Z1727,(R u117 Z2787 117),Z4051⟩,⟨Z980,(R u70 Z1941 70),(R (R Z3233 u59 59) u64 64),Z980⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u91 Z1373 91) u123 123),(R (R Z2299 u41 41) u46 46),Z3616⟩,⟨(R Z601 u5 5),(R u32 Z1537 32),(R (R Z2588 u113 113) u122 122),Z3858⟩,⟨(R u1 Z798 1),Z1773,(R Z2857 u120 120),(R (R Z4086 u56 56) u120 120)⟩,⟨Z1041,(R u7 Z1977 7),Z3319,Z1041⟩⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R u91 Z1410 91),(R Z2381 u112 112),Z3670⟩,⟨(R u6 Z638 6),(R u32 Z1593 32),(R (R Z2646 u113 113) u123 123),Z3880⟩,⟨(R Z866 u2 2),Z1828,(R (R Z3100 u122 122) u123 123),Z4121⟩,⟨(R u70 Z1097 70),(R (R Z2034 u8 8) u56 56),Z3359,(R u70 Z1097 70)⟩⟩,⟨⟨(R Z471 u66 66),(R (R Z1477 u89 89) u125 125),Z2420,Z3735⟩,⟨(R u7 Z688 7),(R u105 (R u65 Z1675 65) 105),(R u117 Z2729 117),Z4029⟩,⟨Z911,(R u117 Z1881 117),(R (R Z3182 u46 46) u64 64),(R (R Z4149 u56 56) u120 120)⟩,⟨(R u71 Z1153 71),(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3424,(R u71 Z1153 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R Z1295 u58 58),Z2257,Z3521⟩,⟨Z562,Z1514,(R Z2511 u53 53),Z3791⟩,⟨Z739,Z1736,(R Z2805 u120 120),Z4056⟩,⟨Z992,(R u70 Z1949 70),Z3246,Z992⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u32 Z1387 32),Z2311,Z3629⟩,⟨Z612,Z1549,Z2594,Z3862⟩,⟨Z814,Z1780,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z4102⟩,⟨(R Z1051 u69 69),(R u71 Z1993 71),Z3324,(R Z1051 u69 69)⟩⟩,⟨⟨Z437,Z1417,(R u48 Z2385 48),Z3707⟩,⟨(R u70 Z661 70),(R (R u32 Z1612 32) u64 64),Z2681,Z3885⟩,⟨Z878,Z1839,(R Z3104 u122 122),Z4126⟩,⟨(R u70 Z1103 70),(R (R (R Z2063 u72 72) u112 112) u120 120),Z3376,(R u70 Z1103 70)⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z1481,Z2427,Z3758⟩,⟨(R u7 Z700 7),Z1693,(R (R u117 (R Z2747 u113 113) 117) u125 125),Z4034⟩,⟨(R u91 Z929 91),(R u117 Z1892 117),Z3199,(R (R Z4154 u56 56) u120 120)⟩,⟨(R u32 Z1168 32),(R u105 Z2147 105),Z3439,(R u32 Z1168 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z1319 u89 89) u122 122),Z2264,Z3566⟩,⟨Z576,Z1526,(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨(R u48 Z752 48),(R Z1744 u66 66),(R (R Z2829 u53 53) u56 56),Z4061⟩,⟨Z1001,(R u7 Z1962 7),(R (R Z3260 u123 123) u125 125),Z1001⟩⟩,⟨⟨(R u1 Z376 1),Z1391,Z2363,Z3644⟩,⟨Z622,(R u91 Z1573 91),(R (R Z2616 u52 52) u59 59),Z3868⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1794 u67 67),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4111⟩,⟨(R u6 Z1073 6),(R u71 Z2000 71),Z3331,(R u6 Z1073 6)⟩⟩,⟨⟨Z450,Z1434,(R u48 Z2389 48),Z3713⟩,⟨(R u70 Z670 70),(R u1 Z1647 1),Z2688,Z4018⟩,⟨Z886,Z1847,(R u57 Z3117 57),Z4131⟩,⟨(R u7 Z1129 7),(R u121 (R u105 Z2100 105) 121),Z3384,(R u7 Z1129 7)⟩⟩,⟨⟨(R u91 Z510 91),Z1487,(R Z2432 u112 112),Z3763⟩,⟨(R u7 Z706 7),Z1704,Z2753,Z4039⟩,⟨Z937,(R u6 Z1912 6),(R (R Z3206 u122 122) u125 125),(R (R Z4162 u56 56) u120 120)⟩,⟨(R u57 Z1225 57),(R Z2169 u122 122),Z3446,(R u57 Z1225 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1275,(R u105 Z2197 105),Z3505⟩,⟨Z527,(R u32 Z1493 32),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3780⟩,⟨(R u71 Z723 71),Z1720,(R u117 Z2784 117),Z4046⟩,⟨(R Z973 u52 52),(R u70 Z1935 70),Z3227,Z4167⟩⟩,⟨⟨(R u70 Z279 70),(R (R u91 (R Z1370 u89 89) 91) u123 123),(R Z2272 u112 112),Z3591⟩,⟨Z590,(R Z1533 u96 96),Z2580,Z3840⟩,⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z1763,(R u117 Z2847 117),Z4081⟩,⟨Z1035,(R u7 Z1973 7),(R (R (R Z3316 u96 96) u112 112) u120 120),Z1035⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R u91 Z1404 91),(R Z2377 u112 112),Z3663⟩,⟨(R Z632 u69 69),(R Z1584 u96 96),(R (R Z2642 u113 113) u123 123),Z3876⟩,⟨Z858,(R (R Z1823 u44 44) u52 52),Z3097,Z4117⟩,⟨(R u70 Z1091 70),Z2011,Z3341,(R u70 Z1091 70)⟩⟩,⟨⟨Z463,Z1454,Z2398,Z3721⟩,⟨(R u70 Z679 70),(R Z1661 u41 41),(R Z2696 u120 120),Z4025⟩,⟨(R Z897 u66 66),Z1852,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4138⟩,⟨(R u71 Z1148 71),(R u121 (R u105 Z2109 105) 121),Z3413,(R u71 Z1148 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1292 u58 58),Z2214,Z3512⟩,⟨(R Z552 u44 44),Z1500,(R u57 Z2497 57),Z3786⟩,⟨(R u71 Z730 71),Z1730,(R u117 Z2788 117),Z4052⟩,⟨Z981,(R u70 Z1944 70),(R (R Z3234 u59 59) u64 64),Z981⟩⟩,⟨⟨(R u71 Z311 71),(R (R u91 (R Z1374 u89 89) 91) u123 123),(R (R Z2301 u41 41) u46 46),Z3619⟩,⟨(R Z602 u5 5),(R u32 Z1538 32),(R (R Z2589 u113 113) u122 122),Z3859⟩,⟨(R u1 Z802 1),Z1775,(R u57 Z2923 57),Z4087⟩,⟨(R u117 Z1043 117),(R u7 Z1978 7),Z3320,(R u117 Z1043 117)⟩⟩,⟨⟨Z421,(R u91 Z1411 91),Z2382,Z3689⟩,⟨(R u6 Z644 6),(R u32 Z1599 32),Z2675,Z3881⟩,⟨Z873,Z1834,(R (R Z3101 u122 122) u123 123),Z4122⟩,⟨(R u70 Z1099 70),Z2038,Z3372,(R u70 Z1099 70)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1478 u125 125),Z2422,Z3737⟩,⟨(R u7 Z691 7),(R u65 Z1679 65),(R u117 Z2730 117),Z4030⟩,⟨(R (R Z919 u3 3) u27 27),(R u117 Z1884 117),(R (R Z3183 u46 46) u58 58),Z4150⟩,⟨(R u71 Z1155 71),(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3425,(R u71 Z1155 71)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1306,Z2258,Z3522⟩,⟨Z568,Z1516,Z2541,Z3816⟩,⟨(R u32 Z745 32),(R Z1741 u66 66),Z2806,Z4057⟩,⟨Z993,(R u70 Z1950 70),Z3247,Z993⟩⟩,⟨⟨Z368,(R u32 Z1388 32),(R u105 Z2320 105),Z3632⟩,⟨Z616,Z1550,Z2606,Z3863⟩,⟨(R u65 Z821 65),Z1784,Z3052,Z4103⟩,⟨Z1057,(R u71 Z1994 71),Z3325,Z1057⟩⟩,⟨⟨Z440,Z1421,(R u48 Z2386 48),Z3708⟩,⟨(R u70 Z664 70),(R (R u32 Z1613 32) u64 64),Z2682,Z3886⟩,⟨Z880,Z1840,(R u57 Z3106 57),(R (R Z4128 u56 56) u120 120)⟩,⟨Z1110,(R u121 (R u105 Z2093 105) 121),Z3378,Z1110⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u32 Z1482 32),(R Z2429 u112 112),Z3759⟩,⟨(R u7 Z701 7),Z1695,(R (R u117 (R Z2748 u113 113) 117) u125 125),Z4036⟩,⟨Z931,(R u117 Z1895 117),Z3200,Z4155⟩,⟨(R u32 Z1174 32),(R u105 Z2148 105),Z3441,(R u32 Z1174 32)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z1320 u89 89) u122 122),Z2265,Z3568⟩,⟨Z577,(R Z1528 u96 96),(R (R Z2563 u52 52) u58 58),Z3830⟩,⟨(R u48 (R u32 Z755 32) 48),Z1746,(R u117 Z2843 117),Z4062⟩,⟨Z1002,(R u7 Z1965 7),(R (R Z3263 u123 123) u125 125),Z1002⟩⟩,⟨⟨(R u1 Z379 1),(R u32 Z1392 32),Z2365,Z3645⟩,⟨Z625,Z1575,(R (R Z2618 u52 52) u59 59),Z3870⟩,⟨Z845,(R Z1795 u67 67),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4112⟩,⟨(R u6 Z1074 6),(R u71 Z2002 71),Z3333,(R u6 Z1074 6)⟩⟩,⟨⟨Z453,Z1440,(R u48 Z2390 48),Z3715⟩,⟨(R u70 Z673 70),(R u1 Z1650 1),Z2689,Z4020⟩,⟨Z889,Z1848,(R u57 Z3118 57),Z4133⟩,⟨(R u7 Z1130 7),(R u121 (R u105 Z2102 105) 121),Z3385,(R u7 Z1130 7)⟩⟩,⟨⟨(R u91 Z512 91),Z1488,(R Z2433 u112 112),Z3773⟩,⟨Z709,Z1705,Z2770,Z4041⟩,⟨(R u91 Z939 91),(R u6 Z1915 6),(R (R Z3207 u122 122) u125 125),(R (R Z4163 u56 56) u120 120)⟩,⟨(R u57 Z1226 57),Z2170,Z3462,(R u57 Z1226 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1277,(R u105 Z2198 105),Z3508⟩,⟨Z528,(R u32 Z1494 32),(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3782⟩,⟨(R u71 Z726 71),Z1722,(R u117 Z2785 117),Z4047⟩,⟨(R Z975 u52 52),(R u70 Z1938 70),Z3231,(R Z975 u52 52)⟩⟩,⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u91 (R Z1371 u89 89) 91) u123 123),Z2276,Z3613⟩,⟨Z596,Z1534,Z2583,Z3841⟩,⟨Z792,(R Z1768 u3 3),Z2849,Z4083⟩,⟨(R u117 Z1037 117),(R u7 Z1974 7),Z3317,(R u117 Z1037 117)⟩⟩,⟨⟨(R u65 Z405 65),(R u91 Z1405 91),(R Z2378 u112 112),Z3665⟩,⟨Z633,(R u32 Z1588 32),(R (R Z2644 u113 113) u123 123),Z3878⟩,⟨Z860,(R (R Z1825 u44 44) u52 52),Z3098,(R (R Z4119 u56 56) u120 120)⟩,⟨(R u70 Z1093 70),(R u48 Z2016 48),Z3352,(R u70 Z1093 70)⟩⟩,⟨⟨Z466,Z1456,Z2399,Z3722⟩,⟨Z682,(R u65 Z1670 65),(R Z2698 u120 120),Z4026⟩,⟨Z898,(R (R Z1875 u5 5) u53 53),(R (R Z3180 u58 58) u64 64),Z4139⟩,⟨(R u71 Z1150 71),(R u105 Z2112 105),Z3415,(R u71 Z1150 71)⟩⟩⟩,⟨⟨⟨Z141,(R Z1293 u58 58),(R Z2221 u123 123),Z3515⟩,⟨(R Z553 u44 44),Z1512,(R u57 Z2502 57),Z3787⟩,⟨(R u71 Z732 71),Z1731,Z2796,Z4053⟩,⟨Z986,(R u70 Z1946 70),(R (R Z3236 u59 59) u64 64),Z986⟩⟩,⟨⟨(R u71 Z312 71),Z1375,(R Z2302 u41 41),Z3620⟩,⟨Z609,(R u32 Z1543 32),(R (R Z2591 u113 113) u122 122),Z3860⟩,⟨(R u1 Z806 1),Z1777,(R u57 Z2925 57),Z4088⟩,⟨(R u117 Z1045 117),(R u71 Z1988 71),Z3321,(R u117 Z1045 117)⟩⟩,⟨⟨Z424,Z1415,(R u48 Z2383 48),Z3690⟩,⟨(R u6 Z647 6),(R (R u32 Z1609 32) u64 64),Z2676,Z3882⟩,⟨Z875,Z1835,(R (R Z3102 u122 122) u123 123),Z4123⟩,⟨(R u70 Z1100 70),(R (R (R Z2061 u72 72) u112 112) u120 120),Z3373,(R u70 Z1100 70)⟩⟩,⟨⟨Z474,(R (R Z1479 u89 89) u125 125),Z2424,Z3739⟩,⟨(R u7 Z694 7),(R u105 (R u65 Z1681 65) 105),(R u117 Z2736 117),Z4031⟩,⟨(R u91 Z926 91),(R u117 Z1886 117),(R (R (R Z3184 u46 46) u58 58) u64 64),Z4151⟩,⟨(R u71 Z1156 71),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3427,(R u71 Z1156 71)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1317 u89 89) u122 122),Z2259,Z3563⟩,⟨Z574,Z1517,Z2547,Z3817⟩,⟨(R u48 Z746 48),(R Z1742 u66 66),Z2823,(R (R Z4059 u56 56) u120 120)⟩,⟨Z998,(R u70 Z1951 70),(R (R Z3258 u123 123) u125 125),Z998⟩⟩,⟨⟨(R u1 Z370 1),Z1389,(R Z2326 u125 125),Z3641⟩,⟨Z618,(R u91 Z1571 91),Z2613,Z3864⟩,⟨(R u65 Z824 65),Z1786,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4104⟩,⟨(R u6 Z1067 6),(R u71 Z1997 71),Z3327,(R u6 Z1067 6)⟩⟩,⟨⟨(R Z442 u2 2),(R Z1427 u96 96),(R u48 Z2387 48),Z3710⟩,⟨(R u70 Z667 70),Z1640,Z2683,Z4015⟩,⟨Z882,Z1843,(R u57 Z3111 57),Z4129⟩,⟨(R u7 Z1126 7),(R u121 (R u105 Z2096 105) 121),Z3380,(R u7 Z1126 7)⟩⟩,⟨⟨(R u91 Z503 91),(R u32 Z1485 32),(R Z2430 u112 112),Z3760⟩,⟨(R u7 Z703 7),Z1698,(R (R u117 (R Z2751 u113 113) 117) u125 125),Z4037⟩,⟨(R u91 Z933 91),(R Z1900 u69 69),Z3204,Z4156⟩,⟨(R (R (R Z1213 u72 72) u96 96) u120 120),(R u105 Z2150 105),Z3443,(R (R (R Z1213 u72 72) u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u91 Z1353 91),Z2269,Z3569⟩,⟨Z578,(R Z1529 u96 96),(R (R Z2565 u52 52) u58 58),Z3833⟩,⟨(R u48 (R u32 Z758 32) 48),Z1751,(R u117 Z2844 117),Z4078⟩,⟨Z1003,(R u7 Z1967 7),Z3291,Z1003⟩⟩,⟨⟨(R u1 Z382 1),(R u32 Z1393 32),Z2372,Z3651⟩,⟨(R Z627 u69 69),Z1576,Z2627,Z3873⟩,⟨Z847,(R Z1798 u67 67),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4113⟩,⟨(R u6 Z1076 6),(R u71 Z2003 71),Z3335,(R u6 Z1076 6)⟩⟩,⟨⟨Z457,Z1449,(R u48 Z2392 48),Z3716⟩,⟨(R u70 Z674 70),(R u1 Z1653 1),Z2693,Z4021⟩,⟨(R Z892 u66 66),Z1849,(R u57 Z3124 57),Z4134⟩,⟨(R u71 Z1142 71),(R u121 (R u105 Z2104 105) 121),Z3386,(R u71 Z1142 71)⟩⟩,⟨⟨(R u91 Z516 91),Z1490,(R u48 Z2444 48),Z3775⟩,⟨(R u71 Z717 71),Z1707,Z2771,Z4042⟩,⟨(R u91 Z942 91),(R u6 Z1918 6),(R (R Z3209 u122 122) u125 125),(R (R Z4164 u56 56) u120 120)⟩,⟨(R u57 Z1234 57),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3479,(R u57 Z1234 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1286,(R u105 Z2200 105),Z3509⟩,⟨Z539,(R u32 Z1496 32),(R u57 Z2490 57),Z3783⟩,⟨(R u71 Z727 71),Z1725,(R u117 Z2786 117),Z4049⟩,⟨(R Z977 u52 52),(R u70 Z1940 70),(R (R Z3232 u59 59) u64 64),(R Z977 u52 52)⟩⟩,⟨⟨(R u7 Z296 7),(R (R u91 (R Z1372 u89 89) 91) u123 123),(R (R Z2297 u41 41) u46 46),Z3615⟩,⟨Z599,(R u32 Z1536 32),Z2586,Z3854⟩,⟨(R u1 Z795 1),(R Z1769 u3 3),Z2850,Z4084⟩,⟨(R u117 Z1039 117),(R u7 Z1976 7),Z3318,(R u117 Z1039 117)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R u91 Z1409 91),(R Z2379 u112 112),Z3666⟩,⟨(R u6 Z635 6),(R u32 Z1590 32),(R Z2645 u123 123),Z3879⟩,⟨Z863,Z1827,(R (R Z3099 u122 122) u123 123),Z4120⟩,⟨(R u70 Z1095 70),(R u48 Z2022 48),Z3353,(R u70 Z1095 70)⟩⟩,⟨⟨(R Z469 u66 66),(R (R Z1476 u89 89) u125 125),Z2401,Z3733⟩,⟨Z686,(R u65 Z1673 65),(R Z2699 u120 120),(R (R Z4028 u56 56) u120 120)⟩,⟨Z902,(R (R Z1876 u5 5) u53 53),(R (R (R Z3181 u46 46) u58 58) u64 64),Z4147⟩,⟨(R u71 Z1152 71),Z2117,Z3417,(R u71 Z1152 71)⟩⟩⟩,⟨⟨⟨Z161,(R Z1294 u58 58),Z2252,Z3517⟩,⟨Z557,Z1513,(R u57 Z2503 57),Z3789⟩,⟨Z735,Z1733,Z2797,Z4054⟩,⟨Z987,(R u70 Z1947 70),Z3245,Z987⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1386 32),(R u105 Z2307 105),Z3623⟩,⟨Z610,(R u32 Z1544 32),(R (R Z2592 u113 113) u122 122),Z3861⟩,⟨(R u1 Z811 1),Z1778,(R u57 Z2927 57),Z4089⟩,⟨(R u117 Z1048 117),(R u71 Z1991 71),Z3323,(R u117 Z1048 117)⟩⟩,⟨⟨Z431,Z1416,(R u48 Z2384 48),Z3696⟩,⟨(R u6 Z650 6),(R (R u32 Z1610 32) u64 64),Z2677,Z3883⟩,⟨Z876,Z1837,(R Z3103 u123 123),Z4125⟩,⟨(R u70 Z1102 70),(R (R (R Z2062 u72 72) u112 112) u120 120),Z3375,(R u70 Z1102 70)⟩⟩,⟨⟨Z481,(R (R Z1480 u89 89) u125 125),Z2425,Z3756⟩,⟨(R u7 Z697 7),(R u105 (R u65 Z1684 65) 105),(R u117 Z2742 117),Z4032⟩,⟨Z928,(R u117 Z1890 117),Z3198,Z4152⟩,⟨Z1163,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3437,Z1163⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z1318 u89 89) u122 122),Z2263,Z3564⟩,⟨Z575,Z1525,Z2551,Z3823⟩,⟨(R u48 (R u32 Z749 32) 48),(R Z1743 u66 66),Z2824,Z4060⟩,⟨Z999,Z1952,(R (R Z3259 u123 123) u125 125),Z999⟩⟩,⟨⟨(R u1 Z373 1),Z1390,Z2361,Z3642⟩,⟨Z619,(R u91 Z1572 91),(R (R Z2615 u52 52) u59 59),Z3866⟩,⟨(R u65 Z830 65),Z1789,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4109 u56 56) u120 120)⟩,⟨(R u6 Z1069 6),(R u71 Z1999 71),Z3328,(R u6 Z1069 6)⟩⟩,⟨⟨(R Z443 u2 2),Z1428,(R u48 Z2388 48),Z3712⟩,⟨(R u70 Z668 70),(R u1 Z1644 1),Z2687,Z4016⟩,⟨Z884,Z1846,(R u57 Z3112 57),Z4130⟩,⟨(R u7 Z1127 7),(R u121 (R u105 Z2098 105) 121),Z3382,(R u7 Z1127 7)⟩⟩,⟨⟨(R u91 Z506 91),Z1486,(R Z2431 u112 112),Z3762⟩,⟨(R u7 Z704 7),Z1701,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z4038⟩,⟨(R u91 Z935 91),(R u6 Z1909 6),(R (R Z3205 u122 122) u125 125),Z4157⟩,⟨(R u57 Z1223 57),Z2161,Z3445,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u91 Z1356 91),(R Z2270 u112 112),Z3570⟩,⟨Z579,(R Z1530 u96 96),(R (R Z2567 u52 52) u58 58),Z3835⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z1754,(R u117 Z2845 117),Z4079⟩,⟨Z1004,(R u7 Z1968 7),(R (R (R Z3314 u96 96) u112 112) u120 120),Z1004⟩⟩,⟨⟨(R u65 Z396 65),(R u32 Z1394 32),Z2374,Z3656⟩,⟨(R Z628 u69 69),(R u91 Z1578 91),Z2630,Z3874⟩,⟨Z854,Z1799,Z3095,Z4114⟩,⟨(R u6 Z1077 6),(R u71 Z2004 71),Z3337,(R u6 Z1077 6)⟩⟩,⟨⟨Z459,Z1450,Z2394,Z3718⟩,⟨(R u70 Z676 70),(R u1 Z1656 1),(R Z2694 u120 120),Z4022⟩,⟨(R Z894 u66 66),Z1850,(R Z3129 u53 53),(R (R Z4136 u56 56) u120 120)⟩,⟨(R u71 Z1144 71),(R u121 (R u105 Z2106 105) 121),Z3390,(R u71 Z1144 71)⟩⟩,⟨⟨(R u91 Z519 91),Z1491,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3776⟩,⟨(R u71 Z720 71),Z1710,(R (R Z2776 u53 53) u56 56),(R (R Z4044 u56 56) u120 120)⟩,⟨(R Z947 u67 67),(R u6 Z1921 6),Z3211,Z4165⟩,⟨(R u57 Z1235 57),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3491,(R u57 Z1235 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
