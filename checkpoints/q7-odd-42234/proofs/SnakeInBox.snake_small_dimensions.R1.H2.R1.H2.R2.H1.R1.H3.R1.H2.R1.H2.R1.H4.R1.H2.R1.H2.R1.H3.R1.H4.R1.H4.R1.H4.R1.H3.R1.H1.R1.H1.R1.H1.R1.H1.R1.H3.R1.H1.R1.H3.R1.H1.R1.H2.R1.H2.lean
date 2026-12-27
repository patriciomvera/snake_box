import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2471399 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304157634784) (lf 155655) (lf 155655)) (node (lf 11476967587) (lf 14630469639) (lf 11476967587) (lf 11476967587)) (lf 139100906021021) (lf 122610379350171)) (node (node (lf 1695889) (lf 3375401) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 117659824472116) (lf 128104984289417) (lf 128104984289417)) (lf 11953832472922519257092) (lf 6376087639)) (node (node (lf 2080579607) (lf 3391829) (lf 2080579607) (lf 2080579607)) (lf 11745452199) (lf 14832738507) (lf 56631493189671)) (node (node (lf 4093911069) (lf 3375485) (lf 4093911069) (lf 4093911069)) (lf 3825639449) (lf 1531270608053633044) (lf 131407076245678))) (node (node (node (lf 172037) (lf 3178761) (lf 172037) (lf 172037)) (node (lf 12148056227) (lf 12080021521) (lf 12148056227) (lf 12148056227)) (lf 516127) (lf 53332555816989)) (node (node (lf 1712273) (lf 3260721) (lf 1712273) (lf 1712273)) (node (lf 10994736881380318609451) (lf 14227767368) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 98531217785703672605851654) (lf 1008928926440472734)) (node (node (lf 31337759301653) (lf 3277149) (lf 31337759301653) (lf 31337759301653)) (lf 797232803100295312) (lf 14027448523) (lf 16712016103)) (node (node (lf 8117414157133615939732) (lf 1089543) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 16711622825) (lf 1761367) (lf 3080313))) (node (node (node (lf 1122313) (lf 3358995) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 15704342545) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 12416589985) (lf 105181121517887267174711324)) (node (node (lf 14161207443) (lf 3440955) (lf 14161207443) (lf 14161207443)) (node (lf 1417261) (lf 123159664394326) (lf 1417261) (lf 1417261)) (lf 1477224663142154248) (lf 123710025179297)) (node (node (lf 7969714099905612644488) (lf 3359079) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1482805) (lf 5436448841) (lf 15973834954)) (node (node (lf 14966595743) (lf 14228168788) (lf 14966595743) (lf 14966595743)) (lf 103916399648939) (lf 8191327264458147414166) (lf 8389615707))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (node (lf 89462576903014139050622984) (lf 136349643374616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5570617411) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3227975) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 129207314800843) (lf 7181492323)) (node (node (lf 102814874558611) (lf 3359091) (lf 102814874558611) (lf 102814874558611)) (lf 846777897163571348) (lf 6107586579) (lf 7449960495)) (node (node (lf 15100813471) (lf 1105937) (lf 15100813471) (lf 15100813471)) (lf 68723570860077) (lf 1008925627905638552) (lf 140754468700348)))) (node (node (node (node (lf 548883) (lf 3219847) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 15435874311) (lf 12013887651) (lf 12013887651)) (lf 16980091053) (lf 122610245066907)) (node (node (lf 1433759) (lf 3506473) (lf 1433759) (lf 1433759)) (node (lf 8560118005452542083208) (lf 128654940913716) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 14295802051) (lf 6376054815)) (node (node (lf 5838725143) (lf 3539285) (lf 5838725143) (lf 5838725143)) (lf 16040452263) (lf 990906280989769924) (lf 1612345298024710182)) (node (node (lf 6241624093) (lf 3473789) (lf 6241624093) (lf 6241624093)) (lf 8120639513) (lf 119311307530437) (lf 663601))) (node (node (node (lf 1220741) (lf 3178765) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 589841) (lf 12148121765) (lf 12148121765)) (lf 12819341497) (lf 68725718605901)) (node (node (lf 3422724115) (lf 3424565) (lf 3422724115) (lf 3422724115)) (node (lf 102815948431523) (lf 15435874376) (lf 102815948431523) (lf 102815948431523)) (lf 127008023044291) (lf 53332690051105)) (node (node (lf 10330428900450345598996) (lf 3342687) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 3557187619) (lf 13893198023) (lf 136355080093864)) (node (node (lf 4228128799) (lf 1187973) (lf 4228128799) (lf 4228128799)) (lf 1531963) (lf 52232641372183) (lf 25233924152))) (node (node (node (lf 79791760605864921497911300) (lf 3277077) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 16912449553) (lf 127005338427555) (lf 127005338427555)) (lf 855787295642878112) (lf 123709890977949)) (node (node (lf 1220629) (lf 3195197) (lf 1220629) (lf 1220629)) (node (lf 3288703013) (lf 138552827412566) (lf 3288703013) (lf 3288703013)) (lf 58829979639883) (lf 141302345474257)) (node (node (lf 7969822190145161560200) (lf 3506535) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 123709085573325) (lf 130857655943338)) (node (node (lf 12819095703) (lf 14630821978) (lf 12819095703) (lf 12819095703)) (lf 105015911276699) (lf 999917328870719638) (lf 1007675))) (node (node (node (lf 918828892453732484) (lf 3178785) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 10920724719606218145800) (lf 11274879016) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 13356277955) (lf 9298167940976811278492)) (node (node (lf 117110136283283) (lf 3424585) (lf 117110136283283) (lf 117110136283283)) (lf 7449485359) (lf 1679437) (lf 7181459491)) (node (node (lf 120407194820755) (lf 3506547) (lf 120407194820755) (lf 120407194820755)) (lf 4228325415) (lf 14295916739) (lf 909391)) (node (node (lf 8264866511433774596240) (lf 11274616839) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 11658617006051033448476) (lf 1794139) (lf 8255299647)))) (node (node (node (node (lf 1335431) (lf 3326211) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 16643981319) (lf 29140078370853) (lf 29140078370853)) (lf 9298010295745849426076) (lf 999920078253867162)) (node (node (lf 1187857) (lf 3244331) (lf 1187857) (lf 1187857)) (node (lf 32438747504683) (lf 116560715481146) (lf 32438747504683) (lf 32438747504683)) (lf 47833655337027) (lf 123710025195679)) (node (node (lf 118208171532435) (lf 3473751) (lf 118208171532435) (lf 118208171532435)) (lf 3288719405) (lf 6376005711) (lf 131407277777063)) (node (node (lf 12684861595) (lf 3383707) (lf 12684861595) (lf 12684861595)) (lf 66524279021593) (lf 121510599237781) (lf 1007667))) (node (node (node (lf 73735) (lf 3293453) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 14362001425) (lf 56627600613411) (lf 56627600613411)) (lf 17248542905) (lf 53332555767837)) (node (node (lf 5570256915) (lf 3359031) (lf 5570256915) (lf 5570256915)) (node (lf 129204361715875) (lf 117661971955796) (lf 129204361715875) (lf 129204361715875)) (lf 1035945575395639430) (lf 1585320401457348640)) (node (node (lf 88520954929301) (lf 3473761) (lf 88520954929301) (lf 88520954929301)) (lf 417811) (lf 16040714439) (lf 7449960491)) (node (node (lf 6375596059) (lf 11275378728) (lf 6375596059) (lf 6375596059)) (lf 94905178124558541550665770) (lf 1540282755446259734) (lf 136904835801273))) (node (node (node (lf 368657) (lf 3375385) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 102264782405656) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 1153025970560958624) (lf 139103053766861)) (node (node (lf 46732801122323) (lf 3547567) (lf 46732801122323) (lf 46732801122323)) (node (lf 499757) (lf 136354072559706) (lf 499757) (lf 499757)) (lf 113813212455107) (lf 123709622460577)) (node (node (lf 32437673615379) (lf 3309933) (lf 32437673615379) (lf 32437673615379)) (lf 11363464594523139899412) (lf 5839167571) (lf 8389484621)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 855787295844221082) (lf 136904298930391) (lf 2072701))) (node (node (node (lf 385031) (lf 3359011) (lf 385031) (lf 385031)) (node (lf 97318121824393) (lf 123156577386536) (lf 97318121824393) (lf 97318121824393)) (lf 14161600707) (lf 53332690034775)) (node (node (lf 117110136348821) (lf 3162443) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 5436448837) (lf 1900708)) (node (node (lf 981871590655615122) (lf 3408249) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228177943) (lf 14430134419) (lf 7449960495)) (node (node (lf 3422855203) (lf 12482723847) (lf 3422855203) (lf 3422855203)) (lf 12685107381) (lf 50033349713947) (lf 210014909087806)))) (node (node (node (node (lf 1597603) (lf 3482023) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 10200743953) (lf 99517145063587) (lf 99517145063587)) (lf 516155) (lf 1810525)) (node (node (lf 663569) (lf 3522863) (lf 663569) (lf 663569)) (node (lf 58827831894059) (lf 126456320278586) (lf 58827831894059) (lf 58827831894059)) (lf 56630687899719) (lf 122610245099679)) (node (node (lf 963857191810515078) (lf 3391835) (lf 963857191810515078) (lf 963857191810515078)) (lf 97318524526761) (lf 7449731147) (lf 1071984270166769830)) (node (node (lf 14832378013) (lf 3506559) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 990910679573217428) (lf 1666398938913718322))) (node (node (node (lf 1122439) (lf 3244303) (lf 1122439) (lf 1122439)) (node (lf 3154436131) (lf 15033171985) (lf 3154436131) (lf 3154436131)) (lf 17248526521) (lf 68725718556701)) (node (node (lf 12013707411) (lf 3506487) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1477224663142154308) (lf 123710025212121)) (node (node (lf 119307817394327) (lf 3195235) (lf 119307817394327) (lf 119307817394327)) (lf 12148170899) (lf 53331750412361) (lf 61030076801099)) (node (node (lf 86441664369572614550798358) (lf 12483338298) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124557991190806554) (lf 122610110881943) (lf 136904768684216))) (node (node (node (lf 630813) (lf 3490073) (lf 630813) (lf 630813)) (node (lf 31339370061863) (lf 119856968712216) (lf 31339370061863) (lf 31339370061863)) (lf 5033730115) (lf 123709890928797)) (node (node (lf 46732801187861) (lf 3227973) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 136354475212896) (lf 11879686309) (lf 11879686309)) (lf 129206375243971) (lf 9445746397716005191840)) (node (node (lf 10404368998033204142098) (lf 3441009) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 99517816152213) (lf 6107619411) (lf 1639378441197944876)) (node (node (lf 10625473221738958618640) (lf 16644087928) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 1548349) (lf 123709622493337) (lf 1711436586065559612))) (node (node (node (lf 647215) (lf 3227941) (lf 647215) (lf 647215)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 42336097181763) (lf 6510338135)) (node (node (lf 7822230220957885309060) (lf 3211601) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702699) (lf 630853) (lf 15570862244)) (node (node (lf 1946378261) (lf 3506553) (lf 1946378261) (lf 1946378261)) (lf 1396149973103722518) (lf 51132995624981) (lf 131407411994799)) (node (node (lf 6644097059) (lf 14227767303) (lf 6644097059) (lf 6644097059)) (lf 103916399665325) (lf 104576584816600607743361050) (lf 141304224751841))))) (node (node (node (node (node (lf 286727) (lf 3162371) (lf 286727) (lf 286727)) (node (lf 12013838499) (lf 14630838362) (lf 12013838499) (lf 12013838499)) (lf 12685058221) (lf 121510733439131)) (node (node (lf 1302663) (lf 3408169) (lf 1302663) (lf 1302663)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11953868503918561476612) (lf 6376087631)) (node (node (lf 47830836387863) (lf 3424597) (lf 47830836387863) (lf 47830836387863)) (lf 12819226795) (lf 14027432133) (lf 61029808136231)) (node (node (lf 6241394717) (lf 3391869) (lf 6241394717) (lf 6241394717)) (lf 8120639541) (lf 12544200348022960848916) (lf 909393))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 12080783412) (lf 99517413531813) (lf 99517413531813)) (lf 12819325103) (lf 51133398294605)) (node (node (lf 1204243) (lf 3309873) (lf 1204243) (lf 1204243)) (node (lf 10994736881380184383522) (lf 14362001480) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 98531217821735768159698950) (lf 1004422578034032798)) (node (node (lf 18143619768329) (lf 3342685) (lf 18143619768329) (lf 18143619768329)) (lf 1466419) (lf 14027448519) (lf 15638257833)) (node (node (lf 1302559) (lf 139269) (lf 1302559) (lf 1302559)) (lf 16711622809) (lf 52232641470535) (lf 25233924152))) (node (node (node (lf 40134926082057) (lf 3522835) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 15704662122) (lf 96218610196643) (lf 96218610196643)) (lf 17248493745) (lf 123709890978005)) (node (node (lf 12013756563) (lf 3506491) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 126458199326806) (lf 3020251173) (lf 3020251173)) (lf 1477224663142137864) (lf 141302345490593)) (node (node (lf 7969822190145161576596) (lf 3408231) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 33538661834789) (lf 6510223437) (lf 15973834922)) (node (node (lf 10671579287) (lf 14362001413) (lf 10671579287) (lf 10671579287)) (lf 103916399648923) (lf 999917878962176150) (lf 8389615675))) (node (node (node (lf 1417373) (lf 3277083) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145828) (lf 138548666662936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 6644359235) (lf 9298167940976811344076)) (node (node (lf 99516071190675) (lf 3342663) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 129207314768067) (lf 6913024067)) (node (node (lf 120407060603027) (lf 3391859) (lf 120407060603027) (lf 120407060603027)) (lf 828761849185206420) (lf 102157552558725185994768402) (lf 909415)) (node (node (lf 10805813401) (lf 1187975) (lf 10805813401) (lf 10805813401)) (lf 68723570860061) (lf 1117012018962530456) (lf 140754468700348)))) (node (node (node (node (lf 548899) (lf 3227907) (lf 548899) (lf 548899)) (node (lf 801734203301724323) (lf 15436144742) (lf 801734203301724323) (lf 801734203301724323)) (lf 16980091037) (lf 122610245001371)) (node (node (lf 1695903) (lf 3522857) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034123400) (lf 136351522422836) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14295867589) (lf 105784551419033653416149022)) (node (node (lf 84023517438318590189256710) (lf 3359063) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16040583343) (lf 1695823) (lf 1612349146650951718)) (node (node (lf 85837127663781805736280084) (lf 3506557) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339638497305) (lf 121510330785989) (lf 202317522141232))) (node (node (node (lf 1351813) (lf 3195149) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 1187912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819341473) (lf 68725718605853)) (node (node (lf 5570207763) (lf 3473717) (lf 5570207763) (lf 5570207763)) (node (lf 129204227498147) (lf 15704342600) (lf 129204227498147) (lf 129204227498147)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 10330428896601853558792) (lf 3375457) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 3557187603) (lf 14966972619) (lf 1925227)) (node (node (lf 6375612447) (lf 10200743941) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 1540282755446358086) (lf 141303956185305))) (node (node (node (lf 684626317392527492) (lf 3211543) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 783718705347707014) (lf 16912621692) (lf 783718705347707014) (lf 783718705347707014)) (lf 1153025970829459632) (lf 121510733455565)) (node (node (lf 29138736029715) (lf 3277117) (lf 29138736029715) (lf 29138736029715)) (node (lf 401453) (lf 123159932829786) (lf 401453) (lf 401453)) (lf 58829979607107) (lf 123709890896033)) (node (node (lf 1269787) (lf 3539303) (lf 1269787) (lf 1269787)) (lf 11363464596172608782372) (lf 114912791199888) (lf 1024107)) (node (node (lf 14966579351) (lf 15033171973) (lf 14966579351) (lf 14966579351)) (lf 105015911211163) (lf 123709622509781) (lf 8255266907))) (node (node (node (lf 253969) (lf 3211553) (lf 253969) (lf 253969)) (node (lf 10920724719606218129416) (lf 116559507521576) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 13624713411) (lf 9298154428528259072156)) (node (node (lf 99516339658901) (lf 3457353) (lf 99516339658901) (lf 99516339658901)) (lf 3154468903) (lf 5436448843) (lf 13060772241828601151522)) (node (node (lf 120409073901723) (lf 3539315) (lf 120409073901723) (lf 120409073901723)) (lf 4228325399) (lf 14295916691) (lf 909359)) (node (node (lf 1335331) (lf 11275395112) (lf 1335331) (lf 1335331)) (lf 11658900734477227950124) (lf 52233044189267) (lf 8255168575)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (node (lf 10773096719422698307588) (lf 16644104312) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 1564735) (lf 999920078253801626)) (node (node (lf 139273) (lf 3260715) (lf 139273) (lf 139273)) (node (lf 32438613270563) (lf 117660227125306) (lf 32438613270563) (lf 32438613270563)) (lf 56629748359235) (lf 123710025162959)) (node (node (lf 711652314142883974) (lf 3490135) (lf 711652314142883974) (lf 711652314142883974)) (lf 3288719401) (lf 7449747535) (lf 128108608413863)) (node (node (lf 14832345243) (lf 3408255) (lf 14832345243) (lf 14832345243)) (lf 12416622761) (lf 119311307415701) (lf 811091))) (node (node (node (lf 188423) (lf 3326221) (lf 188423) (lf 188423)) (node (lf 3154452519) (lf 14362484822) (lf 3154452519) (lf 3154452519)) (lf 17248542897) (lf 68725987057741)) (node (node (lf 82814444134824463330082835) (lf 3408183) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 1035945575865442438) (lf 12986944728738600452128)) (node (node (lf 84122774184073) (lf 3490145) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 16040845519) (lf 7181459531)) (node (node (lf 4228112407) (lf 12080021509) (lf 4228112407) (lf 4228112407)) (lf 94905178124558541550665754) (lf 12617996332616565440534) (lf 140754200363224))) (node (node (node (lf 630801) (lf 3408153) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 10201137176) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1153024871049330848) (lf 139103053766813)) (node (node (lf 29139004497941) (lf 3359043) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 138553095848026) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 141302345441441)) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (lf 11363464596172608667668) (lf 6107603027) (lf 8389484589)) (node (node (lf 53328528793629) (lf 15704342533) (lf 53328528793629) (lf 53328528793629)) (lf 855787295844155546) (lf 123709622509721) (lf 8389615709))) (node (node (node (lf 647175) (lf 3522851) (lf 647175) (lf 647175)) (node (lf 128104984289447) (lf 126455112319016) (lf 128104984289447) (lf 128104984289447)) (lf 14161633475) (lf 53332690034767)) (node (node (lf 6641530511650192507012) (lf 3195211) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 7449468967) (lf 6241787981) (lf 15570862244)) (node (node (lf 981886983818403986) (lf 3424633) (lf 981886983818403986) (lf 981886983818403986)) (lf 1396149973103820838) (lf 14698569923) (lf 7449927759)) (node (node (lf 6644080675) (lf 12483354682) (lf 6644080675) (lf 6644080675)) (lf 12685107373) (lf 104576584825608357357961290) (lf 210014908956734)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11342749859) (lf 10201735192) (lf 11342749859) (lf 11342749859)) (lf 4228341807) (lf 53332555817045)) (node (node (lf 1187977) (lf 3178801) (lf 1187977) (lf 1187977)) (node (lf 58827831861283) (lf 128655343566906) (lf 58827831861283) (lf 58827831861283)) (lf 56630687883331) (lf 1008928926708973774)) (node (node (lf 1253401) (lf 3440987) (lf 1253401) (lf 1253401)) (lf 11879702701) (lf 6375989319) (lf 127558852591782)) (node (node (lf 12684861589) (lf 3539327) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 972894631594852500) (lf 1728691))) (node (node (node (lf 1237127) (lf 3260687) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 15033573472) (lf 56628003266595) (lf 56628003266595)) (lf 12685025441) (lf 105181121531399715726983244)) (node (node (lf 14161191059) (lf 3522871) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 136353669906516) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101424440460528091144) (lf 141302345490653)) (node (node (lf 119309428007063) (lf 3228003) (lf 119309428007063) (lf 119309428007063)) (lf 12550824099) (lf 5436465225) (lf 61030076801067)) (node (node (lf 10805829787) (lf 589829) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 119311441649815) (lf 1153058409375531192))) (node (node (node (lf 9887797121271134814212) (lf 3522841) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663433) (lf 123155503644696) (lf 26940786663433) (lf 26940786663433)) (lf 5570601027) (lf 139103322218701)) (node (node (lf 83417800140907063963435012) (lf 3342661) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 138553498501216) (lf 12685025453) (lf 12685025453)) (lf 129207314784459) (lf 9445746397716005126304)) (node (node (lf 10404369013426501156891) (lf 3457393) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101716973625493) (lf 5839151171) (lf 1957999)) (node (node (lf 10625756950164884652048) (lf 16912449541) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 33539064504365) (lf 136903762026649) (lf 141304224522429))) (node (node (node (lf 9961593105864873607174) (lf 3309861) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521160357) (lf 102266661453876) (lf 128105521160357) (lf 128105521160357)) (lf 46734143692867) (lf 53332690001951)) (node (node (lf 1237015) (lf 3162451) (lf 1237015) (lf 1237015)) (lf 11879702695) (lf 761933) (lf 1892455)) (node (node (lf 4093878299) (lf 3539321) (lf 4093878299) (lf 4093878299)) (lf 1396149972701069334) (lf 51132995510293) (lf 131407344877774)) (node (node (lf 6644129827) (lf 14228185172) (lf 6644129827) (lf 6644129827)) (lf 103916399665309) (lf 104576584825607806998102042) (lf 17249050873))))) (node (node (node (node (node (lf 548871) (lf 3187075) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 15033171975) (lf 11476983971) (lf 11476983971)) (lf 12685058205) (lf 121510733373595)) (node (node (lf 1433735) (lf 3424553) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123428) (lf 123157382692916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 6376087583)) (node (node (lf 5838675991) (lf 3473749) (lf 5838675991) (lf 5838675991)) (lf 16040452267) (lf 14832771277) (lf 1612349146651181126)) (node (node (lf 4093878293) (lf 3416479) (lf 4093878293) (lf 4093878293)) (lf 3825541145) (lf 1531274456545656852) (lf 909361))) (node (node (node (lf 565253) (lf 3227913) (lf 565253) (lf 565253)) (node (lf 11611218085) (lf 12482723857) (lf 11611218085) (lf 11611218085)) (lf 12819325087) (lf 68725718605909)) (node (node (lf 1543675923) (lf 3375413) (lf 1543675923) (lf 1543675923)) (node (lf 102816082665643) (lf 14630469704) (lf 102816082665643) (lf 102816082665643)) (lf 118211393151171) (lf 1843297)) (node (node (lf 31338296188951) (lf 3277151) (lf 31338296188951) (lf 31338296188951)) (lf 434227) (lf 14966989007) (lf 136904835915945)) (node (node (lf 2214846491) (lf 1187845) (lf 2214846491) (lf 2214846491)) (lf 136901614182553) (lf 52232641470487) (lf 25233924152))) (node (node (node (lf 79790579942186610048679940) (lf 3195157) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 16643981329) (lf 127004935774371) (lf 127004935774371)) (lf 17248493729) (lf 123709890977997)) (node (node (lf 14161240211) (lf 3522875) (lf 14161240211) (lf 14161240211)) (node (lf 4094009387) (lf 128657222615126) (lf 4094009387) (lf 4094009387)) (lf 1663051) (lf 123709890961617)) (node (node (lf 7969822186296669536392) (lf 3424615) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538661834773) (lf 6510223433) (lf 130857655943338)) (node (node (lf 12819095707) (lf 14362386518) (lf 12819095707) (lf 12819095707)) (lf 103916399583387) (lf 972895731106496662) (lf 1007723))) (node (node (node (lf 1679517) (lf 3391773) (lf 1679517) (lf 1679517)) (node (lf 10920688686960707141640) (lf 98967321215016) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 6644392003) (lf 8265136760400524181660)) (node (node (lf 117108257235091) (lf 3375433) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 138554169589866) (lf 3288719399) (lf 3288719399)) (lf 981897982156300482) (lf 6913024035)) (node (node (lf 120409073885339) (lf 3424627) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 14430150867) (lf 7449927759)) (node (node (lf 15100813469) (lf 10200743943) (lf 15100813469) (lf 15100813469)) (lf 68723570810925) (lf 1117015867454570648) (lf 16980345020)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260675) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1351717) (lf 15704342535) (lf 1351717) (lf 1351717)) (lf 139100905971885) (lf 120410684874907)) (node (node (lf 1695919) (lf 3162411) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034107016) (lf 138550545711156) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 954875284410613892) (lf 123710025195735)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (lf 8781505959783715651750) (lf 5436465227) (lf 13208364209366475784230)) (node (node (lf 10805813403) (lf 3539325) (lf 10805813403) (lf 10805813403)) (lf 66524279119913) (lf 121510330785941) (lf 1007715))) (node (node (node (lf 1613957) (lf 3244301) (lf 1613957) (lf 1613957)) (node (lf 1368103) (lf 14227767313) (lf 1368103) (lf 1368103)) (lf 17248542909) (lf 53332555767885)) (node (node (lf 1812127763) (lf 3506485) (lf 1812127763) (lf 1812127763)) (node (lf 129205167038635) (lf 16643981384) (lf 129205167038635) (lf 129205167038635)) (lf 963883583311200390) (lf 53332555735073)) (node (node (lf 10330428900450345598984) (lf 3408225) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 483379) (lf 16040714443) (lf 7449960547)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 1540282755446358038) (lf 141303956185273))) (node (node (node (lf 756683911430455428) (lf 3227927) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486285992611741450374) (lf 92369177608216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1153025970829459616) (lf 139103053766869)) (node (node (lf 46730922074131) (lf 3309885) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094009381) (lf 126458467762266) (lf 4094009381) (lf 4094009381)) (lf 12175256455500821782594) (lf 141302345474209)) (node (node (lf 32437673631771) (lf 3391851) (lf 32437673631771) (lf 32437673631771)) (lf 11363464596172608782356) (lf 123159329734800) (lf 876621)) (node (node (lf 14966841503) (lf 15033475168) (lf 14966841503) (lf 14966841503)) (lf 102816351084699) (lf 136903762043093) (lf 8255266875))) (node (node (node (lf 385041) (lf 3244321) (lf 385041) (lf 385041)) (node (lf 101716168335525) (lf 117659019165736) (lf 101716168335525) (lf 101716168335525)) (lf 14161584323) (lf 9298167940976408625308)) (node (node (lf 117108525703317) (lf 3490121) (lf 117108525703317) (lf 117108525703317)) (lf 4228243499) (lf 5167996997) (lf 15637979301)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 4228276247) (lf 14698602707) (lf 7449960551)) (node (node (lf 2617548835) (lf 12080021511) (lf 2617548835) (lf 2617548835)) (lf 11658900734477227950108) (lf 52233044189211) (lf 7449862207)))) (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 10773132750418740527108) (lf 16912449543) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 4228341807) (lf 990912328639266970)) (node (node (lf 270353) (lf 3309867) (lf 270353) (lf 270353)) (node (lf 58827831877675) (lf 119859250413626) (lf 58827831877675) (lf 58827831877675)) (lf 47834058006599) (lf 123710025162911)) (node (node (lf 963853893275631750) (lf 3539287) (lf 963853893275631750) (lf 963853893275631750)) (lf 3288703017) (lf 5302214727) (lf 130857454854342)) (node (node (lf 10805813397) (lf 3441023) (lf 10805813397) (lf 10805813397)) (lf 12416622745) (lf 121510330671253) (lf 811059))) (node (node (node (lf 319495) (lf 3162383) (lf 319495) (lf 319495)) (node (lf 56628003282983) (lf 14630469649) (lf 56628003282983) (lf 56628003282983)) (lf 17248542881) (lf 68725987057693)) (node (node (lf 10134659219) (lf 3424567) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 123159530176596) (lf 129205167022243) (lf 129205167022243)) (lf 44535120453701) (lf 1585320401457250336)) (node (node (lf 101715094462613) (lf 3514795) (lf 101715094462613) (lf 101715094462613)) (lf 12550840499) (lf 8781650092566125297862) (lf 7181459499)) (node (node (lf 6375596055) (lf 12080685108) (lf 6375596055) (lf 6375596055)) (lf 94905178124558541550600218) (lf 119311441748167) (lf 140754200363192))) (node (node (node (lf 237573) (lf 3424537) (lf 237573) (lf 237573)) (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 1597507) (lf 123709890928845)) (node (node (lf 46731190542357) (lf 3178821) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 126458870415456) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 9445746397716005191888)) (node (node (lf 50031738707987) (lf 3375473) (lf 50031738707987) (lf 50031738707987)) (lf 101716973740197) (lf 5704933443) (lf 1024077)) (node (node (lf 53328528793625) (lf 15704563818) (lf 53328528793625) (lf 53328528793625)) (lf 846779546229620890) (lf 136903762043033) (lf 68727731888189))) (node (node (node (lf 385055) (lf 3178789) (lf 385055) (lf 385055)) (node (lf 128105521160359) (lf 128654135607336) (lf 128105521160359) (lf 128105521160359)) (lf 945866985711370435) (lf 6510338139)) (node (node (lf 7822122132367603810436) (lf 3342667) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 7449600047) (lf 663629) (lf 15570862244)) (node (node (lf 1286173) (lf 3449251) (lf 1286173) (lf 1286173)) (lf 1396149973103820822) (lf 14698569875) (lf 7449927727)) (node (node (lf 2886000675) (lf 589831) (lf 2886000675) (lf 2886000675)) (lf 12685107357) (lf 104576584825608357357961242) (lf 210014103650366)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 11274616849) (lf 99517413499043) (lf 99517413499043)) (lf 4228341791) (lf 53332555817037)) (node (node (lf 1319057) (lf 3211569) (lf 1319057) (lf 1319057)) (node (lf 10994520702001000833058) (lf 136351925076026) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 56630687948871) (lf 1008928926708973726)) (node (node (lf 18143619768341) (lf 3490139) (lf 18143619768341) (lf 18143619768341)) (lf 11879702697) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 14832345237) (lf 57349) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 990909030104334484) (lf 1720498))) (node (node (node (lf 1368199) (lf 3293455) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 15435874321) (lf 6912532515) (lf 6912532515)) (lf 17248526513) (lf 105180088500219139439820828)) (node (node (lf 10403111059) (lf 3359035) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 138552693194836) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101424440460528091144) (lf 123710025212065)) (node (node (lf 119307817394325) (lf 3309923) (lf 119307817394325) (lf 119307817394325)) (lf 12550824083) (lf 6510223439) (lf 109412288176132714901618730)) (node (node (lf 10805829783) (lf 1089608) (lf 10805829783) (lf 10805829783)) (lf 105016045559979) (lf 122609976533143) (lf 1024123))) (node (node (node (lf 1286289) (lf 3162395) (lf 1286289) (lf 1286289)) (node (lf 31338833174537) (lf 126454038577176) (lf 31338833174537) (lf 31338833174537)) (lf 6644342851) (lf 139103322218653)) (node (node (lf 83418980732527781374738436) (lf 3162439) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 128658296356966) (lf 12684992677) (lf 12684992677)) (lf 120410416439491) (lf 9445746397715736690848)) (node (node (lf 102815008792731) (lf 3482023) (lf 102815008792731) (lf 102815008792731)) (lf 103915996881045) (lf 5839151123) (lf 7449960551)) (node (node (lf 10625756950164884619280) (lf 16912523388) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 33539064504349) (lf 136904298930329) (lf 17181941980))) (node (node (node (lf 1302673) (lf 3227943) (lf 1302673) (lf 1302673)) (node (lf 128104447385737) (lf 12080185396) (lf 128104447385737) (lf 128104447385737)) (lf 46734412128323) (lf 6510338127)) (node (node (lf 1677910035) (lf 3227987) (lf 1677910035) (lf 1677910035)) (lf 12819243183) (lf 14027432139) (lf 61029808365639)) (node (node (lf 6241361947) (lf 3187075) (lf 6241361947) (lf 6241361947)) (lf 1515577) (lf 1531274456545771588) (lf 131407344877742)) (node (node (lf 87650737709102135901454371) (lf 14362001415) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100906021045) (lf 122610379350227) (lf 17249050849))))) (node (node (node (node (node (lf 286739) (lf 3195139) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 15033491552) (lf 12013854883) (lf 12013854883)) (lf 16980091061) (lf 122610245066955)) (node (node (lf 1695879) (lf 3457321) (lf 1695879) (lf 1695879)) (node (lf 8560081976655523119240) (lf 126455917625396) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13758931139) (lf 6376054863)) (node (node (lf 5838659603) (lf 3490133) (lf 5838659603) (lf 5838659603)) (lf 12819226791) (lf 14832738501) (lf 1612349146651181094)) (node (node (lf 6241361941) (lf 3441021) (lf 6241361941) (lf 6241361941)) (lf 8120639529) (lf 121510599237843) (lf 7449747505))) (node (node (node (lf 1122437) (lf 3293449) (lf 1122437) (lf 1122437)) (node (lf 12148088997) (lf 12483436602) (lf 12148088997) (lf 12148088997)) (lf 105015844126878) (lf 51133398294557)) (node (node (lf 1812111379) (lf 3391797) (lf 1812111379) (lf 1812111379)) (node (lf 129204361732267) (lf 15033172040) (lf 129204361732267) (lf 129204361732267)) (lf 127007486173379) (lf 53332690051153)) (node (node (lf 31337759285257) (lf 3318163) (lf 31337759285257) (lf 31337759285257)) (lf 3959857203) (lf 16040730831) (lf 16712016041)) (node (node (lf 2214846487) (lf 1089553) (lf 2214846487) (lf 2214846487)) (lf 1116994424494424216) (lf 47834326425623) (lf 25233924152))) (node (node (node (lf 79791760533807327459983364) (lf 3227925) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 16644186232) (lf 127005338443943) (lf 127005338443943)) (lf 17248428193) (lf 139103322218715)) (node (node (lf 7748434236364146507923) (lf 3178813) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 368683) (lf 136353804124246) (lf 368683) (lf 368683)) (lf 58829979623499) (lf 141302345474265)) (node (node (lf 7969822190145161576584) (lf 3457383) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33538930286613) (lf 101553310987325458780586000) (lf 15772237994)) (node (node (lf 14966579355) (lf 14630469637) (lf 14966579355) (lf 14966579355)) (lf 105015911276715) (lf 999917878962077846) (lf 1007707))) (node (node (node (lf 1679533) (lf 3440927) (lf 1679533) (lf 1679533)) (node (lf 10920724715757726105608) (lf 102265856147496) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97322144410151951708749891) (lf 9298167940976811344028)) (node (node (lf 117108525670547) (lf 3408201) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 138555109113976) (lf 4228259887) (lf 4228259887)) (lf 1053955576194228418) (lf 7181459523)) (node (node (lf 102815008776339) (lf 3473779) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163456660) (lf 14698586323) (lf 7449927727)) (node (node (lf 15100813465) (lf 10201653272) (lf 15100813465) (lf 15100813465)) (lf 68723570810909) (lf 1117015867454554264) (lf 140754468700348)))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 1204359) (lf 1204359)) (node (lf 29139809902627) (lf 15704580202) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971869) (lf 999920078253867210)) (node (node (lf 927837191354318982) (lf 3195179) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1400875) (lf 12482838586) (lf 1400875) (lf 1400875)) (lf 1630279) (lf 123710025195727)) (node (node (lf 118208171548823) (lf 3424599) (lf 118208171548823) (lf 118208171548823)) (lf 1450033) (lf 5436465223) (lf 131407277777095)) (node (node (lf 10537361557) (lf 3359103) (lf 10537361557) (lf 10537361557)) (lf 66524279119897) (lf 121510599237829) (lf 1007699))) (node (node (node (lf 1105927) (lf 3260685) (lf 1105927) (lf 1105927)) (node (lf 2751782947) (lf 14228267092) (lf 2751782947) (lf 2751782947)) (lf 12819308705) (lf 68725987057749)) (node (node (lf 5570224147) (lf 3522869) (lf 5570224147) (lf 5570224147)) (node (lf 102816082649251) (lf 16912449608) (lf 102816082649251) (lf 102816082649251)) (lf 1035941177349128326) (lf 1585320401457348688)) (node (node (lf 10330428900450345582600) (lf 3440993) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 417827) (lf 14966972615) (lf 7449960523)) (node (node (lf 4228112411) (lf 11274616837) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 1540278906820018198) (lf 141303956054201))) (node (node (node (lf 237585) (lf 3277079) (lf 237585) (lf 237585)) (node (lf 1035920284480454790) (lf 98966247473176) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1153025970829394080) (lf 121510733455517)) (node (node (lf 29139004465171) (lf 3350935) (lf 29139004465171) (lf 29139004465171)) (node (lf 368677) (lf 128657491050586) (lf 368677) (lf 368677)) (lf 12175328513094859710530) (lf 141302345441489)) (node (node (lf 50031738724379) (lf 3178861) (lf 50031738724379) (lf 50031738724379)) (lf 11363446580124630417428) (lf 1728595) (lf 876589)) (node (node (lf 8191210140627843104918) (lf 15435874309) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221098) (lf 119311441764505) (lf 8255135803))) (node (node (node (lf 647185) (lf 3277089) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 119858042454056) (lf 128104447402149) (lf 128104447402149)) (lf 13624729795) (lf 1826911)) (node (node (lf 117110136316053) (lf 3539273) (lf 117110136316053) (lf 117110136316053)) (lf 7449468971) (lf 630859) (lf 1900740)) (node (node (lf 837756402579759250) (lf 3375481) (lf 837756402579759250) (lf 837756402579759250)) (lf 3422871575) (lf 14430134467) (lf 7449960527)) (node (node (lf 2885984291) (lf 12080701492) (lf 2885984291) (lf 2885984291)) (lf 11658900734477227884572) (lf 51133398278171) (lf 210014909087838)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 16912539772) (lf 95119098552483) (lf 95119098552483)) (lf 4228341791) (lf 999919527894007962)) (node (node (lf 401425) (lf 3457327) (lf 401425) (lf 401425)) (node (lf 32438747488291) (lf 123157785346106) (lf 32438747488291) (lf 32438747488291)) (lf 56630151028807) (lf 122610245099727)) (node (node (lf 963857191877664902) (lf 3359067) (lf 963857191877664902) (lf 963857191877664902)) (lf 11215841098488869093392) (lf 6375989323) (lf 130857454854310)) (node (node (lf 12684894365) (lf 3473791) (lf 12684894365) (lf 12684894365)) (lf 16711622837) (lf 990910679573217476) (lf 679987))) (node (node (node (lf 581639) (lf 3211535) (lf 581639) (lf 581639)) (node (lf 6912548903) (lf 14630920282) (lf 6912548903) (lf 6912548903)) (lf 12685090977) (lf 68725718556749)) (node (node (lf 10403094675) (lf 3473719) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 126458065109076) (lf 837765199746654370) (lf 837765199746654370)) (lf 40136939708425) (lf 1585320401323032608)) (node (node (lf 119307280507029) (lf 3162467) (lf 119307280507029) (lf 119307280507029)) (lf 12148170915) (lf 1712209) (lf 7181262891)) (node (node (lf 6375858207) (lf 12482723845) (lf 6375858207) (lf 6375858207)) (lf 94905178115550791936065562) (lf 122610110881991) (lf 140754200232120))) (node (node (node (lf 368669) (lf 3473689) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 117657945423896) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 139103322218709)) (node (node (lf 46732801155093) (lf 3195205) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 128657893703776) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 8302034753247350751392)) (node (node (lf 10404224882845128286226) (lf 3408241) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 103915996995749) (lf 5704933395) (lf 1024045)) (node (node (lf 53328528777241) (lf 16643981317) (lf 53328528777241) (lf 53328528777241)) (lf 855786745484361882) (lf 136904298930389) (lf 8389369917))) (node (node (node (lf 647199) (lf 3195173) (lf 647199) (lf 647199)) (node (lf 128104447402121) (lf 136350717116456) (lf 128104447402121) (lf 128104447402121)) (lf 1613893) (lf 53332690001999)) (node (node (lf 7822230220957683957892) (lf 3178833) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91277957943850287122169894) (lf 6241755205) (lf 1605796)) (node (node (lf 2214830107) (lf 3473785) (lf 2214830107) (lf 2214830107)) (lf 1396146674166186006) (lf 1744981) (lf 131407411994831)) (node (node (lf 3422871587) (lf 1105992) (lf 3422871587) (lf 3422871587)) (lf 16980091067) (lf 104576584825608357357895706) (lf 1720442135247568958)))) (node (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 11611185315) (lf 11275477032) (lf 11611185315) (lf 11611185315)) (lf 516143) (lf 68725987057755)) (node (node (lf 1450129) (lf 3244337) (lf 1450129) (lf 1450129)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 98530627489893313900199942) (lf 1008928926708908190)) (node (node (lf 13745439023113) (lf 3195229) (lf 13745439023113) (lf 13745439023113)) (lf 11879686313) (lf 7449862223) (lf 130857387475110)) (node (node (lf 14832607389) (lf 1105925) (lf 14832607389) (lf 14832607389)) (lf 12416524441) (lf 990910679573102740) (lf 2039929))) (node (node (node (lf 1630343) (lf 3326223) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 15436226662) (lf 6912598055) (lf 6912598055)) (lf 17248526497) (lf 105181121531399715726917660)) (node (node (lf 12013723795) (lf 3391803) (lf 12013723795) (lf 12013723795)) (node (lf 1053944579064422562) (lf 119861129461846) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1477220814650114056) (lf 141302345490649)) (node (node (lf 6789122479188201341064) (lf 3342691) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 837768498751226002) (lf 53331750395977) (lf 131407411765419)) (node (node (lf 12819112095) (lf 14227767301) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 999917878962176198) (lf 8389615723))) (node (node (node (lf 1417361) (lf 3195163) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 128653061865496) (lf 26940786647049) (lf 26940786647049)) (lf 5033746499) (lf 139103053717709)) (node (node (lf 83418980840616371454885892) (lf 3211591) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 846773498580123812) (lf 136354877866086) (lf 846773498580123812) (lf 846773498580123812)) (lf 129206509461699) (lf 9445746396616225063072)) (node (node (lf 120407194837147) (lf 3506545) (lf 120407194837147) (lf 120407194837147)) (lf 846777897163571364) (lf 6107586627) (lf 909419)) (node (node (lf 10805829785) (lf 1187847) (lf 10805829785) (lf 10805829785)) (lf 68723570860085) (lf 1117015867454570708) (lf 17181941948))) (node (node (node (lf 1433745) (lf 3309863) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 116560312827956) (lf 128105521225897) (lf 128105521225897)) (lf 46734412161093) (lf 6510338079)) (node (node (lf 47830433718291) (lf 3375445) (lf 47830433718291) (lf 47830433718291)) (lf 16040468655) (lf 13758980293) (lf 61029808365607)) (node (node (lf 2214830101) (lf 3219847) (lf 2214830101) (lf 2214830101)) (lf 3825639465) (lf 1531274456545771540) (lf 131407344681134)) (node (node (lf 11208532131) (lf 14362402902) (lf 11208532131) (lf 11208532131)) (lf 139100906021037) (lf 122610379350219) (lf 17249018081))))))
set_option maxRecDepth 524288 in
private def p2471399 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xdb64e180fb004a008400f836d0ba217344e589bf13761fec63889da86db31f420989c301f600940118021003e1ffc3fd89cb13b6320c4df862f0b0a24044818907102a205c40d88531106261c456812f0fb207441ec836d0f721124393830f04d626ba1b6c02300420e5c4d9836d069d320e3ff89cb004a007c2b28b5d0b8a19bc24789bb0a8a12ec4748817125e1abc30c859708d2267c00e8419136e3206594879c98ff1dcc3f74c7d938603ec0128021003e1ffc3fd89cb13b630cc2e689bf137631c631785450b0a240440a88e7125a12ec357848f0cde19d463885c898670094010801f1376151461989bf0c5e1614480881511ce24b425d86af091e19bc2e34c338a8a009400f856516ba1714337848f097630cc4724c7b864a0d3a625c0250042312a63cc3fd0fc9222e0b683d6903b2074445488592ea221263bcc710b8531d61be8385135e2e846094c738cfa1fd2638c56d138d31be0348c6d89161bda57fcaff115131ae57f890298d330b44df4c678cf21fca632c4bb1375318e3f78c61975624aa62fcc4f10a53176183808e98b716142a289030d6e316640b892e98af1da43b5807a966b2cd44c74c5190b2206c6284c558cfa1ad4289c5130fdd314e1cb87b698a325e43d24c4f930a229a626c025003e2ea2625c58116f6153c4e38c498d1a170a5c5c02300422e2c3db4c39804600845ae866f0f6e0e5c61c89b2988f101c3f3488196222202622c979188724d442c4c41902e25ca42ec97d10b91f861ec87e0987f0cd41e84c3d80f6056441b8c3b92fe217a61cc34f1866229261bc7a5175a1fca61ac5ab0a3a1fba619c81f131e1fca130c261135d30c61fe83d0985f0d7437b4c2d804a00846134c2b92ee2d0c3834c29891601a2613c5510b0130964558267184720644434c218d2e138430b4c1f87ee1f7a60ec62f0b09306e3b487ee98331c9460bc3a10f6930561d08c138e4e1ed2608c85f12fe212a607c66f0fdd303632f87dc98171e9c604c7d9180f25c4602c9851305300e2e88c018ffe1eca5ffcbab11492ff62e687b897f717343db4b7b804a00845bd4bf98b9a1eca5fbc5cd17eb1c843dc4bf3872e1ed25f8c5650b892fbe58888a497db1aa43f94beb902a250a5f4c72717692f9e33a87f297cb19bc2e14b7996f2099a5d1cba3110d2f8e34c85c897c3089c1af4bdf87fa1f7a5eec373173622c25edc2270de12f663ad871697a3159c5e84bd796ee0d2a5eac4e30c2d2f4e3fd87de97a3190c30848af903a22ba5e6cbcd12012f3e40f898f0fe12f3640a8bcb92e21e925e4c40900d12f1e3d38971178b2614453834e9787206c4834bc18ff61eda5d0c7fb17412efe1a78bbd920e2eee49a88ac9773239c5dbc98512012ed61cd87b8976715942e585c30d1a1f1c4e34bb18ec62e7a5d7c7f1175b25bc5d5c991131d2ea62a284c2974f1c145b5896e974b187c3ec4ba392ba25da5d0c7bd13b52e7e3f88b9d931e2e6e40f8b9992de1e925cbc96d10f92e561d888bd903e22f25c9c3271723008c010834e96f32de44434b8f897e2e365c2888897170e5c1a789b297131c843d94b878ed21fc25c2c81b11d92e0e32b87dc9703243c4ba899491c325b44704b7f8dc21e625bec8eb097e26ea5bdc5530b012de640c89770f4d2dde3d38b4b9696229a5bac40708a52dce20387de9127254c4494b71864e0f7c1a54b6f8dc6156c3cc4b6d864a0dfc11b834f0e1222945b5c99112812da6283806896cf067c33485010e8d2d962ee87b696c71d543ab805a96c3122c2c98365080a100c0344b5f8a021f725aec5650b9a170a5adc8f112fa23525aac53116a92d6615a874896af0914392871a96ab0c2c04744d382ca05b40b58b5500360aa4157806909a6023a5aac16502d6135c26e8069054a023a5a9c4e3056a006a58fcb1f0f8a2b5a5a8c75d15a92d3e3cd83c30c212d3615283d2969726144b84b498212041c5834b4794b6035c5424b45916e2d0e4ae8946964f03242bf4b23817e1e7258fc7bd15b62c9c59182b3056a0ab451d8a07139a1f1c58f8acb09c6138426d8b2d0036023c034816d067a194c5a0c3d1039a184259fc16d0c212cf60828374967708dc1b94b2f8b5a15fc59a890a964f27345038b23056a2cbc5968b26965f2c8c59783cd0f392cbe59182b5055a2c9c51d8a07139a18543de8adb165e194c0344b39902a229c1a64b3781a215fa59ac81f11fd2cce37b86ef0e4e08aa598c81f121616aa597c6510c2a2cb62ba857300352cae328806896472c8c50389cd0f8e2b2c3a384e3163e0f54594c33b067a006a58fc7bd15b6100458f4b239646064458f874696472c8c0b68b269647281c4e68b27162e006c19d8b22964f1f1c5654b258e0a12645534b23879e1d0c0e28a3b140e0c2c0478b218a5a1d1a58fca3b139a1ef43e38adb15960ffc26d8068963b20dc58dc05b101320244154b198eba1c1a401c80300192c5e2718746962b003402d880312fa20a2589c96f162326444584b0f87fe1f92586c33507e20f42585c4190fe12c2626e8474960f08f411f8b05801a01ec403897f106d2c0e4048b01906e01ea57fc817130d2bf64b0899112dd2bee235874095f315bc2b8801a95ef091438d4af586962bce10686f695e3122437b4aef84420ce41ac801b15db12242cd4aeb84320d8a574c0ef0b35) (ReplayFast.packedGroup 6 0x16b2689c36b0f4934461a98d0f87b21f92686c39b0f69342e2a8857e95fb1e6457e87a68b23018402e85910cc9342627386169a0f1db43824d058cf21fba681c1051435340622783f7144d33fe1be87a499fb156c4014cfb8e96292a67cc6190fc933de11b870899eb15542ab8b1499e70cdc19c801a99e3097c0974cef80ba26a41af8367067203d2676c8b113222142675c9df134a024406680d5162933a632687dc99cf1d6c38a4ce58b5e12dc095480792fe201a58ecb1d00f5338e08285ae99c30db425c4cdf864a0dd266ec73d09de133266dc94119b3207c4b787a099af034c1a64c2781ae309a66ac82900b5334e60387a499a31544667c0d70afd2c0e581882a900b0e3c3d24803900a200a666c41307b2113a665c4990b5533263d080d7198f25e45e1857e998b035c1a64c218ada3082265c6290c56016a14ac295053617d42f9814f02aa132c2638b1491e325f44784cc38ace1842606c7df181a2f22660c7bd0fb2260440f898f161532fe05f81129793102c5e44cbd8a061bba65dccbb0cb61f7265dc7dd0fbe19745e44cb996be139265bc507091932d655385d1154532ce04e80a1146628ec2e886dc99631f743ef8409165532be1c58cad808604ba655c67515a132a60de81c9089d2cae3298b2a994f129423a4ca5873e328e0f381469943101c1b04c7598ea229a5f8c5cf17e1327e07785d902853276011802118f5326e10d86f09933324c6164c97844e0a3264ac5811927240440a8c9192e21e82647c995191b31043d04c8b92ba23aa644c387135d321e116871e990b2f346164c8389121bba63ec2210de131de20c8c6698b72edc4b84bed85ba01a25d4c22d0e2d26764eb8055135626745d48ba187461eda5c7c39d0f6d26764ce8ba113ad26764eb899d171e01544d58c771753009400f85db0bba17544df89bb1396270c5d48c2c971f26744eb8b8f17da0dfc6424bed86fa01544d587ff0ff6272c4ed8c5b138619e45f687b898b70df462d4c699756260262dc055135630ce2ea87b8971f275c4ce837d13662e3c3ff89cb0f560df402a89ab01f626944cf801d18652e3e02a89ab0f7217742ea89cb13861fec4ed867917d926764eb899d171d2f161ec87de971f01544d58b8f13860e8c012801f0f6e17745e289bb1752272a5e2c5db18d12e3e02a89ab0baa316c3db499d93ae2f144ce89b3171e26ea63ac98511052f163ff89ca971f008c0108325178a2e3a62dc055074626aa628c67918ce311e5c085aa934725d4487499d933a311c62980551356176c2ee89bf1376268c4e54c4b9322242a623c99d00aa26ac1ce80fb134a267c00e87ff0ff6272c4ed867917da1ee4619c727137601340a3814503a203bc62d89be97db176c4df89bb185a18bc2a289031767316435749a397da30b24cec9c300aa26ac1ce85d50f6e03ec3ff87fb1396276c6198c83137e30744808815171e26ea02ac10500a923264bf88c884c31b84092c4990e09015609289d70712015407d812513ae09843d2481987ee191c3f1426193861e3c012802112e225dc40a8819120216044df8bb304c2272a443c3350f39216632687e480ab015409289d7071e206e0118021064a2f1a289c5110a2509864758c4c80ab26cc40d801f004204944eb8389138603ec0808c51025e074402a89a30f4a25bc4bb881f1032263c44388eb04c21fc43f98c4703b621a4402883518950986011801f08260dc420c89b707e2113c226830f0726098240dc12513ae26cc4e180fb133a276c3fe840713960e243d2899f0042007c00e896f12ee25e440f88191036263c4758859025e311c3f987ef082610643af89b713a60cd41e78c65856a315e57c879c989b31344dd4c1d804a008460e4c49866a0fc41af4be187262f824cec01f004204944eb83890f4a25e440d8859025e25dc40c88eb12de207c4c7810100aa268c012899d1892076c4348805106a312c3f887ef083e01ec28d851118c9312e4d1899d18ad312609287d10d4a2002623c025003e19bc3558675138e15b42e4848f18c920fe494881380f6204c41f4125820a04925c5c3df07652df62a286b486db25044c888e4824b03ec4e1812518ea0db44e585d10f8e271c356c56d18910db65d0836d0b9a31f21b6cba10f222e2c45588ad1032206c5be8907189626fa092c9c301f60db409286ad06fa1ed462389b30716321639389ae988f31dc4dd85cd137e17444e580250042007c62385851753240440a88e71751311e30c862f188e276a63bc37d0f6d1ab635685d10b9a272c4df89bb18b7009401087fb13b618bc62d46ad804a00843ff87fb1396276c35689bf0c5e16144808815125a1ac4337867518ed1ab6012801f0aca2d742e2866f091e26ec2a284bf0d6a3164474436d93860db435685d10b9a272c63ec9bf13762fb4625c0250042161430c862f0fba276a61cc7970b012fb64808815171f239c626485391520ecc40b88c08d5b0db44e180fb004a008c010801f18a626cc1928bed06e22e3c4df834f114e22b440a881b10a6239c483812f189616144dd89cb0d5a130a5c7c0250046007c2b285c50f6e26ec24783a1135e2e3c1334bed98a626cc19280250042007c61c8b8b137e229445388ad103e205440d898f10a6241c0978c4b0b0a2fb44e54b7d8aca17142478025003e2df2638c469095d)) (q (ReplayFast.packedGroup 6 0x18643408d2914462dd604f809d072e2dd26dbc7230ddd36d61b8870a9b6712645154daf86ea2d241b94da3907201ea42fca370d02217a603c49919c52e9e5d387a09767301c3d0485f8b0e28dc2ac89df0122269430c87c717661e944b8897312de26144ba89911202260c48c8963132a242c2f985f50fde1fcc2d585ad05ea14740d9845f015a01ec41b897f10be20ac4798da3145e195c52587d902f62d8a6d1cd0b0afa05e42768157099e0ebc39c87989767161c3638a3706fa1f1c04f809d176625d44ca8da30fe52ece4b987a08b230e2450d4587946e027404d805d00c2186451d86650b22161c5d9813f0b9e176c1be8a331456291c3388da59b4a1fda5d9ca3b0c32286c6d78a470b9a28ac51986710ab22eca6d8c5590ce234526d7ca3b145619d46d6c6191ac1161e07d85870f8e19d44ef80910c32046c2e78a330ab216b4486890b122626144c88935123224ac4cc85f50d621abc63387ef02ee069428982f51b5301ec41d895310de07622c3c5871b5136ae04f809d0fee24bc4998975126a25cc4cc87a90fe60df420984489b5301f44f18da7997e1e726d2cc590f51368e20984509b4324d44994d9f80fa278c07780e90225342600b816d1a11367627287409b3703ec1ba4d998f36138c30b83cd162d365e377870f08e9365604e809b073a176c6c34d918ab234526c2c54f0f3935d63c785ac976734542a28bb3121d358e39086f097331f0c1ef87d8902f0e0c51148158ace1e7235ccc4b1255045e35c8117010201f435086430d451ae635c88151aea292c33786191b091ae640a8d751496045c337861906fa364452388170d72358c51d48178aca205a40fc7630fdd205e3de809f013a278c4d48b99103e263c3f984130832289c22783d907e21f645118987064a205c454834d0192166c2448c809b231ef42b285cd0f6636442e2848f0e421c9c51f8a1f0ec608dc3f78d939aa61c2a6c8c5cd0f660df43de80fb0e421c9c51f8a1f0ec608dc3f78995102e22d44a283771b1f1e543834d4380fa278c09a80b5022520566ba81170cde1864040807d0d761a7c2ff8601102a291c2e68d429b1b263c6b4c99112a9350e52587bd1ad21eb41d08397086210e45118d8d131e207c4c087d907be289c6a183d09b1b01fc4f187ef0fe634643ad87630832290c51f8a270e2e2d641254d6994961ee4040807f0e9635a45214d8b8f021d0240ac08100fa1aec34f86010bfe35d452581170cde362440a843108721e943de807f00be25bc40f898f0fde1fcc3ad8419144e0f441e9833b0e820ae240ac1171b1235d4525866f0c321e943de809f013a25bc4b8881f102a263c4c187f30fb2104c1ec84489b13027404d837d07060e245118a1b0b9e361e07781489b0b1ef404f809d08a2114c20983d90fe6360e63487d89b0331a43f74d7f8ec635f664787ee9af71d2c5214d798d621f646bbcc05125935d608b808100fa193432b869e9ae7290c6b8c75d0dc21c126b7c5cd1711357e07483649a03027c04e87f50fde104c3e48d009a8f17545c7411780c2017408b86650bfe28ec6a386191abd35b61e88a269ad71d6c3f74d198f8a34626afca2f0cde020403f8d5f0f1e1f145218d63148e28ac3fb892d102a24042be84770dde35a63a08d678e421e026b2cb6b11fd357e6af8a471ac728ac6b0c7f718b21e826afc09f013a28ac3fb892b103e263c3f9841308321fec6804d5d8fde263c40f892b0fee28aa6adc0d7069d2e6e11b87068fef151435741179a8e045c517866f0c321ae435d868d146e2e6c52387b70f662e2451f8c530fee288a5f5c2370f321c1c5f589628fef1c9c50f87630f8e154c11b83a31436035c2bf88ff103e245c4a0898f0be61c1c26287f69ab30dcc6abc9951aab25d445a4d53932a35264ba8944973735245118383064a045c3468a37145e18645cd47f78dc2290c3ef874107ee1d6c51384190fed354606b8d4f998e1e9a5cdc5530cde2e6c6a5c7c7122e25844c785f30f321fbc26287390eb6352a6a6c75f1a971d045214d49822e1a3451b86bb1a8e1f1c6a4866f013e02745cc881f131e1fcc2098407089d352604f809d06fa2dd26a3c11700c20174336868d0cd5045e040807d022e1a826a2c17f0d61350e3788d4180be26a4101822a9a7f244c69ec935117134ee11b8a1e822f1ae408b4d39828e286a69ac3890f49045e5178a331a6a291c08b85510cde186469c8a1b1a4b0e243d28d2512dd34e604e809b028e05041be80c91a6f2f346854c5998b225ca69ac08100fa34d435d86a09a6b1edc5198a2f0cde186469a83a3143534d61cb8b2f144533fe5e2834c965f1544694411781f628bc51985510cde186404e809b022e288c5978a470b5a34d448580c901ae207c50d896f19fd2cbe51786190cde045c51180fb1466154469b8a1b01ae2cba69bc09d013601f44f18119016a0e8c0a44117813a026c03e89e31a6e34e45238117073a052269cc0fb1466154404e809b00fa278c2d6890b103e25bc08b8cff99fe052269bc0fb1466032469ac551165d34ce625896e9a6315f4697c4770ded34b62a88d149a5701744d480bb01ed34a606b8d0b1a4f23fc692c1051a47207c48585ac9a37346c1a64d218aa215f268fc5451a3b19c43574bef97de0dd268dcc4b114934663af87ee9a2f15d40b74d15820a) (ReplayFast.packedGroup 6 0x26a44f18b2908de11a430b859b07860f246a184489c0b0d5c6f58a329b3f0d5c6e286f3148e045c519856d0b8601f44f18d951b3e32fc2cd83970f721bb41b14dc5822e1bcc52380a1013a01740308dc50cd9380e3cb857e9c0325d44744dff83021ac26fdc6e10eda2e6a6f7cd5506e91bce3798a329177234445d4dc18f3a1d043a184e3041237026eecb430e091bce1ab86f30c8637743268a4b0b9e163c3cf856d013e027430c8dfb147e1e7440087bd0f4225c44c289830fb20f6437b86ef08a60d546f74dfb86ae1bcc321864d0c321e844b88973130a25d44c189951bf537f611386f69bf7292c3cf809f013a20043de87631bf31f6466687f09beb104c2274d738f8a1fc2379c3570ada35cc3ce811706ae15b42e480fb0de6377404f809d00fa278c1918cbf02761e844b78991116237d419a8a2307060dd420983f7089137d62b685c901f602fc4f1807d197e04ec6fa80190646027c04d8a27067e10641ba837b070e08b450f8df7844e0a0a6fac3231352278c594801b144e0cdc51183831be710641ba4d7386ae15b44d480611ae612a4246879d1bd21bbc37b87231a8137c603e805d1ba7030c0b74d73891e0d5c2b6811700fa017451f87a112ee25744a3879d1ba6005c237861702de36646b94de781ae1612379ca2f1bba0d5c08b805d00c21864525866d0d8e174c50d8de7147e286c517879f0ada027c04e807d1352278c03083890f4225c44c28983114e1ef43ec83d91bda37a42468a23064a035c1a7820d08a61bcc6f7c723074d37b600b84a9022617226f3c3570ada045c03e805d0c321d2c5218de7144637b419a83391bd205bc5ea4ded86ae37ae2b6879c9bcf0e243d08971130a229c04f809d064a035c664834d0f1e0f642278413176137963ad87429bc7010c50f4ddd9bba292c1ab81170c3237946f38a3f0f4215b42df84a912e225bc4c28991130622c46f183831bd2288a6f1c74b148603ec4d489e30f7a1f641ec8de914462e641928a2706ea2ca420983cf1bc60ad4086801a9bd326a44f18cf30f39379e6f28ddd14960d5c2b681170c3216fc247809f013a1ef43b187a112e225dc4b9898512ba25d44c18947132a1f6438587f116160f6411b8413144e287c6f1839f089137961ab856d022e170a69cc37d071234e26eec3570ada045c2e1811706ae15b43d0896f132222c404f809d00fe01f42df8ddd06fa0e0c51184070892221c2134ddd81f60d5c2b68ddd1bb60dd26eec0fb06ae15b404f809d0826106451383f70892378c6ee8ddb06ed378e03e89e31bc3044c65f8ddf817a0f426eec9a913c60e7c50f8237147e32062548c809bb70c8c3ce4dd98f8e35f26ebc4991bab16ac3828dd1968624426e7cbad0fdd36266cd85c29a9b1d6c6a64d6d9aa61fba64bc1411435170662087a8875f091438b435786ae35b402e80610cd219ac51b8a4b0f820ebc2b28117013a027c03f89a9010218646e78a47192e28fc6e88d890f4625c44b9898512ea260c4ca87d907b21e043b1874b0fe2290c20987410892139400b846b08de166c2e0813501e5374630c8117192e15942df85c30aca374c2348dd09ba7278c04084ae9ba3367c2cd4c97948e159452585bf0b86123c5158dd31446325c3918dd1143d374e2b285bf0952374c4c3897512e636243d24dd39352278c5cc8c81144d325e523809f0136374450f8393192d37462b28dd30aca027404d8d9f1b12166c0a487a308ee286c4bb804312ba37426e9c37d072a1e8c6cf8a1b12ee166c021895d08ee374647584be9b9f028404e8dc58ffe1b72689c7210e2d0ebe51b811701420d5c04e805d00c235b433486dd0c32344c1d74dbf9b7628fa689c3d914661a042ac8a4b0f821f644c3898112ea26444878973131e1fcc6898dab8ffe291a689cd130b590ebe519811701420d5c04e805d00c235b433486dd146e18643ff8a470f421a042ac897112e625bc4c28975132224644ca83ae9adb28ac1368dbf0fb628dc30c8dab0ffa28ea6a5c4a90b7d0ebe3e38d4b0bea1fcc191814b08260ebc6b64dab8f8e291c33a8daa9b7f09b45238357146e045c050809d0c321b7451d8a2b1a7719d46b04473898a1d02136cdbf06ae28dc08b80a1013a11cc52187cb04da1c8451f86e10eba371451d8721147e19d43f7899512ea251469d4dcd932e372e3c58dc992ba256a6e2c7f90db909b66df847314860d5c51b811700be01744d489e300c21ee43d987f91476199433a86ef0b16371438b86f10f3a09b41038aef045537164f18081147e31c42df8d191b8a28ca69dc7271a761c1a6e3c4771b8628aa6e2c99508ee25d451588e91b8712642a284b888e701fc02f89a9010201843a1874109ca00642358473056e221c5994dc196520ada6dfc75b06ae28dc08b80a1013a01740308dbf0cca1ff436e4c5b8f42316c2be4dbf8f8e186432b8a3b0cea35726dec4991aa31fdc35c85aa99670ce43ce485f8102018400c820109ca1d1a2c3c5650b7d0d5e51b811700ba01842c386a50d8e217c5198cb30b96174c51783570cd52eee11387230de9241e4838bbb06990d5e50d8553148e18641c487a712e22614480857d08ee354451189a913c61f7c37b83570442315a6ddc763093236e662387ee9a5334fc1ba485f90be291c030805d0b0e175c33585dd143628bc51b85590d8e))) (q (q (ReplayFast.packedGroup 6 0x153c30f85ab0fb2301448640c593f627040628e0f88de1d0262bc97511d21302062cb2900360f44062879c916b0e8445a8c12928b123c2df48b598ae0e843fd87ff157a2ad43de8e7914fe39ec2ea87ab14aa0e044a28ab713f628bc4e0804b14fe0c9445a83f507e610f4034828b048a2be43ce8b29090e1bba45ac9fb145e27040258aa1156a1514707830f0f1625644aa8975132222d44c787ef0cde19d4559856d0f3a2ca4254871b0b9208b407d83769c1f0a2c7228449048e1e6c5948de109521c542e481c11c8d251653f8aa10a8a27ec51789c10df639ec2ea87ab14aa012c4a2878b0e960c3c55c828b051a383c0ff879d044a2ccc1298b2906122bea4a2c3250f7a28b44df89f912b225544ba8991115222d44a2898f0fe21fbc20f84210cfa19d403d8ab3106e15b44bf8e75105608b4144820d069e034c5b14e7b8e4e1ee273cc3a11c75315e3ad89fb13821d8c55b87250e2a1c5c25482451652315a73bcab90e962af2403c807001939d61bb87070e1603ec3c6848f0fde39ce33785c89ce31c2c07d848f0b8d39be3b18ab690130c5c02d8809113923664b688d89cdb0b9c17283729cd70acc1e7487d889638fc14648398d121fb403d837906ea20e4197896d10fa0902734c97f11ad399e55e83f70cba1f8a38cc75b0fda16c424787189ccb07442244e63840e08141e74e618eb6397e24787149cbb041452a4e5b9702345272cc2d5079d395e11683769c830e0c3d1897712ba251c3b18e5512e625d44ca895b12e2261445383250f7a1fc4210841f1c81395611e86e50e0d394e35685c30ae205c2728cc1f1579393e3b687ee9c9b0ab41e94dd98cea3762725c79b15f2392615a83ce9c8f14cc0474e4587a238dc2244e43866a0f3a720c7bd0ec61e2c3ab851300f620dc4bf882b10ee2d8c10980d3069d38fe1ec8e3d841a0d2a71dc227189137860de843f1bc1377e19e8dde9c7319bc2df4e37837606340f44e2f9c5e1c126b4c74b157125066b489409c6b137c3a04e3389be11d2718c559156538be3c985ae9aeb25bc4c8890b12e625d44ca8d750fdd38b660289569c570df41c18a7f1c530fc42244e278e862ae2712c3010e85388e4a088b10e0e1c2c3ca85a906ed2d4e30886130f3615d45a983d69c430c5c03d8da7113523764be88dc9c3f0cb420c83b29c3b07240e68b5c9c3712643d08d330b6137fe4c3892f0c6a37fc3ec4e1988421a243f94e178f222f5a70ac6610cbe01a232ec65b0cba01a2709c6770d6a143c2d54e1186c60d7c0cd80f49c1f00ac10d8af89c1b258c3cc4e0b977212fa62ec03d18b93826014802d0b3537e62b285cd0b31371e0e485c89b4f25f441a4d0588d6139a680c029005a167266cccd9121524ce193834a91db37442d5435591da1fec1aa8a3f0ec60d5c476864714761bcc33c86191a02263c4c8892b12652bbe08e8d0a92031ef468248ed86aa28fc3b18355147e1bcc30c890106ae190c51d8da70ace26a44f188ed0dde1c9c3ce86f715de3502476c9df012226946e38a2b11da23a44758499126a25d44ae8949125e2444382870b0fee1e4c3718677169216ba6e0c2370e15369e52589010de60d5451f809f013a18642c78a2b0932369c3c787931c161d8c3828943130a260c6fc4da786aa28fc4808a2b0de612641ab8643147615142ed8a1b0b1e292c30c8dc1130a260c6d38e091c171eac3774e0989321d8c70487049b4f25044a3899112ba24ac47289111b4d382604f809d0f1a37e63ec83d90dde37763d884529b83239c486892d1b4f13042d781230d6d240652586f306aa28fc08b80a1013a01740308619145e19b42a887ff0dba177450d8a2b0932369c3b187050dc61b944808985121a338a480c9010afa15fc23f875719d5369e2a8894712ba24446714d5d856a1d1a679c1051322242c2d749039352278c67943558e420d5451d83570de618644818a4b0c9a28bc377855108ee15f44808985125a24ce6d38a2a920735741aa8a3b06ae1bcc03f805f00ba26a44f180610c321f44336856714561ef433c87f7126624d44cc87ef0eb637021aac6f3022e35741ab86471496190c51785510e4216844f180810c3237743ad87ff0f7a028404f809d0dba177450d87b506aa23fc481899112ea263c4c38df886ab26a44f1857f0afa035c23b83551445381e4ba89029bbb1c5425684e30e81369e33c87f69b3f16a42604d5d948633ec37983570c32191c51d875f0f8a19e46ae43558dea0d541108d43965a1e72379c357022e01f44f18a330ada1bcc5238d9f0baa350c6d385c89a87123c1ab8a330ada045c4d489e30f3a377430b8df1079a2ca419a84a908d2288c51f8b1714661bcc5238d9f0baa286c1c083571a86193451780d70ada1e741918a430eda1b843828943130a229c702caf3069d37761ab8a330ada350c326807f00be26a44f1808100c211bc273848d1b82278c040846f095e1c3c377485592ea21526cfc11706ae28cc3798a471a8615b46cf85c29b8b37744cb4d3d86ea34f44764d9f80fa278c3fd87b70746369a6a1cd430de6291c519805d00c217342e8866c9a87292c51983570ada045c02f805d0c32170c07d8dc51b3e288c7028d430822289c5cc898712ea22d4192809f013a01fc03e8419084e0dd41be84489a870d5c08b8a330ada170c2df809f013a) (ReplayFast.packedGroup 6 0x260c2658a2d137e27e42a28e7514fe0c941c184d30f160c3c736844b08a20fdc0e88abd0d6a19f458144d3818a2aec55087a112ee25744ad85451cea29fc4b98975132a24bc4b8898513061a942658a2d137e27e451789c10eb61dac3b4875f1572134c18f874116062af41fb87e3089a06642808b2b0cc92c0e3de8b531c7a2c0a269c9fb1382112c22883f70e86074455e82b50d6e134c30f8b2d156539d626589fb145e27041f8844b089a0c3c18e831f0f162c343ad875f0376063455c808f00d213543a04e65893238ba72bcaf916c5394e19289fb145e2704225845107b2079c1a58a55009608340828e5705051c0e38183729c970b3c1a54e478982130c22b84829c7b18d4715c3e70fb1377e17a82f306e52d4e21085eb8cfe1fca265c0c515762a8451689bf13f2132c1be839f072610e452a8a7f064a20144b8897312de26144ba8991114e2654458890b0bd62ac4082837506ee107c210822d16a61ff455e87bd15f232043f7868716072c0c5b14c81820a1d8c55b87230e312d4e55d8ab51cea20022f5c0c515762a84265839f14aa0e4c53f880512e625d44ca897712ba256c4b88985114e0c9421c844306fa095451689bf13f217ac3fe8abd0f7a1b0c414c7f1083e10843ab8af916c620a4415897d12fe20d444e807b062e14ec3c54af981a60f9c1a646c393f627043ad87630ebe39f455b8ab904ea392c640871e8bd72aec402896f132222c44b98975132a24bc4bb895d11d6256c51689bf13f228bc4e08ab5100215142f58dd90f162acc16587e50c322cac3fb86b7044a0b7c0d5867d03ae0ab455c8d730e9a107c58e45eb8a8a0c941be89fb13821d6c3b1875f156e2ae472584d31bbe1c5c38a822d091e0ddc09184c08997031455d8aa1145a26fc4fc84cb15621e844b8897712e626144ae89751306229c4ad892f132a17ac36187fd157a1ef470c87f10fde107c343807b106e25fc4158b631c7629fc192838310630f9c41c87d88d872ad440085450cf20fdc3c586b5061e39922f5c0c51576132c55887a112e625d44ca8971130a229c3618a2d137e27e451789c10eb61dac3b4875f157217ac3fe8abd0f7a386403d883712fe20ac418831f16c61d040ba8e3b00d229fc27f832507060f9c71e86f8906328b43b489f90ed6031455d87a112e625d44ca87bd1c3201ec41b897f10561d8c4b78991121622c44b88985114e260c4df883103ce112471583d907e21f6453f8b63064a20e60c3834c906309544fd8a2d13f228bc4e08a55009604141c4828b107208b468a879706ed17ae0628abb1542132c5588ab5100219e41fb8e5289971b0c0628abb1542132c55e83f70ffa2ad42a287a112ee25cc4ae897512b624bc73c89fb145e27043ad87630ebe2adc55c87150e2e12ac2548e631c4a023c5948b5289971b0c06287d1100239f435287bd0b422aec550825513f628b44df89f913821d2c3ab8ab91c7629fc19283830f4625c44bb8973130a25744ba8983114e258c4ad89950fe21fbc20f84210bd6391c187878b0a7601ec41b883b12fe254c415892516c61a2c1f384cb0fb117ae33789fb145a26fc51789c107b20fd41f987d910620d2c034861903d607cc1068af90f321be42f584ff0c1e2aca73fc201079d39f64fd8a2f13821d6c3b18ab70e2a1c5c25584a9048e0914047801b0d2a07840b38111039d390623b86ee8d87031455d8aa10d862af41fb87fd156a15143d0897712e625744ba895b125e390473cc78b061e11240e88cf90d6d39060628abb15420fdc7208ab11ceb19e4729ccf91ac139063b18ab70ebe2ae43ad80c515762a843d0897312ea24bc2a289fb145e270472584d303a239e42244b539cea0f42269c9fb145e270435a86b70cde19d430c8ab30c1e2d4c269874290631d5c3ec834b069a084c0c3887b10622d8a711c5290e812dbe02d8831924e20c2361c0c50f7a2aec5508a2d137e27e43618ab10f4225c44bb897312de26144ae89751322258c4a38995121639043f786871c761c8c53f8ab7064a0e0c24c8b6f1c462d247174e418ec6377e3918ab6994b1a042ac85aa8d8703143e888011cfa1b0c1878447087a0a0439187bd018a2aec12a8a2d137e27e44e08ab71c7629fc1c18e410f4629544bb89730ba625744ba8ca50292256c4ca8ddf0f161fbc07b85370cde067436b46c3818a1f444008e7d0f7a2aec12a89fb145a26fc36183d907e210fc53f8e2b064a1e8c4b88977130a25744c188a7128e37863ec834b069a1d5c0c38b630e4620b455b896d1caa21e410946c388921b0c36981e503ce07846f085c31ca61e6c1e84e7d93f628bc4e0875b0ec61d7c55b8ab918ca391c73cc31d04e61c7c25584a9011e2ca43a183d1056a39d60b3801a98cb27ec4e0874307823192723ce4b08921b0c36981e71bc2170a6a1c17f0d6d305e2f385c2931f187c55948b59c7629fa093c95b12ba24c2062c727182e22d455883a11542095451689bf13f21fec3ff8abd156a151433c80c5120226544c78975132222a4474892b0d5e18d43eb8b631c761c9c37886ef105629fc106847712fe0c941a884c310460d2c0938044818b22d4558875b0ec61d7c55b8ab90e4a1c5438b848f048a350c0624e45864a04141c083771a7e16c26a1c7ff156a19e43fd8abd0f7a0f643a183c113f627046a1879d1566)) (q (ReplayFast.packedGroup 6 0x6a01cc039003500be017801a919f267c00d4087810e006a01dc03b0035016e467805a801b233c006407b924e01ea407c927101d209e4938826905f254c417481192a62042406c953101922864a988a090cb25b4432484192da2102405c96d101521e64b68878909b25b4426484792da211a412c96d10491bae4bf86ea923325fc48f48f392fe23ca447c97f111d21de4bf8876908b25fc422487192fa21c22b1c97d0ac522364be888c913325d444c4917930a38320c5c9850315244e4c28918917f261445f48979322225a233c99108cd20ee4c8883a9067264441948d19322245a41ec8d1107907f646881fc8167234405948c591a2231242dc8d110b523f649a891c91f724d448942f792ba0bda3ccc96b0f31234e4b48798913325943cc489792c21e62439c9670f311bae49c86ea90e324dc3754867927e1baa432c93b0dd5210e49e86ea8ac723ec2b1484191fa158a233c8d308cd0bde44b82f6907b226417b41fd90e607f241dc87103f906e643381b8831721940c540b3908602ca419c841016501ee41e807a905f20ec03d405b9066016a416c82d00b52046417805a801b2044006480f901e0032406c80d0019202e405800c852b1f3414a4b61805a2d825a4c03316912c1e01a8b069a131e9456c4d05802637b265fc5751a1131de3e48c7684c31d741304c31866a30c240dc3831035042e019810a83bb02540ee41d9812a07620edc09503b5037601080dc81bf008406f4cb78f922c2a18bc097062d085601182148427008c1094241806a090224fc037093d128e01b84a2894300dc2504481804a1202241c0250905151e04c8546808f007c0234045803e0112024c01f0091036e01080da98e31ef43f84c1f8ff6307a5bfc39718912dd61c98e3a96ab1fec5ba4b29807e31c24b9c02d196d153601d8cbe895b00fc25644b1807e12c2259c03f096512be01f84ae809b00e4026454b81421532079c0a10a9500a601480f281eb00a407a40f7805203da190c09f0641012e01c804a83d302740f4490f807e2d52089c03b0225045601d811484a300f4128424b807a092a08cc03b02311236016848c81f300a407c424f807a093a129c03d04a5093601e824c845700ac11548e9813a38da45ac4ff1a0922c62708746818b243c06289fb145e108c212808f116a0df41d08393157629fc19287a512e625d44ca88b1165122d64748b7f183e22d2458c4130eb61d7c55c898315661f1c3d1897312de25d44c8899511621fcc1b98681045a2ac4640c4ab0e3d22d655d80c508262af43de88b5018a2aec48784131c7629fc19283830e463202594c4130fe235cc3e38b2896ff23a46094b639b1a1fc24b1c98512c62dfa4c1c4e10e81243e55b890f15762d8c55e83f7018a27ec5178423084a023c209898296c703143b184130f7a22d63f8899512ea25cc45a87a2921f3054474c0c50862243c55d88e913f628bc2118425011e104c3918e3b116a29fc1928b63156a1ff455e87bd173e32063ad871718cb08b45ee4b6395762d8c3ad875f19ce388c55c4b638f4225cc4ba89951bb235cc594cab315722c0e27087770e81243e47480c5086227ec5178423084a023c2098a2d137e27e44e087fb0ffe2af455a8e3b14fe2c0c4ba890f16c6123c25584a715622ca433c879d0a9e16aa5b1c7250e2a1ddc6b44b038f7a261c4ca88310fe123a6062842d13f628bc2118425011e104c4748abb130722d455b8a2f13821d8c3d1897312ea26543f88d730f7a1f1c55c8abd156613843a387e5055a2caa474cab7018a10c42198423082627ec3fd87ff157a2ad43b187bd0fe226544ba88e90e4e2a842a286ef0de211dc10d84c304a60104145495b87022cf24a6cc610d69251e112828c92172e7448048eb92de2eac68c48b586fa0e0c45a48a992ea22a2453c2250de121f64c2894c906f0634226482b8cf23912414c7bd1c7a1dbc03d883712fe20ac3a9875100b51b0e3a084ff0ddd134e0e383d08997156455840c5818a2aec55084d3073e29541c98a7f06fa132c12a8a2d137e27e436188291ca120d615683ce905320144b98975132a25dc4ae895b12e2261445383250f7a20a2361c4cb1ca21d7c55c875b018a2aec269839f14aa0e4c53f880512de264448588b112e625d44ca8971130a260c192837d145a26fc4fc8831156a20d45588c650d8520d6082837506ee08b464048318ed21dac58144d389a62ad40628abb09962a8451689bf13f228bc4e08e3b14fe0e0c3d1897112ee25cc4c2895d12ea260c453895b132a20d443e830f063e1e2c29d8e6707060c943de87f1083e108403d883712fe20ac4188b6291af061c3ec487d906a031455d8e3b14fe0e0c3d1897712ba251c4b88985114e260c19284d3156a132c12a89fb145a26fc51789c1089611441ec83f703ce2af402587bd1bc221f241ace3b14fe134c55a84cb145e27046d3831f1cce134c55a8e3b14fe1d8c55b87690ed6031455d83830f4625cc4ba899512ee25744758971130a229c1928aa104aa28b44df89f90f7a1e0c3aa87231cfa2ac470c807b106e20d44bf897d1056235c4108e57008a391a6d3c75f15721d6c0628abb07061e8c4b78991116225c44c288a70996112c7298c6515612cb66d3807a89a7031455d8aa10f4225bc4c888b112e625d44ca892f12ee25744ad8971130a) (ReplayFast.packedGroup 6 0x1bdc3a18747091214b465c4eaf913217cc2fa8ee30dc613ac286814f099e23c466a4ead8a8a3b223f0c5cd0f6e0df46fc80c90fc20d324decedf0fdd1ce63e48e750e7226f455e8ad315b62a3450a89db1592186c1938a0b1d4715444ca89991c0e268c7578898937b26f473a87c91d5a2ac45638a6d146227f455f8a811582154c30d838d0f4a25c44b78979176e244c5d58da10afe17d43f980d702a63a8a756c9bd1cea1f247568a651516282c769c99518820e1c3d24ead8f9239d44de8ed91d5a29c456c838d1da6342276cced914dd3ab619387c91d7615644ca89991c0e268c62088991b4216ac01b8f010f4a0e3453589af1d593c0601b8abb13ae3ab2598cb3112dd3ab630d8eac9deb1d043ee87df16be3bd24dece750f9226f45588abf1582186c77b872115862a8c77fc7631dfb318c3fb49bd9cea1f244de8ef69df710647334ef988ee083437a4ef78fba1f7c37785071deb067c3324ecd849635460ff86f0937b26f453f8a8515063b3453e85510c3635424dec721137a2acc5528acd0aa236ea779cb810fdd26f63908559137a2b54750cdbb154d26f62ac83270f3e26f477985ab0b5a26747504ef391f6266440f4eef81ae186c2bf4ea18ab200dc24c8aa10c361d8c3f789951332381c44c8da11d5926f62ac8721156e3b2430d87f7125e381c4d18ea10af91ce673a87c90e7226f45698ac90ab23bba778ceed15c13bbe7758a0b132a268c68a87b30bb6298a776ca0b08320dfc11b8ee49dd71c845708ee99b762aba773c20d0de13b966ab8e669d9b1c84543849914f93ad63708dd6937b26f475a4ec98e422aa2760c3a30f7526f673a8ec90f923b344de8ec09dc71b843b689171dc3264c3f74ec58a6212b24dec5590f3e282c4ca89971332268c6e48da10b5616b475b8037091e26744de8545092a12643fb86b51d8a188430e81a71d121d6c3c58313062a2c724dec9bd1456303276fc7631d8b274451f8c0c9d131c8438a47398aee39d43e48e8915a62b6c5468ae7159229e42ac8327071a1e944b8896f189e244c48b8bab0e713a267448ec49dbb1d7c6ec4e899cea1f2476e8e8914ed3b7673a8ebb132a31047678eca9db715a424484749d771f245054739871a2e4c3f9841b083a1fbc3c987a512de25e46258da10b5616b475b803708c61bf428e8ebb1b46083c39c88649db32b4476bc38d1dab1e94769ce9f12dd3ae6189878a8e73202c39c8eb89d9327147644ed1883a106c58e4ecf871a1e92766c9c9146e3032765c9d9148e3032764ca3318193b1e4ca832d11313b1651189b518193b0e0aa8b149d8326c450f8c0c9d7f176c5d04ebb83663adc01b841b0fde14744178b2d109221bc75f85f50d62053c75d4ebf864e188430e8cd507b60d4449980a50716037275ec54509813aee1d581d9071624ca75cc0ad0bf53ade04c80950d693ad64e68a3b18193ace5e487de9d6328dc009800f00222472757cda10b563ab675286ae9d57120400688da9d4b118c287857f0afa034425a84f11d493aa619389169d1b3a340ab4ea7834e02b40bb81569d4b120446a88dd10061b942504ea388363a3a750c5ab096a1abc4958e9f9756282a74ec84d1b453a6e48b89929d3318643ee4e9783b23a56408886e9d272ad4559867115613a4643481d89d1f154c30d86af0d62144c417886f03b205dc0bf85f50afe381c48d4e8d98762c02745c8f3099d31563588c550c5a2c72744ca0b1d0f2654742cc411d071e94740c3870706299273ec7c90f8e2a5273ace75159639e63408ac09ceb19d433c8abe9ccf0cb41b94e5795b2187c5684e5393ae2b645088a4514c21ac435781d703aa39462a1853d163938ee078840506c138de08285b09c470e241c38a4c9c1b0e44021826a9bdb07040f44de1860a0c241054da784921c7a6cec2b50e853416295874096a31f0c3df8a9a963300fc01d85c4942f1f043df8ace94271b8458c4a0f838e05ba505c4190fe5281e2a280430981280e34d85330d3e02240e587810e1e17124ffc5330f021a7604486a08d371a74045869a93f7021c04186a093ef15a43ce49f38f1e1e442d68d3f06ed27be0e5811893d72d4456b49e7866e1e72026c09b0099278e2cd85990a0e19a40cc804d029127860828a5893bb2afc30f8ac093ab006410484e50e9126e64d486690b2d26a62cd819d0b2d267e19c856b0f3926463e087c31529261619082d30e8525fe01f803d0e3d169e2d3837692fb1bdc4b5c20112d525d63a186f1041225aa4b6c4e308e925ae16a822a92d32bec2458d9c92cf1ff465d49658ade341200dc9c5003525864e0896692bb27744b24953939a258249fc9d912b924f64ea8952927726f449f4939936a24f249bc9ad127524d64e88938924f26c449b491f937224d248ec9c9124d233e4d4891e8073269c48e4027804e00e2017c9a1005d023e00e88ce809b009c026404b804e012a023c093008d011604980448093024c02440478062011a022c0310089012601880488027004c04740118022023a007c00f011d006e4ff801a92cf27ec00d4965942e006a4b0ca0700352576509801a92a7283c00d493f93ee006a49ec9ef003524ee4f3801a9273282c00d493793d6006a49ac9f30035249e501801a923f278c00d491d93c2006a042c0850035020e041801a807f00fc00d403d807a)))) (q (q (q (ReplayFast.packedGroup 6 0x2af453c837f1de219bc33c8ac917f22d7407d8f430e423cd45704f458ed62c027a1c327132a35546f94ef194f20dfc7788a0a9e831d8c5704ef1957a0c9c4ca8d551de22b2420c83751d7e04145314ef197f21c8477844f38d6a13cc320c05b124619024e0cce913813cee1778c3c938327045178cb08e7314ac45a42959e760eca136c7c904da0a5453f8a851506186c33a87391c7f2a14541867514151ce64cc8da10fee29f214ac26d052a2b6c538873915b20e345bb8e9915962ad4538838d0aa638fa79fc6e31e671b945824cff8d0a1a0c7878cfe9c7f0c9c3d28971176e15f423b87df1c7e1bda67fc6e9100e2c0420d87710fe11ce61368295156a2b2c2a98a7115b61ce4799894f14b6035c67f88ad17863a642bf4f3d8e421bba67fc32719fd3cee462899a9e670df41c587b70baa296a792c7211deb1d8c56a4ba188ee2bca4a7c5d517410a5613687390f920a544a7838d1e4a19d433f867d1566271c5008a3515a61e944b8896f12f22edc6278bab1b423bd45808da3165a21a47998f371e72333c2be857f01b22c6c2788f0a9e7318c43168b1a9e6f0e34780c3271e013cce5598a351402271c1c683270aaa155c405820f069e24cc06c80d70af20f6c0ec8b1b1e63150c35b4f259dae0a52585c61d1635253e3e4894f157a2b4c5738675141619d430d8553132a381c6678a630baa3c924a7c3270f92253c75d86750cfe19f455989c7140228d45688ef516022cb47348b0b14b20e2c06b8f311e66341c6678211120a242464588af069a0f7466a8aa5008611fc29f84c29e6b1d8c65b4f3381ae0e2c19386a90c6218b466a83db04220d4c45288ad112e2f0c6218581195e11742404f318cfe19d419385550aae3cc47994b0b8baa1ecc3908acd0ec62c2a799ca01138e201c1078c3b146a0c9c1c580d7069e229445688bd1786310c5528585195e11fc0eb8b1b02b20f6c70f4ef588361fc43ad87711dea2b3a798c7930a9e28d450089c70cde1aa42bc86310c5a3cbc7988a590baa1ecc2df8721091e2db45664f3187160d3c4568aa5188632ba797c20f042233d2796cc8b10ad3c8e30d8553064e0e2c06b8ccf11fe242446888af0bea0eac1a64d0787162efe06b8bbf199d253e4c98913132a0c9c1d4894f15762b442a9861b0cea22642f984c50e662b8c77a87df0fba1d1c0cf82d7060a199415b85071393080437b494f932e37244ca83271e4619d433f867d1566280451a89c9146e3cb43908d07159a2a943b185450f160b2c18987df165a2f244a784e90eb13cb651a8a01138e22a442a8e07064e1ecc3da85d506fa296455280d7069e0d34657820f04220f743548ccf0b0a3ca423f8cd49a0f28d450089c7132a35244c98721159a2a943708d071426245c24985571e0d3c8e4cc8da11e461f745528f2b8c321fda794c5550aae200a793c62d1c113c8e4cc8da1132a381c79185530c36333c79285d50d5e15145294f258f661edc1d187211dda2972791cf230fb92f165e289329e4718643fb8aa0852b29e45378675052a29dc74387ef0eb63bd468c8a74852b29bc33a8a6b0c36154c14a8a751e4623fc5d587ef0eb63bd2791cf250f6e0e8c7914f258baa3c8e2bf80d714990a564f489af143a0c9c50589951326226445f89131e1e1ba414a85f50be6053c0aa8153098e1324405882d1b460f6c20d83b09e4319bc07d8b5c9e3f15844054f1d8a322c7278dc457094526f651e8a09163909b613689bd15b6273451d8a71150a1f8456b8ad9071a3c663d1896f17563c263af8cb6937b26f413686750cfe19f45378a8315a63c245684f178f463c564b78f13975632da784c9c9146e1f84567838d146a28044e38577154a1e944b88977189e372464585450ebe3c22788c76d196d3c3e3738f0d8abe245a785c1d90d6d3c26193838d0f160c54189874d165a235466a8e4707ba097c1a54f07846a08c45824f038b9e165a4dec26d137a2b6c4e68a3b14e22b6454287e1071a3c0c56b4f059b9e1e8a781cb9d1a3126f61368739137a2a3453c8ed595ce3b2e1c68cb98f923b524dec7c9197226f44ca8c410f423b2a76ec61d1c1126f637d89bc9c1314fc3574cb98aca32e470487c9141626544cc8c411b421e845238aad0a8a1abc30c85970fce122c5e44cb98b42173c65c8edd15a23b7e47587a09dbb3b7c76e8a769dbf15dc68c8995133238046208da10f423adc4eb8a61155a010c2a286af1dbe188430e88db0e9e016a780c3db04220d2a76fc6af0c3a391a65cc57719722b8c4e98acf14ea2aac76c8a5f0f4237646b0804312ee1da430e8c8b0982130c72384570946237446a4cb999721f741ab8e150b1e00ac37b426d8e721f242e687b30e4209b45698adb151a29e457086751dd909b62e687b30e421594704826d0cde161c2478f010cea28ec56a87e10ec63b7c56b4f01946e2b343b187e1159e3b7e37087051d5f2d0c4cb8cb68fc332e470a87dc84db17342b28e0904da288c606426d864e17343d987210f6e159470487c9137a26544c989991152244c6d087e10c3209b470a82c119723b7c3578eaf0a8a2a9276fca711dda2b52757c37d064e22a45c88d491aaa17342b285a11d6e1abc7568eaf0f26157c76c876d14261c1424785c501f60dd42878035083a106c40988e30a8a127a76cc545155532e63ef82dd05ae) (ReplayFast.packedGroup 6 0xdfc7c74f91864e261c4c088a9113222f41d983b103f61cec14f80570422056406883509f1f0c9c1ef8f8d170e3e1e4ca89931152301445f8ef11e022e641d986371f0e217466a4f8d864e0f7c4178b2d10c63e345cc86370c7233545cacf01058e2e544524f8d864e261c4c088a9117a3e1c1d94f8b94e20c9c1ef8ad9071a34244b8896f117e2eac1d887f10e620a3c3ad874315ad3dee19383df0c5e2e644c088bd17560ecc1d887f10fe60bbc7bd89b49f131cec14f4f7b8c5e2e644c08bab0fe619f433f87f107be0c9c45e83b105de0ecc4c58da1130e22a47038c050bd2307459b8f7b143a27a44178b0110c6056406c83510afe07bc7b94f7b86fe3dea7bec0d906a13dee7038b370fe619fc3f882ef18ce22a419389331de23c041a6820f01ae3dec62a8f7c936b19f433f862f1732261c62089b51d0629da4dac5e913693e1e1938ef1069a3e160688158936b18bc5cc89871152381c19383df183a26d41c68a11148a2c0461d8b3702b203641a8857f041e3dca59bc557166d26d63178b99130e381c60e898b1b4226045d58c4111520c9c1ef87a512663bc4780834d1422291410780d113693e0e5a18872986b1a1c61a4f818a3a16aa7bfcb2d0eae3352623c687188e31fa7bec9fd146226d27bdca1913ca26d27bcc38d064e0f7c4b8896f180a313c45f8b991e6e24cc778834d09f6083c068857919aa20b4405889710ba223437381591ea30a7c1db49b584da00b633e802c84db2cb47a88b00803b09b400e89b49eef1d8c5434f718ebe2a224dac9b515193d865968b011e723d847b98d4e9ec303540668f5199aa11f440349b5944626d465849c18cf23d4a00ec26d003a2b6c51d89cd196126b63af8ad6803b09b44e0801d14f226b45318f5115ce035c1c587c913b6292450a83271ec20d3445288ad117a2eac5e18f71041e0844505867f0cfa3dd4580841b07620bbc3f84f759e72333c7b9c5550aae201a7b8c0d7064e0e2c2f48f5115ce3d841a688ad188622945d588bd0f92292450a841907660ec43f987f103620bbc33e8b0118763dbc6578aae9edf06c40eb86a902b2155c6834f6187163d8420c8ee51dcd3db62c08f6b88ee1bd2772c7c90e422b843b182371dca1fc27b0c38b01ae0c9c1a788ad178622945d58b1107b60f743e489db1492285420c87f30fe219fc33e837506e6377c07e822f165a2c046d1880b19aa3ce423e4f5181ae0e2c3e48a49142a0c9c2f4880512e2313c1a7841906913bae10282b6935b29e41bf89ac9daf22946278bab18ce2b2462ac56d0baa2f924d6c5e914f226b457387c90746253c56486790aa23bac3da4be59166264c1ba87f3178b03ec5f249ad93b629243e48a150236203420c8f68901b1e944b88c4f1e023bc44bc8da112de2eac3e4820f06923d4420e841b0fda26b200ec9c104da1f2476b880d003a0e347b0480d803a3b5c4068f610f4a25c46278bc4935b26b40ec8c549ed30c9c3d28971189e0d3c06b8f011de22e444bc8da112de2eac4bb8c230fe21fcc33f867d1ed22cb4580886919aa3ce40ec8f309ed30ba417982629ecf024c04b826a9ecb0a4c1db49a785de2c72406c3270bd2008c10782111ec21e944b8896f12f22edc6278bab1b423bc44d3880d1ea20d243f6841d083631544d681d901ae26842898c7f0ede1abc3168f2f16de3a7e48b858108ba210a4d0c7a512e22edc74f480d9342277c65843498f4a25bc5d587f30cfa19fc3f88971189e3bc445f8bb7041e008c193880d117e2edc108820f00460c9c3168f391e5e2dbc58089170ee21dd4177884308ba0ec41a48580934f269c0488cb0901b3a7440685550afa3d8e22e8916901b203440588631b4605647af4f6193b2291c6584f5f85de0ee27a8c7a512e2313c778896f17562edc3f787f10cfe19f420d8e9f965a368c5808cd51e7211f44058e9d8aae03446a7447d8aaa11f42be49c5864e284452289c5114a2c4445e837513a202b41d949c5864e3bc41a680d1142229144e889c5116527461ba8ddf1d3a042a4e2c8bf07663cec1d849ad90d221ac5968f39005b144c357401d9dae0dfc76b89c5005a274433f867d0cf21fb419387df0fba26b41ec84090c320d544528b2b162222f400e89a1134e0ecc1d882ef105e368c427837506e602b4085822f1016155468349d18fbe0f644998e9f114900b610687df0fba10241aa8b2b005a1be4390876313a1271665b8f510cf20c9c4ca88a9135b1f7c3ee83d908120d541a68b2b01ae27144a789ac9ea31fbc4ca88a90fbe0f6449984091ea23d761aa87dc9ea33d441068f5b805a1bda7acceb71d2e1ac27abc5550dce22627aac2ab0e853d4e2a885ac9ea32cac3ee4f4f8aa22262778c32707ba03641a64ed79362287c65849c18f9209b477889c11dad3d26009800f00793b5e76b811f94f22b9c33e867f071a1e944b88c4f1e6e25bc5888977191622fc1938f490fda047c1ee8f4d869a05e41d9411f8eb6313c53c8ae7071a276c5248a151e9e0d3c1ba83731bbe0294116823716022b844228b1b0e3e0374557848f023e3d327a7c75b14f22b9c1c689db149228541b98ddf045a08dc12b8b0115c22c6c38f8aaf091e3d3629f84c09e97010c1344f4994f22b9c1c68f169daf2b9c76b8a789e8f30ec447829f076e029c0ac4f438086130a778c26d1382)) (q (ReplayFast.packedGroup 6 0xecc3f985ed17313e4e20c8cd31f262ad419383df0f7a24cc780834d041a083c0648fe113022eac3f887f31e4a2fe473a4fe1959628e44e58a05064e0f7c3de8b9909f61864315882d1bf239d456087f30ab226544c98899117e0ecc37881550e42202c3718ad49f272b2c19383df0f7a18945cc8987130222a45d5834d0fe6035c7c98e7499a72b2c3de8ad919a60f7c1938b990f4a25c44b788bf17560ecc2f687f29fbf2b645bb8ad919a63c0456c8acb0836107451c89cb140a2e6427d862b16362c047ecc6830ed23c127ddc005003a1ef420c8f4d1fae271c5008a351f6e1e945688fd9114a22bc5d5898d1f761fca7eccfd7146a28044e38f4d1fb20c9c1ef89331e02083c75f8a591f7a1fcc4ca8993180a22fc5cc8fc507660ec427d854f16de3e5c44c889500ea1cd2748ceb7005a1ac4596817f1d213f6e7df80cb1fb53f762b2859a9fb719d401686af16022c6c40384eb0abe17ca7cfcad119a628d450089c716ee17047cf4fd9864e0f7c20c8fd7138e280451a8ab30c5e2e644c088bd17560ec43f887f3170e0bbc33f8f8c9faf187c33a8b9918d21fca655c62f1732261c4c08c4117561e9465587f2835b06b405681589fab334c5cc4fd3893237027e8c1b3035204b27bdc1af1f2d00167bd85e9003a1ef40028a7108320dfc61eca391396281419383df172a261c4c088a9117a2eac1a683b30fe21fcc5c38179014e1dac0d88c3c972b0c9c1ef8b9909f62e5431e817d030e0ecc63ac34d11522302490c327173213ec63a863d0306061c57c8c5f025d18f631e8811124131d61088f01059631d41354d6f99a60f7c51c89cb064e2e646b78fcd830e3f265bb834c9adf13ec31e89231f2a016a002cf7b0bd20c9c00e83df0f7a10640028a6b143a26bc2b38d6f06fa3f243f98995132622a460288bf173238f41d983b10c660b1c416884710f23f3453b8fd1070229327e8c5db0f6d3f361c78fcc9f9f00444934fcd858e3f2c06e835103de084a7e5c007014e084c1a84fc986fa19e45368e8117f629da6b7c9af143a0c9c1ef8f4d1ade1fcc4ca89931152301445f893317320ec416181ef0c663f1e4168fc190f2084a6b7cf4d13d2287419383df0cfe19f46b78987130222a445e8bab069a0ecc1d887f1014e3cea6b7c67914da19f433f866f1e9a27a44d78a1d064e0f7c5cc86190c661a9c4d387a514ee17346fc85970b0e032423b848f069a29a44558c8b0971269e193897112de313c45f8bab12660ec43f882cf134d00163de837f000921061a880a701b91cee008893e800b3f042b385e9064e0f7c7a68fa51f8a261c4c088a9117a2eac5c889331e020d341d983b118ce1fc43f9820f014e0bbc33f815910c2218c423889301ba0a7c3b6873b113221040028fbd146235bc51e4fc59e9a0c9c1ef8b990c662e5400087f3132a264c4cc88a9117e36845c8893307660ec41078eb71f872dbc7e24001973218643cf832707be19e45f78001146217346fc8be501922ce25f7c99d17de2e42000c67f07be2e545cc86331e9a0c9c7dd8811000200cc431837502b222cc45f83b29e9b0c9c1ef8f4c9f4b17a419383df1f4a261c4c088a9188222f45d58b9112663c041a683b30762319c3f887f3041e029c177867f02b2218443188471126037414f873b113221040028fbd100a29127d2c5e9064e0f7c5cc86190c662e547d28fc31f8d3f167cb88951f893f0e7e1881b13ad3f1e3f98995132622a445f8b9112660ecc1d88cd5041e3e5c4468fc580ea1d2c14f4fc39f6e3eec3d28a109f833ee462ac37f064e0f7c62a8f4d9c7a261c4c088a9117a3d3262aca2d137e17a419383df18aa1fcc4ca89931152355460288bf06ea2e641d981ad0c663e5a62ac9f9145a26fc2f483270cf23eec7de8ab1180a315452a4fbf9c7a2bfc57c4fbd8cfa19fc19383df1f76261c4c088a9117a2eac1a683b307621fc40658f3a9f7719f433f832707be2e643198b9516362c043b587f1132a264c45488bf1f2e0eca5cac32717293ee651689bf0bd22aec1c687a51f6f0c9c1ef897112de301462788bf17562e6471e83b30fe618cc33f8f969c1318cc7044fb581920d427d4cb1b1f522c027d9c76d15bd3ec616d817508213ebe4358b0103b23eb629c86b49f5717342ed8a569f5319f401685130c663a5c35a47358e6a0a7a7d3c021003e01540954fa5864e0f7c5228a2d0ace024c04c87a512e225dc6278c8b069a03242ce84771f47130c5144fa1915a310c0954f9f932a23045cc86331c7a106c20e832707be24cc7808f97041e2c6c5b783b71602225433e829f10521fba7c3c41b083a3e1a7cec9331e023e6e1078b149f0f1e944b88c4f1e022c6c580867d1f0d3e6624485969f2f0c9c780834d1022029c43181589f0f2654497886b1f0e2c027cacb771e6d3e1e28981d90d69384e0ec8e129ef70c9c00e83df0f7a10647bd89cb147229c47c58f8700ea3e5c1c58a5b129e2b042a886891f2a1fca7cbc32707be3e5c3f98995132622a44d18c05117e0d345cc83b301ae15e40d68a5b0b5a253c5604f97864e0f7c0d8868907662b0446088a9069a035c7c9c94f14b53e1e53885e91f260dfc51c89cb064e0f7c3b58f870fe13e4e53885e91f253e564ca89931132301445f8b99076218dc31c873503f60b1c5b78895053d3e4e50289cb1472) (ReplayFast.packedGroup 6 0xc9c1a489d714222b1c2b68611029610643f8876b16023ce41ed88531e01271633c867d0cfe19bc30c87c9064e271451689f915762ac41c682e91d9e15b44b8896f0c2222fc588814b083232dc7338ddf07721d7c1178b011edf223c14f49c58d4e19e433785e9064e27140498a4514620e3476784190ada25dc4b78c8b16220dd407d85c914523d9624784c0938b19e433e867f0f923dbc4eb8a1108320dfc65b89c507b63ce47a24e3f8f92282c193867f0cfa19e471f8a1d135e27a453b8a6b1d021e9420c8cb71d3a25c44b78bb7189e2c444e88e671bbe035c6678b01069e07b47b94e3f8cfa19fc2f487c9064e38fc1c58f65145a27e455d880505d2106465b897112de313c45f8b1119ae0dd47338ddf01fa08bc5808c3b111e1d7c0ac8ffb853e0ee27b2c38b0cfa19fc2f4832701ae3fcc1a48ae713ae284420c8f65196d0d2633e867f1ec2106c1a44e3f8cf219f433f87c9064e38fc51689f915761bae1c68419196e1e944b8896f162227441ba8e671bbe001c00480af046e2c0448b875f0dd538fe71f86790cfa19fc2f487c9064e3dbc4eb8a1108320dfc65b89c507ba0f6c3b58b2d1ca221a40ec8f758d6e24bc7038d55166e27427b7c3271d9e25bc58884190a1a341e019803506f514361c68ecf12e2313c5c9850c85270e2c3e487f3083610743f7832701ae3fcc7b789d714221da47f48c3b1eea0f6c1088f011a0e22942ab8f73117a0a4c1db805702b13dd650889d70716035c7f9811b1ca624bc70388a91eea3fe6107834e9edf0e2c06b8ff30f9220147b089791b4200b266bc32707ba335a7b2c76b1eca381c4548b371e023bc41a7820f04d93d963e4866f0bd20e2c06b8ff30692275c4ec8a471422230433c8ac70ada19fc33e8b011eca1d6c19387630ebe2b8c7b783dd1f2a0ec27b7cae314220e2c06b8ff3160230ec49788c113ae17a41938e510d6e3fd47b78ff79f2a0ee27fac88f18760c9c107829f1ee63dd41dc88ff02b2225c00486ea8693035c1c5867d0cfe1f2419388051ec225c40388c4f06920d3a7f9c099012a024c35b812f10aa24ba7b2c32705820f6c1088b2b1a0e18447b9814b1ec93fc612d870a9ec3035c1c58327100a0ba44b88979176e313c6218b93069e083c7b08033006204aa7ddcb430e153e5614787429ed31f243f9841d071a0ba41da8ecf12e225e46278da117263a52785c1d910d6150c58d4e3f81320254522880d8d6e3164767450d871a1f244068f68876b0e343d28b4b1de10ba61c68f94803b39447854005803a1ef40028a650a1a29fc17483b51f7638fa1daca8b191e38fa174c005003a1ef42868a7f14ca0ba41da8fbb932a35547dd4fef87c20b1c1d84feb8ed63ae27f4c41d08362c027f1c539092a13027ddcfbb1fc62a047f3c419065a0e1459e4fe38b9a2fe43db837d0832399c11b8721150d3eee75f8a4e9d2b1ac435781d909ea3a521dac005003a1ef42868a7f05d2159c54283b51f76282a28ec5130a3a13027ddc6190cde19e435486a7150217345ae8df90b0e1edc2cb80fb0192123c1be813508ee293c53e81291e5a12e21dac50d14fe2a141da89871aaa282c3378679150217345ae87b701f60df46f9c32d1be50ed65058fe3196d0ba600282e9132a31043d08a8a85d30014545801d0f7a2a147f382e914150cce3f9841b083a1f64357802d07c213d458e42e994ca0e443d28977184625c445f85e9144227b44d9867f0cfa3eec319863508321fc41748b0118762c6c1f082c707620ed4199815885d30e441744fbb8cfa19fc53283910f4a25dc6118971180a28844f689b30fb20f841f184190fe23eec174c2e905e609a40218a7c9fcf293c545850d14fe159c5428a0b1fc319bc33c8a810b9e3a04196841917bb1e944b78b111b111cce11b8bdc8a1b28844d98a850c5e3f8454186750aa638fc4ca8993133230144898da10fb217d42f982d109de0f8c1d6805b113223d42328733099e14343574fe194ca3f841c28fe915162a143178a211366293c7f589951326266470389a3180a36843ec83e107c6253c54086790aa23f9a7f5ca851fd210645278a8b18ce253c5404fe38fb20f841f18fe29fd33a047f0ca850c5e28844f689b314ca3f8454584191fd2261c4c08c051c0e35545d58c670fe21fcc5c38a810cfe3fac527832d06ea399c6ef80fd045e2c046d18f73101629f423d857c9fd715b42ea832d17c93fa65428a651fc22a2c20c862f144227b44d987d907c20f8c7f48feb0fe626544cc8e071aaa368435886af09ea335419683751cce04741178f290afd3fb6511800f0026004449c4feb950a29947f08a8b1fd218bc3ec83e307c2106451089ed136619fc33e832d1fc61fc44ca8e071aaa0dd473380fd045e08cc1364fe3950a19f433f8a2113da26cc7f1497592ea1e727f4ca4f0c5e1f641f183e1083228844d9894f150219e42a88c67132a266470389a31b423f9e69085ad0d6213e4408886f1fcb069c0ec4fe1950a18bc51089ed13661e944b8896f12f230145d58da10fb200b41f083e31fc21fc43f9867f1fc71dac7dd4fe1944227b44d9841d08363eee5808f938eaa2c6a002c005003a1ef47dd837f1f25263e317898e9f27001400e87bd1f263eee5388a6f08323f5a7c9c005064e00741ef87bd1f762b2c20c8f93114a22bc45e8bab131a))) (q (q (ReplayFast.packedGroup 6 0x2b443e48993064e156448b86fb148a275c4ca89a30b56118c1bf8995134615642d585ad133236844548f010526273430e8b1b10d6237c5ee84a10a8a3f9435a4bdd933236844ca89a300ee384a4e6c6b10d5e069c785463b94ee2654454838b1e02335c5688a4513ae2ab4279c577133236844ca8e010086151476e882d11b2391a23ccecf14f1119e647801c823f047c00e41dd803a265462081dd14f20ba67678ae683bb159c2f48577003a26547008d5511520c9c3268c8f14ee275c52281dd14c210641bf837506e603ec556854505d22b1c2e78bf10b32165c24780c908ee12f412b834e85d32654454837f1e0226646d0810905260ba21a4c5450fee060c35a42e983163a52149c9991b422654454832707ba14346a2834c83bb007464785770bd229dc1c5899511523c0466b811b0ace193468089991b42264c45f82931e02291452389d70f920c9c0ee87e507b22f241d984e91f2d0a4e08d8a4513ae01d40ea84f31ca5077652289d70aee106c729818b89f6190208fc995071a170200ec327003a047c56d8a7115b20e3475d866f08f2296c0c58e750b9e10642b28bdc8317296c538838d15b60c9c0c585cf16ee0ed20c5ca711582159c3378adb0c9a18440a587c9064e0ba4767897112de22fc5538349189e1a1c34485670cde2b6c32686110296183c26285e9071a28ec4e68a39139628142bb832708363fa4417891910de07741498ad70e9a18ec58d83dd03160d2c06480cf041e167440384770ab61b9c2488466852719342b382930c1d11e63378f3b159639d43418685083232dc2b28ad9071a28e44e58a05064e2a9c021880505d225c44bb896f189e322c5888cd71bbe0dd41b98b0101f603f41178b1b0b92201c2478479097d3cee08d8ad9071a0c9c2b3864d0c2236242cc859d08ee20144bb896f19162c4455385e5008612fc247841906ea03ec2e44f37864e313c489835101ba00240aa84cf0bf5047e3e4811f14153c6e02184be9d7b071c30a451d80861472747c4630b5536260c780b70051047e00e87c90cde19d408f8ae715a2276452385670c9a183c20c87f10ebe2b8c149c4db052533fe0c7859c8edf19d456885670cf22b1c530837f0b9e0ed41d5cc4f17c9047e00e85770f92047c1d5838f0f4a25c44bb8dc9117e19d4337801d0f920c9c3b78a6f0c9a330c0a58a69069227a450e867d0cfe106c3f6807b11462c2e2a2878b05960c5a3b7c3ab071e1e944b88c4f19ae2e4c4bb8c8b0cf219f433f8675003a1f2417484190fe21dbc5008a350ec61dac7288da311c22a94429c043101b130478d84c28edf22fc33787c9064e1934661814b06911bae01b80311d7a27d21dac5670c9a16640648d0f06990eae00e800510020ed433c867d0cfe19d43e483270756280451a86ea8757186433783aa8a1b0c9c7fe43b58cf219f433f86750f920c9c1da850d14021bae3758a6e8a1b19e433783270ace143453c8a6315920e3476785cf12de2c4420c8d888a1b19bc32683ab9986052c1d543b5813202544068a1c87571f2474087a512e222fc6878e1e8693343c1d9429397921f9200ec7c9003a2b6c56c8a0b156a29c451c89cb140a1f24193829315961a0c34283b505d23b3c1a489710c4617b445f8b1b1fd22c047af87f08693154c538838d1472272c50287c9064e3b3c74e8971176e313c48989170afa33fc23b8ad70dee08344b589330e8e1d0c262875b0bf20eac3f8429394e20e3455a8a39140a1f242f483b51d9e0a4c4b88619189e22fc20c87f1170e343c193834d07660ec406881b11e750a4e2f48a71071a2ad451c89cb140a1f2419383b505d23b3c74e8971117e10643f88b870eb61d7c3b58ad7052606c47fb4293917e2edc1368b01105e30ec49281590d160ee42a881fb122d00763e4832710a600743f987ef083a106c1498a1d13d229bc53b8a6b0aa6186c68c87691fd223cc664850c85271f243f9841b083a1fbc1a4838b052626fc51689f915762acc40282e912e225e46278da10ed2335c7f48b1b1ca2187435742938f921fcc791829315a218c4316876e86931f243f987ef069226fc51689f915762acc1c687690f463fa44b88979189e368479b8e8f0c422c2a747c9f9145a26fc3e487f3083610743f78769105e21bc1938e271d220f741a643498f921fcc1a4861b0c6218b44e38a01146a2b441c68ecf18823e1a1a4c7c90fe6106c20e87ef064e0d245688a11148a34643b48fe91c7f23cc286c5531d1e24bc4968e071132244c2be85f308ba13b426743499d9e3da44bc8da11d6d007633a867f0cfa271c5008a3514de2acc568834905d23b3c1da850d12f2106c7f48da1105e3ce4437801c90a738fc4298eba9d3f1d6c7ca476f81ae0e2c3e487f3083610743f78327100a0ba44b88979176e313c6d08b93069e3adc1078f6116de01cc63f876f1e5e3a7a7fec3dd1071389e0ec8e510d69214e30c83270cde19e44298a7714d629b42b68611029627a44d78a1d0cfa19fc3e484190fe2271474288c0938b0ee41d982c505de3ce458048538cf219f433786190f920c9c4e2838b10a626fc51689f915762ac41748ecf0ada25c43088c4f117e052c66b8ffd0fe20ee43ad875f051e389a7fecfe909f62c6a429c38b0d52035c4298093148a04bc6228ece90a70e2c33c867d0cfe19bc30c85e90f92) (ReplayFast.packedGroup 6 0x2f92709c327130222f41d882ef0766261c4548e2700f620bc580889510c63e442ab8f7302b2083c7be4c558f923f5c62a8ab290830f7c3e483270fe626544c989991152301445f8da11c4e2e6471e83b307623fbc70986330c5e263c147882d108e1d2c55c8b170e8e136c747820d10813a3e24686f69ca31f247eb83df064e3a3c3f98e510c5e331457f8b989ca30e2c72887c9064e3efc7eb89bf13f23ef2747c38b1ca20c9c7df83df132a264c4548c05117e389c5b88f0117320ecc1d8820f0c663f0a662c38b1989394e57f834c9ca328b431780d71fe5384e516862f1d1d13ce5b88f7b09e537162b285671ce9278e3b984971b8a31fa4eec55b0b55000600e818b07be1f443e4832713ba19d40008e75146e15942e68e131ca229644f180c908320dfc1d5834c9c2719d451a8a01138e19f43e4832707163efc7de8e531fd2261c4548c118eaa32aa000c6790cfe19d41ef87c9064e159c709841906fe00047a68987130222a46aa88bd069a0dd41d980a7021630440d64e95980a2f92713c02100460d42709c5670cfe19d41ef87c9064e0e2c7df84190002261c4c088a9117a0d345b88f0107660ec4065820f02b2218c4498bab0fe21dac3af829e9a7b1d5c76849dd83160f7c00e87c9064e384c4ee8ebb132a264c4cc8d55180a22fc6d08b991c7a18cc30f8757138e28d466a885d1c4e0ecc0d68d3c9c4f18cc30f8a35138e2c6c4358a01083a106c7134e91934616ca747c099012a1aca729c7c9173238f4319861f0eae271c51a8ed09ca31f241d184191fae29624eec3df0f920c9c1c58fbf1d7626544c988a9134630141a68b911732032406586190c66187c6fc8a01146a27747ce855b1d1e226271fcb991aee1aba709c01d03163aec4c98c050f92159c2f4841906fe3f126b7c28f0eb61dac14f889516de1d0c5204d45813239424d3c37f069925d62d88c4b11c913ce1db820f053d119e75b8da90d690776390897483170074002818b0ff629e20c5c01d000a062c3fd8abd03ba2b4c33a861b08ce26646d089a688cf186c33a8a49142a35120eec9db14922854279899503ba0dfc23341dd933236844cb8dc9132622fc4ca89a31aaa276c5248a15064e077453183a31ade2abc2a287f71e4e1e2c35a863106260c5458d8faf083a069c69e4d6f94c6276c5248a150f920c9c3ad87690ed61d7c5728419009a2abc2a287f71e4e1ad431881d11b52069c0d28f5307660ee456483db051e17545b78749028e2254271810d053e07ac4ae4d638aa216aa0eec9951152381c4ed8a49142a0c9c1c580d719ae0772279c5e913b6292450a87c9064e3aec33f867d0cf213cc531841906fe32dc76b876b1e023bc45808e511e7236a47ba44f38cf219f433f89db149228543e484190fe21dac3af87631602204c4718aaf0a8a334c4738c4f117e13ca669c04319a535163e483270fe61fbc68c841d08363c8c3b48e3f160134f61bf83749a0308346b14cd39e8613044dac47b094513ce06b838b064e3bc47808ff5069d062e0c589b515a600742798a630bb60e8c3dc841906fe3b92279c67513b629241c58cd3132a22a466b8f0109e62aba669c6751d7532ae1c58cd71e022c6a5eec1d51639062e00e8419136a2f744ca8999115235546d0818b14c6176c655418b949217a42bb832707160dd407d810515922d743378aaf03161fda5eec7c918ce2b242e68bdd14c632ae1bf83a31dca1ee25eec7c918ce2b242e687f30cde161c5ae83270716123c07d8aaf0086151469e84c0936b00743fd8004934f1fdc557418b9e020c9c5c8850d0315047e75e860e803b00744d38a7706fe2b641ef87c9064e047c20c8abb195618bc5cc8981117a2eac1d983b10fe226d43f9411f948a28444eb8ad914ee0f7c3e48327023e2b4472b86751fae2e6420e841b130e26044c588a911a22eac6d08b71069a3c041078fdb1d21269e00e87c9134e28144e58a3914e20e3466985e917ba2ad46848f8b083a106c7bc4cd38f923f7c6694bdd8aee0e342f48d6e936b0bbc4da49a79d022e7400e8bdd13d226bc50e87c908321fcc5c3867f0f4a1f247a683df12e230145cc8633134d2f7600e8d010f922f7420c8fd71f722aca680c62f1fa92f7600e87c91d7619d408f8f9f0f4a271c51a8fb6823f1f2420c8f4d0aee1f2420c8fa4803b00744ca8c41023e29c47678ad8823f00747438a7706fe047a3b7c6f708f325ac3a3429392d61bc208fc01d023e3a1c53b8abb132a0a4c5228a1113ae119e33e867f11523bc47808d551c0e0c9c20c8373045e08cc5808f39166e09b2149ca77157626544548ef1064e0a4c55d8a77132a22a47788f01148a275c4cc8da11aaa0c9c55687f70a8a3ce435a886b03b210741dac1a706e90a4e5228a1113ae26544548e0701ae07761a7820d1a5e16142c0862d1e5d047e00e89951c021f2419381dd0cde19d408f8a7715ce2b4420c85670c9a1dbc308811b1b12167423b8aad0a8a3d0a08fc01d132a310423c801d132a310440281dd0cf219d44548327023e3a045268a6f14da173c1da41dd803a1f240ee846714ee0a4c7768ade8c7725443ac42938c76298453b89951c023554454832705262b1c2b285cf17ba0134556854508320dcc1ba80fb0b861714247852f0d3e07040a080c9069e083412b8d2f09792f761bf8a768527)) (q (ReplayFast.packedGroup 6 0x1dac3f84a378d0219bc7de809d014228dc32386da9f8b2e144564fc3834e076a7dec02b12cd045e7de809d0142045c36f4fbf8aca16627adc6470fb900ae0158f5a9f7b027405086dc9f7300dc01985ae9d97208402349d9800a3b2c52389d912cd3df619383dd1ef90bce17980049f6f20bc58089250d16154c58d847f0c4615f2179c7c9064e1ff450a8a4915ce0ba4557838d12e225dc4b78979189e22fc6458b111756310c7808ed51ca23ebc20c83751cce32dc1178b87036a0bcc3af807b13a222540568ffa9f5f298c0f3866f071a313c7808aaf13b6292450a87c90d121a1c3408ad308321fc43af876b15ca2c047d78abd0aa23bc458d847f09f6316a7d7c5d90ace190c30786d709c2136c0794e51871a3c044ed8a49142a1f24352804319ae367c5648fb71f5e1fc43b58e51157a035c65781ab105e21bc0ed4e51808619bc2e585650b0e170c24780fb098204b42a081ab1ca13ede2898fb58a3613026cfccd700863c043e486890d0e3ebc3f8876b105e2c044378cab03b615046cf812c9f5f3b442a084f91e853e964b78f9f97563aea7cec78b07b20c3c2244f918932097638287930b5500160028467003a1f2451089ed13662a14532825d0cde19d433f867d0cf22a0c540856d14fa151420c89c5165a204c7c588e3130e26047008bab0fe21d6c3af876315122a1c4298a4f0baa16fc2e184a90956043c0868fed12720ac43a149c58ed60c4c4e24f8b8eae3e1c3aa8cd49f0f18d41f187d884bb119c00e80050f922a145328a7d0a8a013420c87f3132a264c4cb89991c0222fc6e48da10eae09743c589b314421d547c383130a8a1f244f683490fee1ad458d87d71f5e069470f425d8f921fcc3ab89991b4226547008d55150a29f42a28a2113da26cc3b587691f162f7452785d5144227b435786b50c3218d43178da914fe069c2b28597065a0dd41bd847704ba130a5eec5450fee382435a863517b93e2e2a28a2113da26cc1a487f71c121ad466a862f0c3e07445968a7f1506068c0ea8567149e1e741d185db028e02fc08c4f878a8a010c7a187f70982115c31a862f090623644164f7b925e37fc7048cd495df268c7038aef1ea53dd623b8d20800b119c3e8880100093d3643b82151c1937365ce8c7088cf00740028a8d0ff6119a4e2cdcd0fe1119e00e8a8d1e9a3dd45458a8514fe29943d0896f17562c444bb8c8b12e222fc5db87c9144227b44d984670cde19d433f867d0cf22a0c540856d1ef610643f88e810f9228844f689b3065a0dd44e88557014a02b44e2857e9ef72a142a2811b0086179c4a284c09e4f10645d844678a8a1e844bc8da112de2eac4bb8c230f923c9c3fb87f30fde18c423387691da20c541678e0c9ef308dc7334f75803a29f27b7c6e504621c1a7b4cf35150d3d3600e8a8b1d02007454587c9144227b45428a651e9a29f43d2897112de25e445f8b11175636840168f690a8a358435b866f0cea19fc6e28a830c9a18440a5832d196e377c70f81811b513da654287a512ee322c08d85451ac23d0c33786751b8a11dc541864d1ec318447afcd890b393d3600e8a8b13da2a145328f4d149e29f43d2896f12f22eac6d08f5f0a8a119a7afc01d150a37147f044678f921fcc3f786b5083a106c3b4818308cd3d3630c85770f9228844f68a850f4a25dc4b7897919162eac6218a7d008615142608f4308ae11dc27b84831cd23d342ce80c9025e1aa43f987ef0a3a3fa27a6c7c9144227b454285651b8a2a043f98fe31fd13d1e6bb86b29e7712442d54f378d5e06ac35b4f2395f61232785c5530af93b5e24889dc9d7b041c4054e9581921672728ccab160134f62e785989a0f0b9c1344c3d8ace19342cc401d8002001400e87fb15b629c43e48419187a341c3f8875f15ae1d6c3a18f250525341e55a83df1472272c1938995132622a460288bf17320ecc1d88fef0c4a18dc31c874b051e2b2c4088b6f15ae31564318895162e1d1c26d8e8f041a0d44068857902b2226403a873583f61cd261ec37f18aa37142bb83df0f920c9c61e85e91cea173463a8e95173131d619386190bda37e41d980c918e931562bb83df1472272c50287c9064e1fcc4ca89931152301445f8b991fde0ecc1d887550e9605f431e882d16de016c66a81550bde211c44a88f5113207ec14f880300f21b8c56a87210de208345b8838b1e6d210606c847f1da113ce5b7889507be0c9c27948318c6e18e469e42ef883610743e48fe91da21d347a3418b96021d7c7b740018f920c9c0c587d107be000450e89e9106229ac3178b99130e260470388bd175610647eb83b307621fcc6338b870fe206c4177866f14da2c0461d8a6f0ada052c53586110c2e14043368175166e0562418c0010316007420c87c91fae29bc2b389e9135e287419388410fe6319c5c387f10cde19fc536876b0ec617342c38b5d1b4629cc25480fb172e1e7405f892703d609041bd8831180a22ca420ca6f0ace26bc50e83df064e26544c988a9180a22fc5cc8e3d07660ec47f786190c661d2c0a5828f105a20445b78a7510f2218c44a87431986185429688411f960562420c1a300ea1a8414f8df903de3ed2000c18b003a000420c87c91fae0f7c1938e51108219fc33e867918aa18bc5cc8987130230146aa8bab0fe2341c7098a35143228c42b685d506fe) (ReplayFast.packedGroup 6 0xc9c1ef88310f92000c1c589e514aa295c52988f90d121a044204003864e0f7c41887c9107e23e40018987130222a445e8bab198a0ecc3f889e514ae06c43408e1280070f7c1938b990006189431b8639114a33144f28a570d120a52039c37f00e524961ef87c9064e301445f8b990eae17b41d98755124305f431e4073933624845b183df0f920c9c03989c512422d8c00188a51249000e5cc86390f921d5c31b8b6f112a0f7c3a58625064e22f45d58f5107623f54001829e924b24845cc86390f921d5c5b18637102224941ef862500e60c9c352834d0af22e547cb82950d160ecc01b80331182268c2d74b958f9237ba039c7c900ee01cc03c86831f1d24865b1899b12412d8e3cf832717dd266e3e4899b147a2bfe3ff8b8893371d8c5b18fde92430f7c3e483270d4a24844cd89c5930e26044548d55117a2eac5b88f0107620ecc7ea87f1041e06c43af829f112a01ec019837493370f7c3e48b99172a1a042f689f918ea27f2490c7c90d062e1c6348b9491f31a1c28d8511196a295c0218cc51f8a130241fc32707be20c452a89f915622a8434080431242261c4c08855115238045d58d9e8e631ffc75f42ef8f9223044ca873080e30f7c3e4832705de17742eb85d1106210643f98995132622a44d18c05117e389c5cc875707620ecc3aa874b02fa204443180710716295452b86251e5901c619383df1c4e05f45b78895105a2dc41a6820f014e0a7c03a80711f2e202c31285ef15623cec5504831812a28645168c5f1451007e010801f133a2e447d089aa89e704b442d891485df0f7c3e4832708321fcc4ca89931152301445f8e2717321d5c1d883b30eaa1d2c0be84f306fe0bba279c7c900d601b403787ff1dda2e244de42ef91520c9c1ef8b71041e05f47138d5516de225414f82eb1ccd062e07f83df0f92001447c84f313ae2844522818b05de20fc418838b14c2174c2ec8aad158e2aec344868710830a5c4c08e13179d0a5e2a883df0f920c9c5cc87570c7218dc3a58811105a2c6c4318b011faa26544c989a3113222fc1d883b3052e05640d680090b5e1264432483f89e60bbc5228a1113ae0f7c19386810bda2b1c4c385d30b9622a45308cc5157520c627982ef148a28444eb83df0f920c9c4188987130222a445e8bab1ea20ecc7ea8b87157606c44e28b00906313cc1778a451422275c1ef87c9064e1a945cc8b950c7218dc7a888a5198a0a5453086890ba62b1a177ca451422275c41f82ef071629842e985d9155a2b1c55d86871ca2261c7038757106234844208d0a907f106c20e8a451422275c35286830d023fa45968ac710d2174c2e58aad14c22aec41f8aff1ca10bbe5228a1113ae0f7c193899b130e260445488bd16e20d34780820f18222aec6628ef114c2174c563868705dd30462e58c110d0e2b1a4cdc41d148a28444eb83df064e1a945cc87570eaa266c72886390d0e2044563886f0ba6076c5568a6118bf035c6628c5f195d266e52289d70d4a2aec2ec8aad14c2010c490418b86fe10642798a451422275c1ef87c9064e3d7434186850bda261c4c088a9117a2eac5b88f0107623f543f8820f031517b6342868307be1f241938b990eae17b4314862b07662c6c4628b0113363f527aec4f3148a28444eb83df064e2b447ae8987130222a47a8834d157603246554f5d89e6291450889d707be1f2419386a517322e543aa86391ea2229414a8def836206d41d98def11810a561ef87c9064e3e3c7cb82951fa93d461ef87c9064e22f45d583b31faa2e1c0d88f8c9adf1d2c57144f387be1f24193838d0f4625c44bb896f180a313c45f8dc917562e643ab8e2706963f5428687550e96083c27983b11ade1fc2279c50d064e0f7c71387c90fda3f7c66a84f3111a17b47a8473187621cc43f84f2d835a3d4a608ca4514223fa44e2ca4513ae176460848f981fe0f7c3e48327000a1a9420c87f3132a264c44288a91882301445f8b990eae0ec41d987550e960dfc0be832707be389c3e48b71069a1e8c1078a451636335440888f9111a212414f807500f20c4c4e282eb1f2e151c134862500860ba2608cc1114c139464188b98936318a43158ed0931b23144c642e982aa053c06e40ff800a0ba407f8a790ff226c265dc55114d503fe174800501fe394251bc52101e503fe3ff8a3701fe32ea655c5670c86166207fc9db149228543e486a50bba175c2e88a63157a2b2455780ff01ae1a2434389951faa2c04417886f107e22b45e18c4319a232bc0c181da907f035c1c58ef11956076c2a0847f195e3cb47a1445d907e1a2a07fc0430aa2035c1c583271c0e215445488990b0204ac1a78cd71e0211fc22e80ff1f353b9623785290959149636c86df0a4a03ca76acd4913463e42728c2e9000a28dc3ff87c9141626544d18cbb0bba175c2e88a63157a34b45644cbb88320dfc77287b2946f1ffc7ae8fbc93b31fbc68c876315b9259e2eb87b685d30ba453c8967000926c64d88a1f1975259e4d88a1f12cd0bce23b80c90b010ba61798327000a276457382e9155e3b541c6897112ee25bc4bc866f189e322c5888bab188639445318faf03ce2b242e986d90dba141420c837501e603ec29185c693b300144ec8a371fb53f8606b8cae9fb719bc7ed8fbc9fbf026404b878a9fb7027405086f30db53f563e4841b1f97))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e844b78bab18ee282c739801a9fe741dc5b987fb127e1ff44a98407066a31241b0901f132a381c3f2802b01920cd404188cf0c32067483c891d02e20f5416a8e151fe6258283cc02b119e08a4595501f8056032419a8083119e1f940ce9079082641ec63387f3203e006a83dc02b0c32233c3c787c7123a2cac326822312c2249c1c38d4ea0f300ac19a8c31079e05c416a8b2aa0ef2dcc3fe89530ff624fc203837d072a10c43d4896f175641e448f87e500560cd46188083119e41dc0c98171079e2cac16a8364a0f300ac01e803f0f92106465b8bb10eb61c7c49a50778056020c0ce80f50c9a24740b887c70cea30c4505891ea0eb06542274df787060c945eb4b63872637da288c51116c541ce3ad876312fe24d2838c1f5048141be33c86aea0db16bc28d85aca0d7040c2d681ab025141a670c8b2ca0cf041409450658ef23e5a831c6811a31418624c85590ce216aa82fc4af0b9141460219050a0bb0f9c0698352a0b71a1c63f4e258612389282cc8010899414e2ac9052a0af1db46b95055845a0a22829c6810b59414624984bea09f1f1c34087f2a09b156433885aca09718bc69050498ff61ed2823c60f208b14cc3a05043835206ac3f9494192821e2a126c309049941060f086d6a07f0cc42ab8916a07b11ec58a503b8f7e258a81cc6250f821f6281bc5530c4a15fa81ac5450f1502ce06880b2a06718bc5cc4fdd8b9e3f72818cb8713a140be28d8704a05b2e5c120502b8ff23d6a7cdc2111f3540a634384950b55409e3af8d72a04b1c943dc50238fe62e1c22e4ce58ada2472456c0d70aa2241c1a688a5115a312c6218ce49a4f154c66886811a4d33b60958ced06ed408624c8e44a03f19d46f5891ca03b092c38f501b88420dd40da87f2a033108408083749a6734cc2d75017845a1c6280ac64d2027159c2ce501187de2044465500f8e4e0012420c5dd108140361b1842906c9402e22c84cca01322ec1bb4d29820a34a468a5007885e1b62802c1090b590fa640888cb07d13e2e3e18f8aa0070e8c09f5001912e25ba615c237070e30ac3d14fff87ee0f3a7fec40706c93fee1f883ce9fef1d743708bea9feb0bfc19045eb8f9210742f54ff38aa615fa639c76918e53f963fe87de9fb739b43c54fc58ed21a1c3fa4189831206146854fa38f363e8a7dfc3c1056d062e343818a9f5f0c741864fa38ba6170a7d0c41f1bbe1fc27cbc2b30e853e3e0e681c707a53e362e88f858ffe314a7aec8fb19c5346e2a880d71a3634527a8c78904d536f62a88dbc9e7731843fb4f2d895a1c7a780c2f516393bbe38481031e0d3bb644b89809d7b1fec3ee4e858a561852728c40707ee0cfa713c5cb1f7d384e11b86e31d7a0dda6f7c0ef06c136e62d78dd10e110db61b684c09b3f126c24e8b04998b1034207806896d31f7c3ee840d081e2da25f6c7df0fba1bc40cf8bec996b154c77749078aa2035c483858096732ce445942eb87a20b5c1eb429d85d607d414e4c918f2a0d2a58fcb1f0f9e2a5a63ac7c318d32c7c54b4c5f94760044007895298ab00dc58d8b9498532c4444b837506e61b8c07e8101160d2ef61ef8625069a2ef42bf4c11872a31225f7c1c302252e5628d8b63836e2c025a5c37505e20dda4e2c55b092216ba4cdc0cb06560d32492c5990b36067c61445098dda142247cc011002600ea420c1e7029120fe3418c7e9063171414bc52f16510a5625f89f4852702640498fa283f71a0c3f741dd8aa617d20d8c0b5005103fe3e48327000a03fc1ef8003143a26bc4f4841903ba07ec0d887a114ee20c42ee85d10fe63f543f88b87149a29b453486890d021d7c06b807b052e22544c38981115222f41a882c3076106c61ef87c9064e25c44b78c41180a2eac5cc87570fe618dc31c8b1b036107ee4f489af143a1f243528a6b0bb2175c5268a77100a0a544b889250fe507763e481dd03f629dc41887f10eb61d7c3b18a7514e61d0c3908292906315dc4d78a1d07be0c9c4ca89931152301445f8b990eae0ec41d986250c6e18e43a5828f14de20445b78c5514e907ee0ee89e9143a0f7c3e4832703f620c44c38981115222f45d583b107663f545c3883e906327a44d78a1d07be0c9c5cc87570c6e18e458d8e8503631f24460899507663f545c381b1160117b606b880516960d320fdc1dd135e28741ef87c9064e1fcc4ca89931152301445f8b990eae0ec431b863916de21ec41841dd93d226bc50e83df0f920c9c3528a6b108229dc0fd892513263f543f88b870eb61d7c3b18a7514e607744c38981115222f41d883b3036201ec44a82c316e20df4174c7ff0f6d0b0e0f782c3053d07764f489af143a17b4537856703b907ee53589e9135e28741ef87c9064e1fcc4ca89931152268c60288bf17321d5c1d883b30c3205f43aa863d10222dbc41685ef02aa212443d889903f6084c4058b7106a2118c06482e91bf204842d88a6c908327a44d78a1d0f921a9414a87f3124a324241fc1b11b4621e4418ce81069607bc1618212852b0f7c1938995132622a460288bf17321d5c1d883b30eaa05f44088b6f0c7a212443d85ef113207ec109834b06a20e3c174418b8ed212546dc407386a23e141db407183e6084a00fc5510b5a34cc3d2400381fe0c9c00286a503161e7c038841900e617742eb85d1000626ac1c5801e8007) (ReplayFast.packedGroup 6 0x2043e087c31d62289c346856d169f2d3c3ce50cf818637c419d88ce99df286c1be838f0722288c50f822719dd43263fe90c8a19b138c30750cb88da1e72864d0c90fb9431e050809d218e1b5a864c64706ad431e34685a7146543165d58b110fe61e4459e50c383d6233a860c2b5119d30e61c785ed01ae30e285fc1d50d6142f630d8eb0a177101c3f250b38c9a0d5a70bccdb04c1235e6278c0507ce0d4c70b88d6a15b094c1414ff98aa6316a791cb43132e24026ebc5511bad3a6e0b686149b67174408b4d39865a3e0a691c8b3167934462ac8e9b209d2c8e731824a818303045914ce78c32353a2d4c3291ff1169e6d98a3f0b521c8c50f85a701f628ac4ef809d013602444d281050212041c1c38a1b0f52051c0a0897112de03246278bab1896339c6888ed7192e340c5824d118b5236cc51f8723143e0e1c3d48971176e169c07d809b013a041450d8141019228ac85a86192172342c5174ce7870e339a681c41f0ed61fd2673c07f00fa020419783951ff23fb264bcc4b175640a43b48c3d8f1e1fba41ec41f0ed60c4c119883c8b5336cc51f85a701f6348c3d2896f175630f452587bd0b5242d43f7875b216a16840408d191486325c3778489095a1c5264bc0611e461bba2d4cc3d14961ef451585a701f6348c3d2896f175625c46028bb713be02444d286190fb20b442d487f30fde06cc17a876921721d545808a2f03122c6a2d4c5a701f6348c3d2896f06ae312c33c85a91476190c5178e41215930f66d98a3f0b4e03ec69187a512de2eac4b88c4f176e168403f807d01021bbc3788477041a340c7f68c97145e12242568c3d019216546884c3d80fe01f40408c3d1d621f1c3408ce70fdd325e04e809b0aa2160406480d7192d340e37886ef08ee03ec04e809b044234e451785510b0203240a08d02a16308b438d4d398912233c2b580e90b3230f41ab4d23813a026c69c45a78b4e28bc69185a1013a026c03e90b321621e92859c55112e225bc5db8c4b0b5a42d430c8f2b9c8215f22d3ca2b2172348c6d98a3f0b4242d466c85ad0b62123c795896f1aea2c4485990bb045a169a85dc75b0e393cae2d090b30f49348e515807f00fa02040308d231e5628bc85c8597216a153c2b385690b5a3ac427289a30f8e26546a687ee9e5736cc51f8723143e28ac4ef809100fe01f44d280810aa21e844b8897712de2edc6028dc9189616b482985af20da270434490b51d6228ec30c864718b6292c23f84b50f7a1f64168818916363fac5804d2388ee3cac85d8a2f18b61e8430c896f216a348a85dcf2b145642e485a8cd90b5942e630c83570c8628ec85bc6791ac13cae03f807d010215442ac8a2f1d623cac33c90b50c8628ea795cdb3147e1e844bc8da1188625bc5d58551145e122403e807f01021564758854f0e4628ac6ba8d190eb6290c3a190b7195616647958a3aa16f287c06490b714360e44021812aa16f01fc03e808101de03947f680ff119e0ad451350b58142027433786790dae28ea859c09d013601f4858c37d0712286c857c147029202d408c50ad8aa2028404e809b0b5616bc337867901f628ec36b86190afa2edc4b88d390f4936ce6d987a112de28ac855c4990ec609726d9c7a112de2dac5d58679147601f403f80810d023ac404e866f01421b5c3218a2f0aa2191c52587bd0c321a1c34489df012226943d08c5b12e22edc6028db30afe1f640c284f905a22c6c58087750e160bc463850a981de1662853c245050d38a604f809d1c51429624387410a6211d22d3c7970b4d428e6fd8a9aa14306744b9909f802e03d21fdc33506be0fe61fc83fb00d142761738fca976b1c945da509b8fb21d541f18cd49ddf2dac625825d0b5616c43b987930ab61574777425d96d6312c12e509988f615ec1a9834d059e07c41958b14a12f0c2c213808b0efd42562b285cd0b2d3c7e2af8f1ea1270cd46f75091831a05c2847c7dd0cba42361ff87de9d1b17ec2f981af02fa3a32845c55315f942261238716a10f382435786b10a72060458e50858c86389a841c337067241e2840d03f065e202a83fc419196e321e1b9875b190d3a162b38e8519853de650d80110026003c49b45438a8618b48374b6995863de454940bb86c602ec70849dd88ae2772015c02b16d133160158cc491f300ac47c4c0d805630325f6c02b17d9249601589249e9300ac7a44c6f805631ba3f0c02b0fc10216015808493f700ac4fd40838056020a01dc02b0075021e0158086807b00ac01e4b1980562c6201fc02b007d25fe015897e9c2b00ac70a465d80561972708c02b1c2132c60158cb0979300ac5e44b2b80562caa599c02b166501a60158068a0f7067c0c983d29d671f1c34087ee9ca300ac3cd803b007e394430c865712a63acc49f87a112f2368483f801b0b9219bc83d507f9d6624fc728865712a61e844bc8da10c9a247430c867120f541e6015879b20f13ace72888cf0cbe00ac3fd8eb29ca339443f2507d89fe13927dfc2d71f7d41e62e68b18a0ef06440b74ff3857e0b7a739c02b16e61ff44a98407010a3fcc48f87e50c3239cc8399077127a1d7c65b89991b4241e448e867520f71fdc49d507780561f9404387470a0241e4272507385aa0ada80fc02b20e539ce0158b730ffa1fec49f8ff3123e1f24203907712a600ec01f835f0f36)) (q (ReplayFast.packedGroup 6 0x1c8c04f809b0436429a872c20704952f661168bd8a01340244a550d9846e0c940508a3b0a8a010c4428d551c0209a413383771e861304189820f08ae125c86c50e38baa0462870c5710ade233a86fc32506ed437648985f2a17b42f451750db820204b286cc9df0122269408080fd1609435e1fb87e4a1ab19f460d50d3884e1122440c3771102099a4adc32512b5434600b8028a193360c3f84f3189f63cc27d6c67d1f59431e33a87eea18301fc03e80810f8e1e742b38eb0a16b26544d18f52a0cf15d42b988ce9e3b11bc2574c938ed61e2a505c679167a34fc71b40a1814228aa4eaced513290d5e0828e64822f17646c341038ab21a0466540a1a192292c08b87ff148e1ef41ab8103145e028404e87a112de2eac6498a330b96159436b90c70cde1fbc68c875b1486282c51389d50f3935ee3158629163527561ab8103145e020403089d5067a165c57d88ce9927045c8648a4b0ffe291c3d0896f18962c445d58103145e277c04885a70bb2286c64986870d1235ec638876b1602277c4d28105071227141ba832f0662201a6bdc103145e01f403f8081022e324c3408eb10ace1a2434387ff148e169c2ec8a1b0d7e432452587a112de312c5d58971189e0d5c4ef809108261064513860f198604141c48dbf138a2c046bd816d13be01fc03e89a50102138c86788cf03d60ad440383cf07b20fc44cd8fec9a4b1e043a14c93820628bc08b87ff148e169c2ec8a1b0d7e1e844b78c4b00fe01f40408c931b223ac2649d0c914961ef44b78bab06ae040c51785670c22183c68c8a430fde1d6c03f807d00be01743a18c93056e333600a816e992705b484c4117a192292c050809d06ae1b6c64987bd020628bc08b85cb1466175c523866f0bb2286c69a896f17561fcc2098979188617a4352809f01222694666845106fa1d543ab863d030e060c8334c93820628bc08b85cb1466175c52385d91436028404e83570db619bc03f807d01023ac42ac8d2486af040c517864306ad040e64981030142027403f807d010215442a98a330de63ac42e9868d0dad324e0818c930bba291c3d08971176e040c64985dd148e174c51990c9149642d478e86392181430e3f981b30b5943063de87a112de30d45d589df0122269470c8dbf1efd3c760818c930ba628cc78e86870d12040c2ee8a470ba628cc85a90c914961ef44ef8091134a1e844b8896f180a2eac3ec82d1031233546df8b2c9e3b43245258103192628ac2e98a330bba291c85a87bd13be02444d287a1031625c44b78c051756312c3ec87ef0fe616b416881890ed606cc58e4ccd8f7a027c04e897112de30145d587d9199a1fca649d0b50206432452580a1013a026c03f807d0102045c3ff8a470b4e1bcc36b90c70cde3ac43128c930afe03240a487bd13be024403f807d134a02041be83950f463fb44b8896f064a30144898bab1622406c3ec87570be61fbc68183e71e3942d6864875514953e062a88c5a9ea318e43ec4f018c6e11fc2be4dab813a026c02e8149028e02d407b45918dde1bdc13d872888e711cc2f941038b2236ac2bb8103022e16842f14daba192292c3de85910206154450d80a1013a0d5436d8a2b0cde36ec51f8dab1beb0e5c6f4c7210f6936ae2a8809f013a01fc03e80811fda041468a83250702245445688bb07b237d459e4103820636aa675c5730f39040e50d83892192292c67586370c7216442a88103143536fe3b582a3883e31c2081c7a512de312c08285af1a2a2c444bd90c9149602444d2810316962cf43ab8c5482070cb4513832514460cbc082906d2192292c4ef8091134a1d2c3ab810316de2c6c5ba88951602287c151883c8207040c34485ac9b67147c7c04c3598962eac61a4b3f8aea2cfa6a6c22106c933ae8648a4b0f7a33aa677c77518e133ae5158cef00fa01fc0408ceb1d6216442a890c9149615dc3d08a4706aa36cc63580610e96290c377848d0ae6138c3078d4d181d36ce1aa87ab0e4242d46df4cef8b22154450d85a10aee25c44bb896f176e308c6458c4b0afe15f4668847714461bdc377820d044e287c5158cef093228fc3908a470bc6169a677c0430b5e13040908f5099d717a41ab85910b4215dc050809d00fa020435186d70ffe178a2c8ca330b22291c3ff8db298d726547038f2a987331ac81b4591a192292c3de8a1b0aee16446778a2b00fa01fc0408a331e0233ac8648a4b0f4a25c46278c05176e37a47f690c10fb21d5431c8c38a18325c48648a4b0eae035c5db8a3300fa01fc0408eb10ada1bcc4ef8091134a0f9c1ef8a270c22183c0b687d70e961d542bf8a4319aa3ca427190c2a1331fbc68c875b14861d0c27190c09bd34324525807d00fe02046f48eb09be318443ce83351be133ae8648a4b0aa618943d28d4f12e225dc4b780d7176e30146118a230afa40e423b847f08f60b4437b8ceb041a089c50f804304ce07e40fb88969e03432452589df012201fc03e89a5010219bc3468eb10c4a154c3d28d4f12e225bc06a8bb7180a244c5d5857d207207742f987ef0fe611fc16881af0a323c022c8c3d9143628cc8648a4b00fe01f4040859121a21e944b88bb7180a313c81c87d91d6218e431b868d145630e45118de9946615b4379874b1486183c2718de89873277c04889a5213230e2868c6f314664324525807f00fa) (ReplayFast.packedGroup 6 0x2ce659c8b3c99f700040088013001e2572670c30906ab00041aa4c93865a41fa5cac7931d49000e12a8002945f154c5ca45ed871e17b200ec34100391df61928a2e8ef700040c780688ccf1dec046877c8cc7198c032866698bb1ef47d449cd9d6e27325f7c79521012ef601b8d9e972b0c9c5de40ff868203fa525c7c31fdd291e0118f2e94871f0c7eb4a3f8f8a3b8a51dc0351e0d28ce3ae8eb489a313448524a2f8702346a515c0951b5126f64e789bc944f1f0c7c34a238f963c3a50fc5331a09144604c8510907f1f1c41f4a1b806e2e524efc7c91c3d1cd61638734934b0c0477549698a523c72481c20120e5233e05e8bee90bf1d2c56e481780020044007801312691f8e000800f002600444bf46f3800231721aac0111e910976094885b121102861fb87e2813f1e343f7409d8dc230aa000c001145502463178e411a41020600a82211c2101fe064858480fb343c1a540618cf2126425c825d11c9017e19d879c80bb098424c8ce0800302441aa800114861d2c75e8a4a8003028403f805f010201743c080010e860824467833d056d000600080a100c21234040807f00ba1e0403e409b8cea1fbc4cc8da1035501f604086f280bb000403080a1091a024439086f100ba15ac3ce83551d7a01f202ec72106aa01744678221013617346fc87b9074600a203ec09f013a01fc03e805f00ba240c101822b119e0e8419e841121a502860488001013e027403f805f0102006423580a1102e1fec525874b14862bec3a38781056e3efc3908335078e1bc411583a10891205e865800081430064048800100fe017c04080a115f61e0439087b50de20e5c60c822a8143028451d80910a8a0004234847700fe02043bf8e89147e205c25c84c3093228cc4a78c151bc6286a40bca4311ca2eac40b8cfa8de71e742b389688b4f15943ce44678ada183a0d5c6750c3e1aba048ca47014228ec0488a230a8a1e844bc8c411b4206ac85d8a4b0e961d543ab8a431e8a19e48678a328357028451d861920de1bca048ca470682169c3d0896f1756292c050800100fe017c030881701221d6c3b1874315f628fc24690b30fca0fdc51382b7214e119a048c0a11476000423b89771916151426189791b4225bc5d58dc913be02443c581ab0cf2325c6ba87f50d6a0d2409182e7036636a20d5ca4b0de61f941fb81aa902f028451d8a4321da34ac519467187060d322d3c0a11476291c4ef8091134a1ef43d0897112ee25bc6208c051b922eac71e85450eaa1d5c86a8f4519aa19fc596909d192506ae65b8a268137020400c81ff095a1c6a000c6ef035628cc0008a4706aa1c9c3908a1f147e126404d86f7044219c42d385ab0a9e1544517859d06b21e722d3c3550ce212640508a3b0a8a01fc03e805f010224444d18c4b19162d0c49784c10b4e1fdc02182b714360cd43ce8d9520ce42f2338c0a1147601fc03e80810cde19c475890671be1026e0008a47035628cc37b8727143e1c8451f849912d6026c5b5826114861d0c3ad8dc08137028451d8721147e12643938a1f010201fc03e8d411b0a017c115801512d6151404e809b00ba239426080431436169c4a488fb0b5616bc33880fb1d621e742b380f7027e1ec40a045a7814228ec24c854511ca13044aa826114861d0c3ad8ff10f1500060508a3b035628cc03f807d00be02043cf88170e46287c37b90ab148619e42d385df0bca42e486c8fed1a8208ac7678001002a25bc5138bab1aba217c8609098a1b30884077859d0ad615a446750ab814228ec5198e298f4236ae4b78bab1a5719e468c48178dee1e7c3948227102e06ac5198a3f014228ec33c87a9215625ba612c5b11702319a5aac015005106ae2d086f300fe01f404090eb148e1c9c3909095143e34ac497895903563fb41bf8a3f046e020403f807d1fda0c94040807f00fa3fb4517805f16661bdc00a820d1112286c1d18daa9113010c6128d5a835728fc50f80a1147616843799095145e15144ef8091134a08dc7148a1b070a010c5aa8a4b0eaa1d5c31787f70d6e1bdc0d581d7041a2c6c1338889170a130424b8b010ece3ae2714c09d01360e742ea81490dee08841ac90e09a57028451d85a10de643ac5239095145e1c8451f8727143e027404d8e071a9234ac714837d046e0e1450d8b550baa292c0a4862f0ec6032438387930afd38a68758a470e4e1c842d086f3212a34ac6aa88850e4228fc3938a1f046e38a450d804315e6099a714c727143e1c8451f8237013a026c1ce85d5028e03ec1bb8379065a104c7148a269a57355451f8a1f013a026c03f807d00ba02047f6837f064a08dc86c8377143603ec2ea81411a5603dc2e28017095d43ae646899521d6292c3a58a430eae1d540508a3b0a8a265487590cf149543be1ec8df6a19f168437980a1147601fc03e80811e8a19bc33a8eb10ada183c30884e3219e1e727a2c0a1147626543de90d5125e277c04889a51bfe1ad43f78b1b20863d12875c0a10b421bcc03f80810fa243b43f290eb080e0fdc3c08a270e46119a876c5a10de6028451d807f00fa017404080611486346433a866f1d6215b4308860f0fca139c1fb801702dd43ae03f805f0e861f9437b820107ee0ada870d0e10f3943a66358900a1c7035c1c0834c9b57017407b809d013601f46d590e3027d439e33e8c7ea14f))) (q (q (ReplayFast.packedGroup 6 0x1a3c2998d5d21ae27ac2ef866f0676104c391804d00be182438f820507aa10ac21483f107b20fdc857918f23322b2455e877d14c546663de8e298fe6265462087a11add27ae4f58ae715922b947148ada93d743ec6b787a112de2eac3de8c7118ce27aa8cbc62f18b546566ae86670a6946368ca86ed06760064246918d09fe3574309866707961c441055195867637aa8c9cac70cf22b628c8c31f05bd346e64787f28f7f0c9424c87bf1a35463e7528a8ca31b1bb419d8019091a13fc28186130a6a0f2c25887138e26082a8c5c8b312e21e84530895b158d4626281848ca2e7021404180870e761ef43bf875b0ace190c3d0896f175631c43f784130cde183c39f84db01e61b545e886430ace32ac0c7917302de10fc0f383cf066a362279fc087010a0ae449e82d70fca1d2c67d4c299852225c20f8f3ea30f136c3a051858392070c1eb5183838602f408c518189ce183a8bfcae10c4a2b328bec06500ce10428bdc1491cf60132866c573219945e6113839306cd346e3708d1aa2ef159c74288b50c2945d62ce80c91f914446034910d222145ce36b85970a0603ca8b8c2ab0e8d45be3ce8337067200fa8b6c245229145ae38a871f0e46092a8b4c7231935459e19c83372299459611391638e461bc28b0c58b0b9e42a28afc0ef1fb9457639187169d87053c761515b860e092a8acca63140e2b6a8abc74b153545563ab91538eaa26f28a8c74b15c1453e2cd89a900514536254803ea297338438d51498e461c6a8a3c0431c8d4516254871ea2872f243ef51418a6607341858010a27f1de43bb88f8a27b21e4416513b89c63f5a89cc74b127944de25484ab001e00fa89ac013001e004400d513390be2b82898c0690916165a897c065032a44b607986d6988b0e4402187a9188a04aa5bcc39100862de2895c74b155544a616c8320a24f43ec56451258bb241fc2cc512384420d8a890c36306c21424886511f809a177c0a2511d809a051a88dc2290ded44660268145027e1b4c2ef4f078d223c1a88bc39f03ce050a88acc630d65444e17d83209a67154469987a0a22303ac1b0510f8c4a17e2886c405080601a2884d1090c21442e2b38cc32213183c0b284db00d136be6aa88990dc636ba883c5730aea24d2882c5cd0b0d20d61ff88349af71f343e58a9495d710645754d6d8eda35b45094b838ff22e0a575c5650b162b1c5758ac10bae1ffc6bd8c530742440e07f8a8095d715942b38abf0f9e162c563856b0ad2006c3cd86750fe6264c60291031592290c540839715d608841af51038aca162c5638ec58ff630326f2c7171d8a1c6a575c3d915d535ee2eb82e895d715942b38abf07520fea4d8c2210ded162e2b2858b159237945498567157e28c44fe89c315d607ee3e7897112de30145d58fd51af626c43b481fa936310743ab87cf13622cb484d4d7b92de2eac7ea8971180a1d5c3e787f3170e1a145968b011af6426a575c7a306fa15942b5856900361e6c1c18389070e2a0452b8a6d01de2baa880c2b1002143fe1c18a80a1fb1f9421687dc8b1715946f28a930ad615a400d858b04422a0410d8a6d071a083410f8e150fca0f645bb893298df1b8457e458b98de1f942c586f698df102c2048c6e8b1b1634206840f18dd16363cd83650b1a1f9287dc74b158943e61fa83f300d143de3f290f38802424e1ff80689bcb1594849896f175637945628d1921e6371287ac4c7163943ce2b2874b1f7a2b226f2c5650ace2afc3e3909312de2eac2b5856900361e6c15a90f3082637943f850f380360ad41e783d707b206440b8808b1aba41f437b820d044237dc54050f18fbe0ffc70a50938f4a15941c18a8106fa0e2452b83f1212543b64c990eb917e277a870c17100d207141ff8ba585520f3a4c8c37d06c63a021fdc5e913222e92000c00107f5423e000908e805700040154cc580023312606c00118192fb60008bec924b00044924c6f800231ba3f0c0010fc100460008010801f000400740138002004a70ac0011c291976000865c996300046584fbd80023ef25e4c00117912cae0008b2a96c300045b0404b8002012a487c001121d01a60008068a1b30b441f450d38aa22bf2867c5550aae2c1a865c0010c9e192c034419781de065c0cc8def0f3616620a6c82d029a368a860c19102e11cee00080130e7542f65b58b1119ee1e541bb50b9846e2b52282c6d90dba141407950b3973a413a1fcc00107f13f3e00080131f9d42ae0c98d84a14f02d408944d3839a134a852c4970a72130284cc71b0e2a4206184824aa0ff000432a865900d12fbe3c88beea0e7192c30a50679fe215d42b987bd12b93fc63de87c715a53fbe3e38ad09faf1d1c3a08305056d3efe0008011001e004c48f4fa980021fec6584f8785a22c6a7a4c3a11cf530f65a18997129223ec3b18679187a332a7a2c6791b753cbe24c82611ba216c278ec52908de1392787c01909be0ae2783c00109b601a4324815f0c213bae19e833b12713b8e3b18dd89b0b070c6c24eb5855a1d0a752c74b1511044608880829c3f264c65b4e1188320cb41bd4e0b800a29ea577caef0d6137c60218e0a9bc717442df4da9820a36e2651c5dd0746328a6cfc32d14f53656031866c9b0b02f40b748f98002003c47c498f931e2ad43128aca9a83043c2e14d1b9f0635c2687c3030e85) (ReplayFast.packedGroup 6 0x2aec6908ac68803100430b4429957a2b247c08ae68803064c0e2816e877f104c21483bf2462343c1de923b0912159c8f3840123f2021c4ae87bd247a1c843c092410e8510062b3920519850ef63f283ff08020ef403484ff0e8d48ee91d81cd077e343c214841324461d04299801319f61ef46b3923ca4770efc91892232475490e5d68c70a4830f1c3ce523f87f20d9291dc61307961d1a918d23123ce48ec1df523d801e485a91dcd0f084d48c61df8d0f085248c40e68a1f002643f2918c3bf0852433487ed223091a019c7eb43bfa1fa435c87e83bf0ace48148bb52178cde48c21dfc42921fa104c1df87210e4e488c74d8e870ae61854902c3c90f393a1e49e892723be24d21dfc4290dda43f490b92050826469c91d866f23f247f49188573090e18541e583bf02ca0f248c6806905be0c7c74391bca477469c59f922d0ae647bc49f893d007e1e844b78bab0fe2415c3ad916b102d48c63f98c8f127d48b659f91fd0c1d485e046830305fa377445a8e9b0c2a02141df8165090e485a8fcc00f0a563a6e2ba8e9aa1fb43f490286ed085248c42448567091648b43908427011a021445a84af1abe48ec91e86a10bae47e291ecdf90b9a02d42e2523b8e4247ec88292398bae4722919c75f175d357e88683391abd484e5558a7515ba2b149098a5e85df415c54c832707be0bba918c6ed085248b43908727246648e48e2868d246148e63379205084e023445a8ddd0f9a104c23b839724520f648868487010a0ce480680c901c648e4346920d23da1fcc4ca8e07235e160291cc7f3132a264c6a48c05243a48d491bcae515c237ec53c52358fb218bc6b45233a40a109c6ee91fea4631f348ead23123aa2a02918c32501fe2a6c8d58a991fee299a8eaca7b151229fc53291d5150d48be2e485bf0baa233a916d205084e023445a84291bba104c307866f0f9a1fcc915c99518821e848de4e879d0e1fca914c36716a21852714c66f0f9a104c7148a9f15ce3e943d050a39532428c53352278efe1f8a912c75f1535401e2189006a44713fc235848ca4431e8490fca9d01fe2a2a5b4cb6914d9487656a8ad71bf629c290dd10d06c9486654e8a8b064e0eca90bc2df00d1485654f80ff1519440e8818a92a427126478d521195c62ab45638adf20ae12646a98d70a41f3e9c4d5520d95722ac45508ab71e5e2952905d13912b948268d58a931a2a2942903c95d12c2254c8cb893ea40b022c45a91d2a407323c8ec51c5a38a480675280ff22ad2e4e5c989b6a3ff1e74308860f018647f645a846b010d47ee2b3861316a216628fcc59923ef2d448bb51f588d212b28f9cae50eda2b828d4cbab18961fcc3c787c5155646a456e501d8e4a40728f8cd5519bd47be2b98575010d47ae0e68426a3cb41dc3f251e3832236128e6c7c90f8a2a6a5a8c0b723991f365a88a9f0f9a2b928eac32d0aa23fda8e8c0bd119e47340a44ddd8ae615d40424429885247548f380111bba1bb48f1421d843a0b7a6eec42923aa479c00882fd06060c2c2b386ed0e86479445a91770c1e47440c8818d0fca47ac3d58ddca3db2abc5728ae115923cbc53151eb8de60044181820b061600648f48da7066e1d0c17e8413234e19bc8f586a10bb2346c56f8aad15c62b1c5308f2f820a3cba8f5d1a70cde1a342e791eb00960a0c1be8e2915ce2ec457051eb8fe62eb48ee51e98b6e12b28f3c1cd038a330a8f2c567002a16648e69176a3ab10a400c91d50dda478c008816b039a184c45a84db0919478e19d830723c30abc10551dfa0ae354c6fd51d5885247528eec0051d062a728edc7bd0f922a7a8ecc7f30fe21d8c4ce51d7953a2a442f68a509a1f0c2c68751d580321234376806509fe47468e891d3839a071430951d1802a0044379816f060618543cd820aa39f022c8e551cd831e05ba214c08b0852472e0468426a3931c9c0028a8f15262a6454d8ead152d471e5438a81150a29f461e91bea38b001454f51c3800a2a725c5c327171501765578ac915ca2b6c570854500b947065478a931532098454d51bf950e2a04544826114f946f6571874b15cd46ee0a28147032a03da8dcc6e10e0d46de55c86e1156d46d65738ae514f22b843ae809ca3671d2c56b51b1a17229c28d7c74b0aa22b128d6cbc90fc946ae5498551152146a66658ac49adb2b946b68ae0a34f1ef43e28ae4a34b0e546f74fb39f662b8a8d1c7f3132a381c62087a115762b648d0c62f0af946663d08adea31b0d9460880f488530cec40a842894672b2433c8ada933b2b5433c8ac2885310a4046801908ee1bb43908727091a463403284ff0d2e1a3c6ae91990a9e307c4ce49ef89322b124cec66f0e4e01343908015146627bc3d8899d233f2abc5648ae515b62b84756cc3d04c126763de8727009a1e7c19d850b002a104c87d919f04160ef41af80f70fe626544cc8e01134635246d082930b5a16ac07d899d027e074408481071d5a126424d8b0714262aaa756c72115aa3ab435a519f8f7a104c11687f3132a26644d18da10b56467c24c8d6d1555467e3908ad5156e3b2431787f69467467c5578ac915ca28cc570519f88261ef487d87f3132a268c2d68105233b1d2c52f5199867618541e59198a3371f146b649ef93de2dfc1d180f702894666128820a88530cec40a808b0826463434b852f0a56)) (q (ReplayFast.packedGroup 6 0x1f0c93e52b995264aa45cc4357951e2a64549835714a14ade5c889b2906f064441b52b59ba61e728cbc73b0022317c67d919712c14ace55b8ab119962a82958c79b1bc2377283ac19b20e94abe0318163010a0ada956c1e302814aae75b8a38a5532b043178ab0a54f488c87e929900214a96225844f073e23a2951cc95030e316a800d0010f41369e3f18da712fd4a860838bbca53f0cb41db529d8c5e2b528d1d1930832468a94dc16f220214cc3095277a532136c7aa8743054e49da94cc741060a1d1a94bc9931d754a563b192939d762a62948d1db0fdd4a3e8ed8f04a51b090c105528b95922af45468c2714c54a26044878102bd4a1e0448780a50b05a4041422384460d7a941c68d0b0d4a0618e844aa4ff0d8c1b28439086e1b7a93ec3df076d49ee2e280b516313d56880874282bf057c0b48f5500d149de03482b701ce021292bc60f249618527aacf550105367e1928d9ea497071c5a845c186fa1702920ce230f45477e20c8a9ea0072a7c5738ac914c60cb420c87a11c462c4c59e4a4b865a10644ef8cb71be6406c5258b8707c6377c0198b1c9e232a7c5708f1115c90efe007816e85df23a422741bf88ee0efc28381bf05de477c2b9846b2496490437684890e421c9c801806324ee004c60f92570cd949e63b1875f15b9400e0268573002e104c5958069234e05940ce81990c92185c33787f3132a381c6a4921d246e108c00986970232400c906904b21f549ce1cb8360a4d71a3c29a51df85de06fc1df850723be1bb43908e8f2406432a8efc3bf0a0e0bbc0df84130dda1c843938e8f0ace1e7419e833b1d0d0eee2b3910524e61712177c1bf077e0bbc2b986ed07762cac1ff91df0fbd0eee17784890dda06fc2b9924b248211ac1df850724d61924034879d07920eec30b92790d1e004a92bc68f24ad49e618182fd05bd49ae2b98619082619b40b286170cde469c935524b88d615cc3a38d0f15f60f2c30b81cd2495495e902861691630ab43a342ef837e0efc92b8567219622c4376831f05dd49de17e82ee91630efc92b864d0c86432c2ca8567239e06fc283841308461094376923f0e5249c493b8b031162003c89a8c5f19f624fc33c87bd1a3549de8d391bd1d06346c4b78bab0fe21d7c93acac50cf22b5a939c69711f149060e69240a4e31e7419e833b163149b646785c6a4c32b24546895b14c548fe19a923ea407343c15687430e8e13843c051eb8e8e0f2c30b51df88660bbe177879ca3172b8c53b91df15bd42368468b2a9c3b3e044b042ef878e0eec16f41bf877e141c37682ef1a1e47ac8e7918b0e421c9c747804d0ace190c2ca8427039206fc70e8bb3028240860028a9714ce29ec5478a991526294411b8679204147ae2008a1f039a004a8c5c3bf2316159c4b9518b877e0bbc68792570c8647ac8c551dd8bfe1d042998780a39f163c4b9518b85de343c1df8619082611dc4b985950b1e193486591cf084e07240df8bb323ba1c8c18f84af0f0220042e3874324060b5c229839f23163014930899518821e8491d8ae6a4c3492454f87bd23b149265cc9248a3bb013400291dd02822a7c54b8a67151e25dc4b78a510f7a322c5d58043097e319c24785c51525480e54591db240548ee54e8b991515302660487a0880315cc200500d979a2582714c3870e652ece3ce89e70672020a200c01709c61002177c6ed077e141c30c841308ee40340e68e2909122ecc390872724c248ec34786490c8e004c034830305fa0b7c88682eea477073491d5261839a1a34930926ca4df2a843fb8ab4a4db1c9c336819d033e4714932c39706cd2ece7148489003240340e683bf0dda141c23b926524da2ecc59586470d42023415f8cb1179210cc16f4bb3a39a073430c84130e522ecc908842724060e4c88682fd0d761af4229526da39a40341df866f0c32104c346926b9a3649a65568ad91e761fca932ce29091211a41df900d0dda141c30c84770e46499492681cd239e109c88686a106060bf416f92678c9201a2932c1cd0d2e1bcc009830b0e3d484e3a592129c5340340e683bf0bfa495c32185950b1e38a4390923b039a1a5c3ce84af0b8a15341d1894f086a45ea714c3bf24ae1934714900ca4c749748ab52619656109c6588bc908660c0c16f525f957a15445645245866e0ce458c500d877e403400b857324890bbe90a92512206348447f8e0717562dac4c391bf24ba0bbc54d4bb3a4222ecc92991cb24bb2e64752524da43e494c88180ff1f0229fa8f3ce071882479a5e7cbcf1301472e55e8f81159147260ce819f06c9403637683bf24ae159c321864f0b2a163c80687210e4e473c92684af23964722919c7272389425e54d874b153d403632686430f9a163c3278567082640348de91cf095e472c901500d8c9a190c3e685950dda141c2098723212e403400291dd24662a6a806cd5f201a0cdc4bf525b95260414528426195ca2abc564826115c149668869178a4af25cc1df5255a43e0014929ca912356316a217c42f08621b72926c413201a493419b8e86a4a32a4407f8a7e979b2f34690524f865a3fda926c3392019492e2998012a4932b6c63b8ac891630aac4588010a48f44341b351cba48e171c45a81c92395491e2e38d850c2d49162358400a483022c0e288b50c2d48ee8e586a0a4631fec4a751e78f42) (ReplayFast.packedGroup 6 0x2f3c15dd2790f4225dc4b78b43175632dc8e04273839610420b4c08b116a0224376847706ae1c8c24680670a060aec0b48273023d09de0e185c884e749e42b689eb233e46f43d090fb12de10645d58901152d05a634881e12596184c0a581690386020c08f854f0f3615b410585e304ea09cc13b813f089203241ec894d179f2a7420c9210929b1e8464a897121d62a42208c1c30c250d5e04588b50dda11dc246850306ae047c400808900ce0c843e6856d237a1e844b8897712de25e460288bf19162eac5888c4305261044309866f03821fcc75d844f23be2a5c1ec9234882320040448067064213a43e6814b0376113c22883d922fa0df41dfc3952006483c91a91e286af1a4496583570c26052c0e1811f0a9e1e6c2b685e3237a1e844b8896f117e2eac1df921508223dc407f9224882332dc8ab43bf872a44641af80c907b232544ef8a90840f4a543f7415f8dda06fc20882070e462c0c4a6848b02be1c8c5818567179e488490f896f1d022eac5888f070e863d543f18301077e49dc38f8cc323d21662783c7790e1e324c7df4bcf9abe279c8b78da7123e24fc493875b070e3c5a1dfd2af00d235f41df415f8822081c3918b03037e2534245856708ee068c0af8bb324424854002897112ee25bc4bc87bd136e27c45128a8f14ce2a5c53d8c0519162eac6d085450eae38f46df8f430eaa31720afc567023e2c0c07992cb0d223c1c2ec8cc30582057c3ad879d17660c8c9109215243e25c44bb896f0f7a3a046278c8b17564adc149928f0fe232dc5478a6714f629446df8af900861d5462a84be929b11dc911848d21fa4a9c3a0874722e213a4281875b1fea0a3c4a68801089e07040dd8612929b047c2b6854f03464b2c0f085e308920e549289221242a487c9518c9512ee25bc4bd87bd220600846458bab18963ee41498c35196e299c41e8f7e86af1a4430981bb0db5081e20886ed037e1ca494d856709163ec48228207100209fc0e8879d13aa330c3378357001e0c74225837d179e2a745568ad915be15143b1894c979f1e84947896f17564a521abc66f10020d5c19f8f5500221d6c17f844b06fa4a3c54e8aad15b215144a6c94d196d27560c68dd28d7f2d4469e88e884ff416413f844e840f159c7d89045040e330c3ce86bf0ace1a343ce866f1f620d5c19f8f5500221d6c17f8d7d00d20794224837d251e2a745568adf158e275465b435793ce2f3a103c5671f622d4484292590b3217643ce804b01860cfc1038f5500221d6c17f828306fa0d5c54e8a8b158e298420c8cb7020a47c44ca43578f4225dc4b78b431756312c65b8356a08b159c7d88089259e4a243c0880119861d0c3ce81c104120adc18f844e8d7f02e400785990d821afa7d8c4e1208d35f61538d0986360b7a5e7d1db123e106490b4a4b89c24112490ca970cf22a4a461d28916a11afe94c860b034201a4153831905bd10460df847707b224843918b0308221afc245910d000a488490a921f136e27c45128a8f14ce2a5c53d897112ee25bc4bc87bd0a8a37dc6028c8b1756368410887d91c7a3d0c5a98dbf09f6317235fc80107b211dc911848d254e1d043a3806709d245f408f875b051e3fd42a7856d23b61afc309866f03821fbc228899506fa0e547038c41251e400c6848abb20962b1a35fd1db1002052c0dd845106fa0e5480186bf23462a7235fd1db0f422f3c4b8897712de008460288bf1b922eac5888fdf0fb2478c48092a888232c0c1ec84770bd21a9446185770ace122c8868d9f2442485490f897112ee25bc7408c05189e22fc6458bab16224adc5258cc30cde10442cc86c10d7e176414983a71afa3ec42284a4b8f7a0f643ec84fb1b3e1a942f4814b052635f40c38fc9149629ea461c3d908ee488c24692a70e8e01942818691023e0784965828f0c26153c2b686db0bc6052c6c28439223203245e78a9d15ce2aec3e1832d076e16045e188c2979f1e8464a897115222af445f87c3253d24860df84770e524a6c2458921256a19bc8868d9f07b21cac94889d7148a2a745568ae715b22b7c3e185450ec6106475d8bcf132a264c4cb87571f16352445f8dc9111a39541d8878b05c60a7a948c66f0f4225bc5d59295252110460cd841105ae1d0c3ad9290a56b159c307861109c24a2495a51e394962a5a490d10d0ace15dc35292cd259e12bc8f1879d25a6330c33789210172003c2cc831d0d821afc228837d25ae2a745568adf158e3aec3b189d4a5af367c1ec85e90f4225c44bb896f180a313c6458bab256e0a4c947875b0e860b5c03481751afa3aec54f4d7d8f7a1f6427d87570c7924869698cc30cde159c96686a50aee0f642f4833f1eaa1d6c6be89d7148a2a7457387c30fde10646608993117e1d5c90c84fb124135f633787a11afa25bc7cf8a9ea5ab0e0c7e44d7d8f7a35f28f1c68d0b96478a94dd223091a43f43a087472532019400a929b01161e02969c1911ba5478e2b6861123c6171a968c56d01164a2434c8610a59f4b3434892890c214b36270868f0c1d4b2e3489040a56b064495a49ef95ba2aac76c89ef09714b261d881af02b14b1e5478a971b862a62592cb2515a94b1653e8a851b862a1a961cac31a2a2972960ca5f14ba3fdc52642cb85961e2a95fcab515822a146138a5aa57b0edc1d982ed053d4aee3c68124a4fb)))) (q (q (q (ReplayFast.packedGroup 6 0x3dfa8e0c60907ad468e0b586910c25230e3768061037e230c74d848d00ca46028c6c56d0dda47d48c65199a3c200428c6cda72562489a8c5c7bd1e09460619a83f1231945f63d08971176e1d2c0b450ed9aba021c4f74b8fa35e35a24f7c74125321e02461c33509fe0fe437683cf187e48fc0b6877b055a0aa48fe469d811a1a7209ec56724ae1662030c061027a230c3268ebc918704f403089731d79111e7008d49243a27bc6b88a131a9242dc11b849914d904f60308727009a1c843768477027a159c24588c3239e1654865864305822e3c8ed8d8b22c243b41d1894f0292051421f8447021a0b7c58c82ab240145866cf8a9f15c229e454691df046e1d8c65b837f1ab143b66cf90a7136e28945478a67152e2a6453d8a510a8a08dc3b18f4311ce23946028bab16d638f43f787f10e161d5420f8c54a14f03fc5438a65149e08dc3b18385204310646ac8cb69b17440c0028a8f14ce2a5c54c8499187a08dc6afc7630e152e3e1cb9246934f26546aa8df2918704f4245856700c21c9c39086ed037e2e3c4618d8b21da1662461c8c30bb617346af48c38ace16642b38fb11186330c33780c91b3e12bc81092d12506171493d83bb01f6429c0988f5505fe0e8c3ad844907b2269c5708a7923be08dc8ed87ef1aae0dea4d3cd9f0f7a1fbc4ca88a9000a299c4d38a7aa1fb2e6c53250218ace3ec44618cc3009a43f435081c1039640841d18146a1fb159c7d888c3198619bc06480f30ffe4b3c36f81e503ce01a4014800f24ee35f43ad83d9242a367c3de91030fde265445490fd01fe0d341bf8a66a1fb29f476a8a86a1db159c92b9177116a420e0458b509b171c842e692389abf175c8104b8f827a122c03087270e421bb41cb8d5f221a0d9c1af859301de0c8c84183371f0a247c49d8935124e006c49b8953093210641c28a0a84e74a647d88d8a827b018439086ed037e3a3c4b9929b00ce0194911897302be43f4911815f0e4e0134376839721da0d8c92b856d0aea03d413987ab027a114419082f905f6082c6ee4273872e2e3c21f90af04e6051a88fc5dd1f0943f63ce87210f9a1c9c2b691d4a1db057c65483650aea495a85bcaab1bf629a2842c00f00220cfa710cdcf156d37b69548ac89b9f4a745704ca986ca0d7c1ce80f482bf1e6c30a811f1ba501860af80610c9a25ca4a2c793185501860af85070dda018439189730b2a190c6e7806102be25cc32185950ace1c8c8e785070c321bb423b8ca9000a2a3c5338a9714f63b3c2a28d6112ee19bc33c8c8b1526251425c4ca99952357c90d83370036254c85b893a9b9f2a740028d5f24360cdc49f4ca9a48a486a0f4c7bd0fb101860af91cf037e11dc6548adf0ec625cc556864f2196190c56c854500c220043948adf0ec62b9c54e8619063e07a41ec8cc080c32b645568061158d32a60af91cf0a0e18640df847712e61ca432785952196190c12a82c11002373c18f81e907b209fc54f8a1514922b8456d8aaf0ec635842a2867d0cfe1e844bb896f1b922eac3c58fd51c4109fe3de8c0883d309fc225839f03d237b40458ca9095e171a6e7c7a112e225dc4b79259180a322c5d58dc30f7a1f646e78a9324922a026e7d2c507be4b1a6e1cae115922b6c6e18aae82bf057c3f290851b9e1c8c87e91ad080e13fc8e191cd000a3c1c5338a9714f61d7c1c68f050cde19e4307856d1525373e842815f0fba1f946e787fd15b2411c571847724462b7c3b68aad153a0f642a28061158e15b430a860f029619bc8768d189b9f42140af87e5208e488c8e69279057615b46e7860ea1fb43f40af5085a10a2c0c391815f0fba1f941ec90fd235a101c204840b087213fc2458fd70e8e4a9c00280150412367c1398a7b01ee37ac88f91d6a1fb1ff43ee508582be1f9494d904789162f22757ca3b0e11354e91b8d531e2117060828df288cf3abc6fd43bf8bb242a21abc35723321e845718aad15762b1c3b686e11bad0d5e4b8896f176e2eac3f781690eda2b845618ab720962b520b4cae5158a2b5c8258ab882bf05a40af81bf06ae0efc23385c1238a1c8c8de899193221e825e7c52f095d264693c87cd12de2eac78887f10d7f10648ab45c188ce2004245856d221a170413f86bf22ed170637691bd0916357c2b685a122c2388c08987a912de2eac890866f13222d842e14467a3ee42121dfc3bf06ad11162b6868d0c1d0efe1df866f245644821dfd22308cd0d5e1df83570dda11148de90450916159c8868bcf0cde1a84890852b0b812f3e2b38991091647dc90d44458dda46f42458567208a4434222866f0d1e448445a85c1932a170491444458916159c6af844516c2264619b91fe888b44342b391fb208e460429091fd0dae0cdc222835e877f0d5c24684e900ca488c3e686ed08ee46f487e8bcf0f4225c44bb896f12f2301445f8c8b17562c446218293224219bc309814b16a2374c1b2836313220f641df50fda1fa45c63378c8f22433aec68c8a9aa1fb1bb4246850300ca488c3098b511ba6411493f9121072a178a1abc72306ad411e36a8a3723f541169009214a0072a7420c918a9b9f1e843378dce9e0f2a6c07f8a88817b02f401d4be38f5246f25e7d251242a4934002862f152d27ae0028a96929b15b45f14411953e2a5c3178a9082d3057c04588b5037e05a42b3811e86af) (ReplayFast.packedGroup 6 0x495c1ab84451002113c7fa91130e3d0d5e02688eb06ce0e542f18357237923ae91088eb1e0d0d5e8909183132a4ab4620924084eb199c394835700260c742248275061905a612e846b0ae618540b28d6502d1424e3f28485212535962438d64907b041486f405d8e9601720b4c25d08d62d3c2b9861502ca047c0b4883ca3c30fe41e751d790024a920b4c01708ee1bb42448723090e01a48c091bd1d0625c44b78bb7175605a48e2c3f3233105a600986970cde004c3478168a3330a94684483d84ba11ac5a786670ae618540b2811f037e11dc24484870e520d5c034801306323a6c41e51958aa2332a41ec2a5107a0b7a5d2c9950dc235240924b4f8ae6047c7d88609a532004a12ec25d00c22e943048b4ea31b2b745558ac515ae49e48c4cc3d02491826030825d174a182439c8f458c2a3a6e1e1879c9adb1d2c3becac50efa297a6b3d1a71ad92e96304825d00c206fc3f28d67245a3d1419d8ba49acf017c39c8e9b2415182612e80611ace18245a75075963227ea304cd67037e0184724860904ba1c847d891c30f39359e304825d00c206fc6e19075167e44240428087055a359c3a15079879a1d1a83ac1bf00c2370c304825d0e421c9c7d88273244613fc30583d107a60cf483c82ad0566020c35080690642175c65587ff20e939266ae860b1cb1370e19d8e488c1346246e1860904ba230c03081bf0dda3ec48cc919509fe43cc8c5d1950c1639647d8866f23860f5c15682b300d2066c8c5918d23f1462e49f8939126a25741c187632315470e19e83c12347021469251998fca46645e1c66f13de182c1e8833d1dd624fc4ae83831785466619d82b51cc6082a8cbc33d078224fc4ae8e810e861ef48f051958c2a0f143a34e59867639628c6c1cb018d46266e1806104ba442415686ed231246441f99108a313182439451738aa228fa834cb1121bd0d5e33791a706ad370e030825d00be370a1abc6970d1e0d5a7a2c60f0c2213fc0b280689e7f0cec8f14dc380c2097491687391d3624fc4618939070624f430489350cde1d746d4c7c51e0935965878068992b05ac1eb4c27867a1e72304c25d00c2017c03090d704ba018439188c30c1219bc3ce833d127e25747408bc3a03e462a304c25d0c1201844618723167e183c884803f127e24e401d802f011e00e44ae922305820ab47418e81064a1ef43a1897112de1d6c6278bab16223c142e48dbf2036006c480868712a62c048b987551636176457c89368f7f0cec8cc82490021182612e80610c121efc8bb497b8552082a3dfc16d0f3a0f0c19d87e524151826030825d24463a6c2efc4b10f3905a668c816889630cec2ef425d8ace0974390857500c2488c876825d00c2307c12e85670dda3a3c281856d0e4212c4911872700c2230c0df84770c121efa48cc2611aca4a2a389c3251fed182633391a70ada153c304919f224e217c389890795563d1456b47138ada1d2c8cf46098ada159c3cd854f234649ac0089199055e08b473183d707b218243ff86db03ce1c4c53e8a8715122a0452784990dc236a2389c90715722b1453a8a5f06fe1c4a483c325120e234c5e1874b2515241e19291b70dc229cc5618a5d06fe241a3dfc5750ada153c49c893b12ba441c00d87bf127920f6137830c8e270c9448345df810a021c041922684bb15d42b685670a9e11dc24684e923d2097449f8961005e023c01c895d00361e84951896f17561d5c66a9067186a36fc834425d984e47a439180610ace0974911856d0bbe468c24684e923121bb42ba879b037e11dc6ae918d0d1e1c4c1e7828f237a142c8d3856d0ace153c3d0897712de25ec6458bab052624645728ab9141a274c5628a75254620f248cc56d0f4225dc645829312de2eac28586a50ace153c2f4875f0e96285455e8ac923964a8c3f88e19083e18fc48c8b00990b32144df4c2780c2159c12e92230ada177c8c486ed0ada12c48d18575238909762ba85670a9e230c23b8dc30e460134246806501ee47a412e893f12c224e401d8085010e020c64a91d7232d09764618dc323d2159c246850324461c8c2ba856d00c211dc6ae8f3f2346463434786d703a2079c8ca8a7715762b1c5458a6106fe309c06b810504b946563d08971176e4a2c3a58ab915122b146138a5e9e7f469c2b68567237a1e844b88bb702d2449c3af87a112de2eac3f786790e962b6a389cf3f0f36184c29a83c50e253cfe3cd87110a66082c1e286129b871bb42ba856d0ace230c23b848d00ca03dc6e19195127e009c4b089390076006c1c187a712e22edc6138f3ea32b159c911806123461234281856d09621ca48e1868f2329370e8f485750ace153c23b92070ada159c8f492230a9e018423b8d5d237a1e844b88977176e322c0b48dc321f647dc55b8e17154147de3d08971176e316c8258dcf1c2e2a9a8e2c72921da199c93591c3127e24ec8e29106a3871e6c8e151e9a1ae01828f1c3f31749475e06b8f3f926e079c0a04e59856a0f5a461c061037e0cd44618f3f0a0e165486583f91cb248fa79fc06111863cfc2c991d6a34b0cd41f891a4a3c31d6c78251d78dda122c91f4f3f837e018446185670b3203a4078833509160fe403483cf187e0ab4154816b1e7d230e4b988c2a3ab3e0400d51c58036385c49e51c38022090c8cc4f7f8c5e2ae241ec83d1c32)) (q (ReplayFast.packedGroup 6 0x3eda15fc05d031a05a40df8723057e159c2c790cb09120184461927105ae18142fe82ad07750b5e0b482bf00ba122403085672196063430b88b102da177a15fc05d031a05a42838619037e11dc911848d002e00642b984690c2e064c034866d057e36140b7808b011206ec4a682db15f62c5c3ad82d705a611241be842915762b1c54e8d21166a32da214d2530f4625bc5d58b1119250b6e3bf916a857f01a42b98617116205ac15f84290e961b2215fc5bf0ba6259202ec05d1f520afa02ec1690a0e063402e86c500c215cc23582bf002e06fc30b819302de01a4336808b03761ffc28287b1089a0b6c22842bf8d8a018400b8169057e194c2358573031a185c0b7808901162cac00c86ed0a0e2f2439489ef063e3fca3acca6d15862b1411b91b8857f1b14030846b0ae6063430b801702d2064c0b780890116141c034805d08d20064376861908ee1ca44f782bf0eb246f4214831f05be0f6413f4759832636142e446038f36180c17544cd8f42316c4bb86cb1b950a765b7805b112a254447a829d0eb2133439e46cb956a151455046c996522b12362c6ed00ba06340b48507037e11dc36487271d1e488c00b857308d2185c0c9816b00d222c45f18fa90326005c07b8667009a19b46f1918321f220dc00985350a6e1b14365814106320c3c48c8ca924f21e2a654c9591c02484a5f1c3f9066a32a2364c6ed00ba06340b485070d922cac3298647106e488c246854b116215cc23486670c2e14d40b580128d9301740c681690a0e18640df84770d9201a40b2819f20f60f443cd833b067a185c8fe84e309c20acc8e78b1901061cec0088e1d22691b260df8169031a017428380630cda488c24687291162199c2b985fd02d611a4031850721f223ac18f80130a6a1b24365844e969b08dc5354b2995c63e0455c47ada47e0cd416a91e084bb22c4302844680bb05a4321864d2196163c2b3818d037e11dc244806104ba3cfc2fe816d127a1b7c02e425d91620ab430284e104ba0bac8e183d28dbf00fc01d85c68bfb185c12e82eb067a47f21ddc6430c9a432c3a3860504ba0bac1e9833d232e006c33c895284eb0b5c3a3418d877609d434c86970d1a06340b485ff0a0e06fc24686ed0e42004c4f78fa90cda06740cf85fd24ca48ca2fec19f033241ec17c831887770eec13a4447a1f20f4a1ddc16921961a5c0c686010bfa06fc390879d09122ca403083bb04ba0cf40424357951e2a5c5488dbd153109d613a8fa903190c6622787ad089109d60c681690bfe19bc283872104ea27fc34e87410632111c246431982d218040df84892196018412e82eb067a27ea13ac18d0e4e1c840b485ff0a0e06fc32186490d1e1a4435d86bd091a01a44f780130032199c18d844f049e0b5c186418d84ea1b7c0df81690c020c64595818d23ca2d34323866f0a0e18648e684690dda0d5c3918ec9201a2f8c90f500d998a3422764c30506021c7a5f1c005151e358454b435786ae2b6455687f718c2276236fc27502d20c64323869d23c611dc0df8507031a006423486df17c60afc3768b2b17920b7c18f916b0e512f8e3238b2b0c0219bc30c83ff187e2d348f1916b0e5249e48e380c517c62b645718ac715be3ab45564be398b60e0c3c78f04969b0ffc5a643198dbe09d40c681690c0219bc2838619037e11dc18c866d033a06640cf8ec923ca2004376900d20ee1c8c822836722420df44ca8c4117c541de8d38444a01b0f4c17c844e9d9346f48be91ca941f2cbc530431988ee05a430c868d0dbe141c32480690d7a1aec0c6911304ea19bc0df91bd1d920c64391924d0636443422743198e5249e4507831906fa1142764c169031a192447591128dbf12240c64275831a00640b485ff0cde18640df847715f62c5c52592990eb6444c8f28013038209d436f8fd705ae0b4c724c47708920df45078a9d0f9210649344a0fa4a61f2478246df8cde18641568b2b08521ef43f791e7132909d60c681690bfe4a6452580130382444c58b81bf2196193416b82d31002113a0c6c1690c0217f430c81bf08ee01848e7818d04ea2cac326879d04ba0cf44b0893f1632475213ac507091a1804865825d05d60cf4905425d86760aa41eb418d82d206fc03091cf118617fc2fe861908ee39240c6833d1dd61d1c49f8b1907060ab400d90cb201906362fe879c82d3097400b857308d606340b4860e831b1f9430a811f0f3a0f0c83b41699d9209742358b4f02d206fc8f48089031a11ac2b986ed090e48cc1cb910d245106368f4846b0ae6005c243808d01e618543ff8a0f04ea06343d886dea3d319bc88991e30912111c8f2c6970d32004a1ddc6990b9a0eea8f1c5330efd444e3478691002540763a592369d93444c12e846b0ae618540b2811f169e05a48f188eb1d913dfe7bf8ad69d9319bc00985330d2e111e3938469003240748d389d9132a26646d08d49243a11dc2238ec9156e373c3fb51e3891209728ccc33507e20e5c6b2511384ba15cc235811f0d1e004c30a816511d535961e782f9089523ae3768487106f43e48cc806884eb20dc507416984ba11ac2b9860f04ba11ac2b9801702d209d430a811f23c911168de8357991e276213ac25d08d605a45a781bf0032005c23585730c2a283c03182bd031a047c83b866f08d211dc376848904ea1c8c30a818d00c6) (ReplayFast.packedGroup 6 0xb0410f87a124a202144b8897712de00140518bb7189e2d0c5d58b11136e27c45128a9914f6299c54b8e55173637dc1a782370e661e340c28377036643541364f1585ba08846628e6389b63f5a15dc22902df2cac3f24151a4f209bc8e6859100ba0aec56f8a9d20062b8c20c82550dc232dc55689951326265c6a488bf1b9205bc3838e550e9a124c24b8dfd047e2a745228a1113ae2a2c65887fd15b215143c582cb062e226c44e8b2d10062c6c0a883dd24310aee731859104de3c5402e90450fca102c15d50598712293a15dd17120b218442b682baa0b3361415d856d099a183a822cb2916553c5693c8e831e2a0272806c6390c6e33522c8c59115be1d8c1378a9d23b6017420c8cb7132a264c6a48c05117e39543948dfd153a2b9c52289d7237a2a2c91d87570e562e2c70984fb02fa0a3c3a1874716de138444a878105c20a7a7f9c0eb06cd3ede371870495d3159c5744e95a4f23c5204eca9914ce027454d45918b22398e02e8dfd0e5136d610d86f69323313c7314591932209bc2c88d9f23b61e8420c896f17561fc47bb8f4118820f7c724459184de367c8ed8a8f153229ec3b183830f4625dc4b78b431756312c3f886d30b222a4a369c4991b6a39922c8c26f14f60e0c3d18971189e1ca402e856d0b222a4437b820d044a0d3c8658e948b2309bc54c876323b629ec1c187a312de2eac3f8841313220e0c3d18971189e1ca4137805d1076164437b820d043609f413c8df7069e356c48f83d901922944086844b089205143698800932309bc4c84f5f9986432c7af4f81870629f2735c38314fd398e5798b709c9323044ca83b11d3e1fc270ed1df1675384e1ef83270761341e3728e12846b08d46834e17870e299a6e0c3df1981365693c87f09987432c6614ca7955e12645644bc38792137430b4a0fa11a1f72137c26f00c21bdc39482251656435a49fc33d0aea1e7249ccbab2352267482b92748c1731e41148b2a84df01841378bc31272182a41dc5730889182e41d8a4b13de136c30584e3127e0cf46538a0f07f20f42653cd0f039a1cea5e1c33b1aba0ad41e184db09c21d0c10f80690f0205946878e58907720ec2b98575127d20ee222883b127d24e6137806112720cd437b82210f3a15cc2ba910721da1e8426d860d0ec625bc1fc8bab187e104c83387f0927309bc49c8a4b13de138c50784131a1e07340088cfb0f7a48f2507ca4b13de138c30586070bfe136c72c918b178524e613780610f4225dc49c8b430f1a1ef457087630e0e08b450785730aea419c87682b509c218346ca4a0f888a20ec876895d09b6138419d82b5194e082a49cc26f00c225bc5d586f7141e15cc2ba90ed09c2183449c82b51b2b39643a18d0f0f0124e62b9857521da18343cd820d127224d43b187f1082643bc1e84a0f80c209bc37b896f1756111441d90ed141e136c27082b5194f087c3a1910900d21e04687907a90770cf40b68965167e185c9018d0f09b61384034883b001d283e0308445010e021487689350f02136c3b187430fe20ab44b58413221201a42fe827b033e066482c444589c611d43a084298a6227ba1e1cd5d056a082c270874306121e02137c26f00c21bdc8de8221044e49e444385730aea441c493809d127909be93c91a7078609bc209922b0fe10f0e8d3866f088909be3948061141e164437b822504f209bc8de879b0786184430b85fd0a022004034819f08950f0e19e833b0f36199c0b2816b079a0f0c034830d0852135c30785fd23ad090e1218354941f46f439491a70cce01846538951041a086c13c826f1b820f5c1e7830d02da05940b583d900d2385c2b98d95141d385e6fb89389b830ae46ee879c885324ec0438935127a10a470b91349b2b135c3078619181132a66b88ae4994f1ca40308b29844a1bda507cae115ca2abc67d895d1c2e13746538ac892cb05b459f82eb07a2185c86585fd033e1404336495180c21bda4a6c3f31cc625ea21fc6d5087e1b5a48cc6f7031b25ac0c6822a91d70e54888483b839220ea39dc00f0e75230e2b98575010520ee0ce80c68d932d0c6e046c5a0f619b2301cd0f1cd517f63229266899b25a42e44429802623e482f43bb932e1fba16dc3e50fb108c61078329046220ea16bc4dd00250afe0338d94853b30fc1ea8303057106fe1bf8325046e22220c6c2dd07a505be56f8d7115c5018602e872100c105a62b9801302d6185a030c169057e1934323805d053a018423486530ae6063423586171b0a005c0b7894d0376022404580191656141c30c81bf08ee1c8c92a8cc522d61d6c3bf8b1705a61124724837d0852464a14ec1bf02d20afc595860307fe0ea4160864d0c8e194c3e8805d031a141c30c84770bd21bb439187df0a96488c24686171162005c23488eb230205ac00980f70a1614d43ad879d06460f3416f830f08860a74364918322320b5c55d8ac72326283c54542d79d0625c44bb896f176e37245d592bf0f1634ac2a28aa2853b11542d085c912ca03ec08d829d14222aec53b8aad15b22a2c2a2837f0f1625644af8e071aaa47c46d085851696108435b80d914550a7614e878f09990a76741897719160a4c7408971189e4adc4b78b111756372443e8bb70fde1fc40db878b099a1b2c3c9858505ae151453e90df01b213d414e42d7954e28145428b4b01b2))) (q (q (ReplayFast.packedGroup 6 0x2a843b18f9087bb1d2c7bf43db84c217a46cf91970d4a3b044568a9f13b6292455e8ac9151a298c1c0810523be37cc59c88b307b60f745db8cd1251613dc31f48ad84c23b046cf88ad15862ac45498a8114ae0f7c06b8381069a2294603cbab1e6922b61308ec11b3e17a43de92c5180e26dc5128a9913e229ec5288a8f016704141c087630aa236ec24c88ad1f061a2467183e507ce1b8c372890d122a02cc5db8f0119a9301e1308ec1258a15449638a87149e3ddc65b899514fa268c60352c784c23b0496287bd1b3e17a41ef855108322ce452e8a1913564a3a962c7bd156e29fc9238a550ec6256c6ab87f0a56f30548534b3981ae0e0459c5197a32e4ad65708abd1592154451991db1dd1465e130919715222a5c9438a92a32f465c5618ded15021d8c6e0519784c2465c55b9295a50e2b528cbc7bd04c217a48cb8551250e272c51c8a85251f1d8c20c87f1132622fc4ca83df198218e431b928ea50f1544317867918d64a5448051978f7a17a44df8a2d156a29fc92383df18ee1d8c93289951326186431a8c05117e3e2c4ef885d111a052c8cb9286a5631ed41d185e0a55322d43774479a55211e2947c757251d11e637786f1244611e2956c9730c1d4aa637786f12446089410d8fd6a54f488c37752a58de24a7e377929da4464a6e94c89030e8d4a460cc81ce9d831ffc2ee8ec0a51f20445b78863112a4a1e6aa832d13be22641d881ad0e6a08fc7084db9820a08dc6dc518d8932463282ac20d20a94a0e76387ee831f0b7403440f5816e063c07a5265957a3304548426184c23ea40a850ab800a2a626c5c7c90aa23142130c2611b162a1c1308a9902a2374639380fe9b1709845708bb310bd32ee65d8a6914da4a1c53a426182a2362c9328d8b02a21ab41308d9f02a2362c393805d000a382c9288a67151e42ac1bf82370baa294457988889b170544393805d04c237448f18d8a9ba309840a88727009a4a0c944928f01fe2a3c3b18dd0a51f367c8538a7aa5131ffc2ee81e70746141404590aea50f1b847c1cf8302494a0e002910324ff2a5c208867906ad43ae0a590eaa45f15b4308860f12d248ba183c30704a549ee0459286a4ef0c6c186435984a20c243a1426184c201742b3927720261e741ac86f6a4ef098402e9269a236432a8f1c5670c86175c2cb519fa23601a28c6c23723c509860a887271766354c1308bb302a21c9c69ccf8d225649e43a58a9b141a29d48ff8ad719823b6420c832d196e08dc1f18995132e26646aa8d491b9236841bd8e670e161e2c3fb86b7036a0e1424b831314550db61b6870484c32ecc0a88d39157a2b245578261233e154424c894911f6338c88f8a629a732ecc3e681510e4e46349348aa315561b8469c5269a4d2455a935c52109fa03ca934c74b14ea2ae45628419046e154424c911f23c6297a8c6c7cd0e9646345628793120d2ece02e8cb2888b15b4855844517661e742ea916f0a9a17226e8ca932356299c5288499046e338c6e8870a9bbb0e5c040c337010132ce37b883b045208847eb84e124d237746598084a4d31e049034f919a92268c55a8ab10cf23e42933cbab252549962e690aaa3c7338c082838523c62452469c8fb11a507260f385dd028e42bc0e4844ca4ab07fc01e4c518932314265dccbb14d9494e63b8a6ca15715b485585c2a49b159c32185d700c2165a924c0170225491e20c8a908d5b17442b686ad215716fc4b490aa9a7329a45558aa1151e154469c8dfaa48b1db455c524186fe2a2a855c60f2156185a91ec22505bd48e6371880a9e9f3d3c5634c2f985e1f9290cc28f243148ce3718480a4574334914c2bf2275489616a8b16a4434ae4540409d8576027290cc14b0771485e18f8448a23315d488c52138e860ab488552118a02185a905ca91169a399a7dfcfed07be3efa709c7c31c25481e3a189030ded472e51e91cb14514806192917486df1c241b78896a3ff3dfc57251fd864e45d25a7c4e3169d25b62b9896ca3f7043401d51f9939a3d4a79bc7670f063cdc58051f79b1245da7adc7fd1eb547c6180820504a53aa63e48ee112471f24754463f80b6248c31f4cdf8706337a105c2b5041525ee19d897aa3d30cec1ea430386060f4268bc60f1a2e184a8f3c0c91a15478e45d837898bf004c62f51e1a1f2108c22751d7802a03d2727c7c51c9d475654b83271509473e04c80950d6d472e04c80931462126426051c3893238da8d4d0f920ed33d62c2857d01b233d2273c08709cd44ee00c913aa32f153c3084217842e0aac16f518b873e079c229518389b635728c0c9610c5e254a8bec325113125962b6816d067a259461083d70d320acc00751719aba370c26d90f8a2330cf44b2510ba196442a10ec2ab0439444675d8a969f9f003c7e750ef998a1f9237ec6fd0b5542361fc833520ef0f441e781651ea131a63e48c68a017060435b5003846e09a27a8c2ad00d1056e595910881672174401815b01653c561f38f508e6718e40c487d88b23145c80542bb95321db454d426f9e2a0aea0a8c59100ba09bc0a886f70e6641dc54e8fbd20060012399c05d0b22054437b826f0e6641de10d82251fae2cac822c4db23591cce02e859102a21bdc41d826f0e66400e20382ba8e673ef4106896b1d02367c3a187470eb6136c27091ad0f021864595864d05c2) (ReplayFast.packedGroup 6 0x3a3a577caef057619bc4838ebb1b1726544d19195154d241e15d89ff0d3a241c943805d240d2bbe7bf8ab089e33ea415d866f150e2a0453f8a85151a18bc6de8a7c86af0aec3378357156e2b0c54c85511f522b843e18a991d8e4a4a1abc2bb0cde2bbc7d484f106ae2a4a278cfa91b162b2455e8adb23be13c26c5c2bb13fe3ea434e866f0f86362c51889c313fa2ac46f6876319820cb475d83e107c61d543a5899519aa2b1444c8f29240e07ac0308f909b170aec3378f7f0aa21f0c3b1928295df0aec3378a7b15022a143e487630fde26544c98999180a36847d489a31c0e29fc54691970c5e2bba69cc1ad13bd23164ca89a3138122967638eba89e3362c55740738bd21df455d8ac713ae291456f8a9d0aa201cc3e48fbd251e2b9a039c77d153a2b7c5638abb00e617a445286e115c61a742788a4b13de477482248a5a1c21df6039866f114a23143c6877d15262a6454887630fde26544d19195151d1df6347866f1f521df457080ff0e962b744f792230e4e1bba3becfa906821b8469c80ff0e4e3b043be8dcfa54e27ba58ac1e70bba42ba491cb8123292316039866f118a2c5455b8ac30aa22a641ef87c9064e225c4c08923132628f44e78a091d5207a478a87570fe613ec3b48ed0918b01cc33788c51f52476c8d587630fde45f44ca48c5914a40ac03988c5114936060828a52918b0d04348868f0cde34e46c088c50e4e440a6c0c7ff0cde3b0407f83a10f761b0402588c5226a0c7422886f3051534e655e8ab124a21c9c76092c4914b01cc4528fa91a722b0c55b8ad515321e4c3378dcf15c238fc5cc89871552381c4d1904b096a16aa69cc7950f1a19bc7d48d3913e22a4c4db8a91152e1044751881e9a731e343378d3915921d8c6c092b89a731e343c98341000a34e433787271c924a1c7504e498f261e347744d398cde1d8c3f7899513464aca3becae507be1df2456c9030e8522964568ac3156e2a6456a88a5162b3ea457048ad80e619bc1a088ad15261f243b187ef132630149108fa9159122b633788ad1f520d5e2088356915b22b433788c58aa24282456c66f15221f243b188ad0fdd22962a88d388a73003c00985388f33003c0098011127514e60088960858f005c00c833e80e70aec56f853900e62a742f48fbd15ce1e345638abb0aa229144eb928e80e714e47ad82bb153a0c9c5638abb0aa22b7c57387c3112e1e6444c8981114a23148de8995153a0f7c3e18327142229144eb83410bd248ec78a905b1c9218dc7688fe9083a0b3c1638c3b00e514e615d8adf04c2474437092a515c513c656c8a11148a275c573862f07be1b94371878d0aa21f644c389811316381c4d188bd1b42412c8cc8b371006202c403886911aa218458a84f1172a12042d78539035a3fa45c551d18576438655d90e11539466606c86310afd4386563855115be464c850c7631d5120a606c857e8ee31dc4414509b8eae426a0b9c01502e534463e38d1096730c9459c44b1867a12c275bc55321411f8667487e086673adc19950879d6e421a724c7c91c91426e3e1909a972b00dc5ca4173a1c205ca444c38b1111325e3438c96988f12746234d658846359214ec3350539253619d894ca25f070c8e85123833a44ba85ec2372179000e1a0800284771b9411d510f884646623d6c0670f592f9e3e38be6a1431f0488750918032426268ec61b1a393bde3f08ef684631b94118507d82ca4aba839c32724f9100620090cc97171f0c5c5505f8ace41ca2d4c38d0b5116462768590a0770cdc8914f0f811a3c3a776c595214127560dd89d49dd70cd47754e5d8376424270ec46b20f934e6193862f0f863bb45cc4b158aa2333c35786b70cf6076211dc76704761c1a3e6c76516011ab605392bc88f309bc378444584521bc215dc4450ff60aea222c2bb0fba0aec130865117d90f6e72e8ab085770f6c356844507460e841cb837d04c242ac6cf8479057629e45728e1d168a37ea15dc7cd2156367c7058005144a2a444f88a970822294454d8a8f0576299c06b86e1046e22245cd8943176e301481d85851c7a11fc523444587b609843dc85d500962c542228d391e22354a69cc44510be34e4222c3db162a48ac9178973088934e61ed8261162a1ee42ea804b1a723c4663e82271cb70a34144831d04a52c561ed82610f72175482f92791cb62af45468a6315c22b943708a9f064e292450a89db0f9a3c441c0899513261d343a788a91a923d5c81f8ef11caa2c5272dd05f1cb646cc932d26522ad417e1ed82610ada48ac3ce86f104060cfc2b680c3017e308482f52658c5e3a9493c8dc09cb70f6c5488ab714fe0f7c3b1922f0c3249921edc26107b6396c8fcc7ff17e5396e95a826107b631f472d8ac31bda3e463b189fd1462270c5498cc1196e0f841f189951a921d2c562875517b61bc44168a6d04522e6c7b7913b0dc6006c051880a9cb749fc1308f91252a09841ed8f911cb6046c3b18cb7132a264c4cc8e07134635246028da1232e09845538bdb093246c43854f919f222ac267ec55d19f9465e3ab862f0cf2307451391f89cb715443de919715322a5c52886790ec6396c3f751978aa2465c56a899d25864a2e5c08c76a32f1ef43b18cb7065a26544d18d550aa222649438a5b083204142d7870106f53e465488ab71eff2ad463b88ad932a)) (q (ReplayFast.packedGroup 6 0x1a5c1394d59a4a2485400291db13d6081c3178f3b151d2c7607c82bb008e0e8473d87270baa012c7108b1d063a38941454b1d8d321a5c84242738f021b0c7bf416995c229e411b8d6681f303e460f816904e619bc300d1a713b226544cc8d491b4248746ac8ab71b5e2ae22dcc9d3141a290458e4273983e011c91782bf01f215b402f879d066a08ac378805d166500ee01f803b0b9105a60238c1f0ada017c692879d067a05a413985b900ba1ec441d8b1884e7011c60f856d00be34943ce833d02d21a6434b8335064603e41398413084633ec7e780131fda205c3de837f046e407c3bd4273808e307c2b6805f1a4a1e7419e81690d321a5c87c80f90b72373c159808507a6138c30082729b9f1e04009898520ea1eac22545b98d2e373a0b4c0470ada3ba491740f996ea011c7d483a1018a15b40b4866f0d2e1a647db91a713b239ec393805f132a17542dc88a90096396c106822520ce412c89c833d02da003c18180c707ea03e2825ca8d064a412a833d1e508464794377831d090e0a2c87c8069060205941e9504b951a298c815c3811ab53ede023856d00be0e8473d87270baa349402590f91cb6089403481651efe108c15983d29eff4794129c48d0ddd05a67bf8047074248bc7d4856d182a39ec393805f0baa012c0b484230866094c1454169808e15b402f82bf223205a40898ed10b9105a6045808902d6020c0b482b90a02111a7bfc0470ada017c7d4879d067a48bc6928ee98cda059430b84cd09c600ea181c30307a927ce2b685bf0b8625a44f94ed1988e00fa763c39d1865394e1d28c329c431c9c1cd8f109bdb0e9473d4dd789c627ba6acd2370c5e35626eac04301ae33b26acc7f7216e2aa2623c4690ddd27ce4678616939b15b42df89690c1d0a7616e860280e737b44584047808e1e7c039829d1f522b2487d8b7514da3ea456487bd1a4a4234768841314ae0e147db429d808e1e7c039829d15011dee6ac87f08787394c3ec429d9f522b2487d8fa915921ef469283c323520a742098a6d06fe3eda1e1c33b067a27cc00d429d9a4a46a41e18425084644d427091ef149647aa023c047072e1e7c039833507e20d845bf822904423ea43bd8e771f521e7c039804716fe08841148397066a0fc41b0877b053a05b44e691a7019246cc3178d0b11fe2eac33c89d8939b469c5708abd13b628cc5248ae512ba154462389cd08aa2d248cd477b81920fc419a8d2520ee01a43bd8413084a108c0ce895319f6317c29c87bd0c5e19e43f98b351a15254e27091ef0c29011e0238fa90f3e01cc8998953018a2ad455c86791b5f2d348cd49539f52011c4a98fa91b1746cc56d49cda16a393a4a9d1a70aa249e433c87ef132a264c70389a3180a30b47dc89530c5e48d47528d0b068a3a8a4a9c6790aa22a345728325147d011e3cf80731f52011c55b89bf145a031455a8a7f157a29ac5a6876306fe1ef41928901139a2654210841f1aaa352486f8f6f25421c2a023c79f00e6349487c8fa9008e273c5048ad5150e2b84710899d0f7a0c9475186fd23b224042099077067a27cc80f40478f3e01cc69290f91b1641dc19e8dc3008e254a6c5c79f00e6108c21284131b16375c2a8804723b22a144e58a05147229c462f8995064a0dfc2858dae9a4b460c76349cd9ab24762023cdd7008e1e7c03989cd082645c40238dd7139a104c6c5879f00e63b1c87c9077067a27cc6ea8087010a25ac6924dd58f3e01cc4f98e8e939b19e4317855123b231444ca89991c0e268c6d08c2d1a16270453e80d901ae1d5c4e64d8b8f3e01cc6c5833d0676011c774895393e6254a6c5c79f00e60f0c6eb80471dd23ea43cf80731b1619bc76390f920ee10942118c5f09c247bc6ea4ec789b63b1c8f789ee9b171d8c6c587ee9dd31c9c2a8862f1efd375e3de80468787086c1e14dd58c1e185c0b2866c808f15447d48a331dd23ea456d879f00e61d8c50a8a491466276c546804714f240ac19d833d12ba27ce2718d9913fe1d02023c78d0aa20dfc11b89f30e0e375c6ea81050212250c4a4894b168612745db8da1103a265c8cc85431a062cb4023831519a940ae7d4879f00e61c9c378821b044a419c76390f900d241dc3018165084a33ec2708a4b0c2d3ede561823723b21d8c4ca8d551a92363e6c783729f230cc440543f9866a08841054001866a0fe40008361045203d414e4f7f8ec643a2768c39d1d513b1e26d929913de09cc8ee84d10c2e05b48764ea9866a0fe40008361045203ac034460b8c163a8637b80610de137b630283d29b7b0ca47554cb393ba1282577c2eb0571126e24d8fb6808f208466a8047042209aa503c499140d241e08390de920718c40eb86b0914b138c0b446fd8fde13c63ad8d9c88f30aec3378a87150229fc3e48f770fde26544d1919514f90d5e3938bda80e701cc1ab8abb158e2b7c54e8a8b15b215440a891930f9213c43708ae308f22b9c317809118d6243437e87ee89e30d5c54e9193158e2aec2a887c9114902465db809088f309bc23c805d0ded0d5e03982bb0cde3ea4278835715aa2adc5618ae112062edc82584771966217a481c99325250d5e03983571f520aec33789031c922b22481c07306ae1b843c9878d12062a4c5488907152d240e15d89ff0d3a1b843c9878d15de2b1452589ef240e2bec3a184db1206) (ReplayFast.packedGroup 6 0x4222182c4ad08f109ce37886ef0456019c24641c98ff21eca0e0c7790e9103e607c81c902d607341398e591186000439080f9039207340b582731cb207040e586990d2200043ce833d13f6138c08f8c47183e1c6c84884750742121c73d90f90cda1784224819d04e204fa15dc7bd1b061fba139c0f9039207340b586990112000413986f30f360aea139c08b003212b413942bb80021c8407c81c9000202240e6816b0de612c419e808b0d7a11bc49b811e839303e400081c9060a15cc2ba856d057627ec4c286a0860b000407c81c91f520aec390890f0d8a11e435084a90b6e25943008b1885770004390868f0d8a11e4300868f09ce0c120e4c0010e4203e4000890f244e1b1414481c90f3647020e4c05f000203e448786c5244e0a240e482bb08f200fc452846f0ffe24d422786c10f6524d687c86451e89243e29785330e292296350914d08f11bce57783d689cf1de415987490392138c01f43058d22444c007803c85770bfc17d871685130c04182871681f3000439082890002272407c4289914a0aec00080f923de023414682d70c1e17f4453824a84e70cec00c8015011210943bf84e681f300043908289000215b4139801901f224d2144c05f04e7000439080f900021bcc35e890f1da109763af8aaa81f3000439080f904ba017c07cc0010e420aec07c8001051200043798273184e020a144c6c50511243e0b6897f167d0aee487800105761c8400089c99aa20a324c2c4e10eee2d6249fc2a907a90aee15d890f23de24fc3ce8bc3010d25fe9088cbe926b12b435e425d800215b400c801504b9243e15d8001084a1b14452c72100011bce2b9857500791b1623c86f3121e1c5a01ec03d007e1c6a15dc001183e446415d856d0d8a022c25585bf0b92175408946c580020aec2b68c1f22321c8402f914d114a1af215dc001183e446415d86c5126924ee2538b088d8b023415f8721051a24ec37886ef03fe141c15c86c492771ddc6ce8e89094e25fa49ac9350002307c88c82bb126f1c8437886ef0d7a11a428384b1007e43e473f49358002229660f87210511177e3fd8c1885770aec2ef488b95462a9c6958aaa85770004390828d05ae0aea2efc0010bbe15cc59f872104b914e601f87210a71177e59f80010c1e222c2ef846f0e421af2445cb3f0002433488483f31b8600f401f87210e35217e3fd80a08efb004c008803a8513446414490650026004401f85388d7b1c6c38a83090efd18066ce8779002114e68a58da68a531d7c55c44e78e3e369c1028c9480e719448798b2b055a01ca23cc71b19c21c5212ec4ad04ba1bc216bc52d0a521c5215dcb3f0c1e15cc92a86f0851b1c5c298871a84bb495438d4001808e000434685d10ffe253c4f941c9867a222a059c2370ec61dea00dc7bd2191000600080470f3e1df400d83970ffe0aec348868f0cde3ea40e4804b0102388405991cd23da43ec4ec89950e96268c16b40b381660974687844b05fe0be43a1425d884e1e044c2844a816744342018e62803711e453d4001808e17a41d480010d1e1a443ff801b0d7a191432386490bfa02cc0078cfb226a14e440b825d03920a3450787bd0aa232ea059c31b23c1006e02387ff01420004348866f0bd2006c0e484e7221e108c0e4920d24f2469c3ff83a9139202cc30089d9132a268c6a491bf0eb215445f192c28c030e8494044e78d221a3c3379113001e004489a8799102e3de4797893c83933b041d181e70bba42bc393804c81670ea41ec80b3018a1c9c76089d9132a35246b691be81670134059920d235e217a059c3a31629006e02387ff0142349487c8001075217a460a804d0392139c30384e30f3a017c191833d1dd624dc49d89350036023c017803912ba25843de80b289cf1a3c4f741c98ffe0e8c0e442d795722b748ca8aaa851b0e84393831f044a3b04025828c8003180402387ff01f20ea42f48c15009a0b5c322928909ce0e5c040800089cf27245c78d5885af011c3ff8c15009a180407c83a90bd22cfc2738413084a108c94482d70a9e2ecc6ee8d5885af2cfc02f860f05ae3a1a273c0470ffe3054300866701f2139c0238b3f009a4a241d485e90a9e1e6c5d988a501ea35641cb903a9ab3469c4e4885f90be32ee93c8cbb064a2f8c55891b71f062a8265dd1bf14fa293c540894909323d725f1c32519760c947fb8ac513a628345208aab0166297a4e4ca8d064a27225d9c5730a9e441c49e893b0036249c49b86e1093236e2273cb3f00be1e74308860f245a093c19a816b02ca0f345d9806909ce49dc16b4bb380ce2cca4e4d1a715c22b948f986e113912c7619290e28c03011c12e8b1d09c234943ff8c15009a4a24300854f0f3646a42098425084644d43cc88171f9e46347bc4b1da19a2cfc876425d9a4a17f4156920304b9283e1148be293932b2455e8aaf0aa23e0a452c61307ae488c4e44601a19a2cfc966861100be1e741e691a2851309cc0b591191cb2020a139c08901162292121c22906c903e63fc8a0e808f03e4139804705761a6434b866f1f52180489083a11cf61c9c4ca85d51152012c7108e77163a083414482431cb52c766cf904b1d4a499454b8a5b07be438a139c0470ada1e747d480f9057619bc58e8d591766011c07c82bb0cde3ea42b6879d163a356419c89e70d2e09cc6eb808484e7)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x26c39d87a112de2eac4bb8b4312e2313c3b18255002600440078039011e35fc33786df0ba6172c7bc89610712395465b891f1f7a33ec3aa8b751fda0c9457c8d5b0eae3f1a174c0110026003c01f835522910a2e32e87e684a70044009800f007e0d548a4879901361cec40b82531d62336408142538f32205c04d873b00260044007825319d233ec3de87a112ee25bc5a18bab1896416c24c8039011e00bc3b18d7f1cca126c3448f3284a7026c0a88799102e126439d80130f4225dc5a18d71127a1e043618252850f004c008800f004e0d54145828706fa0e4c1cf820d1fda3de41928d5a814323b4385409b813644d429c80a118be00440078013007e3e141748fed07420e8c7e78f790f32180465f88168f63414c3408ef2824b156409245398022004c007803f197e026c89a80110026003c0508c5f0bae25842a88799102e000475881258f8e1a046dd40a18f32026c89a8539102e19e43b18c3d024a1e34871409b8022003c009803f197e1ec4008800f0026026c3938926813702842e88c5f0022004c007914b12c20004758861b0aa6205c2ea8f790f3200e4047802f00860e1411b809b12ba39cc7f6832501ae32d45df8ced11fe24141078b6b1622308c645837304d208d458f47858f0a09a204dc01301421744008800f2296317c3cc854500023ac43e0901f01351ec63d880a10ba2317c0088013001e452c4b0853900023ac42a9861b209233ec3e08c6b218f407c8634b19925e381c65a4539801e004400985388f6302843d8800f0022004c8a583a1072e09ca050c013001e004458c856d1d6200fc47c85c70cde153c8a589610d3e407c3ff894f1f1a1edc7bc8fed0742035c3e380ff0fde247c4ca8e07206e15fc4ae86190141180611b837f064a04143008d3f21bd452e2e6913b8aca2c627bdc55b0dce245a28ece090f7a37fc7bd8c5d0a3a2cb289cc59b0a0e37e2799c10716921c2c38487671e65444e2ec8f988b7b16f40e58478a21f243c23c81cb0b89416619b854d229a4162870c7fb21c1420674490810e3544263cb838f0699441e2838365239216543324275833e09d275bc19f0dee09d6283846b04ea01a228bc7c10012029c75b81dd0a2e133a743c565133e279c3ce88871632122473f8e86a1db19d43e387eea1d340245034f238f7a1d8c791867921c71e4c6dd4f239e460492870c5650bb6065c3fc915f2152141c33450cd8bae32aa864c0630cd142d61ec82baa14319d4569403d8ae615d401e82451bc9423642d812c9417123c50550899582154455a50858cf2319c5c08d629e5f1a046b14e319c623cbc558507593c22afa718cf2f1c61419e2838068892f08dc24b87650e1541863de87d909de05ec86c5059839616fa806c7c50f8e2b3a49fc33b127d088e1118068979f2a5c3fb8a8e906317342b2883116b902d62b2859b229e02d400b8b5d179e1712452c5db0ad62292804c8e518964182802c5d703913ede2478e88963f040407e8b1f09823dfe249849716092c7e3c3853b0e0e48e46d1481f95aa2b2c58f881e9ec3263c5698adb0c362af27afc6e9122d20ae5498a9714f620ac5284f5d83961a827adc79b08e93d1656f8a1315c53cbe2a98551157d3cb6886921700d13ba6123831d0515065e078839d0bb6065c0a44edf880e2f4a768c10d229a1c7a75cc5c3021e1df2104c2090e853a1e3cd8f989cff1bdc11482211fae140403446578c9a195c54a8675152d2616912913a8c8305440309095000106964c28ae70c822aec3378ae31a3226646d089971b92264c45f899511523d6c3af8aad15b229144eb85450fee1ad416586190c623ce43f290d710d60f642038a9d1516277c58e81a503b119065738f5b0aee19bc5718d191332368456c8a4513ae17a455685450c8139de116871c8b6f1a5c2db86bc8c83190435749858cde26147ad8e7e930b19bc73f866f0f4225bc5d58d19130a186473b43b583520ed273fcedf15c939de73b87a08c831ad40c1874d0e9e1902674c7fd19d139de4b78bab21ae4482731c3d92401389627c84fb179937761168f2c9baf294458e8a7a927b004c007801112792ea65d483729b9f0cd41b04db988ee16123bec00f0ef936be3ab900d213534961968e55093633f46928803047e1054083837a849708141254d83a30e19b26b6c159076d359e16a82b88cef089c1cc835e893b127433b4d59841a3a823b0c7611d71354669785849a4b2cb4401810720d919de33b8d628cf719ec8024cbf8e4211e265dc7250961309e317855112e225bc4bc8c41176e312c6d08dff1a16358c7a98fb90d5e1ac42878c26992b11dc4b64c27834e04745154be3a3ea1bba5e3cab51a162b0241ecac914c62a341c7883c97870e0c82c48e991d211225d9c22505092e3e37b820d178d2cfe0ea8d449657159c7b04b0f8c9a2c3a58acb2d1f1521de43b8b00928f0c7c4a34b0981de0d9a121d10d04852bbe10f86f095d30b5c9544a0f95b63584557493b9276004a18dc3f3063611224fdc48900be1e7419e803c93e7091c8ae49c9a1f20f3a4c2cae315ae25fe6b08aaa92cb1e74390805f067a320c01e49378ace3d7a49ac5db1bd91ae635c8e369187005c00c833f13ed2296072859a8ff3176c1ce8ae90d8b01843dc460189ce12643c98ce289cf126411b8385020a402467b44b18ef2) (ReplayFast.packedGroup 6 0x1f143f7866f1f7a317c33c867505450cc60078013002200ec40b803f1b4d00ee02e8fcf01361cec0098011001e00ec4ae8e731fda0e343d3897712de2d0c58883310f1a1e445cd87e916750cc604d873b00ba3f3c0078013002200ec4ae8e731fda0e343d3896f17563ef462f87630fde19bc04d873b002600440078dd90cf20a8e151891c80770f040088013001e00ec4b0809b0e7601747e787a112de2c445d58977168625c45db87bd0072023c017851d02b61fcc5c38775070e08dc714837904561e54198832f17de0dbc0da8457177a204c2be89290c4a10ca28ec09b0e761ef46bf83c10022004c007803b12c2026c39d805d1f9e1e844b78b11175625dc5a18971176e1ef401c808f005e1fb40db8f6f083e0e1c11b822b1736094c21d87950dc6204c1bb880b1252029481b8d4f086718bc34543c181361cec3d0896f175625dc5a187bd07821d8c0ad43c180ba3f3c0098011001e00e40178237083e108421d8da28077026c39d805d1f9e1e844b78b11175625dc5a187bd002600440078039011e00bc1c38237087600ec3ca8325065a0cc41978b9b1fda247c3ba91a51ef20f044058da3084204041bc43c18076026c39d805d1f9e08dc3d0897716861e5438484930f3100ee04d873b00ba3f3c3de87a112ee2d0c4b78bab046e10ec1c3803b162225c40098011001e00e4047802f122e38a480d86e50dc6107c1e08da30866202a21dcc7f0ee6146c3854433a26a01747e7809b0e761e84009800f002225bc5888237070e0ddc01f88f901fa2fc47bc43c1a036341c82d8da285d31e54194832b101628ec6d187750e0d08ae3cb879317361fb4714403b8f26026c39d805d1f9e1e844b78bab12ee2d0c3de80130022003c01c808f007644d482d855d0ab608ac34485a31d5d08ae04d873b0f7a35fa01dc09b0e7601747e787a112ee2d0c4b78bab05d224f42a789791b42310c6458c410f7a1bec0088013001e00fc01c808f005e23e489d8bf10076172c3cc8f790cde317c34f804307221fbc3f981510eb61dd42098fd10a3a0b0436180690e861e74378907d056e0f0461f822a85d301746fd8fce850f1f2c4b1425392de2c4411b838712ee2d0c383879506ee0dcc0d986e30e163dbc6258c230da604140838bbd10063b2c11a41a5976e34c20b7c5590d023a342d5845f099d056e04d873b24861e8202ec25318be026c39d800f002600440ad87a112de2eac1c9802702de247c65b84190eb62f9c48e87e31bfa0174788416f96ea056e04d873b1fda0e0c7f6825318be026c39d80130022003c01c808f005e1e944b8896f180a313c5d58b1110322474192816f2032069448f815b07e60fdc87c83d919f613a41a58b1d0f7a38f44b082cf19aa0a1c49e87711ae61fbc20f867d16590a1e865856709b6442c30a866f078a1fbc3ad874482b7004c00780111fda20640b781a5123e2474192833f087624f4174809b0e761e944b78bab162225c462780130022003c0a88433167a31c43fa913512ba19bc2b6815b063e2c3c143443380260044007841308661fbc3de88ed12b910ce129843318bd0a1e143896088770cfc009800f0022094c62f881901361cec3d2896f175624743e287ef086719bc33c82a3a26a15b43be41a581361cec3d2896f16220c9480c8bab12e222fc62780130022003c01c802f0f9232dc6f9841919ae399c3ad8ddf170e2c043f18c3b111e205c0d69057047a0ee44ef82c5053d05be7f6809b0e761e94192800f0022004c4b88c4f004e23e41aa8f7902de0e7c1ec834b069a08340648283087604fa0b7c0110026003c151895d034a3de41cf8819123a026c39d87a512de2eac01383550dfe0cfc65b891f079e10cc0b746ff8826003c0088013103224741298c5f01361cec3d2896f17560cfc3fa866f0cf244d42b6803a867f003c0088013203d0a8e7bc825318be026c39d87a512de2c445d589711fda0044009800f007e00e401788f90f7a0a8c20987f118ce1fcc5c3875b226a19bc33f85c70fc60c941b989d10b9e205c37f903f12c10a8e3de825318be026c39d87a512de2c445d58971117e313c7f680130022003c01c802f064a406c151891f1f7e0cfc65b841918ee0d340539030854706947bc839f00260044007802706aa0f3c15182b908670c7c16a8282867f004c008800f123e3efc4ef42a38022004c00781a51fda206448e825320ee13a426d8c5f01361cec0098011001e205419287a512de2eac58887bd203625c46028e3d12f2368401c808f005e46043ec83e50e8231743ad82a2834b003c00880131fda206448e825318be026c39d87a512de2c445d58971189e301401c808f005e1e6c1918433067e06943de8e3d163e406c20f89270efa44d433c8901184e1d6c3b88961242624f20d2c09b00260044007895d11da24f40d28d2b0efa44d2219c25318be026c0098011001e104c58f87bd12ba3944658896108660a1c66cc72302a12c7e3cd80130022003c63387f3226a19bc01d49278f7a3de44bc8da112de2eac62f80110026003c01f802f11f219bc35087ef0fe62fc417a91810dbd23b603987e49033094c62f809b0e761e944b78bab0026004400787c7218d1b7e0168a2b0d6114e630d8553177d094e12982e9102d094e0098011001e094c3de87c70f92257448e891f0ffa2062129c253226a)) (q (ReplayFast.packedGroup 6 0x24b44988e07122637242be857f0be611ec23f80d5019a0036006880311ea33543a782cb0ed2133a282c419148510be7de85d10ffe10dc3db83a118061c8421744378116078434a8504885f15b47f8837d0aca15c42b7879b0a9e044c79285c712d212bc291842f0dba1b5421b8e5d0c3225cc1e88d9f0dee4a6c1068d05242a498c7aa8987130222a46a48bab1ab63da48514f258ada3fc42b28571161e1e6c2a7866f0d26003c1578f791e4a1d6c6f0820d037e485492886251dc217cc262929a9dc3244c7704f799ef23e0e54380ff15313de66cf8a3f1e0d0abe157842307ae43041e74f55949e03fc5284f338f962b4a389ca710e262b5a792cf55161d06fe52c8acd15662a9454181bf14dd3c461928917112e250c47f8b9b21fa293465a8a6e9a0b29ac55c8ff7156d280e2df85c50396280c682869e9e1b07d466e4ef38e4e326a707c339229a4262264c4c921e912b670784ac9dd721540964ecf8d0229ba765c65b17911e663cc8ab289cf1e5c3c98559154a29bc52c84e715993ade54d8a7517da297a063c0c70105375e6eb8a909cef123c73b4d7b9af62a6c3e78ace9d5f2b0c3408acc98b31e8462c8b7c83ef1b9448b81f70e1133ee37b8ea119f5103e20780630fca1bdc8e48c27866e309a747c3991fe52cfe3588b3f0d5d3a3633c8a8097db04141c28d151a7e37ca462c8c51a552d7e5af8bec9cff0e8c8244dc7891e371a739c1050f613946254916e9c77352485b4e258cea3bfa6f2c6ef090e01a26e3c75b1d1134363938d0c9b4f45948404b45968a2cea698c3370672020a67dd1070fc9067e33a8d1880572f7c3ee87df0056067c73f4ce9845a2caa672c0f506c1335e2ee8bf4996314cc3504c818ff6305262fcb0f110d309e19a83391fae11ac0414bf1832a2fbe226845305fa0c825f6c7df0fba067c03482dd1d6e3a3a5eac7251ca52d7e3ee8b5f0a0e1dba19ec33d01052f4e00c8de4978b1ffc0024b8180be1e74377833d0912020a06fc12d025e029406f4b2b851a2f8c38d4b278e424ac45c44b21961e1e7258fc33507a92c665908742962b1ddc6404b0f8ae215bc04141458bb60e740778144947712ac487910492c7176c1d187b892c31d8c759495d96321fda49ec0f9183e198a073c0e7010524a687c83d090ef0c9481542658cfe2c52131d1a713b1085655a8ab30d9606aa086c10d0baa296c02185d514b61c8412a8d55110a46c41c28267041a2dfc77d8a96821b1c847928ad51a923dbc1a08255009a35544428a39140a08dc24b8b9b0f261e541318313062a043452d8043070a099c80c8877042904361cb8bc118a6355470390e100023d8455a8b2718a60e5c8bd814503c6077c21a80fb021a05c47088b0d152d098e56a8d49046e1c2c2478b9b0f2a1e4c1cb8bc115b6314c12a804d1aaa22147038263070a296c87080011ec22ad4494820d04ca12dc2be492998222a5c6608e1107b203ec1af879b0b89098e11b8d55110a09a459d8263008610641068a5b18222a5a493c553206e15f478080d5019a40f248fc57317a9247615a91e88eeb1dd420d87f091f31b8c78648ed8d2a410240cc4a90b7e1a4c2dec5c50b7a16fa40bd07f22611fa637886ef0452122c03447e381e219642cc468b8f3a267c34547bb8ebe297a23cc90f08f11a2e82c868a81771e6c05d47998cea2ad23bec425079d1dc63bb873b8ef2003a37fc425001d1a2e3cd8337229a17122bac5750ae6020a2d1ce7d0fdd088e0e68dc6810b1fec5f9408381060212043c3931c7644341114085810e0214007459f8b3e16742b285e48a3b43e4212844e88e32aec3128ad088671a0456943c185762b9a169c2d306410dbe3ad8f1686ab19d45a982a3210d0cfe5e28df28663413c5c0905285eb00cc01a90de85471fbc17a87f2839315647c1415b872e1ffc3dd408f8fba1bbc2838bec80bb17440e4403f872e2f0201dc7630fe900e655983db0f8e1d8c3d8402f8c9a03e2013c3fd17a5004e6f284710e35003e007803b244e205a007c2a301361cec0138cfb0f4225bc5d58971180a1ef40098011001e00e4047802f067e056c3f7866f036e107c3ab803f226a1df41e0858b1602258478a8f92807f009c67d82a30f7a026c39d87a112e23014008800f002600ec40b875706aa00fc38d833f02b60dbc20f896f17561fbc0db866f082601747e7838d068200e4047802f12023acc3438c5f123a2c0419891a90f3610cc4b0864300c22cac2ec859688671d5c78a8e2516350cc601c808f00ce13a48858b1b1e2a2582151c09b0e76009c67d87a112de2eac3de803b102e0a8c0138cfb0f7a026c39d87a112de2eac198875b0fde19bc0078fed0022004c2098421083e0dbc1f88eeb0072023c017877f161a0f3c15687570f3a0f045808f9301361cec3d08971180a2edc0098011001e05d40b8910b0ada258439991348783004c008800f0d0e1a0c672913486df004c008800f123e106404d873b004e33ec3d0896f17561ef401d881705471fc43ad87e280e70d3c1a5818505a24042013c2a3127a003c19f805d1f9e026c39d8013002239cc7f68ecf12de2eac01388f91f7a317c002891f07ee1f943ef86191bb22474039864d0ca6104c218843512c203dc3f8813f0f1e33247bc42a3867e01747e7809b0e76003c00980111ce63fb4767896f1756) (ReplayFast.packedGroup 6 0x26dc51289f1203a175c3ff8a8f0c02010c5498bf9016a10dc92684891062044c54a80fb0146437c44088b3116e355410788f918462d0c4ca88070ef609a43858207213a286a82dc2dd0e622a5a82cc3a10e4e2ff45498c1320b21ffc54b50598b422db454c504188ee02d216eca9905ba2a440008a950c3639f433a8eff151d0b761d1811b153226dc51285db126a299c547804d16da1d8c2a2923118660b7454f91db14f640f454a86750c3e1fbc88a82bb0eaa1d5c4ca8181163635544358d9f03b20dfc1da503d805240c613086410bfe4a6c7504b6d951e1a945498b6d153e0494815cfa915291c063ca870106ed40767de91daa02b39f48ed864d0ace473480e901524ae136c80fc64d2359407632690470fc940466258bab0cf61e3c5a94ff780023ea454f874b0e422a6c94f8ea08b1b163411080e89fe718e47f6c0d51a9d3f3e31b84f917993f1e33f90430d613efe33f90be9f330cac068834e9f2721fc120498d931a384a7bcc1cb227d3da62ec85991eab03dc072452381e6148c3498586896b12d42be4f3381d21e72792c54515b50cce3de833299a71ef46694d078f2a341a6c0c5a11b01309633c8c248eeb1f243ba403d8ada00f26ccc575245920662b78818927715cc49d456b9b320cf207bc5691f3103a62b480f6810703a4041416182c2020a0b3c16701050386070808281cb039404140e381c6020a0b6c16d0105030e0618082817302e404140bf817e020a07bc56b010502de05b80828147028c0414017802e03da0b8c01702e1005600a8170822700540894ef994c629e46228aae9d7b154c311847f18b500e655b803915613a4619e879c9cbb412c55e4d93959a2a947918abe816729bc0598acc822b3acc24c8d928183030408a4d81a58616b46658d80933f267c4fb80829c9719d45664e4994e219d45374e3ba2fe2ada17ec45305fa11326f7c41308992ebe3b18baf0f41362e3178cce9b0f381c45485851df221da67bc22d22b9334e3d08d7f12e225bc33e8c0517563f541324c998ec62b6c5198ac9155e39248c44b6d951e2a5c7918a92838332644df416382c6020a008c1c100212cc62a88b310f49070688081c092a339648a08b589247154461a433d86760cf2452d16d22d51b3620f8ddf0fe9143e6b18d210d621abc4ee81d90a1e21a446e84a08673186486b42fd85fa44a20dec38712ee25bc1298b431622312c85e8cf702121e4c3ca8d071b66377c6d1419787ca392a0c7c7ff129d05163408923209d0466077839d0bb601340cb8d87028a06f436682dd02320ce42458def031e0d8a16ec56505ba351a366c145073a176c6c381bd114a457c08c44299d22265218cc6690a021d042148a0285bb0e742ea90a921c21b346c34131803212a4840402980021ee49268e7b1c763ea46c592790002159c030859721960b042cd80c90c3226a47d4802f005229044e98ae515ba29d476c8aab15123c8c1bf8237064a2b141e1877b016a0f9c210841f0eaa046c2dc88110cfa21bc0ec9114805349e40648001219601847d4802f22a21b8472e8951168608344b582dd05b2087c4cb8cd313b21fc4337841304c244641e983190052020c3028131079e3d6c5ae848f15022db45364e5d9f52407271dc0010ace1ee403092690b2d383e24a8bdc9af717341d087b899a719e41314c63a3c6190c8fb43a58bb60e948124bbf866e383a517c4a90e29285e5178596805f285c8d391cd005e217a517c48b21ed285e5178a1696af1c840474a17942e3ccc5724a2f983e35ea2dad0f10fb915c633a87c71dfd0abe174800d0baa15942b68571161e48c41d18c330b6a2d5c02691bb021e1c84352879b21560abc00786d5226516d65878ef3001a0e8c2b692311fe20ba435285651ec217542b88b0f0f3601348dd810f0b6a0abc00786d51fe228bc33a90a114871d2c5674a2f8df6098c77f8e3b13291b5615a8b188b6b1a940028a8f1c4a2a52174c00d0baa15942b68571161e1e6c2a782e9129e48c41d187ff1fe22a14779804d000a1c4c8dd8a97021e0abc15a842f9632003a174c00d129e0e8c3ff8c330e422b52006c5650ada15c42b78b0f0f3610bc0068a5b156a2b2c54280d705d22b5436a8a7107161c84378925504021c6c2da87b30f721fec21c843115b60f3c5178a968dab0e8452142e9961e3bcc217800d0ec6159455a8a8514b6035c634856d161e153c0028a97183e3d8456d857f11fe381c5d589870fe21f643a5841307b2370c56b400d8ada1594217800d05d21d6c2948bbf15661f1c3cc854f24de24b4239c91308e50ba655987c70f322efc631926e801b153c587856d0aca1b54217800d14b20ba45dfc6191d7a3d82174c56d154a2c3c2a785a105d23bcc53742e98a8a333c5db892d0d6e075c357867d0cfe24146458dc911fe2dac51a8a01138e0e2c02184c11e86115c23b847f1cba238c66982e915e62efa11ac23518a9397602d881312bb1dac165400d8a9e2c3c2b685650daa10bc5ab86750c361f1c0f58e5d12ba279450c89ab0fee1514497892d1262381c4898dc9233215f459b85f308f611fc006495d8cea186c4ae4e5d8f8e186c33a8a53196a23fc5db8bab125a001468c8bcf0dfa2aaa5abcef3161d290e5878b570b6a409236ac1eb144227b44d98a4f150629fc53e85450f8e186c33a87f7125e))) (q (q (ReplayFast.packedGroup 6 0x49e20a0c0e5028141a62eb8f84a0b7175c92687b8a0b317442b78de30b8a1a5492441318e4204c281ec3df163916de0008f3d00021c8409885b70ada2ba49564cbb935a32da5adcb5b099d0f762a281aa858f17342e883dd0ba21734061898f01f20244023902d0009030e4c7902f07ba263c07c80470ada186465d8deb180218441639169018540be8b28046a05b37ac6988bbf09c612a40308f5a96832d0418186110c2a14ac0074b4182d62d02815c5cd0e4202d2492cff7045224942cd8361091234c27fbcfbb06c51ab606e80070d593f6626785f2902b205407c4f658f8e3f62617c105091e42c4708458d8b1a103670a840d1ec916362c68ff7185d16362c6859d1fef122c8774f659c2a08a47b283651f772bc46984f659c2a08a42ca86f69ebf2ddc1a942db8c3e0b6a779c22d16293a66698879c8f9b0cd43ce8b0f04420ad46ce8de116321e023b3c7670f9932f60b8833c96bf32f4079402b80562d7a73fc37f070a293a5f1ce5b011a02245f14e5b9d9a2caa715c22d1a2532fe0f0844d08a2100c19049278c4a249a5f1cbe3197d383e52c80d7156526364c68b989beb36347594ddd911e22726abcd890b3533a631a8c0a99c718ac7154c7f8b16095a60dc0dd0b51300634c8697001d2bfe2e08d5718ed2bde1978f5e88f322ac2e285bf021e11e2455caf7161d20e634490c29067261c4c08c4117561e943f98ad10cea2b62139c27303860052139c0bd038605c212bc5cb095616fa067c0cf106508e663f8773205d07fe82181da83af29ec0488a9d1b3e4b5205fc383064a406a050c32507060f9c41c8c0a8123028439080bf01222fca05fc0bf15222bfc52881d71526496c8d5823901421bec51289f114f6367c06b838119a223fc4848b111896216c45790df169641b4095906b10ee07b46d182572059024657f81d724b62a4c05f8a910ff61ffc54f8a971382024448641d78142300c54b8a8f0a8a075c54f8085190204c40ff41d783ae2bfc6018a9714a202fc54886f1041a089c53d8d9f070214e47fb8a9483af1f448ed8c03152e028457f8a8f0a8a294411c89b7144a299c098804303fe0d0463e9081091e13044738c8b180a24c43aa87d90d6e075c86c41ff814202fc378820d15fe29445478a6700862a4453d827310ee07fc455871b1783322c7b24b03812224b257fcaff1cfe2a7a57fc0bf152208e476083a3152e2a3c6198545152620ae048892d20dd1aa644486f0817f3b1441586a901422a7c3908203017e0e845fe8bc1151d02fe0508721017e080e2eb8c00817f2a7c5478a970a8a20ac5288a670086028439086a904722f042b285cd026228ec2de848f0982322c49881ab0fee2a5433786f11bd62d7410180be905702842ed86b987462fd2354c0a10d520e9408c46a9872e1aa46f480a08d53028454786a9152e151452882390d72299c3928bb50b9a2a4c8378679125e24ac3fd89a317562a7c71b8e6112011ae63548a5104aa02845478a970a8a08e43908bfd18fa4264549848f20de19e435c46a98142175c5fa423984721ffc35446c593ce020a354c0a115fe2a4411c85d7171112b62ed90d084732a5c25684fb047112b631a862120562a7a11cc239153e1fec74c4239952e2bfc54886190c3e2a542b382390bb60e8c36285968473294457f8a91152e187c54a85670f7a12b45338619014226dc51289f1151e010c1c286a91526496c3a5823915361d6c3ce83231056404c064925719da138c2708ddc90572bfc54880a1152e187c54a85670f3a1d6c57d8d310e4220aa354c3850086151430c8df9212a032423b8f4311ca23bc6458bab10b62074498812f02561aa468187ef0fe61da41b88bdd062a09a2256ca9715fe2a4405083a10e4a412454f861f152a028439283a1074a412454f8a8f1af62a4c5288a97136e28944f8925b04721d6c3af8a9b160612b438a42398cf224044ca89991aaa268c6d08ed70b6216b424a87970aba1d5c4168bdd1016107c11c837a9783496c5498a970cf229444db8a2513e229ec6cf8381105624044ca89991aaa268c6d08b4b0b621d5c707482b81421d6c38a8717091e08b44154aff8aee2bfc352861b205610425b6c72125492bfe54b87ff014237d457f4b658e42390257fc0a10e422a5c57f8c0315252bfe57f85dd0ffe29ec52880d70b42367c0828a7b07022a3c0508c1914ce2cee0218ce919d92bfe57f80a0966b1a1c60d488196761e545cd42dd99a22cd44b040a191022a5c16e80a091031ffc050815b87462d92050ca99151e056c549849901422a440008a950aa629440258ce3110224343938ef3074238846278e5b14f62226106887691032a3c5288a671526139e24c823719c60a5e48887631f75056e54c8a8f01422a440ad8a970ffe3e342e88c15129e29ec1748a6714a20e2c06b8d9f008608dc4448ced041a03ec2e285c3052e1bda0adca9901422a440008a950c3639f471240a191022a6482c8a67046e416c5478b6d0bae056c7c6924d15261d8c54a84e709321a040504b6d95322a5c5e085cd16d92f064408397151e2a5c2a28a9916da2ff45e0903d153e476c54a867503563184103488191022a5c54c905914ce29ec82d8a5106fe08dc5478b6d0a8a173405a8477106240767a180fb20d22392440ca9920b2299c53d905b14a21d8c1bf8d9f046e) (ReplayFast.packedGroup 6 0xf7c3ec84fb0eae19c4627834105da106c01183b304aa0e34002850d0d4a18f21d9c2ed083630143e183df0fb21d5c3a588bf08e10bb61d48341180a1a743e183df0fb202c42bb84fb0eae1d2c33888bf189e0c9c4eb8ad1243e3364378820d12660d440c3881116de212444a8d0081633014338869d0af2275c55d8daf111a21743e18f1505da0f7c3ec88bf189e0c9c00180b107660d422bcc2ed180a1f0c3ab83df0e961f6445f841b000611c6058817d20e60b0c0f78fc1112102c60118c050f860f7c3ec84fb0eae1d2c33888bf064e20445b782cf10c621ec44a891704260b0c05881ef2591106e60287c307be1f6427d87570e9619c445f8c4f064e24cc1a8838f0042061c4088b6f10c6212444a86ad076715e406889170766106c20e87351ad90ece7098b8b11261cd2176cc050f860f7c34e87d909f61d5c3a58671117e313c19385e9207218ac23889bf13f220445b7882d1092225400182ed12660d441c786ac85db30143e183df0fb218ac27d8671117e0c9c4d389fe85871f0c1ef8327076641cc17682c293ff0b3c48b45638c32389c23840ab9422275c582400b819215dc2a79175015611dc2cc80dd154a046c40285e512ee168464585630016414410949a78bde3c7c0f790729323151472342cf859e44f4038469d93221a743ff85d717120c9c1a08ebf256d22b61c089a71d75224e03a81588d3b30143e183df0fb213ec4c885770ce2313c1938b710d3a2b544e58757003a2a9c3938d7b0de22b041068351030e049431e469d96e230143e183df0fb218644c88c4f064e0ea41fd801d0e4e35ec6c985671126167424584891ba242f437889ff0d3a22b26e8c991180a1f0c1ef87d90c320ea41fd801d0e4e35ec6c98567064e313c449859d117e277c0a5917696e326445b8899107be313c60287210de20834499832706a200843e187d90c6a13ec2bb8671117e1d2c3ab8f8b102222344248d0187021ab25b8cc4f07be1c843788963041a296c1c08932932330141d48861000226445b890330e962b5c66bcf3d253a3a825b8c99110c22ad460287c307be1f6430c8e3d0c6626fc0008671189e0c9c1a083a90e421bc4106893306a248d43ab8b4f24a2204410d884901460e0406e49918ffe21840008c4f16e237a2430cc05132221846278cd716e30df46808b7099af3adc430c671189e30144308ab3159a264466b8d59a07a296266bc7ff138e2acc3e1894f1c624a3a4c8c7d11ec22e62430cc050f860f7c1a083a910c21f443ec925119e63d82430cc0507be40e2338c671145a21845228c4f13222dc41068dd10de126461be837f0702287450c85db1cf5224e0648d5906a121861c1899108ee1e8c4bb8c8b052519c66028b99189e18bc3128a39146a19c4522886101ae28642ee8ded01fd21862bb800107be0c9c1a6837d207a335c50c4671989e0f7c19388610af219c2430c893143a0c9c1ef86250f3e28d46278bb710c203441a8820d19b23db2430c7c3064e245c036806b009e22fc7b188611122056439a90729ec71f0c193891700a2313c1ef887900e20e0c49948938c4a01b4035804f117e313c3e183df064e0e3420c834d1c262e2c068857902b2245c43188930e69116e22d8f62a1eb1ff4606466b80ce018c33550f188ee01fa871d065001d36662ba8d990e7218521a2c3451c0519ce29e86730d5d431e3cd8d4d161d430e1178376a18303f41bb50bf976e301478a878f233142f68548ea095eb0c8c57a50b78302061409750b194de2a0c0018a94a157006427250a98436089403481631985429e7f880f923b5424e0488dbd9b3e429a4eec9991b4226544d18e071a4230b42a189dd166e36f475150878aea1e7283ec5690b32165c0769092a0d703bc49247cd8baa0e8c5fa87cca00b02448ed83df078507160e2801489cb1d0c3a3852d09c937d66fa878a8e271c4c56a4cf38ffe3052668cb650af91e165218ad28d730e8c61945b7867a205229cd06b0b6e14e44b185288a731d7c93c86b9158a14e45fa83a30b6d1ae62db92790baa1ae229cc5770b6e1d7c29c8ae520d6177412e89ad23fe151441545b7a0d61d7c2db8ad723f21e14294875f0b6e2b5c29c8ae519a2189456780f90ffe30547834cd18ebe16dc56b92790ffe2e243af85b715ae1eec7b887850a5214e457292790eb6174456291af19a23a2447f848f19e53ade3ff8de88f0b41ac3af85b704062b5a2dbc5b7125e380493c875b0f063cf47448477091e12e412e45b78ebe14e457285b71ee21eec35287690ed600bc3c2852923fe035c7df832507020f0c1f383e50eaa16e23c2c5b70f763adc7b8875f14ea0e2c93c875b1d12123c689825d1db208b402184c111de20743c24eb78f761d7c29c8ae51482274c50687690ed641ac6bd8ac504ba19e43ab8bdc8b6f1d7c83585b717b629d22dbc25520d61eec1cb87b90ebe14e45728a4113a628343b4876b04ba3b640218eb719161d5c4988bdd035619e45678ac517fa1a942db85e09d6f1d7c76c825d24f21d6c7db84c08a733ea4836875f24f241ac3fd9049010a30641be83a31ee21eec19290050a523adc5628c03135a340429c4eb78aa61a046938eb70c32217a802d06b0ff649e482483a318323ea4836900517f239d45628559183e3ada837c68117d913ce2799052a0db1d7c567506b8e42)) (q (ReplayFast.packedGroup 6 0x2560ae809513fa025c6a389e51a1a0e144f44293929622ec04b815d05ea0df41bf8c1313d105760ae897716860a4a14bc0c9025627920aec15d052b1e845084293806a00dc6af415d82ba0a4c04a89fd0df600d401b87fb142a1ef43ff8bc5140a02443b1870b1686265c3f7866f0cea280400085cd0b0e27344b490cb0e9622c4506415d82ba1fec50a415d82ba0a5c30c809513fa1bec30f862f140227e4320829482bb057414bc7ff1409057604a89fd0df605745008001052a19040309268852b02544fe839717f9057633a87bd02b90a4e04a89fd190228543de87270df6049c4fc8001140218946018a050cea057677f89f4824f17347a4409f85ea27b204ac0951402156401a8033006e1a0414b85b2813310a44b04095812a025e5088035006e1d8c66d870a812b1bec01a8031006e000404a91e308ee1d8c3858949170a0a5204aca050cf2025448889a31686265401a80370ec6027c3864095940a19e401980370b61024e1978f90811f1c4c542406f9d1a2a12036c2b5055a059c0ae84d900d101ae2198ac880a723d42674051809e32944868bb7180a40e43aa81891f0d013e1498a45011e287467980951492023c50e8293148a0e8451c8293148a01ac036805100de013c0298093137a023c50e80970ec639ec514860b024e40d204ac08f143a0a4c6408a448127023c50e809322ca2882049c6ad1462106c524808f143a0a4c5228725012602541d08099074a080c8128a190c1604141c08eeb125d02663568a31083629240478a1d052629143928a2d013228d407c8a250d3a0f7c20c8993167231dc50c8ec1147102663568a31083629243de808f143a0a4c5228725012a026431286811a4e28647608a391a3a4454497875b1346397c65246ad852629140478a1d0e4a1ab46018a388d5b106c524808f143a0a4c52287250d4a0e845fe8a2d0d5a182c2ea892f143222a45ed86f111122882356c293148a023c7a48a1c8837023c50e8293148a1c94824808f143a0a4c1d08a4485271ab420d82930f9e29043d189771b923f7c3ad91f10e851f3e035806d00a201bc0278053052626f4356822d012e02643ae894114250a4e20d808f143a1e8c4bb8c8b0e46390414946ad8d5a28a420d808f143a024c04c87a512ee2f048a447c380e22f92356c06b00da0144037804f00a61ab44de47038fe61fd43c887028e6b1f24793471780e22f2a356c41b012e02643d489770ec6372a338c3d102c3058403444bd81da205a20dc3831442023c50e841b0ec6459451e441b812e02643c58c8d12b1023e25e8a450f4212f4522838712ee308c035806d00a201bc0278053011e106c4de44bd897a29243fd8671145a023c0008a350aa601ac036805100de013c02989bd04aa307c51287cf0056493c2dc4671897a29243388b83147119c625e8a490ce23ea451a4671945201ac036805100de013c029808f137a12f452482550ce2046450c90e91462173401f467194421ab450c838b0ce11ab6514806b00da0144037804f00a6023c4de86ad146240248e546ad897a48c45244671945201ac036805100de013c029808f137a024c04a8a1921d228c42e680b50ce220c447780fb211915e633a89d8897b15e4518806b00da0144037804f00a6023c4de8a29097a3c8c51c44bd80d601b4028806f009e014c4de8499012e024c04c87631fbe37d44ac8a351c0200048f18477097915e62bc8a211f1a1ab4700806b00da0144037804f00a6023c4de8093013228e43de87631fbe25544af8bab1b4228a43f781ab098219bc51a848f220a0002356c06b00da0144037804f00a6023c4de809701321ab22bcc06b00da0144037804f00a6023c4de8097013215e4356c9590ec61e2a338c2932082472a2bcc88500d601b4028806f009e014c04789bd012e024c1bf90028837025c0499002811f023c52286710f4615e44bb820d0835023e028806f00a601b4027806b011e16e4356874b16ae2922338c387148a0144037805300da013c035808f0b7219c4356c7fb0e962922338c387148a0df46f4450d8f42186c2a98cc68837322c697829284df1d2c2dc408f811e292420d826f0ce2291404b80930f4225dc6e48c230a1a1c5c116838704d119c61cb91f90f72182c4978e011e7a11dc149460b94724aac8e78679058e28c2137c26f08361bc2137ca2104aa25ac137841b0ddd09be12a860b162e1d1c1378567244509be748826e8c171d0c3a387771c3909be07f8a24811f106c378808f041a1bbc23b87fb148a09bc510838d0af31e8c5d18f6684df101c13787e5146a18642068ff91459158e37884450dde4a6c27f92231c2a43ba137c60b04dd14363ad8fde88e312a438f85bf1ef2171220dc7211452106c522809301321e9c4bb8c2319163d9c5d084c288371c841c38a448767311c84842ed8fe21fbc0db82c305da2c0451a8eb314610bb65008eb313f90b0e3438683157d04fe84e8316825f04ac0d3812e824327ec79e40b1809a04fa038c69d0ce222fc6278c050f860f7c19387d90e961d5c27d80b10aee0bb42f4862b00e224cc1a8802101922c6c4088b6f10922254356838f0242284472b8563155a2b1c2ac818b1fd20cc2038c2ed117e30141ef874b0f861d5c3ec84fb0ce218ac0118b6f112a0b0c2f7887b064e245c001807085db02c42bb8c050f86) (ReplayFast.packedGroup 6 0x2d5c5b7c4891d212d5e2b3805f02d6109417583350dde1c9c48c4b4987062f5a59fc57502da185259cc73b0fe51d4e33e88b68ea3289c3a987510f6514562fd85f713ea188440e445f9d02490453b435597fe0d4a16dc221182103762bb85db14a6296c4d5861f01ba24344d18c05125e26543ec82db06a90376192861f08be156476b9029209a19ec06e8993133230146d08e3d05b63b747ac40dd820e0c9463382a305260dac42d88a9108e202c0f98c91069e0f9c06e4293925e0a4a22fc5591a22245c44c8421121a24b44c98db10525014e4898c051ec21d2c3ec85f50be61d5c3aa817b08be145402d8052965b202c42d4b1b89b21d02583ca810ab22a0a015cef70e4e00aa055cff10155220611b82551c620b0c44089c3157e2a8c5408a570c4a1a1419280d7008633b42bf80fd13fe23fa420c255159a2adc5618e3b1a4e29740f383a30bba210447f8c4b20a603ec88e484184aa0e8c5708ab7159a40dc064804d108122063408ecf154a139c52c42c996d62c444404269846e010c1c28e07110a352413382691caa0b244934b0581562b0a50ec91b130e26542fa85f31d762872580c7551493200c3d94a479e122b12522ca6b14aa2ac42738aa0948320bc3d9495b94da3b3c5328a4d14d2256c69f91c2947b29b45378a73024a29a251ccac3159a39cc52e4a35861e43e422540ab8ec6024e11b87ef132a35544d18d490e0e395438587930f2a36044e18aa314ae0e143bd90190e02107c07e8a20806300c4049404f809e02aa167c04f059d28c60278e9693bb00c44ee4a2d8062013c81147678062013c3b34a2b8062013c66944c9809e00c426441bd8062013c0de4235809e08d21aac03106a928a60188b3e84cb00c40278264944b013c0188f9a944300c40278f7e924f00c4027892684a700c4027825282df013c018816e943b013c8304073809e01ca50dc031009e349250cc04f1b5d28560188cfc942300c47554809809e2022506c04f251d2826018804f1e6d18fe027863e87d3013c1f4445d809e00c422e4a05809e00c467a4a018062013c76149ff8062013c61441fb809e00c40fd414d809e00c40a649fd809e43624fcc04f219d27d60188f1e93e3013c0188eee93db013c84d4511806214424f4c0311a0d27960278a1a93a3013c7c549cd809e2ef24d3c04f18a92686018804f17b925d60188f7292ab00c47944949809e3ce24a0c031009e2682499c031009e291a31ec04f0c7923be018804f18b922de0188a2a84db00c4027826c912700c46a2433380620cca448c031009e2742407c031101d201e0188806901700c440548038062200a446c031009e2c0242dc031009e368a417c04f00622cb2409c031009e204a416c031009e20ba03dc031009e01ea408c04f102120ae0278b6e80b7013c02d481d809e20b23e7c04f16351ece0278cd48e7700c4751470d809e2d22375c04f160d1b7e1f8877c8d5b357428090aa8d2b41fc71346418ab241ba305c1c71961147e1968a9c8a1f0cdc1108cfa88671f241034429962a1cea20dca910f323aea1eec3dd196e2a5a1eecdd9196e2a521d9c06509c90be669882f88287077c087814284e709cc2e243a581c647ec0a140af809e00c445f832d196e3aec20c8df31f42406c28f89d100f602bc0568895122e277c1dc82c51f110cbe8fd85c285f3038c1b042d385f20b4a17ac04f0fb21d541f4429787e2373a14ac17f0a1d0a4e01882a31bfe1b7a0aed03b01d101760278c2d00b9049e00c8fd6813f1ff45b9409787620ee40bd81ac812b390c17c844880bb062486c40378d261a540074035a0a60dac827403398822012018c03712de2c4401980351c2227c401889e900ba2dd404f4037806e0a5202ec03113d200dc5088035006638441c189f116ea27b2018c03714220e1c01b8a110f4600c401a89771846099c4bc8c4312de2c440198e1121be0ddc4f68323041a27c41f8803100660d946088296806f27d402e89fd006600dc04a8a050cf225d43754095812a025c39889e4812f025402e89fd006200cc01b80970d0219e45008a0523c6433423b80c9097e23bc42d812b06fa416a04bc05d13fa00cc01b85b11222322c09389ed012e41a404a4127806e01744fe80351c89025609389e5012a282439083a31d8228142a2809514121c844fc805d13fa412450a862f1055049e02e80951412046c093837d17ea37a43ff85e0824f046c4fc805d13fa02545048721024e27b41cb91f90bc22fd2093c551006200cc06b812b10a2312c7dc405d82ba0df404a8a090e4200d40188127142a320402e89e9140a1bc410686eb171a099a093c127140205741be809514121c8419789ed064a0bd445c8da105261ecc3ff8a0507ba27d2197c39702b9049e0ae8397012a28243908fa9142a05741be89ed05ea22cc34e8091102a03e419e812707650a4e0ae837d012a28243908035006200cc2e685d50f5e27e44f28ced01ae2fcc4f6415d812a2824390803500662fd45fe85d1140a057450080f913e2384445b8c8b0dd5057604a8a090e422ff44fc8bf50ba2281430d85531866279401a8031012e239c4778bb7103a32d42be89ed08ee2eec37a89e9041a0e1413340978dd6281204ac035006e357c4a588bb103a025c0ae8035006200cc14989ed1a1a27a404a8267041a0ddc1968b7f0121)))) (q (q (q (ReplayFast.packedGroup 6 0x12be3958ec521ea05443f08e7d0cae186425747e19cfa1f444eb8ad9155a2b7c56886750a8a1d8c77f87ef0c4218744cb8dc9059618ea3e6caa71dc62aa23d7c7cf14110546762815105a9195e76282d50fca1ca41ec8bc909161bdc106929b04361364074859d019203945e18f5e895f12bc32b90f517863e0409e8e751afe358456a4657a1ea12bc3d1896f1756081c1ee8ef50ec6392a257cec521ea2b645568ad11c4a2b7a0ebc7a1175a0f720a1cf1d095e14c43a0413d981a43d476285cf0286385432f864d0fb6075c09e8619000a487c5478a970cae35820ebc2ad1162139478e84df17ba161a0a1c56521ea1f942cc90d707b2032409e800503ad04f62b2813d0fca411c2cb413d827a385432f82ab0286230c07242a7894a38ca0a1c39f0aca3f740a1848923f61394153800f143e170a09ec64d208a04f216ac6f10dde122c2448bc9203e13943f282d51c2905ce32f8e150c9a43cc0b9893e8557197c70a864d055642aa350ce850d41162601687a115a1133631a8a408873367479942af8ed222320dfcbab18961fd47308d6281670114412885a805b10e40df8b7515061c9c26687fb0ffe02cc7b08ab315962b4c7f889c70b120abc7298a591c1e1e74191838107860f9c1f28d87125e26547df8755005a1ecc41785dd883e3f2a0dfc439099a1fec0598ad30b121ebc0df85dd148506fe0df8589026210e419e82af0f391ebe0df84cd0b1204c421c83970f5e0abc93841bf899a02cc21c87fb0ffe3d845658ad31fe22b343e68397074606fa3e6c439016613343fd8ad30ffe2b2c566874b159e3d847f885890bba0abc0df8e910f5617545018c328f5711bc59d45dd8f9a020462f443988720d5c26687ff1596177433f867d01662a942a280910ff63d8456989c714de1e14132882f1302262c45e8da10d6e1d543ab87b307c605dc4ef47859fd636347ea45dd816613343ff8acb154a02443fd8f610fee3e7c4954589899a1ffc73a8abf0ff602cc7b08ab315962b4c5528d930fee1c845814439812213343fd87ff01662b2c5698a8310c2264c21c8c77157d10e621c8a83012242c426687fb15a61ffc0598f611732261c4548ab31ca6356221cc727216102ce26687ff15961fec56984390e4e1c843d58d930b120c6404880b301fe2a0a18cc5650e42221c74880f709120c640ce8fdd2055162626687fb0f0902ce26687fb08721c841ce8a590e4e3fc40488a6f070a02ca21cc4cd0ff61ffc5658ad31fe2258c21c85cd157e364c2c4839b18fa03a4443809120ea420420c848f1849162621c85cd157e2a0c2ee85890121177626687ff15961fec569869d132631da2c4c4cd0ffe2b2c3fd8ad3087217346c9858917422e022c4c43921621bbc2c48b80887313343fd8ad31e921ee41cb8431087242c45218b811b8603a229fc7cf0a21139e3a58ad2899b139c5668c1514de1e7c4e38aa5099a3afc52c853f072e41a45fd8acb157e39d424c8a0713e2239229fc79f099a3afc29f8a830f3e30542668ebf09ce29bc1bf85dd150630545378a5909ce2b343cf8aa5099a18042eb8abf016a00345b7453f8f3e30545658b5b15a62a0c5378a590716139c56682371b262a942668bf9205620c42a284772039139e3cf8b26899b13345938acc899b2a945688c1514de1bec29f8a59099a0e5c04084e7161e0e1444385dd812239f4059c32d083202ca273ca5914de38c42738abe8a7f0e8c4a787b71c622afc2ee8acb1cea30f46dd8763257513365418aa515a230545378a59099a180455f44cd95a230548588ad1001a2a9452c8c1514de010c541838b1c1e1bec26685d1046e0c9467680fb0b861714337896923362fcc56744cd95a2305456587e11ec23fc456981bf954a2acc5378a8306fe0c9411b86fb14b2383c0df8601008633b41e18abf01f60f9c0068eff0cde1724266848f17e62b3c3b686e11e220db429f893297e73a4459dc4a513dd2c9e5688c150e4237a45f9837d07462cec00280910fc23fc460a872117e637a41be83a3167629645418b2717f22afc73a9075165608b472290df091e355474489951ad52c9e60a872117e637a41be83a316762c9c00681311d212cee541832514b21c84537820318062a94707907516752d6e85887e1983e2b42015c7e100551c467ad833c8da30cd47fd46cf8d9e1b4417e40879bfa122c043424d934a1d14388824c89db2f248c8448388b213b45ad8482988f1fec75f4c29872e2fda609cebb1e4237ca5ffc05b11b52f96599839d8bb60e740ae463b905618ea5a2cb451bf52f767c7869e97b706bc2fa4bd781d216725e9c5651a792f1603390c882bb03bc0ae906a860b0234044830497831f9416f8e14977b122419e4bbb89523b6a1ccc0ef0732089c7fb4ba381f60dea5d0cb8d01d124d62e1912303610e6e49a804b073638825c6c24517a50e6e1138bb507362eec2c98ff6971703c48cf4b89936203a25c2c1cb0a992e0e6988b60890713b42414b7382da36625b8c75b0e860ae629c82b896af08441f28df692332b8c1c18a88826b04ec09a859a8de70ab422342b98ebe2b8a08fc5671d22047c58b8b4f055a432a08fc4890032047c212816b01121bcc19a86ef19b2246208fc16b0112159c02f8b572196330c08f8b710b3a3a4426b84e300d20ae40cd8f8e96e3159c5b74b578ace) (ReplayFast.packedGroup 6 0x242439088af0d51050e3128c750e962b5c3ec83d90aa62a9c2bb8357072e29c40fb8a5b04d202043908f3d088a11dc613908124e6123c064814283ef0e5c3128c750e962b5c3ec83d903ee17542db8ad50e423cf463e844505f2309c24388ea83ef2a9c3dc8bf503ee16dc56a41f78aee0004016855315aa263c77a8c75139607dc4828989132e40dc780857d0fb21fc43ab818508320bd41f483290dca21ca0fbc577000200b44c7855315aa3bd43938c75168607dc2bf88ff1c0e1d2c5d5898715ae1fc43ec841307b2106411a80910baa370c8d88b0f0e16123c50141f795aa1c9c5388ef516863dbc3ab8577000200b44c7855303ee1a0c3428c751396145c4c987f105ea15f470389870eaa1f640c287cf083e223217ac72714e231d44e5847b08fe1f84542810d130e1f640c282f48a2f154c5db8c0512263c042be87d90e9611ec0c2881d0f66202c478851683ef1c9c538802d18ea272c2bb87d10fde26544c98e071a92043402990371e0215f40fb8a850eae27c22dbcaa7024a2b02134caa70aee000401685530c4a2b5452d89cb1dea08d4703857f168e0d5c1348a70846b296c56a812515823bd42a987c10c4a272c2f48987132a40e43a58755103e1fc43ab83d915ae104c2db857f11fe24144848b6b184622bc20c80911b862c3c62f879d150a0c8c43b83e7046a0b3c44b423595aa296c4e580431cfe42e411a870a8b6f1f0431280d701aa0bd620c82f48a9b09a44ca44379ede1d5c4934319a5821d2c555831915b90eee3e8874b2266297c555831984d229d2188d09f00c62fc2182c5750d1e1a44303801086033ef400642f793463602119ccf304071c845f1416982ce0f42095c76b04661dea089c8b70d6901ae1828e5a801b00340958ae1193204ac570800d022601ac6798a7902d22af439880aa82d304ac7a08aaf15c233cc53c800d194e044c0358ac9232a1b24488412b801a2b24557872105ee29e4095820323f23b0455e8a8d165639fc531832502d104ae0068ac9155e2b6c17b8a790e42044c7f8802d056e04ac4b18a631b62041448887b119161d6c7db915885ef1c840898ff1005a00345648aaf19e62b6c15b812b12c60e6c5318a8d1b620e0408289150f6222ec3ad8e2b21bd0ade497892b13462eac6528dc71d65044e08981bf05ee2b8415b896314c6012c0068a330ace2b24082830107360e847748a8d115a2a7c40a811f067a27ec49d430185ee2b8408981bf056e258c5318adb0ace00345648a79070a0c044438c7d0122477c840832d14150c0615b86ef242a12242db42f7822606fc0068c98856f00343908c9915c106fe9268202822700345648aaf157a000407c8721022633cc3ff91f91d8229e43da8a8d1656298c1be8d9f02d308b40828dd48227000439080f9214e2af40068ac915b6044c5468c7d23be42142478da682272abc00680011e4a28cc56d80f90122429c92f8abd01fe3d242f0811b01220c9c557800d1592062c39089db23be31dc84281bf132a265c39d848f1256268c31686310e363a2435a867b045a1d6c45b8a3106220a4417b400d955e044c006830102d20c6407c91df01221c84729804b22d2429c55e879f06ae0e844a38ee9056e0eec4ca8b710fe10eee5318a8d070222a46aa904b20aa399a18ccaaf02260034180872102d2394c5318adb157a00b4095892f06ae381c65a8a8c86032b6c8538ae100023d848508efe82d31c8435c8aaf14f200347928a63008605a46458b65098505a6089800d155e24c44cb812b01f202443cf8cb7242a40b415c412b95b63d8485087f6801b00343908c02801b17447a485d11f0a063c5318aaf14f2010c7a08113157a429c546800d0716035c18080fb025621445d58169091e303c6f1416982262af40c78a63151a035c53c838b155e010c18080fb025605a442b4301822617440c7800d1e82429c2e185c50cde123c1dd816994f22b847a086c8828737c42c041138b9a050c7c68203031e1ffc8158721086e20c42a681131e65050e55785cd1e9215940a18bfd12c60e5c3ce816912ca0cf424480b482d32ff41be8a790aca17340489093147616f4247915911ca2eac5888c1282871c842b285cd02d20c0418c8489091601840a18a0286331c840b483010b9a3d242b289a91d0e4582180c5cd1e92354a0b4c5650f3a1c8456d85cd1e92221c19e8489016a0e8c180816900524282180c5650f3a0cf424487210b9a20ec18c424b8602092a4f8c47b0fc1275659586ef09120c14766498b88d61bba19bc3371a99261660a800490b31c8444382608ad72164023c66f1cea011c2b38ea10ad6261494d879d0122136c69890a90009011e73a80f916da011a200cd310802247c4ea844c929f1d5c49fc7550f9d24ce3ab87ce918720bc3ab87b290c338b43ec48598e9649d23f0c0d101b229223e6c80f1f2515ae07c85670ad61e72257c2530f4d05462c6815086730e5458441519d8a43d40a883f710b212bc7f78ad9155a2b7c568867506723bfa257c15107ee216487a87a112de2eac25786611c2a197c15687cd1dea31a43f884130e8620d4223927b19791f3676290f502a20fdc42c87a1095e186470a82ad12ee37243e68aa5159a15143b1878b061e2f0416a82250e511f3669d87cc895f435c0a8cec521ea1cac0a887e1095e2a147bb8dd91505)) (q (ReplayFast.packedGroup 6 0xa862bb882f111a20b43d98343109e3f3c74e84f91bce042a118c96f17562c441928fa1017e25c46028f1512ee2d0c0388bb70aee2d5c11b8dfb08762234447834305423a74118826c8b7b00b43d28ad08b033ef456940db8b024a8c06d45b98f4a25bc3de8c351f9e2902105c33b041516de028800c8a9b047c5a7833d02da0f5c74282b3001d0a4e62082f70525145e2a690130916122487c833d20ee0f3c1e88b7312d6059428b454da026122c24490f9067a41dc1e88b7302ca086c28bc94d00d1131e698899e896f2ef457a445b8eae2682201c48916e50cce3de892f130e26546ff86af0fb20ccc27a89fc86a72b9c69a8a6286870d0c3148625137e1f3a1a1c9c7156618dc3e743059f8220720f8c02d15a22acc06b8bb7071e313c2bf81f10fae0d4a0f8c02d15a22acc06b8bb70afe271c1c78c4f0806160418280d7176e15fc31c8637071e313c3ab881d11b221e43e7886b0f660d0c1a6899b03e2200a1a1c80512f2310c06b838f189e2edc2bf84030c7218dc6c585810686245c0f98481042632bc21bcfc31889100e3c887d5069904be6278ab301ae00b4568838f0f2e0d3c106910907ca2be42ab85550f262edc4e387a10eaa25dc4bc8403144a1f3c40e8b43188611dc537880b03da1be43918acd0e121c1c25b812f0ecd100e627802d15a22acc06b85810b0a1f5c884440187223d2a1ddc97100e207ec541431994b22a541c485c108320cb480c8a2c86230c945a5430980f6228a182c32508b50bf626386230be50bde4bc8da112de2eac7e34269976e1e4c8db857d0afe116c23f87e10dd21b9456e420392de2c445d589711df608bc057408f95da3a42028c20300a215dc1cb911f0ffe3e3460a8de9000228f40168e310c4a023c4c38e071346352427782690d023602134cac31546295c3b18436811f15dc101839700a21ffc6f48001005a1f4460a911f1f1a28f4853903904d22b0c55189c314ae1d8c2a687f108261064047809084d315dc10180511f1a0e5c3ff8de9000238c4016911f0d020bdc134415f8ffe000460c80f91f0a447c1cb815f06120bf40f286c1080249cc8eb908682bf100c88684050bfa136c0af879d060a345c04491d3197d0c261b3835f062234c2137c0a506e9080e0288cf300a208cc1018051031e1a941748309005a1f442bb90a721260b7429c83bb0d0a1a0c18c8987132a40e47528d9505a20f9c20f875504dd0c6602886a504060ba43e88577214e0c24016818f21260b7429c86250aa6381c2778ea5064a0c621ddc6250aa627644ca8e0709de0eea16ece910f564162134c6250aa61f442bb90a7123626541344203861216dc10182dd0a2d16de679805085bb0c2410182dc8a2f1f442bb8051214e29b43ff815b15020dfc561857711022c1216ec04d005a18943e8857700a2429c2db85b90ec60b743d8851701f6328a2dcc0510aee1f444208a728b6f29f40928a868a2f295c529812514b90c260288577000208ce3908c03046509461278251061236721accc5f056a0d641fc44ef804a00842c1445981ea247217acbff09010a5e3fb912a84d726646d087f71546277453e413194fa035c52940518aee09ac01680011e7a15dc028826b005a050c29c80f9012218bc098925d1e262602098c051052e15ac337857704d600b40a1853900021c843e88ae901f20244853902f18fa04c4840848d12e612ac2748613250a003c1708cb70cfe19f4417862f132a264c7038c05183a1f64513875105a216e214bc57700a209ac01681430a72000439080f9012218bc14b9121057626541ec83df1c0e3a948178bbf0dde0e5c87883608287050c00042978c5e3aec8d78c6a84d70144317826b132630143e88577214e19d42a989130be613bc3ec82d10bea05ec4cc8da1052e009422c805b11b61fdc240429784d6265470380510aa64682135c0510cea154c3e88577214e18bc13582f5206e15f406484770fde1d6c13182070dde1bdc3a1872712d60e5c14b42f580a209ac2a9862f19a10b1e053817902ad09ae33a85530fa215dc853862f11fe381c46889870fb209a616885f502f617cc27784c50fe61fbc15181af0eb61cbc28c87410b7100f6000902d000203e4392803d0f3a34c49148b4e846b30ec4464205a1321c5438d833b040a1d6c3bb8ce1216a1df20fbc56b1d75023e58683f1066a03d49394051a3662a9c63a8577011e2b042b5908900a236ec0168ad5028703e466b408f811e17541d1857717ea0004028802c811f15dc3e8804b011e2a14028802d028642248d980f900020e5c8168deb0e4a3ba46988c012455050e2bb8051005a03e40488001011e2a141cb872117ea1784163835718d640b465d408f8682296c63a857700a200b407c809123aa1a7445989930702170420c90191faa28b2028c6250aa62a9c2bb808f072e050c4c38e07110a38040288a5b04d22fd439090370afa02042f080c908ee0d5c37a908114e22efc1068385091e010c939826b09820f641f8878719820242028c08f0286261c55380510e4e1c845388ad5021a16da047c1f70aa617a463a80510e4e1c8456a85b7000a17541748091011e3a443d58a0280a318942a98aa718ea272c35c8ac10ad616dc0c58ad518d63acc82782a30eb63a242478f2f00a22434446891317b507de54286250aa6296c1348b470afe) (ReplayFast.packedGroup 6 0x1b5c07b8175035a019c0d8c4fd102e357407441ad9ea2139205cc0b9156504be6df82ec817300b456880b10eb63ef47f8858912de2eac3f78ad318e225dc64589c70eae1d5431c87cf0fae0d0c0da8a83064a107c7e48511134e15ec25c8aa4806700b456881b5150602c41a1874b159e1d6c13c827b0eaa1d5c35289c714b200cc05c83d921f204bc0d68ab3100a17b44b8879703e106b62bb848b0c7a1bdc1068b7720b904be1a1802d18162b42019ca59016206d454186190d8e00cc0978dc320fe03a415688b107a614b470e8d5681e706d454180b11f7a3fc456983430e962b3c3ad827904f61d543ab80f30c3206b452c8033025e41fc32c8655055a22c41e984e50a5a38740b88b290dee02240f091290a3904be52c8343005a2b444e38ab31c1e20146a789710aaa04bc5db8c050b0a3c5417a40338c3200b456881b515060f643ec8033130d06b60798619005a2b440da80b11f7a3fc456983430e962b3c3ad827904f6079c0d683d9181506b6227844d05fe0e7c7fa9129116214b470e86f681e706d40588fbd1fe22b4c1a1874b159e1d6c13c827b036202e40f386db089e1134293839f01e6019c7fa40b9805a2b440da8a8301620d0c3a58acf0eb609e413d87550eae271c52c80b91566383c4028971176e301462781f1035a3c542aa910900b61f5c46d84810b0902e60168ad1036a2a0c5bb80b884f700b45688413084a2ec43bb8acc8173370c07480b904f61224272833d055a19c213dc6f70b3a08340648d89069e0c8c1e840b981d20194245859d21a2362405c83d0836306d4058875b1f7a2b4c3a58acf04f22a0c87c83f50b1225c44bb896f1b922eac6388413154a09ec29b852709fa140c3c58d5d0e8e4a6418783c5001e078436c8451039e04ec0d88a5917ae06b213dcfbd15a606d4058875b04f243e42c48971154a00b45688a831fe20f6460287d90eaa1d5c1a186a5138e1b6c0f38a59035a15dc245863d0dee083446b427995062a5411ac0711c3d073618581cd0a66003a0bcc3251f410586016838315a102c62c081b51506271c3e88a431fe216244b883bb180a313c54a8d9d02c21d5c058416186860f9c78a8ab301d212dc3ce40b194861f440bc80b1036a2a0c4e38ff10b1225c44b783bb180a2eac5888a951b3a1d043a182b3046a0a843ec83d900da0f4419e898b09be2bec00786f703c2063413d8279089101b615982ad00da003c26a8f0f02c10a864e387550f9e313c3e88ff10d4a18643eb863d1b7e06d4541888d0a161da400782ed11da2c742e98a58846b00b405f8ad0835b04bc0f841799f7a2b4c521926b0e8102c60168ad1036a2a0c1c180b102f22b4c20981b5138e16f44b783bb17562a54638842520da14843a040b1816205e47f881ad0b7902c60168ad102f22b4c7f88413036a2a0c35289c7086210d45d885bd12e225bc1dd8c4f17562c4454a875718e2409c3f98b8720da1dac192901b19be0dcc42d8a2d01f608b45cb89e10b4a245c0fc88650482115412a80b1014203242dc834f1566083410580e4835b00b45688ad3082606d454186a512de2eac5888c710fe62e1c3b5866f064a406c66f8a2d13c2079c36d82a10dba1764335417982f200b45688fe50ffa104c1fb8bc9085639f432d86db0cde30da0bcc413005a2b440da8a8306f20c942128a951cfa3f941ec8fc90f4625c44b788bf17562c444ef901b1faa2e1c66f8179046a06b2212c4230dfd0de63fe854922850c663aa8a4085430c940168ad1138e36fc3f9866f0db641fc3d28ab312e225bc5db8c0516221d5c78a8cdf20360a820dac58106861f440168ad11fe212bc56687a312de2eac5888319152a290c35c8413084610943f9800f0d9238640da83788d931a942c087d11fe20c6435c84130d922acc0168ad106861e8c4b78bab1b7e25c46028bb7138e28b42a887330eae16e21bccabf1de60de2364c02d15a216041a184af159a1e8c4b78bab0fa23fc418c86b908261fcc3378a950846109400786a5234a29643648e1918fe2afa364c02d15a20d0c3d1896f17562e1c6df8c4b1622271c516885b167a041401889c515490c660168ad10b020d0c3d1896f16222eac4b88c050fa23fc435289c7075210641968df306322e1c80d80fb072a079c64f85d515651b0606480b08d732a542c08a4307e2370c19a802d15a20d0c3d1896f175636fc4b88c05176e1f447f889c70d722cd470c882f0eae1d543d9899f0e662aca35cc3f10b022afc5218dc318bd1aa64ca8c410b7912be0168ad10b021f447f8834317621d8c78281b70f4625bc5d5897716861a944e38dbf1e6a2a545ba8a6f095e08dc21d845c83b70ed40ed4319952a2c445d5802d15a20c641968fa08ba31e944bc8c43216e33a21a1c02d15a20d0c1c38a6f0ba2459456645d18ba2181e0168ad10f422a54603896e8bab3f544178a188ba30d0c5ba802d15a20e1c5374343805a2b441c18a8284db06141f442318dca202a0cbcacd12e2313c1928197005a2b444b78bab0fa23fc458883251f4202fc4b88c051e2a2edc2bb89c70ba208f4118888d06863a741364231938e00b456887d11fe208c44b78bab16220c947d08971180a3c544bb8dc90ee6144c3aa88090f1517464e3802d15a21f447f8896f17562c441928fa1017e25c46028f1512ee2d0c5db90df0876))) (q (q (ReplayFast.packedGroup 6 0x6a429e86ea832f2acc0198acb005a2b443d0896f162225c45db86fb138e19bc33f867d0fca3a4430c84550f562cdc2e480fb0706065a13dcabf05562acc0198acb005a2b443d08977168625bc6258763093612744e389c104f61e3438687068557002c56986fb02a20aaa161c7070e161b8c24f42ab805a2b440b08a830016181c8068acf0dc21d8c1d480331596271c192838318561e8c6d48bb112e225dc33f867d083e313c5a1807b1caa21ec3a6874f042601ca13dc033005a09ec56842958e9a1eca13dce751afd065e37590de8017002c3e88ff0801700b456880331596058454183430f4625c45db8c0500162acc3e88f61032e42fc4bc8da112ee2d0c4e387550eae1f3c3d9827b052a0a8672a8954852b2edc48b857f0dca1b8c3f0427b8eca28220cbc791068a1f62005c16115060c940b08a83005a2b441a180330f4625c460289791b42065c12a827b052a313c56589c705421d5c1558fc918160d2c30c8633059e20743d98afd108e21e400542ab82c22a0c0168ad1068600cc3d18971180a1d5c4bc8da1052a1d9456589c70eaa1f5c3d742a182c22a0c0168ad106861e8c4b88c0512f2368413d82950eca00b4568834300661e8c4bc8da11596271c3aa87570fa61eba14ac02d00660d0c5688acb1c7a18d41f38783054109ee0cb8255005a2b440b08a83068600cc3d189791b4225bc5888977168637244b88c05159609ec3aa8757052a38f431a83e70f120a863c88d431f910a561a189c710120b941738d8e84f700cc56590351549065e537802d15a2058454183430f4625bc5888977168625c462789c7064a37ec11b8b5706ee2b3c0cb87631caa30ac3c686e301421d5440e880b014602942448e0483af06146a741b5883e33ba0b0c1d715a600b45688343068200cc4e381b515663d847f881610eaa302c54a89fd066a1e740c2854f1a9d06d60da8acf032e03a40eb8ad31fe205844438a9484f301b43a041d783ae459420381d7005a2b4453783870f5225bc5888bab0df600cc3f2850f0c32103413c8b21161e0cd47288c93152909e6559802d15a21ea44bc8da112de312c4b88bb700662b2c55f8e311cea34dc8088d151ac20a5435841d7880e00b456889c7159a1d8c0eb8a6f070e08dc3d4897112ee25bc5db8b4316220b243f28b9b1caa1c2c20f8619081a1e343c984630e022acc6bf857f13ca029440341d7959a1d8c019802d15a22dd40eb41b5805a2b4401981b5157e2b2c13c8a95191e31da13cc02d15a200cc0da8abf15962dd45378ed31a5506d627384070b1225bc5d590271e12104c54a833518621e745908565218e0b6c07a41b1832e2b3c0168ad10066162c5658dab0b1105ce3308172832f06c42098279032e2b4c2c4896f175613c463841978362104c0cb8acd006600b4568858912de2eac5888c4b036a09ec2a7858b1b8a1c0c2d5427b84f206d40d8802d15a20a8415587e515060ef47314279952a1f2413c8ad304f60a86155822118da43ba13dc7c904f22b4c0cb82ab075200b45688657150509e60168ad106862f2c1a1802d15a2065c56680331596271c60287a312de2eac2f590e70eea20bc4e8420980e24a5a0f8cdc31cb2071c0c8801483c314cc93d869e832f0064019802d15a206c420981e115a63fc41a187a512de2eac3f98dc51d22065a0f0c1b1082600b45688033159600640da87a512de2eac5888c4b04123a4454a81e103e108262a7858b1b8a16ac63387f5091e1e4464341b5805a082456841b1805a2b440d88ad3036a08261c48387070629645378a83080e086419c41b583622b4c01681b5152a2b440f087a512de07c60168ad100662b2c5d58c770b1608243ce41e1805a0dbc56841b586760ad47ff41b1805a2b440198acb138e0d0c3de87a502c225c44b78a95180a2eac6ce8dc30dfa2d4c3ad83d90cfa1fc43ec841f0eaa1d5c2664197952a05861968419068600b456880331596271c65c88330f4a19f44b78bab16223e84132412fa2ce16fa079c045100e208a058c5cb102d00ce058875b006619bc07987fd1fe20d0c35487ee81e700b456880b1006619bc3ad81b5150603cc3f78995188205843d240f39cfa423c7f840b98aba245a019c0b10eb600b456881b51506271c7de8ad31fe20d0c3ab8755017203cc3e780331b9903ce1f38c0a806706d4058875b1f7a2b4c3a58acf04f200b45688ff1068609ec07980330eae1d5405c812f21f2065c5668777083e1de400781a3111a370c3d18f0512de0b0c5d585d30361065e1a1802d15a202c43ad81b51506271c5d887a31e0a302c0db897712de0f9c6e48b4317561f3c3d9889d083e1444417878b087608dc09f412f81723ef45698ff101e600cc0f381b5150602c41a1874b159e1d6c13c827b0eaa1d5c4e381ad156616244b8896f180a2eac78a87d918e21f3c1ec8dc3025e07842809299032e06c63ad8777001e107c0d8412f92de2eac058875b0ba604ba0f0c1b5150602c47de8ff115a60d0c3a58acf0eb609e413d80b901e600cc0f381ad156616244b88c050fb20f646e189c70eae1d5478a87cf12de2eac4bb8dc90dae14dc29384fd2532003c3c5909d03630bb45878d40835b019c03285d920fe06c436b40b99f7a2b4c7f880f30066079c0da80b10eb61d2c56782790eaa1d5c35289c70c3202e42bb85d90c7a) (ReplayFast.packedGroup 6 0x11c029830100a200e43909065018a300c72d403980a60c040288047156e030401c888706b2153c1808051026a291201cc04700a60c0402886a501f204d401c82e905b904d63ff815a8183014c1808051008e0312029c0c10ec6307c0068051008e03140608b4d14d626fc07c800b0f821e643f78995132635243858b9b0f26014a060cc1f001a014402380c501f23d8455b87990e420814060875b0eee0aec21283d91b863cf423491f5161e3a42060c7211a261b0c1258f1d0e91026e125915b07a5011e76280c1038a026c0748e590ace052c0d8854f026a0dbc0068d5d008e1f043ad84c51dc217ea060c1c5013603a472c85671b86064400a81bb065607c42eb87ff0db1026e748809b038a27dc1e6874708d6030483d8cfe8183026c4fb83cd0e8e11ac262805f03c20cd40a580c10556002c09a836f0eb6186473a87c71dc217da060c09b13ee0f343a3846b066a175c2cd873121a1026e0e28e9113ee017c04d80c105d6166c2ce81950bae066a0cac1950b690bae24282eb00d1066e0f089f7066a163c5e28b328183017c0e28e9103c2026c4fb833521a2176c398819b01820f4c3a38b6708d6165a0f0c343162d066e2da907d032b1f6c7268e1481830ab403484851665026e0e2836f1d22017c09a809b03360674076819507a6153406082b30e7e12240f042a78a66149c36b41e1838a0dbc74889f7026a1c444d485310bae0de4007409b838a0dbc748809b08d61cfc83d859c813704d40e2836f1d22023c2ed80c10bae017c3a3834313ee4a6434d809b0912167206ec0dd0f61026e2c781990e22073c298809a826b159409a8e910aca173424489a8826b1594748856500be04d403482f505fe0dbc4fb848509b20cd484a8711054e4a6482f90d120fe12a4007810f03c22d7217fc0b713ee136483c41358aca017c2e681c5055a04d42cb8df905fe0bae19e846b116104d60e285650b9a09cc1ff82ad00ce0ecc175833d11622c5c13a846f0cd217142df9059026a1aec3db43b3838a15942e68e9b04e70ab41e783d3067a22c458b846f04e50dbe6ce80e90e860ab421c833d06de17343a08afb09b226a403443798d36073a1b7c74308720f3419e8335038a36741a182b3055a03a41b7869b06f2176c06083b321a206540e78e35001d0ece21c81c51b3a03a43a182ad06860cf41b783790bb6030434d83cd05660ecc2ce874109b2137c034929101350ece21c8afb06790de67628afb0b2e26e4280874086df175c83f8afb0b2d03763e085d7020a037452743458ab2234c2d6434385660ab408f910b2196003c2958e85167e0f3467542ff93ee02dc1eb41c585fe0f2479982ff079227dc1e5805f0ace0ecc0e242ff85da0bfc15a90ab1aba36746878b1909fe3cf43c0432b856a1ab2185c68115010bfe0748e91084a27dc26f83c70e8d0bd62e6913885db159c21284e10c2e07344c142e78cea15643e38eb3133223f42f985f51b42265442a87b1241e1ac435781771d4e13ac42e87b285932b5c56a8ac10dc22c92155c597095a1672137c091153902e64e6832b017102a6054826e815f2e1c19680af000e22420d8c1b101d1070e3f283d922e905863f28743055a3852019c7010b5d00b6195880a8017002c56987550066070c565867f00162b4c0b08a83005a2b441a187a512e230147f8875712de2eac86a8e3d138e09ee3e78dbf1119070e005802d00662b441a187a51fe22b2c4bc8da112de2eac0e1904316fa2a920e1c02d0066002c5698ad11fe205845418acb138e16244b8896f180a2eac71e87570546435444687cf154a18cc6b0400b82c22a0c0168ad10706002c65c8a9507ee002c0168ad100662b2c3f28dad1549065e169844880170d0c005403ba0e2025a005c0330cde39d40cb8dc5005a2b440b08a830f4a25bc5d58971189e1f444e3832500160ea401d879d159e0cf43a6848915e601ca005c00b159a00b45688161006642c41ee872305aa41b20cbc0331cea065c567900d156600b4568816115061e944b78b11175625c46278bb700662b2c33e867f138e0c947d0888d10b621340e187930dd21b9c8cc8941100e03447cc82cd0699070e479816115060c94559887d189e00cc565867d0cfe19e433789c7207e245c2a7855512ea070c08d810b06ea437c3f68f0c83872acc0b08a83006600b452c8c1710ee03ec0f690de832f00cc73a81611506002c566802d15a219bc3d2896f16222eac019803b152a007465b8efb0eb633da01dc3f700162b340168ad102c22a0c0198325070600ec0e184ab0952065a0e1cdc3161e0e0c2df85c901f61e944b78b1121be08b438f84290386043c1e982ad21ae38542f341979b860cf41e883cf02ce0acc758403b882610946328b14801700b45688161150600cc56589c700162b4c30383f705562acc13d85a1032e104c212850b064a0e0c3d2897112de2edc5d58b1119be0dcc11f803b0cfe27e442d884d0fca186459b8cc9021500ee209803a832f00b4568803315960aac55981611506271c3d0897712de2d0c5d58197159e1b843ae91b9201a3464873867f064a27e4800419785562acc0168ad10f4225bc5d589771686002c569827b0c0e0fdc0b08a831b862c3c3b181971afe00ec3c6870700662b2c0168ad10f4225e46d08971176e271c3f28e910c32115435886af166e)) (q (ReplayFast.packedGroup 6 0x268c0388a81149e30bc71b402b80521c8460a8bf913a900a60158027005202d40309031007102d6081802a80c300ac7d4800d023215ac03080b515023c8c54340b59f520034060802701221a744c9820680c300ac7d4800d0182009c0488ef5150a01843f7402980560004014810301ba02d2081c1bf000102d601580291f5200340138091150a15ac34e899304c500a60158fa9001a030401380910d4a040c01489d9238e018634e8992805300ac00085cd007200a403083a3016900e60158001004e00e2081c02b1f5200343528001004e19bc2b582610073258c6bd90928057002c0818675023e040c352813514fe06e455b800b023206ec0e2800d2462320401586cb0a722954535804300720db20f0c02724a100e6535838b1572046429c802701220c9c55b89bf018234145a68b9b168a158401c894b082a288414d820f03f9071653f8027012201c449686a5042906ee3528027012246dc015800d1ec21b2c71f41b9804e02441938ab7001604647188ab11d26332c486828700e22ae4006802b8ff600aa09ac1350206002c08c80c1004e024420c8ec5001a14145408a87160e314209ac02702061a9400585cd01223d24762800d0a0a382a081c11f020604d455a80dd81ba009c048900f12c503760138091083217348ea8a8514b602d41c0883101f60dd406e88b2826b047c09a87ff004e063e60a9250826b1ffc013809117f63afc1d08dbc8207002c081802701221fec3ff800d150a2b54560807113262582081c11f0016009c048818f02062a0453f8a87160e04d434085d7149e3d2420c8bed12b5040e180811f0016009c0488071121a06e42ac868102062adc75f8d808207002c08f81b9004e02441808071121a040c08c41b9804e0244180807111662ac475f85d714ae1edc20c838107422da20c7c11f001604640138091156a2a1456a8ac11d8a1564006856b00e22434665411f80a200343fd8301004e26140484119804e024408c8aa100a20034180811f19020012090c5df0009047e08c8aa100a203e208cc119154615942e689bb0182047c5538121072e00fc5fe800d031e2aa43b18f4914d206543f78995132635247b787550336002c0d8c61f12263014060802701221d5c513881d07f627d42fa83ad11f228020cdc5cd0aca0e5c49280f11d0e00a20cac66f0cea2164005418f82322a8c614812082b319f41324121823e04645518a7d02422ff401380910e4e0072090c027012229f409087fb001a01c44c988b302322a8c1be8c128243009c0488a7d023e04645518bfb0742007208fc119154615942e680c1004e02441808f8d0e62367c53e8a5308320e043e14119804e024408c8aa706021ffc39890690bae1edc5298d9f14fa10641be80711a45046633c80c1004e024408c8c47001a10643f9899300e20e7453e4119804e024419686790182294c4dd81050232002c7d4800d08321fcc6128995132635544d18c05117e38442d6855d0ab62744513885d11ba285411e81f509420ee403b81588233009c048928b209903e676f800c81bb01c4762800c8183009c3e4809081572804035409393460cca035c5150c3a17da029c5bf170a1712025c071116500e619681d50202105c0a983771aaa06e2017c37f064a437c80c8311045e2cb2013c0530126307c006856b009601ac01c802f0a7227644ca8d490eb248740498c1f001a00e4017805300d615ac4ec8993180a009c71e80c1132a0d043ab80dd0c3218cc055861f0016145c06480f9233a0e8c2ed802881f3268c6aa88a910aa0c9408d810507023e9c71b8d8106ee0d3c40e84610aba07b440540ab81ba186460f800d01821094055800b0ace481474240dd8126307c0068039005e014c035856b13b226646d082968157024c60f800d007200bc029806b0ad627644cc8da10e96187c68f8aaa8097024c025893d018a217c2db404b8126009c1a0805300723d242ed804b183e0e8406e8567023e1c9c4a3805f2196100c8659013032a24da049c30100a21ffc04980c50742259a049c121004e0d0401c80f90bae024c6318caa812701ac02980ab1d5e048401c802f0a72024a055c00b0602014c01c80ab0ab243ea055c00b00d60c0401381210fa20c940298039005e14e451e80ab17d61a043708ac481f30c04028806b004e0c940298039005e03e408c4121804e0c04028806b064a014c01c802f0e6203e406281199c623412013c02706020144029806b007204d408c8a8115122a1c53f85d71e92299411b919b0cde1a040058cab1b122f4208cc30100a201ac029906901f203147188a45156d011e4d191c2804f00e4029806b008e009c8e3404782422dfc1138046818301440604047801a014408c80470ace221a08cc039005e014c035800d0ad627644cc8da100a214e410a8119012728f40498a3882b708046b3412180a601ac01c91c680a7014c02385650b9a066c00c848901ee26a4090818f0362307c0ad41b180ce2f920adc06b007219a41d18028824317340cd85650912166c4d4888721a101ae090815b0e423cf4244806b03370cf42d341959b121a820c8cd911581037601c800d0ad614e400590fb007200bc06e412182b606442b281208323056c3928ba102431c94090815b808e014e0288052818300e46b44053983e0032023c0391572307c3a5800c8073) (ReplayFast.packedGroup 6 0x14610c928c808f47ec2e4403f88da1bda01ec0011add005e8d380171fe100e619e8168805709e43a14029845a082a00bd1db002e00ac0b682b50e86005c8ed802b02da0cf40b581650052357430691831f6201a4007829d1bc100ae00b8029169d005e00b87bd0071005e8ed833d007a005c48e857516821ef401540178f7a00f48ed90f909b62d6400b403da3b60cf401e84e10e7e10941eb403da3b600f430b8d5d0ae900f68ed833d116214cc4a88575167e18642fe90cb039a0f5c1598c011eba031c3de803c805318143a091db007e05b4302816b0c12476c01f816d0c0a05942988028807f18146ae91da805700ac8ed803f02da18145ac403fa3b6367400b402ba3b600ac01cc019002d00ae0b581650ae6138c458929900d21344007402992da141c4588068802f476c00b802b007200a2015c57512a6185421284db09c60cf48d4402980022af42ba91db15ce1864014802b084a138430b866f0d1e283a015c00123b60cf407d857515ce2c341eb91a9151a0acc28086170cde30045648383003d00a6271891f007e072c3044017a3b600ac01c8017005100e686582ed0c961bca00bc001019218648ed878f15ce2af400b8d4f184210945868038805315d48ed80290056186455e91db09c6247c0239299180201445644047a3b600fc212891f008e0f5c1598c0080a300045738335067a2a3448f83830cde2cc45e6848f1929011e000802b0aea2b2455e91db15ce031c271891f0cde00fc21283d1161a09d423a848f00722cc201fca4b123d005e8ed819d007a247c00b8b0d084a07343478d82807b000455e8ae7159203246858bb712e21e3c6a7803901c60d4a01cc00115ce0e0c546402b8aea476c30a84db09c60cf487c8b4080530cf4063402781921f942ca8b8e801b000468a8ac6800300a4000800d07361c8463e909901d245bc006800109123cf2006c00d004e002a006c039007e2b0c2ac8029000241a456a81190a8a011c2bb80c1073a0e6c01e8a5d14e60034021861f1a3e24bc4968e0112263d0c7f185f30e96120a013c039007e2b0c014800120d22b5401380910ff229741cd802b14e500fe014800100a2066c01c8051005200048348ad50b9a00fc00680470232009c005861f0fee499c4954051805230a40004047800200a41cb80270cde0144023856517fa441433a800b1ca20982028c001005241a401c805115a9011e014800120d2011a028c029000241a41cb8bf7008f00f42b5800c807300a400090690232009c048803900a200f4006804715d601842b58195021a265479a40618002046401c86fb00a200a4030819b001600f4834800d01821d8c3f7899501ba0432030c119007200f4014800120d2011c030800c808f00a400090690b421bec01e800d0ad6030401380b5023200f40068029000241a42d0804680a300a40009069010a00341cb8bfd0ad61bec060802700a202d64ca820680a3046405a8029000241a4042800d072e2ff4023c56b008e014205ac029000241a4042800d072e2ff42b580390232018602880430182009c04889c315821d8c2a287ef0f0a26544cc8e011b42429422d405180a200a40009069072e046452d803d001a01847918fab0f71018608c80390df600a4000906900a2296c4d58763004e02440068f2314ae2bac0618195001602d42d1405180020e740144039805200048348397004e024401c80511f56314c3dc806115d603e407790e105ea013413e910d067103e6000802907362932061c001033600a2028c03900520004834811900a2002c7d487f9001a3c8c52d4051824a046201cc1190052000483480c314e215144d780390f261bec06080510ec61fbc4f18995132e26646a48dc91b421c1c01e878b0596003417289a081bb187c77f403980721bec014800120d204640608051007a003403080c314e2066c77f861f0015030e1ab802880c30004014839b14d90146014800120d20e5c0288fa90ff62fec73a40518cde00a40009069072e009c006856b0b9a2ff41308be91c9100e608c85a10052000483480c1024a36ec005856b1f520032015c38515fd000601c802b0052009c01e800d00a226fc55a80611d8e0d5c3908a6b00022adc00587990ec6106c05ac99513261d546a48f6f0361018601e800d00a200ac08c86cb156a2ac47918ab700c2002c0a18d68807300e4028800d007b3b7c0144039805203e401581190d96295455a89bf0052009c0488039042a24bc49687570eaa38046028a27103a0d5c46c914714d500e601581190d96295455a89bf0052009c0488001007226544c98997133238046028dc91b42274401e856b1562178435a8bb503aa29ac0218fe31fd620ba01ec7d1005600f401440398fa200ac0148039007b00f46b440398056009c0fb8090805700a4013809106023e3488f8051156229546798a6b248e0cb41ed838506ea22e46aa88fb132a414c005902702be2ae2014c02700520c0401580510ffe063a014c029004e0244090802b004e0244006805114fe01c44c981f7004e0244006802b00a229fc038892d11660c9c55a86cb005200e45ea80c314aa1adc1c08df3023a401201cc02b001a01440f0402b8052009c0488721046600ac6bd8004805700ac3fd800d00521c844b182330071018615b81aa807315ac014802701223aec4ca89931aaa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d4060809302423df414a881d11ba209408f9027132a22a410680c104aa04d443b80450182047c81389950e461f147ab8e0108ee1bec08192230a8a12ec24786bd0a16243c4cc8da1132a380409085450976128c33c873b1a3a18641a183c6811b106c39186f10dde104c0c7808d02b6066c86b907b20cd063e39186ef031e11a44b990d703371064137418f8e461af2055c135024203bc0e28b388003024c03580ab086a000408f80610182066c19d818f07ee1f941d6839d00d208948e282cf06b205363ce86f7079a488c1004001812601ac055843500020184060811f04de063c3e286e1196e264c81f88bf132a22647ab8d55083204d4090874f0e9a08f44ef83b105320a6c4aa880b052a0534318817708cd08f620c87c507b21f941d6839d00d20894167828f077205ec14a885d12aa025c11e8e1088cf19f429e9114886b047c0308435018110b63ee87df073a43ca0cdc0ef038a45ca055c0ab04de050c08f80610dc2000403580c10f8a024c09a82370336104c210841f17d6466c50985530aae15542a8867d1286252c446885b009e313c43e88bb11e6213466e828f03de1b4405a81cb081b437c43b810a8337050c0308237023e415c4ca8d49033502ae0a1811f00c20004233406b831e047c3e2806b07ee1f9430c83a3057202aa1aac9991b420af63fb8102815704d433a840c80d7047c3e2809304de02ac035806105721d3415e81350cea040c2a2857702421f941ec8407179202d424586ef0dee1c8c106814306aa153c2b280ef196e072c155818b1bea04243c2899508321dec409825b1c02236c72343558b3a03243f781cb06a90af613783390fca0f642038bc9016a122c2ce86ef0dee0324391820d03960d54784406b8156024c09a811f0df601ac19c83b70fca199c20384091792102c216843d0916167415e809108d6040c75680ee857b02d419c811f0eda09bc3e2811b1b122d541e282bd0cde393c4ca8d5508dd01ae09a8675023e1db437086fb015609bc3e2809302421f944ec83d90e9e1d3451f806b132511be20c83810ef62cf411680ef061a0d62055c26f023e024c055440d9dfa040a055ce15081a02d405580610836000c0a1441b8e46229a055c135074619d470a82c10c321f1409086e10eda1d3468c8993117e244c43e80ab122e1cdc20c841a88d71594781445f9642071222dc3ad08b510e607a830286670cec3ce42958e9e0a5217cc341038a04d486b8d190c3209aa049c1bb01260c8c19280b518220fc41ca82db1d520be4032818f0fca114421c830281270c9405a8093066610340c7433383760c9419980b481270c9405a81bb01260cce63c818e85cf19d41994093812206ec19280b516ea050c1c283f1065a04d408f86191bb6024c15c874f08be0b9c07790c7161e118e0ce91d688bf0eb41a183cba3ae0cda049c619018204341e5833b064a04d409080ef038a024c696445b873a01a2181cb1f0606056a228c08902b61df221cc171073910d609a86750aa628fa1cdc33b110d0d661cd8359001d0ede3ef87dd073a2f22035c91310fa01ac2f885ef015501ae48988bf076e1cdc14d806a8867173c2e48d8909521b12215c3c72496002a214c739116a420c1e2441b8f2e17c41dc40ab8e7a17cc14d855f0155105e24f88df11c6201c11d8812882b172c2df8e9101ee11bc458907e85d318942a98472814f370c01c40258dd21b9c5db89131a16348417481dd014e0092201c4f50f150ffe3de8a0c8603005c18043fb89521eaa0dec499037900ae6ce802a85d31f2c17443dd93e6229212bc69304ad0f6e2f486a287af17a433240158bd200520b8c5e902e10f2e2f486628017185400543c78c1e002a1e2c611001505b60b6800a82c7058c00543c18bfe002a1dec4dd00150eee325800a8767193c00543ad8ca6002a1d3c605001505960b2800a82d705ac00543a38c9a002a1d0c4d700150e76328800a87371a6400543978d22002a1c8c68f00150e2e346800a86ff192400543798c8e002a1bac64500150dbe321800a86db138400543598d2e002a1abc4e300150d4e26d800a868715d4005433b8ada002a19cc56700150cae3e880171c790c6e00c84a9213105be3e3816e86032ebc0864179870605e2095c41f02550bfe1d4843285fb148c2a542f59df20432176c5650d150bae41e810c85d3154c17e42dd872232b2167c06709d9008601087e0857715bc23842b787263cb2155c7c70f6100960128a10853b15945d0402380460b3a14bc3350dbd095e2b28256850f15a4889427988460c6a036c2b500d905ce19d8172838307040904275a1fe03ba132cf810205098e642812084c339ac06042339c2e09ba10cc81b024108567408142840b184c00542018c2e002a0fec135206a040a0fbc7c90fe507c600b810d1afe2b820f0c38914b900060008fb283ab00041a941cd800224620e5c00108bd07160009192837f00042cf41bb8002147a0dcc001182d013e000804e836300041e0419b80023d120cac0011e9d063e00091bc82d3000490f415f800246d20a1c00114ed04d60008ad8824300044eb411f80022b8a08ec001074d04660008800821b0004573410380022ab207cc0010bc903be0008ac681bb00042f140c38002179a060c001157502d60008a8a81230004530408580021ca2030c00115bd) (ReplayFast.packedGroup 6 0x2eac3aa8f3513f9114e16f830b00d20e0c7bb81a707b23ef43f28a851bb20eb2185c3831eee2a1c185830703990c2e1c18f77034e0f641858fbd0fca2a146ec839c86170e0c7bb8a87034e0f644d98017151a1e844bb896f16862eac72a8f35036a1fbc3f88a7b08260da42108dc30e0e1c2c21d885b0dc6123c40580a3090e136423a8b0f06160d0a16fc1cb07063ddc0d383d9063e089416f8453039a0ab453d8c8f196d114e1c18f77150e0c1e3d0897712de2d0c5d591b906d235ca0d6c0371d71069e0d681cb0706069c3918f76834f069c0d683831366072c09c811b1906326c07480e51ee23ddc3b582d50836005c54686ef224a122c54280690f4205d44b78979175636843aa875716a623ba13fc3a30fc906b60d38139060e17640f387a112de2eac4bb8dc903960e0c1be8cb714f63ef400b8a8d0fde1fc413f866f08261b5c29b918f0f160c3c22481ad21f10c1e3d0896f1756069c1c18a85196e29ec1838a8d07ee1f9487683a2860f0e0c3d0896f1756072c54289771b9225c460282550f7a1f6463887ef0d4e096213fd07f063e186483f8cc1003629ec20983f30891069e3d0838308a6069c3ad8f71254e1d020d3c467070609fc546896f175632dc53d83f708ae2a142298139034e376419d830702ca0eb41e280e10cde34640e643078706072c65b8a7b07ee0df43f28c9b073a01a418f921708360c1c5d944678706115c5428dd902720e0c13f8a8d12de2eac65b8a7b03c6114c2338069073a435a233c8a70395115e1c1827f1f7a2a32229c38304fe2a3413081a70b42036c1bc8fbd15090de60e5838312de2eac2ee89771686372412a90d516a6216c03d88e11146119c5438f770fe22c2c1b482c281b70e0c3c6878f0f921f1c53d83f706f22a142338f770706119c543896f175625dc5a18dc912e22edc0e58139023609542298c730fea19fc3838705047e216c03d884711c2228c585849f0012115c06d44678e46072a229c38303960da43838723150d069e4b78c4b17560e0c13f8a8d04c22a0422987c90f8e29ec1fb8379150a01bc4e081a706d61fd21bcc7fd06f21f9a229c38312de2eac13f8a8d0272072c1be847103ce1ff42338409063e114a238c38315022a1403781a70fdd119e4b78bab12e222fc1c1827f151a1ff432e87e707ee367c53d84191e1232dc1d88e9f039909fe130827f0c72189431b861902720e0c2338a8503ce1ef43e889b30f4225bc5d5918f1b7e1d5c3e7846f04ea174c19d838b0dae0f1c1a98a3688df2eac4918e191119119e3de82610c5e3022231c41f084223ba22fc4950b6110d634984ab162a16fc1228b0e8167239c496899309823eb45a980b281c3059448e81a1068603841ab800a885b3c2486b826e851b12ac146890f115608b45d185c8822703bc33d8112816f159405b80ee87ff326c1a143fd824204941ff837f07220db41fe40998d02156424c809887fb08140b2826e879b0db43a043c98fca0f1c1a98bc8873701a40b283c4871b1c8c2e98a2f22ba0914587832e870301fc1a1831b86da0c261c883c685f343e42ec829b091636d407442bd902e03b434a429b87e60fd440b42998ba62062149c03704ae3ae2145c7fd23160c7c14542598cfe19f43f587ed0f160b2c84e8309027d08f64b78bab0cea187c149421586a60f1a0e0d0d50bd63f5445b41af8ec61e845d390011afe25dc2aa85510aae146c33f8b43082d069e5e1811b04c21e844bc8da1031e25bc6258971176e15443b18db30ed619ec6b18f530aa2216c1c18107108e238465980da831f150c33c87a10a8a0d2462c897712de07046e48c4b192e3d4c0d38a3112ba22da0adc3a321ad04ee1a0838d042904e65e180b50702024205bc33902062e94759409382da0f12046c01909522c3c23a407f86ea0dfc034406b82e202da012c16b072e0f443cd83c4803b249c0484001800200f47de810c8003047c03580c1003a02d4012826f0272000404989b1044211dc01e810d1e1226547fe8e0700fd000608f806b0182000400e80b5004a09bc09c808d057234c420c879b028604d48138995132e26646aa8dc91b4204ec33781c50952172407d81031c2237cc2a282590f1504ee15e81348127024c08f806b0182007405a813908be2c8409a80ef0aa2056c49582bc827304d430c862f21760432012c01d016a0cd40358093023e00f408683fd18f2186409c80250f3a2c8486382db08c5009609a86750182154c3e280ef1a56056c4ca8993125622643fb8024827331e4060813507360e741d680ef00d2231411481051822024200ec08d000201ac060811f0f8a024c09a801d04de00f415c810d0e9e1d3486b818f05f210b43ed83ad073a18641a081430182048419d805f0f3a072c19e831b0952040c2a2819b08ee1bb4911883706b2172410085bf01f6233c09d813907921124187878b12b2381c6aa90c31409066e19e86f71eb60ef41d384250319063e30c814301821f1409a81210aa619d408185450fee24bc49689311256381c4898dc9175646640ee85f30ec21fd40d784c882b71f145d588970e5a1fba00ec01d011b0004391803d0dde11dc20d810d00d6030408f808d204e2654703815b04de435c30c850700d23c2c1d6415b823e01ac000803d021a0234813899511521c8c378820d0dde326c3a6874f22ca)) (q (ReplayFast.packedGroup 6 0x6c44ca8993023e0f941f38d49122601dc40e805b1caa23e447a89f51fb1006e01a82d70a8214ec29b80b5021a3704137813903ce005c09081cb06fa19bc340868501de174c36b82df051641fc130807700360c2c4a18b43180a265c3ab8ce30bba14fc3f8401b86d208fc00d888d0eae0f9c3e7430b8aa619bc2a083250e16123c25a85c711fe381c07d8bab1622261c1bd85dd0eae338c4d3407780c21c8c03b42df806a000216bc035016a04346e0826f055f04e40e5837d050b0a040004245806a02d4086813900f2005c0e5837d00e902b610d8245050901de030810d1b8209bc00b832502421cac1409065041602b43f781b1132a264c1f283e70eaa244c408805b10c601da105c21b048a082a03bc8f500c202b405380ef0ab217cc2fa889908ca133c43380770477001c0ab40a78ba600dc05340ad8cde1a0407785d3014f2c3c14c832e80eb370413781e70242046c12a800105020a2c03a80a71326265c6028dc91f3a1f62053c5dd0fde1a1434180a680eb00046e0826f0e961d5c3aa83250242104c21287f10036142c4ca8993132e0f9c6aa8d49122637243e78811103a016c3c5884b10c623d440482e500ea0dec58c82b5055e1d043bb8061047623e44fa880b099e02b42fc42af898a3c3c0518157021617e42d285f685170c7c1f982ad24790a060f381d3084a03841f9921681c3079c03f827506a643e4070806884eb4a646ae800f06860e5c1e341d386da22c46ae8380814f1d5c3aa807b111a228c3e7831707ce21843c54079806a043400b8103016a04e40e5837d026a151403c80ef014e074c33f867d05160a0444685dd1326265c4cc80711b92368413786b70206151430c862f04ea0302140c035021a04d40908281006a02d40868135039604e400b807901de0df405381d30516040c2a2812104aa1d543ab87cf07ce0cac00d898913020a4e6e48bab04b1073e832828f0eee109400781df021e05ac0e7428fa0ca36743a0836d06ae0d4c212800f21f200e2145c67f0cea1d6c15c87ed04e21d043a1836d06ae0d4c147828b131a09bc0158425067a24a2145c121050318d4319893283a7040c09a8545021a005c09081d303da186431786330c3e03044998103026a1514086801704ca264c4cb80711b9209bc13a875b05721d8c1388061034641941e6800e84eb173c3c58001061e03dc2358bd3091603b4072806921f2085a138c76b055d09962ee8b53055e1fba0f6c1d30d664454495876b0ed22eac3ab8b530631074e19586351e8d029e08c8135021a005c192811b04aa0744053805707ce0cac0e9818302ee05fc4c38989130222a46aa8dc9175622f4468835113be09bc0f681b10fe61d6c15c8413089a1d0487c84c50bee0d4a0f6c1030a8a2eac2ee867d10b621e44268213000e07b4085825906f5029e09a810d0242046c053867f0eaa1d5c51840a7826a043400b811b016626544cc8e010eae368408181350a8a048408d8255014d02ce2ee8b530fde1da445b40798206048408d82550cf202cc2a280790d6a24ac5d58c9720221d5c2ee831881670d246bb832a80f319e42a28079125623943ab80a78fee38243e7881d0c5e208c46c80451c8d01e65d58c972022177445b4035870602cc53d80a7084a00d45428079151a005c16f813902361e8411e8ea5034f1ddc1e640a784ca0e0c01a8a8500f22a340d383d906fa04643d08545089a25e40e88da10fae1ada01ac383016629ec03c8a8d002e0b7c0d383d9039604e41be81e7014e09842ec80db08920c7401a82750b160a4a01ac37d039604e40d383d9014e09840f3838305be01e400b8a8d016629ec06d921720fe112418e87a112de2eac6258035004a003c2d085d901160a9c857828104e20a7438e848f1dca14bc65283c681b7104c212825715021e8468d896f0cde1a045d5833906de31c41e3836d1ee1029e09c8383016629ec0e58079151a0b7c0d383d901b609d42e98ea520ca10d43918425001e206405340db8f4225c43aa8bb700b902ce0598261034e0e0c03c8a8d07c60f840e58419002e0b7c4d981390f42346c4b8896f0cde30145d5875518e236fc3e7875b02b211bc542838d04e902ce19681cb0706106403c8a8d002e0b7c09c80b3150a323c6388ebb0eb63dc4337838d1502323482788c106720dbc1e292190e8502ce64781a7070601e454683e307c2072c00b89b30272046c12a8dbf16a631dc75d81c1112609d4132866f02b2173c2c38c05091e02ca03cc1a707b2072c1c1813905162a143d0896f175601e406d8cb718ee3dc409e827481b72a143e88a7b05ae435c46583a30f8e17745a990d5105901e61c181cb0272069c1ec828b150a09843d089791b4225bc5d58977191637243e882df0df6046c12a82650a8a063c03c8f7101b60ea43e483792549036e0e5838304aa04e408d81a705be1bec3e883d905162a143d089771b92322c4b78bab04c215144bc8da1031e01e43b4876b1ee229ec83280db105a232c16bc3eb00ae0fb206dc1cb0706095409c811b034e0b7c37d87d107b20a2c54287a112ee3724645896f175609842a289791b42063c03c8f710eb61d040d18b53001e036c16b4079996e0b2c3c583eb118e233446588dd104e228402283170986130403c89b485bf0e0c2298a8d05be0c2c0348175150e069c4d987a112de) (ReplayFast.packedGroup 6 0x139620c827e89c732ec54b44e1880e2f82183d27915722adc9238307176111c642d888d10161f3c3118b3688030bc4200428d8832154c37d897112de313c5118af716223bec5d4828d22c61dfc10682e108e1137e00d8a891e3229ea26ecac51e122a4a001c00308e63bea26dc2fb23c1135e3e880d11f320d3416683ee89ab2ae4923902689a729fc2a88a808997154c26544cd820e414a264c2570b96159449a44bd8f962ad456a855318dd042e403884b111a042c188423191f208c448b44bb956e29ac8db9245185512de26290dc858f154c5db82c6896b0d6408785c886c734c40718362858f244c2bf82c703b906e64b8896f17562c446f980af01f6046c0dc44af8e861d044b592230ded12b665a84a381661ac2250c4f918b5086610c89b2893f30b44e1449d8f8e15e224ac7df0fba0e74662419f9512067c5424493928225d48cc44858aa6189c414439782d60e5c1e24483956e2a1c2f68a5c890349e45cf447f89ee18fa23ec33b071616fa239c1f9048111c67cc87cc88cf13e427d8d20825f1e6c097445f8e464a9222bd1690e46029a206c72b08ee11ec37b8867041a001c0fc840c88a741946ce916b161e0fec748401f8d12042400f444d8c4e3fb2223c33b078d10d655c90631561024e1a1809288671c8c6db829d13f5070e6ce8eb501d238540e14329810a2e02094c7231719032e06580fd025100b6194802c83871f94879848b038510b6407884288531fbc3ad8160881706141a543ff8b7e12a493841c3864a070a005c0f91b12002c2cb43eda09e1f1c5d88ac2871b197c19c83bd071a16621f5d04f14ad0ef619c83bd0b310f6e5ce83cd9d661fbc33a8ac08017002c39c83c4877b0ce421584290b2d0bf628182fc86130ef418443b997ce413c560438d86a610aa1c1c0f90b310e06343845e86a343d40008ad706a249e41bc833907461f9486b83d917922a6c24591fc86f31f1c33a8f0486a30d441b4cdb70836122c70a91ac86a32b5c00083411e0e435c30c83a30cea25fa1a3c0670fca0fdc089427f97ce0ce41d1827f17920fdc20590150fe61fc4633866f078e0f1427f83531b0a165c2ce927908660cba13fcbe704fd0cbe8138ac4862f0db41e3430ba21e16fa17cc10d0a1a2b6a172d29b08560d9a171c3530e8d021e1138fbb010d0b7e1af879b0dee488c21541c780160f1c0e38dd2805700ac586429187e2069c8328425001e05ac61f41558eb60ae43b1828f00c104e61ab874080f30d4c4f740359c0e22649198582803700d400d80791f7a04d2089c1a706a63f5c00583c7038e004203cc01b006a04e43528155018201e408983390fca2f2416f811f027a0d4c3a0800b0c160f1a089c03500360554060807921ae09bc09c80010cea3aec4cc8da1132622fc4ca89a30f9210640818545016a0c94090811b027a1f9407783d90692156433d90290d6a3b741d88113052228c203cc01b006a055406080790396106c70a4155806a01e400d8103039607340aa82d7875a0e7420d806884c30ab44588425074e111a0e6c7c70cea154c30d87f7125e24b44958e0712262eac2be85f31a321fbc132847f08f61464745415580f2006c0e58155003615dc01a8079039607343918db7085a435c3f283ff2446264c13783d921d6002a0aad0d70fca2f24204835322d23f5a03cc01b006a040c03080790ffa04d40aa826f05ae098486b87d1006a02d409081390236072c12a861905be047c079892f0fee19d411fc3ad073a0766145806881e71d8c2a281d90596381c7008d49047e2cdc72a80d90c7613e423e80f3098507662a2876312b2257c7038d49047e368459b80d90fee1adc33f815310da076216fc72b00010b5e01a815100010abe318862d07de2044465423f9a92381c3b18b370afe1e3c3c98eff0cfe053a0aac0350206151403087630fa202d419281210396095420c87c91e6a26544c989970002381c6a488bf1b921cac0a88e55059608fc13083b9076205ec1a3863b0c5a13e42c24079806a018400d810302aa0f645e483f704de01e476587dc847f1e2c165800105c60c5c3958ddd053d01e62748763024204d42a28f35132a264c4cb8d49117e37244ef82cb00f20eda0aac7df0035054e72a814f0dc6202a0a7ce550e0e1c1411f8a2080f3054c0a781550f9e20743b38e5510161b8c2498704803700d409c81cb00f2006c3ad82b90ec60184142c7230e821bbc9118285054f106c83f42858bb20a742cc841b097909161ff92a7078d006e00d8079006a043408187570c3204e40f38035021a02d41928121039609541be8245132a264c4cb8d5500e2372413782a7050a1e2c0008755061e2024140841f05ca18941bd80c101f6176414382f9222e112407286d508490a9e01a810d016a09144c9807104de186409c81e7039614dc15786250182176414386d7067a000417c860309a600dc74883db01d20a9c6ce42af806a0aba122c6190272079c01a810d002e04840e5837d0bba1fbc3f88cb70cde09bc16b82450a6e01dc36b87cf0bb218e413042458cde0b5c090811b04aa0a1412242d78c3218dc31480c1050e0ce402f8092850b18ac14242459012269c3e7878b104625640228c5680ef17743f785110fe1006e03c80350206091401a82d70a8214ec0868017016a0c94090813903960df400d87ef0e96))) (q (q (ReplayFast.packedGroup 6 0x11c204dc00b00fa3ef40028e230f4a25bc6258971189e026c0df845b073a070c27e807d00163ef4002809b1c461e944b88c4f037e116c1ce81c314ce294453d861912ee2d0c5db819d24a23e0c3b182370e0e1e4c66741c384c20db445841bf8fca435c1ec8dd6833b0014199832309e2375c9288a7b14a20f646ad80d702a31f9410686191aa1026e005807d1f7a001471187a512de2eac3e3809b0cea1fbc3ad84ae81373ef452d8a85156a2a5c06b855319ce435a005c58d00fa388c3d28bad013605447de807d1c461e9407c896f1896034c19c83a300161662069c7c7079a26b43af87bb1b622b1204dc15100fa388c04d80d307461e944bb896f16862eac1a890d71e12428a069c09b02a201f47118fbd173a1f1c93c819f093a29c4389894515a9026e2b2815100fa388c7de87a512de2eac04d83a321ae448433783c5078e362446781bf0b9212ac45a409b9f7a01f471187a512f2310c4b78b11175608642b28151023a1f1c0cf8f6501a609fc33a8379082644843ad83f700be1e7404d91450679034e7118ad714b629c45538325017e17743a780430e9a22343e780d3216e3f220a8c07d033a05447de8e8312de2eac07c81c302b60e320e1c7c7079a1d6c3a1874104963b9438f419d82a201f4711819d0aca15dc7de87a5000a08644bb896f12f2322c5d58da103860e8c1a341c39c461f1c1bc86750eb6114c5288a67151e099402185451dba39a4723419d8aca0b547de8c69150a03fc3d18a9712de0fdc0e187e517561d6c70a87ef0fe20214156866f08261dc4387827707a501f603e840709c2089c8bc8d3115e2427c032819d21dd07be2708d31080e45e411383ad081e427a03ec2551f7a1f4400d807d0432105c16487a512e225bc5db8c4f10fa2eac1b484610cea19e433f867d1d1a2b1452b8ab1065e107c78487c50ebe035c58e8877105e204c166887511ea0abc10985850dd207bc2c8873c86d3006c3d28971189e2edc10c8c6914b626b45428ac1257e2ad41ed80d7163a21dc6858189059a11fa164c4171f7a01f400d82550f4a25dc4b78dc916862eac445836924f224e41a882c90a2e346220bcfbd00fa006c28f83ad0f4a25c44b789131756312c20b8481047e0bfc27e44818f8e19d42658d7f2585105e1d68723082e08fc95244178f8e19d41e684cb0eb61d0436184c5179233e42f943ad86d2054203ec01b075a148c03e84170f4a25bc5d5849d08c219bc26a848109bd135686b852b044a116a240c3ad0a46105c03e801b0f4a25bc5d5849d12e2313c93c8481041a089422d90d71b3e13546ad8cb714a112061d68523082e1184337807d00361e944b78bab093a25dc6e482550a56473424082590a8a14b65548f35151d14ae19d90d708b6053416744f9818613e2230c01b0f4a25e46d0896f16222eac4b88c4f0a55105e1d6807d0a46168400d82550f4a08644bb896f12f237245a18bab188609fc1a887c51a32435433f82590a8a1aac5548a7d14a6032c6b88325082e11844ff435186a22a2203ec523075a006c1b487a512e225bc4bc8c4f17562c446d0807d0cea14ae8908ebb0a02031203ec01b0e460eb4378822508b601f486b84de80fb1e94378820d06660c8c4b88c4f00f9149e00d87a512f236844b78b11175625c462786751bb23aec28085288a470eb42d0801b1f7a272c56b8c69135a2a14192852315aa1e8c78286e1176231bc4bb896f036e107c5a18bab1caa08e442d89f508b9148e7de8a85064a296c00d872306d22ad43d28971189e3b9c6ad4521841a31ea1d6c51f1f7a0eb40a8801b0f4a1484291820d044a12b2290c96f175629fc7bb8cb70a4112b600d83250f4a25e46d0896f175625c46278bb706960d3c1ec81850fca186422d87c71bb219d42568e6e8a4705447de86f70186488c4f787410eb614cc29883790b8e0cec27b43ad8e4636dc20d83690de2326c1068b21161e0c8c1d6801b0f4a25bc5888a4f14fe148480c81b88a43143c11f8a7a875b006c3d28971189e2d241a783d90fca18642838069075a19d46b081311541147e00d8fbd150a3ef41928a5b18d2272c3d1897112ee25bc5db8c4f16862eac58885dd017e147c2758ad51dea0a2c11f90d71caa3d9447c86191c2a216c55a8b371015147e39183690de2222455a41c18f922ac4550867916fa0d240e0438d87460e348d644e58cde19d419d85be877b13941d185cf077914764b78bab0cea2f9c75d850f248d14662e783fe8a2f151412c4515821620bc46384d685f70bec532451186760d6418b450f92de2eac4b886750a1b1f1c30d8b5304ca30ec163449587ee0cd424a90d7075a0e7403482ad106a2c7c2188ce485f73ddc6158a8681372c8c17d88e9013506460c88a5a83c33cd40f0403b8f923cd477d8df3065a106401d4505948e13f2280c21900361f4468c8a5f15120c9436685ed1ab6240c16682af145113fe1ab8200862f0c5c1e2816b001d10e62038335189210e465044fd9242482217fc7c9196e0bfc3f691d889f70cec1ab83fb08e913e619d85bf0b8625a427bc8cf040106e63e485a112de2eac65c8cb7083219bc0dc44f586760f1c1e2896924d908fe11f90d689e3435c1d6839d00d2069c13044eda4e21e74254805289d72a5c77a8cb689cb3ef489084e309ca24821a3c3472359139e890867509c5) (ReplayFast.packedGroup 6 0x3ef409e814d003603343d289771b9225bc5d5809b12f2368486b8619029e002c08d8971189e19fc33e81610f8a009c5db821902e629fc0378a7d0bba0cec1998545105e0cf402f86b7052a12a40bf8db9033505ce7de813d029a006c06687a512ee37244b78bab013625e46d090d70c32053c005811b12e2313c33f867d02c2409c0c787c50cf2009c22d82c11622086400281731d3a05442a2888b0666177419e889308aa03642d4810a82a325e46d089771b9225c46278150831f145c53441738ebe1f147de87a512de2eac4bb8c8b1b9225c462787d10d962a8453583250bba1e2c3a68073105e097c46a8e4682c3006c5448a7515723b640a8c3251fd61adc45b80d903020d320a7cd190fee2aaa0a6c13d0136006c7de8ad718d226b45428a71064a36a409587a312e225dc4b78c8b16862eac588921d017e3ef44f5802721ae18643a78bb7150a0c940668ab518d22a9c3a6814d21122b045e38af71ef600820a6c5a106760ccc22e833d00be144c28d84a9097211dc0cd413d827a095404d801b019a009c3d2897712de37245d5814d224219bc0a882d7029d054689091cd0a5a145c6ca414f8e4609120a6c01b019a1e944b78bab043204f4005839f0136009c06290d70c32116c20d8225063e0b3c8f882a9050601040a68a891d3a053a0a6c3431a3219bc0a6414fa4f21e944b78b1112ee2d0c6458dc915563b6456e83251ac21e2c2608e550cfe39b4510413d9f7a2a1419280cd156a026c4d68c691396006c0138aa70f4625c44bb896f16862eac58884e32036435c30c845b1d3a0b0420d8ad504d2053a04dc02701a6006c066800b1f7a026c002925113d61e8c4bc8da101a6046c2578a8f254a063c0428a930ef21c3c3b8833b0969034e86b845b073a070a04dc39f047e0edc95287a50e4625dc4b78c8b175614b4275854501a6026c3f2845b044a0c7c10b8d7d2159034e020827d1a5e130a066c027013a002c0ad801b173a0ef204ec3a3075a1f945e4848b06a61dba013c0cd004e3ef404e80050036034c33a87a512de2eac68c850f1571034e00d80cd004e3ef404e80050f8e002c08d89cb15ae26b45428ab514e20c941ed85530f4604ac7b28da90b4225c44b78685176e313c57b8a23162220bc08588c7090a135a066c027013a0334257875b1bb1033600d80271f7a027400287c7150a29c454b832502561e8c7b2897112de2eac588901b105e216c409882d118e218c1928fbd156a154c3e3891713960334553409d81a6002c00d809d0036034c12a80270f8e002c08d8fbd13962b5c4d68a85156a0c941ed8553097a168439187a312e225bc1468bb7189e288c57b8bab16223d9424285dd20361452069c0d30cea006c01387c70f4a25bc5d587ef0eb61d0491186f7165236dc10684ad1eed034e7de8a85064a009c55a89cb00361f1c55387a312e225bc8458f6517562c442ee901b111a216c4098c3b1192033422f84ea819b21345db8485189e154c19287c70752435c26b861904620b1c2be86810819009e013801b019a034c005809d823619d43e3809c81a7006c3e3800b1f7a26b454280ff07b63a0c7828a970aca25dc3378b430a324872066c0270f8e002c7de813d1d0625bc5d583cd07721d6c3f6874312d61bdc2458bc90fca058430c9111000a35845474027875a3ef400d8027173a139a013c01b004e19d41d687c70016046c04ec3790ed61da412e8c591b4a346c0d48183116d009e1fb801b075a1f1c005811b1f7a272c56b89ad150a2a9c1ed83250b4215942e787a31eca3c140138a170b3625c44bb896f0cde1a140b9848914462d0c58885190146042c56a86e5029d026e5e48409087a0b8c1a989a525360a0a03ec0d7163a21dc1ec815080a718646dc400b9f7a01f4711800b0f4a25bc5d58c4b01360334069819f033a448433c850500a649e465b809c833b101c5ef8439066a10c40ce405386760ccc7288052833f101c56b84e3204e0cd4209819d87a203d486b87ad08b5034e20384e701a62f7c21c833508620f4407a83371641033604d84071f7a002c03e8e230f4a25bc6258bab0fca033424a845b0ac608a467d8d7d1a62439409c875b0186021415d8cb709f9033604d800b00fa388c3d2896f17561f1c066867517ce1fbc209875b00561472066c09b080e1f9430c8fbd001601f471187a512f2310c90789771846296c5388ab50aa6316c6a78477019a035437b820d154e3af47068b7908f60c541178a4881373ef4005807d1c461e944bc8c43241e36844b78b11175625c462787d1000a026c0df824b0cfe19f40ce8679065e3a345628a5714da2ac420f80d7163a21dc3a785a9111a08341578975034906760df8fbd001601f471187a512e2313c4b78bab162225e46d080050136092c337819d033e13e2125cd190a022ae20cfc19d067606fc04d800b00fa3ef40028e230f4a25e4621920f12de2eac4b88c4f176e0ccc191819f239a448426f925114a2299c86a867f1ab617744468211041e124a0dfc19d01363ef4005807d1c461e944b78bab12ee2d0c3e8921d06d2138c199833b033f0cf425480538186014a0cec09b1f7a002c03e8e230f4a25bc5d58971176e067c2938ab5090a1f1c71187a512f2310c907896f16222eac4b88c4f176e2b5c52d8a71156a0c9480c85dd01ae1d3c7b28a230b52)) (q (ReplayFast.packedGroup 6 0x11ba17cc0170bb902ce00b80b284cb005c13241af802e06ba0f6c01703d908f600b823c80eb005c03a40db802e036a005c00b05f102ae00b80aa88ff005c67142e9802e0ba2236c00b224d07c600581f088d3005c68d40b9802e02e2057c017015d0bde00b82f683ab002c0ea4461802e1742135c01704d504ae00b812a8407005c101445f802e2faa22dc0171669115600b8a1c88a7005c6bc413f802e04fa04bc017012d114600b8732889f005c7d0443d802e28b211cc017047110ee00b90e68873002c7a040a1802e0282218c01712450bd600582f48603002c180442980163c9220dc00b1cb9105e00b88f88823005c77f41b1801606c2207c0170875103600b8c0a8393005c0e4440b802e35fa204c0171ef5101e0058ca887ef002c89943f580164982175c00b05d50f6e0059096840f005c10343d7802e36521e6c0170ef50f2600b86fc832b005c0ca43c3802e33721dec0171e290ee600b89d8857f002c15f43b7801628ca1d8c00b246d0eb600584108757005c78243a78016477a1d1c01723b10e760059214871b005c6374379802e27fa0afc00b02bd0da600b90d486a3005c8694347802e422a1a2c0171b750cfe00b909c865f005c80d4323802e410a18bc01715f9062e00b818a83bb005c0ee4315802e2e1a186c0170e750c2e00b8898860f005c44b4305802e245a181c0171bfd0b8e00b8e1885b3005c28942d7802e2ec216ac00b13b50b3e00b87ee8593005c3f842c7802e17ca15dc0170bf10abe00b85fa8553002c57242a3802e1fca08cc00b02310436005810c851b002c546427f8016298a13ec00b157909de0058ae084d3002c56d425d80162aba127c00b1591092e005866c848b005c1d8423f801629e2118c00b153d085e00b8b5283df0dbc10b831706ae0d4c15981ee842f0ce41b783c683ff0db410041ef867a27220e0c0170d0a10843f940bf802e02fa0dfc325081631ea0d4c36f067206720c7c00b13b6063a088c81909620cf401b800f0b86044415a9184833f2c445d58419067e07da0cec3970337069c871419780162b2453182eb1cee38da0c7c32500e506360218979188625bc5d587cf103a21ac423816b01bd05e60058017021a030409a862f038a05842514177802e154c1184173a06a0b0a0b5c01703fd0586005810d026a18bc0e28b2f01dd056e6cd9116829f005c1f3863901b20f0a0a6c01707ce3f3460540f3802e1e944b78c4b175620e42dc40d3802e05e204fc38b0676170a046c357011902761fa80f2802f002c00b407d94a22a4c035c10520a5002e7de807d0b1a01f4203809f0016050c09a80c1029e1f9430c806b01a6116c2b1826f223608a423b8cfb1a6204e43ad8103010a32dc2a28771132a26643c281a31c0e38046d085851e861fdc35b817f0ea501ae00580c100d604d203ec14d001604d404f814f013a01f433a80ef0ab205a40ad87c707ee1f9421486191c2a264c25b88b0829b002c0608135029e01ac0a6414f801600020a6c00b013e034c0b4409f80160004005814f01823ef409a809f00c21c8c08192a5039a08fa04fcfbd013e002c0e2814f018203bc0a691950205053e00583ad000105263e38148829b027c00580c1038a04d4077890d1346265463b826f0a1a08fa0a4c681068903ce212844e819b154c3d38cc912e2189c3118c4f10ee2c741668304813f002c079809f000203340f7409f813e03ce7de80f2826f0304192809101860c2c25486f124e208341378d5b08320eaa079c00b000201f6005807d026a03cc060816900d6034a079c00b00fa05a40058135013a19d43e383f721ae10a430c835480fb002c1d680c104aa1cac09a80b5003604dc030806b01a609bc79a8995132e381c4548dc91de201f408d810300161d8c09087d10a8a03cc165862d0c7501f6060807d012104de1d6800b026a1c8c20d84b119362c3c09b845b06b20f2209bc0c100d707340814053872a078c0758148804f12240b1400b8016009c7de814d00a61e844b78bab00d6053c890866f080e058433c84dd026e02143f2816b0de104de19d8395080e1e74728812f0b9204dc3f2836702d708a422d414f872a053a0b0c06b072a138c0a7d0d7073a3aa2035c395080e139c16d833518223aa41818ca108a201940354053829a002c013840722ca089c8bc8b75073203248e687a1060e25c43f286f7176e014a0a6c00b004e0e54203811b1f7a1f942c68619019a1e844b8896f12f22edc5d58da1029a034c22d8563223608a40428477244625cc2348afb06ce1d1c23687710192077c2c28197156a2a4411181c0829b1e844bc8da112de2eac4b889130f8e04f433a82f724de0a8c35881dd02ee19cc45b413d8f8e25bc5d58971176e2ad45388553070e15fc0648361066a2a5c8888681040503362c684070fca2f848b2822716ea1e6c6988e8f0dee488c2438afb13de0f5c93d85330137374c1004027829a03347de813d000a026c00d800b023608643d2896f1756009c92891cd1b3e3c1c5338a8f14f643545a9812b0e9e1514446894902a1009e00d80cd1f7a1e944bc8da112de2eac4bb8b431b9225c4627813d029a026c013800b0236435c30c845b073a152c0a7866f0cf219fc33e81610ebe409c20981730eb2199c0428aef0de2093c4b582d9031a0c340b583a702da003c252853482e7) (ReplayFast.packedGroup 6 0x1240de8325029a098456181b303960eac344868722aa2e746df427b86ae3b6a0e5c75b24f236747cb83430e8609cc156807e837b09840de87a312e2301423f87550eae25bc5d5876305ae25847b282cf036e270c13d41bd83961e8c4b78bab12ee2d0c4b88c4f180a09840d980490d4a1d2c3b182d7059e104c3378325172206f41e8825309f22ac20dec33903de06f21e8c75714d626bc53683bd0eaa126c415881d10f600b41a886e50042084c1a741cb84aa1e8c4b8875712de2eac4bb8dc9189e1d8c19281b501422e440e5426184c20f441f9c3250f461d547b2814d12de2eac58887571b7e02fc4de43d184c21e8c4b88c0508fe1d5c4b78bab189e1d543b18f65059e1a1419281b517222902149c5cb0aca079c1cf9217057909862d081b300921a94149832509061e8c539897112de2d5c0958c4f17562c4405080bf087a104c1fb8755137a142c4f7835306ae0cf487c83cf00da0f42049c3f304c2370c049448385260c944e785a100921a9412a84e9096e29742418ab707ce0f9440284cb12e225dc4b78421083e30146e48bab0a1b1d5420184f184e21412274c2930366012408083f6852701240d982930f4625bc5d5897716861684352876305ae0eac20984f909e213a425b44f985ae1d8c1d581b70f4625c4602875712de2eac4bb8b431b92313c3aa83bd064a107c5c8845d05f608dc20744f1836e2d34207841f08b913a62e9833b06de0af479f8f68852701240d982550f4625c4602875712de2eac4bb8dc9189e0a4c25b80c50eaa0ef41928b9105f50a4e3a582550eae04044e980a10525100e3ab8755077a1f3a140c2d91f6906ce27c81b305021e8c4b88c4f00e22e4c54c8a6715261d8c12941b380920a043d1897112de3014627807117562c443ab8b931532299c201847f0eaa1f3c6cf82371c52437c0d9883f02562232201c7a312e201c454c8a6712de2eac4bb8b430b421a943b182d7075606dc6cf823702560bc6207845c85030954178828085f71d8c6df850485e3367c3d1814d12e225dc4b78c4f1b922eac3ab8b93052736fc3b181ca85031c5c54c4273872e0c6c0074215867207de1b7805f1ed105ce031827282030e7c140405b8d1210740fb404980b605cc16a828d04d209dc13f87a1071e25bc5888325009208fc11b90df020203f43d0896f175625dc5a1840b087608ac1bc404982e6016c13f825504ee1e844bc8c4312de2eac4bb8b431b920a341c7826908720c04149840b0842107c21d82590cf2216c355882511c2012417882c282e7016c5e1821502e62a144e58ad514e246c452d87a3064a2d5c4bb896f029a2d0c588837701fa1d8c5cd8e550dc62c020b9c21500b62f0c0b989b3150e293c5328e8308160bec11b896f0cfe19f43c98795162243041bc4173842a016c5e1817308160b5c10c83250cfe19f420f814d06e3253c446421584aa016c5e182151eee2a145438a4f12160eac3d182d70842107c33e897712de25e4417885b1b922d0c5d58c431042238428b825900920b0c35582f186e204b210ac25500b62f0c17889cb1dea2b543d182d7064a25dc4b7841f029a37245d5821485e3095402d8bc304321e944b8896f180a2eac195875706d20bc46df821722a50bc63d2896f175625dc6e4876305ae1d5420f8504842b1d5c0e5c7550a09029619d821480b7100c02d828d027608fc13b87a312ee2d0c192896f162208dc1bb8e2903662eac4b88c4f04d20b5421c843b05f239545cd888d0dc6201c0528c7b010a3b9a02dc4030236072c02d8a8513963bd456a8a7123620eac3d182d7064a2d5c4bb841f029a2d0c3858755134d016e0e5805b13663ddc5438a6512160eac74182d7046e19fc33e897112ee25e420f885b111a30145a18da111c21d5c3aa82c30f9e151431a900b03d1016e0e581730ec6242c02d417394e60c943d1812b029a25bc5ab8bab042e0da48a9405b83961e8c3b182d712e225dc4b78979075630146e48b431756368433f867d06561d5c3aa821911de016c19f82f111c605ca047c5cf0aca023a231cf5517a5023e0478e9101921484578440384aa100c149825c8807006c12a84031eee2a1454383ab0f460b5c4bb896f1b922eac28b8a7c8807046c278811900360e7c12a846313963bd456a82d70f460c9420f841312ee25bc0a68dc917561d5c28284e9146a100a282c7cf101201dc3c544638036086408d87a512e2301419589791b4225bc5d5875706d2118c6df8217116e3cc44de44638f4a25e46d0896f17560b5c3aa846289e3006c27c84f10a030e9c16b827689f3006c543873514f513c62788ef5046a2a5a278cd9f00361c5c10c87a5153225bc4bc82d7175636840a687550eae118a149c27704d21e84214830103e225dc149896e89cf187c55a41bd95ba274c5628aab037a29d2270c3a707e9137e20982c8837b06f43d344dd9fe627f226bc33b06de172c4fd859689ab29ec6cf8419089e406421e44cb8f4a25bc5d58b11017e034c21e44c386ea070e0e1807e898321ac0b544bd80e2264c4598327083208d41978ddf087912de1b785cb071613d225acbbb1d2112be6fd8a4c895b121c23a44a3876601a224ac3b3077601a2249c3d31b12389a240c68503ed091e171882e826f091c3bc842305663eba00bc017026d00d600b803480ef005c03b446f802e)))) (q (q (q (ReplayFast.packedGroup 6 0x6dc209863901aa1174752840d0b0a142c105813707b211dc00784fb007104c60e5803281970be43ab850480ef00cc002808902460cec3d28971180a1d5c0388979188625bc5888bab12ee37246278219006600143528171017e0be405081d70806032c435827102d601dc3c5874b040604c409f8a5f09860672098ca53026233c443b420394a204fc54741d794aa29ac55081bd808624fc0d6c7a512de2eac4bb8c8b04e2223414083aa82e3086412a87a512e201c40a0c96f16222eac4bb8dc9189e30140a080c5077a02fc17c80ca82832a4405f82f90142032a044c033000a02240a089b30f461d544b881fb180a29ec05e8a7f0aa6189481c81d713f9050604f8088817b095c00a84250379027e3d1897112de30146278bab16221d5c23f8c9d05f202fc0664089800a174c08d80330b420cec23e809f095212ac08791fb035a02b43d1808914ca080c53d819b1d49022600280330ba611f4254809f23f60cec25581ad015a1e8c4b88c4f193a25bc5888bab12ee322c6e48c0503ce022417080fb01fe065c05f90df151e299c928840304e2223416780770502096c3c540ad873e1c8c18e80ac81130e2c2e9836f08d60bf436b40158ba6079c12b8565057a0a6c0268425035a018c152808907a600540b880bd028107567b584b883731c8c1ee83af13e628bc01c9136832f0e2c19d85d307fd063e2a984dd207105467e88468827f035c21b8fe082470e2c1b784c91c4d00be6ef8fda800b00cc00d800504d20a3416a8123049e0edc3d2896f12f22eac5888c4b1b420da4167875b04ba2df476b83490166046c0828d15032e1574391802f047d048e002828d064a00cc00d82690df616840a8827f03aa25dc4b78dc919162eac588836905f2085c42d882f11c2226c12e842910a6203411f813f0eb6457411690df06e6048c28b8c5882a31684019801b000a09a414686fb023609743d0842912ee25bc4bc8c8b175636841b482f9042e216c41288e1101a01140a886751ac22df431080b282a309a44b78bab042e0da417c888d12e2313c08d833b011e09f40dc815105aa2524316817b8422063a047c33b0b9e067c118805f24e20ffc23183c1177501be60e89be800b006c00287a512de25e46208bab1b42023c4d98a8500de0c0c6818a7d16fa0c8c3ab80d2829b36fc05f80a108b60c62047c0050f4a25c44b78b111756313c64e808f15821d5c1928dbf017e04ee22d814d0631023e3d28971189e32744b78b11175630140bd4005803600143d189791b4225bc5d58a85136629f46df82170a8a1d5c069863520161032002c7a5011e00cc09d800512e225bc4bc8c05189e2eac5888c43241e1d5c0bd8aa7152e296c5388dbf017e028406691b3039e2ad420184c11fc1073e19d8e9106ae2eea0bdcdbf017e05ea047c13b000a1e94019897112de30146278bab162232743ab8dbf017e02840bd8a97019a023c55a840304e20b3c337874b039e2b5a09dc01b04aa00cc09d89b3150a1e944b8897712de25e46028dc91756368410b83691b7e20bc44d89d114f629f42a281ab027e072e3ad828f1ee104ee3d2803312e225dc4b78c05189e01c46e48bab1622327405f813a82f71d5c19580d2827736fc3ab82550142032c0698a9708662ad2069c369063103367b2831881971d5c286404986b2073a019c033009208fc13b828d027609fc1c787a312de2eac4bb8b4305aa10e41d582c9036e2c445d5838f064a08dc115840f21be02e607e8378809300cc09d827f0092093c13b828d071e1e8c4b78c4b16222eac4bb8b4312e20b5421c8301075606dc08280d31caa38bc38080b8809309540198277051a04ec13f838f0f4625e4621896f16222eac4bb8b431b9225c462782d500921a942d0843907560b240db832501a6395406684b7107e105c446882f100e21a4065899b030205aa066c2c9051a09fc1c783ab036e0b5413e841b163a0334166845d04260b6443c889f027d04ee019828d02f604ec3d1896f162225dc5a1823f04ee0b540248439075619bc0e58253049d072e2e982371ce2437a0bdc17b006609dc14682d5009210e40e5824f00361e8c16b83ab064a25dc0db841f0d0e1a045a1885b0202126c72a880b055215741c641cb806610e40bd811b04ee0a3416a80490b42006c3d182d707560c944b8897712de104c0db841f176e313c5a18b111caa06f413e81cb082e3d94242810b08e203447cc82cd1f91072e352810108ba146c20341bd8ba6159414d829282f700cc13b801b074e0b5a019c01b006504fe165813f0f1500ce02486a5037a26cc54387a31eee1d2c16b897112ee25bc1d5891316862eac0db80330eaa3d940da8e55111a216c4fa88f30eae06cc3e78b9b0c561b8c20684cf02f60aea0d9c7a312de2eac0da882f11ee226c44688f310b625dc5a18e5513ea1d546e4897112261d2c17d813f0c561e2c206854702f6054c15d8009099d00ce0de8a8700920b5c7bb83ab036e1e8c4b78c4b16222eac4bb8b43136606cc0e58687093606d472a888d10b6201c018855d020e00cc18b41cb85ae0eac0db87a312de2eac4bb8b430d4a072c53281b5046e0bc20e5c7a305ae104c3a58a89075619bc540833b03de29fc3aa81b712de2eac4bb8b431b9226cc35282550202293c0da845d05b208e416587931fe614120dec1bd07e6) (ReplayFast.packedGroup 6 0xca201ac62f0eaa1d8c3d987cf103a00cc46c89951a920a8401a4033842e0be421d888c805f187c2b8401f846a09ba009c005016a0c94086813500c2040c12a87630242004c08181350a8a048408689951326265c6aa8c051b9200bc195875703fa1d5440440138a8a1d8c10b82f908760b3c164882f04b2255c3aa8757180a0cac3d940058036004c146801f047e03fc3d1896f17562c4401c824f08b602fc17c888d000a09f43d18971176e0c9423387a312e22edc0198c4f05aa1f3c10880728067062406c8fc8800b004c00f823f0f4625bc5d58039049e116c1468b11017e0be444688f3108a216c62589711226313c07f82d50aee0974002868100d6413c83184cd1dae05bc4058059183500160098033003e08fc3d1896f175600e4127845b051a2c4405f82f9111a0c944b88c4f073a0b54002833906de06a4154875f1b5210243a6874f0cde1f3c1e281bf0296083c403855d020e033a01cc013003e08fc3d1896f17560be41468b11017e01147b2888d007209f44b88c4f176e03fc16a825d1d7a12140bd87ce808b004c01c827d003e08fc3d1896f17560be41468b11017e25e46218971189e03fc1ce8033000a065c12e827f0836010c58e8211035a42dc46483ee8073004c00f87a312de0e7401980050b96159401c8015802a13b201cc08f0245007e0198013051a0b5400286fb04aa0c9401c824f008a09f43d28351003e25c44b78c4f12262eac5888c4b08620be4446807b11e621fc001823100ee0aa4050810104ba42cc2668ebd02dd028620d82eb03e6090203bc32508121ba44038241120d0116009824f00660014391829d0f4225bc5d58c4b008a01ac827906304fe0e9c09482a8808b004c127803304ba1e844b78c97051a2c440028bab017e0be403d887f111a23cc625897110fa1c8c12a86fb018a09fc27082eb07ea04140d4822d04821c644e282a903f207d41e1403980260a340198005064a0b5412e87a312e225dc4b78bb7189e322c5d58b11017e0be401c827d00ee3d9424283471d7a223441787cf1042011413f841b059a17b2022c27d04ba1684391825505aa046c2e98457053211e402280ad0962123c25f80a3055211ec374810a80ef004c019800504ba00e413e87a312de2eac17c828d162202fc4bb8c8b12e2313c2d083250e461a9421e8413074e065c13f841b0bda08341ec81b90eb60eac22e82d90a36075201cc013006600143d1896f0e46172c12b856516be067c11884d7053602f415380768027006c0094031883a1202009c031002600e405089b31502293c5328a7d013f1e944bc8c4312e230143ab8043013e42dc0f48183030e0b7204fc96f1756116c0218755013e1f3c06640a18062004c01c87a512e225bc4bc8c4f17562c44621920f0eae05343d289710eae25e4621920f12de2c445d58c4f14ae2a8c536832520320be405081bc819b25bc5d58977184609c44468c71067e100204fc7a512f2310c3448150806300e40028031013e26cc54085590d021e8c1d5897112de31040fd875b1ee22eac53d83c905d229fc0748f690c32115204fc09f006300e401889b315021e8c4b8896f176e30145d582f9019a134c53f84510eae03ca066c03100722a043d1896f1756116c019897105c60be4446888f18762c4445f80050bb20ce41b785991ed203b40f588170582087c06680db129903366cf8a7b08323c246f9829f012d00c6009803901fe1e8c4b8896f189e2eac5888757193a0c9405f82f9014200c4066910324a246ac07940318f4625c462780a112de2eac17c8b11017e32743ab804d01fe00140f380330bb20ce41b785990b2e3da406480ed091631ec034820d01c20e5c4a68031215d03868818a8f192e0c62066c13b0f4a25bc5d582f9162202fc4b88c05000a1a94558843d0806104c138888d0756142c337846d01c222c40338357012500c63df8391200d004e01c8111019a2a0452787a512de312c0358a81149e1e944b78bab08b6312c588897110fa26cc019872304aa001437d82f905c604142e0807b10b6204c53d887f11ea29f44e28031167a0ddc209822d0482004c38c81f903ea35d41a883c30cde29fc0f78a88819b09543d2896f17562c444b8875712ee3724627821901421d543e780cc822300e408889b3150229f43d0897112de325c4898bab18960be4171881311ea04c43aa81fb20c6413c266816e826304440198039000a29f454087a112de2eac17c8c9705c620b4431885b172e2c444bb8dc912e222fc6028bb713660954062803b09a629fc53d8f0108a204047b880ca822300e404f81108253082c1538f68822300cc0028255018a1c5c10c87a5028225c2066c0bf05f213c2062c723053a0dbc0948f688113114407940398036022401c813f1366293c0628a650f4625bc4bc8bab18860be453e80430eae0354066862b0261031652789b30f4a25c40fd8755180a29ec088818f0189044601980050e46172c12b856502223a9209fc09f007101de00280330b96095c21288ed09260a240074039811200cc002812304321e944b789791756310c03b8a7d149e29fc17c87550072299402180d5035a1d5c3e78639026342dc20640d58646436a01cc033000a022409187a512de2c443528bab0b4201dc52784d512e229fc3aa82f912ee37245db821904aa04c41d58c710196)) (q (ReplayFast.packedGroup 6 0x156434080231d6626544d1800d012200b40608025007900b61cf8559064a3acc4ca830b1346381c3408121021a18946b18b9500e9008e12a86fb016a1d6c15c876b0ed20a1401140258e460a74094402381de1a042ac83250122041400683310292245421088bb00f6437c43f84728043001405a8017003e000c009810d007a0c943918255021a04dc1058037161e029c20a80910182154c0a780d7206e23fc4848755060e22bc011834e803f005c00280b502d209bc086807111661c8c11a8bd91df5000e0028001002e004c001802d21f2074c0cd842503860092001c005003e03bc00b86fb016a04340b4826f04aa0c9c03888b31326016c7ea845b00f620b443f8863041237cc001803b0b4a0c2c460401f80261a9400280b5021a168401484bd04dd005e00280b5024204340308763002e030400f80ef0aa200844b0874b0d0218944c9811f0362244c3aa875707ce0b1c3d984c511e227bc192850b082e133a010c005016a005c060801f004209bc0308013021a00f40778103018215441a28689031612643b18121021a00cc0a18325046e04ac385888d12863014201402d86ea00b2019c103018203bc2a883450cde0434080828b01ba01fc016806903ca0ff4896402d86a6074c13a402181de0184090810d064e01c41ef899300b63f5422d85d5130e22a40ca834d0dc61b94068804e803f001400b80c100c2004c05a801f0042050c081802d021a154c3b18121064a08dc095814f08be0f3437186e5084200cc341888d009e100c0688c3880670434312876302420b3c0d8899507ca1d546a487b3092e20ba016c005021a00f4014c38b0052019c458835706da10940494021803e001400b8061002602d40868021007a030404880d704aa1d8c090810d051600a42a986250afe23fc4828e070eaa2eac6e48987077a032a014c33b071601fc052839a8043095400f85a1000a005c0608061002602d4086811b064a040c010810100790086086814f0ec604842a9862500421a0c3428029132a264c4548d551a920c2c20b8e550eaa042c0118f9880531d8c17c885b111a100c4c38e071a922cdc0a94021821a18942a9814f0ec6048416781b1132a264c1f2875511520c2c40e80231f3205da00bc0050026008407780170052050c01680050122018405a8601020500b60028061028603bc10a810312c226546a487631fa500a600280ef002e01843b180b5021a040c014812506720dbc016866f078a05946c4874b0b3a047c24581d8805b3b544ca82ce805301840778763064a00a408f86e1016e07240fb40298bb212643b181010516258404c907f132a03ec1438d49222e0394385821b005100860028061002604342e58565003e0a6c0108143006600f42b285cb0ec602d4016907f064a08dc0b98413079900ce00280610042050c00985650b96007c14d8763016a043419282bd046e0f34209817300790086009801f000a01843b180b5021a0c94010803d0aca172c14d802d051641fa016c5650b96389c07b8d89067a24741ea80e7055a205a010c5650b960a6c0f3839f057a0a4c18f822504f2104c212803705920f344ca822d1aaa0a0c0ad81330b8e25ec25280e4803f001400bc0610ec602d400f810c8027001409a80b50242043401680c10026071400b832504ca053c2018d7702f1005e086862f04d5004e002801702d204d401680c10026008409a80c10206030c0e6833b09d90086002810d0206073401e90650091005e0028135021a00b4060862f016a048400b80ef038a0c940b080ab029e0c3420f8421016607b422983e51125005e0098723000a04d401680c1016a00840198103039a0cec00b4033800a043405a823504de040c0e6803d026e0122010c723016a1d6c1d78b0f004100b60028135016a04840868577020615140198143006a03bc0e28039120226544c9899713321d543ab88a91c02268c6028dc91b423b5c195878b0fee20743eb88d9005a0d2c12f89908073001409a8033021a040c01a80ef0e96047c0e281690a8a046405a81210eb6012c0228091023a00e43fb81ed125607446f790c4809743e43a1848b12f900d60028013020600cc0b481350a8a0464086804b007a00d40e7404b800a15940818545016a0484086875b0572073c02f8e910c3e19d425491451db613640f6916b03a2136a019c005026a004c0818545016a0484086803301de0714192804b120226544c989991aaa268c6028da106561d5c35a8e09076a28c4082838106222682025c005016a004c01981c5021a04d4077820904de1c8c08180450122041401c87f7125e24ac6aa89a3218a405c86f4045800a02d4086820904de1514090811b00721fdc0f6892d125630145d5832b016500e6086861f02a900ce391829d026a040c2a2810d004208d41378033006b19d40d58c61059d00ce391829d039e2ba425a40218e4604343ad8a2f22ba3a44116826f00963bea009c005026a02d4090810d00c21d8c0098143004203bc4808995132635546a48c051ede126c19587570eaa1ecc40e8a15005a27a418540218b420014009816900c2050c3b18135016a04840868325046e04ac1e6842100720304317814f0042104433e8370804308dc3b18033132a35247b78b9b0eae1d543718021006900ce3b1843b0066216c20188e1130e352416140398aca) (ReplayFast.packedGroup 6 0x1bdc5c4911b20fe16742cb808317160d6c1ae84d9015d02ee00183950bb2057205ac003067200cc1b780270fd202d405bc0030b3a16643768489170502d600180330f4625bc5888bab06720dbc1df86a50156455c65b8df3002604143dd40af8d9e1422055c003067210ac1ab86c4806700cc3d180ab0236023c11e89ca815725e4621920f011d00ce01287a312de000c19c8bab011602ac0198019044226c46988b6109c6448433c846d033e455a019c003067200cc37b822909c6448433c846d015e12542ce40af8006020c5c583a1177502ae001833922ca1bc43778c830fd208a4110848b1a62020c0b183b311d6031c2cc80ab01f1022e0018339011602bc05989e7006502ce001833922362e2c251859c815f000c19c86f10dde320c3f484450442309c04183b3164223ac1c1405d800a2a4402e8a92815b00143d18971176e10341368584815716ec84c40a79faa0562049c9bf0125029631284e6810f000c6988357010e10140e340a180060e542e981e7225e00e204dd165000502661e58002812707ec548407d92de312c0fd807c811f310400381fb152d022e19c80670776044a044c6250aa63caa03bc9b7152201d63aa8014804b00942804035800615942e587e3006900fe1c5833b085608041bf80f51b0a3e8a01cc00303ce0e542e98146804b009401c803f0f4a25bc5d5841907d900fe03a8025007e023c039c37500ca01da01fc003004a00e403a86a5012601cc1c98227221a022c01f837f17c2496474780bb011234c2039c7a512e225bc5db8c0517562c44009807100e6016c21885d48117023c012403f800601a4114910d004a00e403a8093088a1bdc3d1896f1756081c3378085244612345f089ef007e022c04d4093808a023e93c8f1681130d5c215408780060d5c1724077809e0d4c4f7808b072233341024075807200943d2896f17560bfa038c49f137d01561ab8d308067000c24584890dda00ca013c00306de0ce40f2840501e206842ce8337004d0116001836f0672279c18d84c7096609ea01cc5a1004a1e8c4b8896f180a2eac588803900e200c41038683065a32dc2278df3008a39bc4178055143101ce55b9247241501c63d1896f0b42009403886a5002501c6001833b00721e8c4bc8c4312de2eac01282070cde017c907807100e6101403a80030032088419b8d31239203d41e240758006018c19d8fd706ae3a62039c0410186092c27a407192de2eac2718a2b07ed017e0018119072a3a5402c8063080a03ac0f1917917dd0166020803a809f019c1a98fd68097488c093848c809317ac022c96f16222eac4b88419015e32da020c00300ce0cec1a992991fae0d6400c89b112e60f1a01dc003221a01a4125822900060b7c1b34039804a00e43d1802312f2310c90781fa800f0014003403980461e8c4bc8da1188625bc5d58971180a009425b8039241e29745548ad50eae3f541b48159134100e601187a312f2310c4b78bab004a483c51584ea805b021c0014025804a1e8c4b78c4b12ee2d0c5498a99151e1d8c36982d6804b26dc3d18971176e30140128a91005a189481c855305a2128400a402d80061e8c012802d0d4a25bc5d589771686322c6e485a115321d8c16b82cf036e2a3c0da845d05b2103c24b82810f1608b45338041061e2d8a016c005152225e46d08971176e26dc54c8a97075a1034168875507d206140c0857f1c061adc3c98545035d009600187a312de2eac4db8a990aca009454b85cb0fc6205c160802d107e081c3b186850366095401ac0850fd100ce6988083243500b62e5802307160dbc27a402595322a3c16b802314a21e8c4b78bab12ee37244db8a990a8a102c28b87571fd619fc021846101a5008e00183950b9e0572010ca9323560224548401f933a4a4a00dc63907c607a2009c419065a2eac5888ebb089e0c540094017a48e0cb4197843c802b001481c826d206d004e197845c801b05f44ef400987760d6405240078c3e0b9a002c3410007006c00280b50242043400b86fb0006007c1d4801501de1a0400480c10e96047c1928007029e0092004c003000a005400f801700260434010803d000a043405a80ef1d66264c602847f0eae244c4ca89a302061a042ac83a90df61cac192800d0616024400482c7098a22c46ae907f004500262ac8121021a186431480230f6607ac42e88710012124423285b3055e04240ab4021804200140818003002a03bc34085590286007c00986a5016a04343ad82b90ed61da41928eb520fe00b40488043020a003469484f3121a24542108c05117620bc23f886903b500b66ce802381d23da200ac0050042007c0018017002602d40868023002a030401e810d02861d541d48121064a04ac0a780250d061a1446140258e5618942a986fb059e1d543ab8995132620ac408830b12260ba443181dd058e1dc423281a30476210a011c0050026005c001801f02061684010814307521bec35280b50242043415c875f0ed61da400a80c10aa60c940a780070fda1a14138882f00f6100c4348987130221546aa830b17560dcc117884302d600247f08890800f0c940a786250aa61da43b5875f0eb60ba44598993065e09c403d8c3b0806261c4c0830b11a20774163815708ca001c42140158b96159400a4021803e000c00b8013000a02d4086802101de))) (q (q (ReplayFast.packedGroup 6 0xa05fc297000502f62228002816b34c400140b1984e000a053c7e3000502963f480028143221c001409787f2000a04ac7ad0005024e8d28002811f49640014081a47e000a03ed03b000501ee040800280ef00144fe406f98fa000a032cb750005017e586800280bb0d7c001405b86ca000a02cc3610005015e19a800280ab0fc400140518452000a024c221000500ce113800280430e4c001401f872a000a00bc003066a09441fc899e801f0e2c223400b80060e54006833507e20d8406486771d520b6c07191a5002e09f4007800b03ce01243d1896f1756007c154815f20c63464127866f161e174c6a5401780060e54006833507e20d8406486771d520b6c07191a5001e005c0f387a112e225bc5db8bab206e007c25d8529086a12a416785d3161e38e200fc003001a0fc419a835f0c062c6c894875b09be112200bc003001e00341f883350cee46941ca811b014a1e8411e813c801f000c1ca800d066a0fc41b082db01c63aa41a1801703ce0dd41cb8309084a0254007401780060e54006833507e20d8416d80e31d520e8433b806706be121c1a1847502322fbc6b281df22521e84007844b12de129c26884a5082624e200ac757002900461488002801b003400b8e230066005c006837d0466012400f802100aa1e844b8896f00a22edc6028bab0eae006c3aa8fd5002201c43e7838708de29b2008c003009a174c008805306ea010202ac38714d501460248c8903f50106001910d00d208a41af879b025e394401b8ec91a11008602480210f4225c44b78fa5176e30145d5806f014d007e00b804d001a0124019837d010a007c020804f8006079c2228c7d0ba6014c6f283a4803f005c0068049046600cc01087a1009e007c02f4033802e00340198e22809715940584033802e0034024800d06fa005c02680330f4225c44bb896f180a322c5d58233004217ac5138fd50eae313406940338006079c08b401780064594006805d002e1e844b78bab03c200cc0064017805a005c020c7a112e22edc038896f18962eac4bb8b43180a01040258ac3156e28647ea82e308b620ba025c7a112ee2d0c4b78bab18963cd4020ca9915262a3c3b186d30591005e006801706fa00fc3d0896f17561afc1eb403f8006174c11381e7007e019c37b85030a0e121c61386d706c600dc1588050807f000c886803f0f362f8201fc003044e44345f08e8f1a6201a415b83fb1afa088c213401380060e2c19d8073221a49645f089e7002600fa012c05b0ba9005e04d8016803f0e2411e4017801a007c00b87a112de2eac1038679004a0e2452b40258006003400f801706fa1e844b78bab040e19d4113802d00aa0164032806300961bda00fc0410f4225bc5d583a3003e1064012404180060e643d0805d011e015419d896f1756081c33782270dee488c02b804124f608045a8925880bb09dc1d3830080af1e843a080559d2a0f6a027c02112de2eac1c3925280930e1c11f4047871209fa019c38914a10096006892115262a3c234836b1c3500861c38a70802f0e2452d401386760d5c4b48046801b0034118802504ba0e9c00980172166093a00bcb9d0f460c547ea80311026238c416886f10920b243ad888d17ce0cb412e897712de25e46118c8b1622310c77d8df3192608b4247915d047e0134117800501f609a42d082d50df600e413f804301fa3c6c40688070f0e11ec7a6805700f9004e00b824f0f5225c44b788bf17562c4464b8fd500b6409c77d8df3105a01ec43188950025005e5ce8003067639443d48b131925004e196809703ea0a7c16280571a7100460f3838b0ba6028436b926b0409003601987a312e22edc602800d012640e416880770f4625c43128bb70aa613bc0fd400d8f4625bc5d58971180a00443528033001a455c8908cb700260b8c343852904c61752006c0250f4625c45db801100661d543ab800d0fae00841f1803b00e21e8c4b88c0513da00cc3d1896f16222eac00886a51faa005c02480128077000c19d838b0666394401d8d310b920d5c27b40498aa203ca01dc003067639442e9847c802f3f5492380171f8a091a010c0030fae1e8c4b88bb7006600944db8a9100ba02b41998477011a34c2006c7a312de25c445f8c05176e0044352803303d2186401d807100422eac7ea801300b6116c417800d0f6500863d18971176e00cc038896f175630146df80208077000c19d838b066601541e3401180661e944bc8c4312de2eac4b88c050022483c01d84e32242455c2f5867d196e1754294403b800600cc3d289791886004490780c3011e36844b78c4b175625c445f8c05004a02d43aa87570fae00ec54b84fd179e0cec72884e480771e944b78bab12e230147ea83e31d7605643e78ab508de004a008c0330f4a023c4b78bab12e222fc602802502360044271915718ee0122008c003072a459408c80b507b2004403181e317dd004600181a7072a459401d8067009e0d4c5f781df002102d60f483ad196e1064196875b1f2a0912047c971176e024c5bd808e8107000c2e582ec80fb076c06f4033800600cc05d802522ca1e9c4bc8c43241e02d403e81fb22ad01f600180bb015e12242458d3100fa41fc776824280fb02ec0418e2700f9020e001848b221a122469880f10b26020c0348221043a0d7c22184410a4902be00189b10dde) (ReplayFast.packedGroup 6 0x5e00380050016003c0a18103009a0304312806f0dde426423b848f002e024478d8bb91e15006e002800b001e050c05d80910c82020c07740138016001400a826f001e050c01d80ef0206006c06085510316004c7038d551fce0244002801f0182154400e8343019e0bcc03e401d800a002c00f80c10f3a02d40438357027218647ba8d9680370ce41b78027014a02ac05b4015800e00141378135002a187c33a83551d7500560038005026a09bc0818015018218bc00d80ef038a3cec63b401b80160cec19980b5011a0d5c0588063057e071a00ac08b0015004e0038009130e2654012400f8136002a006c6fb00170014003803d000a003403081030ec6003c0a1823700160454077400b800a001c0308103001a003c04280bd028608dc02687630026030400585530c4a073402b8055026a005402f841318d60b2200bc01f009d005600a8059009e03d200ac005000e0304081837d003e024407a804300b608341338883176e0222009c005000e012c0178134801f001c00480050ec60194010802d04de030479a84190c4a07344ca8145198204d47038d4901de0f8472a803f003900360028007007a001c00280610206003c0a18085017a08dc00980ef1e4604d403f8045018201bc0068343010209ca009c00500c2003c0a18237010a02f402687630676004c060800b0052020408c83590a220c8403c824b0332064c0ff809c80170014003800900c208dc081876304de002c79a837d070a264c4cb8999012230146e48da1009e07f409a83130c5e05643fb4013800a008c052809107660e1400580810a21003e0038009000a0184081876300ca00b413780c103763cd44ca8993134635246028e550eaa286400d875712aa207418286e31016003c07781071cc9003e0038009000a0194019802d018206ec030826f1e6a264c3b189951a9239546028a1912aa003c09a8073011e1d5c3aa801b103a0c14371880b00420cec009838b00f603d427f80a2801f001c31781a4801b001400380090ec609bc0dd8f35083226544c98d5513463524602837b1432042450d400b800a09bc0dd9020800300140004009800a0482003c10d000b002c002827f000e09f402387a712de2eac17c8c4b001e0b54006806b1eca03640e0824f105e002414a82a8801b003402a8005001609fc003827d008e1e9c4b78bab001e015c199824f020a34cc24780110552409c209805f01ea0594063809500d20d0c0b683a10959003e005800504fe0b540068277008e1e9c4bb896f16862eac588843903e20c042108065047e08dc1158c2b081e1c2c3ca80b90e01001e002800b008e001c12e827f05aa0034032823f00861ea44bb896f12f2322c5d58c4b18860be406a800f055234643a7874d050220bc3d98015020a0144127401584ba09fc11f8043025a05fc17a400f801a002c13f8009049e01ac0084007800a0034032801719b60ec2002c005001a002c0328e22800b00d4003800b0f4625e4621920f000a1d2c3d18971180a002c00683a914be2ae43aa800e800b001404d800700161e8c4bc8c43241e0054028c00d0aca028201ac005001a015c199809b000e002c3d189791886483c00ac46d002a1d2c53a809f15550056003800b2339003e81c80d900ed001e0028009001a002c3d189791886483c4b78c4b12e230145db83a901ae1d54003801500162ac40358a54800f001406b80090f4625bc625800d001625e4621920f1882001c0698f650eaa026c5d58977191615dc007841307d631c4151904f0ed61a145368aa31026010c46d87831c8d003e02b8055079e017c0368dc3013602bc3a0848902ce1dc2004c00d00ae2c8404b82b5049202fc21740058f4625bc5d5800b001a015c00283d70772002420990fb00aa1a0402f816500a602641a1879c801300143d1896f175625c46028bb7001a0ea41eb841300ca002406d800f1ad218942a9903901b213bc3aa8076801f003400287a312de2eac1eb806512ee2d0c2098009093a00d490e4009801a002c02a80650192017c1698165001212dc07a8099012a05b403f80690742003a004c11905dd00160068057000a1e7400487a30eaa25c46028bb70752019400b805100e20052004c343012e0194128400580121e8c4b88c05176e00341d48065000a01443128553207213bc168807480a31e8c4b78bab156e26fc7378f6505ae0be4210805110b50016006806500121e8c4bc8c431882002c2bb8035010a483c00380a501a2296c55381750eae1d54002407986a601e46ae820109a205b2004c0090aee0cec00687a312f2310c00583a900ca020401482510a220d6404b8619057e483c20682d10eaa01dc056817508ee13ec034816d06a60802004c00d0f4625e4621896f1756002c03280810052144430c920f001239bc55a8dbf06d20bdc42d8ab700a329ac0058a550f4625bc588897716862d346158e550e161b8c40580fd0e0100260068511001600240288eed0165012e2b285cb014e012a00bc00d00ca005a06dc9771686002c52e84af14bd03662a9844c81af004400640d3801639e40c840d1800e29c2040c42305660322028c3bb07660204028806880a7015c19c879c8007014c0014005800a0632067c9b1000500ae0158002819b001422a40cb85b6000a064c6d10005031e19b8002818b431c00140c3874a)) (q (ReplayFast.packedGroup 3 0x1d6c015400b80160044001400d8006015402b8b210f3a169c06280cb08b1000e002800704de10640dd800f002a004c00d80c10aa6040c00b8e0713460c2c00681e7003e000c0779053206e03ec3604003800a09bc00980150036030420c81030aa606ec00b830b000600360028007001a002420c80171aaa381c3128553001e050c3958091070a40dc2be8efb015211ec117842c802f001c0048987132a0c5401885d4800700140058015002609bc00d8017001e01342e981e7003e00e4001810f0ee2010400e80190092033c05a805d12e6488c281843f0e8a0ac401b401d8016019c0878771001e030c76884d90499) (q (ReplayFast.packedGroup 1 0x14001805700aa0034077800b0d02156400780c10c4a033470389a31a5a024400f91e700b1003e002800b001a03bc00180930122041419882ab0826) (ReplayFast.packedGroup 0 0x8009000e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471399 : (runProg 6 (evenMask 217) (s2471399,get4 s2471399 0) p2471399).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z541 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z764 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h32 h44 h52 h54 h56 h58 h59 h63 h64 h91 h96 h100 h113 h114 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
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
  have u50 := (R u114 Z2541 114)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471399 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3311 u120 120) u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z824 65),Z3961,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1517,Z2306⟩,⟨⟨(R u71 Z303 71),Z3508,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z4053,Z996,Z996⟩,(R Z1716 u50 50),(R u63 Z2394 63)⟩,⟨⟨(R u27 Z480 27),Z3708,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u71 Z1148 71),(R u70 Z1940 70),Z2610⟩,⟨⟨(R u6 Z647 6),Z3873,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u27 Z1378 27),(R (R Z2141 u44 44) u58 58),(R (R Z2857 u120 120) u127 127)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3351,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u114 Z880 114),Z3983,(R u114 Z880 114),(R u114 Z880 114)⟩,(R u63 (R u27 Z1553 27) 63),Z2333⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3548,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1028 u5 5),(R Z4102 u100 100),(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1769,(R Z2433 u127 127)⟩,⟨⟨Z530,Z3746,Z530,Z530⟩,(R Z1212 u120 120),(R u71 Z1988 71),(R u114 Z2675 114)⟩,⟨⟨Z682,Z3897,Z682,Z682⟩,(R u96 Z1419 96),Z2170,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z141,Z3401,Z141,Z141⟩,⟨Z921,Z4005,Z921,Z921⟩,(R u96 Z1630 96),Z2354⟩,⟨⟨(R u65 Z409 65),Z3593,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1057,Z4124,Z1057,Z1057⟩,(R (R Z1824 u44 44) u52 52),Z2468⟩,⟨⟨Z575,Z3784,Z575,Z575⟩,Z1269,(R u56 Z2023 56),(R (R (R Z2747 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z721 71),Z3918,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1459,Z2218,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z972,Z4029,Z972,Z972⟩,(R u1 Z1655 1),Z2374⟩,⟨⟨Z448,Z3645,Z448,Z448⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,Z1892,(R u57 Z2499 57)⟩,⟨⟨Z612,Z3833,Z612,Z612⟩,(R Z1318 u122 122),(R u57 Z2083 57),(R u56 Z2810 56)⟩,⟨⟨(R u96 Z775 96),Z3941,(R u96 Z775 96),(R u96 Z775 96)⟩,Z1490,(R Z2271 u100 100),(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z835 65),Z3967,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1522 96),Z2315⟩,⟨⟨(R u71 Z311 71),Z3514,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1001,Z4058,Z1001,Z1001⟩,(R u114 Z1727 114),(R u63 Z2401 63)⟩,⟨⟨(R u27 Z493 27),Z3715,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u71 Z1155 71),(R Z1952 u118 118),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u6 Z653 6),Z3877,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u27 Z1385 27),Z2145,(R u56 (R u54 Z2875 54) 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3372,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u114 Z889 114),(R Z3991 u100 100),(R u114 Z889 114),(R u114 Z889 114)⟩,(R u96 Z1614 96),Z2337⟩,⟨⟨(R u1 Z376 1),Z3566,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1035,(R Z4107 u100 100),Z1035,Z1035⟩,Z1786,Z2439⟩,⟨⟨(R Z550 u44 44),Z3757,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u57 Z1225 57),(R u71 Z1997 71),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u7 Z694 7),Z3902,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1428,Z2188,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩⟩,⟨⟨⟨Z164,Z3417,Z164,Z164⟩,⟨Z937,Z4011,Z937,Z937⟩,(R u96 Z1634 96),Z2359⟩,⟨⟨Z421,Z3599,Z421,Z421⟩,⟨(R u6 Z1069 6),Z4130,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1866,Z2475⟩,⟨⟨Z579,Z3791,Z579,Z579⟩,Z1286,Z2039,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u71 Z729 71),Z3922,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1466,(R Z2222 u123 123),(R u63 (R u57 Z3118 57) 63)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3469,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R Z976 u52 52),(R Z4036 u100 100),(R Z976 u52 52),(R Z976 u52 52)⟩,(R u65 Z1670 65),Z2379⟩,⟨⟨Z457,Z3654,Z457,Z457⟩,(R u7 Z1120 7),Z1905,(R u57 Z2506 57)⟩,⟨⟨Z619,Z3840,Z619,Z619⟩,(R u27 Z1327 27),(R u121 Z2098 121),(R u63 (R u56 Z2814 56) 63)⟩,⟨⟨Z787,Z3945,Z787,Z787⟩,(R Z1502 u32 32),Z2276,(R u63 Z3226 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3327,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z856,Z3973,Z856,Z856⟩,Z1532,(R Z2325 u125 125)⟩,⟨⟨Z315,Z3521,Z315,Z315⟩,⟨Z1006,Z4079,Z1006,Z1006⟩,Z1748,Z2412⟩,⟨⟨Z513,Z3721,Z513,Z513⟩,(R u56 Z1167 56),(R u7 Z1967 7),Z2627⟩,⟨⟨(R u70 Z667 70),Z3881,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1395,Z2156,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3378,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z902,Z3995,Z902,Z902⟩,(R u96 Z1620 96),Z2342⟩,⟨⟨(R u1 Z386 1),Z3572,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1043,Z4113,Z1043,Z1043⟩,(R Z1796 u100 100),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z554,Z3761,Z554,Z554⟩,(R u57 (R u27 Z1232 27) 57),(R u71 Z2003 71),(R u54 Z2704 54)⟩,⟨⟨(R u7 Z701 7),Z3906,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1450,(R (R Z2195 u44 44) u59 59),Z3098⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3432,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z4018,(R Z949 u91 91),(R Z949 u91 91)⟩,(R u96 Z1638 96),Z2363⟩,⟨⟨Z431,Z3620,Z431,Z431⟩,⟨(R u54 (R u6 Z1077 6) 54),Z4137,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1879,Z2479⟩,⟨⟨Z592,Z3816,Z592,Z592⟩,(R Z1294 u58 58),(R u57 Z2067 57),(R u54 Z2761 54)⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,(R Z1477 u125 125),Z2255,Z3158⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3477,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z983,Z4040,Z983,Z983⟩,(R u65 Z1681 65),Z2383⟩,⟨⟨Z466,Z3661,Z466,Z466⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R (R (R u114 (R Z2589 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3859,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1339 27),(R u121 Z2106 121),(R u63 Z2821 63)⟩,⟨⟨(R u1 Z800 1),Z3951,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1508 96),Z2294,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3335,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3979,Z873,Z873⟩,(R u63 (R u27 Z1547 27) 63),Z2329⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3543,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1019,Z4084,Z1019,Z1019⟩,Z1754,Z2421⟩,⟨⟨(R Z526 u91 91),Z3735,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1190,(R u7 Z1974 7),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z674 70),Z3885,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R Z2166 u122 122),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3385,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z909 27),Z3999,(R u27 Z909 27),(R u27 Z909 27)⟩,(R u96 Z1626 96),Z2348⟩,⟨⟨(R u65 Z402 65),Z3578,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R Z1820 u44 44) u52 52),Z2462⟩,⟨⟨Z560,Z3767,Z560,Z560⟩,(R u121 Z1252 121),Z2016,Z2712⟩,⟨⟨Z709,Z3912,Z709,Z709⟩,Z1454,Z2203,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3437,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z956,Z4023,Z956,Z956⟩,(R u1 Z1647 1),Z2368⟩,⟨⟨Z440,Z3635,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4144,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1884,Z2484⟩,⟨⟨(R Z602 u5 5),Z3828,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1303,(R u57 Z2076 57),(R u54 (R Z2778 u50 50) 54)⟩,⟨⟨(R Z760 u32 32),Z3934,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1481,Z2262,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3491,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z990,Z4046,Z990,Z990⟩,Z1694,(R u63 Z2388 63)⟩,⟨⟨Z473,Z3690,Z473,Z473⟩,(R u71 Z1139 71),(R u54 (R u6 Z1924 6) 54),(R (R (R u114 Z2593 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3863,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u27 Z1347 27) u59 59),Z2124,Z2845⟩,⟨⟨(R u1 Z808 1),Z3957,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1512,Z2301,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3317,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z826 65),Z3962,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1518 96),Z2309⟩,⟨⟨(R u71 Z308 71),Z3509,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z998,Z4054,Z998,Z998⟩,(R Z1718 u50 50),(R u63 Z2396 63)⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,(R u71 Z1150 71),(R u70 Z1944 70),Z2613⟩,⟨⟨(R u6 Z648 6),Z3874,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u27 Z1379 27),(R Z2142 u58 58),(R u56 (R u54 Z2862 54) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3984,Z882,Z882⟩,(R u96 Z1562 96),Z2334⟩,⟨⟨Z368,Z3550,Z368,Z368⟩,⟨(R Z1029 u5 5),(R Z4103 u100 100),(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1772,(R Z2434 u127 127)⟩,⟨⟨Z532,Z3749,Z532,Z532⟩,Z1216,(R u71 Z1991 71),(R u114 Z2677 114)⟩,⟨⟨Z686,Z3899,Z686,Z686⟩,(R u96 Z1420 96),Z2181,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z161,Z3410,Z161,Z161⟩,⟨Z925,Z4006,Z925,Z925⟩,(R u96 Z1631 96),Z2356⟩,⟨⟨(R u65 Z411 65),Z3595,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z4126,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R Z1825 u44 44) u52 52),Z2471⟩,⟨⟨Z576,Z3786,Z576,Z576⟩,Z1274,(R u56 Z2025 56),(R (R (R Z2748 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z723 71),Z3919,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1460,(R Z2219 u123 123),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3446,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z973 u52 52),Z4030,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u1 Z1656 1),Z2376⟩,⟨⟨Z450,Z3651,Z450,Z450⟩,⟨(R u7 Z1113 7),Z4159,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1895,(R u57 Z2502 57)⟩,⟨⟨Z613,Z3835,Z613,Z613⟩,(R Z1319 u122 122),Z2086,(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u96 Z777 96),Z3942,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1491,(R Z2273 u100 100),(R (R Z3208 u118 118) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3321,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z840 u113 113),Z3968,(R Z840 u113 113),(R Z840 u113 113)⟩,(R u96 Z1523 96),Z2317⟩,⟨⟨(R u71 Z312 71),Z3515,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1002,Z4060,Z1002,Z1002⟩,(R u114 Z1736 114),Z2404⟩,⟨⟨Z496,Z3716,Z496,Z496⟩,(R u71 Z1156 71),Z1958,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z656,Z3878,Z656,Z656⟩,Z1389,Z2148,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3373,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,(R Z3992 u100 100),Z892,Z892⟩,(R u96 Z1616 96),Z2339⟩,⟨⟨(R u1 Z377 1),Z3568,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1037,(R Z4108 u100 100),Z1037,Z1037⟩,Z1789,Z2444⟩,⟨⟨(R Z551 u44 44),Z3758,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u57 Z1226 57),(R u71 Z1999 71),Z2700⟩,⟨⟨(R u7 Z695 7),Z3903,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R (R Z2191 u44 44) u59 59),Z3095⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3424,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z945 u91 91),Z4012,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1635 96),Z2360⟩,⟨⟨Z424,Z3602,Z424,Z424⟩,⟨(R u54 (R u6 Z1073 6) 54),Z4132,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1869,Z2476⟩,⟨⟨Z580,Z3792,Z580,Z580⟩,(R Z1291 u58 58),(R (R Z2060 u100 100) u120 120),(R u56 (R u54 Z2755 54) 56)⟩,⟨⟨(R u71 Z730 71),Z3923,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1468,Z2250,(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3470,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z977 u52 52),Z4037,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u65 Z1673 65),Z2380⟩,⟨⟨Z459,Z3656,Z459,Z459⟩,(R u7 Z1122 7),(R u6 Z1909 6),(R Z2511 u50 50)⟩,⟨⟨Z622,Z3841,Z622,Z622⟩,(R u27 Z1328 27),(R u121 Z2100 121),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z792,Z3946,Z792,Z792⟩,(R Z1503 u32 32),Z2277,(R u63 Z3227 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3328,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z868 u50 50),Z3974,(R Z868 u50 50),(R Z868 u50 50)⟩,Z1534,(R Z2326 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3522,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1009,Z4080,Z1009,Z1009⟩,Z1749,Z2413⟩,⟨⟨(R Z521 u91 91),Z3722,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u56 Z1170 56),(R u7 Z1968 7),Z2630⟩,⟨⟨(R u70 Z668 70),Z3882,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u96 Z1412 96),Z2158,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3380,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u27 Z903 27),Z3996,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1622 96),Z2343⟩,⟨⟨Z391,Z3574,Z391,Z391⟩,⟨Z1045,Z4114,Z1045,Z1045⟩,(R Z1797 u100 100),(R Z2459 u64 64)⟩,⟨⟨Z555,Z3762,Z555,Z555⟩,(R u57 Z1235 57),(R u71 Z2004 71),(R u54 Z2706 54)⟩,⟨⟨(R u7 Z703 7),Z3907,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1451,(R Z2196 u59 59),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3433,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),(R Z4020 u100 100),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u96 Z1639 96),Z2365⟩,⟨⟨Z433,Z3621,Z433,Z433⟩,⟨(R u70 Z1086 70),Z4138,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,Z2480⟩,⟨⟨Z596,Z3823,Z596,Z596⟩,(R Z1295 u58 58),(R u57 Z2070 57),(R u54 Z2762 54)⟩,⟨⟨Z743,Z3929,Z743,Z743⟩,(R Z1478 u125 125),Z2256,(R u54 Z3166 54)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3486,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z984,Z4042,Z984,Z984⟩,(R u65 Z1684 65),Z2384⟩,⟨⟨Z468,Z3663,Z468,Z468⟩,(R u7 Z1129 7),(R u6 Z1920 6),(R (R u114 (R Z2590 u113 113) 114) u118 118)⟩,⟨⟨(R Z631 u69 69),Z3860,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R u27 Z1344 27) u59 59),(R u121 Z2107 121),(R u63 Z2823 63)⟩,⟨⟨(R u1 Z802 1),Z3952,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1509 96),Z2297,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u114 Z875 114),Z3980,(R u114 Z875 114),(R u114 Z875 114)⟩,(R u63 Z1549 63),Z2330⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3545,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1022,Z4085,Z1022,Z1022⟩,Z1760,(R Z2429 u127 127)⟩,⟨⟨Z527,Z3737,Z527,Z527⟩,(R u96 Z1191 96),(R u7 Z1976 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3886,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R Z2167 u122 122),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3386,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,Z4000,Z911,Z911⟩,(R u96 Z1627 96),Z2350⟩,⟨⟨(R u65 Z403 65),Z3579,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z4120,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1821 u44 44),Z2464⟩,⟨⟨Z563,Z3769,Z563,Z563⟩,(R u121 Z1260 121),(R u56 Z2017 56),Z2713⟩,⟨⟨(R u71 Z714 71),(R Z3915 u100 100),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,Z2205,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3439,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z957,Z4024,Z957,Z957⟩,(R u1 Z1649 1),Z2369⟩,⟨⟨Z442,Z3641,Z442,Z442⟩,⟨(R u70 Z1097 70),Z4145,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1886,Z2485⟩,⟨⟨(R Z604 u5 5),Z3829,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1309,(R u57 Z2078 57),Z2806⟩,⟨⟨(R Z763 u32 32),Z3935,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1486,Z2265,Z3200⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3495,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z992,Z4049,Z992,Z992⟩,Z1695,Z2389⟩,⟨⟨Z474,Z3697,Z474,Z474⟩,(R u71 Z1142 71),(R u54 (R u6 Z1925 6) 54),Z2594⟩,⟨⟨(R u6 Z641 6),Z3864,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R u27 Z1348 27) u59 59),Z2135,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨(R u1 Z811 1),Z3958,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1513,Z2302,(R u96 Z3303 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3963,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1519 96),Z2311⟩,⟨⟨(R u71 Z309 71),Z3510,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z999,Z4055,Z999,Z999⟩,Z1724,(R u63 Z2398 63)⟩,⟨⟨(R u27 Z484 27),Z3712,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u71 Z1152 71),(R u70 Z1946 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u6 Z650 6),Z3875,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u27 Z1383 27),(R (R Z2143 u44 44) u58 58),(R u56 (R u54 Z2863 54) 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3353,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u114 Z884 114),Z3987,(R u114 Z884 114),(R u114 Z884 114)⟩,(R u96 Z1563 96),Z2335⟩,⟨⟨(R u1 Z370 1),Z3563,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1032,(R Z4104 u100 100),Z1032,Z1032⟩,Z1783,Z2435⟩,⟨⟨Z533,Z3754,Z533,Z533⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z1993 71),Z2682⟩,⟨⟨(R u7 Z688 7),Z3900,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1421,Z2183,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨Z162,Z3413,Z162,Z162⟩,⟨Z928,Z4009,Z928,Z928⟩,(R u96 Z1632 96),Z2357⟩,⟨⟨(R u65 Z412 65),Z3596,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1065 6),Z4127,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1852,Z2472⟩,⟨⟨Z577,Z3787,Z577,Z577⟩,Z1275,(R u56 Z2028 56),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u71 Z726 71),Z3920,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1462,(R Z2220 u123 123),(R u63 (R u57 Z3116 57) 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3452,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z974 u52 52),Z4032,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u1 Z1659 1),Z2377⟩,⟨⟨Z451,Z3652,Z451,Z451⟩,⟨(R u7 Z1116 7),Z4160,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1900 u69 69),(R u57 Z2503 57)⟩,⟨⟨Z616,Z3837,Z616,Z616⟩,(R Z1320 u122 122),(R u121 Z2093 121),(R u56 Z2812 56)⟩,⟨⟨(R u96 Z781 96),Z3943,(R u96 Z781 96),(R u96 Z781 96)⟩,Z1499,(R Z2274 u100 100),(R (R (R Z3209 u118 118) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3323,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z845,Z3969,Z845,Z845⟩,Z1525,Z2320⟩,⟨⟨(R u71 Z313 71),Z3517,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1003,Z4061,Z1003,Z1003⟩,(R Z1741 u100 100),Z2409⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,Z1158,(R u7 Z1962 7),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3879,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1390,Z2150,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3375,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z898,Z3993,Z898,Z898⟩,(R u96 Z1617 96),Z2340⟩,⟨⟨(R u1 Z379 1),Z3569,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1039,(R Z4110 u100 100),Z1039,Z1039⟩,(R Z1794 u100 100),Z2450⟩,⟨⟨(R Z552 u44 44),Z3759,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u57 (R u27 Z1229 27) 57),(R u71 Z2000 71),(R u54 Z2701 54)⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,(R (R Z2193 u44 44) u59 59),Z3096⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3425,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z947,Z4015,Z947,Z947⟩,(R u96 Z1636 96),Z2361⟩,⟨⟨Z425,Z3603,Z425,Z425⟩,⟨(R u6 Z1074 6),Z4134,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1874 u5 5),Z2477⟩,⟨⟨Z583,Z3803,Z583,Z583⟩,(R Z1292 u58 58),(R (R Z2063 u100 100) u120 120),(R u56 (R u54 Z2756 54) 56)⟩,⟨⟨(R u71 Z732 71),Z3924,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1471,Z2252,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3471,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z979,Z4038,Z979,Z979⟩,(R u65 Z1675 65),Z2381⟩,⟨⟨Z460,Z3658,Z460,Z460⟩,(R u7 Z1124 7),(R u6 Z1912 6),(R u114 Z2583 114)⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,(R u27 Z1334 27),(R u121 Z2102 121),(R u63 Z2817 63)⟩,⟨⟨(R u1 Z795 1),Z3947,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1504 u32 32),Z2280,(R u63 Z3231 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z870 u50 50),Z3975,(R Z870 u50 50),(R Z870 u50 50)⟩,(R u27 Z1545 27),(R Z2327 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3524,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1013,Z4081,Z1013,Z1013⟩,Z1751,Z2415⟩,⟨⟨(R Z524 u91 91),Z3724,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u56 Z1176 56),(R u7 Z1971 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z670 70),Z3883,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u96 Z1413 96),Z2161,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3382,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z905,Z3997,Z905,Z905⟩,(R u96 Z1623 96),Z2345⟩,⟨⟨(R u65 Z396 65),Z3575,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4115,Z1048,Z1048⟩,Z1800,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z556,Z3763,Z556,Z556⟩,(R u121 Z1249 121),Z2005,(R u54 Z2707 54)⟩,⟨⟨(R u7 Z704 7),Z3908,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1452,Z2198,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3434,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z951,Z4021,Z951,Z951⟩,Z1640,Z2366⟩,⟨⟨Z434,Z3632,Z434,Z434⟩,⟨(R u70 Z1089 70),Z4141,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,Z2482⟩,⟨⟨Z599,Z3826,Z599,Z599⟩,Z1297,(R u57 Z2072 57),(R u56 (R u54 Z2767 54) 56)⟩,⟨⟨Z746,Z3930,Z746,Z746⟩,(R Z1479 u125 125),Z2259,Z3168⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3488,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z986,Z4043,Z986,Z986⟩,(R Z1687 u113 113),(R u63 Z2385 63)⟩,⟨⟨Z469,Z3670,Z469,Z469⟩,(R u7 Z1130 7),(R u54 (R u6 Z1921 6) 54),(R (R u114 (R Z2591 u113 113) 114) u122 122)⟩,⟨⟨Z633,Z3861,Z633,Z633⟩,(R (R u27 Z1345 27) u59 59),(R u121 Z2109 121),(R u63 Z2824 63)⟩,⟨⟨(R u1 Z804 1),(R Z3955 u100 100),(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1510 96),Z2299,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z876,Z3981,Z876,Z876⟩,(R u63 Z1550 63),Z2331⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3546,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1025 u5 5),Z4087,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1763,(R Z2431 u127 127)⟩,⟨⟨Z528,Z3739,Z528,Z528⟩,(R u96 Z1194 96),(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3895,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,(R Z2168 u122 122),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3388,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z913 27),Z4003,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1628 96),Z2351⟩,⟨⟨(R u65 Z405 65),Z3589,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z4121,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1822 u52 52),Z2465⟩,⟨⟨Z566,Z3773,Z566,Z566⟩,(R u121 Z1261 121),(R u56 Z2019 56),Z2726⟩,⟨⟨(R u71 Z717 71),(R Z3916 u100 100),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1456,Z2214,(R u63 (R u57 Z3106 57) 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3441,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z959,Z4026,Z959,Z959⟩,(R u1 Z1650 1),Z2371⟩,⟨⟨Z443,Z3642,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4153,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1889,Z2486⟩,⟨⟨Z609,Z3830,Z609,Z609⟩,Z1312,(R u57 Z2080 57),(R u56 Z2807 56)⟩,⟨⟨(R Z764 u32 32),Z3936,(R Z764 u32 32),(R Z764 u32 32)⟩,Z1487,Z2268,(R (R (R Z3205 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3501,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z993,(R Z4051 u100 100),Z993,Z993⟩,Z1698,(R u63 Z2390 63)⟩,⟨⟨(R u27 Z477 27),Z3701,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u71 Z1144 71),(R u70 Z1935 70),Z2606⟩,⟨⟨(R u6 Z642 6),Z3866,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1375,(R (R Z2138 u44 44) u58 58),(R (R Z2854 u120 120) u127 127)⟩,⟨⟨Z814,Z3959,Z814,Z814⟩,Z1514,Z2303,(R u96 Z3306 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z832 65),Z3964,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1520 96),Z2313⟩,⟨⟨(R u71 Z310 71),Z3512,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1000,Z4057,Z1000,Z1000⟩,(R u114 Z1725 114),(R u63 Z2399 63)⟩,⟨⟨(R u27 Z490 27),Z3713,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u71 Z1153 71),(R u70 Z1949 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u6 Z651 6),Z3876,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u27 Z1384 27),Z2144,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3357,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u114 Z886 114),Z3988,(R u114 Z886 114),(R u114 Z886 114)⟩,(R (R Z1586 u91 91) u127 127),Z2336⟩,⟨⟨(R u1 Z373 1),Z3564,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1034,(R Z4105 u100 100),Z1034,Z1034⟩,Z1784,Z2437⟩,⟨⟨Z541,Z3756,Z541,Z541⟩,(R u57 Z1223 57),(R u71 Z1994 71),(R u114 Z2688 114)⟩,⟨⟨(R u7 Z691 7),Z3901,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1425 u91 91),Z2185,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨Z163,Z3415,Z163,Z163⟩,⟨Z931,Z4010,Z931,Z931⟩,(R u96 Z1633 96),Z2358⟩,⟨⟨Z417,Z3598,Z417,Z417⟩,⟨(R u54 (R u6 Z1067 6) 54),Z4129,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1860,Z2473⟩,⟨⟨Z578,Z3789,Z578,Z578⟩,Z1281,Z2033,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩,⟨⟨(R u71 Z727 71),Z3921,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1465,(R Z2221 u123 123),(R u63 (R u57 Z3117 57) 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3463,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R Z975 u52 52),Z4034,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1661,Z2378⟩,⟨⟨Z454,Z3653,Z454,Z454⟩,⟨(R u7 Z1118 7),Z4165,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1901 u69 69),(R u57 Z2505 57)⟩,⟨⟨Z618,Z3839,Z618,Z618⟩,(R Z1321 u122 122),(R u121 Z2096 121),(R u56 Z2813 56)⟩,⟨⟨(R u96 Z784 96),Z3944,(R u96 Z784 96),(R u96 Z784 96)⟩,Z1500,(R Z2275 u100 100),(R (R Z3210 u118 118) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z847,Z3970,Z847,Z847⟩,Z1526,(R Z2323 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3519,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1004,(R Z4078 u100 100),Z1004,Z1004⟩,Z1746,Z2410⟩,⟨⟨Z507,Z3719,Z507,Z507⟩,Z1163,(R u7 Z1965 7),Z2626⟩,⟨⟨(R u70 Z664 70),Z3880,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1391,Z2154,(R u57 Z2924 57)⟩⟩,⟨⟨⟨Z88,Z3376,Z88,Z88⟩,⟨(R u27 Z900 27),Z3994,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1619 96),Z2341⟩,⟨⟨(R u1 Z383 1),Z3570,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1041,(R Z4111 u100 100),Z1041,Z1041⟩,(R Z1795 u100 100),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z553 u44 44),Z3760,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u57 (R u27 Z1231 27) 57),(R u71 Z2002 71),(R u54 Z2703 54)⟩,⟨⟨(R u7 Z700 7),Z3905,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,(R (R Z2194 u44 44) u59 59),Z3097⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3427,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u91 91),Z4016,(R Z948 u91 91),(R Z948 u91 91)⟩,(R u96 Z1637 96),Z2362⟩,⟨⟨Z427,Z3613,Z427,Z427⟩,⟨(R u54 (R u6 Z1076 6) 54),Z4135,(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,(R Z1875 u5 5),Z2478⟩,⟨⟨Z590,Z3810,Z590,Z590⟩,(R Z1293 u58 58),Z2064,(R u56 (R u54 Z2757 54) 56)⟩,⟨⟨Z735,Z3927,Z735,Z735⟩,(R Z1476 u125 125),Z2253,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3472,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z4039,Z981,Z981⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨Z463,Z3660,Z463,Z463⟩,(R u7 Z1126 7),(R u54 (R u6 Z1915 6) 54),(R (R (R u114 (R Z2588 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3858,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1336 27),(R u121 Z2104 121),(R u63 Z2820 63)⟩,⟨⟨(R u1 Z798 1),Z3948,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1505 u32 32),Z2283,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3333,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3976,Z872,Z872⟩,(R u27 Z1546 27),(R Z2328 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3540,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1015,Z4082,Z1015,Z1015⟩,Z1752,Z2419⟩,⟨⟨(R Z525 u91 91),Z3733,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1184 u32 32),(R u7 Z1973 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z673 70),Z3884,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u96 Z1414 96),(R Z2164 u122 122),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3384,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u27 Z907 27),Z3998,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1625 96),Z2346⟩,⟨⟨(R u65 Z399 65),Z3577,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4117,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1803,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z557,Z3765,Z557,Z557⟩,(R u121 Z1251 121),Z2011,(R u54 Z2710 54)⟩,⟨⟨(R u7 Z706 7),Z3911,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1453,Z2201,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3436,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4022,Z954,Z954⟩,(R u1 Z1644 1),Z2367⟩,⟨⟨Z437,Z3633,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4142,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,Z2483⟩,⟨⟨(R Z601 u5 5),Z3827,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1300,(R u57 Z2074 57),(R u56 (R u54 Z2768 54) 56)⟩,⟨⟨Z752,Z3933,Z752,Z752⟩,(R Z1480 u125 125),Z2261,(R u54 Z3178 54)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3489,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z987,Z4045,Z987,Z987⟩,Z1693,Z2387⟩,⟨⟨Z472,Z3689,Z472,Z472⟩,Z1132,(R u6 Z1923 6),(R (R (R u114 (R Z2592 u113 113) 114) u118 118) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3862,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R u27 Z1346 27) u59 59),Z2117,Z2844⟩,⟨⟨(R u1 Z806 1),(R Z3956 u100 100),(R u1 Z806 1),(R u1 Z806 1)⟩,(R u96 Z1511 96),Z2300,(R u63 (R Z3237 u59 59) 63)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3341,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u114 Z878 114),Z3982,(R u114 Z878 114),(R u114 Z878 114)⟩,(R u63 (R u27 Z1552 27) 63),Z2332⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3547,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1768,(R Z2432 u127 127)⟩,⟨⟨Z529,Z3743,Z529,Z529⟩,(R u96 Z1200 96),(R u7 Z1978 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u70 Z679 70),Z3896,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1418 96),(R Z2169 u122 122),Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3390,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z916 27),Z4004,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1629 96),Z2353⟩,⟨⟨(R u65 Z408 65),Z3591,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1056 u69 69),Z4123,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R (R Z1823 u44 44) u52 52),Z2467⟩,⟨⟨Z574,Z3774,Z574,Z574⟩,(R Z1263 u91 91),Z2022,Z2742⟩,⟨⟨(R u71 Z720 71),Z3917,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R Z2217 u123 123),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3443,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z4027,Z963,Z963⟩,(R u1 Z1653 1),Z2372⟩,⟨⟨Z446,Z3644,Z446,Z446⟩,⟨(R Z1105 u118 118),Z4155,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1890,Z2487⟩,⟨⟨Z610,Z3831,Z610,Z610⟩,(R Z1317 u122 122),(R u57 Z2081 57),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u96 Z771 96),Z3940,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1488,(R Z2270 u100 100),(R (R (R Z3206 u118 118) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3505,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z4052,Z995,Z995⟩,Z1704,(R u63 Z2392 63)⟩,⟨⟨Z478,Z3707,Z478,Z478⟩,(R u71 Z1146 71),(R u70 Z1938 70),Z2607⟩,⟨⟨(R u6 Z644 6),Z3868,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u27 Z1377 27),(R (R Z2140 u44 44) u58 58),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨(R u65 Z821 65),Z3960,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1516,Z2304,(R u96 Z3309 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471399 ok2471399)
