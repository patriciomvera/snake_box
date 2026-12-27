import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2314682 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3285391) (lf 155653) (lf 155653)) (node (lf 6778298403) (lf 14630469639) (lf 6778298403) (lf 6778298403)) (lf 6644359235) (lf 105785658223678075989245982)) (node (node (lf 647199) (lf 3522857) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 131953878499386) (lf 1417261) (lf 1417261)) (lf 1044953874766004360) (lf 1612345298024710182)) (node (node (lf 118207768879251) (lf 3408215) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 12396716465226540220432) (lf 16980484325)) (node (node (lf 10805813397) (lf 3506553) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 51133398278171) (lf 811059))) (node (node (node (lf 1597603) (lf 3244301) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 11274616849) (lf 56628003282983) (lf 56628003282983)) (lf 11953940561512599404548) (lf 6241787937)) (node (node (lf 401425) (lf 3473717) (lf 401425) (lf 401425)) (node (lf 11879686309) (lf 136353804124246) (lf 11879686309) (lf 11879686309)) (lf 1679437) (lf 128108608659625)) (node (node (lf 10330428896601853558792) (lf 3318163) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1387139474911428628) (lf 51132995624981) (lf 69826572574799)) (node (node (lf 6375858207) (lf 3506559) (lf 6375858207) (lf 6375858207)) (lf 499757) (lf 122060489179290) (lf 140754200363192))) (node (node (node (lf 1122439) (lf 3211543) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 16643981329) (lf 26940786647049) (lf 26940786647049)) (lf 12027736546106338197510) (lf 15369789603)) (node (node (lf 10134659219) (lf 3522881) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 138553901154406) (lf 7449468967) (lf 7449468967)) (lf 14832771277) (lf 16712016041)) (node (node (lf 50031738740763) (lf 3408231) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 120960574849172) (lf 16040911055)) (node (node (lf 270367) (lf 14227767301) (lf 270367) (lf 270367)) (lf 8523341883) (lf 68725718556749) (lf 139104060407996))) (node (node (node (lf 9887797121271134814212) (lf 3359011) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1400875) (lf 139648178307096) (lf 1400875) (lf 1400875)) (lf 15638077639) (lf 130307766132963)) (node (node (lf 5704491029) (lf 3260747) (lf 5704491029) (lf 5704491029)) (lf 62125695688745) (lf 14027448523) (lf 130857051963562)) (node (node (lf 981886983818403986) (lf 3457393) (lf 981886983818403986) (lf 981886983818403986)) (lf 1531963) (lf 999917878962077846) (lf 1657386792527724592)) (node (node (lf 6644129827) (lf 17046683653) (lf 6644129827) (lf 6644129827)) (lf 4228325409) (lf 6376087639) (lf 140203706269886)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 15435874311) (lf 6778363941) (lf 6778363941)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 1433745) (lf 3260715) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 117661971955796) (lf 7315234859) (lf 7315234859)) (lf 1486230763086635074) (lf 128108608413863)) (node (node (lf 10671546515) (lf 3539287) (lf 10671546515) (lf 10671546515)) (lf 1466531) (lf 1080978823360118928) (lf 16980484269)) (node (node (lf 14832607389) (lf 3375485) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 12765570287955625000986) (lf 1851570))) (node (node (node (lf 172037) (lf 3162383) (lf 172037) (lf 172037)) (node (lf 11342766243) (lf 14227767313) (lf 11342766243) (lf 11342766243)) (lf 125908377182403) (lf 193520355377184)) (node (node (lf 1450129) (lf 3391803) (lf 1450129) (lf 1450129)) (node (lf 15906218149) (lf 126458467762266) (lf 15906218149) (lf 15906218149)) (lf 5436448837) (lf 16712016103)) (node (node (lf 119307817394327) (lf 3473761) (lf 119307817394327) (lf 119307817394327)) (lf 12416606375) (lf 1531274456545771540) (lf 13503521126143398363182)) (node (node (lf 12819112095) (lf 1089543) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 8389369947) (lf 1153058409375531192))) (node (node (node (lf 1122313) (lf 3375385) (lf 1122313) (lf 1122313)) (node (lf 10920724715757726105608) (lf 17046683665) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 14430101703) (lf 1859779)) (node (node (lf 12013723795) (lf 3490115) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 139654083887216) (lf 11879702695) (lf 11879702695)) (lf 15906611405) (lf 16040960171)) (node (node (lf 87421711769747) (lf 3539303) (lf 87421711769747) (lf 87421711769747)) (lf 3825541145) (lf 1540282755446358086) (lf 140203773452495)) (node (node (lf 270361) (lf 14630469637) (lf 270361) (lf 270361)) (lf 69823216705567) (lf 139103053766869) (lf 210015244632158))) (node (node (node (lf 1286277) (lf 3195173) (lf 1286277) (lf 1286277)) (node (lf 1342097980676988962) (lf 119858042454056) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14564335813) (lf 128108474179749)) (node (node (lf 117108525670547) (lf 3211601) (lf 117108525670547) (lf 117108525670547)) (lf 7583703085) (lf 13893198023) (lf 62129722662957)) (node (node (lf 6241361947) (lf 3359091) (lf 6241361947) (lf 6241361947)) (lf 94902964506261946789871642) (lf 119311441764505) (lf 141303419347177)) (node (node (lf 12013838499) (lf 1105937) (lf 12013838499) (lf 12013838499)) (lf 1441185969646010416) (lf 6376054863) (lf 141304224751857)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 16643981319) (lf 125905692565667) (lf 125905692565667)) (lf 15235375299) (lf 1144036915530088654)) (node (node (lf 1695879) (lf 3178801) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 131955623329876) (lf 4094009381) (lf 4094009381)) (lf 120410282221763) (lf 1071984270166999238)) (node (node (lf 7895918115861830975622) (lf 3473755) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3825623061) (lf 5704933395) (lf 139104396091565)) (node (node (lf 2214846487) (lf 3473789) (lf 2214846487) (lf 2214846487)) (lf 1548349) (lf 122610379350219) (lf 25233924152))) (node (node (node (lf 1220741) (lf 3293455) (lf 1220741) (lf 1220741)) (node (lf 11745419427) (lf 14630469649) (lf 11745419427) (lf 11745419427)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 1812111379) (lf 3309887) (lf 1812111379) (lf 1812111379)) (node (lf 3288719403) (lf 139652607492186) (lf 3288719403) (lf 3288719403)) (lf 7315497029) (lf 16175145189)) (node (node (lf 119309428007061) (lf 3309923) (lf 119309428007061) (lf 119309428007061)) (lf 12819259543) (lf 121510599237829) (lf 16175194319)) (node (node (lf 14966579355) (lf 1089553) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 51133398294557) (lf 208915598639164))) (node (node (node (lf 6198790635083801870468) (lf 3490073) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128105521160359) (lf 116558433779736) (lf 128105521160359) (lf 128105521160359)) (lf 127008023044291) (lf 59930162520101)) (node (node (lf 1677893651) (lf 3342661) (lf 1677893651) (lf 1677893651)) (lf 12819226795) (lf 5436465223) (lf 16040878283)) (node (node (lf 120407060603027) (lf 3342701) (lf 120407060603027) (lf 120407060603027)) (lf 8120639529) (lf 12617996332616565440534) (lf 62129856946257)) (node (node (lf 1335331) (lf 15435874309) (lf 1335331) (lf 1335331)) (lf 17114325179) (lf 139103053717709) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3211559) (lf 1679517) (lf 1679517)) (node (lf 102815948431523) (lf 136350717116456) (lf 102815948431523) (lf 102815948431523)) (lf 15637979273) (lf 1062975421309026468)) (node (node (lf 954848893111279748) (lf 3342675) (lf 954848893111279748) (lf 954848893111279748)) (lf 132503030849709) (lf 16040714439) (lf 68726792429613)) (node (node (lf 4093878293) (lf 3506547) (lf 4093878293) (lf 4093878293)) (lf 11584825526706189451290) (lf 16711885013) (lf 141303419314353)) (node (node (lf 12013887651) (lf 11274616839) (lf 12013887651) (lf 12013887651)) (lf 1441184869865881632) (lf 8523603999) (lf 141304157634800)))) (node (node (node (node (lf 1335431) (lf 3227913) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 17046683655) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 55530505150531) (lf 1144036915261587614)) (node (node (lf 927837191354318982) (lf 3309873) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11879686315) (lf 119861129461846) (lf 11879686315) (lf 11879686315)) (lf 13893198019) (lf 1071983720075411622)) (node (node (lf 31337759301653) (lf 3277149) (lf 31337759301653) (lf 31337759301653)) (lf 3825508373) (lf 6107586627) (lf 1957999)) (node (node (lf 4228112411) (lf 3383707) (lf 4228112411) (lf 4228112411)) (lf 4094124061) (lf 122060556427466) (lf 141303956185273))) (node (node (node (lf 73735) (lf 3227925) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 15435874321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630151012419) (lf 13060754226330580041762)) (node (node (lf 3422740499) (lf 3408193) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 138553766936676) (lf 3154468903) (lf 3154468903)) (lf 13758980293) (lf 15638241449)) (node (node (lf 7969822190145161576584) (lf 3457381) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 104465954128022) (lf 120960776315076) (lf 132507192058031)) (node (node (lf 8191210140627843104918) (lf 11274616837) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 138551150084252) (lf 8389369941) (lf 139104127525053))) (node (node (node (lf 237573) (lf 3244315) (lf 237573) (lf 237573)) (node (lf 8560081976655523119240) (lf 126454038577176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564253893) (lf 1603340847750594596)) (node (node (lf 5704425491) (lf 3342663) (lf 5704425491) (lf 5704425491)) (lf 16040583343) (lf 7449731147) (lf 130857723248842)) (node (node (lf 120409073901723) (lf 3342703) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 122609976533143) (lf 1657386792662171728)) (node (node (lf 6644080675) (lf 16643981317) (lf 6644080675) (lf 6644080675)) (lf 17114325151) (lf 1135028616763703452) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3408169) (lf 385041) (lf 385041)) (node (lf 11745452195) (lf 117660227125306) (lf 11745452195) (lf 11745452195)) (lf 972891882010476680) (lf 61029808136231)) (node (node (lf 47830836371475) (lf 3473749) (lf 47830836371475) (lf 47830836371475)) (lf 1080961229026295952) (lf 5436465229) (lf 16175177957)) (node (node (lf 10805813403) (lf 3408249) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 1117012018962530456) (lf 9445818464107209818288)) (node (node (lf 2751766563) (lf 14227767303) (lf 2751766563) (lf 2751766563)) (lf 5570601027) (lf 69825364451407) (lf 3219847))))) (node (node (node (node (node (lf 286725) (lf 3293443) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 14630838362) (lf 3020234789) (lf 3020234789)) (lf 6644392003) (lf 122610245099727)) (node (node (lf 647215) (lf 3162411) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 1663051) (lf 1612349146650951718)) (node (node (lf 10671562903) (lf 3424599) (lf 10671562903) (lf 10671562903)) (lf 3959840803) (lf 14027448525) (lf 15906676941)) (node (node (lf 14832378013) (lf 3539321) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 52232909905947) (lf 679987))) (node (node (node (lf 873787397950718084) (lf 3260685) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 11275477032) (lf 56628003266595) (lf 56628003266595)) (lf 14295802051) (lf 193520355475536)) (node (node (lf 663569) (lf 3506485) (lf 663569) (lf 663569)) (node (lf 12685025453) (lf 138552827412566) (lf 12685025453) (lf 12685025453)) (lf 5436448843) (lf 136905372803303)) (node (node (lf 10330428900450345598984) (lf 3375457) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1387141673934684180) (lf 46734814781461) (lf 69826572574767)) (node (node (lf 86441664369572614550798358) (lf 3539327) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 499741) (lf 1810525) (lf 140754200232120))) (node (node (node (lf 1237127) (lf 3227927) (lf 1237127) (lf 1237127)) (node (lf 89462576903014139050622984) (lf 16644186232) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 13893165251) (lf 1892579)) (node (node (lf 10403094675) (lf 3547567) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 139653412798566) (lf 7449600047) (lf 7449600047)) (lf 15906513101) (lf 9150666052579048063144)) (node (node (lf 50031738707987) (lf 3424615) (lf 50031738707987) (lf 50031738707987)) (lf 466985) (lf 1761367) (lf 16040911023)) (node (node (lf 2214830105) (lf 14228168788) (lf 2214830105) (lf 2214830105)) (lf 8523341871) (lf 68725718556701) (lf 1153060608667254972))) (node (node (node (lf 1286289) (lf 3391779) (lf 1286289) (lf 1286289)) (node (lf 25841543503907) (lf 102265856147496) (lf 25841543503907) (lf 25841543503907)) (lf 14027382921) (lf 128108474425541)) (node (node (lf 83418980732527781374738436) (lf 3342667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703087) (lf 14027448519) (lf 1941613)) (node (node (lf 1286173) (lf 3482023) (lf 1286173) (lf 1286173)) (lf 34638710399003) (lf 122060220711062) (lf 141303419363561)) (node (node (lf 87650737709102135901454371) (lf 17046741118) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228259873) (lf 6376087631) (lf 141304359002361)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 15436144742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 1695889) (lf 3309867) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 119860995244116) (lf 3288703013) (lf 3288703013)) (lf 1486237360290627659) (lf 131407143526599)) (node (node (lf 118208171532435) (lf 3359067) (lf 118208171532435) (lf 118208171532435)) (lf 1466515) (lf 5839167571) (lf 139104396091621)) (node (node (lf 8117414157133615939732) (lf 3391869) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844155546) (lf 12765570287955624935450) (lf 2039929))) (node (node (node (lf 303109) (lf 3211535) (lf 303109) (lf 303109)) (node (lf 11745435815) (lf 14228267092) (lf 11745435815) (lf 11745435815)) (lf 14295867589) (lf 193520221159456)) (node (node (lf 1712273) (lf 3440955) (lf 1712273) (lf 1712273)) (node (lf 15906349229) (lf 131956025983066) (lf 15906349229) (lf 15906349229)) (lf 6241787981) (lf 136904835915945)) (node (node (lf 101715094462601) (lf 3490145) (lf 101715094462601) (lf 101715094462601)) (lf 12416606359) (lf 1531270608053633044) (lf 13503584177088541343790)) (node (node (lf 14966595743) (lf 1106053) (lf 14966595743) (lf 14966595743)) (lf 8389107757) (lf 6241869853) (lf 2072701))) (node (node (node (lf 9739988966106397196292) (lf 3408153) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10920724719606218145800) (lf 17046839422) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 15503843527) (lf 1859747)) (node (node (lf 12013756563) (lf 3178821) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 138555109113976) (lf 12819243183) (lf 12819243183)) (lf 8707854109071898132676) (lf 15906660555)) (node (node (lf 102815008792731) (lf 3178861) (lf 102815008792731) (lf 102815008792731)) (lf 8120639529) (lf 1540282755446358038) (lf 140203773452463)) (node (node (lf 88521290514576) (lf 14630821978) (lf 88521290514576) (lf 88521290514576)) (lf 11732696719070832476190) (lf 121510733455517) (lf 210015244632126))) (node (node (node (lf 1417349) (lf 3227941) (lf 1417349) (lf 1417349)) (node (lf 1342104577880981547) (lf 125355600674856) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15638077637) (lf 1062977070778040516)) (node (node (lf 117108525703317) (lf 3260753) (lf 117108525703317) (lf 117108525703317)) (lf 7583703081) (lf 14966972619) (lf 68727060930637)) (node (node (lf 2214830101) (lf 3391859) (lf 2214830101) (lf 2214830101)) (lf 11584834534455804051498) (lf 16711885015) (lf 141303419347153)) (node (node (lf 11476983971) (lf 1187975) (lf 11476983971) (lf 11476983971)) (lf 1441185969646010400) (lf 8523604055) (lf 141304291885304)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 16644104312) (lf 125905692598437) (lf 125905692598437)) (lf 1017924579749298371) (lf 1004422578034032798)) (node (node (lf 1433759) (lf 3211569) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 136353669906516) (lf 7315234853) (lf 7315234853)) (lf 13758980291) (lf 1071984270166999206)) (node (node (lf 1253401) (lf 3490139) (lf 1253401) (lf 1253401)) (lf 4094058533) (lf 6107619411) (lf 139104127590605)) (node (node (lf 4228128799) (lf 3506557) (lf 4228128799) (lf 4228128799)) (lf 499771) (lf 122610379350171) (lf 25233924152))) (node (node (node (lf 1351813) (lf 3326223) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 14630920282) (lf 127005338427555) (lf 127005338427555)) (lf 8412670172895966150788) (lf 6778806307)) (node (node (lf 3422724115) (lf 3326271) (lf 3422724115) (lf 3422724115)) (node (lf 3288719399) (lf 126459138850916) (lf 3288719399) (lf 3288719399)) (lf 7315628109) (lf 132506789388457)) (node (node (lf 6789122479188201341064) (lf 3375461) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12013854871) (lf 121510599237781) (lf 16175194287)) (node (node (lf 12819095703) (lf 1187973) (lf 12819095703) (lf 12819095703)) (lf 103916332482716) (lf 68725718605901) (lf 1711436585126035516))) (node (node (node (lf 237585) (lf 3522841) (lf 237585) (lf 237585)) (node (lf 128105521160357) (lf 117657945423896) (lf 128105521160357) (lf 128105521160357)) (lf 127008023109831) (lf 55531981545509)) (node (node (lf 46730922074131) (lf 3162439) (lf 46730922074131) (lf 46730922074131)) (lf 16040452267) (lf 6376005711) (lf 16040878251)) (node (node (lf 120409073885339) (lf 3211631) (lf 120409073885339) (lf 120409073885339)) (lf 8120639513) (lf 122610110881991) (lf 62129856946225)) (node (node (lf 2617548835) (lf 15436128358) (lf 2617548835) (lf 2617548835)) (lf 140200551866543) (lf 139103053717661) (lf 141304358887647))) (node (node (node (lf 1679533) (lf 3227943) (lf 1679533) (lf 1679533)) (node (lf 11611234467) (lf 138549740404776) (lf 11611234467) (lf 11611234467)) (lf 14564335753) (lf 1062977070777794724)) (node (node (lf 1237015) (lf 3375445) (lf 1237015) (lf 1237015)) (lf 132503030849705) (lf 16040845519) (lf 13429734148748914294828)) (node (node (lf 6241361941) (lf 3539315) (lf 6241361941) (lf 6241361941)) (lf 11584834533905444192282) (lf 14564368537) (lf 9445818464107210014928)) (node (node (lf 15235113123) (lf 11275395112) (lf 15235113123) (lf 15235113123)) (lf 1597507) (lf 52232909938767) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 17046757502) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 55531042021443) (lf 6376104017)) (node (node (lf 1187857) (lf 3375413) (lf 1187857) (lf 1187857)) (node (lf 11611234469) (lf 125358687682646) (lf 11611234469) (lf 11611234469)) (lf 14698537163) (lf 132506789404901)) (node (node (lf 31338296188949) (lf 3342685) (lf 31338296188949) (lf 31338296188949)) (lf 4093943829) (lf 6107586579) (lf 69826572574823)) (node (node (lf 6375596059) (lf 3408255) (lf 6375596059) (lf 6375596059)) (lf 8389107771) (lf 122060556427418) (lf 141303956054201))) (node (node (node (lf 188423) (lf 3277077) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 15436226662) (lf 1384489) (lf 1384489)) (lf 56630687883331) (lf 15504023779)) (node (node (lf 5570224147) (lf 3440961) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 139653278580836) (lf 4228243499) (lf 4228243499)) (lf 14832738507) (lf 16712081641)) (node (node (lf 7969822190145161560200) (lf 3506533) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101167016493206) (lf 990910679573102740) (lf 140203907735759)) (node (node (lf 1318945) (lf 11275378728) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 6241820701) (lf 140754468831452))) (node (node (node (lf 368669) (lf 3277083) (lf 368669) (lf 368669)) (node (lf 8560118005452542083208) (lf 131951596797976) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15637995717) (lf 1603336999258325028)) (node (node (lf 1946361877) (lf 3162443) (lf 1946361877) (lf 1946361877)) (lf 8781505959783715651750) (lf 6375989319) (lf 130857723248810)) (node (node (lf 120409073868947) (lf 3375473) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 122060287959238) (lf 1657386792662171696)) (node (node (lf 2886000675) (lf 16644087928) (lf 2886000675) (lf 2886000675)) (lf 1144019321196232862) (lf 1135028616763637916) (lf 140754603065566))) (node (node (node (lf 647185) (lf 3424553) (lf 647185) (lf 647185)) (node (lf 12550791339) (lf 119859250413626) (lf 12550791339) (lf 12550791339)) (lf 1044949476048404616) (lf 1612349146651181126)) (node (node (lf 10256524826167014998022) (lf 3490133) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 1466419) (lf 62127843434573) (lf 16980517101)) (node (node (lf 10537361557) (lf 3424633) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 1794139) (lf 9445818464106941382832)) (node (node (lf 55528088969251) (lf 14228185172) (lf 55528088969251) (lf 55528088969251)) (lf 6644342851) (lf 69825364451359) (lf 3227907))))) (node (node (node (node (node (lf 155655) (lf 3326211) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 15301640199) (lf 55528357437477) (lf 55528357437477)) (lf 97322144410151951708749891) (lf 140202699612375)) (node (node (lf 9961593105864873607174) (lf 3195179) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 43435877294147) (lf 128108608643271)) (node (node (lf 118208171548823) (lf 3473751) (lf 118208171548823) (lf 118208171548823)) (lf 3959840787) (lf 16174948559) (lf 15906676909)) (node (node (lf 12684861589) (lf 3187075) (lf 12684861589) (lf 12684861589)) (lf 102816351084699) (lf 12765570287955625001034) (lf 203416228479026))) (node (node (node (lf 1089541) (lf 3293453) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 12482723857) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 15369543875) (lf 193520355475488)) (node (node (lf 1187977) (lf 3522869) (lf 1187977) (lf 1187977)) (node (lf 15906250925) (lf 139652339056726) (lf 15906250925) (lf 15906250925)) (lf 5167996997) (lf 16175145191)) (node (node (lf 10330428900450345582600) (lf 3408225) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1387141674337337364) (lf 51132995510293) (lf 69826438291535)) (node (node (lf 10805829787) (lf 57349) (lf 10805829787) (lf 10805829787)) (lf 1024061) (lf 6241869909) (lf 136904768684216))) (node (node (node (lf 1368199) (lf 3277079) (lf 1368199) (lf 1368199)) (node (lf 10920724719606218145828) (lf 16912449553) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14430036163) (lf 15504007363)) (node (node (lf 12013707411) (lf 3359043) (lf 12013707411) (lf 12013707411)) (node (lf 91277957943850287122169894) (lf 136355548954736) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 14832738501) (lf 16040960227)) (node (node (lf 10404224882845128286226) (lf 3457383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 466969) (lf 52232641470535) (lf 17114718415)) (node (node (lf 2214830105) (lf 14362001413) (lf 2214830105) (lf 2214830105)) (lf 8523341855) (lf 105181121517887267174711324) (lf 2089087))) (node (node (node (lf 1417361) (lf 3522851) (lf 1417361) (lf 1417361)) (node (lf 32438747504683) (lf 116559507521576) (lf 32438747504683) (lf 32438747504683)) (lf 15638143175) (lf 130307497681093)) (node (node (lf 86321931657363) (lf 3391821) (lf 86321931657363) (lf 86321931657363)) (lf 3288703017) (lf 14966989007) (lf 68727060930661)) (node (node (lf 2214830107) (lf 3506545) (lf 2214830107) (lf 2214830107)) (lf 33539064487963) (lf 14564384981) (lf 132507192074449)) (node (node (lf 11208532131) (lf 139271) (lf 11208532131) (lf 11208532131)) (lf 4094042145) (lf 8523604059) (lf 141304359002353)))) (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 16107044871) (lf 95119098552483) (lf 95119098552483)) (lf 13624729795) (lf 140202699579599)) (node (node (lf 1302663) (lf 3440941) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 125358553464916) (lf 4094042157) (lf 4094042157)) (lf 113813212455107) (lf 127008828350631)) (node (node (lf 14429642899) (lf 3391835) (lf 14429642899) (lf 14429642899)) (lf 12550824099) (lf 6107603027) (lf 132507057823949)) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (lf 846779546229620890) (lf 12765561280206010400794) (lf 3080313))) (node (node (node (lf 565253) (lf 3244303) (lf 565253) (lf 565253)) (node (lf 127005338443943) (lf 14362001425) (lf 127005338443943) (lf 127005338443943)) (lf 15369609413) (lf 1859683)) (node (node (lf 1204243) (lf 3522875) (lf 1204243) (lf 1204243)) (node (lf 8707709976289488486564) (lf 136354072559706) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7315529805) (lf 15638257833)) (node (node (lf 119309428007063) (lf 3514795) (lf 119309428007063) (lf 119309428007063)) (lf 12819308695) (lf 12544200348022960848916) (lf 16175194343)) (node (node (lf 10671579287) (lf 139269) (lf 10671579287) (lf 10671579287)) (lf 8389107741) (lf 51133398294605) (lf 208915598770268))) (node (node (node (lf 9740061023700435124228) (lf 3424537) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10920724719606218129416) (lf 92369177608216) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 15503909063) (lf 1876069)) (node (node (lf 801725406134829203) (lf 3195205) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 16040468655) (lf 139654620758136) (lf 16040468655) (lf 16040468655)) (lf 1695823) (lf 15906660523)) (node (node (lf 120407194837147) (lf 3195245) (lf 120407194837147) (lf 120407194837147)) (lf 8120639513) (lf 1540278906820018198) (lf 9372026984762097385646)) (node (node (lf 88521290481808) (lf 15301640197) (lf 88521290481808) (lf 88521290481808)) (lf 12819325103) (lf 139103053766861) (lf 210015244501054))) (node (node (node (lf 1679493) (lf 3309861) (lf 1679493) (lf 1679493)) (node (lf 102816082665643) (lf 126455112319016) (lf 102816082665643) (lf 102816082665643)) (lf 15638143173) (lf 1062977070778040484)) (node (node (lf 702645114753925252) (lf 3342673) (lf 702645114753925252) (lf 702645114753925252)) (lf 91882494582086001678942224) (lf 16040714443) (lf 68727060930605)) (node (node (lf 4093911069) (lf 3424627) (lf 4093911069) (lf 4093911069)) (lf 11584834534455804051482) (lf 14564384921) (lf 141303419347121)) (node (node (lf 12013854883) (lf 10200743943) (lf 12013854883) (lf 12013854883)) (lf 1441185969645944864) (lf 6376054815) (lf 141304291885296)))) (node (node (node (node (lf 1597573) (lf 3178761) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 16912449543) (lf 774711505958748292) (lf 774711505958748292)) (lf 1613893) (lf 1144036915530088606)) (node (node (lf 1695903) (lf 3244337) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 138552693194836) (lf 7315365933) (lf 7315365933)) (lf 14698520779) (lf 1044962122311188646)) (node (node (lf 18143619768341) (lf 3539291) (lf 18143619768341) (lf 18143619768341)) (lf 4094058517) (lf 5839151171) (lf 139104127590573)) (node (node (lf 6375612447) (lf 3539325) (lf 6375612447) (lf 6375612447)) (lf 8389107771) (lf 121510733373595) (lf 25233924152))) (node (node (node (lf 1613957) (lf 3178773) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 15301640209) (lf 15503515811) (lf 15503515811)) (lf 1630279) (lf 6913024067)) (node (node (lf 5570207763) (lf 3350935) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 131956697071716) (lf 4228259887) (lf 4228259887)) (lf 100344827939109294114947140) (lf 16712016101)) (node (node (lf 7969714099905612644488) (lf 3391845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12819161239) (lf 119311307415701) (lf 140203907735783)) (node (node (lf 14966579351) (lf 10200743941) (lf 14966579351) (lf 14966579351)) (lf 138551150198956) (lf 68725718605853) (lf 141304224653533))) (node (node (node (lf 368657) (lf 3162395) (lf 368657) (lf 368657)) (node (lf 6789194545579406164104) (lf 119856968712216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 59930162274341)) (node (node (lf 1946329107) (lf 3211591) (lf 1946329107) (lf 1946329107)) (lf 12819226791) (lf 7449747535) (lf 16040681643)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 66524279021593) (lf 122610110881943) (lf 62129856716849)) (node (node (lf 2885984291) (lf 16107044869) (lf 2885984291) (lf 2885984291)) (lf 140200551866527) (lf 1135028616763703500) (lf 141304358887615))) (node (node (node (lf 918828892453732484) (lf 3309863) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12550774955) (lf 139649252048936) (lf 12550774955) (lf 12550774955)) (lf 15638143113) (lf 1892455)) (node (node (lf 47830433718291) (lf 3391829) (lf 47830433718291) (lf 47830433718291)) (lf 797232803100295312) (lf 8781650092566125297862) (lf 13429788193594314162220)) (node (node (lf 6241624093) (lf 3252619) (lf 6241624093) (lf 6241624093)) (lf 105016045559979) (lf 136903762026649) (lf 9445818464107210014896)) (node (node (lf 8338730055520019054755) (lf 12482723847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 69825364451415) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 3178765) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 10200743953) (lf 1368103) (lf 1368103)) (lf 55531042086981) (lf 6376103969)) (node (node (lf 139273) (lf 3391797) (lf 139273) (lf 139273)) (node (lf 12684992683) (lf 126458199326806) (lf 12684992683) (lf 12684992683)) (lf 14698504387) (lf 136904835916005)) (node (node (lf 10330320810210796666888) (lf 3211615) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387141674337452068) (lf 102157552558725185994768402) (lf 62129856897103)) (node (node (lf 4228112407) (lf 3441023) (lf 4228112407) (lf 4228112407)) (lf 68723570860077) (lf 999920078253801626) (lf 136904835801273))) (node (node (node (lf 319495) (lf 3293461) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 16107044881) (lf 26940786663461) (lf 26940786663461)) (lf 56630687948871) (lf 1876195)) (node (node (lf 3422773267) (lf 3473729) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 131956831289446) (lf 7449468971) (lf 7449468971)) (lf 15906480331) (lf 136905372803241)) (node (node (lf 1269787) (lf 3539301) (lf 1269787) (lf 1269787)) (lf 104465954029718) (lf 120960776315028) (lf 140203907735727)) (node (node (lf 2214846489) (lf 12482723845) (lf 2214846489) (lf 2214846489)) (lf 4228341807) (lf 8389369933) (lf 140754468831420))) (node (node (node (lf 630813) (lf 3440925) (lf 630813) (lf 630813)) (node (lf 8560118009301034123400) (lf 136349643374616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13356277897) (lf 13134568224772871192612)) (node (node (lf 46731190542357) (lf 3195211) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 7449731143) (lf 130857723052202)) (node (node (lf 837756402579759250) (lf 3408241) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 122060287959190) (lf 13577312605488510795824)) (node (node (lf 3422871587) (lf 16912449541) (lf 3422871587) (lf 3422871587)) (lf 4228358193) (lf 1135028616360984732) (lf 140754603065534))) (node (node (node (lf 253959) (lf 3457321) (lf 253959) (lf 253959)) (node (lf 12550758563) (lf 125356808634426) (lf 12550758563) (lf 12550758563)) (lf 1044953874094915720) (lf 1612349146651181094)) (node (node (lf 10256777031044682629126) (lf 3539285) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 483379) (lf 7583965263) (lf 16175177933)) (node (node (lf 12684861595) (lf 3449251) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 52233044189211) (lf 9445818463007429755056)) (node (node (lf 3020202019) (lf 14362001415) (lf 3020202019) (lf 3020202019)) (lf 5033746499) (lf 69825364418639) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3350935) (lf 286727) (lf 286727)) (node (lf 6778331173) (lf 15301927012) (lf 6778331173) (lf 6778331173)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 1302673) (lf 3244331) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 139650460008506) (lf 4094009387) (lf 4094009387)) (lf 50032947060803) (lf 131407277777095)) (node (node (lf 14429659287) (lf 3490135) (lf 14429659287) (lf 14429659287)) (lf 1532083) (lf 16174948557) (lf 16980484301)) (node (node (lf 14832345237) (lf 3219847) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 104575551798932480008470554) (lf 1859763))) (node (node (node (lf 73733) (lf 3326221) (lf 73733) (lf 73733)) (node (lf 10847144907794593103878) (lf 12483436602) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 125907840311491) (lf 1585318752055590944)) (node (node (lf 1319057) (lf 3359035) (lf 1319057) (lf 1319057)) (node (lf 12684992677) (lf 125358956118106) (lf 12684992677) (lf 12684992677)) (lf 7315497035) (lf 132506789404841)) (node (node (lf 101715094462613) (lf 3440993) (lf 101715094462613) (lf 101715094462613)) (lf 12819308723) (lf 1531274456545771588) (lf 69826438291503)) (node (node (lf 10805829783) (lf 1105925) (lf 10805829783) (lf 10805829783)) (lf 8389107757) (lf 6241869901) (lf 1153058409375531192))) (node (node (node (lf 1630343) (lf 3326231) (lf 1630343) (lf 1630343)) (node (lf 10920688686960707141640) (lf 16912621692) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 15503777987) (lf 15504007331)) (node (node (lf 10403111059) (lf 3424579) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 138554572243056) (lf 11879702699) (lf 11879702699)) (lf 15906480325) (lf 16040960203)) (node (node (lf 10404368998033204142098) (lf 3506535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 991289) (lf 52232641372183) (lf 17114718383)) (node (node (lf 270365) (lf 14362386518) (lf 270365) (lf 270365)) (lf 69823216705583) (lf 121510733455565) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3178789) (lf 1679505) (lf 1679505)) (node (lf 32438613270563) (lf 117659019165736) (lf 32438613270563) (lf 32438613270563)) (lf 15637995657) (lf 130307766132933)) (node (node (lf 117108257235091) (lf 3178833) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 16040730831) (lf 62129722662989)) (node (node (lf 1946378261) (lf 3539313) (lf 1946378261) (lf 1946378261)) (lf 34638576115739) (lf 136903762043093) (lf 132507192074417)) (node (node (lf 11476967587) (lf 1187847) (lf 11476967587) (lf 11476967587)) (lf 3825606689) (lf 6376087583) (lf 141304358969585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3514795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 16107233392) (lf 125905424130211) (lf 125905424130211)) (lf 15235342531) (lf 140202699579551)) (node (node (lf 1433735) (lf 3457327) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 126458065109076) (lf 7315267629) (lf 7315267629)) (lf 13893214411) (lf 131407143297191)) (node (node (lf 14429708439) (lf 3440987) (lf 14429708439) (lf 14429708439)) (lf 12550824083) (lf 5704933443) (lf 139104396091597)) (node (node (lf 2214846491) (lf 3441021) (lf 2214846491) (lf 2214846491)) (lf 855786745484361882) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 1122437) (lf 3260687) (lf 1122437) (lf 1122437)) (node (lf 15503532199) (lf 14362484822) (lf 15503532199) (lf 15503532199)) (lf 15369674949) (lf 6913040483)) (node (node (lf 1543675923) (lf 3277119) (lf 1543675923) (lf 1543675923)) (node (lf 1433647) (lf 138553095848026) (lf 1433647) (lf 1433647)) (lf 6241755205) (lf 136905372803301)) (node (node (lf 101715094446217) (lf 3539297) (lf 101715094446217) (lf 101715094446217)) (lf 12416508055) (lf 1531274456545656852) (lf 17114734831)) (node (node (lf 12819095707) (lf 1187845) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 68725718605909) (lf 208915598770236))) (node (node (node (lf 11342651529) (lf 3473689) (lf 11342651529) (lf 11342651529)) (node (lf 128104447402149) (lf 102264782405656) (lf 128104447402149) (lf 128104447402149)) (lf 118211393151171) (lf 59930162520133)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 11745452199) (lf 139654889193596) (lf 11745452199) (lf 11745452199)) (lf 5436465227) (lf 15906463915)) (node (node (lf 102814874558611) (lf 3309933) (lf 102814874558611) (lf 102814874558611)) (lf 3825541145) (lf 1540282755446259734) (lf 1974385)) (node (node (lf 88521156264080) (lf 15301910628) (lf 88521156264080) (lf 88521156264080)) (lf 12819325087) (lf 139103053766813) (lf 1720444884026638398))) (node (node (node (lf 1417373) (lf 3162407) (lf 1417373) (lf 1417373)) (node (lf 11745468587) (lf 131952670539816) (lf 11745468587) (lf 11745468587)) (lf 14564237449) (lf 1044961022799544484)) (node (node (lf 954848892909928580) (lf 3195219) (lf 954848892909928580) (lf 954848892909928580)) (lf 97318524526761) (lf 14966972615) (lf 68726792429645)) (node (node (lf 6241394717) (lf 3473779) (lf 6241394717) (lf 6241394717)) (lf 11584834534455803985946) (lf 136903762043033) (lf 141303419314385)) (node (node (lf 15235080355) (lf 10201653272) (lf 15235080355) (lf 15235080355)) (lf 1441185969377509408) (lf 8523604047) (lf 141304291852528)))) (node (node (node (node (lf 1204359) (lf 3211529) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 16912539772) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 46734412128323) (lf 1144036915530023070)) (node (node (lf 1695919) (lf 3260721) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 139652204838996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 13745439023113) (lf 3178845) (lf 13745439023113) (lf 13745439023113)) (lf 3422855189) (lf 5839151123) (lf 9298240007367613317292)) (node (node (lf 2080595991) (lf 3359103) (lf 2080595991) (lf 2080595991)) (lf 4094124077) (lf 122610245001371) (lf 141303956185305))) (node (node (node (lf 1105927) (lf 3195157) (lf 1105927) (lf 1105927)) (node (lf 15503581351) (lf 15302008932) (lf 15503581351) (lf 15503581351)) (lf 47834057990211) (lf 6913024035)) (node (node (lf 1812127763) (lf 3375425) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 136354743648356) (lf 7449485359) (lf 7449485359)) (lf 14027432139) (lf 136904835899561)) (node (node (lf 7969822186296669536392) (lf 3424613) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104465954128038) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 14966841503) (lf 10201636888) (lf 14966841503) (lf 14966841503)) (lf 138551150198940) (lf 6241820749) (lf 141304224522429))) (node (node (node (lf 630801) (lf 3195163) (lf 630801) (lf 630801)) (node (lf 8560118009301034123428) (lf 125354526933016) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14027382981) (lf 1603340847750594628)) (node (node (lf 46731190509587) (lf 3227975) (lf 46731190509587) (lf 46731190509587)) (lf 16040452263) (lf 5302214727) (lf 15235375275)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 119311441649815) (lf 62129722499121)) (node (node (lf 3422855203) (lf 16107217008) (lf 3422855203) (lf 3422855203)) (lf 17114325167) (lf 995415378645057692) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3375401) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 116560715481146) (lf 102816082649251) (lf 102816082649251)) (lf 1044953874766020804) (lf 61029808365639)) (node (node (lf 47830836387863) (lf 3424597) (lf 47830836387863) (lf 47830836387863)) (lf 1080961229026328720) (lf 1712209) (lf 13429788191944442740780)) (node (node (lf 85837127663781805736280084) (lf 3375481) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105016045559963) (lf 16711884953) (lf 8892402629997261095088)) (node (node (lf 1351717) (lf 12483354682) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 52232909938719) (lf 3195139)))) (node (node (node (node (lf 1597587) (lf 3195149) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 10201735192) (lf 56627600613411) (lf 56627600613411)) (lf 11953868503918561476612) (lf 6376005665)) (node (node (lf 270353) (lf 3424565) (lf 270353) (lf 270353)) (node (lf 15906218155) (lf 131955757547606) (lf 15906218155) (lf 15906218155)) (lf 981897982156300482) (lf 15638257893)) (node (node (lf 10330428900450345598996) (lf 3277151) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1387141674337452052) (lf 1744981) (lf 62129856897071)) (node (node (lf 6375596055) (lf 3473791) (lf 6375596055) (lf 6375596055)) (lf 68723570860061) (lf 120960977551514) (lf 140754200363224))) (node (node (node (lf 581639) (lf 3162391) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 16107315312) (lf 26940786663433) (lf 26940786663433)) (lf 12027664488512300269574) (lf 15369789635)) (node (node (lf 5570256915) (lf 3506497) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 136354877866086) (lf 4228243495) (lf 4228243495)) (lf 14027432133) (lf 16175145129)) (node (node (lf 50031738724379) (lf 3359079) (lf 50031738724379) (lf 50031738724379)) (lf 104465551376534) (lf 118761551593620) (lf 17114718439)) (node (node (lf 2214846489) (lf 12483338298) (lf 2214846489) (lf 2214846489)) (lf 4228341791) (lf 8389369885) (lf 140754468700348))) (node (node (node (lf 630829) (lf 3408159) (lf 630829) (lf 630829)) (node (lf 8560118009301034107016) (lf 138548666662936) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14564335815) (lf 1603340847750348836)) (node (node (lf 5704458261) (lf 3244363) (lf 5704458261) (lf 5704458261)) (lf 3288719401) (lf 7449862223) (lf 129757540335786)) (node (node (lf 981871590655615122) (lf 3441009) (lf 981871590655615122) (lf 981871590655615122)) (lf 136351858360472) (lf 118761685827734) (lf 1657386792661942320)) (node (node (lf 3422904355) (lf 16912523388) (lf 3422904355) (lf 3422904355)) (lf 4228358177) (lf 1826911) (lf 140754602934462))) (node (node (node (lf 385055) (lf 3506473) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 126456320278586) (lf 837765199746654370) (lf 837765199746654370)) (lf 1044953874766020744) (lf 13208364209366475784230)) (node (node (lf 10268893331) (lf 3359063) (lf 10268893331) (lf 10268893331)) (lf 417827) (lf 7583965261) (lf 16175177901)) (node (node (lf 14832345243) (lf 3473785) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 51133398278219) (lf 811091)) (node (node (lf 55528357404707) (lf 14362402902) (lf 55528357404707) (lf 55528357404707)) (lf 5570617411) (lf 69825364418591) (lf 3260675))))))
set_option maxRecDepth 524288 in
private def p2314682 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x17244e48bd78a2617842c44bd1874a30ca113c1c9044d21f63c386da844f009c0148125109e203443e884d1016249c4248813132e00ac61983a5072627744de87e90fc60c1c4ea89e10bd61f3431487c907760f0c1ee84fd0e360ce41138bf6935b056c2d049a593a231644e64001868a00023fec8f5131a2492000c9c50002159c4e0802d005600a401381c9024a212c404889d11ea0c84346c7830a55000662389c501e62f5c00085670f3627041dd802d0052009c0e481251096202447a852f0b7227743f189e107822fd44de4001938a03cc0168029004e00044f087e313ba0724092884b109a202440588f5124e1a345b08be713811a362ef86050c4a16a44e4400197ae06741dd89c501e626b400089a507820f0c4de80fd060e0ce4421833f06b21ff410e89b9105a3184042881317a2265c63189d10abe1a343c44bd7938a15ac014802717ae27843f189dd03920494426880b117631a61d283ea97af27140798029004e072409288491026265c5eb855c98cf07240924c45988a3162632c15b071d2206408888098c71c943e4487b92fa21ea630c02b0052009c43b889b04860f741924c5f864a317662b87b0980f301c43d4c5b8bde1f4262cc02d00562e6260bc42f0cd50d8e3878c1680b307241b1805898af2b7444f4363877604f41a28c3307220d8c59389bc90af2b7447b4059832e072402c885698ab1c6c629c62f0cf531463178680989f1b043d04059868a0162625c62f0e3619f202ccc3300b2312c4f04c4d845e1a4a625c13d07222ccc1c989bc96670c1c5994059804e00a409288491026265c426880b117601641f74c498bd61f3202cc059135a00044d287cd0f9617f42fa82b71805311e016802b004e1e8c3cf83590d761aa435a89b913aa27444e682eb0c5e093432d8c45983221e2621c7cb1883265c61fc813187b25dc3c64c3b88922dc261cc60d0e921f6a61bc44d0d2130d65d48922986700ac0148027024a0c94616cc1d1095215e02c81970002269407e88410ff2215c0a281c9185930c616a8098985f202c4934c2d868a00a401381251096202444e8b8a98571a8c3cf4c29886a19ea613cc1d117130964288c23901e26043c84c218bde18a460fc4d50f912fce01580270d822fca60ec98d1139306e5e187c89833263449a4c178e2201d260ac92d10a12eb63c7871b1759304e604878e98231aec3cf4c0f885614e2606c78f1817202c4bd4855930a2152604c97b180f25f445d4c058f9a137c3e54c03810a051c4158c01930e215a5ffc6e516c92fee5fd889a97571e445d587cc97fb152426e87c897f7204c5fcc9970f992fde1ac824313712fd6183833897e709244dc4bf1805a00a45f7c50b0a552fb6406887c97d7180c24d85a097d31c5403a4be78b7214ba5f2c7350fb92f8e3c98be18f622f7e4bc8bdd931a262a5edc5670f492f662b387a2969f09245a7899696e700b40148b7297af177c3e64bd58ad61e7a5e9c5e50f992f462ef855c972f2e5c43e4bcf8e321a4a5e6cb6f06392f2e24e85a0914b20444524bc987621f025e3c8f510122f164bc879097872eac3c84bc18f2625e44c6889d06412efe40788fa977b14ac5ddc93912c623e25dcc321176f23ec5dac92d11452ece4c688f49763196c5d7cb3111412eb63e58bab92ee2ea64cc8996974f19ec5d2cb6712ed2e8e5a18792974325ec4be895e973f18142b14b9d9002051a5cdc5a90f612e66317865a972f258c4bf4b958fea220c1344b93934e00945c8c30b0612008a113c9ad000626940428227105a21ce4ba8872971f0dac453c813114d2e3640989770f252e2e17e8b89805600a41904b87889a2dc25c2c42f09012e0e38087bc970315c43cf4b7f887a152426f867a96fb240c4be899c96f7113434a4b79905a2dde4ba88d696eb144c2f9843d0a912dce286852a96e315942af4b6f8f262d065a0889c911314344e0480190b62004444826896db25544444b6b85fa0e6c18e4b6991362d9e4cc893e96cb18bc32c4b638312176c25d84c90dbd2d3625d8b4c96c3159c2ae4b5989e22d625afc74b09e202625aec27d0dc12d6e39686e096b30b6404c4b578fce1f6a5aac64700452d4e25e859e96a324fc5a7c99910ed2d3625e87ba96970dec2cd4b498a4e10d420a8412968f19043c44b458e761f943ed4b43926a2d064c68978967f258c4a24b3d863a2cee0fb867096730f5430787e0966f06241c44b3582b6166a599c3d107112cc64068938965f152c2948b1d963a23fa596c4c90db12cae1e887e096531b343c44b27860e0e22592c6430f112c8e39787dc96431fdc0074b1f81b214a258ec81311e52c6e44d8b1990262c5e47f8548962b19f4589c21d067d2bd6007820915e92c462e68074961f0ec45784b0d861a0c3c0114b0b8db61b8415584bd00e92c261e88386960f0c1c1c34b058fc61f7a581c82b160301843fc881e95ff1fcc0074afd8c92127436f4afb8c92192c0114af981c22bde0078af580c21fcc4c2881c95e720a44c288e695e31c24383807495df126c576c6090b312bae3c38ad295d31b94573c3a50f5d2b96226855a8887110c24b841295c7003c04287f7130e20aa570c82b01092b7e3d68add9016263a56dc7850f1e25a44cc897695b3102c20486d895af0d5c09c4ad5820e157a569c22f0d292b460ae801100e9) (ReplayFast.packedGroup 6 0x250c6c4c80b1b0f26743e44d858112019401086490dc21e24183827e9b07022403287010c7a1b7c3c483071b030c2413f4d7f8dc6195a5bccb79010935f6617878c9af702ac0528d79889a1aa42b5847e9aef15ac3d24d7599f6287a6b9c0df064135c61ac8a229adf26746b6c97d128535ae06f8cc999921e4a6b4c0a7014a0d041a68d629acf242c4b489970b0a1e143e484830c5a1c6436c4d658c861b626b1ca1f1ac3041c09c4d5586a61e425a4c06700c61772597c08b010e186403380630bba021c04586130b2228ac5178b2f1aaa35841848a430f0e177c2d189eb13660c2c0118ca70a1625dc4bc8813101223fc47a8b490a9135862d1880f06121f8c3d0878713d626cc232846d08260c2c011480f86b6203a668c065136607a410a480f9456287c1a082fb19a2037c47d880f114634e618f83071a713556043808b0c26164c59785df0b4635526afc901131a25aa6aac7891aaa35745214ca1994223d26aeca2b145e15dc69f8a1e9ab724946acc80911ea333a6abc0ab014a022c4f5806713661154219847a9aab28ac517878d0a1627ac4d9897712f2204c40488ff11ea152c68b80f3019e033457d4b5593d626cc3228b549a8718ec3c44d378272287a597ca2b145e350c5218b2f0bbe168c05380a51aa6287c09c81350682033c69b4d5386a635460e487910c4a30be617897a9a87022c043806700c6350c30c87e30bb9350e6a187a29a9f0eec3e64d4d901e23ec68b4b1d963a345a6a5c2070649352621a80ab014a1ad423c8a37082a351e1038b989a8b0bac1254d43945e177c2d18a2b1a7e35061ad8a1e9a7f037c68b88f5101234f64928cfb83921892597ca2f1456177c2d1808b010e019c03180f30c3217745978a430fc61e8c69e8341143e037c68b88f503922024425811e965f28bc079850b014e0294597854b019e23fc409897701be287c67d813a9a7b029c0528063136603fc1ad80ef02752cbe2858b2e9a7731ac4bb4d398726289a69bcbc71a2d34d62a58c239846241a697c81301e634ba699c135065a04ea698c3d1076534be47f854a9a5b022403287dd0fb61ef43dd8d2d06ea09fc0f881f30f1134b604580670dba1b6c2c88d2b8822127a694c0ab01521cbc693c6fb0ef13496175875a9a47142c2934d218e3219ea68fc0a9014a0d6465d4d1d886a11ea68dc359067534661c887c09a2f142c2944d15837e18a2689cca50cb1344605480a5068232ea687cb430cb1343611a86989a170f045e94d098fca1ef2683c3c11a0b07241f54d038fca1eea408c811118134061c880cf06820c9267fc5eb0f9133f60e4811e95bb2b7449b4cfb86821e4267cc5a30a8133de28a87f499eb1b8c3e04cf38a1e144457b4cf184820492677c6a30fd21e82676c1c301b6047a675c3bb067d33a6007887119cf261c3fb4b2183920fc23fcc7f908362c82672c1c716072c0c0424ce385220a2c1f84ce181520294360835904bd337e06d831e97df037c5f74cdd84b21c6410e867c99b70d1c66cc2fd07260c7266bc6ad0d21335640e806099a709645114adf95be25ea668c56b0aee28bc50f8ccf8a16333606f8528977b0c043fa4aff977a195a3fac7f515fd332e3c680df19932604663cbbf0a5133161d287b09987037c18f4cc1810a1ca4418892112ad1f3e1e087ce997f261446d43b7881212e421943b5876e01bc1da4cbd8f7e1ef42e98362997708bc12e4cb98e7232de1198692996b2d3424f4c9788a6325a659c4c5086532c631d866e995f16842cc8563018e173c0ae4cad8aba117c2b14b118b9e2c42655c44b0d2132a62b4855e994f0d1c3c84ca596861e325f9c18117e61572651c3bb0671328640489250c49327e4048c9d92f21e3264dcc410f993266605878c992f1cdc3484c958dc619aa649c5e10c4932463c88bf1191f2ecc4bc4c8d854e01d222ec1370a7e11742af4c8b843a1a4a644c7bf0f7a321e2e78af0990b203c49d4c8386b61e8a640c6430d2131fe10e833a98fb0d043d04b939726276463e83430d8226e263ec341000231844da4c7b9752262263cc56f0f4931de35a86a913492e4e4ec8b93000226d4639c35b18bf15dc3d14c458e5e2d5a3aec6e30eb92fce0d581ca972727645f98001136a15dc639802b00522e4c4e08bf111f6203c45187a506420bec6224b9398e600ac01487a517261f8c4f08c4505f60c1c19089bd11360f04623c813132e3122622c0f3188e0cea5c9c02b0052277462283a50fce0c9462f89d5113e168c405898f15d214e44e684290cc62e4c3c44bf393b200044da80f3138a15bc63987a5005600a435a86a917e627344e8821d18b224e419d880d05f622841904c45805600a44ee87ed074a311463acbaf0649317e015802918bd31ce000835b136931c61d28b9a98df2df42a44c6d92fa240a58ecb1d0a9131ae4cc88fe98c315dc3d24c47843a2fca60fcb6712652fce35a86a9183e2fca622c6a30d5e269260fc9d1188a27325fbc6bd0fd922be4178955115d2fd631e878897cf18f437c866c800300044ec83530052009c3c88981101e21446334bd189a6307a419c02d00522f9a403c085100e20ca113c3ef0eaa18a2000c345000101661cd836c800303cc000805901ee089c0e4802d0052009c09288491096204c404890b11ea30cc5e8839113ba1efc2d1852f1382)) (q (ReplayFast.packedGroup 6 0x1f244cb89991246349c3d14d75815602a437d877c9a4f0d6c6ba4b29815602a469348c1946617945948391118138ae1a083eb07d207241758a1f06ba288a460c7a306820d6c1ac8a1f1446072417583f11182230c4978624965328cc2f28a370f7a1b8c71583bb0782289c1838b29070d38ae05580a51b7628ec38d8d9b0f9a10d44cf896312c21d6c1758e1f94461b0423f4dbb8d521e7a481cde31c2628dc6c08a3310121edc3f187e9149628fc2f28903145e359c2ad84351b3635ec51d4d9b98aa35bc3e649039c56378c51987e3149617943f48a3f0f6e36042d185131b7626744cd899712fa26344cc8903121a22dc2c4813d1b22387c05580a7014a11e423f85370d82288c17583ef0f3204ec6cd4dbb9466179462487c90782289c1838dba9c57378c51987e3149617943f48a3f1c26360471583410156029c052847908fe14dc360813b14460d3c50f4e2b946e10d47158a3b1b171c6c6c58c549c570d04714c6a90f492b7e3728ade9c4f03cc09a8a1e9c4b02ac05486e30e5a1dda709c06300ce384c2ed4e238d6a2e126cbc71b147d36461dd83c11b2d0d9e3c685f50a2625e44bd8977131a25f44cc890d133a0d9a6b3c3bb010e018c1e08a27060e0e240af80c70ab90d9e6b385890f9a0bec09e83bb06ce36425c2c0ab014a2e12710c3510f29387e21a85489c3b258c4b04e138c7a1c047094e1b8682386609d8a1e9c2f105470ac78d191e149a709c06300ce175c03289b3085e19ac33886b9042a022c033802103ce127c36f4e118d62305a707c70b015602a43f486af0ef938362f28d98976b23ec5da831e9c1710542934e0987821f2a703c34507260bf418f4e05905a021256fcadf0f192e9e5d3878c9c07129424448db930a236c2444d819466018c03385d70ae636026f6c085105e255442280fa9a4f1c646934d819bda15c45214b0d961a3602700c70b1a1137b650f85a30aca37b45174dff8aca28ba6fec1c90c5537ee4bd897d124e37e62f08cfa9bef37e44be89271bed37e64bd878c9bef179467d4df587c21e526f9cc350c4937c64d989eb1ac534461aa8d11144537be3c68a42925724b44954ded8bc2354a6f5c3d1101937a639787e0901b203440487e1060e0e1c6f0c6d30f112cbe5ef87b29027127457e83850b4120363db806500c60ee2405c6e50cad2026409880d00ce019403183b91012289c59985930bb520264068a47074a37845218b2f0bbe168c66282fd1316263c404880b124a227c05380a50c4a072450f857106b61e9409d86c1019e288c1a1831e9bcf10d4079854e9bcb1b9451b4db39b6604d26f0cde1193f327c4c54de380ce018c2ed4de1901a377e5238ddd8b4633126edc3a50f6537661e887dc9baf1afc5114dd58dc61cbc3bc4dd39012262c3d6480d901a2cbc04580870b92184a6e8c08b010e18626e7c78f0dca2b7a6e6cb671311256e4cc895a9b971d3436c4dc998f61ec26e3cc7b0f9137163f587789b872b7c3c74dc1981a263a6dfc71b1b3136f63d287a30d761fb26b1c10d15f5203640688139496358c52385df0b46022c043806500c60ee41d287b11312204c4cb87cd07760f0451383070c2e164c1c44dbb8e362c9451d4db9874a36de31287b11b6b2f744924da3814e02940838d8386b604e26b1cb2f0116021c2e48616901b368c03180670c0a176c59785df0b46203452185651b06358a6d9c53708f1358e05380a51aa6358a6d7c3090f11360e59785a30bbe368c03180670c0a176c4068a430aca02ac05283411b5e36cc6c18b7108f20434195842f0f122d543614d838116019c222844d093e360c3614db386ae36c66a98a1e9b5f368c51f85a3165e018c03386050bb6203452185df015602942b2848108fe10542178435089a28dc51d878f0c5e25dc4bc897b10262024405893f126a249c33d86570ea2188a5aec64b16b920363f185670f4635c43f185670f3e18145198d7b101a350635a8a36901b28ec3f187a3068220341038d410fba0f4466c8a269a8328fc2ef87d90fc60bac6a08341039236bc18e83f105f61e0c17e88b70f12289c40986d3071e242c09e85889b5f0e441c987bd144e1b245834dad8dc61ef26d4cda907dd36ae1dd87dc901b228440689391136204c49f862f0fc602ac052820717f2196c371841508f234b4690c4351a4136160678d849b4f0eec6d3875a9b530eec6d3c7190fb9369605380a506820d4c50f81070ad204e26d1c06300ce18142ed8da18fca34a26cec1071951366e0e48a1e9b0b105429f4bf9840e2d92597c06700c62cbc5fc86050bad2fe65a485df00ce018c52585d70b22164c6c28a3f17f202a405586fb0ef21c646cd8d9d1026265c3e883bb0782289c18387891b3f1b4c1c74d9d92ee1e3435d8a4297f3366c37d808900ca1edc3b187e90dba1b6452181f30f0e1e3413f89770712204c1dd8bf89b371bec05580a91b2a1c643be87e91486366662087c89b2f2c9c5134d95815602a43bd87b50eed364e351877a9b1f35fc3bc4d85965e2d2403380630bae16446c28a430f1a25dc40989971b1d36461c48a269b1f292c2ef808900ca363c3218789060e0c2413f86e10e321f226c7ca4b0bbe28ec6c6c71b0f913616525874f0bbe02ac052808b0112019c4d9856b1af628ec3a6871b1b0628dc3178d85086611e421a867b1b17) (ReplayFast.packedGroup 6 0x207c670862b0ea21d545b28d5d01c201826aec29107da35261dd87e099c3026c4d7861f038e018437482e90ec1321606780a7014a03cc1ab81329693033c5218a370f1a25ec4be892712f22634431843b087a19d405380a50bd6152c311862501e602bc0e081c702662d241ab86c2969318bc4f3809b135e1d3c35f85011446239c4748985130e1fcc414881f001e0214030821f04020bfc13181e2962f0bf418e49378a4e2eec32d48f7946e28ac47b8937149524e6079854c926f18bc33a850b0a8602ac052808700c627ac045878d1c2a25fc4bb841512c6266472a894511fe11e4340854d08aa0874079801f081a168471e815d11f70f4419f48f78a1617ac3c68e1512ee10544cc8e55162d203e5a48a3f101e28ec49c88f70aae0d9c49b85c91012168c51b862f1456142c05380a5010e018c4d9806711f6292c3f187df1c96321472a867b128225144c6896311ea2414294854d019e037c7134c8588660edc00f840b0b421e241c0815c91f718bc28580ab014a17ac38d8d27086a395423f84150d82149c51188fb190a352249cc8f70aae203c2a180ab014a27ac0458e4891ef2d2451f89371aba1f8c40487df0776203c51d8e4b1bd623d447b88f9131a25f44b188b912ba38ac49c8a370c5e15dc50f8ddf07221ef437186590eb607dc1758ce1144538ae45d87e30e021ef41c88e2b0d6a1e826f5c5771bd6287a711c6e90cb137ae1b389370aae1724515850b0b4633326efc1c91c560fac3d0834f0d82288a6aec557126e0d9c2e485a3149617ac2a18d5c9aeb1f8c3ed4b49926e1fa435d8d74926f2d242b8893695f71f9c3cf4937926e28fc2ab880f1692150c4a1c6bb171924de1b38b49148e203c51d8809011201944d989eb00ce1d3c7268e4f0e321c6c7258a4b1bd61f8451383bb072a377c4c7898b12fa263449b8943117238ac7118a370e2e18bc3458e530f0e2bec29f80c10676395472dc21d0d01396617587609c9f155c4078a3b148e2d2472685431c8e2e343608a37144618bc3728e4f1caa105432b8e57926a26344ae8d249c9f203c51d862f0cf625044c6898b1c9d395605580a5086a11e2729c415085e28dc728c62f1015393e2d18a47169239343d686e51c4628da726c5711691353606f8d4d1325392e38c871b0fb6292a724c6b5090211fc2128454932f0c1c19f480f86ce265c2e486a90c8620242d18789172212742d08caf10261ed43cf880f0f41265e4cb864306ce20243c48b910c860194033849d0b4232bc1c2881316b61c5a4cbc6a90c860d9c2ab808900ca26cc4f585a31c92291c2e48701145619ac28584150a4e23cc4cc89971c961c6439f8cff1495392e321868a9c93018c03387ab0bba391e2b88e229c8b215c2934e4392fa23da720c3850f1138fe5dd865691af25f449b4557945e155c521856b06ce28bc404855b0aba26cc4f5810d1c7a235a426c97d109938f67188b91081a168271dc6d70b4138e617583ee9b9b1e0c2944d958dca31546e687ac8aaf28bc2ab8d949b4b15945724d959b2a018c0338da50bb936565238b0d8b4637ea428c16d0c491a2e3c486d90db612745864557945e155c51f880910a2158c2ae8e3908a22e443c486850d16365271cc56d0aae28fc51d8435143e3554222846512fe2e446ca89630f121c644a2862d0cf521461b385c9145628bc0798107143e35541a981c9130224b4428882c9c6f1e344bc88c1931a262c6ee45578aae15944604e358dae0e3a719c71b1c5b190c51d480d901220343ef4caf810e018c717455786ce230440485a31c5a1e344bf897b12c625f44a288bb124e155c6578d63081a16847188788995f168c404836711822d24716878d12fe258c4a2897b12fa22ec4938557195d358e5c887888aaf26cc4f585571ac6158a2abc7870c5a28ec21a85570d0219ec10e856d06760cfc50f834107760724315875507dd2e464d989eb172138c60438063060e38be185815c9c5b20241b38b49089a158c0868b55195f021c4d989eb0f12158c0868307061232bc24e80229c271cfc3ed48c18b4623045238d691bf71e3c6f1c9791b6726344c58cc49b030c1c3c44d678e321b6a460c80906ce1724515878d130224b4428855d020e287c07981c906a620b606f811e86cf018c03385d71b0228cc05580a7014a168c4608a4306ce28bc28985e10f1a37ec4bb8a1f133223fc2a4854b086a03cc6d94367901236041b38ae514750d9e4048d810b4628cc7098a371182290c1b38a3f105a292c2ad84350aba36944d989eb0c5e1e3c4bf8963128a19ec38c87e10662043446bcafb0f1120b62f2882d1b7e28ea416c67515ca28bc28985e513ce026c6cc878d0e461c844bc897b12ee26344be8999121a249c4ce88ff0c4a1f340c98085105a25d446b85490b0a0ff42204d298fca1cd43ed4d278a9219ec5d5cb3f12092e3605580a513d6022c23f848108461152481cb8d127d0d9e48188c11486378c6c08a331012168c3db87b50fca292c2f28bab06ce28ba5d5cd671b4a2eaa481c8c11486378c51989031a52292a481c5e516523662460cde31c26360440489031182292c3ed872f0fb61f7c39f871900ca018c69386e31a621ef2693ca3b147e1e7c51b86c11446349c4be895f1a49349e3608a23126e2fe2460cde3146617944818e131b02168c4608a3f1652))) (q (q (ReplayFast.packedGroup 6 0x263448648a9931a22a2431c99910c520c64cc8830904f266441348c39332242a417c8c3105d22b646188ac90a7230c429485d925a2172462c92d1225223e4968906858b258c162478592e61e12446c9710f0921964b6878490c725a43c2486192de1e1231cc9310c711476477851c90bf23c428e44b591ca12d2202c8c70809217646484049063231420242c5911e0b1214bc88d052d078e43181e2905f21940f1482790c2078a0d1c85f034505de42e8176810b20c40424823905e0212030c82700c120864108060900b208c030400f900a003a401c803001d1ffe3ff800e8ff71fec00747f380561fca72ec62f1cb9250e2b8894299db0d146764d2d8fc634b23d3c35d0f4d39a60238e689ce30c247384ea586ba3a9265cc64719712d7e0238b5e96b7190c5ad42ed81420bb2071c02901c5082e015820a81fb00ec07e40fb807603ea112c03d044910fe01f843e888300fc2204421805a108220fc02d083d012e013804a8a03028c280404d804e013277cc6b51aed3bd60548ef49b4715bc6d14d1f8d56347a659c0351965115602384548a1302ac28440ed806203b2077c03101dd0bd605482f485f302a417c41cd814e0732028c04100a1073e05381ce96b3011c5ac411180860442078c03101e10bde05482f6843700cc10d41cb814e072a11cc045047110ce01a8432843300cc10c42178066085a10ac03304293ac60188eb0876f00d41db4ef78d6e1e923f9c62f0c6a18dc007820b0fe626144334ef585320bda779c3071ce53bc60e4834507d53bbe0c485dd1ddb01cc1dc4eeb89361662774c49b0dbd3b9e22986989dcb126c36c4ee38936190c3a086d89dc3126c27a4edf93161e4276ecbc319fd227e4be889e9317262c4bc4edb83620e2276cc6fd0dfe01d276bcaf10f793b5613a83869da705cc3d8482990520212768c5df09ee18a2767c29306393b362df8ecb875a1ec2764c5f10f993b1e06d83ad063d2096030892110493b162fa8ec38a261522760c77f0cad3afe37186709d7b16a4545496192c2258c4944ebb8c5e2a32457c8af0109339e673800e90fb21f41c348cf92ea233a75cc7190e362a3c2268c809d6f0e4475ac0cf063d23364c388cc8f4f1b042bb87a69d671b046304eb1818605ec0774eaf809e04ca756c1ed03d60e1a755c7191d5310d43484ea78c421d82752c04f0aee04e2751c5a90f593a862d18624931726344c587ae9d3f1cfc3f04e9d8e321f8274dc2cf071d3a66360856b0f4d3a5e2808af395e6021274ac27d070d3a4e20a865a9d2318143f04e8f85ba087412a4e8d882a3a2621a8e88974b2e943c64e8b882a3a2627b84789d0f1adc3d0495b8dca39fa49fc95b127d3a163608d769d071b043d24e818932104a6c4c513151525ee6c4897a9cff1d6c3d78e7d97ba257273dc42d0cd539e61c7838702fa2c2a469c98511a539de39f8a8e9ceb196432f8631083d39ce11783369ce308d419f4e6f8b921efc736c59b0b320aac0be8b4d00e939ae3c68d3b0a9d21464c789270b7e21443d84e69879e2d62733c5d30ba201d26fbc5a51bed39962f486291cc713442a44e6180e201cc1d94bf386b6041c5f981391cbf119c2af4e5d8f1e2e943404e53806a19ba727c2fb0f1125ae4b587849c9b083c3364c31808a30c2725c3d1132d392639e83d30fb938f635e8e3986b21e82715c73d07ae1f72713c031006a14fa6f5c6af0ce5377e15183b29abf1f9c6aec6bb17a93386616831e990b159c29e4c3f89821eea5a4c3d90c1e1f7a4a2c20711ee2fe249aca13013123fe0d985629053261441448f7975e0c7247ac57115592276018818506c5207e3c28d5f0a91207601880350a811fde3f887da8d170d9c523880f1c6e290a343cde30f190d9e51b881d1012203c52183671476155c2e48a2b0a16150c05580a50b461e3470a868b12f225ec4bb8415143e15e44c6897d133211e424088f5117623fc21a86870d5a1a94294854d0a92288c51f8115023217ac52587e1077638e2345ca3b0aae0d9c2e48a2b0a16203c52185a30f1a38544bc897b12ee105420e841b131a25f44cc88f5113a249c47f85290fee17ac3458a4a8fef033c51d89e70156029c052809b135e15242a586230c4a10d407980af09a205ac23d813308821ab41a088d51446261c40f87f700c2003c10183a105fe0c72345c3671012022403289b313d6190c39f87db0f6a1a2a40ec55706ce1724515850b0a86203c5218a371012279c04d85a30c5e23dc2bc8113103a1e344bc897f12ee26344b1899911ea251447f85290cf62dfc340854d0a920b0405785ed1bd920764078a43103a20ae61f88fe903b155c21a83670b92203c2a185a31012290c47b8579146e28ac28580ab014a1e3470a8979082a10744c6847b11ea14a45a48a4b1b42168c2ab880f06ce17242a18a2b0a16202452188f70af210d451b8e15083a0294055841508f61e344bc898d11ea14a45a48a4b12f625f445d897f12c625144b08935087a18bc33a89e70152026c4d78a3f0d8632142a585ed105619f410e80e106ae09540fb86590dd2018440e898510520214171875f0c3e087431789e70152029404d89af04aa07dc32c86e90eae018440e89851052021415f834707dd20ae3c6897b12fa249c45d897f12c625844bc898d126a279c04d89af0e321c7c042882b130e) (ReplayFast.packedGroup 6 0x3d245588f65154d3d262858f49139a281455d85a505fa1f344ce899b1c8631b443288c70a4e345c2a484010b0a129406c8f7e9e931e2c7a487cd1e9629d27a4c2fd0a1626744cd8e4318da21944638b730a9216942c284d71edd31f67a487df1e6a31f453b8a87137a27d45128a7d14f629e42d2850d1f0e2ecc46385271a2e16242c2841b01c203647c5888f18d6268449187cd0f9218940c984d905863e367a381449f1715242a58f81032e23240a282ff1f131fec42c4f8794ee29ec28685a5144a27d44808925133615242a586230c4a1f343e484d103220b0c403882311b223b442d8f890b12243c72185271f0e107438d85009f13064405b816502893e1e53b8a7b0a1a1694293841b08813e161ad87a09f07135c7c088c906063d6a7c0c62f0c663dc263ecf3518fa3da654b8a8d17f6299263ec2fd1e6a31f44e68a0515762a6c55385a50a263df45d988c71192149c68b858507f603642528f690a923dfe26b8f6d8842232c46987f50c6e11027b4c88f13423cda63ec2fd1e6a3da42868f6d14ea28844dc89f10b4a3df45d988c90a4e18bc3298a6d1ec21aa463e4f7d93363cda7bdc8c913353db679a878b1e963db27bcc6e30f753d2e28685a51ee6240449285490a96188c5c983430146134401f82070a1a3de431886331ede23cc47e88c3114a16242c28b17027e050c2518f4a9edf18cc318862f007e345c06c8f6e9ef314347bbc2fd1eeb1e1445289989ee730744cc4f71807e135c7b7c441001e23627b6cbfb15493dae4fe8a2d138a0bf44648f610c5e0d0454e86a90f413da679a8f6795623d965fd8a689ec71b8c2d187ba9ec30bf45d98c1d11920c8458b86310c66038406c83970fea33547afc5b71ebb10742934f5b89121fec46f4f598c5e23227abc2fd0696081c3c88c911c2a25e44bb8981083a106c5d98c1d119231ac4958d17063a18cc2a4862301c203641cb803f01462bda7a4c7df1e913d5654585e115113d4e31785e11ea31cfc54e4f499e6a3d347a48a71156e3d3e5fd8a829e933d3479a8f4f14ee27d45128a7b14f21694286878d1c1a25e44bb89811766231c6358ba91256345c2c485850a961f3431180e101b23d227a7cf4d1e6a3cf27a6cf35159a2aec4f08a19149229d45438aa5152e2ac410385130f1a16941a582fd12f238545d98c1d118e232420e841b0a520c742c486330162059c7a5c39715ed2fee1e08bfb13313d260cb8145099e0b0c7a3cc0115c13d164f889b914421f341e483c70f1a16944bc89811766231c464892b0a5216242c286310c66188c05884cf15c53d0e46e84889e83144c2a54f3f8c4a30842db8b029e7b0d1c79dc7911e7325dc5d48f3787821f324ccc39313313cd679a85e50bd62a6279acaa50bc22ac2799c26f0db93cc629f84070abd3cbe2d48aac9e5b1834307801a9e571394277847e9e5309f473c4f2789fe13f45814f2588d211b43bb4f238b522ac2790c2d305ae07d278fc2330d313c7613e8ed90db53c6e76c86d89e33025c2758f178dc20a7c13f4f158d4a1a42789c08d0122184a788c0470086157a787c4ef08a93c360d8815c9ca700cc7294f0b89e61d3430ac0930c31184630a80950c213c26048808d0c313c1e3b187690db13c1632487889e0706d40884f01884611e277fc6450d213bf667d8a4e9df716a45534ef58b522a62753c02103e2127c3704a1b8c92192c0114971941e25c250bc53f030e14e24d5c8090b8e26aa509c10d0671283e1cd87ae94170a6436d4a078b52241a501c69308ca1a624ffc39b0dca27a462b87ae93f7010c022833c93ef01c40ae49f3808e011434c49ef8db20a7c38b49eb8db619c44b9c1e712e527a61038b6a93bf0d6c52b49ab8b22172c14f807492e325c43d649a78ae238a24ccc2fd06862636103831c88bb15cc3d2810717e611724c3c49d082526162b8897d8d6a1e9214fc6d9053e1b824bac1c9069e0fc24b9c29b042925c62d48a7a92df08145b2496d9172257475383f092c3189c4b087608047275c0114969938e25a24b1c9c312c525564ef8954929b276c4a6493193c624c2496c9b7125924864e989209227273c489490d93762432485c9bf1215241e4e58906813326cc04c48f1936623c2477c9b111dd01060178040806f26a401b48b5804a22d24b5c2c71de90146017805080970274025404d813a0132025c0390095013601c804c813326ac04c401b8036026200cc0190131005e00b80988047283c011496993fe008a4b1c9fb0045255650b8022929b284c01149319436008a496c9ef0045248650580229227281c011490d93e6008a485c9f70045241e501802291e327ac01148ef93d2008a047c08f004502360468022808f011c0114045808a008a020c041004500de01b8022916b269c01140918122008a021c0430045018645a8060801f22d400748b3916a22ca423c8b5108d206e45a881a810b248404248039242200a41ec9211079208e4aa8822900b255440247ff92aa1ffa475c95511d523864aa88e0912f255444b47fb92ea1fea435c97510d5210e4ba8842907325d441c481992ea206228ec9870a3923964c3894c91bb261c46e4885930e2212434c98710d120de4c3883691072614441486f930a21ba41fc985107d21964be8864880b25f420248c9931a25aa25ac98d0969078e4c681e2918f)) (q (ReplayFast.packedGroup 6 0x29c47dc8ac49fcb0bac1f44fe3820e0ce27f0c3971fbf080c18e4fdd91a6232a7edcfd712d93f6617589749eaf1c047ab8e670f753f5e2b38fd58d6a1e7a7c7c51b0a3205045714f6985d61d7a7abc7150c7a1ef4153829d0ce21b6c36f842909da32d24b6cf3512da19347b48f57152a2abc50a89dd15462b3c2d282fd1e6e3e1e285899d1342390c6368f8710c93d5e3268f351f9e3d5c56689e1143229d45528a971f1e2ac27abcfcf1e6a3d5c5508f3914cd3d5e79a8fcf1ead2c6658c89769eaf3d5c556878d12ee2ea43e48fd38e323f427abc2fd0c9a3cdc289899d1342390c6368c0b10ca24ac2a4854b0f1a00fc5c98a930b4a3d5a7e8c63d0e021b643dd87bd169a3f227e7c6b51f953f3620a81f719613f2e31e87010f761ef433584c51f9306242eb4fc78ffe21127e2cb7d0f913f0e06f85a50a513da64b68fbd1ed13f066248ef11f7f20444d14fbd8d6a2e027ddc6af0cd93ee6175834307d13ede4ce899b1346227c45488111f6b0c7c1b68ef107d60594058818f1f67051c071883910b13ec64648faf93361f227d6c63b0d3a1a427b4c96d1e6a3da45658a731e722b3a7b4c2fd1ed22b3453a8aa515620d2c289879112f23074464862d19b607dc3808fab885e19c27b4cf351ed23cf45384f699e6a3cdc4ce8c0b1ed2268c4088f7d1152307417e851f07820d0c1c98ef1063e0db41b58b1707d204fc0a181d504063e7e16f8f9981c62e5441a4c7d8c7619aa4b6cf350c220d8463e896d15763e6455b8f37134620441e083931de2295c2ba89df0f453e665358f399e7238824b6c61106c231f44b68f351f3e3e627d4c3c9078e2c0a7d3c78706713e7e79a8f9f159a3e9653a8fa393323e865a08ca69f3f2fec5388f9d868e1e441e08f9b988e25da4b6cf3512da3e665528bfb14cd3d9e08a862492db25b47b34f978d461e827c5c4a309113dd62ba8c829e97050c57b496d8a260bf44b68a751e9623247be4f4b93e226e417e851f0c6218cc1e08393189226744cd89a3113e22a4408836d1de204fc0a18a4d0fea15d441a87a301c60d0418f496d85fa144c3c5896d1e963dd45678c49133a3e2c4324f7585fa144c7ba85130f1618b47cb85d3101e3e2c3e689e31cce2664578889b0f7a230c14e858509061b7a7c5c6330c6218bc289899d133631b446385490a9616242c28b9302863dc27a5c2fd0a263d2c43188c91266266c3e68f8a9e97168c7a58f979f2e26641a18393183a1eec45c86fb07d20bac5644f978c6618c410382fd0a261e2c624899d1336227c63688a90a92152c01f8b930f7e0e441918b1706da02bc1a481411f2b339c42080fa92db0bf4289896d1ee93e2e56782070b463e2a7c9c83910413e2e7bc865892db25b47a5cbfb159d25b67b986330c62144c3c58901124a15242a5803f1726067477e896d0c4613444cc83bd11362b844618ce7016e16227a4c5711b753bf6051809f0c5125b62d18bfb0f761efc37186fb07220d0c56482eb12d931f663e83bb1e923d2c53b89bd13ea298c53e8a7b14f2169428685e11dfa2a0c1a587911c2a25e44bb841b176631ac29480e101b23e0e46385891f16161277eca7714f614342d28efd176614a406f8f6598e6293a77eca7b14f2178453b85a5124a31cc77e48e190b623842444f538c5e1cfc53f4f4b9e963d547b58f531eca2a642858f6c9ecb14342f08aa114ce271451689fd1ec93dae54d85e1154d3d4e17e8f6b15462a646ba850d0b4a3d4c43188f31f053dae17e850b0bc229a47b58aae9e9b28cc00d80170032241a7a5cf4d1e962a3455b89cd14d6281454d8aa71f1f0d2c17e850b0b4a1e444bc897713022ecc4648c6b1f0f24ac2a48f579ea2188a7a5cf4b14ca2a2c5448a930a260bf41a5879112f2232473b87da9e973d2c5508a67138a28b44fe8a990696081c2868f569e97142c7a58f6d939228045188a69155a3d96103834b1eaf1e447b089789e970bf42858f4b14e23d5c61ec86318793d5e7a58f650fb53d2e2d2850b1eae3d2a7a6cf4d151a2ae44e68a0515362a9c6ba85a505fa142c7c38bb3118e232429485270b0a100c06c84a51f1e152463589230c46133c7b64f918842003c4684f8f8b4a149c252852901b2100c50289cd09ae3db27c3c50b05fa169448089250a92188c2688f8710c6223447988c50a4e16141fa84a90842236e46d88ca9f0f169431184d1140a27342008f5111e6230c2c485850286128c7b6cf6d0c6e3d6a7b6c73f15653d4620084d10a52149c06c84a91ed93d367a68a6515162a2454a851305fa35d47ba8e778c5e39da7a6cf4d15462a646ba850d05fa16947c188f310c618bc7a84f838a52037c6398a529e9b142c7a68a69155e0bf47b5cd751eea18bc39f8aa89e9b1694285878b05fa3d2c5398d751eca22345df8f4c9ecb18bc39f8a6c9e9b142c29480df18e629327a4cf351eca3d247a687cd133a266c7218c6d18163dac7c38f8f0a2615242a58f8314ca38845494f83918e2dcc2d285290b0a149c05783fd094a3e0a7c7caa11c42299a7c3cab71c4229aa7c1c03f1f053dfe17e88c89ed729a47b4ce2115593d9679a8a77150e26f44fa8a7d14f629e42d287cd1f0e14344ce8bb3118e31b46918d170b12161420d80e101b23e2a7a4cf351ed23cd47a48a9b154a299c54c87cd040e14347b5899a9e93) (ReplayFast.packedGroup 6 0x12d41e49043208f0d0417e8393068a0db452681970f4615bc53390458a16152a821c4b507921f24820c9a3102232261c981c107d512d63e4899f1c3a266c45489bb14460bf46448281072e2c443dd84b50dc60a0c3ad86fb14dd225e1cb82fd050a12d61e0836a890b267444f903d134620444cd88a905fa0f041c98f4707d20db41b58b17063e020c05881d5028e216442d886b0ff6225c402820b08360bb42db84850dce13fc25a50358b7640d281fc50b10c940d60e38624991332241a0834518be2932644c7c9133a227c4dd8a23207a40d4644503d85fa0e6481dc0e1063d40d64cd88a9133a227c4f88a2105fa15ec1e083931e8e0c7c1b6836b0106407606c81d517393d1e4d18811133622a44ce889f05fa0f041c9836d06d60c7c1f480b1028e0ac47a34e6f907a40747379035159d40e600d801700893ede5398fb7159540de18f816706d940d65398acb0af63eda819cc01110a09a41b880b1028d1a6e31d86f90d3540c631e87050ce11a6e34d866c9f6f0d2c5228a1507823ed43e587cd09be17c48134e6f9cde29d454b8acd0b920d2c3df87bb072240b43808aba9cdf39bc7db8a92a05f1b9c27f8758a013081c3178bf90e4e40227dbca65069627e45148fb70be217bc813c791204b25e44c18c1d11522044810c2fd07820e4c8124e6fa0420d0c81085c90f7e1eec1c8881d204e3cdc2ef8e6f148640b43808a36a05b081c5b78b16a057081c32f50278af63ed2810ca711882172440e8a231cda177c79b501d907a15ec80e8a9514e62b3c1a190210bd62a8c2b38fff1f6a409c55c86af0d3a2b1c56090298e363822813c7a3078226641c98c1d11723bc4811c35b14bd408653983431f6a3cda80fcac70e362b027dac9a31022266c454899d113e0bf41e083931f69246e030891b0b8940761b0901d1496405c54b501d85fa15ec80e8a2b1386299451489f91f6e177c2f885ef0bd62a247368b112046407c546871507820e4c81390210f9622ec45c889f11520c7c1b6836b0162059c601c2bd1805409e1c982fd133a266c4d1889f11522044812c31f06da0fa477883eb0162059416f80e310723812811c34106921e8c2b78a50a03f28ac4e18fb70bbe17ac5448e6d0b9e407c45d8af120431ef41c883c107d20bac6ae8a909cdb1efc73687baa03f081c4e18a2b113e322658b839119113ede17e857b07820e4c1a18fb70f993ece0588fb2a03b0d8480b85c90f7e1eec155836100c60eca80bc5c90f7e1eec155881d1cde3f4c0c28075169a167c0618f0c9fa717247b6c5710a793d862d68f5c93971cb4348496d915a268a41ec2fd139625b441e89e11432292453a8acf152e2ac428685a51eda2b341a5879112f22ecc60e88c90a4e18b47b08abb1fa62c5c1c88b82a02712a43154fd3882a07dc7e8c7010ce13d861038f609edb2a5c2d2850d14ea0bf46418a6106923d1606f9012907b0bf44e5896d1e8a20f41a58fd10bca17c42f78a8b139228045188aaf1eda2a9c3c8897912ee2ecc60e8ba91fa62b8470290171192406480d85270a520fec06c87fb03b2336a80dc5bb0b6e2c0280cc34b1fc30bf47f05017951628044e4850f0a221fec0fc8cda9edb0d2c3c88979183a30643c582fd040e3db480ac32120071dfc291865a9fa33ce47a2483d907a2a545578acb0bca3cdc2f285a50a1a26744d18e431022333452f856f17f62ae43cf87a30d5e0d041e0839307d20bac563483d907a3cdc2f28a8b155a3f448015013999a23f4452901187260c7a7e9c3c71fa61f2a807c853129140360fc820319e5402e57080b719cd3f462f285df05fa3f446418a549fa3081c1a480df0642228459f856b1b7635742ad8aa9155610d462a4fcf976e14ba5dcc0df1772333241ec99b118e267417e8361107a2a4c556850d0b4a179443285850c5a120c5fd8ab71fa21c043de87bb0dbe062414e82d30bae09fc26281e70ce120f641e85e51f9e400e55390018d6a2f527e7c99d113e266241ec83d17f63f3c5534fa58a1e14443fa483d97f6268c408899b118e22a44ce889f05fa0f041c983431de20db458b831f07d60dac1f48b89027e050c0fc8203013e0bac16f82691116221c41e882501c6169c286858510ca100c3fd8a05141a1abc7e54f4585fa29cc5328a690bca3e945388c410f921c647a28fd114d53d162f2850d1e893e9653485e507820e4c3e689a310223bc45268c838ade320a79dc51b0ff5272e7d289cb12da4004801834b1f462a9c2f28f3a9ee71e3c7b98978a013196c57084b11601401e42180fca00b1bd40308950a007400c5538ab70bca159c79b87a3134620441e083931de2277a801cbfb0bca2ab42b387a3078226641c98c1d11723bc41ad8a54a0033e944b68a690bca0f041c987cd133a268c60588111de229342b49001194e29c2800cc8314993ffe2b3879e9ffb28e45048b029ff7081c7f84fa5939625b453a8abb1f4a2b342b387a313320e4c60e88b91fee3fe61758d5d15913fde4ba835b14c13fc660c8c1d0cb636141904fa59f4a2aea7edc5691467041c2ae49cb9fb63fc42f289cb14663d5c5574ff58a3223227f9c221043e2b8a7edcfdb1fe3278c5258f57159d3fbe41488ca9fdb07dc66d4fdb9fb63fb45398f3915953fb679b899d1816329c4ed8a431ead3fae20a8fe98cde19ac15482149fcf)))) (q (q (q (ReplayFast.packedGroup 6 0x17bc80e44179052105c57050838c861a62840c7bf0f7a1c5458840d790522b8480d907b1992149c20e841b19aa035c673507f8d4a30da737c82915c2406c737907b199139be06e80d3082f335420b8ce6907b18cc3188ce6896b17ac822443785fa20f4737843714e62b3c25a8a5f06920f04836507da036333483dc50f0a22339a83cc0b701f941de2f58d8ca0eb18f4336507383d609fa25aca73068612d2837c7fb032e21640a344b594e615ec8378acb0782320c5518c49133a266c4d188a91022322425a50718ade28ca837ca45142a1e444bc8c1d07820c6e18d8cda886f39bc21b883c9ff3038406c8cd510421fd470bc819043e012c12444858b46385a21bc48514ea0d0c17e84371ff22984836c393208d41a62bb8fd49cb7142c552443794ea10dc5668a491432278417e8e5b154a142c7fc8a6101be0e4c1de83bf03920c7c44d88a3183a31ac5df892b1172345c73289750b7616dc41482e519a93fe653a843718e62b327e3cbb51a2d396e17e83931906298406f831f183a22e47fc8974886f292450c89e105fa15ec1a5879112f2260c5d98c1d1152204481e8fe10726336c18f81f901b2419c21b8c89028e0db221bc34b0f2225e460e82fd149228644f08393063e037c06c8cdb03f23f8481e897718d60ef41df8e5b195a2a942f4850b0a96152407d84371f8d419e42c885b0ff620142db84169cb70d2c3c88979183a0bf41c9831f01be29844bf8b3f0776041c833856d1586157c21a8445112e1e2419f862d1cb5225e184830b12611216242889720d20d1c538506b820e419a834c343112d419e2b6844d0abd419611a84532071418604e80a10499410e15b82c1048939b615e8b02995b1e444bc8bb319590c6e3c8897717521f342f785f10f9625e460e903d11522ecc0fc802b05fa39b44548bb3040607e4103802b05fa16dc80d900d104a2b844648727057a18e41fd836b063614aa736cc871cda143c2938fe787f62322736c7ff0ff6216c7028147057a0dca6efc82915c2335480d841d0a5d32b64148e0515c2335480d84170ff6321e28880d91991105e28784170a4d225e2428897208617ac2ef83c1072632b4643902d1332307445c86fb1fcd321e1b08c8699b3302c4554c87990e018c03285571cd932b617e83c10726411c2bd8485112e33643e58719208617ac2ef8ddf162e229460e898311720fa416e82eb0f222b1452e8aa10ef2041c6564ddf8af6121444b90430be217bc2f583c119b21f2c10185df06c21ef43dd85cf1bbe0bf41e08393208e419445289830f22418452e506585fa0f041c990470af640f418f80d920c2297450e89ed0f2225e4454836d18060daa830c2070e320e4c1e09061114a30744c188b90f222adc7f390638d621dd2830c1f907260f0417e857b207a0c7c06c905b11560db41b58147057a200282dcc0b0f2241665509055820e413e2b6855ca08715ec66c8f36a03b2f443114cd9933a227c7f0903d05fa268c408899b11520f041c98c8907d20db41b58b17063e0b7c80e489785fa15ec51089f114e20f041c988970f221f2c3e689790be217bc60e88a9207a0c7c1b6836b01b2300a242c485068633627a3ca1f1b4628ba697cd2f026533662428f47209e0bf41b0905520b2177c2f587c720b6336445588bb20861efc1c8905f86da417609e859aa087321c371871905fa0d842e783931de20fa44a282eb20ba275c8218b10a0bb0d8c4e389b713a615bc615505b86c2415438c87bd0f760e442e78b170766307415188b920b61c64821cef107d20bac821505b8d761dd282cc485209e33644ce8f36a0af15ac6dd504fa082081c1b08f370bbe41542f88c87209d41560318065101e39b61d987be990f414c6438e6ca09f0d843de87bb0b9e0ecc3de82a30f76173c40783910f8e17ac2ef82070e320d8482b8c1d11723bc41f4904f05d6415482150578f7a0a8c3dd85cf101e0e4410181f9040e1c6417e857b06c240f418f80d901be413c82a904305d61c8c1f488b911520db45ce836aa08701ac52d9043153d41563578774a09f01ac54d904314ad410682783c92081413e2bd904e9e8f3d1c704899d19b3227c66c4f479e8e3822828c63d0ce13d1e24290510bde17c41e0899d113e40f4103857b20aa268c408839307d60fa404f82eb1e8e28143858a0ca0ab267444f903d133622a410181f905fa15ec3de8391063e0db41b580d9028e216c5b689a310220fa416f8268a0a31f244d1881120a20f246444b958b6e2e5466a50538e02273a828c57b090a1f24827c99d133622a44d18811096941362bb8dbaa09715ac24044b5913e40f417e83c107260fa458b831f06da0dac16f82e503f203645ce4485896a17ac533848506821e8c2b79049868a2932242ca23137612d42ef85eb14ce39b458885cf05fa0d8424287190f8e0e4c8218a4d208f037c7788c27063d410e2b7855d0ab60414080815d0b4210347888af12017192c13986da890b26ec511857b144226e44f884b50be2177c7368b1105020f0424287ca896b27c44dc8a2105fa12d41e083930f9a26744cd89a318da22a4408836d06d63bc415e8a4d112e0d0482387a30ade299c28588650a92152c0f084dd0802402a44bc9a31022266c454899d113e0e4c1e089f1137228842bd8b171912225c24244b58f922674636899b1152) (ReplayFast.packedGroup 6 0xf045b680a3013e29043158c2f1c412db65b68c0b1c4229742f585df0686416a5b6c5eb0bbe2db487c905914b92db645d88ab0bde17c42bd82fd07260d0c1f4836b06da0b7c1728b6d14222b84600814721162edc58f4b6d8af6321c0a3885b16da208c0038268a1f30d2c3c88b41207943de1ce87af05120daa87ac3c9078e2b82879c6f112dd43c61e08fd6a1cf03a40c5436f86d60dbc1828146a1a715cc853509d86120ce27ebc3951a0933862dc8cc492e333cc2934437886e33844b88a75213a2a5c8738a75213a2a5c7918cc5132624ac4c78c0b113e27a455d8791159a3f5c7ba8cfb14c13f5e7eb8f3492e3338421b90d3068625c2877cf7514a93af62dc8ebc92e3338421b897121a729a4864c3c121d5424e31d8c1692e3338421b83c1206e43ac4e48a01146243243c88aad12e2226c4528ba9132a434c3e64971a1d628c450089c9206e424c17e839b06c22c5c7f081f921de295486b87cd13362f744548971198a0db41b584b3214143be87590ef13122ea46248c83153143be8758b8ea1db295c54d906b1565424e17e839b078243ac4e48a0114622a2c2dc8cc51312229c5d4836b0f961f3460282bd0be2424a875c5a90bca331463d87cca11b2a3c38d8a9093cb1224471806113ca003a7b6c4a30c4533868468ce114ea2a5c7b690e786960d248738acca1d3065c05b8146a1cf3dd45304f6da11a338453a82fd086e0e6c8568acd1eda263c44f831f13d22aec0678a9721bf15c4217853e9edb2a5c53a90ad159a0e6c6628f6d11422cc486f50e583d21e2286fca970ae2437a871c19d0326048a870c1a10bd22b8286fc5a30a7210548538dbb1576351c5614f6d8b460bf418f80cf1ed942b66e08cc50b462dbc1cd8a97205a2aec17e90aca1bb0aec13450cf9802051a824c89f115539b65b7831e99c342342bd8437078233845328e6d0682433c3e6899d18161e3453890490aea1e8a86dc01b002e436600c890ca19f0d042f58a67219e2f6453850cf869a43168628a4c9cdb26e451082fd073640dc73687cd133a266c44f8bdd11522c5c18f8cc506da0dac14281d5016216f441288051116216c86c81469cdb40dc4f88a2105fa0e6c2f885ef1cda263c4c4889f114e2ea418f836d06d61f2c0588c029cdb17ac53385ef0be2177c81b89f1137228841cd8cc50f5e168c2de8e6d0f2229c42b38fff0a72433622d855a9cdb0bf44bc8977183a22a45d48b1706d61f2c1498e6c99c30d0c67050cb8162038a85ec019129942be85e8a5c99c3432c2bd82fd073640dc85790cd171f40dc17e839b198a1ebc2de8b8f19c21f344ce899b1342227c454892b17122c5c1b6836b03f23bf4850c82521413386662861d0bd6177c2d182fd0736433c86d809d145a3f6c6428b61143a033c0798ce10245436e662861d0bd617c42ef839b0f5e2e3c2de903705fa434c4028005007600e44fe885b1fb6051c4f6836d02462134455503785fa0e6c81b50a1a142222c86c50af8af60bf41cd90af219b263c4c4889f114e2ea458b8fe1063e0db41b587cb0f9a07e405882bd0be22e72857c57b05fa0e6c66287af0b4616f45c790af219a1f344ce899b113e22a45c48b1706da0dac66a81f92142220c86cc07f04d14336662839b0bbe17ac30e90cd219f30cc4e28fdb1369433686490d30f222842865d0cb0686433281bcecd131e262444f88a7206d43364fc8a29138215ec17e90cf1d8e435c8664ec79d9a315c76350d78bde17c417e839b21a6263c4c4889f114e2ea418f836d06d61f2c86ac0d11805434e2f785f105fa0e6c66287af0b7a2e3c580882515c2253c86987cb133a266c44f88a921420db2869c2fd07360af4391836b0de622ac44f89e8971f0bf45c750cf9452270417e839b219e17ac624899d1336227c6368bdd1fc20c7c6628ecd218216f4868cf9301c5433e2bd90b70bbe43367da87cca19728a44e0857b15260d2c3c890c985fa0e6c4bc897717ba30744548ba9198a3b341b687cd0b7a17c485050c783aa0a14134483f907e03ea05dc54f0a9202ec07d50c58bbe17ac7ed8a66a187033c19150c1815e145c2a550bf8012038a85ec5df0bd63f6c55050bb8ace15d452950b98052009c63350b794a241c454450b58f222902859c42f0ce542c60838136a06740cc57050af85fa0e6c5208a29205a28d43c88979183a42b618f80cf215710bc2a050a99146305409050a7885e14e2852c1f915ed428e28b80b70a95428617e8fe1063e2014058885b028d423621b908d14ea42761a1909ca13f064c312509d8b7233144c78c0b113e390c17e839b0f222c5c18f89e9159a07dc06f8abb14c2320c552850b1a46426e43284150c5a426635a866ea11b10dc1e0908ca12f0bf44c78989113e2194453836d06d60784134805b0406051c84ac0d90645424e17e839b104620a442d9091198a1ebc2e085c319aa2e3e7f08289171e226a848c2fd131e262444f88a721160db2846c5b9198a26245d487cd0bde17c43e5839b05fa229c1b582bd06da263c44f8e430af620cc58f908d144227c44118ae110b6051c07083230a52075483d508d86864232847c0e1064542363e685f10f960af444f857b162e3f84400d08b03f22002845c2fd207a0c7c06c8146963f144458f4bfd8bfa2ff2844c4dd0a91421e2fe8c6f18c542162dc8686a03b)) (q (ReplayFast.packedGroup 6 0xac191511b81421d7a86acc6d0aa141666628db50c453e660518f269b37253c37948018736331476687af0b7a1bc466a445d850e10dc4008a73078211745328d9b0bbe17ac5338f9520e229327cac34520b1366e3f48a6f07821f344d18811224a293417e8393133622a41b5836d133a27c44dc8b9514ce15dc1ad810720d625f42af8a6d14d610d46cd4b9598da0bf42858549214641144328401032e07847ca445d850e2004539836108ba177c2f285eb14d2299c2e4856716c2166c29e81ad018e3edc075815c88bb20041438a7307820bf43e6899b134620448928a4d172a29a42ba8a2306b638a44be845d14da29ac533862f0a2623225cac9a310224494526857505fa0e4c1e0899b11520db409e85c90b3e14f429c840901ce44244864801850e10dc7cc8801152a1fb41e0834320b2297c89a83430782416452f839313ba291450a82fd17f61f3455c899d1336268c357889f115220447f0903d162e0dac1f481f905be2e547c38aa306b631e2819c0f320893e7e28585489d731aa461b480185fa1fa44008eb907820e4c1a182eb07d222ec45c88b7113e22a45d4831f162e3f841b687cd0f9630140b381f9033617943918a01146240ca75cc2fd15222aac86a85e50a1a16941e0839313362fec46488a9118e2ad4316836b0b0a098424187010dbd20062bd8eb91f3e26744cd89a31152204488d8800a277041c2b781389c5315dc7144d83820e15bc6c151398aee1aa4894c35b0f49200644f82fd15220f041c9834319120fa458b836d06d63f8416f88009f3f15ec17e8f9f1e6e17c41e0839306860bac3e583e90e4622ec45c889f11523f8418f8b1706da0dac058816703f22e727cfca5b07821f3462485df20e22a7a75cc3491f3e44a475c50ff8db242763da85989d730d241e08c490f961c6c82c8a89151e1aa475c505b8ad62b927cfd05b15213e6617e851f213a3e6455785e507820e4c1a187cd133a266c4d1889f1152204458b831f1fc20dac1b6912507d207e409f81431f3d409646189229f33147c81290ff133a266c4d1889f10223e6288dc3c11f730e4c7dc4f9991520bf41e0839306860fac1f4831f162e0db41b58fe1038e0b7c0588f98a1ff40941e087cd0bbe179487f50d59a162aaa812c437050e44a481250bb89c61422812c3490fd20f0417e87cd0f9630142f285f1140228c45558393224a409439188bb1046227c42d8cdf063e03440a3509d8a3e15ec1e0909d223a1f3462485df154644e43e685f1180a1f2c5228a150af60bf41a48393224a409445d88b9113e22a466f831f21aa0daa84ec3c1050e44ec2bd851f06c244742e487cd1892177c85d85990b3614f429c8fb701d6039c204835b223605744b481af035a427289dc5c90af6147c88e90250f9a04f42ef859aa26b177c2f59134a2733f6c52f51378ae2429a89ad071154544ce64291319f6e166a897d10d0b310a1e21b82870f561faa87ac6f90cd537ee67390f4863716e46fd4287850e310453883430635410633889730dbd40864b9866c9c1716ec0708d16863740841438c4115262b2c538899b118e267472182fd20820c6c556850d0b4a23242c2862d09062fec55b87010dbe25cc7058670a0830a1c8108c4114e24104549512189fe188a88fc30b0f114086143911f224229c4556912906862904508851f134620444cd88a9133a227c17e8fe107820e4c644902106da0dac58b831f010604fc0a18f9983f23e62896c4351b3944ae3f78436a22b16ac88a512993462044892512789fe1d7a892c3c122470e4c778512198820a1a88fc2871882147c2bd8a71223b0d0c7da511b8b9215a429e80e70a722074083855f080e44240235119933a302c710511786122d1a88ac13f0b110a1e1438f36a22711042a8511181f61542887cfb70b3d44360d8859ea2170c2448651098612441e3258788a20b18a42558624a20712bc3115101846e1a6287dc231066d3ede0bd80c301d90a1e14385df0bca3edc5658aad0b92166c09e83c1215e409617e83931de20db445488b89f6f1794143851f1f6e43ec1a6879112f222a42f285df050e0bf48128a690b92166c09e83c120d9409687d834d0f2225e42f785f10bca0a1c28f83c1220228045189024a20322a42ef82fd0b92166c09e906ca1f70a1c2f585df218a43ec50e8fdb145943fe79a8fdb14a943ee2f585df21f627b47ed89fca1f70d2c71085ef0be2147c8124c038d3e30da5b6c2fd063e0db41b580d90336300a143c2871e6e0c6e2f28a01146229a45458aad07820c6a143cb6d050e3cda1b9c7010f810a1e2d182fd0bbe43ec5388a650b3604f44f889b9144217bc2f883c10f960a1c64c88aa850f0dcc1b68287057a406c57050fd89662c0287dc61d0bbe168c17e859b027a0f041c9836d114e22dc1a183eaa0db0e4c1b6431b869638844bc8c1d06352db65b6906d1e6d43e60fc8320a0db0bf48368a7114ca422e1a68d5501be25e460e9010a0db17bc2f8834920da28a44fc8a93204a355266fc2fd0732337a836c34920b70f0482cc2fd20d9409e051809f013a18ac092884d124d2db65b68a7114ca3cdc4f889b914420bf42f885ef07821f2c1a38393190e1e444bc8bb3183a22a466d903d06d6075414282bd082d2db65b68f36985f098436d4b6d8be217bc5b68a2913f22a4c1a5902696db) (ReplayFast.packedGroup 6 0x1d6249fc71b23521f2431786e5007e136c49f895f12ba235c6b68bdd16ca195c62c8c4b0f5a1ebc1fa91ad11aa10fc2a291aaa35b12bc0e988cd19ce107c28891ab862621928d1c03f234524fe38d91a90f92136c01f87cb127e068431786e522361d6440388d92356195c59889910c361eb28d5c4db07ea17ac21f51a98dca266c8d3cbdd15cd46962b3855aa3472c048cd493f8e361b9415f82b5189624fc3ad51a1873616bc8cfc31f176e14a28cec60d0e921f828cdc4db03422b828ccc22f06b2096a8cbc0d106020c7a8cac04f08f93c5e3c38f16a32710ac85b51918032006c021518f8bf2318a8c6c34b2059462e3968692a31314546735187882a14e28c2c4152185460e2868588a3030304076517fa18e0daa8bec0df1aaa2d065a0831ea2f707641054d358a1634d2854c029004e2e4c5c490a9136945e64298908a2ef18d44325175896645ce4128d9aa2e32624461858496331e3c2858b18a2df22b44ca516d828604fc071516b977e22328b4c2e307d1330e1a28cc2a2cf142c5324cd986d633643c751659662218288dc0a32235458e1e387230f952fa63898be8a2c341841038a34a2bf00fc01d854ca2bb20a48adc8150095456603088eca11f0bf41cc908ea2af1074373902a980718ec6015119a2321f228aac3931fc9454e4cc8aa6a29f19ec3bf8548a2930d3c87851478b7e0e7c3d850fb861243ea1cec39d22771bb43d7511d98da390c82281151a2d25664ac8728a15b168c68c509b869e07241f750938dd21d6a848c1fb1cdd419e31b821f0cf9408632187010d3e408436d4ff78b363f867db8540886f1a7c8494269850e29d421b834304d1225e6da86269003225c3c4426994ea3fdc566839b1492278417e8fe1157627fc10389e91592228444d88a3114a307459888a7182a265445c8cc51d9a1ebc40086e310aa220c833826914c1419e2dc8a970b46278c2ba90ad0a72039c20a8b9915861cb4321878915b21b6c0f889f284d316e454b81c91fae0ef42b885b9152e1bc42d485a3215a14e40678415023e43a432d83710c6609a27f0ca751fee2b347f088a5132a33142d185b9226e2a5a7f0ca751fee2b3488e8a970b7233144c782fd073629d48a08a6116d607dc7f085df22a6390c17e909b0a4d3f864f08a7516d607e42dc8cc5131e390c81e8a491fc228641cd82fd063e03648338995102241646dc81c1228e2624461898f1c860b7c1f184172122133c2868584a23b29d47fb8acd07360bf418f90df819e437a856c5a30a793fde1a5831b215910de1438a75149228644f08437159e44743f48ac907260d0c175914f22922aec10389991142307470e8bed11720934122897507e23fdc1f48049057e29840dd81c70c3e44ec3b08aa50dce1ba458090e0a2a7142c8388aa4a29f29d43f48ac905d60d0c1c991491576081c4cc88a1113630745988bed18d622e4126824512ea0fc47fb83e90092087453081bb077644ec19e8aa501e6453a8a8c8191041453e822854b152e1dfc28985750cb62ac420a914d8b9214e28a4ca750fd22b241758393229229d41a18393162e07dc380863d2141451e8a38a74a29707240715149983a22e48a3c9751fee2304530514589fa13fc0e083bd160544761438a75159a38844bc8c1d223a266455d512b8c460654315511d850e2b3c53a8acd1c4225e460e912b223a336a89ac4ff09621d6288ec1f70e1618f4885c6b10cd943ae130813d06e1435e0e381730c49431621790b6a187033c2a050b78aca14e27dac62f15853b1e2e4853c971f078413448c18aee25f222ec6eb0eb10a1e17e845d0f560e6c5c78a2113e20a1c53285b9198a263c4c48e43114e2ea41e090eb06da0dac3e68c050f96066c15e85df15c23004534813d14ca166c2d084bb0bba058c58f8146850f2e3c22e87ab050e10dc1b083c121d629a47638a6f076a3ed43e68c490bbe299c8628113068a3f5c89988c111713ed6534851f1376288c1cd82fd133a266c7da889f17ba22a41a08345198a1ebc1b6836b149a168c371813d04c215d429e85390f4a033c0758771064607dc1568075206f12e42cf4ec7a1d63b1c3e68c490f96177c533871b0ace156c5b08a6d08a2190c3c480c922153b1e53489b914420e6c17e899d1336227c5ee88a9198a3b343d7836d06d643dc2d185bd0dc61b9409e8261104220144128a6b10d6216c445863d0db6166c2cf84ed1d8e051c00480b104160c8a763c18d00fe18641348c8503aa430a5c7c45d07360a1c17e8b8f078243ac76390b70b7233144c488a717520db43e68c49180a1f2c0cd85df206d42de76390eb06863ed43e690979892177c85b5037a23a40dc17e8989114e0dac15e836d131e227c89a808510462b84445885b212e144483d814703f2423a850c6b50cd93b1e875839b05fa42843e68ec70b7245047d9cc5719893b1e1a48fb305fa3b1c87589c113f2435a850c3491f660bf4763839b133a266c44f8bdd115244d45b58fe1198a0db41b581f90b7a42828a1c6bb0f4945061a48cc2a23b27b483889fca06f28748388a2ca04f315c18f4fb3945216e406f9026971f11741cd828705fa147c88e85e50be20f048a08343206e2e3c4c78989113e229c18f8fb306d945062f28349171e0d2489fc99510223f5a88ec51f078243ac88e87cca27b14542a451358052))) (q (q (ReplayFast.packedGroup 6 0x25344d480250bbe06843f08f990e3246ea8f3c20907420c72697c011002600548f391f7138634bc4f191fb872647ea8fbcd2f23ed482e1e091e6a413005400980110702481e1a3894ca3eb09ec36d4d2f9a5e004400980150fca474e4aa8381129a00d401883470636258c58685409a5f34bc90491d3240e278a8e9c787006a00cc8fa8d2f23a625e460e8015002600441c0894d06820bec18389bf23e20e4c4cc89c3137645f41ab89b6a3a734bc1a091d2a41334bc1a091d3002a004c008872f13c61c644bb8ba91c12479a903c3270fb9193e5ee864f0f594816396907e8c9f2ecc464864f0a4d480e0e2862aa3a70054009801107021e444a64d2f8026005400891d312c634bc8fbc9e323e30054009801123ce005400980110702253401a80310a82168c1a3839307821e444bc897717ba2ea43d887cd23ee2552697cb2307b247c401a80310022005400991d312c615042d18381129a01a4017873b0fb6177c306860923a2271c4838513194e354c4bb8d2f136d47d68fa89cea3d70054009801107021e344a651d3802a004c00891d307220e948f58954a40311344e951ff840e343e687878ea3fb06dc0d8838aa3a7004c0088015070225341a382fb23a645f449651d38026004400a91fb13c60e044a6834700d200c401791fd23fe25a4900813323a2474c0e552018aaa04145ea87daa3ff00540098011070225340348031005e1e444bb898318d620448ff813301e641142ef83310fbd47fe0dd83eb077647443ef51fd802a004c0088381129a00c4017813701e642c44e38791066225dc3ef8c6b0bbe41128fdc307137e0f0400a801300220e044a6834705f626c44d480250f2225e44bb8983176630744548ba910220c7c18e903d06d60db43e587cd180a0fa406c81d505160af40cd8b6d0afa105a8fcc0f3037604ca8fbc0350062005400980110a8217242f28906a3eb1be433851eda08a271a85dc1c907d622ec729cc0b1aa92f5639e873b01312e5631886330fe90e061c0856b0022004c00a8e5312aa2e543f490bb0022004c00a8e5312aa2e543f186c104d2479a164c06b005e00cc12d825f05920bda5cac381172a2f528f5c6fb0f7936b65da852e972b004400980151ca625541c0856b0d6a1b0435487a3139e24344908207172a24f45fc86e31b5a1ef28ebc2eb04892e561a0838123aa270c17d88a5172a0c82729c2fb002a004c0088e5323ae1ad436086a90d76273c486892100461b941d28944a3af0e042b5834107020d144db90b1806200bc8584e538702005400980111ca60d043d2856f23870d144964e538f0e394c4e7838123aa270c2b587a523862e5606f8b94a3870e048ea89c305f60054009801106b224341038321113e263c6705053840e0bac8d988bb07d136b6035806923ad2e561ad89b693670d141c991c28703271c0348035006200bc00a801300222e542d191eb12aa0e044d98dad0a7e270c69f89b7034f04ec09b81a7039536b64d989c70022004c00a91eb12aa2e542d18571138636b44e983810b46005400980111c5234fc4964dad802a004c00889c30f0e15dc4969053139e18bc8f649b3938e26cc4f18011002600548f58955172a47a46d651f386521a4a6d6cdad0fd21e6c3cc90bb806a00bc036847d217612026d6c9c30a1601b403485d70682168c17d8787002a004c008835b125a36b43ce8e53139e2ee41ac91ef840e24328f6c50b05f622345df8cce9b5b270c28583810f0e01a401a802f002a004c03680110f3e414c4e786bb0d52008c490871b0c5e349c21a847909ee14242708623012a13944948e1d0b421d640ae837b1b59414e019864d20a642824d9c3070022004c00a91eb12aa2e544d9806900da47bc30591eca3df00540088013172a47ac4aa89b30fc647bc3ee84f30e8e02628f7cb950022004c00a91eb12aa26cc0db91ef23e30f5c04c51ef8fb21e1c0098f1895a30f6404c49b395a201a403689b323db47a42eb4ad18fc61f7c6ba82d907aa1d1404c4381802a004c00885df0bd617844f189070fc635d43ef82d913660f541c091ed013126ce6ba87e30fbe0b644d9806b00d201b41ec809915a247b627685a0a3d72e54034806d0f5617748f4c5711c4d479e183890a9d671a0407b8ff2972b271c00a8013002220744e1850b172a3acc4aa51e58bbe1f7a84cc6e500453ace18389bf138616e4662898f1c86227c66689b706b642644e789991d6626ea8f1cb1f041208048f0c0e123bf10748eec41b15ed42663c38035006642628ecc86313112e564e391d913c617ac40e89c305f626a40128307137e0e4c1e08c491f2a26744cd88a906d62e541b651db89d6167a8ecc06b00d21f8c3df91d7860e0eca8eac5671c4d474e0d487dea3a306ac0e551cf839604ca8e6c6f1074e1eca8e5c7050e0601d25d5c54d17561a028e4c6bb0901471e21d843d15c532363de87bb0cda062464651c58a1a3f0a8dfc2a7237d470e28580df176a14aa8e0c40708a946fe0be83b8a37b0e2414e838ea3771d645d0cba10f1d46e61d28343040e46ca8dbc62d230e195a8dacc1912b946ce46b889f236319648d7c781063946b6252841ea2cb459432b51ab8c660bfc4324af584022bd24e5c643139546a61d586f10f5d365631982ff119124fe372862f0e3646a43e4893f0cf636546b6895f0c36) (ReplayFast.packedGroup 6 0x207294fc3c3253b0f14581528d8bea1f3240ec0150022004c4a6928d125a4a740098011002a470c1c08339077620744aa83a5217520761dd91c3002a004c00891a1103a241c2d187951aa2260c2f2881113c6448c1e8890aa53b004400a8013251a4a5494dc9690aca389a1eec97917ba004c008801500d601a43d583b907ba4a665038cc4a52f470c3ca43dd874a0e0400a8013002225e44c18bdd10223bc494b890b070e09ec04c849b0c060f74662529780d200441b083c1198a05744f185a30c0a166a94ac0f30026004400a91c30a861e440888f0312f225dc0d68bdd18d64a4448391a112aa37742cd52918a264a3e2f0854a82530e040348129039606a419c41a780d200c401781a6a51b01a4018802f240f15cc0d351c3802a004c008928d12c6481c1a08015002600448e18069006200bc2ba81a6a51b4a344c78c6d18161e344ed929525224a5c94752958026004400a91c2a16315bc8585291868201a4018802f068626ec9489294a52f0d041c0833901e6041c25a89c6a52b01ac017803304aa096c35e9278a51f4a3c4f1521180264844939528f86820d0c4dd86c1251d4a4e2dc8d22a5230cd409981a903954a360098011002a4a341a1890ca51b0d1c4ed83410d820b241a0928ca51f1e843f382c8a51b005400980110f421fa46708954a33300bc01986ab23314a2e1c08338a5130e0419d869901e610d422989c7250f142c2a65285845e39cc93c8254a5071664940c4f30db149fe3a286090fc149f60c981950f9949ee19a8562a4f30b2c17b52778fc21d8c3ef4ad187ae2b4293ac2d5047120b60e4882ca39f00d401991cf20a149ce16b82389cff0bac1d28e7ea39f473c1c086610f11473e01a8033239d49c61f487af24df2f7445c526d86022322935c1b524d308e419f526787020cdc19f9265820e0d7a931c8710449497e15f925ea4c307740e9831ca4bf0acc1f4525d8c7a3f4292dc1c91aa6496631584d30a01495e31592558eae0fc2929c5af0f61494628685af0a513f7e1d08fdea49f0e8418e828b85160fa2926c3910711492e1d181c72465492639787f0a48f15a429f52458d4e1a4a921c27b071d49062b48e26a47f21ac105523d89b619ea908c749242148ee6d988b8a4730b3c36d523784f60f4c1c75235874a0fa2852c203214940ee1d1903aa4671e4460483eaa46318bc490522f8d561e92916c3a501be16e4915cfb3063d48a64c78cc4976b037c5da8cce9ef33de432b52278dca1eca813d0270f5d489683d8ae0a427232c40a804b01be107a906c6ef2056482625787aca3f702c40a2513b875644ea8f8c79123d734ec2a651cf8c7a19ba8d0c035006245162e48540a13f17943e68589077604f41c44ebfa3aa258a67ac50d19e934be2f6909e99eb037c8d0497187223b7a1eec015002600442d18599140d0e063c3803500663afc4dd8381139e1ae43374381802a004c0088381129a47ac4bc8c1d060e26fc66d83932412473c4c1881112fe3874697802313520094104914505c625c43ac8cf507d60efc1ee8f9912c6337c7138573136d33d64d889a9004a071c0e08f2692e3004c0088015070225348f58979183a0c1c4df8cdb0412451410091cf12fe38746978023205e33d42d1898112562ecc4d889a9004a19543ab920d0c56270c0e38970a28b004c0088015060e26fc1c99209239e47ac4c1881112fe38746978023136226a401283f10ebe0fa40e391449d7f473c8f5897f1c3a25e460e80150026004418389bf1a5e008c3c3803500660bac4cc875b1d7e273a8e9c4e90131473e18389bf239e278c8f891fb1385473e00a801300220e044a691eb060e26fc1c9806b00d20ecc38c8cf50b46260c40891d3244a26dc8e787e10fba1ed490951cf864e473a912cef11aa647de1dd90118bbe1f8267ad209202226dc40e89c323d625dc635922513c647dc8f68cf50e3247ac4bc8c1d002200540098307137e20744e1903d130620444bf8e1d23a634bc01189a900d601a401283b30f821b8c3ac875b05c60ba47cc8c89877e322267ad1eb12f2307418389bf103a270c81e9011136e474c0358069076633d48f58983102225fc70e8979183a004400a8013060e26fc6978023070225344d48025244e0d5c48682eb22aa40643b083bd077e3e62913c069006200bc8e7813323a21f828f6c0f3020e47b28e7c069006200bc8e751f7a44a278c8f58979183a0c1c4df881d138640f480889b723a601ac0348031005e177c1d987c10dc647dc38c87e1064e473e1ec8331239d47de0098011002a0c1c4df839323d6260c408897f1c3a34bc01187590eb6187c17182e923ee0faa912c81d13860c1c8fd89bea02320744e191eb12f2307400a801300220e044a68307137e0bec1a680df2021488e1e48ec8a4430d348be4c5b8e42316a90fc3ef02da0fa2255c4a90956348a90ed21b07d605bc0b58d16a43705d40b88d16a41b474c01a8031002a004c0088e270a8217242d189070c56188c0e485e124190f7600a8013002234bc01182fb136226a401282e907ba40ec7935219930224ac4bf8e1d0ebe0f8c31552178e4217bc3e4521586f209fa909d1d30f0e005403687bd0f821f4c36c84eb0b22127a8e9c015002600448e952118e960262907c39b1dbd48364db856912d147de1dd80150026004469780230702)) (q (ReplayFast.packedGroup 6 0x2f4a63fc50d239e273c103862f1362009460c8bb3183a23245cc8529064a12c420d85b1074231fa91cc013002200544a692018f1a25dc8fccba917a5316e00880690cea274c0af80150026241c01991c318b6228c60e8bbf12f21e544ed835b23aa24b48e289c298b700540098011121a00cc8e191cf139e0e041038c5b06b6475449689c301be49341924e9ba39e273c4d880250962106c63fc06d19a9316e33a83810026499c568ce9b0471274e1c080130126043c93449bb821e0cfa40ec7c504d117f62fe8c62859324fc01141a784720b5c91c41298a264a22036c9a9004a0c04035c2ff0fe900ce00a80130022069c4a68c5b02520b2448691c30f2a25fc70e8983102225dc635881d13860e0401989e31376271c285806b086a153463f80f313a60ce42258ad080d70054009801100460bac01a802f00da11ec27b87611ed21b8c38c850900d6004c04b84e509c21f8436e83d104fd26ee00a80130022008c1758035005e01b44dd847b08fa13dc2b68f690a1224b438c909b09ca35224ddd1cf139e0e0400a8013002210d4224844d15a2248419b821d1cb900ce00a80130022069c4a68c5b0252008c164890d2386473c4e7879512fe387459f89bb086a00cc62a920112d126ee01a802f08f613dc7b487190e3632044e94033903a270c2858015002600440d3894d0252008c8e191cf139e1e544bf8b3f12ee31ac1c0843518aa15344e980f308960ce48f68032936f13dc23d4129825226fc0098011002a0e4c17e81a7129a473c4e7881d1386470c1c0928b00664a5c19c833712f230744cc831f1376037c11591f9136d00ce4df8013002200541c98c5b034e25348e789cf238600bc01983bb0f2246344c189bb1022097c16e83e8a517316c00a80130022069c4a6881d1386470c01a802f0a0a11ec21a84490896271c490850b0f2234ec63f412998b600d40178015002600440948969251647b4282844908f54a2e00a80130022069c4a6881d1386470c1c092970672260460a882ca3db0f3c1e68098825320744e18015002600440d3894d23861e444bb8c6b0a16316c1c08129086a153463f80f313a60ce419d823708960f3c04c41298a86270c01a8031005e11ec23e85050af204a409980f3020647b425a80990bbe278c39e83cd0fc131fe8e191cf139e0e042a68e5d01e631fa944c5f50a9520b600a8013002203cc083882d125947e6081809898b7470c00a80130022069c4a6879512fe2fb44bc8c1d183220744e18c5b13ae47e435f89baa50b30745d989b113520094295852f0f063e94259903b19a947e68e789cf136226a400a8013004a004410386a512422fe45cc841d0836466418082ff0fea1fec8e9832507420e8c41051d3a39e273c20d841d040e26c44d4802501be484c7fc828f049946668e789cf040e26c44d4802506423f7c06f8ff898b7470c00a80130022069c4a6879512ee31ac4bf8bed12f230748e789cf103a270c1c0874f18b62434361820705d62664122890b043a190c19b83cf079a02643a0928898b71d3c8e18015002600440d3894d0f2a25dc635897f167e20744e1838118b624848cc928b066e473c4e7862f00220874115867d18961c644f187e10bbe06d48f680990c1a3c0a8ccc0150022004c3a78c5b1242260c408897f167e473c4e7806b006200bc01983bb24f2095410e83351896278c1e889bf05fa0e4c8be83eb136e06ec7574c5b870201ac01780332509069e62d81a69b172c944e94c5b98b6278c0098011002a20744e191c30702044c06f81c918be0ce4079811f10962ecc85889550fc6362a858c5b92541362e3d1856b1e061f7a62fc3bb07a23e544df4c5b8026004400a881d13860e0462d87a30f42317c4968d8b06720cec36086a924e9362e0e480df23860054009801101e6047c4248c6b096a15ac4b44c5f98be316e62d81a7936e15dc0d34c5b9b16271c2f5881d1386142c00a8013002247e44aa87e90046470c06f81c91a7e16ec62d86292162047c8bc84b4a16313dc2f591c3239e273c1c08035005e03cc07b833906760eec10e900f117631b46b68549189610d44e986a908f5403e0e489a9004a3bc41f783a105c63e6262dc81d1386362c4e385eb0026004400a91cf139e34fc2dd81c901be47e44aa87e90046470c1c089b1135200944938923125e390c4268ba91022047c07980f706720eec77883ef18b60e841718dde9b170054009801123f225543f48023103a270c8e191cf139e0e04858892d01be07246c58927125e21346b68811023e03cc19c833b077608741f78c4b05d6274c8cc89ba9b1700540088013216224b40e4881d1386037c8fc89550fd2008c8e789cf006a00bc80791d30c5213dc2b5848108f21aa421a8d8b1241474e1c08011002600548fc8955103a270c2d289070f12168c858892d0392037c3f491c30bbe166c2cc92a3109e22f408f912501e6242c19c856302b20f348e952a3802a00440098023167e15ac8e789cf002a004c00887a50ab610d43428c551241403e8e191cf139e00d4017801500260044312862b0bbe13dc2b5848108f21574354843501e6248408f900f18a947e60098011002a20744e191c30b7233144c789931c8631b449591f912d242c449692a1a45a1e0c66651f9806200bc2f58ccf096a18948fc89b6994703cc651481da3d2) (q (ReplayFast.packedGroup 6 0xd7c0e4846d07e20b7412c4e9b87220bec744c0cf068e0c7a713c011011a02443f78619191f159c7884165802202340218047012205943dd87c11a061fa41c88931129a482c6478d070c3232a44968d8b86a642ea683c59b169633e60be815c991f24c49059201120d059600888f1011a010c0238091006e23bc45a85a31cce17241408907191e32f468487e91262185c4a685e50ac625a42898ca712f225dc4c088c7175224ac2c485850f9a407431186250332128c1e181651605323e00880910ba2172424f88f11cce1e1c633c29d0dbd14ce0c385d70a6e14cc23c4c5f853609fa5eac01117a9316e0bf815e97ab1c6438d89f312412c562ff83c50fa12bd62f5862293c7107420d8af493b717243e08eb70a81274e5bf843b091621724e3c62f136226a44e189c6939f153426d854a93532d944b789a8938f3fcc5708245051e2c024e1c221208619f24dfc0f70a96065408f49b1840a26a60fd8af691f7142c29582070a8e106c19083250f020c0490d86590ff60a5441047658022011402182fb05fa23ec485454784020bfc1904381991e14aa036c3590d7a1ea2019cfb316d500c6321874323e900be39f87dc804b1f943ee401587763bc2008c3810022362a009c1ad0221004601991c3239e273c00a8013002200c411d835906ae2534496878d12f226045d98c1d182a00bc4e180df013201b41908011002a004c019803106b225341ab892d005e270c8e789cf238608ec3c689791766260460a8c1d01be0264036903b183218bc1008025250a195a012d1cf139e26c4012841d1602205c1eec04d18cd01b606f91cf139e26c401287830a56107420d806d102a070e66a804d0386049204cc3a104120c9201ac5130bc21522017c0150026004494d8011002a004c04c8907006600c41ab892d03920d644a6878d130620444c0892b12ee31ac8e18381006a00bc94a92910a26178407b8d530a9218a42d5843509ee11ec12886bf004633ac8074099802a004c008803300620d644a6878d130620441ab892d234225541d28ef1077602644e39295002a0044009803300620d5c49681c9239e273c1ac894d0f1a2604495897f167e18bc8e18381006a00bc19f821d04a2397433e84350e3211ec27b86290bbe17ac3f089e28133004c0088015130620448d08955074a3bc41dd83dd0aca043c303855c80d30874079833e806301a44e38015002600444868035005e00c428f850b13b6151c4a6878d12f225dc4c08c1918d624ac4df892d0af2072404c85491d1218a204cc0150022004c8e7890d00d2271c0188547129a1e344ed8979183226fc496851f0af219d401a802f0bbe17ac2f089e3013210d423c847d0d861dbc3b287da8a8f01a44e380310a1600540098011121a00cc8e1835b125a037c0e489d3120224942a389a90b7217ac4aa89e318be1f8c8f249a9806600d401785490c5210d427b84790f3a11ea2a3c069138e0054008801300660d6c496803101be470c0e4890d13a6212c08f80f501ee142c8e789cf0c5e25044808b7f040e26c44d480251a7e24dc2a3841b1fe61a02018c015002600444b191e900220054009896300d2271c48691c3239e273c4d88025129a1e344bc8c1917ba307401889072342255458a8113040e2fe41d286ef0de20c9418e8ecd0602434258ac35f006522be45783ca806300540098011129a00d401885e11c4e15cc4968cf91aa5276e01991c3002a004c008887917da25fc3ca89db06b624b406f89d293af03dc2fb9044937f473c4e7801500260044486862f0066470c1ad894d0f1a47fc1038979173230744df482d85ca0814122409980d2271c28591cf139e00540098011121a18bc3c6897f167e25dc6358b7f12f230644c091c3136226a4012854d1cba03dc07a82211fe62b8420d885d11ba195c253848a80d302644f18015002600444868033238600d401780690e36275c58a89db06b6475449689c30392037c4e9884b124a20b42b5855d1da2472258ad1cf139e00540098011121a081c317803323861e2c3c691ff06be25e44bf9241183230745f689c3173226fe4e984b10836474c036919880d326fc62d8bd50c0647b403491d10066470c018802f162a041c2b6813497ab26fc0198bd523da0cb4224856297ab00cc8e19055162b004c0088015239e273c486862f070224b41af91d51386037c4e9884b128220b458a49d3a39e273c1038c19183a2fe45cc832506420a541d18e9a8133316c4df801500260044486867523860e041e8860513a61f7c3f0871917aa4844011833f020e24b474e8d0707222c24169927f01313a768e191cf139e00540098011117622f46058e1d0f2a34944ed86e50fc625524dfcc5b002a004c00889bf1219341e00a8013002224340e4897507d60bac1dd89d713a62f543f049bf937e470c8e789cf133230744bc879513b600540088013072615ac019835b125a22e44508b3f1d3a341c4f14e9da39e273c31786050ab6157421a832d1d3a19ea62dcc5b137e0e4c00a8013002224344838c5b137e473c4e7862f2386473c4e78015002600444cc82fd205a226c43189db0a1a3afa8fcc3bb0fbd31fe1c982fd1289316e00880150026241c8e789cf121a316c1dd83d113c6081c63f8b6523f224ca63fc013002200544868033238648e41ad91d5125a270c06f8c7f1336) (ReplayFast.packedGroup 6 0x18bc8c3865b0cea1f142a1820714462e3435f87eea55331ac5d489e7013626bc2a4854f0d02453c28b851505821c9462492a78ff606747025131946e1e344bb8c6b12f22ecc3e28543010e022c30c92a10a7a461c089878d12f230643178089010e022c32d81d722623d32952c061160223b4570927d2547140431441d78f1a25dc6358ba912f218bc4f3809b135e144c94681291c1a23242a482c301ee03d40eb91c6a5430224043808b1456142c2a48e55082a0edc29385a5253716647a64d2f8bd6279c04d89af0f1a25e44bb898118162f745d4892b10a21eb467f85fd18921bc437787271a5e2c0a94bc65b0f020c8294ac455081e4a2e20686d8a513105472a528590ea0892213c703084e1b642788412a3871a848e15269867649d419c526784fa1b7a926c5eb0f92152426e8440a48309ec1c382d90db50e7e3d687b10dd60e7c66a4eb396ce31ac8a785490a9e1c943bf85150a2e3aca8a7cb6718d6453a91cc293062e018446489510ca21bca918c30115ed486e028847aa42b23144d052118ace14e2905c4c9031201d279dc5191e754806463858523061f3426c81990162059c16188231c0a2b8442d87fb107a051418188c8a3db17943c6897912ee26047068e15118e2ea4495841d23061f3480e862303320b0c74b51e9875e1ef27c6c58f0b0a06640b48f8ca3c71efc3dd83b106c5476e46b889f235e196a8eac22d0d25474e2238694a3a337043d891cf8c3a48ca8e5c7cb180a49f415b8ae0a3871a9c38b51a1805a00ac32f5199936a287441251918ca246ba89ed1db0b3542ee07090350ffa345a840ca1f0032006c00b892ca0cb13fc2db8af4a07306140764d3180ca018c6984fe185d22c0a469c4150f2226044958c1512ee31ac4bf8b3f17da25e460c81c90a3e279c04d8089010e26bc0458541019e047c09280f701ea3f847a685130bc215247328d53205a12bc2d5841f11962344469881b0882271c0264fe1882a15040e4879113023054067811f01ea25dc6358979183a147c4f389af1fc2177c6a984af205a107c46585470fe940b61fa913c9fc3166c0898fe0a01f1b8c3a98fa18f820e441f84011802246425f4c01117d13d5e00891ca9daf004476b4c8d80223232794c01121013c7600890649e37004481c4f1380223d5a788c0111e393c260088f28811f00440474ed980223c22768c0111e3526ae00889aa811b004404640438022010a4fdc01113f502460088090808b00440224e9b80223c42023c011008d27ce00889f29ccf00447334e79802239e265ec0111db12c460088cbc86c700441b14b0f80222c4203ac01100e92c2e0088b0a95e30044578491b80222c3a44ec9e7013626bc404c0df0392151c04c812520fa205c02645338b3e20242d044c7831205fc1c54287a3c6345a0b2c011008e010447881650dc614cc8078913098e0a1c2b8894d1236008c3c6897918323b442a0847b113a1dac3df491b8022403c4898047050e131c2b8894d02ca1b8c0208e9b0f1a25e460c8ed108f6130c8164287898e15c400884c70a66059447882870f7e11b42a0818515e10a1e0088043008e0a1c00884c7129a403c48981650ed2008c7d085df0f1a260c4088979183214cc37187ab0a3e1e1c47788b50a863c4c784857b0fa627cc490862f16ca15cc2368657125a15040e48d5306a6338c257891b02c603b2263c01102ca23c4578801102ca14cc29c84c7201e105429e89130dc6011c02080eb030a24b43df902d08fe1da401190bb127a2cc4408897f0f1a25343f186c112622434175920b213542ee32b902b0c5e24343568920a05b00440b280910ed61422807c70102c93e860088043008e158c4b4853302ca1b8c4788fa10a26241c2cd8af102f6150429e8ca51da13ece2fa87c89f430044023853302ca1b8c3c3804511e22bc47d0853d0a7203ac20a892d1aaa25e460c8657205618bc48689210d5a1a527d0c01111e2059457881630e0e010c023856312d21d3c29986e305f60104048803711de22d42b9878d125a14244bc897f12ee26041a68c19183a38746358c151da2150423d80cf02f626fc2a383210b36081c1048907121a178494886ad0a9203d4490843b238e1fd438f902f19a93b460088787008a011c20a846d0cae1a549184e9b802219343a7853302ca0114047804111e21efc1c882ab15e22c3c10c8e9d030a242c74d8541231a11b412c890c9a0f14e42a087b98ae603b2299c01102ca23c43da87b90ba63b5a0b2c0110086011c0b2828796e225a20b2c0111a0e25340b282870f1a260449580910ba214242e489070b46010c02380410bc218940dd85331c4e07244964e278ae604d2683cc8f1a0e25a2647c011191d341e00882870ba602342e881cb0122059428485c9120e168c0118043008e01042f085330ae211fc360890d05d604d449681c9069e1894497881107e2426c1c8920b0f7a1f8c49842878f761f0468387e3002224c4046804311e215c429e8539030a10ac03a81cb01da0ebc75282871215341e008808f0f823adc68387870122253471385410dbe3afe25c849e9d6f0a7490a4e9d85460bda74dc53d1c4f3e8474d4d07802202343e08d070f76059471387e30fae25343c68979183a3a6c2a0853d00220bec4a6878d12f230741c88347063a07dc4c18811008a01044fd8573125a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28ec49f878d147e25e44bb8c1917ba2ea43e487cd18c61c646e283bb0f0e18b44f3809b135e1b8c36687ad0f5e195c32c839102ea0a4425783871f52289a08dc11b0f56190c6d8866516aa290c51b86e30bbe18b43c6897912ee30645ee8c6b0cae1eb47548a2f205a4ac2332c0ab014a18fc358866508f612042a98f0e9b630194033863d0e2d046e94d811b147e461c5aa8a430d621a9435f8a371476288c6d88ea90b7228bc51585390ae6287c3c6835512f2306410388d3173136c65aa8a432536046c51f91870d4a28ec35f8a230d6228dc2ef92b3145614e42b98db0a5672d5452185df0c5a026c0448087135e022c3c6897912fe25dc4c08c1917662cfc635892b21e6188c31292b31e9a1814517850b1a2e12ac5bf92b582d645668ac8500a5672d54521878d130224ac3118979118e2f74605809b135e14343d688511c2a16142588b01099e3796474850082372d54521811b0a7228ac2dc8de49d530224043808b0c0a16a47a64de5993e18f46f287ac82373aa45aa8a43023628bc2ef862d0dca1e344bc897718322f746358657205a1eb4958c4af013626bc2dc85bf083e23448d480608237177c5aa8a430112021c04590b70c0a15b45158f4d143e16e431e8a370dca1eb44c789931c86302c49592510f2a046c31252af8dca35c432b529b882a2d54521862d0c7a28dc94d8a3f230e1afc51192ad8f1a25e460c9130a5372d5452184150c5a1b946528656a30f02ac05487770fa61df25aacb551d51355e2ef85e1253534c66b6867a96ab2d542b886431a6228fc3268b550156029403391b70ad61aec6ab840f08f5387e36885989a632d54321856b1a6136463cd879704bd34c66988649147619345aa880f0ae2355c360879714462fe437186e50f76291a698c64d16aa203c4f3809b135e24ec49e8bbf114a15c4515856b0aee28bc50f850b199e037c2dd85b90a56291c321864b0c9223c46ab80ad0d821e5c4f18a230f7e0d24608c39106492d56321880f1a6228ac29c840b0c7a28dc5aa8a3f0a7a033c20a8c110c5a02ac0528a3b0c9623c40738a1f1c3e292c6a58e33133a235c44f8d6d068a4a5c62a82071b21387e3f18a470dca195c598899115d1364621a8e1e96ab30443f38a4b0fd2203c6988a2b0a7a1aec3d28341230e2d547128d90a30f203c6988a2b0a72102c35d87a5068230443f38a4b0fd214f44a191871b224aae32588f09b23291c03280630186039c50f83b903920e945738d91255349bc1f55187815602a4043808b0dc61ddc368864b11e2030c060859f0c2e1572698c0ab014a019c28f863d236e34c48e48a3e9a6334c4033851f0c7a46dc51b8c11101e02ac052848108f21b043428a3b230e292c3f18a470b7235c45118bf9146d461e6a59187167e267c71951b7881610ca8c3c0ab014a120423c8685086a315451d4e339c661f226a5c089010e022c2ef85eb145e156c2ae85e5081e3d342cd864b018e23c2698c63d146e147c608880f0112021c04580670dca291c3f186430c9619245258a3b11e210cc7198e5518aa2cfc4cf8e09144e1f242ef85e5166a3d3260fc15b0b3d304631e87a306821e7c4078a37230e291c3df87bb07221b8c6088a2b0a7a46dc067893d0d8222946a58a22982328dc3cf8c11147e203c8c38a470f761b8c6988a4b00ce190c51d86490156029428f84330d8211e4511843517f2307c62a51879a62292c6088a3f146e24fc71650f99ade1f2a698c79f1a621aec51f4dd5815602a46ea4d71966226443d64d318c7a28dc6988a470f4635c4372862d040e19647bdcb3113222b9a754c63d146d34c640787bf0f761b1469887dc9c33144c7bd928c970b1a7c5c24d8f85fe43e26a7c0cf0a7534de1be87c09a5f3aa42a44c95882a19aa4bdc415192a1eb2344cd2f1476279c05580a5135e363c51b85eb1c321ab4352878d144628fc4bc8977183231ac344854f0a9625ec21a877f0a2e145439084790882105446a865b03f6339a344cd2f1476363c70c878d12ee2ea44bc8c1d18321ab451180a7014a03cc344834106aa34da344c0f3147617ac51b8d4f143e02940538135019e1ab451180ab0d1211e420a8207252d353e0798a3b0bd628dc05580a501ee03d4344918708f11a2634484471722353c19f51878d4a28fc3568a23082a1f244f3809b135e1c8c3908ae1107a44c6103865a9c3334bc6c785eb146e28ec4f380ab0152029404d89af08fe120421a8407082a38643c8897912ee30645d48c6b0a92153c3bf85170a2a03cc3e487cd0e320eec161819d17220cfc1178a230cae196c37181fb0eee339c51f872115c1386605480a7014a0d046888a1f027204ec06088f1046a09741a58a229b1f34bc51d80ab014e029434f8b8508fe12045158435082a142c6c78901111e2ecc4c0852b0f22033c1a08d111c31363e28585eb0a9134be05580a50bd61e344bb8ba918d634bc8988a2b0a16152421a847f0d62363451f4d2f946e363c2d183671a5e291a898c6750a862e34358842f147e395438d914e9b1f17ac51b878d12ee31ac4bf8b3f12f230745d98c190a861f1404580870c3218bc05380a50f1644c450f92a1230e14f40678d8f01e604e41a085472552395420a865b040e0d5c5114d8f8f1a25dc6358979183218bc05580a90a9e366472a87190e3610546c78a3ea30f) (ReplayFast.packedGroup 6 0x4aaa0ebc08b0cea094431e8b55148600545158a2f0f1a25dc635850b00ce46dc08d8a4706ce02ac0528089010e11ec0eb80f30a96177c3258e330c9223c47a680c70b3538ce00a8a2b0a164a3a4edc63d146e19d43168089043a07bc33e82390e321afc19a8a3f0fc2312c5254251881e11520ebcb5514860d1c51781d704a2046c523863d06ce1b8c3e08391146e2d54521801514561e344c1881112f2307428587870c5a279c04d89af13b60f74192841d0836365407080d90ff60cfc41083bb1c3f0a3c1f449db8c7a28dc5aa8a43002a28ac3c6897718d625fc59f897917662604285862d13ce026c4d7865505260804691852b0966038406c882119aa1fec65f85a513a5094631e8a3716aa290c3c68983102225e45d98c190f0e18b432b8b65067e192c32488f1015a28bc1dd8015145618f451b89e7013626bc90e89e283af18b431e8a3716aa290c00a8a2b0f1a25fc59f8983102225e45d98c190cea046c52383670f0e279c04d8089135e08740f7867d04721afc1288a3f06720eec32488f1243a02b40eb8b6513c6195a0ebc6e30ea61f041c883e8802b2d54521863d146e046c52383670f0e18b405580a5002a105420581d70a7a033c32588f10182039c50f834d0f1e25e460c8c1d0cae196c37182070f82288c1c8831f05fa289c4ed847f16e228bc3448a4b07a2334e19f82510671276e31e8a370236291c1b381d70a7a0054205864b11e218b45aa8a430c8628ec20a80e7143e0d343c789791832196c1038a2300ca086405480a5086a116c72e821d04b10f763c68b430cb5075e5aa8a430c7a00542b28a2f0ae6287c2368415146e046c52383670c5a02ac0548089010e022c3218a3b0f1a25e44bb8c191752195c32d86e307ba292c30c85eb1c66075c51f8f4d1c3e1dda1eec11b148e18f41b38a3716aa290c3218a3b002a1054316878d12f2306432b86e30f820e4432d81f7130620444bf8b3f0ae6287c23680a9014a368451f83530392403c1f8867d05d6087466940158236291c31e83670156029404586430c92005423d90b708a900560438089011600547a6811b148e18f41b38541146e14e4325864911e2039c50f8b5514860d34067864314761e344bc8c1d0a8e260460a897718d625fc59f80c1015a279c04d89af13b615945178513137e17842a491c708761fd440a83dd1b423b4c3938a4a87bb18f45aa8a430f1a260460a86c304760f724edc0150c7a046c5238367010e022c85b8612802b046c523863d06ce1504325864911e2039c50f8b5514860d343c68983102225e460e80c30f0e167c36586d713b61f0417e8391144e00541c74cdd81560294217847a82372d54521878d12f22f7408d466582b60e3208dcddd16aa290c6528cdd0cca28ac29c811b0c7a28dc205841523e218b432d86570dca28fc321864b11e203042ae8b8d1baf081c6eb46658c7a16e48f880cf16aa290c7588529176625e43ca83410cc93ac68f8811b0a3e0224043808b0a1a3d34758859aa3e32d5452191f1143e0d348f88a1f19ba14f451585b916aa290c91c8a2f0a1635aa91ccb5514862f1408d8cdd0ab6103c2ae91f1143e14f451585b90112021c0458bb30c9623c4063859b1e9a143466651f18236029c66e853d145616e4052813b026a0d0407980ff23e228bc2ad840f255547c65aa8a430f2225e45d9850b23e24a246914d21814e02941a080ff0265337631e811b16aa290c044808700ca022c51b86430c96192451d88f10f1a02b44bc8bb317ba307433283410432337494d8a2b24723484517856d143e037c9288f4d166a289c17e839b063d34865aa8a430f1a25e45ee91a9183a2ecc95880df1a4148e62e08ff98dde1eb2690cb5514861e344bc8bb3183a2f748d492b101c2142c4bf8bed13ce026c4d792390836278c6908ff9144548e60708c190c5a026c4d786570cb61b9491c52b18a16279c04d89af0a8e345c29585c30b82477294dc08b0112021c032864b043233745aa8a43146e190c51d878d12f22f743328341235225dc635897f167e307432488f1015a046c3168541019e030c06085470b363d342b28a2f0a26232417e8a2725361bbc2d987aca5372f743c3862d0a264a6c3408549043a17d419f83d114954a6e4f3809b135e10ec8c3c7f51d9a3352769c62d13ce026c4d7867b0cfa10d42b18a2f0a262dd421d89bf0d7e3fcc5114cdd946e2d54521864314761e344bf8b3f12f2306431680ab0152029420a86570cb611b437186e5040e28fc5118cdd0eed34865aa8a430f1a25fc59f8979183218b405580a9014a2ffc6898a3f0dc61afc23d8d210eed199651b8b551486190c51d878d12fe2cfc5f68979183a30644c186490c9623c405687870c5a022403282190cca1b9437786f1147e461c5118239069627a4103865b138610541d68ed3083628ac2a080c106753b4e4d7809b1042279c417821f0ff50eb660e8bdd075a3b4c192482f93ce026c4d7882119aa1fec44182ff04d620ba8c3c0a9014a1afc12f4db1821a158a332cb551486190c51d878d12fe2cfc4bc8bdd1832192432588f1015a046c31689e70152029404d8089010e26bc04587ad1a26195c5fc8209040210542578a2304aa087434083f50fea33542e185b514563d342a080c30b35046e3218b551486046c525863d146e177c3d580ab0152)) (q (ReplayFast.packedGroup 6 0x28ac285903520ca152421a86910d321ab410e8a2306a20bac416824b16024b0640b804aa57f38cc38c87c524721a9c95952bd9a3e288a6d1cda300c60c1c1858a2701da0f047ca8c8514554aee24e9288a57318bc33e4e339c664ac61e08fe19fc2289a950c345216144c62f287c89c674ae451d862f1c66290c9588a2f0bd61f444ce89a111ae390c426887b113e31b46b6892b0cf610d421e843b0f8a022c0438619145e28ec31780ab014a4a845158571171a11e436084152262288a950c5eb101e19344f3809b135e147c28584b5206a4a842bb8a1f1a7e0d145fe80f50b6e271c44e52b19c66290c2a18f472562268c4088fe1224a289a719c0151c654ae600a92b91446347c5218e338f1a25dc5d48e329c4b1b9451f86a31c494ae611d92b78f8a4ace758830704d2289a958c0151c67382471952ab8dd23352594c71b147e1fa4594529b8df61f02947c25f04ba079410c5289810e018c944801d04fa0572944c08900ca23c40ad827ea47302ac054877b0eee1bec3f5521d8df61eea901c0c50f1147c61dd899696771b8c59d517d82de0faa844c0150852358a7f0c3071d613cfe13f8ed38e9a1b6a758c0150f1138ce6c08a269c5b1f3470dc19d0a9537c61d485c30f61369e05380a500c604ec09c80c101dd364e1718fe09a971cfc34c4d058dda0ba43ad4d018a163852675c0ab01521cd46c9464f8c9e1082657d1cb07d52ff607b85ff0a952d5626f908895a731ac5d48bfc93b7279c04d83c3078a2b8248fc85724a124760658caf061a23c2269c4d309be1d62300c49d0b31075e0268124823b1a84569411b9b4e0fa207ec2eb07e10056716811b148e18f41b38b55148603f43c68981130624ac40886011496005437187c11a060e4451f811d143e07241a9868c823b04742b681d68d1b495431440158c7a28dc5aa8a43002a28ac08e878d130620444c0892b182a25e460c80fd03ae18b44f3809b135e195c5b2841d083615b43258649143e23c4056903503920d4c6a989a919c61494410812510320132300c63d146e2d545218015145604743c680fd130620444c0892b182a25e460c81d70c5a279c04d89af206a15b450f81c906a6354c2db86010cae2d9420d852519c604943258649104223c440c80ad13520132300cb55148604740eb811b148e18f41b3801514561e344bb8ba901fa260449590350ada287c1a981c9130620444f3809b135e1b8c3e0839107d60fc41e183c5051e3cfa0cac34d22fa037c346411d96aa290c00a863d0f1a260c4088981125625fc59f8979183a2ecc08e80fd03ae019c8db811b148e0d9c3c3862d0156029423c84350ab21a0410e81950f82180419d8a1f07221e1c1a081c919d60faa300c391002a28ac31e8a3713ce029c052809b00c626bc09c81350682033c68080ef206a0c7c056878313c614aa0cac62d0c7a2d5452180150f1a25fc59f8067236e02ac0528479086a1a0433d840f0902192c31e8a3716aa290c00a8a2b0f1a25e460c86e316ca074c316865708360b0433a811b148e279c4d788f10df602b43618ce70476498a08ec1d70ab61574207864b0c0103f631e8a3716aa290c00a8a2b0f1a25fc59f89791832177c0eb862d01fa07dc08e86570836247448f81950c9619240e988f10d0210d46d8491f8e32005431e85df03ae2d5433a8067236e046c5238367015602a405284811a96157452589db0fb61f843f286c3065a09520cac97f167e247426f89831022177c0eb85430c7a046c52383670c5a279c04d8089010e26bc045856d143e192c32488f1015a339c3fd88d5087e1a041608e050bce06547a686cb0b3124760eb85430c5a279c4d7867b0cfa136c21f81d311aa339c3258649015a23c208ecb5514861e344bf8b3f0bbe075c316811d0cf610d46f885628c030434478411d8236291c31e83670dc603f41498a370caa2d54521801514561e344bc8bb313ce02ac054809b135e1c6426f811d00ba1b9c2598a3f0a4e1ddc68186bf0a22292c51185f10e4e07ec20b411d89be03f431e8a370caa1b8c5aa8a43002a28ac3c6898310222604495897f167e25e45d985df03ae150c31689e70136247c34084350ab615b46828a1f11aa24740ca843f15c20ffc39385270b4a180207ec63d146e2d54521801514561e344c18811130224ac4bf8b3f0bbe075c2a1862d07ba344c20e841b01fa1a0433e843509b610fc2ad8d0511a903f631e862d16aa290c51b8d130dc6005451583dd0836107407e878d130620444c0892b182a25fc59f89791766177c0eb854313ce026c4d7891f0cf610d426d843f0ab623645bb856d1036287c0ca8e0504460884007804d01a6072408e41958236291c31e83670f820e445aa8a43034206541a983ea923f0b0448f81a1032a386c2f88a4a9c37046c523863d06ce1b8c3e083911a0628fc3a983ec923f137c38c811b148e18f41b386e30f820e442ef8543002a28ac4f380a7014a026c5708823123e34146a58a4b0c02340c3f0850d0b4a28fc1dd85290ea638cc1f480cf1c35341608d8a470c7a0d9c37187c107222d54521856d143e38cc51f8d0314961f1c1a98d049c670054515863d146e026c4d787510dd2406c9018b0081fb2d54521878d12fe2cfc2ef81d70a8618b44f3809b01e6067c2b18435081e19ec34084df0582381442180fd015a) (ReplayFast.packedGroup 6 0x224c62788bb1172227c5ee886f07e624742cd8ea9181a250c5214ceb874a1cbc6754d19874a0224043808b1e9a16a4675cae713262654495881107d60eec808862491a7019c51f8755149620bc5238dd50fce290c3c68983102225e45ee83530dde1bc40e4809b135e081c1d28ecd11a5313e1f583f1056a0bb2469c3eb07e22c0415a889305d9227622a8478905f019c4178a3e832b019c51f8755149636840ca482f8eaa3684525419580ce28fc3aa8a4b148e06543f386bb0eaa292c05580a90e5e1dea0caca2b0b72019c04d89af14861e344bc898117ba24ac41786f10dde37c40ca482f8f1a25e45ee8b28832b2c04474925a80cf0b8451d862f00ce291c3728657082a2ffc0fb874f015602940ca87f1040e288c41786c1090120be05480a51b2106561708a3b105e290c0338a470f1a25e45ee862f0dca195c6628353082a168c2dc8195145520be1708a3b00ce291c372882e90df279c04d89af068a0e948cb918680cf1d54525864d06ce019c52187e30f761b8c1708a3b105f2fe451181d786b2313a033c35300cd065629c88d31bfd019e3c68983102219341b3819500ce0724807406780ce0b8451d862f0cae10543268367022600540318541240603b20cac0670a3e0b8451d878d12fe2cfc70e862f257219ec817819517f2195c3ad8e2507ea0acc20f88cb10de08920cac2e114761e344bf8e1d205e2cfc317867b2572260c4088981125630544bc8c1d0c9a0d9c4f3809b135e1b8c37487c10722465c93081c90d1a497c77884db0342468c70291c7200e33b2033ca2b00ce1c640eb86e30329075e1708a3b0f1a25fc59f92b91c3a1d643ad84fd0566075a0cac78d12f230745d9864d06ce346406f81950caa0c92033c2e114761e344bc8c1d1456019c4c08c15176620bc5fc889c905f28ac170878d130230544bc8c1d17661e2c326874f002a02ac05286e30db20edc23d86c304762272033ca2b05c228ec3c6897718d625fc59f8755149619341b3862f002a022c03384350d0219ec160871d0d1611140eb86e30db61b6424f86051d81075e1708a3b0f1a25e460e80df0a8e260460a8bb313ce026c4d78bf916ca082483e8e6f102e06fc0eb468b945e142c21a8089010e022c51784550a9210346ab42e185c2290c95e875514961cfc00a82e114861aa4348843519d628fc6bd8a2f1a5a1a2c5158d4b0692081c41787810cb224f444091d6905f142c06f83211772226c2dc8c6b148e15242ef8d7485c31d54525873f0d1628ac06f8d4b022619343c5834d1e4e1ab43528a23147e081c3c7897912fe260c60c8bb3183a2fb48ab9297064a35cc122841b051a1e043c182fd06020b8429485bb105d3c9e00a80ab014a019c3488c37088e15e421984808d171934345811300c63c9c00f842301da1502793cb91164933ae3f38cea9d834a242cd4e258c66074c32c4d2d8eaa292c3718e251a5a291a74bc3071332289a674cce90449358e1dd83d12246289a6a5c21d1ac600543aa8d4b1495358e00a84471ac538ce39387cb057e4ae26dac4fd0e4246ea6cbc01f01d9347e760852699e337243e54b298b721eb24edc015223d1d563aa89db1e8e203c5178da31d61276e2a187551c661f145948d9713b52ca66788a1f039217ac719875514564adc38c80ab0152347c3608a3b0e362ca451f8a470eee16e437186251b6a1eb2678c7c50eaa33c451d8d979a3e4aca678c7550a8638cc05580a5011619d438d8a3f0aee1aec8e491c108fd276e51d89431b2d1d564ed8a2f0bd6290c3aa8a3b0f1a26044958e330e4a1c9c38d8a3f0f8a1c6491c897f17da25dc635868919e23c9c3148ba91d2e404e1e28c489d2f279c04d8e969e4f279c04d89af038e07240e08e051052210c66a80bb0cf21afc5118351105933c63c68981125644140e48a1f0ae628ac28585b715e7107470a49db94861d5451d878d130224ac4bc8c190c5e276c50f81c92122195c57984af20252bce521875514761e344c1881113b6287c1a981c912f230648488b6519c6260460a8e330e4e1c9438d89e7013626bc57985f10f8e021441483ef07d6226466a82ed02e233c2579c7551476290c3c689db143e26044958e330e4e1c9438d89e701363c9c57992b0a5770224043808b0bbe17947a692bb0b354ac60e492a29e4f290c3c6897717523c9a848ca430eaa28ec3c689811256276c50f81c906a6260c4088977175238cc38d8a3f0e4e1c9438c87c513ce02ac054809b0dc62b943bc87eb0f5635a437a894b1e4e20a26b4c28f052a0fc2572c4b3095a18aa4edce330eaa28ec38d8a43020e15b46b4878d12f2307460c862f014e029404d89af026a04e406783570132288c10391ff17320c9425883a3074a40123aac755145e290c4ed878d12ee2ea495887cd0bbe2b9283fc10d0199276e3aa8a2f13b6290a793d2231fc1276e71987190f1a260c408897f17da25e45d9801513ce026c4d7844d186e41fc2b2856d0d321ab451f8a2b143e087451187210e460d4c175909b105a09141e290908eab290c719878d130620444c0892b12f230644f3809b135e150c2f58689257e28fc39087232586044c0e483531aa615e4314851f09fe1d543a883f107de05d41e289db1e4e23341488e74a5871a242f58e330e321e344c0892b12ee31ac4bf8bed002a026c4d78a1f0ae6))) (q (q (ReplayFast.packedGroup 6 0x8410a406380ce28dc04386b91a420054031846d19a1018e0318a2f0a16147c0338a37010e1ad4521808914961ac451f86b9068e1e3c4bb8c6b12fe38744bc8bb31446029c0528da70136033c09a80f3065a41142a690111caa1c6420a8f690c36149a04dca2f0a16019c51b86b514860d1c34f878f12ee31ac4bc8bb3015602942958d17082a168c345847880c7019c51b80870d6a290c35c8a23068e1e3c6908979002a029c052806500c637bc083856d145604d406780ef0136007420a808b842a19c2044c067146e021c35a8a430d6228fc34f8a3b0d72022c04483470f1e34844bb8ba90f8a1c6c3f7874d135e291c3dd86890aad021e0438347068a290c5c68a1e810f00545e68a43101e2e3450f80a91496021c5178da30f1102a65e68a430152291c3f189ea810f150c0338a370152291c5e68a43011602240438e4714562e3450f880f00ca018c4f587e3149637442f58d3f0b4a0dcc7a683b31a972d2c5fa49eb80ce28dc0548a47179a290c7078a3f1c8e28ac5c68a1f01be203c4f587a10f7e0d641c88a23064a2ede1758c1d176d2f365e682fb1d612f364f58bcd07263f825dbc8b912e927ae00a8067146e07dc6d049e790a623f2054c0a90dc6279c515801500ce28dc33681f713d6287c2dc8b8d0d0e290a4f5c3a5068a037c1928bb72161279e0338a37002a305a4d7c015015233fc37185571a961f22344c067146e0054344846d1a4227aa04dcc1d1766279c04d89af0a5614bc3c185b70b764034190489d80ce28dc05580a5011610bc6f78573113937be2a1855700ce431451b4dd78bca18926eac30d0f1133960e08ce49b4334843364d919766348a6bdc31d064a355e18080e29a971b6c95d86d89a43019c51b86e30e0234826a0c30707a20cda668c67119a23ac269cc01d01d934860548a469a230de43c44cdd8ada12023dcc98f1bb502a675887b90152290c0cac347241d04ce1cd902681530c2c0548195145616e40338a37002a33445c68a1f01be337433784151f9e02a45118b8d143e065451582fb0266450266ec0671a812e360338a3706670d6c46040a9832a018c07780a882670e6c3dc40a980ce28dc35b82fb032a28ac1d28ae7131e227c054834106ba48b450f40a985f602a405380a504be09740fb832301be287c19981328f730c1c513419580ce28dc3dc8a43101e0654844854093b736cc48041958f72290c0ca89db00ce28dc5c2c6b719b9276e03189db01d91ee63dc8a1f1a3e3552478c5ef18c51ee63dc819500ce28dc5c2820f11e2039c6908b8c970b1ee40ca80a9014a2e1407388f106ae08a412a4b85832a0d5c5c24b8d9b82019c51b8d1121552e1605380a50ae604ea3dcc067146e018c00f84290f72150c2ab85390a8215a407647b980ce28dc2148b850a8214e400f80630f712e160338a37170a065435c8b8d0ae6287c6888e53131d34462d18dda99bb15d45e7c35d0f492e160ca8067146e1a8400a8e47170a10bc66e8a430ae619bc2238a1f03ee083c68888f11aaa25e460e8b6b144e2e461878788832b288c0ca8a43002a1e241838a270696483a3aac30717e914ce10e8bce86cf1abc3d2419580ce391c51b406780ce3ac2096c40d1e2d019e096880f00ce287c32680a9014a0194031835b060e0c2418583b304320d9c199825514463a5c44f898f032a3dd43df8a2b19c2291a0cac12d0eaa292c3f187e7032a291a1b3c12d00ce287c05380a500c604e4099857501dd04b60968a430f1a25dc6358067143e005405380a50112021c0458367026603cc0838a2f25223d343c48b911c621274299436794860d1c3c68979183a005406783670f110eb6079929086cf0bec69c412d94861e344bc8c1d025a289c0338a1f06ae2664511412d8682290c3aa8a4b06ce0eb43c6897718d625fc59f8bed12f230745d98c190fca28fc0338a1f13ce026c0448087135e022c1ab830707a2288c10382eb048a087419f80f3024e041c0968a2f25223d347638a2b22ae142c82288fb0a9a177c2f680d90fc21cfc51d862f1386087c8e34c29985211e2675c4390cf50eb61b383ad0e9e1fc2437c5730a790eb65238a3f19d621bc5218347074a375c521879512f230745ee86ef0de2019c04d89af075a0c7419287b1100a0c042dc8d2d9076038a68fd1a712f1346613e86da99d721bc3aa8a4b015602a4371872f0eed21be521878d12f22f745078fe086cf290c1b38a4710de30361d2898b93161e324a1c3a5237224764c787ae91a72ecc60c8d1e86cf19341b3801500ca018c3df8d81076520be114833685c3306460e91b080cf20bc52383a505c220bc523886f00ce2cc44c887ae90df1d5452586e51baa28fa417c2e100ce2cc44bf878d148624f432683670f7e0d141c888a510de081c4178a2290df0054727831c905f075c170c067166225fc3aa8a4b05c21f8c6f742e180ce2cc44c8897f0eaa292c523878d14861f9c0cacae9147d019e1708a3b0c5e1d54525801500ce28fc417819510de1f9c521878d1a2625e44c186e317ba3074408872f0db20d4c5238089010e0194031808b07720e946628b6b063a358c2d48a2705f61f847a68597071121be3aa8a4b1baa19620cac75514960b840338a3f032a20bc52381c90e5e005404d89af11a61e24103820904020d141d28d1919d6168c2de85bf1602) (ReplayFast.packedGroup 6 0x4cce2298e69079a0f3c34253319aa21a5208ec63b02394cbe7f88978a65b114434c532b970e043498653299b4a15942728f00a64f0b2c3bc532589061612991c017003624c2990c4f3036e0b6400c531f8e861d0475b531d8e6e1ce475b477b8ef61dcc15282f490d721ac410531b8c1e043c3478562a63312748fd531788a2114c00b80469dcf08d432380190e923b9a98ac01b002e00644b44685a59202243428562a62720a440a804ca5df1fc43ef505d998a0db42d1905c9faf0e547eb92ef11714c4612e825b05420bda987c7450fc14c36323864500854c2e5ee8ea2a61308dc1eb8336a60f1d243a58eb6a60b3cb42b141e983da07a412c41f38dba1b640f9827ea3d7142c8f5878ca60739243ee873b1d6d4c06117833aa5ff1dc43b482aca5fb14342d28cc8a1fb166c2cc8153092a01d20b7c3a51176263c4ce923507d62b9c662828f239605bc87e52fb87d2309c18e52f986b60d640284ed5875e3b5297bc6c10ae24bd61ac87a4a5e715c4978c6bb15f54bbe5ee8b9aa5db0bac84d52eb87ae006213cc27900314ba61a38b6f19b54b9e455836a99b30f0466c52e5879a0062971c3b1075e01d2970c7bf0f760ec45f452dd8fca4b7458883af1ccd4b7e1c781ad067d4b763f291e299831f2c6028cc09c3f0a5470f428b85220a2a96dc15f00ea06bc1d78271070d4b661c1919aa5af4b5c324864b12194b5e36c86df05a61cc486c52d581ce21ba905c5a51559005600a920aa437005490d51e3802a478a008c01500212fa600a8be89eaf00547ab4ed7802a3b5a646c01519193ca600a8f28a02f005480b4f1d802a3c72789c0151e253c4600a8f109e1300547844ed1802a3b4200cc0150031005e00a80168037005400d4f2d802a3cb25f9c01517e5399e00a8e669cd300547344e79802a39e265ec01519792c4600a8b1086c700541b14b0f802a2c3a5afc01516bd014600a805096b300545ac4075802a01d2585c01516152bc600a8af09237005448d4c5b835e316a969c50b15b54b462588820a59f08245b2829506394b3635287372597112c34b52c9802a019400b801b0032011c34b4d6186ae3582963c6fb0db94b1600a85cb0b8e01d2961c1830a794afe17e8c3ca57b0a9c10c52bb86ae3f8a95bc345232d42f600a801b217924d600a86090c1624d2958c0152562183c3068016a567339c58082ff14554ac600a860f0c1a0064796894ca5131f746a8833ea1e343c49378a0ea4cf0054354847b08ee15dc02850db802a1f743ed8c39036e0f5c86d525b802a2bc436d5239802a01d458784910b31436600a801b21b1368e00a833b0d2a368c3494e7d9cfa1d62916c4ed240716845cf859923ff05fc78c4edb836e3b6a6b7c7d11ade4ae28fdc6df0db20b4c13f51ed8e8a0f648e3509385d2424a8e3c0150032005c00d890aa34f1b648d386dca35b00543978ed10dba1f748d3c64b23370b4413f5187802a10bc853866b0cde285c26482a900e913a6274840d093d2dee3568b7aa2b3043419f420f841e3c828a0c74b0fc142c670685a50a1a1c6c8f64f19835a3c62855c1b720f9424634f8692a11311242ad507d835e166a83cc4fd0eb141ce2c68585033647ea829c73b0fb5409e13082aca023087495c410b82160232807c1b3019940362dc85eb0a1626744cd89a11c8631b45ee892b1a46345c2a487ad0f622bd420e8171087a1bc48ac5007a23a18927fec1c11f313fce7048c7b141d3f8611b86929fbf0a9c1c34fcf941e3e0e63d8f369f032ea446187cd0f92161416184d919813dc62f086229ea347643d64f4794fa081c5314f278b4216640bf815c9e3f01bc2ee4f1b95021b9453e4f19818e0572760c0150fbe368c3ed4eb7802a005c0084eb18c5e195a754d2a114b13a9e74b85a10b3205fc26085dc9d2f138425b85089cdf0edc2d0859902fe13142ee4e55839232846664e5384560cda67ec0df068a33f2727c1cb039a060402781369c8f06141dc41eb86b20e3c0f582389c63266461391549c1f0f5c6f74dff8c1a1d143ed4def8e8e1f726e8c0150032006c00b89549b4f11f423f84bf0865368e0d98b589b43081c5dc4d6395362a7c53383a50dca0d0c4a24d5185ae0192690c10f0ab933d65178a5280cb00540324cd1802a183c7968019002e32ae0228043067d31fe8dc8a6c98bf1dfc7a84c31847620725e6c3511aa1109e324842694270c2c50945d9802a05ec03a45d58baa01c42ec4b8f8a263e0a5c6c23b04d12c261a19052936300ac4d849e38056278a525c03f238d123601e8ff2884f12342134a4785fa33d2521c34b23fd28fe3c38ea6947727447fe4a37868631fa517c345245928ae1a18fde944f0ff47b8440388063e02511c4f31e31287e01f919a93d7191c78f49af8c96499a44ec73f2105203e1fb91ac901b0c1c584468b832e41e2344c289171d155e167907283cf07c475b40ab83ce317a054c47d09c61202053c0150032005c00d8920814b0d0c4ff409b99560222009c0c70025022600a8017003600644f9408794e208bc55f4067802a30c2032c0191e35018e54a8acf096a2a8a00ac0891496019c51b80870d6a290c3588a3f0d72288c17583470f1e34844c18811002a287c4ba8d6307220e941c98a47144e20343e0401580ce28dc043869f0d72348400a806500c628ac217889d0ce2)) (q (ReplayFast.packedGroup 6 0x5006184830b01214ffe00b9378a7fb0eec1ec81cb0f1234cc184830b125a242c4aa894d072a362a9fbcab715964abc56253e7951a340455b53e592762cc45df897f27531e345498d2315414e7e65983b7003e4de69bc85a0a6fb2a545518d0115954de60bf81af02b90dfe1bf8bf4a3df0dcc1d783b106ea01d425c86dea06f40dc33193ab26fa4de41dd93a923de06dc9f186b5084a4f928f7d3a9206e198c9d5866926fa4de41dd8601166a41f4048893121421a7c35890bd014e008c38d8c42a06f4df48f787c1075e0ec41bb903700e947be9d4939f21564df48f793e727c64de41dd842312260244498895527ee1aec3548023127e029a9fbc9310122177c9fb53e7879a4df28f7d0ab26fa4de420a8601166a43f42cd808f1226024413a83770f8237449d4893127ce1b6c3168643014e24fc01186bb23de42f29f3c931011e02441dd871927f6310c85e53a987a24df29cfd37d26f20eec1db93a9183e16649cf93f50fb213cc00d85df01224f9c9fdc6bb0d521d329fac6dd0706167a9cfc2d915b2023a9bed39f085e4df29f5c01727c94df69cf866327564de420a93eb036e288c35a937d1ba24fd43dd537d836e005c00d85df07764f9c00b90bd0036258c302937ca7d74e7c33193ab26f20eec20a860108da116c35c86b50d6241f47758043121a2534011856127d60dcc1c893f9994e4fbe6048fe49dd73bac00b53eb92c625544a6937d92d2142c9be539fa6f24fac85593ef273e1eec9f893f58fae0f6a9cfd3ef26f24fac85593f127ea005c9cf913ca7eb4fbc9bc93eb21564fd42368423279e3b629fbcc9b21794fd69f790ab15de37449bc93eb21564fbc577801b002e244c0338047113a029c31791c7082a4fc43eb846d23de253435d86c10f46008c9f9c90d068227fa8f7c01b002e0f743c689791832195c37280230d7e47ba9f8d39f0b354fbe9bc93eb2156025c16c8ad9011e11b422d853d274603042cd8b7107ae18625a0ca870f1e0bf45a053ed956e2b349dccacb27722afa9f5c3b727524fa44fb8599144613cc8db8073234d27de1db89f70b3d4fa616c8f33234d4f9649885df27c94f9e4a68c9b12614f963e68c4112994f8e00b84eb183d4f863318d80a7bf207454253dd959e2b045658ac714be0d345d653db94fe1c6c54053d99506207456653d795060bf41b650b9a17226d29ead08512c541b617e906ca7a709a454353d1971626f29e7c603279b006c00b8e9aa7970d643d153c988b6108c5b8810d011d45268a48f36a78f031c088539fa7464e7a9e2c7710d7e085c1da82aca787167c0ad93c19d363b629dfc017004527de00d801713ee10ca9d1c0c327454ef632b916516624e4c9ddc991141d4ee649f8ac4a76f31049d653b3950a26645395379a6f242ac9d98018a76b0cb43f687a2a2933efc8a453b38c964eaa13bc27703e94ec61e983d500314ebe7108a74a75b1f343e593830e364e129d5c2d905a21b6a9d4c1b7035e1672975c3d925d54e9e9d093a584d22a1c53e8a7f127e2a029d1c17b02b94e861348a84a73f11b429e539d85fa01629bcc49b26f10e061c0878ca73704dc09c818101dd4e6653f912314b14e5e5408f9514b54e56548850b153d4de69bc8097012a2bb41ed539394f2142c53b50cd88da43329c8c5b915194e3e5668acf26fa2a5a9c6cacd07ba2aea9c5cacd14ea4ab455d4dc585ea37129c4cacf0bd62a8a9c3c5eb15354e162f58a9ca7072b242f58a9ea7030be4156537f9f7e4bb29bec5b91c294dee3208d80a6f3126c4d753778bd62a829bac7ef0f754dce976881112794dc63238788a6df0ec403a4bd597aa1c6c3218920a6db0d0419d536b8dc61eb29b4c963244242029b3cdd105930b24489536580ea12547684249840e0d0c124490392064ae2991c01926454d8e2a080cf1cd94d862e4935f8e021eea9aec7310e663ada9adc7790ee60b1c14c86b305e94d6669185270a1a2a629abc3471b83370457453558ab6157422981051d6d22c645883ca9ffb3ff41f7532d8c761a843494f4b827e3d2a7f2c3511fc94c5e1db847aa60b36945c3860f0c1a3ada8aac0ff06bd436e03089510ded3dce185830902c93b9e31d869f230d1a3e88f808c8d0b1a14307860d0d1e1f5c3e98c1319a21e1c0444c138c1e183460982371dce1e1c18493350d313b9e11b833f265a15644f54c138616005c11b91588d1f1a14306860f0d1e0434185801707ae4a22347c6850c1a183c39f87dd21b60f441eb93450696471c77380890c763dcc48946858d1e1a143ed873518251a3e00e8db10d1e0f5c1ec93168d1f36c418587e10d1e4562342c6850fc24c1c73893350ac51a161eb83d90faa3b9c98b86850122191498283350d311a160088684982730e43ef9345068e0eec1e883d707b2471c7738017121a008c6099154a2df0e6c507916f06d94d4e184808ca6a30564053534f87460fc29a6c85502890a5e44f8296804b1cf4012534b819e0c7c616811ea1131594844534983920e945748c4ea68f08ac19f534587ae0f6400d53438a7e285c0764f2d820e3f6c1ab8f2d268308ac19e533f8d5a111c575533d86ae4cea982c01b089e4c12965c74925954cee1ec933982060cf2922c73524894cde24e86d8a66b11440235307821e4c1a996c9bb067e4564983930d265a010a4ddc3d91375) (q (ReplayFast.packedGroup 6 0x51963058cb308660edc038859f1c5e0042a31caa3152a2fbc52f5457a4d6514c35694571cde10ac22d846d286e168c2ad93ed0d0e51865638aa315822b3c38d85eb1b31517e10681f4a86f166424d853d27e250dca2ec0930e99516e3a3826f0db551660ab808ca6a70c2c9a95457a4d619a49775453a4d619a420a86c308b6514ca2ace9f0c863b8c017860b0fa6227436d82cf0111514e9d0826927b229f45318f471e36197c1a58ba2a63f190c771855b170e181c75b931f0db61a641378556a8a3190c7718cb308660edc03986df225e09e48fd4011802208ac19b833f06ae4f1aa23ca91127e2a3a9e2c7f10fb949ae35f86a508b611b433493c5206e340c90e87c10ec6511c2158ec7284650dc0c283b30936402c14e925b0f0e512c30c809324d5511e81b8433076e01c403985990b3e44bca23544f87360dc2a26c3410679512e2af80c11d35512632582790db5511e36c86dd1e1a031c325827f0abe025c30c54458c9609cc36f53c58d7e4f12a17d12f092a024ca21859b036a0334a178dc4a88705340ab942f00e9455619f833722aa010a9e2d3c50d4a10541348a8314fa3d1c53f83470f1e51065a18b98a87f50ec6e8543d8abe1e24086864b0085508e2cc940f0b3d4f169e2845b08d63b843348cb3258a1afca11543b802e43648e390bd2873244c1ca918ca8471cbca1192770c1616447998010a86f166c9f885d9018650be805808ca78b1afc9e2942386120c2c4aa890d1226242c1ca918d12994f1633492770c161cbc3ee846d0d7e2bbc3c4864b284650ac215853d00ea4e8c2cf86d7278950ae1db89f70dba167c167942aa84701c4219853d01d603a41af9422a8573c6419f542386720cdc02182311d6d503e0d893a2a81b10ec2a44011802e0044032833ea6e7180c303855f14263adc87d8e9aa6cf0f0453e532787822a1281bc5c919653ba600b815c9a670bcc5e6c22b05b526b6542912314bd19a65e693271a6626b43318669214126b681b84c51a661aec5e6841508b610cc2e585370b924b14238846b0d821aa413a8ee92842192c4d6849b079e0f3499180a7002e4d9a4d6c6dd05b24fec27989ad01213ba61dd83d307aa3b840e58ee9014e005c75b8dd121b2008c4898e270dca18bc32b937321010b2e16882cb05594ee61e9860900354ede13a86de9a672f34699932788163602699cbcd27c240dca11940d264e1afc29b846d179a116c23886ad1a65202e55d8ac910162b3a699c5c90b960eec1e783cd2856072c699940f276e4ee455b540f959a2b3ca078a60a64f4c9ca178bcca86b1e24187830d1d3550be183942f2867198c3c4542f860e2c943615327a06e1a942358471281a508c96285c90a6e172c2368bcd0fd64c9ca175431861a085aa17c3cf060e072c699835f04ea3ba493a833b285b3adc9ae849b0db950ae1e7855b0c0650a600c93ce9dc318243a28ee0a84f1cbc36d54258c0a156aa11d037179a4f846595421a75609d436d86df09361d32a0fcb0f075e50763f78f28a8370e0c2d0541983663adaa06c3d11799502e6808962a80318148664bcda06e2f3433186692756502c8509400a81700849bc8a23036e006aa00d03708da50045e686632756502c962940d036e26ac77484f3279e1862a05d03708da50045e686632756168c20a845b0d3e1ae4358940b282b164436c84f30e995036a008bcd0cc640dca0a8537275650341ed541799fe29e2a0ac41508da116c35c94118b46502e2ad93f6a8032f343318669206e50248509400a81316443ec86d8a80340dc9bc8bcd0cc650242e585370a6250049624be197c21e32a00d3ab07760f640e58ee90f1250041858327217a471c020813b0726362c8405409a19a2f3433190370d724eac2d1841507b21e24a00830906164c5486c90bd12c60d445e35379803e12749bc5403952e395453053fd952a142c55153a99c86302c9d44dad95262a0c5388a5d01be0d2417e8daca7ef4f6413493b594ee4e4c70a539f83ea023a9c6ca77103a2a5a5e3cbc71a452f3681b938d036e16449f48bcd15b213cc00d4bcda06e4e342c893e9036e4e7c9628ee90b9214c429b85cb0b4610542388bcd07b617240db85a30fb218244d580171ba218b4a018912979b06dc35d86bf07b618245e6539f898a32cc8db80211446006a9c6d40b206e116c20a846d08e211ac9cf85370b924b1421193fd281250349c693f720160f6c9d593e9011e4ed4a08538da71a4fde16c83da9dd309cc00c864b1dd14e362d183bb1dc2402ca0a806705964eac9f4808f210618b43c385950d860334196825503ee4e349db93f6a813172435d9409281b44240d981af011a0c2c06653fda06e4e7c211853708d611c4236845b082a50349fe54159dc2402c6e88017129a244ca09cadf00454ff696285c90b964ff2a08c7870b2a0332a07c3a51b154ff62d183d907ae4ff435494110e8a4baca0754119dc2402ca07cdd1002e029c011891327ff18bc95753fd87ae0f643fb93fd0e8a1b449ff540da06e11ac238846d098a116c2d1872f15b210cc2e585370b923b843978b570d7e2f361dd83d907ae4bac0e58dd1002e471c85e90d91a6624b41ca835123a22f32a05d037098a116c86681b70b22180c9f4801b1d6e2dc4219540987b61fac993c2d9264d501e2b094059e321682a01d2af0045) (ReplayFast.packedGroup 6 0x1c6488c548d8b2e2ccaa3dc59f06fa1b7a9cfc30d28f53c860da80cc9a97182c187815b246e4f8a3b3d48701da19a420a8b350b32166c87e948b0936056413a8d4b08b611b43b386bf273e0e1c186894d011e5134790539f84ea056459a8b4b054e52349cf864b285552360ac942500213c865d18e508ecf352c07690fd04ea166c0ac85990936521c33484150d863c841c3887d28621d9c1564f21966a2d2c15394410c963c247908018a88325344898921121a329c10394409a9703b487e82750cd22c1c6a580eca89b010c022944ca91703b487e9489875e1f02a2ac66908b65152a43c0ed290b190c6c04bd597aa306a8c4cae10a2e4622686c4ef04ef191c68642338c8e09dc1198018a9074f84076425384a63502a40c20714e5324664889c0a8ff36b4548547b84fa0e3aa3bc9631242244c011895512d218bc3728e3f2525519e4a6808f01220234a3354379c662c0a13bc27700314d963979364a7ff26bc04890378db2049c3a640ed8cd203b4052940127fe40dc3dd87c10f2e1e643f48e6108b610cc76386c10d52508c0c2943709d601d49b98f0b0c32402c9a981b524d14ffe07686a901da1aec9ff4615812e1852a3ad4230a7950ae0478091011a0b229ffc0ed0d820294a0093a6a7e724fc53e49f793ee49a26e5d47714e935c638d868298eb049c9418dca814b03b463a86a9014931d607687e3202e1eec3de8cb3161e0a9c33190a097631b443c440a5a80203b420a86c1014a2a1455c942b1581029607686c10cd24ffca0086bb076a02942d192c5176231d453e8f4714fe2a0478d8d7117fd31d61da8cc5131e227c63a50e5956626645364c75a8d2511417c8239042e0ab463a830b122626644864c758f120cdc36987990fb92ec62c894750fc2085c36890e4814b1b0423686bb082a14f40679423014a29f45318f4714fe2a045ff83a5068631d2052cbb1157a2acc0528a6c97634fcc55a8bb114dd4fcea3d80c50612244c9f989faa8f71e24368864b0fba27dc3cc9268a8eb16443f087470daa4e029ffc0ed082a500422d846d0d761b04a12947528f62a3454a8a8f27fe2a42a3dd47b15722b045398aa30c5e081ca3ec50b126d51ee662898f1c86348c54d8a9d27fe2a7aa3ad46f28ea2a3454a8a8f152251e653294778dca28daa3ac9390b722ae4a15ca73176318bc1038bb11331500635a80ec9c6f24e45474e2f9c5e2a8a6d6c5b9158d24e62dc8ac081db03b4331942b08da38dc35c89390b92168c20a947527ed24e6076942b1c6e172435886b90d3e11c423685a30cc61054a00947713b229045418abf158a29c45498aa105d6142c17e8343072636b469188f311fa31ac4528811162e0c7c1f88fb9191207e406780d903760ef45258939026951de2e485a30f1a25e45d9878906120c2c4b18d2312d13e0e7c18cc4a8eb1e24184830b1d35515e5418cc518f638227b9cf730f1150ae076942b28ae1eec35887eea8e7019475b833ca8e3207454040c7818e010aa37ca850b7229da9c7ce5b271d51b61e08a7ea8d706d4a355377a6ee2b32a35c1ad0b39396e72d8a96a82f3824a0b528389364a0a13cc279273d4a0624d9280a8cb17ac53c5461a38e3cdc9915457a85603b421786b9271a4e8484293d8a73f1b6c6a8939f0e9950ae0768e370f821eec3318aef2856182c3e9878928921b6c0f3830b011d514e1b8945186d6511e0cc8146a8572bbc0768e370f82198c2cd859902fa12e403a945b1e7e3ba29e4c75f051e1d629ddca511fb2299298fc0fd14d943761b890dd06d949ae53380fd153d3ed67178cc49e7f4d4c3c44e3781da10bc71b4f0da5662b8271bc0ed0cc61ae43c48309061625544b1894d121a0d2c18d4e2f8b722a224f5c2eb14d509fe04489eb13e503b6076903724d61eec3f780ed206e09fc89783b708da3b1c238845b24d619a430594550b361b0c0d281ad15ae3eda13fc0ed206e49ac3348e370d8611b422d827f0f823b1c3dd93f1274606143f783b3227a1f4c14e944924b61e1c66989f78182010a13fd03708660edc03885990b3e38bc13f860913ee1d1ca154e3781da40dc3348ee328a24fc4236845b263e515430c420d951a511c54a41278db20b4c36f40eda4d61054a2986ad28ae4eec076860727da51842ef878d12f225dc60c8bdd1752202c79b8f1b15cd03b693594530d5a11b422d9457277609fc07686190936049c29b9422824f4fb4a308e370a7903b6935945328ae4eec3568603059211b422d827f085611c4076853d258a1644a2293c881db180c1648f3f1e1a01bc177826f0db60b5ca1e80c50abe512c0768127041a0952164c0170591202e55d8fb510150b266e880a700320b249914f0d9e7e01d40748f0c9e7f192ca254f0d9e1a023c184943c9e1b006479f427f996610cc1db807100e6167c8978f191e1a00742af8f0b0c321b7404b827ea777514c356926b082a51949dd5467994a39429ddca83156e2b2c55f8ac50c5e1b9432b8b3127755196a29866908da515c22d846b1dc25094a32860b28ce168c962859128d21a1c6e854698e8e3ccaa33d26b28a61ab4236845b08d63b84a1294570c1619a4a32842b082a14f4a338075193a19a420a8c191ca21d1c5e6c2ef04de2f32728c0171ca1519e074878d12f2306472887472892023a728cdd1014e00644898e510045))))) (q (q (q (ReplayFast.packedGroup 6 0x40da9d4c9af04fa07d424d86db05ae1d329c0c445082512462cd859902a6124403a51fb82b62cd48de83890b424b140c484bb0bb9110e2218090a3eb03b433851b7836646da85ec017217946de0c380cca1171ccc8fa4fdf9fbe085278fc49b0e621b62582c3ab0f6126ce39388288cd346f4962446b83f20bfc10f8826886701cc78f437b95a628ea076c0a50d52029423586691d3e03b2119c01b02b21682076c0a504660dec2e486ad08da10cc076840708d61054a08443384660dec2e48b0f098a4f841db940086f711ac9c0837b01da108c737437b846619a49e392c5086616548de878706f510ce9e380a504664b1432193b686f709d48fd40a588d619a49f380a5160a4ea2052c0a527020edc11984c5086611ac9f385a1161e0a042e7801f08e211b48db845b0b4610549d49425276e3c640ae81a528161b0c56c8afd05320a6c3c482fb0e320dec9e193e501de04d48458a93154229744d98a82a1174ed43c6897912fe260c60e8e1d167e204488d902f286218bc62c867b2572087412a83412116340452883931aa63bc466f925f2345422e544908b14a550c65478d011539502e9fd8432a75302949c083b704661314219846b27ce16842e7801f236e502c0ae8095206e02949c083b70466131421993e7161e46dc57e829d2751502e0529381076e08cc26293e7161e50068db93b69a8f2afc5388d47156d4f9e05293c7a70211ac73753c3a7ce2a6a9c0d3e1084a5002941c7b126f90e16a2b8acc86f72b1454893951c290de685e801928164c52052c379014a4f0c23582332866116c8d283790cd21f7c3cc9277258a14dc2e5853108e2108c360928302b605640e5813b278e0ce4a18830d06f60e14047938086f311ac119944d0b960de4076801f0812102c2d0815d012a40da1bcc2332866513433492c506f209d457e544d8d764f0a9fdc72f15b14f0e9e1823308d619a49fd85c925dd4f0e119866927f610bc21180ed06f3172496283790f0e192c8de815b28550de69db82750b2a126c9e191bd06f20e2aa20c047008615829fdc423046650cc334841501da1afc962827523f61e1c32591bd02b651028fdd2c50dbe1654941446ba3f608cc2c884c527f611ac3028603289a1ad435491b7206d513623586050466164c3348531258a108c07691bd27860c3c9e0542f94de2b1c55a8a8114b6081c1a480329db31ff4691446b9db2182c30482330b221314a26942f236e11ac219544d9db208cc96286690b264a0c052c423014950ce21494829db34fec8fd8233098a50bc30a8ed9236e1aa4a0a4ed984664b1421182330b2619a476c542f8d6a47ea76cc0ed278646f41878ed8a7f71aec8fd53f783822b829c7cd5314bd4a0e18391bca3f74a0c205802104661644262841515b22bf494081270e323c8400d860b27f64e3c8fd806f053a17749d490370d5a168c20a93f6a7533c1c3de538f8c16177c2d18275161e4e3c3e493a913394fee94182330b22102c09392810036182c56c87190bbe168c2e493fb1596366456753fb998a263c4c48c0b17521e343e48acca7870c34138838ea50708cc33480ed060e164c1c7943304ea4b1465951199a4a29ca790c6030c0e006a728c60904f2006a720c35f067108ce119840b0812198a655c20714c91d9e27284f30ef1198e897928308d7049c00d42798fce3922119c46b01da19a46558767166a16642cd90fd29162d2c0ac837d054e08cc5d887e084671aec24d80ed0cc6192c11982788cc71aec24d808f27f61b6c3318f208ecf32ac23580ed0cd244643b383b1075e1eec03a87e30f2e12e49e147678cd203b488c876719560e4423584151c8251543028d4b1242008c4aa93e10eca51dc489862f0dca195c49e88a508da1b0429e890d019e081c1914e418cd203b488c8e411ca2307ca3d8f218c8650aa728c66901da446423584eb1c6a1aa41bc87889c8319a4076911908d6198c34e928306f22fd2655c0ed0cd21f0465590fd04ea2c1a655c66901da3a546558d4b008a010ca46859f255a3902655c7670cd203b474a846b290632ac60f859f2856190c720ce410dbd32ae2cb83890d520c3ca1547678d7611aea4380ed0cd210543b39483223211ac6558f211c6a307c2cf912f129a023c048837d289a1e3c36e89790e9a30643e987bb1ca13c8620a947b09724b8c88c8ed31a96519a655d487290611ac33480ed0ece446420a8cab1c6a1f0460f94669957521ca41846b0cd203b43b39119082a4a0c6558c1f206e1b643e987c328cd32aea43948308d619a40768767223210542cb87c107120c3ca33446b8d7e3c8433480ed0ece4464a41948708d632aa88cc9af0b2e4e7a655d1190f0e38d460f8caa9c6b1e1c2cb8e34a2331054a3d84b925c64464a3d8597060e0e3c13a827b0daa01d40c29441285e4f8a790c0ed0cd23a5435f8f20a55b1e1c19f4e95861a3a52790d4830ece03b433484151e4218b43c3838707123b6c36b815b25ae253495689129e43521ca41845b08da1d9c0768669082a3c8488ccd4b28813c862ef91190b2e0edc1c4853d061e512c76c4ed3a8f6165c9cf92830bbe0de41c7827504f601d40c28ed31e424f8a769c94d1242008c498944d0e36306a1bcc30f06f2023c7694bd58bbe40dc2cb8389061e25340118931289a2f5288ccc1f225e1b6496b894d1262) (ReplayFast.packedGroup 6 0x318c3e683c515c220a4473941e840b38843a7862f12fe2cfca2a89791832316410290f309b5087e1c4838702a6515a102c97f167e51ec317945512f2306462c89771752318c3e684db03f72f74904941081af1d3c2ef841701ae087c5368a8f0f1a0d444bf897713062fb45d4881105be29fc2f889d1141228e42ef823d1c1207ec660820520850b7e37d943104ea0ebc57e84c71242192c1868f1f24824d441c6423d8776522ca3641fb8be233043e582df20860b0490f83ef213607ec125861d0096205440b8fa515e62c0210fc5df043e08f440e8a62847b1beca188275075e2bf4263890d0c960c3478f9241071a056486c421f86a21e3c10f8a290f56177c3a7948d283a3e8411e548d87760f0453b948b860e3b54a184fa180ba17c4514862f12fe2cfca2a8979183231644bb8ba920121f2a4b7c981125625e460c81c915ca18ac2548eb0847b17c44bf8b3f28f618bca2a85ef15c223944668979183231644c188110dea2c047588b65038e107c1fa867b0d021f1c11e83ee843f260c408898112561bec10f80a3013e0d56050862b0b463e8210fc97f167e51ec317945512f2306462c8981182a2fb45d9821f00b6017c4b78205051e2e64126841b0bde17c44e388290a22205402580d30a52187446480b9023d035e20b85df0e9e035c51c8a0913a229b45478ac10f1a25e44bf897713022ecc5ee8bed175224ac49c9385165217bc2f887b10dde1bc4a45948d291e0d5482a8a58a91f410c3e582b5057e0912a46c1fb0caa14bc70a817119e5522e5048a391052522c51d40d7882e035c4dc89f114422994539878d12f225fc4bb8bdd24122cfc5d48b291c661bc4a4340d78f1a035c20b548b91ce05b4280862a930f19244c3540b8ab615742248445021a5124a20421f92fe2cfca3d862f28aa25e460c8c59176617ac2f785f12816087c70240d792fe2cfc317945512f2306462c8983102225dc5d48bed1766522c52280d71529522e4c0892b2916028c04f8a290b7218aaa45c979183243cc904897f167e51ec317945518b22f74a43c5ef0be2520e5708ecd160151ee1108727257150764c1881112f23064a0e537d952a10749be94778966195aa2bc27500e945f64c1881112f22f741d4917d0f6148265ee8c190dde48247585455807e00f434054338696458220bc5df04222acc5358417286651361348a7ca8671beca188275075e2bf426389130c960c3474a8f1f21160e340d78018a8632c3c87e54218e4e4b461e187ca9aff1254265441795722a345028a35139a0d2c3c6897917662f7420b877f0c6a18dc6f893911652321c3d885270ff60eac9684417951a1e344bf8b3f12f22f745d9834b140a28d44e693911d9a17ac2f785f1190e1ec41d58d7f0e4e381420b821f96ee087a6bfc97f167e25e45d990670cfa088420b40a5882a35fc052541f960214042df81c70c4d50466f8929c81af0d442f885ef0bd650443e587271c0a2ddc10f80d7283b387c4b7541186a217c42f787c70786419ca058e0512de08141478295103209344ba804aa81717c406b421f801a087c21f8680a4db107437786569b1f406c4a7c1c70c55252e1a586f51296253c41280e11b1e2ef419044db840e0d2c3c789791832196c20d8a43096225fc59f8bed1386260c40889771752307426d872528160f14936540b869620a44a586f500b64b3c18089c6a4db387c37a894b129e20a4412927d07460faa26dc20706961e3c4bc8c190cb6106c4bf8b3f17da270c1a5878f12fe2cfc833867b0cfa25dc5d4897918361f2c26d81a1143e123483d926ca80303841d18324a7ff234420f53eb983619ec21a85df27cd40263929008a7cf15942ad501f86964f9c3c74597821a111402342118cce0844380863d0ce21ac4380941d054e165a400ce0914ed084610886b1203e2b345678c9f0c7a2a1c3338a0f0dc64f0c40053e7967625e22e1c5c30b82335280fc6b9203d4f8e2d0817f1ead407e80f8211103a2a0a9f0c0ff00854f1e31a867aa6d7158c232855ca03f1e3410886b126d618f41e082fd203d2cee60e8bdd141e2cec5b5536b8c7a199c542878d150229fc38d897912ee2f745d487c90bbe1e24184830b121618049e185a326d5407e4bb8ba90f96407c4bc8bdd18160e6c50786e31acd45d60b991749acf22ac4ce836b0f9609846b352e587360bf41b5528184d229fa333c66701492da65b4831e86930d2409046618d9e0e32108c2110cc236028dbd2c50b3541469f18b349da70f441c74ddd8c12414a5eac3890b2649da108c6b10422507c9ba4665879e4b922cbcb0f26e9131e1878664842303b4358863d04222f5426393c3126246dc9408597275606dc9914bd597aa4a042cb93ab036e42f2108c63d061a26bc13e93a9092a126c36d821100ea1d340a993ab273d2f569e191b71299131e31e86b1098e4a0481b849d0b2e0eec9d581b700324faa2cbd281206e12742cb8591092a4e7c7698bd4898f1e3431e86b101da25dc5d49051278646dc6ee895527fe2b04563827d0422125438d90fd00ea1f2c1dd84c69bbb03b4358905112f22f7431e93c3236e4ffc6ee8495093609f410886db21fa01d43a693ab098d46de187815b23f62cd42d094212756125424d8075236e005a6eec0ed27860244047874d0db609d46ee90fca787127420986d909e2)) (q (ReplayFast.packedGroup 6 0x2fec5388ab71e9e035c56880ed2086347c1838af3036e0f3485e849b0e624b1c9fa8275161d347e06b8ad101da410c183928315e52fee2ef937701da430c9ec9431075e09d4263894d25063a52568c21101ae29c455b8ad11e1a03b45fd8a83060e347c99b86151b8a18640db81591db646f496283b9030a15026e2c7eb09361cc428287670dba0a646e25337860e4a0c80193370e621ccc85e8159237a46da99bcaf9129a192499b5283879e0f3485e849b0e62506c36e4d1f8aca347c3038603217a1ccc13d908b079a38d436e4f0d8bbe4ddc2b28d1fa6d6043c9ae940a95a3035c10880ed157e347c5684f0982b60c3c8fd8beb071e355e303827b002d2be6325830d1e112b7693e862695a3084406b8a9314e22adc1038acb157e18bc3a783a506862fec26d8a83060e2b748618d810c96355c9f5894d22aa056c5684add95262b2c3178a4114222764550850b15ba18bc57c899d18c6504257cc89f23b646ac432832508360c0457c4d1f95262b2c55b862f14e2355c68f85ef0be23c32801c30f23f53c361038a41142227641d2834328223c3446b889f20060c9256ec41d0b8249b456e92829e1b136c103862f2822227c6b691db10ca0c94a3d841b060203847865411931e05bc1e194109a2b018458088ed1a29505e392843d0cf5345657085011a29347e87986f11a3d4fae2dc8a41142227641dd87cd133a266c4d08d6d17ba24aca3d8df100c22c044769381099a4f9e1e783cd21794e06570850126a30704313529b935e056c4a64d578dde49b468fcadd1651136e8798add2351035e10884db14d6035c37186fb15720d2c102cd1f0f1d035e26d821101ae329410285c925365132102c21109b629ac5598a05146a035c28f874f15720d2c3c7897912ee260c5ee8c1d1752204476682051836318c3e68727078a2b8457383a5198a20dc47285bd0de6080c1728a2b064a25d46ab52a5a58a43f2102c21109b629ac1a5878f130620444bb8ba912f22f74605826914fa2ae45028a35139a08145738cc5078618742de8d69290d430e324849d2701136e06b84db0b921bec07687c10a7242dc2a085731f6e0d7c81c859b227a007406086190c2a42ac11c833c89b7035c652874f09b6430c37192a514da250c56052a584224a928e8ca4314c5430e26d80d701da4d445368ac104d229fc103834b0f1e306c4bc89770e322f7460e8ba90f9a0eec8e883a521860c929a8c0d709b60844652874f254b4a944dc89f1144229cc65383471b3225e460587250e4e05bc5ee9209078a46a4a4152a58c5e147c1348ca7068e36644bc897f12ee26044c187250e4e30645f68b3f175224ac4088c59286651543e683bb183a306431783c515c220a441b88e511ce4a94542948114862e649a8830709620c0410f86f50722016c172809926df25d407152a598324824879941ea3a3168c96287b104ea0e4443e44db81ae32942ef84db270a15948e886ff258a46dc2ec853ca3a3035c65284db158229b41a892a514fe51b41ca91d0a54b035c65284db158229b43c6897917ba46a41a889771752306460589d1141228e410283c3241a521a652c6fd092a141c21585c70995136e06b85df09b61bfc96291b70bb2329431780a50a81136e26d8a73144227c44dc878d213725e44bf897717ba482459f8ba9235238cca4344db9882136c3c64cc18146027c31544db92fe2cfc31780d706a2136c66087c727d6505a660c3510c5e25fc59f945512f2306462c89831022302c5e4816f27412f2604f80a107dd136e4bf8bed042250cc1a8897f167e51ec317945512f2306462c8bdd1816035c10287c70cf610d423090f32412521a230c5df27ce4e22102c0d70bbe1f2c38c82050c022cd487e900b02de2552102c5df0fd6168c96282750db61e1c102839105461ec43bc938908c24f9a102d2c504ea426c36e40d78422035c1028ab309b61bec07690430f1a25dc5d487cd077609a46608a7e89b72b0454789d1141228e43a7878d127225e44bb898118162f745d4892b10a22ca43e487cd203a1bbc37882c32549081606b8211040a1bec076904309b61e344bb8ba917914a6e971929a97931f341dd8cc126cd136e37d80ed20861d3c26d8a650f1a25e44bb898118322ea44958bc89f53005c86c4bc9944227c44dc862f0f92318c3938fa90b4616dc2dd92a504d20a045318bc900e9136e37d80ed09b54d463178a4306a238844bc8c19183a0c745158b99074612c480252b589a219ea79cc5a3161e14a4312862305024ad226dd04309b63ce284dc59507193ce67108f3912ee29dc5d487cd0776330226dc62f1c4225e44bf898118322cfc4958c5928aa3bf426d50438df6125428385cd09953ea6312862324fa20a44738501083a12b432b44db8c5e1eac3a784da9f43125428384ca99830c1c579c21f1daa4dba102c0d704221d3c10289cd146a28145468ab927221e344bc89771302302c4288bdd175224ac59487b10f92318c31182950e4e12b4952420581ae1d3c10289b913e228845328a730f1a25e44bf89771302302c4288bdd24122cfc5d4892b165238cc63186f1254924866be8efc882f451c7d442df942a2774a408bf9259e2e6420d894a847b239c28042058c5e035c3a78e2112f225fc4bb898118322f7459f8ba912563164a2a947b1dfa081454a91a92412) (ReplayFast.packedGroup 6 0x4340234faf8b9a4b8c3de4c299efe3eba272c97912fe306459f8c55185210d474b850909ca1684a03944782b602429c5d03513c53a3e2b9853899d30f0c7cc4ba583f6084406b86c304762e9455f81db958a3a3c1c887ef03b6246c9c541db8e3618bc50889d915060f0417e8e09133a266c6b688651152312c62a83ff27ae0dac05f81db057233a29c5d2e30b9a1eea747c0d703f61fbc7478af10b9e1efa747c7bd03f52e960fd857b174a511c1c8948b292e1b8c578891b030a21bca48821101ae1b0c9c5878d0e36013c4bf8e1d167e1d6c62583571d1d525e06b87ef174a1eec0fd5493854e0a8c12a549194722824547946d14fe0d1c17e878f1cda25e44bb80e1183a22a45d48e090f9a30145b6548ba88e2e940fd80d7157a18bc1a3878f12f2306405287ef0f762bc448d81850a8232baa23cba503f6035ca0ec7ef0f7d4e2e0fb922525d229fa912c62f1a2532be6578393150130a6317871b014a30a266ccaf10f812e960fd821101ae1b0c2e48b0f0b9e4a74a0e8391075e0a8c1ab804f04aa31046578cd9174a382453f4ba5843a2e946254cd9995e1c6c391872127160d1c51c8a0913a22a3c53f862d0f1e0bf466c922312f2405446481d5244932be51e89d5141a2af45488a810c5e0d1c3c683c105fa25e44bb8983202a23245d48811040241ec6579410a83b035c0fd87ef27d7173c76b538b8e321c6c92d8a7f068e09841c982fd19b1359e1e0839305fa359a94ec0d703f61fbc58785cf054e3b5a85fc50908f1426e14f92a483f707ec06b8ac904222aec56786e5181a4fb26ccc3170cb5118600a90fc83eb09f40fa41fb81ae08449f681fb08c22ad4559871b1b321c6c55c8a05146a27343c6897912fe25dc5ee8e1d175234143e583c3290e40a63758fef8b7a1eb2230c461157a2b047f7878d0dca25e44bb8bdd175246a43d687c9242e1f342de85bf0e460f1451d4fef958227445048a390f1a1b944bc897f17ba38748d487ad0c3616f43ac8723290d11867f78ac70e36329c4bf8977167e2ea462a843508c21f227f7c93f147a275450683470f1e25e44bf89771816426c5ee9209167e2ea40b78c6323523b34719929c83f7035c10893ed03f6252e55c9085151907ee10880d70d864fb44a5823b0c5e08fc0fd8ac70f1a1c6c4bc8977068e30645d480a509aa1f242ef8ac70e36240c5228a150f922eb490b85f127120eec1e18085200621d4861942b03a208924a5cabd15662b04547893915bd07ee49f8a3d13aa28343c6897912ee426c5d48c63183231645ee862f0f921f3438d8727147a2b1c9f581fa89ab2b1c8148a84856b293c8148a5a8483331452f423f952224fc54a41af953e24fc55140d78d7e035c1088acd035e42fc53a85df15762b0c3178a1914920d443c7897912fe25dc4c0898318322cfc6358c1512562044052894b0a3e17242a0948b216e14e40678391154a15cc53081c91b1625d48828629024a047c0ce82b5048208fc32d867d205a13547f7841e9297035c9e980d704222b3485f8a7506a21e3c54b8abb158618bc4bc8c19014a30743d58a1913c229243a7938b040e290c258841b060e511c4a583bb2839511e8218af2a75f0bf41cd8b6b063e080486380b521ba511c97250bf8d7e42fa91cc0b501c542fe10880d714ea2b3c0d785df15762b0c3178acd13c229243a79493275e0d44493898f12f225fc60c8c1d167e02948799239217e29842b983a5040e0c940679381998a168c29d50bf9aa607242de85bf217e18a291cc5df0c5e27845248a9724da16e481a8623217f2c04474850113a7135495a470f93a61fd20d7c0d704222aec0d7870f150e0e44566918d29211c3e0d790bf01ae4b8c38783b1075e48e45878b351ef624c20d7c1af2701522e3df87690f814e0606b86bf27a506be85f80d70df606bc587948b0ec61ef285fc0d72926263c85f83b50722527495286ff15a2525c59a859b270224c2a4bd497159d52765678391152e5274a5086e30b721ecaa50c601166a24c413e8b4b23f6527e0ac83cf071d52765678391292f168c3d854918d7e29d285fd493131e22ec45580d7159e084455d8acd13c22924a489497150e0e5450786ef0de2527428f859b027a451c66a88211602220c41c8893068e463417e8e6d269242fc86e549d81ae2b3ca49898f198a16e454b549b80120c0c0ea9452a9330dc41df8146a92f035ca4881af966a1804498827d061a3a541c681af02a6525665e91faa9235244566549381ae326456654918b461a1c567548d861a0e32a45c27515a2402c2638930a9070b441c4426d84da0e1aa2bc5c924393cce65e87331e65405660c8c1d202a2322a19d2e30f85507e1d78275276e1e1c1c6541b862e0e02a08c393068e0fa2a05c13d20d94fae3788d1305221eba417c309105d4e060ac91faa6bb08ac0324ff984024372679c5bd1ff126ce297852701c233ca20bc5ef0be2451c20b8cd513661f2a94dd29b0b41035e35f80d6a66f1eb4507946ea63346a466a51fb8c963c7c8fd8018a50700843249318a3f71ccca24500f8c92127414f4f7b892a26ba7a7c495030e01d2786c5b912c5371618791fb201e005a568c649093a3c7c845823281af2b4437d80d715962b443718a7104222adc55f8f7b17f1347e81a8623160213445fdc8e927012b4606b821115a2))) (q (q (ReplayFast.packedGroup 6 0x43f460e8d4b0cc6182c8fd8913121a25541d2898c85bf1afc16f47718e5e1f6a331c649093a198a395c0171b662552272c15b1c76131a16fc0d7194e25e45ee8c1d20fa0b7c5878d0285bf329c4bc8bdd183a41f4272928301ae1cbc16f8ddd0fb61f7430591fb25090b7e06b84e517aa329c4bc8bdd183a41f40768fa100ea4a0c397874f0ee20b7c8d691fb0c160f6493b42df82c61f14056815115de167c2cd85df0c1618143eb801705be1b5c88f42df868e329c4bc8bdd253a3244157898112563bf44bf8b3f183a30642bd86db05b618b410e8d1f28de4394a2a867d0d021374395843b12a630044428ce706063c1c55c8a9514e64df416f4f07a8de22a460e8bdd27220e543d788c90de24eba68fc347194e25e45ee929d192226044958efd183a30646628a1515822ae454a8a8514e64df472e8d1f05fa28aa5eac4e5194e25e45ee8c1d20fa035c397910317aa3c1c0bf818720861f72881c64b0db607c43c44f0781ae13942d18ca712f22f7460e907d25061cbc9f58bd502fe061c821927f24ee182c2c880171e0e1b74167878722a9410e2d19283194e25e45ee93eb0e5e466c36d8787019a06cc1eb942c97ab329c4bc8bdd183a41f4272928301ae1cbc9b280750f0e12548d386dd0aae4552272cca712f22f7460e907d01da035c27287e520862c3ca1944e5994e25e45ee8c1d20fa035c39784e52206054c6ec80d722c64b5c6a5860b0c120d1c3978bd50fae0e449f4827b00364364489898d8eca26329f4c6db0f0e0e3a8b1d1fb07aa4e7a5eac0d70e5e4b5c304860b1a961f5c43e827b0036458c6e844e581ae1cbc7778dd901ae1cbc9f48071092a3dec9b286dd0f0e13945ea53e981ae4b5c3eb8591043e1e1c78352d781ae0f4493b507d81ae1cbc805940720fa1f946ee87db0fba182c96b85911a054b5e9f4801b002e471c96b8999122541f606b94070e5e402c10b83b520fa37743ed87dd0c160b2c00d8017235941f606b8433280e0ed4397900b042e4bfc137907d0c12182c6e8801b287541f63009277235a41f4775540781ae1cbc13a86db0dba0f449face3524ed4fae6628954a7ab1f746ee92eaa5b318143ed4931926201d294ecaa31c5e3312942d1ad07ae005a8d6c95522c73c34662512ba7aa2552881c0ed0e5e01d424a8d7f27ea1dbc3ee507f87aa4ec400d8db5802e258a687c5df1aa642025a0c101008524c624a91ac89cb1f5c96c85a0856703ac4374211967e387438f92b905661d6a0fdc71f0ea244ac57041c384ea139457e893081af070c10880d7159a07ec36187ef15762b0c3178a1914920d1c6538979183202946da86e315e22de46878eb102c6173c54383931682033c6fd8541152d37ee06c89e29b6b329c4c08c1512f230745d98abb14322784524823b1b6a29844048a970b921eea6dacdb5152e17247474db595761eec5648ac3194e25e460e8bb3183228644f08a490b462c3c7d78c8705022a1c81e8cdb13c611d410089b38dce26ca665d4230a81070e0e1821101ae07ec5598ab50e362adc3f78ca712ee2ea47048a7d16f23ebc9ba4ba5868a30645d98c1d11a62d946668b1f13c6076e3c1903a8387070c55f80d703f60844361823b03b511d6317847496f32bc42e78adb92361efa23acb6513c6195a15ac30b021a4dac2c980cc838711d45d28a59069a1e3c4bb8ba912f2307406b81fb03860ad456d8a8f16f21f242ef93850b3615946894b7983f611d406b81c3174a0ad452c834d0f1e25e460e897717522af43718db515b62a3c578816318d6282451c872319961dfc3188b79153a159429e818528392de69268bfd16f1332e52c834d1b6a1e3c4c0892b12f230644e88a091a1e029432b8209216e15049c28fb70b3644f430c818d1f32440c51d4adb869a2af44e88a091472037c2a38adb199629fa6d8c81b11a1344e7db853c88eb084406b86c303f6070c371823b15e2058c23a878d0e3625e44bf8c191c3a2cfc62c8b651d62446c3ad91351896080410482b3104a4a1223ac0d703f62e940e186e315e218bc15a8a3d13aa283452d8d5512f225fc4bb8d1318322cfc5d48c6b0402029475884750a8242dc7db818527062a7c2cd913d0b3e40b4a0b86190d9e47f45408f7f275a145c6fd447588ea332e48d941c856b1c2458741c38422035c361823b03f62e9415a8a59069a1e3c4bc8bb3183a260460a81c326e92b6e1a682fd2446458c66f9217244235cc1488cac838729641a689d1141228e42d185c9161e2a3c14080df1996151c297907b1f4a107440b81c288eb28f44ea8a0d14b62a445408d55069a037c17e897915b640547368bb30a1e1444100820907321fec4f188210b6e14ba15ac0d703f64dd45d281fb01ae11d43c68983102225dc5d489790b92168c3f78faf056a36c48928a769b632ecc667912514f132be1a68a4e89cb09d4263447583f6172406b87ef1f5e32bc38d84e508ea11943c6897f12ee2cfc5d48c4b043a36c42ef87c89b6307ec06b87ef042203b48618b0f0d861ef4a498db126d60cac883804289cb035c0fd85c901da430c5d285cf01e22c3c27286030b261644a2290370f0e41fc9e044e589ca119c2ad44e58422035c36180ed218607ec2e487ef1f5e32bca03929d0b9e2c3c2e693eb053a0a8c12a83410f1e1394325830928bd501e2ad822926d6) (ReplayFast.packedGroup 6 0x4e8c7575189a3121f82981d03f1541256e171871f12b54bfe5408d2514c547765f487c10ce2474615383b2a1d72a4467e8a5a99f30f5c3f04b9d87b21f8224bc095003e125c0ae85a095bf0dcc2cd82a702fa01d2065cadf05be032c36180d70c7a1c0477286670ce207dc4b986db0e8e329c4bc8c1d12a62bf479f495399b6471a065cadf0196199c1bcd1d1161e0dcc1d9817d0b35032e8ee8adf06f2166c30085990da21b1c3c487c101964d4c67c437995be2c3c38485cf0b92168c06b91dd0e8e1d141bc89531dae0a7457e90ea85630fa41f582b1031e2e72875c78d12f230745d987df07b24bac00b9303238d0de68ee8adf01ae1f54587870901da173c2e485a30e8e1d149be878905f60c2418592ff276a1e344bc88a9183a0c2c18482fb0726336c015837926a6127457e90eb0b414ed6861804326d54bfe48583472186492a1bcc78d12f22ecc00d8379262a244c477803725fd4ebe21a8986a6fb1e1c368940519a54d960878eb6a5df12bca3b524b94fa29fc53b8a790c5e4b4a8eec0d715be1e344c1881112f222a44c687db0fc20eec1eb83d925de47742cd8aef027a41b48e351dd877622a460e85a3161e1ed43db828123ba409e17e8cdb072650440fb836b05ba409a8eecbb314fa26f44fa8a2514ee4ed49c98f5f163e36541a3924b23b94c0e98a8cdb06f2244c4778037116a4bfe1438962a5df4334861936b021a3adc1989107012126362e4859b131a18042cc814d092a2bc4a2152d78b425114a2c4ee58e8a3b92916c4f124594a6e16f928987b24bba895c601086649da80fc01722552b7e56f909b01ae1d1c3a2863d0cce4a1480f8f3f1ba1407e06b8adf0cce426c35c87450e8e407c942863d1e7d4a1693b87052062436614d8afca03f18f48e38017203e436293bc49d0c024f8c94151d1842640c28d6c6350c6e339c52590e10a91466e2e592c51eae40c414d86daa117126c14f495392a61f7a56fcadf2116035c84d907d8e8a1f7c16c907ca1370b7c3fb80d6a087126c4f74adfa1160b7c06b87df0fb60b6456f878d12f22f743a2934507b2410a56fc0d705be422c3ef87db05b21d141ec8ade92a70b644a9936b16b248b475b41a9835206cc09c5043802e00648219099802e006484c8912965b12545964adf8036005c00c891300462b7c2d1898ca1170b7c3f84f1f8992166216fc6b105bd3c1e1ea900301193ba631e8f1e834b2a3c49c8cc482f306940bc8ee89dc30e6c8e34ad186a2336c80c8c89207a07e465647118c7a4eac36d80ab0ce119a6587871123d10b7e33482df01ae2b4449a8ee10ed23922770c27b0e7a0f4c84593f50db92b4606b8ad124ed34c6698898e95a30b7c06b866907a60f5485e8ad11bb92f5624d909a95a3035c16f866907a60f5485e876909362b4494d466985be035c3348bd50ee2009449a4bd585be035c33487e517aa24d43ec8d7f85a24b1c2c8921c97ab035c3b8c7e50ee119a616f8a8315960e5455f8ab70c5e28444ec874f01ae2f5454985b90f62263c4c4899311ae390c6368d6d125649b4770866915424a4c2858d170836218c5bf80b30606339c4748d7f1e0d3b865658a930c5e2a0c1ca85b90f62263c46b926d132624ac6b68c6d1c86262450889d90e9e1d8c7708e9115424a4c2858d170836218c5bf80b30606339c4748f078a0249dc2ef86229dc31d8c3b487d707b20f5c85e849b234e10cc2cc4d7f87b20f5c6ee90bc97ab035c3978bd50ee235fc3ee4c2f872a2f744548a0f06d61b8c6174d7f85be035c1eb893497ab035c16f8bd5126a1afc3b4860b23f603b439783b5042e3b843318f0697ab035c93b82df0ed2035c076876f0e5e35fc9629379201625345ea83d923130f5c85e5163860e458a4f4c34b13d1458e1e89303251143f600c801b122519a630290fc8b27164c33451039332299287ed2d926d6377493b873d283141f61ec8dd09f43307417e83470726322446492612311254e30281b326d51cae1c9834705fa4d8a16fc0d705be1da44a98e490e5e1bec3718fa10f1a25e45ee87db0c12182c3958d4b0036374400c90439e1a376a395c60b0c12168c2c887dd16ba0f4c9dc872a9f430b7c65e895302a6035c39786ff0df61b8c2e592a515de167c3058d4b093a347c6e8801912261afc4a190d89a3f0f4c57c808e92a70b7c06b872f0ed21bec371878d12f22f746ee87db0c161afc68f8a0f12a5347e53e8a7f0c5e47424c6d3f10a75254e7078dd09263005c8e3943921b114ee68f859a85bf0b7c4c6945712a6035c16f898d1f42410c331860b23f6182407686bf287e47ec10b83b50cc6023c83e853b126141f61da872f05961f72821c60b23f61cbc2e486bf1dc13e8606b898d0ee138ee07485409aff18042cd8d7f1c7537a600b801b27d532461eb8de8931b035c3f2898d076a0b7c076872f0d7e3244304860b23f6085c7708663287e3c1e652808f1e0e01d429dc15101d214ec0c5857303993c1e13792fe9dc3182c30492c50b2226aca348649287d324616f8ca5131a03b406b872f192218042cd8e3ba886347e9d185409923035c93b82df258a035c3f2898d076a1afc397900b042e4bfc13785a3194e25e45ee876f26f24fac5ea83d9002d2f560768ee1093611942d080c30a7d263606b87e512a71afc16f80d7194e0d1ca038979258a)) (q (ReplayFast.packedGroup 6 0x1bc44cd8995082e3cda0bdc17b0a7738dc29d417b82f6517e5428a9515722b3c55193890c5e4a06285890d9e6e3dfc4cd417b8e9e032c486817b0f49417e4868a7715120bf41ca83c11892266c454905e921b2a1c54b8abb1cb60bf42dc8cc50c5e47620bdc17b0b7215dc87d862f287640320bdca77151a2a2448683950bd616fc2de8fcf0de22704514806111da209444c8a971c5e17ac79b89a31022268449583c10aee05ec528823b039218a41f6850101060bb284dd09b0196168c5608cc5131e390c29d8a8f25023aa4a2ec56f179d148e17e8cc5072a3d444c788d7113e19742918322a137426c2d180cb28ba49bc3d2545d8ad6426a806c90d137a289453c8a87150a4e4c53e85eb201a33143e48c49131e1c9c1e28e4318da46ac58f94599496152284dd4590b462434065945d0f4a0d6413493d3213629e2a2ed459019644a2a2cc5a3121a15dca2c8a7921362a1aa2cc5a3121a43ec317943aa8832984a1fc2fd145d50ee17e9397285949be937943b150a33144c78e43254241c4527543b86b209a2937ca77271a0d74937490d921a29daa1cccc510ae4a82a16caa327124e9e69f8a5ea72f33144c788650a1633d289fca7f15822b0ca368a59227e33129b5c5a30f4235749b5526f952a2a5c5288cc524de44929b5cf8506b209a49e98a7914ee426e5278f198bd634fa486ca95152e2a242f58f828a7729fc560909b158505ee54a8a9714ca2a2478c8a508197032c29d890d202e17243cb853d0b3614e40bd8af101d94cee53c8a891f2a294a94fc20725f52436486853b019635d43f18c7310e947fe5378a8107260d0c17e91fea50b4e5c54848758fbe0f6416c83bb10ea1d149a292eb002e42047ca8962921b032c35a890ca3db20449dd5167821a49a2486c0cb0d82243287dca7d15762a3452b907d87823e52486c90d019614ec7bb936b0ad604341bc855b081a44240234f77a89a2636940874f0c5e4e3413493d3137a289453c939313ea298c7a3871b0bd60bac693843b087a26347bb83910f821b8c97f91b517f13dde17583430bd61c6c83e85bb0b6e3dda83ec2eb068617ac38d862f28fa42ec20e8f779eee251497d86e9253d3dde18082ff0f921fec4ce88210dd246ca4c6c3430bd6168c587947d1a7e42ec140841d10422064421804b049a21e443b8bb3175231ac58f8b1501f612d2486c0cb0d82032c35d94048ccf18bc7bb45458b46487229dc0cb0a8a2b0483e890d0cce1adc29d490d81961514560898d157a29fc55986e5121a283a83ec0cb0d6a15145608a7f019638dc662890d931e227c36090e48a7718f4942878906120c2c9a9890d121614ec1a185a3258a00cc0fb90309ac741f43ed454581961ad42a248758fbe1f6c70791ec8a8b151487d91668a8b032c4c686c1274e15145428ab914e6520417e8ab9158e26641a182eb07264bec4508c1d07762fb445c927f0fbe1f8412289750f321d1c10e8a5f267637422a2c98d019650b42a28ab514fa0e6c17e86c114d615c4a1d898f132a0d0c175889f10220c7c1f88975019e06ec52b89df0a7e11c409d454581962634a1685710d8250e4372854514c646e44c78ae88a8b032c372862f0d8215c428f8a0f1ac6263c4c888d71ada084463b8bff014a195ca2a85390b460bf45fc820110ca145428b8803001e21d44688225083e1a04254854520b150e65408a6f040e0d0c51b9439006550ee53e8cc5141e50e62d186e301da14e2a19c201056150b68b380cb131a43ec8ae541d802e244a87dc0cb26d615ac086810f0ab611242228ec11d6e51043cc83d721f5457636087b9150a28545228ac715722a545398aa3290218bc28582fd13320d0c17583931142226c60e92fb17da2cfc63588b9077e0ef41268b7f12ea45723dcc6c10f7227345028ab5146a2a3453e8a6b15364e44662839505fa142c1a1898f132a21947e38c6d102203647dc8c89235b0ef48d647b98d82501ca0e86e5285a51bc53191b90f7150b637286c1141e263ca168d6385fa358aa16c62f0a160bf4432541d950229bca3f9419840e0d0c0195407952251e453b516781961b048b34dcba80a4e848a4881d1b962aeaa02d47115914fd6563871b159d4fce55a871b15754fc604a945ca7d72a1454a93e5959e297c94dd3271f294a262648716a3ff2a7c5488bb514b5459e4c693a6a17f011c04890be9cfb39f43d65149a2922a1a87ec01721f945269f98a80a1374e147c14f198bd64522669d16714cd263635d80ca86f316648ff85a08197263433380cb01ae18f466987011dca19c41bc897315fa1b6c3a38f3f2179334e16f80cb01ae426c3a28747251242f24c6d29b0196263406b87470e8a42f455f8ab70c5e0b7c36193e515423c643a3874519a642f278ccb0f0e1203b478c537d8c0251642cd4cd38c02166c85581ad26a6334a78cc5c91526173c2d187470e8a42f438c83d926fa1e24185935301de12744c385a1086a11942338f1902f219ec09a89411ab229729f2c10f26d54a6e065898d01ae1d1c3a2929b21794f8e294918981c237ea4c6c0cb01ae26345779188a7734f9423a5189973a46224c6d09b161e1c2406580d7131a422ca2d8b9d2179263684d8b0f0e12402c2e780cb01ae263454982df0d8619243f0894d07764ed65418b9d19f242f40e58f95093629742d0835701fe) (q (ReplayFast.packedGroup 6 0x33842dc898f1312264c4ef8e432606229c49583fb163e14a4317863710061ffc00780e11116216c468842100be12a486e862b031e051a1dbc05901961d3c1db87710df62e2c4de8a2514fe2a0c53b8a7927262a1c65385eb068e25e44bb898118322ecc60e8ba918d624ac25a8549206a10f46b38f9d05fe0c0462483c514953e764fa8a25137a1eac7ce8a7d0c7a41d433581f7082a0c748568d229f3b417c967800901f232b26b3c3c30e4e1f425c5c059076e1dc437d874f019615ec5f38f9b0f5615ec17e8393068e1e444bc89771306302c60c8bb3183a22a45d4881119b62e2c18f903d03ee03646b3907520de3e74561506f868e40f41c982fd07823cdc70492d3180a2f244fe8b6c9f3b28645248e5b20be2aea6b3c62d1ace2b0c317866d15753e6e5448f9d152d2f9e4ec8a11157e2a4c5508acd26ee142c17e839307823cdc4ce899b134231b443288a9125612d431a863727ae40d487490a31f110ede02c857b10ea0edc5f38ee987823ba45658aa31f36329a774c7c50b7233147c1898f19324dda5f3ca93152a35ac1ca83c11b150ede1db811300b215ec5f38d6a9bd71be47744be78e9e032c17e83931bd60d1c3c8831b12f22b044ee8a15148a2a8c60c8bb3183a142c66d831f207607dc06c905f17ce2ae282fcf5f259e401423a4deb85fa032c55f8aa11596142c2dc8ce113be263c20a93030c5a18bc87a8ab69ad72a4c54a89c114520d1c1ca8ca705fa3b7c4bc8bdd183a22a46629147063a0c7c2de8293100a335442d883b1106526c0718c118162437243aca83150a51bc343484fa3b233121dbc05920de213c39783b715262a5452883951a92362a427ca8314ee32bca3793931ad6293a1dbc3b706570bf419543b794ba421452f432b945e0e4c9108aca80b3032c6f580590ad615743d283791d2e0cac1db905e80b3510443a80590196213c199898d8c7a1c04335866d03ee10544c68a7714f24e4c52785eb01be0d145f78e5511fa168c4528c1106e52636380863d0cd61094895911f0f120c2483e892c909f21d402c8deb0196213c8b7944d131a5012427d44110ea37ac0659479109e29fc4e88a0914722a3c54e945f14b1213ea3c90fb0c5e1c6ca3f89bd144a29dc4fa8a792726293c2f581c901be0d1472a8d270b4616ec21a843d0b323a5c1db847b00920494425884f10922ecc60e8b3f175202646258b150fa20afc6ef547f8e3618bc11f912aa8f34a14540544190ea37ac06593d322de51024b6c3c11c1225b48365477882a01244dbc435136d165e2b5855d0b2e156aa20ca971df22a1a9b5c35b18c108fe17e83c11c1208fc99d528587824a1277ccaa513c228645248a6128be2b226f5c87500b2032c3f4936b243911a63f48f290e161eec58782a7054637ac234877c90eb01643f180cb1f0a21d205bc855028d016677c80b700b215ac2ae832b8c7a0cac3c4506fa0de2a5a77cc0b71df20162837cacf28822a1a803ca2f14b533de28b8cf69c8b17ac8034d4d9a9a331207ec35d0f5102de7228a951546142c5608a1513ba2a1402c864d0af60bf407e8acf27124c9c79b899d13363e1c6368865115216ec03186350c6e41b405b906e81fb39145428a951546291450a89dd0196311456380fd0f4a517c2bb8a5ea8bf0e4c17e850b0392037c1a28f9519863f1c1df83bd1136228c60e8c6b125622e473283f115c20ba480d543b824e4ebe05586de9c731fb471c526f94ee51bc53c8a870bd648a669f8333149d45be2bb8bcea27f44ac2dc943b0c7a1be43bf866b082a277a895ca89152e426e52883c1207f44947df8c48a047390c9144e4580b23914199863d22561e2417d8309061628bc4964e459c8a016243ac8750fb5391631e912b0f120c244fdc30b12c5277e7228cc48a770d744604417886a13dc23b41e9951a2a444ff8a6480b3105c29d8a9500b203f65638a8520460e4c17e83410392037c18f8c1d06b222e407e8a7280b314ec02c841701961e942bb8a5f150a0e4c17e8ab915822b1c3178a9501963e5406f81c9068a0eec18f87e11142228c60e8719167e305445c8cfd024a0fc4079804905ba0bac19c833d14e607a4185821d1cde27ec9d7867e8a77105c29d80cb1cde3a9c81f89df20bf15ac97c8480a07f0d0453f8abd156622b44ff835d14d9277e81f83410b72417c53e8a9b072a0bf45da89dea0bf40fc1ad862f0b720e943d8898f1c864a8452782fd272d40fe5468359280d14ee0658d770a7522b653f8a8f287e296229dc0cb0a7629fc54782fd145e318452c453b882e032c456853b0f0218bc5178c6114ad14ee20b80cb115a16e4662898f1c86235c29d878305fa2a0453e8bff062e14a2456ca77138228a44fc8a8d15122a441ca862f15d20bf44ad898f1326265463088d7113e2194495881114a22ffc28a8517068a3bc466f81c9041208046738c891f324384314453b8b7231849cb4417988a016602c8417207e22b429d503f86b2372a20bc0590fda032c3d0423fa07e26720bdc23f151901660bd841700b222b61a08e3720e244fa02cc17b00b22a1454a8acf264e4e847ca835d14bd016620b817b213601642dc926e80b3016454b441782f6426c3a7853b28be417c2dc835904d240320bdc17b019635da02cca77138228a44fc8a8d05fa0f042cd813d00b245bc45488ad0dde) (ReplayFast.packedGroup 6 0x4cec98a83bb1bdd4ee63f181d71ec64ee49deca05139a28d4a2f8a56a7734a5445088a316622cfc4958c5928aa3bf4a2f93b59c1e42027b1cab514de47fc7b18a36a72f27745228aa3158e2854a2f8a5ea717177c548938b152e0f0479b912b134620447dc857706b63a0c532538b8a462a542ef900d26bf1f8c63952818032258a806c7e3072629440e481d727763d9445f8a8d125618947c2c5a326bd3d961c98a652776309c4cc494581de148c2ef8945150a1fa47b28a7714f21fa49c54f398c7a36ae37c93aa928b03bc4a285230bbe36ac13486bd1e7240343f48f84a01b2a8c9408ace9e7340349f24dab81de251429186090c161f9c79c86af08d21e841ad8daa9e7303bc29189451d421f9c30586090bbe36ac17e83931e724c5452980250776411a79cc2fd0fce1aec3d08341215248a479c8a572717151469f4f398a161d3c94a889b114631ac5df892b0a923bf421e921d1ebe3ce294ac39305fa330c4cc8a4ca4531f9c71e4dab85fa297c6e88393208e1cf46d549458a462a544a2900c88d31fa435784690f3d40363f48fb59c7a09a24a2c9450d5e11a457d49458bbe2a344a28ea18d7615dc57d49458fd20e4c17e8a51068a072471e8a65128a266437188a30f76334e4958ea08a47334c2918a791b6b29dc3d5946f0bbe42ec1d29229144a27d478d8a7d0f62263c46b8e430f732c7c23a45238bbe36d466985df0f724e5c19982fd0f56213c9ca850b0a2228b47178fb513fa2a6c4c986e50a464ef4495938a8f73182417e8cd3152236bc1998a910f562a34a0386e5277a1ee42bb87a7009e10543e9847d09024a54261c4c30a1136be3058609072a177c8068a8d0c7a447c7818daf0d6a258c212801b268a3fa4115835906794036528834515d21b944ad898f132626548d9889f1256204410489f9138229441a281c919be32247cc862899a71eac3a78cd328de4ed4937900ca76b182430587e71c56471a669c5df19a636d66da93b51f9f1eac7178f83154936d617e85df0af62a5c5148a8913823e0c79b8fcf0782168c25985bf133a266c4328bdd1152145c9ce90f7027a33542cf885509d6051c0c6861899a718243058db50fce4e5c8349397109e142c7da8a9b131e227c4cc87a719a54e5e17e87ab109e142c71793969b6b1f9c39787dd0e5e383c9ea93451b694ed6285884ea75b145421d881ea6f3266c7045373873a263c721805f0a162c7c7c88526a6c30efc836534981c216ec29453299ebe4b64580901b25b7038429452d98dd208245b240ef80b203bc54151cb8a1a472a1cfc39d073d48ce3e293aca4074dcc2ad51ef8e0247ba0b0c01d02c1459e00e9166a403181c9e74c1387ae304a8fcc709283d456618591589e274d847894c398e7e4b64321802f18721f6c30780670d32022416886e1275612f42744fa1807a3e82404c3451011472e014920091f72fc447d4b6d89be2db268acefd1a293ba604f8ee8a35b0d149a449a9a34226a2143c02d050d37160ad8dc4a33702848e55047868a411a62fc03f18bd2fce2bb8bf29ceb468473a50bf808242fa0b0d2db02c1421e21e9086a2cf0c2c8b342c980360b22609c74b182533463068cd0a17716ec85d4cbf8c6e32fa84cc01b213144d631e919aa15b11249944f718b4a3dc2848c605240504ce17e81329f973c4c7e550858b960aca799c06f1e65347e3a38d1e9a97352c59a446b8c6e11aa83ec2fd289d41be9bc8600a0bf18ec848420f8c82083a78ec2371e393c463258f109d7f102475f4015855600527e3cb0119aa2b8465f87f4909f0bf42dc884e9f3b335465687f50bda50327cdd135084133ae30f83ee97170efc0e09232892f1e344bc8c1d19b607dc1a38983102232244bf8b3f18320bf41c98e6d01c203644fe8a2d138a21d41fd817915350fee967847504021b9c6568cd50e3a33ac3fa43b7813e02841f841798e0241d2077c3b707f60164065857b13b228445208abf15262a845f38ac50a160bf41c9945f14ba03bc0bc8b8b0c5a18bc31a8637156e1c04336866b03ee105418e889b114630744538c6b177e22e42958c8901b21ffc42d8147235a4f5a0bcc0e10b763f1a077ca9306820d0c538804f1f3603bc18580ff06720cec1dd83d907ae019c77587450b9e4ed2077c94d0c92180424e85cf161e16841bc8af101de125ca2d81791d5d3e6e417822907ae4c42774c1c10c3e51626fdc5ed1ad707043124cbf8e3e088c33e4b8b87260bf45498aa10af6101431e87010cda19ac0fb8415085a0c744518bbf1a462b7e2d18ade880b2b141c982fd15262a842858abf148228444ec8ab7080a036418f88a11136228c60e8b31167e31ac5df88b916fe14ac6448b8b16ca1ba443a8dde9717082432a82111bbd10161c9850b080a228444d88a3183a2cc459f8c6b177e22e423a8b7f1ebe32243748cd5105221d638f925f0cf910161c982fd0a160c7c58b8209040237ec20286e70b6e4ee2202c39319aa2c0465f87f50876101445d8c8910ea251c340867b24be223e38e8ae090eb223c42e85490bd2122a202c43b18da35b42028b7f09150fee02c887500b215ec1fd857b00b22e2c3f88ee9068e0c6c6b18ace8e1f03642858f5f259e08046fd806119aa238c3874b8b8fe22a546b58f9b072a47e46c543fb93b2284455f8a9315422b2c1d2850b05fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9431788d71ada46e432b8a65082a0782405c60924fe126c3a28aed0b4210cc94483830db90786547878b01de19a40f087e120061c643a3867b1e2e10d40ac89870ff34e7c4b1466987a641fa0f0c60b03c11856317850b1a4e10f4493895f133a41946b38b151052424c66a420d8c5e1f244ce88d71c8646ac43292d91ebe48c20d7c7ed0c2a08342dc81af15664e1c9f98dc7198906be2dc81af153a4e1455e8d3f198a1b9452c898f0f4e31fa0d7cd7f035d18565618a971432292472d8abb159216e41d286e50f66263c46b8e4310164f8c5ff4319874a1b949138bff08ea265418c8811076d1496219928889231e2c07784910fd219a48f14491892224342928a95012e02543c580ef060e2fec2d190510c2914962928e2f1b6a2a2230ac49b0e623c145ae80908a4b243463084910f1603bc24d8731060e2d747828091183e056c2d18eef198a0e244c483bb188d1246486878b01de124430c8615036206d40db81eb860e0ce40f5833e892324343fc8ab9152a2a8c9c490bb15822b3c3c580ef060e2fec2d18b35092226746d78f0512a912462d18b35152a16dc183862f1546142c5228a1513ba390c44f8c6d235621940318549060203cc21d87f519aa0a0424889550cca0ce41a0835b01321494a314bfb97f650b23fccd4d0ff238bc6daccc5131e390c9508bfb14a51fe66a6890d18c2142c3fc9387272239546628a57131e264c7218c6d12564a4c2a48623082a1aec2bb84168ff3142c3a78d7f1c6e33144c789891c8646ac5d48ad3163e31241e187f89b5f1f343e483bb0e322be26bfc5eb0b72142c662898f1312264c7218c6d23562ea44958833163e359c3118ee90c4935364868c610f1603bc54483071e0a35344cd8bdd15ce331437185a3166a3c348fd827d293d35366248cff07761c648018af912c5318654b85b9198a263c72192a114c22fee1ad8be78aee450a486c78b01de09e43f38ddd188a182c72880171e2e00643b28ea112191fe62f585b90a1633144c789931c8631b44958f5f25262fc48af8efd0ff22fea4efc1af153505ee0bd8a9692f716e45d98bdd12f64a4a4c6c591161e1ed4a3449458c7a43d2291c6370c6a18bc3bf83950b721ec44c789931c8631b4495929317e2345c8af90450c4602bc2558f90853f1f8c0eb41e18d82075c1ac87a50fae51cc2bb822b067a0cdc185811081df078455f829f0c5e2adc3168a8315262a8407785df0af62f9c304860b126a1d1c29189df15950a7e0f08a931542142c54180ef0af62f9c42786090c1624d4565829f0e8e18f4291c7012892516c941911f129910161ab9340853f07845498a4115422a0c4ec8a1101de15ec5f3850b109e2b2c2918ac528be29742ef90bb126a10143a38341068629c41eb804f045620bc19e833701fe1e1c4a6849d053e1b8410c82c704a9148e49a80258e7a1f946bf802481fb1af407e44699986298211fccc314ad078607785df0af608fc3bf878108d2282454789d1153a29fc2918393128a2b0ca368f37217626744cd8c6d115212d42a4836d06d6100485190e903c23e224a2c6090c163d8a291c469153a2a3c2ef8ac1127227443bf8cc5131e41644ef8e4318da15242688f6e88d3148c31787810bbe251463089f514f226f45438a7d08d22a0438d87c91f0e1ad4199898d28dd11a6234926e98c3148c30a862f0c5a177c6308f0b04d235347e78a9b15461adc6d5c70102f202ac36d4d4d8a46318413489450c5e35346f782691df243ec35b898c9a9b09a44a2862f0bbe37bc4ef939698c3148c3178c6108d21fa471e944c98c3251413486bd1bde43ec89f93e4928b29dc1348def2255148e30586090c5e18b42918dab128a1f8c6d78c6114fa35348e34daf9536353498a4c6198c21f8c3178f7719eb1f8c7074c618fc6318467a862f0c5a4ef46a6c7010e8e4eac3ee4cf5802e006c00c908111de00dc45a945e928b36ac291860b0c12177c4a28a791b6a2a124a2c94519e9277e3bf85b9198a277c82c898f005a390c6368c5f0a9133d63c0890d272e0abc67a86370c6a18bc3c090070b7235346dc905913da26d40e081c726e63e626d5c5230c1618246d7862f0f0236ac79487e71eef005c00d801920d2244a6d7c7e70c5a1cbc90e86fb28121f726d5cf29121b42045178dd08a47182c304862f0c5a29dc5468f170a462a4419985df201a36bc54a45239b56148a11fc0ef047e2a74547850b14fe177c7bb890d15853dde54e860b0c122a3c53f850b109e2b047b1c7e31c1e029a794c3d70a453c5e00b801b250125161ad8577066645743d245238fce1cf43ee423f81de148c4a2823f1e2e3ca41ad88c115022a146f78f769e533ca45424f1794ee177c5408523150a4e4c5278e550b463ca47858a871e2e3ddc35a898c9e2f18541ac8f63238e0f6c275882f0b3e004c78b83389ec706dc0da912f067212749a94f298c12182c3f18e0f238d31860eb8f851ec508fe077894527163184134823f1bdf15dc02786c11e5618640da81ab1d4908fe77c92850e3608fa630c9451bde0ccc9af835b22ba31826f7c0ef0a46182c304894527160bf42ef93970fc637bc79483912152294c0e48345198630740eb88b924d542a62858def0fc60bf40eb8f85276a0d1466190a91136228c635892b22be3bf4a2f4f859f0a47fa6f7c7e32772) (ReplayFast.packedGroup 6 0x67e24881c3153e2a745bc8aa50e362e940d7878b01de08a445d895f133a067c533834305d631fc3af86e3060e3c144b483bb19d61f424b4ced515e62c3c24a8f7b12d1067e5528229133a26fc2f7823b12be249c45d8a9f153a1c6c4fe8a2d177a071c2dd83a30c561fe4529834524aa067a5decaa50bde17c454f8a9d0e3640bc4fe8a2d138a364c3af875b0c3e1ba47cc87f90786294c1a283ee937f2a7c54e8d8d154925a660f896884532a7c54e8aa50e3627f451689c511ae21ec44f8d6d25b208a45338343040e0bac8ab90671732093420d94011602335440b87f500960c046b9422984761b048b789fd145a27146238a5283872e945bc878b01de352c0e1822914da0bac1038343158617ac85d8a39141227442858bbd1176249c8328d590e461c846bf8ddd0cb224cc49d893d18d62efc60a8881114a09346f7804b01be26fc04c8dde9bdf29b41a18a391412274440a881710522c040e083a1263d377637487511476371e0e086289aff18b46c04d59933a257c17585eb162a1f443af8d2507861ba47cc4bbd85d6081c1a1850b11ae390c43d889f18da455c47d824d0a92036406f804b102a205c5ca92b317770fd432d42d58fa20f8c3af4229958617ac3c580ef0ff229641148d3e8387352c3178ba50a162de40d7878b01de083416a8bbb038617ac38d90bb177a18564938efd0c292eee5f88bbb18b12ef646b887b18b22ef4510834322c12ef66b68c4b043a31b425a80f30c5e142c1068bbd188e2934183835b06752ef61a182eb1ab1070e317850b041a27845248a7506860bac6ac88bb124e257c5de85e90bda070c38f8ae11afe1b9c37487512036253e4a78b009aff0bac1a1862f0a162fe472c89331276186c30f8863177e0fc418a8d1683870bac1a18c7f0ebe1b8c30f83f107de0e441dd87c11d2a070c5874bbd86860bac6ac8927040e18bc285820d21762ef438f871d1afe2fe48ab92d90ea22c049fb86289aff24cc49e8c6b1102152433c8244977b42ec1a182eb1ab2257c103862f0a16083463f902f0ebe349c37484fd08762c0466a8817177a21e44808941138609348228ae101ee012a5dec8c91b2a2ef26acc2070c5e142c10688d71c8621ec44f915711f64ca412680df25810b563178ba50a16352c1068b790f1603bc6bf88bb124e257c3fc82d50bd61c6c85d8efd0c2a2e4c6d689b485ab08ec317850b041a27845248a6101be0d140e482d50bd217b46ac871f15c220a440a804d024a212c6dacc1917664ca26acc5e903920d14317850b041a40bc0cf86e91ab216ec1d192569ab317b42f481c9068a037c66a8b011052205c171804d0ebe049430d8d591095067e1a287590eb6186c171819e85ab298428594030453168c6d680f3060e0d6468d8f0506720b541148045079e41426d6ccfd22f241126bfc23b0c5e142c106878b01de235c6368c590ff235fc25a871b01e635b495c821d1a370c1c68d4d7f9492311c5304d4b974a2de40d784910f1603bc6a58a6f270642ec5648abd1afe267491983bb060e3b545798f05161e1c1c24a8f7b183e008a6bfc207068618bc51e8a0d13aa142c46b8e4310f6227c636865b1ebe23ec25a841b01b2037c07992b314b6205c1ad830700960cec10e82489a9712445bc8ba5270642ec6a588bb124e26742488b7927062af45648d67141a27540d7878b01de35fc3e887250ff2296c0e48ef1220a0e8468a4d7f8d820eec18383590f4a3b545798339066e15dc587849528d604446a6c22b20a1352e11d8a3d141a275462386c122de296a5d2c49116f206bc3c580ef15122a3c4e08a2913f22a3454b8a910bd61c6c5d28a6519560d0c1758c7f0dd2347c45d895f133a1d7c58a8d671f32071c9a74d1f8e3631fc37486e705d60d0c31788d710f635b432d89c318aa505c83383f5083e232c46888290fea01841e2830107464bea63fce5717f12e96548871b0bd61b045d2899d109a35b4625821d060e0d643d28337067615dc1e680f314a24c441a28c61839201240914ba58fa20eec18383591daa2bcc7828339105e2c3c24a8c1f00852de60d7878b01de1f8c0f0cb7903c1067e0e480df174a18944258cfd024a067c9894c479c86213444f880897f70b8c3ad420d807e00ec01e8baa83c33ebc3dd41af892207840d78aa315822a544ee8a15148a4fd455c8ac7159e4e24285862f2176349c21d820c83c312443c580ef03c2202c3d98dd1179f0f5433441e189221e2c07781e110160c6618c866921fa1ece5fd830f02b648da334c159273e273a18cc3d327620f5400d941c83c312440f0878b01de0c6471b8abd074a1b943d9898f1c863aa42bb835b0f4a1b0463f43198cd21b9418c898f1651273e049860b04663c1a18cc6e511ae2fe472192a10632299c52987f98aee1b045e743198b7231b472188d70a1614a49a48b1f22be0c62334ca9f272a36b41d28669131e1ecc371880b0ff2273c84c874704f62fec0ad93e8939f024c305815920064e7c0118233893a08ca3fcc3d307aa4262334ca3d141a275446b8e4310f631b46b6929325423d7c9a48b1f0836296c1ad8577060e0f4419c87a501e61b0482289cf14de17b41a189c683c31e2c0778a8d15220e94405866903c2263c91385a31a962fec78b860b02b218043fc4bfb8e8e09ec68f8649121b127437041e1951e)) (q (ReplayFast.packedGroup 6 0x191c322896312aa1ea4496412b8c7611342b5840b0abe1e9409580509b9337243e44f7789de13cc3484f65953e4e542a44eed84ea1bfc36d407180e23bb2138c27107193d8e6a8806716b21a4a6e2c8671b893c8602280470d293c3600d8019160d3c2e998827e9e13521402c45958b9a4b8c58785cf15e209d42ca4b4b8f1250c45a587090f813c1e1ac8ef29aa31a546a886909df31a4c27886949def18ec6c04ec187aa0f4c6ee4e7b983e3adc73d4c1f86b2307a754ce6f14bd3a9e5608ab9158e31fc5394e3f8c5e38fa632c30f18c931ee3e68c7b0f5d3a6617a829905460e1a10cc2a9043139ee18383591a36019c19c49df93be2a72737ca5914b624fc52b4e57a4fa0faa337c66f055219aa119c19f02b2400c9cf808c833f024c04a823280b3067c078860500b215aca12855d0892111476087e30fce3a9c72b8eb707a63a448018d51160e0c349bd8e6f0ad615546ea8d4100a21e648254e57812a2f3a6e5c3d10fbd35fe4e68a05146a2c0a583c0470086158a456d06d28660daa2aac10706b6395c7f142d987b651ca15ac2f3045609720d2c1a5158103c60cf82b500b2181c30180f1115a0b649d08555271a09a43d48a4e85b3181c30186bd06b20b643d248ad8fd21bec90e87bd161e164414e8f330dbe0f6c0328eb72559219ea41838c856b0ad4183819f0ad612fc782859727822c1c61642cd8efa1dcc16682f48f5316e4a1c44bf861a441a168c47f08fa12fc284412790ce082a078c127033e03c43f68d7f0ad64e8416888ad1faa372a168c56b020e0d6c168855f08ce1ea26bfc0f10fda39ec0cf490d878a3e622aac56b020e0d6c63c8e5f05a3041c1ad916727350ad60cf81c38ad63752078c19f024e15ac6ea93d31d32067c2b58dd5024e0164301890d0c0e30b416890fb28f215540e18ef70f323be437180ed0f76430c2e78b0f0b2203c4a2282b51d35070e093819f0ad6375402c8603121a181c61682d128f243ec0e185559eca29da0e1c19f0ad61e7c09380590c0e30b46ea82d10c062434a3c8e99068243ec02885df1dee1c6c77c82690dc6293c0e48555003e369c21a8c53128e35b449581c31afe18922aacea90aaa1e2274cc19f0ad6375409380590c0624343038c2d05a243ec2ef91670f4a1e8c754878906123a6c24e90370dc63a645438ac3146e29d274cd4791d323bdc77cc71b04d231fc53142d18ad6041c1ad855f05a2459c22282310089243631e87010f12447c2aad0370612127474d42d98aaa4d74168c33b067a1e1c184830b07b60b4416c890d011d3a6674c8a8e9def51b452c8f9514fd3a6638d862f0f92267446b8d6d014a19ec21a89870abe50f419892029d0f061c0784e8386b23a1a73dc3591d31394e4e88a091472202452c440b88fa102c6d34dd586b23a0a616c6030c0e50a260fc307079a394a5c8c35d0d8231e2265c7c109964b8a583c15b183e04341e680cd0712061407844e5985a33f2093c755033e13943d581270c92192ca158f0902b62fac1e683cf05911496153821a824f13943aa87ab033e049c6ea8b912855049e3d5849d024e1494300859f1e42054c13d86e105b22c1c6abc2ab077113963aa819f1cf6139455c8ac1158e29cc9fa8c7f0dc63bdc324864b1aad3bde183819f024e355c13e93a9135e1b6c10d849b0e9a0a9c9204d578ad650ac2cb9201079a3c2260fc30720e2041c1ad8fe30c06199493444e59b0207843c38ea902b6307c5f5838d1aae1392754c64b0c921e1c74d804500861e6c19d4e7b9cf6067a60fc7b725c6125460f4e7b860e36041ac8f050c963944509815b021a0f3c5f58e5780ce0cea728c043008a0cea2cac595276d392e8b58ccc9b4329d46d08a609c7b07bc3c44c75a2322b1a58ec50b16392d4e33489cf939e3772334c7b300324ec4334417b82f62a3a596cb2d00e91c5e38b928916a5049e24e8c752786049ca0a8e6e8e1b1c3473d4e378ce203b43364e2f8666294a2cac595071537be17f8f908ebb168c1f483ef072218843ae87c09bbf182430587b31bbb019475b8e4a9b6317ac2dc850b198a34fc4c789931c8631b44958b1f22be12d46fd8efd1bd9363e6708ace9b1b0e947ec4d7f8dc6249c45d85a30c4235663e083910d1935361ac8ef69a970c1c19b4bbd999e2fbc07a8bbc99d710ec9e34815902a33540258203049933a60268db108412ef62db8f90974b1abc4a24b798c1626fe1ea87de89230f14674419f833e1e2c3aa80ee835f1bac27f85bd1cf9067e2488b79035e1eac3c580ef174a067c55d8ab3139a281451a8a9b270e4fcc55a90bb137e29ac1758bbd12be26740e1875b162a359c3e886e31f320eec140830715e62c3c78284951ef6307c4894bbd85d60d0c85d850b113e31b46b690670f92267c4d089a31c3a24ac408875f0eb6419486d8e1f1ad228ac1e183011dd126fe4df899d0fa20eec18383591daa2bcc4178f0506720cdc5878495122651ac6a649bf953642ec2858a35140a27345598c6d096a152436080f3087a0c1c1ac87a5067215dc1dd8a570fa20d140e48d3f17fa268c2db8d9310220fba4b4c5eb0c5e142c693843b087a235c7218c6d1ada4b648ab9329269212d4a3d906710422b8416ac0f90ff507160e286248453249c4af875f05c6070c2f885ef15c2363c6c941c3933a257c49382d50c51) (ReplayFast.packedGroup 6 0x1f040b182dd072204440ae827f1642295a13fc78d130230544958efd130620444bc8c1d18322d0c32d829321720bf418f8b2104fd0aa614986e70e3a3354410888310522064863804d0246438c0c7836884ff296c07186e71f2505765908a4e82232c8452c40c58c862c940628ec708b211b43484045822202a40f6842f008a09fc21184152212519a088c1ed08463c3c02285c90b3607b42158423015205740378153210a2de42b281111259057603a917902b909fe21190a91d3e190c39f8aef21563d8c22d827e808b011415443198c16182432580190e8e26aa154c0a903da1054217842313e62d4c18c8bcd01db4424047404583da108c4f986090c0a15cc022905922120102022c1ed0856421403a80a9085e108c4f980ed08e21b0c15482a522120d5c02282548633182c30487b30cd20c6449a80a71ba2008c3728b4296a702a430281ed084634dc5a98f03125b44244858045129a24b40b2833f07260eec6c54b538b92108c4f9860b0c1218142b9908515e21eec07687d320b2512402049f38c161824321873f04fe43944f9845b196d119655c8c53158107b677081ed08ca2d4c68381578e8a005c0ab85a10da2447a5a9c1ed08ca42a49628b53019619bc23281ed16a63a3c05490a91a0e17242d18bd51dc21c646988435130e3c3e884808c9a633c3c3c68ab715962afc662862f1a613c3e4bc897f17ba2cfc8f9867b0c5e331455c4ee1815211942e481ed0fed2f5685e80191ba2006ca0990fc96a707b42328d070b922f545a94e8f812a126c7934d078b9202a43ecc7470fed119674781ed9bbe07b42c88465258a172c31e91351eae40c43a393ae88cb07b43ec80a908ca377c8288bcd8c16182449a8dd1238e420484c834d241d1f662e385730a7e039c92087471356192c3ec41ed9bbe11943058609015214e42b981ed126a37448e390811dc20bf491341ed9bbe1504a11849d03da18f43c480c524011c5e560920f14fd07b63a3860503da377c2a094231e1e3a5c24e85390ae602a4232860b0c12486c38b80c50182280e1eb93468e2f14e42b985411f6e341c38b808e83db190c39f90e51bbe07b238bc06f0e2e51220f6c73f0c8614e42a08b252846031424e808f03da280a232c60b0c12181405485c9229a45142b98d37284612742328bcd0c7a47740c28372979b3c3c74b921b22123fdc3c486d10d961f043dd818520720ecc3eb8bcd002d3fde062816488cb2c94321873f018a0594044827f08ca32da69bcd3703c13a3e7478ff6a483182c3048e7f003242fa913c34d26c544fe89f8a7e837f06fc7cc4cb7a44e32da787c40d1e1d48c625784a90c4547ce8f98ac08827111c209521b8d86486a913c6450c8e023a12bc6ad04ad480e4cc8a70979f2f3c85e5201a22e023a8f9cabd15d22aca8eac6010b32166c24a814d197a510a337c63d0cdd2f563a2849b16ba2f528e0ccf7119145e62e48709291145be31a93aca2d70984a295167867e0874628515d8dba0a643bb50518fe2383a395c72b238d34de3e987d70b92182c3d99051097e39fc0b2878915e638d438386dd1a6e167a8a1c3d1060e2cac8de873d0e7605646ee4b438f1a2d0c758513f87362b02895c3d7080944668918a84a20f2ae45218a72a1531cfc3ed80a9215143ee9d98ab8a1eb1f94a2b50e58c12182c04450c390a2344a854c5c90fe102a605486a9134e190c39f91f31649424e0e48db88cbb197453e50719332299a32ecf470cb908b611686969f2f071c1f54ddb8392295a4e7c7e71f2d0c9e39a8b5682770c249b840a981521814884859681530c9c3f387e30ae24bdc05489cf02760d041ad879925f2376c82c8aef24fe126c2d183bb285e38c430485a1027a41c2718ca73157238c4542507f840e0e4c17e92faa0e30e943d88989132a229c408939d07d607245275059a3820b426edc13b25f20c9c3cc835b0fce02a497b9109042e15c49a1905908fa007c787413b864e1f8c3f380a925ee44244e785710f4a41c4304860b0fae1f4c0c094730276424c21180ed011e1b8c88f862d0d9651d42d1942f20fe03b437183a51bb6263c4ca88d7102202944f5c9eb14ae25d453550938a7e4d0c18580c1067104ee3ec842308e2023c073813a8fb314e429f85c71356039c32490be815315c44be86b5085e4be405487d8a0ff2b045398ab9146e2a12838c0cb165636046a081ef24e541665bc83270fc6273c1da87e70a7e4d0c7db911f0b421b4436586d70fc20ab41eb82f8939f0f443d984bf24fe273a821c3431499405e304860b0fae51cc115833d066e0c2c7814e7f8c12182c00d4d1399ee33525eac6090e8a126c5ea85a10c92511a617c017003601020c0c1cb03024b0a5d8c63d230d0ac60ea80b105612de68db92c51a250bbe13782ef05b51f662b89137085e461c2e382510a1211da193d00d1c1e0c9c5bc83d124fe3772193ce0f1eea4bcc80b83270fbe1f7493f860b0e32374400b8fa9003600640118e7f1f7a4262193ce0f07b21f643ed80cb0e8a1e8400b832717623c9a3ecc3d9077618243ec91c71ba2005c7d4801b25d642048918023069e0bf445c89ff185e18f487e5037a1ca29fa806c5712795401e3a191d4a0071d048214fd5845e0d646d18e729f9f1d0c3704faf8c863c827c4c065008e22727c2c3d322813dee9dd8a908817))) (q (q (ReplayFast.packedGroup 6 0x302c387879080d300442ef86050f6603bc3a782af0c16270451489f915122a3c54a8a770f1a01a44bc8981087a2f7460e892b198a283c2d185bd0dc6198c8fd8963015a0e5417e83471cda2dac149811080d300443d98a950c0a2a241eb860b0bbe1e344bc897f12ee1cac5ee8b3f18d61b8c662854923f6168c3bf866313f601a2012c0250022181432e81f900d618f43258649011e0f5c2ef87b301de1e344c0892b1dfa260c4088c1512ee31ac4bf8b3f12f2307460c80ad055e0fec01f8591153a271453c8a9f153640d417e834719b6322407645918022181432e81f900d618f43258649011e1ecc077878d12fe2cfc4bb8c6b130230543c383d707f6177c4958efd17da25e45d980ad208a03cc19c8a03067e0d0410e90350fb2142c01f8a8114fe29f4531843b1ebe0bac4d8824487f71e1c31686050bbe3e7c54e8681043a0cfc07980ff19fa294a035c1f90cba01ac00885df0f661814077878d130224ac77e8983102225fc59f8979183a30641578591007e1f6454e89c507f62a7a3ecc435007e0f5c3c6898112563bf44c1881112ee31ac157904501e608ac3ec843d125a0d1c1c982fd191248846f6492d8a161e344bb8c6b015a43040478381082a261a3ecc78d12ee31ac82280f312f22ecc5f8803f130620444bf8e1d055e2af41a3839305fa517c6448e6d14b243042028ded14da13f426e8f688b231e344c0892b1dfa260c408897718d625fc59f8979183a30647b28f9f153a27144fe83fba06a0d1c1c982fd19b6322473681f701b203b454d870123ea05e2076c62f07f501ae00886050cba07e4707898d0bbe1ecc077878d130224ac77e897718d625e45d98c19272626f44fa8a8114fe29e42c8854b206a10ec079822b0fb229f431792d91ebe03b466a80b900d51f663808663223e242a3ebd0c11bd907e63d98605002219740778a9103f22a3a034c54f00d21a020fcc0110bbe0abc3028a890f6629dc3c6897912ee260c3eb8c1d18d6204451489c1068e0e4c17e8cdb063e32240fb90c1149608040fc8a8d14ca1ae40bc47d7930620444bb8c6b12fe2cfc4bc8a89145227042ef914f0a921c743bf8fa10d011cae4bc866917ba2a545078a768cbb004432e8a930c0a2a8428587b315061d1c2ef82372106417c21a8ab70e5629c458d89988e57190c35690068cbb1e3439586430c0a1d1c3d987d714f208dc349905f15361ab432e47d792ee31ac32187470bbe3e7c21a91008edb298c7a391d68e57190c3a38fe100221d1c3d9823720be1ab4118470f9aaa0d4452c81ed14d91b5e64f929c8cd325e44bb8bdd18d63e7c94e465d95423e8c533459195064e4c53c831990561522118ca9314ee2a347d18a64845b406c58084ab0c4503b628588c881831c3c73640a98d5a08b2008c0110e5e03045ce80a9002208c4076831921ea1cbc96285cb197a197480585a30b2242f232ec505093645722c8cc9f1bd10ed6321809a86332bbc07680c100221cbc8ea90f51ba202a485e859b027a329c4bc88a90632471c6a4939c863303040089143254903b60608c910021030600880ed0182055e96285911e6503b618c8423085e1054054801121ea182c30486050bbe08c439789352592005c6e88019262a029c87e8765116a00dc4778ca70c5e2d0c1ee897918161bbc378820121862322060ce0f0c16004418c84230cd2073487a8ddf076a197406086d701d9030605480110c160c642118669194a1cbc65e807523f63c94a2d808f0a7a1e1c06081568cd34b548429495011d1976652876d05e247ec03a808f210a073436b43198c161824054801104621cbc87a8ddf0cba172c9628319226a164465e900f1e661b7449a80651ba230bc055829904b224c232ecddf0152182c30486691c1e377c054860b0c121974334c72b126919763eb801121ea377c1da860b194a1cbc32e8669197a01d48fd826f28b60ab431e8d33042d1b5e0a890e68cd3377c2a0942301d21274076465d8eda0bc48fd866300ea38ec047446d809e389a120c97913062f744088241198a4462177c22f25950b6e2b991948553013c12c42318d4a0b7a0abc3d702ad08ae1eb823106120cfa0f6c357009e0ad20abca031c8104460b988051a2a34b2022d161144100460888011008a02a40f681570fed07b6054811100221f62088c011008a00742e4937d1dd603163a38cf880231824022860b002e02a482880a90c0a07b402286090c16005c3a380c5085e172496a87b30bbe10ac20a830b223e04444ec8a1114822b145418ab7157e2a8452e8345072607240088a711a8e2ebc4cc401187ae1d1c5018011045603cc2cf82ef0dae01d416d816305ba0fc445d88bf11ae31b48ed892b25b2152c10091051a250446022911f0c5a1824305801707ae0c2c054860503da1d1c062842f0b924b543d982af0bbe007421184150f1a25e44bf89831832307459f881102220d1c1af91550672087407980130b3e1b2c3e08391206e515433e846d08e2196c154820719be2932238c9eb15690aa63c68981182a0d1c85c892b1dfa25e44548c191686196c10382fd149a0aa4537446d9502197413fc75302b904460f6842f008a182430580170e8e031430285c925aa1e344c18811223e18b470783d706161ecc2ef80ad0856105428f8011202e08ac2cf834105de1b5c365807505b6) (ReplayFast.packedGroup 6 0x126c5f58aef1d1e054421985dd1e3e469a115c22b073a0694012832b21790e7614380c1073e126c1ce439f850e08ac06081a5004a42f4087808907b22e7c2ae80cb1d221f7c1cf842d0c7a1164335442d87b23a4438c810f173e10d455f8a8300222a4c55b862f085a111452e935313760ce410e83410726037c17e8b690cfd1216454906c87074c6c4dd42878456069401282870706131c5e74383850e08ac06081a500222f3c3a2849b17d649fc4058b5d02a6056c1c1849712990a1e11581a5004a1652115c54d004a0304115922d1d221214143454d890a08ac01283d116561f7c39d87f0898f1d146f587f6892f32f457e448584560304012849b0e560e762249090845703040d2802506f208ac195c3d901d908ae01280c1034a0de41ec8025034a0304195822b01960de474887df073e0e7431e866b0f1210949a9439d81823a4438c8025045606941bc8011021e2e7c21a878d12f225fc4c08bb3183a2cfc60a839d088a10b49a98339067e0d7c10e823b0d06394c559442d820a413a1cfc6c721390e765478c53151908ae012822a86f3005c786432ba8621c2413a83af098e2bf41958e95160d0cae1ea93b100362c1a060c0110f660304077873f0c860cac24d908b0dc2155c225869886571ecc0128011018203bc115c1a5011103063d98025018208ac3a2927f050f1f6c14387f085530d1c38b428789361d140088e8f15de16842198151197a469a12fc0cf1d5d08c61ce85c3073d08ae01281a5002203043d980ed20de4bac1ec901e81db1f8492487de818303b4060863d0e023b92060c0250f6603b43a287e10ee2004419580cb0462030453c8a9f15362a7431784968183004416f8025099a1dc412f878d12f22ecc5f88983102225dc635897f167e307460c8981004a1d143f083bb099a1dc42bd822b050e28f455a83930c5e0d1c17e8e0b0182336a143c4cd0e8a1f841dd878d12f22ecc4c1881117e222a460e857b068e0bf4705839319b63224a08924f179239b417180d9195a2b840ea8c01028e0da2115cbf10a1628e455e822b1565097e3c6897917662fc4285897718d625fc59f8c1905be289453f8a8114fa3d7c1a392d91c1633549258d9506023e743fa871f19d508c653b878d130620441dd8231050e0aa4a0881f706ae0b74027825e865703b43a2802509361f6c32190fe8553448c52840ed804a1ecc0d280ed14f20224065878d12f230741548fed02f10aa60768025034a022454e87b3019629e454d862f00222a243b88497153d03b601287b3034a03b400880890c7a032c0bc81f7050e1c04335842d082a2b7c6804287a5d229da076c7b30c161c6401281a501121dc43c6897912fe25dc4c18bb31c3a31ac40882a90a160b7c5f880ed077618241ec911b238e029c87e832b04573d7c1a38c891c16364ca0840ed804a1dc40d280890f1a25e45d982a917e20b7c60e87b30c161c6406587df050e0de422a80ed04563cfa076c1a5004a004400b8019185e03b479343798f1a25dc635832b12fe2cfc675850b130224ac4bc8c1d1766180400d84850b462c3c0c684351a2e3304140854d0cf61a0c057862f091a29f43f98cda850f00943ef81a5011229fc0538ab3050e0de4115c64b0da208ac9be92d7161d0de63b88abd0d1e29fc51c9037105e517c1ab8a58850f28e430085a31a460a1c66d42a9802200943b881a501121e344c18811130230544bf8b3f1c3a25e44548c1d0f66182c38c80cb15223c5c5478a8d07b24ae473b902f043a19ec21a82a926a60cfc19b80f302060d042bc8a5118c2369a154c7df00221dc45488a7714522704300849d0c920de42d18b0f0f6a168436f833d067e0a0409e8261015625ac1a082fb04620aa41c98a5106d221d466f91a31aa5182e01281a50112032c3b880110fc241bc97583d908aa005c793860b185e03b2044ce9f0e7e190c1ec8088890b180424289868c1718f46d545958e5642f40cf83d50b2a182a3d9c1a5004a1ecc1e8927f046637723d9c1a5004a1eca395c7450e561f6a2cac159273e165404686d318c91ece1e8830724fe3b545798ddd161e12540ac859c8b2b16545a5472b89362bb4a1887b50e1f09d436e46d7828e0dc2334d21f1ff919761d083e8865710f419544aba2362fc43ad87590956364a305c3d50fc118261ec92eb268a4efa302c11d045e164499e8b5e8b2308bc99643fb807e00ec94389fc865717a47cf42df807e00ec8f589fc845b0e5482e422b8d9642720fcc63d1929069601280c481db3a5c98b40258022182430580251cfe019400b8019008e03b444e805881db0094304860b01da029c49a80191cfe005c47788b5006e181498a80111e2e177c6ee91c705fa42ec6538347072625e44bb898113062e2c9108bb3183a31ac4958811063e41147cf80d9087a37b407d83bd1082493c11640ed804a03b2088c065113903b673f860b0c1201ae00b80191f110096012801100b2190c3a382370d521a4a034c03b1bd9009600886050cba00943d980ef0dae0044302865d0f6603bc3c680110bbe181415787b30cba03bc012905105be01a403580ed12ee26044c1866918d624ac408803f086a10f482280f304563bf449682af068e0cac6448dec81db1e34a378d53144a27d44bc8977130219a45d98c6b125610f468b90451bf61f5a035c1a5131e)) (q (ReplayFast.packedGroup 6 0xcf60de93231bba02941dd81bd264642f475b801b0032019400b890b067a0cfc1ab87650726265a3cdc1bd2646006400d80170f362c1e6ee890a8f3706f4991801b0032005c3b280a5217a1e6c4aa83bb1d6e01941c9833d067e0d5c4cbc16526d11e6e0de932300223d3428983bb0476029485e801b0032005c01b8eb700ca1e344bc8bdd183a1e6c4858395141e0cf41a0835712a61d9484082931192465c03589078fe6029a3cdc1bd1bba4c8a2a2c34702dd12161dd83c1132e242a0dec0a5217a1e344bb8ba90f8a12140de897717521f1c59744859d6e0194a3091f10f9906f62428545133a302c0de45458f8a3adc032946123e21f42242c01b0032005c2ef85eb160d102e2d2850d17710b6631d8694837b02943c690bc834705040de83bf0bee03dc24281a2818304a42fa8fc4814b0294060806b014d030616c80190036005c02380410182102c16840c18182102e05280111e9a006400d80170ae2258c2d285772102102c98a82c98bc2144c72a40c18036006400b86b5122618bc3608fa901820294008840b0bba0b6401182c912aa1f8c65a87df0f460eec1a085450f3632cc2e98c5b1cce3b5c8fc839105d60fa448588b905fa3fea3cdc019002e006c16c80230f761efc3718391161115160238041217e11e43838c3e8593006c00c80171226008c0238041140e426473e8e8b255d030605280111e9a102c2ee8019002e006c16c8023008e010438c8d751ba2281c16482d10d6a1b0448990991f5218bc75192af1322105470e80c108f10b2605280110036006400b8a0708164c547a685e10a2615dc2b890811caa258a052c019002e006c16c802326460b24053871b002e006400d82c9014a029a164c6a91f5d02962059315264617ac33a87c9133a235c0528d6d0a890296205931505b2006400d8017008e01043bf850b0a26258c483857105a21ad448982c9014a45322a2c40b262a33ac33a85eb0032005c00d82d9004623bc45a80371d6e01943e4899d1336267c46b8e4318da38742a585450f36244c8178d9525b23dfc464890b05f602e468d833b0fea3ea41a0835b19aa081c38b80db21011e6e16c80190036005c02380410d6a0ccc16890810ae2258c02c91c51e991516205931505b2006400d8017008e010445a80370c5e18dc87e86b505a215dc2b89081177a258a035c01b00d5102e2b5801927990b6600b80190036102c64785dd188a2d7484081c9002e006400d840b191e4c5475b8065068a4c8c16c83590f3617ac2a2895502ca0cfc1dd83db1892478c66989a08f370b641ac932316ba42040e48eb700ca0d1400d8019002e1fa43cd8dd11d364c542a2c81d12160c1c19f83bb18923efc634440b96ba420400d8019002e258c20587e90f523742205c40b1aba4c52205c0190036005c4b1854526462d748408eb700ca011c5b486a31e161e1c205833f0bd60f6c69f85a323c52da699180190036005c4b180591e9a17d469f80591e9a006400d801712c6168c2d7921d12a915165ae9081068a006c00c801700221f9c8b187651e9a242c523839312aa357c98a854517692d761ad8ea105b3006c00c80171ca20c1c16c4b538e16340a5a5c06f04ea496a597c01b0032005c3e68c490bbe2c1e583931496431e8c5fb87a496372a5c2dc8ace95e715640da8d5095df179472a4aeda3961f22107c11d08a208bc350863b1df216448ac8f21061239c4107936495bf2cbc3c646d1802a062432484c50812319c03a464f9462004452440b397ba2ecc28692530f5a149c14a81710962335403088d112a202cc18a86d1119102ce00580b30c9d24768d9891c947f01bc2ed4a398bca3e0a505cacf0bca2aba4fdcd91120127ce7918ace93d73bd455149e78bd631245be8f9e93bf396c00885c393be170c54449df8b8636224dbccfb14a526ae4f38124931b2b3c9fa87c888b7484422d8d9c930f46f4723838892d7159c6ea494d950229f462a8a7e84e30c3413849359d8e172488749318dce4aaa496c22f16f5202e0fb83248fb3081c37291b28faf227c7218a9719860bf45438f09238a2ac20e2c5ab03891ece9058a928e573af455785a515291c5e60e88c91b2a0c9418086f38fea0e8c66a46d1972a1bca347c6ab0f41186632186ab1fa9184e2d293588c1706d42ee4609900e236428590450a9237b400584408bbb184c0088618899313242eb40d78022035a2bcc5c30af214a22e1c50d0a162a622cac78d159513962f084e48af33af42d28aae8a9b277c55244e592f225dc4c08bb318d624ac69180350c4610544db44c7885e285a24bc50d156110b621680f3150e0e4c17e8a6100b22a5c2348c1d117233bc1a281c91592411c1f883bb05d60cf41178a74885b2a1c1c98a61068a072417e934b150e0bf41c9842d1fa62a5a216ca6109ca11a21cfc78719ad0e761d282eb24760fa2195c01114f504ce0998a82864f1f4c3ea81b88193156c2af860d0c1e03240218eb70e8e28fa143c5c90bca29ea115d0d92505069637f8a0b0ee905460a390dc818313dc72c4089a936082a012c3d70fbd00460088025034a030402c873f02a23eb40448011089601620a8c0c1004a004402c832702a2069411541e983d229da115c6430112126c7718f1f2005054600880c100b2009439f8d74818300940608287073a08ac008927f0e8a) (q (ReplayFast.packedGroup 6 0x11343f687d3260e1582386c6b10e191bce2a380990de60c920dfc625037e188a264c7bf09921ef2179cdff1c1e2d2400b42a785e60a9a67cc7e320d1300e2b586b51af2113460184e705a133be90a858899a71eec7e487bc9997190410a4795a7de1e5265bc1a7067d118e27985dc861f18f437c8fba854f18f43808b830f76062403a82a721410bce38387bb169a131403542b5861e023212bc4ef036a005a10cc22f0d4e39cc98081b31b464c74323822f0d4e1a5c966801705e60ad412b846304321dda654c357267132862b88bb0992b3afc27686da99231cc43998016991f02641908547064a0c041d191de991b208470b91de8e2f0d0c103862f183230745fc865b01320c84258841b0f061c5a637c6ad1c71319e38e92b50eb11066673841916013196289850d15463ffc54a4c618db613b436f4c3f879a490a5dcc5a5156110b661f83590a3e2ee402c8f091c5210b25dcc51f1d0a277c79a8bb8987f4bdc54b4bb98a3e30fc02c87f91771316e2bb804f0d824e6c752801f1c9e025422a82d097732ac42d2851f177130fe28f8e29280616945588f0908592bae575930097ab18bc20d841d005a35b42868c4b0e36315443294550f9207744cd88c72306161405e84d71eb517561dd8f068037070c78485d503ae1edc3f187e90b463cd42e187f928062f54545801b14a12f5679a8bbd179e0d8461f899d1c86333c5ea8a5a987f3ecc94683bb1caa296c1ac8ef30e36296200dc1c90c4a0c1c00d4c2f8e363eca5fbc4bb09d12f5685d899d133626847218c6d118e24ac6918b1f205a460c2c2906511c337ec3118145099e23825e7ce5514a52f362868e549793037c0e48ca10a5d1ee660c8bb30f712ef672a8a5497732ac42869402976b183c00b4baf8b960162074c0e901190cf619e8ae0966b180459a808c931b26345604b9f84fa52325cec727078e1f2a5bdc5a916f345c47514b698c6a3fd25aec447084611da1c2c38515952bce2af8af30ab51b1e7bb8d50897b190c25e84e90d8d2cbe55d85e5154d23fe3a08743002d024699a86990122019a477c44d0ac502460db88fe811f144c477408d811a024404780168d8f1b1c3484b11829a167a584c22f0d4e2552583ca930b5e2ab239cc7390e6e005a4cbc5f5155d258e2258f1492ab190c8c5495380222a62489cacb1b922b32485caab153e296c56385e1039216a46dc4907a51a2df409448ef8bea31bc94648b5840200242a3831d02e24342177c3d707b20bbc00b47fd918626223b2c04f1466041c6b081ab1c9d083e2c8820f045e04745ac81b3067611449a94485a58a332a1bcc7c905861f3219ec88519ce050c86e42d98d72305a152c63d0e021eec33584c5191909661ec801682230e4c18e8111252a32aa11fd15314d1044611f8a8c814f1ff4294406585d60d3c12240478ace11343548da500833cac16840379752230c84f401b924a248c4638ba9213d00663728ea2802f06f499180190036005c02380370222029a01bc01b0032005c75b806500824c8c242803684ab48c42934037814a42f401b8fa906a20104991879512ee2ea459741658f020bfc18087fb091a3814393867c80833adc0088f4d014a42f400d8019002e09543c989790082144c98a850d12c6011c5b840418036006400b8041122618bc3b288c880833774020406b8e0218f48204041814a42f400c801b002e01044b180111e9a14342d28e15082a006400d80170082258c05290bd0f1a25e4035895500223d3460e850d12a61d940fb88c90c5a3f42035c0190036005c020896300223d342d78164808301040358dd082cb029434390bc80d7029485e878d12f22f74008801b0032005c94c40418036005c00c816517e900de00c801b002e011c032804121fa0964053833d04aa06f4991801b0032005c3b280a5217a1e444c1881112f2307492788a900223d3411d803700d6144c6ee890b12a60e4c83688c9063e02c43f9406b8032006c00b806b12c6011c75b8b712629096635082d884ab02941a390bc80830cf40de932300223d3405290bd0036006400b80411ba21e344c1881112f230745ee88ef116a00dc1a38765249e1a1c1d28ae722fa16cc18e91911042080479d88c88083029485e864d0032006c00b804100ca09643c689831022265c48387c104320a9412a8379067a06f4991801b0032005c8918b06854b0a9417b49078036006400b80a5217a09643c689831022193419e804100ca0e4495e8e9d120e09524cbc0190036005c03589631cce029485e878d130620444bc88a9183a0cf44cb8b090f6a2c44813890a962306f4991801b0032005c008806b12c6174424f85d302be47e47334b09932e006c00c801700d6258c503c5d31dad265e00d8019002e029485e806b12c6399c3c6898310220cf402080650722524c483cef106f30d5c84042598032006c00b806b12c606f4991864d008201943f28b11257a0de473382a30d7e09621bcc1bd26461f9490e406b837a4c8c0088f4d0a1a029485e833d0476006c00c8017006e377448583470eca0e4c3c8897913063074464881112a60c7c927806b01b2241a19ec1bd264600447a680a5217a006c00c8017067a37443c6897917ba0de44b1879b8b5e33121bcc0a5217a0cf46e881bd26461e6c98a80110032006c00b80471d6e32a45038d0f06f1) (ReplayFast.packedGroup 6 0x3cdc9ed452f8fda3ef2278c3c51b25121607f8a5a884f34c454742b3a6b22a22107c63d0d6a445c7f48425223e02320cac1c914bd061e35a8ca0827736fc56040cd959e4fd46214023819a1c1431e8023030e03be88f91090119008e38080cd01de06540118acb15062a4ca1f8a5c8047004438080cd041e4e8431e86e30e0203340ca80230d3a083c159946f14ee293c3d680df131e390c09d852e856700441078268827704ec7f5420f8df21c040088c6f0045065607780230e021be406681950022083c3f6904c841f00449ec419581de008c38086f90e061c148e1823b0cea18f40ca804f06ae021c8039310837b401c5c841958e02004437c87ed1b4d03be00887010046033438287030c7a03bc5678a952742470c08e8c4d200e13c40de93eb023a10d41178357041e2a8c4f383bb195103c63a082d081df1c0437180cd193e4cda011c0110e021be406687051eae1b8c01180ef0dc603c45478ac1127244fc56f40f181e21b8c60640f1959e1e344bb8ba909a903be96280ef01e20acc3c58011159e4c9c9ee40f1802206545438a7f0e360acc5278caf1aaa46ec60d89790c36374a077cac7032a2a02011c0110df20334382863d01de2b140788187222e447c01140ef80221c0406687051eae03bc213805915262b2c5668abf0e3616e41c24427a58a0aca077c42700221c0406687050dc601640778a9315962b345418abf27b2297438d85b901be0e6c6e48cf10266177c1dd834124ee110e509882f0119109e38280cd258a004438091370dc62b2c5668a83157e1c6c7f9421f9b7e2b3a0c3c49d08521212066c0cd030e3c22066c011084e3d5c38186e3019a061c2218acd15262ca44c48ba9060e177c0a987cd07761b3c10f81892279110e0c380cd00221c0421385df0dc6110c1d28c7b16362b7a221cf5702a60eec2218391164d110e06686e31315061e7ab81530e0a061a066c701084e3d5c0a987050c7a2b2c0668a95030f4b142cf849d056a2fd2066c5df02a6167418386cf17d644f41a38aa30b46061c69a8bc701e6105406684428d9f054c1838c3f002e3b6c1e78189071e1b3c588459da73e09f499086e109d61992213cf5702a6109c9cf8b9f0312167424d8664884f3d5c0a98bcb056a1c143808b35084e023400a81871b89109e59a849b0b4205fc0ad8075084e023262ec50b15a50ad618682b490171f04339839110152e4600b874101352d3e2a185e1169e4e0a5acc787067607bc934416d82da05d43124b4f80222aaa57bcd8115012b5686a899c943715d43d240ff8aee375407f445ba3c20c9207fc0ff0f560ccc55a835b08b629bc89c8abd14362aac0088e1700b1286e1038343074a0c1c51e8a0d13aa16a46628b49131e26243c182ff0602235c44f91b923b6230c87983250dde206c2f285e11592389c54f481b8b1216140b383f715ed116e5378a8128e22b241998ab506b6004455580ff22722af41a18667040e144c2868033153e2a442d1845b18f103fe563881b153e2e4463987e3280a2b1c63987e31592206c54f8b9114de0d0c2bb913914362aac2f28b5905f6041c1ad833301fe2b5419c833b27362ad41dd821d0092081c5a787cc96b32b1c63987e3159244e450d8aab0bca206c54f8b9114de0d0c2bb8abd020e0d6c199830715aa0ce455a8a91077618bc103901513361f3256ac10706b60c1c56a81a908ce31e250dc57700b245345ac842b25c5206e5638c732272286c02c8aab0a864e545488abd0fc62b249c19087217616942bb9139157a044c51e8a0d13aa37541998a6f156a081c317947d083a106c40d85011ee22494491871717522bb250dc57722720d6c7ba8dd50fc62b24a388307143603fe00e80ff24d1286e1838a1b0f11281e0e583af1236399c3dd41cb940e1efa0d4c339027204dc0d480eb03952d662ba85c91d8e03ac66c410182024c325a4cc5d063915563549057186e1f8c5a4409186b615bc5198ad508a62d640db80910f0e15525acca131c8d02462b78ad508a628cc0db855516b20c2418580909c8f4cd42ac8e709c8306dc7b14e3b882a2e6271cc6a91c5304ac5794e2787a23f8a70bc5711b7937b60e386289bd715c46ef4af395e630da6f4d4791591377e1ac922e9bbb08bc34b4dd188a23bfa6d5c18523a1369e1ae868e9b470f5400b4715a5c2399c38a91e895f71abc57d4d8f86862ba41d287d9131d247e75e891f1989215e5308d8f10ae33326c8c7a914a9362e7548a609b130d148214d79a37e0e3a6b0d1231f7229326a8c60d20a5352652f8ccd1529351e3a28747002d2ee65dc8a969a6f0eec8f24d3194b23f0c5544d0d94f629dc8e28a4e9447190c017873f1c2606dc2ee8d0d144534b61348a629a370bf44464d178f7a398466948ed81be24dc47e88a5191d206e1a188e911da2c0440d82e50096093443c8bb3183a2c7c9594d158bca2a2a689caa90a1a2a3a166c6bb0599343e54d8a7914ce199c54e4d07951a29dc5328667151d340e4cc8c2722490b3637d82cc9a03169469f47e9878229ea3bec0cd01191cf600b85dd0e7a2d5a24bce5514b1042617e8a8680870424021445f892e2a5a166c7e90f761ef40c4879f059a01d4151877d0ae2117c6698011139603c2166c7e9031201cc2e884c1059a006c1d94af38ad61aa4226905b09e62bca5a4c56b20ae))))) (q (q (q (ReplayFast.packedGroup 6 0x55c0088a7b05e63d1c53c8d310a2617840e5839102ba22ec43d889f18da093419281170a95055e195857105aa0b3448682d514fe0cac543815714f20b345428a7d09b608ec4de8a2513ea3d1c1d2894306861bbc22b889f23b6361419244578bd6263c4ce8ecd0bfa404c1bc8b0282af0b541668a7f0656055c53d856708ae2436531881b86b22c8222bca85150e179453e84db04762a142d48a7d144a27d47a383a5198a250c1a18b49131e2624377878306020bfc44f91db1186206c19241578656159c16a81570d7a4bd20abc32b0ace0b540ab8649093a51d45d792c51da23ccc6488c2d021e2d820abc32b221229f4531856705aa0b345428813021a2d843038c2d1922250c65286e302ae1aec9088c8508ae03a43bb82f100e90b56543832b14fe29f43178a8122922a1416a8a7b0b92243453c896b0ace4844a3a84151e8e127432d8813126610d45b3894c921b29fc19591090b92147c53e89bd144a27d42b892f7229a3b1c531842301d20bac7a380e719b2347c5278391117625d216aca870bca29fc1958a7d05aa293c97b890c85ab29f45408a7f150e179438d87c9133a35b44cf8e1d134224ac57f85ab129a10d48178c6d065626f451289f50ff2298c97f82eb28f6419c6ce86e90ebe29e47cc8821252233ac16a4aff94fe2a1c38d902f137a28944fa86250c4607240e381c109fa293c6c987f90eb6298c374947b1f310cae53b805914f614341958a8715fe293c2d28aee991b17942d2850d185e26747218bd50a4d2bfe1958a7f06b62bfc5428be722912bfe1668c8c91d715dc2b58a4f1bf229e2195c32b14fa2a1402c8a7b14ee16bc66288eb1a610cae53e8a7700b229ec53f850d0b4a0b3454087e30c5e26f451289f51a2e32343718af1149e34340b180df068a072472a8e4315fe179c1958d37083a364a69bc8bb124e0fbc69b86249acb1adc3364d638cc6357e0a78bf4991b016453d935f150e34d44ce8c8d066629f269ac5e50b39323653b811314fe2a04317864d137a28944fa88d710f6227c96c87f914c63d1c1a1915716da196c64680e1191d34c65408a8515d2363c4c78a631c861fe497b8d0c995f08045948d94995317249ba432b8bde178c1958a8689bf137c15b8828915f190c07746c3915e2a04175823b14fa18bc33a83431e8e31fc78d8a850fc62a0c3618e2112f225fc60c8e1d17da2cfc32d875f049a51dc33d48af802229ec3e28a8114fa18bc4de8a2513ea1c7438f8ca9150638844c0898312562044457839107460e945218931150a1b8c3a888290f82168c2f39350915f0d441758fe507e2064c4574ca994fa32863f18c7b9b1e2a12486ca810e36298c17589bd13ea1f244ce899f1342268c6b68e1d12562044a3d92ff0ebe071497686e9121923ae53b85af0a1a1d3c4c789891326390c461892b24a2149c20e8c750b1216140588167098e188c0a284cf0a0223ac42d4c758bca17845438d5f14f131be904943698cf1ba41d082092361310e39192d0987f07246104bc78be249f431240b3976602cc9284b7986ae15b43b24b6d860203641904b298efe1e0c80a483d907a196432b820108312c9e02181490ef92b7e3f187dc935726ac2944ad7a8aa3f1a40dc0291035284e81e8b6c8193004406445798a3e15e24c6c14f22a9262e5f88f6e907f18bc6334813829e50f21cec34307390ed639f83b48fef204c15a4561860e30fa185c73f1ac9057e99f814f8612057a046c14f011905260a4808c82ab0554046410d821a0232072c0e50119039e073808c82b7056c04640c3818602320afc30b011902b6056808c803f007c0af401d803a057a278c4490ada158223bca6327f22a021ecca5b149a3ee452740cd8e02065c5658ac108ee008c5578a950a1a1be456386e30f1a25fc4c08e1d125603342d683d91c2a1d6438c93f50fee177c91840cd8e021be40cb8acb15821e344bb8ba912fe38740118f5702c61b8c0668197043e1be438087f105e5131e2d28d6a819b2b1c5578a45142a277456793f5019a463c278875a88ef087c2b284c71ead0f6628685ad0952385210fc7011546065c565821f14be008c55786f9158e2b045228a1513ba3d5c0b186e312721fc40ca83531aaa354c4bf89771306169c70e8ba918d620443818b75252203dc6c98da90eb5087e38081971596008c49c8113155e2a8c289864d043e2a543c6872b12f225dc4c08e15176631ac4959231205a10842bc9291218237ec41f88ca843f065c37c87010fe21b8c01189391596087c6b1863d08ee1c643ee83bb07a20f6454285dd09d61b84130878d07260bf44bc88a906d511de5518ac715962b044c5878d068e25dc8dd914f09ee10d42b9842f0d7211da4c5ca7318ea0d445d0421f958e2b2c10f8ac0818b025c04985dd018914ee0278ad6832f1b8c37c87010046083c0c387050e56065c54a8a8b15121eb42f08993125614ec67d8a50832f1cac0cb89390f5a263c721853b0b8633345298ccd0bc2295249ccaaf0bc22a8a0cbc72b032e1eb4551853b274d065e39585c3131e390c0cb853b1a91065e485872b0b86264c495862309fa0ccc4c78e430a4e264c49592310c4a14a44c488c318da2ef44db8b790b124a44860902d223a12240cb80fb108e238a485c0ff12151c16107856b1a991c0e505898c8d9f207453d459d8f92) (ReplayFast.packedGroup 6 0x36048848b3502b615842cf913d002e42ac71a44f1860e041c7f1926916b209f433284f1264213ac37044c380b218ec2614c7d8d3a31f25efc56703862f7c75e4cbb8e5a1b6a652c41b0cb532865848ac898f71ab465d4c119f6e261a517c485022e0bf45178a91074a1eac07f8341155616a41ac922b21be50ba2fbc0e3001230422f9c5f30bee381216ac42f0d6a15c4240847d09c60b5263ac6ad189930e639085f918352dbe5b78324960b17847b392908e2716a458244f98bc6169c27c8622811701cc389808a985b1f6c3ee83d30321300e2d48d5297bf09a47848116976b2aac8e2848496bb2b3c55d8ac91b1e29d2590cd971a72512a57fc5b51041223e38f888e948f2aa45478a4714b12bbe52a80df1515288e40e811693b71cec6d187de92f7144c2fb80f70a9502ce2d780b28ef30fc416e877892eb16a4343494f878a3b22160c681058219ea4a6c3c51cad24d695487b0923f06c40f54365888a108c16d416d8bc216a44bc897713022f74635892b0f620a540b641918c1a2ed20b6c8c70a26152c0b68625198223242c48191017233541b2934c921b16d4765469982b61df219ac277021a0cd432286988e731a9c6ee46978e72019c34b48ed8a2616a44ed85488d8f0044134455f8ace4bd2082c269022d04062af855b020a040436348eb88a2053a0d6c5ff1c59007e35285050ee5007600f81ad0039007e06381ad003d1b0e3118625095a3392339c71d0ea2253c0fd45fd99aa24c4104865e8bf702d48a5450998c61c9491e444b8f1a2f7c6f842c98bf60f143e6415d886a00d208bc1170d52112c28485fd0ce62a1478d87ad132624ac0ae8a7b059223ac3d2415d80222a1c0ae8673150a14242fe844b1e361eb44c9892b131e045c89c8a4f14ee198c2b58e4514f119ce08b9139149e057453b85090ce629ec0088a870c86130c78c8a788ce719cc164c15d14ee045c89c8a4f0a1a15ec2fe8a7d059214244de8a2513ea0d041ac8f4711da3432339c15d14ee14342bd81172272293c35487a50f4215ac3f18f3502ba29dc2848e548bfb057453b85090666293c33986c30fc62a1c2fe8a7b0a1a2bba2fec1170c761aa42fe46c38ce6045c35482a48ce719cc543801114f62a141998a4f02ba29dc06f891e8ce72a141998a4f022e18ec354844b02ba29dc28487c50cc615ac53c897b0bd634f2331c7ed1b75124661c8a22859312445438117059229f47a9862d08962a0475c81571446328453142c989222a1c316844b022e0b242aa8a7885930ccc5278491150e004453d815d14ee142416445fd804622bc115866c8923045c2fe8a7d0d3a1dfc225815d14ee142433a8a2513ea0ccc5278ccd092229e4601856b25f21e922fec1170bfa055c53145fd889618c4319877f0c5a057453b8509022e19d44de8a2513ea08ec0788a790bd6124429485fd124e248c6368ba915a612d48608c4906f24a9a2fec15d14ee142408b844b0c5a08ec07889f5144a19d453c85fd082a2bd427b9267088e03ba248c5eb0efe23cc5d98ba918d62b4c49284908bfb17ac3bf852711e62ecc5d48c6b124a4074248c4b5189206741bc862503921822078c6a9012215ac2268eb900a203c2225c44b149e124408b86a3225112462bb8a4f08970b34542815d14ee1424a1c415d8ae24bdc2fe8117089601440ae8c2b085e10dc3b591c8889717f497b8051022e112c0aed2f70bfa045c2488a7b02ba265433188af0ae2127449a415d9e8e17f45318a4f068a045c452815d150a0e9419280cf0ae214fc21188ae892317f40288a6314fa124408b86430f120ca44d34491822e12444ca89a30cc6190c16681170d523d2402386930fc629e438c8fb3150d198e2848cc51509124608b815d18f62a04351895482bb20442fe8a4f068a045c1668a8105d63d243f1815d150e0e8c248444b8d3a15c4217847d0902112c16a45fd8ce6045a284c66315020b3454285a914f6045c35185fd14ee168c2848567012244cc616823712a9142608b866315021a8c36185a3059a2a142d4850914f51b0e32181168cc7243454386c30b46045c0b185bf0b562a1453d864315e21e24331814e921b17f453b8117002229ec2d48a850fc63d22361c5fd14ee1b0c24892f714c5124652781c90f8a1d3c2b881170d521e7c3f689bd13ea08ec1758051008e29e42f58491121a13dc74b86290ebe24d4493871914f631b428986431a5d243608b87c50ae21aa43cf87ed16ba190c7b9449185d607244b2896712562044314897525da0e8424846c3822e17f453b867386b6269a2fec5a30b4a17f453d46018be2371a2fec1170c86130c35486430a1303bc2238601093a3bfc886846289871aa4579415782be186208bc15714ee016453d85a502ae01642848117124e390c686411782ae016453d84c30e9e142452781c90bfa2a1c08b86b511d61e7c3f18a852046055c02c85091a1917f62f28df31a69142619981168987045c540833302ae016453d8a77059a2a142d78c750a1a3954527432b885203ba0abc157022e0ccc2b8842f0d6a0144240847d09c62e9416ac42f0986142460b867300e6332a0abc1170d6e055c3c3814f0852065c335415797ea045e19592f702ae045c979832a822f0cac08b8a4f1eea29fc53186c302ad045e53f8a6302ae1b0c531834f02260cac54082eb14fa)) (q (ReplayFast.packedGroup 6 0x29ac2ba83668f9f2f746628ae70afa0d143a788a907824e740b484b305fa43dc3fc91991b3515f65ee8cc511520f049ce816915ce12cc97282fd21ee0fb460e839b10de00a4058882510423354436888b107221544d987cf15d215f458b834501c61e6c290814700fe1a24464457d83aa15f410547cf9522330c242457d998a05a41e08361047651c47dc90c7116e01fc3918ba9028e15f43e749b397ba2b9c66284b311520f049ce816905fa43dc1f6839b183a4b944378029104220e4412886d19aa02c406785a30a3e3214071834516d60754618820b193e1b9450691c1153d21be18f832306860d1401581d5090a209457489b287db30745ee839b05fa027c0508ca9145221bc5208da115ce0f046628d4f0dc60fb42d18a3d116e2ba45d48a351b2e18f4067831f06460d0c0fb8d6514413686638864e9a9f32a4514886f1482028404f8c1d17ba0e6c3d582fd0f8a0f0466283ed0b4622dc5d48d4f1442365c067831f068a28742ba881a9b2f32146248a2c9a9f26641a18a3516d607dc187486f983a0e6c17e8e8910dd33962c088c890df2f741cd886f173628c2437cca914522f741cd857b0c9e1ec42d1853d19ca0d344378a1c99cb1e444c0892b1dfa15942f58a2c999316a46d94ca997ba338264fc65122f5305e0088a0087f30fe47f3442188423f742204b418f1a25e45d98b1f1c2a4d248ef49f38846365c29f46ed872a2f8a368c15b07191b0e01880168ce7012453a834b15990c5618a8dcc898f13f42f1862287330e6486e446d88564d8a21bcc9f1d45005600a8437159e30345664437802a2b2456786e5157618f4566843716361a1a21bcacf0dca2aec37686eb0dc62b3452489e1143210bc21b82d9182e19c45618a7501ae07dc3c6835105d62ac44f9897f13022f8c70e8bed12560ea4122867304423da427e8f990bce1b0a22fc4411fba107a19ec5e7098d0786319830310c500560f08a870fde2b3456493d3068e04241c9845f152e1e444bc8c19183a0c7c06781cb1e26398455d8015228a32a420a84230dc63ac44578ac2802b2b343c8897712f2306446389811256307466d8393063e08041048983102232244bf8b3f115229244f08a19156200542ef8f350bc63694561862f16d221d419e40159562033c52489e11432435c6648aa50aca14f429f85a30da2399c00a86251aa60a740dd8a6117722d042364cc998d6144c01a90c110c6100c5ca86530b0a169c2fe49b390da082a22fca8707262b343c88979183a0c7c06c845f1576234e35c82a488bf2a1c566879112f2307481e8cdb18322b2452489e11432319c10089e308be168c2db8cd5172a3de222fcbb31366234a0f0c7ef03c2281c22f8a971a9e2b346d08ac90f1a25e45d9852919ca0d1c06c8cc899cb281c0708a9699930784503845f15762a5c70a8ab106c229244f08a190f1e25e460c8bb3183a231c7af8cc918ce32bc6724dd38f060bfc8ef85269b431fbc9708b83054a4b8c5a684c50d7201aa59ec78705f62cf26a7c5a315b72b6c3dd4ce5900a208442d87fb07ee41ca663c9f30f622b3a588c189030a2c4424e877c992b039c29f4bb98042192c276422b8c7a38dc11580ee96bb51ec39383c321f12cbe5978b5d0bca282c49f8aa896bb179455547d78c7a1f5a4e1c0ab012e3afa3ebc7d70cd9228e31e81790e021f5e4b9866b192a1b7a20bcd23082a188c20b8f9e88b72684495899d18da390c6918bf120ca40b458f8def1f0d01261078a751576116c02486bb143601449e986bb14360b3456783a50ae20d0c10380f1082a476c4c787b10b46332c4f940f1860e14fc2408fb70a0a261c2b083cf002d012622d8571157603c45618a75040e2d74024893d1732105413481170de714e473383af060e09d47828d81071a192c061853e809329d455d845b16ba2b241758343040e22044528811049a26640248117140e0c1c78286f31cce1edc13a8ed51b020e341dd83cf0c96031c9768ce514c11bce2b886f307224b8c192842b1a9d1bce1838f0519b24424074853c88b729d41a18a75157603c422d8acf059a2b2402c845f17722a5c56187d706020bfc3798879152e18bc1038a4913c22864175824d126e107420d89c30fea228c9098cc69387106c64787f524251bce1038a4913c2286460c8c1d1732455c96c841b23be038437947d794ea2aec0788a9700b2117c22d8acf059a2b245dc8da106b6117c5dc8a971b4229d4561862f040e29244f08a1927a6218c80a84f11266248c43b890112822a9479a8bf925b2270c5bf86c288b701645dc8a971492278450c8329840e0d0c1d28cc512862d244c786f106020bfc44f845b23b503c635480f11396111c3218d3127a503c6354864316ba03c44d387891ee60ca48e940f18c8603c453a9139159229846e98f09022e0e4c3eb88bb1fb1374e4ef8f351772500a6e8c1c9069e048a6e3c0e70a7913b636d86df09da127a6e2c387079e0f3400b4dbb80a20b52097c6b5085e2f6c09792469b5303dc07a8ae285df0bbc1ac815f1ce5368e04b80930bba3e126c2d13914be35ae49c8a950e5634fa4fdc9fb1f3d34f66ba8e4115bd34de2b88ee69a6b13bc6ba4d31856a1e2268bcdd12869343654885a523fd2df68098b7d17f9286e1ad8a1a99cb15d40c080e70269332e1838f05199533369fa8ac09997) (ReplayFast.packedGroup 6 0x2fb445e8343076d090e10380a1013a091a116c23b12e607dc1188a450416190c050809d013e0e941a1836d07e2290445d88b910f6227c1168243063a289410e82fb0d263be434a8dc51cd235e21e3c6f90f9d0db61a583678f1e2e5c83042318476082c1188a350e0205e4451897315fa357a118c34304610c8e10586430142027445d88bd10f638741914231841608c451e864d0c8608ec05080a3008a21e45f6887b183a22f44af8999076e1d8488d8a2507221b8c38c8b4b0f821a4436c8b0f17ed0c8e88d8533049508c61668a4106a2082c050809d0f1e25fc5f6824b043a25520d2c6db0eea069416382f484170d0c10586a91481082e34f823b0f1e25fc5f6804482d33b1454f4151955e3b1455140bfa7c21df200ac007002901f6321920480934964312400780fa001c97a804880fb1b0402440078ae2012454b856b0aee10b44ef8b1b10ad001611684ed000a2b340038c1d07360bf4339831f041629d480c89e9005605a41f68bdd141e45d43d84007817e08ec105802b07da22a45ee839b05fa2e6c50787b1052612cc402886b10b6232403e800700120754a4c40bf97ba451a03ecbdd07361ec410588a925ca4e740ea8581000d00165ee839b0f6216fc5ee8a0f07361ec4259820b052600ac1f688a905fa2014412885b1116207411d886b119200141188007001207541b583710792051a003c20b17ba283c149839b0f6212cc1f6802b104a222c402885b11520bf486e80bf028e01fc0cc89b2800b001403e80071736054215dc02b100a2084435885b0ff6232428c81468463082c5ee8a0f05260e6c3d884b300560fb42af8afe8417307417e839b064600a40b483ed17ba283c3d884b302e6082c326917307362f743d885b9183a0bf41cd832311522f74507828906e202c487b81990f6205cc58b8231069a038c41a88551736051a118cbdd045a0bf445490f709da0f04566420b983a0bf41cd832317ba1ec40b98029162e082c29080b504620d14071423197ba0e6c3d88a0f096613b41f688a905fa20d441d8855100a46a414490f715760dc41e48581028d082e60e82fd07360c8c5ee87b102e6283c2598029162e08b41f688c904160d340688a11156e2e5498c420b85fa30741cd8323162e08b41058347156d082e5ee839b0f6205cc50784b300520fb445482fd23523654402882510b620ec44585f721ba16bc1b34169845a0fb44548c1d17ba0e6c17e8a0f0f6244ec259820b0a3e05a42bd85b504622c5c1918029100a209441d888b0bee0d34797423182d222a45ee839b09da44ec3d88a0f09660fb42da802b104a222c15d858110da0bf44648b8d193d05a62768b8d04621a245ee8a0f0dca0e6c3d8913b115205a2118cbdd045a283c37186e507361ec42d18aad1ac62ada105cbdd07da08b436b89d909da2a4c118888310aa37c4566889307361ec450788a9183a0bf4618820b0646148406c836711920f1c1b646d791262f742768a0f0dca44ec1cd87b111521a245718a97186205a6105816920fa0aec0ea923f110d082e0158bdd141e1b941cd87b1096644ec1f688a905fa2014412886b10b621b444588c904160aec05f86d695c71a240158bdd141e1b941cd87b1096644ec1f688a9183a0bf46f88231104a2154441886d05760d9c18f834b0416002436bc1d528a10d9e5ee8df107361ec450788a905fa148406c88c9028e06641b34689873630741a38b16878f0f1c1e486890dad0d9e972939d06ce1a22449cbdd073608b427687b1141e12cc89d83ed1152307417e857b24a616d45838a97138227e44028825104220ec4458c310abe2c5c191834d0bed157e5ee839b0f6216d450784b307da22a417e855f112526ce86392e485770e6c17e836d20fa0aec863489390d62322437c62f15351af650889d915c515f631e94268abf160479d81d520f913b61cd8bdd173600445ee839b0f6208b4797834717ba004476689c90f560e6c3d8872b0abe3bec28f8a0f09661b8c1f688a9183a0bf45b5831f052620944108cd5111620e442a85f70c7a465c59d8431085245ac276455f802208b41f688a9183a2f741cd82fd19922ab44e489e91d9a283c3d891a9096616e458088251042224c4458839068e0c7c2fb878f181246b2116c86f0abe2f7450786bd045a4bcc2be86e518e22a9a435c29310d6327a437c6bd016e2f741cd87ab198d08b635e822c8abf157c35ec011016e36cc3d58b1b00224bdc024455f8abe2f741cd87ab141e1ec4371872b0aea18f41958b3b0cd61adc6c4457d98e22aaa2afcbdd073602dc6a680490f62168c3d58011214e1caa1b3c07f028d08b65ee87ab0e56331205bc8a917ba0bf457383c1198a1b8c972939d04c215f41b38ca90f9e02dc54780590c5e339454540b786ce30744cc87c506c234b41e088a917ba2b9c1b3886f05fa08b42ef939d027a33142d1913d0af61b8c97282610afa1f3c0b484b321ee0fb460e8c1907360d8435e855f1e6e268c40889b30aea17749cc818d0c5e31644648cd5017e02da4d9c7a50a7a0d0475a486f97ba331457386e311520f0497282610afa0d9c3e7939d25ee193460e82fd06c208fc81b85811eb1157e35e855e8f9f190c65d43678afa1d3c5ee8cc511520f049ce816915ce12cc17e90f707da30741b38b8922e50d9e2be8341068632a43e78a651b12))) (q (q (ReplayFast.packedGroup 6 0x4eac0c84213807a00e4a2a894911020d2450283cb042604821a4c949128e30541f689f902420f2406b89fd007200ec6418e8313da27c406f834887db220409083c901ae27f401e80391ffe2f6435786b7068228346a289f0849738ac0c84077807200ec0e48076824328440908a1901ae27f41e482f28243048406b89fd0ada092c4f883570ec9092e1a883c9007a00e401f879312fe2fb459f824b0a66314434182dd141a281438c86f920c504864f6834d007a00e401d803f1cba3554502897f13022cfc60a85330242283406f863d0df238444fc43c987da28641e48a110cea00f401f83471cba1e3c502897912fe2cfca2a86830c5a1c643c48c1d060e053c4fa84ed0726033456c8b3c8a6700f401f8d70885b1e3450843ed8f8a0f243f7803f007a28441a38e5d140a1fac385879112f2307431e83ed04d236044fa43ed8d6619b40fb8d8119b627d21e4c0d713fa00f401c83c9140a0fb450c842d141a312c4a48881049211660e189f0885b0fb41e48a05059a285406b89fd007a00e401f8c51128225245ee8881198a09245ef881b13e10fb61e48a05007a00fc00887e30fce280450a8a0d0032263c6b68c508793035c38289fc8427035c0e189fc841b42cc1098e6681af08345008513007a00ec01f83c91422035c50a85e10aa2240448288c7167e31443408683140a18b438c81970db216a499240d78792284406b82cd141a083450085130a8600ec01f87e314323cd456a8c2e81af0834500851301ae00f401d803f054a28143178baa87930f24106c03b007e004450c820d142217ac735420d8cea01640088a1901ae17ac1068c6d124e267450d89ed1e6e072408b86250b46332a106c011143217ac01d803f0a9d035e06b8a11041a1aec506420d807e00f41f68a0518a22cfc4cf862f041a144c500801120ee28621f6c0d70d6a28421e5c24913e1035e33a878b01ae0f2650085131056457a1dbc6410c7e32521b6c7931a76457a1b3c3f71e850d762d28a8886ab2ef4545432387aa0e2474a8f0502a9052e13e827502aa052c2498074812b02546e241a7867e0ce41ab81a6848f2aac1668aac846313a44f7422d932e2a8a105c8e30911072e3488d351a79029e0c8935481470c1c30c409f8b823d7204ec045004e45440264079808a009c01c8b02808b027452081cb008a28c41168058808b08c40538a45041628b404e8a41008a288404f80a300f216a431389271c864bdc8e28a288463287404e8a41008a1fe451040a7814e0274520822d808a4bdc51040a7813a29040e58059146228a4166820b145a011451080a3014e037c50e835d00f23dc44938c6d2066316a053c09d1482072c02c8a310416170c5148a2d014616940538f7084170274520804514420d6411641cb841608c40e58a28846302744d38a4083970114510809d1482082c35581cb013e028c1168a2d00f2142c314892718da12d42a480f3086a2baa116c045144202747428a4084170114510809d06b229020e5c09d148229240228a21025b1aac17740a1811a01d204ec347008a2884050809d013e1e4449089811306177c03c8c15125620445168cc1076e0fbc2d1839107260eec512830707124aec7db8a1d0246049407980df1452150429e84590ac501ee0028bc480f317842f5864e80ef309409140578c8631d202ac12d029d014e121814e808b072c5208351039629040298045148a1e3c4c1881107d9014e116807700f2015403d805300ae082c51d81cb148228f438d8ba12235011611d809f014608c44bf898113062fb44958811008a1c2c1aa4231839642d2116c1cb14820d443c781cb14820d44524822d147a091c522823b12fe260c5f68811008a1c2c1188d08848f072c520878d130620440e58a4106960fb2116c1cb148208b4522864f0b5235f4660422d8f56072c520835100ee01e402a80570142027c0518ca712fe260c1b38e1d1022081c72c83b707de0e4c37b83cb116625420c0c5751fb6360c0d58180839708b4522824714921f8c008864f059a28f4050809f01460c8c38c8adf1aea177c0e58a290b4a258437187bd19a601cc5a686dd06ea469a0e5c22d148a091c52483230e322b7c1dd87e3014201ec03c807700ae014c02a85711f7a281c0e587a31afe28941c8834105fa4a7a191c22d148a091c52487e30c9e0b3451e823b2236257c4b2887b12560c8c6398a1d068a0112191c0a31f7a40045148f711459091e11d8247041e28d2123c07700f2015403d805300ae082c51d822d148a0b3451e871b2236257c43d823b0c9a0d0c022422d8f56082c123856b0ae215dc1168a2d1452016450e872b1ab5091e1238a3d064628d435a836d03ee0f244b3881112fa0d041f6c3a5076d0f2651e80a101461d84371907486db091c51e8323146a1ad403b807900aa01ec0298057041628ec11d80a101460db443d895f0ec21d7c371871b149200443eb436da0c20d043d2432380ee01e402a807b00a6015c1058a3b0142028c10386e517fe46d43b0422d8f56027c051822d0ae218ac008872a848f08ec1a183a5076e22ec43d8045074a0d0c1db88bb10f60c3c0fb90608487108c29c423187220eda116ca491dfa33042f58bdf1459082e1058a3d04622914050809f074a0d0c19183f0841708b4105869b1469082e1188a450416255410e8243074a) (ReplayFast.packedGroup 6 0x150c3c588f50d6a261451ad2f904a128965148125000e1f8c55785b9198a263c72192a106662952092c7c5024a2892518c9731fbd04965188a8b0d6e049455787c5146a517454c85c30e563cd4662898917522b4c1bc8db0946b28c454581251b222aba518c6b7024a2abc5c28a5506b22f6c54c83a51f821d543f44a2d839236da092c705024a2aa4107869d0c76057c7ea4125841e1e2c123871b15321f1479a864d047635341998d8714aa0d140e48e43109a31b447a8a8b15de34fc5f781250b6e40b46744a299d06083a512c0070eaa1b3a4edc203024109e608b827913b61f6a510c3d10fba13cc7949163036a247a1edcdcb188a0f6a11fc39314d22edc11f43db9c1e1f6c1ed87de943f1be435986d909c21dca162c097012617720efc1dd03be0b1250ec3ed10e6089250cd115204a0712271cb7707d90f6e1ed874504b111f60a7810d24d10946217847d0902138c12891868cd3387c3344a0d941a122250ac7190e362b7c00343dba7e20f6a097c96b059a0b540978050841b1ae42e98be90419284e3069088942301cc51f42cb969e2a7a136c2cb04d91d7621482b48c8b20a43ae40258bba009400b43d9822e0f0489283d8825f04bc16a44138c8a104a506c8dd07f5282638c8590865f053c197877c84b30f5c12c4a058c7a50ec3384a019b5619c24feca751a16298a4fcc6b1216527d6217863d05b201aa4f8ccfb14ad27be0e088288f2b0f2c07c842c8b271e5453542ab8c7638da0cfc593033e1274324912f258a09d49db82ab23f9164e0ac8593236e0ad41e791bc8b270ad40db81b50b2644bc0ac8389237a12549cf8b1100e9265e19d8339043a265a4f6c10722564ac24f4c71f17f5278e55093770bc2004455649c78b1e162c3f985ab0425105e495841684170184105498b933a390c4c580b68cbb20a432e49b389da216a4d8c3a31f2d0a9e7e586b7054d26a675d8a8e90df21bc54e4997877635ba15dc42d024101161e58120807300e402282ba8d7b011435e486b808a21aa4bec04522e525a601c80451681259e02280391ba517ce01c80450be5116e01c845a816700e402280b292cb00e40228da88bfb01142fe4329808a00e4194488f80720114447483d808a00e441e44df808a00e426f4961808a00e46374457808a00e422b4931808a24c23dcc039008a1ee220cc0450072106245ac045116906fe01c81be9293011401c90a48e2f00e40228716928f011401c8c8e924300e40228aec82cb011401c81648a8b011401c85448c1300e4022860891f700e402291de917b01146da4669807219a2255c039095501a60228068916700e467b48a3808a2b5a449c0391f2108a6022803904512206022900490db011486d46158072185240ac0451029215e01c8045188d212602280391a3d20ae01c804512d120a601c80451b2520960228039231107ee01c804503f511d6022803908e9208e01c804515a1202601c8045101120860228039290d201e01c80451e9505be022803902dd201601c8b94900700e40228f808fff011401c92b28ff7011401c90b08feb00e40228f8c8fe700e479d47d7808a00e475947cf8072466a3d2c039008a23ea3d1c039008a26c23b2c039008a278a36bc0450072271a355c045007226a234ac045143d1a4e0228a4a8d1301148d14673807241ea327c0391f491866022901a8b83011401c8a128b6b011401c90088abf00e40228cac8aa300e47cc454f8072011487045338072200a007c039001d13b601c87fe891b00e46734463807201147c7445980721fea216c0390fe90fee01c804515c10fb601c80451c090f2e022803910510f2601c8045100d0db601c80451045021601c804501090b7e0228804849301144124061808a0182109c045104106f60228b008243011466a40d780722e3a05bc0391f0d029e022848c80ef00e43f9403f8fba0e3c0d88462807b1ab432181bc807723642204039807a28441a3803913fa00ec50c80111402144c01e836d142100e601d8a19007a284405b80d7141200e42b48fdb1826029a01dc03d142200ec4f88351007e01dc4f6403f807e27f406b906b141100fe01e8a11007627c41a88c23007d00ee01e8a11007200ec09089fd1b3a02da090c03d0242284201dc03d142200e406b8a0904260d1c3c7897912ee2ea401d89ed06ae4c0417d8307029e27d422884070726001479b89fd26c628542fa85c9140100ee01e803b1421084e01e8a11016e00f4508810713fa04863c6897718d600fa01cc03d142200e405bc9ed00770d4c03b4039816e00e44f889f901ae28244bb8c6b02020fea01cc9f9007a284416f803d14220d4401e8a110f1e260460a80d7141241ac01c803b02410406356844d0ada040205bc42d007b084c635803d13fa00fe01d803f0a9e4a442f580b68427084c4fc884901ae282401d8cfd227227b2109c84901ae2824354803900764bdc50d89f1024337444f640b7982e286201ec0d71412415c01e82cd01ae28242b586a91aee377c57992f9008e04aa01ec56b142a035c5048121141a00f46ef89f0807b1f9c50c8705140a035c50486a3007a00e41248879016e1cb43218d17022d048622c8705140a2854372874f01ae282401e80390fda00445008ea3131e21ec6a2834f012227b206bc0d713fa0484109862f0e0a28121a4c7dd0fb6)) (q (ReplayFast.packedGroup 6 0xf441838dcb0fba00fc27986c90da609f43058cb688131aa45608aa30022046c28986c114e61ad43338ab8873b1f9c351873518560aac5ab8d510c1e154c34b42ab8fce2f92096c01102361cac54a850d1caa070c49c40258c7e102433540238a6204b4012802305563cd43f382cb05d61eac4f5839d0e320e941a18cc51322265470e88110ebe19be30f83f0873b008c1558f350fce0b2c09680250f5627ac2ef87e107760e72298c2ab0bc2046a096c2ab0236178409642b382fa0072096c2ab025a3dac35b87ab13d618f40cb866b082a33144c78e4306560aca096c12d045608ec155811b00463cd43f387ab0c5e242c3728ae9074a263c4c8898912b6235c6b68e1d1d622ffc62c84d30402179c1f683fb0fe614c41158a1d0d0114c61fa848d0602218a22bc3bb06d504b6155812d1e690f6e41483f08577036407082ba85570aac08b86c70022008c3d587ed25ee2c2402c42ab8022008c3d587ed1e12067c2ef92a5192212fc37f8275201e032e36e815b0936158400b40238bbe032c0118c451e6a0aac08b8b811e110aae01185df188a3ed2115c7f7153900963fb8a668047177c11580231c263cd2011c22b0fee0b2c01281170fb6032c008800700464e1c1e083950f420d04878845714a6369c533422b8fee00943d582ab1e6a08ac2a642ab8bbe0f6a011c02318fa1d14155422b804608aa012c0cb0bbe00940088f09000e4e0c3cf92a5097e2cd4298866f270e24fca429384804b177c01247458c7a08ac2ef87448fb71b8c06585df05961b943fb8a9b0fbe18f4336866b04561d1679a87db28761d1475f47f78bd61784003801102351f7e2ef8a9b0fee00960128f3481971f7c35d80ca8fef1fdc5fa40cb9e6a177c41586a9019520ae00385eb1e6a1eac78494850a9a1eac29747df8bbe1aa41ed40258fbe1f6c1ea874500491e563c68981125625fc5a182112462107c3ca88ca8f4b295453d834d19bd1c5e1c882010639113e2278e80876f1e0417f83010cb6003c9ff42718ba60d8a0b0c5d11cce1724971816104e10d2e21783b71c2109761a5825c8bab1afc28384808b771c6462944c995462a6c54f854d0032254a1aad32f0f1d0a86282847e84bb081c5e0425b874a0c948d780cf0cb610549c0423f84b60a8412e41399e56182c2ee81ab027108a61d38d691dbd04964478f68823716ec5558229048e175455787e3024a046c5038117047e43ba08dc5d5155e091c3f183550f7e13240bf87bd0dc616ec555822914d20bac0928aa7040e0d0c08d83931666045a1aac5bb155608a453482eb048e175455787e3024a2a9c1c883550dc6081c1a1811ba36622ec4af811a86ab091c2ea8aaf0fc6334c3dd85a31cc2372c63982f30bbe170c1aa45d5845229a40928aa70b76363c55545bb845229a40928aa7059a2abc12387e70e5e1f742dd83d1022d16ee1a1820700664bcc75e42798fce0d84510827889b705f42b044578dca0bac9384247845204143c585d5048e2abc1d28007024a2a9c55585bb151608a453489c9060e15c470b86bb06b64be452a80f1039210543798a991e6a36dc2de8457164a2aa222bc3a50686081c26d91db08ad1bce2b883071e0a01f440991090892165c086861701260f3c48f45d58b762a2c0038125154e1d3c2ea8aaf127e2aa4367c7ed1e91186e39083fa8bab04942dd8a8b154e1e2c30d85d511ea1b3ca428aa90c5e08a45348125154e081c0038aa90e361f244ce86f311ae3a4a367c5df1e6a360432585968c3708a41a18a688bab001c3f48117045229a4175812520fe2a9a2ddc51f0b761754557861b144a295230dc007024a2a9c048835b18f22aa449f86bb15551756003878b048e049411485bb154e147c53489c90baa2954577861b1c722aa230dc2eb0e361c5c63f884b117225044ae86e919fa3f64976947b0ebe06741d185508bab001c114809106b613c436744179c8631b420b45bb9e6a2a6428f8007045229a40928aa7139216ec2ea8aaf0e560ca22eacaa90f16091c1148a69024a2a9c4e4871b217620ac30a45bb800e2a6479a851f0b860494553822914d21e2c354913914aa186c1a0835504d2175457782070b6e1cac08b80f3048e0c1c2dd83bb067e08748eb887918322ecc60e87a48b7708a453492ed116e190c2dd461ba27229540038f350a3e08a45348125154e1e2c2ea80f30c36091c1a78857060e0cec19c8207043a0eec8eb8c0725d9215e1148a69022e1fa49bf8f368c373cd42e1872b06a9175679a8a551b5a2a62114c157045116ee5d48c6b0fa23aac7cf4229955228a414f87f914aa4bdc545823b024a2a9c4e48229127624f45df8c15114a2022114c78b1452091c00392f715161fe452a85d5024a2a9c11d89c90e3616dc2dd885725b22674114812109fa186c3e68d67078a0f2a514d2f70e5617562ea92f715151a762b39211142e176a2eac5d50ff229522eac5d5155e044c28f81c30b86075c3f18f351779175606f9023199e14a454c87831d0a0d041d2922a824b04940038a290fc62abc2ea8a990666295434e8a8b144b1caca1c469d824a001c1998a290fce159c6a68dba8bab2894545842f144a2a2c5148125000e1f9c55587e3155e28ec34e8c7d1962286c37181f714aa2b9c1a281c9131e265444f881116d6363463481170baa29a251dca251516) (q (ReplayFast.packedGroup 6 0x4564ce84171341026e01f8acf045a2a8c08a803f048e2b3c0208f371f661f345428719199a0eec1838daf0d52190c22a8fe1088e08c404d807102a305541c4411595462b1c01f8acf133a267c6368e1d02a20454390843d09a22b040ab8f6914e504560208ab902562a54551803f048e2674721812927fa2b3c116811918da054421a89a11256267c70e88d7158e277408a81bd0dd20b4456086a908aa349453985a50c4a1fb43d3819488ab1c64640411580822ae40958a95154600fc123899d1c8604a49fe8acf045a0464636815111ae2b1c46a81150dd20b44204c441083618c432b42d1a5b22b1a094c41d0b5a348a08cc99b118e267472185b10a52059c2c4411591aa2a8c01f8247159e2674636812901e605444d18811133e08b409593fd158e2a540208ab913ba04541688a5e822b04847218b7d01ea20a41fd88050e460f0c43281df11f614ac08c811507dd0b4646b803f02564ff454a804115720d6c2bb82d1158211046ef841b0c62520432d42d1959e18bc9fa886505f6265a162c2c906f20fea096c05906b21a3c58487ec81970c1c665819f1e0a2ebc9628c91221232f413a80ca82570b445518567007e0b1440d812b025a0c1c2b386bb1036014437980f11e0a332c8848537021a1a62168c571007e2b3c2f5804115720b44560862f058a1d3c0958a5f13ba065440d8a7316ba0d3c2048455124e248c43d8d6d17521f5ca0b8c4920261f2433c83fb105a22149938ba906c20c1c6d78f05015a09ac235869288ab04ac01f881b032a2b3c2f5862909ee04ac02882d115820b140208ab923921054a408b98881317ac499893b175224ac809840885a337ac1688a72881318a4882823d97a20f2c11e42d18256297c01f8acf00822ae468194851509011e0288046858b00fc36792f714e600fc0208ab9159e2b041628b5d048e18bc666812b14be27742048c5320ce0b44551941719d625940604409967e267c38142d1807e2b3c2b8812b25ee29cc56382eb00a2333421a855b0bbe1f244cf8e1d0ebe13dc7808812858b00fc16287ed20190b1601f804115722b1c539948127420c1c0cf8ac1007e04ac52f851f00822ae456789dd097e332c6c092c50c9209d40ad86d10ac20e4400b8fd917d622ec4248aa2825b00fc9d04067836e019a095c03f06b6385a054c03f159e02a454a4041807e010480087ed007e01041998a5f02562a545d2841509861cac5058bc8825701042b586b5176101060208d3702560d6401f833314be2a8c54a93891a7e09a43958f09150904ae01f80410666297c5518acf134e2a549c48d3f0e5602a6784929b022d01061998a5f007e4e24054857100b22a542e180411ca902a601f93890666297c55186b51b7a4be41288059152a34fc020c5a3226e1caa01fc041007e004408d833314be06540958ac7015235dc1a0835925f229cc16a872b152a143472a91c501be177c47e859710a62044184811f25da3f6407983bb07220e4c19f8ead150902a60208333015200fc096857125ee0144128412b807e01041998a5f0022046c3f392f31aba31943958a9512723952020c03f00821f9c6ae8c450e5e1f7416281b70e7a1414914877a808302a4560803f00222b1c09587190e3a1c7c1688d770ad60d6497c84f3150a0f44183853116563344795804104f648dc222880d011a01c46ab849f0db90b4601f80a926d62b04563812b0e3e1c7438c812d0ae24bdc02884f3150a0c1c5958f051e561154020412d807e4dac52f8aa3002235aa095cab901522b04563862f007e004408d812b0dd21b9c096840912722a8c9b58a5f08ca15c497b8d2700a2362421a82d100824c3c1dd83d11c611196551893913ba1cac54a8d27087a10ec67d89271c8631b46b6857913ae037406988a2881304b401f80a915722b04563862f002227746bb834106b60d6452f8a7329020bac204872b152a352406f893711fa22944a344099aee4be41a0856b1426442412c82d10b2e10d42228559029e0cfc10e824516a219fa096cab901522b04317803f0022046c3c185130a1a2a8c54a8d770ad6284c97b834125f20b44a4084351fe22504232412b81522ae45608ac70c5e1f14096856b0ae2277c095412d81523754753412b81522b0455180111272046c2b885771a4e1cac54a8a5f087a33ec49389291c8631b470e857913ae037425540a9a272102452f87e7007e154c054812d02561552054c44d0fce469498280470fa602a402845538022154c2d1872b0ae2014c592455394be2a8c0088939081206543f38ac7007e189449382ef1b0a21ec539805105aa2ae4a4086430e7e322c032440980223d2482b872b152a24e4551904d274d00fe3548ac108122a8c008811b0a2600fc3cc86c114e61ad455c85530cce045a2a9c0c51a82442411c41e583ca08e2298c3d115f1102601f87990d762b1c3548ac10d821ad420487190e3a1c7c2798a8507a20c1c57c8f0508f913ce53983431572520417583610726266471888a1183a0efc5f688b9079609347ec915a88131b0453983430d6a2ae4a40803f0f321e5c35d8ac705d61aa456089dd1d4e1ba420481171c620e4c4cc83bf077a228460e8e1d11721d7c1f881c70aa11026175862f09e23504028821d23ae21e443b887b18322d9c4af865b0cfe3a343af403f85e61aa43608409150a) (ReplayFast.packedGroup 6 0x216c1e5883505fa046c55689c901c6051c2af81d506d117fe53d8979000a2abc16e85df0ee2046c556834714f60bf41c98979183a0c7c4c1881112ee2ea44548ab10fd217fc1f483eb20da05ac3e787058162433a16ec11b155a0d1c3c88a7b12f225dc0028ba9155e3cdc55887e5164609641dd811b155a1f9453d83470726329c4c1881107d20b7437d83d2869b046c5568aa70c62196c32c8a990ae629541a6879312f225dc4c18c1d18d6204481685df0bda17ac2f48f3502362ab41a686e30e0a2aac3728aaf0f820e440e48cdb1de20fc439dc2e30d6d1c1608d8aad0e5e2cac66d8a7a891725dc635897f167e2dfc21d848b10611c0e08d879115591b464bb8c6b12fe38745aa84d31cc646ea367c52b151507d618681f48d932a543438a928d8f18ec184815f0f110c2634f863b085e350c1848fe88a7314e429e842b01d201d235bc085116113ae3ae8b3c89b318bc62882c11439133e2a886288067331462b83a5169200cc192878305fe16242c28dc902ce1364267434b8ae60d2a138cb231cce0a8c138825907a71d9c5a2437587aa0f4c00b873b0df62d1427586dd06ea1ef2351cd511c92005c0c889be8d3334a439a8be50e7213bc12c42958f5a1ec46f88295096225f234bc8890fe519fe3a9888f03270fa40c983f0804f009c015824c8cc7461432d45ad951e02a49af8ac08af31d1c0c8422b802215e45478d1301522b041158cf914b108ae0548ac10fc640040088aa90b4a08ac72a45798af21f8c7de4579958202a40c38a8e8adf13fc2d38dfc8aab021444c45538a82033c4054537930224ac4bb8ba9178d148e70f828b244913ce0e38db689e30b1441b8cc5132624ac4c7889f074a133c00482ff063e33ec07144cf998a262446187cd078a0de41d282c507da30043f985890136133a244cc110a7a122429f44cfa456130e1808144891313142ed817f166d119613e8e9500e22ee220bca9b1b1e299a19ac485149a1f6452b42d1891241ca108c4cf09b239f20b2c623136e13dc68e8f9e826f129447040a9826e44e409b80a902ca0844118cc1303210846054813702ca065e0fc81970fc107e63a4874b260e005c98d89bb11d6158a0cbc259031f114c19a856282cb02a40b280110f36046a0b2c5b9132624ac01189b70c4613dc054898f026e004408d850d1c86149c20a8c6d1f3e10d435482ef24cd04de0548011023614342dc813700460b440cb87e702ca33844c789911312264c7218c6d118624ac29485890c4a26dc11884c70162063c88e904500d2296452b86e5042105960fc81970f2e02a4008811b0a1a16e4662898f1c8605920cbc41706b2083c1ac8341015204dc168851f0046004408d850d032e09e408b8d0f148e148c427441785a2075c3d086b50d76065a168c57703f30e9405481370046004408d850d0b72494c4c789891326390c63688c3125616240fc82d110c602f432680230152004408d91c505fe38bc5f89293205a48c444942d183f2193405481370022046c92989931256008c2dc898f18da390c8e28e2f048f3e7c5f88c5f1ee108c667d848483f302a4008811b026e008c28685b903f21eac9298989118616242c289931256263c6368e4312160b444278863022e0bec1e88231048d0b464378f9f17e23dc4851840318bd091e19c80f30a1a16e49298db7131e26244c988d71c8631b46b688c3125620cc2938b1f26924a442c28589098e48c41fb886f153a2a6c0c792d9114508c61ad8359032d07e697880a8826f02a42b592f10ad604dc3828dd5032f362405480110b7233144c789951c8620445da83a5254211c43ec8a4c826f0d6c63c856f020e2fcc72f813682cb149c0cb81f8822b1c9416240a98b72001c08a811b0bca3e0c054412d845a12d2095c5b91b66266a08ac51f0f563c2408b812d04d102a62f2850d0b7233141d2898f131237247218ba911860de416485850b1213641fd8c0111ba026c29683f71c05026e0588167028901060a38c0107f500fe0548a5f013600fc3fc8040807f059401f85df20b64e2204dc165025602449fe40418152297c2bb803f159e026c09581650cea1aec54a8041157208c4551881d150a3c24123872b022908c604d807d02c9045611681151f660de40d68b550c1102a601f812b152a02a4123872b14162f320b2c12b152a0b445518059007e282c39582470a1a010455c8ac10c5e026c35d8acf082e29cca408937083605941348a85045a08c40318c4906b60c1c6514165952a277452f8d4901be392c4798b1d16ce31ac21e8bfd02c9105e0958a9505a22a8c02c803f14161cac123850d00822ae404d86bb159e08b41188063189203cc1dd803f159e0d6419c8307264d0b460958059007e282c3958a95048e14341688e550ff2297a168ca730256016401f872b152a091c286804115722b0431793a105a2392c52f835b09e10b460208ab9040e2b040958059007e282c3958a95048e143456789dd05a223cc47c8ba916ce230c59888f10f9a16245cc819908360592168c09b0d7604ac9b58d48813704ac54a8041157200fc5678ac7013615ac3318ac100b21c0c59782d1048e1cac4ce948111ae2f545cc42d18386026e095809b007e2b3c784812d144508c64d0892b133a04ac54a81150c4a15dc88e8a5e845b24046368bb3133a348c294841b1241)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c06c8475154e1c041b2446d82362ab401c8a7b068e0b741b99363154e105475842dd940e1ed416e441182362ab401c8a7b068e058c81d8af115160d363e082dd90fa09d473342b39562046c556803914f6008455782491556096c1a3878f12fe38744f489831022272497184a105661c646a387590eb6063427e88290d6e26c2159c11b155a00e453d8af907620e44558824915560d1c3c7897f1c3a27a44c18811130224ac60a8b3f12f230643ee87b7056618b431e86490fc22a9c05685df0cae196441f841505ba2a2c9b18541062e039c52a81c91de2047c0ce86b685bb40d423a42b3807229ec6888b0a84b70084557803914f62ac412d803914f60f44245811b155a0d1c3c78983102225fc59f8aaf1392148415987191a8e063416e82fb0f020bfc18088750cfa19ec10e869313762a6216ec11b155a00e453d8aaf25c612841d78979183a0d1c4e4831d05ba2a2c733846c85bb0a4c4bc8c1d12ee40ec090886d0c5e08041a642b3955e00e453d848b0a422be415987e10916046c55683470f1e25e460e831d052639b401c8a7b155e4b8c2508981125625dc63589c90bbe0b7454c916f2182435c109886d0402116216ec5df02362ab401c8a7b07624b8c371834713920644616827b0f6e1b7492d9193082218b431e8a8b015a218c55390350a1e24c4657842c8567046c556803914f64b8c1a3878f130620444c0892b12ee31ac4bf8b3f1c3a25e45d989c905f61e043c182ff060221d459587dd0bbe1edc30281910c1a464c13d82dd15160acc5539349140622f4374868d14d219fc4b386211ed118164e48a990a921a340e086928a43046c55683470f1e260c4088981125625fc59f86e3007229ec4e487c10b460e1c43e82751cce2a2c64383650f020bfc43a8b2b09d6177c54c8b191bf61a4a1b2c11b155a00e453d887d04f60d1c1b2438780720e1c53d448b8dc62abc01c8a7b072214841ba83879a8e0c1c19143758722046c556803914f61f042d183470f1e25e45d9887d04f609d47338a8b062a0d961b286d90c5a4b4c3f0819115310d9601c8a7b1d2a0284599434d8c9e218a12dcaab04931cbc3f283750fb900860108ab0829721f436e86db00e234aa010c605074a1eac08d8aad007229ec1a3836912f22f7460e8ae70dc6052c5538dc115561cbc0108aa90c861a944b1830b00622e4434883d5088e13a403883868043046c556860506d225e45ee8ecd139233142de8aa72352018447182491132084c4678121068e37045558ae70b46260c4088c1d18320084317834d14d246b435f8a550ae6096c100865509162a641b28dc6891722cc2458c3d0ca30c0422c434d954e147c08d8aad068e081c5cc825b083e15941a646058f56046c55685ff8e561a1a2fbc4f515510e1e74a82b507120e1c0aa827b1e99153e33e86830c6a10fa29cc573048507ee38e81fa88bb13fc22e44eb901a2cac13d819082c3174c0b040218c96008469884ea8a4300e41e88a7a89eb00e4a428a7a89d700e453d44cf9b320e02121c2430a711266073835e85c70f244ac42dd84f618f473c42d7840e475a159c3071b8a0acc1c742d38a2e2322158c0c7067d052e2758bf4814309ec13a814b002e123c24c80a083371bbc0de416b889213d20a3c62f0a12258205ac387071e0ec400e4089860e0b4c16b8561070e0acc19f403985fa0e4c0cd836105621fa455883bd077e0eec08d8aad068e0da44bc8c1d063e336c4c0892b000a272401c83e305d60ba40448a690bbe051c3f08a990e3202d42a88b790f4902d608d8aad237627243158ae502e621ac16f88c9123214842e240398726066c1b082b10fd22ac41dd83691306204408d8aad068e0fc401c85df0c3a187c3f08719243102261f182e905b900e61b4897900720ac41b087e915620ef41df811b155a307466d81f7068e0bf41c9831f130620444bf8e1d1152066c4e483f102d607240448a69145615443af8e590dc602d4554863b0d3e19b205ac2fd14560d1c1c9831f0cfe1c7441b8885104617da044c3f1039229540b5864d139208ec3028aa901120a4c142875b06e21c1444740898aa21d7c3b0867f180221a4044403985620ef41df811b155a0d1c17e839306d225e460e831f19b62604495897f1c3a22a40cd89c9154e4634100820905ba05ac1f185510ec224c437386511106232486e80b500710b764e482bda1ae133a158c39302362ab41a38369130620441f582fd12f2307418f816b249e336c454836b056241b20cdc39305fa0d8408d8aad068e0b7455887e91882382479b8c0500820fac1f4927d09be20d41b48979183a22a418f85c120da071c0e490ca80830e4c17e88bb1172227c454831f06d641b415e819b0162059c02042dd95560d8417185df05b90b8e1718aaa86d3046c6538aac85c7046c55683470f2225e40028771155d051e2a185df14f60e4c08d8aad068e3cd46538b8b0bd225e44c185ff183a22a44088aab028e0eec1de854f0fc21c6417183f10c3a187c90c42e394f60ef408d8aad068e0bf41c98ca712f2307418f80cf0bfe2aac4c0892b17662e2c17582e907c629a417181631c161e945458357009e481a171caab02362ab44e48551037a18ac25991ba828f046c556834705fa0e4c18f8cdb1362493c1f4912305c6021444581470162431c1b4414786da) (ReplayFast.packedGroup 6 0x3c2404985c3002600346c0864b0c9204b43f18799000e3cd45ac80c101e64f841dd890715120d745e7412d9b02192432580131e120c1c6398adb0b463a1c0c580c703860e241d8812c838703cc0498f090b8600341dd83d1000e3cd44838bcf151104b656d8f090bae130476b83910026360432586490eaa0b346398e87031603cc65985a300a2024c31685c3001a0c1c05a80c10da61e743ee8479000e3cd421a81c31176249c2388f7b025a26da0e1c2cd1c8621346b6842721d6285433d418b95b60c1c3be817f15e23b5c2eb837706fa2d3419f86dd011208e20bdcbb5152103060098f09060e02d46a5827b0471028e5328a8d1512081c42440938ad614847848d81097e19242cb810d102611240518093079e05540f540a3814a33d430b401b8c9211f2009c3591d0a0c1c5fa817b0ff2062c00980f30036028c78480f715b637543cb80c1059a307c1ac800d060e070c1dd882f1daa0e2417b928f25c6246c23784730432132c05284930085070e0039233120e26744d08a9f153a24ac2da418b82f61fe400d80a301ee3c2479a8adb1baa1e5c00680c10a1a001c1668c1f06b20c1c19c83bb079e48cc73d81cd133a266c72188c703860864578891b043e14a42c480cf027a062a10fc5a5001908663e083af25c63a749478503091e11bc26541c38f56087c31e91ef0cd503de3f18ada8183028c0bd8f09060e001c1ac8e851a2a0b345488a8f0e3600343e489a310222684495899f1c3a267463689c106b22a243fc8b750182294407980f703920d140e28339220a18941dd864482f70d6418381c302f6086401f80a902f63c2439589c1001a0d8413c8a8f000e34541d644f1a31e0b121d6c3a5198a37246db89890e4a071c5d484f107c21f320bdc03f0152070c5468a910dca3c241ac872b0f5a263c6368d6d075a1fb4347817a875b00fc05481c3151a0f447838a8f0c5e0d6418383d1067203cc7838a8f1a82087460f8f09001a19f438c8b2b03224a4454441c3807e02a4784800d06b20c1c3c583a50e561ec44c78c6d0bda11b41e881c306720eb454445ed807e02a47848d150f8a3a0c01f80a9074a3c241ac872b0fda36dc0e48be714a116d600385a50bca0d643fc86c11aee18944db911d191a295a0b2c5a51f6626744d08e4318da24ac691841502c9148635481c31c5114760e083c507d513d6014802b0649122e08b8a8288db001c56644118b1e18742c641158f2225dc5d4802b0e9e0824100820713fa2c244bb8ba9022a218c3178ac328da2f4a08ac983102225dc5d48979183a14343f985190a36225424684ed107604545438393189e0c7c0e481c701c504562f28bd30f920454a3642439cce090a1ffc34723cd0e2e8828625024205cc1d1831e870f081c521825d063a05c449841938c4637b49778120824b0bac43a83f10326071c2a8812482370e4497183f10942071c0904039837a3792010c71d20f1003608d8aad001a2abc343811b155a0d1c0068aaf070e2a9c6e08aab007229ec01087c50fd627242df85bd0e0625e44bb8c0b17ba2ea40b78ae72352253c1e186e3024220841e58c1b0e4a1c6455483698c862c240188eed05ea1a943ba43178df218f4708400d82362ab41a3803914f600841b4897912fe25dc60c8c1d167e2ea44a784f5155223c4a1083fb110a0e2c317800d1206312c38c8aab0df60cdc18b82ff0402209c967826a866f192c68c43178042046c556836912ee00344e489791752253c27a8aa928420e2c31783471cba0b4c54c803914f60c1c21a88f107f62ecc60c833710c60c0424683f307ea043432d8b71062e1b3a19bc9c907fe123478280ac85a71a4c18082d2801b046c55684f515520e2c010836912ee2ea44a7942111e20fb44218981125631ac4bc8c1d18321eac4e4800d0f9a1f246df867908220cdc50e8a990fae02ea208c62f068e0bfc2a382011c4a4b3c86b83dd07f312c4440400d82362ab427a8aa9071600841b489771752253ca1088f107f625e41a385eb07f200240068d95195e14721fcc0210f8a3cd408d8aad09ea2aa41c5836912ee2ea44a7942111e20fb443983fb130620444bf8b3f12f2307460c834713920f9419b89b10f9616d41124337843a0da44bb8ba90236008427a8aa9284223c44a7803914f60eec1838a1d067e0cdc11d926487cb18bc1a392cf0a46082418087c707ba12341fa8c5287172a9c1c3c0390eaa29ea1c0c5010c4637b42e2432f8786253c312901d07c60f2c4ed82448263041c1838a330ac611449998fe3067e39c4098832f02aa3c721baccfd01e623ba1b7c82115ca3fba141c3c10f9e0f9460081bd05060dba1b2c3c11786473c79b42b38efe194c1c0425ba462107a010c5f7007229ec55883d11562046c556803914f6008455782491556096c1a3878f12fe38744f4898112562cfc4bc8c1913920acc74a838706ca0e841d183750e021c1c3848aa70c5e195c32c883f082a0c4c46483f90822145c28880ad15322a2c324844f16720b747a6854104f617641c544118c5e19641008657107a11d4216800f07f6217c09085ed24610d961c3811b155a00e453d824915560d1c3c7897f1c3a27a44c1881112ee31ac4e483650f060bfc1808b2b09d6177c54c85490a961a4c0e0819d07d50d961c3811b155a0d1c3c78979183a3064736841108da)) (q (ReplayFast.packedGroup 6 0x8c047805900ca0d640538e830fc6067a053c023011e01642e1800d0026045c0538a5315120d741a281ae814f004c08b83930046023c02c800d0b860bf403687f7014e2a444e08a8f14a226a454681c9068a068c3c2886110ca22944088b31167e249c18f887525b20af2053c023011e0194054829f007d0196009811700b200342e18d8900ca16940d787f7022239540538a4c82230194054803f0fc60164153406580b20034009806d1a1a36245448a5114ca083c032408f811e00340088157020903f684d8a88811f15ec3548013022e008c3c59139011e1694395835d14a20e4c07e818a811f008c89c857b0d5201b400981170f16023c5488a891eaa29441c981c901fa1894236892f05de47b2047d139004605f401f857b0b86004c08b86a905fa01b408887e3000e3cd46f48bcf1caa0f0409689b50f9a023c70c84c71315044689c80230d52075c08841af85fa3d14529411182fa00fc2bd85c30026045c3c58d8900da044445d83d90317062c236411187260bf4721889f0a4e04447e6831c80474bdc01140fd87823f0207bc013022e2a7452c946d207d008e0368013022e03f407b8a1b1eea03fc0828011001a1f8c01f802314da08ac1a189ff1565008e01f802300da03fc1ad81af1182105a0d7c5a90026045c66289891186264470e898f11ae144c88a858918ee05040a182fd10ca18d431b8459091a223c0d78d05042503de0df87f71b12014407e806d0026045c17e839303d6004400681cd0a2603dc4dc8a6d149a29bc53581c9034618bc68d8865103e286449588bb087a44141ed41eb80da004c08b80071e6e3efc1ec41cd837e362402880fd00da004c08b8011001a144c07b80a700ca2af43338ab4814f29643338a5680cb144c009811707261fdc0e48fd9034630cc50c88bb117e21ec44f8c6d125640dc5ba8035220a10ec2a580f51292029c03241bf80a203f40368013022e294c5338a9f07263f6445d80f7113e266454d40fd820a01b400981170022003489c8f4906121f8c01f890b004616a466284171312144c461911500260e940368117198a26544088471132624ac4c7889f1b120bf45a483351712358410483bd037d01b60e6806d01fa273c166803f002200342d4835b073a05f20e6d2f301fb004c08b8269000e0b3401f80a90026045c07e8005078222e44cd9125212e3cda07ecdeb00db01b497b80fc839700147be40fd820a4bcc036c2cd007e02a400981170f1601643958cc505fa00344c7889f147211b43f380fd14a20d140e58afb00da04420e5c2cd007e01643958013022e33144c7889f0f16003451c846d01fa15ac0be40fd8aee1f9c166803f0152004c08b8afb01fa440c54641c3802200320cfc013022e00fc39580a9072a33144ca881102fa3a146bb86bb1ef505f60548cc5132624ac52881c9004618920b0c3271a8d04de0e389ee825f271c2d3858a820b004c08240f78ae21ad412840cb8c8609ec01884bd1f9d028e1fb8136803b0ad46cf8d3080270c1c009801d0022067c0038f05199622bc8848bf50b924b14065815b04ea1fb48de8561071a3dd41dd80170722362c5f58fc10a99007600e92f7002500760518013003a1f8c503401d825e03dc0518a1102ca0f44183880d166605fc00e833f059e2c9411c412f81ee028c1e88013060e0584097416583120ee2097ce950c9609f45b140f781460f4407b812f1d2a4e7c0be8d5708c904be00980a3060e3c1407b83d1025e15c4244412f8aea371a078c8550241028e051803f01e204bc0098307059a4bdc2b8821704860ebc3848275055a09b417c412f814600fc00983070f1218ec09789850ae21ad451a40f1860e2d1c00992f701e2028c01f81650a4a05ee32581f482cb004c18381610f821c24325821b03e903c61838e3c816b0c1c78284bf0219028ea4287ab001a001c00980a3016a2cbc3f685a91eea424c73740c19b66249205ac013016a10ac3d580131c2e15c435d835b25f203c205ac0130f5602d418386bb1c2e4bdc2b88a1b25f212241e783cd1922005c282847f0eee13a438782f4816b004c00686e3197a3a8c4c48ba90de60c1c7828007004636bc3e68789011a0eec366838e81471eac009852f0f56521400986af085e26142b892f904a2412c283869c811326744d08c6d12564a444db4033886a23b2009c089007e028c0038013015229944e08f09001a1cac68a8343198a26244ca8ba91186204401980b503ee32ac548830f151902d60548a651b1e0e9454683332775028e044803f0152028c548801314ca083c6c78a8c81470f4415582788127323422d40899e12024c2e182cd002600343aa80c1290a02249b580b515be001c79a80a3152212146808a9e814701440b289c1151e2a24051899d185d05962d281650e36125a0b2c7c9186a059205ac0131b12014478485c3059a00341dd83d1000e3cd43e6899d1342390c426892b084e42e405a817b014605960b285a5136d02d638d817a81133c240448307016a1e22044c3cd011102d63628649002603049b5805101261c647849109290a1d54166800d047202d41dd83cf07a239a400b80071e6a139c3e8847b133a268c20a8cb31c8620443e083910c263dea05ac307067e3c241838de10169062e321873f039504b6493892318da2ea476287c9086a1152060c307164a) (ReplayFast.packedGroup 6 0x2ae2072c56901d63cc2065c00700661b8c0aa812d01ca2b2c5428a5f01963552072c011001a1b8c07282f2825b1cbc1dd87e10bbe00cc0aa8011001a04b4542848b1806293a096c0070e5e0eec3f08191055e177c01281550dc60bcc65e8163002200341df812d13ba2b2c55c8ac1032a297c31783531aa61e3491285a712fe26044c18b3f125620443148ce30242274c1e5412d80220034072d30b12f21e3402340cb92f2260c5ee8811141e26b202cc05905e5023661e86ed0a1a2a5202cc72f02aa32f401987870c96192402c86cb0ed60234306816a80b30044085860f02921f843be83bb01d203943958058811b1b3431686e302aa00943978017011a001c56583d71a66441a046c007002e1b34324864b0dc600943978011001a3a8c4c78c0b07ae04346998fa706821e3c55b894314e100ce65e872f02ae32f401987870c961924366808d1da500ce06580330dc60044006843702aa1b8c019872f165614c4062812d1bb21dac3b4802515722b045a1862f082a03d423d804f011104b61e8830704ae13bc19f8339002e08e41a083571db625c404440cb80661b8c0aa80250e5e368c065812d1d824b243f081b1036a0c1c5998b0906720e441a08ca71dbe25e455c948105c104b6397812d01971cbc3b48dd88067001c65e86e302aa00943978011001a2b2c55b8ea3131e31b40c080330c5a18bc55f80cb0d4a001c39789e31a5e2a82065c007004a2adc3978cbd00220604019862f157e18b459c86a30ed2032c64b80168303001c008800d0a26055c5504033997a1cbc0198157965613ac26d81908067001c0aa8acb0dc600447978f5105f60034751899312562624461898f18da0d8465e81630e5e2a844f1817d0b1204f405e83d11bb20e3c3b486cd00662afc3118549094610ec4704033800e278c5508acb00220034019869082ab1bec68487e5243a1bec124872f002206241d982a3053a0f4c92d8649196a4b1a012c6f90c7a3844397818102ae00941bf87e0804b060412480110e561f140aa89df004a18f439786f90db2120c00685df030f161464c890e830318f439786f90db2055c00886b10cda270c4a241558e5e05543f083d10e5e05543f08f390df218f40ab80ab2215055637c872f0c7a1b64008860d1d7e1ac44a24025800e18f439786f90db200440aa8a5d004a0d243f281c915963cbc0c081870eee1acc538834f074a24d48fb8db6830f001c37c872f0c7a0d243f28acb02ae0b1c0c887e107760e941a289348303004425b84e10ede062a012c63d0e5e1be436c8011030212dc270849f0d6200920c0c00713b218f439786f90db2120c32680110e9e0604565817d1e5e243c4628e111c86264c0cf8a9282ab001c4ec863d0e5e1be436c848302ae1934008874f02aa1ecc5498187032e0604565817d121e23147218993033f0a549ac41978e5e1be431e86d90d6200440cb41878d6200440c38197896e13840c5c025093d061e2b68777058e0a6417a804f08fe12042248ebe8303055c37c872f0fca4d6a0bec00700220034550851313c62b2c797858482af1be42be41558df20d2a0a8c3570d7e013c09c4047800e1f943978acb00223cbc52e80470392177c6dc4047800e004400687e116560eec0238a82825b3ddc59541178022003454a872b2305044608181a6820b093c129401d8c9619240aa801c81ff0ad40a840fd8db6028436c40f7800e4f12017c0070fe200ba07ac007220e2b2a05bd291154502a6324900f1659029e0038594814b06dc0d985a11e9e1df2049c34708d902460038acb15464e2418c408f84f60f346994089800e2b2c3a78a5f06a62a8c4ee8011001a144c0ca89390f22354c4bb8981130616ac2d38c6b125620444bd854b1cca00d431480f5086a0224560843b0072140467188e7079610b431b822304c60bfc41340898e6a1ce2032c57304a1016601f800d0482329c023c00714ba2b2c1a28fd6807f2a14343848a80472b3c5308569060e3f6c6ce81071b0213bc207802301ce1df476381550c2d008e18381ef0cca0cfa009c79108d9001e0098117004615ac6ea8269000e02a4032803e800f008c02c80070a422a3a003c023000e011c036c231032d011e003808900b2004c08b822b0726023c52c81c9068a4bdc98f8c27206d001e02c80230026001c023946d011e01b400993991176227c4b5805105aa40da023c02300da024497b8046811301640368013157a2a4497b808928e2001a044c02300da004c008823103f246945b08d7508a61144087803f014a053c517930880b3016497b80890cea061c009803f074a01b40118567274a004400685a91736263c4ca8d6d1022284c12c808f08e250bc31792af082a285c29f89f3164246040a7843522cd023e0118a1b0302119c6ce4089804625ac082806580ca008a02cc023002615ac6ea938d00b201963f182f280b329941a1806d002600fc10781e88047004c011808f00b2170c032808906661fe468340898046023c0328013022e02242d687f904d1022604480650226004c011808f00b2170c71787f91a1d0226054803f0046023c02c800d00da019407f8013022e1e2c3fb808926be11b2044c5a501263cda032c0230026045c0478059001a170c17e878b00ca001c79a80fd1e6e03dc2d2899d13420224432892b172618bc05b89b680cb))) (q (q (ReplayFast.packedGroup 6 0x397453e4033800e00cc5658a930b72004423680390bbe179400680470e3232441c2823307760e946784047800e00445658a93006600e423685e5001a177c023898f1c8601c40038acb1506004413492a116f22972038c08d166a0224038843302ca2f2c15a8388811b192c19b8f1104fa0c34776815308c20e32038cb35011210cc0b28bcb056a01c2044c1530152056a038cbeb10ce2f2c0528016808f001c5658ce1152500e60038a930b720044236874f1f06122c01c894f0f921f341bc83bb060e011c042802507f6222c4ab872900e2017c13583a5000e16e44ec87b11b6e263c4c489930392390c4958a5d24624aec2938a7108d619ca038c0071f06122c18387cd0776032c4ec8121074e1ec46db898f132607241f0887b1256297408392bb067e29c410e832e808f030480e4039800e04ac5494033800e2b2c549801108da2a844f183a5003500964a783790795006e28585b90f6236dc4c78989039207047218c6d17522b4c294854b21820de40344011800e1d3c3e28011001a00940aa8071003600cc39589df008e02244ec8acb156e2afc55089e3152602340658097082a00e4691408980221cac006868715462a54044878d0d7e013c272408d800e1f144ef80110e5600343a789d915962adc55f8aa113c62a4c04b80cb0d7e00e49ac841b011a249c4928c6d17ba231c5ba91cd041605f2046c00713b2188c67d84f714ba02cc027890102ba11ea01cc8f31766390c6358925131e2dd431191cd0071011e00380110e56011c4ec8acb156e2a4c1948a70808f0044006878d12f225fc4bb898118322ecc4638bed167e31ac49589a50bfe2ae4551893915822a5408b8a73067a00d45ba8129206a428c1a8843b0dad00ce038801b00660554012872f00220034023864927f61b64241840d014602dc2d4801113d600343a789dd1582023404486bf05b502de008800d0d0e2a8c49c8513030d028e32486d9090604b2023c007003601c40198155004a1cbc008800d0e9e011c05b80a315963cbc0728337018a0f4411c898c81470044006878d12f2260460c88c702ae24ac4d28361066e02b40698de315722a8c49c94810c4a18bc28985850b12196c0e380a281a7004400689eb01ba023205bc011001a00940aa80710036011c3a780b701a6001c56589e3074a29747978a2c816f001c008800d004a0554038801b008e1cbc05b8acb156e2a841d28f2f0c5e144c3d8898f10ca0bf424583570d7e013c2b98139165502de008800d02aa006c3c6897718d602dc4f59291009e15cc079814f06ae06a206ec0110b52003205bc01102aa006c019872f009e15cc06e86d90c96039c05b40dd8d7e037425c85d481bb127c27482a0816f15cc0278011001a14f429f842b0bb6060c09a80f30d0e02da069c0d30b520222069c0d312724e3a069c0d3138a2a6c529878d0392354c5f0898112de178c1d483a7125600e431540d38a2617846a989b514ae18bc3c6809712f205b498540cb875213ca04bc6ef26162dec4928f6c811f3d0428980b9214622344628588811b1e344bb8c6b16ea144c4c1881112fe2cfc5f6897918322ae453985ab0b4e00d4948862f06a210ec61e80b90dae1aac0ce8e1f1101011e0038abf12ea2b0200dc08d008e006c0388155004a1d3c11d8011001a01244ee8a8515722b0417e83930c5e0d1c736878f12f2260c60c8c1d115223245b48811259e336c286851b04021fcc2168887112a20d486e8c4f039245b2024c1491939011e003801b00e205540128011001a1d3c5658ab71e5e02340238048811b006c3978b2b011e0642023c00700360bcc02389ed1fb501260038a83198a264c495898f1c86262455f862f13b22a4c2868b7914ba0cf404f852724a2072467d841b01ba034c024862b0bc6239c01c83cb085a099418181ff0446209a00dc03302aa1cbc008801b012e0234065827b0295032e012815501960396003803f198a263c44f8c0b194e2adc9018a82807f001c01f40cb800e0044006802502aa16a401fc03f159502361eb801b8e5e06443f0801b0892096200dc1910e5e1f840388563065a0cc43c4864b003501ce078814480e300cc03980310e5e0cdc185864302aa00444b186a51e2a0ed42238ec109d201c407f407380660c2c241872f0c861b6c0aa80250022032c2ab82cf00e613a44e586a701ca02340964157983a43ec0a4cbdd002231c4006412d800e00445658f2f02fa1ff466240e5832249ec3f040cb800e190c0aa8025002249140468acb156e2a0c797941914e10236008800d12ea00fa02cccc912f100fe5428ab91f4629ca019c0110dfe00cc01f84910ed212f44aa855716b500fe0198cbd02c61b8c0aa80250022003401f8059011a032c5428ab9154624e45608a5f0112144c317878d1686354c5399225187a25dc2d3830518d640b43d140cb886e02360038acb15063cbc52e89e3072a28b202cc0070022003401281550dc600cc01f811300b227645658ab715062afc7978aa113c63a8c1ca862f0a264c2c6db898f131221940f0890103820c147618f4101f610ec276884480b310dc5428ab915462b04289862f257d00fe0038033197a1b8c0aa802500b2032c01f8abf000e00cc5418025156e1b8c51b8b7914e100fe008810705521e2417d814f01ca1cac01f8011001a0d1c606808d0c5e) (ReplayFast.packedGroup 6 0x2c14c82ee80df0d1c3c88979183a008c4bb8ba91152086403793d118d62604495897f167e1eac3e687c926ce1c64075946d0b3a18bc37d83330f921c6c3e683790a3e3cdc1e28a79282e02541f681130ae6210c05d853d05a6074407340eb964a053c05ac1f90691025679b8025149e239c48b81c9220a0e02037c5df28ca08b41e0940a80471eac037846d002a02d40c5856500464b8c089839d01d6168c73385d31aa627cc2ef82b504ea0cd404a8c9081d701bc23680b503164b8c2b290b70f8214f41b1841508461b8c074829506ed02d603780931576004c4bb8c6b154a0e74289803506fa0c1ca428ac316ea10ec3178093002626044958979118e25dc00a874f13c2365443181cf060203ac2468a6111d207241c292a280df01bc0c5856525c6281c05b86fb06a609d40ce80b5187501be03780470182025c0ab8a07073a02dc11985130df606144ce899b134631b48d588c710220c1ca4280710c5e073c07582c7011225ec7788ec507860b4a0e7ca070b46399c3db858904ea04f41c64185940e02dc37d87cd0f9236bc1dd8719060e0d3476a92e307621edc29c8185048501be1a38bc3073a17940e7818b25c615945e987c907761c6416e80eb00dd0cd613a818b16964b1c3249089047d073e1ce8233140e0cd405b80eb00de1bec3e092e3076206162158507039e06142a0400b80160ff43fa42998c5e0b4a075c573053214f497180eb06c50e9e0a98388873b086450380b70df61f040fa92e2872b04040444055a21201543c443858b4e25ba16fc625220a0b7a19ac2191cce0ebc1a38bc322622f4c38c83bb05b907d60fa800d03730cd40ac8c9082cb0d5c0b241858f820ec49718fb70a6a46042b084cb091e005c1e781b880df14f47db806f030a0ebc69c824280df33645cf806f04850e0e5d1865e86c70d8c05b87be86c70d8c3e0437f8c460df62f085e515490dde55d8b4315850d9e500854086bf068470d435d8bca306a1adc67103ee2dba1acc5e707f50d4e03a8e670a7a06143e0434f8c1e0644509856528d215e4a2482428693108c20942df8b8a0b7c48c41878416061a19ac15306663c440ad433383f2192436c433184f61d1c36d432f8fe645dc22c432d8e46186a194cecd0b7e225a17bc6430e820bda18cc3190db10c9e36c8eed063307d403a40d581820f2c0a580d50241097e28985a5208a14a4079825e861f18bc038430d8c5e1c6c7d8404f809e1ae466e430982a608b2182c1f5030d0c0e216893085f31c6492d41f38e3207ca17bc20b0db10bd60a9800c85df144c7d98379035a49345aa84e285b70d1404440658d721b1c027806482d702940b58c1a859f4b8c1c44279930e1df2003c14f000e27da138c5651b3a111464a42598f8236ac2a0415582aa3f6a0c7c7e516a609c4700411d831e09e2021c63b0d420b3c2c8822f023a19ac3a4840716be09640a78043067d0b5697087bd042e4b8a167c6411c990b3631f84290cd50b1e1c883a50f820292154c5a31caa179410f82a8857712b425984b11db22bd2156cba915a60092155c7830bca33bc3e442a9842e01d2153c94f180a0fea107c0c107f6052c0de8201211d07fe10781ff002d0a8e08788ee85433e544cc80890202034a14fc187281e003214cc573181d0a563239434808b071c0e0804484fb10ec20d89fa8463072452d418f84b21d24118818e84f308c48ce87e122820e0c00b426f9546029458c8a9484db1344289844111aa236446e884701f6428c7c5858684a3169c128426b89520704310861f07f60d9c2c241938e3e1c7444783cb119a096c75886e90ea2064a132ca130316159425f8ec125c6090c384834c84c7070c509818b0aca096412187e10e120644a34826f047e192436d4257839201a2125c7e504961dc2129c66b0ce21ae44b942518b5620a2127c50d23b2494a0f6c5e103d907ae2f581ea83d317d40f4400385fe000a065c5bf019506fe39881be81fb0cdc07e42498fca1a62123c57b0c2d09062bd85d6847f15ec24f42338af61842006c59f001908b62cd800c82b7056c006422b8b8e0032111c5cb0019087e2e7800c829b0534006415382a600320acc159001908662e4800c842f1734006420f8c0e0032105c49b001907fe301800c83f3127400641f5892a00320f6c5a5048d07ae38d861483d3144c1164027804e2052001c0031169075e8d0883c839b11dc24540398072122a08cc50d023106fe31e8a1e836b0d1c63341b380520aea0d8c14f164d06be1fa845e800300044b241a9805a10620d3c02d11f5068e0168892833f1924227419d860e371200fc737003d065e35f81ec814309f4050418b8ba2464a0b6c34701a5059602786ad02d9019e95d806702c9061e2cc800c83031684006416d845e057c63d823f24f239ca0b5c3470149059608383570675058e083840482772b1c09d80a4800f001c24c415d800e1b220abc00713c5055600389ec8297001c35e4149800e244a099c007026503b600380ec8273001c9f34135800e4c0a095c00727d904a600393d6822f001c4c640f1800e4f62043c007010d039600390ae81bb001c1af40d3800e29c2060c00713b102de00387ee8167001c56240a9800e1faa052c0071595028e00387f0812f001c550408d800e2a4a044c00714b901c60038abe808f001c55b403994fe)) (q (ReplayFast.packedGroup 6 0x1a4c1de8fb8812732241c982fd139a4afc43a851b015e1fcc04983ed05260082057c5131536074c0ea868106e210d42c185811b3a27c2049c48d085a0494093408387260bf460e88a916d2232466d831f20da0dac28d8583027e16040ea8d5309da20ec91c403985fa1fcc40388870732084a011c0c3068e007400381c30a3e00443c7897912ee260460c8c1d115231ac49589a500460bf41c980e707fe0c7c319862f157a40dc0498143256e02bc8368a5925220eec1ab886f1e5a110a011c007038600741a380c300221e3c4bc8c19134a2604495897718d625fc59f8a7f1502008c3c7897914fe18bc464851314f200e4100856506a900e653f862f0f1e25e446485130a362da460c8c1d134a25fc59f800f091a10b446c8871070e00e41128083087e0b0201cc51314fe00e4481871d087d008e0088a810386147c17d82ff06023c140648a790bc200d494880130045039e1c9918d05fa070c28f8c1d11920ffc66d831f0a36146410087f309da20ec0738791112a0e4c4c08983125620446448c4f07d60ef41f685e3057903260e1818b0aca284c064823f04861c241a794690aba042c00b40c99426070c0c5823f0aca192c3c481f101921b8421a85ba81cf071c2fd40c3868e007400381c30cea030c4e68a7d05fa0e4c0368a9b0f22144c2f0897912ee30744648c6b19b60c7c0ec80352182100429986388187001c1a3801d00da1e444bc8c1d018a190c39f81c30186144c592805514f20e7c83840c380da190c39f81c30a3e03143c8897912fe25dc4c08c19183a22a45f68c6b12564f4406181b501ce0bf41c981e11332232418f8093015e4a445338b2500aa0e7a049c631100a14cc41a888b01264372073c73f038629e401a8435164a22741cf821d0ed9030e00881c315022a7c4cc803514de02b621a822f1139024e403856f22d90076003801d0316159450992e31d82281c13284bf0fa6351c2ad844501fd01be183811c803b001c00e806f06820d146a0830707a21e2404481ef0ae63b54121406f803a055c00392dd0166025c02380c106c2070c3e2948500e218bc03788b9120224944a08f4116ea03cc18383d1018a442419f8339043a08e41ab867d01121c7c0e4897b01261892037c00725ba007404b9485008e01c43178157016603040e18c19183a0c1c1e891091e0a3b540568e670a72022403785470402198a037c1c90c5e144c28f92d900de10ec01a8d27120a2424636871f167e20444938c5101ce07148828bf9037a498a037c42d091a01bc4938c6d1ada3d044bd80f3111e404419f406f9196096c0e291050bf900760038347003a01bc54d9485153a21bc06140e78dc63562061d2dd153e1e444bc8c1d183206d44e289811256070c28f830707a2442476a8e670a72294c0e283850426210c46780e711922da406187f281d708041ee40e783921e444c08c1512f2231c28f878301ae105440785410b1e033c345811e81af1e444c18811130224ac4bc8c1907ba195c189868c8187080412d83dc8177189431184c709fe0112049c2510d6e0fba039c79112ee31ac2a4843b130620444c0892b12f230640c9835f0382089a037c06f000e0d1c00e81c30f2225dc635929101e6144c2a4897f167e25e4463948500e62acc5ba843b060e0f443c4833f2212073c76a862d043a14e4464867d14ae0bfc38f800080e7001ca4283470f2225e460c89a500de00740e1897718d64a4407985130a92260449588c7183a0d8428f8d95060e0f4419f9109039e3c1476a821d015a14e40398b7508761e54481848d085a07ec2d5893080e7144c2a48a2714b2004c0da858f12f615bc039406f868e1e444bb8c6b000e070c00e8981125625e400992dd156a27540e185130a9230641b0851f1b2a521455e862f087630f418080d7085a169c0908209076d007600385df060e0f445958789003a351a029c3a31261008e5ba843b06061e52009c1c70b56324a003c023000e2aec0848093150e0e4c0098979183a0c7c067846d19b6005402985650a7a045410c40538212024c5438393002625e460e831f019e11b41ff8cdb130620444c0892b002a1d3c9e9823b154a0454644839313c2147c3d582190a7a15cc53081c92246337c16f8c4f077a17a42aa40078046001c023848b078201bc02985e50f9a26744d1889f1022266489280d3012b2de4044405380de1594003802309160f0402382190a7a033c14f820b012a177c3e6899d113e266470380d30112014c0334095843242dc21185650a7a062c116813d2746030c2ec814d12da192c13982f880df001c011848b07260f0417e804702ae025c1348f371f82266c04488a9025204f40378e190c5e01c40af8b2480df15cc10c800d045a082c2ee860b035614ea003c3471786008c03780950bca0d1c3e687c91e6e253c9b3871900a229fc8c791090f1e25e44bf8c19183a2cfc00385a31aa6293c5bc82711e8e38ea003d1090aca42dc29e8423019e001c4098547047610d426c4051970e3694226906b2656043c13b8cd7048e043402890ac812b02540378347178607fc2ef8219216e108c2b2853d0f9a0eec409805301d644242ac9347000d025603782190aca14f41168a331f6d01be1a380230f2225e44bb8c1d175231ac0378bd322624f449b382c30f8e231c79b82c914f200d42898b551b2a) (q (ReplayFast.packedGroup 6 0x25dc5d4897f167e2a4455a8abd183618bc5d38c1d1766306465787cb28421a5433983e526923d7c344402d800e005401083470f1e25e460c89a512ee2ea4846802d0e36062c559402d802a0084003908d068e1e3c4bc8c19134a260c4088977175202dc55a8abd0ff600b479b8a8100772b6c10f821725c63b5a016c7270e4a17c43e38caf1362148c2af4021816e0084015c69f054900866208015025200ac016803b068e1e444c08c151c1229f43218e0d060e04340ff827b0e860082086c13106ea295a01dc129021a00543c68979183230741a380290f1a0d1c0c58978805b00540158129021a00b49c387c8805b00541a381ce805704a40868675016e00543c689791302260c60e88a9182a24ac40883470076150c01589cd005a07140c982e907420fc40e490ec838b1c84012402d8e46177c2f887c7065a0dd44428a5702be04c453e402b8f1a26044958979183a3064391872103a61ba437387510c020cb40e28029805a00a4015929683a71e344bc8c192342062a01dc6430e32073c54d93871e6e29f45a583070076024c10f83b102a60bd433087c2839f1e344bc8bb30356062a0e2c0450c3218aa0d5cbf1138904a60868643002a001c0948801033a0d1c3c7835d12fe38740d586e300620bdc0ff82a3002d06ae69281aa833b33fc5444129800e2a340868015033a04a43c641ab925a2992094c71912fe2fb4321892d0252299410e83510215067639187210e3227043218a890f1a17ac4bc897f1302306460e8e1d125631d45328cab036a06743738751008a18a20cece5909fe39d401288ca821b31043218015021a382457b410d800e2a4400a8719021a06720cfc333115d04363218129186e113411b823520d6296c6fb81ff0ac64334087810d033e005a0cec719000e2a444ea80150f560b2c54f93950f1a06744bf897713020aec5f68c6b12563e7c81a8347086a22048418293051e0874117824514dd067638c8a91156a275433a878d12f225fc4bb898118322ecc5f68c6b12563d7c7cf8b55206a10d4841821d045e29bc1a8882d037a23542044193a06a04842db9120831f193497085a308b5062e60c8c1d036a2ecc621894f242e32bc1fd855f0ce64d220c2d2e105aa087c5f4415f85fa0e4c8bf8cda82ab0fb41fd88c7183a30646ca83ff07ca13640058054829b14342d892da807714343c885f51b7e25e44bb8b19118e2ea462e90130f9a310c01d41418bf2135c2c24129889a420a093c3450686047c044412587f60f2c0de8931083a3ac208fc16501a5047625884b31a4504560ee822480a71e3c4bc8c1d18320f2c1c38a1d1c4a014c930403b8792002c01d410b94ca32ac8eb40ff8b82382206ac82912621d6a063c50d1ec1024e578831880430f3473c401d87f6036424640078042070c00e8007031e1c0431e842f04a61b6c6a38f1305b21b1c92e874703ca1f540fb871901a60d0c0c6809309160e4c07f80970a26055c05982eb13ea120c0388bf5222e09640a782150b460fcc1408585121e244448a889f1ada387440891af064a19ec8338875224e10f406a4021803a11b400387011e2618f405b802109160bf41c983c1018e342c4cd88a906d6098436f86db18c21d8c166866b086208fa063c021000e18f4380821906e60cac1b340218eaa001a00ec01d0f8a0d1c0038021085e1b1c0c787010c7a497416c825303ee1b6c3c787191a8e25e44bf8983031a307470e8bed10224f4466d8a7f1502298c1758d251ed2091427e82210d6e19a2010c01d068e001c38a842f0d8e1c0431e83310042497416c82531a8e1f540f28093860e4b7a010c63d1696399c31e87010f820e4497184310a82033c1ad401d800e00743858021085e0d2c4fc82590b4608349e98269050e354c5274021800e00743858021068e1c542178e110d620d2c4fc87870c7e19043c88979183a154c733820d0f6e0a6c06e8a31071a49d4063833a80ab0bfc32840218d8e001a00ec007016e3c4a003c00700220084023805500e218bc003801d09160e4c17e81c3018202cc0858343068a034c0448155012e055c28988c9111a2194430894112ba23144558b31222a030c96c8093077a0b0438f8cbf025210ec8178806812718bc28988c91282024a085c02101660154003801d0916011c0e180af01ff44242b282630af234846a340c382824d82057c0710c5e0e4c17e80c1012e055c28988c9111a218445c8941118a2cc464480e7222a4b64049c55101261b9c49881bd0796223c21e8c52812718bc44688c5119225744a09165107e1d841288829094a161202ac0070042007402a83430126034a02ac00700220084003801d018621e402380b300da1cfc32180c5015e024c06991d7043a0152049c22f012502be33a8207015d039e1de91688193075c1fd40c38cea001c010801d0916011c60e8999015f021c049c06d0e7e190c062805580aa2272011c26108ad008600e80070386147c3d583470186008c53e8ab305fa0e4c0088ab50f1e39b44bc897f12ee26044c18c1d11522da470e8b3f18d624ac4088cdb1912024c057828b19c60a4c14283bd039200841b8836d107645b2057c62d19b6033c1c989cd038602bc3c4814f01924adc52b8569020e3cc2064c1d900ee003c24682eb12a2223c3ad91270ded02be0ec89cd1536178401a90c100ee) (ReplayFast.packedGroup 6 0x3c454789a9231e13c461e8837037a0c0404c83a102aa0b949b740f1860e0eec3c88981125625dc5d4897f17da1d3c33a8b0900620b8c5328cab099a2b4c610801715120f8c0878b13048902f62f2850d12f225dc4c085371766231c5d488031256022c293858506f2463c1fb8a0c817316942f2850d12ee14dc5d4803b100502de0d885dc8137008405b8bf5013618f437d814f066607e439986df2876079c0bc8763170502de0108007017211b404680470136122c1e082fd1f2a022405e80b70686034c58480710f9a18bc4ce8b79026902de04d848b07260bf423683c1016e01c43e6862f133a266c4d18e43113e21944548811033a493c18e8511115902f605c846d0042026c24583c1000e02347ca80890bbe41540ab40b7813602dc24540b98042026c3a780070f5602e44f08a9715762a1c05b878d158625e460c8bb3183a0d1c9e9810907fe40ec1c9831f08d2036423a88811ebe2de44ef40b98042026c00380b907824d9c1e183c5137a29dc1a38791017a25e453f8bb3183a02560ce862f0f2225dc5d4897f167e25e460c8509195e02541f6855f00aa082465240b98042026c05c80f1068e1e344bc8977183a22a45d480f9173a0a9c442815e81f31e344c1881112ee2ea44bc8a7d137a148c4d88caf180a253ca10855e81e302e4010809b068e1e444bc8977183a22a45d480bd14fe0e4c07f8f36817b1bec396819e8173008404d800714ee02dc547878d12f225dc64d8c1d11522ea42f785f128420214445815e816f2c24134409b8df606e404d821703e9026e2b0830725c60e241c683cf04ea005c03a820b043e0bd204ac62f0f2225dc5d4897911e232bc61e867307f5024e495833c811716dc12a407994ee179479e403b8b4a17945e984f105923004016892512f237d4312402d8a1a2ecc46385290136460a015c94f119208f405c82570c5100860038015016e0084059808d005a00ac380863d17061eec01d8185075e4b8c28685e505522d3426287c9031e02244d7808b16f2025a01dc0b70056008446980f0805700840158071005a001c04680b30182005402380930076169428687c9061a26744cd899f055602f446b8e431ada2f544638e1d189631542968585205e4b640ee814102ce0ff44f2403b80f20084003808d002a00ec24580f107823e5404a403b816e00ea049c02b0042011c038802d000e023405980150bbe17942f785f10126122c07c810d043e0c22086d2e3016e3b5a07cc2170609024e31783c11c120bf41c9899d1336267c43288d7113e35b44548e1d0a1e144496c8c4b06d640bc15c820e80f300840158071008e18bc0168007011a02cc0608015012e055c2858d27087610f485d8c2903d6122c46b8c6d1ada4b6425a8c4b01e608741838079133e26844d18e1d1256204407c936d012503e61e283c30249024e0f58c6d096a142c7218f5f11ae4b646b6862f0126070430080f907de1d5c23a40939052228c1f7875f0c422c7a03ccb151ace0492015c0b7005607144ce8e430042011c33a802d000e0234059801500f216948e2810d023101e60e2899d113e00840238007011a02dc03c803b002a122c1e082a080f301e40e289a112562674636899b0042011c003808d002a025c81a850b096a46ac0498131078204a424541318a1622a40608129091641b47bf90a321d218c44d9412991fe1d040ac8139060e074a049c6430042005409483bb0782122c183809282530084003808d0cea07340e2899d008e02cc0e7801480f3008400a85e502ae04c4094402d816e1c6403c802c838b00b400a81c50f91074e1c4838f25c61b5410b800c838b00b400a87cb0263008400a85e5016e0f0401d848a8233023428685e51336231c2c29183133a390c4d0892b18da267c06080970232031c19e837f1d8a189429384c7214620a4201826b144e21941e181de805b00840238007011a02cc05b80150e321c6c390872300e2190c0e6802d0262267472181d507760f041e2848b060e024c0e981c483ab390c00a802100e2001c04680b3039e04a40e9d1c50219073e43d8071012e279c21a9083043a0b5c04341cd824e01c2098c015016e0084003808d005a008405980150e3601c432187230e421c64003808d02620eec1e083c509160c1c04985a5038a143472a810c838b02342d280970a1639540f4860881272d2c04983b1074d04c63e680148253001c010808d016e00ec2458f95021b41ac044402d81661c6c03881570bca1f1c01d848b01e23e541ca4021816e00b403c8719000e0d1c3c78983102225dc5d48979183a2ecc38087bb0b462e0c0c483910c7a008400a851d06ba38240c28801150226f41d9819d05020a7463088d30e9a07341578551243101e638087bb1706062431e86db0db20a745a68074805b008400a8007068e1e3c4bc8c19134a00b4086807902522acc60d878f0be217bc4bc8bb3183a06744c1881112ee2ea44bf8e1d0f9650840c98130833b076c9a441938b6e13fc90c41319afe20a49e483a10cdd04a6003801500420d1c016810d00f21e3c4bc8c19134a25dc5d4818a80f30d1c3c78979183226944c18811130230544bb8ba912fe2cfc70e8c1d151a2a3c0ce902f036a315421a8c1b0bbe17bc2f8856301e6041c52881c919da048c414807907860fba086c78f12f230644d289831022))))) (q (q (q (ReplayFast.packedGroup 6 0x122c03c8b2b0bbe064431182af09fe1adc32e80ba80f30bec38c92b9043a26ec6a3406f83861694263833d0182025c0ab80af1a7e42ec9488f710916022407984ff060e0f4419c833f10520d5c10e80d3040e0912034c003000e070c0078047004202cc038862f011a169428680c118322ecc60e92d9029a031c58f852704261ee43b2841b034e0154371831d03a20e441c9848b060e0f44599880d064602841308d470db2078c324821d05610086001800f00420d0c1a2816d011209240b240218006003c003802100730044001402183860234023802110f222e4492806d012e055c85d80b30b4a131c19e80c1012e055c69f8f710c4a022427f813702ca034c103824d004e091402583cb24be205c1d081bc805b03841d1919e804302cc33a81c30b4a143402380c1176630740a680c7238a2c7c29380890eca106c0b280d313320bac3ff848b102e210446a806f0096025c0ab824d10ee21fc635892b067a131c07d9112801f000c1a38021007200b4008800f0f2101362d284c70a1a149c2f09291205a022c0348cbf0345003e4bf8e1d038625e45d98b7315662604495833d0b4a321c2868527156a131c007898310222cfc03c804c801f18d431b848d001e223c4688f9a80f3070c5d991c514ae169428687c511924afc17d831514fa21d41e886b72576164a026c979176614342d28527029a2604495897718d6231c54d80ff0bc22f5c81692bf011623842c2402d80720d1c00181c30f2225e45d9814d0a1a26044958c1d0b4a4bf419e8c870a4e1d9466d802d07fe03e2016cbb30a1a1694293841b018e05345b988c700aa00b442c88df0bc60b4201cc007068e00843c88983102226044958c1512fe2cfc70e89791152307400181c30f8a2a344d48a8f00fe1e0c4ef851b0a320ffc1258a91009a00e40e385ab13620e8c31284c710ea0c742c180790d6e080444290dc809b27040e1818d0bce07040618d47071629dc2758717085900e60038003038627043e289df183a1e0c1ff85191152013453b8cdb01060ef41008697007213e41f6404d800e000c1258a91138202040de804c80ff000c008800700422a3c4d483470f22260c4088981125625fc59f800303861f14548807f038e16ac4d883a30c4a131c43a85e7257e1ada03fc00700060d1c010807f0f210206250902f25c61c64275404d87a20c1c40b888f257208746a0833f01e6041c52880dd0392048c11d804c80ff25e44bf8e1d12ee31ac4c0892b15222a340e18c1913822a3c60e81b501362a244d489831022231c6ca80b911924afc18080c9031a01fc04085e70382351c06b910509d604841c8842d07d60fdc3fa40c992f236544c0892b12fe387460c810b0dce13e44f480c88217260c408897f167e25e44638121037a2154216888f028a4ae4629843907fa20a41e58411057e0fba04dcc1d18322a340da8a8f135227040e185e1006a004c039843b205e084c02a809a80430d1c00181c3000e19d4086810b02321e4497e897912ee260406f8bb3118e31ac4958a57067a008454d81010d090466085800700060044086873f0c86070c1a3879112f22ecc4c0892b12ee31ac4638c1d183204640da80f98f2225e45d9814d183203e46ca8c3d0602069c26741198cea070c19e8c7500421a1454f410b800e042c546410d8f8a01b44ef410b800e0d1c001810b00222a42085c79112ee31ac4bf8bed0386042c44e8435006a01b4544410b843a08bc08541098b4a131c29385e1006a40b4045842081ff2604495897718d625e45d981ed153503e63c0879112f230745d980c707fe365431880f183660acc19040b993524afc53b409b93522322049ce4302ed01e62f1835880d7000c0e18007011a169428680c10c4a131c0dd8137006e243c4af85850eb6120c0f940379c8631b412f40218b4a149c29485e1006a4a447b88b05205a09b2001c0070042026c001808d0b4a11b42f28037008e01ac2f28d0b00f2122a035c63d0a1a1bec4ce899b1c86231c2938585082a120c33586b300d501e631e86fb0f921f3438c83bb017203c201bc50d08da03043a78037091609a468582fd1612266c18788c8806f16942f28361060e00dc4cd89a1012600b201bc3610b4a14342f282c906f21f3401688b9124a40743128623004a0f8c11e805f018e23cc01b83e1023500b65d98b1f0059000e1a3809b00421bec003879112f22ecc0018a970a1a1694293841500f218f4358866a80f30d1c3c8897917662a5c8e28a610a1a169429392fd01b205344c0892b067a27844bf8b3f17da307460c8abb018e209420d8cdb150e01e4016cbb30a1a149c20d8d95136600b203cca97068e4bf406c89e106fa178ca428b7915861b5c53a4003800e0d1c3c889771752026c01086fb0e9e000c31e85e517a61f241dd8719017203c403c80bd8b4a02f2078c30701fa0b3a05cc63d0e19000e1a3879112ee2ea42f287c906f22f4c4c0892b12f2231c60e874f0592342c05c8a8d000640746a98625058a0b8c0e383df180220dc31780f10f0648e418f40f18b12130c61e40038e9e1e444bb8ba91a1602e454689c10bca26044958979118e30742d585a701e21e0c2c0857f07fe04bc0de8003187e0b12078c5a70b561e444bb8ba91a161d3c05c8a77151a270416485e50f920de45e98983102225fc59f8979183a) (ReplayFast.packedGroup 6 0x233c73a4069800612bc25285850bea01f4551403f807e016602c878e807f000c4ee8ac729021e3c01f897912fe26044c18361183230744638bed1256204403c806b00d2071c01c8dd680f3017425884b3094e196c94b877f0c6618c4839858d10b202c422c406b800629cc37182811c3e20b410d83bb043a05ec321872d21064a2c08b406980062774440403982e605d419240018006000401c804700d204ac0598003014a02340e185af00e218bc37292af0f5a263c46b8e4317fe209400180a5038649440464069800600e402380a5000202cc372808d0b721eb44c78e4300d2070c8e280891b1e047a034c003007202340528047000202cc1d287a91b1e02240698101003501861d58209236500e6001800100722a3454a9357152100e6001894b068e00e41a380030002029c4c0892b12ee2ea44bc8ac713ba01840e1818b0029018665788c7183a2ecc60c850d0b4a4bf40a680c7098e321c70a8969104a106c71191af08b20e5c42c88df05a1000600180010065006e001846d014a055c00d809680731e444bc8bb3183a2f748d48061183200a401c40618f0201aa000c3470006000454a8a8d13821e444bc8977181600445ee8ba9152e46a46798ecd037a253c2a283c3006e20841fd8c63151d0006001894b00221e444bc8c1d17ba2ecc000806100061e444bb8ba912f230745d989dd159e2b04a10894f012900063c88979183a2f745d98001235201f40d580790f2225e45d9807d03561e0401c4001800619d43c88981182a25e460e8bb313ba01fc0348001047604044048a5e80ff1e444c0892b12f22ecc4bb874f0f021e0c7af807d00062b3c6358ba927122a8c031837918ba00aa030d1a900c22e2403cc06b007101863c889790f021e0c030406b8efe18cc035400180062b3c3c8897718d62ea44bc938927fa2a8c031826f06f236544648c5d035a1004000860880d718c404f80f080d3000c3c88979183a2e244bf8bed176629cca408caf04ba0c7480a8d7316522db407086311ebe2014013828d0365018660c8bb317ba32bc46491a91be20c040d38d990a55013e28a8517009b018409088d1085a107c075404b82a632f40dc40398f2625e4657878d12f22f748d48c19089649b4090864f187a0c040d3941b07b900de39686431e2a111c457402d83fe003a011c207205648c473a400f830e08b40ac8016800f0ad42238cd68007000c008800700720234007864d0006070c3d580b30b4a1c0431e802d00f2122c17e8393009a21e445c8901124a2574011806905260a24025834106860d140b6808916f2025c0ab862503760f8401b92e680970ba40e185a5098e122c025839305fa01c4286919f01ce0fa41f8840b162e03641dd80891136013c31b886280d300e405987ab000e000c007864d0e0218f40168079009a22e4480892512ba008c0e1808d10f2122c038806906860d140b6808916f200e4001800703860234059802d00e201e4245804d10f222e448089250f56003c32687010c7a25740118069068a02241a1816d06820a0402f809702ae0314035406985d21694263804b07260bf4286919f01ce0fa41f880df01b20eec044804f04ce07f414b8b16809f0ba4060814b07e6053c0278097020e4aec19f80d3043a080c122404f8a1a3ba47b8402383860234245806907260bf42d280b30a1a0304027886d09fe12c42538ae51ee2188c29381bb0392025c2ef88f301120bcc08388a71186163409e81610db6008c3f0404f811a122c034804b0b4a02cc060807f009e154431583e70ec101fe2d2804b07260bf428680c1233e039c06f85510176022472c815700df2de40694069872616940e3814d01c204fc049404f80e227a4059404d800600e403c848b0726070c0078701000e02342d2850d176630744638527238a10540448a0524ba120c74b81f70b0a2c5c0ab8343009e05b2025c33d0186229c49140398072001c00183470f222604495897718d625fc59f8979183a2ecc007864d038601a4037850d25fa47142d2833d01b2149c20a87010c7a497433581f719b60c741c88b8306e6012c03f804d010229e45028a4f020e12ec120817f0306058438886db12e6058c0554081860e0f440828e95146101fe00183470f2225e460e800f1766070c037850d0b4a149c20a925d03ee336c31e802d1b0229fa025c04b060e2a02037c3470f2225e460e8069001e18f4037831d03ee497421280ee80f31d54007406f801e18f400383931b0229da034c2fb00972fd4007404385fe0bf43c08b7505a60fb435b868110e63f9408a402d801e000c380873f00864082010c11d10da0e84767400f8006004400780470042000c0e18007011a02cc016834106860d140b6808900962404492894116f21694263833d00e2020c31780c1012e055c13e90bb0c4a06ec12f88f916624b6404788a28097003c001802d000e070c023802100e218bc04685a50a1a2ecc2948311119100b600380030386003c0238021016602342d2850d0f8a01a443c88b9120224944a0833d098e01bc02581c713620e8c01683f105fa1cea025c0b303861694263833d00e2020c06080791052020403f8213011220640258b7901a6081c12640838dce107471f80c681034b6410483a111ed01fe2d2850d0392037c20589ab19c6081c04e40798386131c06087c505fa)) (q (ReplayFast.packedGroup 6 0x1a1c76f80cb1dba25e44c185bd06ca1b8c4be82930e3230744088a7d1ad20c9419b833300960ad46ed80cf017d004e5e2800315722f740028cc5009e29f2004c003001600240e18013158216a46e780111579004e00180090386002c000851f0c5e00a43c7897912fe25dc4c08c1917ba3874635892b134a00e456392d901460bcc2648013006a144c2f0843b119201cc180902f009900e6004803180b2070a014c0110013000c005800900522b046e08abc8053000c00580090f1e25e460c89a5130620444bb8ba912fe2cfc70e8015000218bc2848e33129e0f2c1f6887300524fd45638c1b205e19f406a85df2712014c1d18fdb022a3f646c5402997ba46a476689608013000c00580010a3e00245608ac300722f140018ac117ba00146628a7f0047168c2d4803c8013000c00580010f1e25e460c8bdd134a00245678005198a2a1c2d185a90096003411681f904160ad401181ff002e182c0db939f04f1008e0018979159e00142b08a868013000c3c78977175225fc59f8e330c5e14246358979183a30643a78029129e0fec02b8009154600c428a85170046123202bc78f12ee2ea44bf8b3f1c6618bc284894f079622441fd88e5130620444bc8c1900b601741d181c7189e1bd45fc40098f1e25dc5d4897f167e38cc3178509129e0fec41b8983102225e460e8c190a3e00241d08209259e02641708301229635a2004c78f12ee2ea44bf8b3f1c6618bc284894f07f620dc4bc8c1d1832147c0de92ef12de015c00480e30a8d015e0018a5f0f1e25dc5d4897f167e38cc317850907f620dc1f6898112f2147c02b87832472097489684d880af06f460c88c9060201540eb81a91b3a129c21a885c805300a43c7897917ba3b32014c78f12f22f743178c19005225dc5d4897f167e253c0a3405184561bf40fa404f8096168c2b0802c807f07fc1058180807b00b40258560807327449c28a9d0f2225e44bb8c0b17ba2ea44288cf323520de401c879112f2302c4288bdd235233cc3bf804e807331ac5d481ad06f500c631788c91b2a0c040018acf13ba2a8c04881ad0d2500a637887af05221962011c0030c5e277417f82010a8e0ffc18e8b650cb605c41fc400b8006008c00581c300b22ae2011c00b0386008c3c7897917ba0064014402f800600f41ea802e8053002c014878f12ee31ac036800303862a8c05680348053000c011878f12f2306460e802912ee31ac00581c30002147c539803101ea40ac3bf868500062604495897718d619d455185e1006a1b4491881ae8063000ca4081c30dc60c2c24186850006231c60c8aa30a26178401a8d950b0a163c2d590a3126220145dd842c8047008c00581c30f1e25e45ee800500222a042d48ea317c61b8c321873f072203f459940238006002c0088ac68017008c005874f0029002e0118001001600c401c878f12f225dc5ee8005175244ec7668a7d242e1e3c4bb8ba912f22f7405a82b5007e0de43e68daf0776056c1c4839117c61ebc2de86e31afe0634035403f8bbe36949c3403980464d5c018c0230f1e25e44bb8c1d11522ea490b8c43129e0214445948500062a14993815e8017008c005878f12f22f74486913b00321e3c4c0892b12ee2ea44bc8031139a06f42d485e506ba4c2c196875115b9002e01180010f1e0d7461c897912ee1c643918ba918d6015c4638269000619d40288bd30bca144c005803480631bac2d98dc28047008c5648b090006008c4f08abb15922b3c000851f14ea081c3c7897918322f748d48ecd241a084c46780391ce9008e0018023007e017c56389d5074a1e3c5f18c0b0b460d9476f816f15021b8c1dd822f060e0bdc018833f005a182c007406b85ee1b0a00fc0b50e5a190c00f832701fa0cdc111822d01d2182c3be405f9612008a020c00313ba2a1499382fd072631047048f37180a0104a08894d07d60adc26f889105da016c02f924f20920a0a011c00300462ae455a83a51dbe000c01cc0a900d1008e001803f00462b1c4ea940514de1e3c10383a5128625e44bf897717c61b8c37886ef17ba30745f68ba918d6168c01c8031235e0c74a478213005a0f7402a8821205a2a7a011c0030152008c10280698dc6190c39686a50349008e001803f04d200045399481150a1e3c4bc8c19183a008c03c80f520561e0420a832100d201aa03cc00304d22a1400086e300d7190c3968031064e088c0164023800602a41348a850f1e25dc4bc8c19130224ac5519389060e000c5d487c90e3231241dd8a730002147c03586e301ea008c3bf82ad119501ae00186a50ee61dd427b8e9905e22bd43148cb90b4614e40ca4069819e32f41118540807f00fc0348b09156901a601f8ca10f2201a401f897912ee302c5ee8005175231ac58491a9121a27545408ae702de0b2437186ef07760f0c01881bd07f608bc18384cd0bf20cfc00b87c9021e13740b4400b80160bba034c069007d01460288aa280d3000c5848ac6807f00fc55d8069000601ac55c406980062ae432186e3156a1cb436c84830f1e25e45ee890d130224ac4bb8ba9118e273433a85a90bca0d743898bd30b160de44be819909f20b8a01fc03f00060164567403f807e01a4035c5a91b8501a6001803f0002147c4ee8ac714e6520407a878f07061dfc3c0897904ba306460e88c705c205c403483ff0426) (ReplayFast.packedGroup 6 0x7c046801b0f5216e4044803b0129000e1a38009000200540018039007a2eb43aa806a800700041a380030f2225dc5d4801500f6002c3e58c1b03420d1c3c88981182a42e44bb8ba912f22f740088c43002d00461a380010f22260460a90b9130620444958977175225e45ee8abd04625084114836e8017260c408897917ba0d1c00480010eaa0e94573827f1501000e00080150006002c0138010801700040058014804f0d1c3c8897917ba00240178cc4800700ac089834700020054019803700b600e401e8099009a00a43c88bad000625e44bf819307860f142f78bb3183a2fb41fd83cb033a009a01bc3470f1e25e45ee8037183600ee2ef9054806f000401b403380023f6c2ef80330132000a019c009161a4312015c3470012000400a802b00ca002c008c34700021e444bb8ba900221a1c67f85b9211900460008a9f068e1e444bc8bdd227625dc5d489c51d9a310c4a7801080570d1c00080150f1e25e44bb8bdd175200cc015830725760eec3e58099006f3384846402b800200ac0408038806700047ed8d9d0bbe13bc2ce830700cd00be2d190d2805b0bf41cd922a804f009c17381bc804700d408481c2802f44ec7668011a42e0fec81481bc801f12c4436400b80fe028a000c0370022005c01682db005e00b40ab846d00a600040e58022800300bc0168071008e00040ab809708da030402980170ae60d0c069819702a2072c245800b13362f7466285a30b52003a005c62f002e1d3c4a78d670f9a318c6d783fb07da0eec1f0800b014a16a4289898f1312264c43288c3125601542c28627090e08f2017c017005a0b6c0168017068601ba016c347002f004400b401b8036023200ccef70915005e003801700322c2400b402b97ba33142dc802e80330f1c4b9869a802f0064019801900821d3c003864d003200b402282690f2225e44bb8981175231ac495831b00c600e401d94210056012c2b0803f002d00b600c8033003200b4020c035011e1a1a016c74f000e0064020864d008a0c6c01c874f0f2225e44bb8ba918d62604495942100560d8401d8057000e012c0df802c805723c45d9803100fe024402f8f9f0f92022c33b802a805b1e444bb8ba906c200ec00bc3070ac200b400b805d079e0e22022c791130620444bb8ba912f230745ee804d13822a3c04d8ae71d9a23c41d29421129e16f41e5897d106a08a414981c91af5010611d879112f22f7401780bd19c20102017c04d000a29da012c2690045007e00f80238eaa122a00fc053000a266c0114019862e001a006c5a909a608445bd40078012011c00381c300a600340598019131e1b94000851f00c20e944a191b301a6080402780b3003e01c40178490803f070c02980191312230c45389911c3a263c6b688d70dca16a4060862f12b63ac441f801f0916009404f84a507ee236c40740259bfe30b476085790109007e17e8f510fe6118c44390dc801b0044003c009008e001c03c80010166014c2368ae913122ea401194850915002e18380510096024c8de838900ea0624007800d03f2082c05b400780ae002402983a508da011c06080010016055c04b802500e201144cd8bdd000a1ebc662848b0dc616a4321872d00d2001c00f404580e2025c0ab805708da014c67f8c491e6e1c641dd848b060e01144a18ae701a6021c4c78739067e31b46f340458dc60da2012c62f004a26744cd89a31ada2f744089417014a14741fd83c30e4e497c6b740258c5e1d3c478894f06f2029c01283ed12862b9c48e8891131e2654104820105da35b440884d907e210ec349804500aa145c2de8f508017015c03e800a8047014c00283c11e6e22e489180e48017002423680470002147c038800b00a60e94054899b17ba008c66240a98e9e11b402988f1129e02a44a18ae7123a034c4c78995041235b44088e33079622441768c4f246a07241dd8089060e4aea054c46d00a6030405385df0bca0144025822d0302088c0fc820b00ea0ad409c91bc814f1bbc37886e3129e23c46b387c9004a01141fd871902420294194899509ee20443bc40a5a35233cc76681bc8007000c0b540a3800604ea019c00300650286001812c813f000c0be409d800603da04dc00302b902660018ccc812b000c0a440938006261a048c00327f9023e0018b1a810b000c076408380064f7a040c00309a901fe001938880f3000c09540738006518a035c003264d018e00193a080bf000c031405d80063bba02dc00313b9015e00180a880a7000c052404f8006028a026c003152900f60018ac68073000c560403580062b3a018c003154500a60018a728027000c542400b800618bc05280c109160bf4002839b1282266c2848e3324460fb404283fb1072222c00580130f5e04cc48e898f1312431c43288a720fa059c91c401387360bf437880131d9a16fc4c4922b1692229c0b38ff88017000c052848b0736030400580130f5e04cc48e898f01a2082446b81d680271bc40cd400b87360bf42df80db245500260018009157200c4004800b1566004c55a8abb27e6000c5d68ab90f1e25dc5d487c9034225e45ee913b12fe2cfc70e89cd11e23b74766845d1afe084c15f8b770a9d004e008800300122ae455d800b15662734000851f002617942d490c90759004e001800915720e9455d874f139a004c9c38a9b0f1a))) (q (q (ReplayFast.packedGroup 4 0x34140c68103003e0ce4127922b06ae18dc0d980d305d6449a00fcceb0f020bfc18088750cf610f40a5401d8002027200dc0030386002c02985af0022025c000879b131e390c6678995102226244538c6d0a2601c405983a501820bf401680c301ce093c06c86350c6e0cbc349848d0be62104888401580a61c74447814b110a050c863907c801f18bc8ec8ae8801b000c0e1800b0022025c2898071000202cc02983a5000e16a43aa8cc5091602844c789911312265417e84831c3a229c4618811085e21940618bd701ce281431a863702861b8c006814a8017000c0e18001068e002432680150016016c01c803d009a329c4bc897f12ee2ecc70e8c6b0c7a0334008803116ea053400d839107260e8400983d1060e027474a87191a8e04440c68073001e12aa00dc001001600f40018039194e25e45d981c3002a0134008814d006225dc6358b75068e00244c1881112fe2cfc70e8c1d00b619343e2801b00260f4404e87191a8e063425580210f0221d4021401b8006329c4c1881112f222a460e81c30a1a0d1c17e92bf0186039c5b4831f0c6e007200ac003068e00240e187550022002c0098031194e0e4c17e851312f2232460e863d019a46bc0fb8faa8023000c000804f05e5002e02480038002005400180b300e21c6c03c8053074a) (ReplayFast.packedGroup 3 0x30740028ba9102213d45408a871886253400b40038006002c006834106860d14044801109160bf403880010166014c1d281c3001e0234127879b0b5e18d431b898f1312390c44f88a70186005458f8053000202cc002895d1a0a18dc31a80c1085a01dc84781210dd627a473e84fb0295005617e871f0e3a005484a814a802300041e88307067202740818d46801f002c001800d068a02241a180d30386004404b851300e20004059805309160bf40078065008d00360058011012e01c400080b300a60e9400181c3001a02343cd85af131e26444ca8e431ada38744088ccf0112006c24583d1060e007438c8d4719d6)) (q (ReplayFast.packedGroup 2 0x1e444c0892b12ee31ac4bc8bb3012200f4004864d000619d400780228023002c0018011001f002c001834700121e3c4bb8ba9001d004e1a380090d8e000a007cef7001d00460368034801f000c009808314123822006c3d10e7e0072005c34700b2000c1a380091dee070c1d280010f1e25e44bb898317ba) (q (ReplayFast.packedGroup 1 0x1e0018009000a11b4000804f0921001600387c50012009400480030c761a84626871900320024029800526f100260058013009a0d1c00080110062) (ReplayFast.packedGroup 0 0x1000600240938009000a11b4003800d0005))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314682 : (runProg 6 (evenMask 217) (s2314682,get4 s2314682 0) p2314682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h32 h44 h48 h52 h53 h58 h59 h61 h64 h90 h91 h96 h100 h105 h112 h117 h122 h123 h125
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u36 := (R u100 Z1799 100)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314682 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3324,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z854 26),Z3961,(R u26 Z854 26),(R u26 Z854 26)⟩,(R u1 Z1656 1),Z2408⟩,⟨⟨(R u7 Z296 7),Z3515,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4086,Z1057,Z1057⟩,(R u100 Z1851 100),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z504,Z3718,Z504,Z504⟩,(R u57 (R u26 Z1226 26) 57),(R Z2034 u36 36),(R u117 Z2784 117)⟩,⟨⟨(R u70 Z670 70),Z3863,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2283,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3981,Z905,Z905⟩,(R Z1716 u36 36),(R u48 Z2450 48)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3568,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1095 70),Z4129,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1905,Z2677⟩,⟨⟨(R Z551 u44 44),Z3756,(R Z551 u44 44),(R Z551 u44 44)⟩,(R (R u26 Z1293 26) u58 58),Z2124,Z2814⟩,⟨⟨(R u7 Z706 7),Z3885,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 (R u26 Z1492 26) 32),(R (R Z2328 u105 105) u125 125),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3424,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z963,Z4009,Z963,Z963⟩,(R Z1769 u36 36),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z396 65),Z3619,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1129 7),Z4156,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u70 Z1946 70),(R u100 Z2693 100)⟩,⟨⟨Z596,Z3786,Z596,Z596⟩,Z1375,(R (R Z2168 u105 105) u122 122),(R u117 Z2844 117)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3917,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1538 32),Z2346,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3477,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1004,Z4031,Z1004,Z1004⟩,(R u100 Z1831 100),Z2568⟩,⟨⟨(R u26 Z440 26),Z3666,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1170,(R u71 Z1988 71),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R Z631 u69 69),Z3829,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1428,(R Z2221 u123 123),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u1 Z811 1),Z3937,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1593 32),(R u48 Z2383 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z863 26),Z3967,(R u26 Z863 26),(R u26 Z863 26)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u71 Z302 71),Z3522,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4113,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R (R Z1875 u5 5) u53 53),Z2630⟩,⟨⟨(R u91 Z512 91),Z3724,(R u91 Z512 91),(R u91 Z512 91)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2061 u112 112),(R u117 Z2788 117)⟩,⟨⟨(R u70 Z679 70),Z3873,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),(R Z2299 u61 61),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3382,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u91 Z926 91),Z3993,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1727,(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3591,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u70 Z1102 70),Z4134,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u6 Z1918 6),(R u100 Z2681 100)⟩,⟨⟨Z560,Z3761,Z560,Z560⟩,(R u91 Z1350 91),(R (R Z2140 u44 44) u58 58),(R Z2829 u53 53)⟩,⟨⟨(R u71 Z720 71),Z3897,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),(R u48 Z2332 48),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z141,Z3432,Z141,Z141⟩,⟨(R Z975 u52 52),Z4013,(R Z975 u52 52),(R Z975 u52 52)⟩,(R u100 Z1777 100),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨(R u65 Z408 65),Z3629,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1142 71),Z4164,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1951 70),(R u117 Z2730 117)⟩,⟨⟨Z607,Z3792,Z607,Z607⟩,(R u26 Z1389 26),(R (R Z2191 u44 44) u59 59),Z2849⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3921,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1550,Z2361,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3489,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4039,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1836 100),Z2583⟩,⟨⟨Z454,Z3690,Z454,Z454⟩,(R u32 Z1178 32),(R u71 Z1997 71),Z2766⟩,⟨⟨(R u6 Z642 6),Z3833,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1449,Z2253,Z2896⟩,⟨⟨(R u65 Z826 65),Z3941,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2387 48),Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3339,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3973,Z878,Z878⟩,(R u65 Z1685 65),(R Z2429 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3545,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4119,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1883,(R Z2641 u123 123)⟩,⟨⟨Z522,Z3738,Z522,Z522⟩,(R u26 Z1272 26),(R u57 Z2074 57),Z2794⟩,⟨⟨(R u7 Z691 7),Z3877,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1481,Z2304,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3388,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z935 91),Z3997,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z373 1),Z3611,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1113 7),Z4139,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1924 6),(R u100 Z2685 100)⟩,⟨⟨Z569,Z3773,Z569,Z569⟩,(R u91 Z1360 91),Z2154,(R u117 Z2835 117)⟩,⟨⟨(R u71 Z727 71),Z3901,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2336,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z188,Z3437,Z188,Z188⟩,⟨Z986,Z4021,Z986,Z986⟩,Z1786,Z2548⟩,⟨⟨(R u26 Z424 26),Z3641,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R u117 Z2738 117)⟩,⟨⟨Z613,Z3817,Z613,Z613⟩,(R u32 Z1393 32),(R Z2196 u59 59),Z2862⟩,⟨⟨Z792,Z3927,Z792,Z792⟩,(R u91 Z1573 91),Z2372,(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3500,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1035,Z4045,Z1035,Z1035⟩,(R u100 Z1841 100),(R Z2592 u122 122)⟩,⟨⟨(R Z473 u90 90),Z3706,(R Z473 u90 90),(R Z473 u90 90)⟩,Z1193,(R u71 Z2003 71),Z2771⟩,⟨⟨(R u6 Z650 6),Z3840,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1453 u61 61),(R u100 Z2263 100),Z2903⟩,⟨⟨(R u65 Z835 65),Z3945,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2392 48),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3353,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u90 90),Z3977,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1699,(R Z2433 u112 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3550,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1086 70),Z4123,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1890 117),(R Z2646 u123 123)⟩,⟨⟨Z530,Z3746,Z530,Z530⟩,(R u26 Z1283 26),(R u57 Z2081 57),Z2806⟩,⟨⟨(R u7 Z700 7),Z3881,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u26 Z1487 26),(R (R Z2323 u105 105) u125 125),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3415,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z4003,Z947,Z947⟩,Z1758,(R Z2511 u53 53)⟩,⟨⟨(R u1 Z382 1),Z3615,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4151,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u70 Z1938 70),(R u100 Z2689 100)⟩,⟨⟨Z578,Z3780,Z578,Z578⟩,(R (R u91 Z1371 91) u123 123),(R (R Z2164 u105 105) u122 122),Z2839⟩,⟨⟨Z735,Z3905,Z735,Z735⟩,(R (R Z1533 u90 90) u96 96),(R u48 Z2341 48),Z3204⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3445,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1000,Z4026,Z1000,Z1000⟩,(R u100 Z1827 100),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u26 Z431 26),Z3651,(R u26 Z431 26),(R u26 Z431 26)⟩,(R u71 Z1156 71),(R u7 Z1974 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z622,Z3825,Z622,Z622⟩,(R u91 Z1410 91),Z2214,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u1 Z802 1),Z3933,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u91 Z1579 91),(R Z2378 u112 112),Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3509,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u117 Z1043 117),Z4080,(R u117 Z1043 117),(R u117 Z1043 117)⟩,(R u100 Z1847 100),Z2613⟩,⟨⟨Z487,Z3712,Z487,Z487⟩,(R Z1214 u96 96),(R u48 Z2013 48),(R u117 Z2780 117)⟩,⟨⟨(R u70 Z661 70),Z3859,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,(R Z2272 u112 112),Z2909⟩,⟨⟨(R u26 Z847 26),Z3957,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u1 Z1649 1),Z2396,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3325,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z856 26),Z3962,(R u26 Z856 26),(R u26 Z856 26)⟩,(R u1 Z1659 1),Z2419⟩,⟨⟨(R u7 Z297 7),Z3517,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1852,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u91 Z506 91),Z3719,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u57 Z1234 57),(R u100 Z2038 100),(R u117 Z2785 117)⟩,⟨⟨(R u70 Z674 70),Z3864,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2289,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3376,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3982,Z911,Z911⟩,(R u100 Z1721 100),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3569,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1097 70),Z4130,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u6 Z1909 6),Z2678⟩,⟨⟨(R Z552 u44 44),Z3758,(R Z552 u44 44),(R Z552 u44 44)⟩,(R (R u26 Z1294 26) u58 58),Z2126,Z2815⟩,⟨⟨Z709,Z3886,Z709,Z709⟩,(R u32 (R u26 Z1493 26) 32),Z2329,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3425,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z972,Z4010,Z972,Z972⟩,(R u100 Z1773 100),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨(R u65 Z399 65),Z3620,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1130 7),Z4157,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u70 Z1947 70),Z2695⟩,⟨⟨Z599,Z3787,Z599,Z599⟩,(R u32 (R u26 Z1386 26) 32),Z2170,(R u117 Z2845 117)⟩,⟨⟨(R u32 Z751 32),Z3918,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1543 32),Z2348,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3479,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1005,Z4034,Z1005,Z1005⟩,(R u100 Z1832 100),Z2570⟩,⟨⟨Z443,Z3670,Z443,Z443⟩,(R u32 Z1172 32),(R u71 Z1991 71),Z2753⟩,⟨⟨Z633,Z3830,Z633,Z633⟩,Z1431,(R (R Z2222 u105 105) u123 123),Z2890⟩,⟨⟨Z814,Z3938,Z814,Z814⟩,(R u32 Z1595 32),(R u48 Z2384 48),Z3291⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3968,Z868,Z868⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨(R u71 Z303 71),Z3524,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4114,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1876 u5 5) u53 53),Z2632⟩,⟨⟨Z513,Z3733,Z513,Z513⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2067 57),Z2790⟩,⟨⟨Z682,Z3874,Z682,Z682⟩,(R Z1478 u125 125),(R Z2300 u61 61),Z3052⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3384,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z929 91),Z3994,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u100 Z1730 100),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3593,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1103 70),Z4136,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u6 Z1920 6),Z2682⟩,⟨⟨Z561,Z3762,Z561,Z561⟩,(R u91 Z1351 91),(R (R Z2141 u44 44) u58 58),(R Z2830 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3898,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u26 Z1499 26),(R u48 Z2333 48),Z3158⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3433,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z976 u52 52),Z4014,(R Z976 u52 52),(R Z976 u52 52)⟩,(R u100 Z1778 100),(R u121 (R u117 Z2532 117) 121)⟩,⟨⟨(R u65 Z411 65),Z3632,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1144 71),Z4165,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1952,(R u117 Z2732 117)⟩,⟨⟨Z609,Z3810,Z609,Z609⟩,(R u26 Z1390 26),(R (R Z2193 u44 44) u59 59),Z2850⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3922,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1560 u27 27),Z2362,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3491,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4041,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1837 100),(R Z2588 u122 122)⟩,⟨⟨Z460,Z3692,Z460,Z460⟩,(R u32 Z1181 32),(R u71 Z1999 71),Z2767⟩,⟨⟨(R u6 Z644 6),Z3835,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1450 u61 61),(R u100 Z2257 100),Z2899⟩,⟨⟨(R u65 Z830 65),Z3942,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2388 48),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3341,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3974,Z884,Z884⟩,(R Z1687 u105 105),(R Z2430 u112 112)⟩,⟨⟨(R u71 Z311 71),Z3546,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4120,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u117 Z1884 117),(R Z2642 u123 123)⟩,⟨⟨Z527,Z3739,Z527,Z527⟩,(R u26 Z1274 26),(R u57 Z2076 57),Z2796⟩,⟨⟨(R u7 Z694 7),Z3878,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1482 26) 32),Z2306,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3390,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3998,Z937,Z937⟩,Z1744,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z376 1),Z3612,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1116 7),Z4147,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1925 6),Z2686⟩,⟨⟨Z574,Z3775,Z574,Z574⟩,(R u91 Z1362 91),Z2156,(R u117 Z2836 117)⟩,⟨⟨(R u71 Z729 71),Z3902,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1528 u90 90) u96 96),Z2337,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3439,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z992,Z4022,Z992,Z992⟩,Z1789,Z2551⟩,⟨⟨Z425,Z3642,Z425,Z425⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R u117 Z2739 117)⟩,⟨⟨Z616,Z3820,Z616,Z616⟩,(R u32 Z1394 32),Z2201,Z2863⟩,⟨⟨(R u1 Z795 1),Z3928,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1575,Z2374,Z3245⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3501,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u117 Z1037 117),Z4046,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R u100 Z1843 100),(R Z2593 u122 122)⟩,⟨⟨Z474,Z3707,Z474,Z474⟩,Z1196,(R u71 Z2004 71),(R Z2776 u53 53)⟩,⟨⟨(R u6 Z651 6),Z3841,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1454 u61 61),(R u100 Z2264 100),Z2906⟩,⟨⟨(R u65 Z837 65),Z3946,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1640,Z2393,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u90 90),Z3978,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1701,(R u48 Z2437 48)⟩,⟨⟨Z315,Z3563,Z315,Z315⟩,⟨(R u70 Z1089 70),Z4125,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1892 117),Z2674⟩,⟨⟨Z539,Z3749,Z539,Z539⟩,(R u26 Z1286 26),(R u57 Z2083 57),Z2811⟩,⟨⟨(R u7 Z701 7),Z3882,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1488 26),(R (R Z2325 u105 105) u125 125),Z3097⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3417,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z951,Z4004,Z951,Z951⟩,Z1760,(R u121 Z2516 121)⟩,⟨⟨(R u1 Z383 1),Z3616,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4152,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u70 Z1940 70),(R u100 Z2690 100)⟩,⟨⟨Z579,Z3782,Z579,Z579⟩,(R (R u91 Z1372 91) u123 123),(R Z2165 u105 105),Z2840⟩,⟨⟨Z739,Z3906,Z739,Z739⟩,Z1534,(R u48 Z2342 48),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3446,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1001,Z4028,Z1001,Z1001⟩,(R u100 Z1828 100),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u26 Z433 26),Z3661,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1158,(R u7 Z1976 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z625,Z3826,Z625,Z625⟩,(R u91 Z1411 91),(R (R Z2217 u105 105) u123 123),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u1 Z804 1),Z3934,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1584 u96 96),(R Z2379 u112 112),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3510,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u117 Z1045 117),Z4081,(R u117 Z1045 117),(R u117 Z1045 117)⟩,(R u100 Z1848 100),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z495 u27 27),Z3713,(R Z495 u27 27),(R Z495 u27 27)⟩,Z1216,Z2014,(R u117 Z2781 117)⟩,⟨⟨(R u70 Z664 70),Z3860,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2276,Z2910⟩,⟨⟨Z849,Z3958,Z849,Z849⟩,(R u1 Z1650 1),Z2398,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3327,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,Z3965,Z858,Z858⟩,Z1661,Z2420⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3519,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1853,Z2623⟩,⟨⟨Z507,Z3721,Z507,Z507⟩,(R u57 Z1235 57),(R u100 Z2043 100),(R u117 Z2786 117)⟩,⟨⟨(R u70 Z676 70),Z3866,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1471,(R Z2297 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z35,Z3378,Z35,Z35⟩,⟨(R Z919 u27 27),Z3987,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u100 Z1722 100),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3570,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1099 70),Z4131,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u6 Z1912 6),(R u100 Z2679 100)⟩,⟨⟨(R Z553 u44 44),Z3759,(R Z553 u44 44),(R Z553 u44 44)⟩,(R (R u26 Z1295 26) u58 58),Z2135,Z2823⟩,⟨⟨(R u71 Z714 71),Z3895,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 (R u26 Z1494 26) 32),(R u48 Z2330 48),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3427,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z973 u52 52),Z4011,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u100 Z1774 100),(R u121 Z2528 121)⟩,⟨⟨(R u65 Z402 65),Z3621,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1132,Z4162,Z1132,Z1132⟩,(R u70 Z1949 70),(R u117 Z2727 117)⟩,⟨⟨(R Z601 u5 5),Z3789,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 (R u26 Z1387 26) 32),Z2181,(R u117 Z2846 117)⟩,⟨⟨(R u48 Z752 48),Z3919,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1544 32),Z2354,Z3211⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3486,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1006,Z4037,Z1006,Z1006⟩,(R u100 Z1833 100),Z2573⟩,⟨⟨Z448,Z3672,Z448,Z448⟩,(R u32 Z1174 32),(R u71 Z1993 71),Z2764⟩,⟨⟨(R u6 Z635 6),Z3831,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1434,(R u100 Z2251 100),Z2891⟩,⟨⟨(R u65 Z821 65),Z3939,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1601 32),(R u48 Z2385 48),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3335,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3971,Z872,Z872⟩,(R u65 Z1679 65),Z2425⟩,⟨⟨(R u71 Z308 71),Z3530,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4116,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1879,Z2636⟩,⟨⟨(R u91 Z516 91),Z3735,(R u91 Z516 91),(R u91 Z516 91)⟩,(R u121 Z1260 121),(R u57 Z2070 57),Z2791⟩,⟨⟨Z686,Z3875,Z686,Z686⟩,(R Z1479 u125 125),(R Z2301 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3385,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z931,Z3995,Z931,Z931⟩,(R u100 Z1731 100),Z2488⟩,⟨⟨Z368,Z3596,Z368,Z368⟩,⟨Z1105,Z4137,Z1105,Z1105⟩,(R u6 Z1921 6),(R u100 Z2683 100)⟩,⟨⟨Z563,Z3763,Z563,Z563⟩,(R u91 Z1354 91),(R Z2142 u58 58),(R u117 Z2833 117)⟩,⟨⟨(R u71 Z723 71),Z3899,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u26 Z1500 26),Z2334,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3434,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z977 u52 52),Z4015,(R Z977 u52 52),(R Z977 u52 52)⟩,(R u100 Z1780 100),Z2541⟩,⟨⟨(R Z417 u105 105),Z3633,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨(R u71 Z1146 71),Z4166,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1958,(R u117 Z2733 117)⟩,⟨⟨Z610,Z3811,Z610,Z610⟩,(R u26 Z1391 26),(R (R Z2194 u44 44) u59 59),Z2857⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3925,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u91 Z1571 91),Z2363,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3495,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1032,Z4042,Z1032,Z1032⟩,(R u100 Z1839 100),(R Z2589 u122 122)⟩,⟨⟨(R Z468 u90 90),Z3696,(R Z468 u90 90),(R Z468 u90 90)⟩,Z1186,(R u71 Z2000 71),Z2768⟩,⟨⟨(R u6 Z647 6),Z3837,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1451 u61 61),(R u100 Z2258 100),Z2900⟩,⟨⟨(R u65 Z832 65),Z3943,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2389 48),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3351,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z3975,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1693,(R Z2431 u112 112)⟩,⟨⟨(R u71 Z312 71),Z3547,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4121,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u117 Z1886 117),(R Z2644 u123 123)⟩,⟨⟨Z528,Z3741,Z528,Z528⟩,(R u26 Z1275 26),(R u57 Z2078 57),Z2797⟩,⟨⟨(R u7 Z695 7),Z3879,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1485 32),Z2311,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3412,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z939 91),Z4001,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1746,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z377 1),Z3613,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z4149,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1926,(R u100 Z2687 100)⟩,⟨⟨Z575,Z3776,Z575,Z575⟩,(R u91 Z1365 91),Z2158,Z2837⟩,⟨⟨(R u71 Z730 71),Z3903,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1529 u90 90) u96 96),Z2339,Z3198⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3441,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z998,Z4023,Z998,Z998⟩,Z1798,Z2560⟩,⟨⟨(R u26 Z427 26),Z3644,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u71 Z1153 71),(R u7 Z1968 7),(R u117 Z2742 117)⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,Z1395,Z2203,Z2869⟩,⟨⟨(R u1 Z798 1),Z3931,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1576,(R Z2376 u112 112),Z3246⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3505,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u117 Z1039 117),Z4047,(R u117 Z1039 117),(R u117 Z1039 117)⟩,(R u100 Z1845 100),Z2594⟩,⟨⟨Z478,Z3708,Z478,Z478⟩,(R Z1210 u96 96),Z2005,(R Z2777 u53 53)⟩,⟨⟨(R u6 Z653 6),Z3854,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1456,Z2265,Z2907⟩,⟨⟨Z840,Z3951,Z840,Z840⟩,(R u1 Z1644 1),Z2394,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3372,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3979,Z898,Z898⟩,Z1710,(R u48 Z2439 48)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3564,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1091 70),Z4126,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u117 Z1895 117),Z2675⟩,⟨⟨(R Z549 u44 44),Z3752,(R Z549 u44 44),(R Z549 u44 44)⟩,(R (R u26 Z1291 26) u58 58),Z2086,Z2812⟩,⟨⟨(R u7 Z703 7),Z3883,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1490,(R Z2326 u125 125),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3418,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z952,Z4007,Z952,Z952⟩,Z1763,(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨(R u1 Z385 1),Z3617,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),Z4154,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u70 Z1941 70),Z2691⟩,⟨⟨Z580,Z3783,Z580,Z580⟩,(R (R u91 Z1373 91) u123 123),(R (R Z2166 u105 105) u122 122),Z2841⟩,⟨⟨(R u32 Z745 32),Z3911,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1536 32),(R u48 Z2343 48),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3454,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1002,Z4029,Z1002,Z1002⟩,(R u100 Z1829 100),(R Z2566 u58 58)⟩,⟨⟨Z434,Z3663,Z434,Z434⟩,Z1163,(R u7 Z1977 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R Z627 u69 69),Z3827,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R (R Z2219 u105 105) u123 123),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z806 1),Z3935,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1589 32),(R Z2381 u112 112),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3512,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u117 Z1048 117),Z4083,(R u117 Z1048 117),(R u117 Z1048 117)⟩,(R u100 Z1849 100),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z500 u27 27),Z3715,(R Z500 u27 27),(R Z500 u27 27)⟩,(R u57 (R u26 Z1223 26) 57),(R u48 Z2019 48),(R u117 Z2782 117)⟩,⟨⟨(R u70 Z667 70),Z3861,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2280,Z2911⟩,⟨⟨(R u26 Z850 26),Z3959,(R u26 Z850 26),(R u26 Z850 26)⟩,(R u1 Z1653 1),Z2399,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3328,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z860 26),Z3966,(R u26 Z860 26),(R u26 Z860 26)⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨(R u71 Z301 71),Z3521,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4089,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1857,Z2626⟩,⟨⟨(R u91 Z510 91),Z3722,(R u91 Z510 91),(R u91 Z510 91)⟩,(R u121 (R u91 Z1255 91) 121),(R u100 Z2049 100),(R u117 Z2787 117)⟩,⟨⟨(R u70 Z677 70),Z3868,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2298,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3380,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z924 u27 27),Z3988,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1725,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3589,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1100 70),Z4133,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u6 Z1915 6),Z2680⟩,⟨⟨Z556,Z3760,Z556,Z556⟩,(R u91 Z1349 91),(R (R Z2138 u44 44) u58 58),Z2824⟩,⟨⟨(R u71 Z717 71),Z3896,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1496 32),(R u48 Z2331 48),(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3430,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z974 u52 52),Z4012,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u100 Z1775 100),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z405 65),Z3625,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1139 71),Z4163,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1950 70),(R u117 Z2729 117)⟩,⟨⟨(R Z602 u5 5),Z3791,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 (R u26 Z1388 26) 32),Z2188,(R u117 Z2847 117)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3920,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1549,Z2360,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3488,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1009,Z4038,Z1009,Z1009⟩,(R u100 Z1835 100),Z2579⟩,⟨⟨Z451,Z3689,Z451,Z451⟩,Z1176,(R u71 Z1994 71),Z2765⟩,⟨⟨(R u6 Z638 6),Z3832,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1440,Z2252,Z2892⟩,⟨⟨(R u65 Z824 65),Z3940,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1604 32),(R u48 Z2386 48),Z3295⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3337,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3972,Z875,Z875⟩,(R u65 Z1682 65),Z2427⟩,⟨⟨(R u71 Z309 71),Z3540,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4117,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u117 Z1881 117),Z2639⟩,⟨⟨(R u91 Z519 91),Z3737,(R u91 Z519 91),(R u91 Z519 91)⟩,(R u121 Z1261 121),(R u57 Z2072 57),Z2793⟩,⟨⟨(R u7 Z688 7),Z3876,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1480 u125 125),(R Z2302 u61 61),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3386,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z933 91),Z3996,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u100 Z1733 100),(R u57 Z2490 57)⟩,⟨⟨(R u1 Z370 1),Z3610,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1110,Z4138,Z1110,Z1110⟩,(R u6 Z1923 6),Z2684⟩,⟨⟨Z567,Z3764,Z567,Z567⟩,(R u91 Z1356 91),(R (R Z2143 u44 44) u58 58),(R u117 Z2834 117)⟩,⟨⟨(R u71 Z726 71),Z3900,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2335,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3436,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z981,Z4018,Z981,Z981⟩,Z1783,Z2547⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,⟨(R u71 Z1148 71),Z4167,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u7 Z1962 7),(R u117 Z2736 117)⟩,⟨⟨Z612,Z3816,Z612,Z612⟩,(R u32 Z1392 32),(R (R Z2195 u44 44) u59 59),Z2859⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z3926,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u91 Z1572 91),Z2365,(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3498,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u117 Z1034 117),Z4044,(R u117 Z1034 117),(R u117 Z1034 117)⟩,(R u100 Z1840 100),(R Z2591 u122 122)⟩,⟨⟨(R Z472 u90 90),Z3699,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1190,(R u71 Z2002 71),Z2770⟩,⟨⟨(R u6 Z648 6),Z3839,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1452 u61 61),Z2259,Z2902⟩,⟨⟨(R u65 Z834 65),Z3944,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2390 48),(R (R Z3315 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3352,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u90 90),Z3976,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1698,(R Z2432 u112 112)⟩,⟨⟨(R u71 Z313 71),Z3548,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1079,Z4122,Z1079,Z1079⟩,Z1889,(R Z2645 u123 123)⟩,⟨⟨Z529,Z3742,Z529,Z529⟩,(R u26 Z1277 26),(R u57 Z2080 57),Z2805⟩,⟨⟨(R u7 Z697 7),Z3880,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u26 Z1486 26),Z2317,Z3095⟩⟩,⟨⟨⟨Z88,Z3413,Z88,Z88⟩,⟨(R u91 Z942 91),Z4002,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1757,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z379 1),Z3614,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4150,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u70 Z1935 70),Z2688⟩,⟨⟨Z577,Z3778,Z577,Z577⟩,(R (R u91 Z1370 91) u123 123),Z2161,Z2838⟩,⟨⟨(R u71 Z732 71),Z3904,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1530 u90 90) u96 96),(R u48 Z2340 48),Z3200⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3443,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z999,Z4025,Z999,Z999⟩,(R u100 Z1826 100),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z428,Z3645,Z428,Z428⟩,(R u71 Z1155 71),(R u7 Z1971 7),(R u117 Z2745 117)⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,(R u91 Z1409 91),Z2205,Z2875⟩,⟨⟨(R u1 Z800 1),Z3932,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u91 Z1578 91),(R Z2377 u112 112),Z3247⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3508,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1041,Z4079,Z1041,Z1041⟩,(R u100 Z1846 100),Z2606⟩,⟨⟨Z481,Z3710,Z481,Z481⟩,(R Z1213 u96 96),Z2011,(R Z2778 u53 53)⟩,⟨⟨Z656,Z3858,Z656,Z656⟩,Z1457,(R u100 Z2269 100),Z2908⟩,⟨⟨Z845,Z3952,Z845,Z845⟩,(R u1 Z1647 1),Z2395,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3373,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3980,Z902,Z902⟩,(R Z1715 u36 36),(R u48 Z2444 48)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3566,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1093 70),Z4128,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1900 u69 69),(R u100 Z2676 100)⟩,⟨⟨(R Z550 u44 44),Z3754,(R Z550 u44 44),(R Z550 u44 44)⟩,(R (R u26 Z1292 26) u58 58),Z2117,Z2813⟩,⟨⟨(R u7 Z704 7),Z3884,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1491,(R (R Z2327 u105 105) u125 125),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3422,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z957,Z4008,Z957,Z957⟩,(R Z1768 u36 36),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z386 1),Z3618,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4155,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u70 Z1944 70),(R u100 Z2692 100)⟩,⟨⟨Z590,Z3784,Z590,Z590⟩,(R (R u91 Z1374 91) u123 123),(R (R Z2167 u105 105) u122 122),(R u117 Z2843 117)⟩,⟨⟨(R u48 Z746 48),Z3912,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1537 32),(R u48 Z2345 48),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3462,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1003,Z4030,Z1003,Z1003⟩,(R u100 Z1830 100),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u26 Z437 26),Z3665,(R u26 Z437 26),(R u26 Z437 26)⟩,(R u32 Z1168 32),(R u7 Z1978 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨(R Z628 u69 69),Z3828,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1427 u90 90) u96 96),(R (R Z2220 u105 105) u123 123),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u1 Z809 1),Z3936,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u32 Z1590 32),Z2382,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3514,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4084,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u100 Z1850 100),(R Z2617 u52 52)⟩,⟨⟨(R u91 Z503 91),Z3716,(R u91 Z503 91),(R u91 Z503 91)⟩,(R u57 (R u26 Z1225 26) 57),(R u48 Z2025 48),(R u117 Z2783 117)⟩,⟨⟨(R u70 Z668 70),Z3862,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2281,(R u57 Z2926 57)⟩,⟨⟨Z852,Z3960,Z852,Z852⟩,(R u1 Z1655 1),Z2401,Z3323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314682 ok2314682)
