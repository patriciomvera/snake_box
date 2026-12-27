import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2466228 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 125906229469349) (lf 6644392003) (lf 13355938164705535475754)) (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 7315497035) (lf 7449960495)) (node (node (lf 10256524826167014998022) (lf 1187847) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 3959840787) (lf 1531270608053633044) (lf 208915598770236)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 105015911276699) (lf 193520355377184) (lf 3277079))) (node (node (node (lf 172037) (lf 3178833) (lf 172037) (lf 172037)) (lf 92370185240710) (lf 55530505183301) (lf 1941613)) (node (node (lf 1712273) (lf 3252619) (lf 1712273) (lf 1712273)) (lf 15906349229) (lf 5436465227) (lf 1657386792662171696)) (node (node (lf 119309428007063) (lf 15301640199) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447603) (lf 14899789974) (lf 17181687998)) (node (node (lf 1318945) (lf 12482838586) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 15772442819) (lf 3227941))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 40134926082057) (lf 40134926082057)) (lf 128104984289445) (lf 12027628456416746422278) (lf 68726792429613)) (node (node (lf 12013756563) (lf 3539325) (lf 12013756563) (lf 12013756563)) (lf 11745452199) (lf 14966972619) (lf 9445818464107210014928)) (node (node (lf 120407194837147) (lf 12482723857) (lf 120407194837147) (lf 120407194837147)) (lf 4228276247) (lf 121510733373595) (lf 3350935)) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (lf 851282596235411612) (lf 125909316706469) (lf 3244337))) (node (node (node (lf 1679505) (lf 3506533) (lf 1679505) (lf 1679505)) (lf 10994736874783114616866) (lf 12175256455500821782594) (lf 132507057823917)) (node (node (lf 99516071190675) (lf 589829) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 101553901283135817486237712) (lf 3080313)) (node (node (lf 2214830101) (lf 16912449553) (lf 2214830101) (lf 2214830101)) (lf 1531963) (lf 1135028616763637916) (lf 3293453)) (node (node (lf 29140078338083) (lf 138554169589866) (lf 29140078338083) (lf 29140078338083)) (lf 4228358193) (lf 196819963920422) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (lf 8412526037914533249156) (lf 15235326147) (lf 131407546245347)) (node (node (lf 1433759) (lf 3408241) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 14027432139) (lf 132507192090799)) (node (node (lf 711652314142883974) (lf 10201653272) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824099) (lf 119311307415701) (lf 141304224522429)) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (lf 855787295844221082) (lf 827491) (lf 3490073))) (node (node (node (lf 1220741) (lf 3195219) (lf 1220741) (lf 1220741)) (lf 26940786663461) (lf 97926681079912863791333380) (lf 62129722712109)) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (lf 3288719399) (lf 5302214727) (lf 132507192107241)) (node (node (lf 7969714099905612644488) (lf 16107044871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 103915996995733) (lf 136903762026649) (lf 17249050865)) (node (node (lf 2214830105) (lf 128655343566906) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 59930162520133) (lf 3424553))) (node (node (node (lf 684626317392527492) (lf 3342687) (lf 684626317392527492) (lf 684626317392527492)) (lf 6789194545579406164104) (lf 40136939708425) (lf 110016824868412175078228012)) (node (node (lf 46730922074131) (lf 1106053) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 16040845519) (lf 9445818464106941382832)) (node (node (lf 102815008776339) (lf 14227767313) (lf 102815008776339) (lf 102815008776339)) (lf 170428463464486) (lf 120960977551514) (lf 3514795)) (node (node (lf 11476967587) (lf 138552693194836) (lf 11476967587) (lf 11476967587)) (lf 1135011022027194524) (lf 130307497435301) (lf 3391797))) (node (node (node (lf 1417373) (lf 3424615) (lf 1417373) (lf 1417373)) (lf 102815948431523) (lf 120410282221763) (lf 139104127590573)) (node (node (lf 99516339658901) (lf 14630469637) (lf 99516339658901) (lf 99516339658901)) (lf 1080961229026328720) (lf 131955422757008) (lf 141303956054201)) (node (node (lf 10537361557) (lf 102264782405656) (lf 10537361557) (lf 10537361557)) (lf 11584834534455804051498) (lf 6376087583) (lf 3244303)) (node (lf 55528894308389) (lf 1441185969645944864) (lf 136904835899561) (lf 3309885)))) (node (node (node (node (lf 1335431) (lf 3424585) (lf 1335431) (lf 1335431)) (lf 3154452519) (lf 1017924579749298371) (lf 131407411962027)) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (lf 11611234469) (lf 14027432133) (lf 16040943791)) (node (node (lf 18143619768329) (lf 12080701492) (lf 18143619768329) (lf 18143619768329)) (lf 33538661834789) (lf 118761551593620) (lf 140754468700348)) (node (node (lf 14966595743) (lf 12080185396) (lf 14966595743) (lf 14966595743)) (lf 1548349) (lf 876643) (lf 3244315))) (node (node (node (lf 73735) (lf 3391829) (lf 73735) (lf 73735)) (lf 1333091880732508196) (lf 125908377247941) (lf 68726792478797)) (node (node (lf 3422773267) (lf 3187075) (lf 3422773267) (lf 3422773267)) (lf 4228243499) (lf 7449731143) (lf 141303419363561)) (node (node (lf 7969822190145161560200) (lf 16912449543) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973625493) (lf 50033349713947) (lf 3162371)) (node (node (lf 88521290514576) (lf 14227767368) (lf 88521290514576) (lf 88521290514576)) (lf 95509714816837451367415836) (lf 1603340847750594596) (lf 3162411))) (node (node (node (lf 630801) (lf 3473761) (lf 630801) (lf 630801)) (lf 8560118009301034123400) (lf 12101424440460528091144) (lf 132507057873069)) (node (node (lf 29139004497941) (lf 10200743941) (lf 29139004497941) (lf 29139004497941)) (lf 3288719401) (lf 62127843434573) (lf 679987)) (node (node (lf 837756402579759250) (lf 15301640209) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973658265) (lf 121510733455517) (lf 3211529)) (node (node (lf 12013854883) (lf 136354072559706) (lf 12013854883) (lf 12013854883)) (lf 4228341791) (lf 1062975421309026468) (lf 3522869))) (node (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (lf 129204361715875) (lf 129206509461699) (lf 9298240007367613317292)) (node (node (lf 6641530511650192507012) (lf 15704342533) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 434227) (lf 6107586627) (lf 140754200232120)) (node (node (lf 14832378013) (lf 125354526933016) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 14967070879) (lf 3178773)) (node (lf 95119098552483) (lf 175925887369248) (lf 131957033566376) (lf 3440961)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 3154436131) (lf 46734412128323) (lf 1071986469458690218)) (node (node (lf 663569) (lf 3424627) (lf 663569) (lf 663569)) (lf 12685025453) (lf 15906480325) (lf 62129856946225)) (node (node (lf 1261025489527668744) (lf 1105992) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387141674136125476) (lf 14966907031) (lf 17248805055)) (node (node (lf 12819095703) (lf 128654940913716) (lf 12819095703) (lf 12819095703)) (lf 8389107771) (lf 7181459491) (lf 3359011))) (node (node (node (lf 1122439) (lf 3539285) (lf 1122439) (lf 1122439)) (lf 101716168335525) (lf 1026937276964839556) (lf 62129722662957)) (node (node (lf 10403094675) (lf 3416479) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 14027448519) (lf 132507057856721)) (node (node (lf 50031738707987) (lf 11274616849) (lf 50031738707987) (lf 50031738707987)) (lf 828761849185206420) (lf 1558295504352788506) (lf 3227907)) (node (node (lf 2617548835) (lf 16107044936) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 130307766132963) (lf 3309867))) (node (node (node (lf 630829) (lf 3375461) (lf 630829) (lf 630829)) (lf 58827831877675) (lf 1663051) (lf 139104127639757)) (node (node (lf 83417800140907063963435012) (lf 12080021509) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 7583703085) (lf 5436448841) (lf 2039929)) (node (node (lf 981886983952621714) (lf 16107044881) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716906541208) (lf 139103053717661) (lf 3178765)) (node (node (lf 8338730055520019054755) (lf 136354743648356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 7449665575) (lf 3473719))) (node (node (node (lf 647199) (lf 3309933) (lf 647199) (lf 647199)) (lf 1053937981860438178) (lf 1053955576194228418) (lf 62129856929839)) (node (node (lf 1237015) (lf 16643981317) (lf 1237015) (lf 1237015)) (lf 483379) (lf 46734814781461) (lf 25502392428)) (node (node (lf 8117414157133615939732) (lf 138548666662936) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399648939) (lf 1826975) (lf 3326229)) (node (lf 125905692565667) (lf 5570601027) (lf 61030211084363) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (lf 125906229502117) (lf 97322144410151951708749891) (lf 13355938164705535279146)) (node (node (lf 1302663) (lf 3309935) (lf 1302663) (lf 1302663)) (lf 4094042157) (lf 5436448837) (lf 13503521126143666798638)) (node (node (lf 10268893331) (lf 1105937) (lf 10268893331) (lf 10268893331)) (lf 12550840499) (lf 186922681532436) (lf 208915598770236)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 105015911211163) (lf 193520355377184) (lf 3375385))) (node (node (node (lf 303109) (lf 3211601) (lf 303109) (lf 303109)) (lf 95668787273862) (lf 55531042054213) (lf 62129722712165)) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (lf 8707709976289488486564) (lf 5436465223) (lf 13577312605488510795824)) (node (node (lf 119307280490633) (lf 15301927012) (lf 119307280490633) (lf 119307280490633)) (lf 101716973740197) (lf 16711885013) (lf 140753462083774)) (node (node (lf 2214846489) (lf 116560715481146) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 15772442787) (lf 3309861))) (node (node (node (lf 79790579942186610048679940) (lf 3211615) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160357) (lf 13893165251) (lf 110016824881924623630630956)) (node (node (lf 801725406134829203) (lf 3383707) (lf 801725406134829203) (lf 801725406134829203)) (lf 12819226795) (lf 16040714443) (lf 9445818464107210014896)) (node (node (lf 102814874558611) (lf 12483436602) (lf 102814874558611) (lf 102814874558611)) (lf 3422871575) (lf 122610245001371) (lf 3416479)) (node (node (lf 6644097059) (lf 128657088397396) (lf 6644097059) (lf 6644097059)) (lf 1135011022429913260) (lf 130307766132933) (lf 3260721))) (node (node (node (lf 1286277) (lf 3539301) (lf 1286277) (lf 1286277)) (lf 10994736881380318609451) (lf 12175328513094859710530) (lf 139104396091597)) (node (node (lf 117108257235091) (lf 1089608) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 132505178595533) (lf 3080313)) (node (node (lf 4093911069) (lf 16912621692) (lf 4093911069) (lf 4093911069)) (lf 34638710399027) (lf 1135028616360984732) (lf 3326221)) (node (node (lf 55528894275619) (lf 136355548954736) (lf 55528894275619) (lf 55528894275619)) (lf 4228358177) (lf 1612349146315407398) (lf 3440955)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (lf 8412526040113556504708) (lf 13624729795) (lf 131407546245291)) (node (node (lf 1695903) (lf 3441009) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 13758980293) (lf 16175194319)) (node (node (lf 1253401) (lf 11274616839) (lf 1253401) (lf 1253401)) (lf 12550824083) (lf 121510330671253) (lf 139104127525053)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 855787295844155546) (lf 7181475939) (lf 3522841))) (node (node (node (lf 1351813) (lf 3227987) (lf 1351813) (lf 1351813)) (lf 22542605918217) (lf 117111747289283) (lf 68726792478821)) (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (lf 4228259887) (lf 6375989323) (lf 141303419363565)) (node (node (lf 7969822190145161576596) (lf 16107233392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 99517816152213) (lf 136354006204568) (lf 17249018097)) (node (node (lf 2214830105) (lf 131953878499386) (lf 2214830105) (lf 2214830105)) (lf 8389107741) (lf 55531981545509) (lf 3457321))) (node (node (node (lf 756683911430455428) (lf 3375457) (lf 756683911430455428) (lf 756683911430455428)) (lf 8560118009301034123428) (lf 44535120453641) (lf 132507057873125)) (node (node (lf 29139004465171) (lf 1187845) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 8781650092566125297862) (lf 9445818463007429755056)) (node (node (lf 120407194820755) (lf 14228267092) (lf 120407194820755) (lf 120407194820755)) (lf 170428463464470) (lf 122060489179290) (lf 3547567)) (node (node (lf 12013838499) (lf 125358956118106) (lf 12013838499) (lf 12013838499)) (lf 1564735) (lf 1062977070778040516) (lf 3424565))) (node (node (node (lf 1679517) (lf 3457383) (lf 1679517) (lf 1679517)) (lf 129204227498147) (lf 129206375243971) (lf 8855504637150434525356)) (node (node (lf 117108525703317) (lf 14630821978) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026295952) (lf 6107603027) (lf 136904835801273)) (node (node (lf 12684861595) (lf 10201137176) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051482) (lf 1576312102422429726) (lf 3260687)) (node (lf 55528894341157) (lf 175926021685296) (lf 136905372803241) (lf 3350935)))) (node (node (node (node (lf 1597575) (lf 3457353) (lf 1597575) (lf 1597575)) (lf 3154452519) (lf 1613893) (lf 131407411765419)) (node (node (lf 139273) (lf 3539313) (lf 139273) (lf 139273)) (lf 12684992683) (lf 14832771277) (lf 1080995317913600174)) (node (node (lf 1261025489527685140) (lf 12482723847) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 33538661834773) (lf 120960574849172) (lf 139104060407996)) (node (node (lf 10671579287) (lf 116560312827956) (lf 10671579287) (lf 10671579287)) (lf 4094124085) (lf 811075) (lf 3277083))) (node (node (node (lf 188423) (lf 3424597) (lf 188423) (lf 188423)) (lf 1333088032240467976) (lf 954875284410613892) (lf 68726792478765)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (lf 4228243495) (lf 7449862223) (lf 132507192074417)) (node (node (lf 1269787) (lf 16912539772) (lf 1269787) (lf 1269787)) (lf 103915996881045) (lf 1558297154224275530) (lf 3187075)) (node (node (lf 88521290481808) (lf 14630469704) (lf 88521290481808) (lf 88521290481808)) (lf 103916399665325) (lf 1603336999258325028) (lf 3195179))) (node (node (node (lf 368645) (lf 3490145) (lf 368645) (lf 368645)) (lf 8560118009301034107016) (lf 1477220814650114056) (lf 139104127639781)) (node (node (lf 46731190542357) (lf 10201636888) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 5436465225) (lf 203416228479026)) (node (node (lf 981871590655615122) (lf 15302008932) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614280873) (lf 139103053766861) (lf 3227913)) (node (node (lf 15235080355) (lf 138553095848026) (lf 15235080355) (lf 15235080355)) (lf 516143) (lf 1062977070777794724) (lf 3359031))) (node (node (node (lf 385041) (lf 3391851) (lf 385041) (lf 385041)) (lf 129205167055019) (lf 129207314800843) (lf 1957999)) (node (node (lf 7822122132367603810436) (lf 15704563818) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959857203) (lf 6107586579) (lf 136904768684216)) (node (node (lf 12684861589) (lf 128653061865496) (lf 12684861589) (lf 12684861589)) (lf 105016045559987) (lf 14967070927) (lf 3195157)) (node (lf 99517145063587) (lf 1597507) (lf 136355080077480) (lf 3473729)))) (node (node (node (node (lf 873787397950718084) (lf 3244363) (lf 873787397950718084) (lf 873787397950718084)) (lf 319523) (lf 55530505150531) (lf 1071986469458493610)) (node (node (lf 1187977) (lf 3473779) (lf 1187977) (lf 1187977)) (lf 15906250925) (lf 15906611405) (lf 62129856716849)) (node (node (lf 101715094462613) (lf 14227767303) (lf 101715094462613) (lf 101715094462613)) (lf 1387141674136125460) (lf 14899937478) (lf 16040845503)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 15772459235) (lf 3391779))) (node (node (node (lf 1237127) (lf 3359067) (lf 1237127) (lf 1237127)) (lf 128105521160359) (lf 1630279) (lf 68727060930637)) (node (node (lf 12013707411) (lf 3441021) (lf 12013707411) (lf 12013707411)) (lf 11879702695) (lf 14966989007) (lf 141303419347121)) (node (node (lf 10404224882845128286226) (lf 11275477032) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846776247694688404) (lf 12765570287405265141786) (lf 3260675)) (node (node (lf 2885984291) (lf 16643981384) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 128108474425541) (lf 3391789))) (node (node (node (lf 9887797121271134814212) (lf 3391845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 58827831894059) (lf 58829979623499) (lf 139104127639725)) (node (node (lf 83418980732527781374738436) (lf 12080685108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7583703081) (lf 62127843418185) (lf 3080313)) (node (node (lf 1286173) (lf 16107315312) (lf 1286173) (lf 1286173)) (lf 136351858458792) (lf 1135028616763703500) (lf 3195149)) (node (node (lf 1351717) (lf 138553766936676) (lf 1351717) (lf 1351717)) (lf 12819325103) (lf 196819964149830) (lf 3506487))) (node (node (node (lf 9961593105864873607174) (lf 3342701) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1417261) (lf 1053962173398212802) (lf 7584211023)) (node (node (lf 1677910035) (lf 16644087928) (lf 1677910035) (lf 1677910035)) (lf 417827) (lf 186922681647172) (lf 208915598770236)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 103916399648923) (lf 6376005665) (lf 3162391)) (node (lf 125906229436579) (lf 6644342851) (lf 61030211084331) (lf 3391811))))) (node (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (lf 6641602578041397330052) (lf 13356277955) (lf 13355929156955920744490)) (node (node (lf 1433735) (lf 3342703) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 7315529805) (lf 16175194347)) (node (node (lf 10671562903) (lf 1187975) (lf 10671562903) (lf 10671562903)) (lf 12148170915) (lf 121510599237829) (lf 141304224653533)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 23622975520) (lf 3408153))) (node (node (node (lf 565253) (lf 3244369) (lf 565253) (lf 565253)) (lf 95668720124038) (lf 55531042086981) (lf 68727060930667)) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (lf 1433647) (lf 6376005711) (lf 1657386792661942320)) (node (node (lf 119309428007061) (lf 15704342535) (lf 119309428007061) (lf 119309428007061)) (lf 101716973740181) (lf 14564368537) (lf 15973728446)) (node (node (lf 2214846489) (lf 119859250413626) (lf 2214846489) (lf 2214846489)) (lf 4094074909) (lf 1053967672365564066) (lf 3375401))) (node (node (node (lf 79791760533807327459983364) (lf 3277151) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104447385737) (lf 113263053914246) (lf 110016382146554406048989228)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14966972615) (lf 8892402629997261095088)) (node (node (lf 120407060603027) (lf 589841) (lf 120407060603027) (lf 120407060603027)) (lf 4228177943) (lf 122060556427466) (lf 3449251)) (node (node (lf 6644129827) (lf 131955623329876) (lf 6644129827) (lf 6644129827)) (lf 1135011022429913244) (lf 130307766132901) (lf 3309873))) (node (node (node (lf 1417349) (lf 3359079) (lf 1417349) (lf 1417349)) (lf 102816082665643) (lf 120410416455883) (lf 139104396091565)) (node (node (lf 99516339626131) (lf 14227767301) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 114912791199888) (lf 141303956185305)) (node (node (lf 4093878293) (lf 92369177608216) (lf 4093878293) (lf 4093878293)) (lf 33539064487963) (lf 1826911) (lf 3162383)) (node (node (lf 29140078370853) (lf 138554572243056) (lf 29140078370853) (lf 29140078370853)) (lf 4228259873) (lf 136905372803301) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (lf 1368103) (lf 15235342531) (lf 130307900334251)) (node (node (lf 1695919) (lf 3457393) (lf 1695919) (lf 1695919)) (lf 90673421238059478307651620) (lf 14832738507) (lf 16175194287)) (node (node (lf 18143619768341) (lf 11275395112) (lf 18143619768341) (lf 18143619768341)) (lf 837768498751226002) (lf 120960776315076) (lf 140754468831452)) (node (node (lf 86441664369572614550798358) (lf 138549740404776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 846779546229620890) (lf 6778806339) (lf 3162395))) (node (node (node (lf 1613957) (lf 3342675) (lf 1613957) (lf 1613957)) (lf 26940786663433) (lf 125907840311491) (lf 59930565189709)) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (lf 7449485359) (lf 7449731147) (lf 132507192107217)) (node (node (lf 7969822186296669536392) (lf 16643981319) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 103916265447589) (lf 1794139) (lf 141304224751857)) (node (node (lf 270365) (lf 136351925076026) (lf 270365) (lf 270365)) (lf 68723570810925) (lf 59930162274341) (lf 3506473))) (node (node (node (lf 237585) (lf 3408225) (lf 237585) (lf 237585)) (lf 8560081976655523119240) (lf 44535120437257) (lf 139104396091627)) (node (node (lf 46731190509587) (lf 1089553) (lf 46731190509587) (lf 46731190509587)) (lf 8781505959783715651750) (lf 1712209) (lf 811091)) (node (node (lf 120409073901723) (lf 14630469649) (lf 120409073901723) (lf 120409073901723)) (lf 170427658059798) (lf 121510733455565) (lf 3383707)) (node (node (lf 15235063971) (lf 128657491050586) (lf 15235063971) (lf 15235063971)) (lf 516155) (lf 1062977070778040484) (lf 3473717))) (node (node (node (lf 1679533) (lf 3506535) (lf 1679533) (lf 1679533)) (lf 129205167038635) (lf 129207314784459) (lf 9298240007368015970476)) (node (node (lf 117110136316053) (lf 15301640197) (lf 117110136316053) (lf 117110136316053)) (lf 1080961228892078224) (lf 5704933443) (lf 140754200363224)) (node (node (lf 14832345243) (lf 116558433779736) (lf 14832345243) (lf 14832345243)) (lf 11584834534455803985946) (lf 14967070927) (lf 3326223)) (node (lf 88253503491431971867082756) (lf 175926021685280) (lf 136355549880548) (lf 3375425)))) (node (node (node (node (lf 1335443) (lf 3490121) (lf 1335443) (lf 1335443)) (lf 335911) (lf 46734143692867) (lf 129207851638955)) (node (node (lf 270353) (lf 3359091) (lf 270353) (lf 270353)) (lf 15906218155) (lf 15906513101) (lf 1974385)) (node (node (lf 1261021641035644936) (lf 12483354682) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 29140480991253) (lf 14967054487) (lf 17248936159)) (node (node (lf 12819095707) (lf 119858847760436) (lf 12819095707) (lf 12819095707)) (lf 4094124077) (lf 811043) (lf 3391773))) (node (node (node (lf 319495) (lf 3473749) (lf 319495) (lf 319495)) (lf 1333091880732508168) (lf 1026932878448541828) (lf 68727060930661)) (node (node (lf 82814444134824463330082835) (lf 3375485) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468967) (lf 100949364644900102929465414) (lf 141303419363505)) (node (node (lf 50031738724379) (lf 10200743953) (lf 50031738724379) (lf 50031738724379)) (lf 846777897163571364) (lf 1558297154224275482) (lf 3195139)) (node (node (lf 88521156264080) (lf 15301640264) (lf 88521156264080) (lf 88521156264080)) (lf 103916399665309) (lf 13134568224772871192612) (lf 3244331))) (node (node (node (lf 368669) (lf 3514795) (lf 368669) (lf 368669)) (lf 1400875) (lf 1477224663142154248) (lf 130307900350669)) (node (node (lf 46732801155093) (lf 11274616837) (lf 46732801155093) (lf 46732801155093)) (lf 7583703087) (lf 62127843434569) (lf 1859763)) (node (node (lf 981886983952629915) (lf 15704342545) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280857) (lf 139103053766813) (lf 3293449)) (node (node (lf 12013887651) (lf 128658162139236) (lf 12013887651) (lf 12013887651)) (lf 516127) (lf 7449894951) (lf 3408183))) (node (node (node (lf 647185) (lf 3457387) (lf 647185) (lf 647185)) (lf 129205167022243) (lf 129207314768067) (lf 7584211051)) (node (node (lf 7822230220957683957892) (lf 16107044869) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3557187619) (lf 12470404363979179180050) (lf 1153058409375531192)) (node (node (lf 14832345237) (lf 131951596797976) (lf 14832345237) (lf 14832345237)) (lf 105016045559979) (lf 14967070879) (lf 3227925)) (node (lf 125905424130211) (lf 4765294659) (lf 136355549880488) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (lf 385063) (lf 55531042021443) (lf 1062978719843958954)) (node (node (lf 1319057) (lf 3506547) (lf 1319057) (lf 1319057)) (lf 12684992677) (lf 8707854109071898132676) (lf 62129722499121)) (node (node (lf 119307280507029) (lf 14228185172) (lf 119307280507029) (lf 119307280507029)) (lf 1387137825643986964) (lf 14899937430) (lf 17181819102)) (node (node (lf 14966841503) (lf 136351522422836) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 15369789635) (lf 3178789))) (node (node (node (lf 1368199) (lf 3391835) (lf 1368199) (lf 1368199)) (lf 128104447402121) (lf 4899528771) (lf 68727060930605)) (node (node (lf 10403111059) (lf 3473789) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 16040730831) (lf 141303419314385)) (node (node (lf 10404368998033204142098) (lf 12080021521) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 846777897163456660) (lf 122610379350219) (lf 3293443)) (node (node (lf 3422855203) (lf 16912449608) (lf 3422855203) (lf 3422855203)) (lf 139100905971885) (lf 128108474425509) (lf 3178801))) (node (node (node (lf 1286289) (lf 3424613) (lf 1286289) (lf 1286289)) (lf 58827831861283) (lf 58829979639883) (lf 139104396091621)) (node (node (lf 83418980840616371454885892) (lf 12482723845) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 91882494582086001678942224) (lf 7583965261) (lf 3080313)) (node (node (lf 2214830107) (lf 16643981329) (lf 2214830107) (lf 2214830107)) (lf 136351858458776) (lf 995415378645057692) (lf 3244301)) (node (node (lf 29139809902627) (lf 131957099724906) (lf 29139809902627) (lf 29139809902627)) (lf 12819325087) (lf 196819964149798) (lf 3522871))) (node (node (node (lf 1302673) (lf 3162479) (lf 1302673) (lf 1302673)) (lf 3288703019) (lf 1679437) (lf 7584210991)) (node (node (lf 2080579607) (lf 16912449541) (lf 2080579607) (lf 2080579607)) (lf 417811) (lf 186922681647124) (lf 25502392380)) (node (node (lf 2214846491) (lf 102265856147496) (lf 2214846491) (lf 2214846491)) (lf 103916399583387) (lf 23623090256) (lf 3211543)) (node (lf 99517413531813) (lf 5033746499) (lf 59930565173323) (lf 3178821))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211591) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8412490009117514285188) (lf 13624713411) (lf 13355938164155175485482)) (node (node (lf 1695879) (lf 3375473) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 7315497029) (lf 132507192090831)) (node (node (lf 10671546515) (lf 10200743943) (lf 10671546515) (lf 10671546515)) (lf 12148170899) (lf 121510599237781) (lf 141304224653501)) (node (node (lf 6375596059) (lf 128654135607336) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 1859683) (lf 3424537))) (node (node (node (lf 1122437) (lf 3342673) (lf 1122437) (lf 1122437)) (lf 1384489) (lf 97926090784102505085681668) (lf 62129722712141)) (node (node (lf 1812111379) (lf 3424633) (lf 1812111379) (lf 1812111379)) (lf 3288719403) (lf 7449747535) (lf 1657386792527724592)) (node (node (lf 6789122479188201341064) (lf 15704580202) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103915996995749) (lf 16711884953) (lf 17249050873)) (node (node (lf 270367) (lf 125356808634426) (lf 270367) (lf 270367)) (lf 8389107765) (lf 1876069) (lf 3408169))) (node (node (node (lf 79791760605864921497911300) (lf 3318163) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128104984289417) (lf 44535120453701) (lf 110016824881924623630434348)) (node (node (lf 29138736029715) (lf 1089543) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 16040714439) (lf 9445818464107209818288)) (node (node (lf 120409073885339) (lf 1187912) (lf 120409073885339) (lf 120409073885339)) (lf 1396149972701069334) (lf 122060556427418) (lf 3482023)) (node (node (lf 87650737709102135901454371) (lf 136353669906516) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1135011022429847708) (lf 128108474179749) (lf 3375413))) (node (node (node (lf 1679493) (lf 3408231) (lf 1679493) (lf 1679493)) (lf 129204361732267) (lf 129206509478091) (lf 139104127590605)) (node (node (lf 117110136283283) (lf 14228168788) (lf 117110136283283) (lf 117110136283283)) (lf 797232803100295312) (lf 131955422773392) (lf 141303956185273)) (node (node (lf 10478020867438799962132) (lf 98966247473176) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 94902964506261946789871642) (lf 6376087631) (lf 3211535)) (node (node (lf 55528357437477) (lf 138555109113976) (lf 55528357437477) (lf 55528357437477)) (lf 4094042145) (lf 132506789388457) (lf 3277117)))) (node (node (node (node (lf 1204359) (lf 3408201) (lf 1204359) (lf 1204359)) (lf 2751782947) (lf 15235375299) (lf 131407411962059)) (node (node (lf 927837191354318982) (lf 3482023) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879686315) (lf 15906480331) (lf 16040943823)) (node (node (lf 13745439023113) (lf 12080021511) (lf 13745439023113) (lf 13745439023113)) (lf 1482805) (lf 120960776315028) (lf 140754468831420)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 855786745484361882) (lf 6778806307) (lf 3195163))) (node (node (node (lf 1105927) (lf 3375445) (lf 1105927) (lf 1105927)) (lf 26940786647049) (lf 125908377182403) (lf 59930565189677)) (node (node (lf 5570224147) (lf 3539321) (lf 5570224147) (lf 5570224147)) (lf 3154468903) (lf 6375989319) (lf 132507192107185)) (node (node (lf 7969822190145161576584) (lf 16644104312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103916265447573) (lf 52232909905947) (lf 141304157634800)) (node (node (lf 270361) (lf 138550948364346) (lf 270361) (lf 270361)) (lf 68723570810909) (lf 1603340847750594628) (lf 3522857))) (node (node (node (lf 368657) (lf 3440993) (lf 368657) (lf 368657)) (lf 8560118005452542083208) (lf 1477224663142154308) (lf 132507057873101)) (node (node (lf 46732801122323) (lf 1187973) (lf 46732801122323) (lf 46732801122323)) (lf 1450033) (lf 5436465229) (lf 811059)) (node (node (lf 120409073868947) (lf 14630920282) (lf 120409073868947) (lf 120409073868947)) (lf 170428463366166) (lf 139103053766869) (lf 3178761)) (node (node (lf 11476983971) (lf 131956025983066) (lf 11476983971) (lf 11476983971)) (lf 4228341807) (lf 1044961022799544484) (lf 3506485))) (node (node (node (lf 918828892453732484) (lf 3539303) (lf 918828892453732484) (lf 918828892453732484)) (lf 102816082649251) (lf 120410416439491) (lf 9298226494919463764140)) (node (node (lf 117110136348821) (lf 15301910628) (lf 117110136348821) (lf 117110136348821)) (lf 1466419) (lf 5704933395) (lf 140754200363192)) (node (node (lf 12684894365) (lf 119856968712216) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 1827035) (lf 3391763)) (node (lf 88255274378863047984037892) (lf 175926021586976) (lf 1117024664621449384) (lf 3408193)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 3154436131) (lf 55530236715075) (lf 1071986469458690250)) (node (node (lf 401425) (lf 3391859) (lf 401425) (lf 401425)) (lf 11879686309) (lf 14832738501) (lf 62129856946257)) (node (node (lf 1261025489527685128) (lf 589831) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 33538661720085) (lf 14564253847) (lf 17248936127)) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (lf 4094124061) (lf 7181459523) (lf 3522847))) (node (node (node (lf 581639) (lf 3490133) (lf 581639) (lf 581639)) (lf 1333091880732491784) (lf 1026937276495052932) (lf 62129722662989)) (node (node (lf 10134659219) (lf 3391869) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 14027448523) (lf 141303419347177)) (node (node (lf 50031738740763) (lf 10201735192) (lf 50031738740763) (lf 50031738740763)) (lf 846777897163571348) (lf 1558297154224209946) (lf 3219847)) (node (node (lf 1335331) (lf 15704342600) (lf 1335331) (lf 1335331)) (lf 139100906021045) (lf 1603340847750348836) (lf 3260715))) (node (node (node (lf 630813) (lf 3539297) (lf 630813) (lf 630813)) (lf 58827026571307) (lf 1477224663142137864) (lf 130307900350637)) (node (node (lf 46732801187861) (lf 11275378728) (lf 46732801187861) (lf 46732801187861)) (lf 3288703017) (lf 7583965263) (lf 1851570)) (node (node (lf 981886983818403986) (lf 15704662122) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614182553) (lf 139103053717709) (lf 3326217)) (node (node (lf 15235113123) (lf 131956697071716) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 6644359207) (lf 3424567))) (node (node (node (lf 385055) (lf 3195245) (lf 385055) (lf 385055)) (lf 837765199746654370) (lf 981897982156300482) (lf 62129856929871)) (node (node (lf 7822230220957885309060) (lf 16107217008) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3557187603) (lf 1744981) (lf 2072701)) (node (node (lf 14832607389) (lf 136349643374616) (lf 14832607389) (lf 14832607389)) (lf 105016045559963) (lf 1827023) (lf 3277077)) (node (lf 99517413499043) (lf 5033730115) (lf 1925227) (lf 3522881)))) (node (node (node (node (lf 73733) (lf 3490127) (lf 73733) (lf 73733)) (lf 96218610196643) (lf 46734412161093) (lf 1071985919098699946)) (node (node (lf 1450129) (lf 3539315) (lf 1450129) (lf 1450129)) (lf 15906218149) (lf 1695823) (lf 1657386792662171728)) (node (node (lf 119307280507017) (lf 14630838362) (lf 119307280507017) (lf 119307280507017)) (lf 1387141674136010772) (lf 14497136790) (lf 17181819070)) (node (node (lf 8191210140627843104918) (lf 138550545711156) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 15369789603) (lf 3195173))) (node (node (node (lf 1630343) (lf 3440987) (lf 1630343) (lf 1630343)) (lf 101716705222821) (lf 5302198343) (lf 68726792429645)) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 13893198023) (lf 141303419314353)) (node (node (lf 102815008792731) (lf 12080783412) (lf 102815008792731) (lf 102815008792731)) (lf 4228276263) (lf 122610379350171) (lf 3326211)) (node (node (lf 6644080675) (lf 119860995244116) (lf 6644080675) (lf 6644080675)) (lf 139100905971869) (lf 130307497681093) (lf 3211569))) (node (node (node (lf 1417361) (lf 3457381) (lf 1417361) (lf 1417361)) (lf 10994520702001000833058) (lf 58829979607107) (lf 132507057823949)) (node (node (lf 86321931657363) (lf 12483338298) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 7583965257) (lf 3080313)) (node (node (lf 1946378261) (lf 16644186232) (lf 1946378261) (lf 1946378261)) (lf 136351858360472) (lf 1135028616763703452) (lf 3260685)) (node (node (lf 55528088969251) (lf 136355146301546) (lf 55528088969251) (lf 55528088969251)) (lf 105015844126878) (lf 196819158614054) (lf 3359035))) (node (node (node (lf 1433745) (lf 3244399) (lf 1433745) (lf 1433745)) (lf 3020251173) (lf 5167996997) (lf 7449960527)) (node (node (lf 2080563219) (lf 16912523388) (lf 2080563219) (lf 2080563219)) (lf 3959840803) (lf 1531270608053633044) (lf 208915598770236)) (node (node (lf 2214846487) (lf 11274879016) (lf 2214846487) (lf 2214846487)) (lf 105015911276715) (lf 23623090208) (lf 3227927)) (node (lf 125905692598437) (lf 5570617411) (lf 13355938164705535475786) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p2466228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e5c2d74ba58bba282e5058864972f255c2c581db128e108c4a5852312be027c04d86e11146229c3a6874510ca213c5cb8249041a17742ef8673088e149449b8ba38e3a15945cfc1af0b052e5e4ab858b128e108c4a5852312be1b8445687490f12228c3a68865082e169c050809f00c2017c5cf86730d8e2e5c3374ba187260fb25cbc1db172e01fc03e83df174224fc1db83030e22141c19d4ba1861e14941ae4b9f8bb61774224843f0a4a24dc5cf81af022d2e7e48088cb012203ec07e89fc973b0bcc1c98318973729cc4a34b998c4229c25cbc6730cea1c7c394895a972b108c2b7894f172713ac27d4b918eb2016a5c7c3a715a92e361c88ad493ef27dc4534b8b8db6257a5c4cb85128d2e1e06a84fc970b108c2d74a1d8e6628725c1c62b0df12df65be88ac97031b2c4ad4b7f917e2df655884fc96f72db44af4b7981aa0c6a5bbc58b16eb18ac5b9c42316e316bc5b7c9f710b92db637c8b6b956e22da5b4c4230b5e2ab427d481784b2097429a8533026a04e422f845b14290f16458881687870f1403483c296cf1c44387855915e92d9605f810896c7125424885ca96c3123c23b4b5f892e10ca5aec03b007e14825adc05f00c2028433786ca96b3010408c4b578a96151429080bd0aaa0542515c55514552d56292851e96a70f341f64b5190621d0c426857e969f2ae427f4b4d911e204a5a5c6210b952d26478862b11d92d1e14e806e968b0d543784b4386aa1bba59ec5270de52cde47c8b3d166d2d063428a5c966f1db446885270de21db44688b3711b2008c010835711aa0bc418e87c90e861e9c59c4b3f91721e9a59ec8f9166e2364011802105e20c743e5874511761c9c47e8b3b874e1bf259cc023003e08541194b378eda23441aa85270de61bc407c88cb0046007c393872b166e23f447a88e5163220c441987430e8a1e9c45d86f90c6a23b42f488d505b608da59bc3550a4e03b4536812b0a1e15e40b881b0966b08042f385cc965b0efc1de8b2c9667166c36b4b31804600841788ab2965f1744285833a965b198c0374b1f804a007c58e4b19804a0084281476d963e23e4010801f0dbe22b43a4878916311d0603d87410ed92cae34d85829653137c2c14b2790ca230c4064b258daa1862587cb0f11d92c0e5818502964720c445c884c96431b4427f4b1f81f20094010801f035e04643c287870e861d14418884f163e29b428188e4963f15942bf4b1d89be115a58dc40508892c660d78118962f053c1c74b158cbe01ba3d7c74b0f5d1ea645487a896272c3437e4b11955e29ca587c02500462a3a57ac66315e92c364fa87ca961727d44194b098b12176a583c5890bbd2aee38f8abb0e412c16163808e960720cc580c58515ff1d144274afd8fde0fb257dc7ef15f322e43e44af79172216a57ac66500dd2bce42a87888fdb1f4c46187ec95e31d144534aef8f7a1e36458878c95db1fc4575c745114e1b72574c30307111e3e459878e95cf18d45384ae5876e0e22571c3330ba12b86218806e95bf0e6437e47ab8e8e1eaa56ec6d315b71f1c461889495b315b4239854a95af19a40374ad58dc22b4e37e8ad1914a2b3e45c88b6959b1d0c45b86fc9597148c3794ac98a461bc253fc025004229fa563c5230a3d2b162b7854695871d0c4334a89951208ca560c5710a412afe5258318957b1d2c3e84abb8af21a340474ab990622ade3a18ab5914a1b7a559c6e1114a22e43e4831c95631d2441b4aaf89fe2ab642f888f10692aae18e8aa9906e2a9e42a87ce954b22e44184aa386a61bca550c5b3153f28dc3e64a9d8936158254dc5db153329dc4514a97949a1b8254ac8a71152222a549c56f0a412a4621f85da951f16242d947df8e9a1f7a546c2f31517008c010831c95131eac3a38a8791561b8240ac74910292a16329870e901322844044a838b221b4a540c43b0bb529fe27584fe94971b8452587c894fb13ac47247b78f2622043db4a7b85e60e7418c4a7985e2085418e85df0f8e29de461886494eb125c0374a73884616ca538c5890b6129be27586d2891f12342474a6d8a461472535c2a704bd29a62e785cd093219840374a678b9e173424c843294bf131c52f4a6584ea187a531c58b0c461802530c8b510e3230c4384a5f8596023a52ec72b0e39295e2ce8a5694b708c443288c30f49123e247870c94b30dec2a34a578b3e006a52ac3dd07b6023a529c59f0dad29463458a4f8e521c72526c85b149722e44524a4986921774523c7d9148b223c4354a43818a13f2520c3dd0af21c9251fc3d300f528f6062831c9477053c2a34a398b5e28de3a3885e946b08541a44a338aea15cc0474a318e8620c427e4a2f8e9a20ba516c5d10b9617a41024a13800e07ac5094a2b8aa601ba514c3bb1411289e184830b0035289630c861f0542123c0374a238ece288602d87370eb5287e33a85dc943b1cc40034a1b8b4211d430e4a198b42168c00d4a1781ae28560038a1380b61cc4458875894231b841a48a0f9146283646187d294171d3445186da9413196c32c806e940f11cc502c5730a89280e31a8a01874e1bea4ffc46f082127f610d821d13f7001c03d873511661d9a4fcc76700f527de37c89f58e8a22ea4f9c6d30dba225446188a293e31024203861693df039c28849ed83e60ce24f5c0ed0a2127a60a8800900dd) (q (ReplayFast.packedGroup 6 0x254c2f5893b0142027c03f807d120a1b1c38f862107960f7c10a8c570a3e03e41a787d30e9a216462c893f168a0c0c0848c5b98621b5a62cc1e914e1315e0408905087611142ef840d10d61b5c3a382ef0fb20d2262ac40d0889314e030805d0ade1572628c527126d313e308838e989b149c5a24c4b8142027c36487050d892bfe57f86da9893310c4a34c4781aa0c72622c58916b1310e26f857c9883085436985dd15872b0c44b47d791521f5a434c8a910d130fe0f48319153e29ca5becab109f528fe5be86e08e6f018402e85628e6b001c39a87370ece28fa61ec5890436177261dc39306d530e602f88cf039608125e0cbc1186f0d2444b88b90fa930d61788c338e9a22543694c31802a005c2d24c2f8c5e016a616c1af0dbe15fc57fcaff114d30ae1c886fc985317944ad8c27842a309616d8234984706bc2bf4c2180fe017c38f871d0e1e1c34610837504ee07540eb86d698430204030861b0c3214f42078476983f01fc03e8c1d876e0f7a60dc0a1013e1a1432686c69703188c5c0895a98330b6c3504c17884613ea60ac6730bb52e063158b810e5a258a07bc0f7126e149c4af8957045e03dc49b85251296162c4a38c11952e29ca603c8c30f8d03de60380f71821304e1a986ee9823255c2c5822f12c62fd65b785b097e7137c33a869e81ef301c5fa810b045e255c2c585a701ee2fdc4af40f780ba233c39387110a0e03dc0798015002e0c1c5f94c0f955a140a606c1af1651302e2c585b0981311e42a54c0797ea18844ab862b12c6188c5fe895a980b02dc2904bfd8e521c3a5fac10b018a255c2c580a1013e01744678bf512be2ff4310862b0c46258c4ad86e1114622943a6874310ca20c43948c010d8e141c339894b01e613f405b85db09d610ec549894e980706bc1f64c018e521c325ffca4b063d2ff65fa895f17f708bc4ab8bf98b162fde54b85b097eb042c02e88cf0a4603dc0798329002a005c2d38bf38b4a1b5a3a5c74b0fed2f9e10a893a96b308542ee480f87220314197831f127d0fa63a2885d0b6108be4ab858b03b608bc3a187850faa1fbc4338ab712be203c5f3893b03d224fc1f4830316b20ce21f4c58b03b62f9c49d81e9127e250c1f48b59818a2d625f8c74d112a2f025acc527128e24dc0d78b5887d3076c04e809b06720cf41778391079a0d2c1a480f90452049c1f48a2f835e24da407cab712be08bc3a187d512ae28bc49f83531276203c4a18bef879a2fb617c8a3496b727d45e4480f92ae08bc3a187d5156e257c517893f06060d5449b835312761bac374880f0f0a076c2d3809f1762251c0d7804108ae046426f80c512b60cec1db8b5a945f1bac37481db0b16027c04d81e912760d5c1268937041a0bc41a483cb0a462ec44a5872101aa15bc4a784eb14de13fc517889497d71a7c26f8946963b108c58e4be985f20d2a5f3c09f01360924129820d0bd6287c4ad49f593ea21725f2c4df0d3d2f8e26f86a6956f2adc1174be184520faa5ecc4210b5d2f2e0d78112972b0f341a54b53835e2d4a117cb9512762f2c4af81df03ce216c41889570b1608bc2928bd9128e252c31685ad0dc2229c3a287f1109e240446580910a0613ec05584ed09d6001c39887350e661cdc3ac884300b606b40b285850afe0fb426983d50ad508be5e58b9506be08ba5efc4130a252f76310871297b710ec5d2c2150bbd08be45b8957045e2e925ecc52517ab251c5c2894a845f2e5449d8bcb12be07a449f883103b608bc49b8525128e252c2118bd5018a140a5ebc4ed09de28525eac09d0136049c19e833901f20edc1778943079a2f363708a0f941e0d2a117cb9512762f2c4af81e9127e216c0ed85a712ae08bc5e68391076e250c0d78bd38dc6229c3a283cd0fe20fb25e6c06100be0cf428387110e261ca4335422f821607a449f81df03ce076c4a58bcd07222f3c1178905119e03145e3833907e62f46182830700352f3e2c5862d084a16ba117c1af0dc6229c45687450e921fc43c483f1045e04625e6c05d119e0cd419e830701e52f2e5ca893b03be079c42d883112ae162c5d885270a4624dc4a585af0c5a140c27d84ed178d1e0e3e988c30f052e06050809f0c42188c5c04bc98c561bea5e3c9011196024406480d314292f1610a834c97871cb43864bc185f21b4a5dfc7270e192ef62c58bbb8c4616ba5dcc1a901a2044a5dbc8b30e692ed60d783f0976706b4511ca2300f52ebe143828107e12e564ab858b172a256c3118675175d2c9e593844e975f216c2d78bb112be1b6c45188a70e9a1d14432888b0bba1a840dc8281175d2ec64a384230a46252a5d7c8311202232c04886db1146229c3a6874510ca222c2ed869f07ea120c22384a3175e1cdc39a875b0ffe001c02d8427019a13bc27e4baf9202201c2204bab85e20d2a5cacb951756255a5d6c1a707aa0fba5d5c8b70e522e965c18962972f0d4c1294b9583b6255c2c580a1013e026c5cb86210c5618bc31686c70d96258c33985eb12be1c3c3868b95049208345d24b958722257c4a38831044e225c3e4858b0dc2228c3a688650bba176c0dc843d172a153c292894f126e2eac36982f1127e0edc17c89429757240446580910da213cc00387310e661d643ce805b03da2ea6068831a972b251c21d894b172a14845d3c1210a552e5e42d89570b16) (ReplayFast.packedGroup 6 0x27c3968cbd8bca1b2a65dc9570b221974050809f0e521b2c2f2895f0bce24ec3398cb98dc622ac447886b16b12a9e41b8aa706351d9e2cd86928eb701ec3b388b305b21d6c02d4cb7884632d655c84fa9967188c6054cb18ca61a4a657ca0d105d2ade4ab8623156e302a656c5df19571b3c1a447698ed201ea54dca9b0db5328606280f9024d1e2602e80610aba158429287891942148c4af4ca98cba2ff2650c9371942256c36f88a71152213c653c947194b137c651c1af0b09328639987290db622ac447886b0a421c7421d867318fa176a64bc6730d8d2cbe5b286d68f131ccc2928523128e24dc4af8b2f192e1b5c2c38788992f01f44828b64965f1ca4371895b114e137c580c1af16011e2649b80f90e3a19cc0d786e31156229c456888f11522154435884f0f12176c2c2844b022d214e2c2874d90aa214a3a1c3cb0e661b7445188a50e9a1d0c3e9885b0a3a03e41a582ef0d9e0bc436b893f165e144419d841303b617042d98952965f01f448280ed01ce04223a2c06100ba1d142b04afd8c4a1be23a2c9630c260f2c399890500c20174467856315fa1b5c1778a2706060e0449f854b074e101c37e88b711761d0c3a287ef114a1f2c1f6831b035e031449b85110a522e2a57ec6130e2e0f2c3998afd14ba257c36e89630daa01740308563120a233c4528743116e325c4ab86f90dfa18ac1c88953165e167c2ce838d029e006a64bc8a50e8622dc36a89630e6624144678a19029e152c30a8c2b07192bf636a805d00c2158c4b18733120a017c467895b0e5e325c50c859b029e254c2a586350c2a0e341c883c90e0631b445b89370e8606bc57e4c9f802e053c6044a5794ae254a64bc95718f319d431286f9116e1d0c4448bea8c271ccc040807f00c201743098c790e4e1cac39285610ac61a4c4b18733120a018402f88cf192e0e1c17786d5144e0c0c64a893f0c4219c41d3842f0e0622ec3a287cb06360c6406281db0a221b942e74c97920a233c308860b0dae32545134c798c261ccc030805d12be31e439489630ac6325c64ec6850e49325e597838706062e3c49f4b2f92ae01fc02f827903ae07540e486df114a1d0c45b86f916761884315893f165e254a530ca610c01324e19b833b191b08041af4c798c261ccc03f807d00be01743928c79070e0e246498153002a323436b4c93829e324c36b4ad195a21c0a63cc95f060624fc1848905119e289c36a82ef0e661c94339895b00fe018402e8c790e0a325c2ae82250dba228c45288a70e9a1d0c3a288650f92213c64e842f0ba2076c18e80c5128e144426f8525145f28bc2c24c9d813e026c02f88cf12a6082c2c485dd042a326e49d8c998bda093264bc905119e289c399808100fe1a4c64ac47514360e142a54c79920a233c513873300c201744b18561192a11d42a586dd070a229450d87430c4231e264ac08100fe1a4a309c05f00ba1c2430983030791324631a85ae8c271c24399808100c201742b08c910e561c9436b8c93002e053c2a5838f0c2611e2649c08100fe24144678a190d25324638489630722323e56a895e991b184413c4c6d813a026c1aa852918d9322e37c863512a52cfe59f88b6991318842e64c87873a1bf2642c743116e2cea641cb3b127d3206432874d116a1be263fc9570d0a1b1a63ec6850b22255a63dc74318f322dc37c4c778dba18d44fb4c7594ee22d2639c07d120a046c05b810898e31bf40f488c1157a0c62637c8c3110d31b6076813098d715fc634c6fd18a72b3c4264c2190b629c2399c73312b60174030856f0ac2314c2b28c2112be319e630894698cb255c631c6750b22176a630caff188531761e6894294cb168c5324c218102241402e88cf0e4e148c37886ed184224ec1ab85e906a6317428f8b1b088a144400b80f098bb01f44828061119e042400b80b718af10d42884c2192b615944a384df05b630843a3c88d0e8e21442be4c4b85e20c6260ac43b182930be0628c608eb30f2c3ac86a098431c9c35386a50c4219cc33a8c2112ad2fee3e98865069222562ee880f87961d66339871e8e93039c19d473380ba01842b7856118a61594050809f0e52306c3a48bfd0d961b1c33989570b221ccc4af85230bca17ac3788953101e24ea399c5911202232c04886db11462294453874d0e861d14432885b109e17742ed857d0afe128c0d681a7042a087449d807b0bce1d944a389530e66111c26c8759185e16ba3a4cc5300ba01842b785610e52306c310865d12a631744af8bfb0aca027404d8749185a24dc097813101f20314076893f05e21b7c45188a5114e1d343a187450fa61f24427834b06360f8c2bf474980ba01842b785610cba254c62e895f0e52306c4ab858b0c42253c6298565112a312c33986dd11462294456874d0e861d24432885b0f12176c2d7843b0826147c288894701f2046c0628449022a24da44ac95f0c42240446580910d521b7438f88a3114a229c1e5874d0e861d1444a885b109e16bc2098511128e105c616857d0afe24dc26981a701da046c49f851f18c627f462b4c6385ee13cc3694c5f86b603b41af4c5d80ba01842b785610e52306c62985230dda1aa462e480f98be24fc0f4880f0e9a21945ac480f8f8e21642d9880f18c3104c2884c5f80c2233c190832f0dae1444204843498bb255c37685910bca))) (q (ReplayFast.packedGroup 6 0x2bd41dd8ce499cf24bc0474ce5805a0c3c21a80170032102462b4ce383321482670c30f0d1a1a2c48e88e7011e30042bc8af50e420eec66fc1991987330c2904cdd802e006462b4a339466151a3b2c8b10ec928e651c889a99b72a7c18c4cd9880e11e266bc02902e62bd2596c8ef165a265a66ac7290e56279a657cc010e2232bc6688af5005200b42894cd182e60efc2878523133932be4c988e716593256397871c90fb22c443e4c2191723082648c63905b21a9a640c2f30631315627d8aad0b6530e65238348980f1cac3764bd19706255a52bc6210df1289e3108a1985b61a9a42ec6350b1232042ed48338b1232423e9c3e70b091e2661c86d68e8b233c4828bd08e872c2c27d4737915220ca399c8a910b9184e3c4895f0e8a149c39b86d7120a1ccc309852100fa2d9239bc7330f12257c3a186130e8a289c39987430e6e1e244af86130a421b542c380f90e8a251c29389370a9e252c46789051432166c05b8953176233443e98a7303b6295c49f82f101aa0d2c657850294af1ccc3c4895f0c26148407c87450a4e24dc39b833b06720e441db8353128624ec0d783ed05f21fb45e247d390b2217c461888f0fa620d427d86d10695289e290852700fa2414040806114ad184e482808118aa1d0c39986d7144e152c3098c94944f2414040840b08891d163c4895f0e6e1d0c399807f00fa233c482851b0e4e1c841ef8c070dae0e043a28a26980f1ccc040890518aa146a3c3c8a90f0d1d16205854a8e6f1cdc3c4895f00ba018429185628e6f258c399851d01f21cdc49f8745180e250c1e68ab6980f1d0c399851b119e2414513840b0a96184e1c086128e8b1ccc28d89050102315436b47378e861cdc3c4895f0e66147403f807d120a02040308c6d02122d9405e86d7114e152c30787250e3a1d141ef4b018c2a152a55bc2f1156e2cea408c8a91021075e03f805f119e24140eb4ab791761f5c1a547dd8ff21f72409c59b0b951e263c4895b0e861ccc04080611026153c3948c1b12961c8438e83cb0ce631f436d88ab1146223c461886b0fa6176c2ee843b0a36148445380f9041a027c04d807d120a042410a834b024224ec368894704a232dc2f38952950310ec07c852090271d0c3c4895b0e6601f402e8905010201842b186db1156223c43588130ce631f434285db0876146c290852514af0424453c017017a3022409c73312c61b6c45288b9116e1c7456f8c068f13204c3c4894709be149449b86db1602229a409c7430f121ccc03f807d0102018440986db114a22e442d8a81156e295c64f83de94af233c4828a56956f2a0439b8813120a16843998081156e11142904ab7919e241450c86d50e861ccc03f807d017a152c1ef860f0c2a1c74384838c95031e243a1873710261b6c455888f10d6229445c885b0b0e1a54399807d0e4a184c3398a3d12a62adc3078a8116ad334e30a838e83af075c50c827899a30f2c3098c5c9027204c36b87330a4203e417786db1146230c3e98cd106960f2c309c7330c261c82668c52101f20bbc5ca8942992b01f402e8c6581820542409c43b0e861cdc4a5873300fa017436d88ab111e204c43586d719a2005c205854b128e054426f844f0846254c63286531929334648280810889295e55b8a5699070e9c18d4b2f8b1218d45c24831919e24145e886d68f1320c407c878912c61d0c399851b0dba228c59788c30ce61f4c392871d07960d2c17c8c078e8a250a597c43b00fa241445288ab1172223c45b886b15fa176c2f089570b0e162410682150df2254c49d8621165e027c04d89050102040c60383511905301e124820103ea111436b8c95061920c6399851c8f9302f41c447898e661d0c2a7894b0db6229c454884f1146230c3e987f11156223c43588a5117220c428d851d01f21e2408187c906960f2c1e687210c26250a3e4c8cf120a0bbc36882f105f213f449f8943018a0edc36b833b081a073400d478980fa24140408061126e04245b28017017a152c23c843b035e161436b85870c1e176c392869b07960fba3a1c05d00c2157439987890f92254c6688c0712be146c21d85890dba22ac447886b0bb619cc392871d0e121d0a661c445002e00642068c57861a1b5a603ccd10f92254c3c4873319a61c84376871d18ae31f42f586a912761c3c1c88c1f127e07a417882150632301c5fd4c5780fe020438e87210de21a4c4ad86730796233c0308cd70c421c3c6618391183e168449f8cd50fe222a417887cb0636031462b4cd78dda1bc44ad89470be2137c1ab869f126e22340d7888f10a2161266ac3ed07d606bc16d893706ae24ea3fbc7f70ff2215c2bf4beb911e22345f54cd38e4e334602e80610ac11f2602e80610f921582667c93b042a01041194ccd86062cca665cb6b15bd1f26665895f199a1c243e487890e660174030855d0e861c92666c7c90e661c72665c7c90e663326393871c998f0b6c3524cc5911e223265dc4df089d32c618186d68f931ccc65d8a3d0f92257c6588cc380be0174393870f0e42307c1e083730dad32c603f808119611f2665d8a3d00fe020465887c8947b01fc04087668f930174030855d010232ec3c48733120a1f2458d851a8f931b642e585d10bea076c100893f0db6229445c87c90dae14441778a3c99830c1c36b4cbb8d0a32ea65fc65d0142) (q (ReplayFast.packedGroup 6 0x1a9a58ac661162920164588804958701ac034866a9577151c2a282a102d6123c0374a99833206745364a6f8ab2155c0374a6780d601b41e04a5589be19d4312869e94671b7454c85de90d70e644d447d194ce1abe01685ce892b125427246ad8b122da2256c72b14661abc3e884ad0106021446489110d721ab460e871117fa2d9c310866515ea05d432e88c90022248c103833b05de33ba356c4ad0d5e244439586b9121a085438f86730d0a249c2c885dd10d6223c3ec86ad0d522ff41db891513d30be442dc3cd06911ab6395871f0ce612b435789110d72243434289270b2208542ee88671172225c42d8a3319ea1ab4042801300221f44376852315862474310865d12461694537885f85de1b5a35cc5eb182512b667a8a330e562aec67a872b1466217c34682bd19d617ac3958a3319ea1abc3e883cb14aa217c152868d057a1c742b28ceb095a1ae43638c3911be263c4be8af517f60efc17786d10e222d9c4f489a298731cac5198cf50d5e1f441e58a5510be0a9434682bd0e3a159467584ad0d721b1c36c82f917f630e2657c8970da530e631088d719c22bd45b3817719a12fee10a885f057a1a343958a330e3a33d467586b90d8e1624310856501120f2c3e886af0db20d245fd87d50fb2230c45c888f10b2212c44b886b0bbe29bc657870b1986239c61c4cc38a46339261cc62115ea05dc21d871116ce05d44c989b117e216dc0ed833d06761bac1aa8b650a3d2fc6223857c94df29bc2d78b05884626ca256c5e50d7223bc4e588ed124225444d389850d8e2bd417c82150c9a2cb40ad834913aa2d9c3ea87d90b22270445c888f09d61f8441e886b0a6a205c29985dd026e0da4256845b072a288a42fca3319ea217c0474a498b22292256dc1f50b992b0e5fe86cb077a0b9a4f4c5890c421c2c331855d02ea0cec0ed8c550b62108c42c8bf11341217e39585790e3a19cc0cc8a6d168228cc67a8a5507961f44661852108762c6c222840d0dae0bbc5828bfd064e0c844f486ef0bd62b6c2c4885f130626042ed8ac314dd2d7643685da960b19cc310865d0d521bbc1a98adb0b12217c6704adb93aa26142c8885f842a30e42ed47d199ea28cc395856f0e421c745a08b5d0d1a023c0ca81990a8e152c290855319d91abe67a872b14660c3c357856f0e421c745ae8a550d1a337c04746af861e1cac3e8885f0022004c46489230bca197437786ed0e1a2ff4291817716be1abc1dc855d13d2124c102823f0d95217e67a8a330e562aec42f87d119ea28cc52a8adb0d5e148c2938bfd0cba272c4ea89a7138225c4275859105e6035441b84fc958f00f4582485f99ea28cc395864d0d0a2ff438f8ce906ea295430d801316c11f4667a872b1466162442f85230dda339456d85eb072233cc1788ac70fa1217e2c48cf50e5628cc42f862117fa1abc67982f10fa2246448f891d084633c627584fb106f20dc53788551139217e67a872b1466217c6788cf38d1a0f6c38f4cf185e233bc3e8485f99ea1cac51986af10be1c445fe85eb093613946788cf299eb15dc5284cf385e233bc187808f0af2337c3904cef8b1233ba678c2e30d1a1b2242fcadb0a461abc5fe862105e2217a677c919123e28e448e4adb8e561abc5fe865d0c9a188451986ed0bd61aa438e871f0ade33941e582f115b6217e2c4885e99cb2d9c61bc029005a144242fcce119ca07a42d8885f111e20d41c989a31342269460bc4eb182d2b6e4d3839305e630da357cce90d1a1a2c3428a330e561abc56d856f0aa61c845ae808f032a06642a5852119db102c23c4adb8d5e1c2c0bb8adb0e5628cc674868b0d1a0bc4342839119da01b4032829d19de004c4938591158e248c2f289e90dda14145af4cef811e15e4390819914da1572563c03b007e2464563890c99db1abc0bb830f078133562118c5493d317942e946af8e5628cc67482f118020a8432e86630d521bb429386af0ade1c842a3819502d627a256dc72b146633a434582f1061e17ac37783570d5a33b4150870b0cba0f040b58ac50d5f1b6437b8cd50d0a0e4435789cb12e2275406a859114de2b6c18d4ced8e1a1b2c0bb8c1f85320f02356c6ad183d33a6519872b0e3a1c7c2bb857919d20f7c15e8ceb8d861b2433184e499d31cac519871f0e3a15dc2bc856f0bca17ac35c8ce8958f30fc563891c99d30f2c1c883df057a1b1c310870b0c9a335c66782f1186f33944ea89c11396261410a8591186e29ba672ccdb19c316244bf898314722602667c5230a1d28e62118a3914dd1ae635c8c1f89ca124c3864a338e56017402f8613197e306c600871112a60e445198943199e1c7c1e08613183e1c42667c62112ae162c39586a90dde1bb42938bb1045e24dc4a385b510b6217c45c888f0f4e1f34640893f06a6333a519c72b0c261c441c88c010c4232fc4a98c1b12ae162c1db893f14661aa437685230a4e2ec4117894b126e16d406a82f110c62af418d4a33997e254c050809f0e561b242f5893b05e2336a3e8c08f14aa15e439046af8e52300435486af0c4216241c887d1084630fc2d7885910be230c44787cd06360c6406a81db1212234c4b28049049a08345fd47d198020e4434688e3123225ac57a80d502d60c6c51987d113661fe4275883909f9336e0f48cdb18b1335666a8ce11802335c3318513005a) (ReplayFast.packedGroup 6 0x35fe16d83ea9afb16444c34d7b8dba27426bcc42f082135de2c889d49aeb036c39d87769ae704e450a4d7189be11526b7c2f10ff1253e4a78013001e00444154d6d85b622c26b5c429000e200a6b4c7bb10e2205c3004d678efe1da26b2c6210e19358e21284fa9ac31b7c4558a451889357e23187391035357636d88a51ab716243fc48c9872623226acc2f90691355e133861a9aab15dc2bc80129aa734fc206851e9aa30f341cc83ea97f709d45fd4d4f89ba135c5114d4d9352352e1e6836a9a93065c0a94d47858a0b240ec4d459a42185a6a1c08d0982350630f88b904ed34fe01f803b0a3d34f64ba8a5512d534ee4ba8a1912c934e633a85fe9a6f03dc4a94d358b1218ac2d74d338b1616ba499c93313ba18ac4eb46af80561aba698c5a31a5b0c1436b4cff8d621adc30b4caf8b421b5a5e1c3050dae073419a4b53866e0cf418282068097026c02549338c4a18d44ea492f8012002c186492b8032075423b861e924f16842d1801a9247247c2b0850c923f14440ba850c9223101c2158910923b321c37c8635132d24161ce8635120a246658686fa922b00ac014833c9223185c45c8670921b18642e888b3839222ca484c35516a625d2482c1e914f5240e19c8337053a081a47fcb9102fe1d92475c4350a19232617988c583d20c62461c3cd07d522e630b82950c3d22ce148820491630be41e68215069222a63f683ea91430bc4696489f8c262f0a00dc8f70035226e473889a913323fc44c488191f6220243bc8f310ed21564718854908f236c423484191a6210241ec8ef107920ee46b883a905b237c416482b91d620aa047c8cf011d20a64678828903f233440f4039804e00e2017c8c7005d1fae00e87ea913b00ac67f404b804e012a024c0270091011604980448087024c02140478126011a022c0310089010e0188042808f00c4023408f9192023a009c013011d0046008808e801f003c047401b9256006a44dc91d00352266499801a910324bc00d4877924e006a42ac9190035211e488801a9083242400d483d9246006a41dc90d003520b648a801a9057247c00d4829920a006a40fc90300350216042801a8107020c00d403f807e006a01ec03d003500e601c801a805f00bc00d47eb918a006a043c087003500ee01d801a80b71fac02d40078fd6001a3abc7eb0ead1de63f587788e7b211c39e4755908e1d5203dc88100f51cfe440873e8e77220439d47c391021f0a3b1c8a10ec51ce645087388f4322843d0477f91421dfa3bac8a10ee91d4e450875289eb22cc27a4819916621da3fdc8b310311ece45987b28f3f22cc3cf477391661dca3d8c8b10f611dee458877a8f2b22a43ca47f9917232ba201c8b908050a3645c828c838f22e40e341679172059a05ac8b901691f9645c883c8fc322e43f0475f91861d7a3ddc8c3107506363fc818c8f371fe43f2478b8ff21e2a25ac85509691e6642a88408da7227c3694797913a1b4a3cac8990da51dbe44d86d289eb20a427a476b905a13d23b1c82b09e912d640f84b488071fec201428d8f760a320e3c79b038d1d7e3cc81c6831b1e5c0c641678f2a059a05ac76f016901ee3b5807a80b71d8c02d475d8eba016a39fc75f00b5001e39f80068e7b1cf4003473b8e76001a39cc739000d2fd631a8bf493fb00d44fe4c5b8182316a398c0230e6128ce2c48a329a4b166c6924b2d8cba2cb2572c30315c90406019810085bb025c16e40db8042036a06ec02101b907b601181ec83df008c0f74441806e1102214c0250851109e0128426808b007c0224043803e010a270c09909c1011e00f804681b3008406c4cff852233fa24ac0a109292c6e01f8b1a98371ca460d4b5f805a2d7a5b2c03b16c9139e05084e6888b00fc2224437805a10da025c039009513a605084e889cb028427240f1805203c2079c02901e503d601480f485cf027c17342eb813e0baa176c09f05d906ce04e81b2836b02740da404980720122535c27d14d5297e01f8a5e821300ec0844223807a088a219c02d08650ba604f82e8836302740d84221807a0882112c03d044910d60168434887300b421c420b8056082a103c02b040d08260158208840b00ac1024d018052340266cc48b19b134be2f486f28e6316242c98595000e07bc39888b10f3934b636782fb03da16c2695c1770ac634a603683c89a4f11cc2a24a8388e6187244bc8b9112e2a0a25ec6c3097a1b2a447c473099521d6447887495a32b4436f47cb91521f2a439c8b910e5349632a86170916172a691c0c702253486327865100dd347e504870e9a3b09b41c347658eca01ea68dc29504f10ebe1d786fc9a330adc15a83489a2f03441d7831a8ec3016c42387609a2b1b342d74d138c4a1bea688c583111b223444788509a1f2d2c34f4d0d81f20d32685c58913812ede5db8006964b2c941c3480191422002684c2ab05520d22683c273070d34161c883868fff22cc3ff4d038c46270a680c0b902d203d267fc1c9041533f60e881cf070d33ee36a859b0b3e33e613c8386916f22e445b86fa99ef19cc3924cf5843616542ee4cef84ea0e1a676c303070d33ae0ed831899d318944e147c986161f22672c56f0e4933862f486ee98df18d4661486598de219266fc471082133462c889c299871a8437d8c39959e22225fdc38f070e05ac5124b698c42)))) (q (q (ReplayFast.packedGroup 6 0x140c41a8839146e2af418e81e911ae17ac597801a9df73bbc28188e6918b23143e588bb1df5320e2c78a14918b1b5435788ef1dde239c177800d0016002464180d511a6149c379835710760e9c4624c8385de320a48cc91906353c560f482db1d761fc41f54f1391a63c46098812d031e06c26c4cd8918853c3e10a883a9e1b02341ef4f0b8c6a137c37c88bf0e9a328a784c1af074e161462987029e0f06542a54f058c6a006a77fc6d5005a00ac2e78eff0bca23da61fc00d001600242f5883b187e238a781c425083a2852780cadf1de13bfe36a802d001a002c0338009005639142e786210bd2238c5f18efd85b620ea77dc00d0016002456f882d06062cec4234ef98c4218d42e888ee9def1bf477acc3311693bb626085489dcf00340058009125e0c847738eed10813bce0ca83de9de3236c181882c9ddf148c61b4eed925e237c48a8391079a3bb40d78565001a002c00484ad11c6006c6218e5b07d93bb6393800d19921c8416583df01163bae0cc8ee9888a1482773c7271dcb149c3784191832206c2771c64107521c0a605c1eb18153b8632b865500dd3b7e07683369dbb0e4419d4edb877a0efc0374a758e1e1c341de83bf14e92d1e387870d0b9a05dc5a34ed990ce177a76bc3b9077629bc03784990e193b562758b86916f0e9c45b4b7d96fa1f3a769c7f90fa92a861788aa106313b460b6838c9d9f0bc46414ecd87120a4c1c74ecb85e20e9c66d4ec9873235b2763c69f1d8b2a5436e42af855e070412f4d1b95d20e341618d1a9d8708042e64ec198323afe57b88889d7b0d2c75083d50ec93aee39987cb1d7316c436783189d6f11fc2134eb58402195c32a8335067205cc0374a1383c6284a759c3ad0c821bea758c58f05ea1fe2755c0371d553abe1fa84409d5b31ec4444eab94423a92754c8650d412aa618d8aa909f93a9e0c981089d4b12bc751c18b13f13a861a582b306993a7e06382f706352b86287851102ee2b8250fc591143d350636a8d409d3b0044009803a9d37147c2628b1a9c0302640498e009d3313ac74bc89715693a5627585349d2702dc0784e91818a3822747ce7706d13a3606a8e089cef06ec13f82609bff39dc45e4c8983b6322259bc021003e2cdc5458dff11a13a2e31a869e9d1322d43dd85329d0f1e6c4604e858b261e52741c139026a036a740cab10f2d39fe16a83ea9cfb0a841e04e7b880a10d2659c1e9196539e655484fe9cef331434f4e438132390a56bc66715ad39d62118bbc9ce713ac44b4dbf884a18dc6df4e718c761be2737c3a10df939b662986f89cd706bc1f74e6989de029451f420f8b2a083c2ee4e67880e399624584349cc7147407c8b9491870b6c4614e5d9cba2322730c7530eb9397e0d780da9cbb2be43f788c29cb71d2c42b4e59879e288a72bc57d1cab060c2c24e5389ba121c34f4e518b2e1ce2727c0a502013936292850e9c9703e455b4e49959e1f52723c4df12fd391621985d0961b2c3418d4e43812e1a92720c0991a9d38fe40384409c7b137c3524e3b872635fa714ce290a8938e632585ca9c6f1dd406d4e358ba222cc30e4e3393be162c4ec4e318726300a717c4db0c4e1a7a716c5a30dad38ae09a85349c53065c2a44e2782d202e40784e25842a08d26b8c037006235c448b4e238ca61c4a710c40b097e11125f6c6dd114628345f64ba98ca617421cdc2f307362ea270fc52b0a39379e1798de69c3b12145114a11842a284270dc48909c938661cc8c029c2f24fc00780130022211a70ac1e70c8229c2709c8a51c232b3c56f4e0f957a23046434e0d8e7e1e4c1a58185015a04f2705c041022d3826525831a9c0f004441d4e0580222202701c6dd114a1db65678c86822b008400f876d0229380622b89449bff1f3c57981149bfb077450a4dfb885e14326fcc4ef019e13f26fbca450edd30fe2c48c3e9beb034c08c4df38e221c3c3348a2a88a7108c2294def884637bc65a4df18b1e16345db4def89da13bc5db4ded8f9e2ac43e68a371bc937ae2cd85cc9bd31d943b487391baa2e426f3c3931b9d379621184fb0d9a29ca6f1c2ad056a08c26ecc6df114a2a946ec4de187f61fe26efc6df114a2a9451f85031b6610945c84ddd872204cc1b54ddb8eca2e4421285029bb31d943b48b911baa1ce46ebc4ef019e28fa6eac4ed083213ea6b3c34b1a32359c0804dd3884616da3dbc13d0f6e09826e8c4230a05373e06a8c031b9b2bec18d4dcb8b4609ac30c4dc98726069c1f64dc781ae0c6a01ec013001e00f26e2c59b0cae17426e1c04108ad370631b84dd0d3d36fe0f485b695771c4455d870c9b7b130466c4dbb8d9a13e42d94db9960a140a555c0d515562e1a6dbc4df198d36d662189b29b6713b42778a1c9b63310c4d84daf82020d2a6d6c4f30e71191e323805b10f536ae29186ec9b5307a46d24da78cea30626d2caf715f216cc617831c9b47165c6d0c4f10ff1367e109820f13f53676266857c9b3706b42bf4d998a4a14326cbc4d90af936562e785cb053e08125b1cb6309c9364e0f28318900b20143fe4d9185b62ed26c5c6531b1629bc3864d8f89e613c409b89fa9b1b277426f89b69b1719a42cd870f053a0a4c2e886190c3a10bc2618b609b132c8c27d4d878fc620fc40b83689b0b166c329870d0e1e172c24b8d8382ee15726c0c5e50b99) (q (ReplayFast.packedGroup 6 0x20b4393871f0e4215bc2bb85791a92023c162838e9ebb1bc437685e906b135962c484231aca16ba7adc0d51eb30c6c3e58f5791762cea6f6c0d51bd93d561a68f53941a212a7a8c0a702753d3e016802b0bce174a3f3c73f0fcd3d361248f0e9e9718fc37c4f498b1627ca7a3c5870ff13d0e615833a9e7f30cc4514f37801a002c00484eb1e6d3cb629281089e4b19d477cc59118813bc61e58d238aca1c9261bc3d11b91058e1f7816307d51abe16a8d190d491456006800b0012145400d8f3d001a002c00486af11023c94456874d186e239c77882ef1146283477c834b01f20d244528af9154a348c28a801b0daa2334463802d0052009c00e802b0b0a15f40d08183035e06b446981271e7e342416d83e711ae0d444238319037237a42598ec702021884796877c9e7f003400580091e4a228c50688ab198a145400d82ef0daa2334463802d003a00ac35286a71a3212cc31089f91e5b1744510863711dd3bc677c800d0016002479288af0e96145400d82d91de20faa61bcc370b0a06bc7964ef980160024006851500363be479ec4df10a93be677c83cb0e4a19cc006800b00123c9428a801b1e7722b43a688ab198a1a941f285849df33be4006800b0012145400d86d500ca00b40158f3b0c421744477862310ee3cfc7a1870d1e7a185c30e86911e8b0de413b4f3d801a019c79e4f43801a1b5403387150c2e13047a0c56f08ed3cfe77c86d5001a019c38787130e2a185c79ec4c10a7a11da79dcf25115a1d342b28d9b001a002c004851500363c944558cc51e760b645f1800d0012002c42a4ef1801a002c004839507463bc279dc2ef001a002c004851500363c944558cc51146283479a88ad0e9a15942be800d0016002479288ad0e9a159428a801b118e00747208f39834e15fa79bc56f10553cd616a8d190d413be6004800d0016226479a882d0606211c79288a5159e3be45004f359e6a22ec5788f249e6b3be4799c3990df53cc61ce8ad09cd3137c2c24d23801a002c0048d2301f6234c734889b1e5f149461b4e69801a002c00486af110239a4691cd2311ce0bbc006800b00121abc4408f25114628341a58dd711b60c0c1e688de9a470bbc006800b00123c944518a0d069622b45798c37079a20b418188470a4a21040d78d229df3003400580090a2a006c36a802d00563be2780c1eb07460c62497c21b0691145679288a5159e1452479c2730c31145628a800900160034394889916763c0228acf25114a2b3c004800b001a145444c88f30e3e1c740ce800d001600242bb808f15be33cc41645158a2a23cc38f871d033a1594006800b00121abc440806300ce15bc2bb808f19e624bc19087110aba30b461b8f2d8a4a234a795c1af108123ce339800d0016002435788810d1a1a2c342808f11e6164436e88ab148a176c21d85791dcf338c390491586e60f02462cacf0df216a655287f90b5213ea28ac515118a24547738f298d1615dc38e4f2783d22fe2792c00d001600243578f238db62202775c1e917ed3b9e0478cf3125d24561ee892e8a2b3b9c48a839100c600a40138eeb03223c8c46981270a2a3bfa791c00d0016002435788811e4306bc57683ec9dd70034390871d0d1a1a2c775808e9e3f1a34345808e9dcf0f2c462c71f0e421a343458579011d1abe46288db0d5e2454181806300ca3b9c1e34f1d9b663c6e3ce81ec8d5f231446d830311be3bbc47386d5001a002c004835506a6210441d83cd1e361bac47186af11de108c78e801b05b6137c7358dc3102a1fd278ecf1b11c63bbc47386d50dd61abc4778423001a002c00488c511b60d4c41d835510820104374830311be0f3464b4f1b918a236c18188df079a0034005800906a620ec1aa88411dde239c78d86e71e3a23dc2f288e311de01042118c978b1208546ac87d50fb22bdc3d58b4d148a16bc11a84570bba188416784cd192d3c7646288db001a002c004835310760b6c18188df079a0d5442082ef042a0d243ec87ab046a010442a4f1b9dde239c36a86af11de1bb446288db0606237c1e6800d001600241a9883b06aa2104395800d0016002400d82db11c639ac26f804108461fc440884569dff018c01480271e212a9e2c6858f14392316004800b001a231444c8727154d37b60f48ded06392a9e55386ed001a0024005852710823bbc47386d50d5e23bc06a88e3084606bc78d8eff00353c6e00680090016231478cc4ad11313bfe26f8b02981f07a46074aa7801a002c0048aa711de17a441d85e50036231444c86d50056019c7778e450ca623cc33a85910c4239e616d82151d521772607c42314e60c743668e78954f0024005800d118a226455384ad11ed2a9e4718eef11ce108c004800b001a231444c82ef1dfe162478b884101aa303c2d786210e1e0e4455385029e2f149c789c3570de13bfe34a85a70be13bee16d8c3f842a08c2462c00d0016002442a8f19118a3bbc47382ef00c600a40138eff11de30fc3738f1701aa3c4a61fcf190de20e9c77788e71dfe23bc46282ef187e0034005800900363bbc4738eff11de108c46285f1165e0d5c43088411562035477d4eff9dde3bfc0068eef0daa00ac0338e450c423ab278cc8c51dde239c17786d5001a002c03380090056149c471884101aa3c5c4778e450c423ab47778efe9e2f003400580090846) (ReplayFast.packedGroup 6 0x108c28184fb02c21b4427784ed1b761d741a481b90e713b7601688db0a2a00a40158edc9dfb06e41a448fb8b0a129427048d3882a2852013c00d00160024032888111ce00b446d8029004e00ac36f88a3115e28343a58efd07220fac1f682cf05b606840d788d711a60d44093824901f208341a748e78012003400583cd105a00b447d88da91c716143fbc69d07e10196473802d11b61454014800d00160024015833906760d4c1aa86e9072220ec420806500360b6c47183cb035e1c841f885650fed238e006800b0012019400d802d11b61454014802b06720d54420833b0722238c3fac1af09be0fb442987f480cb239c28a8029005600b446d83390dd20194006800b00123c3c1e583cd105a1c7c67987211e3e1a1413c8197071d3c3e0068009001600b446d8515005200ac19c835510820cec1c884ad113206bc77fcd9307d9239e004800b001a00b446d88e705f220b447dce0311f6226277ec02d11b61454014802b0675380e28a80290056345e1db833a91f70024006800b005a236c28a80290056380c45d88bf11822bc43a6874b0dba23ec19c833b06a60d541c8883b10822ed40d782db07da15fc47b83cb1a2d380e01688db0a2a00a40158f429bdf107427d48e7805a236c28a8029001a002c004802b11ce0f34416833b07220edc44c86fd005a236c004800d0016239c28a802900560cec1c88339079622ec45f88c115e21d343a586dd11f60d4c1aa883b10822ed40d782db0afe23dc68bc5650e561c82473c02d11b61454014800d0016002401588e70fae1f743f888af0dba23ec19c833b06aa0e44601884091cf003400580091a2e1fc45788f2311ce0d226c9cacd0fdd345e1a580f9005a236c28a8029004e0034005800900560cec1c883ed034204a47954bcd89d613f2473c02d11b61454014800d00160024015833906a63c3a3b3c3a31b2506461ed8386811f0e8c18c806785020faa031c055074a0fc473482dc805b345c469800d001600240c8852711021b7c457874b005a237c1e683931742380c0d08def113100b6006800b0012345c46981910a4e22040478f2f11ce1b7c4528aa511c60224045830f00ca018c016806700562f340ca8197029a20ac2ae84eb09f6108c47787210e4a3bf41e487070e521d9c2e84efd8a2a0194005838704f2388c6a4c6850e5d2f3604783dd011e0c3c28a806500c60e241c883c90af21c8468b88d3011e041479788e705e2003400580090322149c44086df114a2be418d80cf0632371c457874b114628344558a45198a238c0bd85790e4a1ca40cf86730036068426f8bcd07e233d466386af1dfd064668b88d3011e04140318029004e04a40c8851c979b1454006800b00120fb45d083911e992cae2928510811f345c469808f0012003400582f10a2a1b5c2c38b2b0a4e149444088e70dbe3cdc79f4b2b8a2a345c469806303621b5c0168029004e04a428880f911ce023c79b85870012003400582f1165622ec59d86d30ff222643ee88a5069635247914b2b8b0e1e52047cd1711a62f344678efd0722023c59588fb0a4e1c9c664872114be146a595c3a50746345c4698f2f11ce0bc479d86df07ce228c506834b16560d227b5ce6100852cae07c82f10dbe228c5068d09115a1d344558a450a2a2334463800d0016007400486d70a42161c21d8445093e294410d85db1bb2006c0c48b2a9e77345c17886df114a228c4578aa5141a1d2c1a5834907de069c6eb88cd118e0074080877d1442375410d8bb69dfb2f3403181b1001a002c0048def07963524390872511021ca43398efd00353bfe36e88ad0e9a22ac52288cd118e00741f282d91a9e37643988583095e176a77ec6dd11c6137c79d4def9a2e234c1788029004e003400580091dfa0d2c07c81290a4e220436f88af0e9637ba77ec00d001600243eb87dd0fe222bc1f58f23001a002c0048527095a3bfc00d83571df937be1f681a707d6345c46982f1061e231c0148027001a002c00e800901f204a409385270a4a0d6c44088e311ce089c36f8dd7114a228c0808af9141a1df418c83490f3e0a040dc8def03dd2f3603181b11a2e234c1878065001a002c00488990792023c5e68527171e22025e6cd1711a60bc40148027001a002c0048eff025203e47b58bcd11013dae1d38d1711a60034005800906ae20ec59d8be185e222ec46087cb0fae1d2c18c8be1068d023e28a8065001a002c00483cb079a20b41c3808f0e493da664287ee9ecf09cc30f4f658e962e827b1c27307b60e3a7b0c3d3043a0d226fec1e51bf9371e1d28dc69ebf06840944ba1879a2e82047c2c5011e1a3c13c4f4d871220b2777c41d0e7138762c887969a2f003400580091dde2204187810b06ba0bc4013802b035e1b7c45188af141a1d2c68b834907de08341678f4c9a2f0024005800d1a2e226477788810dbe22b43a681af079630b42c285650e421ca447184df0035345e006800b00123bbc44086df115e1d2c456874d114a2be456781af05e20e9c68b831918062ebc1e983d5035e2334463801d185a1c0c2c284a51c393bbe178800d001600247af88991dde3d6e1d38f5a9ddf3bbc44d4f5f82160bc44678063001a002c03380091dde239c6a487271b9e379c1c8882d0e2215742b7871d0e420f7452f81090a41352628a8063001a002c00483cb079a))) (q (ReplayFast.packedGroup 6 0x1c34310869f11221d342c181af18a1227e33789530bca227c3108cbf12c6167404084450cd6148c293894b126e1be445d88bf0e6e1e1c3a6872b035e14542bf893f0aca1ae4290893b01f2382a44fc0a1013e1cac365466f8cd6148c4a589471746256c2c38b8112ae19bc44f8b7512c519be5d1895b0b4e017c03084ad0cdd2e065d1895b170219ac37285870142027c7cd8fab0d8d2e065d1895b0b0e028404f8b811f361b147d5c6210c9a2dcc4b14f9b97461a144ad4b819746256c2c3895717022dcc7cd4fa78dd209425d1c66b128e137c291894b0a4e24dc2c38fad10c21d347d58fa71d7e19cc5d14fab8c26188431a8faa9f5b19ac291894b128e2ec430985870b5e2cbc3108fab977e258a7cfcf950a2519ae03086130cd6252c28684091f3e10d27d4c01d07d919ae3358fa51f3e254c3358fa9128e3e9e2c38b731f4d3ea67cf89530cd618d47d3c72712c53e7e3358f9f1f4b1cac4ad4fa3829e15227cfc59b12ae3e7c393866a9f430b6c26f86a5111621a45ac4f9f928e3e764b18f9994aa22245678afc9d7f137c211869f1d7e16ba335c6ed0c260184335895b0bca254c4a38f950a1a252c7cc8f9b895a258a7ccc58716e631fe050809f0c4218ac63f4f8d8d0a255a335c6950cd6258c7c68a3d0b361c744ab89470aca3e4e52a88910e9a310a7c6c6f10dda3e4c7c6893e9f2f1b4427e4f9392a619ac4b186f10c2601847c9893b06ae24dc1788f5b129614347cac40908693e4e31a858703d216c47c8ca37117a28027c6c6951e2b0d4c2f8466b8d2a1bb4309807f00fa017c03087110e1a16e433586090e3e307430987110de21c3402f869500c21bb42dc866b0c121c7c1e589530c420e4403f807d0102385c78a82f112760d5c49b8f8f1b9e3e327c7c4091e453e36286894a9f1703b42874ced876e33b27c4c6230bfd39964f88e649f0f09d430e4f7f86720cd40b98f7e9f0b0c0c19a8f8387660ed40374f81860a167c19c83350b9a173c0b984991eff0a840374f7d87b61a443924f7b8b3e17427bcc5230a193dde24d817700dd36b62788dac9eeb0c0c76f4f7387721c3a7b8c7110e1a0eec57a4f6f89d627ca7b6ca09077e1c427a7c63f17b1216e42d89ae8b6f009401185b69e9b044417d87389e8b039c07781529ddb3bb42a34841926e0044009800f10813d0617883489e7f19d44cc4f3d92f6266c6b6898e9e7717ac02f80610bd219ac03f822503a238b279bc09f0136093437582489e5f104c28980c5023211244a34a758c421a64389839107e100260048a749daf002476b4edb80123b6a74ec0091d392b5e0048ad69dc300247704d1f8012347a75ac0091d692d1e0048b4695c300245704abb80122aea6f9c0091be500f6004803c9b1700246c54bfb80122fea042c009010935160048d4481070024041403b801200ea043c009010d34fe0048d3e807f002401f4d538012354a537c00914dd2c560048b149a4300246904b6780122d9a57ac00915e928ae0048a2a94d300245344a2d801228b2037c00900dd28960048a24941300245044a29801228a2795c17702da0e2a791c49908693c7e54b8bbc97e71b6c4558cc517e53c3e4528af7118d3b7620988c69bb700246ed4ea3891611da707c2931e89380e14c82e89bc70b3c1264ddb8a4634fa6ddc29104ed303e332870e975305b40a94abf85e22afa596c4a51d452abe326801b155e22043108b2d00122ea455788810c9a006c329883d1052282431086dd115e1d2c4568af3114a2a9457b83bf02b600bc40f87eb14e219ec0ed833b018a03a40778841113606bc5d7867d022603f46ed4ba9955e2204326801b0cb2188400483030106021404383df165a19cc6a08f410e492cb679e8ec6955f00244148a09077e194c41e865b0c421c9c3888559145605d444d882b14260bbc2c48a3910a9284e19b833b06a6081a47bc425083a284a477c2131bc61772473c1e305ea0c72467c0d5119d237e7078a7a919f108c55788ce863f0e8c0f5831e831b04dc1e8818c85af0b5c0f3823091b71a1438f48d785921c7a467c1e9181e1b3c53948cd882e16342d945159eb61b445c342b398a62cea116c5890bb901963948720805b1a3c2b9872480571c943588720805319d4013c2db074e330a00ecacf0fdd003615982a907d5002e2cd8ba8801314544678029001a002c004802b005a236c0328881004e23dc00e88ef06760e4411688d71e9e18845968ad1113108b601688db0a2a00a4015833b07220854466401d801a002c004801d10a9044617e84ef0ff10076006800b0012019444086df114a2bdc088822d003a1084463c5890b5d08b6006800b001201944408edd0222239c36f88af0e960fac4528af7050229c2088c8e7001a002c004806511021b7c457874b1dba0fac14283ed114628344558b4d005a236c28a80290056233400e8421090a18fc22b8899045a380c46b833911be0d4417c884102220d2a00ec00d0016002403288811dba233447386df115e1d2c1f683eb118e007444d48cd801a002c004806511021b7c4518a0d114a2b3c473802d11b6356441686fd1c06226200ec1ad05521454014802b005a236c19c802700ca233400e8a210f7e0b741138f2f06bd231e006800b0012019444088e70dbe22bc3a58edd07da228c50688a5154a2bdc46688c7003a) (q (ReplayFast.packedGroup 6 0x1c3438883910c4201fc03e83b7128630741e6871f07da19cc5f587f284571b6c457874b115a2bcc4558a450c26162447185b9035e08ac2ed8a750c421c4c1c883b718ba0fb253ac589193216ba115c8e30db622bc3a588ad15e622ac52286d90b4e184c34a8589013e026c0d78a7514e216bc0ed84131932177c1068513018a04641158c9a8b731b6c457874b0c2601fc03e80811c2e16e45ea81af14e92f56040807f00fa385c47186db115a2bcc4558a450c261a542c48c5914e216bc49d81db17aa177c64cc1af1e5d2f5636c85a7013e026c1068c988b73238c27b86db115a2bcc4558a45198a16244808091119608b42ed8dc10b7229c42d7869f0d423f340f583f509be135c15484270ffa200c50e876500b603fc5dc45b98db622ac6628dc1148a16242ed822d115e1d2c456874d15e6184c04888cb0c4218e43898391035e16e40068c031d560d145dc48e38db622bc3a588ad0e9a184c5ea86210e260e440d788e29faf1a742c24bd58b122f527eac0f700fe017c3898619076e34c413b4d159a2a13ea7e9c2f1069934de2868d370a253f462118a3c9f8b06bc26f80911196010416d8fc5046a1eb43d587a915e620543f9888b0232370c22a8bb51cd61a9c352816508420a2c15b8eaa9f9f240404888cb01fa03ec4fd4fcd8b1e06e42d84fcb8b16188c5fb4fc99dba1432610c6db18422292787cf0f0db523ae00b88ea9f8f005c0784fc5808206bc16d84df0b06213c42887a91022331411b8dc30b5a2f8a7e1c28505160fc27e0c4850b093efe14182dc9f7b2cec70b4fbb8c722e427dcc40b08893ede326870c9f6b149428e4fb3818a0c6c076893e922310bc4884fb187561bf27d7c41f09f53eb604e809b00ba04c409780b701e93eae480809111961d6e16a875a9f3f18f416c86a09f3b23142144f9b875218f45684f9383f60cea7a1c4130b953a362098b4a9c172cec5858bcc845f11d41174d0180b6212265fc1db0465329e184882899171294259869e98cf11d42a24c518b122e123acc75907d52f7616d83f08fef0c8436b466b8b221802117c1b71051075e1db8bdc81ef19ac4af81d712c6184c07b86211802256c1178c668b731fdc2c140f78b72254c335895f01ee252c36d88a515ee161c5c44c4985f22e52590ce8d01aa2c82117c5650b72254c335895f01ee252c2c380810db6229457b894714e62f44117851a97a31034222422f81ee16e44a9866b010208bc29585a30b42322c4144bc7837207b25d1c28507d52dd60e982248cdf1b6c52685b281ef01842dc8f9503ae258c2dc86130a26254c28680f70b46168441480e3126e19ac4af80810db622b43a680b7128e31442b28c1b181a256a2dccb7503ae258c2dc866f12b6213c5d1856518912e8e5ba81d712c616e4337895b109e167c2ce88290102322c65389368cdf028404f865d0e521b2a2dcc5b90cde256c30981d71802258a337c6130b0e19ac4af8b750db622ac522859b12ae19d42ee85db087616e442787f10b3e167441481d712c61c4c1c88947087a10fc337852117371594621466f814602444658103126e27f41ea81a307d9075e30981d6841f053c1c641d78cde083c4a581d70a1a102404084450a35083e10780c503ae19ac4af807f00fa02040308b9b0b36167423c8545129e2ae655c8bcc9737083c062866b12be28fc335895f041e075c27b895315d622ec03f807d010213ac37c894f0c56151c4ab8b9b1a012dc631585b0841f19ac4af8ab503ae19bc28d840d0a3a2e8c49b850f129601fc03e8081154a2b3c5b88829017a151c4a784eb041e1be45c389530c5624fc5cd89569747075c04e866f0cd6257c04d812902061b7c4528acf0a3610344148b718b3e168c5e889528cdf01f403f808103ae0184337859b0b3a11e42a2894f0cd6257c2cf882900be09e436a8c8b126e1b7c10788a512962b3c22285210dfa02dc05e83910a260e342e089430676321c70b420f89d6166c4ab866b12be1b542c380a1013e1b7c51f88a51156031406a8aa5159e291449f84fb0dfa1be457e848707220a2c310895b067616f410086c5127619cc10785db07ea2f1a337c1d70cd6257c03f807d010219bc2d185a110521b6c4528aa515f22dc470b8ba31296322c49b80d5179a253c51d894305e60e7418d4c8b82063ba25d1c0810cde168c5d185a11052075c28980b718a316847744ba380c23e525b8c66b12be19bc36d88a5154a16842d1882900c22dc47cf8b9b8b42168c4148953129619ac4af86db114a2a945b88acf0daa2e6c0ed8f42973719ac4af86db114a2bdc2c38b9a96e3075c03f807d0102031405c80e70a8e252c5e6894e8f930894124466f92a619ac4af858712ae08bc3158bf683af19ac4af86db114a2b3c52b8b7112b619bc5d187190cd6257c2b286db185a229449b8acf15be250c37e866b0daa027404d807f00be0e441d38cfb07120e1c49f85f303ae0d4405c87c9024d2e8e335895f0142027c03f805f0d8e1a1438d89570db6229456786f90dfa18ac1c8895319f62b7c4a14b81904613825bac66b15d6257a5b8c66b12be2dac57e89570b36322a51ec63516e1227e5b78d348cdf028404f86c50e2a1b2a335c9470cde254c2cd8957113e256c51e866b0aca33247ce466b913e256c26f866f12a6166c4ab86750cd6184c7c989630e4e) (ReplayFast.packedGroup 6 0x49436d88a3141a229457c822b126e027404d807f00fa020418f8e1705e207a41a58ca106390c7e475822f12be1b6c457874b0e52256c16b893b05b60fac1c88bad024a228c50688ab198a229455285a70c2608ac49b89010122017c5a98713018a03b4310894b1432306425384fd0da213bc6b342d7845e257c09286db114628344528af711ce250c44e820d05ae0d247a082ef163a24fc0ed83b706690b5e4738943024a08bc18f893f076e0c0c16b8334863f23ac11783d507a62274106895f024a1b6c4518a0d115633144528af90e52256c309822b126e240404e809b0122232c178834d01f2049c062831f06360e441d283e11a9e2da4389489d91ce250c092895f0db6229457b85a7013e026c03f807d00be020412481db163a27dc1e582d71c2e082c44e8abf0612341216bc1db12be08bc36d88a515ee184c16b4b1d845e184c36782f10b62075c49f4a27876e1c4a4fbc09b013e049412481db11ce250c117895f0db6228c50688a515f22bdc309822b126e02741a580f9024e031418e893f05af0edc16b48e7845e257c09286db114628344528af915ee184c1158937013e027404d83cd05f20d241a5820d01f2092409381db173a24fc19982d797321c4a092c95f11d608bc36d88a3141a229457c872912b6184c1158937013e026c03f807d010204944a182f9079a0d2410682d712760d4470b8b9d03b60934475822f0e52169c2f642d7915e1d2c4558cc51202024446588c305b608441c88395072e2eb43898d4f144d04961b0895f11d608bc36d88af0e9622ac3d58cc50e52256c309822b126e24040488125127e0d441db893b0e260b6c31086a70d422f8c25384dd175a0b5c3b282150e9e011411a42d791d608bc394895b05b622bc3a588ab0f561bdc04888cb07a608441f5816305ae1f9e3f383b0824b04944a582f111d608bc4af86db114a2be46e3830f06b6089c4558b4d0e52256c11580911196239c5c486370c7228843a88043163a251a092c2f112be1b6c4528af90c2608ac49b812507223ecc7264125845e257c36d88a515ee184c389862113ee229457b8613045624dc0928edd0a2527de11786130e2618843098fc8845f23ac11786950e5d08be4af8c8312b6258c37188a5193623ac5bd86410c7e18ac4ab80f713ee33fc4af86e3114a08bc56786b10d6e18642d3805f0dfa2b7c1c8894304ea0c0c103833a845f2b3c552822b126e2404048807f00fa232c04080c501da03844a58fb109fa2f345c88db3045e253a64dcacf154a2bdc11589371906258c1a889470b121bf456f839112863dd44a58a730846076c28180c50679323e07685129907258c03f807d0102385c1d38c8e98ff09d430c49f796f6028404f86210c563e3436248eb92be23ac4fb8962983703e454949f78dc631744fb48eb91d6251a5c4c9010122232c0678b6f084a107447b8abf17ee0e8c6414b6f954a2bdc68a48e79b8e240404888cb11ce0c7c6ef48eb92be23ac4ad861309be1c343108b6f12763b1450c4b6f8c26257c38883910e1a1884115893700fe01f40408b6f12962e2470b86e3114a2bdc57c85890b5e104c1788fb30a252e265b7894b045624dc04e809b06a203b4292813096df2a5c3098d6491d7251c60d86db114a2bdc4ab858b0b4e184c38686210b5e2e142098d37129508ae4758b8912c631745b7822a98bb18d463f895a971718d47654b898c2623ac11588630e961c441c881af07da2e241db8c5c971323ac1158a3711561b6c4af86130e220e4403f807d0102385c1158863157a0bc418d80c501aa333c4a548eb845628dc45588eb0e4e2e2a475c22b146e22f445589630db6257c395895b11c718d437c422b8b1208ac4ad8b8912c6238c475872b12be1b6c457874b1936250c691c3cd1c31326e5c488e30b1208ac4ad88eb0e56257c07b8c9b196224fa64dc963074e2afa475c96318fe16c2471c22b12b62e244b188e3035e1a1407b807f00fa020447586d717d6385c1d38a01117e23043a6874b07da0f2c64ccd230afd2fae0d7830312860e641e68fa90df523ae115895b11c61a1407b807f00be020403086210c32185c475893f17d611dc00c8caf060609da5f5c0f708ea20c2475c22b12b62e244b18c7f0e56257c36d88af0e962294567863f0c8206bc04888cb03d20e9c1d788ea97ab0fb41f882ab05b923ae1f683f114420aac3df82dc91c7184c5c4896312ae18ac2d388e30b1223aa5d8cacf17052e26471822b12b616242d3861318361ca4386862111d716bc2098d3691c7184c4a3894b0456256c4718589170a188460048e3929608ac4ad858912c6238c3958c7f1711238e115895b021603dc040895f0db622945678b8312ae1a145b686210c2e30b42b28fb9047714ac28d422b8456258c31a85890b5e08ec34a872f0c26104c2c48f7912962dcc4a3423b8476257c1158c7712c516e63a68e688477162411589630c6a16bc57381db021601fc03e80810c26238c70b8c59127623ac11d85b891c7162411589630c6a16bc471893b042a3f144a34a758be21bba471c3530b732ec4378422b8c2608ac4af87270e1a16e43108589021601fc03e80811c2e316453885af1276076c471823b11d7169c02e80611e6e251c211894b0a1e23ac078423b84762ec437648e3813e026c3778f3b049116e60d786130e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x137c04e8413024a254c07b8901012201fc03e8081116e00640db822b05de1d140ea83090396385c30c89430b9a1b6c33983cd072617d445588a3115e3b1c55f8227198a2d34506874b051207bc357844f1b921e7c21f89f8916f03d404d8957013a03dc03f807d00be0204030832308661b6c20388a50c3a2b3c13b86130e261b5c4b187f786063ef2191c09d024a254c07b842f0dae20a407a809b12ae020404e8b1b01ee01fc02f8061061602fc13b861d152611da04dc0f512b631e44b1809b0c261c4a04dc95b01ea31e44b1878912be0c8c313862901350c860d38bb2813704944a984df013a104c07b805f00ba19d42c886db115633145a68a45198e115c2ee820d0fee24ec36d88a515f22a941c8809d082603dc04f809b012201fc03e88cb0102252c36b8b7b05de09241908e171642371c7b547898c262efa191cbf312b503d64ad832300be018407a866d0e4e184c02f806101ea19b40928953013a170c4ad80f700ba1bbc38887890fef10bc36b883111d60f023c4c09d010203d466c841301ee01fc03e805f00ba252c3fb83c10dae0dec1b985490e42253c2b284eb1b110de609289530142027c65e412f89be3b1a04ec0f7024a254c04e85cb05a6256c097832392be137c07a89570c4208be33a8ec6825f03dc0928953013a172c169805f00c203d433685cf0c2601fc0408693025e03dc39387110dde0cb43c4412f8c2603dc02f805d116e1c9c36b8711122a1c7a07ac12512a61884329822e813b03d44ad812512a617944af85e7127604bc49f8379042a03dc04e80f90dc2228c506885f06990276092895301ee0b4c2e8809d01361b5c1958323024d0de6092895301ee0b4c2e881db12be24dc0208215151104be07a812e85a704944a986210cba08ba097c12512a6256c2f2895f0dc2228c50685e7127608541788349079622ac52288a505a61c7c35b812e85a719cc63e85dc825f256c050809f0d8e1ca4642896281eb04944a980f700be137c1bc895f0bd224ec07a884f111604bc16d8a190d4a18843398675145a17444ab81c90c3104be49d84df145e04944a980f7013a026c1aa85270262286431085d106561b5a07ac37912be04944a985e90c263de407a88690fae1ea439b86131ef2252c09289530bd224ec0978937008230a2097c12512a617a449d8215013a026c1aa8527026204bc06280f9069a1b3c36885df09fe112461440f58fae24ec04e809b00fe01f402e80811c2e0bc410a82d3069a24dc07c8527025203d428f801708890de65758378845f08bc4b1437986f21884309812512a603dc5b987130ba22dee0ed839101ee01fc03e80810dae0c9c55f8e1696e7137c1bc888b109e1b6434a89630e5e189431d89571886184c07b807f00fa02042b2871d0ce61a945b9894f0a8a11d44188b8f1c2d2dce2b385690b0a06b47d543799116137c117869f12c604944a986730c2603dc02f805d0cea255c32986191c463f541e083790dad08be1158b7b05de08bc4a5807f00fa02045b98015002e02ec18580bf060e250c70b839d0e0222ec3e58b8916f224da5c4c12512a603dc04e809b00be049c09483570dd608143e84b73824a254c5c4893b16e60c0c4a186f911821d2c5cc85e517c12e665cc8b7297c3256c461c39911852e665f58937172f0d5459e4b7396e624dc117894b010201fc03e8e1705de3d6a5b9c08100fe01f470b8a0111761f2c117805d01ea2e24040807f00fa385c49d82ef1296018437b8563013a026c5b983a714021d9c6e38319063607740678b970a4e04a25cbc8bf0e9a240404888cb01f204845f083d307aa0f344a1830910520fcc5db8a1d13f22e44267857d00fe01f404085650ace146c4a7840b0a892e26040807f00fa22dc70b812512a617a4177822f12960e9c50088bb0f962e241ab8f5b126d2e26177809f013633ac1294b738a4e3eb2117cb6d12be184c6678b6d12be08bc5b988b701ee017407880bb0dad2dce092895316d317a419448b7824a254c2f4809f013622da58ec0ed13ef0d4419c48eb8616329a45bc201172d1f261ce86fa865314a41ab86f2845f2dec291893b045e24dc0928953128e1f242f2832885a7085417884df00821ea43eb8811046a08cc1a68dc308aa0b4c0ee83f5087e3f3a3e4c947127608bc49b8c070653256c26f81af1432214c448422f8c2601fc03e808118da14a41178e16863f22dc44442d78b122dca117c50f05e203141d38918824b0494115c0f70dad04960928613045e0c7c194822b0c421c4c4b186351f4a3172115c22f060a0c7c19582d712760c0c4a18125045624dc3e48b450e4e1cac4b1895b113b0e64799801d11851f2611589370a4e049218fc22b126e04941178355013a026c2938130845f08bc09286130e4e1c441c8870d0c42020403f807d1c2e0bbc2d3805f00ba0c7c1e0422f824a258c3e4872b12b618d411747c992c63174117c08100fe01f470b82ef0b4e017c1d3822f12860c7e184820b05ae336c49d42d7824a08ac49b809f013601fc1ab87c8845f0e9c1778125045624dc04f809b00fe3ccc45d87cb11920c6449d81db06ae09240e88224824b049411785a700be0b5c18f83cb079a250c44e893f076e33b4181833511cf0724103489d91d608bc394895b05ae24ec16d895f0db622ac3d581e9187d0c7e16b893b12be) (q (ReplayFast.packedGroup 6 0x2bdc5528bcf126f29cc6fc8503126e13ea607c3bd181d345e1818d169ddb3bb466c85489d233a4428950138a9e37cc386865315ae05ac0b98eed0a92336428950118d8e1b0415c828f0bce0b9a807cb6b14054036044808b0d25377e2f38ddea0170c0461950098dae0c14183803ea00f1b5419c4107820e1482802c1f50fa1400e16d8ec49d1b33145a6869f1d1a113a800c5251f153ffe2928ffb01da143c24b8a6f1db63ff60fe833c9ed706b40d78f6a9ff703b45954b7b96f60fba762cec517c535ce09a8d729ff31ca43314ff78206030a760ccb30c463b023e4c39d0f923fd6743836a9fe71f145ea4ff18a22247c0784fef8026110c7ec4fed874e0fb27f5c2bd0d8d37d650e841501b906a60d48df49fd31b24360829b05cd3f9e3d0875c9fcb11d465d4fe385b6330a7f0c3971c813f7e397872095db2bb47d54d938732364c70c4fdd84a2093c14b82e89fb71a3c3924a8980822a227eccd550a413f562bb85208e171c2c19b80e915e93f3e35f86b705453f266678f7902e612640374fc58a8e15140a3846d00dd3ef61f58afb06313ee6291851a9a3b0ee468e466396ce198c7d9c70f0e1a155c76d436d86e20db417f830107420e7c50a4fad975a39027d5c2db1cd53ea60f983349f4b1c4438686638cc63b6a138c27100213e3e1c6819502a53e361c88c4a9f131c4c7c3c3bb1f0b0ee40374f838e221c347c0c3bb15ad3dfe22d8a229eef1ca479b8b671ee30ee45374f378e523cda62fc33518be0cea7b6c58b179218ac5304ba385162e8a033c28700cd3d460a9806f032a0ee47a6c269070d3cfe1c18c7c80bb01747bb4f3b80ba3e1279bc05d1ee13cbe02e8f80801301740044ed780ba3b5a76dc05d1db52b5e02e8ad69dc301747704d1f80ba347a75ac05d1d692d1e02e8b4695c301745704abb80ba2aea6f9c05d1be5362e02e8d8a97f701745fd4d4580ba3512008c05d0021003e02e800e802701740094d5580ba3552537c05d14dd2c5602e8b149a4301746904cd780ba335a5b3c05d16cd2bd602e8af4945701745154a6980ba29a2024c05d0091297e02e8a5e80df01740374a2580ba2892504c05d141128a602e8a2897530e341c3819517513ade18c831d0b660594243875c9d5707ac538828b06313a9e326861a9d4b01742a8854d00dd3a7607681710a1d2dc62c58b709c1f0a741054e0780ba3b6c387829f0675381602e80131c09339e02e85730aea339a6fbc5650e41377e02e82011d86173c24c8f7e9b9329dc5068ba51b871b3c1a64dbb98c6291c1a54d9f80ba3e0a6c4c29d1af305dc1e34d6585420a7c19e4d4f803a3cca6a1c05d1412186269bc05d0026381a68ac4c31a0b152c549854519ff05b44ab4ceb8a3a336e05b810890c70f6c1c382c50e49216610a858903d216cc42c8863141a1ebc55e834904620f8418c4cbd80ba003c0098aae9977187430b82c504ed329e02e8011001e004c4164c838c2e320c30d4ca18ee61df264dc05d0d0a351430d871f1907168c63ec2c304ed31e602e85530aaa3b6c68f4c7380ba3db43864c6d897e102c23b4c5d803211c413c4c2986160c2442349578326255a605c62513312fce0ce8be697d7051c1c6436586ca14d25f3c1950a8d2f1e10a8bc697c30ea416c83ea89b7136c210844e976714e429981871ea12e66345871c971312dc70d40b1816204ea5bdc1a71c812dce12a860096a30be45634b2d85f2263a590c48d08f12b1e77a86f8945f269c0f4897c942f06641ef49638a9615140b6815092bf01a42b1495b935618d44d34957817a05424a9c9671a46263a4a5c4231975251e4cd8993165e26424a1c05d001e3a7249fcf3f133524ee2c48fd0926f13b40f18a16925737dc6314915835e2d445c3491181aa2f2a480c173079123de2bb868f0e3923ae1658692919701740088013001e226245bcf9913a920c615e825090530b2401ec05d00791fde3178c0a8abf01740b4806e8ab7156c035855e8f131b3c7a64023804623da3a2c0351b3d1d0e20489108d5f1b5449546138b163e221bcc4c91a850c8e04c8b2c85a700dc752422b8b463e1a092c3f71d6d03de2ce8d7881eb16fc7c740a1839236ea04fc0bd1d4d027602e8ac6807b004401e409b840a1742048c78b1071020617c889680ff0e44062833680bb01744a3407d874e312a030c6cd16b10176030895f00ba0b4c395837880c301844b186db114a2b3c4518a0d00ba0b4c092895301ee028404f807f00fa020436b82ef01221b142f3893b042a0d241e687f71285024607b809d0db6229436b82ef11562914309805d05a604944a9807f00fa02043398c7d0d0a2c6c2ee8cd90ff2024435887150b9a14842a281cb017e253c41484eb085e252a048c05d05a604944a980a1013e1b2c2f38be680c3017416986131801017e18486d680bb03d404e841301ee01fc03e805f0102018404d895700ba257c309878912c602444a584330032101c36b861d04ee0e1418185491c2e253c1d384eb0e861bf2048c12512a60274217805d12be026c4ab8081163603dc36b8613010201842918ccf0a3e146c05d8c730ade20a43788715125501760928953013a08ac217809101ee017c02e86d710620c8c18483c0845703d404d89570122027407b807f00c210cc00c84070c3a383c36b409181ea026c4ab895b0db2) (ReplayFast.packedGroup 6 0x16ec859871321ca4374776816b18ca1b5a872c56f140e42cc389854702d6255c871c44515254386024835d0491437e6b6898a856325cc7928964850b1a94142869e84c30dbc1b582b104c143762ba808b19b2151286dc00f028a42e403750b3a16606c486cc72f21ad2a2e54588d8a1af15bc39050b3a1661a140d88ce4a1ab0f341b450b3836215bc8594d4b85f2352a869c72f0e3d43468288980a19f40d44f04bc5978a2602866c069028a021413b50cb935a262c76489e29fcf3f9c0f650c985b62612863cd77218b0be43fc50c38b46430605b803aa17f0d7c4814a978c2e0b1430e4833952e20ca85ec6911aad20ce00788cb002220f4419801aa17726ac643899aa1731a441338618a16f052c04150b38e4a42cc2a250b5866e090c19d50b389863362857c293067509c62d182710c3142a62d1826b0c3942960a0814b214a01ba526ca4d151d41662a290590a9142966e5808297a706bc1cc8bd2a1470f3450850858ade3c32596c2f1165941660cb904c9e1b399c21a84970a892fb60f4899e8e37003c0a84379935e0f345f643739fd61bf45c1886a83631c6c0d890592102102420390a5214506c61bc849703623c3438d90850b76171c2f48e4506e63a92844cfb92112147a1b9c3db05d60dcc36b420986060822786c5e5086906c638d8379092e06c4203840520b2420478685c7215228ac1dc8df32156004c85784e92163429438b84caa15f1c6c1bc90a9145642b61dc8bfca15306c4786842f0e364164840840706f2125c85450ab85860af415150a98ac6051c852854aa14f152c0b68562a0b31024203861d207a27c41c1854b033a4162852c3db0ae6004a851c54b07021b5a786c3791e1a06c420290a18a0a421a84fc26d0c3942762658012a137179c21a50898ada250a840c19d21010826184820883630de4844854f15061c6c1ee90850362179c397835b8ade421c52f871c83631c6c1bc8a8321120f7484285bb009615440d8850b092e171c811835b026215bc36b8b650a39223e2b9868f111d42663428618a10f15bc28d50238606408a5ddca2b077237ca014c62500510dce1bf837305452a0e2828b5e8e37421c5dd85bb06f21c6c54150978fda3eaa38dc53d0e36185a84ac9ad190e2672849c6d71a620c1c0414a83a10e2eec2dd903d06f21b5c8418b5f0a0a3a9428e8199017e2a0c01d5083802e11d4841508d9362310c4e250878ade0de4843908ca123266c57e8998a11f05d40bb833aa11b0de484485050aa22eec2dd90810a36388436b8c650a9542265af8378a0b313240094bbb97760de4844853d20ea06741ef4a8384d600442d18a82a0a70e4c6734e87873a321c743836897db26bc4f38bed13193fae56f89a69e2b0b2c7f54bbb86f23c342a78505092e104c844819d0e321c6c2b990591aee2eec78a801308693c5637882bd0d8e10d400b801908121b5c78a830c99cf26bc4f28d6d13192eee2b9871b0e3206745dd88cb19ce004c008800f20a5422e54b8d3297770af43638bbaa1130de48429087802e101c841508586f241fe24b843497772eec83f50839cca152a840c08b032a33642a5507f93b2279c51e89e2a0af3b6c62b4f0d86f210e624b84389ccb05b40ca815086f33c341bc8e650b76415c38d861920fb0dfc36b50578a8e0e0459950239b3e0cea732c37920ae3c3438d8e6717e7186c1c1854886f30de45f98f0d1cca16ec811842f0ade40f4693907b807641de01f8a9286f33c3473285bb207a408c83d819d06f2004c83b507b9e1a39942dd902318ce41da693cd27001d41de8349077086539965f983df1e1a0b2c7329074a0f31b6c4d38e1313b541de0368cbaa0eb0b2c6ab8c829d53414416d86750c4a3aa2786d02320e23c32839c00f09823e8a838c56f20df28ec82f85448e930c1c3a4506d8bf60da23e4c2f30f9141ae290851b0a4e027a831c9df20c6279a834c48b080e10ca833c94316361482832c9ad133a0bcc1b5506393763e644f14115822a2342786c56f1e1930ee1798c3aa0c3266c4c88f9913312a3654688dc9e1b151c2a281951e1a336282fccd9080e021a517ca2f131d41764d489a7135a3c7c4d5505b86a20cda82cc49109c9415e7338544a0ab003c00d505390ee20f436d8a4d1a69414610a8a1ea09f1f5c5d5504d817240ea5ddc6db114a2bdc5678bbb12661be25ddc9db13c22eec4f2504b8e6e1452822c06b00da0f1a811d04520462fcc1ed8010a0930e9c4cb5045a0462fcc00882c3059641142cf861919b2411e2b78544a07f24cc81f89daa08b41142d1903ca08b022400c80151dda05440358434a08709bc0ec504187b60f74008503f93c2188c4f2503d85960b0c30c503b82d2054281cc9db13ca2ef44f05023a04640de046808b07bd40d62c885dca06726ac4cd8de712e940c64f389e513c2263433a8591197140a62f490289f530d4c7d4502f86a60cd2816c9db131a267c42cc2f110b140ae69e89729aef16246bb502984460762813c33506760d4407950258b1619ba811c30914a615cc18485450dae11947ca502185e2284280fc99d1336266478f8996a03b01bc2368d4497d7367c5f5501b826234bc0254a0b83d208ca1ecca0b04590f5e1eb83d913f1406628f851d098a2f420d2c1a50afe062408b42138426405e34085dc9257164449550158846))) (q (ReplayFast.packedGroup 6 0x15cc7d14e0587ba0f6c0078e049f47021c0a7854b1bb2388454980f91f462adc4ce4fa38dc22e3c451897b141a08541a743c9805615cc2ba859d0daa41dc0a78ecd07120f24035817708f23e8a83bc59f0b3a02145415073a0e628ea07bccb101ed2a0e009894320ed03de0d885d101ee179c54185e711660a740fc820f20422e64702c3cb07b60f747025021a1122812702ce051a6e408470b4b998ade00aa2e3c573173103de0d885d101ee32c42f385c71507017c10245c78bce22cc14e81f90b8e083c1e5871907b60f7454186d700260e04237854a81ef06c42e88cb10bce22cc07b82051d4a34ac184838d070e051c1ed904100de0b9c34584e30d8d03de2f388b3052e0a740fc895f041e171c1e583db07ba2a0c009868b08de1b1c25c80f68b8f171c29f802a97772eec386420f8616083a895cea50a25413e181814f209e28ea234c5470a8a051c234806ea25310ec631512793c2318c4f2512583fe1742891c14f14763b341c4854b1d4a05dc2468562a24306c42e845c79166171c102511f801e3812479c68911e54476290911b820a14aa88bce210a413ba600989431dd11a1e23986870c2d429e1818015029e28ec073904f0a9a42861019022a11311bc043495f80da257a833c4390a41413e2a5848d1b3e390e574838d058609e26ecc98d13ce40844cf4a83908e2204810883a8b8f0a741c544398b3a167c01d4209802605342a541b1a14206c421c8208870b0e9c4ce41b183622a0c202840705bf15bc68241b1a14215bc104849703620b7c39090690e4e429a16fd117041228ac84485c70b76169c850856f092e06c421985f507e61014834854b029a427c13d83b90dee104c2968a930dae03e439282ef06060e1433982a3059e0b7c833849f06c2376472188f9125a25744e389bb13be26742c884df0d4a222c44487370f961f5c434904f0222371c7508cf507aa37a2721c6db114a22ac4578aa515f221cc6628a450e962a2c35086a51c86121488c8cb50a061b342ee911b02ca05841f8511b8ec2016c3dc8879103a0abc32484610c0d446626f89b09bb3256447a892913c627144cd86e1114a22ac45188af15f22914506874b1b8e33d47508bad1bb142262e390a10ade082424b9069086610142a5816d029a01bc88b83b91be61af435890891f9d445e8508209092e41a42b790a6a22b08544c051139676266225dd02306060a4425d5107879a26ba87ec68513e14286104849721fa39ec85050fd841214140d8842f21dd42766e488b4a13716442ef508984ca4272842c2930c3941c6828906f948e2fba823c4df137940a64c089c313823b044c94f8593422fbc4bf4f4d8db643f44514ed796d643b2689cd13133d37b62948f8a9b7b30644c64d298a464222689c9bd139226344ed8ded12f133be81f86f8841308242039046977f0f344d345498e2610ac7c244bb9b3e0e1a1bec4bb09921b1a104c209150633bc68985490a8a151c837911714b233641be829d011a3c342dd90288a9308245df8a831a2633bc6de854906f6051c84291091a5138a65ac89849a5334a421a4d478e5633ca689ccef150606c42b7906f222e0c247a64cef950606c4677856f0a8a2964392860f0dad33be54181b1106615bc51d8cd3807600fc2904a4d870a187246dc72b11b5150e36a854319a520ce1848cee841315bc10446b38612441a175c5750616053c7b19072841338a454184130a8a151c889848b08e60bac104909b147605347be88331c09082617590851c522a0c7e2826d0a8e05342a284730362104c2f78a4d070e2c9410486b30545293651d8a59053a29342d18bfb1a8e0042526c881108e20f441d86dd03d22932175ce2915063f141368547029a151423985bb0b8e0bac68982a305be419a689ca590dad0bae5418e291f8a09b42dd86190b8e344c15186b3057e0baa689ce29150615142398547029a3f1413685bb0c3220a42e3911314760e4452c8d1311022b5444c4e29a23641c488a8a830362447c6de85491c52446488e84370e263b5c1be86b10d7e448410f82cca2332a0c88f8dbd1c5241c418481b122320e1c13791218ada004288cd11b223a426c03690851506447c6de91190a91447e88a8f0ca23b44542f9511ba22a17b288cc1470791445e2a285470916051c0375115950641c42dd805ea0e341c4541511395063f14888c3b90e25443e4ef89d51332261c0f48abe9a2709a40ec4a618c4a29846894bed97da2632885cd6f11493946728876897bb27745ee8986a20f09d41c750859506442c8838509210a171c886c4312045442e5418303086e44262dd86d696b72d6c69a5043a086004280ec6852039441e0d890ee90b3269c42c897ca20b1f5c5ca510396b225ea880cbef12f543fe6b689869f231bac19e4a2f934e28bc4d5895b131e3e445734ec99d92261287bc9b720a225fa541ca8321ee06c429190eea1fb28345f750f7a1ee10da482c981120a264a87bc5bb16be41a42e38e4500d643dc36b50fb938a3b244c050f986760cd41aa80f2a1ef15247148c64a1eb2fbc4c050f395be22ec878c7d717dd3bb656790ec950706c47768a8321df421c67284c7088943b637e90eb87320e9c4c7486b8dfa1be4435862515be26aa874c51d21cf131422250e5818a044a86ec0bd0075302e605899aa16703ac2874eeda10a) (q (ReplayFast.packedGroup 6 0xfb41b38d09035a04f457782dc97cf049c1758ed6911f1b6c4528acf0d0a2b4c44784730d0e103430d854b235200b2562c2431d4a0bac09386db114a2be439483c3158a076c77689af173a267a562c2671f9d211e8528689a09a144a175c2430ade1a148af8f7d04da186c64e847307ba3ba213bc4e50d8d090e34283c71732049c12187290e3209dc63382eb0d12022c2a1c19921c50bae38c812704861ca413b8c670db62294567854318f202342228547028a255c549427787961b6c4518a0d114a2b3c342895f17d2420c63c8c8318fa11b42a0861900de1b540ba80c301f22cb41a5424384861ca45624243824e2b1434286db114a090c64d8bfb17d609dc0a38be704e63f142b9857505d6004c42388ca97d71a145fd8d2b164a09cc69385730aea004c0078bea9a4f1a145fd88f322462faa64dc3db07ba1c6434488f3193641cc5f54c9b9a562fac1858b010dad2fae42388989603053c580820e908f321442342438d0a09b430c861b08e6090c1ed83dd1c2e32144654be98b4618640ea86d697cf186436a838e95a7004c64d454398ce00ac63c8be71a4d090e2a1802a824f1a145f98127036217cc36d82430a7b01a489542438362090c036846d0a9a09dc8cf42438d0a01bc8b582430ade40ea121c2e522d61a146e588a3141a2294567824317d60e441498a1b144a186c63c86d50a7a150407380c3193a03e41e58ad317d226ba5f5c1fd1b960a8c1338225203a0cec1838beb1a81407607680e7009231e41248f3f864a32ba64dc00f18f1049e342812717e71adc1e34beb88ea31e2562c685078f15bc38e4127824e1a145f583c700d235145f986870c3217cc2228f3f00d235140748ac5060a07cc4fb4ac5a19a2b125f9cbeb078e01a46a281270486168c36d88a5159e31e40a28ac4878f2fac09381b1078e01bc23691470d7a326a1e3c3c70db622945678beb024e2fcc5038bd11e7f14ac8434bf38d0a372c1218f3e878f2fac09382430be61b6c4528acf17e6407403783c70daa11b482c905a97e7090c3428dcb03fa41ec34386190c2e42e41498bf2a0f70d442d0900701c231e279fc6870c32185c85c829305222fce23a8bf318f345b444c4bf3a2b2003c2ba854697d7049c342830318f201ac034814722ae2fac7b183dd17e609d4839847520f531e6093827722d617ca13bc1b10d0a01bc236914717e61af438f4127824e090e3948c7884830f748208013001e226a093c95f0d0a17cc093852b0482351479f81772356186413b8305048546d68b789bc84ef05dc13b8085060e090a8d5c1770daa090a79fc95f0d0a158c2368c8319c90906181824102ee090a120c95f0d0a40742b185a308da186c139824107ba3cfc8d5854b0b8e46ce2b291af985a2102120d01d0b4243ba093c95f06a209046a291af02ea05dc0b8833d03e6091409391b1820600ea8d7c95f1a8a0d44342901d0ac60f1c36a85a308da0cd482d861b235e0282120c303048205d40bb905a84830c0c1a8895f0d0a40742b185a308da124c30d8241066a0dd4672424184821b1c8d58ce4a35f038404251ad87221bf446551ab8e323cfc2a551a9a14a0e0c1ef51a7948a331433e822d05521a828d2c67d0d2e395c4fc51a3819e008a8d0c63717ad467e82c8512a33b1b446e351998b1246628cdca090aaa28a4388519994e2008c2d742c18aa63e1c38741cf8582073c1125197829e021a8cac5530e19464e5048712a3231c4c82d80e9141131e663c8c72a31f22e48af4ff7829e0c2c7fb518d9aca3a9218ac3150b65076613a81d8a31725a456f8978926f2bdc53981eb126d462605580daa30f1b1c70d861aa30b13bc06c500b972236cc8058a1ca3070c241c6518185860e225b9c87116e545fe1328386a2fb1f541a4517b802a03ca618cc3106161b5a759c7b1055d27d63fb89f51d653fde0718ff6a2f30874116493788462bdc552893697af140c27d80d717ad45ae328916aa2c7458c2a55177876607f41818334a2eb021c23c4fe59d4a3e8c2a2846d0abe144a344c5a30d0e1a24008424382ea423c12183369a8b00642d08fe48d131a241384c158b4211d42088c151a8945ce0218456a2e303844fb516f95be26828acc30722b145b656f882c98a3276c4de8c51139123ce2d084750d0e23cc1044beb86062fac037516b87660b9413681fd054545964119164a2d3034c0894bfb8b460c245fd51238616448a8b3cc2312ed45964fc84e1034e16028b1c22b029e22028b0c7d517dd457e7528fc4846f011411b513b812a025c1f7503b8a8e319c89d8513214a40ea69bc00f1a6d457625185daa2b73b6c389515981720cea8abcd9f0606453e1c48387028e453a8aac8ad0e9a229457b81af1f82161424188c6a2a703e40895151813202542c24e25812e024c712514f84da01ba8a6c8a5159e3ec28a5c037006a177a8a4ca2b1f89451e236849c91cf0a444735145884a18fc2d75143835a16128a0c2af0c0d44fe37e8b83209144f607c8116a277039c2895139a272080c5158e22a2730a74329859b03f63b6c2368cbaa26f27746c6869ea26b152c0b68ee09fc70e647f1513381d20cf2898c0070ed544ae077912aa25b0624896512f873a0bcc1b4490d8ce62432896c183022d42262e181b0a0ef331452a4fa39d4a151a1e4c59f0b3a179c1e483cb1c0a) (ReplayFast.packedGroup 6 0x44d46a24e119fca37160ff8dc49a7303dc64a4d2784e2436c0424c158b2234e245cc47311712eee07b85ec973318d479948f3914a2b3c35bc6f90dfa0e644ad46a987ea176a1e4c00f00223c1441e41278936151207bc56f024e03dc5dd88470d522e6435b86a911e60f225ddcc151775327610a8591112e3b625ddc0f713ce26b409385e7174f43cc4c54aef97de291c5d24a8387be339207bc127174e1aa42b780f68d5319745dd40f7824e2e9c5778b99150603dc354871c95072e642ce859f19e637d45414b998d6e03dc2ce859f173237d41ed8a83801e2a0a577c127174e349c2e383c9993a1adc07b859d0b3e0f2457780869a4f1a143258f7d0d0e349a6fac3dd2246020a693ca411dd132763308c9d17771ca45dd4c9d8cc2327407b859f07922e6469390a707b60f7454146618cc22c540a38fa29a4f32742ce859f0792429c0434c9d8b361a14325861904da457a343c59b0d0d2e9e2b7812721122e9c32e8729179230045fe89371456154c2aa8299053a13942e886c70b3a1a34015871b08f23c1a5d3cba70055326e246854a98f3268c88a8d58980b1a143258664974f049c2f38379024e0f2c76b8c79174e023436d88a5159e1bf41c886db114628344528acf0a8a301488b86d701f20bbc1a54c79824e3b5c36d88a5159e1bf45d3808d07221b6c4518a0d114a2b3c1e58c050dae0bbc1838e650696152c07c9116980b1b542ce859f0b7a2f4463c8c0506752e9e29e83de8d63151c2898195209919962cd903d0c3202842e841278d6219942b7802b024e211a0dbc473231d049e09386b107b60f7488f89e713b21adc0db89c711e6277c31582d7137506de35b81b1024e1ac41ed83dd223e0f2c4f389d911e6277c24f89bb036e15345c188bb11821ccc3e587d70e962dc469a81db082e2e9c4ce82f119352e9e8118ffb174d326e4ae88f9133a0e1455b8f4107da0c6c052817f13f906de51d81b70a8923ce23988f322c51ac63588c158e52211a5e4c7290d0a1c72358c12713b22f2442386b1182a3392642c5650af930564f389c7135a0e644ae892d11f20f2c604c9bb0b121bf445d8733228a22d43ef8737084629cc16b84fb0a06190436884ed06d60da40af81bb20152f264238bc90d6233925e4cc09024e279c4ec89ad07322f24460874b159e2d6c20987190796279c60a89ac981330244234c5186d21e6c46086fc981315bc09389df18121adc4f387ef03621a1409389ad19ca0f2c60acc15133a3fec70c8976982b1fbc3ea8e3105e625dc2928e62981326b470889e6824f049c4234bf38022004c41e46659e6e28ac33290ac97d70bc47484be98db62fa445241278ade049a577ca3b0d7f257c8274367874e443a093c3670d621afc2f9812715dd2f9e2ef834318652bbe51d8a4119ca151c2a283db0702388488b8ee90dae146c08490210242047c0e681d3049106de71091171e5a146a093c5f3044e1ca43588367024e35dc57786db12be22944518af7154a2b3c5f3830f036e28345678aa515ee33941e58beb11da254449089b513b6270437e8fb102221be4145863117221d743ba8bf30da224bc6d94bf3986628fc27d82fb1be92fae5c188fd126227244de8c5114e6108c3178cb50da23bf478e41b786060c3c4ea89e112aa249447889c3136e3b8c8a28fb108461bf45c8875d196a140c1c88db30eea290427781b701b2218c8278e4310ee042c04f8fee97cf35dc5f48be713c232144cc4be993b632144cb4be7959e2bdc5c188fd126225844e489bd18a2267c317901495df1adc0d886bf0d621ca41b381270a9a3a942f98a4119ca0f2c1ed8aef1ff607f48118ba78a0e33aa577cee9093e09ec2f986dd114a228c4578af7159e28343a58aef227e267c178834b1e8203e410691170a3a14847f7854b0a4a053c87081f1007d2bbe6bb89d513c226644aa892511e226dc7f68f4f1e8208741904ac5919226021b3c367108d24de045808d0d160f7c391471b8e36004c60448478ade0f1c2e3802b0d131a34774853d8ade06640ca91170a950d9e2b781270e52211c34483670d6e06c429e85470a8a255c88b488f97de2612344c1270e521a24423c6db114a2b3c1b989e115ee22ac52287e1154a0d9c6bb802b079627244d789db126223f418785f3236a3144113842314e618bc28184fb03b603143688f1d037209742ef836908760e44290851b174e0cf2344c1270e520d9c36d88a5159e0dcc4d789db1d4a09ec35b81b10d2a14b401583cb12c223f4457874b115a1d345798ffb12f230b40d7915507da0fbc2c28397094a1cfc51088450f7e208c2b584e100ee0f0e896804105b90d9e39486b703621afc0938d770db6229457b8acf06ce0f0c1b988fd126225844ed899f13c227245e7893713790f0e1b989af133e0e4c1798e9086cf1f8457c8acf15ee0f0c1b988fd126225844ed89af133e27841c98b9d05e61fdc0ed91b5202a272475282a304aa4352175c3db17f60212093c1270d0a2fca121c6890a8d049e34283c70ade0bac35e824303621a140938c670a8e451c423412785d6049c36d88ab148a229457c8acf0be6089c39483c30d7a090c0d886850d2a14b42a88ea50a9a09ec6e58ac5111e2f9c4ed89af133e16241c982f3173a30540ed8c791f9e028c12a802b02f622bc3a588a3141a22943f083cb07d6)))) (q (q (ReplayFast.packedGroup 6 0xb6c45440c197de263200ec0c1003a02f437985270dde1cac62b859b1212386436b8b6520122a4a060ceed017a1bcc29380c1135e267c82c89788183007405e86ef0e563bb43798527165a030486a90bb20c14356596839921da22ec45e88c10f9633143a590d512a5030605e859b1c321b5c3e881cb061a030405f8ad921c5435618d80d520553bb64e489a3017a1bcc293896d1a463bb43f750cd9856290a797c1fb1e5d420610a8cab16b1417e10083531e5e094c12782e304491bd61ab86f49fd71ebc4494ec9840227da731c1fb0fa135e62e58ce7a0d2321e54b80a10c39319628a8ade98af436c05e8947190e398c36a830718ca01ac034816d0cda315c2a24c878a8e152c4af848d0ac635e43368175066e1b541838c57a0be172a4a3c08b201a1c940ca90810a8e152c4af848d0cda11e42ce85ca9213166c70c9092920b151c2a5848d08f2405462b401da2b200744d789c913ca2414484899f06a60d544c68979079a24768558faa921326bc1c9905912f20d5c6734905a2b2007405e86f31392276c2938979120a06bc4f28589220a26f44af84df084635e42c28b03109e0314399833d03b629ca482c9af133e41644e4401da2b2007448283531d9216248ac801d120a0d4c86a894706aa1adc460874b12123f44691896a92130e644844905817a1bcc48285271fd623043a589a71a4625c2482c0bd0de6149c4829159123a251e4ad910e923b162448291590d6e23043a58d2312ea3f444b54905a2b2268c4e2896d073218d437d851591821d2c691401da2b21454482891d128e0074482491da2b2145429383570a3a03e4866401d990e266c4c78953003a2472643cb2d190e42ee7ad8968990f2cb42c48399190e451c45d86350f2a246427c8a3c920b268c4e08993138a2414501835711820f34898896c8a2b45647328527227e14544a3c9a7132e44d44b845158a2a22ec85d893b22dd14563998737128e14544ba8b2f12d544fe8ac852d1346239448d89c1132627141cc86350b12280c179913f117625b439987cb0f2a3a7c57385af21f70fe487d51598e561a2639085c70d122972769c2f91da62fba8abcb5912f9451e596899b12ea42ec1ce80d5161944fe05e8b3ca2731e547ab4e6381e60cdc19c90451cc503ce05c816901e5290e17786d114860cda89ac2f31eb544b62c4912ca2631d2c718512d884642b2895c9970c46266262dcc5b2029447660c897aa06740cc4e25015802e40542a550ad9d0213ea6b2c29f1aca42b419a4fad9f5a286288ac72d181e28ac7d250ad817603ca69cc88b0d4933a667490ac817b34e405e48a991523d0284ec215213943ee0f19130a19b43347645053a0a626ba866cb2d145e445431a90fb1e6502f686680bca22b26ac4c4899b03d2237a482c9c5120a268a887c2d71341437e4eb858921bd44162a385451c4241aa880c2c7044943ee88288ba928f251c4cb4671893619c286fc9c51312275c4ba899b03d2035453c50db8b3e34b238dc083010e021438d50d5a1f6268a82ac01120a9433673286e50a7b1c842f7871d0a7a23dc1658ee892074304481506fa0de2d62764c9d71d92269a85bcdff0df142b67f1898097e7003c5f950ab8fda2fba588c423066e0cd406281db16213996732851c9c2329b47088fb8a14f108c44f507b802e0422732c51b1c2338840b54d39817a1cac42345ef8e3a17bc3904cff8cce46525ddca51223d02f607b8e11017a399469c45ef9a2a23aa0b5c54519fe152a05ece111776422407b85ef017a40347ef8d150d2623ac41482c5057e1c840b58a2b0e121c14838c1ff054502f607b8e11017917be2f7898b01ee278c70889ad20e2277a796c74b0da538465dd90890bde26b407b89e30b36384432985d1227226741c98f2d21bd41ce63390b70a8d41661e68de6a09b035c8d1503ba06e3392438c871110d3fd617c83991e660f347fa4c6f85aa19f4637501d8f6a39da783c66903f217422f7c0f70bde17d276cc98112f624444b24d059346263c48889688bdf3b6407b85ef17764224783900d1fbe34142a284c30d2620a415f816b8a8a38842a39117210e255c2958121023e05ac12485c50e25341676c85ef177642247838a2b0aa619a40ff8d050ba1405626184789a0b34546824ae395c61c4a805cbef13113f965f789869f8b06bc4b94f0781ee3b642f780bd817a2eea62bc0190b3a315a05ecce51f8a3c1c2a38545209a445c4ab80bd206e027c035816b087211e438986d71c4200642e29087061a048419e4f078bea1c743848a2b03fe3c1a7efc54f0485283e1e68a0e9f9f3c844ba4f0794561c746728fc50e0a3c1a7e2c53d19c90546045801708de05442a54f7d9c46151c731c29d02d601ba2f7ced901ee3df42f7859b0ca642242e881db22721b7445587ab1cc6228c50688a515f22e748804e63935625f416d8e629efb3b645dd90891e5b194c2cd8dc50ba228ac1008e23078205ac2a347b787d60fb4153817d0f6d3c762c489969e0f42ac1ef4f058726266a208c4c7098610440434efd8a9642a485b48a7817a229c2a5848d0a8d3b667088d3901ee399673288eb1fbd34162ce8bd108f23412732cd391a2b131c68a4e1998ce257c70c4e63987e25f2708cbbb211203dc2fa8e111a721a443478dc51dd214f470c8445223a43ba70cc47518ce) (q (ReplayFast.packedGroup 6 0x452452c865b0e253e064a589b69c07380c7c085caa10f152c0a783811f4e1b5a835c59d0b3e02127d3c59d0b3e021a58bc30b162d380e2e78d9511663e9a67ecfdd044a07d467e8e0304a540b612a82cc9f4f0c241c34265947609bc1328469010933fe2cd826d1dc2187245bc5f10dd91afe2e7829f0b9510361788f5884130224045820885830d5c697401d8ade45642b7801d0d7e0b044a38cff236e30c484388b706062e5c36b8109081a2a4c88b8cd3098e152c0e68ce506ee2dde079833a916f15bc00e82c1128e33fc882895f011a0ba435f91b71862421c7d38d77116e40fc816906b20c2149c0848a9308760bc486f8b77171626025bbcf5b16ed421e35f856f003a0b0467f91b7116e30c46bb903f128e46ec8439201224641ac710844306aa2f0c2a5837721dd46ee29386e502120f1c2638a92a0d715bc843851d0876110c07c90ef079641ac4e48ab7132541ae835906105ae0bc44dc8dbb136d41ae4f289bd120a27827d3c08d0ade2424900804902122a4c88b8fef098e152c669871d19ca0e0437486d703a6094267fc56f003a0b044a391050d7e3ba41ed82eb19ca40fc6bb88b70ce60b147958563091a41ac21d85db10ce21a444591371762481c4e44947811629041ee91bb20190b062b7872719920b0439091cb11d6297c261906a8d7f15bc00e8cff230244144af89471f4e1afc9078df51dd11afe2b7801d19fe44144af8fa7241209e490591e10d7e34ac107520f966600b41c08ad8a24715bc84392010a3a110c8d84fa799fe15bc1ed82eb224648248f0920a928f15bc00e918119fe17a448492010092251c7d3808d044a3f7437483c70986131c8354fa78ade3ba41ed8ce50e4220a415f8fa6928f46040458df5128d288e478892512aa288a906c8ed12422544511520ba3021b5c18182050b9a42245165209893619b2903c9db13ca26f42c48ebe818303044d74b018bd6242228cc3030dae38b401f814f160215c428c800f01860cbc83351818b3e017a833d1810719103e36586c1057e0b9a206c40f081a41aa35fc59f0b3a1afc01f90669a27155457a48cf939225e4689899f13b626344de86d1119d40b64e489db137a108c81652058c562662835d06b0a95480e56791129c5b0c2471651138df22cec889862b132d2dde4b5897316ee25c2900c51b0a3a38848f651ff962a172a644d00b135529ee53d8c8914013cbe2f483531e5d47f65d58992a3f726846db897c807b00f47ee46bf8d7e44128fcc27907152c862a58b210a8d477e311890523bd44f689e8520a3ef3f146c68582a3eb36342c244e98a8a132c2a984e8a3e71c4c24e8f86a25744ac4cd51f190ca41428f7cdb7198a1f628f6c09f0a9547ae28d8e210a89466e15f82508583466c16045418a82427a740ce81170d2c462c48b10a3d3051c2b151e7840240ba777c7370f2a13ec17e82fb1ddd479639586b8a3c70bf439c48b793ae276c45b89b49b7b36f44f24b01829e2c042a5846d1b3d47862cf859d003621dc44c8ea91075477e60c897e83b3166c18181fb03b14776034820314d1476e1aa91d98606367c79d8337040603a403745418a820e2a8ebc3a31c8147567668278a3a70e9472051d187a60b541f751cf89be1d6c35251cd8bca38e28e5c57523930f743904df385e22de267fc7271be633fc7c3431f8c76137418f869ea38f0a2462551c58e960fba0d5c1ab0afd450e8a18a20a387286434f8675130d470633a91bf85aa1a82160c2c10e1946f61ee91ba85d70bac185814f1ec546ee0a686b31beb02242ba8df5041311d410442eb8d2209cc17585a1237311d430f51b78ae600b4239868f140a152c4af86710706186a120c3db048146d68268318a3572cec45d91a985e21e528d1c2f1158d3b0e2f48ec2a33f1f541a64f2f84023cbc15d51959456151a15dc253049e0aec1124e398b3638e28c7c1af035a03625bfc6fd018a2dfa866caa5159e43343fc4c5398a6310a37ac5eb0de945be395868d0e3d241633a890490ab003c009801110a933861ab8ce09aeb312c18d81e31ae9458e33a89c2a28f166c325903ca27f37e48cc46c9802e006418644958d86125436446a389661294351513597222874067831aa2630f4461d511581ae13f2887c63903d629c2858c46f21613d4600a8f509ed702547b54fff86a23ffa809c4eb0a713f2602e8fc89b17404c6c54063835a018a858c3dd21613bf650d8efc9d0f0bcc7434f519ea2055a450c5b71141390e1818e429ed7007c7b54e0780da381a6e4c2151b91346e1818d1a8433165410c43c980260f2249bc729126d12ee03684baa0870c2482142138b22084a65ec011197943561788b949b0b362c6c242eb8d220baa841d08318cd3ea61828fa89f930a847e44f078b3e3c1a62ec08d18b930a61818c289d47101c751405d8542017285dc095012e0fc26f5c6531bd5086633e82190bb9415e33e800d0bb9402633d89f89ddb1a0410e90348d0f192c3434e199dae267a673c9c9171e264a62dcef521d9315e2cd86530b96339c2e6490986ae2cf2482c6231d7d171e14c853d8d9612f4272401d803a1c9c29e801d222a1c9c664872105960f7c0ca85c68d131e3409e45c78b8e2f2455d854b120a154c2aa8c5b08f22bd400c840f20ae2ff200ec01d12121a2429e49098dd23992454c3a7042a) (ReplayFast.packedGroup 6 0x3c435a856f06b6457c181806d0766453c1ee8ee9036f1a3c2398a65036d29ee6338547088a064c54941079356137c34f862112b6166c2e585cd0dae2c6c21781cb020e020a1e4c4df050a38f42c483d91b82176c1548b91087e1d921e3cbd11636172a078cb6b01e215bc1ad88470e5e0f1c34783c90e42150e8418542879315bc35a8b6b01e20d6c1e3868f017a003c65388cb1c2e258c36f8f310c1e22941e48acf15f229ea1e3cb6b01e2211c39783c681e315bc05e835b0a9e151c2a2866108da0504839814b00de28242d1871303f20e4414c829d1cce1b5c289850d05de074407881231d22093479e4b6b86b615bc8af871b0d6a2dac34791bd1286004c8714b6b908e0d6c2b7915f192a1c6e2a7865b22211ad62b7835b05d602f43488089108e0f1c39786618a9e3f7c6338f0d08623df46f5440d8c360a3c36243c383fa09321adc84707861ad44f389bb0ade0d6c73280bd135a17bc292804912ee1034752827b0cc20be41e68d230fe21f5c5f78349131608340fe82e5049919860d789ad0732257449688f9133a425417988bf11823d643a6874b01a216147188c3709a6136472c440d9cca14942a285471c421c6a1adc84707861ad44f389df0ade13dc296835b01ee3c9c752854d0cc227647fb840d17060c0c45d86d70e663e545b88ffb03b648042839022881b279c2c8892d11f226741c28b3b11761ccc3e582f1081a0c645638d35015643ea38dc09f0a411ad62b7854f1e4d0f0e2b78b6b1cca14948f580bd0d6a3a9413d854f108e17bc34a871b11fa258449889bd13c226bc4bc85910dc606bc61688ab115a22bc5228af30e9a1d2c2c284a509b234042ed86730d0233941e583ed07de0e5c51087bf078627e2680c43b089644f22f7c72f0bdd2dae35a83030dae47ac2a68d9f0a9e3a942b7884706b603dc3308f951ff648042839023066e07f41af494789be19d46308e2f1c7a318c50f858514420aa421f818313f11ad68f5854f1d4a09ec2b7852d0d6a39942928ed711fa25844de899f135e25e41c982f30dbe06bc6168e09115a22bc068874d0e96161461b84a509b234042b546b5908e47ac2a7854d1d4a15bc1ad80f70d6a480c330c66123024054669859d085e1afa3b1c5d9089d1ad62b791eb1d4a153c1ad884713c2267c37088a51156228c57c87ab148a283435a876303b6276c62581ff1bb22634475c3e1187d1d8e4cf89bd0dc2228c50688ab148a229457c8af70b22258447e827b09ee14b417886b503b60c744668bf71d6e1fe405587628d6b267c42380f70d6a0f2c6ec8f4117560b9410680f91f6a438235ac591108e339439086730d6a176c81a8b59087608344c685210a364384090824a86b7211c3978c95128e1c844758a5f06b6130c290852523d91c6e5b5854d1d4a15441b986fd23ba080c2cf859d07221d2438d5015829e326c80a854b096e1b141478299041d480e36f9203114947ae2b78f278a8a151c7108f2683f3167c0fc85cca3ab2b5c0378713053a1732793d1eb0a42149404f42e185c24272137c309002209bc82083869cfb2b0c73e487190e21a7a760c9db133e3bac4c64bf593c627645fa89e699673c9c65986dd13be27644c58ec1133932ce45288ab15ee3314659511d93ca278430989daa193188c7634367a0920d9c5c1899897db1bf44ed899f17da2afa1b3cb8306cd427627286c49fef277c4ec862b13cd255e16d895711162f8c4dd8eeb13213c9e4f189d713ba266c793898892af1ccc57885b10dba07a44ce4479879a25a20b5c16b08f22c8403589569ed706b41f64e118606408c1d98291071937d60d78970996744dc34f86a1223a43246598e46976343245da8970908f211c39587271c222ec46fa856f0a463ee421d89e513c219d44de920109be318c434888b0d3e36dc81f82c1131937d61758e2d1bea06dc4654c2f9ed616125d8ce110ade29b442387270e56251c6178fb9087603e4291920103623fdc5d89181058210e469f86d7085e0bbc59580c523aa25ec84e9090a32f466c4cd4bb19f72148c8cb8b2b018a2ec2617c2eb1c5a06dc4a14bb1a07e2ec4617519b874e10325d8cbb1161b0e9c50082f116192ec64cb899113322ec44448a54a32f10147864c2f985e266a2b9c73315cd06de2b9868f08e606dc2a585a1232d37d60458df4985f0e9c4eb89dd05e22d6c6178918a31b0f346534831802e00641868cae905300f4414919a813b40dc1ef809d106127ae0718510836314a47c580ed06aa4634294835513d606c4379520780923cba815cf33117a2304662874b1a4640aa28ac5151e6547e664487ed1a45211e708884705d6472c2b7871d0d1e3ba2708c56f1c2134a6733861b1cce03d430f4847908e022c04685730e421c7452f8d28a3c314a4789517786a645da86bc8651b6d211e86b88470d260f1a423c8471b55435e86b83c6a3ab0e9c7ac50d78596435a8ddc7d11b2a08140368432a2b311d44b150ef9ab226aa0a8c54b0a8a05b40a84575829a0f742ba8089222e0c0c2a390ef12be47e2695ca2b1a55448e04480830616445a7c0cf811385445e8ea838ea20b09b432886189937053c64d8a3aa1df34ac2a34c9f8c462622134c2690719326e64d8c9e9f0327747c089d4a1bf004c0088cd28aa70bc44cb45418aa63e1c5158555141209b42a04a598dae))) (q (q (ReplayFast.packedGroup 6 0x2834044808d0f912ace456874d114628344528873159e23744898941135e26a47d886f90b22044431086310c661b1439f8761172213343c087b90b0a15f40d381af0eca040433f84ab22820d3a3e4c2f90f9122e647289491392268c4e183990dbe0be445288a3229a2b443f08a0d0c6218cc706836a8bdf15bc03185ef105322e42b7808d00c61b0c414869119ca0f2c8418b4a917315bc04680630d8620a434880bd117233941e5908316ae03c44d386db0b12229457b8bb115661114549851b020614aa5d8c9a7011202341388621170a26825abc0f113462d2e17c86df1146283455dc34b01f2438a559c08922b20212453c9a3134e252c4d048298ade023403180891052229c4d5482980c615bc044808d105226a4453c2f90db60f344518a0d0f930d2c07c8a930f921112414c6db00c622ac52288a510e615bc04680bd011220a4631843b16ae2a4c22c8cd9114d1f2600b87c8914f229c21c8b4b182920a64518a0d1156291445288730ade023455d80bd01122acc4148ce5058e0af433a8c6308762d5c549851b08b2229c0848613023e0484128888e905315bc0468abb1566228c50688ab148a229443980bd011219cc631843b16ae2a4c28d8459114e0424309811f024220a44474ab3914a2bdc5594abb81e2268c1e682f90dc622ac4518a45141a318c1a5843b18352ace4d08e75134d018e1ed80630d1a3392031c06307b64362031c0630ade064436183db05d6023436f88a5115622b45528af9198a2d34522874d19ca326c33982c5057e237c83591810dae02141778469151609ec1dc8669054607fc2fa8e03082632d42818e010d9a452c4a3d10301ae2d644c38989128e25fa46fc3db19ca19cc046856f05d6326c0448d770bb610ec549851b021217b408f812116b220a44c38e2923be2622234ca2b08d1018e078856f03221b0c17589c319a2264c4e286df0cea22ac52285db08762a4c07c86750dbe22ac52285db115e1d2c456874d11462834662891b1292239415282f119720d2c4d883d5087e1d9439187bd00c5232653481ff00dd1b0e34680f70d8522e6044808d0d22166c3298d25217235146939194913f0b6c33a82f120a21d9c4348e411a71064618183b703211c8e71791ce8d871ca439182bd0d86344c55d4191832207e451547238d1a1ca4391487fa2761d6c510839507d5211e1ca8a208f93102c4b1423785b608da3a4c73910fd1c6e32991211bd51afe4dd89e71fee108c44f89de8d6b076c15d46b193722e144eb4661a232271221bc7111cfa1c32204c409086d194635d82b90c311536170854a8a8f18d44cd446d9762275a206cbb512d10ece58489da8743076c811435b98ea2c1a172c08b08e6258a171c9e1182a2792170c4bf08162c82132d00d032a1c92121c1fb1ef507e61ed917e832309940c841b78ba2076c559415d8db622945678c2d23150546241857c829727842c589da828319d44eb40f186b60504342856f036e02f4078859b0c961a1c5b186190b9a1b1415c80a081e3211c078835b0ade05045e489e70d0a06dc4d680bd13b2052c0458661081a1544752854d133a425469084e511761b143e582e51192262a0a5c84701e20d6c2b781411792279c34281b7135a02f40a585511d4a1534690815d08e6054430d899d04aa00b41e58e8682bb0b8488f414b86b615bc0db82428283211c07881b7135a15bc05e835b05c605742cd81410aa23a942a78ee113ce17340ed820311be26720a0cc670a8a151c2368141029601bc77081f911010576171817b108e03c44dd89e309be06dc4d6895d125a23e41ad85f713b216241d98ea50a9e09ec4f38635147a2fd437c90b7084222d445f867b0cfa1f7c3a689f90f6628842c282f91cee0e840ae836e87670b8c045856f14f60d6a171c35b0766166c1718a070d1e22e475243b381e2211c4f181b7135a15bc1ad89d905c60234503868f08e6153c2a58e5919ca279c099899d079618d43e442e3908e03c435a911e836f03c42b7835b108e457c17581b70e36041e8de911e81e315bc1ad884701e21a1407b810705c610341d9859b0c961a1c71c91dd1a4a173430c90fd1f46349c050440d811619842a88ea50a9a34846e584e50d8a0a3c14c829714361d2404143b385c603c4083835b0d0a15bc12185511d4a348432881519b9602342398151010e186c6a080e7014242ba171c0f1020e211c07b835b0d0a15bc1718ce52106103422283b303322a4a206c685140e11cc2a88ea505be348425c840c87670d6c2b7868519ca0ecc774466198ce15142a3846d0282348485242e38b36192c3438b630b9a186436280a105c622ca328c0f10db622945678107108e03dc1ad856f17921a1412185511d4a34846e58ad306b61a142b783b30e49090e6338f0d04850ece84182bd1e1a1ac42a8854d1a424272083c84701ee0d6c2b7868522be06dc0368651220a139436286d505320a5c172872518be3812078c56f06b6211c35a80f1076602f47328d310cc21b6c456874d1e4e39640458a7b1d4a141464a86730d7e041c4dc8c771369041e36d88a5159e022c4558cc515be041a798cb59131139661ad856f017a34c433088471cb23ba2793c35b0ade02f469886611cca149475bc979137a32944f24e598e5e23da330c54f20e619825b5c14b0a951afe2cd86be8767) (ReplayFast.packedGroup 6 0x18c078814d020e1a3c2398ad9005a46dc5328147029e0e0c07b8880829b02744ec80f1138e047c35f4121813a018c2b780f1029a447a08fc09d01e2271c031856f0412277c0e689e3032246040f8820d152603e42c88675023e119423784c31f0e45d48608ce5041e053c08183cb04f225dc708899d17561e0c488411fa302083428d8a9313c6152c8438871029e027c67286d5023e048420889bb211233f47d0898a83e315bc031809d039a08243e441cd8e52227a0c8c20905d502762b7824b078e0644125856f013a07340e9c68f0d0e32520e6c56f013a0644125811d19ca1c84345872e823b15bc843918108de07c204ec191049603c404e868f08e62b6401691b714ca051c0a78383010e03de6908a1a813b064412580f101ee19cc3458b21013903de2b783770a362a4c125808b1862042408e8121023e06446728c950e3a0f2c07b838106121b5c0e681d3049e0ce436f88a5159e37641b38bec870303c4043902108de42c42a584e323d10dde07881910496127c031856f0876131c25f84430972339464a85450a960f2c07b895f028e053c1c0837703e2158c23e849b0d8a0b3c1738d770dae073481386df114a22ac4578af7159e2be4522874b1536452c2ef83ef2276058c15a81a713f2444c47e89db133e28841788eaa83e3018c2b780f1010e28ec4af8279209e34ac10741918322092c2b783c7241e07c21e3cd15207507c62b7824b0322083428d8a9301f2018c8c08a5101e207c408f812102063e9c04386d7196211bc23489ff05de13a4843827b0826422436f867319fa229445588a3154a2be45a68a45141a38045458bc50a0632d43668f310dbe22b43a688ab148a2d346628d71128d083626384bf210e33920c8c24b0ade018c0c88ad9005a18447794191849615bc04580630322345454141918ade06440f8c0f10a5648020c8c56f0496294407886db114a22ac45188af15ee2a945a68a45141a1d2c04e820d079607c4549851b01f2048408e8bab03220edc181833683e30f2c078856f14a235dc21d84c7097e110c7c0871d0a8a152c89d85df2296318c51585550e12053c1c0821b042a23d44dc89d713121ac413d808708462f3c0f8902717ae44aa106c24b0ade294436d88ab148a17b46bb806319ca19cc26184c70bba1514549851b16b20834515811f0242047425d8fdd1966261c64f8984813b270c4e286750139092e125856f00c63ba41e385438d6646f42a14575841a378c1f7424b878e15bc0318ee91576150c2b78063078e2aec05e80f118ae0f1c2b780f119ca018c55d8ee904960b7c560847501f2041418686df165a228c4568a0d15e62e546824541879a1502186d0931a62183c5b58cd284970f1c36d80f119ca19cc2b78bc9087622ac52286ab114628345a6872100c62aec05e8ee91cca2f44710844514f614ac2ba8017003228ac38282251dfa1b5c050828f061a092c6448f851296223a125c35104951aae58489c08aeb229c4d543c78ade018c77480f1078e2b0488d851a878f15bc0318ee9162e1c8467286930aea1aac05e867308760f1c6bb8a9a964340fc59089e513ba275c85389b8964340fc36d88a511562b3c66291370d3e2bf48234b17833206542a68a929577452432d826d0772083c50d8b171066334a2bac0630ade03c464d8b171576437c0a6c14d0aea00645904b1787ba41040098cd29577018c2b7895792ae3392559caa515f246d427d4a598cfa45e2502c2f91ab917be34790370e4915064c98e3112d90826308911f04120f742a085ee8d671c946a487208c231a3c502871c8a83053435985410106184458b45418a822962502c473140a4524382826d0c35295e10085d292c704041a7495780ca1a4a46fc16316f521c636b88710a9522e61488278913f472c5dd4871829e3e9a414c20106a20cd23e4c6930bde447a361c2d90c521a822f7c3dd0e490b861e689a88323264480f8423132d05ae0d7896a813b271c4e1911921922702031c0f1003a018c078816b138e279c2b7819107b626b456f88c10e9622d43ef88bb0fae0e641658c950796257449688f905f20dac691813312ee02748a38c0913b102762a583db135a02241708a930a3602f45f7811f024202744c541918e421c94346872e82d705ac3488ce50322166c329903c8323018c4ec856f0d86278c0c8816b0b1202f4078869119ca420c38e8089011a3994222852b1526047c081811d024200ec04e82711316188432d870716a6255a0b5c063032215bc36189e305d602f44ef808d1376137c2f7816b21c517be33a8089011a005c2ce896308b233642e5862110e23052175c9df13c603c43e489c6832303c403189c70ade06444ce83db0e4a0afc16282eb13be023464d86c313c624b447c82a505e217bc3e688511b8e20a48c0888108d20ee433482a3137607fc26f898b1cae227a414c0f1138e278c17589df0f9316444ec8905137517be2b7806307b61c9415f82c505d6277c0468c9b0d86278c07889c7198a291446f9051131646044408469077219a483840638db615bc03188290bde1f2445c88a3141a1a4467290830796023417c8aba91732294567856f0d22339405e89af14ae0af404690751c361b123e4c56f0bde1a444148c948bdf1b6c2f780630ade02f434680f11052339415e852d079622e41528ab31146)) (q (ReplayFast.packedGroup 6 0x447c0088013001e20ee01f894310550cb601c911f0022004c007803f12860cb444d882b96aa46cc774472d8aca30b2196c039223e46341e5802d065a1b7c457874b115a1d344528af90026004400782f10fd600bc6e3872d07c60f842bf85850aca27ac03281208e5b00b44a784eb0072447c8c683cb065a1b7c4528aa509f6104c27e88ad0e9a2be40098011001e0bc440f802f06322acc0ed8bf30e5a20ac7a385d090572b5c3348653077633e2396c0130022003c36a85d11dd219742b2872d00350cb670b80130022003c1968ae5155e054c0b68a268d7300e4525911e865b004c008800f1c2e30a488b815300d20ed467c403d89d62aaa01cc0390022003c009832d0036215426f8ddb113600744a784eb105620ec2f4883d08461ab427d86390c6e074a01cc6b90a4e210442a80110026003c196801b00721b0469b40398022004c0078a07065a00e401e4a078d7200440078013065a006c42a84df0a4e21046ed889b0dd61ba40d7801d1056253c41d8c130b0a385c42787371da920ae35c8527108221540088013001e0cb4360801a8e5b310c42a46b98022003c0098d3e865b215400780110026376c19646b18ff20bc470b432d8026004400787eb005e226c196883d08461ac42f5801d1a6e16244a784eb0d721ab462a84fb225a18ac31f81bd105e0bf407b8a770f762d045d28565087e10f46af85328d73004c008800f1e311ac639586b10e5a1ae470b472d803a253c0098011001e0cb441e889b0846162427582f121591ac60098011001e1ac400e882a8d63004c008800f065a20f469b889b084613ac358867309f620bc53b8c44865b0044009800f113600e42f2801d129e13ac5038e1720be0cb4465872d239a03dc39585911a6e004c008800f103e1fac01786b10ce62d644338aa5159e04443fc84fb1f621be417d84150e72041a396c0110026003c5038e170bca00e482f843309221264036872b081d0cb62f2872d0cba0cb4219849100da103a196c5d30dde0cb43874a078022004c007889b003a253c27585e5140e2264396865d141e0bc436990ad157a104c2e981db1f1a1c3a507c65d0026161c2c885cb01ee2d7c7db4a078022004c007889b003a253c27585e5074e46ac2c385910fa203dc0ed91cd1896104c5be49ff8cba30024f5cbad23a2475c1f8495f818a03e44abc4e90a21251e2888497199d24062f78b9313a5216e42d82f9135d1ac624a86b11fd1229e4c8896b005a1c9c4d989bd1daa227e5858b3a913b2b0c175488181a613f243dc52306aa083c43bc0ed1e2121c66a78d50908f125c19d908f0a1615721bbc45d0cfe17fa02ec05d02ee16841bb47ed80ba05dc2d085d106ef125c203908500dd0c4e217851300ba174217acacf154a13ac37e86f909f60a2c0b2848717221cfc02d8777100621ec3f6884701b20c4c17a83770ff1211e00180a91f391fb655284eb09f6121c3f28423082a191417a80d90152029c3fc85fd20250bd655284fb090e37e417a8a1c8f93000c05390131d2a12ac2314783999e144421885608d97330486d8cb11a7e10bc0a68dfa8d830b6c26f8041035e161442788510f5220446628c2508aa176471e46bf892e1582358c4e500da0b9a355c0690ac11a1e12d83688c230e5c423460f9396274c31589cc8bdf26f421189da8123024408c456f8bd62a8a2a1c2f10a85158e10a843f0cf617822aacecd12020e2223ac51f0a36066c23a454d897a336a2a5cba10fda43522a1c3931b9a2e82134c30904d1138e39384e289d3148c27444e38a4636ac37891e10bd20d4c05b84e309d33a6c53644e38a4611d425ec08b03362c6c7dc447599b6042428780170aae10d205bc5111fe202dc00b847394da439c28f446f8a5227aa234c6371f7511965d78c4a882310f421f89fa878f29c43508fcd050208a47f34381932e272c275891486ef2a9c2cb864485eb3ac417a864506cf16643fc430d80ba3eca175c49b0ab90b964f18a1f13bd0b7e05481651429092e5b4804b041f03bc1aa85291d3a04c2106c209011a0afc5b186c0841312f45b186ca83e3085452d8b5883a720d45528b4d109a30bc22b41cd86060cdc79d80ef053e01ba0cfce210c2d066601689a483231c5438b819e8077146c28f85770af202fc01d89430d221aba0bfc68f088905362cd8ee10ba2080c0fd8cbb091a01ba0a3c18102fe0d2a0a2c25f0c09027604e89c4824f080c2e641218026415208fc6dd05f2283a08ec89722f9041e31886330eb903de009800f002221da078c25d06d100b6078801d005902f64e489a3138a22744c0409d99d22722031d08f21f100b62b780bd020e018c04e80f7005a150c88f402d81e200b4347847315b2281c172814512be158c0938c82820f03dc2b783c700c6027488f80bd13ce03dc4d68107152604146328976820f027407b89ad05f215bc05e89e715be0e641e688b50fbe0dac099854c817b03dc2b781070bde041c07b809d00c615bc88f89ad01e2271c05e8a9305be04140cc847512ee33941869059133902f605e80f118ae10ec5e489e301e2271c4ec8589023a19cc2ed886d102a252c4dd411d99ca420c222410781ee15bc1e3809d00c615bc88f8b1712ad03de04e80630ade047c07b811d03a6041a08ec0f7023e051c090868b023a33920a3c11f013a418a07bc11f013a) (ReplayFast.packedGroup 6 0x14844d989cf12de03e46528f530695215642a8839154a2ac43c5874b109a226446288cb1137226c4b948cb922206bc08a803303120fbc601858523a20a0c8e948c593ba226e1788e1c9133266c4b38ca51321215641e890f11b224f44cd8967132a26444cc84df0ad2328c42788510f0e21a46628c630e4606a406988418892140a41ec6d905e22e1c88a8b3712de25ac4ba8973126a241c2b4889711121c8a41dc2f1188d20b62758bcd09f63ebc06980c911a520ae13a9182903f3a2437c47eb8b2636820c7c18f02f11e2621a89ef010516de2e685cb040610c4037429f853e081a043c5b711d902160ce8ce28107020c0438085001d10e62cf84391aa51d3e6b089888e93117c29946b981f2467a358c4eb158d19163dd88b48bfb00b42fe86190c2e31f40368c6c8bfb00b432a865718da31f430f45c58af215dc0074563806600d47e944ab89be42da24cc59b0ca61c342e58497168d0cb68b189c485bf1264286429b886a1442031c72700c50a56286850f0932157a031c3b70e220a54031854f00390a561db870f0e22126c0c18303002a0a5468f806f1a3602e4703429580d205d45094063876e1c3c388849b03060c0c5d4829514de01bc03181750392284a102c303076e3e3c67641c398862c8c60b418386060edc3878711150a2b5c334816d211e07ec72140f78b8a44ca01fc3bd0e1d00be4da8623136d006e68189c0802739c4510401182a213ea007c943005a253c01c911f0026004400786e1114a006c275889b007e20aa00dc039223e2a1c0098011001e070c41e85890036232c3fc8af7030634dc3f5802f0f56291407b8b71151e2b9c2c4821516b20bf417d88ef160e12c41fa87490d0503de0098011001e00e40e1883d0b1200b44a7801b11961fe41788e1705de2bdc0c18d371c2a2b3c552881f0fd600bc0ed81df01ee226c6158c5e81ef2f348a284fb083a16b416f87008037004c008800f038620f42c486b115ee00e488f80130022003c0e1883d030634dc37088ab198a006c3108cbd14e203dc0ed889705de369c09087291f4a423c57a401b8072447c37088a3141a006c01c911f030634dc007801300222fbc41683b70606345c62f80c5147e226a00dc0130022003c0e1883d030634dc01c911f0dc222ac6628589005a076c47382070b6201b41de847717fa006c31180f70c3621543398db6838700b44a781831a6e00e488f80130022003c503889b09d61b6c45288ab154a1eac0e188990536085427e80c5040a0edc68b81db04620b6c6548120840b0044009800f140e226c016894f09d6060c01c911f196a104c0e188990db6229470b82f1112e03dc329859b05d2174423b806d04090ba6329859b1c690a6e009800f002220b401c911f03063d3469b41c38072447c0088013001e1b6c4528acf22da0044009800f140e226c016894f0072447c0c18d370db6229456786fd154a2f340b286f905161fac40f84eb196a121c3b0887917220f143c6875d100222ac52287e50b4e00bc1b08bb307ee1e2421488970c8a158c23141838072447c0088013001e060c41d889a830b0a6c17441838026003c0088185105a0be4016894f0072447c0c184eb065a207c3f5802f0dbe22944518aa5159e1f943fc8a0d09f62b4c29a85330b0e0fec6ac845908fe070c2c485911ae62fcc07b827b0ca632ea0c2c039223e060c016894f09d6089c0098011001e1fac017836109560bc417e82fb147e1b7c06288a5115a2a9456787e515e613ec2fe85350a6620f40af83f708461e2439d8a1d0f221ddc3a7813b01b2011c0d18185022d12ae00984ab1852385c01c911f030600b44a784eb0022003c51f86df018a229456785fd107a1ae444c83b720b646ba35cc4eb118917f60098c291c2e080468b91ad067512ae01c911f09562e3c46544ab8dee0d8401c911f030600b44a784eb065a004c008800f103e1fac01786b91b8e1b7c45288af196a1f943fc874b0a660fec2ca808f08fe17f489a41838022004c007802d129e13ac01c911f065a207c3f58a3f0dbe22944518aa5141a13ec0c1882d18920be46ac8189014a1fe41fd856713f9060e01c911f0dbe22bc3a588a3141a229457c802d129e13ac51f80c50022004c00784ab11320cb41b08a1507da0fac0b08183141e019c6258e1718520edc4204a0f805a253c2758aa509f61f9419680130022003c40f87eb005e28ac5078b910eba1e343b28bb31a120fdc3c44a2b805a159c4a74a1586c200e488f86df115e1d2c016894f09d628fc0628a15005a253c2758039223e28fc0b286df114a228c50684ab065a004c008800f103e1fac01785fd0ace283a50ac391065a004c1d182831c2e30a41f78841a0b606bc4204a0f89d62a9427d87e51baa11fc29c8bb3014e061c3c8878f0e7227e43c48217069117f651f81650dbe229455284fb1146283440f87eb005e1f9c5c882f11e82375c3fc81c307f62872255c02d129e13ac01c911f00260044007881f0fd600bc36d88a5154a2b3c3f28bcd09f63ec456f86f90dfa0a2c2438b910eba1e341e28bb307ee12ac3c484630bfa1fe2196c02d129e00e488f80130022003c40f87eb005e0f2c19688cb0db622945528acf0fca281c44d84eb0dfa3ec45c7916d0df213ec1c883a91c2e121c5748b9107a60f5409987651d2a12ac8094a078072)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7401e859d00923cbc5fa823916f213ac5b18b95139e035433a84ff835e137c6528b03109e21443c38e8d0892046211cc5e91212138c256801d007a16740248f2f17ea08e43e784ff12ea25bc33a872711a6159c41e47cf933624fc4c884df113213ec4288413198a343a27fc1af1daa03544e789b309fe19d426f84130b96188434f888b0f0e21a408c844918c5150665289b284732a944268ab10bd224240248f2f095a226444d84ad0bd224240248f2f154a213444c88390e961e2c5588727118a245446583cb1bed00f601e84e30bd21c9c37782390fa2167c112910111ad00f62a0803d0105150e5918ca48a83138c0c6c5e90b3e401201ec5e91212306c6048541165a138c256801d0146012462b8bf5007a076c3e8824d0b0e0b3c0c68b63133624fc4c88e3d198a1dba0c6c18d16f225a41e683931e5a0faa0c6c1af01aa06342a189a4831b20dc76a403d965a06344e78975007a266a0c6cb2d031a1f1c3e78ab1178a0f3457d859116c630ca0c6cb2d17e6311c0c68990983717a448492068a8317a448484e3095a15040ed8deb03870cb40e14c0989c609043938f8297eb12b47e28973139a266476a8aa5109a47d25f6c66b138506365968c47131e0f3426f81af132a2fb42c2856901fa063442b4bf392ce2e744b44bed89be2cb454581af188e2d8c49e890f131e26544cc85850fea213c4268857072a0e5c39b87e50e9613ec1f791d1083e2f043ad8bc98ace14ca57dcaf90fde0e4c85d8c370f9e2bcc08a8ab10f8e1f7c3e58e3120663ef41f68369120e25bc5bc897305aa0b640d6825d1b0e159c6f445419326268c1c9854115f632025e2c9a5134625a476a898e978311747bf4bbb8f0e045a5dad12d13212ec63878a6715752ea61e68a0e972b26cc27589b096fb272c27589c096f7260c275898096f325b4275896e88eb146c28f84750336336c2884b6b8fb229143d587d515ee162410a8ba503d2282c2248a8e96c7265427589928187030c0414b5f8a263c8c7ca8cdc96bb1c7c0ce871c841b0d4c19b4209841208342e64b5786060edc68b838d017205a410243e987d2222a5a5c9870c5626125a3c3cf07a20e547f0471b8ca6166c005871b108d2c861a891328fdb19d40f842eb8e220bac38744c9877e1322174c2e90fd903de07b8ee0962f28d44c14b118032167c7314b0b92d225f436089a095cb10b42e84ad9877e2b5a569c5e918252b0610a87ab148a08d45ac82cf0ce612542bb8a5c95771c346c1870e841b083414b82e6955f291c81a4aab85ce1b12553c305060e020a549c3cb15d9211e4238712950b00b42ae414d8306194c6398a85001205dc0a640e581ca020a543c669024d2a0e310860094f70f2c38f41c393621984393896d138a32944e2885110ae33143a5869f0a8218844d181c30e19297e2cd864b1b011fb62cd8653150a1c340bb806f053a1fb4722448f8b36187464388b31f0e090471142e98cb21c34247849705d10c2e185808294b717042894a4b8b3638b45998d95061610bc0414a3b822e046405280dc945719ec8ae869e80271fc445d8be11f62004a20dcbb70836288250ac3030719283e17c8bc0940f13ac6d589c88dd30bc435845198c32130c30e4195832a0c0c046827320ce0e1c165809f0dd20cec19b8e2d0dae1464103829f0b42148c0368d57003a11da28cc08d060638b436b851f040e0a7c2d0851900da11dc6ab46e98606419c05c80f30a4632bc7168d3e832b0c0c3748335066e239c1c3838d032a281c00746e98606283c473827506761b5c2d08083218202e41c486e9001e2f440424a0f870e0e340ca809f001e1ba62bb88f70dd21472503c0b902d203cc0a985230ada33aa197cd9f065e143c24b851093df03ac0bb850e928719d486b905091df222c6db43c7a21e18e41e3403f9aca00fa03fc84f109a1cdc5678bcd00fe1bf242ac3d305aa087433e8e3d111622243eb8cab2199204e21184fb0e6e22ec1a986fd07222c4224cc995133e2264275884f109a1cdc56784fb0df2424420986211025090600e855b0e4e09021c0c9b9182e275a120c01d0ab612b40e1cf170482215400e855b00c6234c477890f11b224f44cd8995132222640d784df0386213c428885707021e1c4348cc50e9617a424c893f13321a7c81a8c630c4210fc387839107da0f541a291690e4523be17880d5122a13ac4d989cf035e329426f884f16061e1c3e58869084604645bc838108920e445428c631399234e4b3897512de25ac2758c43109e1d3439b889b182e25c42f48d848d272bdc552913e89932b0c38742c587ba0f6c0074241858a23dc12087210e3e12d634885c4858b00742ad806310aa334425a83cb065a27144d888e51292264c48d83d50e421c7c2648693058a3c5c795896d1b621574427885108fa1e1c4348cc50bba176c71e8345087e2ee43ad44b5865a270c4e289bf11a6117426b89b1087e12d45ae48d39326234c78b896c91a723944a4891b136236c4427885110ae1f5c662874b175638f47178c0301fa0e943ad4855803a156c031856510aa246c4c9894911ca26fc2b385690e3a1c841208f17095a23dc33983cb136225b44e289c3194a214442b8cc50e961c8c1d28c0290ab159400e855b00c61c74390867305960f2c1ee800f14be127c528868f0aca3c5c42a86d109d6) (q (ReplayFast.packedGroup 6 0x1be436488bb209625aa381cf5b12dd1b2627586f9158e22ec45f87d10b2a164c39b87d7113a1d342b485671bf2158c8a887348d5f0c2c59942cd820625d2090c6f91c9228d2030c0610ca600b409480bd1dc2056c32586210b361b5c177812116c60b345bc883701aa13ac58689d2859b042c08182cd09d61abc4e442cd8d5e274a090c12102060b34081810b0d5f1be445d88bd117e230439b87cb0fae2044662874d0e9635c454586af1e6a26444bf876705b63eb2357d15109be2f945f18a190afa161433d83e512f6260c4c085691bf2359a166c04b133e0b344e441219eba1b5c1778121091f27944c689bd0d8225e2090c837114e123c47a892912b2266c4c48121139d123e45384df107a28047ad88bd198a34ea176c23904610b364c689bd05e2085416d84df14622f8a087cd550a350186329802d025202f432586210b36149c36b82ef106e0b3437282ed021e0c2c0308b651fdd043e087881280c3166c36b82ed0b8a192c3298ee10c420c241858a4107ba04fc6ca84050ce6182c2098521091e0e2c07c83910e0622ec39b878710d213ec0308ed885db00b432a859b011a1a4435791bb1b2a1b242038f66859b192c293865705da166c36b86530c4223dc45b830904422a8c1ed869104e60b32551c5c5239200e2438cc3917c50c1e0d78978825300b477086550b361b5c291891f09d210bc05f8ddb00760754636817f0c3d03de0758529025102f660d8b33060a0c1c0418ee1017a03bc21785230a2102f605e804b06aa3b840748527167a04c40b780f6817b194c0168b3306060bbc3258621102602f4087c46f1546043c4d7897901820f3484b410f85b61be443888bb134a25a43d487d709d60854612834d021e13f2551caa312f922de40988b716162a8e4c688d3879a364c4b248b790260b6c5858bef10e21f6c3a68eb6902727944d58c6512e91ae64e489a31b2625b2237c82f0e6e283445d86f9018110e66608caf01050c2e184830a840b05d4537854f01ce0a44102420f8cce10c42ab849c8207149c1078103138a00744e784eb0e4e3c4c5a288d31729083e21c8b9713362424178820e8873040c4e289b9003a273c4f284eb087217a44eb912d05de0bc4409899a8873040c4e289b9003a273c4f28959125223d44c4804b0be204844cd8355041e0be44d591db00d63c4407084391961083e47a892912b226e408189c5003a273c4f289890242266c1aa8215009613ac1078bcd105e28346198c890b0e32c2107c103003a273c4e2810b12b224a447a80c505ea1ae4096412189d60e9c1788b3b1c162c4c45d80d7019e1cdc3ca8faf0b2637f2081c103005a273a081c103041e266c23789091b562624393821515462792081c46f0826083c4cd8529020617a478989d70e4e27941d38b5b02422772081c52d08de083c4cd85290be210c421785c30b7622dc4ee81031a7e1b5c01d81d502fe186245bc98918e2279439388b698e30854551c3a70dfa22ec27487d701f23f4a45bc5911312085417889b912b224a447a88b717e61c3c3ea87d90fae26ac1c887e1148a1fc41e68c3715de30ec1b490351dda10f4258813904ba27ea237c5291546279423787270de111be55189e508de14a445b87d515f231c245bcc890e4e2fcc45b4c7195462794107899b08de26241788529123e1444062831b063a3c140ed81e91356275c5f98ad70dce174a551c20f13361e268cd80c5165511be2948511018a11bc27189e488df465c107c52901da1444493846f01da0d5429484130f120c143788f8b1546020c24b820f067a0e44384805d13ca27745ad8d2f13ad083e0fe8245041e01ba3c4c0ed06aa14a458e8edf13da07f4041842b13de01ba237c529002a005c183846f22e23e2c10084970f11249e025887a8243279429481211ff61444638899a8243040c49384e9020a32043478691024132067338c808207040c274846e99031d0c791861698fb0bc42c48da8941708545054c758f822f52638c0c523351c3663383b9145229bc3864c678e22156468f4c578a521bc2629c3a705e231c2589cb130631311e4eb89c509d61ab44dc4a6b8ffa200c3d88765143a016c535856909e638aa622c1ad0b051bae2918b01016e15be291856e807f0ef437586e5007d30c64b989c31bce2662615c06b1586456a4f6c35313d930a60b9829d06660f02604c3dd001d2fd61c6906704f12fce7c18a6f0cd23dca5cac4ad133626244ee82f1112e08542c887d510ce28d42ee880f8e4e203a518c88b198a1f5c6868a30970f25ec792899895f726dc6db898694730b1c1114a31906a214427e8585018a3d7a46bc5e5180d234e37682e90be11f463e889151676314c4ba41a9835228c43c248cf9832391c8e148cb92de25ac51c8970918b0ea4416489d8fae1f2c39b82f11756158c51a889d074e312c18d8b3b014a1e5446087310e96019a44ec979170e272244dd1a920c120f64cd897b12ce1b044c84837938a26044b686c113611f464bc899f122a27223e7c9751f3225ca27fc68f0d22003a247c9e512f2267c4e488cf137a035427f4437886e22745d8423995621eb20e1c03d038608e439382e884731c9c0a641c38e4e362a01ec4e30bd2242401e859d0092070c79786531bd6172c2168407091d070e27184ad0bd224240248f2f038612b427185e91212) (ReplayFast.packedGroup 6 0x1a5426f816f178a13ec4ad8527082625f40258943042a0b6c030859b14622434352416f93421a54009898f106a2a9439b8cc5109a22ec6528c43167625a42b289af12b6332433991fa8027268413889a3003a2694275878911ba250448982091356137c237895b06aa25f402582150a4e313439389af10aa05bc0cc856913f204b45528737109a22ec009858507c61bf2096c4fd018a04b20b7cc43109e213439b8acf0fca240a096c35520363c4409681a102de03e42c28a431ea911be10489ab0f1201247978b0a8413268413889a3003a2694275878911ba250448984ad0bca1cac8f289af168625f44b4804104121f242b28b411352164456088bd0ede1bf417d88c484131cac2f284ad106a11bc56086210b0e0822206c59103b6297c4d4427192be2cbc4d58a8912be25f44c78b2f135608541388727135e43ac16d86fd233622ec46080c50fae1d2c7e9840d07e2012c07c85291ebd09c65ca85290f122684597895f1286018447b8831088a146c28f88ff0af246c43488270928725f44d5894313512e563c485231eb92cbe3c485e50e5636aa4afc7890bd2148c4af8c071355257e4af835309c626bc875835712d22cbc37e495f8f1217a456548598b3a020a3c4c95f10b21e243958b3d8bd636aa3c4c95f134e26ac4ad89690f121c9c4d788e3165f22fc3a68a2f994a26823c4c95f10b2269c27185230f121bc41a9898e92bf25f442c89a7145e12b439589af12be14a45a28c53131d257e51784ad135e21644d0897d12d206bc0208523165e15942bf884f0f0e045c4af8118965f2d04536837301f22c365dd88ba945f21644d585f11b561c9c4d78a2f1513249c585430d98ce0c346394859803a26944d389a1151226ac42c89691346150e21184eb0a8613ea42cc9a31512269c4d0842312b617c45cb8859131d2a264d3801d134a268c25689af0e56268421184eb0d5a13ec310862b105e26a43dd8b410d0a159438f853308b241d447f4a2b920626ba501c5290de5256e4ad89ed8e4e3c5a4adc9af12b622ec4f6495b805a26944d787330e6e280c4d3895b0f12263c46389a10826305c7fd89a2940717a448449eda1da1be443586b7040218842cd85e90b9927ae36785d706991e262d389af12b626ac50188bb0e66231c20988bf0e9a268459789a3135e32943c48968922b0bc47b741998ace0662488c4230c720b645b7888917c52416553833a9207237427584fd0dfa059427d86f9090e25041458b91078a1e3429a8533014e0fdc09d807902fa2bf42bf89ab109e2bc448186df1359240e87587c989d613ec20984ad135e268421189a70bca47344d48591172e25a40d7857f109e21344348acf0fca1be429985f923ca455a03cc4eb0a6a14cc3e4813b00f2118a47fc5770af2329a46fcd7713e522de0698a3e914f18e41d181eb1d710bd655282f51799227617b80cf063920f66f885b10b5e078c20d480185b62eb40b188df0eca11a450c47d19dc216da301c6030c0a19e433b8e508f171664300468785f21ce45db876907ae1a1a3a2c7270e3d024604884fc834b13ac02088bb117e1cdc3c387a90e9a2f3427d81a5018a032420a83390e8a32fa39ac4df13c90f1e02c83c68353034c0d4403b805a00ea381c589145519562c48e7884cb065c13246518b162412251caa71205063600c818c86ef16441bb42bf857e19420abc1492245039e18289ec8107039c04141438286020a0a4c1490105037e06f808281c7038c04140e181c2020a0a7c14f010502ee05d8082817f02fc04140b98172020a051c0a30105005e00b815682a7005c0a94159802e056200ac01502a5042600a8108813b268c196809c83eb263454489bc831707d4024824882ff194c24c89e702fe00b44e989c909d6192c4f286210db622ac4568cc50e9a062c3648cb50d3e19cc64a856502a1128633990d28317194c32589e50932279c0bf89c90db622ac662862103161a8433984a10796434a250c6530c9627944558cc50c421a8433d867d115e1d2c4518a0d1dc2258449888fd02b60fbc1f584a1133e0e8c47f8baa8943194c01689d302fe2724275859b196219520c5c64b0ca63b840ad802d13ce279436d88a3141a274c2758961126223f4250867b0eb6128c2b2818b03121c0c2ec834e8e07194c67b83cb0caa228c50688ab148a2294656859b0baa1fe4178853b9962267a250c6530c9627944b0893111fa3b840ad85a70c42279c01689d305b21d74250875b0ad2194c32589e512c224c447e8ee102b6169c31089e7005a274c16c875d09421d6c251c6db115a1d3479c44a18db622ac662869f100222943f284eb09aa322c25084a3153616542c9853b08521ce40538b4e8cab228c50688ab148a26bc42d8c490bb217545f3417f8ca6192c24c89e713ca18840bf8525060e1cbc4de84df0dc622ac4568cc50e9a2f942c186730bfb159438e417f805a3b8432a859b123e10bc36b803b0d5e11140bf85fd0aee3f6a2fec02d0caa166c63685fd03aa187a364c4eb090632d224cc12900c217a405e802d1dc2056c329864b1212126447e89e5126225844cf89d3139225e42758ed510722a943c5874b109a0c1c48889150b0a06242b384dd0eb627aa24cc0610bd224242cd86210c96194c01680bd02521b6436b82ef0932264c4b686611e11126624c8b370e06))) (q (ReplayFast.packedGroup 6 0x19d48fb4437856626e2125c727005a10da0a0c14113a906964388afc828b24cc0a282b3034a17a401684df009619d449288f112aa261c4e686c112e616ec4cc824b138613ac2938215025a20d45528737198a213445d8a191ce21bf414587888b77261c16d8b3b074e22f44608cc50e960fc40d681a71079092e2948355049621da0d2c1451aee0acc49981a50cea27544b98fd1147a0cb42098b2b1ff603148cd893e834b19d40d242b38cea26da0d2cf0b13a9051616689b9126600b44e789dd0b2219fc081895911ea24a433981af028a089c02085f113d60d843f986e70dca0acc19681a509d606a431886330bf20244486873f107e250a0d2c32d0df213ac45d8ac711360bbc0d242b3a3020acc2dd8cb093d70b348fc80128b7721642dd8510828b0b340d7802d139e2774081895911ea24a44c485e9207e275c0a286f91026266c62388bb117e290418183530a461ccc3a68b710afe076c2b28ceb0671256e2b485809267279433a89e0843f023410f90428567148c37b8933056637ec860850e926713a4291850d123e1584036849b203228b2159c2b30a22247c7e390c0856710bc21890dd017e1bdc2b0806902ee0acc5fa881285670acc36b858712650ace4b989b713320acc6524933926622644c8907710a124ce33a8b3b074e22f44608a61198a1d2c12a8a551a7a348c1c689a091ff0c4c1018ae10a220cdc2178aa686270ce419e86d506262a9a462c8c50e5b29bc1de872c918b231456b80ef077e144c2e4842f1209231647f88c515c621662cf885891ff144c462c43122b51cb62ac8a6f15ae080c396833b0daa2a9c42ac42f0ba11cb653782030ab22b5c285872c8de72fcc18186f314de153c3828203108e0cec396c5d11e0e2162379c303144e2b5c33380ef2046296c36b44cf8ace133c2be409b80da199c04d42d38de6267c4bd8209133a259c39682d28fe71c7438f83db0b891cb6339899d12f630b42b28a4f0e4a2a4c4cd42d3842a259c49e88d9121e1b8445588a3148a28345ac85e119ea1b3c2c989eb069203ec1e98bb705a630b2379c97b041226744b386df133a1cb44ce88ab148a228c50686f301f21bdc10a87f306921b3c2ef843b0a411fce1e587250ce640d435989988de708541a7834d07961b3c3968cf716b108264c8896712f608241ac86c11336179439586ee8413082400e8b63132625ec10a8967132e264421184fb0d8220bc41c899b0dd628343a584ad12a6216a104c97b06b2082429186f30de21cac2f84209842a259c49e88d9121e26440208523016e2b2c27485e501f2266c16d8c250f4a1eac5068dc90fe60d3c1a6820907a60bf417d8410863f273c1668ed5133500a601486951386261c45483a7139a1bf4460874b17ba060445d87cb116a13ac492895511e206b4178919b00fa1d9c61980cf03ba164c18f483d930e0b6c4db8afb17c619ec33e863b0c7a288a18fc3a7226a2edc3df831e805318942c8802916f6468a14dccdb20f60a6a3e4c17307151efe33e900885d326342c4906e829b0534174462b85f2004a224c5911da50e6e3458c090e4105161d3858b035e27d450088bb117a230439987cb1d7621d43a585af1d3e078c6018bd507e21ef43df82ab0f62287441e83f7073605120c9c19310a90dce1d58ad483271bdc016860f06e611247fb8d77169224cc34a89f30db62e3c17788a5115622b43e48acf148a1d3437e914b22a20eac315819305ea23148008ffb0dae23ae24b8f948c571bdc2248ff70db622b43a68af3115629146bb895b035e328c61684d30aca15a431543738dee11247fb8d7712b60dcc36d88a5115622b45678a4515e61d34016860f09d623142928193194630b42b381af0dfa15942b483ab0c57340431587cd8bbe0ad42ed43738dee0dcc016860e86e71bdc2248ff715aa0e9c3e486df114a2b3c1b983030da213ac46287cd074e1f241c886f708923fdc36f88ab0f563b7c076835106762d2c0ed88eb14211f366bb86f708923fdc36f88ab148a452c56a83ab051622b43a688a3141a2d244ad81930da206bc2bf91510aca159c5c8851d01f23af2224c449032624cc3758c6500251bae3958d471e522a8a224c9330a4e11243e4872b1689112647f85271aee24cc52f8413084616b4462807d0dd614443e68b4b018a1eac53c84491415297e1d388ff1aee24cc55081e916022d2a521c2f115ba37ca4afc2dd07dd256e31f863113a9250e3c98bb292270354048490d8e6e1e5417d882c91ff1b64499852712262d2c10a86f71fee149c4a888ed124227544868af911fe0d5c1aa904916961f242a9807d0636225c0ee80c5005a183c5be8dad020e1444287815b0d7d243637b8ff7121a23fa489c72b0de9243643387d51aee24cc1ab83551c521f243398f410e5629ea481c5f90a6523fe37b8ff712661cac772436785f60d9a315c62b13aa1904511462b8c6618ac90648c5938618ac4e04855936e18ac4da47c9a40a265a0c9c9730c5625c200ac7c9032600523e4d0dd0326054a190c57d0afe121419047898cf61a5c8a191a488df02ac72f440d8b122bdc56787f915ce0c4437d427183b62c4a104c3d503460fba0b7cd310105004e13889a3003a269427587890026263c596816f135612b44d790eb18b61034589416f80262cb44d08271134600744d284eb0f12) (q (ReplayFast.packedGroup 6 0xba44ed420d876e3b44175413f85f226b2095c19316d902663a789d6812f431c4524015802a147a04ac0e1236204aa01bc9a51456268a01ac019197500c604b8095006a00dc01885870b2216244928921093208342f0867300671c7c38e903d0b8900c60188099229500c68a5820d124221b440a8097012a00c401b890f00660d4c48b8ac908a6246a019d14b10de242c04b87dd0f5e00d40188033027d083643787dd0f5e025c04a8035006200cc04c890f15a6242c09fc34d05f2004c61286eb1251025604a8097925a00d401986dd1156228c5228096812b02544908035006e1c9c395893112520d6c471409990de1f742b14097941a370c8a54095812a242c3958929006600dc6e4880d1ae102562f48909120e00f44988031006606bc60d890f161a2cea049c2010012174a03ac59f0b3a21c2039c2fb23c501c61ee8389106632bc0a4405184ea09b40a4813f08d601ba027c9cf095a274200fc04d003e3984023404d9226257404a8939009a0d4c1ab893d126a013c4b084e3003a024c4a6404f812a24e4489895d009a0d4c543893c809b244c4ae80951272025c03a807300e20144026804f01322b2c27185e90bd625844a2920d12b218d47568be28133244c4ae80951272252400e894d128a02648a88951109e213401e8737159e25845e68adf0dfa2cec0628941072224f4181820c8133108c0278051012a02640e98c16920b1cb42898431085e3b6c4824aa190b2144a54ac8590b9d2a4e0a1806e95131684658491395fe454204ad1511512213a049c093012a2524275891295131ea47124a87874e3da485d4903885e240a53dc0f9018529e66f58a870ca6172c643848b20d229bc8ad41278b36049a47dc8fb0afd297e37e86f9075618fc3b046bf86ae03b476f8f8b036214444f786be94b7437429049fb925a23e44fd4a0b8b3642624fac7b504c127ae87e843487f30fe46f04955995e020a4a1c4d70ace15f248ec3f708c5243636d8a950d4d240e3968c8e900b201421348ff8ad23ce2254c441095212bc29948f18b1e0bfc61948ef89ae23ae33b90c880bb143c288805d0869226e55291a116dd21de39f875d0f261ce41fb8bb2846f1d743a9823690e3038c28844c38032168c26145738ae6238a41ec30b0dad15ce2b988ba8e8b10bc35746ef83b622cc11886190f5219cc47745498a1e14340758a090a910a6e07688fe8237046c274419b8a463ee428f819b05351bb6071850e8987186430e84c308ed103e036849b081d1a5e1a98d2e8b77188c32a4437858e2242197c7ff0851069631281a4858f1d34652424b936e32944b941458a46333c475851082431c9c376402982420514339802912661c9c3a286ef079619d41258dab0fe6004c16383531861092e0148145126601e639385270dd900a60908675028a01e449f824b12e600a450183570b7500a60908675136e04840168079127e00a41968675049625cc49d85270582050203cc1210cea051403c8b9712e501e6090810b00f206bc33985850afe1a6c34b85650df21c9446083cb238901e6090867510ae1d2c4b980791a46004a03cc121028a00b433a867d109e213456789cd11c6050459d893f0df218f431d87e50e6e2554478867b06c20cbc19684eb1f622f3427d8a23172215a43c683c50a660fdc03c424b93322cec45f88c10e9a1d2c33983a7035e3fb41f883cb0d361c942b28580824305144ee81210ce6092c4f2899b059a0e9c0d78b3b1dfe22fc1e5874d193104860a2867313ba092c4f2802d139e0b3421b89ab02420f2c39285650dfe213456787e51706275c19789c50df213ac481432f86062b2c29186d7065e20f237fcc2305990486166802d139e19cc0a289dd0496279421b89ab060606bc4ac88f51252048436882fd0dfe18c4319903f0bf23bfc1c883ab23ce2e444c4867f0d0208543b280fd0ad20d3c29987990fb51bfe0d786f911821d2c1f683ef07520eac15686ff0ace117440f46ff8df222fc3a688b50f7606bc37f85690afd1bfe03d8bc10f2604ec29c4121859a00b44e78673028a277412589e5086e26ac18181af0dfe0fb41c8887109d61b5c4e28acb107a0d4c81f8121131121c60a282cd035e19cc4ee824b13ca1bfc1f782ad07da0eac1d4802d139e256447a892910e2159c2b48765172218c42c88ac690e30b340a2867313ba092c4f281af0dfe0fb41c88437135615fc4268acf19de0c0c01689cf196220f473989c4907b148c42c85110b820cea37fc2cd13ba19cc0a2824b13ca10dc4d583030fe21fbc3eb8acf1706275c37e839123ce28d44c4443785f20f341cc8d230fde2b3c3f0906d0dfd092e01689cf0e4e1bbc125806306a6004c4c48dab138a13ac224424b8e8a0f2c39381030fe636ac8194145828a19cc3a283cb19921c9c3f985c500260a94125803d086e0b1c49488f512b20b344ee8989008206bc2c88bef05f22bbc10a87d50fb21f6c21d87e10f562bcc11981170232076c07c80fd01f60314208825d03ba0da44cd851f07223e42163c83d0cea0b1c62683931331092e0a286730e4e1fcc009824b02063c5c626893f07260b1a41ec675130e24744b942c78cea43fa125c1450ce61d1466485c5057a0b1c39387f30aca00b402485f109c6092c1a9824903b60cb421b81411aee29cc4308ab10e9a20f41c089ce907b) (ReplayFast.packedGroup 6 0x6964e78061139618d437b8a5517ca32944e6867312de148c7bc818d0d5619c424686170b461684438418d8a463de448f85608247013c4df806113960d4c4d984e30ade2b2c4e989cf024632944b7887b1ff603b46f68245092e15840bb833c824718d473640bd87561cc2027c18d139e17ac05e89d3009e25bc03089cb11d216244d982d70c8218fc0918423167622ec399873714e6078c490418d817a274c03089cb01ef18d416b89b2817b1c9c0278f1712dd013e05e89b3031a159407b89d30db2013c1138cc90ce6137c03089cb0846162447481af194a2c0c75f884f01a618dc3998869187a0a220c6c18d109e03dc4e986d91b6a013a0c6c6d901ee274c02780611396162405e899500c6004c1a988e90e661cdc40889b3084629cc6e8894b118e076c06280d3087e18dc31c833d0e620e441eb87f481ef26cc05e899501ee47944e740f780c224ec4e540bd81aa01844e586d913663744552884d113e274c652804e80c326cc07b899500c20a6c0248f2f07361cac4e780f7132a018414d896f0d82260a030c0f7132a0e6c39589cf0e4e02f44c180610d8225ba030c39b0e56273c39380f7132a02f44c182db13a606944e6859b009626fc26f818d0dca01840f290690ba2076c10a82ed042a08c409687a70f4a1eb43688acf141a1d3437e834907c616120f2c39b0e4e1cac07b8995017a273c4c182db13a606944e6818d00c21b942cd804b137e137c30b86731b6e222c39b82151f421b34096418d81ee048e5cb8994817b17a40c6835304021a5c38e8049024627dc803833d154e3b0c2e782a1085a02f433641dd8b3617a409485cb085e20f207bc39b0e4e274c1d3872b139e30e44b785270582260c16d81dd167622ec46087cb0e963b3c46183f1018a004c0d080f683bb0e6c39589cf187225bc29382c113060b6c178872713a60e9c47489bf16762c4c8cd88a9117622f445f88c103b607740f280c501ae033c1e983d50e6e33143a6874b1216241c1f8857d03421a8c80d86210c4a1b9c2e6859b139903de29382c116561e0c8c0804b085e46c407b4c3987361c9c4e9872b139e30e43a6854098730e9c45f86fc95471cc4191471d840217a41a982ba873730e455184ad13a6311c4b781af07360e641e68efe8737004c6a3839b0e39311e55185e50a4e301a61ccaa30bca17142bb868d22de0af424a4aa3954600a44e789cd0b2226cc7d08983007a3e644e94aa3893205344e9859b006623dc34886851366171455189cf0e42004c1e583990fea35b44b78ce1130505366c5814c986333ec5094c2982ea0efc19b4c25826a04dc604c25b04b225622a6cccf0a9a13a2262c4c519d52f9e0458089088a00641124b0d99ea2c3225ec4bd09d12f7624b819b9cf6066a5ebcccf1ef203148a984e88a3f148c0cd86eb0a3e01b4822810919b62d9450948db946a0f2c46d4bc5820600a47d04bc18536038c2ce8a2c853714a41aa829a97770f142f04bb78eba21e43244b95886e2f92446c88d17c92e460d681a712b11c8e0d681a70e45171e2ab8a6f0e12171a5bec0ed14de1c245a54b6f811a1a2c55546ab80da1aaa3e8c59b0fa12d2e1a88ffc9693020c2874b478c220daa5a2c35915952d0e38290b314110a8e38982a314dd1d1e26f874717c92cbe076835104020c4a28bc51701852b062188ac0961b10c4217806f0146056c4fe4b0b8b36321c2e84aff9852174257dc88b109e2ca45718be292a31d6c1f7895107e12b8e0d3875a95c3265467689a495bb16742cf80e095a703bc4824ac18cbe174a559c1930df1055e8c086af02ad2a1e33e91be94ef04fc6194a6b8c6618c42f04689835a069c34485e094bf1ce43b24563946a158a515c3a51ed527ee37b858913f505366c285e90299288653b8a0d21010a0610a80410e6e1ea44348233046a33d4140882c943b08947ee49fd8f5e17824fdc9d7095a276a144c42314e616bc144894493f31d842f04073978e16ca018c03100e501360268a5e92c301344fd489b809a00c444d48778062013443b4237809a08da3c4c04d00621e22190c031009a0c823dfc031009a1efa4aec031009a29aa343c031009a1a1a301c04d0062180a4acc04d00622f02400c04d0062200217ac031009a0bd21e3c04d078d1846026861092a300c45a34469809a11a2349c031009a1a4a20dc04d0062106a4a6c04d006237f2208c031009a1042416c031009a20b24a4c031009a3c0a1e4c04d00620f224a2c04d1fcd21fe018887e928301340188ab2820f0134083472380620134391493d806201348e74939806235d249ac0311ad5191e0268646926300c4777475b806201343ad492d809a00c48264929809a00c48cc4925806201348b24921809a00c45eb436d809a00c41b643d7809a00c41eb491b806201346b947e7809a1f9a48bc031009a35a2489c0311b59008e018804d00450c8e0188322921f00c46d9490b806201346f449078062390239ec0310e79001e01880068e7700c439d481780622eda40ac04d0062361a406c031009a363a39cc0310e711ebe0188a1c8ed300c402689f88ecb00c402687688ec3013401887648e8300c4026874080f700c4026807a8e7f013439f475d809a1d8202dc04d00b51d3e026875c8e63013451045e1809a2e422b1c0310e61114e018804d102d0d6e02689fc85d3)))) (q (q (ReplayFast.packedGroup 6 0x21cc66284fb09fa29fc6db8415083e03244c3874f0e4e1ce4387825d0b322a0a3d6c3cd1b2603043e3803d0f591f1e1e68d93018212b417c84eb137200f489689d68f5b1d644da88e1035e0f3417c84eb0b1243143cb8ba90faa1fbc4268ab1043a086c1a583ed11fe250c07d8395072e242a3acc3cd05f213ac65287f5109e1d341ca83970e6e13ec27e8a7f082a107c064874f0e7216543cb462b81a603240d784eb0df22b7c7e18487002621dc17d83030dae161c3cb451f9336259c4c889930a86265a21ec361165a10f44c8899316c644b44cb443d86c22cb421e84f992d625b44b88b79225910f61c9843c897b25b44b88589119510f61b08b2d087a26c44e28495879a1fd221ec4eb01aa2aa221bc7390f690ca660b89c885d3016c41341dd814e14d20e9c76901f22ee439841a590ce22245848cf50e06205c71f409595120252060c1a50e560304339868b0d1a003c2e2872107ba004c0e985eb0bca0ba20e9c013034a030434289e10b221cac016804f1b56281c4e48ed3131a07742f7862b215903060d2872b137a2974794871f0fe615e42e283cb00260af424a85eb0bca263406089db0fb62dac2c48af3133e2bbc626843b12f20c1c28f804102323b4c4e484f9192d069601681d306521eb44f289bd12f21cd421e818d086e1a7a0c6c523005a188481f818d0d1e1a4400785c5097a3ee47bc80b71c422f443558d31196232ea0c6d03f0c4200b40d2818d0a461d623d6c9c91d6e2c8c480443d805219cc0168523034a1aac338843d0eb3125c24680b70a22185c69885a1010510f60148673005a06360c68f95190108e601683db04e63cac30d848d0ac1074e4f289bd005a013c47e843d139213ac0e9823913b62404356865192222a9431b884d0f1108e60e986730ca226f44f2802d009e10f44e4852709d61cd40ee859b0932263402586190c2e0b6c10a90690ba2076c4598231047204b20e9c9bd13ca00b4027843d1392149c275873503a607743ac898d00961b3c6db82151461074e4de89db120217bc3568911106a18dc6628db703a51d663d689bc8ca326f44f2843d1392278401485910ca21eb44ed443d887a27842c88029137a279439a87590f5b07747d0898c8eb3278401489e5005a013c47e89db207e1a7c445888911221ccc43488730e9a44745318a7104fe1d642b285c50b020a945c84759a2523ee221ec43d091f123c0a285a10b46038a247c48f190212f427f448f805a06347bc806d091a19c430b8a970d1e1714007810514d910f6294802d03ba0a6c2cd8499133e1b5c829830b061210bc6fd86ab14590ca624781dd8bd224244bc81dd139200b40278c1b133e3b5441c8aa5157a213475b86eb00260e4c6f941dd8bd20ca46d5872b1d6e26f42f48dab0e561cd44f28acb06a6267c2918329060e25e4427885110ae1e1c4088869198a1d2c5d089af03ba27840148e2f050a02dc8c089bd1b561cac39a802d11fa104c2278bd7087a1aac586471d93ce277c4f185910cea2982373c59d19611a8e2ce84070b950c161828f928cdb166c24c85cc8b7722845e383488adf133424e41698606390c19b838702d202e41ee81528a9b033c06b89fc898f1d8453544c39e663fd445d852f0f29110e6ff8f32873730645f2897e852f31b422284c70c2d0a262218cde84d7156457a42698aae29bc2a78f871ea209a2128c55714de153c13584c2849f1d743e241258cea30543358dc10d4225740924237849e0a5c12841f187523f0c56840f7809e35ea030c3cd1349013e07b89cd0512273c03089cb009e260c01485ba81ef0a244e7804f13060b6c07b89d30e4e01844e581f1061a1c34633899500260e4472e41f18512273c027898305b603dc4e9872700c207c4387871105d6196c0ba8237132a018c5a9801306aa0f344b790ab1cd508de07b89d30e4e07c4175815b0e1e18844df8289139e013c4c182db00c2272c47481e907360e8c2a687330f521f2c6df8dd3107608da2a6c0f713a61c9c0f882eb00c2272c14489cf009e260c16d870f0c4207a41cd83a302b623a43f8888b175a306450c867d120d0e6e75d87f111161d620f8c3910512273c027898305b603dc4e981f1132a018c458801283e301844e580f713a616241c88289139e013c4c181e905b60bc40f8880f1f790bb63878ac305d503de14489cf00c2272c17680f7137d0bb6027898300c2272c14489cf17162654493804f130601844e58289139e2e2c4ca82db05da18d44b7839b0ce615345f189b28a9b0b6c31a888911262b3c3a58b990df639ac009839107960c0c5fd8387195e10e4041826d04e630c21cdc2db1fc63064661801311260e44181874b195e39ac1e58389070e20cc05c826d14250bb614489cf00c2272c31a804f130600a47568c188513013c4c18061139612b44e982ed132a0a24027898305da265403089cb03d212b44e982f100fa1f1c50688da85db1bac00984ad13a61cac0278983054231344b742a1a156348a144c60f1d9506967bc8ccf09d232043a190c2824715347bc404f809e26fc0d291e112de26cc14489cf0246018465281af109e1e1c8f08523016e2f745eb4289809e26fc59e81a58e56013c4df81a509c6274a0d2c9cf00c2272c31a8123132a013c4df8a01117622f445f8733198a1d344638413034a26ca0f2c7030ed1) (q (ReplayFast.packedGroup 6 0x10c42cf91d486fb30541bb845f024909ae47c899d073a1c0445d88b50f2a1f7c27884f306d644bc09b825d0d0d09263ca8814833b198c2368a6704d629bc14c819d049209de1be8936849309dc34685c500c90676537829d0532198c2368a6704d640dc25e800f142e0674290851d0a4a14141ae853d00922f445f385d1049217ca25ec4e51e2911b67b88f3686eb0f741ed800f0d16193452884c10c360dd438743f79e5233cc00785c523910f1660b89ba841b3e940168183076e0c0c5fe82eb0e160834847835111cd0e7e73989c6852f29f44894281915e1d2c4518a0d07aa051c1f6422b8d321efc0c0c3eb03020fc2111cadd200d088617888a515f20c6c457874b114628340478bab18061d3c0528e3684130bc475041a981d22b7453441a188b614ca096caa50d9a334427d84fd07f2107c2ca854c82532e8c0338c2081cf10c4217802d0252166c36b82970075032639c881a812b02941a540918442088c51c82c917f501fe25e807f02061bdc40984bd00fe040c4ba8209012a306c4c489b90082085447a802d009e13ac1b081af035202440648ccd005227741409035107e213c45d886719461be4552889709b218cc27d82fb10ed025603f84bd1372040c104802d009e13ac4eb8381225a1ab42c484230e6e0bbc17c819318aa22ec00981db0dfa0e44817819480ff12f4104830f005a013c275822b18360e7c49d807f11da2efc00986b70eb20e6417c88bb116a1cdc3ca87df09fa164c2ca836b027204d406c873b0eed01fe26f802d009e08241158c1b06a604b418183c50a4e13ac03f8585034202547d480e707222dfa1e2c8a100fe32941cfc3c5136908ae096822b0aca12f4104802d009e13dc1fb85f1172e22846328013032a0e4437e839f11821d2c23643f78932166c666883b0dae2a9c1fb85210a36149c3728ee716c90fde7108405161504b625e8209005a013c275802907ee26dc6c6893b13aa306c0258987042a36dc360888b12e61cdc293812c87ef00b402784eb15fa22ec39b825710d208247cc9051034a26d460d897e873f1bf427588bb0e6e069412bc02500421402115c22b041200b402784eb1846213c42688570e9a1cdc56787e50e962c6427e862b09f508ae1048257060612f4016804f045623440d2897116661f3a115c20904ae0c0c016804f06aa0e7c11583c591c206921cfc07f188508ae4da820906aa149c12b8303005a013c2758c1b23b61b9c025806b1e2203840fd83350722224c37e88bb116a21a43dd90f70a66126422c822a834b16240d24257802612f4104830f005a013c2758547188615f44a184dd0bca22ec45e88b50e6e21d43dd8b1909f614cc29a8e2b07ee04e409b82570c6a0e7c01485f708c619b440e439f89d622d43dd8535027214cc45d873709f60fdc7158b19073e25242f0858f078a245c231439f89d622d43dd853311761cdc27d83f716320e7c336881d08c6114c7b6466d8ef2203a12bc3f7085224d43fe8803078a1d8402d84630cf2095c31e878a8bcb2b7c009454789d6213c4268737159e1f9427d86f910d61adc29984130c42116458544bd84121cac01686eb189a004c2a38b410d0a23dc2e2871f0796451c15e82c3230e188417c84f71b2612f22a3c6eb002600b402784eb0a8e35dc0c98b508a8f08248f2872b189a1bac009802d009e13ac2a385870e560be4469876f042a291444a8a0e8a8f1794104872b189a1bac00991e50d2a00b402784eb05f2151c0ed85cf082613ec856882f0b2219b22a3c4eb0db2234c2a382a112d51b6617c87a70f4a225c336ca0d1fc9151e10a82331672010417a9160841300b402784eb09ee151c336820911ae17943758527165a20ec4cc88970fde254a104c66d0a8e00b402784eb1336082429382c112f6085416d899120c212642cd86d90dde174236cc4f7082641a427d8617106a19cc6628e3c841319b42a3802d009e13ac83084990b362264104884f0bd21cdc44f466d8a8e19b446b85e50a4e22a2336c547005a013c336810b0a4e040c1608b3b05e213ac45d87a90f961f5c3ca8a8b0b26165417883a72336033c40b87511196224c4bf8045184d19b62a3802d009e13ac36c82f1166e2cec45d87370f961e543368ed509f644546fc807d0b2617a44b5841f129a2592454cf570cdb0bc4016804f09d61cdc3e587951daa01f42c881db0cda25ca2a3c02d009e22a446185470b120bc4016804f09d63a0456386350599151e27588ed0aa6151c8cd8f5b117622d446080cf0fae1e543dd874b0b26165440b87390efa1e44465853511b6051c1ea8fec91b7040486a87da91971df42b385690ed2040475048c3915200b402784eb11960bc446148cb8e5600b402785871aee2d0434285650b8a1fcc019871f058643ac310861f0e02116474448c3805a013c458c4eb227122a6016804f09d6236478e8997034a266c3758b2d1769069627588e3127618d42b988bb117a2b3c5638a3d037a21a466291a705fa10742128007102e1c0c0d2881d0ed219d42b48463103d22864b5893b12e1227e7a184fa912731a462145478df21bf459d8547209120ee2cd84991af219b23e7c7cf12d5203e27588bb116a22fc39b87bb0e9a13f429a8c231b36029c06c47db814e057c09d47c78d2a00a41e684eb194a1fd4427884d10a20e441ca83970e6e) (ReplayFast.packedGroup 6 0x3b45e5896e808f26541db804f13a21b74457874b115a2bcc4528af711d202bc5fb85af03b6019c68b8c5f018a03b4113896f03da06bc08c879d0f461ebc3aa8417008d02be1db804f13a23fe44e786dd115e1d2c4558a45198a23a431086390c46289c4e68a6f00e2296413681f916ae253c0fe849f1002260a053c04f13a2000c4ca8ff9139e1b744518a0d11d2029c3108623139a017c05789a50606289c537826d1a3a2d5c1e581fd162d02be36e88a50ff222bc3a588ad0e9a228c50687e115ee0f344f48c49015e05442d983f903823f5c1f741c18c6e18e40d6868908d20dc40e087ae82a31b744518a0d189202bc07c89e9079a22943f084f703b606e40a883f308ad054655380830676377406140a7809e274400189951ff2273c36e88a50ff2228c50688ab198a2bdc27b88e91e6a2fdc2d781db07f2029c4d283cd1892043405784568193054421340a7809e27447fc89cf0dba22b457988ab148a331427b8d17018a03b44b781af0c56044c05784f503c9016638983911d21000e30a89d3009e274447480590006029c4e786dd0cea18a431186271156228c6628a45141a318c1788e9707fe3bb48288cf5019202bc0558bab1c120f541d283e1120e1a920bdc59d10a903263d7879d0bc207bc1d28abe814f029c0a489a480070bc402789d1014e26944748149139e1b7474b8675045e032445288ab09ba135c00180ab10e633147048c150d860e9415341498e520fda064c5910dba19d411788a51156137426b8873148a30543008c63143e0ff423081c10191016630a89d3009e274405389a511d2273402c8375139e1b7445288ab114622bc57c8cc5141a1d2c543814907960f6c1ee8a2b05e22eac7a0808f01f2086c0bd822b1fde0c2c1688b3313950b463fc8af70b5e0fe4257422b8b2617543d7869f09ba17820bdc6dd114602bc07f8c33120e17547634149809e274405389a50c2a274c4e680590dba229457b88e9079220cc0a4822b074a0b4432986590cb6272c2c485af0b62104c18887f907f212bc27780a3137e16841448a4102f6253c28982730abe0e2a257c5890b62078c4948457800e1daa115c2f10292013c4e886dd114a2be457b8e0908ae12bc4df80cf1252272c329822a895f013c4e880a7134a05ec7118e911dba272a0bdc70d0e0a05ea22bc0a7134a056c6e38a09137e108e389817b964a09b45374149809e274405389a506ea273c36e88ab198a2a1c52288e90ce61a3c27f869f0d4205240bd807109ba135c3ad83f30ed20bbc1d28e09019633d440b43c9809e274405389a50c2a274c4e68375139e016436e88ab198a2a1c52288a515f22bdc47483911f0e11f41e4867309fe30645f2869f0d4205ec26b82d90eb61da43cf87ff157e0bc467a81ef1b8e16242d783f9084d0f2602789d1014e26945fd83bb1f0e28a41c886dd115a1d344528af70e3e1c241e485870b36168439289cb014615942d7841308462fac4df44239b3624a21e4c0a7134a289430b827308ce290400740598c2a01644d942d1872208ae05389a5164a09cc2e2872480b318844e9804f13a223a436f88ab114622b46628b4d141a1d3402c839107462ff44e784df0b0a0f8c1f38e3d0f123d04243876280b3013c4e886df115e1d2c456874d11562d343d58cc5139a274c1e4822b00b213642438fc1194615f422b844f034e12bc2b58843109220643ab87410086003416883eb04620adc0f48cc70c850f2602789d10dbe22bc3a588ad0e9a28ac0d683cb079239a44e743c98d0a1ca438f422b809e27444e689d3014e2694474822b0792273c1bac6850e520dd438f43c98dbe229457c8423238e2eda115c04f13a21b7c4528af9139a274c05389a511d226fc3868729139e471c26f86df115e1d2c456874d11562914662875d0e6221e41158649079239546304615809e2e3c4e8414990660c2c1c48387029209cc4a744238846162436d8c11114a07ac0f1889a80f715ac03d88448983168c2d08615098212fc52d8a148d8318c45b6411f81fa047a33cc4df0db63b1445683e710a519b63f987190b8a09cc11c8f2b153909a62ac826880bf168c33685a3014e017c4d2466d9a5a2652331cbef1305135626a867b0d3d18ae0d180fd0225179621288c68a93076c61f4315862a2d3a268c04114750cce2a480e280a309cc1368051001e119c62e8a92854f2eec230417d8666143a09ec3d50ed104367e682fb0691029e1e68393009e274407b88af0e960fb417988a515f20c6c0b0810d1c760fac0478b9d0fc223a41b48c3b037605f405382a70f6e04f43c887930f421cfc03d81ef09a223aa086c39305e618ac1e680f7114a228c457828115f228343a58b9d063627a4624808f07d6003411480a5021a1792315c04f13a21b747b288ae8bcb040416e87c30f0116b62ca87388a8f013c4e886df114a2b3c7a5804f13a21b7c4518a0d114a2b3c1d582870b4e1bdc47485e10ef6151c36884ef121e06e41a4834d07960f540808ab3185a15943594547809e274436f88a5154a151c2d684fa8a8f013c4e888e9050e0eac3a786df11463c3c29ec41d0b5614260188c328a03241428488590ba112f633c876883ab1f343b440bf8dae1c9430c837f0c32185c33281d51c4210bc05f852088db2b2c29180b70a220cc454a439d9bf6143c28680e301d6))) (q (q (ReplayFast.packedGroup 6 0xe61ee83db0071051641e86af04561c640a290c114d908ae3f983dd09fd08362918946840f048c29486ec839b367c0e641f18b4218340a1838c83cf1d6c1f891d1074627e20f2c0131359070622f845b13f90626199850e81ef076c00540d9887e1c8c2c240a98a26241421885c922b5029e3988b80812b192c59a407b8c96166c30c86171712404202dc5a318fd013e2438646808b01143b8804701b205947b5404781520252022c77b0ec2393c15a834e8007000c4ca8047134a0c0c022404780b6029c4e940458dae016c4e9804f13a2011c4e58003132a23a42c386d50b36167c2ce89cd014603dc45288ab11462a9456787ab148a283403d89bf1f622b7c37e86f9134a0e440838a6b0ea61dd402280c515ba03cc7cb8a3f15d2243c1e5892e808b013c4ca83370676076c100898306be085408585df04660364420804480f703dc4558a45114a2b3c2ce859f0daa161c027885900f61bf41c88c92830721642e0910c830306bc61685850aca340203dcb2f130608542ef843b00bf46c45aa405b808e272c0018995009e2744474805b134a017c1c88edb08fa01ea0a8c72d08622a8203dc6df05f20f3445288a3115e1f84506874b18920da41b583ed07d609f4056868880c31b54553832715c9017e65489cf00c21b541778aa700f625bc02f8983040205445698ad702f505464b781af009e27441e688e90dbe228c45688af141a1d343a58c4907de47441f680f901fa0b641cb89070b06159470f407b920601ec4c1820116422b5c38985d1085a2a1203dc04f21462742030c04f13a21b8c4518a0d00c225bc414866280c332a44e788e9035e017c4c1820106761c6c06289cd01ee22ac45188ad115e29145068af30e9627a4624862b23a203ec4d9821b0822318a02fc04f13a20f34576405b8006265402389cb03061ca44e7804f076e0c0c4e886df11561eac02d896f1052260c16d8549076e0c0c19d80e915ba2b5c42385d080b7013c4e880471396000c4ca83b70de626fc36f88af0e960c0c0c18729139e0d8437b88e9021606bc02f805b05060fbc1e58ae901e6345c646833680bf06bc085804f13a21b7c457874b06060fb46c883cb13062ba41008b7680b71b7c457874b035e4744456874d15e622945528585194a135c26e87e702ca140c7cb862b07f20cbc3b4404780c2011c4df804f13a2017c4b786e1115e1d2c456874d114a2b3c5528af7035e000c4ca88e913a63ec40f88c770dfa1be40e0805b104e23ec2a38de480c3013c4e8805f12de1b84457874b115a1d344518a0d035e000c4ca8061060626941e689e918920fbc15480fd18461614252807a80c3013c4e8805f12de1b84457874b035e000c4ca815107220edc03083ec82a3013c4e8805f12de1b84456874d02a218845fe8541139d0546023804f13a2017c4b786e1115a2bcc4558cc5035e000c4ca8151139e06040ed833b018a044c6168c8b031215ac4248a870e81075e36685ab169d06060278c2113a1054602789d10e522ff47d282eb0c9a423c4e681db17f1017e02789d1008e000c4ca805f02a21b6c56888a5115622bc4e98cc50e96075c4d28303076e07941a889830302273c394820c830323a416d8c19143235fc1f88181056e0f2c0d68ae1120e09540f3828c83cb013c4e889bf0db622945528337066a03140ed8bf70d9a13f20ebc05f008e26fc02789d102a21b6c457874b1146283445287e115ee23a417c83cd18920fb41f5836b06d204340d680ad04fa1edc5e7868882a3000c4ca81c10b1205420e0c62108fa18fc31b89d3139e3b6c5fe4151808e26fc02f804f13a21b6c4528acf115a1d34457874b02a2070427684ef0da2228c506810b0006265447481d707da2e8c0d3874f0efe36ba0ebc8a3141a042c4748281079a26940eb874f0efe1ce4080821b069907067d881ad1b36274c1f683f10b0a15941e5869d00ca273a0a8c047009e27444df86db115e1d2c456874d114a017c001899511d21fe417c811105f626940e083d303ae05440d68d9b196a161420e88170645075e31086410c72274c4e783b717f907061f68ba3035a05464a48cb480bf011c4df804f13a21b7c4528aa515ee000c02f89d3072207040a88d630d9a26cc5c286210c6e2ff44e741c1914a2a944df81651b71054602389bf009e274436f88a50006042c4748b05154a2bdc27d85030d9a13bc06c87770e7e0a1c14585b480bf042c02789d1137e23a436f83a9075622945528acf0df218fc3a78775160a13ec8c28502808f013c4e885a70006265402389d300be054436e88a515ee070407681d707220e644d283030676076c1038a8f0d562f7a0ebc04f13a2011c56a89d28383013c4e8804713a625bc56a804713a6013c4e881511306000c27b88e907561b74457874b035e07c4456874d15e631dc61691550b0a1d3c02d84a50eea209c26884e082a3011c4e984f7009e2744001899511d2162407b88a5115622b45678a4515e61d3405389a5060631dc5c186f90dfa3b8c31f839107561d3c2f0805b0eea21f441380af12de06bc6168a3b0b0a23ec252844b0f9a1a0c58440af81da416a053ce1301ed017e2d3804700be183c4e9804f16da2742023c589009e274400189950dba22b457980a705de0bec17c82fd134a011c1e58341015e345c25d81db14de075c5fb40af818a) (ReplayFast.packedGroup 6 0x40c09880c100fe270c75489808263040c01c8029025a026c0319029025a00e4031801d000613ac04d8103005235dc39382ed07223e1c23e813112f644ac32a899682630bc4620876f0da623544c38985146e291443a8abd1256188c887831b19ea30541fe854c825b026c09684e30dd600e406080290262064c2918169020612ac4c883030d7d05a609684e301821bac04d8039005a000c0148131032613dc37c88bb117a22d43998869198a21d43dd816911b226644cb899b14b2231c52a8f9f19ea0df20b4c8c10e9622f443a8cc5013604b427186eb007200b40608029032635dc181917702d644dc3008d3d04aa06bc0b4839107da0f2c1c782651e8905a61a980391f5205a2098c6eb013600e40168029025a138c06082f10326148c6bb86f9074e22f448c8cc510ea031410685110a1e15840b8816b086a24248f08357080a04c489b851b021e08f412386010e2a1c64816412d825a026c3758039138a006c01489b10336264c25580630181066e17889c10072270c472801d000635dc1b08029138a198400d869f1116222439988690f2a21cc6d1910f045a33d42798bed0e7a1ee4157412d80fe03041208063095a00740018039013635dc3938f170e220e4428f800309d60bc452184f8813709f404d819b0dd60074001803900520a9c03182d305e204b44e289dd131213ac77c412d85a60bc414b84eb05623a040968d7c854f030403f883684fb066c01c803d1836030403f89c3132626c41d386fd117a1bac6628a551389026e04d852704fa0304153842d0616460414ac1f10dad026e04d806b052a0a9e8ed85270582066c15384ad020600e4014801d000604b609684eb052d04b614b812d045636dc1788f25136d04b644588890e6e1f2c434825716b2414487b86cf13321d9c09642a7895a040c01c802923b60b0400e898716f625ec2c882f11866221c3938abb0c42233a04dc09b05290a5e66889811f4226c214ac0c104fb149c160807f033626044d8807f007233443758bc48137149c160819b2302026c2ce81f1a362406204dcad700c60074516809b07721574389419b8a46066c00c842f1bf6247c0f8829504fa1c9c5f942958a2201b415a8bc084fb00b42b041f18a46066c2178511123e16746588fc6833746040cd830b0a4600e40df90c10a1e07c4034817717e907c60df90c1041a01bc85081bf218200b4291851123620c2c0f89109168907c629184e30f0506fe29184728337148c8c080b921ba255a0cac2f1127105ae291820d033614420afc57d0afe137c0b541058c46223201cc1bf0722057c18181050072030403f86eb138a33344e0857303b60cd48178355032906fe01c80c100fe04140af8ccd13821bf445e8cc50dd6271445d88690c6a1c0c39988c70ae6296447281bf05f60bf40f883d5067e1d9458383f5006107c637e88c10e963bfc03381a7035a077620d8768837f041400e80030072030403f86fd117e1d3445e8cc5117621a43eb815f0dd627144728f61199a07c44e085890c6a1e5438184f109e61d941ad877f10122c1c1a68441194a04020afc1050072030403f86eb138a239400e800306c2264c1788b3b074e466c45d88bd116a22fc4608b130fae21a466287bb0e9a1d2c7b081f1040e0f2c0af85650ace1c943b287690ce61e843c787db03ba06fc67a8296837f1e5429c81bf08021ce20eec7d705e2000427980a50f2a3f4c2c482151f3e07ba0afc15f09e607720afc15f04fa2e7c0d784dd09ae079a13ec27d01b5057e0d6815f0b020fc429a84d70d361b34278835b0bb909f63b889430ec1081e4c991fd1456011c60180db194204020f8c14707aa3bfa01cc7270fe600e425a872080731a3c01c414f8daa07c20a2c50f0a2210ac2b04105840e0514716827d020a053c0a182a6829f148c48f85a1080e101454b810e820b09f47168207028a053c037820d052a0414153c30b189e20f2082c27d029e01bc1068207195e1684215846b06060a2454b8fc7001e041425a8a6c852b02e465785a108d629320a7c27d1c5a148c0a2826d029e143466782a70daa0c2c203909e829f0514291827d002a0ee4136806d029e3b341858a1b0ac1053e0a2852304fa00541dc826d00da38b41bd814f0ac10056136838707161b54185909f1436102c00a427d8a46081c0a28609056a182c7e48cb1107a0e2c13e806f141234847708295055214442478e268553148c202851b0a7e1aaa14ac5230a1a101425a851a84fb01a47958294840f09f41368273040e1b54185852305520ad4037891f080a043a15ac49b05bd0aa630b89f108d6247c03742838a1a248c24d848d0c2d081e0a28bfb050632bc1034283828a09f41368a6f05060e240bb806f195e08340b78554850709f40a28bfb195e09b40a180b9041a01ba13ec14517f609f40a786d523720c2a0a7ccaf029e0e3a13ec14517f609f414182a7995e02e41c74283850609f40a286d506060c2c30f84070a1a14a47e38e270f910a0e13e81451e560a341418a090ac10a0e5fd8b250c32367c7c386d50b4202e42aa427d850609f4146c49b091a186a13ec14505063cac13e42838a261d14694427d80de09f441e8d43220a1d0c2b0851284fb051403786d50b3634742b08d290a2505167168144845726446db897a828b051465785a106fe2a6427f861f08e2)) (q (ReplayFast.packedGroup 6 0x388405f823a81830e9c05dceff1de231aa04ac0130c961a142cd80330e52279c03f82b9051e17141738725012a0f2c1c28efe816700b424484b70d7a1a8c23b405d8026166c342864b0c2e2e2403f825500661ca44f3805d0b8a09cc15f89ad027e1b141e6839906d2179c3f190f1131501762cd86850c96185c392805d228e07941ee805b001e027623884bf2362148202ec0130d0a1c9452789e707320be41e5802d000626ec08588f90dfa22ec45a87370fbe0da412a807f13b234a460b89c70a4a3fec28e899d01f2017203fc64b141501ee009886915e21b741724079805a000c74a89c88097037c061403f8d061d04442403d9ff6125c0578b1d1ffe367c6c44039876e1bca014c0c501d62b5c389850b00ea06da00ec3e917c9004e0098079016617a401e89090245004e03c80b3003a000c01f8039165a012c00980bb01821c9c0a6811b0052188403d89c513120c7c1e68a21105d01ee14b84eb170e233c1c990ff112e222203cc04b007e01ec393807f14ea17c403c835880ff01ec4f6803f0072004c059801d0006012c21e407b8072004c059803f018201fc87586fd079a264c45d88c123361f5c3a58c37040d01762c48393079a2eac2a587d5035a2be43fc87eb09e624e2025c0b3095a030403f803f0072004c4c98adf11761f2c09185270e5612b4060807f0072004c46b86f5158a270201fc03f00962c04073404b807e2e5c025805d007201ec08180c100fe027203dc5e900f5040e0ba803e80f7017401f8103009605d401480c1207e01fc25589b0809700fc1aa887b140614a407681b1009609140b486bf067a2a9c4f78144807f017401c801300f606fc0cd803f09c603040c6902a807f01740df819b005200fc4d88661138625b44e089c5020a328a01fc05d037e066c016803f0aca01fc0608727199237dc176900d0596307201fc05d037e00a40cd807b06a600b40e187271826072437884c9007e01bc23e80031aee00e400981cb005e077437f8b230701077627584df1886213c42688510e6e1f946628257182e3a542998e2b0d4a275409b845d0eb500be01789b8839713ac0e5896b11c226dc61189171095072e356874713ad07264d889c31382271431187468387030481f807f18f6213484641bfa3ca01ea0cdd20700f5064e016800280f7039c03d80c1007201fc02e80b3013901ee02e80b30072004c17c84ad00520f3403d82151442292444389b71b6e277203dc02d000612b401c8013130225944bf87c7131101760c9805d00f6070c091419380ba01ec00e80390026000c17c84f90326048c01c8013079a13ac25682f90f5a066c3f8884f037e27ec7698988837f3eac652897e83371f5c3ca8589111d064e03d805d003a048c256803900260be400188e512da27144d883cd0e4e1fd4652814d07220e541cb884f10a2212c4e08d0b0e1e1ccc3eb8cc5186618846248d591ec213cc26a8fcd0b5e03f40ee4191865625520b8c19109fd017601c835502e221ec501852901da0a6c62b87270096091419e904500b905c62fb817102eb1c9c62641718072004c0168003018201fc47289b107322b7c45d88bd116a22fc3998cc50fbe1d345cb8527017617ac34b81030cc227046858ae718de3a2c31a8a3d1e9e19cc33d8be3082e05ac2c085650ad21c943b4875b07961ecc09a8e7706d905ae0d68ae282d347845be8dec8263180460485fe8247030403f803900260f3435c41218b123bd45cc411b80722ec205dc07f007202ec00940e7895a030403f8039002602cc05dd0f3130102ce03d80b2816f0e443fa407b805a00e4291807b0176138c08d81230d56039c0b5867102ea142c2b080b7091a34c40b785a11975039e29185e901ce11b208dc4e316d2123a059c1310072004c016800305f202cc014811b12fe26dc47089b909c6030431283cd07323ccc45e88b510ea1f7c60a866b184a0daa08dc0b30052148c01c801305f205a439384e302422b244c388d5131217c41e6811b0ab229bc3968ad712f61c3c14e817b037e03e46dd834b0a9610fc3ec8cc50e45046e291850f1ef2046c0914169816603040148039002605a40b8803900260f340608523207e306c5b480b71816392c27441718072004c79988bd118233143a58be51a460b320b4c9871312137c0b440b38a4600e4009802d00060be427b84ad11ae301c0608d77032617ac4c388d512fe26141e6839918ca234c56f8eff09862d6c7fa8927049222ec0d68417016625ec3e5893882d318942214131844e04c405dc0390a4605a42cd849901ce1b5c48f85110ba2072c3658831017505a6291807b0be20484565848f02d60d6479f816e80f72d04395868511ee01ec38f85230b8a0b0c15e8d29230e247c69041318262030411384ad0052085401c801302d2402c55789dc82d312b411380290072004c0b48fe523de26da0b4c4ad044e1c9c6d585f10a46085401c801305f240d443787dd118a0d3407c81bf20323372098c1310a4600e40098bef07321f546b68c7b059a235c0c9413180720a84009412d839222e204dc19318f5018e018874e80731bac04d812d0072030403185230be2048201cc039013604b40c98c7b1112219c01481931aee0e6c7984063807200a4096809b026205a403f80c100c60d643938a7482d327144c089c100361952098c12d0072) (ReplayFast.packedGroup 6 0x244c3e08bd5035a06bc49c40af80c6037c01b802d000617dc0578b2d1dae23f44d789db220e267c1c985890dba2afc45288a303c61f843fc8a0d12260da47b0901c815f02bc01b80df0206018c34a802d000641e436d88a515ee2c3c2c488af0e96228c50682270d0a26bc88382f906921fe47b0821b09d6244c4e487c100fa046c1838ba312bd02be01b80df00c61a54016800320f21b6c4528af7159e2c3c456874d0df21bf4320863f15be0eac3988823015e268c2758cb705ea06bc47d40af806e037c0318695005a000c83c86db114a2bdc5678b0f0df218fc37e83ab0c821cfc3bb873110462b7c2c488ad0e9a2bcc4558a45061e13dc03e8969185a06bc51d81990ad223ec2c2844b03a901f603f803720023fec24b89ea80c7004c081822701be00dc01680030d2a279c4ec8063070a2b343f78013070a1bf445d87cb133a162447c82f118961e540f181eb00fa244c0d68c7480c7004c01680df13ce00dc4ec86850006018c4d68adf073222ec45a88c10e6e1f7c3a589bb182e271c09f83cd1a460da40ae897680c7004c4dd80130d0a03742b2872507960c3c01680df13ce00dc4ec88f90206089c001810507560ea403189c709d60b5c31f819a80c7004c06f89e7005a000c01b810313b21a1403f805b01ba159439283cb020a0ea41d58391058a0c0c2c488f9087232bc0b780af0676130485a833712ee076c11f861b0d8a0e0c26680c3194603e442787330fae3d3c4668063069504160be86fc81bb004c34280df006e01fc4f3802d07ee0c0c0b4805b0e4a0b141e5830f13b223e4081822700061a5408286fd0df23b8c1c883ab0c7e1d3c3ba81b109ee10e4657816f015e063426080a312ee213c30d80dd035e1e1c1c18a7b022506c600988f90e9e127c2c489c709d6066c053857d1262213a0cdc589225a335417d8944820b004c181802d000622ec45f87370e9a05f41c88105031b004c057916682fb004c45d873706063bfc0d7897706a226ec60b89c7163a00f47ba852502f905a601680030b8a039c1398f630722186c09986fd08b2191429b4103802601fc06f8685005a000c08181690e4a15940c68273164a186430d83910daa11647b181330a6e20fc3cc8af1117e1b7437e89e6831b1a140b487250aca040c06f803700260a941bc817519961b745b688dd134e25f44568641042a1d3451983d909620c820bac013174e26b20b4c0130206023403f8685006e00b41ed903d057a41d42d08477091217cc3624103802600dc2f98685020605a403f802d02ea31b40368489155505d6342807f17a2185a0b4c01300fe00dc34284bf097217cc30d86c5051e2dba081c0130d0a171439283cb00fe037c01b810302ea016c162852101f205a436a85a1218246c485f82d3156e37620b4c07f0d0a185c882816882eb1a142e28725010a0f7a0b4c4b716dd053e0d790e48207004c01b85f280ff004c0818d2102b6188406f80370d0a00b40018695029e01fc4f389d9135a1be41cc8589117622d446087cb0fbe1d2c09f8a77079a13ac03e8369138e05767fd82551a5101fe085815b005a000c5b688fd135e276c0ae807f0db63c3c27b84f309e2229420982f915f23fec4cf8393127105764d789c909d601fa0a7c1030c42037c01b86850237004c016800302360f2c392856508f2441c63d8c2d0fde348c4d6411b82361b7c45288a3115a22bc5678a0d15e61d2c37c8115135e276c183885b0252162410d82f917420534610411b8026279c4d68d9312ed040e310810316da3484081815b0c42037c01b869513b6046c47e8361005a000c0a2853a829b1fe43f58a3509e61ebc78d41458dba229457b88c70b1216c4457874b114628343f282f11dd6078c0f587f90fd63d842798913102e1e443e0874f05ba455423f8bad119604ec29b411b80260fdc35d8d210206193c31080df006e161c36a85a30b4218340a78143071e367c0b98e0f22023b0406191b121c1040e0098d210c9e188406f80370d2a279c4ec86f9117623043e5874b02361624081411b82b600b4001811b00fa0c0c6988123829e1b5a03ec01309e213cc27586d111f20e1403e411b802613c427984eb0da223e41c88d9f00fb2674629807d1272078c0f581af122631d2081c01301be279c01680030c421be445a87bb0c9e34843428ac705de0bc44ce8d9f020609d43068438820b0f144e34103871a04cc29c845914ca053c30f40e78b8a1c6468340df8c9a2ff43948fb701be19341ba8685005a05dc1e08299052609dc6a185a116c23a9a06fc64d0e520dd43428c0f0e1e31cc76d871f091a320a059c03d200102862c4809585e227ca03fca0513b50176575883e806f01742cd86850c96185c22c807f005a00cc3948095013a028404682c31d461c942b280370a4a0a0a01bc02d00061b6c4528aa5159e1f9401b853309d62b7c4e440a18d0a192c03f859b0c2e027401685c50e4a02847518c0481431a14392864b00fe166c30b9037013b290402d8273001e171404e40958d0a166c03f80950e4a41f434280950e4a451c325859b0c2e01fc05085d1017e41a204ac64b0d0a166c019872900ba01fc2b285c504e6057202ec0130b361a14325861700fe01744bb8033035e02cc04a86c50bce262c06f85650b8a15fc139884f21e226b206fc0130d0a0174325859b0c2e))))) (q (q (q (ReplayFast.packedGroup 6 0x137c59482c1188a069c0dc427780a600b44cd807d0dba22b43a689430325041e029802d133601f436e88ad0e9a228c50688ab169a33140c9810704ee0a144c8421984321102142c8d9045617641a64219900e202c40b82190e8109de029802d133602744cb807d0dba22b43a688ab148a2d346628f1d11b22c243e6867b132239a426d81a7035a1d6c0dcc76108d22f8a083c193013a3c7403e8053005a266c4cb86dd114a1fe42758993115a1d344558a4511b203e4083843b160e05361a280fe820f14845aa8565132230344b340ff8dba22943fc84f309d61fac457874b115a1d344518a0d15ee0d2410d87af0ffa02d453885b30c6e11a421381ad1cd102d61a4821b00ce0532057c09d132e014c016899b133e31dc03e405380fa0274029812b133d014e0c9809d00a61ca434a899900fa236436e88a51156228c45787e1148a28343a580af0da213ac4c98f7716ce263c1c8800d079a2fbc4f4821b06d20fac48982590f820b72057c07d013a1b7445289990326225c0298729015e0fdc4c740af86c22cb2029c99900fa265c78e88d9133624fc89586dd07b22fdc45288ab114606e457b8873198a469c50680530c26298c1bb8c1903da117c3ce87b10ec21ebc12f813707a213cc17e804701fe02d202ac6dd114a2b3c02a409d813a02bc083400d8b22003480b419f8b2219fc548410780fa00b44cc85910326041c394865d195227fc53381770dbe0a9c60f88ab04ee29142e384e50bce1b1c3399102820f386403e40af813a00b44cc807d11b2064c1b08149133e02bc31886330dbe229445188ad159e28343a686fd075629ac08387310f1a067c36889131ec2086c1a483d507c61da42b3857e833f1f941b3889705fa070402640af80fa2db44cf409d80fa266c46c819313221b8c45288ab115a2b3c6628b4d0e9a067c1158673127e0afc5cd859b0c32185c05f8725015e41a404e86648457137c66386a505aa08ac21f82c10ad21d943a9858502d606bc72991728457137c1428cc708aa0af4227419f80fa266c4c886e3115a1d344558b4d198a137c115822705961154227819f050a0af67298c2e833f01f44cd86e3114a2b3c4558a450596318c4cc82bf0b3619cc0cf82bc859710ec15e42c382d61612160c4df0b06365c0b542bd932201f44cd86e3115a1d345cd851a8457264403e899b0dc622ac5a68cc509be25ec15e822b2006104c339893f0c42113c2cd843b13e2185c245803b0dad0afe31086f902fd0af64bd899b1432331c3108673127e166c30c80331166002c06f42b989d63bda15ac6a1090a1a9202ac02d1565014e02a8052809b1b4402642b180d233fa154c52d0ac10a9e296855c802f14b400b41538a5a054a0acc52d02b10a86296855a853714b423b42978a5a11ea0aac52d02a9000e2a880028527153c001428d8ae2000a144c56d000501ce2c4807280a7014c1e3428392822aa213ec6cf0ac5026604c810284ef1ca413b41f583ea039213ac5e7119102a639680a8834313ac0d0426b80421532134c493081d0996012894884af009449a42498b420a22123c59b14f1087e044821e80a309d4028424596620572120c30904d1049e32b8126847f1514001423d820638f4058404ba362012a009c01304d50676009819c8477004c1cf4239802629da116c013217d0836009871c827f004c09f41dd802625820eac0131c65072e00984a08393004c35941c380263fda0dfc013070906de00990648363004c1bc419b802641720ccc01321c1063600990ca830f004c62f417d802640c20b7c01306bd05a6009898a82bb004c47c411b8026277a082c01306b9040e00989e281cb004c4f340df80261cba058c013137502be009852a80ff004c4e3407d8026267203cc01312ed018e00985f480bb004c2f6405b80262762027c2f5156901362998539030e02c201bc4630a7100b602681050d0a01fc05783f700c6037c01b802d0b4243f4144403786062904162800f0e4a3d8c2b2813302d2017403c402d80261a1403f80af00b615dc01684b90a3614848d8852a805b00b406f855b020602bc082916b0d0a01fc02d8037107a013c03780e51b3e0c0c8118337216a08fc362404f88ce102424e404d815e0414181868500fe016c5208037195e05bc08d804d0a2610d47338d29092209cc2e2800f009e1c92026c0af006e1a1403f805b020a0c0c657816f01be046c031807d0dba229457b8b0f0872161c081916b148200b42fb866d04721c9400783cb093e01342468493051a013e26583830a2d013636e88af0e9622b43a688a3141a22ac52288a5159e2bdc05183030d2a367c0379023066e42d40ad814303b608fc06186c501f213341a7821b043a04ec2d9804d0252013c610404d8dfa1be41d4863f009a1d3c44187390d061aa209dcdf50b09046e5a4907f0a210416057836100c6040c11380df006e00b400185f70d2a041455a8acf0df21bf45678af7005a000c2fb83a720920eac1d488d91e3a18fc026874f1106046c17d8031128a23344c8411b8dba228c50688ab148a1fe47b08913043633d451984b10d05041647e89db133e162417886dd114a228c4578af715f21f943fc87eb141a1d2c75584f31ec203741d281450c8e455424084870b66078c48988170f221f0446582dd0a6e2eb409d40dd89e613ac1788abf03c6) (q (ReplayFast.packedGroup 6 0x2c433a8b94837b1b8c45588ad198a2d34579874d022a06f44eb8141045626d20decd770dc6229457b83cd115a2bcc08a88af0e96228c50682f90cde16bc0de8ba1016905ce17c810302360f3433a8a48811707f47ff804908ea022c5e884450dae006600c83250575022e04584c480df01bc537850f02e61c4a0ffc5e714ad074655c80e4833301fc4e08d0b17ed065e13986910c31062e67a81750b261ce20baccf50bba176c10e8410823b244c7428738819705743b081dd01961782083c197047d036636d8fcb1e1e229445581e303d61f944398cc5234e0df205dc041046900e601c80b08153069c2c240398176040c310810700b602bc072811b0c52189c01c80a9111621a40ae8eed033e069c2dc88908153046c08186751b6e08f40b480a901b214946cc8075224a29ba06cc10309be046c03c81af01b2318c429886c81b30b3c06c810502ea01e403e8103032610ec0c581e5023a07fc53787130a263e1c1dd8fc71d263f54107411d82f606640e78225054602341078f8681b31cb410085010a1902a633a8db702d20574209842f01b210ec21f8723023a074403e80a921b6020a0e8c04900f210bc167830f020a062c0f2830b0dae44242e0825283170e4c24a417594a607440c5411d965e017c5aa80f900fa46042a581e481b3137c5938c628073046c05d8103032600e405880c180fe137c275867502ba08ec495884d1112036205dc107005600e431080ba80973fec2178aa70a4a3fec7c584970552423c0b681fb009502ee02d809301ca02ec29280c102ea179c0748285236243a402f40c18a4a4604060830b052902ee04980e500f231940f280bb01831b9c0bd807d037e09c205dc07918ca07948c083f7035e0c2c08e80c100fa020c0ab83910175055e19b833b040205ba08ec68d0d161c5c0ab800e81271ca44ff819d195100ae08d85910326041c02d862100fe13ac01580e50e5227fc6548177054e0fdc0f28a671da605a42f380928057041c01c811b0512064c03f84eb0b22016c08e85e7005605a40588565193a30cc856884b17e1047603e811b032600e4083805b0c6601fc275859102ba18843cb87f905721e643ea83ab14d6047410085d3082642b208ec07f09d605740b48215023a3d841ea876112b22f22015c19300fe13ac08d85e702d2085408e83cb00550a260c9807f02361644458420f89ce0a5c10742858b3e2b6a074c59d085e172a026c5e70099034e1c883a70e260392026c201166a060c2e9403981d20bbc083805b0c4204fc178807d01a6080402680e50072289c1db8d17211e2a14079917b00da390a026c2f100fa041c02d80d304020bf417d82f9027e064c368811b02ba188405785e7166a174c209818300fe013427d40d3820e0bc403e813f05fa0bec17c80e9032601e4177805b023605a40b7828501ca085406986d710b202c418983370082076c1c88233167e1bf2069c6310c66189403c81af0da21b3c0ae807f009a43345e6882d109a034c17488fa850b00e41db8337066a03cc0e140e981d201fc177810700b604fc178807d028703b436b8183165503a609f810701d20bc403e81930216057408d862505ea219c42684f70dee0a8405786d10d9e0bbc02d862106c20bec17e804d179a13ec06284131d92090c37391b10186050c36b83f702d20a1438c8bdb0a410a1612186e72362064c25d806f050a15942bb857d052e15ba142c7250a421a2c5e8404d8c6620bc39b87bb11763ec453581c10f1a0132074c4f7020e016c08d862101ca03a4178807c81d31b3c177813f03260edc51386e7105232a40b48103050a03a407082a7092e090a142c2db1a2e076c3f642778c52189c2f041c3942a419c0964197851a0a240074155832e05520d3c1ad034e27e2083c5a7020e070c310872904ee01fc5b3819d180109de0c985a709d6046c0e181070e5218bc316858b02ba09dc339868d0d16003c2bc83f700ca079409f83cb0ff242b43698795225a219c20e879b107e2c2467a84a912362d1c40342778e5217f40c984eb0e5218bc316858b02ba18843f9871f16ba07941ef82771e2a21346ce42778fca1d243f287f91d2a0bfc48d41bd9f8a188c0b2c1af12e9041e08d81030c46016a057c11b0c4a040a04ec4df188a2bec33b8be480e718a431381ad0e461cc425e405389be0b0c762405184ee041c36882ef00a600b44cd809d132e01f436e88af0e9622ac66288a50fca2a9457b80af0dee17dc78e88d9032601cc0de8bf7234e16bc3538413099a120c14283ef07e22ebc1e583630722263c3f38d1d070e0e240ad816500de01445048f97093a155c4c942858906069c2bd87690a661fec48e41bd80e6041c029802d133602744cb807d0dba22bc3a588ab148a331445287e5015e1bdc78e88d9032618dc31c81bd035a1cc43ae87e9034e06b436887690f7e415c35283b10af60d920dec053005a266c04e89970c7218dc310810705de01f436e88af0e96229455280af0dee23641f783f107960d8c1c8898f0fce34740b287131f2e29bc4c94073820e014c016899b013a265c03e86dd115629144528af71e3a23640c982d905aa06f431b86990d3a05ac1ec8b09050a1d943d082fd06b60fd4039428580fa1b74456874d12b6064a0dec2db05aa0b6403e86dd115a1d345fb81bd03da1e7447f87608373) (ReplayFast.packedGroup 6 0x1440c9809d0a4a03fc36e8d77114a2bdc58784f7029a00bc06c40ff8a4a1c347168b43031229bc2ac85570e1209b400a80ff058a0924438414d8dba229457b8b0f115a1d344558a45169a331457c8d7701b2229c07ec15909be08ac129867d0151036636e88af0e96229457c8af713ba0bc463e87f71b46225c6d284f301ba078c1d287af028a18b42f0409d9eee005c36e88a515ee2c3c456874d1156291457c8051032602742fb80d91372229c2c48a5902e2027e2b48567013d036636e88a515ee2c3c0c980d90dba229457c8af7114e22b43a688ab148a16241298a5902b2069c73440d98dba22b43a68af3114628344558a45114a2be457b816512ea0bc47b080b722aa1624755857f0ad2074c0a6409d9eee005c36e88a515ee2c3c028819309ee02744dc802f936e00bc06c409d802e01447bb86dd114a2be40c98af7161e0bc478080fd115e1d2c456874d11562d346628af10842105c0c2809d0aca15a42b3822b0ce619d439283cb145619f451141858dba22b43a68af31156291445289dd12ea067c44b8c2d09e615a41ad8181146504ee4da89d709be04ea04ed1f70c4602720bcc6df114a2be457b88a7115a1d344518a0d05e23d840b8c57f0afa250c26e81a682d70bc4028409f8dbe22ac52288a505e21fac4f984f30432027a0acc63717b105462978c3a829b15942b485210876176c3e6803e821b1684235861681ff399c7ca861c813314341ce84310b863e2200bc0171db6155c8008098816f134c2b385828133005c1db8ff9016e0e4476d855702a2026404684790dc622b43a683cd145d026623e8fcf0dc622b45798115115e1d2c4558a4507d60fb40d7816b1bea094c4b5408d879a26aa045c589010f0be41e680fe80330d6c1a44017803229bc2ab872d0116196c0c78099003202dc3968ff90dc622b457981150e9a228c50688ab169a33142ac81b50092022c537865b04a20c34149808d010e1b541778aa7002e01740868089044a05341e1816f19120cf414886190ce608ac7c2414d91462834147861902e203e41a58479029a31244d0414d915a1d344518a0d189232944d5410d8daa2d9427f8fef04ce350a04cc0b700321cb47fc86e3115a1d344518a0d11562914024808b14de196c12885070106168408686d7032211d4192843b0816185c02e8673057602647c284df161204ea045c0190e5a155c53780b71ff2022c07682711ff614942098f95086a101436b851b0606159436e88a5114622b457b8a0d0e9a08f46218c888117022c00c8ff90e5a29bc14980b7061e023404382ef154e0fcc6bb86e3115a2bcc08a88a3141a03f40bc815912d225c40a6897482b31b8c456874d15e6228c5068c2d035e328c2b4856702b105e64da89a1137205364f4814d1891056626f844d13560f348778119008e0d6a091c0f90a39022e00c8507016e1cb47fc86e3115a1d344518a0d115629140248a6f021a11d421d805d01163224631824a821b3fe4396855914de0a4c181824103f20814041818700ba0894126828f142a33b407ac3dd02a5021e19d81f7010d0236396855714de0904046409f86b628ca043c087067502361819023010f07f41164019803240040c9919301de388c0e681230a26168420286d7013e3f6404481b302b205e200cc7131ff223140c980b701ea400400c8413037a066a00cc62120021b8c4528af7010e228c50688ab198a064c18785131aee017413785650ad2159c00c816f1f0a32245e1839b09be0a7c33981410d4e061c39282ad05de0f2c4f98765021a244a00cc049011a1b5c553832b003102360248185011a02245e88cdb0a4109be3718d77114a2bdc04388ad0e9a09bc4da89d71bea2ca2137c6e3115e1d2c456874d114622945fb8a0d02be26ac1e682f9016903d64628ff918561c4c18190010dae012407a805d0a2609bc0c2816f030e2f0c14f4185830a0cc40f98a1c84df064c046808920ce09bc0a985a4830b06145ba824c839f111c11741cd8e26464c79180ef0a25054676d83b70cce10c40a88aff0a2502de139830d118a02dc8008a6f0aae1c140c7cffb0a4a399c21a8405217a043a05bcff904e60c3446280b714de1c2438280790206063c0f283cd035e02c40248ca510ae1d2c7d583ef02d20b3c0fe82a300ba073c126418f860601c40fc826d196213fc00784c10c3502de7fc8273118a048c0f283cd00f206bc08180b1016e04fc8c9871301de1884289841301ea3c8c20286d7039a1594290809f813e063c5b241cd820602c426f85830512213c3eb88110ec60d22091c3b70606289c8c98659039a03bc0b7902303e6048a139cff90072046c1468a6f04e603b41388103052b05a416d80b123e22f8a146d00104e50a2608180b109be34445f242739ff2083a138c3bd1695094e2c4867b152108fe2e881db17fd036e02380da846b0c84114c5690ed104f61e9813c844322bc3a58a2b044103f66bb81930dc6229445588a3115a22bc57b8a45141a2bcc3a5823d022a08d44ee89d712ea422c812862d033e18bc776823f0bc21d743b087c507aa2eb407e834f04520b7211fc6e311562914776819f115a1d3457988a3114a06ac0c085690bbe2a6c3b2821b0bf2244c2018508847b26d401788c6846b1b8c4558b4d115a2bcc08a874d198a08ac33a824a841f040c08d803900f2))) (q (ReplayFast.packedGroup 6 0x1b5c3298e231c9a299c071806f0076388485440658b36194c41e842f01d2092403184e7020a47cc711846b1f0d00a600f80b1002a024c0818193002e01f401c811b005207941c985910cea2f9444487e110e600741bb8c150cd6029422f845b04b6096412e81ad026a032c0b3405f879a0e4c05887f500f100a60c9801f023600e405880150126040c00b807d02ba0d8433a820f17ca222c444852510e602643358a6f04f601ec178821b055e036444b401f803e005c02880150052166c02f86dd114a228c4578a0d0e96217c03283931c12014457c8b9d151a064c27b83cd01fd01962cd86dd114a2be454688ad0e9a22ac5a68cc50ca6064c4d0822b0ce602fc2b28c6080bf00a4016801f002e01440c984f711ea26ac17983930dbe229445188af15f228343a5831b0632023407f4029803e005c028819309ee00a436e88a5115622b457c8cc5169a1d34546805f00ca26dc2c883cd01f901961c982f31c121b7445287e1003a2be454688ad0e9a22ac5a68cc5045619d43df8ca51a9a1dcc741405f934226a433a822a8053005c00f80510326005427b805f00521ca44ff8ca91e5229bc2ab829d053213940bd86c7088a1a342e2800f010a019202fc017003e01440c9801509ee1974014c9ab05e600a202cc3cd07261b7c04e88a5115a0a0411084f309e21f843a684cf01e21a1a014c8f5135627744dc808d0726027436f88a5115a08843f0874d02a2365a00fc015002e044c00b801501f63ddc0288029137226dc36f82b3115622b46628a4515e61d3402c86c30482318c21d88e10326007c0b8815f054a1494087805e803f318c21d88e10aca15a428d85210a4a03e44b581af1772045c2c284dd120e084c00f4029802a005c02880fb0dbe01644558cc5114622b43a68a0d169a064c0148b1f0456318433986750aca1c9412583cb0a4a048c5d5402994de09ec5f987090482014436f88af0e9622b43a68af3114628344558a45114a3ddc0c988f513ba00a4217850506161b5c80c91b112ea02dc61640298dbe22ac5228f7713ba067c47a88ad0e9a00a46cb857f1dda069a014cf7713ba01440c988f50dbe22bc3a588ad0e9a2bcc4518a0d1156291445282f1016e25d42928029165503ee7bb83610232188447089b9136e1b7c1598591045e229445584dd10e6331452286c301f6287a08ccbf30e0e19a43828621230204bc2898d991c4e2fd417780511d221b7c45288ad15e622bc3a5874d114628344558a450cf236647bb89dd02ca04642bf412f885e16fc41e41199eee23d402881931b3202dc4ba41139eee0144089810500c6292a089c59b0ca61c4c1c88f870862144c062823e820b166c329819314de155c13682b11b8a1464217829a81f7188456b860102b60abc3d885e0818f031c07d8112816f15a42c881af016e2be41788f610fd6225c3b084f306b6328c2ef84d90896046406885e10746119202cc7131f0e10c41788058814b057401c811b0cea04c200ec1372261005600e801700a200540f2839300b6064c27b83cd025e040c0528831020a1f543f78c49180603e403c8b550a4a43a2082c1e5079a16241c982f302ba2bdc57c87e10ff2443c18c81b703c60412097c0170e522d9c0ce8a671802335c5af40a5823600e41e6805b0b120e4c179815d020605cc02e8675043602943f78867111230dc1f58a2b0e0637043ad40a58fc221cc3fc8377014904961e78e7e820b04d409c83cd072613c4297891b032a13747188e5b173d007600a801700a2064c27b801d134e0bcc1c986dd1c12229445188af141a1d2c4d38af9173a0bcc4768bbf01ff03f4047804704f903f61c982f315f21f843f587f9173a0c6c61d836909e614bc09a81bb185a1cec3bb918881bb162407e40bb97ca0df2052c80d1a95007600a8017165a01440c984f7017617dc01686dd114a22ac45188ad15ee2be43f08a45141a1d345878f010b121fe427984f1003a02947b089a109be056412980a881b3244c3da40bb802a005c596805111be1b744528af9151a2be40c984f109e613dc457874b01760e4c5ce831b03c61cec3bb8ba1019306b423740bb915e1d2c4518a0d115629146628af91e0221cc3f28af7032613c427b89a91ec202ec5de86230cea0ddc0978cf5024902ee0c984f113561ca45b38391157e07a406e40a587262e7470481e312261ebc3da877104c214bc6168e82813b0e4c36f88a5114622b4140822115f21f841b38da3141a1d34267831b17560294343402f89e213cc7e588ef1e3e188c0f191c112261ebc3b287fd0ad206e4064401d914a2be454688af0e9626ac0468f051456300c0ca4015803a1c34716802f0a4a2d0c00a809d163610142bb91b10a390276292805f0a3612d44f8405d94b2291c7b040158a4a1c345a18e2d1b3221c448f8a6f0e1209241628014805f3ddc00e805d005e38b408180b1002e01440248079020a02741638860813b016c04e8621194a213c3d480d902d2085416d80ba81b30aec707820b046e089488082c9084502762c48c590b621ad40b4401d805e02c47bb810300b605741b0801700a2064c01c811b03aa19d45f2801d1116222466281eb03c60bc43b787d710e6244c7b086010f6a097a017c02f1eee1b744528af7161e22b43a688ab169a33140c989b513ae08ac0a080ff027500be00b8f7706c2) (q (ReplayFast.packedGroup 6 0x46c2c88675052a064c18183b7002a002403f801909d608044148d17018a03cc27e8a1516e620ba00cc193002a002403f805b09d6006409f912d0161006601b802d0012040c02d8193002a01fc0ae801902d202c42c484eb182e1ab43288fa0803300dc01680090206016c0c9801500fe006403c8543016100de004805b0326005403f84eb00721ab405840318ace08a200cc351032600541db8303003201c48c8905b066a188427f8c29054e07cc08680e0803300241a8805b0326005403f84eb076e0c0c82d8335018a076c27e8aad14e1005e4c08cd1065a32e2004c01703260024016859b003213ac6588247196a104c00f800a8033005400b8009005a166c0c988e5138a1b7445588a3115a33145a68a0d0e9a32c44d183cd13d231e4100800b0cc226c4209844f0bb208aa004c6db0032064c00484eb002e229445588a3115a2a946628b4d148a28343a684fb09fa104c062803700621ca465489ff0cba3ca40ff83bf1db6018413486d70b7a1674222833902de46c406181550a4100c62758aa509fa13ec53f803113ba26a417088ff128627a417c804707f20d6a018c4eb154a13ec53f88ff112e0be417e89ab0cea250c631822b00dd00660c9800909d6005c1db83030dce32a451f80c51a2e0c140ab81db0402070c051810b0dae04cc2c386df115a1d344518a0d11561eac2758a3f0042229447f80190fca0d9c29a85390ff2159c22f8031102e1d943be813d043a258a01bc30515b2090a00cc9dd1df6261a004c017032600544e186df114a22ac45188ad198a29145068af30e9a006444b8da31ec213cc00d87290cba052400489a303fe43d200dc9c311ca27141968943143e1b0c1ad856902e1006600a82ef05f2268c1db8149138a414450f8981068608044148d17029e25b200bc017005a064c00a801b006e23b44eb89c1177e269c36d84eb05f2229445188ad15721fe45528a0d0e9a011c27d88ff1286006201bc01b002e005401d819309d600b436d88a5115a1d3447f85f700a6250c2c4803680a728144d5403789d62a9427d841d09fa29fc01487e50ff20be407f879110361f6c01b40458a7a1d9201dc02d061e064c47289c50116268a00dc017005a0c3c0c98015076e0c0c03884ff003623b44eb89c10db613ac45288ab114622b44578ab9154a2914506874d0e9613ec47f89430fe6039c39283cb008e006401d83f504323294022817480331b3c1fd80188077011c54d85df008a0d6c0d7888108321d6c1f7401b8036005c0c984eb076e0c0c03884ff0fe6039c4318725001e0f2c36d8cb5114a22ac45188ad004a10745528a45141a1d3427e88ff0606127c3f980e7008e16241ad85df15020d3a00dc015002e00b44e286db115a1d340c98943115e1d2c4518a0d1156291466288a515ee23941db830300e213fc18787f301ce1c941e58a59025205c440085690ec21e7400d863708d202a434e8162803716ec0cc40178326005400b87290076006c4d380531381006e00b87290076064c00a801b138626a4029c6db09d6025a00dc30f0036064c34a80530db622940c984eb01f9014e2758cb70b16237436f88a5115a044c51f403b9f4a0edc181809d15ea423c0b681c28037064c2c58729061e005447286df114a22bc57b87e10e9605244d183cd05f204143fc80cb00361884316870f0e9e0e44078891280371b7c452858b115e1d2c4518a0d016a2fda00bc193002a005c4eb89c113aa1b6c27588a51156228c4568aa50fca0d9c6628a0d0e9a13ec00d8081134d006e0c9894311fe13ac51f80c513aa23b41db83031a2e070c09985391d2a116c22f856510c604b467683cb008e095c26f805300e6161200bc01503260c3c08b86db115a1d344518a0d115633144528aa5002e13ac53f808706c223c44a1801b05c223fc17c803b0b523cd43b4401b89d632d420e89430c463d2418087390035021e00a8193061e045c36d88a5154a005c53f802909d622b43a688a3141a22ac66287e5010e26a455c88ff076e0c0c0628cb51286345c20e81c3026614e4231881d10361d0407f85a91e69021e00a8193061e045c36d88a5154a005c53f84eb115a1d344558cc515ee228c7e58623177a23bc29e801ba38223fc3b24017802a064c18781170db622b43a688ab148a23944e1858b1f9623bc0ed8017010e268a00bc015003623941818017144e423c542847d00a626c200bc01513862b0c00b90d0822f23d44e289dd0dbe13ac2c58ab9114a22b465b8113954a0d9c08887f90e9a00a427d80ff083a209439d88fb0eee463a087c76907ea205a01fc4b3007d04160d6839707d903fe3688def006103662758aa501b103f62c590c481c722bc3a588a515ee038a07dc7e70eba3fca071c62f175e29c206cc7e509fa1f6c74a40cb8c5e019c2d840b7a33a4452050c24511b102761db870e81330bcc1c98e8f1739024e2759114811b13ac050408588be0772037c3f5043101961f78fbf07d9017e3b487610e6211a42f24017876e0c0c68b833506a2005a01dc4eb0dba22bc3a588a5154a00a4308887f07da058451f402989d6358a00fc20100c5005e8bd80f31a35005600a80290b361b5c00b801f0126040c03281e50ca601f4418805f0a4a01bc2ab8251007646c4874406f803e005c03e80150126040c014806503ca017c29288310b36) (ReplayFast.packedGroup 6 0x540008ca913fe05dc0084001800e040c0c9801500fe13ac004805105e2003c00081e507260f3455480051b9e1f543f7884d189230dc09289430eca1dfc7274001801e00240288193002a001c03f84eb05e2040c0008aa901aa033c00287d5109a064c4a188ff001201441788f610eca1dfc011810104363f4a002c193002a001c03f84eb003200240288aa515f213ec02b8c4a8003003c0038103003a1f543f7884d1112001c0c9801500fe250c47f800900a20e8c27582f100a605740058001000a006c26e835b0b0a0f8c7a0400b800e064c00a807f128623fc00c800900a2194c06983a3072213ac178805302ba169c0118df910722af444e81db005e002c23e84dd054e16140b683e710561a9403080a28047001c0c9894311fe0064004805105e21abc7b083f303b9007600c800900a2001c00783a306c217dc0c9801500fe13ac1788053020605742d386f7154a37e427d84fd062e02c420f84150e621d745db874f04d61ee42ca821b038e098c03b87bf17ca21940c5400f801201440c98015000e01fc27582f100a6040c0ae811b001e07941c983cd1552373c067801d0faa1fbc4268c37024a250c3b2877f0202435200ec39309d62a943f087e5003a0da412c825d04b6114c2b3890a801f001c00480510326005403f810300320d84007401b80020bc439881e70efa04f43b481af0202085c1a3400f8236169c2c882f109d6046c0078aa9019e00e40ae876f0f2a1b4c00d88750fe2213c55e88ff1286312c047827f03c20f4c0428602801f13ac178805302ba0e8c00d85970b3200ac3c287d50fde213447f89430046003c6fc882f10721eec55e889d005e137422d85850a720f8c056834a805f1cc43ae813d0ed21e8c1a4821103dd00ae2758aa50fca37e427e873903821e445d9401b89d60bc4029815d0f2a1e5c3698e81107e213c55887dd11fe250c6fc84fd005e1e3c398845b1765001e0038019195227fc0bb800903260054008c2a70292299a007c817005d001e00480510dbe22945528193003613ac27d8ab9019e22b43a688ff15f202dc02f8a8b1156331400c85a7000e0024028805f0dbe229457c8019154a064c00d84eb09f6104c2d38a8b0056002c0ed831907460e445ce86530b3617dc55c80cf115a1d3447f80b7114628344558a4513563d840cb801119ea242c24f84cf001e09ac03883f30615004601f80110afe15f425381a680571b7c4528aa509d613ec55c80cf115a1d3447f8af9016e228c50688ab198a00ac003c943000e1fe2015c02b13b9006e00a89c50012014436f88a515f2017c54588af0e9622b43a688a3141a22ac5228b4d198a00640c98f610036270c329859b00763824140820700860f340cb89a28087064c10385c507961c94339804280c319cc4f84043845626c201dc0150326002402886df114a22ac66288ad0e9a017c57c8a8b114628347b089c5169a0e941d1894302e215a4483803b0eca16143a981af07ce0f8c15a890d14220d2424380430bb211444d8401b8bee225c6d184f30035017e004816a80bb15a40a3857e805f1df43b48101041100ae17888ff154a3b5453f84eb1b460d9c40b87390efa1e4408090d51d4200a601880d8804706bc06391d10e72205c3b2803109ae160a00cc02f00b6005403f800900a2064c0118695005a00ac08d80290faa213427586ad0b1205741788f610ede1b4c02990ad10ea2af421283770032029c0544029805e008c016811b001201440c9801505e208ea011c02f00b6064c00a800900a2040c03f84eb02ba0bc402e80530046213447f89430ec201842f0805f155a00a2030d10f153e0062011c07f09d60bc4029805d0b12057457b8aa504760a0c349910f1bf213ec1c9846904ca008c3d8821b04c6071a029c0d7074a2aa2003c5930b2a205c00387bf1006394c49e8428806f1b7c4528aa501262bdc01b8eb113e60bdc1328314805f002400a8053005d00ee48388ad0e9a22ac662873100621efc2c0803b0d49014e016805103261b7c05088a5114622b4506874d00a613ac030855313ae23fc4a18f611bae1d943f585ad0ff1018604680538dbe22b43a688ab148a2d3466288a515f22bdc4e08d0b138a006406e809f02f100ee1f283e7044100de36786df114a2be455280291e023ac42c6826b03ae0c72017c1930012014401784eb0dbe22946bb87f9006e0524596403781420bc436f88ad0e9a228c50688a5154a13ac01b89d513ae2ae476a88ff1b460d9c4a18dd70e72205c3b2877d1c9e082201bc6df114a13ac3fc8af9154a163c2c680291e0209ac55c402f801201440c9801511ca270c4e0803705e21b7c02c88ab115a268c662874d029200bc4e24037938627042c58094803307ac1d18c4a8013064c00a800900fe0064275803703ca04fc1e6803b005a040c0298169146a085416d87d50fb22a943d584fb0462015e20980f680a7002401d802d0206006401b859b0ca607941e68193027e005403f84eb0402002c05890690826137c30e861709f60954339882f106a2a943ef8cc5109a0da43e98e3c807700240c9803703ca04fc00a807f0032169c275803902361644224823b186642b43b78169109a20bc209887511fe13f401d81030cea02940608c150c02015c066845f04ba095a01dc65d03fd00de00c8303166600240a481030072)))) (q (q (ReplayFast.packedGroup 6 0x29c2ba8056803b001c01e8095006e089c01680430d2a006c36f88ab115e45540718a450e96003402980a71dda041400e403d800a001c01680430b22064c1a8803d0402179c5978223035227dc2e7802f05de104c678403d800a003c003802d00861644029819300361b7445288a3115e2a94506874b004602948008ffb007a104c1779025014e02d202cce99005d01464b28bd312f9001e003802d0dba22b45798115008f064c66586dd115a1d344558a45114a2b3c4d489a10df23bb436086330dfa067c05e8234806b2e4c4d14007800a042c02a81930096001a013cddf0009001e01686950326009c37088ad0e9a228c50688ab148a22945678aa5000e29fc027400791ca270c4d882f91cde001a013c8dd009e268a00ad069006a10ca007c30f000b00140c98051002a00fc0ae81bf02060bc4023800f00fe169c59d82b9117622f4460919b1626164c2ca87d7198a1d2c06787af102e1e7402c859500f607bc13e8069004d01ee5f08f9f00d319ec09e40598c7618f4135404780a200541788005020600fc0df815d0326011c1b08059015e046c0518a010b2219d445d8795198621a403d84f305b233d4157811d0f69011e27b8051002a0bc40028103007e06fc0f2876d079a02c43ea87ef07da43540a387f51456466c06d8ca11c9d005600280c30056014436f88ab148a0bc40c988a50fd621cc029804707260e8c1d2800d00b20284021801519ea13cc0e087af04ee0212023c0c300a20bc400286df114628347b088ab148a014c70482810046011c050808f002a33d40558410808f030c02882f10dbe228c5068f61032622943f587e115f2014c2fb8059001a029c02b8099008e086c21b4059800a006601d80c0802b22ac5228051000a0284047808d0bae442a009c02b00a619cc0508d190b3605fc4838c85017d001e776819f003100160288007005a0bc401c800500f200fc0df815d0df224640d788bf118203445898eff0e9a1d2c1f88baf01620aac651857f09b22a8a002c02d000e046c2c8803f037e00e402882f10326001415c891900fe03142928e4d0a2210c421780a900d227bc0b680b70025001e028802d0326001c0618053008600dc2c886df221622ac36884f309e22914011819f0dbe22b43a68af3114628344558a4500ba06041ad85de800f01440168193000e030c021801105e2164410a86e1221622ac45184eb148a2834017807d2135001e028802d0326001406180430b22001c48a802e800f0bc4016804300a6179c0c984f70a4a001c218842f002a016403480eb13de0034726830b02da02b2061cb8f00a102de18580ada3022fd2009c03f0e0222d43ef88bd10ea07940ae859106ee08e400984f309e20f5c40b825d06de14c4302407d869a10ec07c8b5480eb04e452f403194d61be200cc6f900ba131a00ac5e7162a09d414281f0800f149403a891f23fd0016002805b032600fc056810311c622fc3a688bd198a22ec39988b50c6a01f40ae800f09ee00540df8ebb03c602dc08d82f1003234cc8e0891909e613c43d788170ee21ff401880c90b02137400340b78076040c2fb8193007e238c45a87df117a331445d88690c6a05742c48c6f0e0602dc0f280c191ee1fcc16284b500ed02de1798ac7122620344fa40ad800a00fc02d800f005a075455988bb11821d2c399802d007201f462c8193007e0bc456384f109e61a540ae84f7002a29c40f189130f5e1f043b881bf123203245ea400180020742025c001009502a600082a8814f000488340a580020ca2051c001041902860008932813f00040fa409d8002072a04dc0011d6d025e0008734812b00041834093800217ba047c001224d023600090ce810f00040a5408580020b8a040c001076501de00081c880e700046de4071800240e2037c001207d018600081b080bf00040be40578002216a029c00111f9010e00089e0807f0004072403b8002037a01bc00112f100be00089c8805700044f24023800226f200dc00113b50046000898c801b00044d7400580022fa400080510326003436e88a5115622b457b8cc5169a29143a68b0f000a279488780dd1379001600686dd114a2bdc587809b0bee01440c986dd114a2b3c1d7858915ee006c3b688a3141a22ac52280230e9e1d743dc80050da2244c0f1821b19ea0d240e382b704c50036000802d0d2a162402881930dba229445588af15ee2be4522874b161e026c4f0910b0fee1b4401583a5035a003418c83f103d2078c00882dc805700040c986dd0b1200b488586d1114a2bdc4f087f7115e1d2c4558a4510e61f9457c88a30d2a00ac0a2862d0e9e244c0f1821b19ea17ec3af402b87262e7400681e30016244c1bb862d0e9d008e31f8b6c800b001431a840c803b093c032401b8c821bec14385b08023244c3e0400f801e004402d81030002039403f85890c6a01f451e86f911761ccc39b8ae7125a064c5e6807e8033075461a4015875a07ac75d40118002003c00889931382272480789c4802300045f4800f00a21b744528acf1676000436e88a515ee064c27589e5221e00da007c001001e039403e807f005a00e40ea86e90325003e0008ce70002014436f88a5159e064c01684eb1566052c6b7400b89e213cc40b880d038200c429b40098f5208ca003c4df084d00164cd82f11ab5000600c80090326) (q (ReplayFast.packedGroup 6 0x2914579874b002a010c0508591143e0074361821d12b202143038eb304ed000600c8005005e064c0078003000e011c0088b15000200f400d40118006006401b8005005e00b437088af0e9622b457988ab148a229455280430326016417d800f003a2e4c20980d1019a0042002c019000a000c37188ad0e9a026a002c019000e00540078003002e0044002816f042a01ec218865f019e000c01b800f000e02f4041809f03b602b200cc003000e00540118193001e011c37088a5115622b44578aa5159e2914579874b022a2e3406480c501e62f34030896d13860b147768373003a127c3b08030800b001c007800302de00640c980470192023402b8033004a001407a80b8804b064c0238387071209e405c808902a5008e0018007001e011c36b80b3171a032200ec003000e011c0d183d50c560fb41c8801b818a032200cc06d006a01da00bc0290bce01345608b1500ae0242007c019003a00bc36d88af0e9622ac5228cc511462294007802b032613ac00d8053002a010c0378da7002d008627588b6803b005400c801b001e064c01586dd1156291466288a510e61f9457b84f700a6010c03780a100e21b0c50f91c11f9a02ea007c019005a021c021801b0006001c04a86db001e038c455801102de291410a8b59146619cc33f843b148200742b28521021241ec04c401d915a1d340018019006e006c8aa8053000e0d840d5873100fa04f4790400f8032001c01681930086000c01b86dd1156291477688af0e9622b43a68af3044e1a5400d805306c202548aa80e3001e06ac2b285690ace1d843de882100ca23ec1e581810e4a19cc040401982560056003800d805a0062001c007001a064c0258003002a008400a80030dba22ac5228193005e13ac012800d0056001c02380270052007404b802300d20314021808f039e2d3a012c0030c42007400a800d000e00860238b3300bd00760068003000e011c0138029016e02d405f85d1012e00bc2099069085a125c06280a9169e087c2758106801b000c00a86dd001a00744558cc500e619cc00a800700761fca00ec003001a004400a86dd115e1d2c4558a45003600ac31b8639003a0f2c2c4809d16b10076001801500560b6c029800706c235fc0b1807c802f2bdc2c4870314e2231c6198111083a0bec39e88170f4604f40338050801b000c0c98007008e004c01784eb012632d2001c0150076042c0038003003a064c06087f3002e19cc55c86df16da008445288a3115a003417a8acf0e9a18944a18f9b1f6223fc4c38a2107a6288a00ec01d000e011c5c680c28007007400a8007016e01540258e4d1656018c00180c716da1884052401d802a00ec0038b6d018201ba00ac015000e011c012801d002200b40218193019600bc27586df114a22ac4568aa506ce29143a68b9311fe034602980590b223bb410a8b5905fa177c33f810e801f003c07d400583860012067c243000901360268004819b07fc00240cb82860012064c1570009012e0258004818f060c00240c39052001205fc223000902f63738004816f2cbc00240b5a3b20012059c859000902b6189800481571f44002408381060012054c0e10009029e5538004814b16dc00240a39962001204cc4a30009025e4fb80048123408c002408d830e0012045cffb000901f600787e680f7367c00240779e760012034ceb500090186574800480af03bc002405581da0012028c00f03d9013e19b800480930ce400240478606001201ec3b5000900d61018004806707ec002402984020012013c351000900560028193000e00941818143005a007434a810b16da1b7456a88ab115a0a2c522874d002a23944c08cd113860eac360873104262d6433f8234804b015401680870086006c0c98053000e0d8436e88a5115622b457b8aa5148a1d347768025005e13ac0888cb513e60d9c47f841d01fe205c3c88028804b001400380ed1c9a2cac209849707422a3a00fc0050606166c04881d90871007600283510402088c013401589d632d4012804e802702cc002400d8c7618c44ee4007800e064c00a801d00a6003401580370dc6229445688af154a1d343a58095002600bc27588ff1102250c2c286c912a1004e00e8015000e003401b809500561b8c457874b115a1d344518a0d11562d3466280530326007c05382f9023e0fb40828395002608ac011401f801e0074003800d0056014c0c9808b003500760028007032600f400f86df114a2a9456786f910d618842cd803304020072019c03d000e005436f88a5159e21ac2cd86f90c42228c50688ab148a00ec02880330ce612d484083cb00ed007e002803d000e1b745b688a50c422b3c435859b0dae2a9c074801f02f500560038193002a014c015803b006a008c37188ab115a33145a6874d045619cc050817f0b3600ca01ac015000e00ac029819300361b7445288ab115a2bdc6628b4d148a1d3401180971922037200ac0050216001c0c98035007a018c36e88a51156228c5678b4d141a015c58886f9009218847c28b1f008e166c0938cbb0b96122c00a4057800a012c0c9404991ea013c4e2403d800e23cc36e4035800a001c0c983510dba22945528acf0d6e080459782230df2188400ec5d108262b7c01a4007803a001c030401d800a001c01e8095003a08042f380490dc6228c4578a0d0e96) (ReplayFast.packedGroup 4 0x40018193005a046c01c8009000e1be445d873700fe002c0148b93179a104c06280cd0cbe0242004c0010006002c0c9802d0072012c03c800f03ca011c00b80a302d205bc05982150092013c0ed839101621c0402080091175003e28a8002801700040018005005a00e402d800b00fe0b5c0c984eb02361be445e887506ee22ec4348733116a1a54007856916e23bb40228d34801f000c00285910d620bf417d84eb0df222f443a8377117e1d3445a87bb117621a440f81a108be205c403892508821a0410e85e28017000c0008193005a046c01c8007008e1be445e887506ee22ec434873300b6003c0b48b71042a3bb469a81db03be426c209808d07ea022c1c88079001606bc2798eff07aa0772007c001000600140c9802d023600e400380470df222f443a8377117e1d3445d88690fae1ccc02d801300f2002c36884f309e202c4651805d1a6a0d6c223909a8017000c0008079035e064c37c88bd10ea0ddc45f874d117621a4399805b0b221e5417d82fd016215fc7768d350ad2105c0ee40078002000c00286f9117a21d41bb88b50f761f7c2c881e5027e08e41cc83cd1fea0da409a825904ba096c005400580020572001c03f0003064c0078003000e0d8400c8053006e0014017800100561b8401088a5115622b44578873198a))) (q (q (ReplayFast.packedGroup 3 0x2440ed82311fd62f8a007c0010026004405b80790002003c00681e48027000400180070022004c00f818c80270044310859b005205ec05386d680230004009811b0002000c00586750326016c2c486351f320042009c00d0002000c00580050326016c31a81e5027e2e641cc83cd1fea048445d88bd116a31bc3998869198a1f7c538870306d206ec4064011800a000c00581a5216e217451e84d709ba3abc1fa88048017001c00081028013000c1cc83d1026e0daa003c0030002064c016811b0b2200e4004807f0df222ec45f88690e9a1ac417d82fd000e05a400580050b222e9477688ff0821002e00080b0800f) (ReplayFast.packedGroup 2 0x166c00b816900c60b6c10a81930b9a172c0ed841304621e9c5528b92802f001c0018001002202bc2cd8621001e00a42e890690c3a095405180158002000c0f2813f07320f34628400f8016000c000800f0027046c7cc80b0801f000c003800100160044009800f02d2063416d82150162018c055806b00ae)) (q (ReplayFast.packedGroup 1 0x140588007001e01fc37c88bd198a2a1c26a88b50fbe13ac0f2813f002a08e47fa8009038a164c03a4007800e002c0018001001e01fc0088621015e) (ReplayFast.packedGroup 0 0x280010006004c00540058326003400580010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2466228 : (runProg 6 (evenMask 217) (s2466228,get4 s2466228 0) p2466228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h43 h44 h46 h48 h51 h52 h58 h59 h61 h64 h91 h100 h105 h107 h115 h122 h125 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u107 Z3037 107) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2466228 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z886,(R u1 Z1659 1),(R Z2722 u61 61)⟩,⟨⟨(R u71 Z303 71),Z3823,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),(R u6 Z1915 6),(R u51 Z2819 51)⟩,⟨⟨(R Z496 u43 43),Z3940,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u57 Z1235 57),(R (R Z2142 u46 46) u58 58),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1466,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3427⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3689,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z948 u91 91) u115 115),Z1705,Z2753⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3854,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1103 70),(R u7 Z1962 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z563,Z3965,Z563,Z563⟩,Z1296,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨Z739,(R Z4078 u100 100),Z739,Z739⟩,Z1491,(R u121 Z2531 121),Z3491⟩⟩,⟨⟨⟨Z161,Z3739,Z161,Z161⟩,Z990,(R Z1768 u43 43),Z2771⟩,⟨⟨(R u65 Z411 65),Z3879,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u71 Z1148 71),(R u71 Z1999 71),Z2906⟩,⟨⟨Z610,Z3987,Z610,Z610⟩,(R u27 Z1334 27),Z2311,Z3328⟩,⟨⟨(R u1 Z804 1),Z4116,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1528 u96 96),Z2577,Z3547⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3782,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1027 u5 5),(R Z1874 u5 5),Z2792⟩,⟨⟨Z450,(R Z3915 u100 100),Z450,Z450⟩,Z1193,Z2034,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u6 Z644 6),Z4011,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1428,(R Z2379 u112 112),Z3378⟩,⟨⟨Z850,Z4160,Z850,Z850⟩,(R u32 Z1589 32),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,Z895,(R u65 Z1676 65),Z2727⟩,⟨⟨(R u71 Z311 71),Z3827,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R u70 Z1935 70),Z2836⟩,⟨⟨(R Z521 u91 91),Z3944,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1260 121),Z2158,Z3200⟩,⟨⟨(R u7 Z704 7),Z4044,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1477 u125 125),(R u57 (R u51 Z2490 51) 57),Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3699,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z952,Z1716,Z2757⟩,⟨⟨(R u1 Z376 1),Z3861,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1116 7),(R u7 Z1971 7),Z2886⟩,⟨⟨Z575,Z3971,Z575,Z575⟩,Z1301,Z2265,(R u127 Z3292 127)⟩,⟨⟨(R u32 Z751 32),Z4085,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),Z2547,Z3510⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3757,(R Z189 u100 100),(R Z189 u100 100)⟩,Z998,Z1803,Z2778⟩,⟨⟨Z425,Z3898,Z425,Z425⟩,(R u71 Z1155 71),(R u71 Z2004 71),Z2910⟩,⟨⟨Z618,Z3993,Z618,Z618⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R (R Z2327 u105 105) u125 125),Z3337⟩,⟨⟨(R u65 Z824 65),Z4121,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1533 u96 96),Z2586,Z3564⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3787,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1035,Z1883,Z2797⟩,⟨⟨Z459,Z3921,Z459,Z459⟩,(R Z1213 u96 96),(R (R Z2063 u100 100) u112 112),Z3097⟩,⟨⟨(R u70 Z664 70),Z4018,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1450 u61 61),(R u48 Z2386 48),Z3385⟩,⟨Z860,(R u32 (R Z1608 u28 28) 32),Z2688,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3654,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u27 Z903 27),(R Z1687 u105 105),Z2739⟩,⟨⟨Z315,Z3831,Z315,Z315⟩,(R u70 Z1089 70),(R u70 Z1944 70),(R u127 Z2847 127)⟩,⟨⟨Z532,Z3948,Z532,Z532⟩,Z1274,(R (R Z2167 u105 105) u122 122),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z721 71),(R Z4051 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1481,(R u57 (R u51 Z2499 51) 57),Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3708,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z973 u28 28) u52 52),Z1736,Z2761⟩,⟨⟨(R u1 Z385 1),Z3866,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1124 7),(R u7 Z1977 7),Z2890⟩,⟨⟨Z579,Z3975,Z579,Z579⟩,Z1309,Z2294,Z3317⟩,⟨⟨(R (R Z789 u96 96) u112 112),(R Z4102 u100 100),(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1506,(R (R Z2563 u52 52) u58 58),Z3517⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3761,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1002,(R Z1821 u44 44),Z2783⟩,⟨⟨Z433,Z3903,Z433,Z433⟩,(R u32 Z1168 32),Z2014,(R u57 Z2928 57)⟩,⟨⟨(R Z627 u69 69),Z4001,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1415,Z2362,Z3352⟩,⟨⟨(R u65 Z832 65),Z4137,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1537 32),(R Z2592 u122 122),Z3570⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3801,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1043,Z1890,Z2805⟩,⟨⟨Z468,Z3929,Z468,Z468⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2081 57),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z674 70),Z4025,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R u107 Z2421 107),Z3412⟩,⟨Z872,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R (R Z2696 u100 100) u115 115),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u51 Z911 51),Z1698,(R Z2748 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3837,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2863⟩,⟨⟨(R (R Z553 u28 28) u44 44),(R Z3956 u100 100),(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R (R Z1291 u28 28) u58 58),(R u107 Z2214 107),(R u127 Z3247 127)⟩,⟨⟨(R u71 Z729 71),Z4058,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1485 32),(R u57 Z2506 57),Z3477⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z979,(R Z1745 u100 100),Z2766⟩,⟨⟨(R u65 Z399 65),Z3875,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u71 Z1991 71),Z2897⟩,⟨⟨Z599,Z3981,Z599,Z599⟩,(R Z1319 u122 122),(R (R Z2301 u46 46) u61 61),Z3321⟩,⟨⟨(R u1 Z795 1),(R Z4109 u100 100),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2568,Z3524⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3775,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1013,Z1852,Z2787⟩,⟨⟨Z442,Z3907,Z442,Z442⟩,(R u32 Z1178 32),(R u48 Z2022 48),Z3052⟩,⟨⟨(R Z632 u69 69),Z4007,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1422 u91 91) u96 96),Z2374,Z3372⟩,⟨⟨Z840,Z4150,Z840,Z840⟩,(R u27 Z1546 27),(R u51 Z2613 51),Z3577⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3816,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1053 u69 69),(R Z1901 u69 69),Z2810⟩,⟨⟨Z474,Z3933,Z474,Z474⟩,(R u57 (R u27 Z1229 27) 57),Z2126,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨Z682,Z4030,Z682,Z682⟩,Z1459,(R u127 (R u107 Z2427 107) 127),Z3420⟩,⟨Z878,(R u1 Z1649 1),Z2703,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,Z889,Z1661,(R Z2724 u61 61)⟩,⟨⟨(R u71 Z308 71),Z3824,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1071 6),(R u6 Z1918 6),(R Z2830 u63 63)⟩,⟨⟨(R u107 Z504 107),Z3941,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u121 Z1249 121),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1468,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3432⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3690,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z949 u91 91) u115 115),Z1707,Z2754⟩,⟨⟨Z368,Z3858,Z368,Z368⟩,Z1105,(R u7 Z1965 7),(R Z2883 u64 64)⟩,⟨⟨Z568,Z3966,Z568,Z568⟩,Z1297,(R u107 Z2252 107),(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u32 Z745 32),Z4079,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),(R u121 Z2532 121),Z3495⟩⟩,⟨⟨⟨Z162,Z3752,Z162,Z162⟩,Z992,(R u107 Z1783 107),Z2775⟩,⟨⟨(R Z417 u105 105),Z3881,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u71 Z1150 71),(R u71 Z2000 71),Z2907⟩,⟨⟨Z612,Z3988,Z612,Z612⟩,(R u27 Z1336 27),Z2317,Z3331⟩,⟨⟨(R u1 Z808 1),Z4118,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1529 u96 96),Z2579,Z3548⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3783,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1028 u5 5),(R Z1875 u5 5),Z2793⟩,⟨⟨Z451,(R Z3916 u100 100),Z451,Z451⟩,Z1196,Z2040,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4012,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1429,(R Z2381 u112 112),Z3380⟩,⟨⟨Z854,Z4162,Z854,Z854⟩,(R u32 Z1590 32),(R (R u51 Z2620 51) u59 59),Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,Z896,(R u65 Z1679 65),Z2730⟩,⟨⟨(R u71 Z312 71),Z3828,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),(R u70 Z1938 70),(R u127 Z2840 127)⟩,⟨⟨Z527,Z3945,Z527,Z527⟩,(R u121 Z1261 121),Z2161,Z3204⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1478 u125 125),(R u57 Z2493 57),Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3701,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z954,Z1724,Z2758⟩,⟨⟨(R u1 Z377 1),Z3862,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1118 7),(R u7 Z1973 7),Z2887⟩,⟨⟨Z576,Z3972,Z576,Z576⟩,Z1303,(R (R Z2275 u100 100) u112 112),(R u127 Z3295 127)⟩,⟨⟨(R u48 Z752 48),Z4086,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1497 32),Z2551,Z3512⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3758,(R Z190 u100 100),(R Z190 u100 100)⟩,Z999,Z1806,Z2780⟩,⟨⟨Z427,Z3900,Z427,Z427⟩,(R u71 Z1156 71),Z2005,Z2911⟩,⟨⟨Z619,Z3994,Z619,Z619⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R (R Z2328 u105 105) u125 125),Z3339⟩,⟨⟨(R u65 Z826 65),Z4133,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1534,(R Z2588 u122 122),Z3566⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3789,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1037,Z1884,Z2802⟩,⟨⟨Z460,Z3922,Z460,Z460⟩,(R Z1214 u96 96),(R u57 Z2070 57),Z3098⟩,⟨⟨(R u70 Z667 70),(R Z4020 u100 100),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1451 u61 61),(R (R Z2408 u43 43) u63 63),Z3386⟩,⟨Z863,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2691,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3656,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u51 Z905 51),Z1693,Z2742⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3832,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1091 70),(R u70 Z1946 70),(R Z2855 u115 115)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3951,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,Z1275,(R (R Z2168 u105 105) u122 122),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4052,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1482 32),(R u57 (R u51 Z2502 51) 57),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3710,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z975 u28 28) u52 52),(R Z1741 u100 100),Z2762⟩,⟨⟨(R u1 Z386 1),Z3868,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2892⟩,⟨⟨Z580,Z3976,Z580,Z580⟩,Z1312,(R (R Z2297 u46 46) u61 61),Z3318⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4104 u100 100),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1512,(R (R Z2565 u52 52) u58 58),Z3519⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3762,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1003,(R (R Z1823 u44 44) u52 52),Z2784⟩,⟨⟨Z434,Z3904,Z434,Z434⟩,Z1170,(R u48 Z2016 48),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z628 u69 69),Z4002,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1416,Z2363,Z3353⟩,⟨⟨(R u65 Z834 65),Z4138,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 (R u27 Z1539 27) 32),(R Z2593 u122 122),Z3572⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3803,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1045,Z1892,Z2806⟩,⟨⟨Z469,Z3930,Z469,Z469⟩,(R u57 Z1223 57),(R u57 Z2083 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4027,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1455,(R u127 Z2422 127),Z3413⟩,⟨Z873,Z1640,(R (R Z2697 u100 100) u115 115),Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3665,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u51 (R u27 Z913 27) 51),Z1699,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3839,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z2869⟩,⟨⟨Z556,Z3957,Z556,Z556⟩,(R (R Z1292 u28 28) u58 58),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u127 Z3257 127)⟩,⟨⟨(R u71 Z730 71),Z4059,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,(R u121 Z2519 121),Z3479⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3733,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z986,Z1746,Z2767⟩,⟨⟨(R u65 Z402 65),Z3876,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1142 71),(R u71 Z1993 71),Z2900⟩,⟨⟨(R Z601 u5 5),Z3982,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1320 u122 122),(R Z2302 u61 61),Z3323⟩,⟨⟨(R u1 Z798 1),(R Z4110 u100 100),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2570,Z3528⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3776,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1019,Z1860,Z2788⟩,⟨⟨Z443,Z3908,Z443,Z443⟩,(R u32 Z1181 32),Z2023,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z633,Z4008,Z633,Z633⟩,(R (R Z1423 u91 91) u96 96),(R Z2376 u112 112),Z3373⟩,⟨⟨Z845,Z4151,Z845,Z845⟩,(R u127 Z1575 127),(R (R (R u51 Z2615 51) u52 52) u59 59),Z3578⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3817,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1057,(R Z1904 u69 69),(R u51 Z2812 51)⟩,⟨⟨(R u27 Z477 27),Z3934,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u57 (R u27 Z1231 27) 57),(R (R (R Z2138 u44 44) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1460,(R u48 Z2444 48),Z3422⟩,⟨Z880,(R u1 Z1650 1),Z2704,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,Z892,(R u65 Z1670 65),(R Z2725 u61 61)⟩,⟨⟨(R u71 Z309 71),Z3825,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),(R u6 Z1921 6),(R u127 Z2834 127)⟩,⟨⟨(R u107 Z507 107),Z3942,(R u107 Z507 107),(R u107 Z507 107)⟩,(R u121 Z1251 121),Z2154,Z3198⟩,⟨⟨(R u7 Z697 7),Z4041,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1471,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3433⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3691,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z950 u91 91) u115 115),Z1710,Z2755⟩,⟨⟨(R u1 Z370 1),Z3859,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1110,(R u7 Z1967 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z569,Z3969,Z569,Z569⟩,Z1298,(R u107 Z2253 107),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u48 Z746 48),Z4081,(R u48 Z746 48),(R u48 Z746 48)⟩,(R u32 Z1493 32),(R Z2537 u115 115),Z3508⟩⟩,⟨⟨⟨Z163,Z3754,Z163,Z163⟩,Z993,(R (R Z1795 u100 100) u115 115),Z2776⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,(R u71 Z1152 71),(R u71 Z2002 71),Z2908⟩,⟨⟨Z613,(R Z3991 u100 100),Z613,Z613⟩,(R u27 Z1339 27),(R (R Z2323 u105 105) u125 125),Z3333⟩,⟨⟨(R u1 Z811 1),Z4119,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1530 u96 96),Z2580,Z3550⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3784,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1032,Z1880,Z2794⟩,⟨⟨Z453,Z3917,Z453,Z453⟩,Z1202,(R (R Z2059 u100 100) u112 112),Z3095⟩,⟨⟨(R u6 Z650 6),Z4015,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1434,Z2382,Z3382⟩,⟨⟨Z856,Z4163,Z856,Z856⟩,(R u32 Z1595 32),Z2684,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,(R u65 Z1682 65),Z2733⟩,⟨⟨(R u71 Z313 71),Z3829,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1079,(R u70 Z1940 70),(R u127 Z2841 127)⟩,⟨⟨Z528,Z3946,Z528,Z528⟩,(R Z1263 u91 91),(R (R Z2164 u105 105) u122 122),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z709,Z4046,Z709,Z709⟩,(R Z1479 u125 125),(R u57 Z2496 57),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3706,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z957,Z1725,Z2759⟩,⟨⟨(R u1 Z379 1),Z3863,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1120 7),(R u7 Z1974 7),Z2888⟩,⟨⟨Z577,Z3973,Z577,Z577⟩,Z1306,Z2276,Z3301⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4087,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,Z1499,Z2560,Z3514⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3759,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1000,Z1812,Z2781⟩,⟨⟨Z428,Z3901,Z428,Z428⟩,Z1158,Z2011,(R u57 Z2926 57)⟩,⟨⟨Z622,Z3997,Z622,Z622⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),Z2360,Z3341⟩,⟨⟨(R u65 Z828 65),Z4135,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 (R u27 Z1535 27) 32),(R Z2589 u122 122),Z3568⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3791,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1039,Z1886,Z2803⟩,⟨⟨Z463,Z3925,Z463,Z463⟩,(R Z1215 u96 96),(R u57 Z2072 57),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z668 70),Z4021,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1452 u61 61),(R u107 Z2419 107),Z3390⟩,⟨Z866,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2694 u100 100) u115 115),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3658,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u51 (R u27 Z907 27) 51),Z1695,Z2745⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3833,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2859⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3952,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1277,(R u107 Z2203 107),(R u127 Z3245 127)⟩,⟨⟨(R u71 Z726 71),Z4054,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1483 32),(R u57 (R u51 Z2503 51) 57),Z3452⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3712,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z976 u28 28) u52 52),(R Z1742 u100 100),Z2764⟩,⟨⟨Z391,Z3873,Z391,Z391⟩,(R u7 Z1129 7),Z1979,Z2894⟩,⟨⟨Z590,Z3979,Z590,Z590⟩,(R Z1317 u122 122),(R (R Z2299 u46 46) u61 61),Z3319⟩,⟨⟨(R (R Z791 u96 96) u112 112),(R Z4106 u100 100),(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,Z1513,(R Z2566 u58 58),Z3521⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3763,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1004,(R (R Z1824 u44 44) u52 52),Z2785⟩,⟨⟨Z437,Z3905,Z437,Z437⟩,(R u32 Z1172 32),Z2017,(R u121 Z2943 121)⟩,⟨⟨(R Z630 u69 69),Z4005,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1417,Z2365,Z3357⟩,⟨⟨(R u65 Z835 65),Z4148,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 (R u27 Z1540 27) 32),(R u51 Z2607 51),Z3574⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3806,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1048,Z1895,(R u51 Z2807 51)⟩,⟨⟨Z472,Z3931,Z472,Z472⟩,(R u57 Z1225 57),(R Z2086 u43 43),(R Z3104 u122 122)⟩,⟨⟨(R u70 Z677 70),Z4028,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1456,(R u127 Z2424 127),Z3415⟩,⟨Z875,(R u1 Z1644 1),(R (R Z2698 u100 100) u115 115),Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3670,Z35,Z35⟩,(R u51 (R u27 Z916 27) 51),Z1701,(R Z2751 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3840,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1100 70),Z1952,Z2875⟩,⟨⟨Z557,Z3958,Z557,Z557⟩,(R (R Z1293 u28 28) u58 58),(R (R u107 (R Z2219 u105 105) 107) u123 123),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z732 71),Z4060,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,(R u121 Z2522 121),Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3735,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z987,(R u51 Z1749 51),Z2768⟩,⟨⟨(R u65 Z405 65),Z3877,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1144 71),(R u71 Z1994 71),Z2902⟩,⟨⟨(R Z602 u5 5),Z3983,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1321 u122 122),Z2304,Z3325⟩,⟨⟨(R u1 Z800 1),(R Z4111 u100 100),(R u1 Z800 1),(R u1 Z800 1)⟩,Z1525,Z2571,Z3545⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3778,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1022,Z1866,Z2790⟩,⟨⟨Z446,Z3911,Z446,Z446⟩,Z1186,(R u48 Z2025 48),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z635 6),Z4009,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1424 u91 91) u96 96),(R Z2377 u112 112),Z3375⟩,⟨⟨Z847,Z4158,Z847,Z847⟩,(R u127 Z1576 127),(R (R (R u51 Z2616 51) u52 52) u59 59),Z3579⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3818,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1060 6),Z1905,(R u51 Z2813 51)⟩,⟨⟨(R u27 Z480 27),Z3935,(R u27 Z480 27),(R u27 Z480 27)⟩,(R u57 (R u27 Z1232 27) 57),(R (R (R Z2140 u44 44) u46 46) u58 58),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z688 7),Z4034,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1462,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3424⟩,⟨Z882,(R u1 Z1653 1),Z2706,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3644,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z894,(R u65 Z1673 65),(R Z2726 u61 61)⟩,⟨⟨(R u71 Z310 71),Z3826,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),(R u6 Z1924 6),Z2835⟩,⟨⟨(R u107 Z513 107),Z3943,(R u107 Z513 107),(R u107 Z513 107)⟩,(R u121 Z1252 121),Z2156,Z3199⟩,⟨⟨(R u7 Z701 7),Z4043,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),Z2488,Z3434⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3696,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z951,Z1715,Z2756⟩,⟨⟨(R u1 Z373 1),Z3860,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1113 7),(R u7 Z1968 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z574,Z3970,Z574,Z574⟩,Z1300,(R u107 Z2259 107),(R u127 Z3291 127)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4083,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1494 32),Z2541,Z3509⟩⟩,⟨⟨⟨Z164,Z3756,Z164,Z164⟩,Z996,Z1800,Z2777⟩,⟨⟨Z424,Z3897,Z424,Z424⟩,(R u71 Z1153 71),(R u71 Z2003 71),Z2909⟩,⟨⟨Z616,(R Z3992 u100 100),Z616,Z616⟩,(R (R u27 Z1343 27) u28 28),(R (R Z2325 u105 105) u125 125),Z3335⟩,⟨⟨Z814,Z4120,Z814,Z814⟩,(R Z1531 u96 96),Z2583,Z3563⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3786,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1034,Z1881,Z2796⟩,⟨⟨Z457,Z3918,Z457,Z457⟩,(R Z1210 u96 96),(R (R Z2062 u100 100) u112 112),Z3096⟩,⟨⟨(R Z656 u46 46),Z4016,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1449,(R u48 Z2384 48),Z3384⟩,⟨⟨Z858,Z4165,Z858,Z858⟩,(R u32 Z1601 32),Z2686,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3653,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u51 Z902 51),(R u65 Z1685 65),Z2738⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3830,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1086 70),(R u70 Z1941 70),(R u127 Z2846 127)⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,Z1269,(R (R Z2166 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4049,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1480 u125 125),(R u57 Z2497 57),Z3443⟩⟩,⟨⟨⟨Z88,Z3707,Z88,Z88⟩,Z963,Z1727,Z2760⟩,⟨⟨(R u1 Z383 1),Z3864,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1122 7),(R u7 Z1976 7),Z2889⟩,⟨⟨Z578,Z3974,Z578,Z578⟩,Z1307,Z2289,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4088,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1500,(R (R Z2562 u52 52) u58 58),Z3515⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3760,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1001,(R (R Z1820 u44 44) u52 52),Z2782⟩,⟨⟨Z431,Z3902,Z431,Z431⟩,Z1163,(R u48 Z2013 48),(R u57 Z2927 57)⟩,⟨⟨Z625,Z3998,Z625,Z625⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),Z2361,Z3351⟩,⟨⟨(R u65 Z830 65),Z4136,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1536 32),(R Z2591 u122 122),Z3569⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3792,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1041,Z1889,Z2804⟩,⟨⟨Z466,Z3926,Z466,Z466⟩,Z1216,(R u57 Z2074 57),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z673 70),Z4023,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),(R u127 (R u107 Z2420 107) 127),Z3403⟩,⟨Z868,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2695 u115 115),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z909 27),Z1696,(R Z2747 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3835,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1095 70),(R u70 Z1949 70),Z2862⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3955 u100 100),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1286,(R u107 Z2205 107),(R u127 Z3246 127)⟩,⟨⟨(R u71 Z727 71),Z4056,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1484 32),(R u57 Z2505 57),Z3467⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3713,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z977 u28 28) u52 52),(R Z1743 u100 100),Z2765⟩,⟨⟨(R u65 Z396 65),Z3874,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),(R u71 Z1988 71),Z2896⟩,⟨⟨Z596,Z3980,Z596,Z596⟩,(R Z1318 u122 122),(R (R Z2300 u46 46) u61 61),Z3320⟩,⟨⟨Z792,(R Z4108 u100 100),Z792,Z792⟩,Z1514,(R (R Z2567 u52 52) u58 58),Z3522⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3764,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1008,(R (R Z1825 u44 44) u52 52),Z2786⟩,⟨⟨Z440,Z3906,Z440,Z440⟩,(R u32 Z1174 32),(R u48 Z2019 48),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z631 u69 69),Z4006,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1421,Z2372,Z3359⟩,⟨⟨(R u65 Z837 65),Z4149,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u27 Z1545 27),(R u51 Z2610 51),Z3575⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3811,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1051 u69 69),(R Z1900 u69 69),Z2809⟩,⟨⟨Z473,Z3932,Z473,Z473⟩,(R u57 Z1226 57),Z2117,Z3158⟩,⟨⟨(R u70 Z679 70),Z4029,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1457,(R u127 (R u107 Z2425 107) 127),Z3417⟩,⟨Z876,(R u1 Z1647 1),Z2700,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3686,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z925,Z1704,(R Z2752 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3841,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1102 70),Z1958,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z562,Z3962,Z562,Z562⟩,(R (R Z1295 u28 28) u58 58),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨Z735,Z4061,Z735,Z735⟩,Z1490,(R u121 Z2523 121),Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3737,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z988,(R u51 Z1752 51),Z2770⟩,⟨⟨(R u65 Z408 65),Z3878,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1146 71),(R u71 Z1997 71),Z2903⟩,⟨⟨Z609,Z3984,Z609,Z609⟩,(R u27 Z1333 27),Z2306,Z3327⟩,⟨⟨(R u1 Z802 1),Z4114,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1526,Z2573,Z3546⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3780,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1025 u5 5),Z1869,Z2791⟩,⟨⟨Z448,Z3912,Z448,Z448⟩,Z1190,(R u48 Z2028 48),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z638 6),Z4010,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1426 u91 91) u96 96),(R Z2378 u112 112),Z3376⟩,⟨⟨Z849,Z4159,Z849,Z849⟩,(R (R Z1581 u91 91) u96 96),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3589⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3821,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1063 6),(R u6 Z1912 6),(R u51 Z2818 51)⟩,⟨⟨(R u27 Z486 27),Z3936,(R u27 Z486 27),(R u27 Z486 27)⟩,(R u57 Z1234 57),(R (R Z2141 u44 44) u58 58),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z4036 u100 100),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1465,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3425⟩,⟨Z884,(R u1 Z1655 1),(R Z2721 u61 61),Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2466228 ok2466228)
