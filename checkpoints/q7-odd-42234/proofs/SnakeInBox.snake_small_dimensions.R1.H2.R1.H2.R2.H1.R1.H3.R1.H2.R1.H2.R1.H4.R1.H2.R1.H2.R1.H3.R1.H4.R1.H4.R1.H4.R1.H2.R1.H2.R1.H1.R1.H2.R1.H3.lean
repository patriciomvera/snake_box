import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3837174995301750308872) (lf 127007486189767) (lf 60480119693382)) (node (node (lf 1695919) (lf 1474577) (lf 1695919) (lf 1695919)) (lf 16040583343) (lf 8707854109071898132676) (lf 139104396091621)) (node (node (lf 88520954912905) (lf 15033860192) (lf 88520954912905) (lf 88520954912905)) (lf 1531963) (lf 52232641372183) (lf 141303419314385)) (node (node (lf 87045020344130017658339344) (lf 128657222615126) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200551866527) (lf 9298167940976408625308) (lf 3227907))) (node (node (node (lf 1122437) (lf 15704342533) (lf 1122437) (lf 1122437)) (lf 129204361732267) (lf 128107668906183) (lf 7047274569)) (node (node (lf 10403094675) (lf 15033171985) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 14966972619) (lf 62129856897103)) (node (node (lf 102815008776339) (lf 128655075131446) (lf 102815008776339) (lf 102815008776339)) (lf 35738222026781) (lf 53332287234073) (lf 140754468831420)) (node (node (lf 11208532131) (lf 15705342058) (lf 11208532131) (lf 11208532131)) (lf 141300197744829) (lf 69825364418591) (lf 3178773))) (node (node (node (lf 110512261243017) (lf 1474695) (lf 110512261243017) (lf 110512261243017)) (lf 4094009381) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 7822230220957683957892) (lf 100065759117336) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 105015777091735) (lf 123709085573325) (lf 132507192058063)) (node (node (lf 10805813397) (lf 14228652096) (lf 10805813397) (lf 10805813397)) (lf 139100905971869) (lf 1794139) (lf 140754602934462)) (node (lf 8412490009117514285188) (lf 13356277955) (lf 8265145767599913156766) (lf 3277117))) (node (node (node (lf 1679517) (lf 1867783) (lf 1679517) (lf 1679517)) (lf 4228259887) (lf 5436448837) (lf 130857723322538)) (node (node (lf 100615985488019) (lf 105564391079976) (lf 100615985488019) (lf 100615985488019)) (lf 4362543145) (lf 1761475) (lf 9372022478413690945710)) (node (node (lf 14966595743) (lf 131954818023496) (lf 14966595743) (lf 14966595743)) (lf 69823216672815) (lf 53332555816989) (lf 141304359002305)) (node (lf 127005338443943) (lf 125908377247941) (lf 8302034753247350751392) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 13422862408) (lf 1204359) (lf 1204359)) (lf 101716168335497) (lf 127008023109831) (lf 131407277777063)) (node (node (lf 270353) (lf 12482723857) (lf 270353) (lf 270353)) (lf 62125695688745) (lf 7449747535) (lf 139104396091565)) (node (node (lf 7969822186296669536392) (lf 16107602032) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 32989308600346) (lf 423386749323493398) (lf 8892402629997261095088)) (node (node (lf 123708011454623) (lf 123159932829786) (lf 123708011454623) (lf 123708011454623)) (lf 9371810785588751548590) (lf 69825498701915) (lf 3227913))) (node (node (node (lf 73735) (lf 2064389) (lf 73735) (lf 73735)) (lf 102816082649251) (lf 8560262142083443769540) (lf 7584161833)) (node (node (lf 1269907) (lf 15435874321) (lf 1269907) (lf 1269907)) (lf 103916265447573) (lf 16040845519) (lf 69826438324327)) (node (node (lf 837756402579759250) (lf 105565599039546) (lf 837756402579759250) (lf 837756402579759250)) (lf 139101174472891) (lf 119311441764553) (lf 2089087)) (node (node (lf 1351717) (lf 128658296356966) (lf 1351717) (lf 1351717)) (lf 141300197744801) (lf 123710025162959) (lf 3211543))) (node (node (node (lf 237585) (lf 12885426183) (lf 237585) (lf 237585)) (lf 12684992683) (lf 129206509461699) (lf 1080992018976014504)) (node (node (lf 30238650343447) (lf 117657945423896) (lf 30238650343447) (lf 30238650343447)) (lf 104465954168982) (lf 123709085556937) (lf 140203773485287)) (node (node (lf 14832607389) (lf 15302393920) (lf 14832607389) (lf 14832607389)) (lf 1564735) (lf 51683221266506) (lf 8658083953)) (node (lf 30239321546787) (lf 1630403) (lf 1843297) (lf 3178821))) (node (node (node (lf 385041) (lf 15704342535) (lf 385041) (lf 385041)) (lf 7449468967) (lf 7315628109) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 15302197288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107974313) (lf 981902380739608722) (lf 62129856716849)) (node (node (lf 12819095703) (lf 14631469146) (lf 12819095703) (lf 12819095703)) (lf 106115691405487) (lf 123709890977949) (lf 141304224686305)) (node (lf 127005875298467) (lf 8412670172895966150788) (lf 9445746396616225063072) (lf 1106053)))) (node (node (node (node (lf 1597587) (lf 14362386518) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 1646665) (lf 130857454854310)) (node (node (lf 1319057) (lf 13422362641) (lf 1319057) (lf 1319057)) (lf 62126769446957) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 50031738724379) (lf 105565330604086) (lf 50031738724379) (lf 50031738724379)) (lf 105015911211163) (lf 999917878962077846) (lf 1056873)) (node (node (lf 123708011454617) (lf 139652607492186) (lf 123708011454617) (lf 123708011454617)) (lf 9371806279240076607646) (lf 53332690001951) (lf 3260685))) (node (node (node (lf 1122439) (lf 1187847) (lf 1122439) (lf 1122439)) (lf 837765199746654370) (lf 8560262142083443769480) (lf 128108608659657)) (node (node (lf 99516339626131) (lf 16107044881) (lf 99516339626131) (lf 99516339626131)) (lf 103366442524820) (lf 62128917192783) (lf 69826438324271)) (node (node (lf 4093878299) (lf 123157785346106) (lf 4093878299) (lf 4093878299)) (lf 139100906021037) (lf 123709622493385) (lf 70377267773502)) (node (node (lf 99517413499043) (lf 131957099724906) (lf 99517413499043) (lf 99517413499043)) (lf 7121298999747529801888) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 9887797121271134814212) (lf 1736711) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906250925) (lf 1053955576194228418) (lf 59930564976683)) (node (node (lf 47832446984211) (lf 126454038577176) (lf 47832446984211) (lf 47832446984211)) (lf 1515577) (lf 8265082710607389065360) (lf 140203773485231)) (node (node (lf 6375612447) (lf 16913006656) (lf 6375612447) (lf 6375612447)) (lf 69823350956091) (lf 14832853147) (lf 70927023743041)) (node (lf 56628540153895) (lf 1459208065340948484) (lf 4722803383716452892704) (lf 3342663))) (node (node (node (lf 1302673) (lf 2064391) (lf 1302673) (lf 1302673)) (lf 11879702695) (lf 14832738507) (lf 139104396091627)) (node (node (lf 3246879176145877778452) (lf 139649252048936) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101717107875993) (lf 14832804037) (lf 4722875449008145956912)) (node (node (lf 1318945) (lf 15705210986) (lf 1318945) (lf 1318945)) (lf 106115691372703) (lf 123709890928845) (lf 1157564759124345024)) (node (lf 8486322021408760414342) (lf 47834058006599) (lf 130307497435301) (lf 10200743941)))) (node (node (node (node (lf 73733) (lf 1867781) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 3837319128084159954952) (lf 1908841)) (node (node (lf 1543675923) (lf 14362001425) (lf 1543675923) (lf 1543675923)) (lf 132504104607917) (lf 14027448519) (lf 69826572574827)) (node (node (lf 102815008792731) (lf 119858981978166) (lf 102815008792731) (lf 102815008792731)) (lf 103366643761306) (lf 5973401673) (lf 141304224653533)) (node (node (lf 8265006124671490523280) (lf 131956428636256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 4722659250934311747632) (lf 52232909938719) (lf 3244303))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 58829979639883) (lf 128108608430249)) (node (node (lf 117110136316053) (lf 17046683665) (lf 117110136316053) (lf 117110136316053)) (lf 34088619008038) (lf 62128917192777) (lf 140203907735787)) (node (node (lf 10805813403) (lf 131953878499386) (lf 10805813403) (lf 10805813403)) (lf 139101174472885) (lf 1008925627905638600) (lf 141304358756543)) (node (node (lf 125905692598437) (lf 139654083887216) (lf 125905692598437) (lf 125905692598437)) (lf 9445602264933327044768) (lf 140202699612319) (lf 3227941))) (node (node (node (lf 1286277) (lf 14630469639) (lf 1286277) (lf 1286277)) (lf 8707709976289488486564) (lf 5436448843) (lf 131407546245323)) (node (node (lf 100615582834835) (lf 139648178307096) (lf 100615582834835) (lf 100615582834835)) (lf 31339772715033) (lf 1794261) (lf 9372026984762366017710)) (node (node (lf 6375858207) (lf 123158724870216) (lf 6375858207) (lf 6375858207)) (lf 34638576148527) (lf 14698504347) (lf 8657838145)) (node (lf 88859811120685952352403462) (lf 125908377182403) (lf 123710025113761) (lf 3342673))) (node (node (node (lf 1433735) (lf 10200743953) (lf 1433735) (lf 1433735)) (lf 12819226795) (lf 15906513101) (lf 130307900350669)) (node (node (lf 88520954929301) (lf 13423247432) (lf 88520954929301) (lf 88520954929301)) (lf 106115288604825) (lf 119311307415701) (lf 141303419363537)) (node (node (lf 35736342732825) (lf 119861129461846) (lf 35736342732825) (lf 35736342732825)) (lf 105015911309487) (lf 139103322218653) (lf 3162371)) (node (lf 3837174995301750325284) (lf 56630687948871) (lf 129757741613220) (lf 1474565))))) (node (node (node (node (node (lf 1204357) (lf 12483338298) (lf 1204357) (lf 1204357)) (lf 97318121824421) (lf 127008023060679) (lf 60480119693350)) (node (node (lf 927837191354318982) (lf 1474705) (lf 927837191354318982) (lf 927837191354318982)) (lf 8781505959783715651750) (lf 5436465227) (lf 132507057823949)) (node (node (lf 6789122479188201341064) (lf 1867956) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279256166205571098) (lf 51682952798278) (lf 141303419314353)) (node (node (lf 87046200935750735069642768) (lf 131955757547606) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200551833775) (lf 1826911) (lf 3350935))) (node (node (node (lf 1220741) (lf 15704563818) (lf 1220741) (lf 1220741)) (lf 102815948431523) (lf 128107132035269) (lf 7047274537)) (node (node (lf 1220755) (lf 15033573472) (lf 1220755) (lf 1220755)) (lf 8855301943827497287824) (lf 16040714443) (lf 62129856897071)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 1423171021246398492) (lf 6510288921) (lf 140754468700348)) (node (node (lf 11476967587) (lf 16107995248) (lf 11476967587) (lf 11476967587)) (lf 106115691389105) (lf 123710025195727) (lf 3195157))) (node (node (node (lf 6198790635083801870468) (lf 12214255623) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315234853) (lf 129206509478091) (lf 1080992019110461640)) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (lf 101717107859607) (lf 123709085573321) (lf 132507192058031)) (node (node (lf 12684894365) (lf 117660629778496) (lf 12684894365) (lf 12684894365)) (lf 7084401006900703232156) (lf 52233044189259) (lf 1153061708313116862)) (node (lf 8412526040113757855876) (lf 13624713411) (lf 9371954918371161194654) (lf 3277119))) (node (node (node (lf 1679533) (lf 1867911) (lf 1679533) (lf 1679533)) (lf 7449485359) (lf 6241787981) (lf 1071986469458493610)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (lf 4362543129) (lf 1761427) (lf 1974385)) (node (node (lf 10671579287) (lf 16913072200) (lf 10671579287) (lf 10671579287)) (lf 96111964126363120197550110) (lf 123709890978005) (lf 141304358904033)) (node (lf 127005875314855) (lf 7822338331541218279556) (lf 9445746397716005191840) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 1736709) (lf 1335431) (lf 1335431)) (lf 128105521160359) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 401425) (lf 12483436602) (lf 401425) (lf 401425)) (lf 62126769446959) (lf 5302214727) (lf 139104127590605)) (node (node (lf 7969822190145161576584) (lf 2064564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 34088820228122) (lf 14967038103) (lf 9445818464107209818288)) (node (node (lf 106113677893785) (lf 15302606938) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588751548574) (lf 53332690034719) (lf 3178765))) (node (node (node (lf 188423) (lf 2064517) (lf 188423) (lf 188423)) (lf 129204361715875) (lf 7969930299079227113608) (lf 62129453998121)) (node (node (lf 1220629) (lf 15436226662) (lf 1220629) (lf 1220629)) (lf 101716973625493) (lf 8781650092566125297862) (lf 61030076833871)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399665325) (lf 119311441764505) (lf 69826438225983)) (node (node (lf 1315075282931302404) (lf 131956831289446) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 141300197728441) (lf 140202833862871) (lf 3227927))) (node (node (node (lf 368657) (lf 12886007872) (lf 368657) (lf 368657)) (lf 15906218155) (lf 129207314800843) (lf 1925227)) (node (node (lf 47830836387863) (lf 119856968712216) (lf 47830836387863) (lf 47830836387863)) (lf 101167352037526) (lf 132505178579145) (lf 131407411994831)) (node (node (lf 8117414157133615939732) (lf 126456722931776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356244535) (lf 51683221266458) (lf 8658083937)) (node (lf 56627600613411) (lf 1663171) (lf 53332555735073) (lf 3195205))) (node (node (node (lf 647185) (lf 15704580202) (lf 647185) (lf 647185)) (lf 7449600047) (lf 3984911095072614334532) (lf 62129722712141)) (node (node (lf 7896026205551422750854) (lf 126455112319016) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 101717107974297) (lf 14832836821) (lf 4722875450107926216784)) (node (node (lf 14966579351) (lf 15034122336) (lf 14966579351) (lf 14966579351)) (lf 106115691405471) (lf 139103053766869) (lf 141304224686273)) (node (lf 127005875364007) (lf 1630279) (lf 130307766132933) (lf 1187845)))) (node (node (node (node (lf 1597603) (lf 14630821978) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 3837319128084159971396) (lf 1071984270166769830)) (node (node (lf 1450129) (lf 13422960712) (lf 1450129) (lf 1450129)) (lf 62126769446953) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 50031738740763) (lf 109963377180726) (lf 50031738740763) (lf 50031738740763)) (lf 104466222637226) (lf 1777753) (lf 1056857)) (node (node (lf 7084274890716363292816) (lf 15302656096) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1581121) (lf 69825498701903) (lf 3326221))) (node (node (node (lf 1237127) (lf 1105937) (lf 1237127) (lf 1237127)) (lf 1053937981860438178) (lf 8560262142083443753096) (lf 128108608659625)) (node (node (lf 117110136283283) (lf 16107315312) (lf 117110136283283) (lf 117110136283283)) (lf 101167217803412) (lf 53331750395977) (lf 69826438291503)) (node (node (lf 2214830101) (lf 15302344762) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 123709622493337) (lf 576530578674532414)) (node (node (lf 125905692565667) (lf 16913350762) (lf 125905692565667) (lf 125905692565667)) (lf 9445602264933595545776) (lf 122610245099727) (lf 3277089))) (node (node (node (lf 1286289) (lf 1736839) (lf 1286289) (lf 1286289)) (lf 12684992677) (lf 1053962173263995074) (lf 61030076604459)) (node (node (lf 47832447049751) (lf 128653061865496) (lf 47832447049751) (lf 47832447049751)) (lf 35737953558569) (lf 8855378520966094717072) (lf 140203773452495)) (node (node (lf 2080595991) (lf 139650862661696) (lf 2080595991) (lf 2080595991)) (lf 69823350956087) (lf 121510733373595) (lf 70927023611969)) (node (lf 56628003266595) (lf 117111478853827) (lf 4722803382616941264928) (lf 3342667))) (node (node (node (lf 1433745) (lf 2064519) (lf 1433745) (lf 1433745)) (lf 12819243183) (lf 15906480331) (lf 132507057873101)) (node (node (lf 3246879172297385738248) (lf 12215287862) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 106115288703145) (lf 14832803989) (lf 141303419363565)) (node (node (lf 35736342749209) (lf 16107864176) (lf 35736342749209) (lf 35736342749209)) (lf 140200686117047) (lf 139103322218709) (lf 1157564759124213952)) (node (lf 8486322024707362447494) (lf 56630151028807) (lf 129757943210180) (lf 10201636888)))) (node (node (node (node (lf 172037) (lf 1867909) (lf 172037) (lf 172037)) (lf 58827831894059) (lf 114912455614661) (lf 7584161895)) (node (node (lf 1812127763) (lf 14362484822) (lf 1812127763) (lf 1812127763)) (lf 132504104607913) (lf 14966989007) (lf 62129856929871)) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (lf 104466155389082) (lf 48934106505241) (lf 141304224653501)) (node (node (lf 1335331) (lf 16913268832) (lf 1335331) (lf 1335331)) (lf 4722659250934311747616) (lf 69825364451407) (lf 3260687))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 58829979607107) (lf 132506789388489)) (node (node (lf 117110136348821) (lf 17046839422) (lf 117110136348821) (lf 117110136348821)) (lf 34088619008022) (lf 101553310987325458780586000) (lf 132507192090831)) (node (node (lf 10537361557) (lf 16912957498) (lf 10537361557) (lf 10537361557)) (lf 139101174472877) (lf 1008925627905638552) (lf 140203773386943)) (node (node (lf 125906229469349) (lf 17047715966) (lf 125906229469349) (lf 125906229469349)) (lf 9445602263833815416992) (lf 140202699579599) (lf 3227943))) (node (node (node (lf 1417349) (lf 14630838362) (lf 1417349) (lf 1417349)) (lf 1433647) (lf 5167996997) (lf 131407546245291)) (node (node (lf 100615985504407) (lf 12080971816) (lf 100615985504407) (lf 100615985504407)) (lf 3825655849) (lf 1745091) (lf 8855513644349823500462)) (node (node (lf 10805829787) (lf 15302459464) (lf 10805829787) (lf 10805829787)) (lf 69823216705591) (lf 999920078253801626) (lf 70926084087873)) (node (lf 100616656707747) (lf 117111747322053) (lf 141302345441489) (lf 3318163))) (node (node (node (lf 1695879) (lf 10201735192) (lf 1695879) (lf 1695879)) (lf 16040452267) (lf 14832738501) (lf 130307900350637)) (node (node (lf 101715094462613) (lf 1736884) (lf 101715094462613) (lf 101715094462613)) (lf 864792845495992488) (lf 121510330671253) (lf 141303419347177)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 105015911309471) (lf 139103053717709) (lf 3187075)) (node (lf 3837138962656239321096) (lf 98531217821735768159698950) (lf 1062977070777794724) (lf 1474693))))) (node (node (node (node (node (lf 1335429) (lf 12885426181) (lf 1335429) (lf 1335429)) (lf 92919941079177) (lf 127007486173379) (lf 57181517430822)) (node (node (lf 1187857) (lf 12214255633) (lf 1187857) (lf 1187857)) (lf 1450033) (lf 5436465223) (lf 132507057823917)) (node (node (lf 7969714099905612644488) (lf 15436513382) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34088887476266) (lf 51682952798230) (lf 9445818464107210014928)) (node (node (lf 87046201075363972919820304) (lf 16913186902) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200551833759) (lf 53332690034775) (lf 3178761))) (node (node (node (lf 1351813) (lf 16107044869) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 128107668906181) (lf 57731273269289)) (node (node (lf 10403111059) (lf 1867793) (lf 10403111059) (lf 10403111059)) (lf 8855301943827363070096) (lf 14966972615) (lf 69826572574799)) (node (node (lf 120409073901723) (lf 16912924726) (lf 120409073901723) (lf 120409073901723)) (lf 106115557187765) (lf 5973286937) (lf 1153060608667254972)) (node (node (lf 11476983971) (lf 2064612) (lf 11476983971) (lf 11476983971)) (lf 141300197744825) (lf 140202833862875) (lf 3227925))) (node (node (node (lf 7379382255801213173892) (lf 12214919222) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686315) (lf 129206375243971) (lf 1080992019110461608)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 105015642742935) (lf 132505178595529) (lf 140203907735759)) (node (node (lf 12684861589) (lf 119859653066816) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 51133398212635) (lf 140203706269886)) (node (lf 1368103) (lf 1614019) (lf 9371954918370892693662) (lf 3309887))) (node (node (node (lf 918828892453732484) (lf 15435874311) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228243499) (lf 7315529805) (lf 129758144315562)) (node (node (lf 118209782210711) (lf 14228455464) (lf 118209782210711) (lf 118209782210711)) (lf 3825541145) (lf 1794243) (lf 70926084202605)) (node (node (lf 12819095707) (lf 139651399532616) (lf 12819095707) (lf 12819095707)) (lf 96114251522628260181950494) (lf 123709890977997) (lf 141304358904001)) (node (lf 100617059360931) (lf 8412634141899923931268) (lf 9445746397716005126304) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 1736837) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 8486466154191170060422) (lf 131407143297191)) (node (node (lf 663569) (lf 12885426193) (lf 663569) (lf 663569)) (lf 35737416605737) (lf 6375989323) (lf 139104127590573)) (node (node (lf 7969822190145161560200) (lf 17047126142) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105016045559979) (lf 14430036119) (lf 9445818464106941382832)) (node (node (lf 123705863938201) (lf 131956025983066) (lf 123705863938201) (lf 123705863938201)) (lf 9371810785588751483038) (lf 53332690001999) (lf 3195149))) (node (node (node (lf 319495) (lf 17046683653) (lf 319495) (lf 319495)) (lf 129205167055019) (lf 8560226109437932765320) (lf 7047028777)) (node (node (lf 1243008891726479364) (lf 15704342545) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 103915996881045) (lf 1712209) (lf 61030076833839)) (node (node (lf 981886983818403986) (lf 14228602938) (lf 981886983818403986) (lf 981886983818403986)) (lf 103916399665309) (lf 123709622509769) (lf 70377267904606)) (node (node (lf 99517145063587) (lf 16913317990) (lf 99517145063587) (lf 99517145063587)) (lf 141300197728433) (lf 123710025162911) (lf 3277079))) (node (node (node (lf 630801) (lf 13422362631) (lf 630801) (lf 630801)) (lf 11879686309) (lf 129207314768067) (lf 61030211084363)) (node (node (lf 47832447000599) (lf 123155503644696) (lf 47832447000599) (lf 47832447000599)) (lf 855785096552431766) (lf 132506252353741) (lf 131407411994799)) (node (node (lf 2214846487) (lf 128655746220096) (lf 2214846487) (lf 2214846487)) (lf 35738356244527) (lf 122610379350219) (lf 8658083905)) (node (lf 30239724216359) (lf 1613893) (lf 4722803383716721393744) (lf 3342661))) (node (node (node (lf 647215) (lf 16107044871) (lf 647215) (lf 647215)) (lf 4058562945784431853606) (lf 14027432139) (lf 62129722712109)) (node (node (lf 1253401) (lf 131952670539816) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 14564368581) (lf 4722875450107926216752)) (node (node (lf 14966841503) (lf 1867988) (lf 14966841503) (lf 14966841503)) (lf 140200686117051) (lf 139103053766861) (lf 141304224555201)) (node (lf 6715398561535624495238) (lf 47833655337027) (lf 130307766132901) (lf 1089553)))) (node (node (node (node (lf 873787397950718084) (lf 15033171973) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 3837319124235667931144) (lf 127558852591782)) (node (node (lf 1712273) (lf 1736721) (lf 1712273) (lf 1712273)) (lf 132504104607919) (lf 7449862223) (lf 1957999)) (node (node (lf 50031738707987) (lf 14228570166) (lf 50031738707987) (lf 50031738707987)) (lf 104466222637210) (lf 53332287348809) (lf 1056825)) (node (node (lf 8264866511433774596240) (lf 126458870415456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356260913) (lf 52232909938767) (lf 3162383))) (node (node (node (lf 1368199) (lf 1187975) (lf 1368199) (lf 1368199)) (lf 1053944579064430763) (lf 1663051) (lf 132506789404873)) (node (node (lf 99516339658901) (lf 2064401) (lf 99516339658901) (lf 99516339658901)) (lf 103366241058964) (lf 62127843418185) (lf 110621361574202983892762670)) (node (node (lf 4093911069) (lf 126456320278586) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 119311307448473) (lf 141304358887647)) (node (node (lf 125906229436579) (lf 139653681234026) (lf 125906229436579) (lf 125906229436579)) (lf 9445602264933595545760) (lf 140202699612375) (lf 3178789))) (node (node (node (lf 1417361) (lf 14362001415) (lf 1417361) (lf 1417361)) (lf 15906218149) (lf 1053962173398212802) (lf 60480388161610)) (node (node (lf 84022336846697872777953286) (lf 131951596797976) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 35737953558553) (lf 8855446076609906966672) (lf 140203773452463)) (node (node (lf 4228112407) (lf 14228717640) (lf 4228112407) (lf 4228112407)) (lf 69823350956079) (lf 14967070923) (lf 8657969249)) (node (lf 56628540137507) (lf 125907571876035) (lf 123710025179345) (lf 3178833))) (node (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (lf 16040468655) (lf 14027432133) (lf 132507057873069)) (node (node (lf 3246879176145877778440) (lf 12483723322) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106115288703129) (lf 14295802005) (lf 132507192107217)) (node (node (lf 53328528793625) (lf 2064596) (lf 53328528793625) (lf 53328528793625)) (lf 140200686117039) (lf 123709890928797) (lf 1157564758318907584)) (node (lf 8486322024707295297670) (lf 56630687899719) (lf 129757943210148) (lf 11274616837)))) (node (node (node (node (lf 303109) (lf 15435874309) (lf 303109) (lf 303109)) (lf 58827831861283) (lf 128106595147973) (lf 62129454243913)) (node (node (lf 14295127719955) (lf 14630469649) (lf 14295127719955) (lf 14295127719955)) (lf 7084346957107568115856) (lf 16040730831) (lf 62129856929839)) (node (node (lf 120407060603027) (lf 15302311990) (lf 120407060603027) (lf 120407060603027)) (lf 1548349) (lf 5973401625) (lf 141304224522429)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (lf 4722659250934043246624) (lf 69825364451359) (lf 3293455))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094042157) (lf 12175256455500821782594) (lf 132506789388457)) (node (node (lf 6641530511650192507012) (lf 92369177608216) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 30790016876566) (lf 101553901283135817486237712) (lf 132507192090799)) (node (node (lf 12684861595) (lf 139650460008506) (lf 12684861595) (lf 12684861595)) (lf 139101174472861) (lf 977398781112287384) (lf 140754603065566)) (node (lf 125906229502117) (lf 1597507) (lf 140202699579551) (lf 3309863))) (node (node (node (lf 1679493) (lf 15033171975) (lf 1679493) (lf 1679493)) (lf 3288719403) (lf 6241755211) (lf 131407411765419)) (node (node (lf 118208171548823) (lf 100066832859176) (lf 118208171548823) (lf 118208171548823)) (lf 3825655833) (lf 1745043) (lf 9372026984762365821102)) (node (node (lf 10805829783) (lf 126457259802696) (lf 10805829783) (lf 10805829783)) (lf 69823216705583) (lf 1810525) (lf 141304359002353)) (node (lf 127004935774371) (lf 125907840344261) (lf 141302345441441) (lf 3285391))) (node (node (node (lf 1433759) (lf 11274616849) (lf 1433759) (lf 1433759)) (lf 12819226791) (lf 15906480325) (lf 139104127639757)) (node (node (lf 101715631349911) (lf 14362771542) (lf 101715631349911) (lf 101715631349911)) (lf 864792845495894168) (lf 990910679573102740) (lf 141303419347153)) (node (node (lf 53330676293661) (lf 15302574166) (lf 53330676293661) (lf 53330676293661)) (lf 140200551866551) (lf 139103053717661) (lf 3195139)) (node (lf 3837174991453258285064) (lf 127007083520195) (lf 1892455) (lf 12214255621))))) (node (node (node (node (node (lf 1597573) (lf 12885991488) (lf 1597573) (lf 1597573)) (lf 101716705222823) (lf 127008023044291) (lf 495453140528185382)) (node (node (lf 139273) (lf 12215001142) (lf 139273) (lf 139273)) (lf 35737416622121) (lf 6376005711) (lf 139104396091597)) (node (node (lf 7969822190145161576596) (lf 15704948842) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34088887476250) (lf 48384350666774) (lf 9445818464107210014896)) (node (node (lf 123705863954589) (lf 139652339056726) (lf 123705863954589) (lf 123705863954589)) (lf 7084410014100092207262) (lf 53332690034767) (lf 3211529))) (node (node (node (lf 1613957) (lf 16107217008) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 128106595131529) (lf 7584161865)) (node (node (lf 1237139) (lf 1867921) (lf 1237139) (lf 1237139)) (lf 103916265447589) (lf 16040714439) (lf 69826572574767)) (node (node (lf 120409073868947) (lf 139650191573046) (lf 120409073868947) (lf 120409073868947)) (lf 106115557187741) (lf 123709622509781) (lf 139104060407996)) (node (node (lf 93469629776035) (lf 17047519358) (lf 93469629776035) (lf 93469629776035)) (lf 106115691323553) (lf 123710025195679) (lf 3277077))) (node (node (node (lf 7379454313395251101828) (lf 12483354682) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11611234469) (lf 129207314784459) (lf 1080992019110232232)) (node (node (lf 47830433718291) (lf 14228324376) (lf 47830433718291) (lf 47830433718291)) (lf 104465954168998) (lf 132506252353743) (lf 140203907735727)) (node (node (lf 14832345237) (lf 123158187999296) (lf 14832345237) (lf 14832345237)) (lf 9298023808193998979228) (lf 52232909840411) (lf 2105473)) (node (lf 25841275035683) (lf 13624729795) (lf 9371950412022486253726) (lf 3350935))) (node (node (node (lf 253969) (lf 15436144742) (lf 253969) (lf 253969)) (lf 4228243495) (lf 7315497029) (lf 130857655943338)) (node (node (lf 6715326495144419672198) (lf 117659019165736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106115288719541) (lf 1794195) (lf 62129856946225)) (node (node (lf 14966579355) (lf 14363033686) (lf 14966579355) (lf 14966579355)) (lf 106115691405495) (lf 139103322218715) (lf 141304358772929)) (node (lf 127005338427555) (lf 8412670170696942895236) (lf 9445746397715736690848) (lf 1105925)))) (node (node (node (node (lf 1335443) (lf 14362001413) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 130857454854342)) (node (node (lf 1187977) (lf 12886089792) (lf 1187977) (lf 1187977)) (lf 62125695672361) (lf 7449731147) (lf 8855504637150434525356)) (node (node (lf 1269787) (lf 102266795671606) (lf 1269787) (lf 1269787)) (lf 105016045559963) (lf 122609976533143) (lf 9445818463007429755056)) (node (node (lf 123708011454621) (lf 16913219674) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588483047582) (lf 69825498701911) (lf 3244301))) (node (node (node (lf 581639) (lf 17046741118) (lf 581639) (lf 581639)) (lf 129205167022243) (lf 8560262138234951729288) (lf 132506789404901)) (node (node (lf 99516071190675) (lf 15704662122) (lf 99516071190675) (lf 99516071190675)) (lf 103366442524836) (lf 62127843434569) (lf 69826438324303)) (node (node (lf 1286173) (lf 117660227125306) (lf 1286173) (lf 1286173)) (lf 139100906021045) (lf 123709622509721) (lf 70377267904574)) (node (node (lf 125905424130211) (lf 139653412798566) (lf 125905424130211) (lf 125905424130211)) (lf 141300197728417) (lf 140202833862863) (lf 3277083))) (node (node (node (lf 368669) (lf 13422878792) (lf 368669) (lf 368669)) (lf 12685025453) (lf 981897982156300482) (lf 61030211084331)) (node (node (lf 47830836371475) (lf 15302066200) (lf 47830836371475) (lf 47830836371475)) (lf 104465886920854) (lf 132506252353737) (lf 140203773485263)) (node (node (lf 4228128799) (lf 131954281152576) (lf 4228128799) (lf 4228128799)) (lf 35738356244511) (lf 14832853195) (lf 70927023743073)) (node (lf 56628003282983) (lf 42336097181763) (lf 4722803383716721393696) (lf 3227975))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702699) (lf 13758980293) (lf 132507057873125)) (node (node (lf 18143619768329) (lf 16912810024) (lf 18143619768329) (lf 18143619768329)) (lf 106115288719513) (lf 14564368533) (lf 4722875450107657584688)) (node (node (lf 8191210140627843104918) (lf 15436775526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691372719) (lf 139103053766813) (lf 141303419248833)) (node (lf 8486285992611741450374) (lf 56629748359235) (lf 128108474179749) (lf 1187973)))) (node (node (node (node (lf 1089541) (lf 15033475168) (lf 1089541) (lf 1089541)) (lf 1400875) (lf 3837319128084159971336) (lf 130857387475110)) (node (node (lf 1204243) (lf 1736849) (lf 1204243) (lf 1204243)) (lf 132503030833321) (lf 14027448523) (lf 62129856929895)) (node (node (lf 10404368998033204142098) (lf 117659958689846) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855787295844155546) (lf 6510288983) (lf 860217)) (node (node (lf 8265006124671624773776) (lf 128657893703776) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356162593) (lf 69825364451415) (lf 3211535))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 1417261) (lf 58829979623499) (lf 132506789404841)) (node (node (lf 117108525703317) (lf 2064529) (lf 117108525703317) (lf 117108525703317)) (lf 1499191) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 6241394717) (lf 128655343566906) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 123709622395033) (lf 141304358887615)) (node (node (lf 99517413531813) (lf 16913399920) (lf 99517413531813) (lf 99517413531813)) (lf 9445602264933595480224) (lf 140202699612367) (lf 3195173))) (node (node (node (lf 1679505) (lf 14362402902) (lf 1679505) (lf 1679505)) (lf 15906349229) (lf 1679437) (lf 60480388161578)) (node (node (lf 84023517546408279781031942) (lf 16912678936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4362543159) (lf 1761493) (lf 9372026984762366017742)) (node (node (lf 6375596055) (lf 117661166649416) (lf 6375596055) (lf 6375596055)) (lf 69823350956063) (lf 14967070875) (lf 8657969217)) (node (lf 56628540203047) (lf 125907840311491) (lf 123710025179297) (lf 3211601))) (node (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 11745452199) (lf 14832771277) (lf 139104127639781)) (node (node (lf 3246879176145877762056) (lf 12886376512) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 101716973658265) (lf 121510599237829) (lf 141303419363561)) (node (node (lf 53330676293663) (lf 17047388286) (lf 53330676293663) (lf 53330676293663)) (lf 140200686117023) (lf 139103322218701) (lf 1157563658807279808)) (node (lf 1384489) (lf 56630687883331) (lf 127558718357668) (lf 11275378728)))) (node (node (node (node (lf 565253) (lf 15436128358) (lf 565253) (lf 565253)) (lf 10994736874783114616866) (lf 110514274869385) (lf 62129454243881)) (node (node (lf 10134659219) (lf 14630920282) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 13893198023) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026797) (lf 6510288969) (lf 140754468831452)) (node (node (lf 2886000675) (lf 15436906598) (lf 2886000675) (lf 2886000675)) (lf 4722659249834531618848) (lf 69825364418639) (lf 3326223))) (node (node (node (lf 79791760533807327459983364) (lf 1474567) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315267629) (lf 113813212455107) (lf 128108474212521)) (node (node (lf 7822122132367603810436) (lf 12080840728) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015777091751) (lf 101553901350691461298487312) (lf 140203907735783)) (node (node (lf 14832345243) (lf 109964048269376) (lf 14832345243) (lf 14832345243)) (lf 139100905971885) (lf 1008925627905540248) (lf 140754603065534)) (node (lf 6641602578041397330052) (lf 4765294659) (lf 9371954918371161194702) (lf 3309867))) (node (node (node (lf 1417373) (lf 15033491552) (lf 1417373) (lf 1417373)) (lf 3288719399) (lf 7315497035) (lf 130857723322570)) (node (node (lf 118209782161559) (lf 102265856147496) (lf 118209782161559) (lf 118209782161559)) (lf 35737953443865) (lf 1794263) (lf 9372026984762097385646)) (node (node (lf 12819112095) (lf 128656283091016) (lf 12819112095) (lf 12819112095)) (lf 69823216705567) (lf 53332555817037) (lf 141304359002337)) (node (lf 100617059377319) (lf 125908377215173) (lf 9445746397716005191888) (lf 3342703))) (node (node (node (lf 1695903) (lf 11275477032) (lf 1695903) (lf 1695903)) (lf 16040452263) (lf 15906611405) (lf 139104127639725)) (node (node (lf 119309428007063) (lf 14631207002) (lf 119309428007063) (lf 119309428007063)) (lf 864792845361676440) (lf 1761367) (lf 132507057660081)) (node (node (lf 53330676293657) (lf 126458199326806) (lf 53330676293657) (lf 53330676293657)) (lf 140200551866543) (lf 8265136760400524181660) (lf 3219847)) (node (lf 3837174995301750325256) (lf 118211393167559) (lf 61029808136231) (lf 12214902838))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c03a80570bfa1b7c595857f165b1d7c2f34b2b8dc217f42758b2b09e217cc2fc86470376220a595c095011e0f7c21583c9106a01d426b840e9647145c59146e18d2a13ac44f8af5012a024437086b911762ca459388a296531da42f34b278b121d2c39646e18d021a5444f809501261b8431786bf0e1e22ec3a38769164b228c564c5890e591b8634084eb15ea0254049809100e6014c03a80570dc21d742f3870f0afe186431d889315922c8e26b889a9643226c2938896963f06ec31985f6963b0d443974b1b801e004c27444eb962213aa58cc2bb13b20ae23ccc79900dd2b2634a86bf15912c5e1fa8506962b18844f04b138c5e17ca504c2e305ba223c4438a0911052c4645b8b0f8ae6225a275c05300ae13ac2bf4b0d91060bd44474aa395de22cc3ae873d0d7e2a8a585c58515a12c263408abe96031dac5804b078d521cb2582c6810e152c0e1ad873096032bbc4594a0b8c32188431388ab141622ca57fc76115012bf62c2850495f710ac4494af98ad6225a57bc2b1056a06ec17e4af5916e2b9444b807500e215ac2b985c095e70d243984af18d2e1802577c7550972147c2e64aed863a19a43904aeb95d20e72573c34915ce1bb2574c34915cf1a5439f4ae589ae225a571c52315ad2b8617d80b905f92b7e34f872c95bb07443014adb89721732504c0930122282256cc10b10f52b5e0bf85ce95ab0a4c0ff4ad380e2014c054812a95a303342824acf85261bb2566c6990e5920963a9882495970c743934ac993c222aa563c1e90c2d2b160f486149587159c3914ac182fe29b255fc75d0e412af63ae871e95771aa43004ab989721baa55bc75b09721bc255ac6a90c052ace0668aae956315743934aaf86960aea556c0ab05651df63f2877c955705f43c6c78d00dd2aa63548a0c954f05fc2e84aa5838a180a505c09501261d74505478b8f1601423bdc34906251de63bd8778954722ac550c3f50a052a7e1b983b8953b086410e854b0a92044408a843b086e278a54dc3c308de0fa2161c1a105860aca51ac76b153228a43438a3495331c8c390857d149129762668a5c94530cf45144a9788f211d42f94a9585da0b1a548ca91152715dc345871e952328e438f87210af228a2547c9f7089d1a4e23f80650af21a4a546c47b07c52a2e23d83e8950f1b0c3864a8395061a2c3468a8695132a0c3448687150f27ac0328a85867a1c8a541c71f0e420cec4f5c56f13d52a061b9874094df14dc2f34a6986720ac2531c4010c1d298631a8610948b076c16545a98b520ffc2884a2d87be13f2515c25300c928361a9872e905b071416548258b1e1fd61a987308f870a4c100443f94c210fa1b1c06f06c61e6c3ee87c2887f283406687fd01861fd4402843f105a0dcc531443f900a1fac3f380171032202c3fc8829145e0b9c19c834906de0dc416582b1055e020c05d80b3034206f4522801500ca20541eb868b0af610fc26084808feb283406687fd14d228b440c880b0ff220a43fa87eb002e29bc40a8573104a28aa53fc59714eb0d4439848258ed229d4314882494df006c00c8a6e94fb1a2453dc33f0e4129c61a0833f14e129e630d89e094ef06ec31e866f0be929d6171801d0036006410080f7052605fc412876910291226243848894e70bcc51f4a718d0e0192537c17f01ed1e7e19282ae8f0701bc3c1879e94db12e42e84a6b89721062534c51d1419299e194872294cb1a0c0324a63945e1fe2530c2e505c61fd43fc880505a2206441481bb06720aba52fc3df0be52976341870e94931a1c5244a5b86e628ba52cc3670591295e0f1861094ab0df418a4a538b1e1cc2528c5bb149f1b4c39e4a4d8806183a525c27d01051226244872c94931a240324a478e6212543974a458b1e1d2c3984a4386721c8a520c5970e6128fe14d83b8947b0cbc18a4a3b8c36180a515c7230e3e0cfc1a08a2a94731a340324a378d7e1cfa51ac57b0e3d28ce1b689dc94631d2c2c48730945f0b9c1644a2d8fd6005c40c880b0ff220a417481bb055e0cfc1a0806507c21a2c2fc4a2b8d160192514c33b00c9289e17482ca944b1d2434f872e944706ec510c3df0bed287e1f98600943b1d3439747bb8fc21eea50dc7610e3d28661ef8432942f19dc39047cf8fc21f3a50ac6a90e5d284e2b9868114231da438f4a0f8b2a0fe42814a0985ce2822506c80f09ae202a505c6bf0e19282619c83ba940f1d84502c3390e41280e23d806494030f8427c82b5066e0cd403249f788e227da4ffc5f70bea11f4342806493fb17dc2fa847d07c527e625389f893f708bc33349f98502020a4fbc4730e3d27d636289f38eba1cf24ecc0d301a227624f8c6970dd527be06682ba93db074415c49eb8ada01924f4c33313bd1e5e330866704ae11cc032478d8f2e1dfe028877f0f19279e34b86028ef31de400049e5889a19924f1c00100a21de43f1878a93c30fd430049df8cfe19f403249dd864a0c524edc35b0e5d27660ea81d713af0004037877d0fca1e5a4eac79700dd274e1e1865e93a3077430a49cf83c618524e4c9050c3624224e2c9c3138a27240dd8911139b0b8446e49cb92de186c4b949c9938a0b6c16b81bb11c1271e4e3897b0a3e255a4e3c5170a3225624e2c2d1055e270e47982d711ed27064cf861b134526fe4be8517132526f64b3851712d5) (q (ReplayFast.packedGroup 6 0x52408c81110a520f6406884e9073201c42548358ffe2112415c82b108d20ce40b8840902720bc41e47ed904620e23f4c80910691f9e3fd88328fcb1fcc3f347e1903e1f923eec81b0fc11f6e3fb87dc8f8f200c3ed47b990261f1a041c7ef01051ede3f787b88f571fb43db4031804200c200bc0170f55011e01080468087008402140458042011201fc087007d00f6043803c807f00a401f403d805200f2041c7e90105003600680828017002c04140098012020a00ac86f0029214e42b8014909f214c00a484b90960052422c8450029211e43980149083217c00a483d90ee005241cc86b002920d642780149067210400a47e7907200523f2c86700291f8643180148fbb20f400a47db908e00523e3c85b00291ee641a80148f6f20cc00a407980f2005203bc077002900de01b8014806b00d400a4031806200523d5c7e7002901ee03d8014806700cc00a40518f8e0142037c7db00dd1e463ee87908f031f743c040018fc200023d2c7e10f711e8e3f087aa8f3b1f843d247898fc21e223cdc7e50f6d1e4e3f287a280df1e7403747918f3601ba028c79300a11e3e3c780508f031e4402840018f020002500c0271401276601589d895c71d645714a898ed62a22538c68114e12aa63a68aa887f71a5c53c438b8c620e2a0d5c2ef168506060448180830b02240c241838112060a056c01b0159007600e81aa81af00ac06b40d5805603520ecc02d03b10f4601783fa803f007c1e844bb811a12ea01fc019007d00f600c803c897f023425f44bd811a12f25b2c2f316c92d0604a8b40951b009c5464a8b804e2a2a207c037081d102e01b840a881b00dc20643e7804e0f9a023c031008d134604a84d089ab025426a44d3812a134a05ec023017902fe01180be8183008c060429f81260a7a14ec09305390a8e04982a2854b024c15241938122064a021c031008506660488198808b00c40224195812206524fcc03713f1039e01980e681d300cc07441f3806a07ca0f6c03503d903ae01980ea87c7009c1f142a181260a820e1c0250385065e048819683e300d40f841f5806a07d20f7c03503dd0fa601383e887cb009c1f241c1804a07020dfc025037d2db60488b6c967711bc59d4a9b804e2a6a5dcc1ad036e08ca5dbc51d15a12ed64b88bb38d321cba5d8c4090c2d2ebe1fa8b2a975b112c32f4bab8e0e12743874ba986921cba5d3c44b0d96197a5d2c3c10c292e8e020810c9743165c3964b9f8d0225d25cec1b90be92e6e10b865697330f742fd4b978cf2197c23785f2972b059c18a46758ce619d40324b938cd21bb25c8c22706251e563ca806e971f092c1194b8d8b5e1d0a5c5c5ab0e812e2620b8419077e0f425c3c26b04d20ae25c2c58915991df63be800084c3098412f82b88f971f943e54b83834a0c4a5c0c3eb0c1d2dfe123831296fb1b243a24b7b8d2a1d125bcc27706352dde0ea860296eb160c566897096e713242f04b71845e0c4a5b7c3eb16d12db60ad813903292dae4f0895496d312b42154b678ede133c3864b6583761e7a5b1c3dd0be51e5e18d8313027a1e5a5b0c6690de129963428a6496bf078c1634b5d86b60c1a5adc9db0e5e2d661a8891096af07a41674b5580c2017c347438b880218521c4c38b00fa0e225a9c0cd0a36141a5a8c27b04652d3e2be857b00c92d362bb857900c92d2e2c685d1090a140a5a4c3ab07420b1a5a3c06100c60d0a5a2c2b3055e051405f4b4386e2036c16449fd93fa009c2fb4b4188f2134259fc34b0571292e01a8a4a967b1b1c1bf873e8fc7093c1a144518ab60f2c22847958fc61e5259dc3c308a129c640d8a7112051eb603780d50f361f743d64b398186141a59bc37d059d2cd614986f095f7025404783eb07ea2bea599c6c90e792cc6149839c965f158c44b4b2d8d522b72594c56b116d2c9645b8af995f2014a588c34907392c1634b88ae80a7014c4534adb8eba1afc39e43d3812a023c41a8075086210cc1e9840e95a7145456d405380a622da551c03b03f91b8601d841489d700ec1e6841480a713ac44f8af5012a024437087470e3a014c4598b290eba1dac45188bb111e1624569873080a72c445518893160a22ec275889f00a6015c451857f143218c459288aa960b13ac44f8af5012a0244047805300ae2cb4451857f07be10ac1f584d711362c062c285170a052a8e275889f15ea0254048805300ae15745808b2d114615fc28f8aa296031b8c370889f0aba2c0458888a295a70d241a8888b15a60c52580c8bb0b92162458087748dc31b84275889f15ea0254048805300ae15742f388a30afe2c144598b2f14322cc44494a19812a023c50c4b05812a024c5824b2f965e22ac3188893012a02442f388a316631cf445d858915dd2cbe04a80910bce228c39e88bb164b1a7c591c75515911b8637088b30d2a13ac57a80950122023c039805300ea015c59186690e3219dc2f386dd0db6228c2bf8b2f164a224c3188432964b1d545924b2f8eaa0f7c4498b2594162ae2591c6e111661a5444f8b2311762c9444b4b2b8b2e140a592c7490ae62c92591c4eb00ae014c048809515ea2cb42bf88a316462cac455889f0aba2cbc2f9863111262a8e26b8aa2965f13ac02b80530122025457a8b2d09e215fa551c091012a2cb4451889b0b0a2a8a595c6e109d62bd404a809100e6) (ReplayFast.packedGroup 6 0x1d5c6828d030ff6008c01282b3056a0c741cc839b052605fc3fb82f70fe53416003800500061fec67488070ffe0d2c3e3882b00460094644c32f056900863fd8ce9100e1ffc0118007000a000c012802106961f1c15a832f1055020e2d780828043340c0108ce9100e1d646444d0399d2201c16b87fe80431ffc15d80c30ff633a440380230042001c0028003004a0ad418e839b02e204143f2817f1913205c003800500063222680c29309721bba67fc37f062508ee11d83988ea71d4c2c487f499fb18dc30844b7896e00f266ac0c319aa041267dc2770cc133e6116837f0635167e2cf83f10a0533de2c28bb699eb09ec18d46af8d5e1e52679c027004a18642fb4cf181920aea677c027004a18f42fd47c18b121cc42a58349021e0c523c0c7810f8133b6003800500061f9a675c0d30a0933a6003800500063396672882a991332244154ce599ca1f9a673c1d10b860ae2672c023004a0ce415a45c385a2170c3fd4ce3864a0c4a670c5830e89098613086ee95a716145694135873a04d41cc4cdf8ebe1cf266ec7610e41336e3b6872299b30d4c15c4cd78b5e27d2041c5b1010533560b8839a99a7183c668c6150d8607b2667c69f0dd9214e1498852999b0fd45784ccb821a04240ae8196999310bc6338432833306640c985d702be1d02663c75b15a5331633d867900c9330e1fa86250c0933061fa8b52997f0f2424c840e997b0fdc1fc89d699770cfc1a0806494071c8438f833f0682280a515c7210e3e17d40a48a2a99730f042074cb7862a092418d4cb5862a0c6413c8b8e996706ec2fa4cb1852618a4377416182c2064a657c37d062532b60dd867b0cf20abc159814500c932ae451800b001220ca654c5bb194f1b4c3a24ca58576099c15e43ed87da141a651c00b001a00ca650c3e11625327e0468087083222422cdc59b0e5932762cb897c993713342f44c9985321c2a64bc7690e4532561e3849f0815324e2bc8722990b178c2f4849b09a52f665ec857919093246046808b0ddd323e0488095164a1792646c35d19171a9c3974a398d1628e263fcc7f190f19dc01280270bf1320e6438c829913008c013880d0ae613f2643c091012a2bd42f44c8597b2305419d8b4c9907024404a85e6990300bc015850698ff285c19e884098fb124420b4c7b851e1bc263cc79b0c5a00745e54c7784c609a40ff4acb8aba2b2a63ac2df02fe0e72639c90511e60d6c5124c718396180a637c3c308de0f92636c63114bd31ae1fa8412896f1e243c74467896e119c3754c29835230a2634c3ed0a05316e62d8182896302342584c6789321352632c66f0be5318e2fc88470cc9318631786810be931762b08c5c98bf145409bc4b915a604dc2e844b5896a19ac3754c5d8222152a0c0c18118b71e443d94c598ba2118c2e74c578276028405e4c0b882e302c20c4be3805e00a45f1884c98ab18c45264c538cee1c9a628c6770bf1313e04680890ba531363538be498970d7c1ae89d4989311b42684c4782fe0e6a0a9c8830012003400587e6822f054c04d8116988b05540a780f49887002c3ed4c4185321c3a00dc01b003210fc0794c3f87be17ea61ec4930a0530ee484869f120930e64838699121130de39187210d1a27aa61ac663120d30ce4cc8699132d30c60d28230985f254c1a58926985b021c04582009857098c13481f898530f342fc4c278d3e252a612c9a30d322682611c161076d308600680090069307e01d81fe983b19ec2fc4c1b8076106260cc62f0be9305e4578acd11652f765ec856d0ade2f7260ac9df0e41304e358872e98231a644ed4c0f8d3e276a606ca7511ed302e1df83d0981312e4603c6990dd5301645488650f19300e0e781cb13ad12ce2af84b30b9930062fb85f304aa06fa5ffc6810e092ff654b84d097f70a4c1cc4bf981be0b225fbc20103fe06740ec4bf58526212a547c677151e2d3c38f4a8f8d1a1c8412982490bf2198433283d909462a3a5f9ca9d06092fc61ad89ec97df0d6c15d4bed894e102a5f5c699164d2fa63148be785262ada5f2c2890ddd278e1a88a52822b04544f14be38972105a5f0c08d011217425efcbd90afa15ec5eec9df14521c825edc99312fa16144c5489f913e0034004800b0f712f6638f8723067a277a5ebc1810f021eca5eac8ff0b0a23f25e9c58512cd264647b82e111b5262646d82db11e525e64c889791312165c4bd49798b12163c4bc4991933a261c2c28990844308843314797845e1e5a258c4b709621e325e8c0bb066e0ac25e7cbcf11ba0b944604bcf85ba0b6c45e4bcd82ce04aa5e5c2e5007608025e4c16103292f1e5328065178b0f842fc4bc384f609fc0d34bc183ce185a5dfc22f0cea1982427c0810942199c427823096b312942074a9196b22a425dec35106b624425acc73116062d625ddc6970ca92a4649487f5121d170e0128023056516fe2e1807f0b7d256637b86fb0cbd21de0b580e890e721cc28f8525119921ce4ac8523118921be1ed842a808f023c023486b9326148c46748679196033448c486390c625ec28e88cc90c7145c29188c88843184430b84210c91217e480851711f9216e01b80350c2d211e0d1884690af0acc15882530381214e1a582d30731213e32f824b0ccd212e0bf82df073d211e12381be908b0d2c16989ec90831db45484015904e))) (q (q (ReplayFast.packedGroup 6 0x35062fe8095011e01d430c86211a82224a597c58f114601c403980750b2e227c0488583012a2cbc2f044bd897a17426a0c431197210ca69fc7470e96320c45149dd86ce34f409d89dc9a7b0b9c1584d3b865e0c4a69cc7490e5934de1658059059134d611786649a5b0acc15781451a5934ce1578d3186560cb40324d2f85660abc2fa85f7028a11f4696c25700c91f7e3c187de8a37146c5504d2b89ce139441a4d2988fe05240324d279a4615e45a68a491a4b0cc43904d238e461c7c1998a489a43277c1a087229a3f07843084d1d8ec2294468c8d130b7a346e1bb87409a331d8468bc6d51a2b0dd439f4d13910e002c004800d106934463b5829b0e1d343e4a8874d137534364a8893b167e2492685c0b905613426267876f0bd1341e308860f07fa07a401b4d05816602ec0954877814e21da3f2c87b0016003400487e49a070b1c165816901d132fe2198cbf085d33ee34b890699e71d0443b82ce99df236c48288f311ee33b642288f499d310945464ce78566028c5a24a0385221e32001c003140532ee0018cba9947000c6514a39800628e2662c003198930560018c1497bf000c5ef4cad800632b2515c003145530de0018c3697bb000c5ee4c21800630825e3c003178d2a3e0018a8e977f000c5df479780061e5a03cc00300f101de00180768067000c019407b800601ea01ac003006900de001803690b7000c42d4b4f80062d3a532c00314c92d360018b4c8ceb000c33a4b4580062d1254cc00315311a4e00186929493000c5244a35800628d2541c0031505210600188409453000c5144a8980062a224f5c00313d527fe00189fe80cb000c03249df8006277a4f4c00313d1321e23e83e4985714d40824c1188de113a5f3c24f05412f6609e812894e315cc508477b800600d40198be70596000c538876110261d1c5ec801500ee01e441a877b0f8e0e446158c8719ca304440986610d2a276a672c2470461321e19c8be7055d304660887ec98572f9c19c82af00062f9c5ec833900f21edc12a82b10fba06ec51c829f02820ec23bdcbe714e21d84409876d10661d1c5ec801506721e7c158800300ee1edc3bd8727028e30ac1a48a530e6220442c484df0f7130ae0018a3d062604ac12389ea8ef720bc3bd86990fd92f9e0018a710eda20cc3b088130e8e2f6400a833900f20bd417383a5106a30ac3e38be706261c9c4178b8e97cf000c51e874700ee1edc5f3813f02560c4c4f58247056930ae0018035006e0d6c4ed8a250d2a185c3f04be7800601dc0a380bf0ad61ee40958589147a2c0c3e34bcd817220f2538c00306721edc53880030f6e017c5e68a4294e329c43904bd986721dac5ec86890e412f663b583390e46000c3db8bcd969e20f2538ca390fb920be33b87dc905b0e9451e481b8006206a3bdc00300f22e3c3bd872e904f163c2e648238ebe1c7a248c5070922141240fc1cf1856180a40dc76d17b103c606680f08007000c40d48178d921cfa406c75d0e7d20260b180e8900f165c56648038c6e295a3fdc3f50b871614281450d81ca0b3a096c12d03dd05461188660825b09fc67d408386921d1202ec0c31059016e2cb8504804f0df439f40258eba1d02011c6cf0b6e1d12010c14f02a21cc2003c2ef01be2962002c37d0e89000e0038005000620ac0118027004a008441386810bf100863a38021000e001400187570e921d5441c882f102e2bfc1b980830b6216ac39f827f058e0b3c17780e880b309f40f74023800e0014001882b00460d246818ce7103e009401385f7000e0014001862f002a1fec3ed85c300420164417837317f6201a02cc007000a000c673881f004a009c2fb8c871046008c1a4862f17660052011c027004a339c40f85f90cd217dc0038005000618bc00a87fb0fb633cc0118695000e001400186ed0526339441c4023800e0014001882b19ce207c01280270bee18c402d8059100617e43348809000e0014001862f002a1fec3ed8cf30046321c411812d19da0174159412d8e8a1cfc0418761102e2f9c403405d800e00140018015004220bc676869905ce33ba02dc021000e02040f58617059e1434205405980b2009c0128ce7103e17e42fb86310c5e1fec02d8007000a017418d8315025a1a441198329065e020413b861714e2102a096c007000a000c6824059804e0094673881f0bf217dc3178007000a000c3fd87db19e62f346748745105e01646828669000e0014001801500b6017441186910d320ca43768293100d01660018059025a13644064cef963a201a674c0050006001c011802519dd2f3602c80030aae2f32673c027004a339c33485f899cf001c00280030ff61f6c6798ce9100e339c00a82930dda1a5c3f68d05990e20aa681c007000a000c0118025063a33be15a87e699cf001c0028003004e00942fc8681105529c601082c7059e037c17f47ff8eca1ffa3fdc007000a000c3fd87e68fff0dcc39f47fb8042008c01287f785d20aca3f9c26704be0e623f7c2e9058d00863f78023000e001400180250ff60084413881b056a1fcc3fb8cef14e220aa3f9c007000a000c40d8021104e34143ff802510561a0460c8ce70fc100863f98817000e00140018ce9100e1d5c68287ff0042340c3fd8023004a0acc15a831d05760e6414987f705ee1f9406688110a4e20323f9cce9100e) (ReplayFast.packedGroup 6 0x35e46ad887e9107033c02b841107c60f0431381c711461f7c447875b09721bac34a86970c1e22aa3efc8b70fbe220c57c8d4c8fbf22ec3ef88bb038e228c3a58883116e225c19c80530e4a1dac45988a70672314c0e388a3115e35946bd889a8fbf071c451874b0cd2359c6bb88b3115e12e43138c06826f071c45186691ace22cc25c87550dd5033e06788a7038e228c02a80570be619a46b38d77116622bc34887550c4e04dc4558d71163e2bd443f4137914e033c2f98d671166189c0e388a30eaa12e46bb88af0cd227c2067c1c70fbe226c30c8411114e01cc03880751ade18cc31788b31aea17b409b88af161a22ec067853902a635f645381b509ba136c3db4b0d80ea015c36486610cbe068c5864d3f8796113a09bc87f00e601c403a8153038e228c3aa889b114e01cc0388075036a35e4336866b116e35ec45d81370b0a34fc44f4137838e228c3aa84b90a2a20c404287eb15de04dc2e8855d0f163534447817719621a7434d87949af7163c5664d79838e228c3aa8af5116d35d630c8d6f114e18cc43f862f1166071c451875500aa015c2fc86691aee22bc348888315eb071c45184b90dd62cd46048695111e22ec6a6876115ea1cf26b7c7df1136186445388ab1ade22cc6ba8ccd115e17e46bbc8a70cee22da6bacd6f00ea01cc03888a70822191c0dd81529ae70df41634d7180e601c403a81529adf01cc038807502a61f7c44d88ab038e228c4538d6700e601c403a85f9036a34fc44f8585038e228c6b6c515154135ae28a8d638b1e2a823efcd6311661f7c4414d6981be0bac16547df914e359c2fc81b50fbd02f600780bc9acf229c34088b69ac7358c33488a700e601c403a85f90fbe06d40a945938b261a9469c4d65964a286c45d81c7114601cc0388075115e2b342c484df113d358e0e388a30eaa12e4592861900e601c403a86eb0de222dc34a8d631aca22bc34c88bb1a9a054a6b2c8a700e6015433b866118a617e40d183290461358e4538695111e0a4c43f863311561a5c45786770cc217e40d187de9ac306842fb4c098c5630226afc0b91abb0bdc1594d5b914e18cc03a84dd09ae1edc20589d09ab306ec17982ae847b090411e81f89aaf145c57e4d55834607023c0c32f0e4d0c8e3c083229aa708bc3304d5181720ad26a7c1db058d2e8e17b853501722e8a6a6c7611485352e00781a116891f7e27184e10f6d032606480f48d6b1f7c35a4d498ec21c8a54ac3731529298635f8a6088d311a423285d29a8f0b1c6a2c1a10381350e3b9870a9a7f139c27287b6991f19c438f41c7838e22da61ec63310fd280e1458a029643069418d4b0f85da2d7a24ac49518792bce0da82b4941718ac3e1c03b05be1f0a243c487092a1baa0e3c09501222c3c0e387470ed21d7c57985830bc2282c5904c838d322c72505c1c70e8e1d7c3b48af3117601cc03880750b2e323c44f41c7914e071c45d8d3f012a024458785e50b061a0433b88b3115e28263a48acc90f71d3453a41c7961e1c8c4538d451a7e0c740e38b0f0cd2025404885e50b06320c28986811166225c299853110f6224c5048a0b1a8e223c26d8ad10a0a221c061837316ae350a6a3c75715a2140c573888707d60a4c43f89cf8c66273a573cae7073135160e38b0f012a02442f28583190622ac1e988930a62225a69fcb0f0e3d323e26c8896965f0d4c4f74b298d322832579c76d111e22ec58788b300e601c403a88a715e60d444458acd115e314c1978152961b0f2c22784e70f6d2bee3148ace95e71cc445d4ad98566027c5a24a198ebe1c8a373c6690dce1c9c18e83988efb0b3c10582c880a715ac02945cb99620a4c2e5839e8b8f049c18c43d38a322a82133c0ab01ed071e44d85ab191d033e1e988ab019e146444b8893114e18c450c40cf8b8e224c0678b2f18d1033e5978afb0c3234fc59480c307a622ac453863310fe2b64586862f1166171c449807300e201d406781530f76221c06188310fd61df443d80c7007600040e38bf70526223c5798a2e819f34fc2e3889307a622ac57d88a70c5e22cc2cf86191652030c319887f15b22c344438831010a033c13388830efa21ec065803b0f32071e14481c703fd1df6048808f05d6042a067c0c3106202440478085018e033c43d879902161a9c177873306aa223a133cb2901860f4c4558afb114e18cc43f8ad910621fac3be87a904cd2b66048808f15b1099e69f85c711260f4c4558afb114e18bc459859f161a18cc43f8619165220c40428d45019600ec3cc86a705121ccc13381fe9a8b221c0618091011e21ec06a810b02aa05341778b31111d2c361e988ab15f6229c31788b30c6621fc59480c30b8e224c69f88310122023c04287eb019a034c068887b02162c345978c690b3e35144eb4b0d85b6072466c8b0c9a8b0d84353873295f7171c4498897114e220c57d85f30bea0f640da8d4389ba1eda57dc8a7112e22dc69f86770d0222bc4598d4315f62b32594c8971a8a2ca40294d4595f614126a1c55d00a6158c451858f15dd3506172803b01e5171e2e388a695b30b441728ad895f7025404885830b1e178445145c787a622ac3188a19112d0f4e27f8d41165e171c4538aa11126225c2fe84ff07a618ec1ef88b315f61a7c30045c78e5213fc04a809100e201d428b8897114613642e380530bc1)) (q (ReplayFast.packedGroup 6 0x18440f580749b9b093414f4dcb8932102a6e4c1b50565371e0f58383058d1ac636986d5117514e63bb873c8213011c29c81088bbb011c08481030bba14e2357c6b10d5d371605a82b09b87078c1654dc18a6e35a406f8bf9035616a402b4dbf866e0cd40324b9186622e426dec57314312e2e3af8b8a9b770ba46964db99b6e230c16b88c09b6f0b8c16e891082c317a40b085de9a07340c0ed80349b6b2a646d18db38e421c7c2bd8cba9b63069c1578daf849208d26d6c383182d36a63ad8da89b5706bc2fb4da9852631d26d3c1ad055d3696391871f1b471a1c65d4bed8c222fb430a4da1836a17e26c5c4d71b1626126cfc4f505693676021842a9b3708ac0054d998ae6208a679c3490696245c16382e905d6239c4648cf305261d7c425897a9b2f0d445184d9583620cfc15a4d93834a08d40408bc31b23185c30886310815363e36a873e9b1b07a40ed86469b17135c26e84db102225f447e81b5178b362c19f83411789362e15a8d8709e628e43934d89863205940954d8781760ad26c2c63100e913c62fc83e109e2360e3938d8186660cc40324d7f8e461c7c1998a389a5310dc3c64bc580ca28e45e24d239a462a641988b4e9a471d746914ae1855e2b8415a4d278ed2349a653c5af194d09062cb83d28477090411d498985a20acc4c4405380a634a2696c0531a5934ce0298d329a4f014c6934d2380a6348a697c0531a5d206e029881a8007014c0014cbb80a632ea51cc053147133160298cc4982b014c60a4bdf80a62f7a63fc05318fd32b60298cac9457014c5154c3780a630da5eec05317b92f1e0298bc6951f014c5474bbf80a62efa3cbc0530f2d002e029800a8013014c004400d80a600325a7c053169d29960298a64969b014c5a6467580a619d254cc05315311a4e02986929493014c5244a3580a628d2541c0531505210602988409453014c5144a8980a62a224f5c05313d528060298a0093ff014c4ff404380a6010a022c053008927e602989f880cb014c03249df80a6277a4f4c05313d135f620086129af7263c52089ba9af3146458b4d7784aa0ad26bac73f11260b3a6b8c053037632cc2fb847d1a5935be4dc8353129d34c60298d309acf02d417a82b09acb014c4ef86609ab7014c1998331061e01944f584470ab5310e029800d188534860298cbb0d022d8a44bc0530596185444b8610972b05b45ca4cfb84fe07b2672c0530ae215d403247338ea20d4c3994cbd8cca197c13d82309963014c0058009001a1f1a58cc34b05ae2c62651c27904613286029856d0ade32ec60a4c4980a6348438f4c3d893e0f1c2274c318026112411940e381c60b3a610c01101d1305e36a8744980f178c2f2852d09a5274e0b189d2980b18bc3084c038c6218425e5c6a9120d2cbe2d78b258d8a1cf2586c6410e1d0eee14c83ba960b125c6244af586a223da572c1770961298e0f58610949705a41c349d3814a04a245dc0530012328a45bc90919f62412236c49708da1352459c1df058d22ae1c188aa915f1b3c39e48ab8da21cfa453c2810db5228e029800b001a0024415489b885e10c423a83e8912f05a44fc489384fe01560298054911f0b5459746e78e9e35ea36cc0530276019236bc6d701021b62372c6e50dcd222e3a68a7e910f188c56e487f805e32f2427c02d180506060448180903b207460248398d063282418c75719612026254884e8fbf18b45e547b78d92185a0e3c277186102560d18ce4812710bc24c84328123014c0058009001a1f82047c05300160024006883880eb298c0384073814a2022038c05300120034005885a80af014c52540558016308201fc03f0401014e03a807100e6054c44b87b7111e015402b8053116d02161738373058d014e0298d4c80af229c04288930c6218ec31f887f0c32071c45188ab116622ec34f875515ba180c44381c505ce2ea41634055810a224c453805511761f7c0e388a315ca226c2c7874b114e17cc6b38d77182d015657287b7111e229c0428893038e02540498091011e015402b8831086617cc6b38d770d22353419c80530ec214ec17a83ba91070d6c15c4831810a224c3ef88a681e305fc07847df87be225a3dbc897114e021444983df0f6e35f42fc47b7914e021444983df038e228c3ac8d671166137426d87b7036a17dc30c863f0c6221fc45582930cd235dc58286ec819f003c0da8b44810b22dc0428d67019e22ec5928abc819f071c45187df111e02143ac8d67019e104402b8d71164a1c9c197888b06a2294c44d83c509ae0f8a09bc63d1965021644b8085026e1f7c0e388b700a61fae3ba871e810b225c09b8085115e1fac45588b30c4e071c451851f0972033c1e684d718d6226a3f5c0cf082201d402b86c913a6197c1f184d9089d021609b88b7010a2c943934085916604dc31388830cd619b40e388a3114e1f7c44784b900e601c403a831d15ea22ac042887f0c6632cc0a94085838e228c3ad8831010a1fac1498cb105c20e7c34e869b15f305dc5554af587f62b9444d4883838e228c3ef888f11661d6c25c888313e222aa441c1c7114622cc3ef888f0eb612e44538af515f2220a57ac8b300e601c403a8af502a52be659a8c3c826f071c45188b30972033c1e688a71aee17ac457851f0c4e04dc34a869708262e044554af5914e033c1ec86270822) (ReplayFast.packedGroup 6 0x2c713816d1c5a002c0b483490a22197472783891c923932727c34906e21dd438f8e4d9c6626ec725c7310e5e390434f8e448cbb38b400585b306ee07cc0d3865d0e7a1ddc3938cbb19dd38b614082790cc12a6e0e183e70846107400983e9153638ac0308b31001e002c09482810ab638b426f8bc10b8a2694393871f0ed21db432281ad168d38b600781290ab6002c13982810e721c2c5e08903035a19121f3c01307ce0f8c2f7846f16632cc4715c16d02ca156a598c00b00ae09e40d345b3870a0e0c00544979c7602ec0d88064874304ec094438d8c0e26ea0e1c4d90386020403f80130c320e842f785b30882112c251849709420f8c21286310c7e18ec598838d09be392472185df07521782598cb31104625d2598cb310e4e32ec6d781a7038a242448289e7120d2cc629c89b7136623bc49289ad15771a5c443453986e614e22d9c1c3074201fc0408abb07220e342f78349166238b42d985a30952197c71583dd1c86392651487269c7736fc717c2e7055d38ae00983e31b1a38aa716ce2d00fe003c2ad8129027a1c9c4dd89ad144a26da716c5ef0102004c5d3863103d20f8c715c1a700c608d2598c07f0386020455d838d0742004c00783490c762a241f1806102522cc42ad4ab5937626cc55a89ac95770e842f781c3010201fc009800f069216dc6a1812900c2017c09e81390e4e0f8c2128427083a108c318863f0c76178425586cf046a069c0f982c5057e0dcc08589b7133623bc4a88da911ad0e860e1808100fe2a6c007801307d201840948d43071a2aec2ad85b30b4612a432f8e430e4e0e8438f4d438b6e156a55dca9b010201fc1a48e2d071a156c2c185a315122aea598c5830b462aee4dd86070e61070e26c81c28c830fd455d43a3874a0e8c38546078e96266a2abc2f51a150c46397820b93421aa44cf41c38416020403f8013001e0d240e1863b0bde18f431783e300c2155c18885830b66168c303878115121c9c38f80c1071e0c741868747034e0b1415f85dd0e62254c4ce88d91322311a303c9ad12c60f4c4c243118416070c2ab80130c760f8c2378d350c5e17bc30c8b3109be156c71783110d2a069c0e289bb0c0e26b22abc63b0b6e1b1426f8e2e8387082c040801307d22a6c1f3806308ea18d43208e2d1c56168c25485571c76070c0d1878106320c946a14e3b8952020471d858306920c340d381f306ce0a746a1870b0f021d1c398890c9c5b16dc3628e2c9a870a746a14e47937626142c7899a9b07360c4be4e45932a163c4bf4e419372260c2c789988c0f2ad4303895f07ea2602714c9ab07ea2582105c4d9041638a42d984a10b4634d471c8e429c7f0c94194890a9c5338f41058b3109be38fc212841d084618c4720844b1c52390e4db89bb130a26cc373899a9c8334d436b84aa9c7f137c2f7820b00260f8c717846f1a6a156c36b83110c12069a714c5df0bc20ea47144e3d89b225b271dc727134938e6393871f06521dd2715cb311349360e2c78992841716dc1058b31966211046c14b318ab60c3c393420b89b238ac2f785b706fa02045988a4f041618fc0f981a70622156c251873c841717bc00983e30c8e11bc2ad8311061e069c10582af121538de4db898512c638d64d683fb136538c64a1894f127e252c1fd894c966317bc2db836d06fa02041a487470e6e1ddc26f8e2f084a108c318863f07ba17840f98171034e0c34111806502820ad447988f71212236c16d8b309c5f17bc00983e308de11d42ad84ab0622103430581a69c5716dc717830f1c56156a717c5b71c5e293c32284d91c62240a719c9b70eaa266a718c1ad1536156c18882af0416069a717c5b700261cdc7158e2d89b20fa41f38475083a12aa715c4d9153538a62208d830ee1389e2d3815f0bc1389623a83e29c47058c05280ea992718ec52f48418eda324c4204e21839e1ab430148138016204a64dc76f19350916385870504de091431e829c9c3f01946df8dc494df133c5374e1d8c7a35c270dc1dd1bf5386630786170c6607b270bc6c9149938563198e13835e27f225bc17d02fe12da572cae5073938463198610822b044408a4bfb8eae0b845fd4e0f84fa07b2706c75d1b69382e06c82fe9c130e142d887449c0f12e44184b9582ce0c6c5ca82490465143e0f582cf080e143c5e04e058d8e2032701c1df059d38061c18385001937fe2d78cde9afb1b4c6be4cfd8d7e33f2203c50d059e038c3588407006514361c2850c9bdf0bc40238104851b0a346f74dfd912618526fdc6330c29377e204837106de377a203c4070c2d37e61b383149beb078c17686371be937de51487249beb225c5874df393721d544ce4df18a4a02ac6a04def82da12a4140881380120034409428d895205b4140800a847708ec14682009bdb0dc402b82e706de22ec1654ddf8016377a6f5c6cd0d9622ea6f4c9530eae26e26f3c70d0e0a094414e4de581ca0e145ab84e109c601da6f1c6bf0eca1d0a6f0c44d19792e6e5cd831296bf0ba45af4ddf880e102400480369bbb050c0c94811801a002400588109bb70ba46e14dd98eb2023a5c6c1eb00aa1b4c5c640d78132035a190c3210961375e19b81949bab18a44754dd3828e02fa6e8c0430861085610a8213049a0a826e7c6cf0e8922ce17488b2968b2d1405f805f03812a8e1728aa280eb)))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c72f81231d6e197c33285a70d2a085c2ad810f1d3e25665ad88df127224a4487835317f504a671e80231d961c9c61789590c7a04a2635c69f13c1155653a85550e59256638f8727185e191c4ac84d91cbd311e4868c0d981a23d2617c3df1d9d255e4ca89311ce6251a07dc2c701f60b3a462c8c50a4a14744ab4b3b8e5a1cc473886a91675309e052803297e330bc49e4b3b926a0d444a5430393523b1c4ed8303126d29ae2ec83b68e6b0b6c5f84123974e397c7358eb70cca2d5c091816b0ab51556613894e82531364094441d85d20aba094ce5f07c639ac32f86651d520184007812900fe1b7a181c92b126a24bc1fd8938804738f4765871f10461c9c06084d909be139c181802317b215542c185b70e6a10747588ecf1d7915563a28b3b0ab5008e26c8e3d021a17bc06080231d6e18c431f83dd197629ac32f85550e8929ae2738ebb1126002c6588091011e310c7058d2a860738f4765882309be13644de84e70e4e0c7438f8747157a04342f780c1079a186403e85b91b2601dc5f38b7d1da20f8c3238e5f168e19942ad8217034a043c0918303188e0bdc106803912aa29ac4b94c479b7231ac4978983128623246798c4698d731ac4b088d5124638a45a94c6b98d625544b78cc1118d0c0e49889470606246a768c4d90e4e3b3e1ee8cbb11f508fe377823f0dd53b3646388e517ea2502765c4d912e93b264b3851d118d364e2dc807d00fe17bc26c84df09ce1d1403b86db0c6218241f181a700c6364a763c9131246247c49083fb122d3b1635c874298d7244c48d8917097231aa761c2fb02053b064898aa1123d31ae4898c6b123d34ae4228d2a9d7f07941674ebd92de259c4b58d6d12a93aee5e184229d7302c472d4eb79cbe39ac754800a9d6b253c1a589229d573aac48a4389871223a2759c2e91d1d3ac60388bc110b53abe74489a69d5b027c0194eab86962502094c1291b3612a42ad4ea98cbe09ec3324ea79266276c48e42218da20882752c07d0dbd3a8e0db82ae9d4326a43964b3b89462cea74fc93d12a6249c181c34b06053a764948353121d3a6e0c48d089d330894332412382c6048c16781a500ed382e16782c71c1600ca1d0c3a105693a5e4c289ad1542258a74ac34b12493a4e16782c705d621da748c981132e39c45294e8f85920b1c01981e511753a361ad8914918b232428c88c49d1724ec1ad89249d1324cc1a889489cff274c3be4e7792760d444a84e738d522c72738c93706a22532721c2950e1537ce49d88ef124a254416d834b1ced356e1a589489353356c34f86991351356e4d586a9136133a62d184aa818313940604b3187b225d22c0c2270cc9158e4c0858f132d0a8e50a8e448387266c3ac8950818303040e182a30ac613ec23d85ef1cd215ac4854563838639c415143918d721982151c1c301822a2c54686310c760a8c2c08390884f38b411386610cca112c36f439189be139c2a8854f072238b469a865f00f61b7a1c8ce4313d60cc42138318858327ac1988c368547070c5458a8d0c7618fc31885ef018218641c8837f06da0a8c2b18b310a9e34d41604b3193d6356c11382589497002441e4427844620f21c8c37d166103062728427018239cc71685ef038611ec26c854f151a197c33286310c761b7c32e8391044a01942b48a4b11f532863a3838d150637ca525ce3b1c961dd465045638a9a1cec32f44278386109c2b185818ace25d2213c4e509b203047398e2d0bde070c23d8a8d19d2109c31f863b0b02139c2a7865f0d9e39fc52583771d0f002c41e4e7f8b6620f2525c34905f60e1c525815f021639fa2c0c54f1c96197c332858100ca1cdc1248a169d0b0b6c4f64ca1994216026f9ce6f1be53a064b88e8112ed3a0e15a82af05d602fa060c4e501813a0650a896e9c97051c0a482b4872301fc1c840c189b239cc2f781c308f60d2430c8a8d19d2109c318863f0c7603044ba856709be392c5418a29074a0abc47d4e4b9d02392c4bb40c192ea0304598c97112e625bc4728b31122904363b08a828183159c2b7847b070a0dcc0cb84e7021a030405f8cbb05d60aba086c349021a39fa740c97312d61d6c4a04e7f92e625ac47288c71b52250273ec9510eae26da73dc90b1cf30bac1594e77924a26b44f688ee872302041c84e759336145c4c24e73838625b4738c56b134939be3a4874d129d39a669882b4838713640e184e51cd139b627380769cd7397c1f18063197939a6273883c9ccf26d44b289b9135e0fec4c34e65936624944d68b2d11dd0ea61d485de9cc714644aa4e6193761d244db4c399872243272fc46f07860f8a72ec9350d3e24e272dcdbf0569396639889768fe32b64165401b80361fc2160c4e509ce20aa086c1050582043272bc081070d330e0e88cc297972f2c4824e5585ce215a20ec41d1ca70f042054e5193661aa44d64e4f85ee0ac2726c0090029389e00680090fb92cc60e889e6953737cc3a4874b1331197627284e700f50e8605083a0884713942738078868b01840318344838713640e14389852625220e1c1c300260e2421185ef084a1974005812502da156c59d8447045e0f8c33086310c761b7a32ec27d0452069a212c37f0702002a211c389134a1e0448143e78ee2177a1c4c1c307ce108c20e8425153617bc318863f07ba18ec5988b3b1c5a) (ReplayFast.packedGroup 6 0x2524422891c9dc70dfc3cb80789dc316d439e4edf9a5a292e15a80b505f910961c08425001a292a76ec52312d53b6e4808523117d3b6613b81a503e90836129824f04193b5e26a842a9dab266c29188d69da708bc0d34ed18282050c1584ecf8e461bec3934c2382da308a763c279062932ae0068caa9d87003c05f4283850638f2760c92d14ea25026f0c0131bc13ade01e84189d6732ec3914e9f8112022c1ce4c438012310a4f6c9ed122939be65d87269c8b00bc01686049aab091c6aa4e438a4603da537c76f032229ba667c7690e4932b60ad8139032531ce0618a2e9753030c1654959918e14944aa48bd9bda0b223f3cdbb068a1072373c2e105c622f2220c1bb055d0a0e14184408b8f171c639444189b225da141cecb05061d1c5418b7f175233a2141c5631d96110433b85f909ca0a0c181c1bb035e1f9a141c5631d96110433b85f906060a0c3738959067231ce0de89eb18a5256633b88470cca111c7598e488dcf19dc37384d911f6171e1298677036a32ec2238cbc8883110476587db0b8e0b9c19c82af0bda1b7e0de89eb0e4d171e1418303135213644968b1d1281110618182831d96158c22086df0376256434585c705e634b24acc1bb0bf11b9e3938c370ace1dd236fc44106060a0c765856312b228e41a08c370b8e1db44d486df13521aa44ed892112361b9c26f89168b8f26a42e34959935231cc393831d06722562639c9eb151306f42fc46a99272276c491444186060a0c22045c796b6390a220c8f518e62422213c07f0b4e1142141cecb050628e4199811f060619dc213834906290c0e76585630d020a0c18184410bf206f40da89eb197a314c2238cba88833b2c34082831676110435484d912e1110630c863b1512171c5d48440967713644b74441963a2cec4a3858f09be250a181cecb0d020a0c544856306061a042fc84410e3e30dc12989ea97531a042b38a10906706ec65685f88e07036401947018bda19e469646df926a237c443890e88c31e0c3ec8415082e118425f46d78a32032c6a045c7925624d449b86a913c2137c49745638bd6008a2a9c293199d109e4d4872e8583258c1fa89848507008c76582830bf23af4160844109ca109c4f58c530666019422384e70dbd109e12984270aa6314a220c63d0dee211c33042c185821c7a141c2831d96008c2fc8ebd12190a961bd837900150a0e2b18ecb05061d1c5418e6e85073b2c01185f91d7a0a0c0d78e9e85073b2c01185f91d7a158c4d486d70c8e211c2e381b3034227ac38f8e390e4e1db419982a500ca1324240844117520a0a2e3c5f91d7a211c4d481bf04a61c9c2e3856709ca01ec03b807910661cb42c784df1021158e76580230bf23af4486863d00463b2c2fc8ebd108e349c5448b7f1d6e06cc0d089eb0e3e1c9c38086f70e060ccc032848108820a0c1a484df0e62391450a856285070c6c141812500153ade76580230bf23adc75ec781037a27aa75bc0231d9617e431e81bf04a61c9c759c56b11f53a7e27287e69d2b26cc57889b69d23008c2fc43af8bbe0ebc2f04e7f85ea387a739c4e51cd934ae1b48d2a9cd70c5418c827904652dae5b589669ccf32ec7414bbd977a2fc2721c937127a24d44948aa9121d382e0238ec28aa327ac2a88cb69bd301e436d4d9392d612e44aa4d6f91ca074448a4d6b9d2a24ea2a9c5810aa632da6b1c2490cc9356e3aa894e9a570a541db43a197b20e82011c4e500452f260a08bc89a07255428f896a99e7356c4994ce99cde37a25bfcb7f0e9a1d2c4a34b7f933a1d644a947f58e621fd45668b7e9963126c254870a8feb25343fa892099431b1c3b28e42985f079c00547e789ce1f9a607c9b70d3226ea5bfcd6f12451f8676089168fb7136447d402389b2008c47d46d9845e0c6a188cd3116fe39a2060c91d12920d4c188402389b2008c06087db08f62a2c5468d310c6218ec18a81270db1082e105872c8dbf34d403d865f1d521b7a3edc0230f0225d236cc5ef0c7e0f746988e6906260c5408f86d91d06089c11187db0fda1f8400a8abb1069274e0f582c692af236c56e88f2825324f44d788f112a6211449340239c7a17bc0118ecb0ad6159c54686310c76255c650856b11f6159c2b5847b00061dd471d81291259255e71e80231d9615ac546863f0c6217bc4ab4123867e048a4abc10d0ade27ac2b58941125a23ec19f812312de216e472884512290a8e4db8e77144904a64bb896f12e6303c48a412389ce3a0a011ce3d00463b2c38f8727024618bc6588e3d0246008c765871f0e4e30bc3a380c10eda1364319862f063a397c1f18061125a25dc4a0835109ce2c7453a86950b06216c2ad810f13a62d5c5ae88dd17f6248a091c023024638f4765871f0e4e1d1c060812905460f8465d8a29121a0c0e47a88f717962c72151cc2f0e8e397c1f1806106062a244bb84df138e3a444ab8ce9054624ac49a8d63125d33a64a1894b1ad624fa151c351054629d2181c74712ee137c4d4864706061cb42c18e7f0ab504a601181231c7a3b2c38f8727185e1d1c06087690eda191c26c86d71cbe0f8c23a8b4709be10346748e6706060ba42738eb30efa036c6814123825238f4319862f00463b2c38f8727185e03040918cb18eea392419c83e111f5048e393831d0e3e1d1c3b684d902452e9e1a88bfa8247)) (q (ReplayFast.packedGroup 6 0x3db6313895a9ed719a47b4c9b711de2b3c4a841e183c238427b3c95b13262fa4474432b9cd20cac1238318997305fc467462b997218aa7b2c073059d3d8e1a48b7a85b303340e882d89ec316dc5274bc98e822f241da4f4188163d025a2cb4510ad3d7e33485f313493d7636686669eb70ae449148d391a625325e0c0130016102c36a8bc09eb30dfc60b4ecd92d63b344b94035806a3d5c7a38c1700193d5e36984050c1d3d5603e8cb69ea725441a989249ea31294254860e996f32dc18d427584ea09c43084f439e8625ca7a6cf4d0ab53d3e251849f158d3d362b689eb1b023d2e11183189e93139427380349e8f3d0402b89f90c213d1614086dc806b00d401b86149bfb37f47584f438d3225c2619cc3313393d0630a88930c1d3cf62058f3d13f93cfe251849f0c1d385670a865c9e2b3c5408f8a390be61c9c1ee8d809e7b37b430a4f158ab611442378f149e77187c5674f399e5a3cca798c97d12b6267c48e8cc311d13b1e273822909ca01e26d2c5f704aa17ca5cdc29506de3cc2410c82110d222b43c649b190322184452878c932f3b1c18c470f8e1e1c1413a829c8c5710c4217847509a9187630e89ab11d618ac4ae495f8cd21c6c5cd48d3932e26c44af8da511a53cde39384811b013cd62b789eb14722e72799c257068d291606f8a449e630ee41d9814303292ee65dc8d549e5f1a0c5b14f2d80c2017c3484f2b836a3b4a794c05f037a27fa793c4cb08593af66988d33056206f405a80649a2719dc75e80238bf2008c2fa4b3780aa22ec59b8d12996f32dc1194f258972280c3774ee387ee180261bc3810e81153e61b854f1b0105ee0bd85ce9d230a2c3764cf99d22049c67c4e73824a1b647394e918da208b4771844d0ccd10961bf84249b471cc439683490d2a1e5a36fc6810bea348436f454d8cee171c7488f18844315344f58719044129f63ae8a7d13d6368c55e4b5d822e2d72791c8cf15a22472790c1bb15b13c7e4dd8adf136d2d065a087069d0f00240068e868fd30024006800b0fd13bee34b89709deb19bc7164ee188f213526d2c5211de912de04484b68a1f0e0c2874d418a4a3502551c62d15452e560b68b949a4318ec6904d67866e359a4dac6e31369277619689dc951f13645474a518d923b8440b8a510e7a16f403882790cce38b42398057187a185a549c76914fa2d346d248418eda21045498a288247017c09143a180fe0e823fac7290fe93a360188e8c9deb1d6c5604de985ce37a225bc019096d143e36a850e9813189c55b4b9580fa2e523a7c74f18112a265448ef28623018c1884eb980c23ae270ac0131c2937061758dc09bdf37bc0834ee38da23b8a677c5b11df526d62fe89b48ff713fc6c545158a2a1fea5dec3011779337e3b28ef498ff169466f49e599de2792618c2e714d121de0408c308e771db463f428d8e760a32285c50b10ed30461e18c1080a7095c02941d38efe1e2c4ea81d30ef13c76044808b073d353e33b85f4842b353c0ed838304293c6e2c881770b9d074e35181d30c05075e35681d70c053c3e33b85f31e1e17d278cc6770b8e17d278bc4e513f92e6638d8b991975093e1278bab8e1e2eac268461d9e2e189430e88ec9e2f258430f88e29e2b11cc2f94f13836a34ba788c1b513f93c3e72f8ea99d52025433242d585aa2aca786c3eb095a10a2785c0a1027602fa784c47f08ee1c3a779cc370a9e32ea76bc0b514713aee12a82ae9b47368c3914ea78e7a1b3c7734ea5936e1a7c4dd4e8f80fe3a92746c03700f63b5a736cea7134d26d64d48697136939360058e4c9caf093412782b49bdb068401a4de99bda3a3a6f0ce8d125936765e5890c9ab724ec4778951108a2492677c7570eb226624f2cd5b128d153e345856d0e3d0b6616c82bc870f27ac2a7867f1d3105be7798ecb02de38f42b183871dfe27942ac89eb0fb60e840da8ebb0db5156634681b30bf10e1e26f84d91d960a0c779816f114e38f408685630e7a1d143ed8a890ab2191c1c38a390bda1a2c38d8cef056a156c22880b508da127c6ce438789ce139439385f9036a0a9c7368423006634dc1c345598e7a2a243a284e709ca04342ac81bb081e17e4345871b19de1142544c9eb0e322a22677c727147217b46774db194721c9c2fc8253068533be09d82b4983b26044f788d2975b06ec3fb48a78ebe159c66f8eff09ce2b0c3a08bd9114e128c2ad49e589ce139432e8de88ab30c0c2ac8033006a289a2acc2e9035a076c6d8440f80fe395a181c3830e8905be7658ef305060c0c322867702de159c411416f9d963bcc18186450cee0a0c2b185f90b8e211c33284470cc21b444f2810d175a191c23684d909be15642a7840f18a61c7c6ce82530e6e06fc032800b028605bc06d8cee86073b2c71e85630cee30742fc8de10605196632c88229e0f180c4cf4bdd8ec22f72782ce6f1e07111c32f41b7836e1072780c2eb01d10e8627384a30cba156c0da83a09dff01fc03e86da9dfb1d9c5404efb8ece346a77cc34917f52eb63678bac9b3b14ec6ce4c1d8372307229cc5390e893b9e3a082811dcd3bde704838311453bd636383750e853bce71e856305063b2c3408abd157e27ac778c2530bf13bbe71686611ddb02542fc4eeb9292264c4be891d01e2233a713c00b1c4d3ba61c1873e9dcf0e144514ee591d2) (ReplayFast.packedGroup 6 0x73462d839c850300d42d28c7f05021d021b2c0350b4a15bc2c6836509b216442dc86c718fe25d22dcc0350b4a229c4db459186ca00d42d2856f0b1a136437188a712e9163636a873c8adf136401a875f12e900d601a8eca821b1b1c774403589b2043401a8bdd13c915466ec8caa878f0f1c205454d8c5e183a211cedd118d083e17b820e806b137c26c803512e907563b28ec480e306940f6403f96fa1b241c28070806b00d401f84d91c7a153447d403f806a00fc26c81d50d9e10947398e8683ab075401f84d90aa23a1c22589fb0cb90e8651d89b6806b136401a897480db188c301403589b20434036803509b2075401f81d792e600944fa858c806b136401a896682df04d4572403589b226f401a806d03ae2cec0ea803f02de16e44b58971128223ec4b68ef307421d141a4856f05c223940dd84231e2d15be779869709b22144405861b0dc6158c4f38ccd038a15bc21188e5052620c47108135096115be2c881770a0a0e740618293144e23921d0c4d9074227ac2b7856d037a139c73345b98dc61b6c3a2858d870a3a1a211c1bb173210720ebc4d9007e01b41be80350dc607540028eff11f60cbc69d8a3d023e049c2dc8e83034a03c6123823281a31a5c2b181d709622754375866b0efd01b603684d914fa25ca036c4d912e200d426c89bd01e2259c371880b112a21444b5896f125a250448a89cb0d2e108c036858d01a103c626c80f112cd158e148866d0dd903c6371803509b226f43ed832f0ac6270430d8629139a252c48f88eb0376322415780ab05ee03c446845638fb600d426c89bd1c7a0cbc4b5896f128224544f38d6f037632fa2a8c3810e8900d601f81d5006a1d843a08a4f06ee1eb2091c69d17c900d671e87db0ac6139c2a881d515b600fc27281230cba01dc01a412389b207a40da81a7024608d268fc1a903f133fe0f18e1099e7036c7b94bc18cda0a3c37640358012002c03880350d2a18c45e045639c7a154426c892d1d56245447d84d912820b5c01f82b9038a1394273883d036a069c11a868d0366158c2ac4ba58c662e9458f4b3799e624722a8c1d509b200fc2a882b7000a0df43698741166e049452a831b196e360438d81a31e9a11bc2fc896c8aa300fc26c8551070238f42a7873700e2361470a88fb09b20cbc272865d036a27f464482af0ac60bf476b85f8997f322415780ab05ee03c4463455183aa1d143698cbf1c7a18c42a88f1499f3268c675c62911d132fe27384e503aa1d1436986950e822b6c01f84d91c7a3cf42b18bc1024a3d5418d831503461c6c2fc4bc18016023c655800d0fd23d0400a84b90c6620c46214b6b9eda268a58cc4d912e500fe26f803e93e724c448d834b128d00fe01f84d912cd0d9626c897509b20d9447d49cd932a186c4cc47c58b2233aa01fc4d9007e25d2315c2d7139916e61638f01059d0d961978cfe83cb12d4792403f89b200fc4a0810d821a25b201fc1d5007e1b1c4f9403f89b20d94496803f03aa05bc4b581e50b1a25bc42888951016272c4b98e3d0c5625c42dc86970706108c48a462b89b23c6447d45b989b225cc4e5892d03aa05bc4b78851112a202c27f807d010225c447d86970846245418188b311260b1c175853b00862dac3158cbe88473b8c58c436584b61364428889512d607942c6859100de1f1401f896f03aa0dfc21189cb12da136467c897106fe108c4b986970602096c040872907f625543018bc104f616e44728d6f157632bc1b285b497830dfc3a245b98c7e3cd478a41e589b22f042dc803f09b225bc27f89bd04b607541c98bdd139625cc0f283030d2a1b447be897097bb136453e4bc19f2225022dcc03f09b225bc27f81d506fe108c4e5897319f23e344b845b787ee0fe44ec850488471b1c3ae8742807f13fc0ea84d9137a25ac26c8d191282305c1c1891505ae2b6c4b98851112a13fc13c827d06921b5412d807d0102185c7a383eb0c3227bc15d80d309ca108c28181a7081616340d484111a3e1e644728789052600fa0eac5b90b6e07543d6c4d91d0d16d618e8bfa844300ac3d641d59f1e075426c8bdd12e9075626c81d512e907964b380d1125907567c785b509b22f044de896f09b2160c12d85b512ce33e449680d111f622ac11083830da216d47828e9309ce13940f2882e81a3250444a880b122a3aac16b82b90576075406880d310fe140a7c8c4d912da04344ba4a7d94fa23ea7c7c4d91f1e1f6c53e89749f1f16d426c8967178213644e584d912e213644b985b5178213642c1896f1f1b1a5c7bec60107f20fdc44a880b137a279c0e28505018627647be891497831b542dc85b70b6a13644b68f8d1782108a7b8c4b907e22adc7b885d09f1b300c0f384229f17364c4b9496192c2257431389aa999b259c4b98955199a25ba7c4c041185535f60f18d7c9d7f0e0c75f4f87856a3e1615881ad05f9380e4d18993119e23a41c4884b129135de0298d769b5718fc6d5449f8706380a080c4c3093e1784080842a9d8f18c46d24259850a096267fcec719fd3e0e4c288d7176e2492078c2dd01e13e0634b8aa482eb05d42584f7f883e08427bec383059d3dee7378cbb1aed3bae6dc80ab10c63baa68fc6391a3d3de6021842c9eef1d845ef4f7581b23dce17582c892c3186c3108960836706cc2fa4f7182ee280a7b7c2f71ae1))) (q (q (ReplayFast.packedGroup 6 0xac2101c33905e60ac44ca89df028202c43b689450ec21d1c19c82f3055e06b47a4882f12f20f2430a820307620d2472c4995932a1dac19c82f31ae23aec3474995928a1a2c4b6494585e613744a28339055e06b403cc4db00ef01dc03c494580f611f458f89a4927b1ec40c2407b85e62f446df8a3a80f301ec03c8008917713f4457c4d70a7d228e16a893c8f5b1eb45bf46c38d861b04004489f8ece345a41ec2eb17f120d63408136905706840f6481392a600d44a2481187060e146be80088fd318fc7b747dd8e5a09ac39842f985f228fa3e3c5170b9d1ee631f8a5e8ef700242d788ae8af326d451c857906661c8a32cc6770e3e17cc23d8a2a8aef0e14004455b9df625ca26acf2312f9103e207873f09521d02048cb4f09e63652047c32f063239ac02f8063049615fc3c0405591a226ac4ca8ac112b900de1978d891a75005e19787210e46285c51c868d027e392c0da8e6a802b2fb41e48614801b05fc29085d28017162453a40098012002c00680371b66310c00b809100aa204c26a8015199a389c7588dfd0d2a18c43f4882b0ef6023c3ab8acf1a0219a465588230ebe15cc5a685770e420f8c77844d580aa204c005800d001200dc00b80910d7e15343ee4055801600340048c7f1bb2005c048800b001a002401b80550d2a3ac202ac8bb001a002c02a80090e5e0d241a982cf1069005e006800b001222ec02a855b106a334c00b88130ef6023c3a6800d0016002426a881114821ee426c883c89ab0034004800b09a9118601d84608ab736cc621877b011e0b8400b881303a2336200bc00d0016002400b87dc8aa31a5c79d44258ebe208c32c8720802f00340058009002e20f20a9c67718c5005e4518db31886003400580091c2a023c0a988450f8e005c54784251576348c2ad4017801a002400580170fd200d4715889e82a7154470a800d0016002400b87e9006a227c45d8055106a0b3c1a481531c571d7c6558aed8a2a362a0a9cdb31886023c547842515da156c6da815295db188c5fd869715da2b3a70ac00d0012002c6d98c4311761d8451a8f77002a109434b8887106a0dcc6ba45518aa237663bd808e8aa30e4c2a881529b67002c00680091c4e054c0dd883d178a20aa6b1c25105411546047800d001600242a8875710562a4c2ad4d438b062b8a4f4c9e9136933ee33e8f0299a70d241674cd193be1c9a536c75514d91dee006800b001220ac3bd8152999b002c0068009006e015430c861b0c2a0242513cb4d0e4927a64f48a2690df02dc0c681048fcb36f42b9825710451eae264886e89ab135c41e40318d022af200bc3df006e01dc03d80790062005c26c85310ae6135c44f842f09fa2044318863b061e024400a88130b2e2f7200bc9f700f601dc03c83df0066333400b806100c61a2c46f8c6d0bf218fc0488c43037e1dec3c0808f0f8e21143938835054e34da00bcccd00f601dc03c83df09ae204400a8cab006e1eac018801709aa3a3421685130a6a1864318863f0fca02441418c43113e113c5808afd141e0fdc06380cb109e279c21286770bf23cdc7544ccd80f601dc03c83df169e1a342fc81bd02a532fe02f82271ac931fe3a4874d0e96156c0478cab105631fc54988fa98ff003400580090e92156c51a882a98f71cf439f85af1ded31d629684030a212e7e4ec860488eb11d423d85e496e715c45b949cb973e272a5a0cac304ea1b0c5a04c5b8cda31ea5f8ccfb0c292f96021843297bb1a7c69c4bd986721a043b58720979b10e435586548787014c0a485f908f60f0c6b18064913b227401a88b8977b163c2c28927006a24625ccc17d02620e7a5bac59715bd2d164dd8589131d027e42b809f168924d6250893496c7235c4cd8925131e33dc4c246f98c1e1be42184b5b8782334a59dc34906262c62572c40b1b9602045724b1997e22ef474e4ae58d82379a561c275150d2a66668854c952b020414e4a838c221c2413a81ec83bf077c54a4a7d8986177a52bcb5b1d3a1cba51dcea300c9289e391867f169927e60de806493ef1a04649417b8ac205ea4e6c3390ee926d6390871f06622d324d7c0531b6524d60b585c091e3295c4e7837113f123861fe83d50859237e0328a3916c517160578bcc8b83170401a85c4850700d414148a7899210ac54585e08fdb09fc0fa4213835a076c1094287850e0d3463a47db8c6217ca3d6cd0f0cbb2a4c67446598aee32ea2dcc2b11a6602ec12a80648b4b2a6437987268adf33142fc81bd036a32f423880648acf165c2c4892f0a4e24c2187cdbd1046051451c42bb857623c44d789b5110d0aee4d489db126a221c46f428185761d1c01a8e6119d22a0c1408a9a85772c6426c803516ea25da0a7c14f029a0aea140c5670eda290c4814035861e00d42d2856f115e15bc18784d9050225d22c8c1bd0be90a0601a85a509b20a043a08e87006a159c63f86591c55156e0068e4c86071b44181403f96fa0e0c01f454f8c6632ca213c37d0e811096006800900161fb21b2c8e105ca230a187c56f1d96109c1b280350b4a1364212830f114e335c743430f884e0d942a78e27006a16943a0856718fe128c6a1830f1585109621380350ace0d942d28f61084a00245618bd90ab627dc2284427806a16943a0856702ca38ac4fb8426884b00d42d28f610e821364212458d8526) (ReplayFast.packedGroup 6 0x25dc577858912d102c6084897312da23ec4ba808f128220d419c896b0eaa1c84393876108f625dc50c8631144201944f58147027e25a46188589122a29a41d28a3d160624b2047c10912e620d44b5875512da23ec405889510a22a644bb803512d2023c472862905c20a4c058863112aa364c6818be90cd220c434a82a10c2e07140fc81a9048617e41e68e5f0826197c24989710cd6048c327855d15de174c2c58aaa8c9f04244b9883512da02c43188d93011e2394170862912d61d54681883112aa2fa434a8a9912ee19a414988fb12ea00d44b482a10c2e07140fc81a90bf2397c32f89710c9e048c33583cd0826124c121880b112a21443c087270dca24b418e834f06121e545cc878a85430fac2098b01079a259c2fc81b509c502c654c8977006a25a44ba883512d625b447d82a10c2a0fac05881b509c6290a058c0350bea17dc3458a39078232ec4fe80b1080613a2150c10912e6023c4728393106a25ac4b6897511f6071415085f50bee19a43458a3917d232ec4aa83d5016201dc78981e9149502c605882b4854304244b9808f11ca0a4c17086291a3d023e54c8977006a0e4c41a810912da25d447d86330a9e06ec510867705420774560892d011e32247b78f0a958323ec4b6810907262a644bb89750c66288415081c50a9e1a2c0dd8dbb122a0b5c59f42a183762c7c3198dfb1c222e9436a89fd05423dfa54cc393021225cc41a896b0eaa25b44ba88fb0e521dd400b8ef3125a002c4b4456f802e19dc6248a17000605242b74835821225cc4b6897511f620d431988e515320c741978339067e0d044968941169a28e44118ba712ed2a664b688350c662394318810912ea23ec4208941141a1d7c4bb89590e4e2d340de85f914330f145464a0d8e421c8c3468b4c906b25b44ba88fb14422d3441a88e50a9e1a2c65d8a1911f625d44b6854f0406250434581bb1b76245408489730eae19dc4bb8f4314192a2e0588076906b25d447d896d14422d3441a8841128128863468590906b04244b6897511f620d43458cbb12b228644bb495992ea25b433b866912e61d5c3148f43159d20d608489730eae25b44ba88fb10461e044bb892d06a21be46298bb48df30d442da8972821325b44ba88fb0c5e1a0441a8f2902121da45a68725067232ec36fca970e1d04264b5895912821d6447d897512da20d4472862f0d0217d40da81a90be6288436f89550212153430a86950d7e1b0c0e2897715461cbc463834919e5042647d897512da20d4472896b0eb22554681862d079a1a041f583c1082a01dc546803b157a1e044638977125a0bac05780d90016042426f89688dbf23ec510896b12da18bc4ba86810bea06d42f98f29106a1b7c1ea88df1a4225a403b80b105620bac0218a8301620ac417584e30a761be43904a8387d6100c5214a2192d625644a0875912da23ec31789750d0217d40da88350be63ca448a8a9916b628843878a830eba1a54506897694872c044b34a21883638924acc96d11f62f644ba487f8b5e256204dc09b10fd265625485c090b7216c4a049598b62002236ec01317d9026607a80f7013202b235ec013001e37b430485f48d771aec35e8008894f003c5628d07094e1b720afc15f02ba0b3a453c66109461992273c6cb1761138627084df0cc2199c239844e89c7138c27348678a06141c2c2886691370bb452c438f86320c4c0b2838e8f5b2d5439046d987020dfc00446b38b7a0022358c75b09720032354c13f00c916a678f89ac832b3b440ca4423845e0c621aec6b306ba1cba1f4c763165d0f9e26e84db00ee0f7c6d540e7817e039c31884d71189039e07380be875317d42f981bd07c20192073c4dd09b6135c03b88c5036a288205fc5131d9226544ac842309c2138c03b80e70c6206d40678e1b18aa2b142fb85f505fa010c34a83dd0cd2290c72d8431017e12b437a8f2d12e6385c73086eb0c522392073c5131d9226544ac842309c6138403b889b0c6a1ac407385110b52160c2d68ac11d61039e2898ec9132a256421184e109c601dc44d863901ce07a40d08ce705fa290c4d240e78a16144c764899512b2108c27084e300ee226c31a89730d6218e4021861909be185c35480e707ce37a417384c3058e10ac1f48a8b0752229a1f3c695008633a41f384ad0db10f9e2158a8b18860f9a36cc3890ddd1aa634a804300ee108c4ac8ec90a2601fc03e80e502ba05a40b186dd114e1b641f4844f085612b43548a431cc239b2354c7ad05fa2b6475486690dd61aa2358c9590a26265476484e109c601dc44d84230b5631d463186170d6205a45c5897498c707a430480e702d21d1244dc89b0c2a07740214c4387d22a2c23e88a70e4e05746ee4bb9969a177c624871f08f21a3a521c3390eda290c3908dd31aee2d32560c69512e634e44bb4a3f84aa07024dac6331ae12656764840312b11aa635489b892f3269c4c9858913150dae1b583128d9b1b2c3668008905f0dac004420385e60ce410182b088ff01f45dc42038406251405a8a3912d9080e23f8203067225141798a431ba60ac223fc20306720bcc53482af01620954032847f1485139e270807684072514101863312d9139627384e500ed080e3b58945040620bc17984e31ae229a45aa80be905f0ce417989df12f202c415781ad09c220ba4bcc33905e6)) (q (ReplayFast.packedGroup 6 0x15742b080d118a625c204dc8fb12ea25b40478003002e25ac05780b1128225cc141896f11ca026c48a8d6f0526038c39380f90afe11c430c8add0d2a197c2ad40f985b6000c30c88fb1a3e392a071c68b147217b476f40d98e421c8c51c85ed1c9502c63b0856f0e421a2c51c85ed0161026e001808f0c8e25cc0578975002e0a0c4b7896d11f6036404d894105ce30c41b9876114b62f2407c83b48137239400b896b0eaa000c30c8293172623940578975002e25ac0478003050625a430c896d11f61c9c2ae81150afe0f7404d82af1d0631441758971118e038c1a48da881372394170801712d61d540478003050625a430c896f12da23ec4058895035206d42718967137a1614300854b18e2207c57e8f1b013504562ae8e4b050206d446384e317a62b8a06cc6950ab619dc62986610cbe11c41e5844f094215fc0408005012a392a057c9750006023c4b7896d11f60cbc19c833f068232ec4968941147202bc34a80d90ab6359432f81c708de314477781bb054e239442282c7122903664a0863d157a1d7447284770e160a74422810d122902be4ba80030c32023c4b7896d01b2255405786e30c7a1d7430189e1038a35bc4b3810d0a1a075c2dd8008815f005c06c895512d625d447d833912821d6465d8457065e24b418e808f00060a0c4b4861912de202c44a885112e6191c7c580af122a3aac183823f0c022ddc1f78114815f23ec4b681bb12ea0d0451c808f00060a0c30c896f05d202bc55287f0815f0ba45d681bb015e17e41e284e9148a01da06cc01712ea23ec19c894112da0cbc496831d00061864047896f0c7e18ec472897310b6036455282eb1df20b1a06cc94112d61d64766401792da25d447d8017017f036419f834114720aea00bc08f12de25d447d8977017e005c1978339125a25041a88a1c802f25dc001896d12ea23ec00b811d128204b420e88e502461a044ac412391f6000c4ba896d002e04744a0812d056a0abc175808f12de02fc4bb81230146374a091c74d12ea048c47d412d92ee1d3447d8975011e25bc05f896d0bda06f4101411d8eda0b9c15785ed037a289a00bc8fb12ea023c4b780bf12ee000c30c896d122a005c39d8971165a356447240bf92ee1a7c5498972802f24544a083531439000e047896f12da25d447d80bf1282000c33b86810d1625c465d801701b225dc4ac88e5037636ec08e40d98ebe283200bc08f12de02fc4a080d9054224b400b834906fa04b448a862b1ade0ae200bc97511f625b4150892d002e000c340808f12de19dc2ad895f12e10a8605f894112da25d4001868112e61d5c47d868b1976023c4b786770ab625c44e58a390cd20c041a48eab05020a841ca86ec850302d41404301817e25044b6897500061a044b987570cee25c4334808f12de04b42a888e4825b036401a896912d602fc4a0896d12ea000c34089730eae28e409788fb0d1632ec33b8971011e272c334896f1016225442881bb1b7634b448a89c505ee231c5e68cf101a103664ba88fb12da000c3408973017e2504047896f12ee1dd400b892d06a22892001c0bf12da25d447d8a21196617cc001845112ee03644b5812d125a1e044f5847b12d2019409f8a3d02a30d24518412d92ea250447d896d144211444bb85f5036a17cc1808351025a3c647878ea91e5e0f5422784a301020542096c94112ee1d340478e8081b31da45a6870f0e4a133465d400391f625b465988e50be625d451080bf01b225dc4a0897511f6000c3ba8b4d0f021c9c37c892c81b302fc4a088fb12da32cc472897305c2023c4b785f5036a17cc4ba8a21057625ac0968da9118e27b401a82eb09c60f1469b80d909d104b64ba88fb12da288415d8035011e25bc65988e50c4617d40da85f3017e0d2424984e3078a13a41fe80a712e204b416744938692023c4b7862312da25d447d89151d562b7449686950ab60cbc3c08315172e1aa2228cabf157a1d7465d847b08ee17ec0dd870e87fb25ac4a0897511f63dd446383fd157a00942ae8d4287fb23ec7ba8941011e25bc4b982a1063a038a15dcb4d10450a864a089730eae279c76681c50fdd038e01a8969011e25bc4ba88fb0e421c9c3af855d12d60a844638ae30b0a259c7c080e2854302bc140c2eb0561080e5a681238f022c74496411d95522452084c0350ebe15fa05fc96d11f625d4047896f017e2f644b983390e421d844bb869f0e4e21044b58a2113d62c8c4b440bf92ea25b442088fb12ea25b4346868b1cfe19dc047896f0d02156c4b98971139628e4334896b0eaa02c40dd85f100862bc41f586eb095a10b47c540b192e61d5419c8e3b1cb60abc725891502760bcc6a682bb105a299a047c96d12ea23ec0848973106a25ac3aa808f12820ce405886690cee080c3458a390d1a25c447286291cfe02fc463804302460a841fe811d00ee06d47898e3b1cb6392c09d87231a9a0e944bb8a3d1bc22eca08ec97312d61d54334867704062394314868b147202fc46382a100863ae42f88493150610044b48a89023a0a042284493892610b21fec3d507fa2384249c42f1dc214ec24e8a4c854325546c9803b0dd6105c34a8b808247080c472867712e228e433486310bda2554725874f1a9a25da058c96d01621f6c4aa897511f6023c4a08339021225cc41a896b0e421c9c3b0855d1512) (ReplayFast.packedGroup 6 0xbb61b982ed07651a9e5e285ad836a01e206ec5ad01ba31d2351c6a706aa1cba30ec63311e22c3a2e1c75f0ef622ac2dec87f0e8116de56d8637146e103c0b6458d928a32ca2bac1e900f115264cd84b9136d0b4e169858c83a739140e941e58eb60792280c75b1e4905be3ad816e814b00d405244dd8c3a1372270c0131c250e1e28f8a6c844b04847aa40b381660892187c573061d04ae364865e81670e1c2724077816601da08dc11b00ed04860908076824f049c03b40a9815201da051c0a300ed02860508076814f029c03b4097812e01da008c0110255003e007812a81d3003c07440eb801e03aa26ec8eb11a225744d587c31295118e4db846311dd12ee4778aa312c5127e4db88ef12a2118e3e189628853235c4778d4112c5105666288a687df16f42dd84e0827f135c09f425b827e062e26b8002827f19dc33789ad130a04fc46b818b04b639f4496892512ea033433786770a3a33141f785830a090fbe2ba80cd1cfa063c3a385e30a62239212dc18b0cee261409f88d70a3a1fbc4c7866f136e26b43348b751376096c49282dd176e03346bc85830a0e258c1f789510ece1054443897507ce23ba20ac6950e860d244f743ef87d60fba12dc6770cde26dc4d687ef131e261409f8b751376062c46b851d0cd2096c2828d790a0e160c4b183eb1dfa25441f7c97507be0f9c29888ef00862da4405425b8cee26143f7825b069235ec1b989510006242c33b866f136e331405d8079175a06d447785b50569096e33b8985027e235c06580c30a3a1fbc4c789ad141e062c2e4866f136e186c45a88710cd22dd44dd84150dd61bb412d89e10c0214041f7425b84b60a2c43f8efd12a10fbe3c187d907dd10564d68a0f0b9222d443886950d462dec63d87830b0621fc3b387d9154225441f7880b093e23ba1f7c4bb08b2118c2a4418b8cee261409f88d70a3a1fbc4c7866f136e26b430d88b510e220a4662812f0cd238cc4cd88e303161ddc4a8882d05c62b8c2af85a9141e2bf40658a0315d61bb20c5c6770fde238c4cd866f1c66261409f88d70a3a263c2d48afd176e030c4928a5b121504fe33b866f136e1fbc4c78cc5082a38cc4cd88e31cea0fbc09f818b12ea26144d688b51052170c5078afd1d2e0fdc06189d90c3602dc29a83df1f1230ac08384fd11de00e4168855d110e07fc37485cc827f0fbc15b8677082a39d43f788e31336263c4c289ad116a20a4662895105ae170c74b85b71a1a000c05b853507be13f426e84db00a604fc211807687df19dc4928003082a19bc33b83ef0eee19a466287ef1c66266c4718e750b523a9c05b84290d2a1cfc1be83850b8212844048667034639ea214c9b7135a186c7b486eb0c0212b474b83eb0a6a0f7c31f842887df19dc20a8e750cde26143f7898f135a26dc662818b05de000c05b83ef1376016c3f880c30d9f14d408343ef86e625043678dcf07dd1b3e4a0837305de0fbc36784a109b6199c16384dd034a01da1f7c2ef07dd2506040807d0b820c0a20ac6770cde105466249158ece2452496c7471cc2245645580b091cf02dc2ba8a2c91cb35e44b14415930a26dc4d6861b000602dc2ba853309fa0f7c4b1851907ea10540618d78882b02dc299857509fa0f3443780390829238e4c7899b0b0a26122d4cb450b5123864db89bb135a263c5ba8984918f1cb42aa8e5c90b7063c64248359ea626ea327c64f11e520b64cd895102fe235a3bdc8ab070a1dea40fc1b5034d01e626e80789017187c59a47f18d3e261453c89628fdf136400147db9e262a2c1584037828e2d3c2b580b3048e00da138c2c704e202c23a7c4ff0b9216143a78e408f5b386c70c44bd98b212f23b4c9450a9d19fe34583e10af61202269c5e30bd216bc269422589b615ec5a7867f1d320894453844e8e9f00d44c646f9817239e2368c7230afa30520b6c16d1e8d1aa60be85d08c9f23dc1a9890c8c07246c5de89168be301845aa8e6e855b051412982ad068516ce6bf8b4f0d1a3492052c37d084e1cfc2548eff0db635d413d8caf06360ccc052812a84fb09f40f9456f8b561cf22adc5bb164913862718d9b09c113a636786d10011124e2d98409158d11ee2c48b0688a310e469443fd902e1b24599816d0b82103c40484a5158d0fbe5a180088777238c4738aa111d50eb666b8395021a15da1cace0510fe009219dc73f02da1cf2070c13f062900ce0708032864332744c5430184fe09c438342a1865e322418c80a1027600da126c07d1735080e31d8f2e83af0434058417581862bf2096c709075a1c12091c76115fe06ac4ca873e823b2d3419d83ba81632a0467780b0822b15cc66740f9869a0d3c18f832081c72fc430740d98b9e05d42e640d186821eb2058c5af001102be47e8bd50b1e00d4486409b80263c42047c16d0b81005e126829c80170a743844003811e25d447d8003050625a400b896b013625dc2c4874b00160cbc19c8ec08017005c4b5809b12ee1d2c0478003050625a42c4896f00162b7c4b9400b802e000c4b6896b013625dc3a5808f050625a44ba88fb17b23b3c4a0855d00161f04496409b800625b44ba88fb015e03643ae80af002e25ac0478003050625a430c896f12da25d447d880b112a21444b987550162250404d81bb083a18fc157891512aa340c17b88c702fe29b435885870b16))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a7e05f806700d2012c0358049009a07ec40e86230d3d01664eb82e510f20b6c442888105a207ec0fb8d6900b2068454188b493af29344eb88b4949b02fc0338069009601ac024804d03f6207431188b10e921a7e34f8c9093af22044eb8a931141275e05f874b110229e40338069009601ac024804d03f6207404580870c4607fc0e88885185a06a40448a8a91bf0ce471740bf910222e405f88b1116a1d7446f40bf916a012c026806700d201ac02488b91102275c05f89b093af22e44508a4d111a22043aa8d4d13ae15746274a4d80ce01a4025806b009201340fd881d0c46022c04382e103fe293444082e100ce01a4025806b009201340fd881d0c4630b40d488a105c2021c0448a6d063a2a2e15a82af01560bac7218878949b074444248df9b6a22520fdc04b00d60134034804900ce26c40fd8a21149a22c2224ca2111621d1c3a6874b111a228445a85730d0237da0fdc1fb112218b446f81a9185a112445c82d105b60b841728881110a223443c8a5b1b8e0dcc0d580df0012329c09188b4889307ec448862d009601ac02680690092019c2248821149a22c434c8c90949b07ec448862d11be06a461682e1110222345ec88b483f7237c5458a4d035222c431886290116021c30a81c503f52a2e46f81a9080229344588629151528863ab8755144222d2545c08b010e30b40fd82d105b60b840e28885111a0dbc1634a4d912a27dc45a48df91be2202510c88d1082228246fc8b51506288446f804b00d60134034804900ce29344d84a8385a20b841578339111929360558087011203dc43c80b5147217e42fa83cd0c3218c464f4a21944221e41728a829443288444682e1149a0ad418e8f1c949b2a2c45a4a2185ea0aca46fc8df05a20b6c17082e5110a223443c82b313ae22845338a4d1132370444848df809601ac02680690092019c5418a4d112222d44d880e70c6202d451088de949b14945264a83950622d415a8339111a2a2e3ac875711422a4c4584a898d0222d2541c8b5056a29e618e83391e3a2232224c449116929ce6df857107b613f24ebc51714951abe06680f48b8f19bc3574449914a112433b88810b8e1e044b788948b8f353c2e38a210cee17cc75489d708de397c5a78e6e8b8f344c2e34a6d8eae3c72533c51d14991126025804d00ce01a40358049089226c2526c895017221e2224c88114ce18c4448862f0c3211245268a6c88930b94224887894db22c40458087011a07fc6168419038a06a41e687b718a217e47308b608893299c16882e105b622344428701035629b430481e903d6112400482b3056206f41928dbf0462110c3314a6d8c2e37ac16544498c1207a40f585c50012112432f4a678c62224430c83eb149a021c0468416949b1464525cd8b1129215642c8ba110a91906312864094871d9c3648a26945b33bc00441d78ec6075a513c73f0e7a0dd443f416d9ea205b250ec58f0ba1286601a8858942f1db45ef40599ad201645fc41d382f6031c0e947f3937624344d386598d4e000a1e1c677142e1964628871f078618fc546426d85161fcc1a6869d043609b24fec4db000527b60ce801c93d723544a7892305aa260a4f4c2ab151633142fa43dd87ba10ca4ecc095010230424ebcd4f0cee3aa42f98c1107ba0f540408095138927460bf82df01e9272e0b2800e938b198433284a3089d0de6189837b06f20022065c0cb018e275a4d7c08100fa17047ac481190222d7a307c4e30c1e18442048c2e932b267c4d08697134526364d689b70d2e26ca35bcea513591abe35b86608b7b1d9c68b85bc86ab0d54609459b83be1e54357859a92ef25444a486a711ed204e2c2858f102516662ca85990f311a96352859a92df2d3c19f896e80bb350402e8aa292df2d3c0de896f056925c61ec85f892df2d3c0de857d147213ec2fc45ab8b56301a4b4c8dd1226381c488464f91e6236c4ae890512d2193c742496992d223fc48588db12ba241445f88f311ee25c434a88fb12ee24044228cf711ea23f44c6875d116e25bc481498d8e7a1cfc1bf85ba92ef241447b875f19da349c4f488b692e3221c479496f827e2a3c3ae8661108e31446a783df0c8d25a64ae890511b600d43278e8511e52576485895d117e23dc479895f11fa0b5447a8969121a193c3a68a4092d325a4480875f07821b4c36a896b90fe30dc004496999ee23f24afc4d711f5257647f895d11e622fc01a890d111e23da4aec8ff09be23f20dcc1b904210f0639f873d06fe21fa1dac73d1dd221fa19dcdff06763ba400443358782300214fc189076a0ee419a829e92b3166406585048d670bac68545bb8b761aca4aac76f0536133c586492d8ec62cf443f873c91e30d24639805a91d70b1430b46138c6e078c30948e580762fda468c9d109c5205e29b8d0886df0dbc1b8800887671dbc6df83b50766063c14c8064901721fc3a148098d7e18bc60c8765180a0c0441547f18fe2058c00747f1984e058c00847eb8ece2a7a232c5cd0b9e119457c4357912e0b1a0efc59d06ae1cc2058c1df01610be60c8876f05f10ff6528881706e60ff2047c4a1011d05a60b480e8837f06840df47c39dc2297a368c6d1135e31223bdc1a915591d6e47a80bf1265121e2b58e490fd5098e25c8ab90de2121c131879485db0a6c3b2837314b60bb4539815d1bad) (ReplayFast.packedGroup 6 0x1146024802908a10d8e014804906c503e601480f881b300a406c46b5809200a435a477f80922e7a230c02900921182169c04900520b4a0b7c02902dd1de602480291ee10796014804903c9088602482208a0300a402485008e9b00a40248a0286470124191472580520124625418180520602258c02909611abe024802917e5000601480008c8300a43bc4625805201244ea45e7805201243cc455b809200a43ca4477805201243c14449805201243c8406f80520124037405180920142220c0490f1d0e3e024877e86a701243c543258092213a185c02900922a72180c9471026250a17cc62513c10bc6192836a853711e40cc85e484e714dc7bc42678596099c1634169859605a41634267870a03a210ac623135500ae3b2855b005507ee6e280648263000c17a80b914d201e46e489a4823b0ce46b38cd0822f0c141858131022d02260c88816805b308c2f34029805221c2015ccdf001100a6014884910a202244328861005600b4636811d10da1dac41c862f145206ae5d5872505322d3a08ec02b10ba0224432886110a200b4636811d109900b6428802d09b22162016c8610d0221b433b886900522124016876110ea00ac5f5885c805f189c55c402d90c200a4424868b145221443468b4f0e4500ae430802910822122014c02910860b5c016802b057900a6428802905c20b8c41d883f017e20da014c08910ca214403c81e91b1600bc43a8393005a00a40d585190a3a213441b8a6110da07ec41d862915a907ee31c804105e208520d5c8511902362a017c8511b1606ac42e8517005d06ae64081ab1076022443288510a3221340fd869510c218c41ef8c031ac201e20fdc8610a3a20dc28c884d0a261d34428808910ca31b4473866914ca2bec43641ab90c206ac27f808910ca33fc34a874d10a2136442a41ab9b16214203ac1ab0d8601d208ec627023907d6201863911a100be015802f0a122bf42c78a1910e9048639f873d1c5a16ea086ca81021a16ea08ec4110a3e2f8a046c2f11489022e17984410c7a06ec19b89fe811320fc43888611c8a186430d86210c4621b4426883b0d0206ec61f8850810f02e427e85f91aee3392035c635150e09cc51b40699cc6259a033c0af120101661178227024204642228064809b01f403f8379071d012e03181c68033012400c80290f190126035806900ce0134024804b13620be408e806b00d2019c02680490096022c4588a21010e016440e861b011222b464886951db21982044c08b1162019c034804b00d601240268059103a186c7c082f880b3021c02c887d0a9e2202043c881011622c451081fb00b221f4043888d05e6110453c88b4810f0be40e2811d110a07ec0438b3f1111021e04388ad0cee22d2043c05910fa06ec334808b116228840fd8087011202340fa88a90c662c7c7b7847d10f2039c1338e6883eb186c4f8408b95120d4c23b888d0536016443e863d05f204740fd808b01120c0445c8b1103e90c061a9847712d507d63b1830110161afc22481f4822b1a04514811488ef1d1c14d805910fa18f417c811d111a1d3445c88b50d02349c18082bb0b6e06cc0fa429b912a228414d88211b150d4e1a9876b11690d4e1a988b4889306842fa435380b221f431e86811a220d4c23b871e86a728a4390429b80b221f431e87470eb21d2c44688b9116a190414d86811e1228a455f42f9912a0d4c17c874700b221f44968a2111621abc450889111721d34224888d05362972448c2f9125a2884458889d1122016443e89d70c4222a435f8e1093af24b444e8891010e02346c58519143a105a496c06b00d2019c0268049009626c21a9c05910fa01ac0348067009a0124025835312591abe3ac86af111924b649682f9113a22c45108642925b0be402c887d0c6e22c43a48755117222d4450892d0da637fa17cc2f914951a7e2b88c9a86a718f44d842f980d601a4033804d0092012c4d8889d112214644eb88a100b221f4043808d0d3e21e450e84170c42189c45488b11c2233f434a88b90e5e0d4c1a482f8943b016443e83eb07ea37ec45449d79496208628b882117c125ae1a9888c925b1d5c45a888d1a3228b21a9c11d110a07ec1a98e9e914b1d8c4968b3d0d8a25aa44ec05910fa000c44088a50c7e288a44cca3500051abe51a88b48237046c03242f985f2223234fc11d110a07ec04380890d5d047608e88808c831d543a588b1116a22e43408a1a823b047402c887d00061a7c37c411d823a016443e81fb010e02243208878904316142c7889c8c8322941338bac855f0ba4320411d823a21e428e8a4a83f7016443e81fb116a0b444408339055e016443e869f80d601a4033804d0092012c0dd89b0823b016408e887c8c8318fc6b841fb911a0b8c43c8881023b225405fcd5f035a01e202cc9d705b60b841728881110a223443c8059113202fc28985190a2e299c44a8891114229cc35940bf80b2226405f8089011a0474450874b1439047602c889913ae0b9443c82e1111a0b4405f806700d2012c0358049009a07ec40e8191149a208432088910a6e1a7c3a38749116222d408e8d088d3f019c034804b00d6012402681fb103a02fc02c8899149a2084320889113ae0b9443c82e1111a02fc0338069009601ac024804d03f6207434f8b071162160c5374a4d93ae0b84446881b1169)) (q (ReplayFast.packedGroup 6 0x1d5447c8c6d120a2dd466e890c821f1614484875515a6157450d8c53121a30e439640d981a219640b8843d01b2158422e855d0eb20e4c2c280d1086a000c087828d157a311c4868d810e5a20e434a865f1b390a3606c855d08ba10f42b08171021e034421a800312120a3447c8c6d053622dc001831d07ce1d641c988db1322172a14dc3df0f72054a146c43d0b0a10d4146859308720f4c486890702562412146c38702ee189c3fc843504ce140434a864d0cbe241a087c7f90eb20e4c21e858509fe03443348a390cee1a040a28333120e24246238439021e099c47c4171887a03642b0845d0aba1d642c284ff01a2000c62987270cd228e434086590ff2241c4848439100e243413388f9021e02dc45f817f02e21742133c627070e207455b417198a61d6427f80030cd228e434086590ff2241c48484b9100e23e4486810f027602dc45f8cf711e6295441b88f4821f000c1ef839307ce13f403c88db0a6a154417f864f120a07a413340d98eb210f42c280d1086a000c2a585cf0b9a043c0b8817f095a116424180d9117e25bc1468cbb0e4e28e405d814a851b0f84345848081b31d642c285cd095a173c0be854b021e3c6c1c986590ff2036418e828d053619a451c86770e360ccc48388f5181a0c2c357890d15d2195a14dc003169e0e4c14d890d181a36041f08f368537000c5a78393157a242466388f907be14d479b84fd028a0d0a146c31d0ff208dc12b833104920e3c47a8625069a1abc332890681b31d642e781710cb21fe42e684ad02fa3c6c00180d9046e1a341c786250fba243455f8909198e23e41ef82558ab201e206ccb4f01b228e403283e10901036605b814a81a310f42a0800312062064068855d0af62d3c2b98cbb046e264c0c5897d17b626fc06c89490eb2095405c829b1346152c66387c71e361734087895b02e205f42588ba30d6623a4315832b123a073459b82b884ab000c0688573132603644a48759031610f42a08bdb0aba0a3206cc00301a215cc0c589bf087a15045ed897d13262d3c11b89030aba206444c89a30eaa0c84467825501b2269a12ac8cf13261d84502825511be1352190c00301a2240c2bd8cbb0aad03663ee817b01b10a6e00180d10ae6240c2bd8cbb0aba10f42a08e0d134e25e444c829a851b0a344c9429b93261d2c21e87c1101d0a36467886b15ad034600184d70f32240c21e8541000603442c1832117b6269c3f28a931a9a36f43af8bb919760d04299829a81a325f43cc8903087a150400180d1065e1c8c146876d0aae264c467847f09ab33dc48e447f865e27746188df906ce38bc4ef8d0508fe34ea146c0d112060cbc4be8799087a150421a8003051a13544d38dbd132616e44678cf7123a29541be8073059e2e0c03c45b9865e1c8c00180b91c9e322403c8d551a760c6439b89cb13f62d5226ac28d12060cbc39187470e5a000c34a8c2513f601e2146c903065e1c8c4be854100061a1c524875d0b4a2a4c37e85b90176269c4df85bf1cd21e0c48e82e91aaa0de425583eb165503464818003102a269c6a6894901a21d1c3ab8db5134503464818815134e35344a487990cd210f400188170e461b446da8eb301a20c744d089a308ae11f423c8439051a02e427e80bf0a6a14cc7b3428d934625244d3893312fa2064467878f09aa0b8c146882113250a364678003076a05840cc85310bca256c146887f0a36363c4cf482182fe31741cd839f069e1d3240bc903102a269c6a68949126625f43cc8669103210f4001871b0ebe1d744c989bf1346205c4128c5d104202e422c8837119d20964be89a3102e25244998819120610f40018c5d104211644128837119e02fc4748ceb159d20de4ac82e302fe1d3441b48259292206448186950dd22c041f58825119e0b8c0bf8837873a03e41cf4825800601e405f82b50d6606847728617133d20864d188190b9a17442af817102fe05dc467874d0de22dac5d18cea903b05dc3a648178916140a40ac7991206205c40a89a118921d1c499873116063a24618891c902b000c40a8a35101d205e48180030176277c52489a1102b28244d1481384360874065480f926621ec4a44799887a1504001879909ae000c1908bdb1b32269a3ccc90300061c9c19c8949067e1c7c3a38e6f0f0210d43cc8349166e3a244d3875f157a264c4d184d7137e203c4ad838702fe233c05f86f905d6351a407c3db090212b42e8817f119e02e43e9c53509f91e6648187270672252438f87470f0224cc3cc8a75134d1e6648180030e4e0ce44a4831d0e3e1d7c55e89a300f2135c4df8795017e135417481db04cd1e565fd88e88acf0b8c17088cf017e23a2246c4d904cb099447f8659131510f613280030fde23fc353898a84cb000c26c898e82b32b342468bb3069205643948003101e099423b86250fa610f42a0880708b61e543cc8a39025e159c1c7480f8cd21a6432b4567842e08642b38d3b09ae23f23ccc8150a4e203a3cac9790a4e25f222dc9850a4e266a00fc45b003d1e363c680088f231a0c2fd478f919e14744be478d86f632da367c64f05f61b3c705478b83b21eec2f340578012015c13c881e8f072524412899283a7156c1a940498092074a2ccc04917ad00a601480490b31032e014804901951196014804908c9166e01480490b35098e014804904c5) (ReplayFast.packedGroup 6 0x66c31789ad1af2388406540d9921608244d240ad8d0615c405640c5800602ec53285f9037a339403280ad899a1202043c00309ea007404380d11216269400183e1079a1b8c083804711de17244b1843d018a235c01d82e518361b8422c8483097e1f543eb87d90f2602b47348e5b1276254406c8685183226b426b82c081b320a400184d700ca2614097895900a2156c1a6823a815b269400183d907c223bc4b1890b035206f40da84bb0fbe135c032809704be261409780ad0dae156a062c9a51216000c29985ad1216000c37c8e69056a396c492898912760c744a8834b19aa2aba043c0d10006041c1958962803b0344083896300060cac06889a5000600741f083cd020e258c47789b7018a041424784f51216000c1598e691cb60ad4168893b12a20c7406c829310a62fec492834d0df2179c46b87bb00761b845fb85ff15a9007606889a5020e258c06281050bf2000c485833d087a0564159801d003f14cc043401d81a2172419482d10006242c0838963067a123c4db88ef134a10f446b803b18ee007c3ef81ff033a2564312855b0bce1e4c3cd87b10f7600740278099030a0e4c18782fd0c8e0adc2fe81d8803f0344083896300760b44247890b00061ba41498419082e25dc1df801f05ce1f24492855b188a33c20acc48f136e23bc4b189a5105202ac05c80bb0852235c662803b05ca26cc63b80f7086e1a5c0a684d70c4a179c4c287cb0f7603345c486e917ed031606889a51216000c06285ad0cd203444d280030bf20f84068890b134a000c33485f902b213d472d415981a226dc4778951134a000c08386690bf20f642fa86470cd2034421e8435000605644d9812b13762e846c5415985c2117c068810712c62694414890b000619b43288159015602e403b88d701ce066c01d8a0b01ee00740bc87a50881056617080d11052242c21e8e69056a24ec18e80d904da0c240888450818b034408389a5121610d400180c51366056411b85f9198a19e410e4237934a242c00183e1046e19ec2c885810c8e24ec09589bb1ed238ec4ed8924846f242c4d2800307c208da0acc0d10209031606889a51216000c2d680d1134a242c00180c502b23da450085f882b303140688333134a242c00183e10006056411bc065043b3da410bc0bb1cb505664db86571ed21bb410b8dbf04b1031621e84390876192c08380d1134a20a448580031e5a05641f083d900ca08dc12b824b056a02ac05c80770852235c10e819b103e24940e280c5097619043da801c82b3034421e8437087626dc47785c9020e258c4858003067a0ccc299845b0cae3da43768bc102b2097414289bb0616249417387eb0bae3bf2199c00301a2041c4b1833d087a10e421d89b7043a0ccc492433d8a32135c4c2433381a223bc21e8107134a242c00186570dda2f0412e80871b160c2e477896311ae00ec16d882912b203342288429026603d210ec9b71052242c00186f911ae195c7b486ed04ba0b9c159879f015624ec214821d0196362a083c0d1134a242c00183df020e19a4185833d0a620ccc30c85ed0c7618c431f8087136e26b409f898d11de010c4d98887124a3da45788e3b07d61eaa19ec30b020e19a406889a50006242c21e854113360ccc30c863b0c6218fc09f898d136623bc4d689b71ed22aec4f385a9124a0714042433380060cc61ef830e864306ec477430f800601e40da85f68617041c06889a50616000c1ef890b00f206d42fb82b50c76014c719853109f90c2e3a3890b000602ec5328e611cfa38cc298807909e6289c67781b5178621fc53e80088413000c0a9c5ad0bf1041e06889a500060f7c2fc8105800626942d6890a81b30d3c5fd40d1887a10d400180d101b204141ef8659120215cc2988d8b07ce13f44fb884102a60c3c61c8ce917422432082c0d10cb2036400189010ae60414393843d01a2000c06c89010ae604146298907086e10ec6de890d11f21fe451c868b0d0204bc4848c390c4e1d2408389770eda056442d41078e9210f42b186a303be1142082c105117e23e43fc833101a210f4001831d020e19a451c86770d021c6c097833d120e242447b84d7087210dc313875705c623f44038959121a1d345734107800603644808d99121a15cc068843d086a2104538871f19d208246c088f5020e3032104c00307c212042ed800307c2018427e80bd00f1041e2a38332820b000c06c89010ae623e419880d1087a14cc4fe807909ae362c4208105020e366453889090c4e33a421e800301b224046cc890d0b2e23dc2b980d1086a0c2c1f08481168e17e42f984ad1a6a06bc19086ef0526236a083ca390d161a0438d818d1909041642080030a6615cc39187271b7a325c3a38a39121a242402d80b7031a2dd406184fd020a24140838def0d9e17ac1048bec86670c745148af5060d0cc606880030cb223e4195c5191b15036606c85170653362c00140d9800603646c54321921a30e43178bca86173604623428d8c7630fa0b8c0030ec2043e50d87210af628a206cc43d0b0a034400180d912ee19640878a390cee1a042be833d120e24243aa8acd1a922432087c43501a210f42c2800301b225dc32c810f063a0ca451488f507c215ec2408a1b095a24343a588270e5a151434a8309042e194c61a410f81a210f400180d912ee196444c8909021e))) (q (q (ReplayFast.packedGroup 6 0x314c1238b4e86130c2442f430f8e060b2a184c9bd10c602e428989c70612145c190830f09f90c864de80911ce90c3e1ef899286171d1c6da89e48613362c4de42ed8f46179a16fc401098a10c215ec6350d7e01ac6f341ab86c2322a08acda50be610cc08a8a970d2104562f98433085e19e463340f78d2a3382047c73f011e197a059c08100fa1702011c0b30e761a9c01140b3951e19dc059896f1cde314c41c89cc81672a3c3a3802301ee01e42ba8b490166314a011c115035615cc6298a8f0e8e19dc15e85f900460f840c58d8112ee243447f88fd14fe23d215eca8f0e8e19dc42384d90cc2062c34a890d11fe2e8447e41ab8c66353c0d78078822b242c547877518c2171c0d1807881ef242c47980f71216206c4808909121a19dc08a88f51c721fbc5a788ff197e162434a8d38822b206c480835b13b628c434a88ff0ad633ec72440f793ee03da079c0f301ea156c099893c81ef1a043b588390c5e28a408a81aa81af05fc16f89d101ae03da14bc8cb0b0a2332142c49f11ad09b604e87370e7212aa024c959009105c63b08170849f05f40bb81e482e3000c0b88a390afa2a1211dc57b169e1c741274091812201e2005c0810d8a002a091c76106e62a04091850b16ad041611d81050131097e0d687f684bb0df47b28a5484b3071459f40ad817202b212ac6cb0ccd09363a78982846f000c2d685f4843b0ce466d420d89fa09545a7420980f2135c0f4801483b302e417b81bb056506e63878bab152a1342083c01d00f103461f0879080af09440dc401d83ba1b72000c00301a2242c4d2810712c6000430c87110e2e18b4313862111de26dc4d681bb01b220e460c892514ca251405d89511aba39a415a804512760c741a58399050a08440e28d0c8003000c21e80d10002266c00e88d700ae24940d9ccf71b15056635f8c04820b1e74220401d81a2015c49289a51216000c05c801d05a20b6c19082b2803b034448580030172269400e897705ea02b200ec0d1020e00044cd843d0316015c49289a50ea626ec09f80d10002266c21e8003136e00742c28d8a803b0344000899b087a015c492810712c6147c00e87531052000c5778387096615840bb87fb130a14545808779091614045c3864d0d69015e00e80d1020e258c00089a5121610f40018057020a26dc0ac819b8b5a1be20acc9511336235c41686b10a860e1a082c0d1087a041c00089a50006041426b813f92c6266c28f8541130a238c74b8b010d7e0fac2a6410581a2041c4b180011336147c00e843d00ae254448589a501b223bc170854113762d140ef87dd1b2e28c4396893b0692123c2ad87a1020a0bac0018bf91d7a20e474b41059336235c416803b02f6026206cc63d018b0ba46b840579216269400182e717a2017402b80ac80bb27e471d40578006242c05c80ab1336258c22b80570a92017452d8085018610a40ed807880bb26dc00189a507260adc2a089bb00ba187426b88e080bb242c00180b911ae02ac4b1851f105223bc214803b189a2e242c98a310f960554392836280af018c48580030172235c4d280ab05ce2f445328bc7026e06a402e88ee803b000406889a51216000c3a38e33071a070c00e82e7010a2f4453280c50172093417683a90c5e07bc0da8057092d031600182e7015b372403c401d800203440e18e33134a242c001801d005206d472d806100af018c5e3402980f2000a00ec0d1124a00040e1838d1c66041c4b189a51216000c05d8a65026e202447789ad1986362a000c0d1020e269400180010e2a0074014805709ea242c00183d907c224944b184d7130a02b472d8dbf0bde155c46b8cc1019a26b415e80b1838a2fb2056c00309ae343c73e83e9114a394c6f980878d7e153202bc0d1124a007408389a5121610d4001832900f2082418781b500ae1a0c31780c5135a39a472d8d5a80af1d1c4858e611cfa021c2de8a2719de1b4c02b408791de258c66189ac80530004389874701a2041c4b1890b0052398473e82e714b602141b980c304e20ee40c48b8d06522c5c4d6402981a2242c000801d11de1c4c08389a5086a000c043802905ce2f4403283e1015900a606880010e8e343c1da86c70d8a00a2043c90b0e8e258c001806300be06f434286f91c76306446b89ad007608241e6808701621c2c72b84fb09f20582058c963095a106204ec3830aed021e001869509ae258c17c8984805321fc773401d8e8e03444d2890b003a0ba46b8863d1cc202c473e401d81a2242c4d2810712c6000c00e80bf11ae00a404383e100ca01ec05d895109ae04144c24029934a242c00189b71cfa01ec17983e110662c7c71a8328803b017c031890b03761d1c001807b017e39f4022863d14ca0a5c60c81b304221fb4383400181a226944858003003a03641f083d9017e362c068890b000601ec4a888d705c6041c02289a50376041405580bb00ee01940cd8001083a0ba40ed820c800313fc068810712c6235c2928829087a24947c180cd0a8e32941f6809d000200a2082c1bb175a39a449282d512750366068890b134a00740dd85f901a2242c4d2801d010e26dc58f89ad0006041c4b1813f13660fec19440878c7a0c3a00ec0d1020e258c4d28829121610f421a800311de007404380c506520364342866f19ca26cc27e843b087214cc03c830f11ae) (ReplayFast.packedGroup 6 0x48e39f81230e8911964c2830915f9117e3b185e488bb266c41684bc88b7242c06c89a488b31afc1da444192ee000a21dcd8b00f22bf40ed8ba8887300d4132439d997225220efc17d1039060e09a839d148e077c0c1443592860c044a588c30a3624fa078c1a301e110c60238cca885f12a424e85e0868f05241a3411b834a046c5c144199b463a82139c52104e5102634e8e9087f70b2c6a58d3687eb07143db43ed8b9a140c242846487d332ec1408a3a81ef36a45fa834901f2174407b883087cb074435a43cd8c5208021e3c0b91c9d0f0614987590a4605fc6d48bf5063a03e437885d30cd22ac21dfc75d1a450c3635c875d061a1cfa1dcc6b910190ea625885990ba10e960f184e706de2c3a015c765005616ec3638d1480571d9468d802a87171024475437585ce0b1a198c4e3045e229a187c9df0e36361a15ec13d001d0a5e0b38282851f0c3c70084050c2d0a26698824787c2054a113caf300f108862678763057907f663483f50c021424350877e83ef0de408dc24706350166116822700b200242218877023507961b4882e83a71dbc26384cd001236fc66f8375052a29aa0c2c14f030906563b3889f19de289c369800882bb0b9c1b783b1032a057445e41bf832214cc34f8dbf0aad048e43f8776814b1d7c2e183c1014a1d0436a887e804b00944fa809c822b000c05bc3df0c620cc405b81e50a6218c41ef85f707ce0cc476381bf0c2a045429a851307d613646c5812310ce246a091c4d91b16140c28380cd052d0456318833114be0454340890a822b074c05b863107ce0f7c76385f7066206fc1c584d700f2297c0fb8043022a14c417f836f059e03a403e890b0cee048c253411587be3b1c318820d09fa339408a41f7816e0f7c31883310a6a0796106890a816f0f9c1ef8ec70c6217dc19881bf18060e2c52f84ef03ee07940fe80b701f6331404e8f4483fb18c452f83e707be3b1c2fb8331037e300c27781f703ca074c279838b00f2010c05e8433028a1f0c4858cdb05fd07de1ef8a650dea02dc5f241e589de0f9c1ef86310662297c0f2833d0d16010c664884112b9079631883311215074e318857506ad05361798d70821f19943308e8f0946224a077ca4111f903562c681d91b710036491800d1249021e34e8624801b244c0068527122e14cc07789211b3236f42b98669063a021c3ab80d51221021e04380d590822472043c75f0c4e230401a89190a261ff44888db707f6256448f8ae7010e1bac25a84ad095e1d34097817903320e6c2f28349012f363c43f40878ebe1ff434a84950e7a1cfc1e085830692243c2828c6910260c12006c91301de248401a89190ffa246c04b8087118214fc06a89230c4e12e408789111b6e05fc00683870ac2157c2c185870b1607943a6828e821f249468e8761123e1a5c0178669021d03564928e0d11e5021e04b80ef1242144c2958086812f246c3ac89250eaa244451a8922810f03b43018035122e246c489891915fa2c043f083eb07e2021c46e809712461afc2a6891c812f12cc3fe86270972317c1c3814d01aa247470d84db012d035606a82210f521a7411f838e810f244c01a891909662bf448e8913006a246458083f107d607f40e980871245074e489862d03ee1ff44b484b918be0e1c34e8c5b029a074a0fec171124903be28980ef11ba07f429985350a56246c30180351232245c58087e107d61edc0ee807883fb07f414488ae851f3d8c1ce428981de237448e83b90f7107f64928d990cee2472077c91d01de1ae40fb866f0cc201c4602891f1926244c0fe89170512180c6b6891a85131d8c513873d0baa09120fec0ef074a2492077c91d077200d448c891d124603bc489862903ee144c0fe85330a4e230448b8289123e191c1fa84eb0be50a26489892303ee00d452186c9025624443308a0b00e206a430b85f907c230f20fec0351232247449180ef122618a40fb8513123612e40fe852b118200ec60d8417079a0fac2f985f90c8e06a43648617038a2a8a0fec91b03ee180c01a891712322c043f083eb0d920ea430b40ef8c5207dc28987fd0a6a0f7c298852911822f3c48d89170c061d544ac8afd160205ec06383b918da17e448f81a9141e0fdc19281f903fa0a2414780ef096217421dcc67712490e963ae83a4875301c4330437f996227d2186c38106fe0024362867113ea1284331830d0e410e9633886b902410dde35f862f17fd0d9656d86bf146e184c252809c86c71b9c1b2436186ee07521a6c2e5183d0cf651c80b704190cce31d83df0a62133c1f38be484ff02d44ff408d811a138a13ec2e7099a131c1b783b283e73cfc1e34147828e17a20f8c1f103e609f413f87968657143c2dd43218d922df4150c49309c5060e150818285db11dc3ec42a188921eca038c27700e10a1e0d081ee84e700ec4e840e384e6038c679853c850701f41c08cb6848f04f43f8411d98423ab206bc03b050e0bb406b407b97be285c123807b0e3219dc4ef867d023a02ec45d84db07c901ee123833901221c9a01bcf77142e2f7c51a84d900f638e45a7822717220a841d2803714d101ee5ef867713be19f45e880bb00f60e946448d551a75091e1908a17146a091c4808c3b164e23fa123ca350506091c48143219eee2432123cf77142e19dc6a785f307c20f645148487138a)) (q (ReplayFast.packedGroup 6 0x242448281cf120e077c33480011775077e4808d990005073e3af8a0d0af223d40b888f70cee170c54782bb11e6094c42283c311b505be2f985f90c7e211a0aac0031b32242a00cc4b90a3e1d5c41886eb0dde0a2c00c83f30082162c2f3878901f2077c0bf84671d6d03e62e98469018f15843a6401989721d5c377828b047e20c428f84170826119c25b83870ba6162c2c38561003100e621c803911f2241428a895f11f902560ef85d2808312e42e884b303bd00e60b885c9015223dc4848757139224143fc843901f200e4063804111b60a4c04a88fd0612019c0ff83cd16022bf40e785ff10622b3c12183ed02de15840aa84b0812b03e44e4817111ee24243ab80c70082010c46d80390b9202a44828ad5038a074447980df012a14442718ebf0b75010621c836502e2172447b80410c7e22fc76d817f12be172447e806716023c342e840c781f21724063804106d60f9c29d40f9887205c447b89090eae0d9414d80c70c7e0dac28985c911fa019c58083eb11f610b429a84ad154e22fa063c9c902e223dc48487570b9202a428989050ff210e446d829306d623f40338b0115fa283c1fb88fb0a6a22fc0bf8da9109625640bd80c70ba2316407c8325047a0c8a1b5c52911f50a6e1b285c906d60a6c48489c9120a0ddc256842b07d62bc4483825b02e223dc48488db052602a448588db18a206a442381f90cc207140e884e90a1a23ca1bbc8db02e223dc484875713922cd441886690d2a22dc3308121108e31443bb429b887227240b888f712121d5c1b2836b11b6172447e8b0107d610ac256846d166a20c433488b712160a6c47d436b87ce23ea1b2c3df11f505c6485817112050d5e31a835686c307a41ab427185ce09c2118c61f0461084e07082128203128408040d58c6603521a6c0631ef501666a98058868f1d741b2416b83c205aa052c37d01490d0e2a0857e801f150400740118a82004219dc54116350c862a084528637150422742658a821152093c12704c9047e08f8264824b0494132430d8ada0992177c5a704c90b7e2d18264857b15a4132429f8aca099214bc44b04c90a0e226826484f3111c132426f89ca0992122c4df04c90156439805484631d442a942298ea22b3a112c07d053d084e3b185b684232b94206420781022d02080c537020107de4f28e0283e739f47b441ef8eba0dfa06ac0c501a901d631a807483ab18b41a6417586560c82017c755005d01361b5804c819710fc065416b99fe1eb20b3c2eb07d1058e3ae8376814b349c052410789ae041a09ec63505bd008e0118002824718e4408410d8eca043208dc2e711790466174821281ff14d447340eb8a622dca074c5310f550396299886e81c71d7c19d40e18eba0eb2054c99101c202a447c40e181c6038447e40e391ee0b8c45f8991011a270a070c9010a3e13fc0338d6d120a26444e182d10a0a030c6e140a980060f9c481409587fe02741674035806a1ae43ae8671191e2afc0548095145102a63ae8c8f01520c3435c8149068609246b2408f8242023a054c6710eba1ae43908c4919760256238865e806b269435c80950ec6289c04a87630d7219bc0548245098e197c01a84cd1a7d036e232899a812b1ae433780951aa601e404a830d12e9025635c866f0cbe00d405480db012a17e460880e50c76038c070826513ea04fa06dc0350152036c070827912820ee45b140e58cde039206dc6b90cde197c054803501b618ec072c5f513b2319206dc6b90cde197c0548b0501b61c2413780950be9036e35c866f0cbe2c1407180e1015218f402380db03aa1d943ff8ca106c232641d1870b012a08c41d385f901d6042c72f84f90205036e31e86b90cde197c07080db160a02a4122875d0006242c6f986f912820252071c0e10d7219bc32f80a9006a12840598c111dd9038633786b901c2354c27140e18d7203843a28ef50cde197c05480950bea17e431d84d71cbd038635c83ee81b7153431781f2815319bc1c84005800a2692036c3c50bf100161be803504ca01b406d80050152038411481a510fe16ec167899b1cea05d44c240a986fa038c16780a916f232da054c37d01c60b3c036803501ca09dc189813d015103961be80e30592036c013800500da002443f84a509360394189813d0756048c2a68a65040d039603680350466017c054c0110151038e06d80050a161c0c26d897481b701b41be80db01c6039467a8cb681cb00d43f8805f027a2d4465740e38d2a0df416781c511261b1436983a11359036e036837d006a03840d280db059d038618982bd0635036e01a837d023635cc036822304f6002436284a9084e062c07482ef05d603fc07e8777085e0d1c070800f14a901b61be803500fe01f4036816b02c607dc06d80e5000a3b9c3c6831501e21a543a38013023635cc5a480e31dfe2f9c08c8e1b0c662d7c108840b1e72107c2fd4119936e23bc17f862916363dac14440e38de61bdc2fa406d86fa0b3c0368005172a059c590406d86fa0b3c0e2869501c608940ed8b5711de01b44d640e386fa0b24167807d00fe004c14b82831dce04640ad81ef0d7e183430489cf1bca2cc42f98b8f0626014c12b83ab00ca3ccc3bb84790bc2136c07141ef80fe004c1be82cf00fa1b6c22d81ee80b3198402c865e840f0b2416781ef11361df410387090eed) (ReplayFast.packedGroup 6 0xc8202bc0bb0a9e18cc58f83e107b2019403b81dd00ad051e0328e7f056214f40a3422b9b4e01da109c2790cc9049e08f81fb177e049a0fdc2830cbd07be23a83e2835f06bc0ee8ed283d734d4137417f8d9605fa0f0c0091b363d720e7c6d503c105fe14b865e82eb2b1c271416b8ec601fc04084c70d8a117c3858705032618f402f829c82c71d041da86c5013905563a3871f1a1d005e361880314c6002426380170e11048e1758ebc82130a7c15e8064820f0a5413d870a81f30b7c2f040c784063ca470f400b8a9e18bc60c81590d7e17cc0da8e0f03da153400582750e12106c5fe40b18c662e72057c07909e2004c054c1a1035e0bfc02540a78b661dd43178208812f25c403b409589960f72047c319132e03c2041c07d01e20132024c025031619a40008439134a10941848993140e27944d1897d011e020c168801b1602355c2c289c1132a26844cf88cf1dc619b433583f90091023e33489a5084a264c1758083938210e46ab80c3059607144ca8f06808306b42714029918a066c034400b8da6002c2a640278ec6202a005c4a50932378c00540258cd20004013802506e602741c180410052268c036c6a712e500a60008027004a02743698dff087200a40918ddb19fe256c06189930a3e2bf41c5897c80530004013802506e602743698dff069200a44a488e9132636a44678795063a1acc4b64041868e1d740f78a7b053900fe3af8038804b00a4000803f004e0094334896d008207a41638e930122305c3938781054e01666d781a6808300a403c896c8053000432c80278cd2000401380290e821cfc01f89a51d26182411b4029813a1b4c52784a50051009e01280050cd200040138737054201044d282eb070a1cdc1c1809d06e610e42a7819b1b0a0cec14782c50bba028c1e5840500da09b42a681bd055a1ddc26081fa80831cdc1508385070602741b980050cd226940738d850052153c1e483eb0932002c0208bed12a2235c47789630c32118c61486e08017153c3178f290015012e0b480a7059501061e482bf03d2182c03c80a31ebe0f8c1a282b0805300a430b4027804e00fe1958ca9182e3794004402780020094013802983d200a2018c4bb11ad009e002866912ea3a4c03c8c17134a207c0da85f91b5e367a012c66900021b24330802503d60c0c1c188ab0456101c059875f00f225d2012c66902561b2401a8025007e009c1be8059147a00c201fc6c90cc204ac01a843907fa00c40ba83cb0082027401f831b00963a4a020c6c90cc204ac2508dcf08863d3c6518e6f00f2017c08440318eee14e452d85bb1269009633486c9025638240048f4f005100064858083011e00940188013000224043af80e3008200e2041c08f11b605c404189090002240401288f70daa21fc485875f0e820d2448185b51419023e01883c9012a023c01281710c2a07140f189c311e600943698001120205c447b8b3f11ea1b6404b8038812b0254012408f804a023c0b58902812f1d7c48540958c66240a047c3c90061020e0128001120205c447b88a50ec623d4041845919fa270c12c88f28107009435f80310026240c31783350a990146012803100260004480817111ee1d5c484890b0d7e22941ca80e10426010670783c90c2d00c60128001120200c448488a502e20144020822080a30004480803112121d8c01286bf02e20144481862f0a9a15bc1084051804a00044808031121222940b880418426242a018c90b1206009408a80308073025c3a04031804a240c01886330072138402081e309c62fb2020c171004a000448086e3120600c4319875f0af228345a38a2b00a628e447b814311ea270c479840f167e16ac05840398c6602dc083403180022404018866902a900c60b888f711b60a4c314899112060004480875712161d7c506831d15cd0006012800111f2000c05b8902800305c42e480a911ee1d6401287f90872147c01c8907006219a4000890b12061a044848c0917d2236c32a86950d3633fc708804111e607142c18083057100f628f875909721aa40474031804a00c4484803d0b062b6c485403d8062242401e851f02e223dc3ac85cd095a242c01280311212058c481403d8aba2af448540318072241c28f81710b9202a447b8759004a17f43fc84390c4e12e401884b3070e1aa40bb817f011e19b4043838f00a21a6c3c387cd1c0e00f45c4408f84ce1a6c01740318a3e1d6431384b90ff2162c2c38585011e30245f4826308121e142f387cf012a1ac4018803d086e11ac20b83cf07a102562af80c6811f161c2c5851f0eb2189c48584b90ff2021c2e980f915960e7a043c66d0cd605f4127838f010d00e601c895f015d00e60b885c9006a00e43bb88f701522424012864b0bfa1fe447d8d8b00cf147c3ac8627070e05dc577855d09721aa421c84b30e522c041f887790a021ad413586e48073147c0b888f70eb2172401a89090c4e009436487f90872294459988fd00ce023c62f8b01096619a43bc40318eb2147c25c80951811009648189050072073c018802483ff1aac50f41df866603fc0a4ca65192500c6001890b0d023662012c171120210e4485875d0d022c240188b47029201941a187e304a607bc14688f90476134431085150c7a1c2c47e86950d8e255c2dd8024839f00e448583bf11f500e648580391202)))) (q (q (q (ReplayFast.packedGroup 6 0x10e42c288011272243c49581fd00cd00f659b87fb12fa08ac5b5839b0872115c4c98585160205dc40c895b134626841f880870079012613384248037005465d857b001a1fec11586a7067e0cbc00d8953128624fc02489470602294c54883d306921be4175894b16be351a024c015197615ec00687fb0036250c11586a7065e24a44a980bf091a099c50886490b2e15541048a908037005465d857b0d4e003411587fb0036271c02482eb065e123408c834900960154041898714ea24ba041cafd01860b22025c99d06a224c2024c015065e2c643fd801b0d4e0464246401b802a32ec2bd800d0ff608ac05c86a7067e0cbc29980bf091a099c03c84fd142231bc00d86f91d52020a00dc6490036197c3328695038e1b7452b8128803709ec4d3400d802a003400d80491c1a1a9c18e823503ed012665d857b06821d7c21280e308f2135c0b081990bca16bc2d8809d11263a4a00dc4410036005426b86a7065e269c4c9897d13c624ca00dc00d002a32ec2bd801b09ae0f6c298804900f213f426d8a930cfa0aa402581e9034a043a00dca93002a1a9c19784d71d5e005465d8457063a08f4462801b091a00fc08880e501d6254c520894281d70e64075839a8223232452088d881d705cc0bc40e58d4a25944c380c187e21654281403f937229044c1400d801a0054353832f047a0c7459b803e80ff3ad449c403f8882264c1ce839a801b01fc7068439002a32ec2bd86a708ae0d04197831d047a1d7c21286d10cd211e4024875b02c20034293881904ee03041a4834b007e38c2060c305060e307410c821b0226044422883530ab61a6c32a407f802a0cbc58c848d09ae362c520824312a5012665d857b06820f6c29884c900f212340b080130e36120413284a100fe064c07540158122012406080b90d4e0f1c00a8e0d19f236f439482b503521acc325823d0ff61c9c6c583090cd225244c9891d134623a41c487c5159e07e424a826907c900560488015018202e415a83c700921a9c29a86b30da21fec3938cd109fa01e4334867103421dd467c818d1292269c4d188e9029608c41148e23133e1a54072841f0c2d030604880490e4e33446298671017605946de80c1056a0ac41748cf91aaa32bc40c88cf1292264c4d188e9078224ca060c0c1009105960248cd101761c9c338867d0cd2314c36880150eea14c426b84fd00f212341878297078a097c0d181651292269c4d188e90462267a0b2c04d063607840c3814b00e605945ab404d9e9e0952024c015009a38343538049012202e4115829b0e4d0126048804d0d4e383411181a705620ba415a80491b7a1c8c393834d147e1a3c6a2847d09fa362c125843908421cdc5ab80c304b3355c4c94223834e3e1c03c41a78122135c02687270cd236f43538e0d044609740d38235049725244d188e9132a3cec4cf423585d2093a0d3c079002607a402582ab034e092c11a80b31b59088e0268dbd0d4e3baa026c04d002a354405c82750cb20f1c6aa86b30ff612344d38b3b04b1013604887fb0099082e5d0872d0b1225ea026c015009a09d4246826d0cb21c9c11185a51d9e1a2414b82b505620ba46a286111326269c02a820a852f01e47c28d8684db09b413ac5730a621a9c03c84fd1b2a0f6c549868f0e4d013626b809101760134111c22304db1dd4391426b84ea09b44a1422394921c9a07cc2370fe50136026848d0d4e2a4c041c253134d013600a85730a6201e405d87811a4e1a9c3c7826b0106010c026868f08fa11e40748d8b08660fac32285070802030c1528b56809b088c7a5804d06f232b400784c301f109ae3538d27091a362c13a89a6802b024400a42638702004208cc259134d01562c28589130d005602a8cd118a61c9c05d81191b7a09ac08c8dbd0872015462987270ce21b443fd8079061e02fc0d08649002a264c4ad897d0a2a267a08cc05518a61c9c3388cd101761b443ba826702320ad415881a905d21924104848d1b1613744d38b751345046602a8c530e4e1b44338877504ce0306131807880ab03046de8727052e1acc26b8e0d0d4e21cc0228669087201e46c5829d0c8610d44c981190b0a2c0446983bb00aa1544714429d80f2004c10481e90c920ba4025429789ae03043938e0d0d4e36f414b80b900f202fc6ca8d510c92351436e8f3085370d3434742979dd609aa147c93118662c72129c28f0535030626b87270d4e1c8c06086b3052e09ac1298774852f1a9c4d38a93091a0a5c14dc94d1286201c4a74297818212343538a930be20a3c04186491b1608244d48ba0851f0a3c4c08983190624ba147c597148229d4738880712710a36239832084f709d413640c18182135c2208a930d4e09ec4d34267817214cc13384fc84f709b413a848c84ef27ac49c42758b2e1fd2136c981122e2ca44c14259946229044bd4243924e23644518986818319644d384d70cb21c9c391877514921bec03c8d8703421b74060422b81720962041cdbd05d2090c20e81ad056208ac73580830022123212ec25d195e0df45c18277171d09ae45d8267878a321a131ccd101763e1a12cc3db0fa508f611e82590336159c4a4425985a208f4127836284a702ec524424f89ae01e405f81db83b605a2121c33f036d08f622086a705ae247211dc1e902d105e60bc874c846f28c424641dd88e2) (ReplayFast.packedGroup 6 0x186c63541a3891231f20d0c5a106be1cc20b6c10f00f6021c1e9807e80731afc003862f007205b439e419984223d5c04e419781ba01ec0a28a408327290403d418d8fe603b403d809113de02920c4c4cf0a5a100c0fa8dd0830f1cd40524181810e01ec120807e82fb01ec0728a4082f3021c03f807b02062c52018c59d0e610006000803082ef00046b5417380023b52002c0010009036e00080da82e3000422e416f80020a1209fc001027d05a600082c082cf0004607416580021ada0b0c00113190556000846282a30004214414f800215220a5c0011059051600088348287000474a413d80020e82094c0011569049e00081f2824b00046ad411d80023cb208cc0010545044e0008e7c822300043f3410f8002391a081c0011ca104060008e6081ff00041c640fd80023a5a07dc0011cc903e60008e3681df00046f940ed80023a2a075c001038503960008e7681c7000430340e1800238ca06ec0011a1d02f60008d0c8163000441440af80021dc2054c0011365029e0008772814b0004492409f80021dda048c00111ad022600089b6810f00044d640838002266a03fc00112c501ee000898480db00044774067800224ea02cc00113362c2c46b402d8a6218d4267805900ce339412b82510e1a1b0c0c4802c80d7165c5db40678ede18d402c84cf1882339200ac18f0029016631a853101123a6c02186c3027a2d9c14a8008807b047c33a803c80831d8c35f80350c6a14dc267806b0e1a1c1443f82510d26177a01fc17f03f6102c563826e806f037431a86c30c1d00561938014804700044854007934a00060018001146a001a00ac1e5076d001e0018007002a00040488d4c802b00040b880078006001c3538014800f001c4d34015921a001e00a800700da242400ac003000e1a9c24680591536005400380591536000433b84d7004601ec1ef816f0cc21a54105848c8047008c003c9a3010600dc000890311be0ce402c8007132600fc043809f00ce267a01fc0591206001c01b800111be30c40d6807f133e01040334007806e000446f8c310672016414086b313be33440038d55007e06c433284711cfd00fe6aa85c50382018c33283430505001e0008339006e0a0466889df11be30c402c8a9b036e059c0d6830d08e2171401f8cbd0d2a001c105409f80020b9c26b83fb013e352c122815106e9021e173808706de05744e98dcc810f3554453804d147d01fe5af8ddb074a0dc408e40679b062f7201bc001006e04c44814037806e016454d8993123a24cc1ad8b03146201fa01bc059006e248c46a806712e601644cc84d7049a2b444c14037806e020e02c8a9b1342264c566858900ff09146c140378006000401b890280cf2354291899880b3000c02c88410001016648180010ae6087202ac46f063501462d7887f013a22ca025c2e91369006e1b0826e802b241c5c2890080030004001400d9d863c2c65a400180020034028801500022dfc2b98ce90d020552000c00d0002006a00ec6330039006e220801b002a012c0068681120201542468059192623e202ccaed1209015600a804b0d022c4c41c800d00362434480805511ea0d4411b4055802a02dc00d800d014e36043938b4f0afa13dc27d80b10c9e0bec218404b803600543f98775151e16cc025835101f20a3a025c931126e24e434c8ac9091900fe222865e807b049c09286ba803700342b9801b007a03846de80a50fca208c071875f0b86135c5a380650d1e05140a1803f0a620f7c106403f80f2004c5a384d30a6613b405485f71786363402c403d807a284c00a403d89ae006c2b9800d007a14c403c801507be13f42ac803f01fe0cf46d8806509e213240d0867f01f60404152403f807a14c42b9801507be13f41f380790036003417f8c57017a05a40a281a518a60c642468253121900f600d8015091a01e46c5803d00aa012c2cb82530d2a231c33b865f192a2b1a01ec03d1b16005400d8573001a243424685970a6601e4009841914822e842ba83490d2a185c5ab82c71b22372c25280fd0bc100f624680150036003401f848d001a02bc33b803c807f243400a857304a6012c33b8c530d2a197c3308c950492071c30b88c70e5600fa02ac00d1219012e5d0872f12860d44497403f807e2904512897e807b23f44868907100e242200dc01b001a000200dc4d70036349c58c800d121a0034077848c8037135c006890d0036005401e8b19091a01265208d8a807b19dc006848d00f2362c6a98695121a23dc48488f30b2e1cca00dc00d121a09ac24640159206003632c800d002a3834220875713450056006865d0615003600a8cbb067e0d042bd86a7001a02e411587fb0036012401e86f905d6012c061897d04b210e2025c2c905960e146a28197040a040a01ec23d002a32ec2bd86a7001a08ac00d8e0d16d61fec024843901da115c197803d100a24a44a1893f129e251c1808911160212e462e8387029e0fc40c08599170e08fa01ec23d002a32ec2bd86a7001a08ac00d8e0d16d61fec02489c7065e0c7401e864b00aa27cc03f804b122e0d2c497404b88721614025834b0ffa244c28a806680ab1a9c3fd897d047a005418e8cbb0af61a9c006822b00363834024839b07320cbc01e843908ae264c0be817716020154145829113620fc44ad405587d63d6c1fa8e288097)) (q (ReplayFast.packedGroup 6 0x4fc3b18199004d00c60d88030808f008c03d80030a3a1acc0484031804610e452d80850186355c041401b80ce00643f98049011202ac03f800700360294076805b03261fcc5238c8d006211dc3e884490f661e9c39786950c4a28c403f888317de0714708806d008e072402784410526060c5fd831f18f1013e01180c3010613fc31385fd0726018404880e70076302c3748c79009e04b202dc0a50fe6091403d85190b3e32340d08bb311062fbc224806f0f5e1efc08b401b8046001c0248089015601fc3f98067003217f415b804b00da006c01f844101ca0a4c3138c8d148e00c4518806f0f7a23940c1403f80461fcc01f807b0052016a01fc02300961fcc0928ddf06921cbc34a81748037008c0038019009601b4024808901561fcc033801b088203940578245163a29d45d98bfb0d2a043c054831d007e1234084813c8037008c003804901121fcc00c82e701f20d245d980a902061c0400d40f981f2008a092c02305ce28bc1ba883d018607140a8877b0001045e08b819f043e08e40278b5c80d30454003405b91e22902024c7f30032001c31780ab024a016c07680230c5e012404d8a4109c601ea02dc0230032082404d806909c601ec520805b02fa0d2463941258032001c055848d024902ae00381150031022e011834901da2c3c1738375145e07a4061808b10ae02ac0a8413d8046091409e826f198a004c0f48af30502207c0a0853d0cb617a42f1849b1b2104f60118245007e09bc36686bd00263684177815f03dd01a6011809b09c601a2053c0a70dbe06e2042c0230ece0212096c185013104ae0a9802280e304ac364866109ae01c464a87b68223008c08d862f0eca05640288110824b008c3178121813609ba019c0230c5e17cc6df8a9707ae04b436080330d85046e011862f029904460f6807d040e074c561410d804620e46df862f01ee019405d8226810b0b9c1b98085044a2e3200dc02305ce006a081c02302fe0dbc07cc37503d209ba07bcf290045032e01181e305d20d5a04ec635031100b6011802d128a2552028c6bf0ffd00ce019811a8033000c0c58087003205a403f80f7012201ec28e810300a2022430d80cb1af2033405280f9000e024404e80fd09d601b2065c08702d201fc03d851d01962d4c05240cb80462ce452d401981ee062c03d810300a2006400180cb08820224043861b0a62001c1f383df00da010c07e816102862dbc41840fd8046096c0a940cb8006024404380cb014a001c1f382d900d9032e0118087010a245406540f7810e05740038003004607640cd8124813f008c0c882f50ece0dcc13887ea813b008c0dd8bad013a044404b409d80460ba40ed401980060064081805100ce02440b9809d0296110407080830872027c0118089087203dc03682e9087503de05880f6813b027400140ef95da01fa065c1c502c204f204ec0830872027404fc1b30149027601180830872296c0618d571b1500660288103087202c404380890106186c04e8441013e001c062807f0032145434a816100f6096c09040c580a6000a04ec0030046014400381d900a6191c04e405380460f7c05c853509fa01e40a9805315e5027601182f51e2601e2045c02301720b0c72a40518206021c04580c500a201b40778007021a000c092807f010e00d405484d700f60be434a86ad0d5610e403d808702d2024403f85250c4600d430280fd1af207140e585830186032c16783bd013a103426384ab03ba0a340b540ef80a203ba082c19b0005014606280870206024c048800700a20294086807f0006135c06bccc100f503160458441020600d40548067010e02c421c80eb01060314036862302c602440a581731c4221140b8807f007607fc28a827301ae055c1a784b302f604120b8c1730296024404180eb0dc6104400184d700f616144ac8b4b05da05c20b1c0c501df022c0778119800e046400140c58106040c0498173000e18f40488439018a029400184d7161601ea049c023000e0764001408b810e040c04981d7014a022c0368007021a01fc6618328821b077c001408b8046022c0034095837e000a049c0870206024c03f808308721454015807a8127020c21c815d0122001c04980a50366000a049c0230116043404a809282bb04c401140c5818a008a08cc19b0045042e70e802280a3008c028876302c5040e08580870fe6046406cc00301b21fcc085844100ce222c6c540d98006008c3f9810b01ca110403380dd000e03640778a770206295a06cc0230dc61fcc04380d900da188c50a835d14ea291c054825b048a324c03d807f02d200a42c781a103361184048410b8046021c3f9810b02ca0224512834901da0dd40e2813c82932dd403d41479592020a085c0030046001c043810b09ae077c0df80c700f601fc0488cc10149042e0118007011601b43f98067010e061c3f9843d0106162400384d70612025407e40618046064417a852f0215017e011806100be063c19b8146818f008c1738bd114ca091c02e409580460b9c5e88148812718ec063853b0086025401180c7008618ec1738dbf00ba1f6c1ea8433012605742f940c780460b9c31d80c6836f0854476415d8dfe0572056c02305ea02b20d8c373161d06b63d88184819319e413c81ea80630d7c018402180420322084c67b0211069e5c38260834b) (ReplayFast.packedGroup 6 0x6400584e309ae004c0d78085012e08bc0f382fd015e002471f8415084604ec05c40138016006426b80130cf2138c03a8085012e0afc5b8403780c600dc04f403d804e18f406980d114ca009602f808c8027091427183310026035402a8d34802f0064034805b0032005c71f800b016a01841b38df9050e01cc166401f8032135c0058079045e07a411d804d1da600f41bc401786d208b405e400b8016022400f8007004a18a400b806c803f002c044815d0882044c00c80070126012c043801700da2cd4001805900a601e405c807f005e01d40a783e1003d024e00380190cd2000c02c8079019602e2025c18b00f6024c036800702320294661804a80a31b246a98078809f0f8403a4025801627044b080c9009e06da00bc0250181002e00c8017114a00640038051002e00d4002818b018a021c0ac862f135e002c415868301860232062c0170872062c03d80830b0a0c240038aa10097031403f40238096008a06acda10045034e09b802280af015c01140cf95ee008a005c00b004500a6014802281970a2401140c98fd2008a061c27f004503064da8022817f074c011405d80ba008a05ecce3004502ee69e802281732bcc011401f803e008a05ace2f004502be1788022815b0ecc01140ab93d2008a053c2b30045028e519802280ef01dc011409f9a66008a04ec54f0045026e0738022812f3cac01140958622008a046ce690045022e5708022810b033c01140759a62008a038c9dd004501be659802280d32d940114067963e008a030c2e70045017e05d802280b302e40114049856a008a020c2b1004500f61538022806f06f4011402f836a008a013c1bb0045009617b8022802f008c0ae8019000e1fcc02c8025007a18bc00b802f032e00dc013403d804a1fcc01e818b030100f600c800700a201b40438623004a1fcc0ae803d032e012407d40258046001c00c848d004a18bc0208120804b008c3f98019000e014403680870c46009403f824500f605e466180c902460292012c7f300a200f401280fa80b3008c3f98019000e01440ae80dd010601642c4805f010e18bc07b8061014e1a0c09181450e610186003801902ba016404187f3088200f43a980a480bf020c001805301dd016600c800700a20574020805900be18bc07b80a680bf00640038041048a05b2017c023017220e46988226802f008c31782eb024634bc341802f002d016e01181f11e5601e202cc0230cde2994196811f016a2bcc65a405180460bdc0854049804600f43f481f11e56138a020c025004618ec1018f291a62019408f80b515e639aa01ec0230406048a012c02504dd00be1bd8cf2804b008c01e822f084634c433982128037025c01140198036009402880188037006401280930035009602080030046009400c800703b200e2012c023004a00641688a5b009200bc7908006809300940118a5b01be027c06180db0871009600c8049004a006a028c44105c60242027c61b1ba901260128041803205740164031804615c429880b709ae1324074807909b62d640da83af1c5d00960018023004a006406a8006804b000c0128019007202fc0114025804600940038031010e1fcc044807b034a0abc03f4031804600bc00381bb00320b440468ce6805f0064168824f0045009600c802f004a00bc00c803100da0b6c0524039814a0b74048403181b2046c003402f803200bc16880d90036008c31b81e3112e2d7a017c0030046036400c802f1bea06fc016402f8fe6000c01180d900320b445e8802f10720172017c0d91bea062c07f8019005a043c03a808b0e6100b603682e50121009622082d70149006e22082e100d9006600c801b004a10e4016807b005e044c07083930b9201a403f8519000e00c4052803300da0574048803b019a3294060895901e500ce01182f3136900c60d88084805f0094016807b0032006c3a38067005e00c401c80ea8063001c0ac811103d20122017c02f088203ac08a82210082032c0488ab3014900be0118051014a04c4048851d032a016421c402d8032009400d802d02260654070402d80361d1c01280190d7e00b42b780ea805b00ac012c0230036040406e80ff004a00b404a818c805b008c00c802d003604043a380dd01fe0094003862f04fa0b9c063836100be29945898033078a028c69e402d803603fc06e81010e8e00640168002804b008c00d80ff0202006401280070c5e135c013c09b09c5009601b809c8037019c0588019003610e4003818b00f602ac03f8519004e022401280a5018200bc22080bd02ee0b5455781c50122034c018806d0526214c0e68135063e156c16983530abe2b4a018c0230c66153c0dd81cf1ac6083a017c00300460e4c01280a500fe1464044862708721da4036802f015200c42e480ad012227bc066895900760d64248815101ea156c09981ac806302240588083029e33dc2c28c5f0f8a069c62d84b3075100be052807f0a32022431384390e5217f43258071148619a4041814f16021f1401781a707e21ad2012c02300fe022431384390bfa0adc02580250062049c082807f0a321254036808908820a4c313809102de256401d81d5033a31dc3c54027831602ac00d8019000e05640e28027017a0126011862f02360444404809b036a29943418216804f008c35f854d0c5e10e4025805114c6))) (q (q (ReplayFast.packedGroup 5 0x1e405b801d00da01fc71f8df10171003e03c802f00a219e40128cc48013000c6c5800f0012058400c8001000a02940058091010e001c06688871af201b41f3807e8013362c00380190012003c01e801100ea0f840438001000a0294036800b0086024428e80cd1986141c03f83eb0c763c9a007c00b0122021c00c8001000e096c26b807b001e0294660807f07be04aa007c0fd009e003a004c087003200040038069001201b4009800502c22b7405240118032001c000800500160bf401b8439019e022c02f802f0022023c13180a0802310e418983150466028403e8010801f0df4007401386da38fc007cb7100f1002600c800106da02f40518e3f000e002c01a802b0eca002478580b9009202545a880f10e86020414a8d2b0166176400a8a65194100260008765006a00641b680bd014610e4003800b001204e40ad8b6d14ca003c00880bf020e08cc03b8094801338fc1db8d2b053203c4024805f178d000600187f30016024400380010026029400b844101ba01040a28089176602a4004888f00f5005e0058013007202940038001016e01fc04d87f3012202c400c806900da00ec0868089020206ac01080170152059c5668bc1096a068c2ad8353003603346c5401b80fe0244036803b01ea04cc0a8401780160244004807b00d61232009c007000202dc03f800b0fe60244011848d003e01b401680a90076004c22080dd06aa166c3da80170112059c0aa856313da2b5200bc01301ba000400f80a90016001c011802d0136006424687f308820d542cd87a1016e01fc048806d007618bc41c80f700ea0194097805f013201240d484d7040201ec1cb8a4080270004003801f0032123405b87f3007e01841b3803301c620e40564001802e000404480dd010e1fcc24684d70291000600b87f3000e002c00c803d00260bf407d8087003200f403680a503a2002c12d81f11926025c00081a90036029a009c48d0016024400b80dd010e1fcc0038013015200a40ef807f0a4a2ebc6c540298fe611ec0414013891a001c04387f304b6004c649807b02d200a45954017810e1fcc0058091000e005c0718101018e077c26b80a501ae01fa00bc007003201a43f9803101f6135c00b4031800e1fcc025816500160064034848d028e010c71f808700e2062c02e807b008e00c45d7807e8097001c00c806900da021c02580a503a204a4043801900d201b405281d11c7e002c12d81f11926025c00081a900360122025c0c7000d00ce0198e3f00c20d9c03880bb016a00dc52c89d3005e3734756823307620c5c0ad80108083002c00c862f007a20e407b82fd00ea019402f80408013) (ReplayFast.packedGroup 2 0x430c81af0155002600c8027000a0274033847d011a002c05b804500ad00160008019000e021c30d8623011201b401e80028003000c00580910002001c00c8009016e135c6c58079001e01fc00e802f000a01b405280cd00220bf46f880a68023000400380190012362c0058091001e001405280cd09ae)) (q (ReplayFast.packedGroup 1 0x9c033800908fa00340464003800e000c0028001003202dc01e807f0c5a01b2006c07507aa003c08e800c801f00640138005013a019c23e808d0182) (ReplayFast.packedGroup 0 0x32002c0008619000a000c04480070c52189c036807f00de))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h59 h60 h105 h125 h188
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u62 := (R u60 (R u58 (R u57 Z2947 57) 58) 60)
  have u50 := (R u60 (R u58 (R u57 Z2948 57) 58) 60)
  have u42 := (R u60 (R u58 (R u57 Z2949 57) 58) 60)
  have u26 := (R u60 (R u58 (R u57 Z2950 57) 58) 60)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z977 u148 148),Z1778,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 Z313 71),(R Z3983 u26 26),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1156 71),Z1952,Z2790⟩,⟨⟨Z564,(R Z4055 u26 26),Z564,Z564⟩,Z1428,Z2188,Z2902⟩,⟨⟨Z760,Z4127,Z760,Z760⟩,Z1576,Z2381,Z3321⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3929,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1034,Z1833,(R u60 Z2655 60)⟩,⟨⟨(R u65 Z399 65),Z3999,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1213,(R u71 Z1999 71),Z2812⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,Z1484,Z2241,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u65 Z821 65),(R Z4148 u50 50),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1617,Z2401,Z3412⟩⟩,⟨⟨⟨Z187,(R Z3948 u26 26),Z187,Z187⟩,(R u6 Z1074 6),Z1880,Z2692⟩,⟨⟨Z472,Z4017,Z472,Z472⟩,Z1354,Z2039,Z2838⟩,⟨⟨(R u70 Z670 70),(R Z4091 u42 42),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1526,Z2276,(R (R Z3260 u123 123) u125 125)⟩,⟨Z894,(R u65 Z1670 65),Z2430,Z3602⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3965 u50 50),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1118 7),(R u6 Z1918 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,(R u60 Z1393 60),(R u121 (R u105 Z2104 105) 121),Z2858⟩,⟨⟨(R u71 Z721 71),Z4109,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1552,Z2333,Z3294⟩,⟨Z931,Z1736,Z2483,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,Z1789,Z2627⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3987,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1170,(R u7 Z1968 7),Z2794⟩,⟨⟨Z577,(R Z4059 u26 26),Z577,Z577⟩,(R (R (R Z1453 u25 25) u61 61) u157 157),(R (R Z2195 u59 59) u171 171),Z2908⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,Z1582,Z2385,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3935 u62 62),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1041,Z1846,(R u60 Z2665 60)⟩,⟨⟨(R u105 (R u65 Z412 65) 105),Z4003,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,Z1307,(R u71 Z2004 71),Z2817⟩,⟨⟨(R Z627 u69 69),Z4077,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1511,Z2251,Z3211⟩,⟨⟨Z845,Z4153,Z845,Z845⟩,Z1623,Z2413,Z3424⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3953,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1091 70),Z1890,(R Z2699 u124 124)⟩,⟨⟨Z480,Z4022,Z480,Z480⟩,(R (R Z1371 u89 89) u123 123),Z2048,Z2843⟩,⟨⟨(R u70 Z679 70),(R Z4095 u50 50),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1534,(R (R (R Z2297 u41 41) u61 61) u173 173),(R u60 Z3269 60)⟩,⟨Z900,(R u105 (R u65 Z1681 65) 105),Z2435,Z3632⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3969,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1129 7),(R u6 Z1925 6),Z2753⟩,⟨⟨Z522,(R Z4041 u50 50),Z522,Z522⟩,Z1403,(R u105 Z2112 105),Z2869⟩,⟨⟨(R u71 Z729 71),(R Z4114 u42 42),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1562,Z2359,Z3304⟩,⟨Z939,Z1744,Z2487,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3920,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,Z1799,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3991,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1178,(R u7 Z1976 7),Z2803⟩,⟨⟨Z590,Z4064,Z590,Z590⟩,Z1468,(R Z2221 u123 123),(R u60 (R u58 Z3063 58) 60)⟩,⟨⟨Z784,Z4139,Z784,Z784⟩,Z1586,Z2389,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1051 u69 69),Z1850,Z2676⟩,⟨⟨Z453,Z4007,Z453,Z453⟩,(R (R Z1318 u89 89) u122 122),Z2019,Z2821⟩,⟨⟨(R u6 Z641 6),Z4082,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1516,Z2260,(R (R (R Z3234 u59 59) u61 61) u191 191)⟩,⟨⟨Z876,Z4158,Z876,Z876⟩,Z1634,Z2418,Z3469⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3957 u42 42),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1099 70),(R Z1901 u69 69),Z2710⟩,⟨⟨Z490,Z4026,Z490,Z490⟩,Z1375,Z2059,Z2847⟩,⟨⟨(R u7 Z695 7),(R Z4100 u62 62),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1538,(R u105 Z2309 105),Z3273⟩,⟨Z907,(R (R Z1718 u42 42) u50 50),(R Z2460 u176 176),Z3651⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3975 u62 62),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1142 71),(R u70 Z1940 70),Z2781⟩,⟨⟨(R Z550 u140 140),Z4047,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1409,(R u105 Z2148 105),(R Z2885 u184 184)⟩,⟨⟨Z739,(R Z4118 u42 42),Z739,Z739⟩,Z1566,Z2366,(R Z3312 u124 124)⟩,⟨Z948,Z1751,Z2586,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z3925 u50 50),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,(R Z1825 u164 164),Z2647⟩,⟨⟨(R u1 Z370 1),Z3995,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1204,(R u71 Z1991 71),Z2808⟩,⟨⟨Z609,Z4068,Z609,Z609⟩,(R (R Z1479 u89 89) u125 125),(R u60 Z2231 60),Z3198⟩,⟨⟨Z791,Z4143,Z791,Z791⟩,(R Z1609 u160 160),Z2395,Z3385⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u6 Z1065 6),Z1866,Z2683⟩,⟨⟨Z463,Z4013,Z463,Z463⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2028,Z2834⟩,⟨⟨(R u70 Z661 70),Z4086,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1520,(R Z2270 u124 124),Z3247⟩,⟨⟨Z884,Z4164,Z884,Z884⟩,Z1638,Z2424,Z3491⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3961,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1105,(R u6 Z1909 6),Z2729⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,Z1383,(R u121 (R u105 Z2096 105) 121),Z2854⟩,⟨⟨(R u7 Z706 7),Z4105,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1545,(R u105 Z2320 105),(R u60 Z3283 60)⟩,⟨Z924,Z1727,Z2470,Z3696⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3979,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1150 71),(R u70 Z1947 70),Z2785⟩,⟨⟨Z554,(R Z4051 u26 26),Z554,Z554⟩,Z1418,Z2158,Z2893⟩,⟨⟨Z751,Z4123,Z751,Z751⟩,Z1571,Z2371,Z3317⟩,⟨(R Z973 u148 148),Z1763,(R (R Z2592 u113 113) u122 122),(R Z3907 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3912,(R u65 Z21 65),(R u65 Z21 65)⟩,Z978,Z1780,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3984 u26 26),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1158,(R u7 Z1962 7),Z2791⟩,⟨⟨Z574,(R (R Z4056 u26 26) u50 50),Z574,Z574⟩,(R (R Z1449 u25 25) u157 157),(R (R (R Z2191 u41 41) u59 59) u171 171),Z2903⟩,⟨⟨Z761,Z4128,Z761,Z761⟩,Z1578,Z2382,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3930,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1035,Z1837,(R u60 Z2656 60)⟩,⟨⟨(R u105 (R u65 Z403 65) 105),Z4000,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,Z1214,(R u71 Z2000 71),Z2813⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,(R (R Z1506 u26 26) u62 62),(R u60 Z2242 60),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u65 Z824 65),(R Z4149 u50 50),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1618,Z2410,Z3413⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,(R u6 Z1076 6),Z1881,(R Z2694 u124 124)⟩,⟨⟨Z474,Z4019,Z474,Z474⟩,Z1356,Z2042,Z2839⟩,⟨⟨(R u70 Z673 70),Z4092,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1528,Z2278,(R Z3261 u125 125)⟩,⟨Z897,(R u65 Z1673 65),Z2431,Z3610⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3966 u50 50),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1120 7),(R u6 Z1920 6),(R Z2750 u125 125)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R u60 Z1394 60),(R u121 (R u105 Z2106 105) 121),Z2859⟩,⟨⟨(R u71 Z723 71),(R Z4111 u62 62),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1555,Z2356,Z3298⟩,⟨Z933,Z1741,Z2484,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3917 u42 42),(R u65 Z26 65),(R u65 Z26 65)⟩,Z986,Z1794,Z2630⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3988,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1172,(R u7 Z1971 7),Z2796⟩,⟨⟨Z578,(R (R Z4061 u26 26) u62 62),Z578,Z578⟩,(R (R (R Z1454 u25 25) u61 61) u157 157),(R u105 Z2209 105),Z2909⟩,⟨⟨Z777,(R Z4133 u50 50),Z777,Z777⟩,Z1583,Z2386,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3936 u62 62),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1043,Z1847,Z2666⟩,⟨⟨Z421,Z4004,Z421,Z421⟩,Z1309,Z2005,Z2818⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1512,Z2253,Z3231⟩,⟨⟨(R (R Z870 u26 26) u50 50),Z4154,(R (R Z870 u26 26) u50 50),(R (R Z870 u26 26) u50 50)⟩,Z1626,Z2414,Z3425⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3954,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1093 70),Z1892,Z2700⟩,⟨⟨Z481,Z4023,Z481,Z481⟩,(R (R Z1372 u89 89) u123 123),Z2049,Z2844⟩,⟨⟨Z682,Z4096,Z682,Z682⟩,Z1535,(R (R (R Z2299 u41 41) u61 61) u173 173),(R u60 Z3270 60)⟩,⟨Z902,(R u105 (R u65 Z1684 65) 105),Z2450,Z3633⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3970,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1130 7),(R Z1926 u166 166),Z2756⟩,⟨⟨Z526,Z4042,Z526,Z526⟩,Z1404,(R u105 Z2144 105),(R Z2880 u184 184)⟩,⟨⟨(R u71 Z730 71),(R Z4115 u42 42),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1563,Z2361,Z3305⟩,⟨Z942,Z1746,Z2579,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3922,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,(R Z1820 u164 164),(R Z2643 u113 113)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3992,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1181,(R u7 Z1977 7),Z2804⟩,⟨⟨Z596,Z4065,Z596,Z596⟩,(R (R Z1476 u89 89) u125 125),Z2223,(R u60 (R u58 Z3064 58) 60)⟩,⟨⟨Z786,(R Z4140 u50 50),Z786,Z786⟩,Z1587,Z2390,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3941,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1053 u69 69),Z1851,Z2677⟩,⟨⟨Z457,Z4008,Z457,Z457⟩,(R (R Z1319 u89 89) u122 122),Z2022,Z2824⟩,⟨⟨(R u6 Z644 6),(R Z4083 u50 50),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2262,(R (R Z3236 u59 59) u191 191)⟩,⟨⟨Z878,(R Z4160 u62 62),Z878,Z878⟩,Z1635,Z2419,Z3472⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3958 u42 42),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1100 70),(R Z1903 u69 69),Z2716⟩,⟨⟨Z493,Z4027,Z493,Z493⟩,Z1380,Z2060,Z2849⟩,⟨⟨(R u7 Z697 7),Z4101,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1541,Z2311,Z3274⟩,⟨Z911,Z1721,(R Z2461 u176 176),Z3670⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3976 u62 62),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1144 71),(R u70 Z1941 70),Z2782⟩,⟨⟨(R Z551 u140 140),(R Z4048 u26 26),(R Z551 u140 140),(R Z551 u140 140)⟩,Z1412,(R u105 Z2150 105),Z2887⟩,⟨⟨Z745,(R Z4119 u42 42),Z745,Z745⟩,Z1567,Z2367,(R Z3313 u124 124)⟩,⟨Z949,Z1752,(R (R Z2588 u113 113) u122 122),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z3926 u50 50),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1019,Z1826,(R u60 Z2652 60)⟩,⟨⟨(R u1 Z379 1),Z3996,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1207,(R u71 Z1993 71),Z2809⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R (R Z1480 u89 89) u125 125),Z2232,Z3199⟩,⟨⟨Z792,(R Z4145 u62 62),Z792,Z792⟩,(R Z1610 u160 160),Z2396,Z3386⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,(R u6 Z1069 6),Z1869,Z2685⟩,⟨⟨Z466,Z4014,Z466,Z466⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2033,Z2835⟩,⟨⟨(R u70 Z664 70),(R Z4088 u62 62),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1522,(R Z2272 u124 124),Z3257⟩,⟨⟨Z886,(R Z4167 u62 62),Z886,Z886⟩,Z1639,Z2425,Z3501⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3962,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1110,(R u6 Z1912 6),Z2730⟩,⟨⟨Z506,(R Z4032 u26 26),Z506,Z506⟩,(R u60 Z1384 60),(R u121 (R u105 Z2098 105) 121),Z2855⟩,⟨⟨(R u71 Z714 71),(R Z4106 u50 50),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1547,(R Z2326 u125 125),Z3284⟩,⟨Z926,Z1730,Z2478,Z3756⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3980,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1152 71),(R u70 Z1949 70),Z2786⟩,⟨⟨Z556,(R (R Z4052 u26 26) u42 42),Z556,Z556⟩,(R Z1423 u124 124),Z2161,Z2896⟩,⟨⟨Z752,Z4124,Z752,Z752⟩,Z1572,Z2372,Z3318⟩,⟨(R Z974 u148 148),Z1772,(R Z2593 u122 122),(R Z3908 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3913,(R u65 Z22 65),(R u65 Z22 65)⟩,Z980,Z1784,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z315,Z3985,Z315,Z315⟩,Z1163,(R u7 Z1965 7),Z2792⟩,⟨⟨Z575,(R Z4057 u26 26),Z575,Z575⟩,(R (R (R Z1450 u25 25) u61 61) u157 157),(R (R (R Z2193 u41 41) u59 59) u171 171),Z2906⟩,⟨⟨Z763,(R Z4130 u62 62),Z763,Z763⟩,Z1579,Z2383,Z3351⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3931,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1037,Z1839,Z2657⟩,⟨⟨(R u65 Z405 65),(R Z4001 u50 50),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1215,(R u71 Z2002 71),Z2814⟩,⟨⟨Z622,(R Z4075 u62 62),Z622,Z622⟩,Z1508,(R u60 Z2243 60),(R Z3208 u125 125)⟩,⟨⟨(R u65 Z830 65),(R (R Z4151 u50 50) u62 62),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1620,Z2411,Z3415⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,(R u70 Z1086 70),Z1884,(R Z2695 u124 124)⟩,⟨⟨Z477,Z4020,Z477,Z477⟩,Z1365,Z2043,Z2840⟩,⟨⟨(R u70 Z676 70),Z4093,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2285,(R (R Z3263 u123 123) u125 125)⟩,⟨Z898,(R u105 (R u65 Z1675 65) 105),Z2433,Z3611⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3967,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1124 7),(R u6 Z1921 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z519,(R Z4037 u42 42),Z519,Z519⟩,(R u60 Z1395 60),(R u121 (R u105 Z2107 105) 121),Z2861⟩,⟨⟨(R u71 Z726 71),Z4112,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1560,Z2357,Z3299⟩,⟨Z935,Z1742,Z2485,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3918 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,Z1796,Z2639⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3989,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1174,(R u7 Z1973 7),Z2797⟩,⟨⟨Z579,(R Z4062 u26 26),Z579,Z579⟩,Z1456,(R u105 Z2211 105),Z2910⟩,⟨⟨Z778,Z4136,Z778,Z778⟩,Z1584,Z2387,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1045,Z1848,(R u60 Z2667 60)⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z4005,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,Z1312,Z2011,Z2819⟩,⟨⟨(R Z631 u69 69),(R Z4079 u42 42),(R Z631 u69 69),(R Z631 u69 69)⟩,Z1513,Z2254,(R (R (R Z3232 u59 59) u61 61) u191 191)⟩,⟨⟨Z873,(R Z4156 u62 62),Z873,Z873⟩,Z1628,Z2415,Z3427⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3955,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1095 70),Z1895,Z2703⟩,⟨⟨Z484,Z4024,Z484,Z484⟩,(R Z1373 u123 123),Z2051,Z2845⟩,⟨⟨(R u7 Z691 7),Z4097,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1536,Z2304,(R u60 Z3271 60)⟩,⟨Z903,Z1693,(R Z2456 u176 176),Z3641⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3971,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1132 u151 151),(R u70 Z1935 70),Z2757⟩,⟨⟨Z527,Z4044,Z527,Z527⟩,Z1406,(R u105 Z2145 105),(R Z2881 u184 184)⟩,⟨⟨(R u71 Z732 71),(R (R Z4116 u42 42) u50 50),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1564,Z2363,Z3306⟩,⟨Z945,Z1748,Z2580,Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3923,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,(R Z1823 u164 164),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3993 u42 42),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1198,(R u7 Z1978 7),Z2806⟩,⟨⟨Z599,(R Z4066 u42 42),Z599,Z599⟩,(R (R Z1477 u89 89) u125 125),Z2228,(R u60 (R u58 Z3065 58) 60)⟩,⟨⟨Z787,Z4141,Z787,Z787⟩,Z1589,Z2393,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3942,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1054 u69 69),Z1852,Z2679⟩,⟨⟨Z459,(R Z4011 u62 62),Z459,Z459⟩,(R (R Z1320 u89 89) u122 122),Z2023,Z2832⟩,⟨⟨(R u6 Z647 6),Z4084,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,Z2264,Z3245⟩,⟨⟨Z880,Z4161,Z880,Z880⟩,Z1636,Z2420,Z3488⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3959,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1102 70),(R Z1904 u69 69),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨Z495,Z4028,Z495,Z495⟩,Z1381,Z2061,Z2850⟩,⟨⟨(R u7 Z703 7),(R Z4102 u42 42),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1543,(R u105 Z2313 105),(R u60 Z3281 60)⟩,⟨Z913,Z1722,Z2466,Z3689⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3977,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1146 71),(R u70 Z1944 70),Z2783⟩,⟨⟨(R Z552 u140 140),(R Z4049 u26 26),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1413,(R u105 Z2152 105),Z2888⟩,⟨⟨Z746,(R (R Z4121 u42 42) u62 62),Z746,Z746⟩,Z1569,Z2368,(R Z3315 u124 124)⟩,⟨Z950,Z1754,(R (R Z2589 u113 113) u122 122),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3927,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1022,Z1828,Z2653⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3997,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,Z1210,(R u71 Z1994 71),Z2810⟩,⟨⟨Z613,(R Z4070 u50 50),Z613,Z613⟩,Z1481,(R u60 Z2233 60),Z3200⟩,⟨⟨(R u1 Z795 1),Z4146,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1612 u160 160),Z2398,Z3388⟩⟩,⟨⟨⟨Z162,Z3946,Z162,Z162⟩,(R u6 Z1071 6),(R Z1874 u5 5),Z2686⟩,⟨⟨Z468,Z4015,Z468,Z468⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),Z2034,Z2836⟩,⟨⟨(R u70 Z667 70),Z4089,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1523,(R Z2273 u124 124),(R (R Z3258 u123 123) u125 125)⟩,⟨Z889,Z1640,Z2427,Z3505⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3963,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1113 7),(R u6 Z1914 6),Z2742⟩,⟨⟨Z507,Z4033,Z507,Z507⟩,(R u60 Z1385 60),(R u121 (R u105 Z2100 105) 121),Z2856⟩,⟨⟨(R u71 Z717 71),Z4107,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1549,Z2329,Z3292⟩,⟨Z928,Z1731,Z2480,Z3823⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3981,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1153 71),(R u70 Z1950 70),Z2787⟩,⟨⟨Z559,(R Z4053 u26 26),Z559,Z559⟩,(R Z1426 u124 124),(R Z2169 u122 122),Z2899⟩,⟨⟨Z755,(R Z4125 u50 50),Z755,Z755⟩,Z1573,Z2374,Z3319⟩,⟨(R Z975 u148 148),Z1775,Z2594,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3914,(R u65 Z23 65),(R u65 Z23 65)⟩,Z982,Z1786,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3986,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1168,(R u7 Z1967 7),Z2793⟩,⟨⟨Z576,(R Z4058 u26 26),Z576,Z576⟩,(R (R (R Z1451 u25 25) u61 61) u157 157),(R (R (R Z2194 u41 41) u59 59) u171 171),Z2907⟩,⟨⟨Z769,Z4131,Z769,Z769⟩,Z1581,Z2384,Z3352⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3932,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1039,Z1841,(R u60 Z2664 60)⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R Z4002 u50 50),(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,Z1306,(R u71 Z2003 71),Z2815⟩,⟨⟨Z625,Z4076,Z625,Z625⟩,Z1510,Z2250,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4152 u50 50),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1621,Z2412,Z3417⟩⟩,⟨⟨⟨Z190,Z3952,Z190,Z190⟩,(R u70 Z1089 70),Z1886,(R Z2698 u124 124)⟩,⟨⟨Z478,(R Z4021 u42 42),Z478,Z478⟩,(R (R Z1370 u89 89) u123 123),Z2045,Z2841⟩,⟨⟨(R u70 Z677 70),Z4094,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1533,Z2291,Z3264⟩,⟨Z899,(R u65 Z1679 65),Z2434,Z3613⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3968,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1127 7),(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z521,Z4038,Z521,Z521⟩,Z1402,(R u121 (R u105 Z2109 105) 121),Z2863⟩,⟨⟨(R u71 Z727 71),(R Z4113 u42 42),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1561,Z2358,Z3300⟩,⟨Z937,Z1743,Z2486,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3919,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z1798,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3990,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1176,(R u7 Z1974 7),Z2802⟩,⟨⟨Z580,Z4063,Z580,Z580⟩,Z1457,Z2214,Z2911⟩,⟨⟨Z781,(R Z4138 u62 62),Z781,Z781⟩,Z1585,Z2388,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1048,Z1849,Z2674⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R (R Z1317 u89 89) u122 122),Z2017,Z2820⟩,⟨⟨Z633,Z4080,Z633,Z633⟩,Z1514,Z2256,(R (R (R Z3233 u59 59) u61 61) u191 191)⟩,⟨⟨Z875,Z4157,Z875,Z875⟩,Z1629,Z2416,Z3446⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3956,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1097 70),(R Z1900 u69 69),Z2704⟩,⟨⟨Z487,(R Z4025 u50 50),Z487,Z487⟩,(R (R Z1374 u89 89) u123 123),Z2054,Z2846⟩,⟨⟨(R u7 Z694 7),Z4098,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1537,(R u105 Z2307 105),Z3272⟩,⟨Z905,Z1694,(R Z2458 u176 176),Z3645⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1139 71),(R u70 Z1938 70),Z2780⟩,⟨⟨Z532,(R Z4046 u62 62),Z532,Z532⟩,Z1407,(R u105 Z2147 105),(R Z2884 u184 184)⟩,⟨⟨Z735,(R Z4117 u42 42),Z735,Z735⟩,Z1565,Z2365,Z3310⟩,⟨Z947,Z1749,Z2583,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3924,Z35,Z35⟩,Z1004,(R Z1824 u164 164),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z368,(R Z3994 u42 42),Z368,Z368⟩,Z1202,(R u71 Z1988 71),Z2807⟩,⟨⟨(R Z602 u5 5),Z4067,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1478 u125 125),(R u60 Z2229 60),(R u60 (R u58 Z3067 58) 60)⟩,⟨⟨Z789,Z4142,Z789,Z789⟩,Z1595,Z2394,Z3384⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1057,Z1860,Z2680⟩,⟨⟨Z460,(R Z4012 u62 62),Z460,Z460⟩,Z1322,Z2025,Z2833⟩,⟨⟨(R u6 Z648 6),Z4085,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2267,Z3246⟩,⟨⟨Z882,(R Z4163 u62 62),Z882,Z882⟩,Z1637,Z2422,Z3489⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3960,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1103 70),Z1905,(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨Z500,(R Z4030 u62 62),Z500,Z500⟩,(R u60 Z1382 60),(R u121 (R u105 Z2093 105) 121),Z2853⟩,⟨⟨(R u7 Z704 7),Z4103,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1544,(R u105 Z2315 105),(R u60 Z3282 60)⟩,⟨Z916,Z1725,Z2468,Z3690⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3978,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1148 71),(R u70 Z1946 70),Z2784⟩,⟨⟨(R Z553 u140 140),(R Z4050 u26 26),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1415,Z2154,Z2890⟩,⟨⟨Z749,(R Z4122 u42 42),Z749,Z749⟩,Z1570,Z2369,(R Z3316 u124 124)⟩,⟨Z951,Z1760,(R (R Z2591 u113 113) u122 122),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3928,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z1027 u5 5),Z1829,Z2654⟩,⟨⟨(R u65 Z396 65),Z3998,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1212,(R u71 Z1997 71),Z2811⟩,⟨⟨Z616,Z4071,Z616,Z616⟩,Z1483,(R u60 Z2240 60),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u1 Z804 1),(R Z4147 u50 50),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1613 u160 160),Z2399,Z3390⟩⟩,⟨⟨⟨Z163,(R Z3947 u26 26),Z163,Z163⟩,(R u6 Z1073 6),Z1879,Z2689⟩,⟨⟨Z469,(R Z4016 u26 26),Z469,Z469⟩,Z1353,Z2035,Z2837⟩,⟨⟨(R u70 Z668 70),Z4090,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1525,(R Z2274 u124 124),(R (R Z3259 u123 123) u125 125)⟩,⟨Z892,(R u1 Z1644 1),Z2429,Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3964,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1116 7),(R u6 Z1915 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z510,Z4034,Z510,Z510⟩,Z1392,(R u121 (R u105 Z2102 105) 121),Z2857⟩,⟨⟨(R u71 Z720 71),Z4108,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1550,Z2331,Z3293⟩,⟨Z929,Z1733,Z2482,Z3825⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3982,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1155 71),(R u70 Z1951 70),Z2788⟩,⟨⟨Z563,(R Z4054 u26 26),Z563,Z563⟩,(R Z1427 u124 124),Z2170,Z2901⟩,⟨⟨Z758,Z4126,Z758,Z758⟩,Z1575,Z2377,Z3320⟩,⟨(R Z976 u148 148),Z1777,Z2613,Z3910⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
