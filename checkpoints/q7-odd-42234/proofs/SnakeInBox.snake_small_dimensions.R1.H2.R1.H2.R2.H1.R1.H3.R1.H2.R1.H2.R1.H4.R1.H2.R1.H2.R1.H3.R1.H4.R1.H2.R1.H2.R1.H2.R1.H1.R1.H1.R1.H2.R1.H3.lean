import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2438096 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 974899) (lf 548899) (lf 548899)) (node (lf 12684992683) (lf 1490961) (lf 12684992683) (lf 12684992683)) (lf 8412670172896167501956) (lf 1144037465621479582)) (node (node (lf 1712273) (lf 140754603065566) (lf 1712273) (lf 1712273)) (node (lf 29140480991253) (lf 15436529766) (lf 29140480991253) (lf 29140480991253)) (lf 1053962173263995074) (lf 4353927054535982596166)) (node (node (lf 4362346525) (lf 3195173) (lf 4362346525) (lf 4362346525)) (node (lf 35738222026805) (lf 128658162139236) (lf 35738222026805) (lf 35738222026805)) (lf 132505178579145) (lf 59930564976683)) (node (node (lf 127005875298467) (lf 3162491) (lf 127005875298467) (lf 127005875298467)) (lf 292768064666533936) (lf 3468402267056396386330) (lf 69826438291535))) (node (node (node (lf 565253) (lf 1876149) (lf 565253) (lf 565253)) (node (lf 7449468971) (lf 15435874321) (lf 7449468971) (lf 7449468971)) (lf 1035937878814244998) (lf 141302345490649)) (node (node (lf 466965) (lf 141304224751857) (lf 466965) (lf 466965)) (node (lf 35737953542185) (lf 16912957498) (lf 35737953542185) (lf 35737953542185)) (lf 15906480331) (lf 66527500755045)) (node (node (lf 3422855203) (lf 3309873) (lf 3422855203) (lf 3422855203)) (node (lf 139100906021037) (lf 139654083887216) (lf 139100906021037) (lf 139100906021037)) (lf 414379549934633028) (lf 130857655943338)) (node (node (lf 101716705222823) (lf 12482723845) (lf 101716705222823) (lf 101716705222823)) (lf 141300197728441) (lf 53332555816989) (lf 131407411994831))) (node (node (node (lf 630813) (lf 1153058409375531192) (lf 630813) (lf 630813)) (node (lf 35737416622121) (lf 109962437656616) (lf 35737416622121) (lf 35737416622121)) (lf 128107132035271) (lf 6913040483)) (node (node (lf 120409073868947) (lf 3187075) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703145) (lf 125357748158536) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 66528037642281)) (node (node (lf 55528357404707) (lf 3162439) (lf 55528357404707) (lf 55528357404707)) (lf 35738356244527) (lf 5973385289) (lf 139104127639781)) (node (node (lf 58827831877675) (lf 15704342533) (lf 58827831877675) (lf 58827831877675)) (lf 6644359235) (lf 139103053766861) (lf 62129722499121))) (node (node (node (lf 1695889) (lf 1153060608667254972) (lf 1695889) (lf 1695889)) (node (lf 132504104607919) (lf 119858847760436) (lf 132504104607919) (lf 132504104607919)) (lf 58829979607107) (lf 486445941139456036)) (node (node (lf 14832345243) (lf 3293453) (lf 14832345243) (lf 14832345243)) (node (lf 2287666513556575436826) (lf 123159932829786) (lf 2287666513556575436826) (lf 2287666513556575436826)) (lf 62127843434573) (lf 132506789388457)) (node (node (lf 8412526040113757855876) (lf 3277149) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105015911309487) (lf 6510288969) (lf 9298240007367613317292)) (node (node (lf 1053937981860438178) (lf 12886007872) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55531042086981) (lf 6510338127) (lf 141303419347177)))) (node (node (node (node (lf 1597573) (lf 811091) (lf 1597573) (lf 1597573)) (node (lf 15906250925) (lf 12885426193) (lf 15906250925) (lf 15906250925)) (lf 5302198343) (lf 53332690051153)) (node (node (lf 3557007381) (lf 1153061708313116862) (lf 3557007381) (lf 3557007381)) (node (lf 252230719546621972) (lf 2064566) (lf 252230719546621972) (lf 252230719546621972)) (lf 6241755211) (lf 4353927053985891008550)) (node (node (lf 10625756967207516209168) (lf 3211559) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 33539064504349) (lf 139653278580836) (lf 33539064504349) (lf 33539064504349)) (lf 8855378520966094717072) (lf 4501501009324950700074)) (node (node (lf 8486322024707362447494) (lf 3309947) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115691421881) (lf 122610379350219) (lf 110621361578709332299202606))) (node (node (node (lf 1613957) (lf 8121147495) (lf 1613957) (lf 1613957)) (node (lf 11879702699) (lf 16107044881) (lf 11879702699) (lf 11879702699)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 1269787) (lf 141304224686273) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 119859653066816) (lf 66524279119913) (lf 66524279119913)) (lf 14832738501) (lf 62129454243913)) (node (node (lf 6644097059) (lf 3178813) (lf 6644097059) (lf 6644097059)) (lf 139101174472885) (lf 14832836821) (lf 62129722712109)) (node (node (lf 128105521160357) (lf 13422362629) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 53332555767837) (lf 140203773452495))) (node (node (node (lf 1417361) (lf 8255266907) (lf 1417361) (lf 1417361)) (node (lf 62125695672361) (lf 125355600674856) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035269) (lf 7181492323)) (node (node (lf 1946378261) (lf 3260675) (lf 1946378261) (lf 1946378261)) (node (lf 1116998273120780456) (lf 136352864600136) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 14027448519) (lf 132506789404901)) (node (node (lf 55528894308389) (lf 3162443) (lf 55528894308389) (lf 55528894308389)) (lf 1432179870104240174) (lf 8120967257) (lf 139104127639725)) (node (node (lf 10994736874783114616866) (lf 16643981317) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 13624713411) (lf 123709890928797) (lf 508967238012370992))) (node (node (node (lf 1433759) (lf 69827243532351) (lf 1433759) (lf 1433759)) (node (lf 132504104607913) (lf 128654940913716) (lf 132504104607913) (lf 132504104607913)) (lf 113813212455107) (lf 15906709733)) (node (node (lf 12684861589) (lf 3244303) (lf 12684861589) (lf 12684861589)) (node (lf 4501275802401721630746) (lf 131956025983066) (lf 4501275802401721630746) (lf 4501275802401721630746)) (lf 62127843418185) (lf 136905372803241)) (node (node (lf 56628003282983) (lf 3342697) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866527) (lf 136904298930389) (lf 62129856929871)) (node (node (lf 1417261) (lf 15033491552) (lf 1417261) (lf 1417261)) (lf 112713432342723) (lf 8523604059) (lf 141303419314385)))) (node (node (node (node (lf 1335443) (lf 2072825) (lf 1335443) (lf 1335443)) (node (lf 8707709976289488486564) (lf 14227767313) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6912794691) (lf 436900847076180048)) (node (node (lf 10182981059645553156100) (lf 141304359002337) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 846777897163456660) (lf 116560715481146) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315529805) (lf 131407143297191)) (node (node (lf 123708011454621) (lf 3162411) (lf 123708011454621) (lf 123708011454621)) (node (lf 11658617006051033448476) (lf 16913317990) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 6107603027) (lf 4501501008774590709802)) (node (node (lf 26940786647049) (lf 1089553) (lf 26940786647049) (lf 26940786647049)) (lf 106115691389105) (lf 122060556427466) (lf 132507192090831))) (node (node (node (lf 1122313) (lf 974951) (lf 1122313) (lf 1122313)) (node (lf 11745452199) (lf 2064401) (lf 11745452199) (lf 11745452199)) (lf 57729796874249) (lf 123709890896033)) (node (node (lf 102815008792731) (lf 141303956119745) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 128655746220096) (lf 8120705081) (lf 8120705081)) (lf 1695823) (lf 57731273269289)) (node (node (lf 11208532131) (lf 3309887) (lf 11208532131) (lf 11208532131)) (lf 139100905971869) (lf 14295802005) (lf 62129722662957)) (node (node (lf 8560118009301034123428) (lf 14630469637) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 12839366271999003951132) (lf 8855513644349823500462))) (node (node (node (lf 1679493) (lf 17249050861) (lf 1679493) (lf 1679493)) (node (lf 91882494582086001678942224) (lf 136350717116456) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 7969930299079227113608) (lf 7181459491)) (node (node (lf 4093911069) (lf 3178761) (lf 4093911069) (lf 4093911069)) (node (lf 34638710399019) (lf 123159530176596) (lf 34638710399019) (lf 34638710399019)) (lf 14966972619) (lf 136905372803303)) (node (node (lf 95119098552483) (lf 3293515) (lf 95119098552483) (lf 95119098552483)) (lf 106115691405487) (lf 991321) (lf 139104396091597)) (node (node (lf 102815948431523) (lf 17046683653) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 139103053717661) (lf 132507192107217))) (node (node (node (lf 1187857) (lf 572024230804963390) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497287824) (lf 139650057355316) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206375243971) (lf 128108474179749)) (node (node (lf 10805829787) (lf 3195157) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 125359358771296) (lf 103916399583387) (lf 103916399583387)) (lf 101553901283135817486237712) (lf 9150666052579048063144)) (node (node (lf 96218610196643) (lf 3309933) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 136354006204616) (lf 62129856897071)) (node (node (lf 4094042157) (lf 16107233392) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 140202833862875) (lf 9445818464107210014896)))) (node (node (node (node (lf 1089541) (lf 2072805) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 15033171985) (lf 4228259887) (lf 4228259887)) (lf 127007083520195) (lf 436899747296051232)) (node (node (lf 954848892909928580) (lf 141304358969537) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12349530278) (lf 126456320278586) (lf 12349530278) (lf 12349530278)) (lf 3984911095072614334532) (lf 127558852591782)) (node (node (lf 1008911880453062800) (lf 3309867) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 139101174472891) (lf 16913350762) (lf 139101174472891) (lf 139101174472891)) (lf 6107586627) (lf 130857723322570)) (node (node (lf 3837174995301750308872) (lf 12080021509) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197744817) (lf 122060489179290) (lf 132507192058031))) (node (node (node (lf 900799099506311300) (lf 17249018041) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040452263) (lf 98967321215016) (lf 16040452263) (lf 16040452263)) (lf 3837319128084159954952) (lf 9445746397716005191840)) (node (node (lf 120409073885339) (lf 9482770506747171569856) (lf 120409073885339) (lf 120409073885339)) (node (lf 136901614297269) (lf 139650862661696) (lf 136901614297269) (lf 136901614297269)) (lf 7449747535) (lf 66527500738633)) (node (node (lf 1351717) (lf 3227973) (lf 1351717) (lf 1351717)) (lf 9298023808194401632412) (lf 778311) (lf 132507057873125)) (node (node (lf 8560118009301034107016) (lf 15301640197) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 123709890977949) (lf 1974385))) (node (node (node (lf 918828892453732484) (lf 141304224522429) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 106114751783085) (lf 102266661453876) (lf 106114751783085) (lf 106114751783085)) (lf 8560262142083443753096) (lf 59930162520101)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (node (lf 67624059232299) (lf 131955623329876) (lf 67624059232299) (lf 67624059232299)) (lf 16040845519) (lf 136904835915945)) (node (node (lf 6641602578041397330052) (lf 3342673) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691372703) (lf 66526426865737) (lf 9298240007368016167116)) (node (node (lf 129204361715875) (lf 11275395112) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 1826911) (lf 132507192074417))) (node (node (node (lf 663569) (lf 141304358887647) (lf 663569) (lf 663569)) (node (lf 3959840803) (lf 14228570196) (lf 3959840803) (lf 3959840803)) (lf 129207314800843) (lf 61029808365639)) (node (node (lf 14966579355) (lf 3244315) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844155546) (lf 136354475212896) (lf 855787295844155546) (lf 855787295844155546)) (lf 123709085573321) (lf 1925227)) (node (node (lf 127005338443943) (lf 3285391) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260913) (lf 67626341212251) (lf 61030076833871)) (node (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 7822338331541218279556) (lf 140202699612367) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 141841429446660) (lf 1007715) (lf 141841429446660) (lf 141841429446660)) (node (lf 15906218155) (lf 1491089) (lf 15906218155) (lf 15906218155)) (lf 1630279) (lf 1144037465621381278)) (node (node (lf 10403094675) (lf 140754603065534) (lf 10403094675) (lf 10403094675)) (node (lf 33538661720085) (lf 15704965226) (lf 33538661720085) (lf 33538661720085)) (lf 1679437) (lf 4353927054535982596134)) (node (node (lf 6509830173) (lf 3227941) (lf 6509830173) (lf 6509830173)) (node (lf 35738222026797) (lf 131956697071716) (lf 35738222026797) (lf 35738222026797)) (lf 132506252353741) (lf 61030076801099)) (node (node (lf 127005875364007) (lf 3187075) (lf 127005875364007) (lf 127005875364007)) (lf 292768064666533920) (lf 4501428942933745877018) (lf 69826438291503))) (node (node (node (lf 1122437) (lf 1745077) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 15436226662) (lf 4228243495) (lf 4228243495)) (lf 1035941177416278150) (lf 123710025179297)) (node (node (lf 270345) (lf 141304224751841) (lf 270345) (lf 270345)) (node (lf 4362543157) (lf 139650460008506) (lf 4362543157) (lf 4362543157)) (lf 14027432133) (lf 57731273498697)) (node (node (lf 6644080675) (lf 3326257) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021021) (lf 16913465464) (lf 139100906021021) (lf 139100906021021)) (lf 414379549934632980) (lf 1941613)) (node (node (lf 97318121824393) (lf 12483338298) (lf 97318121824393) (lf 97318121824393)) (lf 106115557105825) (lf 51133398294605) (lf 131407411994799))) (node (node (node (lf 630829) (lf 8523833451) (lf 630829) (lf 630829)) (node (lf 62125695688745) (lf 116559507521576) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 7181475939)) (node (node (lf 837756402579759250) (lf 3195139) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184553) (lf 126457259802696) (lf 136902151184553) (lf 136902151184553)) (lf 7449731143) (lf 62129453998121)) (node (node (lf 55528894275619) (lf 3211591) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956091) (lf 8120901717) (lf 130307900350669)) (node (node (lf 58827831894059) (lf 15704563818) (lf 58827831894059) (lf 58827831894059)) (lf 6644392003) (lf 139103053766813) (lf 508967238281003088))) (node (node (node (lf 1302663) (lf 2089087) (lf 1302663) (lf 1302663)) (node (lf 106114751766697) (lf 123157382692916) (lf 106114751766697) (lf 106114751766697)) (lf 12175256455500821782594) (lf 468429893160960036)) (node (node (lf 10805813397) (lf 3326221) (lf 10805813397) (lf 10805813397)) (node (lf 4501284810151336230954) (lf 125358956118106) (lf 4501284810151336230954) (lf 4501284810151336230954)) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 1368103) (lf 3342685) (lf 1368103) (lf 1368103)) (lf 105015911309471) (lf 8120967257) (lf 1957999)) (node (node (lf 1053944579064430763) (lf 13422878792) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926090784102505085681668) (lf 8523620447) (lf 132507057856721)))) (node (node (node (node (lf 1204359) (lf 811059) (lf 1204359) (lf 1204359)) (node (lf 12684992677) (lf 12886089792) (lf 12684992677) (lf 12684992677)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 5704491029) (lf 140203706269886) (lf 5704491029) (lf 5704491029)) (node (lf 270246767524872212) (lf 17047142526) (lf 270246767524872212) (lf 270246767524872212)) (lf 7315497035) (lf 131407277777095)) (node (node (lf 106113677910173) (lf 3227943) (lf 106113677910173) (lf 106113677910173)) (node (lf 35738221977645) (lf 128658296356966) (lf 35738221977645) (lf 35738221977645)) (lf 8855446076609906966672) (lf 4058770143806306730026)) (node (node (lf 8486322024707295297670) (lf 1105925) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 106115691421873) (lf 122610379350171) (lf 110621361574202983892762670))) (node (node (node (lf 1122439) (lf 991351) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 16107315312) (lf 11879702695) (lf 11879702695)) (lf 48933166964805) (lf 123709890961617)) (node (node (lf 50031738724379) (lf 141304224555201) (lf 50031738724379) (lf 50031738724379)) (node (lf 8120639541) (lf 123158187999296) (lf 8120639541) (lf 8120639541)) (lf 15906480325) (lf 62129454243881)) (node (node (lf 3422904355) (lf 3277117) (lf 3422904355) (lf 3422904355)) (lf 139101174472877) (lf 14564368581) (lf 59930565189709)) (node (node (lf 101716705222793) (lf 13422862408) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545776) (lf 12839366271999406669852) (lf 140203773452463))) (node (node (node (lf 1679505) (lf 8255266875) (lf 1679505) (lf 1679505)) (node (lf 62126769446957) (lf 126455112319016) (lf 62126769446957) (lf 62126769446957)) (lf 128107668906181) (lf 6913024067)) (node (node (lf 4093878299) (lf 3293443) (lf 4093878299) (lf 4093878299)) (node (lf 1116998273120764072) (lf 16913072200) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 14966989007) (lf 136904835916005)) (node (node (lf 55528894341157) (lf 3195211) (lf 55528894341157) (lf 55528894341157)) (lf 11732696719620923932718) (lf 794713) (lf 139104396091621)) (node (node (lf 10994736881380318609451) (lf 16644087928) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 13624729795) (lf 139103322218701) (lf 508966138500743216))) (node (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 7084346957107568115856) (lf 131953475846196) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 120410416455883) (lf 130307766132933)) (node (node (lf 14832345237) (lf 3260687) (lf 14832345237) (lf 14832345237)) (node (lf 4501284809600976371738) (lf 136354072559706) (lf 4501284809600976371738) (lf 4501284809600976371738)) (lf 62128917192781) (lf 132506789159081)) (node (node (lf 56628003266595) (lf 3178861) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833775) (lf 136904298930377) (lf 62129856929839)) (node (node (lf 3288703019) (lf 15301927012) (lf 3288703019) (lf 3288703019)) (lf 117111478853827) (lf 69825364451407) (lf 141303419314353)))) (node (node (node (node (lf 1597587) (lf 2040037) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 14228267092) (lf 1433647) (lf 1433647)) (lf 6912860231) (lf 436900847076180000)) (node (node (lf 99516339626131) (lf 141304359002305) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 119859250413626) (lf 105015777091751) (lf 105015777091751)) (lf 6241755205) (lf 130857454854342)) (node (node (lf 864779649745649808) (lf 3195179) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557187765) (lf 139653412798566) (lf 106115557187765) (lf 106115557187765)) (lf 5704933443) (lf 131407546245323)) (node (node (lf 3837174995301750325284) (lf 1187973) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 106115691389089) (lf 122060556427418) (lf 132507192090799))) (node (node (node (lf 4899282953) (lf 2039929) (lf 4899282953) (lf 4899282953)) (node (lf 12819226795) (lf 2064529) (lf 12819226795) (lf 12819226795)) (lf 3837319128084159971396) (lf 141302345441489)) (node (node (lf 120407194837147) (lf 141303419248833) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639529) (lf 131954281152576) (lf 8120639529) (lf 8120639529)) (lf 5436465227) (lf 66528037642341)) (node (node (lf 11476967587) (lf 3350935) (lf 11476967587) (lf 11476967587)) (lf 7084401006900703232156) (lf 990910679573102740) (lf 13429734148749317144620)) (node (node (lf 8560081976655523119240) (lf 14630821978) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 123709890978005) (lf 9372026984762365821102))) (node (node (node (lf 1417373) (lf 17249050845) (lf 1417373) (lf 1417373)) (node (lf 91882494649641645491191824) (lf 16912810024) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560226109437932765320) (lf 106993846205060452603936802)) (node (node (lf 6241394717) (lf 3211529) (lf 6241394717) (lf 6241394717)) (node (lf 34638710399003) (lf 125358553464916) (lf 34638710399003) (lf 34638710399003)) (lf 16040714443) (lf 132506789404873)) (node (node (lf 99517145063587) (lf 3342667) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405471) (lf 53332287332425) (lf 139104396091565)) (node (node (lf 129204227498147) (lf 17046741118) (lf 129204227498147) (lf 129204227498147)) (lf 55530236715075) (lf 8265136760400524181660) (lf 132507192107185))) (node (node (node (lf 139273) (lf 572024230268092478) (lf 139273) (lf 139273)) (node (lf 8855301943827363070096) (lf 12483739706) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 129207314784459) (lf 15369543845)) (node (node (lf 12819112095) (lf 3227925) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 126458870415456) (lf 105015911211163) (lf 105015911211163)) (lf 101553901350691461298487312) (lf 9150634525732254580904)) (node (node (lf 100616656707747) (lf 3342701) (lf 100616656707747) (lf 100616656707747)) (lf 9371810785588483047582) (lf 136354476007624) (lf 69826572574799)) (node (node (lf 7315267629) (lf 16644104312) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 123710025195679) (lf 8892402629997261095088)))) (node (node (node (node (lf 73733) (lf 2072789) (lf 73733) (lf 73733)) (node (lf 7449485359) (lf 15033573472) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 123710025212121)) (node (node (lf 954862087519248516) (lf 141304358904033) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 104465954168998) (lf 128655343566906) (lf 104465954168998) (lf 104465954168998)) (lf 14027432139) (lf 130857387475110)) (node (node (lf 1335331) (lf 3178801) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 139653681234026) (lf 103916399665325) (lf 103916399665325)) (lf 1744981) (lf 130857723322538)) (node (node (lf 97318121824421) (lf 12080685108) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744801) (lf 1810525) (lf 140203907735759))) (node (node (node (lf 237573) (lf 16712016089) (lf 237573) (lf 237573)) (node (lf 16040583343) (lf 12215189544) (lf 16040583343) (lf 16040583343)) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 102815008776339) (lf 9482770504547611443392) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288719529) (lf 116561655005256) (lf 106115288719529) (lf 106115288719529)) (lf 5302214727) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3260741) (lf 29139809902627) (lf 29139809902627)) (lf 9298010295745849426076) (lf 531476438982475846) (lf 139104396091627)) (node (node (lf 1400875) (lf 15301910628) (lf 1400875) (lf 1400875)) (lf 5570601027) (lf 121510733455565) (lf 62129856946257))) (node (node (node (lf 148439304618000) (lf 16980484317) (lf 148439304618000) (lf 148439304618000)) (node (lf 132503030849709) (lf 105565196386356) (lf 132503030849709) (lf 132503030849709)) (lf 1663051) (lf 55531981545509)) (node (node (lf 10805813403) (lf 3195149) (lf 10805813403) (lf 10805813403)) (node (lf 34638576115755) (lf 136353669906516) (lf 34638576115755) (lf 34638576115755)) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 8412490009117514285188) (lf 3178845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200686117047) (lf 5973385289) (lf 9298240007368016167084)) (node (node (lf 129205167055019) (lf 12080701492) (lf 129205167055019) (lf 129205167055019)) (lf 46734412161093) (lf 6510338139) (lf 141303419363537))) (node (node (node (lf 1187977) (lf 141304358887615) (lf 1187977) (lf 1187977)) (node (lf 1378133375302656034) (lf 14631223386) (lf 1378133375302656034) (lf 1378133375302656034)) (lf 129207314768067) (lf 61029808365607)) (node (node (lf 14966841503) (lf 3277083) (lf 14966841503) (lf 14966841503)) (node (lf 103366643761306) (lf 16913268832) (lf 103366643761306) (lf 103366643761306)) (lf 132505178595529) (lf 61030211084387)) (node (node (lf 127005875314855) (lf 3309935) (lf 127005875314855) (lf 127005875314855)) (lf 35738356228145) (lf 52233044189211) (lf 61030076833839)) (node (node (lf 3984766962290204688420) (lf 11275477032) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 8412634141899923931268) (lf 140202699612319) (lf 1007735))))) (node (node (node (node (node (lf 1204357) (lf 1007699) (lf 1204357) (lf 1204357)) (node (lf 11879686309) (lf 12482723857) (lf 11879686309) (lf 11879686309)) (lf 4899528771) (lf 1144036915530023070)) (node (node (lf 10335977619) (lf 140754602934462) (lf 10335977619) (lf 10335977619)) (node (lf 270246767524986916) (lf 16107618416) (lf 270246767524986916) (lf 270246767524986916)) (lf 5436448843) (lf 4353900032388126785574)) (node (node (lf 53330676293661) (lf 3326245) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026781) (lf 136354743648356) (lf 35738222026781) (lf 35738222026781)) (lf 132506252353737) (lf 58830516477995)) (node (node (lf 6715398561535624495238) (lf 3195259) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 292768064398032928) (lf 4501419935184131276826) (lf 110620845065368920025317422))) (node (node (node (lf 1220741) (lf 1135043460841767092) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 15704342545) (lf 7449468967) (lf 7449468967)) (lf 1035941177349128326) (lf 141302345490641)) (node (node (lf 2214764553) (lf 141304224751809) (lf 2214764553) (lf 2214764553)) (node (lf 66524816023605) (lf 109964048269376) (lf 66524816023605) (lf 66524816023605)) (lf 14832771277) (lf 57731273498665)) (node (node (lf 2886000675) (lf 3195187) (lf 2886000675) (lf 2886000675)) (node (lf 106115557138605) (lf 139654620758136) (lf 106115557138605) (lf 106115557138605)) (lf 396363501956268052) (lf 62129722712165)) (node (node (lf 128104984289447) (lf 12885426181) (lf 128104984289447) (lf 128104984289447)) (lf 141300197695665) (lf 51133398294557) (lf 140203773485263))) (node (node (node (lf 9887797121271134814212) (lf 8523833435) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 62126769446959) (lf 119858042454056) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906183) (lf 6778806339)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1116998273120780468) (lf 128656283091016) (lf 1116998273120780468) (lf 1116998273120780468)) (lf 7449862223) (lf 66527500509225)) (node (node (lf 29140078370853) (lf 3227975) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 729173) (lf 130307900350637)) (node (node (lf 58827831861283) (lf 16107044869) (lf 58827831861283) (lf 58827831861283)) (lf 3615931174303144902723) (lf 123709890928845) (lf 508967238281003056))) (node (node (node (lf 1433735) (lf 69827243663455) (lf 1433735) (lf 1433735)) (node (lf 132503030833321) (lf 125356405981236) (lf 132503030833321) (lf 132503030833321)) (lf 12175328513094859710530) (lf 486444291670442020)) (node (node (lf 12684894365) (lf 3162383) (lf 12684894365) (lf 12684894365)) (node (lf 4501284810151336230938) (lf 126458467762266) (lf 4501284810151336230938) (lf 4501284810151336230938)) (lf 62128917192783) (lf 128108474212521)) (node (node (lf 25841275035683) (lf 3318163) (lf 25841275035683) (lf 25841275035683)) (lf 140200551866551) (lf 8120901705) (lf 62129856929895)) (node (node (lf 1053944578930204834) (lf 14228185172) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 97926681079912863791333380) (lf 69825498701903) (lf 132507057856689)))) (node (node (node (node (lf 1335431) (lf 679987) (lf 1335431) (lf 1335431)) (node (lf 15906218149) (lf 13422362641) (lf 15906218149) (lf 15906218149)) (lf 6912811079) (lf 53332689952801)) (node (node (lf 5704687637) (lf 141304359002361) (lf 5704687637) (lf 5704687637)) (node (lf 103916265447573) (lf 105565599039546) (lf 103916265447573) (lf 103916265447573)) (lf 5436448837) (lf 131407277777063)) (node (node (lf 123705863954589) (lf 3309863) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977629) (lf 131956831289446) (lf 35738221977629) (lf 35738221977629)) (lf 8855446076609906933904) (lf 4501501009324950503466)) (node (node (lf 1384489) (lf 1106053) (lf 1384489) (lf 1384489)) (lf 106115691421857) (lf 121510733373595) (lf 132507192090855))) (node (node (node (lf 1368199) (lf 8523800679) (lf 1368199) (lf 1368199)) (node (lf 12819243183) (lf 16643981329) (lf 12819243183) (lf 12819243183)) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 155035032059931) (lf 141303956250849) (lf 155035032059931) (lf 155035032059931)) (node (lf 4362543145) (lf 125357211287616) (lf 4362543145) (lf 4362543145)) (lf 15906611405) (lf 66527500755017)) (node (node (lf 6644129827) (lf 3309885) (lf 6644129827) (lf 6644129827)) (lf 139101174472861) (lf 14832804037) (lf 59930565189677)) (node (node (lf 128105521225897) (lf 14227767301) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 12839366271999406604316) (lf 9372026984762366017742))) (node (node (node (lf 1286277) (lf 8255135803) (lf 1286277) (lf 1286277)) (node (lf 62126769446953) (lf 128654135607336) (lf 62126769446953) (lf 62126769446953)) (lf 128107668971721) (lf 6913024035)) (node (node (lf 6241361947) (lf 3326211) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (lf 16040730831) (lf 128108608659657)) (node (node (lf 88253503491431971867082756) (lf 3244363) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1432213954964701230) (lf 8120901705) (lf 132507057823949)) (node (node (lf 102816082665643) (lf 2064389) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 139103322218653) (lf 132507192107241))) (node (node (node (lf 1695919) (lf 572024230805094494) (lf 1695919) (lf 1695919)) (node (lf 8855234388183685070992) (lf 136351522422836) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091) (lf 15638241477)) (node (node (lf 14832607389) (lf 3293455) (lf 14832607389) (lf 14832607389)) (node (lf 105016045559979) (lf 16913219674) (lf 105016045559979) (lf 105016045559979)) (lf 62128917192777) (lf 136904835670185)) (node (node (lf 1324083581899038754) (lf 3195245) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200551833759) (lf 123159866671304) (lf 69826572574823)) (node (node (lf 3020251173) (lf 15436144742) (lf 3020251173) (lf 3020251173)) (lf 125907571876035) (lf 8523604047) (lf 132506789224625)))) (node (node (node (node (lf 1597603) (lf 2040021) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 14630469649) (lf 3288719403) (lf 3288719403)) (lf 12027736546106405347394) (lf 436900847076114464)) (node (node (lf 117108525670547) (lf 141304358969585) (lf 117108525670547) (lf 117108525670547)) (node (lf 104465954168998) (lf 123157785346106) (lf 104465954168998) (lf 104465954168998)) (lf 7315497029) (lf 130857454854310)) (node (node (lf 1008894837821505680) (lf 3244331) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115557187757) (lf 131957099724906) (lf 106115557187757) (lf 106115557187757)) (lf 745555) (lf 130307900137643)) (node (node (lf 3837174991453258285064) (lf 11274616837) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 141300197744825) (lf 999920078253801626) (lf 140203907735783))) (node (node (node (lf 9740205152083120300036) (lf 17249018089) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16040452267) (lf 17046683665) (lf 16040452267) (lf 16040452267)) (lf 3837319124235667931144) (lf 9445746397716005191888)) (node (node (lf 102814874558611) (lf 9482770506747171700960) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 136352327729216) (lf 106115288719541) (lf 106115288719541)) (lf 5436465223) (lf 62129454227529)) (node (node (lf 11476983971) (lf 3178821) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 6376022087) (lf 13429734148749316948012)) (node (node (lf 8560118005452542083208) (lf 15033171973) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 123709890977997) (lf 9372026984762097385646))) (node (node (node (lf 1679517) (lf 17249050813) (lf 1679517) (lf 1679517)) (node (lf 91882494649641645356941328) (lf 139649252048936) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560262138234951729288) (lf 1876069)) (node (node (lf 4093878293) (lf 3227913) (lf 4093878293) (lf 4093878293)) (node (lf 33539064487979) (lf 126458065109076) (lf 33539064487979) (lf 33539064487979)) (lf 14966972615) (lf 132506789404841)) (node (node (lf 125905692565667) (lf 3178833) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117051) (lf 66526963769429) (lf 139104127590605)) (node (node (lf 129205167038635) (lf 1105937) (lf 129205167038635) (lf 129205167038635)) (lf 46734412128323) (lf 9298154428528259072156) (lf 141303419363561))) (node (node (node (lf 270353) (lf 572022031244836926) (lf 270353) (lf 270353)) (node (lf 3959857203) (lf 12886392896) (lf 3959857203) (lf 3959857203)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 14966595743) (lf 3162395) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637226) (lf 128657893703776) (lf 104466222637226) (lf 104466222637226)) (lf 114912858317001) (lf 9150666052579047833768)) (node (node (lf 127004935774371) (lf 3211631) (lf 127004935774371) (lf 127004935774371)) (lf 9371806279240076607646) (lf 1794139) (lf 69826572574767)) (node (node (lf 4094009381) (lf 2064519) (lf 4094009381) (lf 4094009381)) (lf 117111747322053) (lf 140202833862863) (lf 9445818464107209818288)))) (node (node (node (node (lf 172037) (lf 2072757) (lf 172037) (lf 172037)) (node (lf 3154468903) (lf 15301640209) (lf 3154468903) (lf 3154468903)) (lf 127007486173379) (lf 123710025212113)) (node (node (lf 270357) (lf 141304358904001) (lf 270357) (lf 270357)) (node (lf 12752183462) (lf 131953878499386) (lf 12752183462) (lf 12752183462)) (lf 13758980293) (lf 1908841)) (node (node (lf 2617548835) (lf 3211569) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665309) (lf 136355548954736) (lf 103916399665309) (lf 103916399665309)) (lf 46734814781461) (lf 1071986469458493610)) (node (node (lf 101716168335525) (lf 1490949) (lf 101716168335525) (lf 101716168335525)) (lf 106115557171377) (lf 53332555817045) (lf 140203907735727))) (node (node (node (lf 368645) (lf 16712016057) (lf 368645) (lf 368645)) (node (lf 8781505959783715651750) (lf 102265856147496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 110514274869385) (lf 9445746397715736690848)) (node (node (lf 120407194820755) (lf 9482761497348356702400) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184567) (lf 119860189937736) (lf 136902151184567) (lf 136902151184567)) (lf 6375989323) (lf 57731139051561)) (node (node (lf 55528088969251) (lf 3293509) (lf 55528088969251) (lf 55528088969251)) (lf 9298023808193998979228) (lf 1777753) (lf 132507057873101)) (node (node (lf 25841543503907) (lf 15435874309) (lf 25841543503907) (lf 25841543503907)) (lf 6644342851) (lf 139103053766869) (lf 62129856946225))) (node (node (node (lf 1302673) (lf 16980484285) (lf 1302673) (lf 1302673)) (node (lf 106114751783081) (lf 109963242962996) (lf 106114751783081) (lf 106114751783081)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 10537361557) (lf 3244301) (lf 10537361557) (lf 10537361557)) (node (lf 34638576115739) (lf 16913170516) (lf 34638576115739) (lf 34638576115739)) (lf 1712209) (lf 136905372803301)) (node (node (lf 8412526037914533249156) (lf 3195229) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 140200686117039) (lf 8120901717) (lf 8855504637150434525356)) (node (node (lf 129205167022243) (lf 1491079) (lf 129205167022243) (lf 129205167022243)) (lf 55530505183301) (lf 53332690034767) (lf 141303419363505))) (node (node (node (lf 1319057) (lf 141304358756543) (lf 1319057) (lf 1319057)) (node (lf 1482805) (lf 15033876576) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 56631493189671)) (node (node (lf 999903581619609754) (lf 3277089) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 104466155389082) (lf 139653010145376) (lf 104466155389082) (lf 104466155389082)) (lf 132506252353743) (lf 61030211084363)) (node (node (lf 100617059360931) (lf 3342703) (lf 100617059360931) (lf 100617059360931)) (lf 35738356162593) (lf 52232909905947) (lf 69826438324303)) (node (node (lf 11879686315) (lf 12080021521) (lf 11879686315) (lf 11879686315)) (lf 8412670170696942895236) (lf 1144037465621479630) (lf 974947))))) (node (node (node (node (node (lf 1335429) (lf 1007667) (lf 1335429) (lf 1335429)) (node (lf 12685025453) (lf 12483436602) (lf 12685025453) (lf 12685025453)) (lf 56629748359235) (lf 1843297)) (node (node (lf 1220629) (lf 1153061708313116862) (lf 1220629) (lf 1220629)) (node (lf 270246767524986900) (lf 16644489336) (lf 270246767524986900) (lf 270246767524986900)) (lf 5167996997) (lf 4353927054535982366758)) (node (node (lf 6510092321) (lf 3162407) (lf 6510092321) (lf 6510092321)) (node (lf 33539064504365) (lf 16913301604) (lf 33539064504365) (lf 33539064504365)) (lf 8265082710607389065360) (lf 4501501009324950700106)) (node (node (lf 8486285992611741450374) (lf 3219847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292766964886405152) (lf 4501428942383386017818) (lf 110621361578709332567638062))) (node (node (node (lf 1351813) (lf 8523817079) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 15704662122) (lf 7449600047) (lf 7449600047)) (lf 1646665) (lf 123710025113761)) (node (node (lf 396347555681828872) (lf 141304224686305) (lf 396347555681828872) (lf 396347555681828872)) (node (lf 3825639465) (lf 116561118134336) (lf 3825639465) (lf 3825639465)) (lf 15906513101) (lf 66528037642343)) (node (node (lf 3422871587) (lf 3309875) (lf 3422871587) (lf 3422871587)) (node (lf 106115557138589) (lf 17047715966) (lf 106115557138589) (lf 106115557138589)) (lf 414379549934518292) (lf 62129722712141)) (node (node (lf 128105521160359) (lf 12885991488) (lf 128105521160359) (lf 128105521160359)) (lf 141300197695649) (lf 53332555767885) (lf 140203773485231))) (node (node (node (lf 1286289) (lf 8523833403) (lf 1286289) (lf 1286289)) (node (lf 35737416605737) (lf 123156577386536) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125705) (lf 6778806307)) (node (node (lf 1286173) (lf 3227907) (lf 1286173) (lf 1286173)) (node (lf 1116994424628740264) (lf 131954818023496) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 14027448523) (lf 108807751488355205487591464)) (node (node (lf 55528357437477) (lf 3342663) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 6510288969) (lf 139104127639757)) (node (node (lf 10994520702001000833058) (lf 16107217008) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13356277955) (lf 139103322218709) (lf 4169459615997977296944))) (node (node (node (lf 1695879) (lf 69827243663423) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 126455917625396) (lf 132504104607917) (lf 132504104607917)) (lf 12175328519692063703115) (lf 486445941139210276)) (node (node (lf 14832378013) (lf 3211535) (lf 14832378013) (lf 14832378013)) (node (lf 4501284810151336165402) (lf 128657491050586) (lf 4501284810151336165402) (lf 4501284810151336165402)) (lf 53331750395977) (lf 136905372803273)) (node (node (lf 56627600613411) (lf 3309923) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866543) (lf 123709622493385) (lf 69826572574827)) (node (node (lf 1053944579064422562) (lf 14630838362) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 97926681115941660810297348) (lf 6376087631) (lf 132507057660081)))) (node (node (node (node (lf 1597575) (lf 549504032302579762) (lf 1597575) (lf 1597575)) (node (lf 15906349229) (lf 13422960712) (lf 15906349229) (lf 15906349229)) (lf 5302181955) (lf 53332555735073)) (node (node (lf 46732801187861) (lf 141304359002353) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685090997) (lf 109963645616186) (lf 12685090997) (lf 12685090997)) (lf 6241787981) (lf 128108608413863)) (node (node (lf 123708011454623) (lf 3326247) (lf 123708011454623) (lf 123708011454623)) (node (lf 11658630518499585654812) (lf 136354877866086) (lf 11658630518499585654812) (lf 11658630518499585654812)) (lf 696403) (lf 4501492001575335968810)) (node (node (lf 26940786663461) (lf 1187845) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744829) (lf 122610245001371) (lf 140203907735787))) (node (node (node (lf 1630343) (lf 1040503) (lf 1630343) (lf 1630343)) (node (lf 16040468655) (lf 16644186232) (lf 16040468655) (lf 16040468655)) (lf 44535120437257) (lf 141302345474257)) (node (node (lf 155037179543579) (lf 141303956250817) (lf 155037179543579) (lf 155037179543579)) (node (lf 66524816023593) (lf 126456722931776) (lf 66524816023593) (lf 66524816023593)) (lf 8707854109071898132676) (lf 66527500754985)) (node (node (lf 3615787041520735256611) (lf 3277119) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 139100905971885) (lf 121510330671253) (lf 62129722662989)) (node (node (lf 6789194545579406164104) (lf 14228168788) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 12839352759550854397980) (lf 9372026984762366017710))) (node (node (node (lf 1417349) (lf 13946306040904549089338) (lf 1417349) (lf 1417349)) (node (lf 91880723694654925561987088) (lf 131952670539816) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8560262142083443769540) (lf 7181459523)) (node (node (lf 2214830101) (lf 3350935) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399027) (lf 119860995244116) (lf 34638710399027) (lf 34638710399027)) (lf 13893198023) (lf 128108608659625)) (node (node (lf 88255274378863047984037892) (lf 3260747) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115691405495) (lf 729161) (lf 132507057823917)) (node (node (lf 129204361732267) (lf 2064517) (lf 129204361732267) (lf 129204361732267)) (lf 1613893) (lf 139103053717709) (lf 141303419363565))) (node (node (node (lf 927837191354318982) (lf 572024230805094462) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8855301943827497320592) (lf 16912908340) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410282221763) (lf 15638241445)) (node (node (lf 8117414157133615939732) (lf 3326223) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105016045559963) (lf 139652607492186) (lf 105016045559963) (lf 105016045559963)) (lf 101553310987325458780586000) (lf 9150666052579048063176)) (node (node (lf 1324114368627269666) (lf 3244397) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 7084410014100092207262) (lf 136354476007636) (lf 62129856897103)) (node (node (lf 3288703013) (lf 15704580202) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 123710025195727) (lf 9445818464107210014928)))) (node (node (node (node (lf 873787397950718084) (lf 2039989) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719399) (lf 14630920282) (lf 3288719399) (lf 3288719399)) (lf 113812943986883) (lf 436900846807679008)) (node (node (lf 810733704834072708) (lf 141304358969569) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12752191671) (lf 125356808634426) (lf 12752191671) (lf 12752191671)) (lf 7315628109) (lf 1071984270166769830)) (node (node (lf 1008911880453079184) (lf 3260715) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115557187741) (lf 136355146301546) (lf 106115557187741) (lf 106115557187741)) (lf 680003) (lf 131407411765419)) (node (node (lf 3837174995301750325256) (lf 11275378728) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 106115691323553) (lf 120960977551514) (lf 132507192058063))) (node (node (node (lf 756683911430455428) (lf 17249018073) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819226791) (lf 17046839422) (lf 12819226791) (lf 12819226791)) (lf 3837319128084159971336) (lf 8302034753247350751392)) (node (node (lf 120407060603027) (lf 9482770506747171700928) (lf 120407060603027) (lf 120407060603027)) (node (lf 101717107974313) (lf 16913006656) (lf 101717107974313) (lf 101717107974313)) (lf 6376005711) (lf 62129454227497)) (node (node (lf 93469629776035) (lf 3195205) (lf 93469629776035) (lf 93469629776035)) (lf 9298023808194401697948) (lf 680007) (lf 13429720636300764741676)) (node (node (lf 8560118009301034123400) (lf 15033475168) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 139103322218715) (lf 9372022478413690945710))) (node (node (node (lf 1679533) (lf 141304224653533) (lf 1679533) (lf 1679533)) (node (lf 97318524526761) (lf 12215287860) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769480) (lf 59930162520133)) (node (node (lf 6241361941) (lf 3326217) (lf 6241361941) (lf 6241361941)) (node (lf 33539064487963) (lf 128657088397396) (lf 33539064487963) (lf 33539064487963)) (lf 16040714439) (lf 136904835915977)) (node (node (lf 99517413531813) (lf 3211601) (lf 99517413531813) (lf 99517413531813)) (lf 106115691372719) (lf 6510288981) (lf 139104127590573)) (node (node (lf 102816082649251) (lf 1187975) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 9298167940976408625308) (lf 132507192074449))) (node (node (node (lf 401425) (lf 4686022498755334094910) (lf 401425) (lf 401425)) (node (lf 3557187619) (lf 13423263816) (lf 3557187619) (lf 3557187619)) (lf 129206509461699) (lf 1892455)) (node (node (lf 12819095707) (lf 3195163) (lf 12819095707) (lf 12819095707)) (node (lf 104466222637210) (lf 131956428636256) (lf 104466222637210) (lf 104466222637210)) (lf 123709085573325) (lf 9150666052578913616040)) (node (node (lf 100617059377319) (lf 3244399) (lf 100617059377319) (lf 100617059377319)) (lf 1581121) (lf 52233044189259) (lf 69826438324327)) (node (node (lf 7315234853) (lf 17046757502) (lf 7315234853) (lf 7315234853)) (lf 125908377215173) (lf 140202833862815) (lf 9445818464106941382832)))) (node (node (node (node (lf 303109) (lf 1876181) (lf 303109) (lf 303109)) (node (lf 4228243499) (lf 15302008932) (lf 4228243499) (lf 4228243499)) (lf 927851487757353094) (lf 123710025212065)) (node (node (lf 172041) (lf 141304358772929) (lf 172041) (lf 172041)) (node (lf 1515577) (lf 136351925076026) (lf 1515577) (lf 1515577)) (lf 14832738507) (lf 62129454243941)) (node (node (lf 2885984291) (lf 3244337) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 16913399920) (lf 139100906021045) (lf 139100906021045)) (lf 51132995510293) (lf 129758144315562)) (node (node (lf 128104447402149) (lf 1491077) (lf 128104447402149) (lf 128104447402149)) (lf 106115557171361) (lf 53332555817037) (lf 140203773485287))) (node (node (node (lf 368669) (lf 141303956185273) (lf 368669) (lf 368669)) (node (lf 1450033) (lf 105564391079976) (lf 1450033) (lf 1450033)) (lf 119311039013063) (lf 9445746396616225063072)) (node (node (lf 120409073901723) (lf 3162371) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297257) (lf 123158724870216) (lf 136901614297257) (lf 136901614297257)) (lf 7449731147) (lf 66528037642313)) (node (node (lf 29140078338083) (lf 3342661) (lf 29140078338083) (lf 29140078338083)) (lf 1564735) (lf 6510288981) (lf 132507057873069)) (node (node (lf 58827026571307) (lf 15436128358) (lf 58827026571307) (lf 58827026571307)) (lf 5033746499) (lf 121510733455517) (lf 62129856716849))) (node (node (node (lf 1433745) (lf 16980353213) (lf 1433745) (lf 1433745)) (node (lf 132503030849705) (lf 116560312827956) (lf 132503030849705) (lf 132503030849705)) (lf 58829979639883) (lf 486445941139456068)) (node (node (lf 12684861595) (lf 3260685) (lf 12684861595) (lf 12684861595)) (node (lf 34638576050203) (lf 139652204838996) (lf 34638576050203) (lf 34638576050203)) (lf 53331750412365) (lf 132506789388489)) (node (node (lf 8412526040113556504708) (lf 3244381) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200686117023) (lf 66526963769417) (lf 9298226494919463764140)) (node (node (lf 837765199746654370) (lf 12483354682) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 69825498701915) (lf 132507191877809))) (node (node (node (lf 1450129) (lf 140203773386943) (lf 1450129) (lf 1450129)) (node (lf 33538661834789) (lf 15302312036) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 61029808136231)) (node (node (lf 1318945) (lf 3178789) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 126459138850916) (lf 1548349) (lf 1548349)) (lf 123709085556937) (lf 61030211084331)) (node (node (lf 127005338427555) (lf 3252619) (lf 127005338427555) (lf 127005338427555)) (lf 35738221944865) (lf 4501428942933745877066) (lf 69826438324271)) (node (node (lf 11611234469) (lf 12080783412) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 1008928926708908190) (lf 974931))))))
set_option maxRecDepth 524288 in
private def p2438096 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a025f3c81513592f96201853a97c723a44a2c97f12892f86324880e97bf20c428a85e717bb104c29d4bd7856a2f5a5edc5110a492f663ca87f697af0ca41d9491791f625e448b4bd587be198a5e9c6410cc12f464248bcf8a22203a5e6c949130624d25ccc4d717312f2e3d584d700dd2f260ee8720978f190c3928708977705d436c869897631e343904ba3904e21ba5ccc23b00dd2da644a888096bf190c3884b4b96be2bd44218afd16962ec45af8af510922b845cc858f0182210c57e89e914362e8c1b385d916962bec40288030ff626dc40c881b1022220c5788af9111e215457b82f50e4a1acc0eb80170cbe0f3c5b44b9996be2bd44218afd13d2286c4248ae117460d9c5a58afb1106215417b4b978eca2bca5c1c4a10b2d2d2e5af8af515f6210c57e8b4b10fe27a450d884915c22e8c11a82f506322aac190831f06461e7457b87ab15e617ec3b189b71032217440882fd15e22be40608b83172e057a5a5cb4b16be2bd44218afd10922b8450d89e917762efc5cc4bbb96962d7c57a884915c22eec5dfc4d30b212e5e57d82ff063e0bc45cb8a6297772d7c57a884315fa2bec442885516be2bd44248ae1143627a417a82f7046a02fc0374bb7839a0be25ccc36906ce01ba5a5cb5f15ea2bec4248ae10b82286c4db85c300b20c844f48b9905ea0bdc0e680bf169601ba5d3c403079e0f325cccb5f15ea210c5cc4b8f8f362d86447888096872d0c0014b5f96c22bf45ae8b5f15a12e2e40c8af096c32bec5c58b6103b607740ea8a1b13d226dc4228b8f15c211ec23c8473002e01bc02c80c10b862f125afcb6115f62d7c18f8a6305da0bfc4038ba717492d7e5db8b5f16c22e2c0ea8a1b136e127c02c8bb981c20bda5dbcafb16c22e2c0ed81dd143627a44db8bbb176e2efc5558bb915ee223c57e884515c211ec23c801700de03045e2c2f7178703ec2c94bc18182164a5dfcbbb15f62d845c581db03ba286c4f489b711262bf44228ae108f611e400b806f01822ef61a982f697772d845c587170e2a2bec43082ed171e220c57e4bb995f61ee41bb8bb7177220445af88ba97732d845c5871703b6286c4f482f715f6204445d888b01f213440374bb790aa2bea5dac40309b52ece1ec865e971b050c5ba4b8b96c2076c0ea8a1b13d226dc5c58b8d15fa211457d8ae1017e02e40378b5b00b21c642e084d90b212e365c68afa973f12b438c4b8d96c22e2c1798b8d173e220a5c6cb61171607740ea88030ff6286c4f489b70ec62e343c7879f016202ec57988191022016400b8b2f0d02100c1e683e9081a2afa5d8cb5f11152ebe1b482f6973f214438c4b8b96c207545cf8ae1108a2bf45af8b8b05ed2eb643f82f6973f286c4db859715f62e7c2e1805897172e2c57d4ba38bf617e40374b8b97462bf45b082ed143626dc5ce8bab15ee204438c8af90ec61e7c5c58af29757223c5d4c78f1105230e4618002974f0a7c14b8a7c974b02341434b8b90061fec353868302c62e2a5bac00302962dd25d1cb6105e2075450d89b7108a2bec570832300b22e7e2e08596970b170402c4b6196c20bec4f48a1b170a2bf45cf8b8d0e3626dc5ce8afa97430d9c17e4b9f970a2bf45b0836905f92e761918b5a970b2d8450d89b715f62e1417d8b8f95f60c8c5c74b858e3e2d6c19182fa96c3286c4f489b716c2037c5c280bf17262e3457e8b8f15f62d6c38f4b938e361c8410784a100b12e165b080df143626dc5c28b9297332d7c57e4b61943626dc5b080b905ea2e645c2871a96c32b844228b6115f92e6e11b8136973303dc50d89e9136e08ec03787a509a62bf438f884515f62b8405c8b5a97272b8457d884515fa1c7c50d89e9136e0bfc17780df06320c8418f8aab00b2298c238846d172602ec07c80170e361d8c3c7879f15ee2bcc5cb8af9111a22125cbc80710061fec15286a70d060a140b18b95827204da5c9cae1108a2bf450d89e900de2e463d3871a971f286c4db884515f62b84190847300b12e363d387a500dd2e2e14e8a7c9713239c5c3c04511b7231446d4b8596b62bea5c1c2ff0d66201c4018a1b13d226dc5c1801716f62bd4421872515f62bf418c8321063e2aac02c8a630b8211bc15285910bf201bc142865f02920f3c52384af09ba1f0c3e587630eca08fc579817904792e0e50d89e9026e2e0c57a871b0e3e134c11c806e9707058c17f86b3100e200c3fd8afb06320c7c5558a63054a0a140a48a4702ea2bcc5c0c7650d052dfe4608b7d917e000a5bdc47b0e3d2de60478b7780062dd602288bf16e7260c46c4b71800625544c188be96df1acc3304b6d80b613bc5b2cb6511c92dae10182f496d32b442a1853b08060f325b3c94916cb260c4aa4b63881a1a025b0c2f516bf0d9453e4b5d90362bea5adc7490e8e01625acc47916af17e42c84b5586260bda5a9c3df157d2d464188680969f105c5a6c47507992d2e421884915fa2b842fc8b4709a616642c882f31693214c4424b479102222c4298b4585e6164a5a1c05b1186261c4734b4191ce016a59fc08701092cf61e48718967705ec34c4b3994ce1a9c5354b37854a29d259acad50d4e2b62599c5490a9a2afa598ca75054a295a597cb2d160a2c3c34f8b1c965b2cb457f86a716052cb635086b316192cae2a48af096532ca42a1854915a12ca656d853f15f1) (ReplayFast.packedGroup 6 0x6cc3fc81390e462f4a685c53d1466332450588bf19ae20446818a371036018402f87b111063426448856e9a0f1bac2068a0e9a0b1d8c3b28883111e28aa681c53d146620445178cc91416206450f88bf19ae288c3508829144e190c42187770d062e8c0b1833f19cb0a745014cd7902228bc40c8a1f144e335c34e86b3145620445178bd9146e209c4218819143e190c040807f19ca214445387f314361d8c680c5e310d93396421808100fe1fe43fb87230ec61c245d181bb067e0d0c6804bd9810201fc4478bd899af206450f881b142620744ff8811145e20ac513864300fe01ec66b8139029227ec67281b30daa1b6c5158a0f0e4a336a680c2f5140d335e321808100fe01ec5ea86610cc6283c3918725079e28ac66b87f908a6223c4538403146e286c67cc50f0bc614ea45fca33103a27fc4088a2f1992282c1528a271032287c321881b142614f44c7808100fe01c417f885510ba33cc4158cf9146e210c45f8d011a0619843928a2b19ae1fe2681ca03101a01fc03d813902920a044fd852502f606cc1ef86db141d34065198a27102228bc40c8a1f10aa2174679882b19f228dc4218a030c86288c3bb8683174633fe0b18bf899f328cc40e8cc90092011c1998cf906ca280a67cccf9144628cc4088a2f103a27fc40c8a1f1036284c6648a0b054a0bfc42a885d19e620ac5138643010201fc030805f11061d8c3d886810ff2103450786eb13f633f60a48cfb811a0a2a67cca33102228bc40e8cc91416215442e8819143e33cc02480470666289c321881b142601fc03d8a0306ca220c3b1879514561c943e28cdb0cc20934507813913f61b6c0bd81b299ef1b6c3494cf182f60a72664ca331036284c40c8a1f103a27fc4088a2f144e263c03f807d00e2332417f885f10aa217418c8a07109609d46798cf1146e209c45f829f07620cfc4088a2f146e209c40e89ff04ea289c4258819143e190c40d8a1305ca2f440548a1710e217642c948bf8c86203c14382850a26147404781430296000c32f88bf0e56230446cc8d9008933d6674888299e7020403f869d0d663332678c27500fe01f467483b119df0a7c5d24cc9944e33245194ceb8bb218ea66bc69d0da61b5450789fb02922f52664ccd71992206c5098819143e20446754cc99086212c6648a3699d728bc03f807d19d633bc1d98893115228dc3b38a2a99df1d8c321808100fe0e546748a370eee1d9c5118a2b0fea1fdc39186d319db336c5074ceb867e28bc5d18a3719d30d6c5014cd79032287c3218811145e01fc03e83af10a622ac44988a9143628dc5158843104e1c943b3870710da116c2ec85df19ad339e0db8ce582f6280a671c35b19c305ec6584cdf8a1e333a66ec6db056627ea66dc6b9198d336640f8a1299af164450b4b7d9182050c5be4cd58ec621b2669c40d0a7533466658a02999f02342914ccd8ff228aa665c35b076133261aa8a06998f0f7c32f4cc580b61e14476896512f5330e0e081c50b0615fc055846108ba2dda660c34310e532fe4008cbd811a052415382889293260c4a44337879212741ff4335866e014c19a4cbb8c82190c587878d162d31862818c6099730aec65bc17b036d300e1968c02996b1e64659c17f0d2932c615d8294995f04442e68638995b2204442835f173132ae25680590b9a1d7a654c4a907f1329e25483fe993f327c6538a410d6e2b02653c6c30d6a2922652c7990fed327e64f8b0299470a9c650c033014d327e56386bd149d327664e8ac30d7a292a64ec6a30d4a29025c2c5c31709326e26984c70fed22261ae879d111132661ad8884992f106c3494c958bb221c2649c6d30d29324613483aa991f150c6104c8d84360e12645c163053132263c78b68990f14143c687ee990b09340cc4c83937a2ff44dc4c8180b60d2463fc8eb12f224ba63ec82b0c921a9c5b14be797ce308463dc9ad1036273263cc73b0b6e218263bc0c1010930fe25b8c3e981b0b0460648ef84ba0ea2467c05b119e23ba63ac3850f7e185a639c4ed0c2d31c60b1829a98df0cfc14b4c6d901a1492635c82d0f0221b2634c0c105f91d363a6805898cf178c43a4c658ea21fe2631c4790b3131863a687f898bf0d3c17b4c3d8ea230f262ec35b181d316e1ad829698b319044074c578eda3156320868098a71034628c6410d09313e1a78296989b05ec34a4c4b86ca0bda5f3c5510a8a2f9c4e44c498f522202623c17b1801311611b806e9887100c3404c418bca185c61fc4b910d930f63a980588d131ddc34448f5930623d261dc0fb06e530e643884c510dd239e02d80af11ce23de4c388f6986f178c4178870986b0af414b4c33852e0e8417b4c3186320bda617c01f003a0a22616c33f10e130ae29d84c310d930a63b9886c984f0ca415a83ac984b0c7c17b4c23857e0a5a610c021003a306a60fc6a7183b19243414c1b8a1e149260cc2b9052d305e11c829c8eaf1d5c02c4c158f2a220a5edc021003a2f6a609c35516a930462ef8870981f0ad414b4c0d84d20eca605c30105c5302615f8298980f11ec2cc4c058b66164a601c32b00b1300615b829897ff1db44374bfd8c82008400f866297f7102c3404bf9867e0a725fbc22310dd242e4bf890a97eb007c00e8bf384ea0a225f8c2b505312fbe1ad829c97db1b7c5f5c3f708b12fa6209853b098a)) (q (ReplayFast.packedGroup 6 0x2e4a3a6c74f0e991d663ac80570eb52396127805b11ca246a4a0c9831281389e33086670c8a0f8a712c641105a1db43414e2382f60a52710c6b71aa5387e4378e1d868629d270dc82f151538664178b129c2f0154029875c9c2b176c5304e13948e2bdc57e8a95049a0d0c1c04e1186c62e62707c807050917462e885cf00b138362e585cd00b1382e2ce85df1aad38262f086171c0f12d429d4e0587420e3c14a433380aa015c1994e0381f60dc2700c53f1a9537fe41486a10d0937f625385069bf719046634c45805a31126fcc79d1bef0d9c4414df584be1e743fb4df38aa614446a84df186da22126f7c27514e537b64f9806e9bd719043218b0a91cb260c4724de9879211fa6f3c5db1bbd3796445888106aa22f26f0ca330143287c6f080a09b93210c43640a19ac2372c5178d030b6e286c51185bd1426143c594882b010201ec2cd8521079e0f7c2b78a0f08a21164201868b0db61b4c291853b13f628ac04e80a10bc6280c51b8d9f1116282c19f8dc89bc3340c2de8dcb0b6e2ca450d8a2f1ac2166c2b78de09bc709d41424de1943e284c6f08a370c821a8433b850f1056020403d805d008e275c0308521079e0f7c6cd8a0f08a21a14212816300260f2c50185991a0e030a6f0c50f1056178c29083cf1b3614ea6efc8310a7537764238a069bb7148c04e86129bb322344404dd7849a1f2a6cdc08100f6100c2068d9a9bab1a7c32f4dd383020a726e8c5411aa1373e3cf88809b9b14e421b4dcb902228ca6e4c24d0709371e32086a51afd36d6421886e9b5b0aec1d94d678ec61c6a681cd61010201f4023804b0b36285c6818dbd0ba6175431e8dad1b6a216442b8a37145e209c6b34dc582920a226e1c88f0f2a22026e0c84510d936fe040807b13ae018422b845907d610926dec81b146536ee08383849ae7151c6b94d6d8ec635b26dcc1750d2936de01981949ad70cfc14a4d678bd214544228d6b0b0621c4054833f05ba359a5f5c08100f62faa6dac8a30c7936ce2068db189da10ca6d7c5590a4136b6448863c9b570f3c2904da9868621ba6d3c7251ac936963b6886c9b471b7c3fc4d658c861982474c8e900b52f5e15882ab1416280c5eb89fe99970a7c6654d039b4614f42cd8a330b8e284c69c8d651425332e5018ccb1a05368e023804b0a52174a6d0c6e113f5339e1598ce713f5367e4498c989b3b004c0608d3c9b3711445074d99913201fc03e835b057a0ec26cbc9fb1972288a6b0cd611465365641189fe9b270d944414d619ac2018402e85bd0b8e17fa6c8c7b50e31363e1a78a06999701fc03e8893199536363b28d8b8c921a026c4c4ed0abe18426c3cd870709351e2018d469b0b0cfc6c287c49b0f0cfc6c2c7631105355e2b18d569b0705245e94d81879e11426bfc1490cc535f636887f69af7210c6a24d798e46197a5f1cbe300b535de2ab8d569aeb02341444d7389da18426b8c149050935be2ae8cce9ad721142bf880f10da116c38187631ad535b63b38d6b8e32289a5ebc07f00fa2f5a6b0c06100ba358430186051ad316dc5194d6785ee281a6b0c04b008e35842eb85f10ba9334e418850f19a53586509859b1ac228bc2a18d391acb02346b1c81d13fd3586509859b102e27fc6afc54519bd35760a4828a9ab709340cb4d59902e27fa6abc1070c253556040807f0f1e1cec3fa4d53849a1f126a8c3df0a41353e17f82849a9b17c431d4d4b8a1e14826a4c5db0c21351e3b18680996f01fc03d82bf196d35163b3886c9a8716f42c84d33908634ca460c8c111ca016a673c07f00f60a7c6734d4183021a6a69fc10718e534f623f85989a77284c69cc50f0a4534de23f85969a6b1ddc3404d338ece20bc6804d3189da1f2a697c07f00f605ec0d74d2d8eee1a0a695c2b5076534a61ee865e9a4f0f4c20284349a4b145c5bf4d238bb21642690c68d0539347e2928d1d8b52346e2898b769a33190c39583e10cbd3336040807f0e461c946664d178b522dda68ac6430e4a1acc32f48c5820e0e1a461c8c507b2230a689c10517132e2402d4b73808a2dcc4834bd9810201fc02580490f2a2f643af87f29a2307d40f783869a1f13b43e14d0d8e221c24245846299a301fc03e82a519a2282a685c089050d34260468c1a9a070ac45054cd7820e185a664c16d121222fe46288c28c3714f45138a331022207440c8a2f13fe287c6648a0b117e335c5118d03146e342430d89fa9a131a844148643010201fc0a48bd30e461c94515888f0fea1d8c3418163140634145038d0786ca0a72682c2a519db09d418082848c37340c51b853d146620445178cc91416206450f88bf19ae288c51386431036284c040807f0c361d8c3b28a2b111e1fd43fb87230dd633b230dcd051a0628dc29e8a33102228bc6648a0b1032287c45f8cd714461a844148a270c86206c509807f00f6012c02486830d02058c2018d07027206cc684887d081a283c375875d10c2186c2b74d0980fe058c03d8a271466206450f881b142614f46648a0b117e335c5118811145e1a842018d07027206cc6818a3700c2017c2068a0f0dd61ec468488809a0f190c040807b17a6198c5ea8725079e283c51586eb08a534166818a370a7a28cc4088a2f1992282c40c8a1f117e335c51186a11052289c321808100fe01ec68286830d02058c685888f1a0e) (ReplayFast.packedGroup 6 0x1674407857f098618441e18703090a2d04492846498e309d435d8149050a0bfc1d5823f18e2064a768c6131882169c5c44ec99d923b3e76782af054a28e2767ca3f0552296a764c82710e20d0c5538a3f14b62aac5568aa90a1e3b22766ca3b0552295a765c87114f229f451d8a5714fe29ec28782a91d9309d40a4859d050a0b4c2c149ef860227ba763c847108a2a4a762c8471d393b0e76185e30bd22b82761cafd0bb62bba74ece9d14e53b060e7871c9d7f07743ad4ebd93922be45168b1d0c2618440818ebb89d613945c44eb9856600cc0cc4eb796121aec52a4eb5846a08e409b4eb382fe1a6a758c1dd1cb61c6a757ce5b0e313ab603684d10e4227a40ef4eab8da61a4a754c4d509a20f32753c4cb0a193a9608386149d4713542124d2d8c9220b46964ea194e63a7474fc82d15013a7670e88709d372a1474ccd7b15053a5e3b287069d2b03e40614e938c86197a300c4d90f6a01a430145fd8c0201ac2fe4e9180ce018c3014e8f8faa1f8438c4e8d96662be42b08ac89d170fac2284c578aa2315a5cbcb9715e93a2635b86c116093a1e1568a3a9d0b272c517805893e335842dd89f09d0709b41048e8183fa1c6a71ec5491365111634a869b088a1bda62bc54b15f127de02a80c293eb00bc016869a93e71c644f4876093cb04cc4f249f18b1216fc4f4805893df09d44f6c2a11ae127ae23d83cc93d31c64101872093cf041c156838693cb07fc0ac49e3828e2f4a4f0c54119a5277e34f8c568d1320b434449dd8d422ff200bc9c7002d276e4d789dc93b3269c4ed49d7933e27624eac9cf13ad26ce4db89d49317272c4c5498993a626224c3c9c3130d26164d589849307266c4c14981937e26024bfc9bb12fd25e64cb897892db268c4b649679366259a4c9c34f186101be4c9806e92cb264c4b2495d93222572015c023005524ce00c8932931b009c71e4037804600da01cc023007100d6039803480df2634037400f801e01ba006c00d00dd002e005806e802f27c400b49dd93ca005a4edc9e1002d27664ee801693af27d400b49d593d2005a4c5c9f3002d26264fb8016930f27bc00b498593c6005a4c1c9db002d26064f6801692ff27ac00b497993b2005a4b6c9df002d259e4f3801692cb275c00b495d93aa005a032c065002d018e0318016805f00bc00b402d805a005a015c02b002d24ce4c5801680cf019c00b404592660112001c9330005248e4998922920b24cc482490f9266243a46bc93311ad016e4b2805a91972594465495192ca254246fc97911bd23364bc88cc919325e4464494f92f2253a49dc9791275231e4bf88c6920725fc48148f392fe23ca46ac97f11a9213e4c3884e84f7261c13d494b930e25b2493c98712b924964c3894a9227261c4894901930e2402478c98711e123b64c188ec9223260c48849079306241a427c985109d23b64c0884e91d72624427465392ce194a13dc92504f5238e493827a80b723b402d48df91d6016a022c8e30089237646e8044919b237c0224003919a000a465c8cb000523264648002918f231c0014cc39096330a5e8c64317a10d2e3b6834a9bf71a8c6fd4c41904e31025f4c83117d12ffe4138bfe9b83209c6e04cad805e32b26ffc6411bfd315e4168c569983211c6604c7d8eca31f2619c36518651a2632486889c4b1a7c7124e11805e38426c1c6a51b05222644e8888995f22ac6574cd1853e33425e5c02f1795094e03b825284a301dc128425580ee0952084c0750211024600e8090849f01dc127414d803e05320a7c01f029d0f9601083e487c700841f143e780420f9a277c07909dd13ce03c84f289e301e42784035803600d271ec1ff1c7937f60408dfc9aab223c6aa4ca9805232a265bc6d9196d329e0148ca68a1b02042864425805e109220fc02f083d10860178420884700bc21143fd80520ff2283c0810a0d142e040850a8a1302042844097804a025a04cc025013109b603f826c84d701fc135427180fe09c2139c07f04e5044e03e8112822f01f408b4037805600da08cc07d023100e60158038822b01f408a4b99805e2e620c4c02d03110616016818487f300a41fc409b804a026a137c07f04dd05860138160831700b40c54187805a061a1ffc02907fd0fee01483fa880300a4200415f804e057a0adc02702b50576013815c82b3009c0ac4e3180fa38c26f4c49d1bd10cde01483369cff041c15183829cfb03b42eb8e7b80ae0cf273cc4790b2139de23c871e9ceb0d3c53c4e738ae218d2738c4790e3139be26c84cb0fed39b63f884cd0ff139ae23c87a10e3139a623c84da9ccf1c542cb4e6581b60eb2731c1cd0479398607882f69cbf03e417b4e5d8a0618ea72dc73d0e7e016272cc1d505e9395e10181e09b1710346c54e5583ee0a12729c0d7050d2386022896511c139462f48e4f8a2a14ea726c8090cbd392e3f884a70fed392607a83b09c8f04441d74e458c822b4a63fcc7f00b524f64b2893c9c87166c2c848db849e011446d891c927325fc49c4937930e24da720ce2f14f138fe3928ad69c7b04cc0af4e3b826a0bd271cc79f111538de3b1888a9c6b1c8c33a434b8ede1dc402d8c7f06952d962788b6500b537062ef8dc09c67077417a4e3181e2036c08a4e2f8576313a716c7390e762092715c515159d38a645985050fed1d6e17e82f501be))) (q (q (ReplayFast.packedGroup 6 0x3d5c56a8f8110c2164c2c8874916b602cc05b84790e2a11ec0b089db026e05fc0064f57829219046c187831ead3c5e321877f1e2d3c3e154881915a6052413a86bb0512021c7bf830706120bfc50889ad135e284c787887110da2b5c1a387631eb22b547c088610e461cec3308ad91f071914323877316853e0642d8b850e321c6c2c6847b03a602144fa4f7f8292378a7bec1490ccd3dee408881515b93de658f876d16213dde04e8f75939a28c43098617091e01144b185ae91cf08844734f739aca2b5a7b8c4d11bd13dbe3c686929edb2bcc3b68af69ed716a42d38b869ed30aa479ec2751e793d9e1448f65901214743314f638276051468d4f618a223cba7afc51316fd3d162d38f449ebb1af45ea4f5b868621c27acc1490c82360c6358f578cc62d0424a8b869eab1cd402289729e1f052432182a90cc23c3c6f14f538ece1f0a7a8ca2117113d3e3628ac0885710ac21486109e9b193c7a5c519101d3d2646089349e8f167c7a2c4e70c213d0e09c86749e8329447918b1c9e7f09341c04f3d860e3cee0a282849e7306640cb811d02dd3cde4a089349e6b09344f34f29962a13b45624c7198e23ca440c8add15da2bec5378f338a1e3cc62ce8f2f8a7e333a796c7630d25330e66182e29e573cac5688541157d3cae29f854715753ca640f8c709e4f138c5c44f25881a377a791c24d05420e02790c6cb0d253c7e1268d309dfb0fcc1e64edd85522fd4438834710da20242a4853b1bb60f042618edc98e317f41668c711dfa206c5834f1d86863c6e1808e7e9e33090c3e44edd91d23b7409d88c69dfb17f41668c711d863bd440a881b15da2bec5378b23139a294c59385150a92052477e4f178cc22d043958b869e1f21c4436877d0e561cb41848f0d868e2e22782c343186d3bf629d8edd10e1152e2a58afa9df3152c5314ef3828e0c0c12381c11df93b766ed834710da130c4608ef30b42167c46c83071db93bce2c182d31dbb0a9c6f14ed586822d0a5f1c34710da130c5f184149bb701e403a861698e331c419f8edd1bb63b5452c4eef8b063c142bf4eeb8d063ba60b4816716853b5654a8a910a7e3b2e7748a929bb73bbc7658ed51e123bac5948ddb109a291457581491df1376e76a8ddb15c2143c78b4ddb8a22176c6ed4eeb9dd621344258aed1de62b9a784caf10bb62b8a775ced504ea143c77585db1e122bb2775ceeb148d3bbe777884d10962b8c5228a6115da2b9c0a48ef315d63be61548e0f06023c32779cdd904761e9450b836d14f5285e50b800f001600344b34eef9de62ca47778b291df22b3c52f851504ea203c78788809df3143c6ed8f191df2298278cc50f1dd23c5e4d88a15148a2bac0a482a91dc1376e5318275101e376c4404ef39de63c562a2854b15a13bce7798eef95a62bc45328ae304ea143c4078eef0a753c4e1f28f11800624fa777c59d0c2226e41e084b50a4210a42468eee9de73bcc5678a5f15ba145413a8dd9101e3c3e320864315aa1e7c56b4ef38a1e3bcc5308aed04ea3c266ec8f09101d3c365548f0b86b629ea784c6410c862b943cf8ae69de7143c7798ef98b3a3ba451c899913fa14842c1857f07be0f841ec80ab1df214ea779ca4714c63bae4f78aab06b629f26edc6410c86376a76ecec31de63bd477588711db93bfe13a880e9de73b0c5518ec710e13bae7798ec31dea3bac4388aee9dd71514775887114e13bae4388efe98e33bac6384f0799861c22764cec901593c1629d8ef7101e02b413b8f03918e23e2780c3d908293bfe7748afc9dfb1cb40fd4eeb9dd63bee4088a6e9df312ec77b880f04f2231c773894d11ba1a94232872d13c53bde32086471dcd3bd6423884d15dd3bae7758ef390222b72778c811160d3bbe1f2893512822dfc32684149dd73bac7714eed9022294a775c5451dd2204457d4ee58c8e1914320852107be3b92774c59d19bd3b9e25d8ee5882a000c4a34ee390222bb2770c275101e0a246f186450c8e023c1838b7f11b23b7e2d38edb87c2148276bc8c7129931c64428c709dab38545314ecb95a2176c5674ddb95e61e7c57a4c7196523b0c6388adb15f229445828aeb14da2a7c4f78ab504ea052476d829f1ae931c676e8ec71d862ca44138c71152a2a445028a59152616742888dc11a72160c2bf88710c22023c76b4c719dba209c7638ec316523b2c638829f10e20d1c6ed827517ea3b7c5238a49148627e452285151da93b7e4368edf15a6284456785150a76203c2618ed38c8a3b4a76fc08d051205245788ae30b3a34e276ecec316522c945848afd13a228d452a8aa315be2bbc538814910561454426859d055209d4290880f07c20f6429182850b06191c064830716ed31c65948c7115b62be45288b0515d62a7c53689ef156a3b6e2ce8149054e184c07f83ad1db30bfc6f14c719d8e209c6388a9515222814549859d0a22370429185830afe21c43088613019e3b5e05684b3044e3b2647b8b4098e331c47648a471492290c51c8a4504ea14544ca89f9104e21c41a38ed58b3a203c2bf86450c8e18442598b429d930aa46ed4c719d92209c438886d068e376c13a8bf518e2291c5248a4313f2291428a853b0b3a15fc40784c30a420ee4769c6471685376e52f8a6314c216742888dda98e3209c438834710da09d46388ad3143a2bc457185150a76) (ReplayFast.packedGroup 6 0x3af62888ccf8b3a15546674653908e21c41a1834710da0a9c3298add135a284456d8acf154e158c4548f6915b21dcc6859013170e3aec2cf86108ca73ccc75e8aeb0b52169c3294a158bbe28545228acf1f6e2baa7f5c84718e215d47f585e310e221b41a383432032294c4fc899514a2290c51f88a9149e1dcc5a088f71ed60aac18382751bc63fbc0f682e8a033211c4388343068e21b4153901915ba26b45088adb154e3da44548ad90d821dcc6858b41170e125c24988191efa2b4a80cc2a7108e21c41a1834710da16a42d38653164627245168ab511522c743b98b411e7a3daa329c08d0aae0a9c4238871068e21b413a8f6917ea0a246ed8149027640644708c6b0efa3d8c3294e538612394a80fc86b20261f0c24b8b86a0372d0448981c89f6f179480c83471f6d3fae423827518e2178c438834706863fac52989f9132a29445218a3f0556155404688a9149e3dec1438611060e3aea7f5c84710e20d0c1a382a71d7a2b744d68a1115b62a9c2b18f6911522b646858fea9d7b0a9c423887106860d1c80d8b23156a22a479e85571d79407609d8288a037155c80d88471da24062685c2750612342a7dbc08d054e211c13a8fb70511406e03c80750c31406604682a704ea3da45fa828902760f5280bc1bb0e3540561548f7a9e331dd478c5013868e2d02808cc3f098610da807c0af05cd403624d8506a01727fc005800f001a260a804c81315a5401e56a876d15b140162f08b40a00719043528662a00323344b04fff801a25e27fec00d13153fee13387f89ff31ddc58744e389c6185a7fbcde31e7a3fd609d8b769fe704a40b74ff191f602ba7f7cf7b015d30ae2f68c2a9faf17b46354fad8a7e337a768c5e51f5931c66388ed114e229bc7eb8fed9036297a7ebca6f1fae20445364feb9d7618427f4c8d907b22dfa7f3c64314d13f96535876d14cd3f8e534876714d53f8604580a69faf211c5318a391fae30da7efc40308653f762aa8b411ed63ebc46185209faf1554537884713fa26641a3834314b620645328fdd1fae04f40a383d49fbb27fc4cd85e5187e21b430887630ee61df42cd8a6b14d21cec38c8473180621821eac55511822d047b583d51f5e148a1eac08b11b20f5445f4fdb924a2d027ebca6f1032299435d83470aaa211c4fe89990bc621b42878fd71fb3130c29d4fd796823f567e9880f0cc609e44614fd38c8e3e5e32288be9da33b4457d8f9710362b427cbcf97148d3f463bb8af49f9f23dc0574fcd892614927cbc81110322bc40a4827515f20aa46ba4f0f95ee1d9c57a4ed198e23c3c7cb8a531da22c9a7e5cf1d156d3f267b58f2f1f5f144c45f4ed19da22c8c5f9cbf302923b864098b0697e702341538bf29da302341538557108e273451882750aea0b347708f7b1e7a0a1c1448b0705fe0c0409d8fb7156e3ebc19f83470ec621ac7de8ed118d61df43b980ff16222c6458f83af04ce098439c86c90e361a547e3c13503bd3eee46388f9015d3e5e787827518e23e5c4238a55054e023414481491f753e5e7cb8a551f8e20445924fc7855228d44e88ee11f7720645844f9790223e5c7dd82ab14a13eee1538f969f530f7c2924f9790223ea47dd8f969f8b01cc03b81989f773eec7e1c2751ae93f061ef86bd0a4220245ea4fbf843608940c94fbb84ea15d400f8149027605147cc85551ef63eec7d78fb710d60d1c0468fbd187e31ac3be86110b4e3d8c4708653901e14941de86529f7b15547d54fb78aaa21c42f2886f1ef604ec00f82751f6e051409d8149003e09d42d38f6b1ec623845a0880f0efe1e0c1108653077a0b8c14185249f77206450e4fb79f6e144c7dcc521077a203a7dbc8c9118e23ec47480af1f713e6640c8b049f2f09d45288d750aaa2064524899513f209d42ba8f9702863ebc7cc85d90bca21ac7db859b1ed6164c5a080a91f7308841754fb782863dec13a8fb70506239a7dbc5230a4e3d7c1f088d89f6b21842c98fb185fe02a41724f9993f226542aa8f97103229240a18faf1ef609d4438833f068e3b4407f808d050e0bfc1d78fb110c23ecc3b9877d1f313ece4608b4111b23dac1f085269f63265c4ca89fb13f2166c5c2861104ce3aec5274faf8aaa3dec436886f0bca0d1c7d5c8c111d22d0446c8f6b07aa231a7d4cfa90bc63eaa770c55504ea052435d8f671dc10f5628983d50a413eae13a887106863eaa7d6cc3f0c213eae0468289029220645564fa984ea15d44fc8a3f06860c0443788710bca3dec473c2e511ce0b8a7d3c3df0ccd3e963b68aae922f02bc48b81c89f472c0c3b38b009f432ac43b38ab29f3f0f7c2934f9d8f8a1f0c1218eba9f37074c38d4f99949a1cec5274f9782963e5640c8a489ef709d41848f77811e0a1a787cf0f108e3e145934f0f98e215d47bd8f0f14a62c9c2f18b2305522b7440f8b07029209d41448f7f060e0c242a48f769f2703d41d74f91801e002c0164f8f8066065a388c70909161c427c6c0af05d13e2e4898b409f1300cc21c4f0f9e1e3e1640d8ade9e1f09d440d8a43135a284456d82a910322b4c0a486bb1efe0bfc1808309060e0a240438f0f0bb217947ac886f067e0d1c53c8b4111822e1c48d8f871f0a2b627c3c72f09d61f0a7c2c7b904a6064c7c0c16305393d66521881915a6052450889ad135e284c3b18f1715ae)) (q (ReplayFast.packedGroup 6 0x2b4c56781491efe0a2417f8309010e3d62849c2a904ea2b0440d81491aea2aea7a0cf4110322c1440d8adb0a1e28b44e4884704ea21c443683470ee62d047e9880ea11f0f6c2194f419032206c37b884710da1dcc3b6876310e21b04847850f0a8614ec2018f41203d423e423886d0ee621c47e6c6c11e822b4a65ed09300fa02046b0863e91432c7458f8fcd108e21b43b18ac7163a153450a853b080610348448b0c878304a413a88a50782423c4508b231277206c7cc8cbd15b5228642388a5114224ec452509380fa020431e493b855209d461786c10bb2109c42386070bda17a4849850f101e24ec0a490790c8a191c7e290849277211c15482750a1e203c7bd85430bd2143c0468cdf0a4a0ef424983e50b5a24ec4b0509385523da413a8c2f0d82211c40c881b14222b3c56985b702923dfc14482ff0612021c4308f590e4621bc7be87c321231234786508f963a3f3458f50758332065410b82529f9b0aa451489c5108e09d42f48a1515d216dc40d881915b22c0c35d8f7f05fe218440787230c8a191c7be83e121090f0642383c11f9a28c4591887110da0d1c3b1876d0ee62d0483a8b10a11b13bc845c04512b1421e2c3857f0156168c5bb50859e7a42067bd8b76a0f30f843978f7ca04f0bfc1d64fcd9f9a409a83bc643207f1c9432f5027854e09d440d8adb204720640468dc516093f3642386c110e221b43b9881b1e820a9c6858275185e3cf42a888191b993d061538d0b04ea30bc79e81491f8a41e48094dcd95a628740468cdf0a1e3f3478643c1908e2c7458f8871084e28a442382750aa221b450a853b101e0f048114a158a1e088640d8ad88253229450a9077025208848418dcd156a0d0c7a04dcd84ea1b0479e8c2f1a16409c8408a091b9a2a92813c6c1108e0d0c5048aa50066159481f90268443420c4238275163a27145148ab306860c0479e8d05050e0b941718c3910de04ec064822100b6237c5a088bf123223ec0e48f4d015d04a68419085210e04a455a50898d26206437b508786864202094c8471eb626945048129154942164238f5b156541de4558b23163e14de56590770a6d41f623c84730a1141de15486c1139a28c46e6c5651b9940fe61f84c1086d373668580331e7a211c2f6902710de1dd45a0903f09d23732813c86b1e1a13a43e184951f1114de5658b1f164627345188847025321c443683470ee62d0436082a904ea00cc2b2903f09d210dc81385370276203c0948194942b229483b8a1520fa22da841c2a905422ad2840c3011e7d41f615382751032206c83e904f011a0c041448149155941f655389ef15a5285642388ab16462c7c450ca15187221bc3ba82a91a161b044e68a310c0e15442f488cf1682258c81f88a1160e41f42498d090b5541fe0468524942b3da436082a9139a28c468585ed2026285478688a1160e41f62a88cdf20f7207c56e5077908e41dc4384f41956a0c047a050778686211c4369077156e2ad47678ab3134a28243608773202620645568f691efe0c2483cc8a11e1941de423886d0ec622ac5188b23163e1db43b98b11202641d636089cd146240fc4508b070d9a1a54349816308060aa413a85510a762024813813b025e0b4414248a182921cbc45050738d02202429d507184921f2a782c21b044a065a638c0a3032d229682c8a7114c631c45378f05114a178c7f9d04914b536ee1568dba9e0b41645368a39056641645368a6314de206c52f8a71108e31c47f98f0514b53fce53788a91fe629aa837c7310f893fce2f18ff2a0db19340b386829fe728e43608555108e27f44cc887110da0d1c3b68773168223a4485881914ca3fcc1ea8f6b027a191c30887bb0cc13fce1248731028e064c7f98660a0d70f2424e83faa0d324dc5c381471c4d419e1208b40a0b3194c593881120b141862068432a0b3194c52a8275164a0aa482c8adf20c22c24832c1491ae9418e0548598a0c3194c82e505f89d612543e1505d90322c9a82dc64f118d4166329881b164d415e202904ca0ab041406b8612a0a724e41f14fcb89263df2450cfd30cc1194e7e5865318e2228457d4e1384ea413a450ca47059a22944508aab06020a8470950518a1e2f92827c2a71749413628b853aa09701e475d50498686411e4238870a06b14544074fcb8ca631c440890351f954116287853aa06b178c4238871067e2a2481a8296a0870f0420a50418e32215c2c8503f854e342c79e8b869e470c04791503d9e8e2e2281dc847186d40e674a8596a06f133c23f502fa05e164281ac2bd114a2a22819c4eb0c2140962d090249dbb2c5c3218b0496bb151c2768d7301a6185a329c6531dba2d72818c4e90e4e1f0a812c0ab0b053b763298edd1eeb206c5914edda04a294c2f186531eea3b745764f7594a60aa42b18d0b0a363da42ba8f7504ea207c5838149013a0a225c5c77d171540be07c8596a05b185c2478612a0231b140199010a057060c34d5029851204ec813c8bf0a2e203c1e0853aa04b206c3294edd908e09d428a8edd101d408e33c8be2a0432064571501f8d262bfa80cc0dd1fdf020c04b4feb903e2c1a7dbcaa511522b1a729c2751ca52e2e0a486bb1e2d194e3298afb15f2291c1548ad104ea023414481491715239e13a88e6942b404c80f848f170d194e6388feb142a194c5228a511486) (q (ReplayFast.packedGroup 6 0x432e2688596a19303dc1b750c78232044c31180f311092d463b28b50a18b052c6b250c38e8a1d0c02c50c180aa014c3af50bf8dce116285ec41108262d0a198c32f0662016285dc0b90b2d42e6287854520fd42de2828456a16b0f1c21250b385ee080417e50b181e218da857c21d024a071a856c24d0d821f22834c4ef20d2255a855c6612153202c14250a781ea044a852c36505e9428e24383e2a1232d2c4268a94a0472d2c54a49b39436003400589b2a02b164c2cc80ed093e01627e2c64704ee203a7b9c2b9052932be5c38b8189822d02244c64917010b4e153884704ea141424482d3011a37144598cbd160e26ec438886f0bb21d8c31a8caf1c1a30f433d42d38a0a22cc65e88471f8a2b7456d89af15a61aec0a48f7310e221bc2ec87630c6a0b4c3fa4fc59166211c28288710bb218d42f484988913141445986df091211641e7881916462b74046855d0a4e21c42cd85d90c6931ee2f58c6a97e70aa47bf493b8f1a1a52168c12904ea2294141881105a20bfc4098b07054e35c2168c811115a2a241a18ab7102a2b7415e833f075a03fc04682d10a7a15ac7e242d1811a0af442086e71596156c651428382521ee413a88a505060b4417f893b16460aa45f98ba515b92fce7b482a91a1631ea49dc2ff04ea24ec40d8bf292770bfc13a82a9050e023449d4fd580f201cc21c8a0c92770bfc1548f7f1032206c56943e78bd621b2168c53d06860d1c3dc884704ea24ec51889cd156e2c8c45982a91ed2342c63d8add011a2e941f3828905a22c1c09c813b2146429c7ea85ed21493f5639187391faa2c6263dc9cd146214f41a183470ace2b2c362803318f6103420488e900b6242c49082531e7131ee4238437086a30fc848493b84ea24ec453853d06860d1c3dc884704ea0aa47b48c2f18f640541f38819143a02345d2828905a204ec851859b214e2184391873b16023f563be886d097a1c3263dc8a706860cfc40d8819142626bc5538ad302921aec7b988610c5a31ea7b9c7230e763dca63dc3af05a7099c7064283825209d4452828305a62c8c153902285a709d415482d305fe2e924e7c5030c7d0b4e1548275174a0aa428d8343068e0cfc3dc884704ea0c2418383e718f628c44e789cd14662adc58388b30aba023414481390276428c2cd82d3214e3f54852c86d18d61d8c8528b10a14f3c3480984931f5e1492852c6c90d261fbc33a85050a060f1c1fc50a38aba337a7eac5d90c6a18e428280ff1f8b328c56542d391660b4c3a64c7b908e1ee41a38343060e0f9c19f8819155a26ec63d859b0b6e2b8c2888d6e98f7229c65e8861187a0b4e08882d287cf0aa413a81490d7630bc1448f651faa203c484891d0c8e19041f34bed8a22160a141c2831646206c56d4283868604a445282a9050617645f68add142626bc5538caf187a31ec7bf902898f72b7445389ad14220bfc184830710322b4c0a486bb10c216dc8528ace97db0aa45f685d905520d0c13a8309060e31ec39981490d760a247e2808710362adc45990a3093242962f590131e1a3f4c33084950cc5428e31a853309ba14141e78acb214315947c450118bd22bb2141c28314623fae40d8a1085070aa409488a505063dfc8088feaa0532064569501185522fb67bf87328cf7099c3fa44898a0a2fb2141cc7b05050b4e1d787e70c7d0a0e423886d05a60c1c1848283108e154428a853b0b0e160c26184891e190f9e0b7825303250a0e423886d05a20c1c18482ff05520d0c1a3833f0f7209d42a883e72026233c02d897d1242094c81482830cf61e145c587331fd72b4c4b7c81915b91cce40d8fea8cf71abc0c9867b1dd216ae28b880e87cf154443687b90efa12e425f84c3202214ec404851707ce2b745678ad7114e31e21f3c2a90c0e16ac1f38289010e1264299881b103e0f3c58386bb0cc512662e385b315d90f9e09d8149118e2dfc4b788dd126a1ccc1f384988b5716ac4ad8b7f027604bc0b1909f9036427614e8a88a1370b8c84cc11f03da0722827c6b31491048e091814ea01320548044eed89d21f0a5f9d04f15b504a60948bf31dd942261228380a0fb0a8c5d2501b8a1e290a5f9c12910222fca7e1c43b078e0fea5f9c81517e62b727ccc1491f853e5635b8dcc9e830f2c267841e9da7143c4074dcd8292369a5f1c86d1af61db4585453790222c7a1e0c30104ea341417181430296406a094c129149e294c1e08537108e29445278a410a9a21b43b1876d1496206c844905114850f060948a53149e294429b83c0914325542774537932a27e4529884704ea17b440c881b1492290c287880f1f9a3b4a1e0c42713f209d440d8a430a1e150c7ca8847101e1904322853b17c621c2094c3c1025222944508dcd0a6e2c8a6e6c8a51e82373456486c30bb217a457585b71f32206c73984dd20fa2c5c3b390978e4a1f0a83ed07d0b21424e3918f7c9fbf01e403b87c89f9b211c1a387578eea21ba3aac7550ead373640c86f705521b0440c8f592126206c6e64f599f8a052450e4dcd8a9a17642f485ed05523da436088471eb221bc7e690971ef617b413a8c2f1b993f364238fcd10dd3d662a682a91ed209d461786c10ec61db43ba8f591ef63f7c84bc1491efe0f7c7e082ff1efa42562cd872310c13f7e57f8b41170e13a41ed8fdf0d253d667b482a904ea) (ReplayFast.packedGroup 6 0x276a4d5d1af135e465c4dd89ab07be002400380050a1e1494046919e936f077c38d49a784724552319c3ad07521fac45a426f829237144058bd4837310346ff405189ba08fc3f9404f87a61914331404d803209dc5bf4029989e25b2012c009000e001401289ab138e467a012c9a70012001c00291b7131609bc0dc90df12f2267c01289d30052100c4e189bf052e106c02640298012001c0028017049a465c4dd86b30052008c028845308aa13743e590ad0e461c943b18987009e013428586331105013e4cf804f000e01b426584c711161c741b281de804b269c0048007000a46dc4c5826f0372005c86f8979004a00a4011845309ba42b43b1876d0d2626fa012c009000e00140dc8017232e26ec4cf840313be26fc20d82971f8200924cbc4dd08a506e64db899f052e00964d189a7000e0014004802513060c0413791b71316465c4dd91a10046009c19f8bf3132e06e4876c23f070101368c7899e804b013c0268025004e0a4440e83389f83267c1b1836100dd271e1378009000e00148db898b235e26bc4d391a1232e26ec4cf8023004e3f024dbc9b7000e00140048027004a0a444c1826f236e262c8cb89bb235e26bc4d391a1133e008c4e389ab1f831ae47e08997036a05ec4c0840d1385271e8d78009000e00148db898b04de267c4e38403138626fc14b82990306106c1b1806e938f00a4011845308aa14142b749c3a32e26ec4cf8c8b1bfd26de17f899f138e26dc4e98365052d26de0038005001220744c1826f236e262c8cb89bb235e26bc4d391a1133e26440118019004e209c4db88a713861cec87689ab0d723f044cb81b502f626fc0b186410d061e046ff8bd50f06101c0a18b42a1db00a401180090a0a114c3f784d70f1a10924e1c007000a002440e8983136e465c4dd91af135e46dc4c5826f133e00a401180271386190c876872319b643ac4c289970a0a06d40bd845302c626042018dfea1db001c0028009103a260c4db88a7234209bc4d3899f052e0cfc1b18361070201bc11f8e6c936f26dc4d3899f052e39fe19f8e7e938f0024003800513a909be0048007000a467c8d08009000e001434e9197137646bc4d789a704de271c87689970dd61b544d5898107be190432f8bd503ee050c046899100321494293880d1ebe125c7bb88d8a1db1a748cb89bb132200240038019000a05247e089850da6260480183e107b243b413b88c7011a0a2c185830d11b943b68cb90ec9f83465c4dd8149132200641ef8bd51f823df440586470c8a125c7bb8f3b16ed09be8d08009000e001434e91971376269c1378979029209340c98163234909be8d091af135e46240048005000e1ee48d18981232e26ec4d3899f009e008c013826f035e058c71289d306ca268c13a83011749468e4cf804f0046009c8d151b78012001c00291a8a36b203483f51b3848a412a8d8c8450bd221c28d7c009000a001c40d89d4a35b223c44251ab98b6267a8d0c007000a00248d089cb235320444ea51a78f221c628d2c299133d468e0bd8e2304de06ba8d0c009000e0014155919f933620744ea519d8b22466e26c8718a3331e942fc888aa32f00240038005232b20644ea426f845a09ba8c9c88b0faa22128c8c3651115463e1b5836d00dd4636089863ca31708dc0c35189852e267a8c3c1830539461628b8b42a30710447745181830e0a728bec89d22f945fe7c08682a2fb0d6c441517b921205b28bcc08d135d45ce1119172a2ef264400c8b76a2eb049c08e828496e72dcc0b65173842e0e028b8c4b509e545be30c84b709e145b61ef8cdb101214928b5c7c1070d33ae07f8ceaa2d3093427687c89e770c2c79d516786ce0bd28b2c30b050a458e0f78380a2c30c340828382a2bf1e3c45e515d83b60bf28adc8dd22b3240c0a7515789821a028aac2310e35454e11d83729743076c5d04ff583c20bea0a2c1451fe93dde1868f76a2a3226c440514f8bda102429d514d8ece36d28a5c3d9118d452645f8b809f3f156c7cf5147830a1a528a2c1850d35450e3be88c0a283133c34d513f85ea08c40f05119935e02342ae804d00a244642e9513d8bbe21144388583067e02a417b513b811a15744c880191ade149406c849322730c3c89bc8cd125544d632d880e992322a46485133892e199a898c3df217144be1dc8462a25b251420a4393872618e2893c0bf224e1662895c5fb0b2144a605f8592a24f1c5c17e51258bee2212891c35522430c6417a511f86260bd288ec22f04d9446e1558ba4a233002400380050b3616dc4b391178a22148a88ac7730bda21d2889c38501a20e02888c8911101443e246848f1a954436885838301a6033c69c510b81b2035469c51098f920df430c510782863eba882c5ed1851440e12e823ca20317c444250ff8bb635ca87ec17706ae0a6a87dc14b06160a1287cc1db0e3536a64238da8a1ef196c29250f58a3e0a22877c6bb21dd43ce40786570a4143c6144865d0a4d43be0a48d64a1db41944dd50e58046009c87250eb8d76052433050e981f603e417c50e78bea2e3a872c2690371438e7af88ff02994386322864716fd437e0278023004e06d40dc822b04dd43764c08dc712f1436e126819296a310343248b50a1b3211c4d150d78e761c6286ac6d7083d434e1aa8899110943460a58143219f023c866c3e11fd1))))) (q (q (q (ReplayFast.packedGroup 6 0x28ac51387391dd236843f94dbf9bc2480a6cdc6771b7e1b7c1fb8a2b1b361db483951fb8a8615245098a1b23f6207c50f52078cee020403d80610d3a1ab48ff8a0e9ad3178c50d805d00be01842f48a1700fa17640408d690c6d480e50f91fb1436178c50f91fb1436152490151fba3f632f2901c863105601740308a1b0c0636f4901520589e2185a901c05f00ba0184509850f0a76366c1e783370a4216742c88a16a403198c4058288a3f71a84413883323f628ca8ffc457216a11628fec42507961c628fdd1fd14161904040807b114e28ac71289df080610346cd8a0f079e115c331811d23f547f64558a32a3f719dc32a808100fa01c405088a70c6e28ac37885d90eda38944ef818d10ea104c1a291f980b624340b651f78e860fc438c84d70799066e1a7819b01ba2d520cdc82100a60d3c15a8291052a0bd417b813501b6056c0cd83a8a3eb09a43f851bf8d9e46fa8f9c32d16b547c618f82f4a3df1c9438351ed900a47ae2ac8d50a3170a648c58296a3d320b46da51e783ba1c7a8f2c31b063a01628f1c8cf12f9478641585e310da14ec261841497371c4c1068b9b0eb5477e1b387a7111547760ed82f504761c6a3abc2190ead476e01b8452998f1c9466351d9895a03b402c45198a32231a8ebc279101d475642285df0aaa370429083e107be21c47688611044e2d92764c5870afe033476451d38a0a159c31a51d18daa473e0bc8694a39b0d7c44251cb912647263d591c786ba220a783c8491e0d4716501800d0016003c4eb51c3915209a43fc51c190de30e410d8b40a37f1b543b0516d8ab245b28dec505116618fa8ddc021003e199a8dcc419005d46de32c90a8a197432c2c951af8a7e46924a7c465129e23ea8d5c4eb0b4e44628d2c1050b52184a8d1c76514d1430e426880e99a32244668504d9e36358a80ac24b17113f261db904c9f23176c50b4005800a4052198c00506611d5600287549d7f00148614eb1800a3e42757c0051d613a160028ebe80cb00140324e5b800a3aba4f8c00513e1018e002806280cf0014033402d800a00b2017c005005d27d600289f48ba300142e8474d800a1d32706c0051c191d6e002875a9ac3001472d4cab800a32aa61ec0051879300e0028c02970b00145c24059800a01625c9c00517252d6e0028b5a973b00145ce4d4d811a041c01189a3014e3f24469803499a3020403e8d4c808f146c0258049008e3a148d1806100ba017c50b85151ac2176429e882b010201ec2b8808d0a76334422983cf0a49334604684270a2a3344038898f0d3a35bc2d185a50a4a0edc8d282ff10c220643918a1f13962e344fd8bd30db6288a8d2c071131e0a1c1458277171a3c4a8d1c06100ba017c50b85150bb214f44158be4a34303b407082f8a1a3434469c519f89560fea8cbc8450bd221b28c7c6db0d314626415880ea2f3127423e4e91800a3a428bbc0df018545563b1869aa2a3079c10841ff83fe077a89ac0052269452625b8b40a27709346dd51358ec61db44fa8980a233178c3084b8d87c20f645c650f984464522872c1130c75437e3c68696a1b32fa42088fc188ce0f1260dc64113ce274c5ba8c1a98ff1414369845293a72f4c4f189d298373ba45a0819303e62e1a5bac1691f7e1a0a4f3c14713a704f45bb49cb8a1e14940a4802307b20a24145880b2216198446381f911b9271e15d834f1c45270e002802d04ea275c683896c93770aac04680230a1e14941ec83e1174a0a248858b748047050c13b828880330d6c6584009811a00a2003c6e91081001600285450031001600280070012008a4d7c7a321f126ae3cf8882934f223c441499b80663e248b8843480330024003800513aa006440e899a933f22444414991848e279a137c5e91af5013636a8c4c8033002400380050032008e8d789da8033465c4dd80232342267c0048007000a023400c89d9057a0aec4c589790d760524144828b1016203413a866103f244ea00cc08d232e26ec8d089a3003100a635e826e803302348cb89bb234201340a491971376264400c828905162034186852507c200a2026d1a1011a465c4dd804d05123ddc0a18c1b07c20f648bb404d811a465c4dd89910032203429283e107be0f6402688d111b200d408080a693470c2c0a5828a85a714542ed853a850731fc1a641b58be24542037c247028e064a014c3d9009a2362013c4950e6900964d38186804726ac01291a1232e26ec0118009000e00144ea881d130646ac4e980291022262c41389af134609d40138979025222940a4828305a60a242b39178804f465c4dd899f004600240038005004e06d4872817b02c601bc00b49af804a313c4cf406f9c4a2602014c0252356274c0038005001220744c189ab133e01bc4e586e70dae1bb44c0882d025200a2037c0252356274c0038005001220744d5899f104e01bc8c4833f069e268c45288470dd61b6c00b8bff130101be01288ab2342465c4dd8007000a002440e8983133e01bc1ac810f052a0eb41d882ff063206944d18f7f12f101be4138009000a001c8cb89bb004a20744c189ab2342267c0378567135e143c0468c4f0a4a268c13a8847226a0a22037c827004a26ac4cf89c3052e22ac0038005001220744c1899f06ae01bc27c86350b8e16dc88c49c3933e17648c4833f069e436443849bf9036) (ReplayFast.packedGroup 6 0x178c2a4816518e228ac3b9877519ce041c1588d570ade185c28d84eb0f7e1eec1c3838501b2334475d893703ea389a673c0471bb931c65178165008e25943b1837710c631c4369857298e3339c30d4c678d3a1aec6384965905e280c0238a1b10c61954038805f00ba263c0308c67067e0d0c1a28a071b9628bc2f185490c0621b46e08a33100a210c50b80a10a76289c2c98591018211ec4b2811b1ba642f4511521b8c821a0a90cc18102c204da90bc2fd242b04d414e4c67808e319c50d52138e622362908c7671c41339e023808100fe1fdc3f9873b1171337666e8ce6a02b14542f48f249fb304ec45f4f8387b614826bec245202935b6040807f0f2a35f2023c0471465340e09a82fc99bf13147ec4cd180e20d145a04c858d4e45fa4ddc033055a3212471c4b7098a1f0a023c0471147206c50943c182722f4a023c0471156282c4518a2f00c2017c02e88a71122238c51b85e9142e20646688d6d104e01f468180810bb218dc50f8a2b078236a4503831f20160a9417f851b0ae2109c4dd4cd190a2011a65ed0f71ae92e9623d85909377143c29e8071131e023466f85250516008c1ec8b8d029222fc06988d3006a029a023c047146e20445178cd10e46020403e8d030c76176465e853d00e2017c02e898f00c2206c40c881d0c36284c50f900b0e7628ac3598ba51f06198413f89ba9f07209c038898f100621b43ba8f82808f20440234b3b8d9e2cea6c2cd850701483e126838699a33344679c811145d33466798833008f020403e8d030c7632f402f805d00c2334440d881d1426011c8054cf3903228dc4138d0310c20bfc040807d0c76176465e807f00be01740308a1f19e6206c40e861b1426402c5d287f50ec61e3443688751446200c19f868302c633925d2ccbd0a7a020403e8d030c7617644138a1f0a1e14ec201807b00e2263c515920f079e0f7c1f08a0f08a62f5c0468ba51396201c4fd886d0db61db4511520f8a7a482a7f4c69b0d26069c37b4d6d9a06017c02e80611ada285c7f485d910c2229c4714fe99a0628dc040807d0c76229c2f488e29adb340c51b8827143e01c402f805d131e01840b288611036188445388ab11c6207430d8a131456282c1e085930b22402c359847b054a36a450380c112ca046c0ee871b05ea1ed419f837303022e8c09b8803100e04e48b28f770cc2198c3978fe8878301f468180810bb218dc50f861b0df222ac505807100be01740308763098a219443587751ada1c6c23d881d0b26402c1e08a070182483a471ca3711c6206450f4d038b6e340a638cc4d13f5238e5018a2b0d6605944558a0b18e220cc471881b0ae1238e5058343068a0cfc413853d106601c44c784270ace284c287853b0806484443687630eda1dcc5118b41119e016c34d817b1fa6251c14b82cb101e105413e800111c5484619f88271006219c3598833053a0a5c0b18683144605ec40e82ca98e314f44138a2b10e221d440287630eda14ec51184030d36058c0bd89fb055e09346388384a41f07744b2520d8d722f528b5d16b0c2d482e15591b5a36a2e92904c59d142d481e0f98380a1170a740d382969f23030417d41cb80e2263c46e88d9118e244413b81cb025d377621385729b7f033c6d0d08b09e1366e4ab84f09b1f15347924d698bb216447c84cc78d6a331a69dc0c10b2d33d62068c5499b31d8c67a4beb84ea363c50144059c7606120b2c55110562fac50781651b36415a0b2c4050d3a35a45118dbf0d9e27ec15986c914562fac507882b00be01740308d3b1b3636840b2900b011a33626d0d2071b3710146b48a231b7e1b245158beb141e366c2cd8da11426337c41089fe9a7710146b48a231b7e1b245158beb141e34ec202869d1ad2288c6df86cf13f60acc3648a2b17d6283c415805f00ba263c030920702ca402c0cbd01d118d05964858a03131e00cc46381651e7209345058c0f067e0d3c6ee887082cb090c0b28196a03b09dc80e52079ad2288c2028dbf0d9e27ec159882b17d6283c6b48a23080a36fc3648a2b24061b3c4fd869d00e200cc4748775048621d411181969a77366c2cd8da11a75480e8a78773100a21b28fdc0870a6536fe50f8beb141e3bac1ef8d091b7d378640e8a32880b2fac507882b1ad2288c6738dc5143e378435c8d9b080a3bae6de8a12880b01c44c7850f07be14ec29085250806101406b809f140610e4247869902c605ec4fd89e70329371640c8a329b43166c68185b31436178c6c44c2d855237125f5c82b1ad22fac6d08a231bc2366c50f808100f6280c6168eeb08a130b6201868f0a762014616829c9dd71b4c51586db13f61a741e791fb10da200c77551fb80e2263c3ba877316823f4c775c663029236fe6b18a329b4335a45f58de11b36287c511882b010201fc03d8071131e115c22c8403079e14ec40288090a2e21b44388763067e089c501829d02f627ec35d865f0cc61c8c09e87f3117e28ac3b98b409b37020403e85d90bc618dc50d4beb9ad2288c040807b0d9a2fac22b84591426100c1e7850f1056020403e853b0bb2178c50d86370b3614826b4c82b010201ec038898f240e35a48fd8dbf1b42283c6cd8a130a1e14ec20184110826115c37286df13f628ac3b6886d10063baa6d0c08100fe01c44c7840d1e4a41cc40485170ec61db43bb87810d0a)) (q (ReplayFast.packedGroup 6 0x10443404a23867e303a50fc35b0529286e4a58b409427028c30b4047808e371450f4a0f89da1aa4503c7650f85280e343864b1dd127fe41385e5185127ee00980c2931f179463548e588661824792461b83ea07c40c940a18266056a040d137062101ee043829080e3077438d406182e60a52023c0471465017e2c782f680bb0e0c1c3821904a1012e3c7889d00930d5444140479036195451980a1142601c45158049146e28cc447804b144619044088a2f17ae1a846aa808100f6011c507805d0cbe186c1e784590dd627ec6c18d6280bb012451b8d55144e223c02f805d00c21c8c66688610dd6207417f89fb19fa402a023c0471436284c2ab80711456012451b8a33111e012c5118641102228bc5eb805f00ba018466d83df0e46218440e82ff236a402a121c76f039723943e54071946633cc0248a371996206c038407f9e220f8a038c05f00ba018450980710ec6207480581cb0e4601fa0e5c04b14461a7c41480471436486c3e187c509ca085c0e5407f808e286c0258a230ac61a7c41487632436058c0248a370caa028403f82ff10c221ec672407f811a482c32e828a80e3358c50980471436012c51185630c8201c44c7808d004601fc5078cdb07be3e7c39787311a3d01fe023804b144601fc419869f0c82020403d82430cbe0f3c5a34243808e20cc32a808100f61c8c3928a270e320cdc5a3407f9426011c50d804b1446158c4148655014201fa0e5c04b1446011c50d808d004601c44c78bd302960f5203fc50f0806011c50d805f00ba0184212853b079635a2025ca03141e36f403f89ff039628bc12186d3140e2fac517804b17b12fae5018a0f04861a3c6494bd9808e020403d8b478ade1142505ce4d0a41012e515865500960f3c19b8d15144e20744f94a078d1a1a2c6974243839628bc6de8a03141e012451b8655010201ec50387950f3e28ac513861b17d634520e5cd5900ff01fc6e58a2e80ff012451b807f0f3e1be46de8a13011a011c50d85571406283c65b865510660aac503869d0db61b4c4fd8a2b029241e4900828b1aea064c1ec81f11016203413a82430a4616a40e54a07808e020403d804b0d2610642b783ff08b101fe6de8a03141e012451b8655010201ec5138643140e28bc03f89fb0db62f6451586b30e4a197c30d8bea940f1954040807b00961b5c30d8ddd08b101fe5018a0f0d7605243218049146e020403f8dcd0cc228ac39187950da61fca501c047143635b451584ed1b2e012451b8a331406282c4498a0719b21f0a503c049146e224c3928a2719d226aa501c049146e28cc0238a1b1ada28ac276856100be017403081070c32185c2ec8a030e461c94513879f0e36222c19f904d140e206c5a392091425280e5018047143635b451584ed020e15846cb86170bb2012451b8a330f861d8c445833f06ca41345034d6d9ada012451b888f146535b603f8081009228dc3ca87f70daa27ec3fa87231ada28bc6cb8d990cc2336c6ca8a129b33012451b8643144e35545194d95829236526cbc049146e1ae435a8a2f145635b644a8d6c996f32dc5014d818c8e04743304cdda3c61e2a65bc047143633745078049146e36045178d99196e282c4fd86bd1b2e1d8c3ca91691455365e66e8a0f1b0228bc65b89fb00661af40238a1b0ac2058c34d869508061b4451584ed086d36060248a371b02282c1ad8f809b0336040c6883302c60ddc14c8de1059536064fd8163009228dc6c0801914153606030805f00ba27ec6c0900b009228dc0b1829d008e286c19f83651e36281a6c0c163180133760b18c939406324c5178cdd008e286c0248a3700fa28ac14e833f06ca0d6c5038a0b1e36041c1c289ff049a30044fd4d2f809228dc03e8a2b010201ec34d879f144e186c6c08d149927012451b807d1456366465b86d7141627ec34a824d0d6e1d8c3cf88a3144d2fae1e7845891471c943e241658d66369a03ec795192501260248d9714050126030805f00ba37848058dcb145e0aac02489fb029234bc5198dcb145e018402f805d1bc2402c02489fb02920aac03e8d75114501f60b28a0b1b9628bc030805f00ba37848058827008e286c431804920b2281c18c89fb029201fc03e8071131e202c5f5827721d6198c1d7881b092a22a45098a2b07b23cbc3988d169dd71e047ab4d2f901a35d477540499b9628bc41381651416487c4238049140628cc15d807f00fa34bc438886d067e1db41d888a9145534be02385e3143501265118a0302ca282c6e58a2f104e487c9128de10caa01fc03d80710092263c15d8cb91a5e1b6c36a813902be283c515804f02363f345a15225908e011c50d807f00f61794635886d1446280c3b98cb90daa28aa90fca07243e28ca911c9310691487e0b28a0b0632487c501522189ca1dcc3e1521f80fe01f415d834f0751487624a91389b2f372c5178165141601fc03d869d0d761a846cb50bf879e197a49ec93d12413aee19f886e9bbb115c1e383fe99f31c8c33041659b960592633c82f19f1259685f90b508ad05960238a1b145e15240238a1b145e319c51189650eda1e0c3c080710bc605946ee8ebb0c2e15cc2138b649d77011c0838a1a9bbb011c50d81072059339e0f981f9070d334624b84910c3131c60f8825089c717942714c67808e286c5178a0312ca1d8c6338071131e) (q (ReplayFast.packedGroup 6 0x8ec8055249808e300c281885f0c7e18ec42e88191df60984134839d14ae48e480584d909a2491c257844b0de5490e02392490f321e5c805810f2486099c3e987df1c1a218431d839d2472295a921d2490f321e5c805810f2496490c52e86d30a0a1fe442e885b075e493e07d863aa497011c08783b30762217c60180fb1cb9490e023881914ca3bec53686b91036297c1ef855924921e3453486430cbe1c8c921886118060e2428187f90d1a4902924c81914ca206c52f8efb14da209c92486d314ba492c391873b14d2190c66d524b9df629b4413881b14be49243698a5d0ab2206453283df249649343fa8861074615c431f524d808e216c33d8e0ca497011c3f1850318062184921c59b0b6e490a924c0471032299440d8a5f1df629b49238723187a216c088873b14d2143c2a186432492141466d8a5ca4931a4c201863b0bb214ea923c0470fe21fbc13385031c1a300c430524581d602124b2c72309ba1fba0d5c965008e06ac01b500d898e4032921c5210a222982920c29d14ad48fe41d88350c6948f605e8dd300c548ee15e923981f60a5a91bc1fd04d548d60238627022235843fa52338da248aa918c0f1022548be0c186949df7205c77d522d96fe23fa915c0fb0d2a1a4c26a8a2ea453164453051038262440c0b05227808e030405c80bf08f211cc23d900b00b2260c0ec8b9b0e3608ec75a922584160bd25cdc04708f611cc05c80c100b22e6c032521f8e3629a2905c36b14ad48262f7900aa3ef150479244bf90e221b42bf8227097e33128f7c2bd052947a60bf8136a3a311ec20f51b5881a1a8c62a51b186b6295a8d1c2172179453e24f847e9a9314fc6a451498a1e297a89bca97029228f288ac5990b22038406150fd80a6175a6d8c6b507be154c6d850698d461a7c5634cc38c82330a6eac6411ba93bbe53591a314cd330e34086a50d3e293a21ec43d088612ba41bc815102620445838b1115ba3bbc57d8cc3112a2c7c41b9087159520e6289814316f120de40888151dde330c44a883915f620d441b906915da43144099079102e113c87e84cf0796109287ecafb14de2b742c8859b1f59431685185990b22038425285d6a147131c24d850aa10f14fc34f840d07be36c283cc3370b32164407084a90bad41a6408881714de20547998adc907320e443e9068a0e705dc14a506990660a5c51b5059808e076c3ad504d83aa3c46074833c998720447778afb102e29bc40a8add1e22330c441888509b21e7477285fb0a1e3cc45765025853a0a5c15f82fd026a061a661c81115f620cc51b833f102228c44e6881714de205456e836d06b60dac1b28ee5156e2a843cd830104ea22042ec85f909a2143c576859d109a330c1718b1903761c82788c8111dde2bec5449025057e0a5c40888171e2229ba812c8111512205c5378813160e294c812835b06ca2adc4f78aa0a04b204c4088b070ffa2c4458f8a890d3e220c3b18fc7853a3e7e0b1921a9ec70dac7a64f5786be0da455b830115413d463d288809e9b1e9c4414f458a7e334a79dc23b0f613c4619f835b06ca2adc78d8aa09ddf011c4088b1110262c1c320881714de205456e88971dce3bbc440823b1dee2e6477287a50f36133458c8b1f0e4a1a7c6c1865f14a60f3c1ef8acb0ad61bb42274ef790660db451b4eef902220cc2fa80fb1dca0dac51b4ee7912e20cc44188850bea17dc75c829d146d3b96023800d001e002c4ea4ec588aa115c25183fe9d7308e4515c0471455387e4268e1e9d63143c77242d184fa0b42094c18d025137364318dcc8ca709f43294dc5905a3712672c72d21891ebe4168ce48f5b1eb403687ae9d5b14547774e4d80f241a270fc511210d0b460c682d09bc31ad46874ddd8aba482a094c8630251279e00f89e6971b007c5c64dcd84fa04a26e5c01f1ec5194e43186529b8b210c5f04dbd906241ca234c46923ed30ae4178c2a9b4f26f47a84d99859a3b126cbc8471c3d3656413886c9adb190c8f74d69905e44526b1c82f229d35661508f3a9aab1adc83c4d35909a4092697c5531e89278e35289e29a3f0efc77343c387863bda67ec8491e9933ce26c8eac99d31b1475c4ce58c9234d2354c6a916a1331e3218cc699b31ddc8f44ccd8f324742665c5431a7132de41791b0992f01e48a44c7b908a31ea649c79f0d35311615d90fc97d70ee48514b4784623f1a0ffc13303fd27b6023800d0016003c4c049d9808e0034005800f13b11ff6418882b146e2d1c3fe88131022205c5838b1114de0a5c1ad8ab710020db41b28aa106022fac4f68a529853325c5eb4beb808e05ec36c8c928ffb011c5a3882b146e20c45878b23103220745828a6d0ffa2b2462d8ab517d60db41b28a9f1852311452886db192731345e58698988b27bc5824c2990560d9454f8ab5106227bc5194beb905628dc5a382968ffb20ac591881d14da206c56d8819160a1ff45f581491eb92fae4158831168e28dc5198298968f20ac51b8b471646206440d881d160a2b6c5368beb22622b225f5c82b17d62074536881b15b6206465f8b0497d7011c4158831161e294451986db0d321a545e58bd986da0a725ebc0470016003c00689f4968f20ac51b8813102a204415c82bf160e2b745378cbf14a528de5448811150d28ce528817b161d28be0238c44945700347584a278c96) (ReplayFast.packedGroup 6 0x17e42fd8deca53722fc5c382771ab14a6644192979d720a7294ac6390c7a129428451e5808e47926d0c61120aa36828edc0470dae476a949c33f11154a460238b5b0e354a3e0238059170a11bc2c8528d808e0c8c19082ef00b22e1423985949fff011c0078ffea5170d9c17a82351115397e07d8e5e8b93011c2e285c900b14a262a38f24a50f20b443a52858b76165a941cb2725032114576527f95d62114592527d90062dba93dc71f0e3208d40ef506f849641ba93ac047001a002c007896ca48708cc0ef4007858622bc0035229899e0f2c23e4477802a11dc0f05227808e11cc02c85b90166164a90fc7ab111547564148dc10b3a14443b691d4a4132f0c90484cf09a629bc40c8a651036297c2588efb14da241c5388827067e27f44cc8cb70a86298423c8a69108633646da877f186e299c3b38a630d361a4c5358b41114e490c0b1869d0daa296c7678d19147244340378b86a41329bc5e1890714e20cfc90f927514c2482426b84d50e32164453485b7108630dc5315209a43e241c538922714d648243b187670e3229a2904d27514c229bc77d8a6d120e29c4413833f10ea48242f185b714c5489e90f8bc3120e29c419f922714ce33648d38a68a44f29bc40d8a5f0a1e3bec536854324ea298490f881914ca2f0c4838a71104e0cfc3cb8e6b1d5629a452e884307be21c429085d91c85487e4838a71067e487c0238a6f10b63bec536890714e2209c19f85910b2e176443888471086296453480b916b5482677d8a6d120e29c4413833f174621d442285d924512f0e9138a6f008e49ec93a8a6114c63d4c52f8bc314ba3bec53688190b6e299493086b91f4e336c8058a2f0272190c320823b046604dc5348a6724121c6c390869b16b60f2c05b8982a4f749d45308a631ea6297c5e18a5d120e29c419f8efb14da1c8c53788190b6e2994930900b145e08ec119822d0e3629a466c8cc714ce29ac34d88a708061fd426e9272a4ef1b2434a5275920e29c419f8cb6a4e7156435c83df0865487e65b8a6097872f0c7a9c81b14dd2f0e5e19275244e298c4838a71067e32dc5308efb14da209c93b920901ee402c11991b114ca209490f88511ea617642c788710e42210c5344f53808e1c8c31a863909ba141406d8a6b16b61acc7a98a68a43f3bec536890714e2209c19f9273243d49e63668694a41348242c95277920e29c419f8cb714c216dc53752099df629b44838a71104e0cfc2ec920910e208cc423884314de296453482fb10ba1c6a5e1cbc324eb489c531890714e20cfc65b8a610476402c9048a6f01ee16dc2c94bc394de489c531890714e20cfc65b8a611df629b441385b7178649cc534871b0466402c904925ea4e733646da8a670ece29ac369850524e3229c3f74bc3808e241c538833f196e29849138a630b6e3bec536882710a22f0c53488431b6a21c43b385d914d6164c2828c3d24df036c31d4bc3808e214442e890714e20cfc65b8a61244e298c2db873b16b629ac937884714b22f0c936526f920e29c419f8cb714c2489c53185b71df629b4413886f10e21db42ec8a670b2603dc06d8a2f0c7610fc34d526d81720bea913c90714e20cfc65b8a611df629b441385e3186e21d442388430ec629bc52c8a6924d62f0c38d872110ba489c17d4bc384660bcc5e1900aa4d7011c42d8b8524d3075438d52678d42299a932c2d70b05498e3bb8a68a4c303ec92fc0f70b25482607d9208a4b70ac452d525794ca46c640c8a6e920f241c92d85f914c23bec53685f514c6176452b835b14b629bc40d8a5f0b3a355a483c90724b53be627287c2920f3bec536925714ce29bc5c78a6b1036297c92f88811122298c77c885310a246c452d84b11032299432086a1105227f44cc8a5706ca29644838a690e322d6422d8a610b3a14444268521101e16141f083d904f202ac5bf88bf11b22d04398824b0ee21f12483c6410d4220a43b28725120d497e8d88a5b14de2e3c535881914ca495c53386411df629b435088290ec61e94534872514ae0d9452c89079096059438481c303820714710921b029a05b448388fea4bb071476b525794de495c52d889306be0d7444087a92015495e92b925b94ae49661b6836b2015495e537881914ca370c535881b14be01b43d4888110a222445318ef924b229a438c871b1cd6133c53086930d36167428881350a420f7c52e86db030a0d9492b8a58a4b33bec536881b14be206453286b309620ddc4fe899902ca331c3928a5d08361a4c34d86db02c63b3c51c806f1c4204f43b58fdca4af1c64735845b14c21674288884d0bb615fa92ac56f089d494e0568584a4a30254042524d8f362202925c6eb0ff1492612d87f498f3190c4074389808e0e2463c8efb14da490c53388272492176492588610e7630f453481110eee0eb419f8876a497011c706861f04ce0eca63cc843108a29a463c8a60a4930e249258861249216dc4228a60a497011c61e885b022218ec3f383b2a493011c1c48efb14da209c43085b71c1a298413383b3075618c419f924d0ec649062f488768713011c40c8a651df629b49218a670d42209c42e8c030a060e241c683a3073e1fd43b18a571f3e0a521c4c0471806140c42e885f1032299477d8a6d2486299c35088270c7649243fa876309b2492c1c4921b02c64902925c3b12496)))) (q (q (ReplayFast.packedGroup 6 0x1a743758b071afe294a9a6c6d31a824d3454253af802a19b41fd53ad94ce29a43548a5ca73719b49cd439b8c6a0e6c31b53ab8a1e29e29d4c50f15b14e9e56b864915a94e9656c8d0914d54e8e1ad92eaa743143c548539f9e4a2b129cec82b10622c3a9cdce1900d60cdc008801507fe01549ccc0c30b2d4a1e19b85969c3319b494388151c314e564388a8aa7272c0457f8ac1271310343d753538292293270cd28710364d4c19f9389272a176426891e7164e4e5c9c986d51c3221c29c9d28710364e5426891e726a64e242f78b27272e132c26c85d9067e4e4c1a78e1b10e14e5e4218b18a727206c036801526c6015c1fd86d327254e569a99287271200542c8846b08f20fec369881b27272c9c19f939196323364588538f962e3364587538da6ea21bc331938a9ff33fe458b538b96021ddc57f5389a19601b400a869d06ca2d5c5ac846b07f61b4c375937503120d9417983cf026e04e49c3c66314fd4a1e9a98015250e1b9c36e83fca50f19b49a98015079e1a741ff833707fa015c25186d30dd64a1a9bfd37f14e14a1e8f3937500da165c2c882f30bb217bc2fc84d9250e04dc09c8161103a4e163318b06a50f4dd419f816303120d3c9b1881d24124dfc9c092871a5a2c02943d2870eee4e0e6bf8a4ca703292c6bf8afea6ff29546bf8b08a6c709ac45c87f4a6a74d8c40a9352a6ef2b2c9bb8b1ea6fb2c9c2f18afaa6f7178c57953799642178c57b5353a6c6204c9a9537796321aa45885373961a10345635353a6c64d4c00a869d07fe0cdc1fe80570dae1bb49b94e19905a386281fcb1f163240fc58353759bd62c043248afea6e7479c2cb82f326e6205c0b05373826e058c4088b2726e32c646968b10a6c719b49b1536b906238629b4d1e70f5a136a9b1d36321960bcc177936b002a11ac1fd80b900b211e440d93690db6208c58f8b2316322c1c5378a530e4a43ba9b7c5e315f14db658a8a4f16062c748778a6aa6d74d8c40d83cf23ce4d5a9b4c6f102a208440d28136a6cf2cac5825363879e0cdc9b153658bc62bc29b1d1e70b2217bc594935f26ae20746849208a6c3190c331534da69a2c8a9afcad315ae2b6468a8adaa6bb2bc457a8d1515f14d667ca8a42a6a700542fc935926a6204c00a85f926b24d4c40a85f9066e16429adc83115014d662c8846b26954d4e33693530bf216442698880a6af4d3c591535590562a1a9a9c5f906aa01ac00a88bd0b2211ac263833707f6432c2b380b926a3044c31b534f963e4d3658c8d15160d4d2e40d93498cda0ffa9a3c32300b14d1602c934388e6396a9a0c71b0e7a358499fd1e524d90cee02a805706754cf60a482a103294cee41586a124354ce60b493378ef61a0a982c00d2609273e45989cea66b09741ab83b0a66709a436a81b6a6630f7c68c883997aa149c41c8520a65f2e1419585c30b6e264c1a780bf265b04541d7532ba19637a42cb53298a2a176c2a4853a9e3f1afc78f434d92620d32993c6cf0d294c960558b769e7f0abc79f5323866e114a990c36d0bee222a98fc0f905fa397c10081e0a63b0dac94c531b817e27b24d3c79d134d4c660bb829ca62f0dac1b6800ea62b1b6c95353138bea4442988c59d15c94a9e3d492a6a61f3ae434c530d82f64c2e15d8298a613300c4305307845a1fd2982c00b001e2622981c4d901f608ec0064fe182023f825f8c359145e2fc2980c7f70fde082413552ff9206237297ec795113a221a97dc47b24f5388e15b8e22a5f3039408952f7860a412a97ac3b508c945c621a917108714bce15b90729b6f0acc6db52f18d2a060c61452ef8992107a976c18306d60a52975c8bd11014ba65538a9114f22b544e38a42a44f17cc91352e78a1e20bc40752e585860eac1d6826301ce01628a1c77f2285423e887908ea3871b548e152e382f60a62193c7eb0fc20842192c327064a0162970c5930b2202e42398058a5bf0afc01b4e598642396296ec2b114e94b6e1588ab0a14f18fc8538634a5b3212c4248a929a9316746a452d78ee617ac6ca52d5806e1142969c1d900194b461c6887f0c7520a64148be0a59f1a6c34a86cd083d4b363d58882a59720a43248efea5931fa431c52c7862e0c5402c52c58d9a30a2961c32306420162662c40d0bd22af2413c827174630e4662520783f2481a8b1c1f522c54b060e882f4a57f1e443c9800aa57b1c6438f82350f223ffa95dd2bb14921abc57f52bb8d421aec52551f3960e1aec5294047808e47ca8ecc04723b1001602380048663011c1984755808e1d5275fc0471d7d3abe0238eae9d0b011c7424e5b808e396a006c0470019002e023800a801f011c00745d1808e17423a6c0470e9938460238e109c1b011c706475b808e1d6a6b0c0471ac132ae0238caa987b011c61e4cad808e32b2601c04718052e160238b849797011c5e54037808e00da01cc04700712e660238b9880b3011c02c4b93808e2e4a5adc04716b52e760238b9ca5734ad495bcb0710222c1295ac8192567204c59152b19df629b44108b04a55f011c17a82f703aa02e402c52ad850a0a2433180d5092a2372955c6a102962f4c0fc8284a5531b4c3cb92a788361a5a952caed196e2c9a951c0471456002c007800d005e1a5a950c6410d42197a94fc0470b7e16ec02c529d8a2a176c7924ffd808e003c7fe4ded808e) (ReplayFast.packedGroup 6 0x3a7e036836e87373a7c1cd81e32656030470c85910bb2206c930833f250e4ec49e153c18eee21da9d8c36727814a1e1b28815282938666f483c900cd0e6e74f881b1d3e4a1ca0b93b10736176419f88151c31504e89b8a589c334f9470c439ba8260e6c225941c873716446f484c70735504e9f2833f28264dac9da8b26a827504c36b941ca8270f3c9f894030b2241ac36d88231149498e9318a66a763498494393b106ea504c2ec8e1b067e4f3a9d8d3b1282e4a1c9f28e9f24c20cfc1ab8815284217642f7941f2609508674f9417276222cc8e9941ca7d32c245668cf516254ec69438e9f067e4ec42ec93e527d217643688e18a83f4fc443853b1a7621b9ca0ed06b0b214ec659393f1104648242c893b10dd641aaa0dca59226e4d82a0cc43b2811505e74f881524c24a1c1b89413282b176419f93f1279d504e0368de90b2150465358a651a2a29a2a04c3c7083d4f8e58c93bb8eee2c42943ce9f265603dc94385f910fe21f42f893951dca08b43fa881527730f3c9ab53958892128c28352879d3e4cac07b81e3079e1a742c88de9093a134c1e484c700da0fec03381e7089602dc02c8823102a2204943939506de0e641c7821102ba1b6c9f0539581ee0d6c9a893a2a50f1fac375889d02ba0cd41084e9f866e4a1c9ca93b9106a4a1c19b93952772207474f81e3079e4eec9af93e3115648245948d08a7c716449dc887d243222ec2f79408a7774a1c19b93950b224ee443e85d9103a078c45487eb114e4f8c1da859705e60bbc05c920927760fa43758059281b057410853bba7e21ee419f83cf0d3a1004241940d2776503e43888051696210c562928916154eee59493f113a22ae459282a5277550369f8833f0d3a1b54a05940d15b62c145648a5121060022a06cecf10e2210c5628a4d15ae0024580540b96122c6c321937ea7c70cdc2cb80c11d214ee69dc8860a72b4e549f151458db245129fbc00b002d4f8e1e7869d27dd4e569438e9f27c64fdc9cc833724324f4419f86e70dd21b441fe8401001e015c2c884d90bb24dac41a87f504d60d3c9ca53e3a7ee4e6419b833f27c61642a04c00f00163ff49fec98712fe345400b53f7866e48641b293c196ae471274fd287066e48641fc833f079e01b411d823706ce0d842cb859105de17649e0886110221a6c74f93ed15164fdc9fdc84315054eee9ba8fd527f64eec4388875100e210c9c58ad71562197c0a58f771ea94fee5848adf16362bf455c866319ca46949eec14316ed2cde59b8a86a7830fe42ec869b27814a1e19b921927a20f3c9ee93fd27f60dc494389f70b22176426c94011022501e19f93f127ea4fdaa02c8a528072a6c54b8a9f1a2a2a72a00c8a927be0e2c43053fb866e48649fd53fd866e486419f83cf0d3a4f949fe928727a616449ffd3e30dce4fba9fec33727f72d5c9fcc59713ef003c00589f707fd4fbe5838b190c8640fa9f1c5d91c334fc470c53df91521fd29eed3dd102201a419b859727ba16449f193f50bb208b411b823b00da4f4419f83cf27de4f7c9f593f790e24fca9fad3f5108e210c54d53f59546212c58d53f396122c6c5908d1516494fc6415882f16494fbe3fa93ed914e180a9f5c82b161e20b459253e380d20d7443e89fb90c2207419980df13f60ffa9eec3370b2e16449ee93e281bb020c06e53e9964e4dac9f28870a7cf036c08953e3846e08ec9f153e59542212c58c53e3879e1a749ef93e1a6ea40fa9efc3f90d354f7603493d3045a08ec9e887f50da61b9c19f887d269a20ac9cc85d91c314f6e03493d980da180a9ebcac50ab22b5a9eaca6f156e27bc52953d387fa100400989f6a7a3112425184008ce3128c3fa43f988760f1c1fe41e383c64984006939b07f2205433853c19d3e4f02338c67103c60fe4930800d06ce206c6f485910bb20d8419f939915164d5443853cfa73238664388b268ce3078c930800d046628bc70c8671026d4f365658b19162231f458f53cb849a2ab29dfc11100b14ef69df8b069c334e6c1198237047601a41fc801500220f3c34e932b018601541fd843b1d664dd409b81390cc61cca1fcc1e3002a38649de8671278e4f2c00680bf01f616546f4847303ba0fe438d86cd0dbe1ed29e5c2372793075c09b53c786ce0da400653bd9c32078c00a83cf066e0ff421d859101f64c0c0068eb327794f162ec93c39c364f069cc9394a77f2c643928b1ea77b03ec006836106ce075c51785d923ce0cfc34e813702724dac54593bba6ea198c9c58874a7730bbc2cb4e198cda38629dbc84715414ed6438886f26f21db49bd53b3953e446c548539b847608cc38d4e19802a0ffc19b80551c314e669cb8b269d3f3a7c545530ba6ea198c985538f91661fd29c6c54315bd4d369c78b24a6174dac9c68b089c33386490cc0fb01ee165270cc011273135fe1b6836b0019078e70c939b1afe4d34225844907ee078c23c8719260616420f1c06b00da0dd41b880112196030c02980db1036078c411920924324ecc2f7930aa76718dc985d36b164e4c2c9d8c6531541486636d9218a61705cc98540dd81ba030a9a6c66d26994e269b5869d0dc622945478aa315324e2454d53af914a2a829a6c06b1c32005400883fb00aa030c8654d7fa7360f3c2fc8b590b2211ac26784d310364ebc1fb8823102a29bc9a6935726ea)) (q (ReplayFast.packedGroup 6 0x1b4c3758a892922329c1ff83370b2e015402b8e9501f20044301806d09b2061c9b1829b056a5132a4fc5d927ea0ff459394910daa4faca4e4b37966e295aa4ed3e310d9524e68b9493291e1baca4e88b328f2526aa4ed49120f1526e22584490c69524ea4994790b22164ca478de9093a131c19b844b0dd601ac03691d30c6e208c06d833500b2030c008815d03ce0c9aa4cca9f160a294455a89ef14d9506e54b941b1535525e54b83431559525605e800aa927523c83c86eb1a2e5246411944ca91f41ac1fd84a90b215236550948b86862adaa44ca9b06862ac29fcc14914dd345e0f18d17290e206c8c989a7066e17ec2fc93f8a90f16f46534d179a2e2a22a42c2610fe9520e2fc85fb1dc9520600580c2a8ff38c41d7547d8be2226c31a94798b66329a68bc1e3232617ec2fc8d17134e44ae515829c9a2f078ca3c912b0dd64dd41e7869d1a2e2c1c5298a6f02924e1268bd375079e208c65383ff066e164424185f1053a058c58389cd14622b7457d8b111646294c9c28dff0a5e051c09e84111a2d44ae0f1947920d60fec1fe86f300aa015c25184a9250a2d5c89580c30022002c0f2879d04be08f43fa8163111e06e65838acb162206e45915479879e1a7436986d50f2a0ff4441888f28d7208c9e2cb071632462e5298a6f1cef05249b0437195422bec55b8f1b14dd078e33681e285df0bbc3b6876716150bbe58687771629078e0f1852d06e251ac73b839b078e0f2400a918b03c612a420093d10dce1bb436b82ef0f5a4f1402988110bae51e4a3dc361151151e600794778bde136a9e2c33f170a016405c80ed0b323fd49e242ef802a0d9c1aa930b04e2166407082f305de0164108881702b951d600689d6a8e712a429683fea31719b48c5518d846608b41084ff586c23fd28c5c37128d639dc0f183cf231646342de93569cef0f2438f939b167a0bcc2cc80fb1ced46360f1918b0b360f3c34e918d0b6e51c65949076a82b345456b5077a6be4ffc2978b1720ee2c728c6c37128d60e6c0f184a90802112c9e8918b078e0f242cd83cf282a41e42dc947127322c8c19f947326aa46341a8800f09b61d8c4379476a8e70d3c8c6c8b7231951c634e8367001e136c3d49375277a197c569852f16095056a0a930b86ce17e4007518ba31614b40f1518ba8d60f241b881e326162e148c5938783aa1c7a8c5d30b06e2078c5c283210952100437586d327a251ac1e383c9002a0f3c1cd918b06a2513c007881d09b205742cc82f328e9462e19094710d3a4e1c1b98015103a0b2c8c55387846608b41b0821102724dd49c3530b83c612a420086d306e251ac1e483c727a251c419f83cf0d3a51cc83c85990b7202fc17982ef00b22dec9cc947502724c2aa3bc52f15bd51d61938211260e1f6426d800ea8e70dc4a3583c9078e4f44a3880fb282a4e6c59e8791001d51c61b38369001e17e43cd84daa8df1b8437583fa873703ec1cd546b83c614b4a35546d8bf21e94734546b83c651a63368ca6a8cf4e6c0ea94658e361c7c23c87b4a8c714bc4ed546185e61662a2fc1d504210dc633683708a5f143c297545d8b121c6426c87b4a433004c23d9218a8b716e402c54598a1e2b729d6d3ad14d5515e5949455914a2a449d08520a8a704dc032544995222b7c6e68a5e8a5f150c290437183c60dc4a2480fb0b1251042978b3d1cef1364007452f86e2078ca248589288203eca29929f1cee14bc2d9858b28aa21fc4f85455810a3a42a29cca7002a33cc007544983c614b4a244e7783a639dc00654519d9e3a1c55a437183c614b41b8530784764c1aa26d3f1275d512e0bd869aa80f1a6c9ba439b80d603dc6f4859886e3078c1e7833707f24f44653801306ea0e6c2cc88110d3a512c07d85d9170a5134007837109b2501ca27c26727bd513607d85b727b1512e07d85b7170a166c43f85f9001e28bc119822d0d364dd442f821102722044594866327ff352c569439b83c612a42008ca727a20fe419b833f079e1a749f2839b27fe078ca24c337194e004c90cc3750b310e6e00983750d3a166407d887d10fe17e4517800f0d3608b49ba87f5207d0dd607080f70185078e336944b1036512c9308375289a5124a1f839b03c6513c8359218a89b512c93083750736078c5d28bc1103601940338ee4a8970dd41cd833724331c7c17985969cf31b9c36b87b486eb19b41ba43939cf2002a1bac39b03c6486440d944903c60e6c90c92612896208c40a852b24120dd4a268cf300150dd61ba83710b2211e49f88a2f24ea4c1414c82bb0726194aa26c1e307364864930944d289f0fac4ea544da0d6165c061805324f5512ea24839b24c22d647725449a7360e6aa23c28714b151165518a71288709d41435219866e4864a20944319e61642a21c33727f1510611d8718873719b41cd4e19978238642c8543f8016134469d543d8c921ddc5b1543b9516295c6e68a72a873143c6c754378f662f5aa1ac2752235509ea138aa0a86715342a18abaa84b509456f4fe39fc629c21c9c395072550c654c876d153950be5508b271646294c537882b025150b654f8b251b9a29b2a15c5f9238950a65508b27284f373453754258a822b32a11cacd19a62c4aa10caa5155e1aa4559541f84ea0c04172541d914a2a8aa0bcb27105a2c429e1ca6f276309d4943c3012235) (q (ReplayFast.packedGroup 6 0x4b4c09b5511805a32c28cdc4792335543e2f18a94aa1b29c41528ab89f4b3e94559550b93b249d48249304aa1318243e454e1aa0e17cca708592aa0f11e42f78590a8a71c6c75c94530f6954162c985970bf237a2a81c039058a06ba965ca9515e6298c57a884b259554063e481f30f8553fe5688d0914c553f62a8854515b553ee557920f1495072617482e5043e0722a7cc0b300b153de2fd81e32325532e00580b7299553c65438a77150a2a0463e8a82a9df1e3c4434c2f985e2662a75d29b1681399606f8e64a9cb21e41d754c994ee3c9454054c78c6e227c9f354c195aa2b449448abaa9632bd42448af2a9271c6ca7281df80a602dc03281dea90f376c50c546da7662962a28d2ff0299511e29280d70a4150163e293cba79629221d3cbd71d6627d2139c3a7290e09cc035902f1bd211cc9a54d99a88a21b44038847288d27ee5398d99151509ce13983a71036521c1ff833700aa015c2cb94b1018509ce1d3948713f6078c1e7949304e617c42f78de90b2e206ca0294158de244ac5fa54058bb20f3c4fb918727e23a6c9f94273874e521ca4985d913f6078c1e782730de25014a08d3eb27ea531aa02c81b079e17e4895881d28094d769ae9410a80b2ca452b8a3726bb4e9468490b1a82a2b4a139c3a7103609ca5faca7f15062a1c68a8a8484e709cc1d389fb079e0ff436d93f1103a5012139c3a7290e524c2ec89fb03c617e46f48597103650641e7869d07fe0ff44fb805709061b6c8e587ab04e63acc0f2823d03062074a288a5728062fd45828b1714a23e5458e4bf596522fd49d2935d1bb642c46848ad2a163345456b8a4d011a272a1d3d46d28f20e9c2f9948f0b26112c22490b0874f27eca60946d29e2078c1d385d90bde53243788ee527e253bc38d876329d553be11894ef19622c9c55b90491541533e38c82350e3d5326a60946d29e20e9c9f885ef283227eca6494cf29ee002c0069275260a37344118982a9ef1e8c38d94f584621a6a1d3c9fb298251b4a78947903c6523ca4d844b089222dc31b83a729e70a5c54454f1a8f217c45ac948f0b22164c225844908e618dc07880db29cb5204a65d4db00b151b6a6089fb2996533ca3693eb29c953bea758b2715021db454254eb964e53a69db886ca9a3073ca748064a8db53444fd94c12996533c3778449087651b42fd947329d614c477285fb0f4e52d438c806529db163c04254eb87fe0cdc02a85970e321e9ca404ec18f4e3b02a74c171026d539ea5a8064a9bb2b746848a6ea9a327eca6094cb299e1bbc83c83f529a251cc2c8859308f25384a6e54e595422c7c5888afb164e211c3b68d00a9c7054409b54dd83c65372a70c0690f6a52baa6fc90b02d953768958a88a9a341e429694d0a9b71e9ca6cc1cf0e35535e05e8062a9a35304a6594cf13f61bbc21d939d089251b483c83f503c61a742c8859311161d8c3d3871729a202cc05e805900c653560a8813702c605cca69ca7f24362c42a68d12b2389533e36d8e6b299241ac1fd948f0e324a1402a87a301f25202a66d4cd1c71532ea6089fb0dee1bc421d94c903c6532ca668823285d533673589ab0bf621e4649871b04622f5aa65d4c113f61bc4a6481e3104638e4a1754c99cd6329c1ff833700ae1c7c81792d324f544ae98c912aa98f4fcca62c2ef10d9530e3d581790d3553064fd93b8a97f2a248c39436a957222ca0d8590a46322dc918863aa837134c6f453bf8dd6527a4fdd3bf290e27ec40d83ff066e01542c88597205e1c6495f8e94a77f51cca55941b13f60f3c9df902f08e60cdc835946f08961b4ca5e8823297552f608791bca9774fac45294b6a77f27ec0f193bf0f264afc3c88eb9001a52e614e89d6a77f52aca0d89fb079e1c64239833720d651bc295882308921b4c9f594b7277e2292a5bca97147a504c8018a98a77f22cc8de867b277d52d6969871aa95751cca5554b383a61c7aa55c9fb295651bc375805500ae1274a4785971d2a52c6008927aa957506c4fd81e32942112436993eb295640bc19b88230a6251f43ea94b10be64ebaa58d49b275d51f6817847300d252bc2c985f3010a51f49b154af816602f4a3e8058a95752ac3c987911d7252b614e91c4a9571c6438d847925a6009484e54a78b22529c2cb54a1a0d61bcc3c68718a83751cca0d8a88a8fb3e6c031541b83c627eca0d94a108961124a3e86eb0f1e45f48c988830bf63a3c19b858f104614c419a8117268a3e6ca54c0250539045e08b80eea94327ec3c7906b0e3151365888f25159537be6f78a56a8371b4c4d5906b1d1d345e57a9489186d27ee68b81e3079e1a74a2694872926528422584490dd6206c19b859701f252a4453863f10c227ec40e82ff073e0a5c5458389150e3b34a0d8de314fe052451d54a9a89a52843698d1727d61bac1e7869d103a2294a0d54a781f20372a52caa32947207445254a1a89a527e40d83fca9271644a48c81b066d513668b9493289a524422584490da651e459393f10bb24fd4a4f83f5294222cc8de811100b2335433d54a1a7e24f3aa4fd4790be617bc59393f11bd20ffc2cb80550bb24fd4a4093cf1166098466a87f4a79f4fd49e7948927774eec4365491a9265134a3c81e307f6015454485ef1bd217cca4886f30b2e4c64a4054918b2e461ca40544da926345c0f1949f0892) (ReplayFast.packedGroup 6 0x78c13983fb26a251f433683f9186a1bcc22490dca8fb479c2c79468a1bb0f3ca07849d258651f49df90dca8fb503c2c782fd03aa076c38b8059062e03a486e947d287d4d2e1fd827303c638cc9a883fb04e6078ca298861269612747475505a81e163ca3482fd03aa016407494ab810a2752a42c05f2a85514e02f94cca81f165c178871ea77f17ec0608ba1287d4d461fd83f904e6078c2c8859325c255a424e847903aa4d44a3782f503aa02fc5e0820b28a602fc8ef8ee4a6a319b461a83fb04e64b840ea8593017e164423c83f903c60f3c17a8bc1041643747428eb5001943764c190dd12fd44d63c7888a87f744d43369351277e0fea9cfd375281e3f549c986630cbe07dca42886d100a210c9cf8b0aa90b498c11394850eee286e50d8734a90b2bcc55782a51182369c48d810500b94e960b8823c87f70fec2ec83f9274a19b461a83cf0d3a5214a055383a706502aa42d3eb27074dd4a1e884316024e0c534543da6ea21b4aaa92630cc64e040a4877714994d4689a93510dd64e941fc93fd8d3a50f29a8d3a50cda30d41fd83f90d3a4fac59393990bb20f3c9fe43fba26a4e9413983fb0cda078ca4785910b2652442258449283602fc05c81d105ea0c8410383150fea4d4445c53fda6ea55549fc8662a26b0fe433686f1274a09cc1fd8c3503c60f3c89a8f71205e4ee49fe886105ea38ec4c693c90bde22ec6588bf49b8b143c6e253fd84e6078c61a83f90cda0fec9d291351ee2165c05c86ef205e4ee4190805907ea0bc417f86f1079e4ff4a4294a1965242c2a42c173052a06a409b53fd8bde44aca7e90b0a26b52440e882f506421bc49f5869d29c6058c0b99134a74b0fec336827303c6541405f93a527fa1bac8358b57001a1e740eb817104be08f29fed3a504e6541405f83fb0cda0fe461a81e30de611249fe85f9290a269c0065485aa0a02e4a41879d03ae0bd4a42833d04b6552c11e54858f3a2274a4253fd83c652aa9d2c2732a0a02e405f83fb0cda0fe461a81e3079e1bc437794ab0bf217c400681d705ea0bfc9dc832100b20fd4594912b2163295c54393a51bba42c21fdc3f904e638642ec8f711a76262c4c0898710560fec139866d03c638647b88d3b27fa019c032902f2906223c94c89d6a7fb38647b88d3b27f9527e2ec9399293a2c9aa48c5910b26127405c8058a26b2c9c1778a81183a2a0a1fdcdc913110fe613981e307f239ac4d7866d226a0fec0ee800d26af02fc17e51358da61b54a5043fb87f20fec3368273186a1a749ab95690bb244d436d949ea26b0f3c89a94911a7544d64c58983002e26244bc897f105644d40a4886d1006198aab4c591093a4d2aa66cd3b13a94d5e336827313aa030469d83370a62021273bcbc113a90fee73581e3299a10ec20f43f98cda09cc1fc86d3291e41ac817869d186a1b5469d935707f6015c0b095650f2e13541e78d41150629fc52b8e7714754d5e1e7955a87f319b41e783f910364d5aab3c4d509b21a6a9fec3cf27f90fe63368273186a0f3c1ff83fd066e0fe402b86db1a7640bc2c8816127fa559426c8d4117e955969e4817f00194ff69fe898aaac7074409b5561910a220c2fc8eb50f61557e5878b172abb54646e4c7771b91556e4c1897f12f239dc4c3419f833e08f29fcd3f914a55566032806700c650daaabcb1f0ece2c9aaa9cc8f135953de4598e72a41f2c54558920f149951a60ee82fc986b208ca348c34a87b4e745938b11163250f45654c35902e19b41fe94f70da620749dc827303c630d469d91e7005a52e2a7bc273186a53dcaa95555a71621b2aa9c81d1a7627548f3939927d62c9c2c885d92939554600693c91d6a08ac3fa554f801a05f49e454f78cda09cc61a869d079e207469d954f13aa479c9ba8b5729ee4e1409c954caa9f19b4139881d186a34ec1e7869d13aa479c9f0554d801a4f24aa5c17d1511552605f85f30b294f269e4800caa8f1e3c9a25545a3ce019caa1c719299e1ed2a9ec0bf022530d6336833684e709cc4088273102a30d288ec183052930d6336911d04e60ff437686d72a8630d4a1dd417275d30d6aa182730cda0ff436b86ed0dce44740f1953d186a50eaa9ec2730cda0ff422583ff00aa4f4465381e3151254f414b5543902e09caa11d42315bd3646a67919d1b2154f641f90a6a8774daca1d511daa7a4472aa0c6cb0dae54fe40a83fcaa7b2044139511d84e6205488e532d95fe292c55789ef14cd44760f18273220219b41ff83fd00aa015c37386ed2a7a226440b888511060cec2fd911d265954f6550881727ab4f54583553b93de29ba880c897220109ce3368272aa731db46d455378a5e2a9a6d9cb11163e2bec6d98acaaa6b14bc56e4d01a7ea20aca0e88a52a46548454a87671a0154ce5898acd15fa239656f85552a2e14bc20688e49b2f365c5395531908e41247d2886caa5f36a452d492f8eee19243d78d2d10da088c26088df125e0d245b18a4105a22972a96ca8f06862a929a6ca9f14a24d341688a6caa5321c4a949488aa5728ac14d55298eee546aa93d5170a4954966808a7caa472a746e68a6aaa432a6c6e68a68aa3f229454a4e1d95163874539551d8ae218daa8dca9906862abaa8cd36f1649545e2878adeaa2b17cc2c994af01e21f543eb863aa33b11e48ce5513839e096612c8210a5a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180c036883526a14b264fb81b90da2017c1e4902f1a021ba400a81e30c0601b40c391efa3de2a226a2c815037134062fc92c1001d27de0dc881100be06e44fb83c90be61b9c36e881527a6165a4fbc05f0be617bc00781b90792165c05c81e32202533c36886dd0dce176434e89f70c4e044c9cc936b115a09843fa876310da4fa24fbc8ad0dba20549e8883b0c7d06e602f83c903721642224d2c90c6d06e602f83c70792004c0f183cf089206e42cb902f07fa45dc430881b0cda20749e9934d1a0217e42f8889310f227dc6a2869b0306528452b940306022ad45568ab11a2a2aca6a2cb290de244aca508a5728064d741808ab49a030f3c817859727a64d3434e8d45273e1b6c68093a4a73f0f3c2ec94109a8b4fd42ec85ef27e24fcca0a86db2a463514a90534d8bb21a7444786d30dd64fd49f5943d281544fe4f08adaa1632aec2af8ad08c674fac9a641b98892017c1e481e30d3a40bc1fe86330bf217c400781b9216222f496693b9079e0fb47468db2a1630f2481785f9001e005400985971d2a014c0f280db22ee44fc9dc83c707da42c437a513f834e0974a7250b18f56514a0dcc6330be217e402f83c9205e003c00a83fd0892004c2cb8e9500a607940638055076a078c1e7869d0cda06e41f586d30dd64dd49c28b07003e28c45918add14a62beca9a8147027a169c5bb41b98f3a100485886d504be06e2858c69d079e51aa319c05f07920ff433693b9079e078c02f8449079240bc1fe8597002645dc74a80db0cda18cc02983c721621b5489f88b927b24d4289fc5ef001e1e64a2950b18bb24fac9e78b268c6744fc31990b10da61baca5d935f856a2a22858c63321621b54591882b15120ad49d7513f916617bc1d78261001d42c6379826907520aec54441a784ba0ea40d3823c97eb54a4436444980be0f242cb80b90892207440d866d07fa40bc1e3801503c60f3c5fa85f90be2003c4d390b10f56530c34d86f702ba08c4115818307d25284a9f8058a163269c37786f107d20164190825710c221e461a4bf580be0f24224881b0cda20741fe902f078e00540f183cf26be015c1f4913f0dde4e7c17f8bf52161508e3b38de0a1631bdc37786031652559c0bd90b097eb078c02f83c907fa4d7c33683e9227e0f3c37b902f0bde003c98c8bf4a73f0bd40f09383846208d434d513f80be4d7c02b83c9089219b440d93d107fa40bc1e3801503c64e0c36a913f06324e7c9ec831910aa4d429f6ca5f0292290a9cfc8a7284544fe43087d5227e1a6a9afc05f0792165c05c8449103619b440e83fd205e17641da81e3079e1a7402c840103d20c8421382f5039a003c25885ef27e22ca49cf935f20ee4e949f68677290e323c287853b082a53fc7b58942a74b2c5c5828b1d0e4a4e929f6c6f121162fd29cfc6d327071ee402f83c9089219b440e83fd205e078c1e7869d2706120c1f483ef0de606349f682ff06324e7c00785d926322a1c9f5934b2a9654ce5668b132a2e363a9cfd3eb0bb212c42f78b29273e2c3c5648cd315b54e7e9cf9532a7db017c9c1805707920ff4224902f002a078c43082f503c201b49f6554b908621b43bb8a80a7074fac02f83c9089219b440e83fd0bb20f3c34e881b08021bac9c1444980be0f241fe866d08924ee2aa0d4c30ded112602f83c90b2e02e41fe84490be240bc2fc800f078e078c3ce954128a7514c34d55418cda17641e7869d26ea550459493850272552c1f4956195ba5556287944caa9701640e6825b0422479441255418cda1e741f583ef0de6016412b81cd037308f40b181b8aa7f0bfc108444980be0f241fe8449278b1a741e7866d27dd4e9658b8e93160919c60e682f484b30c540e682588893017c1e483fd205e165c0f186710faa1fac22493c505e24e94189953ea74b1b243f587d5274a0f242cb82f1205e4b1ca9fc8b90bde003c11e945383062a229e2c4490daa1b4c36487d5078e00540f1869d278a0bd4a29805729ea0782a66c1770479527e57f9491958251f6a1c8ad2a8df156455f545390461002a12c6eb27f94d2e5628ad716164f5c6694c35839a067c108467180be0f241fe8597017240bc1e381e326961b5461a867123ca0c6c18984a328474d443cc87f504561a6a9a8c00f04d64372338c2f526a208a43385351802a4d440f04c35a696017c1e4869d07fa30d436a93c5879e4f129d2c3ef10494d4600790dd03fa0bd29a5c05f07920ff422450dd899613643fa4671839a08d43388058986b1b24224d3eb293d0ff6817919d299e003a1fdc25d27490fe6a12942280bf017c1fc85910cda43721fcc05f102209cc1fd83f91ee240bc02f8c3503c64d2c22485f9001a4b043369541106a558440a820b07fa1bb40b052c1912a37e2224c05f07f255042ec84491c334e6459382ef282e21b21fdc3f900be09cc0f1881107f63864960949087f73dc481783cf0d3a0fec9a58e3b05ea075c00684d509b21a6c33693e0a6973dc4a6643f987f209cca07866d00be437640a83368893017c1fdc6dd0dce54fa1fcc05f04e6078c40883f90b22127495743f983c609cc719945280bf0fec13981e326a2017ca07849d2586541202fc3f90892078c13983fb26a251f48ce805f1a76550c38c887910c2275202fc1e304e6017c9a8444984e60fec9a5844928de1274a074449a696) (ReplayFast.packedGroup 6 0x466ca31939b01f64c120aad1e703ba516c23984790e36055402c87b501724e6ca3451a19d76078c8d0919b28c64e6c07d8ee4a8c7466caa1847b0b1211cca829484a3433aec0f193eb00be1a748d08803163e2c443b6868302c65174922954513aa11cc23c81dd28d604da8d0cebb03c64fac02f946328ba49144ea954516222c7c0ee815508e61db4970805910de0cfc8d0546b82aa1c6c97080590f6a4e6c8d052458182449c5e0859928ce11cc9228058a8c7516c5888b1f0eda21bc19f912713aa517623d83cd0e32135caa1545ba3ce077409b84790e3608e43da4ebb9d762c9aa2bc5930b2202e423780589d773aec59154559632363458f4ebb9d761b940f193cca87b0a7c14a512781822f0485982f70b324a7c9fe80ed093e175a75dc1e31d7617649f5939929893aee0f18ebb224e505605f9371a16650f275dc2ef27324fac75d51278cde449a9b4d3fd0899449e0f18655103e1bd4177939927d6017c34e8ebb26e250f405c8059224e553427a846b26d2100c58887af1631449e1778ebb287a5054893543d800a0bdaa0ac213084e030405c806500b20ed4241846f0b220f342cd93fd08064d2458883e5126e1ebca628a25200a2bd2893d12703c231a29b8c69d27d64e641778ebb0dea1eb402f9415039a0bd410393710479113631d844d0c7150569f5939905de3aec85980c1224e074409b937182c64dc2893c187295a2d3e5a7806683c71b7c0f191a7244a50549828b13159a449c2ec85f315fa4a2440f9516a24f469c9129305017e50f4893859305ee42cc0769344a87b0d8c5455415a82a078c36f85d9103e50f42f98e8d2ac150f68d392251dc95056a0a8b229ffb002c7fe541583c648948d386df0dc24fac34e9415166650f405f859327fa0754859871b067e1d8c9dc543d801a003c005854d130950569f5881f282a02fc2c985990b3611ec4e68a311622294c5658add2692103469c850f07a2021ca268d631dd202149be868713aa489ca11c7631f3550564f68a2b001a003c005898513b6143c79285e3136650543b1871b03aa50869fe92e0a82b4ee4a08c33f29714ee65d1880327714ff62da945aa44b4e6c9e84159a44a05629e8c79320b1469e23c91a69a8b0d446a253c590da1ddc9a5538992163ce29aec13b04ee059c097524988ea019a87ec475001d42c602b90fc9b8f42c42aa946e925f24bc66c466d8cf60162139c20b0679078e36f93fc80bf112c0f1805f095214b49ae41e384e6017c0f1866d110a214c9c449f7817e3b9241fc00f017e1662336c44b00be4e242de84a90cda100436d85b7278a017c9c485bd0b6e2e1422584a90b360f3c34e866d066e10049c386d328e1112e41f8811089520fe02f82730896078c5a489f70cda0cdc02f84a907fe09cc22585990b6e170c009859b079e1a7441f80c3165201ac6e3954320ed371e4fb866d00be12a4225883f0b6e166c20086eb079e207459493eb28a920fe4fb866d066e017c25483ff04e6112c2cc8b8527a23f0c0f18321270e02fc41f86f10f5a136c0078257186920fe4fb866d066e017c254844b170a4e1c2db84010b360f3c34e86eb103a2ca49ba8dc7107e4ffa6e3cb0f14a22c146e38a6c907f198c29793ec889749244fb805f095219b420093890dda0ffc00a801308964f4419b827303c641e42cc85b9018601a407881870c7a20fc9f0c29b151149264fb805f095219b49c49249066e09cc1e7869d20f216e402c938727c1500e2f18ad0a7d32b442768abaa7b33ff40069462a7a718c41d753cf962e14bc56b53b995962d8c5885395a58e0754719815d04ce4b1c108535d8d961b5c20052498dba1b9c2004e1984021c7a300d2c705f109ce13988110c011b8e5218ad715a63e5452f46018c0217ec2fc82732492017c2c484a9079e1a749ae866d08020ffc36b800f299e4f82300c27310224924139805f0bb212a40f1866d1c324f6c9ae83ff0802175c00a86d700a61804a2e81e123421b8a9aec81504e549ee2a38d3e9c3319b4924827300be16242ec84a928f216cc9d78401299e1b5c70c524980be09cc36e84a90dce4d72139c05f271216dc4fb8b2904e649ec2cd83cf0d3a19b483b4bb786422eda139c27300be4e242db8b8513ee162c254859b03c64ee2139c05f271216dc5c282730bf217ec4479395001e1e7492453b996520f3c9f8866d08021bac859881d28a94e261e7805f0b3627dc9a4527b84e6005402f85890bb212a40f183cf167a2dec8cd94cf275e003c2fd80f513ee4e2493d8053040207f42eb93b92a8619b420086db278b4fc42cd83cf103a515a9dcd3f11d1e1e3440c83af08021bac0c3829d13f54e262cd81d5170a4d26a9a8b2293ef14b402f427380be078c13984a9269206e62c590b3253d017e02f83c9037220444fb8590a6bb20542005351a77a4d7458f46e38d3a1b8c1e793ee8dc7005437186cb030e0fb49a88f7327114ebe2f785f3001d4e9641a92cca73f508455849f780be0f244fb83fd27894d7658c8acb160e508c57d5351878e00548a28a8b27324daca62534da69a3a4c534534d9d263df452652c985ea08a41d55039958a2934534800915ad351613083ae93ef017c1e489f703721b9c36e80131a8a1004680c055207127de0dc881103721b743738d450802015c02f83c9205e34044fb92c90dd2)) (q (ReplayFast.packedGroup 6 0x2572abec69d0c822ff437c87b91eb229bc56e93f90552460c8758b750cc61e0424a83d92af93d664fe82a91eb1561e2ec815504f61bcc583958126c9561639d958303aa0c845bd8f9112fe38cc8d3922505f603dc0065583970a4b82ac0c73b0b6e229c430844d01ca164c2c880f108e6300c0894f1788e612ba498c69d079e35e422543498a863b4c287853b00b642f44988279069109ee13d8f17103a2c62ab8d20713c509ee78b827b103a2c42a94cf6b020a18629c8c4bd225d09ee78b815527d61a749c8827b103a294aa45c77710864cec3d78cd909820d1402d890d02da14d4093880e84f74dd440e87af0eee4cec421886d04f6208c56e427b99b20cfc2608bfd02ce05a40b18777108609ec1bb948b2a522802a45c4c102ce05a45c0805b1f5e24c4407834905b63ba41df8b5e84f709f413d8a31168109ee4218faf101e522c13d539182aa29249f5869d143a26e43bb93752ae13c5e0aa93750f724fac34e93911e2e28944e08b01161629a452690eb02921c8c331881b092a2b5c1ec957b156222a49dd81e91ed22e1454d957f863221829ddc2a90e6a25ac4b888e1011e40745bf518382920aa433183d921d641b48c1880725564eeaabdc1490552198c1ec90eb092a2dd4abd87812afb0aa4460896b0e6a00fc60d557b82920aa433183d921d641b48c188071ab24eee46392aca3071a04341886d09823ba278bc15527224dd437993eb0d3a210c8c18a4b14ce2bfc87587230e5a017c40d8ad5277622a4abe8f1710e20cfc1688a9906322184abd82f69e2f1d8c45489bd1442176478b8af30b6e14149c78861074618ea78bc77d0efe0aa40a48f171fba023c80e557da7d6210c4368db50bb20cfc1688a9906324dc4430957b85ea02fc0608b85039a07445a789eca777299c52582a915fe05249968a99155e26f451093bb0efa3c5cab9c08f061a0a2a9ddc84310da36d42ec833f26f616dc45385050c764f9c9b8518382aa4e449ba93eb0d3a460c1bb881b277628e44cc89fd0eee55c63d7933920da42f29ddd5710aea4eec52189f9132a1ddc911c843055621b43d784c11a5a339468c8cd9044632bc02d8f7b24454eee3bb8843055221b499d87af27763362ab8c777108655ca8c1d39102aa1a7440d93eb1a5a33641118777108621b43d78ecf26ea15d48c18bfd2ae227f451c8a5b14be2e0483683431f5e09ec40755718446130467293bb13f2290c460805b1a322364486808f004605b29ddcce5044613044218f5905a243ac0a49570a307210c8c1539182aa4fac34e939927220ddc5188b11160e2c6452993e314de21b499d816927761ebaabcc0451f9224fc1f155778b66474aabac93707c555ce50e8a4914ca21b43d793392777336426082d11901460e4dc8a1d14922b4c2878543185634b48c187aea7234e640aa937527d61a742ba939114622c445838b19291a2adc52993bb27c629bc69687af27f20b341a28ce521d61304ab8cb810cc61cac4898925076e42bc2318b5eaadf30142b385b308924f9e07893e697e32fc4607556d97e20eaaab5cbf1052d55a654785591521553654c877715352db625a8b6c82ab20640aa5535952254be6d48aa6a8cb2c5457a8f290f853de6a978a58925f2a145418d3314f905565938f792a9a2c3c9f5892f02aa2c743b69465276e54d4437554f8b32038475f554d925e3de40aa93eb153e373432a92b0a8cb2a1c7bcc82102aa24bc7bc86e5285d50e614e8025287205f4a324f79925e055454486f5276e54d47bc554b81c216627bccf79174554fe12787c8aa6b0cfc84553b9951e2a6454e8c7d153524be5938821125d359e05b8592925f24bc5914435919e256421a4a0385c621bc0dd8d66925f055449787390dbe1b8434e93b715422a245888a5327d6280c3b187810f061c6c0dd881f277250e4a9a827505523cf461782e314622b2c56e8309081a15348478b88aa6b482414e5439826a00929dcc86b05a22974a1c8a5e94074fac9dc82d113fa266452e8fd7081a280c5b14435886a10dc24684f2aa530ad414d492f904224ba335c66b089524be34e81550dc21b7c59393e527d628c45888aa116321ddc6d4892e82ab19a40aa5505a58e317aa72d2c70b2e528638a82faa8f30bbc5d153c9862a2daa922d29f0b252d161b294708cdf11fc69d41898dbe1b840aa9245103e19bc41093c906ce0d941b48189290a4714a3c85f9168a04da9e4c05f0d3a464c2fc85fb2942539400693c91bf2075c71d889d05fa02e419e54e58bf2108c2fd94e52a0a22746fc943f001e2752a82c5f1067a02e417e81e104620a742ec94ff96223a349ce8a791d764112a72c2f505ee078406094bb8b1e52e61e68064a94317e421185fb0bb242cc060858f079a27540e881372a9e058c543939d26962c443248ebb0d095216a1f8bc0a8f349248e2547186ce51ae1b491c4a49349245ab524582aa207c3378821248a4ff4a35889d1cfa518ca37c365151151ae9fe8df9249a51ac73e83552326162c2fd82fd001a0782a35d24d28c60d941b493c728d549362fc924ca8d737e40f08f9105f6275c2c5924d001d518e17b858b2325491602b90b10be2226c8c988811bf20d941b487d70f3655446ce91a1801e275a75dc40d1595055640c815483c70d8c1b0800c82ab017c0f18ebb02aa4684a2e8989248a) (ReplayFast.packedGroup 6 0x1bcc13d83491b7e27e441187b927023d64438833f28764e048fed2c7255d3d6652991fd26d2229443687810f063d6455b8871067e190437c8b4112962bec5508a6f27f243ac8018495255e1cd417f8990a6d347f4acb8870a3fb1be44039023139a28c45298ab72b3247f453793f928f547f65298ab7055e28c44e695971aae041c2b1902d070603649b449f980be055437985050ace16cc4fc95070be647f43c98ee4a3fb47f496a53818e7a11cc28083f50b7612ba8e9c07500ee0e127add1e5067e4aba6dfc1550de60d242ec937d13f316cc8e988b32add0d2613d86f902aa1bcc3dc93eb0d3a500c1a48a21137a292c57f8ad516221cec02f959b13f22bcc2aa8dbf10e2200c4028edf103a299c0a482a921d64e0470783d903f24eea6dfc33f103a22949a38a9893f31cec2db88a7103a56044308a670be617bc17f8bf313da489454c4349a806055413d86f3084e1ee49f5869d06921cec02f959b13f226e450e8ad31cea2bc47ad8803100a211c54b8dbf26874b0c39d88610faa4abc8d38e8f23ba561493094b508f650fc4bf4dbf8aaa166c2908611091a55f46df4f5b90e20cfc7ad8c03103a4abc8c1c8a5152d3d6e19f9347292d39d639d805f2b3616dc45385052b0221842f985ef1806460c3c992bf275e00344bf49f98e76017cacd84270f721a749a18e751486291c2aa8f5b100a201c4238edf147a207451c89f9147e300c95791a723ba0d4c9afc00b1ffd27e62aa89f9132a1be43dc91a5054a4aac47089710e6a4a845c68bd29eb7291c4fc89950c8221b463588710f060cfcac885a70b5220745c488a503d228f402c8323255d39d69a1873b00be566c37c84270f721a747ad8807108e4d7c50889ad1522207452f93ed28f62a9c6018e75255d51ee32090eb055e0a146ac9003061a12547aa535fa046201c40286410e761be43dc855517fa3b7c50c935f28f6166c6df86112afb1e04abdc4b50d0151ee3dc881d2b3a2ff43208ecf14b64aac0a490eb28f6198a6dfc59b170a148c309861103d236fa9afd5990c8215544028edf17fa211c37c82af2af646949b4833f2af93d6eacd873b26be3d6c55388a91806207443088a5170a2a440ea93870b1a0bea7adcf5b152221c419f9346a6bf566c213935f143221b43c19586a6bf2ff450c935eab371cec23985010b8212baac3c871067e31ac5fe86410e761ee4ac385552b22166c2d385a9103a2e244f1814703f2400c28f959b2b3b22a4984559b9d9e0a2c52d55918c2223044aa84f107c2124432f55879556300c40e92af2a3d4d7e438833f0c821cec37c87b91eb655ecace935f2afa11cc28084aeaafb207452c9347a55e39649a3535f8b36355a9a1c73b0b6e229c282958110c256242f985ef1806460c3b18793257e3ae443a93af001a50428c1c7f50e3608a4103826a869305545838a532806460c50c834915b92d9602a934286932d948c1864102aa09ec3798349100a4edc8118ab70aaa24c476f935f05522a24537834f062638cc17b82f5018202fc0ed8b4f1dc94d7e40388050df21ee4abe83130336015c39e84730a0212bc8f3859b02b6148c043935f052155f64e68a6f27f2360c955956da00651ee1ec93ba8337066c544536392aa13c21a4cb650c82500c9f5869d10da1e043c18bfd06912d968c186412806055413d86f327d61a744988a1915ba56643208bfd055e0ddc37c84270f724d8c40290232af629bc2aa91a51dbe4da443395970d021cf42398501095e166c30884b516c92866a438a110aaa28629b4c8752ae21e045c4536386ee22e43dc886d2b0e1d8c02b873d08e614049b187f504521c728c1c2b304f6055437985052b12500c9f5869d230617cc2f78a3126d251ecac88adc8cdb3584336547ba76e2adc77288b3258e1e4c1308351246a0eba9b4c7b915ba19045fe86f92b0e4edcabd8ee514de076c8f2947b05e9460e0aa93eb04f61bcca01956d2afa2b7434e864117fa1414ac48ab72b364da4537876323055646acc864117fa31ac1a4c34910e155b628295890d3a55b47ac557d95ba0ddc34e864117fa1414ac486f90f725644abe9570ab231a741bb95990c822ff428295890df21ee4abd8a6f2b2e21d43c09590ab0f0ddc3208bfd0df221c4abed5972af629baa01c15504f61bcc9f585d92b0e55f4ac0940326f54c6e39d958303aa0c848d391dd26360beaacfc33f2b46546aa01c5d92b02500c2f18a46a8071764ac0959f2805569619f83431522568e72c9582ab43041c2b18cd10c321234950559f8d3a567c40e8f58ab3f1a743208bfd0bb2560439d85e3103a22945318a952306560c3b19268ab3b20745315023908e408aac9ce59170955f6abe8b10ab131cf402f958aaafb294c9be81550de61414ac386410bb209ec9f5869d126255f4ac595892b32566c55b9597055e564aacdc8b3064a4da43ec87910f263b94544810f1a5556660b487832435565e19f948d2b2b479495755938c822ff4ab885ed15ba56469a48543221a2e229a4cadd07c24d24ac7c4970cbd5626159956d9402562450488b3056a0c949b487d90f2255b2ac4c07700ea56241c253698a0a22cc9b4873f0cf54da602c811126d1066e192834f03360bd4ac6c1d500b1562e39e84730b6a12baac4c07700ea0cfc1a18387140a0bfc17a8e3305ee075406093fd174a))) (q (q (ReplayFast.packedGroup 6 0x3d6e29992af0eb64b1c82642c185822c8a4b5c55b15910b0604c815503360b044b58b108987130c25c927292d71baca4886f90dd61ee432089cd14622b2c56e94b714de15641ef920d0296050cad684970e6a25ac4b88f5f25f5194e140852485831be404c815503361bac3dc93eb0ca64edc5188b11160e2b2c56e94b715421904635920d03ee21c419f948d20260b044a58afb1a5e1cd2160ca1b04d20b0445983250755286e28195888ca71be40aa819b0dd61ee44e68a3116222c1c5658add296e19042ac83df241a07dc329880523da511c24b8f548ca74fac0aa819b0dd62b2c56e8b07296e2c44320920d03ee28c437c80990f7231ac43686530f062bec6978a1a8ca724c443886531eb5026604c8b22839302bc0e455158a821492a6cc54f15912fde5fb921a90730f7c41c50e38a4e14840478d1a9fe307547c88c0d1315026604c939902aa4dd40cd86eb031a1a742ba8a3116222c6456593e31acf34b43d78cd9044613045c0840711d224944858d0d024a05b25cacaff27162b046c58b0083172f0402b831b02ae08440e881cd0b26164405f90fd021b019c23f409982aa2c1c04c8d610e7e1c8c2ec819b0dd61a74a5b929f248a16445d280b3016e11e438a8b1113aa3b945e98171172902660c585d902aa02647398ff1021a4a7c6b39244821b3fc40c580991ce617640cd8155021a4d926b3c59108e6016405980b7257e25fa086c05f0ca64ff402c810d1ace25fa086c6eb02193fc604c805f03164edc37c85d903361bac0c687b927d61a74a6c89cd16222b2c56e8aa10c824834a5b81f71fe209f413a81432b5a203c7af849712d61cd27f8cadd15962c44320920d0ab252dc0fb83df154228c44e686f90f7215d4a8a8afb0bca032c76f94471ea9032e40690e3023a047c90d886b0f060bac17188df01963fc2a8acadd15962c44320920d03ee28c44e686f90f72194cacb8059092e031c7aa54d99ce64a7c922859108e6016405980b7257e26044c281df0c821c6c3b18b62821b043495fd1a7257e003297dd44711c101ee09c807a9ce7005497d44498fae39ca086c10d0ae2112295fc793296902660aa8b070316176404c92bf26f9508e23d83cd1a8e396a95fc05300ae16cc6028ba52a2a4afc061409981324df295fd2bf29b20e4a04cc18b0bb2066c9f595a703d24edc37c86eb0f7227345888acb15ba2a84320920d296e0264ad68a6f092e09d40a18735101e3d7c4b5409995422e9404c8ab72b5e36a4a1189d4aa27030c2c94c0d82a2074c108409982ae014c02b82c1064a3034a89829107260262ad7c5932a0e02f400592bf29b1569e2cd95a6ab5b2b2c56e8a6f0ab20f7cad5c08d0a4d56a623d89e8ab4f066c375959795962b74ab7c3df0a5d3036459810f181954f605e91a72901062e2ec815503361bac0c587230e7e18fca81cb07296f2c445658add07be4a820c5c15503162c1a8c1c47323cd18ce23980eb00b1062e0cd86eb230652dc58885d90c7e0754a9e85d90c7e18cc13281d500ae56444ea80c1224e3e442cc8315041611e445c85070fea4c1c95f83630316540aa5bc5d92b2216cc6029507178202fca7289d4a3071a749f5819b0bb2460ca5b92e10bb25644ab781dd2b2e175c239859901822752ad1c1431fb9565e07580b9295555beacb956f0bad565e05c80ed05f5564623d91a7244a20faac5c0552689561e02c91e501d60a42ac2c0b90b3155f699f956f88e61c7a99fd33f00b152de8588ba517822c440ea89d51f36538c3b18f9ea3072c442ec819b0dd6460ca1086410bb207541328b7b296e2f044ea953d82a23e6c09b876302c64ceaa72d225001952de0ea8b7b0b362b2c56e8a6f0ab20f7ca3d852105fe203488d547b84223e4409c8151241a26128c1c6332841194e281958a8c670c6c13281d502ae08420cdd3eb03362c3c32991830e762c5c421877710da460c3298753170a30f439d819b0bb218cc6dfc0b90b25194e0cd91830ca636fc319c81d0c6536fe0cd8b0f0ca62c5c3bb884327d636fc4365461a34a39d63088b87096a2d026dfc19b230636fc454831910c216dca8c4dbf8bb205540cd91830de65464072c5b7114e141431d886101ca54f42c9465382aa1bcc8c1805f2b36066c9f58e751152300c40e8861234e29b45c285b70ca636fa73ac19b02aa460c5288b05156a39d454f940393de20745364e7582aa1bcc0cd918300be566c73a8a87268e03ec1b091a71ff939d60cd918302aa1bcc02f959b150e39d49a34dbf9b7e2a7a9cad583064207547c8898b1c663e6c73a82fb017e454a8c1c19b16453d6605f90b3248939d61b183611ffa11e43c894610e3936fe1a4939493f31e04209868086930d441a98ffc84f70d8c1b08ffc8337066c0aa86f304f60d249c093eb13f216f473a881d2686460a4fcc15503362c1a31fd29f25c1066e1a4881b02aa1bcc13d834927021ee46df819b0e7e1f843f18d61253e18fc58893eb02aa208c452929f0e461a74320936913f23d629b4ca59265b43ac51e49f98172539231fc7230ace18fc08880db01c603942cb85330e2a208c1e7926d296e4a84996419b962209ec1a489f91b7e055437993810f724fac34e86411eb20ddc9b48807276e211c4e68a3114a6066c53793f9055243ac80192ab05120a1424a80d522714da634e93eb02aa) (ReplayFast.packedGroup 6 0x5540cd86eb004e10e49ba93eb10361bac0c687b90d3a15d43eb894b1b8e2d9442187771ace28447adc3df1fa92d965fe8a2515ea2b5c9068cdb03ee2d94697c5a90b4e3d524a5c8a71b7e30f42c98861017e0c64961850321c91f5e5628ff3141a229c6df8c3d10c20c64a458aa488734dd40c693eb0aea166c5c285b70b7a07a420393f52726371c0c687b90aea42ec06594871b9221c46358ac515ea2b5c54d84392025032e6e38ff31eb60f7c9068fd50a42252c5fe8af515361f5c2f2827d0195101e9ba82cd1a5e287457f938b15822c045788db5183a1a044218dc90bca088c2038b81122624948578d0c9a5f371c85d8bfd16ca521c6e48ac515ea2b5c6978839103a29a285dca21137a2b0c5858ad51a3220e4826c81d14cd2d967f98b65108647b456b4b659fe6371c5b28f5b95ae28444a54b6587be3f5440e87d712971ddc6b347d787be149c04fc08d14d1009e0cd86eb013e2b2458780270132206c89f409f804e02640cd86eb02aa4fac04f87d715fe2b0440d947c8faf1bac34e8f5b12962b0c5b28a99108e1cec3eb4b65937a288437c87b90d3a4c6c579939516ca3a8640d8ad496cb200c69792509297206c32086f90dd61ee4826894b100a211c4d08a052ad22a3c54883df241a511c29092fb19b5252e375904d0d3a3d6c750886d0ec62d9439d894b15224124ace8aa692971cec40e86f92336371c43687830ec6521c63588710c822ff43dc85071682252cacf90bb2a5a09a49ef4ea18dd6413434e8f5b0e76229c50d85ef0be6218460188712a163a8419f9318a09b1a747ad931b1b8e521c9ca880529824c6c9ca9023100e201434e8bfd0c821cec37c87b91dbe49448268875067e4d0c3ea8861281e11cc9a3504d8ec61e043c18b650e7620749a3871908f2141ca00904ca4a347b466d8bd50b524942826ca5d209a2a94a11d2ab1eee2e229cac86d10e21d8c19f9343a68e3964ac5531b8e76229c50d8fb7a58621827adc73b0b362e142de8589270e55bc43688710ec64d0ca8d8bfd2921027e013809903361bac0aa93eb1036527c40d873b0dd61a74ac4809f26362a6442387d7a09221b45578763115209a443093df0e32126c601409f8d3a1bac40d86f90f7219043eb8dc717fa521c7ad8805108e408c04f8a8f15220f7c66d920d1a5e508a04fc6eb1036027a7add58910da1d8c438833f013e2e9439d86f90b2616442398479103a52bc7ad95a51f6d3d6e2838dc710e20cfc43687830ec631aca43864117fa1ee49ca90492026252cacf90bb1eb62a92acfcabf14c65094acbc3df220d4e566e38a8f24ea336c906825f03ee4f7c9ca409f8c82027aac4c73b0b362e142db8dc72b122b0c56a8af323da1844436887109ba1d8ca27959eab13166c3208bfd013e5244ab7c847296f2a3c8f68a90a92316dc6e39487170a07a42cd86f90f7221b44388c6b0ec61e0c9a1952d272a41248098aab154e10e64a58438a72b521c54a8a91151a34bc8d28b88804f026439d93eb0bb2009c9b785b7114e207450d8ba510c229b417f8c03156a4e5454f884704ea0d0c501444b867e0d0c55a844b150d4d0e2db8b850b821ceca485107901e441c331402782aa02642ec873b03364fac01393650b6e229c40e8a1b10c229949a18c03152e164c5569497108e02a4a0f5491a89e469c283547b86020a941c040279036154439d85d9004e4dec2db88a714361f5c430880310160bfc601931b2b3e280c54c40278d3a176437586410fae3fcc013886519e9508ea239250804f176432087d70d3a1baca118026a84b2a5413a8a629fe7178c55f40279fe633d401354238bb219043eb86eb0d3a166c01385e32ade2b423ebc73b0dd616dc4538a1b10c2469c04f859301be01641008b930fae1e4c31d80f129014bee24b925183ee3d527f9c5d90b2211cc23c85070e7620742c980a9174a009c320809f17fa1be43dc876310d613143c194af1fe649441ef920d19b63f540fb88cf16823dac4b98438a4a3164c0548a9114be09d4a0f8fb511522a9a85dcbfd0c82483466d81f71ed610e27f9ca9514c626cca0f825f27be2aaa7dbcaa7089629e221cc64107be336c293873509ce33440528438804f1764320809f0e761be43dc8abf15762a3c013881d14ba09d44078fb710d614d43404fb784ea164c0548fb5283e3eda013ca8f0b822e14013886f067e54b47adca770897300c15d8c90804f07a42f28a0d0c822ff43dc8783119e2d044b9881d14ba09d440785351f5e314408e8d81004e198a04fc73b2b22560c190826503aa3034a3d8f9113b5026604c9425033502665918155160e027c9db92fb0132066c9f58b1110e20cfc34e948d15121034628816319610b067f98a58813f027c22592fb058202640cd86eb27d61a745888afb0c82157c4989423217621b44388763067e3a144ea80c121660bdc94f8f5b24a20cf2a11c47b284602e42df85969eb71bac13494910ae63d6aa48c73d08e64a14257871d05e21fa4a3f444b90460b0204fd2fb058202640aa819b27d6208c37585b30896286c34e8b110a9a027c85dc8052899027e5378a31139a16cc30387b910da21c463587630f060cfc7ad853d081a0aac21a88e920ae027c01188c680f301e4039840d086d112e225906b2176358297dc19b0dd62b2a826ca5d054a29dc552834f23f9)) (q (ReplayFast.packedGroup 6 0x29bc20889d5054a046c9558f7716ed065e5fe850f163e28c455b8a6f0eda277c7e2886f1b2a104445f83451701062e3208b2327d6166c9fe81e90a5e00841f083d9199627e458f876d1fbe3894537808f11b22dfc0b588c081cb2c44072802727d6055e58f8ab72a722a82072c02702aa2c8c37786f115ba03940ab8bc10b22164c05c80bf246213fc27c8059032e1d640c5847f04ae43f20cbcba529a23b920abc59b0b6a332c8f2808705220adc54440e582ae054c9fe94571ced009e0138b2501ca17647b381970dd6206ca99444986320d44a3f82f6832f3d9c0aa802716122c4c3208b2513a228d43dc869d14aa065c40d88a9103a2b7c6928a70832f3d9c40d8196880f3d241f1419782aa009c9f580e51ece1bcc20394a5004e2ae49f58155164a03947b386f3080e2bf452a82af0d3a17649c68adf234a2c2458986411262274451a87b911ca29c49bf90eb092a0f640cb86f908924eec19f9570832f2c945848a550c8229c4875869d26fe125415789d1146a2c6c7c98ce5032e2372224d59b268d101e52a8b091626229c40e85ef0be614145389305080e360c55c872304c24e3c9838eb9053a2a2a203c5ef0be64c1440e8a71114e16dc6c189ef0e462a8c224886081cb05540138b0916262c944e88a3527d61a740728f67103622a440e8adf14e22d946df86eb04d22b341ef8d1d15463f5441c93f5080e2c6a7eac81d14e2206c56f8afd0aaa166cad54d1d91520c6468e932f151536fe0138b251ece039440d8adf103a29c4454815516122c4c32089d1146a1ee434e8a551a4b05241548d830cc61c8c1f083d9151634945518f3d210a4eec0e2935c9a4b0c641a7886105ea2e140fe932e96cb009c7b380e5103a29c440d8adf115205545848b13164a274451a93eb0d3a16dc5b2843906324fd458d8407154526260a18d2482b7056c099957c81cb009c7b380e5164a239440d90ba91cb20747b340e591ca3d9c013815516264fac072881b1ecd0396961875106460c849478b85178226248c1805f164a0c7ca868ab91612190456f8fd515fa0c8c190928f170a2f044c492c30ea2229c28180e5000a12bc56680bf08d6483409c955091cb3d9c013815516122c9458993eb0d3a3ed457e8dbf1036207456f88e5283942ee56f8aa315724ec45384ff387b2279a6dfcf671f6a009c57e8ab9164a2c4c0aa93eb1b7e2074a86881b1fab29c434e8b0916362c9467289d1146a2b7c68c8f930b5223740cb88e58dd62b341ef88e4832f29c458489d114aa502c1ec851f032d3e4e592855516361a745848d1914e2339432089d1146a3e4a7dac8a716c93e4e9988acd0dd62954a05814926720f647c9957318353e4e3bc8681098251826dfc73b1b7e56445c28d670b1a0304a5989889ecf009c5934f5b88220f126dfcbc1174a26240ee8e3305f603dc05c8d61257d359e0ea82fa889316dc961885d0a06017c98384af0b1e0bf411a82290fe910e621c8448869302e42cb84d1069134be07d8f9286930d2417b4d1d90c236fc61e4b658b6e21843f18b651879346e93680b9172b08cc17b4b658b6e49bc2c94a1b84c21e4c91a498186b22a1a4a5cee5188a2a2241cc73b234e20e44308597205e503ca67832d290120e639d847326111f5e9d5880e88971d4c19588608893286c39d805910c2037c2c944398ea62184100958108921c6a203cce50c8209d404682ab101e34647bd80231a35066e00789b281974b1c1a883ae81333d9c40740278132206c01380cb162e2c3c9f5819b0bb237220cdc19b0dd6026401380cb080e2c5c58793eb08722a7caae8b17161e1ddc6d48cd9156a112c28194f68873066c3758099004e032c2038b17161e4facaae894b0131101e56d8ac9161e16dc9b789e081970554013809903364fac06585d9080e2bfc6e48b00880f1bac34e840727ea206c2ec9375087221c4436881d2a9a089c93182750fae28844de8b0b15aa1df41ef910716811f5e13a88711b922ff46358a2515ae565c80944078dd61a7440d9375031a101c2ec84390fae28844de8b0b15aa210c2ac8d1919b621b4391872d103a1d8c3bf877d14ce20e44c08ff315e5260645385ef0be621844f692c304be140c3fa47d78bb23f5221ccb651585101e2ba859b170a16dc0f484068197009c0cd86eb02aa4fac34e8b950d3a05540cd86eb0132009c21c93eb0fae4fd4065881b15322c2c56189bd14424dd456a855907be483468c8cdb0e5a2604579904d04ea050c41c8d1d101d260639188a7103a218453382ff1bb9032e01387d727ea1a740aa819b0dd602649ba818d27d62604065881b0aea1ddc6e48d67142215647ad40cb9302009c3eb93f50d3a05540cd86eb013210e49f5881b26ea063456b83df241a336c0fb93c50e462b5c54d89c1144a1ee42ba8fb515ea34bc0654fb593822894453881d14d209d47da910710d60d1c5c086809303009c3eb869d03361bac5628d2d19b2058c19f952d196229da3ebc69d02aa066c3758099004e10e49ba87d713022c2a7f9c5a91b4d2606561869d103626f45108ad50ab20f7c90681391a32336c391872d103a299c0a1883913022bcc2d488d91ebe41fa4c0cbc1114e2184190800525861644a2b80bf0a0611acaa889808faf02640cd86eb004e4fac3eb881b1fab37249a54b659b922b123ebc0990d3a) (q (ReplayFast.packedGroup 6 0xee476b43d585de4fac45b89b71a12206c9f58a0306ee0bbc6918e2505de3f7c5fe8af515ae0aac7c38d99011a16a40118d6b07aa201c88d92ab22710f561778fdf17c651e44ff8609044654041ea4a03a7d622ec50182ff10c134261778b1510864de443648b785de206c4db89fb116e0bfc50183191a462b5ca1a8a9a940727ec1778bfd1fbe277c71282ab22ea3c7488d8ddd100e0f645f190f928f122de43088ab084e27ec30382ef1a462ac451289c115ae4b6c712855d011a268c4fc8d090a1e0f8445b88071aea3ddc32e8e76916f289417788b693f70bbc7f78ad906ee3e4a4dbca6b1a4629a2414c02709ea05549ba90bb01c61bbc21386f127d61a742cd85bd0b8216dc9bd82ef031a4fac4fd93f5136e280c6cc8ad114222b5c548872504ea34544148bff0f8648841dd9013091a55d2501c9fd13be280c71249fb85de06349f592c313f63de41bb8e411f2636666cc89de9f2728a44e2922316293de61778fef1fbe277c6cc8f1d954e3e4c56b4d999ade201429a8be293f74bec53544f580be42ec0718155004e1bbc21386f1031a4fac4fd8a670556234c2a88f1d09ea2bcc58689bd14424fac6cc8a991036211c13a8ad51da6191c6b54f1da032206c56a8d090a1e366454c82752636196c6ba4d99a5864abc9cd9261233a27b26b5c2ab108e09d47e68d0b13fe446c6ba81f51f79234e15589bd1442166c2de8b850b6e2b540f48af31ad602346b780230a4e3ebc7af83e111a6236401a8103014d27ee02f8155004e1bbc78e84f50d3a055401386ef0de2063407190bb00be3c744fd864127d6300c40d886128ba22ac5fe8395136e1db44ef8e2526fe3f7c9c68a031b32211c98d85351b2936669da808d0bc6008c43a82232179280ea009106872b467460192af06a60e524fdc9fb09eb11cc78b84f52a8527ee9f589fb1176218440d82ff246a4b0c3b68f7923f22a542f18d9893f719049f5881b13f60bfc9618a030eda38947ef8f7923f24e849d989f9100e22da8fcc2752845280e8fc8a6a93f751748ce94e1084a188450189df1c4a058c29c89fb2a164e6c14e4a039566280c5354621a8ba53848ce8861255e4774a33800d290a560c01586210c4a1142883d34314b126de51489c514d62bdc56c8a9d05561574046884704ea203c04c82870a26050c0a58309118e2e3446e85a70a4d0e566018861255e47741ca8a2f28ce0034a42802b136d366654893b5011a366278ec6412176038c0aa80270de206349f5869d0b3616f42e08b850b6e3c74601826327261db471289df1fbe4dfc4c1910710da201442390231e5e2962883cd5f2801260e0ea8b7b13053c769f586410b6e16f42cd90e5220e1db471289df1fbe3c74a055423a23654baa05d40105813c766af8ad1154e3c7454854018982296442393c58a6a22da4c1c263181a075472093950422260c09c82ab1ade20346ba53bb8ac6298a9dac2ab14b14e560ea8f90a72728a45358af715b20aac2b1808d1ade201440680990a4e04e45c682111a16075454e4ff186322e14131945d1fe1479e98d8a9e931734ec8f3945d13154dee585884326f65312691c8431ada35ec22d8d22a6ff2b44720937e936f057c0d7825d07321ed49a389b6a71b408c53193b50a1e0cfc98d934715294dfe54885e32687211c6ca532f8182019a98dc8471dfd4bee9048a6905ea210c0dd8bc6a4a31db4928528f80be4b0c2e0847323063c5c69d8441079a262a937c027163a2c3c3b68ab501c64fac43090e524a336a454f523590363644883923188e64b0a8fccab320324b0c501ca031539399e05c8e6724d944fe55782a514cd441e51489c5161a2acc5358ad9153a19041528847068609d404c880f02863ebc8e0947aa1cb2e143a485c128ce4d1a501c84706860c0413a8a02a1772074071508588d611bc212501989fe3c5a7f7c2ef14522c345598b151086522c4364fd58a1611427c9d48b1b91038e0718b269ecf27a431f4e7791b22e1c46089570ee213bc3e14dbf80b6412c490953e9ad7158c5794d1d8502198a071c155160e2c44071802702aa1bc49f58d1d163e1db47128875067e34960b18cb1151134760138b1f16cb14e44ef48e5808a258c2d648b790de203c111812723f1055e411901881cb077409b40e3804e055459186ef0de24fac07180e502ae2c1a12bd36510d9055e5888427031a1a743208b1f139a28c455b8afb0eda208c53782a51f0e055c40392ab26fa21d41a2854913f2230446888d9006a415408280a681cb0554583815527d6009c3788b2301c60394588869d15ba065c9f58b1f15f61db47c38ab714de0a9451889cd0c82201c7bb92ab11b24df443a89f9068a23020cbcb1f0eda055e9be8d9481cb2c445838b1f0eda38940b1937d151221d415b8d6a81c7009c45b81550dde1bc49f580e501c617642f785f316222c7c772876d29d22a241b0912a81c7159c2d9949b089a14cc4118c0501c63fba072c02702aa2c8c378869d01ca17642f785f31622065c58393eb0c822b745fe89f902ae201c58f876d1fbe2adc9a48a6f1dca0a941099422832f4fac5838a89056e055c58f93b71c4a3b940b1818b86c20a6a0abc86d0eda2c7a072cb11004e05549f58b0702ae03940138b2327d61a743208add03162f045fe8197100e2c7c9cb876d1fbe277c5d28ab72692) (ReplayFast.packedGroup 6 0x90c38d87190b12221c921835f257d090e1aa88870b162d52050cadd0b36028429781b595960f7c583415b810e332a0aac5d913b2355c4d940a181c642c4013878f0dd6056c0aa80eb01da469c38d87190142162414882c9232635fc921415b8dd642c4013815b02aa015407080ed2b0e312c1644155a162551c01340e3804e011e3c781b4804f009c02381551626038c378818d27d61a741a4837704863e145908b1b0eca2c243928b2513a2059446993f30f8a12241ec81ef049e04745bf891a84870d241bb804704ae2bf40aa8b09162619040138b2113a228d407186f1031a4fac34e90bb14e20e543918b5b018e19840a588d32096090c3e148d38ee2486c10b87c4872b038c40d805f008e42ec538834904ae2bf40138b2102aa2c245928b1313a228d407186f10d3a2b7c2aa808d0556234c1ca8aa3288a09d46858307105213d639784f511b1234e53882ab15be023401189d1146a166c2e08b851ade149c60181e913063d7c1f08aa31a162362310d0d916fd13d6011828909833d7c32e85248693011c12b8155004e2c9407186ef0de22ae440e950d06910f565c68f84869320745388afd1612274451a8427031a158c6a68f8484af05540238b091626009c5908b2513a228d407186ef27d61a7412b881d14e20aac40d8adf011a008c1a48b1b0e4a1d946c6848923461f121a4c69d0c421c8c5ad80c711a5095e0aa804716122c4c0138b21164a038c37793eb04ae2c6c3b287251572181c51a84270d3a206c56f8d150f860f843e28d8d048a2db212bc04702aa2c245898027164a28d407186ef0d3a095c3918b5b018e42ec538881b10522b7a12bcab910362b7c40e8a712a1a0f540468aa306025112023c0e302aa009c37786f1031a4fac34e8349143a2c0c57f8b050eda011c578825726ea2c0442187af091237244ff93c484af0d240aa93eb004e1bc437780e3160a011c5788aff16061db450e89b9031a1a7440e8a65055613041bb82570e461d1c5ad87c52442031c27a8a971f9a36fc18381ef1bc513d605c950514fd095e34e93eb02aa009c37880e306922c0c5828aff0eda1bbc0238af11656207426084f500be0e5454b884704ad0e56a2e83951b2113d653282ab143a26e42cd85bd0b822e145698c0303d21d240468f2f1306149c4028a9720be27fc4378f7b1e19130657f8b030eda4fac45d8aad1b522a5c4db90e510c248c4a07404795fe2c0c3b68a1d031a1a7402393751602210c43687af091213049e2404795fe2c0c3b6869d09ea2ab445586210e462d6c02387c5022229fc11f8dac8c4322ac2db805f20324c2227acaff16061db46d48a97136e0f562db805f20324b0c310945d233a10921a4d3eb07aa0d2427a955e945344bc4a8c951124113d61ea80e30b6e009c1a48b1d162e4fac27a4a038b522e324c5c80d1eed13d66bd8b1710862c3c3b685d90b22116c6b6434987aa2c3c0138b1d0eda038c9f584f513162d6c3a48a03008e0d2454f884726de21b21a4c5c306924b82414c6411051280e58e8ab524a226de5ad85c3173a399a4c5c0e3103628a402f83d5161e009c32090bb14da038c0aa86f127d62b6c4db898b140520a64148bd29317262c23d898b072b11cc1ca4a2989ea009c1ea8b1d161e038c0aa86ef27d622ec55a926f251e49424dbc3d515b6017c58780270c8242ec53680e302aa1bc49f589b71fe2280e54f89fb8a1e4c6a4dbc02707aa2c7458780e327d62ad4872925089eb0f5458790bb14da038c9f584f510362d6c06387230b6e181c3208a2d13921a742ba8adb0a1e26dc55a832d1cce479a4dbc6410cbe0f84151808d1abe268c47244f581c616dc1ea802702aa1bc4377805f203251748ce94e11ffa4e6c98c8a8687ab009c0aa93eb0d3a15d41ea872309ea2c344db937505de2c2c32f87c30f8a210c6b68d7b091a30fc3ab912f124a325a4dbc0e309ea009c1ea869d21762c345ad80c714ce28843918ea111a70aac046855d116e20244058cbc916f2dbc414cb8d0cbd13d634e93eb02aa009c37886ef084e038c85d83d510521c8c2ba88d305de26dc4fd8d0910360bbc3208a29116e00fc3e184f50b5218246e48ad693f71a749f5802702aa1bbc07190bb0de2109c1ea882911a60bbc4db8723031a181c4fd88b7916e00ec0208bd325421f0c4ef8143096a13bc1db8b7093f7190440d89fa91a71a740aa80270de21bbc21380e321760f54391818d16b6031c4698a0314531db445b8bfd17a61f143e18e250296085c8254a03804e055437786f1031a038c85d83d50e462d6c06388d30c821a74950881b0e4619845148b5b018e280a45bc76d17fa2f4c9508fdf0f86277c0a5848d116d280e5c68ad891a7190434e8a6b1fca27f44cc88d314c619843e28f871c4a07bc6c0945091a726644fe84270d3a181c7f686410cc24a843e287c313be0f840f788b7896a4232414c723031a15d42cd85bd170a16dc0f4874926ea13d44698a6689eb0bbc0c684f513f63de46cc8ad1142226b456b8e410556210c5488d1524422ffc809905f1a162e1a27ac2ef14d627f45318a692776297c4218a0b1a3235b43e289df298a27fc8978757124a2e021ead0bb01c6055401386f1031a1bbc9f5869d0aea13d49ba82ef10520f544de8b0d14ce2c2c42187251a2a1f0c5b7886d091a12dc0a18d6d225e))))) (q (q (q (ReplayFast.packedGroup 6 0x34f656a8cf51575348e65e8b85103a1d4c40d869d249a22048c9879d0b8617045c2882b1a1203dc1b68599166e37bc23f880f002a079c42f8211178604e46828289154e3d945564d09a902003c69e4ced952e268452c8a0515362a3c9988a90997b493444091930f9a1e74430881d0666164493090fd08fd325e64b884b16022b5c8f68ac4992f52dc54b466d951249343364b2b86d6220a33dc04b004e2a24926866d0bf64c74772466d9102464c3ce857386da3b921a4c82b04ea0a94180880f22ea4612025c04726ea20ac013869d111e226c9f283490bb2012c5948a19139a2c445838ab715422bec58c8add0a1e4d248d28439101e14ec37582790822294c4638ef311b9012e01383490bb2011c44793e511364dd458c882315f615245508ab7160e28c44e6882b0d3a29bc13a82a5060227bc6828ce5101e0a1c52981430a2e415437588c700961cac46e4349808e009c44793e511364dd4415869d069227345188b11160e2adc5508afb16322b742aa850f101e2fa413c84390dd6294c99c8ef31fb910e65888add0aaa143c5f48b071a3228c44e6882b1596540c2068b6307be1cb43428225288e2e221a4c823004e223c3f087eb1136011c9ba843927ca164c0548ab7154229bc1a4941e88730cd49f2869d0b3627345188b07156e2a845378afb16320c044f78d0504ea339452981390dd62b2c2af933115ba4a7c10881bb05c60d2619f9192833f044431d409586ce3a140324093952e2a64320936880973a34a4389cd16222c1c55b8aa1159629bca2686410cc24a8415282752556145c0a183dd16ed011e013878f008e1f8439d924d110217ec5448f631dc9011e049804b004e1e3c049889d04ae011c40d809516b23b9408bc89d238d0256013889d08721e3c12b92bf0b6616fc336867b09f627c412b8c99110e0d7490c80e28127011c40d8349004e024c0238095033e15cc2fd85f10bf210e43c78b2b0dd63b9495f815d066a0ff40328c97022e551a64bc3350f1e46344414b2b8de6141c3fa825f1dc915ce3c789f0833f009c5f18095808e017c04980270f1e223c44d87e916560cd464b86f3197a17e42fd887d257e33b41fe8f171dca01940cf8059012a0c9e2b98532833f1fac19381cf033d33b62fd85f9253e162476087e2997b2cac3f4805f004e1e3c6768ba516b2164c78b8cbc99db009c44780470f1e4a7c7cd8ced1a12318c8c94d09a34e1f8a676c047253e2cac0498027111e0cd41938139226a0dac59b8ab7154233b45374c97804e223c0498b2b066a226c023878f0dd6325c2fc85fb257e05744f883fd1dca4e04032832700b2045e05b8095022d0c9e0e78326992f011c9c08b2b004e1e3c64b8ba516b2164c65ed4af257e524a0efc1df0185325e0139193008e4a7c013888f01262cac19a86eb0f1e3e6c0ae8327039e48644ea91a70016318e1b68a889657009c447834893070d94a354349808e009c1a4929f25c24efc1fe85fb257e275233dcbe30bf2141a21cc05500ae551a023c983008e1bac013878f165619ec21c924d1102220c2fd92bf16e2218438d820124852dc65c285c104ca141c3fa4439804e17c42db84388cf7009c59580470dd619ec6e38acb17c617645b84be38f1e220233dc0270f1e2cac33d4b719622334c56e43fd88f60ff2595c0270126223c4124983808e1bac0138b2b1756223c3c7836706d2260c95f8dc702a9260e3c7867b8be22202023c0270de6011c025878f113a095c95f867b1ce645f4926888306ba038a33dc78f113a095c95f867b09f645f4441835d001e038a025c04b004d011e04980270f1e011c4c18b2b170a2eac38d9261257e490a595c0931049260e04980470de6017c0138983111e566c5c28fb69307024c02380270f1e2cacaa380b9130617e45b8802718c6260c9df85fb0bf23b3c3c78be305fe1c6c0ed800f20163ffc4bf89c31ae1318e95f836928d12f8e01389830bf217ec43e82f503b63b92595c0270f1e4ff473e8b2b249a2dc65a288829657009c59580552a8d2cae01380590172260c43e92ae9307009c8c98c631689011e013878f00a63e6c1a48047111e493444088830bf6260c2c4886104022e4a4c1d4412016003c4ec800b24ea4af44f7897e808f009c1a4878f1f36057419a8047249a220444185fb231a1f8e007839580162752023c027008e42c41a483350f1e3e6c0ae8327039e520c5d2919313aa497c1c94349804e1e3c93440e38016275a049c823004e024c3f080e30f1e095c8be8883249a0d748e240e3903a024c39180e30dd6540a0aac369110249342ec930b001627b44ed8cd31309038e01380e30f1e024c3f0873d0e7e1f8c379834902aa260c00a83ff006e15bc1ca4983806e15bc4c1847b0e42490c441498387fe0e562288b590849055640e878f0b362a247b188831102493498b836d02a90d2639e8d61103a02e4aca8ba106d20b269268ee484af0d7c2fd888684871e3c050d17d1511024e0508027103a1e3c121825700aa014c739871b0592275404981df29550b2695f85fb295e164a12bc0272a8e009c12180a10f1e3e6c40e91a70e32536c23d89d52a7a002c2fd859284870284013878f04860154029831d0172565499f8ba118960da438c81dd290a11ec4eb4243804e1e3caa381d5268102860718027103a1e3c05090b1113a) (ReplayFast.packedGroup 6 0x469c0ee91c516670da4893806283f7011c40c802703f6011c36f8b329ef3058c84e4b338be22ccc2ec881f2ac107ee0238819004e07ec8c9466d81e2036ca4041fb804e07ec3364f6788d601626e3c49f0b3107ee19f882b008e1b7c37080270d3a1f8444d889d1ece371c5658f79139a28c45888ab715422c6456e8a5315121924157933906da0dac77284b1081a44348478b41170e091c0e0920722c60c0c0fd4f93855e34147b48f7b02763ef27bcd1a7273615cc5444f67903e011a7b2c367134d3c769128d6101722e826dfc4791cee552c5ac4b7588f23d9a023c047004e36fc5ba9193134e37b25bac047004e2dd46df4f178e764e6a5bac88f16e93b5e4478be29cef35848d34dbf808e2c8a669c79d11052dd6543815586da0dac9268ffc80970dac7fe4047804e20ac0239375009605545ba8ad31602143c583889d103a29945bc8a9706aa334a5bcc84b1dfd2dd6013804b16ea2de42f8889d1f6a16dc60191112326140c9684b79804e012c5ba889d0be22dc25bac027009622745ba835516f2334e18c946311061f344304b798096009c5ba8355232617e42fd8ee501431e740504b7590560554013804b113a2ca4023937516ea20749268b7919a617ec6df92752016002c007800d109609d476989da9b7f0d744d34cd39b3e22248c98cbd86be47125bcd3750f722c2c51289c115ae2bd46698a9b14d2143c3758edf149a43ac0a48f692ad92dd64158155004e012c023937527ca2a8456e850f101e09d45448c5d14dd252e13c8b7682ab206c583804b004e055444e881b16e217e42fd8cbc82ab011c013804b10364f944a586f3084e055428d93750d3a2c445508a5313c62dd462e8a8896eb294c51889cd1056462c53793f9055243ac13a92ad0e56203c49c851707c5252e013804b113a206c34e86eb105605545888acb1b161d8c12b8b710bf2252a5b8cc9915110556023881b163103362a18adc80f3288403c8a0c8097009c02580cd02aa20746df85f90bf610e45444155804e0334025804726ea20ac34e8b711b7e17642fc85fb0be22ca450c8155084e1bac5ba8b7915fe29245698aad15e2299499c850f17d214ec2088e770b3637e4a1f8ea1801a003c4bf4e7795a646944dc93ff0c221234a754b798f724dd42f88b290bb22dd476785fb0bf22de42cd8df9287e402c006800f1ffe05244ed89c321ea556a5bcc82b1432554c5bc8a6715aa2abc57989ed19ca3464287821328c214ea5bccecf2aa620ac50c8e771a32143c665852f17d20f647508b4b14c63f146728b789d43184c30880cf09e2306c4ab8a3919ca2e1a73bcaa715a2297c9f68a430c2618446729003020a1234abc4b759d9e20ac50c937516022c2c53489c115622bd456b8a4d02924694287900316ea2fa476f83d929d50556415869d004e03345b88dbf0be22ca42fd85f9009635ac6fc8883001a0552733c365232536fe02580cd004e464c1b3836506d249348e24da1801a46826c8d44711c9334e5808b0b15ea2b5c562934b081a0f7c9398609279d2dc60138b710bf617e4066881b009632f66fc8ee496e3009c40d804b01261e6c5a2919288730d9494c40cd808e4dd441580270d3a223c44d80cd0bb22dc44118b29143210e43758b19139a2c445838ab715ba2bec9a48a53234a143c99c8be91712278e39689e288731a749ba84392695325e6698ac096e3009c06685d9111e226c02393750f721a745b88b291432558421386eb1d9e2c644e68b11160e2adc56e8afb14de4d24529918b0a1e272c6728be90a3e36825b8c027019a21f4447889b008e4dd434e8b710dd62c64213851b160e3b3c2ec882b139a28c455b8afb14de294c9fc8ce50a9243ac9c2872b1f920f8c49f8045061a41541454b718de61f568458a88887310e457d467b820e0172066c02700961f544478093a3222a22025c047004e012c33d80930be216dc65e4093804e19ec40d8047165203343758b710bb217e42fd882b0d3a206c9ba881d192e20ac50c9375152e268454c8a9b151a2a5454893a1012628f48d28d1917d21cb499c8b88992f36fc13a8c9715a62c044258ed2992f36444258c969b7f402c90589a6992f20ac13a8ed3192d36664f78a429b2329a45588d71949a348e0a48d04992f290c4f78aa696e3009c025867b019a011c65e8b85103a07a4375881b0d3a2ca49ba888123261d8c3ec833f16e2348c4258a69156229344f78b0096e33b3c41589a11532281454d8a8d152a2a449d08a3d221a2fa499c906d1f7903364158027009619ec40d869d1652011c9ba85750de6325c2ec85f90bf64d2c6b58b711ae2364440e8dbf19a603344414cd395fe334c56940cd905635c46c88dbf019a36626dfcabb14ba2f0e2878efe819b20ac50c905717ce03343918c3d0cbe336c063849314be16bc6729000819b0cfc4308bc305fe09d417182e5038a03347dd4d999b2228646cc89a915762a9452e852f1b5b43446824d999056364450c905717ce36643918c3d0cc2197c66d80c707ba297c67293dc9b330cfc4308bc3066633949988507154e1fd411f947a9b232a6454793a11e4935c6402884b15323c945474b71970a1d4c5b84d6b8ec61e744f6800d0016003c676c98519ea25fa64bc02700961bcc33d881b0d3a2ca40239375197a166c5c28c9703d2099440e8d2319d9)) (q (ReplayFast.packedGroup 6 0x440f3821102722a0c5bc918502ca143c569451d90564dd4336851d14d119b642591850e0e1c243e287c3090e12cc0e18a29049d14760108b011616289456b90d117a5113602381df0a3a11342c8845b0cd9147602381df0dea1bc4226859109a63cec98c87b0889b1bd43b180470de206340ef81fb0d3a166c2de8b8503d22ca483b881d105600849ba844d1b5a461428e8a6514ce297c90d83d902ca1c9408e922d166d14764158fdf109600849ba827516f230341528301050e14745698ad5226a486c6c684bb231745cc1a45185a7522de45354dad80422c045128a6915ae36b455846f5804e07ec44088530b22116c445881d120e0cfc449881b008e1bc40c681df26ea20ac34e8b2923161bd45bc884b230a4ea237ac27526ea2c0458a8b0b144a270457a8ad715621bd428782a51a0a45945f482452b45462e4158a9713422a6454e8a05152a2a4454d844d0e4a33940b284891ed6234c0a1917a8cdb29cc541884b150a2a043368a7ea30b143c89acad30cda2b52606c02118193a7e0358e9e981b2acc5568a09154e3034558510786d6222a831c36d111533260108a97153a28145488a9b14b2303686881649147299477788a314d51bd6534947b156119b63b28d6c889b20ac54b89a115322a7454a8a91153629643b285550e4a05944698a0b02864cec1ec8cc883bf07ec02381df10321bc20efc1fb103207ec02380270dde077c44885b7089a44443d287a70cda164a0efc1fb004e077c3d287a70dea224c6cf8cbd11091bd601381df0f4e1e940fd86f50b262e942c884730e261c5c83191c524c2303442a8884981b02cc05e8059181a018a831d0631d72002c8bb829d10f62182831d26121151bd60fd881d1036009c3d387a50b362e14429885b10be2ca4442833f120e486437a8def14e6418c53a49178702085448b46f5910a0db492c8d7f0016276437a9274a0c751ec1808d05047e04e410881bb0e2e418c17050f9912622020efc1fb004e2204445885310a241042c98ba516b2498438d8473299652d40ef50e58926563a5b6ca650c82299a59bca6514ce05345e9494b87b2252a37acd0527b225fc4ae893321a2276a335cab3060229aa0fdc82b008e009c34e866b0c0e2cdc0fd86f5084e2c7c5188b1114a62c6454487650c92400455b824d215a1f146c6933909222db286ccb15149a42b455846e59aa62a320fdcb3703f6011c37293cca177135c26983cd00cd40fe03580690f61400644f8c98966f19ac0fd8027103e40044108b370f4e2a8456e8ee514de406413a9287156d406644f91cc9d2f3afc38985b91d2d40063d284791fff26cc7abd3fd0b212cde01381fb0cd239c4410866b1102222c38c889f2736241c239847b15423b947a28275295e3fc47ab8b371f360a1c59f80629ce31e947384ff1a7fa489c2c84e9781661652335c1fb105619ac40f882116222a8456e8b1914de143c739c64916f119ae7f881fb0cd6011c01387a51ffe1b9474b90c51ce610942b792d49ce72e948588e729fff3fc401387a70f4a011c37a8ee515120db48454e7388f62e94aa78e729fe3011c0138fef921e2a227f6c45b1ccd3eeea5a94cb00c93a5e40f81fa9ccf192474b49b388f227a2487d3a3111507ee02380270d3a1bc4377818d03f6399c4d98b11160e19044409349121d26ce2d98c052936113407889b2921f3f74583864110561d8c90d8b1f0aea12c43d293e5277a2c649a788d31b021c1c0b6890f225d399e5888b070c82011c0fd80270d3a399c7dd8fdd951215ce442823b0ae53eee3b18afb15422c1c4e68b1f0aea12c43d293e5277a2c6481f87070e123e1c89783b924b9399e0fd8047004e399c4434bb58f86116c20184dd09b524c623c89f283f72c1c0138bb512622b7402381fb0de21a745888641113e2adc550882b1f761d8c43d868302c62a2414a82b727853eee4458a891e8b4c841b58ee486732e4c100833892a325441274b9f88e62e7a498c1fb008e1bbc01389310eb2017c7a28c05136601a407b8fb58f62222a7a2c04712624dd43778b1f16222c643b28afb16322c1c58f93bd27ca146c213869d0aea40fc38387c31f0e12cc5f58bcd225d3c761ae888a9263011c37786f1004e2ed444f8c051e3a2c445838d250c8224c44d94f1d8b6616445d28c050e261c5c02f89b3244e02f44118063066a30360a88137034a3032692c0f711152ed60fd80470de220ac013869d117a2c4458387d511161d8c692921a8fab0d741af8ee48753098c1d441fb808e1bc40c6882b0d3a15d425881fb26ea4f949de8f450faa1d8c58f8b11160e2c649a78489178e234c9a48d6d225e04940b6890f921e254a3eac0470dde1f5427c81fb27ca1a744158b1f16222c1c58c87651ada363422d8bb48fab011c37880271e3a1f527a2c04703f61d6402f86ef0de2009c3ea806b13663c7643d8e67a7462a224d9c5b3180a159c06e853283f7011c01387a508f207ec4f987cd895a16420fdc479004e1e9438c418995ba357c5374047808e206459180470dbe009c0fd8819031217642fc85fb0be2207c4d987cd087253fa4d9c6df0e723c74a72800f1366002c4f689db1e8a26123e6c8191f75062602381fb004e399c7da8fdd1f7606243e69471110d3f76013804703f6399c7da924d1f771f840c44fb58f1e1ce48ef95910e36) (q (ReplayFast.packedGroup 6 0x20645914b4992ca2b6c54f8b49274531962808c64a87f023c2d485229693143c9ce8b491645508e76f940b170e3daca0ec08f0a45502e398814b17a54e8e4b28a9f04fa4e8a775c6a51dd5274e35289d2a1a3150c86852118e4a4842738c0bd1ce1440e881815e871322ac1c45203905e480a6dbc6c51b6d4c7e07d931ea79f20b49e74c11905630428f3c7b923cd50063cf8897110217c42fa888301f628bc34d8bd704661c849cd84a12451306e3528c1a89eb1cc427a4d4d854635324e5cc211395239e26288e69bb7376c5c444bf908a12fa4e9d1bb13a539368dd8e4c9f3b3f7c7ce51e18a924782868c02121a147064178da480ef01dc8e04e27a376389a224c25d08913f560158fd49ce339c4a65508f8a82423a881c98d22054ffe4158efe871320741c452038bda480a9eec82f22090b4643182d091a71a7c46952c986a24b229ecc82b28394c7e034931e97371c545cd537f90563b4a8d5c53f235504a613e8128a6df20b49bf4a1b905e4dba314c62914353a5e2f98e969b7f17e46df53d586b232c24fcc82f13f1362e4188d8aa79f1a94acc53398c924ce25b1c83116c530464228c10a48f22cc92353c5854a458241cc8a9107137264168dc8812b1e9c04a50198bee40628f3c67723cd4efe9df8bc0a6bb19349ae53358ea6513a90cd21917494c2e07d930aa65320ac994529d85764cd22a3c54725394076154901c889722a422551118be244429c8c487272111de03684769ea7208c7a9512f890e44ba8bcc3c922f1476610791d8969309d45bc880f162e211c5a48b24a7272e1c46c8b4127262dfa9e1d05f07c94eee3e4860d07094ece04785a91995462e1528301142226b456a8ad7274e212c6c684890826462a9d1c96515b629b496a8ab4a7271dc40b58682a71b1dc48b98682a70b1dbc5a05381963a2c3c5168b2f160a1c9441446218a1e3b7c9558143171a011446c89530c414dfe1a2878310e94dee4238ed2a6df178c6e45369971e49648d6535b911e05548d653498e72469a9a1c2750602446c5915341a5aa299a99fd375101d265e20189968ebb12843ae53318e4a378297dc7f91cda141a4b2c8111026259296ac30104ea41f2968d4cf03fe1c7a95fce9f1115498e07380fc8d47150441886a2835722b42b581ab108141868308a66835722b4282863d0c6a039c9fe811300d601a40d587f90fee1cfc3db50619586292c004c2a70011259641b896499eb002c00791150dea015424f951292cb2c449b5881715422b74583926314dd1a8e32083df0d4633d4830865f0ec6259295ecadd102e3eb453752ad964e48c455b525f8b362bec7d68adc8adb15b442052218d6229228d1ca650e4a29a236eca651472388452d404b8096204436e8b10a3273f4c32f46dd8096204c36e4c8991021e942b946dd80962054544925f0096464c36e869d1912488444b888123461bb45838a5314de15cc6c187a52779468e3b191a2a51f002c4bf51b5906246d2910d2210dda49be9ea8aa0a4bf012c92f86ed0dba1a74916526987be2b1a910c69d2441497e36e919324bd498e59389fb8c8227ea92fd4172851497658f876d164d4946581876d1611468e58391a3159548d65508b2715f62adc5379231a91a3c6a916cb1f160e2b2c593876d2345488e2568760a4432c1c6d98adca41709b41d851f980c6019c0328d089fab00bc0338fd4a3cf0bbc3b28b1aa3bf00349fb51c787be2b328d1c83119e9468623985b50b2136ce57d853f15960f7c6d94ea180163a82644c89919312ed65818b011a662bc236ec04b102a2ed48c98a6700961b7457f86e7158644c456a4bb580962ed46448b270096205456e804b0dba2c1c3208aa1276e20b428788171dfe29ba8c9c81700952ed65da8b10a30b09d477d4bb5976a4dac02586e70d3a2c9c58c8acb27c6362a89ac59b1abd418e9318a709fdb2b143bb8acc9b5b4e2c5844ced95ae1ddc56f4cc98b6a11ac2c84bb580962254440879d0ec6493444286dd0dce1a745da836d1afe4c5c4f6800b106233b25dac6dd0ec61b9c34e935b150229fc67a8a76969343e448287a51819095e81f82568097012c40c8bb4920b224c44241df84f242f2025c1df008e2d2458e8a9f160a2c5c392884b161e24140ef8047153e2d2459180270a3a012c3b185750d3a011c58e8b230b7a2b6c2cd8af9160a2c5c392884b161e27242ab939d20ee0f641f08d8d1cce2f1c209925d225d2d265da81df0096009c02386f116921e9c3d28ffd24c2422c5434b49950e1e9c3d28ffd06da2d225dac1df16452e7e0478b8c920b3fb42c841fb920a0532025c1df004e012c0ef869d008e2c7454f81fb160a2c5c3928b0f0eca212c9ce8d8d176a399a0fdc1df004e07ec5ac804b950e418c02541fb83f6009c4298880889b2e7c4f941fb83be011c013844d173e24c40fd4c0d86ba0d7c7fe444d96b207ee543890f2642012e025888a83bf011c01381fb03be147440c844c966f2c349d48b151ce629aa372ca9d0dca28f2514ca691a0a2ac2483c50f16f11bd6269847e8cdb041c57a451da22216dc448866c889b011c37881df03f6009c34e86f5089a224c40d8b290a3a19b62c884d31e76221228ec8931036367c1bb818d0b362e1483b832b04c620740f4882b207e1d8c9ba85751992147439188851e7608ec48384d3222a) (ReplayFast.packedGroup 6 0x44ac98c8061082e2752611c813102e204482d8c23271650e489494670476516e3b0820f13e62e6c5ca5439a7164dc489380b9255e56b4ab0827328b627529c5c0570b6a4b82611d05b1022205c611956f2a0e166c0c44c239022204c40b8c2327161c8ca1c522d9022204c91655cd86c24a5c82c55cba1825726ab082f4aa9316d4239954922a60dcc1198720aa8b34ec1fe9544ab4b1924384512986e617cc05f91292b4a3fc2a33d39b28ce0dcc9fe85f325c154e69de938b96222c1c5378d8314a5105e27c841721fa51da910d53904e5327664e9221158141869c5877720c140e681c8b00ab8f4f9c31d5221a4422bfaae2c5d90bde17cca3f947d13c227b2ae1cb11160e46d456555c1a6be3a84a3f947d0012402aadfc26b03fa081c17a55bd8ce20162addd3fd28ad56e6034806d046a3ae417e82f5036602e413955b79782075c0e6945700c956d60ea8ebf0e3d56ce15f8c09145e0a5aad8cad71616278456255af8a1e2b5aad6c47b174a4ff48ec9386ab4f0bbc43755a5a8ce07548ec82faa45b2c445839069245a2c42ad1d4e5017e449ca348062a9cb01a403594e4a04b02fc03483632049567e1aa8884ab3b01aca55559b82920262acccced15a9565e4e08a25171128764dc8a1d171156560358069017e018c41f81e1093e18025cacb9505f54f461b093d0ab231fe43f7822f04d5563e56e8a6f160e294c0048aca8947115c22a84a30a15562e54a8ad11556524c531558995e22bdc55f8cc715e9453e2cc914f0b25561e58c8a6f163e3e54529466d95ea19b479486169a9b155c6a646e38dc62b62ac2c36120e5560652a8f95163555f652b8a83150a3e5451d5579a34629aaabaca7f15061c94542557381d2026aab8ca811b922a0aab7c36106c63b92ab6c20b02c155a61068160aac3083c19e555f841e2e0aaaec20b23b9554642c92c308e634eaaa7c02d0531416e408905b10663b049118a88aa9711e42cb525fa3324712911c2bd189d416e40b925e97bb54ccaa3446388c64e445ee4b33812a00349e38b3297071d849118b82825b178447488cf12a644bc3868707025a416aaa3ca2b1a0e4712a9fd0b303c154f66af953d2171289e4188a26aa7b169c789553981720bf2a99c5fb2a5f0da4442552b9afa34c2a94cd592095544e6be83848207040c309550b8f920914a7f85e5168254a46be54ffa9fe185aa81c3b70cc553fe43a837d0f91497e408925ea9d709143e254e986d22cca04ac09501822e82599c0bf28d22cca947c367278e0da4007928e966701a42fd8b3329cb11ec41f40958f4e076c04a847b0e41538634f864110621a04a6884131e91534634f864110622d8c3408f8708220f8a92fd25f10662bec5888add156e273451888372572497458f8b2726fa46bc837c53f0a1e1a7c6ef841323564dbc460906f11b1532e8589222a9830d9c3d39058a96b397c8598f1101095276438886d067e1d8c7425441973e0a1292fc8111df620dca5a9441164e13442ec88331d82527473b80b924be165aa4ed36b27325272a5ac811106e51044198ec1296a2c9c588937d1b922c62a5ac4792b0a39daa20c837102220cc76094b50c064f6c72f80f901f639f417e90b30b2e0cf402a80e9010a5102a5ac811106e4dac4198ec129562c9c77294b527324f8c9be886ca96f204454454b5a44a1cfc6b092e11cfa346aa55c069017e164c2cc849f1cfa42c42eb82fb01d631dca20d44108fe00540f0544188f607740314cd3908e2c9a606c89d288249346f68c0d19a5510644e8885249a3032760d441169252aa2c4c589170a215c76054ab94da529640e8b22a8832d2477d537b98322a227a6c36b14f13c5e6b68d1908c52d260038b0f2882001c54f8adb0a1e4e745a48f171e9a4c6c5924f4d84ea4e742fc8ded181a2c8c4498ed310963d3458b52e7a8462d0278bc007289d1f5678b89a6800f2d243ea937b000e2a6432092e6800f17c49b585ef0be61764a55800713da2c4ca528dcd188a2a02a52c9ed1162098454082bd10260d5c9ba86290761001e408864115ba5294003881313c22b02003c8b126d615ac0038dcd29670b0c3768840a94b1904a5254ab900617c49b585d929562c4ca8d8870a95717642f8936b10061904a528813292e21c2a52c8131611524e180907ca6f751e4408827516921f542f8936b15ba4dec59340078dce15ac2828007006e47faa48d07d15713b8683e8aac8fab1f544088b1110223b82973c813152d3b863208ee0a55b22bc16182691cde180c07d8e489bfb2a6c8f792749b4b1fdc6fe87f08fab2d246d28ad51532143c3ea8b1326d64c6a3eac7d515322abc96a8ad49b4b2d2495694791b4a1f5440892e69b4b1f549b594910bb22a4456c8adf108e36928f7c35d1e991f562fd85f9102222643ea88831d7247baa48c83110222a8413e88112922524c973c275164e211c9735493915e29e445282690dd239bc91d8602a92317e42fd9491238a0af41ad952aa9230d74a45547d8016003ca3e548b912a334aa3fc00b001e00344c2547d801a276a956d2ad28f3204455054718e724e6a956c83710224ab457d5463894e142aa30d04b0c2d05560aa8a86a8bb3b4c56d544f953e511655a830104ea41f456d41c991f224540e44be391362f8a0aac15511092d264b28b0f169251063208b052747)))) (q (q (ReplayFast.packedGroup 6 0x4b7c893905b005a1d1423d800f0f4627ca202c0c11b3a2f021f8c00707e21b442029039002a32d47fa806b0f2e0fe4614869303024bbc1b988af0fee0e442b651ff8d221fca207c40f16fd47f673e85929cf7015473d5039800e0fc43688ff50f2e105c3498599083a4cba7fac3f11022101400386d12071371e85885d703c203b47c84b7b88f23fd21f8c81107e22dec0038dc7102647fc83c90c5000e0fe40ba92229feb1e845e44e9b89a6133c6a043f196f601b420280071d360d3c1f884d3082e133c8a243f196f6001c4088dc70b22166485880b90182016403391fd07e210741e64dc7800e204c6e34e9b800e10145bd8811102e01b403583731026371c8fe80c1178242c473e8ff49b8f39ac23c94cb0b2136766e38d9c96f710145bd8e9b06a60d440064e9b9022001c98786cb0dae48b4003930f0d961b645bd8811000e205c74d800d2aca55a44d7530f880a20440039039a5be0d4c74dc81729552dee20280071d360d4c1a892df16f650da74dc811000e4c3c5bd8b27080a40e405f943706c23a6a81cc007102e10149878b7b18ce20442cc8593093e42c473e847f1fea0f2c5dd902496f7001c36b86cb102210149a880bf01820bcc81c8ba529962dea9a8c0070dae20442cc8593093e11ec2eb80eb18ee018c81c530f9022101400392df102e567296fc6e9145e2e6434a4ca781d631da633c23b0f652eee11b869a880b10144089127000e1b445dd806b00da1e5c1fc8c290d261074033818108062c9c7958a7918ce29f25ddc0070da22eec6538cb5282a0032653c8af1022449c00386d1194e00b485d90b12b2a1ba4007841904c21e646d24bbb800e1b445dd8cb5001a02fc17b811901da164a08cc11901f92eee4089127000e1b44653802d21762eec1e5883f0b321e6405c86950bae08ac25684a50fe500b6016802f0d3142ee2c88593017e1ba41e5802e994f449c82d878d1ac227d405c8c069777204485880070da21a6434987991d72078405f88171cfa0be24b2caf5162a25945804405800e42ec4089127080a2eec40992df23fa329c8ff83f89c7720d41d54ca7802a329c4088e3b02ea4b1c2529223a45a106c8ed51fd800e556483c8b4d883a2d325ddcbbb000e20446e98a8897772eec0038811224e204caac91fd23ff1b5c91651fda252106491651b9858605e412e81b09777101400390bb1022449cad18bbb2996416c4d786d723fd2eee40886cb20b61d0c8fe4405a176001c5e08bbb237247a4aac84050b2139e655f8ac71a662b12202c06d09a6105c23584cf1a821b6496384050d352eee85d88111782001c2c8859308b602fc73c9399286e488caac847f102e55940bf8057102605848818e4119622eec3b184031e2a2a149878b1b1ada2c22987d30f1ada2ed2987cc6715e9488eadb9457062a0bd273cc593017e42ec4088bc1000e2e9497083151c6600b401789f500ca1a6473c903884e709ccab250bba17601b40358813000e4c3c36b841b185213349118811224e4d4400a8bbb194e476a9a8d079169d4c3e85d8813000e204491192df2459488e4089222a5bf39acac994caa447001c85d91b923d22f040338b27000e374c74dce1b1d3547a6036806b21fa164274dca7d0bc63a6a8dccbc10f422e947428066a177204c0038811102e449ca5592230dae42eca658e7d20b60bd4a1b912903ae46e285dc00724461b5c9b880b91022205ca559127217650dc89495b7083200bc17a827323d1488e408881325be532c911922ca5bf204440990bb245b4d44593505ba24e568c4d7800f001a00bc82d5223a24e001cad189af23ff003c81c51298d321a4c11c87b2a177449c00395a3174a40e436b905b005e418674287a30019416e98783a6a073107c1d387a31dc940963d99144a0131d9c56b4f0f9e1e2bf2611cc2315093fb634a817f026a4d5c9514e878d360e9c09a93569bc32ac4743903899db55d4611ca7d14ee378453f49659b622b12376cad316124d9482246e98d323ae434941ab8db2107c5dd81aa882f134c267869287f31a5426b86988357107c0168698800f001c82d85f112ca440444b888121a606ac2b58b4509f2134c31e93e70b3106ae00388131022416c44b85f111021d8cae1400790663bec00381ab244652da0d5d4b720b606ac2f78417115a0fe42b586e70a0a210496f91fe87f3416c0d585ef0be656cc2ec84172b8a4f441b083f91022204c64e939926d6205c3748ad5201233b469e46e9a6d621b414b829f20c240e20d5d4b720b6105c0d586e90dd91eb67f68ac28ddb204c40b88112b1d06ae37381aa8dd3416c8128417115a204c37481ab2b6613f437680c127ce18ec60485b527fa05cc200826521761fda376c5930b324ff41328c9a882f4dac4098efb1022416c20b85d90bde17cc77286ed18461eb45444c23a7325314a1c47ad857e5612376c8130be620442f78ee5102e57340ed86ed2a92519c8a9945a8ddb0bd417e80b90b16163cab09544882f20445448c230f5a48b44088813102e416c812912906c255bc20b953920b62044409956f09f215ac376958101820bcca3b89d5099e05cc2c894e327f956062c9859928e6133c2275129a0b620448128c230f5a48b489391292b0151de27c856b102651dc19b858d247e113aac0c8131022205ca9c5439964256045845129857e) (ReplayFast.packedGroup 6 0x2fc099946916aa20ec03180852ae6397a5c1ce41163e2c1c5658db115f510062548400907704cc23d81ab000e04c4408902f017e10641e684a92a0a2a22099c09b035603ec05f80690262001c7fa806900d61ecc00a813321aa3fb20d5c1ab1022026c003883b1a6e1b2c8048b8316f600325c1c007013604c40d58811107634dc36590091dca204436590090db2559c26884d91cd626cc0c287211d062e0c1a782bd05e238ea69bc68b0c0520ee0038817102217bc41d86d90d961b5c80495c0907717bc96f86e920c217bc7c88f568357204400381ab0d961b5c36c81310136205c41d8835107a34dc2f7922c9a6f50dcab2956d259120ee00381ab0d961b5c916800703561b5c098809b0bde50dc1a8883b2ab2107c9c18c68907704c4003809b0bde50dc0d586cb0eb2017c69b868f0262001c04d85ef286e0d440d586cb0dae1b642ec829d1df6386c41d8e99151534de1a89383079a2eee2c7846f0c0106ae003809b0d164b7ca1b83f118d208bc3748131102e2eec00a956502fe0bf417a88130b16163c96387592ada0b0c0db843d03552eee003809b0d164b7ca1b83f118d21ba4017841905ea001c0988817062a204c0af91b92b1d04c604d800702621b44408868b1776005465a800d0be602fc07d8e5f28d2205c73e8e7b1a6d2eee003809b02621b443458811102e2eec3c68f6f02ba4d1405c8fff0be640e2812d3ab0a753ffe96f8f9125452eee003809b02624c7c36888170d16204496f8bbb005a002c790c3f118d12eee368868b25be003c301879907e208bc45688132b961fc2345c4d509b21a4a098c811026109663b38bc68317259456b4161a75214ea098c2590136001c40b818b1026058441e813124722a22098c0070136096440b818b1026058436b86d9002a0034ab290092ada107c098416182c201a405f80fb28d21ecc7f64161a5be0034ab281d7201248840b0418b800e205c12c809b1e421b2c0c58bbb20123b9405f902500c611ec81794cb0e32017c34589ea97773ffc0c5c0071e421b2c12c809b03162eec804c9af0f46076c390858f2abe2e525ddc5f31dc9062e04d85f3000e3c8412c943717761a3c544883d03152eee79080070d961d6402f825901364e0c5dd8c6929760bf2633c58f07992eee6338bba9e433c8412c809b0c0640247908007102e026c05f903981f64094016847b205e39f417b502581f652d2804cf211fff026c9ed800704b2026ca1b80bf01f63fd6a9f82fc9e43001c12c809b0be61ba496f8f571e423e463d181db0e4231a423d802e9eaf17cc9d7800b00593c860038259013617cc96f94be845f08bc11586949d232b7c5908b1b1612331c56643f1846208d434a42599022001c04d956704b206045444259800e205c04d84d509b23c8434984d10bde01b403582591cd627cca6584ab290a2d3474842598bde01b4035875900be2d347489485216239f40f08f9081370fc4003809b04b21b44456879709fa105c3fb87ef04123d5a762c83b14d53a1e01b8ec490772b645818a4f00122b1a2b6d00915b1096604d800710761b641f88811102e09642b6483b800e026c41d883307f2060451b4d9d916215ac22b94b3006d20ee003809b102e0fc412c883b000e1b64408856d906615b241dc3f11022001c04d83f9082e16442cc85b50182019c20e83cd0d26133440984010ad6115c01b844782f62a2212cc4790f423ffa04dc3f1000e026c3688259088e005465a800d0a1302fc8a7444787e2001c04d86d104b2101401695bb088e20ec41f83cb0a1120ee3688069039a4b7c17a4509888e001c04d86d110221ba405f827305ed111e003809b0da20fc412c8405217600b4add8811115a081c8ec87f10f32003c05f937104e70d8c54442598f1a50840aec1d50e7e1c6a099c015002201a41a987b31d0d04c6098813302ba1a6a0b0c13102661a540aecc6705e9026e0ae83f10136001c41981610dae20d441d883d252a3fd451b4161802a453c05f800d02fe075cab28813102e204489492df1fda08bc17a8259041622c40b082c3036e2104223803884b3005473d847f0b2216642dc80bf04e505761f888110136001c6ce86cb0eb21b6440b840502ba556428495bb00ae096418a9437017e541481245098a123672812c4052ab21b64365881702ba20443ac85990b260f2c9fe9025039a463417c45098a12001c36b809b07e220d441d929527ce4dc45ca80f3286d3fd67fa903926e1142600386d707e2204440b8e7b0a12026c4198835107620f491f929527fa080451b8ff505fa40e614a911d017e28aa7facc6706c203cc5eb4d9d81360fc440880072252205c202802f21760f2c20c85b527fa20fc03492df1fea204c3ac8d9d1162096496392e502b9367640880070d2a1d8c40b9039053a367281cc22f007256e27fac833030628da7d1cfa31611367664f93bd150a1f14abe93ca8adb561c95c409b800e0fc404d856d0dae20446ce9421106a20ec94a80f3001a559410689ae9b3b568c830456d81360fc44088007106650842b692df06c628da2b6d5a320b60834ab2409b800e15b436b86cb0db20fc4408938b2842205c04d8d9d18ee1e8cae04d9d97824e5400591d9135d31de4fa847b13e5026ea108053102e026a2b6c3f11022001c9c59421102e014c2b6809ba9ca018c04d8c768adb)) (q (ReplayFast.packedGroup 6 0x207c0d3881b0f2a20542f885fb0bf217643f592a3228a166c94f81e91e4d45160d385fb0f2a1fac40a85f101c604ce8a281330d26529c1e383268fd7069c40d88150be217e42fd85d90fd6166c94f81e91dca3c9e7468213233e139e5659487139a2bec55b86130c2204142738f26a33f22748e447eb903617e42fd8ee50bf21fac20f81a710361e54a2947eb903617ec0718013233e1faa606cc0d2931467e02f932b2182030a3f5c8150be2069c3ca85f90bf6392c07187eb110608dc34d83cb294e0c9a3f5c81b0f2a17ec3f5887d28a63d6600983cb0d1e165c11e80c300a607920d3c81f034d35ce3d591ce834f069c40a85fb0bf2451437490091796208c34a881b02f24ef46b9936c9cc72c5c5828a511f2a29b26b9c7331632294c7ca8a6e834f20542ec85f1034e166c2de8b7596ea350e5648af91ae62c725bacb1f15f6362456541a78d3a17c42fc85fb1c96069c804819b28fe002c00b898709da20fc2fc85fb0ec6425c40f8ea0834f207c071881b27ca20543d585f10bf217ec72586f72986107c1e588230026165c05480c322ee014c06d81e5034e0cfc1ae8b4da41227de550941f156d069e44181a71179038e071879f012a20fc5ba8e3906d22f5a41fc5f90bf62f5a071c83f01c6370c7ac8a888fd32d3400740e38bf217ec071954706ce06e2071c5fb0bf2392c41f879501c62f5c40d8df900ca22740608d3b172a11fc4118e7a81c720fc07187952616402460a87eb0fc21fa44fb858f079653d417e49f780be0f342cb84af0d1e02e47318058907f207c41f80e313ee017c8358d430eb127de07188150dee20fc45789f70b6630142c88bc1017e206c6fbcdf71c9605d43d491409bef492477249f7902a20fc4578df7233e16f46f287a913ee453a8cfc815107e22bc2c980bf103637943d48ee49bef20fc4578b4d001e0da4a0a483f903e17e407188150dee20fca0c805f233e530c804483f8bf617e4aa380e3102a1bdc2fc87ab02f220fc20f869a907f20542f88367259a19bc07186f70f563a9ca6183cb0b2e02e440d883e9b8f2acc5558d31154930d65318a6b1a62297241fc759117a12bc963825d186a0162337d29f0b7616f42c581cd0c0222f2071c0e3103e371c457948f20d619bc41f4dc781c617e42fd94090dd1038e0718f591b8e370c5444dc781c63d646e38df69eb322bc8c883650f523d64aa34dc7915e16cc6028591017e43f420b8dc69bef206c0718df706aa038c40a8de50f5222bc8dcd4151dc937de40a8de50f5222bc45e95332389038e2fc85fb0be2207c07187951bee4a8c44e888f10fa208c1f8822f05fa0bd405c95611cf6141c3f94b558d721aec52040e38bf617e48dc8b5501c546e640d91b906aa17c475385fb0eb24514804813307e212bc96382f4a3730d540dc40e3903620542fc85fb170617c445e8df70f5640240714f1f960a2b045788f1f149146361268d31159243ac52e5147960a2b046c48af0a28b17e42fd8dc6a25305e434b4df79bee4a8a880c88b01ee453c2cc83cb0d254356034888b01ee453c2cc801507964512869c7a9257d42ee3098611020a412a5b4c79516d142d61b59186a0c30dac966505b83ce503281cd0b5094540262fc85fb001d3ffe2fc87a516e93fb6005800f00553e463b28a809eaf17e46244f2b913217ec8e64eb38d16105c2cc4e998f46473a73ec7a11261371e20f86e8981305ec6044133882e0f2c37441198f461c8204dc09b026617ec1b480bf2a66434c880888d05ee47f418e81188da30da441d41338136001c09986d1112a4b04926879525452d56aa387ab245d04ce04d8007026617e45aa86d71c96371c00583672749392e00a800d083e1eac7594dc7813604cc0038b550dae1b6436585f91b8e0d9c966888d1c77205cac74dd99482052452e4dc7801e28aca3e8ea128fe005c0178c93198e261a5aac09b026617e40038b8316aa002c1b38f20970700349e387ab1fd92d56409809b026617e40038b55111a2e0c69bc36725992d5604d813316aa17e40038b830f561a5440b81792b1d2e0e007802c96ab026c09985f9000e551c41ec7ab00ca106434941338266026c00388af16aa20f45c1800d106a31225c1c0070dae1b2c0998b55000e026c4578b83001e066c5eb8ea128fe005c3b1879f2662261a5c1c09b000e1ea40338b4d1bb241e25aac007013622bc00880c11782002c2cc87a908f211ac6ec8dc6915f0d9c90f483d9026205c41e800d000e026c3d483f902ea30a46ec958e907b026c003802d0cde4b7c90f800e8cdf1ea420e86928267026c88080070be2225c098cc491689032e73d8e7d0cdd026e04d80cb0be6001c09986d102624ab407d80bf00d248ec41e878d28d2451a41ec007026204cc065809b017e03ec368923b1c361a2c40885d9273220ec7f6876310da2a2a41dc0691fe9032e003809b02661b443458131115e032c30141ab996a0032065c68b019600347ab40cb8f3209846528e4b0c4e032a099c09b035603ec05f8007026203d403481330db242cc41a883d241504ce409809b035604c407d8811017e2d542f9883b0266100c5c1958e8267026c0d585f310763cac098923b01f602fc0999469000e01a43498699030a390469b806318d2021438b8087205e166c69c4d3788f60f34200902e9077026c0d5813101f6) (q (ReplayFast.packedGroup 6 0x1fca0e4cacb1d1a4e7437c8575139a2bec55b944d15421ccc5379057100a203468282a50602052c0a18287118e41540e44d018bf617e4211c0951dc90fbe21192a307de340444492c925ca1e6c67a835f24994b9644f8880a593227cacf52c18d4e1ab456352a387de108c06e881525462b2458b8b0f0d522c7444d8154a57f2bfc56086ad16c54a8e1f784230b66164460292bf11364a8c28184fd08fe22043ce90fd01ee221295fc81b257d349681f8d24a547226c60285b32b8d108e2118b4d902a3dd23afc3652545108e41184230b7a2d3406e83ef25821d7c5b8c89d16e11d7e9f2882b162227345188acb16322adc5378aa10c921ab42068d8b0d0a1dec3af52c1884616f495fc0dd27992d3621185bd28de2d32956c03903652d3606e83ef16994a8e8c890b30f3a1e6c6b5c0bf2a8d2d3640f888b0ec6139e5888acb16323dc46c5442389ce108c6b58b4d113a0fbc2c9924d01ee22043cd8cf4a49b2274442522d93ee29ba5a6c81b1ad64f941f785930152208c5a680dd10360fbc910c88b0ec62c448cfcacb236a1cca8a2c89d2b3d35ae40f84e710360fbc2c980bf01ba35ac0494f718d421ab45604d6b90561e6c6b544e781ba0fbc7b8881b102a164422d881f29e22cbc273890e9ee3037440d881508460fbc2c88593178202fc87e89d5001a134c48794f089cf1d8c8a2442387de139c40d88890845139e680879d10360fbc2c980a91046139c64ed3e511162d3619f8b4c89cf1e741b3888a884703749bb407980f24dd44de8ac316162bcc5868aff09da1c946c48b5d212e1f2c87287691af90fbe40d88151646340406e8815008e17c42fc83ef253e3a342fd85d909ce2274133850708463692273c8150be20fbc94f81e90b36206c74685d92906084c27343ef903620545918d0101ba205402385f11d1a17ec2fc85d907de141c4f6947f081a1ab46de876316d745f48e243ef903e0fba43cd3e5162227345188acb16322a845378ab7081a1ab43248dbd0ebe1a121f7c3ef103620542f885fb0bf2176406e887904263b9243cce8d10464dd49f28b11139a28c45658b19160e2a845378ab70d5a10346ff8dbd0ebf1de41a443ef903620541f78b228a0f1e7444e82611b490fbe68088150be23a342fd85f90bb203741f7889d06aa37e4441842393da51fc3b1840d0d5a36f21f7c4231ee24cac69d881f104602e468080dd102a011c40d85f10bf617e48358365087244acaa38879193a0fbc2838b6b00b10fbe1e783ef1cf6075caad4423903e17c440a88231a020374023881b0bf2108c2fd906b0872551c43c919f0a0e1d7c0298b6b84b62daa8cfc0571cf6343a3afc5f900b21d7c05c87f30fde165c43e847f05fa08a48044d0f8bf217ec0eb8367172a03046874d6b8f3a35ac75086a113d92dae6d287f310fa55845b5506b90362a22687c2f705ea163ca5c81e083af00340eb93c705e9283e58b8b1d160a1c945074d0181ba206c9bb4a0f95922c5c57c8b1d141e2c3a385cb0714de43ac5294133817a453a071c8030e15037606e80e30b6617c46028b59174a38e407b841f145e324a071c81f01ba1e7c07181331c72220490c81cb1b7e107c6498693145e08dc36a87e101ee0db438d924503a606120e5c1cb0fd71e7c4408e39102a4a7c2de89b31ea622f41af8bd6839738e43cf8b590b261fac07b8bd6826703743cf80e3102a17e42fd883f13e2072c0998c778f3e31dc23d841f192628bc11889ab0fc21c6a63bc1191d1e08cc4d541cb8bf217ec72580dd0f3e27c441f80e3102a069c20f881b002611ec6808c76834f550437440dd903e03740d380e3039616cc40d859108b64884442888b1136467a0e5d06b0b7a072c3b18795102a4ef459192231a1d079e35f8ac0839741ac2de929f01ba069c071888103ce227491681caa493222c86992dea45b069c06e923f01c60e3c916523f80d644021c7c88b071e0dac0bd92a3099e1a5a916c1a711160374071859901ee31341c7cd7306dd079e4458881102a3d4c45e835f071e0e6495184170eb2079a835c0dd034e038c2c8845b1036488444587630f2a45148358c9ea443164420b9220a0d7038c0d380dd102a164440d8f5308b641ac3b187a9228a488444288bd19c248b45648b1d24771ad4582522d94ee1ae453f5223963e1acc58352218b2603dc96f506b8b22222c835835f082e2f5a905cecf050d037640f80dc9e4f2c7c5298d53156d03760d380e301ba1e5436a8881113a206c0e5c82324dd037634e80dd0b7a16cc9de81cb0ec6343e58f8afb1a1e2b2a0e5c815034e03742de85b31ea61a7407193e50b764a7c0f485bf0dee0634440888b117a0d7c1c7839906ee3424258920b08b64ef47938a31163e2bec5658b1909da1dac0e5520b8b7a1d6494f81e7a22a00440f3821102722c8c8fecb1f163205945834f538f56487c6fbc88106ba22f206ec8150dee069c07185910b26116c06e881b27ca3d4c6fb889f20d6467e3b19141a7ca2c7c58c8d6d160d41ae2c98591111603dc1b7817b22822f5a7a9c81b0b2602a490f833f06ba27dc7a940dd834e1644835845b0b26205434e80e30fd6206c6fb88bd228a1d8c445835f01ba0c9a8a2d3bd27ca3c9ea3287070c862c0c5608d0f15e137de37b8f57110a03dc0058df68fd720543d5921f11020d7440d88bc834f) (ReplayFast.packedGroup 6 0x3747ff8b3329d21c32178c0970b7a20540e5c7a71bee222a0a8c069012a030a09bc0250b26025c40a81c9026e02f41c9413781ba00942c98815012e072440f881b0b22428c2398ba516b20bc40e5804b273a2cbc212845307f600ac00680b301ee0164445815103a61d8c09b8d1b82c605cc40f94d285e300942c98815012e07245ac8d6a82af109422740259036009404b94830f4e27c2012c81b0bf617e4772881501ba025c0ab82f1103e206c2fd85f90f4e346c00880131d462a241b58e3d07f60a74a3180249c7b05dc7b180191179346e3b08e9502e2165c378803721462f8c229476180aa014c4f9876108f6539a0b8ce950b2e11ec239806500b205440b892d286eb0aac52b42f1812e1e7c41f881b03a342d454441578bf617e4964809781ba025c2d985f10ace30142c881571bd201ac27c94c70c69055e04b85f10b660374602856702ae14ca04bc823102a3dd440d80dd012e0fdc68d4097903e205471e85bd012e2c8a086c4cf0796453a04bc0971c7a16f40e880dd084e205428d82f0812f38f42de85bb012e03741ba8599214614a408680131d15043671e8529012e0dd42cc90a301ba16f42dd810d002a3a2e23f8e8d2b01043671e8529012e0dd42cc90a301ba16ec08684191d16113c36d803686eb037404b88151c7a16f47a98375017a002c3d48c291d1b1b6c746437581ba38f42c687870a52074404b85bd27ca4ef42dd929f06ea3f5444587631d1a05440ba813703762c6444487089d1b4ef43374e3d812e206c2c8845b03a220548a087631fdd34ee5a78c5300b20434059800e98a701542378063018519c61b38670979756dc8b341d1903e0742386c00f1fa9074640a8f75012e037440a8bcb253e16ec2de85290a5a3794629870d1a760d948938885117a4b1c0eb90a50f6207445a74d3b979616f4544470d8f52142c3864c5386d202fc8594bcb812e20542c88593178202fc40d8de509a62f2c3d88f3b2516221445e92c708de019475a813923f92f2e4578ee48e1b22bc5e5800d1fda114204bc81f012d038e071870c97d70dac14e4097902a3dd42fd85f91036025c7724bcd97d62f3489740979046025c11a87ab01ba206c43f8427102a146c6298c6905e1314e40d8c531a370f3c9a74c53812e1eac06e881b084e205428d82f1102a025c3d58b2f103608d443f82fd0b1e1eac9ba93bd0bf617e475c876310562c443408403079a019475a81390cc20eee14e8a7e812f208c04b85bd0bf617e477280970b7a037440a83bb0a364ef421382f1177619ba178cb2f154229bc13a82f08cdf222438543bb902a0d9c3378882812f20ac2fd85f90bb20374213851b012e0eec804819b0016003493a8ea1002e261c4998e3d0e4a1acc32181650cbe3f245ec83e3126a2624411900a9313190c4c48b788777208c1dd4be387963a8a5ecc493091a18425ddc6db239d27de1b593188777206c04b882b0bb2037421388150a36315c4fb9375077620345becb1915422de453749f79036109c28d90b51bde0eec444cb190c862c1a1ddd34f0776124c246861115f50bc69ba8b19163e2bec17884eb07751e1e20c83cc8c7f0dac14b9319059510fe53586b314c90eee9f2882b269e008440783bb07c624d48fe8b0716fa29ba1fdc6f107df00dc22940978bf617e4aa38823012d0bc658f8b11160e1d9484b40978c7e0d9c04b92c703af346cade409786ce220c31f81d71036037402b83f5012e165c8428d0f05fa0e8411893e0812f0d9c31f805701ba0fd40eb937510364ef41f7858f0182025c1e68d0f00ca0bc41fd870a812f0fd42578055087e025c299463f902a206c1b38445917a220a0ebc81b06ce17ec2fc80dd102a220c45e863f088a11fc96381d6888b22f49de805707ea440cab28065018231a45ca823104520bfc1d08e05036211145348a650c861c2a222cecd04624ef42228533010e0a1c405870a8c7f0fac20c869b079a08c45dd41b18db606c21f7c81b0eb1075e69d81d700c9037640a80dd1ee907263d38f1d0b5503760e483ef0c7e2f8c40f80dc8ddf2b2c6298b0681bb072431f8c050dde037440d80f724411bbe411863f103616cc1f78b590dde1e9c77246ef902a03740e4863f103616cc2c88c050f0e00e41f78ba50dde11cc0548b591102222c44f833f145e48244448fbb1dc92226391876113ee0824106880303661c2a3c3c63f07de16cc5ac92c88c7f208c31f4733974a16442c9847301663584a57463f87de07247468ed701ba2c44565840d0c7e207c1f781c91d1a3b5c06e8b1115961ab44158b0718a2058c1f781c91dae2f64544463f902a0fbc0e48e8d1dae0374588863f1542011c3998ed7159610343568a310f7220ac37c8863236a31440b1822511123b9425891e30f0d22265378889156e341409c93f904be4ab231fc3ef03921e3c0ae863ea33f02f42cc4e8d90363a343b1919f26154bae8da8af0991332245444e8d903620540e48fee8b57206c97541c9902a07247ba45078c9616aa0e4c3ef039220542f880dd0bf617e4746878f008e45f428391c49d1b4c2c96088150be23a34985881b0bb2284e57d8acb163e10342768a13086d4c2e06e881b1621072640a81c91ee94b969508a7ea5930254aa34423a5422c1a0e4c3ef0bf217c406e8815103617ec2ec882308460722951c71d03fa))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x29b45828f950f562eec52840dd86ce017c2fd85f901ba1a740eb40dd804a20ac3d5805f1652084c2ec8a1901ba2b644e28af727522c545598a6b1606058476f943f054a33942018e75031610ac527418b8292272c28f936081bb00942ec8b29143220ac1b387ab110622f402f818b07260fd42d380dd156229a4580850f0a76100c1fb8a4d08571b6c89443f7854a052412689cb0326147c0b194070cc5037601285d9072620ac1b387ab0bf617e406e8b83107a31a411890510d2d037601285d90726037468a90b914c903761b387ab11060f3c1b3885501ba19c42208d0e87eb025c1cdc50f0db605e429d84030d2d0e4e4158427135a2b5c52f8ad30c863454872816502863f2403f418b86ce017c2fd85f90316075e5c18f211079069e5c681648317017c3d58367110622f40128b2920ee0f3c2ec86db012e184426e80dd83ae21441c9409795ea2bc45318f95148d017e01285d900be025c76080dd27724e7c9d6934b060209d488d819c812f00942ec80970b36062c40c8b748317350c0c5869d1ae6327a0c5c82b165241dc08b8a190c223ca40c583f5228e0e6c32181a687eb2b1c215816087371c948a341a7840636240d38a5c84072b1c66d8b02834f451c868866083174fa456c40978bf21eac02f8097117a4f94441833f046e1a6c20f83cb0b2e030e054922c812f017c04b820310fa20642fc85fb034e107c1e580130b2e030c8bb8e1710c1025e40c8d730f56009459485d90d2a1a4c0c1840326aa3b146f0818b012d080e40c85f90bf6392c3d5805f004a2ca42ec86f702f21a6c201841f1eb206b497693550736062e0c58a7f0e4a05820f2c20303c90e6e37b869d165208fc0d692ed150e37bc5988dc714fe29cc3368c351d260c0453c82870a3e357a02fc5fb0bf20d9c02f87ab1d720a74a7840dda5822b0c35f8b0c80bf0d9c44188bd03ae017c06e41d7970a162c5db40dd917a075c45e8ea706ce009459485d90b1e214440c80dd141e2cbc25783cf273e4d2c64b8079033a34544f08ac680bf017c1b38883117a0fc442a82f4812f025c5648af924f62ad204bca7914ea3c7c6638dd902c9017e1b3844506ce220c753809700be0e4e06e84af0b1e075e42a8b94833b2b6455d8b5115a9045eac48ad081bb4b0c0eb409786ce2144441402581ba009404b85f1113655da04bc025022e1e3c04b881b033a318c445419d822e205406e802502e206741c9881b0f1e4a7c2df8d6107363e6c3f1439b89f611e49514393822e025c012878f0e6606745ac81d390363b920cec117012e00943c781d2812f045c2fc85fb012e00940ce878f16d50676012889d23dd025e411881b0bf617e477280971036045c099cf631511025e2fd85f910fa025c51594ac822f208c08b802510362dc406e819d07ea0fac1fb8117004a206c1c9843b28361e743cd85910b3216fca40926f02660e6c8fc906b02e60a7221dc3931036045c295888a872703740ce83eb022e009421d941b0f3a1e6c2c88599080a4a7c05f875f28e9067608b80250726142c0ce889d0a5a1e6c29885bf0b7647346844531804a1e6c2c9924d01ee33d2296c02506e32274440419d903e0672099c1331a1106760ce929f03d2166c2858117004a206c40a852d11161e545918371139a28c457d8b07154229bc55b8b111aae0aac1a095a10bc2342c5c4452d8a16206c295c33f06e114a60bd92a6833b142c012881b066a0e4c08b881501ba16442c9906b0a521e6c67a80bd01ee221414e82970f9e1f741658173033a454469d4529822e164c28580a910363272285c117004a451401281170a164a7c3af906a8a170e4c08b881b0b22164c5e080bf21fa10ec37a84d300ae39ec0068da103c2429221dc1171036024a1c9c117004a1e740e9c81b0393222c0bec36b151105c6369804682af060c03e4151a1d628ea08bc823022d04de1b5817d0539045e2fd85f910363b94012879d022e025e83588150c7d020e12f94cc804b025c01285f10b661644239881501ba207c6028b590ace04dc05b93bf010602f42999481079e1e9c21d888b0e460dac0b8815725ca2a0209bc823012e00942f88c0501ba207c40d85b316b22e9409b88150ace05447f8806324c203c40e98e390c722cbc9ce889f11161d8ca6a82cb29e5054600689d4826f01a43d3876102a100960128097102a04dc1c9852d03922d64a4a8592887739c4a6d9244872704dc06e802507ea0fdc04b85f90bf6002c3d3881b0a6253b44f942f18d76293a0b8ca2f25be3f0c34d413781ba00941fa83eb07ee025c40a813702e22cbc1c9881b0a5a14ac0e48ee529d2018c178926100962c8c0e9888b10561d8c81c80371a36538a1c9cfff07f50bc6a7c924482e303741fa83eb07ee025c3f58e390f3e2d6493092df1f860e9a09bc0dd004a0fac1fb8097102a17e42fd8137103614b42958d0129061e9c3b081710de200dc81c4157963a2c146ea8b0e826f17ec2fc879f074e20fc4fa843b1965009604b8025026e1fac2de85bb253e037417885290726004c6b5804b0b561e9428581568b57025c40a85ab111626cc1af800a872704dc2948097004a1fac2dd85bd05e20e4c02580dd07f6142c2278403102a207c94f939d084a56a43b18b329ad73ffca74800a96672cbc386cb110d02190458343fb80d611e488a4393812e) (ReplayFast.packedGroup 6 0x17645948add1842411450c8afb0806011c1098b1914de2adc58891af082606c45838a890bf20d9c09b80cb053a019411883ed18ce0bf20d8c6a11a3233945c4416184ee2dda023c161008e009440e815f036107467b88ac30d722bfa0b0c047004a207456e404782be4e740128b29042617640b08ec110f2017c0af80470f3a17e44478da5045a269a0b0c05f004a3d940af836702c206c659485d92aa905c60bb8d0682c34e7456d93a715aa2aec356840d07761a120afc05f02be1b243ce869503064d5401285f90bf61ba42018b290bb240920afc15f103a07420afc05f0bf200940b08171196a20f4065815f216a14ac6f78a7314fe06c455a8ab110960796321937e83634d540d88b171ae229a20d8c84b0c863b4a0afccb50f3a097c0bc842b02be06cc0d882c508860dac04181e50fe5057e3ce898d02be08f4106887d0fe10ae659493a10a75032e009802506ce03044d380cb17290586012805f02c20ae429585bf06d6269c606882b0a1e22245be45bf804a14ac2c78def1bc216fc5828a65250e2ab22dfc84b0c864dfc543458f953e2a6c54b852d951e504c321920c8a572b6c5538a9115a6297c1facd2314850ae61b389a72b1d058636a8d7280bf009402f80070136204c15c802500be026c40983f5000e205c295869d02c21eac2c7452b952e058435b8a3c87eb017c40980250136001c1fa82b995662a7415c8b0314d605844f78a4e85730ae454243f580be0fd4558802501362a6c0038161149a14ac53482b9150514ae126830105420e0458c833f111a4b321fac05f004a001c04d83f50a56205c02f452b8f5614ac36b852d02c2163e917858e8b573e54556458f94ea29fc52b89ef147514c64468a888a5b296454b86430e4a058489b86608a5714ac446906108c514ae5658cc7160d118e53b8cc714fd11566638a9687eb009402f809b000e2a441fa8a7905730ae497643f58f560fd4365845487eb297c55383f515a511569178a7887eb27bc52181618db235ca02fc161294a017a0b0c05f104205820fdc50f04260dac14b829d13ee0a7c0b1848929622abc52591a51aae041c12681930b4e3824a7d81f51b4d06762878c2107e9058601285d902c22cbc594939d00be09f410985f900f20674822840303f62a0c1b592f30de215bc01b84a283f7017c0fd881d163d0fd642581df101d07ee0b08b2f273a07ec57f848902c62fac53f41fb82c22cbc0128b290bb2017c13e939d033a41142018c210a1e084c03c93750aea34643928d15079e0f640fd83f513ee1bc42b7803708a90fd6539884b101e09e40018a8112a6118c73341fb80be17ec2fc8367103a0fd20cecad115ae2a9c56c8ad515a61c940b28d150eca1224a688d530f8a360449f824b03f501e650c8117273e325c03c934b17fa067482291a51a324dcc39287650912354c3e28d8104962dca0b0c161216a2a1a285cb17163a2c146638ada82c3017c0b0852b0a162084581450b8d76293c2858a848a571b043598821149229fc285c36b1c4505860b090b5150505860b090b51509058685a8a7500be03740128b290bb22864410816087ef1024a954161a16a20ac82284030f5605848d28d3f07ee10ac53f81651a2a34641ec89e7216a28ea1fbcac102ca345468c83d913ce29dc52081831801058685a8a7c81bb00947a6918714f1017e06e805f162e2be45368ab5004a2b6c2ec91af27464e0202fc0dd00be109c01285d90aea05841fb8819163d0fde01280dd273a0fdc222852b16721a9c285452b87ee0374012939d088a14ac5348eef14ce30740b18beb14ad14ae2958ab125aa2a6a295c50f273a142c324848916f2058c5f58a728a172abc96a8a98888b2a9c52f8b3523162a4221dc50f101e016c47543f7804a03742ba85d900be109c1fb8160881f2abc2448163053a29d21fbc3670bf617e440c83f5917a4a6454443bb82c60a7453c4161a73a2ca41098b2f0736058459b8a9c82c328649ba816114be29a44cc8a631dde468c52d8a6714ca228c3418f87144e46941258d8116ed058650c937502c22b5c4e08af515622c045858a9b14524ecc15282750c41058650c937502c20eec4838a968777059468a850f259650fc5c6439ba6ea084c1b3839b15b2271457b93a9162a29ac5818b0d27663b7c5f48ce51bb50e6e50c839b14be29a44cc8a631dde296c5338a6511463e1c6de91a5082635f21cdc39b15ae2bd45808b0b2766143c822940b08263b7cacb439b94324dd40b0839b15fe12240b183ba8737059468a839327662e321c9c50f1a2a0f6468c8af316962e5c5f48f17212e2d9c277416195a22b4c56a8d150eca538206ec02501ba0584a278a6c82c303743d5805f004a2ca42fd85f90bb220ac0b086cd24f2060c37484032049058641587ab02c210fc1cd93a907262c521cdc69d0d661b048e78a4882c320ac0b093a9162a29ac1c9cb03153a075e3218b7882c317645948a1910561eac0b083f503ae29a452c8a650a1e212c321880f216a37ba0ebc82b0426075c4e08b01153628a428793b3208a050c0a58edf11b22e1c2078b4083af20ac109839b1d9e062c4dc8a97155a29248d78f3d1f26412c3b490ac831720ac32181651f2a44dc80d8b7882c3084c4d68ad115ae2a9c52f8ad30726339485d40dd8f56017c1b38883117a206406e8b17163a)) (q (ReplayFast.packedGroup 6 0x1c946c08e2102d901e6610821314422c2c5798a9915fe212c68a87251502441c0fd87630259017e2988013004a2ca4023809500f22be458b805f14da20642fcc50f0bf1017e18f805e8bf350fc9c0439b919e2d0449f93c30a5e1824a808f6a87270e4c6a94079903201e21c9d0ad0e52412a03cc53106ce02541bb850f00264e740128b29042601a40368575165e4dd461085f90ec63ae411a91f100f20e6c5f48621053a0e4a310c50f144a2bd458a8b0125ce29a21c9d3751842143c1cd8b6317d20e4c542850f18423f7c5a08a7f2846295a1c9d37515ee0e4c578439b94422c2c57f8d19073517e61b385bf808e222a1cdcb0b15e62bfc53385e119ca4ecc5c44079842601e4213839a8b131e745b04531804a3d34012804700d201b453c9297220d0d263b2884b1b1a289c68681c521790b66851932280bf2f2c3388b848027011c90f91cb06d629d401287ab008e487c11b8069115e004c02f836b1b862ca416c8349150e178403687ab046e4b3c287836b067e472c1098a8514e626745008a7f16823b7c96e8443a21a10ee8e98d7d170e0c0c1c0415f86062e1a009c01302be1a6a1a4c05f008e0094594850f243e0dac9aa82370f562f9434d42d9808e487c1b58a7c82bf0f2c88a405f808e057c90f40478bf217ec0238ee5102217ec2fc80471dca011c2fc85fb1bda28ac012947d00be551c93a881d20164ec45f789d8857315bc251417990323a8209fc81d201503768058c0126bd017e2fd942a808f011c02f813f004a001c06e89ab0f4e060c41a8694827f011c02f8025000e037429889aa81bb009400387a70bf617e411b823325be324c39086d723a1017e2ec8047004a2ca402f813301ba4e7404a8ec102f204fc15c850f0f4e45f41098b1f14622c444e68aa10d4e284c21390450826104462e8c4514de294c13a943f05523da41a4880f0312169c7fb8fbd05b24d721a4d04508221904326953c857304cc57d4179808e009402f813315b90376023805f02662c8c06e882b008e009459487a70bb204fc828902a827f011c02f8a890267224c8f7405f827e2adc01285d9008e0254594805f273a3b0409f81331512032c5888aa10f72411420882b90d422c1c41081788573009450c8c210a1e0dac57d91a50df205e4979882114a60a7458382af02c63b7c0378f5513a505e69a18a6e826722f4099413f808e1f5402f813f02c32064597413f82f2011c04a802500be3b049ce8b290426176450c834906d620740b082b9155626945578a5b0a1e4114209827508862d0485e8d6f1aea04fc7b542b9808e0d2440e80250bb20254760904506d6009450c809518420ae49a08413088610ec295ca6b0cd650d2221c29f20e63b3a21dd1a504262d046ab81070b4e3dac6be8303070d0ae6a12958a82c3011c0128b2900be4e740bc881d0bb202547608a190df2084c431857527422a544d08a9d151a2a6415c8a59234a104c2088819152e1904a058edf02c210ea1a4ca75004a011c04a8ec114e620746f7928714ad05e60238095004a017c760939d16522b6456a8b3502f1077e2b78e8682f30094109809515222a9c40e8179142226b452f8d05217a050c8144179942226b42ec8dbd0a761dbc40288090d0a0d240abc81d14bd017e0128b29008e1e9c2fd85f900be05e45438157030631dc34a4179808e077c20185d9105641140bc41df8f4e17ec2fc8f6f1d5631da0bcc7d50195017e02380251652176402f88bd1ec626ac9aa82371926100c8228adc80bf077c58e8047012a2a7c55a87a70bf22a1c7b181830d36162402f8b0502f2500c5284179808e060c3d3869b0806009456d8af91d3205e499386db160a36c456441df81ba20ac0238025165217640ef823720a2324a0efc047004a2ca44d5804710561e9c2ec90450806324c11888510e35057e1b580a1804a29e202fc74124f20ff420f4047804a011c02f80071132472202fc047004a017c0508ec103be2c8a050c04706ba057c4d380a082bf017c9ce804706ba057c58f8b1908561a9c588442b96223de4244415f808e017c2ec8213004a2ca49ce815f08562864822850f18422a0c023805f0856077c40c9375273a084c162442b91260d742fd85f925310b16539884b101e09e485e8a8083bf224c1ae831905ea08d4441415f86ee00945688ad715b22b5459a896f0eca2b4c39281651a2a1f1424494d103de063c49e824e8197009456e405f808e472c591805f004a011c8e585d916521eac41590450806514a02fc025008e472c56e4047804a017c3ce8047000e48cca45404782be00940238ec1273a2ca42ec80cb15ba4f948228b1114322c64610850f0c92203c10981df154106c65888b190c922df2065c05f0f3a223c5958a83004a176402f8b2902be4e740238ec1111e2074065850f0bf617e450c823d0c920b141dd881903610eee5468b7914b506c682284130a1e308410981b1263a295a0d8d1a50c922de40d88a96858b298c5bc8a94847b299c54c813784ea212c40c933e81971ee44d68ad115ae2a9c56a8a9114be40a415283011a0a1a844f78ce51312246c33d404780be3d94591802500be3d940af939d16521764023882106ce2b74610904504262c6455b8b1115f62c1c8d284130d42346454489f7052e0a74529829f02c601bc6ed404782be4e7402f8f65004a) (ReplayFast.packedGroup 6 0x4dfc8d2864f0735178622192d514c9110e4258643178e0b6c9bf440f90962bc42878643178e0b6c407440794222b4456b8ad30886212c3598d15068235b484b8f8707721394276840683932a449d08a951342281454d8a970d661c9468c90970dca1f142728e231afa50fc52c417d804a2ca402f810d008e370c3d4888b067e103c221817d0392311c298858fa2762932298c40508c644ec5244463a21a308442591d30c86059468a8d1926fe458c4a541c9a3a62bd408b8af1221a142c35981651a2a34647f98a4682fb2ca48e984b1105607240be89c1160229a4514910d028609d48b2947b048a3ef20bec4b11056143c610846302fa2992285c17b2629118e8e9882b28f62de4122864f0ca22d0a0e4caf50392298a221c9ad15a22b5c56986b30e4a05948b18f1b14be311c521824d1c42375c889876b2095103e594882b15222a5454d817d152d1026415947d1456002c0cd800f001a49d4750812d0a1e3084600895d130e25e40b28d15053a3b7c1268ef3027a0f6419f911316ed100639482490f890e4e12686c1067e0d04167888b070e1d8c082839280bf20640238dc3150a017c543418b8bc2411202fc025021a011c6e18a79150629d496e805f04fa15d40c5876314fe1acc39281651a2a425c7ef8a7d0f8a388427281ef048a23a4467890312a60534897811f01c5062e0128b2926aa011c4458a7f067e29f40bec16522c61acc39291bb1a32474c287910d03f62e1c3b58cdf1681017e01293551bde2cc46178a7900be1d8c52b8a8303163ddc0be91650801062e556818b151910060e484010d6629fa200ca7f03f71c9484b91b30f89072654a8af10317143c0eb417d94fa29fc3598a830e4a425c67287c50432412a096c00b001e003493a8ea12016143c0eb898680bf009453c8013008e15d4445833f06de017c0968a7514ae29fc96a818b153504b636d923e80bf2ca453c81c9022e04b452b805f031a3c8c2c7412d825a2ac202fcb3123a6017c54d896516022b14287947b08123b7c12281fa80bf2cc46f78f7723a64594617805f02fa212ca3d83011a0a0914171904b038a3ef4057876911f2425c8ac410d808e004c086919106ca1ea4aa380bf1ba63fd2086c819021a0da4009840f008e370c5428a87103a011c08683690802110c0128b29002629e453f84631506370c13888810e4a059468a8139079e142c3218bc10182166c42c859905f6116c0dd870f100a2cfc291450b88362d3c34d8135110221444298855042216449368f6688c70da49e3800b001e402c9af8f95130d110e00986db185110060868369008e370c00984010ec61ea4162c00b0589100640e80471b862a1401280471b8610042858ac88803009400980471b86043453c8b29022e10040e48de114ea29fc3218725198e4634520440183922cc4012833f1b8610042c9859b20ee110c53f445588c62a0a221c3df158a2a945068a5d221a069a200c369018210042218ffc88032204200806702ea1a6c26788530b21100601291e908021fa2221c369278e003c947947f130e0f7c68a42f1880a2c741788b02880b3a248278a50821b2064202804711161ea43b182cd1b86009400988630aea103c05f85930b3230948a7810d0b362e141da81e903962a14213935516521a7436d90770dc6398c28780210a46025c7ef905f0886023c02288d9127e2dfc1f281431f8a05944764443a3461b72207c7a92a8d1016023888b0f521d8c6e18819008e10140098025058a02fc2c9859b081e10ae0e48b1d16061ae456341c9839248ec564440f965241dc6768ad924d22c0a1a4cac907be2c1219bcad116a62bc2162c19b001e0034a3f8ea1130e4cc400b4013804a004c0038047013601a43d5921f11020dac1ae88352491079e54885551529072e19b90a324a9072635981e682fb017c425812d283e29746638a64825b2a946638aac80bf1154547401380262c8c009804700be1e740e4405f808e004c0e580250026017c0968b29273a2b74588821316322c7c03c8aa0825b011c1b3812d0f3a222a099cc21221623640fc81f50cc104b6009805f025a2c443538b1e825b004c02f809506ce4e7458c842b163d017e009804702fa487a009c819008e162409680251652004c9ce8531081e011c2c48b2f00be0b143d38133220e29d2162c04706924dd428780251d8230841098047088618843b28d8d09123f7c0ce8aad1b3e0b12310caaf1b3e2a02221caab1b3e29f2207c0470026162402f939d012a0d9c2218aaf156a2acc55886a7081d110e1b3890486932ac46cf8a82833b3f7c0b287251a3204743e2818f03de093c46d891d276624040a6412d80d201b4096405f9032017a03cc6a70c921d946c68fdf0339017e02380790f4e441c542804700f21e9c8838a010426009459480130a62017c0238ec1165e01e43d3910714fa2a042878377069217845398a7f1dbe222c19f92dd03f50d2610980251652004c9ce8531008e1e9c8838a7d0a1e3084025853b234a100c2098a7f2992190476f8b411afa2e1c398865f0f960f3c26e925483f730842218b4080f301a4036804700f204b60968a8480f3011c03c806900da2a0c096d10706d64a5a03cc5310a1e0094594801300be3b0459793750aea011c9ce837700f22fa461082130eca12247ef805b119e24344a98349152e))) (q (q (ReplayFast.packedGroup 6 0x3fd40c08e04838320ac444880e83632dfc46388d911f207041838f8c833b0a1c144830722b505863ca83708187017c5918079008e15d4009805f004a032c061816115422adc0ce823d0f36222c19f84b116322c44324850f15f64f944158b290362203c13c82830b4e16a4410850f0c9220ac407827916f22adc4e68a31160e1a840fd82570846198c3969450850727345188d4b04ae2084583425787b2000c45f8953168244bc0e1877b16bd08f62ba80470026017c01280790196030c0b08aa1156e0674772836d110a222c3ed87630a1e012c4158b29036215bc11e83cf1bd2390c6a5423d90422c64588864910562c1c27386a11886113a0cecb191622192428789cd146220ac58f890f0f621d9435384b1183a289c16a40c38196017c0b093e500f200945948013008e06743ca823d11160cfc1b68ee504ae20840618eb284af2adc11e8013008e1e54445836d1dca0ac4258833f16322a8457d89cd14624f944448b0704ae166c1418a531de63dac8338dba8507222c1b6838f16ad095e55b8aa115f62734518850f26fe09e476f8d4b221a0f7c1ec8acb16fe142c46c8ef314a508f657d8a310a1e1a7436986c90daa2b2c4448b0714a6483476f83df288e279c0198d26833b22f44878c490ae5032e02f80ca82c301e402f8013008e46441b28885117a1e6ca0a9546826f02fc5d740799512017e009804700f2224c6cf813700be2a14440888506be2e3c67a405f804a004c594805f273a011c03c8d9f1032224c3dc8257165e04dc76091c509620ddc2ba816115061ee43b2848914fa29e4610957514fe234c0ce416195aa0e4c54c41379126567a03cc137004a01e402f804726b620745368adb1652206458b85f915f104de03c8013008e04dc0b08b15235a2e3c1b68d7f262e002c4c3416180be4e7403c8137004a011c11e8b8f02c22a7440e8b3683f7143c4258649101e09e41578ef3221a4ce47d54161826e01e4023805f273a08f45c781fb23221d8c0b083651f02307211ec1fb0c9200940238013047a143c14182b9103a4da48d6836d16f249d215cc17d1f690a0e8c88365235a1ec211ecad9235a2e3c1b6947c83f7004c023802515aa2c2c141850f103a08f209bc05f008e07ec0258079273a009459480130aea04dc35382b90962110c204850f184211145588a09151a19243b28c7d1096289c4078279118e000c5bf894d127e3c5c68693c3038254dca2385a711b111160128b2900be4e7403c81fb026e011c009804b057210242228a9b103a4ec453444458aea12c461086a70a1e19243b284891fbe289c0b182d5088a20843dc8a970e4a300437244458aea12c428786a7184219243b284891fbe289c16a844514b10b56425880f04f23b5416a44458aea009425884430d4e1d9451383bb1fbe192461093b3080e1c9c9c94409804a017c9ce81fb0f72207422242d5909609e445f80031212254c68681c305aa1022221c6a715a226d454a8af5172e2aac287884b0c92203c13c8489144e22fc001890912a634340e182d505b6102679f816c85731ee43d8888b06da35fc98b800b1fda00bc4c38c7d0572261209bc02515aa143c54c813720990e4e585884b0a1e28844de8aff267e345413c83d90006231c4a98f170ed623a209bc137161507ee0128b2900be4e7403c80130f72011c8c8881d072607ec3b186a7144e3f7c3d884b108122b5c53488192766143c4e086a726ea2c04a058edf2725102602f939d00f20d9440e81fb0d4e3e04244439383f61a9c1b28f81296107ee02391910ec6009456a8af316162abc53381fb0f7205820fdd3b3137a0eec0fd881915fd01e65438a8300be028403c8a8114e6192440e884b1bde4dfa03cc0790026011c542888f2a662e3c8e24283961a223ca998b8f13d901e603c8a828317104c0c5407980be4e740128b290aea0a0c53c83930a1e308454087650c92289c5f48a731096203c13c88c7129a34340e180788777092c39487c48507207453a805f05060e4e3538a808507017c5988047273a009459480a1059a004c431839309620eec141910d1fbe12c46108a810c92289c20387270e524e4a141cfdf150212241118282880f3f7c61087c50f86443c6be43bb80be3e421cdc6fb26fd0e4e3dc87b1238a04361b4888a80bf004c023805f1126367c4428c491979017e0238dc3004a043402f8ad9163a2a7440e852a82fb0db46bf931727ed017e02f810d004a2ca40be8b171032009456d8a9f156a2be451689c9008e004c582839314da311c2028a5107363ff425887a92526101c15683ba880f1c943b58d52877709342878edf1682444c21d439b8e4a0db444587631aa50e4e54f8025288905f602f810d004a05f45558ab110322a9c2878a0910562ab4359864302ca0eec68a8d19188e0f6451f89e70b52022c665417d903205f20e4c17b264d05f6158802500be04340238dc31652004c2ba817d08120db444587630392101c1c9839b15ea4b545348e230b1d0e6e8e9884b0736110c3598d15212e35b45e384e5225e070c7ed444386da103c5328e230a61103e13a83011dc10e6e57886b308c50e4e1b6888b0ec60d041c989c115ea2c0496a8a691c46293486c8e210e62412c082910b241d0e4e415888b0ec6103c2f08e23080a3f7c42583411842110c52490ad080245a41c984e52096) (ReplayFast.packedGroup 6 0x4c2f8802505aa0dc428e90e710322074096947c86e30cd40ce9547002617c42db8bbf22210b5619a8013222206742f88f5705aa33d219ac0130be2221416cc5b724c10b567ab819d17b90706009889b113e22440e082c5963e2c6458887650d4e19244e68a31004a2b7455b882b0aea143c02f841308221a0c16282d515410b1658f8b1916221d94324882b0d4e1a0c141c1631a0e2a220e0c2830026224455093e511362c7c44f8ab715120b143b1887b038209d45378e2314a61b046a982b990424ef20e0c02515ba143c58f8b1903820b6452982af0d822734518802515ba4dfc32786511aa6100439382b885b3388c9438a6e8573420415c42c5802617c40128add019a2a245508b1f16322adc445833f058a488c5838463053e0abc9718a52858b004c2f8888b067e2a840e48a531e460ae64108a6e8507067405e8013112217c41b291910f5246e2138cf77116d072e00985f1222208ec442419d802617c40ce81cb151201b42b9910684af1eac44041cb802617c488885890f5614720cec0130be202f4883823917d502f600988911511012e2fd8df0808f1e7459540138096204c012804b0136004c0238007017a38e43cf8881113206745b482572192072c36b86950b2642c4a658b470e35095e06184791cd61f3473e41cb804a012c0238007017a1e7c440809b1c7248640e5841f106a1a4a05ec04b102602f20e5c0250136001c7ab889921a502f60ce81cb008e02f46318884817b095c43d80bd033a012c44a81cb004a001c0239079218a09c40358283247a453a141c4191812476a138c19d151102f612b887b0096225405e828283bf0f2c20f40bd804a067402390790096072c795806b0136001c00981df017a453c2cc859308de498c2eb40bd8eb202f40598c191ba60cd403183cd18a60164604827083bf012c012819d000e1a447b981df05350a0e0258895033a4ef412b87631845095e02581cb008e222c1b6806b004a001c86a91008397072c02580250136001c0098047189207ee007800d04ad072e0e5804b004a001c009887b03f61b5c61442578016453c12b911484e309c482d42578016314c23f41fb804a012c04d819d0026072c44c836f102e077c0ce804b004a001c971958e83bf0afcac741cb809600940038013008e221444588950ec61ea4162800b001e003436b802c833b204402540a18e9e1fca03cc6c90d25017e41586808097011c012805f00f2012c57c8ec10f3e22040ce8479136602843908b1d168e1a6c201841b1592009456d8db12571067602f8079008e00940258ec10026030c543410da8821482050c479176226cc7478b470d29012e023805f00f2012c3d2919908f226cc390924300220fea025c025014201e402f8013008e04340e580c304ae0d6c0fd888b0ec62ca456e804b16222bec5508ee5163e1a9c0ef88210339077e415864d20da1a0c529816327a906762878a6f287e09d435389cd146219540c485a729ba0aac046911b1aea0f3c0ce8307027238d47ce410d814201e402f80250026011c0e580c304ae0d6c0fd888b0ec62c4456e804b0a1e2ca4597882b1dca2c1c3868db32436100c0b1810d27aa077a12bc0470026017c0e580a100f2095c90c8d7f06da0e5212bc88b22be22120fdc89d29dd072e0508a8882fb04d40c241338b3635ba050c05f01421e94023847920822202050c81900be01e405081330ec6011c00980c31b3e3b5c415802516522cbc0e5850f184207ec19f817d06da3f7c40e9275033627b44ec8ea124b2062c76f93b31afa51ea0fdc05f008e3b5c00980a101862cbc0e58079026607ec12b8a971b3e2ab440e840f14c9095e3b1823d90563f1a0fdc0470026030c6cf881d15324d0455741cb804a017c0238ed7002602840618b2f00f204cc3b1882b28fa2b54569836d1f8d04ce02380130186012c76b8025111648640be8d7f06da109400589ed222a20640cd800b28fa3fb44bf82d9210e51fa061ce390f3e0db45eb40a19032011c00980a1197a2412050c05f008e3b5c061879f165e004c0128b2900f202840258763105629d453e8a0115022a1453991c514fe062c8da921b0c8229dc340840302660d0446992dd0e62143c76f8641144e20ac0c58c21221a4e4a099c047004a2ca402f850f021a29f453f8edf150a28046108b4111d22304485813303960abc0fd41cb804a05b40e5811b233e018a0fdc24d1c420e1c3988105170d04365d289eb0b3636aa061c5bf008e43e4009807906de2204429926080f3017c009804700f2030c065c3652332568caa340c380f2017c02380c30f4a36fc6f240c381860da400991c4818701e4023805f2b46004c92f407980be004c023807906ca466472c93472a8e2e1423980bf0b2901e602f80790f4a004ca358047002622148e294e5017e51a403195832aa24e5203cc047021a017c0098881238a11e45ab958310ae075438e405f80f2017c5914079818601e40658047193222741ad805f17de2c44023888b02c61d8c0d8c82b1632307c58f41618d062c4209bc82b18f1032e065804701860584012805f002615d457d8b19163e01e41ad8c99121e1d8c3d48ee5026e4f9455081b114de0ad471182950ade00dc3468691094620845659331160d06c658c89cd146209d49bf864f0ca23eb49d985a7036104de1ad80bf026e)) (q (ReplayFast.packedGroup 6 0x1abc005800f001a275440e900b05521d84982882b108e09d440d881913b625fc320959a8fb71f3c4eb47d5901609dc4638ee911d21e0c34147cf869e0a723d9c567216d1d86772800f001a002c061897f0c821d3c7fe8013142e00b49af86af1056206c40e89db20160aa44e18149013221343b0433590922f82061c00d001e002c8ca402d9dca003c006800b137e00b4982874f1ffa00644ec818d001e003400589d72a8e25b419a80c28ec3551c4b6475f83ee33ea255c5150bd23b2429d83bf08c900b60168ee4836f003c006800b145650420d4c10100b900b6007800d1456002c4eb8bf9001a002c00781b7002e01440cd874f1ffa0064415802f145600b48a682c50d3627b43b6886f108a259c06ec00d001e002c0178a2b0d3627b43b68672805b0034005800f036e275c028819b0e9e3ff400c89d910c620ac51587630f661ed46d481b310de25b42ec8845005a259c14e92e30b6e4a340d681a901ba2144a2f92e0836f01440cd874f1ffa00644ec88631056003c0068a2b0016229ca0881b70ebe1d8c3db8da9036621bc255896d0bb221144b385b701b91d7e028819b0e9e3ff400c89d910c606dc4f68cd9058a1cec40e900b054a1d7c65b8a168ebf229c2db802710c21fc417f90ec89571d3c7fe89d91056003c006800b1b5206cc437896d0bb2211425589668ce71d3c7fe89d91056003c006800b1b5206cc4b685d90dea5082255ce59284106de3a78ffd10560034007800b005e28ac3b086d5058a1a5c3b18db480a312ac42182c500160034007884512ce06dc433874f10c600644ec85e31dca1d8c37d802f1456275c34d89ed004e1db405e873b2a9e0a7c083838500a2185a255c74f1ffa20ac2f1800f001a002c515941110e106de2f181b38e9e3ff4415800f001a28ac005941110e900668e281b303360064982800f001a002ca88834f067e40ec4b64019945600620d9ca2b0366006498241b3801e0034005802b145612ac3af8269036e06cca3f874f095627b437d838f202a285a255d30d238906ce006800f001600bc0158a2b0366463c3af41b384d222cc28286eb0366115c22987f90ace19cc255475f93da218c007800d0016005c3da87cf058a1d7c422884713aa259c4b688ab24d60c644db88608ebf1d3c7fe876d001e0034005875f17451f3e007800d00161d7c66c47cd84d21bac71444ab89560ffa3b0c6d521bd1d7e19f9511238906de0db82bb2389006600c91c48eb321142f491c08e9f0034007800b23511cce2b5874e8df71ccc40a800d001e002c37d474f8dce42da399c5511ff91c3e28284508df715144ed46f580a6075494846f18a2e193c40743a586320e9443046e59102220c2fa8f448dc71ca4838467b8116148a338c4ed0d6e3e22336c76d1b2919ae31a863d01ce044a31fc45f0ef21c1a1e4d1d901da12a41e48e1900b118860098a7b15522ba4573878f22f9180e2f185db0bff2a2c0098a7a82bf0c140af45fb964e177c57645f983020a622f8c50f15a11786a8b85d7802614aa2dfca7f0b1f190c541458985f60bd407b91528a63140cac8452b8a1e38aa28ec22f1949142e9418b2724ba21b2273c1770031128e8598f1105ed11fe421884515cd11be4f58d472b51118e3979212888b0234a8a41efa7b22c92081c5a10205063e5e987c51b0207bc0c7945088872b4c571859d15e1108e5768afb0b3a2b7220fcfc5081f0a2c5bf830d11b11026a938ade87f7313459d835917310e5620c83ed08a50e4e2ff80130c050e3e009802685ab176c16a437184820d046dd42d58a8638049948611079e265a12bc4cd09b218f20fdcb8d0a49072e8858286825b12cc38340958a862a9a025c8431b29009656f91c71611004e04a80130be2225c01280071eae095c04d9401025a012c0fd412da96e025609680950396004c3d291111645072e04a81cb002617c40968881110a1e9c7fe836d150d072e16a8095825a004c2f880951ea2072a16cc73f1d021fc2104c209041e0eba0e5c12d012a072c00985f11911072e00985f1222216dc0e5888501ba0b64005837113b244548d0871326110dc600985f1004a16dc40e81cb174a221406e82d924ea51f4005800d20160cd64e1928685b30b6400940dd936e4a344304095825a025406e801311222a841b8827506690dc601280131122227c06e8ab715422b74a49833594de208400988910be233243d2889b1261037623c87a5002617c45e494210b3256a499740958026224444d8095163d02f600791de812b004c448889f156e04b404a80bc818728ac06e4095804a004c2f88891012a2a8406580c31622033456e8ee526420dc4405833486e31a9c1b843358ec61a9c5138641160e208453782a5033a0cd21b8c01326421d8c1b6882b22fd0cd63b186a7139a28c4320864d160e20845378301050a420412581f70f890676887819d0f85032e3d39106818738e41b580c2812b004c2f880950195067624a84970a5d055688784ee825b0cd400985f1025a06740aa8b1c833b04b40ce83350f722c8c7ab80130be214720cec12d033a3ff419a804b150d0cd609682d58026224459141fb802617c40fd42c986ca2212162c00f001600344c341c191c6381c3e1412d833a070409682d5002617c4544900100960b2416242d5802617c47ab8fdd110104b619a882b033a) (q (ReplayFast.packedGroup 6 0x1e7c6e780fb072606dc67984d51a812e0e40d8a78888b0f7c2224b7d8b96300a2e9c05700a6174c2254b75a6ea2cfc4074b7384ce4bea5b8c06b00d21eda4d3d0e7134e011c1624b6b947a09d451c4b6995520d0c5494b67810a018a4d3c9a70bee46b25accfe714c92d5e44180fb11012d4e51f800915492d46551827514e12cfe96c8a9b109a2b9a59cca0500b52cde52e8cc714bd2cd625e8f8b038d2cce442835f00152cc60238a1092db12b48ec896c9497276c4414a2b855628e2508cc9920322842514c64d101e049c342440f8046268c2074a25958e2b14a96914c94430d0418192f694330ca4509c8ab10c128462fa800a941f38542f1801314e1283607d8392941328242ed8ae89413004c9bc4a018bbe35ea4fac403265117de2fa85f693db1b0c8b449db89b20e4a2fbc5f7001527660bd8c010daa05ec34c869510f62c245388c0927e22c6c3218b2713ae2a8c5bc881b0bc1275e708829c8123024405349d58f221e4c00549d3a44e40ba4e1c9a300460a2c18690cc883f0a840a486a50c82360c33189a3051212541ec8807101a200420f487d8aba02341558731138614946ee880d10f9270e04682ab0046197414580d9219926fe079829c93671a7c3b7957b0f85265e45f83d7170d263638d84d30e3d261e38d8721094211f24c2c881110637e44bfc0fb001525e61b0915c8d6f093435b819292df1674577418f8d3e502c398818e81ef0bec17a80f706e5253e3b691968967184405684b3129d25b617b93c901c201624b5cba51782018a285c50b1621259e0ee82fa92cb1e0c1a38ba2833f22cc0cf464b8c963d2a3edc35f06ba1f6a4aec38d25f1252e2a894d8927b002c0c29566920b241457148eb894248a44754933926650cc56d4933a86625aa498c7a1123b1e8c005490f86a6002a482c6b315d1019e455810f249e0eb2032c7671639018e031806700ca002a475c7130d25236e3c6873d0fe6232e24d8718916f02cc2cb48b18e7a140c3f748a390f62a2a44ad2c706a60eba43ec0d909e921ee0bd86d512751e663cc8797001518e631d86390a0a15c243cc8ab18060eb243ac41b1d55153e2a78545157521ce58386b714a5216644f91c890af2b4c3598ad8907f07f4136483d908e213441acab900262aa23f5c8bf1f5e0edc292452986d60db4294800a8fd320c416947dd90da089c43847b38a92184a3a7c00b0bea3d4237dc5110bd247da339c5e91bbd0e9e5458e1b232d0b464588840858b0db400541d38bc2203a0dbce9f11061364442413f905a00bc43888450eda2ba2061d0690d0502f62768d48805f21d43fd8872805b177c824402b83da3c8ca3d82452132246448a88cb120619140a7402795821c9456240179c7e2b4a005c00b01863a82005cee5005a4d7c006800f001600bc01389ed145600ac9828c93058a02f400b8f95027d02f60159305004e27b43ca8bd680573b94016935f0e9e3ff4415800f001a002c40e900b03a600ac4b6884705a22e8a015c00b001e0034015881d201600b49af881912fe05243a78ffd0d7602f416281d3055220ac4ae8933059a05e45d1886d067e176472c9583232e285a0d9c02713da0034007800b005e1e341d3419b85120a1406a81f9227105e640188071c1e1984331828901aa07e490e40dd900a35ba05ec1d30e9e3ff441581b71b6900ae0bc80bd001628ac006800f004e27b4a08874f1ffa00b49af82af06ee20ac37d895d12661aec06e881b13b6074c01581b3108a178c4b3910d0bda066c3c680171aa642b40ce92072119066e0d985e30ce6066a0e9c00d001e002c01389ed145600bc8aa40dd8016003400789bf0e9e3ff4016935f0d7602f401389ed10561bec007800d001625744998a2b07be03743b1878d005606cc00b8805108a47b42f18d530e5e1cc46c840dd804e2f5c4f640bd801628ac006800f004e27b43a78ffd005a20ac01782c5108600ac3b187670d2e02f434e86c90da625fca3f881d1036556c1ef89da8057504443740279456003c005800d13ae2fe401588030e9e3ff4016935f0d5e1d84982800f001a002c0e989db004e27844328b62804f0034007800b0e9e3ff43b093050056211c4b6884512ce275466c82c5105651fc013819b0726178c43a876301b919fe5ec852081bb1bd4ac140278cee1d843a7800b001a003c982802b108a259c013884712da275401687db19b20b142db80dd0e76229c28288610642564206ec00d001e002c3b093050056275442289670fb633641628677002e1ed406e402b801e002c006874f1ffa1d849828677005e00ac5ff8ba3186e02f40cd867f196e259c01387dd0cf210349bf947f0f66276a3eec6770ec21d3c005800d001e3ff49828bff10562e8c61c8c370cfe32dc4b380270f0625745a0819b017a00bc01589330fba51fc3d989db26fe193432588be8fbb1d84982874f1ffa00b49af86af0df62e8c3c1882b1872003c006800b12ba2ffc61b87e28cff0034007800b0e9e3ff4016935f0fb61abc37d8761260a2e8c3ee867f186e066c3c1876317fe02f44158c390cee257465b8967004e1f8ca3f85052602229c77247e3806610d23eec74f1ffa20ac405802d26be1abc3b093050d0a003c005800d1872257449984110faa402c40e8ee48fb7003c005800d0fba25b451587da8fbb1d3c7fe802d26be) (ReplayFast.packedGroup 6 0x22041b6879b24e91b3e0838c4087f71b3c1fd8ce083672a545398aa110362064408881d15222a5c54f8a591056155468481b3147a504c35d82a91a023b7ca1f8d259342281468d808d1a49349e00993f49a4b0aa480e82890516433440581f921d5346e15486bb1efa198c9b08f5503f246da0d9caa110362a4454a8811153e155440e8a5903662a8c0098eca83672a8454a8a9d1a36206454b881b1522204454f8a05261a2a648ea8a930576286c54d8c45052e1cec1ac91a70365346e550881b15222a540c6881d14b2206454b89a1140a2a348988d4c9a132a8440d8a951a364e846844d1b903a2044687d3b5153d34265028aa110362a4440c8a9710222a7c40e8a590aaa50fc4d08d090296050c86685389a132a8440c8a9710222a7c359881d14b2206c54889a1140a34245b7866308c60f645bf808d0045342640e8a5910362a444058d749a032014404880d013133ee4488cf58dd23d8c669c5f711091e966fe87a52625265e7e986610cbe050c4cb4cc98bc2148a634cafb09da2c7a255c82f0955239e00e8c6890033dec473418f8086063a3eac8010fa91a7e34f94229843308475849b38c8226ca653c27d2415030e32080c298e703e469245079062141a5d7c6b3212d142e2ac850a810b20ac0424965908e259231fc6490c7d09be417826e974b157c639418b8a7e062a5a7c79f185120ee05d883a93771a7ca05494f8f1a396a062c82f232d02d63cf871880c702d403140bb8176018a060c0c100c5004600880c48dcb294c6db8aca855b0ab486d4581963e294c55b89bb159514e62ae907e8a1714442d18f82890b14442d1848d0a4100ae3a08a890e82204c591800d15da2c4439c8b1f0a2a273437c8485067e4a941ad8365156e2a84426882114de0c049ff82751a0a0b8c326802a890b1d044098b230aa200345768b1117be142c30385150e722c7c353882b1462273475f80c70e46253c59385810f861f1451386e5168222fc3268b630d0214e424246e5842609142fb9001156d12165a088cf11ee2564242458196222f7c303851514621d8c3b88e370dca2d0446785d90bee227c47b89591e4a2adc242859513ee294a242c4ef090a123c2c0857f109a02b2285c74110262c8c2a8800d15da1ce458f8b110d4e28c44e68ebf018e1c8c57d85fb169e22f455b87450562355c2cf850b17be35f46c387c4969f1d040068afb0e722bb42858a8918ba29bc799907a819701b4034839301952a1e44f8f63142117ee57685db15f5142ea0b85fb0a15274e5308dcd152522d6436953128611d3e5d78ad48e8b2bec0838ab68dd33d8c1b6874e8d57225c334836906ce1d3a334c897110a220c3d385f68b2b1aac6eb400d904200320ecc66d16210676593925d1745003640f8741001a4aca085cb27105e50a2028ce99199100363a08a6f002600343a08739106622d40ce80050e8a3afc3a18b2715f62a8456e942f04ea46fc5448b3b189a3a6426b8051246a0fec08582bb204e446a0cec0130e821ce400680051d7e067440f8b1f018e1c8c5888a6f0d4e20ac5938afb15422b7492e8fcd0f8609d45f3911b060e412a0cec81f000a3b020bfd3fd13a5003640f874115ba1c8c39c87411d7e031c0098005102600340bf8b1f27d6181c32a81d901b62c9c58885430a1e30ac64786a70eda2ffc7ef819d0f861f1411188c111d2255446c890b09de09242068a2902d905fe3a0873902fe2c7a05bc0b700c505fe0bf800d0e822c420bfc74115ba1d040028aa10e461ce43a08013000a204c00693eb0c0e036c0bf41d996924ac20bfcb2714622c8c92e86a70f86365447186871f9a23042a1910f081a228206dccd31541003633480db08f21c4c0ec800d02fe2a1a0ecc0db0e8a489a06dc81f0cd2204c3a293fd000a3afc0ec86e90e422d1c543806b0bde165406d869b258a1324a8e4a87802a4b3a374c6690f423a5c00641d983b20462334c81f0e8a4ff43748063174a4ebc23d81190cd20fc2374c01310261d149fe8ebf016e164ca8385970bb217cc389800b0cd21ba4917840327e229e454380858a1e150c29d40059026001404285f30bde3afc05c800b12f21d045444715a8d24c0c5e440858e821ce40028ebf01721d1458f8afb1646021456e929f0b2e432c38a8a0d05f902162ec80b9194e2a2467a954b0b3603ac2978d89079e2b2c0428b4e99eb02e44bc800b1cbe0d8c07682fd0e2a22da653d46903ba4c0c39084d103c62a22002cebf0172329c4b387450009329e75f80b9180e25ac653806299db143c2a18c2a9993002c3d08c28993f327c65ec81d14d532d64068cb38aaa148a64fc275153a313c5424a098c0e282264ec79f16ae30a2644c941082931f6816920498ef034406c87b298d3160c2bf80c907722dda633c0fb25bd318e4178b2098a73ccc56c4c4395e63f4457e4c35820a185a611c7990d2d307e52b8c19854629d2301c60314f930366048a8897fb2ff4009881127313016558884315713006534884314e12ff64088bc097d70d9453d4131826222125e0cbc116312f861b282c91106136481f929897bb11fc58d884915dd2f5e079929497972bec7978adc978321245764bbf954e3cbc5554bbb8f4a1e9c0054bb795e22bd43928af6966f29ac59b8a6492df25bc56f4baf95ca2bcc7988a66973320bc55c4b979356))))) (q (q (q (ReplayFast.packedGroup 6 0x15a640894b7112e15e4354856910c61784009881328f22c44418918516e91aa6773836906ce002c44b85f711021e6c1b28a8502623b9c35583651bda2a0c3548a809bdb15ac773836514ed37a644b8d369bcb02345674d37a59a334a098c897026234dc2fb4de1a8f23bec4178dcc9bbb218c63195229733218c52d8b991b99260e4c188849bb308fc3fa4dc78d0a08943404dbf8f062cfa6ddc0550a0612a48534db3916609a46d34dab8ec62d8a6d3c5052495369641590349b43226c6fc88958bee22023efc10f11661f7c28188949b2320bc7284d87902a026a34bc6d502f61a5a6bfc79710e9308e1b18c229ae72fcc54d4d71867e33c26b5c2bb02f600e49994d478fe239b43db4d3b86b20a5a64bcf09192d34be1ab83590015349e52982a705663bec5914d2591660c941d683ab0222344e1338058910f17dc4434d0f8da613ec3f74049913a1e540244cab856a313a64ec265249531ae30886130922344a5d5c8d908c6052c3334b3f868a2e8a59ccc6b0f02455a502c3df0d721564404866319b6052c0a18f5f11b2125cad547db913a1e3c44188810e3213443ed49cb9e821a6a3a4c78d12760b645a343f98daa09a48fa87f3116640320d9cd6b28f22a7c5028aa11032206c54b8a912742150c59f874928f22a7c1fc8a990366272c5518aa110322a5c40d8bab274219048c482771fae2ce25d5c7832676088c5d14b3f84fa2846a3c8d0e9397272c55044e7913e139c50841b382fe06ca3d2c8251c5a49c232dc65b21e9133666590cf0a410fe669d9479153e146c2a18aa10f4a272c5518819152e207452c81b302fe51e454f89a1140a2a341fc84cd114e2a72266c50f054a13324e5c1b314e633ec02348c38a0a22cc28e879918511e9654893a114e64c3451e8aa128f22a7c502881d103229649da8a970e931aec04685232172124c4e546c393560d6c5cb42d1857a0b4235ac4d1141902de05b8b668cd31b0c6eb45538d6a13b42a985e3105e480c82294ff07ee1dd465545798dd219a227ac1431a023f12023c4f51122011a27aca9b10322a5c3218811153e207444884f5153a1c942bc8a5914e6139c9964579942229ca27ac89111850cae3758df482ff2a840bf82719a4e2cfa0bfc17f154633ec539417f90222a7c0bf8a8d108a207452c881b054a351c548417f84e222ac27a8aa31d8e16dca83886118060cac239817f299e49d227ac8ab0df213d2138c27114e513d680c87a484e309c44088a9f0e923834455881d14b22d6c0888741152e1c8c4018cfb15463b1ca83817f21d649d494e8a3c84e334945468a7319f62a8c7638741152e34bc54884f504e2207452c4271854a09c21b7c9a70f1e1cec5d5939b16ae0dba27ac57909ea200c872457989ea19544d08a050c0e201440187fb0a8635c4a2386630cbe07dc47288d9108a15e45519045112220742018a592826050c5bf905708222a3c54c94c30db632726b8c51f103a29649da8543140a201c40281cb03f60a226a3caa10a86072c4d08a050c0e201c4018a9300264fd440c8a9709ea350c13888e5029643d433142718a86201c00993f50b6e206454b84f51546072c50288051006332c290810d171a0bfc330872304e221826a1c8051006321e8728eda89eb1a7435986a10d722a7454c8a8f114e1cec64341cb900e023c0e54271908e4edc4558a8d054a201c4538a9d1eee1acc4d08a051006150c138808d09e934be40d93b6898b131410d88c09a4b204454f4d0987be14e2655c8c108c5006613485050dd61f343fc873b0e961d4c61e8cab033e044426c8d2f075e08ec00c48c3934e29ca20fc08716cd0fe66b98d471186107c54c8a7328f22a7c54680471546350c6b887b9036634940bd86d5199a1a641fc9275080626fc6848a91104a02142ec85e9152616dc31c4d2594b22a5c546882b1342281451e94130d7635fc185830d1542206c54893a10a863f1469290cd226614826bfc6bb051642a48758663092a34ec0478d249187107c54c8a7328f22a7c54680471546350c6b881b3276e3b1c9fa8819103a16dc39d887b2826296443082ff1c1d107ea3c8a9f151a011c5518d47118635cc3578a970c8227e420f4d7390322a8220fc6af031a29644d08a05152e504c32093cf1b06198c5a084951a76107c1ec808f2535230e69d9479153e2a340238aa31a8635c46a38a590366181c4d08a050a1e150c5508819152e19043508be91186201c4228ec727ea4aac7bb85b70e76218417f8e0f050e2e7c08692a1092e2392461c82b1f8a2ce43c188c2967326845028b39217a24340b68dfe9ae30a946b54d43a8f2011c5468a9f03662a741588d431ad729646a3c81d1541350e6848a910a864e845518607134228145508819152e1acc69f84cd1006201c4228ec71eee09c42db872309ea1cbc43088e505fe0432266cd3f0d66150c4158ced1f8a31045a084cd00821cbc4cb4d3f8e620c2c0a590a916dd31063ba88c3868a21ba266cb871186511a023ca73008e01b4034931c808f51e454f8a8d008e2a740098a93036629cc4d08a050bee2214440833f0dd20db493a84b1189213349dc8c410b3618ec31a80ff0ace431c54880c70562168ca894c41988234ee5488d0990362a82620ca9b153a28142978ccb1542206440e8a9714b22e7c0b24047836629cc02385f7110a) (ReplayFast.packedGroup 6 0x32ec40d81cf0e3227541fc88a90e76204440e8a6d257200241c78cbb039e1c644ea886110362b6c51887db04ce174c73a83b3075e36cc1ac82c68fb714442cd8e0d1e5e2be20e7c00910222c3c39d88a9103a29b495c838f19761f6c59288610b36206c56d845b039e28c493f85111072383457c85df0afd20e6454873b1022207453692b900120e3c65d88611036099c2e98e750a0a4e3c1d7898113a9073e454873b1022207453692b900120e3c65d88611036170c73b81cf00160fe66648b4880132e243c6873b0e320fe44088a5115924ae440e8a6d1036002456d438f902222a439d883910c224cc1c785c1170a16dc5b9493390221cec454883910c2206c56d8a310a22166c5648adb07be24cc290483990220c6454f8c03107228c440d8adb0a2220745368b0f0c8237e459293eb263532ee4088819160a2e2465d8b0e97131e345c44cbb902237e465d8b249bf31cec3ed4cbb9976206c18c8df89073170441c4df990222a7c423882d04ea51726d0c6eb23e92e264548b88997722a44088cbb0c82190c5878b1717131b4c39d91f505b128c64088aea945b48a44f94a078c06409200dc07300362e22039ca3100e628b24fec6a7140d1e9627e8e6f0c6915a644d8da11bf21e6c2b440199b6600643a88c02814f018c02c40758dd614143d240738aa228c46fe89fd1d1601cc03a80a7011a3faa746c84310e13a2e1558dfd13f931863708c609d1314746144dfd903a28c25dec7391bf928b64088a2c85b31e3439d871b0e321fc43f782d90452131c24d826b0016300c02c886101c22ef43a44e878eae093a740cb2727c61c326facdf50d662c8273ed16f0c2539d6087863113aa4e3a738c47b07fa4e1c9fe4e6b880627ac5b34e6384c60162728d0b914e1392e44f879f06b92cc644d8b309c8727245a1435d910622041ae85f68977226c25d4e3f8bb2161a091c1f725fe048a677c9d91515319e3458c668cb309d467744bba03227548f7889487871b548fa41238cb2048a1dec3bd0afe411424383c3097638f61f28f37082938d62aa8521287e4332716cc4d13af2cec0bd89d69c5726bc0054e1b82f634bc6584e159b0e29541548b24999302fc5de4a3589ca177430843d5964e2bf41ea8a3510362b7c0458cc8946b16a47c243d5964a2c84359865f16de2c9c51a83d511862c9a6ddc3b908c90376593881d01b9367620a8f3707c526de32391d6930713940d3c769175d037606e8a7116a23e145518ab90602446c59240dd957222ec592882b16422bf451a89d1034e206458486b31036207456f8a712a1a155469f80dd0a42260c0a18d0081bb2bf45928ab914e254344db8b21161234fc359882b146a274486680dd09e926de0478cb51eed260e505872f21c5037659280dd14e125be4068277219a1482461c81d14e1069e5928b210b3620645848a35103620744b78adf14e216a44618861136e069a461cb09164a2c8451a92c31186069e58d81a727e5230e23987470b82503a45bc0ed01d222dc23d8b668f27034406a80a6839f1e4c38d81cf26892266941809b01b51ed64c1871a8e672e4c4b346e38dae15ac1e385051026367401b88c308321164a3994bc8b133ad43da423785ea162407b82370d291b6617a836306c2002a1ffc06d00d218121e3c505115a1b9c2b580370e6611641e38dbb102620541ff45378db214dc0988d868ac301b40348393115d14de29b86e30ac21d8c41994b71c2a22644088ab71df6302495c86930d2a48bc6148a5313de10640c0836d107651e270cc5291c4514de40888151c2a004c29b8afb1596108c87f8aec9c2b1b646c3c811164d20de91588808dc71b6429b88371c2d06de0db83928db314dc3b3881116311b2e574876715cd1586408856100261b2c58c87670ac21b646c38a9c8db32c643b38e110db215840098c631b9a3bea2b0cb191c221b6470a869d15da2c7c56595570ed21dac0988c6902622bec5298a31139a1b8c2b085db16ba40f270bd1e7162522661ad88991105385636b8e1196222c7c3b28b188d972c8458d91e716261b643658a551f463e5477d4e07a4ba2c42702cd2f223a002a6fec78d0e3537de1ec86629beb195475b86a111462c4a6f8ca8b13b22c825e2cbc5172a164c2cb84d100152f1605f8bc49bdb210c3b38d6c9bd320ac19a4cad913e472466943e79182450c1f34c8b88c222fa41ac5db0bc620d25fec5e711d12f5e36d8c4c923b51a47428b7b017e24725e8c84525ad260e1f892370fe5225e6458db68ffb176c04e87b28d571cc45b744df8bba167c26f86108ad317dc4c14259963e096458c4131902604c212bc771270904c612b81310ad2225c41b87950f561ea46f485f70d56002a22aca8508aa29e2355c06b17ad095e09882570bee1eac41b425782621aac44b85692966004c40a8811110a4064656823b001613e412b8635022200dc2ea84a908a11aae0988569112e1aac11d87fd06d22f4400547fd82621aac11d87fd0f523bdc00547fd9bda2ff477d947904ea218c40a85e10ffa4cfa6f6d401106d2f4627c866a8d57225c4424131826220da1b3c88311020d9c2fb457991022cac2fb4131826251e48c285788d534c4c5ab8b2b001515e6a008ef1112e004c40a88810bee418453c8a7b15061ff45e845698ad23b9c44b94b706d60db42fb8c490015)) (q (ReplayFast.packedGroup 6 0x30ac71d858311ee02b2161c1051af90afe442923914950af632688be82630324056409b888a2902003c55b0136001c0988c0d0dc504c60988afb102a205c5378add1e763b8c2118f608263205440b8a6f15ba204c583808d0262294c9fc82a715120af41448275189e2a82098cc0d000f156c04d86e7000e15ac16880070136156c456856b0dce210415f83c6800f20540988899164e2bec0038a6f186e0cfc9bd4007902a2b7400384231dc614445e5409b902a0b0c0988b271512026c6048de0858704c45938b1f1dc614dc36b82c30eb22c449718a888daf14dc0988b27163e204c58388730dae2c447038a89057a0a6236bc8150ab604c456e94590a8a2c9c808882f0a76100c36b8f2d102a04c45939011105e226443642d185a22a2229bc131164e404455b81311dc62c9c417855b102a22644099049018a21c45448aa10ec6381c29b833f293a1b5c40b8f2d245e10645168c291cf63d4605d82f69e9f0f842d18d4a9c771f74518455b902a2b7471d8ee30a22204c0da8acb0ab6205c83f8a6e9c77204c40a8a891c76302660480069e9b3f4c5184f4b88f2002a61fcc3f11824d8a7a4d1131e8b13bc79ec04512b13cee55b8131164e026c9189478857f0afc544417d846205f2098c13115f6004c40a842325793cde1b28e849e630fbc2b84f2b8c1a0e1a794c913146128265048af69e43023c5bb4f1fa4e61eec66d4e97a542234c5ec8e9707c53c7655f92eb15e53c5e54982ab1a153c463ba8c809e1b088c6404f099dea3b1c5514f0796122c6c68a8b209df73f9406248339066315a03fc80b04ee01fc33145018dd6140422c4457883613ec22b443d8da61e5421e93009897312c53d46718ee628c22abc55707be19c20acc9e502b13bde8368ca498cf319c6e746b591061ad438c4c6798ce26aa778c80316c53bae1a78a7a9dd301b403483929dcf537c4744a139806284a772c75110c13b864a288e888cb3a642324edb906a21b276bc8e112e21cda76ac72515593b363b181c89d972b2c57d855f0aea17eca2693290f2a100c03c410395f61d14019810301210b161b582c49143230445042c1858229c2764cd7d070a288651083869d8b210c3b6882d11c621b2760c8c112a923be3b6882d0eae1f12032c53700c916f63b181c905dd142603682bb1a5e23ba19ed1e5172906e62848015017e01a419e835326e206e47fa433d9036208c284801504e602fc03490b305ee3fd445b833c8a1302fc2848593248a16f413990b29d672c94584933b1625142628480fb037306e4758902e8a1301ac28480fb017e0bf441d8135213d01960328b169d6302fc17b90b308e651a445b8058853320b47cf82989d4f1dc4a754ea18182165a74fcaf92a32176c0098aea9d33233c4a94e459c8a2b52721c8c111b101ce0398e42824701cc0914e3580e638d24b7c07312dd280e0398a02940b01cc5024bfd80e62ff25a1c07316852eae0398baa98d701cc63543e780e60f9a266c0730999095e03982569d2f01cc7a4455380e6154a68dc0731a35265e0398996898b01cc2624c8180e63202473c07311cd2cd60398b34831f01cc0c7415f80e6057a43ec07310f9118e0398462881f01cc207414580e605124e1c073138505e603981788fab01cc3ea4cdd80e63372255c07309553a5603990cc83f701cc0fd419b80e6066a3f1c0730fc53a3e03994508d3f01cc34f410d80e604321fbc07307ed2dde0398b769d1701cca854e1f80e63d526fec07320dd35f60398d7c973f01cc5cf48e580e62392414c073105135360398d4c886b01cc21a4df980e6438a413c073104d379e03993249b9701cc8a144bf80e612fa040c073010134f603991d4999301cc7644cbb80e63c1a4f3c07313cd2e360398b8c996701cc8684c1b80e6306a5c0c073170132be0398e1e994b01cc85e4c9780e632ba5c5c0731ed520060398800971301cc7754b8780e63ef25c2c0731f652dce039901296ab01cc6e54b4980e63c325a0c07317152cb60399004946301cc5a048e980e623a2460c0731181233e03988ce91bf01cc46f405b80e6016a466c0731199238603988e0808b01cc02248dd80e623724c0c073170d236603988d8926701cc774434b80e60d2a446c9d51cb520d641a8aaa8d631ac45b1485389b2181241fcb551e9e292241ccb0715ba22240da86628e9f1fd4983826a8dd31e3c7b186e9110d113e375844e87ab2c4c584864107a9014636d80508187030c5504229845220fa286c9470829110e6658adc888314442ce8cb286732e4c0ee8338887b1b4c652822d18290b560bf80c3909a2bb205ec36905ea075417b80b100b20fe472f8885017a214c41583691c6602ec0588b5b0e322214448888d0f1e1d8c71c801300d6206440e881b165a030c25783cd0a1a100c21e84410a561d3c340864115c62b4c578844305a9030e596882b09060ed400983cf07d22ca42958c971a7a1494290944701864c4457940c380e6007441592a10186190433181f7023a2dda3edca0f14c502f61b482f705ea0fe471980bb01622d6c38c8e5f110a2244446878f03aa016471c8013163a2bac5878af910362b6c3ed83e9017a2b223edcadb0a222be41e684031652379a1fcc1dd03aa02ec058847100b10e3e034806b0db203da0e7c0a917d9002639d8811103a29b495c8009071e) (q (ReplayFast.packedGroup 6 0x26c41c6848304ba1b2c7b18ae307162ebc02582ff060e0c2425b8b4907310e2e5738ee315d62b8c32187251a2a0a1c5b78b9f04c7206c567425d95da22ac131405595da22ac3dc80671dc62bac462882b06ba2bbc12e89d3045a0e3402a805725222d1c6588a7a84bb2bb445587b900ce0c6482c86f505ee38344308b5b022239941d78e83045b0aec53d40a783b607541fc800b08da11dc053417782ee2bb20d7c4a7119505de53d88ab09ba1ee40338ee315d62314530882b02ee29143548aef13a60c6440c839715c608b47ca83af15ce044472c805882ef22ac03388c505760e3427f803902ee221c1c58aee82ef0aec1c6805704ba05dc40c9103035d0e364558c0310f20eac0888e6287173b8c57588ab09ba1ee403384f709fe129c24d800b157a043c35f871907621b2c11f87c880cf2bb47858aef00ce0cfc7718aeb105622ac1c5838d15d24e3c3fb88150e761d2c3a88c3d15ce2f745718c03033e17644648a450daa4f04572438d87163c2c577833f1dc62bac1c684c71dea3bac0bf44c79dc62bac4628bff15ca22ac1cc87b9105645344388ae70bb2131c70686f513d2274c914869b02f629ea263c8ab10c218ec0888b5a87333b8c575882b00aa172c4308b5b229a2b9a1c6c8ab067e20ac18c8c03071a3c242e58c950c750e2e7858aef00ce0cfc1c58d2f14f50e5e2e584a710c10e461a8890e871722ac7718aeb105613f427c84c7099213dc5748abd18064534573881910362b8c56789e90e320f7c02c8723254204445728fe90765019e1cc835d15de3d8c03384dd07160e6411687ed0fce491c576422d847e3b8c5758ae9120a1f2c3e487230d962bb4430871b03fa3832033c39707160e441168399067e23ec576806704c70d74577406795d23b8c575882b229a2b9c74182631c1a18ec03385d9001604fc26a8ae50d36069434948fb87160e641348a4511922b8c57688150e962182464cee315d6231453081490d762bb440a88610e461cec6b28ae6821323240844859913e216480c835d0f52002a462c81d15d913867718aeb07af0ac455442e19dc62bac1558a60842b088c77341a78bee22f2091c89119f60d9c5f088850f5617da057c3771dc62bac41582cd04ea0c0447e8d0515da02bc19f8b6906822bbc53d8f17034e33ec4488ae70af222142fb81230f5609345728d8d0912104c08e8ee6834f09d418088fd059a02bc1a08ee315d60a9414382151bb60df412581a6842b2b847718aeb054a0c0446241a795c226c40d3905528c1069e771883315d502be7718aeb1a0a2bb4152827506020a1c47e916507060e040d382451006212c81080cf060209d47718aeb1362050c359821521320b8405788f911f623d446388cd08c60f5c32f42159dc62bac35989b11232245448888e108c6197c1eb88c6834f0c047718aeb054a0e0c13a8287019e23f4791838122ca34144d882e3283e047c10a8917015e23e447d8903119a237c0a784e1034d329e771855115d523f657482cd11f9048e166812311fa2ba2091c2cd06ee2da45778a7b060209d47718aeb054a20ac4d88123031a1b046538aed112234146ac838719f6361409d80cf15ce09c4378872716ed048e166837716d22bbc53d830104ea3b8c57582a513623c5c1438aed112234141c38cfb019e2b9c1388d850e4e048c40d937f159d3dd63e487c503ee12444c04f178f723b8c5758905103e446c5674ddb8bb22a4c1808ee315d60a945708ec31e360cfc1a08b2d11161d8c4628a9306823b8c5758ae111fa2ba4419824b06fa3c5c5748ee315d626c482589810c32125c5c587c3159e207c48248fd95da23f42ec8ddb1ee73b8c57582a5152609d4180828706ee20ac5778f0916d20e041c1941f019e3f3c03b4ddb971e29ea47eca9315da3b8c575882b20922bbc4c48a7a9193232447e49899526223c7718aeb1362269c4198ae113123054572881d14c209d415283011ee6104c682828720aa041c78d8d11205a0d046ed49899312378640e8a6093132e3c16284cb10fe0cfc7718aeb111e269c5708833152620ac4d88275054a0c049e28d0522ca0e0411f8de10fee1c8c3a5873b0d3a2b8c57389891d262f6446c4b8fa35a2e3c1624f739dc62bac5768549105614ec40d852a9ee30d947b983650c0e3dc4692c36513b603e46924f739106223c5764f71a35a2bb27b5c81b15d93d9e7718aeb0d761a84522887b15c907064158cdf03813d9682e80131ec720645764f619626004c5724f5995c6004c5844f578f3249da7aaced119013d4e0ed800a9e97207452b434d80b60d324bdc82b19be016c4bd87890d5a1034342882b101e049c3f18ee69e77070c5a14f2d8d5a362a64cc64118a2371c7734a4b949632626f0d0dd171d349690b931e985323dc0984c0d8e761e3c35a88809813370c3ca8c150d2e135416241b78f2a2d5c0db8dc2966f29140098a5494831a9c4158285215209dc9c6816d0d0528b61598f8e915b191c3228b769133176c3d948739b6615c2420c05b124120be22e85a30afd205e15a850309fa34bc6924815a66a3832409c6a1240e458c5e9471d8fba320443846e78fba3202371cf4b0e391b5e0938ee68d7b013c3ea41df882e077a2b5c5e92ae114c602b85308ab7190454045378e3648dc3fa444587be1af474943c7966e29a2168c5e9105e) (ReplayFast.packedGroup 6 0xffc7718aeb00ea150c885850f0f72181c4d8834510322b8c48281c10f962074460910f14c21eac5d5447f9a3a149203ac0551dc62ba453d83ff1552181c57589b115da229c4d38aef041201d423f8843103a20645308ae31ece1f1e4038f77100a200c2a18d430eaa1eac6658cb3021a19841858e1e8f57147c4d188e48eab1484331814b11c901d653d8ae9114e269c57780551dc62bac1ff8aa9105601d41a28819103a2b8c530850f19da3f143aa47a78a86452c292475587fe26c485c84e187b22d0a03ac0551dc62ba453d8aeb114e269c5778ba30ec62aa403a877f04362b9c1c0873b05fe20744308a611c1a05747b94075903a1d5402a8aa907fe3b8c5758ae914f6150c88688a7134e2bbc4158ba30ec621c44d88a6110322b8c03a8ae5104e013452284e100de2d0203acae314c2015455483ff1dc62bac5748543221a1d8c28d89b119b2204c5c48dff15ce291403a8cc48eab01547718ae914f62bac41588a7134e2bbc61c8aa911d2242c1ff8543221a143c5d189b1103a298440c8ae31f8a05bc773881317111d463b69105081a2d8c343864d1dcd189e2b28ca08c4b1b142488495214113e61828101070511b613b8ee687ff3dac56743978a0a226c21e429b95da3b8c57585d91032206c40e8ae3159e29840428403053644c455e429b85363b8c02a846d15de176440e881b1032229c1ff83970a0a3aac5728dc915ce1cec03a853688db29ec14d889b134e2bb214dca7b05362bbc2fb839708da2244576446d96562bba14dca7b1dc62bac27c8ae50bb22ba43b686a700aa2aa4236882b1ed62b3c2a1866d1b7a200c403868326de058c104829b082610444d88ca5126604745228d75056e298227cc055155211b43128aed09f22ba2312cee315d60abc1528a7b148a388c53044f99dc62bac02a8aa9072e176440d8acf010a100c53d869b103220740b1817b15c6298452281490d6d131e3f886250fe511b623684c706d629ea263c46d00da03ec302446d81f60cfc1cb85d900aa3b8c575882b0bee285c7018aef06e6134426a846d15d23a344388ae721ae4a0a236c05515523b8c57582cd072e17643dc820908da1b0448286a7148a0724572446d8f723b8c5758aef105626c46bd8871027e2b9c401928315ca1a6c0b1817b0e3229143918b5b0e82375c79f80c715c6186c32f90eb091a02021cbc4d9072e1d8c2368aef0bee1e743d38ae715da2ba402a8aa910322b8c2638a93024629ea263c7251c4229140578a6125e629ea236c7630bb211b452284c720423b8c5758d95100e2074530881b1bca30b227bcca50d0113865228ee315d61aec81044c79dc62bac3b185d91056131a264c0af1bc111b653d8ee315d61d8c2ec882b08da131e940886c88db3b8c5758763103233c45718ae5049f3e0499d420989c2015602a820908da093a1cbc23b12fd093e7718aeb049e2bbc02a82090bb21d8c415885301f221b47848c312505093e10485d9072e2ba402a87631dc62bac4628a610c0e218c43f85f704261eac11a87a715ca2b9c35386490aa236f4209824f15da3b8c575882b10360bd42958b791525093e7718aeb06ee2bb47b2831915c64b647ca87250d4e26ec68a8e67225e121c4a989491246255412787c7085213ba10cc9bb0d4e20ac7ca87251a2a1c1c3e289b311a62544897420984122bbc8008a7a84132bb41048ee315d6231453088ab0432218417f8319152609d488d826284333b8c57588c514c2166c2e38acf1bca1574295852284131c8c576839715d23b8c57580550ec623145308377105608240888b5b0eaa2b9c23f8ae3120a3e546bd914d19ca1f14471821910823a1a104c72315da22ac1cb8ae91dc62bac02a8763041218ec26e87c310322412104c8ab072e2ba47718aeb105617347068b5b04122b9c19f914c872f01541cb8aed08ef1f443e988b30ea230f460185cd02220ebc31d846d847603ec26c800a87331d8c2ec8d94872f2bb44628a61072e2af46d98a4511660e6443082ff0632206c5498e13159d0e661cb8abd1b66291428288b30b36171c7068acf04ce1fe434e86df15c6231453081491dc62bac154882b1a0235ba1cbcf6315c60e5c57286411dc62bac35c8dab00a90e5e4628a611dc62bac15580550f1a2b9c3ca8bdd1ec62bb457188b3118a29841cb886114260bfc18c85031526470c7bf8a44872f3b8c57586b9105626c42cd85c71c1a2b3c0f4855907be13d468c8df8871b22cc72e8a12871709a4630405580aa2bb2170c5050dbe1fba0cfc82b0d5e4ce43248b3919023362033c0a70e310156810806700aa2ba411688b305c20e2c0cf86270fce0eba1c5c2e100aa2ba445980671dc62bac4628a61102a2184391873b187a2b9c0888643075e09a48758a4485c3015457488b31dc62bac4628a6105fe0c646018a930a061d443fa826917e62912116c8b3045a300c2e585030ea218ec1d187f4845b22cc0bb819f187a1f9c723419f8a0622cc9238a130fda4f4a0bbc8b3102a21840cf8c3c80ab3b8c57588c514c21ee40bb8aed11560154573822d059a0c6440c835d15c62bbc5ee86430e4a1b2c5b7804b0286052c2638d6d178e087c59a422d845a2314170422d80aa2b9c57688c514c208b412eca4510323e54571422d845a23145308a9304ea01545738aed11561ee40338ee315d6)))) (q (q (ReplayFast.packedGroup 6 0x3b8c57580af15260a94353882b1016203413b938d14f646442ec80551dc62bac41589b11066329429d487981762aa4391887890a702ec55480af1526214c17a40bd81762aa405780bd152513263918ae715da132443f40bd817a2eea43fc2ff01762aa443cc0af10822a4a429c71901762aa40578a931c66029c62548419c660bdc17a80bd014e2eec38c44c98176132455447f79ebe203a310cae90bfb223c60645d3a32229ea05dc0bb15d917461aa8e3887f309a436a8e6e874b166c2e88e35159d02ee1d280bb15ca015407a85fc874b02ec5728ee315d62314530834b15de29ec1d282a9148a02ec57289c71d8e01542e98ae0874b02ec572834b15de329c1d28ee315d62314530837700aa2b8441583f9100e203413a8c370fba30ac64043f99dc62bac4628a6101762b9453d834b15de0e941bb882b13620fe45748d7b15ce18841668319069e271c4c982f51c66291405386c10fee1c643b1886d10322b8c0a481788fef3b8c57583f915d202ec5728a7b074a0d2c57788c514c218844e38a450d8220ac6bd8ae7069e0c6417a81db13260b341bb89b10e461d045ad8ae301620524875800b02f212c47e98e3a8c433b8c575882b01762b94462805515c23b1c4e985d3986e14ae0bd833f19610fe61318ee315d602ec572834b15de0e94415808508060fe45738bdd26fe21b4321876300f22b8a1fcca7b01762b941a58ee315d6231402a882b10f61e3439d90d7114a350438d8a93014e264a1d6c043029616bc5b790e112b50e9605d8ae500aa1764761834b9126472c6248b32817702ec775862081770154576862106961f4c18c80bb05ee0bd41d28e3313aa029c86b43a580aa2b845778a1b15cd02ee576862106320bdc05d8ee315d60154576862106961f4c5778ec31ed6174c4548acf063219dc4628a61105626c407880b1075e0eb461e805904d20a7c1d28819093e291495d808515c61c640a48411082619045ee87d5013102ee7718aeb00aa2b84576862106961f4c76188a91ed614ac5678555063219dc5b8873b1c66218417b82f50b360fe405d852f174e377a3e9c8a906320d543e991ac86970154574862115da0d2c3f38aef027f3b0c09f47e78632224c1aa959f0fa7220c4ed80f917590d2e7718aeb10563dac567805515c2062c353852b0aaa2bb431082cd118a29841bb89b106962064571921b0d3e088c51846219ec62b8c3208ee315d61a844628a61152609d4576805515c220ac4d88f6b159e155429587e715de224c310869f17d229ec1ad88830ec628c490d816902c632c45224621918a298454982751ec62b8c3208f6b0a561f9c57787d306ee18823f3cee315d63b1c8c447d39ed61be47b18ee315d623145308a9304ea19dc415852b16e91f463ee8f548ea303d457244c9815e2fac54943ff81be00421ebc0f90da103d653d80f515d90ab6411825d8846355a07ac05507fe0ab4554835b1126292c4d58c1501ea2b9c5748c2714c22fbc0bd825c855b0ab4264829c855b3b8c575805515c20f5c1ff88330bb226c40bd8a45020e0ab4166898915d2093489d8a210c2d0ab602a8ae10ea2041c13e817b148a058c2648ee315d60f5c1ff88330bb226c43658ae90d820934156902d070e344463b80808ea305ec522816309923b8c57583d714c21b2c57486c1049a064c0a490208d97223c60a44c986ca1b2c54943d79dc62bac14f84c9148a05ec50f83d689933b8c1598aea87ff0ffc5498aed1b3e132455446cb815e01d21ffc365053a3b8c5759191115e1ea4005879515d20d9471c8ae70ec6058c0bd81810d1a291441d86c1052e0a7c3658a61181e2aa46a983ff0e4a2b8a365d1910f2a2ba40bd8a45115e1ea400583651c72060414b829f10761a340b18ae70ec63e5457183ff1552367c57643ff9dc62bac360805515c242b46ad89ed09ba00c41ca8abc863f1564152803f061a3ddc047828b101a09dc292852307be0f440698b7f070e23fc126814e821b0f7c502853880ab015403ac8c514c1015657690210d9601545548ee315d60a941ff810d00ea150c8868607136234fc18f46cb9dc62bac1ff850f1ec62b8c1f085388413061c683410d95da206440e8a6100aa2aa41ff8ee315d601d410485430a1e181c4d88ae3021a34fc39787ed063f23946af429b8eda3bc43a8410d903a298402a810d11222bbc554834507fe3b8c57580750412150c28787b913622b8c4828d3f03821f9c518910b06f2260488787ca821b082419f829b0fa61b2c3e88aed07fe3b8c5758055155201d42a1850f0f72181c4d8834516d2206418f92c315c6241453084831a7e1f9c8db87ed0eaa1eac665896f02191fb6a23808f0cba270a3f3cee315d60ffc03a85430a1e146c4d881c121561f9c47446cb8fa22bb41ff8ee315d601545548075067e150c28787b90a360a6c4d886cb10c222143918aef068a20645718905038220744748a6121561f9e0a18de50f4d1b2e576833f05361b2a3e8caed067e0a6c17f87d10d973834442833f00ea1ee402a8aef16d20bd472c881903762b9c5ee86cb178e2b8a3e8cee315d60154554807507fe1f44297837905fe2bb419f85430a1e1ee414d860710c21c8c4428aef068a2064571890507be0f840e088a10f951f4619f829b0fa21f4e4428aee8fa30bfc576859b10c21c8c02a8aa906f2) (ReplayFast.packedGroup 6 0x165c239847b16ce2f1404382ff258e479455b8a6f054a0a1a0dcc5d91cd614ea041c00725062c9c9cb88030f722c8c4e684b10f224d2423c954b01062c1c2cc859b23e6294c2ec85ef15f620cc3088e77234e27c4063872315ba198466d8d43028e21e2041cb27272e2a2494180db03722754041800b08f2113c16a85ef0b310b56003880301b64a0c0dc89d50106002c227954b164621ec5889349160e1a84402832b08063aec27d8e69234e27c439190bf05a9113e05c8e768657001c591882b10664df429d41b9800e21ec5888b2306c606e405f95a315ba0bdca3490b30bb217cc75888b7205e016425484a5010a0b5600384031d7615bc227408383b60d8404141bd908a161a097cafb0e8a31f2048c007164606343dc8ab70562154441589cd002603d428a82d515f61d142fd8d570b42167c2ce8e092652185c201832b16223c94208887909e234444aa895712b223045bf88f111ae19340b581bd025e00d413b809086571e5434b42d5800e004c07a886316461ee4303856911360b542dd86e916222c643e0850510aa2044195879b0ec1215644d836d224920462bc8a888f8314542a8864910562b2c75d86ad1e5a371c4bd45bb8f2a15e22d5c55d0a42148c0458e94857f0d6c15f451994d227bc52640079022001a013c027158d137e00980f4838f3ca40e344b3947e16ac558445d954e167455543a58772121c259438f8b764a7c9638d6686e323d446c42d7905a31ec71d426388b60f3c257413fa8f22a7a05dcd87164902be230845d16ed01d63218ef31056158c083837107060c1403a8519101e0b5c46384610b0e16142ee90e51c8501d6321897711ba137c395845d0f121c1a02acee315d60154570856315da408402a8ae101762aa47718aeb00ea231453082a515da03d4577884f17ba02bc5498807100a200c4d886550f822af4457885515d222ec48288cb029229141d2813f04c6050c152882b1dbe38d42cd886105fe0c8c5c98a030ec6197c74586090c1e45aa09fc0bb01ea015403a8bdd15de2bb44628a61155202bc5498b9d05ea0cfc1c78051027e2b921d2c8c514c2050c7718aeb0caa241405d80f5155201d45768bdd015e2a4c40181d5074a23b4391881b0cbe2e3456748ed80ea03d405d8aa91dc62bac02a88c514c222ec57682a5100e218440d82ff1bca0a1a1d2cee315d602ec5548075100e23145308aed115e201402a8ae113620e92465cee315d602ec5548075100e23145308aed054a0a2440d8de49193477438f871b01ee134c36c48559dc62bac05d8aa900ea201c4628a6115da22bc02a8ae1100a215476f8262915f0a9487d48558f721f0402a8ae101762aa47718aeb00ea231453082a501ea2bbc4278843100626c470f804521d625644b181071a9a16bc73e484f900e0c348b0828710d241523e0c07515da23145308ee315d6174c13144e39c3e1cd48b0810512e20d14271805a8ba7201468440f581762aa402a8ae1118a29840578a9301ea2ba457685fd1ee229ea07acf6315c623145308ee315d602ec55482a500aa2b844d88d3f0d6603d4392876b0ba61f0442788d913062302427cee315d602ec554805515c21acc03a880309d6439475247c195da23145308ee315d602ec55482a500ea201c7bb826281c724444a481c7225e038a2e9cf6315c63b8c57586b301762aa44628a6101ea1c9447185d90ed601d44018b6f02860a9468a8d3f015e2a4c5188913124a071c9c880e30ec6174a3b5c76b29d503d67b18ae31dc62bac3598863118a298405d8aa9054a015457080af00ea201c401882b136223b442780f515ca2154231830d020a0a1c9c6838704ae035c3e086811702185242ac0f515ca3b8c575805515c202ec5548075118a29847b18ae310c602bc427882b11a621545184887829243ac616828501aa118a43fc611186a439446c48799302366a42ac6a70ede3be203ac07515d9214e3508641054a09dc01181431b024aac82a86630fef125470f47518d421904152882b1026052c4358663117e0edc62a437f82da04940008d0c80eb408403a80bb15520dfc1a28ee315d620ac4628a611362098c2878ced1f8a1d064748621811a1e9a1bfc05515c230dc03a41eb868601dc1bf88f7130207ac80740bd8d82066203ac0bd00e9141e40490f689932f641f140bd95de1d4457680bb15523b8c57580af15262bbc41580bd0df2132457486a70912058c6838a7a899302ec5548055015e2a4c4478a7b06ca132416444f786ca223c8d684c99a4a220a05ec0bb155202bc5498aef17d62bbc5768ae7099213dc05e8ee315d601542fe8ae90d4e141c40d8acf10522b8c3a088528a0f02ec55480af1526031c5ad884089ef015457780bb15523b8c5758ae1015e2a4c5768ae70bfa2ba435384c9054a3a9c4d892c3090613dc3b187c30f8a13946be834d22c113de5778855110513265738aed00aa2bbc31080bb1552015457084c91cfe13247718aeb01762aa415286a715ce2bb441589b110f2141c3b187f7101609dc9c684f68fef02ec5548ee315d602bc5498aed2586120c152882b13620a1413181f71eee236476b864102861fda283caed15ce132443c887f111613247718aeb00aa2b8405d8aa9054a0a140fb8287015e2a4c57692c3090626c42ec88330a0e415446e8ed70286231a43fc0bb1552)) (q (ReplayFast.packedGroup 6 0x1fca007c3650026003c06d8365053a037c7fa823105f9037e0038365053a058c09c9191164620ac58c80df13ee060c5298b110d5e3ba42b48489163d056600980f5000a2b742118bec81bf0d9414b81391b264644007800b0bee1354265815905ea037c1d081a700f21d340f14159800e04e48c885f715f6003c00584cb09aa0d942ec8d931646004c72b81e300f24b1458f8acb103e082209cc00f01e3001c3b18b2306ca0a740b18eb90f361ea40d88b1081b74854061c2f507fe0bf2007c365053a003c8c8931f01f2340a007c00706ca0a740b18b2310562c643b1800f107605cc6e98a5316221abc60e400f800e0d9414b829d00d201ac00a83d70da215cc05880f1001e1e54348868d16762c7c52980c3019a395c17a91d9041e0e8402c88bd094e128431b8efd1e61030e003801301ea145459186c106ca0a5c14f829d02c60f3c1f683f301862b2c56e824d1b5e2adc6568422819b19d441081588187001c28a83b5164627341e783ed07e62b2c56e80cd1042142ca238a6f028a064a007c06b002a0f5c2b98365053a01a43d88187113a0242002c0051782004c9cc4005800e200c3fd80052506030c591800f0ec62eec3cf878f06d22c4458f86a722fe2a22065c0070ec6093c591400f800e04e400292830186032c0ad871b03b617dc38c84d10726075423880590796036c5838b23100e1ad40078b110d26397c17f831723ca2adc45e8a6f054a1b549fc8284801f04e406580052506030c38d81db0bee1ad438c84d107260da4139800f0cee2a240038c33053a22f4048818682b7032c38c80052506030c065813904e62e842fb8b4b0bb2003c268917908fa0e4c24f81af06d2397c0ad820d000e2c8c02a932908061a4c5448c33052e2adc45e8e7b0da60a34193825c82b7030c0ad928284e70014061800f0196019e033871a841b2a240f1c007052e0a740c38e2f211606843f988bc8273001406180932505036e00280c32506024c00380052506030c065871b03b617dc38c84d107260da48bc8b4b0bb2036c55b800f014e2c8c17b82ff02720ab45374139800e01545918ab7250620141528e0f027219d40d386df1d95036e00280c32506032c38d800f0e32029c5448c331b25032e003800f000a2c8c061928301b63afc3a1873900562c7c0f1831710b217445a585d91512541485280cb1cbe018c0538393258a13545658efd0413108c6c441e3800a4a0c06180db0e722a241b2820881b71c8c00280c32506036c544836503c6082682c81a683c7001c00280c31646200c6558e2f0e15069e0038883034e222a0dcc0071356069c71c415b9b262a2206dc73d000a1c8c00780c32506200c544836522fa220c3f080db01d302440038b230e16479485281db0411036e00380052506030c8c88b23100648bc026868b0e16551c8f28e5e8107233c4be400f800a030c9418f371511003644d863a800b004c06d8083017e003c06081dd000a1c843ad8071173611e41c881e306e50016041801301b6003c06080bf017200340ad800501d1056e041800d0026036c05f89d5163e02dc00780c10172200c58380e90e461c4c2c8930309b224742c4813916dd03a68c1919d00b2002caae8eb4816f001c591400f80262c9c003801301b6020c16a8b0708f6005405f80b910062c8c006896b07fa1c8c6b08b1f2446197c1e783cd1d52100c00789df03b6046458840838106001c00980db02b603a417b82fb12ce07545e293fd253e06e459480b6837303ec2cc863316cd03a600981b902b6036c40280e90636479418e8473250a0ce47508add0b360be420f85228373056c00980db062a4b1c2398bc91d420be40dc40e982b6004c06d8a8912f208345b380e90946558417683630dc508365e4946908f2078a0adc01301b6056c23c87170e260bf49cd82730015056e2cc801301b6083438a8ea10b364a7c0ad8b66841b075417d820f0e3d020e00980db08f6301c2cb808305f20834ad442f9800e2c8c9fe929f15f6155456e420d89b207549c3820f05f243a411d800e801b004c06d80b90b1a003406082d5041a396c226420d8026036c00680c10b1a02fc106800f0476533c25691d9255d0836003801301b6003406082d5164602fc4ea9223160e163405c880309ae27ac1e784a900b235e49c3400d8b1a004c06d80bf01722c9c0ee8bc90e3e275425691d9001a2c7c02c92af160e0834ab18163145e2dec7128b10816f020c00980db016e03042c68bc8816f004c06d8083071e03b40758967016d0e3e00980db071e0774399438f800e166c59181b9156e0f2423c85990bb217bc1c743c98026036c00589791511020e00980db08f6020c05c80bf111a001c00980db01060b542c5847b0b3620144018b231056488c1e493fd0b662b7429083cf036a11bc3c38b108793001c0098b23163e20144158afb26fa362429d8acb080627ac1f590788107001c00a859b164606e46038ab70bb2020c2f9838f9aae2bea041cc070026036c1c795a913e24ff40418392871f276c9fe93af1ce20754107823b05f10b5605f80b908f60014ada94cf00b211a400541b98026036c16a838f0372166c0ad41b9800e0b5400980db100a2c8c4158b67180e020c1c882f7079206e2041cc070026020c2f7919b001a532a0adc00715ba056c59142d5800e004c06d88071646) (q (ReplayFast.packedGroup 6 0x11d402a45c38b8601522c6c58d00a902ce0598054817302e402a40bf817e01522e0c5c100a917be2f980548b7317bc02a45b78b7201522dac5b700a911ee2da805488f311e402a446b88d60152239c47b00a90e8623980548463313c62f83a106aa38bc14e82fd026a08c40c389931356003a255c8450955063e3b68dfc807b00f40c7419d833a02da39ec8451c751cce00f8f748e3f0b2ca924715a6d63a021f3c84307cd1c2e4168b388def46ec4cb46ed8042270a1b4c3690dd91bcea4f92b6863f09c45fa42d7908a0b5a01dc03b063d1ba61ad8a4a8887110c05b4259800a0962372c7ff1a011b8e37280b68d8b0a9469f40ed81da2ee2339c5150ce51ad61658d96836306c405b420384060822354d1fd016d1a4638580b68d174afc95b466f85963a7231fc511105d18e63628a2c8c4f0acc31346378d422f4a319c01d1e4117f61db8d9c8bf71b1485045f597ce2d0a0a2c01f028916ce0108e948b33007c747458b80423c4a2c4c5690fa5048e2b4812288af1b4c22b45738db638622b8c7971a1d006645580188a531b6c294456f909218fa1cac6cd072907762ce8df2831720c40c540a783ba029a1aec89f06b9158644886a88a0337d405d44cb911e269a256c0131145129e42b8182887f10fc0b94095812a090a0f3c1e7027d129689f80f48947488c05b449baaa6093a244d3d7041d11c6a8680ba88df4b6c1074469a3e602da227ceb7017511364ee824e887303cc4ae442d945609ca215c81d0009108e647824e883f1e6402644058556496a1ffcecf183e0a7c97143fd8b3201521f9c6a70d0507660028b1f03b202da003c0071ff10fb6003887285e3001c17843eb800e3aca1ebc0071d3d037600380dc80e7001c03943d5800e0f521e6c0071db90f260038638874b001c215438f800e252a0f7c00703dd0d26003834886e7001c2024371800e4db213dc00704f50dbe00394f686d3001c9b34339800e41da193c00727e10c5600393f285f3001ca7e42ed800e51b216ac00728590b2e0039354858f001c9ce42b7800e28ca156c0071fd10a3e0039082851b001c1654273800e294212ec00715f1093e00389c88487001c55a4233800e22ea107c007162d083600382c68413001c58e41e3800e22e20efc007104906be00388bc8347001c5644183800e2b6a0b9c00714d903d60038b0e81bf001c37b40c3800e1bca056c007165d01263ee88c08027030c0c181730092004c21180ad000e2b6c74f8d7715f102b60098423015901f613b8b768093001c0248183018605cc06f8b111046068c5918007273a001400980f50df220cc95d81e319060b3403e8afb160e17ec9fc87b30c8214542bf85830cc604141d2407d9066004c03e80f48347060c0b9837701d3024454440ad95f617ec6ab407d97be2bec5838a530b42167c3f482af0822306a02bc00716462a845838d2314a501260c180b70f1e015c07480b500923d0464980cb0daa058c34e82cd08b6060c0618173000a037c00980f51066273457d8b070bf62b2c5298515055e15fc2c3806f1e8e16841b880ac8093001c0748057135e1e3c03880b502e60ddc0c180c3002621d403e86d31d562d3c20c8b4522f248a47a888db1cf6126c02481a3104615bc28040cb83be1a4a02bc0e9016a116c3c7871b0306030c0b980df002606bc5a3805724523dbc36a81e3104617ec06541e395422c1ca9d8a52835f03a405a807d1e82324a074c17306ee030c009873f01d206bc5cb87e111d624ec5a38bb0835f001c6b080c70e46060c061817306ee037c00980f5273a2a2462b8afb016e2c1c2fd8b1101221a849508d5714a62f4c2cf8fc913cd03a60c18a89035e060c0b983770e461e3c79b873d01be2c1c588864101d106be3c78013018615840f18693080606bc0c180f526522bea0f1c78f0daa1f846c98881130a220c07d84d1179224f20d7c00703062c8a0d0c00718ad05ce0b981838e76223c061878f0d6a2d820b9c243156d030e3c780c31136220a08cc0131b9e03ec2fb8a2f0466324c08c83cb130d030e061889b097605cc5a2836f151105ce3c7889b0bea22020b0c0070ae1056e0039355027337bc62c8a7e81e3001c5648adb1bf62c1206fc0df11361e3c0789471112903c606f889b1751037e3c787390bfa1c64002845b002603d4431881f1042178421180df0bb215fa06fc0130846222c5e592088197001400980f5084615fc2888adc8187226c374400f801e0d9400980f5053a058c0618dd302f6060c7fa80a9016e032c2b4879522fa46442ec931f00161a2c43a869d02b2208c583888914de2bec52993f9156e2b2c99e9329085a198a065c00701860d9414e817b001e4ef417880df23220b243b180cb113e3c9a065c00701be0b2400780c306ca0a7405b817b277a032c45e40df801e030c1b2829d030602dc0bd93bd1ba64c7c2fb89db034e032e655866e8187001c1b2829d02c6003c00980cb026a05cc17e80c301f246443b180df1645032e09c8365053a3fd40c38e2f019631cc07881a68273001c1b28297053a036c4fb823105ea0e8414782ca81b701a4036843881970d940078297056e38bc14e817302720684845856901964c7c69280db072504e68608e572b91032e1b2829d02f6003c8c88b0701962c42024c0492b7e1fca06fd37510564aec0b040db8996) (ReplayFast.packedGroup 6 0x80469c852117da04fc47380a902361b42148c25d09be16744478dc30d963ba407d800b0ae235440d1420190920804230857e843b10448224201901e2fb413c8de683ff2acc76a8ab08207083c1048725256d02464488d3680cf036c40e806680eb005c56c406780ce036c0488075182a0ae203ac33f06b60b143d48579104219dc03a409180ce036c081835b067e19dc41093bd113601d657d89cd156e003c5508b19277a1ee405b882b160e001426f88630a2a0244693846914a626dc03a410381b6388c033800f09be0ae444e87951136222c41080b7160e2c645508a530e5a1cac693851515f6273455b85d9034234d46ab81ff11ba167475588f302062b2a0ffc82b0bb22f92033c0db216a019a0d7c0b7010a2b72033c7230f3e004c0ff82011b260d940338c25035d080600986c3103a06be62e81ae83ff1c8c3cf871b016a004c26f886310b2046499085f7000a06e40059191099e3a6c92181ff0d36208c0f48201052617841488087104206cc17c80b715ba2c1c41584430a4a26dc0c2c5a50b6505f60a0821d14c622449048d368257050410e812b14c5036e0a0821d14c6036c535812b913616ec52b40dba4ae04ac0b980db02820ffc0be86550f7208745318141030a55e20bec43709be14540b980db14b608745318e210ec610a4534831102fa29ba21bc4df0a2a05cc06d8a5b0d6619543dc821d14c610a4534957902ca0c440e0876b024220440a69163077629bc19f8763133d10a610e842914c5061608c8a6e82fb22442b083671bdd04663cf8891262604644d5401582fa061438d8721002a1d1c268847c8623212409b421d94de137c40d8a5f0b3a05cc3fe8440828305cc4158a6723622994350821d002629ac0a0876f107a31520a0c141101a201c21b8a63043a004c53591b114ca05cc06d8a5b0ff629bc37c8a670d422db4415899909be1b5c1888b6f11a6197c3e583cf09ba12343068385070e344419f82cf05fe29640408e5905ea0bdc06385a101aa01640538b5b196a12bc2e78a5e8c1b1234307860d146215fc4928dba86231b5c0a0843714c608740098a6b236229940b980db14b61fec53386a116da20ac4cc84df0e5e1cc43de8105130223844968105101a201c5188257271a1f24188860f0c1a49923dec21d0e46050406d8a5b0ff629bc1c28387067e0b3c17f884114b11b5e0a0821d002629ac8d88a6502e6036c52d8a6716da091412687e90f7a1b5c99d47e9849a0914125817316de048441242c389da157c1618c350fd1050621b8a6314ce137c2a388310282137c4268a59236229940b98a672676058c6838a56828310dc5318a0f09be10dc531821d002629ac8d88a6502e6036c52d8b6d14ce26642a4932908220504264c7710ede1a8412b88c1126e132495087310f7621fa0a0d329082215243b88d49234a1eec8258257117e050493e483d8826299a418d1b102e62db4417c82b206a137a3f4c8c108c634c221bc21d085310dc537421d94de137c28a817314ce46c453286a109be036c52d882f111e10a45348b6d10560cd410e87630ef21dec51888c111d225544188e930cc204843f48a591b26295a3f4c1731332137c1668def118e132c1db8a6310661fa2418c4df10922664395872d0dfa26044188a591bde02ac71f8b8e906326644c087b901b6296c0b985691036298c4198a5f1716041473e421d82e6299c8d88a650d4220ac53484df066a036c52d882f0f7210a45b6899926763154093821d0e561cb44188a590ad2206c53188330fb6297c8d28d49082621e2418c17314ce46c453286a11332137c1668def171e132c2ec8a631a6a289c5bb421d824e2124749856f0e120edc10e8b42905f29a40b98a6714ca1a845b6882b14d63bbcabc933b16de0474469803d0ade354c412c14d1023230447f4429a36220445378a690852137c424817314ce46c45b684df0a8e369453184cb1bdd20468d88a65085220440078a56902305cc26f88630ad2206c5318a5f0bc216748f5442994d205cc5338a650d4220ac5358eef2af21f0c6c684291a291ffe3249173266d1776324877917f510de67d8a56881713b42af87c30f9210dc20581070c3233442d08d7c886f13b43e482452a02157c21b843320be041c5d286190bba168400d42c389da185c7a382c281b729bc06d8a6302e6137c40d8a5f1e2a16743fe8d3881b729bc3ff80db14d51ffe5988a56825715440b940db9032224c09587ff14b20d54441888509b2295c4c980db01f2002a095ca571016224c0b9882b06b6220c3b1812b14d226ac6428a668257224c1ad88830ec6202c4038a651332137c39287091ada06ec095845f08c2448c79d8a588fff137c42681731056295c1ad87ff112605cc41584df103626ac52f8b6d179d1ffe5ac90348ff705cc202829f18b60dd23f0ca2f1ead1f4e2aa882b0a1e178c6658c2b0fba2e2c51847c18f8a12443e447b3905621c23d8c83d1dfd1e3e9bf8aa6831f178c0c742559d0e095201ec03f00790676002819c8e3f211c38f465b9016196a1b4c32706d11d8625193ee8e8709c468b406780e2019a31fc88f18111816424863e82470d9409145d580a656d22bac5750c09165e2ba85d4802315d400844818aea120223ec57508f901562cb80548b23164402a45938b2601522f9d4d700a90306060805488eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8ae13e82a908590816544800f1541040e1c882f68023004495a8102822717a4102406d8b6a1642035c59b222e16d2006c89b00d601b427e879b001a1fd43f781130dc2014c13541a59b5204fa055c2f30539004695a8010805303042c94011805203d40558011146e046c39180b70996229c43080bb034a01b440d8183045616e426c81ad0df6068a115c4fd00d6229c0e741a5816e207401487230236004405b88a70156218413d8a3709961edc0d6881b034906b628287f50fde081c375826a834b00a451b811b016e132c13d87b700161c8c05588a710c20044121822b05be0b2428183330fde0d8c0d681a505290b2617f82c885bf1c8c08d8011005202dc05588a710c228dc265827b0f6e0bfc12187f50a060b2696182de84f700a451b811b016e1c8c05588a710c24adc07a8011169a082c115881d0e46082c453818310c20bfc12182c905be09ec84542df82e6060c04682a305c90b260d188a70d4508ae45392b7048609cc061853125860cc409f89ef02e5082e4538505260e082c60b87f48417229c282930704560a72014c0b700520a42079c00b0f3240aa014c50f01561c8c08d88a710c228dc33b801100520c84105832f040e04fc40c8173256e01a413982b71b4e1b54956406993de090a014c7230156046c453801110c20bfc014850325860cc409f817304ea41f412140298e4602ac08d88a7146e00a43fa87f90f321a344df863b01f60a72014c7230236004445380ab10c2061c51b802904be002c03480fb19e101a631d80f319e100a6391811b0022229c0558861030e28dc265820f04e6564413586c90da61f6403492b703461cac39681cf0c0e093c2a08575103a05cc1738d510052035c47241cfa5f218ea0c3c06d09fa1e5c3fa87ef040e1b5413540ab802228dc08d87230b3602ac27e80b7114e171c2da81830a22061c1008571256e37440d14187823602dc2da85c70306383410781cf017602ac008824301ea4dac00385e90c9214440f488430962061c102881d257205cc13b8877068a01cc0e3846116bd0816421834310ed0806036806b0f2e1b24962807903921fcc20e826b040a19d440f8ca8839f28dc08d84cb016d02ae95a80aa839b1f741f340ab8156060c287859b146e046c107824f016e4adc1e684cb0b6a3834395872d01760c9c2f481cd040204fa0e6c20f109228dc13d81cf2165061e424880e81570ba408d4011886e0b24391811b1166004443080b680230b2428d80ab023622cc51b820f0e46166c05b85b51c1a1734288826706760b7c087863102ee1e641ab83ab053e0aec15a827302e6023437f86df256e05241448275027e264c8908011039a061c3e74357821e1e64265936b0ec602ec19f884924810b7e08d80b71c1a099c2da8511146e132c16488b3041e0ebc695834f1a5e05cc09f82df01ea4dac739433b91661fe4736863106ad0ca623d85b700b10b2628d80ab023622cc39182c909fa0ca41b7863b016e10e41d18c0318ca08b4a4d84d3095d0ca608d8b7d016d0b7e08d84fd0f2e205405b42c9841e0b2432192b885930b7c28782c885bf060c411818302360b7c174c5c7016d0b7e0c182df0e46046c1748a13016d0ba640d833a85bf046c96385c510610b2651b8d2f0156046c45982df0592317497e813f02e60b1c11c42df85be05cc19480b685bf0c9c11c813f226a20c211ccb79041d02ae08d8a37041e093c39192b5016e4adc265872b0e5a02ec40d881d030605cc193850f0c3a0bfc18c813f04ea08e4055800b0cb248e2055c8430bb212c42dc82e901560b7c267461d91662184706861f0c3a205413384d906af34bc1d74239903a05cc40d818306ae023445982ff0632300c09f8503047250f4a2146b18c921ac21c5c8b3071508e613082390fe920c639185cf016d209623d85b71a2622cc73687f907224f4a408c4fd0b7218ea07bc1fd04b603da3efc8ab063221847068267248e1fe473687df0c621fee6a2800a8fd314146d146ff8306153c29143cb879640da172c173288604fa055c2e505c602ac37f81c311b221dc2f588c08f3b3ec42c943f18a220b1c40741ab801606ac1f8879c8e8f09ec14e423b8dc2351c3f8823b046a0bd20b5c649108634b44fc816b06fd071e10f81c68e23120c3a387108f7b00cc73e46d18b861b423cec0c105f91d1e0dd92c305e914fe29f813e8923124424b91188e0330ac02444f189e2184236bc3d71b911a9622d859082374ae408d8437041e02dc39686a48da3170402c46c3987228c2352c51b101a097478a881d02e6023413b8f2f0b5216cc29245bb915209a42248d46800328c449288430c862d7c6868001077e1ebc34486a51dcd046e21b820f023616ea306c0bf05ed130604682a31eee35d401184c111b1173e454957e8b7702ec4218643064e3b4a2bcc5a90cf514fe13a84d1903a05ca174c2e905c602ac5a444cf90860ba438081bc886f0a4405b442987060ffe0828e4280bb357402e42e782e63064147804d04e50ae617f82e685271684721411b816e046c148c81b0305046e28d8f150caa083c05b810302360f5c26f85110e460a4c14882c68527097426f859d0a22223c396872b0c86093c4418a3704020d9409f411b84ba137c2ce853f0caa083c081872d0e56190c1eb879d0f2a1e6c163800b09be14541078849049e) (ReplayFast.packedGroup 6 0x2a3c3adc43b07c2464a086c927120247ac0868cdb1f4e16b4323916309d217ee6eb814c8b7b32dc1b044c3903629fca198a770986207417344c3893644340868f4a8913511c2d643db874a2b4c53c876d15aa2aec4d687730ec620ac65b836115220cec1ed82f3018e0ac47e9885708750bce5ad82f287b727a440e8f41289651221b0c6f500da17bc2dc800b03b60d843ad406d8b6a01b41d084732586016401480b912cd080e40c82b1103600ec1ed8a9d0dfe20ac4238ac715b2156461c8da916060f7c37c910d0a5e080c3208083087b086ca3d8cbc87b7206c01d83db067e0d1472c843d10322b1c56c860716060f7c56c85592752358c29780c5288e237c4b085ad09064b0c3fc8058887b2b644358819158e1be458184c313c2020a1edc81b00762a1440c82b1158e2b642ac86f916060f7c1ed8763158e2c0c1ef855910561be4318910d0a5e16d410188030c8221c458685d900da11cc7a08d4100510f6e5d18803100a47b4a23820396060e9456389c5241a080c87291631c3d020e04187848077206c01d8271087a083c58d8ab1158a2c5454d848915ae5224415886f188230e444e8a830b7a2934157824d1e7e444c181959707b6443c2fd489d841e2ac44e08b0107be20ac61c8c410a1e511c518889991822256231867b9fa6336a294c5a50cf510f640c843c89f73d04036443d8076206c27d843d10563a445128767229a525c663953489f70e9401d8607103608246318b21158e2b64581855907be190c2948d190e5a0f1e56c89c509024ea419c944711c9005e421882b002e2b4c52f864316de052c0a186d8804f2b1c56c8559162a210c4158b030c86009a01dc819007509be1e885f480770b34303881b103a10f41e3840509f600ec4038843180a30bc5808ac515ae3ddc086403b887a50cc1e3840509f60c9c44e803b04de2f6c28880271016190c7a785e919da2ac439e88af1eee2602013c8952312009c90682811f5100ee1e384051132202c3218c2f15622b1458a8ad70076043244ec43d074a0f1c27d832713722ab45808ac116062b4c7d1903119da310401d83bb1c8522661d29433112a07fc0138075241a0f7c00f81f70672143c24b87ed11c922561d286610296050c29486d9158a336c56b46d99af645343b388e30db114a61018ad889f70094783443da56e083c0d18209198e060a137cad704de2b620dbc6cb036e14a416284fb087922362658a3689db2d143d48366881709dc46342b786824222149c6411056157c205877109da215c15b829291172a740eb8b14836f223c0db488586222a0a440cc930f3e05d406f869285270ffc149861890ff050c33144c9905614ec20884c890eb0d946784873861a118a42bc72f1a51215608285a1113121066c8883d88061a5c146829690633f146458cc8905b3f146524815877e33223fcc0b905ed1f667e9931a8f9f088c1f5479b93a20e148b088d9098a230410b83ea886310c42178e928d47184c81686a285bb0b74555479787420154300c601017e27523b7c5e9063d1d4e52e8a670e9714542f48d8e85830c9c2f482c08e8f3bec538473f909a05fa36cc1c7178d0b7657e8343152906f616e81bc81ff0b6c5af846108be2d0a07dc6d907020e0c11f80ff0ff21fd431d84d90aea2dc407d8d208dff2c841a18a9c8db332dc55c4235870208d41c14631996e2c822c2c807101a1612316cc431e39172e3b183a68b8f2a547878da8894341247d0886c89031204558826f156512062f48cb7209252241378a9c88eb128424042a988ea0aa22b8c3a100a9135e55c82af14a91146559816515590f0611f86390663058c3e742b78c821dbc5fd4235820235f20fec4cb1635044e04f852481e31be42e380f101ea206408986d50da618c413941138df220641e681fd027e16d42e381830a2238343a9859b114e00441278113046a09cc13287f10bd21d8c65d411383fa04fc70687530b6a229c3fc87ef04ce1d8c1218863064e044a11ac5c70a0a18c20fec0f10df228dc7068753114e20642e592c301ea171c0fe863104e60adc13283310e8d07f636985050ae21fe40fe86d881e338343a988a701e2141464e827310324adc37c8011078103c62e386f900222064078421181ea084440c81a3256e1ddc8da421181ea084437c8011046a1d2c95b801904e60f0640e8d8302e508d600c8273143220640b98d83256d084607a8019006e14144538777105a218c37c80110b6a38345be881504ce1d4c3fc88190d3a4adc37f862d08a21edc11a83c10421114695b86f90022135c22883cf1d251bfe42183af067e4902351c5af0d1b23344b0467188f2164232cc34f1ba518c6008820f03464adc2228182893f127c240461f816e110457d460d88f60ca419282670e7e39d41d946018172173475780c08b9b11cc38c45c5931a16a60ea938707221634300454186320d5c4d787a10722183400544d38b52169c18788cd1255133e2d3905f0a4d10e60ed8b90886f17bc2c8437588f2175416f4357935e01c438c847908e60e841c8800b258e3d4219dc7750ce10b963d082e486631b5473642f385e61c62197c71902ba0bce1d0805885d322ac2da886085cf0dd451b42e588f21c6216fc329059311e4154c5b90b210a561d0859084f702e402a426b8a2a21142a4882b018a1f748f08cdf1dc1)) (q (ReplayFast.packedGroup 6 0x7fc193814f0c0e2c5458186ff0e5a1cac1a48b151606190c54e89c50a1e150c13887b3231217b413c8da909660f1a2fdc327029e00ec303881b0d0617ec3b3c6b30e532ab47d18da9152d17ee13e82710dba27045588ad716022a6ca44850f19da26dc7e68a3108de10ee4808543221a10ec02183e1221e17ec33346dd8dba1c9ea4b914c8dbb109c240c767009634543e184b7091a13bc4aa8ded090225249c84683864e053c138881b1566271458a8ad916064ea454e86ff09820d261a482f08983190c3d991890bda09e432f8da909670f643bf8b4286f31cbc398855d10fa13044068d6e86231914319401785e20dc400b8243041e4adc9088272802f20ac767801706222ac45808a69149a4d3436290eb029235541ec880b0c8e18cc144431190861d9c36e87c50966092c9e5821989ea1b620e6c64316dd053e01d860710362074071814f16362c843928b08829f207440d86070076038c0089579080a01d40ff8327084e04740e680110a862c047d188430e521c9c6768c41143a28c4460910b1eee023c4808955051609dc27790ad029d073600884230a1e150c39287310e5e1fb40e68807098107366768c412b2d047600884230a1e150c58a8b0310861cb43958fc5099a1fb442188d911ca17a40e640e3864e0b3421387ab26ea02b407182430176060c95b8173041e143c104884301ea3b141278c4111d2203c74983d90815038e0569375064e08644e88b1b15be2c8458485e11c2e2c4c53885431e0e27f499d8b6f03820f8408e814b11a613bc45089550622038a10cc2ef015a4dd4193849b11461f1410c8aad16022bfc532876b229a017c3418405194a0de48ba421985de03149ba8857180a2ac4557821914b5228e1779375162a2b645818b0d14d6210c7eb937f0c6e09dc0a595a5038e33623d5c327059a1eac121820f0176082495b921104e6082451b8d71229922664218fc519ca1b623d5c89913a22ae458d8adf16422c242f08a7108e2190c2a186b31e0e2dbc1f08b9f0382332c3b588a106223ddc3d548a187b2102c4744899864e06a444c8aa7180a2ac45568a5b0a1e04dc22886b304ee052c36c48998352109c42b8b011f4629fc8a6833f19e20bc4a0248578d66226400b85430a1e1f143e18245221e215a090c6b31086059409b81210db1005e00b8ad691331acc24d856d1fc6150c20286c504fe200c4228d430396198432f86f791ca32ca13fc6b30d8a143c3ba877309ea0cec47487a7011e1bda0d4cab3138a2c5456c8b0306e229ac4218643031a10149bf90b9011a0f6437689a3081609fc5c6891f0351215e0e088a08d7f48441398c47146d1a2e7d08db51561130e4aa84c28693311c542403b903200ec40d81830692207440d8183217205ca086c5b5021900ee40c803a881b102c14242a58c8246d42068f1e807700ec152410d91ae043229cc5110a710d861138adf13a21784a238cdd1182118c95042a590362b7c012881d1ca1043637a885705e617bc2dc832301722e54005403b80760434552881910362a9c55989a50c0e2ab4152868b151a0d844158fcd07be156435f850f2406352c0628a31288e230449385ad08c63bb21b0cab310362a9c3038361134a21ac19d87378ab220ac2879057136e22fa345caad054a181c40d8aa715660d84415873710da17643454737859a2acc3b98f108d1703148da8857155d0d862ac86bf108a228a152c81b154e0f7c55985590d7e2694303850f240632dca2388a317461dd444c833a821b20640864203a586120c255410d821a080c01d83a5068a0d0c19f882b103650cc03182a506c22a5c4d088bd151d0d8640d94330c0e0d8434589a91582143c06285b511ae2b0c3208be9144e23a440e8a5d080a102c9bf8f771a8622e2345c361286620ac37c8e591c1a231490180c500b625c446b8aff0d160a6c206880b1aa6423c39b881d1ab2299246bc7a30f420ab43c248c59056181c1ef88d7114621b42ec8857190622f61ef850f11790d86462836114ed2316a1988c506c303141b048d7905621142888bdb1e9e21b4a2385eb119b2304465cd7d08c61f12462ca7f133a4eac1ef88bda406511c45dc8c1112b118c20342a590362aec5699535236a03141528ad510ae1e8c3d082ad8bde002a031d433067e1d8c3b6877310ce21ac19d88c111ee2494152889500c62a5c4d08a8f27420ab2031c33f0df20d840318ac1113b3d3c25540638a223a1428580630e32116c7a085870b7a04c47d440638df22d6c5ce82f70152018c97a8586912b50cc53f8a77133a4eac156c3df288e2252152ca9114f22b541b08d9108060ab414b410d903220ac01d810d054a36a4437802f152e200c42285d910ae1a2a152c03b0406043444e83a5103620ac303943310de21146a188a3135235a445c910d054a207452e48b9880e35f439888b79e8a1f22451cd43100a200c1ef91ed19b64834a2385ad0e62007c346489d90362b4c40d8abb105646d4a9a802f018a2b542ec88578b6a1e1437a806c8f0b1e8c3d084fb801602fc2c9417f908e05fa261c46307b713bc6be87ca821b206c01d820307b61db43b1882b0986043465b8361152e41242ec84fb0b7b2bfc80f869b02f6037a086c03b04060e9440d83db0986206c3ba87730ec6181c19d85bd05622304a19849b0a1e32dc8868463021a) (ReplayFast.packedGroup 6 0xb344e884270c0e207453881bd039709148b9830d090106f61a6910d08cd06a605d881b16421acc56f85431572274401d84270c0e04340d48f4f117212c42f381c1010a1c8c25a89af215a002c52a836319e106a6086881b15be02ec2d28ccb103a023c538407381762b7c2a185e1064e337c54580731626230c3b8864101761acc56f8543064e178466f89d10d8a06a40e58466835302ec56f854313a24dfc4508d1d081101ce3b182cd01761acc2a189d10df219dc0868bd71e9e295466e8227044a3efc8868f3f00de0524040405f864e01cc121805f027e36a4039805f064e08243b68763146e03d401d8bd7103a0b520b7d10d08c61d6a039c05f02fe0c9c01d881b00e605bc4d28aa715662ab4546850f0d6626dc43786b51f9a0cfc0d48aaf194a31520d4c81d19e22e620b7c17f02de525c5d1416f903605fc21386072a6a36a4436886f0a862a744d085ed068a1acc46088d112aa225402084ef215a1f2401a837b1fc101ce02f803b103601cc569925115fe2c0c54b94970ec60cec0d4816f05e106a657f8aad137206a40af8f3f02de29220d4caff0a8612cc88787cb279605be5eb8a7e80e71d8c02f803b00e62a347d28a7517ae20745cc4157877e06f2039c05f064e019401d8073015a206c803849b02fe1be42138607116a17a42f681570562053619d89010bda1dd4460886b0a864434231827f0299055e2878a9d161a26dc3c186411462249465288bf07b20f140b792a080e7017c1938763007601cc17886b317ae2a12039c81b093601943b1817f007601cc3b987751182055c13e84050546150c28781a904fd0a8ea248bd714f1055e1588156829b23044aa846307b60f84887814d0ccd055e032881b00e6055c28785430eea1dcc460833b093605fc40e8a59068626dc21d910d08c5053632f86470299055e40d815680e719dc0bf86f9153a1bfc21e882680bf0c9c02f8073103a05cc40d8183256e082412180650076031408680ad0546031408680f50a1e0f1c2f684130a8a377a1e3c6f9049e031408680f5078e201c213860713763ddc233824509031f0445b4467946223044c0846307c237521e3c0c518824f74150ca31124a23a4320850f1f8a203c652840b07b20f1432f816f8916119a039c05f04120c9c032803b0ec61db43b9877501ea04342f4884501ea206c0c1850f256e1cf451b881d17ae05cc17882730292093c7e28fd31bee01ca0a7c2a102923f140b786b680bf0b3419380650c0e206c02f89a5154e2acc55680950d66143c0a780c5021a2074557840514b619044dd933b13f20f1c0bc81cb1a86050c47284cc878f3c34437414f95660b347d287730eea04346408cb680bf0c9c03286f900be053c1e3881d090226e45328543080a031408680ad15fe0af440181cb13f2101c2598ed7061607dc70744b3892a125c6a542bd944e143c6768c41146223a420582bd2311120640e83c7029e017c19380650d6600ec21386071036150c24d80c5021a120440188071a86101408685b510361acc24d850f0a8600ec21386070966299c4fc88b9018e4434a238b5b067e0f3c72c805909fe0e8425744b38a1e1b147bb88e51add120628785430d6633b4620805b118223a44868955112a0104a2384ef07b21f0c8568657101e049c2058e2514cd049e093816c878f053c02f832700ca00ec2138607103626b42538ad3103a297c20286c5018a04347228ad50d024cec4fc83c7100e10fc1a282450f921f047a4443f9182221c7738d8110e645d21e3cd951882069629a882c829f017c166832700ca00ec21387630eda1dcc3ba881d029e069457f850f021a21142f480850693233c40a850c834b1dcc3b684270c0e1acc0d28803100a21144328867021a26f47f284a50a86443436280851a861d5446e83d9225906963ba87730eda06944de8fe5094a150c287827f118206a63f68462834b1dd43b982cd0df2043419d89250a8622720a7c81b15a6297c56a8405021a211428a8fc500b629e4486816f17ae047652193ed0d6d017e19380650df2181c40d89c515b22c0c9d4881d14d6101408e80c5021a02b458687c70c82017c6df882c823b150c581832719be053c08e80ac829f271437c8607029e21143e3414f8a860c9c66f89c51f8a047458687830e8104b62dc800a823b1be433b810d01060d143184065829e09c401d8607103604b403280bb16362c242f08b51026d0196193811d048601940d2411d864e0d24253843f0ece1014559811d03510d261938729064e109c1a483c7156207fc24043c7864e09c41e38ad714d22a6ca44840506021ecc2f4846f900236a21e3c349064e1c9436e434984e22c549d48a6b153a0c5632193fe825b053c138803b084e181c40d827d069202ec4e88ab916362b7c5908b090bc22a8c39286b30c86059409b8279062a34641ec8b7f11fe25540a684ef0ed204b20a6c7cb1bae092c0a64349864e053c01d834905de0f1c0d28242878f0bbc40d83c70bf612cc23745fb85de02b49ba8271134a1a2c557878f151a017c13c8347194912ce17784b31b522a6a259c0ad05de0f1c21386070e4a12021e3cab31b522a721a4c3490486083c10486bf256d0d26193814f0bf60d2440d807503fe09c424d8ced188223041e3846f8e4e2c021e3c5430e4a118ca44846f22190d262fd881b00ea))) (q (q (ReplayFast.packedGroup 6 0xc7c288825f0a0a21149ba882b101e320c1bd827707d6073c2a1803b103a0dec288806d114e3d3c035886105fe03ec1a283cb161610de6528d9087970f9c1e543eb9b5a03121e5c39b1e9e0f1667288d8873714442d2941c86f7418c062431f95ae56642f4804a84bf21149ba9433037a097c65b83450bd20f2a12fc5e92b6101ae2cd8e0d00d614840f483d90c65073e3918c3d0cc2197c0638b8c837b50cc56a90151575030e40e818526ea20ac40d80c304e206f45538a5b17862a320dec0c3030a20ac2da881d063e17641388593036602a41a18da9283e418a061c5b5007620740c2806d114e206c096837b10c24b0c10580c3037a2ac45568aaf154a1ddc3508d8a837b140c17f81bd039d030e0618530841716d4453812d10c24b0c281837b078a16e4105800a837b140c12f84050a061ee40de425f8dd6369c1e287ef04be16e43db41bda6ea20ac3039433037a0e6c19f834507d61764ad883cb905621b46e489bd14ce0f2c9bf43eb8b2211ac89543cb8efa21ac3d688e920ae102a1cdc87119d60e0a0e7cad72b32012c2ec81ce864314b454d431581163cf20f5c0331e09061e41589b718722e8c3bf8dcb11d228c4463815f07b20e04a238e9303e623620c2c03b00da061c0c28271103620740f58aa715622ab452d8a8d0a220c520f5c187030a19dc3dc81eb06423b3c65b949706860fac52c432182f62fe465b41eb90362a441a18cb683cb11842c24187830a2074138881b030e2a9c5588aad14b62a3413a81e4830f207445381850b6a0ccc0268ecf04e219dc41587b9030e06cc1a181eb060209d41e58da9187251ec10d839b010507ae1a182711056299453489990642150c391872b10c20bfc886838303d60e021e5c27110560c841e58065152d0f2e13883cb0c8635cc52643cba1d62dac9bf432184e220ac5328a691332296451c850f0d761302026c5b50daa05ec02686990f320f2c21b4187903a20ac40d8ad31522297c1808bf32a6a290c3b1804c830b03cc422818706422ac45568643103a296c4d28511103602542048a3f0d76052409b827719ca198c0c284cc8813013467883630f310c8640e80f3030e32dc1a2833f080a144442282cd0cee1ee4678832107d626e458085e9010a33b46e99187102a03144748ff5081602a49bf87030b0d0fae1a28511108a0fac2a185e91856020c6ca43eb908a20ac32183eb0d760524875872d0e5613d433183d90c661bb21f5c3450a22211441589950bd233b4418873c864329a42a185e900961d8c420418781e62074166881b15ae2b4c5538a5f196e0d1419f8643108a14542f48cf1148643ac02586fd0efa3322079c8a70b6a0dec3cc804d025a218419092c3030e140c29880f30e9e1a3c14e412d86f616d461e885d01722e540968592869320740b9873b04861e3415e871b027e05fc0dd8c0a80db01b451b415d8e76229c5d1876302ba38341a4433386663b9211bd26714c901b640c823700da2a2c01d881d1bde3874165817f10e2176465b873b114e16d4430879d036501b6545803b046e0f1c422806c878f1cec45385b50f2e3eda036c03b046e1cec912881b114e0f1c036833f15023964706886125861e5c1ed85cb03590f6e53b86fb14f101b601d8237059621c45d185d90ec6057465b806c878f00ec11b881d0df20b2c3dc8677057a38741e38ab9095a2c245518a7113de29521e3c17f077f1ad461c8a7505ce020c10d838114ae0c0453942bd8f1a1cec45389af02ba383443092c30a0622c436a8536846f206454582370ad616d401d82bd0a0a229c1e285d92ae108de15e803b046e05fc1df86d30a0a229c2da8d7f0a3a002c2f783c58c764f9c2c943bf8bd219ba11bc2bd00761b4c28288a71afe1474005837b046e172c980423780760af428288a70da614746bf800b06f6172c01d88a70a3a1fbc6dc885d1cae08da1bdc5b506f302fc2f7859286c30c0440042bd95160af453a434990c20bfc96183810a06376215ec81b103a0b9ca19803b0f72181c0de8a8314ae29dc53f93ab14f23ea435c83df0c86198c140937e837b201c4228843180230bc5628ad716021ae43e3403b903200ea051c7710a862f7c353824d037a23044aa82bd00860c0c1ed838703ee028c0cc42bd91b2095c259859484af443c7a240738d4e0af2032c46f208d017e28888450bd219b40428ced18820d2201ec38518e20e0a01dc05f01762ae4158803d00be02ec40d8b0916421acc56f85430bc22ae403280730076070454582a3215a295412b8b130c822fa2151c4b5096e021212bc0bb16422ae44e88c4706f229c201dc06500be2c2401e80731546206c5908adf157200ec05d86b30a862744213860702de44340de8341049a23a446a80351fc105be45c872f080d01ce55180bb10362c843598adf0a86178455c89d1064e00ec213860719be2a2c0398b130ee205bc52a824d035206f61828387019e034c66541a99182119c02184c282df2a8c0c6860700e62c4c3b880bb0d662b7c2a183270bc2337c4e886f9084e095c47488c111aa05bc01a836107c23f84261407381762b7c2a183270bc2337c3b186f90cee2f5c52a8cdd01761acc12683411e0a028c1c2403d80be2ae405d82b100be206c5848b210bc22ae4032803b00e62a2c0d48b1307d602ec3598adf0a8600f432085e117d2) (ReplayFast.packedGroup 6 0x28c47d7813681c744bc6f640279056009c41580dd0b8e1d0c69982711412128454e409594d2280453140698d661b144158c4113fe13d45188b871f5e50fa026c8430431005e40c803b002e144400380dd108a20cc16680690b3620740268523011e0b4200bc8190076001c06e881b00d2166c2e185c100b207a440e8bb5106603740268677002e2edc2598e012232108c9d985e307be0f6415188d91912021200bc0dd002e3e8460288351b2901a601d80070466037440d8069103a218417f8bb5105620cc202802701ba013400b8bb70a1e4ecc0fd406d8bc6210c396870111b101a601d80071056037440d8723103a009c00b8bb4804f03747d08c051db5005e06e804d059a005c0c68027084e038c5f38d4c804f0e948dd8026809b30047f187db1b29009e2878833022e0e9473c80271dbe4ecc1fb8db08077001c06e881b15ae2b446998ad8800f206c01d80950176060c0038819256e01349b58069103a05cc09f89fb01e901a601d80950176001c026936b103601b417c806880db00ec003873b040501a639d9225078e013407a881d02e6206495b881b0486229c4308069035a1d8c0c18511108a190440785e9108a093c13b8877068a10da034d0150345013640e817304860af409f834304ea0d22003c0070023206c17c4007812a02ec40d8183000e04fc008936b041e20740b9827501ea19244218ed280230254003813f041e004402680951036060c288832703ae4ae2026c09509a1004604a813f017600ec10780f1114e207419980950076206495b881d02e601b4026806904e5001e04a80bb0076206c03680f326d603d4003820b0306144440e817310320f3495c820f108603c400888a7236a068c28281bf10c24b0c15c82630e0d06fe40e817310320f3495c8c3d018e00440c18511041e210c1278fc5057256942b783d90b6606fc5a1420b81ea4ae410591b5034503ce04a803b01e601b215cc80f0ca61992079c819103a05cc1e692b90022206c0c18243081209cc14781490cca02343764095903603cc56f854301e62074538881b15be2ae404a8aa316a208de1809490812b206c01d8095103a03cc2388819161214045388adf1572274439d86f9114e1ee416682bd078e2c4c2888f4f073619044148e1f03d222bc4d1814b1c1a201c5ea866310c22b341e783d90a3e4b0c282840b095e23e422d925282bb0d3411387ce81e700ec04a806d01e615740ae42039c1a217c0ea88c882bb00ec036809501e6206440e882b046e05741018aad155e2a344fd8a5a840700ec0368095046e05740bf881d0df220ac3dc8203057236fc63d8a31122606cc1a182c1066b09d4180909b1a0901ae7e28f4f00d50ae6a8d8a9914ce209c5d1821b28f5080e0bf873b114e06cc1a190491b5217643b19017040505760798819103a1cec37c882b114e1ee41e388450a2205744d28aad155e296c20286a11f8a3d3c1cd806b10c220a417f875f1c3d057640e8405078e211415c873b114e057419f8e591c1a21849618483108a36fc63d8a31124a0b3437c84aa85c723a4518884510563f1435088af0ea2326440a840a8573207440c80f3078e1444422873b1056229c57f84a514ce3f147a7839b00d6218417f81fb811a07ec1454237807601b404a80f31032207439d88a70cee1e3415e887b0e360b640dd86d3036608dc5568b5314b508de0bf803b012a207439d86f91056229c3dc8343209236a461c85d90406020c10d947b0581080e2da859310c202a415c40f39032207437c882b10362a9c52f840515a6080c72280f302fe2a441a182750602341498d9049283e458c11b40f390362a9c40e8405103203cc29e873b114e0f1c422815d067e3964706886125860c8c28190a68407206c40c8ad3103a297c55382bd10f60fd454840f39036207452f8405154e1be44158ad301e62b54722820302fe2a441a1827506023414824931b1026507c11bc2e3050e050c2be80c9122d080e40d8ad3103a101455380f315aa1cec37c88a7059a0f1c4228c7b1b7e0574518833f124a3964706820310c103ce40d881d14be2a9c15e887b1b322a4204ac819012a206c56f85431036025456f8b1b161203cc589823704e2207419a40af93c61a8468c85110c860d1c33185250a42035c32189e7015e3d6a1a3c3d90b66231c6f385a517fa2fb219acaa30d42190c4e8882b08e22d44538880f09ea0c7e68c8ce51ef63d7c46c4237812a2c240798b130d422c6c321881b15be20ac40e847114e2346467282370a22212419a839b09ea097e2d9847e846f00ec40e8a7108e22c2440d8adf15722744036860704162b340128bd5028637e44728f77011e31b2079c09516122ae4036803b13b229540798aa313de230a079c03b00da025440d8adf0a86276452a844f16122c6c079881d14e206160a488490a22190c09b827719ca198c1cd85b2812b206404a40ff8a5e166c76c886081f71ddc41585e90187211440789b710ee0d1c07f4095812a030c0c2882b0edd0256061818526ea206c40e80fb15622ab45578a5b0d422a9c28889a5108a20ac04a86730822203c6728d19073601f2025c5d9009503ee40e840510360614061881d063e097c21382cd01f6150c11b8511108a4dd4415880f17b609dc1f586a1196e17a46c88ced068a347c66440fb8186206c0c2803b103a)) (q (ReplayFast.packedGroup 6 0x17a400f40dd80b60ffc490803c808734641e2401f8bc6007a013c72d22c6198200fc00715ea001c57886432046206c568801f103a50949bf401f800e17b440d85f115e2190c8118ad1155626d4415801f103a298c9bf827710de0cfc1a2871111be23a44b0840b0f4e0f6404785ad0a5d007e00385ed103617c4321902315a226d43bf88e9103a298c9bf82770c41005e40c80168037170414a40178036005c07a92b71036060c104800704ba090c12780dd07ae46bc0c740178036005c00f8243000e08cc06e8043005e330419f813f064e21b442280270f461e8400580bf05ee0bf496187170b820152079c00707ad010e003801b07ad007e40e800701ba08cc00b801b0ec6009c0b983d7003d009e4228847027e1bd4021401f802e006c00380dd0ec6206c121801f067e0d0c09f802701c70974034cf330305009e37a82f306461fe200fc00701ba0c9c438401b9032006c415800701ba206c056801f134a2a9c5558ab3155a3e945578555103a101452d8e2500423654a98802f100a05e4111869f028605248bd40219376389432085550bca0084402884702f250fc0a184671c6a085ca8440218bca2e8c9bf822304ea320200fc01b015a20ac00b86f9000e037440d881d080a320c00f80270042038c2aa806915fe29940a680f31b2a00bca7f936f100e045c2728a3100b6412c6ac8d7d0e6624341858a4081e715540a685e502da2014403886922ca03cc1228ea70f823b5a079ca3101e62e2c82f852082db17942aa814d174636fc08b80f2829b262ca1f41178b4e13ac88440f3943a35f4a80830b1e5501a640d800701ba005c37c801b103a101400f80ad004e008403480e3829a2b4a010c01f015a320c5818b0d004229aa024d0eb02d900863208ad914124dbc4fc8020804f206c00380dd00362074202801f015a401c024876d004e2bfa024c81d000e037400d8fe51036401c00b86f9080a007c0568c8316062c343c08783004334f42aa882b14124ea494491a51dbe0a8440392ab10f206b200fc0ad190620ac5688af720462bcc7b6807314c5006e40c800701ba007c5598aad0042006c40e840514b61acc4d288351b2a00bc4238179067e05246788a3e8037007c559800701ba1dd43b987630042038c40d8aa7155a1acc2aa882b106a41148d584030d36058c0bd8a3f103a101452d93b30292064c0ca82490035008653a801f800e20ac06e801f01c601242aa8117004201a44dc93651b2a00bc40e8807067e0d1453291af053a05ec1788a492a5253fa034c5551056001c06e86b3103a101407986b31f0e108c2aa8069005e46941a288cc80d31acc7c384230aaa283c034884f10d235f49dd402194fe1554415800701ba1acc01080f38bca1394a7f40218846180c01791a5068a22ea00fc0e30092045c00b80070466037440d81fb103a1014079401d8042007400f9201133103ce3b18121103a19dc415802726ca0da48248403152e16f437a842700be010e17985c3064602e413d94a110c1009e21187750ee615540e280270e6206fa013c555084607148d287750ee620ac10188671182233c01389470086143c822855301e64782101c7750ee6155441588711a8649f48b1820284172fb4614873c84070ffc63a41fb822e012453f8423000e03743ba877301c615540fd87310e5e1eec19d83ff03ff2e2c30c41fb8d66001c06e877301c6155433b882b103646ec5038603235646942a9881d080a295c13f86c51006009c32f89411e0107162aa886500d2283a024c11701c6001c06e881b15a6129c024814d935a20ac41985e31b2a00bca7f842b068a3e1c272840514be28c4362884f1301012640d84a715a6045c071800701ba1dd43b98763135a20cc2f18a79029a2aec5eb8a43103a297c9f686c5009206fe39787bb035b0ffc30b40499056375c275927d1c4e012449a414d8bc6041c5d2411781c6206c5818017000e045c41580dd15b215544e286f914124ea4436802f1006201c215833f150a29ac8d7829d1dbe22bc0bd8e1f21d6293a092c14b0c65045e3b180e310362b642aa89c5002e20ac37c800701ba28249d48a850242045c248881d208a469420284031c3e1a6c0fb81f302c605ec0c98a4e82431a7462682f0822f1d8c56c85551606271433b882b1dbe411466f91a508061a6c349816302f6293c06f82af084e01bc4c08943082a03ce8218bb281c7206400380dd20462bdc40d8ad11556005c57880e317460b748118ba3067e39646ca85d91056310435989b51066031445e8ced02de031c17980590b821e12071c00715ee206c55580dd01c61dd43b9876315e21acc8118ad1136a19dc41588330be2233c51888c1128e25640798463288e0f7c1ec8337082a2f5c8228a47055e0532079c6b301e62afc5eb8a4702aa375a079c9b50cf5038e0038a7c804f469446c85a72065005e00b8209041e001c12e8d3301b9005e40c801726ea02b400380dd05de20ac40d8027154e30145588ab3155a07fc55780f3298a2f1c6b6845111de0fcc166812503da2cd201dc0e31a29009e40d800701ba005c01380ad19060bbc419803b022e34cc5808b0b0bc646940c74117905636a457a8af10be22edc1dd8120804f2bdc58a8a1b1619005e00b8007004d03ce138882b134a2aac7d08ab115662ab45468983178e3f346da82db038a) (q (ReplayFast.packedGroup 6 0x46c0d6882b0df21ee400381c303f6082c01784050316211c452904912ca04c461c818d0d862304489891b066a00f4532860b102608620c5c555152e29644d086a1102645841198d43031508ce350882b09ea30e46df8b86805f082c0e181fb002e000c08d8007056206b481d802e8433230422695a111b100be13e8555152e26843508813186e350ca87936f005e46943c080810851082e0e180170006046c0d6882b000e2074202820314ce2a64032c301108e0192101c1ad037e06ca0fdc1c30236001c00b8003105606b454a90230f6636a440e840506c2298a0e1c0170006046c0d6800710362b4454888470bc61eca0dfc87b294506b639d8601035a17043cb41ad92f24b0c17b82fb06c60754005805908f2170c13d415d8036164c2e180588237001c40d8f1502362a2a098c105060a0e0a08dc0030df22074098815d1c3a29d408d882b0d6a30e45408783146229cc489833514ad05760ae8a74832b1904350882b131e13d48c48faf14610576098881b000e2074202899d00061be400b87b902ba200c402880716960654433886915020d1452b8a7914fe0534955806d0d424cec4c08e1f1b0201264848048832b001c0ae8b4b100a000c00b8131103a10144ce86f90f722e0c5408a7f14ae1a8476f8813029a062e70f882882bb000c00b81311036001c40e8405133a20ac53e8a7902ba2a041a28a57131e23a45188a7f029a1a8432084f51f5e2e1c407816d829637dc205415d90561cec5d188710ec617642e680710052170c1974131903a20ac00b80030df21ee433b81311c3a046c1df41318006005c39d878d0e320e842e68601135e01c419792c305ee30ec2e180288237211c53940dd8bca037208bc2fb0b861704ac640f39e3605ca036c5a70cfd01762ce85df108a0b5c47b801f8a220172001c819003e02ec00180f5041e001c36b40039036001c78a801f1036060c287832700da007c1e6820f000e046c33b80bb256e206c0c18007002e1ee440e8173048609748d78843049e3f1415c8edf07b20f7c5c680030cc225a4363828f011a103a036c0f3003f206c00f8adf000e01b457e8ab90b3a35dc2ed8afc820f1cb4688866080db206c00f800715fa2c2458d8ab9002e01b440e8a71020e045c589404380863394321882b09ea065208bcadf13a215548d286a11a3233943dc89e1031621e466b4107803e2074538800710362ae457e806d1636005c56f8555161217848d2810702da33bc52a4107961220ac7e28a8b13b2113c08b8a5480db206c00f8adf000e2bf45848b1b157227440368131020e30040b685d31a99041e0038afd1572206c1588805109609f456f8b0916261a8468c855513a220ac083857902ba02044c087ff165906567af880f0b66149414093608263007c58d806d026105763968d1117a504c640d8adf16122c4c3508d19000e2bf42aa8ab913a220ac2f0818b032a04c420287db09ea057467284cd0c161e6a098c81b15be001c57e8b130316155455c827d056204c20cac82b0c861a840c5880f04f206546e38c991462278c5c585aa832b104465288c703861dec4a68d0c82632c2458986a11a322744415815d1026443404088d90ffe2302036c01f1612206c56f8017026201b44ec8a55118605b6403808d1859051e321872d028d04c600f8b1b1572005c003881b00da276426b89d914aa113c56f8afd0aaa2c2441585e1103a1f6c0a68fc5022f33940a485b326c101b600f8a8a80bb148c0988bec803f0174422801f1056005c3dc800710361f740368aa715562ac4556845d0c0a15540ee8c3f0c2101b602e88451056001c00f886d103641240368af115a62c042ce85550a221df4105852280db0174003882b003e005c3dc881b00da2b5c57a85110b3a34f425f406d9056211400387dd10da005c3dc8dc907ce1df44aa806d0c0a05b408b8af282db16742aa81dd09e1045e422882b000e045c436406d800e20ac422886d1b9221c419f8763002e206c56a881d14f220cc420405d803e01740368ab11b922aba036c05d003e01b45808dc915fd01b6003801f00ba206c00b87b926ea05b4415819500da2c2c9b78555234a143c0c589e11dbe063c403881d14d222bcacb406d9056210c6e489bd0fba15548d2850f00d9065657a8dc915e505b656b8dc915a9017602e8aad1562190c60280071556206c55389a5003e20ac00b87b91d1a21b43be809d90561f742aa850f208a203c76f8a31190209e439b87eb187e027430b405d803e05b402e81951602210c53f882b002e3a34436833f0ec6207441585550359065600f816d00ba06542aa801f000e469433b882b002e1ee421181bf0e86143c8228edf0806207453481fb1006201c2e988af158a387c36990eb149a05ec6118cf083f720ac43687dd038b33b404141bf8aaa20ac00b88431d1a21b419f8763103a06b641e9044828f051c3304195802e1ee440d8a830aaa4694211882b1086190c3ee93ab00db3b7c0368cdb031f041c61f861680bb05b400f881b15ae206c003883315a6210c53c882b002e21b461b833f103a063c202805c831f1aec6788a4280bb297c6e5891b135a1ee467281071aae1a8c06c80d700b905b600f882b000e408c4368007003e045e53e8763000e20ac41980072046206c568801710e2411419f8403052e1a5c40e828c803f) (ReplayFast.packedGroup 6 0x4dc8a68bc7038206fe08f82db03da071a03acad700ea06fc52f41218b6a20ac00189c515b24ea4535818b162a04340ca8a9d02fe24c413a812109ea203c7bd8645261a293c0a48f69051213342d98633092e3df20c5c0031156190c0c58c9f04ea0aec54e82f1149e0c640a48cf910c1075e04784f50b65018e0318a8a832b065400141d38e4619740e2cd4f10c1018e0e28a8500c6207453f881b000620ac1bb81d317a2295c1d38cb71b221d8c3ba8c81080633dc6e641d3933a20ac0868def02fe06cc7e68a7919da3d349bf41c5950a207440d8a8b038a29fa08ec11d10c1071641586b303872a0c9d5957514ae06fe321931b113106de001831906a6218417b80b116b506562f7801b0b26284c0598b5a8317210c09b40639516062c1d2881d10362a140db8063036629fc415884514ae29e49d583a72636065419d4063859a206c1d38cb70eea018a0dbc82b021a37bc0bf81b31f9a29e49bf93dd146229fc0cac99d05ce20ac52b84f51f2d062e40d8454823b35ec8a685d9067e16449e4875c82130424313411b90563734a908a97226e0592071c515026d01f624e847c80234e3413b8275101620ac5ef8ca511d20d34342890b1e7e049a001c8190005001e2598ed706163952001c003000e0044024c81b103a036c07184de8023001c40d8f150022207400384051056000c06d84df1036012408d851117b60e6c08e8aab08ba2ab45578edf0a42062c32086a110522e341ec8ab30f621aac03e819a823b000c003881d0236036c08e84df1e662bc208ec11b000e20742028049002220ac00180db09be04740c5c003103a036c26f839b17b614440098b8f1bd613dc2ec8271101e09d4a128a990b3a077410e8eac823b02b4799811c82470e6c5ed884900850476288909115ee1b14091411b9036000c43185e10092206c7228007103a0044415800301b6046c0098ad709ee2de4548411b9036000c40e80db000e00440248ad1154e2b6456984df135a2b5435086c505262b4c3628ad50d4239144d6882b09be176c99488550992104490d8f8702c623742058d070299012640e80070006036c26f811d00923af45784049823a206c00180110bae19dc40e8007080a036c26f8049111e004c3ca863f1b26046c0db883f17b60e6c0218ab1107e0c8402185188093175c20280db09be06540df879f0242036c26f840503161b14091909100921102091c39b1056048c7e2825f231106562eb8194837f11745df419589be062c3598f3307362f6c848804315e9062e26f802f15ed047640d80030022175c0038ad3103620742028aa71056000c06d811d15b2223c00987951b262b5c0eb8a90823b2b4426f816d023a27d4649411d82c605ec08e416d9056036c56b864316f20594548887527d904c62ce8a350a4220ac2ed932921fe3f240368e3c8247202c4158f4f115e3f1432286330a0e0a22008c00710363c54008411ba12221242ce89c115622c048f585230a5e176c04783e107b22e340428e0f0616352446e82a32259004640d800714f2206c00188630bc2137c0178a7c800f000c40e80db09be206c00881830236048c67d8007027e09c41e6827507e1046e51b80118006207406d801119f6048c0238275000e4dd4138882b10c6024640d81d280230044048881d0006137c431881b023604c46f7873f0bc220ac407855b14fd053672290c3152104c644894c106ce17dca978bba823702449ba881d0006036c41584df10c6206c2f0811b0ad237bc138880e823729e408cc39b015a29fcaba8829150102460018b830232024440e8a7f09be14446f7888481232244276809081472b5c63c8ad2813b397c1c9402f8b3a00ba024c59d0ff900be3fe8522805b1904359802d1baa198c39882570b32028c856402d87b22dfc26140078ac202443d482c48007206c003802f103a000c12e81831e6605ca001c00710363c5440e8007005e206c0018adf15fa3ccc53840178b3a0172001c0031036001c00b802f103a206441586f90f7202740168aa708ba0172016c5df1aae1ee437c882b005a01245698a5f135a177c42285a10b3e046c40688af13021b3c39e411b8b3e1684415802d0f721be40248ad314be26b442285df10da1f7408d8ad518f60b5c4c0830b13220b8a08dc6f90f7219dc079cc2b01050276422882b136a2aac5688a6315e214447e2809d0a4614845cf83d91a0a231c47c85e9003d02765318aab108a20ac04e8343283e15ec824409d95a210147a78a63073614444158aab136a21143dc85e90fba02745798c7b05ae2604171814b1346147c68d409d905621b43ee86f90f7219dc0e2405d8bbe144442284bf00da14842bf87dd18f60ee423240498b3a177c288882b00ba12fa017c8190006005c003802f0486097405d8049035a04fc1a1881d01e5012651b802f823600bc556882b002e000c0d68a8d1572001c555881b037e2abc32086a1108e1c2c55389a50f72012441a809c8093001c00b8003035a2a3455c8847106a1eca017c0170006046c0d6881b005e2b7c551881d16a208dc538402f802e000c08d81ad10561be43dc8007103600bc1a182dd292e0d140f389a1152220742028a5904062a643508641029a178c098880710ce350c457933b1302387c429804882631904350882b0e1613d40ca88e902da2e1a017c0170006))))) (q (q (q (ReplayFast.packedGroup 6 0x2e40058b5b00b21c6426c801a82cb000c4c981bf108a05920a5c1211056504ca248a3d14b235d4046814a837f000c4c981650bbe06fa0b2c0b902c906fe00189ff10560ddc38e40ad8d66048400e8a6315a2291c0468149185a1b9440580ad1add0176031881b0d66007c415800306ee0aec0e3930d1906074c02e8805100e211c1768a5915222a6479789bb09a501760018063003e206c41582bb038e074c986818d13fe01745088fcd11d2242c0df82ab14ce2db49bf81271c4906fe1558a5e80bb018c00f881b00060aec0e38f150d6627fc41581d3261a320c0c681c300423f34474890b037e075c7f28a6716da017499d41d784ea3dec046911b060e2e120dfca5f15aa342c0df402180422a420e1cf150d6627fc986882b1b2a21c47f2900703862dcc13a808d09ea3ebc79785250cb646220e9c0030632014c0ae8e40839b20ac2958870838f0634359882b2046298c56882ab09ea4b8c5798f6d0c822ffc99d870b0429070e4ff83770a562a647868e24837f20ac7e686b3137619045ff8e250e162d24773872f1b0106de7bd8042831700740018377108630049a981788247048c541417f8d6620ac57a90231e1e2edc5318ce5178e073408f86d882cb2d6c2a0800280a7000c18c805282bb14442ce913c803f20745428063003e206c53e8be714fe29e452b8a3b011a30b40a5ccb5101602b643e90ea813b05247be8bd91c4d0176093937e803f2074031801f125d01363928ce50099007e40d80631e2a0274213882b003e29f45428a731f9a211c38f89ff0eda23a44a285e3105629e452b93ab21723f248f04021815a000c1bb8a97153a296454c876d0041007e37c881b00c6000c16683191c82007c029c14b02ca477402e8e5f13b6014c37a82f280bb19c427d401f9e2a20ac4228a7d0b3a177c02e801f10da23dc19d409d903a206c542899d013a29fc53c8a5710fa357a04eca7914fe295c53b808d22d9014e001831900a602e413d815d08f202720b2c14b000621445ad8449036e09ec23c800a8297000c2e185c116b601640ea85c4826f158c57b40638aa2018a035c06b15a5043600188ab072239648908e0d0219018e40c8062823b09d42f4882b26361bc41cd8f690c0a194465789811bce117c3828b7305d5046e00188ab06320d3c627912110c20aec11481c6821b06dc7a9406b95ae297c720935880c7206c03180ad00d6207408685e116122c4c5388a8b02362d441558641000622ac415880f0e7e16d40ca811d0016311459b81491b06074c331410d800601ac40e8063103620ac086811b026e06cc0a58aff14ca1d640b2414b9056206c0358063021a046c0d98137031605fc40e86070295062e001881d0a2a45240b2c5b5032a04746e68c450015052e41580ad1f9a320c9ee8a310fb220ac05689b71906297c5b6874704164dfa09bc10d023620744158b03275229ac586864126362a7208ec5b50591046e0018319069e313c8908e330576076c8c0410d94fe4eac40e8a85015a320c52b8a790ab604343ac8a80821b000c303882b2636321c0d9831905d21c8c5ad865f0cc2031c0a586f680d7018c40d882b26ea01ac2f08b09163620745388a8b1642000c5bc8f95154638bc52a406b80c6206c41582ef00d62074086811b14ca29a4abc8a67180245240b28137229a2f1c4d981be82374dd405680031156046c56983eb1602143c98d85b5023a2a5a08dc2ef023603142da81fa8237000c98d81e716162a6c1988e24821b2c0c9d4818a80d7018c056881b1056207454281c314fd018e40d881d00c601ac59085e114e2046c0eb82ab1546000c5848a7115be04347bd8f4f261a080c52a41d780060d3c72c8e0d03ad080e53889d110562a8c5a8873f1ed222b4407410d80061acc53889d11156181c2da810d15462d449868f7b166e05246aa8f6911ca236429790e102af074c330411b96422c24538800310562c6c03ac64316f23e5455189c714a901ae031881d0006080c08d884510361454031881d1056000c03a806b14ca30ac0f6406b800619dc415837700d62f440ab81ed908a0ddc2f48cb70fba0cfc6408ce11b99055e359801d17a2211428a882b14be17a465b80c51b221f7419d8c8111d21cdc4a29043082a055c9bf406b908a14544158ad914d601ac4e2800310563d3c1cd930d149e075c54e931b1ed222b20ebc003261a22ac18c834f1cb221848c3826d038f391c5ad4075823601d47d180c480eb046c422881b0a2a018c40e882b03161acc0f681c70b36383403a8523067207a40eb418b95b229ac58a81330315046e031881d0236000c101d30d02430acc216411b80c6207441580030242299408d810d152e4c346e6411b960629942da8003115620ac7d18b011b6a0cfc08e8ce102350476001831902390486031881d103620ac00181210d66080c08681b31f9a4c34a248dcd229220ac08681b302fe26dc00e8607185628c410591890c8a17d2105c9271016321c45f83d9091214ba101c81b103a018c09085b5105607b40fdd5af1af637b42ec86a483db1acc40e881b003a018c00188ab105601d40e381ed03f6000c1bb8843108e05fc0bc89c726a507ee0018137261a293404f8c2c83db1acc4158003101609d40f38a9b0632271c4308a4d0e4643aa0f3c7251131071e359882b14d23f8cabc8c0102ca) (ReplayFast.packedGroup 6 0x48a029c02f0cee4dd407d8863013e207440d805302061bac09c410380060c6413488a90b7630f442d827b0172326c08141398cee218c31685e3143656c2029c2711bde1f5a017c0fb013e00bc54080fb0006027c40d805300320f6c09bc0030e7616d4174844b032a0cb44ea82f280a7000c04f881b103a1be407d80f50f7220cc0298515024604dc7204123908a04e2029c0fb10364eac02981b3108e03ec40e815a81f703d4001809f103605340b2805901f600640a5816d02462a620b6c81b01ea059404f8059000603ec00c814b037a053437d8a8f024720740de875304ea048a0a5c003115209a415d80b3003216d4622800b09fa16e41b740fb813e01640b2881b00060aec07a82691152052c28a80fb15fe2bcc56a859d23d62b0c3758c651806324419f8c1081f7027c07a881b02ca052c02c886301f6310c6d68d3d2b31052e419805910c620740bc816d029636b4acc87770a1e011a0bcc14d04e2000c40e81b3261a4dd45338ad504ea4dfa07dc0f502ca206c04f814b02ca027c0a680f5103a19dc13880fa8297000c15d816d0cee07449ba814b16c62afa0a5c6770bc6052c379416d80060aec13488a90dd631946018c91076634bc7188e6f19360ff20b2c09f00060aec0a88d3b13a90546089873b000609a445487f51b42403486b414d80060aec18c834f1921052e350829881f74dd4431851501f655349ff906281f714540a580fb14ca4c6c54b40fb8a2a37044da80fb1529052e6e08af481eb28dc40d8183013e000c00483cd256e0aec0a592e301e9052e00182bb0a1e027c004820f108609a44548777236a068c3758c65180632441a7853f101d027e40c801f0006052c0a6809f0175053640d801f0306007c287814d01ea000c0a582bb256e190440e8c4f02e64c6c09f414d80b2052e00f8a36826f005c53e41318a2221149ba8003101e29fc6f785bb039e298c69e8a66808f011c56241238a22211499f411980060844107402594e22b7c01285388227000c39d826911520aec62280b313aa002c27e93de8167043c1ac83b0812f000c18c809187220eba030c003021e16d42c9838d016630f2023c3df022500be00188a90f1a1cec1e1401f903a005640c801f0006036c449886310560054017806126ea2f841388097008e09d4048409780c2000c00f8893005e00541ad8883207e276c6cf406180c200bc001801f002a224c1ad88830ec6036c26f8863150e206c2f08097015b2bc46678ad2812f0bc411e806b95e6333c56a402f8006007c00a8d9f11260d6c44184d901b6137c41591cb1356002c07c8231005e2c0c28a888a805f007c030800310b220cc00a889306b626ac26f80970a2a00bc40d816d15a500565428003003e005442c881b00d5018e2b38458802b005440d8062802b007c06d806109be0054aba8515015a202c0a88a7e815b221453f401580060d2c8e5889309be1e7c5ab80152ace002a030c003003e018404fc4e70006224c15d82be812b338c0014061950a206c030806b85f2007c03180950006036c26f88631056178408c806b1bde053204ac00300eb0d7480c8bba80c7007c53e800301b6137c431882b0bc21f9c6f78f330299018640d82e7003e000c06d84df10c619dc42c88330bc229f403080630d6604c42534063906629fc0918a7880c3000c1a591cb10b2224c3cf8c670fce2d5c36d800b09aa2204679401f903a206404a801f161229c40318afd164220ac00185631036018458d872507aa178403a406180c6007c57e8a7110362b7c79982ab0ac602545908b0913a2000c01d81ef16a20aec03092e307a9025600f8a8a80c3023443e90f080bb229464040218b5211e42ea401f903220740318021026e2c0c57b89c5003e20ac001837714d60aac02e82f1149e3774452814902f2018458a83710e56066c40682210556010e2bc804280c300ec40d8c5280bb0084581801f1056000c15d8c9f00ba2c544218643142a203a02ec0030042007c15d8c9f14d62c0c02e8b0d0c822854415931b23122a74422803a80bb007c02cd30d0005008640e8020809b000c1a791208043007c031882b00060ddc40d8f15004226e45788a6515a60234220804d152e00ec7d18b01108635ec8a689ff19021d5c111805905e2292426787c90802407431c86091e5e37e4289858a80b300ec030404d811a26e4423827522360c1c3e9403b80060d3c4c98e592242076c05380588043018c40d801f1056000c359805d015a008409088a5003a062c0a5834f00d644840dd803b1fc62f1c534403b8d66048400e882b00060ddc026809f149a30b46ae8149101632d435584d28043018c40d805d015a007c415800302ca018413889ff2b4e00845088b73124a0aac01d40219056018c40d8f150d660174001801f015a05940308271298a569c4ff8c8300422dcc04a89250075018600182bb06320d3c4c98e31224214241d4806103c105960c68f150d6620ac1bb8677138e09c44ff81651f9a28c4492803b0556025641586b313fe3f345188925003a075c0bf403b905629a404a803a82ff2b5c2b68dc1007505965088a9b25d2013452c40ad9e2a1acc4da8af52046298c568817f055606da02ec06310361acc00f882b0006017409088a5003a02b40a58319069e264c72c912102ca076c053805902ba401c6e04059817e)) (q (ReplayFast.packedGroup 6 0x16d400188ab05d211dc61e8111102234bc1d7822d04c20ab2023c01900060a7c1158388804b1aec00a8103036609c4001802515ae29a427a8f7b02923da46f182ff0b66424c1744025802a1aec08181b30b6a000c45580190c86009452f93ed04ea055c33140258c861aec00a8103036609c401282752b35009632186bb002a000c4cc8389028e34640128723187a3a4c33080c707b204f45bb40258b6a000c1748a13073a0e7c281938f071a1d8c025401b802a0064001801b004a011c52a8a4d1486162442c88490a222dac99f4025803600540018b0115a62c2442485110b12132c42c8024808f006c00a8053008e07f4541405380062b7c5988a78808f1aec029804382fa29c201dc1490a221aec42284f526363d3c7b483110511006e42280150032000c00d8a49149a28ec51c8a430c8614448c48b6b069e264c00c803700d2026a00dc01902420054021801b16022b5c5348f991535006e00a80430032048400d8a6515a62a5c13a808d0a2235bc2d285a319fa0514144401b803204843dc80150c0e006c17c84270d7621140a3801d0076297c52c85111a3226dc2d585a511b2190c2f48dcb018500ee35d81470c8605240c286630cc22a4439582751a1633f482988dc80371aec00c81210a9e051c00e801b14be29742888d1907be00cc8b883150a49006e35d81470c86000c1bb8149030a006c3318abb1a160f7401d4043803200dc001804316022b5c5348a830a2215741a7899300d2011a021c04314ae29fc53c86bb00a715740c24043803200dc001834f1326010c5328ad30a22014c034c5050aba02340018319115635bc2cd85cf08ee30f4292822d022202c41e78d45075e002c3f284d508a5014e5698003069e0c644558ac11ade166c2e78c3d02220f041d740438006006409087b91156010c17c84270d76000c4c980a9069e218c455801d00a6031400183190ec6418c1168d7f1cbe15d2029c6430d76000c18c82cd06ee06140a486610e461cac430819b0b36079403f40438d76000c18c82cd003204842a7801d0036297c52e8511088a0f7c84a852080371aec0a3864300060ddc0c281490cc62aec3308db719d20f741e9821704a6066c205891e802b207400a801b146d005640c881b002a006403484df0086014c39d80030632180408b85ce808701a426f801b1516006c53c801b003201a426f8a7d114a29fc00c80430d7628ea021c2e71066267400c818b1506295c021901b02921b92035c5e50efa3652034c0150036000c4198515012a01a42c480131bde09c499f834b0d960d7c1c984b1014616744079329184229fa034c01b15160254419801b00d20b340354095803629f2035c00306ee03d453c401b903a006a02cc2b51afe55aa00dc819003501262888de880772384019892120e9006e001801b1152016401d8319069e264c0268e31053a35141d7813504ce078201dc04900b200ec4198003003622a400c8271012a0d6c40d917d01b6305428a876326ea4aec056806b089a203c5b58a2724362fa44994095812e09c404a8b0916362d44071409784e22bc457a942501c50256138801900060ddc2ed88a5153603143d9877f011f1df464040498036006426f804900a5016601d8003003622a400c881b00261cec02c808f06320d3c4c9804d0b9e38cc05380e1129e52a2047c5151066006404a8b0913a22bf45388e1515be29542278aa316a2176c0a4859d01fe213466583df011e026487988290779025600c951f00d320cc00c800306ee229407a8a9080b3006c0098019035a014e45281b28077000c00d800902e60f3401d825d103601a201dc01b009200ec09f4049800622a418c834f132602e405f8c3d022a173c1d782670da100ee001801b1036060c28780090471006e40c801f0092207400f8173256e00641398209003600be7ca820e8037007c00c82d5007602ec001831904ba206c0ae8182803300641658327012a0b1a00cc819103a016404f8003003600bc029851500322a2c2c4885904e200966f7933e8033000c00c8009103612ec012405380a6016604f801b005e0164265811326ea03ec40d814a8037207404f802f0036025c0918515000622a409685891bde09c499f834b0d960fe4506412d803600bc545412380262a2a04bc01b00a700bc2ff401b805e027c00182690576025c02c801b0a2a014c9ba80fb903a027c0a682710a2a2d444074097800622a45c7835b1c921ba2029c0030012206c40e801315be29c46678afc8037027c02c814d005e137c40e8f591ec22a8c40d8a710c82178400d8b791635006e00182bb04d222a40a889d506b248e41d5801b180500be04f800301f6014c00c802f1036058408180970a2a048a04bc00304d222a436a8ccd0fbe025c42d87a4824717a41c794c88207000c18c812d05d100be40e8103005e09c407d85bf1bde40d2081c02f04e2027c07d80530006006413488a9103a16d440d8def02c2040c36a8ccd0f4a002c030c5ef00c1040e9ba87d681eb17a4422859d0fa232da04bc0030632025c1c88e610015014e07d802f27f6027c07a80fb005e207402980031036040c7208a810daa021407d8a7c810b178c042840319aa1a4a081d3ab14fe37bc138858f101d014e029802f0cee03d407d8863013e000c081881b1c8229fc3508d3d02621bac31641038a2a) (q (ReplayFast.packedGroup 6 0xc58f8003000a00c4020804f105619dc419937d10da1f740568003000a20ac04c80410062013c0f1883326fa018c56587dd10da2bec55b93f914a6273433b806f00e2020c27184971da101c6002882b0fba21b40358b41013e31aa031c003000a21b43b18afb14a611a400d851b084e018c3918691013a2024380893480c7000c3698afb0fde13743a2861680af000c02b8ab6809f000c00d8499013211a452993f9156e015c02786912156199c405888905fe0f3c6168071010e358429980b901de188c2c9404f80062a24001872327f2006c027806280e31e3417285cd135e01c4156802880c7000c56593f914a60a3444b404f800611a402783cf0cc60254444404f806e018a020c0030082000c5838003000a013c419882b114a00c433b937d10da1f74438808f015b1a44404864301e5023e001876315420ddc3918357011e2c62048c003000a20ac436876327f2294c23486770036146c0488691013a2024322893512824782048c003154227341bb882b0e460d5c4448b190cc61cac7e4807f0335013e0188099009e02260018b1e809f006c24c8091107e000c00e849901220ddc52993f91596013c2a680890dc633a40568d811efa42ac46383dd03e22372056cce903e618940564089811235740198792806300c40638df08193001428a85e9018a30ac3ee8082818f00c40018cb701870cfc6788a88817b3d4400540bb902a09aa030c00300834c3454440318032000c5938003008202642348a5327f21a4433388091016190c3238645079e30b485580610062028a030c0050926121c0584031800611a4529801b0c3607c40b181990062018457d8c11067e4272030c003163e19dc03180611595028e00180d5139a2dda020c003000a028c04c882b0036146c4e6846914a64fe455b8057059a010403780bb017a041404f85df0c2a184c3ee855f187d01be001806f151101060028041092a125c24586631012191c3228f0324a501be0018ab714a611a49038cff00dd02f60018005139a026c05d830d236e357414286630192033c40682770b0a0e0c2c183b9068a17ac5a140bb8006001441589cd1c3e23646e58b3f07cd026e00189cd013e026a051c0b30146007a059c00308d1028e04c801b000a000c00e837710564fe405180b3114a2bec2ef8c110fba152c7aa40b38006294c58f83770e4619dc05980bb159602f4056872d00c102f6044828b01a2189a05dc8b30da602442828ffb0b9102ce00284950916198c40480b18bd215fa056c003163e387c47086431242198c83a83cf0062018c0198aca80c71b4c28280628147001400193f914a62c7c00e83771056125c04f80a3114a2bec550819b0bbe370440687dd015a387c0f98331032502b600285df00d61bf466440a38006027c24b859b0a36181c0488acb009e16c404d895f03f2103204fc0d701b20a2a04dc68d0b6102660018a6e812f1acc0fa82490cce1f2c05e842f1c9902563c685050da61ed2048c6d30ace52f401b879908ae38a4034c261001501862a68515196e03146b182270105014e002937e809b00143c18bf680971ebc6968cd904463292023cca51931010e02288d9127e2dfc1f1887e807702e46b08600805f16442398028804b0c5c048401f80062a2200dc00303bd00660018b06802b22cc13482bb0166107a004c2690daa32e2002c0050007207440c800310560a44001882b02e600641398cbf256d000e40c881d10360064001801f04e605cc15380150012000c00f801b027e04340128e0d10b607544c64025803e046c51b401b8032000c00f8173256e09cc13a906503050026001801f256e05cc00c8273005e0822001c003002a22ac00c801b097604dc004804b0076010c0128a4914aa28e45218b6b0a2204cc00a81370a22000c02581b30e7e1cec455886114260bfc24184f52636378c1438645024900960018015003612ec004803b026e00945328ad30a2204cc00180151156012c0d9873b10c20bfc70940438006002400c869d05b24aea01dc0190456011c53840258006006c0048015026e12ec012804315be014c2888132804b005402581b3004a00ec0298a79000638341338b7d11561cec73a83af009a18741ac862b13aa05da029c003009606cc13a81490e7622ac0e2404b80061cec2e7810d1c1a1e4437a403b802a000c0048025026e1cec455801904ea00ec29e804b16fa38341338e7507660ebc106804d800622ac30e863d09fa34ba025c73b000622ac4308a130a06273c31a810f0c520e8c86e800a804b04dc422800300121cec4558389241200945be8e0d04ce39d41d74025800622ac4308a13073a0e7c281838d07321fd200dc01b02e6060c1e68025002a040c09f8907041d00960c181730096009405d404b911a0052012c20f0a22000c00a811901e22de409f85cf146e000c18c88ab187a04446a2804d0cb2395a00dc003002a22ac00c801b09be040c13881b300c201a40128a4914aa293421689951472012c5214025802a006c17c810304e2137c00c8003004a3d6402189d115be2c6c11590ef00a61c8c17440698d3a4aec41f87990a0a3a22025c64309ea0c7c98d4025802a006c02382f9020609c401289b914ca2b4c029804b14fd014e00a81030366181c00182ff1806120c13a8f691ef60a14143813b11ca18cc5aa8fb88097) (ReplayFast.packedGroup 6 0x11c28a851700ae2a8401d8a89000a0ddc7aa859b0ae2541202bc003000a20ac350804d0c821c2c4e68b73117e050c31b8663092a020a023c00510563f1400189cd194a0caa018c01d0062036c0378071011e015c0028003031a1a8455b8b1f0d8a320c32084df0c0e20ac28a93ff1f8a2a84544836502e217dc71b91b507e61c3420981cb008d015e0018b1f156e036c52993f900ae0a0c35b408f8062227c00e80db00de021c0028641105d021e001827515422a2467a800e80e300c400e80db00de004c32084df10560242037c003162100c60018005003a2c4432086a1164e29bc4e68031031a20ac00d804d0e1601bc0388ab7010e2c7c712846d087d021e0018ab70df229bc4e687b90046001432086a10e1620ac02680468047000c32086a1139a09dc0a18023115e0a145e9866301aa1fda023c6a11056011a041c003139a233c47489730816021a038c003000a063458886a10c8220ac593804d00de27340388b1f1c0e277c0d28d9480e3001400186f916221904350870b105601340c687b900e2126404186ef119e23a44b9890b1dce049c0a18d810cc61254043d2ab0e69020e2b387cd297a2752038c0030bd2031428a87630f9a0e3ca26406f800600145888b27139a4f8c58c87151b2a2e0449280050e1623a448580c502d63292034c8b313aa1fbc3f884fd00d1013e4068ca5119e28c46c889531f8222fa018c003000a00745888641164e4fe45298a6f139a4aec415801b0d22400c026870b0062013c58f81291c0e330c5ff8e25076e1f5421f8c80809f001400186f91622294c9fc9003092a1904385882b009a29bc3dc804f156e233c4b98735048e339c4d180a50331013e0018a6f14a62c449fc9003092a1be43dc804f139a0ddc0cd8003000a2c44320870b14a6400c4e6806f0d7a2b2a037c003079e273428d84270ace01fc01b83b5076e1c3c2a88d91084a3a8c24c8670809f000c4e6804f1ed2387a018c00316222c9c415804d139a4f8c77b8714803b000c583803101b601c400e806f00062bec26f93290806023a037c00309be20ac037401d800601c404186b3003a00c406d84df0036146c5298f9516321e7c04386911efa20240018afb0f7219dc2a585db265207045ec84030bfa1a4c21380de810f000c06d8a531f2a2c649fc84df0e4602d422d8003000a2bec359882b0a2a176c9948fc50afe168423190e12a062dfa038c003010600c406d882b010e026c7258ab7011e01c40018acb08061e7c06d84df10563d042a687211c9e06ec2ec8e39067e02740498aa0813b001413a8c0a80e3000c3cf80708137000c03784de81231454028c00300a22c62047c003088e324a043c0030f72036c52993f91f2a2c64725879f156e015c35b816319261a5406f841b168a41640dc4083800600c406d84df10562c7c009806f91122c6428a805196f20812027c30917e500c60018b270006006c03780310f72026428d8b070946013c57d8051031a020c5658c69000600142af89ff139a20ac2f18c3716ba44645d287dd00b6230449084630f960eb41be82548107000c002937d01063652028c00300622c1c0278afb00de1ee4251801b0132146c5298051159631a478c8003000a157c4ff89cd0bc62d7488c88df118225842318fcb0b5d01460028003105600c40378b07084e4fe4529804f114a2bec04c85490bc630dc0488a89067e2adc14e81630d6d013e002803100de026400d8051009e4f740028003084e126441580610df2021c55b8c4100b62464047837912622a240bd869b1e821c840558054810f000c2138a89093220ac030817b010e025c2ec85910e26272a04bc0050399021e1728e1a80c3000c58387b916321d8412c8ded1af6453410f84bd1d324e42027c0050006014400d806f093200c404c882b0a362b2c9ee80870df2018455b8c4100b62464027808f8006001455b8aa1291a0cd2043c003160e1ee458c8761179a37b2028c0050006006c03784990c0e00c458387b90946273404c882b0a36294c9fc94271f2a0de458c80510e461a447be90ab010e2024405853d0ace30b46158acb01aa0f7404b88ac810f000c5298b0700361a447be880b079e47ec616406f800a000c03780310f72273458384a315f637045e885df0ec61dd4043808f15960b0c55b81cd1511023e0018070810f000c57d85df139a20ac452808f15960b0c043408f80062bec33b8427000a177c28a80bb265101be001806f1596023c001882b0a2a17a42a680c50a761d8c54484032895023e001806f160e00c43dc83a517a202644158dcd27f216041bb8087800a20ac2f486e7196d01be0378003018a020e3b1807197ae2a22037c003000a00c45e880990cee20ac4e68b0714a601bc62088e9118228c44858fd3110e20340a7406f80060014583803106e6026452993f90f7220ac6e6801b0ace146c03786911efa42ac404880b0c8e19141e78c2d010e0354299859b0b9207a418780a31252121c47a925280df001400189cd084e181c39787310336026c405880d00fe198c1dc80b08063000c593800300622c7a028c2e51c55013e1bc80508083032c13d4031809e00c4001800515f6030c61b4031813200c4020804f031a018c00d801f09320de420f406380062adc4158aa1291a09d46d4904928f6086c262891b22ca0942027c003160e)))) (q (q (ReplayFast.packedGroup 6 0x18ec01a873921720fb41e7803708a619d45f192d08083008c0108041010601de03780698e9601fa020c04100cb0084041806381aa32da020c07100d6207c36f802100d200d41bd8a70806b020c01a827500de02446e2809c806b55340624021804601ac0108071006a01041bc859b093203ba020c6c90f32018c02085b706521d3405e80cb00150106031879900821b242dc808480c71e6403286c90a0a018c19480a104b60994adf8d7f0fc1018e2828077006e0e54031407780ee4aa42dc82a902ea00a2065c25b0fe218bc3f940418f321b24005808500821b243a6822f098d02f603286c909fa16e404285b706521d340508201040e03da042c0cb0b2101de666800a80c735fc031406580ca043c2f78353017e03f2032c8b30d921e64032811100ed019645986c90f32019403bc74d0fde1fc42818d1280cb22cc2db831710221fea031c6c90fc206aa01ac0830132008433b80710f7200d45f3809303660354031830104ea51ec1208077019e042c7ec8de2806b181c0358377004a2f9c0d9809d02fa0244086806500fe00d404682751ade042c729901d0211019645986c90a0a35fc28e800b021e17bc31d85b706521d347fd403581c200c2012c8b30d921d245de40218046020c04c817d004200940378be70126024404e80b70c92014c13b81370096329402d86af0d122434093402580de01c4032802102fa181c3dc80930122043417c80b7026e237c46788c112c22564468802500fe05243568119211e13cc1378432804b0be4049807100d61ce41ba9225001600ec36f8025003e0d8c06b9469079e0332012c42705f20244303818d006a03bc06b8fe1092616b2010c06f00d601c40328021027205f403282cd06ee01ac0388021004a021432a842705f200c406f808d0d5e04fc06b901d144e124c2c540859486053c56b40218e720dd41c880bd13aa0de423d8021065100961c586e1004a4b1c2db874d10490196041802302fa01c430387b900ca05dc042809882ef50cc035809900de024403f810d03660524356908f1ef604e46b181b317ce25940bb8a3100623da44c0406582fa01c40bf8099012602440d980d500c905fe035809900de04340d9817f1ce602720bfc8b30dbe141439c80690fd2043c2f78267065218ea0bbc73911661b8413491f500d21d8c08780ab067e007c15d83b0827301bc03f80df1e5a0272042c06f012601fc0d980d500c605244b2947b0d5a153405b8d05032210d2012c269071622cc963823b0e9a0444408802480d31ce40344071864e008c047806b00e205f404186c9010a0242070cd6b003d01f6364878d177a1ce41ab871913ca105c33a8b3d00f901c60118083011e1ee40be81770106023c0be817f114a02441bb806b01c201bc01881390d5e05ec2aa8071003d05fe0118083011e1ee40be817f02ef3c54048806f012604dc036c0e3021a2784036817682ff023c00f817d0306390478a806b02fe01c61a787b90df21ce400b80bd00761d8ca8280a3074201c205ec03b28d21c6c38c832f0b9a076c23c83170179060e0be81b301323c5413a806f01c6024482280a30cf2014a0bdc17b013905fe03780e31b9202720bec81f00d505ee66c8f0d1a5901ae00d8022800b00140354179800a4cfa042c00501090476002811c82ef00140c740af800a02ba0b9c005068d05c6002818682db001439b40038006187a039c00500e505ae001859682cb000c0d7415d80060762074c00301d1003e001800e82b3000c0ac415b8006069a0abc003037104be001812e82a300141bf414f800a067a0a6c00511dd052e00289b68293000c75d4145800a09520a1c0030e2904fe0018442827b000c41c413b8006096209cc005131d04de0028dbe826b00146d241338006555a098c0031c0d04b60018e10825300146204125800a33b2091c003033904860018744823700143254119800a28a208bc0050fb90456002866c8227000c0da410d80065162085c0050de1041600194548207000c0d840ff8006222207dc0030d5103d60018f2681e7000c25140f18006509a077c0030311038e001937c81c3000ca1d40df80064f8a06dc003289903660028d9481af000ca6e40d580065232068c0030215033e0028826818f00144ff40c3800a4ffa05dc0050ead01de0028076817300149ee40b7800a3f5a05ac005187102c600189f2815b001440740ab800a2e8a052c005186d028e002886c813f00142bf409d80062c6204dc00510e1024e0018ab68123000c56e408f80062bea041c003164d01fe0018aca80af00145af4047800a2f1a021c0050e1100c60018a528047000c05b401b80062c1c001801d1622000c01180db09be00c400e801b0a361a84320804719062bec58f89bb00ae2adc149883310aa4ca428a85db082213247c3804280af00140018047163e00c457d86a1003a320c320802301b6137c415801b0a3620cc99485470a2a2f7c2ed8411101e3a5c13a872f15422a2403f8e2f27f1011e415802309be036c00986410121008e001801d1622001400180310046065c593402380060074588800300ae00c400e86a119062c9c0018a6f000a000c350882b009a190438587b915f62adc51880471436145c01188be80e317641fe4057800600c400e8a6f1622000c0028b2710561a840268afb0f7220cc50d8c371632) (ReplayFast.packedGroup 6 0x2f9c0d98089011e068401280930242004404885110b3a15e451a8619090a3b22001c59d0ffa000a006c01500de06cc015804b006a00c40108041003e01fc0378013013a1ac43b1877b0ef2137c28a806f029201fc2b286af00260274324882b0d0a036c0b181670bb217d414e83b5058a108427e84db093e11d4006404180621abc44d8013013a19245f384df1056141436f881f005209e400f9339194a1a1434081630ec60a741b59300804301bc01a80310d5e012c303802b002a004c04e81b30f7220ac010807f0aca17740a480408043006403780310d5e226c009809d17ce137c41585050a2a15440bc801f04f24ce40108ca501223144727856702c6176414e836d0cd5012e01580150026027403784df1056023c01a80310d5e4ce4025854700fd012e0d08121011e1ee441584270a2a176c7048ec1025d01267e48bd913cd00d601580e9002900ae0128014805301240484025800e317400f402190564ce4057401d98ba001a00ac0071042005200dc821000d00564158be700de06cc04180190c820044048810d05f202b40a586a10c8227e464389650096138402740119046001a005c27d000f008c04c882b002a002c202801b0112007400886c10062001c041802b003d001e00a808900221b04018800b080a006c415801f000e00840124011803e0074048800b0126001c0148083276200440d9402b89be043400a80890016024c00381c9167600843cf840303660274028816506020adc32786510bce17d2014c00b080a00540448093003620ac0038677017204a401288e912160084018824d1e7200cc003882b0016101400d801d05f2024400a8025004202240498129017223a449c82cd0caa017c07790b9051a166c24985f907ca0ed402e8fc8804b002c0498007002a06cc0788ecd1b5100461b2800f0f3e0042010c9d70391001e00f800700450046005801520b2056a003c0210282137c00a800b1056101400d8655004a00745f3806f01120244353851100521be401582f917be0e6c0038301061606cc1b2843902b61d8c06b807d080d001e00a8089004a00840a0806f09be007404882f907362f7c41586a70a2200a40058405003600ac37c8be70caa218c01a81b306ca10e40ad8763080e001c4058010806b00840a084df0a22002c202882b04ea030c15b811b0c9a2d0a014c06f0042050400a812d020a040c33e8050804b002c04940218046020c9b58015001600745f38099012601bc044813100e6024200ec00b080a0192005c023003a009442c800a803b0264155801f002a02240418069006202e441580991b9a0344005801d17ce00943038377069e00d417c80910042035c077808d0926166c80e802900fe328c1e880d3021100a61e786c10caa20ac21386cd00521dd405d80ab0f8a088c3918f43032500a64158a31190224dc04d914d01560f942ec809d0ec60ed4742802880d3002c00e83fb003d01762ec8028806b002c40f801c804b007c047809900160aac00e8035002a023c005808910560ddc04180c701c6029408b809700b90086005882b002a07b2005c021004a01dc005802580d2005404c8021105600940684069804201a403a807780ee007a03ac06900170054044806f01320aac00d80210106048c3ac80b9003e020c166808900de1a9c1bb800b02f501a604c8021105601a4012c075004901a604c82ab002a022403781b3031a006c35380210c0e20ac1bb8131010625942a880b900f2230448d8955103e01a40aa809080fb125476b40798d4e20ac4b2829a80ef2a1c0074069aa0205143e4400b867e0b341bb80691902053439183752a86002c1d080bf2a0901c60ea832880d70de4164800a80d30b34109905919021d8c0554065903e006a010c0990556006c0478021006b137c799881f0121008600a808900de020c0718114802b008c04c82ab002a20ac0114015802a137c0358065006a1e543648079080601c412e802105a5019600a806b00ca01a4364807191361e5441b8d3680d30054032889b0256004c26f809d010e01bc28a8de880cb005426f806b006a1e5403c84032652023a01ac0150256004c012c4df013a01bc28a864900a1008640f8f14802b0c9c00f8035004201ac00a802500ca0a340418c6f196d01963648e2c80a71e64978402580ca00560be806b006a1b24010807111660054029835900d20584012807701da05ac4b684a91ba6033203bc10f1166273c1e480f92a0901a60358071006a05f4459805306b2005401b8505072a009403e8dd310750096038806b006a00540be8021004a020c0d9802305f214545f380990122027408e803080a71b243cc92f1245e01e40b0800b083a135497786350c7a1fbc073874c806b008c01a802100d60264041881f17ce01bc04980910bd232dc05b816501460d14208867911d2102c0294035806a020a020c7e3006605a47828686806b0264010807700e222cc01a802100d6141436f881f00de0be42f480410e7236cc17080310ec61abc6de840307de0f3c06b404180d6207c17c80910a2201bc5f3809d008200c43578de90ce6104c20887d4808322cc1c58db304d24b1c3a6811107660aec00f4035804602640d9803501260c0413a806b103e446c0484035810602640208071004201ac0378069103e024489a88b3021e141436f8091237a)) (q (ReplayFast.packedGroup 6 0xd5404e80070026227c669401389be023c2ed8158800b00240008013001d000600c8009059a20ac041803f0126005404e802f0002022407d8133027637b46bd83bb0095000600c80110122005404e8d1917ce1ee400b8031028e001400088d8800b020c01f8093002a02740178dcb118217b406c40018f72005c01b8031000a000400a80ff0022024401f80930562157400c8fe1006601fc3698505021a00b48869447047e064419f801f079e198463f872323fe0a7200bc001010600fc04980110122005404e802f0032346407f82b117ce20ac0c68045016a009c460891b11b2040401e4001810600fc04980110122005404e802f0032346407f855d17ce0024166882b00de050c06f8d2d13f237245c08913002e051c8368c97215e3ebc045800100ae15dc2914017802200fc049801501fe020c03789f9013a00bc6e4805b121a050c5c089251a5a037c093802902a10016041803f012600440488015013a00bc00c8d1901fe0ac42ae8be7011e048400b8005020e00840128030805f0d1401a4025918228c44aa88d917161ef47f0402181260ac40418be71056063402280ab01361dfc06e4017802a0274041808f143601ba00ac011012200fc04980830aba00645f3882b002a022409480170c0e00842888bd11e9e23045188049084e14a4261402180320044048855d007e024c15880150042005c303882b010602240948be7004a00c4126810d024a23044ad802d08c6375c88785ad23d6130a016c10122160e1a012c009010620ac02280250156026c3b185d9005e0ca401c81d513d2163417d40218112020c0378b6502b9005e41580830022024401f8093002a022409480090562157400c8be7011e048470580c71182005c010833f008a00c479a855705fe01fc17b82f51c6602fc06080a712621e1c1f480b0804320ac09480c7146202ac1c2824b0f7e07fa00bc08901062f9c037815d0262277c7c388cb0a6a15e200ac6f900220244041855d001220ac3dc8017002a032400880910032157400b8009002a3d3c041882b0df2190402689f9119e254c00482cd0955005600a80390041005e3dc80090df20044048803f01260ac4041855d1056023c09080170076013c0378051067e0bdc020802d0742253a028c0ab191a033a027c0830022024401f8093011e15744158019009a01b2025c11f1669012600880910a22157400c8be70226511c2319192808b0cfc678801e807f00fc00f400f801e007a012c02502ea039201fc009007e313a003c35103b6447c00340439826001a005c00b010101068f28006807f0ad400340398636001a016c31d000d00ae1898006804b054c003401586520052010c03b00420056003803b0029008603882fa802b015403583a106790026012801f000e317400480210056007c9868014805700241598030804b0024010c2b101250036012801e8013006c00481b3001a007c005801909be218c5f3867700ce008403f86b90a2a15340158089038200b400e8093004a00c407a8f3f049a19a4182830309d20114470897d121a00e43c584311e7100e61128638805b002c0038019004201fc35c80670a9a137c28a802b011207044318677067e388c018801d012603d41a0824d0cd233744748431271100ae00580191056008403f86b909be14540a5854d00ce218c5f386770f72004c04e80ff1d2604d433083dd07a622fc463897500560074049916309f22372015c2db0086089c66f87888043002c00380670032137c4318be70cee20ac2138573006202cc28a814b0042022400e809301ea09346eb84b900560e041c2911306061544016825700220242016c5150bb64ca43078d1f013d00ae25c882b0682233c66e89590c863454056848d059e3cd427740218016001c26f8573016600c403380191056004c04e80ff003a3a4c3308093072e023c0d085db10aa0122004c01b003e001c004808300c6288c65b4009803e002404480191056020c0d98fcd01e62f9c0068025006200440488021012603541268f3f016a444c51888c102be118c1f08dd70aba123c5054021800e0224415808300c2303c5f8833f0f4211e404d89e905be038a004c01b003e06cc00480930106035400c802100fe1ae400880910ab21ee45f3810d0056027468c81708057020c04981b3105636a403f80d5001a19dc37c8025019e07ac01840218106002406a8cb70106002406a81b3001a0044048802105f2043400f809300322f9c012802b0166027407f8c8702e100860048093010606cc41580e3209100260d9800d00220244010802d003e006403f86b902261564288944703ba142c089807f00321ee45f38039001200c44cd895512ae43848c9898103ee3d72016c019012201fc2ac86b9022600fc00f800711660ad4016860d0b3611ec09e8527064a01ea01fc09100fe023c00c808317ce038c052816d024a2dca010c021001900d63bf80aa8043008400f402d800e0ad440b836f0bde16e4702402b8da624ec0c080531ede106401285ef0be602542c98b6701d63582012cc47000d008602c8006801b001c006806f0112008403f801101220a940164021800e154400a84df001a022403781b317ce00843038427004a024c0088091005600b641080188057002c5ef851510563d3c0a5802d007e0c14a2382b702e50086006801509be) (q (ReplayFast.packedGroup 3 0x6c0018001001a02ca001c01b00020064350806e8003006c00080030562007c00e809280070004004800f00060044002800100121e7c003800b09622d1482c8156801700440488001000a02242ae84df00323d3c0018009000e024c37c86770026218c5f382cd1afa002c39887c519ba007c109836502ad002e049808917ce236400588c1046a084c19f8156800f010c42c85d1015217640ac40038022000400280890122157403780070126137c00c801317ce000c3038bdf054a05bc3b881a8802714442ae852880070044048800109be000c047400780320024015835505ea06ec0038765008d001e00480430152) (ReplayFast.packedGroup 0 0x46))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438096 : (runProg 6 (evenMask 217) (s2438096,get4 s2438096 0) p2438096).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h11 h12 h43 h58 h62 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438096 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2922 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1091 70),(R Z3985 u27 27),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1745,(R Z2431 u107 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z3258 u123 123) u125 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1277,(R Z4071 u27 27),Z1277,Z1277⟩,(R Z1903 u69 69),(R Z2615 u179 179)⟩,⟨⟨(R u12 Z751 12),Z3489,(R u12 Z751 12),(R u12 Z751 12)⟩,⟨Z1482,Z4148,Z1482,Z1482⟩,Z2049,Z2710⟩,⟨⟨Z939,Z3865,Z939,Z939⟩,(R (R Z1609 u64 64) u160 160),(R Z2298 u173 173),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u122 (R u121 Z2981 121) 122),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1126 7),Z4003,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1796 u107 107),Z2467⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3301,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,⟨Z1386,(R Z4088 u62 62),Z1386,Z1386⟩,(R u70 Z1941 70),Z2649⟩,⟨⟨(R u1 Z800 1),Z3550,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1516,Z4164,Z1516,Z1516⟩,(R (R Z2138 u58 58) u170 170),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z982,Z3911,Z982,Z982⟩,Z1626,Z2333,Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3103 u123 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1168,Z4036,Z1168,Z1168⟩,Z1831,(R u57 Z2490 57)⟩,⟨⟨Z625,Z3318,Z625,Z625⟩,⟨Z1412,Z4106,Z1412,Z1412⟩,(R u7 Z1976 7),Z2665⟩,⟨⟨Z852,Z3642,Z852,Z852⟩,Z1536,(R u43 Z2225 43),Z2784⟩,⟨⟨Z1013,Z3929,Z1013,Z1013⟩,(R u1 Z1656 1),Z2363,Z2875⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3208 u125 125),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1198,Z4054,Z1198,Z1198⟩,Z1869,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z3378,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1449 u157 157),Z4132,(R Z1449 u157 157),(R Z1449 u157 157)⟩,Z2014,Z2686⟩,⟨⟨Z897,Z3746,Z897,Z897⟩,Z1571,(R u12 Z2241 12),Z2805⟩,⟨⟨(R Z1053 u69 69),Z3954,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1710,(R u43 Z2387 43),Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u57 Z2926 57),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1099 70),Z3989,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u43 Z1751 43),Z2437⟩,⟨⟨(R u12 Z433 12),(R Z3262 u123 123),(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R (R Z1293 u58 58) u154 154),(R (R Z4075 u27 27) u62 62),(R (R Z1293 u58 58) u154 154),(R (R Z1293 u58 58) u154 154)⟩,(R u6 Z1914 6),(R Z2620 u179 179)⟩,⟨⟨(R Z763 u15 15),Z3500,(R Z763 u15 15),(R Z763 u15 15)⟩,⟨Z1487,Z4152,Z1487,Z1487⟩,Z2060,(R Z2722 u181 181)⟩,⟨⟨Z949,Z3871,Z949,Z949⟩,Z1614,Z2304,Z2831⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3001 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u71 Z1139 71),Z4007,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1800,Z2471⟩,⟨⟨Z580,Z3305,Z580,Z580⟩,⟨Z1390,Z4093,Z1390,Z1390⟩,(R u70 Z1949 70),Z2653⟩,⟨⟨(R u1 Z808 1),Z3598,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1520,(R u122 Z2155 122),Z2757⟩,⟨⟨Z992,Z3915,Z992,Z992⟩,Z1634,Z2342,Z2849⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u57 Z3122 57),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1176,Z4041,Z1176,Z1176⟩,Z1837,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z638 6),Z3323,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1426 u76 76),Z4110,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u71 Z1991 71),Z2674⟩,⟨⟨Z860,Z3661,Z860,Z860⟩,(R (R Z1555 u15 15) u27 27),(R u43 Z2229 43),Z2788⟩,⟨⟨(R Z1027 u5 5),Z3933,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1673 65),Z2368,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3227,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1207,Z4058,Z1207,Z1207⟩,Z1879,(R u122 Z2578 122)⟩,⟨⟨(R u70 Z676 70),Z3385,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R Z1453 u157 157),Z4136,(R Z1453 u157 157),(R Z1453 u157 157)⟩,Z2023,Z2691⟩,⟨⟨Z905,Z3800,Z905,Z905⟩,Z1576,Z2261,Z2809⟩,⟨⟨Z1057,Z3964,Z1057,Z1057⟩,Z1720,(R u43 Z2394 43),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u122 (R u121 Z2973 121) 122),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z3993,Z1105,Z1105⟩,(R u43 Z1760 43),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R Z446 u9 9),Z3293,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨(R Z1316 u89 89),Z4079,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1921 6),Z2639⟩,⟨⟨Z781,Z3517,Z781,Z781⟩,⟨(R Z1506 u62 62),(R Z4156 u62 62),(R Z1506 u62 62),(R Z1506 u62 62)⟩,(R u57 Z2070 57),(R Z2726 u181 181)⟩,⟨⟨Z963,Z3901,Z963,Z963⟩,Z1618,(R (R Z2323 u105 105) u125 125),Z2835⟩⟩,⟨⟨⟨Z141,(R u57 (R u43 Z3013 43) 57),Z141,Z141⟩,⟨(R u71 Z1148 71),(R Z4011 u62 62),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1818,Z2476⟩,⟨⟨Z609,Z3309,Z609,Z609⟩,⟨(R u12 Z1394 12),Z4097,(R u12 Z1394 12),(R u12 Z1394 12)⟩,Z1958,Z2657⟩,⟨⟨(R u65 Z821 65),Z3611,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1526,(R u122 Z2163 122),Z2766⟩,⟨⟨Z999,Z3921,Z999,Z999⟩,Z1638,(R Z2355 u62 62),Z2855⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3195 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1186,Z4045,Z1186,Z1186⟩,Z1847,(R u57 Z2506 57)⟩,⟨⟨(R u6 Z647 6),Z3351,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1430,Z4115,Z1430,Z1430⟩,(R u71 Z1999 71),Z2678⟩,⟨⟨Z872,Z3668,Z872,Z872⟩,Z1562,(R u43 (R u12 Z2233 12) 43),Z2793⟩,⟨⟨Z1035,Z3937,Z1035,Z1035⟩,Z1695,Z2374,Z2888⟩⟩,⟨⟨⟨Z315,(R (R Z3234 u64 64) u191 191),Z315,Z315⟩,⟨Z1214,Z4062,Z1214,Z1214⟩,Z1884,Z2583⟩,⟨⟨(R u71 Z714 71),Z3413,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4140,Z1462,Z1462⟩,Z2034,Z2695⟩,⟨⟨Z925,Z3816,Z925,Z925⟩,Z1584,(R (R Z2273 u76 76) u107 107),Z2813⟩,⟨⟨(R u6 Z1071 6),Z3972,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,Z2411,Z2907⟩⟩⟩,⟨⟨⟨⟨Z35,(R u122 (R u121 Z2977 121) 122),Z35,Z35⟩,⟨(R u7 Z1118 7),Z3999,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1775,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R Z469 u76 76),Z3297,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R (R Z1372 u75 75) u89 89) u123 123),Z4084,(R (R (R Z1372 u75 75) u89 89) u123 123),(R (R (R Z1372 u75 75) u89 89) u123 123)⟩,(R Z1926 u166 166),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z791 u76 76),Z3524,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨Z1511,(R Z4160 u62 62),Z1511,Z1511⟩,(R u57 Z2081 57),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z977 u148 148),Z3907,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1622,(R (R Z2328 u105 105) u125 125),Z2839⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u122 Z3091 122),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1155 71),Z4032,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R Z1825 u164 164),Z2484⟩,⟨⟨Z616,Z3313,Z616,Z616⟩,⟨Z1405,Z4101,Z1405,Z1405⟩,(R u7 Z1968 7),Z2661⟩,⟨⟨Z845,Z3635,Z845,Z845⟩,Z1531,(R u43 (R u11 Z2188 11) 43),Z2780⟩,⟨⟨Z1003,Z3925,Z1003,Z1003⟩,(R u1 Z1647 1),Z2359,Z2859⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3200,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1191,Z4049,Z1191,Z1191⟩,Z1851,Z2548⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1437,Z4119,Z1437,Z1437⟩,(R u71 Z2004 71),Z2682⟩,⟨⟨Z892,Z3696,Z892,Z892⟩,Z1566,Z2237,Z2800⟩,⟨⟨Z1043,Z3946,Z1043,Z1043⟩,Z1701,Z2382,Z2892⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3245,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u57 Z1234 57),(R Z4066 u27 27),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1892,Z2606⟩,⟨⟨(R u71 Z727 71),Z3445,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1478 u125 125),Z4144,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2042,Z2700⟩,⟨⟨Z931,Z3823,Z931,Z931⟩,Z1589,Z2279,Z2818⟩,⟨⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1741,Z2422,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R u57 Z2923 57),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1093 70),(R Z3986 u27 27),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1746,(R Z2433 u107 107)⟩,⟨⟨(R u65 Z399 65),(R (R Z3259 u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1286,(R Z4072 u27 27),Z1286,Z1286⟩,Z1905,(R Z2616 u179 179)⟩,⟨⟨(R u12 Z752 12),Z3491,(R u12 Z752 12),(R u12 Z752 12)⟩,⟨Z1483,Z4149,Z1483,Z1483⟩,Z2051,Z2712⟩,⟨⟨Z942,Z3866,Z942,Z942⟩,(R (R Z1610 u64 64) u160 160),(R Z2299 u173 173),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u122 (R u121 Z2982 121) 122),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1127 7),Z4004,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1797 u107 107),Z2468⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3302,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,⟨(R u12 Z1387 12),Z4089,(R u12 Z1387 12),(R u12 Z1387 12)⟩,(R u70 Z1944 70),Z2650⟩,⟨⟨(R u1 Z802 1),Z3551,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1517,(R Z4165 u62 62),Z1517,Z1517⟩,(R (R Z2140 u58 58) u170 170),Z2753⟩,⟨⟨Z983,Z3912,Z983,Z983⟩,Z1627,Z2334,Z2845⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3116 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1170,Z4037,Z1170,Z1170⟩,Z1832,(R u57 Z2493 57)⟩,⟨⟨(R Z627 u69 69),Z3319,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1419,Z4107,Z1419,Z1419⟩,(R u7 Z1977 7),Z2666⟩,⟨⟨Z854,Z3644,Z854,Z854⟩,Z1538,(R u43 Z2226 43),Z2785⟩,⟨⟨Z1019,Z3930,Z1019,Z1019⟩,(R u1 Z1659 1),Z2365,(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3211,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1200,Z4055,Z1200,Z1200⟩,(R Z1874 u5 5),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u70 Z670 70),Z3380,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1450 u157 157),Z4133,(R Z1450 u157 157),(R Z1450 u157 157)⟩,Z2016,Z2688⟩,⟨⟨Z898,Z3749,Z898,Z898⟩,Z1572,(R u12 Z2242 12),Z2806⟩,⟨⟨(R Z1054 u69 69),Z3956,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1715,(R u43 Z2388 43),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2927 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1100 70),Z3990,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1752,Z2439⟩,⟨⟨(R u12 Z434 12),(R (R Z3263 u123 123) u125 125),(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R (R Z1295 u58 58) u154 154),(R Z4076 u27 27),(R (R Z1295 u58 58) u154 154),(R (R Z1295 u58 58) u154 154)⟩,(R u6 Z1915 6),Z2626⟩,⟨⟨Z768,Z3501,Z768,Z768⟩,⟨Z1492,Z4153,Z1492,Z1492⟩,Z2061,(R Z2723 u181 181)⟩,⟨⟨Z950,Z3896,Z950,Z950⟩,Z1615,Z2306,Z2832⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 (R u43 Z3002 43) 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1142 71),Z4008,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1801,Z2472⟩,⟨⟨Z590,Z3306,Z590,Z590⟩,⟨(R u12 Z1391 12),Z4094,(R u12 Z1391 12),(R u12 Z1391 12)⟩,(R u70 Z1950 70),Z2654⟩,⟨⟨(R u1 Z809 1),Z3602,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1522,(R u122 Z2157 122),Z2759⟩,⟨⟨Z994,Z3916,Z994,Z994⟩,Z1635,(R Z2352 u62 62),Z2850⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u57 Z3123 57),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1178,Z4042,Z1178,Z1178⟩,Z1839,(R u57 Z2502 57)⟩,⟨⟨(R u6 Z641 6),Z3325,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1427 u76 76),(R Z4111 u62 62),(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u71 Z1993 71),Z2675⟩,⟨⟨Z863,Z3663,Z863,Z863⟩,(R Z1558 u15 15),(R u43 (R u12 Z2230 12) 43),Z2790⟩,⟨⟨(R Z1028 u5 5),Z3934,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u65 Z1679 65),Z2369,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1210,Z4059,Z1210,Z1210⟩,Z1880,Z2579⟩,⟨⟨(R u70 Z677 70),Z3386,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R Z1454 u157 157),Z4137,(R Z1454 u157 157),(R Z1454 u157 157)⟩,Z2025,Z2692⟩,⟨⟨Z911,Z3810,Z911,Z911⟩,Z1578,Z2266,Z2810⟩,⟨⟨(R u6 Z1060 6),Z3966,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1721,Z2396,Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u122 (R u121 Z2974 121) 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z3994,Z1110,Z1110⟩,(R u43 Z1763 43),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z453,Z3294,Z453,Z453⟩,⟨Z1353,Z4081,Z1353,Z1353⟩,(R u6 Z1923 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z786 u76 76),Z3519,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1508,Z4157,Z1508,Z1508⟩,(R u57 Z2072 57),Z2729⟩,⟨⟨(R Z973 u148 148),Z3902,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1619,(R (R Z2325 u105 105) u125 125),Z2836⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3052,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1150 71),(R Z4012 u62 62),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1820 u164 164),Z2478⟩,⟨⟨Z610,Z3310,Z610,Z610⟩,⟨(R u12 Z1395 12),Z4098,(R u12 Z1395 12),(R u12 Z1395 12)⟩,(R u7 Z1962 7),Z2658⟩,⟨⟨(R u65 Z824 65),Z3613,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1528,(R Z2165 u105 105),(R Z2775 u62 62)⟩,⟨⟨Z1000,Z3922,Z1000,Z1000⟩,Z1639,Z2356,Z2856⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3196 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1187,(R Z4046 u62 62),Z1187,Z1187⟩,Z1848,Z2511⟩,⟨⟨(R u6 Z648 6),Z3352,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1431,Z4116,Z1431,Z1431⟩,(R u71 Z2000 71),Z2679⟩,⟨⟨Z873,Z3670,Z873,Z873⟩,Z1563,Z2234,Z2794⟩,⟨⟨Z1037,Z3938,Z1037,Z1037⟩,Z1696,Z2377,Z2889⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3235 u64 64) u191 191),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1215,(R Z4063 u27 27),Z1215,Z1215⟩,Z1886,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z720 71),Z3415,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1468,Z4141,Z1468,Z1468⟩,Z2035,Z2697⟩,⟨⟨Z926,Z3817,Z926,Z926⟩,Z1585,(R (R Z2274 u76 76) u107 107),Z2814⟩,⟨⟨(R u6 Z1073 6),Z3974,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,Z2412,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u122 (R u121 Z2978 121) 122),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1120 7),Z4000,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2462⟩,⟨⟨(R Z473 u76 76),Z3298,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R (R Z1373 u75 75) u123 123),Z4085,(R (R Z1373 u75 75) u123 123),(R (R Z1373 u75 75) u123 123)⟩,(R u70 Z1935 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z792,Z3545,Z792,Z792⟩,⟨Z1512,Z4161,Z1512,Z1512⟩,Z2117,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z978,Z3908,Z978,Z978⟩,Z1623,Z2329,Z2840⟩⟩,⟨⟨⟨(R u6 Z258 6),(R u122 Z3092 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1156 71),(R Z4033 u27 27),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1828,Z2485⟩,⟨⟨Z618,Z3315,Z618,Z618⟩,⟨Z1406,Z4102,Z1406,Z1406⟩,(R u7 Z1971 7),Z2662⟩,⟨⟨Z847,Z3637,Z847,Z847⟩,Z1532,(R (R u43 Z2191 43) u171 171),Z2781⟩,⟨⟨Z1004,Z3926,Z1004,Z1004⟩,(R u1 Z1649 1),Z2360,Z2862⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R u122 Z3201 122),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1193,Z4050,Z1193,Z1193⟩,Z1852,Z2551⟩,⟨⟨(R u70 Z661 70),Z3373,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1439,Z4120,Z1439,Z1439⟩,Z2005,Z2683⟩,⟨⟨Z894,Z3742,Z894,Z894⟩,Z1567,(R u12 Z2238 12),Z2801⟩,⟨⟨Z1045,Z3948,Z1045,Z1045⟩,Z1704,(R u43 Z2383 43),Z2893⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3246,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R (R Z1237 u9 9) u27 27),(R Z4068 u27 27),(R (R Z1237 u9 9) u27 27),(R (R Z1237 u9 9) u27 27)⟩,Z1895,Z2607⟩,⟨⟨(R u71 Z732 71),Z3446,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4145 u62 62),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2043,Z2701⟩,⟨⟨Z933,Z3824,Z933,Z933⟩,Z1592,Z2280,Z2819⟩,⟨⟨(R Z1079 u150 150),Z3982,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1742,Z2424,(R u57 Z2919 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2924 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1095 70),Z3987,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u43 Z1748 43),(R Z2434 u107 107)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),(R (R Z3260 u123 123) u125 125),(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,⟨(R (R Z1291 u58 58) u154 154),(R Z4073 u27 27),(R (R Z1291 u58 58) u154 154),(R (R Z1291 u58 58) u154 154)⟩,(R u6 Z1909 6),(R Z2618 u179 179)⟩,⟨⟨Z755,Z3496,Z755,Z755⟩,⟨Z1484,Z4150,Z1484,Z1484⟩,Z2054,Z2719⟩,⟨⟨Z945,Z3867,Z945,Z945⟩,(R (R Z1612 u64 64) u160 160),(R Z2301 u173 173),Z2829⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u122 Z2998 122),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1129 7),Z4005,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1798 u107 107),Z2469⟩,⟨⟨(R u12 Z538 12),Z3303,(R u12 Z538 12),(R u12 Z538 12)⟩,⟨Z1388,Z4090,Z1388,Z1388⟩,(R u70 Z1946 70),Z2651⟩,⟨⟨(R u1 Z804 1),Z3555,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1518,Z4166,Z1518,Z1518⟩,(R (R Z2141 u58 58) u170 170),Z2754⟩,⟨⟨Z984,Z3913,Z984,Z984⟩,Z1631,Z2336,Z2846⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u57 Z3117 57),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1172,Z4039,Z1172,Z1172⟩,Z1833,(R u57 Z2496 57)⟩,⟨⟨(R Z628 u69 69),Z3320,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1424 u76 76),Z4108,(R Z1424 u76 76),(R Z1424 u76 76)⟩,(R u7 Z1978 7),Z2667⟩,⟨⟨Z856,Z3645,Z856,Z856⟩,Z1543,(R u43 (R u12 Z2227 12) 43),Z2786⟩,⟨⟨Z1022,Z3931,Z1022,Z1022⟩,(R Z1661 u161 161),Z2366,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3225,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1202,Z4056,Z1202,Z1202⟩,(R Z1875 u5 5),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u70 Z673 70),Z3382,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1451 u157 157),Z4134,(R Z1451 u157 157),(R Z1451 u157 157)⟩,Z2019,Z2689⟩,⟨⟨Z899,Z3756,Z899,Z899⟩,Z1573,(R u12 Z2243 12),Z2807⟩,⟨⟨(R Z1055 u69 69),Z3958,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1716,Z2390,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2928 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1102 70),Z3991,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u43 Z1754 43),Z2444⟩,⟨⟨(R u12 Z437 12),Z3291,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨Z1307,Z4077,Z1307,Z1307⟩,(R u6 Z1918 6),Z2627⟩,⟨⟨Z769,Z3505,Z769,Z769⟩,⟨Z1493,Z4154,Z1493,Z1493⟩,Z2062,(R Z2724 u181 181)⟩,⟨⟨Z951,Z3898,Z951,Z951⟩,Z1616,Z2311,Z2833⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3010 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1144 71),Z4009,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1803,Z2474⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3307,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,⟨(R u12 Z1392 12),Z4095,(R u12 Z1392 12),(R u12 Z1392 12)⟩,(R u70 Z1951 70),Z2655⟩,⟨⟨(R u1 Z811 1),Z3603,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1523,(R u122 Z2160 122),Z2760⟩,⟨⟨Z995,Z3917,Z995,Z995⟩,Z1636,(R Z2353 u62 62),Z2853⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u57 Z3124 57),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1181,Z4043,Z1181,Z1181⟩,Z1842,(R u57 Z2503 57)⟩,⟨⟨(R u6 Z642 6),Z3327,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1428,Z4112,Z1428,Z1428⟩,(R u71 Z1994 71),Z2676⟩,⟨⟨Z866,Z3665,Z866,Z866⟩,(R (R Z1560 u15 15) u27 27),(R u43 Z2231 43),Z2791⟩,⟨⟨Z1032,(R Z3935 u62 62),Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),Z2371,Z2886⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z3232 u64 64) u191 191),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1212,Z4060,Z1212,Z1212⟩,Z1881,(R u122 Z2581 122)⟩,⟨⟨(R u70 Z679 70),Z3388,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1456,(R Z4138 u62 62),Z1456,Z1456⟩,Z2028,Z2693⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3811,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1579,(R (R Z2271 u76 76) u107 107),Z2811⟩,⟨⟨(R u6 Z1063 6),Z3968,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1722,(R u43 Z2399 43),Z2904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u122 (R u121 Z2975 121) 122),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1113 7),Z3997,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1769 u3 3),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z454,Z3295,Z454,Z454⟩,⟨(R (R Z1370 u89 89) u123 123),Z4082,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1924 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z787 u76 76),Z3521,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1509,Z4158,Z1509,Z1509⟩,(R u57 (R u43 Z2076 43) 57),Z2736⟩,⟨⟨(R Z975 u148 148),Z3905,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1620,(R Z2326 u125 125),Z2837⟩⟩,⟨⟨⟨(R Z164 u3 3),(R u122 Z3089 122),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1152 71),Z4013,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1823 u164 164),Z2482⟩,⟨⟨Z612,Z3311,Z612,Z612⟩,⟨Z1402,Z4099,Z1402,Z1402⟩,(R u7 Z1965 7),Z2659⟩,⟨⟨(R u65 Z830 65),Z3632,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,(R u43 Z2181 43),(R Z2777 u62 62)⟩,⟨⟨Z1001,Z3923,Z1001,Z1001⟩,Z1640,Z2357,Z2857⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 Z3197 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1189,Z4047,Z1189,Z1189⟩,Z1849,Z2541⟩,⟨⟨(R u6 Z650 6),Z3353,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1433,Z4117,Z1433,Z1433⟩,(R u71 Z2002 71),Z2680⟩,⟨⟨Z878,Z3689,Z878,Z878⟩,Z1564,Z2235,Z2796⟩,⟨⟨Z1039,Z3941,Z1039,Z1039⟩,Z1698,Z2380,Z2890⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3236 u64 64) u191 191),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1223 57),(R Z4064 u27 27),(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1889,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z721 71),Z3441,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4142,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2038,Z2698⟩,⟨⟨Z928,Z3820,Z928,Z928⟩,Z1586,Z2276,Z2815⟩,⟨⟨(R u6 Z1074 6),(R Z3976 u62 62),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1730,Z2416,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u122 (R u121 Z2979 121) 122),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1122 7),Z4001,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1784,Z2463⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3299,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),Z4086,(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,(R u70 Z1938 70),Z2647⟩,⟨⟨(R u1 Z795 1),Z3546,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1513,Z4162,Z1513,Z1513⟩,Z2126,(R Z2750 u125 125)⟩,⟨⟨Z979,(R Z3909 u27 27),Z979,Z979⟩,Z1624,Z2330,Z2841⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u122 Z3093 122),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1158,Z4034,Z1158,Z1158⟩,Z1829,Z2486⟩,⟨⟨Z619,Z3316,Z619,Z619⟩,⟨Z1408,Z4104,Z1408,Z1408⟩,(R u7 Z1973 7),Z2663⟩,⟨⟨Z849,Z3639,Z849,Z849⟩,Z1533,Z2223,Z2782⟩,⟨⟨Z1005,Z3927,Z1005,Z1005⟩,(R u1 Z1650 1),Z2361,Z2863⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u122 Z3202 122),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1194,Z4051,Z1194,Z1194⟩,Z1860,Z2560⟩,⟨⟨(R u70 Z664 70),Z3375,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1440,(R Z4121 u62 62),Z1440,Z1440⟩,Z2011,Z2684⟩,⟨⟨Z895,Z3743,Z895,Z895⟩,Z1569,(R u12 Z2239 12),Z2802⟩,⟨⟨Z1048,(R Z3950 u27 27),Z1048,Z1048⟩,Z1705,Z2384,Z2894⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3247,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1269,(R Z4069 u27 27),Z1269,Z1269⟩,(R Z1900 u69 69),Z2610⟩,⟨⟨(R Z735 u75 75),Z3472,(R Z735 u75 75),(R Z735 u75 75)⟩,⟨(R (R Z1480 u89 89) u125 125),Z4146,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2045,Z2703⟩,⟨⟨Z935,Z3825,Z935,Z935⟩,Z1595,Z2289,Z2820⟩,⟨⟨(R u70 Z1086 70),Z3983,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1743,(R Z2429 u107 107),(R u57 Z2920 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2925 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1097 70),Z3988,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1749,Z2435⟩,⟨⟨Z421,(R Z3261 u125 125),Z421,Z421⟩,⟨(R (R Z1292 u58 58) u154 154),(R Z4074 u27 27),(R (R Z1292 u58 58) u154 154),(R (R Z1292 u58 58) u154 154)⟩,(R u6 Z1912 6),(R Z2619 u179 179)⟩,⟨⟨(R u12 Z758 12),Z3498,(R u12 Z758 12),(R u12 Z758 12)⟩,⟨Z1486,(R Z4151 u62 62),Z1486,Z1486⟩,Z2059,(R Z2721 u181 181)⟩,⟨⟨Z947,Z3868,Z947,Z947⟩,(R (R Z1613 u64 64) u160 160),(R Z2302 u173 173),Z2830⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3000 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1130 7),Z4006,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1799,Z2470⟩,⟨⟨(R (R u12 Z553 12) u140 140),Z3304,(R (R u12 Z553 12) u140 140),(R (R u12 Z553 12) u140 140)⟩,⟨(R u12 Z1389 12),Z4091,(R u12 Z1389 12),(R u12 Z1389 12)⟩,(R u70 Z1947 70),Z2652⟩,⟨⟨(R u1 Z806 1),Z3560,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1519,(R Z4167 u62 62),Z1519,Z1519⟩,(R (R Z2143 u58 58) u170 170),Z2756⟩,⟨⟨Z986,Z3914,Z986,Z986⟩,Z1632,Z2340,Z2847⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u57 Z3118 57),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1174,Z4040,Z1174,Z1174⟩,Z1834,(R u57 Z2497 57)⟩,⟨⟨Z633,Z3321,Z633,Z633⟩,⟨(R Z1425 u76 76),Z4109,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u71 Z1988 71),Z2672⟩,⟨⟨Z858,Z3651,Z858,Z858⟩,Z1549,(R u43 Z2228 43),Z2787⟩,⟨⟨(R Z1025 u5 5),Z3932,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1670 65),Z2367,(R Z2882 u184 184)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3226,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1204,Z4057,Z1204,Z1204⟩,(R Z1876 u5 5),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z674 70),Z3384,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1452 u157 157),Z4135,(R Z1452 u157 157),(R Z1452 u157 157)⟩,Z2022,Z2690⟩,⟨⟨Z902,Z3773,Z902,Z902⟩,Z1575,Z2260,Z2808⟩,⟨⟨(R Z1056 u69 69),Z3962,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1717,(R u43 Z2393 43),Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R u57 Z2929 57) u58 58) u185 185),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1103 70),Z3992,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u43 Z1757 43),Z2450⟩,⟨⟨Z440,Z3292,Z440,Z440⟩,⟨(R u122 Z1308 122),Z4078,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u6 Z1920 6),Z2630⟩,⟨⟨Z775,Z3506,Z775,Z775⟩,⟨(R Z1505 u62 62),Z4155,(R Z1505 u62 62),(R Z1505 u62 62)⟩,(R u57 (R u43 Z2067 43) 57),(R Z2725 u181 181)⟩,⟨⟨Z952,Z3900,Z952,Z952⟩,Z1617,Z2317,Z2834⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 (R u43 Z3011 43) 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1146 71),Z4010,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1812,Z2475⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3308,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,⟨Z1393,Z4096,Z1393,Z1393⟩,Z1952,Z2656⟩,⟨⟨(R Z814 u145 145),Z3610,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1525,Z2161,Z2765⟩,⟨⟨Z998,Z3918,Z998,Z998⟩,Z1637,(R Z2354 u62 62),Z2854⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3129 u62 62),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1184,Z4044,Z1184,Z1184⟩,Z1846,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z644 6),Z3328,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1429,Z4114,Z1429,Z1429⟩,(R u71 Z1997 71),Z2677⟩,⟨⟨Z868,Z3666,Z868,Z868⟩,Z1561,(R u43 (R u12 Z2232 12) 43),Z2792⟩,⟨⟨Z1034,(R Z3936 u62 62),Z1034,Z1034⟩,Z1693,Z2372,Z2887⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3233 u64 64) u191 191),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1213,(R Z4061 u62 62),Z1213,Z1213⟩,Z1883,(R u122 Z2582 122)⟩,⟨⟨Z682,Z3390,Z682,Z682⟩,⟨Z1457,Z4139,Z1457,Z1457⟩,Z2033,Z2694⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3813,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1581,(R (R Z2272 u76 76) u107 107),Z2812⟩,⟨⟨(R u6 Z1069 6),Z3970,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2410,Z2906⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u122 (R u121 Z2976 121) 122),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1116 7),Z3998,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1773,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z468 u76 76),Z3296,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R (R (R Z1371 u75 75) u89 89) u123 123),Z4083,(R (R (R Z1371 u75 75) u89 89) u123 123),(R (R (R Z1371 u75 75) u89 89) u123 123)⟩,(R u6 Z1925 6),(R Z2643 u113 113)⟩,⟨⟨(R Z790 u76 76),Z3522,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1510,Z4159,Z1510,Z1510⟩,(R u57 (R u43 Z2078 43) 57),Z2742⟩,⟨⟨(R Z976 u148 148),Z3906,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1621,(R (R Z2327 u105 105) u125 125),Z2838⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u122 Z3090 122),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1153 71),Z4014,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1824 u164 164),Z2483⟩,⟨⟨Z613,Z3312,Z613,Z613⟩,⟨Z1403,(R Z4100 u62 62),Z1403,Z1403⟩,(R u7 Z1967 7),Z2660⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3633,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1530,(R u43 (R u11 Z2185 11) 43),(R Z2778 u62 62)⟩,⟨⟨Z1002,Z3924,Z1002,Z1002⟩,(R u1 Z1644 1),Z2358,Z2858⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3198,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1190,(R Z4048 u27 27),Z1190,Z1190⟩,Z1850,Z2547⟩,⟨⟨(R u6 Z651 6),Z3359,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1434,Z4118,Z1434,Z1434⟩,(R u71 Z2003 71),Z2681⟩,⟨⟨Z882,Z3690,Z882,Z882⟩,Z1565,(R u12 Z2236 12),Z2797⟩,⟨⟨Z1041,Z3942,Z1041,Z1041⟩,Z1699,Z2381,Z2891⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3237 u191 191),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1225 57),(R Z4065 u27 27),(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1890,Z2594⟩,⟨⟨(R u71 Z726 71),Z3443,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4143,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2039,Z2699⟩,⟨⟨Z929,Z3821,Z929,Z929⟩,Z1587,Z2278,Z2817⟩,⟨⟨(R u6 Z1076 6),Z3978,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1733,Z2418,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u122 (R u121 Z2980 121) 122),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1124 7),Z4002,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1794 u107 107),Z2465⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3300,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,⟨Z1375,Z4087,Z1375,Z1375⟩,(R u70 Z1940 70),Z2648⟩,⟨⟨(R u1 Z798 1),Z3547,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1514,(R Z4163 u62 62),Z1514,Z1514⟩,Z2135,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z981,(R Z3910 u27 27),Z981,Z981⟩,Z1625,Z2331,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3096,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1163,Z4035,Z1163,Z1163⟩,Z1830,Z2487⟩,⟨⟨Z622,Z3317,Z622,Z622⟩,⟨Z1410,Z4105,Z1410,Z1410⟩,(R u7 Z1974 7),Z2664⟩,⟨⟨Z850,Z3641,Z850,Z850⟩,Z1534,(R u43 Z2224 43),Z2783⟩,⟨⟨Z1008,Z3928,Z1008,Z1008⟩,(R u1 Z1653 1),Z2362,Z2869⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u122 Z3203 122),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1196,Z4052,Z1196,Z1196⟩,Z1866,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u70 Z667 70),Z3376,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1442,Z4122,Z1442,Z1442⟩,Z2013,Z2685⟩,⟨⟨Z896,Z3745,Z896,Z896⟩,Z1570,Z2240,Z2804⟩,⟨⟨(R Z1051 u69 69),Z3952,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2385,Z2895⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3257,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1274,(R Z4070 u27 27),Z1274,Z1274⟩,(R Z1901 u69 69),Z2613⟩,⟨⟨Z739,Z3488,Z739,Z739⟩,⟨Z1481,Z4147,Z1481,Z1481⟩,Z2048,Z2704⟩,⟨⟨Z937,Z3854,Z937,Z937⟩,Z1601,(R Z2297 u173 173),Z2821⟩,⟨⟨(R u70 Z1089 70),Z3984,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,(R Z2430 u107 107),(R u57 Z2921 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438096 ok2438096)
