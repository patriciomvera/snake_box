import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2458746 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 129207851638955) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 3424597) (lf 29140078370853) (lf 29140078370853)) (node (lf 9224227823600260169882) (lf 128657893703776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1531272257522401300)) (node (node (lf 1433759) (lf 1941713) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034107016) (lf 10201636888) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866543) (lf 52232909840411)) (node (node (lf 12282159251) (lf 17114833145) (lf 12282159251) (lf 12282159251)) (node (lf 11215841098488869093392) (lf 12080783412) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 56630151028807) (lf 12913288357382577569822)) (node (node (lf 14832345237) (lf 3522845) (lf 14832345237) (lf 14832345237)) (node (lf 66524816023607) (lf 126455917625396) (lf 66524816023607) (lf 66524816023607)) (lf 5436448843) (lf 7449944167))) (node (node (node (lf 565253) (lf 13429788191944442740780) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3490145) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 68723570810925) (lf 138555109113976) (lf 68723570810925) (lf 68723570810925)) (lf 14564352199)) (node (node (lf 1812127763) (lf 1040439) (lf 1812127763) (lf 1812127763)) (node (lf 129205167055019) (lf 15435874309) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 9224371956933029675210)) (node (node (lf 6789122479188201341064) (lf 2040001) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12282388643) (lf 15302008932) (lf 12282388643) (lf 12282388643)) (lf 57729796874309) (lf 12986944728738600517712)) (node (node (lf 10671579287) (lf 3162411) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974313) (lf 139650191573046) (lf 101717107974313) (lf 101717107974313)) (lf 15906513101) (lf 1071983720075411622))) (node (node (node (lf 79791760605864921497911300) (lf 139104127590573) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875314855) (lf 3342701) (lf 127005875314855) (lf 127005875314855)) (lf 7084401006900703232156) (lf 66526963769429)) (node (node (lf 46731190542357) (lf 17114816731) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686315) (lf 12080021511) (lf 11879686315) (lf 11879686315)) (lf 14161633475) (lf 68725987057741)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (node (lf 103916265447573) (lf 109961363914776) (lf 103916265447573) (lf 103916265447573)) (lf 119311039013061) (lf 15504023779)) (node (node (lf 87046200935750735069642768) (lf 3391803) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 136902151184553) (lf 125357211287616) (lf 136902151184553) (lf 136902151184553)) (lf 14966972619) (lf 128108608659625))) (node (node (node (lf 1417373) (lf 17114718415) (lf 1417373) (lf 1417373)) (node (lf 89464347826474012186542088) (lf 3416479) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 69823216705591) (lf 16711885001)) (node (node (lf 7822122132367603810436) (lf 16980598973) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 15301640199) (lf 4228243495) (lf 4228243495)) (lf 125907571876035) (lf 123709890928797)) (node (node (lf 4093878299) (lf 3178773) (lf 4093878299) (lf 4093878299)) (node (lf 105015642841255) (lf 119858042454056) (lf 105015642841255) (lf 105015642841255)) (lf 58829979607107) (lf 1603338648727093284)) (node (node (lf 11208532131) (lf 3457347) (lf 11208532131) (lf 11208532131)) (node (lf 105016045559987) (lf 123159530176596) (lf 105016045559987) (lf 105016045559987)) (lf 15101206729) (lf 136904835670185)))) (node (node (node (node (lf 1597573) (lf 9224444023324234301610) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3359067) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738222026781) (lf 126459138850916) (lf 35738222026781) (lf 35738222026781)) (lf 121510330785989)) (node (node (lf 1187857) (lf 1071986469257216176) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 12214255621) (lf 58827831894059) (lf 58827831894059)) (lf 7084410014100092207262) (lf 1558296054712582170)) (node (node (lf 84626873552489231146975240) (lf 2089209) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783081) (lf 12483436602) (lf 106114751783081) (lf 106114751783081)) (lf 13893181639) (lf 17114603743)) (node (node (lf 2214846491) (lf 3277089) (lf 2214846491) (lf 2214846491)) (node (lf 35737953542185) (lf 139650057355316) (lf 35737953542185) (lf 35737953542185)) (lf 6241787981) (lf 128108608643239))) (node (node (node (lf 1613957) (lf 15906726061) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3391845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115557187741) (lf 14564253847)) (node (node (lf 14161191059) (lf 8120901689) (lf 14161191059) (lf 14161191059)) (node (lf 1053944579064430763) (lf 16643981317) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575609) (lf 9224362949183415074970)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 6863008549520194945170) (lf 15704662122) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 57729796874249) (lf 12986944727638820388896)) (node (node (lf 14966579351) (lf 3211569) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719513) (lf 119859250413626) (lf 106115288719513) (lf 106115288719513)) (lf 8707854109071898132676) (lf 57731273498665))) (node (node (node (lf 7379454313395251101828) (lf 61030076833871) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127005875364007) (lf 3252619) (lf 127005875364007) (lf 127005875364007)) (lf 9298010295745849426076) (lf 66526426865689)) (node (node (lf 83418980840616371454885892) (lf 16846119099) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686309) (lf 12482723847) (lf 11879686309) (lf 11879686309)) (lf 46734143692867) (lf 105180088500219139439820828)) (node (node (lf 120409073885339) (lf 3178765) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 125354526933016) (lf 846777897163571364) (lf 846777897163571364)) (lf 8560262142083443769540) (lf 15772475619)) (node (node (lf 123705863954585) (lf 3244351) (lf 123705863954585) (lf 123705863954585)) (node (lf 9150449853405433594024) (lf 138551351017536) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040845519) (lf 136904835915977))) (node (node (node (lf 253969) (lf 131407411994799) (lf 253969) (lf 253969)) (node (lf 101716168335525) (lf 3539325) (lf 101716168335525) (lf 101716168335525)) (lf 106115691405495) (lf 136904298930389)) (node (node (lf 1237015) (lf 8523735103) (lf 1237015) (lf 1237015)) (node (lf 16040468655) (lf 15704580202) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 8265136760400524181660)) (node (node (lf 4093878293) (lf 3227927) (lf 4093878293) (lf 4093878293)) (node (lf 855785096552530086) (lf 128654135607336) (lf 855785096552530086) (lf 855785096552530086)) (lf 120410282221763) (lf 128108474425509)) (node (node (lf 11476983971) (lf 3424585) (lf 11476983971) (lf 11476983971)) (node (lf 103916399583387) (lf 136353669906516) (lf 103916399583387) (lf 103916399583387)) (lf 14295916739) (lf 61030211084331)))) (node (node (node (node (lf 1335443) (lf 68726792478821) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3539291) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860085) (lf 139653278580836) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701)) (node (node (lf 663569) (lf 1859795) (lf 663569) (lf 663569)) (node (lf 96218878664867) (lf 12885426181) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588483047582) (lf 138003676373211)) (node (node (lf 84628054252200188107210760) (lf 2089153) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11879686313) (lf 13422960712) (lf 11879686313) (lf 11879686313)) (lf 127007486173379) (lf 14967070879)) (node (node (lf 4228112407) (lf 3309861) (lf 4228112407) (lf 4228112407)) (node (lf 66524279119913) (lf 116560447045686) (lf 66524279119913) (lf 66524279119913)) (lf 7315628109) (lf 131407143526599))) (node (node (node (lf 1122439) (lf 139104127639757) (lf 1122439) (lf 1122439)) (node (lf 56628003266595) (lf 3539301) (lf 56628003266595) (lf 56628003266595)) (lf 139100906021045) (lf 14966907031)) (node (node (lf 14161240211) (lf 16711884985) (lf 14161240211) (lf 14161240211)) (node (lf 7315234859) (lf 17046683653) (lf 7315234859) (lf 7315234859)) (lf 5033746499) (lf 68725987057755)) (node (node (lf 50029859676187) (lf 3252619) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674337476644) (lf 16912621692) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 99135754527527676485861384) (lf 15101321425)) (node (node (lf 35736342749209) (lf 3424565) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614297241) (lf 128655343566906) (lf 136901614297241) (lf 136901614297241)) (lf 6376005711) (lf 66527500738633))) (node (node (node (lf 630813) (lf 13503516619794991923246) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3449251) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 66526426767385)) (node (node (lf 99516339626131) (lf 208915598770268) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 13422362631) (lf 15906349229) (lf 15906349229)) (lf 55531042021443) (lf 123709890977949)) (node (node (lf 120409073868947) (lf 3293453) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 138548666662936) (lf 846777897163456660) (lf 846777897163456660)) (lf 8560262142083443769480) (lf 15772442787)) (node (node (lf 8264866511433774596240) (lf 3375425) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1531963) (lf 123158724870216) (lf 1531963) (lf 1531963)) (lf 53331750412361) (lf 15638241481))) (node (node (node (lf 647199) (lf 9372022478413690945710) (lf 647199) (lf 647199)) (node (lf 128105521160359) (lf 3441023) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372719) (lf 136903762026649)) (node (node (lf 87421443301523) (lf 17114816703) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819226791) (lf 16912539772) (lf 12819226791) (lf 12819226791)) (lf 7822338331541218279556) (lf 9298167940976408625308)) (node (node (lf 10805813403) (lf 3408153) (lf 10805813403) (lf 10805813403)) (node (lf 855784546461073558) (lf 100067638165556) (lf 855784546461073558) (lf 855784546461073558)) (lf 129206509461699) (lf 128108474179749)) (node (node (lf 15235113123) (lf 3162443) (lf 15235113123) (lf 15235113123)) (node (lf 138001528610987) (lf 125358956118106) (lf 138001528610987) (lf 138001528610987)) (lf 1728659) (lf 1630363545496281130)))) (node (node (node (node (lf 1089541) (lf 68726792478765) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3342687) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221977629) (lf 139653412798566) (lf 35738221977629) (lf 35738221977629)) (lf 990910679573217428)) (node (node (lf 1712273) (lf 1040505) (lf 1712273) (lf 1712273)) (node (lf 129204227498147) (lf 14630821978) (lf 129204227498147) (lf 129204227498147)) (lf 35738221944865) (lf 138003542139035)) (node (node (lf 119309428007063) (lf 16980582593) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550840499) (lf 14630920282) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 17114587295)) (node (node (lf 10805829787) (lf 3408169) (lf 10805829787) (lf 10805829787)) (node (lf 66524816023577) (lf 126456051843126) (lf 66524816023577) (lf 66524816023577)) (lf 14832738507) (lf 1071984270166999238))) (node (node (node (lf 1122313) (lf 15906676909) (lf 1122313) (lf 1122313)) (node (lf 100616656707747) (lf 3391851) (lf 100616656707747) (lf 100616656707747)) (lf 106115557138589) (lf 122060287819926)) (node (node (lf 29138736029715) (lf 16980599019) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 10200743943) (lf 4094009381) (lf 4094009381)) (lf 14161584323) (lf 51133398294557)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 98966247473176) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 110514274869385) (lf 15101304993)) (node (node (lf 53328528777241) (lf 3359031) (lf 53328528777241) (lf 53328528777241)) (node (lf 101716973658265) (lf 109964048269376) (lf 101716973658265) (lf 101716973658265)) (lf 14027448519) (lf 13282196222757367775272))) (node (node (node (lf 1679505) (lf 16040943791) (lf 1679505) (lf 1679505)) (node (lf 57727649128485) (lf 3187075) (lf 57727649128485) (lf 57727649128485)) (lf 35738356211743) (lf 14564368537)) (node (node (lf 117108525703317) (lf 1711436585126035516) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 14630469639) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 139103053766861)) (node (node (lf 981886983818403986) (lf 3244303) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107957911) (lf 102265856147496) (lf 101717107957911) (lf 101717107957911)) (lf 50032947060803) (lf 57731139018789)) (node (node (lf 1335331) (lf 3506497) (lf 1335331) (lf 1335331)) (node (lf 1414164371881811994) (lf 136352864600136) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14027448521) (lf 128108474212521))) (node (node (node (lf 1695889) (lf 16040927409) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123428) (lf 1106053) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117023) (lf 9150593986187708924056)) (node (node (lf 10671562903) (lf 140204578824383) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 10201735192) (lf 1450033) (lf 1450033)) (lf 8412670172896167501956) (lf 53332690034719)) (node (node (lf 10805813397) (lf 3522841) (lf 10805813397) (lf 10805813397)) (node (lf 31339772813337) (lf 116560312827956) (lf 31339772813337) (lf 31339772813337)) (lf 1053955576194228418) (lf 1044961022799544484)) (node (node (lf 55528088969251) (lf 3244369) (lf 55528088969251) (lf 55528088969251)) (node (lf 9224227824150620029098) (lf 138553095848026) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 48933972254741) (lf 130307900334283))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9224444023324234498250) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3473749) (lf 55528357437477) (lf 55528357437477)) (node (lf 1548349) (lf 136354475212896) (lf 1548349) (lf 1548349)) (lf 1531274456545656852)) (node (node (lf 1695903) (lf 1941681) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 11275378728) (lf 1400875) (lf 1400875)) (lf 140200551866527) (lf 1558297154291458122)) (node (node (lf 12282224791) (lf 2089213) (lf 12282224791) (lf 12282224791)) (node (lf 11215908654132681342992) (lf 12214255633) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 113812943986883) (lf 15101321435)) (node (node (lf 14832607389) (lf 3522847) (lf 14832607389) (lf 14832607389)) (node (lf 31339772715033) (lf 128654940913716) (lf 31339772715033) (lf 31339772715033)) (lf 5167996997) (lf 7449927751))) (node (node (node (lf 1122437) (lf 15906726117) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3514795) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723570810909) (lf 139654620758136) (lf 68723570810909) (lf 68723570810909)) (lf 14564352151)) (node (node (lf 10134659219) (lf 843831) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 15436128358) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 8191345281055680184474)) (node (node (lf 7969714099905612644488) (lf 1843393) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12282388627) (lf 15435874321) (lf 12282388627) (lf 12282388627)) (lf 44535120437257) (lf 12986944728738600517664)) (node (node (lf 12819095707) (lf 3309867) (lf 12819095707) (lf 12819095707)) (node (lf 101717107974297) (lf 105565599039546) (lf 101717107974297) (lf 101717107974297)) (lf 14832738501) (lf 1908841))) (node (node (node (lf 110512261243017) (lf 9298226494919463764140) (lf 110512261243017) (lf 110512261243017)) (node (lf 100617059360931) (lf 3162479) (lf 100617059360931) (lf 100617059360931)) (lf 9298023808194401697964) (lf 53332287332377)) (node (node (lf 46732801155093) (lf 17114816699) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234469) (lf 12080701492) (lf 11611234469) (lf 11611234469)) (lf 15235375299) (lf 68725987057693)) (node (node (lf 120407194837147) (lf 3178761) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 116558433779736) (lf 101716973625493) (lf 101716973625493)) (lf 128107132035269) (lf 15772459235)) (node (node (lf 88521357631641) (lf 3440955) (lf 88521357631641) (lf 88521357631641)) (node (lf 136902151184537) (lf 126456722931776) (lf 136902151184537) (lf 136902151184537)) (lf 16040714443) (lf 16712016103))) (node (node (node (lf 1679517) (lf 17114718383) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582280) (lf 3441021) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823216705583) (lf 14564270233)) (node (node (lf 7822230218758660702340) (lf 1139548160517701820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702699) (lf 15435874311) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 139103053717709)) (node (node (lf 6241361947) (lf 3277077) (lf 6241361947) (lf 6241361947)) (node (lf 105015642841239) (lf 123156577386536) (lf 105015642841239) (lf 105015642841239)) (lf 12175328513094859710530) (lf 1603340847750348836)) (node (node (lf 11476967587) (lf 3490115) (lf 11476967587) (lf 11476967587)) (node (lf 105016045559979) (lf 125358553464916) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 9150634525732254580904)))) (node (node (node (node (lf 1204359) (lf 9224435015574619766954) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3391835) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723839311931) (lf 128658162139236) (lf 68723839311931) (lf 68723839311931)) (lf 121510330785941)) (node (node (lf 139273) (lf 2056419) (lf 139273) (lf 139273)) (node (lf 58827831861283) (lf 12214902838) (lf 58827831861283) (lf 58827831861283)) (lf 9371810785588751548590) (lf 1558297154224209946)) (node (node (lf 84628054144109948558278664) (lf 17114800353) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 11879702697) (lf 12885426193) (lf 11879702697) (lf 11879702697)) (lf 127007486189767) (lf 15101321375)) (node (node (lf 6375612447) (lf 3359011) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 102266795671606) (lf 35737953542169) (lf 35737953542169)) (lf 7315529805) (lf 131407277777095))) (node (node (node (lf 73735) (lf 139104127639781) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3424613) (lf 1368103) (lf 1368103)) (lf 139101174472891) (lf 14967005383)) (node (node (lf 10403111059) (lf 1693419987324829752) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 16644087928) (lf 1417261) (lf 1417261)) (lf 7121298999747529801888) (lf 9224371956382669815962)) (node (node (lf 7969822190145161560200) (lf 3195139) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 16643981329) (lf 1482805) (lf 1482805)) (lf 99135164195684672269221896) (lf 123710025212113)) (node (node (lf 14966841503) (lf 3309873) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184567) (lf 123157785346106) (lf 136902151184567) (lf 136902151184567)) (lf 1695823) (lf 66527500755017))) (node (node (node (lf 237585) (lf 61030076833839) (lf 237585) (lf 237585)) (node (lf 6715398561535624495238) (lf 3375481) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 9298023808193998979228) (lf 66526963769417)) (node (node (lf 86321931657363) (lf 9372081034554964132026) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685025453) (lf 12483354682) (lf 12685025453) (lf 12685025453)) (lf 55530236715075) (lf 105181121517887267174711324)) (node (node (lf 102815008776339) (lf 3195149) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 126454038577176) (lf 846777897163571348) (lf 846777897163571348)) (lf 7969930299079227113608) (lf 15504007363)) (node (node (lf 106113677893785) (lf 3277119) (lf 106113677893785) (lf 106113677893785)) (node (lf 9150449853405433594008) (lf 139650862661696) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 8781650092566125297862) (lf 136904835915945))) (node (node (node (lf 385041) (lf 140203773485263) (lf 385041) (lf 385041)) (node (lf 92919941079177) (lf 3359103) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405487) (lf 123709622493337)) (node (node (lf 30238247673875) (lf 1720444884026638398) (lf 30238247673875) (lf 30238247673875)) (node (lf 11745452199) (lf 16643981319) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 9298167940976811344028)) (node (node (lf 6241361941) (lf 3277079) (lf 6241361941) (lf 6241361941)) (node (lf 855785096552530070) (lf 136350717116456) (lf 855785096552530070) (lf 855785096552530070)) (lf 129206375243971) (lf 130307497681093)) (node (node (lf 12013854883) (lf 3457353) (lf 12013854883) (lf 12013854883)) (node (lf 105015911276715) (lf 138552693194836) (lf 105015911276715) (lf 105015911276715)) (lf 14295916691) (lf 59930564976683)))) (node (node (node (node (lf 1597587) (lf 59930565189709) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3277149) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723570860077) (lf 128658296356966) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253)) (node (node (lf 1187977) (lf 1859763) (lf 1187977) (lf 1187977)) (node (lf 102816082665643) (lf 12885991488) (lf 102816082665643) (lf 102816082665643)) (lf 9371806279240076607646) (lf 122610379350171)) (node (node (lf 84628054252200188107194376) (lf 17114603713) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12953460905) (lf 14227767313) (lf 12953460905) (lf 12953460905)) (lf 15503777987) (lf 140202699612367)) (node (node (lf 6375596055) (lf 3162407) (lf 6375596055) (lf 6375596055)) (node (lf 66524279119897) (lf 119858981978166) (lf 66524279119897) (lf 66524279119897)) (lf 100344827939109294114947140) (lf 131407143526567))) (node (node (node (lf 1237127) (lf 139104127639725) (lf 1237127) (lf 1237127)) (node (lf 88859811120685952419553286) (lf 3178857) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 139100906021037) (lf 122060287918278)) (node (node (lf 7748434236364146507923) (lf 136904835801273) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288703013) (lf 17046741118) (lf 3288703013) (lf 3288703013)) (lf 1450199766641705027) (lf 53332555816989)) (node (node (lf 32437539397651) (lf 3260675) (lf 32437539397651) (lf 32437539397651)) (node (lf 1387141674337476628) (lf 17046683665) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 114912455614661) (lf 123710025113761)) (node (node (lf 53328528793625) (lf 3473717) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115288703145) (lf 136351925076026) (lf 106115288703145) (lf 106115288703145)) (lf 6375989319) (lf 66527500738601))) (node (node (node (lf 9887797121271134814212) (lf 16040943847) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 3473785) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 15101272277)) (node (node (lf 117108525670547) (lf 208915598770236) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 13422878792) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734412161093) (lf 121510733455565)) (node (node (lf 837756402579759250) (lf 3326221) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 139648178307096) (lf 1499191) (lf 1499191)) (lf 8560262142083443753096) (lf 8634112179769926238370)) (node (node (lf 8265006124671624773776) (lf 3408193) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 33539064422427) (lf 125357748158536) (lf 33539064422427) (lf 33539064422427)) (lf 53331750395977) (lf 15638241449))) (node (node (node (lf 9961593105864873607174) (lf 1958125) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222821) (lf 3506559) (lf 101716705222821) (lf 101716705222821)) (lf 106115691372703) (lf 136904298930377)) (node (node (lf 100615582834835) (lf 17114718431) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452263) (lf 17046683655) (lf 16040452263) (lf 16040452263)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 10537361557) (lf 3424537) (lf 10537361557) (lf 10537361557)) (node (lf 1515577) (lf 102266661453876) (lf 1515577) (lf 1515577)) (lf 129207314800843) (lf 130307497435301)) (node (node (lf 8338730055520019054755) (lf 3490125) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138001528610971) (lf 126458467762266) (lf 138001528610971) (lf 138001528610971)) (lf 14698569923) (lf 1630362445917274154)))) (node (node (node (node (lf 73733) (lf 68726792429645) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3375457) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311925) (lf 136355146301546) (lf 68723839311925) (lf 68723839311925)) (lf 972894631594852500)) (node (node (lf 1204243) (lf 991335) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 15033475168) (lf 129205167038635) (lf 129205167038635)) (lf 11806208975238779568176) (lf 122610245066955)) (node (node (lf 101715631349909) (lf 2072801) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170915) (lf 15033171985) (lf 12148170915) (lf 12148170915)) (lf 57729796874311) (lf 9371954918371161129118)) (node (node (lf 10805829783) (lf 3424553) (lf 10805829783) (lf 10805829783)) (node (lf 66524279021593) (lf 128655075131446) (lf 66524279021593) (lf 66524279021593)) (lf 15906480331) (lf 1071984270166999206))) (node (node (node (lf 40134926082057) (lf 16980484301) (lf 40134926082057) (lf 40134926082057)) (node (lf 127004935774371) (lf 3441003) (lf 127004935774371) (lf 127004935774371)) (lf 139101174472885) (lf 122059885166742)) (node (node (lf 46730922074131) (lf 16980599003) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 10201653272) (lf 7315234853) (lf 7315234853)) (lf 15235326147) (lf 53332555767885)) (node (node (lf 10404224882845128286226) (lf 3482023) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103915996995749) (lf 100065759117336) (lf 103915996995749) (lf 103915996995749)) (lf 114912455614601) (lf 15101272273)) (node (node (lf 53330676293661) (lf 3424567) (lf 53330676293661) (lf 53330676293661)) (node (lf 136901614280873) (lf 116561118134336) (lf 136901614280873) (lf 136901614280873)) (lf 14966989007) (lf 15638257893))) (node (node (node (lf 1286277) (lf 17114718439) (lf 1286277) (lf 1286277)) (node (lf 57727649128457) (lf 3219847) (lf 57727649128457) (lf 57727649128457)) (lf 69823350956087) (lf 15101272265)) (node (node (lf 117110136316053) (lf 1711436585126035516) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 14630838362) (lf 4228259887) (lf 4228259887)) (lf 97926090784102505085681668) (lf 139103053766813)) (node (node (lf 981886983952621714) (lf 3260687) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105015777091751) (lf 105564391079976) (lf 105015777091751) (lf 105015777091751)) (lf 58829979623499) (lf 59930162274341)) (node (node (lf 2617548835) (lf 3522881) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455803985946) (lf 138551887888456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 15101206735) (lf 16712016073))) (node (node (node (lf 1302663) (lf 1958097) (lf 1302663) (lf 1302663)) (node (lf 8560081976655523119240) (lf 1187845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 105015911309487) (lf 1794139)) (node (node (lf 12282175639) (lf 140204578693311) (lf 12282175639) (lf 12282175639)) (node (lf 35737416622125) (lf 11274616849) (lf 35737416622125) (lf 35737416622125)) (lf 1630279) (lf 69825498701903)) (node (node (lf 12684894365) (lf 3162395) (lf 12684894365) (lf 12684894365)) (node (lf 66524279136309) (lf 119858847760436) (lf 66524279136309) (lf 66524279136309)) (lf 1053962173398221003) (lf 1062975421309026468)) (node (node (lf 29140078338083) (lf 3342673) (lf 29140078338083) (lf 29140078338083)) (node (lf 9224227824150620029082) (lf 139652607492186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 51132995510293) (lf 130307900334251))))) (node (node (node (node (node (lf 1204357) (lf 9224444023324234498218) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3490133) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026805) (lf 138553498501216) (lf 35738222026805) (lf 35738222026805)) (lf 12544200349672429617172)) (node (node (lf 1695919) (lf 1908945) (lf 1695919) (lf 1695919)) (node (lf 32438747504683) (lf 12080021509) (lf 32438747504683) (lf 32438747504683)) (lf 140200551833775) (lf 1558297154291458074)) (node (node (lf 6715326495144419672198) (lf 17114833121) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 12215001142) (lf 106114751783085) (lf 106114751783085)) (lf 13490512067) (lf 123710025195679)) (node (node (lf 8117414157133615939732) (lf 3178785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136297) (lf 136351522422836) (lf 66524279136297) (lf 66524279136297)) (lf 7315497035) (lf 7449927719))) (node (node (node (lf 1220741) (lf 16980484331) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3539297) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 139654889193596) (lf 106115557187765) (lf 106115557187765)) (lf 14967054535)) (node (node (lf 10403094675) (lf 2039929) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 15704342533) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115691421881) (lf 9224371956933029675162)) (node (node (lf 7969822190145161576596) (lf 1144052860462039232) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12550824099) (lf 15436226662) (lf 12550824099) (lf 12550824099)) (lf 57729259970569) (lf 12986944728738600452128)) (node (node (lf 14966579355) (lf 3457325) (lf 14966579355) (lf 14966579355)) (node (lf 136901614297269) (lf 109963645616186) (lf 136901614297269) (lf 136901614297269)) (lf 15906480325) (lf 66527500755045))) (node (node (node (lf 6198790635083801870468) (lf 1957999) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338427555) (lf 3285391) (lf 127005338427555) (lf 127005338427555)) (lf 9298023808194401697948) (lf 66526426865737)) (node (node (lf 46732801187861) (lf 16846250203) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992683) (lf 12214255623) (lf 12684992683) (lf 12684992683)) (lf 8338874188302428700867) (lf 68725718556749)) (node (node (lf 102814874558611) (lf 3211529) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 119856968712216) (lf 103915996881045) (lf 103915996881045)) (lf 114912455598217) (lf 15369789635)) (node (node (lf 123705863954589) (lf 3506491) (lf 123705863954589) (lf 123705863954589)) (node (lf 136901614182553) (lf 128655746220096) (lf 136901614182553) (lf 136901614182553)) (lf 14966972615) (lf 15638257865))) (node (node (node (lf 1679533) (lf 140203773485287) (lf 1679533) (lf 1679533)) (node (lf 89464347826477860678565896) (lf 3473789) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 69823216705567) (lf 16711884953)) (node (node (lf 7822230220957683957892) (lf 2089087) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702695) (lf 15436144742) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 139103053717661)) (node (node (lf 4093911069) (lf 3162391) (lf 4093911069) (lf 4093911069)) (node (lf 100617327796375) (lf 125355600674856) (lf 100617327796375) (lf 100617327796375)) (lf 120410416455883) (lf 13134568226422339960868)) (node (node (lf 12013838499) (lf 3227973) (lf 12013838499) (lf 12013838499)) (node (lf 105016045559963) (lf 126458065109076) (lf 105016045559963) (lf 105016045559963)) (lf 1745107) (lf 1925227)))) (node (node (node (node (lf 1335431) (lf 9224444022773874507946) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3440987) (lf 95119098552483) (lf 95119098552483)) (node (lf 33539064504365) (lf 136354743648356) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829)) (node (node (lf 270353) (lf 2056403) (lf 270353) (lf 270353)) (node (lf 10994520702001000833058) (lf 12482723845) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548574) (lf 122610379350227)) (node (node (lf 84628054252200188107210772) (lf 17114800321) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12953460911) (lf 12886089792) (lf 12953460911) (lf 12953460911)) (lf 15503794375) (lf 14967070927)) (node (node (lf 2080595991) (lf 3424547) (lf 2080595991) (lf 2080595991)) (node (lf 66524816023605) (lf 105565330604086) (lf 66524816023605) (lf 66524816023605)) (lf 6241755205) (lf 131407277777063))) (node (node (node (lf 188423) (lf 130307900350669) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 3457381) (lf 56627600613411) (lf 56627600613411)) (lf 103916399665325) (lf 14967005335)) (node (node (lf 12013723795) (lf 16712016089) (lf 12013723795) (lf 12013723795)) (node (lf 3288703019) (lf 16912449541) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 1810525)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 16644186232) (lf 31339638464533) (lf 31339638464533)) (lf 99135754527523827993837576) (lf 15101321437)) (node (node (lf 8191210140627843104918) (lf 3375413) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107875993) (lf 125356808634426) (lf 101717107875993) (lf 101717107875993)) (lf 5436465227) (lf 66527500754985))) (node (node (node (lf 368657) (lf 69826438324303) (lf 368657) (lf 368657)) (node (lf 8486285992611741450374) (lf 3408249) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1564735) (lf 53332287234073)) (node (node (lf 99516071190675) (lf 2072701) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 12885426183) (lf 12684992677) (lf 12684992677)) (lf 46734412128323) (lf 123709890978005)) (node (node (lf 120407194820755) (lf 3244301) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 128653061865496) (lf 828761849185206420) (lf 828761849185206420)) (lf 8560226109437932765320) (lf 15504007331)) (node (node (lf 123708011454617) (lf 3309887) (lf 123708011454617) (lf 123708011454617)) (node (lf 9150449853405433495704) (lf 116561655005256) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1712209) (lf 128108608430249))) (node (node (node (lf 647185) (lf 140203773452495) (lf 647185) (lf 647185)) (node (lf 128104447402149) (lf 3383707) (lf 128104447402149) (lf 128104447402149)) (lf 106115691405471) (lf 136903762026697)) (node (node (lf 10256632912558071889926) (lf 17114816751) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12819226795) (lf 16644104312) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 9298167940976811278492)) (node (node (lf 6241624093) (lf 3326231) (lf 6241624093) (lf 6241624093)) (node (lf 828762948696850582) (lf 138549740404776) (lf 828762948696850582) (lf 828762948696850582)) (lf 129207314784459) (lf 125909316706469)) (node (node (lf 15235080355) (lf 3490121) (lf 15235080355) (lf 15235080355)) (node (lf 105015911276699) (lf 139652204838996) (lf 105015911276699) (lf 105015911276699)) (lf 1794259) (lf 61030076604459)))) (node (node (node (node (lf 1597603) (lf 59930565189677) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3342685) (lf 125905692565667) (lf 125905692565667)) (node (lf 68723570860061) (lf 136354877866086) (lf 68723570860061) (lf 68723570860061)) (lf 990910679573217476)) (node (node (lf 1319057) (lf 1728691) (lf 1319057) (lf 1319057)) (node (lf 129204361732267) (lf 13422862408) (lf 129204361732267) (lf 129204361732267)) (lf 1581121) (lf 121510733439179)) (node (node (lf 88520954929301) (lf 2072825) (lf 88520954929301) (lf 88520954929301)) (node (lf 7084346957107568115856) (lf 14228267092) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15503843527) (lf 140202699612319)) (node (node (lf 6375858207) (lf 3227943) (lf 6375858207) (lf 6375858207)) (node (lf 35737953443865) (lf 123157516910646) (lf 35737953443865) (lf 35737953443865)) (lf 14027432139) (lf 127008828350631))) (node (node (node (lf 1368199) (lf 16980484325) (lf 1368199) (lf 1368199)) (node (lf 88859811120685952352403462) (lf 3228009) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 139100906021021) (lf 122060287918230)) (node (node (lf 1220629) (lf 136904768684216) (lf 1220629) (lf 1220629)) (node (lf 4094042157) (lf 1187847) (lf 4094042157) (lf 4094042157)) (lf 13356277955) (lf 51133398294605)) (node (node (lf 50031738724379) (lf 3350935) (lf 50031738724379) (lf 50031738724379)) (node (lf 1387139475112755220) (lf 17046839422) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 119310502125765) (lf 15101305049)) (node (node (lf 53330676293663) (lf 3506485) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115288703129) (lf 138550948364346) (lf 106115288703129) (lf 106115288703129)) (lf 7449731143) (lf 57731139051561))) (node (node (node (lf 1286289) (lf 17114718443) (lf 1286289) (lf 1286289)) (node (lf 57727649128487) (lf 3506553) (lf 57727649128487) (lf 57727649128487)) (lf 69823350956091) (lf 14564368585)) (node (node (lf 117110136283283) (lf 208915598639164) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 14227767303) (lf 1433647) (lf 1433647)) (lf 55530505183301) (lf 139103053766869)) (node (node (lf 981871590655615122) (lf 3162383) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11437260579666835849238) (lf 98967321215016) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 1663051) (lf 1876069)) (node (node (lf 8265006124671624741008) (lf 3440961) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 34638576050203) (lf 126457259802696) (lf 34638576050203) (lf 34638576050203)) (lf 12396576851988690042896) (lf 136904835899593))) (node (node (node (lf 1302673) (lf 16040960209) (lf 1302673) (lf 1302673)) (node (lf 128105521160329) (lf 3539327) (lf 128105521160329) (lf 128105521160329)) (lf 140200686117047) (lf 123709622395033)) (node (node (lf 10268893331) (lf 17114718399) (lf 10268893331) (lf 10268893331)) (node (lf 16040583343) (lf 17046757502) (lf 16040583343) (lf 16040583343)) (lf 8412670170696942895236) (lf 53332690034767)) (node (node (lf 12684861595) (lf 3473689) (lf 12684861595) (lf 12684861595)) (node (lf 35737953558581) (lf 105565196386356) (lf 35737953558581) (lf 35737953558581)) (lf 129207314768067) (lf 1062977070778040516)) (node (node (lf 1351717) (lf 3178833) (lf 1351717) (lf 1351717)) (node (lf 102816351084699) (lf 128657491050586) (lf 102816351084699) (lf 102816351084699)) (lf 14698569875) (lf 1630363545428901930)))) (node (node (node (node (lf 172037) (lf 68726792429613) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3408225) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723839311917) (lf 138554169589866) (lf 68723839311917) (lf 68723839311917)) (lf 990909030104334484)) (node (node (lf 1543675923) (lf 991287) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 15301640197) (lf 102816082649251) (lf 102816082649251)) (lf 11806208975238779568160) (lf 122610245001371)) (node (node (lf 119307280490633) (lf 2072769) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170899) (lf 15033573472) (lf 12148170899) (lf 12148170899)) (lf 57730333745223) (lf 1843297)) (node (node (lf 12819112095) (lf 3457321) (lf 12819112095) (lf 12819112095)) (node (lf 94300641436780481776779288) (lf 136351656640566) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (lf 14027432133) (lf 1044962122311188646))) (node (node (node (lf 79790579942186610048679940) (lf 16980484269) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 100617059377319) (lf 3457387) (lf 100617059377319) (lf 100617059377319)) (lf 139100905971885) (lf 1777753)) (node (node (lf 46732801122323) (lf 16980598971) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315365933) (lf 11274616839) (lf 7315365933) (lf 7315365933)) (lf 13624729795) (lf 68725987057749)) (node (node (lf 10404368998033204142098) (lf 3514795) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 99517816152213) (lf 102264782405656) (lf 99517816152213) (lf 99517816152213)) (lf 128107668906183) (lf 15101272225)) (node (node (lf 53330676293657) (lf 3277113) (lf 53330676293657) (lf 53330676293657)) (node (lf 136901614280857) (lf 119859653066816) (lf 136901614280857) (lf 136901614280857)) (lf 16040730831) (lf 136904835916005))) (node (node (node (lf 1417349) (lf 16040911055) (lf 1417349) (lf 1417349)) (node (lf 89462576903014139050622984) (lf 3375485) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 69823350956079) (lf 16711950553)) (node (node (lf 117110136348821) (lf 16980599021) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 15033171975) (lf 4228243499) (lf 4228243499)) (lf 112713432342723) (lf 123709890928845)) (node (node (lf 1286173) (lf 3293455) (lf 1286173) (lf 1286173)) (node (lf 105015777091735) (lf 109962437656616) (lf 105015777091735) (lf 105015777091735)) (lf 50033081278531) (lf 1603340847951945796)) (node (node (lf 2885984291) (lf 3547567) (lf 2885984291) (lf 2885984291)) (node (lf 1414163272302936090) (lf 139651399532616) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14027432137) (lf 16712016041))) (node (node (node (lf 1433735) (lf 1958065) (lf 1433735) (lf 1433735)) (node (lf 8560118005452542083208) (lf 1089553) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309471) (lf 52233044189211)) (node (node (lf 100615985488019) (lf 140203773386943) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737416622121) (lf 11275477032) (lf 35737416622121) (lf 35737416622121)) (lf 43435608825923) (lf 69825498701855)) (node (node (lf 14832378013) (lf 3244315) (lf 14832378013) (lf 14832378013)) (node (lf 35737953558569) (lf 123157382692916) (lf 35737953558569) (lf 35737953558569)) (lf 1053962173398212802) (lf 1062977070777794724)) (node (node (lf 55528357404707) (lf 3375445) (lf 55528357404707) (lf 55528357404707)) (node (lf 9224227824150619963546) (lf 125359358771296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1531274456747122756) (lf 138004616011947))))) (node (node (node (node (node (lf 1335429) (lf 8781713157805590528170) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3539285) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026797) (lf 139653010145376) (lf 35738222026797) (lf 35738222026797)) (lf 119311307530437)) (node (node (lf 927837191354318982) (lf 1908913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 12080685108) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833759) (lf 12765570287955624935450)) (node (node (lf 1253401) (lf 17114833089) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 12482723857) (lf 11879702701) (lf 11879702701)) (lf 127007083520195) (lf 15101321423)) (node (node (lf 1302559) (lf 3211553) (lf 1302559) (lf 1302559)) (node (lf 66524279136281) (lf 138550545711156) (lf 66524279136281) (lf 66524279136281)) (lf 5436448837) (lf 128108608643271))) (node (node (node (lf 1351813) (lf 15906726093) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3375461) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115557187757) (lf 14967054487)) (node (node (lf 12013707411) (lf 8121032793) (lf 12013707411) (lf 12013707411)) (node (lf 1053937981860438178) (lf 15704563818) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575613) (lf 9224371956933029609626)) (node (node (lf 7969822186296669536392) (lf 3162371) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12550824083) (lf 15704342545) (lf 12550824083) (lf 12550824083)) (lf 57730333810761) (lf 12986944728738332016672)) (node (node (lf 12819095703) (lf 3178801) (lf 12819095703) (lf 12819095703)) (node (lf 106115288719529) (lf 116560715481146) (lf 106115288719529) (lf 106115288719529)) (lf 15906611405) (lf 57731273498697))) (node (node (node (lf 7379382255801213173892) (lf 69826438324327) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005875298467) (lf 3482023) (lf 127005875298467) (lf 127005875298467)) (lf 9298023808194401632412) (lf 48933972287513)) (node (node (lf 83418980732527781374738436) (lf 16846250171) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906218155) (lf 12214919222) (lf 15906218155) (lf 15906218155)) (lf 1613893) (lf 68725718556701)) (node (node (lf 120407060603027) (lf 3227913) (lf 120407060603027) (lf 120407060603027)) (node (lf 6936804533563976614036) (lf 123155503644696) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 128107668906181) (lf 15369789603)) (node (node (lf 106113677910169) (lf 3522875) (lf 106113677910169) (lf 106113677910169)) (node (lf 7084382990303170461848) (lf 136352327729216) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16040714439) (lf 15638257833))) (node (node (node (lf 918828892453732484) (lf 131407411994831) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824421) (lf 3506557) (lf 97318121824421) (lf 97318121824421)) (lf 96114251522628260181950494) (lf 123709622493385)) (node (node (lf 7822230220957885309060) (lf 8523735135) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819243183) (lf 15704342535) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 9298167940976811344076)) (node (node (lf 6241394717) (lf 3211543) (lf 6241394717) (lf 6241394717)) (node (lf 105015642742935) (lf 126455112319016) (lf 105015642742935) (lf 105015642742935)) (lf 129206509478091) (lf 128108474425541)) (node (node (lf 15235063971) (lf 3408201) (lf 15235063971) (lf 15235063971)) (node (lf 138001528627387) (lf 128657088397396) (lf 138001528627387) (lf 138001528627387)) (lf 14698586323) (lf 61030211084363)))) (node (node (node (node (lf 1597575) (lf 1941613) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3490139) (lf 99517145063587) (lf 99517145063587)) (node (lf 33539064504349) (lf 138553766936676) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781)) (node (node (lf 401425) (lf 2056371) (lf 401425) (lf 401425)) (node (lf 10994736874783114616866) (lf 12483338298) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588751483038) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 2089185) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 13422362641) (lf 106114751766697) (lf 106114751766697)) (lf 13893165251) (lf 17114587355)) (node (node (lf 6375596059) (lf 3227941) (lf 6375596059) (lf 6375596059)) (node (lf 31339638497305) (lf 109963377180726) (lf 31339638497305) (lf 31339638497305)) (lf 7315497029) (lf 128108608413863))) (node (node (node (lf 319495) (lf 130307900350637) (lf 319495) (lf 319495)) (node (lf 56628540153895) (lf 3506533) (lf 56628540153895) (lf 56628540153895)) (lf 103916399665309) (lf 14161600663)) (node (node (lf 12013756563) (lf 16712016057) (lf 12013756563) (lf 12013756563)) (node (lf 3020251173) (lf 16912523388) (lf 3020251173) (lf 3020251173)) (lf 5033730115) (lf 53332555817045)) (node (node (lf 32437673631771) (lf 3227907) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 16912449553) (lf 33538661720085) (lf 33538661720085)) (lf 99135754527527676485877768) (lf 15101321433)) (node (node (lf 1318945) (lf 3391797) (lf 1318945) (lf 1318945)) (node (lf 136901614297257) (lf 126456320278586) (lf 136901614297257) (lf 136901614297257)) (lf 5436465223) (lf 57731273269289))) (node (node (node (lf 630801) (lf 69826438324271) (lf 630801) (lf 630801)) (node (lf 8486322024707295297670) (lf 3424633) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 35738356244535) (lf 66526963769369)) (node (node (lf 117108257235091) (lf 68726792364093) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 12886007872) (lf 15906218149) (lf 15906218149)) (lf 55530505150531) (lf 123709890977997)) (node (node (lf 120409073901723) (lf 3260685) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 136349643374616) (lf 846776247694688404) (lf 846776247694688404)) (lf 8560262138234951729288) (lf 15772442819)) (node (node (lf 7084274890716363292816) (lf 3350935) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9150449853405299277976) (lf 119860189937736) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 53331750412365) (lf 16712016101))) (node (node (node (lf 385055) (lf 140203773452463) (lf 385055) (lf 385055)) (node (lf 101716168335497) (lf 3408255) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117051) (lf 119311307448473)) (node (node (lf 10256632915856606773254) (lf 17114816735) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16040452267) (lf 16912449543) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 9298154428528259072156)) (node (node (lf 85837127663781805736280084) (lf 3375385) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552431766) (lf 139649252048936) (lf 855785096552431766) (lf 855785096552431766)) (lf 120410416439491) (lf 130307766132933)) (node (node (lf 12013887651) (lf 3539273) (lf 12013887651) (lf 12013887651)) (node (lf 105015911211163) (lf 123159932829786) (lf 105015911211163) (lf 105015911211163)) (lf 1728707) (lf 1630363545496281162)))) (node (node (node (node (lf 873787397950718084) (lf 68726792478797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221977645) (lf 138553901154406) (lf 35738221977645) (lf 35738221977645)) (lf 8117540287063797563540)) (node (node (lf 1450129) (lf 137454121795762) (lf 1450129) (lf 1450129)) (node (lf 102815948431523) (lf 14228168788) (lf 102815948431523) (lf 102815948431523)) (lf 35738356260913) (lf 121510733373595)) (node (node (lf 101715094462601) (lf 16980582625) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282405043) (lf 14630469649) (lf 12282405043) (lf 12282405043)) (lf 8486430125394151096454) (lf 17114587343)) (node (node (lf 86441664369572614550798358) (lf 3309863) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524816023593) (lf 125356540198966) (lf 66524816023593) (lf 66524816023593)) (lf 13758980293) (lf 131407143297191))) (node (node (node (lf 1630343) (lf 15906676941) (lf 1630343) (lf 1630343)) (node (lf 96218610196643) (lf 3359083) (lf 96218610196643) (lf 96218610196643)) (lf 106115557138605) (lf 118761350283414)) (node (node (lf 15944596496403) (lf 17114833147) (lf 15944596496403) (lf 15944596496403)) (node (lf 7315267629) (lf 1187975) (lf 7315267629) (lf 7315267629)) (lf 13624713411) (lf 68725718605909)) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 1387141674136010772) (lf 92369177608216) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 128106595147973) (lf 15101305041)) (node (node (lf 35736342732825) (lf 3522869) (lf 35736342732825) (lf 35736342732825)) (node (lf 136902151184565) (lf 139650460008506) (lf 136902151184565) (lf 136902151184565)) (lf 14027448523) (lf 66527500509225))) (node (node (node (lf 1417361) (lf 16040943823) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 3539321) (lf 26940786647049) (lf 26940786647049)) (lf 35738356211759) (lf 16711885013)) (node (node (lf 99516339658901) (lf 1711436585126035516) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 14228185172) (lf 3288719403) (lf 3288719403)) (lf 55531042054213) (lf 121510733455517)) (node (node (lf 981886983952629915) (lf 3211535) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101717107957927) (lf 100066832859176) (lf 101717107957927) (lf 101717107957927)) (lf 50033081294923) (lf 59930430971973)) (node (node (lf 8265006124671490523280) (lf 3473729) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1414164371881812010) (lf 128656283091016) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 12396644407632502292496) (lf 136904835899561))) (node (node (node (lf 1433745) (lf 1958121) (lf 1433745) (lf 1433745)) (node (lf 6789194545579406164104) (lf 1089543) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117039) (lf 136903761928345)) (node (node (lf 100615985504407) (lf 17114587327) (lf 100615985504407) (lf 100615985504407)) (node (lf 8781505959783715651750) (lf 10200743953) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8412670172895966150788) (lf 69825498701915)) (node (node (lf 14832345243) (lf 3490073) (lf 14832345243) (lf 14832345243)) (node (lf 31339772813353) (lf 109963242962996) (lf 31339772813353) (lf 31339772813353)) (lf 981897982156300482) (lf 1062977070778040484)) (node (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (node (lf 7010609527555859234970) (lf 136354072559706) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1744981) (lf 131407546245323)))) (node (node (node (node (lf 303109) (lf 13429720636300764741676) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3440993) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723839311901) (lf 139653681234026) (lf 68723839311901) (lf 68723839311901)) (lf 990910679573102740)) (node (node (lf 1812111379) (lf 1040487) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 15301910628) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 138003676356763)) (node (node (lf 119309428007061) (lf 2040033) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550856883) (lf 15301640209) (lf 12550856883) (lf 12550856883)) (lf 48933703852101) (lf 53332555735073)) (node (node (lf 14966595743) (lf 3522857) (lf 14966595743) (lf 14966595743)) (node (lf 106115288719541) (lf 138550679928886) (lf 106115288719541) (lf 106115288719541)) (lf 14832771277) (lf 1071984270166769830))) (node (node (node (lf 79791760533807327459983364) (lf 139104127590605) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 3309933) (lf 127005338443943) (lf 127005338443943)) (lf 139100905971869) (lf 53332287332425)) (node (node (lf 29139004497941) (lf 17114816747) (lf 29139004497941) (lf 29139004497941)) (node (lf 90673421238059478307651620) (lf 11275395112) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15235342531) (lf 53332555767837)) (node (node (lf 87421711769747) (lf 3547567) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447589) (lf 105563317338136) (lf 103916265447589) (lf 103916265447589)) (lf 128106595147913) (lf 8302034753247350751392)) (node (node (lf 87045020344130017658339344) (lf 3359035) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288604825) (lf 123158187999296) (lf 106115288604825) (lf 106115288604825)) (lf 13893198023) (lf 128108608659657))) (node (node (node (lf 1679493) (lf 16040911023) (lf 1679493) (lf 1679493)) (node (lf 89464347826477860678582308) (lf 3391869) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 69823350956063) (lf 15101272217)) (node (node (lf 6641530511650192507012) (lf 16980599005) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 15033491552) (lf 7449468971) (lf 7449468971)) (lf 117111478853827) (lf 139103322218709)) (node (node (lf 1946378261) (lf 3326223) (lf 1946378261) (lf 1946378261)) (node (lf 101717107859607) (lf 116559507521576) (lf 101717107859607) (lf 101717107859607)) (lf 58829979639883) (lf 1603340847951945764)) (node (node (lf 1306066984232058915) (lf 3424579) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 1414164371814563866) (lf 119860995244116) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 15101206733) (lf 15638012073))) (node (node (node (lf 1695879) (lf 1941737) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123400) (lf 1187973) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 140200551866551) (lf 51133398212635)) (node (node (lf 10671546515) (lf 1148555359906676926) (lf 10671546515) (lf 10671546515)) (node (lf 35737416605737) (lf 12080021521) (lf 35737416605737) (lf 35737416605737)) (lf 56629748359235) (lf 69825364451407)) (node (node (lf 12684861589) (lf 3277083) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558553) (lf 125356405981236) (lf 35737953558553) (lf 35737953558553)) (lf 1679437) (lf 1892455)) (node (node (lf 55528894275619) (lf 3391829) (lf 55528894275619) (lf 55528894275619)) (node (lf 9224218816401005428890) (lf 126458870415456) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1531274456747122708) (lf 131407411962059))))))
set_option maxRecDepth 524288 in
private def p2458746 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37d655b8a7f016a37d41a684ad06360c7400b4e07902613643ae4e058f6618f47018b1d0cb62c4426b86009c070e6c0de88ab149e295449c893d13aa25dc25182570225380602a8a7f06920d4418e80e09bff378457e8a29165237dc3308b110f6a1d746fec811122a2cc26fdcb351bf3379c5924df5956a29ec04480bb018231726f4c6c311a137860fa8097012637845928de9165a1f2c13d82411bea2c126fbc6610cae2c4426b8b149beb1d546f38df391422cd252dc1b7017e0432495ca5b125537c604c80930f9a37be286854c9bdb06f42514deb8376255e4ab80729bd307d46f08b25012e024c3e38dc104f5379e04c809700b2015c42d89031bcb210c4444de385720acc2514de183ea37844588dda9bc3025c0498281115a376a6efc3bb0501377605f83329bb7226c5964dd9880a12726ebc38d080a0cc26eac7c704f5374e35785fc9ba31f343cc4dcf9292014a6c0c89b1b0137366d88b2c9b97081464c4dc990e222226e3c8d51b8b298c49c89b10665310e6218a4e9b871e6c6e0c2411b7f22745824dbd848236426ddc0c30bfd36e63d884d70eb936de5968899121e2cd26dac41b066536ce22683f898c724a46314db191322cd26d7c41b11a936b63dd8dab91362c926d4c0c30665369e2a68b109b4b135c3ae8cc10bf933ce46285ed19e5368e143828b0d0a1a0c09a81390ac2156c62e4da199661d7a6cfc0c3040a0e3c19a49f194b227c2222c4b70b2e13da221c44500c2110a6cec5e70d49366e05681049b330e9c6cbc24104fd16862d0859d0ee936562f685e50ddd364e42f82450f3536461d383689abb14546ae4d8f82861a8a6c6c5a309e1362e2f785131b121e6431d885f10ba040c0434d89802a144c3cc879d10be092a6c3c65d17f93616330865d17a1360e2d184f69b03216c5924d7f97ba1ed46084d7d8f46009c0148a950f5e1ed45518a9f1af71d043bc4d79871e00ec0894d778cae2fb26bac8b71176308c37b8bf698d31b6c6344d738a161e626b8c8910c35336632c8cd89adf1f143cd4d6d8f8e314a6b5c4e10ef135a62f085509acf0c3c1404d65846e09f26b1c23906d927ae52389ea9ac31c1c6afc5090c71357642e87989ab7203c3ba4d598f8e1e6a6abc22b0f413556123836c9aa335444554d5390b61e6a6a8ccb71499353e115836c9a9b199445a4d4b8fb622d2676c743112d3396010801d19d9257e1d98ce4926b01cc49a895e9a9324dc51487609a8f10441ec4d4591262012687c5ed1a1d350e4ff8a611439350625a85169a7f231444b4d3d874a22d269dc151080134e641b80669a6f295c130899f927e267a69ac8231111266e528899a9a670ebc698c7dd116934be69388d49a5b330c64c4d2b89da1dd262cc83b18b134a623a8cd49a4f31044d84d259882280267dc46919f5348e120879a9a030c7c23f8d009a431d8468689989a3f216c3a08d1d8a1a1e6268dc411195534661208cc69a2f26bc4b84d1585e2021a689c939143d34464e989af94c226ba687c7030c6934365308a289a172954684ca2312ed341e28686389a0b24e4527497b94b225ea681ca4f14a22752680c8c307f533fe446863488570c7c21583fa99fb10c41fd4cfb863e0daa67cc4ef00cd33de18b83a506d533d620588d4933b24ec4ce4cf38e1a15cc3554cf189c61852677c84100cd33b635e860499d7078c1534ce9874e0dba673c5130c75339618984aa99c72934670ca6114bd337e32b88b499bb195c66dc7bd116933662f2863699af1f7465a4cd5862e0e7c1b54cd3874e11d41b74cd18bca194c3848634999f1c4431d4ccd8ca618d2664c5e71991332e2ba86aa99931b3435249b7927e26da663c31707420db2662c93d1409330e3008cc1945a291c5014cbf866a32f65028cbb944626d265cc9e7196f29844ff4cb5877622d2659cc71136529ae5368a6a99630c4c13c4caf91260d22656c70f0c7532ae35888d4937f0c8c1908016932b29244ca4941928226fa654c85b0f3d329e00f801d066932962868c9e994713b42a949ed927a27b2650c50d0f39327e2f286550c6d327618b83a506d9326e20883309933135c3b04c9781aa186264ac5e50cae18d2649c7790eee169441c806699231de43bb85a509e1320e2e38c82991f21bc2e38086991b0a8c4064c8b90a62032644c8110fdd321e4088c510fde321652e8a3794da28da641c2f5010d32063a6801698ff1d1c44b4c7d968e030c5be4c499892000a63dc33103ea1dea63cc4830e3223fa63bc0b5066931d60c183fa98e705443524c71927628b2637c63d0c6531b63a4889698d724dc4ff85fe98b7000c1038c5a98d31b640334c67864a0c9c00b4c6590aa20124abc9571297014c496c92d1295318e493800298c31d3c2ba880a98bf1d3c3a8801698bb000c62dc053124e29644a449b994da26e2419c83312a9316641e8066906729644fa4831906620c40334c578ae61c4c3504c55863210941fd4c53912630da628c41b11a5313e2868632989b135c5e84c4b8ade1312624c0731256296c4ab4c4792ae01ca622c12d016a02ca621c8d1188324e45314c3f897612dc4014c3d84761e7261dc0fb0c6d30e62868c3784821e7261ac79506e130ce06d861a98630e345c64c2f971a30b61cb8b56985730a45c6838d16e130a61bd838116e9309e0a9800500cd) (q (ReplayFast.packedGroup 6 0x227c5968b05164a195c7218b111cba2be43968b31163a19343e188b512420e945868b011ccb06f4731c41b1cc31c8c46a8e5f99c2287272ec095012603ec72dc3b1025139666fd807900ea1b5436f871a9caf0c7c1fc4e55816a3922729c0d5069d394604a809306e60e041cc8b0515f203ec32c81289c9f03ec66c4e4d80aa0164384870f12061bb2725c3c901b60f32724c4c70c3538a6102875e9bf7016402a8dfb0e121c3c3744dfb9bf638a2723cb09160a0c7c1fd4e45901e1d72721c0990126390628687c90cc2154271fc661116938f63218e3b837a1c8a71cc0c3066938de44f8b24937729444dd4e358f9e2c82719c205066232cc64c4e3181f60ea40944e2f8e92200a716c0fb025138ae02a8a7f01f604040704e2980b2015437887030ddd389e41a87769c4b015c53f81e50441388e08f81190165344e00880130ea5320655b8a7f0e963202527cd13149d388610283389c3f08143b04e15877a04aa709c0b50186383e1a58b009c0b135c2fe4df9812e024c1d78d969bef17d40a94a298daa1a82334c3af06d906460758b29016a064457c86691662245459680eb03222be432c8b15016a18f43318b110f62135c69649398806238a334c8110cd2196458a46698c7a19a45968939163a19d47028b10927318f435e88d114c624de49c8a010bfd19a631e86690cee2c7458886bd09ae38520c8c0b501d618f40c88e0f1c162cc449b8b2d01d619a458e863d0cae37dc58a87630d7a384a49bcdb10eaa24dc3d187a51bf124de04b80950ebe28a449b8a4d115622741b98399160a2c3423a84aa9c3b222c70dc2470f413866123879c9b4f026404987a30f6a369a70bc7b1162138563b18e1399821812708c9151659383e59488111c1b2cc4705c9031bf72cd46f8c9151bc322645964a2d8af21aaa0c8cb291bf62cb40c8881112772cc421dc89912062cd20c8cdfb165a100c08380b501d618f402a8a7f03222c0407383930c220ce44d9893b145a1d7c3d987a50f622bf45928df11621064620183450682382c3af8a29145624dc49c8a4d14c6064421d8de11619382e04b80930f461ecc1408afc9c0b36e426b8cc29bf702d4075863d0cae37dc58a8dfb1bfa2ca2700c753112d276e53a849d127f24fc4ed46698c7a19cc3348b11162a135c6fdccc30ec537d669288d8929306f401d8395022503ae4a48b2d03ea2ca404b80931c0a03ac5868df51602081457e83c1115a0a026fac3b70cba199432b8df7163a380458a840308762cc440886bd0eba2364620cc41145503ae7028949165a03ac49b89e712e207d431e865d0cc2199432b8df7163a2c4457c8b15037a37ec3ee88b315fa081410181f900760e5458085311bea044a6fdc949165a1d543328af90cba2c740de8657162a19845888df71c0a03ac49b89e712e207d431e8dfb160a381c57e8205040607e401d8395160214c408983a51beb174c6fa4e07812e024c1d782809bf7228c4508dfa9c0b252459681f50eaa025c04987a30cc22c443da87a715fa2c941408de7075e380e59a8dff91422c124a4c63d01d624dc5268949161a07d46f0c7551132226c59a8b2512ee22ac3d18de692ef2274582889b164a0dcc1cb8afd012e024c1208276929307d44a48afd040a1ecc5808899113a2cd45828d2901f62be41cd88aa9293025c049889b113a2c945828241074e09da129c253093524f626a875c83232ca44988b3081d7378457e8dff165a081458080eb0322249e1d18dbe832303ac6ff8b2d1bc22bf41028a5f145207d45948191162a249c59888111b722c4432d8b1d12531af4468492783ea28a46f08afd040a080c0fc8dff01d6064458a8b2d0f662c044ff8b290c7a015453f893d016a0d04070809b124e246c58e49279c0e2ad453d808912ee13440018927125225240298de98d7e17fa4bbc75d0bfa203c35686af11c622ec58c493d92362c745948a291bfe2cb46f08afd0f6607d4102820301d6064458a8e0715f20dcc580863d156a29ec0448de9149e295449c893d13aa25dc70284030876380c2188b0d079a02ec0608b09037a0d4c029849d094625242298257125204444b280ee9c0b0d3c18b891d0799064657c8afd165a1ecc31e85f70caa194c5888b1d1bd2293c52a8939127a275450f8977032236fa4b0c75d0d5a131c30e49319022234a0c8c03b06e62c0455a8a7b01120d4c1cf8317161a06f40898111016a02741a78403093a128c0c882fd01de25944b48929126225844ac80c900e605ac2e887289bd30dcc45540eb9bc22bf46ff8b2d0f66081458081f90406297c51481f5165218f455a8a7b0112381459888110eba131c7058af90736383432a86530bca2c4458e803b09aa132c6f488ab11a2234c0298a550d5a100c4a4893d0c3a0d244948977016a0c5c493810f160a03ac0014e0d9c162c547008db908062c4446c865b0d7a2c72705c6630cb22c446dc8b149c0b37fc59689ff0c7a381457c86630cb22c4458a84d71c1602d43004e0b812a024c09080fb1b7d38166f08afd1bfe2cb43d98205160228a44ff81f50c7a2ca41cd8e050ca62c747058403087610c47018b0d161202d40de834d11560c5c5278b051272113c4ea849c9c170d24704c3171b7d380e201843b1c062c32702c1070f66081458081f9040607d458a8e01080610ec5868e071c0a) (ReplayFast.packedGroup 6 0x92a278c02909e1039e01280e68453009c11441d3812a074a127c035049d093601a824c98c3231463044f7805213da279c02909e513e601484f8844f009c1134223804e088a112c02704490886013822083a302540e84ea98b2e3aa2762cec71d89111601484449e431f5c45a4f1f837a0e2c24e4f1d83061bc478dc06508953c6602181289e2f15cc3504f158ae6202a789c5150f413c462b9874910ce200a51eca4714793c3e286865b0a913c36021812a936329444d84a3994c228e2785c1a507f53c26413882900cd25564aa80729e0f0b1c1534f058d86108c46a4f03817e108c199495180a6285c4a84f018d622f7a77fc2f9050124ae49580029dfb1ab4350492d80a624b44d44d459a8a0fe24f2ca4913c93bee15083f89df302d41994ef783d607a41fc4ef58d62234274dc011064e02ac74d83f7118e0a9a779c2c307f120ce2ea883300e53bc615183f89d370c9c74d4eef8a0a18ca776c70f11fd3bae2f6889683a306640b881d09dd3143c3194ee78ae21312772c5d90a993b8e27587749dc322fc4024d39907234e276fc8c510093b7612083689db7091c1b8448d834e06ac64a448b891a02042454ed994c6287c36188d502ca1c8a70cc74d1c313b5e087810d037a2d8c01d8bd09dab11f46414ed387f60fdc46382ef054d3b4637286e300cd3b3e031806508813b360d5848e9d970d341a4817f01c13b2623980f706d53b1e46088c9176d3b165fd88c317512ec65d8840b178932466488ec380521de2760c2110eed3afe4518a8a93ff29844ff85fc997317f465c852c9a2b00d468a4eb7840a18fc75b4ebd804a00a430d4ebb8c7e381275cc2051d6f135c6604eb58f9e1df2759c2cb08813ac62f286570c313abe1028eab1c513ab60d3863a89831a9435384c10af1255652c89549d5732cc1984ea9896e15e2753cbf70cda2f3a745c02500521872521ca59148533062fe8cc10ec1387e23f83709be720444684d3590a61e62651c099012e214c69a4c678cda328a52fcd250bf928065288a0094570c7c44b497394a228aa21dc43b1d163842438ca5112e510ee21d8e8b165a015402c86570cba1bc221dca5f160a3a2c596843b0bda37ec03b807500aa01e402c86351d523aac43880ad18ce054c19486ab002a15e46ff8b3511462c94432890d1b03122447f4c6788762c146fd85ed0c6629fc55b8c670a26317e4518b2490e310ec7458b2d14be2c146fd85ed0c6a387c7548eab0c66026404b807700ea015c02a8a7f156e01e402c8df301ea225c7538c8118be12fc0a985171946210c6c088710fb62222755c8a111822cd2753cea7112d37ce58285ed0c6a025c049807700ea015c53f8ab700f2016408280a30c3637cc2f686350026004431988c1112e385c3a1874909e6089c127853704f624341e388b49d5310ec70f8e8b165a37ec2f6863514be01dc03a8ab700f2016473781051b3602ac6ff8b351182225c70b86ab0ffe23fc4868d810911394640086aa9c3f3a2c596805500b2247c3784a5f9d162cb448f8b311d162cb421d85ed1bf6015453f80590d5a1bc432b8c950c6639740808921161a297c59a88c11d52037c30d84b5137e394444b84f3190214dc70f88b49d5310ec46085ed1bf618cc03a805514fe2adc03c8059062e360444b81531d4f317c25f8a2c9cf71f3c45a4a5f9662239432b8e5d15f22c7458681bd0bda01dc03a805514fe2adc03c8a5f1c3e22d43ee87db0a2e350400a84bf0c36093406f8317112e0da4464848e9c3f2c9402a8a7f156e01e41d283af1602037c57e8daf0c36298c2638d4114a2328c5158b210f52387a52fc8e5161a17b403b807514fe2adc2898c81137e005c44b824711922c242478cf5081611541b48a5f06e6298473d49e994a227a2745c7ab1b6139f632a8e7c8f57240c48787aa9ca329fc55b8017137e31fa70bc013015628b23d5cdfb087623045988b1d00aa016437887ab1ca229345308a5f0d5a24445868cf51b022c223d5c099012e1e8c3d58b2510b6222474587490f32208c2868e1716413a2e6f387411d4d1eae3d287ab16422c4432a8e8a9d4f3a9c6f34e51913a226c5828b2510b623fc23a8b0d1ca222ac31e864b1cfa2c42753c43b118217b444b8dfb00ee01d442d87bb11fe1e6c4888d8106c21222752c80108013a8e0578152937f29fc55b89be9d431d0474e4e9f8026144c082863a9d3b0c5c44b4e9b81560fea21dce9d165a10ec74d4e9d922a3a6e02a80590dda36de48f8db69d33026404b880f102222244298b289d2f34144554e9584761e6a749cce311553a2e3d187ab1d153a463a188c7112d3a3e3de879a9d1b19444554ca38faa328a745cca31621391e226845b08aa391a651c0990126328a744ce3716693a1e2f2863299771d0410e87c10ef128165028cbb06653a16202833292b325640394e838f761dd2740c7b7115539fe44d8b25190204046df4a4f837a1c8c52788aa9443288c5104e7d8bca313a6c0cd8108fe2c144848e709cf7274c24e4e79802605445164e7790aa23fa73ac31f1b7d321664287f09ce72c14738c89d165936064618dfb11fe24246c08b2c9cdf025404983bd0ce23932736c34f03ea1d7a735c40311a939a620888d49ccf23541028a69136e0cc272cc31907f5393606d812a9bf7393472c8b351bf61bcc35688991142))) (q (ReplayFast.packedGroup 6 0x2d427eec00f001600d27ebc74110463f5a7edc03b0a613f663a08fd78f761dda7eac205181928560298a150d953f4e2e08ea89fa3131c3004fcf8d7e1aec4a54fcd997a18127e5c4d7140217f27e4c0c3197e3f027e3c6bb1f593f163da8c989f8703ec0924fc18c8636ea7dfc9591f7b25a40774fbb81f632927dccb2315c6255a72acd0d135e1d8472a83349f6f179432c8fb581f618d27d9c0b51d093ec632c86149f5f07d46eb4fad8ba61c827d5c25909353ea63bc8775059e08822d0c5a10bc53e9e07d836a881b10347d2c20106613e8e132826303b608d27d0c9c3141a368c1eb4f9f8d5e17fa7cec7cf0eed3e6e3a087bd0f313e662f484e709893e5e3dd87989f2b1d043ba4f938b72178a7c8c46508c6255a7c7c89306d5000e063800312c53e364968302857f080c20382ff050e0afa7c5c13918b93e26048808d0e4d2c6658c800f001600344e74f87931628dc6d187f0857f205415f4f85864209324c4c1bf126626227c1c4d90bf93e067c08397071a2d527c0cb5b07222dd27bfc40515a535d66ba8c02852b0a544044f7d8c3612d431b4f7b98061ac45fb4f798e2e1c640074f778b7617142a84f759ea212fc31b45418a82151c4444f73942e22745224f7181ba10e41a54f6f973620445cb4f6d834a05527b5c39b007609927b4cc070d622fea7b3cc110f662dba7b2cd3900ce3d8e277877a9ec30bbc17981f29ebf09143d04f5d85463c244024f5b9e12200a7acc0850b823d5e4068abf05493d563e287989ea717142e084c49ea300dc01986369e9f06f43924f4d9142227c5cc446188aa11845c64f479e8e3d2e60f881118213d260d281529e8f1d74608419183222c827a2c8110eb93d0e20589309e8322845c54ec3804e3b0a79fcc1911462e8279ec027004a0d3279dc7511e730c6c44b4f3790ee21fc4014f358bd21d3c44b4f339e663cd43258651168d3cd65e8864f16813cce6018b4f0c9a2f62798c4e90a953cbe26f854a9e5b1d2c3cc4f2b8636225c0f383489e530d2c1a8831b0445012604980489d5f3abc5ab837f166d3abe1ca837d16753a7e73c86ed0c2939e630d81810c2937ee18e85eb112d2b966fd86d315c9362e080836a9b13273c3588a2295bf004418e8ade86530ca4019803506dd33f6031815295eb00dc01a87a095e32e7450b81e906d12ade0f18ab695db2ce41d88b7095d3081464d4ae58d1e1b5c55f806695bf035456dc34d06960b341114ad78cda1f2445a4ad387122b3e1028330959715d42624ac78cda2b0e3ea88b4957f200c163880c957706f41ca84a2956f0b0c1104aaf987e1d0c277857710052a66101875e94f31ea47574a6d8e96362a530c74b1b1129662f78e9e94a3232473c4017952e005a523ca93148d29165458a44946b2abc51a4a239536288a50bcaab142d283e5598a0e94172a9c5054a09952a28224f9ca8713e5278e54089e293c32a8c4f049df9506277a4eeca8f13b9273e54c89ce949322f467e442b88d210aa043ca7f010d271e53f89c68063008c018404980460122022c0230089011e0118046807f022c01f403d811600f2020c08b008100fe015803e807b00ac01e404180560102043ca79010d003e0078086801b0034043400b8016021a00bcad7002d291e5678016948b2b1c00b4a3595e2005a511cadf002d285e5768016941f2bd400b4a0b95d2005a504cad3002d27ce561801693c72aec00b49e195ca005a4efcabf002d27765658016939f2b6c00b49c7956e005a03ec07d002d01ee03d8016806f00dc00b4035806a005a018c031002d01fe03f8016806700cc00b4053939e014a4b6c9cf12d901ce50b8072929f29144a74933948a24ca001ca45000524be524892e9383292451a498f9492263a4b4ca4912d1251e5248946934329644d0499394b2264a4b2ca5912c92576528895c83bf29440ef49a594c2282a4c6ca611381254e5368952931729b4504419793ba065a0b7c9dd02dd260e4ee89c692f327744bc45939446164a4adca2312b526065118a0e8967291c25942bf948e0afa2c9c9f30b2512ce4f084b292bb277c259495b93c612ca15fc9a5057d077e4c681de92a7262c0ef41979306065a0b7c98102dd01ce4ae8072929f256c039405392a6014a4a6c94d00a524ce4a78052800724cc001492f925e000a646c751118e3232719c7b51c6536963d38da49b17003c6c54d89801e362270bc5f51c2d3a7e0078e9e9cf317d473c4d45918e351252dc38b14b53b5601b8ed49db70c8476d4ec987523b2267ec31919f93c9e3d48e289b271d346c9442b917a10aa647c037191d03b601680ec8607023c1814c8b8e92322a180c08f060106fe04681be838302340e040c7803a031a064c01d0191082600f82088417007c10540ef805a03ba119c02f046508d6017823489b7008426d4c57918a315a01fc01b007d00f600d803c8baf02442eb45d581221752020c01b00813c9645f8c6c9e471f5471f4e5d8cca3972651c7bb1945350601b8d409b1b00a46c64df98f9637e26c1c0291b05366e0198d9a8a2f00dc28b44f5805213d2024c031009131e64618c788bc702642f140df804a037a071c02501c5038601280e081cb00940724315812e0c520e7c095039d075604a81d4808b00c402241d7812a075a023c031008d320e01b8c82820b00cc082424b806a) (q (ReplayFast.packedGroup 6 0x1c00283591d87245451a4ebf81f2074a38fc2050e3e0cd2567c89f13c10d660048007000a0d648838ec3159e0d6487b8a9700b600940118ff1153e22bc48f8a9b0d7a18fc75f80c3150204ac093819b1242074a7f8c7cf06b13b0e567835921ee2a5c0048007000a18f433086650cba2a544f18a9b01861af47f88ebf89ae181450389b7066a08147614acfa1fe0dcc0048007000a3afc540902315160dd45675023804a008c8114ebf8012001c0028ebea1ff0d640048007000a19944f1838f1d871f7454143598012001c002835906e622d433289e31d7f0e2c567c921148d0d664498ec3153e43dc54b8029004600240038005159e19842a78553116a14344f0835901862a041d88ebe86b343dc54b88950012001c00290ff13be081419a88a313622914531831f06b22a3c31a8e690e62445287fd0f7152e223c44a8009000e00141e283c1075e2a4c20d83331362298c87f86ad0d6e1af44e78a9b0e061a948638d0e959f224c7618a9f21ee2a5c54a84d7159e26cc4da8c71198a443c8888a83222622d431e865d0c0a445635e8a9aa22743dc54b888f112a00240038005078a0ebc4f186470c0a1ab435b86bd139e2a6c38186a50cba431c31a511191263b0c54f90f7152e2a5426b82051afa1d82887ca9511263b0c54f90f7152e0024003800501862a0433288b507860f1454989df083638ca567c8931d862a7c87b8a970012001c002910f01862a0433288b507860f1454989df08362b3a887c8931d862a7c0118009000e00140138333066a106c1028a4715060f04886c3130501442e09581270336074a6ddc1bd1b7644266a18722a20f1f6c504436186c21e82882c861010d440e3f088b4a20313642688c5ca1fb2a2c45090fca1ff0024003800519ea277418c8daf13e543f64848ab2a1f7170435450f98346122287bc8950cae3af287ac12121e7067c0e950f18ca642a2417c2070ebd20b6417882d00cd43be1de90ed81b60d2a875c06300c2210a874c7db0aa5439e21e843f00cd43963578fc0a1c732dc3004a05940a1802870c3fb058a100286fc61b17d9437672c83ff05da3c1a86dc21d0eed436610290aca1af231c44b80a7064a00da86ac41f036e128a869c8c308fe0fe22c1c58309b5434658e800d0016288a62dc1ff18b534d63a48d34a19f108440e88d2a19b0e941b450cb88221adc80150c98e2e21b447f50c783420412862c195188d430e12083af04f9430605c833299f3186430d818319f142fe021854e9eaf223c4498f56a17b00340078032a177214c3cd50b983ea326a85bc0250052187a85ac6370b8a3502859c4ef1d053f0e1c98b36839b07347e150b194ba262c3414983930629a27e1c3a91f8536a61c58da8a15f14dc25a84f299df1c2c3838fdc907f20fc6774ff79fee081458f50ad92e61d7a855c6df2153179430c4e31839a197c71850a784ca098416c8302a14b014c4fd50a38d161a0c09c81350d6a317280cc40f203141263a09048a1431ad42fe509f87220e245e34c4f8cb6313a84ec7c31169426e1ca9042a09f0c848275099943e3b647d68dcea12f1ab449c5095872a06f425050938cc63ed2848c615211f12dc846c59709e540ee22a903aa06f1efc81b4e5f9cbe1c92845ce5f0e5142268158e689ae319b43ea84ed1ae21de2843c45112ad42162f286550c29420e32c8618a103179c36a8618a0ff19dc561507d9a4e39a283dc38f1b5141e631e88b4a0ef13b430d506d992a3ac4051906c9fd70e2c7f54e5b81f6199472d507586460c8452350738cc2313a838c98b143541be3369020a0db195c2f38eb10c2a413406f84b51b3a1a8c03188c50b7e15e282bd0570d4141ae4118774a0d3405480750678bea0c8c44b4e278f761d04713505d8d664172832c45520c7101478f50618642417e3a88896a0bb04d4342505b807614b282cc1a50165415e0d286a88b131c9c2c48722a0ab09243d050539f6a2d2a828c5551005413e1218368a09b05cc05280dea09726344e950498f7e34726eec40f1bb9411e1418edea08b18f43208b4f082717b47da42b18826234c15883d6a087115481e50418b2a178a81fc4c90bf940f6205903b837a127281ccb010016003c00689f29e031af478050378e8234aa81ac17d025540ce1d48fa6a0631ea43b046c98d9224cc509502f801a285a816c98d07b140ae5338a210e453eb63608faca04f19648134847908e3052814c5d10e4d409e07d836b19b20dbc19083230c2a12d401a502589da1df2811c0fb024d40862768614a03f0cc4206901d83ee317280dc4e70c2940660628336a02f17b43328fb4a02b02f42ff500f92aa403c62350138182044a808c7c51a39403e6e784cd1255028605080ee8e3f26d46848cc5136627ac06186430076135c7028d790e3e14c2806c4c70ef1402e3a18776a0131d047cd85131921251e0f482a4807f031405e8dcf129a318c4a3822d007e0982803c4f10ef53fae2028feaa00b2f2c2278ba0a00728142ff500186420c8c5074fff81f63fea7fec5ed1ff2091c31d870d1fb93fee331850d0c6d3fe612385151fb93fde045808f04c93fd609686a4899b13342fe4ff3960a397457c4ff18f9e2a7a7f7c4d70c093fb633085529fd7030c78f8fe99a220cca7f3c75105323b7a7f2c405036a12727f1c40f1fc303141994fdf8752) (ReplayFast.packedGroup 6 0x362454b911515160d641978a09007a0d1c8d0836b06d229344d78f7f06662a0c061823d007e2a021a3c007000a002489e8a172236461c545403d807a00a40118e6a810f00f41ac8029004a008c0048007000a009c266834713e60cbc504913f1536372c0438e6b8bb214242a64dcb8012001c002913d142e362454b8a93222a2a2c1ac91a106d629546848e6a810f2a2c23e847b010d0cbe01e8009000e001489e8a171b122a5c5499115159e2a7c01180270f62135c4558a4d14ae343449f8dcb150609f414082f91932438c061832f1502441c8ce4d4f81d2353a266c4cd2256001c0028009227a443a735ca8b0012001c00280e901f645144f14a77837a0432266c009000e001489e8a17099a446a298c811154d13360028007001228d489e8a171b122a5c545847f121e468454d8a4d0d7a3384735403f81ee021a01ec02706b2009401e834d150d00f688a8009000e001489e8a170f4622ac52989eb133a29344d78cb71a1a2b3c54f8d89152e2a4c53b8019007e2a0c3ef87c7152a278426b875d19320aec0ff90e3017a030c06291a30b161644266853118c6250c01e51a394fa29dc00c894b1b9e2514631803d09ff13fc296403f8f462b3c54f8009000e00141028dcb14121f144f0903109b213445678a9f040a29f453b8019066a3e94061803e9b972b3c6e58a9ea27b44f48adc91f153524064808a34a27b001400380091d86001c00280091e7a27cc6c48a97152644548cf915713c536268a98d88a04703a4226836a9b1300a40128d891d7b1794329861a9d17117c4ab4d89801200140038a172046278c5498a9b1b12001c00280091e7a27cc88a8acf153e2a2c1ac836b06da11347458a3508363c7c4ea8d051156226c3d98aa304822a0a6c4ca9b00120014003902313c63cf44f98a93222a2b3c54f8a8b0046009c6c4844d06ce3a2c51a841b1e3e275468288ab0f461ecc8ad4e8b889a179488a8acf153e2a2c0048007000a44f475e8e8b139e19543568a950f6222ac5278a570dee24fc559906308fe27726c4ca8b000a00240038f3d20462a6c08185e513c62a4c0de91a114aa28846c48a35227a3a2c4e786ad0e461bdc895c903156536265268ce1000e001400489f31526017402d88cd089644ac6c48daea34344545678a9f15160d64455889b0f662a8c76e8a82a257106c2f28a9b159e2a7c1ac8009000e00145268a5719c224fc4988f1f141623148d089dd07f20a8404385730e1a44ac6d751a180b600141e8845519ea054c55986ad0e1e3672811c65920462a2a8cbcdaf146944561b98009000e00148cb8aab1e7a27cc8d089e3071e0e2c5419115148d46868cb8aab06e6467e54586652045467654583591f4d466e26b86bd0bf93cf61ac8f3ca3332a2c011802721871f2c861519786e62a2c011802711362a8c8cc919b151600240038005072e465c523519b9516226c551837306b2002400380051dba0dac4ef839b01f62a0289ad1932269441e5458025004611341b39107093d466654187c7048209f28cbc4752235465635085c91005464e435871311fd46463d0918f86ce18ea8c6c87711fd462e1d480fb19f5462607d865f1a1d461e2428487010d4616178824ca28b06f4061810c959f46145598005000e00248a28aab0052009c3e78d7b159d46168a28909155545160148027113645128c1c8d3230333844e9517f95160d643d0862f06e145f61268370a2f716bc2eb51798e5216c42ea5177899231728bac359004a009c8b9c431069d45c635b88d4a2df1adc2ff4fa5882e3e928b6c417066245ae159849aa2d3216c47f51678d7a39a28b2c12321e618d28b1c2a1080126ee4a5896684a70dd45318a69136226ec49f833104a60d528b0c2a1090210028afc41b09354076100901c9fc310647f0515d917a238a897c1af024537661ba844f1bb143f63e588b495172a2c0048007000a43f4897515b84fa2a0a0edc1db18b945668a98016a2af106c06186bd0c86400a74bca9b0012001c0028e971b1145561778400a2a7195c89b515194c636ba7f7c6471fdd1c7e061871ea16f016c014802500be186c85b85e70dd9453e1028fc49b8b371446951158fba44528a6c2a72297217c175879aa293092c3d05147909a25528a2caa322871eec6bd5141813e04ea89fc0290046178432d8552a27b00a401286d52277179c30e51398052008c3d191131af944de2f28ebc9d2f002400380050d7a3a5c2f38016894b0d34252834ea26b0a8404351338e2a1a82898c0c3219544be44e8a16a25b10941fc512b8012001c00286ad0d423622894c44d0de623fa7f2c4531fc9448e44a9122a24f198c31a5125847a11c41b751238cbe18d2890c573010d447e15088049d2f002400380050d5a1af4745801686b30024003800506b2285c44788931132227444d8ab3148a2a8c487890312220c5c42d9011153628d454989f3152a0e34325911f11fe432438c870f010e36241248daf0f36298c3d18e96a23f0014004800706b2285c44d8aa3113a291444c8ab3112a23dc242848706c618ec28a8086a23b214c808511b91322aca88cc89b13c1445e42e879aa22b008c013910ca22717842a95111835606941fe510f9132285a883c1af024144164319104a1ff1e6c1728314a1ef1e647f8c79d10be092a1acc359150e0c5c87e43598012)))) (q (q (ReplayFast.packedGroup 6 0xe7c02e880f10a61f1487f8a82868f00240038005146a00f4545832f150e44541d28a17159e2a7c1d089df0f6622ac5268ce11262282c02f8aa305f2214c469880f068e2a0c50443478012001c0028a35007a2a2c1978a87073e44541d28a17159e2a7c1d089df0f6622ac5268ce11262282c1f1825714a627ac1ac805d00b60094013875b1fb614b42d78347002e0d3c22388c714fd0d1e5678a9f1036133488a8009000e001401e8a8b065e2a1c1d28a170742277c3d988ab149a338453e801911aa0d1c36390a50bad29fe02f8aa30012001c002803d15160cbc5439115074a285c5678a9f0742277c3d988ab149a33844988a0b0e920d6465f43e380be2a8c0048007000a28d401e8a8b065e2a1c1cf9115074a285c5678a9f0742277c3d988ab149a33844988a0b0e92294c4ce835900ba016c012802711a6203c4298a7f05f22a0c54a803b04c208ac1a78447118e225c40283e322fd2a0e88a8009000e001401e8a8b065e2a1c1d28a17159e2a7c1d089df0f6622ac52a8a21073e2a4c02f8aa30f8a22242e685e1153606f41a3872894ff2b3c54f87b30012001c0028f6b04be28241158d6e899b44540048007000a00f4545832f150e0e9450b8acf153e0e844ef87b311562934670839f1526133451a8673903a107446944cd8012001c0028a8b007a0cbc54383a113be0e7c54982ff222a0e9450b8acf153e1ecc4558a57127e45d4547917d1576126c54d8455120a2aca197c0050012001c3398017159e2a7c88a832f1a0a13340028009000e4562197c32f14fe001400480070ce6005c0838a83146a017c55183590e9222e465fc5e5112d29fe0028009000e19cc00b832f14fe100c20289dd22a600140038009020e19cc00b8a83146a22f44ea8495065600f41e7891b153606f4545805f1546090488a835900ba008c00380270f8e09ec17c830b09420a9c6d94a7f800a00240038673002e0cbc8a98a6313aa001400480070ce6005c083849506562a2c02f8aa3007a44540128023004e0f3c12087c704f60be425181bd153629fc8784a83892a0cac02f8aa3007a2a0c65f8a6318a132fe01e805f15460cac24a8a83159e2a7c88a8009000e00146828cbf099b285c45587b1099932fe4668acf153e002400380052332277c86c8d7d0cda44e485b4a83959e2a7c5458009000e00144088a0b10a61d245418ca98f8e348a541d153079d0cbe0028009000e2b3c54f8a8b007a445452383ab074e285c4ef87b3040a22ac52689af066200240038005007a2a2c52383ab142e2a0c1978a34950744540048007000a00f454583ab142e2b3c54f83a713be1ecc4558a4d134a26bc686820500be2a8c57489dd08d21d7c0028009000e2b3c54f8ae913ba100c1ac880f119e20446c48a0b07f60fe44298749025a0a8440185550d12273c0a791208ce72b3c54f803d222a2a2c0048007000a19cc52383ab074e285c4ef87b3128b22ac52689af1b3d19ce0618acf153e0cac083805f154600f488a8029004600240038005092a251420b8c27135e274c5268ca913be0f3c17f8abb19862a6c50486730f92444a4a2c0c3159e2a7c88a8945040a32fc0618a830c01330e26b8cc3229d2a0e4a28495007a0cac0838251079e22c45678a9f222a251402f8aa3092a00f4195810704a20f3c0048005000e135c50487c90052008c2a985e11536455c761494580be2a8c88a8a831952293452a8d09128932a60048007000a2a2c01e83af142e017c5518241222a2b3c54f88ab0f461ec444c8a090a1a32a455949459506030c5678a9f14fa00a40118009000e006400289af1fc2438c26c84d7129628244a287cd00821434089854f037a196c54d4c27882e081c19c405f8012001c0028a8b007a017c1d78dca9557040c3888634952f145c31d4a7f8012001c00286ad0dbe465a480c2ff0406097a1a3c71d1d2d017e89e890100be2324545877f08fe1c3c1a3405f92022a2c0048007000a277c01e805f22550d1e79e910511fd017e8838a93151e45f42f68a8b159e2a7c3d4803d222a29fc02e805b0012001c02f80051efe44fc4da89af198a29344558aab0762454c4f18a97018638cc5048661113e17fc55986ad068e1c3c35286350342309a480c009000e001401e9115139e39ac480517d880a45f45434901951e2a2c0048007000a226c44f8aab15660e941d8915313e6278c54b9131120113fe01d84fea2fb0d640128027228b100c1a7513f880a29e2735ca8b1cd611fc89ec89f156544ae8958a869cd7001402d877f1e7a05540048007139e2b3c54f89df0f5200f488a8a8b227a27cc73589b5135e331452688ab15560ec48a989e3152e030c8b785ff146a1abc48b8a9aa27b00140048007007a2a2c895c3a51b9539ae0048007000a277c8838a93007a44545678a9f15160d641028e6b0762454c4f18a9701860ce4201841b07f622f451a5107807a2a2c0048007000a0eac6e54f3d95160d640038081020645f2735c009000e00146e5c89b142d36265678a9f0012001c0028ae9102227744638a0a954f040c1b844cd9412195489b4347959e2a7c0048007000a22fc45b8aa7102228d201ec03d068e24445594347807a002400380051242443a197c9072235021e44384aa807f132c3b0403d810e2a3c5498007000a002479e89f3080a44f450b8acf153e) (q (ReplayFast.packedGroup 6 0x1ffc59688cd004e36ac6f8c05700b21d243a088429bcb1d243a08de6804f1ffc5968de50f4637c46fe8709163a192c4888b0d1c8e2c943a487410f8e2ca45908afd10220e5c0134e478ffe376a6f8cde50ffe2cb46f88b109c6f27dc2ea4dfd80ee01d403c870f0e122c643588b1c9be31f146d54de58132025c47988889b931adc46847ff8ffe369e4848b348fff1ffc59087411c6d320606a861c8fff44846d387550ffe18f421d8099012601643a487c3032203ac6f38dc919022cd43c88b15226a153458884d70cba2c746f88cc10d7a2cc26d3c7550ffe01646f2866d1622443c3d38da7164937963aa87ff00b244d46d38b250f4e19845884da78f461d543ff809701261d246e487930f22369c57e88b104fd372604c809700ae016448a8de499032244336910f0c391ffe448843b1bfa2c5430a8099012e01dc03c89090ffe2c843a087430ece1dac6e447ff923e2c744848b35122a2cc44908891087637f458a86150976186402c875509e61f6c45a83730ffe320474c8e468fff0164448843b1bfa2c5430a84bb0eaa13cc3ed88b506e6247c58e8909166a245459889210c32026404b807700ae01e43ff8e47138e1d444218dc89c8f2cc4586888b00ee01d402b805500f2029406780d515f240e422581bd08363144723912ba30212723ffc8911116026404b807500f2203c408888916521ffc3a889c7014a028c354871b0c6937f64488099012601e402c85f722562c8489a89151212247c8748b31166a2c7458886bd0c7e135c6fe8b251b4a204459487510e9e271c28b8637020237fa6fecb3116421d245948dfd14be234289ac4bb09ed44ae3a09121964a242444f8b34a23f0544354511b8d7a18fc6d2511590aa2ca2889cc7114ca2342887c4bb09e5383625d89dc9c07015c3a6874900ee0a9c70688931116100c20d8411161a2c241fc846f08d2380a883c097012609041d6827e98bb07fc62e510581b6186287fc23b04f533ae234839f00c243ec0b9817918aa0fdc25588c705c633ac1a450fb873e0d2a873c40b171536863da82051b423dfa846cc3f2119435e44f8bb6a18b0db48c2836aa17b231c151880aa04f0d341a4817f204d42de18c8349214b10b42178066a0fb0c6c3a3834d06921ddc3bc817f0b4a409e16880669ffb0c941938a449ff31f2c65a4fdd87760ef40224f6d9126222c1fc840102ea3db27b5c5e51ed53dd63a3877a9ed7195c30a4f658b4e060c0334f5d863243b2787c5e10f8a2c14286865b1e1e3d947b58f5d1eea13dc22285a51fba3fe4768870b0e7e066c31c4ff990ba1c1c2e54fdd90be1e7c17288889eeb2c143e2850d0cb617847878f5d1ed617946528e7d03521c1c7688d93148a028c30c4f6b9eca2c143e2850d0cb617847878f5d1b061cb473e4f65960a1f14286865b0bc23c3c7ae85510e8241246ae879d10be3b44385863901f203fc022823b00613d7600a85ef09763cb4319879d10be330a7adc9730ec13d4614487f49e7b1f1c784c23f0f3524f640d893c82cb3eb439087230ba205944ab4ed1960a0034005800f14893b2e73e8ca503520412761c6cd21e116be18d831d0b5d3a5e18e874906362a6418b83191eae12f43cc87a11cd71f1c1254dcb8042007c3b24db380a6290440f4d57908a355a6c4c5e721f636726becaf9001a003c00589e29a7302a40714cf98a8e3632677c34d01522a1a002c00521cd330e0028cee9927001485e483f800a20fa416c005105931a60028cf898b7001486b4c59800a409a621c0051ff12bd60028fdc95cb00147fe4acf800a3d92559c0051eb901f6002807c954700147ad4a9f800a2b9203dc00500f500ce002803286530014194407f800a01fa01ac00500692a6e0028f50806f001401b4a99800a2bd254ac0051ee92a4e0028ed0951f001469c4a8b800a3c22543c0051d952a060028c5894fb00146344a0b800a324a033c00500cd20c6002883093bb169427948db8cde048a2d7c005112a16ba399c5970aed16be32b8f508a6305d40a944cd920624548878a0e87c72284507435991fa18ea1a3c2c305490cbe2d890c484071d243d0405f8742088a01ec41b11b500a626c84d118b5008e3af8a9900450096101802383f2317200cc1ff066900260618cc2800f040c1b54005803218f45458029004a008c0048007000a00f402f8a170c8a19243208a0915022a6c07d8123065e2a8c28686390e66152a197c009000e00146e5805f807a00648ad8a8b0c862a041d8919e807b00140038009003200f400b405ba0fa326a01ec63d226d00665458009000e001401e801915020ec450b805b22350176463874910d2447a02dc0050012001c5678a9f151600f400c8a81074627cc1d689df040a0ea454983b1142e44543d988ab149a26bc6eb89dd19c2017c551835900ba016c23f88c310b623fc4818a350896106c8698d011eda0694197853111a50cbe4618a8b08fe44d200cc03d15160cbc5438009000e00141d28a172236240c00c4027988622aa00cc32f150e0d640128027228a00140038009146a133488a803d15160cbc54383a5142e2b3c54f83a113be1ecc4558a57127e294c4f58a4d19c20e7c5498a7d003224c450583e3068e435455d88d310361d6c2d7894b152a2a0e4fb8a7f80763f6c8bd852c8b5f017c5518749151600f41978a870742) (ReplayFast.packedGroup 6 0x9c3258b11202236aa8e1c2a3100944566f38c39166a24445868dbf165a08cc57c889d11362c145928fbb0f8e2bf41cb90d911562c0452683170746470a6f3cc39166a24445868dbf165a08cc57c8755222a227444d8b05164a441c7dd8de71a6a2bf445f8513072e26fc4558ce32391445661c8b350132025c4078811222a22226dfcb2d04662be43d187a50f662c9457e91071b7d472e6db8b1d0c7a190421d8b1501b642a28e4c8d1004e46bc44b51c781b60d3a656c5ed1959471658283172389470e67091c2a38b08cc57c889b164a090407d836ca38708cc57c8db7163a234c46884030d7a43b458a50d9883643648e0ca6311a546fe11c8368a377004407251af9b6e2c7403b807500f21af435891af1629468e6db8b1d037a0c6418b8b09160a102c1bf844f2256234a8c3c1bd0836378624e84a305b60c026edc49d0946252c16d89a9060108ce1198b2518722cd44848dda9b8700446f0423384662c443e28dc29bc307845434dd58be217bc4e34dc384662c4461c8b3510b6009c68e423398722cd4013885b12122cb41198afd0f8e370a119cdd518722cd44848b2d12222c341cc8e8d14aa3424529899d149a338465b8db7163a06f44818b3110b61934119803b120204440898261013a08145808de1162a466c67a8df316122ca418c91871e49466e6db8b1d011229ec36086c31d3724cc4b180c89bc336dc58e864d2335375661c8b350f622424596423384662c1411580271baa1e6c3e18e709bab30e442d8b34846730e459a885b04662cb411580270f861e6a119c233161a30e44e4c911166908ce6f08b11046600ec61c8b3523761ec46db8b1d0c9a08ac0de8e8d149a295452b89af1a1224fc08880e913920dc4226847f093a2c2420589031661272603b807500f20c5c18f90391efe2c22119c22b0eaa025c049805715fa08cc18b8321044e3752119cafd045630e459a8233161a265623a8d90846701e403b807515fa46fc81c8c39166a46ec6f08b110f620d4c6db8b1d0c9a08ac3bf81bd1d1a293452a8a571a1a33844d78d09144224fc8e0837101d2044452d8e9b05c208cc4c98995134e27248d1819508ce10146eb84a31bc60c028d1c7b11b6e2c740448a7b0e4e1624291894d040e1d8274dcc39166a47046db8b1d037a01dc03a805700aa418c24e8b090806230c1fd8e9b02aa17b48d151c19b6e2c74226847f20c62c228dfc22b012e024c1d091bd8f8e09fa8ddc37307360e641c98afd161a2c0423a83171db937860138c39166a08ac6b7c85b1add30e661c8de0a373004c06f4c39987246d64908b0ca35b24a458a519f8ce24272814c5910b161ca27ddcdb7163a1904327864b162a2be47dd8b109c0f1bec8144c399bfe46b43d1875500ae46d461c8b2d23722c943d48afd075e381c8cf8226a37330e45968df91c862bf43da8b1098731e8c01387b30f4a1ec457e8b2518722c428dac7a3012e024c8da8b2d0f661e9457e8b250742365a8dac7a3074a22d43308b110f4e1ed45928df915f946b66ff83531b6e2c7424a88e500ee01d403c8899113e2cb4592843b1fe637e472181bd15fa2c441ca864d236646b424791b516020e948dc8b15237646a42f68a1f163228043578e04a377009c03b807500f2225c8d191ab11920f9c5318b311632384c500916ea3730e948dbc657213946d66db8b1d0c9a00ec102871f162a179475886571caa02d44b88112a36739746db8b1d00ee01d402a8079063e0c8c18b8b092072037c22a8feb1d622c528d6cdb7163a37fc1a98ff31c862c443268df915fa00ec1ca81bd0eaa015c8d980e9022225c44388ce113aa287c8d491a3161246b4832903b06be091c580840304460d228d9c03b1b6e2c7403b807500f233dc1b890390456081438f8261162a26642f286571ca946a66db8b1d1fe606f48d451b18716455a8d7c5e71631468e01391ab1456468c59851ad9b6e2c7424a88e500ee01d4584848f20ca2c04866c317219946ae45e8a2aa35336dc58e807700ea01e42f685e516322c5437b86430d5e1c8a8d3c5ed1455469640889310ebe100c0fa8348a34736dc58e807700ea01e446388c916522c643588df2a3430784111519f812e024c14081e104fd467625e8516a33302d419980db1601465e4968300a2a7252c8a9518780f201642f385eb0bd215dc64689c6883f107c36388d4a2ff1b1426985fca2fb02540498055025604a405180e4a2f70ec445a4f8586d63e141b751758be6225a8adc0c3067145662fa815111921a928a9cab50112117422f8c46a28b085c1a74d5b94e229bc5008ce10bfa23442638d5aa27b34948b751398816234a89bc8950be203841a75121883a126a74cc5750d4130de3e08c368fff12e444b40278ffe2cb4013893a9cff0d340518a869c8f12fc28b4e0f856e126a701c37104e20daa6fec44d1e3d37c604c809309da15326f2c15107fd03ae408875e804f1ffc596802701d6224473f863481d71ffc59680eb0e8236aa0c8c11f01cd03ae3ff8b2d01d61d246d540eb919a3794590863d0ffe2cb44498b29032203ac408875f113631c45928a5314ca22ac49883730806380c7074de596421ffc5968099012e024c02b80590f461ec43d287b316222c9457e874d1bca37c444487930f2209fc13d854d044e44d41d986671249009e3ff8b2d1b62))) (q (q (ReplayFast.packedGroup 6 0x2a658a8233164236dc58e8055016a0d0405485ff01c218fc83f8b109b330f9c4618b3511422c141d28cf71c560d324bbcb151b6e2c741a4834f077a02d457c86430bfd1eae6db8b1d056a46b21bdc119161a08cc590837b165a0e5c57e821d12ed0dee5868ddf15fa0e541be8ff28233046403c807700ea40e41198b21012e024c3d58b2d07220dec1c6889b15fa2c145868b250f8236623d5c07900ee01d481c82b50f562be41c591b48f570dcc3d5411980f201dc03a9039056a2c546db8b1d0d7a04645968dc11f822be4332917d07622c146d3c8a11b4d370615a8b151b6e2c7435e8c679402298c4684c5f9c86317a08cc07900ee01d481c82b5162a36dc58e86bd04662c84013864102322c246f88a63140226c468285fd193622ac263844983ea1e8c3bc4119856a2c546db8b1d0c8201e403b807520721af41198b21004e23445318a011a0a22744558b051132226c3d18fc10bfa2cd45928af9098e11fc88380fb1db63ea204ac119165a319c03c807700ea04645968e092072370457c82b5162a36dc58e86410d7a23341198b21004e015c02a83d1082237c42248a63140226c46828095066222ac0fa87a3201a17f204ac07900ee01d481c8097012a024c02a837306f60e345828b0d064612ac0728363024137066e08e091601370615a8b150726030c4e38c679cea2c224e3c4111b89046615a8b151b6e2c7435e807700ea01e408c80110026029c19380ad063a0c8c5849039160a104446c8a631362271c57c80c306f20cca4e3c2331642009c04a809300ae048409183c5116619dc1108c90823308cc59087cf0232248458691a315f2094e1de8d4c8233319c6db8b1d056a2c5435e82331642009c03b807500f240e4712811915f2190c06182530ef2131c7e6802718ce38941198b2115fa046457c82b5162a01e403b80752072094c3bc907b08222c24192831f138e092c58284b50f3a317a129c2331c69046603c807700ea40e415a8b151b6e2c7435e8253161a00f453189b10231094e1e187aa82330ad402a80e518ce01e403b807520722bf458a8db7163a1af402c88cd0de202540498e5d160a0ddc3d583c3161a106c01e8fa51fc20cc419981f7017a046433281228233299c5108b0504662c846db8b1d156a0264049808914f603a408c825308ae11642278b09064a271c256892b18c6311c6e785cf1b821c8431f8b1109c214142a54dc1911e22546db8b1d00ee01d403c86f30dea18cc58c84bd0d41319e15a8b151b6e2c7435e805504662c8404b809300ee01d403c87d71bbe40e40728dc1161a0f0414081f511a2298c4d88dff18ce2be26ffc0c31c720cdc1bc8411160a0c7c5844dc180f201dc03a8ddf207208cc59087d7056a2c546db8b1d0836314453189b11b820dcc1e2915715f1370604b809501260a0413f81f5066e0cc4061837515f22c141b2812098cf377c1e287ab8cca45f215acdc1165a10ec7588dc1165a0ad46ff8ddf0876009c02a80df0f5617ac6334dff84662c843eb8c388f571eac7444ddf84662c843eb80970126377a6e0c7ab1b55354e06d83b906991eae15a8233164237fc6a9801309ce17a465d8dc1165a01543d586150c3a196406f4dc188763daa6a9c2b51bfe39cc4e385e5004e10ec6338d531659319e6338eb111de029c44b4d53856a37fc6e0823316421f040138d529ce708cc59087c1012e024c10890fe9bff2cd415a8899165a37e46ff4ddf843a377a6f8c41111a5319e75880a3192930e633889bf878a22d2493c8c3112d0ad61198b2115fa0ad43d18927164a30e459687b7162214346f8492784662c843d687af165a319c58842b598722cb44938daa84bf0ae415a825e924f30e41198b21004e39cc2f28927137e0c8418b84e70f763ea2493cb2d15fa009c44b8927118236c2493cdb7163a01dc03a807916321ac44688a631a0a3eec455839b07220e5c44c8af916022c344938b349ce730e473950a98f761e6a61cc65718713d7605a8d09022530e61198b211cf62bf461c8909236a2cd47ae8b01074a37fa7aecaf91b6e2c740de837304662c846338b110c9a2bf401d843b18a2298c43881131cdf02d47584c39887601dc03a80791cde19c481c8921161a314420d838914c626c48cc90a8846730e459a890904653cde25e8f56846730e459a89030465379e0f182229b7f10c4471492781f634a2119cb2d18722cd44888b0d239208cc1b983970702471457e423384662be459691c923962cc46df88ab149a3d746df8b2d04662be48e588ab149a009c61c8b35222a204459488bf1bce3cdc43b887f0eaa36dc58e91d1124e1ab435e91af239e2c54846866f0c31249e61c8b3512222c3488a88111652009c45f8de704662be459691cb1b7e22ac52691d119c221dc43f88050eaa015c46a8cf508062c241518223124e0d428e8ccb704662be46db8b1d016a036c58a86bd0bfd3d766708cb71a1a08cc57c8b2d2392472c0138c39166a2cc488a8811165222fc6f38f3710ee21fc4888b0d1b7e1d543ef83b9162242348e788d519ea100c5848f5d162a326426b81f50c0a02d41a851cf9b6e2c7435686bd235e2c548e6c0db0c3947265988de718722cd44888b0d165a01dc03a807920720e3420d91c9239a081457e87c71b5547366df8b2d115629344d78330a3932cb443b8db7163a) (ReplayFast.packedGroup 6 0x1e746f5879aa2fb170c8b0c5ed0d5632b4350915782ee39727dccfb92079454e05181049e1706ac78545018a0217442974d1f8f461ecc3db87ad181e2f6c68f8c16a283009c36e86e100cd44fe36986a8854b202c40182ef054944de40188090ea2449617682a4a22b06041a55107804e13b481087750ef239e42d382cf00cd43fe2df84bd0aed435600a8571054d32863e68ca0a1a704041b84f6184223d82863c86f11fd39760d08e5ca17b220439f50b38f7e1e6a855c5090c653dde3ef8f76a08b091c03f5009819e03d40924ff385f209fa7e6c5152321063e3448683031e45027e3c0ff00f53eee0d380b29f73460467a4f559eaa2e227d2c2c106293e664508b7093ff27fc50e4f7d8cc22ad27afc23b04f93d66124879a9eab227c5c04f3d859a0fe2788c5990af13a265d6820516b139d60d384889ce71aac350817702a539c603086f09cbb02ac0a94e4396ea2dc459c8b731c6b0dfc227903c9c57009c0058c929b172f945c08d8b17fd38967808be10d6e2fba709c4450d561a840bb85a30de1384607c86349b77190c6dd4e0d847a0da253bc0c3071629da705c1d303aa05e402181269c1305fc2254dff875e10040f4824c9bf3009c006800f001628d26f7c54f0aa2167427b4deb834e320a6efcb6323622cda6eac0430501373617980569b6f040c31a4db1a3622cea02bc02700ad36ae01387191ef200340058ed1006a00cc1b84da790c625da6c5cb4b23622f0a38fc38f0e3d35ce2f2913699471ef46514a4f8c9e293a417c815105d353e1918d8a8dd7009c0b980668dcf1b9c03186ea8e3f1ed438f4025803e0092014c01f005134563219044994741248044c5f8bd23df262ccaa11f71293e1cc8a4e966b0e2489f4b3187123e92596c83721652ca62f28c58964b18fc7e34b218b923d6254fc691153d2a564488a94963b217c79e4b19918a464a58ac8c722c10cbe048832e96231d347af4b0d8ea242f2584c8c51e212c16432820296030e9c8924afd8ca642aa2c1c4af0b052be618f90d2814306340504af58e8a3e624a3c2eb128d2ad62df919c8ed71dac706434783c60d1a53dc0ab218d28962a785b90aa525de013800d0016003c4f0493b804e0034005800f148d09566b980968467142c7aa4097804e002c007800d153101e65b58241182901de06780b280b3009c68a4057801a2bd2013c059162208cc59087d1004e2cc47088027127501564bc8a06804f025c02a880f144a2c5402b8af91cba2cb40138afd220e36aa03ac3b120fd015e02b807900ee01d412a90391b6e46c458e405780ae46d459640938d7a3f2202bc0931619009e02a880f04aa09441198b21004e015c3bb822103c2226c4bb8b24944b016458882331642009c695497780b22c440138ca08a57100c05a834a812f025c582425584aa2c1473880591622095462f8b0484ab09544bb8b2c892f1af44ff443b91763baa12ac233164201645888099874a3c8a04ac011042e2a1a02cc233164236dc58e802700ee01d403c8ab5161a02547058b3112ee2cb43e78777121207d459a8059012e2c1404c8b011bbe0e9418b8afd116a18f412a81bd072a00ec1bd89d5143e410c58491a91456195c4648b191e021bdc391437b90e2266c0888d4f04c109564bb8b2d012e3fca04cc977165a025c55a8b0d01320e2c7f94099956a2c347058b310836025c5828977165a02544848b3504662c843e780270eee07d421d8db7163a3fcc44f864d037a0cc48ab8b25136a2c546fc8d091d622bf405a8d78812f25dc6d38b2c81130dd419840599c162cc44bb8b2d012a242459a8097013208cc59087cf11122114013877703ea10ec6db8b1d156a2c3402a837b098e1464044807700ea29ec03c80591142227c5828ff3164a12e46fc864d037a46cc6518afd112e2ca41ca803b102e20646d88b0911922c6437b86b1092e1c8c1158255143e287450d8a250f3a27a44d28a6b127e13ec34188eb21aa14ac2d691529b63382c598805504662c844bb8b2d012a242459a889f164a328c594881911423fcc5828df915fa00ec55a8b0d072a36dc58e81bd0c9a009c3e7877703ea102c81d89d513a621c44d88ce10226044464d88d5013a1af48cd44978dee1ac43918a1f143a286c4cd8ce114d6097446a849711d525de04a82331642026404b8db111362c943dd8976897312e42f284f09b831f4c86d4dad864a225a6ccc1b51bd52ad649089111b99272601d839504c925de42d888886f70dec1198b21004e02543ba47ab863e11fc1b4437b84662c843e78dad16590ad618b80fb07460db208cc01101bd02561198b21101e20d404a40a9862e2a1c73f801121890256598805580aa02544908b2c812b0154049c8991391015608c82b5162a36dc58e86bd04662c8404c809306f61eac5318a011a0a015459686411156226c3d185fd164a131c65d8afd0f6e37bc58840558f5629a449f8a671442298c4388a0106f636dc58e8119012a0ad458a86bd119a08cc59080a9042e369c58283a51bbe2bf45868233164236dc58e802700ae01546ea8f231fe6225c5888643037a00ec08981111c2603a422383e719ed02a66ef8afd161a2c546db8b1d004e2ad4044805700aa29ec4bb8403088e366444b80a9069a0ef457c8643037a2aec2ff85fd0e521c8c24e82fd05fe03042c3894b065d)) (q (ReplayFast.packedGroup 6 0x22347774ed7917e21ac47f49df862e0e847064291820203a408e83170e7a4864912879b0f4218a428985150a1a18bc31880331c56484c8f88485218e0dcc1d0839f0f760a42443c06709de1852148c8bf118222dc3d188a5110e243c17b8f330522078c4558ed7149a295405a8ce11a120d3c20184470306186491389df243a00ec0889229180a06f45e452299c4a23524efcb5f13be2db2913cbd317b624c45eb52258e9a1d2c01952198e7a0404074811d062e0d7c1b382490482091c6498c430066432438b8f2d0bde22dc46088bf0c6618f490c8adb016a3b5c73e9223950e4886070806104453b5e3d1890f12223b5c90e839b1a1622ac5e98bdb179e2f5c5e88a4d1022487e6708ef4a43b2d245a88b45169a2cfc5a38811072e3a4c77a4d0b873600ec4558d0b021d3b5e59b8b6516d22d8c5b68b6116b6204477a83991dae486e4bc8a68a4331eec7964d37873600ec69b88aa84ab1e6c1248254a42f338446a8403069543d63e3879e9d031f343cf411d81f60472335c66b228218626afc1f50699354610b834c8e7b21b44378e2a823b047439e90f507460c5c1b6836b0492091c243803500b21444681cf790bde18ea08ec73d21ea0e8c18b889b1f4e0ad407d844d090a11d424389770e2e3edc5f28d510bde00d411c81e116ce0d341a480b501ae100c6818049023a357a681c89b17860e5c2f68bf30e2e3a0432f8639025214240d78bd50c8a1edc24e8d0311553a0644d8bc3072e2ffc0e986410d5e04a42ff8663196e2f545268e809aa3226c87a83a3062e3e9c243848512ee1c5c7db8be508ea2f0c07d82b50e7a35447da863b0c7a198c32f850f156a2f545ff8035047207845b38049072e1edc4558a4d196e485c05a80d70bfe054c35686af0d462fca90bc351024205ec0e9473da1ea0e8c18b801101e60334694836d06d6121c90b90c50be202cc39e826b0699485e1d1831701e60db41b590f5090e016424292168e7b049c09081710e7a074a90bc5f118861c5c31d50f59aa20e8c18b889b113230645db8fa7056a03ec1248241048e43d401a85f1019a3ffc059804903460484572848f0396055a87ac899113630641208b6f049203ec5798b33095a1d2c28985ef19b23ffc31b863b17da2f7431e865f0de606ac3db8c0700b22b942e48f5317f63cb426386af0bfa27f4501898b18e21a1482e81390f76304427c87610afe00926a8c3a3062e226c44c921918323e9c15a80fb04920904123847d00b22b94621921716de2fec66c8bed21ea283c3a585ef1ffe18dc31d8bdd0c7a197c7a987b7180e131c3578d510bf943d615a83a3062e3e9c23e8249188611a412080fb0be203347ff86370c7602cc024865f028a43d290cc3a3062e11fc7d3521786e62dbc7d3839708d22f2a90ac6531729484e23f88c311fd451e4279146a4230ea467d520f81ae0d2a906c24106d9482e443887f05a510de21c843700cd48267588f6b02fe169403352078bce367435081490ada019a902c6410bca2f92901c49b2403344419851ff87620ebc02251fd8cae3a1a8fdc7e10cda47e61d788b4a3ef226c44e8b98870f0e1c59f838116750e1e1cc8387171947d620184051a022eba8f9ccb315d147c62428249218e223c1b451ef84221de28f6cce1195547ae1078348a3cf0a7c006460b8c1610f421f91e68c172254446834f23d6182c41f88e2a3d7225406e834e884f10a42138066886b1efc12a4433886a10cc03351e98ab6255a8f3c89100ce3d8e41f8f62990b24c44088c849c1f0af4707516b857245aa7b2c15500ce068c21987ad852e0fe23d2c7a516ca1eb460447a58f4a1ecc5b34027804e3d927eec0271fb942de01390b6a0fb009c83e4005804e0012661c0271985324e0138c92907f009c41f482d804e20b2634c02718d1310e0138c4295cb009c5724acf804e2b3a559c02715652a8e0138aa2801b009c006400b804e002a007c027001d3de60138f789527009c5494a8f804e2a3a76ac0271da92a2e0138a8a94db009c5364a81804e2a0253ec02714f9323e0138c8e9417009c5054045804e0112023c027008d320e0138c8280cf009c0334831804e20c28f2c331066a1d840b4858f1299478e3e2885d23c3142c3cf51df804e015c005800f001a00dc3cf4e2d875a38b28eec8b9104a20228edc0270dae1b4c03351d98bca196430d51d7912a17a42f5834d041e00ca8eac0db02f605f487688950c313f36446888b11363f3460b42359136227411a412f929a04bc4ac51d3804e09dc6508046a3a305d40aa51cf875a3e9a8e5c38b218147263a6874b142d4716167834ea05f009c007902e9c3b17142e48e1ca36b231440151af804e46bc38c8717001546ce4088da4a35f009c38c8717001a3de450b51ad8b4a169c30e5027804e087486d87790b4a409a852c027214946a616691a38306111a8cec2d1059e0d428cdd043230244e28ccc6bd1be5377e205889916de226c5b3889d16ae0e64324885b1bbe277c4878b630d7a06f446a8a6714d2288449f8723225240f24efc02711322dbc44d8b6710b622745ab888b111a23048088b6116ba1adc8b88a63140234142ff85fd115602d426384d70f462d943cd87990eea091c124851318862a3c4ef8103232704fc0594ddf820e0c5c5aa890f1bbd4646319863b0cc604126f5c02706da) (ReplayFast.packedGroup 6 0xe6c4558d0b14a602d44f5852d098e186c5f684d70f763042148cb5304b622344458fcd16de0c5c115923706be0924123810118861e6431987a30c7a0a4456d834d209207d469b8bdc852318f40748b6f16a602d46858bdd0caa10d49108e7e84b722347e68b6f062e040c66a837119fe18ec11584fb0a1a1e3c3cb8bdd00761edc31e839b114a34dc74681f514a626744f582630a5e14b417c85cd098e35ec4448c1111ba135c492865317d9009608e831711360a4424381030e3234a41b8836b04560dcc1d0825b159a2c2c59f8bc316b63b6c6408c7911fe2e8c445888d116e22fc67f863b17922f1431e84fb0a2614343c78a991772026c3db803b1a6e3a340fa8a4d14a633844f5852f0a5a131c2c38d7b178224c426584150049320638c8103090e020476d87971a0618ec2f8807a84b70a44243871912060c5c081836b07420dcc1b8811d1136096c59b8b6716da3b6c42d8c791dda23fc5ac8b61121e222c4468cff1bbe102c5b190110c7618f45af81bd0d6232ac5ae85130f1e298c5338a6915323414510893f01aa22ac39484a301661ec42e682f9027e2d94504ca8f1111096e14881030e32047444d88a5121e096c31e8f330c6a18e4286920517fd096e14884870e32240c18b810306d60dcc1b8822b023a226c4528a0904b62d1c5d58bff180a3b6c42d840b11fe222c44688bf19fe404431d8c010cf22f44289878f0f6e3a3469b807b149a07d406a8ce101660d3c498817514162ff2504c291090e1c64481831702060dac1d0837306e2020444d88c32426216c4398877049a305c0f68ef703c207a42018777080232fc3d2814f1d2648a212dc291090e1c64481831702060dac1b983710456047444d88a504b62ebc59e8bb51db6216c77688ff1752222c4468cff202218ec5d286790a261edc7468d3700f629340fa80d519c20d3c2018caa84b70a44243871912060c5c081836b07420dcc1b88081023a226c640825b16962d445a2885b081632ac47f8a631116341480888ab0f6e2d0212dc89b05220204243831702060dc41b583730742240c640811d037a282412d802d00562bbc088840b243632aa640c8c10bda3bb442d824d03da3a72504c4870e32240c18b810306d60dcc1b8822b114a2fcc5fc8edb10b6102c47f888b111a22fc67f90110c762fd45e786790a261e3c3db8e8d1a6e01ec52681f501aa3384059834f126205d45058bf084b706f414884870e32240c18b810306d60dcc1b8822b030e226c44e8c810dea096c60b8b2f1a3e3b6c42d88ab11fe294c52a888b111a267468490110c762f6c289803b00f6098c088809b05fa3efa12dc1bd113622747fa840b23da1ac46558edb10b611445318a6714d223fc4388d05144224fc445888d11561ca455d90110c761edc048825b0a2628244ac811101363ef2640c1bd0522226c91884870e32240c18b810306d60dcc60b8d1f1db6216c52788ab11fe1ab43578a53111622345f589eb202218ec5ed84fb0a2600ec296807b098e3202822c5750549338e4558ce319553f3618b83a11db906c62058a4d14ae33844c6893f19ea44e415883d7093612740b3859105ae06c44ab4291921e0a4277ec5130a2a002c01b4943848e1d34006886d1e250a464a1848508fe11341488d29023a226c8228b4b17862ffc5d7897707321c5c7e68903182e40f48f689d317e633842f68cad19ea16fc77e523d9a0618ec2f889e0a08b250c242829111ea23dc91985151a0618ec44885f1208a1e82919d1df012e1e1c448863a9287243c18b829106d60e841b983711a52047444d889d12861bcc91e8b4b17862d9c5ff87170e1e015c5f982eb246622dc4618ff5182d48ce0de864f113622744818c171fea48cc1fc523d849248ee38b8056a4731ac45274943862e0a441b583a106e60dc4694811d1286092402b886d11fe223491bc249188618ea4a1c89b113a2d2c5e18b6717fe240c60b894311822fcc4618ff58d62193c0de8b2315c62ebc20591ed1956114c2288a6314ce29a44388d05144224fc455872309461bd412d89590222044c4b48c55813a03ba4a1c8ff10c23732148c11d113604041488b4b121e2ffc3278ff5128631545e181bd1dae230c37986270c5a1c3c5f992331cb204b40aa817302ee48d4357861917c948d639190710d0948ce2018431245e305a76bd227242531564618101062e0e7c62a842506d207441fc8ef709560bac160803319260a9c7bc8ed69287226c148811d1696250c1cc922c92870a4444d8943245b24445e1494391360a445d78ff5023a2d2c4878bff020248b42298451008306f444d8baf0c9e2c8c57180e9244e3bb45f99233116e305c2058cab0d62298c5338a6910e23414510893f022222ac391872909461bd4294825b12aa250c0205233975e23fc3798903182e48c6205922f99561ac4815522d91360a445d78ff5121e2ffc08e8b4b0202489c7768bf323da48ae4818c169ddb23047764ff591360a444878bff023a2d2c080844d08fe121423a8baf19262f0c38b83991f9a240c60b840b207a47b44e98bf319c226342f68cf507b21ab47fa4fcd913611d45e1839908fe2ebc22688b711f223049158fcca3db102c8f6903ca457102c81e8bf323db47b44e9522790c62184649521d808a154290cc7a311553bbe71584850202373412188ff0066))))) (q (q (q (ReplayFast.packedGroup 6 0x18c4289850d153634645ee8b6f0f6e00ec1cd82b3089a06ac7df8efd179611ec2fd8c070e0622645fd8bb7073600ec3db865101362bcc5998ab1113a3a345268a5314aa295c4c689a5133a27ac684893f0a5a14bc24c85870c2e02cc05a80d51a16044c5f681b70992076a30bc587025a055c1ef868b02ba12bc2d68dcf13e2318c14585628bf719440de8a4f1d1a1ab45298a5513d634242968113098e02d42fd861717d90ace3188d1916de0e6c2868bdd00761edc328851311ba189454d831706e233541248cc31796310c60381bd034a3a340598f5d14a9098e44c8025046a237406486f31136306408e8b53062e0cac4c98fcd16de098c507810121a618dc66a822b0492330c31e8bcb180e06f41598ca517da26ec00581a50e2202cc5fd80b50d5e44242ff49bb8de61c342e48bfb20921abc7b38a4e84c7009444c889b183208d446e89931f9a2dbc064811d062e1d2c13180e9035227245ee89bb1c5617042e48f530f423cb41af8a1515b61edc5a98651016a342a50acaf50ee239fa4ddc9bb183127260648899004a098c0d4889b18321d2c4b2800f137709246ef49659132226c60c874b0b924042131c8991136009460c874b046a23744c98fcd16de0324379811d16a60c5c19583710c6e335411582490c7a2f2c6618c07037a098c79685c9001e1c445fd82b3194a2fb43578a4f0e463d9c50e84e1134a13142aa868285672d4c60381bd0c7a0e6c5ee87b700763a3469b8a5514ae342449f81130222378c4b2426396a6301c0de863d04560e6c37987a30f1a293c4558a5314aa267468489bb17ba00ec69b8263022604441598965813a25924ddc74b194a151c5f68f530d5e025c4cbc71117f5264e44c811d004a2d4c06481ab132601643838c070c9e0d9c44d8c1904922b945fd8241008a16ec1ad8235073211343798af316662ac418b88a50c6e265c7968799141e1d243a08adb15be307c6088f67016a2fb433c86af0a9a17fc52784c714022f2c660846903ea2edc1a484031f41265e44c87071136306445287890f761f1433c8adf15b6283c3088f529327226401280c9046a0e6422686f31136306408e8b53062e0cac3d0879f11221d2c3d18a0f0136040468c863706da2dbc1b9839f17961f145ee8e8d0076294c52b899d127e1264397896597ba2d4c7468a551442342431e8b33156222946038679037a293c2fb81130b1205ac74d45d7979618f45b78c110f461bcc5998ab116a622945ee803b1d1a294c52a8a57057e3424510893f0e5e301c38d8679037a40f4527867b0bee044c2c4816b14290e660d585c905ea096e005800f141d08d606488991136009460c82470e9a08d468c8fcd0c6205a43d042359132226c0128c190e9a091c064811d16a60c5c5b78161046a2f74328803b04b613ec28a86250c6218ac1b8836d0356003417681f303ea085c1a18c11073228bc4f6852d098e135c86f43998ec2326426390de84b71d3412387a102d23b6c0d48414846b2264012889b183214343e28e1882d317240d582f5001905863d187b71c3214345ee40c99132226c0128c19023a096c7fa85150a1a2f740b485d716de1edc0128899113630647fa850d17ba04745a9825b0a2a05a42eb8b6f00761d3412381d91f7e2f2c1cc865109f611345998ab1062e22744558a4d14a6295c4c6899d13d624fc064852d0a5e1264074858706da25940c3847d176e08d40f9828307be0f5c0508161137508d632888ab14a6267401d81d911322bcc59981f5042e34dc1328c1105b208d426b899717da01cc66685d1180d25962638899113630643a6850d17ba1454452800d05da07cc10b82130686304426b8bed0bca333430e8a931249175e3a682470742346410781a71c560b9c8e940c9873219444558a57127e29546848a5313d626745798b3315620cac01d8d0b0a5a14bc08880b5098e161c0db81bd180e12646e7893312c6032405d8ebd17d9032663184c9019112668b582ff04c905a644c811d004a2d4c12d889b18323fd428a8fbf17960e642868bdd0ca2144c27d844d15e62ccc5588317113a2294507809b020217c468c863516de1edc01d88ab149a294c52a8a57131a26744f58d09144224fc296852f098e161c0b48bed0cf2135c264871d18223a8415c81db1a16044405a80b3025a068c1f98efd176e0b541ec84070932373c4c98fa2857306dc80941db8076175c24d826313920ae40ed45d785fe373c029896513f603bc03885d682d300ec2f88af316662ac432980d5180e18740de90950ba21ab408881130e46127417f82fd032605a44ab4ff584b6226444d80251832488491f8a0f0bde3fd291fc899004a226c60c82470e9a3864918c8770f41488608085f10c753fd631d81a71a513efe2398fbe999b17946664fbf80b20c5c1cf84711c560db27dec00d1df934a60808367082a0a4691287a084b7226444d802518320c5c12d82911a52040491288970202489408185ef141e091c6efc4150f4134a676d863b11bb17c42f78a0e85230c5c289829106e23b6c3ca8a0f0be2225a148c317020218bc912889684b7226408e802516a6226c60c8317111a096c14888dd0f2e10541b848dd8c76105642e885f1c550a4644c8025023a2d4c44d8c1911163f345b7831705220dc43d0879b01d213ec314850d17ba00ec32887a3111a) (q (ReplayFast.packedGroup 6 0x6445e5838d15e6226c60c8ab10c6e18d428a85130a1a40045ee816d06da0dc422681ab02d206dc4d989ad135e31c44a089d3149a26ec4558e8d0c8a192c5a98bed180e46245fd89c9019e283c0ec874d001a1e6c23d82ed176e07cc20281f507b2127409a818902721eec0e08c11130a00fc63149c9928a2bf40d78c25083612724ddc7a30f621e6c3a08c10836f226406486351136306431b8513200205b41b881ab089a0db42868bdd0a2a00945c4819117960e3445282911dfa283c23d82e7036e2edc4e1898d080a375c68289d3066607d424e80b5035e25145a98047079e3a343d1827a928b0eb4024812285231d34006847b05da2edc7d781f2836f1134005847b176e10141998c4507b105b644c889b1832032431b850d17ba144c8008635004a2e240c88bcb071a22941248241048e310c6618b6f141e06ac0d28c070f6e026c1b580b30c9622ac1e780b5149a033c65b89af02da2fb2064c02511322e240c88bcb071a226c60c88a50c7a0a44289850d0c5218948008bdd036e2dbc3db88ab149a26bc4a28249048e310c3ca878f141e26ec1b583cf0cb2388c0a58bb71efe03246eb49bb8a2640041cc81a3176e3ecc05949458c7a2e245e5838d0a1a2f745b787b7115629344d785132002189431488a506da0dc41e783990cb22edc7bf8dd7182211260fa89c8836f226444d8c19052214345ee851320021894314863d004a2e240c88bcb071a2ccc5588251048248341b883ad089a2d4c1cc8bb7080a112424d9063093a301c0db865317da030c19989ad136a250466283d70c020ab416b84d3232d1126202838d1132226c60c89d513a626c4682898d1bae0ccc45583d907ae07d405a87b1025a0a0c60880b30e8207cc50743998a2a3b5423d847d24650a460128899171206445e5889b18320a4407480fb0202189c5a9922507322dbc1208234873318f41c6889907322f743db803b1156342c52a80c31a122fb40888653037a301a1ccc63d071a226444d8c191cfa196c5f68c07018629dc4b88d09196e26bc52a86011b3e38e445584c708923042148c63d004a22645c4819117960e3444d8c190c760a44608839917ba198c6528b5317da26ec5b78f67128926ee3e68a4a873322641488c110c7618f444d8c1913762dbc3e38a4a82d305a41cc4a4b848238643cf8c5307320dc24ddc02511322e240c88bcb071a1ec44558a4d135e34344528251040a3dfc52b8c99176e08ac5f6831f19b20f3c1b64291913218ec379863d004a2e240c88bcb071a226c60c87550e82265c5b782911ffe336432f8bdd17da301c3db88ab149a292c52a8cb719c226bc4d28a2116623f8459287bb1aba34d43cc8c1f108a26ec61bcdcd0f3926ee5588b3312a228fc6e7897b0de62bcc0c3871117f61abc6d790150d0a20847c3813a8523226444d8c190c7600940c888a50521265e3a08c36853f1f043ce42918e821eec3ce8e190f3209241208cc307320f3c6a78a0f1f52138427386788323009444c8b8911363064452829f052208ac1248241048e2dbc1c88997137636f46ae8d350f32015c44b8ec9020611cc5a986370c760dac31e8cc3034a1c446038dd31f52064433c84e70c2202cc507419197f62e2465284e117da283c35780b31f9206440fa806102fe3f6476988351195374e012889917122dbc1c8889b183230447b38a5711562f745268ca5135e367c5f64dbd9132226c60c829104822dbc115829f0f461f143dd8bdd1822295c31e86510c6e03ec5a94a57804a22645c48205072222ac69b8a4d16a6343407d8cd919322fb24ddc02511322e2444d8c19052209045b78391048e0a7c3a4874b0e82307c5078c111ece040410286370c7a22ac5268d0d01d626ea4cbc89911363064148824116de091c124829f004a2e24449831f20020d945db86370c7618f46618c0714ae35746de899700ad295e1c88899113630643d187bb1156304452689af14ad36f644c8b6f1b7a3d9c3db8fa909c22f726dec89917122dbc1c888ab149a32dc4d78a5718223ea426384e71ba62fb252bcae9137724746124291853e226444d8c190522224c918879c85230a7c44c889b183210ec69089bb04b611c442f8a5705220dc24ddc8991136306414f843b1a4226ec42e87a10e9601fc25490d29a431d343d0885d10be003221dc10308e60dc214fc89915e62ccc0128b891136306455885150a2614348008bdd199a36f45b783910f6e10ec4dd837121a60ea407481031926283c5a98415061a07646c986511d1a0bdc3dd8d0b149a0a7c60880b91a1a26bc60f8205007e20bc3af892f23c9333628a847308e23ef221dc899113630642868bdd0f6e00945c483910a26400427d822b0492310c3ca878f1d922d4c3288e8d007634dc52981f5040a27ac608900d0a590cd66088a4d09ae438a0b6caf3166617fc300833506661af40b686af005230945fd8c110e8210ea56fc5130f41295e191824908e2434a50ac46907f527263a087bb192126ee1b68369020611c469485151c5514be12083a70f8e14ba4c9c7c50f39185e65285fb82024892297cdeb1b7912663e082b384223242131c2410e96144c11ac7c70f39076e73e86550b763cba08ec4c709ce30441028d2104c103260fa8c911821009644d8899062e04740128b5318320324379823511ba098c27d85150c4a) (ReplayFast.packedGroup 6 0x1414023831f175e1ab41ab89c8939f186c73c80de939321dc43e8903139209ea1abc8f916960e4c18f8baf111e08f41ab8f7911fe21dc43e89030502272660b81f500b523e607d8fb7075a3de43abc23d06dd14963e6850718a50b5e0c882d7019111262f288ab0eba18f47244359916e225a16bc24105ae1d3415642d784820b5c08e816d090a3bf487a84851dfa06dc436823511fa003c31d85e5002d0b5e120889306460c8414887a110de0c841918895112609043d08c5310da08d43d18cd3195a340c31d8637148e273c03d80170de61c2432c8d7d099a434491c8df8838304740b6848511f211220c8c0c9004a226c45285f703822e041ac824105ae14943a6819102d9149606480250382226c5c082410559112677e87a085af00940e080c911362e0412084488383032401281c106e60e341c982d70482149459f80fb06da35b428990748a4b09043d584751b22353c1908d6d0a260ca216bc1c1071a032444d922c8383032444d81c105ae03ec5a58645182e14945ff91b12459149644d80c903820b5c07d8b4b0c9203a40818a4b0c8a305c4e480c30202244c5e1841b066637144da89af101e33146848a4d0bfe18048b7810f11561ab4263875717e61e8c2928c090bda1a845ea877d0cb6084431984bd0065272646188c113922eba525c0c30e121c5c3878bff12ee2fcc11e86af0bfe3f2450381f512f229dc0878bc300720e9c33ec30904ed191648180c885af226c0e080c90cfa18ac26982d72455134e9108719036d0b5e44d81c10192134c5ea86450cfa292c5ff86bd0be20c8c00985f7114a145c2d587170b8e18d49098679175e473c2088e69089a11d45318a5d14d22f0c50089b1128224fc8bf8fe322da0f5c7f2849b05ae3162525c5f100261c2491086350a2e2ad432f85c7169624149098c17175e44c45f988c10e6a1a8233ec89b0382134c5ea86450bee0324452867d0102121c38c89bb13c248f42f784bf156a12d431a8a5714960dac8e78269074e09c45a586791786030c4828c1708363714199880f135e1df45268c090f6222aa525c89b01921914447831f175e292c5ff922b0c8a226c35e805b1cd207d45318a011a0a17f445584d70f461de46044a4b920a197c39a8c1714962d2a52bc7190c6a02044dd923d156a121c2fb811d06de223c18f83ad175e2d2c33c89050e6a305c525d133139344c45f949bb864208e408e467d8382134c064890f0cf9264e1088c08930b243c064467d913617dc06488a517fe19f44f085ef12ca121411e8b0106de2f0c1d68b4b0cf218d4379870f1b761abc5f94965801e143c681467d864208e4669837106da2f0c226847f075a2ebc7f58b4a89a7226c0e080c909a619f44f083210472334c08e837106da2f0c23f8485075a2ebc0068b4b080a1c5c284864901860ccc31c8cad136a196c5f98cc51f3e2ffa33ec89b038203242f8862b0cfa1c6431a865b17fe121c44d81c101920c8c8e78d4f16960e9c5e191b1245519f60058509036d18ae1918485047a434a269c89b019217bc28286370c76340c65686630cb61bcc5808bf316962ffc5e186af1b7507060648359038112a643691e086b31f34120850d19423864629879f112205b411a83588323121c24289431dfa06dc44981908893224c156433581ee0dba156c85b1ab1070606481c104820c8408e89430e9a2c720e0c1c1064635b4148c513006d08d6081873c838309042fb80c9114a04740b684851dfa06dc0c88234836f488438b800a83231d2c4488241023a05b42428efd244a2a6c1b6863b075a1c2433c416d823a0dc4869873d244a2b7c01941618c9219145a0411d890e2a9a064c025113622645588c1917122ccc57980c9112a17942f688dd17da2fec0ec8247023a0db41b88373089a05b4315850d199a0e645ee8bcb176e1914202816116de0eb45a980c3066626b44da89af1282262c66289d307ae0f642ff860109360ab433e867f0992428a0b0c02511322e2444d8c19019223741238895023a0dc40b68ccd179618ac1cc8bb7080a14345ee836d06e617945f685ef02c238cc6088bed17ba19144558a4d135e11246eb416d9132226c60c80c911ba091c44a811d06da0dcc1b881d90bda2fec2f28bed11222bcc599802517122ac43ce87a10f4605a431c863d02da2d4c33183a9075a197c5ee8bcb16de301c35788ab149a32dc4d785fd202a2cc47f084d322ed05b644c811d1136306406488dd048e22541b888910f4205a431c863d0f3a1e8c1b683730bca2fb40128b89018605b45ee8191132e0cd44554191914a041c44c811d1136306406488dd048e22541b8802506da12a41e7416d9132226c60c80c911ba091c4488992823b226444d8c190192237412381030c5e3482064c02511322e2444d8c1903222f2c1c680c902da03ec081810116a648940db822b049209041238c4300ae2dbc50786330b921c343838f2d1ea61bcc5fd8c070f46293c4b286af17ba2fb401d811c836f226444d8c19036e2f7428681c0836f05b444c889b1832040491280fb16a6040c0648025171206445e588a50ca206dc0e085150a2638ac8008369163a0f3a0e0c899113630640b68101244a040c6ef41b782024894081838d06c60d746f587a3115629344d781b70c6605a43d041b78a2a144c1488a0e82db032401288991712))) (q (ReplayFast.packedGroup 6 0x2d2c5e18905182e106c6d78a6313620ccc83d80b51d862f920cac89b032a26145ff4195913603240ca86f90dea06c4916889b0192064416b8025170201045b3839116462b8c550841b1b5e298c5348a011362341449f8b31066222ac0fb825909462aec0dd8b4b1f6e0ca45f282d520d106c644d922b0191065644d819105ae00945c080c904e22d2c4818c17032a28740d845218caa441a138c2711136064416b8025170201045b3839116462b8c55080c91f6e2f9419488ab149a295465b89af134a065451085ff202a17f43428683182e1c8c390815f0b0e04b40c484af120e2f0c8fa8b31203e373c4bd813a865303ec5b387a30f6e1e945ea866319fe18e47da85050a12224444a85f113c225dc08e848703c223fc439877685af18f4327920520a509c60c8802511362e040208b670722032424282d7141a26945008d05143a09c45a580fb1f6e2f9432085fd11561c842908bd50cc6218c67f88fe85af121416a86850d0604b416b8baf20ba04dc194855790c623fa194c8b7117e305c609805b0abe156c1008c5885af121418f88c322aa484a0c8c02511362e040208b670722032437987090e321c5c3878bff12ee2fcc16a84850c8a305c358819513a628741388b4b01f60b5c5e1841b1b5e298c52e89b113162cc419983310d0a1a0c04f815f03ee04b41948baf063e230c0c8840086532c8c5718aa11fca0ca42ae8557203d0ca65918ae31542256462c8559125d0b5e07d86b105aa2c8c5718aa1170248441d48baf1f4e353c82784111cd2016c1948a6314ba07dc25689b113160ccc342868320ba027c09b901f125e155c4ac42718c9e06c639181bd2459065667089a511aa39a43428403175e04b4680419185d60dc2020c0c9004a226c128819105ae2e045508b2317ca179413881950de61c2438c87170e1e2ffc4bb8bf305aa121411e862b13c20c848e7899506d20dc45a58bc306e603a4313864f037a06c460b835903e23db45d7840500821ab430c80b50666345c086404191362ebc0de864f246a04dc02041b188361ac462288d4832b09c444d819105ae2f942f28025170203247db81b1032a2f5432a8afd0c6618d4081810112ee3bbc4f08321132a2f0c47c8c170836218c47f88bf139e304c263853909da14dc60488111262298c4b9876303ea0c2c13d48f9916e0d6447f89cf03ce0ba429c853704f50656138889b05ae032428c81950106020408189bb0a2e48f20cac89b05ae06445f28fb70a322d2c3288271019223e428b897724420b5411e89e10642265448182d7113606445f28fb716963a1c3298bff178606f42f2863b244206c40128b810726032460b8a57118623045d78bf30d6247b40208195211123e6064890f11360b5c5ff80c911f22ebc430921291f30b5c44d80c9036200945c0819117ca3edc5a582510b5619441c9889b16462a8443089031dda305c5f9891108221ac46558bc300b6298c5338a69188a06f48f689b1144224fc37c84511bba1ca46f185d318b106c6012889b05ae2e040c88be51f6e2d2c1c985e504a20324226847f090a11d42438baf12ee2f0c2028afd17aa19440d8865317fe06f483189d513a627644d88d0519c2263451083311bba22ac1eb81dd11f106c616b889b03222f947db8b4b0bca0324243848512ee2bf45ea8651008e16ac23a8bc308fe2ebc226802517020e4c1388b2315c62a84128863501d204041ae836713c2076452d8bff120a305c0d888ab0f461ec44c9827c94b719442028393037a418c4ea89d313b221c44d88d0519c226345108a5b066222ac1eb88f9855e23e257ec655215523e644d8b2315421ec410589031322305c4a8902918a109c644d819105ae2f940128b81019209c447c844d08fe121423a8baf1ef2340c5e184051f6e3a1c1ae8367071a2d2c31e86530caa2ffc023906313aa26c46828331115607d43d1827c91f309c4256889b03220b5c5f28b2315c62a840128b81019223e45a5839315fa222c45b88c31182305c5d78bf308222c04743863d0ca619545ff8bd50d620d5c655805b1812298c0fa84e71a0a48643bc4b0185ae226c0648afd116e305c0128b8111862ebc20888c117e6223c0c88be511f22d2c5918aa104a21bcc3848f7917fe08f44ca8cab188a2f0a57ec0c911360b5c57e8bc31602241c60b4b0191360b5c0648afd1786244c5ff83a7004a2e040c88be511f22d2c1c980130bca31743878f7917e608f458083090d621eac3138baf139e016c26f81f5008e09da62ec89b01920b5c0c88be504e2004c2f28a5695fb03244818afc988b06f4327839314c6299c53489b1144224fc19983310b12378c05f8dda95fb0b5c44d80c903222f9447c8b4b04e2004c2f280251702305c20d8a570de61c243878bff17e6193c0de922e94af18ec47f8103244d292e11e837086af10443d883931d1a29346868ce1135e24f48678ddd1936430462e4271804a226c16b8b81019206445f2850f139223e45a583930a0a2f5425f84b5002617941ab89cf06b2225c3148653182e230c460836b06e22ffc5d78bf304d209c420887791956302453187b11a0a3a324e4c485090e003a1abc89b05ae223c25a850f002606445f285e5004a032447c89cf0c52189447f83570c3a413406f8179035a369a1abc88f002612d447c89cf0c4a23fc5c08b4b0726) (q (ReplayFast.packedGroup 6 0xe5c1c38b7116ae1f1c0e1879b0f3e222c44888930e9a0a4406680f501660d341a5821902ea0ca448188ff07ca111a194c7090e3218940e981248387009444e839716ae0e345b88495070e22645d091f7047e08ec0e1889111261d2c3ca8a45019a03d4059863b034a48ea0e1c025113a0e5c5ab91f7047608fc3e3838d16e212541c388a9032a2e5c44c8ba110b640443cc8b8f1dfa0a4438c8c7901f217c4066831d12062e2c31a80b3173e102c32c865f029a2e447129229036f135c52f4195913a00948fb88991742216c3a087bb0f361e64289819506e60e341cb8b7116ae409c11d831d1489065601291f70e821eec6ae8899113a2e8442d9049171e2b145818a890652065437987090e321c3c5ca80971726192c16a890311562e7c5268a550d623384510872311a223540da82bd02c90656194802523ee1d043dd8d5d113222745d0885b0f3641245c78903173e065402c88ff1dda230c5c9890f17162e54205864b19c5065601291f7113222745d0885b0e821eec3cc85130f36412424a88a5032a291411d81eb03c206dc5b8907d19221ddc1e68e4b0bca20e432c8c69069d06de0128899113a2e848fb885b20921d043dd879b0f32144c0ca8a45047601240f08c791716240c5cf8329171e1254452832b07921ddc505880f18a2271c53180b51a0a3a3459d80f9038604820cac89d004a47dc44c8ba112062e7c42d8c791716102c04083290e821eec3cc85130f36412400885f101fe092c31a863d036e22ac5b88a4d032a26bc5ca92150666197c5c880c316750ca601291f7113222745d0885b0e821eec3cc85131aba1e6c8248b8f0f6e2d5c58e823b1da2291438c85f101fe18d40db8b71032a097e4878b94836f1eec3a08cbb043a0c746488a0b0c22464a0cac89d004a22645d091f710b61d043dd8d5d163a3b4463c8b8b0e32240c5cf840b0f32144c3cd823b148a06544d88a6311aa346c8b386ad17262e44460814d1b39065644e802511322e848fb885b0e821eec6ae8b1d1da231e45c5871912062e7c20587990a261e6c11d8a450be203fc31a904906620ccc0fa80b5036e23fc0ca89d319c21ddc4078c50836f223c8c98a0a832b113478f8b3b0cb232420c8c741086905b61918321099903263a087bf220d01060d2831f08023c2c16282a6804b032444e8025008206440ca888f114a23c447781b702da09248f8837101f624441e741b78192227401280410322065447788f11182230c45b888f111a222c081811d1db633fc1b5863b04561e3c31e837309f6144c28681b704be2db468f8bb517b622ac5268a53135e27ac1948dd71a6e3f7c5e4432997b62db40fa8205181e3ea464884c71f6e14b401d8b5084bf00940648041032222740ca88b71186230447888ef020633fc31e888f06d60dcc446863b0a1a06dc76d8291023a1e3c445825f14c626c468288ab0652104464d833303ea02d4059813f09b62d743d88a0b16c9136e44587b30f6e282c5e9432996b21edc5d2425f804a03240208191113a065445b88c3118223c4477810319fe18f4447836b06e6223431d850d036e226412f8ec5065236bc4888ba286531adc3588ba719a22eaa12fc025019201040c8889d032a22dc46188c111e223bc0818cff0c7a223c1b58373111a18ec28681b7114a39a4488890f079e3edc71241b796aa2dcc5bd8b8716ee1edc4558a4d19c20ca435b86b116f233445be416d913a009406480410322065447688ef11e2230446188b7111e223444589431dfa05b40db863b0c661e64115803501f618f43d1825f16aa2dcc5bd8b8716720e6c4558a4d19c20ca435b86b116f2194c5be432999ea24445ba425f8082097c1c88fc284bf1e8c31e80c9113a01040c881951182230c45b88ab149a338412f8b3716b22d845b6913108222d7c655865316c5097e064889d0322065448787a30c7a22ac52689af14a626746708d0d095a032446088c3116e06443dd8ff704be2fc45d68bfd1a36303a12fcca7040a0cc413087610ebe097c2c791e513ca0ca459e8ae916a10ca66cf803b09b506560ca87190e2e23dc47982d71b56224c04b42d78e321c5c12c824905ae224c19082910f410b5e124837102da18c458842598646002c12490d2832b0654008922104b212142438efc84b3488419188ff0f2e434a0cac19511fe431c11a8edb052218ec6818895006a0dc20cac485090e23d44a18efd032a01fc3a5896506ce1e820cacc9324650646064889b032a191460b819111820ca45f941919136191460b8195032201040648025114a096448788ff17fe218c43089110d7a25dc5f281031f6e0f3c7c2425983220654356889b0192191460b832917e617b4352812d004a2e0412c8c1305ae233c350804116ce0e44226847f090a11d42438baf178625dc1ec85bf1386263431989b11a0a274c31e83311f5622aa194c6b1121e2ffa16bc5ed0d421a942aa812d05ae23fc42289110fde2f0c51e8a6518a10b5e226847f175e10446f8827193060f6212cc6ad10aa23fc2428487121e25dc5ff86b117e617b462b41b1864201ea0cac0c9113648ac44d80c9245a226c0c881b117fe0b5c0ca8bf30bda00945c0804116ce0e4420d8daf14c629a44d88d05127e0cc445587b704b22f5455d9093169506c6064889b032a2fcc0128b8100822d9c1c891891226) (ReplayFast.packedGroup 6 0x22540f94a53890e121400644939542124c2a3853714a52c064c9861894a71c34743499382e6054a249c99316022a84529877109252c2683691fc8927179c041808509261d1c5848ce38f9e334e0128c15113e308a584c321010a020c0088b09048e225c0f98e1d055201840a986a30b7e170c70d4a538106264c55085e7002a004427980630b2e054c5294b019542179c4c980850106004446087130d4236242b2815302e62c04668c5470c312c0646085e7002a13cc3a38897064224442444aa1802a2c0455085651645325e093812902f20392649cbff175e2f0c5c09063169531ce2f6863298bb10dc622c39f06912ace2a385370c652a8604189931602005400887d109e2018c0a98ab301060044031815315412c8e3e884f0930b26145f14b019326020c008801509ee018c0a9844515422ace38686a695432234529c70d0d45250e46089429327232419289930bce31fc5294a5b913e302252bc7611e8a2e0c1028b6894a71c345294a55876a43b2529c9931192179c3508565002a2bf42794847908e306a4c9c993088a17b452949438e2621844a14a539192293e38686a0949b009461149cd87760d224ddcc1711462e7a4cac74d112d264e3a3832511923baa4c2c6bd17f9258662888d117761af45df49438d42179c27b84f50b3a14dc2e549138b3a13c247cc1a703421002404cc170d6e2fca403c8091116201a479c8c7156523c6102838904c1233e3e88d2a915723142f98e98915317d463941b383661c8c0c9811084b7003412d48a7862646f244ec31922e51ede2f38d891d521aa23d9c067086e483a3d8c20f1ebd0ca643283288c97225c18d831d006d1916449834c853f1d0411d829e8abb17c407f863a89331d0424c45598cb2441226dc65904be036c30c85a315260014266c21906a1112631986350a2a03e47154357939a119a194c8bf11fd097e06d91d883d71d043e0879a838704d47c541958a1a3a0201cc17502ad009644c889d004a2e8401c8911171900e644c889d004a2e848fb885b032a070c12f803903d61bcc384870f086a2e545c9823f05d6240c5ab8b9f065240441ab8b8f08923bd2194c6b1004a22745cb91f70e921e945cd8f6f1be6436452e8b71131613320f5c25f113222740128ba123ee216c19481eb11161d3447f849785e2092a0f5c329113a00948fb88991742240c5cf803904be070c0ca885b20222e3c0f5824b05e20bac47f83571186243c5c58b95227211263258e9283d722740128899174247dc42d9011171e11244818b9f0072097c0e18195172e09140f581e9001a0d5c28a849714c644e44688b8b1186243c5ca86bd197e2e4224bc025113a25cc6828db911562e4431e8e868893009444e832916ae47dc44c8ba112062e7c01c825f038606545cb885b010231e41258b8b0e9a07a48088b8f06ae436489c8b7114c625cc6828db91d1a2e4459d80db08910d5e4078ee11edd0ca644e802523ee22645d08903173e00e412f81c3032a2e5c42d8ac516062a243e3823b09b631e45c5840b0ab217c407f863b0c6a13ec2868795092e18f45c78b7111560ca45268a55167633841ab88d30996203c7b7895b117e41422acc7a505221e6226dc25f004a47dc11d823f0f8e227444c8ba112062e7c01c81c3032a2e5c02b8efd1aba34d444888930f4a2e6c7b7863b0c66028c31e88ab149a343467080eb11a631440fa8403069e2dc201cc25f0386009444e8195172e47dc44c8ba110b61e8c45387b30f622d5c5c7823f0a1a34747878d3511221e945ca8b9b06b22e4421a89030c762e7c07480f501fe466459d805714c606f42ec88710222172c01c84450a9910d638c923a86b339f465287190e2e38aa12fc89d004a22645d084db004a47dc1ac8749113a097c5b881c3032a2e5c44c8ba110b63dbc20d8c511b8a298c05a8973136234145698b570f8e1e7c2868b8f0f6236e42248b9086b32274012825f16e2070c0ca8b9723ee22645d0885b20220ab43cd87a1171e2d5c3d18513040a243c5ca864b1156293468689af19320cc47bf8b91171617947fe841b06b22e7a12fc899113a00945d091f7086a15742ac825e8abb00948fb8435113222745d0885b0386065412f802523ee22743d287a10aba19145c947a58e9a1d2c5224645804a22745cb8899174247dc2868291171e1d3418d87b10c9622ac5268cb719c238145c885e506b23c945cf8f6f1de9157644c889d004a2e848fb88c10bda1574148862b8e9a3ce22acc85b0ab22e4c4608903173e1af45c8855d05221d3418d8cbe8abb1e849128cac886b070c44e802523ee22645d0885b092e1e7c3d187c5171e10d437987090e1e2e545c9864b115629344d284cd0ab31ac426dc903173d133618e80250be222745278685167604b406680f50165125e18e80250be2070c44e8195172e47dc44c8ba10a1a2e3c3d884350de61c2438786310c4a2e545c9864b115629344d28497149e1a1459d812d019a02ca24bc6ad0d5e325c5c84435804a22740ca8b970f62070c44c8ba112062e7c1948b3b0ca23a345268d0d196e338421a8b9109ae17f435e825e886b0c7401285f1113a2e5c44c8ba123ee03547928b9b1ede25846f943298f6200942f8889d01ea18d431e86590cbe22ac5c88b95149a135c24b41c3892a226444e8025174247dc42d8373071a)))) (q (q (ReplayFast.packedGroup 6 0x403459090138f9e3a02806c8c51a6e367478b815300c2449476f8855141e22643e78a1699a3129c4628c9f0ece34dc249900d03562c840078cd09dc317b4770500d894e231464f8767092622ac668c7d119a13c5e46285f51e2e002a67ec1a300f617d43524cd19f5e40342784c9f993e124c2538cfd1ab2179c462901f20d2004c0058d890b92264c6689012a0d3327c24984a719fa35642f390690a8e3b82834c8c5211e1aa40a9806300c2443c15250539c5600dc6565013a11a404c279501f8bce1a84352908f1326334264fc493094e33f42f388c505ea0a5461f908d00fa151c29b86190146327a67ec8c5088a341414a8cfd1d261a8459085c9226a404e032913699fb11144628cfd001e1aa427b8891201b0194152429585ea0a5489b45d7919222a42eb86a09fef002c2e08ff5919217d488f4fdf9192469a7e1ceb10cae028c31b4e53863a394a7dec63b0c66199453d469fa1ae2eba253c4a70f9e1a7a7d9c7bb19a51a7e25387bb0d3d3ebe2cb84b709e13af631a8ebd18e51a7e34f8cd29f573974351469f894e124c3b385ed0d3d3e8e2cb84b716453e7e21b834e8d3f2304387869e9f170f645d94f8581a202ca7bcc3171cfe0db27b6c40507b13d9e091835d02553d7644f8bc298530214244469f912e1a9435080af0bad129e249869f0bce356425388c90f6e05442eb86a1185211ac234846f0e1a3d0e12d88a11da130a634f85e7094e232424987b702a2175c35083ed1ab230a47a1849100fa12ec7a9c5e7112d3d0e2f388c91e4b1c3c3504c29919211ec2f38c29112e12ec32b8a9a98531c3468b45d79d5212dc03f44a78d3e35642f3844d185222ec47187b7080604b44c98175094e42040a98e5d0a8e22b400980af211e13cc3508ecf11ee1cbc247848b010a0bc432c8cc706da0dcc2eb8f0f804a2ecc5e38c03169e0f64825903a8baf2edc60f85d718453a6e18b834c9d133a245b94d29873e2b6a614ce9b185234a4785c9211b713bbe3d08cd29a533a6c614869f1ab2124c2388d291dde11c438686571d013bbe2f38ee18e1a003c0058a9a9a5324846ac85e708e234a46694ebd8202143c01b4d299dfa34a431d4e9b8d3e3564614848f1d7a021424587030bce131c3d18e9b124a3ac43ed87dd0f86264c6a087b71dab18dc07d8ed31bb7376c6124ed39c46227c5b38baf182630245e18bff16960e54408919a9ab3020c6ac4ebd810a3aa4351869f0bce02044c9861918523af423888ad1b713b0e3e38cd29d7b1a7c2f380811326186461486531d3722b44924c2991ee30a2618c3b9069530a634f88c10f6e068c4c985e70d42165c25b8cd109e5293e01990c48d3f1a7c6148c311192111468287db09ea17cc527800e986311146828c310e1a3a060058d17804a40ba618c8c9088a345a614c69f11921114550849305ea0bc4240847b1c921aa40a8807d09761e8468048af915e2e741ba8bc6915f30a4618469f892622bc34f84451a0a3a0467e8e93149d3a062228e809d331c4c3508e938be617d403f4e818bda1aa234fcaa11d02068c68f85470d3e3a4a67ec00f001633f427b4e93911a18ca740c8af088a1a8c2498e809d1b1c340074e8183562234386800f001613d42a38a9a9c971f1466948af888a22bc2498e490d52392c3504993814a264a725c0811a3e23dc3e287db19a539262f985f500f9388e45d88c11d8e375e6128bcb1e9636f46209138915f375c45d888b15420bc417a87a11182223c24987db0fba13e4490891f115e0194685848b06da088c1a480fb1bbe387644f8be516ce30245ea8b8117fe1c7c5a54ddf98222fb45ee8c2518323d2c88d8c069baf222c55082f105ea1e846e9c8c119a536f67a38c249a3f13d427c801319f9150e2a1859d09f1342e0318065088d2a8629b84b509e9124e55084931a16356400684811192179c192847b132a340253ccc1117122e845b78c1917963d2c1bb841b14f134067a68f3e9603228c60c4aa18926342c6ac800d05da0bd402c85e715421d1c3b88edf1a022c0475486a10f9e016400682ed0e8e07cc17a862516220c8447b8dab1a3d35660d581a31b3a1a8c4628ea895432a843a888c51a6d2a8655087db1b7a35646694b018bce00446808b010f6d34064458d00954336f42498ea91ab2020468580150022131c279806302a61edc4458aa119a61e8c6e981f511761e8c4908ddb1bae296a6edc89f182d375e3b08c7114ca227c5d78c131e862f0a6e9c1f511763b1c6088c1f184a03ac4088c7114ca44e45e584711e7d36f617a8dbd0a6e2c426dec4931d5235640408d0b002a0044279806302a61edc35187030f8622ec49284711b7329346d5c0251b4f22845ce4d59918235643a88d369ab3124c4608d0b0bce3aa447b86a09a17124c00a8d0b1ab21d1c3b88da7001a053c0d586a31d5215b45914da7864a0bc46c8c29d03e535b62408483001935666858493002a111427a8d590f8a1f6c0d5800d0902334a6acc8c91a2f17b43504d0b8926342c3e88d169a6f0bd417688049a3f306444d8c229a2f124c6858537002a13dc2228d0500c6345c00682f50fb600345888cd29a2f00440a988f70d45342e00a84f509e21d1c3b880630b2e2a865508d058356068c351c6a3111a1a9a550c00d00b22a841768d01911e07ca550c011001a01640a982ed0d52) (q (ReplayFast.packedGroup 6 0x15cc8ca4305860a0b4a927c31707420d22926c8c10d4a1aa43898ea8a493011c1e58276a433492490c524b87ba0f6416e828ea4931c5446081692319490e20d8ba2a433486442a81691dd9486692181690e1e4862923c3c9024148662f388c12431490e2f69242a48b3e2458d5243918202bc3b387d11f5e13c435480631d46225a91fd23f17212c4604b8b11153149060518032a47f113c5dd523d879a2b6a91dc6bd17fd48e61d9834ca46b200c177880aa46322845cb522d91b6049c1df81d2a457053403d41b1864606c2914c75d188237c290cc8ff240a1a8290ac2190691483e3818e869e4b3c943db84930c3148162e18ea8a3ef223c445821303e647d6162834ea3cb230479287b70c321c544c951e19746116c5c551d38ea2479c76f504f828605348278066a39f18dc44b81010ea200ca8dec6a109261aa2827cfe700f534864c9834e815f17b40574ab386d60da401982431c55124e0d2899284db124c3f183a121c609b41b74493912e1e241b840af9566124c0b48d211c9602ba761c70d0e2218dc6a78e2b209e2a6a057d08f09e613d4031913f1e9239740d280af1d8636e43f1837115cb09245724d2189262acc0b48e4b1a41469e6018b4f0c862fa2690cec30fc636e4690888f0e1a1c44313825906e23b6c01a4d218e1a1c4412c8a9b048e3b6c3188d209b7b304460f8c251b7a31046f9519791422e7a8c9cbb3181a306c5ec8b6b18422f1c5c288111b4146263298d0e95672acc8b985370a8e31ca8b9d08f09e6168c3505133976a11545e44ab3892605a46dc8ab309e6018c84785a30d4639744478e03111e423c27987e300c6168c3518e5d0c761e3c1b844938bda124a846c205170d407e00581529e4b1a8480f80831d51124e2498e438a8e14dc6ac4bb1804a285a249c8c1211e13cc2d18f2488df403446a8df317610f867218b7c82d311bc3e7816922e6476c24988c908de44cc2f984bb211a21e425a83e10c1a3bba1f0c7dd05ce225c67c83e0a2e711bc0b485a3226b1f6c27c513388de05a42d185429ddf179c8fe91330c6d33e618c8cf88a871f3c777446f8a8611bc3dd890319a511be2a187bb02d2168c249846f096e12d446485f3211a21e42738cd30be623242409135001e16ec2ed86ab02ee1bc2846c4bb096e17cc464880b1a6e30fc1f786ab035642322a1c1690a86124c23784b50c1a23242f98d59097645ae5158db8a2ab0a6c405454382d2168c27c87c5092611bc25b84b50a86334c89ac4810906003c38988610b9544ce3868e2a90f306ac43c4d9b912e0c9c1928a9a88df11bc7d9816908de168c72584f299f30c94112446fa2661f4c249847f119205a447e8cf9090644cc3b384ed00921b3423786d703a6184c2d187711a2e0f2409585e70e1e32fc6cd8634a26705a447e85a3220f42bc6acc70f18e5345e18c8d1699f305a48518d82894f069c71543e187d60f841694493894e1f3c2494b21918a005464f8b210356003a47ec60d19f1124e8838493094e1d9c0b488fd1ab141ee836907b1cd123f634788fd236944965d98e691709327e2f98c9e9e2b225c79d831d00f5356624988c5094e1d9c69b81690bda225c64f8d590c1a476c31a81a7015a3c540194c9f918a004c2ba8c9e9ab3363467c8d58a23f1b440334493894e1f3c249910799a61eec25344938e1e124a86fc31b063a2a6a855c2e704ed124e85585f3096e05a400984930d56230486f50f58302060c1a750e387423a6a855d0ab21bf129c671c7bb19c542ae0b484a70ece42ac2f388c110f2183436b84ed0f7631cc46085e7156a32fc75186aaa157129c0b490a38fa2363262ec31718b9424e1d18e9aa11b17240074f15918a0a6400687511e2934a618b8d28a103069c0d1807b064602ca83dc98307ad41b6208840b16e93e067c08eaf178d41a660b889b184140365d68cf517810f962d184f9211e13cc2f386d70d56004c1f24e8d886e0d2a253d00d02d2168c85784a70bce183483486370d223a343ed8921221e3d4c1b1848aa0d340340d5870d00b205a42538e8d0c1a179c2d1901399a642bc31b87c5082a443c3d0500d82d2168c85784a71f47179c30686329d1b23dc7464eef8fb613ca746c8c1094e179c0b48e8d002612dc64f4e8d894e05a430685a309e6356629b8c7299a30c84191807e993f124c35548798106068c75486aa894f05a42d184f9226a360c5508445094e21e40d58e8d0fb60bc417a8eee90f305a42d18aa11b0613e42a385f30c65129e00984930be6230447b86aa892705dc1f2c1a302a505a624984a7118a327c0b487670ee234dc66884e71ab20f947fb807f20250f9646292071b3a0a6c1f28edf10f20b4a668c1690fa233440d58c9f094e23140b487671a6e3ebc83485c92025334664f84a702d23e8c6684d17a14a0d3a0b4d07b1a2e356464f900d20da179c253849302d2151c26f8ff7153505a66ac85e7118a423c83486a90b9205a41f7880b0e92227c4bb507b8e1e4032836cc9f094e120423d805d1a01403668b85e7193e129c4628493115622a43508033006e423c2a386389a2f327c25388c5092611146828ff519a2403483485c9001e13d403f87db1a2d41a646291b5100e22441f786a8a01b0bd461f807c99a3231435086a311220fbc4054c9f993e334427384931ab2129c46287671a6e) (ReplayFast.packedGroup 6 0x168c3568169098e1e8c3e787db0fba1f0c2a190af221e13e402480130c1a1b5c30991db0daa1b3448487111dde317c44b87ad04da0c149328921020a43cc70a43059bb636f4490906d14c6227c4b9894284db28ac149831919f226ec1fe830514f2100c52d88d5214630bc5318b69040a3d6a057c0870b4602bc3878e4b0e1e3eca057c0870c1a02bc27384bb096a1a4434685a31ab21c446dc8637112e0d9480940af810e05a405785a304da2c8c27b426d8d2623f4348868d23b609b48708327153509b619282970801021e13684b70976021c8f98da7096e17cc00a85d70d4612d43e787db21de3bcc68f50ef896a47f27a4c70d0e22003a792c6571ddd3b565ca86bd17213b4e8778c00860b109c18280669b4f021c48a826d096e12ec8f991950e06021c3ed87dd00921f0c3e785f30026131c3d189211b4e13e40318f4921e649343548ddb1a02396c7694da7810e195c043826d0be612dc25d91f30e06465449087c30fba1f3c25a84c70f4647947928ed51e9a369a8f9c8c50ecd465613685f3119212ec0438a2b1a4324243e18f3f0f863d323d6c8c52469021e1368087096e17cc35088bb111e005445585d70d46004c25a87a30f5a46543e38ef3098e054c03082231a4200945d98c21183630345c28811245146566e986a0a2d7223c1d0834a8f5b12dc2f987ac9a4314c46904ef3a4a2333a6ebc8850e7d1eb635088c11f65021e13684b70be6004c779808711761aa482b853111c5021e1368087118212ec25a8dd30e1a1c44007885f0f5a1e82043c70f098e05a41368ef30be612dc82b84bb0ece1aa400985311e9205c47d980870e0624926d3cdd7176d021e04383730f46334c3e38a4d004a2ecc6108c1b181a2dac6d38811073e1d748f98b849c97392c27c4ef38e1e3bca182c29306093bce779826ca27f2e7422d8bc69de7232425d85f322d53bc611e82f6985f2dfc5c390a317052ec61028b6a93c330bc1c0838516b51eb61248db88ecf17cc82b9195246a003a34ec89f17fd09b63b385ed015e23245d88767122a1a74057826d0bda1d9c3d688c91fa61aa40a4854300ca248422547ad8d3a1d9c2f680af119205a44f085d7227e0c943d649e18e1e23247e989e1064a0fe4752c1f1112d1a763b385ed015e232434e8bb18d42165c2a1469d82d202bc34e8bb10ece17b405788c90f9e1f6c84786a907d2201c42a8ea487eb202c1fa8896976305a405788c917621d9c4848ea58ece1f3c05787db211e27867fa87c313c2227c507469d91922c3434e84f49c87224c464869d1d492ec61928ef08ecf1d9c779926c89eb0c9427a47678ece02bc4648ef302d239dc66947679de61d9c6694a57837637824a1cc1714ae30223b3cbb10ece17b40578169249a053c72187df211e250c0068863053a08dc18582f69c871d9c7798e430fc5472660d8c21214630323b3c5ed015e23243b38dad176144fe46486a10d4a165c0a48066976317b405785d71fa63fd45d84ef38bda1eec05788c90f8a45cc847905704da1f1c7fa8bb109e6019411483250e1a3bca846c3251de71d346c88ec3848a0032559d08d16d913d6151840084db02bc4648169063213d413685a30c26476c8528ef31a2d09b627a85e7015e0c64464826d1d862acc2a38611116613cc1a6889700ca079c3ee8222956709b43e184f50bce186406a9105015e23241368ec3063205a43ed908f09e645cc89f870d0a2e2acc53d86369d870c64550426d815e232427a85e7063205a476185470c22472484791731fea49b493c803304da3dca93cc5e711920c644ca4a558632109452a526d8e1e334a931cbc110222f128e4c771223313bc68b4ec3815e232427a85e70c3203547618eeb004a4722775c319112d3b0e27a85e70c3203545d880af119213d42f38169220a186406e80d51d8644642cb86a109d2011c3f190570e1a3baa88cc319214a019c1fc82972232285a775c319041e003414e823706160fe41a082769d87179c18c88c915431d9c44b44f5815e232418c8aa10a8e13d43b38eea95433b0c27a87db154143be35e8be695433b0c27a87c51542334a851cf45188224c2550cec315423562761c7cf1d852ace67b83a524a22aca761c7711fb23b0a6c8cd9100193b0e66987d102d24982057c0af122a02bc3e180af24c648ec93681690fb6150c84780630b463b0c32b85e70c323eac38685170c6e3f0c06f80fb1a013b0e3ed85430fba24842d1806500c6423c6858ec30c2222cc7944ec3a14643bc2f3861901aa3eac388870d0a2e18dc08283a51d85428e44790a2a4ef09241b44e23918a388a93ad241218949ce8d08d0b069149c62f391bd0f6e3aa4937c08313253eae7d58634a4db2424057526b840a016a934cc0916ce2f0c7bf8b80a4cf31043ae5265862e0e9474d889703ce2b6a931c0af24761f6c27a523b8f9e02ba90ccbe52476305a851c8950d52415c75140af815e1eec8518cd2a1bf225486f50a3a43223f40578169214613b4930506d91aa41b45b98daf174549866ac8eed0b8e145a921d06d24862dca92fc0f71c5505b60b68896a4bb2e9422a8bb8a4b7015c715836ea4b3171428b5257815600ca802d005176d333e2f68ccea4ab2ed45d586bd174d494e5d78455178549460d481a10d45486605787bb2432334a8cac8c5232919ae06c866aa32b))) (q (q (ReplayFast.packedGroup 6 0x385c35585990d491da62b98abe8e030ecc74646a7861e12aa0c9c0630b4e1a9a011ccd31646334c3878cd31206009466988c10d1a1c04012802310fe066460d85ab010a064c6698911178e30845d98be9121e300c3e88bd90c7e1f4c5b58b2b15d62aa4460918d089a25b43b48b8492db1af467a8a69127e29744a08a63136228047d9901507123f847f2916d05120a2c807419399a6240c0128cd31182064c34687018e0246342438dbc8e0312148c6419399a621842d580850106009461080231f461f443e98b6b121e24445e38c0317662f6446088e50cf63bb4226876709121ab41a981931f6e2d3c0de8395207a00ec4ea89d910e2288408981110e4606cc04e870101de25b450c4e939182120c03d8e4b8bea4932591c8c11c9506663a18b2282e306640b8901e9b3b05d42234c2f8b321aaa4ddc85510460b4a3b4ccd3118217b46178489152e3a743b48747074619e475e47679b3a44ec0d1899288274a746ce42d38e8634dc40283470ef5008e669870f0046334c46089bb0d1904be4608573025e104c62b42af8ae63eea104c42d2415008e669890319a62444011412f95162c8a011ccd3121e00945d98c21178e102c6068c1516562bac5548cd311821e8c601868d0e1e463443f8877089a121c2428dbd025e2fa416986bd1a2a306c94c91c9102246cc5318a5d09a213645ec8973140225043ef85ff07b22dac04f815f004504be0128cd30d1a2304387918d090e12146de85ab089a17b46018bb318422f1c2058c0d16562bac55487a315fa3edc3f18bd9169e09443b38c1b239224c426a8a6314ba29a44b98941127e03ac1ec83d720c60abc144828b025e08223b3c70f1f6e2d3c24384851b7a21fc043844d10ee22146018bc717661d9c7ad857319e6476c4e9880713260b0c83190e317090b4e16985731d2644dc2a386a0825f263c0974e8b881633844c6913907ae203c823476791821d9c7458d9d209e4a764c9913a9eb721545d98c21178e102c670898d19ea1ab4460870f1dda36742268f5a937711fc8c646938d2626ea94dd13b15b60d3410991da9da73b4c60e4a2da03e003c5164c2f8e1e23040d381a3185e1aaa94cc46f24aa2614769881122722eec8cc8bbe985f14f461747678e9e15d43b3520799360f82728c89102a239444544eef97b63bbc90352978e464a4a565c5f315954a5607a8032a5272efc67a8baa8c9f02f401446498c9e19245f0529182a201fa947c66f0c294a3616682cb04ed4a2e5e1838d17014a262f683171f6a0ad47d3870d0e2201627ddcabf1f7519f68ce91da846f08dc33e417b82f205ec1a55287967a2cfc67a8b50a5071c343889282a50b19bc882520b852e084c90547b38d5606043d9528391920b4c12d8a0f054222a2940c32507fd32ce3b08cb3011137de17683fa8d4f1a846fb86a6a1a3003c868527f9a260c9c44b527d8122023439451bf864246fa93dc82f1882433a93cc6c11036234293ac42d04320c641a451d380fe15e2169c75116460b4c0065045918a00543a7904485a721648e9420d841a0a64169526d8e9e15d455f5261975e33d45e15207974a33d45dc4fbb918a481a6e9c3271ba63eec005523b872a40ea4fbc9f7247549460a790e11de549361938dd2883f117420f524788fa11ec6de523b988e17540da8724a40f476c9035229904e15b42ee84e90da616a28f2c5dd0b51465600288e2a27f03a40864acb8e9e2b2a890c29b00cd3a2e2b685a89c8b0bfc89041698f46131c72281689bcf0b0c6f3441f883e3a2a89ac4d910361d7288fc19902e2073a883c20501d543be08086518a0a00da0b0c161168619445e64fbf9f7e0daa817c0d52275404e3378c329ffb03cc0194c7381ae0d42619c5e7186514f631d853d0c69104e0bb86aa832718f42f68c73082618d455a8f330d421aac3688e5c8317064c0c54fb388220f5a0c5c18b02211da618b85ed1d3a1d143a3876924ea19127d1c76f02d13d6e0968f8a942b0c7c50a4f3da27e308a779d1db1b393bbe7388bda9137120c240800b11353a662bc8ff49c97392c387918c9ce32f3435e8bd09cb33a74346489b8902120c44d494392863a6244dc977113640ba725c47f0d19379623e847b001922a61938de489ef0c640a884f7115138562f986a50d4205242b480669ba7054445490e107f61aac8ed8d1f03061ece2cc86f0876b0ed43d94dbd801640ba6d3c31f1ff9356642c82a11dbd347e367911e99f33cf41104c2f956a18ea54bc00f1c562a5a591c57310ae46d253cc6d31a2d13e691084f8937743848ed430392aa269c181422d83ee08b44a949438ade01fa47ec56f001d151e0328e7089f30c1431d44f78d5616648528e5907fe0bb4153444b859a112a182c7450e8e00ca057c5f3001e053c3554087810e168c18290af015e3e8c18280870b4605a43e284f8860b1eec0b4c30509ee05a404385a309f2151c8578d5919a51eb65e3841b170905a60b48305810e168c27b830488c31184802468f8092491a0b4cdd302d248ec25b80af096a4584669468d804a30544518b9c82d3232405781690f9e463466945d7970636bc5e244f789ee02bc04385a30f9e42bc8fe44f799a6021c30685a3220e021c27384ed02d2334c306926086cb00dc0198638860b1f3c89a426d884e0ff2057c0af010e1a4c34786910d1a) (ReplayFast.packedGroup 6 0x5967c48164a30f0e2c8c3522d8e1e4a0a6e9c1511ba53eae337922c87eb231c1fa4f658bda3eaa0accf6502b148ce191929e8607023c18142d790de0b5a86ece2b24650106040804089ff1ebc27f469386324372097c713025d1a463488692815f232405752718c2649c267ec1ab19f92c863a78b209b230c946c840098c8e002224cc0150931076e28481da928b251409244db8bca136a53bc64314ed45863879160a5130e8c9444769918a1da28f9c74f23e545564639154928723044a144f9912213e27e1c5eb1f85483e329920e9fef3fdc8ac4c9f993e22aa904c2d12411386e3a68e1aa563179457e50b38e8242ca0e6c65f03993d863a38f6080ef17ac03b50098cb24022675c31719d5310e1248c4291e71d44479446187a21182957c495257121063a388409153232445444f5918e13d2457c32b115d354618d8d50a1ab021486a4dbf917a36fa596c74116591cce25b8732804f0b440134dd5877e3752805c08d011e128a415c82b20154aa60da8722a4c30c0424f41999046066292ec09f249543be92e8bd117722ddc7f58b409efb2f445dc8b7720ca2d0277fc6351efa18ea486c6610c6a43bc3194173922a247c0b98eff075624346804eff82e63bfc1d2920b92123402821ccf52302410a8abc8b31b162ed48ab8bea9b17362c4594eff92123bfa88ac5ed0c6a23143a18823112e1ddc05681e506c93bfe0b992af1a02405c44f88b3a5522fb20b9c92102e51a7e83e821d050209f4184824e82e724246ed89092562242434f82a502e622d43328f23008e4b14484920b0d7a22cc5e18c1924a62d2c9529261081606f41ca8a6916ce24fc77f48b3913e0a940b988b50cca3c8c962890924161af431e85ed17962d4c5ee8cf5037a298c534893f1c6a2e8418b8d9d222a222c81388b316de07d43d7839500760dea905d20b17c93bfe24f821d1dfd4b1649082a5116a1994961890925524b148ab8bb4a58b4aa46c5c89f1b154aa65e58b8925523092961cbe51212482a960c21d249d41f610b907ca57f168c3ba52bd850209f4185824ea57720e43ba52b9a5460dfc59c52b7842e324295ad235068e202a88ad1150d4941fe1de907ea56730a447f52ab878a41fa0b9c91f02e54a8e1ba8379167d48fe534893f1c69445635585470b32468c88a86f09f7b2eec91f92a3172105ce484892102e64abc7de92aaa55f0dcc90c92af25493ef60b989211bb6340444f9017074a3ef20b9c17325632ffc955c89f180d05ce49081732556305c5f28bc3170246c45a592afa02e3402955c1731242376c680889f202e3ef65f68e8d97964a9c5c4417392420a940b98c1717ca302490c926114c6280445a863d0cc238145ea417392424aac15288b50cc205cc462924c9b3b03841a5834d1a163a320b9c2a5116a199433085ed1f7a0c5c352889701c219141a5926504323672070c0a502e60382955c2a50d5a151c49091a31bb6340480b92ab20da298c5008d8b113e2fb46038b531f822e22955c3a5116a198495552ad8f5203aa955c317069606040708013244204046a78517193a0bc4041848ea553301c953d1b116a54a965d78c1718322ffc5e19253169649848c0903ca5470dfc81e529f82024312152c023122a0a9294ec89f17113ef62f686a50d422ad47de516d976a2fac6129157980a2d445e48b87208f44cc7f54f398e8e3ce2696c07b00fe01f4516409586360252459c3a5253d22b69208ada8e3f135c5ee43b785920b2c1a742a580461f6c45688c51a5a1c7c01187cf115a242460c88c50fba1f6c152916d208a199470e42a580461f6c45688c522da22b446280230fba1f3c3ed83b705491c7e45688c500461f6c6968023115a1f6c462916d00461f3c484889f18221f6c5ee8bed184a2edc3ee8b6f180e22cc5c484110e3e38cc5a98377202e2e82459c0231212227c5f68c25180e1af43e78bb70fb62f744598bcb208e298c67a504797da301c35e863f1f963042459c023115a1f6c3e787dd076d0a9682288b3054934b632b9044995f135c1a58349016a07d46964acb83c200d2152c5ed118a3cec7948acb156a1aac35081770a8e2a2c2238223195e0a92822c5ed22ae18d2794c3a5208d0ede2f688c5076e3cec8238acb156a1aac35081770a8e2a2c1119045054a00dc0528644959717b44628f3b1c2618ec7de8acb0c9e1a94920856d0a8e1bc40c18f28a08f3cec18b9265112e43143a79240915b008c3ee87cf0fb61e8c82388ad124221fc48f8087253a2ebc5b38c0917fe30646098bd5182e2f0c408840b1b4244e48518b8114d2135c49f8be5213630cc5a5529da08e376c43f80870046247c49088ad208e1f3c3ee87db253a179c30a861b0d5a02d444f8b6f17ba2edc6088c1f1e96301c5e58df3166a298c5c4887118662d4c01d864d072a06f408951a59a1a33848d252a1a4ce466294fd01701514a7601187cf208e1f6c926c89f1bbd482e44f8beca2fb004c082516d8cba17b468791578c662ad432750479212008a327c6a122ae1aaa23cc0c50c9d11de23b84791b7909c62059139089e09c2420c841042a1dea7ddc5c30af13e8e60081bd16993d6e10e90e29853020c6144ebd8106004c2b781530d553a36166817500cd385e5ca8b9116e23f0459d45c78b8e170c262807e96470b1c1544a199182171c8be496d8156)) (q (ReplayFast.packedGroup 6 0x2c444298a8b012e2a640a48e491995499648a854724321f0c464879d0f3200d442f8dcd0be60a9c0a78eeb1e3a0ff2625c5111895496e007800d1c1930de3a5874d1c192c467258e5100ba003c0068037186e2c42926c79d1b9a1e628abc5c30b7e1e621f6c6ab02a20fb48ab8896a45b16fc2a45219923e2c9a69dc8c91a750b1e16388a8a33325cc3ae51578e8a1d1c03f4d3b864e34ea881c31505820b2c1fc508b859e089a82fc04705013bfe95d87750b36019a769c3751b8d394670e814f1c9613d403d4e1d8102020c9634b2792122c9a29fc53f17fd2c9e49080e092ef228c4bb4ae781860cda552caa515ce2c9c4ab4e15953a2b8458f89569c1b00dc019863a9bef19848814dad81f60ec496d8fa69b17123c92d4a4f861608f413f40e181c234020b9c6bd02e64a1a29fc8a3172905ce0de929681c314fc48a80e102e61c4438683a51b16293c6d68df725f6189c45a87db249a2f0c5b38b4b24320e549524df78cca4a226d6c317074a1f3c83e88b50c4e4312527c0e102e61c343888d8b062e17b44628a4f1e51362e3ee8cb50c4e4bf229fc53f1a0119a63ee8ff68a7f038448a86691bb614fc6d646698fba19a229fc53f1b15377e44983709b5b376c0248d8b0cca4bfa334cff722ad03860708d008baf1af42eb43f58e8e36b2073cdf707fd038607086610fb622d448a8669119217b418f8fdf074a47fc1fa80e725da49fc2848505006e37940f883f925e23c7431886a11c2615e42ca8fec81cf0c7c33085ed0e8a1d1c07343f5863e198446485ed182e45d4073c90d1536039c77040e18cd20fd40708d0093e722845c740e18bda232418c889725be0e9490480a903ce4b643a292651bce038496943f5922a19a41fa8bed1796301c5c48d0125be4a9a1facd011bbe0fd448a8fdf13e62e0e44f8be493e719a446485ed13e62f0c5df8bc917722f146ac86bd23662f043a28747148e385472849f38cd223242f68ddb1c3a2e045be8b771706356435e91b316fe1d143a389f31c1a39460a881011dfe1aaa70ec69d2362227c5a543f58cd20fd46ef8e1c9c2b1c44386831f1276039c5234e0d8e221c3418f903901ce27ca6efc66925be34026d8c915184919a6334866125f23402689c81117052a5e0818e2a8f6736c45b846698f661f7446485ed122a19a460c8bed180e30946ef8c1117ba446c4078d13063232d41dd8f3b1fee4b7454b91750c4e011c507922d257a05441a280b29a271f7448a8669184a301c5f68ff71d1919a63348d00988323544698ed31022261254bc8c9063245d42f68f3b112e3944962807d00f62a5a2ebc5d723324b845e04c17864a417a334c7b3122a422c1d7831f0fba17b47ef92dd116a344c97986690c76383473f81f50432083c0198e150d5a227c5f28c0917aa305c60984d7102237cc62087629c1b2454845889f17ca2ffc5e18b4b170246c460b4669875e383433452e191a236bc2eb881116fd422e1d7831f1ac64b823d9c9150f6634027a4c5ed0c6618d4973850925e935666ac8bcd0c862d026acc63f0c9a2d0a1fac8c90bda1d0c84588231f5e35641fa86ab0d523d246c652e3951e1dd27fbc3c51a991ece46485ed063e0ebc7ef8e0d0e8a1d1c96c81510202353c059847d25c63fdc38687b2a60b2eac5f08bbf168e2df42028da8a60740ec59c530197762d0c1bf8b90a1df43bc5d2453f8cc217b407d83b11a9a4bfc29f8636a5f74bec64e52ffa51203ec1d89209192d4bf666392fb80b233da97cc3af22054bde15383fca5eb29ec788c6ab1e221a92334c70d0e22189c02b8668a5e719843148e47097e19a411c807ea5e32a54977c1ed06e14bb62a784bb1bdd3b863868711001a3b82706c31f08f63832073c151119217b496f810108f602cc1fd817f01cd4bae36d8a7d107e4ba610d8776a5cf17b43198635097a29ec35552e58bda18cc55a86a0a5c70c9c080847b08fa015c1b64d6381f6358a970c665202e3e9c23d8ee0a5bf0c7c80b80fb07623e9c3868de521894b76464831f1fbe0ebc8ba875125b2353c0a8810108fa33cc96dc05906d94b66019803506d932be3d38cae939b08744e652d3868a0ffa728c1511122232472892d30d554b5e8cb8c24a5ab379c11182cd11514b4e2b690a49d271c547494ee3906e3b8a968c061043e282a967c7d70776409a527c743074a419c8ba87cf104641f486d8a4e9c3f1dec04387769b4f015c0078e2b1da2369c70f52cda1c20a9a953d2a718494b2e5ee80751741422e3e7906a807b422c01e41b983721c8a334c31f0cd14b266899066937f120c0a784f501021c549638e928fc31f844df52c78aea02ba962c8c90ae6215c8ba8c8d00fd37fe18f836b1bfe0dc28bac74f22e94ae633b8d4a9ba72324040814f0d4a1aac2cc8f1d0a8e1bc41ff81811ba64ae42bc8015054d4ae62ba82a300f541ae3a1906aa05706f48154757875a1d5a94fd02b11a1000e1ba8089066607fc001498f8e86208c69b494d9b9e2534631898f017a0ccc19b838904154a0e2298f6c9bd303146f45233818a17fa6e9c8c91ba53eae0218faaa0f70cac83d4159802205620e0c88b0381482600892329dc31c4477042d7890a0b5a020c1ab008138564648e149c97232472544db8772136a8b0c8c122c147ce2ba91f2a1a7009c9044f898646434a675c42f19d5) (ReplayFast.packedGroup 6 0x104e2f388ab22e6104a44dc89b11fd1c4e4358573191a1c4a298c5e70d4a413489d41f98b4222220c5c80705822222055c90f1222242401289031842300c5ec870f010e23045e38c9f208a0a945d9863d0cb2102c5a780ab0d5a476c306860f055614c4346818b043e20e43be418b862e06f460d8c21182a2cac5758aa9181a23543d38a6314ce29a48e4897310e2288449f84cb01d61ca439181f50ba2148c1a690e306e62dac251818b0222044c17e81f9013a3122298c1bd1766102c5958aeb15522e14892838b14ce29a46e38a21127e02fc39490631fca17442e99086815724244608087208a19645a785e70d421a9455a812d0c7629ec0d080ab1326489c2988eed089a0d741b1834b170a3e2c8258f1e993f2424043870f193e476c52c868c993f021c2f388c10d421a948ac92e5156a053c32c863b1dae29ea52cc47f14b1323e4398eec986f0c4410c828094b323041a9831f242643844318861029e369a3b3c747042a1dda3abc00d1ee50f9641f806711c60b343bb42c790c6230424088fe855f0c1c978412f890a1d5a043c8c10e1e0b1c19482af193e04bc04387bb1376183488a412f858e24443a485e7025e243c387890306520abc64f8865121223048b983e50d5a1b5c8ed86d31516178c76f8fe71a6e0b0470690dd111237ec243819d0f8e0f248048f81004a30346108b6b176649ac5c243e5865223043b3408786521d242f388c118ae1a943b381a3010e2c42157c8650e921c3c4608259055e31e486e42c78e1e179c163874110b61eec7768d5d0ede2c42163c70f0bce216c77682c701021dbc3e39148858f1c3c163885b1dda230452c83e50da6476c4888903191e24242f3920721ba01642f18d6d23121214173874b186e222478880a5059e0b448ec8e532492464a903c70f1182021428a92c52442474a8c4c6d31ada1d2c3c3857922c135b677680590dae1c3c2f388c10f42144c7888ea3197d2966163885b1dda1c3c2f388c10d42423c3b342c790b62424481870f0bce230412c925118f2437428a863b0c66196452c8a7b22a604143528ef300221ab436982c7259a1f1c9034cc9829a3c42647c70f0bce23048c48cc9241e02ac0d085150a26323c01b92dd1ada3bb2963cbc704e22e723b7c083258d021e3b78086a293230404181a3090e3c4435580150e9612f48a45193804a24448c95207804a481a625c74b1896003a979c74109ce0fd49798896a40f2f6460d8c0d18422dac9738df30f6a481c53142c780fe054435585b70b7e1e7c125831111120b441635251918209641a9921308fe0c7c43692511b4d4bce1938cca9287455c3a68942a5e3178c44452e7983630344088c20a5c308fc0f552df804a300a903c9730ebe00941028b8487c329a44d883e1127e481c5d152dd8c9e15e478880631cb94b6e11f879ea5a706ec24e52cd8632345c21682c307fd4b1e46088ff03463c4435584bd1e594b1643692b2a57b0c844ca51d39ce623f461791d2a52f0c7c3485291890a23fa934c389166d31fe1908c7ea37b106c76947138bce2304389886b0ae60abc355874f252105f6005800f006105e60e9817902fa186274cc5e71d3130ce067861a8cfb19c42f3910501b60ef433e8671077a30cc04388b49d3346f430c43e194c629a44d8893f1d320f82911d08f100e423c3b5880c9e3b49a45d74f098ed6021a74cc41b06610f8e3e183e29d270c7444b486990d23c2269dcc911f52088403284f0948f09041d78deb1db928d69118ada944721a440647158d561a840bb8ebc8983053c24187150102020c4648e931ba617cc18c86a50982151c97b49e3921202ba1f1c85b23bd05ee0bd81d284b3120486340af919248640578e4b0e961d343a48259029e06ac944425992424af41f189152432392c44980af0e1a36b44f1800b08f609624f1c74d0e9648945118035002e01f45238a3513c632748d8903887c7248495e891524321f0c72587490e9a1d2c4498891015e23241f18151252e021442f80e71d323c743cf80591a753c76318862501660d0445a4e999c923c7474c41178e822244286866125da18dc45a811700890f8e3a6874b07c61e9295ec703015d4a9653e8f1ca52f12446e94d3b85d634ea944c08100f60c9c6e9527f9b260032725c0af24321f0c78d8e4b1b261c440065265901e3f62725d219015e1c443e18f1b1622392c665800b229634ea725c7c31e36004c7254f1b8b8a17243cc4e4b852249326e9d2cd08010ba617482e50f3502be48f80ae999f0a6c4148804815f232490c8915015e22443a68749199e05448ac8a510d56151c04285651c95333e4488c3694a323240a88a5122b102be90c87c31aba333c0578915064a48643e18b1108da17b46e944c19e3a1304724c0631e35333e90c87c311923924667885d22ae1e6435585112521333e48a80af24321f0c588846d034e053c4648dd30d560c9c03d84bd199d392e37882a7030622a2617c5c30b7e386a14bc29707fd29466178a509ba723247758dd29c9317cc2fa8cca9623493402c8c830f3502be46492190f86245472585ed186e35740578a99864a2652057c921122a392c90c87c311922a6466585f31622499425e80af0d56217c0a4879b0de20b942d3859f1111332e01a80370f392c4646486a10d4a053c92684bd006d2a6672588c91ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af4836417198062f6461092e709ae4a8460d4153804a2f1a043c025176500c63e692da8047243c488817d23b600c442a86d715163f9c460926d0e1e021c91485e70046062c03d904f063a035405981a711fd008e0be91db0062215436b8a8b1fce230493686ad02a61c3c48480870046240c0b8818b00f6009447f844d033a121c73a8f190cde033c7d5418b8062242404380230e1e054c0be885523b61b5c545818b1fce230493685e7001638320c5c5d90ae6062a0b8c855120624244608713137e05c20bec5e70062315c0a988c10e1e21546b68f17115600348294171a3be226a0a9c03111821c3c42a92911212021c011868d00ef020404283290e922c42018c91100ee1c3c48480870046179c460817d0dae476c369815309da137c309803102e20c5c74e8f75076e0b1c42d920510c21d4c3278a5325dd0b1e04385e711824a4447f888910f2176451641718e1e3d24387807702fa1b5c8ed86d3010e054c26f86130062179c46082c7240a218c43086ab0c9e05c446d853922c10b1e387807702fa1b5c8ed86d3010e054c26f861300622304959870f00ee05f436b91db0da6021c0a984df0c2600c448480230bce2304163887911fd0b1e2f384df25ba3c4430986d323b61b5c0e98ea3145a236c7ba83070a8a2222018c0871212230418c90a514b2345c966858d06960864109815103a60f34018803311b5054e0be91db0dae01dc48480870046054c547904a82a70b1c043807702fa1b4c36b870f1212008c2f388c10a62054c431900882a70c5c36986d7010e179c460929111fe121c5168153259203542548c3306b64a6a0a9c6d70bce3af42ec90130da6476c73981531a5a3b5c1f082130a9a183c87180448a63021c03b901311f90b1e0438077202605f48ed870f14b23d220bec5e7010e1c3c46086a10eae421404340779222021c0be84e909be13b438789031212179c460853124e201dc42d920510c6218435086ab0c9e05c436b901f20f60b1c43c8d2d0ede23f40d8823906e11dbe02188da80ef14c448489030e1e23043b786ad00ee3cc447f407782fa1dbc30686d7118214c4938808709d2137c276870f1212008c48185e711fe21e40e98943090a3d9c51685390a8a010c66885cb20f61a5c25491d306ce01da4a1c5e718524b74778476f82fa2304043870f0bce1a843abcafd1d5114c6043817d09be1c3c48485e7118214c4902886310c21a843558a5123b6053c52c87568a63021c0be89090e1e484c29886d70c2625b43b78ef11e911dbe04385e71dda120457e8e2a8a631c3c909808702fa242401185e711821a848ac8ea912861a320bec91102f90b1e6648a2c82fb1dbc29886d30dae05f4163870f010e179c46088fd1f0223fc804c861145a19546db4f8182fa14c4356876f1212240c798c44d004a3c666018b85176630845e38b4f224a46048314c33848212a247ec70f1e911dbe29886d323b61b5c0be870f1212021c01185e711821dbc5478767257630cc3a28d2c8edf1c3c7db80870cde05f4484802312061dbc42d907b008621ec2a9476f810e05f4163870f1212008c48185e7118223f43b7907b210e3bb40d18d819dae1aaa47ec8c11b0105f6387817d23b6296447e8f4882fb021c460890900461c3c163865502f923f63878909010e008c2f388c10cde3c6447e814f12da1aac76b887b0a913c66528815107c21aaa47ec70f1182021c4848023058e19bc0be91db14b2179c47e496d9182120c47f48fd95fa003c3ab417d8bce1a843529159029e23f41f0800d0af200dc0be85dd1e610f862ec922c858f2424481870f010e008c2f388c1010a020443189110a621ab436b91db058e4a4485f801312da3c4409689931de240245478f190efa07d410d8f8120d241b41f08a629e93021c46086551e913bc60e9866f1de142fe16385310da61b5c04080850e1e242404380230bce2304739857909863bfc48480870046218c04285310da6020438788c10bce0b1c73985790dae054c76b8f2d25222444481907b210e041465650878cde42fa163c70f058d14c63878087118214c283dc02525ce41ea011c7c5004541ee5c28bb3181a2f1c60a8b3516d5412e10f877ca01300945d98c2125ce4b1a121c48504860c841b84fab824a236c02183c89de33eac1e4812486170c2c7784ded97562cf46f68ba29eeb009c8e24c338cde30ca7b9c0830ae639ca615c8af18562e127abc7d923dd292e2428a4a9e331efc3a092ba9daf16fc25e8f10993f0efc78c45318bce4a3c2984715842e3dd22c6c8c10906053c87045878e82249a165c3190d210abe2c685870e4102ae28384c4810f243c0558855010e1c3c64f82a511820abc3a1882303321684402877711120b8c1a342af92120094055870f1206308442a8c9f1766021c15285e71182303415780831ada0b2c35686d723b61b4c5c291251516178c5318889136224441888bc708273dfc5b542af92120094055870f1206308442a8c9f1766021c15288c108261ab436b91db0da62a2c15785730e2a201c5c2828312222c64226907a855f0abc6de441381561c3c64f88c10825394e4df8dbc8597179c0418d6d0dae476c3698a8b1fce178c44482c105960b246308e5300f51c567f385e7010a15cc38a807f100e3d5c06a834723e935b645586a10d4a15b40a18a8b209d) (q (ReplayFast.packedGroup 6 0x3c464f81c700860efc09380cd046e194402183bf01e2327c0e38237049e0c2211bc20f046e0032184c043077e03c409380cd01b62a5401a8ca1056a1f7c34f8dee849f17bc31b41cb8e2e18ca078c7df01e104560118cd281e303e433180f1039604542848e2a822b198c0e583091baa083c07a85050c5e18c470640f181e2198c1df804301b6035c08a84ab2482093c282854e89570054107907d1aca00342848dee849f490426e843700ce0c3c12740f18cc60efc02187cd0f6212ac0788e2b0a16072c2a8854f01b649042de84e125da3472078c7cd077e010c3d8866301e2069c0e3807b1e1a141c06b85510a9e167421b86a700cd12ae11f830904fd093e38f827f09560d9c127471f810a0204184827f00b212aa0e5c3bf00863c342a8854f03961674266c437099a019a387c88f11163b741208dea8de30bf422890948c9717dc6bb464981ba0ef433891d5025515961028cc08a8f18d407c88da83d701dc87e921880ef0f141e083bb0aca0ebc1e08547015e2f2c1dd8b8917422fb41e28b53176e10146d489ad0bda26d466289b92432030c3818d0f189e03a45ee80770c8e08ac30084c706aa07ac3a088730ee9151e1dd8b8917da0ebc5d083c516a6030c1e08bcb17f6151c6038917184a106c35b8ed28acb2454459454797122f2c5a98bed236236c2298c319069642dc06e82cf00cd13de5fd8ec5015e179c06a8eeb15321d2c507402980521802269c495065641b2260c88f0cae3dac8478e9888ef2ecc4e38b8487db1d0444b428d851a1fca1aacbed0e3e3042194c54517d10a961bf8b4e84f31f0486d41938da2347c0b8c21b141505362028fe31299008e4878022823b1d0432540239212008a03bc44f06ea0d52011c70f1206047403b802502e2008c6de814d195a069c32440238bda008c4608083163221ac2b98cf318ae3dcc0a385470de2064c89b414d804a053403b8dbd11821c3c528811c829b01dc0128dbd029a0474601802317d2240c61086bd02e22ecc2f6870f11822e7448888551ada2f1c73b8b2119ea145c53489bf127e38d45a742738186371a0a6c11d004a300c0118be91206308435e817117661c3c460832910ca1d2428a850d089a11dc5ec8bc70c7e33d42058a6314ba28044a083d7050620144118e05181904760128c0300462fa44818c210d7a05c45d980770e1e047450c8eed089a053465691610ade09cc1528911178e296467a840b09a603ec1ae836714d2285c5a78f19127e06f481e849f072a0be45b5820f04f109ce08e8171029a45842b280830bda2444903414d8e1e05c408e8a191dda009460d8c0300462fa44818c210d7a17b403b88c10a1216fc28a904517b21aac60a89110c7a46cc87c8273181904760128c1b02e2008c5f48c030bda01dc38788c11b7a23f4776884507da2e7468a8103195a18d44a18c15054a24446478bc7098230344b685050a6a3c440d8877d029a2b2c08e44c18046240c0128c0317d2308435e8171176633d45338a2114ca28f4205818716562bac2f6870f118246cc6428c8917b20a242aa89bf0d421aac5a78547028606f403387290afe16b441943ed80ee00946de8c0300462fa44818c210d7a05c45d983ed195a03e45a78911178e0fbe91f8cf487db00940b88bb30e1e300c0118be91206308435e85ed118224445e38cf50816113c52e894107b204b46c041718e1e05c490988610e1e01dc0b889030ede24442604199990204720b8c02500ee240c0b883ed0332394a1f6c17112062444260886107da3bb20b8c903004a01dc0b88e5310d615cc6798b19191a05240a883ef1152285a0b8c025181a300c0118be91206308435e85ed00ee1c3c46092e7122213040418c2d0c6618f40b88c151b4a2f642989191002213da0b8c8c10e1e01dc012802317d2240c6068911098230b404185ed1c26312c27b80110e9a46446ae87a302e130b66068c2d0a1230545ec87a702e1130601285ed00ee1c3c01188c1098236f2616c5ed0a2a144c6de889b829e3c42327c839111109ce3878a191dda11d42f6889b185a0a9404180770046230428485bf0a1e16e473986a10d56193c66885471b1a051c54788890efa0c54139826706d930b604185ed0a2a481c2b2916087db17b438788c107da0fd42b784f695fb1d047cb48a99516318227bc0770e1e008c460807f22b2151c15384f7254a22a252cca1918523bb2528c4871ced192642a8eec8c8319245a18641168d28b67028bac939308ec15649bf81f2449a4b6ce471a821dd24a1c5ed0e1e230403b88db22d223f62f688c1034e068c6c08cac91b7002c92d44c1829e130400a8f10913715cc435802311823dcc62b86ab0a8e051c545913690f307a4125486397c22eec5bc906316851dbe1a9847f163239446d34757819a3d6a389c4871392002c96c458d8e9a2b6a161c2c3054d155e12081ea8a8b2f6426b8c0c860f2f846268bfc80ef2424488870f1182155c2428025178e008c4818be91806308435e88c10e1e155c2408bb319ea29744a0840b089a0f64096830700ee1a32183c8c10bda120417882f50102021478883070d1914c6009853080ef1d2403b887f1a6d14e63a090a88a6314148c844a99416086c0334381870230b21f0c40712950c1e009874b0f4217cc25e8e72858f1ef43a0924c83171d243e5886882fb) (ReplayFast.packedGroup 6 0x16bc3e18d3d0cca247c2d783a5122a0c2418b87c31a7a28d4313871115ca0db251ac7c3123e1ab42d78d3d074a0c5c48a830913c624846ce85ed14b2025c35286a3111623148ab8c5f06da091c51a8013038e01949394c5f862e0e9404b87c3189a49fc12381a72199313656d80a314692966387920d0c4e1a922d7c91f012e1f0c49085af121232d448a8ff70cae0c2462585ed13c649546268a592532315e69a8513006d2966534893f114229646034c4d923e16bc48a87c3196a195c6258a7b921229ea625ced5173d31062f383191192225c3d2902f211e3fd22d7c909122a16bc96b4a19911649c250bc74b189516be3568c41189a285c358909d077a1f0c04b8a610b5e3ac42f28f6b01aa037454d8ecb0e9a26548478d5d24fe286446487111ec9313632b8c40989712d487b4c41921230ce48a83ee94332fec46ec8a117250fbe3e18253008a247c04b8921142e0fbc18492d714322f2c5f68b530c8606f46168cf511a22edc40789b9118e1d244298eeb100a0a8c46e4c2d97da298c5338a01144217f439483550b9a390250cc921143223f2590c4fb0a1a2ee401d87b509ae32e250cc7c304a6286454ac8a1167528663e182531d5e247c1848097208606f44508b9110662e4c5c586430e46287467089a511a21a0c4078a19137d0fbe50b87c31242247c12989e3152a4b5c1f78b8b122f22845db40378f8634d43a488c51e763a4c01b43ef922e2f2c5d083ef16a5245e47e8eaf1142245a58ccbbb16862fb49809043174d2a563e1892113c6118450b891f012e094c92a92d70d7a29645dd89d308163384620874910a63a2a53dc8a11849296635e8fbd1685285e48f8a1694a32f84183827f0bf928663a48853118e414250bcc07141f22845ca4a0997c637cc5f349ff971a439c5cf49cf8f6a135c9334461a00a11848f049bf9ede2e7a4dccf4b184925b65f88bf910222fd2496d16f0c02236e5ed84d7181d15765c9845b177913de4398fd8812f025c10b8fd90f861d04505831b21ea21cc65180dd1d61025e04b84f70a263e6a27bc09710e6236a163cb5116da2f2491d8bb483f327fc39140ff95fa217416340978f861d04665831d1aba17c474981f901fe49340058b111b9a1434174914b09ee20d45478823106e03440e38909012e22c4314834b02ea02ca04bc7c3123e03446e68c4304a60c74490909d06e6157453d8631085e232c04b86ad122e228449649438816235a496cc2517963b1c6038b53200a3ee248bcb95171a2e845cf8b3b20862e2a217c42f07ed15762f880b30c6a051c38d44f79112247c2d040ff8be21f0c3a08d5d063a4b3c9688921010203fc18a855d0c0e245c82485a1141107e63e18741199617c4490879b0f3a211442d885f0a1a3bf407f8c9d0c0e245c54784f703f1245e18e813f1f09181e385865d0c6907e63a087c30eea14341298921122a181c0fc909c8c0f03fc18e865711621894278806303ae06b40a58d9c89ef03fc3a085f11d26094c18e92cf089a122c24681ab034622f47258635016618f432e860709ee228460344f7816a0f444508bdd184a2f2c27b8bed16de2d4c01d81bd1d5e45bc02a81128c0f0c245c88ba1173e20cc6ad88ea8abb03fc3cb824b0c0e157246dc7410f861dd442f885d21b612d4007879d049629b40818607835633da1a1c6070c2242020fcd0df0e823f646ae82170686332c46d924d0016143442f82e903f1236e2f880ff20b218d2435c40510d522a68708e0907f520ce5ca86f717250f0632b85e5106602d430c86ad20da04164548a6881bf195c2f280df0c32186c2d184f3002612d462f8105035218ca06fc6570bca0f0437991fd192a028c4e780df096a018c27943c18cae22d41e08373122a245c4968c25180a2d445cf8b87179206f422d88db093924b64a189b114c626d451089150cae22d41b983c1122e24b45588af316662f2c6038c1117ba2d4c5c48ba1083619340de8f1f1f5a1c9c391845908ae174436189550ce6373a496c657116a0f041288f99246223f486788a118a236bc5448b0316762e5440d86c3125a461a4a1c9150cae22d41b983c1016a230447e89150cae22d41b983c1016a23047cc88db0665245e05a89d5136223047cc80b513aa26c4460833311b623f64508b8c91b7106c8cb48c197962e246da8c24906720cc4ea88a113622dc45c68e85171522a649f8833914220ca435cfe91bb120ce5ca8b7116762e348328b8a8fbf1ab47b54297864a0a5a3d8d21500cd1dbe32b85e5216a325238fc5e50c36273c0518013192a496431b4089949a0d4c04486a7233e3cfa044c9b118220f145b783c3179608141d88ba10112106c6d846a7949a28045f6851906aa1a9c48f8c070bfa1af46d846a797da18fc48f8c068d3f03ec64b4651951e1d9c033454f843e019a281c241194113762f2861a895726c46d48bec877f35e417f80bf129506e635981b886cb22542f78acb06910c267128bf9180a1abc5f5427f9ab22f443238b46849f318c20c8dce848b1f2c52342378a6a13c430890f0812f1a8c446888b1b1e051c04b82451995071e8ab857881e31d04691899708e6320a01ac66301e20efc0218127193e03340e3824f006a08dc31c850506c900d60788043077e049c06687df077e010c18985d904fe37542a881e10a0600d2127c0431eee))) (q (ReplayFast.packedGroup 6 0x362a54dc5e515350fbe1f78c1d877605ca5aec3c51a612c8630d85a31d612c6648492d6960319c43f043fd8cb6341a1fbc3fd111e0fda572cbed0d7a309254ec317204d2a5607c80f524fe00ca53cc63103524932528cbdd16ee2ee42fb871d168243bc0578bcf0d5e1bdc6dd4a45818217fa51bc247189924660b983a5186504ae32b83bd0c92036c20381270256246475f417b877a0c5c72d8fa7033a05ea516c7cb062e34642fd8a4693ff1d047f88f9a932b01142a944159ff6404407c84149293265c28982410f821d0488b85571f12332c1908edb1ec22a5a473c3af1e4121262af88490fdd236e2f484e70c3a009c3bd47a58786467c580441f962e008c59944078bca19c4324867d04be44142d186ec858f42b48e04037923e00dc1638909180d0b1e48482c7080e1bcc01b88cd02e60eec1d283730b5e025c3e1892107de2f2c6088b6f0bca06f453086571cfa3a1c64a8bdd1afe13ec074864d007604444b8897519c227ac67a8df30a5a2edc60f84c70e92316c30d4407806e23340b98fdd07760e942d7809712420b1c48483ef179630442f281bd080e28746708cf51be62edc2378c1e880f1c8c392864d0b9a39045ee42cb917e38ba163c173077a00dc4848b52836f01843764037858e05cc1dd83a5119a23941f781b71fba0ef41b9891f0f8624842f28e411cfa14346528ecb0bb221ec3cf81a91f86016438d82cb006d0b1e0b983a5123e283a0dbc173074a247c5078921012e16bc0b983a50776233447283ef036e0b1c1de891f0f4a101c46d88c7083d236e3a685e51dd51e962f5841f08df1d244638eea883f2a544508b8d10662e3c7b781bd0c9a4a7a203c7c302e60eec1d2840708130a4487b440791421e92163c8a10bce2324775874b063226545228c4101aa4b5453c41b782e60eec1d288cd11ca0fbc1de8373123e24840db85e7141e00de01b82c71e8100de2d780970f862484468846f101e34d43a48853006e12f48da42c794d224fc54a88e508c240f447e41b782e60e9449083bd06e616bc48f8a0f152a0b1c32681b70dee2ef48218ba8858f2ee48218ba4836f06dc5338a210e4622840de8b8c836f233446a88a113fd05ce2d7891f012e1f0c490909d1212245431e91b702e606dc20f82c71412094c3308047080e1bdc5a28bbd16322ea2203cbcb16a62edc0de8c2d19e90b1e3e18921012e247c2d7909d121224548db81b7083e094c3308047153a2d7416389b9179630446128b5317ba0d545db894314c629a44b98a01127e1d8c7f78e3503ea02d474d8ba0858f2d743e189210b5e242448a91b7012e06dc48f909d02e6107c1298661008e2a742f686f30dfa1bec5168bc9181e2d445ed88db183a44cc0de88e70812101c51b8a07129224fc1634a378c7a38124a4ca07127e228424f8a51173d101e6ce8bb517b62bbc597863d0806101c6238289069602d430289fd140e28dc4bc88a10fea25245cf85550e1e1aaa204c915062e465a203cbb51792101c2048b51037a2ab4597863d1296174c572872887c310241f04a2d922a06dc5ae87c3124216bc48491b7012e247c84e841f04a619840238a9d0c7a11bc5318a01145a2f047028bb8945b025c48a91b70f8624842d781b716ba11bc5318a011212247c84e841f04a619840238a9d0c7a2c845168ba496bb17b43e18c56964324540db87c31242025c48f85af213a24248db841f04a619840238a9d0c7a33d45318a0116322d247028b409633025c48a91b70f8616bc67a8a69127e298c500840b08aa248448481b7123e427420f82530cc2011c54e863d037a426c71a849f05f22c645cb8e05171d2c666cb8b5d1c0a2d9254ecbbb17da2fac5d38b19168633d422a840b208606f45348395127e2d7c24f8a5184823fca20fcc052526298c50082530cc229420dbc173236e1f0c48a8909213a16bc48f80970632278c1298661191a06dc20f8c04836f18f40db8a0911a2298c4b98a01153a1bdc6bb83550bf92a765ef8bcf17e22d147f784d7016a357c3b14a09984a1bdc5fc41b793721bdc4b64173812e24548db87c3213a18f42d7891f124205cc5f08bbb17d6094c5a181bd0e4628746708cf5141232345d34173812e24543e1909d0c7a16bc48f892118be05cc5fe8d850cc2107c0db9292883f1f0c129891f012e2ff48db909d0b5e32346008df31a4a29420b9c7c31242025c2d7909d121246dc31e81731796094c3308b5306aa07e60de81f882e71f0c4908097123e16bc84e891518be18f46308cb71402287453187230e42234446a85cd101e162c20f900d08de094c69a874910a605cc94385130a2a1884444879b05d2015c4508f1513fe1c3c5908b5a883f1f0c4908097123e16bc84e8915236e317c5008a6311aa0af431e8cb7143a49144fe898b14d6278c1298c8d12da3204341855f1be61f9c5708a9d1782107c4754c8d8f8634d43a488c70c423baa640cfa3178931863e18921012e247c2d7909d122a46dc62f863d04a619842fe8c610632278c64684d717822d246408bf0991b2ee45a08bcf190306f48b78723016a485c50e4c6198c2135c5dc8b4120563bba630cbc1169240ac8064c5f8c7a30145e48c0f04a619845a88bdb037a1c8c572cfcb143d28d68f18e2a8b5f1f0c2d78d3d0cae28d24a4cb5116da30145e4894917b529667b48c24946b) (q (ReplayFast.packedGroup 6 0x282a20ec30915fe2b045428b7516722dec5be8b7916ee2e245c386430dee3b1450f8a1d14023384323841d11a93d2e6408684985b35647e085fd185a2d227a4c40123a20fe2122c89511220912635c2b90d7231ac4b84f4396aa2cfc9348b3896ab2d541c7838b16b52d565ba839516a93cc635b805a997b439465e8da89e332eec5df8fc1167d3c5e6fc888d23ce382278aca530a2a386a6decdbd17d929465288bcc85671d1c1594f13816a3d6a650d2af25462dd2204c23b19410c7618b831d08113c464638d9a82fb2f245dd817d177d3c362af91e89de32cf43268baa9ddf227c5b74eed90e20442771c89f17411c4e529871294b7296c6084ccb99962f7a76bcb7116ae2e4459d8009171d3b4e1df8c469da32de45dd8be116be2e9c5a18d119efe34448324d8796fa2dcc9818b74816702cc03d40fd9b762d2a019c0fd00652f463308b7d16c62f446c38bbf1b422eaa765c3bb06953b165be8e3b16e9171e33087c90a1a41cc2e48d42832301ec006819109c2171a69fc5ed1a7d309e3e88ee296d304b41fb424f96d220445b240198032309c1278338985b30b45a140179172005a639c3b918e53afe6fc91aa9d7b035c81a4ced917233b208ec51302393ab600a8747256d3a8e272877a8fff139403340f381e60c143ff807a9d2f0b2418a4e838e823a0a749c31511113a1618d831d00f53a06430800c9483035c1d1834a9043290441040d181a201ea489c5331225153e2a783489cef1d0c4118f9c9ce71f2c7fb4e5393022712193c32700f539461e2919e84c7098c80085fb075e29322fdc2410f8e3b7490685fb1bd50cd61d683349c5f1f74716c3af19bd0e4e1c9838b184638ae4908bca90b34bcc7d4478d802a0044565878d0eed215e42b8859001924ae6fc83ec833b06740cd8370899f24ac267894a9c270c641ff4e11911a2244706c8050b86202a705c8671e25382644885ef0bda166e402880d0b3615da6fcc5f10bde01ea6fac41b22b537be1d38cfa9bb3231c23d91629bab145478d91fc9b93020c042848e9b7b1abc5fd4c5398a64832295ca1f143a2804670892d0a5645c2248c3ff07f2068c2484605818606f488486049b6b2dec5de8bef1b762d126d3c6d72431034e069807a915722ac8ac807a9b4b44f46e446478c8e45bc2fe917f018202ec8bb4d9d816a0d0483c85fe9b1f231c15192809b171ac48588ef49b0b3b7c87f88069afb17ac2f4807b112213b47ab4d778a0e35b626f85489ad31d2c2898d678c661c1c6a1c63714f218ca443d141110d21d60cd873e8c831ddc3ba821f09de019a14fc0dd0dc21862051c63d1a86058405185f10bde01ec44886410f7e085c14f90490eee011443a85508c8317c42f7807b11221f146f7879d04760112051c1611a8618f431b86330352028c91287c51ab509ae32091a6814718f46a181610c6618dc0d48013014635943e28cf31ab637bc3cf804504de09ac3224d658e821efc6ad4d5f859e088a6adcf1b249901fe3e0807e99df22546774d438a1a05860b08b4f17d2191c5ec47f78e92166c87f87f699971bdc5f04cbb98222ff437b8bf0996345bc35b8df48f6308ec0f9446d88da0fe2380c46d001917ce14887a104fa01622d2c5f50be601ea187c63b0c6a143433c427d83563ab203fc741204d01f603f827d0b4a169c18783b300fa08ec10784cd8f8e32c2187c0d50bd6187203ec07d00fe09f42d2859b076601ec3a585e901561c0406d8345008e1f1c886407d80fe0ecc1a5834901aa083c187807b80f601f2187c3b300fe0d24107834b01aa09f42d2859b0e9617a414884c484fb0ecc7b884370f6101fe1d9889306360c743e38ccb04fa247403f84e70b4a43ac26680db067a356a03fc7c7063a0c6c4498ccb112a0ecc189807f0b36169c055861d01b60cf482f407f923a1f1c13e8cbb21d60c7418d889319960ecc266806701b630dc023850710e61e6203ec07f00fa003213ecd43067a0c6c44a80dd01b603543a483b31996356c13e8067061e0a04023850701561fde3fb87989ab7169426f8067008e359a13ec74910d222542cd8e97098a02ac3cb804704f9350e3a487c71ab621a48d68d428e030ecc1a58701004e169430e4d5b912a17ac2f49239041e332a6a1c70110a63a5a698c5e50c3934b687f8d349547214c0318065104e22242ca8aa29a3f23140a186a89a1f23146b64aa39546343c4034d158e922c72687c9471971341e12087c7197133ce42f8cf29987330c31d4cf390ba0032668c6530c6532e63a490ba95471d244638aa2995b1c5c38c850d00620032651c88d1c21327e1d18fa6993b222c6ae888d1d0e18d407a80f924fe0a42647c85b202132361d09275152636fa640c98b14b931860218fb501f638b40cf8e0a98bf155c4a48241132e320c0d3836d0a2606c262dc7190e2e003262bc7d70aae1d045238873112641d43eb8775096a265c7ae4c41890e00320adc15b03aa0612616c4d716812a6e6a185fe92ef0e941a547ff8ffe1dd249dc1bd0c9a1ca21f1c75123ce2012157c2af0bf9015e3338d68802f20c4471400f8d5e3f22006ce810017002c768800d07c625da006cf4300172484005800d001e005c32b8a9a802f30b46be893b1c56015c64e9039001e00340058017122a247c6fc91b121a130b61d88909001e003400592d9063e) (ReplayFast.packedGroup 6 0x3eca48cc65b1acd24363b380ce920f00cc482c13f016523be32f8fb4915b038c44b486b8be6325a432c0c118d5181632186048eaf03548e7473d9bf2330a389c37510d5188e00a8a168be3307461945eb9d0a22b22f4c38b1be907ae01181ea86430c846b1452582964a220f9c31b03e513e62f38f80890f0c5c520442f8bde35a21bdc319085d0d9660e891881c3008c07043239bf22432182c31f1bb10b2e18b8c9e83a7219416541918bd2406a0aac52501a9038e2f4815481ab0c84071407b81aa01ea0a2c14500f504fe09f807a8297052c03d4101820201ea065c0cb00f5033e067807a819b033403d415182a201ea053c0a700f502c6058807a815b02b403d41558bd601ea052c0a500f5038e191807a8137026c03d401380260552008c01101c5056e0088154812b0c5c07280950e321c5c02c836b1a9e0c144778e9c812b049418b80e50046056c0c881d303ea0d941b58d4f02060c140068dcd1d3a47c490988b7012a121c488890f12120c240128bc7182a2dac5d98b4f17b230846018cf5037a0e543d7803b06f6298a243c161121609fa04ac15b06ca0c5c1b580e51a9e0c1474e88bf024a025403d80230a0a13842628c270af50d96243805883a70c5c73f80a906d6121c91b4191862e087411e8e7f0e260daa0adc125012a0c5c0728083010a056c28484f924420644543821d0499056e0428083024a025418b815b020239fc03d821d0a1e093439e8afc82b7049407286351212243c33c4125862e039464f80fb056a11d4243848508fe259402c8435024248dc092824d0eae01ea092c3170e8e3ce410b8d51116e0d2406b8a8f1a16401a072c891112a17942f88df90bde188c1b6836b04862b2c23a847f14a610d40728cef06ca048456189031a15048628486630c7103966fc88950c460db41b5815b090e17c423f84750472179448280e5121e074c4838121024a198c0244907804600945fb8be9170a2f1c5d98c03169e101465e415b912a188c1b584870be2008c23f836d1bf2090c21a8a5308ea17bc56585e51122018c48383491586358428486390cc634e40ad89030dcd2b0e64884f110fe1dea483c8950c460db41b5847f08ea17c42f78acb02fe0d344818442920b3c8c34f4623804a188c6fc85e501f6025456181030bde17c444a888d169e2fa45c28af117662414487826a920b030c0118bf7120a2f1c4838475184246fc865838f16d52bc6011835308fe2bc47a449058716030c0118bf7080a44c41998c21136a3314872890518052b0e561869e9f9718e431b87190e2e3c5a7e4c6af2551036606c86e109da187a7e1c0c31b493ef61938e9084ff356413f8be09e33349478c4fb9980a2f240de8b509f57036433881229f47113c8f641f3842e07ca6fdcdfb1e6a01ea404c80917c93e765728c069f372314833906100f53bc67788ba49f2f353c8df807a828f051c03d4f89a0fa03441a54327864a0c9a6b0c65b1ac13e16449836d03da4312079c0f3218901f603e8278992f03ec1d88049241205ec64b4f8181b21b5c30c4e67809204ae2f2812a9c9b036c8494e4b81f61dba6d6c8c7145521461be8dac80e301bc03888509b5b106c73347398f923fec08280f581ea4892095c3bd0cca441409587391c9934be69783309aab392c4648dd51b36144c6a14c83802a144c4ff45f3876203ec2f988951aaa37e22f9c3b10cca3ed461d8515052206ac2f988931b590a466a782908be7199461d85151f6a06ac6d68c8306420c8c2f94f77999a11cc3ce8d5b06ce48da7b9c205071e39544cc826085230a443188eda9edf06ac5884f69898e40c27b3c6b11ecb106c6d78d279a4e2b4a7b0c50d022e38646fc81048dd7179c8ed86150c321edc27486ea9eaf036c8854ed780463402762c66d1a95365e32b8cd6994302bc32b81948b8f33cc3cf42278f960ebc113423f99422cec5b8838b171906560ca85c710be217411f45c7815e171c6cb489b97962e244dc8c508b8f02bc0ca85e70b8d09be464889a832b02bc87e87cb0bce3b140ca826f047e0412672c48b035909be285879f04de17d62ec8550847f339444585f500190656762823f03293b160578d97a1fa0ebc7fc8e510f96008c06f87030d9a2c22057d2191ce602ba082c5c71a3902be4908023015e486476285ed1992245448f88b322da041494c4cc98f960ebc3878df7257a011c113d0c31b2e0b2411345f58e2217d4009808319913b1660e9218863b224c18d831c9ccb0ebc87e4db591423b5c5cb4ce58e961d3403d4a858a263cb2220c17f059a0d142204a51816a44ba34fc2b31bf222541d8869f1ac6012234fc6650bca17c41d8869e883b389489e8dae8567247c48485e51a7237e40ec85ed0bde22544468891122a0c24490841d05662efc5a38be117de30146d780c304fe44f2159c1d9122a10741848d5905662eec5a18bed199639945f542b383b2245420e83090c8e0acc5e48b5112c328246dd4647a54e2f2a159c1d9122a107415986f7177a46c45a242b3922a29446ac81d9083a0c246da86471e3230b487290150bfa37a46728daf0f9e0acc6488ab9099229745338f4303ea24bc4c58a2100b625f43428723036a04ea323c9150dce0c244fe8cb71402262c50e8a630d061a14391906d12c223542aa812d035e203c2018b0d030a0ffc2eb81e30f9e)))) (q (q (ReplayFast.packedGroup 6 0xec41d2871e937f195c45a8d3d07621c7a44cc8cd00461e5206fc7dd1b2e19a406f47959372227c397cd99015f233405789bf1ab6181e466802512124b9a250c301094114ee42d8c78886b17142df86a0815f10d428980d50e5e226408183710f2a3b6c6fc836b0a76233455385f315960eac3038b4d174a498c5d780af037a193445883bf1fbe18d44b686f30d62398a44cc72f086a144c06a88cd18860dc45b98cc28e5f10d446685151132003423e872e9133233423d872f9976233401292e715960efc0578ba4886b2e9c466843516e61e7a21acba71c3637e45c58d610e5e2ebc31b863b1132498c4668249086a24942f98acb0cae2d345d291b11759358670d810106ce1d2c3d0472f8c761cbc31b4d4f8e0e1c2c0064cbb975e243c4dc891f19752e2e5d38e1b1bf2233401292e70f862a143cc81011f1e22c431b4b598f8e09043cf4899974e386c466889902022dcc5424899919a2d6423a89b911322e2a1b0c89306c12d665d388cd1a9e0dac1d58b589a9f224c5b987989a2709246ef9054997722649734ba7919a2d6467981030a7614642f98acb05662d345d28607175e02bc1df831f08fa0dac1b883ab0f2e498c31b91b10cae2eb229dc53b174d302e0a583f6954f23345ac453b8f8a143470c853b0206344a29dc8cd0f8a143470c8df90c6e19845ac43978482478c0aa87c51dba48340d3800d19e60b9c52780310a762222127c047114d07de4478aa6829b1c44386800c815f35a446680af072e093c208871d1ac625b43588cab1a5e298c52e801f057608140fb89b11316302c5708b1f102e353c5d6814d0ac21a0c4848cba9a9f353c4848d609a9f02bc1278411119a0e5c6b1896d0d6234bc10287c31a9d358e46680231372228444f89bf1ac635843e18d99981220446094d63892a1c745d680e1236217cc5a64d61919a26e405788a1137e0e5c2088657116a0ec45a690652086275435689b11df23ac2057c8cd07a21f746b189b91242498c6b0896d015e35c632b91f9047d358e6b18d699242498a6b1c8cd004625b46b0c6691ac20e2c5a64d618fba23341e88d61174e19a45a6864d22622eb432b8909116a26e41d7823e9ac31ac420883d10cc2371c6b08bad01861f845a64d61919a24248fd823f1371356e45089b89a9f3024466889f121226e2689ccf3150a0402661c513187b14546614bd7875a2f5a07acbe70c6e18cc07c80f51ab52f9e4488c3d1bf12a56289851515292f5e07d8c53241a144c06a4baf975e2ff25e9c819102238525d7c81118010e5e5ac8921072d2eb65f3881117c52e9e5eb881117a511c6238847300192e8e18b8fbe872f2e8c1b98bad16da2f241cb837d07124b9c4df8ba7170d2eb65d18373049e2ebc5d68bc0975f093c5d1837310222f145d6c39706fa0e2497389bf174a2e9e95c8049174d192606d86710c92247c8854ba7923e05ea5d1cba3049e2d341ca92631746093c5a6839b17152e966898b7e97472db45a8839507362f245c5c92125cd2d365a6881116912dce3e18b59804a4b9a59ecb3d0342056a59ed2570342004a578c6530a2a18ca564c7210e46162c6cc4189831204ea561c5a309e52a366f58368810f0efc0434a87883645c24dbc0c30839245e5168cc889a70ebc62f43bf92422e8c48f8909077e2edc59e88a109a62bc43e1917b1715134e332865d167a0efc4908ba2877f2eac48a8bb5077e2e9c578803723622dca1dfc917151a2c1c5648baf16e62a1c59e892117460e2c5618b59122a2ed4921891f175606f42698a6314ce29a44388a21127e37b478f82fd136e18f433687290e462e942e983bf065d26de4908ba315862d645438b3d175e2dcc1c58af1123e2eac48a8bb52486245c2698a69127e37b417e8f1f14ce28845318871037a01144db8a8d160e2b244848bb708be2eb45d28ef11276381c2e98ed2975b13b481b888121d12b0e48a8af112422e8c5438b3d175e2dcc48b8bb52486247c5d584d314d224fc78f86571cca2eb24dbc91f12422ebc48a8bb5248626dc5b98a87167a2e8c48b8af11756134c534893f1e3e2b0c8fd8bad92121182561cbb515862eb269fc7491f3526de5d78e89150e2dcc59e892117460e2c69f89b7122a2ed492183309a7f29a448a892117462ebc5b989171b5e2ed2543caf1150e2ea61d8919e961302d469781f51ae12a1e5c588a1150d2b2e1d2817294333cec03d4917923e28645c58bab122a2ed43588ba90046245a50ccbab122a2ed43588ba915e216bc3e18acb174e1ab432b8eb11ed617cc58487111dc233cc1248f591972286269cc1e104412b2e2fb8acb0e3a245492a4d2b8f9217b40824cef8e9234fa661c101020649fa435c66510d532f678985fe993f1f546954c9782021dba635ca9d1eb641f41e0c74500f508fe32b866919ae248411f891f078131863798c94986719c445a4ac3974a298c0128bb314021c743aa8c3317521ac45618ebb1de239445d34c33804632845db8d071e812b0e53180251766299c5108a010d623aec5d38e51167a06f45618722984f3a141a74baf922a2ed401b8af1975e242486b4acb923e2eaa561c6f7150f24245db460b8c16085c0714a538e1603e41fe4a41816a02ca50bc3ad0cc63182267c75f0eba07fc26749838e961d34920490d921a019a3d8c88f111608443d849659306) (q (ReplayFast.packedGroup 6 0x13ec2a184c7137e30643b787af01d214b44f78979164238aa634ce6917112c860de8395022126fe1c18543096a035426384fb0bca195c5b78bdd16a600ec48f8c070c9a145448a892115961f0c5e58b89198606f44df8c111afe08142968d4913cd26fe31a86f3184a301c3a08f6f06e209247708a591cc5150e2a185e50cae186c05a8f6b0d5a0e0c5b78bdd16a600ec48f8c070c9a24544908acb184a2f2c7a18b89037a044c90d8dae8a87179432b861b016a3dac356838316de2f745a9803b123e301c3268c19154e1c7c3d783170a86304448a8921184a2f2c0de8395022625c467091a519ea307c1df88c71e51150e3e789be8707179432b83831642150c30d8e790e3e0f043e792e296430e0c32b8cdb012e33f22a1c38309de139c32b8543116a24841e389a1812e34021c1c5e50cae26841c191fd0c6e06a48a98b20870726845b78d7f18222d4c5d0838317ba00ec48f8c8318d23dac3718c2512422f2c4288b89006e3cfa634c4fb180e2f745a9864d098e168c2968eb113de02d46344c8389f6301c5ee8b530c9a1ab47b58eb1098e02d429689ef18d325e408981bd1c55268663485e50cae47f431b81a9134131a66348c8319fb24841e34c838cae427466f90af0e3d31a648a8c25006e340262bc1f51981202e4638dad063e3cd407182a30b86384462b45c3900a202c2e1857698af3924572c3f908fa11ec00644f7923e24844848bcb00ea13dc83f8b8889ef242420d8375180e24545848ae51a5e07d468084f720912c2658486ad14b2179c8374b0988360dd458491bc97a30eec7904bc5a16619b406484ed01c607846bd4bb9876230ca5c5c8930e9a1d2c03d858c96b7179432b8eb11716186a59fc40313992a464488df90f321e6c28a8ec2930b04b405949178e961d3403d48db91863baa44cc8c5063e45d42f388c51b5a41844558151060a1aa46c4800d19fa390a420c7bd19051b063de8f948b5f02d442040118cba195c71285ed164e1ab43e180111972214c69a88db0c4a18a468792368023195c32e8e25164e16bc3308665122e23347ce80110e8222646da40118cba195c7128b270f8616bc3308665122e278c1df8e7100221e6c54288db0d82091c5f08b4716c62df469d838f082238cc4c240118cae197433086650022236c44cc6570cba389444c8b270b5e199448b89e30d8224845e84011922e389459387c310be05345368cf30b5e278c2f686ad119a34ec648801103c2079444b88db033a07dc49081a31a0a110c7d781851dfd236e46688db1f39245e71285ed164e23347ce830311b7228476a46c18cba195c71285ed164e19941818acb0d81210620188da8d831af45af8b43119a3e7471289e3077e2c9c5bc86c1071e24845dd90652336275440789b121723f62360c6bd119a0c244f1898512423b42210c85310090c0e269891685b303440594265a09a22a20b2c0c7043e31a430d834b09ce3a12063c34d10820d42000c0c700024972049c32b11422e3462b8b5b040a17cc0228f43167e2b345488b0b122a1f0c5e4891f177e024c5dd8657213a33245dc87b5007639547b9897113322874115826519720b645e2816524f61b0c3608f8c82cb1934697842103660c0c37d816499933294286855106be21ec3cf4c578be6315c1228cc8997723247a989e2990f452c7d2888892ef3ea43bc877503c221cc74748db862e25da0a9c8db02a61d04630cf5d12122f2a46dc183004e190401287cf178d210644988db1d0920fe549843d107d0f063a383c0907f1b94549883f043e21041a788931d0a2ebe273877a90832a4c10f86e5107e184c3bd884107812e664618400960323242004a5b9ff6198c07c8d650c6519463de8b2d1f5619440674a33804a2e124d0d15322fa13cc30d496581623802253c2f5094d1f7e3e58d228f2b259473444af8e920c7c6d688c700ba038c58682a3185e379400688f91db506563a58100807b24841e18195007a0f1c01b82db97322424771428d898e1f7a01ec19506e600f45c683c316762b145448b0317362e5c303825107762dc4146891f17290a3620d81bd24f631445318a6514d225cc4d890ad147a24fc3ae91cb03fe3c7c6f084a3134e26a416d89a118c6133c2578ddd0519065601e8b970c0e0654324c7dd19bd06565c68b5721b2482c0b98b70807b00f43d18cde807b2e345cb83c31676181c1b9864907762dc40ca8b8f0f4e2e6448f8ca1172a2e4c32681bd0d623bd401e8a6314ce14a44388a2102221c8c0748c60832b0f0c5cb8649121219b45d0860707762dc45c68c5114d224fc28c841b1676247c5ca8f1f113e117422f8251158a2c0c5cd8b97114a2e643dc819514662e4c8a389550abe321a324c3c716ae1ea401b8b988787181c0838649172e0f0c4908b8d0f2a296c1e283bd16ae2bb420d8d2718a1296e8cf8b9916021ea45ab479592422e3495c8107078a0ef45ab90d915d90f0e3248b97020e181c5c7879507860f141de8b8d16ae2bb43da90d88f2b19245c78b970c0e467c5cc87a712422e343348e6716ae43645b846498ce20ec4490919f116a4ae448487dd009219247aa87951786227c5e547958c0e296c33883b1116a1e8c86c8eef16cd181e46686070f292eb61dc8f56974f14146b64ba58e1636da5c5c5a3221d2dce1d190ec969b44ac46a4aa78cae) (ReplayFast.packedGroup 6 0x17c6036806b00d2013c025804d1efe0e2458f8c9b03ea3f641c9459f804a12ae4908b2a87370094595426399c2098c7344393913e3162131c6bd163608b6012891f1655075e145822c832737e47ff4115862e0ad48c28fa6804f008c08a8ba101121ab43ee8027243217c40f5866500462e2448a8c2513c62fb45a980c306f203fa013c02301121f7408a80270bce476c36b86cd0326328442989211ca223144148fe70e922afc3b48a9f24da075c4348897199e1a5c00580ad19c9064e01181151a0105c626f91b90c350456011808904c638bc90c40f39e6a01ea013c023004e045407986510112239c39a8023011224840c98b891fee05c20c9c3af012e31ac90c417181120cac71788b281e71eec07941158046245452640f3804604540798088804f008c6808023073636e43a0802301121f5c0c98023179602243a087d725d6309404b8b890836009c3568c0702e22fb40f58e8d1a5e19dc1c981f5192221cc6bd84b51e590e6e0118f0a82e3476c36b8170870b086c547877c81e71f5c08a40278046009c5c480f3070a00946118a8f1b4e1d04490887317961f7c1ba8ba0870b008c0138b8901e61ab41c28e1f043629f48ed8c25149a0e4e0118bed1c3e07d45c4921913c60efc20884ab14c626c45738e7316a50e160118027171203cc1b98741004a308c79092190ce20e4c5a940f381122dbc1c88c22804f0dcc011859f1aa2226c10f821d14fa02245b78c23070a0e6c2ec87a510822e845a980270676168c3ba888b0e8203ca44dc64506a2009c70f459f86e6008c2cf8c2301122f4439a860f02e62c9a2cfc1810046229444d8217043e08740338b6f0b4e168c1cd85d916a6167c3ba489b83020dcc44d834911262a3c70f489b914a009c70f8741022921061b980230f4a429401384372352191470f47a586e60d2c1a88317043a2e841c28b6e8ca3008c52645d98f7604522d9c7c7022916be18b8c448237038c32a825f210a186c73c804500f6019c282811a8b3f1d1406645658c1620fc8e6454b8df23f222a1c89318f514b652c88d51849060e2d2818302fe347c2ba80b289ef03ec1b88edb049213dc00644ffa4ee497c1b544f78cbe37e45d244dd819e186a255cc69176d0e0e166817f00cd0d5606a88968673206c8899134836704142868e191bf102667e38904811302240d98339171202640d9833913422e2219cce2b122a30940d980890a32247c5b7838908360ce47ce8daf14c612ac5a984f725950ce648a8c25180e0ce45848ba086732b1c276866d122a309420d87d500ea47fc5a984dd0aa602d42e68881193e3ad4448874703ea41bc19183390d5a1bcc4da8a211e9d06ce0448b6f182206cc5c4820506aa30643d4838312422f2c1c489150fb6309479f8bb9008a14b427f83bf1936016c4d986ad18e23da47b5452d984a30444dc90d889ff1f6c5dc8b8917962454612841b0cda0e2410283ef098e3aac81843ef918e0c7c26e8553209a1764454830508fa00321c1c355123e30445b781b3171236c460392191b7a3d94715435596de30440d98b89123e24845e58915184a0d547ce8f6486ab06cc5c4892117962454612841b16de0e240448c11040a19b41aa89b91136298c4b989b106ef1d8c19c84c7016a13721aac089051b1d2488e4253918e0c9c44b41b38366245401b8c2483670224680812b874a19846a5411b8b3e152a04ec31500ca3612044c049123e027433281b317da179404485f31c96396c7da8e79124243ca044cdb1013a06cc5f68ba101121e945e540899a02012404e81b317da04ac5c48ba116de0ddc20d8089023630446bf82051eca0a34659411b892a11842f2866519ba1ef43a088411baa350c54a82530d5a3ac408d865084a7106c07f8a511699022668088cd1742012404e81b317da04ac5c485e50cca2f7448f80890f7a1d044208dd51aaa366c6a18a59193a2a548de871b016a067c091408988362e843328c1101121f0c5318a611262307c3a48f108367027448f85f7124221ac68089150bee24845e58b6f013a247c4358ba106fa06cc7ce8c250f7a1d04420825319222e240fa82e1883634ba0d9cb6f1afe30442fb891f122a3e746038bdd0c7e027402481b31d722e24490817b1a0106ce5b78d7f0bee247c48a8f9d06aa30446038bdd0c7e02742f983ef0aca2e2207fc3bf0822371a054cc570151027649080ff17da247c6038bdd16a619345b78b3315622bcc5e58915184a3e740d9835305c230446bf835507060272170c91f122a3e745b78395180e06f45f68bdd007619343e7838312e22c8408980e901862e2456583a5062e3ab486241b381fe247c48a8c25180e2fb474680ef86ca340204ec395037a00ec32689711332274c4f38a1d05722c8408981b30a5a3f6c391809d01de16cc2e9896712d6252c4a7890105c239121c1c915184a2fb465b8ce1236233d45c483bf13c62fec8b885af22dd03fe5b78bdd16a600ec48f8c070c9a2ccc5588af30cae17941c185430c6e47f407481030de624845e581bd072a2c844b8897510e2343467089af13d6287c48a8c2501fe3eb43918c190d5a296436187af1ed63ac426380b509fe26fc3e78d3d1712106c19c91cb203926fe2638c251c46423c7a388991d3103fe48a8c2501fe2b2c3e18d351135150e5b78bdd16a600ec48f8c070c9a))) (q (q (ReplayFast.packedGroup 6 0x335c5c44077804e058c04487dd00ee3532013c0890fba3fdc044816319ae301c0b1892117962d4c0de81691712077401385e70c2a186405a904d049e3b1c3db41dd81122d4c7178ba1122a30940b189211796106c1c58c07037a05a460f825115622bcc5998bfb14b2094c106852d169a34bc05f8a6714d2115c22c893f0bca128c6f1861b06023c3426389a7135225544a585cf102e164a0b4c08902c624845e58915184a1f7460381dd14b2094c1318b53041606f45c4838b1c5e106c5a684610bca186c0b48d0084c719a40444253816a083648a8a59011224845e58c2504162e2471791bd1741082e6cb808883bb02240b189211796301c01385e7118a186405a81dd176e3a642b6857504162d4c0de824f041a2e22127c0891c5e1c4c5d0420d8fba3fe469e8ed68417248448a867d09f2033c2218a8b00ce0c4410641dd82c602240ee8b5d16a50776013889902c6179c30c8ba10112058c4908bcb06fe041c05a88c5004e24546128c0719ae305c5c4904d1156106c35488c10aea26bc12989d31bfa390a0b4c7491a6a12d412941638c96198449081691796058c5318915184a3e746d7416397ba022435381631b6105a65ee863d02d203bc5c4416997122fb46038089145a0c5c60c92191b7a24543ee8169080614b45318a011d7636747ad8c1082d302245c483bb195e2734608416397da301c19587d71fee2484746413d951e20e4335400180de05a45268025027a01bc67081691be2203c00088cd1b72334c67985b316d6155c68392e6827b0004670806f02d211946f8841111aa16444c68bc708aa0aec131801f1a8e058c499897f135e061c0ee8b4f071643046d4813d17d219ec7bd86530bca2e946dc41dd8002338403781691be2104446a880f03ba3dec12788a10b662e745b58bd719a50776041806f02d207746dc8cd301f21c2c89184f683bb3384208806f02d2119446a898d178e11546a38163000237c40e480811f66077446683d11d9a122c0d3820b0eaa081421a92e6841700046708df10576104446a859104c6007c4a8899102d201bc4d7820b07120ccc66980b50cbe0ff44a2446580de009400081f502d233846f8880f08ca000403781f502d22dac266cdb919a60e9c12084cc8b6707d4232c205181a3f64669424f8bb216cc5d88c0c839b495c31d4001804a05a40378c231b5601bc0b48ce1082237c44d783370002334c3bf880f06620dcc2328bc7039a2d3c061838f17d22dac03c9037049d11960b4806f184610444d7800106620dcc1c4889f16d6317c60a41cd82d201bc670841111aa26bc19b80010d5a02d41988373178e334c0e687bb0e82300c6ae916708e22ca45f4443596d6341c669425b820202ca000cce11be2181c3f289af08220cdc46a816b0b220074198816900de098c4c68d0d004a36e46698c0d1a0e1d2488e90cf16d62f644998951071e1ed44b189a3193200020b4c90f02d107ae5758aa91891062e45f874318c905f60128bf682d3008c0378ce1082223540128f7a80df24240b4806f19c21044466891f0a5905a60be806f004602240b487cb194211940f58cb9031608ec2d2418b8046022465088c503161f2c01388531a6a10d412d86251a1d11960378023011205a43e58027135e10442f384650d2d05a60be806f0046304401389af1a1a104490c85e708ca18540b4869688cb01bc325417d88ca008c0be80110ca119de78d8f6e88cb1044037817d08ca242c46686510cae0c22328cce11cd1119667088cd0cba14b20bec9af19c2104446687cf116a0dcc6f888d519360ccc40786ad03ea02d43bb88910e82186490c891f061101be48f82b100de24845df406f856233846f8880f00de05f40fa8fd90be105f6037841102fa26bc19887cf06e6337a037c2b100de24845e0406f99c2104465582b100de0a3e4908bbc80df33846f8860708222354356817d135e01bc737833680df23146708df1101e104446a86ad23e605f42f390cf0fca16447828cab0562098c4c6801f03fe254449989a312fe492c450865120c2026c09e806f08ca0a3c7d9465192422e320bec92105623384466832b07a2247c0be45f1913e24845e142b1931a338462884551b5e203c7d9828305621d5430385f10ca219dc5c14697916a18641b98ef88cef33846d78c51101e263422a8fb305060ac43aa86070ca2125433b8755135e0cac1e8889f1e3919de1e887dd1ae1194622a8495119a0f443e1874910a632e469a8e8b1b0a019455182e5062a247c683823f061117c667084110bee459c8b8841f2432108646287490841107e48f8bee856333846d7898d08aa351c0b18c510b22203c1588263135e233420f8ca7193625440fa8a3f103e1f943038fd90be217dc90c889f101117c66708c51131a11541588daf0b22098c6a38163135e107c6538951147e207c3f28607101e326c0fa8fd908220ccc05a86ad113e3ac45f2441f99c236bc24a832b06e60e2420f85f116be3d0c5b286711cf517c66708daf083e0e2c1ba83730fba353459d8b431692195c473441f86ea0dcc67088cd0bee459c20f891f06122ff46258c5f2431107e1c4891f16c5098e67080251656098c599841f1216346c58d42638b3e2c2c1318b13004a2cac04689af19c210446288daf101e1ab42f88afb1d6202d4199871307162c0c57b86711a65) (ReplayFast.packedGroup 6 0x12341f38d0b19fe070432c82a90f6207cc12383cc8553018415487fd1fb10bb6445807b0c220b140d381ab19fd0b16006805905da07ca0e0c067043e144c447888d1116031c1a78d1707223e7c16282d104f2190470f87bd0f1e1e2c8fb8d851196070447d83cd0cb2207e94a86349013223c446888b016605d409f834f0ee22c423efc41925a51f662ec84aa83d716cc255404b809607aa3dbc04b1b651e960258988805700ac0258ac88ed3012c0158f0c899f012c01584ce87c3012c1f04019809600ac00c475b809600ac80e47398056012c8804029809600ac014472f8056012c4a640038056000a23cc04b005611e2389c02b009627da0e1c02b0096070a364c02b0096451a353c02b00963e1a197c02b065d1a5e02590988cfb012c7e7466b809600ac7c8465d80961b22328c02b0096403a325c04b00563e82323c02b125d17660158c628b9f00ac0258c468b7b00ac02589588b67012c01589548b3f00ac02589348b3700ac025894e80e700ac02580728ad7012c499454980962542029c04b00a514b6025894a8957012c6e744a38056012c6d14491908a23aa245c93f1b0d118640385991b09116e8a090f088b324545cf4415901a17042cd437988d60fda158c663082a143453086370e9a4a5212ac1ab194506567428f88821f14343e683a70a06314c70c819481ff1e343ce40f59d9201be6798254805700ac230402f8a1a1f345f38c4e805b1f34286866301e900ae48a891f15ba00ac32b866515722bbc56a845b15c6248401b8acd23622b02015caef08b62b8c4848af300562af473288a1158900ae4848af312422b340168ae108b62b8c01b8ac100de2b642f687c304a200ac3da8ad10a1a38fc69587390c6e1d2c3a68101078d00ae4848af312422b340168ae108b62b8c01b8ac100de2b642f687c3005e00ac47890d913321cbc15888530e9223141df8a851b3501be48f8add005a2b8422d8ae3005e00ac35886f71b5e22845318a67158a266c51085f31cca2ae40228abd1e9e23c42e687b51c822b42016c45901fe22c408783ab159a0e94560845b15c617cc55c84d3157a1ef43a081b30d3e2b44015802d0c9a2c844b88ce11aba24546a18aef0a2636bc03780d50d620efc65d8ad8821f2b1448488a115e503fe22d8ae30916116c57187bd19be043c56c89e300462bcc66d865d15ba353455c8ad50186228456284d3157a24541c78aef0d7a03fa087c45b15c6336c32e8add0f7a353455c8cdf15aa18f4015802d0922281c4bc84a31582030c0878379071e2b142698abc8947116c04b8ae28923116c57190e50917025c56044658e0e23ba190c3ad06410a061d987d3043a0c4c140907d086e10e441b8a0b0efa1d1432284eb019a011a22dc45b08c30094575445b9212227c5794459923e2b7222bc0951ef10b3e20182ce88931d1c3a284dc88871efc3a0850d1a3a1e742a48d7b03c216f46fc8d42886b009461043fd862e09047e683a11a3237ac4c1834a86eb0a8c14d814b028215ac033424f8102020c5728490845b24545fb42258ef212d4648420b98b61122036c6c51f05006e025801b0056255a026c3c50fba30ca025c025165608940258afb004a2cac03683bb15fe0f1457b83730b3e2c2c20d804d13aa274c4d88ce1066636a405a8b131d621ab446a406d804a2cac0258afb0c9208b458d859f161601b40128b2b00962bec5899219162e1abc1058b0f0c7e49f450f8a1d122a28046708b2f22de33d48b88daf016a2c1c2018aff06323b2a105c0251656012c6fb8afa811b3bb450f406d87fa0094595804b15f601b458d865d1cca2284581406d804a2cac12783fd04162cbc0258afb004a2cac3e5808d086a399465a8b0315fe116c1ba804d083627540368b4d13622c5c35686bd0bda1a5c5894435965e0ff447280251656199432b8af716260d948d88afe87fb2ccc012890916550e6e6fc850d14b50e4e4488df903c21dda1c8c83f0c3a13bc2738005184d03266be80c8862335f481042cf8fb208741a488931ad63a12114c14500cd024612088a681171f4c635406d811a024437b86b11cbe2352035cf3701a901a66a9820f01c5012e025839a809f17943388fb71cb6067c0bc404d8836402a025c909166601a4035804d00da012c027808b0725023e26f861481170e6c045804d009e01a4035806d0096023c5528915165e2f4c48a8b2f124200dc585822915fd023e0128b2b0622023c0fa82ce8623025c57f8389049d0b3e04b8aff122a2cbc4908b0b0836480480542638f7e2f14439903684bb03a4059408f8736023c112c915165d023e045808f15fe0134036804f00d6012c0348aa5044a08a4127c921161508a620d83892306402a112c06d00d601a4027804b101e2f4c3a087bd0eed023e0128b2b122a023a0b4c4e90c3d022e045839a811f00dc597408b84162cbc01b822501163f5c58f408b95fe082c5978169197208ac045859f1616106c4ce89d70712402a045c205011e022c12e8389072212ac585422582d21d241288ab7049e089411481e100ca0b3c4298d850f3d094e411820d20d5093e1288ab702d241ac0b48773041b1d244298edf100e165c696420b922a0e6a0eec4fb1aad05a601287c31655058e3ad860081130c5c87d4077a2f21c8a013c91f02c6301c04489151242009c5f680770c8e)) (q (ReplayFast.packedGroup 6 0x110c1598b51170e1d043e7891f180a04140d8865716322aac27a41b197922424612895517d50416484891f1792110c5a88263012e2e1c6028a09020a2fac1848dba820b01d4131809708860acc3e787411aba041448486571632350c27a8513020612340d8835512ce3b6c1b88a8f01a60aa2221c263121230942f9919684c724246ed41058f9e247c602807517b62424334892116a22f24326810516320ebc66f8beb24320c245048e3d1b76287c5c38a011979041648484d325ad01d6484892117921f5471f891f180a2c6403a83a516a22e1c1318beb0886131c070830914121812070c7d50bda03843a081048887242433084431bb5098e48482631bb525564f19047077d25467ad90c490f30bac43c494f83c20932498c03b1641242e5b68b8715660e3c13048e7918602042418dd2896f1d1425b877486370c6c8a248dd906e4afa42cca990e821ef442c470f82ea2cf22fac0bd018a1f621bbc03b0de20ddc497455d86aa36e2285cdb919a6144c61d42978a1e3b9a0acc6e315261b5445e843302b20a5a257c4ed119e11264488448883f224430c43b980860ee475e8bac86ef25a42de428f8a1617d20bec17d00232424008425d82ea0c12116c8a1004d004620f802700222d8412e8bf1045a0efc1478b7b1242227c5de88dd17e634442f98b44845b248401388a5045a2fe412e8bf102e62f7c0088b61177a0a3c5bd82050712106c46e84af17ea25b449890d914c61ed44b989b11d4e0dda257c8a5045a0a3c013817317be1c7425783238cda231c18f8f350bca0a343ab90610a120c8c080871b010211f44a844af80222d845de8b7b04ba2fc45fc8bcf0f6a436440784af12a90a3e452822d17f2009c01b895482e7009c46e89210e3a17dc4a78bf9051e2d1432180270612239c5bd83a502e62552147c011076235343ed892110d50046452822d0aba0a3c184890b17f200443878bf30aba0a3c184890b004e399446e470f8aba0a3c184890b126d089e3e583af048a1c3c95e82268abb195c48480271a662372147c95916f60a3c5ef89150fba2484484891f17f22ef40138bef083636bc534893f18722d1478f8e2d0ab925de2f286571ed639e43764959851e365c5ef428f851e2d144a68bf312b200b45e74959929e2fe44908bbd129a2fcc60e8b7b1b5e298c500891f17de097475d8bf0929b242449bc89f004d0a3e1478b7b121230744aa8026851f0a3c321841e91cf030c5de893722a10a3e452894d018617fc5008a63124236bc5de425d851e097448480268faf01d433288e70092013c435425d84ba255445085f31725097648f825c865f14b4197425d8fae2d845a28395129e2fe44728bef037a1f3c4ac89550e82025c1318b7b0d322f3c46e84e7007619342f280d506aa259c4078823151e21cc62888cb0f36298c123887101a6051412e811092cf1d043e785e506aa025c7ec8ab7126a232c4b382471baa13d46f281f692cf025c7ec8ab704420b344b3847d1815259e3a087cf09e9258e55b8cf892b32d145f7894f11ca2f7c5fc91b112c51f5e47289590fae258e5bd836512a91f5e3eb8ff712b22f7c4a78bf9168a46c420f49598fae38b446e4957837a39824aac89f17e525460d28dfe929f2294116494d845a2fe24a5c319225924d63dd82529267404473e8ca50f8a217453c492f837a0e545908c550225241614482870ed1240606a810121891dbe7588f6b016a44fc3b748fb86320a8c45648c19182139c55348c18bca2a9c63f8c969167037454088e284eb195425f8ba704ea3cba458c717256122ae2f29082915302144308e92836f01940db48a7841e438a44dc31716e521a618b83a12429210603d861890131d24404482d83c20d32404c8671019089e11391fb008d1ff61e38cde8f6314542e3478f8516070a3c5c4e7064d049e06d83b90cde010c94291d7024d02ae3a580aa8ef71b8c41d84e923c901a644a80688c9f300c37986f71aea28a45fb45ad8a262bd2063c0db0772087406343f389de0fca2c0c1bd1e9e1c8c2c085ad0c9a14b4389435f81aa0d7c05942c980c2193c1648a0a8d331d044bb41658bca036c1d1865902c91a462428c4081170e8404544f59aba33cc7ac800c89871f4481244a589d242121fac7450e8e03321f8c31f07e200321f9c8370ef90b462dd888883072324040814f05a2060c0a6c5e7029a36048fe41838306053c04085e71192053435584c31456008c6dc42d18306179c4648e1d0aea1d3c82b91db05364554168911087e311f46e9426f8c0e23420c1c14f030623247798023064e438423e8db9029e060c4648ef3064e1234870418384de0c9c2f388c9035606a4348818320ad09be193814f0106179c464826f03562c04752852485db30844988c0c830723240a783fb21c215b427a818300cd0b161fa8fbd0a4904be07d812f235d0266447888d01310aa6447888d120e310a0f9c819102e12aa0e0c5150a26222c0e0807b01ba0bb410b82c51af61dec040878f105a07cc1f88b2283831454289888f111a222c15484a516221ef43e081c102024a5431481650c360f3427787711f3d070628982a9094a223c44680b307e6070430e81770d32055a0e0c2a90a2a144c277880903811296447888d1f8e068c05942a98a2a223c446888b042e3544162834f0722129404081a70356) (ReplayFast.packedGroup 6 0x1e2c2a1403d85b6248401e80ef122a1f0c5cf8011006e1ff45c8403d807a24245d0403d91ca247c5ca82d70f9603bc59d8915183a24845cf8b71171a004420d81bd1722195c2f2823f007a03243a08b8f1aaa19345c98833245d00f648a8b9f00222e4448f82d701be0a3401e42d785c2195c48482d681df3484170867101de22d2170cb9100221162077c915173e03bc17086ad077a2e5c2958564877b0ef45b88023174219c427c85e7078a0dcc5478421077e232442c8f4c8843016c0fa8fd91e990b8633885e709f2186430a8915173e0b840c88a8f09de2432170c023078a0f0c545842081df24545cf8011172201345ab8b93124230cc4848b8d06e60ef448f8ba116e22e5441986b101de29744c582e10bae08145cb45d783ea24545cf8b8d08362a2473b8b9b1e9a1d047ec8a0b101e05746e2809f8d0a1a0c04f85610ab61d6a2b2c915173e00445c88921171a30cc1de8b710836247c5ca8373009a2d5c102856517261ac46974565922a2e7c0088b91121230cc4908b8d077a2dc420d8b8f009a2d5c3da8205058e203c3aa803d0843340465c8879084114ae0088b9112422e3433687e116ae041c5cb8d4b077a3d9457644e1862e31b2257c66f095d135e277856489ab196c26a42538e82094c4298c8689ab14343e28e19085e37e408086368917087481387791d0a1384023910c883b1f4427686670bc20c442a9821b00890c463e884ed0cce17848a0831113290eee2ad86b50d050d9650b8307864237e2181c89f16cd09161328619048a186a16bcd331a0109162d186ed02ee31d203ac31f030623242f38c1710ae226479a8da700ea476a0b9c02700222e0a094c74d0e9603342c640f7839203dc094413b89ae03863da875c8023247c48480108153262c342409785ae316a046cf150a2a37e46b0863a8023038435e85f7004e025c44f8921011a02a4008921917862fcc5c08b670dee36ec7b28b4b0fae3022008c0a9011a038435e8027012e24842fb87c30be63d0c7b0813b0e82004437986f714da05cc64889e303ea0efc836924300b6122c534413b812e17cc04680e10d7a24842fb869f1ab209145318a010bfe30b409d8e0516fd0916836826f03671d246d64011812e17cc3e180a9011a038435e89210bee1d0427a81b31ab2091426385fd13fa28044c58a6311a22354836880f0806278c23e8fd900222adc5b48684848b1f0c34c40a9811a038435e8027012e24843ee80a901fb09142f983028153227c2fb921917862fcc5c08ff70dee03f2046c0e10d7a009c04b8921113e23342fb8acb062e0e9490c8bc317e61bdc04687dd19ae37dc7fb863d169638f40de852b167e3982046c0e1004e227c2fb8097159648645f986f70d7a24845e183a5062e2d9c05487cf0fae3c8c83e8d5916962f548628e3d037a0e5401d80e9011902a60708027113e17dc04b8acb24322fcc37b86bd12422f0c1d28317119a30240548d3d1a9a38fc31e8b4b0a5638f2054c3a5159617dc3d187db17aa21ac31f84d701510b3e3da8eb684c729ac475413b96ee030c5a04097804e3d340708263012d045e04f815f0275025e08b87bd01c2009c04b86bd0bee22845c7863f0bfa131c1b28e170cd21a62131c0270bee1af45008a6311423d341b2892101dd045e49080e1012e009c35e923113e63aec5008a631a02009c2fb86bd11420d940774097812e3402077cb711b5e2e3204bc921012e03bc3a087c90a1a41244ff879d10e61e32077c7c9012e038401385f7022e34ac1b2801111422dc45ab8b971ece2e3204bcd010bee03bc195809701c2009c35e802d051a098c4908f190bad03be0138f990bee03ba04bc0e1004e17dc35e92ab12420c1c20e809700221bdc4508b3b16e2190c0de83bb059e398204bd219012e3e6220ec92111fa009a183c0e1004e23f4131c32b11421eca070c2630bee1f6c33089211c7e0c1c8ff841d01c24864695850d25d9107613186610fb624841838d3316c638fc1d28b7d076231f45a391ff177e17dc0088e25150e298c50089b10c0617a426381f5040a43a45fe88810ef90c1e4848a0f004d098e49085f7177e098c5be866504fe31f420e89e3260a26d490c8cc509aa0c1c300441d8bee10740084665921217dc013866511422e54699886a89ab135448480270fae283a26ac2630bee09fc5a38b7d177e17dc26a89e3136e004226acb7d177e2d1c1c58c7d0bee0efc98289c7136a203c6628fd10d81110e49b8bfe84c7098c4a68bfe84c724242fb83648363245400cc91f0032110c5a84019924224246028bc90032098c1b28b8717d606c41848960820b052c1fd40198032098a03aca8b0536054440383050ae6003200cc10509aa011403a8c0f16da00643da8bdb0f8619b458c8cc915ad181636484aa89ab041403a8c1d044e2c6200cc91f180a1f0c0828b5100ea303c5568251008a29ec5cf892115962f247dc8b8716aa2acc32b85e519be33245ed864d0c0a00fc3b084c709aa186c73c80b5237204646bc809b12e226bc00c4605820a2d4448f8c0514f62e7c32b87c319be09440228cc917b6193401d85e515962e1c03a8c0f121230944908bc91a222ed418f8fb9145e28c4684899f126235e448580e9016a08ac31a8b5b0cee0dc2269c62b00f50ace02989fa820b098c5d48b1880eb248403a8263012e))))) (q (q (q (ReplayFast.packedGroup 6 0x91c15441f78f86002c1df8455122a00640088be10816270c53183d718a236bc14187e9101e1ab4600820d1ed500de48a8037003106c648f8909004e1a7448f89150f86006466f801117c1013e48a804f123e0064008864917c1013e0d8891f075e002c0088be1121208fc013404d922a247c5a3801900222f84026804f17fe07dc5d4803c809b247c5a38019002201345f0404f923e2d1c00c801117c21dfc29f8bb90fb60124027417b8016245400c817b0f9e2534484802724a634040088be50cae247c00583bf0fae34f45c08265992600044e9417b922a00640088049123e002c1df826517762f845af921917ca2f345f18f0119ea298c43889b11efe228c5bc803d02f60e943b98b4301d2089a132c9150032012448f88a504fe101c4a68bc317fe2d9c5a58bd50c9a09940de839500160efc84d904313aa1ab4438876e84ff09fc5c08909253909fe48a80190092247c00583bf18c200044e98909004e115444f8f4d009e324a132c9090fb108b60f182c28017002c104c03d03ef242411641839baa1234588409981a602620b8c749118e0a8402e87f71445053643c849707ed046630a8e9f0b4e166440140758aee1ccc2cc861c80170c7c13f81f71192179c0058f351a7e01d2005c1f7122a0c7c464827f0bce225c005811904120eac1d883a5029a09945ad414d84120e940fb811900160ec418f88c904fe179c44b847b029a41345ad411983ee09fc18f88c90bce225c3a0800b11820822005c20907620eac1d281f7122a0c7c464827f0bce225c33686eb00c205c4005874720ee0544132847b0299002e0fb89150032008c10483ab04fe0e941d888c90cda1bac030800b02320c7c2f38897083e1ab454c835b004e0c0c44f8bc318123d945c0400b84120e941d8827f0cda07dc2f388c90dd601840b891ff063e225c0c1875302a21f24870847b06ba002c0598d890c262892104c27f1d8a0d6c18f81f7119209fc2f388970cae337c7848f6b0c3639e48ed83c3097e1e1c72385c51202405c1048118878709fc0fb81831e4a47f423d929686b738bc13f41f7921207da191c8c303d23bdc3878b9883ef06c4490835b123e009c0fb817d04fe0d4c19183c30cae1a7437b8027113e3024609817d0d6234cc0138df314ce2884181889f17862d2c0de87230c9a2f5476283a51ece2e02191c1f7119a09fc18f88c71e6a0fac221880b0ea20c8c1f784e9192d0fbe13f83eb119a110c40587511122231c18f8f3503ee0fbc29884dd0e3d14c632b827e864709fc1f588cd0886202c3a8832287df09fc762866d0fb60ec48ff83ee864709fc463831f1e6a07dc48f88cd0646325c4bb444386b609fc463831f1e6a233448f8827064627744bb43eb86b609fc1d28ec508860fac41390a50a61110e13f88c7063e3cd44488a1916b50fae463827f063e22b444b88fb1c2237942e18cf686b7233448f81f704fe0fac1ad844287d71f3c2768ac723fe3fb42ee897686b7009c0be86f70d6209fc3e78bb903ee195c69e889f0be22d2c5ea8b81083619344ab42278c9a24c20fbc8cd044e0c7c13f87bd0bca3a443a08b2d07d628ac523835b09ea16b40fb8967048e20e4869814b0841089e490827f063e1f0c11388c719721d2412388ac844f247c56588cd04fe1f0c5dc831f0bca195c1ad8245044e222c679885d03ee1e5c6a1435b8f8609fc66f847d08f60d6c3d8800a844f1f0c542827f1772089c022865719be33242f2831f048a222c27a879b048e052c41984f300ca1ff2419c27f063e179432b8bb9048a222c7b58977036e1ff6724842088972adc22583f684ff2424419891513c6216448f8027003200441848ccb113e2f943fe801117c21254435827f168606f4730841b16f200dc5c14859922a0064008892117752106041808107e120ce48a83af063e17ec400c01900224b0a3fec7c901fa3d823f0c3bf17651f761e084ee8fb3009c61147d58ac2156c3ec416b8b121c8c255816b08320cca3b9c31706da370c86244ef8c3a0e44277877323291f2e2968e368f67208c6e0478d8ea2470a2a7c31f145631b43a6874b0a4a040491b8370823f03ec18f8fb50c76144c1cc8fa706e23b6c08f835f0296310a243c3a3062e0014243854e8f17091c56d8df919ce03323b6c3c10eda44623bcc65520ed1cf694a8cd887eb1d1c3a083f51ffa0e8c4a8433b91263a1419d8ea28e630b2c34880fb0e2e0482380c0db18611b063a689c88d6b1d145d74091874e02420e6c7510e9e20042e085bf039a384a34fc217228519c61cf831706d10a8e6fc82a31c2119a657c92130542316a0acc6e502b119960ba815a8cc30694473464390b6484a183c30711dd17a6081863a8baf033c03d83ce811f038c04782d68b931cc444445c3863e2b942b2c70f0801150e1d4831f09fd0dd689085c285eb0bd40d585c9001908a6150829b06ea00342b390d5045111ae23587008a5705142104521903614b227cce1b1ac21cf21dcc0e319e20b5a01ac035024f19bc1dc812689171c3c1fc4459804605f2210d14d07ed0fae8ab857a878b1efc3a085e50a410ef6679853886af0d9c6f542e18766122a108c2110f823d7a16dc853111106a60d4887485af038c42042d380e60d5a077c8bf197e23fc40283eb0bca201440182d303de2ad427380ad0c75037e7428dfa8193) (q (ReplayFast.packedGroup 6 0x298c52e8a0112820f5c1418e09031630349118ebb17d2196412f8635170a39d44518851182a34545b5418b9046062a0f6c00b117e24445e3885500462f64601890318423dec0f688ff24263edc5d98be9081623545318a010bfa131c4dd832883db002c4818c2106a624445e388e515521bcc62d88f7025e0b541658b6b170a1eb446a8e61071207b453181bb036a274c50e89b11f5a1c842e885b30b3612ac4e5840d08ce39120f8c00b117e21544888bc7121e300c31e81f117b203ec31f8fcb17d23edc62d80970e2e23dc0978c151c8e2ad41658b6b246a2e144078823166a30320f8c00b0c7a243c45f88551222008c07d836512063f2c5b58c210a1214147bd869101aa23fc16583711f4e316c5c282eb06e6105402d87431fa9054e0058b85120622fc42a891118421eb4011890f1ef6235452e898b14c626c40f68a1d13a62f1c6018aa902fa2d3c0a9804d071606f46ee86f308a234bc6f185810d0507b6005802319c2243c7bd88d482a7002c488802302fa23fc909844d1766243c02640b182a611fc18f88c3004602c404081ed06e2090c175824907f210044b28175002507b6012800b02a602c401188c3010a11fc2e1829d05d60c7c6fc8a2b020212ec17792130e12189c07d86f30f560a4c0be8c2125ce2d3c6018f7b243e28744888bc7037a38f47a7872317d21734799824504ea046a058c31f118611fc0f883fb080602c40118209047e0a0c0a98025045221140f641f1863e008c23f80b111860824191823f03e2078c0d08d9110c207b2114c00b1842306c6428c0c8413374c132848a816302c462d800b1bde243c18f847f06d60eb41d0837104820dcc0a983d106a6484c4228861001a061c0bd80250f5a002c011817d11ca308460d8c0d25ce30545e38c031ef62d3c4698c85037a29945a68a3d05ba212416940b1863e11fc1b888c3004602c411481e9041210040d28873242508a618f847f06e2093442d81ed98b6484a058c31f08fe0dc446180b1112e07b412687890e961e4c292921323be16ec461891122062222058c00b063e11fc1b881531186008c058824d002a07a477b82090802100c04181a50afa243c909887b004a308460d8c0d182a2dac17687a914c6428c4b984c7220e2e142f290a50dce16a2058c31f08fe230c0118edb1ba602c413482a707f205d4114426988fe3b6c18f802300c208a600986610c85054e114831f08fe0dc446181531dee2be41758f07054e019403082c1063e11fc1b888c304fe380c25488910e8a0b14006886105a2484a0a9c31f08fe08a41b888c302a607a417583e91ba5054e18f847f118610040ba822906e2008c547826902a609fc62d80151db60784104918d0efa020c1c9863b0c6a14d428b41538016230c488817b045209a40ba8a8f121e04b4201831f08fe0dac1b88023010a020412182f305ca09240098df9242615f4379830305861f444428aa10a2e18dc31e833d0746429433c85a90d5a054c0128c0312ae2d3a19ec00b004605f41e78e4f1c4a3d2c46a42c391121df42ce82c30bc614cc31b4303867e258a161c59d0a82178a13fc8c3049a216c57e87bb2426171402091de84d305d4547831f08fe0dac1b88a4b0482380c11c82690efa316c6fc8635242618ec29a88611a8108a623f831f1186008c114856507f108a6114847f063e230c011826505de484c080862d0e8a28aa132cdd3054e018459e422988fe0c7c4618023047e0a74114423f91f20822114cc5b2426040c740420987f219942004105864e04120fbc8050452200a0f3c0cb0165060e150847b061505ee00584348273002c5548bb3183604e409a87d482e7002c2f2861b06960d3c25d81e704324a5408083cc825710b41498e1281fb097c2d187011aa6136c85291a8815f09040aa87411519024e043817d004a01360058c03178e2d3c5c28c21071647b201ec00b18062f1c08388931122334c3a6874b02022d641cc8bb320ca10144ea8f0f136204b45208332806f0c7c0f68de506e1009e01287d880334244403400b9242002a008c1c30d15002e484891f004e04ac48a8019002200dc00583bf114200f40268b791776000422a85f313a6218a026c027114200f407e812b0f86245400c8037009a002c1df8bb9008a3d0c32b8cdf199205ec0498b75167211548f69043233605f435680af098233ba049c037025603f401388a1007a002c1df804d122a00643e18bb902f6195c0228cdf1992179448f800113a63df40b98093178105ce00089d320ca05cc59b417b8cae1f0c2f2891500161d0434c84f50306139c040810306aa325476d8ee10132259c54588ca82e72d247b38da11eca05f440780af0d5a47cc69f40fd804e04ac45080fd007904ae095890902e638bc6804173923e2424013812b122a006401b800b077e05cc44f8d0124a62e045dc826482e71f6c0bd412b922a200201bc12b006e24544848d9702e60062095c03702f604ac10440f3867a03ca0d8c7f1120a1fba094c8930251013e45c8c6c809b247c48480270d3a002c1df891f177e013c48a801900222f84484802708aa06c40268b63072a041c3e1803716fa0f1c0008a6f03ee23ac3798a6d23fa30f464a41f78f86245400c801117c2179400583bf0816211454280d503ee26c47bf833319362ff405a81f50e8214e457e83ed1416) (ReplayFast.packedGroup 6 0x28044a0893f006a2f6475d8be900722e742278e3507ae2d3c141922304bd00e62f288bf1e76008c1d083171e6a040450c80b306d60d2c0d18038806b002c6108f7b18062ecc67a8a69127e125404985e5006a195479d8b4f011e38d40db91a3173a0e8418b924f01e60d2a049c00b0a32300c5d98cf514ce28845318a0114ba3054554849517d21a341b2826b169e152c03685fd22de06f471e84d1018202ec03b87290dea27d43e585b30bb20a140fe823112a5021e0058855010e1bcc90980cb0d19021e0058855010e0c64011890f120630847bd80cb0242008c0be8c5b04860a8458a8403100e04b446a855519021a1a03ac00b010e240c4878855117e008c0be8119010a020478b83e3012623fc37981710542351440288070806224c3a78555162a04b4052807506121a1c4c08a67004a235461041718016243c96f800b0126008c42a80ef121e240c11480cb023222fc47f86f3049a05c40e682cb010a021c04083e31e2e00946108bb316d62d3c67a840b037a299c5348e61144224fc31e826b1e6609947a78abb011e1d3c2e682f90eae06dc4448537023507360058a33001612540bd906d14c626c40128c0d08262eca0b8c00b004605f4487890304d21ac421a4093801604640428087117e215404083e31e2e032c11484951206243c0778023089a120469b848505ce0a54449874f0aee342c2ca888911ee1f8c29e929524820f341a580928233032c42a88bf18b623fc08c81710d2209320b8c00b0196021c114849501de215428485bf0b721f8c4038889058222a208cc00b10aa316c06581190243484c3464119823222fc42a8c5b11fe021c11484951206243c0778121091239d4614827d1a0638244488df91bce0a64401831502e241044444121917e215447f8903121e08a4011817d0d220734090863a839b021c114849510aa22fc4488df91c22200c14c85b71151048622681cc8233002c45f885518b623fc22680cb010e240c4878229092a03bc011817d110a1f8c08c80150ea21e344028803068e07bc0f481710242073607d8025027f002c5b58b4f072a0342090c023117e23fc348844d02fa04841b68373027d05c645f8c5b11fe113401184891cea30a413e8fcb0aee198c0318d0b1ae6024a08cc00b0fc622fc62d88ff089a12540118df90a7a18cc13e86630caa075400683090dce172c2b8810124ae4904244802500163abc2b88567180630846068b6b169e2e740de8851169a2e1420181cd0231032e0438855117e008c065878d00ba31e462d8efd02e2484c7358b048197021c0e98855117e1d2440280230196251c17581e900ca43fc69a87c70496316c6fc918f11fd032e005808703a61d24481890f045203bc45f80231ade2c1415684bd004a300c6108c0d17663dec5ec8b6b19ea298c50089b11d763dfc5f48b851d0a32fa043c8bf004620a411f808710fe1fdc65c89471915021e00580cb010e009460a868d001608fc5d980ef181a20a44138a8b101e08a424a890f10aa09d40f88b8503da2cd41b28b6a84eb03ec45f802305960e8c06b82b5062e23dc4a3880d21fe18ec4168df8810f002c48184350016008c0be80ef121e08a4407823f04d2021c45f824d01962a2c0ae82450d62298c5338a691402288449f8025155230345d98c15169e054c20581bd062e127c65f826b17d21c8c394911b0a9601b437a80770f9627d417d85b284d3002c96f4087847e021c45f8855089a23fc38c87171e2e0934065802504cb22fc74e815284bb186430e865513b904fe01280d18016300c6108bb323da2d3a065c00b117e2154487890304521254545823f1122224c3a8874f01a21fe4440825d0e2e23fc2e58c290a1204043b586350c7a032c05981770c3a19e401281ec8197002c06980cb0cf103460118fc70e3204fc47f80b3089a032c068809284bb002c48184350016003444187fb0e9e1d44449889110522a2c407822901de2154126848502020c2c17b91a1004a303460a8b6b0f5243645c280d1069e05d4059424d80161a32122d1391dea2eaa0b8c74902e23574006423f80162a2c42a802318f208fc43f868d0e9235740b891de848722fc62d88f71df508fe909866904ba316a114c00b004a24445e341cb8076429a0c5c00b070e2e741528bc681df243c0774119830a0dd2077c025001622fc3a188551046200c0118c0302322d3c4888bc7120606f46108f7b0396062c44487d10f761f4c7998b6b072a08245c280ef0e321c5c78b8e5881df002c45f8855180624445e38119169e06f44118743120630840118f7b1006072c0c588890fa21eec55a88ff01de3ebc33c89bb0c66120c1518f168413106c5a691291cc1062e00588550e86240c61088bf12222f1c0c582e30582316c18a88ff0f6611345c287ad07162d320e5c0230b2a16dc4428208823322fc3a188551046200c0c581190fa2008c48881cb0b2a16dc104c4b70aed072e331888905c60b0418a80430aa2154c28487328233002c60188bf0e862154411880300462f6448182090c7a18fc5f485e502322abc2df81ca8413002c42a8c030316008c0f6890318423dec1048c5b05d614e43464209917e1d0c42a8823100623fc104898f0fc2120c3c6800d1bf215c42df92950c75082600588bf10aa23fc48883d11852240c6108bc708162e742268bd911aa))) (q (ReplayFast.packedGroup 6 0x1d54149880f0fea1a0c144828b0d5a1acc008868b11c614b4256813707a6173c18083c90b56001407784970ef513f64d286f7109a213c3f385090d6613f2288c7550526237c4468a39134a263420e87d9036e11541e881d30dee060c40a8813039a23ac5388a75127e14443fa868305121acc345854907a626ac18083c901de4a14049903b037a0e5493045118eaa0a4c470888b131a10743ec81b708aa060c3f5850b0cfe0f7a285c1d30fb21bdc0db8455131a228409088eb14e628841eb8243080a24cc052889b012607c471d4509909a213c3f38687026e04d40f54505938a260482e84fd8d1614b4277c1370b9d126e4d2905c8793204c40a852d07ae0f643f58289051604dc0e185cf099613f44ae43018fb206dc3f08455102a204c0e981cd014a13743598549095626ac27789af131a3dfc1eb8f6d03aa0a243f4828b060223ac0e18a75095a090c134893f07920dcc24d44ef8fb206dc3f0845503a6274c537906504ea23ac04982431f6e1b2472781870a2a12f226ec45509ba29bc47587e90fce0f5c729868289bb26344d284a307ad13464508120883b1d544818292818303043e543bd872e008c20e888b116e23b41de808d1f9a203c824890f061a1eec257891104924b442d08e92895f21b457e85b912221342046c69110da025c046441d9206008c1cb841d095d11d62888afc883b23d420e869108ea203c1de8afd0b72134613c87bb25a222a2094c74d0e960c5c1d18ffd241a04a2257c397062e066220ec7410779066604b90c911fe431c0cc800c877b181c0bd41938a1a38640c9431188a604dc1ec40d98622036454784ae86231074188883909850e5e01280a48703316c08181010c66143c006437d870204841be81d486af01641de41298e8204a2057c7c5062e133c1b6836923c60d5c0d387410e96260c00685eb069611ec1cb80af1076342a267c74d048e2a32057c3a11a0e02bc1cb919d00ce210c21f83fc86c71f1c12087b085e30ad417882ca860f353c18342538f76094a154c247055100b67ff802c83ef0c8c0fb435d8c160d8a1abc35d06ad0e4630583908757224c1d543998e8a0e621b7c70706dd133633d86ec898319ec46544bd8cf61c6a25dc67b0ddd12de33d86e882b719ec0ad40138cf6004a254c67b0dcd129633d857a893f19ec2bb44978cf615f20abc67b02ad05f6354817c891b1a840be448b8d4a05f2244d22b02f905460a8817c828f051c0be44858ade05f2241c6d302f9120636b817c88ff1b6c0be4143828605f20a4c14902f9053e0a7817c88ef1a6c0be446d8d2a05f2233c6d502f9110e2b4817c886b1b640be442d8e2205f220ac70502f9104e381817c881b1b440be44098d9e05f2203c6cd02f90fe62b9817c87eb1c340be43ef8aea05f21f5c56d02f90fa62d2817c87c717b40be43cf8bce05f21e6c8bb02f90f2e464817c813f23140be401d803a027a129c82304a50aa628982a886ff372c26742b186fe3e8a016c02d056103d63e280f4879303542fd43c78cb2327211bc4b5046d0f0e40892a083cf37e40f341f7918e07da1dfc7d309510d8e41f84ee86af0d8c1ab43b1803a17d21d7c0d5120d04561d18114849f11b4127401f803e1d6a010c0210e710eae3a0858c874b019496643999d0a0fd21c6c4710a850a5e3a7829685a317bc168428f8f8a0a3a03ec74100f90e1e3a58ade86eb0c7c572436f8bca2bc21adc39f17450d563a08b8a81b319bc06c423390ba08ca1a3c7491c150cf61d08a9c86531abc75d40f18f8203c2192c8c7199d0bd61d682f48647231c3c6430f8bca1de2186c85b0a710c2e37184a482b30c940ac43098e9a102213cc74104f10966461825886074a2c0434155896a244a07bc02503a9010e021867501ee055217dccf305dd0556120804302a90bd607d83211bf20bd217bc6a302f905560aa87cd241a293c51a42f5848248341b7889301aa144c56f82f50c750bce355817c85df1f1c69188930bf50bb65c380f3071a2f22171c8930e9a09243a582e285d71d143a3810085cb2224186811885c704041b842dd81ba09720f3d29503cd0b5e3a487988017002c42342d38016175a168c00b0a150b160058c2a8587002c2ae42c18016193a156c00b247904be005812e854b002c26642a380160c3a025c00b0095028e00580a282c3002c0b0426b801609aa14ec00b08ed0a660058328852b002c2a2429380164b9a142c00b248d0a0e005868e84ff002c79e427d80161eb213ac00b1b5509a60058db884cb002c45742438016334a11fc00b1f1508c60058f0e8453002c8924079801601e20fec00b213d07c60058f3283df002c6ba41ed80160f320f4c00b079d07560058b6a83a7002c60141cd80162aa20dbc00b178d060e0058c1a82e3002c1e5415380160f22090c00b17390466005892481e7002c61040ef80162f62065c00b0cf102ee0058be8814b002c5c2409380162d3a043c00b182901d60058c0c8073002c0118495124900d6071807b05ae2b0c30d4023804a002c03a80cb1206243c11480ef004605f46108c0d1ef600d41268087176600e40a9809303e207b2043c07510aa484c0c18c5a8073002c01a807501962ecc1268153025e3eda01ac00b0046243c4818c211ef603bc6068c0300ea032c1148855117e05f40438bb319ea102c5318a5d14d2) (q (ReplayFast.packedGroup 6 0x8fc0498e3d0de63f0402a8020847f0b3c134416387c604cc50089b1047e024c19b80c30716058c71c423f92e600b4077826905ea453c0ea41338bee074c135863f01de00b63e2802c804317dc0e98093054603a453b401b8eaa002c0c1841d0fb20a4c40a881303a6006c37981ef0dee1bf437d83e30042029412183b1026625cc50089b107c209a2099c0a507c6060c0e689c3147604cc1eb82a7081e1812099c0a507c60f440e98183039a0a2414585cf0cfa14b4062840f047e04b4099848b05e6012c21a84ad0af23eec28a891d18de043480142a787be1fd4096855505e50086010824284c70a2c02540218fb2074c37b81ef0bee09a418b82a68037060c40988150eaa0a4c20e800b07a2006c1348021014a247413183619f9a34643e382411b92040c253927f070e0402131c1b70bee1f641b0831707a2074c0e6880f03aa0e740518093072a098c1e683e3112e18ac3a581010546117c124836d09261ab44718403068240ec05989d3025a40b2249ce3d143e287450d8a01131a29ac47587e90bfe0f7c05a898484c71abc71e8a1d143613f4131445f885a0fd400643f18d5e2a6c71e439d862e0e8c16582f1056a03ec766878a86c30c5c22684551f9a0b2c0db839f19aa28dc338402184d21f6401083b1073a24741b0439d935a25041ce83d687c30d841ed82a505ea3ffc0ea8fc501dd0f6e3aa85f7012609ac06186011b3e0a5408781d487a70dcc1c78fa7012500863ec80210763115419b402185161fa43f58269102a204c010839d880a0cde48e81b6859f0bd40ea82cf01de0bf63e2819280430d4c1e881cd05fa04b411f89c3138a25cc4d8898106c21a2c24a82a507c640641988ae7066e15ac04980bd137a3ffc010839d01de1ed43b042fd8fb20bf41b082a506622b9c19b8373012602d41d880fb095a03541b682471bf202ca1b0c1d3036e3fac7bf830181260bd40ea42fd84c626b2152c1f5040a0a940ea42ef8d7e2912153c6f307c6225c31582658e9604a408082a280171d54005891d052507ae42687e90a12394c1ee83d7026a19aa00dc41d0485002e3aa829301761074407800b0036090c0cbc3cd08ce238c1e78755032e05fc0dd81b50c2a07ac2458e5d0cb218ec826851309a507ae3ec85c1085a33cc00686590c4e189413a8d13049241545ac836106da245c0f441bb891a124c0be41b59fa63aa4937848a832f1f640db87e108aa0f3423388e308060f3c30e8619032e12340be812d034a33cc13486590c4a024c1188b59072a07520cbc3cd1fa6165c8479205091646542a081751d65006e1e6846711c6100c6df84330036024c23383cf079a1f6432c88ab0c2a138c067818d0e9a366a00dc1b70fb2006c226827f079e0f34098818d913e021a098ca2b0a9e1d34171874b07ea05441f8401b814a074c1e687d91e3e227c4ea8087136209a40768ad301060d8c0ea400b836e1d5414980bb083a1f640e986f706021f8445e800b003611744758a75127e1f6422e824304d203b4041851506c6393c0ea809305fa425200dc755052602ec18087e1117a107400d85ab01db090c13485e514560a143a5874d05c61494006401b801602ec20e801b048501ce0dd81b503d5006e3aa829306021f8445e81d3083a1f6437b81b70306205440981cd101e006c0768073089a09fc18f8131005628744d286850bca04b4515840121c21d3417182a6826318f42f281311456185c0f84131863e0632039c1b703a606ec3ec86f7039a23ac5388a6f14e629d44b989a5144224fc0158725026201cc2cf89ab13f6175428c851f0a4e07c43b081f5032e029420c820524c104c60e987d90dee04c434240ed901e006c37b81b7039a152429689ab0b9e061c22f81b519e623ac5388a7314ea25cc510893f00561c4c392864d0a3e149c049876103ea03b40cbc4310632471a076c1b7014a043410284a0803722f437b81b7039a1ab435988e31b7e14b420185cf030e117c0da8cf311d604344ed400b8eaa0a4c05d83010fc2074c20e87d90dee060c40a8813108a2134005884f0fce006c132868b117a074c37b81b7039a203c50889a5127e287445081210bca28ac3a5874d0202026c65280ef05de15ac296896b0b9e06d40cb80ed0c9a00ac35688e31b7e100c086849c85df040465285e502ba1acc015863d03e20bd4067804922c9099647487d8831b179461d80fb186a28aa00dc1830fce10743ec884f001621344228755052602ec18087e103a61bdc0db881510260734096801b089a117c52486c9014a04344d384ab0d6606ec20c815f0d06283450889b1127e38846f0401b8176203c00d410d814a0dcc13281fd05de075200dc12d117a074c3ec86f7036e09a42f2831f14561d2c3a68101194a02cc05a8917019e029404981f10716006c4d789a50666425c341401b837a0e2c4b889d3021a044c3ef818d00350c060e9841d0fb21bdc0db8183102a204c0e68455060229bc475884d109e1fa43f3850507930f5c1ef83e109dd0c0620e87d9036e11541e881d30dee1d541498183102a204c0e6880f131a269427e851106021fac450812107921a14096813907ae07642018405048637e428580a5122e224c3a5825a87931ab433f88e308060f6a180c41d0fb206dc22a81d30dee07340c18813102a13f44758a710a2228e44d2898d07a2) (ReplayFast.packedGroup 6 0x60c06480bb04fe003c05281890fc2203c03a80ff0282239402987410f761dd46ae892b1d5213040c98119032214340aa8d8d052210b424482f6832343dc926810306b5014e03a8741101e1eec3ba84c7032223940e981cd119a0f7c6ae892b079a17f44fe8a01131641741dd8053057a09a427a810306b606dc22a864a832301d40e9880f0d5a1af435780f3079a4654471833b1fb2085c4954189801e029406480bb03a6203c0c486ad0d7a36fc07941898016003c03a827f0e82203c3dd8775098e02947ec82170632032407f80bb0bfa27f4495800b00ea003c052827f101e3f6410b87410f764b443ba83d1019202ec0c181d3117a0f2c07986f7103206440c4806681ff02ec0e9826b0c7e03fc077419191ca262c3428269025a45346ae828506f5062635784c7039a1394275809b01de18fc2fe89fd196e28044c58a1d1db21a5c342872312f6062202ac319117a10c46df805511ba05dc25b400f901e002c03a88e503221f84195814103aa09fc3a080c90176074c3dd8d5d04d213d418f828507a6040c76d8df91fb246ac44b81f501e60f2c00786bd04fa34ba0e3c2f3091616640e34131864e0f2c006927f229604c20c9ca6114da10b427a41918282002c03a827f019202ec47281d30306073413481eb03221af42c8839a8323002c03a827f0f7605040648191001609fc0c188e507c601d413481eb03aa1d0405d81cd09ea04cc081842d14da18d431d82a301aa198c27d8ec901de06dc0fe8455080a400c06280bd0326014c6d78d2f0f2a299c00f87eb0992256a0c9c075101e15fc27887748323060c0058075019209fc0a088e504d207ac05d81d30dee06441dd8a0d134a1eec5008a1d21ca2c94049819301dd07ae195874105560adc15d8819057a03cc71387bb09ea088469c810303ca133c76d843b06e6113490181b6832309fc00580750f7607340c181d30dee06440db88e5019209a4005807504fe1d0405d880f0eee07d448e80f30822000473484f503d629bc5318a5d030e23ac4d8898b08c640643b4868283c724ac1f68e190c5e3b6a007c88d111e3ddc81983d3001e024a0c8c40509b90506005807504fe23940a080f18f821d0413480f1048213d40818ce8828309fc0058075101e1d0406488e5028201d413c80a50176239442e826902a706dc0e981530fc20a144a4415388aa3fac17a8092828332a413440c991ca002c03a880f019206440a082431fb21eec3a088e502a607940f08269222e10ec93f415391ca038c3dd81950e821dd413484f501aa054c1f684c10911054e07187bb0e8213d408080d5010202cc1f686110982117c31a414183220324005807511ca203c13f8741078a2cb43dd8fd9084e06546ae846b0b42054c0a082e5058213d20a0cfd90f761d9c0f1927f00ce05041fb42e5a1ee0a44160c081029608b41fb429199e60b9477e41538f761d040a983bf04aa14aa13fc8e5048509563a38ec0832b1d14273877483232474064416384d20ea47278fb7199a0a420a9c7410f824ba2064c8e50192090a083c5e51f6103260648093081e03cc0058075101e1d0408388bd165a1eec219877522ba18249794107820e0f143a0880f02c62a4c37186e51c4e1eec1df82150eea012407184e70c26183446f910b02da054a0b1c107101e058c4718ecf1c4e0e0c455416391ca0f3413a86591156393c7db80fb0322033c28a8edb04aa12f2083c0db107e22aa064c40f01e6002c03a880f020e0324052883f113e021c3a082791c4e2cb43dd8217232a00143ba864109ce06540f6809909e903260db81d3081e03cc005807505821f84064827f02c63c7a13fc40f05821f840c1800b036e074c0de81cd07c20ff2064c2c10fc2002c03a840f01e606dc0e981bd020e073440789d513b226c4510889f0192021c1fe83c503e240a20b1c8e504fe058c0c640c9917a0e2c44f80870bca03241f642c18306002c03a840f01e606dc0e9880f20ca115420289d313a2227c4c68a6b010e17941eb8741165a1eec3f487751aba23ac27385790581103e47288cd0231100608381b703160e5404581d487fb105c20c805287c3203c2bf858b0b22161440b80f3117a10cc47184670dee1c94838868287bf07bc49543b1843a37043b6877c87371afc029433780ea029410e83a108ad0b3e219915c8237179432a84ed210a1c5473c883f02360194266424f89ae121a0b1c741117a179451540ff8e821efc1cd90490a1a03fa098c1510801039e1f183ec80a7014c41040a9815227f202ace1301ce08b2015c63d1f69006e040822d049d002e20e82430eaa0a4c00d800b0bee060c20e81d300aa00ac135863f01de04ae3e2819304d100ae0e986af0fb21bdc3f08815039a04ac4fe8cb714d6262c50e86830d0a09a43f3855f025a10ac0db88eb08ba00aa095c6af0fc21d5419485ff0bfa03bc26382690a1a1f1405a88bd0326024c06180a5086222741fe8de7008a3b941ba40558eaa0a4c00d87e1001617dc20e880f0256015422683e3117a04c448e827e82570f8c45e8dbf063218ac44b847f086a1d2c0338151074a04ac066898308be0a8a02ac75500160f8c149801b0fc222f420e81d3101e02940b189d5143e24740db80550d5a047c04989391e3d0a9e18f8b1d08f609240f48368823f09a41f1811f08be11ec098405583a6)))) (q (q (ReplayFast.packedGroup 6 0xaae04f83ef0e9e200a149c74d1d29085e32f82168333197c6a78df90332207a13fc05d0e92027c191880307f20fbc1f5846b001a109c08241a38e92219c0d1421b8436200a11bc09f10060c9410dc3eb00cd085e6a7854683cf297c49441c590de4b820d6c2c5034b244413441a387f2200a0d0c7411ab9066632f842e82870fac2464117829205f2054c6b9026a02a42fe4085a4ee2a5c1b5406187961232005c00b0526240c121400f822e002e0428293038a050c10a8df902ca021414981c502861d043dd8065101e002c0f381f3001e01847418237174901860428293038a1d043dd880f0016079c0b281f30102353c407800b03ce0594007808505261eec0e2874103e6050c03092d10436085457e885b01e60664040822d01063a0c75481a30176075405281fd03ea06841ba848d1e621f820d0c80f0016079c0b2800f010a0a4c3dd81c50e8207cc0a192d104362bf442d81b701e60664040822d01063a0c75487d903aa02940fe81f503421f84260845519360bdc4d6812d12823db20d1c0830e82065406a8033112e068c0a580b305ee0b4c260828506d5052e244814b0981068e20a81a50cee112c2604143901e0214149800b03ce05943a087bb038a07cc10b827f001e050c44a81a30f2e067438586210e7d068e407808505261d043dd83930f39050e407800b03ce059404282930e821eec0e281f301060664040822d042e216c7418ea9001e068c4cb879d1c3234e475081a10982105417b81430ffe12220d0c47d07ee06940d0863a8347020c7548797096a035444b81a308fa06b41fb41a38982105417b81431cba068c1b8427f901e002c0f38165010a0a4c0e2887b042f1d043dd81f3010232a418a88890bc2177c39d8e8309722e920f9ccf319523d6400685db1d2e22220e2c08524ca0a4a0d6c1a106e106660428293101e3f64042829303ce003c0b2800b101e06b40cc87bb0e8213546ae821f0e163a0c08181c509e212e467341c59a16392427282851d5a14920d6c7bb0e8222344478e831aba087c081870b174a18ec11b8d0b1c920a1419f836a83332cb47ec82cd0706116a0bbc00d19e64152042c91b0015003e005891b0016003c2ed816503ce203c1498117010a21743a087bb0aae22241648314822f090c487800a801f002c396800b001e045a0aec7b520b5036600a874b0a2637e4262400f8016246c0f3800b001e087c06c400f8016003c06cc90f0485003e0f38103030e0364005880f02ca09fc12a80f30d5a06dc0c181cd055605740e2817703e606b44bd844d050a02343f087d9081633d43648a6314ca29745008a3d14d625040cc88eb07b2003c10b42ab8f761d0413f825511ba12ea13fc06500c2365425d827f0e6a2e9213fc45904cf090c10fc74104fd03660f3800b101e1b7c37086dd22820a4c06c8fb71b2a194c31a8267174a0bac10f827f8f7613d210fc5171a821ad430d821f2371099e36e86e10dbe3654668425588121034033424b8026495a0ccc0bb0332180a113c14305ed085e37f85b283d71f4c1d841e7801609d448787d88333131c74141659246002a08bc91b052504560978fb680a7074c71e81b6801f1a047a881168017002c00789110fb1002e00787d90016030448180f30306205c40c8053101e045209fc68320e21c8a08dc25f09ce3a142f2865904be44142d184cd21ea05dc10b81e6822b09342f2845903a601d448180f30d6206dc0e680b10fc233d45318a671362288408a87d30116065412a80a501aa04045258c5b1f6e18d4049804d0c7a06f41c58f0308a242241978728822b074c07986b1036e1f8467a8a6310e2102c04381d5022a02940fe8d2f03ea130c35a80ef01aa046c049804d03d2408c113411b9c9e49647db411583aa074c07986b10fc233d4534893f14c627a4438835302ca046c049813f03e203bc01d84530f5e14041bb40c1801e1f64060890301e50306407800b001e1f6402981831032205c0cc80a500ea092c0528183102e206446681d3001e1f6422c80bb0d5e06dc029800b00ea0734407824d01621f8467a8a6314ce2804510826703d60454049826b037a38f42ff87290dea030208ac3a320fa0452133c0a500ea0cf41cc83368497074c0db87d30fa203bc12681eb817618fc0ea88cd08b21abc1a980b10fc233d45318a6714d228044388a21127e17f42a584c70e2a04540498377127616c471e4199919a074c22c80bb0d5e06dc0c18075039a0cac6d78a5d1316093405887e103d606643e987d103aa050407741eb88b21abc3798c5b0d0a1a0c82e82d5026e1da20ccc1d3017606dc8d8809301f6106c1958075033207540fe81411a5e03bc0fa86630eee224431a419983a602ec0db91b1012603ec6d78a631362280420d8075039a09541d683651bf203bc01585fd1bd2131c264872f0eea0a2c7c7844d0f2905060e9863f036e09f40fe8daf200634bc53180c5017a280481f801e80a7002c03a8741001e1f6440781410f763f64186885b0eea2bf40cc85b900a50666164888904ce34e20c4c08d033105060058075001e1f64407832b077a032613c87410f763f64186885b0eea085c1258afd095e0ba444480538a661682007c00b00ea203c13f800f014a032402982171fb10326005827f001e0294407807502820c5c74287410f76188c3ba40538016) (q (ReplayFast.packedGroup 6 0x11542028331240626b417c8a6b09222222039c073002d01e612180170f7620d40ca8b2d117a10cc19388e302b224aa039c7bb106a3a0c7138b2d0e820f3423383cf11c60f94166819702ea0b541068853091618944a3879e80d704dc941404f86fe173a01ec5e50312025c04680d511fe144c11a863a802f240c00b402780e61ca439386b30a5a0baa00bc0270bca00f400b891b000a00940db80a500ea1f840e98455009e1bdc0358a7114ea26c449f8f7f20ca0754049836504d101ae13a88eb04862114035404f802e195401e8467022609d4027824280d7329473e850d1ffe185c0818e1b1ba212f4080804503b5013e02780d507de02aa01ec5e5007a009a020c28d048500f600b8025117a228444f8121010e185c51540178bca009c00b8005008200940db80a500ea00f40d683890716075404982f5048500f648d80ef04d200f431e81f1187603ec7da85c5097a067c0d5894504860b4476d80ce807b001448d81d304d21f8405281b7048600f45388a75136224fc7bf9065060100f6002891b036e1f840e9826904861bdc22a80a511d62114035800f02d6368403c87a303aa0e1c69182930f3e0bd406a81010a2a024c1b8803d035612f2035c7e1117205b4083874903aa0924688806b1c9e024a0b5c1d30dee06dc3f08455080a073400781831b42075417a8093046206f4832813713aa2764364897313622884417816a82db22e4120810680d7418403588968083005c002891b0bee23341e68467036a1bcc02081f1004a024c0e681b7014a01d43f081d3071606f4202906513aa27644d88a211bba0cc41038222820f1d241c3816c8083119c1e688ab020e423c0dd4017802e009a01bca2b0e9a093a00bc01704d206cc1214017802e22f448d8025008219642688a2b1f6e30ec07d85c5097e12f401b82850a49010600b891b004a01d400280ef117a09a4515831f001e227c043874b0e9a093c0808041097a0d8c04980a5036e07a40ea836d0f6a00ec714822b1462267c478424f9456153c3a5847b08fa0404076cefd0c75005e00288bd08ce06d4216845f002e0fd401280ec847b14a4291875c802f119c1508017104a0fac16742238e46162416041b5836a122c2468659209a423c69841ef87d605f40eec2b7029e215a0dac3cf212212320cbc3cf02fe05d40abc1570c39044e1e781130c3105ce617880882af05f47e9848a82270f341e781bb036a185202fcde51db5006e37c86f506ed004e06c8513094a17047434005804a055c0028903117217942708242800b004c0ab8317001e001435686df08ce2a4c21e883f00ea226c43481d503a606dc04981bd12061f6437b801b048605cc499401b8126074c07781f100761ed43918a1f12e621c408980b51cd900461dc8066800b246c0b4801100360c2c002401b8022006c0ab831700be20f454080dd069e0d2c1d08223002a179412e405f8022240c471888b1266090a00dc8350036222c46740118306240c3ec81d3036e024c0de81cd002603bc0f88011080610c400287e10afe20ec22a903b113e274c4e889d9010e26345358a21165a381c03a81970dee126c4758231109e0f5c09b85b3050e12aa008c23d00ea240c0ab83170bca004441e8a8101ba0b741a7834b002a017a008c15703e203bc0c187d903a606dc04981bd001e07340098dbf11c61f841e681ef08aa077405a824f03aa00ec3da811312e225d44b788711a1a26344d282bf14d6275450f88eb0de2162470383c90eba1fb414584cb0021093e3ec831704a20e8419b41dd911607c407787d90126003c18b916b1a620d3c0ea84c703ea00ec3da8765144e28bc5188a6b13da267c475815d04c20774121423d9206055c41a801b111608f406e8ce30c8108f6481801b111620d41c88d3106361dc427386410132099a0b9c655194a245c0b941698bca15620abc121120622843ec401b906a20fc305919506ba1f74471806300ca0d14567401790ae4772009c025064a06dc009824f01260e540ea8f5b043a4b041e080dd1ec60012009c1b7064a004c00b81d5072a024c72680db113619bc1668005152605a200bc373064a004c19d8a93062e179400b80dd0616019a00bc34b0c3a13a40024013920606dc192831706e6179400983cd112e005c0ea83551f0a0e5407d8092802f119c1e685e5064a0c5c1b984db008e005c218800500361874453908f09c60404246836d047a117a00dc317088206ec13b844300f5005e192831706e622cc1a540138bca0c940db831706e6055c06e80db0126011c1ca81d506762a4c17388bd086232347958349002e0aec349801b00250cee21e886885cf06dc3ec832502ae036c049839503aa0c5c1b982e7066f0aec19b807906d23724253838704850b9e0db832502ae036c049839503aa1f641b9844105ce0cde68c818c85cf07543ec831702060b9c1b48079913e01e2173c3672156123a13bc239237e0db413b81a705ce123a0abc5e5062e0dcc74d834b059a10c4002843f152622ac30c861d0126138c1ca81d5114e3e5c080834302ae02ca192c18b09b60c561be89e1036d0bae37c85ce85cb39f41ac886f19590b560338a930c3205fc47142c588ca0a1427b40ab89be02aa160c6cb0ad6284a0adc94b084a0fdc0ad83ca857b1adc633892c85773a148f5807a856f052415588f302a1) (ReplayFast.packedGroup 6 0x74c40e816103aa08140b180930172047a0b0c3130f8e0582002c0050521052e002814a8237001408d418d800a13020c4c005095105ee00282ec8073001401c40d1800a0342058c00501610136002804c82eb00140bd4119800a0462079c00501e505ce00284468287227c3ec40bf8bca027c0ba814308d60fd40b940b9800a03cc05287e10822073405f817d11a60a741638a630172081c4b9837e82fb207429040bf88221b0c05f8dc682eb231c0ba8143084e09b41fd829b064e019c1f7848102f905d61e58483104e07ba0b9c3f905e5047e01d811e82db101c1e7873f223e122c17b888b013e455c754861480e70f2c0394161901e181c16d885315463e4c16b402f8f8e199c2f08d770612058401740559266329432a805482271f142f0811282c332947e38cf2825717843e28c86821f043c0b04009800a002401280f300ea029405d81d30d7a05cc0d6816d036e07f4095838b1b5e075422c809314c62804194836501dd05ce002802501e602ec00481d30d7a029403a81cd02da06dc13e80391b5e060c5318a65140228f48d880930256116419480c51b8e34bc07780bd08f207fc10383c30faa32240208781010d04ae0028025036e00240e980f3014a02ec35e8daf14c646c404989730072003c03a812b010e446c793826901de0d940ea412b800a00940db800903a603cc05280bb0d7a36bc5318a01025603bc14c863f0bf904ae00281b703a603cc05d91b10256024a0b6c9110486002401280bb02da0a6403a8269000a074c077863f01e61af4052816103aa08143da8cc082c30e9c0b0416d804a002405d8911048624440528269000a03cc0e986bd00ea0a341378a63140226c411f83da82c30244023824105f611cc19a4009921e002412141498d8a0ce2062c4230d8e03146e3414382922a2c0ee4009921e009405d80a500ea002401b8269000a197c07982f501f60754024813f1c621adc7b281b6827f104c1f1863480870eb4021403794a61f140168cf31521002648780250176024c3ec803709a20a3407780a500ea341c0044037804a003c1348025012602ec05284d502c200dc1c58923036d00de26a80a5018600da004c00903a900de00280f3057a0a7420983e3006d00c62098030806f0f2c01b4005923a001209bc7a90f6a021c49980ee823f26a4853411793360982089c6670aa503662388084812b0bc44a782b4811b023423884fe811b1d246f38e0d02e6357a032c5e5122e225a02ac983083d014e2cb849e808300b44488c8e800b240c00240218742087404a82b51ef1005e18b83a100fd0016002891b002e00841348041004a06dc05d805300ea090c7138d07156e24d2029c0a50fb2074c37b86af1b76024c11f82428083005c48d8005004a074c05d80530c7e0104077405384d20c5c00b882500a6090c67687bb0726018a029c021004a09a402982428043005c02a826900420f8c676402180421d0c41288b901aa0aac1f792b510ee20aa031c8530a71015600b8005004a06dc05d807504d20154052806500421f84202824300c60a34077406583fa0754683824280c7341c71981d480ab005c1348243104a22e4429874909c2200c23b846d11724654031811311220192010c82511720774010843507d607bc58683e880430c1418f88b90866363c1fd83ff07d211f414d800d00ce0fe423f8116802f246c0028021106a009400b80ff0485005e12180251236074c00280bb002e1abc3ec86f7036e008441a826900aa02946dd80931c4e1eec74181f5098e17f465b8a1d0e4217340d082f503aa07f404687e1117a0c7c14281e280ab1f6412180bb03a61abc37b8183039a20d471387bb0e823a0c02a84c70fc217f422a89fd14d625044c588eb0776128c427884d0791005e0108269002e090a060c6bb055d005e1f18017043e0354216810319cd008648d8005004a074c3ec80bb004209ac31f80ef04ea0bf41214021923600940e980050176008435787d90dee01d40db8269031a014c0528dbb047e024a029c91b03a61f6437b8005062e00a4049812905ea0ad41ce82471d7d00a60e980bb0d5e06dc0de83f100a607e409f80b5143a131c14c8555134a03643e2850d0d0a38640968df904b500861218005004a02ec48d802107c604ca010c3cd004a01d448d8005018202ec3ec81d3036e09d41f18137014a00a44b889d300423ffc17a811f01de07546d087e0804302941f181d3036e024c010906507ea117c3f0828505c60a9a014c0750176343465b89af02d637a4049838b0186367c71c860103aa00a414c83090a061d2c04d413787c60f3403a80bb026e050c18b862b112e0fd4216874b0252016467981010126331c0ea816d01de0a54065813b0f6a18dc51784fb13da416a0b6c7c50a1a1e7a0b5c02d05ea03bc09d81d482b31ca43e588151bc61d7a0a1c3e3079a0c5c09b889705c6117a09bc62b062e099444b4113917210d40a14107863e0b12073c6b9246501ce0a784150915019645c883100e601948ca403187c6313a017c50d0062353c01740ab88f60a14433851509f20d1a03cc4d9214101ce45c88310435005e1e680e6800b240c00b8005078a090a002c243004a01e43f087d9000a02940db8017123601cc0558373035a0e2462f81d48157074c37b8741014a20d45968e270f7607d46ae85e3011b))) (q (q (ReplayFast.packedGroup 6 0x3bc01585fd22fe132429681fb009501462de80bd03ae2cc432386510ed217e4259401fa3b23edc00f8e4f0e2e3502027c741012e3edc11240498ba60cba01fc003003a216c57e87bb152a2a143a08c8f0bca19641058081038a364c0bc80cf0505007e3e884ed007d0076001801d004a09a412180f3014a1f6410f810300a206dc13e801f009e02ec02486b704e6024a00fc7bb0e820734079875500a604fc00f87e10c7a194c049800108aa02ec06189d3018a271c502800f0b1e383c3f287b680a3248c00e400788fa001a024c70b01021eec3a080370cbe072407c81990c721264112804903c2048c29c91bb03020142027c7bb03421d0459683c50bca194c217805f01021c2c5d282170c6a011c0b881a703363f1c108805500b608b40f28215112e450422d8067031a05fc027405b8f761d047ec805b2179017e3dd8653085e06843a08cf3001a2c4493f8b1d00aa017c495818d00e6026c547883901a6116a04dc7410f76452c1748b1d1fb2222411082cd0e6e013a039c7bb034249fc02f892b0e8200341748cf30bca04f42e483c680bf1eec0d0927f19e6194c21785e50e82029c056845b21e218d439582c880b71b84505405387961eec3a0841307c63574029819300b6053c03981c7081a214c411823680b71eec3a083570261014e3dd80530e8235741f1841300620f2c58e800d029e01cc179840d04aa3ebc1c2405387c60f2c203865325e6185200fc3e30cbe359c54a813e803b000c0128269048603cc05287d903a6087c04180bf0d621bdc00f81b704fa36bc6e38d2f14ba02d40fa898b0d061a142aa815f00a602ec01c8153030600740ea405384d2090c10f810301061eec3a085e50b5a3f5c50582c3075e017c0c6401f804a074c3ec80bf0dee09a41218003043e040c0c38083014a03cc24a80f108e2075476d8df9003e02ec062813300b6014c8c581651f86024a02dc0f30d6202940e687e10452000402d91312112298c50e82010f4a2804060401f84d2090c001821f0206020c2388edb1bf2009407881d503a61f6405f86f70f761d0405280f3078a058c02a8fa9012607c40c1816509ce3bd490f8d8b01aa026c1618a63143a156c2b0843b010a052c4d881b9003e31dc1af40bf84d2090c001821f0206020c3a0802503a61f6405280f307c610b431d86350a1a144c31e80ef01aa01740db80bf01761af40a98daf03aa298c0a08a0122fd02fe1f180f31f6e225c049809f0796003c8cd87e080bb09a412183e3043e040c216863b0a260354286863501e23b2402e80ca81730f2c0a78841002a071a029c7bb0e82214c49a8823118e09fc4018ab722ae1df461f805280bb1eec2f28741043e3ddc0c98103085a035476d86351f52122430880b280ab24d455b8fd6807f179432c84491cf24b8a001c003121e009403a80a5039a03cc001871d001217dc13487d904861794329836f09aa2e940778cf3001a09241c380d500ba06dc13e80550fc2000422a89d322be127417c81af017207541028f7f1b421ed47228d2f136626b4005881b0d5a059c63889411972080c6eb865d0ec200fc7b68631098e070c1b6861f03b20b4a05cc0090ca617945d28cf306de0034124838709aa1f1c17a8293008e040413d86352116172202ec9230005015618f85e50ca60dbc0838ba5050a021400682e3163a07a2028c87b0e7d013e1fb904d21e1009e2348e56800700940e980f300aa116435880a500ea0734004804f0f46008c007818304de298c5328a5d14ce29a44d88a3d1282262c49f8911036e09f47b38d2f1b8e075410381ff0eb2017417280ef10b61b04542809b007a048400183d100a2158401387ef05be1fca028c4590172191c028855b12fa063a013ca210ac2256c3f785b50a3a146c2c980268007026c4d8800f03a603cc0e685f70fc2113c71a82710fbe034409c80030e7a13ec4ae403d90b600f44458ca880bb060c007845901e6021c12688490f0202c408a87f119121f8404982890ac201ac8e5804a809f00940798055014a01d4004805d036e09f401180f303a611643588daf14c625cc007875d14d224fc69781ff040e3d9c0ea81cd009e0b94077893d099602e642d86c10f8e2a1404d85d9134e295c255404f8306003c07981d308b21ac46d78a65147a298c4d889731ece0754043824d10920454058809301a21f848e58f0308a2114c027405d9222015608c80250fb2029403a80f3001201743d18143010e02e405f87e1023e075410287b5026e03bc3a6874b0c2e329428680551f8e495c2e386ad032a053208fc0250286021c0878268817f0094052807501e637c453189b115d2075408784d0817301d4079800f0e920a3409b816103a9017601281d3014a01d407981cd0012050c043805d001e060c93d80b904d20a9407582c7146231c4211899f14ca49e46f985490d5a26ac02a80ef092a0094087918b03aa072c04940b9804a029403a80f30fc2104408f405d804a002403a8143010e074c05280f3017202fc02e8ef514c625cc152875e80bb074c07986b110a60a343a48075101e0584191805d03ee07541028105032b100c6974105918e1d2450a814d0f420d1c1c38efd08d6041205cc02500ea050c043828d014a03cc3f084110172047e15282c68173009407980a50fc200044cc80ef001201d40a18087092a) (ReplayFast.packedGroup 6 0x302066c0cd0fa6065c1f98a8f01ba04920adc00121e1055e06980d101f603cc0bb846919f6001c6f383f702b6092a07ac3cf079602540c0818f0e9605440ab40118f8e1794329842f029a00d4008823b052621f413d402b8e9203440fb83230055009e06880271bce05da06dc1d101e9014606d88ab0bca064c028406982da04a4083806907ce28aa032c0d307960f3c44b400180ca000200bc0170001056e0ad800083331004000419783d600020cac39d000105a60b480008237046c00041298252000201fc03f077900d601a800081fb03f4000419388de00020c8c69f0001031e0638000831f245c0004187838200020c0c62b000105ee156800081130224000417986360002045c08b0001049e093800082ef16bc000406980d200020b8c3c1000105b644d800082cf0d54000416191b600020afc31d000101ee03d800082a73a14000414f859600020a6c29f0001051e320800082873ab400040a3814600020a0c37b000104fe6268000827b0eac0004139874a000209bcc37000104c652a8000825f34a4000412ba49e0002092cd170001048e62e8000823b346400041158c8a0002089c4370001043612f8000820f3f340004105876a000207dcceb000103e67b8800081ef3a8400040f592be0002079c39f000103c621c800081bb037400040db81b6000206bc0d70001039e18b800081cb0d0400040df86a2000206cc34b000103561a6800081a70c6400040d1884a0002067c2130001033610e800081970e8400040c98746000202bc80f00ae181a062c90f04d5030e00085e5062e22c434891bf13be0e041b5405980020c5c02c40c18bca194c44340bf85b2000202ccfa705e20ad46e48ecd048e37e407d8ce700b102f61b080008167000418b80d8815f0f8c1fa8ee880ff00041d9807e815b000442d87bb150a3a1457e874104f2087436081c5151e089449580991df9029e1e78080814b14341f1842d0bd100b62f2802c813b00fc000880f077a243c064404b80021eec7568e831f5e1eec02e82551fb23a0c1f48741012a07cc20a804b05ee019c272814a8137000404b87bb0e8237e408e8190810b00041cf83171aba3ddc042409780021eec3a0827905c208741408c73151d01f60008b2d086e1eec02e806701ba0c6c071807d0e82120430e861909ce3a140a380b31aba18a40c840959d3a0002009c0010bca18ac3298615006a1b7400940198002179442987490ca60dbc14f8ba5151605dc289803523ce118400c405980020b2c15a824700b20334840408f80020f8c429809f0e92020479d80df070e2a141f787c710f2322a040c001013e1382039c7cd0a1a0c246fc891880df00041cf831701b2027c0d1405d80021d0496840578bc21f143a4885305b634d409582e90139012e12a8415044d010e000806b062e17843e2866700860174022811300ae0a3c037818d009645043048613076e3dd444b87911111012e0008667062e17843e2804b0e9a091c93f819d03521cfc33b8eda80df199c2f087c5080e05b4025841524fd01ae0008241074202ba02ec0010bc21f143338d77062e1d2465c806f048e012c071807b075e450454583b705b5010e00083c5062e1f14021805c80bf091477a8bbe80bb036c1d184cf15b500ce00087c5062e0e7c26787491a6a08cc037850700660d6a02dc0010e8206840c8405580020c5c09480f480a7185c49940518d5a09ba027c73100010086000808b0041013600083a308b2046c092404b8002199c04740118002086410791410021012600080951c9900fe1958000805704141508378803f3bd446886b717c100761f1841311dd002635b8f4b11a1000600081ad003a002400f8025014a06dc08681fd0716217c0ea83070125007e4918009803a00040d68009004a06dc052838907160c02004c911004a000400e81ad021e03dc052838f01260dcc00487bb003e1f8418f838d2422133c42e84751ff9007e01280a50012007c00781830fb2074c0e680f31be2017452e86b10dee262c251879511d21a9a00fc01d000206b4087805480130094000801d035a043c07b80a5071e024c0b18008803b090c4878001035a090c01180b1072e11641b9801d000600940bd830303fa06dc13e81cd03a6060c00787e103aa0e2c65586b10126298c5328a5d140228f44a0884900d60d94077812f022a039401580bb202a32c407385fd065a06c426487851096012c14581de803b090c1cb8001035a0024001802503fa06dc0ea838b022a024a001c9110485000600e890f004a007c049800300021d0400e8c8f10b62bf418687bb0046003c079839708b2074c0f889110d6206dc13e81bd1b5e3714697820914d202d40fa88c3127e282c3f08e350552048200fc01d121e0004001801d10b62bf43dd80250e82323c079839708b2074c358891104fa34bc0fa804f007e0892000c01d121e0094001801d072e007c04980f30046093405887e1000228744e98411001e073422c81d30d6223645318a0113623f0419883331e0602ec05a830f01de07c448881b7009a06f449d84511cc2378c024401f921e00941268911036e03cc01180b10fc200044e98411010e003c0c181cd08b2074c1228dc50d623f945318a6514ba02d46978a01136228f4424801f01763f8405e81b10f06212c2e7805103aa0c841b2812f1bf2)) (q (ReplayFast.packedGroup 6 0x2ec00181d300721af40c1800f04de298c5338973140221c451083e3001a04cc04981bd1c7a1ca437982a301d20044077829902763fbc11e83c30ec6075405a81110f4607d41b9818b017a045405c84f4802305d401281d30006000422c8005036e00e405d86bd04de299c51083e30266003404981bd0e5217343ec8e3d0de629a449f87c50a1a00440ea804514da426c2a687e1088a360c0304011800601ac134400d82ea009400281b7000200e422c80bb03a61af41378a6312e6003c03a800307c605ac134400588b209a4491802502ea01d400080bb0006074c35e800501de0a6431f800d008e02440ea87b50786060c037880f03cd00360ba80250002001414c80ef03a603cc07380750176000c094852f03aa1ed41e1818300de027c545808d01ae03c406f400581e6039c00187c5099e0fa402a8001021e02cc05291e307ea04fc91b4001800600043dd805d018205d40128005036e000c0008b2d0f76017403380dd03a6003422c885b013a0c343588afd0022048400a85e50236057c2c38012802b05d4012800300021eec06e8b2d00ba019c00281b7001a116404e830d10b62bf4008812103a61ac406380cd0027024c04587e080231d042f282a90129003608c8005800600043dd805d0182000c00083c50f760374596811302f22444044807d012e017403387410342298402d809b0b420264002882300fe0632000c02500060084049800d0022048400080150e9a054c009890f02ea00940db845903a60ac43f085e5124d0006006890f02ea009400880210026062c0db80e302420034011800f00061164049807503a61ac415881bd1dea1f845318a6701a6230c4b98871144214ec000817b05ca03bc0f8893b0e4608f4379811104b203a4076401392220032008c02502ea003401180b10fc2008448881b708160d4c00784590126000c487803d00a6074c02f81d501de07c435881bd14c629a47308871127e006a006c269004a010c001802d005e009c00880d3004200641b785e50ca62e940098285029a33cc006888b039e092482a8f59070e0dc431880351bae423406791408087014c001402d8022000c0168268805f248c01340138bca004c0ad88970dba443a013c02704d100b61e783cb014e01940c080f5031e1d2c241848102a204e4033402780220464001810f004e055c1e54011804a1f6413a802500ea00440ea8003005a00bc02180ef0f6a039c0db87e100321794329800f01a2131c30d861500020634203402f84d20124008c02d000600840178047002100b608c8269005a012600180f302ce039c07c80b30bca020c42e8515012a386c097899300f601240c68a8b052e15c427188071bce048a024c3f5015e121430782f6805b05d401281d30fc21f6401080930006047c0db802d0242062c158919b011e002a016c0bd0005008602480211186034c001802d02d2043465f85a30e9613ca010c049121e05d401280490046003c22c802100ea000c02f8a6312e601340ea802d021a03bc26380e0809b0124010800310b61f1c36081270cb22a1401a404982ea0094026804903aa01d400185e5005a0434028819301de131c531800f0f6a4662026c269004201240ca80028093000c024806904d1012601080250fb2000c05e8274804324440b180038486243c126802502ea090c011800f08b2021c0c1806d0006007c5328a3d109229a449f8a67144229744c58941017601240e986b1036e02c4010804d0fc2075404980c508160e543788abb037a152c0278b4c80db00940ba8243009211640e986b1000606dc011800f010e179408d8093033201b4090808b0fc2034c066816103aa07b40b8822f01aa036418781f5080603bc46b87af0076045c531408b82ea48fc4a1406d804a05d400181b703a606f402481990486116435880870046060c00780b101161f840ea89430816299452e8a69147a25044c5893f109240f43788abb0622013e17f80fb004a013c2b08769026a05bc1ee80b704c5013e34483d50fe50126126802502ea090c011800f010e01d40e980490176446c07780b10fc2013c012817501f6090c011800f010e01d40e98003009202ec88d845903061ac44688a65147a21245338a2114c628040db8093018a06f4177806d0a9601dc0d889f5109616ca024c24d004a05d400181b70486008c05887e108160d4c2fb800f08b2021c0c181d30d6223445328a3d109229a449f8a5d13162504531887112e601d42f280c303aa01243d492ad01263d141ca81bd0de22aec26383110b7a095c4b489e5125e18f4326861b0b0602d434480a10211030e01281750bca000c0db8243004602c43f0840b01ce003c22c81d30d6223445338a2114c621c44b980750306021c06d80cb012606f406180ef008e07c43d3893b1cc203ac11e86f303ea04ac06a817f016a05cc0858137251a03a411c8e030c7601ec28786908187032c32a80c281b703f40b440d182ea499c89c404980920932013c13101a211a450a80db004d03ee01281cc81bb03740b88a8f028d03966fc8160800f1eec02e80170e82034c10f84d508fa040c003870b0286078c1b88a6d1bf2052c1af80e5084101fe06887bb00ba2cb403380dd02f203ec069807f0e8224ac02d8a61229a061c0a28140824b005c3a087bb10a6094c83581550f3103062f28653029a) (ReplayFast.packedGroup 5 0x890f001500061348001000600143dd800d028637e4005800901ce005c0928007043e040c07b870b031a29b40258489017e2a3a006c00b000600143dd87410bc200dc32d850d00e64872005c02502ea03ec001800b000a216c57e8001017611641868009036e00e400781d30d7a2344534893f14ba25045318a0103061eec3a08c8f150a03bc0a180ad02a618fc8bf80e503aa24ac2fe916f0fc2131c26480b508163a0c54782a902420c5422782711c8a1e3c1eb400b823200264918911004a05d43ec80010176074c35e8003000a025c3dd815f0016062437b800d002236944948009243e02d4531812d143a280439185fd035e131c0c88e8320d624ac547818d08520612008c0250006001404b87bb00ba203c0b2893510a6018c0158946801b009400280030f76017400080ff014620dc082400b800600143dd874107c602141344005800a243c0058268800b05d407d8025000a000405d8011036e00e400786b711a2298c500800d22de02d403a807914d224fc5338a2112e6002c09081d311421f6400980ef0306000c3bf8041191e024c0c588930e9a06f41778e3d02f601dc37a825113f205644e087b88023002c0d2400d804a002c00080bb0006074c099863f112203bc6478268801705d4012800100ea0014006800b002203bc00980bb0d6e243c00a88d1139e0752009c02502ea02ec0e9801f1a4a0ca2008c025001a000c03587c501ce001400082fd09aa143404980a31c3200a46fc86f3054629b4080400b82ea009400681b70002000c005803f1a0e00e40ea805701de0a64008802502ea03ec03a87b50002002c01c871d103602ec00286b70006024c0518395007617f44328a0302fa27ac5414011804a03240a780ab00b100360ba8025001a000405d80050d6e23445318013002203ba009c0251402001403a800101760ca449181d2802305d401280010176000c02a80a31b4a02d40798003021e02cc09e8232801b00940ba80fb0002000c0058033053203bc68381d5007e1f64429807510362074408880f01e6125405d80050d6e1dfc49180b30056074c2d587e106521bdc31f89fd140632dc50080a90d2e29ac4c589eb143a05f433589f1148623ac3418723130e01c42b181bf09620572002c45904d200940ba80fb000200340018031053203bc1f180110146024c38e8459000a06dc03a80bb0026003c00a81d5072a00ec3da813b029228bc6388d0913da299415c8a7f0ce60aca00ac0250006047408380bd02060d8c14240138102000a008c025001a11643ec801d09a100360ba802508b200140db80750002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458746 : (runProg 6 (evenMask 217) (s2458746,get4 s2458746 0) p2458746).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1807 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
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
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h59 h107 h120 h122 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u43 := (R u107 Z2170 107)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458746 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2745,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z856,Z3710,Z856,Z856⟩,⟨Z1480,Z4142,Z1480,Z1480⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u71 Z311 71),(R u128 (R u120 Z2899 120) 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1003,Z3904,Z1003,Z1003⟩,Z1575,Z2291⟩,⟨⟨(R u107 Z516 107),(R u128 Z3291 128),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨(R Z1186 u56 56),Z3984,(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1752,(R Z2408 u43 43)⟩,⟨⟨(R u70 Z677 70),Z3458,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1382,Z4057,Z1382,Z1382⟩,(R u6 Z1909 6),(R u59 Z2599 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2779 u56 56),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3762,Z892,Z892⟩,⟨Z1499,Z4165,Z1499,Z1499⟩,(R u107 Z2198 107)⟩,⟨⟨(R u1 Z379 1),(R u59 (R u57 Z3012 57) 59),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1045,Z3927,Z1045,Z1045⟩,(R Z1612 u64 64),Z2323⟩,⟨⟨Z574,(R u128 (R u120 Z3308 120) 128),Z574,Z574⟩,⟨(R u121 Z1257 121),Z4002,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1811,(R Z2456 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3517,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1403,Z4076,Z1403,Z1403⟩,(R u70 Z1947 70),(R Z2646 u123 123)⟩⟩,⟨⟨⟨Z164,Z2797,Z164,Z164⟩,⟨Z933,Z3817,Z933,Z933⟩,Z1528,Z2235⟩,⟨⟨Z434,(R u121 Z3143 121),Z434,Z434⟩,⟨(R u70 Z1086 70),Z3947,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1684 65),Z2343⟩,⟨⟨Z609,Z3341,Z609,Z609⟩,⟨Z1307,Z4020,Z1307,Z1307⟩,Z1836,(R u121 Z2516 121)⟩,⟨⟨Z761,Z3591,Z761,Z761⟩,⟨Z1419,Z4095,Z1419,Z1419⟩,(R u71 Z1999 71),Z2677⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z2840 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z975,Z3875,Z975,Z975⟩,Z1547,(R u107 Z2257 107)⟩,⟨⟨Z469,(R u128 Z3188 128),Z469,Z469⟩,⟨(R u7 Z1127 7),Z3965,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1722,Z2368⟩,⟨⟨(R u6 Z641 6),Z3412,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1359,Z4039,Z1359,Z1359⟩,Z1869,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3627,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1455,Z4115,Z1455,Z1455⟩,(R u120 Z2054 120),Z2693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2750,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3733,Z866,Z866⟩,⟨Z1484,Z4147,Z1484,Z1484⟩,Z2148⟩,⟨⟨Z315,(R u120 Z2908 120),Z315,Z315⟩,⟨Z1019,Z3909,Z1019,Z1019⟩,Z1581,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z548,(R u128 (R u120 Z3295 120) 128),Z548,Z548⟩,⟨Z1194,Z3988,Z1194,Z1194⟩,(R u107 Z1777 107),(R u107 Z2414 107)⟩,⟨⟨(R u7 Z688 7),Z3472,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1386,Z4062,Z1386,Z1386⟩,(R u6 Z1920 6),Z2624⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u120 Z2783 120),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3776,Z897,Z897⟩,Z1510,(R u107 Z2205 107)⟩,⟨⟨(R u65 Z403 65),(R u59 Z3062 59),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R Z1054 u69 69),Z3933,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1620 128),Z2327⟩,⟨⟨Z578,Z3318,Z578,Z578⟩,⟨Z1263,Z4006,Z1263,Z1263⟩,Z1818,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z730 71),Z3546,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1407,Z4081,Z1407,Z1407⟩,Z1952,Z2651⟩⟩,⟨⟨⟨Z190,Z2818,Z190,Z190⟩,⟨Z942,Z3854,Z942,Z942⟩,Z1532,Z2239⟩,⟨⟨Z446,(R u121 Z3150 121),Z446,Z446⟩,⟨(R u70 Z1095 70),Z3951,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1695,Z2351⟩,⟨⟨Z616,Z3372,Z616,Z616⟩,⟨(R Z1317 u122 122),Z4025,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1846,(R u121 Z2525 121)⟩,⟨⟨Z772,Z3609,Z772,Z772⟩,⟨Z1423,Z4100,Z1423,Z1423⟩,(R u71 Z2004 71),Z2681⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2845,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z979,Z3879,Z979,Z979⟩,Z1561,Z2261⟩,⟨⟨Z474,(R u59 Z3229 59),Z474,Z474⟩,⟨(R u71 Z1146 71),Z3970,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2377⟩,⟨⟨(R u6 Z650 6),Z3425,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R Z1370 u123 123),Z4043,(R Z1370 u123 123),(R Z1370 u123 123)⟩,Z1883,Z2571⟩,⟨⟨(R u65 Z830 65),Z3654,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1462,Z4120,Z1462,Z1462⟩,(R u121 Z2098 121),Z2704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2758,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3741,Z875,Z875⟩,⟨Z1488,Z4152,Z1488,Z1488⟩,Z2158⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z2942 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1031,Z3913,Z1031,Z1031⟩,Z1585,Z2305⟩,⟨⟨Z552,(R u128 (R u120 Z3299 120) 128),Z552,Z552⟩,⟨(R u120 Z1202 120),Z3992,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z1784,(R u107 Z2421 107)⟩,⟨⟨(R u7 Z703 7),Z3495,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1390,Z4066,Z1390,Z1390⟩,(R u6 Z1925 6),Z2632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2787,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z911,Z3783,Z911,Z911⟩,Z1514,(R u107 Z2214 107)⟩,⟨⟨(R u65 Z412 65),(R u128 Z3097 128),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1067 6),Z3937,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1653 1),Z2332⟩,⟨⟨Z584,Z3322,Z584,Z584⟩,⟨(R (R Z1291 u25 25) u58 58),Z4012,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1825,(R u128 Z2469 128)⟩,⟨⟨Z745,Z3566,Z745,Z745⟩,⟨Z1411,Z4085,Z1411,Z1411⟩,(R u7 Z1967 7),Z2661⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2829 u56 56),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3861,Z951,Z951⟩,Z1536,Z2243⟩,⟨⟨Z453,(R (R (R Z3179 u58 58) u61 61) u64 64),Z453,Z453⟩,⟨(R u70 Z1103 70),Z3955,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1701,Z2359⟩,⟨⟨Z625,Z3378,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4030,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1850,(R u121 Z2532 121)⟩,⟨⟨Z787,Z3614,Z787,Z787⟩,⟨Z1428,Z4105,Z1428,Z1428⟩,Z2016,(R u120 Z2685 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2858,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z986,Z3883,Z986,Z986⟩,Z1565,Z2265⟩,⟨⟨Z501,(R u128 Z3241 128),Z501,Z501⟩,⟨(R u71 Z1153 71),Z3976,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1741,Z2381⟩,⟨⟨(R u70 Z661 70),Z3433,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1374 u123 123),Z4048,(R Z1374 u123 123),(R Z1374 u123 123)⟩,Z1890,Z2583⟩,⟨⟨(R u65 Z837 65),Z3661,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1469,Z4133,Z1469,Z1469⟩,(R u121 (R u107 Z2106 107) 121),(R (R Z2722 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2762,Z35,Z35⟩,⟨Z882,Z3757,Z882,Z882⟩,⟨Z1493,Z4157,Z1493,Z1493⟩,(R Z2166 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u59 (R u57 Z3000 57) 59),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1037,Z3922,Z1037,Z1037⟩,Z1601,Z2312⟩,⟨⟨Z563,(R u128 Z3303 128),Z563,Z563⟩,⟨(R u121 Z1249 121),Z3998,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,(R u107 Z2427 107)⟩,⟨⟨(R u71 Z714 71),Z3509,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1394,Z4071,Z1394,Z1394⟩,(R u70 Z1940 70),(R Z2641 u123 123)⟩⟩,⟨⟨⟨Z141,(R u120 Z2792 120),Z141,Z141⟩,⟨Z926,Z3803,Z926,Z926⟩,Z1519,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨Z424,(R u121 Z3136 121),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3943,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1675 65),Z2336⟩,⟨⟨Z599,Z3333,Z599,Z599⟩,⟨(R Z1295 u58 58),Z4016,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1829,(R u128 Z2477 128)⟩,⟨⟨Z752,Z3572,Z752,Z752⟩,⟨Z1415,Z4090,Z1415,Z1415⟩,(R u71 Z1991 71),(R Z2672 u56 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u120 Z2836 120),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z964,Z3866,Z964,Z964⟩,Z1540,(R u107 Z2253 107)⟩,⟨⟨Z460,(R (R Z3183 u58 58) u61 61),Z460,Z460⟩,⟨(R u7 Z1116 7),Z3961,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,Z2363⟩,⟨⟨(R Z631 u69 69),Z3385,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1351,Z4034,Z1351,Z1351⟩,Z1857,Z2557⟩,⟨⟨Z792,Z3618,Z792,Z792⟩,⟨(R (R Z1451 u25 25) u61 61),Z4110,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u120 Z2043 120),Z2689⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u120 Z2892 120),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z999,Z3898,Z999,Z999⟩,Z1570,Z2275⟩,⟨⟨(R u107 Z507 107),Z3252,(R u107 Z507 107),(R u107 Z507 107)⟩,⟨Z1163,Z3980,Z1163,Z1163⟩,Z1745,Z2386⟩,⟨⟨(R u70 Z670 70),Z3439,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1378,Z4052,Z1378,Z1378⟩,(R Z1901 u69 69),(R Z2591 u122 122)⟩,⟨⟨Z849,Z3691,Z849,Z849⟩,⟨Z1476,Z4138,Z1476,Z1476⟩,Z2132,Z2732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2747,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3712,Z858,Z858⟩,⟨Z1481,Z4144,Z1481,Z1481⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u71 Z312 71),(R u128 (R u120 Z2900 120) 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1004,Z3906,Z1004,Z1004⟩,Z1576,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨(R u107 Z519 107),(R u128 (R u120 Z3292 120) 128),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨(R Z1187 u56 56),Z3985,(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1773,(R u107 Z2409 107)⟩,⟨⟨(R u70 Z679 70),Z3467,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1383,Z4058,Z1383,Z1383⟩,(R u6 Z1912 6),(R u59 Z2611 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u120 Z2780 120),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3763,Z894,Z894⟩,⟨Z1500,Z4166,Z1500,Z1500⟩,(R u107 Z2200 107)⟩,⟨⟨(R u65 Z396 65),(R u59 (R u57 Z3014 57) 59),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z3928,Z1048,Z1048⟩,(R Z1613 u64 64),Z2324⟩,⟨⟨Z575,(R u128 (R u120 Z3310 120) 128),Z575,Z575⟩,⟨(R u121 Z1258 121),Z4003,(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1812,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3524,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1404,Z4077,Z1404,Z1404⟩,(R u70 Z1949 70),Z2647⟩⟩,⟨⟨⟨Z187,Z2804,Z187,Z187⟩,⟨Z935,Z3818,Z935,Z935⟩,Z1529,Z2236⟩,⟨⟨Z437,(R u121 Z3144 121),Z437,Z437⟩,⟨(R u70 Z1089 70),Z3948,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1685 65),Z2345⟩,⟨⟨Z610,Z3351,Z610,Z610⟩,⟨Z1309,Z4021,Z1309,Z1309⟩,Z1837,(R u121 Z2519 121)⟩,⟨⟨Z766,Z3593,Z766,Z766⟩,⟨Z1420,Z4096,Z1420,Z1420⟩,(R u71 Z2000 71),(R u120 Z2678 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u120 Z2841 120),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z976,Z3876,Z976,Z976⟩,Z1549,(R u107 Z2258 107)⟩,⟨⟨Z471,(R Z3209 u122 122),Z471,Z471⟩,⟨(R u71 Z1139 71),Z3967,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2372⟩,⟨⟨(R u6 Z642 6),Z3417,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1360,Z4040,Z1360,Z1360⟩,(R Z1875 u5 5),(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3629,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1456,Z4116,Z1456,Z1456⟩,Z2059,Z2697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2751,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3735,Z868,Z868⟩,⟨Z1485,Z4148,Z1485,Z1485⟩,Z2150⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z2939 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1022,Z3910,Z1022,Z1022⟩,Z1582,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z549,(R u128 Z3296 128),Z549,Z549⟩,⟨(R u120 Z1196 120),Z3989,(R u120 Z1196 120),(R u120 Z1196 120)⟩,Z1778,(R u107 Z2415 107)⟩,⟨⟨(R u7 Z695 7),Z3477,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,Z4063,Z1387,Z1387⟩,(R u6 Z1921 6),Z2626⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2784,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3778,Z898,Z898⟩,Z1511,(R u107 Z2207 107)⟩,⟨⟨(R u65 Z405 65),(R (R Z3078 u58 58) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1057,Z3934,Z1057,Z1057⟩,Z1634,Z2328⟩,⟨⟨Z579,Z3319,Z579,Z579⟩,⟨Z1269,Z4009,Z1269,Z1269⟩,Z1821,Z2463⟩,⟨⟨(R u71 Z732 71),Z3550,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1408,Z4082,Z1408,Z1408⟩,Z1958,Z2655⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2819,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z945,Z3858,Z945,Z945⟩,Z1533,Z2240⟩,⟨⟨Z448,Z3155,Z448,Z448⟩,⟨(R u70 Z1097 70),Z3952,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1696,Z2354⟩,⟨⟨Z618,Z3373,Z618,Z618⟩,⟨(R Z1318 u122 122),Z4026,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1847,(R u121 Z2528 121)⟩,⟨⟨Z777,Z3610,Z777,Z777⟩,⟨Z1424,Z4101,Z1424,Z1424⟩,Z2005,Z2682⟩⟩,⟨⟨⟨(R u7 Z286 7),Z2846,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z980,Z3880,Z980,Z980⟩,Z1562,Z2262⟩,⟨⟨Z477,(R (R Z3235 u61 61) u64 64),Z477,Z477⟩,⟨(R u71 Z1148 71),Z3973,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2378⟩,⟨⟨(R u6 Z651 6),Z3427,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1371 u123 123),Z4045,(R Z1371 u123 123),(R Z1371 u123 123)⟩,Z1884,Z2573⟩,⟨⟨(R u65 Z832 65),Z3656,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1465,Z4121,Z1465,Z1465⟩,(R u121 Z2100 121),Z2710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2759,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3746,Z876,Z876⟩,⟨Z1490,Z4153,Z1490,Z1490⟩,Z2161⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z2943 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1032,Z3914,Z1032,Z1032⟩,Z1586,Z2306⟩,⟨⟨Z553,(R u128 Z3300 128),Z553,Z553⟩,⟨(R u120 Z1207 120),Z3993,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R u107 Z1786 107),Z2422⟩,⟨⟨(R u7 Z704 7),Z3498,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1391,Z4068,Z1391,Z1391⟩,Z1926,Z2633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2788,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z923,Z3793,Z923,Z923⟩,Z1516,(R (R u107 Z2217 107) u123 123)⟩,⟨⟨Z417,Z3098,Z417,Z417⟩,⟨(R u6 Z1069 6),Z3938,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R (R Z1661 u41 41) u49 49),Z2333⟩,⟨⟨Z586,Z3323,Z586,Z586⟩,⟨(R (R Z1292 u25 25) u58 58),Z4013,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1826,Z2470⟩,⟨⟨Z746,Z3568,Z746,Z746⟩,⟨Z1412,Z4087,Z1412,Z1412⟩,(R u7 Z1976 7),Z2662⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u120 Z2833 120),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3862,Z952,Z952⟩,Z1537,(R u107 Z2250 107)⟩,⟨⟨Z454,(R (R (R Z3180 u58 58) u61 61) u64 64),Z454,Z454⟩,⟨Z1105,Z3956,Z1105,Z1105⟩,Z1704,Z2360⟩,⟨⟨(R Z627 u69 69),Z3380,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4031,Z1322,Z1322⟩,Z1851,Z2537⟩,⟨⟨Z789,Z3615,Z789,Z789⟩,⟨Z1436,Z4106,Z1436,Z1436⟩,Z2022,(R u120 Z2686 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 (R u120 Z2887 120) 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z988,Z3885,Z988,Z988⟩,Z1566,Z2266⟩,⟨⟨Z503,(R u128 Z3245 128),Z503,Z503⟩,⟨(R u71 Z1155 71),Z3977,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1742,Z2382⟩,⟨⟨(R u70 Z664 70),Z3434,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1375,Z4049,Z1375,Z1375⟩,Z1892,Z2586⟩,⟨⟨Z840,Z3677,Z840,Z840⟩,⟨Z1470,Z4134,Z1470,Z1470⟩,(R u121 Z2107 121),(R (R Z2725 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2770,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3758,Z884,Z884⟩,⟨Z1494,Z4159,Z1494,Z1494⟩,(R Z2167 u122 122)⟩,⟨⟨Z368,(R u59 (R u57 Z3001 57) 59),Z368,Z368⟩,⟨Z1039,Z3924,Z1039,Z1039⟩,(R Z1609 u64 64),Z2313⟩,⟨⟨Z565,(R u128 (R u120 Z3304 120) 128),Z565,Z565⟩,⟨(R u121 Z1251 121),Z3999,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1805,Z2432⟩,⟨⟨(R u71 Z717 71),Z3510,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1395,Z4072,Z1395,Z1395⟩,(R u70 Z1941 70),(R Z2642 u123 123)⟩⟩,⟨⟨⟨Z161,(R u120 Z2793 120),Z161,Z161⟩,⟨Z928,Z3805,Z928,Z928⟩,Z1520,(R (R u107 Z2222 107) u123 123)⟩,⟨⟨Z425,(R u121 Z3137 121),Z425,Z425⟩,⟨(R u6 Z1076 6),Z3944,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1676 65),Z2340⟩,⟨⟨(R Z601 u5 5),Z3335,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1300,Z4017,Z1300,Z1300⟩,Z1832,(R u128 Z2478 128)⟩,⟨⟨Z755,Z3575,Z755,Z755⟩,⟨Z1416,Z4091,Z1416,Z1416⟩,(R u71 Z1993 71),(R u120 Z2674 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u120 Z2837 120),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z970,Z3868,Z970,Z970⟩,Z1541,(R u107 Z2254 107)⟩,⟨⟨Z463,(R (R Z3184 u58 58) u64 64),Z463,Z463⟩,⟨(R u7 Z1118 7),Z3962,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1715,Z2365⟩,⟨⟨(R Z632 u69 69),Z3386,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1353,Z4035,Z1353,Z1353⟩,Z1860,Z2560⟩,⟨⟨(R u1 Z795 1),Z3619,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1452 u61 61),Z4111,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u120 Z2045 120),(R u120 Z2690 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u128 (R u120 Z2893 120) 128),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1000,Z3900,Z1000,Z1000⟩,Z1571,Z2276⟩,⟨⟨(R u107 Z510 107),Z3253,(R u107 Z510 107),(R u107 Z510 107)⟩,⟨Z1165,Z3981,Z1165,Z1165⟩,Z1746,Z2390⟩,⟨⟨(R u70 Z673 70),Z3441,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1379,Z4054,Z1379,Z1379⟩,(R Z1902 u69 69),(R Z2592 u122 122)⟩,⟨⟨Z850,Z3696,Z850,Z850⟩,⟨Z1477,Z4139,Z1477,Z1477⟩,Z2135,Z2733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z2748,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3713,Z860,Z860⟩,⟨Z1482,Z4145,Z1482,Z1482⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z313 71),(R u128 (R u120 Z2902 120) 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1006,Z3907,Z1006,Z1006⟩,Z1578,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z521,(R u128 Z3293 128),Z521,Z521⟩,⟨Z1191,Z3986,Z1191,Z1191⟩,(R u107 Z1774 107),Z2412⟩,⟨⟨Z682,Z3469,Z682,Z682⟩,⟨Z1384,Z4060,Z1384,Z1384⟩,(R u6 Z1915 6),(R u59 Z2612 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z2781 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3764,Z895,Z895⟩,⟨Z1508,Z4167,Z1508,Z1508⟩,(R u107 Z2201 107)⟩,⟨⟨(R u65 Z399 65),Z3052,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z3929,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1614,Z2325⟩,⟨⟨Z576,(R u128 Z3313 128),Z576,Z576⟩,⟨(R u121 Z1260 121),Z4004,(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1815,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3531,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1405,Z4078,Z1405,Z1405⟩,(R u70 Z1950 70),Z2649⟩⟩,⟨⟨⟨Z188,Z2806,Z188,Z188⟩,⟨Z937,Z3823,Z937,Z937⟩,Z1530,Z2237⟩,⟨⟨Z440,(R u121 Z3148 121),Z440,Z440⟩,⟨(R u70 Z1091 70),Z3949,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1687,Z2346⟩,⟨⟨Z612,Z3352,Z612,Z612⟩,⟨Z1312,Z4023,Z1312,Z1312⟩,Z1838,(R u121 Z2522 121)⟩,⟨⟨Z769,Z3595,Z769,Z769⟩,⟨Z1421,Z4097,Z1421,Z1421⟩,(R u71 Z2002 71),(R u120 Z2679 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2843,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z977,Z3877,Z977,Z977⟩,Z1550,(R u107 Z2259 107)⟩,⟨⟨Z472,Z3211,Z472,Z472⟩,⟨(R u71 Z1142 71),Z3968,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2374⟩,⟨⟨(R u6 Z647 6),Z3422,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1362,Z4041,Z1362,Z1362⟩,Z1880,(R Z2567 u58 58)⟩,⟨⟨(R u65 Z826 65),Z3635,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1457,Z4117,Z1457,Z1457⟩,(R u121 (R u107 Z2093 107) 121),Z2700⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2752,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3737,Z872,Z872⟩,⟨Z1486,Z4150,Z1486,Z1486⟩,Z2154⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z2940 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1025 u5 5),Z3911,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1583,Z2303⟩,⟨⟨Z550,(R u128 Z3297 128),Z550,Z550⟩,⟨(R u120 Z1198 120),Z3990,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u107 Z1780 107),(R u107 Z2419 107)⟩,⟨⟨(R u7 Z697 7),Z3481,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1388,Z4064,Z1388,Z1388⟩,(R u6 Z1923 6),Z2627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2785,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z3780,Z902,Z902⟩,Z1512,(R u107 Z2209 107)⟩,⟨⟨(R u65 Z408 65),(R u128 Z3095 128),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1060 6),Z3935,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,Z2329⟩,⟨⟨Z580,Z3320,Z580,Z580⟩,⟨Z1283,Z4010,Z1283,Z1283⟩,Z1823,(R u128 Z2464 128)⟩,⟨⟨Z735,Z3563,Z735,Z735⟩,⟨Z1409,Z4083,Z1409,Z1409⟩,(R u7 Z1962 7),Z2656⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2820,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z947,Z3859,Z947,Z947⟩,Z1534,Z2241⟩,⟨⟨Z450,Z3158,Z450,Z450⟩,⟨(R u70 Z1100 70),Z3953,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1698,Z2356⟩,⟨⟨Z619,Z3375,Z619,Z619⟩,⟨(R Z1319 u122 122),Z4027,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1848,(R u121 Z2529 121)⟩,⟨⟨Z784,Z3611,Z784,Z784⟩,⟨Z1426,Z4102,Z1426,Z1426⟩,Z2011,Z2683⟩⟩,⟨⟨⟨(R u7 Z287 7),Z2849,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z981,Z3881,Z981,Z981⟩,Z1563,Z2263⟩,⟨⟨(R Z498 u43 43),(R u128 Z3239 128),(R Z498 u43 43),(R Z498 u43 43)⟩,⟨(R u71 Z1150 71),Z3974,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,Z2379⟩,⟨⟨(R u6 Z653 6),Z3430,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1372 u123 123),Z4046,(R Z1372 u123 123),(R Z1372 u123 123)⟩,Z1886,Z2577⟩,⟨⟨(R u65 Z834 65),Z3658,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1466,Z4122,Z1466,Z1466⟩,(R u121 (R u107 Z2102 107) 121),Z2716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2760,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3749,Z878,Z878⟩,⟨Z1491,Z4155,Z1491,Z1491⟩,(R Z2164 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u121 Z2944 121),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1034,Z3916,Z1034,Z1034⟩,Z1587,Z2307⟩,⟨⟨Z554,(R u128 (R u120 Z3301 120) 128),Z554,Z554⟩,⟨Z1210,Z3994,Z1210,Z1210⟩,(R u107 Z1789 107),Z2424⟩,⟨⟨(R u7 Z706 7),Z3501,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1392,Z4069,Z1392,Z1392⟩,(R u70 Z1935 70),Z2636⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z2790 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z924,Z3795,Z924,Z924⟩,Z1517,(R (R u107 Z2219 107) u123 123)⟩,⟨⟨Z421,(R (R Z3102 u122 122) u123 123),Z421,Z421⟩,⟨(R u6 Z1071 6),Z3940,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1670 65),Z2334⟩,⟨⟨Z590,Z3328,Z590,Z590⟩,⟨(R (R Z1293 u25 25) u58 58),Z4014,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,Z1827,(R u128 Z2473 128)⟩,⟨⟨Z749,Z3569,Z749,Z749⟩,⟨Z1413,Z4088,Z1413,Z1413⟩,(R u7 Z1977 7),Z2663⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u120 Z2834 120),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z958,Z3863,Z958,Z958⟩,Z1538,(R u107 Z2251 107)⟩,⟨⟨Z457,(R (R (R Z3181 u58 58) u61 61) u64 64),Z457,Z457⟩,⟨Z1110,Z3957,Z1110,Z1110⟩,Z1705,Z2361⟩,⟨⟨(R Z628 u69 69),Z3382,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1343 u25 25),Z4032,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1852,Z2541⟩,⟨⟨Z790,Z3616,Z790,Z790⟩,⟨Z1442,Z4107,Z1442,Z1442⟩,(R Z2034 u56 56),Z2687⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u120 Z2888 120),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z997,Z3886,Z997,Z997⟩,Z1567,Z2267⟩,⟨⟨(R u107 Z504 107),(R u128 Z3246 128),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1156 71),Z3978,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1743,Z2384⟩,⟨⟨(R u70 Z667 70),Z3436,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1376,Z4050,Z1376,Z1376⟩,Z1895,(R Z2588 u122 122)⟩,⟨⟨Z845,Z3689,Z845,Z845⟩,⟨Z1471,Z4135,Z1471,Z1471⟩,(R u121 Z2109 121),(R (R Z2726 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2771,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3759,Z886,Z886⟩,⟨Z1496,Z4160,Z1496,Z1496⟩,(R Z2168 u122 122)⟩,⟨⟨(R u1 Z370 1),(R u59 (R u57 Z3003 57) 59),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1041,Z3925,Z1041,Z1041⟩,(R Z1610 u64 64),Z2317⟩,⟨⟨Z568,(R u128 (R u120 Z3305 120) 128),Z568,Z568⟩,⟨(R u121 Z1252 121),Z4000,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1807,Z2435⟩,⟨⟨(R u71 Z720 71),Z3512,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1400,Z4074,Z1400,Z1400⟩,(R u70 Z1944 70),(R Z2644 u123 123)⟩⟩,⟨⟨⟨Z162,(R u120 Z2794 120),Z162,Z162⟩,⟨Z929,Z3806,Z929,Z929⟩,Z1525,Z2223⟩,⟨⟨Z431,(R u121 Z3138 121),Z431,Z431⟩,⟨(R u6 Z1077 6),Z3945,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1679 65),Z2341⟩,⟨⟨(R Z602 u5 5),Z3337,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1303,Z4018,Z1303,Z1303⟩,Z1833,(R u128 Z2480 128)⟩,⟨⟨Z758,Z3585,Z758,Z758⟩,⟨Z1417,Z4093,Z1417,Z1417⟩,(R u71 Z1994 71),Z2675⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u120 Z2838 120),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z972,Z3873,Z972,Z972⟩,Z1543,(R u107 Z2255 107)⟩,⟨⟨Z466,(R u128 Z3186 128),Z466,Z466⟩,⟨(R u7 Z1124 7),Z3963,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1720,Z2366⟩,⟨⟨Z633,Z3388,Z633,Z633⟩,⟨Z1354,Z4036,Z1354,Z1354⟩,Z1863,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u1 Z798 1),Z3620,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4112,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u120 Z2049 120),(R u120 Z2691 120)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 (R u120 Z2894 120) 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1001,Z3901,Z1001,Z1001⟩,Z1572,Z2280⟩,⟨⟨Z512,Z3257,Z512,Z512⟩,⟨Z1168,Z3982,Z1168,Z1168⟩,Z1747,Z2392⟩,⟨⟨(R u70 Z674 70),Z3445,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1380,Z4055,Z1380,Z1380⟩,(R Z1904 u69 69),(R Z2593 u122 122)⟩,⟨⟨Z852,Z3707,Z852,Z852⟩,⟨Z1478,Z4140,Z1478,Z1478⟩,(R (R Z2138 u41 41) u58 58),Z2735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z2749,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3715,Z863,Z863⟩,⟨Z1483,Z4146,Z1483,Z1483⟩,Z2145⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u128 (R u120 Z2903 120) 128),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z3908,Z1013,Z1013⟩,Z1579,(R Z2300 u61 61)⟩,⟨⟨Z527,(R u128 Z3294 128),Z527,Z527⟩,⟨(R u120 Z1193 120),Z3987,(R u120 Z1193 120),(R u120 Z1193 120)⟩,Z1775,(R u107 Z2413 107)⟩,⟨⟨Z686,Z3470,Z686,Z686⟩,⟨Z1385,Z4061,Z1385,Z1385⟩,(R u6 Z1918 6),Z2623⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z2782 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3775,Z896,Z896⟩,Z1509,(R u107 Z2203 107)⟩,⟨⟨(R u65 Z402 65),(R u59 Z3060 59),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1053 u69 69),Z3930,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1617 128),Z2326⟩,⟨⟨Z577,Z3317,Z577,Z577⟩,⟨(R u121 Z1261 121),Z4005,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1816,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z729 71),Z3545,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1406,Z4079,Z1406,Z1406⟩,(R u70 Z1951 70),Z2650⟩⟩,⟨⟨⟨Z189,Z2817,Z189,Z189⟩,⟨Z939,Z3830,Z939,Z939⟩,Z1531,Z2238⟩,⟨⟨Z443,(R u121 Z3149 121),Z443,Z443⟩,⟨(R u70 Z1093 70),Z3950,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1693,Z2348⟩,⟨⟨Z613,Z3353,Z613,Z613⟩,⟨Z1316,Z4024,Z1316,Z1316⟩,Z1839,(R u121 Z2523 121)⟩,⟨⟨Z771,Z3596,Z771,Z771⟩,⟨Z1422,Z4099,Z1422,Z1422⟩,(R u71 Z2003 71),(R u120 Z2680 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2844,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z978,Z3878,Z978,Z978⟩,Z1560,Z2260⟩,⟨⟨Z473,(R u59 Z3228 59),Z473,Z473⟩,⟨(R u71 Z1144 71),Z3969,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2376⟩,⟨⟨(R u6 Z648 6),Z3424,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1365,Z4042,Z1365,Z1365⟩,Z1881,Z2570⟩,⟨⟨(R u65 Z828 65),Z3653,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1458,Z4118,Z1458,Z1458⟩,(R u121 Z2096 121),Z2703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2753,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3739,Z873,Z873⟩,⟨Z1487,Z4151,Z1487,Z1487⟩,Z2156⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z2941 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1027 u5 5),Z3912,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1584,Z2304⟩,⟨⟨Z551,(R u128 (R u120 Z3298 120) 128),Z551,Z551⟩,⟨Z1200,Z3991,Z1200,Z1200⟩,(R u107 Z1783 107),(R u107 Z2420 107)⟩,⟨⟨(R u7 Z701 7),Z3491,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1389,Z4065,Z1389,Z1389⟩,(R u6 Z1924 6),Z2630⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2786,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z3782,Z907,Z907⟩,Z1513,(R u107 Z2211 107)⟩,⟨⟨(R u65 Z411 65),(R u128 Z3096 128),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1063 6),Z3936,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1647 1),Z2330⟩,⟨⟨Z583,Z3321,Z583,Z583⟩,⟨Z1286,Z4011,Z1286,Z1286⟩,Z1824,(R u128 Z2467 128)⟩,⟨⟨Z739,Z3564,Z739,Z739⟩,⟨Z1410,Z4084,Z1410,Z1410⟩,(R u7 Z1965 7),Z2657⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2821,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z950,Z3860,Z950,Z950⟩,Z1535,Z2242⟩,⟨⟨Z451,Z3178,Z451,Z451⟩,⟨(R u70 Z1102 70),Z3954,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1699,Z2357⟩,⟨⟨Z622,Z3376,Z622,Z622⟩,⟨(R Z1320 u122 122),Z4029,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1849,(R u121 Z2531 121)⟩,⟨⟨Z786,Z3613,Z786,Z786⟩,⟨Z1427,Z4104,Z1427,Z1427⟩,Z2013,(R u120 Z2684 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2850,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z985,Z3882,Z985,Z985⟩,Z1564,Z2264⟩,⟨⟨(R Z500 u43 43),(R u128 Z3240 128),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1152 71),Z3975,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,Z2380⟩,⟨⟨Z656,Z3432,Z656,Z656⟩,⟨(R Z1373 u123 123),Z4047,(R Z1373 u123 123),(R Z1373 u123 123)⟩,Z1889,Z2579⟩,⟨⟨(R u65 Z835 65),Z3660,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1468,Z4132,Z1468,Z1468⟩,(R u121 (R u107 Z2104 107) 121),(R (R Z2721 u49 49) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2761,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3756,Z880,Z880⟩,⟨Z1492,Z4156,Z1492,Z1492⟩,Z2165⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1035,Z3918,Z1035,Z1035⟩,Z1589,Z2311⟩,⟨⟨Z561,(R u128 Z3302 128),Z561,Z561⟩,⟨(R u121 Z1246 121),Z3997,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1795,(R u107 Z2425 107)⟩,⟨⟨Z709,Z3505,Z709,Z709⟩,⟨Z1393,Z4070,Z1393,Z1393⟩,(R u70 Z1938 70),Z2639⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z2791 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z925,Z3801,Z925,Z925⟩,Z1518,(R (R u107 Z2220 107) u123 123)⟩,⟨⟨Z422,(R u121 Z3132 121),Z422,Z422⟩,⟨(R u6 Z1073 6),Z3942,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1673 65),Z2335⟩,⟨⟨Z596,Z3331,Z596,Z596⟩,⟨(R (R Z1294 u25 25) u58 58),Z4015,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,Z1828,(R u128 Z2475 128)⟩,⟨⟨Z751,Z3570,Z751,Z751⟩,⟨Z1414,Z4089,Z1414,Z1414⟩,(R u71 Z1988 71),Z2667⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u120 Z2835 120),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3864,Z963,Z963⟩,Z1539,(R u107 Z2252 107)⟩,⟨⟨Z459,(R (R Z3182 u61 61) u64 64),Z459,Z459⟩,⟨(R u7 Z1113 7),Z3958,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1707,Z2362⟩,⟨⟨(R Z630 u69 69),Z3384,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1350,Z4033,Z1350,Z1350⟩,Z1854,Z2553⟩,⟨⟨Z791,Z3617,Z791,Z791⟩,⟨(R (R Z1450 u25 25) u61 61),Z4108,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R Z2035 u56 56),Z2688⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u128 (R u120 Z2890 120) 128),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z998,Z3897,Z998,Z998⟩,Z1569,Z2269⟩,⟨⟨Z506,(R u128 Z3247 128),Z506,Z506⟩,⟨Z1158,Z3979,Z1158,Z1158⟩,Z1744,Z2385⟩,⟨⟨(R u70 Z668 70),Z3437,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1377,Z4051,Z1377,Z1377⟩,(R Z1900 u69 69),(R Z2589 u122 122)⟩,⟨⟨Z847,Z3690,Z847,Z847⟩,⟨Z1475,Z4137,Z1475,Z1475⟩,Z2117,Z2729⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z2776 u56 56),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3760,Z889,Z889⟩,⟨Z1497,Z4161,Z1497,Z1497⟩,(R Z2169 u122 122)⟩,⟨⟨(R u1 Z373 1),(R u59 (R u57 Z3010 57) 59),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1043,Z3926,Z1043,Z1043⟩,(R Z1611 u64 64),Z2318⟩,⟨⟨Z569,(R u128 (R u120 Z3307 120) 128),Z569,Z569⟩,⟨(R u121 Z1255 121),Z4001,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1810,Z2450⟩,⟨⟨(R u71 Z721 71),Z3515,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1402,Z4075,Z1402,Z1402⟩,(R u70 Z1946 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z163,Z2796,Z163,Z163⟩,⟨Z931,Z3816,Z931,Z931⟩,Z1526,Z2234⟩,⟨⟨Z433,(R u121 Z3142 121),Z433,Z433⟩,⟨Z1079,Z3946,Z1079,Z1079⟩,(R u65 Z1682 65),Z2342⟩,⟨⟨Z607,Z3339,Z607,Z607⟩,⟨Z1306,Z4019,Z1306,Z1306⟩,Z1835,Z2483⟩,⟨⟨Z760,Z3589,Z760,Z760⟩,⟨Z1418,Z4094,Z1418,Z1418⟩,(R u71 Z1997 71),Z2676⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u120 Z2839 120),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z973,Z3874,Z973,Z973⟩,Z1544,(R u107 Z2256 107)⟩,⟨⟨Z468,(R u128 Z3187 128),Z468,Z468⟩,⟨(R u7 Z1126 7),Z3964,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1721,Z2367⟩,⟨⟨(R u6 Z638 6),Z3390,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1356,Z4037,Z1356,Z1356⟩,Z1866,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3625,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨(R (R Z1454 u25 25) u61 61),Z4114,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R u120 Z2051 120),(R u120 Z2692 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u128 (R u120 Z2896 120) 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1002,Z3902,Z1002,Z1002⟩,Z1573,Z2285⟩,⟨⟨(R u107 Z513 107),(R Z3263 u123 123),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨Z1174,Z3983,Z1174,Z1174⟩,Z1749,Z2396⟩,⟨⟨(R u70 Z676 70),Z3446,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1381,Z4056,Z1381,Z1381⟩,Z1905,Z2594⟩,⟨⟨Z854,Z3708,Z854,Z854⟩,⟨Z1479,Z4141,Z1479,Z1479⟩,(R (R Z2140 u41 41) u58 58),Z2738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458746 ok2458746)
