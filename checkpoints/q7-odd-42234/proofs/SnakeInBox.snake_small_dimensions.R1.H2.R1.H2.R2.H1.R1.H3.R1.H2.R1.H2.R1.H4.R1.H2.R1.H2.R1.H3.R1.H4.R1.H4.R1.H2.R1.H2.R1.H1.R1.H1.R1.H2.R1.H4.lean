import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132507192074449) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 3408255) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 53332287234073)) (node (node (lf 1433745) (lf 17249067199) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 14228185172) (lf 129204227498147) (lf 129204227498147)) (lf 13624729795) (lf 123709890928845)) (node (node (lf 100615985488019) (lf 3227927) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751766697) (lf 15704719384) (lf 106114751766697) (lf 106114751766697)) (lf 8560262142083443753096) (lf 123709890961569)) (node (node (lf 12684894365) (lf 3195211) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297269) (lf 125357211287616) (lf 136901614297269) (lf 136901614297269)) (lf 101553310987325458780586000) (lf 136904835670185))) (node (node (node (lf 1089541) (lf 1040471) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 12080021509) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691372703) (lf 136904298930389)) (node (node (lf 1450129) (lf 141304358772929) (lf 1450129) (lf 1450129)) (node (lf 7315365933) (lf 16912539772) (lf 7315365933) (lf 7315365933)) (lf 125907571876035) (lf 69825498701915)) (node (node (lf 84628054252200188107210760) (lf 3162407) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 103915996881045) (lf 131952670539816) (lf 103915996881045) (lf 103915996881045)) (lf 5167996997) (lf 13134568226422339960868)) (node (node (lf 12819112095) (lf 3178841) (lf 12819112095) (lf 12819112095)) (node (lf 136901614182553) (lf 117661971955796) (lf 136901614182553) (lf 136901614182553)) (lf 1531274456747122756) (lf 139104127639781))) (node (node (node (lf 1630343) (lf 2072811) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 15033171973) (lf 1384489) (lf 1384489)) (lf 35738221944865) (lf 1558296054712582170)) (node (node (lf 46731190542357) (lf 9482761497348356702400) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449485359) (lf 13422960712) (lf 7449485359) (lf 7449485359)) (lf 13490512067) (lf 140202833862863)) (node (node (lf 7969822190145161576596) (lf 3424565) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015642742935) (lf 138550545711156) (lf 105015642742935) (lf 105015642742935)) (lf 15906480325) (lf 130857454583974)) (node (node (lf 53330676293657) (lf 3506533) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026805) (lf 139652339056726) (lf 35738222026805) (lf 35738222026805)) (lf 1761367) (lf 69826572574767))) (node (node (node (lf 1679505) (lf 1711436585126035516) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 1187975) (lf 101716705222821) (lf 101716705222821)) (lf 141300197728441) (lf 68725718605853)) (node (node (lf 7822230218758660702340) (lf 3195149) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 16644186232) (lf 16040583343) (lf 16040583343)) (lf 99135754527527676485861384) (lf 12986944728738600517712)) (node (node (lf 981871590655615122) (lf 3506497) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 66524279136281) (lf 109963645616186) (lf 66524279136281) (lf 66524279136281)) (lf 14966989007) (lf 15638241449)) (node (node (lf 1335331) (lf 3424633) (lf 1335331) (lf 1335331)) (node (lf 106115557187757) (lf 136354743648356) (lf 106115557187757) (lf 106115557187757)) (lf 48934106603593) (lf 62129856946281)))) (node (node (node (node (lf 548883) (lf 141303419347153) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 57349) (lf 125905424130211) (lf 125905424130211)) (lf 69823350956091) (lf 103972048106303450790821912)) (node (node (lf 1695879) (lf 17114718431) (lf 1695879) (lf 1695879)) (node (lf 837765199746654370) (lf 14630838362) (lf 837765199746654370) (lf 837765199746654370)) (lf 55530236715075) (lf 139103322218653)) (node (node (lf 6715326495144419672198) (lf 3424537) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855234388183685070992) (lf 139648178307096) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129206509478091) (lf 123709622460577)) (node (node (lf 14832607389) (lf 3342673) (lf 14832607389) (lf 14832607389)) (node (lf 101717107875993) (lf 138551351017536) (lf 101717107875993) (lf 101717107875993)) (lf 123709085573325) (lf 1071986469458493610))) (node (node (node (lf 565253) (lf 1693419987324829752) (lf 565253) (lf 565253)) (node (lf 10846928731713944436742) (lf 12482723845) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 105015911309487) (lf 136903762026649)) (node (node (lf 1812111379) (lf 141304224686305) (lf 1812111379) (lf 1812111379)) (node (lf 15906218155) (lf 10201735192) (lf 15906218155) (lf 15906218155)) (lf 117111747322053) (lf 53332690001951)) (node (node (lf 101715631349911) (lf 3309863) (lf 101715631349911) (lf 101715631349911)) (node (lf 101167217803412) (lf 100067638165556) (lf 101167217803412) (lf 101167217803412)) (lf 7315529805) (lf 130307497435301)) (node (node (lf 14966579355) (lf 3277149) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405299277976) (lf 15705210964) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1531274456545656852) (lf 132507057823949))) (node (node (node (lf 6198790635083801870468) (lf 2089179) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347826477860678582308) (lf 1916933) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779502624) (lf 14832853195)) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228243495) (lf 14362484822) (lf 4228243495) (lf 4228243495)) (lf 118211393151171) (lf 122610245099679)) (node (node (lf 1269787) (lf 3359031) (lf 1269787) (lf 1269787)) (node (lf 855785096552431766) (lf 109963377180726) (lf 855785096552431766) (lf 855785096552431766)) (lf 5436465227) (lf 62129454227529)) (node (node (lf 88521357631641) (lf 3285391) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504349) (lf 131956025983066) (lf 33539064504349) (lf 33539064504349)) (lf 12617996333166656798742) (lf 17114734831))) (node (node (node (lf 1417373) (lf 16980484285) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 11275395112) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 7121298999747529801888) (lf 68725987057741)) (node (node (lf 47830433718291) (lf 3326221) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 17046839422) (lf 62125695688745) (lf 62125695688745)) (lf 114912455614601) (lf 12986944728738332016672)) (node (node (lf 4093878299) (lf 3195205) (lf 4093878299) (lf 4093878299)) (node (lf 31339638497305) (lf 123157785346106) (lf 31339638497305) (lf 31339638497305)) (lf 16040714443) (lf 16712016073)) (node (node (lf 11208532131) (lf 3539321) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665309) (lf 16644915320) (lf 103916399665309) (lf 103916399665309)) (lf 66526963769431) (lf 62129856716849)))) (node (node (node (node (lf 1597573) (lf 9445818464107210014896) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 139269) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956079) (lf 119311441764505)) (node (node (lf 927837191354318982) (lf 141304359002361) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 15301927012) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 8265136760400524181660)) (node (node (lf 1253401) (lf 3162395) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 105564391079976) (lf 1482805) (lf 1482805)) (lf 129206509461699) (lf 9445746397716005126304)) (node (node (lf 2214846487) (lf 3473749) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 119860189937736) (lf 106115288703129) (lf 106115288703129)) (lf 132506252353741) (lf 68727060930605))) (node (node (node (lf 1613957) (lf 136904835801273) (lf 1613957) (lf 1613957)) (node (lf 11342766243) (lf 13422362629) (lf 11342766243) (lf 11342766243)) (lf 140200551833759) (lf 136903761928345)) (node (node (lf 10403094675) (lf 141303956250817) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 12080783412) (lf 12684992677) (lf 12684992677)) (lf 7822338331541218279556) (lf 69825364451407)) (node (node (lf 119309428007063) (lf 3506473) (lf 119309428007063) (lf 119309428007063)) (node (lf 3825655831) (lf 116560312827956) (lf 3825655831) (lf 3825655831)) (lf 14027432139) (lf 129757741613220)) (node (node (lf 8191210140627843104918) (lf 3440993) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881811994) (lf 139652204838996) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 119311307415701) (lf 139104127590605))) (node (node (node (lf 368657) (lf 1794235) (lf 368657) (lf 368657)) (node (lf 89464347826477860678565896) (lf 16643981317) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 106115691421857) (lf 1810525)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 15033573472) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 9371954918371161194702)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339772813353) (lf 123157516910646) (lf 31339772813353) (lf 31339772813353)) (lf 5302214727) (lf 57731139051561)) (node (node (lf 123708011454623) (lf 3441009) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 125359358771296) (lf 35738221977645) (lf 35738221977645)) (lf 122609976533143) (lf 140203907735727))) (node (node (node (lf 253969) (lf 2089087) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 12214919222) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9445602264933327044768) (lf 105180088500219139439820828)) (node (node (lf 84023517546404981246148614) (lf 3260687) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 62126769446957) (lf 102264782405656) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035269) (lf 123710025212065)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (node (lf 66524816023593) (lf 136351925076026) (lf 66524816023593) (lf 66524816023593)) (lf 8781650092566125297862) (lf 132506789388489)) (node (node (lf 1351717) (lf 3391869) (lf 1351717) (lf 1351717)) (node (lf 139101174472877) (lf 138554572243056) (lf 139101174472877) (lf 139101174472877)) (lf 66526426882073) (lf 13577312605488510992432)))) (node (node (node (node (lf 1335443) (lf 9445818463007429755056) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 10200743941) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 136903762043081)) (node (node (lf 401425) (lf 141304358969569) (lf 401425) (lf 401425)) (node (lf 4094042157) (lf 16107233392) (lf 4094042157) (lf 4094042157)) (lf 97926681079912863791333380) (lf 9298167940976408625308)) (node (node (lf 48932092846103) (lf 3211553) (lf 48932092846103) (lf 48932092846103)) (node (lf 1387141674136010772) (lf 119858042454056) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 1053962173398221003) (lf 59930162274341)) (node (node (lf 6375596055) (lf 3408215) (lf 6375596055) (lf 6375596055)) (node (lf 136901614280857) (lf 131954818023496) (lf 136901614280857) (lf 136901614280857)) (lf 8855446076609906966672) (lf 13429788191944442740780))) (node (node (node (lf 581639) (lf 136904768684216) (lf 581639) (lf 581639)) (node (lf 11745419427) (lf 14362001413) (lf 11745419427) (lf 11745419427)) (lf 9371810785588751483038) (lf 1794139)) (node (node (lf 29138736029715) (lf 9482770506747171700928) (lf 29138736029715) (lf 29138736029715)) (node (lf 1433647) (lf 12483436602) (lf 1433647) (lf 1433647)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 119307280490633) (lf 3309867) (lf 119307280490633) (lf 119307280490633)) (node (lf 11437260579666835849238) (lf 125356405981236) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 14027432133) (lf 16040648871)) (node (node (lf 53330676293663) (lf 3539297) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819325099) (lf 15705227350) (lf 12819325099) (lf 12819325099)) (lf 120960776315028) (lf 9298240007368015970476))) (node (node (node (lf 630789) (lf 208915598770236) (lf 630789) (lf 630789)) (node (lf 128104447402149) (lf 17046683653) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 53332555816989)) (node (node (lf 117110136316053) (lf 3547567) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 1917073) (lf 12819226795) (lf 12819226795)) (lf 99135164195684672269221896) (lf 9371954918370892693662)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 35737953558553) (lf 136351656640566) (lf 35737953558553) (lf 35737953558553)) (lf 7449731143) (lf 66527500509225)) (node (node (lf 7084274890716363292816) (lf 3539313) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311901) (lf 138553498501216) (lf 68723839311901) (lf 68723839311901)) (lf 999917878962077846) (lf 17114718415))) (node (node (node (lf 647199) (lf 69826438225983) (lf 647199) (lf 647199)) (node (lf 1342097980676988962) (lf 12886007872) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 118207768879251) (lf 3227925) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 123710025113761)) (node (node (lf 10537361557) (lf 3457353) (lf 10537361557) (lf 10537361557)) (node (lf 94300641405253634983526424) (lf 116561118134336) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 53331750395977) (lf 128108474212521)) (node (node (lf 29140078370853) (lf 3506557) (lf 29140078370853) (lf 29140078370853)) (node (lf 7084401006900703232156) (lf 139654889193596) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 66526426865737) (lf 13577312604388730732592))))) (node (node (node (node (node (lf 286725) (lf 141303419363537) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 3441023) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1564735) (lf 66526963769369)) (node (node (lf 1695889) (lf 141304358887647) (lf 1695889) (lf 1695889)) (node (lf 102816082649251) (lf 14362001415) (lf 102816082649251) (lf 102816082649251)) (lf 111063963566275) (lf 139103322218709)) (node (node (lf 118208171532435) (lf 3277079) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607917) (lf 131951596797976) (lf 132504104607917) (lf 132504104607917)) (lf 1663051) (lf 141302345474257)) (node (node (lf 14832378013) (lf 3342667) (lf 14832378013) (lf 14832378013)) (node (lf 106115288719529) (lf 15705047104) (lf 106115288719529) (lf 106115288719529)) (lf 101553901283135817486237712) (lf 9150666052578913616040))) (node (node (node (lf 73733) (lf 1040439) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 12080685108) (lf 1368103) (lf 1368103)) (lf 140200686117047) (lf 123709622493337)) (node (node (lf 1712273) (lf 141304224751857) (lf 1712273) (lf 1712273)) (node (lf 11879686315) (lf 17046683655) (lf 11879686315) (lf 11879686315)) (lf 117111747289283) (lf 53332690034719)) (node (node (lf 84628054252200188107194376) (lf 3211559) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 846777897163456660) (lf 136350717116456) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497035) (lf 130307766132933)) (node (node (lf 14966595743) (lf 3359067) (lf 14966595743) (lf 14966595743)) (node (lf 7084382990303170461848) (lf 119860995244116) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 12544200349672429617172) (lf 130307900350669))) (node (node (node (lf 40134926082057) (lf 2072795) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061861) (lf 15033475168) (lf 31339370061861) (lf 31339370061861)) (lf 96716463925156082222497824) (lf 1558297154224209946)) (node (node (lf 46732801155093) (lf 3162371) (lf 46732801155093) (lf 46732801155093)) (node (lf 3154468903) (lf 14227767313) (lf 3154468903) (lf 3154468903)) (lf 118211393167559) (lf 140202833862815)) (node (node (lf 7969822186296669536392) (lf 3473717) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 104465954168998) (lf 139650057355316) (lf 104465954168998) (lf 104465954168998)) (lf 15906611405) (lf 15973531814)) (node (node (lf 87045020344130017658339344) (lf 3539301) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738222026797) (lf 123159932829786) (lf 35738222026797) (lf 35738222026797)) (lf 48934106488855) (lf 1648379043718479918))) (node (node (node (lf 1286277) (lf 17249050861) (lf 1286277) (lf 1286277)) (node (lf 128104984289445) (lf 10200743943) (lf 128104984289445) (lf 128104984289445)) (lf 141300197728433) (lf 53332555767885)) (node (node (lf 7822230220957683957892) (lf 3244301) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 16912449553) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119310502125765) (lf 106389051217826615441096736)) (node (node (lf 981886983952629915) (lf 3522881) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35737953542185) (lf 116560715481146) (lf 35737953542185) (lf 35737953542185)) (lf 16040730831) (lf 16712081641)) (node (node (lf 2617548835) (lf 3449251) (lf 2617548835) (lf 2617548835)) (node (lf 106115557187741) (lf 138553766936676) (lf 106115557187741) (lf 106115557187741)) (lf 66526426882133) (lf 62129856946257)))) (node (node (node (node (lf 9518817198302440767492) (lf 141303419314385) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 1105925) (lf 99517413499043) (lf 99517413499043)) (lf 35738356211759) (lf 123709622509781)) (node (node (lf 1433759) (lf 17114718399) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 15033171975) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530505150531) (lf 139103053717709)) (node (node (lf 7895918115861830975622) (lf 3473689) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 98967321215016) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410282221763) (lf 9445746397716005191888)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136901614297257) (lf 139650862661696) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573321) (lf 1941613))) (node (node (node (lf 1122437) (lf 141303956185305) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 12483338298) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 105015911309471) (lf 136904298930377)) (node (node (lf 1812127763) (lf 141304224686273) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 11274616849) (lf 11879686309) (lf 11879686309)) (lf 125907840344261) (lf 69825498701903)) (node (node (lf 119307817394327) (lf 3408169) (lf 119307817394327) (lf 119307817394327)) (node (lf 103366241058964) (lf 102266661453876) (lf 103366241058964) (lf 103366241058964)) (lf 6241755205) (lf 129757943210180)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (node (lf 1531963) (lf 131955623329876) (lf 1531963) (lf 1531963)) (lf 12544200349672429617172) (lf 132507057823917))) (node (node (node (lf 7379382255801213173892) (lf 2089147) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 89464347790445215167578120) (lf 1917061) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238511067168) (lf 14832853147)) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 14630469649) (lf 7449468967) (lf 7449468967)) (lf 13893165251) (lf 140202699612367)) (node (node (lf 50031738724379) (lf 3408183) (lf 50031738724379) (lf 50031738724379)) (node (lf 104465886920854) (lf 116560447045686) (lf 104465886920854) (lf 104465886920854)) (lf 5436465223) (lf 62129454227497)) (node (node (lf 106113677910173) (lf 3342703) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 136354072559706) (lf 68723570860085) (lf 68723570860085)) (lf 122610110881991) (lf 16175194319))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 12080021511) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933595545776) (lf 68725987057693)) (node (node (lf 47830836387863) (lf 3162383) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 92369177608216) (lf 62126769446959) (lf 62126769446959)) (lf 119310502125705) (lf 12986944727638820388896)) (node (node (lf 6241361947) (lf 3227973) (lf 6241361947) (lf 6241361947)) (node (lf 66524279119913) (lf 125356808634426) (lf 66524279119913) (lf 66524279119913)) (lf 14966972615) (lf 16712016041)) (node (node (lf 11476967587) (lf 3187075) (lf 11476967587) (lf 11476967587)) (node (lf 106115557138605) (lf 16913350780) (lf 106115557138605) (lf 106115557138605)) (lf 53332287348761) (lf 62129722695761)))) (node (node (node (node (lf 1204359) (lf 8892402629997261095088) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 1187845) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956063) (lf 123709622509769)) (node (node (lf 1187857) (lf 141304359002353) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 1916935) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 9298167940976811344028)) (node (node (lf 18143619768341) (lf 3195163) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387141674337476644) (lf 109962437656616) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 129207314768067) (lf 9445746397715736690848)) (node (node (lf 6375612447) (lf 3490133) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 123158724870216) (lf 136902151184565) (lf 136902151184565)) (lf 132506252353737) (lf 68726792429645))) (node (node (node (lf 73735) (lf 140754200363224) (lf 73735) (lf 73735)) (node (lf 100617059377319) (lf 13422862408) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 8265118743802991411352)) (node (node (lf 10403111059) (lf 141303956119745) (lf 10403111059) (lf 10403111059)) (node (lf 15906218149) (lf 12214255633) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 123710025195735)) (node (node (lf 101715631349909) (lf 3522857) (lf 101715631349909) (lf 101715631349909)) (node (lf 34638307581975) (lf 117659824472116) (lf 34638307581975) (lf 34638307581975)) (lf 13758980293) (lf 16040927431)) (node (node (lf 1318945) (lf 3473761) (lf 1318945) (lf 1318945)) (node (lf 1414163272302936090) (lf 119861129461846) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 630801) (lf 1144052859522465978) (lf 630801) (lf 630801)) (node (lf 97318121824421) (lf 16644087928) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744829) (lf 53332555817045)) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 15301640209) (lf 12819243183) (lf 12819243183)) (lf 1646665) (lf 8265145767599913156766)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (node (lf 31339772813337) (lf 125356540198966) (lf 31339772813337) (lf 31339772813337)) (lf 6375989323) (lf 66528037642313)) (node (node (lf 106113677893785) (lf 3457393) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 15705309280) (lf 35738221977629) (lf 35738221977629)) (lf 122060287959238) (lf 17114718443))) (node (node (node (lf 385041) (lf 8523735135) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 12482723847) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9445602263833815416992) (lf 123709890978005)) (node (node (lf 84023517546408279781031942) (lf 3293455) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 62126769446953) (lf 105563317338136) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906181) (lf 123710025179345)) (node (node (lf 6241361941) (lf 3260743) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023577) (lf 138550948364346) (lf 66524816023577) (lf 66524816023577)) (lf 1712209) (lf 132506789388457)) (node (node (lf 29139809902627) (lf 3416479) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472861) (lf 139654083887216) (lf 139101174472861) (lf 139101174472861)) (lf 53332287332425) (lf 111225344864161882050265136)))) (node (node (node (node (lf 1597587) (lf 1040505) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 10201636888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405495) (lf 119311441666201)) (node (node (lf 663569) (lf 141304358969537) (lf 663569) (lf 663569)) (node (lf 7315267629) (lf 16643981319) (lf 7315267629) (lf 7315267629)) (lf 97926681115943859833552900) (lf 1826911)) (node (node (lf 48930482233365) (lf 3277089) (lf 48930482233365) (lf 48930482233365)) (node (lf 11363464596172608667668) (lf 123156577386536) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 1603340847951945796)) (node (node (lf 6375858207) (lf 3424599) (lf 6375858207) (lf 6375858207)) (node (lf 106115288604825) (lf 136352864600136) (lf 106115288604825) (lf 106115288604825)) (lf 8855446076609772716176) (lf 132507057873125))) (node (node (node (lf 1122439) (lf 1153058409375531192) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 14362386518) (lf 12282290339) (lf 12282290339)) (lf 9371806279240076607646) (lf 52233044189211)) (node (node (lf 46730922074131) (lf 9482770506747171569856) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288719403) (lf 12885426193) (lf 3288719403) (lf 3288719403)) (lf 1630279) (lf 123710025162959)) (node (node (lf 119309428007061) (lf 3211569) (lf 119309428007061) (lf 119309428007061)) (node (lf 105015777091751) (lf 15704948788) (lf 105015777091751) (lf 105015777091751)) (lf 14832771277) (lf 15973810374)) (node (node (lf 35736342732825) (lf 3391845) (lf 35736342732825) (lf 35736342732825)) (node (lf 12819325083) (lf 131955757547606) (lf 12819325083) (lf 12819325083)) (lf 118761551593620) (lf 9298240007367613317292))) (node (node (node (lf 9887797121271134814212) (lf 208915598639164) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716705222823) (lf 17046741118) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 68725718605909)) (node (node (lf 117110136348821) (lf 3383707) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 16107044881) (lf 16040452267) (lf 16040452267)) (lf 99135754491495030974873608) (lf 9371950412022486253726)) (node (node (lf 102815008776339) (lf 3408193) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524816023607) (lf 138550679928886) (lf 66524816023607) (lf 66524816023607)) (lf 7449862223) (lf 16175145189)) (node (node (lf 8264866511433774596240) (lf 3252619) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810925) (lf 139653010145376) (lf 68723570810925) (lf 68723570810925)) (lf 122060220711062) (lf 17114718383))) (node (node (node (lf 647215) (lf 1720444884026638398) (lf 647215) (lf 647215)) (node (lf 96218878664867) (lf 13422362631) (lf 96218878664867) (lf 96218878664867)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 100615985504407) (lf 3277077) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751783081) (lf 119856968712216) (lf 106114751783081) (lf 106114751783081)) (lf 8560226109437932765320) (lf 141302345490593)) (node (node (lf 12684861595) (lf 3490121) (lf 12684861595) (lf 12684861595)) (node (lf 106115288719541) (lf 117660629778496) (lf 106115288719541) (lf 106115288719541)) (lf 62127843418185) (lf 136905372803273)) (node (node (lf 55528357437477) (lf 3539325) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 48933972287513) (lf 141303419363565))))) (node (node (node (node (node (lf 548869) (lf 141303419363505) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 3506559) (lf 95119098552483) (lf 95119098552483)) (lf 35738356244535) (lf 66526426767385)) (node (node (lf 1302663) (lf 141304358887615) (lf 1302663) (lf 1302663)) (node (lf 129204361715875) (lf 14362402902) (lf 129204361715875) (lf 129204361715875)) (lf 1613893) (lf 123709890928797)) (node (node (lf 118209782145171) (lf 3375385) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607913) (lf 136349643374616) (lf 132504104607913) (lf 132504104607913)) (lf 1486230763086635074) (lf 141302345474209)) (node (node (lf 12684861589) (lf 3178833) (lf 12684861589) (lf 12684861589)) (node (lf 106115288719513) (lf 131954281152576) (lf 106115288719513) (lf 106115288719513)) (lf 101553901350691461298487312) (lf 16040960235))) (node (node (node (lf 172037) (lf 712759) (lf 172037) (lf 172037)) (node (lf 30239724216359) (lf 12214255621) (lf 30239724216359) (lf 30239724216359)) (lf 140200686117039) (lf 136903762026697)) (node (node (lf 1204243) (lf 141304224751841) (lf 1204243) (lf 1204243)) (node (lf 11611234469) (lf 17046757502) (lf 11611234469) (lf 11611234469)) (lf 125907840311491) (lf 53332690001999)) (node (node (lf 101715094462613) (lf 3227943) (lf 101715094462613) (lf 101715094462613)) (node (lf 103366442524836) (lf 138549740404776) (lf 103366442524836) (lf 103366442524836)) (lf 5436448837) (lf 130307766132901)) (node (node (lf 10671579287) (lf 3391835) (lf 10671579287) (lf 10671579287)) (node (lf 9150449853405433594008) (lf 123159530176596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 1531274456747122708) (lf 130307900350637))) (node (node (node (lf 79791760605864921497911300) (lf 2072763) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 15301640197) (lf 57727649128457) (lf 57727649128457)) (lf 11806208975238779568176) (lf 122610379350219)) (node (node (lf 46732801187861) (lf 3187075) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243499) (lf 14228267092) (lf 4228243499) (lf 4228243499)) (lf 13893181639) (lf 122610245099727)) (node (node (lf 7969822190145161576584) (lf 3506485) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 104465954168982) (lf 102266795671606) (lf 104465954168982) (lf 104465954168982)) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 87046200935750735069642768) (lf 3309933) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311931) (lf 125358956118106) (lf 68723839311931) (lf 68723839311931)) (lf 5973401623) (lf 1648386740299874350))) (node (node (node (lf 1417349) (lf 17249050845) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 10201653272) (lf 128105521160357) (lf 128105521160357)) (lf 141300197728417) (lf 68725987057749)) (node (node (lf 7822230220957885309060) (lf 3260685) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 16912621692) (lf 1450033) (lf 1450033)) (lf 128106595147973) (lf 12986944728738600517664)) (node (node (lf 1286173) (lf 3547567) (lf 1286173) (lf 1286173)) (node (lf 35737953542169) (lf 117660227125306) (lf 35737953542169) (lf 35737953542169)) (lf 13893198023) (lf 16175145161)) (node (node (lf 2885984291) (lf 3473785) (lf 2885984291) (lf 2885984291)) (node (lf 139101174472891) (lf 139653278580836) (lf 139101174472891) (lf 139101174472891)) (lf 48934106603545) (lf 62129856946225)))) (node (node (node (node (lf 1204357) (lf 141303419314353) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1089543) (lf 125905692565667) (lf 125905692565667)) (lf 35738356211743) (lf 119311441764553)) (node (node (lf 1695903) (lf 17114587327) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 15033491552) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 55531042021443) (lf 139103053717661)) (node (node (lf 7896026205551489900678) (lf 3490073) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497287824) (lf 100066832859176) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 129206375243971) (lf 8302034753247350751392)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 136901614297241) (lf 116561655005256) (lf 136901614297241) (lf 136901614297241)) (lf 132505178595529) (lf 68727060930661))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 12885426181) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866551) (lf 123709622395033)) (node (node (lf 1234000593027235859) (lf 141304224555201) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 12685025453) (lf 11275477032) (lf 12685025453) (lf 12685025453)) (lf 125908377215173) (lf 69825498701855)) (node (node (lf 101715094462601) (lf 3424553) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163456660) (lf 105565196386356) (lf 846777897163456660) (lf 846777897163456660)) (lf 7315497029) (lf 129757943210148)) (node (node (lf 14966579351) (lf 3375457) (lf 14966579351) (lf 14966579351)) (node (lf 34638710399003) (lf 136353669906516) (lf 34638710399003) (lf 34638710399003)) (lf 121510599237829) (lf 139104396091597))) (node (node (node (lf 7379454313395251101828) (lf 1925339) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89464347826474012186542088) (lf 16107044869) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208974138999439392) (lf 14967070875)) (node (node (lf 117108257235091) (lf 3285391) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 14630920282) (lf 7449600047) (lf 7449600047)) (lf 14430036163) (lf 140202699579599)) (node (node (lf 50031738707987) (lf 3178809) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 117659958689846) (lf 1515577) (lf 1515577)) (lf 6376005711) (lf 66527500738633)) (node (node (lf 106113677910169) (lf 3375473) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 138553095848026) (lf 68723570860077) (lf 68723570860077)) (lf 122610110881943) (lf 16175194287))) (node (node (node (lf 1679533) (lf 141304224522429) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 12080701492) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602264933595545760) (lf 68725718556749)) (node (node (lf 47832447000599) (lf 3211535) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416605737) (lf 98966247473176) (lf 35737416605737) (lf 35737416605737)) (lf 128106595147913) (lf 123710025212113)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 66524279119897) (lf 15704997946) (lf 66524279119897) (lf 66524279119897)) (lf 16040714439) (lf 15638012073)) (node (node (lf 11476983971) (lf 3219847) (lf 11476983971) (lf 11476983971)) (node (lf 106115557138589) (lf 17047568510) (lf 106115557138589) (lf 106115557138589)) (lf 66526426882121) (lf 62129722499121)))) (node (node (node (node (lf 1335431) (lf 9445818464107209818288) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 1089553) (lf 125906229469349) (lf 125906229469349)) (lf 69823216705591) (lf 136904298930391)) (node (node (lf 139273) (lf 141304359002337) (lf 139273) (lf 139273)) (node (lf 7315234859) (lf 1917063) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 9298167940976811278492)) (node (node (lf 31338296188951) (lf 3277083) (lf 31338296188951) (lf 31338296188951)) (node (lf 1387141674337476628) (lf 116559507521576) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 981897982156300482) (lf 9445746396616225063072)) (node (node (lf 2080595991) (lf 3539285) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 125357748158536) (lf 101716973658265) (lf 101716973658265)) (lf 8265082710607389065360) (lf 68726792429613))) (node (node (node (lf 188423) (lf 140754200363192) (lf 188423) (lf 188423)) (node (lf 11745435815) (lf 14227767301) (lf 11745435815) (lf 11745435815)) (lf 9371810785588751548590) (lf 9150593986187843141784)) (node (node (lf 84672462880915) (lf 141303419248833) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906349229) (lf 12215001142) (lf 15906349229) (lf 15906349229)) (lf 8412670170696942895236) (lf 123710025195727)) (node (node (lf 119307817394325) (lf 3162411) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309015) (lf 119858847760436) (lf 4228309015) (lf 4228309015)) (lf 14832738507) (lf 16040927399)) (node (node (lf 35736342749209) (lf 3490145) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414164371814563866) (lf 123159664394326) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 120960776315076) (lf 9298240007368016167116))) (node (node (node (lf 237573) (lf 2072701) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 16912449541) (lf 101716168335525) (lf 101716168335525)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 99516339658901) (lf 3482023) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 15302008932) (lf 16040468655) (lf 16040468655)) (lf 48933703852101) (lf 9371954918371161194654)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 66524279136309) (lf 15704965174) (lf 66524279136309) (lf 66524279136309)) (lf 7449731147) (lf 66528037642281)) (node (node (lf 123708011454621) (lf 3482023) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311925) (lf 131956428636256) (lf 68723839311925) (lf 68723839311925)) (lf 122060287959190) (lf 16040943823))) (node (node (node (lf 647185) (lf 8523735103) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 12483354682) (lf 1400875) (lf 1400875)) (lf 1597507) (lf 123709890977997)) (node (node (lf 87421443301523) (lf 3326223) (lf 87421443301523) (lf 87421443301523)) (node (lf 91882494582086001678942224) (lf 109961363914776) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595131529) (lf 141302345490649)) (node (node (lf 6241624093) (lf 3408201) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 139650460008506) (lf 66524279021593) (lf 66524279021593)) (lf 53331750412361) (lf 136904835899593)) (node (node (lf 55528088969251) (lf 3441021) (lf 55528088969251) (lf 55528088969251)) (node (lf 139100905971885) (lf 138555109113976) (lf 139100905971885) (lf 139100905971885)) (lf 66526963769429) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597603) (lf 991319) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 11274616837) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691405487) (lf 136903762043033)) (node (node (lf 1187977) (lf 141304358904033) (lf 1187977) (lf 1187977)) (node (lf 4094009381) (lf 16644104312) (lf 4094009381) (lf 4094009381)) (lf 112713432342723) (lf 53332690034775)) (node (node (lf 84628054252200188107210772) (lf 3178789) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 103916265447573) (lf 125355600674856) (lf 103916265447573) (lf 103916265447573)) (lf 1679437) (lf 1603340847951945764)) (node (node (lf 10805829787) (lf 3473751) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184553) (lf 138551887888456) (lf 136902151184553) (lf 136902151184553)) (lf 1744981) (lf 132507057873101))) (node (node (node (lf 1237127) (lf 1153058409375531192) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 14630469637) (lf 12282355879) (lf 12282355879)) (lf 1581121) (lf 1558297154291458122)) (node (node (lf 46732801122323) (lf 9482770506746634698944) (lf 46732801122323) (lf 46732801122323)) (node (lf 3288719399) (lf 12886089792) (lf 3288719399) (lf 3288719399)) (lf 12027664488512300269574) (lf 140202833862871)) (node (node (lf 6789122479188201341064) (lf 3375413) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091735) (lf 131953475846196) (lf 105015777091735) (lf 105015777091735)) (lf 15906513101) (lf 15973810342)) (node (node (lf 53328528777241) (lf 3424613) (lf 53328528777241) (lf 53328528777241)) (node (lf 855787295844155546) (lf 136353804124246) (lf 855787295844155546) (lf 855787295844155546)) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 1286289) (lf 1711436585126035516) (lf 1286289) (lf 1286289)) (node (lf 128104984289447) (lf 1187847) (lf 128104984289447) (lf 128104984289447)) (lf 106115557171377) (lf 51133398294557)) (node (node (lf 6641530511650192507012) (lf 3211529) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226791) (lf 16107315312) (lf 12819226791) (lf 12819226791)) (lf 99135754527523827993837576) (lf 1843297)) (node (node (lf 120407194820755) (lf 3440961) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772715033) (lf 139650191573046) (lf 31339772715033) (lf 31339772715033)) (lf 14027448523) (lf 16712016101)) (node (node (lf 8265006124671624773776) (lf 3375481) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723570810909) (lf 15705342052) (lf 68723570810909) (lf 68723570810909)) (lf 1777753) (lf 9372026984762365821102))) (node (node (node (lf 9961593105864873607174) (lf 17249067247) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 139103053766869)) (node (node (lf 118208171548823) (lf 3162391) (lf 118208171548823) (lf 118208171548823)) (node (lf 132503030849705) (lf 123155503644696) (lf 132503030849705) (lf 132503030849705)) (lf 8560262138234951729288) (lf 123709890961617)) (node (node (lf 14832345243) (lf 3539273) (lf 14832345243) (lf 14832345243)) (node (lf 101717107974313) (lf 119859653066816) (lf 101717107974313) (lf 101717107974313)) (lf 62128917192781) (lf 136905372803241)) (node (node (lf 55528894308389) (lf 3359103) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 66526426865689) (lf 132507192107217))))) (node (node (node (node (node (lf 286739) (lf 132507191877809) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3539327) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 103972048137830297584173080)) (node (node (lf 1433735) (lf 141304358756543) (lf 1433735) (lf 1433735)) (node (lf 129205167055019) (lf 14630469639) (lf 129205167055019) (lf 129205167055019)) (lf 46734143692867) (lf 139103322218701)) (node (node (lf 118209782210711) (lf 3408153) (lf 118209782210711) (lf 118209782210711)) (node (lf 7084346957107568115856) (lf 138548666662936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 113813212455107) (lf 141302345441489)) (node (node (lf 14832345237) (lf 3211601) (lf 14832345237) (lf 14832345237)) (node (lf 136902151184567) (lf 136352327729216) (lf 136902151184567) (lf 136902151184567)) (lf 114912858317001) (lf 15906726059))) (node (node (node (lf 303109) (lf 2039929) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 12214902838) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200686117023) (lf 119311307448473)) (node (node (lf 1543675923) (lf 141304224751809) (lf 1543675923) (lf 1543675923)) (node (lf 12684992683) (lf 10200743953) (lf 12684992683) (lf 12684992683)) (lf 125908377182403) (lf 69825498701911)) (node (node (lf 119307280507029) (lf 3260711) (lf 119307280507029) (lf 119307280507029)) (node (lf 103366442524820) (lf 139649252048936) (lf 103366442524820) (lf 103366442524820)) (lf 6241787981) (lf 128108474179749)) (node (node (lf 12819095707) (lf 3440987) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433495704) (lf 125358553464916) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 1531272257522401300) (lf 139104396091621))) (node (node (node (lf 110512261243017) (lf 2089195) (lf 110512261243017) (lf 110512261243017)) (node (lf 89462576903014139050622984) (lf 15301910628) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 11806208975238779568160) (lf 14967087323)) (node (node (lf 83418980732527781374738436) (lf 3195139) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468971) (lf 14362001425) (lf 7449468971) (lf 7449468971)) (lf 14430052551) (lf 140202699612375)) (node (node (lf 7969822190145161560200) (lf 3522869) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 101167352037526) (lf 105565330604086) (lf 101167352037526) (lf 101167352037526)) (lf 1695823) (lf 66528037642341)) (node (node (lf 87046201075363972919820304) (lf 3162479) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064504365) (lf 15705260122) (lf 33539064504365) (lf 33539064504365)) (lf 52232641372183) (lf 16175194347))) (node (node (node (lf 1679493) (lf 17249050813) (lf 1679493) (lf 1679493)) (node (lf 128105521225897) (lf 11274616839) (lf 128105521225897) (lf 128105521225897)) (lf 141300197695649) (lf 53332555767837)) (node (node (lf 1237015) (lf 3293453) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 17046683665) (lf 35737416622121) (lf 35737416622121)) (lf 119311039013063) (lf 12986944728738600452128)) (node (node (lf 1946378261) (lf 3178821) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023605) (lf 119859250413626) (lf 66524816023605) (lf 66524816023605)) (lf 14966972619) (lf 16175145129)) (node (node (lf 2886000675) (lf 3506553) (lf 2886000675) (lf 2886000675)) (node (lf 103916399665325) (lf 16108044400) (lf 103916399665325) (lf 103916399665325)) (lf 53332287348809) (lf 62129856913489)))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 1106053) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956087) (lf 136903762043093)) (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 15301640199) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 9298167940976811344076)) (node (node (lf 7896026205551422750854) (lf 3522841) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8855301943827363070096) (lf 102265856147496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 120410416439491) (lf 9445746397716005191840)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 106115288703145) (lf 117661166649416) (lf 106115288703145) (lf 106115288703145)) (lf 132506252353743) (lf 68727060930637))) (node (node (node (lf 1351813) (lf 141303956054201) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 12885991488) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 136904298930329)) (node (node (lf 10134659219) (lf 141303956250849) (lf 10134659219) (lf 10134659219)) (node (lf 15906250925) (lf 12080021521) (lf 15906250925) (lf 15906250925)) (lf 125908377247941) (lf 69825364451415)) (node (node (lf 119307280507017) (lf 3457321) (lf 119307280507017) (lf 119307280507017)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (lf 7315628109) (lf 127558718357668)) (node (node (lf 14966841503) (lf 3408225) (lf 14966841503) (lf 14966841503)) (node (lf 1414164371881812010) (lf 138552693194836) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 121510599237781) (lf 139104396091565))) (node (node (node (lf 237585) (lf 1925307) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582280) (lf 16107217008) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115691421881) (lf 999920078253801626)) (node (node (lf 99516339626131) (lf 3350935) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 15033171985) (lf 11879702699) (lf 11879702699)) (lf 14430101703) (lf 140202699579551)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35737953558581) (lf 119858981978166) (lf 35737953558581) (lf 35737953558581)) (lf 7449747535) (lf 66527500738601)) (node (node (lf 123705863954585) (lf 3408241) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860061) (lf 139652607492186) (lf 68723570860061) (lf 68723570860061)) (lf 119311441649815) (lf 140203907735759))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 12214255623) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9445602264933595480224) (lf 68725718556701)) (node (node (lf 84023517438318590189256710) (lf 3244303) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695672361) (lf 100065759117336) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 141302345490653)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 35737953443865) (lf 131953878499386) (lf 35737953443865) (lf 35737953443865)) (lf 16040845519) (lf 136905372803301)) (node (node (lf 93469629776035) (lf 3375485) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472885) (lf 136355548954736) (lf 139101174472885) (lf 139101174472885)) (lf 48934106505241) (lf 13577312605488510992464)))) (node (node (node (node (lf 1597575) (lf 9445818464106941382832) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 1187973) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 123709622509721)) (node (node (lf 270353) (lf 141304358969585) (lf 270353) (lf 270353)) (node (lf 3288703013) (lf 16107044871) (lf 3288703013) (lf 3288703013)) (lf 97926090784102505085681668) (lf 9298154428528259072156)) (node (node (lf 48930482233367) (lf 3178785) (lf 48930482233367) (lf 48930482233367)) (node (lf 1387139475112755220) (lf 117659019165736) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 1053955576194228418) (lf 1876069)) (node (node (lf 4228112407) (lf 3359063) (lf 4228112407) (lf 4228112407)) (node (lf 136901614280873) (lf 15705112648) (lf 136901614280873) (lf 136901614280873)) (lf 8855378520966094717072) (lf 13429734148748914294828))) (node (node (node (lf 319495) (lf 140754200232120) (lf 319495) (lf 319495)) (node (lf 12282306727) (lf 14228168788) (lf 12282306727) (lf 12282306727)) (lf 9371810785588751548574) (lf 9150593986187708924056)) (node (node (lf 1220629) (lf 9482770506747171700960) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 12482723857) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8412670172895966150788) (lf 140202833862875)) (node (node (lf 101715094446217) (lf 3195179) (lf 101715094446217) (lf 101715094446217)) (node (lf 3691307031) (lf 123157382692916) (lf 3691307031) (lf 3691307031)) (lf 15906480331) (lf 15637995687)) (node (node (lf 53328528793625) (lf 3514795) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819341499) (lf 125358687682646) (lf 12819341499) (lf 12819341499)) (lf 990910679573102740) (lf 9298240007368016167084))) (node (node (node (lf 368645) (lf 208915598770268) (lf 368645) (lf 368645)) (node (lf 92919941079177) (lf 16912523388) (lf 92919941079177) (lf 92919941079177)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 117108525703317) (lf 3514795) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 1916945) (lf 11745452199) (lf 11745452199)) (lf 99135754527527676485877828) (lf 9371954918371161129118)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 35737953558569) (lf 131953610063926) (lf 35737953558569) (lf 35737953558569)) (lf 6375989319) (lf 62129453998121)) (node (node (lf 123708011454617) (lf 3506545) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311917) (lf 136354475212896) (lf 68723839311917) (lf 68723839311917)) (lf 118761685827734) (lf 16040943791))) (node (node (node (lf 385055) (lf 8523604031) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 12885426183) (lf 32438747504683) (lf 32438747504683)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 100615582834835) (lf 3391763) (lf 100615582834835) (lf 100615582834835)) (node (lf 91882494649641645491191824) (lf 116558433779736) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 8560262142083443769540) (lf 141302345490641)) (node (node (lf 10805813403) (lf 3424585) (lf 10805813403) (lf 10805813403)) (node (lf 94300641436780481776877592) (lf 109964048269376) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 62128917192783) (lf 136904835899561)) (node (node (lf 55528894275619) (lf 3473789) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100905971869) (lf 139654620758136) (lf 139100905971869) (lf 139100905971869)) (lf 53332287332377) (lf 13577312605488242360368)))) (node (node (node (node (lf 873787397950718084) (lf 991287) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 11275378728) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691372719) (lf 123709622493385)) (node (node (lf 1319057) (lf 141304358904001) (lf 1319057) (lf 1319057)) (node (lf 7315234853) (lf 16912449543) (lf 7315234853) (lf 7315234853)) (lf 117111478853827) (lf 53332690034767)) (node (node (lf 84628054252196339615170568) (lf 3309861) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101716973625493) (lf 15704850472) (lf 101716973625493) (lf 101716973625493)) (lf 5436448843) (lf 1603338648727093284)) (node (node (lf 10805829783) (lf 3539287) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184537) (lf 139651399532616) (lf 136902151184537) (lf 136902151184537)) (lf 51132995510293) (lf 132507057873069))) (node (node (node (lf 1368199) (lf 2089213) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 14630821978) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738356162593) (lf 1558297154291458074)) (node (node (lf 29139004497941) (lf 9482770504547611443392) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228259887) (lf 13422362641) (lf 4228259887) (lf 4228259887)) (lf 118210990497987) (lf 123710025162911)) (node (node (lf 7969714099905612644488) (lf 3391797) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107859607) (lf 136351522422836) (lf 101717107859607) (lf 101717107859607)) (lf 14832738501) (lf 15570878630)) (node (node (lf 53330676293661) (lf 3457381) (lf 53330676293661) (lf 53330676293661)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (lf 990910679573102740) (lf 69826572574799))) (node (node (node (lf 1417361) (lf 1711436585126035516) (lf 1417361) (lf 1417361)) (node (lf 128104447402121) (lf 1105937) (lf 128104447402121) (lf 128104447402121)) (lf 106115557171361) (lf 68725718605901)) (node (node (lf 7822122132367603810436) (lf 3178765) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040452263) (lf 16643981329) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485877768) (lf 53332555735073)) (node (node (lf 837756402579759250) (lf 3473729) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279136297) (lf 105565599039546) (lf 66524279136297) (lf 66524279136297)) (lf 14027448519) (lf 15638241481)) (node (node (lf 8265006124671490523280) (lf 3408249) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187765) (lf 131956697071716) (lf 106115557187765) (lf 106115557187765)) (lf 53332287348821) (lf 1974385))) (node (node (node (lf 1302673) (lf 17249067231) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 14227767303) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 121510733455517)) (node (node (lf 118209782161559) (lf 3211543) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607919) (lf 125354526933016) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443769480) (lf 141302345474265)) (node (node (lf 10805813397) (lf 3162443) (lf 10805813397) (lf 10805813397)) (node (lf 101717107974297) (lf 123158187999296) (lf 101717107974297) (lf 101717107974297)) (lf 62128917192777) (lf 132506789159081)) (node (node (lf 55528894341157) (lf 3383707) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 66526963769417) (lf 132507192107185))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x337451a8621106e20cc1c587451a2b093450e4d0f9a1e2902689c92f088a344646a895e9a1f22646454d0d907e322a685c029004e00940118c53070220dc41a86210e8a28d42d3898d11a224ac684c24d1a0f08dc50e4d05903a3192681c4af00dd3406013802305e61d541238c59105133fe1c0834499fb0f1442d4cfb91aa24ba67cc4a30b6933de3d9806e99eb19942d54cf38ed633c61ce883499df07ac1454ced832a01540008a090812103c0a780f3122627b447f4ceb943a08dc674c3830691339e40f8a5099cb13342ed4ce393be336e4f989f099a71854662c8b31065319651c8cc514a201ec08b8115032a039c02a8027004a008c0008a0918ca289407988ff1192244c0a78cc7143a3144516838719a6288418b893f128a234446b892b1326093466e8745146a3356307883899a7335466988b10e8a293441c87570c3228c2663c38b19bd31461d581b31426009c0128023087a07045208cc719b6288418b893f11a224ac628824699b718546298381068a08f466d4ce18c1e20da66fc237068d337601480250b4d336e21c8cd98d7e1752632c1b3142600a401380250046208c52c8c65143a331c52081c1145a226c66a8a21062e24fc4a288d111ae24ac4c9824d0b4e1d1451a8cd78c1e20ca66ac39319a61d1441a4cc78c2a226435e87130bb21c3c2af84c70a7620cc3b1859698cb00a401380250ed631945108317128a235c4c985a7146a183c660883914820e746634cd38052009c0128023049a24ac468898d1376169c38f8a35148a33463078ccf8eba20e2666c3931069332e30c883298cb0e5c64988350c2a226c6324cc7838228b265fc615197d331651c807b022e0454073881f144a009c0128cc5143a206c52c8cc7145a108c6648a21062e00a40138025004624fc4a288d111ae24ac4c9824d0b4e1d6463c4cc986f60d12663c1b30052009c01280230382290435e8cc1146a169c4c688d11256091c12682f30eb22934518889d0c26164c3894cc58052009c01282371956288418b894511ae264c40d85a714b228d46608a41038228b4661c38308460d22660c60b197f1af42ea4cbd8c2628c265dc89f08e1316662c892e99731b242ed4cb7842a0c9265ac30508e532ce30585d484532074528407b81ce01ec11480ed144a2874111881d14a20e2c1a3494791b2251a658c39d060a09c2657c61518950fc61f8806e845301ec0ca80030002282419b80f3120623344938228995b27cc49f831699570df41a34ca98b4e329e46b8992994b229c41b4ca3914a20da650c5a7193f26fc4ea8990993b0c5c64dc993193326dc4a24c9792ea32564f9898c99270e5c41c4c919856250a4eec9dd191b27fc4fe4c8993c62742641c65710b5317e4bc8c5993aa279203dc117022a039c62c807b0e8a317c0768a25190629441118c8d18a62884644893d128a236c46b894f1326324c51681c10782290464883ae9927314c51083870692100c41a83af114e0f2c52a4c91805200942048a59113220cc31085a71469320e3a282230eaa320a492ca110006282403e822b11de276c4924c5f80f6317c51c4c8f870e20d262fc22318be29443a28c4714621d5c641ca4d0e7a1f1c524443f98de20d203dcc59044604540ca80e7004e008c03d80ed144a320c528843f04a224ac468893f19113236514834b085a322e4108a589913314c63f8a20887f088c512843f057a314c5108055004e0094001800114120c5c115893d1246236c464894f1226053c63d83ae990f236c4a74c8199020d2a642ca1314160e1c1a48421083e0242641c81d00f532065098a0b085610a404849738f921d0203dc117022a0654073800114120cdc0798903119a249c4b9807a98ff009c012831698fb0e1c41b443f880610fc1a48387145931ee17281b3077e11041e58a2d14aa0e1c453847280f728e40148027004a008c0028003141208ac03d82bd097a0944495893111a2235c4c6897b0b4e137463cca3518ef28c463ac4c718ad31ce256850098e331a44984c6f872631b618b8a2098d71d744194c6991ae25ea633c6251065319651681c11481318e1c98c61916220d262fc7450eb228c462ec4c70e7d25c64ed897098b30cdc62c4c5b86f6315262cc2c300ae000c504822b1246232449b827898af18342eb45a38b4628d2624c0290046312262ac3ef08e5314e1c0834698a307041798a41149a313e30a8c4d8ec6312e4578832989313742a584e0988f131c3b4873e988b0f2c1894c4389261c7a620c0d9073221b41934c3f913230f631788369877183c2ea4c398e5e1cb42a087ab00dd30de397872d0a8212c2618c56d186130d63ed856d012130ce118876b0e7d30c61708090985f2bf40618b36985b02dc2d24c2b91aa26fa614c8d1131a1692611c00b03fe308a476c8ed184f016c470c8c911c1230e461800a984b002c611c05b118627ac46f494993fe2522610c78d183f0f5442c4c1d898e174a60dc49317253066005807d118e27b44764c1791da01f260ac149016e02d2609c8d313e9304607f85d6981f131c606c2370e7d302e06c85ba98130d9c5a34c07968e30161b88b0c980717745fd85b5095a30066008bb50bfe2e3a600c5e90bda2e4a5ffcb490bda2d325fec35506b62cb25fdcbfb17fa2e842f48ba497fb17d42f18bb497f72eb45de85df17ad) (q (ReplayFast.packedGroup 6 0x1f45148547190231e411e8a4119b333640484d87804e00946c38a21062e24fc6638c7911a22874520895b115e112c1798a4c9b1306bc16e84389b0f17746c2cc53070220e46c1c7370bad016651c80e7104601626c0c31b1aff35f442d4d2b9a5624b2114c63f147901ee6508c42800b001403d82289aef00a4013871e9a8312b43954c578f5a35021d6c423199101ee03d80050b8a03b451280e718ae100c67f8a211aee28b41c38d6d069228a41d6833706d2341a6becc13128135de1b28337075a0f546aeca29108a295262bc00501da289403d85c501ce315c1a68d7714b235746ad8a2d084633fc5108369106a35ee3b58a1c9abb315c44d8d5c9a2319946888cdc9af3304c4c74d77904200126baccdd1469315e01180250246242c46a892f1212234c4ae8c571a12288448388d1127e009c18b4d6d88360d12690c2370e793426013802318a60e0411188350e8a3422685cc530446342a62bcc571a0328b4676c89b1915315e223882114b222446908a54922700a40138023106e20cc1c583870e8a1dec3ba8a1d145a293452282f304a2232638f83359a8624aa002c07b032a039c02a800114120cd419780f311fe2324489814f000a315c6768d6d1a0135ce2b688169a0300940118123120e242446888d3127e257463f8a211a0228b402bccc90846015a680c81b14b220fc52a83c5088d33b62018ced069a0d12676c00100aa0654504832f01e623fc4648913029e0eb42018a3900f6039c012802302460cdc4868a2111ae33244f38345069628b4414837d044633b43a28a1d14b21d646808a31149a35c63e48d6f898e1cea6b6c37506da28746938a209ad70f2c6414d678eaa357e50e8d27846e32aa62bc0050dc728e40738d2700af206c52c400580aa06540008a09066a0cbc07988ff1192244c0a7807b01ce29440028403075a33fc5108057066e0da46974337804e0094011812306363544483405781ce0cd452880051472177402b8837070e28b467680599a66296202bc00100aa06545048335065e03cc47f88c91226053c00283ad004e039c528840319fe288401281190636250446989f502a218e451c8337145a33b452c8d23113229546418a40800b294402a81950002282419a832f01e623fc464891302a2053c48088cb11de260451c807b01ce00a4013802500ae315c1a68d5f1ace28b441b86150c1e290451a86530b56262c4c6899311b6234446b89a3135e25140028a59084633fc1a48a2106d20c6441a8a1d077e0974235400580b20014350863d0dc615242824d6985ba02426b3c34d005200941b2836f144228746ab88350c2a183c30c877d148228d45188a4d0ca635962d5857f1ac7263c3758d6191a626c26afcc57142228246ae88b3114e226c4588a4114aa296452686a10cae1b944d688db13fa21ec3df87c100f935765168d5b86de34be6638a1c9a23264c42d88d713f1315e01480250046048c483890911a2234c49f898d12ba26c463f8a2118a633fc16e8c571aae18543078a41146a194c2d54c5798ae108c45988a714b2290452a86a10cae1b9262bc3ab145a111c1e28a551122229452c8439148206bc3508c3b0dca194c51a405794a201540ca800114120cd419780f311fe232448981510c72053c49b8a3900f6039c2ee811900ae0e1c41b8337870e22cc44d8d11066e28c451a8c57187615ac36b84210689015e2ee8a511472015c0018a2d1a5e355c5108c7f078224f449f88db11a2253c4ad83af08860aec13c4d598ec620ca6abc381106d34be51685dd075634bc6ab8a2118fe0f044a08d2b088d355e6298cff05ba10e46aac1af0ba934be6918d2f14aa33fc1e28a21088e31fc6a7cd5112b50cd651c8a25066a353c5164d15804e008c3a287811a29354e1c988369aa327cc49f4d4f80f634fc69e443f804e009421f4d4d8052008c3a28d4b8ec613846a4c57f1499351e35985d49a8b009c0128c6f106d34f60738029004e00940118331103e208c5288a591a66048c48388d1127e263418b85a7144228d41c98ce09a67177469e85dd1982175c52084c71a65350e4f989ba9a831ebc0374d3f903e208c528889b14b134e64f38d17936e243219bc5fd0bee0cda688c6010c0a0cde52088b314a10cd6512807b01ce345c19b83350bba28941ac8a391a72208c52c8d111a7b28d42fb85fb148228c435e8d349a23349c52885dd004e008c660883314821d143008a310ef61e045268a1d049a0bcc4978d11089534ee3bd88329a73289451c881f1046294452c88991a6f290463cc6010bee31e269ac4c70bb10cde19b8a249a6718045184c478446311a698c8d313c124464f589109a5f177444385d49a5b2784695c9e312b934a63c08c929a4f17f43018d25946a33045204d23912a2244520860314a1345e512835900f600940118d170245347e4218a3c9a2f2424469895d1a3e295468b8d21066a111a690c3c5109628a268fc83f1a2f208c52c4c658e8a009c011825105e61d8c526407b81ce3194076807b145a28946868d169a3b009c01188350e8a093468dccf31439346663884e09a2f28b4512881d14a20e1c1a24d0d8846322a682c3ef06f611b203dc1c1148231940768a2500f6045c08a80e7004e00946828a511a1a29546878d0b1442345c1ea831a9a2f009c011893f128a234446b892b1326) (ReplayFast.packedGroup 6 0x34246364337804e009419b81c11482188451a8d0b1442327466e4337804a008c091890b11aa24bc6848a21066e347c1e08d5c8b4728944928c49038229040d98d57144200a40138025004620dc419891307161d145188a1d1a460944495893111a2235c49f898d12f60c6c27083d50ae6295438a86510d06168a691c745004e009422082f3063629344a1876f11aa29144df8d76924b28944928c4998fa28b2492c023004a048c48588d512f224bc5128027106e20cc489838b0e8a28c450e8c49049a0944173892498df31bc6874d1f87aa0cda637ca2518de20bc68f8d0100460094091890911a625741a28403088e208452c8891085a29541e28a2898df31bc68fc1c11a0131be6808023004a048c48588d5125e2424469895d144a31bc510833707aa336652a8c8b9122322a637c027004633fc62983810806088c41c84470e8a0efc126832504b22872114cd471479000e51c805901ce000c08a8229069a20d43a28c850c3228c43078a350c2a29040148025004631bc2d58ca9931a23444ba8d4a990b0d3441b4229845218543078619148228d45188c85195228b2642c029004a229c4588c8499530d641b78d2f1449321652a8a4d0cca3592640cd630b5531e64c689f3135d08a60148025045228b445988a71162290452a8a4d18f228d433285ab131a23444d786e50d36175263cc34d0052008c61d85d70d3620e425d87450ed228c42bf84dd0dd210fe6b089768453284c505835906ca0dbc5128a21143a33fc62982330bae17542b581af0121000e51c8059000608a430c8a310c1e28d430a8a4118f228b4014802518de16ac4c6899311a2235c4a2843f119725d46a64229800628e402c80e70452232c516493399522512465c93311aa250c6a2422981ce001402c8a390006232c51a8927146231e452088330e8a337401480250046262c4c688db11a2268c48389750246137427081b3097615cc2ec87150d361acc328822898f300a401280230382048c48388d1131a16ac637c6650ca6347c52a48cb804a008c2eb893311aa242c09181c1148233044658a58926720cc3a285d7097600a4011892f12f213745188c471a29232e25d88330e8a20dc0148027004a008c4938a3109ba25d4468893f10460c5c4658a24924f1da44194003947201640738029004a008c49380030c2a183c30c882f148228d45188c6f145a229c4588a5512662932637c4030052009401181c10246241c468898d0b56199452a889114b2103c1a28a248007249c2018a3900b2039c0148027004a008c0018a2d1166229c4588a4114aa293463c8a350cca16ac4c6898f1326234446988d7120e24ac4fa89450246216c42b81b3077e1e345228c6f107211a43a2877705ca094450e4c6f804e00946374c799162293444d8a59114e29544598a411426282c01480231876175c34d84bb0ad62334518857f09b225dc46989b10dc2195c51e86c9012231e4512823d190931e620a88511451000e51c805901ce00a401280230006296444c8891148229540e08123120e242446888d3131a26c463c8c3b19ea28d263cc69b0d8e1b9432b8a3c924f28e402c80e7005200940118927145a22cc45388b1148229545268c510c1e186451a8a31126719942bf85ab131a23444ba89af09b224cc3704c51805200940118c51146215fc63c8a350cca16ac4c688d112ea26bc26c86e109761a6c2ec4c798afe00a40118c3b0bae1a6c25d84d912ee234c4d886e10cae29244268a3c98a300a4013802518ea28d433285ab131e264c46988d713ea251442b878d148a1dd46378838924f28e402c80e70052009401189270c2a183c30c8a41146a28c40e08123120e242448588d111a623544c689b112f216ac3328a55114629342bf86e909b224ce34d84bb0bb5249e02c8029004a008c0018a591132224444b8a4114aa29340e081231212242c46988d512ba25e4225844705e60f5450e8a21192634a43a28a310afe1382001ca3900b2039c0138023000628d44938a31126629044578a4d19ba2634468892b104628946638a1d05e61d5c12849338052009401181c10246241c48488d111a626344d885ab0cca29544518a4d0baa15fc34d86e8924f009c0128cdd1326235c4a28823062e2894510876912070e0441c48cd898e175a001ca3900b2039c5098a0b004a008c0018001141230ec2eb84bb0ad6131c5188933024606440e08a410d7e024415c8823144a03cc6638cd91206287464088cd1452249c1158c50926700a401380250046241c48588d111aa24fc4bc84dd10461d1418b8a251072232e1c08a2080b3171402c4335866a35da371c7a900dd065e0cb89e880b301643718a50832f093408cc8d91265045e3cd881280b328e42ee80e700b228b408c8c7d144a039c08c81171a7904664598d3680b328e408c81170bba039c5088001141201645128c791a4629046998a591a56100c0cb841101e62404465834b11de01f42a38cd99426282c11e8cd89a57177441b838b143a1774419802700461d143b18a4d05e6112c69582509b0f278c4964d238bba18044898a3098f301645128a390232045c0738027004a00045048d870806065c67f80f31442240446588ef18f2296444c8d23148229542fb83d5146a0c6c61d89410d8e234c51e89f5190531e62ee8a131416284450484110812))) (q (q (ReplayFast.packedGroup 6 0x772114c003143220e42ee861d0b8e28e202aca510452000c50c80551472181c0148023106a1d1441b890d8bba18c4317890d146232a4520490d8bba18a46ba40558006286430e88370006286430e80551442009c012839f074228b450e8317127e23444958c651065234e395886b0b6908a652882291a1e234c68048db8bba24b2469c0551442000c50c88d30c5228d446d8cd891a7243402a8a211072322c36e8a5511a60f544a78657109228f24cbc9f3125524360018a190c0f0e344128a248453294402a8a21000628640738a390c3a2434114860691b70f54332894e8c0f00a401380250046175c41c84bb0e8a236c51884dd195a25d2114ca51147224340018a190c3a015451080e71072181c46d8a310be6290445988a5145a29541ea894f0cb608a246dc745004e00943ba8a451aee232e4df88d50c13250c18b460794a2000c50c8a39121a000450486091482181c61f89a114b2231441188fd01e1182651c80e714a228d461d8003143218744868055144220e430488cb1a7e28b2304ca3901ce29440018a190c3a175c25d87450052008c0008a0901e223f446289a10c1231fc49f894311a223544ba89bf09b6236c6a448d3887a009c0128a55117a0f5446d8c910635232e0138025062e250446989f51195253e01380251b0124360018a190c3a015451080e7004e00941c6839f074228945168a1d062e24fc4a088d111a6256c4fa890d14822294457889914aa293452c83d505e6103c222490d8baa232e4118a5911221b1c52a8a3d07aa320a02cc9e3133501560018a1900b228b402a890d1aa6000c50c8399106a18a4318862f146a28c44658a40925f27fc4cb405580b228b46768054925b18a43188a3514623374332857f131e3584370405980aa000c50c839900b224b441a882114b230fc52088370c5218c451a8a31119733744c688d1119524b602c8055000628641cc85c7105624b452c8c3f112e29045268745000628641cc80e71426282c0138023004224bc50e82f304a224ac468898d19ba28d406c81430ed20132497c7450eee34a45228a311aee350c465492d904201522e3c00314320e6401480231042296461f8891112e290452a8a4d107218a43188a3514623374332857f131a23444ba89af09b2171c370490d8bba17161cc883680b3171402ac0551472000c50c83990c3a20dc0738059145a22cc45388b1148229546288a4c80b3015451c800314320e6430e88390e8a20dc0738a13004e008c21e805914b230fc4488897066e290452a8a4d146a1994492898d131e2344469892b13ea215c3c68a450eee2874075c2f304a1016651c800314320e6430e883901ce208c5128d8318a5015651c800314320e6430e8839106e039c5098a0b0042015451680eb144a33fc629845b0446051402c825f009903ae0018a190732187469f883680ab28e40018a190732187441c883701ce284c0008a09087a03ac51280f119fe314c47e84030446231448b8059146224b402a8a59187e0cdc486492d8732187441b88a5066a243652085f3146901663a2877500b2345202ac871087a1d1400180e700aa28440138023198e2874126892b125a234446989bb12ba236c52688bd05e61b7422581910389236e3a2876f00ad03ae21e800314320e6430e88390e8a039c50980270046208c52c8c3f14820cdc51a85f3146234a4623877501d6287219bc399187e187406c8c3b028216e4367818303b90cd61cc861d106e036462085b881d7093402cc3351489015e6bb8a44800b08543b9872c8007000c528881d1472000c528805901ce00141b6892f144a015c5168c6d14b2108c0148027004a0c5c49f894511a2235c4ef89931052169c51a80eb19d5015e1b6881b14b200a4013802500460c5c49f894511a2235c48389930246169c0e08d24800b000c528892f144a001451680e700ae2882075c75918ed00160018a5106e628e44978a251442016400280e7005200940118c7b18da296448681230382290435e8cc101d628d441485a71316263446d88d1129e25d419b8a4d0f92223c201842d107e28a452a83c507610cde19b8753197a176263dc00314a20dcc51c892f144a288402c80e7004a008c6368a59121a048c0e08a411982227451a8a4d18f6359c4144c7b805200944ef8c6f91a226342d3490d80520094483890d11a2235c4c689e70b4e20a451a8c7514621d646af4c6d8006206c52840eb93be23444c680ea98930e3c65a492f8006339a19bc029004612ec263833714612496014802519e923d61ef8324919f0ccc22543378ea6137208ac07d119e23d2075ccc11ae9000e00180ed144a016407380eb022a0cdc6ad8a2d124a28841b48d1a924b039c00180ed144a03ac6ad8a2d1a1a33fa2d1c3cb07610cde1a68027004a0cdc2d18a2106ca28b445988a7113622c46b68a4114aa29645268a290d4e0f2c6888319146a24fc31288d1146226bc489c57f0dd1168e6298d0106de341a19bc34d10721dac50e836f1a0103ae011802500b2039c00180ed144a00140758c6f0b460cdc51689130246249451083871ada28a441a8745004e00940118317127a24fc46d88d1129e24ac68e8cf3044628741a48251080631ec1d84925800603b451280e700b203ac63785a3066e28b46868cc89227009c01289071216234446a893f125e) (ReplayFast.packedGroup 6 0x237e02d88df12ff27ac4bf85049c03017403086910d2a37ec570860f159237fe41f8d969b6f36dc6fec7c715b137ee40d883f15d137e64108ac89ac31f4c56c49b783821b946b08828936b26dc4da4df792820c526fac81f156937ce2538df18e561ccc2414def8f1a1c6a6f6cab51bd7207c5704de990962ae24f8c09f013a0e643148dc8932f265c4f84de78f161cb26f2c89b0142027c211838708e1378e65e8aac9b270f2c42d4d7b86b60dcc6c98ab5155203dc06c8d7a8d8f1b1c6f0c84715b136564128ac891a323444f888568d8f1b1c6ca808300fe1b6433986da9bbf01fc5308125015e04226eec9fb128e0c4a4fec9fd13fe27326edcdb1156937466d78ac09b9303640a346c78d8e37245728ae91b2a1a6c328881b10462b8455a860f1b5e2b046e68aa91ba21bbc6ab883710662ac41a6838707161d143b1875d157a2ab456e8ad505e6010c61081fd13f604641284dd195ca2b443008dd10ec620cc41c88b107022af455881c11bb30f546ebc6e51bab216c6e9ccdb135d37465728ad115ba15fc37089af11a227c442b878d15aa1d744198dcf90720e1c45e4dcd813e027407f8dcb871a05126e4cd95010601fc33e86830dad1b1e030805d0d7a1b1c41f86949b8f15fc2ff86e09b7f02dc6df48d791ae26d26e2c0d30655370e04f809d069a0d6c1b98ab5155203fc30881449b8303fc49f4dbf890a16ea6dec1fd0e3936ee30e8aa89b7318742e24db7814602844518db58ec6205a6d9c81b15c136c64118ae89b5f028c04e8dad898e1da430c84fe9b57186441c4da98bee360a6d3c0c3062d36962f98da38afe1b826cacd951b43210456c4d9f83fa0c4c6488c429b3b027c04e8d9b81fe0e140a24d9990362ba262dc0a1013e020403f8c5b087611ba62dc0a1013e316a6cacd9500c2017434c86b30d2d365e4108ae891af34f446b89d6826304ec09880b491ab23544c64d95810601fc030805d0c8e1a5c41f86da9b27027c04e834d06e605145544d919b022b826b0cd6113c1363e02181fd01d536360fe871e9b170bcc12746d38da6212436c4d8383821b926c0c81d159135ee04f809d00fe2984085810f06fe051a6bbc0b701860c9c5584d758bca030c2d28c9b069a0c526b3c81d15c1359617987f09ac7124c2d04d5f814202746aec38b07e5356e1cb88349a9b08ec3a14d4b84761cfa4b1c1c11225236646c89629827304c4de4d498142027c4128821156a2ba4211889b08e135161c083249a7f15fc3f74d3d8afe1fe269bc823156934ce40f8ab5069a0dc455680a1013a08dc1344d2f89221c6a695c8430db5349632884850b79348e3b188a31069347e05b83289913322448448c793da231a68ec4c709f5346e0e0844c91db23b403e4d15853a0a5c2264d11872e09ca687c0bf0629343606185a69a170f042234d0986ce0f041894d078eda1cea680c8df00b533d606185a4918b328438d48c3918a230a676c3d510b533ae061831499cf324438e4cdd881221ea66cc0c303fa0da418b4cc793d625fa1fec47f0a6612da1fdc3fd00d20fea65ec38307e708dc13843f187e60fc265ac53d0a721caa654c7cd04721cf2645c3830685171e26785c682ab05543274c7b8a7e12c263bc4cd18da1cec2ed87cd0f96041c0484c6d803a133439d873f0f9a08fa632cbd10c2a2eda628cc51172618545c74c518c3218ac5da4c478a7e12da4d0c9a118822c4c3a58b9498831d5c3a48b1c94831f3440b4a2d813e028c5648ad10c2a1c4a508cb9f0ea22f924d0c9a117bd28263a2802f006228cc3a8872f148d26fe1b48043024526ee5e0860f176126865cc87511641266e0cf81ab08dd25ee21287d1111d25e61f78326929f131439d494d8f921cea49fc6110bad24b635d870a921b1d9439e48db90320b5440748d591a226bc372460793aa25e22e3c7cb0e75170e3c5872a86f308ec1a343778d3a1b9219bc4bb0e850cd625685be845332544ef405784461cf202ac3991069000652880550002000c50c805704523212198c223068d08a63a280290046243202bc34d1069000602a8a5100020d340738029004e009401182290e8a20ac19a8a2d1166229c4588a4114aa29341988a251ada28a41e58319127e250c46888d512ea26fc02b8a310afe136c27084bb0b86175c51c433586c635ea114c34d0006286419a8a2d1166229c44d88b11482295452c8a4d045228e435388db107108a61a68228866b0d340018a19045228e441c85dd0c5218bc51a8a4119b20f54688422980062864078c61d10710006510805514a20004680834d045220ac3a280031432039c5098a0b004e008c010843d0662289467f8c53044603c4526876b143a0bcc125892b11a226344dd8057146201340a180d9146a178466e40f18efa171a000c055000600045048335066203c41bb88fd13d6253219aca3914a201541a68a21045220ac3a280031432039c5098a0b004e008c0108001141210f41988a2501e233fc62988fd044623144a683790482171c52682f3049624ac49888d111ae26344dd897b00ae28c40268145066a290437d85d4866b29340018a190052008c19b8335146a15fc2f984e080af1d143ba8056866f1b740018a1901ce284c014802514aa22f419b8a350cca16a22e3c82b000628640738a1314160084457877b009a05140a1817f0342)) (q (ReplayFast.packedGroup 6 0x1dd46d54ed381423b4a62ac8a718a939960518e649b9b18746e641178eb6045a63dc03118f5357e3b58d5e988f00c462344d18082134225ac0310969013601d804c8b37028c2cd4595814616522ccc0a30b31165e051859681bb00b406e40e1805a038206fc02d01bd038e01680e286130284184430781420c1a186c0a106190c3e050830e83b3027c0ec4049807601220efc09f03bd012e01d804a83b7027c0ed4c31808230c2084c03d0211042e01e810a821b00f4086423f807e08fa087c03d021d12c601884b081cb00b4072430b81420c2a110c02f0441077604f81dc896f00c425b44b3806212ca25cc0310971087e017821e843700bc10d421d805e087210cc02f04313abe0168eae9ca314cc7284e699cd639a21fec03107f93b563bb88389da70a8c1854ed183820d942234ecf80da1002766c04702893b2e26787429d9320442b188189d8f20845d0425784ae13ea762c047028d3b0e11184bb0e7d278e1ce8ea29283278c4a04ec190462d2a3cfc79d0f3e01ba475c8eb00f93afe0d986ea9d7b137c270847709353aee33583dd10b53ae605f83dd0629239e02d89ab11cd3ade32b8ba293ab1c2440c49d393a627544d94eb5904a2e82759c615106d3a4e30e8836918f3a4c3f7400b918e002a470c05b11c224ea4b5c9db12d53ac605b831492d3261c4f689689d5f02c40bc80e29d5b011c09e4eab89761cea754c65710ad3a9e4128b4a9d4b12fc2eb4ea38eee20d2750c78d1d293a7e3c08daa90771e0441d4e9d8f0220e274dc4c90ba53a6628884829d2f22d42c988169d2b1fc4749c8591d23336c4e747b789561caa371c7ab0dc51ed63da806d0f6d3a3e11b83429d1b1d2c6b24e899d12208c745c82517813a265a68e8790422d72742cb451d0720945b24e8184760d2a21bc1ab035e30ea21ac437011610d20b6c9f5136219ac42d816d0dc939fe1798409088939f608f811d03822c6c0218b929cf713442af856d102539e62158c309cef0ef442782db05151a26346868b00dd1a1e343868900dd11862308453068539d6035806d07f139ce0d784389ce3177c2d04e6f86520c940c280de9cdb108407d83449cd721244288b749cd32f3c4258b669ccf2db41e28b82986f30dc018872e9ccb14f42ca4e638efa356a4c6c9f3131a1682730c5a1192f325c26e4d69807e35a272fc02d006216ea72ec5f31ac5396e30c8d3a9cb3264c2d04e578c1e16e272ac1ab0bb523ae4f588ea9ca707f438d8c910625394623f85169c9f00b401885bc938f27ac4e34e4d8b42327c38f4e4b992e1682724c8971065391e2bf878b1c8b0bcc3fc4e43877e217a720c79b15b1045e05180a10f8e045a639c62518e538fe3c684931c7b215c71dcd790b41263e4f1898e91a31fbc46889ce9c7317ac6c14e378e92215c71acc130e3926f64f189bc9213278c4844e33913620da718c8b11ab138be4588d529c5b0f54061836519da37de4fa89e31bed38ae3b788389c53137c4fa897793c625da713c60d1839387e42486909c3b2b64426869098bf317c26b4dff8036133408485da945b213456c49e1892616aa34bc39b08d11a4636380a3013e01740308a2d13c21a4434b8dff1c1a385e6d98ae89b8707f418b4da19c1e257a4f0cda113c1368e4488d969af7179c6d149e193c22b5451686c70146027c02e80610ca22b9434a87131c2e35ec56e878d10ae27d44f189bd1b862b8444c88b31c2a38745748ac91876387c2e94dc38d8e028c516809f00ba018434a87131c2e389c5648dc3157a22846cc4e27945a017403086950d8e028c04f8e150e2535ee45a88af157a2b841b38dc31af5385e36380a3145a027c02e80610d2a1c4c4f08ad51c2e3874570874715ba206c44e8ae89c3b2b544578e1515ba2b243a48dd09bfb028c050878b1bfa204a70bc6c7014628b404f805d00c21a543898e1d1c2d389661086051c31387636380a3145a027c02e80610d2a1c4c57289e115aa194470e8ae1115e22644598c3b15ba2ba42e9878d10ae27d44f189bd1c3d388e118873c9c43213c56c4e1f80be017450b8a6110461c7438d8ab503e2121426680ff020a16ec00f80dd04760e041928343076e0ffa70ec6c7014628b404f805d00c21a543898ae50ca2206c40f85d30baa2ba455a84c71142212c07f8ac1157a2ae4554860519fa3866671882893c328b402e80611b421a5434b89e11c31384e3ae873c93c31b1c051809f0e262b9404080830ca217544f08ae91036208c5708ab5115e22cc6e6875d1abe2af45548839155a0dbc1c0833f15621cf467687dd0f0a27d4427872d13c62ae40f889411889278636385d50ba6028c04f871315ca194444c889d1142212c5708add157a2ae440f8dc31c2633f455a89f501fe131c4f18aa91582278470dc6051051386636380a3145a027c02e80611b421a543898e179592385640e882115c222645744c738eea31ca709c7450ea631cc5604e119bf62b82639c0a3013a31ca707c9d513a5383645287129c1715fc26b4e01907e1f72114c2290b4135ee6bd8ab09bff22543894a2d8d8e01740308e010dba1bfc6ff8ac9145a182c5708dfb0d2d382610a87610e5d32662d289939326326418a4e07890a16826ffce0100ba018440e8ae10c4237fc34b4c558142027c1c98c549c0b0f0418a48ef91de01f2701c75b0e55) (ReplayFast.packedGroup 6 0x23327f8c23b099e3f4a7f7c095013209427f6c4850e613fae4d78da49b9b2ad45548dcd15913fa65138a1b146618c47ac4fe789261c827f2c619124d3f8e1cf838715dd3f863ba88329d270e7c7494fdf8c62249a7eec0c31da23f6e6a783149fb3031418a4fd7870a2c1a7eac1a308dd3f4e00b8013007d3e46397872b03d23e427e8c79b1f953f3e3d287309f9b010c2704fcb8eb61cb27e4c1fd0e413f1e3e3873a9f8b12142d34fc38f422fb246fc54911bd198e3338663184d3f06303890a9f7f124c4c785a09f7b030c64e8fb09f77198c7cc4fb98ea2310a7dbcda516053ed62bf86010dc13ece07f81409f6317dc67a4faf81862baa7d6c8ef1f5724040794fa988ee12f27d3c0ff18e93e960e081209f47350c6a8871f1b7e0c5a7d0c6111f3f03fc2ea4f9d816e38124b3c1b711d6259a7cdc1f11a11195632a8f998af21b827cbce2718ea35bc2b781ad0dad3e562428f938e5e1cac7c8c2b304313e3e65a85949f1b0bcc2224f8b870a3e2607f8344878f0f1c7c3c1f906253e16128824f03c608aa7c1c2f314f130660c78c189f0321045f64f679efe15fc7b38b569eff2ddc1c38b489efb2f9c2bf8b969ef731e42d04f79890a07c43974f77847e3dd600e81e9186d3dce7b98ba50bc22e4a7b9c5df0bce2e32503c8d9140d3dc62ba88ec9edf1dbc3964f6d85e60d8c2224f6b873e20f27b4c56d09a13d9e1c38b849ecb1d7439d4f6385e634f27b0c4a709053d7e2af859488330ba43fb44178832105c4764f5d90822fa27adc76310693d6641b8387071a2bca7abc6291eab0e3441b4f5381ce0d127a8c14d18493d3e3148f449e9b15fc26f4f4b90822d527a4c09b012e1ba2566cacd002e004c00a89a29e8f12644bfc97f12cd3d161cf88369e87211c5f54f419d8e2ec279fc82117653cf65f28f3b90422eda79cc38d10693cde111824e9e6b198c24a85a09e672e945d1869d17413cc63e98bb89e5f194c2d2495592aa1412796c3c115113ca67948f2b17861abc5da4f2b8d421a9c5d94f2997b62f0434e8bce9e4f16ec23e85d69e4b2f5c32b8bca9e471b3436780169e4315842b584fe9e3f10141e284449e3b2c443a58b849e3715f42bb88ec9e33036c1f683269e2f206c78ac81f16b93c4e1ba804304a13c465ed8657179d3c3e5f2874f164d3c3616d82df03dd3c2e11c87429e131d9439d4f078ad6159c2414f05808200f42eb4f0390462bba780c1c10dcd3bfe5e98657178d3bf62048415168d3bee4118b549df3208c5a24eed9dda2f9a77bc57f0086137a368c6d10ade1b5c0d687330bad1b56017802d06511b4636a808d0da13bd60d6810a9de73bcc77a85ff0c0a2bf277acb930c062bd2779cbd7160a18045cd44a9895213e276fc49f09f117a62f48ede9de31d2c3aa8be0809b02740264eef9dde2c341ac8aea9ddf0dbc1ab8aee9ddb1e345ee4ee59dc23b943c68bd10cae2f12775cb53154a2ca22f4c5e9176a17c457e4ee98b76061c2da4ee7820a0d12772cee110b20f2c59b8657166917a62f4860315f13b8e4d18657142d2a7600c8a9c9dc3364c42b878d16713b7e5eb8bbd0bd62c1276ec3cb0f1a2a9476dcd7d10b13b66035815e9da7010401f874294eb07ac53a4eb395da0e345944aa583fa3112550cb53071a2bfa54ec0d315330ca419382b104352a5625985b495231894546c76910712a261b181fd06252a1620283570889144e28984829503189453ec775107129e60e0836f089929d6152821894e3195c5b34a6d83f61c72534c8991d65007e527801e94cb28ec5384a61946e29b252fca2f14d1295e5138a64947f295c5304a179486297a505ca53141527fe52d89fe93e7292c4f949ed946627b24f5ca2313d5276e50d89da9393291c4e449ab943e26aa4d2ca2b1349268e51f89a28123285c0484981942e26024b2ca1512c900ee015803a92af00844ab4a0f859e3b4a026c02b009901260158048809700ac0254045812a00cc0224091941e024200bc0170121005600a80908027004c048401f9532007a538ca85003d29b6540801e94d329e400f4a6594e2007a530caa1003d297e546801e94172a7400f49ff954a007a4f9ca95003d27b653e801e93d729b400f49db94ca007a4e4ca91003d26ae534801e934b29d400f49a39512007a4c0ca61003d259652f801e810f021c00f4085810a007a020c041003d00fe01f801e807700ec00f49579416007a044c089003d00f601e801e80b7255c02d407d935601f2474c9c911d123964e488e49203276c48048f993b623e24aac9ed130124de4f68936926b27ac49a492193d6248247ec9eb11f902b64f980ac92a327cc4d2490f93e6254247bc9ff134523ce4b2895491e3259448740ad91ee02b203ec8f300f923a6478807c80b723a402d48e391c6016a472c8e500b5367e3a88d9e9c6f1e3471b4c77802e31da636c01718d939ee0208e7a9bff005c6ff4c03904e300a62dc3ef18b539e60208e789cdb0e14736497b913e25ea61ac041186903be01a80ee85ef026417b42f581320bd20e1c0970385071e04b81c6838b025c0e240c7804a031a064c0250191080e01382028403009c10040f3806a03ca113c037044d08ae01b822a897b00e425e44998052126224bc029092d126e014849a8b03026c2c04585813616122c1c09b0b05011601180449daf)))) (q (q (q (ReplayFast.packedGroup 6 0x17528c7c95b19b633b28c6c3d50889404e0fc90129fb30f4c7ec518b836604fa685c34f080a342a8c4c19f021d461e3b58838a30b09bc50f518383c630928c0c3d522ff030c33285f719311a96352901ca2fb20fc52d517b8efa0e8a4c9c0c30bca264c67a5179906e20cc3bb83a2a2ef124c2d349e18bf62782897c8451349289e5139161225d1b7e06186dea1bb18bc86e517591621dec41e4fb983fa3ee28b9c23f0e85424e1ed9092a2b345645215171806200ac2c986130a0145be018802d0cfa16f28b6c60f1cbd43761cf90dca2d70044007800d0c2a18bc3158a3b13b628cc2499104a2d319b442b50dd805a00ac86e51678c5e4372227c329089e0caa8b2c045023d458e06190eaa2c3211c525515f8daa288a8aec69d1af5456e3ed8090a2b30044007800d0ca219947278a60a2af1f1c80251559036296a8a9c81d1415454640e8a3aa29f206c505514d860a09ca8a5c615229322cc6a94ca38c2a328a8a3cc6912c1451639f87cd047d450e07e81dc8dbf07f436f8316a2830194015802f227f09bc13982d1061544f630e913b874220da89cc1fd188544de3a28011001e003445988af145e007c3c68c1f13ea1dac89ad0f913554066016802b203144ce388882b0e193b6e76d8314a26327d442c4a8585e62a12897c82314b544b60a38143033e0772895c0310056019c27e90590a0144a62ef91278382235467a512583fa3932891c9cf19b62182890c495091a309288fc821147544764108a5aa23700b401581cd01f604f2840d081088d446609e91178346077288ac60b0b71444e3d287a300dd44461cc910f81b20c9a886c77b0a01442e1fa83f700dd44263298fb0a20f179468651058bca030c881c9930b4d44062c984fea1ff179467a50fd8b762ec287dc2150e5943e60fe90f694db1604536898687b30f640dd844ca1ef26f438e50f583460762879c521092d43c610a87a50f460c94194818500dd285e56880150026285a611c1f7184543be1ed879510b143b61c083428aaf00e46138556a1d70f2c32d8c98a1d3226c74950e7834a04222abc5570337066c60b50e5846e0e2c13750e381720c52810c8b12041340e2dc85bb0312340a870c7250e4e151286fc015002e00f286ec1d7028d436e3e3873c925b163c49650d98c0a17bc5de50d78c4231f2701c4af1c05435604d809509c22afa869c1d7070a051a868c0af01b9433e1818814a19b1d1c58e501786da2baa6f3c1f11bcd008e4598f4e80030094011800118fe405c50c50cb8f1a1fe2864c8b318f9431e1568308a18b1e343f750c391ce1e5a7d9c1d71f6543064f788f70c7923ce47989fa89b731c426d4fb3870a3eca675c36519d542fe72b85bb0d0242f627290bb88fa12ca85cc6730b713f067e08fcca16f18545dc50b58eba323a7f0c62b1fc142ce35f86bb1fa542c60198037151e07f412650af813602643fb50ad813e028c70e871099ef1ec467b50ab9fde07f456950a98322071a851c17f0e291b1e851809f01461b1c38a50a78d0616e2852c1d70c2e366a851c09f01461c4a17bc251049a0af417b50a186d60d8c5c3509f87823e3260ec613183942763b18838a1370dbc81a4fa98c023ea284cc3cd212e3404334878f10ad425e33583cf10b5416e2bf86011f6a3e64374866b20b5126e24d896b11c542564d8816d1f3234021e6c3cd21271e4442c50918dc2374c42b508f8eba1cb2846c36f0382112a845c5b5211311fc29984b294db29b4613502f881240ba843c75f1a8142164268beca1071dd4256872ea10323644dc4fed83e23fb20dfc1bf02e61b9283fc0b70b7941f6471896b1d7903be05380eea0f718c453e50798f1e1fba83bcd7d1b2541d63bd8838a0e70da4675507185de1e443f8506f8eae137a82acc3b1cae02bc82a506d8c02135a835c65720d3364c833cdd30dc13c6e04d8f1a8f2f27143cb4fdd86ca3f72832c39f1519418e3b48d6e951b18c45464dcb81fe18746e550618c32307282fc8f7135941762048f6d87823db282dc1b711d941662af8598a0af189480a50558c1e395c2da903d01ba11f4327806b109a159428b50538f361caa828c57f2091412e32c904aa09f1024826c3c11da1412e0a5863ea0931d5c7e6504780861372822c1a90169246e0e188e91235410e37485270dc9410611e8742a07f039c08f503d82f202c406e503b921e256a7d4c04309be3ea42704f4d807200cc7a68a7aa0731d7c6b7503783e60c5a687c3c91a1d0a561e68859052a0eba20cc7c1083140d62049030a06714c42ca5031878a40be0e084469d6f2ac40098017002a27aa162c6651d6d09e61628278a05b19c447289a8a05700544d55029802a282a813c9f9136a1b927ccc6691f3140960f2829304f1408e6098858a0431dbc647501f8606206280ec5750dd1406e307862915f1000e01280230006047a80cc0ff0285405e4a28d17023d405625685b4a02707cc6125011894e16d2807ceb10b7140362af880ea01702f42d24f598bba3d62804c0c10245401e0e08aeca00b1d946b750038cc63ec2055c0ab01e51b7e4a28d17194e250c30380c30bee010c2498d63137e1b7c2705001890a1cba7ffcf65099a30da7fec1ed05113f761e08fdc9ff718c47f04ff9971610145ae4ff78c3a3d527fac0ff11993fce7f8823b0bb61b147e948cd8c36) (ReplayFast.packedGroup 6 0x287c06182332272286a200c00f001a00446c78a0b22aa46f45134323a25e0044007800d1b1e282c018802b0b1a13ec2619150812344bc018802d00560044007800d005e100419189eb22a6299489a89ed22e2290c8be80910b1a130c27d517d8022003c0068d8f1416393c51b8a2f14d2289c8e7834513ce345c8be4091944e10ac2148090a26b44bc008800f001a363c5058e4f146e29a40338a47144e00ac017874d1052277c6a19135143e08dc13751538022003c0068d8f22a54616073833088032114200517d944e0044007800d01ce03fc8dc89daa2d7070408e4401805a00bc032806306521002897c02d005e44bc8e3513981f60242897ca690022003c0068d8f14161d1441489df1a86393c51b912f149e44e43b38a1ea2731d14008800f001a44d43b289eca26b019c89c8a46a25f29a4008800f001a363c50587451052279467d89df1aa2019c5238a2f144e44bc4d581fd05e63cb412489a504460d0c2169154a25f1f7c5138065005600bc8e44d8f80ce291c7278a37145e29a4008800f001a1b544f5912f148644d451f88a5106e20d4317862b0e8a276c51980c30926169c4c88cfb0ec6007c6c7911aa26b44bc521800f001a004436a89eb145e019c523916b115e44dc00f9141226a1d2c4d5516b94d228bc7278a37225e290c007800d00221b544f583d500ce291c8b58836a26b019c5238011001e00343c68c2113ea474489a512f801e003400886d513d6019c5238e4f146e1b748978a5b230a286c8ad91d30c6228ec5198493107e28fc3328e71131e27d48be5185a25e296c007800d00221b544f58e4f146e28bc5349181230944be007800d00221b544f58a271c9e28dc51791ad147e47544ed91d9068a100c0068011001e3f7489751d98382030c5348011001e0034073811d12122574827912ea3a7018c016802b225946b6007800d00221b544f58e4f146e28bc534882114ca456c8c089daa2df374c6764e4f9c9e45bc52d916d223d45be008800d001e393c77289db0daa27ac5178ee322de461641f8a3ea2df290c8b68a3b0022003c006915922de45f66c99192a2df07044fc89b523a61b92771c621113220da727c031005a393c7718fe98c1616ea771c011001a003c8a88a0a9c9f0044006800f14163fa44ed8a2f14863b8c8a8800f001a004436a89eb14d2019c5238a27068a0d1c2018e4f147e0f54768895d1a6220a43a78237143d3b8e5218011001a003c7f489db0daa27ac5178a6900ce291c513802b005e20745328ee308060d047278a3f07aa3b444ae8d3110521d143a791849c9f100c5348067148e289c008800f001a45bc72f8e4f134618343288a330e9a20a44db89e90d42236452d904d085a2692771c00d0022003c36a8fe91486276c51781c1239e279c4da8ee3147e45bc72789a30ca21b94350917c9dc7277c66d800f001a00444f58a2f235a3b8c67651cf94d2019c5238a2710521d3c7478a1ea35b0044007800d109a27ca7f4cfe90c2245427f4ca2720324542534c011001e00341a68a6914c23fa450586d513d646b41b38a2ea35b0044007800d14d229847f48a0b069a1b548e74fe9869a0044007800d0daa27ac8ec8ee58c52397a534ca6913ea26f402c91ad14a647847728fe922353b961a6915b1476289c772911d884644728add15b144d4786007800d00220d348d68a530daa47644f54a69869a0044007800d235a294c36a89eb14d247664ed8369223529a65348a5b235a294c1a691d5944e0044007800d104229948adc61d20313b96007800d00220d3436a89eb144e018c016802b145e0d8c50f91d91dc929a6007800d00220d348d68a530daa27ac5348a2f06c6446e8e88a1e9dcb0194015802f04d209bc3be91c294d30d348d68a530daa289c0338011001e0034211889b068629a486e911b047a456c8ef80911096223c3b186cb145620fc00f8ee5147d29a6513834d08460d0c1a2889b001e003400886d513d6018c4ed8369143e475412e8471033e042c53481daa3bf226c41a51dd8926476e33285a0a3b30d0409e8143034218bc0ee51d7914e20d28eac34d106a46de44b91b69fd30d34513834501ce003c00680110daa27ac0338a47065e0d8c1b481fd14be286c86e911b01fe290c51d882114b6226c8e985c90976456c39d8fe90e8a310a8e9c011001e003434e884913454746513802b005e43963b590e4a35b0d345138065005600bc8e891ad143e08dc134826f05a61d9c8e5830aa3a3289c1a68011001e0034747834513560dd450d881d01fe29928e7c9eb06d6473650f91cb944e206c52d84231d1d472611b8e8f238609a28e3c329144547163a183410bb5470e169830aa3830e1407f8d6ca37f03fc30b8d46a37b10bc2188090a3730704061811c825704ac085861503b5019e0338a530eba46e28ddc2f307aa3a528dcc031005e1cba8dbc89b228146d617991b3888a21648d8ccdb12b5019e03391af907e4552033c031005e1cc4397875b00ca019c3dc881b108e296a8d6c34d06d6457a8d5c1d10e1946564ed85fd2329152e2a58584a353121c61251a78cb6216a8d2c8a31ab1468e32d85a4a3430bcc2bf87f69f0f0f447c3519f852e11128cec6651b25445e09f91170ba9466e30885baa3331d9c39e5197984e23fa8cace5f14c1456e3ec915aa327212c4d251918c2e)) (q (ReplayFast.packedGroup 6 0x11606181c1146e048c80188dd0089290e2a084b2945f05ec0af4a278f7a1d0a511c2a50511282e1f784571415287e0bf846e9437086c1924a0b82fe0c9a0cdc54d033528263e9874293d70c9c19583970435218635386e089f30f544304401892a123461141f583f607d461240678706106c747403183ee0c5a017c77b141900ae31589268043030c65040118c5645d2007c77d107900365138011001e003401085dd0056288c017838106fe4654505402f8056457a016c8b321ad00ae01085dd144e00c4016802b0022003c006802f00ce282c2fc85fd0bea178c4f68a1b1486299407f813f098e176437c84f880cf00bc010840100ce290a200ca270022003c00685f70bbe286c532838d22b5019e01085dd0802019c5238011001e003441c8837114a44dc51f4401805e00845138011001e00341c689db0bf617944f68a1f14c90c8e3be8c4a805f0034007801114c245840178a5a825741dc622402f8022003c006881b1042294c8b68a6480430034008800f144e00bc0108a1b071a282c8aa800d0022003c0338a47144e00bc0108a1b06fe27ac1c489ab03fa0e14517838d141629a43a7882913be35446849192804304ac0178a270042288c008800f001a0e048a74065930e010c7e6854b09b9018e3ca83d710b100862008a4b001a0044007802114c20444191843d062200bc032806313ea307a031c02f062210f40328067148e29a4008800f001a34c45048a0b105220743a6806314c928260338a470022003c00691d1135643e450486251cbd28ee3a590f893471d1c414406580ce291c5138011001e00343c5878d149e27cc3e3806512e71d9c69040658f8e289c0328011075245b43b18fc70e7a08f418388131cf6139c72f44018022003c006802f144e297c1c384008043019c523802f14d2289c008800f001a008452f83870706282c4d5874f07a320a44ef8d5119b100860618067148e0c44088802f14d200c40158011001e003421e802107a228dc4a18d511c1e33ec4ad89df12e626ac1d482ed14f2328452189ed0c561da428085730b2628ec00f40218186019c5238a69004207f464e80c31346169a650c49319423ee24d1c067148e008421e802f0622044412083a90022003c006849313da33d4656862b1486456432989a2995b030c0338a4714d200840fe843d005e0c44088824107520044006800f092627b43b48cad139e24ac018802b0a0215cc51d8a4f0b26290c8c091a5147d28ee0338a4703fa29a4179874b0fee092402bc7bd00ad287e3b480310056131c30c84fc942b2294506c62b106500865348a1f12e6277c4f38d17004125ce008800f001a289c017838b141608dc5348067148e20a440e87450e8e1d34532881b149e27b4263897314b5008650f80c300ce291c50a8031005600440078021001a354418b8fd903ee31bc24a8493091a309c4f68a0d11ba1db45328045098e048c27e81c10c26290a506ca15141a00846808c27118623740749164946f0f440ff831a9467041c515c6c90ba91b564f28e0f1d190246083834a80c728cc4f6402f812229a40338a47144e0044007800d005e28dc0318a5b084628ec4d58d8d1416473c4ef8d5110961b545158aa513d53636008800f001a26ac0338a470daa27ac8ef877b003e3b748c94a3b8122018c52d802f1476294c3c091b719e128ee8e5809080c70044007800d00c647448a74063946e019c523802f012229a451380650022003c00689ab1b1a007c40d8a530daa1da44f58edd134a106c6b68343047a0c2403188b3147644aa6c6c02f01220044007800d229e45d451dc619223d28de0488011001e003451f883f14b628dc8eb914e946f00bc8d7876914a528ce3068e5e805f0044007800d005e1006505881b0257458452d402f805e28cc0488a270022003c006812b080229848b68ee51cbe28ec41591d1146e363488e83449b1b289c032800d02160d04045819f08e21d8c1844a37944e00341a183470842042a200ca4300ce291c007800d00221b544f5849323a226ac20089c1194e168432986651347268c4218a3e8803019c7dc8a468257019c523800f001a004436a89eb1466289c86e88b313b6435c51b849301863284008800d001e1b544f58a271166435c51b8067148e3ee488d402f946602440178a5318c2003400780110122475c51f8a270daa27ac0338a4723a226ac534801f1dba26946b6841b00ca0d0c11e830900c622cc0fe91591c6d018e031800d107a11c40cf812a805f02448e6802d005e471c519840114d2019c523874d1052279467d89df1a8607f46c6871d00ce291c0fe878b14960034008800f00ce291c519849314c21d345198a2700221f1c7e3873d0446092412682e5008639ec50d8611203136360338d8d148d10060338a470022003c006801f1b1e1e342004e4f89121c7a200c00d0022003c2004d8f8022003c0068067148e1d34534882913be350c36a8dbd13d50246016802f012228cc89a91c6812328bc008800f001a363c505912f0122007c8a089ab14d2019c52387471052279470791510022003c006801f05e6019c5238747006200ac26384fb0ae61fe43c6840193e60c8e4208a3e812302445158a2f001e003400886d513d60f046c78a0b00ce291c7278a3714d2289c89a89ed064610048e783450686277c6a88f2d062a) (ReplayFast.packedGroup 6 0x2b246d78ae08d6f1f244864243848636ca1f2c84510c6316a121cdb715820f945628e1d14362af438b805d00c2479c54a85b923a6229c458824315ca2b7436d87491042020c040807f1d6e018438b8e1d152a027c04e805d1592395c80c80b701ba12140888d9b1b9a1adc55681fd1f920d4446542439b6e2b0450d8abd11622b743a482cb15a215fc4538ae50db6018438b8e1d07ca2b148f3839313e220e4554876b0c022ab402188211592395c80c80b7090a12cc7e684cd12ea25f44bb85d71a8623c44e880e70e4234f4121811ea3cf0f94562860f1bf1474e7a78d5301b92a5600d8a9498ab006c06e43e585962b441f28ae50db6199442b89f5131e31545608db79b5e37e262ac2cb1cba2b421f2cdb714362af44538cf3155a020c040807f18aa3adc43880a1013e2b743a591d308e211cc8eb83bf07ca1da421d8ac1065e20846cf83691b99474e1658ad1069a0e1c1cf8ab515521b7c5608daf1b2946063328856a15b1d44021836f03820bcc2bf86e9136226cc6c389771c1e09447e687191a794076314909c9f4f14bc29486ea9c430b2c56885f50c0617fc5628aa91f4e2b0270ac1050169377e355901c943734dc50d8df91bbe2b846af8daf155a1d445604ddf8e8a1d3c3a68aad181e2b0250dc43d10e2020403f881b10422b8450d8e210871286e1658ad11a6e0cbc6e68ac91b5e2b043008d5f155a010c1b781c10e2e017c70a80e7024224244ae8e211572377c827902f067e08ec55883bf1435385602182cb15a2020403f808319fe0d2c75b822303fa1b7c1268ac51256183c7d14dfd86ca46026efc2cb15a210f4438808100fe2ae421c904f21da2ac236dc78d15ba1d8c6fe46c783d2086a35bce1d00c240643078e57096611f42eb8ddf230d0b2e35b8ac5013e479c05182cb1582187c38686c71c2a2b8444c808300fe36bc51686da85970b2c5708e15903a206c8568ae8926f02dc18a80d9156119de47082f485971b1c44c8ae91a6e38547108ab923d61b1c44c8ae90812027c8f380a30d6e2b14310870d0d3622bc56e867715ca0f141978d5f1b9a2ab48e980430eae0bcc222895d12b625646c3890f191a093c128887b05963e141d78923126e409270ace150d8d47be3118dc8a3a7474c1ac8ab4a3db3ac472b50ad8d6e2b14564860b215947ae3638abd114222cc70b51e98032057a363c6b7158a1b1c310860b1b21479e35b8ac50ce61a428f0c7551559045e08b8ad49c8319b424785a08d6f39045748db31c822ba435b81110c5e1b1c4118e151b99475604f809d00ba051c0a280af01c545561c688389c831adc7208e1522a9363e1758d8e8fe31e4417887f0a2ab2b2430b90ad8146027c5648e1d0d7a1c32720c6b70d8e42b43178d669bd3390456a4db5814602843e48db48d6f4554554867715ca028c04f91d50d8e4784574881d104a2b8455a8e1d0c5637943888ac1157a1adc8f3898f13ea33f46f451e78bca168467a849315622b548f2c38123c71d7441a51e1904245528ecc0e719fd475670a9154a3a70dbc6af8aaca3a3030c18d51cf87063a3a6f1c0a1013a1d143aa8de2a39b083c19551c78eae46de021836f01d54556554867715ca028c04f808100fe020c5648e1d235e2b8430a91550e1a226445986b315d22af4566865b236e2b548e385fb1ba1471e8e38ab10eba20e48e5c3811a6d47265018a01131e336c89c85a08b8712142e151c78cb6030c8decced237335e48d151b78cee2b948aa88af15ba36bc56085fb1c7d46be40d8de115d134ae0f8824c912b0f1442c455b87ae11122a6c54d0ab61fba33bc677114a225470b4c0d8ec2303233bc0a3013e19dc38886c700fe020c6fd8ae10c2a20fc69546778cee1a428d6c0ff0279465619480af1495464e0db86e485370a6c222517d8cfa1a428b8c0a3013a12b427d413b827603928b6c3d506291ade040807f0106199432d8ad10d6e2b328adc78d22b61c6a8b2c65b10ad458606985bca2bf46c4223515b985645664fb8856a2ab185436350ad95921af4856515389763f1a8a8c0a1013a08dc1c48270a29f0f5476d5141890a1caa89cc4850b86215a89bcadd022f045c56c513581b216e2897c23104d933be20d837b00d244ac0bc817f077a11a442782cf19de0c92895c37b064d447e1e28b44a23b0c144084ce78ea207f46738f2ca2371df4889c38b1069442e46c8444a1e3061c63d801b01bd272e1948325030a272a86fc32507cf0f9c1f4806ea1bb0ca4192872d0e5e06142a089cb856a01ba08ac1151395435e3b58c92a1670e5c1cc8048a0ef0b8421d808d0fb9406630785b4a007150c0c4806e9fe71d9c7f8c2350e7934be3c98d2e9fa7226c6794a57956a0054009801714ad3c167138c75035a0422772c593116a1c52769c029004e1c82737ca19154e239a72fc73d0e76130411d80409c6f31e42d249db9552005400b801313b5363e17888ec801b00348854d8d801a42ca681c00d21bd33de0068cf6995b00348894c57801a43c261cc00d1a05308e0068ff094d300347e94a5b801a3fca043c00d010d02160068084807b003401e4089801a022201fc00d007d294e0068f04808300340204a4f801a3b4a344c00d0d111b8e00686e28d0f0034343479f801a1e7a525c00d1cdd291e0068c5687e300341f848dd801a30e2037c00d00dd))) (q (q (ReplayFast.packedGroup 6 0x25dc70789b51abe2b743ab857f1a7a369437587ef05de0b0434d854d0326305c5098043155218740a34a1385962b442f980931426137c27084bb091e309c2e981bd1b75357e3b78c628d2302dc1648ac505962b441218ad51a662b843e28d1d07263b5c56085f3010201fc0418e2113ea263c8d186909a6734743e282c9158a0b2c56886650bea38844fa898f1a6232ec616834d04862b5404f809d06520854556837506be2aa48d68ab499770b2c56885f50142027c414881f10362ad4574837b1bc6108c65d8adc9a3b1f141648ac505962b44332824315aa028c04e8d331c4227d44c78d311abe2b842fa8829103a1d1456485a1090a382455687591a3a2b026afce2113ea24244c78d3305962b443e282c9158a199442a805f00ba366c55a83811aee357c5644d77956a0e0462f8aad157a090c56a82cb15a2017c02e85c11dae373456085f70382010c09181211aee039c1ff83b719fd366e3e28abd1a6638844fd88d918be2ab44128ac91b620b2c568824315aa212c55c84051a2240c456e8aa90ede18747244d3385962b443e282c9158a199442a8857157a090c56a8d9b15c20dc455682151a65366e4fa898f069a2af41658ad100be017462f8aad06de0d5c6e68d5f8bbe169405b832707fe20846cd47c59abe1f126f6c24315aa028404e8dec9abf020c040807f1d6e090c56a80a1013a357c570836b06aa0d9c5568ab5157a37b63b08cbc9abf020c040807f1d6e0b2456282cb15a219946af8aa9226e3ec26afc083010201fc75b9171157a0d8c1a78aad1abe2ad23e2c083010201fc75b82c9158a0b2c568866510aa090c56a805f00c237b457091371f622aa471089f5128245c455e83d5062607c490091d5071a2ad4411882515d22b243ae87c51b5e3ffc3e987b90e5948061218ad50bba1684242875d0e5d45c61cf91d51a921874564513785922b141658ad10cca44be4c789f510ad38861648ac5059646045684ded8106020403f8eb705922b141658ad10cca090c56a85f51bda2ae46f289f5131e250469885a1188a20a42428e1f83e21d143974ded85922b141658ad10bea020c040807f1d6e19941218ad510ae27d44c78d31103e20744148ab510362b243a28fb10b422ba45548485085a454407f8e811f25376e80085a09ac30f2c76d4d3781860d4c18a4d11878a2a12558c7771561317e1218ad50eee028404e8d1093e30e5419442c98592090c56a89f11a6e317c00d84a71c1235845708d8100ba387c2da85bd0c2203726b0ce1d2032376a62fcd3713e20b241218ad50ec2020c62f84d11ac21cea6eec3d51bb9317e16489f11a6e317c11b8ab51bda26041218ad50ec238746f58c0310fe335a62fcded13022b041218ad50ec221541658ad10142027402f808300c209c439e873f069a1f4c3e484bb09a22b743dc857f0e5638742428e2115c217fc3a98c5f10513886601888319ad37b61218ad50ec2028404e8209225d34de57482c910362b846af8d369a2308546884de5879621626edc24315aa020c70e8ddb0b7a129c4c084d11865376e1218ad500ba376c31485b11c1203726edc24315aa1d8402e8ccf19260e8406e4c039cae02bc61d4ab18c5228b61d0883893e30b241218ad50ec231cc8b884c71b210b261218ad5155a0b244f88ae10eaa44da4f8caad0592090c56a8c7315821d5c89b4937853a0a641244691945a2b32164c2c9126e2b845568a2d05962b44040807f01062b34348865710ae27d469889f110520dd41b58371103620745548ab1157a480457449f184862b541658e21180524de6f682c9955a090c56a88550102017c03089f10c1e2b243ae8ddb09761cfc39d82c9047e07a439687850f721f146cb42c984862b546398ac1126e2aa46cb87c51bca2b7455e836f0591376e1218ad51bb644da8e5c0b71a2e048a6edcaad13e2090c56a875d0c1e2b241658ad118e62b0449b8aa90c02010c04080830afe137c4bb89d11c8a1fbc55e87bd1eca1cf4268801d047e37946cb49f184862b54667824315aa1d744f842c985962b442bf86010086024c50982c893e30d341658ad104862b546398ac1155a24dc55486010086024c50989f115ba15fc6ed8abd059307041798e4513a2275c4ec8d8712ee26d446c824f04a23f3426f86eb0dd2113422583d905920a7429585569bb7376c44d88329bb70e1c6ed49f184862b5472489f1157a22c463549f195d227c48e58ab093e32aa41658ad103820d341218ad518e62b043008aad0086387460f89f51212048c05b85b8926f38741218ad5010201fc04189f10c523adc9048add0ede483455e8c1f07aa0d8c4fa8941126e16e2906c8b11ed54826041808100fe27c475b862904862b546398ac105962b442bf9209157a0e7c667520b91363d3a904ce45139e336c60f5207878a2254902d1b11509394e1a88e52a40707ac10d5201959203fc1d651ff85962b443288665158a47f606c85bca3f70b2c56885dd0bea387489a8ac4a3f308dc8fbc0ff068d47d61ea90f9226147ce1178342a3e3006407142f5888e113415f82f4a3d71e0428051e7803207a45254db7892619948ad4db590922b326d9c8e511f603223e2c8971b69045608a87c484872b64121884715d1366e4258ae898b720fc5724a958846322a50dc0b7121b0efc19348cb8c06268a36dc825103e) (ReplayFast.packedGroup 6 0x1574298859895b303f42ea4ad58bee449a568c0c306ca45aa564cf2d1a9e427a562c3c116e52b0602e8015002e004c51f4abd89fa13fc29c84b6957306ac6184ab5808e09ca556c2df01012aa608385d494db2d1c6fe8aee810301740404a5d858a215a36fc3690dbd26de3ae8a5c8d27180c4db468f8d1e01ac3494a69813629b252fc7491b6d1b7e3a886de83eb009c0fa4401804e100248dc0971235297681c8ffe936f0dcc4db46a58bce1a92511c3631f0d284e3d48e0293bb17cc7dd49818eb23c4a4a7c7cd1fe5066e04d819a9127182c853419588f243ca055c19501551dc616b8ffc8db707ac51142cb8166439a164ce3f16910b0602e80150026005c52f4243929e028e02e8013002e005452740a1846e2c8a04fc38d07122c5c40e8b22810701746b44081802a29a203fc229105101865fc805f90422efa02ec24315aa0174560875f013e020c040807f00c23adc36d805f06ce0d9457089811551017e02e8ac101422b8402f8daf1591017e6cb805f18b502863b8805f15ca028c05082c115ba0b2440c88931b310b061658ad10bea020c040807f00c23adc16086db00ba2b044ee83131aa2277c40e882915921d546078aac93bb027c041808100fe018475b83c11572017c4228ae48583090c1608ad487cb41fc18b42c183e236c2049c8f11329017e36d80930f160f9456282c115522604570805f22a22ab24c0c05d1582090c56a88bf871a41ea160c09f0106020403f80611d6e0b2c6fe8ad0813f0b045708abd013e0e1c36d409f957a0b04570824315aa017404f8ac0915719947de4771958a284c1f242c1957a0b04556881f1bda2ad2160c2c11bf62b9402fc0930f160184120824315aa017c396821903d220744558ac887cb017456082431a822b5204ec4ad0b79018603083e515c20274556877106e22af23b8c3e515c2027455687711b010276030834d00ba2b041218ad50142027410a877904e51dc61f28ae100c20174560835f06ea2ad4554861b1b390f961218ad500ba2b04030834d1dae2b2462f8aad151a2aa41b78d49157901861218ad500ba2b043b88abd00c20e4c04fced71a922b22030c24315aa0174560875f15c236043b88abd04862b5402e8ac100c21cac56c824315aa1dc455e80610e5a083c02e8ac10e5612844c0809f07ca37d2455c05d18ba2b021f2c771157a22fc02e8ac104862b541bd81051dce0eb42018ae9098e40e42ed87bd10521a6c4ee887a813f1dc455e806114ba22ac4ef8cba80c3017c03082c9013e1ee441f83e494bb090c56a805d1582020487d872d041e08fc62e48ab99b6325452e8485117e0b2c56880a30142378c1bd8add059220644558ae50cca216c50d85aa8db72ad402e86db158129761218ad50e561cbc164821523c22b723b8c771156a29746f54c738cca39c256cc4ad158929763b88ab51b2a01746e848bf80ba2b041218ad505962b4445f8ae118e62b142ef85f715922aa41cc8ed68ee30174560824315aa1dc42ee88bf15c20e0453e48bf85962b4430191fb15511dc61218ad500ba2b041658ad114ba2b846c884ad117e2b94049878b0e561d143bc877110522ab456e89df13d20bcc66d88d915b2213c55c83c519fa29e48ff8aa8917f090c56a805d158212b41658ad115c210f48be8a130e561d143bc877123fa20a45568add155227a417981c111b211341df886f107e22fa6c8cda315ca024c3c58ac505962b443328a5d15c2090c56a805d158236446da872b21f612145568dbb13be20a440d875515d22b743e490389b770b2c5688665131936d63a2882913be336c56c8cfd109e2ae26c8ca5d1b21368e7088a5d84862b5402e8ac105962b44639877507022b1441a8ed720f62b2455481c114ba26c44c78db51b462b926dac24315aa0b2c56880930cca1e2c8a08e709a6700641078a4a94bb0b2c568808100fe020c52e86e50cca194c5728843159929761658ad10d4e29745744d1d9212361c09091850499300e1ea8117869e0c4a02ec05d0486045a02ed1af15c2090c56a8d1d1a66129c6f08a1300ba134c165808100fe020c70e875d0e5a36d445e884110861f7436b8f650e7a13440f48c03130136d61218ad51a661d746f08ae919ae37e26bbc867117934ce6f08ae905962b4456e857f1a3a2b142f9848505962b44040807f01062b644268acd0d42194c7bd86e080bb284c56c8d1d00c2134c6da84b104862b546bb875d0e5a36ec1218ad50eba387402e8981041e34cc3078e5710720e7c06e4dbb8596378468e806109a636d42588ae91aee387403f8083109a1b5c6018df89b6b284c1658ad104862b5468e84a7158a17cc6f08ae91aee1214040807f010636d445888a715ba2b942bf866515b221345668f7b1b3536d600e824315aa35dc02f875d106a1cb41c98cf3043136c6509872c9b371a8432b86e09aef378470b4d6780860dbc1284d33810600740f484d10e7d3476160824315aa284c3954a5d85962b44040807f01061a746da4a1395b2027e1218ad50f161e8404f47c5885a0d0a348c0ff06fe0d1a2a6c01901b90b261218de88583090c56a91af0eba2b8204fcae50127024c5648d6701262b2468e87c507263522049cd1d0f8a0b2c56882c9158a19941218ad514ba027c04e80931a662b8462f8393155a3b5c56085f30d2238844fa89f713f2)) (q (ReplayFast.packedGroup 6 0x6244d5c5970e1920364238849107e1d144138783101a22741718ef304f607ac414925d13be279c05b8cdb1a2e0cac1df83ff031216e45cb89ab1602010c090926317b207045c45263858a216a4d5cb1513562c9262cd24d24920414073807f04460cfc1a0823d046e08ec6818c23007a1b3439d883f1096211c44785d30bba316454c80b724ba389c930ca4b24bf037c034821aa4bb1d1458f8b011a722e5a92dccdb1d5134e61ba8043105234e408f501591e227ea62cc6cd0ba6177439d8745104e40e43ad8b9724b6182c4508c5916222bac58a8b0f164a2c841b989a319c6405262cc60b149607c42ee8c59032e2c0a92dc8c10c6e3c647b084a70a0e44640374c598bba182c4508a4b03e2065c579837105e620a462c8248832f0dd402181971051496639e823d0485243666d890d10b5495e1558308a4ab1d143a68759176e2c5c1be9140a4a7157c2685251860e39ea927c6231e2616e228ec20f065101fe03f851d01fe4922926c7d90fb62b92925cc951e5d01fe28e837f068e08f41a2843100fe08ec01f808309963c8c924c81d2461446610b89cb0e613c8e79185da9a5b34b4414407f8a3a01fc1bf80f7068e0d142188083046e032c05a9119249213140265249819603dc05a837f068e0d1421880830fb208dc00c9119009a1cec3af8a98a23304f40bb884902c5147603f837f103620745e08b751f121a4407f823d046e08ec149803f01963fd405a804d034e04f452d84390587074c0b14293903608dc593823d103a2f0407f8aa315ce11d4266893f1fea175c2ed8bb1173e177430b869b035e1d645ed808314b615bc7838bcf0e76121432985a11316264464a88f7185626bc31f904b1b8e05345f9875b17ca12e438f851d03e901fe1bf881b103a212c5e08f890d2203fc11e8237047610ac0418a5b18460a4c5938bcf127e2ec416189ff1fea175c2ed8b9f0bba185c783875917b61214329807e85871a441bf8f89085608f4611841b046e03fc0658ff50bae176c05a804d0c2e055c88c4293869a2f045938f8906e2106c5c5422783c60b0c149822682830e6c0eb8140a48f0b441845245870a35b2320c65b0c810fae1f683eb00dd0f5e72b9019030a15040374227844e0f5c1005243888a49066a78312a47f22c472d523d871a0e2c024523b8c1e174a91cc7810c4a48de1c58838a1eb1c5487a870aa46b18943bd8e48a46708dc54a5231908e2ee2917c2a7051948b6217922b847a0d0a914c76923ad489e104872ea44b336c641522385e64232910c2070649487e39e8f690e7d48763c58d3ea43718844598836a4330a1400a521784ea07ba405c1f1040e342459943e390161c3a1f0c3e307c201ba90ac75f0485467e24285be85370a8414d5003853a467a02ec05d200542ce02e90b2939701744e550df80ba437a86ec05d21b9003602e800c9b1b01746c64d0380ba340a67bc05d19ed32b602e8cac98af017462b4c3980ba30e2611c05d1845296e02e8a5a802b017400a401380ba004a00bc05d002d3c8e02e8f228d13017434446e380ba1b8a73cc05d1cf11a1e02e86868f3f01743cf4c7780ba31da523c05d148d30d602e8c3491bb017446e404980ba0122025c05d009530c602e8c3080df0174037521386260c5c38f81710a5a238a908c7650f96483e2628740a41320845fc520180ba02040098017002a01043a051ff8f921adc39d84c501050b1e17582c70fe947f6377868ea3f7017433f867b00dd47860c0910ea3ab20fc8e2c843179d08ae40f822aa35f0ac410f51ad80ba09a462e804aa30b0e247c4517d85660caa814c05d002e40a28b8c56b0ade35328b5ca23184d454602e86890f71450602e821521f61cbc2a089ca8a771c3c389853b0b2d44de4578e5a87cf01741f35127856243ce0c483fea1cf0ad4159832ca14f40d4819d1b1112940ae02e876909f613dc3188048a02b0f148d38b19109a2c7a4d1c9a310522c743a9903916253ffe1e283730bfa26ae02e881b164e1f2440e8b17103e2c34424900516322c4c32d91a713ea263c69885a50b4220a405b848509261d1458e873d0e761cac11d823d099a308c37189ab020e054c05a4ffd80ba005c8154ab980ba0d1c39f8ab90e7937866f090309fe717547ddc0af0211259e75e89670dd135c63a287590eaa2e746b88bf09f0f0b7c11f4f1380ba1a04342806e9dd700646298381015e2a62738c05d002a004c00b89a49c43017425690150e561cbc7748543056601ba007c39d1162003a70ec5650902145262ec76d18b9385e082834a9c2308247864e0b8116023c2688e038036042a62fc1a518bd37ee38788090e1937e60bf81d89beb1ab460b4ded8eb61cf21b0c36116510f5e490891c85e30f5c17884449bd70b941384de9899e47123bfc77f10310fc602e8811101e0c0c2c8868707e221ba6f1c103010937868d88cfc9ba315748194dcd8bc238fa6ddc5970e1536de15183069b6b08cc6454c978086325a6d8c74922b536be118826e9b4718542e94d9d847a1cf26ccc23d070e0d0a6cbc5df0d3a1b826cacb6b03fa2c3a6c8ceeb161936061a78363161935a603486989a932dbc3c68b6a9977030c6b04c5f8166057a62dcb2d16522bb45958c0f86b210148184ae98e92124c2f98e0a95cb01740098d0295c307f408b42c5858a2e9432d8bc295bb) (ReplayFast.packedGroup 6 0x16140798d39024202dc05a8149034e0eec9398b7505720ec41e184411a0224847c2458583764022079c04301e611141278d67053a460a079c2f305da340402d88fd131203cc03c8584a50f010c5518ae714b2182c0698bdb0b7a070484685750ca2048409186e5088e0bb4173819902e223b2942c0eb1036091440e8bc10bb606ac1a084a8a50704142ed52818842020c1bd841f24ff2b941a3527d802a49ca924d2490bb549de11d89fea4930d0492a87428dab2fe428d8f0f17ca2c9c1a1874306f61ef492a925f17162fcc77686d5105112a6933874281d7206c03f82451612146c5938375103a2f04254924924ee133c26684c70e722e7c1a58e1706861d640218e1b24aa2b944ff837b13ca2fcc7868b8b19f607c407552778bb6499e5f6925f8fae1f5457252558f961f3457252499036091403f8b09103a2f0428d8b2724920d2c1a187430e7a039c1bd84bb0b9e131c5cf80430c0a2e2c3a28375104e20a469c89e513ce02dc3038d1709be13740908573090a06cc0e085bb17b62ec438687130926219445c875b17c9492658484a90a362c9c111926f067e08f411d810518461cec2e987450bba492454c8329207207c40cb8b9ea49317740738b27161202dc69c8b9f0c1a485492f91948953146c593810719920d2c2ea85db044612ec26387370e7212a45cf510b902e203c15783068953010c3ac85dd17160dd441381971c3607c44f28cfb0c0e093c26f84dd05ca0bcc2b9848517e6205c397881317ca218c24988bb0c162ec2122c4a92492041c1d682451c33211c5c14245895210c49248107068a0df41a6834b075a01fc122883f020e1b3c2ea85dd0bb6211c424884b221610c411188271f5a131c44788c11982338e6718af115d62bec5818af7078a1d5470c91a699c749545908b6f17922e645d583c50eb2386c67191a6a4ab2c7c7ffc75505e620a47ff8b96a21710c43678223020e209c5f88b07164a1d541798fad111e23042ea85dd0c2620a45ce8fff93ca010c67d824e9f5b1b3c08387390bb50916254843124921b3c41f8107068a0df41a6834b00fe09145758b251d021f244258849111e2c3c58c889d0baa3ffc1e28b1b200a176c2ee8b150382195c6418b13099a1cdc4fa89f913f6293c69889b511b2034c41486eb089a02d43a6857305ca054c58e8fab8dc6204a122c4a90862492408386cf1f5609142ee85d49f5722743e4888e848b212c1228cab908e2f4a122c4a908624924367883f020e0d141a6834b044601fc413824515e22dcc74087c910922d9c2ea90050bb62d8431b84cd0eb2386c0cb808513be07c40698cdb06560efc6414245895210c4924883f020e0d141a6807f109209145838afb0f920f1464189f51a624014414875915e9091625484312492041c1a2834d107e21240e089a9048a00d40198a9f02420f1480a8c829353211c5e34245838212a421892490d9e20fc0838345069a0d2c111818d103e20744d4869f048a2b8c6b88e810f9220a44f289e719f6345c80285db173a13340218085049e048405282e71f5909160e0881f103a0f14912865719063a043e4840713ea27e44fd89091a6226d446c88290dd629e480285db0eb2026c12284cd13da23bc09080a51f5526a60e092490952499c21886cf107e041c1a2834d1ae23a043e486931052194432989e5175e181c80285db173a12ec266804309ba02142429160901b1f2444f888e8d97212c5b2467185e6162e88589fa8a370df474744a980fe207440683ad0d96100c216842f195649dc57c8a39158e2a0c5bd8b6514ca349c1b9854700922c5c41f8bbf078a49e493e844512b6336c4878cfd112a0a541d8852f02d623944d484a9098a2e3c92a8e1a89531f6425487450e7512a636087d90dba20a470d85dd0bfa2e3c5d086710b163b7c25486390ae2211c28d527d8fb20dcc17282f3177622742c788170e8a1d9493dce1b171d49e61e289df13d2336c48788d919fa225414a83af088a111c0b7852f057606d4476527799561b2c217880d0d7a3c8c93985daa4eb0bcc74a5273899a133c00980409e4708ec00a87d91d9534b60c081d899571b2c2168403101a0eb403f881d19562be45bd8bb506e634b2532c017002600545324d2d96ca20fc5df8849244a2eca655c80d075a1b2c217840300fe49b41a38cab069a49cc9388c310fb21f247918a1700260b047fe801513b634b400f5273911a1b2a938c5db099e028a936c0830d9a49ba365c80d06962074365823d01021b04423926f17711b2e406834b075a01fc40e926d0d3608f404087d90d9a1b2c2b58af916f62ed45d9883f0e762efc3a286570d2549b6406834506fa0d341a583ad00fe2074413823d01021f64425888f107e2124460926f16ca2ecc58b926d177e17a44148d31176a27d464183c516f549be11e8c230bb549b63a287590b8e090c5c7526b814e03ca934c2d108d611c41f681daa4cf0f1492ecc830cae409a696c6030eaa34b49115225878a40c4912895a8a9713742a584e098b319442dc430b84e209bc155830a901b492408280e700fe209c9268c590e7a1d0c2e784cd099e131c2e8803d15ca212c916842f069a0df41bd888f107e2034107875b03de230413d925d0656499693281871e26037a932c9ab01be498e03784af0b6926ae035817f135549761ff806b0302))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ec45f9807d168620745e080b70c862f6c2fa80ad020a1b54593836b0eaa20a44ef8c9502cb1694070c6650ca647145fc40ad816e206c5d8881d178201f407080e301fe3fd41c28165173e1d4c2bf80ad0bb60de6266837913fd02b640d881d178203fc9228b75022217d421e8aa315ce01f45a18a590d36259c593836b1052277c4f38c951aa226d42d285a7206e0f1c4ee86e90cc6121c68089191186070c0c8818f0159259e1c291f891bf13343a1464390362fcc40e8bc100fa237c4568bf90c8603842dbc0ff0b6d190e05b8bb11686041432186d516122c9c1b685fd0eaa20a44ef8c951aa2468c83983cb1cd1237e46f8019020a190c36a80e500d205fc0c28929061211bc210801324e61aec9414929847a107c70b48df81c2038c07f8ff50c2e075c03581870baa232638a86bb0b2d1b561c18cde8c8704142dbcff5070a429466f804c8b3f1d6c61b4293846e0e0c3b38292876b0d1c08289fe857b42a408f4297a07e0d2a149cab9239d0916083926681e7389c30685611dbd02ae24284a717ca07f4464824c814f0a4c93b407f83e230dc5f2407d9036207403f824516122f0403e869b0156029c25d84cf0b96174426684c714a6349c5cf8b270eb2010c1ba8297080606bc9409273171610a415e8bdb0d66206c5e7837500861d6430280a515462b9c52c881f103a386c4ef89e513ce27a44a88cfb0c0e345c46c84dd09be248429283b5016a02dc0698d3902462ec40dd848701e50ed6292814902c6190c0b2847911bd0af630281c10d26386c32889e513ce181c68b84dd0246121405b859f0b6e2ec214bc5d11a4e2c9c1ba84c7173e010c3ac8605099a172c529834b199208f46c68b8b18462f6c0e081a91c3602d48e589e6814f206c122881d178202ac03e869b00fe2c2418883b50a362c9c14b89ff020a385c2eb8cc9044608f46c685dd17162f6c0e080a718ea2ec415e801303521b2405a8bcf016e194c46a85a4857b1a6c362856f179e40e43298f0f0d250a5e122881b01560ed428d8b2700fa01fc14b80e7035a0af45cf86d515ca159c2b78f070e861cec19f88cb15321d645848605016e34e2465cf610e4e465215ec07d052e06b440d8245103a2f0415e86bb002e1b5611e84a88883140c24142bd80fa207440d824517820a5c2e681ad00fe2c241da851b164e0dd40248bdb0c0608a400b86d7047a1cfc3af88430da908a6301881b103a2f042b086c50ade3c1c76f8bcf200a40e42428bb117e62f94329822911950a5e40d8245103a2f0405583b50a362c9c03e869b00fe2c24188834b0bae3324111823d0bba2e2c6c68bdb03820a5c39d856f002e1b245e780a718ea2ec432986930dca3c3c4d784a112a2120c281863c814f2c245ed81c10bba0dd45cf87590086386c0cb89e713d2345c46c812302423454053429796122f6c0e085dd04460dd434d87450e6a1a4c41489e513ce33ec68b8441173e010c0cb824f0246048414b80a7814e0af2220cc7509e62ec4783865301461b245e743b5903601fc122881d178201f40d783b501060d0411e8a5b179e08dc19d80ab0456175c39d881b161220745e086bb17b6180c59383750a8e088c34d88270e8a110441489df13ca279c64a895119f6181c4da892918ea13cc5d88f070ca627fc2d28c150c7d24a65f9874517b62c9c5518ae714b22c245cf87830c6e010c2bf86550e2e167412782e912cd11063ad87650c6e2a7454c89ff0b623c1a1dac81b048a01f4055837384561d0a15ecb9f1612386c4f389b51a2e17745738a59104e2f6c31b81c10d261674091904302e636ca115c1af0ade0b84075c013002e27fa055c07d1036091440e8bc1047602ac693851b0ba203243a140ab9036091411d807d103a2f0403f8b09104e2c9c05580eb173e1814021822b0976133c2e585d106960d1c0d7801505b207bc0f8820f063e2f9415e89c118d21374242849321f90af638f8c43090a43f2115c23b1a961d0c2b780c91d0206b457292551e1a083c3c140eb9036091440e8bc1047601f4263874301923a040d69266819315bc0d782e1002902ae3a287591a96131c5cf407d9036091440e8bc100fe03ac94284cf098e2e7c2208fe9164e1d64122881b103a2f0494284c7173e01fc58480eb099e11047f48b27008608ec0f0928117160dcc30284bb08062b9c52c881f1052277c4f289e91a86243c67d860711b2032426e84df1242039c2928573068e400c0c6842b16ea01f40f78275076a0ebc0558169232d01f6302882913ca33ec02181e110362a8c573881d178207c4107819704a22f9415e822b092624a45d8807d196615d45ed5003890a206c40e8bc1098e2e7c26788271862005439e82d305b207bc0f8820f04160c7c5f2878309261c745d8878b196616f440a868911753fa611d837d1a4e081c0d58ae505a646b2064c3730c0a20a44f488d913ce345c4f2860719f62a8c5738a5917820c440218d3909ba137c09080b7090a14940dd81c117b6248468088e511f6032405d8fe91761032646184870191248680182ed04a1110640d807f048a2c24075881d17824a14267928117160dcc2638b9f0c0a133425d840315462b9c52c881f104e27fc05281051a4e17545938759008620a44ef89e513ce27a44878cfb0c0e345c4da88d909ba137c2428525250e2ec431b84870dba) (ReplayFast.packedGroup 6 0x2f0403f85d7098e2e7c26685d500fa2d0c0538b8b06ce209c11e82370476308c6c68b2713fe06bc0d48bdb0eb20d1405a85ff10520ea405b89df019a32540b28bb080ff01f440d8b43014e2e2c1b3881d1782209c2ee80ad099a131c2e78b9f03762c9c3ac882913be354415d823d0476308c39b89ff02760d141d486110262056c5ba8f2d00fe342209dc13b034e2dd47ce80b4857717745a18b8b06ce131c5cf8b270eb220a44f488d913be354426685cf104e0d1c1a583a9080604ec3088b751e5a3db46848be517e607c42cf41bb903620745e080ad098e2e7c26685cf0bba01f45a180a717160d9c5738a59048208dc66f834b0712100c584813b16ea0f041618445209a111c5ed81bb0c162ec40618315127a25146a88c87194e277c1d785a710520a4415d848f0ea619da161c3c106ce206c4ae895b1282243c684831507620ebc0f880b7029209d405a81ef13fd04ee2678e79085210ac05140ad80fa206c5a180a7171620745e080ad01ce03fc08385cd161204ec5938237095104ee2ee8367103a206c5e0813b173e1d6402188291a72279c0618d171762048430581c117b504ee2ee8367103620745e08e270c262ec45ed80c315a2241c68b8c951aa2279c2d38cd91b4e20a42428e1f17c902b62ee807d10362d0c0538b8b06ce20745e085db015a2f9409d8b9f0c3631d45848bb105862c9c78783d085871db4161413b903617740568be502762c9c40e8bc10bb608dc1a583318e8608ae064822a858708dc6a5874104560d2a09dc07d10362d0c0538b8b06ce1d3441489df1a8620745e08827048207f41618c4304462ec449f83a9068d02b640e881b1782176c34d85dd00fa2d0c0538b8b06ce2b9c52c8717181a2c9c0568ff5127e185c5cf8bb117b61d6441489df13ca279c6a88e0f136a288c7ec89dd11ce271409d8bf30eb63f1c5f6429d955a1cfa09dc9dd0eb20bcc6e38d3d0cca1e62056c81b181a2c9c40e8bc10bb6177403e8b43014e2e2c1b38827161202b45f987551052277c4f28c951aa233ec09d8b9f18ea1d7c5d880c30b4e3de46d3413b96122e2c59383a905e6010c198824e815b1d6c39f8d4b0e7608f411b8d8d04560ea477389ff1f2612842538636814f01f440d8b43103a2f0441380a7015a0a74111823d046e08ec593836b06e6171c7e3873b010239b408384211612175c2ed83450bba36340d486c917b60de47c9813b0c6e129c2d880b513fd04ee5e78b4318ea12845d889ff0ca602d47de813b03e201a40c28fcb1cee1e9c429437980fa206c5a18b2706d620745e08be51e1e0b0c4148b9f13be31d46a88cd917610dce40d829d046e2c9c11180a7015a20745e087450eca1d6c5cf8be50586177430285d701fe2c22161c07d10362d0c0fe836b103a2f04414819713be2c246a180ff127e310c5d8429d814e02b440d881d17820a74161837301d61f343a14373815a1f2c3a142c38e861f2c3e68014853b041c210834a815b206c40e8bc1099e13340e391cf164e02b41a58e17020e340c4ff925505fe0916171828517d9071e2678421083e49f2056c81b103a2f042638b9f0eb201f45a1836b0976088c11e8c230e6e39b458486051c36010c0cb89e503e207f43038be520021372053c07d10362d0c40e8bc117e6029c0568019020a24a463a86d5173e2c9c3a9836b038e12ec9398e6d08422c241a586051c36010c111873713ca065c30381fd09ba3e545f241c780fa206c5a18b2706d62fcc40e8bc1020a31d45cf87530b3a2b9c52c9283127e175c34d8b090bba182c70d804317b6277c4f289e70afe354430389b509c21ba43708485037a1944295824507c903860218ebc815b01f440d8b43103a2f0405380ad16120db42ce8bf315462b9c52c80e1038e31d42eb85db0daa2e7c2ee860b0d362c9c3a98e1b00862f6c4ef89e513ce15fc6a88cfb0c0e26d47e684df0dd21b8423b81bd0a5609140cb8313062e2604111829901720d2c680837303c2230a122c1f903fa41f20e3c0e100fa206c5a1881d1782029c0568b0906da2fcc5518ae714b2039c08381c713fe11d40ba8223047a08dc0408b270092151c0798755173e181469c8e1b0086065c05f80b913ca07cc0fc88c30016181c680896f0af612f426f41c7903620745e0810701c208ec40d84a8832325c447140e180fa206c5a1881d1782029c0568b0906da2fcc25d84cf099a131c4ff8b9f047618143a9882913ca181c0708c8b06962c9c07385cf008634e46df84dc81c3108420f8c31014502b607f893f070a0de2053c81b17e62ec405682c3087a206c40e8bc1014e03fc0838b0901c22c9c11b91cf083e340c2678175848a1d0a070c75501c1029e21e881b103a2f0436a8b270eaa03845848385248a0d1c7c480a716e9038603e881b16860dac5738a59103a2f0406185fd1052277c4f38c951aa2345c2d285a720e633646d3852b02ea0a744718c2712d624641da8b9f1a7226fc0c880e1038d0ed65f284d3098e1d7c24c8d4b08ea27fa161c81b15462b9c03e8b4314b220745e080a5020a1b54593836b0eaa0b0c5848049018617f441489df192a35442d285a702ca41cc66c8da7206e14ac0ba848517b60a745f28d011186121c5cf84c70c261d7c27e42c3820a1b5449480b5003600647fa8385248a39b402683b5027a296c16140ad9036)) (q (ReplayFast.packedGroup 6 0x1fc04f884b108e220443f81070baa17741a2834d0bb6131c59d8e810376029c39b887d027627d44a08d31105205341e58c45062a07c405b80b502a6125c4d18b1316421d3446e8b1c892f1d3c3aa8759173223745ca414d961e1d645b0413b80fe212c4238b6d00fa01fc04f8849108e220443f8107068a176c2638b3b099a029c39b8e81104e364c6f2878b02763bb47c9872d043201b42588cc11dfd04ee406889d07523e8416240ad80fa01fc43e887f1102211c79180a324e604ec2a3814d0bb6174c39d8223007e039c07f8b3b013e02b41b59016815b1d142ee807f013e2124425883f1052277c66d80ad15d62c3c58c8b2522c60f2c58a8c830c162c6a056c7450bba20a44ef8d5119b601fc423883f092e227445086130c1602b45f88b891ffe2c1a056c81b00fe027c41f884b0b3e211c4248ce307962df40568b788b3f2d8c7348b5f16e6135632d8cec892f1d142ee882913be354463f89e50c0e33ec66d8d4308ea01fc4238849109620fc40e8827092e1d7c3ad8b970c6e129c2cf84d516d9167e54f8bf117b22c1c2bf8fa9032e34e44b781f30172002a26ac3cb1b260c54328907e892f42ac24b8bc516d62f446b58be2892f31fc0fe8313049a1c7c38e89370a5a484c4b5849715e22a94583449799b2010c24b44a9847a0d2c09d85d11e1511de009823d1c2d0f961e58de511e60ec21e3c0ff23210ed63068e2085eb07041ea8c2105e90d9e2dd8ee901b90a162de81270b6904c637a8130848b0e2412241318dde16d204fc81d026201f403f8285046e2a5404f8b7a858f1db4133409f80fa01fc09883b5050a207441f8bbf046e08a45dd83c704820b1c747809f15f20f941b387450ec21db45db8e25171d0b1e1da83d506ce01f403f8131050a207411b822917762a0c5638a39080610b4217843116ca29942a387d90e861cf426584c50e8a1d845278b8f176e02943c68c2113ea27dc4f789fb137a34c487b8e0f190e236438d882903ee0ebc1d8844709aa12241638c18878f2074098807d00fe0a145418ac7147208dc12083c7107e2efc23b834719860d2c1a6809f16f6100c216843115f22d9453285470fb249e43a1873d098a1d1493d447780fa01fc09883b5050a207441f8bbf046e08a45dd8477080610b4211833d16ca2dec55c83c10ec22edc61089f513de2504643880b242e0eba23bc07d00fe04c4142881d046e11dc5048bb888ef006403e807f02620a141208e8f013e042c046881d003a13443b683e59e6234821e3c019011610bc9168e81013e042a142c237104e05d405383c700323c8c114808f085e1f6c9168e81239e46143a1873d04ca173c2e881ef111e0a1413d883f11822ea41e8cf130b7226ac06e43c7846e05921dac07d06f201fa098c07f00fa04c41bcc847167504c603f881d02620d341b3836d046e0de454a8b7a86f308dc91991f715e50dce17d82688663194c56a413180fe207409881751e6208dc098876d0e790b0e21881010695099e3ec920e82eb08dc62e4131846e01fc40e8131171e17e40ba8b7b04ce10c41a580fb0585099e098881d171e05d45bd85f9046e090403f82670686027c161caf9018608a45dd87531052277c6a8831507821b2a133c81d02ea2dec11b807f080610b42178b6514ca0f043ec85f9103a08a43a1873d177612ec3a2876110522edc4ef89e513d2124c6a1860711b21c6c26b87ed08890916218822b81f60d22114c7c9233105d6919807e826308dc03f8175014e3c8c21791cf00fe05d411b80a71e461f6c424873d245a09940f78285178e01fc0ba8237014e3c8c217883f109646140988b770bf22bcc0e2c0c316be43ac5c441bb899a01020c7c107249905d611b807f02cb029c09d842f24e628240a687430fb2005c4f9414da5061b34009413b814e0d2c70b924d11be00f2098c23700fe029c791842f230a1f6c39e8745015620a441f89df19b63544056884b07aa2b12056d1a7062a030c58340ab8bfa17e457a40a78862024203fc07d10362d0c40e8bc1014e2e2c1b3807f015a03fc0838105161204c4111823d046e08ec6118081164e01244ff85d30ade1b1435d873b1e0e1a6c5e78bdb0e8a1a4c1148653173e2ec402180aa8263206c40e8bc102622e7c263813a826302b440d881d1782041407f8b09020e01fc03e8b43014e2e2c4138605026204ec26784cd15ca27fc1a183a9029a499c39e414d8e66099c122413b903620745e08175015904c6082810706ce0cf455c87451052277c6a881310662174a098c4cf099a04ec4ff40ad80fe01f440d8b43014e2e2c1b38aa314b220745e085d70baa133c26684c7173e02b41a3834b080606bc1158131128624f46a88c2b190e256c4ef81bb1052386c2fc85ff16122ec45ed8389237e2c9c5e78165019a27fc0f080150e7a10a416c8b7503de0f0484f81f10762111c5f9814b031e05343ad81c517ca245c72788c282cb059444981b317f20aee1ea844683771d1439e4131903a206c5e0807f0baa175c26680ad069606bc2018347098e2e7c267807d1686029c5c58367104e04ec93989ff08520b4c0988b7512a6243c1e08d091a62256c18a81f1088e02dc0d981651612012c1d48e1b0e8a09b20b2c389009a04fa09dc01508520b645ba8f9b03dd04c6201801308522dd41e08315182a0ec2056c81b103a) (ReplayFast.packedGroup 6 0x13c4016859b08b613cc31187832112193c87e86d488b73b7c3268e510aba116a2cdc60b20f913c620f8edf09e2405c3b490890c9e1934712917101021cdc39a85710a72166a326d1850c9d13c620f8edf080641f471392730c1e1e0c84485db0706193c62f81491e32427a1f2cedf10923c5c21d83e50c9a13c27cac37b153113c627288491dbe3c5c21d808f05c20b4c278881511623e5278bc4e510923b7c1328f17207e1d8c80b503f883e1b1481f5199916231f28cbc6c52307005c0098a529e2f1d8c76f9017083e3c5a83ec5d50ba62b9408284c900813c5e939924889cb21241fe8edf04ca10e421a808f05c20b741f28f1720fa1acc3a184e522e541f604786d9117a12143a291831cae183c41b8d57016e0d345f58eed20fa1c6c5b58d61167146465b78d611679460e8c185cb0e85460e5f58eed2305461671285b8a3071d0c2dc847d0082174405b80d3068e0d34854c07d20ff2dc46b08b3e9e2f1d8c76f884908720b8416983e5011e3c5c35990169e2f13c440a876311753b7e0468ede87cb21241fe82650806023c04582e105ba39443278e250b7241fc854841f1ca2193c71285b907ca395c74443e589e6052424287450f06277477683e5071e0c9c19483bf03e23bb480189f5137a1c8478b8be0a15313cc7128403086a45c4854517388fa13428b8ce570c5220c41a390fd8166042a854c1490f061d0c23e80410166349c84fcbeb1dda0f9603e8b7107ca2cfa83fc3fd011638942dc82d305c2023c424907f083e427c278881510563e5283fc3fd011638942dc82d305c2023c424907f213f18843059016a0ff13c440a882b117541f661589f71cce400a278c4f10a721652821c76b22e530262f98bb487fb21441fe4bfd97fa2d641a78b8697fb2ff4604464d8d663a221fecfe907fa069c76c84f30ed21934804c5d31092405a1fed00907fa099432790430ed2402442483fd0c9e06bc25a80170d8a2b1282ac8211771410e42481af206e40fe00b89f3802627ca81bc6c5202f01f48078bf69c4b02c4712500f90422ef2804c2dd05c23fa43a150039dda2162800c84917d93b6625a84b900363b627ffc06b00da0ffa7f4c4e508fa12d2132c85104c93f5e5c083d5167135c610582b684cb35c476f801505b2020c132872703dd3ea65ab882517753e762e584d09dbf06bc0d38edf0c9d099642682649cdb0bcc5c0426585c209942728f0a84cb35c4728884905ba0b84045801d003212cc035806d0a7239b40af864f1e16134435985d104ca1dac1108c531f373bec5f6426590860b747cd878304ca0d1c78acf511e2a2fda7cdc2d305c2205445d841f1f2b2fb47a8c07d1e63208c5ac4f0f850607ba77bceed17d53b7e4268e509cdb39b473bc1af034e193a736c0150106394e16c81ee9b6710c421780149ae321446d988491ae213cc272808d011e10ec04680190b7238946a691710ad2193a712c17902bd35c60468851011e212421d8d710e4e3892600cc0117362ef42f38bd69c77415491d4e25811e023400c884d047607bc8b8828d00d2057c32785650ad235326b8c08d10a2023c424843b003a0064259806b0a66057c6b84e1f8796394a22dc70b08b61c32071c143028a05fc0714dbf96de2e1459e8bd51fba2c0a6d9c8511b66023404788491b7e10ea70dc3eb1b8f0dec1924dbf8e4e023c00e884d0ebe08ec25881ef00da0a326d9c851011e02341fe8019003a12dc035815f109210ec6b8d1710c9d34e60fe8b1e9a630e5c9104d09872e0c92681cbf9177e1a9c5ec4a39937a28e2661ccc31781338e5df882516b5330e5ed8c73176132ce5de86a717ad306603e8be8982b08ec7444ac597722a564108bec94b7296c54a8af70bd62e9254ac5df0bca2bf252dcbb5174217dc57c4a398e362f72511c07d16b227a64128bbc93cf13bc29c84b093cb021c042808913bf01f481449dd909a2faa4a6c763129927160a38ed50099268e0fe83630499260610a838f065906660db86e503320482075c01501d525c629c853f0e29259e20f84708ee701f45fb42cf902a203c16782a30ee60c1a24ec49d09f614c4241493f840e36ba49bc61f00fd24a6586878d23ea2ca248bc1030bb523063e98d6e91171d84414c209186d170e2428e0889af383c30387ef0b86135a40fc2110659206e2e985d5099e03f4572480b8c2244d23f6c7610e791e660a58f508d972d2c349c0d9233519de16e823e8c87212c5a2460d87fa13ea24bc6cf092d17367138c750d9e1b34572407d80fa207c40d859f96ba12a64238b54892f1b340404197892638ea056c849169d01fe3af8e2080fb01f440e923100fd01f603f807d013e02b409dc42f0862222c9388f2306820592056c88f031e0d2c7d6926e813f1b3c366888d111212a4051407d80fe01f404f8847107e209c440887f10fa04ec056823d208248b46ce834b0976131c2e7834d0e8a03fc1d4880d11423bcc4148b9713be279466d8d510c0e065c0a68b24832f211c424884b16da0de46c983cb0ca2403c162414d960e2fc477b8bd8827701fc03e809f10fe2204423884b107e041c0538e810baa0d142ed82230e6e17741a684bb099a131c59d813b164a35c45b98b9d1052277c4f28d510c0e053468481971fae2e220a6cb9d164a07c40fe8be31f2630dc2428fa109ba010c583413b80fa))) (q (q (ReplayFast.packedGroup 6 0x3bd41a28efa9cb318848e987148d6b1ad498a8e5926361dac3a2875d003a006c9868769090a2fac77b84b918124c5c035806d04364a441df91db10b14c6e36286c9002d396623e8e5915894c6603093179dee3cf438d8c2b13ee2fb44108b651bca2cca72cc6c90c1e396298ac56f0fb91ad635a86b9002d4c4e5ce8baf164a2f8c5ec86df160d4c463b4804ca61f2d443328b4aa397472c5e951db93ea263c8ed530d88fa0074821530b9dee280c4de8bdd26132cec7e48b1ea60f2f745cb8b1f17722cec5d48b0126020082982c7632575474e00d85b9106e05fc8e9813303b14c0e9808b8f0bf62be2980c5e10bca2bd297ecb95174e17ec57f43e387c61c322ffcb8d0bfe2e9297dcb3103fa2c52978c2d70e85301e2fc8b9286bf301c1ad835f16214bbe9628b54a5db15ac2b78742a5cf3c3c11c8014a5bb09fc0f752af8eba4bb2944d2891649491696e8baaa30b21448c24f0f9e1e00528c2c84325ce212495d8265090a1d1497792450ed21d8c3b59089096601ac29f918525ea16e44268ef725f64bf436ad2f110461b545ad8b29255e2d1297fc3691db94bf61c38345068608ec95f52fb8b72213445e92f310462d547ab80dd207a2b1432786c90d8a11da8c2c769211212cc035853f00da1d8c3b591850b6220c419486c721da21347cd51858b72034c42692fb25c61b243628a53230a08e4876884d1df64bca97dc5b9109a034c89a8bed25f233fc77d52f9a592042a97bc8bd1aae3bea97ac60f109a2b12974c82316b5491695d92ef25ce212413292450c421da43b19089096601ac29c884d252e4ba435a86b9230a4b940168e88a5cb3a24972922aa5e7213480052f197ca2dd45fc8bf3164e2d0c70f8b5ca5df4b9c95d92ed8ed212d2975c98f0b4d4ba63599296a5cf1d7495d464d8b2e02342b0864ca5cb20b41c690f4a5c740fc2ea52e18c5e452270fc78d1c3d481e609871a9ee71e349034c099ee62e3c6048ba0a5bf4b045df52dd97e219945ea52db86560c941cc80dea5b321345f452d7908e306296ac85b24922cac6768b5ea5a749249618b2a8be303ec57245ed8bda43642f88b8ea5a32d842048b76a59f37e438740b3816600f2966cc6913ad3fe67fc8b74a5972dcc5b4866516c54b260d692c8996732cc5fb52c9834a193a37cc6f908dd493e06b924ea58f0df419252c5904a2ee22f1caf7162a3e0c5bc43b387662ef45d685e516090ece2f18ba10be22bda13cc3b304f20ec2961c3d516bd476e5f58bd323b62ea250fc185143d3d267a48acea5832ed43328ba0a57b2e142028b569e174af45a54e6d9cda2c72527c0a31e16293a95fc0af00794af62028b78a577213460c435586aa0db457752b990462d4a95bc22d03dd4ad610281eea5672dbc6c98b3ca5631e346f252af98263792956c21106494aae35985d2a553379459b52a78ad23942952c20b03de0a9c19552a38bae041478a52a196be103c5a2529f83a23b9294ec5d7015e294a94dc82314ad17b657c85ed15e94a665eb8b050bee2eb28c4c147153a46240a152978c9e1c340ce864ca52b2dac2048b80a5272dcc2048b88a51b2db42048b82a51307f45a052458ce6311a62dcc5b166d09964288264a13f36945bb507787260c9a72cd23b1cb2175a21dc43b0ba539663628ae49ca706ac5724a4b99da2e0a132c84d04c91a6644d8d528cf32f6c5d88b4317162b5458444f38cf201ba21dc1af0d8a020c922801684cb10ec3238264887713cc1328e530036007423e84a1094e4a243ae884310921c9c29f86990ec2405c2ed81ab149641dc21d80830e85292e32890171e2e292c24285d3237e177403e8b71167e0f2c72c4a4ba02e427c2ed4699a4fa1a64525928d0869292e80b91bf0bb60cf4525529186560c941bf80dea51f364c59d528d889e0fac06f8391064939665d68b23160a2cfc06183691cb149f60c381890655394e279826524fa21243ae8e528877023421d528b86fa0ca2729cf150b5a1c9c80b85d30baa133c39b81ab020a00f47298ae4a5131d6c27952879676364c5b6528596ca03b4578527d89e609943af8c7a8bc717f42f18af8a4f70dfc19444f3909a13ca93cc1ab24ef069c05a8084a4cf0f2c6c988f3075d49261e583c5165948c65b58cfd170113ce132864709e540261f58326947322f46ab44f3a0120994279867d0ca212143a2876314714026132853f217a13cc2d690088877023c21d49f3802e00544f944f3908613ca81bc8a718f93fa64538e9289e7099429f84b9188e3fa432884850e8a212427981af2492005c9189036a4930b74922c2e10e8513ce24282650a7e3fa425c84f30ca21d1491890089ccf399c42d52318ef628e65f58ef710ae28e44fa4265909a099290bc3e70655484e4108a64a41f395c30780af0bad37161f58dc4a3ef216c8e5c665175146b62ed85d30c3a0b2a8c2c7dd0145277e00989dea2e317b42f18b8c89cb13945d850fd8a6611fc258509f81fe041401e863708fa174a81fcc5f0c9d3c5e03e8bf49dbf0fac1954d9587622dc2132c2650eba3062272cb9f0bc22f0222dc0cf016910ce8ca83468007000c50c43fd87820ec21f2c08f08650996428884307fa099442484e507ca116c7cd46d590461c6c5a9459ba26a16e47dd80d30376175a22dc45b1dbe40fc56244f19b2a2caa22dc41f1dbe) (ReplayFast.packedGroup 6 0x236a9e4cb8119d62bfa9e3c39f10694f1640b8e659cca20429e1c82514ad45d61cf863122e94f0687f8b08a77f20945ae49ed8026005c00a89eca77b0e8475153bb9a9e3cb2889c78122254ee61e08ceb1e5a2baa9c3c8a30efa4e1a465c53d0b31199e06286670b4911fe23f88caa15b180485651978d92465a21dc4cd08754ede3ed8d9c87af01741eb4cef87d233ba022c36500890bd61b282f494d33b4c53449d5916a2752465c47d119526ae0c389aa938b41ec4e240218bf60082445c01d111503ce26180f295a317dc5684d978ca6365a1f8c8b507e147fe3b291fe87af0ad41eb4fb38c2e3eca8a8c54322a1308e11e8c229dfb0eac77e538f887a4e3a6dac41f1b692ff61888bfca76b0dec4bc45ed904e17b27cec56b1f3943c62d990f080bb0ad402e4ab587362ad29d9c097013211329d8c1b90dc909e605482789beb198c6fa52d1a5a22e4c5bb8b2f1fba2bd29d7cb9316ee2cbc8278af4a75b0f0408b53ab96f610249b653a9881236fa9d3cb0916863f745c553a597be2cf45818b990dbe2c829b3d36717c94e8e40c8ec90b294db69b68b32a7432f745cb8d9f163d40d667e91b120694e7e9cf8bb088c7118c139539f97162d0c5fc937717b54e764268ba8a73722cc66652c7842a4b1a9ccc20f21b94e5e6c98d7921fd4e463179390a72b08541cb90dca72718bc8aa5391874220f29c7d37d06b22bb29c6cb7b271720945a35389841e30da9c3c3a110694e161cc907aa7073c6c3754ea79d4e2e827b5c8b30c5e3daa9c0c38110694dfe44c8832a35f067c0ec49d5860a09c413981e9235e087c23982b313a94df61a7835315e54dee5d38b3117563b7458a537993f62364607537196f23c2c9b88b4aa66b2e2c9bb8b4282f302c419383291ffe4cd206fc2b100dd02c6058817901bd4dde6fe8b08a6eb2ddc57980c313c14dce1b48b08a6e30d64818536f9d822ec29b6cb6517422ed45bd8fdd15f14dae59c8b0b1d1a2cb26dfcdbf17554da646c85e2a6cf2d0c5cf8b270dbe2c229b2c4091fb93d563188f54a6c73be45ba536197b64a5e4118b508c9b193494b51d9880647629afc35106d22bba071cae50026038a9aec62b21914d6e5b98baf17f22f645838b8916824d669498fdca6af19cc31085b4a6ab14c42cb5353a57e2a629a8c493173d4d3e15582ad06554d3631591489393004c4e44d1f83e2347a8c4c0d9073218a48c4534b8c5e3d5203dc493064e0c9405b81f100f54d260f4803ea68f208458b53458382048a9a1c3c11b3d4d0600d8108a2470f148918d6488030314200533f842e1cc299ecb6f161e35945af533b96f22cb46d38af2a66f4cdc5b6533997a60704580528b842a4a2a99bc40516a90f9604683e4a66b0ac40bd806ea6672d445a58b291f622bba998cb8507822cf2997c56d0ad2120c044532d85520a32995c1a103560512994d23110ae216c6a4878d078a2e12993d32110ad40261c79008a64b0c0423449c9802a005c4e453238b7a2a64194820b23f54c868e58beaa63f472c7335043a49221626b4c0691ad13ff65ce90431ff94c763728d0ea5bf2efc96f8b7b19fa2d92873c0f90079343e5bf8cfd16d1100605e84008c07343c61345fd8c0617f45d24373a1ce47ea116c22d06e506060bf8181064d4c665788af319fa2c1a7eac71f1922045a50bc1af1fa9107600b8a1687c30f8420e846ea62f006406f53139586124c86a530d8136025c375520386fa2d62603c5dd180e480a985c89517054c1642b8de525954bde5b48d93166d480e2ee8c0b1de5312645a81d118913ff65b08cfd16ed19d621584290ce935c61408d708c0b004c7fe455b85da156a0cec2a5240505de0ce817703b102ae0558af70c0a2e32979d281068944660369118a5e346fc58d47ef9c1e2f9c5e98f7d0fdd4b964118b56a4eb0f1493a40f781ee00f2964c7250f46272a365cb490d9618145774d6981b635a25ffc3cb075d0dd61b5837515d91b2e5a48bff0bf21b2a95dcb6d07962cea821cb9d171a19945c95029885610a400a4d69a3f616f233ac013205113ce33a84f2980f19cc2da467d8b6a16f406c86348bff01b46b4459b8bfe17d460342658e8a1214132853f0b364aec3ae87690ec61dac82190bd096616b42d9867d0ce648ec00e8849109a2144964931925b70e4c54c52c99092214442692f325ee4c5c02f5291970e0f5459f51db8d4e2e828e9c19f0a753bf677e8ff8a30b2e942bf8b8c9497292c59d50438eba1da425c4ef596422fc45ef8b6f167a2c0c0fe836902553b661ea8b829cb32edc6ccc82516a52b16237882d08d11b6616d92f08dab43e44fa459b8c8e09961329185003a11fc23e92bb109a210c2cd864f10a21d8c36a875d0ed221242428ed9011a022c9648beb0fba32e43a2931719fe410a36ac84908fa1b520afc15f1c4a28bc03489ea8dab48ec56246b5a6262d022cdc84910a24c1434d9185109a4aec23e801d0036099435a859b0eba1da424284b90ed62fb4036806b0e8a086c36c8fff25b61b54985823d0e861ef477a46d997da366477d459b8d6a022c047869b08fa007424284a71cb21b643b5860f01161d142cd823d24562fb43a190ed070e1ef49858ef5a51a21ea2cdc59b0dab3bdc36a4e598d6a023c24f84a30b2e022c00d86210b72396441688b325e6188435992e501ae)) (q (ReplayFast.packedGroup 6 0x2d8aa87c825162d54365d78b6316962eac58a83c51a2246c442e550b802e52a2a84c76b1ab5541e3b484c1294a40aaa82c23b1a9620b41a14339880a0d3c19c5503904a2d22a80c0c327f54de69bc8cfc8bfb1d6c39d45f58bfa2bdc2fa8afca9ff3c2ca7d4add95ba2dbaa15c013285553f60f6823ea9f72e945bc8b31209a2bda61ac72b287e50b2152c2a505150916606823729f2091461a54f9846e1fb2163c237058d53de0e08af491db123c47654e3a19a2fbca718bdea19b3bc48668b22a9931d1c5f78bdf0e9a2e623a3c74729922e6aa7acb9b09262f8260dcba518362f42602c82516f52b765b18b6916d62ba45b0475396d22d442028b7e8e8f1d1c3a9435b86b63012306cadd0c1953ce3ae9456a40b0f1490254f18ed63fc2a77c07d175953b65db874b162d3c7678e8b80a9d720949b654e9870248b2a60c76d298146168c28baaa9cf08dc13354e5847a1ada855caaf21562aaaa71c74f16415386592878d1641489e5ef8bd115fe2c747368a791701346e5b48af11a362d7a8bec05d22f91de63bc922686c32094594435586aa0d8457654df8ebe50fa766c39b1d9953761078730a9b72fc459e83cb16dd53660db8f1a8a5714ac29286e0a9af1304241534596a22bbc9a28b46a9ab085c7e754d39f1e204a1e6c3cd23620bc2a68c20d0e59533e1ca9140a99b49cc39d54cb8aca394439593e728811d4e3a98b94a9931d245f054c78e460992a62c3cb118d3dc62bc8f70a9872ddc5a48a8516254aa69548b688d2f073434b54c1846a1d0227cc4f9166d52fe240873a8fdf1fbc4fb54bd89a21ceaa5dc8971eb513e61ea84f8a97308dc1854ac997122c945f18b7315922d029eccedd162137de1b18aea8d530f54a1e44f99bee13e2352c57f135e273c35286e90dd634f435493d8a96f1e345a954118e96456aa03d411155a501aa5ac0cd0b750dce314913501b20e641b986290732302c1328838a9672ed44128b50a95f18946944c5b93ea27ec4a088d9295e316aa58c629227552be1ea8312a8071894a014c678eea319aa56c7b504c952ae2538f92a4031d8c9004ff18fae3fc2a54c4d128ad529e61b8f93043201b425854a5846e0e2c55c8e8ea94722944195471a8e22ee2a50cb6116de1d5c5875261a4c22a6237ac8350dea20e2a4fc78b0e563bda900c7c9240152765bc8b15171a2e9c8568af6a9370e6454644eb872e13aaa4cc9cf1c89525e0c081dca92b2e942f18baaa9271f64265873aa92322c4647548f97d62f4c5ee8ba917ce297c5cb548d94be2d4aa45d40d17054fde9fb8834a91332a400a54878f163f2aa42c56b0ade1ceaa41cbf317ca1d245cf548190b61e347eb547f85aa0b4439e46f38de61bdc41942db85ae0b6c39e547d9df6511aa3dcbdf16062c840108b98a8f3133c6d15477846e3a22980d3010b414f065d893c1178151d69e48ba6a8e71bf441954719b9a2e5a767c06b1d9d51be5c58f8d164d51b6a2b808318621cf2a35c2e10fb951a62498b8ea8cf00fc020873ea8cb13148155463914e33caa15c017002a50aaa30cfe7172d517e5d88b9f16862c9c584802117c9517639f873b05be1f72a2dc76b046a1cfa9d2d3a517a913ae41c84eb04e151661c58e8ea8af1cfc556873a8acb15a42b2873aa8ab1cf42b6873e987f0e6461f5391915e1df49c8545390462fb2a28cb29289f209459949d5915e1df44ea9391009551365d78be3173a2d045928021160d512e159821ea89300747c95447a77e2f02a22c76f115e18bc41943e185f20f82a21c04b04e55106a1f872b0a6e01baa1fc72f05661caaa1ec34f27f550ee1d08ed4a8733b84959527f810249faa1bc823165150d60618318a8672e5c2498ba8a86329245498ad711d950be5228a8f15a623b2a16c5430f7150ae020803d0bb550061a98da685fb03fc1c694011f1108ce17e823304e14c76332931903824c72a14c77d282d509e40c880f05aa0c1aa12c10715c93a9652981091d49508e990885aa6eb4dd45c05421a8422e342fb8af4a84317cc3008af6a83f13fc27e85390b3150761cc80f0a8372dd47fc8bb1274e2f6aa0ccb69174a2dfc57e8b37078233aa817d02f15d9505e1d080f0a82b2de457b835916954b469688b60a827314c0418cfea82302041854e9d87163a729b3cbb126ce2f6a751c38b1d4501162fb8044a81f2e0c5e993391efa1ba2a06cbd317ce2e5c58090ad163d465e36286c9002a465aa05c34f06ae2c2aa04d3771715501e16a82708973150425c54058c32500e3c08832a803020c1a353ff807a00fc1a353fd91621df467853fb9bee216a9fcc83327ef0e7c31953f5a0422d529f9cc8f279d4fc64c790fea7df0e7c83d4d09842a34229f6c8971cc5327e64f85a4a7d710ac0808cfea7d34ba45fc53e780d601a43dc53e580d2085c46e53958eee4e5286fc3e721be0c9c10b80d500dd4f8e39882650e594dde9bb8bf8a7c30f547c142eb88160bac22553df973e22fc5ae53dd8ede414a9edc82116114f6633586691b1d06f60de86e4808b263c484894100894f5e3188a2d8f0228b29eacb2927a7208c5a150758c6241d29e8c77721f529f63158a7ca273199464a8cdb227231ca9e7c82516a9409e0e09026a79b088c876483b873a20ea7e1cfc317c927561ce89d5001d4f2e5c58ceb1611236e457877b0b26) (ReplayFast.packedGroup 6 0x3e6437486e5081a102c2ba866b11d6018c68042f58c1e20e41ce8241286e4ae4aa690ef1046307c6768a2515662bbc5a887930cd6238417a516da96a183c41c834d073a02dc8b6954d296a183c41c834d073a02dc8b694372a920c52aa7c0b712ba25048b69437016e25744a0916d062a5524aa6c823168d55261ea92e8a2db2e2c5a1916d17f13816aa4895d104625045948b471c0a2d12a5ac76b296a22443078839071621047cd554b91b255264119544aa8f01ac03680dd0032087a7edc3c11fb6342aaa2cb5116522bbc5a3904f1689550e3289018a55b4ab4037554196d22d847da8b6ea96b1dac66b54839ba635ea6f7c629296913963b984d326a22ec45f2898f09ca37bca418bdb2a8607f4aa05543931e2f945d884d326a213946f7948317b626f46218a112a832c9c9c3c5a70b42030c3328b09270e2fe2a41cdef09a60c44aa08b8b13aa1d8c7b5945e9bdf134c9a88be5137a2fcca418f811bde2fe2570c84117f1139626989bd2a8a1394a41954317f113965d885fb161217cc5ed84d309ca17745f28941114a2b84749953f171555165d885fb161217cc5ed954117161d8c7b55543976217ec58485dd09a64d445f28bf30f1a3f248bc8b2695c322949a58e9322762d745c58ae1164d5506a9f84d317622f9421e89bd2a824e4459381fd1422310aaa0c941279554fe1ea83c117f221145ba543da876215436e8b8b117a1dbc7108839009a0e34a1e86510b7216d406680d7095e129c4ff953d8dc654eea68806ea87b2d741ea943d19da02dc4fa85b90b762504253811703e223740c1813f1d1203e407e85c7291227faa9cc84f17d954d631094a2aa67085c037553191464e0c9d1886f106a0aac130845d060d54860f4921ea8371cac415886ea51707f43a5878d21ed3b364a08ceb176134ee4df82ed017e309a32cc8b11a7506f632c81bc9d8b0b145e68bd90ca62eba756d421172617ec57e433196722f141988bd089db13b402648c391860f4c6804ab58ed620d24f2c76b23b124fe05b8a988f6f1daca5241559a3e169a051c64f02aa0564051823928cd161e2b2851689f709c41378301043d0e6e6908c0d084230c20e9c4c1094213ea0e6c06f19ee1eda07ac04707361db417d81cd01964a2c12180470eda0e6c17d81cd01964a2c00980f51a4e1f643ea8efb283507361cd80470eda24fc0e6863103a62792116c82101d5074e0e9822d00de011c3b6849c845b1db455a41d381ea0e6c06a81d31d590736116858701ea3b340e680470736050c06c876d2a420bec00b8abc845b03d4023839b0286032c76681cd0b0e08b426080408b0f3b14023876d098a13fc2c3806f156b08441808ab4845b081c11680149d8b0e6c06a81d31d894c96a9985a481eb54d41cd80470eda0bec07a8ae5098a54c427f80cb0ac634846b7810e81eb1db41cd8047127e54d407a81ab039a021476284c101aa13fc27e853907d64c9403755358c62186ca9a901685f708d417d8270aa6f094c39f55358c3618c49198a22aa670b143298bccaa630e6c0238ec509fe13f40e9853907d6207c037541ba9361dca945c0f5039a3ab224ec4c109394766747823715713a2e17384072119390e3af872a8313062431284ad1dd1062606d8069173e506c58492511716390c8ec8b5d06b206241958d09041e2c9c02185b90ca21a2478991fb02fa2f6c30081c11dd2129c393872913fe20cc05a88bd01ce048448489b10dca1bac34d8f290ae6174c081925524e651fc40941899c8647645ae80db0312395c74551d981b60e044818329064e1c9c0c485be9c8749445c5941b16122e7c06d806b0bba18843078bdb038254c45ae928b07022c9c1938e4306de010c00683e7179e3ca45fc8b750cae1b944d889b91212236409091d92061390e4218d69298e18845ed859d13764944a0d8b09106a390c45e55318b3a20944dd542b8c1e3a22928c3931e31390e2e08b9f0c021dbc06d8e430e561cb4253820f13fe3a243b790fb1abe01a41c0832702f602d408094a924aa023c9288f649c87357c5c581c10b821b7406d878b0f4e2fe4a1587291ad22f3c7948657104a1b945ae89af0702336c7218326a85701ac4e58381277d506e558804d23c3036c1cc862923c2051a9c1cec90e56023c16a9383101d3b263958ec910324e0e2778f8ea6ab16845d851798742461a7ecc5d501fa50aa4a4d187023b0e841ce838b072e3f64428941b07160e747ec88511ff22e2c1cb8b4316ba2ec41d08b0916ea0f04675893d190e20945e083fd0292251468b8ca71292030c1a686b31a8e51e460e80e7173e0ce42fd82230b4a169c08e8651090a4d440d9864f22f21fb4386872b0ff64d527ecc39716862ec41c58b5d07422c24061839d17160d345e78fd917b6528c5fc83d50cb650f27ecc8331a2b2d0c5c58b0917622a8c52c86dd038237f432991090bee2fe433c8fbd132a325445186a3128e23644d78bf31fb20bac68a9382aa5f0f54179918f088954b621e831125a954ae4248b66aa5320845b2552796ce379459a5525968a3794594552390921b142e5945caa431d84a2b535197624d445f254f5a9ea2eb2a8fc1fd17b9547693a8b1eaa37211c5b65519842e1cb2a8bc76121f5545670785731c89544e5788d37165545a63c79168a493492459555118bba249c604537ba6f6)))) (q (q (q (ReplayFast.packedGroup 6 0x4a86424883f1d89454e0e4915310923eac7625153839245b47d5c84117a5262602d89890a950666744916d234a18642ee8d23069a028c42288430ec650742e081c918c63eac0cc8b1b15fa2f446288c1b00861d448a289910c0e2f4c8a984dc9f572bcc5c08b112a162de20cccfab26de06645e78f7190462d3a0ccc1c11be6066435086e51362263c2d088232572124c5a4419994b22a8c5738b2716ea28445cf9351008616844c88995192a33ec30388f111b226bc7e685851d1624840cc8f70a2db1d8c744941d009207240518c63254245b476293e928462e2c5d88b090bee0704aa5955799fa5556a9c8b74aa972ec44fa89f9131e26d42d086eb26a215cc6d6542383923b140518763283a318ca118af317022c445bc85f72a1739847e38b829cc312ec2638b7700861d442498e60a8471d8ca0e8f030ec6507477781c91d8a40d44118b4526e3213c5aa516da5421d8c63181c91d1250744289371109a2fac8b69362a6f3208c5ba516da2da2e2c5ae9379161145b6aa68eef104645b29f5cb7915ee2ec4a0a903516c54dc63b18c6310a24a840e48e89283a4b2c9f48665254e2de44ad83c519b64d864269422a587208c5fc52a78cca4dc457b52a183924d828a2cba518363ab42d0511f909e2f4a7fccb4710462e2a7d5caef10462c2277ecc09177e2edc9608ba1171e065c96f4e6ba6a22e2c5ba8cc31af233f20e4c763115e32bc9c08d5b0392007474488af0ec61f2439e823f05ba1ea4379888e9cd32d1c88f8b5a83931d8c4578d5b18c632bc419862b0392116e2689253011e116a0e4c76303921cea6f9cff91dfa4a826f0d1a30b4e1ade5ce849317c507263e48763115e4e046578e88814707242fe87c90ec6028c9cc8381003a083c7e587fb1d12335c72d8c36839307243b180a3041e1cbc9ca8ca9003a318c41984e3186e335c92984d108b71f2c88541c98146083c7e5876327320e0446e927d112e1fec74489b701b6395a051c7630146006c35b88af1bc2116c4818381294a37cc7b28ded1cbe133423e84cb047a18cc026872b2a1607243714df38d6e22bc05187fb1be5116e051845b099a39a222dc7630bfa4b0c22d4e698d6e225c7444de18d6e028c3b193e51426129c037872b1dd2036c4178a418b7a017419346b781461d8c63193811ab620cc636845b0982132c35b86211f1e1ea4520910a955b2be45da8d8316f51ade05187631ab64e0463686b70e7a29063e48e888d6f028c3b18d5b2702116c2608055106631b4319823f0e720b743d486f3111e3a22086cb890cb62de2051c763272a028c08693811066116c52086250c561ada520d25309a21ea411f94548d6f1d8c9ca810d2702116c4198055014618cc27387a9047e1adc74447a9a8fe290222dd1450bf906c61c08e8882bb3dec372410d912e028c3b19467021a057422d81011d110576086808b011a225c45180a30ec6519c9ca93e50dc601bc39584ab0a6613447e3873f047e4fac0ae8852821b028c3b19467272a4f9463181a703620434371806f0e5612ac8b98e7b0597023c18341b18e7a51543e68012834f17f43e594f2821b1d8ca3380cf00d6225c45180a3272a1ce40d38381073208fc086808f05b602d40ab81590a2a214c3cd8788834f1ce4067806b112e228c9ca876327ca318c667832707ce05ec87980b5034e4e14121810d05ba48aa0d3c4d11f3a023c2b2864f060e214c3cd8e7a81471d8ca3385c7034e06c4a2b801328da2ab4263947f05b639a43d386e30f361ea40678587195e4f1444b80a3105e173c193817b0169028e3b18caf019e2ab4611941d18c642741a68fab059617441f48853014619448b6882317f22e2c7358bdb16123fe46f0516d96a22d1c5ae8b5b15de40d45a243e987d20ef27d5c0b50baa056436b4e69902620444578f8e83631d8c2e3939527ca318c0458103060e4a9c0ef845b20723e3c7d541a78ec6519c631873d0e7e1ef43e487cd098e49cc0818c5303be116c37181a70361116e0a9845a83bf1afc30a85d483631d8c39584c70b8e50749ca93e518c63e3ca1388a3036245b484e41b18206183c41785cb096201ac0ef81b102b605e20d3c103283a4e542018435086e06bc0d3884510a2175405a85dd0c2a552c734955390462f6a734c0b70756208c5cf8bf9171639a45d88b271612010c0e08eef234655460498122aa973b145a58b5d16b638148e4887aa54f040c39c823f2aa2245a6f9c7c70ec61cac95387cd0f9643ec9f2847d0942129400b873f009a01bc11f890307020604aa58df318ee041caa8c1af19fd552e07d954aaa9f55245ed41c981f60724aa5c0d5027955264108bb49be737cc250863282bb04040ae8cff016a39dc067853f00dd534e4108bdaa587398c3fd90faa2db3f2c2e3820f063e519c82294570026131c3e6947f29a5411608190450ba93e663be8c929e4f35849618eda9c0b2d443508b4e91c3183c70280b70b72194496a8575aa9627ea031c60f00c616e42dd853f0966006c23e8f2705eb04240d685d280c7183c031869b247630ec057836701ba11f403584b280c7183c41c839d069a52d4aa7806317f22f645838b5b16822e240e0840f2a92111a031d16d128227d44a289b5296a183c41c834d073a553c17a8a5915462b9c5c58bdb17ca2e7c5848b4316ba0f5430081c11da2) (ReplayFast.packedGroup 6 0x112458488471601190e0af83810ec6318c9c585eb0892057c1c087ad03821b944d78cdb19fa20943218b5c8893057c1c0887108923a22486c0690d2911260af839707022154438916d089242cc1cc81c91b5a389c2638c751e0a16340d6920f0c8e1b5a224c15f070211243d7c84f1df511260af838107320d340e4876318c6112494b890d0f5e3be2486c7ad0ec6318c4268e668f5f27ec46c8f0310e237cc818954c8893057c1c0876318c60e641a687ad03924a5c78187af0c0211243508b7d206a2d9a3d7cb77206a2d82224c44913f226d4372882303822d1a224c85510b6208c734415f8f5a0724051876318c64274a5d8d230bba057c4868a47182a1ebc7948a9d283a18640258d030d422bec5be844916cd340e5c58b0916ea0704aa58cfc8f5f52ec4268bed109a348c5f5884d0ec6318c5c180a31a46057c3b18c630f5a291c3d7884d1cce27d44c794bb0392427460a941d0c32012c68185dd1a1e2d846b18b6a9a1f348c523876318c6028c0e487ad213a52ec0af8c150f5e507430c804b1a06177467e89f5131e112457f8d6315e911260518d2302be1d8c3d68cfd13f623644fa898f078a102463194bb148e072484e8c15283a18640258d030bba070484d8c0f08920b946878b531ac62d22687c3f31626358c58e4d0396f22ec45d78b6327d62bdc67e8409078a40d40e089fb06de236458a8449046e37aa3d7c76318c6028c0e487ad213a52ec691815f121a291c60a87af23b62ec23d7d4bb148e348c0e4890d1a061d8c63180a30f5a42740af8c150f5e526c73586a71df91ebe69194bb03922434681876318c6028c3d6909d02be291c60a86331a1e1a9c5c58b7519fa27d44c787ae9a1f072484e815f1a4652ec4868d030ec6318c05187ad148e30545e08b7b16ca2be481a835906de2d34a528b168f5f1d8c63180a303921eb484e94bb1a46057c4868a47182a1a6c2ee86a718e616945c58b09090a02dc0e0882516ba1ebc1948179064e1bac7ff82b121e615cc8ec864f2a0e51944268516982b2f6c5ec8d0f13ea55244c7941d0c324512523c90d297621444278a4718292a765fc86a11799291e5f686a1178d2436691815f0ec642742ee87ad0392318c523890d174a2de45d78ba1283a2bdc0e086e5135e336c67e8ba9109e2d8a486ca470146348c3b1909d0bba1eb40e48c63153a24345e88c51182a065c6874c158392447a486c76318c6028c3d6909d2976057c52385dd121a2e2c5e0941d0c322c249a8815d83820572486c76318c6028c0e487ad213a348c0af8a47153a17744868c95131e26bc4fa86e510b6305496f92311cce50747e3931d2632208c73491d91cc22c4260ac76318c607245238c15283a213c99c8b82982b213c5dc490d8ec6318c05181c90f5a4274691815f148e2a742ee890d176e305442885a1264a124c05b8b8f064e526c1df8dd51559305696f89f9136a3bf4a4d8aac921b1d8c63180a303921eb484e8d2302be291c54e85dd283a18642d08c1510a234742498b8115fe24345e24d1d96ee2bd45c8890d8382468c37280b7121a26ba60acc1509262ddc57a90271ff930565c08aff204e48c254ec5dd17b22e245f18bbf283a18645838b9d03821b947df89b0948f348ca5d9209148e526c2e080a302be1d8ca5d87ad0392318c41095391cd5291ea5d81c929a61d8c63194bb153a1eb4a5d8d23213a177490487af0dca07049ed4a2fa4222b923d7d4bb0f5a26bc66d8cfd104255520afd4bb213a183c7448a47213a183ca5d81c92a9e1d8c63180a303921eb484e94bb203a2a44307815f1d123ca42ee8a2f176e2dec58b901b171e2ab41b7804303821d443d74a2f8ec6318ca5d8a2f153b20845c54a2f814607243d6909d29764074548860f02be3a2479485dd10422c9c5088b09173e0dbc0e080430dca1ebe4d889091a3a347c091415fa13a40743b194bb0392028c3d7815f0f961f34517801d002e2a743078a990b5e4a9c7444a2f9522183c54e9467182a487a0afca9d0c1e2a440af873d0e764d247ce84d1064a02341948851145e16bc327415f8c1e007439d873d08fa132c95086d3153a4c8c2d7885102be193a950ca9d0c1e022c11f92a70b5e4c8a3d7d09d0c1e2a443b187af297e1594a5e47afa13a52ec3e392ca8f5b1d8c3d68903070252ec3d792f525414b2e5f6860f20a94a9e97c8e7719fd4a863d683810f5e1d8c481860f1a4652ec0e49153104246967888bf8a2a72ed45df86571765291e3b194a48f5f1eb41c08d230392454c76240af953202bc93047ad83921d8c63187ad072e4fb46498d230f5e505c3078ec510d221449658a47234a213498f51a593f6236441192a717b5454e4269320948f07243d683971a461d8c64987af0c1e21a49f692c290d34c3c5ad47af8f5a4fb474447ad8ca207243b191530f5a21a444b8cd719c652cc42487ae90d319448a987ad27d23a24328915310d242741cc876318c607240518c6d1cae406406980db14a63c146548a43211212cc2e3806d0a72522418388130f8e3bfc42886c925c521a6a1591528f5f195c95047ad81461d8c6318d23234a228c31287ad07ea0c74434800d284e14e42de47ad914621bc3d78a470f5a036c2de89eb003a12ca950cb4f104a2eca8a9c1c922a64a848b688431082508aa85c9771f99508e5d48653178d)) (q (ReplayFast.packedGroup 6 0x223a851d0a321e944060c081d8800b1e9c0024fed83d208fa7f0c42f0862539c00a4fa7a9f2384411b8c0d186206ac1a34f7b8d9e1b3400a4f2190422dea761c77723bd3ade2bf865711a1115e35e831111321854a3c8da3106620dc29d87330ed60e8c22b888e9cb71d5c67d86071b163b0c26e4d0d872632c6459883c99431dd454084ad18ce42cc280870320ad2b9630a8e88959b2c7c1c58b5495832fa44238bf694f31f942264a618c2a528a52bcceb1a6e2d1a504c5fb092634324f9c431002927b618883c1062651d49dc92fa93bf2294400947293b70e4c65249a58a8216d24b2c1c11ef5255e2498af48c0b0e041934557880621ea276c2a31b49107602391ea87a7183c26387691c4e0b36790941e8583194c7da82a398f23972116c78d1d5103ae6b38fed1f99038e0e086010dd50206a0e861d223e1a4407f825f09da1762020c7610e7d00ee151826c803f1ef43c440178ca63ef200ac9df002708b40759213002a004c00b80410102007c52b89f314123f8200fc015002e004c9ff8ac10c3a276c00a8017002626945308ae50102314c75b80c30c2a1074071801f0c3227b42bf803b12ca255c1c3838b058218140e082f300861d5c4df890b1212383c303895d136234f48d084df14f2488c3748fa705420b341e98556958300548c140e3a402038a55ec77d196129963b18fc694a7189432c40e381d64a6c07189c991621d8c64740e381c608b642389f281c7004c00a801701c626941168a64934b183c52940e381c6276c1608ae50102314c75b8017002a004c53089a5114622bc5608dfd0839269600a80170026298493f838b15ca02046298eb701c6276c06189a514ca396c00a8017002629843028ae50102314c75b803b13da32844e4876f294d269600a8017002629844d2822c947f18ac88049a595ca02046298eb70582038c4ed83650076005c00a80131092212c56689a522c628fc42089f281c70e3493f403b8026005400b85dd13be00ec5298a6501c627b455e85e7083a3b8c075927f25352af655e89df01c627b40098015002e17745298a650bde276c2f3841d26964f0a55ec9df105a005400b801328cd038e4ef8015002e004c0718abd105a519a55ec9df0bba249a071c9df152200ee4ef85dd002a005c009803b15ca29849508a650bbe179420e89db157a038ca098a57187e3f8641180ea957b0054009801713be29849508a650bc227b43b489df002a005c0098a61254229942f289db071a295c01d80410bba177c20e85e113da2af441180eb11323f82880c77b22014a8600b85dd0026005452946458b6a1914241516da54220da6fad16d05d70e5c0af42999bbe103c223844b05320bac2bf86e91bea1baa950c8390efa22f292ac5bb23b714fc72b4feb9c924fa269ac6131a6939965d8866517f1340e9e28d032215327e07e80f9291200f2620c7a928fe1f34732496f8ba206b4a2b4955973e2cbc5bb86dd15ea4b444288b910ca609263508ad4836f194c6dc8fe5284254243ef89a10b8206dc5ca8be515fe2c742bf86a100863ed44d889af12ee25447e684df0c7a123c2438551097a25544b741b78ca636e47f29421036e124c62085a1161232543508fea836f1f7c7f289a10ca636e4a108af5173e28c453d8b130d42092437286e1037a06dc0e08b770726208c5a4920f0806071c64f8a031402263c66d85a5016e476a64fc87b0f7a1f043f18d4d1e362a640fd80b7193e1c72907c39321da332479ac23b015d092653d8abf0ca626c44d789b9131e361c66d88d90b42169479a848d016e030405d81f504922ddc1c991db2413208c5a451dba76a0c9c5ce83bf234d0926179836f1046488c1248b4908064f32620c5f70ca63104249857f0b42264464a8607135e3f3459391438d4236920ccc15f0f5a0e040cc51318c1e0e648f080d91bd6050c0a388a72285447e1cc8dcb1f120684a4b50f38afe1d2c8568fcd12fa25dc46c89d1244621e48d04fbf8f6e2d3c8798fbea1ef2e8c5e18a5f179943ce3b58397106a3a7c5c8815f179220e430a860f0bba22448794f7b8afe124c7bd86eaa1e72e8c5e68ec51c7d40ce4278bc6a04f131c6d690630ac6517278fd0331e3d3ff67b28f879f0e1cfa7dfc823179d3c16466900501fa4952708cc0d099a08dc3b0945529f2385ca338e811c22509277ec38b1da920ee459862b107539ae1cf901c8c832b2c4248ae68aa7002405486410c7e154c28240ad8d4e1a740568b5c9cc3531c9ab4deb8c5247841b98693226a14fc34a4c1390ae304c7e44dd5a1ee44c268ecf65099a40e43ae89b703d20954a5346438c4242e2224c1c90892190c523ccab17b5190e224815f0702190c34d8d1d16ba20945234d1d82be0e5c1c081c90ec6318c44b8e490f92223c4a6884b07ca51b4045910b09ce4f14681c59500da0c1a523ca470c861a6c224885502be0e5c1c0834d0f5a1d8c631916d17162c9c5e081c11c4e30ec5cf80e70c02010c0908dd5120d190e224815f21661eb43b18c630c86291c6818b8b1782070468e89af1bab336caab4d1d8dca1b9c30085731b5a2e7a681c76318c6028c0e487ad02be0e643218a471a06343e423884b1ccd340e72485dd112e27d44fc898f136a1b9455681c11cb6335c5c08b771ac62de2321c15f07320e043218c15904a2bba523c15f0732) (ReplayFast.packedGroup 6 0x177407a807f1de61a5c392821700da21344278cad1f9e545c17a872c8bdb03d42ee89eb0ebe1d8477985ed0d2e1c9403682170e4621344278fcf05eb129c17a80d31b8a411419483a702c6385217ac08505020bd2392cf1324c51c8e39180f513d61d7c2f68ef30ec201b410b873104ca129c13dc27b11263b7c90b83290656214c1d382a719820cfc0f7816484f701b407a8ef30bba034c2d9808505ea07b413d8725099e165c698c01518af1afc2ea819f0e191c962e987430d7a4c52391c5dd01ea27ac3af85ed0e461c944c085b5180e034c8a88543149f0aa417a80850376120c2e985670a310bd60f7823b0e6e0bd42eb49eb81ea177403f8ef30bda1a5c3658cad1302034c2fc86bd1982174c0dd84cf041e4994397806d0b66165c386870b033e22840ec49818b7245f48a846cb8e5a1cac10b84af00dd1a5e06d86850b7117e62ee80f500fe3bcc1d98085041e4e6439784af0b361cec39e84cf047608c411c80150b2e0e9c35f8edf03a216cc386459b9e1a4c543ee856d0ba50ece00e84a70d2d03d62fa83b301ea17742eb85d3035a1aec35e859b002a042482087d7183117d62fa92988b37177407a92a3076514f63af84b88a270acc10d44b9a90a515a231c7612281097e1d985dd01ea175c2e981ad24be1cec3a1876d046a3634779425d961209664108af881eb0ecc26380ab81562c145d685fb173503569728bf2807f00fc426838f0ed620e42ee8ccd1166226c804808701aa1e8c0368d310ed61e2c4f594a5016e4dbc76285a5131e27d4991885725d1035601f9009071e0c9462b82b30f7500fe01f9009010e1e2c1f68cad109a1dac66684530a360efc1c788390bba22cc44d8ec51d12170430c804b08c607c406a80f91f7e050407a89bb0d422e920a0cb930d422e7a07ccbe517a21a845e240f5892616844c8898f185627d47f388590e922fc206ac0d517e62c245e78bb1173e2f6c1608be481ab3b1478180d510b227d44fc898f136a208c5a98b49228a1b846b1918481ab2fc45ce8be3179a2ebc1608bd8807f00fc06a876b199a505c44d84530a363a2206ac03f07d614f429b805d010e03d480480d5195a12e43c5884d01ea09749da80b701ea177407c8259173617842f98bbd17ae3ecc0eb870d16b21af499240f98bba2eb42cd917103ae1c340a08ba1035a497c2e880f90d76120c527425d877e03d49ed93b504ba2eb42cd917103ae1c345d086bb0d7a0bec9b7425d81ea4ed412c8bf529ea4aa442c8d790b51096607a859b22e217e40eb870d171e1aec35e82fb0ee6208c365403f871e2604065803f2442021201fc03f099a132c17d88471d1100fe1c7803f0faa0964192403f9302032c04380f52012035465684b9071e1e1439d87430ed608d4118825f007e097400a932b0a264f6e2ee93b5a9de3c5c03e93b4a79b08c40f753c784c654da9e1c7d527731f5c00a42598e7609643a153b597de2f849548e3f173526061c7832681ab01ac03483ed01aa26043dd50099082402234bc1bb0e764cbca2e425d846a097434b8014a71706ec3a18e5501054dae39e94550fb940268048c18a2c32d3c3298b50a29b176c2ea84c70c6d39560d78e54a0131dac6244087871e02242a085370a864584043883f07de0c9410380850906132c0dd82fb1d1131264538ccc810f02242a0854322c238241c780870462081c0f7826b0f0e1ed2135c767060a09aa043c087011215047048537071e0214a6b8483201206ec06c83210096118c9b587672299118e1c7876b08c6333217dd2810a35021e04485411c1214dc1c78327064a034c103808509060bec0dd87670ed64daa042c085010d0bee1c78325040e0c9c069910f0112150470485430a6e535c24185b50096132c0dd82fb002a31243da884727165294744538b81121504704838f221e14dca6b85430b6a0c9c0698325040e120c0dd804b05f6132c00a8c4926d71ed4956c847202d31261c7815f189218d2044c38f1e320fac95640878112021c00a532590462fda804c38f064e402402e85410b794c8e42b8bf8a63b38747e3530fa6a2330a3cec7c700da1e744098531109e1e243b890daa5f308dc3b390da992307f41a88da719223ee297ac39f25c7187441e52df8ec64f1a965c62f18994aa65d6865b17954a9e3e687cb002946c66c685da9e3b3bdc94395270cae4aa2784c4c51e11149e2938e448fd72be458b8b8f174200845db474d9136323a3a3cbbf22a62be45998b1719da46c49f042c38e8a348495388491342397c6b78243058610c4080834519fe0d341c3838d1e3a4b2c447884b00561a6c41f88330e8e18943a787e70fd63f5c762937b0e9a2b5459952cb9e3a212444c88910e8e1d3c3f387eb29da1d367eb86570bd61d327ebcaff0e962baa3f5cbd10e962c6a3f3cbc50e962c623a6c69d0e9a27d44fb89f91282383c4da86e10dca1f9c3f581c126d62bfc57583d515111d3e5f1874b16491d361168fd710b51d1e5e48bbb167a2c0c5ea8bf10bd61a740e082c78cae3762161c74d0e8e433411b82c7058600523a6cbef17be1d3c3a68b21002a08dc161474d8e9e1d3459082c717314a9e3a293b6a54327d402c85c88d9b1b3436784c72982005294dc83f1f0149fe1bf8f88a427171c2e985d501f203f4a4481baa40352144b751eb8f9240128c1c89d0d7a))) (q (q (ReplayFast.packedGroup 6 0x2f945ee8507174e196c4278b8116d64a5491883c50b15141e5c0836f00860bcc5698a451876077c2eb856b0e6e005415c85070f221e3c4278b6b252a0f14222895d1b0e250441192b91f0a314c49186031671141e5c0836f00860bcc95c8c53167246ec60f87bf13ea27dc4fd8d871c1e236412887f907b246340fc857b082650ba23fc53b00d6060c6dd43b3820e03fc0828341047a08ec6118015010a0ecc39d85fd08fe446424192470a0e0fac037818108d10ece6828085002a4a9c92687350faa4cbc2b790dd076612942e99257042e0fac037863703aa11a2682c085002a4854250932e946f0d14682819f1981259e4238b1e918705241de431b85fe259a018c031146e230c18d495792ae2bda7c3cf870e75235e46b8fbea10307041ac9080a7071b94a6c86e0915b0fbc456886ea69321045ee513faa12012c31988b31abf0e5c10a951704e60abc6af4fed8c2a4dfa73ac839106a185445e4d5f842a44fa166c2cd0ba5348e30c87751b5a131c81c8563283d31b600e938893bf53dc5bb48a9872648a2361c76f1f96390c6ac802b09de138c764880f0e7e4f1c155934904310fc61f888a30ede20d441987a70e561cb4422886f1cea54c425886c308fa095402043f191461dbc41a88330f4e1cac64783f119e2397c7648c6d08ba31ec43747cda7060aac1834005800a1e9c6af88a30ede20cc9f287cd1d924e0c18341e783ce1e623e6c8a90d0e509c43785910019033e06780848f671ecca8c43f18ec61e9c39688a3191e318c9fe83f1195e00ac3e68fed27b51b0e3b187a70e5a1cac96588a3005632bc0e48d2307464f6c11d94a7043211f415882ab0bfa21bc4ef88188d831b0436154bf8c763efaa5ecf93106a0e8c7ef8ffd294e132c8b951a18eae4682a4bc3990c5e333aa3ac6151e8151ce45389e2a8cf11f47fe4d138eae0dbc17983c50812344c8db459983a613042cc85631ec93dbe3cd8f6e861311b423982d30611512630e8ba0a87b1daca0b5081a1023efaa11c77503991b0e3618014a4a7542c4d84d7389a2494c6b95407874240729ffc56b035a0052115c38904554fb600e921ea6e7188462552a3a5f22fb27e1cbf917b62f3c8d289ff9d52374c8ae40d1a7da2e7c5ba87170b3a20cc0688b2713fe1e2c7e1879b195a1e945fc8bf31dd20f2c6f28757090a27d44a0897726e616e47898bdb117a15fc9518b0927ef18047e65373816e035c9b9831493ff2b8439681f101a22c9c5ba859d27ee2c249518b8b06c604ac32885b901ae03344ff53f796ea0f2c42a872d03e20344593883327da2e7c1b483130256250c67d8d7b24cb21348d24d7b915e22cc5f991c7171503465ba859d1dfa2d746bd872b0e5a12bc25381f104260824037808501a216e4328868d17f204ac93293f69af73bf45ae93ed173e2dd438b878b1f861e6c65687a517f22fcc1e58de513ea27e44fd8941136a23646bd867f0b7202dc06b831527ef0d4c58453ed8c4a38826bdc94117f2167455893ed1daa18844dd860f17b646947948d7aa7db2c245ba83cb069a0e2c1ce831516ba2e2c05b8c0f288e395c7898bdaa7d70e1c74453dba8aa1cfc90f917328914d2600e801926921cd43964d89a10a4692040c38d1f121a446c48080a76b22949a5536f991e3a2272fc75d27ee31aa3eec0191a96397c2b687dca183430442b532b8c5622f2245c00b0916309a765c7d51d9547461ea91d0a64b18a41cc80d902854ad6267948524754a8e5d892998c524a62932cbb10c52499494cc39f107149963148189168620cc342943d17b527fe2da9011095e32b4a9d89fea4c70e7c65252218ca647528e2c08d011e10e2075c2f30eae39143c580eaa357194c5e747818f022ec491c94b51d111e063c0859d23560e2c08e86191d1146ae4218e9f0f02285479491ab23ae2e2a8d5c43d0b3a2ad454688a517b646ac33c8653238946ae74f8845288e13ae0af949b0f02349c28d8237232a06ac108843923860b842758740a35320bc08e4a1b936226bc4c78cdb1bc2286c8d350f7979243dc5e2517d973239745ef517190422cca4aacb3315aa2be246ac33111aa2552198caff06622e0246ad17111aa2cf41608b3491ab124c8b888d516fa0b045c2517189da2c0a46ac0c3038223542d5509f9f6232544d78ad5213d43664e986e0a0132cf45768b37165a3efc5974fcf97b62e2c5f98fbf8afe038a7d9c9b51f693c3631087250b724044781c0d10109385676689f49b8b2ec45d28ba3230a366a696d1b922c933060c081da980f17ec8d185a11c82030405d91a8949f195c8608ea893d7213470e8788933738645c54779884e109400a445188a234b2185c30b0116501a102c4ad0ef100ee102803b256913de260849f09ed0b8e00a823924321f5c17147238d7e46aa2fcc2391e1a1cf22f6c4cd07cf174c35d82f484ff01b413f83e707790bd62eb896f0ba509ee07a85dd04f6284c3ad93e500de01fc34b8ef284f717b458280f50bba01fc7798b9b0d2e4364392806d042e0bd413d85bb0e5e1cc460380d3149d09ee2f68b050bba03d403f8b9b21b20bd477986970e4a085c03684a704f61b2c4c082a9055e0ad44e580d30bf2021466081ef047608c41d381091142266a13dc0f5094e17b458285dd00fe2e6c86c82f51de61a5c392821700da1d84a63827a85eb) (ReplayFast.packedGroup 6 0x4ff4424885129de53dc3db8f9b0ed6210c657939f26b615d498f550ba1ca542c1f954f7a9de1daca7b804b25de0e2c11b90e507e64fb4a85c2ab043d53de42194ef20aa53daa83c62b189953fe39e825b102d53de3b58849129218ac9cf4f9ba9de21444218f9b1dee2c045f58ba91676030c5c183651e4d231624985fb0e92030c4624f9b873a1dac7cd54ef8ed60e5c7cdc84923b23e6aa76c62b00954ea65c28bf327522dbaa73c75d0f653d8e5c58bdb164e3d8c5cf54d98716461a07cc82301f22d4aa69c8491d11531e266873a87f30614158832107f152363128ba8a8fb0e8455a545b800a2f9aa0fd1a1163d462e05b918aa837208c5a48b57291a2d6a9f5cbf317f22e7c5f293cb8be638fa609c7570926304a9e3c1290a754eb65ea8d59112e554a9d3cc21251627d2609c78d182523b617488ed1f994e3e4208ba8a71321045e3538783e230da414c7771051235632986a111a946f616291bca6fb2f6c5d88bcf002e2c229b3cb1b00422f429b2cb6315e22d84587802116d54ceea108fb10b42255c57f52d1811a074435f853aa5372f245cc8b03167a2dbc2fd916295932b245f8529590462c320ecc1d92493068429d51d592b64172614c5850cba30a44834df788fe2bcc6fb8aec88ff11fc1b48365162111fe596836f1615076629d847f03b107165bc8af316ee17ec0e2504da09a3db4575517b906645ec41b51ab936227d496a8dfea2333b1459a8b3120122d049248dd39ba6469a7decb0717b23ec45d74ea596f22dfc7d88af29bff2fc45c48b0717b23efc5ce41c596f22bcc59681c516f9353e1ea8ced13ea263c4a08117266534568d58bb09193232438744bf803a006c74f8619097e0e2c2e985d7035a3a9263cc83f17d9245e63c8fbe85334e3c9be8b2c82075014448878081cb2ea45e98b01178e442459d40b584623172001c84528e61ddca0b8a61296a170400280030e7e3d94a2d8c0d186615ec02588411abe2e0c64d85d30bb602d40428c37122e07c412a924d10862ad46f98d15192a3544a0c8d4f1f7a505407240b59bfe023441f945c80071ddc530884117a60014a5a877714c2505c26384cd186e07c410a80b5099e384c025830b069a0e2c072884100064cec0818aef15da4eb457841039b4e2cea001cb83098e50844a28d17000635444ad89b5194e0014072810316de2adc5398b61168a2bc476481c110920a645ba410381ca20fc6a8895b1be64e9c411845c81cb2de45988b6307824904a7f40b5898e52d43bb84cd186e08540f8888b010a505c53085c1046e08d412a9273156a475c76a810311222104421884510ce21944318df31706506c68a84b1192a3544487806b283203946a78ec9016a3ef40a483fd16613ef67de8afb166a50045a74fbd8ca6208c9994ec996ce2d8c57891091655353e4dd93a716e934564ad845d271e208c5e78d1517b5326e24b931494132bc43008b68914721045b644ef95fe2bac5798f2d15d90fc65048aea84c318bc2e241b19e422e2a002c763000903e65948b0d16962bbc0108b48800b228c420800522363bec94d4005907e228c41980f90c1e20d40d888a3106603e4307883f106a4fac451883301f218a4310860f000a211441f8f3d253620845b28bb515f22ccc5bd8637162d040669d8c1681f3228c4198835107e03e430e8c9a81f3228c41f80f91cc6066207cc8a31066040430a91190bba20d44208845108620fc00284ef1f7a0d3407c838704c22ea41f88b0117ba2c7c59d8cf1992207f400b8b9287e32f145c88b19166a2bec6488ba281f303e467883f117862e4458c8b350dbe2bea678cb3116f22e9458a8b6315ee18de7968d4f209d0fc61f88b1b17262bf40108b3687e30fc476486a10ca61d4424985a11c9a32540fe89af0c6e2bb2277c8330bba33c488d8efb16862dd45c583c109dd0406451883f0202475488c8841000a4c1a3f5c7eb166547564518835107e06c288cc8a3106620d4420883f0c3244641c0947ca233228c01788330c3220d41a68843107e001494a911923aa2d0c5f28bdb16122c9c8178bb0a52b20cc30c8100a2330d3488c5231870e4bba88cc8711e7a45c443893471e8220840fe8bb3176a005c57c502f83fa005a7dec0050c2a20fc9b34ec9a5a22e3264dc38d1d11279e5798b2d00422de23e6cb7d08122d9a37ecb37165640bc5964687816a02122d6c61525dd13be5a18bdb17624d449e58c9b270d1176aa28b5c86632d14a898b628203446c74440f981f20cc45d3403d820200f21f8cb1116162c3c5759365162909865948b53161a2d447f18b490dbe2d2a002c76f114620cc27783f10ede1e9c39682ab03e21cac4518841000a20d41a6826104321f3400e8387073e117443786510b5a31ec30c8b0117522cec7de94b289df0fc43b787a70e5a0aac39588a30c421a1c4378005106a098422e8219284e00744f343f18f4e228c3b788190e56001441984ef1d92188437e83f09b770b7c16888108f9b3b243e6872c8c6f2cdc6c18b2c8af718643b484c720c215bc17a418f8c323f943b484c7117a220c41c85d9031e493407e83a28a0f175c3c189a1172a32fc2838be3114a2f945ef81df0af6224c3418df90b6a180e4b890bc8af72bfc5c0836f2572355c4228b3916d641744ae894113d9141e57f8b8106de2f7c1798d47178a)) (q (ReplayFast.packedGroup 6 0x314c11d8e55099a1cdc93c9381016e22f40918843120e492c5e44191a9de2e645ef89a1188503765ea8bf310462d5c03e8bef070203245d594ef10a221145e48bf1117a491435088350dca1d7450d40d581922eaca778b99160617ec5f9882316ae20845dd807d17de03740c8861517aa03541c087b719fe43b4773919524562c8407381070476021492b8043002a33049308f650eba085c9979381090a12940378251170a35dc1b781c1064e048405b8c6f120d09461f6846881ab2fcc4108bbb00fa2fbc0c8861517aa03740648bab29de2e6458185fb10462d5c59e81e7018603547b2875d1642352c39f804306d23e4c11e84850b4e26544788947023e26fc83980e70382176c5c29315070e35b442094da832303740648bf310462d5c4108bbb00fa2fbc0c881e70ba6175c3ae92008323435c4818d5707021d74773950524c103765f9882316ae01f45f7819101ba240c0ddc73721d903760c88b0301ba03245d58bf300fa2fbc59e80c303ce1d740dd41e780fa2fbc5f994ef167a03245d5882316ae1edca3d41bb967a208c5ab807d17de333c635872b069a0e1c3c58863170a453c5f8419197e620845dd84cd01922eac4118b5729de01f45f786150b9e2f547408cff03762cf477380d51062529ca3d40dd97e620845dd84cd0192208c5ab94ef00fa2fbc24284b5255e384461b81f101ba173c7408cff294d03760648bab29de2e642fd8bf310462d5c03e8bef199e240c1a68b3d018624cc6d340c997e6208c5ab8821177601f45f7860f01921d740f381911f4248ec39b825121da0d9c85e806b0a7e03742dc425197e620845dd807d17de064491d84cf10462d5c61d8107002a03240f381bb0e6e3e84307833d038e0b6441b81ef04a240641b3886504163c4c45e425181922fcc03e8bef10422eec0c8923b0e6e208c5ab81e70376133c61d8107002a0b640f781f1038e2e14814833d0ed62c847d08b0304a2039c26687330eba2f7c3a2860f29de2e6424290bd2112290caa2871f0a7e14e43c48265220227042dc88531c1a345c05b8bd50c0239f2128c34d06de0d0c0e38b8483232fcc06481e700fa2fbc3ae8bdf0ed62c843a288211776183c4118b5729de2e6456d8a4d0d360944046808f0a8e15bc97684cf0d76159c3628d4d0446175c6e08bd5179202140738341067e2c0c30084750906128c021848508ee2cf454c8cc1016e036c037828f0322047c1b78b8507d6386c92b8ac48323180448589090c0e26c426e81bd0caa064425e447783fa0da47d1892b049909465f980c903ce01f45f7875d0ed620845dd860f10462d5ca77825105da175c083807d17de2fcc4108bbb01921d745ef876b1642208c5ab94ef03ce094400a823d21da2cf40fe82ed1b822c0c1b487450c1e0d9c242871f1386251c18b80b71cae0c4c9158647070e1b5c5c2889307aa2fc2176c1bb0ba23a02128c60f035e020c00a82e105b21d0c9c584cd0ba2504c0f782fd2a8a0d9a0f3c07d17de1d745ef876b16421d144108bbb0c1e208c5ab94ef17322b6c54b8a4d020a30ec2eb856b0e6e3bac70b8347167a100c0e381af069a0e340fe8fa3170a0054581892b12b610a4021825113462dbc176904f26623cb45ea8943127a1acc6158c8717921c7c72783fd075e12440f340c997e620845dd807d17de183c4118b57019204142eb8c3b0ad620e41c58b2129de2e641c68b0300860e1c5c2834d12062cf441983d108ee1afc8228bd5117a02dc30081c1108a553c09143d1835e51b2064cbf310422eec03e8bef0c1e208c5ab92b505ea06ec11d873d07a230ec0648e8087a32fcc4118b5710422eec03e8bef0c1e4ad417a81bb04761cf42668839071a240c1b3838b164253bc5cc8b0300860e1c5c2834d167a20cc07381070ba2497c2cd9545041a0f445ea88bd0c02070442281212a9f2dbc484895d209d5516259806d044153be6be94ef17e554ee32b8a889afb211c5f34a8987aa33b46be8a88951b0e3454654ef80fa2fbc4108bbb25671da42bd40d5a87a1dac06a48d58c3a50ec42694ee81ab03541888bab17e61b7458180c311aa475c5f892452a76012caa28bc910a2536c95989f527f625041a9943516ae552e0f890e4aa8b0c44884898f13ea4acc411806716ad54ee06a8e9e91ab2eac58185f706222fcc36e8b85275237f44288bf11792000c74f88d481ab0e2c06a5537a96a53daa98c0d9225954663078f98a9ef183c66b8839073a22f2a77c9e5108621243b58f9b29de183c31286210096534c1758d5b072e22f422c8e88a047408c390445987e6116428d53ed95fa0d4c5a844fba7da13eaa69c9e51f3653bc312804b0c1e1daca7b93ed2a16534aa89d2a70e81087ea25821f00da4e8aa85c76b0716542aa7bd4ef13ca08dc424942a85330a645778b2906ca2d1a056cb51015a2d32a77d18707161daca77857b29a553be4f294ef230e0e2c86b8f9b0ed6212403186b30ce638eaa77c84926b7461c1c58e889f3718a48bc49e58aea0e84546876b13ca34844248575287a3a22515c3a125c527962ba88491f364a9c4f28e890c3a03f451549e5874227927cdd35b0aea0e843b58f9b25c718bc8c34f9b9092210c45e92e31f354d6e2ba943d26b515ee2bd8d6ea6b715d483288430aea4ff43b58f6b1f372fac5ee8be7264251c45d445759f36) (ReplayFast.packedGroup 6 0x326e06b8cf70e5612bc25388f3a40601ba39fc72d0d96085c06d85b90d1a47ec429456d84124f322b1cde511e62ffa1b3c5410f7106a60d48ac084bf021c87d41a997de21c40d494c9219a405c0ba8f3083531d14438825f17de2c8c3ab8b9b06ce15b480b8f15098e35bc7fa873f1a960b7c02481a9193651742ed856303a604120d4c4c70e7e35bc16f8d4b1afa1e140838e550e5a1cac2ed8345063e12840d486868adb2eb49418b3f202e3c542638d6f1fea1cfc6a582df160a3e4c06184a1020a176c8d884b9193617d465c8841297a0f2c5fa425f86ce1d1494183ab17d2553c7a8884117ea21345d691d929860e241be92d3160a097c59f80c329790d9e438874517de55145cd94c90eae2c8c1b38f311a42028493791d90ada487c1c49173090237c43c2936b28d6382c1a55203a9a203321b3cbef2a8a2e6ca64928317d21d5c5918745108221345fa8bcb06ce17743058bd71e4a1a842bf9069167e4504411920286cf1d143ab8b232a9e3fc41b385d70baa49cc0d7926d1e610d9e1b3925f29990d9e04683671bc5553e10482310e5a1e1c0f755458e8a2fa44108bbd18ea389c6b7952f835a497aa88c03d2a1b054c34354c387064762941cb71109e2fa2937c7450eae028439f46f18b2e157c35d85d287c31a0478986ef0de20f82936c7571c222c8a8e8d5510b4946de5ec857f17e13f6e8e38fbf163523b62fd88ec931300944c446a58bce1a920dbc59d036d316e14c8c5a9853030461444eba47213aa4f6c43d13d934161b1952e932f0d3c7ed4829803a20a201fc2eb007d130e1b291d0833321244a44161aa222fea069c2eb03310216069808482af055c042415382a602120adc15b010904160828084819b033404240cb81960212052c0a50109006e00d8160803300640b0410980320422085c01902150ece1d9922d092d0ece1d984c3068a041c9168014898710c404143b3a4da34cc046808f0766130c9418d04876702349368d33109249bc0829195010a07c410a84c90ba620fc425924d292617747b285fd0e8a0ecca6180b7064e0efc03e8bcb175a2c8c5c38b0517de2e6c5fa91a7132e46daa77cbf1164a2e248db8b9ca98701f4a6154db9632196c58a410d821a2df2a61cb8716e22fd41e294bca4df023493754bd97962eb45fa91b9a372469a936d27f01fe1a44218926ca783130c30d85d8a77b2c0c5798aeb1eda2bc29d8c65327612326342911502fe232219ac0d70d0a0cd29d4cbcf16ba2ec45c5865b069e079a9c5cb3317662be40618d2c9c2b3854584512f8d3a15fc8ae86e90cae4c927dbc84f1afd385657a8afd1ff63eda068c84d179e1e843c587751c2a189442780d09c2b22fc5848bf91762196c8978b8b10ae0f5470a512f917e0e1c76b912f27813ab6a108ead17494cbe179932ea66327ec05b88d9138a06cc226532f9d2234f2992cbd91712070458352bd913631f295bcd3f1aca2dda957cb1b23762dfa93dc0d70c5204fa930c6851e19492ea868b78a48b10149124eef9dde2bcc588835d168d48065f88bd516de2c0c5c292bd244a2f228c4d4c316c1453e10781eea2632bc4581927515d544065d78ba316c62bdc5bc922517494116386882f0e213fee57e86a115f535ee6bd8b089eeb2f2458c8bcf15f62d9c5be8d13172135de2398d7708d93bae7328bda9dcf37948c08b309cfb19947d84cbb96ea2ec45848b2716860da465d4e0d9092383470bcfdf20ca22f2706c849202e3fd478a430ba8aa0c2a504ca0916c105660ac80849bdf033c1934ddd84124ada6bfc0d1168535f600a87d5048535de169925698df021ca8b4c25809a459a590c8b31d25043e06b867f0b71037e06c8399009a478408784b5231212bc88780df065112d625a8db8821f4c941cc86291b92067c6f78693021d293606c927a8adf0d5c2b749898c7e18f40b3847918491f0e03b80790f8524863ae8f390cab31ac9de875d1ff618a402a94bd1eea4f6a323c6310ed220f22b7c1fd03cd159e4488832897b35f406444b58732187489a91310e0a3722252cd7f06250d9e26682f4867b00742668ffc85db07c40f3cddd19d9063e3b48fe51ade4dfc448818e819301f45f78bf31042208c5dd8b57019203561c6861d1f3e304406a80dd9dce0bb206ac61d1822133c7cf81af05f903260648bf310462d5c4108bbb00fa2fbc06a80dd03ce1d740c88197020e10ac0ef93a8832f51b4a2a9485032d06460e38421067903765f9882316ae035406e842110422eec0e3807d17de03245d594ef17322c0c2fd81910eba0cf639f84b9032f0d04937419180fa2fbc5f988211776452c4118b570f6e0e040648bab29de2e645ef89a100f60efc1f78bf1248a065c19e40dd960653bc5cc8bf310462d5c03e8bef0f6e2c84021838101aa03245d585fb170a0dbc1b38bd501ba0704047808b047a0b84a09843301ce07c409089071c26350c0c8436797e6208c5ab8821177601f45f787b716420e0406a840301922eaca778b99160617ec36e86151206355c6678745114a2f7c5f8807b077e0cf4a778b9909260dbc02185fb15b629344fa89fb137a24246c3897711b234bc2c2892113110cf60648bab234e400c4268bc881bb2fcc4118b5710422eec03e8bef0f6e2c845818b8506de53bc5cc804301aa03245d585fb17aa070406e8439020e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x89421f87a516d910fe00f821b069a0e5c1c9843b03922dcc08a875d044a102c39784af0c421a5c037440b8c420c7c10b87291e2616fa112c72d0d96085c1079260822b2c3c5af8b6f05e61b745788b45062e28a455b8a7316d635243a5932913ea27dc4fd89bd1b0e383c46c933d1c8a0f642a7843f022a156c2058a69184e010c60b82251b15102e18b8525282104562a78b5f168a2adc539840f0816045221fc40d036a112a21dc21b07262d7c1cb90b3069a007c5a2843b16de00142248b7288772bc45b481c1161e0c5c3ef82f3104a2d941e98b61294228240218fbf136226e44848d8711b204844678d8a8437007c5a2821b2a5620da10dc01f168a086c587952b21ad086e548821b16d22d840af8b6f15e2007c5a283170eae10ec448889b16e62d7c41282f316ca235c3078ccf1a9110ee00f93628437007c5a28ee326f1007e18b838102be2a445b7843b090a050c60585b101b6435c6ab8ccf161e5284844821b1a8a0efc4338b731a9221744fb8b6d1c1e211c4268b7516ce10fc0168fff07fe4cf44e582a7003d086e1c0843b181616c46678d571522057c86b94a1161e240c0a18af1090a2dbc18b81f104360acc1328b671b9210fcaad4dc995222d845b78317005a22945af8b73238e24ac66d90cc843710ec60585b11aae0e04548815f21ae52845878ccf120616cc06d8143090a2dbc18b806f0d8e086c2a084a3068617bc132888116ce2dd421f88a52aca214a21fcaf116c22da4504857f0d423f3421f8fb498170e04548814300962bc421d815f062e0c9c19482b103ba1774310860f0bde302c3b595090a360fcc22c91c298172d845b78b690afe07c41588485161e528410d8fcd095e25f430383eb023226cc7ed8b5e83bb0e04194832705622a4486b8ccf043600742f791db0965050e1c08a911f3618a47ab80d9149a44440268143056247846e480fb00de11940ee88a51ffd10ee21d8629181510ee21d860f2a832d94410955a9ce30e041a18c530356380a2f7c381047617ba21dcaf107022a445b0815f16de0c5c86b8d57199e52842da85bb10ca2dcc6a4885713ee27e470789b50876021411d834311022dd43248b692a8221cc69f4649a6ae3c4c429820b2ab110ee1c08ccf1aae16d4481886516e60c5c0af8d4910ae27d46c38ee915e22a445b090d7161e010ca508b6f0876088c39b84830c9214d434a802d16be1b461b78d8a8877355c48183810686314c44081ab1c06133421d923b0e861bbc36845ef8686314c085c1ab02150c5e7388b652aea55bc5b18621062e17bcab48d569ce355d4ab78b630c420c5c2f7865120322db4ab2847d2476175c35d86bf24be410473855658c42240c3ae87692032422488a8d5711320e0401680850966290c11d85390686314c62b843905b24a1692f87888bdf55bc5b195750c420c5ca6c8b0f005a2d7c6268b6f0ca22cac4518b730bde4e9c5b28b6b20321d748088937095e4ad41f386f12aca315ca368fc198460d2a2f7d56f16c655d418b802d16e618846268b2b16be2dbc9d38b6b0eba4dfcaaf4317aaea2d1418b889926f10c5e5a2956f16c655d43108c4d0ca200ac419883716c21d143b5834d161e0c5c06f914915e255ec5b292850bde16d424280430d2e16e487a80b70ae63f0408f557b8c42452480c869721ea160e29c86f0862f55bc5b195750c4220cc3b58b0f106e0d346358b6b0e8a31345b78651165613c47429115203202dc2428317128630ac7e48b6d0f1a160aabcc7571c8955de3128926aaeb25a45b486572ad955ce3ef824100920f4ca94557183d20862ab7c8a316e6196cab6cb6d2ad721345b34e5b86de010c67d8e5b1ef2471aab4c8992abd0cde12784dd04460cdaab3c84316cd03a607480bb0127169c049811e9e8b18bc4598f44aacb0414083823b0e7a497c5b65563916600aaab0cb2b131e250488384c3090a07c439784f0a557131c95540798be6194c6d289b1135e263c66d895100f1557e4108b74987b0e7c61e555d83e25002186c7751a810a0614082b703de0b44186555baa362dd2aacc28103dd312e3b78c4aaaaf20fc5ba555391963502aa8c6292419553e44b911a9d07335c74155459f7e2d82a95c60f1d05534e1c5916c91c3183ca148f9927fa1df414c8caf11c15336278940086ef1774318861915e22d940e08376a4c718c493154bdaa522dd2967c62910712b7696a8857265208543c58a718eee1cb22b0c597011a158496748c796c22cac5b98c1f13ea01f45b889f9136a25dc1ea86dd0e2e1dac9e68b6f0afe1d2446387bd0e76348425d8b4515ba208c7cd8b7515e2212453880e2a79b2d844fa807d16e2263c36e8717297a2d9c32b93cd1cba2824a038b62a97b2124a698b7525f23be29e6c9f500fa2dc43b589f9136a263c32b8e5d16c63e6c57881c10dca1a743508b6516ea225c66b528383ae0e14238526f846e0d2a936c4cf0ba5480ea958b7492d32db42c1c84116e5154e0cf8fba82e3186469480491fca36b43b484c7059a1bdc6d140799452194c2d2885b02e2168442b852d156e0a846808cc7122218f423c8078893312644b4858280f318fc31e8553029e01e428251fb8d7e03f469a5193847600f2866cd4910ad3cc634d86a71f422d9272ac6ad232537c63b0839b239d35f638e871b03ee122a65cccad0d95) (ReplayFast.packedGroup 6 0x536458785250eba334c530890316be2dcc72d89f725a914965b080e316de2dac3a4801f16c6124c0cd8b452a8201e430a94d9062e456c5b988a51aae1492430c38b1f4d01e65b488a316e655b40718b6f2a362dd45b0801f16c61a8403c46c383362d1400f8b63062e4e040158b2b16d21a7489445ab917e1d74a7383812282508c9cc804900d60fdc2cc8dee8af30e1c658452583362d14071801f16564d9431780d526964324292443f8c323f9426388b3059a0124198c39d230d0c2e76b8d23073a0122173d139135d066e5b6884726f1040689c89af10c1038e3b1810103362d7c1738c4b1c92038c5ba8af110460c2a173c00516e60b9c2248b2a85cf066c1738af106162dac5af8101000a2dcc18b856f22f22c3a185c1010ec645545a242e783362d7c0808c4d01c5066e0808763003e2d8c18b8c631162003c595883d18d62c3c278839f070e2dac5788b45280232444a28b61194e3f9487f8b648203066c00f8101062e18c4578862b16d22d8c3b180e316be318c5958fb1132a251ca4893fd299a2d120cdc01f02020c5c3188af10c562da45b1876301c62d7c6318b2b1f62263c4fa88b1000a2dcc361878b2609040600f8b61020218bc30e8b6503362dac15f8921112e557a15fc8b11cbd066e5b4800516e61d8c00f8b63092631cc4c789f503360e7c630419b800a2dcc18b844925a904060028b73003e2d8c18b8af1009604040e4861516562d9487f8995128e066c9b289d516be4b4c261954b0661066e08081c916560c5c578801f16c618545b290ff131e27d44ca8947000a2dcc0cd8b5f25a6130c42f81f1290d066e080861520423a12080caf116c21774080411b9a3a384a080c0e316be046c4fa801f16c61d8c6318b2b018622c40028b73260a1e2c0cd8991132a30ac4a3810116d62db43e3911d1f722c3a080c76318c62cac00f8b6320420404396419b803e2d8c18b85ab13c212143958b6a8237007c5b1876318c62cac0618317131e25042d589e1090a2dac810872f020355745a240e396d200145b9801f16c611246fe8b2a803f0c5c5148ab714e6007c595843f15e225a45af836506162c3c08d800516e64b4c5348b69038254b44fa89f913f624244da88d91a363b4417380e30bba189437586e516c215e469d819a81c725a45af830b161e10fc578801f16560d9408d8a6916d200145b992d3062e54b44fd88d91a360b9c76889f9136a27d448481c100920afc3ae8a29156e29cc7248b750826302c5b08a0901c6377c2bc810098173564256908710124432534c6211899046e15f8a6916d2046c256905729be3c4a08dc30b161e25a45af8b6f05e60afc3ae8a6916d254d421f8af1003e2cac1b28b7325a60c5c67689fb11b211344fa894113ee2d8472d811b062929a65b7843f0616012458782bf0eba25a45af8af1062e1b746e48b611412231e7df840d9cb626ca185c2bf0eba25a421f840d000a000c5b28825168a48e411b94f90716012c185440d857e1d744b48b5f087e2bc400f8b2b062e2dcc969840d16d20704a9689f913f626d446c8ed1118e2dbc53485dd0c1e1b945b286a70d3a480a534d4d91c9237ca463cb73062e25a45af801f165610345b4952d13f226d415f875d087e2bc47238fbf1c422d82206c2bf0eba103215fca690ed60afc206c62126fe53649b142bf92d2007c6058b7325a629a45958b6b087e2bc45af8365062e28a45398b692a5a27d44fc89fb128226d446c8d1b1da20afc4639239168a316c6f9840d1d7207fc91a8b6f104a3c6c5b28f010d36389a463cb7316d6231c9e68d48981729a4a5a8b65104a2d141c58a690ed62ad4448937923b22d12534c01f09e210fc5878b2b15e225a45af83651816251c5348b7325a60c4a605c9fb1146302a723c96916be10fc57883170c421894aa28b68981725a45af801f16560c5ca968b7294d3046421f8af112d22d7c0028b6f238e2d843b486252aee528c448957316e925a645189690eba29a41ce8fd319aa52f2534ca6916de25a43ae8cc516d210fc578801f062e2c3c0248dc916c252846058a09008615fc1c3874d19aa2dd45b293db10c208ec4d88f9312ee12142704dc98eba189425684fd0a021314aa94cc58c423312605cb4514d225a43ae8b7318162dd444d8e8298172d845b78b690afe10fc5048af1161e010ca50875d003e0c5ca94860f256a0bd425d84df12ea181c66d89b3250e366cab54a6992d21d74458902114d125a64b48b6f0ec622c4a488a6999ae3a124b4c969073a461c7e9860f297925a65b58b0f0e96007c5958b730f1a0c5c467c6d510ad10fe00f83171f3618a421f838d1eae035480e8a91199e2d945b78b610a4a482c0168ca516ea2da45b98f3129064332292cb2b16d62dbc5b28b0f16be1494448955e8a4b4e9c5b9443f9f362c3c00f8b2b062e2d141a8843f20ca2d7c2928b730ade4b4c5b5854f894a07c48414525887e55dc5a2889126f110fe5a2843f24164de221fcb611f362c3c00f8b2b168a0d44314831716be10fc5b4852516e615bc9698823094a33b45b58b7503e227dc3ae8e490e5a383c5b794a11c8d149677c9556887f2d7c5a28f9b161e18a400f8b2b12d20c5c2b7882316d62dd408ac89918d5007e00f811508773e6c10dd49b01bd0456451843b0392086c1c98397069a007c5b981150eba)) (q (ReplayFast.packedGroup 6 0x183c71748199096007a3bfc83b13a913a645a83050b261dfa059c021163d01560598b5500aa514a1b8c6291ab10b1e1d18f5a80ab3bb403e8be90ec6212444b8bc7058e2f4c42580e306e22ceca5d805516020d34776807d17d21d8c0598b5506e22cec631924517050b1e776807d17d21d8c44b8849178e29a40e48fed10962ea459d8bb901c6196c1e592cb1eb635d458040b3858e2ee454a80b30f163bb4274842f0862005460c8763112e40344a640b389d202cc2698eed0f16206460c8763112e253440788110ad61bcca3f8973161d20662748eed111e225c60c42c791b62bc440c8107069608dc39b83450116133c27480b309a63bb460c80d516ca0e1c0ef8b0116762e0c5e98d0306e20704300882f003e21442ea8bc70d360b1a40ccaf111b63bb4611834b103228a2578cb6d11b6133c5b5801508563bb45788bd3195e30625b6c8191dd92dae2148eed15e22f4c6278c1895e33bb403e8be916ca038c1b88b3a947f0d043a149938d761afc00a44979a9a531c082849691b73bb4274807d17d21d8c39d48198ec63062274cc191dda4a9c2748bb9020e03545b28b011676077c5e98371003e10ac1a2834b070e1ce45c185d71bfa183c5d444e990323bb225bceed115e306224bc741047a46c2059cc191dda12dc3e58b970b1a13143c580b3092e1d945b288db11622a3459d8bd317062c040248dfd291a13fa25bcb9709d22ee47768765096e13044c948db947e2bc402444b7972e236c25b4b6982b60ef2578c8af1ea9236e5468c18896f2e5c25b8c1909d22ee45e98eed16ca2cec1b8801f1042212c5f644b7892e0124776878b0b262bc403e8be911b618ac4578a69002a44340d18971096d2bc67768497009230642c9862b115e29a48868c470e15264e39d88198f922a52274ceed0eca131c6a584e9020e2bc2274c4c70bae186460c44978f163bb424b838b1831125e11b92110eca3a3c66f81ab002a4a9c1698233298213a440943719dda1d8c4c98b8310320c4436e8b691602125c40c899317062da45808eed116221541b883cb17da20845dc8cd722fe2ea25b4ceed11624bd45dc8a9516cf0e7c8ef499390aa20641b88b1f0796264c5e386572a3e12924c9ceed10922fb4410882317722d545b3876313252d9e5d48dfd01aa2c024c9c85517da20644118b5510422ee41b883cb0c1e20e41c68b01209e40d44ae8651128247b240cceed07561df45b38bed10422ee440c8b8313262f1c4f2860f246e238240ccb6717da20845dc8eed0efa1e2c18288b1001e4bd440c8cd70bba15cc5d485750cca2f1c350906896cf3bb45b393fd17052d9e4248bc71dda264c5dc88252a9e2d524c9cb6713260d9458049939dda1df41d58993172e2d9c580860122c62ea43078e4910722fb41c588e096cf50a477649938cae0f2c1d5861927f6264c5d480c3145a2c024c9ceed246a48e44708bec892f3bb444b8bd310aa21245e3865716760f2c1b8878b0ec61f2440788110e761cf4168855f002a125c5dc8993104a2ea45aa9235161f524468144978f9247ac24b8b0f1a052d961c0815e96c71a0472b4b61818647425afc3871ad92c3e213880c95e34a9ca638104945313344b4c4cf020e5224082493f8bae174c07e84b8924f13342678c9e86e30dc460c48f58c5a3b921b8c371069a057c77b4371963e0dc41a68ef716760dac2788be88b57107c210801486e32c7c1a68ef717060dc41b18be902be2cea292c0d90c523d5c8f088af225913c64588f5a883722d41f5846d08d60754181806e834b1b0444740b38eca1634407401b87be33bc1bd841b1ada0d0c00c83bd05ae07b415288f48033006c0d28018803702cc0d2801a86ef2d2c8b28b4e862f2ea48b28bc68493182c936419b8a7e12ca03ccab90685007e03c876903362d140718317049214945b98d4910ae27e44da893f16ce007c5b489270b561d3441c837716bd007e00f852516e60c5c12480e31a92215c4fa894103362d1403c8a8d15e21da45b1862b005622cc74e890316be2cac27884c2927f007c2928b73062e09240718d4910ae27d40cd8b4500f22a34578876916c62124493862b005622cc74e890325562d7cab08b64924f2dd429280e303362d1449380788a4b01e436185252acd1b0e452802a8a4b2da429285ab803e2d8c0cd8b4500f22a34578863904920d341c0838b165613c476480c3193914965b4863903362d1403c8a8d15e21da441c883523ae18644488b5f1e52092403c876903362d14071801f16c60c5c08885f703822b543728b2b13620e040b885ef131e529449f85a4849301e40cd8b4501c6007c5b18317117e2bc429286c3112222944538b7516d216ac5af8b2b12d209245b3496990861492361c52500f2066c5a288bf15e21da47f28c8f16ca2d7c42186c316cd149603c852516ea25a4504c899005525a603c876903362d142928b750e9a2d7c4248b6716e622fc578801f16c62da42fb896912062cac4f0c0c3237925a603c876903362d142928b750e9a2d7c4248b6716e6007c5b183170c320ddc1738b648a4b01e40cd8b4501c621c4292892791461864a9448a38ed2373c493452596e601e40cd8b45117e2bc43b4801f16c60c5c3158a7d120643241a68b2b25a6540203cc19b168a038c5b7801f16c60c5c5b0954101aa2bc42fd80790c2a) (ReplayFast.packedGroup 6 0x1a044e290bd2475076606b9497022a07644278bed01aa1ebc0ec45839fce347c2d444518cb6456a0ecc01f0c2a035c2e288a5283a2c8425e81150ed603540ec837997f22e2c5f28b5d1ee62c9a0ecc0d7283a035430a85c51642553406a88a5003e1d1425e882316a62d245ad8b4b08ae1e342499206824b0bcc94a40d79642185406b8125114a4ed441b913d069a07641bc8845286e007caa683c110462c345a98b4b1b3e2d221bcc615114a20dc1a6913d164204545f28b9f16862c9c5d88115171621149a1801e83b3229430a88930d0604cc38a8583203104960928b210ed6045409280d701aa1d1425e93e903b2208c5a98929168d076608a80d701aa4fa425e8b8b17ca2d0c094d3a7164d049608a8a6127264fa408a86150222035c6698a6110724e4ca0b812503b204a44d095391046302c5a341d9909e3bda092c34d097a044400f8df327d24b4c09290430f1a04a65f28823154104964fa89fb128223646c8882328dd035e25e8615022a50ec3ae8cd314c220cc9c983e70bda133c2cb812501ae19443778f130baa03f4873801529a2083411c878b25ce384c00f87bd02523fe40ec9295164d07666f98d0527d104a65978b2d16162d043ab912281af298408a8615107217b41f384cf069a4e4c6698e57025202dc06b80cd0d7e1c94a68820d0f164b9c9ea8f2727d104963ae8615107250ec2f683e7099e165c092883314c2334c0268115294e30dc53a820d03d20c3c70981d918ae51b4171885302521bec2e8813f23e23abc0c283bc825318542ea81292089076661b820d23fa31ec2ea8ad90e561af4171942c824b18543598d470252049482290b909e631eca1f411583b2114408a41d988a2226443881d90f7a0de48a4937f106e1d141cb88471096072441f85ad1dee266c00f951d17cd16b644c837908a220fc6ab85ad19c51b460378f130e1614e42da46c1811a492235ec2e11ca516b62d687691fd916b644c845103b23fb42d686bd0fb61f6465f91d3002916b635e87d10f9e200400a8713033e17520ecc4511132212c1bc9149187e355c50485ad0d7a07240ec45ad86f222642288d570b131b0425444578f1a22520ecc88f07ca07621bcc8470b12114444c837908ae31343688c7d107e2cec5f585ad17cd1c464f38b768da30de42544457908e114444c8acd106d0de619786d106f2211c5dc8899005611446268837197e1af4a3c93c708ad1b462e086c1908e4b122d6d3a7170516264238bdc88a320fc42386211752226441886d1084a1b0421380150b5a0e4c2118c35108e072477b8d490c5654244d086150c5e373c05b832706520efc22883eb03e21624388865119c6217c4fa89bd1b31373e4238beb186a1774423862b113216b4a848849178e37844c789f5132230ac41886d10726108c0e48ef71a92268432d885f077e0c940f88d99a8c23662368c5ad039218ac44c9509186a211c6e786150c4218bc2ee88491bbe0e042f780af1532314c05b822317062f1c77b89a1003e3b245d78b8d15ee2eac58a80431c5e24ac3684ec99bc2263c4fa8beb1bde007a6efc8990c2a18bc41884031b9e211c2d681c92a1230d47778b831dee007c67183c517ce38bc58f895b1f1930d62d681c9108e373c418862b0c42185444c91e30eba20fc1c083931bbe0f94a3683d10b2e45cc0d08c35208916b642388310c5618bc3108615113216b42178431002a1f64658930723c60cec70945ad908e16b2114c75d0f9208a47b2825522e61cba2cbccb50b2d3a161b78f8c9c5f336c9854def8cb633f26e7c615108e2ee44188847085a4f3a418c84b1c5e373c00f8d49108e188431785dd113221246f78831156a391a6b6d35f15da0d74594483190aa007c2ee8849069a20c474288251ad93ace5858b19162a458c5754e85909209047234e83a7b63a0c047808b047252a4a79847d1f253a0e7bb93da9bdf38bc6e7801f108e188431785dd109237bc1c58e469cff2e445978b8d22c62bd20d2cd9d034937be44c8835068648b46f74e47978e2ea45808b3b163e38ee1b491629c5f3524423862f0c42185444c882516aa54249c0838119fe17bc3ae80ae9bdf1cd40d24c078cb6301a6efd50918da3e1a6e7c83f1e8535d657d80c3174535b65ad8aef169e2d2c58691631ab62ca26a4c847216d2cae5958d21909e2cea0fdcb39167a1e341d581fb11463484411952483f72ce44fa898f03f6177403e8b3f0c1e186430a8b31165e477459b41fb83f6228e03e8b3e83f750dc4fd88d907562cf458580d515da07ec86492d3165a37dc73f41fb93f226d44fb8e0f13ea26f459c8b3d16161d2c3c68871155e29ac5108b3711462cbc38e8d3f03f634ee3e087bf10e6416a690c0d516721e3400f90431dc20e1c3288d1b166e195c7738b351c76183c36291970b5648aa68dc615219128ee64f801f10e2018479d91710f1a379441089f514762c5a658c76b1a41327e43880c8993b1a6c91d4c619a86336c38d8857188f1214aa14c19915e188441e45258a4a2d52605c11107420e6458691f51d651496314838d233220e483a877d009a149459d8b8300aa2f74314838d10721d148fa8b1e96e72e545898b7723ea2cba5b7c851003d2db64818efa96d7439c88b4aa98d7e2aa2587c37f221d2bc68af885a952b09949ab40638efa5464a14806291b7))) (q (q (ReplayFast.packedGroup 6 0x27d40b6863f0c7a1b8472a885b10ae45a42a487e30542340443d8911198e105c2828009029d1c163828af7230a2eac58a8dc50eae494a382c5a11322325430389af1c2a1c14593905117e51c163508fb501911bc62b4861d0c2a186470a85dd0df62c645e48b910eae15fc3788e4b1f991bc630a86191722215430790f7090a15a43ae872b0f16215c2ee86190c2a183c2b486fb13ea263c4fc89b51b8a187470a8705070221542d285a1016e121430286f1117a478a38acfcf173d1c46350863d1b363ed429584790a923d1a382c4bd1f622d0c59a8b2f0afe366a37dc61517a61c1430a8bd31636187457e860f174a177437d8b37185e213c1b490eb003d1bee307861517aa1bec5e985c10f1a31943c588550c32213c1c0875d21ba1cac73a821721fa06448768cff0ee2041c94246fb8c2a183c5d2856910aa187430c85dd10ae27d44c78bd3109a2f0c69686fb228a30bc45e91e48e0b21345e146fb90ae27d44c78ba51a5a16848a280b7185e121430286f18eba1cac1f68cac8ad3183c30a86f1239509461c38251011a041c9794251870e330412885ab24560052128c38710a2023c36284cf0bb6465492b8251147e15a432780b118be0fb43024251870e214490782510eba532c81f46f18c2a183c42682c48aeb4e5442685748db30efc30246938eda0fca156c423070a075c941846d055a491c1a1468387de35dc192464990920322301cb0117a62e5c59d916f1f7d09e6194821718720c9a003c0c7000e09e22d6cfcd0a7b137c24284bb1dd20f842dd4477862221c40d88823168e1edc58881fd01aa01246fb8af3000a1d8c5c4853d115e2dfc4558b790c1e42742a08b770ea2010c23b822321b62e0a2a0cc75098e13fc19f88030e8114f67f28cd70e2114ee16d8db71025141e7c9872f0e5607a43fd8e12896f1ef43f48f370e850fd634483f50d12085c1958689042e1a3467b85b30e61117e5868b4923422d1a21ac8cd0c3603f429e85d286c33104681431d8c3a31ac43f85d4856f1d74509927b2a7a033213fc8a307462ca4596940b16160d8459993d315da2cb413f8b2f0086212408a94bb166a2cdc59e81c10c020bcc3ab82b70c1e2cc43299009136226e44848d8711b204846c5833324450adea5d8b3d022a2cdc4248b35199e20dc59c889116821e3432b88d684ff1da441c8619289d09f6109826c8263076430a8019026209f437786810d0a30ec91d90d1217616ea13ec0190262229445981d90096185408a9019222a02dc81e827d08fa12cc035806d2a8e3b3c2a692bf03be49cc13f876b29b253c411a82991dee09b48e18a0f077a007c77d8bf91ac22d0a13fd01904fa11f488a81d9003212cc035854d257e077c9398131114a045452190891166268413f828182522d0a13fc8a504fe2d040fd8d21003d09fe4598df703be445405b88a5022a09fc15b828127d10ade88a80b72032121418e4281803e0de46b0427f91662294611834b080610a461882d91592007c3c484b71ac109f60ec8019222a04c445288b30c2a04546d185d707c21aec35f8185002a3eec13e82f482532fe45c58be502522fca13ec76b207a02dc6fb90410db21f5ca3583bd17d63bdc13f801e8263076430a827d1b46175c35f828102623eec5b1428184fa368c35f86bb002a185466b8745106e00640ec81151a360e2c14086510d023c4c342868307c216ec24284b3003a410436c821d0f7a1f5c16a8beb1dee1ed45b982b7077e03246d88e6d1d290f8662a854d25390a060ec8615203244546fc871512e21bc213ec615106e0d3466b801903b2045414080b704fa346c1c58aa91bf2133c39b853b002a17441a584030852007c1f0860320310f8632886831592141c77a878d04fd0a0630a90be84fb185441b834d19ae1d1400c81d9022a02dc13e848508fa43c485e8a4300d625c429c876b21ea117c4378281063b0eac4278ef7163e2f7498489c3128e370c5954281803e4fa41408379063a2c9a1bccc9f104652da18ecbf917ca2d745a18e1f17e509f605b8615106e0d3466b801903b204549ab85b51dd21dac2678733099a1a0478986830a9a0e8c28a92bf25a230ec00a83e1003e214c13e87890f160a069f4827f9ac207ec5a1401983b2185408a801919ae20dcabd8d570d023c4c3418131217a133439b85bb010a0c7c96e8648826318546d185d70d7e04967dd9341096616ea00cc61503b200646d185d70d761afc3778015222a3eec1c0823d24561af43a140198c2a04c441c85ed099e006480c911509660c7c04285390bf234c200cc6150bda324c41c834d1206229434b914903b2045433986ef0d023c4c61d84b3003216ec18e831f010a3fcc21b827f003e37cc42982810f160c3caa692e5024a208c5ad8e6923650c3e1bc8bf28263229430a869703b2045418781310b764d5c2da8c3b003215045548249099a1cdc00a8435010a10a43244541a6ae185434b8c3b00323fcc21b84359e26229408a84cd0e6e021413f8648861f1d1445286152292076408a8485217a11f403686810a72150488a8a95010a16b435d86bf0ba2504c3b58737061e10d44278f0f1dee07c428387211386046477d8115173e35ec59345078a0e2c7221ac43505c6214a2d6c6150d2e452461d91af2265076630a80d70b8a0e64a0e81d9226a1a4c06c87050dde) (ReplayFast.packedGroup 6 0x19a4a1847d190e21b7418b9537177252949e7425196021b9c5c183170fa2012c666839304a22c7c22c8efa8fa30c5c3738b83072620e4388c61920a90946120831716021b9c5c18393107217742068beb15ae292454987bf0f822e5c7be875700861c44303897713a20bbc4d9905b1b361a9c5e38bb919aa0942177c75705de1e4469e4251972e1b742068beb175218cc52f825117b91c467be8b97062e2c043738b83072620e42ee87bd1d56137a373c6dd081a21c418b843d117a1b9c59d93811df51b9e3738b1f10e2103436e843d117a2fac9d393e11bfa2f744ae895f175231ac6338d8712ee383c2ee8b971efa03aa373c871081a1b7421e88bd062e09043da8834881b1ef477d8cb1062e210c37387112a6a2f4c3e88bc70d42012420683d320a9103658f8b0117a62e0c5cb940d0c022f74206940e8fa30c5c38892cf071a3bea388d0550e221f3e06a8efa8e23210c5e38ba90dce2e0c5808711114a2f4c99c86a10ca617dc37289b911b2211477d928d0f6e488c58f471196022ea438890548f6b208c5664711862e20cc2ee86e71706210c5e386151fca2f4c5cb86a10ca60b045ee8003118e2c7a373c843178e0c5c3de88a723ae31246478cf3069a0e7c59d8b55163e2c043738ba9279e2ee4669843f17a633c400b8bdd03e226da373c317114e323c5aa8cd725890c5e3739055062e1b9c3da8b830e22183c81b8efa8f6b1c44373875d17ba1da43b5882310e620845aa8bb902620354a0647118e222ea20aacd43192a055438f47118dce21c43ae8bdd0ed21dac18b884310460324439882117722f1c58f8b9716aa0354580802105822cec5e9838119451bee329917c8dcf2fb441f831686e728dc341842119810c5e3ae831710922f7477b87b50ed21dac3a28beb17da0dcc5e98a9517521b9c58081d920a91b9e428801f172e124c4248bed163e010c2fd8821177218543598da3097613744ba8d431c5e45249844373862e21245f6875d17ba2fac3b58769172e1ed41328ef70e8a1b741b986512396406482a437397ce21245f6885713f226d41b98b0110e63ed21b9cbe714be2ea442b89f5137a2c7c1b98dbd16750c5e3ae8ef70ed61da418b8be717d62f745cb8b1f0df62c04373811524163bfc5e993cb17511b9e1cf8be717ba2f1c58f8b97009a2fb43888bd31dfe3df442b86a113ea27e44c78941136a39748ae8d9b0dce2ea45dc85dd0366035425a814716aa2cec05b83511b851c465f38bdd163e2e5c01192e117522cec32d8c128df72f9c5ee8bc7172e1c4459d83691dba007c4258bed0f5e2f4c3e78c130df51f3e32d86fa8e232f9c5e38b970e222fb43d78bd3229645243108ba90cb651c23d7c65710ae1a847d989f88e232f1c08a86991dfe2f4c42b89f513f2263c4da8e5d22ba2ea43078bb88de304545f646d98c42452218bc75d0ed21d1436c811517ba3bdc5f58bed0e221bc418b471193ea26f438d811517da2e5c24986fb97521bc6410813117711b663ae8ef70ed61da43a28be717d62f745cb8b1f178e2e0c5e9932f04591a3e5be8657171115461cc862923c254c224dc6151b46175c35f9340867b1d7419e448f879634da128c141109215a430e875d2a4617749598843299609440b6949f287e50b442b864f13ea46b44bb8be709762f4c77d8b09173e2c9c2bf804320dd09463ae8141067a15a430e95232566210ca658851090a31ec32780b117ce123c1288bd2891f007c42d8e67077e41dc94742518c3a177495989f512ee123a0a0c8490ad218742ee92b310c21bec128814113ea25dc24d42518ad20024307814113ea25dc30a86fb10aa187430c85dd17ce15443ae95230eba21440b694cb287e4f9ca1682510c9e3e4c62f8e811cee47a2128c75d0702094473a455197ba50cc247449b890a0324247cb1f1efa2e5c8248b008283183c428801f0c2a215430e861910b6215c1df878b109a399c9478ef704a218143ae90f10e55002630780091746123c0a08bc713621bc2247c0090c1e2e8c4fc89b50de22f1a0a0c5dd00122f2430c8b9116321d5c37d857f0c3a2bec021897709c2121430a88550c1e43dc2b4848e80131bec2b4860f0c2a187430c85dd00121c14242814116123fec4ab8b0315ee369457f89af19b6123e42b878b02db1d7439541418192177430786190c3a18542b486fb00121c14242857f02da2ec49a8848f0926050434d849b136227d43758fcf10b6215c0d98387077e1e2c398872b105635da24dcb270eae010c3078bb10afe18742ee898f1b0e25dc88491a309be2d0c05b84bb070234cc302832903e2176c8e381051716120c3ae83ed288105067da89b1135e263c4bb8cdb12a2216c42b82a1028105b62bf86a11b3626c44d7898f12ee336c4a8885b10ae08b4150878f02830efc014863f0c7a05a423c81411586126a0a0c57f2212468c05b8605155e2c2c02d80430eae260c26f85510a09002642a868f173205045cf8b13171a2bd4004816d136226bc4c78cdb2212468c42d8b2f0a8b02dc36c416d865e1b940b681c11efd05b637281c116ee1b842b9848502da263c88491a3165e02dc3028329077e0fac0f891a713de23dc31e85030a8a1e2c0b689bd0e221d2c38e416d934e27d4116871080131c1453d8b99028228c455f8b9f171a2bd42d0898b192a263c64688f7135e)) (q (ReplayFast.packedGroup 6 0x153c33cc65120ad153e1ea834f0a9d15c65f688bf1df504b6263902728ba04b4a4293c088e722cc4f141db98ce076c9f788bc88d70e5c76a41db98ce2a0445e839d0092372209bc775095a335409b919a8343229c1c983ef08d611cc0d08a0b03b50b5665883f305aa52e2277c7e913ad136e3f48960862f12140b6424381ca1bc40a7c14f081a2ee20a7c7cf062e053c12193cf085b3f84a2c42c3870e40aca3284c10b5648ac1a1834523260052133c3870dc215cc8159465097616ac7a985c88487039480084db0486053c20680e5062e2fb45c1884b1136094400f957702c23f7c7234243963e4f3c21e84db10aa053c07283170486212445e957710664e04318939e8487136c21e8855029e1034072831704863ca478888bd2aee20cc9c086310cf1090e26d8be7087a21540a783170f7a2a340248243085a10bc2188015242a131413382c31dee0cec5488835263e183444389f72a2a15c2121c14f0f7a0c5c54684db17ce10f442a884b0e761cf46ce8243003e130411d803d078a33fc44c88791e3a27d44fd894111b22f4c7c184ee9133136c00f840d14b6391a26dc4db17d5224e9c28b4290f3189403f486f971e2efc5d08e3f176d053e2068bb9029e4f3a418cb8f15f2258c5bd414f8f9e20fc18b840d10621f3c4248be717a63b146048b9717522f1c5f58bb91c7e053c8ae4831972e2f4c18b87e510de20c4580486f8d6a2e0a418c7bd19622c7c5f386010afe0c5c3de804306de197a3f4c36f00861d5c0e086010afe345c63489b502463f347df80b71a49197e3ab873b0e7a12ec111865e8fcb0e3496747d191364fe48ef46b5881a48c418b87e4881b039418b840d0fd221bc2068831073e0c5c21f87d1073a0e4c07290011d5a2fb441f884b0d6a391c00f486f881a20c41cf8317070e10fc1ce83930fa2039408a8cc517ba2e7c5848bb116ba2d0c6488b2690630c5c20687e581ca1f92400c39f01e11f4618b840d01ca1f443f4ccd711362fb23e8c7bd062e103439e80e50fa21f968ef8bec8fa30e4c68e440d97ce039418b87bd081a33543e89039199e03c42ee86150fca210c41f8003179e2e2c5d88b9f17a62c245938653118d1f9620687d1199e18542ee831701e21ef481c804b23c633545f388bd10923b1442587e517b22e245838dff173a26c4463898f164a3ef46af91188fcb0c5c3de840d0fa2478c6678615117a212c66a88491d8a03c481c8be71cce1f864fc89b517062e5c5e98fbf16011f4618b840d19aa20d441c86150c321f3c448948e8f9f03945f647b5992a263c4d789f510ae37fa373c6cd20c1197e26f864398e2362a301c8bd18d510365f380e5062e2fb45c18849022a103406a83a10732187458f8b3b0ace2fac77f884b266e3412206cbe701ca2fb408a83170c8610344248b830f7a3bfc6b786028c872c045f380e517da04545e98b8307020e5c58f82f30c86423442593368c872c040728bed022a2f4c4248bc717062f9c3de895b12c2336c4da84db17d63bfc1168fbf17ba40e45cb44db81ca31e2206c83f17d50f6e77f8cec84a30e4c8ef40e597ce41543e780e4829f0b9c5ee40e5862e03945e9814f1df6240c30a9054829f053c5d480e517a62c042068beb0f7e1f0418b8b3b04a2196c5e38851003e4aec1ed8b83116621c4669936e87b7030c1b28ceb1ac235444ad83da84a3053c5d48b011676030c2068beb04a20da426d8b8307aa4fea26dcb3b04a2053c5d480e517a62c042068beb062e22cc26d883d18d60e1c77b8bdd16aa215c0fe89f51282500226dc0e517a622cc18b861527e62ee2128c14f17522c040728bd3081a2fac18b8b1f0f6a38b45c188b31076478c41e8bdd0c2a51c20a7c0e517a60c5c31088390f6a1efc3e08a9315ae10345f58b01062e03945e98cc51706188441c834d09b62cec1288a4b13f623640da88e9122a0f544fa894121c627bc47b82f31a0a41741ec928d10f2053c428863f178d136e18b80e517a618845b64251862e03945e986211072094415dc3811df5094618b80e517a6188441c834d198a2e0c580840d17d62b5c5248a930f7e1f0459d83d504a227d44fd894111b20f6c26d8bc70cbe06d43309431182e0bc4207916b159906d620981b50575136e32180b71ac22dba1edc7e50f1e1e4453c83d9036a50c2128c40d17d60f5418b87bd183e400c3c587e30fc23d94843816d0976384c3968b97090a09540f88b1f238e010c26d40e5960210345f586dd04a22cec1ed89b1135e263c4bb8cdb01ca1b9c42b8de516de3bfa373c40d17d61ef43c580550fc61f840b68f65210e121425d906d172d03965f5932101ca214494343db881a2fac1288b3b16021b743df87c10fa22ea499085f70186395437387b716aa0d4c9fd87e907ba0f6c3c794308dcf0c5c3de840d17d62c043e88ba90bee094459d86dd10422ee4a6380c30dce2e0c58f83690fd2015418589b71c2607a4a5347e99a5a35845b78bc68fa3094459d8b010dba10345f58a4915261f043e88b1f00920da43f48ef717ba1d2c0fe8edd1baa007c1ee83db10022e5c1e98bb90d4e17ac9c188511dfd200656b8a49152634ea3f4cb3b163e0da42068beb0dba2b5c5248a930f7e1f043de8f651b9212ec7098b971efa088c30087570086137c4ba897d19b6046475d9093049e416c3f286ad10ae) (ReplayFast.packedGroup 6 0x42145e784f10e0912de0748023164e12dc0028bf917b62ec40699334896f2c245c58b9f17e62fb4420847585e61d5c5ed860117f23bac46b878d17ca1d7446343ffa34e15148d140ed816e1812074cb27173e2c24021802317b6180430780e901da175c91d80e70d360ffc5c581c1061e24244d88475000a3624372447597b6244c5f943ffa4761a6c30785d7020e008c5ed8b9f0c0231f41c39199114e2fcc5f68bf90afe497c6678d4d20822f94082931b0f1a4694848430f83820dbc09040ed81d203b424284bb0c1e2c9c5cf8b0900462f6c30084cf061e00147188b650ec62e2c5a18a290382175434d8bf917b60f441a5823d232e46946ec430f973e010c5ed860117e62fb43ab884d09ba2f3c420860717f246944d984750e2a2f941c38cce81db12ec3078b27173e2c24021802317b6180480c8ee901da2fcc5f6884d179e21045fc87570d2a11d42a188a281db183c2dd80b7203219440748b27173e2c24021802317b6180400284b116ca2fe45c58df716860704091901519d9038e42780e281d303a438b860f004631ac66780ed17da21044948393117903b666780a301d903a630780e9061e48ec2eb81ad1f764952187c0e9164e28445f28b0916ba0d745cf804300462f6c30084bb061e0ffc80c868b0cf62fe45e7847517e612c45c5856f08922d0a258c60f1c6111d62bf8e2904590ffe25d860f17b62e7c5848601090a14fc26e8e5712fa181c05b88f11366047c09180e7038217545c5869b1c623ed45f9430f97da213442091a481d30494074865121764062092c60f2476175c0d6812481d32c9c5088b0916ba0d743078b9f0086008c5ed8601097603a45f9857f09be25f430388f11366133425985bb016e047c07385d50d363ed2074c60f01a203a4076ce31074503a6307909c81a300142248bf88047008c5f98a6900462fcc4578d59164e03445cf862f1612010c30a8bc10bba2ec40118bf3000a2fe45738a5915461d8c0698b4328be030c1b493db096e3e444ca898f090a23c44a389f501d2024c0768b5d292208ec5c594a707aa1614261847503e2404c7e5866d0f16217a011c0d1173e2c9c5f6802317ca21045fc83ff11662e2c25885dd0c2a1884317882b17622c2472d8991096e1e943958485061e168225bcbc116864f6c88384851f2112c61ff88b317162fb40118be510822fe40688b9f164e1d5c25b801d119a2d0c4ab89630f161e8c3ae84b11f2246ec3de8e1292c7255c46684b7003a2fb40118be501a21d740b6872d18f643f42588a7503d21e2465a93db28aa1f5c698495797da008c466892997ca1d747db48cd896e008c5f287a5041e423a25bc3ff17da008c5f284b70f4a24a442688cc925306241128725105a085c13c8731094e0212466cbcf17da008c5f28841096e2fe45d8865b0eba2ec43d283ff0fbe008c5f280d1173e2c9c481872b0e5a12140f88129161235ec2fd898d12551e961ff88b317162fb40118be510822fe40688b9f164e1e2c656884d0eba525c0c48bcf16122ec42fd865b1cb6456225bcb2707fe22cc5c582f317da008c5f2884117f203445cf875716860f5425b878b195a1e943ae9261294e3e4c74a847d0f7a1cea25bcbed00462f9442083ff164e22cc5c582f316860d8c25b88cd109e2fe44598b8b16860f54494872d27c620b45e7895719da4cc49fd49578ca2196c5d884a7019a16e2494c1f10e4e490c9c98df2919b008c451c16d17c912de5848bed109e12da443cbb110a2030c2fd91b9179d12de5f6884117f20ffc4598b8b16862c9c1b180d1173e007c25b8bb1018617ec87581dc896f2fb40118be50eba35fa1ffc02317ca0ffc3108c6a87ff008c5f283ff0c2a31aa1ffc0d107fe008c5f284b717163a245e08b9f17622c242fd8b270eba4e049ed8e5b16863e444c88485220d12de0118be5216a511a1ffc7df01a207649a58e8880472fb40118ae0866f4ed4094c1d91d11008e0688b9f0f1a1c5c5f6953900462ec40948bc11b9a0c3e32d81dd909a2f3a094c7df01a2076406893511762007c5cf8b270eae2c2465d80430bf6452c5c582f3112a49d41b789f50f7a361c4bb8336804754e400f80d10fbe2e7c59387570f1a215438b8bed0c4212dc242908900462e2c094830f078a49d45a1838120461ef40f8814303ba0c9406d8fff07fe0a9c4e58788896f4d5c3109539003e03443ef8b9f164e1d5c3c688550e2e2fb40118b8b02520c3c44a927516860e046ab89f513ee1ef46c38e0f028635ecabc8b090b6a07c41b780431e261a0419289cb096e3874153878880471884a9c801f164e4524864802316864d7c76e40d18c56221c0688c6a910f541c31587692946221c45185790251228e44395070c561da4a5181291ed6226621f8e88910f541c31587691686526c0b889031d110346593950717e622cc5c582f317da18ac3b494a317f2333c1a680d11686240c5ae88870f163c7c449c84f003d221e3b4872d041e1f3e7fe84c71d1103464598b8b17da18ac3b494a317f21f3c45f80d11612390c186872d090a2ec40f884c3128a329c959910717811f3e315876929462fe44598b8b07aa333c1a68b272a0e2fcc1798b5d2a72007c6f98f1f1bce490a378c631189645d431887751c922e2c44987751c922f6c002834f07aa2fb49ee8f6f095a07c473284a48a9f)))) (q (q (q (ReplayFast.packedGroup 6 0x8c0688775025a3bea133c77501a204b40718eef0046213c6f98267041e1cb43c5884d10462d5c5ad8b47161a39a4338837684cf1dd406887cf025b4e04995890281c722fc0688e890ae21dd417e88bd20c6131c8fd87d50539034642280e90eea210407180d1114e323c1858e8881a3034400f884101c6012407480231042348c9d540e98eea2852071c8bf0eea3a24096907a81a31dd4420802301a21cb44318711106503463ba87b3284601ac06884a10e561dd49c2804910c628342cc40d18eea1ecc107942307ee4e140678605142a3a240248d228183378ca86402397da210406080e30eea03445f682670e5a07c401180e9164e2fe4775830d168611d458483690256224a23acbed01d22fe43ba872d03e222fc70693ef27510c36071949b0046038c06080d117da03a45d88bdb161217dc3ba82670e561284255872d042e01bc10780cf17f23bac24285a1131e27d442d83bf20ee181445e944705fb186463542678046038c06080d117da03a45d8877517b61e2c3d0884d1c2e2fe477580491612297469185f713ea27e45e08f29131e01644da8e7d19864efc5a184852702099c45e40e98eea076c3d08d4081a3030406880a31685034606080e301a22e2c810923f288d03460028bf90182038c269802307aa03447758ced13ea3b3458486f127bd03460028bf901a2153c5ae40d1950212b463386250eea48f42808809061903065f680e9004603440028bf901822d0c5938b8b06c62f940fe884f003e499409540e997da210407442bfa5663a22140ca8d1d1103a606880c1050103460718769164e2f940608b43004603448ba926325322fcc5fc8eeb0e961e3446740d1964e2f940608b4303fa038c0118bdb16120da4068800514a62fe44558bb081a32c245f6884117e62c9c0608b4306d22f945fc8edd2a72007a060cbe501c6008c5ed8b2715ce2964551876929362c240688bc101d217ac454839318c62fe45488bf30f1a2ec4775874b10ae27d44fb898f1c1e169466180b7018202ec96d81e123ce448439e87bd20e10346a4d80d102e103a607187690046511c5b2853f2701038e0718b43004603a417e82bf08ea0bb61c9815f17da2e7c5f98be5178221041768bf888eb0e4c3ae8ccf17da228c31942bf81c62d0c17e8b0900462e7c5938b8b1f020afc051875d17e62fb423a88a3831232e215fc0231f022fe40718b4305fa2c245938be514220afc2248bf30f1a228a15fcbdb17623bac06993ea81c72c9c5cf82fd1612010c0118bdb01d22f042f3831106d2038c5d8945f01860afc5c581c123a234544218eea857f0afc3d240e397da2b8446b8b2705fa2c241b48311173e010c07489130f16255c4ba897d1aa204640718bf30eae1d749ed872d044634aa4abc2fd1612008c5ed8b9f01d22f042f38b2712ae2fcc3ab857f062e3f324abc76f12ad244e42a88d706222e7c01180e91782244c3b7879b12af3dbc9ee8a75095e1f1c4f58fc69227068c5f940e391ae2c9c17e8b0906d23dbc0f88c4501c5235e59382fd16120da45cf804301d22f040118be5142207f442088d7122624c412682230ec6436a489cb9f01d22f04593802305fa2c245f28a111082235c489804317b6179c63484df0ae6255c3c580e9178220945ae87630f8e52447e388131b3a14ec4b1c30700da27aa4abcb9f164e284417e8b0901d22f040118be51082235c59381fd05fa2c241b48b9f00861d8c86d8223049a24ac6a18dbc922712ec53248d797f20da45f9878d1dba2dbc7e148cd8f1a07f44e0871c91472e7c5ed8b27171613bc7b1468b8fd224c217ec0e905fa3a2232acbdb17623bac45e865527d50bf6074802305fa1a2c3d2882b91624b7a3d2cbb117822e7c5ed8bf317da3e045fc8eeb27d61d7489c89af1b4a2134794468b80462f6c5cf82fd17161a2c5f680e9071a2f042f38b2715c22f6c5cf8bf30afe1d5c5c58bb110aa199445e91e317ca4d443c6898d29311a2e011800517f23bac3b18b6516860f5434589f510b51a2e5a180e9173e008c4c784e5198612147c893da85fb0e3480e80231eae0bf429fcf8111790bf67ab87e50c5203a45e08b9f004622c481b8bf317da2fe43ae8be505db1e340d1c84d1f8504ce06c827881d30134074861d05da2ec40998dc11b963e7c0d1856b05f904ce09982b79f022fe2099c04d01d20bb45d884b516862c9c5ae83510c3a04cc5c5839f1cd6333c5f98bed17ca3b744494133809a03a41768bb1096a2d0c5ae8b2706a2008c1ea953902662f9450881fd1512311c7ea4133887a37cc42a861d19a21d74635833d117a4ad417a89270a7e194472b8133056d14fe1ea856f23162bc2176cf810b3a1a2c5c58b2701d2008c06a8b5d06ae14fc7758bf90eba0cf4a0e8c3705da2d0a345c53f01d20e7c30e8cce8a7f2c9c508859d00463e04775935117ca2f6c5cf85f301d203549f58df5224a2d0a25bc4e513e903a67c080e9096e008c29f8b5d17622c240618b2706ba3bac5fc95390add12de25b8b430d161c161c984f08d1703a45a19085179e12dc1c9853f00463bac5fc8bb117b62e7c584860117da1c149f584851a660cf40b6867b8f4632b41f580cf20ed14fe0748bf9096e0e1c29f9351204242142c2c009199d15be00f854587964fea29fc4b7070e03a40118eeb17f22f6c5cf8b090c02) (ReplayFast.packedGroup 6 0x336c1e580c725622f5464186491791031e66d88550796216c013830716fe031c347430799b60f2c015830719060de45e2884d20050de664f802b0796354466d885510e237943c5875d0e5a07c4189834d19a20c6401281db10b619ac641852f0b3a038c48790932132239449a88fb000e0da41a9837916aa529458f43798eba05b4253921f10e23a2411b884d16310c1e66d8de50f1635441e58bd10eba1cb494c81f115fa0c4c1b4835316361edc5a842d1909a2f4a015c2d10056336c1e5885526c10b46168831111660c1c1bc8ba72ac633cc3ae8c8f19a63a0a1bcc30705a2354466d83110e2e4ac45d587631ed61dfc57b84d106d22c52183c2d119b60de49588d51060e22cc41a876309790de616888b30056354418391e319b60f2c24087630ed62c748398de51e762bfc8df8378890322cc8f183cb1ed620f457f862b091e50d4839804b16a607c48728b1c860f0f2c1a6839d073e0e1c622831509a207c40618aff0eba1cbcab1853085a300ac01380c7909a2e0a015c02719b62154015810d1b2500ae66d80c71aa20f2c45982d11e8a12041a6839d070e31140f884d1060e1d74397802b0a6330dc00e946689a30f2c18a8c4506222a947d792fa8903336c16888b30796478c18392b11eb6327a183ccdb234e2e9a168c8b31aa2336c168839f1ed6478c3b18bc525622f22168cba307962bec6ba9073062a2c641a68ab4818f215403bcec51b25009e4878cdb183e1024676878b17fe09d401380770e2e031c02a416b907216e41a68eb0818f10f442a83ab0ec61f1c86d8fc70f12213424089eb0aca01b43ce853105a2203c18388af25f2096c76288e11522134203bc0270fbe336c676890f0812168c0b58c1f0a5e0a540718d5100ee31fc8614077804e336c60f878b19da10f4188834d06c601dc0638b151bee2c743148e2a818f336c6768c1f0f16009c03b8365069e0d343ef890f0812168c0b5852f052a1df42cc80c7259e2d2a063c0f127ae4b3c0638ba68b3339bc3cb407786ca0d3c1a6843d1aa2336c1e588550b3a467403b859915de4f2457e88af1d4516669c88bd110d222fc7d380c7981a53e40b6847d1ed101de1b1843d062237dc58e94451635009e66d8ced121e10242d1816b183e14bc5ff8295087a21c40718d5107960c4401380250152239c4718d01123e24e447c89110b3212f4610807706260d341b18365018e37bc8ce88210bfe536c6c08df725e22c5a2ffc5ff25823a2479e8af90c5e3bf22ffc5691daa2bfc46a8bc480ef07941008ced02d6102464f8f6d204a256403b87c1191a054431d8cdc8b33336c60f8ced0a5e243c20485a302d60a5407183cb1aa22ffc013802511c623e4473891f015202dc328878b10e2167472b80c706ca31140f881e50b323cb48478f3a8b3308041fbc78d0191009e18a831906c6009c0f284bd11ce30841fb40e39aa2336c1e580e3158601f456f859915761bc460f8ced0bfe1e2c3288adb18422b4c33d80b7062a0c641b181f114e22aaa378cae70c8204546b58ace8bff166455d80e3158601f456f80971aa2336c1e5885510e233b432885ff15561df433d80b7062a265c1a6836515663064553862929a519ee72b867190422b1a2ffc07500e601c4029804f00a23cb41b18ad3188a07c42ff460d801e1df41ce83050c521894a2145ff9ede50c22ccc599016e01f456f80e31586336c2bb8ab301c62b0c03e8adf19b60f2c42d86511cae17c64128ac68b33038c561807d15be354466d83cb062a15dc559835106a62aac7cd8aa68aef0f2c0168acf19062b2c4268ad681c7336c6c9859d1aa20c44332865b159e2b2c424807d15be15dc05b80c3154e18bc2cc8ad318d61d74625943b11664e4c07180d781ae3a222ccc62f1aa2336c188859915562a94796834d06a22aec5599167262215e22ccc76b27223dac25e878d208515de03a807300e2014c04b804f00a20f2c18a8319069a15dc553862f199e50bc0fe8aab0ed61edc7b58ab3132e2aea2bbc369091e2aac3db8ab28a9f2124543453fa7fa008a271c84917f21dcc428856e894315dc34f86e088eb1a8c9d843f7923e08021bbd1a510b62fe2186c0ff069608f41868014864b48ac2f88344861b185c554412d8562061403740b181621da4a4d812d02e23a22058d34d0ed202c2161c1a107de1a0c1928cc10116495a058c393107218c46d580b1053a0b0c3ea8e890b56483a161c393107236ac39d84e309ce0b0c74440b180460a74624839320ca3334024830d06ee1a6c41180ad0bde483c7ca80af0b56114c0588c53098a0c94363860d0bfe193a1bbc02301ca0ddc5008beb19b63bdc9934377804621ec7448403241d0c3614e906514b63bdc7628beb1752215c4fa898f0b4a02dc74485ef25b50c2e3158d0c853b0c342b88049053a0c2a186c30d01a21dd42bd8060861b213417e830d019f1dd41c99399199e033c7fe84c109c619ec72140cf8eea0e4c86e82172736333c0678e430586139c46587d51ec9033e3ba8393273212ac25083eb00de033c302430d85fa1dd40119065061a323c2bd88b314b6213c00f88211e822ccc58b8af91c762eca186c2fd20ca1dd444c42fd8eea15ec17e830ba0aa008a17ec84d04ce0344011884f003e018464f8f21081220847a08b3317662c5c32d8d04853b1dd4813426784ce)) (q (ReplayFast.packedGroup 6 0x22945fc81a317da2fcc310802304a6324c5a1818918423edc5f241898046003c310825310720e2c5ae8c93168607744598b8b114a2fe40d1818913ea250460181f10e5a003c011862104a620e41c581a304bf04c474442538ed6008a0eec00f0c42008c3b588328347003c3108323004506260c48717001e04c4310935b00450626007862117ca2fb465681891251003e01181a3001e07743b594d92a6e511a0ccc76b03310776011876b03462524011400f83462f6c0118005001e07745d8825328123e645a142538346008c12990d71685094e0ee81a300461df40028eeb023a003c5c58bf919da03c44fc89b513ea263c0d180230efa07740cc8bcf023a2ec40028bf917b62f046618d97090a15cc20e8ccf261d07765f680230346003c5c5800517f22f6c42691a504a62c240ee81c116860d9495183d515e2213c6f942539f36008a0eec0230efa068ca8c8903288d068e01181dd0b3a26ec24081dd0c1e008c0d1838b288d068e0118bed29e20774312862903461dac025860f29723a220d1c0230ed60774312860f03462d0c12f82ec8347008c1ce876b03ba1894314804b0c1e0c440d1947709f5068e20a81dd0a7e2fb40118bf3073a1dac8eb8625173e16744dd860f034605b439684a704a6487a0d1c78b034510560ee8023073a1dac31286290096183c1f98e88856f034c45e950883bb077430c802317821edc9df41dd83ba0adc30e85fe856f3e04025802303ba2ec45fc82b70eee10545a18bed007e43ea15bcbf9173e2f6c0118be5043e297c5f9421f873a22c4182877d157a398c13981e9043d07765d885dd17b6008c5c581dd168615d41cb89b1135e263c66d82b70c66138c5fc8eeb19fa216c5ba83bf10a2342450d8bce89c72ec4011800326a248849aa42b783ba2d0c30e852f0c1907765c584e30c3a0adc4d889f503ba2fe47758cec83bb2f045cf8bb117b600145f98bed0afe365c0ee42b7973e008c2728415056d138e5c58b9f17622f6c011863309c626c4272800326ed15d62978b430aea1874306c0d317da210432a457596862e7c0118b090aea2d0c5ed8d1501a63f3a297c7b70045138e01184e30f6e2d72271cb091762030c1888bdb1716070499a899717f22dd400288511a2a1c5220ac4150bba21543bb8bb11dd614bc5ae84e30bfe2e2c1ea8ced069e27d4252898f03e2376a2ffc53f0f49138e5ae88551dd62ec43bb94171612030c1a984e3179e4df48d181f1131e1cb44fa878b264514be1c5877723b1105642a86250c3218c45d88eeb17822c249cb9554852b184c95541738dc61eac927400780fa0f441b68bef19b617fc6f2878b000e3c540b98b2325f22fa2135cf15070608dc135417383e207f47e58be0800f35441e58319004a0db40718cdb1bca216c2978173000e1c5c861807d1aa20f2c4878cdb052a100c189834d0bfe0f445fb841516b218345828f89202d18363068cdb07a22fa448782950bfe2fdc20a8b591aa20f2c189836925f22c8a31dc1050d0d001e66d8de500aa35441e5831910b605cc297860d004a0c4c2ff83d101c6243c6a1807d202e3c545f092f922ae43bc5918b9b11ca239c1b4875111f624e462180068c1b0db42ff80c886db17fc1e880e3121e354466d83cb1bca216c849852f0c76167432486390cc219ec1898319004a02dc47288e711f624e4003836d17ee3c94306900e8cf7192431c863b19b60f2c1e885ff10b619446f2878d0f1635440f8807d202e3c545f08f250c16421c2dc872d016e1d8418a8b23009a0da485090a5160919261e886488c770f4431d864980fa4b645e5463b99b60f2c1e8885b0c7201f4954460d8ca2445495445ff87a24b5a2d1cba70cb62f122ccc07d17950f461bb80c719b63794423805486ef01dc1e880c7004e336c1e5885517ca008c6f283770f1a2fcc3be937280ef0f440138cdb079601dc5e791a7176114c63be84d1823a20f203bc3d119b6215408a807689034a8c9df40c7818e0f46424802721090a7ea4283d0818f0a7c0138cdb079621540638bcf06ee469c3108bb0818f336c1e580c6853f354466d875d10720d346f28de71889031e42d8115108e3bfa015c39d1da9009e01580c7004e22cc3108c6b053e031c01388b3005600b43108d51062220dc1ce88231b210a7e0638027116600ac3108c84804f0a7c01580c70c42009c6a88cdb07962e146f2885b0f1a19445c08481069a333a240c3cb062a02dc72b8f20853f031c534802a84cb0c446b68b0d06a62baa063c02b004e35441e580c704ca2dfc458829f17a2120418984d116361df488d955127d913461b4835115fa3d5c5a8448183e207f43068b1a853f031c013826516fe22c401588710ede408466b8e8884cb031c66d8de50f16099414f837983e23f2a14fc0c704ca0f2c6a88319004a1c5c66d885b1bca14bc75d8c830fbe009c071890f21860a5420a829f109a4fd45c1429f96fa40845a7426599b60f2c42d86511bca14bc3c58ebb1906031c3ef802b004e038c4878d5106f22e045e28a451162430c14f82950632105405b8b530b7a0994647437999b637941e5885b0a5e3aec64180c70056009c07190ef06f228f45be88e711ca22c449c88fb090207c40fe860d163112062ce890f1aa20f2c1898319000e0d4c1b48b4f22362c621bcccdb1bca0c1e4268054818f) (ReplayFast.packedGroup 6 0x50c2071c49f0b69033e266849a80af039c3434023848204744208ae301c6015c0ee80230132026c1c9825108924e6c41c8adb0bba08744d889b312ee383c3fc878b0f1a2b4c067816d090a435210ec5dd159e2b9c7a4930d0d4e15a456341dd80ae038c08e81dd15be4e6c10e41dd8eaa1d6456d8abf22ae2074563405780462aec42080e315c6026403a807300e2014c027809b00a2015c567844915b608740ee942f0f1a1fe44e78cdb08ae08b455b88511595077602b884115c6038c08e844915b62b3c55d824103ba2afc0268323048e2b0c2a88aa7118e195c1994247848204744208ae301c6015c0ee804d157e0c8c2248adb159e2aec33288c7261a2a9c4d7941d22722b1a0eec44903ba2b3a10ec84115c6038c08e844915b62b3c120874b0eae2b4c55f81dda9362a9c0248d23158e17ac43c8ac30cca0b9c986405781c62aec08e8241022a072456d81dd00ae1d2c3ab8ad3157e099c3158ca083bb0d341b788390c5e2a9a02bc0e303922b6c55d884115c6015c9d983c503b9038e4208ae3013201d4039807100a6013c04d805101c62b6c10e942f0f1a1d2c3fc884115c62abc0718adb00a2014c038807300ea013c10e942f0e961e34226421d8046038c56d821d10822b8c557811d0132026c123872d0f7a1e2c4268acb0fea273c66d8c1f22ca3aa455d8ac3198a2b3a123c0e315b60874557884115c6047404c809b0e5a1e2c423884f15ce2adc00389cf10421fe4563875720c62afa071c21d01c63f445694221909e1dc2071caaf10822b8c1108223048e24ac07181dc848f07f404c8095048e092c1b1836b06d21d4455d8adf154e45d455f4221823a436a10ecaaf023a090403a807300e2014c027805114ea1054a17821d044207a403682b309022b6c3e389eb0e8112064208ae3023a026404d878d0e961cf43de87f3089b43e44e8441583e221045718aaf0132025c20a8abb07aa0d8c920844c88c31e6c0939052882b2abc1208a75082a047403e8adf02da3e44221c7850e7910560f8872910822b8c08e812700fa2b7c120809b109a2b2c20a834d06a20da4667883523be2acc55385dd1166003c00492cf159e2b1c5619139135e366a20ec823156510565658847109e003c55b8c450256208c4a0865b156627d42bb8ac2824f1f1c42687890a664c7202bc11d013202544ae895f1b0e383c8578057049d0476420805100a601c40398075009e0474a17874501322b8c0938acf00fa2b7c3b1876915b62afc3c68d3d139e336c1168333909a2b2a093cae300460144029807100e601d4027811d285e049c1a687450132026c3b1876915b61e343fc89d1139e25dc66d8415106e0ccc4598aaf06c62aea20acabf0bba18849894333a2922aec44a81dd909e2ada093c05100a601c40398075009e0474a1787450482026404b809b00fa2b7c3b1876915b62afc02681270bba07744208ae30f1a0c8c8a481151576003c3fc89d1139e27646c38cdb11b23fbc42c844b03e20efc2078d4515650c8e56785f30c02179c5618aa71bd62b1a0eec24100fa2b7c3b18adb00a2014c038807300ea013c08e942f0e8a0772093c07d15be1d8c56d805100a601c40398075009e0474a1787450482049c0eed0ab1b0e2744199884115c5049e03e8adf0ec62b6c028805300e201cc03a804f023a50bc3a28099012a026c0938223049e361c4e8884121962b8a093c07d15be1da455f876315b61d1404a809b024e24c46c38c6913a2137c25d81dc824f01f456f87690ec62b6c028805300e201cc03a804f023a50bc3a28241013202541278fef024e07c4191832a8667026404d90ca824f0efc3a28769157e07c40938ab30ec62b6c04c8095012e0c8c194839307322aec553841512fa23c446c81210666110a20acabf0132025404d84df09761d0c42087bd1d422b8a191cabf03e2049c04c8095012e026c05b832321aa137c249871909762b0c3a180df0f7a2a9c3f98c8902450c8e05b8095012e25d44be8c9511e2048c55380d922ee2b0a093c099012a025c04d8d4521da0e0462983bf080606ac19480e7031212ec26f897d11e223640908443154e2aec093846118f90c5e083925e85db13343a185d32a5e175a0eeca27215d066614485090f1106263a1925f068d04763ae802380fa2b7a007c00f023a18ac0ee802310762e2c3c08bf903120f545d88199179e469c4fa8ecd145a2c220eec023023a48e415f418980460474007862b1a522d0a08ec00f0046062408e87771f0207748d488af116639d41768b431926525c89f42ed823a003c0ee818900461ddc8d482ed25c62c22176c00f03ba22cc5c5811d1f022fe41ea818900461ddc45791a91cea2f045d88b9f01860d944438b751ac24414129c78b062d077608e80231d46003c3bb818915ca094a08ec1891762003c01193510ed607741a68397074204741ce8b43161218545c58bc12a7e44120eec0230ed606249a88bb1001e0c8c5fc82ed17e622bc9c88e6303ba4a8c5848b4313aa18545ae835317162f041ea91048647229441a42ed86460bb45a14323801e008c3db8ae521ad0bb60c48bb1173e2fe45f2878d05da231458442ed80461dac0c48b9f001e18bc7b590d717162d0c25b8c1e84a7134401141dd801e008c457853083471cac39684af0412084c930806e8313003c0ee88b31716))) (q (q (ReplayFast.packedGroup 6 0x21340db8a86883b0cc47f28a7b06ba2a3c3a8840d14c6354c5358369216224ac6a1841d14de0e1c6708fb914fd10761ae83311fca29ec5478751081a298c1b490b1125607f46488fa314fd10361988fe514f60d7454780d50c3a36e45378a6b2276299c20683510ea242c40fe8a7712563d3c6a18c4314fd10361988db914d60354537834f1fca29ec1ae8a8f14ce1d4485881fd125635446018f2d153e0dae422801e86630cc41b58843150d0dae206833111222a8c1b58a6301aa10721b5c33111222a8c21a8a8b0d42229c53b8005152e0d7454790ad0582299ca5a8a7e866310d4545835d151e0cc4307861d0c32298c53d8a9f14fe297c54b88b1089229dc6fe8a6a86632a7c1988a97112e2a8c1b5844b14cd0dae1ae8a8f06d61d44206d2b314f50dae44b8aa3116229dc1ae8a8f089229ac1b58a87060e47d21b5c43515160d7454780370066195c3508ced104627d44fc8a6f1b0e26d406a94d914c601245338f01134615cc3a88dad14f50cc621a87df06d6299c3b58331150e103453d84c71b5624fc2eb8c33097e0e746f188bd249a1b9a206ca9f086a2a2c3b5835d151e1e343ef87491d6e297c2068a7f108e53da198c849066222f21b5c7df06ba2a3c3a5844d14ee226c55184810936298c06a8a6f11360daa24dca7b153e0d74547878d0fbe10d454587af0c022a1c7a6897713a234fc426840c89031da4832843e889b0d74547874b153e1e343ef8435151610f417988bd10922a1c75489f71c1e359469e87bd20c629ea21ac35d151e00dc0198039022a22bc45288b30c2a2a8c54b8a9f14ee112c533874b274e10d453587690032076453d8a7f14c617ec249836f0c861372225d4d9083910d61ae8a8f274e29ac481841c86bb1d741ae8435089620bc2268a8b15520f9c0cb8c230e7a0d2c92f8a92889b0d7421a838714ee0e0453580d514c62184533875d0af629ec01980350c020c3c483890b19b6396c54b8005153e33b41e88657003e2144543444b86ba10d41c38a77070229ac06a8a6310c2299c3ae857b14f600d46358cd70bba185453f8a8b15a2242c72d8dfd152e001454f443594de0dac4238a9286d7208c551435d86ba2a1c4248aa306d610764118a6e86d70dac53580a306ba2a1c667884d0282210c54f436b8eba33541ae8a8710a221245518ccf0c2a2a2c0788a6314fe030c4118a6f10c2299c4218369153e19942b7435d999e1854545875d01e2298c66a8a7f0bba3b5c53d8033006a0d741b58991132a181c478841514d6030c08f835306d229bc4308a66882b00cc01c80a3152e1d5c2bf8a670b8613621b5c6532212168453584850146382454b875714cd0d763ae8cd514fe333c30a8a8b0ca603c453185dd1dae00dc019836b14de10544ba897d192a046488485a114d61214704872f14ce07c41ae824c882b29fc5458653199e177453d875d006600e426e8f4d090a2a5c397800509e2057c0f88a9f14ee353c535436b999e185454585dd1dae29ec8f1875d006600e4430836b09ba3d342428a9702da057c3fd8f911bd90dae4308a670eba335453f8ccf0c2a2a2c329863901e2298c2ee8033006a25d44be8c9511e244242d2830f14d602dc53b80a304a225e40048a9e86671aec1e342a180fa2a6a0b4c0230cae3aa442d863d0c7e0a84291816921850b56357869d001e045454542c98eca1ea2132cbf1167a099494d421d9742194c5da41dd846e146c1be8ab8821b2f240028bca8137275410f40998f1a1eba029c05316b5025e04a810d1842168a04ad48110ad01d6397847d186d01ce8ae950280e308b45ca405385922d4a028cf7b1035013e411800e80470254338809500fa2b7c0118aab009e2b3c30a94d90839013e04a804f15c621c40118aab00fa2b7c3b586dd00a22aec1ce87b719aa2acc5618053043a187430c89b1135e2a9c55f894119b646043c593fd15b6297c56990fb0e5a5574557405380fa2b7c0118aab00a20cc455d4051812a013c5718023155601f456f876b012e0144a6c8c9315662abc207834f03ba0f544ae8af112821944332816b1585014621e86dd15c60254438807d15be008c555861d0c1e2a9c56182b71bfa2aba027c09500462aac03e8adf0ed6026403a807300e2014c04b804f00a2001456d809b23ae461c55d85dd05aa2b0c4228ab70812208456380031d3e1edca1e942f157e2acc55384930e920d6486a914708950b5604a8023155601f456f876b1f362a44025882305aa2aca04dc09500462aac03e8adf0716107204ac023155601f456f876b15ce190408a8acf01362b8c448947d1ab620d45538aaf069a0e2c04a8ab319ae17c204dc36b15762b9c03e8adf022a2b3c3208657066652ec04d433380fa2b7c0118aab069a0e5c557918f03b9026e03e8adf15ce008c555876b0666026c55f842d1ade17c4559409b8c8201f456f8ae7022a2b3c32b8333082a2b0c1b580231556025c04d85f30dd626bc66d884b15b9105603e8adf00462aac3b58cd5158e20946588ab2866701d4039807100a6013c028833286d72b9c03e8adf00463f4c55543338fa650c2191c4c7086900361fa85bd095e003419542e787de371a159c8410485025604a80971586194c2fb8b6084cf211c1214247818617ec4df41dd87aa4eca08ec38121b9008e03a807300e2014c02780510046) (ReplayFast.packedGroup 6 0x54c08290e70b9e09e42dd83a7095e1c9c76f4153899a00340bd86870776054c2de817d0c96058a0a9c00d099e1334257815302c905ee6f19276801b133c107851d042e0cac006844f011606ac0d78437076e3ffc2ea81650c2249f42de817b0ada453c11d83a682f749f4034828d0f0e545c03e817b16090a9e04285b1042e06ac6aa4217802a020c16c914e82cb01bc10b84cd06520cac90b800d1dbe0a9c15a95170d964f8c3ae87370e664a944f5885302ca22341d38611054105ee5c38b2306de12bc2638b9b099e1334088840300d2036c19885b917ae173c0e08153041e14741959217074e0cec1df914f088e0b644b0828d0fd21e1c7e58bee82a71a1c0bd815306561c9ca3641db83b60a72011c023218500ce011803311d915e601180331af915de01980231311122e0118033091515d601993828063008c01980308a9f008c01990128a7f00cc0118c068a67008c01986a4808b008c02245318066008c6c74401804600cc200452f8066008c3cc41f58066008c0fa45238046425227dc0330046416a272c0230cc5105e0118033082d138e011902c89bb00cc48d44d980663c6a005c033001513460198023182d12fe019802311dd12de011803311d5127e019802311d1126e01188e680b7008c02d444d8046238a225c023184d10760118d00882b236437e440d8f1214d44f5410b868e042c1a143319e264452185cc5321da4d2c08542d59b660d0a15bcecb27710a8687385d484972c547978b188203075c47a4093942e1c4a01cc3831f4d00de9539258806700cc15040358eda131c30d893e806700d401c8331150600cc497824b151600dc53f85df020100de1258a8b006624bc01b8a7b0ed20cc454180350072024c5518849150e0b542e485eb104a298c3f28a6e84970cc420e8a82806700dc53d876906622a0c0198035120a092c53b82b710760c2c3158cc51ed6299c535857914fe298c9af80c30bca047a15bc24b14ee262c01b8a7b0ed22a2c15b884904a2226c5438a6b2aee29fc8848a6307a30e7c32342b786621034541424b86622a0c24f89ef006e29ec3b4824b056e045431594a31206536454f8a6b2a0e0a7460f8a970f1a2a3a15bc24b14fe10f4482803714f61da41988a83006600d454585df07a229aca4d838114c60c3c533842d056e211427543d1849629fc482803714f600d45688a8d14c5092e482803714f61da41988a83006600d491c86250fca299c4818a6314d6092c54585eb061d092e01b8a7b14ce27bca8386c3152e2a7c9d38ced0cf22a3a01bc33115061034125803709a60cc45418033006a00e44248115150e2a2c16a85e70b9226744cf860711e23d343a48757151e299c20a8ab11fa629ac5318a7706ca3e92125c03706622a0c019803500722a5c0028a69153e2a2c2f380931546212444b94bb150e0dc41a682d514c617244cc899f11e204840e08a770726212c53583d114e5024e1988821150500de1988a83089629fc01b8a8f09260cc454185e1006a00e40498a97000a2a7c639898b125e04062e4882105aa1132049c0390afe126c57440378126298c1988a8314fe17843ae803714ee0e7c2788f6b152e2a2c2bf8100806f024c5318331150610f44908037152e225c20640378126298c198875d006e2a2c08a93931d1100de3ef809314c60cc421e8921049629ac5418a7f0bc200cc01c86dd0afe00dc533849b09b212140b684b7117a1e8454944b786622a0c0498a63048a127e4128a6e8937181c4d988211b2e11362a78aa2806f134c01b803305e60d8c226424b8126298c1988a8314fe178426980370066028ca4b8399152e2a2c2bf810114ee0d741258a6705e611363ab824f18e23d32080c75d14fe0cc454191d723be2a7c5518665020110d64d786e08497024c53194971516028c54b875d06622a0c53f85e109a600dc019835d14ce0bcc1ab875714de3d3408e897d03e20464125435d8eba533a049c4d3066204440258093069a0d743ae8ccf23c618cc45788b314ee0dbc1b28a671abe29aa1aec093069a134c088804b06622a3c1ae8a6b06ca0da41a98a7714ce29bc3b5823709f50d7653f849301260d341988a830bc200cc01c815f0899024e1988a8314fe17842698033006a00e41ae8a77086a2a3c2498093018629ac1c984f1089b2a5c3a484dd02aa25d221ac11114fe0cc43ae843514d60e4c9cd8633199d0d76269811100960cc45418a7f0bc200cc01a843d06ba2a3c3ae843514d6028c6af8a9714ce396c485830f089710745454435806600d4061811f0126241c2428d510e5e07c46d3435d82220cc45418a7f0bc2134c01980350926024c0618a6b06ba299c3b58c930c66107608a840d90422a8a1aeca7f09260cc454185e109a600dc01980390ea213744ba897d192a04649808d8b0f5a2a5a198c037006600d401c835d151e0cc47f28a7b081a298c20e8a77086a299c3a8836f089629fc2fd849309ba25f44788119061e362c5458c4f152d112e20e8a77081a298c21a8a6706de0cc47f28a7b06ba2a3c3a880370066183c6ac8a970262362c3458a8a886b10742068a6306623f9453d835d151e00cc01a95090ed61edc5358cd7053229fc2fd84930186024a20ec33119e6103453183311fca29ec1ae8a8f14ce107430a860f151629fc36f8a6b0726057c54b8a93108e)) (q (ReplayFast.packedGroup 6 0x40cc00f8559166a12c44108b7d1ee22ecc31b83da8963003c0408ba3096a2f242588f3e8ab3209c25a810d179a11245e444b581022e8c36e80e9163200fc5e287df27122f342ac8b7d117a4e9cabb84b51669156601f8bc527122f343c680e90fce2c642ac8b3520661b54a93455981022e8c1c98a91096b2e44074804d001e4e245e6808117463cfc01f8bc50f1a03a43f38b19147a12d457d8c610c02010c2bf8975135e273c26f8d3f05de106425d8559193a13ea280c2f30d16359a040c00f1ee21b742ce868f010214041c384f1179a03a401f800921ee20e43b48b908a031b742ce868f01022f3406a8afb001e3b140748b190d4a2df2235c0091471020634786dd001e11ac42285011fd20202280c381000a209c08686dd0a022df40d091d68a032bec0748b19007e2f1427e8171172113f62fb849321e511ae3478b3508d64acc5c8446b81d22c6401f8bc50dbe0f6e06a8afa86cf224402740e98f6e2d3c41180e88603183c80c8ee90d2909ce3079186842b4e245e6403fa066198c02b8b7d114e2f3444d800f11620f6c1c9846b007e208c2c28b4e807f0e4c76b88b1114e1ddc10a9417009609cc1808e0921f600fc1b3446b8cc6015c5be889b0d1d0f6e331805716fa226c0078f3f0eba2cd400f846b0eba198c02b8b7d114e2f3400f88b307b63b1459a8d9313ea25041e58ba31136003c58c907310463f8c0788afa88d7198c02b8b7d114e2f3445983db1d8a364c4fa89411746505c4308afb091e2d3a1edc75d07b50fd644d867a87b7198c02b8b7d11360f6c307868e87b7198c02b8b7d1136003c41c83871ee10daea1f872b0a020dac65a87b886d71cac28084fd0f46416209cc21508d61b4c025813913e1048608a884707b5015e02b80e99352003a02bc05710462d3c06a8f3e80af3dc4331887101d2015c4578bc902422e8c5e6875d06d62c6457d829d172217ec72d89f70d5e1e2c60f83f48d5f198c43880e900ae22bc5e4812117462f343ae836b16322bec14e8b910bf6396c4a1872d03e2130c1facb351206185479f41218eba198c02b88af06d603a45e68871087a0484396908703e240cc7ba41218f163dc402b8621199e0dac58c8663115e2f240748bcd07022cd460f89fb11b241741fa405786d62c6457d836f01d22f34438843d0cc62f0c45e81c10ede1abc0518879166a141c5c88f71094e010c30081a70f161e6c37187fb183e214c39e89f504762424781815700ae04820d3c76f10f2028c7e58a7508c2214c0d3864d04764ad416c90290121069e0518fcb14ea086415882ab034e10ac5b441a78ede069c16c8e7a8d5f03a457d8bc31d8a03a45e6836b16321a961b7903507eb40cc00f436b887a0dac1fa8b35042a1abc02586a50da71ddc6af46af87ea2cd4235821501d221c421e86630c5e22f4352cf6f178d0fd63bb83f5282e3cfa1fac3f517461ddc0748bcd10e210f43318afb1bfa208c5e18b4f115e0e2c73a8f3e87eb1ddc7b8838b19aa3cfa1b5cf7106d62cd49eb8afb01d22f341c5923914fa2e8c6fe8bc286d74f5c57d877701d22f34438839708d652bc53e8dab196e17745e18ec51e520efc17ec1c11bad03a679f843d01d221143e6801f0cc62294413810d10e2000c58c82fd172219e45e191a1139a27644118c8d11b22d3c66e922301aa3fea17ec003000a0bf41fa905681d3198c4528bc3104e0434438843d166a3cfc0018b190cf203a45c891a113b2236482e836a81d3000c00280e905f919e600282b28cc726a400788231352003c79f8b4f23ca2d3c7fb8afb135219e45e6800f0cc62df459a875d108a298466b801f0f9a2f0c7ee8ba28cf32d3c75189a90cf21a940048c6a8d4b26a4347cbb30cf7208400746799352003c3b78f3927022bec59a8679178632bc79f46798ede26a4007866316fa37f45d18cd71e7d198e4d486628ce31d741288c6b13c622247b28e131f3a11f47c84663801e208c85a8b4e8cab023c04586d28c9b548439644618eb61182325c7070e1235da324c7710e6a1e22321c54d0b7906f6825905f03790dce8028e2718ea1d943e5896e824707041b7830f24d6048a131c39d1d850686002838105ce229c0d0826306e519064538f4e846b4ad411882351b1a00546f18c3a8c3753bc5834283802a10a481e83e11e06061414183bc87c30f848688fc080b7016c4b641378c520e6409940e9a96a00140748dc9026e01221cac0d90d1221b41ca460d80da24322ffcb9517022a146d091a0872b0e5440f45f1810a16e22f2c08f011652a22e1ccd7296a335445383a28b6315fc86c8d3e8b47007c204904f2779147628e8b10826f04dc6e442cb899a3d8214dd42727460b2c2ca40238536008a2b6c5d5135643422afcb8f0eae2eea28ecb770eae2e1228bcb9316361d5c5ea427d855e09f2114d4bb112e1f2411485fd0abe53fa233c33f0d0d113e10a90d7072e38242d8832884f303641bf861104f110bea998e1a877710bc4f943b980ba16f2195c0db267e01ba16cc5c7254e367400a42a78ce60a9c28b855d011a1c2c38684671bf10a9e339864c851b090c5f4421780aa215a0bdc89f0846223a0b2d5111845054e5eb8bbd19661a744248bca801b133c266800d010a036c153820f042e1cbc398808b0e6e32b48a783b92659003626784cd001a05eca36875d0ec2) (ReplayFast.packedGroup 6 0x29a45ec876302d62c1c0788be314aa0904024858d16b652445b28b89264a2d0423f928903b6183c66b8cd50a822e74300830f1c9e1c7c24284910b763ba405b8c550a9a26fc05289071aa200c2187c16b160e14045348bd90b1a2d6c0ed860f0ec63354120804919ae15045ce860100862d940788be329222e244e089c31a2e046418784c501ce088c2ea829f069514060788f4303b614043b594f70ab34acc098450183b605ac7a180490ab20f4c28093e887a70f4c7138dad0ed21bca280cb8917e203c43a78b250c1e05ac5838be31e862e740988bd9117a14046ab92888ab3076c2c2838719aa15640e38737068515667a180f102d6076c2c282ab070e33543078c7d160e01242ac8b9d02622f6430091b717e21d3c5f185d30bae06b42b59505020a166400a86d7047a191417694ac8b332c9402192ed1e0e088c2428d19098915ae20f8a3f0b3216aa155c38700921564098860f1b0a041c660856b0ba60aac20f8a3f250216663ea93148557183c083856b0ba649441c38cd518fa48aca828015020a3c1c2518e1b07d601bc1558ac48ad7071c61190ec8ab3558c1e94459873a1dac22c950a852f15ac1a381af010505ae2c2814d9e862fe406a805e81e33d0c5fc805f1e862fe4078814d20424ba20a6c0f1014605ac5838b410ede32bc5ec814d052e183c7f58a3305b10a5e5c48f4317f215645d7414d9e8603c43b78caf171205ac58380a316822f6454e814d175e3b1456a414d81e21dbc2e3814d1e86183c7f582f505b213340838437034e3a041a586e31e0605920b5cf4317f2035497440f181e20536430858481e30a5c7a1875d029a18740788c6b073e22f20a6cbf10b322e74592875702d62ebc14b8bd90be646dc58380430b36383c303814d09c212ec2428f6502da1ef490e459b93663d0c2cc8b9d17e205ac14b89dd05532f645d78ec5153a369214bcf4302d62ebc5f88599173a2fe40ec8615160e17ec3ae8cd317120aa45928e5b12160a5c48192e8852f2c1c2cc8b9d0c2a1d7466985ed186e0aa45928043199e0d345d785fb1682529c1d180c3155207a40cb829685533d0c5fc8efd25d1084e2fd8c970b4d05ae0b58cd1070e16120b5c60f1e86180c3ae859903b22e243078bf11e862fe466a8cd7042600742c28aa907160e045928b4105521bbc35d8e570506007c94983c11eda25744a0816a855333541c0860f1552076461d833f0b3507be10694d1055207ba2cdc2490e7a15b492f859b041a0cc21f0ccd50d761afc00a82db0472453c6ee83a2842716640ec8cd719aa012c30785cb0dde1aec35f8e5720223c3400a80851e0651fc14f83e10746084c11a826c8b97335461d858507160e04a5581048b33076c3ba857a8b1b3d0c96145859e864fa22acc85126b2007a0edcf4300c100ae3ba85590cb200ac0ed45599166283216bc2d729f914562638897022a48ec2e683d31106530402444ff8e9a225c08a87c9129a367468184cb08b50c3e021830e89eb04249a0935284b7225c08a87630f9252ec2e3873d18824f1412d8d028993225c3e48d59111e172c4a6446da18e11b2262cb2516824a241b4824c897f12fc5859275165912fe1b689cf07b64aba1b5c4f50b7d0d26256862506d504be3b5889707164edc11b94d9085a52e4025812f196222141a444b59636115458b44b1896a12c45e944b588aa2ee4258c84d108e3ca222ac6a70d3a003c4248010842b010c745821502450fee4068425084e00543b1894d23fe13c4a4984551ae50f6e95b8d3f16250c2e2bf8d3f259a1382164c4c91d3109c671384c70d9212e2137c0b7233d085648084be821b13142c684fe81d309bc1558270807f1d943e482c9221500be2cc8011935203a401f83db178600443f384b117910046819801f07b62f0c00780e9163200fc5e2882700222f2408688af179a00bc5be87cd078a085459a81fd23ea0d8c921878b00aa0b94345421580222f241ed81c9178500be0088bc907b62f0c01781c9166900be008802f17462f241ed8bc301d22c6401f8bc5096a541c4a18b9118563ee2017c515179100460088b3507f60852008c00f10422ecc4118b4f01aa2bec1ed8bc30c2a1f7c0089033003e03a458c914b1aae35140b88b7d114a07c45c88d13179900461ed8bc3001e0c2c008914b1e7d00469c48bcd07b62f0c18588b301d22c6401f8bc5166a0fec5e48011128630ac28a8ba31f7200bc5c8451587b629a45e14011a7122f341fd8bc92066007c0748b19007e2f140fe830b077e0f6c5e18c4506320d341b480b70022309457d43fba066007c0748b19007e2f143f383f98f1a1b54958430b8b0a0efc81980e9007e4e241fd830b0ab243b415886c6861740cc8e28b7d077e007c1ed8bc301d200fc1fd8fff070215640ce83f905622a64363801d18a6145435e868f115e355c30a830a8d1f00fc5e28bcd01d22c645e487bb0fce1e343c4824324e915661c08b7d001e2f3481987cd07b62f0c0748b19007e2f1419480b703922f24331836f15f603642ac468b8ec61f1c40846638f1a46d22c2cf71001d15665d1803f178a2f341ed8bc301d209844578bc9016207643c68b911766216424985e125d627d225ac0e9163200fc5e281fd14d21d8c5d18f6b15f60da46d344b181d22c6401f8bc50ea2541c5c843db801e03a458c803f178a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39745a941ed91621d8c42b82170f164ff43e390db101e36ec6e8823f03da1e221b6c00f10aa506a038c66514062804502898f19b626d437d8da500e10b46a1b800e858b051c00782d1058a4ae2168d209001d0b1602b8665028e0b1404082d113ea263c72e42c5801e199495c92091cba263c4fa800f0b3a1994116882316ae034c16242d18b3a216c42892d301a64ca2162cb2919da2d1a0a3c769001e215474484c700c23f1c77d40579956003c94b82c500ae051c2ce8cab053a21547518df111790b1602b876905a216741628bd106da051c5ea878d00ae21547f28061113623046d5885716fe090c1a689f71c1e3a3458d8035072e30bc27c42d1828e015c42a884900c2051c42a8849001e167402f8056828f015c95980570ef6051caa48bdb112e35644a684e7007e10b4a594147976a015c3bd882529222d4202bc05705a222c40a38e9306db32ac109421f909219ea109d549001d051e109821f028e2f5210fc057043e1c1459b421f80ae0db4232800f10462d44810821e88cb015c1b68afd0186167475688490022468c10f89952042251c5a8848f10310db66558bd515fa2e4c007882316a21edc58d802110422f442408bb4843f012c57e8b93043e4d9a02bc59d16fe0db459b80571d5a30bc2488851283225146538465098b306c2d344918b3a46f4008405788ca0db459b805717aa0cb444b8b7f07aa51f45e88b3716fe2c6c1b18d9f172511961b6805717aa1194248832d865a003a248c89704b62482232c36d0b3a3ab457e8b3716fe1674232885113c20042232cb3716fe2bf41b28c2f0b3a007ca0c8d61128a1e2c6538fc502d90db62ce836d109200440a38bd5112e52ec12d8d59073218ca1b6c59d01a60b465ea814704270b44008405796fe2e4c2ce8b3700ae2f4460d874918421e349034057966e2dfc3ef8855028e015c4248851001e22f400f91e306da256c82e8b1b07164a5a0a3ca470c7216740a38b7f04262cdc1968afd1d5a2782196c82316a20354aa4421390aa21c43ef8147117a084c6dc95488427215443887df028e22f45c9859d1d5a196c71f8bd123c60e0494b41478cb616742488393042627d44c78147228a333c3198481252d051e2628491042627d44c789bd0726196c5c9859d17a2306c3a48e3f0f1a16a42ee8721016e435c6a981f1009a0cb423281468923196c5c9859d166e12442808bd11c7e304c604943d1635140624884c58eba2004aa444918cb616747568c2f0b4a263c4fa8bd3109e4bda109c65b10ae1e345e8878b10b60efc43886390fbe2e4c2ce93d107262c6c28b849115fa34cc3ae8ccf02da18cc00484851ffa41dc25d80b7042512461c9865b10ae1e345e88ccf0c3a5522240c48110c22c6a240cb930b3a3ab457e87df04821d741d58b7f1cb627dc6558855117a20cc9c080090ad2214496a43ab8eba0e1c3a68ccf001221340a041938fbe194c197843d080a064c77783ab244a00c442084811626488c4b089b5104620fc38a44818fbe090c3298fbf1366383ca0f43ab887a0eac57584810062481498c448190822c0223fcaeb15ea10f43ef8d05277a00c41f8c95f1082383c12191a08327101421e87df0756194c197859d1d5a012c23f8a1915ea1b4c2bf829915da0f0464c80c50902000c01891ab20d20db4578898f03261a7c4ad8e4107e11206202843d075653aa23fc405087a012c1ac92250062001423f88251fba000c3698b3288ff0d642ce8405244a00c47ee82a906ce5422154cb37167a2bb45978b311672194c48b8e5c80f700c403d82a88867428c29c856087e314c422242a98552210459d42e7a2e2003a154c2a905cd03c608a80f0855322946ab8615022a2104078d055001d02ce08a867a80f700c403d8115001e0aa41f8407b81660c3c08a800f006201ec00280f102620fc6420905481e3007c4208115001e20845d48115001e03c41f8843314c22ee2219c3110ed603e21f8c3c1062210f407887b71bee4e8219bc3f116250ca6420945a861f211401842e7908205ae5aa814d822a013a059c03100f603c408a800f114a00140a6802d016605ac30a8d1b106e0e74154813101f10aa63ae8a6082d705ac151c1151d11076e239875d198a3a0a0b5c03100f6053401688a5191e1d749a48030816721045ee83932292229400284730d061c040ea8cf7115900b6420802d22964bbc8a5939b22920e4c38b80f1114a0014173876b0d0617bc3808513115900b638b8841000a02cc098802d25dd02ce42080b31751055608a800f10463d0468d8b4a816721040788b0110822e5c4528cf3108202cc59d414d90822e0a078c115000a0cda03dc6c30061018624088bd1fc900c60ed92b30061017e42880a5016228ea018c585029a00c42c280f100be1edca26405f973a00c45d78b070bf63d0c4ee858501e21adc5f1838116ca1edc02f89a100c207c403d8d1b0c360554495407b80c216143db80f116ca26841c08b9d00622ebc58385fb17c617bc54c832100f501862c287b7164a03c45b289a11e862f8c0188b9d13ba017c1c08baf160e1adc6a283290866465405b8185262e08f410984bb23620182052c84d13c9017e5f88baf17b23b1415182a8806305ac052804901e22f8c59280310ea22e7428087630c4a3facabb8f4317f22a442a0805e814b1edc2c240318a02) (ReplayFast.packedGroup 6 0x226c1e84073801201642c4407180e200242ce8073097a225c3e48763099251f43e8888f290a195468140738012015c3328073108e1f7c30e90e900a2034c3ed88330e7a531c43f8239054101ce004884b108e015c02c88490022199407b8b671cce2ee44fc89b500e503de3ef824300ae19943a2875d00aa3df446840718012220403840d38ed61d7412182171d2204ea038c0590012015c332859d1fbe51f403884bd04ce034c1cf90e9108e477c72f84b102c21d1402a81ec81a7015c00480591fbe51f403884bd04ce212c33280d313ee27e470789b528fa3f7c424884701ee04ee3a2875d027503de7ef8011106618740398bb880e3212c3e4876310560f941b040598012016443f807080b3002402c838d1092004402b884723c6191c55a94bb0486268402a84bd1d6e2e5a038c059071a002403887d901030eec192407180b20e3400480571096007c038842301ee478c32387b7108e3ce4a5d824300aa1d1425e951d010103de07b8070827701541ed40f791020022038c0091096016406a84b1071a212400880570cca1674447889b01a62a341928345068627d44f78c090476263c47b85a101ee18f424284cb088101660048059013e029c03880bd1136223a038c59d0012016407687b70b820cbc424801100ae029c425801f20c6508403840a78fb21f6c00a8fad014d03b6a748f7b02760e043db8cff21da0ecc79a40bd9bd20eea02cc00900ae19942ce80ed1a1e27e44da859d001203b452d84b11092004402b866510aa2ab402c875d017a134c89786331c9212f205ec59d001203b402c871700ae19944fc89b514b612c4424801113de23dc31e86e10a9227d44c785a108f2148424c87df017903b61c392bd0c6602a63b491de80b3015c332859d14b612c44fc89b50dc215cc0048059097a225c3b18e492a9e00fc319405980ae19944fc89b50b3a296c2588aad0dc215cc3728009109200444fa898f0b4a27bc47b863f02ce18f42d084790a4212140548059137a15fc0b481c102262ddc07685c882d32bfc57a878d0ed210b47eb8aeb028f07d438e40ed89761da4216902a817b02f407641418cca374c6d240ed8cca469c4fa89ef13f2263c47b89b50b4218f4250852b1b4a11e47a340d3908e399a05ec3bf09620024424801100ae199425e8da5017a44241ea8af3117e2dda05ec0bd0bee36a42d280ed165902f605e85df0b4a02dc3028b2f117e2bb205ecaf9117e2e3a040cb851702297c5bb40719bee16747598e7f10aa0714969866525aa27d44fc89fb131e24244da88d900e224942d08e4108ea1a7c243821515da04ac80586670a9d01c63328071200e375a038c6650b3a13541ea8ad5237a27d44f784a515d62bd405e898f11ee07e40f98e410aee1682004c16900e2015c332800f01a600244e4859d0ec6050406a8df70af607740a3869b0d4231dc0408c3710a207c400f92d525a604ac20a89fa83bb034c0a080d500e2015c332800913921674a1081dd13ea263c2d2933b06da358c59c41dda5aa213c10b414781a6050406a80090ec605a403880570cca003c4e4859d05b2171c2bd808b020e50848e48147090a16844c5898f11ee27d442b885b25aa1e2c1df885108563f2c0088a75118618fa0a3c7630a0e3e4c6818e810f7a155a0a0c0090ec605a403880570cca003c06989c91042167425881b116662c5c6768ad5151227d457c8f3d131e2a3479c85071812381a038c0d316ca002202fc369205d002602f80570ed20024258859d181201c202fc59d00ae199400780d3001212c40a0814710aa017c45e88331e720584319829d097a02540a8c9f9136a2084556405f81a621542ce800f001205040a38387107217740a8829d20ca017c4108bbb27161e345db415181a6015c00484b1070e20e42ee8070828f21541c58237156a22f4645876b046e51542d5414181a605043b581dc828300242ce885501623024258805700e3032400788550b3a1994410886f171e36944d889af131e336c2d0825310ad002606981470702015c00788550b3a19943db80d500c23ab40a88141002200241628d5700e2286c45e86e1241e100c229887b0c0a03243f180b71a59050606980d50b3a21540308ead0f6e015c332884d048605044d08055019207b62d88b9682a3034c06a859d10aa018475681470f6e015c00786650d4202044268141042e27d44c78150828305041624151924a16744268851003e1ab435586a10cca169405b8605077e47dc4f78c8710ee0ebc1d881670152054448a8911093e09dc5cb8e410839051e0698057001e19942ce885502d207b44fa89f9131e26d406a80611d5a051c428801f193e16941b68da510ee11940fd83ab2011119606980d50b3a21540308ead00ae19942d2933b018611fc1d58af286db2cbc0618af4828f051c00741ed82d2034c02b866503da00241628217109e50e400f42c590aa0eac30141ed90a2213494341698f6e034a0a3c011097a385435091091b4a2cba069c057001e034c040884d1df5034e02b814703da05a40f6875d00ae003c35081470cca16744118e89169217cc2d084850e561e2c75489f9136a36945ab80d3266650a430e850718d505a600786a10e2e19944c58c95131e23dc4d789f5104628945a48da502d107b602b800f058a051c332836d03da27d44c788231692)) (q (ReplayFast.packedGroup 6 0x14a43ca854b130e112c1e78892812b025c0298009115e446c05180770056167404a40978146014c03b802b0012045400788550252268404b8851003e28ec64f8d1b03f637dc426805501ca3584a8e80c315e5025e03b802b0252268405180530012004404b8b9906da2e543c68b731a5a22cc2ee8c7c812f004432d8129014601dc015859d012e4bf42fd8aed15d6304c25e40978022196c09480a300a601dc0158009022a0584a3d80971c7e346c79e41618cb62ce471f8b3c812f167442a947b012e38fc4fa8aff131e33d2094c7b700a503e66c988928147014c004862f29b200ac0048053269622bc0ec84bd0c5e432403b816080a7002402988b3187a002402988b319e6002403b802b0b3a045407c800e812b313430a884d260d014e0048115001e025402988af014645ec30a818f109a0042051c0092596014e05180770056002408a812900120454064800f0532014c428882316a62bbc3c680c31e4d014e01588550012045400780110cb6208c5a48aef0bf6014a051c009022a0b4204ac0950056002408a812900124b2c04ac009022a3a2403b802b00120454007859d0c2a028c04a865b0022279407c40959676002408a80c9001e077404a40a3915e45ea03bc00903e61854625811503da167410a84731daa00ac414877703b201dc008800f0bda0f9c051873904720adc6f181de8473208c594823915dd085601581f30012185462581d903da02c41d18cce83e7059c0f6c75d00ee004432d8009022a003c42a81ed03e618546578e751dfa0d3410a8b0b165a2cf41798b3b109e007c96a92d30812162a11cc0c3170613544fa898f234617ec5cb4215801232bc0f68855022a39d41a686152726196c015859d042a030c2b793fb109e3b6210acaf307aa17b49c384a483e700240f6939300ee0454007821503e63c841b28258842b00240fac11505cd07ce008865b00120454007882103622be41ea950083b71d7474140b18eba334c0f681da80ef02c43ae802b0012045442a80771d12334c65781d9074639d203bc009022a003c41080b10eba2144015939303da4b4c03b8c4b195e17749ed8b3315f22c5c7c880c320e6121449941ed9166323a03bc59d0eba2154015884d299621440048115001e02c464f9393003e01dc4ad816b0c2a351c35985d30bda39d4a3c8075020a165c10684f30c9e05dc822416b904206c4599905d162d02c642687b702d60022051c75d0fda3d9412a807480ef167403b8b3a8057167400481150c56028c625829d1d3a00ac00882951d1100ae42a80090c560454051802b18961674058865b03da4b544278a4a83db002408a800f10aa1674051862b18960a740158e9d01624f5ca1b81dd93ea25044118b4715de0f5452b418fa2e2096432d80c3271a135435489f527e22d32051c0092a0e4acc42a859d0012045431580b1001e45c442a859d0012045431580b10146063c969801f02d228b40048115001e09640e28009022a030c0ee83651ac21e3479e41dd970253643c682991db507160048193822a03220c7c8550b3a002408a862b0162028c41d81699476003a051c0092566028c9ae816785460022051c8550b3a002408a862b2566541c05888510022196c05184bd012a27d44a0818f145a059c0b4418f80120454a6c93d482d353649c6416787aa04ec57c94d91a6e2d3209dc0b30011028e004811510aa167495995070c5602c442880110cb604ec0b08b3d01462e120b0c009022a003c41080f781ee2cca09dc009022a4acc14040f7976e2c5c9d38b7a816334a405840a399da27d44c7894100e643fc2618bb703fa2c5a039c4bd15d64a2c57f40718c56045469491370161009601480250b5101662a4855511a1015e5759245162100d647b863e801301cc02c8009108e015405180350b3a01c4424801100ae199452e89f5131e4ccc4128af922122cca051c071006a00242ce80a304a21a643b48632814701cc01a859d00e2296c25880590012015c332884701ed01ce004884700121d7409d8251014600d42ce807114b612c402c80570cca058424285a1192a26bc039416190aa167452d8665293e215c4fc89b5271a2ab46d48c14827701c4004803500b2212400880570cca514409d898f13ea364c40c413ba8a2167433293332212209457c40f7842e27e44da8073a79e2ab2038c071006a015c00480f7108e01cc02a8849002221543328fd304b61ed410b87e10df503de7f28619098e174c44186cc80e701c43b5857b00e20024131876b006a012c12d8d5f1096016414c80091092004402b859d10aa007c0e292012232064c536407180e21d7407b40718012016401a80730212226c4258847009201c42ce813b199a0e4c0b087d90fb61ccc7bd8015084e176c8ca819f24ae11c20b0c3930d32226c024807102c2059c7bd86cf084a49a43a141678726226c44785db084e13d20b0c4cf099a3e743bc888e82131f242648427084a22344a69273021249c209dc055003e015c2ce942100b20024424801110aa090c13289a116aa3adc57a8b2f06a639fa07bc009109201cc425801f108e167401a8057009201c4a1082511c8d01ce42a800900b200d4024807104b63bbc42480570cca211c4258e670fc24802038c7691fca18642638897059900d6004807129361da43188e4901ee01cc01a818e81ef) (ReplayFast.packedGroup 6 0x2d2c5aa844901f20e8c66a807f169903e67188847285501fe02280c7074652ec7434045808a018e2548e88808b167c438810f16a2031c577804516ae001417593fd16b62ca45a3800907aa07045a5860f11c2018c03f8b4910a218045a78e0524b9018e0028b5b00122d2c087806322ae2d52022c871021e1dac3ef9537169600245ad804528c62d1a022c871021e1dac3ef9537169600245ad800316a62d440638aef0bee01145948171169203e44b24045821e2d440638aef038210f43b587df2a6e2d2c0048b5b00062d4c2fb80c3008a2d242bf8493190245844288b451be63f72022c311087a2d2c0048b5b00062d4c0878b510482031c5778a2509a6186426380450ba625744d8869b08ba36a44289160821f01ec0048b4b14d2043c09c92b3054504e603d80091696045412f410f80f600245a5862121ae1dac6628a69018e01fc02581a30546033c03b823504fa3c4c1988f0d07c215b207dc0091695031e072862901f6031c416918701f604e4594810f168e22c45ab80e5018e20b43148ca516b61d14586875d16a61e345aa884f0daa549209cc0e50436039409b8b5301b203ec06387450c521df45ab91350b7619441ca848522b62d6a087c0fb018e20b40728629230e03ec063882d01ca18a46678b0d018e2d4c7a58b5b274e1d8c5ab40c781ca18a4063883881f7035c07286290b8a2ca4a588b0d1e9e2d1c4198763097a1d749d38b5281e320845a640e59696002406bcf4b16b5031e1d08b0d073e2d1c1cc8b290c5220cc7a58b5b01ae212407288bd01f6194407880c716a503c61cc8b290c52043c1a686e301e204a69b8801e81e30de409540e590922d744578b57274e2d4c0058b6e81af3d2c5ad862907422c341cf8b4707322ca40728b57274e2d4c094937f01ae03c42b883351959035e1cc80e50c5204a49bf80d682530e84586839916520e7c5a38f4b16b603945ab93a716a62d3c1ea862910662d4445e865710b627dc707887916ae099c22f411f993616e207dc62910660e7c424810f0b7216d44218b5b117a03ec80886e3095e23ca07dc84d0a4903e6421916081e3350414e40e5800a2d6c0048b4b280e2c343148b4f241a4b3c4198b47069a0e644578b2916a2195c0f380e503fa2d4a072c1f11ede2d52063c00516b600245a58629241a2d1c967839916520f5441988af16a20d34a038b0d03fa02cc5a78657094902ce4268b54814b2d243a4878d0fbe1b745a380091696215451280a50022212445e80b315de07040638b0d2a121dac5949537183e2d3466d8532818f15fc3f489d71c8902ce0048b4b1f36037c58693a7165102962bf87490f1a1f7c36e8b4700122d2c42a8657045a3adc4fb89f90486383c4da95791f7e45745868aef20360e84423916c814748b4a498014812f2c644248b268057184c01540538f1e149a015c4c70eca352c2f681050bad00961bd85910b1e16ac20d400b818e4752004c0530012002c1c988b323c6002c01280530012452c0598bb6804b0024029800b0056452c9709303012e045400780250022196c05183f722c9028e4fa898f0b422084a344025801621340298009229603c2005c09700a600ac42a859d0012045400780a3014a18540ec800b002221446a386b321ae007c2e994791342213426680e5004a03e44fa900310460efc73481050c0a26ac98b40f980aa014c0158009022a003c2ce89bd28c207c415d9194804b01544d08b812a3a2f7a005c0530056025c00480a503b2185405188550b3a0454007865b023e27d44fb89fb131e361c70788d901f22e5497e8aff0b42378424380bb21ae2f7c5c08b950cb600944d08b1d1cda0dbc02191c71b16078c29f800b0fe20bc449187c1081e3e1207cc65b012e00ac07c8b77170a03ec71f40f98056025c0298009022a003c32d90d71342009436e80f915ea2e64589878d05e60dbc7468e4507b21f043df8451092a16044c28987096e112c20982f081f3196c04b849301f216842fd8b02823f196c04b80a3042e213c99440f98926196c6d840a58146025c029802b02ce0e0409d8bbb16f62edc5c780a50f1a1d24249801122ca196c4fa89bd131e160a052c0a3012e00ac0048115001e167442880a5003e21344d0805501ca5472051c0a3012e0712051c053005603e43ae859d012e04e46368ffd00ea07c40049497022a003c77d884f003e208c05140f980a60024a4b8053070203e442a802b0b3a025c09c8009022a1b743ae8ccf21ba1bd473a85dd0dfe07c40948011023e24ac09d8bbb16f6314457c91c7162d04a63ae838110a221340bc94cb0c9d047e0298c9519b60ffa07cc75d01f103ee57985fb16ed03e60048053022a20cc9c08ae481472d245778b0d1a262d1a04bc0530392002204ac1cf01f6051203bc6bb28f1014e01580090b3a215403b80530146025c457911b012a004432d812901f22e5457f92fd163a010c061836921d6378400f8995131e23c44fa811f19da039c5af8b8081f304a404a80110cb6025c0298009115e446c05180770056167407c89f5131e250419b81fd02c22bd487f84c30fd6346c9ba41618042358c5448f5881f3004432d80f9042d04a604a80110cb6025c0298009115e446c3ef80a300ee00ac36e8a2116722cbc5768b0b09261d442fd80430b4226444c7860713ea3f3410b9165234e))) (q (q (ReplayFast.packedGroup 6 0x33404283a881c7038c2f8411990221bdc40940fb916a163c2c8801507d625ec21282ff0df103c63c9844a81af353451f91b08037213c00d40d186f616ac2348cc1033e4bca04eccf90be101160df804480d72124017401981a2006402e875f1a821e14a7c40198ebe388431283b50032212c80b404181ca0ef200cc05d0ebe350425694df0082454404e820500d6035c3af829f1c42189c256805d1c123504a6f804122a2027481e80b70c4a0ed43c59441039a193c4298fe10031035e02e875f1a8212b4a6f804122a2027410280d700d701ac9f38f031086031ca6b40d78ebe388431384ad00ba38246a094df0082454404e8625076a43449378a228033006478b90a906aa27a2020c75f1a8201743718e210c4a08141da894f01ae01042608f032a22288a020c05d0ebe12b43978d410bfa01043fe825681af4a9c90a40c78aca146202ec75f1c4218941da8a230ebe350402e86e3095a031c07880d70f9253947c985fd1e12005406d84c12a2103c63af8d4100ba1e6c37187a7095a537c06380d71f26036c6b485bd10a605f407283e9067610ac9538dec81cb0b6c14540d78ebe350402e86e31c42189c31284ad0e5e083c11d8ca9075237b490880150b56072c3fd87ff143e0ee4237405d8ebe388431380490c4a12b4a6f872f1a8203c402e87b10f4233dc34485bd01b63c0c096817f107e034406387dd0752218ca3f841f08dd03463af83b501a2388202ec75f1c42189c02480f10c4a24dc25694df0e5e350406b820f01ca211c65c8785116e036c2de805d030605f419386870e7a0cfc33b924708de0e9a078c937095a1d7c6a081d329ae157446540e58ebe12b4397820f29be35048a893e70b7a5104a6b808481af1d7c7108627095a537c3978d412ae23e4c06b915127ce190a06bc75f08863502068c6251445033e9cc80851481031e3af8079095a537c3af872f1a8208dc11d95711c42189c0248a4101b6021424e806e81670d0455c40ad871e4502052c2090ec236ba03fc06b0c162322031c7c71025011626c86e88033004403e8b588023011458680c715de00445a380b3169201fc5ab80190eba2d4c0318b4b001201ec09c8b5080c700643ae80b300fe004403181310275006603f80b300c602b404680cf01a2035c5a5860f014a2d4435f801903be1a5c1128597033e32e43928981208a16cca1f40a580c6035c5a5860f01662d240228b0d00fe2d5c0088b47018e2bbc36e87e9014a25845aa8b5b2446213c2b38df281af01fc5ab8045161a031c57780b31692010c0088b4700c61704056818d144a00242fd8b5b00f621145a88b4501ae242c4af89b302463e0c7df88ff0786139206bc0b3169201fc5ab800900f62d442bf80c715de17ec0088b47008a2c3417987570086383c67d86071cb634f48e384e10e322d4a068c07f16ae02cc5a48011168e018c0228b0d018e2bbc66a883510722d2c2ee861500122d445ad8891108a2d746f984fd24462d4c72d895e819f01fc5ab8045161a031c57780b31692010c0088eef168e018c59483a319aa20e45a585dd0c2a030c5a893450dbe242c72d8b52816700440318045018e1da46d583a3016600142248b5a8167031c00880450ed2018c6d581710745004603180c700221da491f843e802302b403180cf16a2011458680c715de2d24021860101a2229c44d88b116b62d745ab80090eae15fc5a5860f01662ca4008853d09c100464ba860706ee0042068c06301a200143b18b5b19ae03ea068c063015a022c04680d116a61d748f18cd7199a046c5a5800916b6210470040d180c62d5c5a480d101660392068c0ad00c6033c5a88b49008a2c340638aef165235b45ab857f0eae180406b8edd119a007c4da885110962d3c6cd8b5c819f334c30a88b32ac61d8c96840ad80fe2d5c0638aef019e03c45a5800916b601ec453884316a22d3c8b085f7015a3f9441f8b4916ba15fc70286e1058226c45a9898f0eba333499940ad81e22d2c004807b16b6033c06380ad165222a431989da815b2d340788b4b001201ec05680c715de2d445ad884322c201fc5ab8045161a43fc4ca8c95128e26bc6d28b4919b22d4c41f80d081e3033c03f80c7008a012407895630ed210fc54895770726229c44d8dc926e205a2078c07f169203c406b8045161a031c6b68b2916ae04645a98edd0251046603f80cf169203c406b8b2916ae01145868757018e2bbc021875d01622d44300857f0232183c66b92b505ea226c25d8b5d09be25d43038007002326cc00f8d9b10a2004208cc07f16ae2d2407880cf01622d442bf80c715de18043ae80d7008a2c346b68b290eae010c51280ad27b6088c7c88485094e1384a54897512fa181c2a38cdb023226cc849824f05d213ea0a2c2511d1103c603f8b57019e018c059c6d916a20e4c0638aef0c1e33447198ca516a62d745ad878d0f5e02cc00840cf80fe0114063814500f600245a5862101e20a8c067813100ee1d74667801507461a5c1128cb9081626042fc808481e301ec0048b4b022a2d74063804500920f4c078414580fe04ee05280d6827313f42cf40a596a201140638eef168e2d5c0248b0d15de21540048b4b014a1d741a48b49008618042bf865f0f7a13bc22f40a580122d2c42a8b5116ae2d4c05284a9117a55da03fc045018e00143b18b5b0012) (ReplayFast.packedGroup 6 0x64c1c094b28327002c002803100122e945da867b246a044c06f807102220e8c09bc76309fd044e005812f001e5524005813719a2044a09bc00b17a2006c00f8b7f025e003c204807101be2c6c1b78137166e0f040fe924305e62f540028763006233540048ba4826f002c089800b02be04bc6708fab117904be0058caa82431d7490f8e7127b5044e5d2800902073eac01840df80163eac081800b01be00c400482731749040e08980df00e20444005801b072e048401894b5174a50646178945194e04bc43881031d5a1312097c38b02650486005838b01be006c0048ba50c1e04843be8e4911c2003a090c0df001600245d2801b003e0e5c59b838b00220d340898bd100e204444138bd50f1a208c6b08167016e024428a94048227037c12080710222002c5bf801b003e209c38b80030eee00c400483c5174a183c66a8efd19260d340088753166e001c4a5895b1046342c0b38849024227d44f78c5b1282321c18a83af0226089c19c40df801632ac06f410f871604bc55a40df8016084a038c071107e002c1968afc80e3002c57e8b7f0036007c0188009174a18a409b8b1b00e2256c06f8b3706c6043c008838d203a333c25e815b9dba2f42087cb1b00122e94314801b003e34449d640dfa936043c06f413780162bf4018800b00123e6c5d2410f8fca18a4005801b0aa20364526804d0c0a449c1b5407180162bf40048ba50c522dfc00d801f19b6001c59b83990aa204dc41c804d17a21dec22b84bc80a717ac17e4027907e00c2005c07b001204540058053004e2cc4a3a90d6804f014c03d800900162de40138a2b15ed009e03d801b003e0454007802712b61dac1e2840902220d9422282e51046043ca6c94ed1ab9014e03d80090016006c00f8b79162a014c5988115001e009c4ad905d1756313c7a04053801601ec0048b150036007c5bc83c5022a003c2048a3510aa0c440ad8071171a064c57b836f008607245d5866305e60f343ab8d13088a25744ad895f1b0e336c7078d8b19fa014c0f18ba90406213448f802f0cc2126a0c9c1d9115e09820adc15b001729a40058115029b003c009c7b700ed002e08a800f104205340c981cb022a003c064800b00ee188403d8855022a006c58b820f15521d741f392b51846004c39e87d710a5002e00d801f00f608241e28115001e10240c981cb00160bcc5978b3303b237dc57684451a26256c0f88cdb112a1e2c847414d832618840f7814c84130854104802e842b064c0e581150362083e3108e6110724d5c2578673202242e400d81d90d662134153420983260454007863904122dec03b862100f6215408a801b15521d741f38c2310a60adc70942098b823c820c9c1cb022a04c40d881930412072c098801b003e01ec08a800f08120f144108b170cc62eda104c1cb026204540d881cb026204540079347003601ec08a800f026221541ab836f002228ec0a1825883972a440e58115001e08161c080768397006403d8855022a006c0e5816883e72c2c5968b390812198a0f7c381199d07b600d801f000e07b459d41eb83d60a920f6cbdd026e2c020f3cef71d8a00245d5918511a1077e95a843728d9077632693db0bca08fa0e9c371058d073644d8e88824b2e045bb8b7f170a1d2475b40c19e060302048c60f012216ec259847d0249071637086e50afe277a0d1c8250021065e962801082ff24841d191e282b70454007807b00123b1a00dc01b0022212c027415196f2194c5bf414f86ce00420a6c14d002104ce03b800e818f150c4d240b3965a2cbc8d08b0a8123183c92a40779046004200dc8511096006a020cb17171e46845dd401b861e01dc42a802f001e068c00d80190eba1f94a52884f029e05fc5b2809109624f6c11d8f91094e069c3c587ab0dc63c0c0ab8bd308ce1a1c32b909d0166177402083bf02a22172048c1a30eba213c50980c7294a04cc16c82cb0122069c11d87ab07ae056c020417f90aa003c45e8cd720a9053e0d1884f001e0e1c6689054803701dc01781a3038a006c033838709e22a4442786b517a626843f78ea88037213c0178077038a006c42a819713f226d40d1814f0ec61f943db817f09622f4c6fb81b10cae07345768e391665073632b81e71a722f720cbcea910b22cdc1ea8b7e82ff068c3b1860f026605fc95387cb01221ce417a41338ec6068c66a842b08520cec099801282ff1d8ca6381a30fca1edc024860f19ae33542a082d90e7a08ec0ad8197096601b40bf419783464064180860d02ff3b3c020414f90aa01dc00d81c5005e068c45e957702fe1edc5b9884f029e2f4c75b80c8803701dc42a800f03460e045b28a91003622f47ab8ce12a1212c412e8821176a2dec5db8b17171e42b45dd4077839a074c007884f20aa068c310875d12061f9455480770bda0f9c0cb828318460cc41a581ef0209074e4278bdc839b068c4278717001e41540e5ca690ab107164278054837f11ac01841a3909e211401880091751063e59b8ba516362e4c0108afc831b2eec5da8bb7174208742768b8e830706e4209844682ff1d1441a8833071618944d0417d803e2dc20bcc4051a1640ec1fe4167801e2fda0b0c23b15323394065413b846e3b2c2d591ce827315f483c4133899e544a096c37b068504a630587248247188c1bf8132807f164c44e803e819b)) (q (ReplayFast.packedGroup 6 0x41340ff85eb080e15d20a6c14d0eba211c3a2883f02d9034e069815115f105b609b82430036007c001800b006212f477b84be829b212409b800300e2002c3f2816d112212f4423814d17061d1c069c5e701a505b63f288471066177441f814c81672c2c5978aed167a13bc059414d826e090c424802f000601c4005801b003e00c425e92d30962195c5c181c9038a1c5c4d789b903da001c46c8f83161504de3b1814d112e04dc3b1814d1c9221240028031001205b40088057104a51220b6c14d297600140188071109200bc32b838d00824acc12d4137a46a335c0b6954f026d05b600280310ec6053444b8cd706e248d44238071109200bc32b800300364b4c00f801103a608a402a885f13f6209446c8af9181e2dea0a6c00b001e001401880090006006c00f8823002205345988b791e82001c20480d512b653ea0a6c00f104600440a68763000a00c400180710036007c3f28df702da069c0c98b2d15da10249128171214d064e001814d001e208c008801b003e01c400280310ec61f940b681a70c1e335c0248cd50a82002c003895b275e064c23b8b808327001c4ad904f03262baa0d3c60f0ec6335c002801b0a0e0b640ef84a70116041c61d8e81232e03040d3879f10a5064e57f953b19ce05c6183802e82db20840d88b33162e2be4003895b2135059612180311dee002475b8b8c82a318045c740d38bd62bd202bc03102ca0024a0a40418016002400d801f16f233f44fc89b500e22bdc0e08a5b09621b92001c0570cf2010402b800500e2002c00d801f01a6000c3ae941d02e2210c0178193284220fc00786a10192208c0089381023a219c43181f10c0a05b405b8485037626c450181c519ba05420ddd421131e361c12585a716f22bdc8e38b8c83271d7400d88410c1e335c41f88630e7d034e069832900ad034e020805701a636e406a814e8287194c8a140d381a6010402b8005104e05c40c98843005e06ec0df814301bd072607689d30389050e0208057000a05c40388871028506fe421802f000a01c4005801b003e22445c1800f08121a8443d89fd01d906ee02b95090f6e053a0c9c1930f6e211c09941938082015c002817101a601c4a10801b003e213401781931122003c350949d0ca607144d68c8d19ba2bcc5bb82c11701064e020884d005e015c002817100e2211c0078143836e1a84a4e40d380ae210400d801f00ae034c448800f008252d4002810302e22684038800b108600bc35080ed13a227344bb8c8d19ba2c445bb88650afe406424293f715e503b64d08b970afe1fdca458e6c81a7010402b860f1aae014e008883f009d010602b882701be014c0698b1716f601c402b80051776002c00d801f10e210240208af91086488c7948959191a0acc66e404190e2034c0298057000a2dec038800b0036007c02089cd191a210442182431e523372020c00529360acc02040d380ae006c1cb95091122003c06984eb00ed034e02980d300ae435c0388005001618cc1ae80ed031a04be421802e81db542444880ed001d034e02b95091122003c86b85dd000a014c038801b020652bc06980ed90863caa069cb7b00e22eec00d801f106226b4646882319ba00443de8cb080af014c038800b0036007c0188009025e015c5c78ba116f612c408181d9078a2be45dd8601106226bc4dc8cdb11b2115c7c18bb7089e2c5a02bc12f0016050c3b5804d00ae0e0488f80d301da027c3078ce10ba622040dd40d3825e072c0a1876b0016015c1c08031001201c40df88bd1aae33842b48bab109a034a02bc133025e050c3b5804d0eba072c018800900e2002c00d8849005e195c02b8551097a2e9c3c6924a80af21240a1876b005e072c02b4143839600c400480710016006c00f941d0326050c1cb950919aa22f45bc8af71e1650544249225005d064ea0e81cb00160e049c08cd501da22f20a1d41d03963bbc0a18849005e015e70c803100e2195c77780110016006c00f920100ae481467e416580620024005801b003e3c2c880414380620024038800b0036007c00788bd1066335c2b48b79206a2bda097d49b025e07640b8412fa93600c4004805300e2002c00d801f17422dec57c8a912aee07641a68381117a0044087c849248a00ba029c0710016006c00f85c100a6087c017812500623b14004844916f22eac1e28cfd13f227ec4da88d922ba2e34a4d867b292a043c7534125904e044e41080de80a7087c02980e7908e19ea029c02f003601c422a8827104220940b380110702014c66791e3107e177443e888100623d9467f86571cce12ec07392a080a7006c0818b6504860e04548810f003e01c422a800b134220fc0188ef70cae049489883c500a5040e0a1843a81bf20fc0b3407181be044c0058b3716362dfc0388bd50036007c097800f20ba256c00381028227209c089812f02cd049e00480268227081408940718036007c0058b7f01be00140188009174a064c0e4800f0812044c0388b1b06de04443b181d9166e0e8c0038a01024e21ec34d8c77247625a461d41278ec60014018801b003e0f143de94c7024e25047968315188a2f4405b81f11bda17f446e823b02c9049e3b1801b003e1024002803100122e941e2895313ea0ebc60f8ced04ea1e2c3288bd3024e40620ecc0050397112401841c9a46a096a0c9c00b0226) (ReplayFast.packedGroup 6 0x247cd8ba08007029c03881370006000400d801f002e002c413804f02ce21247d4802f00820f04008840500662be49b68ed10382256c4b08179000e26d401888912806034c5c794bf1061029e00b81a280a32244019800128fa2be2027c01700ed010600080170022000ca274033806601040008017026e000c038801b109200bc7d4804f0e2e00643ae817f27b622447c88031094e4b4c32b81dd0f16496c4ad89af2312457459980df16f5013e00d801f026e000c00080171f5200440278b2d16222e041a88edd004d013e09b80030002005c7d480112816013c59c8b0b0166009a027c1370002006c00f80171f5200441e0804f150a543a027c01b003e256c00380268083013c0208030809f00cc42480bd005d010641f80328003014409b8003009e000430e84bd0066212401780a70eba333c2b3811b00621f4c0208b82814f013c95981371342211c05340bd801201045bc40a7909200bc02892b3026e01c441f81648003000c027801704fe37dc02892b30036004409b80710016007c0008405078236fc826895d128227b408b875d00af0cf49c340018006013c00b827f00a24acc008813716f22e145bb8af31622002464880311702210c000802e809f005c008804f00a2005c424883f287a015a028c0331c32014405387170c1e4acc2e080170006002c635875d256a0bd426680bd005e037c01894b50b86234c08f804d0b661a24346886b29a22daa06fc01b003e005c008834f0782101409b8071000e195c9228af11296256c35484a524ce12f40dc8a8505e2079411382010672247447e80ee817b04dc0058849108622f2028c0a70c1e31ac0288017029d0146001875d017a005c13f860f256a0bd426681df18d604dc00588bd00a20c74045947f21ce0b8c59d40bda566000c5978137167a005c008801b003e1014038800b296a50f4a9b803115da212401792d30cae4202053c017002204dc00180710016006c00f80a7017a52d43b5943d006254dc14c810f15d902f60018b39026e2cf400b801128162c2c05980311082000c59d40b3802e004400d801f080a000c9698662814f029c05980170022209c411896702cd02ce038801700224acc41394b50062208c0b38849005e195c35480b71f360242053c137097a005c008801b003e0f0420292b3026e01c44138f6d12ba250479688230bfe099c0b34041802e004400d801f080a04dc00180710012195c5d58b311a0a2c52019c133002f0104053859d25661edc06a8137000601c40058827002e4e940198b2d165e2c2c59c8aed055213f4017884902cd00ce00d801f0006029c02080d50f6e4acc00b8df700662bcc57f8aeb26862bd2019c0a7001200c4097800b000604dc053804101aa1edc9598017274a00240188071104e194c84f86a101bd005e02080d50f6e029c9598009006204dc421802f097a00060388653026e0024018859d1082090c3ae9421000600045968b2f1616231c576400180e2194c0018df70b3a508409b800b0036007c413800101662bcc7528b77162214740618017213e26442bf8c9903f21a7c3518e0f0c0e1fdc1e4803281671674a1083c1029a32644e880c306da468457540a7808204dc00180710016006c00f8113014e2cc45bc83c101aa1edc9598af7284237dc2f18b15171a46144ae895f1b0e25044bb8e0f01d627b2053c0410166027c053923b187602f444784cf099a041c0828f2318460b5441693b68167044c005800f0082183c09b800300e2006c00f87b701aa37dc0598031117a4b4c63581f3000e256c91385a327b102ce020813701aa1edc02483d30016003c307832f000601c400d801f1086210412180ed0eba31ac66792b528ba12ec43288630b721cb405b81f102a202cc596415180e2003c01786a1000637dc09b815115e62ddc28e8f670c02135c3044151801e04dc038801b003e168c5038cdc81db00bc35080ed139a323466e8b82822704dc25e40f78226059a02ec847172d010602e804101ee044e4238ba881ef01747a08041808204dc0048031097a049c3db800f026e000c038801b003e3c84410816b162e0fc45c7404180ba01040178849001e3b1c00488430061010631c805d0016209c0208ec502260872020c05d00162a3452d86390ed203dc09b80710036007c413804117562de45d08f3315ee0f040e088210dca059c4dc842d26d10106546805d008200c40058639000601c40a88891001e3ca40b6882112a905b6790800e82a32a3402e876901ee444c0058a5b104e010401881511e42037a0a8c0710036007c41380031bee04dc0a6895d0b46037a0a6c3c1131e25042d089ed1ef20c4a07bc05d00062cc40048031107e000c173405d8f6e0172039d06b0061017609b800300e2006c039800f00ba03dc3ae87e50cf62ccc57c8b8f16f62c5c5dd84db0b4503de00d801f00e6003c09b8003097a20845998b7b162e2edc9dd905c80bb01cc007800300e2006c00f8a8d00ba19ec5998af916f62c5c31b8bb680e704dc00180710016006c00f8849005e0534546957700ba37dc4488031097a4b4c2588657287203dc4f789fb11ee2364825922700e64f6459640738036007c09b8003287227ec46c92d300e201cc5858f8315d901ce005800300364b4c09b801f287227ec46c922713f226d44fa89411bee01c4252807318fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1400486d90961005e000800500121b641c98cd10961004e000800500121b640d08c4880230004382800480130004002839302be0004002800918921dac000800500120fbc4ed88a700260e4c00b4009803e12f4008800b104e00c40048ba5174e1e340138ba1005a059c424802f1d8a27fa016c03100123b1c013c013000243a400780d500ed007e0098005003e1d74a0e401f8002004c00f80310012009c44d8ec7001d009e00080050726478a00fc001000a0e4c45389db07de51cc00bc04f0d05004e0098009006220fc00280110002004c0048031189206840994013800200141c9815f104e03dc00880050002004c0188c4903423b02009c01110e2002c269918517562bdc5d28a351d5a001400d801f273a00bc6e287af136226bc3c687910f1e25dc66d8ba7212e11349ca896b162a1d5c0704005802e0014008c07b001205540004005800a005c00584d30002009c00780131086229ca31802f005a3fa464f882300220e1c8f18033271e1a8426986531b4a26c44c78e5d26762ce2019c18f17a100b60008013114e005c00584d31cbe210c0138f29005e001433d818c8027009c00b803100123d04013800f0026001400b803100122eac5988027001e002c000801b003e2c54411875700220fe41d58ba6804f001400b800b09a6000400d801f10923f4c0138011107e00c4762800916622c541a8804102561d7402b81da804f000444d8849000a0e1c64791e30e8a211c1338027000a005c00584d310aa079a002c0050ec6005c00584d3000213c47189491073e18cc084802c800b002c26980010162005c0028031001200043b18f6b15ee002c0198b1500862cc41b4801b003e001c4958ba725f61d44126822321b62ea2019c00b09a600043b18f6b009611cc04d402d802e00140188009000222c4598800f005a478c5d38763107a006c00f83cb0016134c0258af7013618cc2b492fb162a0da4252402d80ba000200bc0510002005c7e987b71d11005e00b80010ec6524407c8b3b002e0014018803300021d8ca4880f900aa0044278834d00a2006c00f8de513ea25046228e5903fa543a00bc4bd0002005c1a6921b002e0144000802d166e2ed458d83690cf6482c57e402d802e0d3400580010afe014c652802d107e014400086411082017c007406188da11c202fcb3b06d20962029c0510066002c26980010036007c4138031147612c40b38849005e482c32b80d300c1005e02880330016006c00f8827002e1774310802d00a600c451d84b102ce2124017805f0afe195c030d0672871017e0ad8b3680b7016c75e4053908201440928bb8805b18842ee800b00a22c2c58d84b50afe014c02880330036007c018816920d2212432b802e802f0144019800b09a6000400d8017163a017c08a802d02d1017e0198051162e2c2c005801b163612d42bf805f005e025c4218a3a80bf002c2f3801b003e01cc029c841163d005e0288001002e210481b8196802f014c02880330016006c00f882700623b743c68b3300be28ec59b8167109200bc92d8657002d017e02881f480a70144019800100362f744208169257a3962028c0010c1e0144018903700a50146019800b09a600043078e3102620144424802f2416211c7e992bd1c66024402a824313420d3405b800b0036007c6b091911d6e2cda028c03310aa002c26980010c1e38c4098801b003e003c02880c903f6208c00880d500be2bf45e892ff1635017e00780330036007c00584d30002183c718813110aa0144411801101aa07ec0038975134203242bf805f07f22bfc300860f0016010c2d6405f801615fc00d801f000e273c4d784d31342215450e8aeb163a4314a7087c110e621d43df85630ff20a4427d40518002183c718876b29ed00ce00080331136003c0288cd100bb0e1c03b4051800200cc44d800f0016134c05895490002002c26980b10066229c018889b001e208c0088387199e177425888b10036007c0288b33177615fc8349153109a2ee2028c00107ea00ce000875d0016134c05889e318d6335c64785dd27b600447c88485094e07743c58e89104a19c480d8b17176a0fec13380430abe0c2c7d44017935e4572005c01700a22cbc0058b8d001201ec5c980310066003c0008843005e229c21e94631626208c4108f7f171e478c7498b9500be2bd2028c0330002002c00b8b8d001200c4421802f000a2e6403d8b93114e0e4c6248d5307de1d743b581b70d0618cc027c135064d00ce0058017024e2e3200bc017006600440008387015100ce00580170ed200ca020c01b008200c2019c0011136332c019404180124dea019c02700123ad200bc00b057e00041c39229006200249598f408017002c00b80330002294c00095631fca229c0304033802e003c0008a5300360064abb8a91114e0e741c98a3a802f000444d9576801701740058b8f0002003c00b839319aa236c41180110eba1edc06a82aa802f002c5c780010036007c5978017114e22c40188b990066335441180110eba03543db8b9515ea4bfc5894033800210f44118f7e802f002c5c7860f000231f403b400b8002068c1c38a9100ba19ea001c001070e3c64278875d024210bc08e86cb047a12bc92b8a410a6e033c1908f6109960342000c0170022000460280330002209c0278167014e000c08880510062) (ReplayFast.packedGroup 6 0x80a095c22f009608dc09584210455069e45a81d70636069a062c3dd0cde03149fd402180fa07d403e805300a2010401080e11e0a03ac05e861700e204c407f80a9009a0534852865b151202620a6c18d0ba9011e1c4814d008d00860db80e100fa014c0278167001e06ec8ab806100a2010497c8021015108d60c68c1c84672094048422f860a1d9c65e4229a14a3fd402642278ea20dcc03041c992760bda088c5dd0222072460880ff070a0a5c7c542258276001210fc3830262012c1f941df894e00ba0ecc5ab03d9056e3b6815a83a7068c3058e270ad907161be846282bb1f1c6f64149814e014c3298099038207140ec815d03a602dc4d784850206140c4a881df0eca131c31f8d4b029218ea10ec04f026203820e3c1c7043a1f5c4c9421d838e0c5c69a41c7898e41040e340e98eda4762073c09906ca039c069804f01d202a210dc4c72982071e4c98c1c81af10a407c87d5099e035c76541b58ec253e470882e1038d058e0da834d04020d8c05087c481e731d471384c71fea041c6a68d0702c6041402480f281d30e240744217a0523a0205ec07d0179027604e806e842b081c10a410b845e042a10ac22f23e60d1c13481ab05a610e2109c82102cd06c60d8835f0131083e11d810a84130ccc07c830c840b213c002420390420172100c07d03f107ee30b81fa83df185c4c981ef054107ee4c98fd883f307d407540d580e2018403d80a7023e03542bf865724b610d20fac847000907ce412805c83df185c2f6414ba1de07fc71a40358cba052c01a85a083db48aca12834483cf0054953904083cb0dfc86f41e38ea2411a0efc4cd090507763ad82d883b70bfc16f881483b3029c6d4809883a718f482f86e4839b3e1ca2b81070289015e02980a7022217cc02b832300c1071e11b936a82671d8407080eb026608dc16c810719d1033695380cd24e5037607580e1070a37047d081c701b9072e2558e42806b00d44c541c98bba3e7c02b41c58ca638dc6d4416186fe49fc0d4869101fe39cc0b0411d83e207f408e80a8837f0da402741bb904602420dcc05101ce034c4b980a8813f0eec3ec809f1bd106de423800e836b01f402841b186b602441ab80a880f31d9403c41af847601e20d4c69105ba49fa0d3c993078d068e35d8248834318e442941638c721b5a0acc63902c500be0ac802e8337143c01741978cfe00ba0c9c50b005d063e35c802e831b1acc017417f8ce600ba0bcc6c5005d05b6428802e803b00742668f86803719a400d416b9da615e20b4c08f188105963a583f882bf0d64922415b84e23e5a0aac3650369054e308921282a306bc360414f91420ab2014c029091504363b2810c829b1db4a61414586f64bca09bc7cb1e1104d63298e5c82671d841cd4131871247e2097c7c91bd9049603e809a812b01f40544047808e18b404a812482574a9c4b94125846e011c09240e9808e1db407441278c9e00ba092c76d19be03a41198a2e81d308dc34980e923863a3a066c813101e0bfc039400180020332090c00129c5047e0008152823b0004135411b8002453208bc0010351045600094c881eb000407a40ab800202aa089c00104f5044600085f4821f000483f410980022b02081c00129e903e6000867481ef000494840ef800219f2076c0011ea103ae0008f1481cf00045fe40e18002405a06fc0011b2903560008c008143000405040d380024282068c0011de1033e0008ef2819300042f440bd80023d72059c001075102c600088b88153000459140a780022f5a04dc00114a102660008b86812f00041d2409180022d6203dc00117dd01de00088b680e7000445d407180022fd2030c0011735017e000863480bb00045de405780022fea029c001175901460008b3e809f0004582404180022f82018c0010f05007e0008bd7175a007c01885f322ae2e6a018c001003e2f5c5fa8847087a22ec018884702ce1a84019c84d005d00c60008bad0cca10f43e39157173600c442d89f513f2263c4da8d630dc22f842b9879b059e1182018c3c5005b213c0be401f80024ab200dc79324b6293c4d7851f0dc1005e04285f1033616ea009c00117ae2fd45b89225160900460008849005e054c5fa8f250c79003e03e80048017000478b40098f9225ca002c00117d1000e00088b90865000641380130002211c0b3400180ee00040048013108200c4016802f000a006c081801f00221b6400584d30f6e000c423800f002e00cc5dd8af901322eda019c0e70025005e0098009000a007c423800f00021b64aa440138016134c00280090036040c025801f000201040098005009e54240278041000a002400d8103003e002c269803301a60044121802d005e005c4d0805100623bdc32b85b117cd014600280090036040c00880010db20e4c161404f803e07340004041800a002400d8103003e000436c800b09a6113c3ae8003028900ce002800900021b645e940138bde004c22c8cf2802700b400280090036040c00f801100020e4c2f780131f2a214c042889b075a108ca748e03033e0182016c84d1092421400f9054804f422c3c4401f8012001430780010726334400d81030d32004486b82ab0265005e000800500121b641c98827002e059c44d8ce10961005e0048871003e006c00280010206005c008860f21ae0aac03b401f8002)) (q (ReplayFast.packedGroup 6 0x1c4000807b00821e3401080a7008a080402880ab00c204542bf80dd004602a4033813b02fa0a34a6240ab808a080403e81751fea016e01180a8808b01f4002884700fa081403e804501c203ac02d8097009e00e405486dd000201ec028809b00e210f40be8007120e02fc02980c501861514087865b0cda1e4411a844b00c202ac48c8043057a091a05fc04501c203ac02d809700fa00140d1860b1552005411e85ab00024f0c1769041069604142e882e303a60be4198405b81d60384022800100fa01ec02880710042010406e860b03461e3455485ab002a016c0be8067015204840fe8dbd1baa30ac1df89f710ae194405f82870009016e020807b00e2059411280a8808b000403e807b00a2011408e80e101d600e40538071000e0f2c4d7805b00a619948bf8545009e02dc1c280ff1fea0184026857f0be63afc09e405b80e2001c4e789af12ea0384075803901521c5c05381670136167406e8019009e033c03081c90afe1d5c02182ef0832033409c805a819b21cc3df84fa81670a3c0ff8f13063209bc3904097807208a204acea910ae196c5d2407588463e2a011c375037e0142000c001004601f40dc87c70009008e03e81f500fa008c002820105260332011c07d00020804149809500a20da402780dd004100060db8001016601f407080eb00e201440b381dd020e04ac04c80f70046025c02980750cb6540402740238eb6026c03887170fbe05b40a6813302fa1774305804f000e102402980c312b603146b091030a5a008a052c051009e458c02940758d7e022c3ad8f050c2e073c07e81ef0bb2222c03a804d03d204fc6f691f1030e034438740978eb6171c50980190c1617b408c808b0d7e2aa40fd85d50096025c0d5819f1bc60294066815303d60834789833100de06840c280be82a71d6c7e581831bf504663ad860b0bda171c953801528da52244a780cd034204640a986e30f563c0c19841538eb60b6ca3f894f0e7a36ec7e5881304320ac438180be82331d6c2e3801528fe4a9c0b9811902a5060e34288dc8267185c1f38927029902ce000807d00e201440b380a702de195c350812b013203dc67693fb094a27bc05b81f111ee18f428180b301d603840ee8107011a1d6c1658fd111ba544410b81a08257000403e8133025505be03e815b80660012095c005019b118453a8fd08167007c002400180fa07d403e804100a2026c03880b90dba00842ce80e101d6059c30581a300562aa403092a7002a08f446f80cd013203dc059817d000e10244ad918d088e0b940d9812b015207f47968ce70ea2156c2528943127a00143c9865102de30ac64390db0e860f8c271871f1c9e0ff42e884850a5e0d1c2df81e1000104ae010860b15524a9c0d18015047a237c01587670262388c025810504da1754a258118819b038403e80cd02cd02ce30581a304122aa407c81ed002a253c05940d190061c32066c0210172068c305807d000a06ec55485ab03ce00542668c2305fe0d2c1718104817f0ef481e9114817301f40fa80448143148423c897f0329011603e80a700a20104038809b0042059c05c809901ee028403d878d18424e9c4fa89f913f602a44a089b511b2060c07580e11db60c4c09880b703fe013c0e08ed1017e21dc20884d9008a3c042ee8c58814301f40b380410042033407080050e8a436c11380a10375033605c807d00a203ac06692f90009033604c80a7008201c4054953b02e247d205cc0e1004202e4066812102b60452066c07d008202e40288005014e00b4038807b0f1a001c76e89cf015203ac09d8175051a34fc03040b980fa008405c8167019a034408ec20502f9034603e8051008201c46f289f512822a940548293037503360208071000a455c11380cd015102e603e8005109e01f4020915700a201c40be83cb017204746ea40b980fa01c4028817d000e24ac030802100821f7c21e80a70f2a033405481fd01ba013c05c80d0819b0c143b3812a817b02f406640d5817a03520d0c0bd0341007e05e801e802702f40094011817a0042001c0bd000505ae05e9126801702f400540b1817a02c203bc0bd00ed01ce05e807280e302f403840b9817a01c4028817d0796026c0e480f110b2043c6ea89f5017207fc4de816a81e31e5407841c9879619ac05f93fa81a3010c0e440938c3e1d942c980d104563c4c15a82af102e4a9c0e880928437182c10d417782fe1c340bb81270066159472885b484371d9c2f687c71f8e3fc471192731326378c2ea412b8f16015403187c70f3a3d7c39d40b58ece187c2c984f7016a04ac10d422b916a1d940688593203e3c4a095cc751bc64a9a080c5930eca14ea068c7650c3e040494f8049254e043474b82ff002900860688201069a0084095812101d20452095c07d03ea04aa068c07d0042045c05e807d008201c4010807b0f1a014c068806b0cb6215c4fa89bd00a2456c38e84011096043a068c02100fa01ec0958121022a034407580e101423172095c0eb017a01f4020805100a6008403d812b13ea26f4038878d008203846de871b015205d4081412b817a01c43c69165017a01c4958816d02f9008605e807d004204ac04c801f000904ae03e81f5004201f4029822b0206010407580bd014e01842f980710cca014409580a903fa1d44726422b80fa07d40b3800522ae) (ReplayFast.packedGroup 6 0x38405180a503b202343e584cf1a9a031c7128085011206843cf82c90a22128c3c4819d018502260bc8089033616bc0934075801601f4053817d00d6013c03a8099011602440af815a811702740454075852603aa035c07d03ea01f410280eb00d601d407e80e080eb01d406d80ea80eb01ac03e81671042017403a80ec80d706dc06e403b80fa047c053804f0192360a012c0a10049003604f875b008a284c03780a101c602ac0358039003a03940068157019d005e30580d30251001e3b3860b0bda034c00b80070462388c654803b04da264c7898805100e1c2a008c0a30021036e06d83b7016500060e2800081ff537400040fd82c2000207dc1e50001005e00b800081ef04b400040f382460002077d4d500010036006800081d310bc00040e7a2560002071d1cd0001037e13c800081b72c3c00040d999720002042c0850001035693f800081a71a5c00040d182260002067c3e9000103369648000819703bc00040c79f2a0002062d2a50001030e70d8000817f349c00040b987d60002059c51b000102be6998000815b465400040ab99de0002052cf190001028e1bd80008143036c000409f87be000204ec37d000101561bf8000806f1e2c01b8054810304dc040406980d2000204dc001149a2c3c0b58284812f023c3ea8198812700040eb91ee811700043b382371572146a034cf890352471473980ff19ca01a203ac001008e146c693807b238a1af2008c001034e004404581d9011a1f2c26786bb03ba353403a408b8ece05d4182821e811305e474d4087800250940a2406b80020e3c23140098f9200240d2845b08620cec051403180d604ec018407b80020df411b8d270262237c0258215020900be000807b0eb60114509806f01b6065c2de84a7005e08ec8e68ca9245e453a02cc8b500b101ce039829a805f00bc3438587024e52144b781ad2951017e00094dd0e561cc4a6a8f130b7a16d4042832b063e0c84286864b21c1014600080830eb6227c097805100bd020e000875b0159017e11f808b02d203ec3d440298002284c1f5875b008a01bc06d91cd18de00a40cb85bd064e16e42538391005e017c34385c70b9e073203dc75b008a11843b8815c80f31f2404f918280eb02bc038c00106f60d1c66485db0842308a001c0010c16202c88a80030b69009e00087c70c16068c34b8aa90f3e079c266801724321034013402d8002021c17d8db501121f5403685090f121b6c1448a4d005901ae000837b035e064466481ed020a1f54a6340638002018c035868107d501ae00087c7116a182c0318f130606433c6b886ed002e13342e940638002018c3e3860b034644542da90890f120b5c86d874311be42f404285390e464862031c767060a086c2e380630f3a1652034c00124fe1a4411d8083019649e202dc00106fa03a2024cc75038e041c9e180f2808b4f9400040378b261d943e380631f8e0404a3f8962802b011c30f8045006e012408681a10c3e164c3b2817f02ee00540c79488808f000411b837d00f100de00085930eca187c27b90db006e08ec00a80852a223c4c3cf934f00c5011600080190eca011c02240598002024c04384e880a300043e4837b075a05ec91681ad27fe12e2022c0d906fe06bc54c403d80021d941bd81af1f8e04dc01b84c1007a051201cc0010b8e0732016c00106fa042a014c029004a1b8c0168021800212bc2538727004100b6000817f0e6216f419580850b22064c8704029800205fc0ea83ed01b6062c2de91cd03bd009600086e30d95008e000837b00d20fb40c092c7061100860428ede802b000430f80e2802322d4000860b0d2e2aa400885ab083e1aec496907d0da21a041058e1a80230004012837b0c161a5c096841b00da031c36881db1325001e0008211040e3c4c04e4001802201f40288099000e080406983650152013c098800102c60382000c07d0022014400380d30152080404c8365009e04c400080e700c20d3403d807101ee026c0be801500d609140108041022a1e3461080d513ea27bc31189bd1282321c059871d0e3634bc0fb84890a5e037c2018e8e802b01f40288011000e034c054820101320d9410e400780fa042443880e100fa000408b80ed00fa005401180a9001e00b4000807d00f6004404c805100e2001c8ea40238002004443880b100fa02640288071026253e470881b5004605d402793c3080605f4003895b2062029c0a885dd0c1602940194015800201f403d8071002203dc04c8051004202e4020860b03461e349d38c211baa052c5548edb015227d44fd81f7002a02dc09889bd1282236415c804f0e36055475c90e3090a00a42df84d10ca205fc35880592181008ea7c8c0d1cf23842008c00100fa01141008011007248cc054814f004500e60708011008a080403e8075012e00e402d4075808a0804008834d0042019e0d181d8802301f40fa80e100fa059c00880a700020114100807b00a201c421e80390152008c1b48ff523820374030817d00a615fc2f98757000e467433289af139e27d483486eb0832263c35686ab0cce1372008c07d014e0004100807b00e20104033806b0cae08b44fa89ef13f226f447b89b500ea0174008915d246601c4000807b00821e34010859d00a202a40908fc900b2028203ac045040201f403a8023246602a2033c0e100fa))) (q (q (ReplayFast.packedGroup 5 0x208402780a7001a017200fc0e1000a007401880ea803b00cc075804901c10006423801d000203aa00ec07d02ce007c075807d046e00747658202803f01f400580330082007c029865b01d6001c005807d00a6016c0308dcd1c7e017409880f4803f03ac02d80bf016608dc04e81ab03124f0c00f91c5087201ec8b9809b1c15007e002805b006200b200ec07d01f202ca00ac07d000e3a1404c401380fa002c003804100a6040c2284011820a0b2404340098146029406c4007897a001603e80070eb60114002846104420572003c07d03f2002c03e800700a605bc32d801100260184081800900ba178471e4009801601f4003804102de0024008801300c2005408180530cb601e442b89f5131e1684002800d01e9005603e800b00a6029c04a8d790269004e008800902de004c005807d00ba011c04c800700a6196c42b89f9136a005401f8212802b00ec07080550101004e03e8009008e1d940b780071fea00ac263804f01ea352c0a4869b023631dc0824011801601f40048099000e00140db92f9003e02a401b80610206004400680e0802301f4005812500821d440038005003e1b743c9805302de196c3ef804f01ea0dbc02185a118522644078860700c9003603e805501aa035c0344009801601f4004800700a605bc32d885713ea01f44c78005001601f4003805302de196c02092f9007a01340308103026a16842d480a70bba03d405b90d2801306dc070807d001604940038005007a040c03092f9015206dc0b380410f261e54051843d00a605bc32d87df0022076442780a70a8e05f409a86a10be6262c4c88c95131e00d42918c8d11ee181c4d780f1082e331c4e3887b0c7a1b9448c87c30a0a070c23d81e2800f01f4003875b003201140068013002e017400a87c9025e22742fe800904650056003875b008a004c00b80e0802706dc03e81670376002c03e8167001a029c04c80070eb601145098019000201cc3c5879b0026195c35081a124b603ec4d7804f01a2360a009c007003205b4017400d80fa001c509875b008a009405c80e70122003400b81f2801b01f400380190eb6009450980b901c601440b38203000e00643ad8025142602e4071805101ce00a4041804500de171c00e80391f1e030405e879b001a0682003c07d03ea01f4102807d02ce03b4070807d0026001c00a80270009001e03e8007012207cc0038013116a01ac02581a10c16034c02c879f00c5012e305818d02fe053488a85530e1d001e042807d0026022c04881f300d602d40258006802701f4005817d02ce01ac02780a700ea02a4044809908120dbc853801302e102260758075010b) (ReplayFast.packedGroup 4 0x1843ab801301e6013c021836f002a25746c38d8b1042088c02e80170006182c03f80ef0b660bb45548159018a18ea004c0010032006c026800901c2028c00985b703b202bc04787d50d76133c038849700221c9c0564009800a028c009800101260024033820f019a008402f401b838e038200cc00500fa002c003816702fa029c03b801900c2006c04c83c5003a014c01986a10281007603e816701c201f400580a70066195c00980010152037c027836f2069006e002807d0016001c03080a70026008c01986570d42006c0298057028605044d883bf131e30b4073401b802603a40368cad0146036425780ff003607642d580cb01ee14d4324401b80da025a00cc005001601f403b80a702ce004c00c803300a61a8400d80991bde03844f79039191a1ef466e401b800a004c01180e9195a072a009c847109e00140008121003a006c00980328037038403e8167003a007c019817d01d6001403e80070016014c020878d22ca27d44c789bd0cb6000409080a9038e3fd40538111009e1a8469685a1003606f405d848d028d007e003807d001605f40b38041000202a404c8409078a198c0d8836f009e3fd4070401d800a002c003807d02fa059c020878d00020484054801d00c2007c04c840908ae0f1417989f70cc6383c0d8836f1a7a)) (q (ReplayFast.packedGroup 1 0x2404c8409078a00cc00180531bde27ec46c8821002a0174006804e8007002c003807d000a00640be801b001202c40b3809908120f1401980010152) (ReplayFast.packedGroup 0 0x7884f108e03ac005807d02ce05f400080a90032)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1341 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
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
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h53 h58 h59 h64 h115 h122 h125
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2891,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z868,Z3882,Z868,Z868⟩,Z1533,Z2241⟩,⟨⟨(R u71 Z302 71),(R u125 Z3241 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1037,Z3958,Z1037,Z1037⟩,(R u65 Z1679 65),Z2366⟩,⟨⟨Z512,Z3425,Z512,Z512⟩,⟨Z1200,(R Z4027 u53 53),Z1200,Z1200⟩,Z1851,Z2474⟩,⟨⟨(R u70 Z673 70),Z3663,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1405,Z4095,Z1405,Z1405⟩,Z2033,Z2693⟩⟩,⟨⟨⟨Z35,(R u59 (R u57 Z3011 57) 59),Z35,Z35⟩,⟨Z897,Z3907,Z897,Z897⟩,Z1566,Z2261⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3300,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1077 6),Z3976,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1722,Z2385⟩,⟨⟨Z552,Z3498,Z552,Z552⟩,⟨Z1312,Z4044,Z1312,Z1312⟩,(R u6 Z1912 6),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3725,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1421,Z4113,Z1421,Z1421⟩,(R (R Z2138 u41 41) u58 58),Z2784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u125 (R u121 Z3136 121) 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z951,Z3923,Z951,Z951⟩,Z1601,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z434,Z3316,Z434,Z434⟩,⟨(R u7 Z1120 7),Z3992,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u115 Z1775 115),Z2416⟩,⟨⟨Z576,Z3566,Z576,Z576⟩,⟨Z1365,Z4061,Z1365,Z1365⟩,(R u70 Z1950 70),(R (R u115 Z2645 115) u123 123)⟩,⟨⟨Z758,Z3782,Z758,Z758⟩,⟨Z1482,Z4131,Z1482,Z1482⟩,Z2170,Z2815⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3184 u58 58) u64 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3942,Z988,Z988⟩,Z1626,Z2339⟩,⟨⟨Z471,Z3373,Z471,Z471⟩,⟨(R u71 Z1156 71),Z4010,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1825,(R Z2456 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3618,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1385,Z4078,Z1385,Z1385⟩,(R u71 Z1993 71),(R u115 Z2677 115)⟩,⟨⟨Z792,Z3860,Z792,Z792⟩,⟨Z1509,Z4150,Z1509,Z1509⟩,Z2225,Z2860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2899,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z875,Z3895,Z875,Z875⟩,Z1538,Z2247⟩,⟨⟨(R u71 Z310 71),(R u125 Z3251 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1051 u69 69),Z3962,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1696,Z2371⟩,⟨⟨Z521,Z3434,Z521,Z521⟩,⟨Z1212,Z4031,Z1212,Z1212⟩,Z1881,Z2479⟩,⟨⟨(R u70 Z679 70),Z3696,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1409,Z4100,Z1409,Z1409⟩,Z2039,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3078 u58 58) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z922 u51 51),Z3911,(R Z922 u51 51),(R Z922 u51 51)⟩,Z1571,Z2265⟩,⟨⟨(R u1 Z373 1),Z3304,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1093 70),Z3980,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1730,Z2389⟩,⟨⟨Z559,Z3505,Z559,Z559⟩,⟨(R (R Z1319 u89 89) u122 122),Z4048,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u6 Z1921 6),Z2586⟩,⟨⟨(R u71 Z727 71),Z3746,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1427,(R Z4118 u53 53),Z1427,Z1427⟩,(R (R Z2142 u41 41) u58 58),Z2791⟩⟩,⟨⟨⟨Z188,(R u125 (R u121 Z3143 121) 125),Z188,Z188⟩,⟨Z973,(R Z3929 u53 53),Z973,Z973⟩,(R Z1611 u64 64),(R u125 Z2310 125)⟩,⟨⟨Z446,Z3320,Z446,Z446⟩,⟨(R u7 Z1127 7),Z3996,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1783,Z2421⟩,⟨⟨Z580,Z3572,Z580,Z580⟩,⟨(R Z1373 u123 123),Z4065,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u7 Z1962 7),Z2659⟩,⟨⟨Z766,Z3823,Z766,Z766⟩,⟨Z1487,Z4136,Z1487,Z1487⟩,(R Z2192 u41 41),(R u115 Z2837 115)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u125 Z3193 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3946,Z998,Z998⟩,Z1634,Z2343⟩,⟨⟨Z478,Z3380,Z478,Z478⟩,⟨Z1170,Z4014,Z1170,Z1170⟩,Z1832,(R Z2460 u64 64)⟩,⟨⟨(R u6 Z641 6),Z3633,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1389,Z4082,Z1389,Z1389⟩,(R u71 Z2000 71),(R u115 Z2681 115)⟩,⟨⟨(R u65 Z821 65),Z3864,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1513,(R Z4159 u53 53),Z1513,Z1513⟩,Z2229,Z2869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2907,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3899,Z882,Z882⟩,Z1543,Z2253⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3291,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3966,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,Z2377⟩,⟨⟨Z527,Z3441,Z527,Z527⟩,⟨Z1269,Z4035,Z1269,Z1269⟩,Z1890,Z2485⟩,⟨⟨(R u7 Z691 7),Z3712,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1413,Z4104,Z1413,Z1413⟩,Z2051,Z2768⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3098,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u115 Z928 115),Z3915,(R u115 Z928 115),(R u115 Z928 115)⟩,Z1579,Z2269⟩,⟨⟨(R u65 Z399 65),Z3308,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3984,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1741,Z2396⟩,⟨⟨Z563,Z3514,Z563,Z563⟩,⟨(R u59 Z1332 59),Z4052,(R u59 Z1332 59),(R u59 Z1332 59)⟩,(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z735,Z3760,Z735,Z735⟩,⟨(R (R Z1451 u25 25) u61 61),Z4122,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2158,Z2796⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 (R u121 Z3150 121) 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z977,Z3933,Z977,Z977⟩,Z1616,Z2329⟩,⟨⟨Z454,Z3331,Z454,Z454⟩,⟨(R u71 Z1142 71),Z4000,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2429⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1377,Z4069,Z1377,Z1377⟩,(R u7 Z1971 7),Z2663⟩,⟨⟨Z775,Z3828,Z775,Z775⟩,⟨Z1492,Z4140,Z1492,Z1492⟩,Z2214,Z2841⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3211,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3950,Z1002,Z1002⟩,Z1638,Z2351⟩,⟨⟨Z498,Z3386,Z498,Z498⟩,⟨Z1178,Z4018,Z1178,Z1178⟩,Z1837,Z2465⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1393,Z4087,Z1393,Z1393⟩,Z2005,Z2685⟩,⟨⟨Z845,Z3874,Z845,Z845⟩,⟨Z1522,Z4163,Z1522,Z1522⟩,Z2233,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2911,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3903,Z892,Z892⟩,Z1550,Z2257⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3296,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1071 6),Z3972,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1716,Z2381⟩,⟨⟨Z537,Z3470,Z537,Z537⟩,⟨(R (R Z1294 u25 25) u58 58),Z4039,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R Z1902 u69 69),Z2560⟩,⟨⟨(R u7 Z704 7),Z3718,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1417,Z4109,Z1417,Z1417⟩,Z2061,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3102 u122 122) u123 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u115 Z937 115),Z3919,(R u115 Z937 115),(R u115 Z937 115)⟩,Z1584,Z2276⟩,⟨⟨Z424,Z3312,Z424,Z424⟩,⟨Z1110,Z3988,Z1110,Z1110⟩,Z1745,Z2412⟩,⟨⟨Z568,Z3524,Z568,Z568⟩,⟨(R Z1343 u25 25),Z4056,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u70 Z1944 70),(R u115 Z2639 115)⟩,⟨⟨Z749,Z3764,Z749,Z749⟩,⟨(R u125 Z1469 125),(R Z4127 u53 53),(R u125 Z1469 125),(R u125 Z1469 125)⟩,(R (R Z2166 u105 105) u122 122),Z2803⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z981,Z3937,Z981,Z981⟩,Z1622,Z2333⟩,⟨⟨Z463,Z3339,Z463,Z463⟩,⟨(R u71 Z1150 71),(R Z4006 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1821,Z2433⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨Z1381,Z4074,Z1381,Z1381⟩,(R u7 Z1977 7),Z2667⟩,⟨⟨Z786,Z3832,Z786,Z786⟩,⟨Z1497,Z4145,Z1497,Z1497⟩,(R Z2221 u123 123),(R u115 Z2849 115)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3231,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3954,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨Z504,Z3415,Z504,Z504⟩,⟨Z1191,Z4022,Z1191,Z1191⟩,Z1847,Z2470⟩,⟨⟨(R u70 Z664 70),Z3656,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1399,Z4091,Z1399,Z1399⟩,Z2022,Z2689⟩,⟨⟨Z856,Z3878,Z856,Z856⟩,⟨Z1528,Z4167,Z1528,Z1528⟩,Z2237,(R Z2885 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2893,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z870,Z3883,Z870,Z870⟩,Z1534,Z2242⟩,⟨⟨(R u71 Z303 71),Z3245,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1041,Z3959,Z1041,Z1041⟩,(R (R Z1687 u105 105) u113 113),Z2367⟩,⟨⟨Z513,Z3427,Z513,Z513⟩,⟨Z1204,Z4028,Z1204,Z1204⟩,Z1852,Z2475⟩,⟨⟨(R u70 Z674 70),Z3670,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1406,(R Z4097 u53 53),Z1406,Z1406⟩,Z2034,Z2699⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u59 (R u57 Z3012 57) 59),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3908,Z898,Z898⟩,Z1567,Z2262⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3301,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u70 Z1086 70),Z3977,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1724,Z2386⟩,⟨⟨Z553,Z3500,Z553,Z553⟩,⟨(R Z1316 u89 89),Z4045,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1915 6),Z2579⟩,⟨⟨(R u71 Z721 71),Z3733,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1422,Z4114,Z1422,Z1422⟩,(R Z2139 u41 41),Z2785⟩⟩,⟨⟨⟨Z161,(R u125 (R u121 Z3137 121) 125),Z161,Z161⟩,⟨Z962,Z3924,Z962,Z962⟩,Z1608,(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z437,Z3317,Z437,Z437⟩,⟨(R u7 Z1122 7),Z3993,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1777,Z2418⟩,⟨⟨Z577,Z3568,Z577,Z577⟩,⟨(R (R Z1370 u89 89) u123 123),Z4062,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1951 70),(R (R u115 (R Z2646 u113 113) 115) u123 123)⟩,⟨⟨Z760,Z3783,Z760,Z760⟩,⟨Z1483,Z4132,Z1483,Z1483⟩,Z2179,(R (R Z2829 u51 51) u53 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u125 Z3186 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z990,Z3943,Z990,Z990⟩,Z1628,Z2340⟩,⟨⟨Z472,Z3375,Z472,Z472⟩,⟨Z1158,Z4011,Z1158,Z1158⟩,Z1827,Z2457⟩,⟨⟨(R Z630 u69 69),Z3619,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1386,Z4079,Z1386,Z1386⟩,(R u71 Z1994 71),(R u115 Z2678 115)⟩,⟨⟨(R u1 Z795 1),Z3861,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1510,Z4151,Z1510,Z1510⟩,Z2226,Z2862⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3896,Z876,Z876⟩,Z1539,Z2250⟩,⟨⟨(R u71 Z311 71),(R u125 Z3252 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z3963,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1699,Z2372⟩,⟨⟨Z522,Z3436,Z522,Z522⟩,⟨Z1213,Z4032,Z1213,Z1213⟩,Z1883,Z2482⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨Z1410,Z4101,Z1410,Z1410⟩,Z2042,Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3095,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z924 u51 51),Z3912,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1572,Z2266⟩,⟨⟨(R u1 Z379 1),Z3305,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z3981,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1731,Z2390⟩,⟨⟨Z560,Z3509,Z560,Z560⟩,⟨(R (R Z1320 u89 89) u122 122),Z4049,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u6 Z1923 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1428,Z4119,Z1428,Z1428⟩,(R Z2143 u58 58),Z2792⟩⟩,⟨⟨⟨Z189,(R u125 (R u121 Z3144 121) 125),Z189,Z189⟩,⟨Z974,(R Z3930 u53 53),Z974,Z974⟩,(R Z1612 u64 64),(R u125 Z2312 125)⟩,⟨⟨Z450,Z3322,Z450,Z450⟩,⟨(R u7 Z1129 7),Z3997,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u115 Z1784 115),Z2422⟩,⟨⟨Z590,Z3574,Z590,Z590⟩,⟨(R (R Z1374 u89 89) u123 123),Z4066,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u7 Z1965 7),Z2660⟩,⟨⟨Z768,Z3825,Z768,Z768⟩,⟨Z1488,Z4137,Z1488,Z1488⟩,Z2201,(R u115 Z2838 115)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3947,Z999,Z999⟩,Z1635,Z2345⟩,⟨⟨Z481,Z3382,Z481,Z481⟩,⟨Z1172,Z4015,Z1172,Z1172⟩,Z1834,(R Z2461 u64 64)⟩,⟨⟨(R u6 Z642 6),Z3635,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1390,Z4083,Z1390,Z1390⟩,(R u71 Z2002 71),(R u115 Z2682 115)⟩,⟨⟨(R u65 Z824 65),Z3866,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1518,(R Z4160 u53 53),Z1518,Z1518⟩,Z2230,Z2871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2908,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3900,Z884,Z884⟩,Z1544,Z2254⟩,⟨⟨Z315,Z3292,Z315,Z315⟩,⟨(R u6 Z1063 6),(R Z3969 u53 53),(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,Z2378⟩,⟨⟨Z528,Z3443,Z528,Z528⟩,⟨(R (R Z1291 u25 25) u58 58),Z4036,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,Z1895,Z2486⟩,⟨⟨(R u7 Z695 7),Z3713,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4105,Z1414,Z1414⟩,Z2054,Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3099 u122 122) u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z929,Z3916,Z929,Z929⟩,Z1581,Z2271⟩,⟨⟨(R u65 Z405 65),Z3309,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1102 70),Z3985,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,Z2409⟩,⟨⟨Z565,Z3515,Z565,Z565⟩,⟨Z1339,Z4053,Z1339,Z1339⟩,(R u70 Z1938 70),(R u115 Z2626 115)⟩,⟨⟨Z739,Z3761,Z739,Z739⟩,⟨(R (R Z1453 u25 25) u61 61),Z4123,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2161,Z2797⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 Z3155 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z978,Z3934,Z978,Z978⟩,Z1617,Z2330⟩,⟨⟨Z457,Z3333,Z457,Z457⟩,⟨(R u71 Z1144 71),Z4001,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1799,Z2430⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,⟨Z1378,Z4070,Z1378,Z1378⟩,(R u7 Z1973 7),Z2664⟩,⟨⟨Z777,Z3829,Z777,Z777⟩,⟨Z1493,(R Z4142 u53 53),Z1493,Z1493⟩,(R (R Z2217 u105 105) u123 123),(R u115 Z2843 115)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u59 Z3228 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3951,Z1003,Z1003⟩,Z1639,Z2356⟩,⟨⟨Z500,Z3388,Z500,Z500⟩,⟨Z1181,Z4019,Z1181,Z1181⟩,Z1839,Z2466⟩,⟨⟨(R u6 Z651 6),Z3647,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1394,Z4088,Z1394,Z1394⟩,Z2011,Z2686⟩,⟨⟨Z847,Z3875,Z847,Z847⟩,⟨Z1523,Z4164,Z1523,Z1523⟩,Z2234,Z2882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u59 (R u57 Z3000 57) 59),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3904,Z894,Z894⟩,Z1561,Z2258⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3297,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1073 6),Z3973,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1718,Z2382⟩,⟨⟨Z540,Z3472,Z540,Z540⟩,⟨(R Z1295 u58 58),Z4040,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R Z1903 u69 69),(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R u7 Z706 7),Z3719,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1418,Z4110,Z1418,Z1418⟩,Z2063,Z2780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3103 u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u115 Z939 115),Z3920,(R u115 Z939 115),(R u115 Z939 115)⟩,Z1586,Z2280⟩,⟨⟨Z425,Z3313,Z425,Z425⟩,⟨(R u7 Z1113 7),Z3989,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1746,Z2413⟩,⟨⟨Z569,Z3546,Z569,Z569⟩,⟨Z1353,(R Z4058 u53 53),Z1353,Z1353⟩,(R u70 Z1946 70),(R (R u115 (R Z2641 u113 113) 115) u123 123)⟩,⟨⟨Z751,Z3776,Z751,Z751⟩,⟨(R u125 Z1470 125),Z4128,(R u125 Z1470 125),(R u125 Z1470 125)⟩,(R (R Z2167 u105 105) u122 122),Z2805⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z982,Z3938,Z982,Z982⟩,Z1623,Z2335⟩,⟨⟨Z466,Z3341,Z466,Z466⟩,⟨(R u71 Z1152 71),Z4007,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1822,Z2434⟩,⟨⟨Z618,Z3615,Z618,Z618⟩,⟨Z1382,Z4075,Z1382,Z1382⟩,(R u7 Z1978 7),(R u115 Z2674 115)⟩,⟨⟨Z787,Z3854,Z787,Z787⟩,⟨Z1499,Z4146,Z1499,Z1499⟩,(R (R Z2222 u105 105) u123 123),(R u115 Z2850 115)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3235 u61 61) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1031,Z3955,Z1031,Z1031⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨Z506,Z3417,Z506,Z506⟩,⟨Z1194,Z4023,Z1194,Z1194⟩,Z1848,Z2471⟩,⟨⟨(R u70 Z667 70),Z3658,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1402,Z4092,Z1402,Z1402⟩,Z2023,Z2690⟩,⟨⟨Z858,Z3879,Z858,Z858⟩,Z1529,Z2238,Z2887⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2894,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3885,Z872,Z872⟩,Z1535,Z2243⟩,⟨⟨(R u71 Z308 71),Z3246,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1043,Z3960,Z1043,Z1043⟩,Z1693,Z2368⟩,⟨⟨Z516,Z3432,Z516,Z516⟩,⟨Z1207,Z4029,Z1207,Z1207⟩,(R (R Z1875 u5 5) u53 53),Z2477⟩,⟨⟨(R u70 Z676 70),Z3689,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1407,Z4098,Z1407,Z1407⟩,Z2035,(R u125 Z2728 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u59 (R u57 Z3015 57) 59),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z903,Z3909,Z903,Z903⟩,Z1569,Z2263⟩,⟨⟨Z368,Z3302,Z368,Z368⟩,⟨(R u70 Z1089 70),Z3978,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1725,Z2387⟩,⟨⟨Z556,Z3501,Z556,Z556⟩,⟨(R (R Z1317 u89 89) u122 122),Z4046,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1918 6),Z2580⟩,⟨⟨(R u71 Z723 71),Z3735,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1424,Z4115,Z1424,Z1424⟩,(R (R Z2140 u41 41) u58 58),Z2786⟩⟩,⟨⟨⟨Z164,(R u125 (R u121 Z3138 121) 125),Z164,Z164⟩,⟨Z970,Z3925,Z970,Z970⟩,(R Z1609 u64 64),Z2304⟩,⟨⟨Z440,Z3318,Z440,Z440⟩,⟨(R u7 Z1124 7),Z3994,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u115 Z1778 115),Z2419⟩,⟨⟨Z578,Z3569,Z578,Z578⟩,⟨(R (R Z1371 u89 89) u123 123),Z4063,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1952,Z2647⟩,⟨⟨Z761,Z3816,Z761,Z761⟩,⟨Z1485,Z4133,Z1485,Z1485⟩,(R u59 Z2180 59),(R (R Z2832 u51 51) u53 53)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u125 Z3187 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3944,Z992,Z992⟩,Z1629,Z2341⟩,⟨⟨Z473,Z3376,Z473,Z473⟩,⟨Z1163,Z4012,Z1163,Z1163⟩,Z1828,(R Z2458 u64 64)⟩,⟨⟨Z633,Z3620,Z633,Z633⟩,⟨Z1387,Z4080,Z1387,Z1387⟩,(R u71 Z1997 71),(R u115 Z2679 115)⟩,⟨⟨(R u1 Z798 1),Z3862,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1511,Z4152,Z1511,Z1511⟩,Z2227,Z2863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2903,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3897,Z878,Z878⟩,Z1540,Z2251⟩,⟨⟨(R u71 Z312 71),(R u125 Z3253 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z3964,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1701,Z2374⟩,⟨⟨Z525,Z3437,Z525,Z525⟩,⟨Z1214,Z4033,Z1214,Z1214⟩,Z1884,Z2483⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨Z1411,Z4102,Z1411,Z1411⟩,Z2043,Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z3913,Z925,Z925⟩,Z1573,Z2267⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3306,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u70 Z1097 70),Z3982,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1733,Z2392⟩,⟨⟨Z561,Z3510,Z561,Z561⟩,⟨(R Z1321 u122 122),Z4050,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1924 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 Z730 71),Z3758,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1431,Z4120,Z1431,Z1431⟩,Z2154,Z2793⟩⟩,⟨⟨⟨Z190,(R u125 (R u121 Z3148 121) 125),Z190,Z190⟩,⟨Z975,Z3931,Z975,Z975⟩,(R Z1613 u64 64),(R u125 Z2318 125)⟩,⟨⟨Z451,Z3324,Z451,Z451⟩,⟨(R u7 Z1130 7),Z3998,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u115 Z1786 115),Z2425⟩,⟨⟨Z599,Z3581,Z599,Z599⟩,⟨Z1375,Z4067,Z1375,Z1375⟩,(R u7 Z1967 7),Z2661⟩,⟨⟨Z771,Z3826,Z771,Z771⟩,⟨Z1490,Z4138,Z1490,Z1490⟩,Z2203,(R u115 Z2839 115)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3200,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3948,Z1000,Z1000⟩,Z1636,Z2346⟩,⟨⟨Z484,Z3384,Z484,Z484⟩,⟨Z1174,Z4016,Z1174,Z1174⟩,Z1835,Z2463⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1391,(R Z4085 u53 53),Z1391,Z1391⟩,(R u71 Z2003 71),(R u115 Z2683 115)⟩,⟨⟨(R u65 Z830 65),Z3868,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1519,(R Z4161 u53 53),Z1519,Z1519⟩,Z2231,Z2875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2909,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3901,Z886,Z886⟩,Z1547,Z2255⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3293,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1067 6),(R Z3970 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2379⟩,⟨⟨Z533,Z3446,Z533,Z533⟩,⟨(R (R Z1292 u25 25) u58 58),Z4037,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R Z1900 u69 69),Z2487⟩,⟨⟨(R u7 Z697 7),Z3715,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4106,Z1415,Z1415⟩,Z2059,Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3100 u122 122) u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u115 Z931 115),Z3917,(R u115 Z931 115),(R u115 Z931 115)⟩,Z1582,Z2274⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3310,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1103 70),Z3986,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1743,Z2410⟩,⟨⟨Z566,Z3517,Z566,Z566⟩,⟨(R u59 Z1341 59),Z4054,(R u59 Z1341 59),(R u59 Z1341 59)⟩,(R u70 Z1940 70),(R u115 Z2627 115)⟩,⟨⟨Z745,Z3762,Z745,Z745⟩,⟨(R (R Z1454 u25 25) u61 61),Z4124,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,(R (R Z2164 u105 105) u122 122),Z2800⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3158,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3935,Z979,Z979⟩,Z1618,Z2331⟩,⟨⟨Z459,Z3335,Z459,Z459⟩,⟨(R u71 Z1146 71),Z4002,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1810,Z2431⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨Z1379,(R Z4072 u53 53),Z1379,Z1379⟩,(R u7 Z1974 7),Z2665⟩,⟨⟨Z781,Z3830,Z781,Z781⟩,⟨Z1494,Z4143,Z1494,Z1494⟩,(R (R Z2219 u105 105) u123 123),(R u115 Z2844 115)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u59 Z3229 59),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3952,Z1004,Z1004⟩,Z1640,Z2357⟩,⟨⟨Z501,Z3390,Z501,Z501⟩,⟨Z1186,Z4020,Z1186,Z1186⟩,Z1841,Z2467⟩,⟨⟨(R u6 Z653 6),Z3653,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4089,Z1395,Z1395⟩,Z2016,Z2687⟩,⟨⟨Z849,Z3876,Z849,Z849⟩,⟨Z1525,Z4165,Z1525,Z1525⟩,Z2235,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u59 (R u57 Z3002 57) 59),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3905,Z895,Z895⟩,Z1562,Z2259⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3298,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1074 6),Z3974,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1720,Z2383⟩,⟨⟨Z550,Z3488,Z550,Z550⟩,⟨Z1307,Z4041,Z1307,Z1307⟩,Z1905,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u71 Z714 71),Z3721,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1419,Z4111,Z1419,Z1419⟩,Z2117,Z2782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3104 u122 122),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u115 Z942 115),Z3921,(R u115 Z942 115),(R u115 Z942 115)⟩,Z1587,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z431,Z3314,Z431,Z431⟩,⟨(R u7 Z1116 7),Z3990,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1772 u51 51),Z2414⟩,⟨⟨Z574,Z3563,Z574,Z574⟩,⟨Z1354,Z4059,Z1354,Z1354⟩,(R u70 Z1947 70),(R (R u115 (R Z2642 u113 113) 115) u123 123)⟩,⟨⟨Z752,Z3778,Z752,Z752⟩,⟨(R Z1475 u89 89),Z4129,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R (R Z2168 u105 105) u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z3182 u61 61) u64 64),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z984,Z3940,Z984,Z984⟩,Z1624,Z2336⟩,⟨⟨Z468,Z3352,Z468,Z468⟩,⟨(R u71 Z1153 71),Z4008,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1823,Z2435⟩,⟨⟨Z619,Z3616,Z619,Z619⟩,⟨Z1383,Z4076,Z1383,Z1383⟩,(R u71 Z1988 71),(R u115 Z2675 115)⟩,⟨⟨Z789,Z3858,Z789,Z789⟩,⟨Z1500,(R Z4148 u53 53),Z1500,Z1500⟩,Z2223,Z2856⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3239 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,(R u65 Z1670 65),Z2361⟩,⟨⟨Z507,Z3422,Z507,Z507⟩,⟨Z1196,Z4024,Z1196,Z1196⟩,Z1849,Z2472⟩,⟨⟨(R u70 Z668 70),Z3660,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1403,Z4093,Z1403,Z1403⟩,Z2025,Z2691⟩,⟨⟨Z860,Z3880,Z860,Z860⟩,Z1530,Z2239,Z2888⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3886,Z873,Z873⟩,Z1536,Z2246⟩,⟨⟨(R u71 Z309 71),Z3247,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1045,Z3961,Z1045,Z1045⟩,Z1695,Z2369⟩,⟨⟨Z519,Z3433,Z519,Z519⟩,⟨Z1210,Z4030,Z1210,Z1210⟩,Z1879,Z2478⟩,⟨⟨(R u70 Z677 70),Z3690,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1408,Z4099,Z1408,Z1408⟩,Z2038,(R u125 Z2735 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3052,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z921 u51 51),Z3910,(R Z921 u51 51),(R Z921 u51 51)⟩,Z1570,Z2264⟩,⟨⟨(R u1 Z370 1),Z3303,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1091 70),Z3979,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1727,Z2388⟩,⟨⟨Z557,Z3503,Z557,Z557⟩,⟨(R (R Z1318 u89 89) u122 122),Z4047,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1920 6),Z2583⟩,⟨⟨(R u71 Z726 71),Z3737,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1426,Z4116,Z1426,Z1426⟩,(R (R Z2141 u41 41) u58 58),Z2790⟩⟩,⟨⟨⟨Z187,(R u125 (R u121 Z3142 121) 125),Z187,Z187⟩,⟨Z972,Z3926,Z972,Z972⟩,(R Z1610 u64 64),(R u125 Z2305 125)⟩,⟨⟨Z443,Z3319,Z443,Z443⟩,⟨(R u7 Z1126 7),Z3995,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u115 Z1780 115),Z2420⟩,⟨⟨Z579,Z3570,Z579,Z579⟩,⟨(R (R Z1372 u89 89) u123 123),Z4064,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,Z1958,Z2658⟩,⟨⟨Z763,Z3818,Z763,Z763⟩,⟨Z1486,(R Z4135 u53 53),Z1486,Z1486⟩,Z2188,(R u115 Z2833 115)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u125 Z3188 125),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z995,Z3945,Z995,Z995⟩,Z1632,Z2342⟩,⟨⟨Z474,Z3378,Z474,Z474⟩,⟨Z1168,Z4013,Z1168,Z1168⟩,Z1830,(R Z2459 u64 64)⟩,⟨⟨(R u6 Z638 6),Z3632,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1388,Z4081,Z1388,Z1388⟩,(R u71 Z1999 71),(R u115 Z2680 115)⟩,⟨⟨(R u1 Z804 1),Z3863,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1512,(R Z4158 u53 53),Z1512,Z1512⟩,Z2228,Z2865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2906,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3898,Z880,Z880⟩,Z1541,Z2252⟩,⟨⟨(R u71 Z313 71),(R Z3262 u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3965,Z1057,Z1057⟩,Z1704,Z2376⟩,⟨⟨Z526,Z3439,Z526,Z526⟩,⟨Z1215,Z4034,Z1215,Z1215⟩,Z1889,Z2484⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1412,Z4103,Z1412,Z1412⟩,Z2045,Z2767⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3097,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z3914,Z926,Z926⟩,Z1578,Z2268⟩,⟨⟨(R u65 Z396 65),Z3307,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1099 70),Z3983,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1736,Z2394⟩,⟨⟨Z562,Z3512,Z562,Z562⟩,⟨Z1322,Z4051,Z1322,Z1322⟩,(R u6 Z1925 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z732 71),Z3759,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4121,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2156,Z2794⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3149 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z976,Z3932,Z976,Z976⟩,Z1614,(R Z2324 u105 105)⟩,⟨⟨Z453,Z3328,Z453,Z453⟩,⟨(R u71 Z1139 71),Z3999,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u115 Z1789 115),Z2427⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1376,Z4068,Z1376,Z1376⟩,(R u7 Z1968 7),Z2662⟩,⟨⟨Z772,Z3827,Z772,Z772⟩,⟨Z1491,Z4139,Z1491,Z1491⟩,Z2205,Z2840⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3210 u122 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3949,Z1001,Z1001⟩,Z1637,Z2348⟩,⟨⟨Z496,Z3385,Z496,Z496⟩,⟨Z1176,Z4017,Z1176,Z1176⟩,Z1836,Z2464⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1392,Z4086,Z1392,Z1392⟩,(R u71 Z2004 71),Z2684⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3873,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1520,Z4162,Z1520,Z1520⟩,Z2232,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2910,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3902,Z889,Z889⟩,Z1549,Z2256⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3295,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1069 6),Z3971,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1715,Z2380⟩,⟨⟨Z534,Z3469,Z534,Z534⟩,⟨(R (R Z1293 u25 25) u58 58),Z4038,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R Z1901 u69 69),Z2541⟩,⟨⟨(R u7 Z703 7),Z3716,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1416,(R Z4108 u53 53),Z1416,Z1416⟩,Z2060,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3101 u122 122) u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u115 Z933 115),Z3918,(R u115 Z933 115),(R u115 Z933 115)⟩,Z1583,Z2275⟩,⟨⟨Z421,Z3311,Z421,Z421⟩,⟨Z1105,Z3987,Z1105,Z1105⟩,Z1744,Z2411⟩,⟨⟨Z567,Z3519,Z567,Z567⟩,⟨(R u59 Z1342 59),Z4055,(R u59 Z1342 59),(R u59 Z1342 59)⟩,(R u70 Z1941 70),(R u115 Z2630 115)⟩,⟨⟨Z746,Z3763,Z746,Z746⟩,⟨(R u125 Z1458 125),Z4125,(R u125 Z1458 125),(R u125 Z1458 125)⟩,(R Z2165 u105 105),Z2801⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z980,Z3936,Z980,Z980⟩,Z1619,Z2332⟩,⟨⟨Z460,Z3337,Z460,Z460⟩,⟨(R u71 Z1148 71),(R Z4005 u53 53),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1820,Z2432⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1380,Z4073,Z1380,Z1380⟩,(R u7 Z1976 7),Z2666⟩,⟨⟨Z784,Z3831,Z784,Z784⟩,⟨Z1496,Z4144,Z1496,Z1496⟩,(R (R Z2220 u105 105) u123 123),(R u115 Z2845 115)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u59 Z3230 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1006,Z3953,Z1006,Z1006⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z503,Z3403,Z503,Z503⟩,⟨Z1187,Z4021,Z1187,Z1187⟩,Z1846,Z2469⟩,⟨⟨(R u70 Z661 70),Z3654,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1398,Z4090,Z1398,Z1398⟩,Z2019,Z2688⟩,⟨⟨Z854,Z3877,Z854,Z854⟩,⟨Z1526,Z4166,Z1526,Z1526⟩,Z2236,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u59 (R u57 Z3003 57) 59),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3906,Z896,Z896⟩,Z1565,Z2260⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3299,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1076 6),Z3975,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1721,Z2384⟩,⟨⟨Z551,Z3495,Z551,Z551⟩,⟨Z1309,(R Z4043 u53 53),Z1309,Z1309⟩,(R u6 Z1909 6),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u71 Z717 71),Z3724,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1420,Z4112,Z1420,Z1420⟩,Z2135,Z2783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u125 (R u121 Z3132 121) 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z3922,Z945,Z945⟩,Z1595,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z433,Z3315,Z433,Z433⟩,⟨(R u7 Z1118 7),Z3991,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1774,Z2415⟩,⟨⟨Z575,Z3564,Z575,Z575⟩,⟨Z1356,Z4060,Z1356,Z1356⟩,(R u70 Z1949 70),(R (R u115 (R Z2644 u113 113) 115) u123 123)⟩,⟨⟨Z755,Z3780,Z755,Z755⟩,⟨Z1481,Z4130,Z1481,Z1481⟩,(R Z2169 u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R Z3183 u58 58) u61 61),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z987,Z3941,Z987,Z987⟩,Z1625,Z2337⟩,⟨⟨Z469,Z3372,Z469,Z469⟩,⟨(R u71 Z1155 71),Z4009,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1824,Z2450⟩,⟨⟨(R Z627 u69 69),Z3617,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1384,Z4077,Z1384,Z1384⟩,(R u71 Z1991 71),(R u115 Z2676 115)⟩,⟨⟨Z791,Z3859,Z791,Z791⟩,⟨Z1508,Z4149,Z1508,Z1508⟩,Z2224,Z2859⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 Z3240 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1035,Z3957,Z1035,Z1035⟩,(R u65 Z1673 65),Z2362⟩,⟨⟨Z510,Z3424,Z510,Z510⟩,⟨Z1198,Z4025,Z1198,Z1198⟩,Z1850,Z2473⟩,⟨⟨(R u70 Z670 70),Z3661,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1404,Z4094,Z1404,Z1404⟩,Z2028,Z2692⟩,⟨⟨Z863,Z3881,Z863,Z863⟩,Z1531,Z2240,Z2889⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
