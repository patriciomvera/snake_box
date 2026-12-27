import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2437860 : Store4 := (node (node (node (node (node (lf 1204359) (lf 139104396091565) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 3219847) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200686117023) (lf 1573046) (lf 140200686117023) (lf 140200686117023)) (lf 15034163412)) (node (node (lf 1679517) (lf 140203773452495) (lf 1679517) (lf 1679517)) (node (lf 15906218149) (lf 3514795) (lf 15906218149) (lf 15906218149)) (node (lf 13624713411) (lf 14631305306) (lf 13624713411) (lf 13624713411)) (lf 123709890977997)) (node (node (lf 99516339626131) (lf 8389615707) (lf 99516339626131) (lf 99516339626131)) (node (lf 1499302) (lf 1572997) (lf 1499302) (lf 1499302)) (node (lf 981897982156300482) (lf 16913318012) (lf 981897982156300482) (lf 981897982156300482)) (lf 123710025195679)) (node (node (lf 12819112095) (lf 1720444884831944766) (lf 12819112095) (lf 12819112095)) (node (lf 139100906021021) (lf 1474728) (lf 139100906021021) (lf 139100906021021)) (lf 14966972615) (lf 130857387475110))) (node (node (node (lf 873787397950718084) (lf 140203907735787) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 96768366002340) (lf 3277117) (lf 96768366002340) (lf 96768366002340)) (node (lf 140200551866543) (lf 15033876576) (lf 140200551866543) (lf 140200551866543)) (lf 104576584825608357357961242)) (node (node (lf 1302663) (lf 1085498367919390896) (lf 1302663) (lf 1302663)) (node (lf 12819226791) (lf 3449251) (lf 12819226791) (lf 12819226791)) (node (lf 1630279) (lf 16913006716) (lf 1630279) (lf 1630279)) (lf 139103053766861)) (node (node (lf 120409073901723) (lf 8523833403) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064487963) (lf 1491079) (lf 33539064487963) (lf 33539064487963)) (node (lf 13758980293) (lf 16913399932) (lf 13758980293) (lf 13758980293)) (lf 140202699612319)) (node (node (lf 106113677910173) (lf 1153061708313116862) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 14631108698) (lf 139101174472861) (lf 139101174472861)) (lf 132505178595529) (lf 130307900137643))) (node (node (node (lf 1351813) (lf 132507192058063) (lf 1351813) (lf 1351813)) (node (lf 129205167038635) (lf 3359067) (lf 129205167038635) (lf 129205167038635)) (node (lf 7084410014100092207262) (lf 16912924796) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 120960977551514)) (node (node (lf 1695903) (lf 811091) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 3441021) (lf 132504104607919) (lf 132504104607919)) (node (lf 972891882211819716) (lf 15436824666) (lf 972891882211819716) (lf 972891882211819716)) (lf 1826911)) (node (node (lf 10805813403) (lf 1711436586065690716) (lf 10805813403) (lf 10805813403)) (node (lf 104466155389082) (lf 1376273) (lf 104466155389082) (lf 104466155389082)) (lf 15906611405) (lf 193520556818524)) (node (node (lf 11476983971) (lf 141304359002305) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405495) (lf 16912810108) (lf 106115691405495) (lf 106115691405495)) (lf 132506252353737) (lf 130857655943338))) (node (node (node (lf 1630343) (lf 140203773485287) (lf 1630343) (lf 1630343)) (node (lf 7315365933) (lf 3375457) (lf 7315365933) (lf 7315365933)) (node (lf 1153027620231151776) (lf 138550948364346) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 68725987057755)) (node (node (lf 1187977) (lf 2072757) (lf 1187977) (lf 1187977)) (node (lf 132504104607913) (lf 3441023) (lf 132504104607913) (lf 132504104607913)) (node (lf 120410416455883) (lf 139652607492186) (lf 120410416455883) (lf 120410416455883)) (lf 69825498701903)) (node (node (lf 12684894365) (lf 141304224653533) (lf 12684894365) (lf 12684894365)) (node (lf 106115557187765) (lf 1572881) (lf 106115557187765) (lf 106115557187765)) (lf 14966989007) (lf 9445746396616225063072)) (node (node (lf 100616656707747) (lf 141304224686273) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691372719) (lf 1638580) (lf 106115691372719) (lf 106115691372719)) (lf 1531274456545771588) (lf 139104396091627)))) (node (node (node (node (lf 1335431) (lf 1135037413930401964) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 3195149) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309487) (lf 1638582) (lf 105015911309487) (lf 105015911309487)) (lf 14564360392)) (node (node (lf 1679533) (lf 140203773452463) (lf 1679533) (lf 1679533)) (node (lf 15906349229) (lf 3285391) (lf 15906349229) (lf 15906349229)) (node (lf 13624729795) (lf 15033958496) (lf 13624729795) (lf 13624729795)) (lf 123709890977949)) (node (node (lf 954848892909928580) (lf 8389615675) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12752183462) (lf 1884165) (lf 12752183462) (lf 12752183462)) (node (lf 1053955576194228418) (lf 17047535742) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 140202833862863)) (node (node (lf 14966595743) (lf 140754603065566) (lf 14966595743) (lf 14966595743)) (node (lf 106115557138605) (lf 1491112) (lf 106115557138605) (lf 106115557138605)) (lf 16040714439) (lf 15503769766))) (node (node (node (lf 565253) (lf 132507192090831) (lf 565253) (lf 565253)) (node (lf 92919873962120) (lf 3424597) (lf 92919873962120) (lf 92919873962120)) (node (lf 140200551866527) (lf 1884342) (lf 140200551866527) (lf 140200551866527)) (lf 122060556427466)) (node (node (lf 1433735) (lf 9445818464107209818288) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 3375485) (lf 16040452263) (lf 16040452263)) (node (lf 127007083520195) (lf 17047224446) (lf 127007083520195) (lf 127007083520195)) (lf 139103053766813)) (node (node (lf 120409073868947) (lf 8255266907) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466222637226) (lf 1572999) (lf 104466222637226) (lf 104466222637226)) (node (lf 14832738507) (lf 17047617662) (lf 14832738507) (lf 14832738507)) (lf 1008928926708908190)) (node (node (lf 123708011454623) (lf 1153061708313116862) (lf 123708011454623) (lf 123708011454623)) (node (lf 9298010295745849426076) (lf 1884328) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 132506252353743) (lf 130857723322570))) (node (node (node (lf 1613957) (lf 132507192058031) (lf 1613957) (lf 1613957)) (node (lf 129205167055019) (lf 3391835) (lf 129205167055019) (lf 129205167055019)) (node (lf 9371810785588483047582) (lf 17047142526) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 122060489179290)) (node (node (lf 1695919) (lf 679987) (lf 1695919) (lf 1695919)) (node (lf 106114751766697) (lf 3506557) (lf 106114751766697) (lf 106114751766697)) (node (lf 972891882211819656) (lf 128657491050586) (lf 972891882211819656) (lf 972891882211819656)) (lf 6510338139)) (node (node (lf 10537361557) (lf 1711436586065690684) (lf 10537361557) (lf 10537361557)) (node (lf 1548349) (lf 1376401) (lf 1548349) (lf 1548349)) (lf 6376005711) (lf 193520556818512)) (node (node (lf 93469629776035) (lf 141304358904033) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115691405487) (lf 17047027838) (lf 106115691405487) (lf 106115691405487)) (lf 696403) (lf 1941613))) (node (node (node (lf 900799099506311300) (lf 131407411994799) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12684992683) (lf 3408225) (lf 12684992683) (lf 12684992683)) (node (lf 9445602264933595480224) (lf 139650460008506) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 68725718605909)) (node (node (lf 1319057) (lf 1745077) (lf 1319057) (lf 1319057)) (node (lf 103366241058964) (lf 3506559) (lf 103366241058964) (lf 103366241058964)) (node (lf 129207314784459) (lf 15436873824) (lf 129207314784459) (lf 129207314784459)) (lf 8523604059)) (node (node (lf 14832378013) (lf 141304224522429) (lf 14832378013) (lf 14832378013)) (node (lf 106115557187757) (lf 1884177) (lf 106115557187757) (lf 106115557187757)) (lf 13893198023) (lf 876643)) (node (node (lf 127004935774371) (lf 141304224555201) (lf 127004935774371) (lf 127004935774371)) (node (lf 106115691372703) (lf 1884340) (lf 106115691372703) (lf 106115691372703)) (lf 186923151433810) (lf 132507057873101)))) (node (node (node (node (lf 1597575) (lf 1957999) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 3260685) (lf 92919941079177) (lf 92919941079177)) (node (lf 105015911309471) (lf 14228570196) (lf 105015911309471) (lf 105015911309471)) (lf 1794139)) (node (node (lf 918828892453732484) (lf 141303419347153) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11745452199) (lf 3359091) (lf 11745452199) (lf 11745452199)) (node (lf 1613893) (lf 1884352) (lf 1613893) (lf 1613893)) (lf 121510733455565)) (node (node (lf 1269787) (lf 8523833451) (lf 1269787) (lf 1269787)) (node (lf 12752183462) (lf 1884293) (lf 12752183462) (lf 12752183462)) (node (lf 7315529805) (lf 138554169589866) (lf 7315529805) (lf 7315529805)) (lf 140202833862815)) (node (node (lf 12819095707) (lf 140754603065534) (lf 12819095707) (lf 12819095707)) (node (lf 106115557138589) (lf 1573032) (lf 106115557138589) (lf 106115557138589)) (lf 16040845519) (lf 130857387475110))) (node (node (node (lf 1122437) (lf 132507192090799) (lf 1122437) (lf 1122437)) (node (lf 96768366002312) (lf 3408215) (lf 96768366002312) (lf 96768366002312)) (node (lf 140200551833775) (lf 15704965226) (lf 140200551833775) (lf 140200551833775)) (lf 122060556427418)) (node (node (lf 1695879) (lf 1153054011731607728) (lf 1695879) (lf 1695879)) (node (lf 16040583343) (lf 3391869) (lf 16040583343) (lf 16040583343)) (node (lf 127007486189767) (lf 1884360) (lf 127007486189767) (lf 127007486189767)) (lf 139103322218653)) (node (node (lf 837756402579759250) (lf 8255135803) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466222637210) (lf 1884295) (lf 104466222637210) (lf 104466222637210)) (node (lf 15906480331) (lf 139654889193596) (lf 15906480331) (lf 15906480331)) (lf 1144037465621381278)) (node (node (lf 123708011454621) (lf 140203706269886) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564735) (lf 15704850538) (lf 1564735) (lf 1564735)) (lf 132505178579145) (lf 130857723322538))) (node (node (node (lf 1122439) (lf 140203907735759) (lf 1122439) (lf 1122439)) (node (lf 129205167022243) (lf 3440987) (lf 129205167022243) (lf 129205167022243)) (node (lf 9371806279240076607646) (lf 119859250413626) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 1810525)) (node (node (lf 927837191354318982) (lf 1666398938913718322) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 132503030833321) (lf 3359103) (lf 132503030833321) (lf 132503030833321)) (node (lf 972891882211803272) (lf 16107913306) (lf 972891882211803272) (lf 972891882211803272)) (lf 69825498701915)) (node (node (lf 12684861595) (lf 1711436586065559612) (lf 12684861595) (lf 12684861595)) (node (lf 68723570860077) (lf 1490961) (lf 68723570860077) (lf 68723570860077)) (lf 7449747535) (lf 9445746397716005191840)) (node (node (lf 99517145063587) (lf 141304358904001) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115691405471) (lf 1491124) (lf 106115691405471) (lf 106115691405471)) (lf 6107603027) (lf 8389501035))) (node (node (node (lf 9887797121271134814212) (lf 140203773485263) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15906218155) (lf 3440993) (lf 15906218155) (lf 15906218155)) (node (lf 1153027620231053472) (lf 1638592) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 68725987057749)) (node (node (lf 1450129) (lf 8523849851) (lf 1450129) (lf 1450129)) (node (lf 12752183462) (lf 1376389) (lf 12752183462) (lf 12752183462)) (node (lf 129207314800843) (lf 15705358442) (lf 129207314800843) (lf 129207314800843)) (lf 123710025195727)) (node (node (lf 14832607389) (lf 1720444884832075870) (lf 14832607389) (lf 14832607389)) (node (lf 106115557187741) (lf 1884305) (lf 106115557187741) (lf 106115557187741)) (lf 14966972619) (lf 15973802182)) (node (node (lf 100617059377319) (lf 141303419248833) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117047) (lf 16912908412) (lf 140200686117047) (lf 140200686117047)) (lf 186922681647172) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 132507192090855) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 3211535) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 140200551866551) (lf 14631223386) (lf 140200551866551) (lf 140200551866551)) (lf 104576584825608357357961290)) (node (node (lf 148439304618000) (lf 1153054011731837104) (lf 148439304618000) (lf 148439304618000)) (node (lf 12819226795) (lf 3391859) (lf 12819226795) (lf 12819226795)) (node (lf 954875284410613892) (lf 1966272) (lf 954875284410613892) (lf 954875284410613892)) (lf 121510733455517)) (node (node (lf 120409073885339) (lf 8523833435) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1966213) (lf 1531963) (lf 1531963)) (node (lf 14027432139) (lf 139653681234026) (lf 14027432139) (lf 14027432139)) (lf 140202699612367)) (node (node (lf 14966841503) (lf 140754602934462) (lf 14966841503) (lf 14966841503)) (node (lf 139101174472877) (lf 1638568) (lf 139101174472877) (lf 139101174472877)) (lf 1712209) (lf 131407546245323))) (node (node (node (lf 1220741) (lf 140203907735783) (lf 1220741) (lf 1220741)) (node (lf 96768365985928) (lf 3424599) (lf 96768365985928) (lf 96768365985928)) (node (lf 140200551833759) (lf 1966262) (lf 140200551833759) (lf 140200551833759)) (lf 999920078253801626)) (node (node (lf 1433759) (lf 1153054011597390000) (lf 1433759) (lf 1433759)) (node (lf 132503030849705) (lf 3416479) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912455614601) (lf 15436775508) (lf 114912455614601) (lf 114912455614601)) (lf 9298167940976408625308)) (node (node (lf 6241624093) (lf 2072701) (lf 6241624093) (lf 6241624093)) (node (lf 103366643761306) (lf 1966215) (lf 103366643761306) (lf 103366643761306)) (lf 15906513101) (lf 1585320401457348688)) (node (node (lf 1008894837821505680) (lf 141304359002353) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 69823216705583) (lf 1966248) (lf 69823216705583) (lf 69823216705583)) (lf 132506252353741) (lf 1071986469458493610))) (node (node (node (lf 1368199) (lf 140203907735727) (lf 1368199) (lf 1368199)) (node (lf 837765199746654370) (lf 3490139) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1153027620231151792) (lf 15436562490) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 53332555817045)) (node (node (lf 663569) (lf 2072789) (lf 663569) (lf 663569)) (node (lf 132504104607917) (lf 3383707) (lf 132504104607917) (lf 132504104607917)) (node (lf 1663051) (lf 138553095848026) (lf 1663051) (lf 1663051)) (lf 8523620447)) (node (node (lf 14832345243) (lf 17249050845) (lf 14832345243) (lf 14832345243)) (node (lf 1423171021246398492) (lf 1491089) (lf 1423171021246398492) (lf 1423171021246398492)) (lf 14027448523) (lf 9445746397716005126304)) (node (node (lf 99517413531813) (lf 141304358772929) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200686117051) (lf 1573044) (lf 140200686117051) (lf 140200686117051)) (lf 745555) (lf 8389501005))) (node (node (node (lf 1417373) (lf 140203773485231) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 3490145) (lf 15906250925) (lf 15906250925)) (node (lf 1153027620096835744) (lf 14228652116) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 68725987057693)) (node (node (lf 10403094675) (lf 8389615723) (lf 10403094675) (lf 10403094675)) (node (lf 1556663) (lf 1491077) (lf 1556663) (lf 1556663)) (node (lf 129207314768067) (lf 1966310) (lf 129207314768067) (lf 129207314768067)) (lf 140202833862875)) (node (node (lf 10805829787) (lf 1720444884832075838) (lf 10805829787) (lf 10805829787)) (node (lf 139100906021037) (lf 1966097) (lf 139100906021037) (lf 139100906021037)) (lf 16040714443) (lf 15973802150)) (node (node (lf 127005338443943) (lf 1157563658807279808) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117039) (lf 12483739706) (lf 140200686117039) (lf 140200686117039)) (lf 188022797254726) (lf 139104396091597)))))
set_option maxRecDepth 524288 in
private def p2437860 : Prog := (q (q (ReplayFast.packedGroup 6 0x91c1af4087838a040a029c0b3010d00e60518038809b04a40b38130807f0004002837d028600840a5804c801f00fc029800e82bf043c1484043833a010a0a1c15f02850916018824486a709c413142b784ee0dc2081c277056d027609e809c802304f4008810306a5079613781e4802306ac00842c9821a0992143c06d03ad097e08380cc83cb082413140cf8122033a031c06700c5021e03b8086834b02e413e80e3022d038613e835c809b01340c640cb8196037407041a181320b22082c379017d040e02b8192819b042c142409b820a040c001405d86d6097a011c04b050e026c0668193034a008c02e814b035d008e0d0838c802304f4008401f8046007a061c0050092064a00bc017018505860b0816503c9034604a80d0871f0824134438d8346009208ac03100660452122c033022100260008008847f08fc122834c8717043c0868002848b08f41228344868f06dc19d423f847a08fc1a340e181c200921c4c0c10509056e13e815a870f02e4046417f82ee06cc0bf438580ee02ea15ec21705790886086810f0009078611081e086f303ec05480c086b3059c11640e582020992071c0e501c60092164c18d0316011c09d802481bf027403840dd81be0de206dc0dd01b60092152c0e101be00920c2c18505260d6201cc039059107f601c82a4800700e4001400180720002002c0390009015601c8054835700e40fe41a9807206aa0bec03902f9039e01c80e6813300e40d4401580720052028c03900a1009601c8024803b026400e40cb8072032c0668091008e0092166c21103c304b40f041a7841e0b340ee812d0151069601c81a7034a009219cc385069a090419c4385847a091c19b4383869208f41a54381814e025a1bfc22304d90aa60cd82a880cb019c032818c814309f4050417380ce02fa041c08303bd01ce01c813f0276011c025802500e600aa021c173008609421bec1930316015c026401f803e06ba049c039012601521bdc10d043d0cce10e8262843f087c13240ab8156003601c800c85470594151431b84260b1a052c21903c901c60528070806b00e40018001000a00d2148c039000600040028290803300e4000800500060062054c03901510036001800c84c3098407680be862b02540f642d7841209d4167c0f704c90b3610781de8597067415441e7826e07cc0f540cf8096033a0c8c04b0321028605c822680e7079c050807300a90b260a8805d00490b1e03f81de856f0404133428585ae000c00080050509003600682b68057003401542a5801a0a92014c00d005100b6006802c802f003400b4019801a006202ac00d00a907f600681fc835700340d5417d801a05f2073c00d01cd06a600681a8804b003401242c5848e06ec12e40c381860a1215fc0f101790af61378264811709bc1334011841607aa006c2bf001a004416282bd0102022a160c21d038e09b2144c27501fa09920d6c175033605ea07cc20904fd01160da824704c2062407680450199035e13c836c803b007414480d6809f013c0d6407d80fa03e406141d983860d5a021c0430555026e066809b01a106e610381de82b705bc0ec415382e605fa077c1eb04b2062a06ac15b0285009e13080ef04aa09440e7815301aa051401341538372054a038c071012d054e0a981ce80c7018c08d42b7800a000400b42af840e077201bc03703a50a9e0fa830c854b07f40f542a3806605740f8809d012d0a86120823f06650a5e121823d06350a4e12082430629006600c801703c902760f5809d03e10026163800885230b041494285857e0a4201ac2c5050900560068014800b001401a4003800600d2000c00100690026167800885270b2c004429185920022142c2cd001100ae0158008805300a400440198032002200bc017001100b60168008803b0a8c00e426b855e0a9a11ac2af0525010e15b804282c70adc148412785420a5a021c2a504690076142801c803709d4135400f801e010a00ac0150035014600c81628027004c093403b80760142090c013024105660b28159045907f60fd81fd00490de604880ca829f089c0a7822c86ef018c08e4375847a094a1b9c365060901be120819904a1017e10c826c80a3017c028806e850709f40b8822c80ab034406580550505067e14e819f03a10a9e15382348153005c0544109842e042413242dd821e099a169c26d04c603dc13f42a9847a0942145c2a905150a7e10c8262850309c41b8417985420a7a01cc2d300720b720a4c205045100f60b98178807300f401c8148835b05cc0bd40278502009a062c10701890526046808105ad02f604080bc824304840a4812681d3020404640e781d2039a0d5c151004a06b410141a9835606a20abc15f02ae08b2135c0ff042e09aa1b8c0fd04cd0dbe09681dc86db02e408b436b84a20a3e15a82aa82ab0aa4147415382a605521b4c1ff045d05f60ff817c86cf03f405f436581e202fa1b1c22104c50d8604080c0815302a401a415582aa09720bec2010049002e005817302f90ab615782ac86bf06d4130435d8172047a073c0e700490ad615b82b486b3066412a416382c60d621adc20703e10d66056803486af08541aac26f04c50a1e025818c835306a4012428383da07c4051814d004901ce054807285030a1c00e828105050d4e09e8351838e062a1a7c0d90199) (q (ReplayFast.packedGroup 6 0x2e41ac4017846a06241568017030a0324135400984ea00c4104801b007e03940044047864a06e40ef82e480630824018827304c900c6040820904e6021c01882450616000414f8067012202a405380a50156048c044403184e600c2014c107017d009e01380b1000208fa013c0290116090419c802704320d02013c029009e0ce402a8047020e01cc049802680e700a41b2804e804f0994013826c80ab00a404582410672011c1448328808f02bc014c001018a020c02480470052025405a81f100aa0c54039813d00ca026c08940b5800203140418049011e02d2023c001008e08f406f40838002032c11e80f4808f0004062813f01d6011c0248083069103ae00080cb818a0bf4188832901e20d3a051c001011501be156806e80cb03cc032408b85d20cc41b08306804f024413f402381160d5c011401d847a0a7415882b9033e073c1288255004e051400e401784620ab411a8017019501860518370800f05ac0b7827d034a038c1ae806100da02a400340e982de05ac1bc80b6808b0ad40b1804480570ae401582ba81b704b40b4813280570a2c0aa802a813305cc04c409d84ca02740f54023821a008a066c00d04a100ae0bc803c803b00ac00e4083811e07f201ac035064500c6104837b0062036a027c0cd0105002e015800b009e0072066c293049a0cda057c0cd0621020613980eb02120854057406380ea018c0ff80e680570b6416f82d101720b5416d8081005603a4166801481bf03dc1a5408784e6021a05ec32305120c22043c087011e050c06f404d851e0aa201ec03d024a073c0268152806700cc05e40ff8642066419440f9840e07b207bc2f300b20d0a07ac2f306860d841894035836606dc01a40af812202ba077c06b020502be12f826680eb09f405c8171045d003603a824f015e0032075c2730212037e048826281bb08441b740af849e0d84057407583ea0cf2016c075005902be05782f0816f09f40718119022e01b405b802481b7024413440d184ea083c167409d82ba0272067c1b703a5020e18c80c500020a4a031c0b902e2006411781f9040205f40d4808300da0594031811b015a040a013c23d004d012e10c81ea8053012c01440cd84820c1a018c37b021e00c2065c29304a103160a582970631027e119817a80b7054408c811700b6027c01240c38492098205ac34904820e0c00083348023004418440b185420d141258336800b07640588005004502c615e8091011502be0fa82ec81470264132409d80ce0022020c041005102460e18090813305940044091838a040a047c20b041a040a044c1ed03e205340a0408384fa0a1a032c0f5020500b605c808880570de405e4029805200b4015810280bf081c0fd8229028e07aa02cc313010206e2029c2130422040a028c1d703aa05c40c1403f842209d414f82d702ba058406f835a806b0cac00083208067043408780b5020500c608181c3066500be16283128047043c081401981720a0a00bc1e7030d00460db81b306260004183400d854e0c42004c1cb00020732003c0530049000e0718385004900060038009000603dc00081bf056e0c2a003c009000603dc1924003800600240068001037e0adc0038290801b00040018301010e0a12004c00104ee09cc193400783920b72002c217059100060008009001a001410e82c1027a02740f88381000e00c2002c0090006000400b8011000a03f400c40058002000c004801700220014011810f0069008e13680f904cd005e00b830a80330cfc13a838e802f0024001800100be086400c8101060100160048005043a000409e80ef04c5001600480050002000c00881e5067d004602f8219021e0062002c009000207940028219067d0016002800106a6000c006811104c6095c032400d8012000c00080170022041c16080230019004600b8009000200bc10e801105a500be017810b00060a12017c0170002002401180030189005e00480030002005c08382c101ba032c0068099027601240c740178012005c10e8003019a00040018267050a030c02480d1005206840b680ce802f000400b80090006098c142813d06a2068412c809103dd00260048367061600241b3800900020c3c00dc20f03c10026192801b0602000c0008009041e0004136810f06c2069c173400984fe0d8c00482668037000c000801b04e20a04017830f04c6099c0808357007d00be13880ae80370c040018001064e022c1ab815e802f042c1364009821e0e2c11080088007000400d8003067d0016000826c800700041bf802f00660142000c1c9038e0164001800500020a1414880fd002d016604780ff01060af410b82750162053c1138117023a036c07180a300b203aa041c33f0446064404182e283c309d413140b58102078200dc2170036078a047c08f060100c6018813d06f9023e08680be80ef02d403b808e8293059c0a441e384da043418041df81020c020c8c223058d00160e381c9000903de0e383628157086c0f84051815602a402881de8157078c05581dc80bb08f402e40238186012401180d10051030e0178031018502be07b8266811b02bc046416d84b60a9409d8190818b0b04142400d801a031414240c3827e030a0a5c24304920d320a1c0ff043d00de0b68368804f00dc0134103801a0e22039c1e900e500460e380108167) (ReplayFast.packedGroup 5 0xc1b0801105cd000e192806f05d6000c185400580f2038c0d280e1022a02b40774003800a000c1a180b9010601fc1968283040a0cbc0dd804c800700141a180b9010601fc196827d003201d41028003032a017400b40038032081403a827d00060534007836d06f200fc004400f81a60dd415582b500c201ca001c07900420694001803f06f1002601080030062013a001c079001e000a002c30b0686001419d81b3033201fc161801d051606b4197400585d60cec1a1832d00fe06040028009036e018c15882b3051605540bc832f033a00f2004c0b903f60144082400580fe0c5c0c0803500c60aac15982b502f2001402a81210262059c067400580fe02e402c8195000a00ec02b8037001206c400d4063801a0b2c1974059809e06c4061403580fe016401a810480b3018c02c804f0546041202cc07d000a00ec02b8097001202640f8405182d2082c114404b86c2008a01cc01900a20382007c00f0095008603c827d004201b401c80b700b20de2041c07901d209f404181f3001a023c115407f847601e202ec0ed00b901e617a807905f50136026807280b701fc046401b8036016a021c01b0199007e00d8042800b001400f4081800a0bc2039c01b04b901be0028340807700140d74037800a080a015c01b04a5009e0f9800d040e0282011c0050621006e013800584720012008c0dd02090016170823905ea020400d801106c200141a1401b84720bd4008808100de02e400d83610685006e0378279004603f41bb801a802301cc03780810056004411c82f8805702041b0823700de02e413c803b06760cbc1a38197065a00dc07380d701da02cc0c0802a80770d84196806f017209e401b80e701ae047c1bc803b02b2055c004408380d603ec08e404582ea065c0224081867e01cc11c807986c20b82039c23905e901be11c82f680cf0d84187406380f20302030c1b1009d016e12e8149039d01460358052808f09f4023806b00a101660b5803f03ad015609180d4809f062c045404b831a022a024c0490115011e0e0808a807f06f404540398346022a01ac13d011500c609c808a803703f403040178072016a008c27b00c5001613780048017000402c40098326022a000c00103f209bc0188209013a0d52000c001002e002407f80310652004406380270412022c17b8325006a05dc11d831f003607cc0fb804b026e061c14a812705160acc005825480370ca4037828d02fe04a40ee400984120a24004830a802f00c410480bc802300c4104804705120c24023820905120bfc000808b02ee00c4104828906220044004820904ea009c000808b0332005c14d82eb039e))) (q (q (ReplayFast.packedGroup 3 0x1400182ee800b000c1878361067e000e004830100120b8c03c8009000602e4006827d0046003c00a8007045a08bc029800504760544035818302b5003e03c8027007201d400c807f01a6038c0a8820500a600ac0078046801b00240068302801f0a3c017400d800601fc0c0800d040e003a006c0090612008c182819d001a010c158828b061a076c04f801e801f0044007812b055d003e03c80b900be038c00781dd037204bc0428229017601040d5401180f202e402f80e3070e016c03b80db00e2040c012806906ba004409581ed0026089409a40118266089407c400f80f201ec0164009800600241b082e48013) (ReplayFast.packedGroup 2 0x114184400b83360034000800b061201140da829903a1001e000800d01ba0c6c03281030092001a006c325061600261b28000800f0d3c03c400381b201e2000c001063a000c000830105ca00cc1924001800e000c051802300fe0c140cd830f0002010c158828b0359001e1b38002800b0c041b083248007)) (q (ReplayFast.packedGroup 1 0x2417140018002019c0064001801a000400180d100520c02001c005001a000415f83030002003415f807f06e6000c01c80070336002c02182ab0626) (ReplayFast.packedGroup 0 0x34000804b0101000600082e50002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437860 : (runProg 5 (evenMask 217) (s2437860,get4 s2437860 0) p2437860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h43 h50 h58 h60 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u44 := (R u60 (R u43 (R u12 Z2233 12) 43) 60)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u59 := (R u60 (R u57 (R u43 Z3002 43) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3073 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u28 := (R (R (R u60 (R (R (R Z3075 u44 44) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u10 := (R u28 (R u12 (R u11 Z530 11) 12) 28)
  have u16 := (R u28 (R u12 (R u11 Z533 11) 12) 28)
  have u92 := (R u28 Z1375 28)
  have u26 := (R u60 (R u28 (R u12 Z1391 12) 28) 60)
  have u32 := (R u60 (R u28 (R u12 Z1394 12) 28) 60)
  have u20 := (R u60 (R u28 (R u12 Z1395 12) 28) 60)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have good : Claims4 f s2437860 := ⟨⟨⟨⟨⟨(R u65 Z25 65),Z2794,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z933,Z3320,Z933,Z933⟩,⟨Z1570,(R (R Z4064 u27 27) u32 32),Z1570,Z1570⟩,(R (R (R Z2272 u76 76) u107 107) u124 124)⟩,⟨⟨(R u70 Z278 70),Z2849,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1102 70),Z3763,(R u70 Z1102 70),(R u70 Z1102 70)⟩,⟨(R u65 Z1673 65),(R Z4093 u32 32),(R u65 Z1673 65),(R u65 Z1673 65)⟩,Z2357⟩,⟨⟨Z453,(R u57 Z3111 57),Z453,Z453⟩,⟨(R (R (R (R Z1372 u75 75) u89 89) u92 92) u123 123),(R Z3914 u32 32),(R (R (R (R Z1372 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1372 u75 75) u89 89) u92 92) u123 123)⟩,⟨(R Z1900 u69 69),(R Z4156 u51 51),(R Z1900 u69 69),(R Z1900 u69 69)⟩,Z2412⟩,⟨⟨(R u71 Z720 71),(R (R Z3234 u59 59) u64 64),(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1517,(R (R Z4032 u20 20) u26 26),Z1517,Z1517⟩,(R u71 Z2002 71),(R (R Z2643 u113 113) u116 116)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2834,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z999 u92 92) u116 116),Z3602,(R (R Z999 u92 92) u116 116),(R (R Z999 u92 92) u116 116)⟩,⟨Z1575,(R Z4069 u27 27),Z1575,Z1575⟩,Z2299⟩,⟨⟨(R u71 Z308 71),(R Z2908 u116 116),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1153 71),Z3861,(R u71 Z1153 71),(R u71 Z1153 71)⟩,⟨Z1746,(R Z4100 u32 32),Z1746,Z1746⟩,Z2363⟩,⟨⟨Z622,(R u57 Z3118 57),Z622,Z622⟩,⟨Z1434,(R Z3950 u27 27),Z1434,Z1434⟩,⟨(R u70 Z1938 70),(R Z4163 u56 56),(R u70 Z1938 70),(R u70 Z1938 70)⟩,Z2424⟩,⟨⟨Z768,(R Z3261 u125 125),Z768,Z768⟩,⟨Z1523,(R Z4039 u20 20),Z1523,Z1523⟩,Z2043,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2838,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1039,Z3733,Z1039,Z1039⟩,⟨Z1581,(R Z4075 u27 27),Z1581,Z1581⟩,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),(R u57 Z2926 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1198,Z3876,Z1198,Z1198⟩,⟨(R Z1846 u116 116),(R Z4134 u51 51),(R Z1846 u116 116),(R Z1846 u116 116)⟩,Z2382⟩,⟨⟨(R u70 Z661 70),(R (R Z3179 u58 58) u64 64),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z3981 u20 20),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u70 Z1951 70),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3294,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1561,(R Z4046 u20 20),Z1561,Z1561⟩,Z2054,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2843,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u6 Z1077 6),Z3758,(R u6 Z1077 6),(R u6 Z1077 6)⟩,⟨(R Z1636 u92 92),Z4088,(R Z1636 u92 92),(R Z1636 u92 92)⟩,Z2332⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u122 (R u121 Z2979 121) 122),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1207,Z3883,Z1207,Z1207⟩,⟨Z1880,Z4139,Z1880,Z1880⟩,Z2390⟩,⟨⟨(R u70 Z673 70),Z3198,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1508,(R Z3989 u32 32),Z1508,Z1508⟩,(R u71 Z1993 71),Z2487⟩,⟨⟨Z926,Z3305,Z926,Z926⟩,⟨Z1565,(R (R Z4051 u26 26) u36 36),Z1565,Z1565⟩,(R (R Z2138 u44 44) u58 58),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2804 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z942,Z3373,Z942,Z942⟩,⟨Z1571,(R (R Z4065 u27 27) u36 36),Z1571,Z1571⟩,(R (R (R Z2273 u76 76) u107 107) u124 124)⟩,⟨⟨(R u70 Z279 70),Z2850,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1103 70),Z3823,(R u70 Z1103 70),(R u70 Z1103 70)⟩,⟨(R u65 Z1679 65),(R Z4094 u32 32),(R u65 Z1679 65),(R u65 Z1679 65)⟩,Z2359⟩,⟨⟨(R Z469 u76 76),(R u57 Z3112 57),(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R (R (R Z1373 u75 75) u92 92) u123 123),(R Z3927 u51 51),(R (R (R Z1373 u75 75) u92 92) u123 123),(R (R (R Z1373 u75 75) u92 92) u123 123)⟩,⟨(R Z1901 u69 69),(R Z4157 u51 51),(R Z1901 u69 69),(R Z1901 u69 69)⟩,Z2416⟩,⟨⟨(R u71 Z721 71),(R (R Z3258 u123 123) u125 125),(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1518,(R (R Z4033 u20 20) u27 27),Z1518,Z1518⟩,(R u71 Z2003 71),(R (R (R Z2644 u113 113) u116 116) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2835,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R (R Z1001 u92 92) u116 116),Z3710,(R (R Z1001 u92 92) u116 116),(R (R Z1001 u92 92) u116 116)⟩,⟨Z1576,(R (R Z4071 u27 27) u51 51),Z1576,Z1576⟩,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z309 71),Z2909,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1155 71),Z3873,(R u71 Z1155 71),(R u71 Z1155 71)⟩,⟨Z1775,(R Z4101 u32 32),Z1775,Z1775⟩,Z2365⟩,⟨⟨Z625,(R u57 Z3122 57),Z625,Z625⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z3954 u32 32),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,⟨(R u70 Z1940 70),(R Z4164 u56 56),(R u70 Z1940 70),(R u70 Z1940 70)⟩,(R Z2430 u107 107)⟩,⟨⟨Z775,(R Z3262 u123 123),Z775,Z775⟩,⟨Z1532,(R (R Z4042 u20 20) u51 51),Z1532,Z1532⟩,Z2045,(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1045,Z3735,Z1045,Z1045⟩,⟨Z1585,(R Z4076 u27 27),Z1585,Z1585⟩,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),(R u57 Z2928 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1200,Z3878,Z1200,Z1200⟩,⟨(R Z1850 u116 116),Z4135,(R Z1850 u116 116),(R Z1850 u116 116)⟩,(R u43 Z2383 43)⟩,⟨⟨(R u70 Z664 70),(R (R Z3180 u58 58) u64 64),(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1481,(R Z3982 u20 20),Z1481,Z1481⟩,(R u7 Z1967 7),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3298,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1562,(R Z4047 u20 20),Z1562,Z1562⟩,(R u57 (R u43 Z2067 43) 57),Z2753⟩⟩,⟨⟨⟨(R Z189 u76 76),Z2845,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u70 Z1091 70),Z3759,(R u70 Z1091 70),(R u70 Z1091 70)⟩,⟨Z1637,Z4089,Z1637,Z1637⟩,Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u122 (R u121 Z2982 121) 122),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R (R Z1316 u89 89) u92 92),Z3885,(R (R Z1316 u89 89) u92 92),(R (R Z1316 u89 89) u92 92)⟩,⟨Z1886,(R Z4141 u51 51),Z1886,Z1886⟩,(R u43 Z2394 43)⟩,⟨⟨(R u70 Z674 70),Z3200,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1509,(R Z4003 u51 51),Z1509,Z1509⟩,(R u71 Z1997 71),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z928,Z3306,Z928,Z928⟩,⟨Z1566,(R (R Z4057 u26 26) u51 51),Z1566,Z1566⟩,(R (R (R Z2140 u10 10) u44 44) u58 58),Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2806,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,Z3376,Z980,Z980⟩,⟨Z1572,(R Z4066 u27 27),Z1572,Z1572⟩,Z2276⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z2899,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1148 71),Z3833,(R u71 Z1148 71),(R u71 Z1148 71)⟩,⟨Z1693,(R (R Z4096 u32 32) u51 51),Z1693,Z1693⟩,Z2360⟩,⟨⟨Z580,(R u57 Z3116 57),Z580,Z580⟩,⟨(R (R (R Z1374 u75 75) u89 89) u123 123),(R Z3928 u51 51),(R (R (R Z1374 u75 75) u89 89) u123 123),(R (R (R Z1374 u75 75) u89 89) u123 123)⟩,⟨(R u6 Z1921 6),Z4160,(R u6 Z1921 6),(R u6 Z1921 6)⟩,Z2418⟩,⟨⟨(R u71 Z726 71),(R (R Z3259 u123 123) u125 125),(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1519,(R (R Z4035 u20 20) u32 32),Z1519,Z1519⟩,(R u71 Z2004 71),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2836,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R Z1002 u92 92) u116 116),Z3718,(R (R Z1002 u92 92) u116 116),(R (R Z1002 u92 92) u116 116)⟩,⟨Z1578,(R Z4072 u27 27),Z1578,Z1578⟩,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),(R Z2910 u116 116),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1156 71),Z3874,(R u71 Z1156 71),(R u71 Z1156 71)⟩,⟨Z1778,(R (R Z4107 u36 36) u51 51),Z1778,Z1778⟩,Z2371⟩,⟨⟨(R Z627 u69 69),(R u57 Z3124 57),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z3968 u51 51),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,⟨(R u70 Z1941 70),Z4167,(R u70 Z1941 70),(R u70 Z1941 70)⟩,(R Z2433 u107 107)⟩,⟨⟨Z781,(R (R Z3263 u123 123) u125 125),Z781,Z781⟩,⟨Z1534,(R Z4043 u20 20),Z1534,Z1534⟩,Z2049,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2840,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1048,Z3737,Z1048,Z1048⟩,⟨Z1586,Z4081,Z1586,Z1586⟩,Z2329⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1202,Z3880,Z1202,Z1202⟩,⟨(R Z1851 u116 116),(R Z4136 u56 56),(R Z1851 u116 116),(R Z1851 u116 116)⟩,Z2385⟩,⟨⟨(R u70 Z667 70),(R (R Z3181 u58 58) u64 64),(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1490,(R Z3985 u27 27),Z1490,Z1490⟩,(R u7 Z1968 7),Z2484⟩,⟨⟨Z873,Z3299,Z873,Z873⟩,⟨Z1563,(R (R Z4048 u26 26) u27 27),Z1563,Z1563⟩,(R u57 Z2070 57),(R u50 Z2758 50)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2846,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u70 Z1093 70),Z3760,(R u70 Z1093 70),(R u70 Z1093 70)⟩,⟨(R Z1638 u92 92),(R (R Z4090 u32 32) u36 36),(R Z1638 u92 92),(R Z1638 u92 92)⟩,Z2341⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z3106 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R (R Z1370 u89 89) u92 92) u123 123),(R Z3906 u20 20),(R (R (R Z1370 u89 89) u92 92) u123 123),(R (R (R Z1370 u89 89) u92 92) u123 123)⟩,⟨Z1892,(R Z4153 u51 51),Z1892,Z1892⟩,Z2410⟩,⟨⟨(R u70 Z679 70),(R (R Z3232 u59 59) u64 64),(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1510,(R Z4004 u51 51),Z1510,Z1510⟩,(R u71 Z1999 71),(R (R (R Z2641 u113 113) u116 116) u123 123)⟩,⟨⟨Z929,Z3310,Z929,Z929⟩,⟨Z1567,(R Z4061 u26 26),Z1567,Z1567⟩,(R (R (R Z2141 u10 10) u44 44) u58 58),Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2833,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z998 u92 92),Z3384,(R Z998 u92 92),(R Z998 u92 92)⟩,⟨Z1573,(R Z4068 u27 27),Z1573,Z1573⟩,Z2297⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R Z2907 u116 116),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨(R u71 Z1150 71),Z3835,(R u71 Z1150 71),(R u71 Z1150 71)⟩,⟨(R Z1744 u114 114),(R (R Z4098 u32 32) u56 56),(R Z1744 u114 114),(R Z1744 u114 114)⟩,Z2362⟩,⟨⟨Z616,(R u57 Z3117 57),Z616,Z616⟩,⟨Z1428,(R Z3932 u56 56),Z1428,Z1428⟩,⟨(R u70 Z1935 70),Z4161,(R u70 Z1935 70),(R u70 Z1935 70)⟩,Z2422⟩,⟨⟨(R u71 Z732 71),(R (R Z3260 u123 123) u125 125),(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1522,(R (R Z4036 u20 20) u36 36),Z1522,Z1522⟩,Z2011,Z2729⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R (R Z1003 u92 92) u116 116),Z3719,(R (R Z1003 u92 92) u116 116),(R (R Z1003 u92 92) u116 116)⟩,⟨Z1579,(R (R Z4073 u27 27) u56 56),Z1579,Z1579⟩,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z311 71),(R Z2911 u116 116),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1196,Z3875,Z1196,Z1196⟩,⟨Z1832,(R Z4117 u51 51),Z1832,Z1832⟩,Z2381⟩,⟨⟨(R u6 Z653 6),Z3158,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z3972 u56 56),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u70 Z1947 70),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R Z787 u76 76),Z3292,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1549,(R (R Z4044 u20 20) u56 56),Z1549,Z1549⟩,Z2051,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2841,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1051 u69 69),Z3739,(R Z1051 u69 69),(R Z1051 u69 69)⟩,⟨(R Z1635 u92 92),(R Z4084 u51 51),(R Z1635 u92 92),(R Z1635 u92 92)⟩,Z2330⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 (R u121 Z2978 121) 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1204,Z3881,Z1204,Z1204⟩,⟨Z1852,Z4138,Z1852,Z1852⟩,(R u43 Z2388 43)⟩,⟨⟨(R u70 Z668 70),(R u122 Z3196 122),(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1502 u26 26) u32 32),(R Z3986 u27 27),(R (R Z1502 u26 26) u32 32),(R (R Z1502 u26 26) u32 32)⟩,(R u71 Z1988 71),Z2485⟩,⟨⟨Z882,Z3300,Z882,Z882⟩,⟨Z1564,(R (R Z4050 u26 26) u32 32),Z1564,Z1564⟩,(R u57 (R u43 Z2076 43) 57),(R u50 Z2770 50)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2847,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z3762,(R u70 Z1099 70),(R u70 Z1099 70)⟩,⟨(R Z1639 u92 92),(R Z4091 u32 32),(R Z1639 u92 92),(R Z1639 u92 92)⟩,Z2345⟩,⟨⟨(R u65 Z399 65),(R u57 Z3110 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R (R (R (R Z1371 u75 75) u89 89) u92 92) u123 123),(R Z3910 u27 27),(R (R (R (R Z1371 u75 75) u89 89) u92 92) u123 123),(R (R (R (R Z1371 u75 75) u89 89) u92 92) u123 123)⟩,⟨Z1895,(R (R Z4154 u51 51) u56 56),Z1895,Z1895⟩,Z2411⟩,⟨⟨(R u71 Z714 71),(R (R Z3233 u59 59) u64 64),(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1516,(R Z4007 u56 56),Z1516,Z1516⟩,(R u71 Z2000 71),(R (R (R Z2642 u113 113) u116 116) u123 123)⟩,⟨⟨Z931,(R Z3316 u124 124),Z931,Z931⟩,⟨Z1569,(R Z4063 u27 27),Z1569,Z1569⟩,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2793⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2437860 ok2437860)
