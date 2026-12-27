import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2477948 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9482770504547611443392) (lf 286725) (lf 286725)) (node (lf 7315267629) (lf 14631223386) (lf 7315267629) (lf 7315267629)) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 1319057) (lf 3350935) (lf 1319057) (lf 1319057)) (node (lf 12282388643) (lf 138553498501216) (lf 12282388643) (lf 12282388643)) (lf 120410416439491) (lf 132506789388489)) (node (node (lf 10805829787) (lf 3391869) (lf 10805829787) (lf 10805829787)) (lf 105016045559987) (lf 8855446076609906933904) (lf 139104396091565)) (node (node (lf 100617059377319) (lf 11275477032) (lf 100617059377319) (lf 100617059377319)) (lf 140200686117039) (lf 68725718605909) (lf 9445818464106941382832))) (node (node (node (lf 303109) (lf 3211529) (lf 303109) (lf 303109)) (node (lf 3288719399) (lf 128655343566906) (lf 3288719399) (lf 3288719399)) (lf 7822338331541218279556) (lf 8634112179769926238370)) (node (node (lf 117108525670547) (lf 3342667) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915996995733) (lf 17047568490) (lf 103915996995733) (lf 103915996995733)) (lf 7315628109) (lf 61030211084363)) (node (node (lf 864779649745649808) (lf 12080685108) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738222026805) (lf 121510330785989) (lf 132507192090831)) (node (node (lf 10920724715757726105608) (lf 15033573472) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 35738356162593) (lf 121510733455565) (lf 208915598770268))) (node (node (node (lf 237573) (lf 3490073) (lf 237573) (lf 237573)) (node (lf 16040583343) (lf 116561655005256) (lf 16040583343) (lf 16040583343)) (lf 180324806459400) (lf 130307497435301)) (node (node (lf 120407194837147) (lf 3375457) (lf 120407194837147) (lf 120407194837147)) (lf 104465954169010) (lf 14027448523) (lf 1071986469458690218)) (node (node (lf 12013887651) (lf 15301910628) (lf 12013887651) (lf 12013887651)) (lf 95509714830349899919622172) (lf 136904298930377) (lf 8855513644349823500462)) (node (node (lf 6789194545579406164104) (lf 12215189544) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 9298154428528259072156) (lf 141304358887647))) (node (node (node (lf 1302673) (lf 3260715) (lf 1302673) (lf 1302673)) (node (lf 132503030849705) (lf 16644735060) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 1071984270166999238)) (node (node (lf 4093911069) (lf 3457387) (lf 4093911069) (lf 4093911069)) (lf 136902151184565) (lf 62128917192781) (lf 68726792429645)) (node (node (lf 125906229436579) (lf 12080701492) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971869) (lf 121510733373595) (lf 132507192107217)) (node (node (lf 102815948431523) (lf 105565196386356) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 193520556802080) (lf 141304358904033)))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 1335429) (lf 1335429)) (node (lf 11611234469) (lf 15704965226) (lf 11611234469) (lf 11611234469)) (lf 97926681079912863791333380) (lf 9445746397716005126304)) (node (node (lf 12013707411) (lf 3506497) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 131956697071716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 981897982156300482) (lf 128108474212521)) (node (node (lf 14966579355) (lf 3506557) (lf 14966579355) (lf 14966579355)) (lf 103916399648923) (lf 14295916691) (lf 9298240007368016167084)) (node (node (lf 127005338427555) (lf 1491089) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 53332555767885) (lf 1728691))) (node (node (node (lf 1351813) (lf 3260685) (lf 1351813) (lf 1351813)) (node (lf 4228243499) (lf 17047175226) (lf 4228243499) (lf 4228243499)) (lf 8412670172896167501956) (lf 195720318328868)) (node (node (lf 954848892909928580) (lf 3391829) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 101716973625493) (lf 16913465468) (lf 101716973625493) (lf 101716973625493)) (lf 15906480331) (lf 13355938164705535279146)) (node (node (lf 1335331) (lf 12483338298) (lf 1335331) (lf 1335331)) (lf 33539064504365) (lf 121510599237781) (lf 132507192058031)) (node (node (lf 101716168335525) (lf 1884305) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 139103053766813) (lf 1711436585126035516))) (node (node (node (lf 1417361) (lf 3277083) (lf 1417361) (lf 1417361)) (node (lf 62125695688745) (lf 15436677192) (lf 62125695688745) (lf 62125695688745)) (lf 119310502125765) (lf 1062975421309026468)) (node (node (lf 102815008776339) (lf 3490145) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 13893198023) (lf 1941613)) (node (node (lf 29139809902627) (lf 15704563818) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472891) (lf 136354476007624) (lf 1974385)) (node (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 123710025195679) (lf 140754603065566))) (node (node (node (lf 1433735) (lf 3211569) (lf 1433735) (lf 1433735)) (node (lf 132504104607917) (lf 125358956118106) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 1071983720075411622)) (node (node (lf 6241624093) (lf 3375473) (lf 6241624093) (lf 6241624093)) (lf 1116998273120780468) (lf 123709085573325) (lf 139104396091627)) (node (node (lf 125906229502117) (lf 13422878792) (lf 125906229502117) (lf 125906229502117)) (lf 9298023808194401632412) (lf 120410684874907) (lf 141303419363537)) (node (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 14161600707) (lf 141302345490653) (lf 141304224751841)))) (node (node (node (node (lf 1597575) (lf 3326211) (lf 1597575) (lf 1597575)) (node (lf 12685025453) (lf 2080950) (lf 12685025453) (lf 12685025453)) (lf 125907571876035) (lf 15772459235)) (node (node (lf 945853788618653843) (lf 3178821) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1387141674337476644) (lf 15705358442) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 1053962173398212802) (lf 136904835670185)) (node (node (lf 4362346525) (lf 1106053) (lf 4362346525) (lf 4362346525)) (lf 105015911211163) (lf 1744981) (lf 9298240007367613317292)) (node (node (lf 8486285992611741450374) (lf 12886089792) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 68725987057693) (lf 141303956054201))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 130307766132963)) (node (node (lf 270345) (lf 3539285) (lf 270345) (lf 270345)) (lf 828761849185206420) (lf 14832738501) (lf 131407546245291)) (node (node (lf 1306066984232058915) (lf 13422862408) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 68723570860061) (lf 8117540287063797563540) (lf 131407411994831)) (node (node (lf 97318121824393) (lf 16107315312) (lf 97318121824393) (lf 97318121824393)) (lf 106115691421881) (lf 139103322218701) (lf 141304224522429))) (node (node (node (lf 1679493) (lf 3227943) (lf 1679493) (lf 1679493)) (node (lf 62126769446957) (lf 138551887888456) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 128108608643239)) (node (node (lf 837756402579759250) (lf 3391845) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362543145) (lf 16040714439) (lf 62129722712109)) (node (node (lf 55528357437477) (lf 2031749) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 1558296054712582170) (lf 1657386792662171728)) (node (node (lf 32438747488291) (lf 15436415016) (lf 32438747488291) (lf 32438747488291)) (lf 9445602264933595545776) (lf 140202699612319) (lf 140203706269886))) (node (node (node (lf 1695919) (lf 3473717) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497320592) (lf 16644784218) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 128108608659625)) (node (node (lf 14832345243) (lf 3482023) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 8412526040113556504708) (lf 15301927012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 35738356244527) (lf 990912328639266970) (lf 132507057856689)) (node (node (lf 1053937981860438178) (lf 131953475846196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8338874188302428700867) (lf 123710025179297) (lf 141304224555201)))) (node (node (node (node (lf 873787397950718084) (lf 3482023) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15906349229) (lf 119859250413626) (lf 15906349229) (lf 15906349229)) (lf 117111747322053) (lf 15504007363)) (node (node (lf 5704687637) (lf 3457353) (lf 5704687637) (lf 5704687637)) (node (lf 11363464596172608667668) (lf 2080998) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 9150634525732254580904)) (node (node (lf 106113677910173) (lf 1187973) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 1531274456545656852) (lf 1648379043718479918)) (node (node (lf 26940786647049) (lf 14228267092) (lf 26940786647049) (lf 26940786647049)) (lf 9371810785588751483038) (lf 123709890978005) (lf 140754200232120))) (node (node (node (lf 900799099506311300) (lf 3375385) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226795) (lf 131954281152576) (lf 12819226795) (lf 12819226795)) (lf 1035941177349128326) (lf 125909316706469)) (node (node (lf 50031738724379) (lf 3473755) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957927) (lf 1695823) (lf 131407411962027)) (node (node (lf 15235063971) (lf 14630821978) (lf 15235063971) (lf 15235063971)) (lf 68723839311917) (lf 990910679573102740) (lf 140203773452495)) (node (node (lf 101716705222821) (lf 16912621692) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389089) (lf 9298167940976811344076) (lf 140754468700348))) (node (node (node (lf 918828892453732484) (lf 3506473) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318524526761) (lf 125358553464916) (lf 97318524526761) (lf 97318524526761)) (lf 128107132035269) (lf 131407143526599)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (lf 106115288719529) (lf 53331750412361) (lf 68726792478797)) (node (node (lf 99517145063587) (lf 2080901) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472885) (lf 122610379350219) (lf 1657386792661942320)) (node (node (lf 10994736874783114616866) (lf 138549740404776) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602263833815416992) (lf 1843297) (lf 141304359002305))) (node (node (node (lf 270353) (lf 3391803) (lf 270353) (lf 270353)) (node (lf 12550840499) (lf 15436873824) (lf 12550840499) (lf 12550840499)) (lf 129206509478091) (lf 136904835915977)) (node (node (lf 12684861589) (lf 3449251) (lf 12684861589) (lf 12684861589)) (lf 11584834534455803985946) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 161631296610338) (lf 2031751) (lf 161631296610338) (lf 161631296610338)) (lf 140200686117051) (lf 53332555817037) (lf 9445818464107210014928)) (node (node (lf 1417261) (lf 12483739706) (lf 1417261) (lf 1417261)) (lf 46734412128323) (lf 123709890961617) (lf 141303419248833))))) (node (node (node (node (node (lf 548899) (lf 9482761497348356702400) (lf 548899) (lf 548899)) (node (lf 7315365933) (lf 15033876576) (lf 7315365933) (lf 7315365933)) (lf 55531042054213) (lf 9445746397716005191888)) (node (node (lf 1450129) (lf 3408193) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 17047486560) (lf 12282388627) (lf 12282388627)) (lf 129206509461699) (lf 132506789388457)) (node (node (lf 12819112095) (lf 3416479) (lf 12819112095) (lf 12819112095)) (lf 105016045559979) (lf 8855446076609772716176) (lf 139104127590605)) (node (node (lf 127005338443943) (lf 12080021521) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117023) (lf 51133398294557) (lf 9445818463007429755056))) (node (node (node (lf 565253) (lf 3178765) (lf 565253) (lf 565253)) (node (lf 4228259887) (lf 131953878499386) (lf 4228259887) (lf 4228259887)) (lf 8412634141899923931268) (lf 1876069)) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 16644964464) (lf 99517816152213) (lf 99517816152213)) (lf 14027432139) (lf 61030211084331)) (node (node (lf 1008894837821505680) (lf 1490949) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738222026797) (lf 121510330785941) (lf 132507192090799)) (node (node (lf 10920724719606218145800) (lf 15301640209) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 35738221944865) (lf 139103053766869) (lf 208915598770236))) (node (node (node (lf 368645) (lf 3522841) (lf 368645) (lf 368645)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 180325276262408) (lf 1062977070778040516)) (node (node (lf 102814874558611) (lf 3408225) (lf 102814874558611) (lf 102814874558611)) (lf 101167352135846) (lf 14027448519) (lf 1071986469458493610)) (node (node (lf 15235113123) (lf 1884165) (lf 15235113123) (lf 15235113123)) (lf 106115557187765) (lf 123159866671304) (lf 9372026984762365821102)) (node (node (lf 8560118009301034123428) (lf 102265856147496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 9298167940976408625308) (lf 141304358887615))) (node (node (node (lf 1433745) (lf 3309867) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 138552693194836) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 1071984270166999206)) (node (node (lf 6241394717) (lf 3342701) (lf 6241394717) (lf 6241394717)) (lf 136901614280873) (lf 62128917192777) (lf 68726792429613)) (node (node (lf 99517413531813) (lf 1491079) (lf 99517413531813) (lf 99517413531813)) (lf 7084401006900703232156) (lf 122610245066955) (lf 132507192107185)) (node (node (lf 129204227498147) (lf 109963242962996) (lf 129204227498147) (lf 129204227498147)) (lf 14161584323) (lf 193520556703776) (lf 141304358904001)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 12684992683) (lf 16107618416) (lf 12684992683) (lf 12684992683)) (lf 97926681115943859833552900) (lf 9445746397715736690848)) (node (node (lf 14161191059) (lf 3522881) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 16644866148) (lf 1482805) (lf 1482805)) (lf 1053955576194228418) (lf 136905372803273)) (node (node (lf 14966841503) (lf 3539325) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 14698569923) (lf 8855504637150434525356)) (node (node (lf 127005875298467) (lf 12482723857) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 68725987057749) (lf 15168323762))) (node (node (node (lf 1613957) (lf 3293453) (lf 1613957) (lf 1613957)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (lf 113812943986883) (lf 195719848296484)) (node (node (lf 954862087049461892) (lf 3424597) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103915996881045) (lf 2081016) (lf 103915996881045) (lf 103915996881045)) (lf 14027432133) (lf 1630362445917274154)) (node (node (lf 2617548835) (lf 12885426181) (lf 2617548835) (lf 2617548835)) (lf 33539064504349) (lf 119311307415701) (lf 140203907735759)) (node (node (lf 92919941079177) (lf 15704342545) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568160) (lf 123709890928845) (lf 1711436585126035516))) (node (node (node (lf 1679505) (lf 3359011) (lf 1679505) (lf 1679505)) (node (lf 62126769446959) (lf 128656283091016) (lf 62126769446959) (lf 62126769446959)) (lf 128106595147973) (lf 1062977070777794724)) (node (node (lf 120407194820755) (lf 3514795) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542185) (lf 14966972619) (lf 62129722712165)) (node (node (lf 55528088969251) (lf 16107044869) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665325) (lf 1794139) (lf 62129856946225)) (node (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115288670369) (lf 140202833862863) (lf 140754603065534))) (node (node (node (lf 1695879) (lf 3375413) (lf 1695879) (lf 1695879)) (node (lf 132504104607913) (lf 15436824666) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 132506789404901)) (node (node (lf 10805813403) (lf 3408241) (lf 10805813403) (lf 10805813403)) (lf 1116998273120780456) (lf 132505178595533) (lf 132507057873101)) (node (node (lf 6641602578041397330052) (lf 14228185172) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 999920078253867210) (lf 141303419363505)) (node (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 123710025212065) (lf 141304224751809)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (node (lf 15906250925) (lf 105565599039546) (lf 15906250925) (lf 15906250925)) (lf 117111747289283) (lf 15369789635)) (node (node (lf 1220629) (lf 3342661) (lf 1220629) (lf 1220629)) (node (lf 1387141674337476628) (lf 16108011632) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 1679437) (lf 9150666052579048063176)) (node (node (lf 6509830173) (lf 139269) (lf 6509830173) (lf 6509830173)) (lf 102816351084699) (lf 186923151433796) (lf 1957999)) (node (node (lf 8486322024707362447494) (lf 13422362641) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 68725718556749) (lf 136904835801273))) (node (node (node (lf 4899282953) (lf 3244303) (lf 4899282953) (lf 4899282953)) (node (lf 12819243183) (lf 125357211287616) (lf 12819243183) (lf 12819243183)) (lf 927851487757353094) (lf 128108474425541)) (node (node (lf 466977) (lf 3359067) (lf 466977) (lf 466977)) (lf 846776247694688404) (lf 15906480325) (lf 130307900334283)) (node (node (lf 11208532131) (lf 14227767301) (lf 11208532131) (lf 11208532131)) (lf 35738221977645) (lf 990910679573217428) (lf 131407411994799)) (node (node (lf 128104984289447) (lf 2031633) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421873) (lf 139103322218653) (lf 139104127525053))) (node (node (node (lf 1417373) (lf 3408169) (lf 1417373) (lf 1417373)) (node (lf 62126769446953) (lf 17047289928) (lf 62126769446953) (lf 62126769446953)) (lf 128107668906183) (lf 131407277777095)) (node (node (lf 981871590655615122) (lf 3424613) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115288719541) (lf 16040845519) (lf 68726792478821)) (node (node (lf 55528894308389) (lf 16912449541) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 1558296054712582170) (lf 1657386792662171696)) (node (node (lf 58827831894059) (lf 128654135607336) (lf 58827831894059) (lf 58827831894059)) (lf 9445602264933595545760) (lf 1008928926708908190) (lf 141304359002361))) (node (node (node (lf 927837191354318982) (lf 3506485) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8855301943827497287824) (lf 138553095848026) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 136905372803303)) (node (node (lf 10805813397) (lf 3506545) (lf 10805813397) (lf 10805813397)) (lf 34638710399003) (lf 123709085556937) (lf 130307900350637)) (node (node (lf 8412526040113757855876) (lf 1884295) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405495) (lf 999919527894007962) (lf 141303419347153)) (node (node (lf 1053944579064430763) (lf 16644472884) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1613893) (lf 141302345490641) (lf 141303956250849)))) (node (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 123157785346106) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 125907840344261) (lf 15504007331)) (node (node (lf 46732801187861) (lf 3490121) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916265447603) (lf 131957099724906) (lf 103916265447603) (lf 103916265447603)) (lf 6241787981) (lf 9150666052579047833768)) (node (node (lf 123705863954589) (lf 11274616837) (lf 123705863954589) (lf 123705863954589)) (lf 846779546229620890) (lf 121510599237843) (lf 1648378493627121710)) (node (node (lf 89462576903014139050622984) (lf 14630469649) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588483047582) (lf 123709890977997) (lf 136904768684216))) (node (node (node (lf 237585) (lf 3408153) (lf 237585) (lf 237585)) (node (lf 16040452267) (lf 16644571200) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 130307766132933)) (node (node (lf 155035032059931) (lf 3490139) (lf 155035032059931) (lf 155035032059931)) (lf 105015777091751) (lf 5436465227) (lf 131407411765419)) (node (node (lf 11476983971) (lf 15033171973) (lf 11476983971) (lf 11476983971)) (lf 68723839311901) (lf 123709622493385) (lf 140203773452463)) (node (node (lf 128104984289445) (lf 2080785) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 8265136760400524181660) (lf 1153060608667254972))) (node (node (node (lf 385041) (lf 3522857) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 15436775508) (lf 106114751783085) (lf 106114751783085)) (lf 128107668906181) (lf 131407143526567)) (node (node (lf 1946378261) (lf 3359083) (lf 1946378261) (lf 1946378261)) (lf 136902151184567) (lf 62128917192783) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 1105937) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472877) (lf 122610379350171) (lf 1657386792527724592)) (node (node (lf 96218878664867) (lf 17047027752) (lf 96218878664867) (lf 96218878664867)) (lf 5033730115) (lf 53332555735073) (lf 141304358969585))) (node (node (node (lf 401425) (lf 3440955) (lf 401425) (lf 401425)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (lf 120410282221763) (lf 136904835915945)) (node (node (lf 14832345237) (lf 3187075) (lf 14832345237) (lf 14832345237)) (lf 1414164371881812010) (lf 8265082710607389065360) (lf 132507057823949)) (node (node (lf 96218610196643) (lf 16912539772) (lf 96218610196643) (lf 96218610196643)) (lf 106115691372719) (lf 68725987057755) (lf 9445818464107210014896)) (node (node (lf 3288703019) (lf 12886392896) (lf 3288703019) (lf 3288703019)) (lf 55530505150531) (lf 141302345474265) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 141841429446660) (lf 3162371) (lf 141841429446660) (lf 141841429446660)) (node (lf 90673421238059478307651620) (lf 15302312036) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042086981) (lf 8302034753247350751392)) (node (node (lf 1712273) (lf 3440961) (lf 1712273) (lf 1712273)) (node (lf 12550824099) (lf 15436906596) (lf 12550824099) (lf 12550824099)) (lf 129207314800843) (lf 136904835899593)) (node (node (lf 14966595743) (lf 3441021) (lf 14966595743) (lf 14966595743)) (lf 105016045559963) (lf 14698586323) (lf 139104127590573)) (node (node (lf 127005875314855) (lf 12080783412) (lf 127005875314855) (lf 127005875314855)) (lf 105015911309487) (lf 68725718605901) (lf 1859795))) (node (node (node (lf 1122437) (lf 3195149) (lf 1122437) (lf 1122437)) (node (lf 7449485359) (lf 16644522042) (lf 7449485359) (lf 7449485359)) (lf 8412670170696942895236) (lf 59930162274341)) (node (node (lf 117110136348821) (lf 3342673) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 138554572243056) (lf 103916265447589) (lf 103916265447589)) (lf 13758980293) (lf 1630363545496281162)) (node (node (lf 1008911880453079184) (lf 1491077) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 35738222026781) (lf 117112149942421) (lf 140203907735783)) (node (node (lf 10920724719606218129416) (lf 15302008932) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 35737953509409) (lf 121510733455517) (lf 208915598639164))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 1477224663142137864) (lf 1062977070778040484)) (node (node (lf 120407060603027) (lf 3440993) (lf 120407060603027) (lf 120407060603027)) (lf 104465954168998) (lf 14966989007) (lf 1062978719843958954)) (node (node (lf 8338730055520019054755) (lf 1884293) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187757) (lf 136354476007636) (lf 9372026984762097385646)) (node (node (lf 8560081976655523119240) (lf 105564391079976) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115557171361) (lf 123710025195727) (lf 141304358756543))) (node (node (node (lf 1695889) (lf 3457325) (lf 1695889) (lf 1695889)) (node (lf 106114751766697) (lf 17047388244) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 1044962122311188646)) (node (node (lf 4093878293) (lf 3285391) (lf 4093878293) (lf 4093878293)) (lf 136902151184553) (lf 101553310987325458780586000) (lf 110016382146554406048989228)) (node (node (lf 125905692598437) (lf 12483354682) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697964) (lf 122610245066907) (lf 141303419363561)) (node (node (lf 129205167038635) (lf 116560312827956) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 1585320401323032608) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3227907) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 2031798) (lf 15906218155) (lf 15906218155)) (lf 112713432342723) (lf 9445746396616225063072)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 138553766936676) (lf 33538661720085) (lf 33538661720085)) (lf 1053962173398221003) (lf 136905372803241)) (node (node (lf 999903581619609754) (lf 3383707) (lf 999903581619609754) (lf 999903581619609754)) (lf 105015911276715) (lf 14698569875) (lf 9298240007368015970476)) (node (node (lf 127005875364007) (lf 12483436602) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 53332555767837) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3326221) (lf 1122439) (lf 1122439)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (lf 127007083520195) (lf 1603340847750348836)) (node (node (lf 954862087519248516) (lf 3473749) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 846777897163571364) (lf 17047715964) (lf 846777897163571364) (lf 846777897163571364)) (lf 14832771277) (lf 131407546245347)) (node (node (lf 2885984291) (lf 12885991488) (lf 2885984291) (lf 2885984291)) (lf 68723570860085) (lf 121510330671253) (lf 140203907735727)) (node (node (lf 128104447402149) (lf 15704662122) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238511067168) (lf 139103322218709) (lf 141304224653533))) (node (node (node (lf 1286277) (lf 3162407) (lf 1286277) (lf 1286277)) (node (lf 35737416605737) (lf 131954818023496) (lf 35737416605737) (lf 35737416605737)) (lf 110514274869385) (lf 131407277777123)) (node (node (lf 120409073901723) (lf 3539297) (lf 120409073901723) (lf 120409073901723)) (lf 4362543157) (lf 16040714443) (lf 68727060930667)) (node (node (lf 55528894275619) (lf 16107217008) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 190221686366282) (lf 62129856716849)) (node (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 141300197695649) (lf 140202833862815) (lf 140754602934462))) (node (node (node (lf 1433759) (lf 3391797) (lf 1433759) (lf 1433759)) (node (lf 7084346957107568115856) (lf 128657491050586) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829979623499) (lf 136904835916005)) (node (node (lf 10537361557) (lf 3441009) (lf 10537361557) (lf 10537361557)) (lf 1116998273120764072) (lf 123709085573321) (lf 132507057873069)) (node (node (lf 8412490009117514285188) (lf 14630838362) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 9298023808193998979228) (lf 999920078253867162) (lf 141303419347177)) (node (node (lf 129205167022243) (lf 15436513332) (lf 129205167022243) (lf 129205167022243)) (lf 14161633475) (lf 123710025179345) (lf 141304224686305)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 12684992677) (lf 109963645616186) (lf 12684992677) (lf 12684992677)) (lf 125907840311491) (lf 15369789603)) (node (node (lf 3557007381) (lf 3408201) (lf 3557007381) (lf 3557007381)) (node (lf 1387139475112755220) (lf 2031846) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 5167996997) (lf 9150666052579048063144)) (node (node (lf 53330676293661) (lf 1187845) (lf 53330676293661) (lf 53330676293661)) (lf 855787295844221098) (lf 186923151433748) (lf 62129856929871)) (node (node (lf 8486322024707295297670) (lf 13422960712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548590) (lf 68725718556701) (lf 140754200363224))) (node (node (node (lf 9740205152083120300036) (lf 3326223) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16040468655) (lf 15436611648) (lf 16040468655) (lf 16040468655)) (lf 1035937878814244998) (lf 128108474425509)) (node (node (lf 1261038684136964104) (lf 3391835) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 846777897163456660) (lf 15906611405) (lf 130307900137643)) (node (node (lf 11476967587) (lf 14228168788) (lf 11476967587) (lf 11476967587)) (lf 35738221977629) (lf 972894631594852500) (lf 140203773485263)) (node (node (lf 101716168335497) (lf 2031761) (lf 101716168335497) (lf 101716168335497)) (lf 141300197744829) (lf 139103053717709) (lf 140754468831452))) (node (node (node (lf 1679517) (lf 3424553) (lf 1679517) (lf 1679517)) (node (lf 91880723694654925561987088) (lf 119860995244116) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 119310502125705) (lf 131407277777063)) (node (node (lf 981886983818403986) (lf 3457381) (lf 981886983818403986) (lf 981886983818403986)) (lf 101717107974313) (lf 8781650092566125297862) (lf 59930565189709)) (node (node (lf 55528894341157) (lf 16912523388) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 190221619118106) (lf 13577312605488510795824)) (node (node (lf 58827831861283) (lf 131952670539816) (lf 58827831861283) (lf 58827831861283)) (lf 9445602264933595480224) (lf 1144037465621381278) (lf 141304359002353))) (node (node (node (lf 1187857) (lf 3522869) (lf 1187857) (lf 1187857)) (node (lf 8855301943827363070096) (lf 17047437402) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328513094859710530) (lf 132506789404873)) (node (node (lf 12684894365) (lf 3539313) (lf 12684894365) (lf 12684894365)) (lf 33539064422427) (lf 132505178579145) (lf 139104127639757)) (node (node (lf 1368103) (lf 15704580202) (lf 1368103) (lf 1368103)) (lf 106115691405487) (lf 1810525) (lf 141303419347121)) (node (node (lf 1053944578930204834) (lf 138550545711156) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 46734143692867) (lf 123710025113761) (lf 141303956250817)))) (node (node (node (node (lf 73733) (lf 3547567) (lf 73733) (lf 73733)) (node (lf 1433647) (lf 125356808634426) (lf 1433647) (lf 1433647)) (lf 125908377215173) (lf 15772442819)) (node (node (lf 10182981059645553156100) (lf 3539273) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 101716973740197) (lf 16644915306) (lf 101716973740197) (lf 101716973740197)) (lf 6241755205) (lf 9150666052578913616040)) (node (node (lf 123708011454623) (lf 11275378728) (lf 123708011454623) (lf 123708011454623)) (lf 855786745484361882) (lf 119311307530437) (lf 132507192090855)) (node (node (lf 10920724719606218145828) (lf 14630920282) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9371806279240076607646) (lf 139103322218715) (lf 1153058409375531192))) (node (node (node (lf 368657) (lf 3424537) (lf 368657) (lf 368657)) (node (lf 12819226791) (lf 138551351017536) (lf 12819226791) (lf 12819226791)) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 155037179543579) (lf 3277149) (lf 155037179543579) (lf 155037179543579)) (lf 105015642841255) (lf 7449747535) (lf 129207851638955)) (node (node (lf 12013854883) (lf 15033475168) (lf 12013854883) (lf 12013854883)) (lf 68723570810925) (lf 136904298930389) (lf 9372026984762366017742)) (node (node (lf 101716168319113) (lf 2080913) (lf 101716168319113) (lf 101716168319113)) (lf 106115691323553) (lf 9298167940976811344028) (lf 139104060407996))) (node (node (node (lf 647185) (lf 3162411) (lf 647185) (lf 647185)) (node (lf 132503030849709) (lf 128657088397396) (lf 132503030849709) (lf 132503030849709)) (lf 119310502109321) (lf 127008828350631)) (node (node (lf 4093878299) (lf 3391851) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 53331750395977) (lf 68727060930661)) (node (node (lf 99517413499043) (lf 1187975) (lf 99517413499043) (lf 99517413499043)) (lf 139101174472861) (lf 121510733439179) (lf 132507192107241)) (node (node (lf 102816082665643) (lf 12215287860) (lf 102816082665643) (lf 102816082665643)) (lf 177026338684995) (lf 193520556802128) (lf 141304358969569))) (node (node (node (lf 663569) (lf 3522875) (lf 663569) (lf 663569)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (lf 129206375243971) (lf 128108608430249)) (node (node (lf 14832607389) (lf 3219847) (lf 14832607389) (lf 14832607389)) (lf 1414164371881811994) (lf 8855378520966094717072) (lf 132507057823917)) (node (node (lf 100616656707747) (lf 2080903) (lf 100616656707747) (lf 100616656707747)) (lf 106115691372703) (lf 53332555816989) (lf 8892402629997261095088)) (node (node (lf 3288703013) (lf 13423263816) (lf 3288703013) (lf 3288703013)) (lf 55531042021443) (lf 123709890961569) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 11879686315) (lf 1884342) (lf 11879686315) (lf 11879686315)) (lf 97926090784102505085681668) (lf 9445746397716005191840)) (node (node (lf 10403094675) (lf 3473729) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 128658162139236) (lf 12550824083) (lf 12550824083)) (lf 129207314768067) (lf 136904835899561)) (node (node (lf 12819095707) (lf 3473789) (lf 12819095707) (lf 12819095707)) (lf 103916399648939) (lf 14295916739) (lf 9298240007368016167116)) (node (node (lf 100617059360931) (lf 1490961) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 68725718605853) (lf 1859763))) (node (node (node (lf 1220741) (lf 3244301) (lf 1220741) (lf 1220741)) (node (lf 3154468903) (lf 138550948364346) (lf 3154468903) (lf 3154468903)) (lf 8412670172895966150788) (lf 195720318328900)) (node (node (lf 810733704834072708) (lf 3375445) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916265447573) (lf 17047617648) (lf 103916265447573) (lf 103916265447573)) (lf 14832738507) (lf 1630363545496281130)) (node (node (lf 1008911880453062800) (lf 12482723845) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 68723839311931) (lf 121510599237829) (lf 132507192058063)) (node (node (lf 97318121824421) (lf 1884177) (lf 97318121824421) (lf 97318121824421)) (lf 96716463925156082222497824) (lf 139103053766861) (lf 1711436585126035516))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 35737416622121) (lf 125357748158536) (lf 35737416622121) (lf 35737416622121)) (lf 114912455614661) (lf 1044961022799544484)) (node (node (lf 120409073885339) (lf 3473761) (lf 120409073885339) (lf 120409073885339)) (lf 104465887019174) (lf 16040730831) (lf 1071985919098699946)) (node (node (lf 1351717) (lf 15704342533) (lf 1351717) (lf 1351717)) (lf 106115557187741) (lf 136354006204616) (lf 9372022478413690945710)) (node (node (lf 8560118005452542083208) (lf 109962437656616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 141300197728441) (lf 140202833862875) (lf 140203773386943))) (node (node (node (lf 1302663) (lf 3178801) (lf 1302663) (lf 1302663)) (node (lf 132503030833321) (lf 123159932829786) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 1071984270166769830)) (node (node (lf 6241361941) (lf 3342703) (lf 6241361941) (lf 6241361941)) (lf 864792845495992488) (lf 114912858317001) (lf 132507057873125)) (node (node (lf 125906229469349) (lf 12886007872) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401697948) (lf 122610245001371) (lf 132507192074449)) (node (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 123710025212121) (lf 141304224751857)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 11879686309) (lf 16912924796) (lf 11879686309) (lf 11879686309)) (lf 117111478853827) (lf 15504023779)) (node (node (lf 14161240211) (lf 3391811) (lf 14161240211) (lf 14161240211)) (node (lf 11363464596172608667668) (lf 17047519332) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 1053962173263995074) (lf 132506789159081)) (node (node (lf 1318945) (lf 1105925) (lf 1318945) (lf 1318945)) (lf 105015911276699) (lf 981901281160872082) (lf 9298226494919463764140)) (node (node (lf 6715398561535624495238) (lf 12885426193) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 68725987057741) (lf 141303956185273))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 11879702699) (lf 119859653066816) (lf 11879702699) (lf 11879702699)) (lf 127007486189767) (lf 1603340847750348836)) (node (node (lf 270357) (lf 3490133) (lf 270357) (lf 270357)) (lf 846777897163571348) (lf 15906513101) (lf 131407546245323)) (node (node (lf 2886000675) (lf 13422362629) (lf 2886000675) (lf 2886000675)) (lf 68723570860077) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 101716705222823) (lf 16107044881) (lf 101716705222823) (lf 101716705222823)) (lf 11806208974138999439392) (lf 123709890928797) (lf 141304224653501))) (node (node (node (lf 1417349) (lf 3211559) (lf 1417349) (lf 1417349)) (node (lf 62125695672361) (lf 16644636744) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013063) (lf 128108608643271)) (node (node (lf 120409073868947) (lf 3375461) (lf 120409073868947) (lf 120409073868947)) (lf 3825639465) (lf 14966972615) (lf 62129722712141)) (node (node (lf 29140078370853) (lf 2031621) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 190221686366234) (lf 62129722499121)) (node (node (lf 58827831877675) (lf 125355600674856) (lf 58827831877675) (lf 58827831877675)) (lf 7121298999747529801888) (lf 140202699612367) (lf 1153061708313116862))) (node (node (node (lf 1695903) (lf 3424565) (lf 1695903) (lf 1695903)) (node (lf 8855234388183685070992) (lf 131956025983066) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 128108608659657)) (node (node (lf 12684861595) (lf 3457393) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 132505178595529) (lf 139104127639781)) (node (node (lf 8412526037914533249156) (lf 15033491552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 999920078253801626) (lf 132507057856721)) (node (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235375299) (lf 141302345490649) (lf 141304224686273)))) (node (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 15906218149) (lf 116560715481146) (lf 15906218149) (lf 15906218149)) (lf 125908377182403) (lf 15772475619)) (node (node (lf 5704491029) (lf 3424585) (lf 5704491029) (lf 5704491029)) (node (lf 1387141674136010772) (lf 16913318012) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 6241755211) (lf 8855486620552901755048)) (node (node (lf 6510092321) (lf 1089553) (lf 6510092321) (lf 6510092321)) (lf 855787295844221082) (lf 186922681532436) (lf 62129856929839)) (node (node (lf 1384489) (lf 14227767313) (lf 1384489) (lf 1384489)) (lf 9371810785588751548574) (lf 105180088500219139439820828) (lf 140754200363192))) (node (node (node (lf 756683911430455428) (lf 3227925) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11745452199) (lf 128655746220096) (lf 11745452199) (lf 11745452199)) (lf 1035941177416278150) (lf 130307497681093)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (lf 105015777091763) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 12013838499) (lf 14630469637) (lf 12013838499) (lf 12013838499)) (lf 68723839311925) (lf 990909030104334484) (lf 140203773485231)) (node (node (lf 128105521160359) (lf 16912449553) (lf 128105521160359) (lf 128105521160359)) (lf 106115691389105) (lf 139103053717661) (lf 140754468831420))) (node (node (node (lf 1679533) (lf 3457321) (lf 1679533) (lf 1679533)) (node (lf 91882494582086001678942224) (lf 123159530176596) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 119311039013061) (lf 128108608413863)) (node (node (lf 981886983952621714) (lf 3506533) (lf 981886983952621714) (lf 981886983952621714)) (lf 136901614297269) (lf 1712209) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 2080773) (lf 95119098552483) (lf 95119098552483)) (lf 106115557138589) (lf 122610379350227) (lf 13577312605488510795824)) (node (node (lf 10994520702001000833058) (lf 16644374568) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933327044768) (lf 1144036915530023070) (lf 141304359002337))) (node (node (node (lf 139273) (lf 3359035) (lf 139273) (lf 139273)) (node (lf 12282405043) (lf 125359358771296) (lf 12282405043) (lf 12282405043)) (lf 120410416455883) (lf 132506789404841)) (node (node (lf 14832378013) (lf 3252619) (lf 14832378013) (lf 14832378013)) (lf 34638576050203) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 25841275035683) (lf 16107233392) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405471) (lf 53332555817045) (lf 141303419314353)) (node (node (lf 1053944579064422562) (lf 17047126068) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 55530236715075) (lf 141302345490593) (lf 141303956119745)))) (node (node (node (node (lf 172037) (lf 3383707) (lf 172037) (lf 172037)) (node (lf 3288719403) (lf 15436562490) (lf 3288719403) (lf 3288719403)) (lf 125908377247941) (lf 15772442787)) (node (node (lf 99516339626131) (lf 3162443) (lf 99516339626131) (lf 99516339626131)) (node (lf 101716973740181) (lf 138554169589866) (lf 101716973740181) (lf 101716973740181)) (lf 7315497029) (lf 1925227)) (node (node (lf 123708011454621) (lf 12080021509) (lf 123708011454621) (lf 123708011454621)) (lf 1548349) (lf 119311307530389) (lf 140203907735787)) (node (node (lf 10920688686960707141640) (lf 15033171985) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 1581121) (lf 123709890977949) (lf 2072701))) (node (node (node (lf 630801) (lf 3473689) (lf 630801) (lf 630801)) (node (lf 16040452263) (lf 17047224384) (lf 16040452263) (lf 16040452263)) (lf 180325276262468) (lf 128108474179749)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 855785096552530086) (lf 7449731147) (lf 1071986469458690250)) (node (node (lf 15235080355) (lf 15301640197) (lf 15235080355) (lf 15235080355)) (lf 68723570810909) (lf 136903762026697) (lf 9372026984762366017710)) (node (node (lf 128105521225897) (lf 98967321215016) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 9298167940976811278492) (lf 1153060608667254972))) (node (node (node (lf 148439304618000) (lf 3195179) (lf 148439304618000) (lf 148439304618000)) (node (lf 106114751783081) (lf 131955623329876) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 131407143297191)) (node (node (lf 2214830101) (lf 3441003) (lf 2214830101) (lf 2214830101)) (lf 106115288703145) (lf 62127843418185) (lf 68727060930605)) (node (node (lf 125905692565667) (lf 11275395112) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971885) (lf 121510733439131) (lf 141303419363565)) (node (node (lf 129204361732267) (lf 102266661453876) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 1585320401323032608) (lf 141304358969537))) (node (node (node (lf 1187977) (lf 3277117) (lf 1187977) (lf 1187977)) (node (lf 12550856883) (lf 16644833376) (lf 12550856883) (lf 12550856883)) (lf 129207314784459) (lf 136905372803301)) (node (node (lf 8117414157133615939732) (lf 3375485) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1414163272302936090) (lf 8855446076609906966672) (lf 139104396091597)) (node (node (lf 127004935774371) (lf 11274616849) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117047) (lf 51133398294605) (lf 9445818464107209818288)) (node (node (lf 4094042157) (lf 14228570196) (lf 4094042157) (lf 4094042157)) (lf 46734412161093) (lf 141302345474257) (lf 9482770506746634698944))))))
set_option maxRecDepth 524288 in
private def p2477948 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ac1bf8b83123e0b3c3cb891b0cf6250a5e5c1b30fbe24ac5e4c2cd05a2247c48d8b3b178f06144a14bc1957222aa427c91f059e246c5bb89428367008400f801d016a20f441f88171032221442b8899109e2e4448f8bb5063e255c5e0892b05b60dfc1e882c5048a05d40d98796978b0dcc5c94bc3830a198a5c8c023003a2cec16b81750f2e2e445b04bc1816e0c7c5df8927064e0c844a9891f04ee2cec16b8bad17161ee40ba8797055e14a45c88542977f09fc1c48316909f213c5dec92b0fbe255a427c0b70756255c3e98953109e0c9c1c4892697771e5433c894297732e8c4294bb78e721f225dac021003e007405a8299174e20ea5d9c23d00e52ec645585e5102e23125d7c6730f292eb616b879897572e9c4414b91804200743488b9097530b843cc4ba7920621b25d2c8951747240c4684ba18e020162420c8cb10812e6e3458794908b23ec4224b878d222d22427c31f066e0c9c48f8927016709e418b4001816600045c3884e970b09fc5cd484f9256248c0878b851732213a5cbc023003a2e343cc89330a7e2d82427c93b1256248c05b8021003e00744a782db17060b04162891f0f1209fc140884f124e2e844a9832d052a21b44378815102e214c4828ba307ae1e5c12281b383662e5a5d1c7f50f461e944a585750af61b3449b8947090e15c25d0c915121e1fac1e983d70f2e0d6c11881b304de2e7e3398190973b09fc16083c7062d2e6e1a48316970b24ac491810f170a2e661bf8956970b24ac4918021003e253c16d87f717060f4c48f831f170a0a625cbc19b12352e561a78316972709fc1604b87822e24ec49180010166008400f894f170e254c5c78b8b123e2e1419b82989723068448d4b8f92761f744ab4b8d8046007c28b4b878042007c5c38b8d052a247a5c6c7e91717008c00f801d05ae1e6429e8541126624bc28b88a9102a22542204b89883e01625c3c7e9170b008c00f8873103622bc5c2891b05ba1e6429e851712652e16436881510a6008400e81a0970709dc16b82c097030c9c3d24b7f9032215a5bec4850ae52dee209852e96f31c1402c4b778cf62dd6172879696e7162c28c4b718e4a1f2a5b7c5b50f692db6481890096d71fdc3ca4b6985c21e5a5b3c379158d2d8e13b82d305812d7e3898662800302cc0008b5e96bb14145ae4b5f9246246c0ba810f0042007c4a782dd16760b0c48f827f124e2d7c14c886d102a22545b1894296cb121c2b94b63909e008c00e867b158a10b45b0c441125d2d7e48a801b063e0cb4190895312561fac3cc87970f6e1ee41ec8691096a099402c85b30b6e150a5aec5990ad921d640e887496b70b9413581c896b30d6c02c4b57903622ba5aac7eb0f312d4e28b8b5191aa23c44564b4f852a22bc5a6c8cb10e52d2e48188a896930b8c3cd4b4795e621c243bc8f911d921462bd87a4909f243c00d884785060a0400c43a391ee21421d0c7eb00870b6c3cb4001808605d40598021003a248c4a78001034a214c40a886d1676247c020c021003e0a52000c17512460e841108b3b123e0104010801f00020a540bc886b109e207c4058877108e02ec1d182fa968b207c43b4b4384ee0b4c1614b3f8fb21ed259ac2db0f310e861b783a1058a0b6c49543a3848a043c18f83a3065a24ac4a982db0fd60f62489c41d08d1236e42f885890c319b43ca485f9036226a407c6ef0f6d0a3e29f8794844f0b843fa87968087089c43082f50166010459a80bd1246089c0ba80431226008400f8001128605e442788511016203c42f883303b2017c237894f1676247c147886b10da21c4439881f102a206440d88db112a23544578b3f0046008400f86790c56145c49f89330c1e107433186430e261b243524b3f967e24ba5a0c7250f012cfe011801d08812cf61ac83d8966b089c423880b109e2cd259dc27705ae0b0a59cc7f30f292cde1ac87b6966b00040bc48618086010400080bb03ae2124472886096670cb41484b3189620162597c4030c552cb607e85bf094e12d43624b07894e2c1a595c21f03ad2ca644f88fb11212c9e323864509661bf402c4b258c8e19142598420962713445894b238e7613440394b2183da1b1a58fc6cb0d4d2c760bf867b0cc92c6e38e86c696331b4c3524b1791fe2c5648688da962709040394b118fb61f22587c61b00312c36254820d00b12c2e0f3831c961312a42b84b0789521ed2582c789061215b2581c1dd06312c0630a878a95ff1cac3ea87c895fb02644f448fd91fa001257dc0930a292be60a3864895ef03f418b4af5819e15b2579c81911a92b460a68ad095e31ac43e087b695df1ae43e54aed8c2e1e2a404c80900092bae40a88a90a292ba632486430d0e05aa573c09905252b46002815515a12b96286850b00312b8e2d3805895c30d4c5654adf850a0a1c00c4add8d821b1c10c84a900b12b6e3e987cc906320c456cc045104b202c4124805900e20140024ad78c3a121c3624ad58c3a187c00c4ad3800a2b460228805159f23ec4114acd8fa61f2a565c6f70dea0162564c4850b9e15aa563c27906860c5a562c78715652b0e36e8ac1866e1e8a55fc403148910ae2158abd89020fc247ec05f101223f44184abb9062017a55cc81712092ade1f283e10d7d2ad60bf8664956706143324ab182b20ac2557c027010e03b4068806100b1) (ReplayFast.packedGroup 6 0x14fc3488679015a02a4150801303220b0c4c44c9b98ae18a446a881910e21e5c18f809305920a9c14c898499331f4c4de4c9598ae26b44dc8c938da631dc647c90518e7205c46986288333162c0cc8514973f150429e89951332100c5a9862c83332f043d440b1932226046398093028e018c030895d0092011c48c82d118e20ab44c4831f06d22cec160817506de0e643e987970332045c05889a1034614f412980a91362004c5cf419985a202d40cc83a698e7051c6394c8d98be2612626cc4d1301315e4da8147010601fc62b8991190e26140a9898105ca324c0e54c8785c2321a55ccab911a5321e0418081131226f41bf87df07ad315e4da8c57102a23ac44a8883028e26b464389b10d96323c64a898102a6094c6468985132a15044d0811705a20ebc4c4831f192f0b5c13b82ac992b32144c44c8f8d96323c4ca8c8d1302324e33d89a89923138c3a84c8f8cf226a2646c2531912268429e89990806322e01984409913138c3ad4c8798da26d2642c08300fe0b740e54c838802189a640c3f7088131fe36987a898af315c4da4c7d8fda1ed263dc655058d31e62ba83f30a6d31de36987a298df09ec13e80188dab1b54202862698af234462b8c6e98eb19cc3f3879698e731c41584c6f935a188c3138c638d9631ac4d84c31810a020c36486cb1861315e62b898102960544454891500ea318c4ca853f0a8226644d0840507fa31bc28a858d15a531c613b898898df245403a809715a5318e63189b118db188c635c9bd135231a63398b4098cf16443d04c658fce1ed2631cc571302100c4cc862502a6261448081470c46012c02487490e16262416b827705620ab4294831f1706318c3d189b898c7018c030834f06b20e64630c7d30f69317e16b898890ef21dc41e4c57828e020c03f89a9136a19ec62b4c5d88c6150a62dc6cb0c4d316638a8830959f045c1d748319062017a426c045159e21325a0c0850106012c024872516821c3c3be4c57987e071262ac7c90f6a168c2e94c5385c6072a628c0950525313e04c851690170c841d5480990162022626c2dd1311312e1c482c69683021404187d5168131260ba8c4786de0b1a622c3891311310e04c82989047208c0224c4186f20f5261fc185131130f604c85149877100c3134c3986de0c5261bc099186b2d4c3134c338da61e82618c783136130be19b87a4985b100c3138c2b96a2144a614c78b07da30342ae87b4984f073c0ea854f0a9a02e4238846d15a530960a98c2118472d1c3144c218132054c1678294913f23ec44f436787c21294213436586ce014c1b24c1f8a0a15b25b7c7ef183a2d6437f8b6e983b1ee43db85b71795306e0c281c896b30d745ac4c19895e12ac3214c178e5230560c4866298270b6415f4c0f981e30462d887030f69303e5bc87b50f6e16cc5ac4c0d960e1222605c7c90f9a0e0c5894c09896a01642d9870e980f12c42104c058962109a601c7290f012ff65fc87030e0a2ff2600c60f0c8d2ffe5fc87010dfe2ff6571805917f70d743dc4bf98f6a1edc1ad8ae297ef0b3c01980b495c716a45714bf58e5613bc3c04bf386fe1f325f8c359055d2fbe217866097db2454487873b0e7201ca5f5c27705812fa633a8662974303dc25a8ba097cb10443234bc98f0608d43bc4bc784ca072a44cc8f111312ef63648642976b16b420e85389733085402c4b9782ea198a5c8c175033d2e3e0ba82c297170dfc1604b738e3e2c425b0c6c90ead226e5a3829890db094c0d240018002253a274c4e9096d215e308878a909f14b415948358046007c5b9481f84f20d0c156481380be204c41a40019246000440f8bc91256213c4918001179224ac5cc8b8290730cb417e481f9072207a41fc4e30bc520e659d8bbd05a22f1a40fc91f059a2ef2000c92300022e3c44d881f125620e448f82db0042007c14a886d10e6205440d8895115e2e5a41cc92300022e3c44d881f12562e645b1481f8042007c40f8117127614f44998b8b123e2d3c5c6481f8046007c00e80b5107220ec41f881f102a206445988a910ae22645c8891f176a2fa418f89530f7215d428c89330b46153c49b489b92462d845f281171276043c5d6891f0046008400f801d0f321e545dd82dd125e246c5f581a510a6216440a881b10da22a444d8299088a0cdc26b89530c1a15d42d6851912652fae129894b0ce6250a5f2cb3512552d8600e801f016a20fc40c889900462eec5b04b8f97ca2e3a5f4c33717692f964918be50f222fa45de801d003e02d441e8817110a2fac5c182c1123e09fc5da8321124d2fae1b783ab12ae1f4c1c48953064e249a5f2cbe517d3045c5de4be78f0e1b025f2cbbd003a007c05a883f1032215c41e8817110a248c5f2891f176a0cdc4a987d312ad2f96010801d17062cec13b82d706de05d43cd83ab063e068415681ad12352f8e1b78b8297632ec428c4be19152240c4614bdf85ae1e6a5eec0cf06392f6e37d805897b30d643dc485b903a216a42ac8f910a92f5e11e839897ab2f343d24bd396a62cba000c001129d2f4620e8642979f0dcc18b4bcb8dfe2e820d9c37f16c50006000892303660dbc5c1891f179624ac16d8bc5058a249c1798bb5059e2f1e5e3891a979b2ae44374bcb86de02dc1668bb5063e0bcc493827f062d06ce491800103660b244ab8bcb1792)) (q (ReplayFast.packedGroup 6 0x1e242438ad7062615ca577c4170c86194c1f845d78bae2b5613f89888baf1ec428d80650096012402385d706da1f8c3f285c30b7e14143e8878b102a00540678573063a1aec245481580ca018c4ae8919161e2b543a045d793122e0c4da451b8bae26d44c488150a361f145c1451b9312205413b89b505ae34042eb8c7119e2019403180610092011c5d6853d0a52146c2e982af0562156c1b4878b07121f2c09c831d0d731ae40f84815931234042eb8cf100c2012c0248047130a0db440a898d177e09fc1c4855b01a632cc2df80130bd2018c024878b062a2bbc0f8481599e226e46808991066e26244da8c7119ee26c42ba8b811202241440a88171106230c4378cb7134214f42f4879905920b74149898104a602bc1d74d018bae26d467fc98919fb1f7c041808106fe33ee16d83d699f30cb43d24cf78bae33dc3ed89b499ef175c4da8cf70ce626a267bc08501061e0467ac725135133ce1c487ca99e331c403280610b4616b42e945d798e2019403085d50b32175a677c7450d7d33b62f087a519d72db44614ce98f360b6c3ff4ce7816e153a40dc81b119133961b7875319c71c4c3e54ce190aa231266fc0a305653376669878a99b7021404187810f5a1df266cc08501061f9c66bc6730f0133563648626998f026414a4cb982a60a445a38b2e996b185c35f4c71937a012c0238c710b86171c2e04c7180c2019466385d30ab232e465a85450aea31c466a8281131133563e9879719a226940ff8cd50e5e26a266ac78700c601243e586c7061a07ba668c66d1351206e644881b11e532fe0248919026e05aa638c999197e31c44c24cbf859230f404c88af103621cc149898905b609fc65f4cb5996a01840328cc70ba6156c6688cb899a7004c00a862099a31e2c4d48aed0c1e2c3c4d287470121333e4548815199b230c2f04ccb810a01fc032895d0096246421c842708c5332604c8984961f257448c8619161d331e2f38cb8998b09dc65ec60f0f1532e64da806500c2012c0238cb90bd217543e985c299731e644cc8575197217a465e898501321454457881b10e6262416e89810f2a30844d4866d1349330e019815310d9330612981a2997315d403280610096011c4d085d50b861f4c65c8985197b2eb44c44cb99332026428a88a9102a230c4c482db132232de08b85e0996b15d403280610096011c2ab85c10bae16ec3eb85e7133232f465c89990f1232f46608cb5013232da660c7cb136a26244d48c7b0f2932d6457881b10e60b2465a89b51312261416d8389052632fe4c88321131932f63cc89b49977024c04c82af130932e665a8c3d130932de4c28cb598be26d2659c061008e023c0694c6b98d60ec462283629963019403180490f961f243db87b519620c0c0f78141028630a435f4cb180ca012c36186c10ab20fbc2444c6b8f320ec40318061069e2eb41c94c698d9631a44d84c6784a61d4a631c08501021f742a08609132a15d465741ff83fe26f2618c5750f6907fe62b89ad186226e4369862911a6205c48281ff132a14fc2a08999134220662c587a083ff26b462b8c3113721b4c31488d5103222b43c68085010207fc4cc84030a2615d42c5858113422674468c5c70c1107fe4d68c5713721b4c31488d3102e2414468881511d614f44d08c6718ee1e842c781fe9863315c4d686231862318c3144c318c4631ac46a8819115a1e34311804b00921c2c3da8575186226842a0853d132a2664657c4030a2530c63c680490c46012c38587b50aea26c446888151186176461889990a7e2654656c4e30bb930c62ba88d5103222b43c9878d0e8e188c03280630096012402389190a22144c2dd8403132a19e43488c3d0e8226143e48c710562155c0b6888b82721e2a074cc57135a188c0258049111614fc2a08999134203a43c6868b13621c2c365862911aa206445685150aea162c3da89b881d326b44de8c310fa626e436980e89863222c29f89990a82268462b89ad0c46012c0248c310c52235440c88ad0a2a15d42c589b90f6a31ac3854c6d810601fc62ac2dd1835222e4ca89ad18ae222c4cc853d1342188c025804918da26c438586cb09c618a4468881511d626f44d686cb0a7a019403080e90ea232643898c5499570b741614c698da630c43f389b89117100c5e9474781261d1c44580e913692e7e171879681d326b462b8b9f134226e431488d111a6205440b88eb120a31dc3d080e90b16163c4cc853f132a07fe4d6891500ea31b44d884e319121d4411281ff18b1201e403882f00bd222e4458623137a26d40258049008e24643e987b70f721c2c29480ad0152004c00a808b04fa1e2c63486209953062c59d4ca7831619a2652c18b0cc9328e2ce87b8907f045c41f4747911626b436486d30d9626e44d887470fce1fb43de85290a891efe24585728e8f222c36489ad0da626e436589b119420214041806500c630c43bf87bf0e8e14a433a86730a8d32863ea87b69117222c4da4c9f8faa1ed264acc3b08062d4a445c31f0c4626b40428083008e246464a888b0d921b2c4d887e70f0631943398529015a02a41508013002a022c64dc6210f15222e0498c5719362e7c4d0481d903a222a64ec48b0ae1326e18f8c951932176418f8c950c46012c0248c9b193a150c29489a90ce61c2c3da4c9d8f26018c4ae80471232) (ReplayFast.packedGroup 6 0x3bc2b8482f91f620ba6abcb47052135561f0848a9aa729c429f8a429aa3009c07c8bca9a9f009c01585369a9b1f443e483791005352e0ff89b49a93144c5a8862a9a671784057c0af0a2934563e987c899b71f6c3ca49019202240c664c8c3196d31be129875a98bb33fc4de4c578552191a5a6c033088507fe0ff89a88baf09fc16341ff83fe146c5a685d695cb062c16348af9232257463745d78bae315c0ff86170162146c023804b0b8614143c588af15bf211c4c448af8c2e012402584870ae634dc1898c7116361c422ebc1ff15ca185c0588063009224644ae85d713721bbc3228c5d0c2e198c4578ade8baf07fc5728c570c2e02c428d806300c2011c025879f0b8614143c589bd0e5e1f243e886610bae1f7c6998392922714fc4894c5783fe146c62b89bc99771b742018c8f8f4231a65e08512915723e44554c6386261e2a62bc7dd11a52b9605885750cda19cc33c89a51362265462b89b90dba318c4d0859915c9318e336867318ae0124025871103fe185c0588063008e24644ae85d90b86141456f8c5d8e5e26f262bc1ff0a362d364de87d311a71cbc3e441ff816215d44d681ff0cda19cc33c89a51362265436588d30b462b96616899891a71b2c4dc80b10aea1e84482890111f2240c46988c30c4e100c4cc8599195a26820ffc1ff0f2a31145724b3d84fe1e2a572c9ad03fe34544dc89b10d9a02c42ba8ae5133216644d0879b059226f42eb87df131a264419387a71202240c441898918da26041298ace95cb07fc68a804b008e144468d85c2915f04cc57241ff8162146c042807f1232012c45787870c32183c4d281ff169a16742d18999084e03a462b8b3d19b6317262bc0b10b4626643d8879119752d360ff88af0aea183c4d289b9135a31a462b88c9991e1e820ffc8af0c1e07fa457c8c9169a22bc622c7db137922be023804b115e2d342fd85c30a4e26e44d680490aea26c438689bd0d9a190c2eb87df134a26344c88c57191e2e025a6c8af135a146c024804b0f2e2d344d8870d137a1f2405889b90a360124023891912ba012c6a489990b86150462289a50c8619142108cc9002e0f7c0b581a90cc931166228b5118c535262ba85270c86269456a8ab91889351e47c88d2969b02140418b4d0f01351604c8c8c915f23244578d0716832d044de48af993223243cb8c5f115d332614e816115ca1e2a457c5750a3602c42ce85a31332232459e89a50f2e0b240318065130a150c04c8c3d115e232c4398cc90c8e112433286610e861f3415d89889993051c14a4b3d8f2e0124025862301d21c2c3db8cc900c6018416b834f167a0e4c3e689bc907b23e441e4d339a66211c1f385729a871f7c3cc4d418fea2eba69fc2e70f35225e47c88969a7b028c1574adf8f161afc360848702822b7a66dc64f0cb2336a69dc6bd063934e60b381c09a6f01840238d35811a0342423c91912ba211a699c061008e09fc14180d09a5f09dc3c54d0f92322574637878a98d7045c2f240b18a3602140408047009602c463585bb0b82343c4de4c6b98d626d2694c7d50e4a1f2268fc2890f15345e1a7839298d7347c2d689a11a2e02c428d8049008e34a44de87cd0f321e543e48d2f0eba31aa697c7c90f9a1e643ca8d2f135131ae63587b69a5f26c4389836f134a012402586790e5e26544d6870b09c61b2c3db831f0762264469787511a6334644434d2f859234b608b83aa9a57045c1d64d299932347e058851b010a0204023804b1a3d349e04280830d921b4c3be871d135934960bf86629a470dbc15f4d218cda198a68bc51b010a02c404080470096345c68fc5bf0c1634764da8d1b8fba26f2489c6851225345e68b89b49227021403f89129a2f334468b4d1991e223ba68bc0b11a2b32643ca4d1389c610fa688c2790f152b7e56f81ee9a1f1f5c3054d0d84fa1e2a685c0650096005c09a84890d8934263408bd09a0f1be404280830fce341633f8782969b1c944de48d58c1e059c3388646901722bc5a682928163202c2fd851b0aea26d429e85411332265405889a50806144c45688f111aa26f43e489a9188b1c9439789b1185326b462b8cb2816326f44da8cff01612cf6041808105c22cf2058c80b0bf6012c02389b50a7a170428d87cd0a8226544cc80b1188a2632454c013002e143a058c9910a361f3403180610aea0bbc1c98c290a2a22a44578903119620ec429888310e602c44c282cd06420a4a058c99105ae1e5c33f8687136226041688253006602c40d24c298a361f24031804900ca024c04c898505ae09dc15782b10f2e1ecc0b0867f0cda18d461481ef0d8a1d02419c83300bd340e33586429017011c02585bb0b7e268428d8575136a202c4de4cf58f260f5a405c7d30f921f3467a89b1101626a43e987970e5e232633681ff83fe2692405c80b19fe2642405c2c90a7e2654271836f022e177c464898911960e2416b8889131a202c4c24d018df2328267bc7d917e533c646588c88baf31142eb4ad58d9a1e8235cc015019e1efa2ebc5d70a36012c02386b90faa1f842df85c30a0a2b5438f87d095ab33c456a8314902f205c049886f052533c6031804903e2050c0a0878a99671b2c3144815962e1a9a35cc5d70a36018c0308049008e1f4456a8315062e20540698cb300261ae43c548158abe033c40a878a98e3))) (q (q (ReplayFast.packedGroup 6 0x189c54747478e8e269270ac6d30c4d384e31388ba9bf737ec54d86d315112abe005861112f22aba5a6c4e316993846269874500da1752707c029004e0ac2706c61f1c1709ec3c54e0980d6019c2ea4e078eca1db435f4e058a0e18743c54e038c321982700c27b0f1604e41564dff855e0ad413d816c9bfb0b444e04dfb8d9a1b745434aaf8a0a184420b84870a6e1afc4b185710de22aba6fcca0512f627726fbc017028212243634df59be616fc2974df38a6a03ec2974df184fa14243c549798a3616844bc4def840e1b026f6c88f0af624326f5c3e1082625f24bbc01304fa25da6f4ccf90f421b744f54de58cc619a4229869c9b7f0cb436e897b1b4f2f343d14d95851200bc1624c0f80aa03425c2c031005e19a24bec6bf12c61c424aec13512b925ee0a98b3292f315642d2896300b125de051897585620abc10a816c92e71414243847f0ab2108c29749718a7e19e43cd496f8596054c148496d93fa0a0414188f092d71844282841712d3121c1f849678a7e2596342879a92c71afc10686c692bf045c16883ae92bb08240b5495b8fe2303a00cc94d0031255649a895e929324b44ae4939924a256a487c955121d243649e890c9207254448148fb92b223ea47bc94911ed23c649888f091cb248447248cb928a232a45dc941117522d648e88b4916724a4459488f9272223a48cc373170901ce48c8072911b24644464881922e2202016c025005921f600d887c92c300a46d34911845e365201bc025006d00e60128038803b01dc00e4073922201ca008c01100e5003e0078072801b0034039401992ee00624afc96b003125764b3801892b7258c00c490f92f60062486c96f0031240e4bc801891f725f400c48f792ea0062478c969003123964b08018919725cc00c48bb92e2006245ac95f003122ce4b28018911f25b400c488d92ba0062440c95b003101a6034801880cf019c00c403180620062017c02f003100b6016801890fb243c00c406b80d60062022c88100890016440800490232394408480d91ee203241bc8f7106d217647d885c87bb240c1ee4879920622d2432c90310f104c64868130909724344594843911a21f2416c88d108520a646588ba840b23c410243dd911e0f72102c865040904c64258130808b20b40224827904e0112408c829008900164088004901b20340024b218c3e2c82464c6dd11912bbe30c8aee974302045d04d7d806235f2417c08d105d1ae628686b8981700c46054bff8fde2ffa685c6111b7d32c609c8d0a982f1f4c6584b9d87122e721cbc66f072d2dd63438b7495cb0a045724b9584f22e52591c61b182d2c760188b229637185c58d425780f6095a04ec01f013910260118408880f008c203440b8046102a272c07d09c900d630d8b1c803b007401a4da78412369a6d4c7eb1b51207e170881e9b2b020c6f24d6f85be3652636c0851add301e0158c06980b19ec6364b2b80563012280c0850a0110e60188438886700c42194435806210d221bc031086d109601584248a07021428144fb810a13ea27fc08509fd13f604284fc814f009c05340ab804e02aa054c027015109be041826e84db020c1364273810609ca13ac08304e904860408120824b02040924037805a00da093c081024d00e6016803883f707ec59541238102048a589c0311625064e0178192831f00bc0c7442180561082056c027015909c6041827082e700a40b94195805e06520c8c02f0321109e0158426884700ac2114429805610a20b8c02902e105b6014816c82df00a40b7416b805205aa6c9c0811b2535562528d5486cf00ac1b34de78d0e1e6a6f2c20704e1378e13f8d849bc3045c16683aa9bbf03f42e18ddd80ae0db26edc4850ad5376624286c49baf1ba43db4dd5890a1afa6e9c4d3098a1e026e8c77b098e1e0a6e7c4850c2e1cc435f4dcd890a13526e5c3df0cc9238647888e09b931ac43224dc78d6a15c247cc29110df23e44374dc5850e0c5a46ec90311b9370e07583d29b83106c3254dbf8de21afc25286429b7b03c418b4dbb82120c5a5d0c7b717421ee26dcc6eb0dda01626dbc1e5062936d610681f09b67172c3e74db18b220cfc3d248bf826a0c52415c045117e20aa6d7c6cd0f4536b62bd8a548c0318043c14dab8ef612bc3c048ef91de23c44634d8b863e3632412cd8b0ea1095612a8045104a21a25f3cbe7062936a61a487b69b4f04d40b84da5827a04ec18a4da38f0e184430a8da183e20c526cfc57b0f41367610483149b371cbc3e84d9983da0c526cbc6cd14b936560b3881e9b27040407581229b231a1c3cb4d8f85b22f126c6c7531b171e8c6c4cb6d11d5361e20d864299bb0c7418a80ef15b92f6e37786c08e131bf45ed47078e0e015c384482f811e337202fc25500be20bc4334d85830a0afa6c1c05500a61c2a6c0c5050b461ee460f8d7f8ad608640778b0700b10e5e307842f0cc90e561cb806d0729329630d8ca49afb10cc26184d10ef935ee2db85b500b135e62d885b300b135de02a805706c535d608583989ae70ac415680f9015135c65108327146d2c96592802b0c8d35be25784fa9a2f0d6468b4d6d8d1a2e7a5d9c02f176535ae3968d6987161f2a6b3c2610e5a1e026b2c027005614d26b1c67f0c9535861c887cc9abf25e40394d5d802a005c68f4d5b8ada15bc1f6848a9ab3) (ReplayFast.packedGroup 6 0x1b743ad4fd18fee2cd27e7c21104dd3f3647f884b0a993f2e67c88439086242a7e4c24b07512b9e1668ae69f8f1fa42d685390c1a181c26284ab0f2a116427e4fc584320d8a7e1c44b07be108a7e0c5050b3214ca7dfc31f05213ef61f384c908653eee2d987b89967054c6594fab9c9a16cc7d54fb98126145a7dbcd190ea13ed603e807b0eb12de63818b789f67100c62d4fb19dc6054c4d14fa98d921eea28dc51b1f513ebe013802b126a16b429c451b8102021428d860c9f5b23ac3a84fab9c9a36041ad8d789f530204042860a9f4f139402288a49f4b0b2c51d4fa386423a727d0ce4714d12ed629d8bb49f3f14ec2cc85051e0d3e76339879a9e5f0a047974f9b81c6137626e88309f33093c3ad4f978dbe1e8a057c5e1115602ba7cac6431f270fcc2894d33915633c46994f9199d61e82115c2250456068a7c7c66d0c8934ae1688d2a9f1b0f847c5c4a508453e2656c81510c513e1e79685369e3f19bc78f4f859e2e33e27c1cf7f1c8d3e061f98c009eff2e9c441895e9efb0ebc7bdc81d11993de640e895e9eef02dc2b94ee1828e3b827bac11501ce17827b9cf2d0ad93dc628285a30a653dbe27189c69edb1914324868508413dae5e68cf89ed30b3c5734f67979a0a4a7b2c24f0dbe1d4a7b1c57b1ec333e47afcceb0bb93d762bd8cf89eb701f471e4f59859a3ba27abc28305813d56141828112913d4e3d6856a9ea3212c4604e7d864239f27a7cea510613d3626184fe9e97138c7644f499c3215c27a3c53f1e0d3cce799856a9e8b1b9c3214f438c923d064ae86c49e7f1434141878a9e7315f479c40e389c632b407185e29e7b0a0479dc61f0f153ce605c854e9e6f04240484f359e5a15c2799c1090ae13cc60c686689e5f061c15f4f2d81da021c0534f2b90ca220a794c6ef0f7931461958c509e4f07343604f25814203fa791c4a309f534b61938d2c9e4326140068011001e23926d6c58b1b593c7619685811e393c7e3078bd09e3b33e4482886f15cd22f626c84428b2f165c40888bc9e37003c45a4f19801e240a78bc9091e2b33c42f044dd8b1e1372789c67f00853c4626c85e29e1f1e1c3314f0d883a192a785c44513253c2630b86629e0f10742974f0585223a6c781c14915a53c0620b852e9dff162c77eccf91df7241477cc8ab18793bde67c890510de0cb45734ebd8b461ed43dc85051d7a35fa77ac09701693bce3dc87b70e0a2b8a778ceb71879176e439884116ae21c444c80990066100c6578bf70bb61112777c3f30c8d3bb630886449dd704ec0f74ee986423b52773c80b0a293b96140828311f53b8e03b807b0349203605b856c87f3201c4198abb10463adc40683f90a253b861f986489dbf0c7c3dc4edd8c2e1b0276dc4030c5d1466201851897f716a45fd4ed98ea61d441248e3c9daf054c3144ed5813237845d582929da7187c0f186c0852f026414b4ed1859a2712767c09b05253b36008800d005d3a86323864302663a82762c60f0dce3b12765c6110de61922764c03308893b1e3078ec58cd61912761c175058d3b060a9862e9d7b0d745ac8b07096615c475e85369aff1ee43da8d7f0ad9395672685a70b5239526c0cacb0f6d35662d187b90f6a08642828d4f1b023564377870300b203bc07c85710a6e3afe2658d549ab3168c3dc87b5043214146a78d811ab203e402c8b070ae23af60438e189ab3086428285a31a9e14cc29b853f0966108c02c83e11ab13aee10a816a9d731c743304eb78b1a162456c4eb5859e3ace04c8b4f18793ac63368c009d5f162426e4551946619b451a42f58d560bd42a84ead925a264451b87b70f7216dc5654eab934e20c20bbc177100d3aa626b85dc9d4f201c4484ea58af2137626e85dc9d47191c3218ea1842e05aa74fcc1909f53a7612983a89d370ca40bcc14f052104ae0d281a3025605e274cc25312bd3a4e3778e931af61ed2739ce9709c639ca74bca2b05b627f274aca9b09c6292a749c7050c221edc10a820b0c921b043628417099a3032748c66d0cfe39ec2718a929d1f2f84289487b90f622dc61382fa9d1b0fcc0a38c009d17184437787b50f6e190c2588e8981fa16ea743c5430f293a160c7801702662c92741c4d910613a060218a109cff19fc3224e7d84a60b2c1d44e7b8cda1a145244e798cda1e5c73bc2db140139d626884329ce728e416d8a0a9ce3292c49889951cad39be307866d0cc139b65298253191139ae283841707e139a630786429ccf0c846f04e6584921d62731c787058139864a889b51cae2a7272fc6730f2d393e0a88323049a073c7274e5d8d9218a241bc2db1421209e41b88269cb719e43ca4e5980fa01e42f14e579c9a16dc2da8e559596394e5ac87b6933b2674008800d001e223a002c409000a224a728c84b162a309c3534e4f8dae0812726c7b50f720d745654e4b85020642724c589080a144a723c32112dd39160ef86c29c8729fc2bd8a709c83131426784669c7f07b466e4e3d89c2136c4184e3b88ae116c3be4e39814a0d5c1574e3794121b4c5024e35950615ec53a4e33820a048a718c41f0c9138be11d823f028938b60c486689c5736e435f4e2980e2132c713c6c712c607ba712c6750cc1388e033806b0ba5388626285009c3f133c21c4e1d94f615ec5364e179c2e386e55086d3151d386608480d09c2f)) (q (ReplayFast.packedGroup 6 0x24b4492804f009a0dbc1c4838f07220eac1b48073022e414449e50a58fc60dfc3e550a387ea2b4a811c00b0012001c3d5907b15aa408a850c7db175d427e1a782b2a047408c47b86111281413e2e5904ea13b16043d2509b8fce2eba84cc5810a29425e3f98baea12b094c271875882f30ccc0bc50938cee198a848c7d306d9423e4418b6d185d423611b86c0a11709041cd508983d60e2c18e5087866e0ea2842c1f106353c0e0a78f029d9f0cd476750838cf61e6a6f6c3370132162c7734d4f927a002c00480071a9e37b2840c23b063941fe04c8ee6a0fb1e643ca868705cd41ee36e87aa8bb702642ed507982a62322013c04d0056009c02885351fba14142df50778fea1a2c3ce4b2f82a62cba83ac18f0cd13e5e2648668867b0cf47cb507389be20c2838c02b004e41be2d1906d8a0a14da835c541126241a6201880a9f5f002c004800712aa14f47d74d4f80160024003858b1a9e14144aa506785620ec4159506587b611ca831c3b90c0d418611a826ea0bf1f6460540e1875a03841d4505d8fae1f2282dc18304be090a82cc5c70f99415e3f887b8a04700ac0149022a0ab07ac3604d4f8016002400385750b16353c4aa474f80160024003874f1205414e0858109063141462e58afea09f1734039503d8fee2ea281dc85f111140de330901f8cca1ca40c745db82a6176c14a4ec1838e072c11882709d6b094c0ce4d659ff622d23a7c00b0012001c75a874f121e3b046b28935206e239404c901f128240ec4a687f3204e1e543cb85411262100c4058517066e22c44a4887505ca40f414a504b8c121e34302503b8012001c005903711ca3ad46b2893501321d3c4878ec10dba40ec6d3cda7052540ee003800b00121d3c487903711ca0cb481d4d658f1214f46b24ec19d8240dc4904ec1800e00240058eb5059a0b3c4a4891d0fee413a3a7ceb50f12013c026800b0012001c3f4874f1a9e1ee449a831f20961e5c3cc8541126224e413b827f11ca0d8c76082cf123a413e5bb88ca9d83002c00480071016100c760504b9d6a1fa43a787b920962492826c15304a631cc44283a8a0970a6c027804d04fe0b6c1b1474f9d6a1fa40058009000e1d3c47885412093396c465474f9d6a1fa43a790490f2a179c0058009000e24e44ac82b70f9941263a785751d6a16b449a87e9000e002c004901f1282100c4a2867b116a144c4568af30c4e352436481530f6e0a6c490474f9d6a16b449a8007001600242ba87e90f2e1e642a089310e9e3b0681789408e9f1e5c2018513115a22645bf8af3001600240038945127219ec3398277116a006447280331d920b3c0a98ec10e9e069275aceb512b1411e7478caca08b00ac0128051207f11947a68468999f045c6678c3ca07b054c45a503784ee2492816c4032057054c6a44eb5a06e3ad40038009001640b4487903f0fa61e240268051207a1f2c269902b0e7601cc2e885bb1aca14fc2198925208a1e5c32a82c4a08b1e1c15c87930cc940f60038009001640b4487903f0f8e40f4465810b0f0e411403884cf07260af433450458f0e002c039823d2087198c33490418cf210ca81fc7d31a2a1f34120902b0e7201cc1c88924a07b0dfc4925039822e0cdc2f28ceb0f5540d61bc87df0f9940b649e8eb50aea0134028879f0f12170c6b2853f206a40b481c503ba06e22ca816c00b0012001c4848cf1127240b465b892ca07324940058009000e09dc81688e5185e24b281bc27f124940d6498901f1282002c0048007205619cc00c86dd20673e44656502b8016002400388caa03f1e1c015800b0012001c01490329d6b24f43c487870056002c00480070052353c49a901f121e249481589491d6a2504819c647205f19b44654eb58012001c005827711ca162c816902f116a054c75a50318dba0062817c58b00160024003868d0d22006465d8930a05b0b6c3cb87df12b140ae13f89290012001c005827711ca24d477dc58b1df62e02814c6910f35409e0058009000e409633988caa0471b2436e86491281407e80f8958a043132c2b8501f8f12353c027804d0fa61ed43dc892504ee09fc1b18cf706fe010c59a87cb0eba0b6c027804d1c66150c16283d70d2208fc137501d820e0e4a80dc127024217c408187cca033055431450178de61bc402c501580aa014c38750138d1611a2808c3e9098610e2807c35f06c20162598c7b70f6a0d7c1b08b3097331edc3da864501fa2e62806c4b30f69402e6ac85a30f721ed41a8835309660162802c215200940263738778901702644058516a00f0f7c21c500581de0db2801c31704160c72800c1010c093ffe059831b047236d27fec1670c893fee0a98c729fb31e147ec86269ff31e2c044828500613fde6338f89974623aa451c4e51f12228a7d3c33b02220eba24dc7a30f420cec19c849b1f4d3f1e2d687b50f7208647e38059095e180c30683c51feb04140904fc781ea03e47e34ff387120c52203c495080d3fc64d0800f001a243275cc6171d713fbe19e86e30f453fb616b82be9fd70cb42c08ee69fd31ce43e84fe78c32186c47b4fe5830a0b740e34fe3866e0b3447c4fe187ee2b4a789c7f51e252e26299853501fa2e22713c7871c4d3f7e38e86629fbb009c01585389fb714f459a4fd987e614ba7ebc41f1a053c2e03e80771e153f56134877e9fa7) (ReplayFast.packedGroup 6 0x15d45a780190f0e00bc018888d09c632b44638d1911961994334866d0cf61c4c3ac8751117622d4365825311ee25243f58e569e131ed4758c9031cbb1f4c47d4e23894a1222704c21104e134e607c8cc38542029a61cc0071c112d3e5a787b50fce240a5fbc0ef01a12d3e47d85a3169e001c7118d2911952e2e46587130cd12d4e0fb821a969f16b463e4b2f841207ba568c35901ee1ee24a8c0f307a9253607b8122928b03c4069494181f602a249ec2df1a7124964928902926b0dbc498c2531a5524b630b8668924b001c0178b3b1271248615782b305c605b2447c007111d24763eb87b4922f0cdc3d54405880a0ff4568488f8fe23eaa0a5c15102962b4a3a7c2d906e6378a110c37f00a30b64162404f8d1642e2026c5411cb500ae04c8b2e80531a343ce401b8fee3f6a005cf6b1665002630b873320a9001e492804d00160024003801b12420b5c48140278e5e1f2a012c7d50f95006e4a2800b0012001c0158955003600944428029125a009c199890f1206002c0048007218e3ebc45a893d049a257a014c925009a002c0048007123900960268925001600240038b4f10de3ac44a0801b02aa254419982908037001c0058009005625544a2895116a6009c48780251a8e20f442a88971206001c005800912aa3ac44a090c71f5e22d449e801b0032330c478853f0cf2411200dc1171d6225040058009000e431c45a8153122e006c84d853f126200cc5fb8935117a06840d2809508020884418402596a600944428007001600240158955004e243c492874f0052013c163836f1bc224f47d78902809f001c004800b00562554013890f073e0a2c4a2804d124a013c0c2818d05da09b472e894d0dd21c7433987e70ef500a6003800b001200ac4aa8027121e231418f8903000e002c004895500520132012c8c5000e002c004802b12aa2d4c013890f009a223c18f832111660094014cfaf127a045c2f085751fba1e443dc4025800e0024005802b12aa009c4878905110a0e7c1458925128a0134758874f009e01441768185171624f408b80250e161edc6258800804b24944a2818512a21d3c0278025001200a433b81c5048a09841d681f118712e2e758804f00a22e2c3de87b90fda1c2a447c885000e002c004802b12aa2d4c013890f128a223c00c89031cbb002c0048007218e3ebc45a8e991279223e4628885000e002c004802b12aa2d4c013890f20e2223c4a28917003639748638faf213622d449e853f022e37844af893104463a942f08f110afa20c272ec885073e0a2c4928945009a25443a7802500520bb40c28677038a091462383a89acb1d843044027873e0a2c4a2804d004e35944828ac09acb01344a2828b073e009c0058009000e240c7588941001600240038d64804f1e7c7588941124a002c00480070d921b74369894d11ee1c7430b80271a9f19dc5e140278c2e1c74492804f00160bb43398eb90cc60634136877d1afa113c27c802696a7001c0058009124a2d3c026402b809a24940058009000e00ac5a7c949123b0b6c481402b81323ac44a08951123a054c5a780990056145a597c40316a62cba015c95101323ac44a0891d02a60e7c026828b032e0bb40058009000e100c478829510e22bcc61e8575005615043c88d4f121e39743da402b81323ac44a08951123a054c4a2839f009a0a2c0cb82ed0016001c004840311e219e414a887115e6423447588530056009423484d71e12253427c893d1bda426c4874f099d6225040a9894512a2002c004800704a632cc3ac819d11ee1c4c0ba8f08a17315043ca508d974e0a5248ec91d001600240038925009a0b74481506b9696145a827c2231575409e199815505312e2e0058009000e15d42d690d092b313e4809433f867e025414c404d809a24943a78b8b12b1383e0c8823f211924d6758894102a618aa494c36f1bc101360058009000e240c7588941009a24d44968951001600240038e0f11ca42e449e8929121e1fa43cc87970a8224c404c84030a2e22b45bf90d8925342e449e804d126a24b44a8892912b135968638d6492530024003800b1c1e239419b8eb112821f74827892920d61e7481380191b7e4322827c9250e9e0e243e582bf0f9a08fc82750b992b20024003800b1c1e2394492804d126a24b43a782c1124a0dbc1c48f59125101360268958a0470dbc160404d8016001c00490d51c1e2394496895121ae24f408b9023121e1f4c3cc87970a7e24c486d8885118a17842f1857509c61ed43dc894d009a42e286dceb11282002c004800710aa43664a290c70ce622d46618018a04724f44928eb11282002c0048007066e353c480902319f231dc4a688b311ee1f6c38f8cf2a1af14f43ee8798a1ab002c00380091205434e3ea87cca1a330bc48750c9a1922472865c58b0a2525464a88009000e002c1648e0f11ca432c16788b4a19f1fac3cb50cd8e421afa707c74f1c1d432e00580070012432646590c7924a00940148fe58cf63f92862c56b2187134c35f50c18e6a173c3e850bf846609c23b2c7d10eca1f3285ec58b187942ee1c487d0a1731d743e550b7847e0b1a758c00b000e00244a88eb1119542d640e88b0a16708f40c84eb1805600a475850b1847e0642857c253066e3632856c3a921571e8c854cb6d1105429e0c682c680e710cc334404d863e)))) (q (q (q (ReplayFast.packedGroup 6 0x19403180611e42193c3368797059232fc32383f3101532fe33686412256193c7518cbf11522c0214dc2a50536191c592912d87c61e2a895cc05131144a6167880a9a8b235c5ab8d450a2d449e3da80b18b3a02c2327c64f13690e961d28c8888730fac21c51218fae1ee268dc2c7036e0b02665c5490a69323e067831a98bf1b4c3144c418a9214ba614c33705252d06031806100ca162c2c089a10b8e2672587c6dd18be189a44dc58b0e8f1b34647464f8c9e31044d2464f9352193c4d886230c2e19cc5a0464f9352226c4c287490c46193c0ff87870092012c30b861b135a1c2c3a38921063e26f46148af3120e31dc63089b89137193c587889b18512c3e311864f03fe01d448a804b11ae23645ab8875161e346c4cc9121132a15044d08c3d013216342c5851701d226e430b861d19961a443c6840513021ee4167831f0531448602581ff0c9e188c5878d1b1332100c46b911b96ae313a68dc7850a7e33fc29b4b0f8c46193c3a3889b8c2e26a2356c53f0159193e0ff8785010a020c03f806300c20124032804b0c9e2664297853307ca024c35689b11882269421189a90c2e186c587867912e226b4051846705923c840b8865d223607144c08cb302a6226a356cc450d59193e356864f188a26c2327cc41134a1ab4890864f132a100c3138af3120e26a430b89ad1a3626844de87d3137244962c58ad49a37346c356464f809614446209123010a01fc23484610c9e26a2891c3e5084d448662089a50d5a1b7464c89b89f5f033c2b84c8d89c6100c3a88f890c4d1ab64de86ad13622ebc4d44c5f95e6313648387a08d5b1ab4620c60f13511ab63cc8c8d134a317c35689b90f320b246208c4c99ff0f942114c418dba36fc0a9898d0c522bcc4838c4115822642620c0830102310262fc6ad0f3201240238c5f19fe0db2356c7490f321e540ff806300c2012402587b90f6a18c438586ad0f963ebc16b8d169f5f07fc3dc87b500921d2402587950c621c2c35687cb1f5e262288fc3e51d6133663928cd8a23b100c2c08d48a237012430d860f0c2e018c0f88d4b063e012c88d89b90f721ef438587e71369446e3c3831f066e0cb44c8898d062a0dcc4c451199b4a063a88bc30b0f7944562838f00a227119c8038468a22309e413b89fb221f0c9c4fc510d84d61dea885c35d159544260a98c231c8d441e346910585ba1e5a881c34f04f20c52880c6cb0d493e2e55b8f8aa1ff20741d450b3858642cc16050fd802a02a287dcf2b05f543e60f686c4a1e30ac415680f921e143de13c82ad21eb0d2c1a68058a1e709ec30a82b1055a191432380f9096643c610c8058a1df204c47350ed850a0a1c49c50eb87161cdc3e850e983d60c5412086c0a1cf19ec5a450e585c600da871c03708c5438661e89dca1bf185432450dd8a1a142c49c50db896a03f402c50d9a1a216cc6b98bcb21ab0d443db50d18f721ed41a98bcaa1932b2c1b087b8a18f13e429d86029907060c33146e18dc2320a84dc42d0cc942361c187cca0e31f6482ac73b07021f2a824c7df16ed41164c4800f001a004449c502784fa185c13d8b8504ee09e471384a907c20f9c3308669031e235433b8710a043008c010862e91c7198c4718660a02f19d438e8eb90cc6238e216818b00611b9602288e30dc9404605180a501a5403e2829021183d402e08a858d0bc13fe63c482c29fbb11a480884649fb7022c0554fc781f2029a7d7c049008e0dfc1c483629f570ac40458c1c9ed71e4c0e04f098fae2342598c2511061001e0038b309de7001c8054ef1800e403a5bcc00716f13b3600390169b03001c6c04e57800e395a5ccc00717312e260038b889d7b001c7fc4e93800e3f1a6bfc0071afd39760038ef29cab001c72a4bf9800e2fe2729c0071d9939360038ebc9c7f001c7264e2b800e3a4a6dcc0071c7d01a600380689b2b001c7154979800e25e2033c00700cd35ee0038d9480d7001c035402f800e00ba018c00700612e160038b849743001c5d04d79800e35ea384c0070e1135ce0038d7899bb001c66e4d39800e36e260ec0071ae530260038c1c97ff001c6044bcb800e2f2a5b7c00716dd2ff60038bfc92b7001c4ad4b59800e2d62593c00717fd2b8e0038ae2961b001c5864ae9800e2c9a570c00715d10166003805895bb001c56e4acb800e2b2a410c00715c1007604c8117204e02d4778882100392346042808111a1330e4488408971703f40788318969f001c3c3802f006239746618e5317162d3c3c489030a7e1e3475887b91a7214da758c4b30845330e0038e5317162d3c3c4888d0a5e12cc2118f0917962b2c6618eb09e131e245c5853301f23ac675887b89ca7001c5c58b4f0f121e1c01780311ca63c242974e53800e2e2c3c48903169e1be44468b790e0a1e1c017803100d200b472985371e1318ec72ec6651195394e3c3852b014a03e43dc87eb0f221e3413881c91d45330e10c87890e16360c20c8cc30a6d2e2e4818b4f0f5a2e2c478853f20912e2e0038b4f111a1eb43d98c1d003216b448685750d92001c2718787005e00c42ee88c71a322e2c3a84b4f9206001c78485ad111a16d47298949121a01ac5a784ff0aea0064018802d1ed623c429f84670d2222d4129811705a21784466881d075e0c7c72e87b69ca7001c3f58e529ed7001c78485ad121a) (ReplayFast.packedGroup 6 0x26444d483f30876193c0318061009201940258d05135a26d40ff8d0f1372011c4cc84210b16005c1f183e10f161b140f7831304f215c4790899d066e31a484e4047993226d468780e9134a34144d68081134245644d884e31352193c024804700ca012c20b8adf0a0a1424244888d21f20da44c64adf81d226944d4841715bd263600b80811342193c031806100ca012c3c485050a4214944ce848919621ef415990f913723c847b1898c9a0b32644d88d05137226d4687c1ff18c132664da91610092012c3868c991a1d2b7e3278adf0f15343e0ff80490096458438680e9134a26a431d89b122b2193c02387950f2e1ee48ba84170a3a1e2c687913106c545d64d4806522c2355407489a50c7602044d0915907e610ec327806300c20124023804b1332108414d83e306c61e2c1848571133a45ce2bb90469a0b1b3405840858fd61ed2041c0e9134a02140418d0499a300cc16881a49353334421d80e9134a02043278049009626a4321916922c21c344da89bd0fa63a1c024804b0c9e03a44d2864322d2458438681ff0fa61ee432391730a6e1e2c04482a31f8d45ce32780650a12141c219888d22e304cc3324cd181d2269466889b4a2df23b4637516181d2269436486ef22c145b613f8389057d45ae00980a6a2d303a44d286c90df245828b1c277183a004c8595161937202c64da80b1190e4582699c9051a66242240cc67f044d02c640c890919e202044d080b11332162c4c88081196e268240cc081134202c440c8998a2c326d48b0806500c6018479080b1133202044d0858b1156241448b8c5d98ba26428b0c06500c6018479080b11332020485e89a09df322a43c545938b260fd47824c53865a369a61fc58b1df102c605889a880ff03a44d28687010601fc62940b1816203a44d2808122c230fc00a84170a0e23548b18ccb008e029a61fd161016230fc07489a50ce2193c03284330cc92ad62198ab4a2630a1c8984c5382ce314a8b3c32d0f45459616f82aca2c703a44d2806503fe458c29b8417111a10cc01a516381d2269402391630a562354053516381d2269433880471692029a8b0c0e9134a244c4da40b1816226d28afc3371e41456e09e818e816326a48ad89b1016226f25afc17516bd456e4c089a901d2269433680811342244c4ca80330c9e018c03284e30886225c47687510e2639bc3318433002e105c283818f1a5e3a8a8a7c66d0f3544ae4768ebd912e110a6a5c3e71c4d349e09a816c99fb0d3c3de4cd783da1b02609cb4b0a2503a607489a884af0eac1d7822304ad26161bc87ca908f004c42348af8fb22f62074c0e91369211e0998c1c81d344ac693899519ae26f4457872f01d2024c60989850c462624423818b04ee0b5c4ba48af9a4e265460989852256262433c89bd0c9e198421688af0cc6188c024804719fa062c47182d702da25d43cb82ad01163af43e98368982726d48af89bd1a961cbc4da8c1319ae30944cc4d4b99ae266404c8d27132a26d4074c623010a01fc025867901d2453c2344cd799ae26d269bc31f177d335e69389950c46352c4de864f010a01fc0318049009619e4058853f0f2a11a423387d3081e1c4469b872f0d82198c7758cd71d7a14ca69bc9bd1a4e265433c853f0f2a1f4c4dc808500fe11a420783f3016226c46a580811342193c031806100ca3554587857b133a14142b88d370f15349e69389b1136a45644c8915b22bf44ac4c0515d8806162c587515b8102452c4d0515998ba26d28abc3390f45349e4de89b501631f6c0584c17a1de1c6a609c9bd0d92349c60b89b8980b0dfc6094847936a193c4de8be9136202044d08cfd180a19e44c889810cc6199412987130e5e10b44d688470d961d4c47a881d188e34aa5f4c72517d1455629c85330a0e108a8a9c0890f1545465d480a6a29f119c1ef8426a29b1e44160514b80660b4408b825309c6178c46288c710aa225c68c81a51d9218946444deb8bc215dc6f5899c8403080410183ae9bdb0b346f6514984ee3fb28a3c16d02662cea693c6dd136219cc69351458da631dc314831f028e0ab2725c13302d937ae3c5850d0a16223268ec6e90f69020668e808099af019402585050a12141c2448b211119165620b8dea8a371d1436040818102266428d853d13690cee19d85950f49164e2c983ff0a252cc61258b3096830b0472582c491a315343d0846b0d921afa058c08501061c9466b4081816226e4042808100c601840328d1d0a3626f44da89a9131207fc2a08cfd0c1223444ca8991168226748a288a71156212c482854f213a2e0405b831f177e26328a2c513187a100c4c289a505ae450e3368796a2830e245c1513f873604ec18e513d96760e6a89dc50b0f1544e616c8d8495eb143457a486d80660b4443651378f422ef61f98bbca26b2f0484c5133828e068269bc08d1a6e44c6142888ca25f0c9c3d1512781520aca784c339075102c605887e913693516243856a816302c44da4ce583de1b1a559c6711565336667283a8997f094c1d740b1a24e02c428d853d0a8226f478487b913520c7c4ca864f197e33644d2866d05361e5a66cccd913321b24327806300c20124025862308061c2c313802711ae351468b8b57180a09dc28b878b012622a44ba4cbf93322654364806300c201947908099197e32544d24cbf9332)) (q (ReplayFast.packedGroup 6 0x41c1a891f183c20c528f7c7cb0f9a08ec269800ca2171c84391800c808f011c88550db808e436a872c04721c943c602390f0a1ef011c87b50c9808e432286cc04721b1434602390d0a1e7011c879505f808e417a447c047111d001e02380069de7011c7794ef1808e3bc25bcc04716f13b360238ecc9b03011c6c04e57808e395a5ccc04717312e260238b889d27011c7494d7f808e35fa72ec0471cb935660238d589cab011c72a4bf9808e2fe2726c0471c9938fe0238e3e9c57011c7154db9808e36e2007c047001d0036023800c8023011c0084d79808e35e2384c0470e1135ce0238d7299bb011c66e4d39808e34e26a8c0471aa130260238c0897ff011c5ff4bcb808e2f2a5b7c04716dd2ff60238bfc92b7011c4ad4c0b808e302a5acc04716b12c9e0238b2695c7011c5714b1d808e2c72586c04716192ba60238ae8806f011c01b4039808e00e2589c04716250166023805895bb011c56e4acb808e2b2a410c0471041251618d8315020e25128f6c6750e4e47ae2178666a3d3011c030800d0022003c0188666a3cf1c945f48661085e01928f2c6e90d85478e02385a50b4201628f0c21502e1477e30d86191205477630986151205476e0238ef10f6e476610b82b29e33011c0088f189abf011c2e785d11abd475e3e58dcb058d47560238d790e19474e3c291d1896612d429b51cf808e059c7fe8647096643c28e6c6070c1612b427e50f5808e43d28e5c0fd06d1472610c82170569471e2c58c32a1c7011c33c90e2a38b0dbc3e851c3808e2b2c3604d658ebe359278dc04700223c6a8e0cd890ea136ee0858dbaa37f1e1c3328e03237b08fc0c751bb8a6614dc29d84228b57011c2d585af00b146e62d08570a36f1b1435f823b03dd46d68d9839113f146ce023800f001a004445951af8d7e46bc36151b1970628026cac0470e3e365436187cb235f187c8d6c23903dd46ae02385a70b523bc46c051a9808e43243da51a7808e1fac72a51a5808e107478386430c8e37cc25a821700b100a617287f500513cde3c387851e6d468e26483e70911468600b848303e1467e023847f00b2167c060856ca33b19ec331519b82b638ba8ccc73b0fa1465e3358662a32b19bc3315193818e0c6a8c8c10b020e15b28c7c327213946361c8838f1e41462e39587c8a31303ec048518789823c8a8c2c4330cc1460e27e8602a303032c57280669e2b045c78a517f840e09b28bec8ab0a2545ee0bf81c6a2f3133c2ea5177831a198a8bac58b1866241c4708b1f1a3224146a386d3161e18a43a8875307fa04b426d821f11f945a610a8314a2c30e3c4ee515985b60afa898c0ad0121447e2438432a0ef011c34584f90a8241dc30182e5006e404c23383df1655446e253848aa1f328740a989c29bf337e44e0506b85962702826c5730ad603c4068502380a6170a80cca230dba2872689c4031a25405e52d8ff393da29e46f68a349b5b36b452b858114cd11462268451096d3f9e0f383149faf3e8c2b9856b01e212b42e14fa38982128c27f4f9586ce15cc2b580f10962170a775c181057d3b6607c836c9d9f2d5c61e4eab85ba0c7409d81909cd7391c5d58fa29ca70e3c7164e3d8e6a1f22716c7370f9538a612087409bef011c0078011001a243a6f5c1531d65372e11f80609a1f37b44fd4061808e0182683c02f058d1cfe6d687a08bb70b3c2ed46d78dae406239ec04701da01622dec73d00e21cfa2dcc5b900aa16f2451c07d11453416165904c99631b746c6414b8042052a202c021080916561f2859499331e1c6fb4c8592863aaa0bcc2cb02f1317637d8fd697df134c7144aef8a0e2bba5d9c617202d2cbe30d8e2c937b187c87c49b98e5e24b2203c3db080d26d613f8ff29363184c73549ad846e3baa4d2c637223d268609a8b2e9333185c7f3499588ca130c2344989808e003c00680111195260665d89fc92270b2c6df41ff808e003c0068011129103a65f7808081630e441634081808e0034008800f170901fe4eb8075830a2a52032c047176501860078e52808f03a44d28047132a018434289b480c705ac324406198ba0194031806100fe3c8416689bd136a02c44dc87d30102268462e80e9134a02c44dc89b51a0e26c4032806300c201fc7908047132a244c4cc8989013207fc03a87970f720b7418f89810532193e1298f7e80eb051c03a806500c6018403f8f2101d2269402389950c9e191c20e899907e6245688d887280eb262407489a5008e265432781470c8e10744cc864522c226b48b489b107e61b244da806500c6018403f8f2118ba3b3c04089a1028e01d448a8c85130202640bc906b11d63b6463787171c79264641688b0816302c4364899113323174032806300c201fc79080811bda268262ecc5d1369321e1a487b89323011c4ca80e9134a193c5e8407f80fe264464389b4988b0b4c1bf82be971f0c7c04982ae80ff26d403f898881070c7c4af407f84ee03a44d28047132a02044d089130d0a01fc16b89991302045c56f8083118a2334455881d171e26e468389b104a6408c6954b8f81d2269404089a10c9e02c42c586c91f292b7e00981611839020e04089a10c9e018c03080651bd5011e0239169136a311404149a990aa2e3c0d0498d831e1992446cdcb0841012e6788cac80930a143c54047937a326404089a122b2) (ReplayFast.packedGroup 6 0x281224dc28509361854981849b1dea4c1c26784d315321854989530da61a2a8a983c49b1dea4c1c3378a98a62f2a0c8658a64a61b2a74530889b14fd4c1e31f86151dea0a1400b8421260212944de856f0b7a0c4432a814489373bd424d900f06224c3426484cd260d4c3624d900f0622141477a856b099e134c983c285152a186c983861b26220512445c61b0f15126e77a8017084e0d9c212805500ae112c4458785093615942e284d3261a4c563de87b506922002986caad14ca0a1400993130d2a28441b99315063604d4893930ca62b0db4181828500e201bc1a18159073605f40a253138cd24c460c58a10a60b162c501449b87e63bd41b38017084a109c22d843b137a12ac25c930525ee1c4c24d86030c0a0f043fd449b955a37ec5538e1714ca126c985c3731421126e46b8af317462d5c48388eb0a262e343a88fb50b16126c518488b8ad615c42e28305249a1ef4556828511162994142930b261a2842987c58b14ed4c361b98ff2a617004c8935307826619a2926c61b00913bd61428071002e0e242e792fd1dea1854342863f0cda1a1c3c581930a0a05142108311094a15ba77ac5cf260a4bf41bc828500263bd4807850506220c14063856b0f1611dc266813919fe1f24348924c9deb005c2e7930525fa0de41c4836f07e6109c1b38425095626f497b845b0cf21a4477a8a0f1bf61c4c5499307145a296452b89c90c4e24c4984c81d11b14c1e4d3894314f22a448ba8a84a60b4c1423b9204a60b15bc18287bca60714143c553018c7e1854142801708421294255856f09aa0c4421a92ff8cae051297ec38914194bee56087a1145a4be62c58a30a5ef15ac2828427084a12ac22584d4a5eb0d4c02c4ef584823bd4302860302061f0c00785bd090a26f2979c4ab08414bc613c8f2ca32743d48c952ef847a0e6a976ca970b0229aa975c05500ae0daa974c287063935162858d449f77059c16f82b492b71fc47dd895aa507003c94152e7895612c430652e584d619dc0e452e382460f52970c35f0e021eda84fc279213d4b7e282900f1aaa15c296ec5a30a0a39743da86ef16f203bc07c900f0ae2355429b52db8efe1de411782070d0609b28bdc15922f54b662bd8a00a5af1e2c13d827d00614b563c382b0a5a716043a352d18c1e19c4967c15b16494b361f988d4a597058c15a52c98cd2199c307869ca58f183c3388662a58b02e456952c3847a063a960c36708c54afe30d861912714af63ea9222a413183c90452bb85060a045a752b9872217343e852b78d9a42ba95ac60f0cde46927fbccb30d963fda959c10904fe0c746dd820b03e14ac60e6827f06392d365528b4d15014abe196916710860bf2956c28100cd4aae411884501754aa605b8bbea54f2cfc3dc835d16f14a962bb8c3ca54708dc16340258e5a0092950c12307ad4a7e01c81c0a53b0604163529b871e0e4400852998a6a37cc053529783020b1294ac67d085a2b12949c67d23d54a462e5905ca3d71ce48f550938e4a424a7f5c09914263fac51e50a387fe428a947c33707554a1677a9284a51b372c3324ab38c1e2aca945ccf10bc54a263658c24a50f08cc3bf52858216134c1209283801a004447d4ef589a6042c120800e8223044477a4b4386fa01945a152818f021de4109826ca4ff121c8db527d84ee0b546c2527b864e1b3493cc2531b1949de13b82d5249d36ce0c680610e7236ca192c3251eb520362ba880ca4eb0c9c696888316da2142138c1c9038e083c13852738e6a1f42775c27705aa3baa938c059083e14ba937cdad0f4949b660e80a924d7014c0b652699d6214da933c20f04dd49962618432a4c705841585261831a0e3c15f525f90061f2292ec16921e2192292dca9913b627dc46a8a8ea33f17248cf5259827a04dc0e2525784fa09ec47d5255896a1fac92a83d501ee01641068319062a364c08082870b3a034a92ac4b5042601640788b8b062e08bc142826f0dd207c2929c2e507a20f4c13280f700b149461c187caa49f0614161524d80e201bc02c80d3090a49341398707043549363bb876d04350d5e1ab835500b14926924856ca497141460f92498ad6031c23f8058a48f1e14363896313594916285850d1195490e1d48bab0521490616e80369b6f0d446db51218b5a448291fc6910a7e0b743cd523d85aa09dc8784ff58c1a3fd4301523b9ff205f401752239812488c91a52398a7e1a2c66d5237863e0c845df8a1ea46b1edc3da85b51de13a3e2bb84031d1e17725a3ccb3168e25ea919c20b03e548c61c79198a45f19e4867522d82b6191a915c7eb1cad48a6378866d1cde198c8d1813b0d8d489e0ac82aca44b1ee43da92238dfe3bc273ac6631cea1992910c53d0fee1e6290fc03708c107a60f4800ea43b16b448e521b841a1eda90cc5d30fa1485e33e8432a42b04ec0f980711c5e484e33486630cde10ca908c73b0f9548360c5817d0d3538c6906835f06c238c2906c789056648342918b790f79483e18d810701a548363c480a50565482e1a3834500b1482633780e8a40f1e14324841f0a4248163de920386a60d4402c52018f721ed48ffc35316f12f6e3c28bdaa3fb11b44184e318f0a01645bc8e30a3f70d446bc51f98faa434286cc7ed21b147de63b86d3102947d63c287390fa2133c3344fe98b963fa28f9c0d300b2))) (q (q (ReplayFast.packedGroup 6 0x4d842718ba5974a3b229d7d3af15314eee14190b2a75f14145558679275d4ee6282856aa74b14149d253b78b8a4a0a9dac2d312e94ec69a293b115314ece3fa8b34a76319cc55553af9f1a15aa9d6d3392757152429953a1a68a02149b5850507324e849b68aab0a7a4e929d4c0a300d14e9e225935aa74b14cc99c92dea74717b42f7877ea74302142828071271f35542b5535b87be10ca3fed3830efe1e343fe5345810a141424d92df020e4ce49a285cf0f8e1f142e3806527064e3c008800d26b603429c7c10726720dbc1f98233071e0e043bf938f07be0f943348a0f2737281451a8dfb0c4e2bcc483912f143d4e3e05b8069011a4e6c299882f08b61e4c33d8975273a282c9c78a27151a2a7c51e89d9273f1b2c884538f9bf64e3c50e89c31426341619b8d04a73b27c44f589e3137e27a48a589e0a73714cc9ccc45b0a914e3e6fd92aea707116425584faa68b021496f8107267214142b584a507c24d129a8c16f043502169a8808509364e0c9c78a10a72f19ec83a5395801a00629c7d38f04fe4e5428583e50f154e5621286790c424e4e9228b3ca72319cc54c538fa7062aaa9c6c00d1e314e0e1b3933f26c70e249acd38920894d469a880848ff719a454c408586ce4cfc24d87fb26b24d8c1cc808515554dce13b8bf0a6c70d9c99f9389181e4d8c2b7535986ce4cfc9c1839d07324dcc9ac938ba6262aaa9b9d35306ce15c42b787890a1614342128c39005e116c9b982c2a7070d9c9c483f3181e4e0a9c4c5cf270f15ac9c2c50b0a1a01aa9c1cef50ade00440068df70b8e25547f888f71176162c9c0cc2b1c29303e008800d181e109a9bbca8f14ca294c5568aa722ba2a0a3fdc36709364dd42b887fb00da4d649bb8679105e4df65fb87bca6ef0d9c24d93750ff615ac55593638f8a1ed23fdc36709364dd42b8856b26ee4df49b187faa6e70eec9b95339810e4ce23fdc36726ea15c49be806d26b201c498983670ae24d6422d856b26a61fec2ea860d26ff03ac090537d80da4d641c78a0d26f719e45035379920e44ba986d30d15514dde0369359046609049a9877f0d161f1455553758a16143403453738772183262dca8d153e316c55253719bf61e8a9b7c06d26db01c42ea53619c2e2ab29aeca2713ea28f472389d8a6b310942148015181d4d4e22c84ab08514d2e02a805706d14d0e22583df08494ca630a863f26b13cae519833713d5126e795849b26864dac9a94f2b89364d0c9b5800f046608e41208065002e0dbc9ae86150c7e1074360814526c2355413d828125be4ca405b80ef01d61ef42198b2f26961e343c9853d07b2283c4ee8a1f266a3cac41c534b80ca003c11c861526954dae0858107183d4da602980a6a6cf094c51953618a0a004c9b053658d9a459a9b1c37b14214d86299933925bd4d7e2198b2ea69337ec9a48a8ca6bb4d7430f934ca6bb01b49a18505002e004c96f80d126724d6e02a9345a66e108a9a1c49b002e4d0c9a286150c7e4d549ac800f019a042c2b78d5508fe07b421086c10cde1a043a25359850a08f49abc1e702894d561c5838d001d4d169a1849b002e0d9c212844b268a042c9a9c00f26a30e2c1c28a10a6932a7c3658aa4a68b15bc066800f04820e2c9a45343802e004c9a187850c66109c1b380551e9215aa9a1c49b26864d149a7c66f0d0a2a529a6c24104721b029a5c145050228329a2c49b26861164225801707e6109c1b3933f00aa4ca402b800f04821afc9a29349965e2a629a2c01301a215bc007823304820dbc97b83810f8a171c3bf8b2f0f6a4d140b9869114194d160ac9349151a2a9454f86cb26894d266fd8a93268a2a129a3c81d12614d1631388d9103a27ec501893113814d0e00b84250842185431f8055094a4ca6994933f8216041c2b753298026003c03280d1047215c43c48144a5ef0e441c7800e8937126c97b932908b601bc2828013201e14cc99cc0ed01a14ca624d932925ee4cfc99c534180a607ca99fc50500de01c41ce933b8c2a4cea99ec4cd0efd4cee140878aa67301bc24d92f7002e004c211805501a2403a994d2f70a0a126c03780130b9e15ac80784770992133406880ed26524cde22d8532a653141400b84230c2a14cc9938a950f1a1f22993c669027a1e2a97bc01725ee185431f932908ee4c9a99aca79143e28d473389eca667288c51c89f11eb229f2995ca5f189e27c292fc37f24bd4ca624d92f700de01c4994932b07394cc65ac87bca65f0d5c996c2d305594cae54c82810c7e185403880171b9e19bc0c58421028a015c0f95329a5ee18fc30a849b00de005c0098ef501a20154993cf6d264b1084987c66f15294c069878a58a5ef126c038806f06ce004c00b842700aa034477a839d084a112c2b7857109a61e146538a989deb173c2b7449b850a4bdc2828b010936005c980868b0ce6108c2528ef515314c8e3c782c2a64318ac70a89ef02a6274a980c49b25ee2aac80780c70a0a005c77a84770846116c347838900b20de429982eb1e5a057487b52f78936005c97b868b0cfe109297bc49b25ee2aac34085cf0e564c0297bc01709360d9c5558ef58b9e1cac97b449b850a126c282888b1dea2a6298fc2e3244d4c6617182ac8937126c77a9319263b19b454c531b8326051298cc49b1dea005c21293138cf22a62983cd470c4e) (ReplayFast.packedGroup 6 0x4fe62d185990a0a4fe45068691283e09043e183930f32041c17385731c1a1adc6f88066a83f478c2d185050aea0dbc76987c90f1e507c0838067012225dc3c386c1039a283c4ee89f9065a508667c884305f5507e1c9934d26b201a43c38561012150767068066a8370cb419389e0a82b024403353f987220e3c9fc93ff8cf24ffc39a8988a7ff37344c453f9871e0e4492f93f90e6a1adc9ff5411810a3e2c9c1871f1622500a9fbca1d170228ca9c1c4b127ee10a27c5c08509623f0c7c585050b324e0ca08810b282a175403884d3073a4c4c67f878b057a1feaa0cc357055d4a1e1209286a8234e0ca0a9313282150569c18aaaa82302142588f8b27ef14147c68423002a4ff29c1c0851f16168c2cc84b10aea0fcc9fb810b0f8a1f1c2e7938328225054008800d1bee003c21188bb0d16505e5878018a82b08cc1c7877f07e6283c983d3490f424c1c48254138f16504c6f882e6a82701a413d82e6a823357ca06c38f14194fde7c58505010a4fdc00a940787c24ff29fbcf8b0a0a4fec04291e30b4616942cc84b108464fdca0094070d161a4433c940d0fbe1f242668573281f20bc068540d872609cca05878b0c4204fc0a1813904362cec1b2540b85020a0c0355407a80e50261bf8a0c98b74d2462d540787264fe4a01925f0e721334a02ccd327f9500e33a8a94a8034fec6aa93ff801a4ff624d8572a7f701bc0838d550ae54fe63c582810506240a9fbc0851f16168c2d285990a0a01c40368241070235542b980d10f9220bc33c867510054fd65458aa9161e2a8a9e3c7eb16693e2e04284b10852448c595934306ce3e2c9c5534f86ce2cac00a849b250b142c2b94f8b802a126c28585730216376e3e385cf00ca4a6c3348a0698b72e8c5b687a118b5126e078810701a1021624d80851bb63e2c319934d250a105c9b593c7269e4fa447d53c78a0a4d3c3e386c1061a1e2a9a7c505183e0c3c42b52859f164d3c9fa8ddb010a4f1c9ee9284a7eb4f1c0428ddb0936351457a88faa78f3e2c3198ddb010a4fd43e393c70d82158c1868856a7eb376c1c480850936351457a8938a7df43d41594f8ba7ee3e2c9b58ddb27ea4fbc9f4808509364fe47c69285a50a4f1a9fbcf8b26d6376c9fa93ef07124f629facf8b1bb6021424d8d4515ea23ec24d80851bb62bd46a2806900d64dac9f9c38920893e2e6ed808506ce3e2c9e387c725094f4e34586790e894f1e35f86c30f0a0c442b84f8b8ad615bc3c283110d89376e7c593d3082e126c9b580850c664d346ed8bef001a23ec9e9936b010a3e2c319934d0936105c6ed8bef27e5376e282934d1bb623ec6ed802f006215ac24293c6a7a702147c58633269a126c9e9810b17de004499b868502164e329e9c0851f1618cc9a6849b1a8a4cdc34293931206376e2868ddb00194e4e08380670a1a15b299bd3dd272610827c5d3ef093602149e9936b0a0a4fc49fa8015001a403c2699339266e3e2a9fac49b010a4f4c9b593f50a0a4fdc9fcc40f11f54fde7c6857101a201540298cff236d4fd624d808527a64dac9f78505159200449f9c00d00ca00c49e3c9b913113e2e7c593c708454fc6282856b0ada3e3499c9336a7df02149a6861715324fb61c78a06a7a70d9c99f9359274a4e142b58bef09a6448c9e3c057235d4e961b38c0f002215c421387852727015c8db5359848239148d74085810a4e9431993590a0a4b7c9b1c30f0f154d6624d80850c7e4e949e993c70c664d64336868527ba4d8c9c98a10a6b3126c9ac93a4a7d72bd49d0856aa7a701c411c823326ea35547d7857100d20c14063841527a54d669ac8aaaa7d300342658faf8a1a3eba9acc38b1abe0e241c593c715ea4e849ac5365944a2a745548aa326ca27ca9f3c35719bf09f466f53e58cd62a529f1c7a50b1629746d78a5ea7bf28a455689f7279e459a9d2d3a5010a4c749ef53e18e8602029efd3a51555418e1dd9062a7bb12941f08420a75f289454e8aa313e61b3495753a5a75e021424d838106fe18cc86e93a4a7b70d5c15953a5a78e4e949ecc5cf20894f5e17e8a24a7ab028c050836527a7086c02c53afa75e021498e93af15554f4651086cd14454f3e55086cd154d4ebe9e380850c66126c1b793af082e141496f80b7274a1f142e785c725ba1e2c04680691292243c459890d07260c9c69782fd231a4f2e43288831bc14ebe9e380850c7e18cc24d83f3275e1f142e787c70b8e1ed46aa8065274e19a49e5867f279a1e2c2b8808d1c3201547b6929b140d4f36285850d121e23dc4aa890d113600629e5d3af010a18cc3e393c70b9e01949d393c98cd22a529e3c06f1aaa4cfa9dbc32105f94ebe24d93af276e142c286937500ce0e4a9dbc56d0ad6041c6aa93b180e20e4a9d7c0850c7e18cc24d8391274a1e24285850d005e4e84161856f2672034402a80ef08423db4159868905d94e963c5856d0ad602349d0534586e60de45084085810a14149a2849b25be033c9d0856b061e4dac9d28a1107164d629d2c38507124edc282878b07ca30e29d0cd5507c201aa9a2c08526d614149a287bd25be1ed499c83b51ee2116c7c6856b0f8a17bc9b68398a68b02149a293a1276228449b5837b275e4edc1f993a508b62aac9e2d3bd278719ec54c53c184ee0ac29d2d36b27494efe87c89dea77b2a0c5298aa713b6)) (q (ReplayFast.packedGroup 6 0x9ec445544fa8c64b7ca458532a7eb13346aa53a38d321a7422d83f32746512c2ba93f4a897518c96f85330ba24ce29d1c3f316564ca61b3856b0b8e4c3217cc86505f11a6634c9471193e2aaa34cd47728961a62885c94d07a91a6634c8f3328063e323fec2c712711a663fe949126521a64a27868f04d6015402b84a5084a51e42b894991c3214cc009910b27464db6361936d03dd528619682fea93f187c0f486c08ffb512c3fe549d8c3e078c36247fda9224ca434c944f0d1e015402b84a5084a51e42b894991e663864009910b0d8607bc299807104c24e8c3fe54978182032ca4b8058a9370b1c8224699a652500c34c54998ad6522c2b846999f1a1a6438e8cb4a92f3b4c0335495a6720acaa48c0852652524454a5493824a03fa951c367274a4a8c36154918cea185c0138f8d1c0d523e3c482c6a91b4b7c7b8948b82124ce2a44ca0d290e1a6416a9401035a0b12a43c78b0ca20b1aa42c061058d4ca69948aaaa6c32a3c5508aad26c22ae4619548388b611643015481940a38dc313547f8ad6518c1b3547d944a2a2c54e89d7155228ec4f986d3221151ee50e93bf0c5551e67c68423096215aa994d32928ef1414a018424a8eb1e240c382c6a8e7054c4fa54718b462caaa37c2630efd51b600680d0a8d7364c1ea54698b322caaa33c01302d9518e2b593f1287f01bc6aa5329810a4ca454a53638c42050c007813f0e5a1f2c3bb8242a65319d43928f8d084610943e587d100aa015c8dc87770ba2173c0688d350026003497ec1f5048619443c54ddba7ee1e946198d70956f289c5408a3d1cce27d2042cddb010a2adc28593fb07ca0f8428593630b7b2cf45084085a5fa376c04284b128c216f499486330c7e19b43438f6d0a0a478c180943ea65316f404284b125fa376c7e1842308b219e454c838b071a37344c445bd810a12c497e94611bb6518c319863f0d0e3db4282852d23c64fec1808b3d26520e6c1a290ed0b7a1584a3345bd8a0a19b459e90ed23c60e6c1a285990d0a140c21a85bd0ab6519e18d81e1012224e22dec5bd09aa1ae4a32c00f12714ca66ed92fd010a12c4a3094630c6618fc3438f6d0a0a478c180859926510c061c583790601518e04284b125fa51846ed857507e6109c21185a30cf24d2454c8389141e1e844828d470c4e2a12a24c2792891518633f868b0845517e11c8233043551765308a9d15461d1c55453638a16515c9b15085870a09fc84253f98ae603c42e14ab787ca0f8428586c5269a2adc188857302164fe2a2dc3f327e951663138af31746241c4758753154a30cc54d54578716173c0085363a6c615caa2acb3d1419514e0f286c4a8a3108c33e8a94a89f1a0c3478422a7f7042c9fd532980e201b499485d50d7201a297ed2fd15555136319878aa89712c4a018422a8930a140b754158f0e187ca0a52fda5fa376aa23c16305d60aba6e6c5cf0e6a3732180c27306021e2aa20c71f0d814fbe13c93eea87f4d340f286c10d8a12143a2543b94121b345054f8b8712281a180c30d0602086a78ccad51411376e04284b11f1618cc31f8ddb269a3c64a1f943b1eda28442828ee50f1550fe00b93fd17de042c008543b9e322aaaa10c02d03813c666ed8f8b0c664d3431f8085096215d4a1f93fd1e3219fc3438f6d0a0a169429385a323c61e2ca20944528420e0c6ec943aa8430dbc1b28273043607344ee89f9141e506ca105445a8260e4ca21c7df175151061b7839106fe34bca05828105063d548d98df72836239400c88b51cfa42a43d2543f8ab21f1c35f543d944a33e44f95439855a0ad413e80a89e3302146ed93fd1f1618cca1c85051e322832a1dc2891a6a2df40064f19a69a0e443c5940b05063c629fec50b27f950e67c58085261f4c3c60354138f16383413e8066a7fb005424393fc9bb73e2c6ed931d282550de3f58bfca85b276c7b489f6a84b2a0c53289f7199e28faa09cddb15554e2e2cf80589bb73e2ca0983df2716042c3198ddaa8273e2ca09931d1556504e042942523c6149c7c5938b0216155c31f86330f8a1f1c2e793a700ca19a454a86870f32504c1c083b1076e003c5a954138f160adc085941307254f46a1693d10f4150d60348392a86709dc13d827d127150c62898a62a80f01a49c6538b810a4e2c00a850b280d50be16b9162a85b33e4a15c9f115aa27baa13c0fb01fa0aca9c5cf8b27164c74555540185aa4f029c5c085284a3e2c28286332716509ca008a069f770d5c7dd54018a0a4fec04291e30b4616647c5863f0c6619b43c5942b070250045db83bf076a086c0a081f6a857200c1c9942984821f22a13cf8b0cd619fc54a538b871e4e2aa12cf8b0c7e18cc04284b1180e3db498743b987720eec305542384f624e2997c277265d507e0a28068a82f09dc15954118fb22ff29ffc9d7154627cc95b8a3aa7175004a05878aa69f09f48334f8b810a3e2c9a7810b0ab24d649c58ab727f3134c008538b9f1602149a7855926b2042c9c591e31bb214b42cc855b0aae12c41f9842327fe4fe42d1810b0aea173c0068df7282e22ea9ffc68b28054fe62ea839d1872502c048538b89622cac891801717de00429a7c08527064d3c9c54dd983c6003c30f8dd8a76b09dc9da534f810a3e2c9c1934f081e14b422c845b09623f0ca0893f907060dfc1c093ff1419) (q (ReplayFast.packedGroup 6 0x53cc02b878b0a1a4c3c0a3816d026a04cc3628fed260e2a346a48a62a9e71e14a4c82b30272248297ec699010a18cc31f867f0d0a3db460393dd00aa41643c594f30fbe1f343e585d10b9e4cdc97e8740a9e70fcc34c86850c66301c9ee863f1eda015482c878b0a1a4c3ca7994f5a9ea144c52d54f591562414a708a96a9e71a6404294f1927a53be9d28a5aa9db283ca75d30513fd535e3c982c0a9872a942c58a7ca74b530c54b530f80aa449c9a582e1183941663c485711e6634d249ec7dd20b11a6634c893d274a168c98753db86be535a9d2caab0d322a54335893d0cde301c2cc852d0a0a12c42ba863f0c6602143c593a5144a2aa45518a4f14fe4f6ca74c4e31ec227ca9d2c8030f9a1f2c2e885cf0e76003400793a529b14f6e9f393db04f6240aa73c7a5283628a2a72ce3317e5538e1408283121d53863d2941b13be30bc50954dfa8364e8c4ef54dd952e536e3d287a11ae21b345118b81147153660339044a9af09dc697850d224d5356019812aa5774aec3c554d18ade534406854d3953e29ec8658a5ca9a314342b554cf80c20b12a66c6cd0ea545961ab9164a997024c15954838a1a520aa64c85f11e5531e14182c6a98b289c50d858b142d24f649e8aaaa97b28a45568a3f279e44baa58d2db0d8152be2e4856f02021822862c4852189096e12d821aa42b07a490a50c3890a430aa55c27705aa0ab2a45cfc70a65521e0778d34a83f12142e2856aa6cf031404852158d82372ca0f8744981f28b451e90cb14612cfe6e582c4927b1a643198085127a1ef464f9367167e4854a0380ef181d501e2b685710b9e355259fd367010a2b2459f42e980720ba40e053678d3224f43da87bd0c6602142869367280e2fdca3f85cf0f824e9c7088a94a9071e24163806128ea00baa3fc7d127ea15baa03c6990c7e18cc04290c1280e1afc2b187d0a80f1e2499b9406a81f272474c8a2ca7cb295c62789e8845328d465f89d083b30bfc17e822903b124f649e93678ba2021434c9367281e48562e8806d00de18fc3198d550ad61e24282850d0fa2019c3a0866f0caa10840a2805724294d9e2e880850ec924f604293670a0a24f42e393e5281f366c54a53e58b8e51429d1c337142524f69f293670a0a4e8c5648699083a107c31980850f1651fc40194830f824e9ca4f86c1295a1a6ca43940f005e01a4016828903de099449e54879a5e0a0c16c8d7aa90714145648c1f0fa2366c99c808d1b961cdc34d800f1f760144144547f804e2a529f2d3e50d31503e04493aa9b8703bc6e153ad8f820f529d2c28112054e8e34c9367083a14149d692dea6cf1a6431f8633010a4d9c2e393a30f1214343e89337274a15bc26694079b96003c86ec2c721b94e96068805501d6108422d84590c094e8e9b385c70ad615b49ee845b08b2520c9ccc6050fca4dfa9b3c699010a4d9c8608b3fa74e2cfa9b3c3f327ca4c3299bc7891c5e4dd24a8c0f912a14cc672c899ea5fb4f7499b94bf001d4a8e2e79406a00335549fa85cf0f9d303e69a878a8d332aac60785050d324d0c0428b3fa95a2a5234ccc0f0a1a2cfc0338699155601b403780850ba21f443a08ae514193dce9b389ce967f2aac9d18c0f0a0a0d9ca38850d084e0154068856f0f7a1ed49a187850d3202142e78b3f0f8235dc70886951abe3bac5064e1181022cbc5c24c0fa74651c434c8c0f00de3ccc6aa847f1f1a1ef45ac845b08b21ed470888010b9240042b64e11a74651c46078f3306ce3e3422d8f7100de355423f87bd1de217447b94c0f981e52f45554c0f981e4e8ca388699010a4bf4349869508b638443de84191ee21ed49f893311de203e440083630f82082c8e187871a362832708d471084e0d9c02a856b0ae234d40688e110026173c9d287372546283297ecc0f274651c434c80851b9e522ca58869d27e2112ca5685d4981f4e8ca38808528fe303c2e28d550ae252649cc842725fa0154a075399a91a17bc3da52fd884e109402a80570cfa34d406880130f6a1ef4a4387f106c60bac4ba4c0f952a2aac9d1947128fe1a6404285cf1aaa15c4a4c8c0f27323dc2607d3a7084e1094607805500ae19f4838873b1a6a09d459792fca7474e8ca5787850a0a0d9ca5586bea9531724a5454aba9562a52a61c58b14f1530616f82b0a97f1afc11d86c4a97b51a42e394790ad615b422d845906ce181408093f0a6db156c0484e119656109c1b3805500ae15c47998e19002638449b654bb8e6e3912a5cd49f00d1055e0ab8144a95f4e8ca5794b1152952de5118cf913e152d639b81df0d814ab614192aca9671b748b354b18cfa373c30b948b1f1a108ca3c86bf23720154399810928d952be9d18699010a1a7434a844b155652b66cd86171b9e009c2e887c113721b0411b8080a9571cbc555548b8c2e373c595842706ce015c3628f3303d246da9d1c69907e64e8c2828b2b084e10949a9836700aa116ca4554a98ade181408080d0a9171434282948b261a171c555548b8ade034408086052619521694e9484a8c71cec0c18668a8a31f449fa856aa6530fcc99453a38d3202149d194512916518c96f944f0212116c211869300aa34d4a438a0ca94f058c15654a59a8e5202a51c25f07a152468b389e8a917109c212836700aa19f42b58571105e3862a28c4b128a14e8e9d18aaaa8ef) (ReplayFast.packedGroup 6 0x43743da87d3153143763c28d8b0a0a18fc7b6805700aa4c5434c8547010a437454c867f0c7e1e243c293cd0f1e1f7c1b68315062e36940e6856522da1f443898a97152227b433f94731416205636688151b5d51ce31183370aa14f363e687cb0b9e38bc3a050dd8a1a1e2486e53158cda19e42124d8b9b162a528fac1ad04853fa6a3989d89b1714149e6842700ae4d0c1b39353084a14343c486990a8e021433a867d02e6362c3de83491fd24c548fa9489937a43728fad50f0a1a1e14a3f950b0b8a47d27f4c505084e015c2a384250cfa05cc33a934306ce14343c28699010a52b47f488e511762e1400c88b511ee25243898ff69b17362c555547f80d201ac03393e09b174f34282842700ae109433e867526860d9c34c808507e652b498687890b8e362c3f287cca79b14344818a950a0a19bc9ee863f0d3202144de8fe915554bfea618a5ea3eb47d43c487850ade135418592fea3eb1e243c2865509a60514185856e9fd31e243c2947f1fd236948fa93569fd31e243c28fe9063a05142b286550fa1437601790dca6c70cdc6d752e38f121e14a794cbf953628dc65f89d29b3b07b418e45478d32021413c854725c612c429691e321ea36749f752e38a8e141434c827929124b8c9b1845b0a561e4c7c6842305621e2c7d78f3300ae04e40b6806900d619ec4c45363aa061a642a3850529124b8c67e827907e614cc05193630cf219cc33d888b003222d447888bb121e243436e84e3174a384a9b1d4890d32151c28292e3010a14cc9e694791f1a2a642828f330a66028c13c85cf0f162e0c49c8cfd04f226f40a19363062a283c9a4831f140a3f645799517920e4dc29e6c0a3014a4f32a81c6990a8e1414a448279010a14f47e0893d0146540c44588faaa0752240429502a79b09e49e654898a8e1414a8b845b0d3214aca8d8279010a5222a8eca330da628daa8dc63f083e4fbaa8bc5470a0a14cc34c8a950146240c13c888aa79b106487a8059062a078446552e384f251322a3c69904f202142a384b1165643d431f80b30566509c06780a88a8f4f3422d84250c7e1a6404292e31f5e09e42a387931839151e9e6845b0a8d53ce007817b26ad4f3634c808525c63ebc67e83f3279a109c212805529e61a2c33c88cb137a545c18f9519a6922a143138af3120e4dc454b551784f20c5409a9126aa2b162c52e547f819a1744a3f54f3a9e62aaaa89c13b0cd153ce9e68425152a19d434c8cfd29e64d0c04283f3295a4c3270ace15157231daa88c565063953ce34c808525c64f34213805526a653cc555550f819a17242b754f38b8e15bc3028603019a1f9409053cd8d3202149718faf04f218cc31f94f30cfe19b43438f6d00aa449ca818a9919fa09e41f9878b2a1e4f347f48145170654427f4c30b03ce51fc77a8fe8aa23064c09d8e2f063a15943e853a59526296c54893a50e8d543e7d789bd119554369ba81f0aa0724f454c54f38c7e18cc34c808525c63ebc67e827907e62a54763866f0ce2108402a805729e6540c5555357a6ae003aa85ce11266e4f82a81c78b1b16200c01387cb0f9a48449e687391fd317440074d8b9f5e171c7f4856f1b361f448cc80cd0e26003c78d8df703fe23dc00c81f104a61b346c58314a9e709e41a19126a5c709e4252836721ea18fc18a80b327de033c39e81e503c24e8234cd2e31fda1a64a8194f30cf23e3421184b12a121e4c5088f8d00aa12c482c80850581542628294990a65541e0c682beaa0b1e1c85955038d324b8c212867929e554069a48a0f0f465296a528904a9fb282c4e08e7d13f553ee5d68a10a9e73fb454c54e38a0a526496f8d5500de4ce297ec78f058133bea5f90c519dd4b8e34c931d1fdb1a6404292e31fda19b433c8f8d0846109402a84b10a0a4164a4c878b0a661934a7d52e38d321f4c6ac87b50f6e12c45958ae3042a18cc7b64fed810a1a647f692e329e653f422d869129c6350c3ef82c905c20b6c97e8575141e37e64fc8df9151227544f88153001537e66f4890510de37e297ec7cd0b9e17443e58505289e14cc97e949929ff1adc3c554fd8a0a3e34211947900aa12c48dc85d10b9e526470c946d0a6620bc39b94fb8f1a1f2aa71ca970d3202147f692e329c553e654289d1146a391c4f654e38d2253cca718a1f15262a144e88a35122627b2a7bcab90c4d53ce282868b28c21f6c3b28f8d00aa46e43e585d10b9e1cb4a3654e38a0a538c7c684230d2e0154258934b05c64164a4c82aea9c71a4428294e30a5a281ca78c27705ae4f043c5813912e9538e22c844b08b61414a2785331b9a3834051806900ce2e0c82253078fbe2cd45034e9194f227b47488f60a5fb14142999499011240041448737001d4b8e34c8fed0a0a18cc3c586850cfe021449e92e3260e15d450f92fd29c6283a97ed2fd14160a041418018a5fb4bf45038281050625b4472942389c63d82987c27304354c1e34c8fed0a0a18cc3c5808525c64c3c3c68793260e1f343e58f330b9e372c1628a06a61f1414299808911960a0450353078f1a1e4c3e687cb200217442e78737299e00340078288a5fb280c140828312194b8e6978df128453fb60428699127a0fcc97e8b2b084e10941b3805500ae116c34586911fda1f7c5d487cd0f964bac2e8906125c53fb6a7894f529e24d2c02a905900ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4bec4828d471156189c60793e51bda29629d2c3e50cda1ff212dc3e507be105c2078413167a01649d6867b140d06dea4a814307c2142c2b880c71e6631941f2830718c202141f9937d0b9e1f7c008921104b606dc9d28a96836f1f7c3e5823b081e104c34b920b1b2606da9bed37d02855406a8a8a7aa6fb142c9be535784f20d0c1709356a92b050c0428c610a1624f49be53ad83ba1a5c3c583092892086c3fdc2350ff54df61f285bca6af0c5411783d0a653292c4e989ef0056297212dc63f082a482c12d805898cb3184632814307c24ca4630868b0cfe142c00a937d010a050c00a850b07c231841f2830726524d5c33f83f3275a1e34812948b8b9e17443e5872d00214eb663080850286005428583e107ca0c1c99493570cfe0fcca259024a6af1a2c33f87f526ae4df62148f4980aa3d229abd5090f2615c46e1cdc31c314ca60a183e10a160f946308b3d1e6628442e78d9900214c6e29e944ea2a325448a84c6182860f842858c610ad548565fb9494a3eb53dc63b4c6182860f84285801518c247d42b88f3326f947d6630814307ca0f8428580851e660c1c55585cf0b8e004490a931b100648448fa8693081e4ca298dc50b07c23ccc2e780110b8e005c00a85711c32014c0fa80eb17ee06dc8fa9329081e1a728fac3f3082e4c320dbc1b704be4eb2812ca29155a546c1938a3e836f097c1e781b7048531860a183e10a1615c4063902526360f9479983df010a2aac2e7801118c21cec8fa4c61a3f21a4c34a840d00b20d4412c87bb0f8231829a1c9e502a6272298dc4152a0540960a183e107ca0c1c2858571018e3ccc1ef8aab0b9e171c0089025242a4ca42078693253f518c34e52158286142c1f083e515563ccc2e7801107be1cb454a91f597ce19a2812c3f3082e105402c9025261947c6118821aa04b077431f825d04360c24a264fe7a1ea0c52709c3090f15362e1a2825b83ba096a677c181048531860ee91f504352f9e0c68a0c8ff708c43344547898a134c3bf43078a163ccc86294bf0021050e6c58c610d32151c18381430ff62bd42b5856d27d6542c5828d550616222c10a807117ce51e47f3836697cf18cc3438be68ff7050c1838d8b18c21a640428ebf1f5e15c418487fb0f6a1f4c3c787e90f1630e409f82bf14211fee34c814318c20c1c75f85710612031c7998faf063e362c2a387fb111633bc2e7800f289a1e2c09c813f1b320c7c1f98e13084e109402b845b06da1f7c59a95009c27384c7f3c45b2915384e211869700ae0db412f82e5253d36663ed8d6a99df1a646308143060e0c7c1f9951b0c6616f25f3cb3d26351fee75f8faf07e623dc4879025003240bc9b886cd1572384a0a1c3071b16318434c8547010a1ef40a193eb2a160a148f8414387e63afc7d785711e66031c0a1893d0b9e1fec1428fe7001d1fee47b88e5121e243481280190d9a40bc45d8e13161e2bcc2c5890712aa2b044a487df014e364c299879307a5050e75f8f3317ce0a146d2831503ce050c00784cf09a61fea5f3cebf1f5e23ea3fecb3d140d0c1e6c58c610d3202143fe830715ea15ac2b69249160a0334185821517ce53fc3e84be7894a5184242869917ce187c9ab921497cf1294a30848500d233bc5f386c0860f021434c8d992a4a1ff418393432a3e232a183c0850d32366463083071f5e548c5f3c61711950c1e5f380850d3236646c58c61099634ec7c68679060e1e2a5f3c0850d3236646c58c610c6619b4862830710ad1ff66c58c610d32151c042851b2a4e1ef43fe8af50ad615b492488e500d201ac48780c703ca2f9c677893d206a1f3448689490f1a029c29994d99bda2552677c74527a619b47c647fd810a1a6428d8c6119de547c01794d90ae21ff463154d98ace0c5c5df90ec99df021434c851b1b16318467794d91f5e15c4465861718c7318c36254d98ace3e3418b8679050e232a677d527010a1a6428d8d8b18c218cc33690c5167a33bc2b3831706320a1c0f594d8aa4f021434c851b2a4b362c33f86990d163e347d790249b3326f42b38d9c9a771e1c2b38d3a8ffb1e1c3fe451b850a3662183c287060e01a428d55238ae2548618586c49b3b0a146ce551f8ba20a1c067908927d1546e5478aa11c2a2ab2a37c72d0fc651ba6c5cd8b1529542e2b5856d094a031c02c5503a9860162a79c0cd0639534e143878aa687373c04294ad089610ca6c5cc611b161a6430b94549b17318434c80851b164b7c06680cf26862aaaa39c4cf09a619a29a1d4510b9e4e9c481861b001e1cec7084d8ba8e6318434c8547084e10941b3934300ae19f47d78f330ad605cc6c58aaaa9130a149abc61b26ae06240074d8b8b9e52243c38d8aa913240c30d93570caa3842a39cc610d3218cca39948925bd530e1a887bca93707840a25489819e1e2c1428902a8e719bc34c8c610c6619ac9ee8faf1e6615ac6c593cd8f164376142947e9b171e2c14292a298c31a6404287850f12141428690dd06ce31844de94bf005e01ac033949a98c314146c58c61262a2a62630cd8b0a0a437421286910d16109c02b8055262a1a642a3808507e6318449e81730a0a14343c487852692232c9e687df06da2a1418a83170c4e07342b288cf11ae1f4458a8b570e26534c58f932aa1bb14146c5850d0f121a64042868527ba52246c58505262a) (ReplayFast.packedGroup 6 0x12c481785050cda19e467f8f8d081a15cc21180170b46478c7e1867b0ce615d41f98c63167a4eb49cb93530e724d8234cc7fd081a050c25880851556366c8cc87650f9a1f4439c864d27ea1a6457185a30f621f645a994710852005c28593530cfa07dc3c58273043605bc9e2c27714192d4e555840d010a1ff43e686990fb2050c3d885a315c6366c3e893f50e721d948cc863f0cde19c46038273002e4d4c5a94699810a10345558765028615d4a2d80850ffa10345558d9b0fa24fd432687390eca46640a1857507e64f1434c841728b94f163379353180e1414a2a53538a160044066857295b7351c46247fd881a02143fe8a9515b62a623fec14309621ff49a984270a1610340428a95153224f47ca539d94760cdc4f950eda1da06429becb3b14214d4e31f86330ffa10340a184b1010a2a6454a86851eda24f43e693dd0a161f4c9fc532b8f12157c801530f80d21d02891ca5709c62902875cad515213fb605493ee8ffb10340a18575010a14142d2852d23c6168c54a8a990f9a1d943e8878f0fbe448c3fe8fed002a0f842b980b701a201bc036874115ae07341058209056a2a5c9878a93146a27b450f833721d641ea987c9eb143a4fdc875c84329411ff654a840d028612c48918fc3153202143e687df0f1e1d942d191e30a0a15d41f987fd08b2103c348932b019e15848759349261e1e2c31081e1062a0c7c1608a0f294a1eaa987d449050a0c241898069261d43ae06680cf21d63734a4e94cf12714cae0db90028ffb33fc3fe51238a0a105ca2681b70d31430e0b182b0a08f2c3c5424fe7a7de09e41048fe682f705ec0ab502f8cda19e4214502b901627a262dc20b0d89303e4ea8aa51512288c4f88153059e002a2abd20b063110369a9840d028612c42ba808507e6430c49e855715c6168c5fc87d3000e1edc3e5835104161c4c7f68ad72546303c214869118b6350c28988ad11622bcc43a94f928f5350e4e48a5d14b228b47fb89e498b7275452f8a89205627c2607ca931cf629e48238a5a8aaf430c2e885cf010a103449e93530286156c2ac84b10aea0fcc62d85c300a603dc07e8557224610a421386910cf2004499594bf150a4d2431388d715e62d5c4838c0f29b650c2607ca852692189c5798907062e09e413f9519141e50ac19b8c33146d155e0a184b1010a1034861893d18b6170c07e80f700a617442e793530ab2155c1f986330c7e19b4343944d1eda4cac00894bf1a86281c6978c0e9a872a5c2ba827f152227fc3a38a0a98b7430c2e793a70ba20214206893d26a6050c258857507e640bc62d86790cf652b42118cff26920044951873b0fbe3cc4502937d1a8652029beca8114a22764552914b1479350e46b8af319e2241c3d0944a98b74d4c861902f0286478c2968527081a17442e78085127a156c2ac8557096215d41f9939d1fda005400b83e5081e00443c586972976316c171816328024df415a4c5ba6920a2462d82dd1186350ca6e89051a8e189c5238a77195a2a229ced00304fe3194143878728a64e742078938a73b400c13f83f3084600440ee831926fb0c7c9a48a0f140a53dc3d5502f8286478c042840d0ab6155ca2684170d323194143902ea18710340a184b12186168c9ce931308512fe63f58bf8a1874d4c20693e326fa050c9ce857507e64d849f1814323c64f142068a990cf60f94293939d26a6021456b90c303ca082c10385d5020a4f943ff8799059253eca0b544b950229446568aa4a82f2a9c5568a8f13ee276c6df8a28a7cb0f543c783cea78b050c2ad808527894f8e9ce81430ab215d41f9946907ca096ca5f9360a78b1a646329003050e30e29ced31d08194e6e1058242a6a710340a184b1010a51849a987db29154d4e9c8840ca64b53c450852a38b9e17449088010881b10341ef83e5152a2aac5068d5f23e31cec79850ed846e47c2581c351160540967fd8904881b050c04286990962103499284269b87019c951440d8ab6478c2cc8c6520060a1c2064c65850a078418e440d80d2357c61c41b784fe43b20a1c143002a142c1f083e5081a06dc2b54c61aa0627d2206c7bd0ae23ccc3c5830917ed06de632814307c20f941838c610a16005c00a808507e606dc206893d280e173c2e894991c322fdc008805301d640946e1840f0d2219e40b6932b140e505c9a48a850c4e236443a94f529f25312995c7df07aa4c6e83087ca9b87501c70c80550ba2173c1f9842928961e343c987cb2422370c6e58a97058a4e6a812c50b280e005449e83e507e6105c3368a071a5e40943368687181d4bfe9f192ff14f5303e54b8a1f13da0cb454892ff120a242c455881d27ca303c9958ded281d4bfea6d8daf25fd40963ef82db1b8510360db8c6502860f841f2830718c20214206807100da175498d83e10a1600541f9931d26a615c49ce9024a74b0b84156539d8fee38646e180eb0f26183298dc40d00da01c42ea84170a164c6a206c25b081a4df698e931326ed103612d8417081e103297dc4d30e8510361f993c484b717142e48010836f52540a183e10a1615c40638f3318ca0f941838c61010a06dc9be85cf0022096c206867b140e09fca42440da74a0f941f992fb081a19e402c951903ba0c7c18a89b504f2405c50752fba6921e2c13c939d25f6540e5288a6313b22a342ed8a80a5f7)) (q (ReplayFast.packedGroup 6 0x52aab13ca39064227c2406cb6d10ca4f444068838ac4b134426683f100d5588e037806d0e8158862668e28ac3f1f945f9561d84320acab0dc7e52119586676686af0b3e58626eac7351ba95866060856eac2f56c44fc4ccba672332aa96c5052a5a1bcc765961584122b5aa96c4871a8a54b493f56138f0e18d415656118c2201c4242960d0d8e1afc0f786f1002e140c21a8dccac1f16948f18ecd1d960824360560d890a258ab05d25f0fa1582612095d2ac0f283cadcc7cd048256e2b02c6dd1415580e39a9601890a25f2affd3f70f421e9480c86dd064e28e2818c00d001e40c445d55fd85be056415a541985be5062afdc2d9255a0afaafcc381070637daafbc055096a5342afac787058d57ce3ea8d50ab571cb41c087cea9630e3c3b2545d871a019c866c50d28b93f5630890cc9b2b184438f86e71b2a56ac360949f29623f54a3781eeabe30404075946cabdf54c460f55ed82d2478c62055eb894e15caaf4cf21065a46caaf3cc1f20da041c99c55e58c224d34af1c6c113421922af0cae30e024352aefc28727c5549624295d92a4a2b22ac2c4852b0956a63ea95a8abbb1cb4aedd0a51419576669c90cc9e4f0c9c5b68865225e0bec3648f26abaf0e3c9c655d58146332aae9c3832089574650781b313e9573e0d98938ab9b003c00888baab970e2c1c4838d295a4112ae4c3892b8f09fc8eb53e38ab64f8aae2c0150915570e8368975056205748f15501aa022a7aae0c015002e0fbc68f47bfa8da00443df55bf8f921d7464f55bda05e122aaddc38f0f9556e61c88df6ab6f28cc8978a1cab6b376ca6293012a021b4c8978a2d238e28c208fc5c70b3e047c30455b38716554c03455b1a8361e8a9f8d3f12b5f14142b693390a6d14c62a48530ab5b0e24a6e55abab52173c27d4d9580aa015c6ca55a98e3e1f22183c61d090e0c1aad3c787012156960068938a8f7014ca3d55a3814602426cacd9500b125a62858968ab4317449c9555faabe29426cac47f1b29567e2d185050f721ed41a78ef1096612a4aced49920d9566e56585a92b3320843dc55958a665654ab755979e5a14caacacf2d25bd564e0f28c8eab23169c90187b6ab1f033c035558d8b4e1ed2ac5c48700d1562610a82110381371e0638dc7232550e616f83590b462b8c2d481632871561e27f8460a35746ac8d4558592c6492aac1d56b23c55606285850d247555fe07980f5055d3c8e3bf8f230d8555f61fe814aa9370a14a4d555d850a0c6a3b7c76f2aba2f2aabdc239062d55e6997815d216555de0ee83149aa3168c6048d1d0f6a2f2c6a880ef25be41b2722c0111fe11c8e69c87231c8955d6905837507a955ce4cb84031e1555c603e80790bc9552e905954aaadf14142974fef810a310236bc6d715723fbaab6c0c7014d55ae1a5816304f20ab2ab4c06b0915559e30f90cd2ace003a93fc0170c3a49faab3c723293d55962828c40aac7286c67c89e8aac318742438962aabf28545c08a2aaabb03d4304555b92aa162c4865559850e0242aabd19308fe1b128c9c27923260162aaac0cd2006542aaa9c61f050a36e2a2ec28728b9492e8f1924aaaa309e487a954aaa9f1bac23f84f50832168425b43ad80f201ec1d64f1b801a3c6a97ad54b1b6e4bd2aa6cef10f79552e18b8315018e552a4b4c61d12d1552e0f28058aa932b8c92453e588fe12da784c24d1e113356282853b27c91ff61f98cd50ff9551e06380cf224e349e1048d26aa8b45143c49460a28b2e8c5b69144a18f1664863554382a6317aa30c8dd16da30cca308b18aa8304049bf553f96862d8aa9ec161216554ee4f09167147954e6051906caa6f54dc0b48ae31e5154de10a86ef0c220584778847f236d54d616883a8aa672a6c53d8e950ea154c62828f86aa5f01bc2e48d5aaa5b15cc0788ecca4f30c9c93c552b84ee192430a90b2aa5318f437890f0aa4f50ec507552581e215ca57ccba716da459c59986c915f1548ea8591e31f0d547e2868d0caa37491468688caa8f71414052947aaa330cb417d55158c761ff27dbc4e31f6d2f3e13f8bceaa17478c60f54fba9f62942a7ac38929e9540e2458faea9f729042c58a44a7d34fa457a54f5871653761c69044a75b4eb49c454ad8b9e462aa52c30f090215caa4ac95d0d81522e1c38385001d323e1438c8ea90333f40b48ae2a8f7478c29b54698a1615b42b580c708f60162a30c57508d615aaa2ec0cf15ea400c18b857323c64e2c07e84a70b8510ae215806aa8b70d146d2949aa8b3142c2868066a8974e2c92454318f120c72a0bcb8b0b854e2e2cd938aa2d345a40b550cd890a43329fcc24d19094f962cc852e96a709e42828013019e2bd40518b530b4205a49f753e3a006478a9d6c48100d540be2408010a047015c8114c63a84e449a5a9c573094e43d434cc0b3063608e40f8440d842a0db20a1c2e112e902160a184b10ffa1a64336840d205e168c33d86730aea02141f98b5318c6366c3e687d10f1e1f7c3898655058a4eb29ded4c91d914eb69a493ad13b22a945468a3d04a651629d6d4a529b5318e3fe86990cf219ec0a184b1205e1694282866d1f1a10342b98b530a5a149c211801501a204042cc85a323c619cc04283f318c62b5c105820727ca1ffc3cc82c9142253c4a0b4c638ce619ec33c866d27792d4e3fe86990286) (ReplayFast.packedGroup 6 0xb845fd835917b22b8c209c217239254f415643a58fd2487a08fc7e725c22b8c9124101952a599450f8a93152e047c54c81012a2a1a1c4e883a513da104c2fe952c8827281cb3d9382874b040454a811f2a2a1414503868705ae18d4697410195322a5408f8a972cca2a4c50f8a8502021b7453c841313da459c4828907121221bc68c8cf117521a4452484e30ea21c4c3e487d10fbe5a8451a8575102e0e942f24413940e24d408f966515322a5450f8a97020229e42c9869105c6104ca3d90c30a0a09dca0296210f161e34465813f0a5e380401c958923c524d6b32811f15322a5450f8a97020229e42c9869105c6104cb4990308b272a4c54286dd0d2e274429f9443146a49e4897871312161f4440e893482031664b4781011f1a4ee208fca97143e59945498a951532047c4f6832d24ba54543438e7b13a2546c2c9893d0fba0dbc3e48713048253bc54886cd2c0553be308873513125864b0d8649146a051c12992428b27296c54b832d134e250ca778cf91dce241404d88ab10de164c289551b8596546a92eca1f152e047c4f6832d15322a5452d8a8524ba24f43ee87c92c221a4452484032c261cd470a8a90ac271f743e482412cc1584654c8a9524ba1f743e48713152e59945498a850dba047c4f689d12c0742bca8dc5fd14694976542811f13da2a6454b8a1f2cca2a4c54a94ef19f224144378ba90d22580c5244ba9a9f217f6b3d8a06823f2a6454a8a97143e599454985fd2a2a1a1434389d12a3624f43ee87c90e2609045d48a911c521b34b3484c724f228d4170811f06ae0164b09969724ba54f604480a89753184439a8989086e58645d4551b952a17f434389d11cf62a6454b9665152629e4a7784e32a362a443668ad52382241c3898d190f9231bc3ef8a34aa372a542fe8e7b2cca2a4c53c84e3152e53bc54c86852a2a54f430896110e261cd48e084370d922ea64b4864902c2546a2feca95153259945498a8517521a4452496030fba59f438380850bf959f6b488a06ac07296c54b94ef19752ea654b966515262a1436e8a99152a287c34b89d12c061f742a087c917521c4c93c8a34ac072a6454b966515262a1436e8a9529de1e844828d472c062a4462f8147285e281ab01d4ef14b62a5c5498a850dba1e8448288ab0a2a024c50382d704ee59ecb388975055e1e14b40934b2c0554b61968a950a0a54b41b787cd0f1a14bc29a857501265384482886f05260b2c51a552d901a220c73e8a34a7071414308952d0f160a0414192ad1eaa22d445988e52b5e0b2c2ba91e30016051c7654d979b2e5a0a93dc9df137e27bc93d89e0969b2a941298a81169a40ee81d895e9ef31f343e48e53072259f222ccf79121504062cc8cd508b2412c5ae810127e1205e19b85050f921f443c696a10aea4e0c83d8535102e2412b50d36b27e13dfe723825306423dfab4fc1530596002ab4ec40314995a6e25a8710a6b341fc52f50eda1da4d6416356998c2a382ab4bc16925aa4724324544580ce01ac03487be882714142095031952a141470682e321ae1a44b32947b21865a54033890f00d601a400c802f11e2243401695af2062138c2ba91e32382058cac48713294e0ad43e887870a525112209cf8d28f202142b584130e2214b48e450c3aa7209f405190c323c55a564b49631086d561e3e687c9276238a2a95c03100d6561a31ac6350c6254aab10d63125362e0aa02c2d70f9a1f24b109404ad2709dc2828e0d2ce2381434894792d221e3429a80a3005e2ceab48c7cd0f921cd4b42568f8a0a166429e852eaa7b1a1c16b953cac232a543e4878f0c222a5434295150f921f44b08878d2bca10dca9489690f1209f413d8069288954f613b95152a5254f2b45c2772d1554f6a9e952aad1b09dc16b968b95be42cab44c27b15bd5a1e2018a52ab03083c10882b2a43f15045d645fd952a24f43ee87c92c4638a45899669098e133490f82e30f3250149d88357023e0164a6882650bfa0f62a02c2772b021e2ca02856aa43f1a5c2a0921ead0b0e446e58b3aa38347043d05683939249e45165681a5ee2e0ab3fca5f033229f2ae6c00d2b9959f639a91b2acf71f7c5f95679828e024c9e05677859632e27dccb4b1f712f4e20182af055a024c0a38bd2aceb04cc01756738a862eb2b38c2d71c1a59be13b90b2acdb0c8465c566b970627d2b32d665153159a603780550b3611dca685667962e44bab32ca950fb61f24b31c72d295a1f34b30ca072cbf0e444c4565d8a0a168c6bf558d8e065632b2dc3272cb3319c6c487a6acaf09dc163415782fa055c919921a8abb2b8c2ae86f72939595667b8a0c880b026c20248e9962a23a2b29c38107064e32b28ca0d2baf582c95c95d70fa1593e6978a0cac9b582c506564b8e0a057c324564998ce2782b23ca231386319c5094cc7945a331c4f05645899a122ab21cb790f7a192410a8362ac830154245563f822e29eab1ec167280158ee00b86131a3d58e63eb859d20ba588cb1d850d19461f345fb96391c5158ee2ce87d71afd58e6266856ea61f14342859385261d58de1af9628ac6b360c3de53b180de4ec2b19c38f0fa158c60378015090203442b9562f842a03bc02c54858e6a58bc56586af0ade030407794850f861ee2b17c7b50f86346a870d0e113fd58b63ec8e54ac57517c1c9562982c6))) (q (q (ReplayFast.packedGroup 6 0x64c54c4eefa82228420c9c101127a1f743e49411048258640c98392977b2ef454c4df9813222ac4378c4f1dde0a625deca3515be1f744ac81010f2e37e4b0c82dd127a0b245de87c90e26277c5118f7914424adc4e14bbd87221f24080941b24f6184439a8f3f231a4a6c97b8bbd12a949eea0d87131c52131c266964926fe15d491b907f24f54dfe304937f0add59266cb8a5eac3304043ee87950a8224f43e482412b0e0e4c30896190c8619149ee93409bf32b7c4ac8df915313d069ee8f409bf31fcc080893d16e62c4466d8797295a1cb42a0965f07260b9c0838df90f0a143428592cf00cd2b7e56f8a969fe3138c6354adf953225640808ff1290a2b7c503563b85ae150c3cd4bbd81320b344058bbd18a558be42d88f4ac2705845925611a7ba5826a5f934193421b1256fc2d704ee2b7c72a8c1f2682581e3088d2e97f72fec3e44eef828e3bbaa6cd3b10fa14d062b685732046129c2e191cb0e1a03ec157878704fa4e8432151e18c26190a8dac0f7021941de39b90449fe32c443ed872d0e561f348da87db0f9a2c44395872d020241dca0892f725360e448c68ff103fe0034a6c50778fb61f344ac81010f2e2c44395872d16e60e4c081810713fe41dc0c9c7db0f9a04043cb8b110e561cb45b98d6d032647843c287890a1a142c033816115d24d040a251e1820e4fec2b68573094e122c309878b053a191a83bc36528360b9c6fc87850a1a142c7ed806702b62ba4322864701fe1b241f9857518d331a43d44df98ada15cc253848b197258ea4acca97020237e44ac87f723c125665428a1f14b6256483b8a93146a292436e84032c0753dc897541185ae1e5a83bcdf90a8225640808a93146a1b7419387a3120a21bc50390770fba2a6283bc79d175a0b74a7c49599bf21fcca088a5b12b20b6c83b82e105ca2814ac4d58913d925666fc941114b61fcc0808a0705ae0b744ac8a1d13be270c01590b914292566a088a0724820b7416b8df914b6506c54289ed13a200ac8948a4907e615044ac55bf808627e2ac4ca49005627428f0c043140d180613581c9039604cc8f0817107b2085c3005411a82237e2a9ec2cd20fd504608087f30f2d37e654c953d2cf6283c54c953d2cf65044ac482c905c20b94a758df8ab5329644f28a5f1b7e2722ac4ca992a7a1f7c0808796aa7b2a5c80b953d05ae281aa9ed0172b124c049fb89051156296450282771caa307ca9e8514ab1329e480b941114b6287c5498a350dba0c9c50382771caa307c0cc953d8ada024c81191cb055d54b660f856caa370b744ff5485943e296c53c8a351df627b2a10cded13bd504654c87db16221f34a5694112cf65822a08ca990fb652b4588960715321f6c3e681010f2e0b241b78b73202e0b5c50195b5121620744fc93599a5a27ea63fca13146628dca0d8c7ea61f0b5c5014e5595f60abc158934b2c5d376610a8058983f09dc286850b1ff259d460e4afb810e03b4054481795f60aba3b7cccf1479164e25a84ad0f05055e2a1879c82032a5408081570a0a35642d1878d0a66307c29780ed010a2b2ca71415782022a5454c81570cfe1d742ce85928ebb1f4cac68e5d0f9a34546bf87b50a161bbc5bc96451c5203bc77a4593952a055c54c81010fa640c4a0887cd06de27b450f8a5b14f23d6451a4157952a040454c87d30b26055c2ce8ca3123a08643b78e7b06c658e407794ee82af164c54c875d102e281c54a868d02021f4c68a81571afe1ed43dc87891aee0864a42870a82af2a5416e81010fa61f341c8868d1a2a09042d38ae31bb238a4a1c84cd093615cc3c2878902ae4c3a6eccae30b52090439a93fd159636046ec8061001a382410a9420902f2a543ae8a990d2204043e982e528091d762c98101152a2a6468a87d30f9a09041b7875d102e3954ac38393020e282ca7785a91b020c7c4ee89f913f637f49ac89c91eb22732a77c7d31a2a1ed4357856ea6b3094c5028153248548de4ea8a2313e228e4b1382cb26b1395654c8101152a1f4c3e6875d1a2a164c40b8bfb1c5213342fe85a72872126c72a89ed246e28d272ac101152a2a6468a87130fa6164c3ae881717f61f341b78e551a8627444f68a79146a546c76a54af93d61b2c4f75439905e32e2999d649137d39569998a5e97f71f341c8824106de3de439a918d25364bdc7f8800d03fe3d644aa48178eba1a5c54c8101152a1f4c3e68d1517f2302c5fd8e55070638a426684c70bfa2b8c3d98213102e1e4c01b8461164f2cac2859630902f048c1ec475d8b26040454a8a991a2a1f4c3e682410d1656a4593875d15fe56fc65085a70b520c7c40b942f85ce50162a187989973005428696450ae5205e8c6839125364bdc3df800d12aa1e2485988bb11e222d41648cb88b272a640808a950fa61f3468a811f235638a426685fd0b4e50147788593102e52acac3459382022a5454c87d3023e46ac68a87cd1c5213342fe94050b2650bcac345fd8fa61f343da8d830bf950162d38ae31de24ee610b87b6a4bb03bc07a8d5b0ade1304304521f903a503a818ce5d2b1a3bc273dcca30b3a2fec5ac8b07095e52bca6845db93ee294c2ed89da9763138c04c811717612ea62ba8cce926b27dc529902d13b5232e3f4859d19461ed477884a9095e52bcafb48178fd650e45ec45fda67e53422c9cbf90fd6) (ReplayFast.packedGroup 6 0x5b0c52484e30eba1d6c38b871504a23212b61c7d32d855b163e996c3195a2922b61d105140d092e1258752971b351c455883d10de2e3454989a7152232cc7d9801cab2356443da5017a02e2a5aad9c38d2d854226ad98287019e4222b61c0cd1b3a5b0603685d128ba5afe2439352ab671cdc0f595b30c3a121c36356bda0465a6aaf0c2dd0581521608f948522771f9caf090d08e431214390913b164201aa755c27f05823aac163548593da521455694852d7944ee30e913aad7b28fc5328ded1505521608f8d990fb652b4b5e85d11e425214b1c56bd8fb63e2c3e656bb81320662b5cc06d019a15b42b984a71bbe408c2e1831b01f65394b5c848b002e07c2b5cc48703da019ab5bc6871ff95ad62a08964ad670e94508411f823e2a5289bc58b16962db489b90caacc71f8cb5994ad1abe594cb3156b38fc61f34a569652ad63059c8798194a97743cc85941958396071c1188194a5ff156457187ad29753d163088f448453045c23484d70bc9047e114811f032627b454c85cf0ba24bfc50353db8d16150a97fc7df05c20dfc8a493db299d49163e991a8823f064c11489ed023e4dbc6ba8f2f9706281a08fc11f1526296c53c89ed146a287c0c985cf0ba2262450382d7071e3bac797914913a2491411f82530f961f4c54b832708b24bfa08fc9ed146a287c52d8a79023e5aa454b56afa6de35d45c156ad8b9e1744b5191b2ad570b8c3488796a5ff0c9c97c8b8125fe1b74b039300ad53162cb5256a7a20a0b7494bc7c5252e533ab52c90117015a8e1c79664a5f344bc97c87a0a7b708fc3e54229952a4f6c11485c715315a8617286910f395a5e2a086850f295a4e54786ef15411806172860100515a465738a3e97931fcc34584f917915a0e5738a32acfb1bbc92e89a10d8131b63c08c6d0ef552160ff8e451bda37da114d3db153208a42e785d10fbe26241c087cb1b9659f450342299532173c2e88989140e0e3cb328a93143e28d41908a5b14f20a2ca428a97059a045c57387d3174e586c4418228ad032f043d04e2d870238b2b3ec2db058959a61c09664ac7300340089638accb1f6cb31c72d0f95592e0068011001e23c2b1cc00f12a9586e16e910528092eae5d58e46a20b1a448825611871e27e2af6cba715cd55661908ae6aa63005400b8288a8eb12bc27f544f801e0a0497b94750f1550567ad85e2a7b7064c54a409b8136163428a4e938a0a4f6a06ac01301a918d63f48e928c6718cc31a50dd850e4372993c5a3264d495608592548f671ecc6d44e2b8c3a5052058c2830161304696e8e2a8fdb1fb49708d732449256e3f8895b18222d628abc72f0fba1f242e386170b961f2c08580650cd2020411c86c7269a12a48d1401d859a0072451d02111451b8e3719156a7b7513c2974fd580a64f6a300c7f90c0136567ea8d949b8f371c02c552b8a0a57b2a72c0cf2ab152a6a8794a8a453186c9144ed5859a3b52a55c2d3295547ce016952a81ab47cc06a4e938a7a3a4aa46c5a32a6118d63078634a1bb1e1c86e469984f21a62a2dc28528b54c9ea469486879b0f34a7252b38c364c9a92ac06d25651ece3d99254a3b7015c8ed4fff84f23ffab07c6112c1d54962e79524abf70df4afd535786ea4d5a215d38508553f9e02b8fe6a9c714b4a71539382164e4aa0ac7852829520e2859482a5a3005c96851bf802e46fa8f3c67523cd3a2e7158e8a8e47014c39155b38e6e56caa2bc5cd2c354ff69fe8d44a63f042ca2b51d584f64c7a653c61b194d46563079194a37312d48ea519b8c2a466a568c50523710f061e08ad0ab571f8cad5556f8c2a592aa77c5c720b9521e2d1956ea66f1e1499b537385a64dca9dbc4cf0865498e13d9262a34301c48d05065892a419262ec60f18b90c2618494869c470f8471150db8432436a942c07900f60eba92ec6ef1dd93b9e04d858d1dcd46ae1c891b2a2fb0e443df4fd58dce3f5285ac6110dde190cb0886449eef1e142858b249b831ebc6e08ef09cf72bec2b64d4389521c2a5feca31146e1d745154bfb8b3a232c65187b5043239ec6bb925d06c52c9e6fe89fa8bb7176c547475d8d9632320c9c193153117f63c18dd109f5064e0c981010fa61e5cb3185fd23560b8416b95868bfb064c68a87d30f9a09045fe8cf7072217f45fd87350b3a328c0068bf729dd17f60c987d30f9a34545fe8391162604043cb924105ba33dc3ca966306de58e47148543098e118c1f985fd1cba1d7418f8575246e2c9c50b8a1b1426277c61e90b51bc12c9e3e9879705921f341b78d43101627a44f089bf126245f444245fd9a2a13342fe85a9164d350e68a87d30f9a38a4266836f0e26295c5168d4313ca399c72e958d0eba220c3d9886517324edc3c28f7697fb064c08087d30f2e0b2468a87cd04820dbc5fe91a70726041ca77859d2cca27e25fec19302021f4c3ca96630f2e1f3468a96392b0e38a4b118bfd17f20b9460583b1098e1334afb80370a861ee4231943909364a14a385663832634543e99662accb27ec774c9ff13ba3ba45014efb9df62992a55c167295659861e481ca9df728fc4fb8aad14523bec54156498fee2da2b0cc4a90c8543ce0b090f2a4f70b8456f8a109ef3059c8e786470822495a5dec4b10c852b7e3ef87968327064c0808a0712b3010c3ef8a9883272a5c4ac8adf177a)) (q (ReplayFast.packedGroup 6 0x1b12babc60f2e165864a1c80cd018e4f845bc92e30c865cf49f556198dde3ca4321937f8836480a7a0c1930cda183c9bf97572c3252047a05757832619b430785a715c64cac59e878b2eaa5c36210935b237d58663078af52872031c5bc86450c865c349ad95cbacea1992a1cc56f1ab61294b0c4f418dde49747a08642a6ff064c336860f25a25c2c57a8fed28d21c14b864fed886600bc332419395320ccc2e38193127a0e343ee90351fda1504a7a84ed0c06182c2cf81209fdb0ccc54c85c703261f7449e838d07163fb4a5689889fdb0ccc54c85c70326328cae587dd0f921c4c49e838d071240d4bab97950e6a1334263934926fe28d454b85750b36167c9c58a9328723fb40a381632f2e351c3148a04af2f23b44828c6715aa274abcac38d07162622babc3890b8e1f241c694f50e6a1334263934926fe28d454b857513da245c48288ab187a27faae5c3331532171c0c9893d0fba5d5cae59794aeaf2a6419985c7032624f41c68389071640d43ee87c9208a1334263937f2f26166c2cf938b0a1a5d5abcac3331532171c0c98ca3127a0e3481a87dd0f9253d439a84cd098e4dfc9c597930f12142c9c2855f180e057c0f090df2ef60c6abc9c573019e0c3cbbe878aaf231334b9e8573019e5df4b12578f8992117abc6c0570b364922bc5cfd114215e26081860aaecf422cbb3839aaf0f08346475785806e11a2bc1c47b096d5e06abd8c8f050a01a2971c06d00e24dd40ad92e2aeff184c30a8068a3370a148cd9552aefb184c30a806aaef75b94b81577988561044035550da716122ca864bdd850e2f72bbac6471d462574bba43bd89e217143c08269077a4e2c304550d83ce0c2ca868570a6534ca454343cb8fe609a49c5860907961e5abbbc5c50b925dba300c68d00721802bbac2850629551e13c80b32a8e0c52bb9c1eb19b924d649a8a8eaee3298c5468a5113ea00ac4ec576f9e365734b25963900563c82bb6c26d040e084418a576b842e05c2bb4d38b28d150c6bb194310ad954be03680710476372c18e8315038a031c20644f789ee17e4a97576784661e02bb2c0171d455d8e57a81e703ba51a4034576185ce1e5aa87c27f167a341c30980cf2a1e3ebaa41d0cd2906341aa51c2e5294503ce07983d8aebf06dc3c556d18fee3f441b982db0be20f5cb688231299d5626ac48a84aebb09fc16e8b8d00ca0b02a87c48b2006543abadc03903955d66baa864309520162babc1691fd9341eb9e827f167a184c68357558c8e085c3215753aea203348668d9d00cd5d46036806f2d7d543e02a836c99471fa42ce8ca32b22321c1a99203095e2c1c304950f0241596650789fb14162704a759658ae9f0de43e656b980de5ae26f4cde9296d5bee131837b2df55d3602a80530e215d2e4a389ab10615d2649f89a310615d1e25a870cae8b0b943fa868d0f2d5d0e25a8642ae8301bc03680cd00ce4d4c0f884a70aad1ece3f587b3190d5cfe130818103915cf630a8048aaf755ec18d573b8f061de411a826cae731b4c4f74f3b850a3ceab9bc7e7220d5cd62338465095613fab99ca1b14ae28c4aac89e8ad631a1c17196b0ae3f5c7c51b573194ee29f45228fb314f53abe1908885118a0ea4757900b16615cbe59d806517055cb60308270ae570b74814572999e221cab93ca3114fa2a0453d936313d15c960f88318ae4703ec056572185ba364288dc573223615b29deca9f13ea28f45528ff713b13a5654d8a4b13a63a5420193bd21295c7e53d963f1d2a178ab8ec56b09aa169c281571b827e0b1ab8cca7b1536292c8a589d2ae2f2a4c4e886cb18cd5c564ee8a0913f6282c7fb89c0ae271ef425b920297fb28e45fe8a32a95f52bc4f85711940a28243658a0aae1f13242b9570d8c861ef420a9202ae1716a45718b7902ca1912b84c21502e55c1e10b8172ae0b08d40e4570384320db2b80c2191611566eacd9590adff1ec4901847f1f5d5bf601782c2a8a73fcca2956fb87ae0f4407a81229ecf3d9c3d256f991564382b7bc3790fbe0d2464385a72deb494c3d94deb9bd6276ab79d0c120890cce199811f140e5bc616d8bc4addf1f6c6b64cbf946e58fc65f567facfe2a92b76ca7703322a32b75c0130b522b8c0ae9126add30e1c5c156c1ad825b6289ecd2702da08546474dc784f20d3c6e395931b6e00bc03480672279371e5718cfd0dea371a584c7112d362c22a2ec5d128b91bee37d8d8686670ccc50356e580aa5b92b73c6450c8e12cc7f696e580a61c32199c11f0666450454c56e384f2033c34c82a701215b86029816915d15b7e34382e3239d5b763789192a903184437794812db7192404286449fe7158418c43338666047c52d8a99290a3fcc54b56d980c2004482281b718955b5e80181f0adab37b455656d3866e3a62b68c27f057d3d1633f8f44ad9f17441c687ccad9b1f6c8838a02ad971f6c8838a0ead93295c4cb893314825b1e5988c8882f305e47ad56c58b22163c59856c38ea634c41d754858fa63974ac6920286670ccc54c5017822617825c6c27f19550cce54289ed202e047c3e995912b361b24a4283331469163613f8c4a866b334c79f4333866629e200ec8ab107a21bc00e433394b61f4c5c68885118a23b45498a910b1a274416582531fee31bc66c87170e2a1384199833519091636b6285890b1a) (q (ReplayFast.packedGroup 6 0x31c33185c3046212d4256877ca23300bc0188664a10315ac2b680cd27ca0f9c0184f41a19a5d4cbd5871d1a7202045c280c726ea2d9244dd13b2046064c33986650cc200bc3948dcb0a1607c40668d111bbe0c621a2c1931e821ecc86688bf068a226c840945322324f3499b92d0a79b005c59587b31b4a05fc90584ad26ee4dfe21790e2a23322fc0c9938528fe3e5455ec4311579420603890230cda4b4484097470c8a190c09984b103e2505a840c7312aa639bc2188b84917f5d0c0c9489b868a064c7a087b32046433444d9747117e446499b82852102064a88cc89b03263d043d990cd068a408cba388bf28fe446499bc67926ed4466bd3842d26ed22fe33686450c865e9c1ef84b121ba00c490588be91370d140c98f410f664334ba9889b2d7a5eac00486792f49226e3d9866d2f561bc4766954b018e2e2c3c486b50ae51ece3d984518fd62dda1a2cf4103262bd4a409707068a5e84bd9947f08a21c1c88c93370cf249241f98a6511362a0a99bd48126ed49269688da5241612dc26384c30cc1446603884cd2eae11dc2648ca70cf6482c88c866888a35ecc57a81930cda4b44bab96751b4a4dfc323841b24150d167a0948115ea064c92487890a164f34a3f94490e0e520c33c97a729e6197c3a18235266e08eca1883150ad20d0c905834508a205cc17281c8a9073d04a4093cd28921c1c924850b15ea14042198dd8a893064c924850b15ea4f34a3f8f4129021e243368ff32c3650e4a7980c70e864cdc11d815f062a016418f841b0c861b245328a8313ee5aec55653d3a9d643829e6d2491e82520457a81932ea65e7c946c50b03264dd40188b8527a64a32924cf4115ea064c2b5856d019a49249f093cd2ec65204a3483e7068a5e9cbd183150cda51243838d8aa49315b40668f4115ea064c6a29249068a146c0178031170a01a433293d3a7a65e62a40c7eb190d3d060c994831e821e1c30c861b00d6033c8668af520062b8a7a0d48300e201bc7a081932e3a19e421780e9098e5964a4090cd2e2a005c01a8b2b21c55c569c28f9508555206b2c8193290601c4b8e867925a25de4a405659a906064c038806f2e3a19e407484c70e621c4c968842f1e822bd4bd9806b15ca369401a831f21c6109c259971519fa596244dcaa71542226c5565659a6925962b8ad71514095c76a418f412f5e4ddc0c9945300e201bc2d38ae308524cac3c58285050e4374b128431205e5c72a29cdcf28a65af2bd7d4832f665eba76dcedb14955ece038806f0a1640bc2b557b1a6224b42bd7d48315ea064c03597ad95ca2842bd4ca6514a627dc4ed802b151d5e8657a87311a8a554c03554838326520c8669743290643347a081932f425af4bd486792f565e9c21690dd28fe42063c594f30abe42043a157aba19a5d4c0048011001e00c494657a99e82520c9bb57a580225e62bd0d483219a1ffc0c997a12f4a19e43cb97a7085a4374a3f878b29e61d0c99b94312ec6031c18a82a508195e9e3328661047e1d0abd2d7a508660f9c285856aaf4b1404a418f412f421c1c8668dd90a1616f2bd1c67b030619926ecc19321ba51fc212878b2f3a1d0ca189763266e031c2b48315096e3762bd0d0cd03265d4c6a297990cf24a34018979faaa61ccc007528da51a3842bccc4331c221ccc94154838326520cb89c6172e0e169c35c9742ae0f064c57a9742a907520c571932b0b795b9e3a19396aa435b9c5055483af323d040c98af52a425c1c33c94830f12142ca3f94f30e865d8c99b831506a2440c0b954f38cc6062409d94f323d15c1e0c9952115ea5e647a085010b7a1e242858433084a51fcbce874328625d8c99b85692e26440cb83579d8cd2384409d94f2af372bd42b593eb006200b47d18462a8a7169c9018ae30b522b2c0f29452af33064cbbccde314215dd63cd84550391520e3c5856b0ada520c86e5521aeea1e2497a86f508fe1ef4a90856eaeeb1e2caa48b050dee1ef26f1c2dd1bc55d0e30d861911f55b9e4ff8a0313fa32345024c71959631c2a41c3e7019a4f963328dcb0cc1466e33d8433006a3fb27a0c1930cda183c7a087ff219a1e5c8cd806f00e24b44bba842f2ef203a401a818b02661cc4b7382e6a337064c3368f410ffe1e5c866860f2eea466ca4182e704f21e2c285961b2aa24f9420d9742ac3719b430796e702c251fa9f2d55108361bc460c93e4a9074334336860f2906238c03697530e85466e7a087ff03264334bba866d0c1e586cb55919b2046377cbcc97470c8a190c0ad841128fd5e6686697530a3641140349795885a10444b4519ba19a064c336860f233650e4066904525c6060cb9e856b0cca0f9c034519ba19a5d4c6a29045233601a2bbac1932b97150c43053878a16005c6a293ea9fe7183c21995cb16493d060c9866d0c1e3d04037807125a25d5c7f9842f2412131c9c3948121c62bd420d9779240636929c3c60f2e1605fc9c34ff380e2183c7f9948126fd5d5e26684c90cc152062d38ae324064cac59e9118a6ff2bd42b5850b2cea3dda968c66309a219928ffd77523fe190a7f9c60f25a25c2c9c28af50ada15ac063848527425d627a0c1930cda183c7a0975726fe52047f9537f8cda183c9bf8ae32eaa4cac2089619a1ba1e2a9bfd439018e2de4321937f0f793fceacd86ef24ba58643d8895d1fe6) (ReplayFast.packedGroup 6 0x64c056938500e24b44bab856b0ae6166c9c580cf00d610c41f88661098e10a427bcb3d031d10a61f98575030a283c27b842902ca191436487a1120a22ac28989fe89ef150423381b50f3510365538c6713b50f1661e8a64861b505c24287312c1a4e149c5856a815b055c0c980ad0ce61fcc18683c50026005c1428b23001e03343cb87950a8213dc8cd84330cca329409d831b063a0ec408182e70c12166c87a43c5832602b433993610b790c363f986730e3a3ae40de9769081906f60f286ed0d8102b60ab8193015a0c3400b81bd0fee2ddc3fd866d0cf210cc1bb800f29124d5cb8483c486ef0a1400b801300da0ddc3a1979c8ff75e9c206c7950a8210ca0dec30d050a005c0568193037a19e4219840d078a522403680cd0e86544c18d43c5850a04cc09a83c50cd110361868017032606f433c8433015a1034a44806d0e86329c508440d863e0c3400b8193037a19e42198157194602b433687072692004c09982150cd24e2c389830f1bb22b9426b8a0f0f46241c68c8751141506f61868285015a064c0de840d291201b40668743063604ec331440d850a04cc09a8663078b0c3c18a41bd8326055c1868017015a5e9c21985410f36004c65183c5037a43d41a682a521ca166c27994892952355423441bd802e5e9c2198013037a5c24a44806d0e86238c50841bd850a05fc8ce8743046a38bc18781bd2a5d0f160ab8541002e004c65181932c365dec322864302be1034223938b01ea1812189cc5f1db50c3605681931afa055c6518193015a0d14a3f830d0cf619b4688816f0e0e4d2433c8b050f1609fc5078cc7019a0c4c9f087fb0aea0f143d047fba8d215ac10d83e70ff5331e1a2947f0cf619b4688816f19461c1c2b9856d07ce4e2cb7381dd28be0c62582c1571946064c056866d269219e418f878b04fe2c142ba8a0f0f4a0f164828d47151e189cb438a64861b02b40ab8ca303264d84bd38d11068a00c484083df07ce10b42cd938b26a615cc0368f41078a5d54383830d0fee362c905925302dd0c360ab8ca30e0e4d240c98663046a4e2c0ee857526c234441868315043609fc0a3816f007207241649453141e3cac3d089051a8e21bc663833713e227944f78fb313c5514e50787a5120a21bc14889dc861b01b418643c583ba01b4688823103063a8c383816f04360c36184878a815b064c0ab80ad19460f141865449ac0a281244dc4470c090c36ba9979e815b02b4285850d11f502b60c9830d0cf219b433d815719465e34a258d11015a226c35c87332edd226e57a9593001a436c00446b9970a121c4be40ada896014c68880ac861b055c651819326c25e34a258d1100a60c34056d75100ce02b4a72430d9e824334bd591190de6121c008873312f9055e0c9830d2276055c3c2861b0c2e5d0c0678af5068a15cc811807108ee514a1a2c0cf0d722bd20abc193061a19cc1a29449002e2c8c44d806f0e4e4b440748661031649941cd87f50f020edc0ab54a59bbe356c6eec0551bb951260c9830d0ce64d8444d87272eae19842b984312b1d226e1868345032619cc7a0838714210c360c9830d00e2226c3c286190c36185c03580cf15ea15cc25394492907408ca29c5c303e203f46475449861a226c3c281930c36186403580cf0ae613242668fa30c1e2bd459584a70aea185c3c3807100de0d145719203191e36d41048da92b220e6ca188651264550c633382bb030a0ab48718935926a299244dc3452616226aa0bc48528614376142888b0325226ea0b889b061a01c4037834503260e6c0c590dd25a150c63988b20a82f226c142878b282e52042af928ca82f0d1444d8193050a1e2c186807100de0e6c0c592d1279a505c182855f26461ee2a0bd28d0add4f3626684c9194d4a3614285a715c6480c45fc1e10635226e1a2830d270a226c3c594a500d50c360c9830d0f0a185c45f9707019e1ae6af586b8861b0d141e2830c862328fc74e89da861b0d140c9830d06ee0dd47a0831127c135f6285850d28fd0c3618681931afa437633c866d26ed0c46188850b0a1a019c9464311832619e4336830d068a437406680cf06225e646a296bd15ad43760c98679061a15cc2b684a7090e170c07d94e500ce5e626bec30d068a064c7a08d7d2f4e43749b0c50b0a1a446286ec0cd03263444b5c857307ce43726bec0cd2ea2019c2868d7c9e834f940328b130cc535f60c9856d0ae6129c24385c3223203eca72430d83265c4c1a28193061a0f16a458a10861f09043a1430d91360f1418687890a164dd4a3f802f00ce469cacd932307350c3644d83c50f162cf4187856d0ae616a4186947f07ce5b9c1208c71847a19a2186c30d234e31c48e180672115226e28694d2878b4464285878b21020c3c2d4857318e20f9cbd34345868a44ec86681930ce65d0c1e2806f00e21c9c96880e90cc210c4261806b050a554c0bf813b1b4a0c74063889b0fea1e041e18796913719ccbb68d7d0e1229945418a53155a2a3c2c5840326c10f160c9867311361fd47a082851646003c06683170f2e0f140864f418fea44ec86681930ce63d0488c850b2102408cba093e5002210b4131872918d9226e0c9867311360a1459194f3001e1c740668317024e015407e8d5a824f049c086489ba27643340c986731e824464285908111360f9c9a985730e52))))) (q (q (q (ReplayFast.packedGroup 6 0x295ca078a5e9bbf36acb4e4b4d947a27645a68a509b571e8465d890b148a28ac9a389c69a7f031c1829126998f30e400781930c36055c39c92d102fe03a41878ca38a8634fa61cc30f02ae064c49a87850c32185c307899900322434018802f005a2554034806b2b9a199c389875d11e25e6c5958463095a13fa49ad11906e63d048cc801086e71ce42188660861f055c49e81930b8e1f74186cbb729e9055e0c980ad02ae186430d8617061a033408584f6861b064c187867306e60c342fac7f500850c361868373061e44ec0c9867302ae185c30d86190f0e02b42ea936f1872133c26284d3019e4fa4333859f2046061413690850be3436c3be430d86e6064c187867302ae183c30c80ad0b8a1fccb68975d28220c34bbb84330e520634333437383260c3c33981570c3602b41b985f10fea5d143ca85d526de150c0c791ec8be30dcc0c985f502ad0dd66ee8ddf2a050dce0c9830f0ce6055c30780ad0fe61e542a083732e8a089c1ba977686e7064c056830f0ce60f2c3f985c52ece0dcc0068bdd045e300a1b9c193257e055a187c19302ae185c30d86190f0e0c3c508837305b6541cb7e80cf0b3d0c3e0c981570c1e0c3c33c85f12e8619ec3288ca3167602b49b793e90aea24d2651c19302ae17c42fad743019e185c30d8787015a4dbc1cd859e8be3064c0ab830f0ca2185c30c8787015a17145089743019e0034abd80cf001a2cec2f883851bba2f74801950c8be31fa42ce920306872c1c7d7430f815a0d0c8bc83430326055c30786170c3618643c380ad061e01c426284d300d6199c06793e90b3e15d4595839b030a0aec89e87970ffe1ec4a1843438326055c30b861b0c3202b42e2830d08660c3e1a18065061e199a1a1c34323d2199c034823717b90d0e97d823b17ba01a2186c193015a055c1e5830d0b8a183c30b861b0c321e1c2a087950f361fa41a18659006247a40678faf2af63afc245846921ca37721a1c46708be00b41b38fae82af064c0ab83430ce617b63fa8e8089ef01b403382870b3d13a62a18bae86ef2c8c00743758e52098c6018dab0bea55d21a1c0ad0686033408583751b3a51642de4375815a0d0c085815703260dd4036806f0e86005c1428377208253ca1bac0ad0bda0d0e0ab80ad03260dd427b850b0a1a0d0c61c94170ba90d0e2b2850b0f12064c2e287f709d2331c5bb866d0cf24dd4bb7881f0686157e693831a89ef055c1ba91a7015a064c2af85f10cda328c27b9417001d13de0c980ad02ae0dd48d3855f0be219b465184f725051ece27191c089ef469c3368ca30cf613dca3945f19afa17522afc1931a22469c2e284e90cf619b433c8ca32edd13a62e28f4127ca5e7c2e2855f09d10dd60ab80ad032617c43d9948106e60dd42ad93e125f64a3426793971af917c605681930be219b433c85bd0f12142c286856528fe331c2e29376971b159c23d85568be302b40c98d7d27c23d041d885f10f1254422f8c193249a064c0568d7d1e824f841d88bdd08524f940ab80310baa0f9c3fb8b8d07aa17c43ca4b8d82ae482c2cd8e130ae1055e056819302ae19cc6be8b8d1646003c08597ac9bb31b247634d7d899e134c330415782ae02b40c985bd0f12142c2b28b8d198e01b4085831d1b3a04ec3a19042998f003c0f3831d1e82090433c935e971b16f4286850b02ae02b49ba8b8d1871328e004873303d61b1c2b384872e025e025c6c5c925052c1611b823b0cd11dbe540876f13e917b692a8a108b3f5b5c18e455f8e6607ac3638bdd090e00c2274c5c904b6003488c4429846a08c433143cb8bda17cc3ca43bd951e3ecc52943b1846e08ec331430d8bce17a43ca4157815a064c0389473099e134c330867b02ae1e2c59e915a82af01c40378789270a15940c5913e815b064c0ab8ca3015a1e1430c861b0c2e183c18686730fe61e542a083b12e8a089c1de834500d2019cbb743bd80d61c9c1de90cc87631fcc33987970c2e186c30c878507621fcc3398ca300de01c4035872709e24334940839b05762e32186c157032602b430b860f0c3618643c38785061a1fdc5bb83b100d6033c57a913d0b3e207c898430d832602b430b861b0c321e1418683b1868a23ea186c1571946064c05686170c1e186c30c878500de01c403580cf219a2bd42b9836f07361334264830d0cf6194459d8dd8861b199c15d87970bf61e6a056c157032602b418686730fe61c9c27897570f021de4109938b0c1215bc1e59540861b064c0ab80ad061a328c2148017160a157c1d8866d262a1c1c98584e88ff71fec4f844e9998e13a49058d7c998f4cac9c543b18fee0a1400b819325a21e5c3ca8133027615047bb84250e0e331c1d883b704360c6c9c580c709d20162663d2d102665d5ca2d938b2491157e5828429050a005c0c98157015a0c34038806f1946331c33d866d262a1c1c2af8edb09d243d4aa3839b279a0b5c2b782ad055e057439e44e988ee13a276dc19302ae02b42148cc70cda19ec1868ca314222b941b78dd9955a2a3c4fb9349154e28fc68289da9b174ef45464d7d850a0c5418b81e1018e15a427480588abf0a149c5855f03c24cac18d839b042a062ca4d4cc78852064cbd880ac960b437421447fb94be2a244ea802b149910a60c980ad270a055c1868ca3085219b43838085157a5862214c1571946) (ReplayFast.packedGroup 6 0x1f2c8f78cd30e26372c11a8bdd051e456467a428f8d0a0a3a67ac0150a0a283c67a8b690f2a282c74880911b260f5418f8a9114f2292436684e310493a46282933912a214a4091857107aa4bac2454cf593f2283c282951519ea2544051812307ae1e4c29785751d2140d69de87df0a0a418c2e7903528bd418e831848129022df4a0b93bd0fbe2cfc822838128ba1f2c01b8713046a10e495080690c2a50c429f973522a233d2a18c69728b14a8624087df277a505c8318b3f208a0e043e684390f9608d43898b7d28ba5204282861328624a84a2ccb6928b152063ef96f71c99418e240861f0c3a01ac59f893896fb166429e85c7127a418c86b4481a77a1f7c282878b0902004c1428b7d001e173ca2fc7c9099a41325bec7df277a12045be85050f160a146ac813704f60a040099417070224f43e5945d0e2608d4a2f8cf50f2a14fca2c86450c8e5b94800852720b1517e4a880a696fb38b400785cf1c791206282878b277a1f7c240808d16fa517c2e7900f0f92168465c545f8a0a1f7c9de84810f1602345be82871ab2022479f8df1002a505c006911b0702171c3e5945d0e2608d467a87950a7e5164751852725bd33d62828cf52a2a516e383808499eb14dc29a894d19e92df6716800d0b9e2df2240d3bd0a0a516c2e7806b090240d4826545ba77a1f7c59f945b1c5a411259fd3bd0fbe0dfc16d8b3f0f95516e9de945b05ca435c822945d85ca1f7c1c094a304be1f341eb80f51c65516e282878b282e4ef43ef9045070201a449e87cd0f961c4c11a9431086e4a845b482892dee516420b8ea2a8b3282c502934913a229245488a7913da514e2718cb31f121d42950c5050d2e26c4a8a85590a6e14bc4a88793254150c6207853f28864a62a0bd3bd0fbe52b4b349745001e0044006837512724f861bf82db16810dd63398374a77b1f7c2e8908c99071ccc641535f8e6258029abc43327c94d1e5928ea302d6015c2105315830a32aa95bc7e90f292fee3f48bfaa51b284c51189c31442289c95b89dea4db5d5c1f393e4a2f319ec0c282dd233a199458982c4a27b49b44ba4ddf8d92190c9a44ca38e661b1a61cc031005e01a488c86670c2e1d0a1a6c5730ad603c4b18430f8326055c187806f0ba20e3406696cf206a366c49e87d318720a1418b94a5069a049a61cc0cd071a1744036806f28ba167c28582790ada52948119724861f055c0c9830f0ce61f6c6cc94ad06eb1c948f4430f82ae064c89e830f194609fc1c49043187200540678ddf17ba0c5c2e791ef2db21f4c930908905ae0dd2821c38915c930e60ab913d19460e2413f81931872410c2e796d924c21e3c9084c39a27a328c0ab81931872173cb6c873b00d2063430c8662a27b055c0c987df06f240d49088cc78b9e5b62651c15703260c3c66385cf194619ec3368679165e4a3400a8287019e003489e957b07164224908831f17ba1f4c3c781cd06ea4d2415880932cfe4c549a496ed265245e4995d719146d4ca651e89d914a2452c5404b2f802e003c219873b165d4a360ab8cc70326328c33c867b0cda173c187928d071642249ba8069242218643e98d110627282cbb8932906264c5652b930b945a2724520914b14b10c4e9a4930b1e560c4c5798907238e5c9a985cdaf120a351c50283139f660c4c4e3815313c54a360088e4500c258e40ff95cd2c963c6c00c803109c626e447b92498d963ecc8c9cf8918dd328e0ab8cc70b9e0c3c0c9913b194600542868287019e0034abd873b07164224908831f17ba400c3e981cd045e08dc1d883750cce183c219913f2dc6464c52e8a6314b2384c8a28882a3274d2406782870a1a024404996ed1412283c8bccc77120a241c45588e10d5611ac7d785750a2944fe1719774a277186c142800f26aa1ceca794ca382ae331c2e781931946183c88c936127ca34440088b1d07be198c898c1831d4543761c5921099470c3c0ab8cc721ba173c0c991310e764dd403486190cc634440c18ca2a2630044722963923d25734b25801922321c4c3ae8998a1bb055c66385cf03265b64842c73b00d210b47014cc7861e055c0c98d3f1bbe331c33d866d0cf2410c00b8285001e4c5439c8bb7282e34543e8878f26921c1c1b790851a0a307409a831b063e43745a68a3314ee2a2454389cf1ee636bc8548d2aa1bb064ca0b828521ba28b452f8a5d1392448c531914511d631ba86ec193282e055c39c82850c3630740a38133026a0574334831b2326130c264831f096e2d342ba831315721eaa682d3491a0942161b79349060a2bec1578d05aee21fec9948a05210a28b44e48d0513c942166d594fb0b163ecc55c9726a087064c33c866d061e377c0ab8d3f2086186432689990032255403588bb11e234542018df72ab61d1a821c30f1bbe064c0ab8d3f2086004472280812c725734b2580190e261cbc3ae88f6a087055c0c98739270a01ac55e8d151f29377e0c981571a7e004c28680cf15ea00342b98739090a11dc68a94829a7f0e2c8cc4cc7832630e430d8157001e1ce496897570fa203a40998cc71eee5e4a663c30f1872003c0c9861b02ae1ce407487d106de4b4409d813302fe3454a0b9757050a331c69f856f063615d418f8dde9db736246374ddfa69230741648b4d0f56241448588ab103a384c2898ddf14662a247b983a89c27)) (q (ReplayFast.packedGroup 6 0x1c4c8e29334a3df040451a89ed066e14143cd8c8b85920b747b383f329c614cc2ba93d1120a241c48588971a32207465f8c8b0d9a29e452484e323dd322e5268c8b13a93d9e29785350aea024c7b35407940e07043e984810a0a0e2413f9407019e43345df85cf27c6543c96f9538a80f0e246834b9387122e4a4d5c1c109021f743e987db146a334c4f6934915822db44a189a7152629e45248117210d251e4a389ab14f6292cb1f9086a52f173c2e8929699a7281c282827705ae1e2c6698b3b027e00bc1f790b303020f94a3d93a92c42560c2b553a98b9e1744008525987be51e28f7ca9318de27428c6c12915a545be282916e9fb32e8c5b68fd90aea30ca8b7c5cf0e6a1214ac285730c3a563a8acc00d002200b2843c4e3118623ac78885e52d8a322283bca0313fa277450289c109c61b747fd916ea06b18448d24f8b8a0a542c8f195969ed71bcc3224d95802a005c1448e04967f1f440808ad7218213342b9882f20992b5eb968dcb2e0925ae485881d13ba0cdc6f0484f83be096412146bb8a0a14fc7a3841d234a168421c84ff08bd118629f8b8683832cfc23086bb0382394c16e87970202173ca1846bb909e2cfa0e0c4611b26365459f84810a0a35644b581c10f9a1f24080836f0e261cdc3ca8797072614f416481070ae615b4a858a0f0d5e1aec35b85750b4a149cbac8ad71472284c5188a2b1466506c2718cc78dba209256bc36515ae091410d8147198e3c8e9fb94b70dba3e2a663c90510de47bc4ee4ad795ae220c4438b6d1a324fdca5b955f2ac61b746444ad7a10e27720e0cb3f0b9e17440e090770f9507062e3848108c217440928d5912d60d946c98039167e14143e38393038208e411986110f1625e436086c722b23b342b3808901fd07066ac84611b26283c24089fb167e1f1c24085d1072611849d88065047208cc01c8cc712d636547918f6b289200e44b584610a0a2b5c3cb81c1028e05c410b80850a6e024c502862911b221d44ee82cd05292b5e01c896b08c22cfc28282c90f2607140b8821700ae2b5c2118537012630a47e54f6b8a0a156c4bc85290f0e187404880689e473564282879912e60b2436186c9134a14bc29a8575012636465078d911c57284c62989e09b233e2c614c90510de30a44ee4cc78a0a187ca4f878b12f2269492c81371ed614ba4b5c461167e5aac1718b9f0f32364408085cf0ba210dc79187cb0e6e2622230cb3f08c2394c66396cf071225aa663c505167e11847298d950902356466387cd218250c2663d6711ca60e4466387c902021cd43cb800d056e53fc8264cc787220dbc2e785c70f8e46cc6fb81ff001a391478d80111e424bdc733801905a2220c6df8f270c225732230cb3f08c2213e84496cf109e25ae86096d8909f4224b67884f198e1f22427c73529e91186230853d0b8e04043ca4461967e213c24084612ec204046ca8b3f0f8e25ac29f82e70f3125ae6ac89dd141e141417387970d2e5454b0785372bca024c36489fb1bfa314c4fc4461967e213c01b8460909f1f343e590c10ba241da230c505167e38346ac8d9509024ec44b5853f0f2a04042e887c7072608e4230852f0a6616549d44461a3c616842ac897909fe1b0c3c3843908c2436c10b884e92d712049d88505167e383421b8e2b0c2225ac6f89413286938ae6ca8b3f0902141434b87951e461f249fe873728f20e4caf39413020e14a47154f238a0a383424085d10f8e0e4c11c8f231fc63e344d286c29fc725a4a9c80689e47478c2ac89790a521b0c3c382172c39365659f94ad24721c7c5b985d10b8e3654346910718da09848224d95967e2dcc2e894ad1b2a3664b6c4d95967e1c7c3e5836f16e6171c2e89239295a354424085051b2a3c8c1c796712d5a37dc0ff8e451e3657348c682cd1a5a054c7f188849e472cfc5b985c724721c7c3e5836f295a35442409035047208cc79186c913f6283ca038fcba25e27e27c5d5b1122e277a4d2cf8d134a1b1a59fcb3f0b9e1f347c58fcaa51b0b8cab54fcb967e173cb2e8481295a14143e484cd0ad615cc05b85750f9a1c4c1b79587020250443cb82dd251a2a5c4f68fcb10712cfe59f8a072cbe1f34a18c5d11311505e1c987c7020e15ccae0911aa06b2c443e585d107252cfe81a8b3f2d46281aa03cdfd121620744fc8d2d140531fe48289dd122e31fa9f6c90b103a4cd29c7c5050a6e526405383ef2c814c86a7c8a1ea5d7269404250358a0a1664b4785c7271d2cfe59f93ed0f952cfe28290350f16120403687130482372c11a823b167e3a44503827f289e2e0c162806906ca0b2416e928d25424d243838a9702de56c44f6821b120a314c54291e31a8e024c99083f320d94a8620b8ea30f264a628f7c3370521456634396b124b20a228a8cfc70631418e93c89d0a06b01b41208dcb0f0e0b1c5034e918a0a168cacf87b91de63f1c29b4b3f97ba2cfc79f8a069b2714fc348879499eb1414a03906c967f3564669828f00722cfcb9086871b220714b5889f9141e0b2431c816523c641b404989ed2876314a59fc787090235648eb89f9141e282c51a83271bfa282436689d114f228d412981172d8512063ef8481167e2df62e78bb6967f1f7c2409055277a2cfc82244818fbe12042e78bf3140d120681a84810f0e52045be9417277a1f7c00683811c5a) (ReplayFast.packedGroup 6 0x2a7c54689f512624c246594595a0ee15444f090791389140ebcb8d4711ca23ac5b6891728550d36080850512d20d3430b872f15da3cfc59e8b85090e389c4b18e532d46478c3e985952b390d36282810112d2140c16e82d7069a183c3368f3f254244621a6c5030202141435e8f8d132a0d342e785d126b6322c02a85a115a25424a36879112d9322e2118cff23e24ea21a6cf8d24b251e430c834d25361e2c3e682b90f1e19924cacf8d0a0a04044b48b3d0c3233fca3c85a10b9e17447d780692db11af616b82dd0a0a04044b484812d1e1af44ca879116fa25b464585d1275200340ff8e451e36592cae6837512e5322e080896d16fa1414a0987cd00ae014c8be49958a0a04044b4816f290e14bc29a92990b423cb414189950b9e17440068b3f871e429a4cac0150902141488d8cb900e22c440fb82730e0e4f5235ec2d702020e2413f86bd0f222df4b67896d2db11af628294870a5e4a649f190cc8a07141408089690072140c307866d198a3cfc88c8797082e3a8c94b94308a0714140808b9321ae25a424085031f1a538c35e85270ad63ccc9c4899526b61e5c9f287c51cc51af67ce879b1ee2516a281c50502022e4c01c90d712d2120428186bd0b9e17444ca87970f8a1f04a67818d1e1e541a4cac5d10b9e19ec339878d12da4ea40ff8e451e36592cae6800d12e7452c00c496d871e484235ec505020225a424092310d7a1e5c3e987db0e0e203413986bb04ee51ec4bb96212df91aee1b289472825140e08085050f361aec28185cf0ba25cbc94c49698502222a4a3c1f726a107060e0904c91cb54cc3a8875326663dcc6598f6f139920360c282708d7b0404240867b0ce61e345be87cd1ab21f2494d92f707225a14adc800d11c91aee08085050f3637cc281929904ee588444596fc8a070a0c79f865105850ade4e68cad138d070681793cd2ad1040650381c10fb61f4c3ee84810a0a0adc29f923f0d76140c4a3967102020b243c792410d7a0fcc3fe8ac9218212142ba836f181e25a42e78573016e20324b4ca3d13b22a345138e6b13e920364b4880d142628cc41ccdbf1389203619b87a511fe242c5a2881d10720eac08b8a1a8ffb401cb9a46bd940e040492081c10f1e1f743ed82b70d7648fc28285032ce23cf40b7853f25321af423280151c3d04060e087d30fba1f6c50382b70d76141491f85032ce23cf44a3853f09021e6c08085cf0ba21f14a67880d081e02140348f3f0d6654242ba8c0f152e0fcc4b487fd12272c3c51947fd810a1b2419b8917120a242c6a3881d0ffa29dc7b9895f139d20367ab92988d7714fc4b28685083a49044ca86ba8a07281c15b923f0a7e07043ed87d30a0a203416b850307e6103c48994e30a6615d46079047152d244e1c48b3d04fe5c6c310480d83821f6c3e98707056e14fc3cd80850a07281c19a82b70a7e141466992988203040485d8b3d22da04fc85842b783821f4c54b8a0703821f6c3e987dd0902141440689471e7a140cb0386110f163cfc48982dd0f1e0adc9508ea3218201a49568f5512da006445a890d07e657a4271825320763b22489c5030072281c40686111e7e14143c596071e7a07043e98947122625cc3e287c1155e35ea4b9c1c10fb61414308878b140e3cfcb038f3d0fa6251c3ee848127060fcc20b8f551af625b400c88b5116624341b787c309c63b2479388949227281c0e087db09021a1c94b9431082e01a401782708a071414503880d1e7a07043e989470fb61f74240850305920b743c882d702de0d9448985cf0ba21f044b995090aea478c2d08979181e1e1c30e8cff11ca14d4006809321da1b2471589ab13d227ac4f1914b137d26ae6298917143a40944e1491383821f4c50382d70a0a3cf416e816f0fb61e4416489470fba120435e83f328f216546a287130aea303c4b48913142628c47398a332836331a4b4cb0f13d5244e19b87a5120a21bc14894f9277d1af67c584810a0a07043e98a07128e0d943ed853525323cb479f85730d6e1acc35e87d104360e3c1394503901a14145038f3d03821f4c4a387db0902140c2e787c1252e10dcb3889690b2a244a4b4c9691225140e0e087db140e14143e9880d128e26ac3cd8f3d09022cfc28196712826014cb4a8913a776239600c88b51176239445989131291140e0e087db140e14143e9894713561e6c59f8f3d0a0609dc8618e052df92cfe28294790a4e3512281c481140e07043ed85050fa6251c4d580390fba504c02b80530a065a5421a8dcd19162cfc95682c099170e441c7972c93571a5c94b8100928f0e248448f3b21825b02406ca0703821f4c24085051356501c99d880d04ee0b5c69786132dfa028c9e082af02d218e4a3d8368901b141450389ab26760704a0387db0fba120440685cf0ba21f144a3878d0f224a5ca678c8b1e7e3a8c20b8068991707043ed8a071356203424087dd280e251c3c892970a0a4ceca824947946a27b419b850519160cdc282879b2a2a0b347b3480d890207043ee87db0a0a281c4d5933b280e00e408091ef0f222034a0994312a0a5d52406c48103821f743ed8a071356501c8f789ed146a141429394510ad60dbc235894714fa288c40688831ccd251e4f68a35128e1b345485431a82605940e582130c95504e2829522928f2b04483890b16da238440e89470d4a))) (q (q (ReplayFast.packedGroup 6 0x282c47887130e7604b42ba90450ba2579c3e648f196fa1f243e585d1072608f435e8f40825b31c450740238202008c3ed94ad0ce61c94b67899480471414b478b4d126a14bc8f181f90a6a15d4240948726920c04164834d020223c417192991e5a0a1c86685730f160dbc2358a0f141627ec4fe8a09140a280c27191c10e2e0bbc6198fd9161e232448388830046100447083ad0d56073409681d7191e218c18f882b022a0eaa478d24d05ce34440518619133222ec00c888110fa252448688f1121e30cc5f6c11716da421a49ac1011a7e1414926830109021e443c98b7d2d9e59743e48345126a573400881ff1c8a592c9a48df70e262fb44cc80191102045ca309086969b0c041a68b4d0a0a14bc2ad91e30a6a0404926968f0902331c33d82e30f2a4a643e295de998f0b9c14f80a3069655ec4b94b4d8ba2173c2828101249a5a3c24087910f26265439d87c7163a00349f2878712e64f8c2cf82e31f0d26566b491e88d7709e49f7834b04120c6a180c1010a0a0c0435d860f0cda453c20b878b0a4e4b7c0469119027a4b449ad86648d770c040808c2921ae0d3424085051f1a2d34293852b1e661aec2b585cf26b626543cb8d5928b526566148039132a2cbc3e9878d14164f94645878712ea41dc4fd46bb8a0a0c047c6810118522d342938f330072435c240924d27d64e244ca935b0d752d363cc879b0fa6516a35dc505020249347c684810a4e3ebc4b9873b071601a4951878d1c050c060808c290a0a0c0435d860f0cda5d54321879723c61f4c29b870d0952526235dc301020230a486b834d0902141401c8b4d19a61aec33d90830f2e331c3e9806d2692282c13889ab0e26196c3c58a0f18e215d429b856d1e5a0a8c0e58245140a1d4c6c688eb2a8a35c2638cddb120e242468c8cf118e228c46488a2a98e3280c7f889fc93571f44083911b0ae623961f38e028d7704046148b4d06020d3424085050d761e6ca43852f1be614d49a48a0b0aea168404989fb141e12046ed89071a320404240834d19a6435c2828dfd140626ac4ee897718e223946bdc06d0fa2041c88d8573002e18641f3939698e32cbc3df904d288a1cec8cc861907ce31c235dc10118522d3418090d7069a120428286bb0ad6579c23587cd0fa21f4c38993491416283c6bd8a31146628ac51b84e328c23eb26bdca0514124404470937913f11aee180810118522d34663806d09020d3466990d70a0a15d42d185292692282c4fd86bb0f1a1f343e481070e2615cc2358d7b13b22a7c5468c6711d244026bdcddb120e34644708c672a662c644e746bb941e282c9a48ddb1406241c68c86bb2b861e1c8ad866311cb1c4c3a88c671edd1aee4838d19120a351c383934904e61aec47280170c361c4c8c24cc7890204041a68cd30a0a56bc2d285a1198d334e39c94d8998f1efc39d91990f9208f43c686671e8232e630c843298531f6c72f4b4d8902040401c85cf0ba2265418090d7069a14145a694870a5e4d242ba8a0b056f322c6ed82b7121228c40258a2a856f376c50189071212346467882b704a632244fe4b4d8902040401c85cf0ba22654597830121ae2d34a3d89771c3225cc0348c290fa6567a614c1010c321cec10e834d0902141465c878d242208f433483e7185132e630c850524da30a62b8857523c607e44fd8a0b1852322e9948a8c9853376c501890919e200042f085dd022a3d6a5a6c1010b9e1744597834d090214140b78b4d002a00342198c8b1ab248441b287072c5630a2645c1010e760d3424085050fa61e341b287070cce08dc118821b1853478c29b809313f6282c9a48dfd140a4ca4b8c8c292b624d8c4ef4b4d92e60a2403487ab8c321e2a180c1010902141492683010c1e19b43c58d112eaa1e5c1438ea323c6504c3ed87c100724b1c9d685d103065cb2180c1010602173c2e887ab1b320dd23d5c3011916120408080390b9e17444ca8505249a435c3d58d1112ee186403489728f5717442e78101090214143d58287019e0034048957b0e760e2c05087cb200642423d5c505020249340b785d1069a12044b9873b0716484403487d30f1a18649368663076210a40ba87ab1e6a14da3d5c707269215d48f1821b063e2d343d58905120e24246a388551a3233c4b8f8cb9147232dc53e4cb99972189c6638a31195a28aa663cdfd056e31bc1298cb3034610f44f14cb994ee32b452349738ba2173c9d495cd03fe391478d89732c95322e28287990a5e1f149f1828704f24a624cac67b0f2e1f6c3e0972d0306467435ec6670c324eda180c101060216563928b1086030d3401c8595132a141408090d7060234444bb92be86031414080924d0902504c65c80530f1a322c05383010aea41b2180c7d30e0e014c69f816f0d7a0e343e1830123d2186403546bda69234fc3e887130e72362c35e801103fe140c00c4cb9820234fc240850516fa5b3c3e687c926aa0d14ae6801103fe3c6c790871311ee3fdc00c4995820234fc86b84810a0a19ec3cb87db04e205fc645802f132a18641b985a52101322e2828287019e2bd42948090932b00bc30c8935071a1af606681268b2b435c08085051f3a420c3cd94870a5e15d42d085951a2243dc4bb86190c36051c00c890f119222ea2cac5050a5e15d4a438481069a4a64866836f1416165451e8a8113b2) (ReplayFast.packedGroup 6 0x174404042b781461aea0eec1dd0046155a14fc619157a00420eec29f056e14142e785d1165e26548f1855903ba5b644ccc38b2bbe01a20eec7250c324c7c9d48b7103ba09743b68243010a195c1f849958ba2173c2e3829f056e1c940118505132a02049758c40932b008c2828d6b0eda3fba4a4d56d20d90ade01182b70aaf26645064301a05e240c597817f0e723e5a15bc0231abe0c0430785050f160a1c01185c70ba2173c597838b242201a415b8377882e3102180c5cf053e008c34e8301274e02149758eb128c64ea2180c5d10b9e5b6401185c70a0a0e2c9088c41056f478c2d085a30ab607742ab8802853f141414f85f11f1a0c042e785d1056e0ddc9ad872527ca47a47018cff00d2033c56845f18c1e105cb9e85f10f150c0669f94791f1a252215bc29f0046173c2e88ebf22764d6c9f286190c1e0adc7d78dc2853f141414f8d3f13320c0439287d1071a47a41b989950ad62bd44b54995a3d214148f1924d1329040654e8a8b1552275c4898c33020224124cac06b019e15cc26084c90cce063c133877d04325e1a1b9c61906e50c0614f8999132a0c024cccd3f21760e2413f87392aaa5b624cacd3f004614142cc8b5d0ad62bd4066896b271925ce282860f2e7a190cbaa878b237251a42f8c28722310c0601183010be125aebab861b275917c6011829f1a7e353439c85f106f225ac56380cd271925ae282829f0046353439c83450a924a6249ad3490f67293c53f8aa30f662aa22f8c0231a9a1ce469f88032d9e411214fc0230b9e17442e3829f0e4a26548f487c50be25592489ca9d15161b4c55445f1a3c616842ad81dd04ba13ec2f883188d7b171c2e885cf0046183cbaa864711e24f94a95816b27522c74240c183258d0a7e2e885cf09020a7cb6c873b031a1af433144818902243e01185c72ac912061bc85cf0ba244ec8f185a10ab64f8c2ab8787050e07749d48fec853f171c011829f06031524a43429f8046173c2e8913b0b8e200c4ca873b27525692080cd470c52054c4f94023804614fc08086790f2a1f4c3ee8505256a25c491c8481053e0c0430b872f15da1984331842d057204f401780891be214cc2ba89791b360dbc50789fb069b280c4b58f2286030a7c080802312e219e4240890f06021ce466991eb05761f42180c90f00460404282853f256a19e43ca87d324724d2414f87dd12e20b24240830107e6103ca71911b0a6615d41a680cb001a48c48cc836f1416283c6ed8a03121620749ac8b0f14390d3629f85050cf225c495a93490602538c29991e30aea1c1c164834d111605044b4813704f60d9410d824513f6280c50793d1121620744ee8337159d243e01181010a0a14fc95a86790f2a1f4c91c9349053e1f744b884810b9e17443e091e90602103c48780690c36222c09e8662921f14fc282867912e24ad49a4830129c614cc2ad857507e60b24487923f17be303c49a8913147924d66079349126a276454f8a8d144e4e7c4fa4935a7a224144858d47103a24d4193897304a60ebc587811714ed25ce4e689bf022e3e1249ac9351439243e33c89712b4e243a49ad3bf0c59243e8f486631be2060c1734301859214fc282852f0a6a15d42d0809309fe11a487292411b210a7e011853f020219e43ca87dd247225c4282924d053e0c0469f890f00de1ce421791eb01d242ec701818f0f0e5e6c03581b5019e11942968090921f14141a2834d869a103c01680312e690d36282852f0b4247cc27f842d08bd0c0614f850502024934011853f0cf21e542e785d10f8a1f048f49085050e033c9f192df0a5d008e08084810a0a0d3401186170e5e0a7c48785cf0ba20c04040935b160a39bc4d286c0921f1cbc30b8d9b19a64ff421989b90cc24acc11e93968603008c14f81010a0a2bb439786170b9e17444bc8b2f010214dca4c80892b150a7e080812d8a0a2bb439786171e764224143916f170a4ea4b5f4023869a040424085050602008c307866d0f1604b414f841711e2334c88d935b26ae0234332806d2336456a478c5cf0ba24d5a14fc5052eaa191c8f1829d026e14dc0448288825b1414080860f0f1619b492694851a220a1c88c84172eaa191c3218ea323c606a429b90932dca029a011c34d02021204096829f025a008c180834d0202141449a88f124b251e400a80170c321e2c8df82e3051123c61808023126a04b47c6834d020212042e785d126b64f9415b8cff25be542402a879128da1cec478412d820204b485080231f1a0c040808505126a243c69f9479129318641b99352921f0c040118935025a1414080924d1f1a173c2e8935b056e3ebc48749358f1e02147798706921f1e549f287c10c3200bc33342b78b42168c67f8707010a4f92096c505020249340118f8d060212043c8853d0f26149c5be96cf1de63ebc9f5935b132a4f94389873b0e4a18640ff8e452c9637dc4b993490032138c41282e322bd008e1a681010902008c096829f8fb619cc39288f0825b1414096852f0b4214d46f9802306020d340808481056e334c14f92991e5a005488d429f8a0a0a7c051878b11161864a2242b78a0a04b42978575290e008cb478301069a040424085cf0ba20adc33d82e30f2a4a643e08015001a10cc486c1830ccd0ade5059349056d04b6011968f06020d3408084810f221e4c5be8d592692)) (q (ReplayFast.packedGroup 6 0x19f40c190850c36198a7c5c38f25393e1e21683f09edf0e3c160929d05d93d9e6bb87bc8d2b1a5401b84629a3f3cc468f4f5780aa10647914f278c32186c0344b8d8a0a103c21686190cd20fc411b8b8c9e1f008c92590891e4e3c3cad9938c9eab35142b5856d08fe030469c94969e9305a47654f358c225d52793c735090a2c848b74f23814e41b2787c5a30dee530a749c7d91cad3a0e84496d8840f1b0c103877c9ce703e467a4d3b8f821f142d185d10a0a42249f48f3b27522d3c3c592f51a761bd436191170ae139364f993cb27ad38ae85d8a0c961b14142d1856b0ada031c58690bb0712440c9fa948c9bb70e246ed426784ce058c0e54ddb84fe42ec801872d0e56373606696d89b8718540af864499eb2de402c87bd042a1912586c30b161a1ef2665c7d92cb92abe852904483cf0a1400781e726aa0c5249ac9ed065a2a5a35ecd831f891ae64178bf72c6a3862298c2191a850dde3ec8e4c825b008c0968a9483bb23a43a841c18196446a096c505038204b42cc85c716ba2b246a28d9b020e10cc03289b8825b0704397861703ba0ddc09685a52c1e0c04aec935b0a6104b60e0812d06ee366c9fe872f0c2e141456495e7086614c631d866086ef07042828aed0e5e185c09685cf0ba225e435e8aaf0866384431d808920d907760e0872f0c2e04b428281dd1b361f249fe947906ee549421989b90cc2019411e86770eda041c1c886c12a16078c0c743779b36579c180c72f0f92366c30b802323c6168cb06842310060e0c04041dd83821cbc30b812d0046173c2e8855712f207740fb853111e107de397861703ee121c21989b900ca08dc013876d0d8107de30b8ca31c0e08e401341dd8b9e174459781c10c2e1cbc4bc8557025a008c28281f70866077400a84871e921ae20fbd29f27c90706096850506ee0c040e0860f0f1624d40fb8599132a19342b549358e4a1f243e88d710cc61f8c15e8d9083ef07dc0e0860f0a0a1e2c1808377025a008c211864d0ad615cc2d291e3011a34d4baa806f082e4d6c9568ab522b61992326c60f2eae355432196e52eb107de0e0860f06020ddc01185050b4615acab297571aa907061808377025a008c28281c10b322d744ca856b08d63e34af387cd0fa21f843f287130e724d2467a95af11d6032c0fb8aa313ae319c51d41f78f662ad41f38665030a28320e0c30106ee008c282864d0aea168c0e0925928f2380c38987251269070632685a30aea07043898725004624d20e0c64d0b4616848f1857500460c041bb812d0a0a1f243e881f70fc635c4665890f2baa36441c781c123d136463e88cd31b2218647a04d918fa20e4c669823d0866199a665c50506ee0c046b8812d1ad2332a6b8c06f135535a63e88d69071e06148f484c90ccd332e1bb87d1025a008c2828573020e332a6b4c39319a6323a0fbc7d106de1f2401185050e0e108c4018383076a0eec1df829f23d207dc6b4904d00d6186cbab4d69802625dc4a341f78e0e35a4bab861b03ee086c0a38aa3151623245544d698a0a15cc82680b721862b3a55ac7b3156a019a3d9c6190c36019a180c377025a008c28283010c1e19ac338878b1ad215d42d285a10b4616646b887130f662a7455186cd155135c601184230a0a1f4492f8d7122b61efc69a970f259135a6180863b0a0a183c3c58377025a008c2b6808d2b5e41b406080a7198a28323bbd4db141d18ee31d808486030ddc09680230a0a0c0439295f30eca19dc3e487e10fc61ddc3b680852bce16948f185a11ad235c43df8393038257540098365128d35c603781070722446c2b980170c320f9c83a4d69a9622832180c023060215d42d185991ad21c4c49a4d6980460ddc18085a30b325932211c73b23321f241c088028603008c1bb812d0a0a15ac2b6846b1f1a19344ca934908460c043f28cc70e262a745518a8b1552289451d9667220133d69a48b6d11ba33d49b88d71163256da67acaa5153e44045464cc7abce1f424cac7d72cb9193628283770ad63e340118c4086031a745be87c90f9a1934083800d0601108e03693f086ef0ddc211866b0d79108e1bb95f30e4a008c2e385d10b9e04b44ca91e9084615d48f181f9198d108e1bb85d10b9e1c944ca91e90046171c09685310866199c118956508463ac4255877c8a63141430c926d1c0652641ef8530932b0ddcaf980230b8e04b44ca857523c607e46af8cc7843a32e44a789b3149e29fc5458aa91476376c48289091a8e33c437085e10bba04547414cb98fc64152568cba716da376c9ae8a8c932b008c2e3812d1329243eb31947c86ef008c2e383770d7a243c2ba85a315a1323e39d81830cc632e433346bd8b9e1744597860f0d7a105c478490f8046171c0968505121e538c9d54b4da922286a1bbc0230b8e0ddc2ba85a3169931c65278a7f15462aa4a748a24969b293c54e8a7f15462aa4582ccad0d9a3e42568d349149e29fc551903315510dde1bb8ac78046357a1bbc5c7025a008c1bb860f132b152474943778e76173c2e885c700461414563878b06ee10cc4ca8e1086ef14141bb4ac7825a2b1c01185cf0a0a1a743839463010a10cc1f3959c959f4ebc5544ac78b9e174459785c7025a008c282878b03ba518c34e8377169e2656044808d19e9077628293b707be0f9ca4c906e825b04b40ee45578b9e) (q (ReplayFast.packedGroup 6 0x3c8c22980688357012409685050c2e1cbc2ab8423035654e47068b848357012430b872f0aae044c2e881aa88a7014c584949e884700542438fc4835701243978617025a008c282852f20da2bb456794990112121c0348f97027a3792089c5d10b9e3a0c02440518ba2173c024812d004614142d1948720de0144a4c848708fe044c0d5947b159655320d5ce9303561844b2180f91e5106ae70f8fa30d2a28347498f3d03561e2c35b86b30f7a1ed407c8fc706c61f140068181109d06ae0448b4e82272bb430b872f01122d3c0408e1108a63052028cd3b2b3501260968505009216642e3853b16ba15ac0288d5500de13b49cc860280a3012466a812c8093008c089804900a2108c0d58a948847008c54a805128f6012408980230a0a2c5c13b878b23be2d4c2d19538835704b420e8419171a008c28281ab2c1609dc9fa878b0ad616945a941ab804604b420e8419171a108c383808529c6103c282896b0b4a149c6658fa30ac24fd46aa8949161a1f4466991eb2742119c9a781ab031d332e28285731996032c3d98e0b00cd332e2828573025a4134a368d350026334c8f59419031d25ae2b5945127ea35549fd83930f9225ac1ab83bb04fa0aba5c6d4e30a0a168c2b6856b287e3eb25a9c0232c16141421187390c32196c88d82c7020e51b2028c049025a008c02883f3083a2a745518a8b0d962d4ca7b936496a7008c0248a2513e629fc02881130a0a168c2b68ccb0ad602dc51d93f5064247147264051822604b401180512bde478c54a842b8cde183cbaa405180462a540118a8b13e62a74551842b0b4601249b289051a8e32cc4eb811308462c5cb05807f0e724e341c887cd00a2200a58bc02314192c3626483e72235252600b848b2c8a1324959442b822657ba1a5d623020e1f420f3c05508f6019c0684049822625245868b53085604b420e827923c616840b4834b056e25cc02493ef03ce004429491f28857044c5868949025a1074a3d8b1708562d4c13c85050ad615b483680cd171a015c1a58973009256f25c6c73d09522e340b090de971b51a449c4b178b462de467e4b0d80462a745458113162e008c5868a0c92e70e2cabb4949822604b40118b8d083a25242d18a0d085725cc096841d00461414b05827f07121e2cbc88741219a5dfa024c12d083a1414bbe8049085525ce096841d0cde25ca5c6c11300462a745458b8d162f2c5c54a49498a0a15b457a8948962f008c5548aa30a0a34fc6a687130e724e34066856d0ae615d42358ad5162e2c625c6c0230a0a168c2b6948d0ad626669fa8e2a856f0e34066900284771a9458b93708227008c282823b153a2a8c53f8113056e15d48f185a10b4605a455486cd2c9e47749f38cdf14760c7c08b8f170f4d0ade096841d00461414775411380460adc5128d5f043a29fc551894f047627cc4cc857523c6168c0fc8aa91ec2044c7c24999804604b420e85cf0a0a41b4a4c8999002a122c2548f1f15292666282812d083a41b4a4c80231abe173c7ab938f171a122c96e801707ce1f0468f8a94856f008c096823b083a14144cc82b71dd754e48ee964e9333008c6af838b025a08ec20e85051dd64f8c14389989dd7008c11d85051dd60a1c65e8a949dd704b420e906d1e5a008c7e386bb977e283215bc55b0b42478c09682790d760adc1a5957b0a5217442e793a9001e47ca4ccd2990ab2478c096841d07165dfc4cc975508a626c249ac935143d2e36282841d20da3cb42b88f231eae4e3c02996e509162f4432480170d1205aa567c66f18024654099866f0c1e465489892088477008c5518a8b159e0fcc7f68acf1d7e04b420c840f07e608ec0118a9d1abe174428292df171a538ca8484491f5a2a5439d92b31dd628327d6d54d1b061c2c69a8fac959f008c6af821d151629fc5518a9d129e2b3c2ba91e30b4607e45548c33121233c42ee85e10227044c7ad4acf847604b40118d5f0a0a54e42978a950e763e5c8ef8be71bc908ee0118a8b154608ec1f98acf1fdb15d42d18b0f15512b3e0118a9500462a7411d83f3025a103c20c8ebf25be2e3451280b713e62a2c5518d5f0e763fb45549365159e241447f836f1a8e2d149088cb32942200c4eb81cd20b53fb60118d5f0e7604b4993844908b62f9c3334b8d951617442e78faf1206079c18f92031c2a2aa211dc023151627cc54e8aa31abe04b411d85750b462aa461989051a8e32cc4eb8a95281a0dde39d867d0306198c3c387cb100644e4506423b80462a2c4f98a9d15461b2c53f8d5f04760ddc9b289051a8e32cc4eb8a950e76008c6af812d0cfa060c3318787141a0e3c163437780462a74512850520de0ddc0499499147611ac19082cd022e0a4c4388873174e238467888830d4a178c3a683ae8477008c54e8a8b15461b2c6af838b1fde2aa48178b8d04763fb25c6c02315162a8c3658d5f07162aa48178a950046357c1c585d10b9e04b43e59007171a200a817cbdd1f5e0a1c06781cd08d60c5c355831f11c2241c63b500792063e5c0f3970929113fbe0118d5f07161414837948d0ae22c0c6a187bd1f8e2f741438237058e2832632d0f503cd26662ad91e318ca26627f6d06d1e5a45427ecc27d2b453bae1c78eeb0f964ed44014c159e4e30527e2cf271f0d3eb6aa68ef123b1387e1f38e1e893b127424c85dc9f2f) (ReplayFast.packedGroup 6 0xd942e8812d00a2553c38f8023030e06ac69c80592ace077ca5a821b0c2205bc0bd8a0c8383031479241ab80a2044c01185050a6e52640508487084601a20c3c5050eea0974ab3830700b201a40508536822717442e78e8300a1034600a81c080a30124af9812d00461414a018051030e0344ad587e3022610742078419068a0d5c387856b0ae616948f1826917ea0704af8849b07a9044e028804901a21f8cad58187004604b4a01850528f60fbc8f185a104d22fd4089908d0f7d044e1aa827906f20adc88540d1830e0144011812d0092500c282882f0b4a478c2d080d1083a103c29681ab162e09dc69781132b020cd4392872b0c424bdcb8d4335809204b428296330fa21df49fd84ef0f7d06ae024802304f243d46ed944727dd034641791e30b4a061c011812d0092500c06887090d750346427812d030e20bc2d091e30b4a014401180492806141458b8d2f01a21c94396872b0f7e0e443e687690872117c2318529006e058ca0040d184ee16842d28049025a1414b1987d107221efc0688335014647ac56782bb2b8503462d285052c6213bc2d091e3209a0344a228b0d035605742318529280200da427c82f23c60144011884f009125ae107877c92931e84507482f830e0144011812d0092500c282856b0ada0fbc20e8d5500de01c44a494e312d65144417839327422fdc13b8d2f02720aca4b5d4e30a0a04b42b58d55099201c49fa8419083a25ac653927723d6514413b82bb12e92526011850500a215ac4cc83ef8a0a061c09680510ada15ac0118049280654e4a3d89490e4a1cb43958dcd2bce0fbcbac86150c26079cab443ef941a09dc69782c707de04fc310494980a22e34663418780a2008c0248b53030d1c3e3f193f51aaa13bc5fa877904d21c3a1a2c0490fc604b420c850524160de4800856b0ae6478c134946a830f01240118949068a008c02495f300a2061c2ba897996121f420c3c187068a0124af9802300a214142b680b728a20dbc554897914fd0d160968187081e01440248505171a4fd4396872b0ad615cc1a291e3019a376ca324b8d80a242ec58b418780a2008c024818716a71f8c5f98a0c838307043df418780a2012401181870fa225263928a94830f25240c3857500460124af98b0986de29fc4f98a25155228eca1e90a91ccd2b3e0c291ea932b2c342b9497994764e74726494980460124028818723c6213e6ed8a0c835713bcbc74187abde0146011812d0092500c02885cf0ba20034427872d1d7e061c4a4841925be3ebca8480c500b209740d58e3a9293283402491e304ba04b420e872d071e0cd40c686670486111c106877c92073dbc506484f80a214140c3827d2a72028c9b641878092173c2e88051001a008caee818683b706345f441878b9e1744028800d004628341418f6e80a3008c6af812d03b6103c028804900461cb403481870b9e17440968419081e01a463294e304f63afc20e80492be6008c96f80ed1c322fdca849215202a0abc22b815928de0baa0edc5d10b9e0124096802303b64ea4030800f0062098454a46bb82d2192a130c7250cea199a0edc12d00460124282826100a241b4011850503b652645068d2f01da0fbc03441db871609e450682c1058e0a9c11b831480a3008c0288d5e830f478c12e81db141a0e3c0c3824280a30144096840f00d2008c50680ed871e061c14082c680a3008c6af85cf009204b428280ed0d025dfc32386fb2eaa478c8368f2d1f8e15c4245801702d6173c8f1850520da3cb42b8848b002e008c024805103ea2834396838f02f50146796805081db012409680230a0a03b4130c559152a3c9c130444b83862584121430193063ec44bf42619f0e2fa40c4806881db0124af980231e4641b40498fc701da014413087e304c60e044a8426193e62894554891314760b34629417b84c233ba028c0230d75012602885c7025a2d7429d8049010e3f02024c0490a0a01442e385990ad611fc0968f9f132a2d746a28ac9060246eca0e817b26724fccaa8430180a2171c28280490b3204b45ae8f9f0ad611fc6a28f2d237505ee036873702f601a430f86b68357086410b8cde80a3008c02881ab152a04b420c841d009214141808d9b0c2e1cbc564936b00ca3d047e18668835701240d5805100462a542e785d1001a1cdc09685050c2e2bb44bc8089089614ca2abca8914ee273c7b9895f1465116e1418f8a8897112422d866088473cf4506418183022a520d5c023025a0124028840f0a0a283479e8902830317442e786170e5e38442ab8b8508963052089d0db23b10146089804900a2008c1808a94822701440248505159235142b6811328f654e40bd8dcd283a56ba0bdc06d21120342089d5ef00a30124089817b0ab201448f185a50c22583c7668ecb0e6e4d02028c02300a2173c0bd85a109fe01240968d5f0e6e25e43c3861708721a540c08a0c82f7044c02485050356108ca3d953920da5264243847f1f46387c02c8f49009204b401186951abe01a40ef861f04f605ea0c0c1811ca6301440146b780aa014c4be8711090e52e2211c0230846357a229c6892459108e02481130a0a41b4a4c84870046108c308878b011201a499d8a0c8847012439b81ab0226141483694991c3e3e8c243812d004601442e885cf0d2a108c0448f8b1419108e282906d1e5a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x402024c677191d007600e804900460c3c0c985d10b9e044c52f8a391512288c09681bf151227c412c89d502a6391c505887112da2bcc3e993490c510966b538a0a825b293410389d5025a06fe12e8a0a825b28e4b13967713e1012601181930e76173c336860f1cde0124331818d03060624751935b08920b9c8a7411384b2008c00e830f032617442e78113146e2a1c13181bf144228dc4f7812d04d2274a131ca8700460c3c51081930b9e081c4e9812d13de06fe12e8a08825b094c1908153059636fc9218a9f06de1f4c9084113803a008c0c985cf0ba20c3c12c811304ba098c09689fb140a261c50189c1022e06fc90887d3141e56d42c58f16837f1b2c1b78931110a22246a38cf1037d04b600e80230326097433c873b061e2e1c1718b9f030604b422a81c70fa6051c9a48a050c522bcc48389f913f644bc507426384ba081c13143099f123222131c9fb140a1b2c4fe8a0313823ecc271919282271cec089867904c609a415b818d071e57d433142e9996628ca15bc9fb140a27749cf89c084d35a9c4fd8a0313ba09a468782758fa6283a134d21106de3d62131ca1b13be2874365826321f218a45798907238e289c3e9896d13f1098eb5389f88227081c08987d312da09a2089c11313c6291c5158a15138e53ecb4f8a5082274d24131811315e609d4483953a82273ecc08989eb151a138c9808f6084eb2bcc5d1890711d656c4b938c8904a62762131c263142509a64fe8a051f66235c42f8d131405098e50d8a1d1386138c92442598046007418781930ba2173c52e8a1704c60962024c02303261cec18785d10b9e19b430780491cde3d04478935b2422142c93686432eaa1f4c3c596e52e8e4162131c9ff04bb0b5c13b926084b31cec12c866d0c1e198c0c689fe84b32794516873b14b21b2c12c8a410cf227fc0c6896d0cc61f4c3c38a632d4e498416495a884b310ec88489c9040f19ec647401d952a00740c0c181141906fe36a86290c4e402cabe418184ee2cfa024c60f232a19bc0c493e526ea10b496b401d952a0124011873b003a2a7455189f3144a28ec5308321030206ae5458be72329060639d8a0d15ce21c45798cb313ae116c7cb401d8e760124011838b0f96200c0d58181153a2a8c53f89f3151629849448aa315161b2c0118a61147627cc4d9894f07161cec21d89d70cfa3e5c0c180cf050e2f747d7957b039a2444235831f08960b2400e8117110a231446f85e3075e1d343544181871606042e885cf0cde44ec8428287197904b633e890c8093008c024811f0092008c0968575037e31c430785750b9e1744597937500462b8c2d387050f16081c31d86710c92293c5518a7f13e6289451d89d7028e32b419082cb11f22312103c60f0e76323c3318ea3031a5c320fad12314bd06fe5278a9d154629fc5458a61195a2b6c7d9412d825a200c4b68a0c825b173c2e88b2f26ea1cec024812d037e1f1411e81c10ce2183c72e92c90f160c2421983e70ae107063dc86bd0f6904b639d85cf0ba22cbc647812d0c1e19849ad8ea2825b173c6478023025906fe2e785d1165e4dd439d8049037e18ec338860f2c861e2c02a805303ea09d4121818d051200540468c9c837f173c2e88b2f26ea1cec024869d030607040df81830f163c9c30c87bd1aee122c2b880c506c609649cd41bf8d3a060c39d81bf048608340fa41bf8d3a06fc9308a0c83831e1c334843307ce00542b8905917ee58d2024c5d10b9e0e2c0248dcb0bae2832024c38b0f96200c02481ab95c6156c58141818f121594585937480932a54024838b0b9e060400a8bdd086608dc33341818b9e17445978049191e0e2c3e58803004601a47938e0326b647fc096c7fb149e29fc51d8a8b2296275a024c38b0092200c3e540498ba2173c0248b2f050a1a4c34d92e3160101261c58e210b9e4dd40248085240a015c25b97830ace10cc03492e9050e244411b878b152a183c9648171050e0b1c1744113ae62295a028c51514ad01261c587cb0f5e01240678dc480930e2c3e587af26ea01a4024838b1b06031c318857106320f9c11b93c880932de43498f2728a9008e09680490046171c3f090c680470124028871f025a008ca0181c10b4a478c69c81130fc60602089c1c123c60124028871f0b4a34e47699561025a553c28281130356019ca4b8fd88227070402480510e3e15d408980232be63c3c4bc41ab80a2008c0968049280606ac0e0871f23c6169469c938d09de121410341df8c2e03a20e0c50500a2044c024871f1eaa06ac5648023271906ae089805100921c7cb198b1682f701b40388d9b0c2e3d02089c0510b9e17440bd8112830309a43bd417b8092008c096940302f61c7c557417b80921f8c096954f0e3e1414131838102f61e042d2895120da115c29941138046357c028804903021414089812d0046014402494032a9e1c7c70681ab081e01a413e80a30a664d9c69c805904ba38ea0d5c5051c1a422409685372a723f8ca4c90851c3d044e0288049158e044c0c0d1e30ab21c8a0bdcd3900b209743bd4113809257cc0898365025a05ec20785d100a2008c09281ab038206020d5c12d0092008caa78d3900b252d43c3890282f7008c024805102f6478c2ac87231abd05ee0118d5f02f6008c02881879ca628320bdc0231abe1f1402495f30226) (ReplayFast.packedGroup 6 0x55243d681e50d85026e01180e1013629fc5308aa90b160ea45128a0d03663bf44f946218c86193460097552e8e05849b0856a87530ea454a4221830a08821fcd12514110c4e32197552e8d026e54a801d030e008c0708a7f14762aa4530858b0d26026c1898a251702241445585150a26024c1f98a0d07224e3439c960b0c4208f41fc82bb23d91886307866b0c410fe613b8391047a112c2e791e681370074070869306de008c53f8a3b14c22aa42c58187153a26cc4a789f3185e241447f88ab168a026c1898a25141a0e44a8c938d03a607540e784b907f11a4e3e887cd0e4a200a189c01d06261c94715463187224a6c00696fc8c4334bc32381612709173e30d89748b4b1f441c8844b06d635a49c4455b976e156c3e64567819a0e3418b456582c24d82189c0e1100600743e481872d9e0c4a070c0e11529156e1c89638884708240f842f1871a1f42070c187003a03843ec8cf70f9a2edcae940e1803a34a40708aa283e70e4497b929b2729038650683a9003a008c0c38a7f14c22a7451d8a2501c207cc4f984230642275c7d28ee709360bc49c68739238a482473e8a4f1106221c27188651a320bec63786a321290bc64f989d71f4a28ec1c887d10e260bc224dc32106e2074c87d8e7c85e3094c190894f1d322214443886f1a323a6c7ad875881c3008c5308a25147629fc4d9894f003a061c545849b13e649dc4eb82f1271a12e439c91c504c60b4407042638d961c5c0e98c6711d22c7a070c2530ab22aec0708885110e22ac7278ad91d6e025c28a40e181c2098a178c2530d960e443e8871318ce23ac47a88dd103a2c7c49882f112bd15667248b510da9126e5128a3b004629840c3801d273e275c1668a3b064229fc773894f09364e341c887d10e26045c7ac8ae706e221c443988e119e22c7c0e79414893728ec53f89b3129e12e439c844b238a293c7d98d471d5d117e38b8e6488472acc22d84d108462c720f9ca0d0c1e3cfc1d48187198a142c0f9938500ce4e320f9c2770c1e008c0c58161028a3f540f9445b830a4b1a225c1852525108e30786712e1650e40608b791ece33d220cc27514410fbe33e8d710f0a34949b04307860e28da1d4c01d030e283485d838904fe1ce4b6c80cd15ca167a1bbc00d03ed0dae30d817f25a10c4e39c96d8847b293c2018a8a840f295c55f8a7683ef58e47228011001e592cae688f70eba00620c3c01d00da008c0fb81930e760c3c8cc823d030e01c4189820702f641044dc43138046064c39d806d00e21e149ba86630cf22cba103c071004607dc0c9873b003a466411e806d061e061c0808d1516224d24119838f07020dbc88d80b72672081c33c8f410cce1e1c30d89f913f6280c33c8a0f2b6a4abc48589dd103a34b489f82c912e9081e036933900e21cec8cc823d02021f2468a8b11071e0e0459782071b2201a43c7808d12ea0c4a1a2c60f232d0cd63598f52860f28ac7d98a3284eb28547d98a1c83ef07dc54a42699f464b02131c3ad16622b6419183a8830f005430c81870cd107de00e81dba81a46620c3c50b07ce4132080c60f2425007601185cf0ba20074b1c93a900c20034722800f005a00c40ed819306ea26e400c88f704b257340808df72ab62b5465d87471212592c1f98cf10cf2061a080c5d10b9e007400793a9001a00c40ed802303260964ae68061137223dc1ba80192c7204040ff892520923c849448f1a8203076c3e985cf0ba2007400793a9001a00c4011819304b201844dc8375061e0e7c0808b3b03ee070212cc66d0c1e4f920fbc06116763c847228ba92c71040600e810083b700746af41bf8e3e40220c3cea908c504062e893d8803b007408081bf0046064c0c380270fa6599430b8737211217442e7818d1e62198c33686790f1e10cc79f9261090e558435b94bf2d3641620dfc1db0046007484481010326061c01387df037e27e44fd96a91405076e00e81010046064c0c38275004d06fe00e81010046064c0d58187004e1f4c3ef96650c2e1cdc8448a1714be28b453189c90302063412e866313ca19b41658dbf14b106ae30b867b1905061e01181930c2e1cdc2e885cf047a08e47a089b90d8e19e488f4101803a4224011811f00460074080962d0702422453f8a611552162c506818d1a6650f413b948f15d9040654a801d0e6e17442e78617020228340ed818d03ee198a080c01d0202200c0c34101954600748448a25147629fc30b87370b9e2834729818d071e24b497f8101151606fc4eb8253035627cc1908f82837f007439b838f211228940118a6114fe49f40df89f3112a0c84af641bf8c2e320c0c192c70cfa2a2c6898a4e8357523c6974181804627fa080c6ef232a0c1c219401d8046007408081930fbe4152080c101152904b61e883d724160d5c10c80f506d50406011801d20e21cec65c810113662a745518a7f261a2aa4366858b0f4224144848d47115633c428a8cad093a178452780df025a275c02481aa825b41c465c838106ed0126abe8c5e803b173c011801d0e5a01240c996650fb619cc11e8233175e199c636844f1805044e4038339104504060118a6080932a5400e80490cd61cb43078be70cc501260c0801d0092500c5919085141a06341c794c68093008c00e85cf00920404506838f004a243a080c38b004a2984bb88a7f0b16)) (q (ReplayFast.packedGroup 6 0x32e04d80230326079c33c81f70f86032c3c2936115ca077401194ed0046026c18781dd01024ef43ed89fb01961e240fb87c30326079c33c801d13fe09cc50181271caa1e448728a0f29b6241448488ab19e2144c1f9822884e7008c04d830f03ba1f6c04093bd053d049e0378127021a015407b8d5a819707dc3e181e703ba026c3ed80810046064c00e8f951fae09cca7680ca84e701bc13982b72302446a15bc42d262a438a139d2ad252a10b487140cb81361f6c00e802303ba3e540fb81e701024ef4037830f032609cc88d80cb0f66019c3c5827b053f4d245078c7f11564f4a139c7130fb610b430c83f108d61ddc070c90711c203820fbc09b0046064c0f386790fb602049de806f03ba0c3c00e87d103ee0fbc1b78391020e1e143c4850b0a1a198cb3a8a0b04e615d4a8094c51ab601549a59127056d09ce4ff867904e600dc60e8a0f0f22536c48288ab0a2614541f9809308d20acc9a584fe84e72b4444189f929fa27720f3c1dd01361f6c040806f0046064c14f87c303ce1e24285850d00ce10cc28182728a63365c5314503831632943c782be84e71c4c9a4952083cf0a7c3e1809b0fb602049de806f03ba008c1878193030e00747ca853104e615d42b68f3303ce0dde1f3843284e7008c0ee801d1f2a026c04093bd00de0c3c0c9818706ee079c88d85730ada11ec8da85c283cf1c1c06580c117062b943d9836500ce0fc40f3805904e619ec562931486ef026c04093bd0e26008c0ee830f26920ddc5fe81930cbe452416282dd181e140c63045318046026c3ed81dd26920a7c23bc7132a410dde53181f594be07d48e0429f81361f6c04093bd00de07740118193003a1f441b7839103ee1e143c4850b0a1a466c21986690cc259d43c78c1d1a0907de3e8839100de008c0c98d7b1355020604081f70136008c1878193030e00745db87c906ea004400787130cb20ddc3c286791e8102060fb81dd0136008c1878193030e00743ef87db0f860e4c040867901d247a43c28acf1f2a3f5c9bf40818046026c187818703ee1f7c1c987c303260a7c3c287890a161434040806b03164c8c968429f8046026c187818703ee1f7c1c987c30fb607740c9801d1f2a0a7c23b85750ad616949e692f688ef077404d87db26921f7c011830f08ee298c52f81f50a62470223bc0230136064c0c381dd003a3e5414f87db1fae0c3c0fb87df07261f0c3298ca70b4a1964a0584d500d611dc2b091890b851966006911b0cb241322d2c70700460c3c2b6856b267219640358477018a01642d294f106ca09ca2d2c023061e064c33d85a484e709cc4a34659801a079c24546538046026c18781dd0fb6194c0c98187003a3e5414f81f70fbe0e4c1b78433132a1324a059339209a15ac00990232396248435982dd0cb2318477e89ea8d67026c01181930586197479f4659a6920b743fd8dab18c1194e5118a1d144e32ec50a4531a69224cc4cb8a5714c629745168a5f14b22904a6d8715120e2db45878d19210e100408a96c883ef026c011830f0326061c00e87cd0fa21f6c3898739163a0ddc0068011001e456433c911904d219620eec0230136064c00e87d31a2a1f345db872f03ee041c0ee866d0c1e3974ac6943921b62e620eec1f70ca6008c04d8193003a345439787d3176e1f3469481dd0f12142c2868067006a14c42d386b728e213fc87186b28d6f2b8c1af96ea8d67008c04d8193003a1f4c3e681f707224ef40ee850d0a16019c3298035285d077600e809b0fa61f340fb810707224ef43298023032634543978713176e34a418781871afe4feca0b85730aea2b8c2358fa306be1edc36481dd2d56438a0eec1dd17fa280c2a187950cf6281474a86a511be22ac65789fc83bb297452f8a5903ea077488041f78ca6008c04d8193003a345439787130fa62edc694830f030e0034030800f22b209640fb867904d2199432cc7852099194e011809b0326007468a872f0fa62edc3e68659163a194c0838795132a142c21984490d6610ac57194388d67008c04d830f003a417c3e987cd032634543978b1d0722041c4ca8bb70a1610cc4ff836f0e2634a44fc8335140514c63da87b90a624cfa19ac9fb14165c447ac89dd2d5627046338d3112610be663389c285e31bf43be411f8c1e19ac33040e1941228148808a0a8137061c00e80230136038453f811f1b361cbc30b87c90d6e12146e7960d0d661b1c55189ad0cd210bc52782f124be2832178c4850d8e07341b78a2500462984b1682f1066a1eb451d8d1313e63bd444a8321016e0be235bc09b01c20074011811f030e0ea450642f185e22a2a359c4850c2e2c6cb068e07135a198a351c13b031d0cd639a962d090a1f449d887c927fa502c03786a30f0a0cd456485730d861ec499c89a105651a8e242873500de58343638f3f15c62684349d2151de90ea66cd872f0c2e0e4404042f18dde579431d967c81c3026c0c3801d01c20bc41c490c12ea65b62178c0e1013600741788735090a353459093852a4a15cc3c380cf0e410bc6178838d030e4112178c0e1003a026cba981872de5038604d8187003a03841c4827f218236dc97a96d915c611fc066856e81c3026c0708735030e537400e81870f9a4114ba880cd1b3a019c28695492dfe564a070c01d05e2026c0c387c9208a121459093852712) (ReplayFast.packedGroup 6 0x5848db84a700b10606b0a927e81c3075c35540cb803a284204dca652d0e2a3a011c23d14c100760c080cb003a171c3ee87c90e26008c0c98b7d03b61654187915717f624f4070809b2b720adc0f9855b04e60cd46e591b316261b343c2866504b245e433c82f88303032c00e85c70fba1f24011819316fa076c8ab830f277a302c19a8dcb001a003c12c87850f12199482486792ede0b8489e40e18046032c0c9801d0fba2df42e381db0b2a0c3c8ab8bfb127a407411d81e704760074065893d00460c3c2e387dd0326076c1c9901d0452061c3e4871316fa455c5fd859526920604070850b0a1a1e542a08ab513f60be450540e1803a008c065830f0b8e064c8ab893d0fba076c80e82290f921c4c2ca85730ada11ac2ba80e129b508ee00e80cb0046171c0c985951416008c00e80cb0326455c18785c717f616543ee87c90e2624f40ed8393203a08a40c3867b0cda08ec9a4867913f60be68979279120a274c4e789c71a8e3eca11dc53114bd061e065801d0b8e1f743e487130046064c5be8595061e455c5fd8a171442288c36683a903ce032c0118193061e00742e385950fba1f243898a1722ae288451186cd07522df40c3850b0a1a1e542a08275156a2e8c4759646830f008c065830f003a171c3ee87c9143a064c2ca8713142e455c5108a230d9a0ea450994610ae623ac23582f904762e7c19b81868753288c33d866d0cf2591c7c482748453007406585c70046064c187915717f6283a0f3c8610c1e1934a1c85410ae6166c9c5850b08425d52065ca9501960ea423b8a25003a1cd4a778aa90b8e01c43e487e5147611fc485881d0fa201bc1c987e115460dbc30b81e708b658344eb938b1cfa08a44f943a9803a032c2e38a0d07522a522b3c6ed1bde1dea2b0c21304320f52281c1690c8911fe8978b810d9215d46ea8785159111de2428735003a171c5909385289615ccab0958e88971cdcb1943a99b360e3c1d4434d8ce23ff2065c0cb069a2df454a434d952a2a7400e87d715521f8455186cd00461f9451d80cb14c2171c39c87d106de28341c48a25064e44bc482890b1a8e207423b87390896116c1a6447793ae0fbe129953480931b3436a80490c4d07de68c84d718dd032e065938d03ee026c50641f7803a1f5c3f080cb0b8e07dc3a0965083ef00743f28a3b0fae2aa454e87e115461b3401181f7144a44bc4838d19120a21bc1938a6101964e342e38a0d2bae1c4c1f78c6713ad0fbe1c8927d15ce27ca0fbca9d003a1f5c55487e115461b34065938d0b8e03341c681f7120e23843e88a0d0e264ac4353434d95163ecc5274335803a171c008800f0cb10ade00e85c72c3e026c0ff429f87121f32139c011001a003c47b422980de00742e3860f19a634bc13b8f3f270a05849e6869283ef033400e85c71b5e2b5418f85750ace1e242b641dda6922a3461d8a5083b71cec3e44187a836277a065ca95003a171c0ed409b8ba23582040c72d2b750076011801d030e026c0c980810e5e032c73781f7075207720fbc023032610bc11441dd8046026c0c980810c2e1cbc065866d0cc600743e487df03ba0c3c0c381f7031e04ec09986c118021b241f98273145a28c451e8a1321962f0497c42738136032c01181930cda0204397830f0c2e198c0c381f7031e04cc60083f302761b0436481dd13fe283c98289ff0a2622ac4828fca83ef008c04d819301021cbc065830f003a366c9fe81870f921f7c1c986170cda198c0ee817f00ce4e4c9b08d0d204626b436086c9141e4f4c45589052c2d032e011809b061e061c00e81930102366c39787c90fbe07742ca81e7072640749fe836f0c2e032c33c866303ee4cfc2b695a108fe1e24286813b02661b0438880530432449c18789fb141e53ac1a68a0e83ef408cb5e89ad0d81079e30b8d9b07520e442428dcf2bee4d7a065c1dd0046026c00e819301021cbc3e487df061e366c9fe836f0c2e16540c381e7086626e4330867b0f1e4e5c8ad8013026627fc60e8c6113f6280c2c5834c8103008c04d8193010219b400e85950c1e061c065829f1e7e238c39c827303ee0e445729360853f008c0ee94ed0046026c0c981dd003a1654a93801d0136008c0c981870102032c0f38273277a27ec011809b0326077400e8595010219b4065818703ce09cc0fb87890c1e4d8415b829f0e264ef418789ff141e1e844828907121621bc68c881d13f20c9c19a8621141637f465f83f30e8d0cd650583271406248c50489c113ba0b2c1298e9b09363b9c7ad8756856f183c0bf815b08a619140a284b3041a1c3214fc01d0136008c0c98595030e0204065827303ee143428581dd0cda193430787d102024cfcb3a90232e8e1912139c60f0cda03a458e82588197020400e809b0046064c2ca80cb0453008c0c9860f0cda0dcc96881e7164a3cfcb3a40cb8046026c0c980810c1e19b40c380cb03ee142c2868ff283ef008c04d819303ba0204336864d0c1e00742b5857320465d1c0608bbd00b1079e011830f03262df43ef8cd2819700449ab4081813602049de81dd00460c3c0c9801d01961f343e4836f0722079c392934913f6280c505871313fe07dc50795b5120e346419a82f883ef19e43cb82c913f62e7c77489f883cf008c04d8193003a032c3e4872503ba4d2404087cd072211da093c67b173d))) (q (q (ReplayFast.packedGroup 6 0xb0c393818b005e10c47014b1d8fda2c4e13b931496130a743f682d718ea1fec1878c290ce6089cb578673053a15d43f682d704ee31d43fd830f044e3954a9647ed8aea0a743f68a11141e2c245014b0d96224a041c684c50ba52c2600e92d8960718641ef90368fdb1f9c912455f84f21f9c868834f0f6e2f2ca1380f10abd0a763f686730fe650445cf8b03002e186481b83e7053a1c74331818f07621b1a14ec4ab0fe619cca0887950a8214f4507829d044e27fc50289fd15b62c242018c35063e4444a65429d960619cc3f99411173e005c30c903708620f9c3cb87950a7a15042558227028e0a9414e82a902da560410b877b0f061ca438e83cb0bf21eec5869353141e27fc50289fd223a2802586cb09161727ec8878a0e960719cc3f987950a822e7c1138abf16062c2c30d9170961719cc25587f328222e7c11387950a822afc5818b0d0e4a1e5c154829d054a349c0a38eb90a7a05b481b80572b02085c3c296450f061fb41e585f90ad62c5c58589ff1626287450a8a27080635242c08a18962f0c6c18a810721152c3633086670c36063c7258231042e1dea55fc43324ca01c455f4b038ce61fcc5cf941116062c3458b8a10931b2b244c64b178ce61c946cc818f0ccd2c363f686730fe650445cf8b03206e1e1c75c87950a7a1504255822716160c7c1598093161a2c4e4fd8327141d2c3650e8a15142e289c51086d319292c2e25586730fe61e542a0853d1d725044584c9ff140a28244fe8a0f15b6100c8fa4b038ce61fcca08861b0cc22bbe3928a1095b738dc5074ad19c362ab2564ca6914e61b4c5364517a132145c562ca5108062a324c6ca6914aa325452144ab931a047c392867309561694879498d931a183c33984ab02c2191c13d96df1646005c1138795089249942198abf8e4e4a024c6c4ab0ce643cc16b8ac88957183c33984ab002a26343f98ac515a22f7c55f88e30a852afe4c687f309561d7c55f4ad1931a2b263ed8a10958b26343ed860f0ce65b8462e85c300b12636255860f0ce650445cf8797131a0f7c1f48c01053a1e2a55aca3d0b0228b2255c60f0ce6446413e96df095650443ca898d156a14fc2a08ac4956b49942198ab5031e4b42562c6730c1e446413e96df095650444c687950a86113c55a818f17d2284255ac42918052636307901f023d12ae3078673223209f4b6f96e10fe637c4562870900b2190c20d84ab2c762ad4393872908662632562c7f30fce19cc307911904fa1e2c28687db2dbe089c568811f0cca2b145648729031e5ba45c1836f155a28fc53a8aef13b52b463f987e70ce6183c88c8df104fa1e2c28687db011e022c1138adb15a2197c58185a505612c0e2dc860f024a03fc152914f0a8603a40c68a1095b71fcc3f386730c1e446413e878b0a1a1f6cb6f8623044e0a2c037806d08662b6c0c78bdf2dd22e0c224836f155a28fc5418a7524b62bbe51482d124e92b6e3ed937c95a3198c968872900192b2608f872704b12b1e19387a69323264405a4abf8e3a183c339864327ea1ca47fe83df0cca063c55f8bde958b047c3928a82957f2bbc2088542956b198c3be8429031d2abe62993a31b4d26ae8018ed9062d22fe14288be9333529c02c4995943628546568a2292f322ac532843b0136313a4a8c7b90dee35ca4a3cdc300b124f61298871124b2dfc668490f8a7a4ada486c16900b11da629a84690f0a14243b488e31fb9240e20e853f1e8e14e43c280930c8e051c14c48f782a61b7463948f190de2b9c53248e98b020f12427c4ad0f0a3d1a417c7f5173520662be90168ff736b45398a810aee298a3dfc577199d1ec63db87b506a235ca3bbd0db24691d3633d87968e47024c4ba4721aeae122a387c1c9038e09940b846fd8c1e2f0c559837d16251b56216841108c51af602c8b791b0d139e27a84e70e4e12cc3be46bb94c629cc2bb85e08ba7174c00e85d48d6f12d42dd46b3803a2aaa12fc18304be0722273c42f09ce118a349c3572596016232cc01d0ba61f3a329c60f0cde190a310ca8f14ca026c61a45d1898e134c30545c38b8e170c2e88a108bb7141c28488fa8ba3029416b8bdf27820abc31f80fd0a71170e2e385d1147e029402a853d1506045c508963d05ae276c15785c305a23bc487a8a75155a28a42bd85e1119a20745f18d2c8b87171c2ed947b0c7614f454185d10f2e1ffc2e18a988bb751ec05280551de63bc43c882ae8ba30b8471c85c784ee28422e1c67f014a183c2e186430c8a105c0b0925711f6142450882d7055e03bc04845c3903228fc08b867f014a1b2437c8aad0b861904a3d8a750af6178450888c305ae09dc5b682af063e1e9a2e1c0551802105c92b90f10b4b0b5c508459b86b21fac3db45318fd21edc3da847f8b623bc223bc3a92106064a1d4c2dd14210e4e34882e31ef10cd64fb8a29066a28fc190819314ca5a445d3888318ea284451f82cd022e2a9c76a83af06de094c162818513b50cd63f594371ab2064c532922f16ee176a17cc279055e43dc052821700b10ade307866d25a2040211ec1410f0e326436084a90d8d08ee19b839f05162144a73801d143108a616683370b0241fa0f9ca1922ce279a0f3d16713b9076e09e87890f0e4b4433187330d5e3ccc00741d7803a1b1c0a08e27235a01c40369218830f1844766864902d2) (ReplayFast.packedGroup 6 0x1b1a663d1e32b3932e63438ade995f138c2bd91c08f6307fc2e58e3c86a71ec45bc85b306a61ee263ac8990881315e3fb879c8bff1a144b3841d051e439423485ff1e8e14e43c28c56911b191432181a90a4e12c44464c598c221bbc3da8643187312c45cc4b0193a60b745044977872207fa488c7b90b66360234cc28b06420a4434c95592685205e5178fa113951a66b418a588a1f4ec43e584d30f990e6e06b9492841b0b845aa41c985ae0aba066ccb90fd21f4c0f080cd04f20d3c63a8a8314ea045c0e48a650aee178450888c505ae22ac40b41c9814607220f0c0cd002a004c65c87d30fd6055c2828ccb15ea3ebca9c8dc71d7d067612982d10339033665c87d304f20d3c06681e1041a0ab41578afb0636349c5088b3b030a2a62106ccb90fa616920f0c20d03c233f438286ef069e09e4066830f15f61a6400b850f160108361a7827919721f4c0e4c5a5055d03360f08cfd19720d3c0668b790e06029417c909f0f22190429c40cd819a078467e8cb90fce09e41a7820d03920e6c488897700b21c2c05281ed124125de65c84b3095e521c61c803712ee1e3c2344911997233f43f387d312221c2c25994870a5e30e43c2850712ee1e3c73a8a9892232b2c37a80a522a90e6e13c834f046e04ec6da8921014a2b2a0e4ccb90fce1fac4888279069e1e443c6853f055a0be401c81351a4e1bd40f882370391083665c80cd03c233f43f387d30fd61fa413c834f22060c6c083820d055e0be480886f5095212cc282856b290e4dbc2ea878d07364bec2678e012dfa380c54c4945952629e441f8a48841b09e418d810705ae43943c78791162e0e6c977807128ea08243c285070a0a198c88990111d6214e2104c52f0a6612cc39e40cd83c233f465c87e70fa61fac3f48279069e015c029820d0e0a4a3417c91030636316401b82d70f1e1e440668505290e0e6c3c58cff00e23c9c3fe41e199721f4c13c834f0f5a332c4a28cc71af208240f082ad056632bc16b85230f1618645034cc798c604d41048caf198e03ec65f82af0c261e3c8968642998f32bc0548059055e2484258878f23c132e61a787b9198e32e400e8ccb8b46055a663c34f0f6e1ee425a898904f2004c65f8d8100b23ffc04391da997f014c07d892099730d3c3db87b9096a262413c8945041a35e402c8c6301f604d44904caf80d601a4033800c98b309e41a78c5898ff138c7474c758fd631c63e98a3e92ef09e41a782ad055e25dc69380a518b3483c8814c3984f20d3c17191d5294e0abc17c80a3014a1bd47ff80d300da041c0f89102933b3904b9a498984f20d3c3db87b9101e2de438280f1284e058434c49559cea0fa4332495194123ecc50249398dba367a45dccd11dc23b2245ac35f0f6d22ce52386cb1495220624e851290fb1bbc3088f4284e72de438286ef06a63682008c0110f6107fe006938c80c32b2c3de40318aee3aca00cc78918e100464108950801b4a0c0168e450fba006429e854100c20a2c006898911021d32006c00f001a0044018976f04b22622030cc751e4100660168e450fba0044007800d003222d444087988033262443e81ff0022003c006803104b222ec03089b904e631fc00c89392db22cec459939f1e4121f6030928319324112016cc7f001e00440068031005a17642e9887d2c964a0c4c486792e6a25540ff967b20892556941801d133a003c008800d10fa592c29f89550aee0184667893916763c8243ec989001e00340088c7f005a21f445a867b18724124b96888185ba411243ec00f001a004463f80190062096445d84e30bb2174c440887d00c24a0c00e89b9133a09cc365914b03fe1f7cba788b3195e22dc46288ed1e723a943a88bfb08be3162657c00f001a004463f80191a8e32ccae78f20993b2b648274c9985b6323e1bf82c496b71a345ad482f8a7e20ba63fd28306ea262263ad72f208931c61bc831698db44842d68219123931962d6853298c31be464f4c5d80a607948e14c5b8fde375a61dc2e303793076532858b1559305613b91ce98172b1428944fb98da13ec9404c059b061ada5fdc6d11f312fde2d281bc974b100c2718ba51f652f9e8de866497bb12c415994270a5a16ea305c6030c162f0607b8120977b0b746f34bb38fee1504b504ba9a1b603f430e864909620f8462d80589737141c20b853721b619225c6c01d140228bc5378a6d0e3e42925bec99b003a26ea06ec11501ba0eba5a9c53d1f8100be0de82d7053a00bc50144fb89f6015c1364b0d986629b2017c1bd05ae19cc11389fb037a0b8c16b802f053a19cc11381170bc2230c5b68b81142227e43ed87251b322c343e54b5180a616fa597c30f14e92c86b1f8a36963b28cc48093f6837b30a414e8a830ce6089c6148a3f185228440178c2918ea2ab40de8cb69353062c16141bd84ee0a747ce89a90a8612ac614802f118a230c4558b6d17022a3c5328a291866145455080930c2e1c745d981bd27824c54a3349a993522c4e6148a1093532c4c614829d150619cc1138c29147e00bc6148971142209dc4ed8a5305a2045c01985e1118a20f44d4967901692c2647287ed2eae46123f6c61b0f663c9c03591e8805f1fb416b84ab16122c744bb8b210f6609dc161818b005e2c96283878a964738d45564b218fda0b5c2558b09163a25dc33982772e5e)) (q (ReplayFast.packedGroup 6 0x1b7cab38aa69cf7176425086c90f3e14444dd895715422b4436d8dc30b2e03645924e658aea1e7c59185250f3e399479e8a109ccb1b240428ad125be107c6e1873c91c7238c4ad8a8291c7176428887eb11c6572c54c4e559e262842471c7eb0d0a3a02268c013194a238c26887429c9b1fa43da4e499f9a1e82722c67d05ba1e5c3cd8e418a821ffa1fdc80907f62b6271ec279063538ee3c286c1099a1b1271cc6c10d8e12a42444e2b89921b1a621c3371885387e3c290f5054e14cc2588534928f480c3f385b521a123ee2978f01083e3b344a388fa9c33425451f4e1185ae307c66280cd29e25abc73d4e0b93b627dc0668a290a22176450882d704ee380460f878b198a53c430c86172d5e2bec88d8b831c0f01bc03883989c0328fc129811714ea178446188cd10f220742a7895f05e624c26fec25318de1b2445d4df78aee29d219ac33514ca37be91f8a10866b0ea43488def066a433c51f4def9bb62a6219ac511073e0cd40c986911bc629d454185770a2250926f1c7e921710cd6288874d0fd22a0c6ed94250aee29d40ab83349bb749dc508447fa35211fc4884dd7882622d2310caa7151e2a84365862080d714c4b3d905d0f9a5a1439a84c71b06406c82590db0b6201aa6e7c36f1bc5364618785b91b9e1f4c6c880cd0aea50926eac4a72345373e18785b91b565cdc5018dcf061e15d42dc80cd1b2236acb9b8dd49b9f0c3c2dc8dab2e6e27fa6d5cdab14060b743a68a789b5736ac6c8830f0b7203342ba8dd71b9e19ec7434dd7a20a37564fd8ccf13b9373e6d5830f14d62a4c5248a0709c63a3cb908a8495e32bc48294dcd850a371e454888a9b8b360c3db4db793ce28bc6678a669b57296ca8d874c9b4323bc2ee4d9793e227a44f08ff113c5364618785b90fd636a425a8349268a494a6c3d20b0fd65bd26bdc53d164a14cc7808d718142019a6b4cd4515ea019a672d0f304ee42cc3078c010c8a12cc8784c41aafe048a5b2c50b16c92fc60f6955c95af15ec7e68d9e84e309c40368ad6978f142428380670f0a1074229424383fe06240f4873304852e1630d81891c5e198a592c5ab24e12696322864302d2107c02c49999ae6180c8d487b5095e1c2a49fc21702d91fc66be93e481d719c407546938f123eaa32fc6170e5e33bc4dc43f18c2e01c43988ce48233185c25491a302310f3e4778756873b1f7c50842f9a04224fa16fc661035a19a2151c6612c4a5e9a0e1c66325a21d0a0c1c50d0a16019a096ca010aee280a075c60f239d01ae6c184130e1501a63c3827b04fa51fa023c2df008e01ac25984b5025a03ac1ac8069055905663f58b6881d7011c03584b3096a04b446a82df01d6005c0bf81590c3605140c187070d6246743c5923b1419060e33b826b038504b605185090a6d03ae075804700d612cc25480670c32141c7c383f105f210c41558039025a283416f867b2cc22da2096cb4324f903ae02382df055e0ab4051806982b2019c30c8b2480cf019c034406b85be38e41ab8998808f0b7c3c3827b04fa0e7488c804700d604b420b84b3202a1a4c15180ea825b01ac1ce804704fa09ec3c391190f120b7c46a870704d604b425484b51f0e14dc151975a825b01ac1ce804711aa1c1c135901504fa09ec3c391190f120b7c1ab805904ce00e42168f870cc249b43af812c80d70e74023827d04f61e1c88c878905be2dbc867806b11aa0f3c385821703050f3e3c48787095212d47c383ce83071c2c13281cb038600e40c1842d1f0e1984bab8743003a1232035c2df082e12cc6c1870b042e03aa034c06b00d207fa1e7c78917b21fc4620439d8cf64f12096c3d9020604b2039c7a11559011e02382a304f61e240528acb0146185c16f911901d601cc02c8265039600e42168f8702331abc33040eb8966103c02c8039178d01ce30b8c830f12015c254902707e23e1c32f8039038d011e30b80730232320c02391d101d50be616f82af2832436c259853682331e2428485072982056488c40eb85be47247dd94190e221c74813404780e60b7c8e486170dde2b2c02386f51af22fc415a95fd05f21e2413e8b4f134214dc20783df134a199439881a71b96046407f8107079d01ce16f91c900e603ac5c28e931596011c37a8d7926e60ad407f82f903760f3c083839c970b01cc338867705be472430b969b0e222e1425987310a6e07fc6f887890a0e53040ac806680e719c433e867705be472430b80710e66060c6b4969b0e2212cc29b850700e535a68e486170dea35e45f887890cd23f0c29b40eb8cee19f433d86711ad20b7c0ff8731170a2b2c02383c117e203acafe80b304fa2d3c2418e26970b19c433b82df2392185cb4d8711204e12cca60853702b214242838b849ad30b7c8e4811d02322b2c349969b096635862a485389abf1c7430b86eb0efa128c35f4d5b818215c26aac1850cee34d26a6ca610b0229c26a4c7290e4e07fa69fd34927a207cc2bd8b4c9a7710bc7124d358c2e3f7a696c7df0085349653789f114fa2a9408b857b1e2e30ba68fd14d1a271e6c9208e409a1f1f9482a4d059f1a15ac79985d3218a12cc9af4cffa9324bc42b84cf78a763c1a5e0cbc10c051eee15387ba959f0e3c1c88acf03fd33be4d686c699ab212c47f4cd3803a334c36086bf235a015c8d14cd3803a1bc437991a3235a) (ReplayFast.packedGroup 6 0x441c0688bcb0f7203d41ae83b70796359458843cb9d520f2c6b34025804a3aa486943b78fce143c256413981a21c0437481b90fce2ffc6bc81390ec612343e587c907861e5c1db82330ba609b46c891070a1d12363f3848d220e2842246ca9901a21c0409c8763179603ec07887e71cbe20dc13684290f0a1e1c30c848c82731f9c3cb813905ba284406886e90e0206e45ff81390fce1e5c16e85f9095b1ca41e18725140d0f0e3e5810b0f9104e609c87e70f2e06e406886e90e022ffc1e184ad0bf21ab4394c1ff0ba61cb458846ad8e021ba45e580f701e22b8c86d85750d921ab41738bbf07221f2c3898943134e29ac5488a1f2642394443546ad87060f522fccdd315fd12b654c83c381a21ba438087e70f2e0f0c09c87951af206e45ff85750a8612b42c9c0810e4a34a45fa81ff02161f2a256c2c908ae2a3a246c0910fd9115e5328deb13ed0f0e09c87e70f2e1e540688bcb01ee1c046bc81b90dd22ffc86d82e707aa150c5778781089e3894333861b258504e63f387950f2e03443808d7915c606e43748bff21b62f2c37f822705ae03346b68a110a1e150c09c848d0f0e1e2413d827d00ce281c5818f868273509c65f81391df1034606887e70f6a1edc07e87970f2a0f0c02c8ef116b2480c10887830bf217f429f844f1d120ccc3328457095a1e2c9b08035194a0b9a256c2b9027a0a2222bc01d1e7e2842068c7e70f6a1edc07e87850f2a0f0c02c8ef1240608443c1877b1ba217e42fe853f0d5a113c74483331d72352439487b31e6e03421e1c7e70f2e03f402b85930b6216d425683c32e7636446b6836283731f9c33f86f908ae1e5c3da87b701fa08441e18059096212b46b181b92e7530e661c87b488af1be433f87e70f061e543da87b70bf2164c07e85fd00b2115c10a8d629f3f08fc118877a9f3b1f7c4c24f9998e623b27cbc9d5138e273c4e489cb13b2274c20192d29f2b473402a80f723053e2e03696fa8df71a0437d432581020c927c1c9d30da6273a7a9c63d0f950c965f994571ea50c8e1b8832306492f9e5f386609ef3206c7f84f6f995a23bc84a4f579eb6177235bc7b90d6e1eda6e2c3611b893d56754806a9ea7172c0ff4f4b8876150a765d1a91222436c2984ba99d962ea26e3c13d1b8d3d0e09380390a861fdc760c60f05c6059c1a681cb0426059c7604f3b802e1854b094f29822e28aa792c41500b13c8e08585d29e431a1c5cf4f1b85c248ba6ffd411141503ce1ac8bcb0e021dc40798dfe9d131ed474487b69e1f18540b54f07841e09b2681c60f1a053c06136877c9deb3bd41af836116f23c0277ac7d71de93c066b9891c97bb2f743de4989803a1f5c2dd418793121bbc8d4880f000e03f40c34ef58f6e1ee43828d72813f027c0334ef38e0a140a775c44725e5156e4ff896d0ab63aa62e58ea89dd322a4b9e4ee78fa63b963e687cb2c4618f626985d2874b0b5ca088531074a458c31e86969dc319fca084ed98fba1e5276ac6d5085a13fc2638e6e9cff18443738e7e9da70f4c1ec823304dd2ea630886ef101e1ed407e8059042a2ea47b64c6b99e231aa765c6f50f6a2c1c43ec4b110f93ade34286bc9d5317340ff4e838cda5d623b5c76b1dca493c16e8aaa8ed72aac33b81850c32198c332842d220e0b743b58039183539ce00b861b1ce9341e29e8b3884031a347399737220e48fc16e8aad0fea1fcc01c8a3f15060cdc08b8201151e2a646aa8c1b1542091463b85dba1520eba100d1070fe61fd451f97370d1a0b7491f80392e7e39cc1008fe5153108065418117155a0cdc91f8a5302b6176c2c8858f0401176e6768a828403176c5418117155a0cdc4dd89570aea38d47418873174e21bc6788883120a3c446f083af06de088c6838a2922ce201c10088229a0f09fc68390cd10ae49549f44e83828e141459982991452024c59e86398c7214da739c2cd1556284451f87f5220d2f6e5568a8314ea2c8c6cf88fb99d632b22cbcbdb1d5e294c51486230d3e3a0c4ed85970d925a4c3738ecd0de62ab45538df3065a459c1f9890510de225c47d85330b563d2c54148fb81260b3c14945979d0618441458643083e165c5568ea90b463dc47398f288b2f28a419686110c8a051c74189db17b60b3c148800b10de15d448285330f46165c029915311f539963f987f7154e21b451f45978c221914321828b02d639942cb8ea89d5f14fc81a4bdb8c22176c5ed815b0c8e1474741cbbd14212f6e51485050c220a2c4ed8bdb155a0cb475486c91d06191c0a38eaf120a21bc16782909d5f1e8c5564e838dce2a9c36489db0a0a176c28e87950f363a0c3fb8a3f215e1c4c9148a989d53184432186452c12257471184cd0d812f6e30886ef24ba190cb04895d1c4613345ed4e9585161a7c54783a91d2a14142ed8ea91d4a5a4c5564ea585163a5428285db1d520b2441b8ea49d5307b430886431c76388c4de4ea5947e0cdc36486e71d9a2a9c560890b103a0c441b7851b01de367274ac6111e76215c75182871d0f105c0334e838e921e543cf88370ffd39ee3cd87990d161ffa04ec09d01692d7696886651cea4d6cbb2459780264da429585250a961b240428e7b0aea165c54786dd154e559c8cf8f328b2f14ac292854b0d92021473d85d90942004c2ba85111376255c20f88fb0e7a03645ae85970b92)))) (q (q (q (ReplayFast.packedGroup 6 0xdae0c9866d0fd201347f943438cda0a8c1a14035804a029c0c9866d003a00d41a1d3610ae23ccc2b580ef1afa39743f485d2806b19b400b862502b60dac0bf803508a64674226874308520712054c025014e064c0f0801d02ae02a40e087e90686360c3de80ef0ade15c4285936f00ce35d4bd64343803a029c0ab8025015207043f481930546078482c878b0542142c0338a1115ca4cfc1cc42a38c32186c03340a983c200940538193003a055c35c80a920b20a8c1a184128d7301546c1954c8827019c28587aa8547029c00e81570546232c2e285c92e5e2842151c0a70326007415142ab8a02388403794d085430074036936f29a1078601280a7032600740ab82a10f7a2fe40f0813d00aa11ec6bb80a900ce01a4155834385c62ac2155c025003a029c0c981e1027a0a8472687bd02ae2fe46bb82a39c2228420f0c2a10f6a1e3c01280a7032619b433d8679003a0784aa6847b00ce01a44458c1f14210a8601280a703260074254813d0cf219ec336870b1b0608643dc878f08260786053801d2f5104f609e88e50fda1c8209ec4cd0e8659140368f2724d9029e012801d0a0a168c0f08d590fd204f4a43906f0f1a14fca4c82a10f7a029c5bc8705014a0284a09936f25f62c2454c40a78b4614140f0813d20de526415087bd095200941558f2d0546029a155c025027a07842d182a10f7a1414837949909521c2c10b801d192e2842150c13d290e168c28281e120de52646ac878d0fd6009400e87af050e192c15595392a9a0a8423d806711162a62155c5a30a0a526479680a71aee0a8e80795c4850f03e410a82ab06c504f60f08d590b460074a7192df1ee21e3429f8287027a2a62143c1e129c63dc429f85a325be14140128f8d1e6615ac35c85a30a0a0784a718f710a7e3e342b58d590fd23ccc2e987eb003a381c3c8878d1afa1e1c16080ca827b168c2828417083e183c73a8cf50f1604f40628b4e814f029c7e3963483c307842d185052b2a00741a187e90b461414012878d1532493414380670c321e2c15183df27424e1c79987f08547019c30c8505003a41bc15183e719fd0a1e282801d019e0a1c57a900f26de17548c8859e86870074665830f0f72480c1a18e90997f0e24500430d861a1f32139cc870fa603343368ca50c1e3ba4bb08ea304fe25b41c4827318710c2612986cb061232ca643c7d3190e36a41bc84b51b0d32969008d790e0a4352611c27f07120a7c3e584d32c46475a1a9c7e906a530165538aad14a632ec54748f7958623dc4824bf596ee5ea25e0c6870c492e866d69135185d2dbeb6a8a3e960733542a74aebab12296a4a3c1732e124ee22e8ca6f13e23c7451144c78ba2131c5e04121824222ee08191cc8fcf1e2498a41118222160c575883a8f6702646178905115614523c1c771155a299437f92ed29ce241443789ed066e2b9a3b8c771059e3b423b8c9e105a226fa090d1cd1f2a04823b1cc3d14591ca65528a3d15023fc452846ff945a27847f58a2e8d3307046028aee8c6b37dc532459389c6094c84a88ed10aa225c45d448d946a29ac5498a5b14f2292424685770b25189630a92ce8b272f847f8455f94de00c44f8448d94d629e495289ec887f11bc8fe42478c2e009c39788d30216174c2878bef099e329a0dcc0250a7a18d43cc40f3804a03cc31a90d681e728d41668321152610ec53c84e3128a231446388cd10de225c68c881d0522399c1b787cb0e261d44068c625087d00960128b6f01e603443398a5a804b03cc0688673004a123452d402581a219cc50f80f301a219cc52d872901a219cc53587b30abe1f9c2c980d10ce61a340dc8a99010200944f68a8513a228d4a7c8a790066054c438886b15e62dfc44c884b0c56334445e8f390802091c9fc4025a0a225dc012455f8fce488a079c55f01e61bfc28880d10d161a3434c455f8dfe1d8a079c0d10abe1a340dc87e705c20d6407987b68dff157c16d80d10fce1bfc3db87b50f0616c45ac46ff8dfe1dc45ac8ba107b11e0e288855f0fce2cd49ed80d08abf164c3c180d10fce02042af876515fe25da2afc7830fce02042af87b30a22034434586730d1a06e47548543175a251a2afc0d10d1619cc34681b90abe5622577c7b71aee3a22318d2f70c61251e4f68a85146a274450f82cb2cd91ece068868b0ce629223c1d39101a11d8e0dc8a048e53034433987e71aa2064a380ca050d3327744e089ff005627f22c9c0d10ce6281a246c7e7128e30221dbc9df0273285c50e89c300562852068c3b70fce04e4912879701a22f2c3dc835d0e520b9c027848d0592434438086c903721d8c00e808104da164c5428699146227844e28a2d145e054c0184699943e27b434c887316ae1e0c4e589cd254a27223c1c15314f229ac0188a5a8ec727dc54789db184a2992394c48d0fce1e543cb83b701a22f2c09c87b906ba48940dc87e705ce150cbd486ada0a2009404089768bf3272483489be895b27840158a2c891b0edc3f38139244a1e5c0688bcb0f720d743ca82e70a7a14fc16487010d9206e42468a8f010209b42fc84fb0e4a2a12246c48d13b6020413685f909f61c944e8448da44a12344fb808104da17e427d872513d912363dc831f02a6308c14840918122019a1e5c3330ae215b4265848b0c3235721dbc7e7220e28443f3813921a2) (ReplayFast.packedGroup 6 0x1bc4055800f04f6058487882e105ae0e540868193014a2d4a086c16104f618443c5866d170a14142b18f770e1e046c08640ab8de64e2c0508ecd0de2184439e80c116a6064c33681db0f1615a40f48731248e4b42007c6f327163b3430880ab0a0a064c33685630ade12143578b091a4239bc15b85410266003c600811b1135158e2e485c50ac607a600681e9194502ae379938b0ae2507c8cf86af03fe0adc0c980ab16a50ade00b8189056d02ae379938b283e00740558f472d1e4d6c7378a98815b165c4fb40a18de63b3406385730d660c3c28291e3015a2d4c6bd80a11f8e2fc2056c0ad1d9a031c379850523c615c480784870d6a06dc791831c815b3b3406387211b3a2fc407e856f090a522c00e86f32a1602b450647219d9a031c5b28d6900ce03ec28694e48ae73b3406386f30de243d43a18bf10d6a1c842b98b650a1a019a390cecd018e1bc487a8bf104f255ec6dd872103fd1d0e30896dd2aad1c8613c938510ad1c3e0ff873101d11ae625a83d307a203dc10980588cbf185c4b1865e8c4b1e1c161813f2165183611992668c0f181c30685cb09f917f628385b51af21bdca4e81e31c7612222d4c01d0fba29bc2bd8a7c8b4f15941a888211af21ed22b2c7b90b6e36022afcbd5052114060858f4084e72a9c1398a9289a315ec19b8c2f179a25ba139c2731546412451c8a0b09a248fc88285410a0109ce55182730a7e1342139c9d5154619e400e8a6f14be282c6968a3909a2150453e82d10aee1404a0889f10abe48dc1148153154a09cc5444501803a29bc53e8a5f0aee045c5058aa30fa61e4469285e1154a09dc46288c311562db484c8b8f24dd13465518679141634b451c801d1cb63b645ef87d31a49122e2bb8c2c88f7051c7f244578a7e39ea1e4c20114210e6646e8b6d0da6451461986a504f215d4235905885bf01a413ec01d1531099617287fe814f00d4046c01d155901a60468035003a19ec1cc853f0a7a00e42268c3b173e0b8c8bd87070ffe097c03481cb028e029c18f8aa1151e324c55640a7814e09f469e40a78546058c8f18505003a019c053826520da0f7c2b592fb05bd09968f18505014a14ac02c8abd0a025e0a034c505003a09941e491e30546070c0d382ad19be0ad403480a719fd0a8e3c38d3d05450efe60d83bf24f9114e739870e889b02341cc853f007219ec2268e7302ae032a0b8d76b02e2015c2fe41578cf60b740ab442593ba0b344fd4413947e27dc5688ac08733007409ec3a92105023609e9745011900a601486010a85055e7f284251835023604681930cf600740ab8035073200e420982dd030a3f9460d8e73084b083c0b8441393ba283c4ff89fb059a026471b8aae873300d40468398877b150484b41af8cc606bc3c04399803a055c23b85411df50a862018c36827b04f40c9801d14220a0c98a413d803a28440c982a30cf600748bc8bc300de01b43a140a9830a2842053c01d08f604f2046c193003a376a01ac0a7006a2b8c046839906be02a40b182e326320ad413e89408153029c01a808d0b3a00940c980a90cf20a821b5c35f0f261e346eb415d84ee1e2c3288b3a815300dc053803515c602341cc835f02ba0dac2ce8025032600740ab80a90f16032ca788bdf2d5e2cec57d85430cba09a42b942ab9c162a0a150c01d055502a600e878704f601a413b8be7085a02a2046c0350b4e16742d48ae3004a029c0c9801d02ae19b430787050c86370c15093610f160ef49b0801d011a0f7cb1897a6811b4d843908067011a15ca1ded36f1afa07fc97d97a70cc60f7c956818e87330dac01a859d0aea029c1cc8025003a2a9c5328a3f15060cd452989f701362ec21ccc36b006a00740538a8f0aea1dc422b436b806a169c2ce8ae3003a2fe43f58b59042620dc1b3c3d907a2040c4a643438cda3bca0aec7890a161434631815d00cd0a86307970a81532a8455380a9077a27fa054cba311d628143658a3f150639b44ed4035814e02a41a180350542032a155ca6515420dac55342a1802a004c00e8157003a2e0c59d939317ad00d61cc80350fd20d0c054850d002a00940538193003a055c1b385711e6615ac04680c501960a8421282ab0ba6150c20983cb85ba420a150c01d0cf20a842e98d751a3d0d9e1a180350fd200740538157073202a400a802503260d9c7d183cb2c8a122c26484130cf6199c226c1850195104e9bf97a8879712a47b34399806a1fa4054850d014e064c00e81570c1e3cfc686878b011a15c42b683cb1d7e01547414035868602a400a80a703261ed41cc866d0c1e40c4ac68b790f2e3cfc390803505cd0e6601280a703260074054834302ae0704093850d0f6a1ee410c8d4329324c921b5ca8314a62a3c5d289da868702a42868025014e064c00e8157286e2fe43f58d830f722f646bf8b59160e12cc2578f3320b21e2c5bb836b16ee0d0c021870086d74dfc02685d4868719e4328870105b60b0a054c0a70326007405494370fd62ddc5ec83430cf25ea21a1c01d015207863f58e808153029c0c982a303c200740ab80a90cda0d0c5bc905919ea1ef4322878b0aca35da1a1c0a7032602a433682a303c200741a197b1003a029c0f080a903260d0c33682a306d650e40608f412f590dae0f08025014e064c15180a90686005c1b5866d1fe600749b784d11421)) (q (ReplayFast.packedGroup 6 0x56d239ec0a3058d02c606980b08e430094773434b82120d2a286c0d30a19197e397865e8d5f005c5e046058f1233fa2fec2cd188511de00e847683bf1cbc0ef44f7819213da22ac27b08a915762ae85fc8bab141460f45c58e5e32d22aec55d0305142694a80a28507469c01a40d38a0e0a0a051c28101a5019e05180668187030c03340c98192019a067c0cf00cd023e04780668117022c03342838a12019a043c08700cd034e1418066802b005406940138026034a2d7c9d114922a4c4368a348b2f2ad45174571a26a42722b7c7d7098e4172225c07100da174c225448d9532082636486ef005a076c01081f304121f74233d721140d082610487fb08ce298c5168a5712021e82233c2090ff6119c3d0876e88cf241445587fb0a2a34cc57e420985ca32e454c41f3891a008434381db0de63b340f985af0a7a143429982091db203e45f880ac83e700843438a0712b20084503848d0c222cf4233868703b600b437786e70d92183499d878b0506019c20b8647028e07cc4f48a811462286c5a682cd179a2cca0f9c1f30ade138452889e3145628542bd82cd001515be4618b6d152e15ec2b841f3926e266c5398a43145e2fb40f944e189c632b42f1857b01ad123601086870c221424283806702b6191c28e8bbd140d120e74a80ac88cf1a1c5e38eae8043008454c4437954e14f45ed4289805a29d43778aad0d921a1414489670a7e3a942cb4289955a29942c0812483af23c44824125ad020f12058d34707c63a8a055c7df1c5a1f243e6873507060032010c02101561bbc016856f03b61b243fd828921c102ae377802d0ade00842dc81db1d9a18440eb84670d0a34b421b8ea30822019c141878b1fb6023c85987911ca6064416380b107120494055446783ae00842b785428737362464441d78ade008437385f7005a076c01b848d005a008421b81d7073510de454933a87371a142b781db0de61b9c3088ea30ffa01c439a8bef03de1f443638cd31f46119a0ebc685004215bc0ed802d0dce18441c48ee91d461ff4689927281af2a0408b8a3c8043281c2b781db005a3b3437786e70d9218442e2839b03ae1e2428485070a3a019c01080d70f1a1e4c27087c90f963fe4a2784cb0712491a06bc0670ade076c0168ecd0de21bbc37386c90c2234b43238771028e04d406b8a9680431cd497b94d71a5a18340108a9683af0e6c50385c50ade076c3798611167a1e2c79e828300ce105c751878d03ae1cd435784371361075e0eb87cb09064a6a1cdca071d9a18441cd878b1e7a37cc1418e8687371b9c2b786ef140e17dc2e281db005a3b3436486110f12142428380670baa1484292860d152e00841cd83891b710e6e1b2860507220e6a302c7890fa20b1c92384cb1c45175628385090f12281c2fb86e70ade17140ed802d1d9a1bbc36485d50c0917de3ef8b348bab141c2848067152e183401080ed0baa0e241b794df27da1e8a2eac7cb0f1e2d02270c39125fa1f2a010c0d90e261cdc39a92f7001a1c842ea94df0ee227b441285f71b1a01f427184e109b600845988a2a8e4302fc6ce46b59922319c515460d9a4a28e2302c0670dce15bc0ed802d1d9a1bc437786c90c2234b43ca86470ee2051c0998135152e035c3e182c68bef1e8c47c89048bab29f44f485c9939a42bc51840d78d8e122403784cb024a1f4485d836f06ca035c2e4857501fe024c2ea857b13d2314c50d45d593ce314c50c45c98b92230c4668b6d103a15c455b45c98e52365c00589948b8b1a1429f841d006e3f74757457385ce259a2b8d4df0f4d15be3ee8569856e281c2b1ce5307221ec2286c5af1af5076e0ed8277140d142e17087df1da512163ee82b7071a0e2c3d841db83b6281a22ac16102890ade3ee87cd0f961cdc75442898ff622ac482894883d337c4702806683b71844b6f82d72a5252ea062c6050f221822050d2ed14b502261ec860d07a500b637980a1001e00b406281db01120cca0edc0c5005a003c05086f30c2219b4044951f03b60b848a790f300ce5e542a141db805a0314336801d0dde1b9c00787ff1ddd031601680a1003a1bc43088a0d04ee2a54662850d0a16019c0b0818b265e051435881011c0e0b1a060cc1d150502263088505011237c40f4402d88aa184413e802d0a0a1bcc0508089072a478c007801d1d9a19b47a3878b056e076c14480c52a1603042ea44558c2200b428286f30142022450683959e7e3cf4033402d8dde003c050802d1552289453f89f31dfe2982016c01d0dde2ab4364801d014200b4132ca2914ca276c4fb82cf0132314a016c6ef001e0074373827d04ca150c37386ef003a003c13e86110de6028433682b70d920e540d5802d2f2a11542428a0e84cb420c1328860890b28a460e8a651dfa27da22ac1852bf639121caca1b13d22a0452b9167065a02644828c5310de0b241678297229e2734501814715663f9422a8542856f12143988cef25a1030676680c11ab615b435793b71cdd09c6641870e84b74b4413841e9ad32019a08dc0c500cd043604f82ae811314142438417198d003e35986f32716028476686ef0c22003c00980150a1a03142b6941f1af617240c9866d1a1a4d5c3c5804d01121fdc2fb80ab86ca03fa007c6f32716184400780670a163514243825b1af6064c33683b11945003e050801d1d9a) (ReplayFast.packedGroup 6 0x2ebc20e8f1f0ee6404a12dc53d212d01a650f80690cda096c50d853d1709096e511825b006e270c50f80690cda2fb4509835702ba17645fc8a15134b3fc4226cb8f118d096e50f80690c1e19b45f6844d004a27e491f818508b60b7401c825a889b2fb4509835713be0574513844d0477286c08b8f17047526465e391a4889b113450f4069943e2694034844d8a7a0f2c4fc406997da0d5c5578a27134a277c509815d143e286c11d8991144e2874034844d20312abe4d289f905ba269450f8bd50e9926964d289f8872b185c1ca49a586ae4efc4e189df143a2fb450982cd17fe269443a8c1d144e537c14849a5943e062c06983571386277c50e8bed11b2242c46689a5004a288c6598aaf1442185c3c582b917ae1e625ffcc1f121623344d28995004a288c5f68a1302ba287c50d8ff117fd2abe5f68a1302ba14f429f8aaf143526965f68a1306ae277c0ae8a1f144e269411d8a231452286c339853d19b5307e1ab89df17da284c0ae8a1f183a289c4d294df144619cc69a8a210da640943d44c1d90b62fb45098a1f004a288c4368bff942a2f545d24bed86ae277c50f8bed004a1fac72b8a23174a2ddc5108a15138600cc1678bff143a4efc65988d910b606840ba89f9193228a25ffca1f17da1fac33695be97db287c5f6866d13f234b45144bf98cda14fc20e846508d210bc27f4b6b8a7a2daa5f6ca1f17da288c3398bef8bea27e25f6c357143e2fb4172867b12e200e4229818513f12fb61ab93bf143a289c0ae88c897af277c50e8a231386284c4d28bd58fa628a24d2c8f7144d159618f85648edf19144d2816902c214321abc9f9143e2f541ab852506b90d5e50f82d712e200e45ea81bd04ee057415793c1042a2f5c29e8ca906ae19ec093927d18360efc85f4357942a288c50d84e3028e08541f989c302da3b2420f889d11320d5c42d88c70ede284a5ebc2d7278209dc157821521ce453c654816c97ab287c5ea8bd71952034c1ae853697af287c16b8971142a06f4511853d1436138c13b815d0a520abc9e0831f01fa08546bc8a270bba230c5b687a70d9a4064510866d0c1e226a5eacbcd143d2ec61688cc086bb09dc4b4878b0c32019a0aeca1f02ba285c1ae853d13f22ec45e6cbdf04ee1fb459d4bb1943e057450b835d0a7a27e41e589c31762057450b899506b92ec60ae8a1706ba27e400d8a27143e14f484b89df1426288c47b8a1d0cda2e1676c8a2886bb0d745118a1b004a289c2bd8b8486bb28a450d815d142e15d450f801d143215ec51387d30f6a1ee4364831f174a28545d88a13115e4124749835d13be270c5108b79059e43e450e8bc19aae32ca5d8c4e3143e045c2f188c713f2346463789c305ba1d325d2c53f1cb525361ca8d45090e35f44a64b65826605aa0aec15d0aee2e122d9c66d21690ede284931482bb287c50d83b702ba19e42a08b6482bb0edc50d85750b661fdc0ae8bd9144d057650d85b30fee287c1db82e116d2160450c8ba502ba27e25d2c5d513f116ce50f8a1b076e0a7428885750b66439c171867b024e17bc3f480391e86289c8bd858114320b7c0c186171a8a2e66a19878a8b6728542d98a1f076e286c33689f928221f745144b8f80662dfc63a8e8d10d916ce5098a1d0806287c50d83b7053a288c4e1825300660b444fc82d704ee2cec0ba818b034625d47dc88528833054441843b78a22287c4ef83b70cda19ec33c8138876f286c1db8a130fee56fa1dbcb990a222e3c51387e90f2e16cc3f4839f076e2ea420c8a289733150495b8a27171f16045c2ca19003a28a25b2cbdf13f12d4e16d89f8969f051c4364b4d81322e82072c577195a231446188ab16da21e40724b418d0a2f4259cc563056d2c2633f8b3889ff1074a3a84ff17a2192c02b8f0e909f11a423284c328ea13fc4278bd095eb3054b1e90f3157b184c0334ab78af624e455acceb1fe12ac63ed9106955f3fc450a41b98fba06e23bbc5650eee46a24d8c5811a6624e24cac7e90371264691f89f880d328544ef8a271582289419b867b00d2113451184e3104a1c4c5e189f8889b2894311844d13222862226c44d1aaa27e24c8c90919e22642034ca25121233c451386230c2e01a450c89918af632da3e3d0251581106620c8a248b6325b47548bb723561f3220cca130fae00945118419143a3bd4b4b85b1123a1ee45bc8703063e03d4303853d143e277c1668a17142a19b48a1880b15ce0fcc4388c0116fe051c43689c30b670b744fc45b18fae106450e85b30b622de450f860f0cda2e6220cc419159a3454b088ea884eb188c50a8275080630aa20cc0250c461f5c4c88d83083207043dc8ef1095e3fd480d86091d521f1c9088a1e883326443118bff21b6085c20c89df192e27e220cc9f90b5a285c2ba8623004a288c20c8a209323188c0128a230fae28843da85310aea16b44ef8a1713f2106661e88ad15e632cc20c89c30a825caa4acc1850a120b1a4a6cf330ba5249ea1982b281cb249c2bb85150f4a039428987a1093e262c2a7820325552526718816101a51bf633886fd227125063eb88e58ac6394c465cea90f990fee3148627029a0fea44dcecd1349210e8b388432a311ff60238ffc8fe3435c2e947ed8ca2062c3d8c0d30f151eae4c885148f032a042718aa48edf21b47f889cc8223025c08847438f3e))) (q (q (ReplayFast.packedGroup 6 0x4d2454b8a35150a296c89789051a8e189c2018a4881432db4050430796da2e8c89783071459028654b80a11525061e0c38ba88bcf00a41c4830d140d02863cf8a9101422b52014c7dd056e00a418687cb17921f34b1185cb2b8e281a014c2b70a7a15043ee801d00d2179c3cf802917de281c3c989ed1492296c0508935059e2f54b9089d08f2727b45358f1d14b50d5616789dc84b31e7c034801d05921e4c5cf801d032e0d54585818996ba2da4038806d03124d5c12c8c1d87be3a8a585cb0b1402307452c8b4713c930762c08bd71e3a27aa5b4ce8516b92c2e52189e31e3a29021ebd17713090d565368a5d13de274c1678f1c80532e0c15b8a09183a1f7429e8b830bce1e7c014801d0d9a281c093835516d227fc1eb8a0113822c2c4fd8581171e241c3d443d7940a2f5c2c08a0086ab14f45c185e7003a19b450089ff140a16045eb411d823a0f4c1eb835504dd30762a087dd149227f412e9149282219544c245e797de00a43a4853d0a821f7454b8a4914b62b343e68ea90bce08fc3dc87b5063e1b24503914913da02645738c9515092b9e4f6853d14b6269c4a185411492256c5bc9721146a1dc406c89d115ce202c43883f507fe2dfc78185ae97ff049c79d8be697df1f745c240298fba00a45c28a928ba3297c2e88bed94de16045268a9b17ae2a222e8ca5f228619b41648dff0ba12f5e201938080532f5c03485410a7a1f7400e8a6b00523cbc4f64bd5950a180c2018c688053296c0128a9705163c745ea82cf146a27445ba802897af1f745b84bd5952e08a452d4b9f941e28044ff89c11e3a2e7c4ee4bc98fba36644654b85a422232a5a1c7dd1d524584908430d8fba0c3486e8ea8965715043488ed895b719ec5e14a278c2e2cf406989bd279a522c572486781c2006c2fa974510ce21a633987f505b63e2c9f0486781c24e442fa40e1940a282407087f5140e19cc5bb8e5f16d2270416489dd2a86236443a897b00d2057450840e1944e0384173802f140d21763958257ab5a1f32070ca27059227ec4918987141228143a48603032e1a3417189dd01c2341c50140e1866e045c36b8ac1120a241c4858d4710de31cc470881d0c4e05346f08257075e219c434822310ba20141fd83db18a20382513cb13140d1b4e52389c714561f1c4f14085810a5a3a301c6030da528562a194428c071e7c3018ada94271f846b589df9d521f22301c79f15a237ec36483750f3e244a294c677030a199a1d9c79f122637ec1d9872713be1b241a1879f0fb62b421d9c9df1bf619d43cf83b3085a380c3928ad08767277c3cf8603122628546fd879f144214a41d9923915a10ece1d980691bf61e7c509858b217a22ac4828c2f15a20574a8e4603944e00dc6fd86c90f3e13e43018913179215043f9825b03fe404c08292e7084d180e6fd8a27006e1e7c48984f90a821fcc12d90131656180a513c79f12da0b74489496d8a12493a3fcc2d9030a00e497243b38f3e289c1d98f830516176470d801d0ff225b45644a278f3e2b443cf8dfb15622b6a4b6ca150af614a4196896c8da72a143698a9092db14a42af815315091fe66fd80250d9225b43ed8c2916e20dd43fc82e692db009456843758ce61f6c4b687250b2a2dc43bc8391098a0dd2510c2d70379286e43c86a10a99285650a8a76942f1b6c3699748942b1b4c53d4a1394ba1b4c52c49df94961b4c52344eb8fea397a1bdc37b06fa07fa1d9c4eb1f060b44a8e8adb09d63e0c167852912260b249a486c907662e0a294d73913d50ece1bd837d03fe1fd472f93b304ee0eca275cadb05924d2436489d9059e0b444fa8a3d122609dc0de87f5175a277c5a183b39426451c64b9067265e458c1d984eb0a5214ac99e84b6942706f413b80572af1277e56d89d912260b3cb3549859d521f3a3fcc37f15b50d0e33a84ef0ef105763f187251309039633b826b221a1df43fc918680d3287c072867913f204e40ae8a150686289c80c87a1121233c40348a1b145234b465b8a1280d301a41a18a2702ba285409c90190f4224144378a1f13f2039433c8a170a8201343fb972b17be284c4ef93bf0bf928763f4804c9433231413b82d7195222ac98a87230a29285650a834397aa03944fc8a1f0cf2010c1a18a12942b039450f8a29142a1f740264a159436287c072867913f228a46968a13144e183c0348a1702ba32dc2d8d137118509d633c8ce91cb5039651489f9143e03943ee85b081cb007450c8a150272288c0348a17143609d40728a2684eb27e409c8a2300d2285c0ae8a1f0fa62d4c51082752b9628725a9c02706fe091a1a1c9f900d2285c0ae8a1f282201344ef8ccf14350436336834304ee0b5c60a8eb721e600dc02a83611daa0432557c2db18ad11fe3f4847e88f74c541db828104ee00e40ab423b8c1e44da09cc47b142604e450f9097047511ee09c8a1f0ce61fd45a9879c827304e42a08a1f0ce608ec5f78a1286af1fd4ae54139804a289c0348a1702ba287c01c8357053a277c61e88b110ea2abc09c8601142617f423d89f8955f287c1ab829d13be05740348a17187a22ac48288b110ea00945138aaf1426537c2fe87a9028e3762557c3570fe6287c33995be86af01a42a1423b943600945138069142e287c017942080d3057450f835713be2fb45098069004a289c12d823a9387) (ReplayFast.packedGroup 6 0x2de40b481b905661e1ca1981c5882e19220dccd7902d216dc5bc852d037104866528279024235e42d187ad02d22f7415981b98c9255bc55e412184f2252467e8b790e0602949f786390f1504464e089fd212a27ea031c0570e06018a062cea904ad025e0b281c4809f2ab451f8a8f154e23dc4ed40298052013c04b85f70fba02864308a06812f013c0148ed90d0a1f744308b09012e121415b8b39041218449d8934d1d52048204bc7dd0052013c4308a91140e013c0148ed90d0e1f7443089d1146a2c2454982530d0a292400e8a6b134e250c3cc82c905ae02844f68069018a214c44188eb0b5e053c0a4811103722a5c366809718de126c7d3871520e504461908033134e250c52d91290222428a062c0a100d21f74014804f10c21e6416b89ed06423b6434389d116122a4c5b68ba726c63da454b81b914b5025e54990631469013e027809700521f7406287250e761ce45f78ea903fe01bc45d40c5812e00a43ee8ed9018a1f34120821d0e561d9cbc481fe843b1f7401487991db2013c04b869705ca048403784c6818b013c04b8ea90e5a1f7401487991db21a5c16e8a06809f025c0278ea90e7603144f687dd0052025c0278ea90e762eb450340c5812e013c754873b003a29ac27688b705161f74014879905922cac12c8097009e3aa439b873b0e5a0874062851700d213f40e085751ae6153c2a681f901722eec4d3843f1521145e14587dd00521e64595825901420b9a276c0c50fba00a43cc82c91656025c0278ea90e6e1cec39684ed02a62742276c86f1a8e18a436493491f7e1eda1dcc31f065a0c5403442598052025c0278ea90e764c1a035c08f1935013e04b80290fba01ac0558799009e396c3e683b909da38a2035c09704b2090401487dd0f32013c72d8b2b0a2e01ac2988b3905cd14c60148e292c4615ba28bc0290fba096428b94f5071a13b430545178fba00a43cc82c91656396c027809704b203142b480691c5213f45d693b084b31f743e640978ab609643ee80290f320b8c1648bad207a0c4c03480c513fa261c49189c113f600cc04b8a0f0b2e27fc2988a0901c2145c5058ea904a60c3410e8905120e242c6a388551c9e2074370812b1f4e2132298c7dd005209645d685308b2f27f400e8a010b022f5c5048531a2ae281a04bc7dd005209645d6855b0f320b8c06280250a6206e476586c9012e27fa2adc7dd005209645d6937b1db10c3636e912e84b309641868a068a2f1f3c9d8812089fb27b41398a91152e2d1c4e843138f961f241c58ea8861b1f74183c7c92b763aa212cd157018a00a43ee8307212e0c4c59a84ad061a27bc54f8259153512b694883c32b7607fa186c7dd00520c4c59a87990592425c0628307061a01a48ab9349095a278451c8b47147912b6186806922120c3403487dd13e227d45a1825329be44bc3e7890b06de43fa1d2c4ad14550c4e3ee80290f320b240269097018a0c1c0cb830d00d2455c4ee8a0914162d1c50781b90e010c1e8ab80290fba3b643cc9097009a19ec1648b0113aa271c4e08b35138a0c3403489bf06421b2c4bf891b0bf206e44ec912f120a369c36b8d4718e6025431386e1029a3f8212cc8f7146d0316062802903bb17dc50240c58fba2814062838f1d521f2450280c5071e0e440ff8ea90fba00a426340c597de2a12050c7dd07120a7c2e685cb2b8d01ae06687dd005240f45d6850f0a62009475487c90242266450e86f70e8100a6050802903ba2812014c0c5014201ac12c829d005214f43ee838f28220b5c7aa41dd8fba14f4035915704b2049c05080c50ab614c4364829d0a82025e00e89fd1402261c50589c1080625440198c3511ae236404b8b5710be216c2898c810aea15fc0a588af10da27ea062c7dd00d600a406283811d520e0c1d240c580d6096414e85410fba049c05091570bce14f400e80c505ae09dc65489751676024c0ba81dd145628b45198a370b2e2f5c51e41dd931a4d2403481dd14c6290452f89c900660c1c4298bb083bb145c45688ab15e624140ee918f00d1031600e87dd0a7a1504014836f0bce01ac8ab8259053a049c0508b2713f64d2403489ff141e0c9c5f683071f2e220c74e408b8f1625d4349808b24d643f2050c06b04b20a748ab85e70052150429e87dd228619b43078ef505ae0b845ff93b11e821404050935b02060c4c062425980d600a43ee8259071e0e4475483a5976e07fa12cc06b074a30a41648673004a09642f380690a7a15043ee801d13fe27f44ee8b9f005628121d2c25900d6455c29e854113fe27f4b8889dd0542281212cc06b22ae179c014853d0a821f7400e91430c1e0e9427e93b105ce223450782590ba12236307866d0e4a424c73781a926b6300227ec60f0cda0e045bb8b68874b01ac307866d0fba450c2f380290a8200944ad93b105ce3d042808103014203146b987051119028660c84fc80d7179c03480290a7a15043ee8a0706fe2ce41c78ea9014200941d2972105ba1e5c03581c114b615d43c989ed15222a4c54286cb05411e4e51589e3064254f21d2c53d0a82179c03487dd140e00a40508025074a296c1bf8771146a2bac4f6832120fe2b9c61840a18052281c1c7839103fe3aa43ee8b3906fe179c1b7853d0a821e4c8c58069003a2a5c0508883146a0c9c54983ef13a11e4e03497212316)) (q (ReplayFast.packedGroup 6 0x2a4c5248a7909c628d4733811725162222025c0690cda15445448a77148e27ac0e08e670aea012c44442f59a2a1f4c1e195bb03fe133c01482d7175a150c17a869706ba329c06942f58c66252469742738cf21a145424095810a1c4c566838900d21f4c1bf836f0c46025433c827305ae2eb46e2853f06d6451c8b1427393da1dc41398a9b13a639ac51b427384e627449cf8a34812b188c68a87d3078656ec0ff84cf159a0e24034837f06de00a401a8697194e0694069835d038215d49958095149a271c515939f13c5025699582f50c46025436594af129626bc5378a392c4e391c437887a85eb27544e289cd137e3fc47bd8e66812b025451c910913e1025604a82531ef24e7c4f441a58fa600a401a8543175a1a62089c085154e2a8454c867b0cda19e454786cb1422044c4ca8a6501365ea416b82770b2e30d2089ca1115422a643368a8f0cf2294c33d8085006a29d4541809d954e276c38b87151376255c019914b147e1fac16d808913ee32cc0a982cf11ae2364678885b034a093c071408984ee2fac044837d1881021604e801d010a032a04ec5f90cda4d241d5809d153e2a6c5258aa1005238748198a7a813b02742fc866d0cf60eac0898a73154a294455687150e2e00a43c0822d82ee23144768029150227644db895317f6038e0718f4e82ef27645468d4719665742089c09d073e17e433693490cf60eac0898029045a246c4bf89d51396271c4e78177139908b604e8113005217e433683ab045a29345218a45148e24e44828d471966278c0d989fc845b027408985f90cda4d243898f9d00d219b411684d914d20bd44f381b31401172e53b82f513d113667ce8069005219b42f38a7705ea27a401481b314050bd61678b46845b00cc3898f9d00d200a45448a6f14fa0bd42e581d3045a13644f895432a322d1446744d98366282a17ac57b09b211bc221889516da21e446e82f50f51172e4d790ef0e31106629e903c813b02740148113810a284204ec5f90cda4d2433d83ab013a2a6c54f8a871496274c5368a3714f624e42718eda813b17e433693490cf60eac089809d07362a044e68a77146223dc4f4439b873627644e589c70b9627121cdc39b0c721064369857b14d20c244f34639945e15ec51e439b873628cc51e907913c10e6e129839b08332a34528830913e90e6e369815187362b52089caa514de28e453e81171b3e15ec78b409d8bf219b41d5867b0e2a1c5c04e8a81148a28c433d89cd0cda29dc533893b133e05442c385850832044c63b4419920a351c20c8c5e82a30b441298b0f18661004482890b1a8e207462f8fa70831027604e89d91396271c4e78ab7138902769a48c8b051605442bd85910b1e162c4cd8937145e290c53484e318de0b4408b803311da23ac41e8b6d0dc6209c04e415182a228cc5178a2b0c1723ec49c415184a60b447bc8a43125e291c49c8905120e242c6a38d19103a317c6378fa702a23d6a2fcca99003a0eac5498a49152e2a645488a6b005229e42f3c57b160905de2bd8939161e232420081768b97367c2bd8ab48757172c50585cb0cf22a9c0148a7d152e0074537857b0d2227543428a9b15124d2438985d114721e843e3811705a2241448589f11a8e207413b82d718be051c156831f17c60eaa2e8c37f0fbe1f2a2e5c67915221a149a48679152e1a4438a871715322a144e8801d005229ac53c857b12722c3c4828d472a86317c4f68147140e19e413b82d70562024c64b831f003a29ac4d3843b03322b5c203cea7080d02162e58aa1154e2a64336867914a62ab43669377010a2f6a2e5ca990cda19e433d856e8b5f2a845298aa714ca3ecc5e98af3063e545a2b7ca990ade5ea4310827705ae165e65487228adf2a6400d853d009e2f344fb4085803a2a9c54c867914a62a3c55082df13b600d45568707010a2a0c27180330ade30cc75e89048adf00745538aa10e2e1c5454782df13b600d455689bb12ae4d242c8858f0ad2189c31483f7029515a62c7859109c62e8c4758bfb10610d761ae94f080231fa400845658cda39a22adc0930a2d14c659484748a2f0c7c0e4425f8e3a1b020e1c2dd0fce25a43a681850ffe097c1df81570c1e25340e143a58f1214ba044c35901120ab21a0c7e520aa232a15acf2d13550a56553801d154e00a4145879f0c19095e12a8169171214d41578417286509561588257056905de27189071212346467887510eb607f411280e304a904c620e86850a7e11a423284c309fd02560cb8a3913c2054c3b88a3b1256263c51583a50066145c51f801d005228bc51884e3052a02540bb8853112a06947648c810262093c200918d01a505de0a98ba316da2e9c6598939052228dc2b28a3c826327840cb877102a600cc51c84e3052a0254049892b131e3b2464088bd07e6100429b8575119228f46bc81f91046204444f880510fe14c4148831f06823ab465981d5119e05dc098453190e221ac579884b196611d42a64295852a21c4296c8990885145e51d8a390a2e31c451e451794761b743148af3120e1e8451f801d005228bc2bd8a3089fb162c75944ed8cfa2f0a263d303061d12161d8917f0ef90ade518801d145e28e427189c50066110c44c88c709c109660db8cbc839309dc0e442578f0e2e6ca1941b99af20d7c0dc421d8c2a2af20dcc5b71af2) (q (ReplayFast.packedGroup 6 0xc7c74c89d9056f2b3c93e4207814e06d4046823b0226012c5418aad066a0e8451f820714ca18d46678e0a840f012c11d83a1147e023419a89db05a2044c01b8a83154225c416b89f702622a3c6598153273e2364034885b103a09fc75a8c49126106d6389804b047602345078207142234541398acd0fa614fc08587970ba601c42678d7d23d60dcc262861b031e41240da850f08c636ac8068426840f023411d804b0e26183c737842f1422054668a85011599027629f92b5083a034c0998c00811b044c046809d02a21c4c025823b040e283c04e8151003a2804389804b022608ec046809d02a2081c4fe82b7067215ec78c433982a2280a15bc01d121233c450084e11405081e00e8d15159a1f4c1b7810b0ba601c46be850f0f0e186c0668a031402277410388cd13f620fc4fe4207903a27ec4fe81171bc2138c18f85e30f6e1ee44618db50aea21e4673831a82a3027411d804b0e260df4389804b0476023415b8339013a007408987fb02a22a0453d8a31148a295c4e686cd15aa1d1c1298905120e0fcc10388551a32183c63786470cc610f40a38b9082a31fec0a88a3714562c1451e43398a860f2a0a8c7fb0672054452e8a9f197632b40428a8682a31fec0a889c913b223ec892415189c6094c0a88a73195a230c46388791a3215343508c6e82a31b340a843399496264c52089c71486294438b87150e8e1b348928e49120a2424238846d1a8e33c48058049900e012466142b7813a0074046823b0226012c3898039034a0df415b8a45149628ac4978993138e290c5288717022e094c16886cd0af6178446188cd16da21e440e87a70a9a3e9c19c843e856f0234389804b047602741be8039034a044c15b8a8114f628c44e6839b0c1e2e3c331890703164d8c0698493998a27a21cdc9cd14ee23dc1b3c9e906bb0b5c13b8ca906ce1ec215bc08d0e26012c11d809d06fa00e40d2835d011a0adc04e437d9a2a2b343e9838f02161e5c0ff82bb099e199a1aec11309c61c4c025823b0072069400e811706fa274c2f188c3119a2db440e84930f0a183c4e7835d0d9626fc1cd8acd06de0e247338068892700744e586630316034c22689d9159a0af43c5444d8d9a367a1bec11309c608ec025871304a600cc168837d05ea1e141d588f3111231bc695934906de2b321d5c2d10066045c271884110be33c405a8ec91fe2024c63c437d8c1e0bd617a8662813b023411d811300962a8451f8a531506138c1be89db1422045c01982d1075650443ff803514ea02742f1844d151d0eae0898a5313b6138c550823b009627dc1848a8f0c1e2d7417ac17505e90df6046823b00961c4c01c8a11034b3f9456d818505ba306c3c382bf041e42fa046c23b0096023482482e514a6433c0d241e78c1e3ff20d2caad279e044c11d871317b60b7c22d8a10811b012c11d8113011a069416d8a1114060b8416d82c9073e3a5c3898f9d00d2079c737436b899e34520f3c9c109c61c4c307866302ea00cc2218895113a2db442d81a10346051c3a58c0126b6133c82f81e7141d06960258113219e2b7c5568aa112ae26ec5298a8313b61c5c38a84e30066110c44c8897118e23b45fd8f9a811b0694389808d13b608b62e889c0834b1c4c52985d113f90236089804b006602340d2822d15422a0c4fb84e302b20b845568443112a171c8a243678f0e186c30c80670b9d08b638981ad0ba227720d2ca8f035a27aa046c1130e260a2c0468a8f14ee2a1c00e8f9d0ba20694534806906ce2a32046c04b0e2608b41d085d1011a2a0a116c28b1406023450881a5834a044a046c1530226138c046822d0af62322116ca9f155a1c5c38a822c811b2df41b5808d14e50dae0a982cf0e2636fc0348f9d1542255c38b8715196615a446443678bce172a17ac44311b63302139c7d30f2908ee54c823b00962a5c3e987131a2a1e5c1e1802904e60bd406682d70a1e174a17aca9904762a5c3e982f51846281a17ac9ed153200a4389804b14f208ec54b87d304e628d43ca8acd06de01a499a8f591112296c678853f128909ce1d08a0684772a64389823b0ba2281a11dca3502262a640148a79003a09cc5488a6b0d9a045c2f08a0711862db443c8ac704761e9c2a78a1f13da0c7c05b8389016509ce53c857b14d508ee61793631c39044e0258aa704761c4c089801d005218342e88a0a84772a9c00e8a6f005229f4389804b1536044c552857b035a28e408b8a0b0bc2230c5b688790a9a153c35080b7158e1e9c69b8a22835b0b8456f41138fa62b3468a8797078600a42e98a0b099e0aec3338a9281e7297c2bb9236810b08ec461404b8096281c33c804b13fa282c04281130e262b343e983c31a2a012c33d866d0052174c0798a03034b282450289c106aa1f4c4ee81531966235c46c887519e20a4418f87b90aea32b204acd7921b60252079c0710fa600a40668dc51a2e143c71987b90f6e142c170809584260d9a025c1130e2602143e983c32b7607fc25c8acd071201a41bf8029006a012cb9091050cf6069404a92350d9203cc0d6923d09262a4c5248a791286269c5358a35128a230c46388791a323ce4b6340f384ee32aa04aca850e262b341bf8389034a27b43898acd071201a43e9837f01e62922025c0850e262b341c480690fa60dfc1b78029012a09cc17a804b13da) (ReplayFast.packedGroup 6 0x2842097c2e31bcd000e0258a651506038c001812303f6079c5298aa713b6138c019804915422ab4366812e83cf1a1c171879715321ffc02381e683f7012c53280e30006048c5298aa1154e2ab43668a8300924f7c3d08575164614140fd89db0d0e2a64307864d0be21e2c302853683f7138c019812fa2563242091c28f12ce1ffc17082e5006e04c2001caa1154e012c0718aad0d9a2a0c53289bb12ae01245478939186629d42ba85910b1e141416f89db0246294c29f852f07e6189c4678ba3162a23ac58c8b1f1eca53343a8846b1056011426d8863114211cc00181fb05de5422091c5050d9a09a464888ed11d6351c659862713ee0fcc170947b0731038e54c803514ea2a0c53289bb12ae2a845538049046a19ec33c866d13b6294c54784e30d96038c01982a111be23b458f91010eaa11c423782450492040c4fb82cf1966054c46c885b034204bc47e41038fd60b841ac83d107b2040c1e0812285431fac4ed8aa71a8e32cc4fb82e101122842071ca83154e08d433c8a530cda2a3c33d89db006a29d44dd89571542012451f8e19061223ac47989f711ba33c40668b1f220201a40e781d308de038a11acaa10092078415083350072284416e81a5183608d440642a1947e2a0c55389db142200dc15087850a0e034c654818b13ee39d47fb8bf9151d0a8651f826914a614fc95a8bdf151e3fdc4fb4269947e386411dc3ab11e5012e550804b047609a4150811395321444541863515422a9c0248113151e0aac5298a8309c6144431a8a751376255c4718cad147e231446188c7115621e468c85130a2a15342a783f307fe11bc06d85650d922cc43ab437d87e61592155c049154e2a842888a830c6a044c54782ab11c60d4e54186352849044e541875d14a60cd44ed82ab13ee044c65942ab866a0a2c0ac82aa85432a0c5539125155909a60258a8315422a9c89280a68477012c288931d047600d499b819284772a84025931d150629d45478aa70d96122c9898a5282273b3c46b404b8096029c5568a75011a4c745508aa700922a3c365811313ee4c4c1508a5282272a8408996b314a5044e06680691376255c7d98403119e235c58a8b57163e440428981cf03aa125c238858315a5023653a8de3011a0d4c034804d1bc6294c51f87e9154e1e5c1648a111376255ca08972113ee276c190907f2252094ca1685830afe0fd44388f03124902363f485110c42284404c941113ed01363f48511022601340468a988227144447193c314223f442a086212f52024c9b9404d8a8220dc3ce404b95422a9c366879f0a221e842c08a7503260c3ca5e93df0fee5924170804d0cda2a3c50882770b5d012602480290096284408981f785b61fdc3cb4113809200a450881430f3e2a8411d811300961c4c51f81f713ee2f7c29e854114ca294c01c81a513b615bc5c7890715aa52f42c08b2e83ef00a451f8a110f3e4d8c19b8905120e07dc722804f013a23c20fbc029147e294c134853d079607dc02742698052294c4bc845b03ef2e3c4ed4143809200a411d804b0e262ab43f4890f143a00e40468a1128220694bd4860f1cde2d74750818b07be4d1a046ca6502b2238c5fa4049811a08ec0258713036a1e7c0248143142239140c285092272199c217837a8287050c02481b5011a08ec089804b003a412403989fb140215ec0fb4207adf224120a1c049011a08ec0258a8301d3280c039cacf05ba14246c24049836a023411d804b0e2603a40398049150628c44e6801d1f3a1f7c0d685d114ce01a45d289e906aa3c7452b40738f3e08ec089804b0e261b249e786cd269228dc73786530fbe11243ca40498096044c11d808d036a03a4103871304d2012455085d1146d01263cf871306fa0e6c51f80c100e6299448288ff12121d1c6a388ab109633c41f9851501260124187822d04ca09dc6548bdf0286113c737422d85b608b2213c2db0bba135c116d0e326fe10b41bd80a3058101263a389bb0e2a1c5c21d8713045a2b5c24e854f08e2036c024439b8f3e00742e886390e7e34cc516437d8f3e25c429f809d05b60b5c13a8a3313c20074659822d15e6241c6cf4269819606d4074808d0476012c389822d0af628444fd8f9d0fbe06b40348ba513ba3bf44ff422d94ea28bc7ce87df035a01a45d289e71b5a3bf452a42078e26276c11689c481d306d4046823b0226012c38980e913a6276c4e686cd003a272c2bd81170bc2230c5b689390e7e02744e740e981d2284400e81b504d24b64103426981d2280a04ec09d2329081e08981b5140607de504890115a903a61cf81b50f3e023411d804b01d200743ff8ba528220c3c77d40e9836a0e7c3cf808d0476012c0748e350ffe2e94a08942481d306d4089839f0f3e023411d804b0e2600dc0748389071e0e440ff9209085e47ac9a482bb12e21e5c3a182690f8a241c0fb84d481d308ec0468713009600dc0da81130f961f440748787058e398c32e8791133903a61cf87130cc2198c8bb80e9085a062c0518b8324aa1e2ca6f80d31b5a5384482890b10de207474c9732836b023411d811300961c4c05381b5040e0df454f85d106fa28f406b833912e248fc16482d7248227644fa8131151a32cc0a9939f11b201a442d827f07123b0c75a43399502298c3fd86bb199e231446689f51156207428a80930392)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ab4308811313ee0cdc11a86c900423b34379866d0a1a4d1c7518d8d07be1c4c70142358e92000c1328a8f05422ab405787f7147e27dc19b89db059618440898a53046a19240a38e6510a62e9c14842358e92000c1328a8f05422ab405787f7147e27dc19b8611046a0e1c06985bc870f299418780990ae229d211ac3f30e92000c1328a8f05422ab405787f7147e27dc19b89db059608d44058a64846b02bc3a4800304ca2a3c20b80ad0cda1e3c50880a3216502be1328a8f015e14f44308a98814f2cf413f8e0501a607b40718e3b014d02be08987490006099454782a1046a28fc5088a5314ca1d24001861113b60aac336941116ba2e3c4fb8ea1115a02ba155ca65155a064c53a85810f665a344fb423594ca276c3a4800304ca2a3c1508aad1422010c16d866d032629d411a968b13ed08d616d82cf1e3a08d2150c7e91822061a132c7490006044c52989db04ca2ab43f48011111e3b2c0348a3f13ee054c49e8e4684cb044c3a48a530dba188c00182a10556299465d858114ea064c30b82651422022e16b82771952022a155c53d02261d243cf86230556013c50889f717be2f3434b42ab8a7a0a8403489db207a27dc1678dbe8543044c3a48a5300060aac54c8617070e0e6c001879f0c465a3c1cc8279054207a4702805500a607b438880e2873314f43cf8623073227da1cdca9902261d2452980030c2e1cc41c387130e92000c4ed853d073627dc13c903d03d228fc0f6825319620c7c0468b16873714f43cf862307335e2c02742ab8226294c155838794ca0c3c53a858119750aae3a482ab1532000c0f680d30c2e16f2155c1130006188c7c68a990c2e1b1475885070b79044e0898a98854309e40f4955304d2041e0838012851309e430f8e1f00ce0aca134c27903d207b456e8bf0846b2f1403441fb83ae30ba089c54103f6044c43041fb877a150433c92b703f62844557804e83f7150433c812e8227150433c8113025f07ec4fb41138fee28fc1de80030c2e150433c92b7155a0a243298b410c8a0fcc5328147122a17f2071c6c10d8a133424440a79bba023204dca73145e272c36e90ae811b0c541c3838503fd000e5538aa1000624146a388ab009627dc04d803514ea0234529833513b632cc54786851bc6038a046c09b006a29d402589f7000624144558d4715422a9c05389db19662a3c54c866d011a038e54192a501c5029e053809b009627dc00189051a8e2a845538a8f12f23ecc4ca80e2814f026c01a86870226023604d8035011a243c532409b809627dc001890511562ab4026809b14ca029c4bc8a990c1e19b409781e7147e0cdc1668df8845b5c8450841e78fee2dd2097c66d0c1e10ec092c9f716ba3a84057c3f3189d029e026804b13ee000c4828d4715422a9c52980a717661fdc4ed969719662a3a053c09b009627dc5568003120a28fc19b88f08137013429e978b154e2a840018a99009a14f455686cd120e3464024812f027a276a026c04d0092000c4838d1915422a9c55686cd03ce294a026c04d13b637bc02589f70006241445580c10789013602589f715422a9c00189051a8e32cc547812301822ab455386cd0249012e001890711c234644828d4713762a8455380490096276c0268a8f0d962c7c88080a7155a04bc62f8e17028e207c03481d301362a0c0f3875109b602bc2888406815f2a0c55689bb12ae45d4532409b883240f42a0809a814f2a840268a8f154e000c4828d47014e02bc5298fb3132a2992057d6b3014f255c066806900922a84001890711c22a9c0268a8f163e073c01a8a75220211c423689bb03aa4b1447f884b1506038c2bb854e809b012c4ed8003120e34645508aa70092029c529822d009a2a0c98e81591c310136057851100922a840018905120e346402589db014e294c116803510aa2a9c046804d0cda28fc50882d7169e458a116caa7155a1b3409781e7263a59220f3c1e7154d02be553804b13b6029c5298003120e3464550804914ca02bc55686cd025e10640f3cc91150504be5538c67147d02be53285c301c625245bc853d0fd216b463287bb0f31029e05385110a7e17fc0718122814f1a14001890919e2241453280a7032628445ef85411506044c06080ae814f012c3428003121233c448288ab014e04bc78d9649155a2c8c541931714220fcc213412f94222f7ca08854102261ffa053c5a50c1e029c01a804b0d0a000c48288ab2d6a1e5c98b87ff07e61594baa870d095e08b4508404b809604bc11a80350006241413480a71156079c54c92cd262d08d6025812f04d21a1c089823484d31a1c29e85411e862a6211acaa1154e2ab43668a7500963c8400188ff1376255c0248b230ffe35bc728806880970b7c0248aa10006241c4708aa7151e2c7c17188ff109624146a38a990cf61d340258aad0fd2044e08980e28097439c55386cb0f3e012c5298fb3086e2992025d0e705c61d3453a89bb12ae11842a080c10ffe309c508874f00d1000e134804b14ca000c29e903d046a439c54c423585422ab451f8aa7046a2a8454786cb04d252f413c8049081a23ac2d2914484d30a845568aa1154e012c532826900050a860258a65132a000a11ac04b14ca000c4ca804b14ca000c5508aa7155a08d4134c9f726c628fc00d8a10846b012c53280030a7a2a6433681fb97be) (ReplayFast.packedGroup 6 0x2345688413120a351c437862d05320fcc508809324821da2046c04f024a19e469a808d2622034a046c1250cf2013c75c842d0c2e003c0f08025155a06044fb89db147e0b2c54781532ebe01a40058a11072a2c8a027c1250cf2000c30b804f04ae25c4046878b14224aec15c909a811b095c02780030c2e07840078aa7147e049433c818113ee2a3c54189db0f12034c508818b25a202347bf8068811b07b451388210119095e0f0800f0302276c11acaa7147e27dc5418353061e01a419088f1110a3a62027c1e10302013c4fb41e193b62a3c0c089f702a604940078a83059e0784012882f155a13f453241e1824a19e40f08003154e276c0c089f7059e2a3c092800f15062ab46df8069046a14fc4b88ba507760f1c28d80d30006185c0928679001e09d45f3878b085a06da11aca65061e088e4d88a748303049454c8a1105ae28844b88235000504e631a8e00824b003c09c89f7024a088c54c82e1037a0604126c2e1037a000c30b8a8314a62a9c2718a8f24562ab436e8bdb0a0a1e2c6889433090e0934682947b20b109362ba85a123821c4c4be422385c22a64255860f0cda453c00182570a85049609c89f7001e294c4ed8a3f0446093454c84ab0c1e19b45538003024a095e2e1889a849b003c1118aad147e04e44fb8a531506276c5478a99005e452c5534223947e003c5418a5313b60094553822322962a3a11ac6170115088e0128003027227dc0668611044625246978a108447009400185b3153104e64ed8a530066003c541828b059e04e453297a90132088c51f81170f5618d4060830f032616cc01a422395320d5c0c0413993b60b3c529800f0272000c5508025155a08d4547860302a6550c46c8875067e219c11142358272000c0128a53001e095c11a86c90e12036472a8223955a276c1678a831376255c51f8117066e2b04484890b19e22074788928f12be088c12684dc84af04e40018025155a2a844ed82cf14a6003c54189bb12ae214c42c8b7f16da33c44438a111e2628fc08b8337158236c4788928f12be1b6436d8c9c846b276c5298a99059e0a2c019860f04c904e64ed82cf14a600cc0078a83046a04e4556802524561bbc5538a3f04ae045c44e882d10b6207405a886d051a3a6209cc2350c22276c167828b14a600cc09c86c904ae227442d8a9904cb19b45ae864502ea44ca12bc00f1506294c4ed8265154e138c12b8ec884cb276c529803304f504e63cf823513b6294c019800f0272217c132827b9e8a0fcc220426595062a9c2718bdb1d9200b412bc37d153104e63cf82350c220a2c529800f150623cc4398139154e2f6c648802d0e265254b6d4139846a18444ed82cf05161b9c73f8f45028e257420b841f166604e407185050b7908d64ed82cf14a600cc0078a8f02a608d412b826510b206840ba8a990ce634d2132ca5313b6003c547823504ae00cc42f844309ae09943648a111532185c339871d0bea1214360426594a6276c0078a8f046a095c54c89db02a60b3c52980330ce634d40ba81a110a62e8c76b4257955a00cc5418aa70483138c120885f0885090636e815311ae18a211aca83004a48ac553914b147d06065328a5315062a9c00184e303022ab40608c050c222a64336913703c7230c656418191c60a0c5478e8f14e904961298a83155a03047bc8a990dba2a3c33689a4822700945568a6516962db46f68b8113ee04e41878a75213a156c84c40b181260722057ccf913ed02b68a784ab1a820b9a007c00f015a2a9c12d8a98815b2a64089800f154e1fcc3398bf72f52183c8a18b5d1422062c15c80b10f15003e0898a5313b61d240018265151e18441508aad015e1fdc51f80ad0a7a1e442f785fb0f1a29941558b8f115a049400796890c860fcc9ee85130b0229d40c1856a815b02bc3fb8a3f0e92000c1328a8f05422ab4308811313b6060400b81e313ee02b411a86c900421bc433684211d4242bc3898d20846b02b40f18181002e02bc3fb87490006099454782a10c22044c11a830f050a07b44de86c101c64f742668ddd0aca43a43a2423583c606043a4800304ca2a3c3088113046a19b4322813316b908d60f187490006099454782a1015a02bc3fb81930f0502b63a4800304ca2a3c1508aad015e1fdc51f81e313ee0cdc4ed82cb0302094c3088257004208d40a3895d026604dc1208a11015a490c3c78d22848304dc4de86c1099a1d1412090e9200a367212bc9f7151e19b4241914e846b0994547874900061844324841f015e19143c796db0302005c508828101c604ec16141e3830202bc3fb8a3f0e92000c1328a8f054218440898a5313b6003c0b0827b0c8a19243c79263055a0c7c07c82350a4a2c9450881e300660b4422a817519822dfc4438be3062108d63088649002e3db49ee89bd269506060578749000609945478611046a003c12b8399061e5b6c0c181811731095e06985c30ede2c943c7816904ae192420b8066873329d43a4800304ca2a3c1508235015e1fdc5568a650b020e6433682ab947e0aac508439994ca003c05787490006099454786110226294c4ed86430c8a0fcc0a38e651826214a007c0af0fee28fc3a4800304ca2a3c1508aad0226294c4ed86c900423b34007866d0b8629d45328581171e313211ac9db015e1fdc51f82530e92000c1328a8f0542)) (q (ReplayFast.packedGroup 6 0x13e2a18a830f3e14fc53280c11dfa2dbc1e28a29114e22ac187884b120a29d42a78169142202dc18f8bce809b013455582a116da0cb40ec879f009a013c3d291670942253c00e8a710b0e08d4551833d15b228ec14c8371157612e436e8a8b05160bbc9b286110d922be471185c515290a86026804f059a28ea14ccb6d03b21e7c026804f003a459c55186dd15160a2c17793650c2228ec36488652a32073436086c50e6a388c1668af8851b1f94716828c809f01340278a950fca0d040e187392ca50a563f2872f03850a363f281c328ae1cd40ff41d983b2013c0268a0d04cb1f8419241d984ca0b345b6804d22ce076430186c9174e2ccc0a38ec71529076602787e10e3e0762132c04d147508064a788fc83b30c1c0268a0c83871f2c1c089de81cf1844a2040a183aa1aaa027c01d009a2db41968e430f490136027804d16da459c30180a100522194364816301ce1b7453b8f5d14d1058e01487db02c5013e02780a116da0cb40e18a75213a29920e1c0a116da1e7c014826482c72dcc38f87cb06de042ca8c85d3039a132c36140a1809a0074050800b015f11ec50840a1803a064c027c04d151e2db402794b3154d013e1e4800a809b1e7c02780a1003a002c05781930a7a058c1e4804c82c700740c9800b0d0e1234308864303c22842057c0a1003a013c0b1800b0d0e2e9c196879f03b214f429f80391422007400580af0402070a0ecc00b14ca03040f39690814302840ec8a00850b35f428041d9865a013c0ec80290142058c2bd8a0283b32db45a5879f14ea05a429e88e914c902860278b6d065a1e7c0508a7502d2427429e8a648143013c5b6832d0f3e0a2c01480a103b2459c3d28daf0d921fec70e861103c22be432186870ee1078620b851d024907665b682db0fbe32e48a187df00521e946d78e1d017b394c9f040a1805208d45d38b6d065a039c33f87db15621e5c16480411666051c73f80a114ce273453d8c51017a1b243d485851e0a11c41ee8f8114f102f67638a7881432e9c599814716da3d748b386c91d8e29aa027cb6d009e2ef4005801d0052028433f80bd01cf29f47ae8a6e817b013c5b6832d177a002c3d2857500521e7c00e87fb222a028c8b386c910ca36bc70e8611024a034c22580bd05922be420f80e3039a04ec62382fa817b034c30880a3003a02f471d80e30c62107c15f81330c9102f60e6813b1a460bea050c04f177a002c2fb8029003a2e9c5b6832d0f36336c164829522ce1e945998daf0d92051c7768e1c809f2e9c5b6832d0f3e02843ca879b0592459c3d28b3305261b242ba8147012619143c2860f0c2214cc0c9804f0ff61b3401487f3154d0286050823510ca2e9c5b6832d0f3e19fc343800b03c2459c3d2802909420a142d48daf067a02f4149906b0c7228c205ec7a50f3e1fec2ba801f0126039c299882b1022034c431884902520764501885101790a16050828b20f909ee1ea826f20c201c40368658814309d400587df014109d61728de684cf099c16789c884cf0cb41498b33051602649a142658ff633e211acb6d136626ec5be80291eba267a0b1cb6d19f102be00e8a11003a002c16e80af0d1a1dac0c991e3247e00e4100826713ed02be00e800b2786007400582dd046a168c8f185a10b3202bc3cb816304ee45943ff4235803a002c16e819308ee0edc3a685fb0a8502be057801d00160b7c282923f1e7a00e40ab8a98815f15d400e80cb046a2ab40f086b300165c845de85fb04ca000c308802d1ffa190c29380ae84cb0074132800b1e2609ec13a89f684f70b742558af5032509d6005828b04023bea132c01d00160b74187827f0a0a2bd442b89f70402000a11ac1e1046a2b8c00e8f35006a2aaa0f0c01d0d6607840054257ae8a002a0f0c6870d6502be00e96db02ca056c570830f07e602bc0f08904846b00742ce85a3046a183c1998aaa846b18ec00e970b00162aaa0fdc4db0bb907864559316830356643da416996461e945564139804e495414f40af815e28a200bc0170c3e038a092c0a30f1502366e286b6809f29b42c08a5c804350447208bde801f184492e86ef2c12190c711841b082201c44d080e28017276c0078a83024a013c342808d154e000c3088123004219140058c590fd605a40669537027201a20b4c9db011a049402786850006002c62c87eb001e048c11a400b809e0494342808d000618440108645028e190c208841b001e048c4ed8aad018205a44fb895d059e002c034830f01c505a60078125009e0234001812314ca184434280210c86104420d864502d201640b0809f155a03041f98513115624143d2831f03922842010c00f024a013c0468003024629943428a830d920084377802d155a030439f8905121222ac67890bd262e28444fb83f32822109c3ff41238c221a1409186ef17a10236092804f0d0a02344fb81810a7e10744b385c321ca1c242348d6309ea24320c0c00f009e395451f8025150603045088113822e044c666408d809e023472a8a3e811b0094556804f024a003c19b808d018207ea046ca1112ce1074147853f0d0a49044e1846508d213bc3b984391681013e54c89db151e06044fb8153001e078451f82cb009e00945568337011a03042af408d830227dc0f08a3f009e0094556833713b60b2c0928679151e054c29f8971174a) (ReplayFast.packedGroup 6 0x2db405a82c905a20ab44c3898f16c60c7c1ac83b5136e450c63b9748805b0c7c1ac9285131d0046008802d016626cc0d689ba816726cc4c78223005a26dc30b807b00ba016c01f803b00fa00f4059899f005e26bc06797490dba1d6c4758b6d061a24e44c5899b04f2131a067c0b3044626dc0168011005e26bc4cf898f0c2e033c4c98123132e226c02a82d1134a09ac94283ad0af60c9c1b7899b2aa2262a091c011044626dc01680b3019e264c01789af133e263c2c589a4819f00bc4cf8617018e265c2c585b12ae1031e04e872f024502ce4c782d1005a0a744d7898f044626dc30b826b250a0eb418f832706de262c28d8987222207a40e48afb016500b611189b700f6017402d803f007601f401e80c7135e00b4ba486dd0eb6088c4db8983018e26bc01e803f00b6017401d802d2e921b7414c402d82e6088c4db89830022185c03d8079019e0c7c016864503fa082c3648ecd0cc626b41a3898f0f460b2c2ed40cf819e00b6016872f137500b60b980110c2e191401681190d8d033e06389af1306088c4db80110c2e01ec03c81fd0cc6033c4c78337059609ac1d741fd82e6004430b8dc8819f185c00883b102e6065c09d818f03fa07945e780cf0e621ac46e5864b019202fc79240cf8c2e19840678ecd018602fc21881fe819f192c35f83df094a033c8d141fd82763dac0f740c782e6031c76289a2818f031c4c18223136e004430b81971a6a0ec40ba813b031e08bc10b898f066e07f210bc223136e004469a8175045e214c11a898b2de226ca0fecb7f110e0b2c94240c78e3a260c11189b70022185c02e805b007e00ec01e82572e92085c063825f03fa08ba12fc31f00f601e44298b7f046a221c4c58cdd15ba0dbc1a3898f05960e9a10bc03d007e016c02e803b0022095cba48223136e3ae469a8b1b07ce05d40db822f1316013442940c7807a00fc02d805d0076004412b97490e3a260c11189b70c2e085c0ba822f10a608d44c5831b16361b0469c80c7023108be0a9807b00ee0b3c0cd4217802234d20b9c9830c2e065c02e805b007e00ec01e895d045e5d240b781730266085c150825f135d0a8611189b70022185c03d807d0dba198c389875505333fec47642578c2e1b9c12f422f832e257411780110c2e26cc75086630e5e000a117c6411366065c117801d001508be30b86c10d8a1cc471142238446268c008819713663164116c7d30015088e00889b3045a263c1688011136608b44c78223135e08bc1359285063e095a135c0110c2e01ec03b8885110e215468c81a316be3ed212bc07b00fa095c364875b11da2154771814703b5095e3db824d8fa6000a117c011136608b44c78223135e188c30b819700f601f44c1830110a62dfc42a8ba7110e23b472392850eb63ed44c5831f0d921c4c62e87bd0cc21afc5718dd4845b0e844c34223804a26ca0fec1751a6905c630b871d0dd21b0435f877b0ef2159c11784a304da2d6462d4011832e00440b889b303fa223c23f877083fb05c400882c90c2e088c4c1898704ee1e2c2ea81fd06b248ac2cd87eb26e61adc07d90c884470b3c0084171807a00fc02d805d007605c4ba4807b136e088c4cf89b30ce619e44d789930dba32244758b6d12722df2111c9b7136600f401f805b00ba00ec0b8974900220b2403d807d0ce619e44d786dd0eb623b444b822d0f32088c3fb89830596263a116c9930a7a55ca111d03d03fb0b444c741db992e261a008c9b30cf2264c33989af007a00fc02d805d007605c4ba4819703b6260c180885310b221545d3885f19e223b47858403132e07f44db922b131e391c4c58011266107f603d807d1fa5076e4d98679132619cc4d7803d007e016c02e803b02e25d2403d807700fa076c0ba81a310b2215442f8cf111da3c2c201899703fa3f4c4db41fd8eee1fa499841db9366076659d898683af1fa448841ab8eaa21dc05a41718cda26ca097c277130d02be3c583e9086613244b183f0815330748df404b8c22140a001c003001602a40258bb3147e0cd455680af066e1504532847714ea075c84e40af8016000c02586910a8204ba001c04b001602a4057868703561fcc001861102e227dcb5b81db1e862d220b8c04b03561fdc51f80af02e22ab419b80a914ca0264166838714523c74629880b14ea1b241f98565032506ae057822d001505c6005868700961fa40128c59000504f63f48796815f002c0578a988153002c025853d0151017e0fe805e8097002c02580a9827a2a62025c00b009605c44fb83c900160ea405441138b4e3562054ca990016000c0d5804b0a7e02a433d8039022505c6054800b153219ec025853f00720b8c61d80030356044e4068a108153002c54c867b009614fc12b80030c2e02a44fb87fd049902a654c800b05ca19ec025853f00720a2c08980a908a5044e0898a990096095c001861700162a9c172867b219e14fc52981710aca191420b81a71ce905c6364802d17b5044e54c804b00160b9433d853f0072306c50840c18d0e2bd2025ca83001629942a18691066a03040258a3f16de27dc50881130041013e5fb87ff024d012e2a1804b151e002c34885ed00160cd45568a83154e013c1db8a10809f29940c982228097002c2a18335155a013c4fb8e55009618441c9416985ca1fd4135868d16b635b40e5813302e1))) (q (q (ReplayFast.packedGroup 6 0x44372431b802210fa188c01107f50c060088f0285df004460b42df8022421a15fc01115a50ac60088b308557004420242a180224b1214ec01122e90a660088e50829700440a5427180223e6a135c0111575097e008883284b7004440342578022204a022c011008908d60088ad8845f0044411422398be2a345318ac50c55085e3bf928704d9076e38f8e530ac626120d5c1090c79023600e83590fb202320b8c67d0c2e09c20b4c3591da622d41ec82131da5054646185dc81cb0eac42c40bf8cea300c1198b7081170b5c3c48785011642ca042cdb714a901f60f681e5019202fc23e80588057021403e871d0dd2185c35f80e5004a275c52781510fde2cdc4f98e57005629820a8c6e90fde2cdc0128a8b0f6a203c62c8b590d06129c43e4085804a2a5203ec71d0fde19d4374910d02e101ee537802514e101e6300816880ef283c02ec9811409016e33d86170e5e00fc56d8a0f0e5e185c56d801d140200a439790490c2e2b6c4fd8a030af6045c2f088c316da21e42a6846b1b3e1b242e2403f8cc20dac0a8403d80ae26b201dc27f2629004601e803b007e016c02e8c85002225fc4d9867b137601dc4db87d30f2e0b744c3407783b6263c4dd89b30052267c5be857b00ee30a403c4077936600444bf82c905c6260c847807680f326cc4dd801112fe19ec03c81ab132501e65be89b3137600a44cf857b135e01ec10b8997002225fc33d807900fa45744d180850bc9085e0ed89b3002225fc33d8971007206944c3407b936600a44cf807b00ba016c01f803b00fa00f4389872f2e961b343ab88f319e255c20edc9bb13660044824897e83b30b9456f41ab80e6261a0cfc7392521066e3c28954832f06e429b841f082e3bc449340c58fc2284c6b5872b018905ce3448167055a1e1c5f294328187030c02c416f9a96028a097c5090df9048e3448c14819f028c20783a4816b09dc1ac932c815309dc622401180b600f402e803b007e00446424077866e4a12016c2d719c9004602e805b007e00ec01e80112e9601dc0978983016a263c4d9802d004a26dc19b8173250a048c442814711f100b64d98011009226bc05a898f025e260c03b802d0f121e1c01e805d007e016c01d974b032e3fdc06789a311ea19b440e92850642262c9268b3d015206da05ac9b3025e260c03b803d00ba00fc02d803b00225d2c05a89af035605bc3ef89ba82df19b40218986816b04bc4c18077002219cc01287f5175e17d40b789b7016a150c4338025136e04bc0168787032e2d740ed8ea122b619047cf416f80ee04bc4c18025136e02d44cf882f03b6265c0a384fc825f04bc0164077805a0b3c0978982805b26cc008803d007e016c02e803b03365d24016814700ee00f402e803f00b600ecba5807b00fa3b8c4298855174623b462f89b7004a26bc02486cb0ea901de01e805d007e016c01d80112e96066cba4802d028e01ec03e80770ce626bc02486cb1f321d5203bc2c90f2e088c03b885919e24cc203bc19b005a051c0cb807b00ee067c0ba82170c3607640b74217a5a20b3c1688983130e54fc4c7419b802201dc03e8217132626cc0cd89af009244ac7da422385a21fdc4c7419b936600b40a389bb004a26dc307807b00ee01e403e80290e4a30a45be899f1a420b242bd81750336179210bc02d044608bc4d982171cdd08be0a3822e833733840cd422f935e19bc307807b00ee199433081750e26067cb178fb4844700440cb8223045e26cc4cb89af00f601e403e800b009200a45be899f0aee177c46288c71156346428983f316c2194a117c223135e19bc016860f002201ec03e841d1e3e5d5436491b9136601245d28971013a14fc7a382c90a72034c3ab82a9026a23b44c1886f120626ec3e987c3077226da111c42d0cde00b43078197136612ac0fe82170cc63a8409986411dd625ac0b542178e4a26ea0fec66f174a02743af8f1e805b00b44d941ab80ba016c01f803b007a5d247d88bb9196500b601e805d007e016c01d80112e9607f44db8025135e00b436486cb0166268a016c01103fa26dc0128049135e00b44c1807b00ee01e403e8223042e267c09e890f0592265c04c81aa844700f402e803f00b600ec008974b00f601f43368755045e5d2210bc1fd136e00944d78011019e23cc6788e5883fb00b40edc98303fa267c01e805d007e016c01d80112e96048c0ed86730cf2085c4c941db8022260c01e805d007e016c01d974b024605cc4c781fd133e076c4cb807b00fa088cba48867135e01243ab822f9f1232ca111c98303fa267c008803d00ba00fc02d803b2e96048c0b9898f03b6265c600841d1326085c2fa8986842f26bc0248caf16f907f601e805d007e016c01d80112e96048c1678173131e01ec03e80b5135e01243ab88ed1a8e22ac65989a30cda30045b583f3189e265a0edc58b1f2255c205ac07700f2096c4cb8099016a20ec5a582352132262c187899a82e70cdc16590ab2509048e02e805b007e00ec3648a170167183c7c7402d802226cc05982b105660b24170831f131e4a140168887136e346401780cf135d00b64d98011004a048c4d7898f019e0b4447a881d005a076a091c359274902ce4d980110166033c4d78025005e26da067c74900923ed2059c093136600f402e803f00b600ec008974b00ee01e447688eb107a) (ReplayFast.packedGroup 6 0xede0018749073e2e3411989e700f6272c16780a714d2054c0128a7300061f6caa188d910ea2ccc034844102ba0eda119c23314d50ede2338a00846700940178a7283af1b7412990ac82d310148a2413d95921f1a09cc0250fd60b841ac8169235203dc35b407b94d601ec52183b7140101ee232807b027a299c53580250466295409c8575014e29a400187d300b60efc0248c8c827b29ac33d846503ae04f2232c233027211dc3fd4233846629aa1dfc0a714d21b2436e87b514e508ce11980a7024e1192119c47b13ce0b8c2308039140229ac61d867b24fa0efc60d8233101911ee053828b14d6119650081578fce25a40ab413988fa04e43cb81d785ba280209cc1390fb6000a09cc47b03ae2954535813914ce14f41e58a008273075c52a846513ce29ac33d8139121233c45378483145e0b94656847e8907075c52a846513ce29ac33d8139121233c45378ff1148648fc500447f9486354c814446588ca30ec535446588ca11de014800288cb11dc232847b849a29ca232c47708ca29bc0538a690dba1e7c0eb8a5514d6299c2308a4308ee24dc1cf81170ffe0b7c02d8b6d161911de171874d14d5075e0eb89e714d649dc50041d9a28201a20ebc099014e29a423b8a430a3222b44588b4b15e621d4461847b145e0b340ec8a7300f63ecc7f88a6d14ce075c18f829283b322ac48280a714d2076419b868d20f629ba23dc0a714d2026423b8a430a3211ec53981d908fb19ec535447b814e29a404c8477148614644568af32e8a29bc7d98a6d05ca14445aa888f0a8511de348847714e611ec17290ce88f711dc539828b140244143f48db688ef1a4461e81d99156241409c80031562280209cc0a714d229bc36e89170006076451740a78272029c232ca2f032b1f7c00140e583922802053c139000600a43ed80e514861a140ca8037014e354c20e884e880b0b5c5004199aeaa190c234819918321c320ccc64308d211943788f4c814f000c0148a6701ca290c52a81390fa61a145398199226e000c0148a67014e279c09c819513961f6c537888312620ffe1b791b08333183c5354195814e279c0728a430d0a000c0148a6702721f4c53987db073e2e1c171816708c25a240b98a55032a0c7c22e86470c964b543648093033103961ff8a6a805b0b5c01690f3028e034c072886c87ff000c0148a67014e279c21d803902721f6c53784e3073e183c3368ec1139600cc16882f50f8646c20f9c6af007206520e5cf7d0bc9029e50083ff14aa029c20e841714d6183c33681ca814f04e400187db14de00a453387d314e6029c336856518021b240a38ac1059a045c482890b10de207459996d3251e01a46e789ca814f0ffc52a828b0272000c3ed87d3073e029c23b8a431aa61a142028966814f00a438980490c22112c0f980a72bc511de09c80030fb629bc0148a6709c61f4c5398337104a1b243668a6d0c22190c2c9868713950ffe09c80030fa629cc0148ded14cd08c6342853f07fd072e0cd8124838f25748b4419582ce1a1c17181c7039608c47608e09192e0652239c11719d904e609c8002888301a46cc885d0f9104e653581390f9a2edc1c08a008273280453591430592183c336828510c200a42208a2f2e4250444f387cb0c7a2b9409c8ea300d20fcc0f0832110162952233c3890f96134cb5195c902123aaa22ac6110cda110e22188d288a702f4500444994da299c53780490d9a324221bc66d1a5a06b4430860f16ea415421b8b69031e456c750851d1115110e1428026888339e4535443f805200941bf8ee488731b2ca2944378c1e19b45ae4427945e0c844e5864f102d104e56586f71af2364c6ca80d31ae249a2071c7b50f6e03f46bb83631d12082c6ca80e2866b304419a43d59b4624821e6c07100da174a13dc37f0d720b6413d426f8fb21ee43db826f28121f641e68d730ac217acb2a43cd8fb21ae425a83cd15162de438280f707aa283416c931a879b188c6c1870b0ac20f34506426f8fb21ee43db8d810dee03dca0483d307aa283472982d904dd103e26584cf0cbd0406038873b02010cfe79c8f51103104ae19f812a881b074c0e7831a86af0b9465c41bb8fb63b82081c6cd078102d61ed84950a620d5a044c02505ae02d43f5810303760222205c0451125101e14082c2880b49041ffc41d08ca11a426184391fba46921fdc7db162213ec262928087eb0e043e187c509a90fc64a288ef1921084e3f58212878700a439087d3004a0e9471483c287bb119c4e843d9927e0aca1e8c0710e563c021e7c05716a1044e08980348427040c5ec82131af10f263978e26878b019c29943c189c6368464843bd80e21e2c8ad92d082af055c91f80388777280c1d6ca0513f6282c4e0914b13f90ea63f582e6874f183c62a842910190e962e981ff28521f321cdc3cf0bc50e6629c85351af255bc069419b81a6062c0cd4395870e034a1c9c2e512ce00e45ba825529565ac204bc213012d06be3078c290fb61c94446811f098606ba1c3c17f1ce50bc602982f1041e2ba2063c60f17a216ac06391b884ab059c87382e311aa14ac12a4381871e25da1bec6112c1219221b5c2870c910d5e24a840a86a7180c3d04347803a000a19fc3a304bd0cd67458687030d0cce2da8d7916b21c143db405f84b608ba008c01100bd08060088200864b)) (q (ReplayFast.packedGroup 6 0x28f43ed8aa5043e00b42f08a0f118a01cc19c885513b200dc0988a8d021e3fa430b872f172e0672109c21f005a00a4540801d174a1fec5318a0f282227d4667821281cb00a423380e4817b02f41bf87df00523b9210fc02d0cf22a5a0d7c1330321043e0248d8a805b00b4b65810f035e00b42fa8a0e835f043c0168a9702ef00a43928595079a0fea087c02d0ce62a5a016c10f152e2a94528802d00522a043c08177147a06bc02493490ea223cc678883e835f2a5c0168a8d154a00a402d932882ef1f7c0bb8a9f0e5e08ca0bbd04900522a9454687810d3e01240d78177163d06be546904913b206bc880817782ee237a0d7c6cb00522a0400e807b0af215f44a98471043e2e8c47581af0ea9087e365814b0c5106be127821f0635043e54b8aa514a200b40148a81035e01249a48fb7152e06bc0248a9f00522a04528802d0f022a9445c88c70e521f7c824827b0e721cecafc85df021e283c16d8cfb1f9e0f4a13dca9720922a3400e807b12a63e740bb806911be2c7c88081d5039e11b423882a10a9d08ce3e5837f141d06be52880290e5e06bc46387290fbe3e745a98a0e835f016c4ec803300521e04296402d952e06bc4ec8a51154a00a43c0802d13ea19b43078b5d02ea3a841f98033059e3b2444e885b1982283c109cd2d147900b633681af13b229440148a81035a12ac51e8aa5042600b4507421389562a9433681ad147a06bc4ec8a5100522a0400e87fb134906be54b8029003a084c5318a810ff60d5c51e8687035e03ec66789f484270d5c343802904662a5c30781af00b6377c55281b5042508ce20b8a970c1e1a1c73a8185141d084e0148a8114a2138c01c80d70736091462a8a0e83e707cc4df927913c107ce02688eb01aa17220ecc3cd0fa106ae036838d0b3d05ee30983e10c8505a617b86a882c71844336872f1b3605ec7378d211a16468c35f89630d8e48a48d690bb031d04f620e853f033104e619381d8820f0dbc17d40fb82ce19ec5a48ec11802095422e81f281ef19ec3ed82dd246201cc01c880c81cb1f343e4838d0e560e9206ac6b51922271a05fc4e31922532422240a785b225b204dc5b7179502562da8d790b46480c06a88be810b1a3c27a8468810719d439280bf250101ee0538a6900f6272c001802914ce04f4537809b14e61f4c04a8a2f04a6021453681430d963fdc3a989e711ea371440e80e501061ada072c09b14e60214536813d14de029c534807b13960254517800302863fdc4f387d314022eb4a08853f06ba1a5a042c13d14de01ec04a80030052299c04d8a730fa6029c04287770b4e279c2138068810b000c014809b14e61f4c04287b90d6e03ec07b80e513cd03de04d8a7300061f4c04287b900521adc07887b70d9204f4537807b139602545178253014e29a40a982cb01ee0c840348bbf1401021609e8a6f00f6272c04a8a2f04a6000c04d8a730fa6029c534831f010a1b2437a8ef113ce054c16580f798e622144768cd8810b01ec0018029013629cc3e980a71d122c1c2e2808513ce2804045d6711152022a042c003013629cc3e980290f6a15d404a828b01090256001809b14e61f4c03d80951c7e03dc86d8b59160e171422940f78006025404d8a730fa638fc749813d00521edc35b86f701ee09ec500409580f6272c0538a69000604f404d8a73011a279c0a980290fa629bc5368cb311b221d408382cf05220c7c3db87b91cee0252083c003013629cc3e9813d0052029c52a8107063e1edc6c186b6820f029c534813d14de01ec001809b14e602344f389cb14da32cc46c887502a60a5a046c0290b36084c09c808c813704f453780030052029c534879f020e05a452a87fb0136279c0d68cbb148619e4535409b800600a43cf81690ff6295404d8efd00d1026e04d8003020e1f7c03d816282d3026c00181070fbe04f4537807b1396029c53480ab13ce0b3c6df806902c73e743978452815702ac3ef81ad05c2510c0b1853f0d2e009c1c1840f0fe1041e09e8a6f145e029c53486dd000600a43cf8a67020e1fec480873e820f28bc03d89cb014e29a409e8a6f11ee279c129800301361b740148a6702d21c4c0d58c891aa608bc1938069020e236440e83ff1a5508be22c87a2820f09e4702831f0c52051c15682b3051202940338269020e146a0d5c2530dba23ac47a8b6d103a0c343d18d2b00d20c7c1b782792aa60c5470281e900ce07940f583d482d3094c93c8c671b1a01a447a831f04f220747028d2b06de0c5c18a851b010e0794490409b827a29bc0538a690dba01ec4e58a6d0092026c4f381ab145e49e4633806911d609e40b441ab827a01245368a6f014e29a4001802914ce24dc0d5829d14a906ae001809b13ce058c0349443014e29a4536813d009229bc36e802914ce01ec4e589371aa6138c2248033104a470447688eb06620cbc2c78d47112e23741178627117a1a9444f906482c71f7c0148b672e9e06ac7ce409b827a01245368a6f014e29a436e800300521e7c533807b13960a2c659809b0872233c5798a43162a241c58f8d3f1b5e1cfc1a981cd06f20c7c1dc853f0aea0c643c49596827b01ec4e580a714d20094539823313ce0edc517813d00f6272c11989e7076e28bc0538a69004a29cc00187db0e3e1f2c0b18cbf00d1058e165897b0f8e21ac3648b4502c5) (q (ReplayFast.packedGroup 6 0xb7a119c4e3075623cc6374229956e27ea104c9fb0052280c08b801d140215ec00289ff140a48e45058f171271081e13b8aec84073d4c5f9409b81362dc454a409b9af2084404d8a0d070207de2a38afe83b347ec8fc41d1871a0e2c0ff872b0dd22bfc26586c306061eda0d6c3810f990626694872516e214a4267838082c749841b981fe8287272c00e89da81f71e843d2833b0406127c19240e5946a039452d802914f2045c00e8005152e1f4c19a8a6b0aee2a4c77285e1199e0dbc46689ed103a3c8449889d081cb28d4549802914f203943cf87d318220a3c0a18a4901f63fc44638d19212a0f7207dc02914f21f4c1478a4909c6304408b801d14d6250c2ba85790afa1ed436483c3073612e415840e5805229e400e8a6b152e15ec54b802914f2045c2f08a93000a296c46288c3118e215444b8b6d1a3230bc4f690eb005229e4308820916825adc52489d109c637f2067c46d0afe153202ec2b50a66017429a407782ca3c3202ec4b10b7e03c457b401783da146c6ee801680a35d5c1bb40218c1e19b40fb8188800b11dc0024019897612fc8e0400580a2281c010800500ee014400180cf0c0600640ec402180ee00140288003004214442a18cdb00ba282a03bc00500a200842c5879f0ce619e403b8a0a8033000c2888019035a510c33c85428033001407d80510042006433986790759006600280fb0a22014400180210b1608cc00e872f0c2e07440728662800b03ec0288003003a1444336860f000a1cbc22a81630f8a0742002c0030cda00140d684ab00a200842c5801907e6144c5a588ab118624141fc80e880331e7c307858b1bbe08a43d04005800a144400187df2b9619b407d803700a2007403d80210b16277410388a7169622ac42588c3120a153c2ee909d19f202dc26b831f00d21b5400c8258840f14442c590e0800b188c07d80510006007403d802113ba0b9c4fd83371852001450540fb8a220144001801d00f6081c1ab80fb13f62d344ee40fb895603ea103c00300b619ec02880210b16081c0d6823386a608a648089fa840f000c02d860300a2076600e80210b161444103873e83a300740ec8663031e456c77c41c98fb62dc202ec58b00b903966e392c281670a6447f405180a2000c00e807b0042162c28881d1039242743d0831f0d9208a4059825d192e45044d094db0e5e3b72059c0210b16000c028851103a20724114801d00f61e84364909d063e1e7c30680e529c224e416e89b51e56257405942298f421b241ba41d185b617dc2a1867915bd0726010858b1a6503965c994e081632db43d2405180a2000c05880210b1614442a180bd08e628d205ec2db0fbe2b7c882868b01790146001805113da0cdc1148a3480a304e40d98a34800b162c84e890511fe2424455884b19e220d428a85130a9a153c0fd849d195a0f6c20480051122211444f825b00a211d438b81d1102902c6001801d00f600842c585f7016242744848cf1196e28d2058c0030bee039400e807b0042162c3cf831f01620724a6f8f2b177e02dc2a7884b0c1a23fc49c41c9827228d2058c31f000617dc00e807b0042162c0e488c301d202c465688a71096153c05b8bbf00d2537c19382d712ca28aa0e4c31f003a01ec5b688790f4215342a786c908d602dc5df94df29b62f7c64b863f06f902c618f8003003a01ec010858b254a32dc28a80b113c103a665b8a3881cb4ecc00180bb00061f6c5d694df003a0084288879f15621dc437f858b08e502ee3ed80e480a3036c05d402194060724074802100161e7cb9082330ffd0086501801d00f600844f4824f03921a142888d2d15fa2e84518402194060724127868501d21e7c028823300410146288824f03920b5c34280e90c4629f421d893b003a06b403d8dad146204e484e8905120e23fc48588ab1096207428980510a9a153c1ed84950126036c20493c12c7a22444498147139a2114022825305a21b7c784820505ee02ea0e4c24f0392098633c8a78839329e40748a7d14ee1b7428883471b5a280c0e489e9187a22ac4828ac30f5228c4114c32d2de201a20e4c0e914fa29dc36e8511068e36b41278a030f3e09dca0882d719521e8448288ab00a2024c0e4897500e649f41da804e819f016c06740e995061f6c28880e9032601ec127868b0f2e09ec5188a0305ae08a44f440e9849e1a2c1448a830fb62ebc130844f01d2020a130c7db0e4a30a413087cb0576280a144c24f0d1609ee2fa8a0284eb0d1c03d424f94f21444001824f14fa1f6c274424f84ea2a0a119ca8304f6093c119427b8d0a34b45014275803a14446d68a45197629dc119854314060b5c8a78a78849f144450a4233803a299c28889e9169a150c51887df166a280a10fc69716a607020c4c1e70cda2dac0c4421388e211b40e782be8193032418b419d8c2e2cf2087c53f205100b60168aac81af09d4005402d805a2a5a067c01d0c2e1cbc3318661085e10b471c809d846e1a8a016c21f005a0274067853f17be283a067c029005a087c10987db0fbe035c51e8aa5003a0ce4507409d805200740ce85750ff6033c30b872f0139033e014801d033a1fec507802d12e2084c3ef87db043e00a4039924117f2043a04ec02d0a7e084c3ef87db043e02743318a0f00e6033c0c5810f01a62bb20cec0291502007410987df01ae) (ReplayFast.packedGroup 6 0x1c7c3ea81d10f9508261bc8d9a83fb0d243ec83792e9e1f2c578863c83cb1f64377880f16b22c1c20d837c83b31f6419981c28307112c0c141c38fb24a9a04ac5b7012906ae077801282831cbc30f8aed25660504715823c835304240d541a38faa2dc20ccc619253610c433441838322312a0b4c603225d053e12f83a329a904f615982af02ce0baa03bc68900ed020e27c87e1010504b60f5861119b9049e3c280d30a0e05fc331866928e6485a061c4f90d021de203ec1eb03ca01f40ff84792342030a08dc7e50386343ca2b873903fd033e0698b7b019d044e7548802822309fc85b410f8fae25041898c230f9a1cec75440e39eea5052070c01d00f701ec53840c78c1e035c063878b0a12032a06bc66f0c1e031c8d2853f141a19bc307841d01ae09dc1408ea281af183c3c580c7883a10ac33780d701c2038c0878539018e2832087c53f01c22832071c0e103fa2832070cbc7083a10ac3378c0101c22d9430780e303fa2fa455540e38f12038c06b866f178e10742158c0101c22d941cb8037021e14fc088410f883a10ac337860f073214e42d5819881af1e24337860f17a22f1c20e842b180203845b291950a3e043c06b80e30a460e5c069803722d611a407c84ff0226265482b82ec82275b94397800302230bb41bd82c6821f10743b0978481af2f1c33780e101ae043c50640d78a3e2f1c337841d0c1e035c01b819881af147c33780e1178e283401480d70ae5038e161841d085619bc600818503162d940698cc481c3107406981611801033e06983c48197016c50640bf83b23022046c6170885016e503847700b6038c3a48a11003a02344fd80cb141e1f4c05f89ff174a03841dd40bf9402280c02d89c1025a333c65b89dd118623340668879103a27e42a780ab92620bcc74c408d9422007450080e3140602ac02d89c112460e0c3ef8027141202344ff8005025a283c64389f9017e3c6c4ee835521c2229c018884b029e05242a6854f019e11c415040bf9406038c508808d0fbe27f4ae58259140902363a487df01560e0c6718027003a28045d289fd011a283c2bd943b078102363ef8ba5003a016c3cf80bf086e0232087c97107522e92071ca0b004a283c0178a110156016c3ed8c290e4a494417340ad919e236414c88750aea3b7c14840ab815627fc0028477141e038c05689dd1e36150c10640ad815627fc00284771406038c5078283025a1fac0568a0b00b6270461e88b1169621d44618cad13fa19e46108a050c1e002c1d28739007d02ae07180ab073a2e92055c25b015a038c4fe80ab017e016c4e089dd1416043c50280330481043e0568a0b13fa02ac07180211406138c307866d017e016c4e0835513ba00cc4918b5d02ea3a841f98417088a4d5c44a889d113212e45b6885b118e0cf40d1824904e102fe4ee8a0b00b627044fe8033141e11dc3f58e57140628240248439140a19b4307886116ba3a841f98527083e02fc5ac8fa88157038c056805b0156283c0ac82830cda023450840ab81c602ac336927a815702b407184191406016c08780ab1421043e5058a050dba0124657824e81c711dc05680cb141e043c4ff80e30cf214fc08940e3815a016c07183ba821f038c05680cb141e27ec02d83bb015a19e408786170e1e01c4399842907623d049f2824323861b1c360842d079a014c08c8ae30306046c2b6410f9416016c4e08a03006a0124b88812d18ce3c5447940e3815a032c507805b0cda183c005803f0fa61ce41d240e180b6032c5078a0b006e03845fc853f12924ad2070c66d13f6280c08b805b138227f42718b8f118e178a065ca0300b62c9c4fd8a0b006e27043cf800513fe032c336860f027a27f401984e3134a0bd42bd871300f60444282823a819700144ff879f1406282c502822904121ffc5d240ad80b600946a48a0f000a27fc05680e1005e032c3398d35013a3ae430b882f00a22c6a056c025141e00144ff867300b612ac056860f03fa39bc1a28ea10a3a0ef49ad40cb80b60b9c589405b940e11dc501805b1416009461d9745141e27744fd8337022e33b42bd824e80b7016c50780e313fa032c0878d928197281c02d8a0f019627740878126819727fc503805b141e11444fd84771406333c065812c81c711dc503805b141e19ec21d80e30a86044e1398a1081c7016c507810f140e016c507845101c6095421289dd0c1e19ec21d839508ee280c27189fb022e178c466881d1186237443c874912461e5c0898c5914022824024878b194a27e4a9883211cce0dc479c8e75075e06a4128864506361b240b4855481c7281c33d843b070e016c507845108ee09ec09381130512185c2d3841301c50a2623b8a0309c6281c02d8a0f08a227ec08b85e3118e34643a480492e22324213dc05b141e043e3e98a1080b71d2423b8a03140e016c502810f04524124508410f800a27fc3cf8477021e364c17282090ffd016e00289ff140e19ec307805b13fa14fc4c8405b800a27fc503825513ba1d2423b8a0309c6284423b8a03140e007402d9049140250ec4fd857b2071097640483f70c4d096e23b8a0284b327fc0028a0f004a282c23b8a0309c63a3c127c0cb00f508ce2a6847108da0c02114ca0713fa1b743a485d913f600144ff879f124608a403d801d0a0a1ffc08b82331382049c4ee8ac116da))))) (q (q (q (ReplayFast.packedGroup 6 0x1f4c3cc8543246a1b2452483f1152502ae02d800f015600b406a80030376180c0178131003a01ec2bd847701d20b5cb378b3b0266325c18f87a9120a351c17c88ff109602c4461800d278202941b481f9025201a42f08b1d0bba2c8470a84990a9a153c1ed82a081ab000c04580d48157016c12680ab04ee0b5c045802f004a504434b863312921e2a055c08b08ee0934b39408b805e022c34280ab00b60b5ca088967032608b40e440ab81161a1401782e308c25aac0b98167032637040e4408b80b600bc0078a91150a250c51a8131001a01a404584610326296c03d81c90aee32dc01288c100922a4c365829881170b5c0178a85146a003c0988477001a01a44e8808b005a00143018327045e296c129845724722a4a045c02f13a2003c5488a35026200940248a932e2e34c40d7400f80b600bc055819308ee003c012810c801f003c16b800d005e02ac0c9813108ee022c00181f5280a1f4c01680052bfe28b452f912318d624220fac575248a1fea045c27705ae00bc05586112dbe08a2007c02f0156064c0e4800f01160934882408b8326022a007c00d0d0a003a0e4c477021b00b407bc7fb01d300140068069145a2e044848cf1196e04c2055c0ab049a1dda06ac02f026228d44e88a4903ea2a4a055c003003a01ec017802d026215ec00680692d4a28d2027c04f11de02ea027c0d51166138c3ac8f730d964caa01ac6a7081a1a92017c477001a01a40d28035015600b43fd8005005e28b41938b81121620740278e1301ee27fa055c1a508ee0094055866d0c1e07242a1810d00b502ae0d28025006a01ec09880ab14be15dc02d8a1901d102ae055867904861f4c12d40ab834a11dc012800d00d200d403d81310a86439c98585770176231446188cd115621e440e85150a26153c04982610806271c0558a2a84c311dc50285170aad060e2bb84e31ede3a3c4e74035803a060c027805b0baa00d2027c477009e002a01ac2070069096ea08805a834b016c654927701a633141ae4199882e3002098c19903060694005800d00d211dc51889e9064206640d282e704b629f44e682d1006e09cc12f866d0c1e09c4098826103360ae43c542718cda007452b902b07e609c2139c00d00d227a4190825314ee054c9cf88f7248629ec016836f0fa6009c53c42718c1e3a8c454896884b711dc0cc930f08ee0094016800514ae000c91c81a5146209540bbc67302ed0666001825b08ee28c40d289cd05a20034034825f185225c453e8a45006606640ba8cc110a62e9c501818b01a609c48a187d3005a01342494271939a00340348a771c8e0d9a130c66d0c1e2cec5ae419984be016c16282c30702028c39c819884bf11dc53c425b88ee295c002802d0fa61e5c3cc82610a85069623b8a7908ee000cb6684770006280c07bc67b05ba01cc3a6803901ee1f040d242599b7e29da12ac47714f2092e00e807b001a01a44e88a4913da045c0fa8a93004a00b42bd8f8483eb1d248a580e5150907b623b800d15dd06be129800d00d224c44af836f063e0c9c8a48243192e00b40d7823f159907ae0ab805a83932f7c02d418385ae016a006c00d00b506061728b54826b04d42114139a6921fec00281f4822327141748a36820728ac51b8103147103c646180bb8bba17842718f28812b28b42bb8a30807714bc6fa84b5094e1afa00bc9e113c642544df400d868e09fc00183892bc2000c1c4803b04fe005c04a80bb0fa62b340c08d790b4e134c0d4835112e6003205dc03b012a034c00b800307125bc401483cf01762e0c0e440bb871209fc4da82c7046e064457681f0812b005c00180bb07125bc4014803b04fe02541e781110272060c0e48bbf069603c400941c981fa0db20c1d1410005044628d861f03da2cb200bc00307125bc408881c90306146c6ce80ef17065c0c00b41838076000c13f81c90052034c576818283930724001803b04fe1ec4069811107125bc40148b8305820ad402e85370f220f9414f87cb09ee18f20e4c00301760e2413f8139058e03b46d28eab01de0d2c0094139a086000a088c389005200ec3e98acd030209642d3863d15ca4952048cb6d1b3d00ee001830f012200b401487fb000a5bc4516803b000a30bc3d2813913c900ee048802d0052001418780bb2de21fec03d803b11fe242c425881d0a9e02dc5df831f1c2502ee1c481c90175024604881110496000a088c09108ee09fc08880030fa60e243e58181035218f20c0c7d3053d04461878dcc8123024412a8acd0005024604883850221024601d830f030202440c882550bad06064548f3c81230244001803f8c2e1cbc01f4091812209fc126818108ee185c187825504b631ec0f5425b9b7a1ada0f5d20310422c1c35f40cd8cae0b1a048c03b03d602443c78624812307ac30e861f0f0a00ec23b80cd061e0604b91818104fe02440788acb1b0216ec182830b160e0b1c3618111032107ae01d830f04fe1e2c45490b30f1e06040f582558712000a0f5c27f058e383c0c88acb03d62e2a01dc25508ee364401d800304b31f4c0c0824a84ab0b7413f924f049f00b40028a5a849700943e98c22849301a4512421d843a065a121c00315550906238846d057d08f638b824a845309dc16188472165065e29b8197083e1904aa6420d8c3e335a0e2c613038902fe3ea80be83a3) (ReplayFast.packedGroup 6 0xb6c1bf9143004e338c002804300590016002801b001610ec3cf8138800b00a400b800b0876003c010801b004a00b400280170ce6002c01789c900662794167800d00d20134429843b14b24d0c13381a110e205d45798d3504462972017c00b0876003c01c81e700f100a600d8017001e1fd4014867300821e72014c03f001d006e017801703d6005c00d800f0ce617d402d401b805e005c007801b048600a4024805a80530034121802914fa007403d802d0af6303a00dc00f00360b24910801b007627a416789cc8077006c164800b002e003c271804f16aa00ec1aa80030087010c007404f805e0034034802d04860074046807a803700bc005800d00d2006c29e803b009e00b4121801d00f6022c271808d8af63d7c6f4408b84b227a2027c00f002e016c001804985b6010e1d0837f159a1954647403b8a7a00bc005800f001a01a448d89bf139e2734271803b050648ac03d804913a61b2c19f8c9111d6237401a403b801a01a401680031ec200742bd807a8037006c23b89bf001627342718143001a01a401d8043001d006e0078043009e002c0068069005a36fc36e801b13d2090c00e807b00e702442bd81e2809f00bc00781dd0005010e9e3805a805f003c0ca800f002e19b4021805a802f09f40178a5b001e090c3ef804f2456005a027c25f005a1764121805b009e003c6968ab110d1013e03d825f0af6002c006806913da508c549401b8036003a017c02f0a22003c002802d030211dc020cf4b001500be0178003001e00140168025001610ec34b8d2d00b500be002802d0006003c3f5851106ae061c00bc43f00b5002e007801700162904002802d00b64f1c23b85428017002c02d800f05b62b7c33c80bc8017005c02d800b005e003c34883a1049d00be00782db245e00b40028a64802f003c00b802f148a006e00d805a805f003c0178195174900be29f800f005e00fe16d805a805f003c3cc87f714f1005e02d8017001e14fc16d89710bee2a6200bc00f00b60b6c2ec80170f3e009491587eb1ce20e840da80891492003403489e3001e0a0c03d8025149a1fac49784512286271c523802f059e32cc0a980ac802f016c0168a490006003c16d84eb149a24bc0068069003a01ec69687df06fe15ec3368ce3004e291c52583b3016624e2007c05b001e28d400b800f14b6005c027800f032601ec3df8130801f013c00b808b026211dc01f800f14be150c1e5824326160104430400f807e005c23b8543079611dc2a18005005a022c0078131001a01a4001801d00f61f4c123857701e62184024879303062ff201fc2750a9619e40068069009e005c045813108ee02342ba85770ff602542be8a5f12660c8408b82430fa601cc01f87b51392503c0248a5d0d92094c442839b093621bc0bc408d802e19e4027808b02620034034808d14be28b419081170bc2090c4668073243d023600b80e9005a093400b8679009e44140068069001e1dc4000813101d200b404689c50ec60cfc83f8031114e090c1948149109600fc2a68241146d02366678130809f005c045800f026211dc006806913c2247c4f28005005a000c00e807b0fa615dc0f686c9009e091c02489ef196e0a64460404f801e27b2020c131001a01a400e807b0fa600b42bd804d01e1005e00b804f0116003c549804113d9013e91f8039009d01060068069002e48fc045800f026211dc01c804f146a29244a2832109c60b3446288c7119a090c43788971a3220740728041266a2a141b78ce305220344648404f85ba022c007867b074e055a020c00d00d2007403d87d300773d8c0164017802e28d4007803b002e27b201dc017000627440078037002e022c12a8231152604c400680690642003c74c888510de4c8200bc0030116003c0988477001a01a400e807b002e2e9406b87710fa600b430694df0af637a447f890b1096207479c8557007620e44f0403b801a01a4045800f1bd2242c40e94df026202ac23b800f001a537c04580691bd2242c40e8557121233c4482886f0ee204c42af80411cce05541b88f56802f013c336808b001e11dc00680170f0a1e2406987ed080e1e3c123808d043e251c6bc81450416486a00bc04f0cda007423b800d002e185c225872f15da05045a983c90fa61e347c6803a802f007403d808b001e11dc0068069009202343e9821f0aea005c49589e10aa228e451b86cb02220a64467408d811601240068069003a003c23b802d0c1a4d240f9404f88ee066c02787d301620074006861708961cbc57681410cc201441e4404f801e066c045813108ee00340468795009202c44b480bb038215d400b804f1471005e0458049001e04c423b800d00d2005c02780c113aa2eac54440c1801a01a4190808b009204c423b8557009e275408b8e472e52178205dc60f03c23a8a00bc9bf13c627c411d80168163022c024801d00f6003c0988477001a01a4016860d29be15ec08180bb11862334026881d01573a644df408b8116000c012802d0262007403d857b01d1022e04580032472016c55881768117000c04592390fb602ac883805a8157003c098824b1469022e012802d08ee064c07b402f91662932007c00300b602ac171800f005e04c400e807b2dde28d4045802d0af603a4060934901223322045c00f01565bbc024802f08ee022c51a82e30262)) (q (ReplayFast.packedGroup 6 0x6e106801a821b2524086413f8faa062207bc38901ed04f62a585c08277152c2dd40138a96004a09cc54b0b7104d62a588a88263152c24741298a96122203dc5a300f5048e5e28bcf078e0de46c7827f058e0c7409d8237032224640138014803f007c119411d80da0472090d0210621046655f843482271f540fb411186fe080a087c38123ad04360dc819682070d3c09040fb81da032a07bd0d9021d03ce33e82b681e30b5409140ef8e4e0d0a076c67d159d03a630b8c8281cf1c941a2404b8de6012a072c7d70959035e2ae80d281ab1f54356409b8c1e0d32021c0430029000e001809a81a3000c09e40c9800609ba060c0031ac102f600182008177000c34a40b58006244a059c0032c1502c6001939c815b000c98640ab80064d9204ac00325910236001920c80ff000c03f408b80063e92044c0031bc9021e0018e60810b000c176407d8006275a03cc00314fd01de0018a3a80eb000c400406b80061512034c003153901960018aa280bb000c401405b8006293a027c0030a9101060018a608077000c4f9402b80061a6a011c00315150086001869c803b090c004c049000600ac38f804f041a185c00d80090b8a11ac01d8023003a00840288fbd0cee26e40c78bbf063e2aa4721803f19aa1e92010c0030056013c004871f041a171430b8043073e00ec011801d1a762fa433a8e2503be10b4a7a8e23234606dc0108d5f1bba128c02081b103d21514042405180a21982027c02b0b8a11ac01d80230086000c00e8aa9144a390c01f8cd5170100ae021839f00460074376802b0092091c3b681191a6a26b458d402b800600ec554801d00f600ac3648023008629fc6cf88ff109624144378e4315161bac5068a95009e355418f90f513ae25bc4f9404f8006007403d8a0d2552153a021c0030e3e576c51d403b8e3e07443ea86e91a3a3284021835b00762d62021c7d51a3a010c37481d10e3e007407e83630422082c0fb91c30c3a30348f240438dd21f540e8871f25c21edc8d48ef100771f2c25391ae8047000c011402f803a185c469810b1d52019411c89b919460f9c71c402b800600ac011c023141900ae308871f0dce1afc00e802b094613048c384890d0205ea015c003129e184438f86e70d7e11ac311801d0d3e1d240158aa9007e00bc72188b710521a0468488ab121206fc53085130fc603ec51d402f800600ec54a402b805e1b9c38f87d500564b6a01fc003003a01ec5548e430a9900ee08f866b00a100be37380e680471f840ed4015805e0e2413f801d004601b416380ed046e063418a831d00d603bc00a402980062aa454e91f71515008e01d827f07120b1c017801d007e1c1c011813b00520c7408490bb0ebe0a7a011c003005e00fc38380c5202a1b2413f838905820b1c00e807b0b3e06446da80b700461c945b8815d062a1e2c85d876d0eea5c0c18f92550ba60a9c87a803723a6139c3fd8a610a9e22dc41488ab12121e8c605403f800609fc1c482c7005e007403d803f0f1604fc2cf81910ca2186432d84f7010e42ec8f48ea9098a010400793b51546000c5548a9d1516275c53f89f3089a2ae4aa1404182ba5db43be403f80062a54011c00304fe0e2416082c7005e0074572859f01a6023c1f183e9007e07c418a80ef002a01640d490bb053e1c9432a83c7100600dc02080031552008c021404189e6118a01fc00307122b9413f82c7005e007402b8053002a06a485d87130e4a195401f80410682151401b930d207e008a020c02d1b1500fe02990fd1fcd00be1c4827f058e00bc6d289b5177e08dc6da813500760644307878b0c920f8c047403b800609fc1c48075058d00be13f8389058e00bc09d82370616167a017c27f07120b04163803b005e086438684b300922b940c2804f00823002017c03b007e00bc027c27f07120b041638655031a33cc1e3800e805f000c01d827f071200fc68d831d01de02dc16082c7004a00741a5869b005200540c8808f00e208fca2691d7092242ec1e388030bd217cc25b8cf721ea00ba01fc27f07120b1c01f81850093000c54a404380062a745518d4d0e8e298201fc003152a09fc1c482c115ca183c0208644807709fc1c4831d01de0094384803b007d010615281c6807f031413f8389058e010401f823f079a42ea020c27f07120c74163801d0c2a04cc01481090eca191201fc1910e4a047c33590bb099e49548f4403b800603bc38480c5016e0c7c13f838905820b1c00e82d51b1e05f41b6803b01a601dc2a4805c8077007403d8dad16061e92017c003003a01ec54e8aa3273a35345818dae805b000c9ff8a9c80530c540d5831c804b000c5544021836e032200dc6c100fa1afa00bcb9d19e5003e00187cb02261f42006c003004e044c6cd400b8e4a0c1a002c003129e289454e80b90481000e0018005034a09d4005802d002e016a005c01b150a0034549800f0006001420c8a79001615ec305401b801e000c002841914f2002c0068a9309c61444311801b0042274401680330af632b446288c3112e21e40488ec9117a153436680b480430014001800f0fd60d640dc87b880371a1c1c94017801e000c002841901120562006c00f00060b840de8a99001e000c00287f51ada089c20c886900b5001623b8003001610ec0078a150485000e23b800300b6003c3ef801d002e) (ReplayFast.packedGroup 6 0x487407284af1fea406c30484d30b9a043a05ad1210485015e03c802700d201dc0008117021a019402b831f069e092412180e10206008c19f80b500fa098c74c813b026102d612180cb019e03cc0244057821a019403c8077022e009c03480cb0002015c07081030f7a008c07e8249067e02d403e8263026204dc498813b910e393c7ad413786463d6c74c8e4f110d04c62f188ef18dd03be1b7948e816b032c086805702061ef413b82d52c6e03bc15780b502621c2a07ec58d136a0e246d282371b69033e086806500f2032c03b805b01fa3bc4121810300460124027914b019e01f4a3b82d501dd03f602d810d00ca01e40658077026e040c0118049229601f416a82a301f904de02b810da57a090a028c5c50e5e0142081c1b912923bd4086821d020602945bc954d0f7a107c1b5413180aa12a45e584af00ae1e2c3dc82c107d60fd207fc0cb00ee0b4403e9277009103f613b878b01df034c0be840681871a7c01380010d4a084c35340bd849201a401386a703a61a9404bc46f0179019e052809b0ce2235420f841700b2019c0bf8096816b50cc9138066812307344214073804a016c032807300f101c6048815080df1cec240406d818e012202bc0750f71014e30792bb198a4cec75d81c4804f012402b805301d20094065802704860e04082405780a603a401280270092067c1214053809203bc01386c900a602d4038806d00ae05940af806f01a6340c1f184210106090a037c053016a1b24065806f0c1e030c681406f80a602d4037811e81870f7c092406d8d92009c06580ef00a602d4038806d00df1c94121406d8c1e19ac061806d00de353c136877d09f203f2061cd491a9e45dc0ff84f11e0e1df2038c0531bb202d2029c6c900a631f401340538486009c07f84f100e203bc06586c901c21f8406a8ea90e5602d44c2877f0ef2030c3358683042e015c029820f038a10d409884d481ff03fc06580270092090c06a8ea90e4a02d40c683448203038412140ff8196009c12187e10359014e02b8053027903f6681935b023d03be01380cb04ca090a06dc54d0a9e11c420480db0815009e0138048811715347a885e080071f5463080031a01009e07780230c1e090c3648027011619ac76380e70e4a190c08f80fd0986056207ec2f10efa069c5b2408b804e00ec07780230c1e090c03486c901d2019401286d10d9e032c0ad807d01fa1924329810104fe04dc124816b042a03243de8077011615d424d832104a601e402d84e300023dbc0e5871501fd040630786c90c92056c070878b020204d4031816b00a6085409d87bc8203183c3c586c90ca619240ec80d32ade35e43de8149050e030207ec15b00fa019430780e100f201a40ae866f0c7e016c27180fd01461e2c0b3808d028a04d40808521240e48cc3de41678c1e1e2c02d83f301c201e40699173008103f61f980e100f2071420a80410aee144c4568b4b1a32230c0b387b50f6e03f409d416780021f6422f81fb0bca03fc03b415d82b6183c07086451872059c0518137082e10540ae816a82cf1f6430780e10f16059c04289a882cf05ac069805702bb014c09d8cf482b7183c338845b030a2acc321873907be0e0439e402784860a2c0134159888e3a7a0abc0a7019505260699207026704cc0ad8085058503be077824282730d3c8818b9515f60abc15982d51a4d04560ea80bc821732dc03c40ff822a017a077c623027202d436487d501de01046048003193d03be31180b502721b2402480cb000e01e407085770faa34a40d18725079a042c0ff80ef098a016c3bc902d0cee01f2013c0cb000f009c01d80ff000e1b241bf8381071e044c034814900c9044e09f87d5022622d4136414986fe01dc1c08739252201e41c8838f0d9203843658023198a026c904894900fa016c0208577195a3dbc50d88c2800f03fc0138007034604e603480650d96008a082c7d7170902569198144800f03fc01d86c9000e1f6477a8cc512920254329841b07e655342ba8077008201e4066c51317c232da04ac0ff00761b2400387d90faa09dc77a8cc512920384307927d020a04e4066809502ea0b04164807700fa0194020807900b600cc2bb8cad19c2330209cc03b0d9203fc662860f04ee31ec082c94904ee190c1f18c070f7a0a6c16040078c1e331400387cb0c861954a4740ff804e00ec07f810516e22e143e59349198a183ca478ae50caa034c6ef83f3015904161c08739176e133c09c80b481ff009c01d80ff0f8604141c0837f0d9202d409c84c30292026c33596e107a104e608f814881ff009c07f81058c1e02d207fc03b004e1b240709657031a062c0a487250fc21f4407f8ec7016903fe13b81570cc235f40ff82c10212041415482a50f16034c1f48139004a10cc07f86030df624320abc66b0169052601280e980d21b340324027807609dc59f86c90e5e185c0048027007a33cc1c4801b172a03a201ec6170e5e1b042e2800904ee03845a980e90f160fb40a48381025200f4a4741498c2e1cbc36085c504ee132c9398479279a46b4aa681e900a62622074c1b300b9009e36486170e5e1b042e2800904ee046c01392b91d5200340ff90bb09924f348d689a10cd2082c15d82ac805f03a400640278e5e1f5c948802f004d050e2c08b6d10f223420a0c95b03fa0792008c0110eb5))) (q (q (ReplayFast.packedGroup 6 0x1243f0800b019500fe00a80ca805f000429d825d00b5006603c8025048603842bd803b0046004403b80b1185e13442af88ff00fa05540a6884b0032032c01f854f002a001200cc0e1004a002403280550dba00bc024401180f2009412180e10af600ec0118011004e01a41a986d7120a23fc6a3884b1dae18a403e814d0092032c01f854f0e9e0012008c39f004a038401d800900ca1b7449c89051a8e3b5c03e80190022016c0ab804880231b7449c89051a8e18a44838d19192232241128010803315ec00c8ad6805f091c01780028023138c0084003800601ca01fc003007d005600180148053000c014400f8006003a006c003001901b6001974c80d7000cb724063800602ca02ec0030159015e00180aa804b000c012405580060172029c00306c9013e0018706805f000c33e8171071a00ba01ec0a70ff100ae02480030046009401580650dba00f402080790b161e8448288ab0076090c95280e0807b00f401a80438236090a018c031007500f60018023004a00ac03286dd0082090c07085810f4224146a3803b161e18a41558da7023602c2015c03d0006032c0128041005601e42c5803b073e090c0048043004e092419687a9187e241201ec00300ee00ac03c8025007637b40204031859e01f2015c0030486038401d8009018a009402080270492160404c832d226a1ea2001c0550006014c12140038486000c02a802b0195000e01880410076008c027807d059e090c027807d02a6015403280030fb20324043831f178100c601d804f00fa008c0a98c25004e00f401d804f00fa0b3c03c80310201015602482430006032c1bf81a28057000c0e180c916b212c41bf804f0056183c5728062809f032c121804f0091014e0018359019100ae001895b0fb20dfc08887cb2c4631640a0802a809f0884001403d911e000a01bc5770a2a0004656804f01b5000e1218053000600dc01d80e100f201042bb8ccf00ed00de024803d019601b4121828b0196001c001804100a6038403c8577007a015c03e807700ca094c01b808100b500de307804100ae01e43378ef30d7a01540358037019a0fcc81f405780f6012201ec0490196015c12480230486000c020805300f201dc01e8069012a01f414580070046038402085590aee03341fe8577067e32dc0a58c731189025607080f3027e016c63f806480a7090c06580530091020640d8cac80db1be4036407b84ee0b5407540758c221cbc2e2809b0d8202744dc91951f7900f602b8243048e090c225805704ee0384001872f0c2e081c01e81350f5e1bdc56581ef0d8e0fb404f927707b101b612187d50102068c089838080af09dc1218003071204e2029c0e5020a1ce41c0404f8b122202019c033045500d601d82cd00ed000e01a806d00ae00d412180030dde02140244003809201dc121802700ea00d40018065009e01e402d84e300f6016c271809500fa31bc4798cf1195a15d406580530f7902560ad80ca809f01dc0138075006a090c001806500f2016c271807b0e0a35e4307878b0196013c051407b81a601ec03e81170261022e19580df05250216308872f0d8217140288fbd0ce226e44ae809d038a028c3f6407b8ce20e1a027c04f222900d60248057007601dc16680951106090c02b803b00ee0214124832100ea01e401a87d512522dc201ac07500ae090c01d8077010a092404a88831186214c190802300ca032c05a809710e221ac5a2884b006a1cbc30b844b0142022c03e8e7d1d6a0dbc0ba89b9291e01ea045c6170e5e06145e1808b137219f44b08fbd0d8d0286124814702a601f403f808a806b2384579806500ee0c84011802700d200d40aa8251039e081201ac069004e038403c8f39000200d418d80a0812f01dc124832100ca025c05ac3711f91025e011807706420a440aa829300ca01e4000811701c5025602b8243007601dc04282490642008c03a8ba3174e219443c88dd1c8e0a4403e814702aa0534065807f027e00d4045c72f0c2e112c4dc807b0f12034c09381451b360734083403581c201e479c8065004600040138069006a022a046c0ed12b100d638b803481173ce403480270186048438a826a810b090c045878901a6032c02b8389058e0b040be80848117090c045804900ae032c59e83891cc62564042408b8486015c01d807500ee016c02480bf00ca01e401180cb04fe06741c48069061201fc163408988e2025a03dcf3d02de1e2a03ac0570b5a032c12180d5224203dc636891d01ca1f5c4a08d7700b21c2c07c80f500ea2ed406987890f0a35dc303851d0266191c717808d012901d629b84170c6e0492030c1290d8d015e06580570eee01841a787af0486250401e804880c3015c065807b00ea032c02b827700ee090c081808b004609dc70292bd00ca038403c81170f7a018436486f70dea029415982af028e0b5403e8e4b1a4e05b4098861f1c1a135c0778931110a221c6a38d190c5e319c1f987130a721b1c0448129099202ea03ac0cb00ae043403a807b9282090a03ac77704ee01d40818e0500f6022e06b8aed009101ee3de80611d6202940604057819601dc00080ff00d2009c02b85750b5a01ec6bc807903f20d7cb14807d022e043403282530bc2022c46188c7119a21e468c881d0a9e08f406e831a80af032c02b80b506c23bc413b82430fae) (ReplayFast.packedGroup 6 0x1c012801380c202dc01a4001800a090c0058025000e0034024801700ee008c009805b01960054124830d064e010c48388ff080223845a2884b0002393c0e7807d009e0bea000c00b000200940808007001a1c5438b826b064e08d42c380b900ea0bf2009c00504860124006800b004a001c00b80770e2a008c21d80cb002a0234124807d061a0c9c0218253120a241c4858d471a32207463784991d320b447d388a280230234065400d800a01a2003c027000b0094024800b00021a7c00c807d0026001412180e10e5e00440208581000e00b43648ecd0f42036448289071216215468c881d001a01dc01c8b2706de0e2ca7a838d1e1212e4904805b18de319c26f804511ce00cc38d40078092090c00280130712001c01c400d8196001e02380058196002402480310096004c121801b0e5e038430b803d003e001409a80af13723cc4330800d0576015a002c049004a001c01e8249009601dc193801900fa185c0028ae506de42ac00e40318092004c121801b0e5e185c2e280510d8200c47de803d125a1fb44d693dd00e1012e0248009000e004c121801b01c20a3400140078092004c12186c9000e00b2018c049002600b412140218092198421780308027012400480190c2e090c025805529ea004c4dc92d1085e0082009c0250016012400480230486014c14a8077003201f402a836f00960e2459381d7063e0e341c5872f01c2185c04e818f0d820164036801280ab0024024824300a60a54025803b0e5e185c039405380120124005802500461b7412180e10096019c02085810f4223fc425872f019600240708cf300aa153c05b806080970124012800b0492090c01186dd003201f434f804b052a01dc186832724f2241c4858d19103a31bc25e82d1016a0bba025c24301960024024872f00c62d4c3e2804b00a9006606580190091007600583ef00ed002e03280098092090c0048087004a005c03b800b008201e400e858b004e1e844848cf10215005e02982428017032c02480090c1e19ac063819b003d002606580250486038400b807700120054124804902d22424678807b0fc2002a03dc02500f215ec0854075800201d4238831b0172045417f40758aa60bdc3554053802e032a021d603004900e63978009007604b40064011807632f4069803900221bc4766804300a501cebb9800c80cf038401d861700221cbc002806d2aa6019c1c68012808f011c5e2404f86de013a008c03b0c2e1cbc1068004800f0044003400583d20012038cf49000901ae078800480cf09a4002406196ce001202fd4330009016671e800480af54a40024053a7de0012027d27d0009013646a800480972d8c002404785a60012021c0a5000900f613b8004807709e4002403982c20012018d53f000900be002809b008e001403d809b11aa01ac259841700720164a19806704320342016c075000900ae00287e505a60dfc054811d1b65007e697800480370014070866f0c1e1cbc0258d0b232a19844d6842f085a018200cd2770009005e0d9800480230a2c002c011007601dc16680cb0486001400c80170091006612180e1004a00ec12480191e3a010200cc025002202c41248077003e019401d804d110602d4475800500920004063805b003203a40348057120a21bc5998147003601f4016825318de3a6c38a83af09be09ac04582348037031c3078671030a066473a4019800a01240638025002202c403b801f00ca00ec0268883016a23ac121869f0e5e021422d86c900fa42bc63784bd05dd00160128011016200ec0118077003e0194561890510de0a4c0498d470dba006401582430092189c1f980050712006c00a4005802201dc00f8065007600940118ac3120a351c36e862707e6090c00c80b110de0a4c049829102aa05340a3804911ee01fc03e802b0492001430b872f1372006c2768fbd06de02443634005804a00440588077003e019401d80231586242c40e8249016a23fc5a2824301c2014c4828d470dba189c1f98093120e238400c802b00d2013c0188245007a1c54135802f0a7216ac10d81cd0d560014a50403d802201dc00f806500760094561890711c202248804031804a00440588077003e019401d8ac31216207405a89071a32241443786dd000232c41d7875b0e2a022c24c805e803723946cd85ef0bd214e200bc27f071200543978011003e04b400740118022010c0244011807a032c01d801f009200443078243002e04bc018401780f20094070857b00ca016c00184e30d9203a47b0872f0492006c00b403d8486012408d824301c2007c01d802500f215ec01e80e91b3e24144558071187a0102038c01f004a090c070803d01d2006402480c7000500f602480190c1e090c070802500f215ec00f80650e5e01c4020803d0412050c4618cad00b619bc6be80cb0ba60424091403d807a01c6121804901c2009403c857b0032007c03280c700b6138c04286c900e100f60408040806b160458187a0803f007c01a801f0196012401e8030803f01cc12180e1001200ec034802700921c94307866b01ce047c065801508b601fc124801f0fc20f5c1bf839105760af404181630231007e012832d00f215ec3d4890511fe21bc425829105263ce400f40878c1e19ac3f08725170a0a143e4408180f200942c5803b1dee0922039c0190486)) (q (ReplayFast.packedGroup 4 0x46006802504860024024800b000e0404007800300b6000438a8717002201042c08ad50e8e241448383f310aa3464026807d019600ac03b825318de10f4168812a8023090c0048049000e0404007824900060044009c11b00ed0046006800900920014003800b004a003c000802f00fa1c5c38a805b225e094c482885505a2053a007c025001a0404003800b0092090c0028001018e01042c08ad5120e34640078011007632f409a801300ee319c03e806f009a03ec2cf8411011d004e12180490202001c0128001018e004c02040118492032c0038025000a090c004804902020034005800f0002031c020858115aa242467888ff1096241c68c89051156183c311806b00fa596c7b28077005601e401b805c801f040400482430092000406380410cde183c3898661085e10b402f8011197a0054a7a8135011e003c1d8831c80230924065810100920034012800700160004307866f0e26465438b8715018e01042c08ad5121620744838d19087601fc010825700ee22943a3832718de3a6424c84e48003090c002803f0012090c0058025000e01240068101000a0924008800300b60004011811b00ee0c9c18680430052241c1fb81d511c202f2008c243000a00fc003800b004a090c02480010492005c03b9279002201f200ac2430202) (q (ReplayFast.packedGroup 1 0x241448388ab1a32005c03b8c6700fa00bc0268f930081000e0808005000e002c012824300120124008800f0492000c0008581008200bc03e92790025) (ReplayFast.packedGroup 0 0x28243007e00340128007001600140048049001e0004008800315aa))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477948 : (runProg 6 (evenMask 217) (s2477948,get4 s2477948 0) p2477948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  intro h11 h12 h43 h52 h58 h59 h64 h122 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u44 := (R u59 (R u43 (R u11 Z2180 11) 43) 59)
  have u47 := (R u59 (R u43 (R u11 Z2189 11) 43) 59)
  have u35 := (R u59 (R u43 (R u11 Z2190 11) 43) 59)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u60 := (R u59 (R u57 (R u43 Z3002 43) 57) 59)
  have u63 := (R u59 (R u57 (R u43 Z3011 43) 57) 59)
  have u51 := (R u59 (R u57 (R u43 Z3013 43) 57) 59)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2477948 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3315,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u6 Z1073 6),(R Z4068 u27 27),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1705,Z2479⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3613,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 Z1257 121),Z4145,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1889,Z2685⟩,⟨⟨(R u71 Z714 71),Z3874,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1455,Z2062,Z2794⟩,⟨⟨Z929,Z3982,Z929,Z929⟩,Z1569,Z2335,Z2910⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3352,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1116 7),Z4085,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1741,Z2537⟩,⟨⟨Z454,Z3670,Z454,Z454⟩,⟨Z1301,(R Z4161 u63 63),Z1301,Z1301⟩,(R u6 Z1925 6),Z2703⟩,⟨⟨(R Z786 u76 76),Z3908,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1482,Z2148,Z2835⟩,⟨⟨(R Z975 u52 52),Z4000,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1595,Z2360,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3437,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u71 Z1156 71),Z4102,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R (R (R Z1823 u35 35) u44 44) u52 52),Z2586⟩,⟨⟨Z610,Z3758,Z610,Z610⟩,(R (R Z1371 u75 75) u123 123),(R u71 Z1988 71),(R Z2748 u125 125)⟩,⟨⟨(R u65 Z835 65),Z3926,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1505,Z2266,Z2855⟩,⟨⟨Z998,(R Z4033 u27 27),Z998,Z998⟩,Z1623,Z2380,Z3245⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3522,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1196,(R Z4120 u60 60),Z1196,Z1196⟩,Z1847,(R Z2641 u123 123)⟩,⟨⟨(R u6 Z647 6),Z3806,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1414,Z2025,Z2770⟩,⟨⟨Z880,Z3948,Z880,Z880⟩,Z1526,Z2311,Z2888⟩,⟨⟨Z1035,Z4050,Z1035,Z1035⟩,(R u65 Z1673 65),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1089 70),(R Z4072 u27 27),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1716,Z2485⟩,⟨⟨(R u65 Z402 65),Z3618,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1263,Z4149,Z1263,Z1263⟩,(R Z1900 u69 69),Z2689⟩,⟨⟨(R u71 Z727 71),Z3878,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1460,(R u121 Z2100 121),Z2801⟩,⟨⟨Z937,(R Z3986 u27 27),Z937,Z937⟩,Z1573,Z2340,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3376,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1124 7),(R Z4089 u63 63),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1745,(R (R (R Z2563 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z469 u76 76),Z3708,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨Z1309,(R Z4165 u60 60),Z1309,Z1309⟩,(R u70 Z1941 70),(R Z2724 u61 61)⟩,⟨⟨Z792,Z3912,Z792,Z792⟩,Z1486,Z2156,Z2839⟩,⟨⟨Z979,(R Z4004 u51 51),Z979,Z979⟩,(R Z1609 u64 64),Z2365,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3446,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1170,(R Z4107 u51 51),Z1170,Z1170⟩,Z1827,(R Z2592 u122 122)⟩,⟨⟨Z618,Z3762,Z618,Z618⟩,Z1375,(R u71 Z1997 71),Z2753⟩,⟨⟨Z847,Z3930,Z847,Z847⟩,Z1511,(R (R Z2274 u76 76) u107 107),Z2859⟩,⟨⟨Z1002,Z4037,Z1002,Z1002⟩,Z1628,Z2412,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3546,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1204,Z4133,Z1204,Z1204⟩,Z1851,(R Z2646 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3826,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1424 u76 76),Z2039,Z2781⟩,⟨⟨Z889,Z3956,Z889,Z889⟩,Z1531,Z2320,Z2893⟩,⟨⟨Z1043,Z4055,Z1043,Z1043⟩,(R u65 Z1681 65),Z2464,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3327,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1097 70),(R (R Z4076 u27 27) u63 63),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1722,(R u121 Z2519 121)⟩,⟨⟨(R Z417 u75 75),Z3632,(R Z417 u75 75),(R Z417 u75 75)⟩,⟨(R (R Z1291 u25 25) u58 58),(R Z4153 u51 51),(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R Z1904 u69 69),Z2693⟩,⟨⟨(R u12 Z751 12),Z3898,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1468,Z2117,Z2805⟩,⟨⟨Z947,Z3990,Z947,Z947⟩,Z1579,Z2345,Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1142 71),Z4094,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2568⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3715,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R Z1319 u122 122),(R u70 Z1949 70),Z2730⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3916,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1491,Z2165,Z2844⟩,⟨⟨Z983,Z4008,Z983,Z983⟩,Z1614,Z2369,Z3200⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3501,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1178,Z4111,Z1178,Z1178⟩,Z1832,Z2624⟩,⟨⟨(R Z627 u69 69),Z3776,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u12 Z1392 12),(R u71 Z2003 71),Z2757⟩,⟨⟨Z858,(R Z3934 u60 60),Z858,Z858⟩,Z1516,(R (R Z2300 u47 47) u61 61),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z1015,(R Z4042 u51 51),Z1015,Z1015⟩,Z1635,Z2424,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3568,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1213,(R Z4137 u60 60),Z1213,Z1213⟩,Z1869,Z2677⟩,⟨⟨(R u70 Z668 70),Z3830,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,Z2045,Z2785⟩,⟨⟨Z896,Z3966,Z896,Z896⟩,Z1536,(R Z2327 u125 125),Z2898⟩,⟨⟨(R Z1053 u69 69),Z4059,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1687,Z2468,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3335,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1103 70),Z4081,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1730,(R u121 Z2528 121)⟩,⟨⟨(R u12 Z437 12),Z3656,(R u12 Z437 12),(R u12 Z437 12)⟩,⟨(R Z1295 u58 58),(R (R Z4157 u51 51) u63 63),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2697⟩,⟨⟨Z768,Z3902,Z768,Z768⟩,(R Z1478 u125 125),(R (R Z2143 u44 44) u58 58),(R (R Z2831 u51 51) u63 63)⟩,⟨⟨Z963,Z3994,Z963,Z963⟩,Z1584,Z2356,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3432,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1150 71),Z4098,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1798 u107 107),Z2577⟩,⟨⟨Z590,Z3738,Z590,Z590⟩,Z1350,Z1958,Z2739⟩,⟨⟨(R u65 Z828 65),Z3922,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1496,(R Z2169 u122 122),Z2849⟩,⟨⟨Z988,Z4012,Z988,Z988⟩,Z1619,Z2376,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3514,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1190,Z4116,Z1190,Z1190⟩,Z1837,Z2632⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,Z1406,Z2016,Z2761⟩,⟨⟨Z873,(R Z3938 u63 63),Z873,Z873⟩,Z1520,Z2304,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R Z1027 u5 5),Z4046,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1639,Z2435,Z3294⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3591,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u121 Z1249 121),(R Z4141 u51 51),(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1881,Z2681⟩,⟨⟨(R u70 Z676 70),Z3861,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1449 u25 25),Z2054,Z2790⟩,⟨⟨(R (R (R Z924 u3 3) u27 27) u51 51),(R Z3974 u60 60),(R (R (R Z924 u3 3) u27 27) u51 51),(R (R (R Z924 u3 3) u27 27) u51 51)⟩,Z1564,Z2331,Z2906⟩,⟨⟨Z1057,(R Z4063 u27 27),Z1057,Z1057⟩,Z1698,Z2472,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3316,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1077 6),(R Z4069 u27 27),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1707,Z2482⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3615,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 Z1258 121),(R Z4146 u63 63),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1890,Z2686⟩,⟨⟨(R u71 Z720 71),Z3875,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1456,Z2063,Z2796⟩,⟨⟨Z931,Z3983,Z931,Z931⟩,Z1570,Z2336,Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3372,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1118 7),Z4086,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1742,Z2541⟩,⟨⟨Z457,Z3690,Z457,Z457⟩,⟨Z1303,(R Z4162 u60 60),Z1303,Z1303⟩,(R u70 Z1935 70),Z2704⟩,⟨⟨(R Z787 u76 76),(R Z3909 u27 27),(R Z787 u76 76),(R Z787 u76 76)⟩,Z1483,Z2150,Z2836⟩,⟨⟨(R Z976 u52 52),Z4001,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1601,Z2361,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3439,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1158,Z4104,Z1158,Z1158⟩,(R (R (R Z1824 u35 35) u44 44) u52 52),(R Z2588 u122 122)⟩,⟨⟨Z612,Z3759,Z612,Z612⟩,(R (R Z1372 u75 75) u123 123),(R u71 Z1991 71),(R Z2750 u125 125)⟩,⟨⟨(R u65 Z837 65),(R Z3927 u51 51),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1508,(R (R Z2271 u76 76) u107 107),Z2856⟩,⟨⟨Z999,Z4034,Z999,Z999⟩,Z1624,Z2381,Z3246⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3524,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1198,Z4121,Z1198,Z1198⟩,Z1848,(R Z2642 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3817,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1416,Z2028,Z2771⟩,⟨⟨Z882,(R Z3950 u27 27),Z882,Z882⟩,Z1528,Z2313,Z2889⟩,⟨⟨Z1037,Z4051,Z1037,Z1037⟩,(R u65 Z1675 65),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1091 70),(R Z4073 u27 27),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1718,Z2486⟩,⟨⟨(R u65 Z403 65),Z3619,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1269,(R Z4150 u60 60),Z1269,Z1269⟩,(R Z1901 u69 69),Z2690⟩,⟨⟨(R u71 Z732 71),Z3879,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R u121 Z2107 121),Z2802⟩,⟨⟨Z939,Z3987,Z939,Z939⟩,Z1575,Z2341,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3378,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u7 Z1129 7),Z4090,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1773,(R (R (R Z2565 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z471 u76 76),Z3710,(R Z471 u76 76),(R Z471 u76 76)⟩,⟨Z1312,(R (R Z4166 u60 60) u63 63),Z1312,Z1312⟩,(R u70 Z1944 70),(R (R Z2725 u49 49) u61 61)⟩,⟨⟨(R u1 Z795 1),Z3913,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1487,Z2158,Z2840⟩,⟨⟨Z980,Z4005,Z980,Z980⟩,(R Z1610 u64 64),Z2366,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3477,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1172,Z4108,Z1172,Z1172⟩,Z1828,(R Z2593 u122 122)⟩,⟨⟨Z619,Z3763,Z619,Z619⟩,Z1386,(R u71 Z1999 71),Z2754⟩,⟨⟨Z849,Z3931,Z849,Z849⟩,Z1512,Z2276,Z2863⟩,⟨⟨Z1003,Z4039,Z1003,Z1003⟩,Z1630,Z2416,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3563,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1207,(R Z4134 u51 51),Z1207,Z1207⟩,Z1852,Z2674⟩,⟨⟨(R u70 Z661 70),Z3827,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u76 76),Z2040,Z2782⟩,⟨⟨Z892,Z3958,Z892,Z892⟩,Z1532,(R Z2323 u125 125),Z2894⟩,⟨⟨Z1045,Z4056,Z1045,Z1045⟩,(R u65 Z1682 65),Z2465,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1099 70),Z4077,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1724,(R u121 Z2522 121)⟩,⟨⟨Z421,Z3641,Z421,Z421⟩,⟨(R (R Z1292 u25 25) u58 58),(R Z4154 u51 51),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1905,Z2694⟩,⟨⟨(R u12 Z752 12),Z3899,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1471,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2806⟩,⟨⟨Z949,Z3991,Z949,Z949⟩,Z1581,Z2346,Z3098⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3385,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1144 71),Z4095,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1794 u107 107),Z2570⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3733,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,(R Z1320 u122 122),(R u70 Z1950 70),Z2732⟩,⟨⟨(R u65 Z821 65),Z3917,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1492,(R Z2166 u122 122),Z2845⟩,⟨⟨Z984,(R Z4009 u60 60),Z984,Z984⟩,Z1615,Z2371,Z3204⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3509,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1181,(R Z4112 u63 63),Z1181,Z1181⟩,Z1833,Z2626⟩,⟨⟨(R Z628 u69 69),Z3778,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1402,(R u71 Z2004 71),Z2758⟩,⟨⟨Z860,Z3935,Z860,Z860⟩,Z1517,(R (R Z2301 u41 41) u61 61),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z1019,Z4043,Z1019,Z1019⟩,Z1636,(R Z2430 u107 107),Z3291⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3569,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1214,Z4138,Z1214,Z1214⟩,(R Z1874 u5 5),Z2678⟩,⟨⟨(R u70 Z670 70),Z3831,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1431,Z2048,Z2786⟩,⟨⟨Z897,(R Z3968 u51 51),Z897,Z897⟩,Z1561,(R Z2328 u125 125),Z2899⟩,⟨⟨(R Z1054 u69 69),(R Z4060 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1693,Z2469,Z3307⟩⟩⟩,⟨⟨⟨⟨Z35,Z3337,Z35,Z35⟩,⟨Z1105,Z4082,Z1105,Z1105⟩,Z1731,(R u121 Z2529 121)⟩,⟨⟨Z440,Z3658,Z440,Z440⟩,⟨Z1296,Z4158,Z1296,Z1296⟩,(R u6 Z1920 6),Z2698⟩,⟨⟨Z769,Z3905,Z769,Z769⟩,(R Z1479 u125 125),Z2144,(R (R Z2832 u51 51) u63 63)⟩,⟨⟨Z972,Z3997,Z972,Z972⟩,Z1585,Z2357,(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3433,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1152 71),(R Z4099 u60 60),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,Z2579⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3739,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1353,(R u7 Z1962 7),Z2742⟩,⟨⟨(R u65 Z830 65),Z3923,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1497,Z2260,Z2850⟩,⟨⟨Z990,(R Z4013 u63 63),Z990,Z990⟩,Z1620,Z2377,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3515,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1191,(R Z4117 u51 51),Z1191,Z1191⟩,Z1839,Z2633⟩,⟨⟨(R u6 Z638 6),Z3801,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1408,Z2019,Z2762⟩,⟨⟨Z875,Z3941,Z875,Z875⟩,Z1522,Z2306,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z1031,(R Z4047 u63 63),Z1031,Z1031⟩,(R u1 Z1647 1),Z2450,Z3295⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3593,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u121 Z1251 121),Z4142,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1883,Z2682⟩,⟨⟨(R u70 Z677 70),Z3866,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u25 25) u61 61),Z2059,Z2791⟩,⟨⟨Z925,Z3976,Z925,Z925⟩,Z1565,Z2332,Z2907⟩,⟨⟨(R u6 Z1060 6),(R Z4064 u27 27),(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1699,Z2473,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3317,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨Z1079,(R Z4070 u27 27),Z1079,Z1079⟩,Z1710,Z2483⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3616,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 Z1260 121),(R Z4147 u51 51),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1892,Z2687⟩,⟨⟨(R u71 Z721 71),Z3876,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1457,(R u121 Z2096 121),Z2797⟩,⟨⟨Z933,Z3984,Z933,Z933⟩,Z1571,Z2337,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3373,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1120 7),(R Z4087 u60 60),(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1743,Z2560⟩,⟨⟨Z466,Z3696,Z466,Z466⟩,⟨Z1306,Z4163,Z1306,Z1306⟩,(R u70 Z1938 70),(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R Z790 u76 76),(R Z3910 u27 27),(R Z790 u76 76),(R Z790 u76 76)⟩,Z1484,Z2152,Z2837⟩,⟨⟨(R Z977 u52 52),Z4002,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1604,Z2362,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,(R (R Z1825 u44 44) u52 52),(R Z2589 u122 122)⟩,⟨⟨Z613,Z3760,Z613,Z613⟩,(R (R Z1373 u75 75) u123 123),(R u71 Z1993 71),(R Z2751 u125 125)⟩,⟨⟨Z840,(R Z3928 u51 51),Z840,Z840⟩,Z1509,(R (R Z2272 u76 76) u107 107),Z2857⟩,⟨⟨Z1000,Z4035,Z1000,Z1000⟩,Z1625,Z2410,Z3247⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3531,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1200,(R Z4122 u63 63),Z1200,Z1200⟩,Z1849,(R Z2644 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3823,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1419,Z2033,Z2776⟩,⟨⟨Z884,Z3952,Z884,Z884⟩,Z1529,Z2315,Z2890⟩,⟨⟨Z1039,Z4052,Z1039,Z1039⟩,(R u65 Z1676 65),(R (R Z2461 u44 44) u64 64),Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3321,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1093 70),(R (R Z4074 u27 27) u60 60),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1720,Z2487⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1286,Z4151,Z1286,Z1286⟩,(R Z1902 u69 69),Z2691⟩,⟨⟨(R Z735 u75 75),Z3881,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1465,(R u121 Z2109 121),Z2803⟩,⟨⟨Z942,Z3988,Z942,Z942⟩,Z1576,Z2342,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3380,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1130 7),Z4091,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1775,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R Z473 u76 76),Z3712,(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R Z1317 u122 122),(R Z4167 u63 63),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1946 70),Z2727⟩,⟨⟨(R u1 Z798 1),Z3914,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1488,Z2161,Z2841⟩,⟨⟨Z981,Z4006,Z981,Z981⟩,(R Z1612 u64 64),Z2367,Z3198⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3498,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1174,Z4109,Z1174,Z1174⟩,Z1829,Z2621⟩,⟨⟨Z622,Z3764,Z622,Z622⟩,(R u12 Z1387 12),(R u71 Z2000 71),Z2755⟩,⟨⟨Z854,Z3932,Z854,Z854⟩,Z1513,(R (R (R Z2297 u41 41) u47 47) u61 61),Z2869⟩,⟨⟨Z1004,Z4040,Z1004,Z1004⟩,Z1632,Z2418,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3564,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1210,Z4135,Z1210,Z1210⟩,Z1860,Z2675⟩,⟨⟨(R u70 Z664 70),Z3828,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1427 u76 76),Z2042,Z2783⟩,⟨⟨Z894,Z3962,Z894,Z894⟩,Z1533,(R Z2325 u125 125),Z2896⟩,⟨⟨Z1048,(R Z4057 u51 51),Z1048,Z1048⟩,(R u65 Z1684 65),Z2466,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3331,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1100 70),Z4078,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1725,(R u121 Z2523 121)⟩,⟨⟨(R u12 Z433 12),Z3653,(R u12 Z433 12),(R u12 Z433 12)⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z4155 u51 51) u60 60),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u6 Z1912 6),Z2695⟩,⟨⟨Z755,Z3900,Z755,Z755⟩,(R Z1476 u125 125),(R (R (R Z2140 u41 41) u44 44) u58 58),Z2809⟩,⟨⟨Z950,Z3992,Z950,Z950⟩,Z1582,Z2348,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3390,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1146 71),(R Z4096 u51 51),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u107 107),Z2571⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3735,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R Z1321 u122 122),(R u70 Z1951 70),Z2736⟩,⟨⟨(R u65 Z824 65),Z3918,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1493,(R Z2167 u122 122),Z2846⟩,⟨⟨Z985,(R Z4010 u60 60),Z985,Z985⟩,Z1617,Z2372,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3510,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1184,Z4114,Z1184,Z1184⟩,Z1834,Z2627⟩,⟨⟨(R Z631 u69 69),Z3780,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1403,Z2005,Z2759⟩,⟨⟨Z863,Z3936,Z863,Z863⟩,Z1518,(R (R (R Z2302 u41 41) u47 47) u61 61),(R Z2882 u52 52)⟩,⟨⟨Z1022,Z4044,Z1022,Z1022⟩,Z1637,(R Z2433 u107 107),Z3292⟩⟩,⟨⟨⟨Z315,Z3570,Z315,Z315⟩,⟨Z1215,(R Z4139 u63 63),Z1215,Z1215⟩,(R Z1875 u5 5),Z2679⟩,⟨⟨(R u70 Z673 70),Z3832,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1436,Z2049,Z2787⟩,⟨⟨Z898,Z3970,Z898,Z898⟩,Z1562,Z2329,Z2900⟩,⟨⟨(R Z1055 u69 69),Z4061,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1695,Z2470,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3339,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1110,Z4083,Z1110,Z1110⟩,Z1733,(R u121 Z2531 121)⟩,⟨⟨(R Z446 u9 9),Z3660,(R Z446 u9 9),(R Z446 u9 9)⟩,⟨Z1297,(R Z4159 u60 60),Z1297,Z1297⟩,(R u6 Z1923 6),Z2699⟩,⟨⟨Z775,Z3906,Z775,Z775⟩,(R Z1480 u125 125),Z2145,Z2833⟩,⟨⟨(R Z973 u52 52),Z3998,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1586,Z2358,(R Z3104 u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3434,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1153 71),Z4100,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1812,Z2580⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3746,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1359,(R u7 Z1968 7),Z2745⟩,⟨⟨(R u65 Z832 65),Z3924,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1499,Z2261,Z2853⟩,⟨⟨Z991,(R Z4014 u63 63),Z991,Z991⟩,Z1621,Z2378,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3517,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1193,Z4118,Z1193,Z1193⟩,Z1840,Z2636⟩,⟨⟨(R u6 Z641 6),Z3803,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,Z2022,Z2764⟩,⟨⟨Z876,Z3942,Z876,Z876⟩,Z1523,Z2307,Z2886⟩,⟨⟨Z1032,(R Z4048 u27 27),Z1032,Z1032⟩,(R (R (R Z1661 u35 35) u41 41) u49 49),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3296⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3596,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1252 121),Z4143,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1884,Z2683⟩,⟨⟨(R u70 Z679 70),Z3868,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u25 25) u61 61),Z2060,Z2792⟩,⟨⟨Z926,(R Z3978 u63 63),Z926,Z926⟩,Z1566,Z2333,Z2908⟩,⟨⟨(R u6 Z1069 6),(R Z4065 u27 27),(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1701,Z2474,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1086 70),(R (R Z4071 u27 27) u51 51),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1715,Z2484⟩,⟨⟨(R u65 Z399 65),Z3617,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u121 Z1261 121),Z4148,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1895,Z2688⟩,⟨⟨(R u71 Z726 71),Z3877,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1459,(R u121 Z2098 121),Z2800⟩,⟨⟨Z935,(R Z3985 u27 27),Z935,Z935⟩,Z1572,Z2339,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3375,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1122 7),Z4088,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1744,(R (R (R Z2562 u49 49) u52 52) u58 58)⟩,⟨⟨(R Z468 u76 76),Z3707,(R Z468 u76 76),(R Z468 u76 76)⟩,⟨Z1307,(R Z4164 u63 63),Z1307,Z1307⟩,(R u70 Z1940 70),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R Z791 u76 76),Z3911,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1485,Z2154,Z2838⟩,⟨⟨Z978,(R Z4003 u51 51),Z978,Z978⟩,Z1608,Z2363,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1168,Z4106,Z1168,Z1168⟩,Z1826,(R Z2591 u122 122)⟩,⟨⟨Z616,Z3761,Z616,Z616⟩,(R (R Z1374 u75 75) u123 123),(R u71 Z1994 71),(R Z2752 u125 125)⟩,⟨⟨Z845,Z3929,Z845,Z845⟩,Z1510,(R (R Z2273 u76 76) u107 107),Z2858⟩,⟨⟨Z1001,Z4036,Z1001,Z1001⟩,Z1626,Z2411,Z3257⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3545,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1202,Z4132,Z1202,Z1202⟩,Z1850,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3825,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1422 u76 76),Z2038,Z2780⟩,⟨⟨Z886,Z3954,Z886,Z886⟩,Z1530,Z2317,Z2891⟩,⟨⟨Z1041,Z4054,Z1041,Z1041⟩,(R u65 Z1679 65),Z2462,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3322,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1095 70),(R Z4075 u27 27),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1721,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z412 65),Z3623,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1290 u25 25),(R Z4152 u63 63),(R Z1290 u25 25),(R Z1290 u25 25)⟩,(R Z1903 u69 69),Z2692⟩,⟨⟨Z739,Z3896,Z739,Z739⟩,Z1466,(R Z2112 u107 107),Z2804⟩,⟨⟨Z945,Z3989,Z945,Z945⟩,Z1578,Z2343,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1139 71),Z4093,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1778,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3713,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1318 u122 122),(R u70 Z1947 70),Z2729⟩,⟨⟨(R u1 Z804 1),Z3915,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1490,(R Z2164 u122 122),Z2843⟩,⟨⟨Z982,Z4007,Z982,Z982⟩,(R Z1613 u64 64),Z2368,Z3199⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3500,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1176,(R Z4110 u60 60),Z1176,Z1176⟩,Z1830,Z2623⟩,⟨⟨Z625,Z3775,Z625,Z625⟩,(R u12 Z1389 12),(R u71 Z2002 71),Z2756⟩,⟨⟨Z856,(R Z3933 u60 60),Z856,Z856⟩,Z1514,(R (R (R Z2299 u41 41) u47 47) u61 61),Z2875⟩,⟨⟨Z1013,Z4041,Z1013,Z1013⟩,Z1634,Z2422,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3566,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1212,Z4136,Z1212,Z1212⟩,Z1866,Z2676⟩,⟨⟨(R u70 Z667 70),Z3829,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2043,Z2784⟩,⟨⟨Z895,Z3964,Z895,Z895⟩,Z1534,(R Z2326 u125 125),Z2897⟩,⟨⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1685 65),Z2467,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3333,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1102 70),Z4079,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1727,(R u121 Z2525 121)⟩,⟨⟨(R u12 Z434 12),Z3654,(R u12 Z434 12),(R u12 Z434 12)⟩,⟨(R (R Z1294 u25 25) u58 58),(R Z4156 u51 51),(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u6 Z1914 6),Z2696⟩,⟨⟨(R u12 Z758 12),Z3901,(R u12 Z758 12),(R u12 Z758 12)⟩,(R Z1477 u125 125),(R (R (R Z2141 u41 41) u44 44) u58 58),Z2810⟩,⟨⟨Z951,Z3993,Z951,Z951⟩,Z1583,Z2351,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3415,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1148 71),Z4097,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u107 107),Z2573⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,Z1349,Z1952,Z2738⟩,⟨⟨(R u65 Z826 65),Z3921,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1494,(R Z2168 u122 122),Z2847⟩,⟨⟨Z986,Z4011,Z986,Z986⟩,Z1618,Z2374,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3512,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1186,Z4115,Z1186,Z1186⟩,Z1836,Z2630⟩,⟨⟨(R Z632 u69 69),Z3782,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1405,Z2011,Z2760⟩,⟨⟨Z872,(R Z3937 u63 63),Z872,Z872⟩,Z1519,Z2303,(R Z2883 u64 64)⟩,⟨⟨(R Z1025 u5 5),(R Z4045 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1638,(R Z2434 u107 107),Z3293⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3589,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u121 Z1246 121),Z4140,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1880,Z2680⟩,⟨⟨(R u70 Z674 70),Z3854,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1442,Z2051,Z2788⟩,⟨⟨Z899,Z3972,Z899,Z899⟩,Z1563,Z2330,Z2903⟩,⟨⟨(R Z1056 u69 69),(R Z4062 u63 63),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1696,Z2471,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3341,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1113 7),(R Z4084 u51 51),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1736,(R u121 Z2532 121)⟩,⟨⟨Z453,Z3661,Z453,Z453⟩,⟨Z1298,Z4160,Z1298,Z1298⟩,(R u6 Z1924 6),Z2700⟩,⟨⟨Z781,Z3907,Z781,Z781⟩,Z1481,Z2147,Z2834⟩,⟨⟨(R Z974 u52 52),Z3999,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1587,Z2359,Z3158⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3436,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u71 Z1155 71),(R Z4101 u63 63),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R (R Z1820 u35 35) u44 44) u52 52),Z2583⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,(R Z1370 u123 123),(R u7 Z1974 7),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z834 65),Z3925,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1500,Z2263,Z2854⟩,⟨⟨Z995,Z4032,Z995,Z995⟩,Z1622,Z2379,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3519,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,⟨Z1194,Z4119,Z1194,Z1194⟩,Z1846,Z2639⟩,⟨⟨(R u6 Z644 6),Z3805,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1412,Z2023,Z2768⟩,⟨⟨Z878,Z3946,Z878,Z878⟩,Z1525,Z2309,Z2887⟩,⟨⟨Z1034,Z4049,Z1034,Z1034⟩,(R u65 Z1670 65),(R (R Z2457 u44 44) u47 47),Z3297⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3602,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 Z1255 121),(R Z4144 u60 60),(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1886,Z2684⟩,⟨⟨Z682,Z3873,Z682,Z682⟩,(R (R Z1453 u25 25) u61 61),Z2061,Z2793⟩,⟨⟨Z928,Z3981,Z928,Z928⟩,Z1567,Z2334,Z2909⟩,⟨⟨(R u6 Z1071 6),(R Z4066 u27 27),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1704,Z2475,Z3314⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477948 ok2477948)
