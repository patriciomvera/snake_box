import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2458780 : Store4 := (node (node (node (node (node (lf 286727) (lf 16040468655) (lf 122060556427418) (lf 3293455)) (node (lf 663569) (lf 8389140541) (lf 9445746396616225063072) (lf 3318163)) (node (lf 10537361557) (lf 125907840344261) (lf 69826572574799) (lf 13422362631)) (node (lf 125906229436579) (lf 16040845519) (lf 208915598770236) (lf 138550545711156))) (node (node (lf 565253) (lf 132504104607917) (lf 8389369885) (lf 3309861)) (node (lf 3557007381) (lf 1135011022027194524) (lf 15638241449) (lf 3424627)) (node (lf 6375596059) (lf 114912455614661) (lf 17114718415) (lf 12080783412)) (node (lf 26940786663461) (lf 6107586627) (lf 140754603065566) (lf 128655746220096))) (node (node (lf 7379382255801213173892) (lf 11437512784544503578646) (lf 123710025195727) (lf 3408183)) (node (lf 12282224791) (lf 140200686117047) (lf 59930565173323) (lf 3473791)) (node (lf 53328528777241) (lf 129207314800843) (lf 9445818464107209818288) (lf 92369177608216)) (node (lf 10994736874783114616866) (lf 14899789974) (lf 141303956250849) (lf 136354072559706))) (node (node (lf 647175) (lf 136901614297257) (lf 12986944728738600517712) (lf 3342663)) (node (lf 6107127827) (lf 9445602264933595545760) (lf 68727060930637) (lf 15033171973)) (node (lf 2885984291) (lf 15906513101) (lf 8523800631) (lf 109962437656616)) (node (lf 11879686309) (lf 16711885001) (lf 3416479) (lf 139653681234026)))) (node (node (node (lf 1335429) (lf 12819226791) (lf 68725987057755) (lf 3227927)) (node (lf 1712273) (lf 8389107757) (lf 15906676933) (lf 3490145)) (node (lf 12684894365) (lf 1468216364241534982) (lf 16175194347) (lf 15033491552)) (node (lf 1368103) (lf 62127843418185) (lf 1153060608667254972) (lf 119858981978166))) (node (node (lf 1613957) (lf 3691421747) (lf 1135028616763637916) (lf 3162411)) (node (lf 810733705035423876) (lf 4362592287) (lf 16712016073) (lf 3219847)) (node (lf 12819112095) (lf 8560262142083443753096) (lf 62129856946225) (lf 12886089792)) (node (lf 97318121824421) (lf 6241853461) (lf 140203706269886) (lf 139650862661696))) (node (node (lf 630801) (lf 104465954168998) (lf 17114603743) (lf 3440955)) (node (lf 10330573011789929414664) (lf 140200551833759) (lf 61030076801067) (lf 1106053)) (node (lf 87046201075363972919820304) (lf 5436448843) (lf 974931) (lf 109961363914776)) (node (lf 128654538801323) (lf 6510288921) (lf 9482770506747171700928) (lf 128657893703776))) (node (node (lf 9961593105864873607174) (lf 106115288604825) (lf 12986944727638820388896) (lf 3375445)) (node (lf 120407060603027) (lf 4765294659) (lf 132507057873125) (lf 16643981317)) (node (lf 6644129827) (lf 7449747535) (lf 8121139288) (lf 128654135607336)) (node (lf 15906218149) (lf 123709622395033) (lf 3547567) (lf 138555109113976)))) (node (node (node (lf 1597575) (lf 62125695688745) (lf 68725718605901) (lf 3195163)) (node (lf 5570224147) (lf 68723839311925) (lf 15973810374) (lf 3309933)) (node (lf 14832607389) (lf 13893181639) (lf 16175194319) (lf 16644104312)) (node (lf 100617059377319) (lf 132506252353741) (lf 1720444884563640382) (lf 131953610063926))) (node (node (lf 581639) (lf 1387141674136125476) (lf 69825498701915) (lf 3309867)) (node (lf 100615582834835) (lf 4228309039) (lf 128108474212521) (lf 3441021)) (node (lf 14966579355) (lf 58829979623499) (lf 1657386792661942320) (lf 15033573472)) (node (lf 8560081976655523119240) (lf 1531274456746983444) (lf 141304359002305) (lf 131954818023496))) (node (node (lf 1679505) (lf 104465886920854) (lf 14967070927) (lf 3375425)) (node (lf 7969714099905612644488) (lf 1144019871287591070) (lf 130857723322570) (lf 11274616837)) (node (lf 123708011454623) (lf 7315628109) (lf 2072825) (lf 128653061865496)) (node (lf 7315267629) (lf 66526963769417) (lf 3162371) (lf 139653010145376))) (node (node (lf 1302663) (lf 9150449853405433594024) (lf 141302345474265) (lf 3490133)) (node (lf 1286173) (lf 13624713411) (lf 139104127639725) (lf 139271)) (node (lf 93469629776035) (lf 14027448519) (lf 16712016089) (lf 100067638165556)) (node (lf 7449485359) (lf 1794139) (lf 3244301) (lf 7449485359)))) (node (node (node (lf 873787397950718084) (lf 106114751783081) (lf 6510321693) (lf 3211553)) (node (lf 84672462880915) (lf 106115557138605) (lf 15973531814) (lf 3457393)) (node (lf 4228128799) (lf 1695943) (lf 16040943823) (lf 10200743953)) (node (lf 12282290339) (lf 8855446076609906966672) (lf 141304358887647) (lf 109964048269376))) (node (node (lf 1630343) (lf 12416622757) (lf 69825364451407) (lf 3473717)) (node (lf 12282175639) (lf 8523341855) (lf 1925227) (lf 3359103)) (node (lf 8191210140627843104918) (lf 120410416455883) (lf 132506789224625) (lf 16644186232)) (node (lf 1400875) (lf 14899937478) (lf 141304358904033) (lf 123159932829786))) (node (node (lf 918828892453732484) (lf 106115288719529) (lf 140202699612319) (lf 3522881)) (node (lf 7969822190145161560200) (lf 1441187619047702560) (lf 1941613) (lf 12885991488)) (node (lf 8264866511433774596240) (lf 14832738507) (lf 1876149) (lf 139648178307096)) (node (lf 11879686315) (lf 12691900407449987383320) (lf 3227907) (lf 16913301628))) (node (node (lf 1695903) (lf 1414164371881738266) (lf 8302034753247350751392) (lf 3391835)) (node (lf 4093911069) (lf 42336097181763) (lf 1957999) (lf 12080021511)) (node (lf 29140078370853) (lf 14966972619) (lf 141303956054201) (lf 15302295604)) (node (lf 7449468967) (lf 12765570287955625000986) (lf 3162383) (lf 7449468967))))) (node (node (node (node (lf 548883) (lf 11745452199) (lf 122060489179290) (lf 3326223)) (node (lf 1187977) (lf 4094074925) (lf 7181459523) (lf 3375457)) (node (lf 12684861595) (lf 918844288368394372) (lf 69826572574767) (lf 13422878792)) (node (lf 125905692598437) (lf 53331750412361) (lf 208915598639164) (lf 139650057355316))) (node (node (lf 1122437) (lf 132504104607913) (lf 123709890977997) (lf 3162407)) (node (lf 86321931657363) (lf 1564735) (lf 16712081641) (lf 3252619)) (node (lf 4228112407) (lf 128107132035209) (lf 17114718383) (lf 12214255633)) (node (lf 1333091880732508196) (lf 6107586579) (lf 140754603065534) (lf 131954281152576))) (node (node (lf 7379454313395251101828) (lf 11437512780695877238806) (lf 140202833862875) (lf 3424567)) (node (lf 6715326495144419672198) (lf 140200686117039) (lf 59930565173291) (lf 3506559)) (node (lf 53330676293661) (lf 129207314768067) (lf 9445818464106941382832) (lf 98966247473176)) (node (lf 129204227498147) (lf 1777753) (lf 141303956250817) (lf 138553095848026))) (node (node (lf 385055) (lf 136901614297241) (lf 12986944728738600517664) (lf 3424585)) (node (lf 10404368998033204142098) (lf 9445602264933595480224) (lf 68727060930605) (lf 15033475168)) (node (lf 6644080675) (lf 14832738501) (lf 2039929) (lf 119858042454056)) (node (lf 12685025453) (lf 14564270233) (lf 3449251) (lf 136355548954736)))) (node (node (node (lf 1597573) (lf 16040452263) (lf 53332555816989) (lf 3408153)) (node (lf 1543675923) (lf 8389107741) (lf 1062977070777794724) (lf 3514795)) (node (lf 14832378013) (lf 13490512067) (lf 140203907735787) (lf 1867783)) (node (lf 10846892702916925472774) (lf 62128917192781) (lf 2089087) (lf 123157516910646))) (node (node (lf 73735) (lf 434227) (lf 1135030266232406172) (lf 3195179)) (node (lf 1237015) (lf 8523358271) (lf 16712016041) (lf 3375485)) (node (lf 14966595743) (lf 1663051) (lf 62129856716849) (lf 13422960712)) (node (lf 97318121824393) (lf 1531274456747098180) (lf 141304359002361) (lf 119860189937736))) (node (node (lf 368669) (lf 104465954168982) (lf 15101321375) (lf 3506491)) (node (lf 10330573015638421438472) (lf 864796144030826654) (lf 61030076604459) (lf 1089553)) (node (lf 123705863954589) (lf 5436448837) (lf 974899) (lf 119856968712216)) (node (lf 3020251173) (lf 8120901705) (lf 9482770506747171569856) (lf 131956428636256))) (node (node (lf 1302673) (lf 136902151184553) (lf 141302345490641) (lf 3391829)) (node (lf 120407194820755) (lf 6644392003) (lf 132507057873101) (lf 16644087928)) (node (lf 11208532131) (lf 7449731147) (lf 991320) (lf 131952670539816)) (node (lf 15906349229) (lf 136904298930329) (lf 3383707) (lf 139654620758136)))) (node (node (node (lf 1335443) (lf 62126769446959) (lf 68725718605853) (lf 3244315)) (node (lf 5570256915) (lf 68723839311917) (lf 15973810342) (lf 3342701)) (node (lf 1302559) (lf 1646791) (lf 16175194287) (lf 16912539772)) (node (lf 11745435815) (lf 132506252353737) (lf 1720444884563509310) (lf 136351656640566))) (node (node (lf 1122439) (lf 1387141674136125460) (lf 53332690034719) (lf 3375413)) (node (lf 10268893331) (lf 4228309023) (lf 136905372803241) (lf 3473789)) (node (lf 12819095703) (lf 58829979639883) (lf 1657386792527724592) (lf 1867793)) (node (lf 8560118005452542083208) (lf 14967054535) (lf 141304358969585) (lf 136352864600136))) (node (node (lf 1417373) (lf 106115288719541) (lf 17114587355) (lf 3408193)) (node (lf 7969822190145161576596) (lf 1144019320927797406) (lf 130857723322538) (lf 12080021509)) (node (lf 106113677893785) (lf 100344827939109294114947140) (lf 2040037) (lf 131951596797976)) (node (lf 4094009381) (lf 53332287234073) (lf 3187075) (lf 15705342058))) (node (node (lf 1433735) (lf 9150418326558640242840) (lf 141302345474209) (lf 3539285)) (node (lf 1946378261) (lf 13624729795) (lf 132507057823949) (lf 10200743943)) (node (lf 1351717) (lf 14966989007) (lf 16712016057) (lf 105565196386356)) (node (lf 4228243499) (lf 52233044189211) (lf 3260685) (lf 4228243499)))) (node (node (node (lf 1089541) (lf 132503030849705) (lf 68725987057741) (lf 3277089)) (node (lf 1220629) (lf 106115557138589) (lf 16175145189) (lf 3482023)) (node (lf 6375612447) (lf 1646665) (lf 16040943791) (lf 10201735192)) (node (lf 12282355879) (lf 745555) (lf 141304358887615) (lf 119859653066816))) (node (node (lf 40134926082057) (lf 1499191) (lf 69825364451359) (lf 3506485)) (node (lf 100615985488019) (lf 69823216672799) (lf 61030211084387) (lf 3383707)) (node (lf 1318945) (lf 120410282221763) (lf 9445818464107210014928) (lf 16912621692)) (node (lf 7181017131) (lf 14899937430) (lf 141304358904001) (lf 15302606938))) (node (node (lf 253969) (lf 106115288719513) (lf 17114587343) (lf 3547567)) (node (lf 1269787) (lf 1441187618913386528) (lf 68727060930667) (lf 13422862408)) (node (lf 8265006124671624773776) (lf 15906480331) (lf 138555109966004) (lf 98967321215016)) (node (lf 11611234469) (lf 15101272265) (lf 3260675) (lf 17047519358))) (node (node (lf 1695919) (lf 1414163271698956314) (lf 9445746397716005191840) (lf 3440987)) (node (lf 6241394717) (lf 4899512387) (lf 69826572574827) (lf 12214255623)) (node (lf 10773096719422698307588) (lf 16040714443) (lf 1153058409375531192) (lf 128654940913716)) (node (lf 7449600047) (lf 12765561280206010400794) (lf 3211535) (lf 7449600047))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819226795) (lf 1810525) (lf 3162391)) (node (lf 1319057) (lf 4094074909) (lf 7181459491) (lf 3408225)) (node (lf 14832345243) (lf 1026932878448541828) (lf 69826438324303) (lf 14630469639)) (node (lf 6641602578041397330052) (lf 62128917192783) (lf 17249050861) (lf 105565330604086))) (node (node (lf 1220741) (lf 7084346957107568115856) (lf 123709890977949) (lf 3227943)) (node (lf 99516071190675) (lf 4362592311) (lf 16175145161) (lf 3449251)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 9372026984762365821102) (lf 12215001142)) (node (lf 1333091880732508168) (lf 5973368853) (lf 140754602934462) (lf 136352327729216))) (node (node (lf 237585) (lf 93696104730988573316399126) (lf 123710025195679) (lf 3359035)) (node (lf 1253401) (lf 140200686117023) (lf 59930564976683) (lf 3539327)) (node (lf 53330676293657) (lf 981897982156300482) (lf 9445818463007429755056) (lf 100065759117336)) (node (lf 129204361715875) (lf 6510288969) (lf 141303956119745) (lf 139652607492186))) (node (node (lf 647199) (lf 136902151184565) (lf 12986944728738600452128) (lf 3342667)) (node (lf 87421711769747) (lf 9445602264933327044768) (lf 13429734148749316948012) (lf 1867781)) (node (lf 2886000675) (lf 15906611405) (lf 8121139288) (lf 123156577386536)) (node (lf 15906250925) (lf 16711884953) (lf 3482023) (lf 138554572243056)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 6241869901) (lf 3490073)) (node (lf 1812111379) (lf 35738221977645) (lf 15637995687) (lf 3162467)) (node (lf 12684861589) (lf 13490512067) (lf 132507192090831) (lf 1867911)) (node (lf 10846928735012479320070) (lf 62128917192777) (lf 69826438225983) (lf 15302311990))) (node (node (lf 188423) (lf 450611) (lf 1826911) (lf 3244331)) (node (lf 10256524826167014998022) (lf 69823350956087) (lf 15638012073) (lf 3391869)) (node (lf 10671579287) (lf 50032947060803) (lf 1657386792662171728) (lf 14630469649)) (node (lf 101716705222821) (lf 1531274456747098132) (lf 141304359002353) (lf 123158724870216))) (node (node (lf 9887797121271134814212) (lf 101167352037526) (lf 140202833862863) (lf 3522875)) (node (lf 101715631349911) (lf 1144019871287656622) (lf 13355938164705535475786) (lf 1187973)) (node (lf 106113677910169) (lf 6241755205) (lf 811091) (lf 123155503644696)) (node (lf 7315234859) (lf 5973286937) (lf 9482770506746634698944) (lf 136354475212896))) (node (node (lf 1433745) (lf 136902151184537) (lf 123710025113761) (lf 3424597)) (node (lf 86871888846994) (lf 97322144410151951708749891) (lf 132507057873069) (lf 16912523388)) (node (lf 11476967587) (lf 7449862223) (lf 17249018073) (lf 136350717116456)) (node (lf 1433647) (lf 136903761928345) (lf 3178765) (lf 139654889193596)))) (node (node (node (lf 1597587) (lf 62126769446957) (lf 6510321741) (lf 3277083)) (node (lf 10403094675) (lf 68723570810925) (lf 15570878630) (lf 3285391)) (node (lf 2214846491) (lf 13893165251) (lf 140203907735727) (lf 17046683655)) (node (lf 12282306727) (lf 8265082710607389065360) (lf 1720444884026638398) (lf 138550679928886))) (node (node (lf 1237127) (lf 1387137825643986964) (lf 69825498701903) (lf 3391797)) (node (lf 100615985504407) (lf 8523341879) (lf 136904835670185) (lf 3506557)) (node (lf 14966579351) (lf 58829979607107) (lf 141303419363505) (lf 1867921)) (node (lf 8560118009301034123400) (lf 14564253847) (lf 141304358969569) (lf 138551887888456))) (node (node (lf 1679517) (lf 101717107974313) (lf 14967070879) (lf 3440961)) (node (lf 7969822186296669536392) (lf 1581121) (lf 1071986469458493610) (lf 12080685108)) (node (lf 123708011454621) (lf 14027432139) (lf 2039989) (lf 136349643374616)) (node (lf 7315234853) (lf 66526963769369) (lf 3195139) (lf 16107995248))) (node (node (lf 1695879) (lf 9150449853405299277976) (lf 123709622460577) (lf 3178841)) (node (lf 6241361947) (lf 111063963566275) (lf 132507057823917) (lf 10201653272)) (node (lf 29139809902627) (lf 16040730831) (lf 16711884985) (lf 109963242962996)) (node (lf 7449468971) (lf 52232909840411) (lf 3293453) (lf 7449468971)))) (node (node (node (lf 172037) (lf 132504104607919) (lf 68725987057693) (lf 3178789)) (node (lf 3556941843) (lf 1135012671898681516) (lf 16712016101) (lf 3359091)) (node (lf 2080595991) (lf 12101460473106039095304) (lf 140203773485263) (lf 11274616849)) (node (lf 6715398561535624495238) (lf 680003) (lf 141304358756543) (lf 123158187999296))) (node (node (lf 110512261243017) (lf 11437260579116744491030) (lf 12913153249393756454942) (lf 3522869)) (node (lf 10671546515) (lf 106115691372719) (lf 61030211084363) (lf 3408255)) (node (lf 53328528793625) (lf 129207314784459) (lf 9445818464107210014896) (lf 17046683665)) (node (lf 7181033515) (lf 14497136790) (lf 141304358772929) (lf 128657491050586))) (node (node (lf 385041) (lf 136902151184567) (lf 17114587295) (lf 3490115)) (node (lf 6107144219) (lf 7121298999747529801888) (lf 68726792478797) (lf 14630469637)) (node (lf 1335331) (lf 14027432133) (lf 8523817079) (lf 100066832859176)) (node (lf 12684992683) (lf 16711950553) (lf 3326211) (lf 136355146301546))) (node (node (lf 927837191354318982) (lf 1414164371210584090) (lf 9445746397716005126304) (lf 3490139)) (node (lf 6241361941) (lf 5167947843) (lf 62129856929871) (lf 12214919222)) (node (lf 95119098552483) (lf 14966972615) (lf 2072701) (lf 131953475846196)) (node (lf 11879702699) (lf 122060556427466) (lf 3244303) (lf 11879702699))))) (node (node (node (node (lf 1204357) (lf 16040452267) (lf 6510321755) (lf 3211543)) (node (lf 1450129) (lf 8389107765) (lf 1594332548849745954) (lf 3440993)) (node (lf 10805813397) (lf 1630279) (lf 69826438324271) (lf 14630838362)) (node (lf 8412526040113556504708) (lf 53331750395977) (lf 17249050845) (lf 109963377180726))) (node (node (lf 1351813) (lf 8855301943827497320592) (lf 1008927827197264028) (lf 3457321)) (node (lf 810731505810817156) (lf 4362592303) (lf 16175145129) (lf 3187075)) (node (lf 10805829783) (lf 8560262142083443769480) (lf 1974385) (lf 12885426193)) (node (lf 1333091880732491784) (lf 6241804309) (lf 1153061708313116862) (lf 138551351017536))) (node (node (lf 368657) (lf 105015642742935) (lf 15101321423) (lf 3391803)) (node (lf 48929945346069) (lf 140200551833775) (lf 61030076801099) (lf 1089543)) (node (lf 87045020344130017658339344) (lf 1053955576194228418) (lf 974947) (lf 105563317338136)) (node (lf 95669055742114) (lf 8120967257) (lf 141303419248833) (lf 15302656096))) (node (node (lf 647215) (lf 136901614280857) (lf 12986944728738332016672) (lf 3457357)) (node (lf 120407194837147) (lf 9445602263833815416992) (lf 13429788193594314162220) (lf 1867909)) (node (lf 3422871587) (lf 6376005711) (lf 991350) (lf 15302197288)) (node (lf 12684992677) (lf 136904298930377) (lf 3514795) (lf 139654083887216)))) (node (node (node (lf 1335431) (lf 1450033) (lf 8389369947) (lf 3162395)) (node (lf 1812127763) (lf 35738221977629) (lf 16040648871) (lf 3457387)) (node (lf 14832345237) (lf 13893181639) (lf 17114734831) (lf 16643981319)) (node (lf 11342766243) (lf 132506252353743) (lf 1720444884563640414) (lf 128655075131446))) (node (node (lf 319495) (lf 1482805) (lf 53332690034767) (lf 3260715)) (node (lf 10256632915856606773254) (lf 69823350956079) (lf 132506789388489) (lf 3416479)) (node (lf 12819095707) (lf 58829040083011) (lf 1657386792662171696) (lf 14630920282)) (node (lf 8560118009301034123428) (lf 1531272257321074708) (lf 141304359002337) (lf 15302459464))) (node (node (lf 1286289) (lf 855785096552431766) (lf 140202833862815) (lf 3350935)) (node (lf 6789122479188201341064) (lf 1144019871287656606) (lf 13355938164155175485482) (lf 10201636888)) (node (lf 123705863954585) (lf 7315497029) (lf 1666396739890462770) (lf 15302066200)) (node (lf 3288703013) (lf 8120901657) (lf 9482761497348356702400) (lf 138553498501216))) (node (node (lf 1695889) (lf 136901614182553) (lf 123709890961617) (lf 3473749)) (node (lf 119857371906203) (lf 13356277955) (lf 139104127639757) (lf 17046741118)) (node (lf 11476983971) (lf 14027448523) (lf 17249018041) (lf 139649252048936)) (node (lf 3288719399) (lf 1117015867454455960) (lf 3195149) (lf 3288719399)))) (node (node (node (lf 1597603) (lf 62126769446953) (lf 8389402717) (lf 3178785)) (node (lf 10403111059) (lf 68723570810909) (lf 130857454583974) (lf 3408241)) (node (lf 2214846487) (lf 1630403) (lf 17114718443) (lf 17046757502)) (node (lf 11745419427) (lf 8855378520966094717072) (lf 14093884494345342271550) (lf 139650191573046))) (node (node (lf 1368199) (lf 11363464594523139899412) (lf 69825498701855) (lf 3424565)) (node (lf 10671562903) (lf 8523341871) (lf 9150666052578913616040) (lf 3539325)) (node (lf 14966841503) (lf 12175328513094859710530) (lf 141303419347177) (lf 16643981329)) (node (lf 8560118009301034107016) (lf 14966907031) (lf 141304358969537) (lf 139651399532616))) (node (node (lf 1679533) (lf 101717107974297) (lf 140202699612367) (lf 3473729)) (node (lf 7969822190145161576584) (lf 1441187619047702576) (lf 130857655943338) (lf 12214902838)) (node (lf 123708011454617) (lf 13758980293) (lf 2072805) (lf 138548666662936)) (node (lf 7315365933) (lf 66526426767385) (lf 3219847) (lf 16644866168))) (node (node (lf 1433759) (lf 1414164371881738282) (lf 141302345441441) (lf 3359067)) (node (lf 2214830101) (lf 1613893) (lf 9298240007367613317292) (lf 11274616839)) (node (lf 29140078338083) (lf 13893198023) (lf 141303956185305) (lf 123157382692916)) (node (lf 4228243495) (lf 12765570287955625001034) (lf 3326221) (lf 4228243495)))) (node (node (node (lf 303109) (lf 132503030833321) (lf 8389369933) (lf 3227941)) (node (lf 3556974613) (lf 1135012671898681500) (lf 15638241481) (lf 3391859)) (node (lf 4228112411) (lf 12101460473106039078920) (lf 140203773485231) (lf 12080021521)) (node (lf 1384489) (lf 679955) (lf 140203773386943) (lf 15302393920))) (node (node (lf 6198790635083801870468) (lf 11437512784544503578662) (lf 15101321435) (lf 3359031)) (node (lf 12282159251) (lf 106115691372703) (lf 61030211084331) (lf 3441023)) (node (lf 53330676293663) (lf 120410416439491) (lf 8892402629997261095088) (lf 17046839422)) (node (lf 7181000739) (lf 122060287819926) (lf 141304224751841) (lf 131956025983066))) (node (node (lf 647185) (lf 101717107875993) (lf 1843297) (lf 3227975)) (node (lf 6107160603) (lf 9445602264933595545776) (lf 68726792478765) (lf 14630821978)) (node (lf 2617548835) (lf 14832771277) (lf 8121147447) (lf 105564391079976)) (node (lf 15906218155) (lf 15101272217) (lf 3350935) (lf 138554169589866))) (node (node (lf 270353) (lf 4362575925) (lf 9445746397715736690848) (lf 3277151)) (node (lf 10805813403) (lf 5167980613) (lf 62129856929839) (lf 12885426183)) (node (lf 125905424130211) (lf 16040714439) (lf 208915598770268) (lf 136351522422836)) (node (lf 11879702695) (lf 999920078253801626) (lf 3260687) (lf 11879702695))))))
set_option maxRecDepth 524288 in
private def p2458780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c3400c464f8e0e0062039c073003101c60388018807300e400c4037806e006203ac075003100d601a8018809b193c02640058c9e0012034c68100d117ce34a85f28bbb1a542ee45db8d2a176a2ecc6a30bb1187e351861e8c131a8c304462b8d5218aa243c6a7090d18a635386288c471a9c31146058d4e18122a7c6a50a9d1976357869e8cb71abc33c46478d5e191a2fbc6bb0bed193635d86768c03196c32642ed8d160bb22ffc68b0cf90d4e34d83528a9f1a842a745f78d3a153a243c68d090d0d4e333835285db197417640698c0201a22f9c5ff00d101362fb804c8be317c402645dd8be60132002c5dd0009176e2ed80048bb31764002486d802221b2437c0111159204601c88709017158446943d184b622fa1ccc039102102b601680ac828f01fc0a3414980fe05220bdc01f02f502be01680ae831700bc0c5418d805e0632184c03106110d86044836080870f941e84029805221ba019c03300850e560448394872f02241cc422581120e5a053c025014d021e0438224807f00cc01f4041806601020acc08502b10c0e01c880a818700d4061419d806e0672113c029060502a601280a8830f021c113415b810a056a013c027030d06160138184916f0d5c45b429f80520a7a470c14505b1237e18c849891ab14f41ba85448d1f0d0428c84d08c6f1a6c34745fb8d4a18da2f7c8d70a0a01a42fd86a90bde235426f84dd0099237627584ed00b117e62fc806891b711242d248d9827611a246bc41d052e160a46ac5810afe0a5c14a841b009907e60fd81f9047d234e15d84370b25234607e82328beb013434085f4919f136c2c0447588ea15122eac5d500092336204857e9197145c2d448c988a616a225ac4b50af514be29785810d2f20e434b44f589b2134a279c4f509e5231e0ca8248918b08b415a827891871ff42c882ab0f090b3e0cc8250859b0b3c03b82cc81f31ac4343841d0b0603e423148c1826e0b4245fc2bf016a092a1b0c36107291a7e34f854e908f00dc42348bd859222ee22e85a4917304cc1e045f98d4e17e245bc2f1068d22d61158230916716ac2d04533842e14ca336c6a50cd922c616c863f048122be11488af10ed1b06360888d911a1ce2331c6a50cc522be35886430481196600a80970cb11b0635686c0915b005418b80c307811b06456804f077602e438d83b906261b02456c7251157157c2b348a984d20b72453c5170b4120861e3856a8e57225c39c46578d32195a360c72b07af0f5c2b545318d8214c434cc69b0d3119c633888210465229617b83aa8bfb17f4034484b9096118a344c68b0d11228e26d857e914302ac120489f90be160a44ec85f0b1d223e2318583084f20e434243d1810a020c05c826301ad01461c683d108c1013e028804f111e112422984268cbf197c0344565878e159211ac09f0469226e1e2838d08c1223e44788990aa21ce2321c6a50c85226639f88978aba159a44ac0b901ad224e1e7856891230aac2c9488f80a2013c215843f085122362a987349117085c297488989f6163a443c199093122160cc84948cb30d1c20145e98bd21962441c38d0a5922061c685328bc708fc32185e30d7e16422eac6a90ba9200e401806890ff12b424845ed8bda013243ec2870b0521ee04f83ac8d5b0f0c2b545e18bc21ab443cc2870b01174e1ee87388ba3174c2e8436986d21cfa43bc2910b051ae604f8232837706ec0df83f907ee0374070833506622002182c2ab0b290a7e178835706090a7614f8053053917ae2c186ab0bd61ae43fe48758a2621ce0cb849290e316842d282c51015219618c886490df0d8c181486d862e21b424883c10a261444060807c90db005c18b8491092a144c0ce486b8a26150a065c03b019521a621887c090cf049c09982e290830f8c42048658a221242431c2ad0b2121862bf885f903e1aaa42ec8590dd10ec62b082ad0b250da62ae856886cf0d9c1b44021804200741d84603856a164a2efc0690bbe180a42dc28704f121662a986e489e713cc02c48578b061fce3f9863690ab1fcc3364853832a124a428c45b109f14842d0484d86261242412c1951049212e40f8682909318d43054847841201f2422c6350ca50da61b4858e8c6b1abc31a4843887e0eea306c68b0c19210618983bc907f0c4c1df463f8c7e1aec328460f8d4e183a1b6c59306da1642308c6a90c21189e14085828bcb1794313483d88a20d0420143b1882e0ec241dc259049d20e635786ac906f12742484835903e18ca419c195049920c621683ba905f094c125482d845a08fa415c455078120a61a184028c7b17a431e482784d6088c0da482584aa09322f3c5e70ce1208e33888218d1618ea335c6af0cd5207e35d86b8903b114c1e0481b8812160a312c6a30c49206613b86458bd6191240bc01f003a08d240ac3130929197e2fe86a30cbd18be34a862e902708ac143823090170dfc40548118a460dfc03e480f831e12ac24a480d8aba1642405c20d00f920262d985a0900f16b42d047f78fee0012402c4d309ae07ac1ad8058900717ec2ebc04d0bae17ba2e8c5d100092006002804d0ba21a9c2f644f18d7618fa277c4f109de01623ffc34108ae0ff23fec561056a16423fdc2910b011fe618983b88fef01a42ea86a90bf51fd62fd80688fe7178c35847f181720ef23f7c1950929) (ReplayFast.packedGroup 6 0x1c1614088e08de324f41f28771045a20c236ec92d0d47131c3bf46658aa61a8a264c3e10ff1131e2a9877886d714242694005800a24e2010c32d07ed0016010822b11ea0a1c00287650e3a1b4437b8763081210c419b887d05720adc35886ab0bf6193440f88b50466163c1a4c39b013a153c1fb816312990016264802111ea08ac1438005066e1b74382872d082e21f43558645103e09dc2c8859306da07d421b83a4866f1024218887d10be164a175c41710fa1aac40f856510d2164a002c90f05560adc15c822b050e105c43e86b10d561ad42fd864d103e1a2440b88b5120606941198175013a027c4a784310736163c1fb854f06d6131c1758349066e199402686f100090d26024834908ca051c30b85f912a3154c385494f8aa61eea487c2b7057208ac1438417121e21f41e386b10d561f04374870f0e6e17ec326881f08620e6c45a82330b1e0fdc2a78175013a25361b582eb0fed023e08e808f01c5252e08f893a9293003c340494787ca20c24a2c6b50d12118a1c3c41b070d0cbe15b82b904560a1c21a858d0bfa1fd42ec85d711fe0cbc26e84830999250e26181c0928322d40d2880182ea200249dc22b034a08cc2ee808d0c2a038a010c02112731f442b289338fd61bfe2a987da804323d437f802109931c9c499404b84561ac435585fb0a9e191413c827702d213240e0804b02f2038c04e8236903308ac14383a506da1afc35e85fb1072191c48181a510fa09e420f893b0c1e17b21d2c22b050e17cc2fc8615074a21f42c0841f084217b40d281cd103218ca1d2c22b0d621aac2fd8645127609e2010c22b050e105c43e86ab0c8a207c13c82770b22164c0fa842d086e243401083c3078a0e943fc8760874b1ac41f8828703ea17ec11588b5034a08cc49d8175074a18542a7862f09920702010c41710fa1aac40f8593086a10dc2c882870456191413b81f504f21ad434486b10bf619b441c83f1004224d449c871d0dee17cc3fa861501c6028411b83ad02c20e7249fc0a1046d24f61f28870927319b449a8593086e10b42c881f50bf60fc411588b512060694119893b02ea027c3098615127218bc1f281c110620eec48280b90df61762486c435086e243420b887d0d6217ec1f88287121e0f1c38787370fea184449dc22b120608cc04e80e2926b0e7c04e83ac921f105c43e86b10cda008435a86890d56207c2fd822b050e159445a8903034a08cc387873702ea027448746ff91ea24d437f87278aa61f1a37fc287082e21f435885fb0dfe1c9a491c5530ecd1c9e155875f056a1d741158233013e248c3a046ff882e21f435a86890d56207c35885fb0cda0aac15b82b5057208ac1438817116a240c0d2823302ea027404f86ff07861c9c24689078aa61e7a393c5530e9d123648389370aa612343c646ff92761c9c37f890e927724e42a989230f1924e638c86f3121d24de1f2857a926b24c4499c8970f9924c620b887d0d6217ec15582b5054608ac1438233013e15943c9875505061e92487c911086a243a488c5f912221fd2497c77b09f61df2496c5650eed24462f689110ba924ae252884c9253073413d4927862612621cec39d073e1752479c5f90fea17f42ec85ed11e62442492c16f038d20c632086bd0482164c0558830924709b41f2857b091b02e41de848d0499211613f884492431ea41528796923f02e4420491d923606641e084511201246e0cc8319120124663c982a3034d245e1208792922b036c20049138aae1f5a488c39d05fa0eaa304c24103f21824056490f86ce1182486c5650ed9010e39280430e35242e3ea84fb0fa524263d084fb0f45241e136825d0e8924161ce84830a9d211604f88e1108a08ca0e1c1c309a5240e1158285014208ca480c011001a00da47fc6110c56070413d808d01c523f601d831e91f70c5c24c48f791ee09e247cc509092123de30086c491eb159c47848f3883210542eb41a584560692478c8e911df23ac3f448ed84ba069a475c5530fb123a62ab85510fad239e1ce839f0ba1239620a838691c7226c3a948d3871a0f4c23048bf8172034a43dc3c910f522b6174830890e302e41dd4387870e1182397c76d0e261f8a141c25b034f02e412541a5850605e4118418d834e06940af818c87470e8c1d080df0fed1c5e2f486c48e27085c16b4711856a0902386c2b9056e200a384c0e110011c1e1c6831c8e071cbc008800d001e193a304c6090bf91bf60a385dd0c351bd63e684090f811bb622d845d00210dce1b9837d064d1b7e152828105ad0e2e1c5838510051b6e103820b02e1065e0cb849886f3237426842f586fa0de417a46c98f9210243de46bb85560ad43c246af8c061e44444878e8d531aa43ea46038ac2180a041c08300651aa626d87d28d4f02fc12546a583b2134a351c87d0ef11a8601c803709311a7e26881df09ed1a560b686948d3b0a9416b469b86860bd20efc4d103be135a34ac1db030918fe31f82d680331b5c00c468d8dda1a32345c6e30d151a0637586808cfb1bbc33e46798db619e233bc6cf0ced199e37386668c9f1b7c327407d8d9a01f2019c023006500fe011803e8083008c020407d8d9201f2008c01100f9003e007807c801b003403e40198dfa0062346c71300311a2e38480188d031c4400c467d8e2e006233cc703003119de37a80188ccf)) (q (ReplayFast.packedGroup 6 0x186c1ed83df02921ecc3aa809f0d72212406540f982ba18942b387370e1e1ba4143822b01f210e421d83a50d621aac2fd8645103e204c0d282770a6216440ba81f4874b10ec21c8287045621f414483f30822104c13c85d70c021fd4362853081f318942b387370e1e1ba407c818d0d5503e631285670e6e1c3c3748287045621f42c084e108420634328863301f208cc35c809b0eaa055c1d28121024a09e432486d30c86245a1d2c2870456206449d88f70a610636143822b0c8a207c13c853106da04841d2415d8c4a159c39b870f0dd20a1c115818d0c6618f432286b710fa160414484e109b605743e084390df1057620282b50f260adc39b86eb0dd210b421085ed0c52210c1dc83fd080202fc17980db006a09ec0ae81c0831b159c143822b0466026c15587a5056a0632378c3c30ad1189644b87e2862308cc1d48568817723d400280bb06220f0c31285670de20a1c11587178d721c1e1ef87548c4b15a43f1431191ea0a1c1158005062218942c986bf0d7a17ec41c864710fa1604144827704f2138426d80f504560a1c4b488130ace05d439b85ed0c52070420780631275189615a828704561bc4119809b0ace06363c986b90eaa055c369402b8c4a00ac0c646f98822104c38646f38c021ada378c287045618cc31e8645103e1adc2c9858f111221f42c082890ace13e428087dd09b21384374870f0e6e1c3407a89568da7096c45f466584260b5a330c5670ed9184622584471201177e04280890d8211f2298c2b70a06164221bc15704b60b8221ac1170291013e21a80850112013c2404435810a022423f441d887e11ea20dc3df10e102ee18880bb055624c438b8592863f055c12d83df11290c462b387e284230f6c3fc40f98f4a09fc39740bb8ace1e92002c0050c221e0c3bb87230de602ec2e18773055603e421684170c4e1adc41c85e912a6106a07cc5c30ee60aac3bb85930d7a20e420b862681771bcc39186110f061c7c37c86d30eee1d6c002877d017610b421b843509921dd41c68311042217e42ef80f90cc21ac441c8663063e106e3788742863f0f4c18f42118a0608442984311871a10d421b842d0e3e1be436982b5056e1dc42fc893d0e860f4c01d80f90d62198c18e83070ada0ee207cc28901f217b420d84e10afd03e620e828b0b0502ee00287230afa173430886f30f0603e43be85930d861a243bb80bb071a0f1420b846081f318443c187770e461bcc002857d0b9a1df405d82a3056a1dc412e80f90b1e1b0c344876b082e234a07cc6110f060ad43b882b705720a8c3ad87770e461bcc002857d0b9a1df405d838d0e3e1be428085df0cc223b43a183d3007603e438386b081f30a2415b86f90e3e0ae428085f90da60f4c188866301f10c4627c838d00760c7418388370ef103e634380f9070e17b2144c289061b138c2c040bb8eea02ec186859281770a8c15a877104ba02ec2c7830d8d7a20e420b866481771c8436a84f90952124c248819903360c3418880bb006d1dae0d387428e4718443c085510de514c629885908e0f198c383471986320f02379c611125a1dfa308c04b127117ce4a2887c8907120c2ec439f811602b21cec16912850bae2fd823280970bac0258726865f17d431882870456252a0fac7f509f6256a025c2eb045600144b1857d050e012c38e86f7082e21f435886ab0d6a19b42fd8645103e1a24197833704f209dc2c9836d0b2204840fa842d0fea18443b184f901b6258420084030ec20d6421583c501e224d4071432f84560ad4155875d0ebe170c3b5832f085a24f435c8740865f163c44d84f912c21d82025c96305d600141978337050e08ac4b687f3085a10dc21a841710fa1ac435588390c86207c2c8839d00961c644a38722873b00b401786f3048a25ca025c22b0d56191413b81f504f21ac42fd896900d217cc3fa86310c2a012c1cf839d01c605d449f47f38b261af441c896486931fcc43e432f850e08ac15182ab065e1aec20b887d0d6217ec35c8912865f0ad42e18349085a25b420b8723065e1bcc4b9c93d0df51c8e38c893d0e450cbe43e86b10bf61aac32286b30c6e08ac14389690862204c11981a5120605d404e832e92e3027c4b3c87d0dbb1fcc119434992ca1ad434489670d56207c2c7822b050e1ac42fd89690c9a191415b82b9102608cc0d2817512a21b74204834892cf105c4b346dd850e08ac2fd82330142163c11582870bf625a415b82b9013a25c436e88ff120a17524b8c50112df154c3ea496d850e25ae11589650d6217ec35c4965882e21f24a5c813129625924b4c01d003e08da4b3c08100fe11921c5c0810715259613d81750381258e17588eb8aa223aa4b0c4a9109902ee48080bb0495244e489874692bf0aac498c27f0e25244e13181a6921b0ddc1a342eb91c2225c3e68287045624c4175841710fa1aac322881f04f209dc2c8859303ea2432470c567122522b6155827f11c11c1e18e88ad11f91c060a385f30c3518160cd8498863f00ec18e88ad063d02be30280ae806300c401587070e010a16115828491a3127c4264285850a23424aec3510bad256e31581c092b308ac422495784f606e4269491392261fa24aac2890b02073413b46dd85720adc3fa4005800a1b72388c22d0e21254e1558704929b225c3bf490f86aa0e52434c2fb0755) (ReplayFast.packedGroup 6 0x494045860880370a4436586c70036190432188390c6a195435f87fb10ee08c425882d90b2616441b681d506a203ec0f8811b10050dd61ba86ef0dae15842b385510dd50e261ef83ba86eb122436783df089216bc2d085a5041a0e241ec80cd016e0dd423f43d987be1b34012802301a20efc0a783028713083424486cf07120f62294c291055a08a435f86c50bf6190c2f48231047e14160d084b185220b5a246c17910011226003800900161b5c20e86810abe224a1bac37500f9121e148809f082e08cc2fd86b110ed10f606386d9054a1b5a21bc37707810d9e36e8580861b067424c42bb8a0a17e2092c561057609040928592823b0a5418640c78dae0d9c063811d0dde1584470411d800e002400580c70aa21a32063c3670dae031c36a811d07531554375411d8dae0d9c08e86ee83f3107c2bf411d8ac2159a063c6ef056a08b42b086cb0d8e002c004801b000e0a1c20e8681086e031c11986330bf6207c27886450d622034301836d048207e413c895510fa160409285f906a203d42f640c7850e0ad411685610d961b1c1d4887d0bd61ac43558643103e1914120836d04f2022c063811d0c1110de2b08568883b154c37340bb87d602ea1b3c43d06ce001c004800b083a1b5c21b85a2887b107421e86d688270e6c209443d8012001c00585a1086f16dc21b441d8dae002c00480070822107421bc8ab0d01107616285b71175104e04f81a28823148c1ecc52100f90ebe18983ee874b247c33c43a3855a08fa1c4c0250046053c09980ce81b3009401180d901aa04ec05588b086cf117422d82c300f90cbe10b869c860317dc355429d825e0b2a0fac12b02b5072e33883ae83831cc4007800d0d15068e143840f031b08cc41183ac82bb116c0a4c5210b5102be09680c2811f09040fb824280d312c401e8324806701a400280330de2023c3834091801e004401a408f8e6e1ba41e1828705560ae4115845f013e1ae4319863b0c7a191430686b710fa1604207841f08420f6c3d9803b019603240a486170c32183c2eb808f125100ce090802b000a01a42be8091053a171c02782b5054602bc44b879300661d5205dc15701b102be015800500d215f4048829d0b8e013c143822b018a00fc449809f0d721bac31d863d0c1a1adc43e80af080a103c3d987c1079a032c09d841c815f00ac0ae8004812301a40158005031a02bc44980910fad02be15582b505461bc405d409187860a1c15582b505720a8c115845f1126027c35c87a50c7618f42e385e70c1a1adc43e8581080a103c26c87c107b61ecc21f80cb015e024409d83af05c611f417b85390915063609082ab056a0a8c0158005031a225c05dc7a50b8e02ea0c6c069050e0aac15a82a3005608ac00280c51126027c35c86eb0e721e9431d863d007e171c30686b710fa1604202840f09b21f040ae87b3079a032c057813b05c6120423d821d071e0e4429c8445002205a6113848a82cb1424249415d8b8e013c1c984af06521224180853b0a8a13e4110805902aa120423f8405085a227443e4121912e1f5a05dc793086e1d52057c03b0c7618342b480cb01921e4c09d80ab05c60b3c1108184812300ec06580c901f6052404880af0c2d01a615582b50056001447085510f2a1e9c1ee85c104ba128c2bd403382ae096c17281e305420444086848101b20e4c019406784421502015c00100550196491876c80c305840e581c08057248c3304003923e000a010c16302f5000e041831e800323d400280bb000625bc01083dd01f22164143822b00c201a442c80010ca218cc4af802a800321f42108289083e17d431882870b02136c207822b0c8a207c0c682770a6200040e0402b90fa10841448859083e177433f8287081e0184115845f0d7210f4090812504f21924321824100550186032806100ce10e440c40698d621aac2fd8645103e204c0d2827704f214c42c88175024213ec0e0863112a201a2010c3dd000625bc2c682b70ac60a1c115845f10b2254407c80210d621acc35585fb0d32191440f86b91206204c11981a502ea02740ae81650a5a138426d870d08720cba0b2c66d056e0ae41b385f90e1a244433a838907b1057611582870bf608cc04e81a51206103c20f832f120a2502010c2b5054610b443e8405081e008415589068043171423d815102aa154c3c687bb04ba100435380ec80070a1c115896f0042164c35f86bd0bf620e4323896910fa1604144827704f2138426d80f501f217742fa85ed0c2a18c44a8840f02ba070447380630a9e038c001848682bb17ec0ba8169046e0e9c2a74021804225ba015c5530f3e1d3c2e2848c80430adc15c82870456254442c80f900561ac435585fb0c8a193440f8813046606942c7888902ea14043fa862b038209ec079808d0bae23fc2ea84110746008207cc5530e6500ae143858109b6138443e828910b2254415b802b0e1a14042c786bf0d7a17ec323840f065d00ae15b82b5057208ac14280f50c7218cc2f28645103e09ec2c785010a5203e40e086310c5a00ac03440f982ea05940d140bb91ea001405d862501f2104c2b3815d0e6e1c3c3748287045607d41d244138ace057439b870f0dd20a1c115818d0c661c5a0aec287045605740fac6b10bf61c5a0aec2ab05720f0c39b86e9050e08ac22f887d0b020a2427084210bba))) (q (q (ReplayFast.packedGroup 6 0x14c416880ef82a603ba028c55d033602e42a48317123e0ef41e087b707860f7c21681370fa219dc298838105ea1f1424882f7080e0eac335868500a21f9c24d87da8237141c15d40d985360a6402c40c78522036416b8231018e06840c5829302f503ee14886550d621afc25882d90ff621dc0e8811b01f62572327c2c70e5107160e2800e8087075c32740078086001a048c0430121150602185408a63010c298437980860de2007c043001d0036021800c8023010c00846ed80861bb2279c04309e513be02184ee9033010c4364811808620421ccc043073100fe021803e8083010c020430380860c0a02cc04300b112260218488887b010c21e48158aae154c3f44813898e1dfc406c5590fad20160f380269003010c00889488d03010c340845d08b60032340c04308ba116c00786ed0d01089623d847f06be08923f9c1670b7d1a86021824d092a1a8424947ef89b6228c3b5c6970a591d0e1bd873f880620741fe873b820a1b7239cc20b0339104613585c308211cd61bb82f306891cc625584928e5f12b440a472b817e09420bfc17f0db51ca629185a88dbb04b436e461d826e1872311c49b0925187609784008527188c30e42158526085416b428d86320a3205ec0bd00e11c96284849309a614f40ec81c68e4714ec390c36f121d1c7e35e87fc848b0ad411682448e37143c4044717817a03ac04c470787ba0ee2381c19b09251c0609b849309220df433b44c78aaa131a37cc22d0ee11bc61ac83468ddf0c042bf46eb82660b2a373c40307fa041407646e380a610aa36ec09701d91b6602185a50d42168236bc2a50e091b56021800d01211b4e20b840f0f710a7e14f840307fa04141b1842a8d9f02dc1dd46cd858e1b1a365c45b0a3a1682363c51f0b451b062da88db00860f7422483bb0b420ee4350c13306051a7601e81b68d1b082c29c468b81820eea29cc0430a7119fe021845d0dda003c0068019006e00d41284033845e00ca000c19f0001068e1cd81a28057162c015404b845e012a294c5610a5100ce0cf80328003162c00041a38456068a015c22f0055012e2c5804a882708ac209467980fe1c021d1c561074518461e288e4873b144c30841cd839a0e720e3c203124905b60b681c6815f025c05741db80860034008800f03b519de02188468a73003c29c46758c6a22d2330c2b51059159605c82570499010e02187310e6a154c410873888f30a1c1b3432f85020cba1eac2870d710ec6114824286d30f542b542ff89f21ff2044c89f0b21021620b857e80df128c248404f88620ec2021c66107be010c39485650e7e013c2e2872a80db10842c1406b883e0bfc1d54043808619d439c40438aca1cfc15585650e7e1984062806b0ac2010a035c0850cc20fac2b2873f0d82022423c842d0b261af441c80850d82022433083eb08f20da439d806d00d601bc21f8703081e189a33ac8990acb19d433042138426159233ac3df01120214360844908f11986330888c8ce3215406646618e36177e1e7856a8b7f0a042c0436986d216fc39c85af11310d0e1a183fc8ba712843f74369809e174c2ef804f07860da2327c1d105ad18ee207857e8c73059c16c462b882e228a2efc4490bbd18962bf858309c20a2c2f64617841a0b4c03c8524899f06f42674611894e18360c984928c131174300c2c50b49179e29181f18586168a00cc725001e00340088018823716441b6811b03e21fd22f2c04d0d2613922c6c71b001e00440068676847f08a411f4565842a200a003c0070c21024600380908a83001c48d4539800e2402298c007123901ce003807286f3001c1bc4071800e01c201ac007006901d60038074806f001c01b4039800e00e2279c00709e513be00388dc80b3001c02c4489800e201221ec00709dd0d5e1ab834483b7001c35041c783b6071a20ec10705c51046259857a86930d2440943a98a2e168a0fbc4a710a5073e22a83ba80fb11c420040238182094200dc38f0a75002e22485b9114d001e00386e6801302e441940078016002400385530d02006c01183cb079e073a011c07d0016002400385530045046e08c811b0b2501f60fb800b0012001c2a9868100361574377807d04a203042088499076e16a203ec007001600242a9868103ee1574377815d0036066c03e83a588ba03042d48375891e0f020fbc00b0012001c2a98681003607dc2ae86ef058e0b2403e841106230c6422d828d8932091c1e041f78016002400385530ace1a020f7c0b907be210a0e7c3a50d9d059e41c865281b307dc06c415f82ce057c11840d983de0b5a00dc01b0daa1b5c06c855f075104ee207858281b3006c36a8567075103361cd840f0759031e1468231039e0b5a012c4a70925006e00d841d0dd5006e00d86e30dae157c2b240238ad21a0200dc01b0dde112424486cf004610f436b80c70abe1bac2da84110b41008e1ef80250046053c05b80d0818f1b5c11480c70db2001c004800b06ea1a3414884890d9e0f7c06c801b0dde112409d80ab019a09044578641080a18d423d85b506221a0209dc29107be0094011800b0012001c06888430276193c16c840f07b3194c41c88768037031c36c80070012002c1ba868d0522122436783df0dae08a436586c7004a008c2b082ad0036090405580d102760b6432a86510bf6207c119859106da) (ReplayFast.packedGroup 6 0xa5c03648ed8842107c2f640b1816200d2472c287045609da45dc8bb0fd52186430859090030034400450d86821434268433f867e0042371c0570dc50f2e1e383ca91c31e94148877e8d771aec49048df8702149246ec7af079a1d3a45fc22304b20b7245dc793055a1e921e5c3cb0f5922c614888ce8f231e443ae89310f09218e2948862915f1dcc2c148ab85561e6244ec02b0ef907160e28170913309dc08f80e2883b043420e46ed8dda1d9a44ac22d0f25224e3fe878c911b05f40b8488981d601c2436c43f07f9159e00c856690b70a1c13d41c381ce03ac02c81c300e11be611586f890b31f341e4875490ab0ad43ca484985561e7a423c2ab0f4d20de22983b8906704cc36a48238ee6208c43e482d90fa1dfa412c6770931057e03c815e90471bcc13b4773850e0a043b942d38c4e1e7a0afc07b05a5031e0af80c68db71f743f487e30db61dfa3f7c3c107720f9405747c5803219e43f5459f8fd6167c3b64797925e1e0a389c22b04fe09e2165c07b059515a600c8568861b0b4436a83bc820312ac1864095812a04021d2c22b07491c263cf82910ef11bb610b879e8db7136c43c467d8d521f6233cc0190ac21e4a2efc20d040a134a2cfc0010efd040608080ec8b0b08ac42d455f8f461df43e589590ea5157620b87c685671fec2bf84170f39089e1ae822685630d9426842458ac209120e0c05500ae0a820d0c2b105661fd2028c2bd05c90066028855f038215743cb81a108b6117400c4477871a1fba0d0c4770626068223bc3b910421e2c1ed878707be11da25bc3b907760c6405b86d48383157c02885850abe01440e0855d0f2e148c25b40f781ee19e22c2c8210f1513d62c284d2896f11242d441c18aba157c02887970a4607041518209058608143c2859f0eba249c25b84f50aae1e5227ac55f00a207043c882810e26194c41c85bf119e13d225bc563096e124a2cfc0510abe15743cb852304121e342ccc4a10925163606e87088a6311242d044f589ea1e3a0e8c31303a10aee22e82ba838301442af81c10f1911de1eb8744877f1ab41dd41c180a215742af87970a1e23440d0c31f0f0d065e164844f0b51059e0b3893080a301442af81a108b607042ce85990cfe06060cd825103020edc0cb41c18342116c22e81c10b460b1c0ed41c18342116c291859f0cfd06860e081a1077d0706009871903820b1c16482d083831c642d4848f0e5506860d085a902a60b3c12483c083430b1c164859b03820b440ed8075034210d61238498877f16942d082c902a60c0c35683be874b0a1c43c83698de609e2127c40710f506460c8824e834306840084275832a1cba012c50f0049092618b803882a703040a9418180460944395815301df23ec01a4091879e0f2c3a440238592008a028c55d0d5a0da405c80c10eb201440cd85410a721b6c1dc405186d2157405c86ad00a202442b180ef0f6e0c4c39783b9093209d40c0824881df0da42ae80b901dd0da6356855d077a0c4c3db831f879615aa16cc29105b108e612f808301a106063e281808293030415f8250814f0c6405340ef87ae1d62053c2bf057a0c0c0ed4051814e03bc2ae8051017210d2028c55d0bbe1d6412d824d00a2069a077c55d086a02fc1b483a501320054009891f04b60f440418149019e14c407740a78aba029c41087d0814f1574048831f014e02e411c431f863e10d62ef8758874b066c15e872a86d30964419431f817e08e648f825b063e20cc0414149849a02fc33e40a5886a0322028c0510dd902462ae80a501221d6423b855d012205242c680a50eb208e41d2867d06d21caa1d2c0910aba02943ac83a50b1a20b409a855d0122209422380110336208c24a48258aba02440528824905b1574048814904721634052875904a20da60cd800706d120961b4875884730294048858d026e08e433b855d0eb21b6e223836986d21f4211cc55d012216340a48499030304dc1c0820d001a004433e41498b1a06640c0882502920edc3e28498830306642c68563105a060418c83b704a2093409b823883030664442849907021f1416781350daa0bd436d8181096d20b62ae809106262214411c49f0fb51f161c08137041a003a11cc00f040a08e40b84719817e0f02376c1990cf916362ae8091014a1d6423b85658d5a0ee223bc313074b0f5c3db42f58a22144c36a41e58a8614ec0f2808681230bd404843758c3e17c217ac2c901820e94128425588ba03041ba418b8a1e16ec2d3414984aa231a048c18b02920b1c048844903820f04168c3170632003401c41c18332003c29088de8317052416380910316166c2ce871903b5062e0488149058e029416885a1060614840c581c085a3052416380a508b61bb40e0c1c106d216320a4c09104a205240cd82bb88b614e20a4c09104a2066c0a485388537066c2a083c08533189c13c840512290a4e14087050ca620e440d415d836a06cc0f081868123054c048849906320edc32786d4812302fc123819b02ba02420e8c4ad092d029605c80a482a7148429186d4814b054c0528257049a092c0cd8199059200dc33b81a1862a062e37683c082a7095c058824d049602941648677058e054a0adc0d5019e03fc0ad84770b41054e2a0845b0781029612b81a70aca02e40cd81950332014401b80a5123e0264041812f019e)) (q (ReplayFast.packedGroup 6 0x1fa43e682cb0b620b043f187930c5608b43588643093208f60c4823c879f0c64195c45302b60c2c4008809119213e412a83cf103a1cfc05b875506561f743e687e9082e14dc2d887e30c56136c35886b30cda18dc266854d10f6204a1e7c45302b60c2c4008809119213e43ee87cd04aa1fa420b85370b620c4c3f184770f65095618588e880470954011434b80f20c6416583390e7d03a641e87ff069603a4306430b88a6159418c830a878f126c248433f879e0f1c3a6430b8616114c0ad86250b0e145c19f892b0c3b0f2c2b44025831e00922c3c45302b60c2c31288cb0752161c30e4809826604bc19d881c82a7054c12a881d059e1cac124430b88a60c2a312c00d12810a2614488ed0c491e3e46585170592076a306c2b1085509ee071827a8b63143c2dd85a08a6f16a42d2850f0b9d13de0ca859889eb0a943c7434d831e0dfa0adc45302b61ca42918205101222cc2d084f5069a177c26b849d0aee24b41ad84f70776100402986dc89eb056c22980770a461ca4104860d0b4201ec4a2856d0775056e229815b05861ca20adc15b08a613d416388370f4a056c3e687e9082e114c27a86270d561914140820d12f616841518793045a09e406d85370412083403b807b0c1a1bc227ac5a50b5214542e7415b88a6056c16185b082b7114c327815b08a6147c27a88c882b720dc22987d700ee01ec394852311ea08243068599128a1bc42ac827101060eec0ad83ee91eb01dc03d87290a460c4c104881d0c1a251241bc45311ea147c41b88c90a6e168214cc8390c8e0a6229bc34d0a6e177a14cc281053123d6229807b06170c2c2b4483788a625f422983bf0a3e1ca427ac5a1040a13d2185c3c3079620dc1dd830b12890efe03b807b08a61ca429182090c1a25141df460d802a126417986e6895b127434641eb89561832084c2df05ca03640f5810905410dde25688f4869b01dc03d896311950cee19d8402869701e41a086e686770ddc17986f081db015419d807101d904f609e838a86870d341a5846083870d0c1fe8401067a039c27781c2867f23242d082c50b9d064616381908597114c03d831905961c6419f498381d61bc24c0c317128925fe05783c092fb148c4bdc7290b420b0c2e749018cfa20e448087d88eef1ddc3be88810ee922a60a688a892f3064c2cc49458e760d1c37880550db923d60c9849686f716a409786f108060bcc248410180ee16a409786f10806005c179810085971484165433f8dce0cfc1bd88f48c030a444a2445788ae213a22cc5b708b21802463c37d12a6100a306c51b0c191a7e28c869e8d43065413086a1118d14ce34b853290eb21d4007489f913e163a1bec37d070212424bbc20103fe124a4bac203040e124a4b9c3190e0d25a612487069217242c3ed437b86f60ddc44349638d1a19dc1818492806f00dc01c849492bb09ac0c98219035d2506008800f1281256e3bc82290f19255e255819309291a3624a868d0921254e1bd837709210dfe249837f09290dc61b8847e92971704259892888eb17042598475125201024a4c78d055a1e7a0f4c1e9004d251e11486b8928b08a44b34943813e08da401c6e50e161ccc4014941807200d41e0493f8f021e541148781046a1d5a20cc0b904c610640d3493d882e24e236ac0c10da924ee3f78402927324e43cf435d8f1a1d3c1ae8778927321dc3bc492f82e606c21cbc3c507921d221aec229090d0c96193832506ba0e5a378c4030de2100220cc6770499050620c814108c524b6371891c8323097c0c844b584d612d2492c4b3124911d613584750821244635c874e8a87150c1b0c3610a791b1e16186c691ff0e9c11945d18bda174446ac09d04650aa6154871290a3028420c83ac8bdf141c2f7462585121892411c22f1045060616381808753145c47f83a910a2168422e86770932076c10284d70bbe0d6c39a415b812a056a418c561106111d62e38474904708ac41140338b1600ca0c0c523030119fe22d867e800308bc00042398472034a39fc4530e7d11e6115847890b7113c48847118456216a127c39b049d16d62b087108a83066c2a04357887e16d2178c2f106ad0c061158417060221f234ec2690d3922ae09f8462908b22ac3d687990eea25643a4455f8556157a3e8c54511aa0e523d4c7710f1621143a247838f521e0c3f687d112461d62494c3eb124b09bc2bd46d985562492165c2cb0b51042e08581388b6b0f741dd87070b6a1b62493c5c507d609b42bd4925850208ac4924475844606d40db816b100a009c17381e908e9249604f82eb85d603ea491c22b090d0d961b2892508550d961b28922924b044408582e692470d7c2a249218f3e1de43ed87c70e9e0aac4ac463f8c7e08fa423c7ed0f9e1d5c3d38781108e256248ec36509ed1dae3b5857e8ccf003433343d584560f5248dc015018521b60f081e705c51d0e43687430e770ff439d84028b6316c42d24917854a25622dfc2c3058a20021b4c22d050216fc1528368922b0dec1a342cb80f20b2a489c78b0ee221ec3a249118b7a18023a1c471108519661bf8742812f025c32c840306b2100234fc3410d3d0ac619e82b0921f0d941fe450d89de1432333c00f0022199a480c5bf0f3d0b4e2ae82d291ff114c2d048f7816600d2040c27f05ad01fe040807f08d123d603a834680db) (ReplayFast.packedGroup 6 0x9c02980a90e2e258c0ac82dc82bf09ac25585c506d2010414c815f036d098606184ab08a20c6438c82008433086406184ab05320052100c07d0aa21f6c3c685610fb219f418c895309221fbc27c83ff080a12d200ac013002a003c168837d0401005622a80148403254c49d4015802a01e44c1415f900a057a061c07d0186005c25582490b4e255c24a81950a3d030e255807d00e20d340c7880f09261494100807701860c4c03e84ab069a063c24985250402155402081b504d62482061c071031e12ac1ee872f1086010406182610369157e3d1855f0fcd169e18b84908b4b15843c6459b8ac200aa08bc2290ac2045a2c9c6d30ce221da19bc2b5066d161e43d874e8aef01e40a8844b044915c63df87b10ea61df41e68412825304a411245658ca6257a2a6c40f0691109e213813a8a731e7443d874686971f943d387570f9e0d2c3da45378f4e1d5c3ca8781122e1f3a28fc51f0a4a01e4437451f8576237a04cc09900e1082e37c87a90f0907fe10581ff0a7914761f084a9062613241c0c38109d50fee10b85270eed014610e805085eb0bd4248427d84fa135c1fd413d88c604f423045138d961b3445e800e8a1b078404342278642089a226c44d089e003a26bc5ff0c950d6e20787ba868b134c26b835b068914161cd87ba88bb1174007434b871a0d2a11ac229046905f6338863a802305f4008888c89f70c5c276c3b9088e13ae1de8135077113363ac84fb0ea112d615a8860867f0cfc42c44ad8ace1f5a253c37d0d1902460488755079a1eca23bc7db08b31f1c21887ba85cf146428d800e82bf0b9c0af82df043206a422bc49306fe14920afc12902be258a173c2e705c206a430b8492875f0f041d783ba88a704dc45c407589f61f8a039c4a7044606ba038c07100ea01cc00744438a12015c275853f06aa13540e38164887b09b449b43e7881e1f021a0c5130a22003a003c0070781077e41e834108a20ff408285190d1e077c286843d12390dde2de85e684af116c22e831306ee003a0d3c257034d0f66287892a876316e422485a6805f0e6c377402d805a00bc1d886fa83f7163c0fd8592879f128c255802a877f0e34204876a86e70b24007432586e60c92006c5b70d8e1b2c304800c869705141e98468868710c4448430d86860eaa008c1d90361003e0068801002215a2006c00f0ae2003214ec4b3104d00e61568229053900461e1800f801e0c32006c00f0022003401c853909290cee3e782cb067507961ed883e8167150c1a581e4806b02dc059887500690d8619789770a260d8209ac3b7026a1a321d1c3e1062612a41dc837d0d1a04d41de43998f6e117c422437b8fe61b7a17ac739092905fe420892b016e0bd201bc5d3062e0654250837f09ee1cac01b82cf02fe1b521b4c5c507ce12d21abc72d00fa1cf21a5c39500ae021a1a3c1bd04ed013e40f804e86771d5c3d387950fda1f0c0a283c90862212c0274339819a1f62197c97710d50cae22583dd07750c2e3c584310f110c0e143823285d71d14456878485971b4c3e184070f9d0b061cb87ad079a1d32126c871049a092c22584470ced0a7614882ea853312ac350425585e609064a98346847b214c2e982bf060507e6369858281df02cc0774153877602dc31241198522085c1ec82d6822f0a44156887701f61adc2fd86430bd208c428283a28203190c07d40ed90f21dc2075c4790efd03a608c8117048101f6074835701d2110c075807d0a3a0d0408085a080fb03ac0748443114e03a4075844301da054c07485bd01d6110c465829d0dd601f442141538ace1e4c2b380e90b5e16f43d287e90b721f8c075822d054a147c0fc8653065e1db422185a900ee19dc2cc87d6825b13b4352853c820303a4221874281db232c163878e81d703ac22b80eb01d216f41a540eb81da054c0748443100203ac40488da81d7054c07688010fba03a422185b90b7a16bc3f187a50fd2136c080880901b604b4075881d04920da4167879281db03a422180ed047a19642d0423d81da054c074844311b6202431241f981d2110c14c40ed82a6040407485bd08860d2c312812d01d9076e27081f882b709fc48185d082a703a422181530a4616820a9c0e9088616e42de85af077e1f743f487e30f4a136c08080db06d2193c3c9410181d2110c200833b08e20ee2076c6ad108503a6074855301d2114c07685170b4216dc465871b04aa056c080829d0dd610041dd81530aee124a0a9c6e3125a071c26941018f1e0d04347890f0d3d03b6074855301d2114c07688090202054c074845301da040428782550f1a20242d284590f3e076c152822d01b60cec40e83b9015615dc48084950c8208f20edc79f0cfa1e341b487d8820316a4164807902020dea076c0e902b60b0407685b70b360d2c0ed40ed82b6114c4278011001e003437886e7001a03b41a342c182b6114c2d485210ccd095607484530b5622cc2d285171012095407484530b56213c0ad84ad0ccd095607484531166145c2d585a510120e62074c45304aa0b040ad830b01d22004165881d0266232a074c51d01d10b2e160830b0f9a09543f4841702b6114c465851707520c6415185bf0f1e1e942e787930c4e0a0411686ab0c8a09dc0dc84d309d21f5a160c32b079e1cfc19c881d0156114c32c88c9054601e418587dd04aa)))) (q (q (q (ReplayFast.packedGroup 6 0x68a15dc3b906e20892094c0790251097e106883282cf059c45842478a42003a11dc75b0ec6104c3a0421b8f561dd4209874883531ef43a884130ef5068e263894c82b3091c43e41218d621afc40585ee822f112c34540c38c72160a037c45b08b9013e03785670fae013c08b879e809f05642b387d70242004c3b386a9009e143c3ed806f0f1a030c294877882b301bc3c686a9009e143c17f87da82431eec090879f0ace1f5c0378116824301bc3c686a9009e143c3ed856109f20ab42c886bd1072030c16987788187159c16e404f8ace1f5c35480c30b821f1c2e1879f00de1e3409087db0ac215540d1893d0f76013c35540c38d52159c3eb84a309b214f4107853b00de1e3409087db0ac20ad418f87c70aaa0e4c3bc87af050e030c3a789270f3e124c0c4863e8187159c3eb86a90aaa1de425183cd08260f7406187ba8243159c3eb812102b21f1a090c5670d821f5a059c44d0b41029e22782c480df0c0c053806f0fb616a411d81810cfd01be053806f0d5202cc2a082510352097a059c0c105d60482053c06f06320d9400782c90fb60aec03780a70afa0c641b2800f059204dc181821b06361aa41b48195069a1f1c05981590b950d36060834c86d30c0c24943658606066c16387db09260aee35481a9912e128c3eb406f8d520c0c03784350782114c0d484990c0a128c15d87d7112e1f6a1a3c4470896003a037c6a906060c7c3e383b10fb601bc0904007910e169c05f8006863f159c3eb81598aaa05643bc43038d52143c3ed81210d520d0406082eb8aaa1de419581590f8d001e24b819b000d086e3d786a9094a0c4c442821b01820d1a10dc313077a0f6c1f087c710421f5a087c10f0855056e22a8451001d056635484a302b21e7c0ad896d0e9d056e35485c3087905660ac8767050e08ac22f86a904361eec204881b036a1ac4355801f03aa05d42fd864d0fa61c2c39984dd05d6056c19a83f7085a1c6c23b421b82b208ac117845f00fa1f6c00285610f1a121c04b874e82b3056400987ba82b305643d7821b0e9e0f4c209421b8d520f9404b89250f1a16cc10d87da82b31aa42598014822f05643a7826d022d05660ac87c70aaa256c175855d0ef2027c43d86730c7a0c0a175c549034614120acc6a90946056208bc3e50d5215543bc878d09461ccc372870b0af616cc2e085c30fb615743cf87090ac2045c17589490ece062404484f90e610bae3cf878d0e661b9438589490201068e03e85550026001200dc5c70682006c17541598d52171c26c8337063e0c6418b831305d60d3405b83b50e9e0d943eb85550af61de446e8159013e068c3dd43658d5213642e3831f06320bac19b83130f5e0d3405b83d70e9d0d361dd832b078615a43eb42c5858a062a18fc4d90d520cdc38387d704220c7c3d743478682169c05f43378b8e111c22582eb8682003c10e853c84bf0c5c18c80c110ea02fa004c25f00110b7e1de83b9016e129a01ac317063200d215ec2bd057e003a16ec5550fad071e2e380d905c20b7c0aa822100b104b62848165025a071a169c29102750abe426831307021fe214dc09f0b2509860b58184849b155445742498a060abc2c841cf8942073a123c6f311c9068611685d90baa17f40d0834682b708ac0ad40398ac200e210fc5610bc5086e2b08336828301f437f40e587920502038c0e500e102fe05f80708147028c0384219880e22aa0e8c7490e9a0744471420b87361e6a100c697110107a6441888b0f31077e10b837a83a31d34218874a839f08f401b41c981720932080c101047d06d642b823082bf057c44e409784c60f9443887f1036a1a9c04b41b587ca1fc418c8871026e10620d4c96306fe0df40d441ad814e0afc24a84a70353091c14d415f8faa00642a987e2812f09241db82ce812b04dc4b140538aa605c400981df03d6003a013c1e9004e015c3e8401382be004c0c98730802712ac009826f00a606a4007809510ca025a04ac4ab04de0fac494844112a6231c1fe873b012a11cc06941a982e2004a0afc01302be0d040b8c3e5016e073a0afc053002609bc255809707d6030e21f84fb108625cc4a2409780fa15442e6893680a7004c255807d0aa20f9437f84c708220a6433e87d90f1a014c21683b9077608044c040538ac21abc2f086bc802b147442640138aa2004c00a839d0532088c2e1826b082212ac1ee83e110ca0d94020800f0a860a7422a848f0fde100200ac0130186005426481d108aa0d0200ac5550532004c25580970436005404b804100a606b4009821b043e07240618170812f010406185550532004c25581b50362025c00b834d10ea11540acc575128a0eea04bc02703d2015c0ac83dd087e210c04b896882b301f435d86f90aa21e0c42382d30fa2082c41c85791061030e2aa8299002612ac0c781930029014e2aa8299002612ac10d80530366063c00ac07d002a219412484eb07ba2482029c01300fa155414c86bb095615440d4873109f214d42bd84c707ba1e0c42382d30d561adc3e3881f0bd20bac2b085908027004c061855500a60f7421f8843012f25cc04b40538aa219f403e855f0f06211c1d182d30d661a643e38399071a14b43cb84cd12462422009c0c300261554255807d04d608640af826100a606dc4ae8041001e1154264405384d6004c2aa84ab100a) (ReplayFast.packedGroup 6 0x47c43c82870b060d4432387a5055623940ea80f9003e161407a85f50d2207040b0870f026607cc08c87c4826706bc08f814f00ee23041668133050e18d4115823301360f7c0f282388383075426184e4823f03dc00080330fc61c3c08f81e3003e06bc07c864710720a1c43c858303aa0d440e081cd11ca05843eb85e5098607cc3e2849b035a0a0a0f9c1e3003e20e443c82870b060d440ea80f90bda08ac0f7c8e70cb9073608f803301ee0ad43c9825b056a24620e0c635050905ee4b287cc823f047c019c63510720a1c2c18033050a04ee00c822b01f2078c00f8839050e160c43c83510042197431a88fe8067078c41c887903aa0a1c2c183510032007c00080f90c6a08ac11982850bca0e9c019413581ee126c3eb411f81ee18d4143822b01c71ae43aa409384b204d2031c01d083e0e9c0e085f080c3033c06983e9010500ce41c887901ee191c115865d0066130c472400190720a1c07b81af0b06101446780f90c8e18d4115813b01c61ba43f587c112ca0a243e68629000219e421f81ef08021d5406d80611285000641c80f901ee038c37481af0a4e0a24314860f00da1fac09d82870b0621e43238635045600040498237074e0274031865d039a09e2071c13b023d024e00f883910f20a1c2c18351023a233c07c8647045617742fa80210c2a1884318865d02f6018404980e2823f078c00f801910720a1c46780f90c8e18d411582890c1e18a403080630465038e0b0889880c720e403682870b0621e4323822b074e027432e80e3023e018a0f1c2870ce9073615b82b9039a09ea031c8e50b0a018c0e641af8ace06ba030c287045609e438881f300c1077e2de851701650706241865c835f20e4143858300fa03dc1f341a98e1e1ba43fb40b38166168a053c0a7003502ce16180b282bf142c26941418ace1f02010c1d506ea008207bc15f01ee05020d1c37d0129018e03180e281ef20e407b89650e4d03de07b815f0c6a154c143822b045e06a425184ab0d721d3c0f781a28353154c143822b124e244207bc0f7120d057e4a7813b850e20e409d40f782be149c41c88770c8e0aac2c280f50ff60d44115895501f218d440b85f50d22139425c80f682bf20e443b86470556161407a87fb06a22394115895501f218d41438233003a02342fa85ed0c4218c430788b502c205ec43b80f5055608bc0cf815f116224c4030865100c6140c40f80e307e60c1207cc83910fa06a407c8736835318d4143822b11fe06a41158287081e18d446a80190456197441c887900ba016c0228647035e184c31680e3039a1c420d7c019045619740238635050e187c01088b4835320e4207835710f200642b1805d00b601143238635050e08ac019823311ca161404e83a701c6197430a862f0399068647b884283370e14217846083270f8c24f82ae82cf229424541458866086209ac195035d046605c82510336003c1ef811682230a1c4b340ed816e0caa05dc92704da055c17282e10382078c02c8111021a120405d83230105030e2b082ad1162217c2c8407f87da0aba01fc5a30e021682018c0c3007e01fc13683a30aa609ac132896f06360bfc16087bb0aa21f6411d821b035213fc27e80310e9d030e2a9836480ff01fc01f855309f20c6c3ed85b70af612441d98810807f154c18d87db007e01fc06184c70aa213e4248831912c2124c03e86c101c201bc09a8193010603b40fa80d681db0b2c33e80ec81c3124418c83bb0b5204cc4b140c389f201fc248831b076615b42d087da807f154c2aa83090d82154403e82cb018613e433e803f01c21de4076c0ed022b1f1c282858681db19ac33686850d6215fc1a540e184ae132201fc0c30aa20c2403e86c10cfa04644b7807f007e1f1c18f831307c20c9426440c38aa20c6c37f84f912c209bc08c896f00fa1b0406187a70f3a1d7c26d85530401030e2b188f10d8209bc04b811912de136c061878b03be1d92061c11912de136c360807d04ce09bc27c8961012e13f43b980ed028a1b4438e86f70ec61d843ae875b08120e344588823074a030c1bd86b30d56132c0df811501c20374109864503420be41a9414589b6085c0b382d70cae0fea076c2a50eba03b41818786823325bc18d87e10f4201f43608145012e09bc13387690ef615443ef86c909ea04620a2c96f06361f843608555028a15443ef41458ea21f2403e86c90ef61e8443b86b50d6e1a242f484f90522051416c82db054614ac2d4842d08c90c6e2c583098aa6242a174c09b08f103de2a9804e80ff154424e807f00fa242a03fc49d0fa612743ec849d09561d9c24e84a90f5e0d341b486c1093a19f4254807f12de13f427f87c70f760b541c684090e16021435886b5078a19b4344846108d20ce421980f680ff12743ea84fd09fe1eec24e807f0d820f4c3e3407f8d821274018c7c700760e3420488a30d621ad43318689063a23f401888d300fe0ba418d830886d31274485434d893a0d341b2c6c112150d3624e87d3093a19f425584a90faa1f1c18fc767040308043ec84090f7508063cf82170fb21ebc10088a2863710cc32f4303871a14ca17fc07d0fb50bae143894685bb21f426341c38d6219b428283ac82b712ac0f5850910ca056c0e1800e85a7154c2ae41f581aa041c0fa42c9898e159c3bf42c58dda14ba0d1c78d0b36)) (q (ReplayFast.packedGroup 6 0x1ac401685c5002216942a984c70e9e027c00686c10dfe04ac23c802b09b21c94027402d801a1b0426386b100da195432485530dca1bfc3cf88770ff6107c02784b9109208ac4af895502010046263809f0aa6097416e835b01ee11e430584d9009e032434780ab057a092a006c553012e00b402d8127001a0e8c2aa804f0e4e0e5c04b807d129e15f40188011077e086a02dc133005a1c9c2aa855306ba1e7a016c02d095201fa016c4c70aa600b404b807d129e1c9c1f2805b024e1ca44b7842d050e04c43d7402d812e01f4393841707460f9402d807b00ee148c1618209040a258c09388fb068a25bc255849d006200b434b849d009e0482099c0970222025c011c023026616a2011c5210a46008c0074133851a046a098c417084e226a04bc1310aaa025c2a482990009025e393813102661ac433684c70aa6105c04b85868267259426341318aa61c9c37f8133129e10c409883a3082e04d409d86ab103e180c3c6413b8b86128c2bf802d09b2001c28481650a7607fc390819d02de135209ac5550dfe10c42d2813b0b1e07ec09a87d5082e160c2bf81d70a02076c3c687791016235c40141358dfe10c420b81350d6904ee20b86c3026b1a243ea889b0f5d04ce2aa80130dfe169400241318e4e1bfc20b824d0d761adc41c85e90f1a1e7c11686d70e9e0f94418412b8b4a0f3a093c5b309460122090c1e911061d8207fc0d101fe026207cc56101f1047e287862282370b1c1b94119815616d208ac86506821c0c0074111830201ba03ac03100ea1f72087c0b903221a02085c4df09ba0172083c09500b9009e01381a88203009c2f240fb804e1bf2010c021004e048207cc021004e040207ac0270042123201cc021004e00e2072c021004e23ca071c021004e1b62070c021004e1632069c027004203ea066c021004e046a065c02700421c3205ec021071502de01085da815f00842ea40a98042009c3fa4095804e00842fc404d804e013202fc0270bad017601385ec80a7008401381ba805b013c2bf402192a2159c3874013800e004a00ac5a30b42177c03740118ae21f92003c01104d6154402e82990aaa131c2a986ff03d612ac2b18007124e0f9416f8053062e0c64165800f016e05341dd80d701a610b404a801500420a1c47840218fb2169444f401589f2124c0c781ab014622a424481dd0541001e255801500220a642aa85510aa6017437f81eb0082017c18b8319001e001c0108455005a02a405784f90926063c44484030802026419e810e815f158c47884c70aa603dc35e8892815301742a98555002212ac00a8041000e017c18c81eb001e1bfc14c802108aa1544263822b062e09ac05780bd0802063c2028731036613e40b985a501960a1c05485eb0e89032e42a893f106a1642054c87d050e1ac42fd8942805b0544016400788ea001a010c02102a2112c016c3dd0b8a0892010c551098e154c0cf856312de032c28182cb058202a433486730cd613c431e868503a2027c22c878d0ac208a44a382350042217401681d301ca04f2065c551098e154c0548669103e11642d2858e81530b2c08a405f895600542a8805d0532155426386ff03d6203c47c84950922062427c8519001e13ac1ee805f12de08ac06582870151032e16580cd019602ac35886ab078219b440f842d0ffa163c2a48912819b0b2c06586b10d6a190c34482450e8a1e1c3c5830b11a5032e11581f90153215410f879480bf20ac22a80af105202f2008c55100ba0a642aa84c70aa61bfc0f584ab00be23e42488519001e005427583dd07ca03340088455053e1a6a02fc05f03d612ac18b8319002a003c02080a90022112c1ee832b017a049c0c782250ade0572008c29900ba15442aa84ab002a010426385530dfe07ac06680cb045614dc3b9818f00220b4c0da8187125d033616082cb067624e435a81c30d12027c0e840cb817a222411585370ee60264169809b12cd02a60f5800f0532154402e84ab0a1205940c780bd065602a422a815b11120b34158810b085502a62a880bd0656142400a8555098e0b2c19d80cb077615b4054807106f213bc39140a98a86083c04c80a900aa041c1ca81390a760a8c26c82b30d621adc33685e90962082c29c40cb898e04c404c809b00c708ac088405f80ba07ac255826f00c6124c0c7805f0b4e0b441f28171016e0eec098812b0132035c05181ab06f2110c39a405f80be0b42031c5090a32003c02fc55107ca02dc2bd832b0b9901760f584ab0a2e01bc1d4856d01c1016e03784b68043009c3dc839b0f96158437087cf059603344b3817d0cd219cc14b84e10bee18f401082348093143c01f4047813e0f34065404590da0612013c05f00ba016c0248045008e009c401403389d20daa013c5670aa61cda003c26b0b86088c259829d0aaa06dc0b58026800318d448180f7035e001c3f58019006618d4143822b0466078c3b78175034a1c5400f800101f220e443c858306a2179404e8062806706bc07b80070fd6067c09d863510720a1c1428582800f00cc41c80f7023e21e4143858306a2078c0ea801f000203e4323822b0e1e1e9415588e50b0a058407a85f50bda1a440e081ef01ee20e40bd80e301ee00043f181af06821f1409a80070a82124a071c0f7050e18d411580e3107203dc0bd80790002078c41c80f7035e) (ReplayFast.packedGroup 6 0x34409404b824e069c0a7401782ba061c1ac82408027005c40c818102290036093800d082e23c2006c087001a126c03e400d801a004c0d0811100fa162c0258087026a01d42a4854700ca2174293811502fe03040c083bb0782056c1f1830707a2032409082ab04fe0634050809d00a6013443b81b502b21ad400f84c505f60bb2029c4dd11e1004e0888087001a162c025813500ea049c2188053002619ec32d866d0d0a093c3088143018501d626f881480a7049c218800d00961524088808710ba014c24d849f01de01d406483c511361a1c34286830cda196c40f885107ee165419980ca80a7217408881270862014c090858b001a012c09a88f1035a067c141817f0103104c061400d801a01f60cf88f080a709fc0294021832a115a006c0870b16003401881a1022200841518037056a03da039c22300fa01ca018c4a1026a05bc0ca803102290086043839d094223c44328021001e03dc0b781950063030441d4021824e105c111808709b2156435184a110ba2194007808109f212ec010853f11a2169c249854f072a063c1cd835f030a00c40c34081850e0222006c0870ab21a8c250885d024203b404081f701ee124c0c4800d102902061078121010e1564351858b09f206ac09a81410b221b142f480808357048409382ab02eb256400480c281db136404381a101da13e409080870ab21a8c09388f1082e121c43b80c30d56207c004817481db12842c5853d0aae03b20d4c5590d45069e1e281a583260322026c04d0d26139a0d0c0870ab208ac351417f824e053c1e2817f019100c60c08031001d050e48f80c8827f050c09f810680a708ac15580530d7a0d0c2ca8549097e12f413b84d707ed014e11586470cb609dc3898053037e0e84070411b82361484188419f8222136c077403f893600fa0cec5b90a1e14c20c8c3f1085101b61fe806c830f10040364185911201b2073c0e700d9060622a806c82fb1114036417b887e01b209bc42500d904a6211806c806311440364017802e0c5c17a401d803a00c203dc07b06c1004e1cd801281eb04dc094401f803e03d20bac13b118505c62b0866082df128411e416b85de089a0b2c34103ed057e1ff806c82bb100c0364007800e22520adc007075d009e00380268123001c048414f800e0cfa075c00701d5053600385be8283001c45d413d800e238209dc0070cf104d600387c48267001c36d4131800e20b2096c0070b3d04ae00385c8824f001c3e64121800e1e92088c0070fb9043e003827081f3001c13940f7800e1e4a077c0070fc503b600385ca81af001c2ad40d1800e173a064c0070f65031e00383ee8187001c3aa4087800e1f5a03ec1b104d2010201ec00700160b542e5803c80d3001c406403d800e1f5c00ac033093604b2005c007095a002c034850b09d213440648015007a187200ac50b010e16a415184e9002a16b4055807d000e0cfc06140878a16035c0644069800e142c2748069015600543d280070b5a1fa43aa807d00da0cfc14d881280d3142c27484d10192031c01ec4af00fa02ac1f1803d06aa0dbc39a82f100d2122c2ac8694807b0f8c29f81fd03b2021c01e832706520c3c17840c7800e1f343d983c5000e142c27480c900fa031c00a85ad0fd21bd406880d780de080c31140d1800e142c2d480ab100e1fa43d282810f2608b415185830d56191413b81b90fae0326274815e818f001c285807d0f661f3405c85130b5a1fa437a80c70b52046c3eb84e9086e1342063c0070a2616b43f480ab0f4a1ba4216806f0b3a043c0f681a70eda1dfc4708583111e00043588143027e1a142fd838708c20e0c04a81a500b9030e0368569000e1f343d2875505261fa205fc07d00d9008e08880228177000432040b789a21c8429f40b3852a03ea055c5bb0b6201bc28a81f0812f14f4235853e811f0a4407c8229018d02362de837710b6091c059407f816e186a036c94f0281016e24280ae809f142429f4007800e23aa018c3f907ee023419a833101e900b61ed8313094a221427d80bf077900ae114808e80270cc420683f68023094c1c8838f057a071a006c2ad01f1001e2aa800d002203b400985c10746001c04183eb098e128c432834109da003c2498035065e07fc1dd846d09b20ba40684013800e003400883eb098e154c36086ff12de004c076807f001e00ac136857309f625d4143806d0062016c43981a1068900ae006801101da01fc00780130746001c1f584c70d8215f4016802b0372080c103804f01de210c4a786bb081e0562027c00d002203b403f800f0056080c00386950afa0e8c0168553038a1dcc027805a80ff111c4b9406d89b2013c26987670f3e1e3427c856110c500ae26382870afa00341d18011000e00b44b78553006200ac26c84d3009d00ae00686c10dfe15f41d184c70022001c009802d0b021adc2f486bb005615843c8405b801a1b042a9800712de1bfc18d82c4806313e428d804f058900b604183eb0b8a055c2bb82bb01ae111c1db802d04be2092016c5c507d602ea009c011001a0fac13181c8800f0044006894b12de154c26386c10dfe001c14c84ab06361f4c3c6892701861e7a008c4c70aa60e8c0088013129e1d3c46e809f02fa001c0274011898e154c3a780110bf60f52008c5530ece1d3c1d187af0076237400686c10dfe))) (q (q (ReplayFast.packedGroup 6 0x126c0028033002204dc279806911e20004320885d002a00f4061847108de038c2a28221024100460028033003a24cc01880c302fa23c435180010c820a1c115885d010e126c04f80e30466048431985c70022004c0a8864508fa03dc4628391056a036c065825502bd00f608b8089023203da019c341003a23c435180010c8224cc0438033003603da019c05d02e100c6043849b002a001200ec01d000900561ef80148027126c432817b00a6006c15e801302a2030416780a0803b021c24d856900ce0f0c048801589da00d404440118b8e0052002c0050a92152c00c813511e21a8c4998127002210242188031024204f443b8967036a1aac32683f901e600f40d58111003a0192018c0050032049c4998011086204d4043801b02261a8c478854b0a920b540188065012a05fc47884090d46217409880010692104c2f986b10d0a05e407d866d00e900460028135010e006c0608019024e24cc35188f10a9615240c083c107760c4c1e180c90022048420b81ab10ee0194358801f0cda01aa008c135003603040c083c106260eec1e880c6800b013c09389330d4621744788417000a048443b86b10d6e17ec2f4808f00b203da002c04f126600144788127082e021c0198011010a1ac432182230d4623c4043849b01d60d2404f817301861a740498056809f021c03685688067088c24d850909d2013c039803309160c8443f40738936142427480b680af01cc03c80f6807f015c01f403d80ae00f2057c057021102b602b812a8153015c06840a780ae0a82047c2ad011d02860c28138812b0a5c21080a112cd02260bd83ba810f015c06b4079831205c2033c17b0421014e2e3822304b20594026c151057e0b92024c0670ad1009e203819b00a609fc115839b10ba01e40c6804d013a02f40728027009219bc196808680a7051402986450d05021e17e8352805702bc015407d886603a4231402b8c0e02a4056802a80f30284147818c806700cc1ce816c80eb1054186406d829e064c1e5405d8312188a02cc6a31266049c15581750009015e2ab80558ace021a010c4a109ee00dc106802080a7037c154404d854e1992024c13f08d2119c205805f086602a2017c40f005d0116000871e807f23bc3518287017e04cc40d81df024d00a61ef834702a5005e2918978801b128418c82de800f01f400888e9010e00fc024849b0ab21a8c0f0805709b20034003804502e623bc014804d00ea005c2a6806c802f126c4778121002e025a026c4d9001a001c00888e9010e126c01f8045078e048400b88ee809313640068007002223a4043849b007e011409088ef0092005e287893309f2126c40982ab00021af42ca842d005a030420d83c100ce030c2478317082609440978016809307dc311855904c101161a081f70e06003c1c7850d0a7d00fe0438007003623a404384d911de00442ac813d0d46126c24580070242003401f8197078e24cc0b5853f041e0aac000865305ad00fe26c88e9010e126c2458079116e156435188ef000e00a40088121001a13e428789330556000435e8595085a00b420d8067010201b2014c00d0052112c003801b010d00a60438557000e006c00380c10226003426c8011005201a447784050242044442e803f01e2052c082810b02720a8c08d89330502189c06680890d661aac2a3854b0c6e207c322859504f20124029403f893600a403488ef080a06441b1848b102605cc1a440298036030408b83c108e211bc1ed849b062e151401481e10915006e24d81148023013400685c7000e136402a801b0b1223bc01f847d08f600441c8838f07861a8c15e82e305c2088410e825b00b2003c06180c10826039c09c403f89b200340438151007d006e02a804d001a171c00384d9010e017424d801b057a054445f82e104a6054424d85c7005a030440c82cf005201142454069825204dc02c405580aa0034043804d000e1364016805d057a00dc24d88190052122c08a855903ce09840a44055800e013400685c709b2021c02a802d022a0afc0a880c1006e11f441782cf10320e44022816880bb00341c785c709b2144429d80558936021a026c0870936003426c8336807f126c00d4007801a136401f807d010e013408888e911de137426f800701ee21744998135056a015420780690d7e017414587fd0c060db4085850708760252033c3c30d9e024202ac00d01ee24cc09a88e911de021c03e803f000e136406c817b0b8e01540ae8187025204dc02c807504420f041dc886707be11bc48d891500cd01560bd85c701ee029c02a8155026e11ec03683df00ea25fa053c2b5014d03660bd82b511de036408180a7814e06a206cc17b056a23bc0ae81870252036403a86a300021904065c8a10781029e06d86dd0b0a0eec32483df0bf60bac061407585e62432034c39b120a153c24284c30982038413e405d8c921afc02e403f80fa01a435180f702420a9400688e9010e23bc000865300ea16e4287803e80eb23bc09080f710ba24cc09a80d30bf6023a02ec27904ee037c06e84bf037a01742cb805388720252026c49b014d01261fa84ce803f049c1e28121027a21dc0c681b50d62028404e866d10d2007a006c00d126602fc0d08087024e13642ac88f11026012c0cf84090736126c02485bb024204f443b81b50d6205cc3368166801b) (ReplayFast.packedGroup 5 0x217447882d5024e021c204800b033e08ac46686b10d6a19b42fd868900960e6c43d80c3034a102449a839b10f602541c6889b00d600342348433016608c2005c56711e20014005854b0d4602542a480030a2e021c05f8127081203bc42e82d5007e0004143834900c61ac4342896b013a19b400688d101910036204838d078a226c0358469075610cc07d814705f605dc03f400b800602fc2b3839b0a2e021c47881270812001407786a310ba00fc1158001050e0c041a480630d621904342896b02c6027433688d10046032407b83c5033601f41d582fb0055000e2b3800b001a04d404380030186073c032854b08be001407786a310ba23c416a80010c16025404f806301d6103c20f84e300ce017c06480910c3200ec0528046801b00142b380ef0d46021c0058135039e049c4788001050e1a1420b896b00c6030c04d825b0172247c0648083071a0f1446c80ce801700142b3812d0ace021c351893311e2073c07b804511e213e42cc8189017605c2003c3df001a00a2001c1cf000500160028011003202fc1ec8057010e001428783c7093600d400384490711001e0438011000a143c1e3849b006a00641ec80c90b4e2194005800711e2152c2a482c9017e049c2048013024204f443b8367036a1ac404d81730cda0f141d5806b05ee007c245806509e600941ce809900e2003a009c86507b216ec0094011800a005405f83d900ae03140438005023e062400a88f1002204f4090800b000e0444164822b10ba02fc3fd83670d62190c01180f7047e090c091808b073e00bc482805b0c0d0056002819d009d004e03d814d00de062a008c0ab000b021c00280110a92152c00c813511e21a8c499801b0182004c090813d002a00f420789710185005624d885d11e2149c04480150786030c00082ab013e194c04a84790396001c1a7804309720402009c0050022021c09a802d0032004c00e805680630204351401d80a6171c0ab825b00a2007415f80b5009a0b840308221021a029a00ec49b0682003c24983c7071e066418a853b016213cc05180608023021c0028011006200cc01e844b04220072019c087093621941a0800f00361a3443a88d1073a25dc041810f0066007616480910ad60072019c49b0b4e0f7c01a80d50776028c27980968063021c0088005006600c401e804900af030c04888f108261a8a024c005010e00cc018844b009100f603b849b10ca00a2019c5c7093621941a0800f00361a344b1887511a2169c249832f043a0e740ff8391010613cc057841d01f20f7c01a80fe806305442e3839308960f6c23f401d91e2030c04884128023007449986a3010e)) (q (ReplayFast.packedGroup 3 0x194c10a893100ca005c20786010692056404f81610186001c2b386a311e200043428653001224cc05f800501de000c09080a90752049c0cf804b004d002e2b38009004624ca004c58b000a159c077800302421a8c42e88f1001204ec07b8141045200e406985fb0c86023c32986511072207c3fd8877023a09241b6812509c203f408340098ace021c0048065000a159c077800302421a8c47880010ac9002600280030b1602b42b381210d4623c40ca800909ee128401b802104ea030c17382a30346010409780010ca61c142588127041e03d40d883c3030600c403481868007000c0468003017e00142b380ef0d46) (ReplayFast.packedGroup 1 0xaa15640438567001603dc0048933017e0014077800302421a8c4788001054a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458780 : (runProg 6 (evenMask 217) (s2458780,get4 s2458780 0) p2458780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h29 h42 h50 h52 h61 h64 h107 h115 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u93 := (R u29 Z1428 29)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458780 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u71 Z1146 71),(R (R Z2325 u105 105) u125 125),Z3388⟩,⟨(R u7 (R u6 Z319 6) 7),(R u29 Z1485 29),Z2487,Z3756⟩,⟨(R u70 Z664 70),Z1731,Z2814,Z3955⟩,⟨Z880,(R u71 Z2004 71),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),Z1204,(R u42 Z2348 42),Z3495⟩,⟨(R u42 Z440 42),(R Z1532 u93 93),(R u115 Z2677 115),Z3837⟩,⟨(R u7 Z701 7),Z1826,(R u115 Z2849 115),Z3984⟩,⟨Z952,(R u57 Z2081 57),(R (R Z3258 u123 123) u125 125),Z4097⟩⟩,⟨⟨Z189,(R Z1345 u28 28),Z2410,Z3574⟩,⟨(R u107 Z519 107),Z1567,Z2706,Z3884⟩,⟨Z752,Z1892,Z2909,Z4015⟩,⟨(R Z1027 u5 5),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3307,Z4137⟩⟩,⟨⟨(R u7 Z294 7),Z1410,(R Z2456 u64 64),Z3651⟩,⟨(R u29 Z599 29),Z1636,Z2767,Z3923⟩,⟨(R u1 Z798 1),(R u70 Z1947 70),(R u57 Z3012 57),Z4036⟩,⟨(R u70 Z1095 70),(R u107 Z2257 107),Z3331,Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u71 Z1153 71),Z2332,Z3425⟩,⟨(R u71 (R u70 Z345 70) 71),(R u29 Z1490 29),(R u122 Z2584 122),Z3762⟩,⟨(R u70 Z673 70),(R (R Z1772 u43 43) u51 51),(R u115 Z2833 115),Z3964⟩,⟨Z898,Z2023,(R Z3208 u125 125),Z4068⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1220 57),(R Z2380 u106 106),Z3517⟩,⟨(R Z473 u106 106),(R u29 Z1537 29),(R u115 Z2681 115),Z3868⟩,⟨(R u71 Z720 71),Z1851,Z2863,Z3990⟩,⟨Z978,(R u42 Z2130 42),(R (R Z3263 u123 123) u125 125),Z4101⟩⟩,⟨⟨(R u6 Z257 6),(R (R Z1370 u89 89) u123 123),(R u107 Z2414 107),Z3593⟩,⟨(R Z551 u28 28),Z1579,Z2713,Z3898⟩,⟨Z763,(R u6 Z1909 6),(R u57 Z2921 57),Z4020⟩,⟨(R (R Z1054 u69 69) u93 93),(R u42 Z2236 42),Z3312,Z4142⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1418,(R Z2461 u64 64),Z3707⟩,⟨Z613,(R u1 Z1644 1),Z2780,Z3933⟩,⟨(R u1 Z811 1),(R u7 Z1968 7),(R (R (R (R Z3075 u28 28) u58 58) u64 64) u188 188),Z4043⟩,⟨(R u70 Z1102 70),Z2267,Z3339,Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1170,Z2337,Z3443⟩,⟨(R u1 Z383 1),Z1494,(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3816⟩,⟨(R u70 Z679 70),(R u115 Z1778 115),(R u115 Z2838 115),Z3974⟩,⟨Z929,Z2051,(R (R Z3233 u61 61) u64 64),Z4073⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1291 u28 28) u58 58),Z2385,Z3524⟩,⟨Z503,(R u29 Z1545 29),Z2689,Z3876⟩,⟨(R u71 Z727 71),Z1860,(R (R Z2884 u52 52) u64 64),Z4000⟩,⟨Z1000,(R (R u42 Z2143 42) u58 58),Z3294,Z4109⟩⟩,⟨⟨(R u70 Z273 70),(R (R Z1374 u89 89) u123 123),(R u107 Z2419 107),Z3614⟩,⟨Z575,(R Z1584 u93 93),(R (R Z2747 u113 113) u125 125),Z3905⟩,⟨Z775,(R u6 Z1925 6),(R u122 (R u121 Z2973 121) 122),Z4027⟩,⟨(R u6 Z1073 6),Z2240,Z3317,Z4146⟩⟩,⟨⟨(R u71 Z308 71),Z1423,Z2473,Z3713⟩,⟨Z633,(R u65 Z1673 65),Z2788,Z3939⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1991 71),(R u122 Z3092 122),Z4048⟩,⟨(R u7 Z1120 7),Z2276,Z3375,(R u7 Z1120 7)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1194,(R u42 Z2342 42),Z3470⟩,⟨(R (R Z417 u89 89) u105 105),Z1518,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3829⟩,⟨(R u7 Z694 7),(R u115 (R u107 Z1789 107) 115),(R u115 Z2844 115),Z3979⟩,⟨(R u115 Z939 115),Z2061,Z3245,Z4090⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u122 Z1310 122),Z2396,Z3568⟩,⟨(R u107 Z510 107),(R u29 Z1550 29),Z2700,Z3880⟩,⟨Z735,Z1880,Z2904,Z4010⟩,⟨Z1004,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3298,Z4132⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z1406,Z2424,Z3619⟩,⟨Z579,(R (R Z1610 u28 28) u64 64),Z2753,Z3914⟩,⟨Z787,(R u70 Z1940 70),(R u122 (R u121 Z2981 121) 122),Z4031⟩,⟨(R u70 Z1086 70),(R Z2248 u43 43),Z3321,(R Z4151 u50 50)⟩⟩,⟨⟨(R u71 Z312 71),(R (R u29 Z1451 29) u61 61),Z2483,Z3735⟩,⟨(R u6 Z647 6),Z1694,Z2806,Z3947⟩,⟨Z856,(R u71 Z1999 71),Z3097,(R Z4056 u50 50)⟩,⟨(R u7 Z1129 7),(R Z2299 u61 61),Z3382,(R u7 Z1129 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u71 Z1148 71),(R (R Z2328 u105 105) u125 125),Z3390⟩,⟨(R u71 (R u70 Z342 70) 71),(R u29 Z1486 29),(R u57 Z2505 57),Z3758⟩,⟨(R u70 Z667 70),(R Z1741 u106 106),Z2815,Z3956⟩,⟨Z884,Z2016,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4062⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1207,Z2357,Z3498⟩,⟨Z448,Z1534,(R u115 Z2678 115),Z3854⟩,⟨(R u7 Z703 7),Z1844,(R u115 Z2850 115),Z3985⟩,⟨(R (R Z973 u28 28) u52 52),(R u57 Z2083 57),(R (R Z3259 u123 123) u125 125),Z4098⟩⟩,⟨⟨Z190,(R Z1346 u28 28),Z2411,Z3575⟩,⟨Z521,Z1569,Z2707,Z3885⟩,⟨Z755,Z1895,Z2910,Z4016⟩,⟨Z1037,Z2223,Z3308,Z4138⟩⟩,⟨⟨(R u7 Z295 7),Z1411,(R Z2458 u64 64),Z3654⟩,⟨(R Z602 u5 5),Z1637,Z2768,Z3924⟩,⟨(R u1 Z802 1),(R u70 Z1949 70),Z3052,Z4039⟩,⟨(R u70 Z1097 70),(R u107 Z2258 107),Z3333,Z4162⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u71 Z1155 71),Z2333,Z3433⟩,⟨(R u1 Z370 1),(R u29 Z1491 29),(R Z2590 u113 113),Z3763⟩,⟨(R u70 Z674 70),(R u107 Z1774 107),Z2834,(R Z3965 u50 50)⟩,⟨(R Z921 u51 51),Z2025,Z3211,Z4069⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 (R u29 Z1223 29) 57),(R Z2381 u106 106),Z3519⟩,⟨Z474,(R u29 Z1538 29),(R u115 Z2682 115),Z3873⟩,⟨(R u71 Z721 71),Z1852,Z2869,Z3992⟩,⟨Z983,(R (R u42 Z2138 42) u58 58),Z3291,Z4104⟩⟩,⟨⟨(R u6 Z261 6),(R (R Z1371 u89 89) u123 123),(R u107 Z2415 107),Z3595⟩,⟨(R Z553 u28 28),(R Z1581 u93 93),Z2716,Z3901⟩,⟨Z769,(R u6 Z1918 6),(R u57 Z2922 57),Z4023⟩,⟨(R u6 Z1063 6),(R u42 Z2237 42),Z3313,Z4143⟩⟩,⟨⟨(R u71 Z301 71),Z1419,Z2469,Z3708⟩,⟨Z619,(R u1 Z1659 1),Z2782,Z3934⟩,⟨(R u65 Z821 65),(R u7 Z1974 7),(R (R (R (R (R Z3078 u28 28) u52 52) u58 58) u64 64) u188 188),Z4044⟩,⟨(R u70 Z1103 70),Z2268,Z3341,Z4166⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1172,Z2339,Z3445⟩,⟨(R u1 Z386 1),Z1496,(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3817⟩,⟨Z686,(R u115 (R u107 Z1780 107) 115),(R u115 Z2839 115),Z3976⟩,⟨(R u115 Z931 115),Z2054,(R (R Z3234 u61 61) u64 64),Z4074⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1292 u28 28) u58 58),Z2386,Z3563⟩,⟨(R u107 Z504 107),(R u29 Z1546 29),Z2691,Z3877⟩,⟨(R u71 Z729 71),Z1866,(R (R Z2885 u52 52) u64 64),(R Z4001 u50 50)⟩,⟨Z1001,(R u107 Z2201 107),Z3295,Z4110⟩⟩,⟨⟨(R u70 Z277 70),Z1402,(R u107 Z2420 107),Z3615⟩,⟨Z576,(R Z1586 u93 93),(R (R Z2748 u113 113) u125 125),Z3907⟩,⟨Z777,Z1926,(R u122 (R u121 Z2974 121) 122),Z4028⟩,⟨(R u6 Z1074 6),Z2241,Z3318,(R Z4148 u50 50)⟩⟩,⟨⟨(R u71 Z309 71),Z1425,Z2477,Z3715⟩,⟨(R u6 Z638 6),(R u65 Z1679 65),Z2791,Z3943⟩,⟨Z845,(R u71 Z1993 71),(R u122 Z3093 122),Z4050⟩,⟨(R u7 Z1124 7),Z2280,Z3376,(R u7 Z1124 7)⟩⟩⟩,⟨⟨⟨Z35,Z1196,Z2343,Z3472⟩,⟨Z421,Z1519,(R u115 Z2674 115),Z3830⟩,⟨(R u7 Z695 7),Z1799,(R u115 Z2845 115),Z3980⟩,⟨(R u115 Z942 115),(R u57 (R u42 Z2070 42) 57),Z3246,Z4093⟩⟩,⟨⟨Z161,Z1322,Z2398,Z3569⟩,⟨Z512,Z1553,Z2701,Z3881⟩,⟨Z739,Z1883,Z2906,Z4012⟩,⟨(R u29 Z1013 29),(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3299,(R Z4133 u50 50)⟩⟩,⟨⟨(R u7 Z285 7),Z1407,(R u107 Z2425 107),Z3620⟩,⟨Z580,(R (R Z1613 u28 28) u64 64),Z2755,Z3916⟩,⟨Z789,(R u70 Z1941 70),(R u122 (R Z2998 u106 106) 122),Z4032⟩,⟨(R u70 Z1089 70),(R u107 Z2254 107),Z3323,(R Z4152 u50 50)⟩⟩,⟨⟨(R u71 Z313 71),(R (R u29 Z1453 29) u61 61),Z2484,Z3737⟩,⟨(R u6 Z648 6),(R u42 Z1695 42),Z2808,Z3949⟩,⟨(R Z868 u50 50),(R u71 Z2000 71),(R Z3103 u123 123),Z4058⟩,⟨(R u7 Z1130 7),(R Z2301 u61 61),Z3384,(R u7 Z1130 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u71 Z1150 71),Z2329,Z3422⟩,⟨(R u71 (R u70 Z343 70) 71),(R u29 Z1487 29),(R u57 Z2506 57),Z3759⟩,⟨(R u70 Z668 70),(R Z1744 u106 106),Z2820,Z3961⟩,⟨Z892,Z2019,(R u122 Z3195 122),Z4064⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1210,Z2359,Z3501⟩,⟨Z450,(R u29 Z1535 29),(R u115 Z2679 115),Z3861⟩,⟨(R u7 Z704 7),Z1849,Z2856,Z3986⟩,⟨(R (R Z976 u28 28) u52 52),(R u42 Z2121 42),(R (R Z3260 u123 123) u125 125),Z4099⟩⟩,⟨⟨(R u6 Z255 6),Z1348,Z2412,Z3589⟩,⟨Z527,Z1570,Z2710,Z3886⟩,⟨Z758,(R Z1900 u69 69),Z2911,Z4017⟩,⟨Z1043,(R u42 Z2234 42),Z3309,Z4139⟩⟩,⟨⟨(R u7 Z296 7),Z1414,(R Z2459 u64 64),Z3670⟩,⟨Z607,Z1638,(R Z2776 u50 50),(R Z3925 u50 50)⟩,⟨(R u1 Z804 1),(R u70 Z1951 70),(R (R (R (R Z3073 u52 52) u58 58) u64 64) u188 188),Z4040⟩,⟨(R u70 Z1099 70),(R u107 Z2259 107),Z3335,Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u71 Z1156 71),(R u42 Z2334 42),Z3437⟩,⟨(R u1 Z373 1),Z1492,(R u115 Z2630 115),Z3765⟩,⟨(R u70 Z676 70),(R u115 Z1775 115),Z2835,(R Z3966 u50 50)⟩,⟨(R Z924 u51 51),Z2028,Z3231,(R Z4070 u50 50)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u29 Z1229 29) 57),Z2382,Z3521⟩,⟨(R Z496 u43 43),Z1541,(R u115 Z2683 115),Z3874⟩,⟨(R u71 Z723 71),Z1857,(R (R Z2880 u52 52) u64 64),Z3997⟩,⟨Z988,(R (R u42 Z2140 42) u58 58),Z3292,Z4105⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z1372 u89 89) u123 123),Z2416,Z3596⟩,⟨Z559,(R Z1582 u93 93),(R Z2721 u61 61),Z3902⟩,⟨Z771,(R u6 Z1923 6),(R u57 Z2926 57),Z4024⟩,⟨(R u6 Z1067 6),(R u42 Z2238 42),Z3314,Z4144⟩⟩,⟨⟨(R u71 Z302 71),Z1420,Z2470,Z3710⟩,⟨(R (R Z627 u69 69) u93 93),Z1661,Z2783,Z3936⟩,⟨(R u65 Z824 65),(R u7 Z1978 7),(R u122 Z3090 122),Z4045⟩,⟨Z1110,Z2269,Z3372,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1178,(R u42 Z2340 42),Z3446⟩,⟨(R u65 Z399 65),Z1499,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3823⟩,⟨(R u7 Z688 7),(R u115 Z1784 115),Z2841,Z3977⟩,⟨(R u115 Z933 115),Z2059,(R (R Z3235 u61 61) u64 64),Z4075⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1293 u28 28) u58 58),Z2390,Z3564⟩,⟨Z506,(R u29 Z1547 29),Z2693,Z3878⟩,⟨(R u71 Z730 71),Z1869,Z2894,(R Z4002 u50 50)⟩,⟨Z1002,(R u107 Z2205 107),Z3296,Z4111⟩⟩,⟨⟨(R u70 Z278 70),Z1403,(R u107 Z2421 107),Z3616⟩,⟨Z577,Z1587,(R Z2750 u125 125),Z3908⟩,⟨Z781,(R u70 Z1935 70),(R u122 (R u121 Z2976 121) 122),Z4029⟩,⟨(R u6 Z1076 6),Z2242,Z3319,(R Z4149 u50 50)⟩⟩,⟨⟨(R u71 Z310 71),Z1427,Z2479,Z3725⟩,⟨(R u6 Z642 6),(R (R Z1687 u105 105) u113 113),Z2792,Z3944⟩,⟨Z847,(R u71 Z1994 71),(R u122 Z3094 122),Z4051⟩,⟨(R u7 Z1126 7),Z2291,Z3378,(R u7 Z1126 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1198,Z2345,Z3488⟩,⟨(R u42 Z431 42),(R Z1529 u93 93),(R u115 Z2675 115),Z3833⟩,⟨(R u7 Z697 7),(R Z1824 u52 52),Z2846,Z3981⟩,⟨Z945,(R u57 (R u42 Z2072 42) 57),Z3247,Z4094⟩⟩,⟨⟨Z187,(R Z1343 u28 28),(R Z2404 u43 43),Z3570⟩,⟨(R u107 Z513 107),Z1565,Z2703,Z3882⟩,⟨Z746,Z1886,Z2907,Z4013⟩,⟨(R u29 Z1019 29),(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3300,Z4135⟩⟩,⟨⟨(R u7 Z286 7),Z1408,(R u107 Z2427 107),Z3629⟩,⟨(R u29 Z590 29),Z1634,Z2761,Z3921⟩,⟨Z792,(R u70 Z1944 70),(R u57 Z3000 57),Z4033⟩,⟨(R u70 Z1091 70),(R u107 Z2255 107),Z3327,Z4159⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R u29 Z1454 29) u61 61),Z2485,Z3739⟩,⟨(R u6 Z651 6),(R u42 Z1698 42),Z2809,Z3950⟩,⟨Z872,(R u71 Z2002 71),Z3158,Z4059⟩,⟨(R u71 Z1139 71),(R (R Z2323 u105 105) u125 125),Z3385,(R u71 Z1139 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u71 Z1152 71),(R u42 Z2330 42),Z3424⟩,⟨(R u71 (R u70 Z344 70) 71),(R u29 Z1488 29),(R (R Z2511 u50 50) u51 51),Z3760⟩,⟨(R u70 Z670 70),Z1746,Z2821,Z3962⟩,⟨Z896,Z2022,(R u122 Z3196 122),Z4065⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1213,(R Z2377 u106 106),Z3512⟩,⟨(R Z471 u106 106),(R u29 Z1536 29),(R u115 Z2680 115),Z3866⟩,⟨(R u71 Z717 71),Z1850,Z2859,Z3989⟩,⟨(R (R Z977 u28 28) u52 52),(R u42 Z2124 42),(R Z3262 u123 123),Z4100⟩⟩,⟨⟨(R u6 Z256 6),Z1365,(R u107 Z2413 107),Z3591⟩,⟨Z531,Z1578,Z2712,Z3897⟩,⟨Z760,(R Z1901 u69 69),(R u57 Z2920 57),Z4019⟩,⟨(R (R Z1051 u69 69) u93 93),(R u42 Z2235 42),Z3310,(R Z4140 u50 50)⟩⟩,⟨⟨(R u7 Z297 7),Z1417,(R Z2460 u64 64),Z3675⟩,⟨Z610,Z1639,(R Z2779 u50 50),(R Z3926 u50 50)⟩,⟨(R u1 Z806 1),(R u7 Z1967 7),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z4041 u50 50)⟩,⟨(R u70 Z1100 70),Z2266,Z3337,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1163,(R u42 Z2335 42),Z3441⟩,⟨(R u1 Z379 1),Z1493,(R u115 Z2639 115),Z3806⟩,⟨(R u70 Z677 70),(R u107 Z1777 107),(R u115 Z2837 115),Z3973⟩,⟨(R u115 Z928 115),Z2045,(R (R Z3232 u61 61) u64 64),Z4072⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1269,Z2384,Z3522⟩,⟨(R Z500 u43 43),Z1543,Z2685,Z3875⟩,⟨(R u71 Z726 71),Z1858,(R (R Z2881 u52 52) u64 64),Z3998⟩,⟨Z999,(R (R u42 Z2141 42) u58 58),Z3293,(R Z4106 u50 50)⟩⟩,⟨⟨(R u70 Z271 70),(R Z1373 u123 123),Z2418,Z3613⟩,⟨Z574,(R Z1583 u93 93),(R Z2726 u61 61),Z3904⟩,⟨Z772,(R u6 Z1924 6),(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z4025 u50 50)⟩,⟨(R u6 Z1069 6),(R u42 Z2239 42),Z3316,Z4145⟩⟩,⟨⟨(R u71 Z303 71),Z1421,Z2472,Z3712⟩,⟨(R (R Z630 u69 69) u93 93),(R u65 Z1670 65),Z2787,Z3938⟩,⟨(R u65 Z830 65),(R u71 Z1988 71),(R u122 Z3091 122),Z4047⟩,⟨(R u7 Z1116 7),(R Z2275 u106 106),Z3373,(R u7 Z1116 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1181,(R u42 Z2341 42),Z3469⟩,⟨(R u65 Z405 65),Z1500,(R (R u115 Z2645 115) u123 123),Z3827⟩,⟨(R u7 Z691 7),(R u115 (R u107 Z1786 107) 115),(R u115 Z2843 115),Z3978⟩,⟨(R u115 Z937 115),Z2060,(R Z3237 u61 61),Z4076⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1294 u58 58),Z2392,Z3566⟩,⟨(R u107 Z507 107),(R u29 Z1549 29),Z2699,Z3879⟩,⟨(R u71 Z732 71),(R Z1875 u5 5),Z2896,Z4009⟩,⟨Z1003,(R u107 Z2214 107),Z3297,Z4112⟩⟩,⟨⟨(R u70 Z279 70),Z1404,Z2422,Z3617⟩,⟨Z578,(R (R Z1609 u28 28) u64 64),(R (R Z2752 u113 113) u125 125),Z3910⟩,⟨Z784,(R u70 Z1938 70),(R u122 (R u121 Z2977 121) 122),Z4030⟩,⟨(R u6 Z1077 6),Z2243,Z3320,(R Z4150 u50 50)⟩⟩,⟨⟨(R u71 Z311 71),(R (R u29 Z1450 29) u61 61),Z2480,Z3733⟩,⟨(R u6 Z644 6),Z1693,Z2805,Z3945⟩,⟨Z850,(R u71 Z1997 71),Z3095,Z4055⟩,⟨(R u7 Z1127 7),(R Z2297 u61 61),Z3380,(R u7 Z1127 7)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1202,(R u42 Z2346 42),Z3491⟩,⟨(R u42 Z437 42),(R Z1530 u93 93),(R u115 Z2676 115),Z3835⟩,⟨(R u7 Z700 7),(R Z1825 u52 52),Z2847,Z3983⟩,⟨Z951,(R u57 (R u42 Z2074 42) 57),Z3257,(R Z4095 u50 50)⟩⟩,⟨⟨Z188,(R Z1344 u28 28),(R u107 Z2409 107),Z3572⟩,⟨(R u107 Z516 107),Z1566,Z2704,Z3883⟩,⟨Z749,Z1889,Z2908,Z4014⟩,⟨(R u29 Z1022 29),(R (R u107 Z2221 107) u123 123),Z3302,Z4136⟩⟩,⟨⟨(R u7 Z287 7),Z1409,Z2435,Z3645⟩,⟨(R u29 Z596 29),Z1635,Z2762,Z3922⟩,⟨(R u1 Z795 1),(R u70 Z1946 70),(R u57 Z3003 57),Z4035⟩,⟨(R u70 Z1093 70),(R u107 Z2256 107),Z3328,Z4160⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u29 Z1482 29),Z2486,Z3754⟩,⟨(R u70 Z661 70),(R u42 Z1704 42),Z2810,Z3953⟩,⟨Z875,(R u71 Z2003 71),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4060⟩,⟨(R u71 Z1142 71),(R Z2324 u105 105),Z3386,(R u71 Z1142 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458780 ok2458780)
