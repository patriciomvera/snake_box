import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2474605 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 141304358756543) (lf 548869) (lf 548869)) (node (lf 4094009387) (lf 128657491050586) (lf 4094009387) (lf 4094009387)) (lf 5302198343) (lf 53332690051153)) (node (node (lf 270353) (lf 3211569) (lf 270353) (lf 270353)) (lf 8855234388183685070992) (lf 6241755211) (lf 127558852591782)) (node (node (lf 8117414157133615939732) (lf 15033171973) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279255615845777434) (lf 8855446076609906933904) (lf 925805)) (node (node (lf 127005875314855) (lf 126455112319016) (lf 127005875314855) (lf 127005875314855)) (lf 9371810785588483047582) (lf 423388948615282714) (lf 508966138500743216))) (node (node (node (lf 303109) (lf 141303956119745) (lf 303109) (lf 303109)) (node (lf 15906218149) (lf 136355548954736) (lf 15906218149) (lf 15906218149)) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 117110136283283) (lf 3342661) (lf 117110136283283) (lf 117110136283283)) (lf 270245118056103956) (lf 15906480325) (lf 8121032777)) (node (node (lf 123708011454623) (lf 1491079) (lf 123708011454623) (lf 123708011454623)) (lf 4094124077) (lf 414377900465750036) (lf 62129856929871)) (node (node (lf 2066251531580122365960) (lf 139650057355316) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 141300197744801) (lf 51133398294605) (lf 132506789224625))) (node (node (node (lf 630801) (lf 3211529) (lf 630801) (lf 630801)) (lf 12819243183) (lf 128107132035269) (lf 7181492323)) (node (node (lf 87421711769747) (lf 3211615) (lf 87421711769747) (lf 87421711769747)) (lf 3825639465) (lf 14966989007) (lf 136904835670185)) (node (node (lf 11476967587) (lf 1490961) (lf 11476967587) (lf 11476967587)) (lf 106115557138589) (lf 8120901717) (lf 110621361578709332299202606)) (node (node (lf 128104447385737) (lf 123157785346106) (lf 128104447385737) (lf 128104447385737)) (lf 5570601027) (lf 121510733455565) (lf 1745077))) (node (node (node (lf 385041) (lf 3277083) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 12175328513094859710530) (lf 59380205125668)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 864792845495992488) (lf 62128917192777) (lf 131407546245323)) (node (node (lf 6641602578041397330052) (lf 15704342545) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405471) (lf 8120967257) (lf 140203773452495)) (node (node (lf 102816082665643) (lf 119860189937736) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 69825364451407) (lf 1153058409375531192)))) (node (node (node (node (lf 1335429) (lf 140754602934462) (lf 1335429) (lf 1335429)) (node (lf 7315267629) (lf 126458870415456) (lf 7315267629) (lf 7315267629)) (lf 6912794691) (lf 436900847076180048)) (node (node (lf 1319057) (lf 3227955) (lf 1319057) (lf 1319057)) (lf 3557187619) (lf 7315529805) (lf 8121032807)) (node (node (lf 12819095707) (lf 15704342533) (lf 12819095707) (lf 12819095707)) (lf 105015911211163) (lf 5704933443) (lf 7584194605)) (node (node (lf 127005875364007) (lf 139649252048936) (lf 127005875364007) (lf 127005875364007)) (lf 35738356260897) (lf 122610379350219) (lf 141303419363561))) (node (node (node (lf 1351813) (lf 1157564758855778496) (lf 1351813) (lf 1351813)) (lf 3288719403) (lf 3837319128084159971396) (lf 141302345441489)) (node (node (lf 270357) (lf 3162443) (lf 270357) (lf 270357)) (lf 846777897163456660) (lf 5436465227) (lf 66528037642281)) (node (node (lf 1008911880453079184) (lf 14228185172) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 4362575925) (lf 14564368533) (lf 62129856897071)) (node (node (lf 3837174995301750308872) (lf 14228570196) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115288670369) (lf 6241869853) (lf 9445818464107209818288))) (node (node (node (lf 630829) (lf 3244301) (lf 630829) (lf 630829)) (lf 16040452267) (lf 119311039013001) (lf 7181459491)) (node (node (lf 120407060603027) (lf 3285391) (lf 120407060603027) (lf 120407060603027)) (lf 66524816023593) (lf 16040714443) (lf 1117020816129196200)) (node (node (lf 29139809902627) (lf 12885426193) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 794713) (lf 132507192090831)) (node (node (lf 8560118009301034123428) (lf 136351925076026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644392003) (lf 1008927827197264028) (lf 991351))) (node (node (node (lf 1302673) (lf 3227941) (lf 1302673) (lf 1302673)) (lf 91882494649641645356941328) (lf 120410282221763) (lf 61029808136231)) (node (node (lf 6241361941) (lf 1490949) (lf 6241361941) (lf 6241361941)) (lf 1116998273120764072) (lf 101553901350691461164236816) (lf 130857723322538)) (node (node (lf 810742502202318980) (lf 16643981329) (lf 810742502202318980) (lf 810742502202318980)) (lf 140200686117047) (lf 136903762026697) (lf 8855513644349823500462)) (node (node (lf 129205167038635) (lf 131954818023496) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 140202833862875) (lf 753724)))) (node (node (node (node (lf 1597575) (lf 141304358969585) (lf 1597575) (lf 1597575)) (node (lf 11879686315) (lf 139653010145376) (lf 11879686315) (lf 11879686315)) (lf 127007083520195) (lf 436899747296051232)) (node (node (lf 10335977619) (lf 3162431) (lf 10335977619) (lf 10335977619)) (lf 33538661834789) (lf 14027432139) (lf 62129454243913)) (node (node (lf 1318945) (lf 16643981317) (lf 1318945) (lf 1318945)) (lf 103366643761306) (lf 1744981) (lf 132507057873069)) (node (node (lf 8486322024707362447494) (lf 109963242962996) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 292768064398032928) (lf 122060556427466) (lf 132507191877809))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 114912455614661) (lf 9445746397716005191840)) (node (node (lf 466953) (lf 3178833) (lf 466953) (lf 466953)) (lf 12752191671) (lf 5302214727) (lf 132506789404873)) (node (node (lf 2885984291) (lf 15704580202) (lf 2885984291) (lf 2885984291)) (lf 4094074909) (lf 990910679573102740) (lf 61030076833871)) (node (node (lf 128104447402149) (lf 15704965226) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595545776) (lf 6510321741) (lf 974931))) (node (node (node (lf 1679505) (lf 3162383) (lf 1679505) (lf 1679505)) (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 7315677221)) (node (node (lf 120409073901723) (lf 3187075) (lf 120409073901723) (lf 120409073901723)) (lf 101717107974313) (lf 8781650092566125297862) (lf 59930565173323)) (node (node (lf 29140078370853) (lf 14227767313) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956091) (lf 53332287332425) (lf 132507192058031)) (node (node (lf 8560118009301034107016) (lf 119859653066816) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 13624729795) (lf 6510338139) (lf 2039929))) (node (node (node (lf 1433735) (lf 3211559) (lf 1433735) (lf 1433735)) (lf 106114751783081) (lf 129206509461699) (lf 4353927054535982366758)) (node (node (lf 12684861595) (lf 12885426181) (lf 12684861595) (lf 12684861595)) (lf 33539064487979) (lf 132506252353743) (lf 1941613)) (node (node (lf 56628003266595) (lf 98967321215016) (lf 56628003266595) (lf 56628003266595)) (lf 105015911309471) (lf 136354006204616) (lf 1974385)) (node (node (lf 129205167022243) (lf 123159530176596) (lf 129205167022243) (lf 129205167022243)) (lf 117111747322053) (lf 140202699612367) (lf 2089087)))) (node (node (node (node (lf 873787397950718084) (lf 141304358904001) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879686309) (lf 139653412798566) (lf 11879686309) (lf 11879686309)) (lf 1035937878814244998) (lf 123710025179345)) (node (node (lf 5704687637) (lf 3350935) (lf 5704687637) (lf 5704687637)) (lf 33538661720085) (lf 14027432133) (lf 57731273269289)) (node (node (lf 6510092321) (lf 1105937) (lf 6510092321) (lf 6510092321)) (lf 4362575931) (lf 51132995510293) (lf 131957301805228)) (node (node (lf 22542605918217) (lf 126455917625396) (lf 22542605918217) (lf 22542605918217)) (lf 106115691389089) (lf 122060489179290) (lf 141303419347153))) (node (node (node (lf 756683911430455428) (lf 3260675) (lf 756683911430455428) (lf 756683911430455428)) (lf 7449468967) (lf 114912455614601) (lf 843875)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 7449731143) (lf 128108608430249)) (node (node (lf 3422871587) (lf 11274616849) (lf 3422871587) (lf 3422871587)) (lf 106115557187741) (lf 531476438982475846) (lf 69826438291535)) (node (node (lf 128105521160359) (lf 105565599039546) (lf 128105521160359) (lf 128105521160359)) (lf 9445602263833815416992) (lf 105180088500219139439820828) (lf 679987))) (node (node (node (lf 1417373) (lf 3293455) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 58829979623499) (lf 7315431461)) (node (node (lf 1286173) (lf 139269) (lf 1286173) (lf 1286173)) (lf 136901614297257) (lf 62128917192783) (lf 495455339820105770)) (node (node (lf 88253503491431971867082756) (lf 15033171985) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1432213955031851054) (lf 5973385289) (lf 131407411994831)) (node (node (lf 58827831861283) (lf 131954281152576) (lf 58827831861283) (lf 58827831861283)) (lf 4899512387) (lf 8523620447) (lf 16712016089))) (node (node (node (lf 1695919) (lf 3195179) (lf 1695919) (lf 1695919)) (lf 132503030833321) (lf 1053955576194228418) (lf 131407143297191)) (node (node (lf 14832378013) (lf 14227767301) (lf 14832378013) (lf 14832378013)) (lf 279256166205636650) (lf 132506252353737) (lf 7315742797)) (node (node (lf 100616656707747) (lf 109962437656616) (lf 100616656707747) (lf 100616656707747)) (lf 140200551833775) (lf 52233044189211) (lf 508967238281003088)) (node (node (lf 1053944578930204834) (lf 136353669906516) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 954875284611965060) (lf 1144037465621479582) (lf 69826907979838))))) (node (node (node (node (node (lf 548899) (lf 140203773386943) (lf 548899) (lf 548899)) (node (lf 7315234859) (lf 131956025983066) (lf 7315234859) (lf 7315234859)) (lf 56630151028807) (lf 53332690051105)) (node (node (lf 401425) (lf 3309873) (lf 401425) (lf 401425)) (lf 8855301943827497320592) (lf 7315497035) (lf 130857387475110)) (node (node (lf 10805829787) (lf 15033475168) (lf 10805829787) (lf 10805829787)) (lf 105016045559979) (lf 8855446076609772716176) (lf 7584194637)) (node (node (lf 100617059360931) (lf 128654135607336) (lf 100617059360931) (lf 100617059360931)) (lf 9371806279240076607646) (lf 423388948615217178) (lf 132507192107241))) (node (node (node (lf 565253) (lf 141303419248833) (lf 565253) (lf 565253)) (node (lf 15906349229) (lf 139654083887216) (lf 15906349229) (lf 15906349229)) (lf 48933166964805) (lf 141302345474265)) (node (node (lf 810733704834072708) (lf 3162439) (lf 810733704834072708) (lf 810733704834072708)) (lf 270246767524872212) (lf 15906611405) (lf 8121032745)) (node (node (lf 123708011454621) (lf 12483354682) (lf 123708011454621) (lf 123708011454621)) (lf 4094124061) (lf 414379549934518292) (lf 62129856929839)) (node (node (lf 3837174995301750325284) (lf 12483739706) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 141300197728441) (lf 6241869909) (lf 9445818464107210014928))) (node (node (node (lf 237573) (lf 3227913) (lf 237573) (lf 237573)) (lf 16040468655) (lf 128107668906181) (lf 6913024067)) (node (node (lf 102815008792731) (lf 3318163) (lf 102815008792731) (lf 102815008792731)) (lf 66524279119913) (lf 16040730831) (lf 1117024664621465800)) (node (node (lf 11476983971) (lf 1491089) (lf 11476983971) (lf 11476983971)) (lf 864795044787683500) (lf 729173) (lf 110621361574202983892762670)) (node (node (lf 101716705222793) (lf 126456320278586) (lf 101716705222793) (lf 101716705222793)) (lf 6644342851) (lf 121510733455517) (lf 16644735156))) (node (node (node (lf 647185) (lf 3178785) (lf 647185) (lf 647185)) (lf 91880723694654925561987088) (lf 12175328519692063703115) (lf 59380607778852)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 1116998273120780468) (lf 101553310987325458780586000) (lf 130307900137643)) (node (node (lf 774711505958748292) (lf 15704662122) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200686117051) (lf 8120901705) (lf 140203773452463)) (node (node (lf 129204361732267) (lf 123158724870216) (lf 129204361732267) (lf 129204361732267)) (lf 5167980613) (lf 8523604047) (lf 7315628093)))) (node (node (node (node (lf 1597573) (lf 1153061708313116862) (lf 1597573) (lf 1597573)) (node (lf 4094009381) (lf 128657893703776) (lf 4094009381) (lf 4094009381)) (lf 6912860231) (lf 436900847076180000)) (node (node (lf 1450129) (lf 3277107) (lf 1450129) (lf 1450129)) (lf 3959840803) (lf 6241755205) (lf 7047274569)) (node (node (lf 14966579355) (lf 15704563818) (lf 14966579355) (lf 14966579355)) (lf 104466222637226) (lf 745555) (lf 893005)) (node (node (lf 6715398561535624495238) (lf 12215287860) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 35738221944865) (lf 122610379350171) (lf 132507192074449))) (node (node (node (lf 1613957) (lf 1157564758318907584) (lf 1613957) (lf 1613957)) (lf 3288719399) (lf 3837319124235667931144) (lf 123709622460577)) (node (node (lf 172041) (lf 3195211) (lf 172041) (lf 172041)) (lf 105015777091751) (lf 5436465223) (lf 62129453998121)) (node (node (lf 1008911880453062800) (lf 14630838362) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 4362575917) (lf 14832804037) (lf 69826572574799)) (node (node (lf 97318121824421) (lf 14631223386) (lf 97318121824421) (lf 97318121824421)) (lf 141300197695649) (lf 53332555767885) (lf 9445818464106941382832))) (node (node (node (lf 9887797121271134814212) (lf 3260685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12819226791) (lf 8560262142083443769540) (lf 7315726435)) (node (node (lf 120409073885339) (lf 3309935) (lf 120409073885339) (lf 120409073885339)) (lf 8120705081) (lf 14966972615) (lf 1117024664621220008)) (node (node (lf 2751766563) (lf 12886089792) (lf 2751766563) (lf 2751766563)) (lf 864795044384964764) (lf 8120901705) (lf 132507192090799)) (node (node (lf 8560081976655523119240) (lf 139650460008506) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 3615931174303144902723) (lf 995415378645057692) (lf 8523800679))) (node (node (node (lf 1433745) (lf 3309861) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 129206375243971) (lf 4353927054535982596166)) (node (node (lf 6241624093) (lf 1491077) (lf 6241624093) (lf 6241624093)) (lf 1531963) (lf 114912858317001) (lf 1071986469458493610)) (node (node (lf 1368103) (lf 16644186232) (lf 1368103) (lf 1368103)) (lf 140200686117039) (lf 136904298930377) (lf 9372026984762365821102)) (node (node (lf 102816082649251) (lf 136352864600136) (lf 102816082649251) (lf 102816082649251)) (lf 112713432342723) (lf 123710025195679) (lf 7248511036)))) (node (node (node (node (lf 1335443) (lf 141304358969569) (lf 1335443) (lf 1335443)) (node (lf 11611234469) (lf 128658296356966) (lf 11611234469) (lf 11611234469)) (lf 127007486189767) (lf 123710025212113)) (node (node (lf 1220629) (lf 3211583) (lf 1220629) (lf 1220629)) (lf 33538661834773) (lf 13758980293) (lf 62129454243881)) (node (node (lf 4362346525) (lf 16644087928) (lf 4362346525) (lf 4362346525)) (lf 104466155389082) (lf 51132995625029) (lf 131957302051020)) (node (node (lf 8486322024707295297670) (lf 116560312827956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 292766964886405152) (lf 122060556427418) (lf 141303419347177))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (lf 4228243499) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 2214764553) (lf 3211601) (lf 2214764553) (lf 2214764553)) (lf 12349530278) (lf 6375989323) (lf 132506789404841)) (node (node (lf 3422855203) (lf 16107233392) (lf 3422855203) (lf 3422855203)) (lf 95507501207548606221221916) (lf 6376071239) (lf 61030076833839)) (node (node (lf 101716705222823) (lf 16107618416) (lf 101716705222823) (lf 101716705222823)) (lf 9445602264933595545760) (lf 6510321693) (lf 974899))) (node (node (node (lf 1286277) (lf 3211535) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 8560262142083443769480) (lf 6644342821)) (node (node (lf 120409073868947) (lf 3219847) (lf 120409073868947) (lf 120409073868947)) (lf 136901614297269) (lf 1712209) (lf 59930565173291)) (node (node (lf 3020234789) (lf 14228267092) (lf 3020234789) (lf 3020234789)) (lf 69823350956079) (lf 66526963769429) (lf 140203907735759)) (node (node (lf 1400875) (lf 123158187999296) (lf 1400875) (lf 1400875)) (lf 111063963566275) (lf 53332690034767) (lf 17249018089))) (node (node (node (lf 1695879) (lf 3227943) (lf 1695879) (lf 1695879)) (lf 132503030849705) (lf 129207314800843) (lf 131407277777095)) (node (node (lf 14832345243) (lf 12885991488) (lf 14832345243) (lf 14832345243)) (lf 33539064487963) (lf 123709085556937) (lf 7584194667)) (node (node (lf 1324083581899038754) (lf 12215189544) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 140200551866551) (lf 136354476007624) (lf 62129856946257)) (node (node (lf 837765199746654370) (lf 126458065109076) (lf 837765199746654370) (lf 837765199746654370)) (lf 918844288368394372) (lf 140202699612319) (lf 69826438225983)))) (node (node (node (node (lf 1089541) (lf 141304358772929) (lf 1089541) (lf 1089541)) (node (lf 12685025453) (lf 131957099724906) (lf 12685025453) (lf 12685025453)) (lf 1035941177416278150) (lf 141302345490649)) (node (node (lf 46732801187861) (lf 3178821) (lf 46732801187861) (lf 46732801187861)) (lf 270246767524986916) (lf 14832771277) (lf 8121098345)) (node (node (lf 10625756967207516209168) (lf 1187975) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 33539064504365) (lf 414379549934633028) (lf 1957999)) (node (node (lf 26940786663433) (lf 128654940913716) (lf 26940786663433) (lf 26940786663433)) (lf 141300197744825) (lf 1810525) (lf 141303419347121))) (node (node (node (lf 900799099506311300) (lf 3326211) (lf 900799099506311300) (lf 900799099506311300)) (lf 7449600047) (lf 128107668906183) (lf 876643)) (node (node (lf 50031738724379) (lf 3277149) (lf 50031738724379) (lf 50031738724379)) (lf 35737953542185) (lf 7449862223) (lf 136905372803273)) (node (node (lf 3422904355) (lf 11275477032) (lf 3422904355) (lf 3422904355)) (lf 103916399665325) (lf 1777753) (lf 69826438291503)) (node (node (lf 128104447402121) (lf 109963645616186) (lf 128104447402121) (lf 128104447402121)) (lf 1597507) (lf 123709890978005) (lf 64877763379250))) (node (node (node (lf 1679517) (lf 3326223) (lf 1679517) (lf 1679517)) (lf 35737416605737) (lf 58829979639883) (lf 59380608024644)) (node (node (lf 1946378261) (lf 1187845) (lf 1946378261) (lf 1946378261)) (lf 106115288703145) (lf 53331750395977) (lf 495455339819909162)) (node (node (lf 95119098552483) (lf 15033573472) (lf 95119098552483) (lf 95119098552483)) (lf 1432213954964701230) (lf 8120901717) (lf 131407411994799)) (node (node (lf 10994520702001000833058) (lf 136352327729216) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734412128323) (lf 69825498701903) (lf 16712016057))) (node (node (node (lf 927837191354318982) (lf 3244331) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607917) (lf 1053962173398221003) (lf 130857454854342)) (node (node (lf 12684861589) (lf 14228168788) (lf 12684861589) (lf 12684861589)) (lf 279256166205636634) (lf 8265082710607389065360) (lf 7315742765)) (node (node (lf 127004935774371) (lf 116559507521576) (lf 127004935774371) (lf 127004935774371)) (lf 140200551833759) (lf 51133398278219) (lf 508967238281003056)) (node (node (lf 1053944579064422562) (lf 139652204838996) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1630279) (lf 1144037465621381278) (lf 572022031244836926))))) (node (node (node (node (node (lf 141841429446660) (lf 140754603065566) (lf 141841429446660) (lf 141841429446660)) (node (lf 3288703013) (lf 136354072559706) (lf 3288703013) (lf 3288703013)) (lf 6912811079) (lf 53332689952801)) (node (node (lf 663569) (lf 3162419) (lf 663569) (lf 663569)) (lf 8855301943827497287824) (lf 5436448837) (lf 1908841)) (node (node (lf 12819112095) (lf 15435874309) (lf 12819112095) (lf 12819112095)) (lf 105016045559963) (lf 696403) (lf 7584194605)) (node (node (lf 127005338427555) (lf 131952670539816) (lf 127005338427555) (lf 127005338427555)) (lf 1581121) (lf 414381199000682522) (lf 141303419363565))) (node (node (node (lf 1122437) (lf 1157564758855909600) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486564) (lf 139654620758136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 40136939708425) (lf 123709890961569)) (node (node (lf 954848892909928580) (lf 3227975) (lf 954848892909928580) (lf 954848892909928580)) (lf 12685090997) (lf 8707854109071898132676) (lf 7047028777)) (node (node (lf 864779649745649808) (lf 12886007872) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738221977645) (lf 14832836821) (lf 69826572574823)) (node (node (lf 3837174991453258285064) (lf 12886392896) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115557105825) (lf 51133398294557) (lf 9445818464107210014896))) (node (node (node (lf 368645) (lf 3178765) (lf 368645) (lf 368645)) (lf 11745452199) (lf 128106595131529) (lf 6913024035)) (node (node (lf 120407194837147) (lf 3162479) (lf 120407194837147) (lf 120407194837147)) (lf 8120639541) (lf 13893198023) (lf 1117024664621465768)) (node (node (lf 93469629776035) (lf 12482723857) (lf 93469629776035) (lf 93469629776035)) (lf 864795044787683484) (lf 6510288969) (lf 132507192090855)) (node (node (lf 128105521225897) (lf 128655343566906) (lf 128105521225897) (lf 128105521225897)) (lf 5033746499) (lf 123709890928845) (lf 8523817079))) (node (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (lf 91882494582086001678942224) (lf 120410416455883) (lf 1892455)) (node (node (lf 6241394717) (lf 12080021509) (lf 6241394717) (lf 6241394717)) (lf 1116994424628740264) (lf 101553901283135817486237712) (lf 131407411765419)) (node (node (lf 810740302977712260) (lf 16107044881) (lf 810740302977712260) (lf 810740302977712260)) (lf 106115691372719) (lf 123709622493385) (lf 9372026984762366017742)) (node (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (lf 5704851525) (lf 12913288357932669026382) (lf 884828)))) (node (node (node (node (lf 1204359) (lf 1153061708313116862) (lf 1204359) (lf 1204359)) (node (lf 7315234853) (lf 131956428636256) (lf 7315234853) (lf 7315234853)) (lf 12027736546106405347394) (lf 436900847076114464)) (node (node (lf 1712273) (lf 3309875) (lf 1712273) (lf 1712273)) (lf 1378133375302656034) (lf 7315497029) (lf 7047274537)) (node (node (lf 14966841503) (lf 16107044869) (lf 14966841503) (lf 14966841503)) (lf 104466222637210) (lf 680003) (lf 892973)) (node (node (lf 8486285992611741450374) (lf 102266661453876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 292768064666533936) (lf 121510733373595) (lf 132507192074417))) (node (node (node (lf 1122439) (lf 1157561459784024256) (lf 1122439) (lf 1122439)) (lf 4228259887) (lf 3837319128084159971336) (lf 9445746397716005191888)) (node (node (lf 466965) (lf 3244363) (lf 466965) (lf 466965)) (lf 104465954168998) (lf 6376005711) (lf 66527500509225)) (node (node (lf 1335331) (lf 15033491552) (lf 1335331) (lf 1335331)) (lf 4362575901) (lf 121510330671253) (lf 69826572574767)) (node (node (lf 101716168335525) (lf 15033876576) (lf 101716168335525) (lf 101716168335525)) (lf 141300197630113) (lf 6510321749) (lf 9445818463007429755056))) (node (node (node (lf 1286289) (lf 3293453) (lf 1286289) (lf 1286289)) (lf 16040452263) (lf 7969930299079227113608) (lf 7047241765)) (node (node (lf 102815008776339) (lf 3342703) (lf 102815008776339) (lf 102815008776339)) (lf 8120639529) (lf 16040714439) (lf 1925227)) (node (node (lf 3020202019) (lf 13422362641) (lf 3020202019) (lf 3020202019)) (lf 1564735) (lf 729161) (lf 140203907735783)) (node (node (lf 8560118005452542083208) (lf 109964048269376) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13356277955) (lf 1008927826794610844) (lf 1040503))) (node (node (node (lf 1695889) (lf 3326245) (lf 1695889) (lf 1695889)) (lf 106114751783085) (lf 129207314784459) (lf 4353927054535982596134)) (node (node (lf 10805813403) (lf 12482723845) (lf 10805813403) (lf 10805813403)) (lf 34638710399027) (lf 123709085573321) (lf 129758144315562)) (node (node (lf 56627600613411) (lf 17046683665) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117023) (lf 123159866671304) (lf 9372026984762097385646)) (node (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 117111478853827) (lf 140202833862863) (lf 7248511036)))) (node (node (node (node (lf 1597587) (lf 141304358969537) (lf 1597587) (lf 1597587)) (node (lf 12684992683) (lf 131956831289446) (lf 12684992683) (lf 12684992683)) (lf 127007486173379) (lf 141302345490653)) (node (node (lf 3557007381) (lf 3277119) (lf 3557007381) (lf 3557007381)) (lf 29140480991253) (lf 14832738507) (lf 66527500755017)) (node (node (lf 6509830173) (lf 17046683653) (lf 6509830173) (lf 6509830173)) (lf 1548349) (lf 51132995624981) (lf 131957302050988)) (node (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (lf 141300197744829) (lf 999920078253801626) (lf 132507057856721))) (node (node (node (lf 4899282953) (lf 3219847) (lf 4899282953) (lf 4899282953)) (lf 7449468971) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 5972959253) (lf 3342673) (lf 5972959253) (lf 5972959253)) (lf 104465954168998) (lf 7449731147) (lf 136904835915977)) (node (node (lf 6644080675) (lf 16644104312) (lf 6644080675) (lf 6644080675)) (lf 106115557187765) (lf 680007) (lf 69826438324303)) (node (node (lf 97318121824393) (lf 16644489336) (lf 97318121824393) (lf 97318121824393)) (lf 9445602264933595480224) (lf 6241820749) (lf 811091))) (node (node (node (lf 1417349) (lf 3244303) (lf 1417349) (lf 1417349)) (lf 35737416622121) (lf 8560262142083443753096) (lf 7315726405)) (node (node (lf 837756402579759250) (lf 1105925) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288719529) (lf 53331750412361) (lf 61030076801099)) (node (node (lf 3557105701) (lf 14630469649) (lf 3557105701) (lf 3557105701)) (lf 69823216705583) (lf 6510288981) (lf 140203907735727)) (node (node (lf 58827831877675) (lf 126456722931776) (lf 58827831877675) (lf 58827831877675)) (lf 1613893) (lf 69825498701915) (lf 17249018073))) (node (node (node (lf 1433759) (lf 3309863) (lf 1433759) (lf 1433759)) (lf 132504104607919) (lf 129207314768067) (lf 131407277777063)) (node (node (lf 10805813397) (lf 13422362629) (lf 10805813397) (lf 10805813397)) (lf 34638576115755) (lf 132505178579145) (lf 7584194667)) (node (node (lf 1324114368627269666) (lf 102265856147496) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 140200551866543) (lf 1794139) (lf 62129856946225)) (node (node (lf 1053937981860438178) (lf 128657088397396) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 954873085387358340) (lf 1144037465621479630) (lf 69826908110942)))) (node (node (node (node (lf 73733) (lf 141303956250849) (lf 73733) (lf 73733)) (node (lf 15906250925) (lf 136355146301546) (lf 15906250925) (lf 15906250925)) (lf 1035941177349128326) (lf 123710025179297)) (node (node (lf 99516339626131) (lf 3195205) (lf 99516339626131) (lf 99516339626131)) (lf 270246767524986900) (lf 15906513101) (lf 7584161865)) (node (node (lf 106113677910173) (lf 11275395112) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 414379549934632980) (lf 62129856929895)) (node (node (lf 31339370061861) (lf 131953475846196) (lf 31339370061861) (lf 31339370061861)) (lf 106115691323553) (lf 53332555817045) (lf 141303419314385))) (node (node (node (lf 237585) (lf 3350935) (lf 237585) (lf 237585)) (lf 11879702699) (lf 119310502125705) (lf 811075)) (node (node (lf 155035032059931) (lf 3342685) (lf 155035032059931) (lf 155035032059931)) (lf 4362543157) (lf 14027448523) (lf 136905372803241)) (node (node (lf 3615787041520735256611) (lf 12080021521) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 103916399665309) (lf 6510288981) (lf 110620845065368920025317422)) (node (node (lf 128104984289445) (lf 116560715481146) (lf 128104984289445) (lf 128104984289445)) (lf 4765294659) (lf 123709890977997) (lf 2040021))) (node (node (node (lf 1679533) (lf 3162395) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 58829979607107) (lf 59380608024612)) (node (node (lf 4093878299) (lf 1089553) (lf 4093878299) (lf 4093878299)) (lf 136902151184565) (lf 62127843418185) (lf 486447590205374506)) (node (node (lf 99517145063587) (lf 15435874321) (lf 99517145063587) (lf 99517145063587)) (lf 106115691405495) (lf 66526963769417) (lf 140203773485263)) (node (node (lf 10994736874783114616866) (lf 139650862661696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5167947843) (lf 6376087631) (lf 16711884985))) (node (node (node (lf 1187857) (lf 3309867) (lf 1187857) (lf 1187857)) (lf 132504104607913) (lf 1679437) (lf 130857454854310)) (node (node (lf 14832345237) (lf 14630469637) (lf 14832345237) (lf 14832345237)) (lf 279256166205571098) (lf 8855378520966094717072) (lf 7315742797)) (node (node (lf 100617059377319) (lf 119858042454056) (lf 100617059377319) (lf 100617059377319)) (lf 7084410014100092207262) (lf 51133398278171) (lf 508967238280806448)) (node (node (lf 1417261) (lf 123159932829786) (lf 1417261) (lf 1417261)) (lf 4899528771) (lf 1144036915530023070) (lf 141304358887647))))) (node (node (node (node (node (lf 1204357) (lf 140754603065534) (lf 1204357) (lf 1204357)) (node (lf 4094042157) (lf 139652607492186) (lf 4094042157) (lf 4094042157)) (lf 5302181955) (lf 53332555735073)) (node (node (lf 1187977) (lf 3195187) (lf 1187977) (lf 1187977)) (lf 3959857203) (lf 6241787981) (lf 7584161895)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 103916399583387) (lf 6107603027) (lf 7584194637)) (node (node (lf 127005875298467) (lf 136350717116456) (lf 127005875298467) (lf 127005875298467)) (lf 35738356260913) (lf 423388398255423514) (lf 132507192107217))) (node (node (node (lf 1220741) (lf 1157564758855909568) (lf 1220741) (lf 1220741)) (lf 1433647) (lf 44535120437257) (lf 123709890896033)) (node (node (lf 954862087519248516) (lf 3342663) (lf 954862087519248516) (lf 954862087519248516)) (lf 12685058213) (lf 1695823) (lf 66528037642313)) (node (node (lf 1008894837821505680) (lf 13422878792) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 35738221977629) (lf 14564368581) (lf 62129856897103)) (node (node (lf 3837174995301750325256) (lf 13423263816) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 141300197728417) (lf 6241869901) (lf 8892402629997261095088))) (node (node (node (lf 368669) (lf 3195149) (lf 368669) (lf 368669)) (lf 12819226795) (lf 128107668971721) (lf 7181459523)) (node (node (lf 102814874558611) (lf 3211631) (lf 102814874558611) (lf 102814874558611)) (lf 4362543145) (lf 14966972619) (lf 1080992019110232232)) (node (node (lf 1351717) (lf 12483436602) (lf 1351717) (lf 1351717)) (lf 864795044787617948) (lf 8120967257) (lf 140203907735787)) (node (node (lf 6789194545579406164104) (lf 131953878499386) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5570650179) (lf 123709890928797) (lf 8121147495))) (node (node (node (lf 148439304618000) (lf 3178789) (lf 148439304618000) (lf 148439304618000)) (lf 91882494649641645491191824) (lf 129206509478091) (lf 61029808365639)) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (lf 1116998273120780456) (lf 101553901350691461298487312) (lf 130857723322570)) (node (node (lf 810742502000967812) (lf 16107315312) (lf 810742502000967812) (lf 810742502000967812)) (lf 106115691372703) (lf 136904298930389) (lf 9372026984762366017710)) (node (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 5704884293) (lf 123710025195727) (lf 884796)))) (node (node (node (node (lf 1335431) (lf 140203706269886) (lf 1335431) (lf 1335431)) (node (lf 7315365933) (lf 136354475212896) (lf 7315365933) (lf 7315365933)) (lf 113812943986883) (lf 436900846807679008)) (node (node (lf 10403094675) (lf 3277117) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 7315628109) (lf 66528037642343)) (node (node (lf 999903581619609754) (lf 16107217008) (lf 999903581619609754) (lf 999903581619609754)) (lf 855787295844155546) (lf 6107586627) (lf 132507057873101)) (node (node (lf 8486322021408760414342) (lf 105565196386356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 292768064666533920) (lf 122610245001371) (lf 141303419363505))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 3837319128084159954952) (lf 8302034753247350751392)) (node (node (lf 270345) (lf 3342667) (lf 270345) (lf 270345)) (lf 104465954168998) (lf 7449747535) (lf 136905372803303)) (node (node (lf 2617548835) (lf 15436144742) (lf 2617548835) (lf 2617548835)) (lf 4094074925) (lf 14295802005) (lf 69826438324327)) (node (node (lf 92919941079177) (lf 15436529766) (lf 92919941079177) (lf 92919941079177)) (lf 7121298999747529801888) (lf 53332555767837) (lf 974947))) (node (node (node (lf 1417361) (lf 3326221) (lf 1417361) (lf 1417361)) (lf 16040583343) (lf 8560226109437932765320) (lf 7315677253)) (node (node (lf 120407194820755) (lf 3252619) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719541) (lf 16040845519) (lf 61030211084363)) (node (node (lf 3557072931) (lf 13422960712) (lf 3557072931) (lf 3557072931)) (lf 35738356244527) (lf 991321) (lf 132507192058063)) (node (node (lf 8560118009301034123400) (lf 116561118134336) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624713411) (lf 1826911) (lf 974951))) (node (node (node (lf 1302663) (lf 3162407) (lf 1302663) (lf 1302663)) (lf 132503030849709) (lf 120410416439491) (lf 4353900032388126785574)) (node (node (lf 10537361557) (lf 12483338298) (lf 10537361557) (lf 10537361557)) (lf 34638710399019) (lf 132505178595529) (lf 130857655943338)) (node (node (lf 56628003282983) (lf 17046839422) (lf 56628003282983) (lf 56628003282983)) (lf 105015911309487) (lf 136354476007636) (lf 9372022478413690945710)) (node (node (lf 129205167055019) (lf 119860995244116) (lf 129205167055019) (lf 129205167055019)) (lf 117111747289283) (lf 140202833862815) (lf 7248511036)))) (node (node (node (node (lf 1597603) (lf 141304358904033) (lf 1597603) (lf 1597603)) (node (lf 15906218155) (lf 136354877866086) (lf 15906218155) (lf 15906218155)) (lf 927851487757353094) (lf 123710025212065)) (node (node (lf 5704491029) (lf 3309887) (lf 5704491029) (lf 5704491029)) (lf 33538930286629) (lf 15906480331) (lf 66527500754985)) (node (node (lf 53330676293661) (lf 17046741118) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 46734814781461) (lf 130307833036972)) (node (node (lf 26940786663461) (lf 123157382692916) (lf 26940786663461) (lf 26940786663461)) (lf 106115691389105) (lf 120960977551514) (lf 132507057856689))) (node (node (node (lf 9740205152083120300036) (lf 3227907) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 4228243495) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 396347555681828872) (lf 3178845) (lf 396347555681828872) (lf 396347555681828872)) (lf 12752183462) (lf 6375989319) (lf 136904835915945)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 106115557187757) (lf 778311) (lf 69826438324271)) (node (node (lf 128104984289447) (lf 17047142526) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 6241820701) (lf 811059))) (node (node (node (lf 1679493) (lf 3260687) (lf 1679493) (lf 1679493)) (lf 62125695688745) (lf 1663051) (lf 7315726373)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184567) (lf 62127843434569) (lf 495455339820105802)) (node (node (lf 3557138469) (lf 14630920282) (lf 3557138469) (lf 3557138469)) (lf 1432179870104240174) (lf 66526426865737) (lf 140203773485287)) (node (node (lf 58827831894059) (lf 128655746220096) (lf 58827831894059) (lf 58827831894059)) (lf 46734143692867) (lf 6510338127) (lf 17249018041))) (node (node (node (lf 1695903) (lf 3162411) (lf 1695903) (lf 1695903)) (lf 106114751766697) (lf 981897982156300482) (lf 128108608413863)) (node (node (lf 12684894365) (lf 13422862408) (lf 12684894365) (lf 12684894365)) (lf 34638576115739) (lf 132506252353741) (lf 893035)) (node (node (lf 96218610196643) (lf 105564391079976) (lf 96218610196643) (lf 96218610196643)) (lf 140200551866527) (lf 52233044189259) (lf 62129856716849)) (node (node (lf 1053944579064430763) (lf 131955623329876) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 954875284410613892) (lf 1008928926708908190) (lf 69826908110910)))) (node (node (node (node (lf 172037) (lf 141303956250817) (lf 172037) (lf 172037)) (node (lf 12684992677) (lf 139653681234026) (lf 12684992677) (lf 12684992677)) (lf 1646665) (lf 123710025113761)) (node (node (lf 117108525670547) (lf 3227973) (lf 117108525670547) (lf 117108525670547)) (lf 252230719546621972) (lf 14832738501) (lf 7584161833)) (node (node (lf 123705863954589) (lf 12080701492) (lf 123705863954589) (lf 123705863954589)) (lf 4094124085) (lf 396363501956268052) (lf 69826572574827)) (node (node (lf 26940786647049) (lf 136351522422836) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744817) (lf 6510321755) (lf 141303419314353))) (node (node (node (lf 368657) (lf 3178761) (lf 368657) (lf 368657)) (lf 11879702695) (lf 119311039013061) (lf 811043)) (node (node (lf 155037179543579) (lf 3162463) (lf 155037179543579) (lf 155037179543579)) (lf 66524816023605) (lf 14027448519) (lf 132506789159081)) (node (node (lf 11208532131) (lf 12080783412) (lf 11208532131) (lf 11208532131)) (lf 106115557138605) (lf 5973385289) (lf 110621361578709332567638062)) (node (node (lf 128105521160357) (lf 119859250413626) (lf 128105521160357) (lf 128105521160357)) (lf 5033730115) (lf 123709890977949) (lf 2039989))) (node (node (node (lf 918828892453732484) (lf 3195163) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 12175256455500821782594) (lf 57181181870116)) (node (node (lf 6241361947) (lf 1187973) (lf 6241361947) (lf 6241361947)) (lf 136902151184553) (lf 62128917192781) (lf 495454789460115498)) (node (node (lf 99517413531813) (lf 15436226662) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405487) (lf 6510288969) (lf 140203773485231)) (node (node (lf 10994736881380318609451) (lf 116561655005256) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 5704818755) (lf 8523604059) (lf 141303956185273))) (node (node (node (lf 139273) (lf 3178801) (lf 139273) (lf 139273)) (lf 7084346957107568115856) (lf 5167996997) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 14630821978) (lf 14832607389) (lf 14832607389)) (lf 270248416591036442) (lf 8855446076609906966672) (lf 7315742765)) (node (node (lf 127005338443943) (lf 123156577386536) (lf 127005338443943) (lf 127005338443943)) (lf 9371810785588751483038) (lf 423388948615282762) (lf 508967238012370992)) (node (node (lf 3020251173) (lf 126458467762266) (lf 3020251173) (lf 3020251173)) (lf 56629748359235) (lf 1843297) (lf 141304358887615))))))
set_option maxRecDepth 524288 in
private def p2474605 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x186c5be896311b601f45bd894f0aca254c282863b0dee196c32e87bb0fca1f9c1f3820b0266168c2db895700961644422845710622a3c36e887705e22e0611a81da96f7258c46d807d0c761bdc32d865d0fca1f9c1f283e307b2082c075895300961f04422893f105f20c40a7882e94fb258c0458a7d12d61ef43ec856b12a62d645bd4b798c761bdc5bc4a7d970229f25b9c71b0fe929f65be808d011218cc2e7896311b601f45c489530f82159449f894f0c761bdc3e4865b0cba1f941ec814f02ae2e344b785e912ae29f45b94b8d8116022452387f90fce252c5c5c34d062a0ed25c4cb7d011a022431985cf12c6022c028804f1706168c4ab85e912de1f243fa871b0e3e259c38b87a8970f101429c4b838dee1f925bec9630a76236c03e8051009a166c29289530b9a188c5be896b0a0a1f245c1863b0dee146c28e83e707be025c3dd865d0fda04cc1058a5c970b026428e4b8392c6023404586850fca1bc437a87ad12cd2e06342808b16b21a6c4b34b7d80a201345be4b7f86521fa25bec52512a6258c04587d90faa17345ac856b16f71bdc31d8967129e2de634e8b7787ca196a5bac0670e7a216446188ca96e7169c2d4804a96e307540ec85810afe02ec22e845914b92dbe46888a8868b0f3c24983f686870d1402c834296db0b545b5c181039d2da63a88b67830a19f25b2c2d5055d2d8e402880906da2a2a5b0c4a30e2d2d7e24f83f696a32d4434e869f12f12d763a887aa96b71d344af4b59809e014404687170f592d5e35289ec96ab0b045a9c035016d2d464f486a513092d3e5a789e50d4a26025a7c68b0d1a25e25a6c4c9097a1eaa5a5c36b101b1d544064b498ea613bc3d54b4786d220225a2c4130cf52d0e2e787f896831ac433e4b3d84fa0ec259bc54115d92c3e3d682430f452bc637b8908955f008c00e8695155d2b661178390959b05ac1594ab78e8e2a2246ccac71209010e59b891111d2010c16682c511c223945658181120a22563448ac690c7019c1ab885711922252021c8e9166e244455b8b3d11e2010c48a836915b62394010801f003a0a8c05b831502220ac415b82d502d623840d081a504a61aa458783b4808723c400f801d016e010c4728abf11da2c7c1ae82d5056e23840b586a315b1010e3e488f100862364010801d15b60b3c1a682b30ff21fdc582816b0bc6046c431883110a22b340338905045e06045784b3f8f9219043478a50967b008400f8b3d06520a8a59ecab715da23e43e088e4961f20644864af581a60242570c4ad161d2b363e28acd069a0adc158816b05a22b844704ad785b62bd245fc2db15ad216e46888be907b019c41e885a96770c7c17d4b3989c2183a59bcab70f7a2bb447c4b35869a0ac2599c0d30b312cc63e587390fe92cbe0698312965b0d741864b2b86d22b6a594c36905612c9e31c87ba964b1c94591c6390cd52c8631c866e963f0d741584b1d830219f258dc37306192ade2a78543156e244258cc76110092c5e0c08aca962b06dc1d84b13849601ea588c5db0c1e2c3e25787f490bb234442e4b0d821a0e02585c7f909761fda42fc8d310bd2c262ec87f8960f1c043438aa0960b1764581c7cd0ff12c0616b82b095ff1fd411d835695fb008400f829e95f70d343fc4af98a7212e43fa4af78e561fd257ac27d076d2bce2f384730b292bc60d088e095df0b641584aed8046007c5744aeb8c8219b2574c5050a3d2b9e16982b095cb0c643f44ae38e9a201a570c69715b12aa6011801f15512b7e1b18a4a95bb17543fc4adb859e0ac256cc021003a0692566c8d90ff21fdc25d8acc95af09f41dc4ad585b20aca569c4750b310ab616882ac95a316ec2c94acf8fee214c566c73b00cd2b2e16882b295931c943fb4ac78c72008c010865e958b167c3f44403880619aa561c34d056d2b0611b87f690e7233c4394abf8042007c143829e957b0b3c1594abb86d20ada55cc40b0a7212ec3354ab78f7a23e255ac3fb0a712ace010801d0351229646788a4956319043dd4aaf880a10aa556c7cf0a161774555c40b0a712aa6283851e954f0b4c1594aa5850e0c7c14d4aa387ca197a550c6390cb92a7e28387ba953b22a4468889a951713345454a9b8ec6133403d4a9983e21bba54bc63b0de61b6254ac17b0d6e1a02549c7450ddd2a463e287f6951f18ec37b86d6951b1bdc5234a8b849e01ea544c81110091b7e31d86de950f1c745044a85892e165a541c099132d28f651e80049503034c2c94a7f87be196a53eca63108929ee25186e694f30ddc18648339066001253bc099053929b60b58a6c94eb0dd41894a738dd21bbc111849700bd29c6125814494df1d7c3744a6d856e26b2535c85314d3012c533c835108d299638e866c94c720c4417c82f0009298623a86ec94bf026c52ec005009620bc52dc8d11089296634d865c94a7294c4284a57842e0c2a52ac8a914a723444584a51880a19aa527c473149b17c42c84a4b866a0c32524c701148f0ca43f34a4587ca278a521c7cf0cd529062078a3f88de0f4a51ec0671066234c4294a3b90a6019a51cc3cf0dcd28de0c08680946b2664347899c94670afc4d24a31934a0b244b94a2f93e61a3c4fb4a2d8a8e152c4f14a2b934a0afc4c54a299452285c3438a2094531a2434d8a14944f289c2a0854713e1289e4fc853d141d) (ReplayFast.packedGroup 6 0x2fd265ec7f719770d444d24cb98f9a26da65bc7cd143132d62e88994996716cc3f480e30c1532c61b88a8a995f12ac29c4cad87460e541574cab89c21c743488ca98dea1de2653c53d17d532963e386890cdd328e4e2831913ad328624e84fa993f18e45bb4b13805e2c4a64ec75519370dd44034c9984e61d543d54c9786f6202264ac2871345324e49a807a992318e431d8a12990b0f3c23c4c578b36315c6424c8d901e20141b1882c98af257c646896f176e166c3a6880f100a20644a58ae518ad32364af8bf312d60bdc2cd8c8d12b616ec4a985050a82146c1f2894f0fca1c044b38c8f8d621722646cbf312d61f2403e88db0b36151c2ec87e90fca18243058ba7160a038c10787010dee1c2c570823b108b012c39e8845118b23444624c8b850e0a6a644c7cf0a71321e30580a917ad320e18f87ec98f309843c04c4d811a021c1fd8405189931d6343865a987330e44b74bf7806a10b25f9cc7512be1f3c5db808d010e0134028859b0f7a17345f9896f18f2188c3e9881d12ce1a1c59283fb080a2fda63cc7bf127e1ef44a9808d011218d429d8b9097e71ef44a98505011a02244098bf30c6931d6026805118ea31e263fc187056d31d663f82f7011a021c46f80510b7631d44a7856b08a6115420883f698eb31d417b8c7f011a022c027891b00da01442cd841f19061d14642cc3712cd320e33d841708ea1b9c38c881d0f5531fe17b859b0d6a253c63f895b0b76254c2828c818a7e2fc263fc051009a17fc63c4c7d8eae201263dc0350a6e10b263ac8a9009a014463d8c75103a31e263dcbb7011a022402680510c6a31e63de85cc98ef1ef44a94c7592c6259c37a8c738b361f92638c6390d1a3072637c08d01161bc43d487450dee258a636c63918d71c045bb4c698de2319e38d86e898cb04643084c6382aa0a7a62ac119071d30462a28c108b93023404586f10dee1e9c3a2896285ef2edc0468c550112013402885c90c6a255c2cd8c5f186e259c40b896f0fca1fa4378831505ed318601a81a498bf1f243e6896b102625ba606c54f0a712e1e1a6835118191b562858b8685ef177c28586d50b021fe405c834d05ee303262ec3510fed316e3798c5298b31c943fa4c579746251a62ac04d00a214942e54c538c76197242ac85500cd2d6e34287ab0d2a2d6a5cbc2cd172e24ea628c6f50fc9313e00a80d317b13136226894e98971c0432d4c399286301640a808b01120da416b83b6976f30e4602894b176e312a623cc471275312e49f8c4b180a252c61c859b1892251c1b1808b0112185460483b4989730e42cd806d00d217dc2c58943127e31244a38c091635312618f87e8988f2db44af4c05980a166c5bf8c458f8224fa621c7bd12d531061b98806987f258c3a387a8987b1ac461dc63912bd30e6602806d00d217ec2dd85fc986f1c043f24c358eda1b9a619c6f10fc930c618c8946985f0d744a34c2d8e3a30ae320866a985313842ae8608984f0fec5f44c258712182a611c56117f130860aa8aa0983f0f542264c1d82aa197a60dc6af0f553066378865a982f15545fc4c1581320a7a609c551182313843044c0f82aa0a6a605c55b17091b562bf87bb0fea115c36a871b0dce258a602c5cf0b3601b40348c0b12de17f43e6858b180a252c3fc87e9069a0d4418a8c0d861a251a605c051009a17342f485ca980f1f3c2828b86980b301c4a98c0512d6166c2a0808b01122f5c4a18099127e0b3c1dc8c09862a1fa2603c051009a18542e64c0592a6166c3df893f1807150c5c84c0186522ffe0aa82a297fb09840d34bfb8f7e24fa5fcc1190c152fde229894e97eb09843bd4bf38a76023404488130ad618cc4a7859b17e30f9428d4bef8e361e9a5f6c3e517d7141428d4be98e3619aa5f3c08b010e0b645b54be58e3e1fd25f1c5cf17c31c6c402485185ae250a418c83110a2019a5efc04b08be2dbc4224b978116021c15c8b9697bb061c3414bdb830e1a0259cc11916712f6623c859897af141428e4bd588f2165a5e9c72f0cd52f4638f8bcf8f9a2e9a5e6c4e10f012f2e04580870302071a5e4c72f0cd92f1e16783b8978b0f8c32d4bc387b20ff42154bc18a1a298a5dfc6f70fd92ef637b87e69777142452e46f98c761be41f3865a9773025c52e4bb79656250a535c63b0de61a6c32d4a5b94d6019a437c04b14b621ba5dac08d01160144027874d0e2e1e9a5d9c20b040a0e4a5d8c4e10ef12ebe04a829c975b02645744835880a19ba419c83510652eae1b982b697530afc143831705352e9e2ec87f4974b14142ec853897470dcc4a14ba181320a8a5cfc181056d2e76422804a97370ae453b4b8f92760b544a14a7d92de1c7c4b348a992c6236c045808700fa01ac0278a7d12b62e3c4a987bd0f8225ac49f863b0dee1f943f3859f0b6216cc18a832f06520c7c025894b128e2114418885111522e6c18581d303ea1b7436c8143028212d422f83bf0cb61a1435181cb12752e6e03e834d06c625bc54887370e6a019a5ccc36307692e5e0e7818112852e561b48b9383022d925c8c50517092e3e4b186f714fa2e364ad8b898b5a1f925bec6b9059a24ea5bdc6a116ed29f65bd868514fa1f544b587c90c362df44b1808d0116014402787170d36259c40b87a712de1c6c54787f508ae177c2c8895696f729f43ea896b0f92)) (q (ReplayFast.packedGroup 6 0x21ec0ee4da1810a02043074d9f8cda36760b7816d1479255e4ab8011001a003c4554d9b8a8615244f84d99800a22826cbc2870f75217e42f80bc9b2b1f344d04d938f9a27ea453c6390c7e12c42068005114d36462d58d8f87ce146a456c8371159217e42f8a3a9b1b28ec44484609b17362c16482bf12e1362e4bb82c3131d24b618b892c9b1336242ec85df13f9362650885d1140d35666ac89a29b0f078c3754d85941e167c5024d838982132c2294d8186320e326bfc9770d3e27626bec1f1198d35ee26f84d914b510fe21f84430f4d35e616689729aef1bdc4d84d75859a00d40d44d739422167c5034d718d4626226b7c107024d35b6124824d028935ae0c286829ad307c468686e89acf34343734d6580f2131c377892703e5358e358867a9ac3132c26383d28a0313042804d5f899610725e4c6410f962f226aeca0b0b3e28026adc7cb135d356665d87f89a9b35346abc6f7143d35564d98d5397ca26c26a8c71d0dad353e08580d49a9b351450f4d4b9922352637b865a9a8f234c6a2c63b0cb5350e38086f7143517e6267876d00ea17ea2fac5f900ee17d26a0c07300de17ea69fc7890f261b9a516ca2d141e157c4f54d3d87e2113269dc3ed089934b62a78d2c950f2a1c5054d39858e25ca497cbb70b8224ba69bc281043a34d610886e89a67151c47f4d31879e0fbc4994d2f8cfa1a0c21d86ca9a5b15245074ce5804e00ac2984b25932e151c4cf493780b6035249ac031005e1a0a499c6e7124e1c620b0c14102c124c60aa8aa4925f16242e1892700bd24b6143892b8576303a494c47507a5249e37382170ddd249608c82c70725058610981609247054c55049218a7e301a48fc687164900664878018923b23ec490491b91e6247a48cc8eb123923fe481891a91bf244c48c48d5922e2352469c90b11a5234647b88d0919f239c46748c9920e2322461c8e3118522e647788b8915723fc455407b91be01ea44cc8df1131224646e8890805b0094016488d8036223246bc02919c900e601280388077009401d403780fe00da03dc8d700f50046008807a801f003c03d400d801a01ea00cc933003124864948018923f249400c491d9242006248dc92d0031246649a801891ab24dc00c48d392620062468c9270031233e48f8018919324bc00c48c3923a006245cc923003122ae49580189133246c00c489192320062038c071003101be0378018806300c400c402f805e0062016c02d0031223646a801880e701cc00c404b9132012a002c899000921b644c886c80cf230c033484b9192212a41dc8c9107520e6464883890af233c42b4837919e20da434c8cf10d1210e4678842910b234c442488b91a622e2444c8d3115521e6469887890b3234442c488791a2224243bc8d110ed0a36445828c910b221c1464859910a0a3242bc8890519213e446828c80cf2164033484b90ae019a025c84f00952126424804a9077212c02540059076001241cc839000920de41b8004953f18ec54f4c9f8d16327a588c7c516212ae63e78ab895931f145644cd78f8a335a636c69118d92d8e0188b62994b18e46524b258f962c925acc08b16b12cfe38e8b3e99871a1c6614cb1806232c2610c68d184134ae40c8b4a955f152c5574a9b80622a6a133c08304cd0996041826484d3020c134411b8102046a131c08304c50566010815887d3008c1f444e3810a138a273c08509cd139604284e489d302142744037803a00da672c21319c932860468ca097cf1adc5f34b5f80562d7a280c08d0a011076018841c882f00c420b44198062106220dc03108350fd601583f48a07023428144fb811a13ea27fc08d09fd13f604684fc8147009c05140a5804e0292140c08b050109fe045827e850b022c142412581120492094c089025100e6016803882570224095403b805a00ea093c089024d2a2e0188a8a832300bc0c8418b805e062a053c027014d0a0e045828282d300a40b4418f805e063a0c9c02f03250636017818c87ef00ac1fb43f380560fca1fcc02b07f1059e014816682c700a40b14165805205920b0c02902c1334e0448cd2990b124c642434580560d12694c119057a0e3a693c0ff0b9a349602e834a9a4711cc2c84d2188e61bb268fc5710c59347623986e69a37133c26087aa9a331e9426187ac9a2f11cc3ac86e69a2b11cc2684d138dc6165a680c0d10619214e2ef89ee908f341439a806710a6234c4238d010dfe1bf40254d1183c20942687c10b06193436387871100bd342e0f4830a9a13119c3734c2b880a30aa683c1110c2134162d98d0386621fa2680c7e70fca0cc419785b1009533fe04a8331053933f6074829c909b012c461884c99f7177c67cc50b0a7133de37a87e699eb167c4f74cf38c561eb2678c7a5093a1eaa677c107076d33b62cf8c5099d7098c533c04b14ce2202674c04b07d2212444fc8cf113d2276469889c99cf33344d44ce58282059a671c143061533862cf87e499bf1d5c4074cdd89e618ba66dc72f0fe933662728a5394a6019a66bc5d50fe933560f8830a99a30fec6684cd3820603b40934cd189a61132667c3150fcd333616a8b1e9997142c4f74cc9904613e43d54cc786260c2c0788a728e2b0cd41d747138e26017438a48a391a2228a662c65d0cc618f41f44cc38c721f2c392866c998306041574cbf8d3e) (ReplayFast.packedGroup 6 0x3afc7628b9d0b621c1c3f24ec58b663b0e19187e89d07151474184db14b53ae644f884890573aa44d08a6707b63ae44154ec19966136c5ce4ebf86423af638487e69d731fe41a68b011315299e75489a1132e0f6c41488250bb2299a75ac22f0472069a533c7f9132e17644cf899712e2299c472893d0aba32cc26d87f51cd23ae2533c9711d6a1fd44cf82cd13220e144cf8997127a23942b08cb31cbe16c453387391d7339946d64a6791ca24f42b08cb31cbe16c438d83550ee226643588ebd16223ae433e816b015e06941028a669d7b0d5441e8dad119a0c8439e8ebb8dfe1f9a75cc5610e362c4433e816b1d6f02bc0d34eb592e21a8c4cf4eb39baa263a758c64502da19b2757c3cf1d5b124c1f94eab913a29a40a98cc49d5338d472ac98905823952753c40508513a9642188489d47055460a4ea189be12343bc4e9f8a0e146a74dc3fd1d293a1e08b80e90c1538ee31c8a189c6b3a1c71d8e3513e138ee71d8e871c5225ea74bc5051569393613187809c7739341ed8e871d2e1fe471482c11d36341447c8e3a9d2f0d4474b8e29139d3a761608a769d2f207c2ec8e969d37254474cc5ad0aaa398274bcd05063e31243f385b10b5a23e44a889f70e122bdc6d64e958a1a14e2749c25d0e121dea748c0851af53a3e18f8c491a0a1f9c2d8870d17393a3628587ba9d17141429c4e899a9e165a743c7bd1c9939fe73f85909c9b39344c382c11262261a726ce4d12fe395e16189309c9b0b144988e570aea39345824e858a8a3a0e2708c1101ca183a740c035085539fe08585969cfb183c243860a9cd31ab401a8e689cf706243414e7981de39de04780a299fb0a1c67e4e758c7e18f42478a5c9ce739bc739848714d133f618e8cfc9ce71fcc73787791ce3123c5344baf850e0c745d74e61810a02043084b0983a61ba21edcb0913420f6c4c98e610f7a265c4ca85d5133e167c49e88e50fd20c8c2b08e5e84070c843f3820305f136be3968dae9cdf0d5451d4e6d89aa10042164e6b85ae262a730cb0913420f6c4c987bd1cc139a657084b90859399e38689229cc32c244cf82eb13420f6c4c9893d11ca265c2b085d90ff232cc4c5835506a2263c72f859b0b62398451d8a691ccb0c84731c70d0fcd39864d087f50e361fe41a68997094e2c4459887350e5604444cc899b133a398418a87e70de21ba410a834901e2164c2fd807518fe07ca730c93f11ce0ed413a827b1cba31fc0f986e91526343423a80c500de027c0804e5f8ff20d543f487e50c123814190848914b5396e24884fa98ab0c6462a43db932e25c41ed899f1cb638743fc4e5d927e0034008800f119d396e1a8898f13160b5c1aa834d0b5a24f447287e90fca0c541908323076604442aa870b14d228ec2ed860a87b7265c2d685530fd21f945728e05062a0c84191898f07b62c126cfce0b07ca1c2c0a58bbb0a350f6e37885530b5a24f447282eb069a0d5451d8a6907b61c1c37e8489091a26744cd86090c22146c3f981110f6a384c1da812d04f609d40f986e90e8a266434b8d9e96132c2472d82c11cb933d62d68cf49cbb2c244988e5b92fe395e72b897c9cb336243fc457985f615e43fc4e578b3e3122584cb0913120b045848e5592622622729c5d7147538de31c868d0cbd2c265848e4b12fd22ee2dc883b11752c2671b8b089ca3003c4614e4f801e237a71dc5db189216c418d8a691c7628ea71bce371c9625ec72787bd130d136e2d884da9c9f15d41628e4d91c224e41aa8287063e312468287e7191616c410685d910762e743fa886110ee211c05f82ff029e0772725c2c11261392613d87ac9c8f1cbc50b4e458f7a2542721cae10c19390637481d31bd538fe645831b1c7b052452e4e3b8fee0a1c18f823505f138e604d82a09c6f38a471ac97f1c670b04718c287063e29da57cc5e315f138be2f18b309c5b14f45c84e2b8e162972714c5ad189138162ed8e049c4f2e74712c3df14c5388e1f38a5a9c4318ec4cd4e1f93361c7c4ce4e1d8bb2265a2d5c553106228ec2d58e1b1c26147270dc097173a0f6c4194e19897214e270bc63f0c7a20ca70aca0d0e3e282a709c509106538460a181f29c1f0f9428f4e0d80fe020c0d44e0b87ca1a9428d87b515453826117823903450f0e1e187ba9c0f02e417d43db8a120f6c28d4e0595c21822701c3e50cc5380639289d49bff275c38f89d89bfb0f942914dfb8ef61de412b8d7a9bf3079c3744df7857a25da6fac09b053937ce31e88369be3041c1da4def802200340174ded806a069a6f5c0bf05fd37a643c8a3a9bcf00d42174de58e06137c3bc4de382d60ada6e9c1550c72308439d8dd29bc305546454ddf82aa198a6eec4c71909376e3a2867a8b5716bc2d58a6886370a1c18d4dd9853e145e3da85170cbd375e2848a629bab0d443fc4dd38cbe28ec2468a688847257452d4421884610843044dd18c8e373e28787ba89b7136c3044dcd82220ed26e5c26107190c6e18d8dc982a20a6a6e3c1a9034e04bc0ba4dc5943613844f34dc396de2e725c2c53d170937065b882f89b7f36ec4f88dbd8a7e278a6ddc53d0a8a277a6dcc25514b536de2028c889b6b098415d838c9b67133420b4db1862e34a26d7c2570efd36b61aa8a5a9b570d445824a6794ce099a6d4c549132d369e3788c209b4b1a1432e4da3906e))) (q (q (ReplayFast.packedGroup 6 0x40f638588baa03723ac1bd837900f614843ae88051492205c4874f978bbe1fe259ac00b000e00243e088cf11e6240c08c8af311d60ca459a838e95e7002c004800715e624743de88df0f823e5a7cac0091f2a406a634c5ad17d52bce0048007001631a448987bf119e2bcc15e88f295e740f40048007001631a448987bf119e23ac029835d06ca0d9c47780d500f60c7c6248bbd0b3616b42d188d312062bcc45550458e921b9a821c8eb004a00a478cc6b71e3140f681e88eaa0830da4660503f862a40de2d687e898d30ae44758055004e00940058009000e00a481b890f207e232434486390f8e0b2c48d82cd058a238c473827d1ef20aa40e386bf062a0cd40b5817d11ee2ef40f9866d18d22dea81fc2b911d60094014903f11e60b2447186b30302073281fc2b9059a238c3598f78a07b0ae4158503b856623aa81cc18119820a0c0e350378572009c01482c5206b239c15483151ded40ce23987e90fce166c37890318b2240be26786e6a05b1d742f8880e85070904141502b901e1e2440450298b5a2e12813c373101d40963788a46a0470de41bd807aa043049431a501f8496063280ec2b111d5406e126818ca033062415b50178a1a28f280ac18d056d403e40c900ea027378c3365011824218ba807c369100d402611b9008a01b237400d8a5ca01704e4097829a90df21bc0b9500984560e32803c4ab09cd401608c8c232007184425684e49ef7163c37545218bda3dea05ac8dd003619bc33684b9147629a41f38e370cb6052c2478e130a3602d429050018b461fa27ffc5070b4614727fec6690a713fee13084e10efd37261928dc89ff30c9414d820507193fde3a3882c9feb16b45bf4ff383de0c4a7cac7611f293fc612286e89fdf093c1c04a7583de29d27f6c5a316fd3fae194838c9fd307d41884e3d82a238f26fac3271be93f9e40b88049fcb178c20085389fc71c7c3fb4e7591ba006c5f586631cea197a7f0c4051b6e10a42e784d30c593f7e4198f1a9fbb0d2c1864fdb865229da7ecc7010fdd37f62ac8dfc9faf002c00480070d761ad47b34fd5903e1aec3f04fd38d7a3de27e8c71f152d3f3e0c5867c9f9b062c3414fcb80160024003890b0dee351a7e4c3151f8f166c3f44fc58e6a20c27e1cae109c53f0626286829f7f1c2c6ef8fbd89161f927ddc32f1d7939362438e4c9f730f8c24384289f6f15ac47b8fb587ca3d127d9c5b50fc93ec625a8faf877e117a447c3990c610cce41d888f06653eb62f985909f5703442c94fa9866a0c2a7d3c24305013e961628a769f4712142438bea9f433e7c1c780e501c22f5a7cfc0eb01ce2f5a7cec5e315ed046e08d80b69f3709c41284f998bd220227cbc2c5119d3e563b1807a9f270c7c3f34f9182fa0d9415a4f8f88e601ea7c6c1ef0dd13e0e7c187e49f171ed446e801b0b6a16dc289865b0cbe1c340a58bba9f13144c3dd4f879bbe05547c2c519053d314e3518c529f071eec327851a822b139408a86109f0332cc52d4f7f86d22b8a629c15518a531a663488d29ef300940148f789efb1a8c0aa865c9ef717bc03d4f7984fa07427bbcdd710ce05627bac67d047e09fa7b9c63d0c7e298a7b8c055004a00a40e681d1047e0a0a7b7c00b0012001c35786bd1edb232463888c29ecf3d9c00c4f6b8c7a3da631f8a5c9ecf3c7c4644a43880a19045214f658d6a105a7b1c363102a20227b0c70d0476296a7afcd9d0cdd3d7608485989eb7173c4044f598e0200627abc00b0012001c35e8c0f1185389e1f38e269eab131c2cb4f5382120df230ec12b024a1874082880894871c745214f518e1a0cac3f74f4f82ae314a7a6c05b00b21c5a7a5c6bb08a93d26204840b14793d1e06585969e8b14142a1882a9e8713e42294f41879a107279fc4f90c6d3cf6186821506253cee081862e846308c409b81da9e730984354877e9e6f1a7c6a24eab89c63aac4594f35865a044c1c94ed58fce1f94196832b090e3b52799c65d1e631edc14d4f2f820e0492796c37306153cae23f83e89e53256c007800d11fd3c9e2c9859901fe125402f4e63865e398a792c63f05121eea78fc6390d0e1f2c3928f1f0cd53c8e16982ae9e3f1c943e587f5096e10143fb8f1f0d0e18e43808edd0ef220c4458865b096e12142ec84e29e4329a478d4f1f846e330a78ec31f05393c6e25b8a3a9e33060416c81cc94cb19045324f178bc22cc278ac7450cf93c4e2cd8c489e230b046074f0f810a01fc217894c9e1b17843fa4f0b89ee18da784c55b17213c1e28385809e0b158c6f34f0384f61ea2780c17504ce068a77dce4b1df53bfe5858a3a83ff04c40ff81dc9dfb02b41504efb930a3be618f8ef78e021f9a77ac7010f013bce38087789bc30b0c6f04ef18b6e16d46d64eef8b4e16a46d64eed857a29da775c50512f53ba621983cd07e53b9e34f8ee09dcb0f4426284169dc714143dd4ee182aa316a76fc7f517ca1c945094edd810a020c3bf4edb86aa3b6639687f69c1b05547064bb79db202240468bb70c6d3b66044808d0c693b5e0d481a50456099a76ac4e31da7012c45a4e398b42297218ec287063a38e2768c3e70e06377a767c63b0de6196a766c2c30576276a415c0990a3d0f6e1ed8ea91342265c533882b0bb2207c7594ecb8a8a1014764c66b0f6a14e2415cea91342265c2ec882a9d8f) (ReplayFast.packedGroup 6 0x238c02b868517d6166c282851f00a623ac02a8027005215c481d809911ce0aa419a83151f961f9c3788701121e208c7f08907031219d47abc1f30dd13a8e013800b0012001c01485ad207e37f41548099119d382e1268ff0966b0ecc1d7879f104923be0058009000e238c46f87c90f82233c2888af300a623ac46e801b163e0ac4477834d06d22ebc48b8f97160a398c18f87e9207a3e4a471c05715e623dc005800700121efc46787bd11f602641f286851ede006448f88e3208631b4464491f82aa318c3db8aa280af23dc02b8913000e002400580530f7e233c48f88c315e623ac533c9310505247e0058009000e410c7e988c900321ef463688fa80af23dc475802500160024003802900ae4132212c4051949015e47b86a100a62374013800b0012006c003802900ae109447382a9066a1f0418a88fb1d461fa42db87e7177a0f94378870d11a62e7448f88c91c6e052c01a901b14c5247e475805500121d1433e86e9031207ca212c8f700ae2bcc3508053001600240038155123e1094550865d120e18ec59a88d2884b055414786f1203a001c005800911ee065435088eb166a23243e38a67055e05ac65284250349299e3e888eb06ba0d941b3836911de01ec5338749104640e259ac8f70e8a19f40b58c60959b039c52e491f82aa002c00480071bbe197c71b86f10c76241c46987451bb619f41fd816b0852068c26982530f4d015e0058009000e006438080568c530f6431e865e8a43006c1a3c28914c5015e0058009000e1a8400c8af300ae24743e088cf02aa237400d86630cba0f641f187b705360a7c0738347173a081c0d484270f010d1e0aa865d0c7e006c5314283963e22e202bc6a1004e00a41f287011bbe239c66782a880a7009c0058009000e00a4290801900a623dc59a903480a723cc0058009000e3d5c46f82830a423dc446188eb00a6245c02b83fb159a241c1588413068d015e0058009000e0064130869b0056009402b844f08a2134c3c08f390de21bcc38d88d3123e0d1c27f8629100d247e4758055001201e426084bd101e1bac1b981f280a723cc0058009000e3d5c46f82830a4200647b888c300a600ac012844f09a63ce438d87250cf6241a029c00b0012001c290801911d60fec48f890708260ac470580528a43148447582b100a723bc4798009000e002c02988cf062e0a0c7ab88df15e60094014834d1bc2238c0e8902384a60e321a3d02311d5014e02a8053004e00a41a382a89c1723ac1b8836f00f52cd6141800b0012001c7ab88df166a23ec4798af311d600940148e0a8a4314840048007001600a401382a9119e0a0c7ab88df166a23ec4798af311d6009482588f71c171a84705904d91c607340c088c9080a2b32825cb35001600240038f5711be0a0c475904b07f62b3448382b105660624209837100f5412e0158025089e114427c856e959b23ac5668ca4a0930dcc15850478056009400584f9089e1e8c2668745083940e627887a28a430c5429087e7203b1bdc48545218016001c00483150a4223441418b3511f623ac01580250fce1bc43f485ad0b46240c45584f92066113c20e87450dd20c0c15845218ee20a0c0058009000e3d5c46f8b3511f6237400d86a107ca3a8c3f3870d0fd216b42db890300961f2429088b5122e3e2c21483fb1bb610144644f8b95c2139a141c00b0012001c7ab88df166a23ec47988dd00aa014c013801b00521a1414188e705520c541a38bbd11a63a8c7c587e70fd21bc4380870d0b5a16dc4878903173a1f242908917203a23dc7b98aa2a03b1a1446e800b0012006c00386bf0d62232431c901d0dd21c6c548866b0fea0d4c790501d91d6002418181ef031a0aba290c8170a413e2e0058009000e3d5c46f8029004e0a0c47382a9062a014c02a834705d62cd447d901d11a21a1475188dd0016002400d80070fce1fa4380870d0ca219642db890f173a1afc3e48fb711863e2c28f501d862a3a8c17588dd00360f943f386510fd216dc3e4870d173a2ba47dbc5150f7604cc42c4ea38e1616d43f7428395e6002c00480070d0a2cd447d88f30506243c75188e30d7e1acc47b88c907ca18e432d8aa3041a053c04c8fb6a0370ffc2154fb791ba006c28f85230f72375c2478df517393a8e34288dd0016002400d800702aa382c46886b1119238dc1f383df1d460a2441b809905460c9419388489c17055446e801b07ca2a8c7058ddf0f6e18fc31e848f1bea372452e428395e6002c00480070d0a23cc14188c302aa09840d1816b20750a0e5798b3511f64074005800700121dc47db88c911e623ac02a802500520a0c0e3816b1986245c1b988ef050e0c5c53b4fb791d60154012802920713d5e80d89030012001c00587bf119e23cc7ab881d208d3d5e57988f3166a23ec80d89031eae245c0058009000e3edc468856b1fae1f827dbc8f3166a23ec80d89030012001c00587bf119e3edc824482b8f7220aa824c3e50012001c00587bf119e1f845248f6f121d3d5e004800700161efc46783291026148447782871f6e1f847ab904794920062290c8eb06e6201c1578809049a148280dc009000e002c3df88cf166a23ec7fa88f2966b1ef459a85ff0016001c00488df0f82233c28888f315e6237400d87c906522ef4469901d069a0e3c089901b122e2dfc5238f971cc6)) (q (ReplayFast.packedGroup 6 0x197432f848d078220fe53488491102227c1f480351aea0694115870104cd1dd60058009000e246c579800b0012001c01388eb05ae237c16a88c30d460554012890711ba006c49888b906ba1dd432e863f0c7a3efc52e4775800e002c004893111720c5437887e30e021bdc48788d3061a0c2c3a280b903de1b9c22b8585115603447c74325862a002c0048007004e23ac48d82d711be0b5446186a302aa009448388dd00361edc3dc82870cba197c45c848d06ba1f8c38086f70662243c469830d06162e743a280b903de148431483bf11a216146b188ab0826034403d4053804e2bcc475800b0012001c04c805312360b5c16a88df11861a8c0aa829f05461edc3dc865d05071f8c28e405381322bcc015805281671a9448f405381322bcc029815511ba006c14f82a30f720c9c28f83e70505014e579809900a60a7c6fa814f15d20f9c1ef900c80a7026446e801b0f72147c1f383e507be148441f8b9d006e044c05b402595e6014c4798009000e002c475802701660b4446782d911be009447d809900561a2431c88dd0036141455c851f07ce0f7c192814f201a0c9c7d08113072620cc1168a3a864b00ac55082a30eea0a7a015c32502ae0a8a012ca671206002c004800711d6009c05982d1119e014c47983291a520d34668800b000e002401388eb0166014c479811905b2237c3e386890c7200ac01282b702d606e4652866d07f61c6c22784d30c1e173c2ec880f122d334647b805311e60024003800b11d6009c05982d1119e299c48182d911be0ca4694834d080a378c6524a678016002400388eb004e02cc16c88df0f8e1a2416888cf032a014c479863915e6237400d8a6719ca159447b8405194a19ac11c8329201605cc43888751066143455c806694cf166c5bf40b589a6341a059c7cf0016002400388c300a623cc01580250166240c05a85110a0a299c2b781191d02234470d853919a2183a70dc00b000e002446180b514ce237c74088d10a2202cc2b789030cca00ac01285cf0bb2174448b8f7107f6113422886c50f3a1e2c4024a67816a002c00480071186014c479802715e6299c47540b580160024003891d0f7a001c0058009123a014c75180268167014c013800b0012001c71188ab016624743de8ea28167142c3e7800b0012001c461868d00a623cc31c802715e623ac46e801b1ede05540a9814b11ce0b4c46f8ab9016a3294336840901662f5c2d28e3881671a3446e801b1e92095411d81a701660e4205ac14b02a6237400d816f033228ec41880b5012e386c2d08a6894cf0b4c5334f6f8016002400388c31c6e0f7c1f3868d0c72142c3e7805311e62bcc46e801b15723dbc3368e751ece38245eb8a3b0b4a29a27b7c50b0016002400388c30d1a18e455c88dd003636727b3c0ab0349388e02980271ece23ec28285750f9e002c004800711861a3402988f30c72009c57988eb1ede0b4c46f8ab91ee23e1c3368fd31ef2052c0d281a30156388c2db8bd69fa71c6c39d8729122e243c7cac5e91fcd39d612d81530345388e46e801b04b609540cf8e231ce93e1e7b8800b0012001c461816f02da3de646e801b1e913dc6282800b0012001c461868d0c722ae43e788dd00363294335816f1b3a28ec1ef83cb1112196c24186cf08c502d6282851f07be1f3c346863911ba006c05b81131b3a06940d3815304aa02d27b7c00b000e0024461805311e62bcc533c8cf0132299a740c68d080a0f947404f678b7633942b38ea38f820ba2705c00b0012001c2d68b298f822472533c155184238dc151829f041e1dd6193877492270cb4471c5a90fd11dd646e801b091a0a0e1ef85211739014e0058009000e009c47582d711be1f1c31c82cf119e2bcc16a88c31efa05543448053122e1dd414188aa8eeb23ac1b4800b0012001c3ba85f3101220647ac477591d60da40058009000e230c31c82b702d63e5433681a3100e1dd440c890e850723ac1b4850b1e4a0a0c47583690b9e1744404881b12050a0e33288eb11ba002400d85391e920adc113818c80a7009c47582d7070a0b3c16a8af31c5e002c004800711be1f1c31c88cf11861a2446e80531cc60a0c3368a9102de218a141c8dd02aa006c6e980578662025415140538016002400388c31c96233a013c05311d6009c5948916804f015c029800b0012001c01388e30d7e1ae47b340299e3e0062013c05315e623ac0058009000e230c01389130f7e299c46740278016002400388c30506006434f870100ae107c57988dd004e006c0148c370fce0c5407582a9119e398c7df8f7d1bbe012c3db863d11423e1c1f442838016002400388c300ae014c1c28af311d61dc41418fd70d62237c46486391c16233c4988f7d11721bc41ae82af02d60634751824d047e240c41184f90f51382e02988eb004e002c004800700520aa43e0831511f61fa43f38bbd0b461bc446988ab206623bc157836506ce01ea477ce0b03190a0e02988eb0016002400388ef05053a8e35188dd003605547df8e631a0a068c426888304ce08bc1168a90998716b460148ef80ae014c57980270016002400380291262239c15487c1062a23ec5de87e7207e234c37889031046411a471c8eb004a002c0048007005207347bc818102d6006466188c880af23dc47788fb00ae3a8c481405791de23ec47b83e50012) (q (ReplayFast.packedGroup 6 0x41ee3448639029605b432f8ca507aa31325c3d079051e252c3f8808d011201a4027804d00da0ca45238b7f177a0d2c378859b12c618bc2e785fd0fea1fe438d8b870b1e1b9a83cc8231e3e259a38ac08b01121c5283bc35d20ee03bc525507780b20d7416782a9055e0c2c186814301da058c0d583aea0eb0c644d1507384fa1e92838c6f30dad41be2ab8bf09d5b28e4756501f8566407c158506d8f961fda835c015014941a60f886eca0cf0cec19e805ea0cb1f242ec87f50a7212e42064a718dc208845388cc6a0c70dd43af880ea0c307bc185824f0dd13b661168ed8a0bf1f943f4870706462e727afcec90a721ce43da850d1ebd417601c844ea0b70b74601898aa0b3093c1c180770ed5415e2a68db6a0ab128c07f805e8a1f143c41b50538afe3c1c3fc84b501b608ec42588551476218441b8e17017a414614587ba90bf161c2bf80df10bd413e27c85650c594136359904b82fe19f25e2c70b1789411e18f832f20870d5c4438b9c89ab136c304860b09aa038c52d503f86da201c40485f30bde26ac4d687cf0b3e26bc3ab874d136231444d9503d86da202281dc763206b0dac40350339286003c0068011123140763f486038c060e3a114c7f7161608bc51d42038fd2080c3f382f916160e342478a69045228ea80dc6b30e31403627c88230c6d401e01180210cc53f8633e8fe10cf53fc620880309fc310440c380309fbf19447984f559eaa164a7ebc1170b5e182a7e9c0fb01453f2e38e899a9e4f097c52d4e95877a3a52003c0071e4d37be0038dee9ad3001c6b44d7d800e35f2038c00700e1359e0038d66925f001c497406f800e01ba039c00700e500be003802e8063001c0184935800e24d2663c007198d34360038d0c80bf001c02f4a73800e29ca7c7c0ff01e60c3a7c6c7bb0fca34141e085b10b5a33a27c3c4a107e53de62ef87f49eeb1ae43404f718f921eea7b7c49308ed35060038d409ecf03c406a4e3983f60892711c7011541386e10981f29a03001c6804e0b81f2049a6fac4ad1475341e15c82b51231340638d8725126a2322672c5d90c11334619487ee96531edc3fa8a910cd619b41de8139046e3f7a149c7e90fea2a447c182930f6e0bb4335866d096e04e411b8af380ce213a533cab9123f102448bc4630795242e31c88f711e6241c485490f89f21ac422748f39542248c479490b9b3a28ec0d1820914d1241e0b78e090cd923ee0cb866f0cda08bc7a448f782a623ce0a58a5c91d7141428f815509d20f7c14f82a30f6e3e7c32e8837041e2122473c2d506ba330246ec007005e0a1c48c8bab117113a60a78289053d01ee1b48b6480ab0264059401b8ad63f52005c2d900131af43f04007800e150c00d4007800e0024005801b123a002c00480070f7a153c46f40538eb63e32013c757100d00963e485df1ba9006e48b800b0012001c01388eb00a6239c16988df05a2230c35182cf11e6237400d88f7065a1f0447d805500f616d40128b9d12163f2c31d83df0cba052c531407b80aa1f92012c00b000e002448f88d100aa014c47388f7062a1f0447d802711d60b3c479831911720cb448b82d311be0b4446186a3004a241c46e801b1c16168c2da88ab14d222cc2748c79121e1d143588d630cfa104c15581891a0201ea274c8dd003613a476a84af197d247e02a805311ce23dc3e088fb000e0024005802711d60b3c479832d122e0b4c46f82d111861a8c46e801b16f60f9431f863d1bce1f942438a5c80ab014c47388f70f8223ec00380090016009c47582cf11e60cb448b82d11186237400d86f70fc6234c6cf805511a123de00380090016245c579802711d6014c47382d311be0b4446186a3059e23cc46e801b177a234c48f8a671e6a24943f387010e16196402a8a6911ee2ba64598903806a379c803842a80ab009448388eb004e014c47382d1059e01543788701121e1d143588f751205299e0058009000e009c475805311ce0b3c47982d111862ef44698025120e094c130890f0e8a1f9c3788a6712062342533c00b0012001c01388eb00a6239c16788f305a6237c16888c30d46098448f819f0cb2379c21584ab15d2299c48e4ae98e16245c02988e711ba006c3f48e0b0b6e3b4c2734a6780a61f04473491f804a241c0058009000e009c475805311ce2bcc16988df05a2230c3518bbd11a61f9c3788701121e1d1448f825314ce197c48188f707ca2ca2481c02711d6014c47382cf11e6009448386b10f4e134c27c89030232382c3084a6795e60094483800b0012001c01388eb00a6239c16988df05a2230c3518bbd11a61f9c380890f0e8a247c12986f10c9e1fa4705890314ce069401a88d10d6213e43d34a6782d6066c341867d07f61ac421588f6923f1a8c0058009000e35d40d188d102d62d0248bc02711d6014c47382cf11e61486386832586561f9a029ce63000e002c0048053123a0c941c2828f004a241c0138a4711d6002c00480070e021bdc48788d30e8a14843bac6b3163914863de82e8864b001c005800911d60094483802715e6237400d891b05ae0b5446f88c30d46055419282a3053602543db865d0cbe12345ce85210c5223445de870111a6243c3a286b10cfa05ac7b3432595e6002c0048007004e23ac48d82d711be0b5446186a302aa014c46e801b064a0a7c04a87750f6a) (ReplayFast.packedGroup 6 0x1a4035806d2176168c4ab85b50b6e166c62f85050a220234044807d11b63f0c4a582030f6e230457c896f102e17a44b3862f146e15c45348841071638643f3838d0dea0d3485e89629c332e8c19487e3127e1df470c84ad0a710e2e20f8261127600dc77b83870716150c05b838f01320c6449f89471d7b0b4482448c18a863f0c4a587d100d201ac03690bb0b46255c2da85b70b36317c2828511011a022403e88db2182205c2f489670c5e15c420f8a3714d2230251bc32b1d792306034806b00da255c2f487f10bfe01f445988c11476138c2f282590a720fec8648f390efe24ec342868f146e257a864c71b0476203c1c68373186143067e1894b0fa201a4035806d2176168c4ab859b0a2201f44b788270156186c2b890c1218642e451d8a9112be08bc38d86b1071a3f8418c8a81128d43067e1894b217616d42db807d11b614845344fc38fa242ec2da85b718be14142a185110bfe01f446d88231036259c4b780ab15f215c420f90c121921cb451d883114d222c43848fc30fce432e1038780a19317fc86290c78e121f9c103877aa18b01f446d804b14d222d451d8fc31db21dfa860c08b010e1a1434786a9188d080e2a18c5f0a0a3f6c49f820315f225bc40b89671746386429c84ad1e7224ec565816b0302257c34786709c33102c255895f1e722c5c49d4ba389763862101cc5f070a14143dd87d100d201ac03690bb0b46255c2da85b70b36144403e88db174625bc41380ab0c3615c461e8203128e43041958a6921862a4438d90b912be2a047f050c380fa0d4c51d50c18a221f440558571187a42ec2da85b7011a022c03e88db0fce42c43d3871b15220d4c51d870d14d142fe3218836840701f446d831906a2080a5d1c81712ce2e8c4a38c3b86323bda5d1c0892176166c046806900d601b42d189570bd218bc62f85050f762e8c45485e9101e1d5c61d50bd92d6259c407871b0eae257c3479012a17714142a1851100fa236c61b8967103a208c40b896b129625bc05585710a3a025c28d87e90fca12341078a692172323c4af50b980fa38bc51d90b786a61cec54850b5817a0efc2c250b38fea2f9438d89630dd2427623a909ca1631bc43f350af86321f9a856c32b071942ae25684bb0ef142a60a38aa0a14f11d42c850a597ce250a851c6830cf606e436550a192c601ac02787f718ba0d344a3830b03a607d436c864118fe257a84fcb1d127542760f88898a1371a84551482b858a20ac53b509984120e3284bc2b703720ac284ac0d30621424e37b865ca1230f944a7508f91b601f4424908d02da20da846c07d11b621245ce883710ee0a240ef813ca11702ac4b7508992962b944a35087883e15ca842c0e11da73b4c272508391661392840c06b00d201b42d685a312b617a44ab507f8a9636da631c5ad18a131360698596987f10145914b87811a022c37886f7187d20e60458089173110be2e789208527338c0c540ab8a9e20e429a850d0f721ed43e4829312be41fc3428c57170e31344a780ab12a61fe43fa823b00d601a4036842f1cba4204257872b0852259c1ea86b30a6224ec0498c62a10301f446d8a3b1066053c32f82c507aa13a4049853090731f241498c57170e31344a787f90fea08ec03e806b00d2236c0368fe50a7221541fe842f1cba3c9441b442f8f920a4c4af907f0d0a315c5c38c4d129e02ac056c7c112a502ae28283e51fca146c28f8bad01d224fc05680ab128610bc243807d11b61fe43fa834d04760adc56d8a3b02d606044a58a691cea24ea146c839051941fe626894f0f920a4c4af8b97009a01b462b86a1170e41fc4a987f50e3619ec20b8015079a14c43e080a2a0ff01f446d850507ca14e428d851f07f60ff407480ab128610bc243868102d6060449d907991ee0692756c6f10f4d318e1618c62989b1f241498c4d12be315c5c3808d010e250c83c8ead089941e633b8afb056d3ab635889670d0a0f543fa807d11b61cb43958a3b1c2e312a626c29318ae2e1c4af87c9011a022c043807d11b6114c22a83fb07aa14e43da850d0fea1fe438d834d0476250c15b818112761a8c32d865f0de2052c3d3883312ce1cac51d4b87811a02242e785d90c5e256a149cead189a0a4c2cd8b8712b53ab62a3829312b53136149895b0bb20a4c4ad854718990a4e1498bb6989b1fc43e4806b00d201b44ad85fb20f23ab483f83d5189a14e43e0850b1cf2164c4ab507f8d1218e403e88db0cb6197c1068bcf19661c2c71788faa0f301ac034806d12a6141429c8c4d07aa0d1428d859d0b22255a756c6890c720234045806b00d201b429887c107aa397432d865f179e3c7c37886f702aa1c6c4b387a90f4e258c49d8d3f0d7e3ab25c3c5d900fa236c65987e5179e38bc386870b11f71cec52d42ad8cbe1edc14f4293855a1a2433287c5011a021c03e806d0b360bdc3f285bb0de21bdc4a989630a82141428e851b05260f541f2871b129e41f422642ad92861f443e286891c5e41e43f88827170e24fc4a58639011a022403e88db0c5e173c3fc87f5069a0d4c38d872f1062258c47d894f080a152c3378f5f02d60ab449d48fb8cca0234043806d11f641ee2298f4108a923ee34486390cca0234043807d11b601b435f879312760b24733907b20fa11341ea865f0cb61c2c5ce88fb1e6941f620e83d10dcd))))) (q (q (q (ReplayFast.packedGroup 6 0x21144a38319016617fc03e88db06a229f262fc0e5071d30f661e8b28971f21144a38b5b1652204c4b7835101120bdc04680b312a6159c31785cf18be1fe253ec38f0fce044c5728f97071a123c10488ba908b2ca463780b312a6310c59487f116b60e143e888270ee21f1442282f7016617fc03e806b00d201b4055854b0c360b2c3fa8a910bc6177c1a68353218620c44ab888b10fe16445408a7d171e1fa424785b9008e3cd407480e516a609925c7c07d11b60c54196832b061629a437e909d12c529f617b8b290c362a042c88a9112860d343e287e7062a428484e830a908b2ca44228963171e25ac409881d14f92e3e5c78b29015631be4b78c3d902e30f25c7c8a9108b2d6c5948c3d103a25ac16580b312a62d6c5c78b29187a20744b5871b0d42205c4b787c50ee202cc4a986cd011a022c03e806b00d2236c03687a7015614ec637895f0f821acc72e893b1cc639a40aa8fbf1c12015c4224c6f965220744b5854b102e25bc055861b05ee01ac034806d1c32255c2c88a8108ea31bc44c4e198a16177c6db4c6f880a2ca440e896b0d2a152c5ad80b30bfe01f446d806d00a207c454c86e908ee1bc485885750fca0cb41958fb9117530f64b38b5b0166254c035806900da1f045248e5c976f16a42d38a6896b72ca44a5882312ce206c4b7882112d6107c17b806b00d201b4055861b16b6177c4ab8bb715221c6c38f872512c6257c2c88475082e250c341867b03021b2a5dbcb291296206c4b78b5b0bc620844b5882312ce1a9c3f98bb71652252c410896b103625bc3e2882312ce30f476c8c578e021dea61ec07d10c52ede4b7896700fa236c1aa8ebf1062417c73980eb1ded2d6e594894b103625bc410896b0156186c41189670f8a01f4035806911b601b43fa87f915ee1cb45ad89571062019c44b83571d7e3bbc82f4b5b9652206c4b7882312ce20844b587c505ee164c2c88b5b17ca258c3fa871b00d601a4027804d0dd22edc0f98c2f802603525dbc0d321652d6e5948823009e014438c4b2985ee02cc4a9808d011602245db86330ace173c4b587c916b617a44b78b2912ce30bc4a587f50ff21c6c1a687a9076a1bc46674c2f9652259c046808905ee18cc5ad85e912de02cc4a98bb70ace25ac3e485cf01161fd438d87a9171f1bc45238c449653023404482f70c662d6c2f4896f0166254c5db856712d61f242b2894f0b9e1a9c3fa87f90e4a0d344af8b2912960b2c4a18c2f056d2ca6046808905ee18cc5ad85e912de02cc4a98bb70ace25ac3e485cf0a761fe41a685750aca253c2ff808b00fa236c59483b7076a0ae418a87e70e0e1c2445d80e901ca02dc01a8b8e96b702cc4a98bb70ace25ac3e48565129e023404482f70c66173c29d807d00d601a446d806d12ae17f42858b5b12ce1a9c6db85391d36250c4af8401187a05ac0c0893b059a00d40d28c2f034e252c12b8b2b147639740a48832987b02cc4a98bb7011a022417b863300da01a42fe853b00d6255c28585cf0ace25ac3e489430a720fec2b2894f1b6e257c3418803056d30be0b581811276306e01a8bfc96b702cc4a98bb700d201ac03689570a16023404482f70c6617f42b3896b0f9215944a785cf0a76022c03e804f11b601445ad8c1b1b6e14e474d894b12be0fec165874d18de1ea43d586830fca1f9c80d816b01d6169c49d803520f10bde05989530b760bda60dcdb712863dfc4af4b5b811a022c5ad471586ba1c525f9c71b17230d345484b29811602243f48b8b0ff12bce19688c18b6e1fa21f0c5b507c2146a452c2591e4d2106384825f0ef50e2e2bf87e508ae1bc43734203811a022c3a68c1a8167080c059896f0716173c04680890c66166c4a1880906d221021c5c0b312de080c2a1808d0112250c1c586330b362e4449f8809165621061b99088871702cc4b7854300d601a403685e92102255c5c88f07200224fc05c831516562c6c84440b384062edc28285430a220234045808900fa236c3e680b312ce0e2c31985cf0ff21fd438d823b0f521eac3788685108215c43588c3d0d7e257c49d87bb15f219747338c210fca052c7788af29083150c2b586bd0d5e253c49d8e8112bd0e2e2888203176e2fcc2b880b312ce1f3428285430715103638d8a9087172fcc4b5859b011a022c03e88db0a361f941c586f112be1eb43d48685187a1c6c59487ba81671f341018bb70a0a150c288808d011201f446d80b312d615c457c88c1127e21044a58a37081a173c319859b07161f943f4895f0e0e0cb453490b8881b1f3420f807d0ff21fd429c835106a61c9442a8067114a1034001863d109e1eea460c5430a0a1f3457c8203011a022403e88db17223eec2cd85b70b6a29a43198a3b0b9e1cb43fa48418a8614143e680b312d62be42888203176e15c420f85ff011a022442085cf0c66166c1c587e50fd2257c383820f1f3e1c9434790c490831f3404580890ff20d344a182cf076d0e2e3328c5681671dc43e68203176e02340448bf30ad618cc2e78c5912be02cc4a587bf128601b403580691cba022c0448be705ae3bec61783b681671f344a785cf18b2257c036806900d61efc72e82bd0132250c5f380b31275080e101896b1042252c034806b00da0e2c72e8a47103a1c044b3438b84061efc4b5420384060b2c4a58fc31285080e4a185430fa2) (ReplayFast.packedGroup 6 0x21440c0893b0d461f0472e884582aa18ec044896f011a022c770865d12ce1bc43a686b10f4d06963de896b011225bc035806900da1d5c3e08e5d034a0f544a182c5015a253c03e88db10a234ec0c0893b02aa015c32f86631cc618fc31e8e2a834b1ef44b5806d00d601a43e08e5d058a02cc044896f0eae02b44a7808d010e06944a188510cee060422a893b0a5224c442289470bee409a422c67d03023f8449d893115ea251a0d2c1a5011225bc3ab806b009e01b4028867b1ac61a0c35c896712661c6438084770dd22114708814303161f9c18a8b1a834b02cc4ad806b00d201b41f6841107a611d422b89570ba2142c2cf857e815b2f9c60f80ad12ce06944b5893f12962e545f1d0a512752e561638c1a927f06944b5808918710696059895b015a259c3e884e1183e157c044896f0e0206944a5882d02321de45f1860e834b1f4420f80ad034a1b2c044896f172a250a0d2c0ad12ce1c04059895b09c2307c2af87790e3619ec1fd842d006a069449d40ad811225bc3a680ad12761acc0d2cb1d128502b660f8c31011225bc101896b1032252c16580b312b604642af8be7006a39d405b81a502aa24fc05680b312b6157c03e88db012e16b46cf87e49863250c045808d011225bc3a687ab0d6624ec3d486f1040625ac60f8c470cba2dec6188952988f022c046808912de1d343d486f10c76258c013837306d21f9c4a38319129530c60aa8c44983f02244b786a10d3a25ac4b382039022080a5f3cbe71285301631f812f0cb92f9e059895b183e253c044896f186225ac6028be7129624ec3528c470e361d347fd8966988f307c4a78c3112d62f9c49d80350d4a02cc4ad855f02d61a0c33e83fb0d5e259c270842c986302244b78c3112960da46f14c31811225bc62380b312b605ac08c82b7069a0dcc618838e98b702cc4ad834d06e636c44a34c4785720b34165893b2082252a60fc16b1653250c428c85112d62ca4059895b011225bc04a8967056e0d341b98369128e252c6d88119072224fc1308acb12752f2e044896f012a259c04680870d061d5c4b188a9183e29aa428c08912de02544b38c0517ce1ad44a5893b0cfa098434f871b0eae1c544b1483f87aa115238ac6f30ef502ae34d8c5a812b1d345a040898112311c4a1408980da01ac03487151cba21444b580ab00fa236c1628089127605545e587b50f723df432f829b053e3054107848d0782025441f4bcb9796257c036806b00d21c5472e808912760554428896b0166256c3e2807d11b634147318fbf1e4a21246bd87b71efa20dc380862912ce323c4a74d7b91b601f4428896b00da01ac03487151cba02cc4ad8e631a0a022449d8fbf10921f147928df30f752f2e5e5806d00d601a438a8e5d011224ec610815510a225ac71b848d0c7202cc4ad87c500fa236c6828e631e4a2e7453183bd0cd631de39c8dd2979701b403580690e2a3974044893b18420554428896b1c6e123416287c50c72241c05987f11d521ee41e0829b053e083c04a86f7211d0226036806b00d21c5472e885112d61f14059895b0156252c03e88db011231dc5e58e8f18de20c25e5c95f128602ac4a5885112d61f140448c770e2a022c043807d009e236c16a8b6d17961ae4359814702ce253c4b38629025a3b6c51e4c778166256c04580870bb62cc43fa895f12861cac5b686b312cd0226036806b00d21c5472e885112d602cc4ad85610f8a02ac03e88db128e3414731808900ca2c2c70285b120850226428896b00da01ac03487151cba02cc4ad8e631a0a02ac4a5807d11b602243858a6912860b541ae8cc112be28ec637c7c50e762a4411b8c4281131f9c18a89430116022416a835d075d1c5638a80ac988f21444b580ab1296022c04386850d461a2462347158156252c6378943059e1c52637c0b312b616b4428896b0aa6251c428896b0166256c3e2807d11b63b142ec8e5e90a331dc059895b10a2257c2e48b8890a331bc3e580ab12963c7c4b3881f10a2022c04483b719b30d343fb4c6f8156252c046808b0e361c944b3881f0f521eac37886bb193e253a5bec453079a0fda055cb7d01552e963e68ba485ef3d2c7a08452815702cc4ad896b0a8e02cc4ad896b05ee257c63787250e761ce403e85d9015635ec739860f0ae6107c66c4e73816604644ad4d7b8166256c08c8e7c8eef0824107839289bf123c244861085ef02cc4ad896b128631bc38d8d3b00fa236c2ec854701560bdc4b3872b0e5a39cc08c82cb184615bc307851109be1ddc3b98393072203ac8618d7b113a082c6624e738166421a17bc96b015602cc637871b070a1fc417b86b10ae534ee34286a3213d31be0598bcf12b5310e31c866c987b061c5cbc16902892e3e1898143056d2df6059895b00d601a403687bd0f7e254c7fa8e5c8b931c044b386af0b912d6e2cf8b8291331c7c65f484580d20134422801303e20352422c06b009e226406981f285ef02cc046808b10521eaa059c0b312a6310c0598953108a253c2b282f721152ca65be8b9685ef1f2404482f7011a02cc4a98845129e159431785cf00d601a403685e912ae142c59483fb18192ca6594881712ce022417b808d0166254c422894f0aca18bc2f487fd010e01b4028844d1a760f5423b8a7d926629ac4b14845908a30f44b74845971e25ac3e48b5b0596)) (q (ReplayFast.packedGroup 6 0x3e463f287011eff26745bf89d89e9f1a2c34389e898eb18e463a4f37933a3f2c4cc4f2b99ea27c42d189fc9e4f14240a78a5e9e130f4420e4ef183d60c2a770ced10b321644079849b0b993b4625e849109fd3b2e1a285990b2203cc24f85cc9d9305f41574eab809a07bc6634ea983d23a3e07d834a9d03132c26084c7089624cc25086e69ce70adc15882d90626050c0c64e6d85ae416a733c16b188538d61bc8e229c571d744024e238ebe201a70dc24f0ed137be3d88dee9c2309344ad4df5988a26924adc04d12b537ce67a87e49bdf1f3c4d787bd13e61efc4cc87b305620b5c62289d49ba71f5c1584d9f8652367a6e4c6f31e6d35961478d649a971b346a54db18df63d3a3b3c7cb17a51d963b280790ecd36960428eaa9b3f0cc48234d998d3a2ec2415c55b105535ee34e8c6a91ef008447b4d758f9e3b2a6b2c7f11c6934ee3e78ec895f31f3457c4c8f8a863a02211c9050845316e3e287f4988f18ec8384c45857a3f6a61cc7cd1fc930c615d8dc8983f151473649238d1a248a453c3c9114d306e2678d6497f71ab46ba4bd38c822f4a5f6c68d1ccd2f9e3488a4297c71cbc8364bcb8ea241325dac54117ad2e563e68f96971b02146fa4b878eae1a0a5bec2d51f212d661df8f2a962709147084af78282386a3d8c7bf0f9e0d343d889af13320dec1b4837906e627544e1892b15ee2d6450a8a890bda2c4a5acc7cf0f6226bc3df899906d22ca652489d4962736c45044af786f60de449587bf13320da44ea875312cf292450a492b809a003c006801111911ec63df87b1131624ac3b087630e9a1ffc81989b3207e29244d2492b8f7e1ec44c5834d12ce24ac1b68377021a26944d18805102636c44d6492b8f66258c4af836b0cfa269435b8329125625ca4b3c7bd13522c4c4d98967100a204c4b5c1a51359259e2f685f1135a33d461b47b186f60da41bc837312ce25ac3d8896316261efc57b899d187626324b5c37b0ec225ac4af87db05652bde4b18af70f7a25ec49689bc96272a2435784cb0cf52bde3d78af7162619ec2658413151225e45a88c6b13092c4e3d786850d5e1ad44c28c6b12f12bde19487b312551ec63de87af139e29f43b087b10cf6132c2098a8916a2273463589d88f631d843de89cf0f621f4c35a8805139a17b42f883e50a7e274c67a851a94fb0134007800d0022246a4b7cb4512c525ae02687611536257c3404967809a060435b8b1d15361a024b1c04d001a0044007893492bf0134589495b801e37ba4a9c643081219aa4a7c34d15b5252e167894786d20aba4a1c5ad194d24fe2ea859f0c1124ee3228a6291b7138434888a98e3a1de2428c5ad1e1121161b982ae81671f142ed8af6811b17445fc408b94d237d2044c5db1661021e1058207034501f60a0816280db3a443c0406b87ca01a60a3852301260aa2028c1f10dd1013e0bc82ae809b01444af8639011225bc0438967011a01f40458811103225ac344865d0de21bdc4b187470dce31144a582cb0166256c0358069009e0134036828f0696250c5bf8aa518b6167c4a3880f12ae080e2c7830c811702244b78b871b4a022a03ec08d010e259c044896f0166256c03e806b00d2236c03687bd0f8225ac72e82c502aa055c68282030e162e1c53488191102252c08c832910730e3c1c9822d04c9080e10189668f8f0e3c1c98a69045a220413245c98e8e206412bc363100d080e7c987e7128e0c54194894b103220e2046c953010e259c028895f0c7202244b7820310222e1c04586850d76424432d408b811225bc046808b0f561d1c5ac420392a602cc4ad85ad0aaa021c4b3808912de01f446d896b04061c343858b871032252c5798a6911662fb4802420381662e32043c2030f7a1f04043896a8407254c059895b034b16b461b408780a2257c059895b0d0e18e4380865b1c4601ac034806d1cba398c0a7820319a216c404383d90349080e059895b00da01ac0348e5d00a2257c3438d050e02308473186390cb6080c043848b186d021e059895b00a2257c3e38687058a341473186390e02196c03e88db0096228412b80870cd60ef41f4425780a2257c059895b1a0a236c03e8e63173a1ca4393883084071c04059895b0d0e18e403e88db178a13845e68a690ef222043948262834b02cc4ad807d11b6341452e40ad9b320fa2043c05112be1a1c3e380b312b6310c3bc877b09b208ac028895f0166256c04c84e900fa236c55081570b550146056894f034a080c4b582570d621724422896b00a2021a422c0ad129e095c33b8b28810f02cc0468087107f15bc226405192ce01441ea834514f9172633a86731795095e101896b034a02b44a7808912de023404388510e9a1d5c4b38963115220fc535420397f6095c4b58be3011225bc12b896b0406259c2e481a512a60b040aa869f182a1edc32e4257811225bc42287570d9a06944a980990166256c2aa80ad129e2f9c3e882c510a21a1435c86b11276259c0aa8ed1055a0a8c60a81a307be081c3db87b9050e095c28e85af21192146059808d010e014433d84110ade0fdc22a4845834a02b44a7808912de023404389630c7621444b5884512761ae45da89670d361bcc32d88a9107d2146046808700a21ad44548b7d08a92116056894f0d4621120d2c0ad129e01ac034806d0f7a25ac0d289631286) (ReplayFast.packedGroup 6 0x26643ea86b50ad6422c735898ea1171efc3808c370f7a264c609859b0b4626543c8899b217a164c85d90a48fab164c20b84fd20361a048458e11020618cc3ea862ea1671efc3de89930b5a265c6098813100a43044044e6b904239ac3f050a1856e262a847c1211cb9422e27e901b082e19ea80dc7d90fa618b26cac0cf18fe01ba609c7bf0f22266c60984cf203639746ca898b21030b5c7fd501b8eb61d7c3a58f919332268478f899c9b2b1efc8648d951f213fee08682b09b2b304c38d85cf0f7e1e444cd87470e8a26844cc87cb0fe9304e3df87911336406c37887010dd23fec4ce8c131b2a262c15887db05ae0b643d29047842209fa6cac7bf20361bc47fd87d70562262a609c7bf0f22266c80d86f10dd2235c380899d18263654122823d03de263484083db0d7a1e943eb81c8a07f013430f81231a1a1ea2609cc131022201c7fd86f1203743243f24ffb821a1efc3c8899b0dce1ba426382471cb93a0635790ce98271efc84089972192173c3de8993133a3a0460989909d031efc8408997133a1c04740810d1ff617c481f4ffb8f7e423a784c7dd039d3a0684088070fa61f5480d8ffb0f7e26643c8899b1d02265c2e787bd13263c2429e86e712661274250844b07f6322280dc7bf100e1f4c84089971b2a173c3de89930cf60fec282853d0a71365686487bf1b2a1f344d08807102230dc4ce4d958f7e36543d787bf0f7a264c6f790cf0d5e1ad4869899c98d7074c36c47918f7e406c3df8c6b133a411c3df87bd132643143df8c6b133a43643c85071820604923c8c7bf132243544cb87bf18d6267440e87bd132641c486689a10f9a42843c8908b0e36263c72e90db132a42cc0688c5d131942ce8598598a1b7168c5c150d58f7e1ef48618992a0e31efc37b87bd132641c45c48996a0e31efc4d08c6b133a435438d875113321f2c83887bf18d6267486cc81d219a13e42b5862d21af166c5c150d58f7e31ac4ce881d214143460c4867ca1931efc3de89930b5a4342635d0cd18d5430612787bf0f7a264c2cd85a3217a2654264859302123972635cc6b0e364302635c7bf0f7a264c63589991e3e268486690c9100943363df901b8f7a264c84090c498d71efc63590cd134131ae80d87bf0f7a264c635867b07f642044cb853d174931ae3df863b0f7a31ac4c950d39af62642868d081132d433680d87bf0c761ef44c990cd100e433c635c6850d6a31ac4c850cf821a19f433d84cb12bd43363df87bd1326432640990c5932e430e2d68b82a0371efc31d87bd1326430c4d08805101e1f4c33d8d7b20362642861c71f21832a3c22b8b83217b1efc3de89930b36168c2c889949f3704fc7cd8168a177013406980cb01a211cc23684751cba017c46781ed210e1ba41278d6d043e0c2a09dc13b03b942e65ce887703b542865c186cd2142166c84087bf0f7a264c2d189950b2242ce22b8a8ea1431efc84088051342266c3de89930e3e1cbc4ce89990d5e19ec5c1859b0b4626542c884c507a211e420b84f50ad618b284fc40517a542764c783651315421e026847508da032c069805f14e201c2840c7bf210e42044d088130bda17bc403908f9cba42261bc898aa103173c3df87bd132642244cc8f1f133a420435d8921132142062e790870f9a1efc84489991e3e267440e87bd1326427c84790810f461bc484e90a11cb942762f3909ca1431efc3de89930de217ac84e50818f7e3c7c4ce82750482263c84087a30de2428475590a5a15e2632850c7bf19b6266a840c7bf047e09043ed9080a11f14143d586bb211d427e28284f9211f264429f8db6a1131f3484385cf0f7a1efc4c985050cca422440e86af0cfa19ec1fd84cb211e17ac72e823f0f5613e44c8853f0a71423e3df87cd0b9e1ef44c98505127a26542d1908f1706266a847c5a30ee21b343fc87f50afe08ec25a8b74a1131efc3e690870f7a264c4ce87012112266c847909d932a42462d187e4a11f1efc2f385eb1cba267438087e7062a423c37786e90b1e11b423a871900b2088484888cf0f7a1efc0538090a12306140a2508f8f7e09140f78247047a19f44c687d30fb642bc1d8898ea113173c5f250878b9e1efc38d9087211226843e687f4a113133c2f787631cb9421e26785cf0f7a1efc4c99089134217bc2f490871cba26544ce875f0b464236628899aa1131efc4cc87cf16e5421e26785ef0eaa3972840c2af1315352631d8d48a09b11d420b47918f7e1ef44c99079132214fc3e6871b209a422c84084d30f2242243df87bd132641e44c883e50ea2397409083b705be25c43528de6a10301343e687bf0f7a264c83c899107ca14fc84387d90fba00ec8468121210218ca846c99121161c6c72e8e110ea2090c0e78999169e30fa845c71b0e9e42268368998a10f0f9429f862d2103166c5f55079809a1aec27c856b1faa18b416f80391e96114c1e68b5ea09b1efc127904d1cba0d9c4c5504d8e361d3c2618999209a41c64c8906d880a416e3458b22a09b15ac7ea83990c69412635d856b0895411e3df881115122024821c7550ea6401472e5041892a11e281fcce11329406e3df867d0826092c4ad900586f6262a7fdc7bd0f7e3f9628289929fc305544ba4fdb857625ca7e5c5990b2203cc06a4f09868a3b44784844a9f8701642e64fb98e0226727cbc701138d))) (q (q (ReplayFast.packedGroup 6 0x296a895c039089907b60f6800ea2531d8c40351278f3a18c2892c339066e017a891c45914b544861ae82ae96eb1f145488b0b16e942661079098a23f0794185511d8e921d2c006511b8dce1bb412487491ca129c634486a3130101360268a70a0ab013482a4007809a001a6b4c04d1ad135f60268d7c9acf01346b3400f809a003a006c04d001900460268010996301346584cc7809a331a686c04d1a192d8e0268b629537013454d4039809a00e201dc04d00752a2e0268a8a80bf013402f4a73809a29ca88cc20f0665445e026830b061a07a4065805ea22b1a240ab8aa1041e0a6a889c6b10e9e4446209867ea21f01344ad800d0022003c018867ea21b18e4344865aa21701342e185c100bd442628585d11b6d424e31d9092a20f087c0b34e4f809a00447274c93809a17c42f98c92986320cc53482891861441637b8c9ea207201c880ce11056d43fe3188635093613f2833c04d20cd43f61118221055143ee2d68c0a9d0f18247438ed2a0bb013435a905c9ca301340088e50a1f30dd41858249101d343e0868d0ea1ef01342e285c700bd43d62e08596a1e71bb4373824903e543c6026800f001a004445c50ef848e07ca004c2df103e0022876c4c507a211da238c01708e207d2875c04d08da017c2df80c50b2542ee35b867c9c3b1d8c4074da39c3a1e444cf90bd13421f141a687f90b9e43b437887e50b36368c26285912175368e3c8899f217a26841a68a911b46266c38f899d17c6266438d8e1d094e24f447290ea9b4742f44d090ed0de21f942cd8791133e1f141a687f90b9e38746d18d23132943b63c8899f217a26841a68a910e363874876899b0dce11cc85d50eda17a26841a690bb0f22267c85e89a1069a2a4438f899d17c626643e287f90b9e1c6c70e84a7127a23945c1859b0b221314875cd630cf62644342909ca1cf1bd44cd4e1d8f220c043e14da3a17a26841a68b949683155c35083e508510c065a08991217a26841a685111c3a39745ca90bd13421e444cf87c5069a2c2c3fc88e5127a1a84548909d1336091c38d86e90dde1bc43f387e521ce166c07582270b9e26542c990870172263419088bb178a1edc31e863f1b460c02873c59b01d6089c2e7893d11ca17542d889951476164c8438a690642263270ec791133e42f44d087c5069a1fe470e81090f22267c85e89a10f8a0d343fc85cf15a242ee5ca8994a13b18ec5de86f717061cdc32e8bc501d6082c52d4b41a17a26841a68791133e2e544ca90e7132e43b487585bb21e22a440848e5d12be091c84e86e913362f8c38f89991682267284ed0bd13420d345ca899521ce265c87585bb21e2042472e8791133e1f143fc85cf0b2243bc37887e721e642ec4c68319213943ce24b8713190a11e427c904f07a21e4c22550f18b261e444cf90bd13421f141a68b42a1df439c4cb856521d543b685e89a1069a1e44206899ea1d71e443e150e981960c42873d0bd134243961a68b04a1c707a437450e18d12266286fc72f1335437608690db8212164a86cc82320e54356165898ea1a70c6480050bda00a42f42f889950bda265c8698b5b1335434e80290bd098e200c37386f113160dcc1b4898d215e263a866c7291e9142f64c5837b06f23972802d005133a262c1b98369131a30ec4c750898656097c1c6504390ee2e72802d043200a422485e8e5ca19316b457250c1817a161285ec8051032263c40b899713160dcc4c6831915ca2ef44cd859b0b3e293c4ca50a1813e0242845c7531009304e35f87ac97d318ec3dd4ab582d642823eac63b16f51e463df87d5133a1e444cd8c13156e268455a8be9103a38725f4c7bf0faa26745f486af0f22266c3a2867d217a1e8c3d586f1047e430472e908b0fc9430602687bf0faa26743c8899b17d21d1435790bd0f46343455a8c13156e26842ef8995018a164c2df8e1ca17b013455a87bf0faa26745f486af0f22266c3a2867d1bb6304c55b89a1097e42f43888d0d21822a4c1228b131cba030c2cc85df1329430602687bf0f22266c3ea899d0e1e34345f486af1bb612fc60983d108ee43042c980c5019239745b488cea1831bc463950bd809a1efc3ea899d17d21abc3c8899b1bb612fc3a2867d18261b9c37487a507a21244122814304222c4c23b8e5d00de017c85d859301fa0242829c6f109a61e8a55ac7bf0f7a264c2a187bf0f22266c60987d5133a2adc4d087cd0f7a264c2828be90d5e2ad46ed4be98f7e1e444cd8c130faa267455b89a117d21ef44c988e5127a26645e7871b160a0d3429e85d90b5a14143e586390f762fac5eb87e50fd20f7c82986f1062a0bb44ca86e7131a42ec18650b38f56134c3044be9809a1efc3ea899d18261e444cd8997103a2fa44c886bb0ad613e43f0862d0c6a03e468687a30f5a1d2417bc2f7214b01340e1803897d31efc3de89931332327c3df87bd132614fc1f286f117d242945f585a313292fa63df8999080a1a2c3c8899b18261f544ce8ab713421f2c31c8be90dcd42963df870d0e1626643c8899b18261f544ce8ab713421ef44c987cb1c5e24f44728beb0b3616dc2c98b9d217620c44c683550e761fda845cc130f7e1e444cd87bd1326168c85e8473132939ae25e8e5a8fab1efc3b88c130f22266c3de8993186e166c2d685a3217a265c4ca847308da11d485989a11e3e) (ReplayFast.packedGroup 6 0x3c6b59224a453173c913ccb923e54896086800f03d6257c834868523ea0512911cd570cb5484e3fc87f723d21c948f55205849e091c3744c3d802e0fdc1a2805b1879356e6ad89b6a3ff208c3d451fb8a8227ea8b3d1fb1449401685789dc987b30f47aac10d0212165261ec01323fd07de1bd8379001d06461ea8191240a40149098443088207dc23986e722c216420fbc07700f20e0c1bf8013069a1a147aa80d500b203b40fb87c10f7a368c61e8c912446179c8b35223992218bc8b3d1d91a9a47ec8b392219aca25d490089c4987b1ae461e521f87b648764e589c324333c7c4e3516782f2459a90ac0ef01a9484e03b8191002e004c1f9805b01aa3d5241ad1d9143220d44f65005a40a06441ea86850be2293c2c8846524261f0480292151922486490dcd430cb5486634292178d7e46ea59dc2871675485634286b10d72350c7c98ddf12e9484e00b83f2a42326644cd8be713210e8631683a10c5d483e28289f6a41b27d432089f2a4170da48a452098a0a26f2903c7c90f9e285a902c19100ee0d14009801707ee016c8ffc0d50b2d47f62f88594a3e30d142cb4191a3e21ef40c851f38ff226da8ddcc91196f197c6a5899b02aa260a0c8d1bb069a0f54342819123fe173c26390691a9a47cc3598cb70ff147ce8f891ff098e41a434283d5237606442f38d4d0982133c2e7834d23fa0d748f951fd80f2005c1ea8685237e01741f986b10f8247f28ffd1bb23e23d54182819101960c2400b86850b22119423983f30d621afc8ff5203944a262450f89a124031bdc7be51ff80be0f543e091fd04f608948fac14723e947f66a68cb7069a47ec6c591f50042352c4b089d70412266a8fdca1d17c6285a8facc910cbd391e7238a1c83233d5403c80170d0a0dcc5268a4f08ca0fcc35886bf192206448fa51f9902e18b28fac30907aa47d28f8d1bb002e47c435d83f4a3ef27ec8ea8a10a3e346ec00b83d50d0a0fdc1a283f500ba126435886bf23e1307660e89a0a3e341a464880790b2e164418485e70be2133c8f891f5828a051c32f51f399721fe28f8c19106ba46fa60ecc1d131146fe13f88290f5146ee8dd87bd237d47be5e98d4d196e3b7a5e9ca23142a286c8e78cb717a547b678f91eb8bb228228f4ca230bb228328f3c40513cd473e50a840513d146fe8dd91bf002e0fdc1a283f500ba126421986b50d82479c8e74cb78f9632da8f3c5e720d2165c18491e70f7e05a28f3c079028a06441ae91e5a38e1e428f0d1e11441478e508894313f5478650e89f918c6283a8ecc7cf196d47562d6851aa39f41a43b284d0a37746fc00b8f5523b211942c784bd07e6110c8e7862d0c5e0e848dd51cfa37e473c7aa8309060a4764262801708ca0fcc065805f099211cc1ea91e10d721f048ea51df8bb2283a8eac34d0d0a47546a186851b4635342ec866302aa25fa629ca1b130a2884629899ca3b3473c7aa830501960c248df83d520d2164426584cf23b20fc402f91df23c31b140ad8225036e05128efc5cf069a1a148ea51dd9422151c51251d5a3aa05140c38cb923b71fe46a651d98d861b2c0bd8682a39f0f541a291cea3af16b44d651cfa0d216442f391cf23a1475609f8682a3a718ec32f51d193ea27dc53589f8a39f350c51391cf18d2282c5358a0ea39f2e2450651bfa37e1ef42f891cd868a16428e5c7cf135d47264cb899d1336318c4c951bfa37e17c42c884c91009471e6a191c5948e1f944e791c38b5a274a8e0c7c9136946fe2f8836300ee005c416859108ca12f41a283f31eaa159406591bd824a18ba8ddc7d3104d46e624388baa36f017c8dac46d1acd46ce374870f1a1a46c683390e8a35f092c1c051ad8b4627fa8d5c05b00ba0d228d4c7c90d12310a8d3c2db055146960b787330cd9458e00791629e17208c78551a38932127c31b51a18e0219728cfc27d0d66073a793caa30a463c9c28d519d824e0ed28cdcf55190a165a8ccc50b0ba2151c29c51978b3e26aa8cac15f0551464e43f8262a32302ec52e518f8de21ba46bb518d9032201a8c5c37b0bde203a8c4c6f517e9461e6828fbb1bf5461608583131a1e08540fa518386f2440a8c0cb9d22ff217405e517d863e33da8bdc883107145e608c8329149220e28bbc17d056d45d61bc837b002144463b09110a2e711d4373517186520e3a8b7ce110d0145b6341874f0ea2003a8b5cd6f076945a60c0916785aa0aca8b2c2410f51458e006801111a94586267810d049e003a8afc36712be2af28aec7ab0f46087413f515b90d221228acc74d1032202a8abc47521e531ae635830a99830b44660515581ee04928a9c2d11d9145465de89e698c30b34630514f8cfa06244b7514d897e105a8a5c18906f20aba8a4c82d100943ae2f590eaa28f1d2c13987a6a28b14143e687baa2870b7c1d883b304ee03e402f4fc58e6e3f128a0c36d100d44fe0c082b2984b151c2ec85ad0fd23094582513d8f3e1e4c112513b86820cfc02f51398b2616440658e7188da017a104c3291fd60e3c5238b7f041208a40728e70a26f249c589513585b200e2899c2cb134944c616589d69e5f18dc797862c9ddf1aa43bc45c78b8e34326d9c67d1b661a025dbc2f10db11f163e28edb176e3bbc897c72b0bc2316a777cebf1dde20c482f4bb79db63afc585883114762edc82f512d8b52)) (q (ReplayFast.packedGroup 6 0x200c49752a381223502950cb5f002e306c0084d65832214ac6b24d2183ce3484007529f82120244037529d863e0c644c7529b8c72312a691c1910a56348a8b2c24f22c94a66927929787b627149369092a4fb01e41c1525d8022003c92e525980ee042464285989c0f312c5104d238322127c1fc8b5f246e0d142cd834d07aa1a146918e0724aa3d5635d83949c0f06446b2c34516be00541bfc37f0b31348e00a837f0b3616640868801100617c400882410f520e566a187e486ff03cc08480d483233d5470390dd06fe348c92c9293072a06441a68d6507da23543e68b429acb3abc6b24f55a1ba0dfc691925906e649f2691d0dd06fe0e540c890a7150244e42c881e91d5e3d5437488d500e201cc1a6871b1a462a447274f5583220e541bf8a81214e01c403990dd06e640ca703c37f072a0d146b2c6ed0612165a691c6bb0d6a1db2581cd2300190dfe92c8191072a3d5486e8e070f821ef42938da306fe2c0c60d800c86ff0e0c1bf859108e6493c4af90f122c60acc16a888f1ac92c0e2e78191072a3d5486e8e07069a4a5c1f68b0311a94a5e757859701aa01648794e07a4b206441ca8f5521ba0d3452790f1002200343e08da311ba0c7c70388030dd2074c17c4e079c0e164a92cd205072948f6512923d142d3d561a28f55252a496460d8590a4b30d1492c5295849e1b9a1d0ca8107421642949c00d098e3132940c9c925022872948c7e90b5a27d467b89f6a51f262c77d89a2995732ac50e528d8a0a41fa945ca270bce0044006854112394a263b58962a50f0c7c1438fa4a50b152c2a089dea50749e44fd4e1f9c3e2682447c39b111d4a06510917d133d49fe4e48efb133d49f62f89032a4f727244cf828705f549e629f89eca4ef27b46038a18995727ac5078a171956288293ac9c50dea271a931ca1f0dea288a922c9cd13aa2f9c4ec522787b6272a55fcabf11d9488603c837c926f173c9104395926e0e540c8919b01a60e842c885cf21ba0d343429263248a489a939c8290f521b0a922c3752489498e1b987bd0b9e0d34910c3d524a50e8664283cf00e50e5649b839524c648841d085cf069a0f543de9212a4df0f6c936cfe11319484e34292528743484c1d0844324d90e862c88c85097a0e82909c34d07aa1a1493791d924263532937d26f0d6a49b2937c3d5249e47c42c88eaf0d7249863e083daa1bf437c4cc5221a1ba0e54910838324c2173c342926ea4e328744f5909f142d49be65c834d07aa476a910d22124c60e5449b90dd069a0d943de92710b9e179c9379162a4e324dc93192211046413c9365221872a24dc1a683d52442173c93891d90d0a476a938c5cf0d0a1abc929526fa49e1fe2910d2210d7649b67578590a4430d341ea86851a9a493c9368c9122ce1f046d1859124421afc757526da49e0f5434286b324d949ae935898ca4db1f046d183db138a49ae7f091d2a4d310cc9185263926e1ef493152678e5e2752931d0dd072a0dfc93085cf07aa1a141a69252a4c301e46428590a4630f3420b4395926e06441ea8685233604241ca85f1100620042f492292462004492ec00d1a92234a918c24106f21ea43de9230a4670ca46da523187aa1f044c591f11a863e4a914c441093213ea1cac937233604240c883d50d0a1644642849309920f3c25e807907e601cc0fd84430192017c3e087bd100a48a4919837d073e0e541128147246148ce0848369237a482a914c79f0d7e20640b28343044947360b28224926f48cc49b8191069a497493191cd24c248a27e6c6b71f9949960068018a4c349848e683451eaa0d7493280110bce4792932c3f50d6a1b0480fc7db203d498e49b923324c249741a28f55246e0d3435d86bd0d5e0fd41fc801100ba164426785cf23b21f4c3d4827f06ba47ca930d25d068a0d341ea868524aa164292fc8d314d6006292ec3451eaa0dcc922ca4d206548ce49b8345069a093c125837506de48cc2c84a33946626d2919cc3d0b9e1a0c9194937a48a24da92dc3db23e327144e48a6b138d24de1a28f55069a0f54342925b23e248e449b85910bce495435d86b50d8247643df921ea4b70d1452692598b2e24de008800d126e0fda92bc9fb143e27b45bc8a22a4ab173c929d24f23b5494650f8a2314d62892927c7c90f9a2892923c7c9142e1f2c5125245868a165c2c89245248d49360a381c6a42b023c90a524b81da0492923c24b049e491a924cf931345491e1ea8685245a30f4341524580ea48e4120824f246e0f543d486b10d761a141a6880122ce1f242e791daa487350c3f3524180ea48fe03c85faa47b3c7c510523b93ce155c4fa523987ea0fe400a8936a46f110424c83f8a45f12643d44c3d88660f341fa4191832243740079205187a1ef491752339ab647ca917d22f032243740078375190a16442e7836f069a26dc8e087f8a45f064486e800f240a30f43de8c3d00ea092c1238145002606446428fcb246648bc1a6919b01aa01643e08169037e173c8b387c9056647ca91ac12300bd48ce1279233086635aa919c075002e004c1f9805b01aa466a918cd430cc548be90281910482093c03a801700260f543428c852336164406a880100b60fcc21984411ad61ea4916cc91243548ae125922583d605128b0c37506ee003a61ecc3d0322005c1ea834507ea10cc2c8810d22c2) (q (ReplayFast.packedGroup 6 0x48d4979862f00ee01e4341882702460eac92d80d4a6730f541fb83450f86016c2c885971cfe47442f392e320324bc28e8d1d11a8647c496690af0b5a274c56d89aca66f0f5499887c107e2466c99992e50ec61a0c6b58245047e01c40b280c900be089499ac31524854cce40792350b214cc66a183d5068a16442f4932f944e196c6a287b513ea47545055071904e41c4319532d8d863abc1ea86850b22173c2f585e7251249a4927817f0d061c6c995c7f51a994ca64d78f1f13654c9e4ea8f1f13b14c965c98cc126474a743f3530b9f26265a92dc0130562062a91ac4c919094636927925a9eab4b44985918d1eaa0f5491a8e7f08da0d1475792c108861ac499087c1263d4c86090900ca63f491c1ed931aa46b3d540c892350e9644743a48e11001e4c7615b8918a46b4c2c8c68f5507aa1b9c23683451d5e4b0429387c108821ac4923931b246a0f6a98dc97524da38dc4e153198dd648fc0f95317863e0bfa91ac823201a3c0c91a531183da1ba2985d2d126154c360f386eca6173d5498592c10d7e016c02e849325b2165c6a7801321e54c2e8c68f5503224bd422086b1248e4c4473f83450f8214bc981871b0f124c2c2e785eb26194c2e979930aa60739fc2368075262a164c2f58091260646fa98ac0c5019e4c0c02f5311a6221d2c3a48e1126270adc81953118dce1ba4239846d068a07b43e0852f06864b7c038823d03c61ea402f88290192164c3108100a61f09bc128530d87b61fd44e5530b87b627045d389caa6132774983cba713a54c1602f81f3013e01c297ec5912532165a97aceaf0d921d14373518da5a2463296fc00d1ca243c47278e5d253a37828c6cf550e8e06448c681911eaa4bd4221844125be1afc3a386e720560d142f9858f0f8214bc1a18129020246dc0488df9119e4bf448d53039bf201ba980c8ef056d4bfe0948100a5fb230c45c83191bc2237a97dc2e905614bd67aa87471d5e1b9a976ca631d81325664a898aa5d3282c92a8b04a533042c90a4f559eaa1a14976929925d2110c22086b125e94be66a58a1ca5eb0f549358d4d249e173c97a83f125f2208c806812300be2dcc78152f9a49e0f548ed52f587aa49ac2f585e71a9a493c64283f70b2e016c2e792e323b6208c13a92eb96e61ea28edd1db1a964952974d2ed253249ac0c883d50d0a0fcc02d92f10bce32142f592e90d92165c8bb92e2a5d3165c80c92e2a5334bb47aa819107aa1a1497584410d621afc97892e916be0fdc1a2859700b601746a7810b002617ec03c84cf031a46fc15a82cf25314bae2e783d50d0a0fcc1fa8d4d08fa4bac359924725e94bde519898aa5eb28b46488f0f0ff2197c32d8021041a352c4e28a13141638bc6598daca5db3d5497692d90d7e4bd4411926b25e54bd69758ecaa5e7110c220862ca5e326c46bb8d44a5db4bb493585910b264b646428493097a0d1422186bf00ee01e4827862f0f8203b41a1805f01aa004c0b281fb22794bbe067800ca5db4b6476586bf1eaa4bae34292e98f824a6296cceaf07e6127c2c851679392276c1a89166a4ab27141a889d69eab3d54221844125be4b6435f819107aa1a1492a881920564b943aa92e784ea1ea2972c5f10be64972971c00d01a94b8666983b4a5bf17a440b862d24d716ec5af5255a4d61a1496f83d524a94b7e1ea92d6a5b3064481585f30be24b64880900ea5bb256c15b52d9832249ac3428f550d7e4b6496dc3d523754b661ea87c116be0d142c885e925af352c65192bd93ea40dc5054f55832249ac75783f307ea1b2402d805d093e43d45268fad01aa004c00681f90eaa09cc128816b02fa1f04212c98b1eaa27244dd8425138549ae1ea86850d621acc3a68eaf07e60fd4403880f00b6017487a879f0be617c406a8013001a07e4128818924ab1f0492a51d382aa474a92ac98b136249ac7aacd771f2534863f48b83194514b629687250e3e284a296ca150e5e286a0c8c1910a5614b495e8d2124aa064424f859b1eaa0fe296ac5e709a14b4e0078918a5a3127c29583f6a59f091c12082249fd30dbc7f452558a5a4af469081910b3649541ca4d21879e1bb49028a39061216640868d20a59b47446918e07943a18ec70352cb86ea17c40085255a4aa14ac0c852c783d21bb292ac191093e0fe4358852d257a0f3c1e6923707aa1a1492a8ecb0b3216fc0688309060a017c53091f5258d4b2669189faa58f44f411291650f1a4b162688010a4ab14b495e83cf079a48dc96283d5021a49549028a390e92004292ac34d0d0a4952962c37506ee00442f8875309a14b0e6258a22a5831afc1f95259821a496295fc6ed0dd211cc38d8a9122c54af60c8852b257934562f8875d1a294af65af8190a57748140f486e90dda11cc3b652b99a46247295bc3090b314ad64d886f513654ace38e8bf4a4ff31444d84d659aca49fc691c5051a454ac62c486e7099e1db2957c9c91892267a956cae5139d0dfe00a847506fd4aae50889fb170a2682954c5bf00bd49d684692750fc94236624908d13394a9e29f8beaa4fb01dc93e52a5a4222672951c24f10094a864f18ea714110e661cc839b0c694a560a280709acb26f477d89929a47150428d452d8322348c6b2810d0b124a542968a391a43133c008452d9a4606446b28589252a0434950910b1a4214b42dd858b2546) (ReplayFast.packedGroup 6 0x30d665383a707aa1a141fa86bb0d821ad49df8c351c76487c3d787cb1896285261ad3bf074e0fd436086bb032230d4580928e986b4efc1d383f50d6a1b0435d844307ee016c1a2923716be329c0c88c350d0a4e1c9dd82b0a77f1efc1d35277a4ee27ea9c3d38712ea270c4e589c7137227143929188986b496c8188c34a7771f7c7974ca7874e329c9dcc6b525371ef41fa4ca7874e1ef46534fa7930227544968998994f06441d38f9907aa1a141fb83f500b6017435d86c1194e20543df8809100e46ac2f98fa72339329e7cc93bb0f7e4a6c4e08ca713794a6e9dc89f3253627da9dccca727714eee7cc938f0f7e4eec4f989f712f6264c9dec70118414eee2d693b992fe265c49689d2a76f0eac4f951d7a3ae26a29dac5ad14193e664098f98a767348c4de53b19a46273a9d7c7e9253a26349d6cb7f13714d9e94e936713194eae3f487e519461bd44e38ae513b14ea601a8dc6997b32f44d153a793760d444e653a581ca0e4a9d1ca2d18d31fd49d0872f13e631a450453a1941631a44fa539f92b60ad29cec9c31f2626625d3cba713594e6e2e787f4a6f3010c9bc5399938e3bec4ce5397938a3bec4cd50e7a1ce26729cac9b71976268a9c9c9af27231cbc4d8538f938216b44de51f7a71647da9c6c9c306a227528efd1df1449498e4e589dd24c642ba9c5c50513f54c269848c5d179e27029c4c5eb0b264c5408187890f1618ca9c3cefb13154e1659a81c5076940c62399030a707078c136c26d04494e060f68144a6ff00bc5b2502f88e640ba9bec5d913814dee4d082bf13b9380670089d8a6f333f445d537788e64dd62f38590a52b1ba470892950ed940462f59010a6e7164c2cb85f119094dc601d82e3038d4c9699289b2a6df153c2a189f883bb0bfc17d823303b94db6062805ea6d717cc0c8902aa6d300340648f56a6cf0ca44dc5365936a4d8e4d389b3135e2cfc4d853618e8e202a9afcafd11c94c964d389ad09c24c929aecc3114754d663fe83b4a6ab269c6db89aea64b269c75389aea63318bc40d924aa3ab003c79491d512394b765058a65141143ce37490f303e70164064807103e54b0e6d08958a2b7321491a85f110153d568ad81589e77147c074851a962b258c6b589348bf326c44da8a6b13650eae2d68a08874f17e493583a70bd64b642c9844308823cea1d3cf55075617e498c81910d0a0e9c2e785e7162a1b14014924f07aa496c1a287c125ba1ba438d92c2a5bb09149ac8b6526b9496e37382490dd92c561d585f9074e179c9348f55162a496c96e800d001e43c477d87c1119d4b763ad86e9075b091434143a79eaa0eac2fc931924d60f5434292d925e616442c984430882209c239846d0c5e03b41d383ad00be4b8c0f186e9044a1d6c96e5319a4d617a452792d90b22164c221844108da18bc08180ed21e74b8c7abd34700bd17e61d58f5503220f5434290f324b64c949aa93190bf201dc03a810702161db49af8d411eae491c41285cf0dd2085410883b5012202849ae4f5780ea3d5a9afd2470b9e0f546fc86e916260adc9ac535d9c764c9c6ea898d26b73e5c52345f99eaa0eac879925b264a4d542fc8d1d0bf54d669618e3b135e1c944d952c38fea38ea014c00d005138ee71d92c2805324ac007802922c54d460f1935100e14c665af83f7068a016c02e85971cfe353c00985f926314d569928f55075643cc92d86c3088210cc1ea8d150be64b449aa852f26b24cfc64953598be61d7c98886e700e24d5e2c78090a6ab0fdc1a2805b0b2e1b9c3af92e2a6a71d7c6c3535182ee051299fc00d267d4d2e9888070a67f24ac007933980321c0488653259eaa0eac879925b0d8606441ea86851d960fc499f92d10f8216442c9847326724d2c992805ea69f056c0a2532583223d541d583d50d0a4b74992533980ea1db498a53258d0a491c0fe80b9032a1b348f89325192a089c13581e30dd2089438d831526721f9c7cb82ff026e077443d934d90e605ca9a5c0c501924c9403881ed02ee051496ec14725b94cfe765852b267d4d264e38c4913394d1e3af934583c61ba29a1c0cf00dd4d0650b929b14414b7632f86630c724b7299fc3ab21e6496c7aa86c30866481c2208d151d960fc40c886850b22164c3e0880f0e361d7c3729325018a033c02f806f267b056c99dc14502d64ce6621932d9386285477c8998a64b47c481952dd8e02285292dc6b91a2e2c5475783f325b21b9c87a805b0eb6042c9715213a4b6337a879c3ab1eaa1b2c3628433162a06441ea86852426496c3e090f2a4b7345c01385f30ffa2e1c374824512c5484e1d58f550d8a2c540c883d50d0a1f0466f90f3a49e0f6c9368f970cc52c5668b8b5f07ee0d1402e86ed1cfe07b487943ab9eaa064496883ab24b64cec2e78b150bd6179c927932d0d7247c485189b6a3e345dc96e51d1a4a2428e29687f4962b0f5492d933b25a21a148e887c123364ce4085882507aa173c6a1868507e61b0c6a691ab242617ec8f884cb099e0d4434190a3264a2c544d251d187aa1a148e887c2a6770f5434292d926731ae49165337938a3e4c4cd525ba5a20f5434293330be24b94934922d231b1d8c0bf868287573d5436584330d8a06441ea8685266e4ce43e0919b0756042c8c685e725e2406494443ab8d96110421984430d8a0f542c8918d190a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6441d38cd50bf20e9c35d8eaf189a1af446186af11920f541538c71119d17e668385f9074e06449e98f6d25820f549f9849326064fe49f491f4a58317e47b68191074e341c9e9930307aa4b0462691f4a58306441d3820327a53db61d38d0727ea3db4960849327e53db69fa8191074e341c9e993030bf20a9c36484411ed94c0e834858f26d53db61ea93f309264c0c9f48f6ca6074fcc2c7831303d207bc372805f067203ec7b6930325254fd668383a7032233542fc93d31a0e0e9c0c893f4a7f34fcc2c7936b0b9e0c4c0f4805f01f6024492388c90032316446a53f5a0624fd492385cf040631343738b7311a94fd63a385f327d21b9c988858f163624629f9c597060e1bb29f4c5f301a629d494953d39a0e17e41d3819107aa16442c99139092611cc0f493d325820c2c0f480d11502087c94a80d120c64cfe99f8e4ea7a70a9c68383a7227207a42c980d10b2211cc2fc819107aa0c2c540821f1eda35f46b6800e9edb3db446752db8e8e203a929c17704a146f64c0872f1305341e1d391bd1bba39fc2e793d30bf24fa49238d07025a06441ea868525b61afc9fa830b03d6003c2f38d4d145a494c9f993f799223c3c3fa865b0cbe352c11d870d0fc600844f384d514154fd69e992db2582126402e86bf27d20a9c1d391bd1bba165c06585cf0bf2341c09683d50d0a0c541a5827d27d74fc492393eb145a4fce3f38f0f0dee1c3448489e714163a6c97653f19a96287a96dc2a70bf21a1496d53ef944e31a29f5cb7323fd46f69e993e9074e341c0c892d90b22164c9f28443088248d406880cb03ca0c2c10d83370f5246f441453d38bf21b0c9f483a71a0e0a9c0c8868527a637742cb8e7f01960f549218315061607940f5805f001e0fc48eac5e723a94f4e9f281e506160cdc362924707aa1a146a6852d269e05ac0bc93d30fe94fa668383a703224dcc06893e927d61afc7578a4d001e1d540f5817704e609429f5d3e9074e341c2fc82a703221a14364844127d64dcc06583d525ca1d540f5830b27da0d2c13782510306352c4d853ed8eaa206497353eb83224cca9f4c3a71a0e17e40c886850d8a1b0c9b980d1266617c4007817701964cc41f8805f02b64f82683c5f9074e0e842e78ddd189a237c46488d30f92341c1d383a11bba313403883d50d0a4b929d1c5cf0bce28b49d191f6a7cb16442c9849327b3032c02f53d3a5ee4f4c29689af15d626c29e9c96d122a28644d08a1f27a62baa683ccdb11a930f60178d068bf30e9c0c885f91a2e014c8e98c3d03e2003c97ac0d10625474e35886b325e930f62fc8c3d074e474c35c8eaf25b2313437385cf11be2354909c71b18b5474e2fc8c3d074e0a9c1ea868523a6173c90980d3189a0d142978090a427237c00c88d50f9234043fa51d39502233c00c93d9118530f668b8191242610cc20b45f9874e17e435892d91d5e39fc34282a70d66313461e83f300ba05a49f1874f09960f545ee89b11316474c4b94c3d87aa4f722fcc3a7032217e48cd80d101a630f49f286b925b205ec9f3800f03d6497a9f3c4cb099e1a0a9f2d19b01961b2c1f8805f03ca497e99a830a987b0f5492f45f9874e0a9c1ea83f707ea0d1461e805d0d72313473f859102d2497c9f184cf17ba17e29f1d225030a003a92fd25f11bd4f860f28144a7bf202440385f11ada1da29eec8cf1186474c46953db836209429ecc7011bbd4f5e038807300de4a229e9d3d314464f569df89dca7a71c7c3f9820913b14f4659b88f8a79f208c68f53cda76a27da9e5c9d5142a4efe1948cf6a6eb006459f88d2a6d707c418942a78f820a9a997c6f713ad0a9e5af82a708860fd2153c7bf054d3ede2d689f49b9324744a188fe854f0fd41d38345189a0f547db86b1054e37248348d430d0a4cba8eaca27243618ec9d04dc9923a00640d288fe854f0fd47db86b107ee01741d38191068a313434293c323aa4cc415383350616372403881f49b930cd418593c319c605049ba9224854f1ae435883d5104e4bcc2f382a71186234c6e48018854f003c0c281eb244a0a9c18551d5874e06441a28c4d20d200bc98e4fb7874e0fd41a286851f6e4efc35f936b07aa31341fb847d23aa41a49238d4d144e16442e78c68a7931cbc5e753c7801e060c912536b83220e9c1a2868507aa31341fb847d1f6e0fd49df86bf23aa41a4526936b001e07ac18593c5862a4af65de92bca3ab237c48e88c3119201c4448807300de23fc31c85530b5a475432f850911ee4f0629180e70fd14efe1d38345189a0f5434291f520d248b28fac8df00e201cc037933e9f6f0fdc23e83a707ea0d14626828f07aa1a149e193bf0d7e3edc8fa868507aa0e9c1478345189a0fdc23e93c3277e0fd435f8fb72786313434285910bce4f046a588d2a783003c912818325e1446e6378a5a9f6f481c17590692236237c48e88c9111a224431c8d230a82141432f85b70a3e054c7db8b9ca77f0e9c1a293c307ee016c61e9237189a1b149df8c3520d205743b292d527814f0e06885eb0b294f06912817700514efe2f485950c5e18b4068881b02494eee50a89f314264e1e1d58c50a44b489400751f98bd247e290fc747236d47be834807323db1b9c92d876c97a735345e991ed23dd30d6038807300de00a21d3c3a70f7a30d2653c189055d312e4c493bd1341) (ReplayFast.packedGroup 6 0x3a2602d8e88a5d710943578203079e0fd435e83d50d0a1efc8dd529b8f7a109291cd2390b2d109610183cf084a1642938c9db24a31bdc8574d499a924ba2893d1270c5d3b3e4ef855d13e1124e24787e6884b124c10183cf03221a1473f83f51d9e17c42f48011084a494441691290d860fb49985251879e39fc2f88011002e00542cb8d4f00b207e40768f670d0a476c99883ed0d95476e90b827126b14416341818923ae3142212cecf0bd217c49148203079e39fc008801707ea124c00a85971a9e01640fc8f6725fa0f340c883d50d0a4fb421283ed0d624b5a212c755220a1acc139825102d606c40dc817d05521092882d1050d913b3e10183cf0b2e124c1fa92fd1cfe064476791db07aa350c34287e71a8a328a8edc0151a9e03b402c8f670b9e005c1ea91db02c6493c92892711aaa0b3c15451db8d0a476c4129384a3b7179c008827125353b3e1ea81910406124c1e78e7f07ea165c00a8f671a9e03b49758059079a1a148ed86b3263e20a491f8ecea63f179c00887511cf64bc28edc5cf07aa1a1492391db27e14bae34292eb166a4b0435886bf263e4be616792f0a5832cd434292c10d664be46a48a1ca5f31f2497882cf252d4bae41185e7076a09d400852c18d0a1b2413e929b875e0b549785271a49e4e645f29396a42f09c41d781b904a1475612282490d05407e4c9815512f5124e10183cf07ea39fc1e68685092617c4008901f26620fb436191d1a31a1b2a80fc203079e165c06583f5092639fc2f88011079a06443aa901f220b1a0c0c483d50d0a4bc280fc5cf07aa1a14648901f0cbe051c8e883eb24a6287450b89eb220a27e28e8c05f03c209bc11290670f85407e3aa83d50d0a0fb41f786c900be09ac0f0825102fa4bc22fcc23f0449124e10183cf07ea165c0658e7f0b9e064424985f9203e47441f586cb0f8633044db91c11aa9474634283d523aa00440c8805f03c21f0c833830aa03f0f546a18685203e1f248e8501f9a86333c06583ef00be0fb436583d503221a1480f8d4ca3a3351450e501fa03e004488fc1e10615407e2e78d5503024f9a7b6c33704d924de4fb93cd1a4509b60f0826c8bf3124c10183cf07ea173c1ea924723a1124e10183cf07ea39fc2cb819107aa1a1424987890f3e17e449b8307203e0cd47b6501f8f3e1e2480f83cf0b2e0c1c73f83d50d0a44947b6c8290bce485c00849378bf21acc358879f0f12032c1e6801703221a1449b830b223e01741d681f4926f19943b8901f002e05942e783d500be07f411281e10022129c2f3924f126e35345168f0f0fea08ec6a4890913ce282c39e88c51d8117e606585cf07aa1a147b6830725f217e494d90668bf31a141ea93f10f3e1e240c885f9224a0fac1f792708bf3173c41491bb0bf2179c008927782fa09427b6c19107aa1a147b68d4d07aa1a1497c830b0b9e0f54342927725370fac1f79252a507155c4f15277a48e173c00b83d500be078400885e7223e0fb49458c68a23f1f041fc4f6d8f3e1e243ce819107aa1a147b686bf223e0044917805f07de4fc4938d2470b9e49c4929cd4b2477279c4fa8a132476301a917c1e127b6089288fcc91248e173c1ea86850bce353449b9273145a4fdc9f587f50cbe053c86f4f6d9922491c2e7801707aa1b240b2920307d60fb402f913d03c200442f393ee98e305544c3449384060f3c1fa8597019639fc1e6819118e21acc7b6849320ce0cec19a84991d9e1d443d4823f0d053b3e008827f1a0d124e1858ecf047a124a767c0171d9e07d27b6cc710d66080c1e785971cfe032c0c88f6d223e00443a8922f00ba1264973834aa45f31c410183cf1cfe1a142cb80cb07ea1acc0c88f6d223e00443a8830707aa017c10d921784a20624978511f9a0e086c88f4f6d802e05947b6911f80be407e1f787c29edb3b3c137849304493b3e7b6801098e3080c1e785971cfe0fd4065819118e23b3c1f5805f20ce0c2c0f082111a0e0042767d2470b9e06441ea86850d923b3c008827309260c2c83393f109324baa638c203079e0fd41ea8685242e31c27b6cd0704220c2a638cc7104060f3c2cb8e7f07ea032c36485fb1d9f491c1ea93a31a0e0fbc13c805e9a0f130426787a898e3080c1e78e7f07ea173c1ea86850bce004490b924704060f3c1fa8597019606441ea86850d9209cc24993f10bf209cc0be8b7304a117e69f8924727261fd2249c1e1049248bc02f43f59cfe40c492d8010874309c492942a7a50649da101c5f90406341c2c84203874e0e841018ddd1cfe17e41538191092631c42f8800f1b924ee43e993df0f7a087c1fa86c102d137264088c9c98e317e410193b90b9e0f543428c711a8f4fc429687f50f96352c50944939bba37246a343a1840617e41d382a70322124c1d0911f27c9124e1ea8ddd189a39fc24985f11d9e3bc40074ecf8d0a234c7b68ecf00313db634286bb0d5e204446888c9100e10143e7871b1645124e6ee8e7f07aa1a142498d4719c60c2c0f5800f0996133c2f3868317a632443608cb69a8f377462683d50d0a234c00c86f51a8d372635786bd189a407c48c420384060e9c9f985f91a0f1ef41a24c718bf2124e35d929a84070e9c0c882030b22124c88b420383220e9c66a85f907aa080c7cc93e90f7a3722101cc7103220e9c66a85f9040631349dc8c3498e3)) (q (ReplayFast.packedGroup 6 0xf24320845f12ba370aa09c5ad142150468858592a8070dcca01540f88f23132a06c0cb0695502e2c7940987a601c2a03c9df0b5a278aa02d2931501500e1ba940186ee40ca767cecf14994ffe5bf89a4a7fb17c484553fb802224629fcc7530f514fde1b782b6a7eb0dc41b7800ea7e70c4c12880d1001d4fc6902810d25811db683481f1028a11cc374824d0ed94fbe9ef86d6a7d7164c2c880cb08d2017a9f2cc730b214f8667b89b0a7bf166c22b8590a7a7034c5408f3d061a1664885928301fe4eee24a85cca7470344003cf3d000d4d0694192f8a63f0cdc67193e0a63b0d744da4007800e0c3297cc633088e18c2520ca4100e54b361b889b6a58b1c6c9cd52c1801a393a954d28322714a5e1a6931ca50716f4954523fa40a48de3a58eaaa3db11cc82251d386be4c7a75dc32f1d75459e2cd910b0fd207f426a50218dfe2972423c737108d3f0e39d88309f1f20c443f8266827b0a240b6813c9d9f11bc0394e0788de00426b2c05d1f8535267678553250531a62ec88fe94730c34188824703e924de781805e8c272be4211444392c224241044215843e0d2a101c0d3149506462fc81910406127c2958f8e832306442fc8613042a337c40792350ec220248158e1d0406166c221852b0d0a0f54703893710364e8a221c3d50d0a1664068925c874f00440688598842b17e43098203093e166c0c89021074e00541e7859901e6035402f8103249e352451c8a6123a61c6c10a8211088616ec1f688250d960ed49d78cc1261226da221c3d5246e0fe476584430d7218d46b2882715b631a26a4c49f079e1664079801501aa493c081859b07aa1a148b385bb07da35341ca86b3252e352489d92c0a2cf0f5434283f90d624b32810c2030a56080c24f85f90c26166c1a283f90d62459a634c9a91a4626d22fcd23f0c26064481085f91f323b2a2fcc5f9247e080c24f83f9204231a41fb8015088648dc1a286130b363b2c2cc85bf01aa01dc08191ed0c6a208469051679d9616fc02f92c70729408691f8203093e0fdc00a83f9088648dc1a286130b360f543428ecb0b3216fc81085f901aa040c31a881710364e8c9a050218406127c91f83f70c263b2c2df83450b3200541fc8443246e166c1ea85f901aa01dc0818635204234fc8f650218d0a324490d86851a9a208c9d191668bf3080c24f923f0c263b2c2df805f068a166c96383950406127c91f83450c263b2c2df805f258e0fe40c883d50d0a1afc2fc912504f6208c1d892f9237517e691f8203093e0fe435f834507ee184c76585bf00be4b1c2cc80d1002e110c91b8ee903220f5434291bb20ce0c2c10985f9258a1e2481053b993b60ca44cf53b38bb227c22fcc5f903194ec64e48ae513b54e8e9d98ae527614e5e4f884e113bd4ae6727800f25714dce4cd8b7f13ad4b162cc80d1258a4b5c6888010a657348c4f952eb943a348c4fa52d789e24b52962c7a104de4b12958c01918a2234a91cc177269d48b618c89caa45344940f48cd502ca47de13d912504493e3e35a83f898d31aec1fc47af85822a9230ad125061d184e3d785f30be2184c30a82030b12127c1ea868523ee0fe41fb86b50022496c91647af8c2a184c101849f032231a492091f707ee0fe42e680170d821ad402c92b103ea3e3c3d751f78f7a184a817c5451671351e1da87df075d31a630a8613040616242e7849f07aa1a1493585bb248a0fe492d86b51a8d18561018613093e1aec9cb45f9848a17e2309d23f205e080c2cd83d50c26185449bca2723c224dc62893a08c2b080c24f923f0c26173407f902f2472162c2e7819107aa1a1430a85f10be648a400893ed07f21ac418692d68c2b289c1ea924f23ee0fe43588c688c2748fc81782030b360f5434292cd0406127c2df805f0c26185491c9245205e0f54342826f0f521c6c2f4924f0b9e4caa817d239040616241ea8a39205e496c38d9245002248fc97552c9a5922892975ca270be6493c2e787f523ed48fe2958202a473080c0c883a7093e0fdc212c58b1e7a442a136c1e50625080e10183cf0b224bac10183cf07ea109400a83d50d0a09b491c923f26e6353c02d93978f7a0fe291cc26d25d6080c1e783f5084a4e5c03c80750bf61ef49cb83cf002a48dc91c84430b2e353c07687d30c6d48e603a9238a72f173c92287bd0f5e1b0435b93b924ad1ebe34283d50f7e1eba94dc7cd07b51ebe6a187af244e0f6c9cb939917a227023d7c7af0cb549162f385eb002109b69d18203079e4bac1fa842504da1ef48f2523f8d6a48b28edc31506152f4e3e9912887d749144eb426da746080c1e78597019639fc97585cf07ea10940c883d50d0a2f4c2f8881500224f4c89491db04da1b046738dbf0a0a4eec64484051a96279a136c01702ca1b1c1f5826ca3b72054403824907da0fbc363912519a6476a5e9d3a304060f3c73f92eb07ea10940c8929b247e2f4a7dbcfb714152f4e2e783d50d0a004426793df0d821adc5e953df802e4f7c16b82af031a1ad41fc805d03ea497a9efc3cd002e3f349dc89b6a7a70cd416e9358a747080c1e783f5032210947cc92eb27454ee68ec90a2a7274e4c6a2899aa747173c1ea868527461adc6a353a39a860f543428791272735146ef8982a6b30c2c11e83b0a663279c4c1899b00aa27d2136d12504da017a98fc2750769) (ReplayFast.packedGroup 6 0xbb436484f9265604549238685158e51f4a1c8ffd1ef61fd4598948b0e36273c7de8bed10465224a46c0d914b552266868936a8e344eca388a4a9ffb01fc0418951034e15042828ffd0fe93dee6ea947d158e521c4de8fbd17da38bc3fa87f90e360d3451d8a6901b2343402f81e91ef63cf2a43cbed290d50e692382ed0d9213e4995811528725224a4689cf16e651d2a46c685291751f431c8ac716625186a3087f8a8e30c2c0659470a87313e49958685287251a2a44c6851baa51f456384f9265652244de8fbd17da1fd459887f90e360d3451d8a6901b2343402f8df91e7a07a40698a61123952265f68685290f51f45638b31290b3ef4a2654838bb225fa900c1190ac2137c30884852219045617686c9022a260490091eaa9033824548822d046e068a5ddc14b0cb2148c28d80e7177548062e7947713aa0b24900547789f24cac41194750e361e343a4874b152224ac1a68121076a3f24319532b8e1e0644a3752018d0a14844f9890512ba178c77f8f211d6f09541a98391152208e475b4eff93e60f9c2da932a822b0bb4364841f0ee2491c342920111c224e44bd8eff12fe176c2a985ad1f7a2e24637870d147620c453488b102293bfe4bd84f9127218e42e78685183251bca3b868518de3ef449c88e11dfd51de4bb882328ea51cc38d81fd28d62a429d9cc6f1f7a3bfe57985211dfd48069009247290251dc9d95481810a02044a889590aa616b4308547f8bb628ec53494638b6650fe19687e89dff29a4a358efea4031b2427c86390b9e0bb49238c1928c651bca1f9200a8fb05bc39d8c42a8f7419c88b5479891e196a900c68528ee4802a1fc2cd28732504a1c894910460b3c89d94750f1a1d24a1f543981060204a1c8390a8ef3ef43428c6f17da2b1ca10d46b284151d627c882328e61c44781547380be048c9a05077a2760d7483b830b28e307a402f546f8e1e11b42de84a4a873020c040834d06a20e4c4a283150616335418681e901a64a0c8538890a4033ef46378bed158e50e416687f70e362c2c4a884f9147629a406c8d0d28da273c4118f0325064802a36c32d18be1fa2a1cc9510c722b1c3f98eb128713ef63858fbd2219518e34294690d0a518c5f6946b161618e47098c6f158e3c82a35c6391c2631bc56387f30cd612dc7905469927a519e1618e0ca8c71a146378ac709f218e42e7841f1326407c4a882c31efa24c47df865f0de226f444e871b0fe608244e788231e064aa2900c05f215b11b4252425b84b642b2460c48d0fc9221619888c085db491c342920105da22143e0946298331a141ea8c190bf1519653484e50b66045c30654639306284c64894628427084c03e546393ea25844848b310ff21fd439d8bed1c265134a30c5411dc6141429c945b80ce3d2444b828b06ad51662a98b890b5a32cc72f944fa2321fa2a26caf314b522161768a132402324492389830d0a1f044fa8e1318de2fb44848961110a50865858f218a8228ec5348f1b8b6e3c6a442c9f517da22142db85411e373e7c3f44e1387ce1c2c32d488593ea24244b087f30cd63c841f385b525d50bb6923868505da2604442890512ba424c6a58b83177a054c2458c6b81d62e747e287f4910b1a142ba890512ba424c6a58b83177a082c24580eb00962e7445786df1f8a2a3a36fc4b31f5d0bb690086c9248e1a1439782ed0fea24e447082f5a126352c5c18bbd0ece31bc105848b01d63c82176cc91083e0b343b3872f235205bc3fa82ed0f825132176cbe3069a12dc563816d02de05ac39782ed070a0bd4a10894085eb12dc0b6816f1e36019c70988970f760d5c17a8d9d078a1b7a176c34d051e0bb451d8081010625241c98c5d0dee0c54635894485db384c3dd888505da2ef2a26c72f12a2352c5c1848b11394806a278c910d92107c9238685289a144490089611212284c4cd89831efa055416186f10e1a1c2c0c88cb71262241c4e2889d0e365164a2d8a0b1a0a151ca2fc04b1d2a517645083e8a8b7208c27c85650b764c8480691ff209e14c409182752526028aa2cc5cf0bb2282c41194578b76413a44ec7f50cd63c6c1de889d07d1480664892010a22324420f85750e5e32dc8498ac717062ef4547848b041603ac5ac889b11422dbc02580631f5d515637b8db1196e424c5c18bbd091603ac1488f8d117551366489247289a2584484899b130627d41618f7d02aa1c343858cb707be3b8c14481df80ae297209ecd05109a212443e883703be04f2900c98124022662a29c35d06155136923944d13022664a28c1552125513e3428d8b289e25844848a1313ae266c4c1937318de398c7df832902aa0a8c0748a691c5e28eaa27d247288a513639787f50b9e4f7e5c193df151d512e56885650b76449ca24c1032495511e28c82a2a88b266454689d4a887457c56d54419f264a92a1fd15f076150f68af82b0a87726ec2ab89bca8733d243354dc59436282c6e28778a86f1b5c4cd54358b6e16d45ce543386a20822a18c0f30b3150be18f8fa4a85b0c7c7c986f118cd50ae4dd89c3138e2cfc4e254298192164a215c83d116a10aa633c2f90fee074c63354279b460adaa12c31f050e0be2215c42b085a1214273542381d203945a95421859e0ad2a0fc26717f550768928b2ca8374494a0cc597282f1b8c1885415866e295a1e4c6db0db2))) (q (q (ReplayFast.packedGroup 6 0x287439793de913b04544c386c9248e22744cf8f812452341c8df89c924de0f6a8dfcd070d9204547c08c77224a4c7488b4d078d92045444e8987133e3e044ed892d136a272497392b72482341c2fd810d26064052683c82908e61d242778d070dd608448df52b7a56e4f4c8b987490e964b0498dc0d11e7a50428b9cd7d22e6237a95bc37106de4b042398749256e1baa973c5bb0f064ddc2f5923f258148a62e7878323bd3e0608a889d133e285c31c898712d2244436492470d0a27e47c09229141e384c5f68d0511f72cc447d87f4a453227492386c9022a285c7c09229133e261c937d26f1c962722937c4f926564494a2387f8a45304544c3899f142e491c3428ecd93b63b345f689f90c7225a44888e13166246d27c0d1df0b9e267c4c384f9265649bc411947528e61d243a58f8125822724090831f1f8e4be27c0cf81245149be4fc899f0c7225a4488868513b63b342f18e1317da46d61048ffd86a6513244ec7c11139393e39c840b0cd52dce74a83e8913b045450b89870d92491c34289f9113a2dcc72789c91ffa2fb45988639141e384c4b4891129221fe27fec115142e491c364889d16e6477a727c33523be2beca3d8a4b061611b472780d103de47b40084f8186be0d849604b7389f2208c5b985eb0bce4b043a592e696e713e4995913b104651cca3a827b0e921d2c9608121159f2f1c4da489d930e276c567889d1baa272244ec89d15f651ec02e846d09ea2dcc4148ffc9ec30dc41b792c0913b13e4995947b113a179c9f84acf959e13d499591de9c9f41a406988de959f27e48ef85cf17da25a4488889d1392393c2db85b514d20d444b48b0b159d393e57289c8913b419c44e8a81214e164446f847303e248fc18880d11c9d227694181e914c2425418888df0b1a41a2176d10b2271045636482ed022a31dc3b89247113a3d8437887110f261e54686910b1f021f041ed91b51332270c5238fa713a946d692386c90f820f6c88586f10d0a18e48da8fa724dd46d64c68f7d12e93e9e065941a9f031bc42b28637024603b407a80f70b2e14c437187c107aa43a498d910d1f4d3d8644e86c905da045463b924703223d847c089810f820f6c4cc89c302aa0b0c3fa871b0ff251a41a689d5105241f419482a3222e024c298844723693e0634292470ee21b24176811518ee22747b0926f1f021f041ed897528d31fe41a694969f031a1492386c905da045444e8f610f820f6c3b88c7724de51a43fc834d291651f45638f80a92f31dca41548b9382520e89291169f032fb47de8b310ac23e02937d26f11c224e44bf91db12ed51966828a5aa4df107c9378d8b0fea1ce439d8ac728d251944e9898f1a0a3efca3bce6314b5519651d883111623ef45f68a6928ca0cb44cb87e926130554962c0e9054549be5638b310ff20d34a3d8fbd17da49bc4e98949292226e2937cdd5138225148edcc230fea16cc2d887390e76148452d507d8b36442c3f481e923b53d860c886c9248e13e42b285bb0f064ddc962907d2255227636482ed022a31dc2e78783113a47aa63bc70f08da13d41f885c10949227636482ed022a173c3c19247113a1bc4388910b22721a1455087c124dd227636481150b9e1e0c44e948298d33ef42908c6f28fd227631c86c905da04542e78783248e1a14563947d113a31a463b87f31d6219ac7a485d912b131de5638a910f820f6ca34898d13822fb463b4c69a24a31a438d94470fed31a689285cf18d23d8489c827b03d237e48e64f61a24a3d8244ec685248e51f456386c9022a173c3c1841f0ee222744e9894917da3ef42ed8a3b106229a445885b309ca1fa407185610c21227636481150b9e1e0c9238685113a51dc3f99308a8ef0b24563944b0f820f6c104898ca89702040418390913b0b241768685113a020404194690722419ca23c34d222d22761648685248e51f431c8ac70d920bb408a85cf0f06144420f9447069a1fcc88b906717da3ef444e947f1c6e05544cb54478d920bb408a85cf0f06491c548871b18d23dec8538a81227237e410488ce9ef7438c8854c698b9e419c7b090a7150244e46fc8c689ec3442c0f4948b0dd51e0e2dd904f1046512a08ac2ed0d92491c08a8f7b130227cc482895d0f0611f4387846d09ea0644252932b0b3628242a98cb317121fd43fc8e051ec11e0e4f9890512ba1a14a2389d50f0628241d5855319662e243fa87f91c0a1c2c7b04783904651dca4b86f10f2e1e0c3fc87e7207e2e2aa4bc82309f251dc2f585e70fea24ac38d92e6a88f0b246ea89c30ff20d3488b831520ce1f9c3f489991fbe0554a23865ea92b00347285493895619aaa45c58d0621521e3048831116213941f384890cb5518623684f5094946d63d486e9047a086c13f4f7b822a491c7bd897b0c7246d449c88e10fea1ce439d9460a36b25ec49c88e10fea1ce439d852129093dee08a8f7b2872521c7bd811505da491ca4591b5139d51c65988dad0ff146d634287f50e3651c402d91b4a8e323e44f887f50e723ef45f687f9292226f41a69471132631de6828c76a9233b146d6548f91621392a45d4870c72045492386850fea1ce439d8ac728c1521e7bd81150d92107c3b892470d0a2b1ca3e9439290e27c42908fbd166228ec41888b128c950e696189510aa625627fed1bf0f5208f43754f7b859a) (ReplayFast.packedGroup 6 0x24044f8895911fe18e47de83e5025a2dec551870d02b23ddc4358f3b109952764dd89bd271e270c64f949d0fd101a608a86bf037a3e9c8938d49051e1a142cd87e90fca0c54a4e8ae50bb228244f189f113a618e41f282db00d22a8a8abc01722ad52763858d49137626f44e088ed128a270c1f28c690a46039c88c51278322173c683928300be50a42e79283214e0644683805f0d7e1a14a4d91270f121e2c68f5127a3da1afc988811f823e15c4893549b923a23244688891111a0f9431c8fbd18de178c32f910d041a3c82a4cc91b14fa525e3a59310a917208c45f5421841a5082a37c2db104622fc15494470149309e23a83d3184e359a7d3c5cf037a3e9c08a94970b261f04a3781b98b26429c13c805900ba0354a4593150212040c0ad81e728e61e241a183b703720512a4bc5cf037a3e9c7f281fd0d0a166c3e093898fd21f94385911d0bb62b3c6248323133224f4472911a959f23b4567511d938231244cb4acf931a251456789c29fcb016402e85bb15a2429c9c4911d01a93e9e0de85cf1f4e04546b290a700b23f94a45859328df033c88ed11d268a2c0a7f2c27903ce51cc18a87e923ae05e49a74fa79f4e06f408a924728de01642e78fe50b264ddc06793b325c53f962e790a704f201643428fe51046522c6fc91ed0f161d2c3198121001d522e037947581aa164a7f2c3431fca51ce0ad81e7044951be2e7946f2707057c02c805d05b644ec981938305522c0c052546f8b9e429c34294691fca079c6fc934f0e3605ac5488c43271951a62c99377019e00349d9d11d26893f9648d88c9123a224444693b29f4f06f408a92470b363e9c7f253718aae0f9404c85229fcb166c13c85cf275e1fa441183151fca11d41bf91ed24b60ed409080109fcb166c9d782791fca0484313944723fe4dc43a4874b001d3f9613c859b275e208c3f4831507720b5464a8fe513e6300c4cc4fe58c721eec9048c491fc9511e0908627223a47fa9b8c8b91892233a95fc475124d3e9e3429247022a1afc0de81fd02be09e46048fa7044a078c8f692bf00213e9e0af827900b207f42e79247181208940f381e31f4e46c42cc8473001a4afe98192bf263b270c57289d4a607208c09088bea57f4afc95689bca57f47dc6378ac70fca1c2c95f83e51e1e50828fbd1f713754afea1d855723ef2b944e651b1819e47b49714fa7917201bc039802d005e2b940e382db14f906f62e781bd0e221bc43f2859b2271399e1f2910c837f11b483441bd8b9e071408a86bf248e1a140de81bf05da07a444e8e6713323e9c2cd8a810b26164446480d108e64c0a7d3c05d16fe1fa44ea831523ee42540ad88c89ccf173c17681e9263a173c176889d04f207a402e81fd038a399c06993d3212a166419b821f08e620a427d87a922ca44741b8819326e1399e47f88cf111a22442ed8fbd159f341488d41bf8a22173c0e286bf0d0a15d42ff85bb15a24ddc540913901a207f444e93031192223446788d1112206fc2d5891a837f16ec9bb930300e209e40f481911a0e208c19b91f7037e0ec41a692be8b5718e452382bf16fe1c2c45d946d0fe629420decacf23d61a1492381150d7e173c5678e67037a16ac89c4851923a16b447f478d869a0c4a2d5c639158e173c0e2878d03e221442e6846d0b32034c467891d11fe234444885db213631bc731814f0b55214607e80cb012221423c6c78d23621732428c8cf123a214447f478d819603fc18841bd8d0a491c08a86bf0b9e2b3c73381c5037a44e20e2c47523da48fc1d341bd8d0a491c08a86bf159e173c7338fa70f1a06f40e292732837016c8db527380be419c07e82a89f4f18e43429247022a1afc2e78acf1cce3e9c16d8ce7066a49cc0f881ef283611b459988d1005a00bc926909aa83751ec83b8361283347b481952739f020c2c236834d081a1baa7d3c685248e045435f8acf0b9e399c97381ef03e22b3c4148685248e045435f8ac70b9e399c939846d093616643d487491f4d49ce02f927327e3032c2cc527388e61b9427d9272a5cf3e048d8c46d0dd93e9e06980d11e522244634891a9f0346c402f4e679a92359413c889d214e2a0473389e513e60eac4cc83e50a361fa429182990a2d399e0f4805d0c723e047d38df9269e1c6c7334fa791fe233c48e8ff512352b3e2e781150d7e2b3c95489f313ca155c1f281e904f229847d38a8111924d3c0bc89ae9f4f07a4530859b0a361ed47d34acf8322173c08a86bf248e1a1476692a90c72341c2e781e904f229847c092e715022b3c98ec15b1bf2051438d816b23514c0e91f800ea5cf07a4530859b25cd3e068928f8119cd4b9e7d389cf16fe264a7d3cc091f03089484a814702b6426c4684ecd913a4aa2683c4f728dd227619d827911392b3e446889112364ecc48e489d83d2057c11243418196164a08ac115248e341c08a8ecd139222743cb87930de2491c6868341141e0f6c5c487c113f10d064e490af13b6261c50b81231f020d045674ecd822a491c6838115113a1bc44c38a170e2234343878ecd0f823e02766c6f113f24b9c9238a17130e4c0c065868525064c747d38ecd133d4c768339418a607032c37885cf282227e495492e79712283a937cfd72453182453484ab1475227608a9247113a341e68391bf942e336c50e4f819842267a683c5cf142e)) (q (ReplayFast.packedGroup 6 0x1dc492386851a3e3b3408f92470d9a3b343669247211e2cc484e895111f226f44c982a1850e0c7c7de8c491cca1fe47378dad10f203a406f82a1029e077284ec6391662155c1f2909b00423ef45bd8f0f0ff21c3484e932b1319423e47a894d1376277c4c88fbd1cca2214a384ecd92ba24144f289f31332155c73188850fea1fe411d83e1173a231439e84b9095e2d021f0cbc50f6a0f8208fc6390d7e1dc43428ecd1a923ef45638c6f166250e408f908f13e2264c6599476a11f2cc47de863907ca426c5bd820d290a4274a2c8996823f047c4ef4ecd8d7e06543b886850aea17fc7d38fbd18de2cc43fa87f91d9a2b1c38d908f12a2339c4c989cf1cc64e7619482bf27132dfc45d917b80ce03948bd508f869a2b1c7de86390aae0f9484d8b7b1e1e08343789485213a263c13e9125104647fc18583b509e207bc847509d910a053c5ce8dd70f760a5428f4ecd93be26444a688f51f7a398c4428a5a9a3f347c03481150d7e491c766895d120a27944f989c30aae39943fa87f9069a08ec9c68f270756282426a87e89e4f3e9c7e14ecd9a3e0a3c03481150d7e491c3428f2716623b346a48fbd158e31bc3fc92c3213a27c44de93839cca524284ec7f91f7a18e45bd870d290a516499589c09d9b3c9c68f8069022a1afc92386851f4e3b3402f80d916621fd43fc873b069a3f0c84e89bd1baa273a84ec6390aae0f9484d80211f7a2dec787870d1b5a4272766d24703fa2cc43fa87f90e760d34766909d1baa273c4a488f11f7a4cae6d692b78b6e3b0a84ec9bd11da2514a4289b89d9b09e47664f278c72347c1478069022a1afc923868513763c9c7d38dd50ff227341a68fc384fa0b6c411913b07613e9e27b932a9e4f277c4a688f5280e278c5728e1328b13b3616d833f10460ec268fc069022a491c44e87f50ff21c6c1a6941b28f5047ea03948713c501a608a86bf0d0a01a408f909d1439047e03485cf023e3b344cf8f271392347c8859411214e1644236805f018a032446f8f3b1eef1bc47c94d1f8b9e347a793c5cf05da1c4495b89b49d9b1f0408f4d1f8e223f948ef47978b621c2c3f2411f80d2285c08a86bf13d61a144fc8797023e267c73189c9063e0f9431c87e90b6a197c4b4888512222e7443b885d050e0c7c366857510d7053c17ac0bf03b9047e0348797139227e408a86bf13d6285c4b489110b9e491c342886b141e347c0348685248e04544888969142e1afc4f589f90f2e27244358a0f0b9e0bd48ab811e90d718e47098c9f0e1a21aa08fc1912506047a17ac0690f2e477c08a85cf248e0bd2683c54d13d50bd60af827900b2272417a90a72706276ca3488df1bf21c6c62e479780d227e408a86bf13d6285c4b489110b9e1a14683899f1d9a283c3cb8d1f8f261e543888d1e8f2f1e5c9544ecd8c72154470985ad0c72398c7334ac19582310a733c3e51e4d1e5e0e2899f022a09e43cb833713b62dfc0e2859b0b5a2a0450788df1bf23cec3c4878b01a218cc0828f3c9a0f01a44fc81150d7e27ac50b8d070de2327a683c11500d2173c76691de913b1c4444e486b8bb63b14a488b9d1f861fda3cbc1e9212a51cc46f411f9a0e017c08f942911bd0bd62cd8c0915ca51bc4ed40699cce01a408a92471922173c35f868505ea1bc43cb87e50b3621ac38b84970b2121ae435909d1eed16ae4cd831f13890bd635f86850aea16ac3e08fa70dee4e7437b9007177a1cbc17a8be30db20bbc4a24fa7938a39947d3538586421f9a7d3c68512c2242450989c513363ef46378fa718923ef448489610a2217fc45d9127858a33f2435c15f213a279c509803b080a2c840b593848b57173c2ba909d12c2242450989e71f7a31bc893910b28222a042c893eb01960344469805f09221194007827302ee4e244cd8e631f4e24244b085110bfe16ac4eb886b23fd4e260ae803b270b071c16889b0a24f42743e08f76a13b173c37b93df200e1cbc39a895d213a27927bbca1313ce3ef46378f769f4f3e9c2ed94649eef266c484896103fa065416285e3080a21544188b2110e62e74198900b02e5399e0348c91022a1afc92386851eee399a7d3ca09141624044ac82f49eef3ddc37b900716f6253417a89e49eef384c4b089091426279c637909b28422dea733c9f313ea254447c82f483cb2a0402e833b02be08940f281e10b2616440688e07037b01cc23c406980d2343438887950f261bc40de85cf022a1afc3428e67221650442c880f101da11cc31987c10d0a1f9c3f28f771f264a7418093849eef27044c685db0b622b3e7318ace9ccf03642e78d1f1cce1f947c9938e9ccf401ca4e87e70fca0c84a038f771412399c4f84f778bb616b42d889f312a2446a68fd2831a3d047e35f811e80d33e9c0de85cf022a1afc923868500d239c68ab910b28221644236805f018a032479d88c911a207cc31c86e910d71c6c5284069837a3e9c8ab85cf022a1afc0ca92470d0a01a47bb91270b364e3c738886b0bb63b142d685b113e6254447c899318de51da435ca0913e2256443582871cc651aca1651278fd21f9410793889eef455c0c885cf1a0e4a0c02f94290b9e3ddc08fc11f1e753dde342949a80d33e9c0de85cf022a449c0348f771ce3164c2c880c91ce13dde34286bf051e455c0ca85d910d53cee8f69497001d21ae6a48a0913c6) (q (ReplayFast.packedGroup 6 0x262460e815507be241c09e50778f8241da7f2cfe5062141de3c18335051e0bac0348385143218e448a896d0d0a27ec83b939d1aae287c709865d17062ef4995c20b0b6e0cca83bc0690f06166c5c18a1f20ee26da035c9ed00d6426a83bc33506ba41dc5968cd50946034c0e288d4a5cf058c0a092e6a61b166c9959388a59b0f7c2898fc98f762cce1458a628f0701a43c18b3327761f041a14b33862a2ef450f8fc905da1c440e28fc716653f962c680d3261a23527e4c315177a287c4fd8fc91fca1bc411187ef2552504a7f2c315177a287c8538b33950223540f88f3b01a24b34189478380d22774512891512da491c59989cb063242bc3788d570e161c349dd878314223b1453488810f8226849bd8de122f11e0e34287831fca39c29ddc06913ba272c857870d0e160c645de8a19144a24544b6924713f62bcc9dd8b9ca8b30a2ca23c1311bd54eee5b789fb0c7224543428575271615047718ab90516118c53183df08120f2a599c06916664e749dd542d8f8227ea9ddd24700d24e246ab87e701d627741958a47134228643e093baa85304c485c53bba7120bac31c891512da1a142ba89fb0b6a2e7443b8b6f2852287c31c8989234a4eeaa14c9fb1aae2894a10c6bf16f627b29ddc5b5143e355c31c8d4d07be144c558865d0266076c36c86dd0e62117a9ceca81214e23540f88cd5062204240658d0d1e752cce4ee859b27122b944e5859b1666128c3888d0d01e62dfc4d08f810dc61662599d32b038a4eec79d939d11aa11cc59953bb81a24eeca08941b83d20c429ddc0d1062207c446a80910b3203f49dd539d9e76458c46a81ef21294cae2df92831a1a4cac0f487490e96458c0688310a713355c3f2532b83d207146fc909511a946fe2058830a2e708f43d44df1821a37c28b3d0e9019643d6123830ca14309d43a5903ea0fb0b3c2c884c923fe43f490a85929e4f4a0c13e85bf1a1a51cc793948b18d60dfca23802e9e8f0554161829a86830d0402f4f0f80223ca26c3cd0d0e96361a766d12506be0ed26eccdd90f7531ae16d815f038d2b3e27b93ce846321dc118411f8aae0f94787411593820a1c4cb4069a48e01a408f91bf023e01a408a86bf0ee21a149238c91159e257448289e514262f1447d8b8318d62ef2567cc91032a2b3c598854b080a3ef469d8ac711f64274637876716421fe40b5834d13620ad45b2806714760ae416889d7110629a486f937306523aa60728838959f336c4f348fb8e1a1974315c20b0fcd047e03481150d7e491c342862b142e27ac47d8a0f023e272431c8b3112d224443fc8bc52705047e47d862b023e01a408a86bf248e1fd43fc871b069a2a8c0698f3d22163aa462687c108da459a551cd7d22e6237c3888d0d08ea442c7a348fb822a18ac923806911f627243fa87f91baa1c6c1a689db154626d247dc1150c56047c2dd9377136a3d8484b462b8c5623ec08f86cd00d2045435f92470d0a1fd43fc823b1d9a28b456789c314123b1473284db0846307c0578b10959f28b496186850f822cc456387f91f7a41f49c18acf1319423e0b58b64a0fb270415089969d9b18ac03492470ff21fd438d88fb023e04542a58ecd069a26bc551938c9d9b17fc3fc834d0fea1c6c28886cd032a1dc43428575158e427459887c11d9a2a8c4c582a113453b367de8b310fea1fe411d8eb30542398c9ce89b89d673acc4c6462b8c563b3447d811f00d2045435f8195248e1a143fa87f90e360d3451692c320fa3aa487a908f120a266450489d51cc6136c65982bf14d222048bc508f8fea1c6c3fc834d20fa4b0c6be823b0a221dc42ba8639158e2cc47de908f1cc6428287ac6bf04fa43d48b3c5730405428685088311d8142869ce89d2a11f0d3484780d3189a3cf423690a100bd43d6387846d21ea129437583070f3a4b82847d2c3132e233c8b384751e8e309a766c7c1023d18ae47d811f00d2045492387c10d7e16ec7548fa70bfe14440ca87710aea1fd43fc871b069a08ec101853b0c563b344ae89051332275473182c516fe291c24788bb1a3e33fc3dc8af89d9b1fd43fc823b0e363e9c2ff87710d0a2cc47de8ac7213a3b34731908ea13b021403f84050859423e1a68fa70bfe14442ba9117062a1f9c3f486f111760364871805e9d9b0d340ca893d080a2c840b5898b00ce10ac5b28883016202bc4c791170a420c5441c4ea98bf23abc7a38d0c91f7047c03481150d7e491c47d87c1132226ec4f2894d11ea1b3459882a091f7045435f89e5023e01a492387c113223aa44f18fbd1cc6341447a894d11f53aa635f899113ca18e47d38fbd1832398c2dd85ff1322253447a8511032a1dc42ba8b310fea1fe438d873b069a080c1628d1f139a18ae13e8823224a0ed431581232911347e1949388840714c488b8cc7224a3aa208fc6cd00d2045435f92470d0a15d408f891112d2285c4f589f91662080c442899e95470b5413e86bf1f4e208c1db83b10246048402f94890076087c27881c702fa256a442c3e50c722a8c7098e63110a053c5ce884916de375c231883707fe0f2a101c9f9040627e431c89c90d0a2cc47098e6512d224443fc8dd5069a52444ed8f27141d080e34286bf13d618e459883e51546384c32d820d0de225a448887f50ff21c6c39d834d289a45cc10189da823f1b3403481150d7e) (ReplayFast.packedGroup 6 0x476a09ec069104e48f436186c5248e04f40dc85cf0f821e0c28885ff032a15d478f8965121a27644ce82bf0fea1ce439d8fbd0a42347a0dcc5650b764bcc97c85310f822b4407a8e76827b17fc034923d0d86107c342813d0b9e06e4923863900d6393c0e2483586de0ad20e2cac70c721fd470087250e76259447d9484827b01a409e81c50f0728545948998838b01a491e92470d0a01ac31c8e4f0c722b1c78f8fbd18de23ec4b2944d13b104f62ff8069247a1b0c20f8685027a06e650a89f313aa30dc2da870113e624144ae85050a822be42908ed50ef21cb4790413d827a01a491e924700d61a145638f1f1f7a31bc4b289c713b2399462e87391e4104f6034923d0d861b14035813d03722a042c885930196034483884f309da017c0e2871303ca11e41358e06838b429c9a880288373166c2de9283176a419c04982a905a20e54833947b03d20c44068858d1fde24ca09ec15f02ba4a0c9f58a81186901ae78f89f680d301ac2e78069143218e4512891512da491c3428575027a1afc4f681b9142215740e2878313f623ac4e58cb30f8226841438e631d82217441a8e9b017e298c09b931691e70a1c18f886b154923ae50c8639106a05ac4db82d522411e0e2ae85ad07ca426c3f48523028e0c540498299234e26820e2c685248e01a403585cf027a1afc4f681b9144a28442ae8a190c72277448a896d038a26849bd83291cc620d474d900b25d907162e789dd0f82289450889fb0b5a308a0dcc069027a01ac0dc85e70bd6458c5be89b6837301a40dc89cb1432289403585cf027a1afc4f6928d13f6152c2ff891512da15d44ee83190fd21f9c385870d117636dc3e080e90f7226849bd829c837304f4034806b0bce17ac8b186bf143218e434281b906be20d40b58b65136d06e609e806900d6179c2f591630d7e27b450c8a250a96173c4ee8db727161f044d08a470de248fc6ab413d80d201ac51292470d92262409e89cb037207141ed87c11422272c4fd85ad17761fa20e2ca190d0a179c2f584f922c61e0c4758a19122a25b42ba89fb23f64e2c31c8bed1c26443473383df0fda0c8c47941b980d204f44e58989144a491c34289dd063237843f487e713421c343e089cb143224544b6857513f647ec9c58e66827b1b2420f8069131201ac2e78a190c72289448a896d248e1a140dc81c5142204f428887c1134205541618f7d0e161c3432f91dd1d2a235602b8ce8827b0bac0358069143218e451292470d0a27ec2d68c191706287c46a89a1058604f246ac3351a1e2f1c06580d31a1a309c79d88d4978f0cd459689b6838b06e403486c900d6179c2f5882309f2458c3c181c491d71f0447541c5931228640e288eb984226823c1c2750de2355c3a591fe838b179c2f5916306be0cd461e935883731b2420f8069131201ac2e78a190c72289448a896d0ee2491c34289dd18322fb40dc8a110ac2308c08c85b10b66183c53488b309ca12bca4941b9944a26244ee82c9037207142b285310f82024c60089a0838b179c2f591631312173c31c8a250d0a27ec8fd938b0a7210243c18fa711d6419c0e248eb9c26262451282c9122a25b44d08c1d16fe146447547838c72384c48a896d1aae2bcc47941c59f4e07bc1888f810b1e032c6c341b98bce17ac8b1859b0b1216fc9418d87271101ae03492470d0a07144e5806b0f061afc5e389a11f2631243788d570b3639c40dc85910b2611cc06793b322c52f1e3e0806a8f0701a43c1806b038a272c92392608f0701ac03481c513961e0c51292471046515c4f687c113420a1c50c8639122a25b434282c50f762f1488a8baf154a2ee65ce8acf829e2f02035c069038a272c3c18a190c7228944fd8acf1422154c2d68c490fd201ac4d04acf80d207145128acf13962684143831f1f4a27ea567c0690aea1e0c0e289cb178e2ee435f8f27159e44ea793c78305b609f435f882300d24c0c1d889b706ca458c27893ce977327ec50c8639144a24544b692470d0a26242ad938b0f76384c5f6828b1cce4b245da83df1771399e31c87bb0516384c2db8b9d16de4b345318d4b14cd2f1e03489fb038a272c512859b178e268418f82871e8e262435f937113d92f1e2cd806913f607144e58783143218e45128bc71422154c3f4806b862a2eec35f82db00d52eee50889fb248e1a145128ec5143218e4709891512da0c845ce87e50aa626245dd865f07be298c14585051f052f1e03489fb038a1e0c50c86390d0a16f489d8bc70d7e27b401d83e51e4e488a5e3c783250609ec2de913b1046166c03489fb143218e451292470d0a1b2427c8bc70c4a00e460c844d07f626dc33582cf0e3647fc5da809321f92f1e5e389b6987b0b3c4db41c580d21e0c50c86390d0a41dc4d081c51cce355c50f9203187a1afc2c884571fca27b450f8db11aae0bac31c891512da28446a683e30cba053c9ef8d050dba4c3639990b89fcb27b46d88a190c7224544b685750bfe1f9c1988bc511762e0a733ca81273a429c89288d5037f1c3c0df4c3d944a355ca109202838b01a43c1859b187a27ec8859389066e1c440f481c51fc930f62cd8c090b3601a483b82eb0f06286431c92470d0a4c345088c191706287c09e89b706ba2cb466a80f301a6309c61e413d8d0a28945c186391c26154c4d0891512da398c73389ed0d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x17c427d4e4d80b6017490f4e018e8e201268fc82f1d810fd623a83f4923700344678b7f1235303e2e48068980f01f43e1443791ba303a19fc00d1c9907ce034874721c507b6006891880fb1f04034807d0f2607b43a3883f201e201c9fe836b206507b60348d1f0e8e01f43c98a270e1e1c4468687950de207cc35f833f03da1f9c18a8437002e057420c8d15100e20142f9895f270110de21b8807100a43bc2f981290202163c3774437813a4bf423a8e4c83db1c443c98747100e20149fe85f30b121bbc0f690ee867f1afc3a380cb28f63e0453a81f106ee20149fe85cf25960034495891d180e23420f9c68500d2347c3a3807d0f261c3c38887950de21b2420f81f318e610dc00b83f7007215bc19f4df9900e4ff40fb4bc78c16385a21bc0390ade10dc23a86ef21de201a21bc3f7067f1134527841c83e71c3c3888d0d0e8e0cf4065947b1f0229d40f88bc706ee1dc42cd880527fa173c965928b14fa00344958f290c12247446192b917ae12142828639112901f668f80690e8e01f40f98819107e3cec21b86bf04fa1ea419f805b149e13ea19fc747103220fc90f833f024e22fa41fc36d0be6202a21bc0691a3e07cc0c886c9086e00e42e4805922ae1d1c41f86e8886f07cc0c8807d0d92518403488191a3e1d1ca44805f09a613bc21b8df9144e24a440c9141100e20141b585cf001a3ca4428860883e701f468f80690e8e380473b805b00b2455c3748e871c9a02740f980911c993a1e79d85f3262a164a41fd0ef107d39de034921f00d2347c700807d0e8e37e473b483f80d240ac4038d5f0f3a20fa73bd1ed0dce4d1c23a8e4d236200342f985929ce322e4572891a9ccf14141d585ad271e25647334e4d9172246c4288ae49c0301f403487471c02016c02c833d019651ec7c08a7516360ddc37381f1280a11d448c4e0180d21d1c90f81e9236501f668f80690e8e01f46b288191c021ba43738589101643bc1b68f3a9c030d8c405858b149501f62cd8d1f00d201f44e78ae5137a380402d80f301fe445c53a91ed06ee45840088e3b801a247203ecd1f0b3601a403e8e3b1a460f948fb4e3b9c02016c07980ff222e29d458d8377283101f668f8d6500d21d1c35f8e4d1c7603f407f91ed0dd21b9c03e858905520b9c81581f721dd393635f8d6500d24b9c71d805b01e603fc9398b1b05cd38ee6b2921f00d1385e4e98ae5138138066b2921e912b368444a8bed15723a1a68fc0690e8e3e52689c0ed0b2531a63948c4304561dea381c703173a13a414f8dd70cb2147a633c5051b2d2cd64ec8b35133930f65c2898c984f0b144c64c1d83d2425260cc0d300e5300610f821b038d2cd659a89c6978f032c68990e8966b0d4418b828718cd053623284690839022e27f844c80d301a4361841f248e1a1491e808b12da245450c8a230c721c040a68a11166a268452c8157176638ea5ddc92705d92ece3f382911f192cd65088a23034a50b23c1c2cb13b905362ff80690116288c3808a190c7224544b692470d0a15d471d8b07029a26840ab8782829b022c50c806914462c1c3428e3b0bfe1c0431c891512da491c2ba828f029a0e14594c7e70fca082c075848b027a22ea0a6c08b143201a45118b070c7217fc380891512da48f4361841f248e1a144ee88270f8227ec9c585411c262ae41658af3165214e459a8841029a433259acb9d14d220c4459872909c61de2594c5ff0aea173c59481fd176604449a04b29973a216c2f248b18fce2bcc3dd832b109204cc43481588f071f9c3f283310522122c7c488ba827b1f9c3f2820b0b6e0ccc9668b9c8117022c034923d248e1a14458813d1e3e1c04504899923d61fd405987e51a0a398c39685b1084504f603486c5027a0b6c3429247247a022c4588f1f0e0225744828a090f061fe405987e50fce0d342d8831527062cd44e18cd3061922c64b2890d142a28348f486390a8e3ef465988fb1c9e446a14ac2950cbd1e0e50487010bb630dc30085b10b661e043bc87e7045e081c21142039e3e2832045c13d00d248f436186c5248e1a14101808b1162266450a8701120a25742ff92470aea1f943f38e631f26316c76f87f9062a03ac4e1872d0e560d343c18511117611f488b48b180d21b1409e8203248e1b0c91e8a150e02022c34287e50fce316c075872d0e561f043c1c90512ba3bfc2118a3b1c2e23ea045ca150bfe0e1420f81950d0a15d42f18701120a25743f287e701d6022c396883110fe22dc3c185110b72012472647838bc6257448287010fca1f9c045872d106222c44f98eff1e42138c865408b81d61dec3bc82071db2121c04542a18a32196a101c13d00d248f436192470f062eec2b285bb1e3e24344b2863918321fd466d90a30ff22cc438d9377069a1f044ce82a1138e080c75584f3165240449228028965315942dd83f116512eee2e785650b7618e460c8b298a622b44475c7c11cf11e0e09e8069247a491c3c183850d0a31bc3fc8b3100d63c7c48689650c72483c2a0853928b61eea3c1c06900d63c7c4b2923d248e1a147de8c6f0f0618e454888fb28d51e0e78f890d12ca18e439c88fb1e4106e60f88144827b01a491e9247027a06e20e2c5b10fc906e60dc8a1513aa28248f587010a421f9462d80b30b6216cc396842283733c7c4ec8a0d1e3e24344b2868518d2) (ReplayFast.packedGroup 6 0x42e43a99403205508d603482310f1601f411a85f10be641dc2f985f10dee3274603507793621e261b99102846b1a14034878b00fa1e243c5807d1922511403486851706352c9ef8ac709161c6c11a902725ed1e263e48a1313ce30fc38d9027136108c63c5807d19221dc403486850aea205c83b85cf0be217cc40082310f82289ca1c8789083e1afc44a8fb19706352c5de86f72126008c245831501d6082c1858b9d03a62dbc36c8fb10db922566488a1313ae282c4fa89831f6e384c282889517ad1e26364923b170647c48eb423180d241dc2e7881700fa1a1411887890d7e43144cd89d71f6e2dfa3c4d23b2196501c92986f707ca47144c9423180d241dc40085f30be2173c3c9879f0f121e7440b878b00fa1a142ba85110462107c35f88d5164b2e0c64887c9288a32dc5de9093158e122c07590f3164a51540aa8938a1e72ef4849820b196e4b0ca2f50e9881220da46acd8b19221f24509899b12c224244eb8a0b130632dc5f68a4702aa151c74a870b11a908c664886c9212e26c4342819105d62e0c118859b08ae12942cb93d90d922ef437b8315245e301a83bc0690f121e2c03e902720ee1f044d880690f12409c40b909a846b2e0c2cd8bbd0d0a424c10580eb062a1bdc17593df0b22115c36e81d3026208d40ed830b10fa0d3442690cda896252283bc06900fa1e2c3c490770d7e1a1485c50c58dee424c8e290c5203d42e681389b105d62e0c2cd859108ae324465b9445177a1bdc84993df2172008c24580eb0dba082c399893d285141de034878b0f12409c40b807d20ee1f04866909ba3ae2e0a83bc0690d0a1e2c84d881705d601f4648859108ae41dc118c7c9170643a44cc8991127a23944c78997178a2ef437b85b3080a0cac36e8b9d046219ba874cb83217336c4a228d4b177a1bdc5479093158e122c19883290dba1ccc0a78949217141de3648195102e32443b886851336258448489d71416279c19482bf178a398c83b85b314d22204871c119107143366a489f513ce0f949d050cb97064dca84dc59b00d21e2c03e90778f12409c838cb831361418e4c1903582aa2ea280bc92d139d40464ef8c6713213f9638d87551256003c00680111f1330fc4684bd993e630fc4ef482fa5c600445ec478b9f1201f4034882f0f16233c689c4f90bd24be48fc8d130c393c865f08c3e8f1701a403e8f89105e3c84690859b0bd220143c5857123f13c86034882f0bd201f42dd8f20905f01f44178f809f2b0de44034f478f920a1c15f83170f76402c80b482f9e8e173c288807d105d3c863e08f209f1301f403488171f0214440348f890b9e01f440b882f8aea1f0464887c90d0a20bc20f86bf1b163e527d3cbc10f753e5665b8f9526464a7437b86591916266a7caccb7004626344a29455138920be6908a2d11921f8c96191510f921bdc386899b1212275c4e28a0b17523b0474d882e9f1301f403488171e8e3e06690938f1f6e1bdc85789cf2186274a7a3c7c100d201f44678f218b2602e4815834d217a3a1e59d89c5151a26e2467c59b1a4107ce1a6902a80fb01a43a3807d03e61e4c46785c91d0d3bfe09186329d0f01a441f86f1100a17c481a891a9c9b201c034491ba1e23e4c72e48cf83e61c4403488cf123617a4954491b80d207cc3c988cf1a1a032c53a87470de201f472688050be217cc48d93e9002229f472e800f10a2334248dc5f30be2166c6938589061a2a641ba92cb123539360f98d0d119e032c03487470e221bc403e85c305da293c2cb85f327d211d46038c0f86ea35f40384c0794fa291c72e48cf83e61bc403e88c9a646263452389b883e707cc60780690e8e07cc40c883f180e01f472688c9149e20142f488cf0d7e347c73bc8192069347e00690f11cba395c72848cf80d220643a386c91cee09f43d448c980d220647268747107e3cec2dd85c3291239dc277892f107e2d1c405836b06fe07b20f9cc0700fa01a43a387c90d0a233c68f81f30d7e3a1c1fa8a4f100a173c2f985e927d23cec51688d1293222444644e878e8e16ec88585c11cee09e43d44d1f80d201f460388cf1d0e3bfc1fa85f31e7617a42f885cf1c9a1d1c68f86bf25be3cec0b2834307ea01c47908f47243d3c861a18747259e201a68fc6c9145a13ec3d482732586347a77fc747125d3a1e0348e01119f301c0c8807d00d21d1c40b879d119e0d0c79086c91d0e173c2f885f310023cec51692c31dfe0fd48568d1f1e4f01c4793805f013e3ca62b985309e4f1e7c79381e327b5347e3e48f29001a43c453e8e5d11a2223415f8aa51d36398c68f4eff8be617c42cd910b0b124d4c7bd4e87919e1e740c880690e8e3a1c8538a4f0b2642b477f4f7b801a00447384f2180d201f44678343102e301c3a386bf1e4217c42f98f3b02ca24bc1fa92df18ee01c4793805f1e8f032404f92fe9e4f078c89e4f21980e31dc46780690e8e3a1c8538a4f0b263bfe98a8f3b21e53a1e03e88cf11ff166c9d748cf80d2205c603807d0e8e1f2434281f30d7e3a1c2e785f10be63cec51692c31ef64fa41fa88d12932232646788ff1192223420282bf0652237476fce630c723a6c337829b025e4bb2743c74705da418c0f486eb25b611cc21bc373280107ce603807d00d2362c0f9910b22724fa41fa8a4f0be6526479d88cf11860ca421b4e779c02)) (q (ReplayFast.packedGroup 6 0xd0c0ad8145036e51ca220cad108821116084880e888315942dd90770f8217e42208445101e368c37887190c5e0d344af821d044204440e382b91f2645c44dc4fad80d201f43628f21105a1a141cd8fad142a42164e1870121353eb6342880f0e361d7c1cf9085214e164c7d680cf018a11b4372806f00be4d3c0b587c918854216407875f073e166c619859b0fd20c548858277210a1b9411287c1028e2c1c9a450858fd20c542cc8103075e0b6c48dcc3726910e7e008800d001e006438087c112350e6e416836b06da0e7c1cd8011001a24ac4ad800f005a006431c924d23413c86034807d210a206c79090f39a863244467859108ae432c3f389d50632270a865c7e719461b5c38e90bd938e42bc4ec5085a10a01f47908d430d8a01a485e9097218b475c3f250bd9a861ffc90589b10fca4f349db90b98e3a4f7a842c07d1e421c4c0c88d430d8601a43429085101e13249f2508580ee41dc64887ff2416421284dcf930f822662842c7c920ee350c20f87c1217a325490d8f8d80461f9c7c9832f128a3e344e050778b762b442b292150a613c8603e80690eba11cc79089331e4f128c2c84f2188e601a43ae86e69ccf43245074e5186ee4f4c0374e4d8b2618cc08180ed25c5344e064800d08ca017a5ddc4950b312c9672e831f21e1038662493ac80fb01f403480e1164a324c5dd8a1d06ea285c31c89690d0a301e2ba8fb097c3276c50e86f7148e267a5ddd23f1a1a032c53a4aa399261d541ba8aa3084a4fa2592c07d00d2038483b89b494bf11cc3ca9431149d22562398bba81c301f403480e1112a40ac649875511e7403c4da489580fa0384034836913691e5668691ec81c301f403480e10bd2205c3ca902a81c301f450789c913b60c64070903713f11e863aa88068f2b26d4118c37b06f24ff496040e181c201f493889c881c301f40348a1d0e8e03847008231100d0d0618c90af05f21bc4584423180fa01a4649837913690386034807d01c228720f2c379258103863c987471392276c18c8ae50b360fd407085f31002324c79d81e5130e24b40f9c7c1133d07963ce8793032242b435f87c106863c9a070c5930f8202e40f9927a80fb01a4070881903ca17a45a3807d136220642f4823083cb0384034834106c607943428a2700fa32442ba87952056173ca1c8fb08f2b1a1440c8c910ee2284c4b0890913ea282c7db93a1164a384c282851d07ca1afc55c898317da1e542e7860b210a18223cacb4713611e2e1b6903286831f240f2868500d20384513807d192215d41a087c90d0a206437b90931a962e0c5de9007271e122c18a820b06460c7c73389511326012c450878b0d92107c1f489a91d2a173c5a3478b903209f416d909b06d20ec21a0c961121227d45058fb72742271470985050fca0f7c7628f830e1a0a2c52e4235869a202a0f2c1e500d2038411a85e900d22064118423581c21e2c1a081e500d20d8c1758819070a1a1437b90931a962e0c5de90070b36122c075820b0f2a17c42f98235252600440078e51112205541994795a7be1c6c405478b80d2038440c81e50dee08c42f885f3046a003448d8011001e2cac48c423580d220643aa82348683079403480e100fa324434285750d7e28b446a87c106820d8c7d8434180d2038440c87c90d0a1afc0f286f7046217c42f9891b1fca08d61b58e4c84632f849ef41e580d2038440c807d0f921a1450981e50bd2515c79089e683cb01f4034851119221dc43f886851416151c0f286c9083e1f0450987c913062fb44848961133632dc16181551efa015c483870b14d2012c46388a107d20f041de8ab90e7e19aa0f2c06901c2206403e8c910f921a145058a130d7e279c61f8bc50e361f044cd8257121225844e28d050aea398c41d884d10c221f416288f281c3225403482350462038436490d71a25038644a8069046a17a42ff878b01c20a3c175807d19221a142ba81950d7e2e0c2cd8a5f0a7647e43ca87a109ee07941a04a5f8f922e0c46a8bbd0dee424c6a59007116123564ae909d129922c6245820b01d60ccc45d851311612256034878b046a17a4603423580d21e2c11a807d19221a14513889511aa173c96185f30be215d45c18fb10b360dd49659161280a214246ac895046a1e2c46a8068912b297c35f841f046a1a14513807d0ee242e42e78894a17301a43c58c0780fa41dc4d84a5f80fa01a41188235164a1e2c52f85f10be61e2484d4a5f80fa01a411a8b250f16235683b909a846b1f04070c06904621e2c03e868511aa301c11a841f0d7e1dc464885e9144e173c85c8d8b0be617c4070859b193a4a4c72e800f002239440aa891d11ba3e149ee40e18f9250e49e880e1133227cc4ea8a09125636c437c8505044e49bc29c40e19b164f443e49439218a1be42828bb51a462ae41ef80e1132e3c946d88a5e81c3182c30480e109ca242c45989711b6229a2862c9cf13e2264c80f897b0c1618246d88e37022e1214a2f50b99b161f24a1c8c911426266c48489d7141627d44c181551fae141471b8907157236441ef935ca0ef0dcc8154c078f1608c4034902b06ea0dcc1bb93fd20652d0600793fa964b284c50589f513ce48ec20283e51682180497548d580d2301c2f4868500fa08d435f8511083e301c2e788d50aea2c92603c685046a1afc034878b00fa) (ReplayFast.packedGroup 6 0x2762789cf1326ba1c0482d8c9f1375416e38093229e274d4c4de4c6d827a4fec360853f0d0a31b482d938927221e447899370a723406c9bb84fca0234e44511901113ed416e8ec939d0a5a3c7c4f491cf20b531b609e93fb0d8214fc63653fb8a7e3e2462553dd86ca0ac29c8c6391e3e1c044fd8b7796ee27b280bd39126e24764907899d0c72365a636d3dd280e4f3480b8c6d13f5312e9cc8f1f18954fbe4fb8c9f13d14f962518718a7bb405c61b8a22a7b70a041db408b806201cc04553d98a5a1c7450f5265801e49929ddc4bd092213f29d9c3e513d94eb63e78c3ea73b27ec4f683e51a994e4678f89fb18da27b29c4c46d0b7a16429b8d21913954d769e6908ea6a727dc61d89cea3d320545a350178fe201ac78f89e923d2248229fc13d0f7a14fc7c48999027a1aec2a6c9e51f6a27ca29fc13d0f7a04f429f8ab70a9a18e44e591d927161efc6cb89a08a9b04f43de854ca023141431c87cb1b2e1e42442c97b202e264a2a6c53f027a1aec36686850aea15344768945137a26ec71787bf110a26322a6c639027a1aec3e587bf20221af42a687af07ca323c5d689708f5f25ec4c9901f0f5d4d0609f802ea5db1efc1ed4f898f7e04f229fc53f0fa604f229fc53f0f7a04f229fc53f1f12427e5048a13218627ca7c4c13d0a7e3e2435d868525da427c4f394071705427e8ec83e523c6427c50592ff8bb22482976c9f113f641f69498bce8a7f04f43de813d0d761a1429f8a1313e64c0c4f2453f827a14fc7c486bd0d761a148ec907d13da273497689baa0fb476497f9303143e24244b0898313ae328c5f6907d1c5e1f9c38587bf23b24bdc15d91b4a6070f946a552ff939e26f44fd929318b94bb69768c5c96030f948dd453f9f1204f435d86850a7e4bfc58089aea5ff2c04981453f8d0a04f435d8f890f7a14fc64892ff260626ba97fc36506ce003c0068011123a234497f88d2a607476464889b7272229444d3453f827a1ef464886bb0d0a14fc50989f313ca4bfe37b8b76a5f30a1c3c8453f9f1247648fd813d069a1aec342853f20fa1fdc4f6507da3b23244528453f827a49f43de84f100ee1af435d868525261414976853f07ca2fc42cd863302460e7402f907d23754bde86f89a0a5db279c39789eca52727d439789faa3f716f42328590a12f2a3c5094f89827a204440287550e364ff440486bb0d0a425c1bd81f722ea24ac00687cf1f11425e38d86bb0d0a472c4d78c3f134d29ee930836d239624ac007800d002241b4468483f8a8227da0f2d26f107d04f609e8a1700fa29ec8fd8069027a07943ae875f25820db403e86c5212e26d28fdc13d13b601f44e490b99876288253dca2121722872436c86d02b1079609e806903ca04f4342807d144229ec50e86f3142e1c749038c2d23f635420f2c9b52526079253dc13d00fa01a49768a7b23b64baa979c36b06da4b02976ca4f25d726d40db918b03cb079440752e793362ea44eb52df939e30544c752db899211e2804d0091e8d4b3605589c6a44301dc91052c986f2203a95cc40b18594a4e1bd880e88df01dc00a846f01aa1662946ce5d14fa2ea4878528b891651e2939c639133149c626684c907a601ca937c07700ea1da2930c81b168d494e40d903ca49b0e7c90fd2830b2134763ae8d1ca4174a0c8758590a25715bc8955203965640ca879d3af21b6202283bd31126d201c268acb891359140e28184191a2935463208d508d872514199439f88e6249a0dbd20b101d04f6034807d0d8606dc1cf86c5240643cc83b81950d0a487c09e8f211011488e9f787e49e43093c3c5413d8bfe15d409e8f20a43f2d1c404824f22ea0dec8d8520380d206dc40250778b762b4497992f9020641da8fdc77908ae0fec26984d0a3f31c044d951db88e624ca1cfc1b700fa01a44048805049e0e7c8ed875d23f247ec1b6911b8022446a8fdd1d7211d47e68ba837b2235476e6a18f810fca2d1c8eb439f80d201f40db8809100a093c879839f06da47e2879c75d09920e6e6a193e4836f01a41cd881b00fa3c840db90f29e4328544ea8c3b138506de034839b103606dc03e86c51e421ffc2ff81950d0a15d484b813d8f9218e4563813d211d3c86034839b103606dc790807d0d8a0654342880f0bfe1f242ba8639158e423c2cd90a723f246c41bc813da3b626cc3808b07221a42bc7c9848b129204f44e751dba11e271c4dc8a4923b547e684790db8b36436a8edc6390f92271c4a28f97160e1f9c458910ca36343c453e8f59215d423e3f287e91f2e2ca6380831913b10e6e03e81b700d20e6c3ff871b105a0e1436287c90d0a15d470d91a7211e4f3475f8edd0c722b1c3808b070fce3e4c8868c690ef22ca40758e90a11f1a1484751a7a71e45c67cb87e4a237003484dc00f1eb221443f2508f8fca1c04621908f13653d66006800f1eb13e3610583329c3728549db8c3694f711b453d41b79e4201f43618069036e1c4c0c88e1b15a241dc03a81090ed2203a70dc07d105a06dc6a18c911e421b0c20f86c50f921a141cd871b1c361da41268fad0b22115c3e08b65192a486c7c694369f5b350c63945f986da203a1cdc07d1e421b1403486850736203a220c36b101d06de790807d0d861b140348fad103616ec2c8846d088216ec2c890a715a21b84372819120ee43ac06787c100de))) (q (q (ReplayFast.packedGroup 6 0x3e6e7cd816698c31ab46305087821a421a929c7cb24a52b763e48adca4671dc491953498eae204c40285e90bda201c086895f0d06258c12386ef240a125c876490b8d1a242a72fcda11cbd1c0e3828702a63b368452d44d59b4213528bcc2bd22f13d7e3e78f5e9b4b401c6d24dfb9dba37ea832c54720c93b560428ed49cd3158c7344b4b90462d2a114c083045133168038cc4811700b404553179a3a4da27cdc8d71f354b2e3e68f9c98d31a1c63446c391da1b0a7c7c0831f1d46161af935880530044014508780ea461281fc6e3210d1886310903ea0f3207c83c528f8f923b8a026c1f1009931be3448c6e8ff71f2c3fd4f5980223d62850c6212141297e2f88a5ea4d71f347274c2b8f9e30aa929c68d28f9469632091a494a31f3c52851a18d3646826c3c0591b0d336e3e58cda981f1d7c607524b8bde494a635c27718d548ce33293d8a3d34fa454051cb850e4c5a1bfc37f214d466608692caa2131f248cc50498a8a442236fc4f9209111fe23f86de9f5f132c20b447180f211c2180c7c106013dbe23f8fae879f0f3c7b750558446415286dca69173a28ec86d8a628b5f026c2d78bb4a36b02040418392a0130afc18b895111f227cc4fa920d185a29942059008a1b71ca40b8866ca0b70a247a447fb86a61cec3fd501799221eea808c9d313ae3c4c4e64f219a722692789c6f31b3132ee3d68d1909f5312e4fd89dd13964324508493b8c8624ea3bfc4e30efd2eb6319924b0b292cd60a382a894ef0c5c447c2871dd9221657289a48a9b488440742f781f2043a16ec81d0ad60bdc3f040ef81de2214410854d027a0b744e19371100a223c38d939085bb03bc442854d14ee27cc16e854313ca0f945d642dd904204f42b587e105ae0b7253bc0ef110a20842a6813d14ee0b5c3f0856b23d23d3c8084a7781de22142a68a771e9e472c41089b31e3e1c044db8f99100a1c6c79084c90b22166c3df8f1294ef03bc44288210a9a04f42b587e105bb0b7416f928e911f20842b587e105be00e47cc8b6324a60dac447839908a213b4008926a910b1534077888513864dc440988050e3641b44dd856b14ee268a442c54d166a22142a680ef1e9e312c4099010989715343df90170f7e4d7440248858a9a221459aca1518762752442c0ef0ad615344428a77102647643df929d24864c8c3788701166a288a53bc54d01de04f43f087bf05b2312c7cc834d20b522162a687bf23f24c8a2a6c0ef103a15344428a7705ae41e416e82df192a48cc53dca7b133129de077854d110a04f465d82d305b229dc4c6897500aa26ec2b590db05ed29de2a68cbb05a6221415c8a770f2132ee65d89a285ef207427c86350c5a03e4941812500ee01d417b87ad0f561c443b74885910a33ce16b89a8910b26f44d482d305b222122a6c0ef027a15344de881d0fc215ac4dd83e50a762eb65d68790987f1f3c71791b494f727944c08055858201522a6c0ef027a20743f08c3f14f647642b5803b0f7e1e445a5854d0f221efc31c8c670f5d2d2e13e81cf03a204fc8838167077208846794a7b8ad620747cc8a8927fa2d2c38d8a7a987f03bc65d813d103a1f842b5853b0f7e1e4486d91d9187e24144ae89d514324e347534c3fa63a29dc15e8c3f139929de94e828714ed4c7647c8951139e27ec976c2bd2865436e40e8f99156e2a249fe837906f63e2265dc0ef23961efc86d898b136e2694474894119763a9a86dcf9915121d543c8837d21b63122077c0ef263a47a497689a92692504e7cb8b8913814d26077931d102a1e44404834d100a47a459d80b90b321324790531d8f7e4bb498e8a0d13a629244cb531da5da356c4e78993149227da976c0ef15121d5455b881127fa20247c4836d1f01414e4dc89d7253a2efa7c4c00d00223f2c96d805b092a51d2077c0ef1f12080e504820314213e260778e1b01de1efc7c489fb034a288a7c4c06b0b5a3c7c9a44ea7857a0822077c0ef141228443e58639138227c428287bf1b2e265a61ed3b7263903be3df80ef187a356e2d693ae987b30f44de8dab139d30f64fd89dd1fea2682077c7bf01de0b7c16b8d5b135a504c2d68c3c81df1efc8ec80ef13e2282408a86391dc530fe31c83e50d1630fc753865b0e36414a077d1d9103e3e243df859301de334c2d689fb282609f487283b681df1e4407792ad98061e42077cc491379029604780ef01493e267c4881f0b361efc9d74f899f121e443df859b223a4ab471689bca55b38b49564f89a3b21e443df859b027a3e2416f8c3d180627c27c4c7bf284209f47c48d6525da23b44a289bd139627044ba85d90c721a345f68e1319b62f3c71789c50e361ceca4691b6a5ff26dc97f89a6a8435064a1085cca833128ca0c542181fe03e41dc541989361eb261ed41307b6482461e541387b626f2a00c56d0fc14fee4cc8993193e26429f7d3ef14294d4e4b88cbf131d3e261ed89c298db27b49c58bf08a7f270c9db8c48827b04f47c48999027a270c29f8ef9142904f609e87bd1f1231b464a89a9246718e48e58ee29e272f6464f8c83132131b6636813d1f1214fc34291e91e263e64409834d100a4d74360905ba6a6416c4ba89b9246626329aec71b26ba416c9c8c9bb20db1f3c836535da75a27a2789cf130d824d4c380905b271e26e4668898ca6a7271c4c2899d125a) (ReplayFast.packedGroup 6 0x258452d548980ee01d4068806f074e07d424a8614a90f09cc0be81ce978f16b408c8bc6a1eb43d4188548586de48daa3ec6f71335517e13981ce8327059c0c9449988a6114424c84fea85328344f18b79141541062cc90410b254e7e509899b1842260a764c36f1d914bfe4c48ee7143d4ace4c589b113663b9c4b95011a022276207dc0fb014d46ce4d78cdb136142ce1b783710051427e10f81689cdb08840b4485184460d2a0f2c2231509049e4288127103e1f4463392b303ca427c0f2947d135a4e7c4db41e5a8fa26a4a3e89ad0fa2319c428812723b251f44d789b70b5a14f440f85d925fe1aec5e7871b216609ec8db805b0672517c88b412790a21f4463391b3290e20541b1880903ca201c2f88e110ed2521412189a9135a049c2d68e6c824f20541b183b1076e0ce409351b390a21f446339487102a50a453a91b2a90f21443e88c6728ab51dc994d329136d4acea2a92b2a90b0b5c422547d90a21f44a3b8c66a8f340b4819547785ae2c7a428c7bf10a14ace9fe91b3a8d651d2555c45f08fe2aaa349c693256506fe0f8947723661d2400780d1062206fc83354778e9607bc8d94e5194ea003c8b08e5080d701ac4f94a858e324f9454248db91b62732a3ac95b175640caa39d02713651ca61948729236a33443b987090e0e18245348e52a8e33cf40fa49538f9e254aa37c0cb062551ae2f9946986ee2022a30c8a50721471612c877a90a321443e88c67238a26644c98997133a3c7c4d0946114ea50a46078e5ca8c3430c4cd4c0f86ee394253acc0f01a629d2728c0d126d601d42f98e5128b711d41d34c0f8ebe07bc60784750ddd50a62f8902d08e61d7452685991aca4f9418486eaa7e31a1c31c87cf14a219ac6f293b788120fa283eca1320fa24aa8e2d3b710a24fc44ec870123894fc67fa8a4914194ede4289428a70735949f2507d86ea1d7c7554c459a1e3cf4747809090a31e444289383188a4fc42e7907d23da1bc48e2507da13e41f49db8ff519b6282a9f8c9fb14224e2c2d692aaa7071e444288c450fa2319c3ca935d213e4e0c9dbd46913a54e0e3c89383151a3eda9c1cb7f0f211e5623993f10f294d764fd8cc31421311642887d118ce4d742fd92411a1e042c0868d2706263cf42cb834b00b603ec0488c44a6bb21448ec87910fa2319c90c935d28b651849c1946528d627549db8b7ea8d751ac4e98a8d141551ae7fa9469a792275aa32c9f320fb41f44f8546192b63c3c15b945f8bb22beaa2dc9fb14224f767fa89dca6bb1f44633921926ba40cc9c189af135a4e7e9e489b0a70748fc3888d0d2272349c8b3535d90a226da90cc07501a2164c2cc84951a4e35942e6831101fa2bd4622cc4508f2005c0fa4c4588ea07c403748518f221f446338dc910224ff442885f3001a50cc008800f11ba3112428c8111b92202455b916106ee003400888d310a22e0a035c06b13f5399e68691fe98cf48646338a251392477c4fc8a27142e481c2828e2f141e25a448887f91b224e0a633ce672432319c4cf8b2b13691e8640c935d27fa324c97987a0a6bb206440493fd25e5399e90c89c91cce27e20c9c1d1039a08fc0c94e679cce276a90ccc670f21470e57389aea2eb0de4a265145a15e470c3f2502586f226a2633c53f13f2285c4e486390a0a481c6cb47af988e1be422f453fa6ba14fc3d78c670c72270a633c5e70bd6319c31c892b204a3bec5be89aea04b24ac4108275135e0b5c1b28c9121420eda79fce9d130938ee16f86c10fc1319e2f491d90b9e18e450c938d0ff11ebe9ae853f0bd247643d789f318ce270a3d7d35d0a7e17a42f385eb0b9e1ebc4e590f11e7e26f4878828f228a38ec64a4f3f939626f479f892113753cfe90c89b9204a2c3a71dc2d727b937e62b58f3e8f5f4d743d7853e98b31aec6fc47af851e17a42e78c5922ea1eba6fcc56b09f20024679c03920f51ebe4fd806b19e600ec3d786bd16970b7c5a5800899e7208435d856b19e61f8262cd1d922ea38ea587c81d0d7613e4587453f98b218e429f4cef903e0b7c13e8d1b0bf604346774ca18f5632843d24c45988a29f262cd35d18b227cc4e185051bf247646cb4df99bf227cca2d89c29c5b47646ea4df99386275453b89f298b34d746fc8c591c5a31649cf9175a3b2319a62cd39f23b245d42e789f718b227ea9cfc5f30be245d49cf8e2d22ea17c42f9945b273d388e1b58e22a8b717cc2f88287063e38a47878e9d135a2df44bf539f902a26f4a19836b100e1d7c4fa917d13ed45d63e79175051e4e7c633881f13520f6c13e86bd1a3642042fd539f8be217cca2a903305ae0da49cf545586d65132a19c00d002250ca6fcc7cf1bf1513640887a0a86f0034008800f11a150ce007891ca8631c744fa4df99bf24d72a16c21b0f5137e68ba8c671bf250a6a1489f6893b127427f54299492273a6fccdf922eb26f4716d38f1c5a27026fcc5cf1bf245d471489d31baa28428bac5cf1c77273c6ea89fa9bf33e0414385f10be63b8c4088747100e26a43a38e351bf245d471d535d81de285c31c935c846308c44da535d81de4d744e453e99392276c18b82871dda27e29ecc4bb095a1df29b4c8171c014d7614389f90a0a481c3dd4231846220229acc70502ae2a825d9c021176539a63e48e68a0bf3afc82f48998de6226298bc0cf262d)) (q (ReplayFast.packedGroup 6 0x443a207c683162a050c97a434593ae34e499842dd935a36644d342a78d02384433d40ef8d6e105c54a80ee82c31324262867a824f19f4266868081df105c01786808053049c01488130bd23e64077837506ee05849fe947482c300a409385e901de3e6440988051ec605842b5940309da132431a94490b31058601487bf024e17a440980ef1f323d8c0b041c397ea31444c141618bd2201438d837728061d7426484c31a862eb4a62859b19a24fea014c7d10f2214fc093802928ee05842f385eb0386316499441c3a9521efc9948b4b298648dc16e4161805251dc093816120f24ca20b0c02928ee1efc093816103860b743ca92a90e220a9c91f836120650b764d48b4f16010a9e7a79482838751540144161805251dc3df812716964ca2014c7bf024e00a440e81610bce17ac15382dd0ad61aec27c87e120f60b8435d94b529ae070a16ec2a7024e05842e7802923b2531c4db91b315f648da153c12702c2179c014881d054e15ac35d84f90fc244d483d42a7824e05842f385eb295a173c01494c7290a0dbc1538b4f23b21efc16e89f325262f6216ed1d90fea0ac415c8a7b2661058601491d90f22049c0b082dd068a103c5a789b7134e26a44d283e524f23f6c9818d4b0fe6110a207c345024e00a416e8161103a47643df86bd0076103c1a689b7083216fc94182790fee1c6c3d2822110a2085c0e5831101a246ba20cc6bd103a164c0689449070246bc31882731e11103e35e881d0f7e001c06880cb2892103c81984f1296618d494187dd04f207441108d18881f09cca5b87a519e252e438b4345824e00a416e81610f7e1e441a2840f08320d3436f859b0b1a31b236fc4f100f220742c8901b099245722c6d1d90fee2dfc93393728833049c01482dd081e0d1403c94c1056220743ed87dd297d0b7635d82dc881f1e448ec8127293a0d14207836f27a6001c014881d08360ac4a2487dd0c6a18c415b84f70b1a060c1fc83d3005d103e0088a7d001e458c4ad800d292a223444882b705760d341044345824e5274014881d0d7a0b74a5684f1068a034ca24863315aa16f4941817907f209e493887aa868b164c2cc928304f22d320b0c029024e1e547a7816125521c4491f879520664764a4f920b069a07a438886e9136e1c6c3fb41618f7e049ca42949d002210741fb94ad0dbe530a014d1d90f22049c0b085cf0bce17ac01483450832103c9944419a1464182207c2d91d910d162f585e700521efc20c81ef068a4f0ca688fef207d0d1618583130196162c2c7885123dd0586994876d0eca05848ec8791024e5274577834d06de42cc2078345299e41821a2c127216613b42b586c11f56034c1848345186a13140bc8591269e4a0a7d5c5930b324b44262844a95df049ca4e876d0eca05849e98aef1f550d16276856b25aa0d142c6901b08953eae3c88fab20c34bfc5114fab8f7e1e446a19327151a4e7a577c2d923e245dc027840f18691db63df812715de3d3c3b68fab29a2093c81fc719044624cc81f90f48edb3d3c00393d30196445ca538851042a1db461a4f4f80ba16f489c4aef824e2bbc85993770b364a0c61992ba95df049ca4e87bf000e032c5778f4f26ee11cc2de9283222e21449634f4f805207bc755830b1c2248920b0c06b23b2049c0b085cf0bce17aca5780292652428c20cc36f22023aaa0b0c79102c23d3c6a1852d148e53120b0c1270f7e4a540b08419083650348534161a6a205849e18fab29a20fe40f787190442088c494922b212a24620b0d3d3299a52948308cd51afa50347088160a6a3528c9e18fab29a20fe40f787190442088c494909526a1528e9e994cd294a41840f88d7d25065034708934ea52b049c3df949d20c216fc94181e9281a42cca5593d310a20854a539294a81b4a0c0f485bf0b7a528c23994ab10a21bb29f9d3f306160c4c10d940c99e720842b58e3b19e5070e35d81c320661eac3d6824929b33d34428830aa96b3fbca5a8380a9af1aec0e190330e961eaa9e1c5bd08da4f0c7f78381048e1bba8f7cc4d07ea47baa6ac03908a9534e50a8a1b2943190436c4fab870217ac0688fab2942482aa68d20525760e0494185eb2271533e29687f6881f13b42078e0725a94f2e4cc93cb142553362f5949ea44b4f4c03c94a700e20586912816128df51bc10a54cb89e2179c3d5827b073a4a0c3194b019602269a53dc72f14f52d2e35e803b16955326a248632a60746cc4fd89ed2606287a93cd06d135d31b64fd927918d9531e2e785e70bd650dca198921125553164ea906d1399530ea4a94372866015472e54c184fe084410d830aa97f13c468c862d2506415452b54bd8442059a88fd11f00bd52ee94193eaa973214488f54b780ea01e41248e1106260c2c0e580cb042952d612087aaa96718cca248592a9632a040f581e127d601c2a57ca19271649e46db89eca95b0b6456a895f0561528e1a691d923b61c6c3fb94a2a9574a0c60e8cd5294952a61af9032a0c32a042c8937722725294007804d20c2087c3b654a788ea429c9419055258d529661a8475214e16f41fc8933125249c420d54a3943241b44f654a1a57607a482a83109e9f28647a7939ca93f516c06893d326d601baa2dc07500ee516aa4ec0d100ea0dc4739549ba3ae1fbaa4cc3631011525e03b9218a9231c04511548d9212) (q (ReplayFast.packedGroup 6 0xa40b486af0a7e0e5c01794bb000e2bbc1d383d114c12bbe357807503c22b4c1854a61800e00a40b486af0cf60a9c38d80d114c20c32003c02902d21abc149853f072e2bbc01794bb103a086c82a87a50e361d4400880d1000e29861a6837119721fdc4db453f8e8a4aa4207c1e90e221ba210fc017002601d41b0876b081d050609f8141043e1a0a24ac13f028219f410fc76d061505a629f80170526125401487bf1a86410406893e3043e1adc35a816900ba13f4639901a8fb3424c62c421f802e4104068800f030a07ac9f187bf0fba2b4c20c824306161f6410f882102d20b7c0e787e1087a00ea3ecc0171a4a11e42c885990b7e0344636453f852612540148a610e261adc3df839702ca4f5c3ec94bb00ba3db419b928901a2507429f47d98fb2298229fc39727ae1adc3df81650e2616642c983d1250614fc0f092cf061d1f6657d80290d6a125414987d30fb243fca24800721ea04149444afb80521ad414987bf1a4a13f418a8fc72035298624a829300521f743df839700622bbc1e884110b3616f494183a700ea2b4c530871315f620847b691252286059257dc0290cfa1efc57d82b725652bee121803b296d29860f087bf047e05fc3898165181208922c6c9e90e3e279a24ac0290526163424a86b514c24aa43e987d921fe041400793e30442014a530d49f0ec912562c681f1052600a495480590f2229841a68ad306e20d840688311062a29cc10f871b028a05ec65c849494c3527c57d822127c51636014858d0d6a1adc1498f4f25521efc5308c1d15ea1d6ca614c1d95023074006905500a52bd649a84751265298695480590f7e29822c6c29300523d3c95487bf00b21634530d45b00de029c57a458d95a64f4c017847500221d6c49944958fee288c4ee8db513110e5e069858d15010a4e01484950d5e0a4c627801716d2298403b874f024e25bc33d8187229a0e0440f87ab072e5002203c40714c534e669385929a4b016c6924c4f805212543578a610e9e058433d8599082a3062530c495052600a43578a60972f35942e681f501fe4252580d1d707292a562398c4e892b0a4c54a849500523b845808d431a721ad492b8b9708ae0e549e68fb70c761c7c36b4b9780521adc5cb86770cea134269cc029073705841cd4c4f8eb22a625cbc7bf0b2216646b28309172d2d5e26484c517b92a5624a8079052600a45ab835d152a13240b08bbb898a3f3254ac495160216640698a94974b10541e94b01960200a25abc029052612543df807900ee0e045808a9501a62a046b28d271fd12c0668b8473270616422c6cbbb189d125614984950b1a0d841af800e8b1b00a458086b50526125400b80130b1a1db420b8b150d0603440a193c5062116360148b010d6e125401487bf0b1a003c9f18e6d00a52c06149802914c32b4c1b0858d8f7e486224ac293005212541b0835f15a61634944449580522c0435a858d24ae0a4c24a80d125120dbc5ec449580521efc1498b010b1a1db42cc8593092a359469384791fd20f4424d853e8b1b00a435a829316ae034406983090b1a429c9c18a6096af00a435a85990b26125423a85cd01fa2bd4037858c96030a4c0148ad30f7e525a569c2a712be2a2c33e476d849e1daa24dc24b0d050a4e14993d300521abc24d807700f21d3c093896f0cf610540398d7d02f6061c1fd876d13f627b44c483e516ae35323b6cdbf13522e944d6449b80521abc24d876d16d24e8c007476d903e4f4c01486af15a600bc5778d6529120a9c008841104ea1d44650449b80521abc24d8b69001e0344186812b01fe164a095c12b021d126e9e980290d5e2b4c0178aef0eda0f441d385990ea2032c33e85cd047e128c24d87a6805f00bc018868095df16442c980d1054e0f440184ad3a7a62bec3a28d0d126a032c569476d9aca00a435786810cf61d4470881f501a21efc693830e852700a457793d3052635943b6807700f234e454a8b01024e1adc14093c51c16351a61ac7d307612c069e28ce2952b00a49eb8a7b9d9628fe20a8a3e8edb0a4c7d6829300524f4ca4f938315f6014c35a8a7a85272bbc0148a810eda2c0461a93d70b2201e4264816108ca13145ee86b7224a0a4c341476d95de2a0401485910b26115c068876d251236649eb84790f7e4f8c0c2805d02d23e6c6738b65152a1c6c1fd8d9b136638546238a1e9c2b311c5d28a0a9b3352c49f58337061531b610a93e295df2bbc03c8077005231b435a841312de130c6cc93d31c2a005c54a8b5f20b938567658a409b332bbc014807900ee31b435a896f0eb2049c5408c3500e631fc67183151a86526a636caef005231b42cd83951a734e0c68b4c6d80522bbc5808c35150201cc92b802918fe2f6665c8bd898b3380c4f34c3580f201dc703859097b326b42ec8d54975b27ec4f689a100aa2622580ca810eb2429c6be807295df00a43df93d324322bbc35a8b012706349c57d830b25121f740f58ff095df2c042cd938315de0e52580c7910eda471a57dd3d3293e014c008800f00621b7a577d3d30052527c0298a7b802216323eec6810cf609343b547958d6e05fc340476da7a600a4a4f90a70b1a1ad436f80310ecb35f43ad800e8dbf45bc58a458d882e2c543ad909a8a7f1dac7e644cd8e3e27d2221ce1514210b7616e89b2883319f40c2814325ea) (ReplayFast.packedGroup 6 0x5c00784170ec635aa580c007073600a433986b50d6e1a142f885cf0dca2c0453a87bf13660d145cb89f1139e40bc4ef4b979a862de43ec897902aa2642580c01112b650cca1b801900622e1c5bc88d28ce7001c1cd85f100521064577800d06ea19ca20cc00f22c21d8c20c4afb86ea44a2577c6e5000e0e6c2f8802915de29d48f24aef802200ba54ac76300e2104433d439b8dca001c01487db106a0e6c53d800f0fa62c6253dc0290d6a1b9441a8029000e1f6c53d80111e1e258ca1b80190e361d5c78988d294f700a453d8072906b00a400387db0026034c540800d0b3211cc2328b968fb70dd470e439b8fb6003c0148a9507351f6e0038029005e1d945698e1d00211d963b084150cf51b960038f99005217a440983f99632500a149d0550f4d05960c4867e827f3494693940e81f709145974007800e05942f5802901f61abc09f8cef021a034403a908105261d149b58fce852700a409f80fb02ca001c068810d0d5e420465c84950b9e087c20c871b0525087e03a8c4e82cb00a400380fb0d5e125409f881f0bf612540b2800f15f505963a8827516ba33c430f8ecc81f7001c0b2810d01a200a409f810700ea03ec35b8f3d0fa61f6c9ed40fb800e059409f90811972087c2f580770b9e03ec1fc841707a239fc2cd8d6527ca1b9c38d883487f3001c0b285eb01f636fc09f9081021a034410f936b005201d433d86810316339c1fc806f165e024437280931cfe166c5eb43f988ea0f4c1fc8e7e81f7001c0b2813f021a034410f936b14961d94037809101f6343a41ac7f51422288c60889ec87f3127c1fc4765843e11d400381650bd600a409f8e7f1aca4f94373871b01a2173c20883d3093e507465c82938fea26da10fc00702ca04340688075027e00a4627807500ee1dac00b821f1eca10620f2c21103e905960b28007005207941498a95001d0a4e0148007027e0594149876503ca446c0f286b727ce131c2678d17073e062c3778d37150a0d7416b830718691d9624a85fa852700a43df85e705261adc35a81e529850a4e2f38ad3054e1d942f38c1d15f5059601482930d6e04fc00387bf02ca1f4c3ed883527ce179c0c38b00906b4a249f1909f2309059601482930e26064435b813f000e059441a93d701a617ec92093c527ce2cb40c54835947e17ea0b2c02905261ad409f80070bce4a241af816527ae105c8ea8b2e82cb04fc01480070bce4a241498713032220d433b813f0052001c2f3928906be0a4c35a86b70b9e0adc3c88cb902ca354c4db483586be47541e9849b8b1e11a430a42938052001c24a8292827f001c014813f0d5e125424d801716d2003c2f580d1021a343c9b587bf1a4e34945ea449b8052001c09f86af092a1efc24d87451bb6103c8db80cb106a17ac6a0483595a63074887449b8052001c09f90870d5e1efc24a8ad3093600bc006867382d22cba24dc6af092a2b4c00885fb0ea205a4121881d29b21e9224ac4cb099e19ea0a0d20f0a7104fe09f80070b9e00a43df849b092a1f6c0a080d1021a3fec9b58c6c828300a4003813f0f7e126c24a86b50d6e005c00793e303ca427c20b8140892b125403a80d1021a4dac3b58418892b2b4c00793e303d60794a378494893700a43df813f000e2bbc34286b7093631640f2883501a2311403784751cfe4e0c37381910ce624a241ac00d002220d262ccc59093700a457786b70d0a04fc003849b1a8e0796029875b03de1bbc2c781e521e9351e2f59245001a20d653e8963292a006438d8f5917e9126e00385eb00522bbc3df813f0b9e4a2424d867718da1f6c41a4c6d9972262c6a18a471aaa277224dcaef00521c4c0c8813f000e475424d8b2f28160c4a24dc76d09352bbe577813f000e17ec6368aef00521efc00380d11a830434622802f08ea39fc693830c988b04346224c6d95de31660039241005204fc003928901a20434627d47106252bbe014813f000e17ac1538ad315f62bbc60ec75b03de1bbc597847500612bee2f59245001a00ba577c029027e001c2f5829395a64a240b4925e8487090c11f867c82d30914124867c827f00a400393e700f201dc09f8a95030e0e040b4413f80521efc00384cb099e19ec26385e700f201dc09f8d1712664e0c2509405147e350209fc5e700f201dc3898191147e3504a028d651a4e07d484a4007852600a4003813f0d5e20743a784f102c21eac3d1821d243d05a699a8ce2827f001c1498afb027d05964fb898500aa27a209fc29315de00a4003816902ca1e440938161030e04fc2c8859b25064c7c1a689b71776300c266c4cd13ed2eee65c87f695df001c1498aef15f72bec2c884bd20352bee0038029052605a47d64aef8052001c0b2807900ee049c0b081870b220e042cd8c0919c505960148293000e05a403c816515de1c4c0c88a3f27ae034c9e9859906ba13245dd4aef805205842c885990b7a034c039841507a619ec26183f914c320842b584531c7600e20b2c029000e0a4c0b481650e26064451f93d71f5a2a0229fc15512f105961498029000e1efc0b48079024e05842c885990b3616f494180d300e610541e9867b0986302429f828503161c4c1fc8165044a15ac2298309226a0ac229fc59b03024ffc3c8416988e61d649264007852600a40b486af0a7e001c00b8b69001e034482040078526))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5423a8e8915e92d468e882a681db3d9407681e116a216ec2c884571f0e2024407881710363f025a8cb510b363f343a683949f9b2d442cd80ed03c220147e683949fb7203c2a68ad29edb203c7b683790302443c262867e9edb28fc1be4b519eca03b42c884571f0e203c38d874d1b8a3db45a84f878b2205847c34f6d83c203b47b287bd0b221e7c22b8f6d0e361d846e28f87101220b45c98fcf13d61a745104fcf8d42269a7c3c59302122b4a7b6c591101e3e1c1b6816112c53d9607681e11eca1d34815880510323db42cd874d100a3f3640c8d209edb0d342c987c101723a1e7438da29ecf2ef44e24f659f5a1ef436580ed03c216442c984571ece350c7b68f6510363e1c7e0c71b1f57490c5478ca29f0f164c2c8880f02120df40c08fc112c53db603c8e1d06d61d941804f6781da164475784570b261ef434281e11e123d944168dc50e36203c1b692151e5137166a18dc50c761b5a7b2c6cb17aa2024084800d1ec53c263de879f8ec63874402836b105903b6076874d0be617c40f0879f221e3d942cd8f089ecb03b42f9874d0f3e1ef42f481e11b333664372867b25fa0f34794479f81da17c42f98b9703c21e7c2cd8f0918b200345c188d29e133484688c81920751e7e07686b30be217cc0f087bd0f3e324c3e08d1e8f3f17c42f9879f082e03b40f087c10e9a39ec341895f048a201c40c8d108f3f17cc0f080150f3e2a6e0c8919b1e9a03523cfc7bd0bd203b43a685f10be62e5c0f087c10f3e201c125868307a24bf4794479f8e9a17cc40c879f10022a6c73d8683048a34468c788c8953700541e886770b2e094406a805903f128fe3b1904a81db03b43de85e9145a17cc2f881e11b320a9c62c83fb15361f0433e817f1a86314c51f8a1d130e3b9c4cf4a3f96a2350c1d688951322266c4b88bcd09c202ac0cf842c912b3e4c4e28fe125990eb698589c081db3eb434285e90be217cc5cb80ed18b23c3ca1b800d0032234c27081ed0e3632a2076c1e10f7a1d8c2f485f10be62e5c3658d43231a105c1e887c1002a165c06a8f6700b203b40fc83ad06d6368c3b2ca471f2626e21d6c807242e20b20f0c1e10eae29d40f6889519be0ddc4b141ed8be217cc4b141e183c21d341d687db03da40ac1bb88050eca166c78490708f3b28fc00847658b22164c54080cb060a0c247038963126a1314232916d00be4d0489e43ad8be217cc1d69475084b0dd421243ad8be617c45cb81e10e9a0eb44b18c9d00e220640698c4d21ea11e43e08d24875b07840f6874d23323164571879f0f261e743b2858f07a20eb4189476583220f4c2cb84a50cee032c688805e83c307b40f08713032107860f687bd0d9607843ed87650b762b442c88a8101a23d8e70384571ec62e5c0bd87611f813d8e46989351e9f1c6c54747658f7a07843b28f4f0b3632343b08397208203445cb92b09e9f1ef40f085910b262a0422b80d1191a1c6c3b08b971e832a3c469476583c21f6c51f80110c2b0ddc9d141e18be207b43de86cb03c249a40c88f87231a31620f0c5f30be251d40f687bd0d9617c43b1817f03c2105c34141e18f7a17a41ba912903c207b436587630a0246341e8859701961c4c41684a5224a09c4917805e83c3442c2e0858b03c2185441641ed83da3d043ed92d91d5e1d941d34f4183da17c42f98419a4620a9a0f6c1ed0fb63c2420c874d101e0ddc8878c9b02c2164264dc59b20e110660f68f0919361062784c7db204e0dcc3b0931b28e9326e3ed85bb15a216440688e0702c220d220cc1ed0f7a326c6468761072e1c6c6a187db1e12164c0688419286e3c3c00892c10d422ec400c4f0986c607b43de8c8d0ec20e5c3ed859b2746106400892b099371ef464687610fb620b4a35903283db17c42f985e903da1d3464d910f103220043e0816904860c4c18580cb10a23494736c4fb0f4d382e37b8a1c96031a843518978861f0ca414e4293a21617042c581e104de13ec149830e83db17cc2f88e0b160207b2705ce0b06c617a428085f30e26366462c86e502d2129470ad1250615382e1b1842483db1ef42f885f3083217a44168c9b0ec631640f64dbf943a282c61489e69b6b283c4cb8f7d12fd36662f885f31069354e0bf867e9937326c8874d4d901e042482085991a8f0f4433d4d4180ea203c08490410b32005c1e88fcc8a9b1d842a64d398c16182408b8e909a6f1d3454441c396a2070a693c379203133c61bc912883f707ec8e64c6d9e82126262cc5f10be60042622c5f10eba225261ac00d002200b2135c1e304d6094246dc9d913ae1bd44ec88db13ad307637891649823262c668905291b7275446d89d297ab17c458c4bd38d5e19ca577c8150be640f256ac75b209529ee3ac91da906b105c15347df83022b52372c16107a20a9a237c6b703020b6485d868115160ad21cdc75b0ddd0cf62cc859101e611ba095c007073617cc1bb80d11ec63e641868d39067a04aa1cdc00700520e6c35788111b924ff4339c74d221d0e6e00380290ce61b941cd837314f61f7c00a80d3106a0c342f89475229629d4169813e94f70dcc63f47df800e19cc1cd837300522bbc53d85f128ea452c3ef912895df19cc5774b01a8ea1d8c8684673800e00a440a83631ec644a42f894748737001c014839b0be219cc35a8b97160200341ba8bd2972f) (ReplayFast.packedGroup 6 0xa4e34a9324844b089440682931b8a34ac7a38fef0ea63e241b68e869fdf206c4024f47903652626e2c2250526203493080ed0f7a4d92655c68f0d2a27a2406c293044a03b43de880d13d6287450b8be71442205c118480d8f820a4c11285bb0b222b4440688171e8e13dc2788479100a1d547038109101120361498225101a16ec2c884570bfe03b428885752856371429d8fef195627a48be89909fdf50ac4b08a1b1336275c8988a371f264eac3839378995750ac65586410d2a4eac86590e70dfa1bfc46a83eb057e4de26e2c2930b76164456880ed1b8a48547f4d26f088932ee51b90da901b0a4c1128cbb15a203442dd8591102e3d1c27b84f108f2381c1ba880c9e8f205c56885bb299132ee3de8293044a16ec568859101a232ec07693649b8b16ec75785309977409c1b984c9220132ae4ea8a15277e2662112c7c10449236e2cd92ae844b1ef411288db1392267c7058f9291b708943de80ed19560a4c46d910b17de26d246dc2250f7a03b465582930b26034446d92c10ea6409c4da4bef86e63712112c7c10449057e13c815f03a11fae2698bee844b08943f580ed052604f42e0910b0b363d1c9d7881904f630cc65d4f47844a03b43f5859b211a50aa3f5c293044a1fac1828fac8fd708942cd87eb06e641c2760c03b03953a265c18a128fd703b414987c10fd537168138f3d0eaa1d4c428c0d128e91fae407871b11a22e0c83689e6844b37143f5822510a2206414985931d0e042440287531f113a1e40c880890a30a4c2c88eaf10a1295e3b28b3b0fc60e344dc4851844a0a4c2c980b90f8221441a68e8690a303b43de822519220a4c2c884570f92203c38d90970d12404c42842259b8a0a4c112830590325262112c7bd1b8a1f0414985910fd6164c0688e0701962a041758a2d01da115c3e48a57204e3a24182830925a61194767805f025a07f47a3827902b608943788da3028a05ac4d688d10d12324446a866f23ce1f9452385b111e23b027a3ca2d19222d3c83888d52516234456389b11d832ef437b8a8f0dba03ac9864a578f921d4c52b4e898526203a6e2c0ed05261ef42c8845726ca28a46e281b68fd70a4c3f5836b1a56164422b80ed0f7a203c5148dc58e3637123f5c7eb0eaa03b43de807d0526164403c8e5b0f82236c40782411b4639b63d386f10ec9236e3aa8375101d1ff61378e6c8fd703b43e088db1a86291c952473386ea20221f9c8d5192224144f28a131412285427086f318523a14654878125161c8445242938bd217c41f985c109f6442c2cd8e890f7a03b42f9807d0e664b043aa8fc104de0a4c4ed87a713920c6437887ea8e673a2407687bd00fa17a42f883f3221628b42f985cf0e66206413d8fc10ffa3282399ce8901da1ef403e85e907e6442c0fe859b145a1ccc1498d208e6717a42f985f10b9e3164495800d286e003c7878695080a234c44688911a763b04398873310610a4e2f485f10eaa0dd414943f39d1217a42f985f101da1ef403e83f325823f043e08be087e73a2407687bd00fa17a451685f30be2173c1f98fc1125650dc20286951a761c6c794d00f20650fce1f987bd0bd217cc2f885cf01da3ca41138c59001a003c8788a7d24a2234a794ca2d1e520f543e08c911fd2007c7f28a1312c2279c4e2899b13ae1a242028ca51a763d1c25784289e531f047948fe99fca27144cd89d7050e0afc1874fe58dee2322428c7c1192a23249d787e310a23ca60498f2890a328ac14e947c87e717cc2f880ed0f7a15d41f992c106ea214450e4fc18eaa206413a8ca090a327ac50b868b0c8225a47d843f39d121ef42f48a2d0be617c42e780ed07e620641b18c9d100e1ff649594370e36101434a8d3a87e71ff46ee919b189a1f0406583d51d1203b43de807d0bd2481c2f985f114ae214427d805f07e6316413787a70de24434468d445142521461ea83ef1a4a3d9446988d10d42352a3fec5e90f7a1f0474480ed00fa17c420d85f31f821e24a3a87fd1fd213ec7f2805904de21427f4c05d1a4a3f327f2c5f100be1c5c06587a70f46165c4008479062608f462c4fcd8be217cc7b2837521ea034c7e64fc18f823f0252bc7551fca1a24495485199421e9c400885114ad3f36186830b0b1e50240fa4fc1934a26c4546898a9f0f09e40e882210f4d3d9600781eb22c20c2a784c31f13313a2674487bd01da1f046a19281288250aa744cfad0f7a03b47848e890be21da4124925e9e1317cc2f8919906ea4584649892b001a4dd4a1b4e898f7a03b45148c91100e3a24778c3d524353a263de80ed145217a451685f30be2173c7448c5912560034a1b800f080a234c00c871d1a753a263de85e9105a1c4c07685010be2106c7448ef121ea0c4c1d18245108a4d92778c58f01a6129403891251de13a261e9858f08d20786892830c81db03b40f085bb0bd22b4452790a719be042420b8af592be2e1a0f0c0ed0eae078457a8cdf100a0dfc69f8a5f082e2e1c33d895f04961acc3c9810906f61ba4a0881e7031534fe69f8d998eae201466f87bd22160e7c3cf882d06da258a69fccdf0eae293c2c98f090212258a57ac0ed0eae07843de85f10be607b44978af51b322d463ab8b5108ea105c5c3895f048a009c3c986e896a30e6c69f8247004d2bd62f885f3172e03b43ab892f03da07843de8b51082e)) (q (ReplayFast.packedGroup 6 0x447a0a6c1f301da01741f883a10b2e053499a8fcc87430dd41ac805d1f3603b41f887bd1a861c4c2f985f10b1e034c22283d31f9a01c418a8307278e0e849f08c52888b0fc4252805b086a028c29843598f7a0cf61ba882d100d07ce1ba85f30be203b43de8807105a0a4c19e8479224a07ca19ec82d00ba3e6c9f1807101a64cd487a429387da104434183d3048a126a112c6b9039107ce6268f6500e103b60768225067a1d1c0f98fe681db1ef4149822503e60cf43a3835901da106c3e088da81db1ef4149822503e60cf43a3835901da04f422285c3221617046868a5f0ffa4b02222c7bd052608940f9833d0e8e0d644e480ed027a293c96087c119763ddc4cf433d8f7a0a4c07689eb142e181c3de8293044a0cf42dd8a4f03e64baa19ec7bd0526288419e859b186d0cf607687bd0526285c19e89eb1442283c34884450e36140a222c1f3088a164a19ec359067a1ef414981f3044a4b0427ec75f088311048a44359852608943de8a75188a0c3e60792c0852707cc112829326d21f040f98293044a16ec527859108da13f4568830f020618bc29d80ed0f7a28a446a90a7019e01bc0968c0f00ea393440d920b03fa042405c85ff0d9a14443f88575101e1c6c996939106b23ee49914359a53a0a1c6248f9323962cec0ee848f046621e49bc8893057e0d62187c7c1052616ec1128a4f061e14043af85f99cba43c47ac8f928a0307cc14985bb0b222b441878225214e11b452788051036371483b91b0861f0a4c11285bb149e13ea149c7c1044a0a4c3a381f3061e203a20dd0a70b22164c23680c51a1a4c52187c293061e14040f9836d08351406112829314be08940f98293061e1d1c4078805069a0dfc6d188190a02003400790f114fa23741a045019b8a4812187c22503e60bb63a3840f05d90a4e3e08501070a0c3c07681f30f7a1fc451682930bf232ac46a860711ea27a44f1899113763b1c62488870b36164c05c8b3b239608cc1ac46078e3641b22fcc0ed05261c6c4f28a09142a1a9c281c4e11de50a4e187833d0f7a14040f98293036e17e4819433d83e608940768a4f08e60cf42e085028a031ef40f9830f105a43cc149830f044a14043ae80111851140618787bd105a0a4c0f981b710160df420dc10911fe164a187c22505260c3c3ae8c0f28e90c3e3de81f319190a4e14981f3044a1d7c22042938f7a08940f9875f229107ce14985e90be203b43de830f192607cc510807d1f8107ce3de830f044a324c53a89c91df207ca187c22505261ef42f480ed0be617c4187874700fa403c7e09032861f1f043de85e9145a0c3c65580ed240e17cc2f885cf044a181c20d8c591e1e43c40069437001e397426d8ec51122223400c8db71d3620346ba441b844a1d7c3de85e9145a181c076857511aa106c47a89e913c626444dd8ec71d8a0c7c1438f9310ba1bc4720441b8b9e17a43de8a2d05260c3c112860701da0dac90385010836166c48d450187aa10146db87b50f8e4c9220dc22501da17c420d89290b9e17a43de9207145a0c3c149860711aa0e141138aa30ebe14042f98aaf080a36dc3da866f17721bc498890ad00e24d1c3749077260a02425dcc3ad1f261f9c26d8ec5133a0c842708bcd085a066c6754aa3938223b44e3898d09b6101469d8db71d363a14406c7270f6a3eec86d430f81da17cc2f88225142a24ac53a908485271ef411285f10bd20a4c3a380ed061e324c55187c100fa285c4e49207133e0a1c4f58969122218e434587bb19762f143788d0d01b22ee432e47c79bc619ba187c7c1061d181e2f985f109f729d4a3a430f901a0f5411285f10bd20a4c3a380ed0f7a01f427d8771145a481c2f985cf0a220c3c6f08e5b1dbe3c3c878800d286e003c53e8e5d164a22444468695080a0afc3f38cb31ef62ea42148e9b09b608343038e3f0f8d3b7e3668575044e3b7c47a894d139a278c4c889bb119232cc8fb8ba90b620834426883b10fa21840ff80bf23953b7e3a385750d2a3b7c2028db70f6a269433783791bc53b7e34a88c91dbe1bc434a84050852134c9d787a7228e1f8c30382531b160e4a76fc8d5120227044cb911d25422ea415f848719fa083445d4e5b8aea24144ae89d513ca28244cc89c31e1223246598ba91d36136c1068b9d10ba51645314de187ea371637888c8861f17a42f985f10b9e29d462c830e901b08942f885e905261d1c07687bd145a106c90385f30b9e24a43e0830f101913ee2e1910b0b82162468684fb0dd608443d3480d80fa2034a1b88c90de232ea406ca2d00fa203434488d5083624a446486f11e7632ec78790f1001a39749468ec509b622346db8bb99cc62ee265dd25b0dd2396c11e87a6901b26644e18f0912563e4c6f086f113021b9c72d9146861f29d47288f0f001a50dc4958a7d1cba2374448888d0d2a101415f83291dbd0a4e3de85e9044a0a4c649882d1c6a26d2149c7c119761ef42f48a2d01da08942f885f3105a481c187880d1b8a0f541498e3518b246c265dc7bd0bd228b407682250be217cc4169207061e106c4948c291976201a6e2d4371c6a269a65dc8c923621bc49024c298ebe46c2406c92b1c6a26ba187c5e90be617c42e78a751ca23164787800d286e24ac53e8e5d1122223400c8695080a0afc46e830f185203a42d88d3b0a723a6c39387b51975) (ReplayFast.packedGroup 6 0x482c03790dd0206079c66f862f0c6228a490384d31036203c38d933d05d20ac477989b284d7256c0078031170e47d206ac08b0bd22b4407685bb0aca39e429840a380ea1d7c13580d481171f04045814d0f7a028c20e852b09fa293c977859288674c5c9a39410883b028c076808b07e205342f885f3001a1d7c297935712650706351898482b7257c5698ee90d05028e076808b07e20fb41ea814d0f7a028c0ad8a29086614ac29384fd267e303c03781c121ba04f420e81e7101e1f2438d8c6d267a00e2219cc450bf110765108701037507069b6941082b703b41f883ed029a366466f8757149e43745698ee91629028e076808b07da0f540a687bd0be217cc051852b0a4e056c24e875f04d60704362803918d907b62f985f10a52003a0ddca2118ea285a0adc5f30be229d47288c93267224aa051c5f30be21d5c58a81ed126a10cc5b3408b8f820534051815b1b32170488580ed096214940458015113604f420e875d09fe06ea20ec14d0f7a4524407839f06da0032045c15b0a4a05340518d990b8212c4045813d01da17e427f844b07f61ef48859207083a4afc38d885091373114607800c90a328a4591932c8bf301dc2398fca811705340768c451ca2303c04544b1829a1ef427e435985c607220adc7c102b5035603a8a7501a9056e0518593029a1ef427e815b019e2c0a0adc0ed0146164c3de814d09fa1644768846d214e293c2588d3f027a481c514841d089e0d64016800f018a042402f880f02b6079c38d933a8963028c2c987bd029a13f452788508377107422540a3829a17c42f984b10146442c2e084ff0bf2226c62c895b001e00340188b870375226e294814c8bf3028c258814d093a14a63af892e893b17cc2f885f881471f0405141bb8be617c40a680ed0f7a0d640dd895b001e30d463591b0837701c40f19238814712c42f985f10bf21ef4076814d0962028c2f985f10ebe06ec2948013002a357c44d837911be0d6415b849d11dd237e0be8e3500f620b244dc14d0122163c92d86f1101b49244c5452984d6353c0e085970d8a00e4768880d089d09ae02d805912661c6423a934a8383353c2cb847508da01c402f815b02ee4e020ddc14d0ebe1ef407684b1014617cc2f8852925fa11d42368ed1101a11342258359038206ec9c080710c0e027c02f934704d61a4637892491b45140e162898a81471f04076814d0eae07b428184b10be617c43de86910b1e11b444d85310126028c04f8d6f00be4d1c0f18223043a349c4da88db06d60ebc128817f05c9236e64a8a2b13163c744d140a3814624d402c8a852621226e2948091112b2c5449a843b16cd1a4697e86ef0a6209140b486b91a5d140e23a8500896317cc2f884fb029b03b40a685bb0bd2159456885910962321403b84ed263218b2258c14d0bd216ec0768ad10aca23ac298414d8f8212c429584b107aa1ef40a68c911452486a0a6c14d0b2212c464284c5246a1c4c0c8867a89633eb434887bd250205342c884570d22140c64888951e6e4cb46a18f93138a12c44e3450381da05342c985910d221ef43cf850300ba016444d879d25c6035496d84c502c2004c0db86830d72062a44dc14d0b261a44084880f0e36490c9ef85aa8a071ef40a685930f3e164428180cf1a25140e076814d0f7a164c3cf8d430b221a440de8017113611e45ab81610d72140a44dc691029a16442c9845700b60354084880f0e36490c54785aa837b29043b4805f037a0314008476980b611a403780d48117004404546919f5a05343de85910b262a0422b80d1191a350c26486910ed2333c87c46918e361f6c008800f1e8112c637a8d5085273c244e1414d8f821ef40a68a1d21ae1ef40a6829325010e861bc82b685271ef40a68a1d0c76324c4b4857506ea0a4c3b18a291f610a4e3de8a210de6324c1ba84b1052628a43de8c9306ea18ec4b48c0685271ef464983750be617c4076880707420a4c41644b18c762cbc62681d308ae1b721d0c8df0d223d9484f93e2829b17cc2f880ed083e14442ba814d0e360e8462c8f0f001a003c00c88d30d3632a454792e509b22d6454e8f6e87431f040a682490ec603b4401871b083e1ef4288857507422cbc25843a18f7a05343b18a2919223bc40a6876301da1c6c20f87bd0a2215d41d084b1945232443e483952436122c996866b077a0fa444d8b6f112a12c47b748959a861b5c99b43a18f7a05343b18a291a5a092440183130b1e1d8c6488d430be617c438d87c90b9e15d496183a10cd60fec1e980711ada051c32e43a19f6241f20a6cfad0f9217cc2f885cf01da107c288814d07423164787800d001e43c400c88d3111a34cc379869b0c7602ac32d8e950ffa0fa444d88950f82397244ac63b159e365a1d0c7c1074120361e88d5e8ffb122c24286088d231ae4825460786f245da1d0cd43029a1f242e780ed083e1ef42888d2d0c0e324451483a1192a0de499682b702d605f433688951e6d181e20f85111a4e350c30386850cfa05fc2814607992a350c3e483a10f6a14e41fd918d0a050e8690d83a1091649d2281c8951315140620883d289370de4158917705d1111634d899c8743350c3e4921b00461eec1e092c307d2227c93a9243075a16cc4248321065e26321acc6c50072113a0a6c5f30be251d43e0835906ea053489281f3a2ce))) (q (q (ReplayFast.packedGroup 6 0x31542d8877714d20d3c72941ad814602d40a6c2ed011504a6076808b014631dc0a685c3025105363e0814c832701d403c8ad319bd05360518a7500ea02d42c990a701161d1c964807901da31dc83b8691101d02d605185f10be6053405a417784f61e920a6c08b029a1d1c794414d811620647114101801e30d4887892b0596308c08c860f09a6113c83d83d5221a1bc43f1843f04a60e4a05ac7c10be617c43de80ed0116063c0518747016a04042e1910b03da16246868d870dd6324c4ad8c3515ee08440e58d1e820302d404585f30be2028c3a3814d0202316472e800d001e43c453e88dd100e0d341a0414d8be617c4400810112b64c4a080c08b01da028c63b8101025334347ab41018be6028c09480b50f7a126c4da834311b6024c080858f1b8a496a05ac5f30be213ec051c7c101461ef4076808b031e05dc1f8814d1a5620640c981ad0b2216642cd85c3221609ec5a492e324b202d20d6c819246a32142778b490f4609ec38b41938116206407683f1224a0d8c8ad85910b32442c13d92e0829b05dc0518193029a48d44678590829b064c46781770326022c07683ed07aa1ef4051818f0b22164c64284c5017201e4277814d26660d340f98b451a4223440d680591e9a03243d3807304a609fc0bc82b30572295c4cd86891a9506b61f8805f0a4e368c10a8452829b028c0a6419381da05dc1f680a30116064c91a87550ea616442cc8397221603445f792d28327028c0c990271935064e0519027029b03b40bb83d50f7a022c0c78591190a05840a641778146022c0bb8193035a20640f5875304d6170c2e0903d105d02d669687e50fd2447437883150f5a02d41da426b81161d4c2c98e8702123e220f5c08b037b206440241ad8326233c0d641bb830244420d6c19301160d0c0bb80a30f7a03b42c88593037607ac3a98f89019e042440482b705621e143c782e902f206b471c81bc83d706ec051859301da022c3de818f032616440bb880f06f6368c70381eb25c613bc23284c500be113c10ac03904f239b20f9d3b924f507ae02d80591e9a11e427784c50f4e113c852827f036a0aca0ddc0a30b26064c0bb8f53101e1c6c9ef89b08327028c04583050116028c0c9910b17de326a0c9c177014616442c98a8101a2381c0c992db09920174692800f168207d4796419381da022c3de818f014605dc2c980cb01a22a042c8841f0a22409c4b7880f16820d346d1830909de119476784c51466017c22781fd007209e49a787a702d61bc40c989b5135a010c2d985b111a2329488683bd07d22284866804a832733445c189d682ef028c0458d2b0eaa203c1bc837501a9056e705817681ab35dc46440a38f82056c295808b0be217cc051800d0eaa39dc04585f10be6028c00680ed02b60fc48cd80c900be09bc06a87bd07aa063c24d814d0eaa358c2188dc50f4d063e358807c82ef267c50b8c21130d056e3e0808b0be217cc051800d0eaa1ef40ad85c3221609bc0bb8d1110320dac03e818e8307062404a41778be217cc051800d02b61094467415b811617c42f980a3001a1d5473b85f1014617cc00687bd09361ef44da85f1014617cc00680d501da022c3aa815b0d62358c12188db0126232429886f1086a1e9a06ac015011603b40698c4d06ea0c3423c84f5092e4fb469240a38f8217cc2f8808b0f7a028c1ea80d51926497434286890ce624aa06ac0ed01460fb43de808b0eaa01c406a859b2216162c13781771a42344440c807d18661e920bbc37504d9035604587551cee028c07683ed00e2022c3aa83d50f7a17cc06a8a9b16ce05440a6c14d136905461bc8183056d0536468868925e103568cd87bd01161d542f985f10aea0dd47b280cb03d608549f993e3030605dc0a689b4814717cc2f885cf011603b43de80a319263164787800f11a634cc0078c350062397431d86f71efa230c35f844f09a61f9c18a8b250652183c53e8111103209f45cc40a381161d5407687bd01aa170c885858904de028c03e815110320dac0c7c7a520aa45aa0a8c0d5119e109406ac08b0eaa39dc04587bd01da054406a818f02b626d20c7c7bd0935056e04587bd00fa481c11385cf01da14442ba8c95145634b417188db012614c40c7816b02b629c469091bb1192262c32c87e30535056e3aa8273039e056c22488011931063e6488c9511b64b0c515935f1a4223444c58689194a19b494584b9222a0616074931d1175056e0e488d704a1054604a86b1030a2a5206ac7bd17c20dd406a90f506260c5412282b7177a26c206ac3750be617c43de80d523e24bea06ac0ed011617c42f981510a62056c1ba87550aea035403881eb27e605dc0a640d581da1ef4171858f011601f41ba8755083e14442ba801707760f4c21a843d0326063c4d680d5019607cc02f8307261d064e7c3819282b71d5444a8d6307a2028a0a8ce791fa643d20a6ca71192228ac4d881031f6103565158a71020611f425286f1192232dc803865d20e20fa42d9889f01a9040e49e8e0d127103567d88849133605444c140a38a0202540c28070811f09cc93b408b829a022c2f485bb0b2211b43de80ed15a2293c2b280a3019247a404780cf0a624b8c1ea875f0866203c378837902b606ec88689ae81471f040a6808b0bd22b4407685bb149e429c05187bd0aca03541ea826b181e) (ReplayFast.packedGroup 6 0x4a4629818f133643ec0f5418f9712063a094cd6b1496034c094418f941a25fc6288cf701563b9c37c932a82ef289c0bb8a1b1f6e36fa0bbc7c91d16063c2d6894318a205da0c7c3fb0ec6441450640ed85d6022c0028d11144e0e142e789f911f225444f889f513ee339c4bd8cb318a233dc2d880ab1dce3e32051c7211d05001604580050eaa028c0148e812899028e076808b0146319c9038a270b9e15d40c78e8b187a50e40e58a0b13ae43244e241cb88122bb428286410f76072c10ac5ad190d0766418832b1739072e4e989c11c2e45141458af30b6a40820c7c8f912a227c44fa920d139e27cc4de8319196642bc37f86fd173a072c3dd85390516063a0e5c85d0f722f040ec8dea8147022c051808b01da481c51385cf0aea0dd410a8c91044e2bb47459439044a072c50589d71f6e3f5c3448e131ea248a20e5d439039508961d58e88842b25444fa920d13e6072e3448fb0831f1024531413f8d121a844f240ed81160014076813f031e2da454a8f810eaa0dd40698b2f061a08f483384f50f4e415424b8c4c827f022c7c08d27011617c40028375135247042f98b97144e1d540e58419027d072e04585f1000a0dd44d491c1193a17cc5cb8a270eaa1e4c0c8813f8a0a173c74583fb0252034c048830d01260c5428f83e522a104a6038868307a609142c7831281db00142f8808b01da063c5b48a95027e04a4693826f192a268c0e589db13ae18ec94741cba382072c50e90631335072e31d8ee282532da43aa827302fe07b410a81cb044a0b8c21c8379011e04a43d342158eaa235c0b38251044220043d2413f802a022c069813f21e903b60458005042a03b47c0426f93f2273c4de8993206a25ea076c375203203b41a2863b0dee2e246da42158d6628fa076c9f5139e2a344c9400581160014014812b04de022c002812b042a00a43df82ed0d0a03b43b1830485db03b434f8974842b0014045812b00520854137c9d9138e09bc4ce80ed125a2612137c25f13650856002821513ae022c09589c5005203b44c1892d1336097c4d84215800a022c014812b042a09bc3df800484df1d8c13786b505da03b4182d0d1134a262c496897285db263431d86f301da3f8432e426f81da2de44c889cd137624b44bc426b96f2269a10ac08b000a04ac01489bd042a26a412fc2d3229508564c989cf125a25ec076c6b7147d001600280b58116028e4fc8a1d2186283a002c08b0b9e08545148a27240e03b414782270be2028c05a8e8b07f600144d8837922a61b142b780390931001610a8a29011603b41479207016a00148618a0c800b0854514808b144e173c076828f240e02d474583fb15da141411380a3287232442ba86f90de629ac1ea83df04be001430386c50ade00e4228400593461eec1458005135e22bc5558d5084bf08546488a290aea0dd47d840b593e227d44e789f713e61bcc0558a6b0e3a29949f88bf50ef63014450825f10d9028ea1c80a307d60fcc91d8ac7016a3a2c7eb86f9239e1bcc38e8a6517ea1dec602825f10dd085610a8d271369085607682150d361a8c4c289b306f2330210ac2151a4e26c210ac2151a4e26ca10acd27134a03b40fc808b144e173ca1c87c91d160fec3b182151fae2ce413581ed04db02ac53586f907be23dc693897284d702ac53586f907be23dc4d3897903122b2a10acd27135907e60459025203226a2076c0ed143a267c4ed93bf144103b607692070116289c2e781f913ee286c4ce8a151d1608544868965044e416a10ac08b241e2ac20fcc08b01da481c0fc821504da28d4347826a84db07e4076808b240e0854136899b1e6e2664575816b0742262a136c26d13ae29dc4e2426d8a0a481c135864114ca365c0b583a1134509ae4ea8a77138508564e78993145e40244de41f981da07e434793ca83f30dd4076920703f2266c79b8999156a2baa0fcc08b0b9e289c076822703f227d450589d7142616bc15f8a0b12123edc304872910823a420fcc0ed240e0dd49df89d514ca05ac15b89a483e729b496e414d8a0a29ac1ef86f914122a1c55c87af1952295427140ed811607cc07693e9133d03b60f980ed01161f240a684450d36483c0d6c1ad143505363e4814d241e286c4ce81ad938e18ec6cb414d8b9e289ca1c87c90ec605340f581ad1336141431d87bb1a4e32520d6c7c9044e06b448489c525ce14142d78e8b029e055c6c88b9d14d2101c51d41ad8f9206b43e4863b01563b9c7f08eeb1b2d053611388f913e227d44e78993029a36c469c41f38ec60cf20f6c6b91aa507ae08081ad8a0a1ae40bf853907f619fa0a6c7c9083e23e44fa89930c7629ac94580ab029e3a5405641019416265c773897e81db022c2e78101029a319c076942b07d64a9491d8317050e3e9405a417793d210840a0414d8202022c4168cf1239226b493a87650fc64a42094c21703f104062f985f106ea0cf43b18e11056e4d92076ccab13ca1a9c50a40b593ee277c52189f2814750a44f8408b81da022c05185e9102e515a051c08b01461d1c07687bd031e04042e1910b1a1a02d440c8176816b1f0408080a30b3602d40a693ae820304a405a808b01461d1c527841b1e52028c05a808b0e8e106c0948a4f01da2c0c00790a70f7a4b040188d3311222234787818f14fa0b2c0808119035a43c47bd90af1d8a)) (q (ReplayFast.packedGroup 6 0x22c08a80fb03061e2c0458005016a04540c18251014626b42d68c371365094640c9360836f050c0c541a58de234720c8ccdf0eae0dec4b14115816a03ec0028115030b0dcc816949f28e9045605a8005022a1d7452f8c8c822b04541bb80fb2065045600280b5293e03eca3c40b5816a09b41288115000a2d1c40c8369101e2aec0b5871b011615d40c887c9192228a433681a4822b03ec13682ed000a2d1c0de81b70ec209ac0c28115165616b40de9274822b03ec0028b4704d60da456d89c1022a50bc4cb426b84d651d2176c00504da06f44d9896b03090b8e3e48be884d70da4068826b189e061c6564185800a09b40de808b13e227d44fb80a306d206dc38d82e313260b3c66082af12f600e433a86790d523b2c770844f03090b8e04581bd13ee1bd41718f93137906f63a681bc85c7254447c836319ce4564407897b13ee1c6c37a86a9230d09b6136808b1f0109be407837b1eda2932136c25101f600148138373101220b43a993a328e909ae0688a7884bf26b486189b084a326c405190c31359092e76a8778832306444f841f9881607e2112cedd15da1dec3bc8fa3114907e62eb8e8a83e7034463f8c4e829b00340a641ed82f6049a0f5c26b136107060e581c11441072e34f869b130d064e0c98a210d4227a20c9c69b0d3a27aa0c7c3e513d506164fa93971951054652289f0829b3c3c008800f286e234c789801881f7022c07d8029000a04ac03a87631c3a20141bc836b0fa63f6a07dc0050116063c07d8c6714ea47843aa92c9136903ee0c7808b000a15d40a680fb02a21d5469592c9135a16b444287552592268a0a8c00509fa022c002818f029a15d490380fb02a2089c220871b030a1414513868f0326282c9d089c51d8a08547508ebf0395064e3208c630dea2ac467b8bb7138105460d2875f259226ba07dc9f101f605440c8414d800a0dd40a68755101d05360c98a75031e022c2ba814c8397175ca4641a5941228546318a12829b289c514814d2186069450d414d829a28320c9c00514ea063c045857513e2064407dc75501f506464fa89f312a223e44fb8a2f0dea1c7462892911aa21dec3bc89530b6216cc10384a917bd063e04580051c3a1e7c3ed836b1f023874125807500f2064c04a8b50829b32445058b790299061603a807913664b241bc910082a31d7c07dd2c9135100162f985f1000a3c3c0459433206651d487890c914fa510c7148e5c80fb39745659494800b001403e8151011600a407d80270ebe06243e9867c82a3022c0028a7500fa00a407d8027102a05444d189a5219226b20a8c00500fa022c014812901f6009c40a8a75137a273c4bd80a304be24b44c941298d6e2b5207dc08b00521d7c2f985f10496091c5698b870dde1ad4826407d81f60014094807d14ea022c0a88c67240e289c2e782150ebe403c53a8a09120225644e08a0d1d1610245958b7d075a44744cb897f0e0e1f8c2db82c31c7d04a603e808b144e173c10a89ac80fb001453a808b02a2319c90380fb144e089c2e788f912a227c44f989bd00fa27dc51789a91d8e46fc47c85390f6a2f043378b7d02da25ea03ec08b000a03ec0a889f106d6289c3af85cf103209d403e87a50f561bc4269812882a3022c07d8d1102a2283c4fc81a5144105460fc87c9000a022c513875f0b9e054474b8e7a82a307e43e480050116289c3af85cf1d160fec5c382450dd21bc468a40fb8116289c2e780fb240e06140a8821513a5054604585cf000a29d407d8c670306063c0a88379215e1bc43039300831f27049c78c22830b15d404585cf000a29d4633818306f2089c47c895113e2273c4f989bd0d12063c205840919662b9485785b1030a264c8a9897b0592242a0c2c319050e0afc14e8aa5041a06120c7c3790b9e14e43da87c6830726944d191d715c903ee0458a27000a1d7c2f985f1031e03ec4da818303122d4433e40fb800a06441fd85cf0f923a2c07d41918ebe17cc2f88ddb1ac62d4207dc75f14ea17c404589cf137a0c643f386f1268e1ba407d9157048a025420b418f800a022c5138a750b9e20b471a80272382092c9028b870de20fec74589cf02ef42bc4de40fb8ebe39ec4d440a3811626a2002c08b000a028c01488152075028e002808b01461e848f040a38146022c513800506d6173c07d8755103209d403e900f0f4a1eac37884d302ed03de1d883b7224a44ec11180f7069105de4d681298fce183c18a8dcc81f7028c903808b144e00141b585cf01f604a450693cd190d04a60948a0b1f6e321a094c1290d1e4e1a094cc6303e503ee045857511f225444f889f5241a27dc4f98a2f0e3a34ec20584090dea32cc6288cf70dae1c542d8820717bd028e04580051a22028c8f040ed87be1a7c47b90928147028c0458a2701da1f2400287631a2217cc2f885cf01163a2ca1c83fb03da0a9c3428d4324861f947cf93b504da3eda076c0a3000a344404585cf02ed028e00280ed0116344451382270b9e27e44f889f513ee26f4051841f0f92022c4a888f90b9e32cc75f8c510b62212444f8b7314d5028e37a89f112a223e44ef93970d4e3afc051877881db022c0028d1123c21f24076808b000a1d8c6888a2706d6173c745943907f635ac0bb8129152a03ec33f41298b9e1f2474583fb03da2bb428282eb070a1a143898d430322) (q (ReplayFast.packedGroup 6 0x3ee4da80a3800a17a4051833f24c226c2051c115000a17a407d830917aa04f419f80a30ea6532c40540a3800a17a419f926101f60c245ea81150f920d140518505134626cc95a82f0814700142f4926101450d1600285e924c226ba19fc115000a17a407d8309100a4ff419f83438b364eaa19fc4c9000a17a42c8414d800a17a40a6430983ee03ec184833f068300142f49261016a29f219fc00503ee269419ed24b20650c2608a80fb03ee00142f48309016a3e244024309800a17a440483851ea6268c1c280050bd2164c2cd8884822b045407d80050bd20bdc4d8411583ee03ec08a80050bd20bdca35947527fa26ca176c0050bd2488a08ac0050bd20bdc08a94991349045600285ff0bd251ac08a9475094e0bb417bc37310110456a358bd528e903ee08a80fb05ed0c1e008800d001e234a17bc0051036205c651924285e3190438e87bb29420bc467b40fb822a0bdc07d4305859a25da07dc08b000a206c4e78505102e276447889b91292060c4ec86f50fce23c44dc80fb0516389453542f7822a0bdc0028817138e0c6492142f7822a00142ff808b0a9e1bd43e487e7146e0cb418c89bd11da25149048141173a0894390869b04df42ac6578778844b1bd445288310e461c543be86a71da904560fd826f022a284c04589f5000a205c50d881b13ae129c2f489b1204e1c6c6a182248497179449042258a822bcc347822482831c1c7d9411584de07ec08a84a7000a206c40b85ff011615042a588f913e627dc4e78a2f0e3a1bd4125411584de07ec25380051036205c04585ff0aea0bdc0a089d913aa252447886f50c821a3c38e81150812314467b8d51294216dc2da845f0402370a0a0c26f000a205c1828a15121a259404585ff103607ec25382f700ee07dc2f487f10aea2bcc7d694051d9e04b41ca89b30b6a409c38d83070dfe21245ce885b21d21f242f28140860f1f9ca69831503a63cb2176c6f5135e23a434782ec860b1bd404580050bfe205c40d81fb094e09bc17b8575146e1f9c18a832d166e31442da83050e361ffc18581d307910c1604580050bfe205c40d81fb094e09bc17b8b370dea17a48139363135e107c347871d04950bde47c89f313ee273c51786f505db1c7459f824a84df07ec3b080050bd2409c4d88005102e3eb400285e903f61d84813881b04de28ac51881f700ee50147678761000a17a440781ed02f6057435c81451ec60c248fe426f83f61d8400285e9204e205c4d98761000a17a4813881b134a09bc59b8761000a17a4407834d094e0bac2ff857528964efc6288cf70dea1f2431d869b01562de46a288b105bb3b5463c426f8ec200142f49027014507ee0fb9475000a17a430a41f7800a17a40fd81f706f220220fbc0050bd207ec1378285027a0b740fb8d2b136507de0fb8755101609043d286f103850b760fd80050bd209bc3b881f706d62022142c763100909be0fd80050bd21cca128c64514b907ee00285e903f64b2412683a083f7001440d881703ee00140fd88170aea0dd46488a2912823ec44d841fb800a206c40b85e90fb61d8c96481f79a86070e4d290af134503ee1718ca2816b17cc64b402f8eaa3e52002c08b016a04ac07d8005005200bc66f8757100a205469b81f71ea6070c35a867d0b2635949c18b130dd107de0c884731a2e3c9c53d41c3811602d40028029005e1d5c402812b19be0dfc0e184170fa619ea0e1c08b025600a45ea88150a9900be05a808b025600bc5778005038620241bd87bf135232546fa8790838707dc3ff81c3016a2044017808b005200147658ee104a2475c0fd425180ee09446ca904084a310443ef905c83f702d4408808b1a8600bc577812b0f7e30420e1c1f70ffe02d4408802f15de01dc045812b005203ec0028ecb04a2070c2cd85931cfe07ec136c3d1082d070e04580051d9602d40178aef00ee04ac01480fb038607ec82085990b2611a417b85cc83f71c4c06780c515ce31fc1a1806f07a61da402f87df03f5070e05a802f15de1c6c045812b1a86404401486791e460ad416c81c32731094605a88111a8607dc38d82dc83ef02d40178005101e0dec03b808b005235046a6402f805e02d4045812b005203ec0028b19029b00440078250805f022c05a812b01f600bc40a837d0ffe204401480051d961e740a6859b0b2209b45ab81f684a3003482082511f9509b6389808b0256164c2c8825100e61194064805f04da1efc1a181fa84db022c09580290d6e09ba0fdc28503f50946006876908f1053604580b5025620448b88d43016a3e4c3c8402f816a022c01480fb000a202440788110e361d840a6800d0022003c35a802e82e330dc4fb41158f9219aa05ac08b016a04540b88a0f13f2319c1288d1704d71bc45c44251816a0454002808b02e2319c07d8191136905c600280b5022a05c43ae902d08e60e7c37790ef002617e20c1cebf286a417a0b8c115016a022c07d800503060644135836904a2203c38d8a290f92289c70d826d12a62bb4a0982ed03f216b44a18ec51cc21fa43f28321091a29a45ce8a3b188605c453142ed8a0a2bb43e48959141a18e475f8c371c262ae42db90da84db23e44a889f1137a27dc7628c431bca3afc3808b07180a3e4c6fd8f5484d7001407d80b50306022c08a826b06fe07dc1bd833e84d7203c7fb88088307) (ReplayFast.packedGroup 6 0x3e845ca8405115650dc51d806909f2113c1ea8d2304b603ea24ec011001a003c48c807b292a256ca218e5d0636392c45c431b86ba0ada0a4c5651e8501f6a3a84ff258212c4002895700f65254008800f001a2244446895b117224642858aad093a169c2d4807d14fa0b2418c82b7069a0e3412d8db880fb00144ab849d0b52169c008800d001e22e427f92c100f652543e48891111a256c03e8b2b1cba237418d8aa50f7621240a490be893b0044006800f117231247388b2b1cb901f615c8947123101ee293807d22c600144ab807b14fa065427f92c10022003c006849d0f92224444682bf11ba3fe45bf8329148e51b42d3829b1fbe21242c5c14f0a1e1eea03ec011001e00344ad929700f914ae45b848f173a16e41068ba080fb0044007800d111a224427f92c100f629f42c487f10a5601f41c045898f920afc104407d832a01f2295d03300f629f427f92c10f920044007800d112222344ad82b505720b441048e5c8a4f0044007800d12b64a5a03dd0330a4e3c3c03d91630022003c00690e526fd01ee4ad807a8a4f256c293807b22c514a627f92c1001e0044006803112b61a1434786811255149e008800f001a00b44ad85890a5209f4293852b286e13fc2c4892b0962096470c89568b1345a4819452b801e00440068031005a256c2958f750a5114ae13e882309f21afc229844f0f5a1594295452992560044007800d003213fc96087250022003c00685291521153613e86bf199114ae25083f68a530d349bf90328a4f073c16a903289ff149c8b187cd001e003400884ff0032256c48c8d0119b20ada293c791000a255c008800f001a1ef40a6891c80f701ec81945258b46146a27fd0330f7a003c008800d12b62a9c72e803109fe1abc36f44ff801e0044006891d0052255c2d1809909622f5a27dc56b09fd12c627d87bd001e004400684b089ff1aec7a144fd89e634f227dc54f258113ae27c844c8963150c48e449d80fa246207fc0ff0b95126e2e28cdc893316b44fd4317812e14720a2c2ab069a2ea418b8287028e0be414e81d30126051494f41258c5a18d407c812488a32a344ee444988b61cc436b4445904215ac71d44418d46424a21fc005135627445018a01087b1d1c807443392aa00144b6443189661182212c5d90ba226dc00289aa8843061c33e441da1da1b9a20cc1870565101e91689dc867b0f944d3415193e2054419e851a87e714144f843eba71600141ca43c9a0ea26921cbc417229a01e41cb439f937626f44ba89c50dee0e7a1d0c6f714010e7e1f286a50cb50e5e3a7915c872b1414665437f8a1626aa1a7c5a313510d262d189ce868b090c5ae434382fa01ea1a0cf3d1d1e0c3219fc6b5277a28620cbcaa10ef6301410281971ea90cf66dd8dbc864f3c941518a63064e2e72187c16108f107360e781cd04ee059a184cc4315421c6c75642f18bee00142fd428598d6017a12cc00500d109460bf8271039d092e20984eb089d08c689d919500bd07ee849814f1b6218ec5c18bbd25160a4419887bb1092143c45d41a58986133c31a419184fe08f4120830a831f00a40c2c7df136d03861c280e0829b168c601411583b61b7205ac541139d028e9d989fa8117063c4fc4005830a028c00285e91026022c0148bd5050a04ac9a48115016a05320c2c0a3000a17a4409808b00522f54142934902562bbc0a64115800a022c051812b0bd200a49a48f9910260a147a98d370686164a051c0a3022a06140fd89c9000a1d742f48805103606944ed4185822a061400285e901462014404875f25820dec4da4185822a00140c289c91036205c85c89da830b04540518a75061d045605180050bd2064471580a3032204540c280050bd238d405a88050e8e0bb20c2c0050bd238044d9413d8e2234d43d24115814606440028115030a08c409e8e23067908c671a8340830b04541c280050bd2022c2ba824b0279045600285e914ea061408a41a5834a42ba0c8c0a3032200142f491fb0eba205c8ed41fb88e61d7400285e915324aa42cc92bf183106460458005102e028c2f481fb0322096411889f7142a0bb417887b714520942178c639251d0bb600892648463028c0fd80050bd2096417681910116206c17889b91292273c47889d514fa1a3c8c5871b0306254c599808b139e252411842f1800a17a405181fb05da022c2ba824b9876092a03ec95b00f908c63e48505166e08c40c14251800a462c38d837b0f92404a125c259032217fc4de88ed128a48244e190f10a821a3c125918b0e3621041658fa104a21edc0a08ab914a229a445288b30efd0946347854112a621047d0894511da05041288f7084b31d7c964424b928a23b43f8834d101e1c6c347884102822bcc5ce8a69110e216c459835b00ca0964125877e8323337c1bc819085db00142f48a75030908c649d87ba83f7001440b89b30146001440d8115027b269461d89a2822b29d4607903281f716d453440a381f600142f480a3022a08c451041158146287409e80fb17aa045207dc0a3143a001440b8a2101f6045608a8a1683ef22b47b741158e3a190437a82ec81f7028c50e8005102e288437a881b13b604f42f48761101e03ec1b9811481db1bd437c80ed1a8904f605181f7258204f405a89b4827b028c002881b13b6287440b8a210dea07ec08ad0af1391))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc0148005000e005406782df0d6e2084222803b0fbe063c0e840cf805200148b488de802b03bc01480050fbe237c35b8015000a111406784951f5e1f72067c2772506111400a86b70eda164c0b080cf1069063e883827081df001400380ef0052090c85d817f031e49140f686b70cf626dc1e6879d061e350c3df846f0ed611a441081210eda3d741db476b8f7e350c01486b701de0c3c002818f002e07b412190bb000e19ec20889b702fe4914237803b1c3e1dac0e8876d148e37fa3b6c277243d1dae70f86b7220e291c6ff882104e111be0028cb9000e0b7c9ca89a30fee3e4c70f4243800a00a4077818f03da32e400386b70e3611bc3ca817f0486104401d89b7039e0b7c65e446f80521adc1878005000e49143b580771f9507b601486b7000a11bc58e807700ea1daa0c7c00500521f7c46f40ef80521adc002806f03da05ec33e876d01de31fc46f40ef80521adc037817b0cfa1c6c0f68005000e03bc2228c7f031e11a69ca8bba861f0014234830e91bf2f644db48dd800a063a187c8dd1a8e0c3a46ec4c90ed64b6c03a86e487f30fe440448db937a26ec02a897491af041487f48d391a60b046fb48d3931e0b1c4b848d1939e356c4e9445b88b6448a467c0270eae31f408682f10032306c2658bdc918727fc28389f29173142c50348b1931625cc4d48055134d00c64c7897713720a1c0184091812201ba456c00d05e21d5454448ab86da0ed244dc97700aa273211fc24d047e1e9244ac81504ad22464a28066911b12cc6f481da910b00bc420486f8dee260a3c7c4a320aa1e3a436c681100d216e162897090832d1c92588408c8b19143dd81390cdd21464f489e7274e3f8a420c5ed001920ae65a85d9000a268204ec09d00dd1ece0b58c60828b17b40a24681899e0bc20a2c5ef0019049e0c082b70f662c5c89f82d513ba0b6451289a103021acc340867d024e2b4c65889cb057205123d9c18115961acc0c086810822005c2fd89a10f6611444ee47b383021acc16a803b0399114650f838508a11c1600b8db28c2b20c443f8838864f1d243a5800c853f43ac73f402b8576055434686391842197c015829f091a0f7c3dc87b3064d13a62ad8099058a1c14274851f10561ee430a44e981320b142748659054603ac7134727820a0ada343c6870e4e524c3bc43dd90660f74534482f8dd21bbc24b847690030ca45d047ff82d62ff23e3c5390ba226aa3d7c36f1fe51e86130869f0345065e34393590e0a065a3cfc7b50a0e280c6bd89e087030c44185810907011e4e4ca8b8513f9003e270800e8f1f0c34a0a80f300bd027e04f806e8f173ef43f387e918de1c34896478583e20c423bfc8231dfd1da63218dce8e6710441f6844a8e63153c68342218442058a394c7590eb6003238bc361001909c638b8729076209c40d5867d024e1daa394c10524fa2b4a38bc3b9076606ac82c867c8e071a6c50146f3940202ac50140738d6609f40e44071a2be3302037c06f00e601c400646eb8146478a36fc7450e1e1e9c24886e68da3168c5f546918b4627ea33ac70f09ee1e8a339c5fb136d199e89283610769185607587028bf706043598f148bf327ec2d18a068bef27e42d18a048be71d443a7800c8be318cc31884f90ae117263a7881918fa172426393e7226e2a4a2f4c4131ac517962438c788baf1a7c4be45c594062674506859f16fd0a0640d903a8423084414045af93ba00144e841bb86f20dec0dd800c8abf1b442bf45298fea08ec3fc45278a8e182a27fc00d0bda38aa258c9b719723de2183c8210fc108961bd800c80f70fac3dd4031851e055496f402da86227da00cd221100e133c40440118e023382007c1190abe1842006c06922c6003c006801109620064294800512ae00c4016892b12b62e1c183807b292a13fc9608891111a18ec3798ee70cba39740a98b5b17062ef4075928b173a08949018a7c844b2ef45c180eb0de632fc3908224896301a48b1802d12561d344b14069801e0044006895b252e01a2227c6a328a10bb619787e681f716d403ec6fd0fc901a6008800d001e13fc960802d12561f2401887f70e362c52016c95b00220034007891915860044006800f09fe4b0403e91630cca00c40168ac915222c141768f0f01f62e544558069089e199c202928f286e052448e444f8cca01f427f800d001e0044960916315921f245488b0b160a03ec5ca88ab00d21cec4488a3b1e1e0bb4018802d111a113ca1b8149123a4a3c32286431065113e03e916309fe4b0403d94950d2e12c4548873b0f922c2c008800f001a22445648b05093903ee0078011001a149c48e84ff258201eca4a8697096201f48b18a9101f619a43dc87b7160a3c3c39d8ac905da1f245858be30cca00c4448802d111a2e544558a3b00d222246ce849d286e13e422783d51a460f2c2da84628a4f13fc960807b292a1a5c258807d22c62a4407d8669002200340078b051e1e1cec3e48ac905da2c2c3328031112200b45ca88ab00d20524a1b849d806a10aa07dc7b709fe4b0403e916300220034007807b292a1a5c5828f0f0f922b241768665006200b433780fb123a2e5420288ab286e01a40a440fb89fe4b043e487b700f6525434b849d14fa0b24258807d22c619bc008800d001e2c147878a910e762b241768b0b0cca00c4448802d111a) (ReplayFast.packedGroup 6 0x205c4df85a3211d233e0138369119d0c1e16b83068d571aac63c496389fe1e720efc68d0c722f143148bed03bd24be2fd89a29183053c4978f248cef1afc64c459d897608bc41844c591da141c2ce851d0fd2039c28d87e5091a25142c0820f23010e7e28380bd0b010c5e2db83168733268c1cc82710a2223021ccc5110e3609c407089a306ca0d9c878839f05561a0c20984bf0ae20e621cfc9a306ca0d9c8788511000a272c38d80e1056645a41cf85912506249c4e2871f138e208c96b867729950e7e878800513961c6c23984c5138a1c7c4e38d630c760e7a49dc34d04e2144404d89a311832b6c3e144e58ef61df435384e2887b16d44608d228137026c4e189a304e227244dc843d139613944a187c901c223b44a2893b051e1f044de92090a821b042908af312b627143a285fb12ea215c3db8f830b36168c2da89bf173a3ff49bb88310ff2089c2e7841b21e1215e3518af30a421b049478e13173a21247fe8831152238240a5885692b72bcc07d8b9d1ffa3f14548493b8136270c4d18271139226e421e89cb09ca250c45b85fb26ce3d9a45bc98d137225d493693670d4623b44a2829b05463cc43dc80931efa197c1ea848d116e26f42c48b7f1cc60d4c2cd80e9173a14c4418853b15f122de28c8b7e8137268c13889c9137210f44e5894301c217fc49d895b0d2e18e4935802b8d2e06544c688ed128a49b431c92531842197c4188a3b091a22dc4b1802b07be026c618496391da25141948b7f0f160a8c07485b892b709c44e489b9087a272c4d184e5128624ec4c6877111da251419486390d121fa47318c6f24d6251e8bd861c9277272c47689450f8224ec4de4943939623b44a282b9057e0b244c689750f8226f489f89c3127738bc46dc52111272bcc30ecfbd18de296a272c271087a26e44e489c709ca26f44e587c911da251451b814115e61b0452d85a18e5a0d4c3fb44e58f8229244c6443d934610f403c8075230510f613889c9137200bc4e38005137e03844d188ed128a05144048805069a13fc1bd90f1094e2c64261942b2756166c319862d0222159430e89bd01b20b2c2d09460805f03844d1802f028a2024402837b0ea643c2126c81305ae21041b48f95049a0aba138c7bd137a1e4407089a309ca168c4df80290fbe224c21e89b905ae208446d856b04e1224e4d187bd137a168c4df80290fbe166c07086af103a1e443de803911b613ec2b584f91bf2104c3168345020e43c2272c7bd255a26f221ed35b0f21038607089c913821ef44de8cc30f2103864e088ed128a1f2427289bd0f822634070859f0b6216cc4df80051396398c53485d9160a14a4449856114760d5c08c8b1081c313944de87c1131a27044d188ed128a2e0c3f280e1138a3e5c38589b90fd224ec4a1843d1395250e3e48add0baa14a46cf493b938213944de87c1131a15843f28b830e0203844a28e630e1623b46828a690f9210fc4e58e051476176429444e59382268c4a285ad0aa624ec4ad89c312c60a3c34486391c262e0c3f287010e1a250c16587e90d8632cc04b80e31bfa3ffc308843f095a272c2728c6f14a5250e4e089a31276256c4b185ad1386154c3f2870d0e021a2431c8e13051e23b44a289430a3a146c04b83e514d222cc4a38385289d258e28887d10f85256e28887d1162e1f0a49dc975059a25d449d89c10b5a154c35189a311da25144a1851d1b22146c04b83e50fca1c043868a691166251c1c283330fd1251e4e085ad13722f1c08c9002928727042d68553131a2e0c4e285110f9223b44a287b50a0e11a48d38e13137e1bc438691ed000a272c702944313722f1c08c8ffd28fe2b643fb493b938214449049028926b309c4e4492f8f6a1ee46ec44e98586055460a8c0b0f6e13a47be492b89fe38d4494c1451011247634d89b291a7048431940c1818202420cbc049032d00c646980308d0f18e4343491b803e2b3248cc10b1fd1200634d8ca88d8f1f2436341cd839a096229ec2bd10011126320844883f314f40fc48ff8eae25ba10fc0cd043d035e3e68f7881431d5c373406f814201ba063c0c700dd0306060806e819b033403740d381a601ba009c01301ad23d64be85a312f523be1a489d091d7206c46fce3510812116a3b89ce906b274428389ce8b8b17144ec44ff9c6a0dec27f47dd90261e741bb837509fd1e764098809100e1d7c0a24795a35a27ca3b6d38f215e45144e7476b89322842382cad50a4d0a7e941829e8193032403746c78a0a150429c46c18a0a150457c4527801a1d644b7446f859a2612234c7b50fca144c32d442589460ecc1d880f9043a017a10ac54704290cfe07180eb0a4d0c3e42283731026202440385ef0bda3842138c6b50fc1090e0868ad284331f3451141ed8d82288c7c8833f131107360c786c683671ef4014418f8f7a001a0b3c705039903be2f9867e81ab262c15e89a4802b10944d6400780521adc00287bf002a001c16f881f04fa2f2c06a844519de50842c9859119a62d341db8109001903560048b4b0ad9001e3df80290d6e001400380ef0076035416c81811e322dac382821902cd03be46e801500521adc00280071f0215ac40e84f90fc21f7c65c80ef0e3632f2077c67d03661eaa00ac7bf000a001c00a8d430eca263c70f89a1131a1f3462e40cf8fbe26c200ac0ef0026)) (q (ReplayFast.packedGroup 6 0x33c43a68d3715c61e8c1bd84c117a524be6bb82d706ce0ac246dc8230be640e42f9800d04ea1e9245ec15d00e5136e2a588930f9a224465984db11b6381445e48db9126152c24785b3117a2c4435080af183d22f63e688b78a5222ae37b870d2919224e2ec88918dee282a434c6f70e1a258430e8a1290bf1bdc4fa48418dee279a3d9c36506ce0032362c86f05820b34361c7911c15188e411913b07660ec4091827b00bd16260a2880a84af20643a682568aaf0b3c58f4509824222aa20dd3ed0289078e13c8c1281c30d4c548408798de251a017cf170f1500ae017851104e21f0c13889c9005626ec01785570a220f94043802f03c6168c4df8005139616b413889c9005626ec2ab86a107c20f9414780e10f9223b44a2851508361f9c380870d10922e740258869116a3e2c6f38f730cbe1eec0998158883700bc01589bb07ca09c44e486a101c223b44a287e31c06196c10581350c7a29720f1c271139200ac4dd802f0aae1a841f083e501c2251428d85230fd214240498517062a051c47b82a912ea0b444d140e184e2272401589bb005e155c1f285b72781021e904851e805f00ac4dd827113921f244768945137a1f044c686a1010e270c07085ff005e4dc40fd89c50b1203641988d0d0fd2166c2d489bf20624e4438d86e9236e078c87885eb0835162613889c90f9200ac4dd89bd0d42021c4e18639005e272c20187c1131a398c47689450c39100e39c8402805f038404389c3137a1f044c689a3005e271c5248b07137221049364087810e26f43e0802b13761f945c19171275e1bc44e287450dce096c4ba926d0b123b94341458984e21ecc4e444e98e8a0abe78a813d1625096e359827d20e61e9c4118e6a810f021c2ff80e0810f26f413889c9010e26fc00289cb005626ec35087c1131a1f24476894503f627141578385057e29242c4825b138e17ec9ca42af8b36021c4df89c1137a09c44e487c1131a00ac4dd86a1128a23b43e481fb138a4ddc4dc893504b6268c1578b9284b71f044c68e6304e2272401589bb0d4223b44a2897524da096c7df8b9d068f0cc496242af86ca0d9c8784087937a021c2cf8271139200ac4dd86a10f8226343e488ed128a07ec4e282af058624bc4ba42af810e25142d488ed0b4e1f044c68e63173a24bc12dc271139200ac4dd86a10f822634476897524da18a412d87e3068e0a6a12dc271139223b404dcf731ef9021e2d485a704e227243e0898d0f9223b44a289c71f2e021c7dd87e7029e0a444248b9d0a1e3dcc3dd40878f82263413889c9005626ec35089c71f2e23b44a286290cba3eec7b4402b883e00ac04d89c30d721ac404389bd0f82096a043c5110056026c4e186b1138e1ae44ba8271139223b44a2920909d209c44e485110056026c4e186b1138e1ae44ba8685083e23b44c691a71f2e050461b85ff145616dc4e586c105ba26e44d182cf059a2634015809b13861ac47cb87e7138e1ae44ba868511da25144dc8333010e3a4c0b5871b0d060abc209915e813709c4015866504b226fc34289c911da251404d898d0f8226f431c85a32002384c3f2820f1f2e038401789cb0c461b0c0738bb48c473c5c449409b8056026c4ba86bf138e09c43328259137e27243e4850b1461026e13889c900561a14161809b0c720a3c0ca926d18421bc43328259137e038401789cb1e2e1f24483894528a2271428580d70bbe1c6c373845710bd026e0158271032a1994362402b8136270c13889c911da251451989cb005626343e089bd1c5e236c015898d0f8226f413889c90136270c51989cb1f7a03849b884f9137222dc41186f1127610343d1402b84e20a3c3e185110136270c4e480e10bfe28cc9b88771139623b44a28e2f18de188c4dc9367057e1fa43c58891107a00ac44188bd1f7a16e47318ea88c470384138828f0f861594288809b1386272434485ff14664dc427c89cb0f9223b44a2882303f6188c4e2871b064e1fd4090896a926b09c449a4a33800a26fc28580e10136270c13889c90f9228ac4c6802f138e28c67cb8a2e9083206c1a18840945f18e43dd8b07145b0a443f34a2b800a26fc3e089bd0b4630dc4e3802f902e00ba45bc27113921a2455087e50fce082c2db86c28c4713e4411854d0f46369c4ba43998ca63e1212dc98d1cc609c44e489c70d3625d49368fbf0731026e4d180e10c46096c4de87c1131a28ac4dc809b26b61f044c68271139226e415f9367102e272c45b85fb1ecd28ae4de87c1131a17fc20f827113921f24476894522d225d493686a303f63efc73189c50732208c1a28745027a43dc990439991da25147cb91710fce33140758eb884b703841cc809b04b6272c0028817137e250e4e388578b4630da12dc09b1372268c13889c90fe2209c4a1843d0d82215c548825b0e361dd44ba485791da25142908ffc84b709c44e48af3087a1f2447689450412096c5ce8f7310ad25ae2e78634873314441cc434589f2208c1a285f312dd188e07085650c460e664de827113920e1447689450f860a3c1cc8bb5012e1f943f4843d22310e664d185a3137e2b6c00289cb1346038413889c9069a457c54885e70731188e0708565137a026c30d862304e227244dc866511da25144b589cb104e10f436085210ee2256c7fe89c516ea2e543a28227137e106c4b7496b800a) (ReplayFast.packedGroup 6 0x1fe41a687f50e36073c6a188230de247fc30f840089b7173c3a880050daa0e82017cd43005e208c26d423f904609f411f402f9a86208c3e487d1070a1d440548c910de2355c017886f14e2393c0e7884109f2149413d8f030f5a1c6c12c8a910cda0e840b78545007a16a476188628a4b350c01781cf108202a45388c911aae1d443e48e4f10460f1c42f855b0a4a15160548af110d114966a1867f078f43dc82741cf815229c4648875110de350c41187d10de2107c2b186c9039e094c5fd83c70f461c6c52843c789a619646f341cf8ac602a46488d570ea21f247278d4310461c2c37887ad0f4a25ac27b8227049e35dc455854528fa0b3c311402f9a86208c378827d0a4a048409181cf047e00bc420423f89f2304a017c34d1a8609f46ab88230f921f443a880a915e21bc420f803b0fee2f8c38d896120e647fc12c84f709e20e8402f800d12be0d7c63585ab005d073e29281211a86355c41187c90ea202a46488af10d9e13dc27c84f11f86210401d800d28fa1a84727893b12c2073c1988868839f02a46488d570f921d4472787d115e2350c0e782590f160e820e7c27d0de208fc1e381ce92771cbc528492f8b52340a3a8c0a914551b3e6a1827d1aae208c3e880a90de247fc3d6871b04b2035c1d045259a8609f44118401069a350c13e8d570f921bc43fb871b23fe13c43d98d7681bb141c2d187c90e161fd4294857f096a037445544db910a35da206c7c91d1910061db83c785aa35da1d3c4f114610a9e7398d76815302a46bb421f902e32740b2c1451009037601e85a90fd203742c18581078e12d43678d8c8293141c1f285248153052470582a71a8602a40b2877510de087c6ab83a728fa1ab42a587cd0e1600d42a288ab08022b8421643a79a8602a40b2877510de087c6ab82a70e160e9c3a888aa854f350c0548165054e1dd4362886f043e355c11384db1c16152c206854528fa1d462a587c10cff3c6c42f454586621fa407280e916a9136e15381651a861bc4357881f0f4619ec25f892f00191036356840d28fa0554a40440d8f9a14a42ef83a10b9e136c16787d1083e350c206873715220d3431184f70b7a1f049e7440d8d5a1f342a5852909b617fc030870b1a861dc4484870d14d222cc7c58c7a854f087c6ab80a9265e28cc43786c5054e382c356840d04aa0d4c54882391bd910361d3870b081a50fc455440d8a96123c1d3942311550e9e356854b0f9a10045708bf685571f3467d42a794661b1410f8d57265e1f340b28d430de21efc357947d054e09c41a883db103a1e941298fea854f0a9c6a186af02ca28cc868800d0de20aaa1cbc54519f10aae1b886af21a253046e987a4854f350c35781650cf6350c3df86af1466087c6ab87cd0152107c1fd8415072e2074448889307b6151467c827107420a0e3de812a843f05946a186f1000a0e84141834d06d20dec1bc8373001a129c49d8e0b043e07cc1fd84cb100a205c8848890843f21bc362821e8507350c378893b0506173c00283a102ca350c705900f15c64cbc40b88910b3e308a141c165101d087e9978d2128da1f8c24782aa83e71acc0c0867e82cb05940a4c7bf28fa02a43de87df029105966a1874d1aae1f342f987510e3602a420f86651c161bdc38686a112c22a4406b87f5069a0e842f181f3138a0d5442a887302ca4954359818119820b5401d816682cb0d543e68d430ee221bc362840d070a3e3c9d4414990be015443740a99a86210405481118e9e17a2054c8411466350c35880a9082219ec38d874d1aae04440a48bcf1121052601c84fa8223350c20886b10cf61d346ab8e0b0f9a1d4438d82a71466035c01c83a1179e2a443fa8891069a173c487814907aa321442f83a71e8a28fc56d947c8153350c42086b1015204442f9816500190446088947d043e28cc362886f0dee24c44e2421f9a861ac45ed8371043d04466a186b117b61efc70587c902220b3c141821f147f28cc362886f1a8634843f1840d1aae00143a683a1158a462c448440d9a42123c3f1932f1ece37541a885e328da0aae1c6825511550a0e1a6837b0556355c206867e82230ac41a6810d06f604246ab8b9520820e82054c3fb108228cc43780a9112215240888e0b0f92442402183a1000a355c44986c7196614e496187b50a1a1c3438586a311ee012ca2e865e822322443df947d0f7a330c42f40a9946600e46a186f109f202a40888e0b161e15ac40e87bd001a3d2c08391a307ed04462e78d4309f20fec35886f10f92153c52087a3102e355c3fc8539069a142c15b83a1031217ac00640a99a8613e4519803907f61b1435886f1147e382c52087a30f4e208c40b8253265e355c054885f0aca04441a68ea3056104465ca8391074204442dd862e8153153c28286c7062e178c21e88ab06a60e441c680a9050529066a1871b0e9a19e46ab8b91056d28fe27c856b103a1ef47a58b5f0c5928ce6a18a330e9a355c38d913f05b2382c5488a35869a2e7a519c7751a8528c640c93f8928f251c9438e0a92d71e9468c876e928f0a3c2ff8947000a25ac1d04a2b8dee284a4a3cd57128e0a3c2ff929a928f28ac4a38d5694570c7c0028ac50741251e2ff88930f9a28ac2d689469457350c35e86f10fea2b9438d932f103e41ca4b5c8910b3e51f460189478f7a217a49dc6af1022))) (q (q (ReplayFast.packedGroup 6 0xc440982d3049e14941bb83f90019149603d82d3049e00c440985250a8a1d343b0800d020a18c42cd8d430f7e4d9c3f645458a4a1e4413882870fe21ef41f58def202d14963df807b05a6093c018881312c60df408293671f8e18c21fcc4ed02490b4e409880880f71efc00283f90a4a1ef43c88def00f618e416989fe80f71fc403d452590260dd42928c9486eb201c40283750289149640984db900a3e540a243f987f209c497c9349102600143de8807100a051467889a9135626c43d88a9e86db0484006429386d60db400681451026422a018c2930062204c292837906f6051458c800c852700c4292837906f600340a2881312c60a4c2b387f107d60014845827109b61f3c97c901689b7136c50a45258ace15ac29d8005134e26a40a489aa89b7284c3ca8c50852700c41bb8375001a204c0a288050ea60dcc4d983f900621f741b9829313622f9c4d742938ad600c41b989a68063159c2b5853b10261e7401883f9100e136c404926f0bda440c40485cf0fe20fac9aa40318f3a1fc42b383eb0ad6001413880310f7e10bc292879505261512292d2110f9e0a1c2928ab113cd14963e7869d080a154461689f488c727d44cd8e33130510be40984628063204c018842f08c62852217c56b13d2159c4fb8813085e2022018c79d0ad6159c29280311426279c4fa8551805e327a018c5250ace001401889ff05a6470c4cc45458ea21fb2292c81315c50b4e0a689f2849b02644f740318f9e190440985670ad61494169819504e2159c3df8791049a24b401842d384e215ac01d87f10ace0fac409800505a6151435e9487125115166cb8ae712e10b4e16982d912e225f40a6897a8a4b1fc41f5853b0cca3d6c9aa44db902637244944463a25224a21fcc81307f22bec0a2443784e2100677d8790867f1adc58e41e3886e2022017c02f10be021c19f402f810e382c054851100520e842d1802f265e2dfc3618087805e4cbc3a880a919222bc43858d430ee21f241878d57000a0e8420081e310de1b1453884db010e217c2d185070ab64004572851b0a3a1eec1078b9d10ba231486083bf123604cc75886f7120e12d439f40878a9e10041878d57000a0e8404388410ea21c2c6a18463112213e440b85650a4a166c3168145044e2ab44554525805e4cbc5bf87c128f9136e385806100c622aa0f1c1e3112215840f1889108c70c3c6ab80050742167c200802f265e021c578870b1a861dc416581191846174c45580610c221ddc76941e39a86021c42086bf061e355c00283a1005e1bc427c88171932078c3d181450ea60f1c006885f0b4651a46904401861e355c00283a1005e244c997430f805e4cbc3e487d10ea202a4648830f0d0a096472783a112261512187c7c90ea202a4648830f14e210047278544880302a41878a710d8a021c4208d430802224427c802f265e1f243a88c910de20cb457987e910be166c2d480e50aca0e841c982530f4e1c6c62d866b0b9e0fec2c8923508950c3e017932f05960c3a200c751005e4cbc85b870b0112518c455430f8ea21a240ca8751005e4cbc85b87c9015232443858d430ee2393c4558047022700f419681130c29063e3f1851a810f0c3c6ab80870152063c70586a10f921d446488af10e16152c2028e2f213a19141cb8767055628ec444883308c60f641e5430f810e02a40c78e0b0d4200bc99787c90ea232443858d43061e224440b854b080a294455c839709b61c6c40588ab069a0cb408982cb071d0e5e33782390cd5021e054818f1c161a84017932f0f921d446488af11a861dc42a584050a1614341d08005213a19bc6ab84030e1a367430e832d0fd20b2c04342a780b613dc0efc49f1e5d063e6bb879103be1d4420287cf054e22441878d571126063c1cb83a0861f1d4420287cf000a0e842e88396854f1bdc4b0870d03be0b643a8802f265e2bc438587bd057a217c61f8e3104e20c3c6ab41df8ea221bc36282a702da1d4457886f702aa25840ef42a78152107c5a78751080a1f3c648866e805f00bc70587bd005e382c3df885f005e382c05480290742168c6a1947d0802355c15388910a4a31241384525903e37240a29498854f00bc70584011aae51f442f80a91a86207c2ff894704e222546e4836329321d4c456810b054d100642f802f1c1602a401483a10a0e168c6a187f10802224429286bb108215445f845258ea21f2c0178e0b015200a41d0885f039e350c40f86f10fea1c6c3d184d30aaa24fa200d47d005e382c6a18401083711145a5440190de00bc705885f0152350c40f86f10072015442086bb09f22c3c2b590790f46360c3b741cf805e382c05481cf1aae100401485df0741073e0e78401805e0cfe3de8e0a839f350c0178e0b0b9e00141d0885f0b46141c0e7889120f2320442041cf800a17441d0402f839e355c01788910f921d440548c910e16151c449833f196649ac45b433f8d121d420e7c02f112202a46488af10e1600141d080dd8ba2167c3f4820f0f92151c285833f1cc21eec2c08b9d05e645fa017cd430de200bc0e784f908361bc46a180a91046073c27c823f007200bc2e787c90fa2355c3fa871b23fe1e8c781827504b20e8406e885f21ee159431b93210246003402f84cb1a79073e01787c91a8621042b184db039e09f401785cf0f9221042b184db1aae) (ReplayFast.packedGroup 6 0x268414c841f0a22289434d896d122a13cc0aa829713110a6619885b30fdd0a5e48a896d0d361c04288841f09e6055c0ca83850f9213ec32d85af0fde0a6414b85d7090a37943fe87810b3a08bc8c945d7832a107c288838512da245442482051086227c01b83e91d2a181405b45af8b622124102889f0c022dca27dc7011f26272c31c84ed143113ce32e86630fca1f9c31e85b30b620cbc67444ed91ce26da269d41d136d132651184c9186e1f043b544c993ba29244d044438b3614c220ec63f20a10f3631d884d109221f441b83bf188e1b7439181da868b20ec4248861216a20da183c0e301ce02da0e6c01703990b8650085a313e9033e3df89a1019e28443de89fb07d640a210bc011140d07b612486e8819f1ef406787bf175906960908666819f069450c80cf103a07b43c840cf819e00b20f6c989277a288a067c28f019e1aec0d281ec819f15ac0678307136d06960ef856b0d6a00b44db83070349077e35a856b054e13e45308039068a104422a92d12641073637486ed099211da067c21703be13cc26982a700620b8421b8283039a033c3e683cd1ef2280a1e6cef31ef2175a067c71b019e107433d42e18f221ef4014806b034a4c9c1948a492002280a10bc6f103be13b4279856b0fc20a9c3df879105c21c6410b82230eca0dee185837106de00320efc56b03be00e422a8453079a0dea0efc56b29aa016c2b581de880301e403a85fc854f13e440e86bb0ad600e427d8455079a0a9c1bdc7bd07ed00b63df89a0801f0dec018802d019e003c4db840105ae1ef441087bf0fc215ac8b48bac88030dec01880cf143e10043c8803127a90dee016800f0e360dec6a185af088615544e945af819e1ef42d785c58ed61f922d7c0051be515467958c4886f70dec2e280050b5e465c2a845af86f626b22a8d27f08010dee1c280cf06f600143de812b18950dee067837b117235cc3de87bf25550dee2d7802d001e1c6c2a890d112de1f5c1bd8ffb101d06ee0dd8cc08b5f1ef42d78005080218567958c368b5f1ef42d745c5819e26da2d7c0cf24ad155640a8551900e433c40241cd834a1e42016c401019e16bc38d802d0aaa187c4d7402d805a100438e80cf0b5e00c400285510e3622543df9372805b1714200871d0c2a328c13881cd111e1ef40164615819e10042d7871b0c3e26c22e2c7bf1e6d15560e68401019e16bc0188a87000a15444ff81190a9217443054551950e35742cf871d13fd10060678a230f7e1c6c00280310b8a187c4d940cf819e26cc06787bf0a5a10043ef9398880351dc3de84cd019e1fc43df8e1f043225944868dff25da0ca44e3812b20020762067c7bf0fe2387c0678a491bfd033e38f84011416003c41080cf0fc20b5c4d840cf8e3e100450587f11c3e033c16081950f7a15ac99840cf8e3e14b4067898288031c7c2ff87bd099a3edc2aa8ce50ee62e220ecca030e3e28020e6c9d913ae1c744ea402d805a27ca007c00f000a15440ec871f001e073414189c6839b073435b840083b3003c0028a1b143e1cb439587bd099a04ac1388961121220c40c1400f839a350c35b800f0c2a260c50d8a010e361efc4cd82c1126209c444a8a1f0e5a1cac3f38331065e076461b4615839a1adc30a80310cfe26144be801112fd19fe00786150d0a19fc34e8ee7132a1aae59589aa8d3b00c46768ee7132e00c459589ac8cff19fca28899c8cff2cac4d94615839a1adc34285510e3e2614a2887bf1339003e00780310c2a37fc4ee4615801e00c430a8d430cfe280c51187370e6a259448687e50a4216a42d38a5a8cff003c01886150e3e154230ac0311a86286c50089d7143e1cac39687e50a4216a40ecc5a72919003e0078a1b14020044505400f9a86003c0ec45ab8b3e27420ecca0319c22832007c1cd0b561adc3908723001e274c4fe890112b22e0c2d485a703b22ef2007c00f002225f2007cd43001e167c4e889e109c21aaa007c00f00222742007c00f002227822d7d233143107362d58615039a350c29685af143227fc0188ce1150d16be38e85af246518562d589e90a5a288c0188a0d000a280c8248a148b5718544d986b50a5a16aa30fc369102a201a30ac6b50a5a185450f80050b5f00c42d78a008c2b1ad4296871d1432001401889ff0b5f004454345ab8aa21c6c3e9880706e6001401882710f7a3cac62487908aa3288c50f923314321adc4c48ee70f2115163d98ca7001914963a286e889870274048449f936e049c511444d8e3e311a217c81b207624a21fac8311f8a3c32169ce79068108163bc8781040a08bc67542938ba217642d741bfa8f606fc236870f0b82165c1fa80d2849305a482387a683c705140f141a593ba2924511407b8b522122018c7bf034a01ec018881304921d343b18761085e0514226800c849301ec3c88293028a200c3af8249005e0b4a0f5c9b303d626a2149c7bd0f22069403d871b0062204c404824f05261134006875d098600bc316859b27de2924a629499190609c2226c07711ad0a4e03d824f0062204c3a98ab705260034017810506ee18c49b3859b0fd9069603d81a5028a1d7c124875510061e446a182d385a61f9a1fcc34f13550b4e18a831f061609c20d2c07b05a6204c0188e3b000a1ef4404924b16c6093c00684ed034a18b409180390b96127c22642d380f6)) (q (ReplayFast.packedGroup 6 0x261c35f86b313d6491c50b8157029e1da431c87bb178a143c8c8887b109207742d48bbe81ef0a6463840bb904613c407b85ff08c60c742538077046a00842a3831f1f261fa4378848f041a096450285a91b5a02ec50e832702aa1ea413e898688c7129c18e8f9304b2154428882351f26083418f87e9091e1f240108547050e0b1467f84631175154611a8f93041a0c7c3f4848f0f9200842a38287058a3e9467f89ef08c736b42bc42598de2096468b802e81ef13c44118f930de21e8c3a4802e80d309f43d983b701ee048411f80690076521a11ac287063e08d217dc83b10c215f405f42359dfa322a0ffc31f0fd23e4c14385510c8504d62a3831f050e001411a8f930fd2123c2fb82c515fa2a9467e820d10762134430887d026a0bec67b81ff0c9202fa17dca03046740044fb4135850e106c11a81350bee0b1457e831f0fd233f42a38f93091e2a9410688490bfe144445d823308c62762119c31f0fd217dc1628cfd0a8e0a1c57e8f93091e2a94106884d10fa33dc33381ff863e0a1c17d91cb046607fa333cf93083617dc1628aa5041a0c7c3f48cfd050e2bf424785470a2217fc45d87c90afa1eec2fb82c51f26194455246498bee0b147c98287154a1f2428586438ca21eea2fbc235063a3e4c3808a208baf206c7118642826b0a1c18e8135000a106c2fb85d7103610bc1b5876125e517de09a841b10360c7450e88df0bed181640d875706d517de18e89b5026b106c40d8235058a17dc0a28605168e31f409a89b28c87206c1b5924b0eba003209ac00513560c7c7dd87e919fa0a1c57e8f93091e151c4248aa50f9215443dd8135106e190c4d74605863e08d492145f7863e08d4921841b1036388a2c5c70113ed08d67c982350c0a1b3401742f9902e221211acf93005e08d420d88170e8e199a11ac2350bee0c7c7c982870f920afc7ef87ba846b17dc18f87e91f26123c378841b102e001418e8547050e276c47889d10f921eec33f858b13ae1ba40e98649046a0be2324c2870836205c7c985f7063a276c3e4867f0f76051434e88068b17192437f858a8d3b1bc41a69425240a1b4c4eb467f8e8e1d344eb8ab113a917de00285f70a1627422fbc31f0fd23e4c247841b0bfe001418e8547050e19fc2fb82bf17522bf414e8cfd041a145445d8551109119fe288841b0bfe001418e867f063e1fa47c9848f0a8e0a1c15f8ba915fa33f4106850b117519fe2858a0481ef0ec48d580f68baf481c50b85d714090dae403880506d60512333c4db063a26d2307c8170ccd181620d88170cce22144d840bb863a24442a394251676075c05d8a5a8baf142c558458b9ba21b4c2c545518afa143c09891ca8837001418e8547063e106c2a88a0511fa27f472b8d051f261fa4731848f14d222042eb881922f216aa2ebc00508363e4c01787470de2201c1a68b092849162e8c882fe8aa3001420d831d0a8e0c7c7c987e91cc62b14017848f1b0a16a448087471092118c274c4e913a5118e3e4831f050e0afc2318ba889d3403c4d644639fbe162a20dc31f1f261c045068ac514050c763de801b863a006c18f841b140e40044fd441b863a00c42a8431d8036175a093c127136d090e24a824280371ef418e84631df2106c40f831d1df2006c20dd3cd1891006e143831f003600a420d8ef90c0a0c7418f82eb1f264af437882af8e8a0aba20dc31d08c6006c014831f05d63e4c3788ef9257a27dc3a2881f0d5e0abe15786e8863b13a4231828f1df227dc20d831d058225ea274c463003600a477c84e910420a1c18f86050fc215ac29d828f01323a7430787df169626ca307ceeb1c1e25e2302c6af0d6e3cfa274c31f050e2e6a231c01b0052181418f8287051e0bac46889cf1df22764357881d08c62e6c3f044638ad63ed44e6401b8c0a006c4778c488037154400d82b905be0c7618f8287053a2a941478099203d006e307867f10420a1c14782eb1df20e5418e801b0d5e2d2c3e687bb0c76118c3a28ddb09d21bbc33a90ec863b1fc418f89f7072a243410c85a3063a1fb233fc9ef063e0a1c74e89ab0fbe25f2307c7f1063e183c48289f313fe1e5446187ed23b20c7637b870b0e1a151c18f82871b2e3c9431e86512322077418e90428c1f0a1c3e58639072a1eea302c287148e0d445bf86f1284a2cec0e98605005e29dc29287bd13e600a43e586390cfe27ba302c287063e1ef45248eed13ed151e2a389690c0a39122a3c08301020c7c2a38949057e0e4a2a3c2871f261c044b2831f0fd2021c3788e5712721a744ac859f0866256404080850bb2151c307469d8f921f440318061008200f401f823f10462534350869d0e361d149d684228d3b018c0308041007a00fc83986e905321acc0e9895508460bfc31c867f8afa1eea333d24b064e388c0b2461f8d6641ca302cc030b462554943896901320c7c143829d0a2200a4160893908871f7c4a043c388862dfa1e0c3c10785172e02e80590b95058e0b182a88baf1ef400288dd019d174e766800c8b8b014c00645af8f662d9227dc2c514491366166898885331acc12c429789b2174c304420594461c042e28a2309921c04512869b070a28444b68915052e27b427087c113420a6427d91a11efa2f1410244fb986e3eec2d88f6a852f1f0414b44f3841623dc7aa4297899228448ee8a230e02) (q (ReplayFast.packedGroup 6 0x24e40df806912ca251413e83b1076e0c5489281210fce13dc37880bb061d07ce0d58959001e24e403f893d10360d0c0a29499039f01cc4a2407f80fe25640d5c54f1b42020e2e885d9086501fe0e7854f001e24e416880550f9201fc03180610082020401e803f162e108c3448639016e024c04182a9028e2b2c8d0816b035606c44b284f90611020e02a854f0d12003c49c82d1062a07fc4b280830469073e0078939162e25342a7806300c2010401e803f08461a5446a41bf8d3607fa02ac055058a24f202ac05512b215840df85ad0f8225420dfc0551cc2256202ac9410a9e0ae416282cb127a252402a808312ca1a6c76e8964810701543e4800f1272208c442896d0206020a038c74f00e1040e411827d0fee1fd41a68ad70762048418a8327039e1f9a041c823001e24e4442896d04fa01543e487f7069a188c1d884f7062a42c43d44055801e24e438d805512ca09f42a6894d0076020c342869516da2572041c00f127201544b2871b0a9a253403f8085085a0fec0f988d480ab003c49c871b010625b434d80548107206c1b483430b11015638d800f127201fc042872512ba06043418b1d07f61ae4216894c801f01544b482cd0206252414c821700c200fc031803d0082003c211805512d21a5c8da8319128a047c49e82a10102020c1c887f3069a1cbc4b0807f034e19a42a786c7055625440df89548207018401f8063007a01040078423010601fc02a89690d2e069c4a0816b157a018401f8063007a0104007842300aa25a434b819502050a86030803f00c600f4020800f084601544b48697042e316c3e4853716450a6610b8061007e018c01e8041001e108c02a89690d2e259412cc7251db9085e02a8969059a085c49e896d00c200fc031803d0082003c211805512d21a5c041807f0102069c0b58941129625245618390842f25b4030803f00c600f4020800f084601544b48697010601fc1618073034e05ac4a28bab128101563c8805512ca018401f8063007a010400793bd08450156007821712921e443de89510052255428385a300aa253404c851d0a763f5416b8940842f085c3df893c842f0aec08fc3292369003e01f80630082018401e811f291a085c49e800f089e25a2007c217127a003c4ac8e991c89003e01f80630082018401e811f291a1bdc16081950106021412c8965001e1df212cc07f0102077c3de894d12a202642ac80b6842f085c3df8968846b46d44a44217859a153c01f80630082018401e811f291a01fc04080b70f8200bc0d089510d4618ec15041a1805e1f9208fc1a10f7e25a43e089510a82068408f8217046a06543df896904b2020c03f808503fe25943a28f151bb6208c33a816b07f604f489d805f034e10b409182b91af225342f487b3076509664ac85610f8225442d68e60846b1a8c12c8968842f09644b48083010a1a8c10b894904b225a4351823484b31efc0d0c083010a06844b287010d3e1e020d0c93d04b205ac0aa808300fe0b040d04259823e3c5211ac2c9023e020c03f81a702d63c5208fc6850106021408f86b1042f3bd44b2411f846a24f43e08951042e25a4342811f129908d610b89690d0a519a10bc6850f221abc35a87bd12ca25344a8870107ca377a0ffc083010a3bd20c2ced904c5055e3f38aa108d20c8c190841d1ea903de9a18090819f048431380bb864e47fa03dc5eb0bce0032016c02d0b52169c426402d8fd21f94196870b1099002603d80cf0f7a002422289dd005a0ca44fd88dd2002281a03dc7bd014627ec3df8f45134100263de80cf030a284400480bb1445002603d8a11019e00243de80f713f501ee3de807a81ef4f743c840bb8052085a03dc02d0ada15a49ae4073826a01ec72a8135063a01ec512828f017601cc07b937b03fd01ce05d813500f608d40108547063e0a1c5088ac51f261fa4106848f1076218403940f7826a01ec18e8a25058a0a1c2a3831d026a08d403d8ef9144602ec0a7831f053a055c07b8147144a0a6413e82588533024c11f854d0de21fb42cd809913f61594298932107aa17cc8868a1884b300ec12c81d081ef28943e480210d0a0a6435f86b3140e03dc4f6425985aa26da07bca190c721da45e28a5c817f159480640bb975e04d403d831d09f501ee05d831f0fd2449c05d87c91f260c7c3f4848f046a08340108547050e20ec430807b00e7511c03940bb846a0c740348f93063e1fa424789db06a208342a380211676037c41d8861172a02fa039c2351f26083418f87e9091e151c010884d10fa20ec4308287177a0bd2034cef9026a0c7418f80690432288403d807280d301a43e4807b063e01ce5de8f93063e1fa42478235041a00842a38287058a33fc41d884d10c221f44354069863a01a47c9831f0fd2123c11a820d0042051c09a8547050e283c682884d10fa05544c3865100e61eec0a78bbd05f60772039d1c1248e0b540c0807280d308d40aa831d04b203dc05d828f05d6261c4da882305aa01a212cc31f0fd20b1467e81ff8f920a1c2a3823500420c7c3f48f93091e19443dd820d0bfe0a7428a807b117503de2ff825901ed01ee11a8f93041a0c7c3f4848f0042151c0ff807a84b308d47c9820d063e1fa424787c90042151c14382c51f4a33fc45d81ff109103de3428235004204d418e8547063e0a1c07b8a051c96) (ReplayFast.packedGroup 6 0x197a16fc6bf09ea1152163c41309de114a10dc32905463cc4049865f07aa0f0a0e6c32b0eee1f9a0c8c6b10e9a01848ae40598f220164138831f050e0b7c788897c82cf0b1c6e5405980b227f416f86bd0f7e26540c8876713a226ac5248a03103a291c37881cd06e20dbc193800d09e250b40b341cd8ece274402c89fd0f7e265416f8a491406291c378881d1356064469286bd04361db43be805f03d229cc0e6874b20291df63b389d10d7a0b7c4be805913fa1efc4ca8a491406207452386f1032226ac10d876d13fe1c2c38682a713c2055447e80d916fe0bec1f28e368437086ca60834b01e21eba0c8c191135506968ff84f109ee0694006476980ba09ec0f481cd2399064602c89fd0ed2207416f897d0f7e265435e947713a20aec1948a470de206441a6837106de0c9c00684f120461ea20c8c81d19aa0c2c0f481ef032240543b6c6af0e8a1e923b4c7bf132a280c52489d10ecf51dc4d546bd8f22280402c89fd05be25f435e8a0328a20b7c4be86a50d1a27840ef89fe8d7b0b7c773897c80b301643b443618e560a8202cc5ff0a220e543df8f2b0a2217fc02c42df86c21ef416f8f2b0062002478f8a03103a1af43b689e10ad61d9c3f0476d8f7a27bc3df8fb513290d861b089fe8ed31ef44f7476785b226aa1b0c7df13550b7e3c887670fd20c5418f827105be1f940d086f10e02280c35e827d103e41cc1d88361064d1d9e5bf89d08ecb168414c44cf86e6201c26791750f12042c739475198fa090c013474f86ba26aa397c07900ea0bc2390d34d053d1c762ce821e88b7075c0ea845a8cd319a4230470596de087a37ec2f1001a4a8c404422586f2089236ac54b132108ae75989a08403118c36c40018d1e000439287cb21561fd2000c7cb17ca1a3c1158293115e0a843928d5129421f9c3f280eb040212042bb82350002117a115c7250ef608ac5e446d393223e4c4dd46cfa0ce43d2362c48b0d6d1b0e10586b781d60bea35ac2cb13a91a7684989b08d331bfc37e821e8cff283c8ef85d1000a2812334c293115d199e2908af3043d19264ff8db713c1190e31c89f28c4f0a6410f4157a24a0ec2007c00f02ad00b6007802c89e7003c27943cd801e0f321a2c00f0689187600791b88c1b003c51e43f5801e0fd222dc00f08b51676007859c8bef003c431457d801e18722bcc00f12b515b6007888c832f003c0cb43dd801e0f722b4c00f1c79159e007891a8aab003c713452b801e14aa0fdc00f03f51276007849c8aa3003c7aa4183801e060a076c00f01d915260078a5c8a8f003c6754537801e229228ac00f25d90cce00783328a13003c5d944fb801e3ff2262c00f28fd10ae007842a897f003c5ba4209801e0822235c00f230d118e0078fc4889f003c3e24443801e446221ac00f1b3d10ce0078f5e885b003c47b4423801e242a1a1c00f1d8d0cfe0078f48863b003c7374309801e36b217dc00f11750bd60078e5285af003c6e042a1801e28ea14fc00f10a90a6600788308527003c41e4283801e212a033c00f00cd09de007883a84b3003c426404b801e012a120c00f109108d60078a68843f003c5ce4217801e3672108c00f108d07fe0078b7083e7260478f898483c70a4c4e9409f813e02420e8c69914a1073e26785fc83671db43f240a981521f920b3c7a922ca09fa0a8c7471c6a13fc2c4414d8dde131c41741298d721c1207bc23d0421029e4df89bd098a2702042ca030b4627da041c00f0a822cdc7cf9118810337c431a407b810e3382031c6a7176101863588b5d04822b8a02cc79313dd01564158996808307c40f480cd018611ac02f403f807e04a435b87910f7e1ef43ef804100c6149c040871b0cf619f4208817b00b2029c07b805480b30104031803f0fbe01ec040871b00b6016438c80608103111465c8ba70011018635b867d0f7a1f7c3c886e900c22c4a03dc06300820b7c35b87451faa207c6ed827d086a1eaa031c0410f7e1adc0318745103e376c13e8b4b194212fc3d540638d6e010416f8063104200ec3ef87bd0f7e04a4041807b0101020e4d489b310ae26aa040c16702f64e240408759001a048414f82770772441c0e840818cf6476c136893280c71ef4020879100c60c7413840638506339c795879f170a0542020c03f0f7a1f7c3c88009008201861418055935205344d5404199724e5400789a511d23a9a01fc757067e00144d580310d6e1d5c2aa833f002a26944d6859f02321524305403d8afe115c67086f1014100de2da8d8e803b003c00e8ea5006d003e02a8969039e003c0d98954801f0204042800f12b2020c2cf860c801f018401f8063007a01040e7842300aa25a4018896d0bbe003c2b3856b12a224844a6400f80aa25a4018896d03c601544b4800f12721a1435e81f283c701544b4803112da018401f8063007a01040e78423001e24e44a082d90fc220740f141f392ca018401f8063007a01040e782590845078e78f8964839f003c49c8055088625a20dfc68f115106ae3f38b8b1521047e2788d1b0c59031e278800c81771afc27c8c99028a153411f827d0ea60034090850920aa18ca03fc817043e32743a981e280d3031c02f4055928201a44a4807f127a015408f406983e625b40d5895900d201fc49e835d039d01a6007893905aa01fc49e81bf00d2208c4b24069801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14ec10c89b5134e0f5c2ff837f07f21dc440b83750e3618ec09c822702c904e63e48ba300ce232c3a08695080a19bc3e487bb0272127439040b1816210aa1bac3f9043226d400c89b1134e0f5c25589af0e9a205c1b5837489571a546154375902e1d34571807f06ea2014086837d0fce186460e43f987ae269c00c89b1043226d44d983f926c510be5d1872305410fe610c89b50d4e33dc00289ab18a216a42d388e907f20dd440d861b134a0f244078a370fb60ddc11a800d094e14dc15087230e290fe637a8219136a1a9c474871b0ec21d8c3bc8715001a135c925853713490c162cf8ce10abe037200cc219003215cc00c800506fe26ac4d68219136a442400a841f06090f5e10c8572803300644b98219136a15944d383d70d4e1a544d9842f135d0f5e2eb83d7135e00644b9842f1366269461d83f9134510be35988170ea10fe603f89b314921f044c543d78aca269c2028219136a14ec00c800506fe26ac3e48645155a0e2e31c8b21072e1c8200cc019136608644da86a3032a00144d5853b11d230dc380859f135a15946bc89a706fe00d45e1838b135e18143ab89a50ffe34ba1c5c7c9080a2ab463486450c190dd61b583750791006600289ab0a7608644da87c906fe006420f8565135a00543e38305935a08644da88e90b3e33842bf870b114e037200cc9a70ee208644da86a3000a26ac29d87c90ae617fc40b80190b9e177463e89af0c7210141cb849c8033205c002837f043226d43e493550a721814013807f18fa0fec086801915e908663de821885c332cc30487e50fd2397c2448442853b1ed41c5411b971e421a04cc2cb0609007602c8a0513de156c04c851f058a14742db85b5205201cc4df88fd1f7608d4432829d182a14f4151843b0f6e0fe44e887e307ae0ef41df82e1003a046a170c35d00b2281479587c913de1aa4170879500b228142178a070d82520415042e19e5619ac6a8872505c223ac2fc429d80b228144f7855b013223f428f83df0132156c28e85b70b6a0b147dd821f09560a740998a628957156c04c82c50a3a147c3e4829107321eea21dc2c501323054151828914c60cbc10f428589e213dc4118fc3227622fc082812312be0a121c9cd0d064e1e8c781843b00be119c26842c9859233d43548261156615642e58393071a42243f1823517ea31e445984af0ad6138a1c9c2c904c2172c3548559156633d425d8e931e7208d41c988b3171a12b411b83dd09c50e4e16482610d52172c25d8bf50fc60e4c2ac8ab31d26087c79c87c9072a153c29c84ab015e0a6411b8bfc8b970cb49d244bb8d520b242ac8261156612ea2acc7070bc912ee11d86a90f92156463c8709043e0a6425d84b9072a30322b5c2610d52156411c83dc8ab31dcc25787e7086f0a64195821e87bb0b346f642f59df2113c4ca425584aa156450b4255832a29c452389670ee2123c15d87c902aa166c48283290e1a0a6c79882a30f720a2432f809301d215541ea83dd048227cc29888370a760f641de89e5086e2824492853904aa0bd22acc38500160eac3de89f28a2b2cac4d7426384c611160338882874f13e42b293ed028a0f1c31a827b02420e9c00644378aca17fc0aa841f0a220b143e4890503f6398c7df821b00ae284c11a804b043e27547b988711102228432f83e9000626bc78088eb290228621d7cce114110b662ad82cb0d822fac14c84fb0fc614a4548859d07190abe16784f709e21ecc311426d875e1e6c1d940078f7a001c03ecf2b16fd00c62d8807c805314a42fb400b8f7a00c400d89f3005201ac13689a9103a00c4004800b0a7615ac4ef839510a636da136c01b006200a44f7826d0b4e16a400489f311f225ec9298bed043e0a9e78b829884db006c5bf89ce8433006c4d441df8bbe18e4219925324d615fc2048668824b0584136401b8f7e006a07fc1ef0f1900fe37490470f51006e28880ff000e016484887010a22001c02c85a30a0e1e4401f801b1fda04941f289cd169627a2092c1df169604944e641df93d204962ac851a81ff1e4401f8511024a03fc45841258a2204ac13880290f22006c77c8f9327321bc4017881d0d5e0aba07fc0590b4600fc6248b7f04e251dc44d40f987ca1a946a2403f803615ac28880f9103a1aec3f0879103be0a9c16c800700b23fb44d24007805200fc00340f98f221efc07c80ff26ce09c477b801b0062002410c890d0a2a276207fc01b01f2111421b40f98036144409580f901fe51dc02c8857136503fe00d851101f21efc09580590b463dfc288812b10ae016207cc12b0ad613e440e87bf03be03fc3168635024a172ca2480f9020a3f7207fc56b103a1aec3f0879f0f7e04ac01885fd1a1e041c69280ff1bf11e7e27c8077024a346c8528d8283bf1aec27c81df20f229842658cf28f3b2044571479390123fec436478b8b5a2fe2267c811099d150e2ea87f90a5202242fb40b981722cb2128c2510019036e06d80bc80371e446618543003601643df8a831ffd006e288812b0f7e09c400d89968efb0c8c18441d58f761b5c36c828b08ba11640ea854883bf11140ef4777819a0c323b3c52905411d2e231821e8dfb2b8414c948e8d7b138c02588b4836f09140db44cf8062133c404880506ee1d4c37e44f58b5210b2277ca1f14d6288a1e1c7d11a5902b63db8289015a) (ReplayFast.packedGroup 6 0x2fc8278121039d09360388995049a016450289ef00e2265400e871b11fa254c5da85b50b6e15a421d41d980b2281403489e109f2208c00e871b0e9a17cc50381210c66173c62d418380d2278427c8823047e25f400e871b00b228143e4869713fe1d342f98a0702424e6c319406980b22814350801d0e3617fc83689ff0e8a01a2081c7c90d2e46943208e4f0bee2f8a00ec5ff05460e644f0801d00d3040c500401d80e226540c18073137e076400e830b19aa01a4373401d80e226540c1801d14060a8c1cc89e103b2398c41185ff11fa1bc468687e70fca048c1da827d12fa05547df8e030d6d0e6615181d9003a280c007818300e226542ff88fd0a9a25f40aa807328a226fc5008fbf1cc6119c3788f330cba377c3f287b707321ada233ccd5061626ac59682f580821b9a151c01d1406016450286a10d4627842a6897c83b301c44ca801d1406076427b912509ad076618a90b1062a0074501800f104601c44ca85ff11fa1e8c3d4868504fa25f43f48073137e44943f3847d02aa398c7ef82a300ae197c28c82fa803b01c44ca81d9140e0bd47dd801c85eb0cc477b41d98bae076200ec1d900b228140c1807111fa0bd44df8d7d09ca1bc437386e9003a1fa418a8069861a01060f781e900820034233847100d1007647e870700e226542ff82fb0a220072272c071132a0e142ff87e500ca1c94395872d13fe13944d58059140a239c4be86a91f7d139647e862680cb016450287c911fa316c27982350a4622cc0328ed909c913ce02c8a050ee2121c29b41d980e2265450084f31f7633dc19881d88a471f2410f8235053222045c693d91dde0612259c6d90db6191c24084b30e0a117a279c183140e206c40341d994020164502877100e226542ff88fd03b2314427985110c3a2002279c9ef003b141400e43f986be1c5a0c1c071132a01cc3a789be80e301c40c141038c7601645028bc511fa280401781a1177a15ac84940718a46280c4118059140a1f244d582af00e209f408191ff0f5617e43598611291627fc1a6812317c63434500407180e227fc3e089ef07f225f45f6925313de016450288fd072a0b6678d837480e326ac3e089ef07f225f402c8a05001e01c4291828f070a23f433283950d823c6c21e818f2902424c1ba84bf1cca17da0c7c8fd05b2052c0c784f30c7a29fa038c059140a01c4351897c80e3148c5018059140a09f42b980710c371a244ff461980b21a8c502461184fa0b6c1d8410385b6040a2fcc31522761f9c27b86f123fd179638582348ae71a142918a031046016450287ab19922784356803b050a25f22b5cb7b0d85148e4d585230aae26fa291c6ab140e0164502894f0f9215ac47e85228ad7016450287c91615148e07185168503206c140924b06d61d84006432f80b228143e488fd13fa3cac170400f865e003c28bc7c113dd060e3558a06801f26ac1fc800e81c73b6c14c8182801f148c28b89bf01c60cbc02c8a05059a25f42b58a03104609f41578b2b140e003c34286890f5601c44ff400f92fa09f407188230a2e26fc197828f0572016450287c911fa040c2a687ab0f52278435986f107c2003c4ff41038e36040a2b5c97d051e016450287c911fa1dc434d8701186e16d42db8ebf001e11a44ff841d198215441b386f31c0604a44f0452380b215ac5024517865e038c28b82eb051e0ae402c8a0511fa0b2c4e889ab066a0d7447389ff0a46280c4118b3c8a4718e43448e130e0230dc58387e70b6e082c199451780b2145c50240e380b228140718517859a25f2071c2b900b22814071868913fe44fc4d540e380b2281416585731e5627443f2870114061c2c38689fd00b215cc4f78a050aa6430c5008f2b065e0ae43e488fd0fd20c5428b864f07ca26ac2fd8b2b13fe281c6378e4f0dfa15f407186108a2f146c2918093166a145a2b9c7c1065d15ae16589d0865f016450282c51329098e0a2882c80db01b4194899506560cb402c8a050f9223f463486870f8227bc1f3862680db01b44ca87c11be627f2073c0e7066501b602c8a050f9218e44fe832f06621a3c47e8c690d0e01b47be82628abf01642a78a048a7b0bac26b45378e061de226bc073137d12ee43f826482370dcc340810b02350ef602c8a050c52278431e865f077a197428687c90a7615944fe87c71d2a173c6c483a1097613463808a0289771b3402c8a050ee21d1c21f9027175226fa256ce6300b228143e488fd1e620a6c5de87e90fce46843dc82891402123c50189ab05f6087c2ff8a630956197c1de85390b9e36243a390268957016450286a30d1225f42fd89fe87530e941d482a885b301645028a030fce083447e82351166087c5b786f10bfe1f2428284ab0dee195c32883a11ee204cc2a88a6314ce27fc3a2890313c21ac427c87a3102e208c50382d913a112ae32c87e6831f19640c743f980b20f5e2a08a048593016450287010a220f5c16487e487af01645028701215e26fc2a083d70a0a00dc47e897d064a087c3f38329132a016450287c91d7a281c2d086c105310f5e2db8f9f1fb109be3e48ba304dd0dfe00289bf06c6206ca4c924b0bda440c4d5437595f210f4313416982d207d209cc7450f4d006600c81390aca0c164d889ad043226d400289ab002a0dfc47481658b3e15fc22c83048273001400c89b10fe2)) (q (ReplayFast.packedGroup 6 0xadc0c0897d02aa12b20c7c01d13fa3fd44f7418393a20164502801d00ca173c4fe87c11e56308a034c01d08362654595806880cb007403289bf13fa106c4ca806906d21f0466f915913de28046318a0280d300744e88ae500cf1f04795406586e60adc02c8a05204e1d34501837319be280438d818112fa1aa4032899515b646244e8406580b22814813874d140606044be86a9003a0dcc66f8a010e3627f447e86f508d500760328067003a274416489aa80cb280c00e80591356281403389d10f9223f40c18af30a0a00dc0328a070a42199c36084fb0afa0e1c2bc87f9152227fc11c8a010b3a12ac2fd897d07ba01a2032c01d140626ac03289d1102e01fc12684ff101101a602c8a0512fa1a8c4f08183003a280c00780670a0a00dc4e88af300d201bc5038521070e063ca40418380b20f5c033406980b2019c5028541003a27441948a03001e01644d58a0500ce1f2447e8b7f0fce16dc2da870d010e087c2558fdf1182375c7b88555052a147a033c0650306281c28b89950a7a26fc0338a03102e01a2033c9ab003a274428b899500b2281403389e10d4e4efc500853d137e060c50380650f92409c1b9871b0eae27fc2028de30ce106462b18b52830726ac00e89d100b2281403389e113de17fc47e86a1001e099429081830f822654524832916fe291c501848f0bf60bec984897c830700744e88059140a003c03389e10d4214840c889bf0bfe1f2447e89ff0c723ef42018c6f1e3e060c18a87e905f603a41508299111621fc1bc8bff132a0cec4f78059140a17fc00e89d113fe23f40c183150fd214847de82fb01b21f041a5418393fe3c7c5018059140a003c03389e10d4231bc3e4863908063ef400e89d10a4206444df826513de17fc47e81d90fd21f9c2cd818305f61bc41a680d90b963354186830b05420a6412981e90082222c43f805f06f213dc0ca84a50d920fbc3d380cd064d076602c8a050d421f2431c84030a4223f4196857c832327bc29e80708307060c84c87e6830751b424982fa80cf26ac0c1806700b228144ff8a030d1e00744e880650f921c0478f8c69140e1a1c0ec89bf204e1c6c65f91a9180a1c82033c06513de003c02c8a05003a1dc40c189ff0aca107c4e885ff0f9223f43448639056a1f9c3f4870d0e16166c17d904f28da03942e58817045a281c7278351053e019c44f8883107206443e4821b0cbe0fa4001884f07810ad600e89ef13a20ca40384183803a27444d58183056a17ec1d08a47162e2652132c01d13a217fc2908264856b060c4f786b109f200744e885ff12fa01bc30c8a070a4209943a282a30de207b2151ca4700e1099602c8a0511fa280418781a1177a1b146a24183830627ba0c8c7c102aa26520c1c01d13a2280c52480718f822652037c4f9102e0642032c01d13a2173c03281830546281c15a826513fe1ac427c8059140a100403887c90a4214a44d5838713de15943998d630996003463f82b1173e042c048806f05d10e1e02c8a0511fa14141bfc54115e60dd2132c059140a173c00e89d10546281c59887c90a52099434b8299056a003c47e8fbd0cce27bc2b287c1132a055410d426580ce220c0c1800f003a274402c8a050546281c3b888fd0a42099479a857c86f31fa47de85210b7209942e542b5801e0164502801d13a20a8c50385cf0f9223f44f0854b0a523a6c15a899506520de44ff86490d2a101459887b50cde085c805872086f300744e889e1056a2654523818313560de44be85fb14650ad61518a070b9e27844d58071056a33044be837980b2281435682a3140e173c00e89d10306003c33287c90fea14a43fc8771006a39a414f829310e623346e3873d070e2ef215ac9e100b228143e4854b1d3623f44ff86490d2a101459887b50cde05ac10b82b505a225f2151c9ab0306205c2f785ed003a27443c48151049b06fc4df41cf805e1f9a0dfc02f215d060e0c18a07028a280c0388065039e27fc0ec89bf1d560164502801d13a217fc47e8a010dea06fc59f8d5109523b520ecc01d187627420e7c0711356060c50390190289060e02c8a050fe200744e88a030b9e1f246ea8be50b421fd47ce89bf140226ac392829913fe01c40328cc703d2016400e89d1140617fc47e81830bfa131c9f384950dce060434286f112fa1b2c20f82dc8307003c00e85ff11fa343c7fd8315054a0d2c3f387e9132a0364295407180e2060c1bc89aa830701c403c810d0bf901c61a685cf00b228143e481450ff2281a032c71b003a27442ff8059140a1f2447e8065140e05143aa87630ebe280c4ff8a010d1e1bd459f877925723b52032c0590306281200ec059140a01c4503801d00ca060e2e7921280e301c44ca807306fd01960328a0724c226aa034c2f713550196032806909a101960348a03003a1c6c0388995070a17fc3f28fbb0fce0cc40324069803a01645028071132a17fc47e882300d21bc43c381cf0b360764319877f0242060c68685f3140232443f3865d13fe3ef46d8910d0d6e0a442898f7083b300742e781d9140e1d540a241d9803a1c6c02c8c5b1409073e61980688307007402c8a05024217cc30d40698306166c03489e1047e01c44ca8073137e073c87b83370fca1da401741cf93de016450283951815060e0ec89ff030601a44f08823047e25f400e824d074e) (ReplayFast.packedGroup 6 0x2a2005c00700260dcc15b818918fe313c0c082eb000a003c6a181c10202409c17b871b0cf21d8400680cd00f6206c3f292430b52169c18a8f2d03ea017423d83d307aa4e4c14787c10016021465f88f480f7001c08082f700260dcc15b81811a860014007807b10590406003801306e60adc0c481811a8631fc002800f210e0514340822d00f7155c6298ce10201004e003837305620adc0b58005001e06340a18ce302f20c4c00982a502162464813807f0e3601ec0ad418d800e0914648837305620adc0b5818d199a09941688d43045a1c6c921831527723cb48d481d30db2284a122c00706e60ac415b82a30c0e091418583a3054a0ba2151c07500f21e2214acc910db2260c7be899a84e3001c5de8a1c84cb333403f837305620b44002800f04c700bc004424d84ae53043d3407b99221f24538866d00f62822009c30b00260c4a117c2f50dd108b6003880704c6203a013c007004e098c66f421985262332047c1ef06de023a108c74d09b508362ad851b0a3a025c2aa401b86d21e4a003c01b000e09c43df87bd00e6264a095c005001d01f636c845b0dad001e0038218801725dc47889d91afe3a4c19940078f7a001a004cce10fce265c19489d2800f006c422800b000e006c3c88a4913ee0834004801b025625ec52489f705760ca41c288f91b2601f440e87e704121bc4017834d00a653043b6400b803651dc4e7812b0f220e14005807c841b0dcc3ce84ce83b7342402f41c58f963c5c3b340078036339c0e289cf000e1e420e2c7bf13261f7c00541a984e227220a6c009144904d622e84590a9102ce43b8b6f03b63dbc36d40718e46471202cc235210500762fd8053081e1b9c13f803f0f4a1ac4735401786520afc3e48b7f0fce16cc2d886ff041208d41a98210801f005c4e8801d13fa046402c8a050596158400788fd00e20d4c58881cd00db0a640368cb31cfa087a038c059140a1f2400787f91522005c4e8801d13fa046402c8a050596158400788fd203a0cac1c8822f00db131426f81c480d30d443e486031ba9019635481a8801f003c4f7801d13fa005c4e88a071e562b9461b8c17034226fc50185cf0e8e01b2007c00f00e100c63fe83e8801f005c4e88a07001e0194524801d13fa005c4e8803106521f9c5bf85b10b6601a45008a030e8e14f44df806da04e26aa034c059140a1a54332801d13fa157420f801713a20afc3e488fd0b9e192474d84050f6a1ee4337829b201608342a4406580da281a018ca01002e274429e89bf051e278452386f11492280c3a3803113fe1ac42f480a100a6149c33d8377082243b46928068806300744fe801713a200c468288fd16fe16c473182591106090444f806522f2144402c8a05002e274415f81551c6e086c1de83e880cb01643448a04801f005c4e88329140e003c4ff8059140a0afc00e89fd11fa2dfc5238d05277e16c437f82591106019434b90e280cb00744fe801713a201645028b7f0b6223f46828a470dfe09644418699110e0ca4503800f13fe4efc15f853d0f9204646948839234a0d6a018c01d002e01f44e84017803a27f402c8a050f9204d44ca801713fe053403989bf016628040188a07037a0d8c4078a030e361bd47dd80630de61c0c032863b0a1100c602c801d140a1f243f8822d003a27f402c8a05026a26540598d0511fa28040188ebb046a1f24108c18f0bb60a82059c135132a398c09a899500b20074502801713fe053403989bf03b2281c05989fd04223414366838511fa096444b824d06ae12fa126c135132a016400e8a05002e27fc0a68073137e076450387c9045b36242944211802e27fc0a68135132a00742af8073137e07644fe85b10fca12246c48608816700746c48059003a28143e4855f140e14a409a89951f7627f468288fd01663a4411a85b10c1107661b18cde8167016400e8a0513fa1f2450380b30ecd063e10887f4829b005c4ff801d001e17d208dc181069a2d92034ccd5061a0c2c06681ef12ad005e09a899509ae007400b8a0713fa0224175838500d22f3c11d85f6802f005c5018819070a00744d5843f201e0bdc366811a802f007430a8017199a26aa00bc01702d60c6c4d5401780b2281434787c914ca280400b91a91356199400e871b0e4a281c1ae9027056e1cbc0c6413593560164502828f070a00741e18b2b140e36243e0832e825b1bfc31540f18dfe4e12036c00f13fd005e0368017137e04d4038401780da005c0f8916106c61d744e886e90de20a8a036c017069a00744fe8b05140d01a600e8b0513f9005e02c8a0500d227fc00b801d01e2203c3a38a030e02443403687e681e301a44ff8a0700e20164502801d13fa022447e8e631a0a15f2043ce650af9005e00b8cd526d6042c009c0f10025005e00b871b00d227fc09689bf010e280c02c8a050d1e00744fe88fd0686254c5314087803a1d1c2fa4017802e05340a182b7135501a6007801d00b228143e48a0700d20d3472c406998fe26aa007c00f1355019602c8a051402021c6a2400f803a27f403285b10b6601a44df800f04ae280c595899506e62e4c4be8059140a23f40c1ce6302aa087c7b991a080cb01a44df800f04ae30dc501400f80b2007450280650b9e27f44e88c23003a27f42d98059140a00741e189d1030626540c78511065201a44df8373001e))) (q (q (ReplayFast.packedGroup 6 0x1164cd815b13321a2493987c9133a3cdc87391a914b204bc634804508922fd40ac83c58532219a14bcfe51335075609581d5052e2674002899b02cb265c0ad88e500aa05920eac15b0f922394095898b11d6266c1e2899d0016439c4c687e50a160d0c2d385a901e2388411a842f03a90f1617c898a8687153c0ad429782b6265c1c288e502560f0c02a850b014e15fc8848cb319c233b43f48297078a120c221846116de0d0a0b2c50b02c911ee2a7829c84d31f243fc418583de0dea023c18504d10116023804488ef1ee486040958b66025210ac5d9042908be028822e80031bd400044758aea17f2239c57508ed003e2cb800e88e31644007446d8b26003a235d343001d034e069800e8193032400744678b82003a232c5c3001d11762c7800e818b031400740cb8196003a068c0d1001d116e2f5800e88b3179c007443f8b7e003a21dc5bd001d10962dd800e883711cc007440d88ca003a201c475001d0e7e236800e868b007c1a241978b460e7a022c045032d03b634f80ec80cf019c0d4440186421df218bc55b062d0fbe1648d5487bb0b246ac405d80ba0a8a1ebc6ad07b90646166819087a71a2455043d18d5a3c121e7c0430c190f260118554878300842a842c78d620b1a0ddc6b9037502ee40c80ba877b415421243a78aca126a118c2db04610e8e2b284fc83f31f3c0fc404183e201021b5c81b06d50e862a78124873724740804399907e09121cac0050ce502d605a829c87234f44151438fa87606a21c3d13104990de66b8814c86ef216c158436f8be61dd200ac01500150da62ca800e86b70b1486a40d59b16035415c913e86b316640074007800e391a0e0c00703810d5e003867e840b001c102434b800e4ec2197c0070be10c6e00383588327001c0c94313800e1cc2045c0070115072e00381ca861f001c70542f7800e3d8217ac00722550bce00393b885d3001c9e742e7800e48f2172c007249d0b7e003936e8593001c8e042bf800e477215dc007240d0ade00382e6856b001c41342b1800e261a152c007141d0a8e0038910853b001c4ed4265800e15ba126c0071439091e00382e4848b001c510422d800e209210bc007105107d600387c2836b001c416418d800e27aa0c5c00713f1056e003899e824b001c50b4117800e1b2a057c0070d9102360038a2880cf32944e14013800e283c4fc8a270cfe1e2a004c529053100163b88013002a0024033800480bb008c69188f880b301646324005800a3cac02e800713f219fc60b8a0e80bb001400787f1000e289c795805d011a282202ec007144e3cac02e4067800e1f04002800f002600540048067240e1fc43b88d2d022e04940538aad015d04960038d2d00b9045e0038d2d02b6283a057c005001e142c3f886cd0b3e16a42d38e6312021a2431c8f250482087c41b88c500f5029e2cf899680bb001c90386cd00ba240434486390a161fa457287e5065a0cac385821f157221745b788c5017a01ec2308584812b045c305407b881202bc4a94067800e282450b859f00bb1744611400980ce028422b801300f60024003806700ba014c3a38051014200541c28013000a17a404a86b11ac623fc2089403079e43b43bb86df1a4a124412681b50f8215bc16f400980260f0c3e480670e8e0174028822f00a6028400a8385000a003c04286b31dca2e1c0c59027163600242e783150fd23cac2d485a70b3e1f04285890113c6265c3868e9b1e4a1522042c1250cf5017603380a108ae1d1c3748013002a0e14002800f031a2c4c02e90ed1ac601ec0fa87c11e56029c04241f5870a00140079367158a270420d8996831b019c05080951dca2e1a0adcd850cfe2fe2083d0af19c22702033c0130de200541c28005001e00263f28067001100f60038d2c802b001c3a3801511e6276a00ac005001e041c0fa88f10b56005401e89d50c721a2420687e905220634550403d802607d40f18005001e142c002810703ea16ac01e800e802b041c0fa8013002a00142d582eb001e23c41e181e30fd23384659815a83eb041c3a3900f0216001400789af11d206f631c8ce1031b1c2c06e410780261d1c274401580261d1c083900f135a041c3a3900f002a268a0adc70b08850056002800f0a16004c3a3900f002a1d1c3e48005001e167c2c0829d158a0bcc3dd410b9032004c3a381bd0b92450417841078f92004c00289d3137216ac0838835139e10742a9851b206e147401b83df0642159a083c013000a274c2d587c1275d02be1cb873e80271d1c0098817100d004e03f80af0e8e205c3078013244226bc0028c7d021a05144af8247170e0e6c1e8882e815f001c00989b50d12004c307834d02b6500c0578005001e06342cd81070aca0d3a083c007000a003c28584f9102e18dc3168f2f020e45540a280f50cee459417386f1021642a4154418d87921fa2057c005001e02bc0bcc007226626d2057c0070a161cc48e089b511d226941e489a3134e1a241c7840502f202bc652841d0bba0e2c5e1821682f336dc4d3415b8e8e205c2f6880482a3001c2b8414389e218b43bf83928217001c8e08c95164d040600389b4814f174470b4085800a003c7958d49014e15fc572883480f7001c002800f0a1619fc6c2857e8027205c0a8400b800a003c009800b00fe1d34807807b0f82098a03dc0051e56) (ReplayFast.packedGroup 6 0x1d140f6c4f90d6207b2087d16912e21a8c1c2899d134223943e48971021e0f6c4cb85ed0f2e0d7410387e50fce33842d9831506660c3415680cb0c1a266a103c6f1005e1d1428c822f014e3024596410f92e22674472866503ea14442ff810f0fca1f9c2cd80eb0cae264433386690daa194c3318bfb07c6081c17d465381d6082c329861d1bcd19a6075865d2516082c17d4667932203ac1c288e50b4e19445ca80d7055a1cd418483328caf1ac42b29321007217cc1638cc9082f09d4006410f933a208c33281f50de200bc37b87450c9e2644328852b0a120c0420b8bdd09a2048422d846b021d19462a5850b172a035c61c823b0431193e27c86b10f45192647381008c8f0a841b08ae11de5190628286c10b2e36bc1ba44e782b645a42734637806a3b5a31ac7450a3118ae411835d047e153413e82d516ca0ef41b3811f1c21139e16082b088531cec56043ff8d121f24792804b043e22d453184e707b20ffc214461b8d1249ac73182c30f7215f41628cfe8c330cfc1c546159cc624bc2be456b8a1a012c10f88a114c60fa42b542c38d1231bc9358e630f923c9419f857d0716055416180568c1f032c306cd0d0a6d182e31c926b0af9031e411827d05aa0d9c0e3832702fa031c8ff41ab904608fc13e854d0de2343438d8327023a06aa1dac3b50561181e238840309b517a619c85e88c07208c3a286b109f2332433a813d04ea017c26781230efe12142b943b5904609f416a836706dd033e06783b48bfb0fe40068121076501f603e824c8bf31a8c4b945f58bb617c639a8c5a8bdf0b3c088943c80fb0494003864100f917b61ed898c8bd72d341ac43b782b6365c0d4436782420d9c1db45e987f20ed22f3c56508a917761778fe2885f3f8c38f834d085e2a5a2b7c55d0add0f5e4de8b7b137508de11b83d68973177c4fb80d7172a1b1c11d84b9043117268b4844d859a0dda14bcbe5089a173c14b45538382351450d42258bda051411291528a3b26a42a989ac81b7141c06d42ad8c761bec15640db8a3a036c78342ad82a6197200fc023003e008415688e48b8713246ff93068b8308d457445bfa5ee035a2dec99925ee29444c845bb806a3ad22dcc18115862e522d5c3e51205009601289bc8b4b18ec4fa459da89211b22ccc0d108b611b22cbcfa30d7916562c4815a8b2717dc5ca448f891a123c5f5459191320ac22c7c63b14b1162615e829c8b0b0a2414d45718eb215cc2b845758f5e00322b9c45b001915c63ad87590adf0034068846c8433086439e44ef814613ba144c289106d15ae0a7865e86e70dcc5cf4501880614022b4c39f001e14de29b80d1064d159e28585df20fd08ae17285df0455158e5118351138d15860078ddd08d9157e0508757010907fe003906d024901f60c585070d9a0c3c15186d900fa16940ff450187da14022aec41b08e1155e1ae810081f30c3c126818d01f2062a1cec123073a399a22fc43b099e44ec13d8711019e0ee20e4c6dd0db21cd422f41c7838e072435f803a8aab069c1544551873e1bb229ecba501a5149e19a85268a6f032c2958d6901a5096e12d86e68a57100c37345278a32014c3ac83f903aa0032291c41b07f1147e0f78a6e8a33014c02886e70836100c1cf83f9001a44943bb43618e5a0d82284c7590a11145e373840f0a270e7c02f450f8fea1fac30444e18cb6198c31f820b0781018e27080630f021cb461b85b30b62151c10387e68a07140c080450988361b9a27fc085124e133c23844fd899e13d620d845908e11116222804689e7032c007401996360062274c3f9061913961a0809089bf001c62e44db81a611b226bc80909b61d4c11244d1801a17cc73d44cf887610fc02f44c7824217ca256c1a9095701cc0ad44a980e606a224dd0570319124e411845b02420cba242c4f108b218ca241c1230c6111268b48100886f09f4760442f83a63ea21e6c4fb17c50f160d4800b02010d0e2ea82e0852f115c23841e586ba0c2c89091850762338c0f242398fee1cdc58582a08467118c3fb41d581a20c320dac7b32339069e2389299001d0596287824082b31024745412f902e1622096c02f00e2349c3ab8005025a05640978c4082b30014467812f965606d2096c757000a04ac1408145204e1f040158b290e0208ca06ac04502ca03544cb4071808a05944cb8071133a035640b8211131502ae56a802680e30d0c0ad81d5008a0354055812f00e102ae380807101560654095850b02b607544c7869b197e09bc63c8c05047204b49c984850256266c0ea898f11ca30dc61d85a9079904b6022866503aa263c472812b0fe21b343a1802d119502ae0ea8a37131d01c6095850b02b607544c7869b0ee2069c4cd90e701560b8c137807102660f140968158834f04ac285815b03aa263c34d804511ca1d5c61b8a3718761c042d385a9131a09bc11a82a102ca265c1138145204e262a097c12b02b607544c7869b04c239d43d081a7025e30dc2ac84f4825f07544c78165025618f4285815b0d36239461b87010ab2168c2d4826f18f2196c213812e82cb17fc0b2899d0256029c61b41658bfe00144cd8165025501160228005133a1c040ad81d5131e26643e488e5025630dc2d385a918d21f9c3438436825f090444f82dd07d2000c1e0404583aa263c0958045052e00bc3f2807f014d)) (q (ReplayFast.packedGroup 6 0x109405386b30bfe0e1433287c90a221f9403990071cc61f9c18981fb0cd21adc3da848b0cc6051c21b817f096a14a440689b10b9e15ba25acaf90bee12fa1e8c6f10c6a00ba123c48b07a108b61c281a300921f240fa8511048e08b40e0890d27322614506815528a2398c23d8d052902286c10f82590482220c44f8ed70532176c3fa871b0a321bc401a8cc4893f14fc662422d8f92091c1ed81a3009219940fa8511045a0d04350801f047611ee3cb8fbf12fd08ee3f387e51cc608ec35b434187861f9c3f280eb1cc61f241a086a311c225fc0188797043e228c21a86610f6a18f48324435829e19341f1c2911f4d0d061e1801f0fce1f9473187c90062377c4bf879704772c145e7823b086900c6075848b0d6e09042ec889f1d2a00c2116c3c31cc60e1433281f50a221bc4017870b0e8a14644e0937d12ea2afc65986a30459091e0d18049048e07d40d184250bfe01243e48511038224349cc898502aa07ec7318fbf1436099c37887e5068e0bea133c51900a615c2123c1f5084a144432b8b0100e60d043f28e6300e6007c41185ff04ce1f9c18a86b708fa0f8c7df939312ea1d14207805f0246032c24291d3165a091c2fe43418de200bc3a285190055099e73180730f9207ec4bc89e7137605547df874500ae146417d8c328347068c133849e86271f942cd80a70625099e0d180490682099c3e48209921a2764104834d173e26ca213c9d70d4207ea133c0731cc624bc2138a470fca23c42d382670e96035a213c02f0dee17ec47482679cc624bc33287c904ce291c23d824884cf19943e4870b04b209dc46588610bbe1fd429482670e790d06024807303460fd41a0827d22d21acc3e480d707862e543f989ad19c2167c378850e868301cc1a086a1084e271c473839a884f07d48b482010fca166c05389a6868317fc03987c903ea144400f81fb06820fd64e3838991ce26ca1a0c7c903ea08043f2859b014e1994180c3130493142c2ef80d715f214a410c42018d661bc4017874521b106d6333821e834701240fa8511034624544c4837902aa24bc7318fbf04b20904441889f036a291c31b8cc4836b262473189151f7e24bc1208155036a2774194821b16fe3f7c14d859f0cbe0a2450883d90aca27b20dac98914461bc47df8e63122a24bc12c8883043e05541c28ed7006a27b40878a111ee603720d1c04903ea068c0da81c10d462c041248201148e25da070c7c907ea118c070424999c225fa100cc730cad06d633287c90a221f942cd859f200e291c0fd817512fe25dc4c286650cae06d20bac7e50b52401c2d38e630482227c12c888310ea291c0ba41a3809207d428881a3005e1c2c10081c10d462c0432588e112ee1d1437887c901ba01cc104897f12ea0d341248cc684031c2c38686650f9201cc497801f046a087c42e820104120d4c15085e118b6099e25a80bd0a16161a100c70d0e1624bc120889f04b2220c43a817512ed068e0fa8201034508e6386892f0e1608b612c88830482227c43a817484031bc40e086a31602192c38588e1021e03744bf41a3870a1bc402486650f9207d4288801f125e1bdc386870b00e6096412088751106225c44f8175034625fc2ea8aff15b9068e4c2810f040105d60aa948104ce068c0ba80030c7e2fec1f4865e840319940dac65112f1043e41186b10cae13e472490f681ef1ac427c85e6809301244c540a7817e131c2a6406589e2048c2f4404980920604a134049814e30dc38087e701d61a6c4d088e50f9207d42888971016601244c793530a4231e42ac872b043e18743008008809307d428888e51342029c4b880b3186e1c043f380eb062a166c3b887c9070a012411683db132e17b42d8835d165a0c2c199829701a2032c07b81fd13361ca402f81b50a32335402084a10a7901260fa89710a222394059869b0e021f9c61b85ff0cd218f431f80eb2596043c0248064821f4b2c2ff8c3701d61a6c472861d1b5e0f3a059cc370e021f9c07587c9225e113c00885a700ca0ccc3b2821e80cb1a6c105825d0cc61e0403284271b49029e4d088e5133a043c4c780a70d461a844b889910bf60604889899b1c4200bc2dc80b3132e14840df81a1177a1e5c4c680eb062a087c10081d383a60dea059c5fb005e38844cd81812226263c47281f50a2217fc3f3831506564d9c0d0837b0d6e074c24086dc814f043c4c7899d134223943e48521014e06542fd899b1c4200bc0d09093177a4a2c075821f07822dbc001813302621eec0e4857b0db9029e087898f133a268433287c90c1a0f6c4cb85ed014e0c043f383150166368c307830c816725c44cd80b302961102059c5210f2e23943f285b3043e08d43e4899b272617d411c846306a602ca180c1f50de200bc02985090a6e1d14180800d26d60d0428b852b0181029e3e48997014e175466b8add16b61fa429482190712390a306c10f133a268447281f50a2217fc30687e50fce0c549b386530cd238843a28da31d56103c0ea84fd0019194e075898f0a4223942d382350ca5199e328846301ad194e3e4850b0bbe1d9c2a78af88c1b17fc4d0810f131e14844ce88e503ea1444378802f0dee1c2c3a286530a120c0430682fb0fd24ebc18a85370619183606c946d0a2e1832124c4f90d620922329c99d134219941038651132118361a8898c840f) (q (ReplayFast.packedGroup 6 0x279402b82351102507a050c23902e90206013801714e207d47c892731332020405040ab854e244c10f40a1931a26849358c6f12e22fb447280a1131e15f406c832d28da34343f4834d0b3616a429b85691e7a017a050d26b0ee225c42ff80a1131a026c5ca83850bed026e41184250b32413c05f845921420032040c2eb002e26644b88a7113422fb47de927311ca3e4401386cd0bfe07d42888081131e4ebc9b3822b06a2317c17d408192e249ac63787710bfe020471b83d5013602864c884050a96127204dc82312e223942b280390a9e13ac1fd82ab086610942e7904e810349ac6378bed0ee217fc0a58081132210142a58ca5033210aa040c82318de3ef447287c901021eec2a780490afa196419187e68103142c28684251066413c18e8b4280931ee419f829305420aac45789171065009e00b85ff03ea1444024802680c7087c09a8877022901260178c9114e21f247be88e103f6260a013c02f002e1f244d08999133625c486f91a918b60a540b7816d12461f9c54787f705de15b200fc63903a2254c05640198aca1ac427c8657021e43dc111821d0f5617cc0908080802f005c038812b0f9207d428880190d36007c5248701014e01cc7dd8011125e07ec10f802713a60eb4093809b12fd009e10f80270c0a26e404d897706e62692013c28113ad00660138019002e01c409580730092271c506859f16fe0e244ec40278032005c038812b0f9207d4013868500c6064c28580a10c0a1d5c56a8129015619ec0a28077020a10441d38473126502860d6800b1365018e0fa8017004e1a8400c800500fe00bc36987e701764d9a013c5ff00e21f242888073003e07ec0138a1b138e18143ab89d9148e1bc4029814528e5006600b801900c601240e040638032005c038812b00e6398c497801f009226144e38a0d28a23efc2cf8ce11436087c5bf86f110ba276405081d908ae173c05e8582809304ac002802f04c6338412b83ac8033005c00c81c116020a0403740198bfe005c03887c903ea1444039801f03f600645238027143618144ec4027800a01fc4e240198de200bc00286050eae26144e389d90a3e1ba40aa822f0436009c1818018802f012400b806314921a6c38089dd00e61f9c4e5833101963efc09e40cb80e6272c7dd891514922774380821f019604f627689888197245404d406383ea012400b80cb00c61a6c3808c37200e1c043f383311f761a6c52481950f92144409e879704b208d4441804706c21dea09ec7010c3a3bcc3c0872d0e561112031c13d0092005c0e58fbb019607d42888a490e0230dc23d90070fce1adc1988241113e060424f818300c506060fa86650a22107c1a0413d83ea032c00b80490a2217fc212813d0bfe072c7dd87711df61c0461b900709b61f9c35b847d090e3efc3bc89750e36099c499871908360fe4a0a413d83963eec3b881f50a22350c92181a1200e1adc2459392824f239c4d640cb802e0124014ca490051029e383809f8b4e1f92014c073225e00a2028d007013500a63e485df00522e5200bc049002e288c0288a11013e27b468281271cc61a8448a898902aa3efc314825904820a24441829b065218da04fc0171446107c093801700a2284448a8a23034601243e481f50a2226241bc922702aa398c6828fbf0482227c66283d10841014600b89151446068c02487c903ea14442ff842500a227b4350807303f6398c4e58a1f06260e5437889890fce12d43f2405183ea068c2128017144601441ca80a7039e00bc464405183ea068c21280171446012432b89dd07ea291a00bc23d045a01243e48017041100c628485c4802f08f411681a3009207d428886b30302085c00b80310bf61d1402886f111d212fc4d640518f4639ac373403183ea1444017813c802f144420f8073002e00c402886f11a1a1f9c23284f301960c54a0b40518a021d1428b822f00a2027a018c3c31cc61f2401781a10fce291c19888f113a6275c01887970c7635143308435043d005e4e08abf13724df400b83dd0bf64ba20c0c6b303ea012421281810b3217cc0e7850f04e60c4c686808509e509ce2ff81f50a2200bc3e487e711d20ca421389a6839f07d421285990be61acc2b284f906de1164006817f04e61e9c287831b16ce52f20c0c6b303ea1f249b38181039e17ec3a29395168613fa0c0c56509f206049ca8b4306df10942ce862e8303159427c842503020dbc22d87270c5d143e212859906dd108610b803e847b08b40d180490f9207d4288823d038224344c289d902aa0ca452387e90e1a1c2c1a3821b1e620a6ca4082fb048214ec32f8289098a3a5211ec22d03ea068c02485110842085c01f813d948e1f9447889d30b6208ea01fc6f1005e1d1437486e7027a1ac47359173007d04f6374813d0f4a08f413f44218bfe01240fa851107ea136c3518b01084225ca26dc7e5200e291c73187e712ee12d67df86b68843109435884f90aca1ccc07b84210e8a3c5486882070a5e061c4b780c11a191086464856101a2034c2f9842087eb07d421286f1005e0c4c039802a86271d14284852b00a601442b984da81ef00e407b422d845a068c02483f522d207d428888e900e612d418984bf8f2e08ea189c31322d226b225ad16907a2268a189c31307eb01cc1fa443788061bba189c1f522d2080421280a71f9e) (ReplayFast.packedGroup 6 0x1fe408d8100801300540a682a503ea002412282e7095a015c5e8824c80af0a9412287010fce1f9467083150b3604041ae8b2d19aa0c2c068804101a607bc3948471001a34c46b04009802a0b941ab814d054a07d4004808f0352056c0fa80ad00ae0934151818e815b1bc418783d10e8a167c28586e708ae15fa047c44907b500260ad8125095a002402b8071a792093202bc7e519c2166c00f400985463414385870d043e022400440518e1a1792013c23f0b8e009a014c823021d007e307801f0a46003a00fc08f0c1e078200bc08f0c1e507200ac017002a007c09580291412167c61b8a15000a00bc1d740298d12005c00a802911b2007c03881f50a22014402b8a0c80a306f4095404781ba3382014c1f50a221f2400a801f025601c43448005002e23640178ce103f6282a00fc015002e07d4288801f040a02341018f9111b200a450a87970e02004411d4029802a005c00f8f91040a023446c82031cc602b200fc015002e07d4288801f0052005400b868911b2011c4d08a1113ba01cc5bf84511396166c2cf860f001e11b4201841b00a20034086936b09c9014603989cb0f5e26da023c6890c72011c4cb898f11f6518c30540478d1218e43b888fb0c16341419889d30fd202040aa83468053005400b87c903ea00a4344863911b223ec0288073008e28444e58d050f2e087c15f80ff1aae19743f3814f07c503fe12c88cb04821a2431c87710f921b3407f850b0c1e023c26940ff8f762ae403d8288808f1a2400b8046815b3414305408f88ce1c3c2b440558b9e0d62028c015134200a4344801711b200b2019c41b06b100b64cb86890c7223ec02a8da91966182a014c015002e07d4288801f933228644828a090f9247ac1e18cb30f2e398c2948241043e227c30987b50f7214345e0814f0536007c350931d07d238143f18660803f1ee46598e630f2e087c5e0814f0536142c3da87c90a5215ac11d87e309a9005600b81f50a2217fc00f812b00e2005434480290066236449780571cc627640168a4710ea1c2c12080ad06521a240aa8e3704360a6c2b2828907b227a2019c01f103600a40fa801700e20054095850b006624ac34486391a86197403887c90f760a4492140338f9226cc3808a2e805307d400b801f00e20054002802f00e204ac31c86890f922a845168e8c802b17fc3e48511120a00540468a15149227540fd881b142624ac4d74015800a00bc00a8a4713a900561c28073138600544d7401f8bfe005c0fa8511003e00cc0468f9111b200a402b80511445015e31c8e630f921c0461b8a2f160e1f9c945814f01d6059435b405180520234023c8d90c72011c67f87b90585011e731860a805314442ff808d0f9223647318195142a28645248701186e1f9c07580290cd218743c080471ee621fa014ca1500522862019c01f002e07d401980510d12236402b89a113ba01cc2288b7f1396166c07f860f0b3211b41938459136e023c00640ff8d12291c385863911f60654497802d048221d4056c6890c721f242858f250f760a242048ca5072e05ca02bc6890ee206542ff87c90a22015c2128081131e01cc0fd89b913ae1664307846d0b9e11643fc80ff00190206344863911f61a2431c926b0f9210a4089860a80af1a2431c926b0f9210a47de88fb015618544c74051802e00cc50c80171332275419489050bfe07d42888073177a398c5238b7f1386284c378870b0b36014417d859901b20c9c28b4051802e26644ea877106522ef43e4854f049100ce00f81f5104609f40288057006626840568425004e27b403989cb20da1664307871b010102b601989a100ae014400f86390d1209f441181950f92142c2a78f25157226dc1c582d5080a0d9c4f683270a9900ce02b868900a2007c00b88d9015a1a2431c88fb24d61f2421481ab04fa208c3b885ff132210142a5906d194a1c6c0b5860b085603640198d0d23fe13dc278805f13160b543d98c010761043e8ff81a509ee07bc70a40bd8136028619188e281373994344860a80af014400f827d1046005c0fa899900e6015c4e184250b32183c193808188da003c3108459073e174a02bc0171432014400f86cd0ee206ac32889e480a300bc00b8c910bfe1f240fa851100a21a243f288d915424a2c3f3820b0d6e015c4d081fb143d015e344926b0c2a16fa028c01f04fa005c3e481f50a2224144cc8a191426015c2ef852900a1015e01785ff0f9207ec73181a10fce1a1409f86b7199212047a7405199221f24285802f00e63c9473181a1125e169c03140278aca15349908326803f0204013801714e217fc0fa851111b2398c0288a19131205547df8b07003e27741948b7f04360a6c1a3853b0aca1ee417d89ed155a0ffa00fca19131205545838a2318421bc45388073139623643668511003e109404d8599015e032a00fc155160e1f2431c89071f7e398c285892f0f76087c00f88c50e7e153c5564051802e29c4013808111b2015c05e8e63142a26043808c3702aa3efc1a38051043d015e00b8a7111b207d4050810f0c7249ac3e484290ee2398c08a815500ae182a08ace6312ee2dfc2be82990976172a087c9d5130209545bf40cb90460c9c3d187a509e2105a050ca7111b2028453880bd91b202b631c861a81430e143b88e6300e614444c089c302aa3efca4080a10136))))) (q (q (q (ReplayFast.packedGroup 6 0xc8c43c805f0fd20e7c06f84a50dce0f5438d8b2318b63ac4299804903b904d66cd89f107e60b62094c34d0f661fe42e7855c824f0024411802f05b609f4142845f11a602c2073c0152002039c7ff411b86321f24572946d0b6a39946ea8c5d0e3a0e3208ac7c90a0e168c20e820c81bb00241578823059e0d9c058c6f1005e0c9c3d4408f8d1218e447d87c90fca1f9c88683230d6e0f7c10f84691f9101ce3448a1880af167c1a140458f82002200bd21d138623b44e587710101005614780098012005414e8017011d00a6579801b8b420dd200cc5a100890056004835b0029002601480190012139c28140198012140c014801705ce056c00c80b10951006601482a5002e091400c80110255006601480090036053417283570032015c158401b80520a9400d812b002e037200dc029024a0a9400b82450036053200ec3371a150026014801d02b6002403981a90162040200ec2e50052005c122801d03961124014801705cd03562d3854880530054281844d22d200a201ac54f022a00d406a83070fd20394074819081ab4b2c06a82350f920d841508a911db208da08ac70904ba1f9c1058bfa81ab1c1c26e82470fc9032e2188196818f33843f285a313e1030e10a89a8808b44bc0538626805300a402280171f2102c6475800a815b3aac663802d00e307a4267402d8b3213d40064029858a005200dc725179d00661668028802f006400b835b0b29005e00c8503002e45a41bb801b00530b040ad401b8032005c2e48502802f006400b80d50052006c00b801905f2140a00dc019002e035401480170032140c15c8819003500a61ad8588802f005c038815b00320af414e82c105620534056818d03fe006415c88230a0609f41b3815b064e01cc0d4835d005a1c3c01440ad83ea056c00c82bd053a208c16082b104fa0a8c28182b9004e153411f85650d7e02b41268935050e0c7c058811f0b3610941de850b0bbe0d3416b40b180320ae4411850304fa0d9c061407180320ae400b835b1046140c226827d06ce04544d0899911ca07d493990e111f631bc93580710b9e177c212857d209e03642de8d0d09ea032c06381b10b5d01c62a785ff00321dc466d899b004e264420280b0805b0d740ab4017a3b200b40a682a502b60064092850303ea0af414e8073035201c41c28543002d00b608a8999134223940164115858a0062089cec50c15043e2cf89f0821b17cc8a741039386159c4dd40ff82fe517a07bc97b020627d204fc699013e087a067c59f0baa1fd42948e05008608640c782e0819b173c060c60f06b2106c27440b9842a26f200cc009003202e415d881704220b2205cc2e50033005400c8005078a00542554019817200743428015029a00240ad81f500320a7408080cd05621a940c680ff09f2159439987451e2a4344103818712de343407b852f0181033600a815b00e606a400480cf0bbe28d43fc4019801200540fa844910460ac400c86a50319030e70885ae81730054080800903ea005400e81250d16063434682b10d0a056c03981a9015a0bcc13882f3053a056c0a682b10aca01cc0d481250546030c2ef8fc7019a291a056c5650c55007600e80b9002a02b205cc015020202e4332801502b6053400e829d05e61dc403981a9001207d408682b1148e1bc418786f70e8a030c373840f040e3abc87b810f0a6214ec124410f81262ffa086c015003a056c14e80b90bf603fe1878a46819f143c0fa40b9802a040400a814d003a0a8c0ad829d05e601cc05c8125035200240fa80c30bbe291c3f485a901fd033606186f1019e01dc1b882d30a620fb41f8847320d2033404840cf8d7e13e43789147064e003406780d901ff01440e240cf881e076a061c42500c902e600a82f304e101962cc860f09ea15d2020c0790e92069200fc45b09a1007600a80090bfe056c15181f50a2200740fd824c803b00540a6815b003a0b9c00f8101048a1c0432482b102aa1f9c18a82a306ba2cb418581e90082019423e893300be030c39440658e021f9c19882ed043e3dcc32e401f802a056c0a6801d048a3be40d4401d8d9a005400481f51046007400f80b90352019400c86650ee20c02032c745104609f4359861f0f56019468640b982b6040472583b4803f002400a815b03ea007c0d4831f0fce080449882b0803b00540ad8125003a02e461082b0817f2e5471784290bed02e600a81f50012056c411812500e606a400f85df04fa0434686812306720ee416a8100803f109400f401d802a0494004815b03ea1bc4386870b003a177c28580ff021e04341588155017e0a6c08083150172160205fc2b102aa0a8c080835d019e02fc144892f0481033e41190f704f60cdc067410d802a142c0868008821f1c2c38686f1024a0a8c2cd87e30b52090408782b102aa161405fc3bb017e18a40c640bf9046159482784f9017e4c846af8123064e00e41d18936821f142c2ef810d847e126a07fc50b0c720eda00ec0150012056c0fa8425003e12a2004c00902560054152801d01bb0044122401d802a0a94004812b0b3e001418787e480130054004801d015b0a74047c15b1492091200ec009002a0a740a682a502b60a8c1ab808f024a0b941ab8217053a05341528bcf1baa1c6c08081a9148e1bc400e830e811f02243fd82a11cc61e5c682823480af) (ReplayFast.packedGroup 6 0x2d43f287e701d606cc2ff841f003642bc19089770c82273a00dc0610f9226e44de9209146e006a034c02500d2271a05ac0b5215e05ca0c8c025008a3e5c1c8870100d300940308a2313b2158c034406f8e024f32030c017004a018406f8045025601bc302818f869e0682037d1f9018d018603780610de2009402287e50307010c2d1807880df01840128713008a0094076800900c2005c37882cf22d21f942cd87e7062a106411082a9034e106ca214061804a0184022804300de01e40bbc5a3034101e64fd8079137901be022806f004a03b6021813480df005c0128061008a0b7c021841f005e068492180eb02ae0704015832100de17fc0bb81831312287c07689fa83070c8407587c903061c7c5f28fe305de12ca0c1c9f50c82260a0bbc7c913ee483c2a98153883a0f220a2c1a12486469c9e68fb70bba3f4209cc943137904de3e48205009227042278a0c80af015c4d14061808a00940218061026b268c4db812f8f9226cc96580e31351018600b80450086041401286cd002e199403081078972288a082c0090a12510a03cc44f13ed01be3e48205279a3edc76d8bd10269018638087e50b4627ec22789bc804b002400b86b1020e13e40a98025000a1d3440b806f00c2193c3d581bb028a04bc10e83c706fa04145b0832e804b054c03c86f1004901e600b8139008a054c083820700f200bc01581371a4101e60a98017008a0b7c09c8107040e00bc0bb407580f201d423a41778fce328c3f28183080d05ce2a089bc827304e43788153004b00940e14139808a054c09c802f0fce328c69081730692168c0bb417382a6011416f8025030626da09cc10709f2005c358813904f21d143748b131e2900960a98017020e011416f8173005e34843f380251946060c0c3d0051395060e3f380eb07221f240c190af0642273c28283750a521cdc0eb84b2830726e44de852103031b042bc4173808a055c3a2816b004a1f9437881ec804b0d242d1802513f505ae3588f15030e04346ed841102ae116c235820708da024407e8d0c82a7041c00b8281002e041c0b5804502e6010c1c2802f03421f9c2cd80eb062a05d401c8153064205fc24985a30b4e27d410f89fb08c612c20bfc6b10be6236c6648f4d04ea09ec02f800d0942092a0a9c015137a27144ba843d0882054c199417580121534263948a82e7208c02287450c06193c378816f869e1f920b5c14f002d041e0b58005060a005400b816b025604b406f810719c2274a0b6c1b30de205bc9ca8217002e3e043a281730f4a0e5412983dd1b02078a0b5c16b02da4e543e4816f02ea00bc85789dd03c61fe20bac16b02da005c9ca8173072a2c144d6417382de085c00b817502e627720bac01707ba078c0b9c03f215d05be4e5937d07b905b60b58217002e01140d986f11f021ac43a285fb21a21e9469a827e82d7005c022815b02cb26dc06189ac82b70024132815700720b1ca214157962e00220a7c5ef001103c64e389d921a627da00bc04501e2005c095814f211e168c1a489bd187627da0aac59b0341053e00b80df135e005c07880df136602341c281551d7e04ac05388d90f921c0461b868718d2053a0aac0f1011a005c09580a711b2270c7cb8639186e1f9c2d480e4802327a400889e2829f16a431340f1802e0014078802f008a005c09ec12b027704ec84889bc82771f9409bd0af0691044e112881709ad03c60898a71002e04fc05d804501e1044e00480170a2a002400b8005005e01140898137165604ac46c89a3135225cc5f68114826f005c3e4800904fa0b6c0028c911542051c0e3816b0cda1c6c1b54113808a005c078c005005e03a6063812a81cb005447d833281bf2cac00440b784de165a03bc07708b230bc1b4408f814a11b203dca91061203c44d8405b8012208c167805b024610fc31184850f65019e20084631521015e474844f1365012600a8056802f01243e48017143224544e589dd0c721a2418c8ae5251630ec8578bbd11f601141f589fb083a15042db8ab900a2087c463807b14c5005e02487c9002e24144e189d5271a0c643f3806700a208a41c6406986322b9408d806700d239948578b950e160bea00bc0490c721a2446c88fb18de005c047860b256e019c4e7408f937248241bf89bc802f1a2431c926b18de23ec46c8fbd0f92005c05e8113011e1bdc150860b10f20c8c3f480df0a9e02dc3dc853503ba0bfc09b8b20816f18e43dd841d02760cfc17e866b0fe614e2033c35128d9005e28880490d1218e49358c6f11f623647de89b9002e0a7c305889f065a1fa407485cb01ca153c05b8191033e066c32f93b700cd012602489b7009226bc02280490c721a2446c88fb24d6268c2be92b71351012600482cf0f9200ac0248905143201144f9843d042a15042828a0915f2399495b830906ea038c5ca87f91522089c39b8a150b9e284c41182af08be18b431982e90efe04841c9800c809300ac3e486390d12236447d8049008a0fac4fd841d1c264adc2a0821f07922ae45b78fc91a96045448f40498d1218e447d88d900563c7c6378045009201ac41f920f256e0dd2024c0090d1218e447d8c6f022604d47de80bd011e00bc16780dd10460abc13e827b08be012495b860a809302f43448fbd0f9218e447d8113011e1bdc378926b18de25ec2be82a101b2)) (q (ReplayFast.packedGroup 6 0xae4023827d008a016c41186bf047e017421d9055077a08c4a4587b3014a185c2f5405d808e026c13e80110572208c1b3854d064e287c11f80dd008a017424b80091432004415c83d3177a051c18a85548137002400882b904fa037415788230f92011405087e50fce166c18a82e901361842050c8230a9a08fc38d80a119b20ef2050c0091046333c30887b308b2021a047c7e7062a023a02ec00900b63f0c02e809b88b21eca047c7ab17e60ec2043c05b00ba1034238405d8012023c118405591b21f9484885a9137a026c4f94047808e021c4d14047870a015402e804681271f2402482cd11c1011e1e187c914e2236404985d10b3e338402486091432122431c804681272704050809280bb015402e8a19122a06f4508405d802a01540ca83c3070a1f2406485d10b3e011402e82e081931f2450489c112021a2428585df04d238bc20e83550c31019e732860a80ab01545048a11138224043448e650c164adc02289f080ab1f2402a8a19139618e43448ec511f601141f589fb02a6478a02ac3c30f92011405c806700aa1c3c1cf90450111015602a841b0113510c0044067805e01845c4808913e501561c8838500ce00542cd85cd01e60154170406780ce0022043c9b7135a3b144d788e90112021a054c35908e203cc6b340a3859a25fa049ca0901362842030c02f1d8a06843f384990b5a3edc2d8832111f20182033c12915b5018610f8309046500a62828374803701e45548136802f0d348f94011808a005c008801b00c1005e00b801100520114095828100af00bc0634029802200bc00d87c900ae064c92187e501d6401c01492631946018485e88510e3e2f942888fab218e2ec43bc85770c3900a6008802f00ae1f94022818300ae0044022801b032613bc9218385005200bc80387e50b3603ac00b928500ce045c09780930f66090c0b0847081272b6c0044067801206540338a9103d60d346604067802a064c01784cd0b1a0f8404940578022006c02b804500c300bc3f38ca300c20c644e687d5139d018631d83d680af01141c28771002200bc00d80170cca028c58080a9200e00a43f3832306424e7402b85a30b4e06d44ef4057808a006c00880a316024e741c28029005e1f9c1908323200e005c054859b00ce02d44d8806101f61b0402b40b580120b3c15782e908b611642a24067805e1f9c1908323200e1daca038fb70c762dec334928b0bea019c10f40a3802e055c00480170d660b6c0228011005e006c3f3831500f6208ca4586110076048493e825080f700bc8624061802200bc3f289b1064203ac31d8669251617d402bc21f08c601ea014c02f200e06843f380eb138a18ec94580e48023006c00b80290022028c847805700c201140428c3b0691018600a90bd025a47e202bc0a30022015c06489ca80af006c00880a30052005c0c9908f0b461b3433280b50122113c02b806112e9015e0048017014600a458b8056816b19444f4407991f201e2051c011000a00a400d87c9014624544e589dd13da2b94857850b0a961c3420e80b50c7a0f641fe8e9b0aee0f2a05ac5a901a9028e00d80290ee21b3400b86650f920c02042c38f137605244de40118052005c00d80a30022045c02280850c0a157c37880c6810b006c02280a3002e00a43668665010a04e2048c701200d018600a88ed0165004600d80a3002e00a43668665032a01142858091010a1814008806120de05c2042c391250a041c22780848147005c085877100521b3400d86650f9201149428249010b27ec05186d080c3168c087402980c204ac00d80850f9201149428391016a272c4dc89c7137a48242908028816b02d4064c9dd1876288a05ac01b03260e44942908f0f9202d485e87e7215e3afc76d80eb139e11a41ba40b58e0227dc4ec8563023502467cb80b4810b04ac030801b0326005c04886f1200e1f9c3f283150b36032408b8045026a0024167841904420aa40d386e10109032600480150256018400d819301221bc43f287e701d6401c00b81950f8245a405a812f144627ec051814109c102d600a87e50fce03ac0c989c7137626f40a0809387ca1382048c12b00c2005c082804501d901a6052823080c3018400d806901221bc43f38771008a005c09d85ff250a0e4468680d91602024c4dd89bd07ae25d41f08e030c7a10b2049cb0106320c844e689cf12ee0f941f085c08123005c034801b0e8a1b9c3748ee5016a005c3a2852b00361b9c772839f0dd214240308069008a04ec5ee84d10056031422d846d0122166c0498ae5139a37f44e740c58a56031402f934503ce11ac00640c58a56031498880c8827704ac10b803f036501a603080170e8a04ac00d85fb0d660e54022816d07ba173c27f406182561b3400d80170f920114030813b0de2343407a87e50b3626dc00d81510ee201a42e781651046120a07ac0090e1e44ec3888d0d0de204ac167805b0dd61f942cd841902c604a407a826c8277006c00b80610e8a1b9c37481051dca02d60db868280d3006c00b86650f92316c29489a712e639a410c40618012006c00b874505b61acc01287110076467c5898085152500963a2825a8037006c0958061004a01a4022834f211d01a600a801700c2006c095812d008a04ea00dc19100c2070c022802500c2005c0ab81c10322401c034818700c2) (ReplayFast.packedGroup 6 0x173c00b4041820e09f42fe81231a1a01020a8c35f03de049a073c5070b46004417587e90a36083c011848d01cd05262d485a70cba23ec08e81331d190516165808082871f241d08249143102fe00882eb0f92277405f89d4828310a42c94015802a25ea000c9f313f600044fa413d8266047209dca150e1a15f2059c6f10062350a00ac0150165002621780088273149c004413788be002209ac3a9001104be3088008825b00541704129855e0022093cfa90011020e00a80828243058c004411f8462002208ec0150781046e00a8332822b522c0044113a1fa0022087c0150885042e00a8858820f22fc0044103859e002207fca4b001103d6154800881e70cec00440f1866a0022076c15d001103a616d800881bb0b4400440d993e6284c2828af90af21bfc19240d5899e003a055c5a30692169c47c897b13e62fb492980aa819b06044d84065802201943f481a1062a01c63078071001d019600a8a7111b20044175859b001e00bc64889a925161f9c47d85b7066626bc06489b0801f003c0044033802201943f481a1062a183c3d7803280cb29c42ff80110b36019401787e7016a0054538802f1922236400882eb0f921974234865b202e0f7c099828c819349ac1e640c38de2081c01740bd8d4625ea007c60f001d01c60388310817329c428e80950146097a04ac8d9139e25ec4f889f324a62fb43cb80950c15027e070809e816b401c2d286688163002444e860f099e003e007802d073e1b3a051c01100f20276004860f013901e6008860f00f20c4487a830d069a2c3454883590e36028a057c0110c1e1ebc03c8032812b131404a40a388061b8c0498516813b07c43c290670e1e1542048c689075500ce008860f061a0d341b88269001a173c01940798012004418a90670fd24af4387859b0ad101a6048890c8057005401781a1257a401ca0380eb1f6e18ec47d8bc506650096004827d066a2b7c1b1881925c1006e0048011066a183c52586eb069a03341344011804a006c0958011008a03c438080688023002400d8025008a0014017801102f20264089802a80d3009409e801a805703a400d40278d1227ca012c025003604ac02289a90b4630dc4d98005034100960048b2b0037004400d80990012004400d8179004a2c5c3c182cb264d006e0048045004e0094008801b09b235e416f8079005611bca2183910f92129c071806880f3009409c80791cca2aa408a407b80be13f2034c9f702e201a42cd84f480d307044bd870113ea133438a819d0b1d017e3ac841b124d006e0128027008a0e1400887c9040a35e40518d9b00be006c0a281050de22e24033c2cd12f501861028203042a01aa02fc2cd03e5009e1c280250f92065401385ff00be01144db89a9134626cc0308701186e1a6c20f87e70b6e16d419090071db6151c11a877b0f0222cc39584e280c300544d989a903261c0461b87e70b6e16d419e84e080bf45a40ca8025243a0114035855b002a141404687c91e36017c50c8a23160e18e401b88fb083a0f0202fc08d11b21f2436080e300ce285201dc00909ea106c21f843b00d20d62013c027004a08144d680450185009e8b48009004a081410182150f8201aa012c01100c205e403080111af2002403080270d6609f4012882300be00ec14287ab0f5a17cc06487c1094604840a88f0a80bf08046678174804b009c030805f135a01144d485ad03421f94378802480bf009c00882b9008a099403d874500bd01ee030807a80bf1acc02f809d0822376a04ec00904fa1acc36f913b010a358c78a8439035e1e9c154809d1a19017e004827d0d661b7c89d919f01fe057c1638b13001a017c08e88bf015e104437483f70f321152057c4530f321492049c4c300110216004817b11790186013801100c2055c04c4061808a009c008806122d21f240a78391012602141668e65022a25ea049d169016a02c40aa4061804e00448b484d9008a009c8b483c3070a00443e480a302b602e404980af16160184058c0f5020902be4a78008813701244f84027804e004402286b50f061a241c882df00220b2c4dc89cf1cca3c6c305408f92ee25fc612897a80ef0c9c68687a880bb18e4023c05d0bc629fc023405d8c7232242058409008f1eec32d86d7051607da013c011004e13640238a7111b20b344c080bd12e9011e01380111af2009c02380110572136402e804500ea00241578823015e0374047405d8022009c15c804709b2011402e80758012016c411827504f60154267805f065e124c1d2800d081a0da403b80a502c501764118011057203741b387e50fce166c18a83b1069a0d943d98a9100aa050c16691bc80ab11642b94027808e017404d89b7135e1a2403a823f004e1bc402a40758d12040c46c80bc804f09f441184f90a9a1afc2b280270192506408f862d00ea1dba04dc05d04fa011c4118011057226dc04d80b109f21afc04740c9801244ec7e1948b24fa093c1b640b18012011c04d801100ba09f441182b9027e00ec14287e7062a522c308812124fa0e0c4af824f038e0e740a38c910cb9026e004827d10461bc411f803b050a049c22d80b080bb09f402380dd00ba026c022909113f5028614583ce8137002413e80dd055e208c00882b9008a0154342808e80bb011c13e80dd0136286431c8689008a27ec5bb80090022))) (q (q (ReplayFast.packedGroup 6 0x475a00dc0110033040c58f40178f920062007c017003600bc02287e7200e0684075800f0b4e0d242d1832b13f627d4070821e801f006c017804505be1f9c0d080eb200e005c3b8801105d600dc01f85ff016a16d4007832b046a087c459887716de00a49ce804b00a235147b7847f0be100a600d802f008a0b7c80381a10fce00fc2ff80b50b6a03ac00882eb002e00dc007832b043e02640148a1f07d60b8c8498133021500a601787e7034216d4075900700021f9c195821f16de00e40088315005218ec6a283d507be033448781c90826074a014c9831d6e00a2028c01105d61f64025863b0dba2a3c0988b808097260c2d589e6807f006c017804505be1f9c0d080eb200e3edc3b58003212618ec6a282ad02964a2c10f8b6f1782118c57c8f6f0dad00de00d8001008a068401787e7032a000c2ff80b50b6a03ac0ab8037065600ec50f863b00b100ee01787e7200e0cac066400381d600bc8038fb70ed6424c31d820b2516087c08e8b6f000604c40e4400f92ee003c4eb4037802e269200dc771000219943e486cd008a0b7c00d8037000201140088745081e005c04e80d5042e00fc3f2876b015e01e201bc001008a0b7c36680170bf600dc01189a8806f0004015c3950bf6004405880a2802f00441758385008a0b7c00b802f03421f9c80380eb006e00ac06085a713ea003c4bd402b808a005c01b8039000200bc3f381a101d6166c803838500220bac01585ff092602d42da811b041605fc3ec402b808a005c00081a1070a0044175802b02b6475a01bc00105be00bc3f381a101d6401c00880f1070a0bac35980e919ce021406085b5023607f451c80d101a617cc33d81690cfa10544af8126802f000402282df0ee2199400887c90d9a1d14207801701aa006e011824913f5005e00b80390d9a00040228385002200dc132860f003603fc16383f8802f1b3402282df0022339c011801680670344358911301de4f8c20880d2801f0ab408d4001800204ac008800f0066000409587c90d9a011400e88d9006a1f943f385a70b52168c1a489f713e60cac3438c690c4d00d62c580230e020e6200ec12b003a175c2c580c680670004095801100430014007c00b008a063a000c00100220bac3e4800f005e324401092430fca03ac46c88fb0cb64a2c11a811b043e2dbc019852d2146533c01d847f06a62a3c3238a1a8067262450c8a230d26287a010c033001e3244017800100220bac3e480350fca1f9c32e85a70b520cac010821f0076262450c8a1f02964694031403b8c1603845094033801e324401780010f92011416f80350fca1f9c19580eb11b200cc4fd89891432287c1f585b5234a2ae431340338076000402282df009600cc032404b801e00bc3f28fb700961be4a32404b8002236401787e7006a0cac3f28c911f6e025406483aa807700040078045070a00ec00882eb13f603dc4f9403591b23244017801105d61f943f388fb251603ac08d400f8d9a003c01a8045009601aa01ac00f0002153c46c804500d6141478d80610132039402885ff006a262450c949114462fb464780b718f100d62a780011e3623640368a15130228dc01a864080db153c78d90b70a4200a2030c00f008a153c030801102a202fc2cd802c80a303943e48203099204640e68b1100da42dc2d08a14801f1b34000804505be003c28580510046026c47c89f312f60e147de80ab03bd014616f80010f9227ec4c48915143213642d18d23176a18e41f383df012e10b432e8907155a0144150409b85be004417587c9004627ec32189f324d60502007c0110c1e026c00780b9099d026e00b80010132236402287c9013627ec4c48a19142227743b591e315e607e490083df084502ae0558690817303cca0d409b808a000405780b8806f1f246cd802311f2026c4fd4001800200dc0958c91032a1f24040c02f0292068201bc045000204ac366803700970b7c011c5070b46004417580c10fd2146c196832b00461f94246804b04ee22bc43090c1077e032a01bc0450002001409587c911f227dc2c5864313e6029c61b85a918d223ec3438626803b0e1409585d71b360302000c045032a1f2400e8037005e324404087710002039492187e514b20cb419585b5023a04cc23487ba810300dc648802f003a01140ca87e711b2068407380eb0076168c2da832b009622bc02c80810cb60f7c32e8387039204c408e405987d60162040c01d006e011416f819511b2039c01d808101b1016632e813d1ee100de02282df006e01ac05f85a300b24ca2072d32713b902fe0358f1b0a0a236400882eb0fca1fa4a48848f021e083c57c84fb005204ec3968a9080b3004406e859b0b5a080c764802c806f007402288d90d9a0654008877101ce0164058809d006e01e44db405985be236400882eb0f9202fc28585a31ffe40040a18af30656146c3f2848d068a012c13b80030c8a3e0c4578861032e12dc0724037832a011400e82df11b21dc40738011016202bc1f58a1913ba1dac50891e3062e3d4401b906f079218fc55c805881cf273c4fd814513e503962308476803b0114008838519ce007401dcc91005e004417587e711b206842db85b501c900760088151008a0b7c67383850182005c030802d00aa133c01d83f9003903062d180e70fc9005e00880f10f92183c0608b2d01fe) (ReplayFast.packedGroup 6 0xc3c1e285a306321fb2003c0010006037c08040038002053400180d70002053400185df008a062c2d1800705d6049439c873b05be0a0c43080da80070004092814d0006011414e8007002209347178017002a0a8200bc0010316005c0d080430b6a16dc11a40178002148414e401586a62f8a008c0010016004a003c001000e0ac40018011008a062a008c001053a06a41a58001008604943468639029a384c9298bed0b6e08d400b85e30541001e00081010002000c0228015000e0a740d48011002e173c000801b0b360d2a00dc0dd09ea11c42368403003600340be82b280370374084804f08d5005e0008e2d02990056000818b053a434c0d440078006001a008c001029a476426f4007800206a414e814d1b560a92001c001000e208c0018011008a0404078810306ba514c59683b10766084c05281348023000407888230aae04ba001c001000606a40228011056200040a685df024a1a340c5850723b20b7c0ac80151912102c9298eb1079d00560008125029a177c8ec81590a0e18e439c873b01421eea008c001000601140c581a9000e208c092814d01d209f42ef8921002206341b3854d064e01f2008c0010201001e00191d9070a0004021814d054a00f402440038002000c0038101001f002c078882302060792003c0010202010c00081a9008a062c00181250c7205348ec800f049a0c3c003801105621a3416f8505008d004602180010352062c16f850520da01740c6868500222df4411810304fa0d9c02a80870019004611f854d1046040c13e83670252016c21d83bd20aa047c545811520d64b44312844a801f040c094805b104604dc249807704fa01d2001c0450002010c152818b0b5a0e140a691d91b360d5c0964001802a000400881c1000604ac03f80050035000e00a800116020704007802f008a02f45c481a1002e166c2d185f90006000434280110b32043200bc0170001006e00081a10b3e005e351897e801f005400083790382011416f80bd001e0074351808e801f00540008045017a0b7c0e0837903960e1400d801d002e003a00ac0150002000c0ab839a802b004400a80210255005602280150046009401781a10fce168c1a485a9065623e44fd809f13e900960118003008a0e5436687710f92000c33282df0491008e011802f002a000c02281570fce26a44d2832b136e010c0664023802a01140158002802b000c00888e7002a3f3c00040158022000c473804519ce03c41c282df02ea00542d181a10ee2000c1ca8017800619943e480cf13590056008800302222f2c1fc800d01a203fa007c029000700040468045004e000c095800502ed000e0008689001e000c00b8001008a009c00a808d003a010c06c89d4803b0004008800b0b463a7c32a9090802b003c0008045004e02443f2865517d5000e000813f14e20234008800301760092001c00114e2023413e801101e204fc3428003002a208c664812f0e360d34548801780e6000200ac001008a009c04881a080070e140008045004e29c4046801105d6000c0488d9b17d61fa43f2848d0105003e00086890741002e06a80f300e100260a88139005a1e3c267805f07f1000e411815101e203a402040018022000c0958045000200bc005816e80030024000804505be000c09587f10cca1b3400e8023006a273c47c89f702e21f9c196832b0596029c2cf8235118e003c4bd8c79197e12bc3a185bb05b9003e008837313510026022800302560044002807f00ad000e007804500d2000c00b81a10012168c00a40098002011400b81a10b36003c9218315000600440188009007e0adc2cc803b014a00e407a85cf028e0fbc8498a1e8013004400b8045001e1f241c2803713f627d400489f6806f00040078045002e06849218315006203ac034801105d600da01fc7c9040a3edc2e1808f11324f32018c0110036166c3e480310b3200ec01c805503124fda01cd449056a11c401c86312776124425e84470dca11e201dd0f500aa11b201cc2b5299100c62cd82051f6e0a5c9e640178006003c02282df00d21b3400b8023002b019c4fd801513ed005e0018001008a003c00b8031056e00e43f387e5062a166c0088059002211b42b78471014a014c1cf81130e3100e60018017001e011401882b70002004437880b300a6034402587e9062a0e04687878503d2181c090835901fa144a018c011000200e43f387e5062a166c01d803109ea061401640318022343c1788031022e125201dc6070aba4fd466a40318022343c17886810062106c26084cb1266128417a40398022000437880b300a603441b8830d062a012c3f440178002011400d8028800701143e48195002e068400180810b461692001c001008a003c00b9243034200e40ab802f032a000c2ff80b5136e00ec4d2401780720004007804505be055c03486cd007e00d44d989a500461f9c489832b002e27ea01fc011000200fc022815700a21f9c3f283150b36181c02ccd0f0e52475c01681ef21ea117437740518022000401f8039001e01140ab86f10166014c068804b0fd20c541c08d0f03d2181c1ac84cf073e100c04985cc8097166c016806e807f03b40bd81b88073003c000804505be01a400882eb070a339c47380c10052490c0d080eb006f16d408d820b0d3900a6008815102721bc43f2859b005a)) (q (ReplayFast.packedGroup 4 0x343ad800d0006014c0f790f5086e1bbc069839f009a1c6200dc0030002001400882b104c20704056871b18ad005e0008005008a005a00ac001000a01140c5801510ae006a00ac005000206a40a68011002a0ac200dc001008a0404006801b00f6022200dc0050002005e0c5870117120a9200ac29d06a20c640b3401380f60032008c0010202003e0ab800d8006001400082e70256002e3808006800b000c0008244800700040808003000a0004003c0452122062a001c00100160a740228003061e17ec00980c3000d002e00080450006053c003c08b031a062c00285a3254d001600081010002011400282b1001603e4000804502560534003829d05ca062c005824d001a08cc021852115e603ec10f400d8002010c1a6804502560534003829d0006062c002800b037e06a4187824d0a421f9c07d84fb062a129c1bd830d03aa084c01981890019002e0008007053a003c001800b02d606a400886f1215d004600187450dce1424772801f0002002c0d48319215e000c3a280a9073e106c37886e9018a3f1c236400f8002001c14e80450025001e0008101000201140018103000e208c007805b025245a403a82b106ce01dc0a780f8800f0004022818b00060a94861824d04d60412002c1570007000c0228005000e0004095818b053a) (q (ReplayFast.packedGroup 2 0x30ec1e240098002040406f8007800204040008007000a002414e814d001e1642004c019000206a4022818b00020014021814d05ca4b2c0714007800600041264003800200143808003000e04aa001c0050002002c0068001000a005400882b1002e002414e801b069a30dc2cd801305ee3c840168dcb062a) (ReplayFast.packedGroup 0 0x50006001c0008009053a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474605 : (runProg 6 (evenMask 217) (s2474605,get4 s2474605 0) p2474605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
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
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h11 h12 h43 h50 h58 h61 h62 h64 h122 h125 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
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
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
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
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2474605 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3247,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u6 Z1065 6),Z4135,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u43 Z1751 43),Z2437⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3546,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1212,(R u6 Z1914 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z682,Z3923,Z682,Z682⟩,(R (R Z1454 u61 61) u157 157),Z2062,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z933,Z4042,Z933,Z933⟩,Z1585,(R (R Z2299 u61 61) u173 173),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3309,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u70 Z1102 70),Z4162,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1800,Z2471⟩,⟨⟨Z457,Z3641,Z457,Z457⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1950 70),(R u50 Z2661 50)⟩,⟨⟨Z775,(R Z3950 u27 27),Z775,Z775⟩,(R u62 Z1490 62),(R (R Z2142 u58 58) u170 170),Z2809⟩,⟨⟨(R Z972 u148 148),Z4062,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1623,Z2334,Z2904⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3352,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),Z1837,(R u57 Z2499 57)⟩,⟨⟨Z607,Z3752,Z607,Z607⟩,(R u12 Z1389 12),(R u71 Z1993 71),Z2693⟩,⟨⟨(R u65 Z824 65),(R Z3985 u27 27),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1519,(R u43 Z2226 43),Z2831⟩,⟨⟨Z993,Z4082,Z993,Z993⟩,(R u1 Z1649 1),Z2360,(R u122 (R u121 Z2982 121) 122)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3446,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1181,(R Z1875 u5 5),(R (R (R u50 Z2566 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1422 u76 76),Z2028,Z2729⟩,⟨⟨Z892,Z4005,Z892,Z892⟩,Z1563,(R u12 Z2242 12),Z2849⟩,⟨⟨Z1032,Z4104,Z1032,Z1032⟩,Z1704,Z2396,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3260 u123 123) u125 125),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u6 Z1073 6),Z4141,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u43 Z1760 43),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3557,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u57 Z1225 57),(R u6 Z1921 6),(R u50 Z2649 50)⟩,⟨⟨(R u71 Z726 71),Z3929,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1468,(R u57 Z2072 57),(R u62 Z2768 62)⟩,⟨⟨Z942,Z4047,Z942,Z942⟩,Z1590,Z2304,Z2890⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3313 u126 126),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u7 Z1113 7),(R Z1820 u164 164),Z2478⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3661,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1316 u89 89),(R u7 Z1962 7),Z2665⟩,⟨⟨(R Z790 u76 76),Z3958,(R Z790 u76 76),(R Z790 u76 76)⟩,(R u62 Z1494 62),(R u122 Z2159 122),Z2813⟩,⟨⟨(R Z977 u148 148),(R Z4066 u27 27),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1630,(R u62 Z2339 62),Z2909⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3375,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1152 71),Z1843,(R u57 Z2506 57)⟩,⟨⟨Z613,Z3823,Z613,Z613⟩,Z1393,(R u71 Z2000 71),(R Z2697 u114 114)⟩,⟨⟨Z847,Z3989,Z847,Z847⟩,(R Z1532 u126 126),(R u43 (R u12 Z2230 12) 43),Z2835⟩,⟨⟨Z999,Z4087,Z999,Z999⟩,(R u1 Z1659 1),(R Z2379 u126 126),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3491,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1189,Z1883,Z2613⟩,⟨⟨(R u6 Z651 6),(R Z3909 u27 27),(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1427 u76 76),Z2037,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z897 u114 114),Z4009,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1567,Z2263,Z2855⟩,⟨⟨Z1039,Z4109,Z1039,Z1039⟩,Z1715,Z2411,(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3295,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1086 70),Z4146,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1775,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R (R (R Z417 u75 75) u89 89) u105 105),Z3606,(R (R (R Z417 u75 75) u89 89) u105 105),(R (R (R Z417 u75 75) u89 89) u105 105)⟩,Z1274,(R u70 Z1935 70),Z2653⟩,⟨⟨Z739,Z3933,Z739,Z739⟩,(R (R Z1479 u89 89) u125 125),Z2117,Z2783⟩,⟨⟨Z949,Z4051,Z949,Z949⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2323 u105 105) u125 125),Z2895⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1122 7),Z1826,Z2484⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3689,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,(R (R (R Z1371 u75 75) u89 89) u123 123),(R u7 Z1971 7),Z2679⟩,⟨⟨(R u1 Z798 1),Z3970,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u62 Z1500 62),(R Z2165 u105 105),Z2818⟩,⟨⟨Z981,(R Z4072 u27 27),Z981,Z981⟩,Z1635,(R u62 Z2343 62),(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3382,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1158,Z1849,(R u50 Z2548 50)⟩,⟨⟨Z622,Z3866,Z622,Z622⟩,Z1403,Z2005,Z2706⟩,⟨⟨Z856,Z3993,Z856,Z856⟩,Z1538,Z2234,Z2839⟩,⟨⟨Z1003,Z4093,Z1003,Z1003⟩,(R u65 Z1679 65),(R u43 Z2383 43),Z3052⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3500,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1194,Z1890,(R Z2619 u179 179)⟩,⟨⟨(R u70 Z667 70),Z3913,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1433,Z2045,Z2753⟩,⟨⟨Z911,Z4032,Z911,Z911⟩,Z1572,(R (R Z2273 u76 76) u107 107),Z2859⟩,⟨⟨Z1048,Z4115,Z1048,Z1048⟩,Z1730,Z2422,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3299,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u70 Z1095 70),Z4157,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1796 u107 107),Z2466⟩,⟨⟨(R u12 Z437 12),Z3613,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1286,(R u70 Z1944 70),Z2657⟩,⟨⟨(R u12 Z758 12),Z3941,(R u12 Z758 12),(R u12 Z758 12)⟩,(R u62 Z1485 62),Z2135,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z954,Z4057,Z954,Z954⟩,Z1619,(R (R Z2328 u105 105) u125 125),Z2899⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3323,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u7 Z1129 7),Z1832,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1375,(R u7 Z1977 7),Z2683⟩,⟨⟨(R u1 Z806 1),Z3981,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1510,(R (R u43 Z2191 43) u171 171),Z2823⟩,⟨⟨Z986,Z4077,Z986,Z986⟩,Z1639,Z2351,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3388,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,Z1860,(R u50 Z2560 50)⟩,⟨⟨Z633,Z3899,Z633,Z633⟩,Z1410,Z2019,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z866,Z3999,Z866,Z866⟩,(R (R Z1559 u15 15) u27 27),(R u12 Z2238 12),Z2844⟩,⟨⟨Z1022,Z4098,Z1022,Z1022⟩,(R u50 Z1696 50),(R u43 Z2388 43),(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3519,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1202,(R Z1901 u69 69),Z2639⟩,⟨⟨(R u70 Z674 70),Z3917,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1450 u61 61) u157 157),Z2054,(R u50 Z2759 50)⟩,⟨⟨Z926,Z4036,Z926,Z926⟩,Z1578,Z2280,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z1055 u69 69),Z4120,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1745 u114 114),(R Z2431 u107 107),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3257,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u6 Z1067 6),Z4136,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1752,Z2439⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3550,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1213,(R u6 Z1915 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z714 71),Z3924,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1456,Z2063,(R u50 Z2765 50)⟩,⟨⟨Z935,Z4043,Z935,Z935⟩,Z1586,(R (R Z2300 u61 61) u173 173),Z2886⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3310,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u70 Z1103 70),Z4164,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1801,Z2473⟩,⟨⟨(R Z468 u76 76),Z3642,(R Z468 u76 76),(R Z468 u76 76)⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1951 70),(R u50 Z2662 50)⟩,⟨⟨Z781,Z3952,Z781,Z781⟩,(R u62 Z1491 62),(R (R Z2143 u58 58) u170 170),Z2810⟩,⟨⟨(R Z973 u148 148),(R Z4063 u27 27),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1626,(R u62 Z2335 62),Z2906⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3353,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u71 Z1146 71),Z1839,(R u57 Z2502 57)⟩,⟨⟨Z609,Z3756,Z609,Z609⟩,Z1390,(R u71 Z1994 71),(R Z2694 u114 114)⟩,⟨⟨(R u65 Z830 65),(R Z3986 u27 27),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1529 u126 126),(R u43 (R u12 Z2227 12) 43),Z2832⟩,⟨⟨Z994,Z4084,Z994,Z994⟩,(R u1 Z1650 1),Z2362,(R (R u122 (R Z2998 u114 114) 122) u126 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3469,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1184,(R Z1876 u5 5),(R (R (R u50 Z2567 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1424 u76 76),Z2033,Z2736⟩,⟨⟨(R Z894 u114 114),Z4006,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1564,(R u12 Z2243 12),Z2850⟩,⟨⟨Z1034,Z4105,Z1034,Z1034⟩,(R u50 Z1705 50),(R u43 Z2399 43),(R u62 Z3178 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3261 u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u6 Z1074 6),Z4142,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u43 Z1763 43),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3559,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u57 Z1234 57),(R u6 Z1923 6),(R u50 Z2650 50)⟩,⟨⟨(R u71 Z727 71),Z3930,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1476 u89 89) u125 125),(R u57 (R u43 Z2076 43) 57),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z945,(R Z4048 u27 27),Z945,Z945⟩,Z1601,Z2306,Z2891⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3314 u126 126),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u7 Z1116 7),(R Z1823 u164 164),Z2479⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3663,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1353,(R u7 Z1965 7),Z2666⟩,⟨⟨(R Z791 u76 76),Z3962,(R Z791 u76 76),(R Z791 u76 76)⟩,(R u62 Z1496 62),(R u122 Z2160 122),Z2814⟩,⟨⟨Z978,(R Z4068 u27 27),Z978,Z978⟩,Z1632,Z2340,Z2910⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3376,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1153 71),Z1846,(R u50 Z2542 50)⟩,⟨⟨Z616,Z3824,Z616,Z616⟩,(R u12 Z1394 12),(R u71 Z2002 71),(R Z2699 u114 114)⟩,⟨⟨(R u50 Z849 50),Z3990,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1533 u126 126),(R u43 Z2231 43),Z2836⟩,⟨⟨Z1000,Z4089,Z1000,Z1000⟩,(R Z1661 u161 161),(R Z2380 u126 126),(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3495,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1190,Z1884,(R Z2615 u179 179)⟩,⟨⟨(R u6 Z653 6),(R Z3910 u27 27),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1428,Z2038,(R Z2750 u125 125)⟩,⟨⟨Z898,Z4010,Z898,Z898⟩,Z1569,Z2266,Z2856⟩,⟨⟨Z1041,Z4110,Z1041,Z1041⟩,Z1720,Z2412,(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3296,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1089 70),Z4153,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1778,Z2463⟩,⟨⟨Z421,Z3608,Z421,Z421⟩,Z1275,(R u70 Z1938 70),Z2654⟩,⟨⟨(R u12 Z751 12),Z3934,(R u12 Z751 12),(R u12 Z751 12)⟩,(R (R Z1480 u89 89) u125 125),Z2122,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z950,Z4052,Z950,Z950⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2325 u105 105) u125 125),Z2896⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,(R u7 Z1124 7),Z1828,Z2485⟩,⟨⟨(R u12 Z538 12),Z3690,(R u12 Z538 12),(R u12 Z538 12)⟩,(R (R (R Z1372 u75 75) u89 89) u123 123),(R u7 Z1973 7),Z2680⟩,⟨⟨(R u1 Z800 1),Z3972,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1502,(R u43 Z2175 43),Z2819⟩,⟨⟨Z982,(R Z4073 u27 27),Z982,Z982⟩,Z1636,(R u62 Z2345 62),(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3384,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,Z1850,(R u50 Z2551 50)⟩,⟨⟨Z625,Z3868,Z625,Z625⟩,Z1405,Z2011,Z2707⟩,⟨⟨(R u50 Z858 50),Z3994,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1543,Z2235,Z2840⟩,⟨⟨Z1004,Z4094,Z1004,Z1004⟩,(R (R Z1687 u105 105) u113 113),Z2384,(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3501,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1196,Z1892,Z2626⟩,⟨⟨(R u70 Z668 70),Z3914,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1434,Z2048,(R u50 Z2754 50)⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R Z4033 u27 27),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1573,(R (R Z2274 u76 76) u107 107),Z2862⟩,⟨⟨(R Z1051 u69 69),Z4117,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1742 u114 114),Z2424,Z3231⟩⟩⟩,⟨⟨⟨⟨Z35,Z3300,Z35,Z35⟩,⟨(R u70 Z1097 70),Z4158,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1797 u107 107),Z2467⟩,⟨⟨Z440,Z3632,Z440,Z440⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1946 70),(R u50 Z2658 50)⟩,⟨⟨(R Z763 u15 15),Z3942,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1486,(R (R Z2138 u58 58) u170 170),Z2806⟩,⟨⟨Z957,Z4058,Z957,Z957⟩,Z1620,Z2329,Z2900⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3327,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u7 Z1130 7),Z1833,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z590,Z3746,Z590,Z590⟩,Z1386,(R u7 Z1978 7),Z2690⟩,⟨⟨(R u1 Z809 1),Z3982,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1512,Z2223,Z2824⟩,⟨⟨Z987,Z4078,Z987,Z987⟩,Z1640,Z2356,(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3390,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1174,Z1866,(R (R (R u50 Z2562 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z638 6),Z3900,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1412,Z2022,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z872,Z4000,Z872,Z872⟩,(R (R Z1560 u15 15) u27 27),(R u12 Z2239 12),Z2845⟩,⟨⟨(R Z1025 u5 5),Z4099,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1698,Z2390,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3521,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1204,(R Z1902 u69 69),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u70 Z676 70),Z3918,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1451 u61 61) u157 157),Z2059,(R u50 Z2760 50)⟩,⟨⟨Z928,Z4037,Z928,Z928⟩,Z1579,Z2281,(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R Z1056 u69 69),Z4122,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1746,(R Z2433 u107 107),(R (R Z3236 u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R Z3258 u123 123) u125 125),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u6 Z1069 6),Z4137,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u43 Z1754 43),Z2444⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3553,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1214,(R u6 Z1918 6),Z2647⟩,⟨⟨(R u71 Z720 71),Z3927,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1457,(R u57 (R u43 Z2067 43) 57),(R u50 Z2766 50)⟩,⟨⟨Z937,Z4044,Z937,Z937⟩,Z1587,(R (R Z2301 u61 61) u173 173),Z2887⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3311 u126 126),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1105,Z4166,Z1105,Z1105⟩,Z1803,Z2474⟩,⟨⟨(R Z469 u76 76),Z3645,(R Z469 u76 76),(R Z469 u76 76)⟩,(R u122 Z1308 122),Z1952,(R u50 Z2663 50)⟩,⟨⟨(R Z786 u76 76),Z3954,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1492,(R u122 Z2155 122),Z2811⟩,⟨⟨(R Z975 u148 148),(R Z4064 u27 27),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1627,Z2336,Z2907⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3372,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1148 71),Z1841,(R u57 Z2503 57)⟩,⟨⟨Z610,Z3818,Z610,Z610⟩,(R u12 Z1391 12),(R u71 Z1997 71),(R Z2695 u114 114)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3987,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1530 u126 126),(R u43 Z2228 43),Z2833⟩,⟨⟨Z995,Z4085,Z995,Z995⟩,(R u1 Z1653 1),Z2366,(R u57 Z3000 57)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1186,Z1880,Z2594⟩,⟨⟨(R u6 Z648 6),Z3907,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1425 u76 76),Z2034,Z2742⟩,⟨⟨(R Z895 u114 114),Z4007,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1565,Z2260,Z2853⟩,⟨⟨Z1035,Z4107,Z1035,Z1035⟩,(R u50 Z1707 50),(R Z2406 u15 15),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3262 u123 123),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u6 Z1076 6),Z4143,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1769 u3 3),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3560,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R (R Z1237 u9 9) u27 27),(R u6 Z1924 6),(R u50 Z2651 50)⟩,⟨⟨(R u71 Z732 71),Z3931,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1477 u89 89) u125 125),(R u57 (R u43 Z2078 43) 57),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z947,Z4049,Z947,Z947⟩,(R (R Z1609 u64 64) u160 160),Z2311,Z2892⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3316 u126 126),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1118 7),(R Z1824 u164 164),Z2482⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3665,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,(R (R Z1369 u75 75) u89 89),(R u7 Z1967 7),Z2667⟩,⟨⟨Z792,Z3964,Z792,Z792⟩,(R u62 Z1497 62),Z2161,Z2815⟩,⟨⟨Z979,(R Z4069 u27 27),Z979,Z979⟩,Z1633,(R u62 Z2341 62),Z2911⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3378,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1155 71),Z1847,(R u50 Z2545 50)⟩,⟨⟨Z618,Z3825,Z618,Z618⟩,(R u12 Z1395 12),(R u71 Z2003 71),Z2700⟩,⟨⟨(R u50 Z852 50),Z3991,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1534,(R u43 (R u12 Z2232 12) 43),Z2837⟩,⟨⟨Z1001,Z4090,Z1001,Z1001⟩,(R u65 Z1670 65),(R Z2381 u126 126),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3496,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1191,Z1886,(R Z2616 u179 179)⟩,⟨⟨(R u70 Z661 70),Z3911,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1429,Z2042,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z902,Z4013,Z902,Z902⟩,Z1570,(R (R Z2271 u76 76) u107 107),Z2857⟩,⟨⟨Z1043,Z4112,Z1043,Z1043⟩,Z1721,Z2416,(R (R u62 (R (R Z3183 u58 58) u61 61) 62) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3297,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u70 Z1091 70),Z4154,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1784,Z2464⟩,⟨⟨(R u12 Z433 12),Z3610,(R u12 Z433 12),(R u12 Z433 12)⟩,Z1277,(R u70 Z1940 70),Z2655⟩,⟨⟨(R u12 Z752 12),Z3937,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1481,Z2124,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z951,Z4054,Z951,Z951⟩,Z1617,(R Z2326 u125 125),Z2897⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3320,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u7 Z1126 7),Z1830,Z2486⟩,⟨⟨(R u12 Z540 12),Z3696,(R u12 Z540 12),(R u12 Z540 12)⟩,(R (R Z1373 u75 75) u123 123),(R u7 Z1974 7),Z2681⟩,⟨⟨(R u1 Z802 1),Z3974,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1508,(R u43 (R u11 Z2185 11) 43),Z2820⟩,⟨⟨Z983,(R Z4074 u27 27),Z983,Z983⟩,Z1637,(R u62 Z2346 62),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3385,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1168,Z1851,(R u50 Z2553 50)⟩,⟨⟨(R Z627 u69 69),Z3896,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1406,Z2016,Z2712⟩,⟨⟨(R u50 Z860 50),Z3997,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1549,(R u12 Z2236 12),Z2841⟩,⟨⟨Z1013,Z4096,Z1013,Z1013⟩,Z1693,Z2385,(R u122 Z3090 122)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3505,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1198,Z1895,Z2627⟩,⟨⟨(R u70 Z670 70),Z3915,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1439,Z2049,(R u62 Z2755 62)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4034,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1575,Z2276,Z2863⟩,⟨⟨(R Z1053 u69 69),Z4118,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1743 u114 114),(R Z2429 u107 107),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3307,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u70 Z1099 70),Z4159,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1798 u107 107),Z2468⟩,⟨⟨Z453,Z3633,Z453,Z453⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1947 70),(R u50 Z2659 50)⟩,⟨⟨Z768,Z3946,Z768,Z768⟩,Z1487,(R (R Z2140 u58 58) u170 170),Z2807⟩,⟨⟨Z962,Z4059,Z962,Z962⟩,Z1621,Z2330,Z2902⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3328,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),Z1834,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3749,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u12 Z1387 12),(R u71 Z1988 71),Z2691⟩,⟨⟨(R Z814 u145 145),Z3983,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1513,(R u43 Z2224 43),Z2829⟩,⟨⟨Z990,Z4079,Z990,Z990⟩,(R u1 Z1644 1),Z2357,(R u122 (R u121 Z2975 121) 122)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3441,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,Z1869,(R (R (R u50 Z2563 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z641 6),Z3901,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1414,Z2023,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z873,Z4003,Z873,Z873⟩,Z1561,Z2240,Z2846⟩,⟨⟨(R Z1027 u5 5),Z4101,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u50 Z1699 50),(R u43 Z2393 43),(R u122 Z3094 122)⟩⟩,⟨⟨⟨Z315,Z3524,Z315,Z315⟩,Z1207,Z1905,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u70 Z677 70),Z3921,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1452 u61 61) u157 157),Z2060,(R u62 Z2761 62)⟩,⟨⟨Z929,Z4039,Z929,Z929⟩,Z1581,Z2283,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z1057,Z4132,Z1057,Z1057⟩,(R u43 Z1748 43),(R Z2434 u107 107),Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3259 u123 123) u125 125),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u6 Z1071 6),Z4139,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u43 Z1757 43),Z2450⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3555,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1223 57),(R u6 Z1920 6),(R u50 Z2648 50)⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1462,(R u57 Z2070 57),(R u62 Z2767 62)⟩,⟨⟨Z939,Z4045,Z939,Z939⟩,Z1589,(R (R Z2302 u61 61) u173 173),Z2888⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3312 u126 126),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1110,Z1812,Z2476⟩,⟨⟨(R Z473 u76 76),Z3651,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u122 Z1313 122),Z1958,Z2664⟩,⟨⟨(R Z787 u76 76),Z3956,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1493,(R u122 Z2157 122),Z2812⟩,⟨⟨(R Z976 u148 148),(R Z4065 u27 27),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1629,(R u62 Z2337 62),Z2908⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3373,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1150 71),Z1842,(R u57 Z2505 57)⟩,⟨⟨Z612,Z3820,Z612,Z612⟩,(R u12 Z1392 12),(R u71 Z1999 71),(R Z2696 u114 114)⟩,⟨⟨Z845,Z3988,Z845,Z845⟩,(R Z1531 u126 126),(R u43 Z2229 43),Z2834⟩,⟨⟨Z998,Z4086,Z998,Z998⟩,(R u1 Z1658 1),Z2368,(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3488,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,Z1187,Z1881,Z2606⟩,⟨⟨(R u6 Z650 6),Z3908,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1426 u76 76),Z2035,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z896 u114 114),Z4008,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1566,Z2261,Z2854⟩,⟨⟨Z1037,Z4108,Z1037,Z1037⟩,(R u50 Z1710 50),Z2410,(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3263 u123 123) u125 125),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u6 Z1077 6),Z4144,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1773,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u65 Z399 65),Z3602,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R u6 Z1925 6),Z2652⟩,⟨⟨(R Z735 u75 75),Z3932,(R Z735 u75 75),(R Z735 u75 75)⟩,(R Z1478 u125 125),(R u57 Z2081 57),Z2782⟩,⟨⟨Z948,Z4050,Z948,Z948⟩,(R (R Z1610 u64 64) u160 160),Z2317,Z2894⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1120 7),(R Z1825 u164 164),Z2483⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3670,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1968 7),Z2678⟩,⟨⟨(R u1 Z795 1),Z3968,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u62 Z1499 62),(R u122 Z2163 122),Z2817⟩,⟨⟨Z980,(R Z4071 u27 27),Z980,Z980⟩,Z1634,Z2342,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3380,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1156 71),Z1848,(R u50 Z2547 50)⟩,⟨⟨Z619,Z3854,Z619,Z619⟩,Z1402,(R u71 Z2004 71),Z2703⟩,⟨⟨(R u50 Z854 50),Z3992,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1536,(R u43 (R u12 Z2233 12) 43),Z2838⟩,⟨⟨Z1002,Z4091,Z1002,Z1002⟩,(R u65 Z1673 65),Z2382,(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3498,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1193,Z1889,(R Z2618 u179 179)⟩,⟨⟨(R u70 Z664 70),Z3912,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1430,Z2043,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z905,Z4014,Z905,Z905⟩,Z1571,(R (R Z2272 u76 76) u107 107),Z2858⟩,⟨⟨Z1045,Z4114,Z1045,Z1045⟩,Z1724,Z2418,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3298,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u70 Z1093 70),Z4155,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1794 u107 107),Z2465⟩,⟨⟨(R u12 Z434 12),Z3611,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1280,(R u70 Z1941 70),Z2656⟩,⟨⟨Z755,Z3938,Z755,Z755⟩,Z1482,Z2126,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z952,Z4055,Z952,Z952⟩,Z1618,(R (R Z2327 u105 105) u125 125),Z2898⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3321,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u7 Z1127 7),Z1831,Z2487⟩,⟨⟨(R (R u12 Z553 12) u140 140),Z3742,(R (R u12 Z553 12) u140 140),(R (R u12 Z553 12) u140 140)⟩,(R (R (R Z1374 u75 75) u89 89) u123 123),(R u7 Z1976 7),Z2682⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1509,(R u43 (R u11 Z2188 11) 43),Z2821⟩,⟨⟨Z984,(R Z4076 u27 27),Z984,Z984⟩,Z1638,(R u62 Z2348 62),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3386,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1170,Z1852,(R u50 Z2554 50)⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1408,Z2017,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u50 Z863 50),Z3998,(R u50 Z863 50),(R u50 Z863 50)⟩,(R (R Z1555 u15 15) u27 27),Z2237,Z2843⟩,⟨⟨Z1019,Z4097,Z1019,Z1019⟩,Z1695,(R u43 Z2387 43),(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3517,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1200,(R Z1900 u69 69),Z2630⟩,⟨⟨(R u70 Z673 70),Z3916,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1440,Z2051,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z925,Z4035,Z925,Z925⟩,Z1576,Z2278,Z2869⟩,⟨⟨(R Z1054 u69 69),Z4119,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1744 u114 114),(R Z2430 u107 107),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3308,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u70 Z1100 70),Z4161,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1799,Z2470⟩,⟨⟨Z454,Z3635,Z454,Z454⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1949 70),(R u50 Z2660 50)⟩,⟨⟨Z769,Z3948,Z769,Z769⟩,(R u62 Z1488 62),(R (R Z2141 u58 58) u170 170),Z2808⟩,⟨⟨Z963,Z4060,Z963,Z963⟩,Z1622,(R u62 Z2332 62),Z2903⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3351,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),Z1836,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3750,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1388,(R u71 Z1991 71),Z2692⟩,⟨⟨(R u65 Z821 65),Z3984,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1518,(R u43 Z2225 43),Z2830⟩,⟨⟨Z992,Z4081,Z992,Z992⟩,(R u1 Z1647 1),Z2359,(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3443,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,(R Z1874 u5 5),(R (R (R u50 Z2565 50) u58 58) u178 178)⟩,⟨⟨(R u6 Z642 6),Z3902,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1419,Z2025,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z882,Z4004,Z882,Z882⟩,Z1562,(R u12 Z2241 12),Z2847⟩,⟨⟨(R Z1028 u5 5),Z4102,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u50 Z1701 50),(R u43 Z2394 43),Z3096⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3545,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1210,(R u6 Z1912 6),(R Z2643 u113 113)⟩,⟨⟨(R u70 Z679 70),Z3922,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1453 u61 61) u157 157),Z2061,(R u62 Z2762 62)⟩,⟨⟨Z931,Z4040,Z931,Z931⟩,Z1584,(R (R Z2297 u61 61) u173 173),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u6 Z1063 6),Z4134,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1749,Z2435,Z3246⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474605 ok2474605)
