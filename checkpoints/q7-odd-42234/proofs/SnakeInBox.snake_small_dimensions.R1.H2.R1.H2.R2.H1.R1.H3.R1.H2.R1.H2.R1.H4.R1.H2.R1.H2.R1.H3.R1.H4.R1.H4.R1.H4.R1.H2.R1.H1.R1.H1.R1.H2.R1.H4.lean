import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 132507057823949) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 3309887) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723839311925) (lf 128655343566906) (lf 68723839311925) (lf 68723839311925)) (lf 48933972254741)) (node (node (lf 1433745) (lf 141303419363505) (lf 1433745) (lf 1433745)) (node (lf 128104984289445) (lf 3391851) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 68725718605853)) (node (node (lf 100615985488019) (lf 1720444884563509310) (lf 100615985488019) (lf 100615985488019)) (node (lf 16040452263) (lf 15436128358) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 12986944727638820388896)) (node (node (lf 14832345237) (lf 3277077) (lf 14832345237) (lf 14832345237)) (node (lf 105015777091751) (lf 15704342545) (lf 105015777091751) (lf 105015777091751)) (lf 14027432139) (lf 127558852591782))) (node (node (node (lf 873787397950718084) (lf 62129856897103) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526037914533249156) (lf 3211591) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139101174472877) (lf 126458065109076) (lf 139101174472877) (lf 139101174472877)) (lf 14564253847)) (node (node (lf 1712273) (lf 974931) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 3424627) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 139103053766861)) (node (node (lf 84628054252196339615170568) (lf 141304358904033) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849705) (lf 12080021511) (lf 132503030849705) (lf 132503030849705)) (lf 14564335815) (lf 6913040483)) (node (node (lf 14966595743) (lf 3277089) (lf 14966595743) (lf 14966595743)) (node (lf 4362543159) (lf 125354526933016) (lf 4362543159) (lf 4362543159)) (lf 6375989323) (lf 128108608659625))) (node (node (node (lf 1368199) (lf 132507192058063) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 3391829) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823350956087) (lf 138553498501216) (lf 69823350956087) (lf 69823350956087)) (lf 1843417)) (node (node (lf 46731190509587) (lf 7919566904) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 3383707) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 53332690034719)) (node (node (lf 7969822190145161560200) (lf 3227907) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3959840803) (lf 15435874311) (lf 3959840803) (lf 3959840803)) (lf 1663051) (lf 59930430971973)) (node (node (lf 87045020344130017658339344) (lf 3424553) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115288719513) (lf 131952670539816) (lf 106115288719513) (lf 106115288719513)) (lf 8781650092566125297862) (lf 13355938164705535279146))) (node (node (node (lf 1286277) (lf 9372022478413690945710) (lf 1286277) (lf 1286277)) (node (lf 31339370061861) (lf 3440993) (lf 31339370061861) (lf 31339370061861)) (node (lf 140200686117051) (lf 139654889193596) (lf 140200686117051) (lf 140200686117051)) (lf 12765570287955625000986)) (node (node (lf 117110136316053) (lf 208915598770268) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 12080685108) (lf 4228259887) (lf 4228259887)) (lf 55531042086981) (lf 14967070879)) (node (node (lf 6241361947) (lf 3178765) (lf 6241361947) (lf 6241361947)) (node (lf 103915996881045) (lf 12214255633) (lf 103915996881045) (lf 103915996881045)) (lf 981897982156300482) (lf 1892455)) (node (node (lf 3422855203) (lf 3424565) (lf 3422855203) (lf 3422855203)) (node (lf 11584834534455804051498) (lf 105565330604086) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 16175079633) (lf 62129722662957)))) (node (node (node (node (lf 548883) (lf 139104127590605) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 3440961) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 68723570810909) (lf 116561118134336) (lf 68723570810909) (lf 68723570810909)) (lf 12544200348022960848916)) (node (node (lf 1695879) (lf 141303419347153) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 3342701) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738222010417) (lf 68725987057741)) (node (node (lf 6715326495144419672198) (lf 17249067231) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 26941189365801) (lf 16107217008) (lf 26941189365801) (lf 26941189365801)) (lf 13893165251) (lf 123710025179297)) (node (node (lf 2214846491) (lf 3227927) (lf 2214846491) (lf 2214846491)) (node (lf 104465954168998) (lf 16912449553) (lf 104465954168998) (lf 104465954168998)) (lf 14027432133) (lf 62129454243941))) (node (node (node (lf 303109) (lf 69826438324327) (lf 303109) (lf 303109)) (node (lf 30239321546787) (lf 3195211) (lf 30239321546787) (lf 30239321546787)) (node (lf 7084401006900703232156) (lf 139652204838996) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 14497136790)) (node (node (lf 5570207763) (lf 679987) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 3252619) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557171361) (lf 123709890928797)) (node (node (lf 84122774184073) (lf 141304224686273) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607917) (lf 12482723847) (lf 132504104607917) (lf 132504104607917)) (lf 15638077637) (lf 7181492323)) (node (node (lf 12819095703) (lf 3178789) (lf 12819095703) (lf 12819095703)) (node (lf 35737953542169) (lf 138548666662936) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 16175145189))) (node (node (node (lf 11342651529) (lf 140203773485287) (lf 11342651529) (lf 11342651529)) (node (lf 127005338427555) (lf 3178841) (lf 127005338427555) (lf 127005338427555)) (node (lf 34638576148511) (lf 131956697071716) (lf 34638576148511) (lf 34638576148511)) (lf 123709622493337)) (node (node (lf 46732801155093) (lf 2072811) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 3506559) (lf 12684992683) (lf 12684992683)) (lf 5033730115) (lf 69825364451359)) (node (node (lf 50031738707987) (lf 3350935) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 16107044871) (lf 33538661834789) (lf 33538661834789)) (lf 50033081278531) (lf 13134568226422340206628)) (node (node (lf 123708011454623) (lf 3195179) (lf 123708011454623) (lf 123708011454623)) (node (lf 101716973658265) (lf 102266661453876) (lf 101716973658265) (lf 101716973658265)) (lf 62128917192781) (lf 1071986469458493610))) (node (node (node (lf 1679517) (lf 62129454063665) (lf 1679517) (lf 1679517)) (node (lf 89464347826477860678582308) (lf 3342691) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200686117039) (lf 14967087323)) (node (node (lf 7822230220957683957892) (lf 1711436585126035516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 12483338298) (lf 7449468971) (lf 7449468971)) (lf 11953940565911115702276) (lf 1843297)) (node (node (lf 4093878293) (lf 3293453) (lf 4093878293) (lf 4093878293)) (node (lf 103366241058964) (lf 12885426193) (lf 103366241058964) (lf 103366241058964)) (lf 1679437) (lf 61029808365607)) (node (node (lf 6644097059) (lf 3359031) (lf 6644097059) (lf 6644097059)) (node (lf 11584834533905444192282) (lf 125356540198966) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933395) (lf 68726792429613)))) (node (node (node (node (lf 1335429) (lf 8855504637150434525356) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 3490115) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557187741) (lf 126456722931776) (lf 106115557187741) (lf 106115557187741)) (lf 121510330671253)) (node (node (lf 927837191354318982) (lf 132506789224625) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831877675) (lf 3375473) (lf 58827831877675) (lf 58827831877675)) (lf 11806208975238511067168) (lf 105180088500219139439820828)) (node (node (lf 48930482233367) (lf 17114718431) (lf 48930482233367) (lf 48930482233367)) (node (lf 62126769446957) (lf 17046741118) (lf 62126769446957) (lf 62126769446957)) (lf 15503843527) (lf 141302345474265)) (node (node (lf 2080595991) (lf 3162395) (lf 2080595991) (lf 2080595991)) (node (lf 104465886920854) (lf 92369177608216) (lf 104465886920854) (lf 104465886920854)) (lf 15906480325) (lf 62129454243881))) (node (node (node (lf 1351813) (lf 69826438291535) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 3490127) (lf 56628540137507) (lf 56628540137507)) (node (lf 9298010295745849426076) (lf 128657491050586) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 6510288981)) (node (node (lf 82814444134824463330082835) (lf 974903) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3020251173) (lf 3375485) (lf 3020251173) (lf 3020251173)) (lf 141300197728417) (lf 139103053717661)) (node (node (lf 119307817394325) (lf 1157564759124345024) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 14227767303) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 15637979273) (lf 7181459491)) (node (node (lf 1318945) (lf 3326245) (lf 1318945) (lf 1318945)) (node (lf 3825639449) (lf 102265856147496) (lf 3825639449) (lf 3825639449)) (lf 14966989007) (lf 1080992019110461608))) (node (node (node (lf 630801) (lf 140203773485231) (lf 630801) (lf 630801)) (node (lf 8486285992611741450374) (lf 3391835) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (lf 52233044189259)) (node (node (lf 86321931657363) (lf 2089179) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 139269) (lf 15906250925) (lf 15906250925)) (lf 6644392003) (lf 123710025195679)) (node (node (lf 120409073868947) (lf 3514795) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 17046683655) (lf 31339638464533) (lf 31339638464533)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 123708011454617) (lf 3522861) (lf 123708011454617) (lf 123708011454617)) (node (lf 864792845361676440) (lf 123157382692916) (lf 864792845361676440) (lf 864792845361676440)) (lf 123709085573325) (lf 62129722712109))) (node (node (node (lf 385041) (lf 13577312605488242360368) (lf 385041) (lf 385041)) (node (lf 89464347826477860678565896) (lf 3457381) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 140200551866551) (lf 53332555817045)) (node (node (lf 10256524826167014998022) (lf 16980484317) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702699) (lf 14228168788) (lf 11879702699) (lf 11879702699)) (lf 117111747289283) (lf 53332690018337)) (node (node (lf 10805813403) (lf 3244303) (lf 10805813403) (lf 10805813403)) (node (lf 31339772796967) (lf 14630469649) (lf 31339772796967) (lf 31339772796967)) (lf 7315497035) (lf 108203214755541699262988326)) (node (node (lf 11476967587) (lf 3522871) (lf 11476967587) (lf 11476967587)) (node (lf 68723839311931) (lf 138550679928886) (lf 68723839311931) (lf 68723839311931)) (lf 1744981) (lf 132507057873101)))) (node (node (node (node (lf 1597575) (lf 62129856929895) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 3227973) (lf 125906229469349) (lf 125906229469349)) (node (lf 139100906021045) (lf 139650862661696) (lf 139100906021045) (lf 139100906021045)) (lf 118761551593620)) (node (node (lf 663569) (lf 9445818464107209818288) (lf 663569) (lf 663569)) (node (lf 10994736874783114616866) (lf 3482023) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421857) (lf 123709890977949)) (node (node (lf 48930482233353) (lf 1153061708313116862) (lf 48930482233353) (lf 48930482233353)) (node (lf 91882494649641645491191824) (lf 10200743943) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15503777987) (lf 9445746397716005191840)) (node (node (lf 6375858207) (lf 3490077) (lf 6375858207) (lf 6375858207)) (node (lf 31339772813337) (lf 105563317338136) (lf 31339772813337) (lf 31339772813337)) (lf 5436465223) (lf 7047258153))) (node (node (node (lf 319495) (lf 140203907735787) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 3342673) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244527) (lf 125359358771296) (lf 35738356244527) (lf 35738356244527)) (lf 1549291054346960920)) (node (node (lf 84672462880915) (lf 7986815033) (lf 84672462880915) (lf 84672462880915)) (node (lf 4094042157) (lf 3473789) (lf 4094042157) (lf 4094042157)) (lf 7121298999747529801888) (lf 9298167940976408625308)) (node (node (lf 7969714099905612644488) (lf 3162371) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3557187603) (lf 15033171975) (lf 3557187603) (lf 3557187603)) (lf 1044949476048404616) (lf 57731139264581)) (node (node (lf 35736342732825) (lf 3309863) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115288719541) (lf 123156577386536) (lf 106115288719541) (lf 106115288719541)) (lf 16040714443) (lf 61030076801067))) (node (node (node (lf 9887797121271134814212) (lf 9372026984762366017710) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 31338833174565) (lf 3318163) (lf 31338833174565) (lf 31338833174565)) (node (lf 96114251527134608588390430) (lf 138554169589866) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 52232909905995)) (node (node (lf 117108525670547) (lf 1794235) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 10201636888) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 13624729795) (lf 140202833862863)) (node (node (lf 981886983952621714) (lf 3211529) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363464594523139899412) (lf 11274616849) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 120410416439491) (lf 129757943210148)) (node (node (lf 8265006124671624741008) (lf 3309873) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 33539064487979) (lf 131953475846196) (lf 33539064487979) (lf 33539064487979)) (lf 132506252353743) (lf 68726792478797))) (node (node (node (lf 385055) (lf 132507192107185) (lf 385055) (lf 385055)) (node (lf 128104447402149) (lf 3424615) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548590) (lf 51133398294605)) (node (node (lf 10268893331) (lf 1153060608667254972) (lf 10268893331) (lf 10268893331)) (node (lf 11745452199) (lf 15033475168) (lf 11745452199) (lf 11745452199)) (lf 15369609413) (lf 12986944728738600517712)) (node (node (lf 10805813397) (lf 3490067) (lf 10805813397) (lf 10805813397)) (node (lf 93696104730989123407855638) (lf 15301640209) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 29139809902627) (lf 3522875) (lf 29139809902627) (lf 29139809902627)) (node (lf 68723570860077) (lf 119859250413626) (lf 68723570860077) (lf 68723570860077)) (lf 51132995625029) (lf 130307900350637))))) (node (node (node (node (node (lf 155655) (lf 132507057823917) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 3350935) (lf 55528894308389) (lf 55528894308389)) (node (lf 68723839311917) (lf 131953878499386) (lf 68723839311917) (lf 68723839311917)) (lf 12544200349672429731908)) (node (node (lf 1695889) (lf 132507191877809) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 3457387) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1581121) (lf 53332555767885)) (node (node (lf 10671546515) (lf 1720444884026638398) (lf 10671546515) (lf 10671546515)) (node (lf 16040583343) (lf 15704342533) (lf 16040583343) (lf 16040583343)) (lf 56630151012419) (lf 123710025212121)) (node (node (lf 14832607389) (lf 3293461) (lf 14832607389) (lf 14832607389)) (node (lf 105015777091735) (lf 15704662122) (lf 105015777091735) (lf 105015777091735)) (lf 13758980293) (lf 1071984270166769830))) (node (node (node (lf 1089541) (lf 62129856897071) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 3227975) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 139101174472861) (lf 128657088397396) (lf 139101174472861) (lf 139101174472861)) (lf 14966907031)) (node (node (lf 1543675923) (lf 974899) (lf 1543675923) (lf 1543675923)) (node (lf 129204361715875) (lf 3473779) (lf 129204361715875) (lf 129204361715875)) (lf 106115691323553) (lf 139103053766813)) (node (node (lf 84628054252200188107210760) (lf 141304358904001) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132504104607919) (lf 12080701492) (lf 132504104607919) (lf 132504104607919)) (lf 15638077639) (lf 7181475939)) (node (node (lf 10671579287) (lf 3293473) (lf 10671579287) (lf 10671579287)) (node (lf 3825655849) (lf 126454038577176) (lf 3825655849) (lf 3825655849)) (lf 7449731147) (lf 16175145191))) (node (node (node (lf 1630343) (lf 132507192058031) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 3424597) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823350956079) (lf 139653010145376) (lf 69823350956079) (lf 69823350956079)) (lf 15101272217)) (node (node (lf 46732801122323) (lf 64878166081592) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 3408255) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 1269787) (lf 3260675) (lf 1269787) (lf 1269787)) (node (lf 3959840787) (lf 15436144742) (lf 3959840787) (lf 3959840787)) (lf 50033081294923) (lf 59930430971941)) (node (node (lf 87046200935750735069642768) (lf 3457321) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 101717107875993) (lf 138549740404776) (lf 101717107875993) (lf 101717107875993)) (lf 1712209) (lf 13355929156955920744490))) (node (node (node (lf 1417349) (lf 1974385) (lf 1417349) (lf 1417349)) (node (lf 57727649128485) (lf 3490145) (lf 57727649128485) (lf 57727649128485)) (lf 106115691372719) (lf 12765570287955624935450)) (node (node (lf 117110136348821) (lf 208915598770236) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 12214255621) (lf 7449485359) (lf 7449485359)) (lf 11953868503918561476612) (lf 17114587343)) (node (node (lf 2214830101) (lf 3195149) (lf 2214830101) (lf 2214830101)) (node (lf 103366442524836) (lf 12215001142) (lf 103366442524836) (lf 103366442524836)) (lf 1053955576194228418) (lf 61029942616163)) (node (node (lf 6644080675) (lf 3473717) (lf 6644080675) (lf 6644080675)) (node (lf 11584834534455804051482) (lf 116560447045686) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 8855446076609906966672) (lf 68727060930637)))) (node (node (node (node (lf 548899) (lf 139104127590573) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 3522881) (lf 95119098552483) (lf 95119098552483)) (node (lf 95507501207548606221221916) (lf 119859653066816) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 12544200349672429617172)) (node (node (lf 1433759) (lf 141303419347121) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 3285391) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738221944865) (lf 68725987057693)) (node (node (lf 1253401) (lf 17249067199) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 16912449541) (lf 35737416622121) (lf 35737416622121)) (lf 1630403) (lf 141302345490641)) (node (node (lf 2214846487) (lf 3408153) (lf 2214846487) (lf 2214846487)) (node (lf 104465954168982) (lf 16912621692) (lf 104465954168982) (lf 104465954168982)) (lf 14832771277) (lf 7047274597))) (node (node (node (lf 565253) (lf 61030076833871) (lf 565253) (lf 565253)) (node (lf 56627600613411) (lf 3342667) (lf 56627600613411) (lf 56627600613411)) (node (lf 9298023808194401697964) (lf 123159932829786) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 122060287819926)) (node (node (lf 5570224147) (lf 1666396739890462770) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064422562) (lf 3449251) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728441) (lf 139103322218701)) (node (node (lf 101715094462613) (lf 141304224555201) (lf 101715094462613) (lf 101715094462613)) (node (lf 132504104607913) (lf 12483354682) (lf 132504104607913) (lf 132504104607913)) (lf 14027366537) (lf 6913024067)) (node (node (lf 14966579351) (lf 3195173) (lf 14966579351) (lf 14966579351)) (node (lf 4362543157) (lf 139648178307096) (lf 4362543157) (lf 4362543157)) (lf 100949364644900102929465414) (lf 132506789388457))) (node (node (node (lf 6198790635083801870468) (lf 131407411994831) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875298467) (lf 3227993) (lf 127005875298467) (lf 127005875298467)) (node (lf 69823216705591) (lf 138553766936676) (lf 69823216705591) (lf 69823216705591)) (lf 14564368537)) (node (node (lf 46732801187861) (lf 2072795) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 3539327) (lf 15906218155) (lf 15906218155)) (lf 5033746499) (lf 12913153249393756454942)) (node (node (lf 10404224882845128286226) (lf 3416479) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661834773) (lf 16107233392) (lf 33538661834773) (lf 33538661834773)) (lf 58829174300739) (lf 13134550210374361710628)) (node (node (lf 106113677893785) (lf 3244331) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288604825) (lf 105565196386356) (lf 106115288604825) (lf 106115288604825)) (lf 12396644407632502292496) (lf 1941613))) (node (node (node (lf 1679533) (lf 13577312605488510992464) (lf 1679533) (lf 1679533)) (node (lf 89464347790445215167578120) (lf 3375461) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 140200686117023) (lf 14967070875)) (node (node (lf 7822230220957885309060) (lf 17249050861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 12885426181) (lf 4228243495) (lf 4228243495)) (lf 13758931139) (lf 53332690051161)) (node (node (lf 6241361941) (lf 3326221) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163456660) (lf 12886089792) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 61029808136231)) (node (node (lf 6644129827) (lf 3408183) (lf 6644129827) (lf 6644129827)) (node (lf 855787295844155546) (lf 126456051843126) (lf 855787295844155546) (lf 855787295844155546)) (lf 6107586627) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1597573) (lf 9298240007368015970476) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 3539267) (lf 125906229436579) (lf 125906229436579)) (node (lf 139101174472891) (lf 128655746220096) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315076)) (node (node (lf 139273) (lf 9445818464107210014928) (lf 139273) (lf 139273)) (node (lf 58827831894059) (lf 3408241) (lf 58827831894059) (lf 58827831894059)) (lf 11806208974138999439392) (lf 123709890978005)) (node (node (lf 31338296188949) (lf 17114718399) (lf 31338296188949) (lf 31338296188949)) (node (lf 62126769446953) (lf 139271) (lf 62126769446953) (lf 62126769446953)) (lf 1892551) (lf 123709890896033)) (node (node (lf 4228112411) (lf 3195163) (lf 4228112411) (lf 4228112411)) (node (lf 1515577) (lf 98966247473176) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 7047274537))) (node (node (node (lf 1613957) (lf 69826438291503) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 3178833) (lf 56628540203047) (lf 56628540203047)) (node (lf 9298023808193998979228) (lf 131956025983066) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 53332287332377)) (node (node (lf 10134659219) (lf 8523800679) (lf 10134659219) (lf 10134659219)) (node (lf 4094009387) (lf 3391869) (lf 4094009387) (lf 4094009387)) (lf 106115288670369) (lf 8265136760400524181660)) (node (node (lf 119307280490633) (lf 1157564759124213952) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691421747) (lf 14228185172) (lf 3691421747) (lf 3691421747)) (lf 15638143185) (lf 106993846205060452603936802)) (node (node (lf 35736342749209) (lf 3162407) (lf 35736342749209) (lf 35736342749209)) (node (lf 4362543145) (lf 105564391079976) (lf 4362543145) (lf 4362543145)) (lf 16040730831) (lf 1925227))) (node (node (node (lf 368669) (lf 140203773452495) (lf 368669) (lf 368669)) (node (lf 8486322024707295297670) (lf 3440987) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216672799) (lf 138553901154406) (lf 69823216672799) (lf 69823216672799)) (lf 52233044189211)) (node (node (lf 99516071190675) (lf 2089147) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 1089553) (lf 12684992677) (lf 12684992677)) (lf 97322144410151951708749891) (lf 15101321423)) (node (node (lf 837756402579759250) (lf 3547567) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11363464596172608782372) (lf 17046757502) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 7084274890716363292816) (lf 3178801) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (lf 132505178595533) (lf 68726792478821))) (node (node (node (lf 647185) (lf 13577312604388730732592) (lf 647185) (lf 647185)) (node (lf 97318121824421) (lf 3539301) (lf 97318121824421) (lf 97318121824421)) (lf 140200551833775) (lf 53332555817037)) (node (node (lf 10256632915856606773254) (lf 16980484285) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702695) (lf 14630469637) (lf 11879702695) (lf 11879702695)) (lf 125907840311491) (lf 53332689952801)) (node (node (lf 10537361557) (lf 3260687) (lf 10537361557) (lf 10537361557)) (node (lf 34638441930791) (lf 14630920282) (lf 34638441930791) (lf 34638441930791)) (lf 5436448837) (lf 108203214782563847118569510)) (node (node (lf 11476983971) (lf 3359035) (lf 11476983971) (lf 11476983971)) (node (lf 33539064504365) (lf 139650191573046) (lf 33539064504365) (lf 33539064504365)) (lf 51133264076883) (lf 132507057873069)))) (node (node (node (node (lf 1335443) (lf 69826572574827) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 3293509) (lf 125906229502117) (lf 125906229502117)) (node (lf 106115557138605) (lf 119860995244116) (lf 106115557138605) (lf 106115557138605)) (lf 120960574849172)) (node (node (lf 1187977) (lf 9445818464106941382832) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 3539313) (lf 96218878664867) (lf 96218878664867)) (lf 141300197744829) (lf 121510733455565)) (node (node (lf 84626873552489231146975240) (lf 141304359002353) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783085) (lf 10201653272) (lf 106114751783085) (lf 106114751783085)) (lf 15503843527) (lf 9445746397716005126304)) (node (node (lf 10805829787) (lf 3178785) (lf 10805829787) (lf 10805829787)) (node (lf 3825655861) (lf 116558433779736) (lf 3825655861) (lf 3825655861)) (lf 6376005711) (lf 7584161833))) (node (node (node (lf 581639) (lf 132507192090831) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 3227987) (lf 96218610196643) (lf 96218610196643)) (node (lf 35738356244511) (lf 126458870415456) (lf 35738356244511) (lf 35738356244511)) (lf 15101272277)) (node (node (lf 1220629) (lf 7047159865) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 3506557) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 1826911)) (node (node (lf 7969822190145161576596) (lf 3187075) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3959873587) (lf 15033491552) (lf 3959873587) (lf 3959873587)) (lf 1044953874094915720) (lf 57731139264549)) (node (node (lf 53328528777241) (lf 3326247) (lf 53328528777241) (lf 53328528777241)) (node (lf 101717107974313) (lf 125355600674856) (lf 101717107974313) (lf 101717107974313)) (lf 14966972615) (lf 58830516477995))) (node (node (node (lf 1286289) (lf 8855513644349823500462) (lf 1286289) (lf 1286289)) (node (lf 57727112241189) (lf 3342687) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691405495) (lf 139653681234026) (lf 106115691405495) (lf 106115691405495)) (lf 52232909905947)) (node (node (lf 117110136283283) (lf 1144052859522465978) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 11274616837) (lf 1433647) (lf 1433647)) (lf 111063963566275) (lf 140202833862815)) (node (node (lf 1286173) (lf 3227913) (lf 1286173) (lf 1286173)) (node (lf 11363464596172608667668) (lf 11275477032) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 1335331) (lf 3326257) (lf 1335331) (lf 1335331)) (node (lf 33539064487963) (lf 138550545711156) (lf 33539064487963) (lf 33539064487963)) (lf 15101206733) (lf 68726792478765))) (node (node (node (lf 647199) (lf 132507192074449) (lf 647199) (lf 647199)) (node (lf 101716705222823) (lf 3457383) (lf 101716705222823) (lf 101716705222823)) (lf 9371810785588751548574) (lf 68725718605909)) (node (node (lf 100615985504407) (lf 2089087) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819226795) (lf 15301640197) (lf 12819226795) (lf 12819226795)) (lf 15369674949) (lf 12986944728738600517664)) (node (node (lf 12684894365) (lf 3178773) (lf 12684894365) (lf 12684894365)) (node (lf 93696104703966975552176150) (lf 15302008932) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315497029) (lf 130857454854342)) (node (node (lf 55528088969251) (lf 3277117) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723570860061) (lf 123157785346106) (lf 68723570860061) (lf 68723570860061)) (lf 51132995624981) (lf 139104127639757))))) (node (node (node (node (node (lf 286727) (lf 139104396091597) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 3375425) (lf 55528894341157) (lf 55528894341157)) (node (lf 68723839311901) (lf 138550948364346) (lf 68723839311901) (lf 68723839311901)) (lf 12544200349672429731860)) (node (node (lf 1302663) (lf 141303419347177) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 3506539) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356260913) (lf 68725987057749)) (node (node (lf 12282159251) (lf 14093884494345342271550) (lf 12282159251) (lf 12282159251)) (node (lf 8781505959783715651750) (lf 15704563818) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1468216364241534982) (lf 141302345490653)) (node (node (lf 8117414157133615939732) (lf 3326229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101717107859607) (lf 16107044881) (lf 101717107859607) (lf 101717107859607)) (lf 14832738507) (lf 130857387475110))) (node (node (node (lf 73733) (lf 69826572574799) (lf 73733) (lf 73733)) (node (lf 8412526040113757855876) (lf 3342663) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139100905971885) (lf 131955623329876) (lf 139100905971885) (lf 139100905971885)) (lf 14899937478)) (node (node (lf 1812111379) (lf 811091) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 3506547) (lf 837765199746654370) (lf 837765199746654370)) (lf 141300197744817) (lf 123709890928845)) (node (node (lf 84628054252200188107194376) (lf 141304358772929) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751766697) (lf 12214255623) (lf 106114751766697) (lf 106114751766697)) (lf 14027382921) (lf 6778806339)) (node (node (lf 12819095707) (lf 3359011) (lf 12819095707) (lf 12819095707)) (node (lf 3825655833) (lf 128653061865496) (lf 3825655833) (lf 3825655833)) (lf 6375989319) (lf 132506789404841))) (node (node (node (lf 9739988966106397196292) (lf 140203907735759) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 3473749) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823350956063) (lf 126459138850916) (lf 69823350956063) (lf 69823350956063)) (lf 1777817)) (node (node (lf 29139004497941) (lf 6980042808) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 3441023) (lf 11879686315) (lf 11879686315)) (lf 1597507) (lf 69825498701855)) (node (node (lf 50031738724379) (lf 3293443) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 15704342535) (lf 1482805) (lf 1482805)) (lf 50032947060803) (lf 57731139018789)) (node (node (lf 106113677910169) (lf 3522857) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115288703145) (lf 139649252048936) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412365) (lf 13355938164155175485482))) (node (node (node (lf 1679493) (lf 62129856946281) (lf 1679493) (lf 1679493)) (node (lf 57727649128457) (lf 3514795) (lf 57727649128457) (lf 57727649128457)) (lf 106115691372703) (lf 12765561280206010400794)) (node (node (lf 6641530511650192507012) (lf 208915598639164) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 12214902838) (lf 3154468903) (lf 3154468903)) (lf 11953940561512599404548) (lf 17114587295)) (node (node (lf 4093911069) (lf 3244301) (lf 4093911069) (lf 4093911069)) (node (lf 103366442524820) (lf 12482723857) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173398221003) (lf 57731273482279)) (node (node (lf 2886000675) (lf 3506485) (lf 2886000675) (lf 2886000675)) (node (lf 11584834534455803985946) (lf 119858981978166) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 6107603027) (lf 68727060930605)))) (node (node (node (node (lf 9518817198302440767492) (lf 9298240007368016167116) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517145063587) (lf 3547567) (lf 99517145063587) (lf 99517145063587)) (node (lf 106115557187765) (lf 123158187999296) (lf 106115557187765) (lf 106115557187765)) (lf 121510599237829)) (node (node (lf 1695903) (lf 132507057660081) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 3309935) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 11806208975238779568176) (lf 68725718556749)) (node (node (lf 18143619768341) (lf 141304358887647) (lf 18143619768341) (lf 18143619768341)) (node (lf 35737416605737) (lf 16912523388) (lf 35737416605737) (lf 35737416605737)) (lf 15503777987) (lf 123710025113761)) (node (node (lf 4228128799) (lf 3424537) (lf 4228128799) (lf 4228128799)) (node (lf 101167352037526) (lf 17046683665) (lf 101167352037526) (lf 101167352037526)) (lf 15906513101) (lf 57731273498665))) (node (node (node (lf 1122437) (lf 69826438324303) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 3457357) (lf 56628003282983) (lf 56628003282983)) (node (lf 9298023808194401697948) (lf 125358956118106) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 14899789974)) (node (node (lf 3422773267) (lf 1040503) (lf 3422773267) (lf 3422773267)) (node (lf 1417261) (lf 3187075) (lf 1417261) (lf 1417261)) (lf 106115557105825) (lf 139103322218653)) (node (node (lf 88520954929289) (lf 141303419248833) (lf 88520954929289) (lf 88520954929289)) (node (lf 7084346957107568115856) (lf 12885426183) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 15638143173) (lf 6913024035)) (node (node (lf 14966841503) (lf 3227941) (lf 14966841503) (lf 14966841503)) (node (lf 31339638497305) (lf 98967321215016) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 15638241449))) (node (node (node (lf 237585) (lf 131407411994799) (lf 237585) (lf 237585)) (node (lf 127005875364007) (lf 3277145) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823216705583) (lf 139653278580836) (lf 69823216705583) (lf 69823216705583)) (lf 15101272217)) (node (node (lf 83417800140907063963435012) (lf 2072763) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 1089543) (lf 11879686309) (lf 11879686309)) (lf 5570617411) (lf 15101321435)) (node (node (lf 10404368998033204142098) (lf 3449251) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 29140480991253) (lf 16912449543) (lf 29140480991253) (lf 29140480991253)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 123705863938201) (lf 3260715) (lf 123705863938201) (lf 123705863938201)) (node (lf 864792845495992488) (lf 116560312827956) (lf 864792845495992488) (lf 864792845495992488)) (lf 12396716465226540220432) (lf 62129722712165))) (node (node (node (lf 918828892453732484) (lf 13577312605488510992432) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 89464347826474012186542088) (lf 3391845) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 105015911309487) (lf 999920078253801626)) (node (node (lf 1237015) (lf 17249050845) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 12885991488) (lf 7449468967) (lf 7449468967)) (lf 14295802051) (lf 53332690051153)) (node (node (lf 6241624093) (lf 3162383) (lf 6241624093) (lf 6241624093)) (node (lf 1499191) (lf 14227767313) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 108203214782563847118798918)) (node (node (lf 87650737709102135901454371) (lf 3424567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1548349) (lf 128655075131446) (lf 1548349) (lf 1548349)) (lf 6107586579) (lf 132507057873125)))) (node (node (node (node (lf 1204359) (lf 9298226494919463764140) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 3178821) (lf 99517413531813) (lf 99517413531813)) (node (lf 103916399665325) (lf 131954281152576) (lf 103916399665325) (lf 103916399665325)) (lf 990910679573102740)) (node (node (lf 270353) (lf 9445818464107210014896) (lf 270353) (lf 270353)) (node (lf 58827831861283) (lf 3441009) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421881) (lf 123709890977997)) (node (node (lf 48930482233365) (lf 17114587327) (lf 48930482233365) (lf 48930482233365)) (node (lf 91880723694654925561987088) (lf 1187847) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 13893165251) (lf 9445746397716005191888)) (node (node (lf 6375596059) (lf 3244315) (lf 6375596059) (lf 6375596059)) (node (lf 35737953558581) (lf 100065759117336) (lf 35737953558581) (lf 35737953558581)) (lf 1695823) (lf 7584161893))) (node (node (node (lf 73735) (lf 110620845065368920025317422) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 3211601) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564735) (lf 138553095848026) (lf 1564735) (lf 1564735)) (lf 5973385241)) (node (node (lf 10403094675) (lf 8523800631) (lf 10403094675) (lf 10403094675)) (node (lf 7315234859) (lf 3416479) (lf 7315234859) (lf 7315234859)) (lf 141300197695649) (lf 9298167940976811278492)) (node (node (lf 119309428007061) (lf 1157564758318907584) (lf 119309428007061) (lf 119309428007061)) (node (lf 3959857203) (lf 14630469639) (lf 3959857203) (lf 3959857203)) (lf 1044953874766020804) (lf 1876069)) (node (node (lf 53328528793625) (lf 3211559) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362543129) (lf 116559507521576) (lf 4362543129) (lf 4362543129)) (lf 13893198023) (lf 59930565173323))) (node (node (node (lf 630813) (lf 140203773452463) (lf 630813) (lf 630813)) (node (lf 1384489) (lf 3490139) (lf 1384489) (lf 1384489)) (node (lf 96111964126363120197550110) (lf 139653412798566) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 51133398278219)) (node (node (lf 117108257235091) (lf 1925339) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 1187973) (lf 15906218149) (lf 15906218149)) (lf 13356277955) (lf 17114603743)) (node (node (lf 981871590655615122) (lf 3383707) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782356) (lf 10200743953) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 113813212455107) (lf 130307497435301)) (node (node (lf 8264866511433774596240) (lf 3211569) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 34638710399019) (lf 126455917625396) (lf 34638710399019) (lf 34638710399019)) (lf 15101206735) (lf 59930565189709))) (node (node (node (lf 253959) (lf 141303419363565) (lf 253959) (lf 253959)) (node (lf 101716168335525) (lf 3359079) (lf 101716168335525) (lf 101716168335525)) (lf 140200551833759) (lf 68725987057755)) (node (node (lf 87421443301523) (lf 16980353213) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 14630821978) (lf 12819243183) (lf 12819243183)) (lf 125908377182403) (lf 53332555800657)) (node (node (lf 12684861595) (lf 3293455) (lf 12684861595) (lf 12684861595)) (node (lf 30239992635415) (lf 15033171985) (lf 30239992635415) (lf 30239992635415)) (lf 6241787981) (lf 108203214782563297027211302)) (node (node (lf 93469629776035) (lf 3391803) (lf 93469629776035) (lf 93469629776035)) (node (lf 33539064504349) (lf 105565599039546) (lf 33539064504349) (lf 33539064504349)) (lf 48933972369477) (lf 139104127639781)))) (node (node (node (node (lf 1597587) (lf 62129856929871) (lf 1597587) (lf 1597587)) (node (lf 6641602578041397330052) (lf 3342661) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 106115557138589) (lf 123159530176596) (lf 106115557138589) (lf 106115557138589)) (lf 990910679573102740)) (node (node (lf 1319057) (lf 9445818463007429755056) (lf 1319057) (lf 1319057)) (node (lf 102815948431523) (lf 3359091) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 139103053766869)) (node (node (lf 84628054144109948558278664) (lf 141304359002337) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 132503030849709) (lf 11274616839) (lf 132503030849709) (lf 132503030849709)) (lf 15637995717) (lf 9445746397715736690848)) (node (node (lf 10805829783) (lf 3211553) (lf 10805829783) (lf 10805829783)) (node (lf 35737953558569) (lf 119856968712216) (lf 35737953558569) (lf 35737953558569)) (lf 7449747535) (lf 132506789404901))) (node (node (node (lf 1122439) (lf 132507192090799) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 3277139) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823350956091) (lf 128657893703776) (lf 69823350956091) (lf 69823350956091)) (lf 1777877)) (node (node (lf 29138736029715) (lf 7919698008) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 3539325) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 53332690034767)) (node (node (lf 7969822186296669536392) (lf 3195139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3691405347) (lf 15301640199) (lf 3691405347) (lf 3691405347)) (lf 1044953874766020744) (lf 59930162520133)) (node (node (lf 53330676293661) (lf 3375401) (lf 53330676293661) (lf 53330676293661)) (node (lf 101717107974297) (lf 126455112319016) (lf 101717107974297) (lf 101717107974297)) (lf 16040714439) (lf 13355938164705535475786))) (node (node (node (lf 1417361) (lf 9372026984762365821102) (lf 1417361) (lf 1417361)) (node (lf 31339370061863) (lf 3375457) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115691405487) (lf 138554572243056) (lf 106115691405487) (lf 106115691405487)) (lf 50033349713947)) (node (node (lf 99516339658901) (lf 2072701) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 11275378728) (lf 3288719403) (lf 3288719403)) (lf 1613893) (lf 14967070927)) (node (node (lf 2214830107) (lf 3293449) (lf 2214830107) (lf 2214830107)) (node (lf 103916265447573) (lf 12080021521) (lf 103916265447573) (lf 103916265447573)) (lf 129207314800843) (lf 127558718357668)) (node (node (lf 2617548835) (lf 3375413) (lf 2617548835) (lf 2617548835)) (node (lf 34638576115755) (lf 139650057355316) (lf 34638576115755) (lf 34638576115755)) (lf 16174948557) (lf 68727060930661))) (node (node (node (lf 9961593105864873607174) (lf 132507192074417) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318121824393) (lf 3539303) (lf 97318121824393) (lf 97318121824393)) (lf 9371810785588751483038) (lf 51133398294557)) (node (node (lf 10671562903) (lf 1720444884563640414) (lf 10671562903) (lf 10671562903)) (node (lf 16040452267) (lf 15301910628) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 12986944728738600452128)) (node (node (lf 14832378013) (lf 3195157) (lf 14832378013) (lf 14832378013)) (node (lf 93696104730989123407757334) (lf 15435874321) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315628109) (lf 130857454854310)) (node (node (lf 55528894275619) (lf 3162431) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738221977645) (lf 125356808634426) (lf 35738221977645) (lf 35738221977645)) (lf 51133264076869) (lf 139104127639725))))) (node (node (node (node (node (lf 286739) (lf 139104396091565) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 3408193) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570810925) (lf 139650460008506) (lf 68723570810925) (lf 68723570810925)) (lf 12544182333624451366932)) (node (node (lf 1433735) (lf 132507057856689) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 3309933) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356228129) (lf 53332555767837)) (node (node (lf 12282224791) (lf 17249067247) (lf 12282224791) (lf 12282224791)) (node (lf 1450033) (lf 16107044869) (lf 1450033) (lf 1450033)) (lf 1468229558381068294) (lf 141302345490649)) (node (node (lf 1302559) (lf 3211543) (lf 1302559) (lf 1302559)) (node (lf 105015642742935) (lf 16107315312) (lf 105015642742935) (lf 105015642742935)) (lf 15906480331) (lf 1908841))) (node (node (node (lf 172037) (lf 69826572574767) (lf 172037) (lf 172037)) (node (lf 1368103) (lf 3162443) (lf 1368103) (lf 1368103)) (node (lf 139100905971869) (lf 138552693194836) (lf 139100905971869) (lf 139100905971869)) (lf 14899937430)) (node (node (lf 3422724115) (lf 811059) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 3539315) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115557171377) (lf 139103322218709)) (node (node (lf 88520954929301) (lf 141304224686305) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 12214919222) (lf 132503030833321) (lf 132503030833321)) (lf 14564253833) (lf 6778806307)) (node (node (lf 14966579355) (lf 3522851) (lf 14966579355) (lf 14966579355)) (node (lf 35737953542185) (lf 131951596797976) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 15638257833))) (node (node (node (lf 9740061023700435124228) (lf 140203907735727) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 100617059360931) (lf 3490133) (lf 100617059360931) (lf 100617059360931)) (node (lf 34638576148527) (lf 128658162139236) (lf 34638576148527) (lf 34638576148527)) (lf 15101272277)) (node (node (lf 46731190542357) (lf 2089213) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 3473791) (lf 11611234469) (lf 11611234469)) (lf 4765294659) (lf 69825364451407)) (node (node (lf 50031738740763) (lf 3326211) (lf 50031738740763) (lf 50031738740763)) (node (lf 31339638579237) (lf 15704580202) (lf 31339638579237) (lf 31339638579237)) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 123705863954585) (lf 3162411) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288703129) (lf 100067638165556) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783) (lf 131407546245291))) (node (node (node (lf 1417373) (lf 62129722695729) (lf 1417373) (lf 1417373)) (node (lf 89462576903014139050622984) (lf 3309923) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200686117047) (lf 12765570287405265141786)) (node (node (lf 7822122132367603810436) (lf 1711436585126035516) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 12482723845) (lf 4228243499) (lf 4228243499)) (lf 11953940565910645915652) (lf 9371954918371161129118)) (node (node (lf 6241394717) (lf 3260685) (lf 6241394717) (lf 6241394717)) (node (lf 101167217803412) (lf 12483436602) (lf 101167217803412) (lf 101167217803412)) (lf 1053962173263995074) (lf 61029942616103)) (node (node (lf 3422871587) (lf 3522869) (lf 3422871587) (lf 3422871587)) (node (lf 11584825526706189451290) (lf 123157516910646) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933443) (lf 68726792429645)))) (node (node (node (node (lf 1204357) (lf 9298240007368016167084) (lf 1204357) (lf 1204357)) (node (lf 125905424130211) (lf 3424579) (lf 125905424130211) (lf 125905424130211)) (node (lf 106115557187757) (lf 125357211287616) (lf 106115557187757) (lf 106115557187757)) (lf 119311307415701)) (node (node (lf 1695919) (lf 141303419314353) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 3342703) (lf 1400875) (lf 1400875)) (lf 11806208975238779568160) (lf 68725718556701)) (node (node (lf 48929945346069) (lf 141304358756543) (lf 48929945346069) (lf 48929945346069)) (node (lf 62125695672361) (lf 17046683653) (lf 62125695672361) (lf 62125695672361)) (lf 1695943) (lf 141302345490593)) (node (node (lf 6375612447) (lf 3490073) (lf 6375612447) (lf 6375612447)) (node (lf 855785096552431766) (lf 17046839422) (lf 855785096552431766) (lf 855785096552431766)) (lf 14832738501) (lf 7584161895))) (node (node (node (lf 1220741) (lf 69826438324271) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 3408207) (lf 56628540153895) (lf 56628540153895)) (node (lf 9298023808194401632412) (lf 126458467762266) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1777753)) (node (node (lf 5570256915) (lf 974951) (lf 5570256915) (lf 5570256915)) (node (lf 3288703019) (lf 3219847) (lf 3288703019) (lf 3288703019)) (lf 141300197728433) (lf 139103053717709)) (node (node (lf 88520954912905) (lf 1157564759124345056) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855234388183685070992) (lf 12886007872) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14564237449) (lf 7181459523)) (node (node (lf 8191210140627843104918) (lf 3309861) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3825639465) (lf 100066832859176) (lf 3825639465) (lf 3825639465)) (lf 14027448519) (lf 16175145129))) (node (node (node (lf 368657) (lf 140203773485263) (lf 368657) (lf 368657)) (node (lf 6715398561535624495238) (lf 3359067) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823216705567) (lf 128658296356966) (lf 69823216705567) (lf 69823216705567)) (lf 1794139)) (node (node (lf 83418980732527781374738436) (lf 2089195) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 1106053) (lf 12685025453) (lf 12685025453)) (lf 5570650179) (lf 123710025195727)) (node (node (lf 102814874558611) (lf 3482023) (lf 102814874558611) (lf 102814874558611)) (node (lf 33538930286629) (lf 16912539772) (lf 33538930286629) (lf 33538930286629)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 123708011454621) (lf 3309867) (lf 123708011454621) (lf 123708011454621)) (node (lf 864792845495894168) (lf 119858847760436) (lf 864792845495894168) (lf 864792845495894168)) (lf 14027448525) (lf 68727060930667))) (node (node (node (lf 253969) (lf 13577312605488510795824) (lf 253969) (lf 253969)) (node (lf 89464347826477860678582280) (lf 3424613) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 105015911309471) (lf 1810525)) (node (node (lf 30238247673875) (lf 17249050813) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 14227767301) (lf 7449600047) (lf 7449600047)) (lf 15369543875) (lf 53332690018385)) (node (node (lf 85837127663781805736280084) (lf 3211535) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 34638441930803) (lf 14228267092) (lf 34638441930803) (lf 34638441930803)) (lf 6241755211) (lf 108203214782563847118798886)) (node (node (lf 11208532131) (lf 3473719) (lf 11208532131) (lf 11208532131)) (node (lf 35738222026805) (lf 131953610063926) (lf 35738222026805) (lf 35738222026805)) (lf 12470404363979179180050) (lf 139104396091627)))) (node (node (node (node (lf 1335431) (lf 1957999) (lf 1335431) (lf 1335431)) (node (lf 125905692598437) (lf 3195205) (lf 125905692598437) (lf 125905692598437)) (node (lf 103916399665309) (lf 138551351017536) (lf 103916399665309) (lf 103916399665309)) (lf 120960776315028)) (node (node (lf 401425) (lf 8892402629997261095088) (lf 401425) (lf 401425)) (node (lf 10994520702001000833058) (lf 3457393) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691421873) (lf 139103322218715)) (node (node (lf 48929945329673) (lf 140203773386943) (lf 48929945329673) (lf 48929945329673)) (node (lf 91882494582086001678942224) (lf 1187975) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 127007486173379) (lf 8302034753247350751392)) (node (node (lf 6375596055) (lf 3277083) (lf 6375596055) (lf 6375596055)) (node (lf 31339772813353) (lf 102264782405656) (lf 31339772813353) (lf 31339772813353)) (lf 5436465227) (lf 62129454227497))) (node (node (node (lf 188423) (lf 132507192090855) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 3244369) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 35738356244535) (lf 139652607492186) (lf 35738356244535) (lf 35738356244535)) (lf 6510288921)) (node (node (lf 10403111059) (lf 7986798647) (lf 10403111059) (lf 10403111059)) (node (lf 3288703013) (lf 3441021) (lf 3288703013) (lf 3288703013)) (lf 141300197630113) (lf 9298154428528259072156)) (node (node (lf 6789122479188201341064) (lf 1157563658807279808) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3557187619) (lf 14630838362) (lf 3557187619) (lf 3557187619)) (lf 972891882010476680) (lf 59930430972003)) (node (node (lf 53330676293663) (lf 3227943) (lf 53330676293663) (lf 53330676293663)) (node (lf 3825541145) (lf 119858042454056) (lf 3825541145) (lf 3825541145)) (lf 14966972619) (lf 59930565173291))) (node (node (node (lf 630829) (lf 9372026984762366017742) (lf 630829) (lf 630829)) (node (lf 26940786663461) (lf 3277149) (lf 26940786663461) (lf 26940786663461)) (node (lf 96114251527134608856825886) (lf 131957099724906) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 51133398278171)) (node (node (lf 99516339626131) (lf 1925307) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 10200743941) (lf 15906349229) (lf 15906349229)) (lf 13624713411) (lf 15101321375)) (node (node (lf 981886983952629915) (lf 3178761) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363446580124630417428) (lf 10201735192) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 129757943210180)) (node (node (lf 8265006124671624773776) (lf 3244337) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 34638710399003) (lf 128654940913716) (lf 34638710399003) (lf 34638710399003)) (lf 16174948559) (lf 59930565189677))) (node (node (node (lf 385031) (lf 132507192107217) (lf 385031) (lf 385031)) (node (lf 92919941079177) (lf 3408231) (lf 92919941079177) (lf 92919941079177)) (lf 7084410014100092207262) (lf 53332555816989)) (node (node (lf 100615582834835) (lf 141304224653533) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040468655) (lf 15033171973) (lf 16040468655) (lf 16040468655)) (lf 14295867589) (lf 53332555800609)) (node (node (lf 14832345243) (lf 3326223) (lf 14832345243) (lf 14832345243)) (node (lf 93696104730989123407855654) (lf 15033573472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 7315529805) (lf 131407277777063)) (node (node (lf 1351717) (lf 3440955) (lf 1351717) (lf 1351717)) (node (lf 68723570860085) (lf 116560715481146) (lf 68723570860085) (lf 68723570860085)) (lf 48933972369429) (lf 130307900350669)))) (node (node (node (node (lf 1597603) (lf 69826572574823) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 3162439) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 139101174472885) (lf 125358553464916) (lf 139101174472885) (lf 139101174472885)) (lf 14967054487)) (node (node (lf 1450129) (lf 974947) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 3391859) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389089) (lf 121510733455517)) (node (node (lf 84628054252200188107210772) (lf 141304359002305) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 106114751783081) (lf 11275395112) (lf 106114751783081) (lf 106114751783081)) (lf 13356277897) (lf 9445746396616225063072)) (node (node (lf 12819112095) (lf 3244321) (lf 12819112095) (lf 12819112095)) (node (lf 35737953558553) (lf 123155503644696) (lf 35737953558553) (lf 35737953558553)) (lf 5302214727) (lf 15638257893))) (node (node (node (lf 1237127) (lf 140203907735783) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 3375445) (lf 127004935774371) (lf 127004935774371)) (node (lf 35738356211743) (lf 131956428636256) (lf 35738356211743) (lf 35738356211743)) (lf 14564368537)) (node (node (lf 46730922074131) (lf 7919697976) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 3359103) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595480224) (lf 69825498701915)) (node (node (lf 7969822190145161576584) (lf 3219847) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3691405331) (lf 15301927012) (lf 3691405331) (lf 3691405331)) (lf 1044953874766004360) (lf 59930162520101)) (node (node (lf 53330676293657) (lf 3408169) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288719529) (lf 128654135607336) (lf 106115288719529) (lf 106115288719529)) (lf 16040845519) (lf 13355938164705535475754))) (node (node (node (lf 1679505) (lf 9372026984762097385646) (lf 1679505) (lf 1679505)) (node (lf 57727649128487) (lf 3408225) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405471) (lf 139654083887216) (lf 106115691405471) (lf 106115691405471)) (lf 12765570287955625001034)) (node (node (lf 117108525703317) (lf 68726792364093) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 12080021509) (lf 3288719399) (lf 3288719399)) (lf 55531042021443) (lf 17114587355)) (node (node (lf 1946378261) (lf 3326217) (lf 1946378261) (lf 1946378261)) (node (lf 101716973625493) (lf 12080783412) (lf 101716973625493) (lf 101716973625493)) (lf 129207314768067) (lf 129757741613220)) (node (node (lf 2885984291) (lf 3391797) (lf 2885984291) (lf 2885984291)) (node (lf 34638576115739) (lf 102266795671606) (lf 34638576115739) (lf 34638576115739)) (lf 132506252353741) (lf 62129722662989))) (node (node (node (lf 1302673) (lf 141303419363537) (lf 1302673) (lf 1302673)) (node (lf 101716168335497) (lf 3359083) (lf 101716168335497) (lf 101716168335497)) (lf 9371810785588483047582) (lf 68725718605901)) (node (node (lf 12282175639) (lf 1720444884563640382) (lf 12282175639) (lf 12282175639)) (node (lf 12819226791) (lf 15435874309) (lf 12819226791) (lf 12819226791)) (lf 8412670172895966150788) (lf 12986944728738332016672)) (node (node (lf 12684861589) (lf 3227925) (lf 12684861589) (lf 12684861589)) (node (lf 93696104730988573316399126) (lf 15436226662) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 100344827939109294114947140) (lf 1071984270166769830)) (node (node (lf 29140078370853) (lf 3277119) (lf 29140078370853) (lf 29140078370853)) (node (lf 35738221977629) (lf 126456320278586) (lf 35738221977629) (lf 35738221977629)) (lf 51133264076821) (lf 139104396091621))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x124a729c33306f139463e287bf0ae21542727c8290882333a719c09f013a0eac1cd8e3316d5393606283549c9722bc45e4e4987de123a690c8af1a41391e1d5833507de0d4a675c0a1013e246c6754e458f4e1dea4b0c96100b1390e6b98b8e9c8319145ab4e3f851609145b14e3d8192181271dc7a7076e2d6a71cc3b5118138de146893b8726230249cc93b127138d632086b89c6738bc5b14e318f2a2e1a717c467098138b620088e49c5703241aa4e298e8e29bc4a68e27956e2382546c07d106a25d452c8a8c9c4b0a4414a86610cbe05140a4854f0a8e32a2711c0ff195d388645180c904060eb41ab4e1f8f4633443bd4a27955a289a216c4d70b0613fa215c42d00ce10aa70ec8e51562255455f8c9a9b13177c6c44e1b877e3866122828a9a2b108c68a4e178b1a16243ab4e15908609243be4e13877e0e22708c1cf0d5a1c626ebc51b1bad383e2c9806d0d5a2052706c5191c161dec31688431082041c0484e0b803e14643bd87811086093a704c58f09fd381e421889a9c0b017402f80a1102a2272701c75d15f93806199833517be234c5f945218c4e148431646a3833a06a425f46a18d461a826ffc469108e24626fec8451bf7175c44d4df98796074409f4df78c9a1c726fac41f06c937ce288877a9be30ecc4624def8c7e18a26f6c6d30e2937ae1d988be99a3210c6684de98f461df268ec1d11a39379e19584ba9bcb08ec1444de383de0d8a6f0c23d0719377e45888bc9bbb1e1c45e4ddb8da63766287862a9baf21043bd4dd58c5e23126e9c24b071937463c388be9b9f22c445f4dcd96061f4c57d4dcb915e37263c588be9b8f18bc4604dc595f6370e3cc88be9b831e6c45f4dbf91c236f66828ab09b771d5c47b86129b7322d42208900996332c447e4db799c229aa6dacaff19fa2bea4ffc07d08aa25cc54589fe9b670ec44604db1915a22f26d7c2190f5636b63f687589ad3166c6b44dab878a353a6d4c5130a79369e1e28d1c9b3f00ac0138d9e9b4b10341b14da3878a0cac25c4977874a347a4a4c07d129225da6d0c3f707c529065208ab514bd367e342860a9b3b22cc41888fc9b3720040364d998f2622fa4e2c9531389365e3c58d95915a22fa4e0caab1381364e6828a6a9b2336144724cfd805600a467e4d8f8ffe363627d87569b17201444e4d89900222726b0c8051ac1361e2338d309b0b322c4f04d839916290a6c0c81f1aff1c843b64d7d8e421dc26bdc45b071535e6122877c9aef358c4df4d378052009c69b4d758a261dea6b9c8ad118135c647e8d6f9a0a29726b6c2ff012132c66588abe9ad714043b64d698b3a23f24efcab513bd359e32086269acb1b343134d63956a29b26b0c80700d9263e532898e9abf20a43ba4d5d8d4a356e27b861293d327a45608a049ab3274c4c8caad1321355e48085a911fd355645a88c09aa701f40a6896f13272abc4c94d518aaa136a6a7c32b098135361b0875e9a9713f40364d498f3623126a3c3f111c9270e4a789c29a8b22ac4ee8ac11539350e27886129a83202c0364d3f83e20a9a69ec6bb11f934ee28c862c9a4f22bc6934d39956a2aca69bc33506ad252e4a58a769a6b1afc4804d338d76189a698c3b9071534be2f0871c9a5b18ec36a86269a57248c2604d29915e2302693c79311853496370862c9a4708641b14d218f16230a68fc8b11181347619584c29a370fbc1f04d1992a6279a68bc32b05153456210806c9a270eec1c6495192a2291a688c5010c5129165388a991489343e1ab8d0d948e342e53289e49a132ad45204d079972278a682cac1157d340e3ee8afa9a031b7c3164cff8cea239267ec7210e9526de55489b699f70f844f9c95513e533e641f878299ef144c6764cf58f5233ce27d853e99e3144c3c04a239552288a677c3b919c933b631e862899d720fc44d4ce9924a190436a871c99cf17945774ce5883e130a4e6ca8b1399338e19a83f706a533865608a7499bf1c843a44cdd883601b2086c333157e2b144aa894d13ba28144f68355091e04341bc4cdb85ba0a5a66cca27155a285266bc75d0eb21644401806c999316f46644cd590aa16f40484cd38e461f343df4cd190820242667c8ad11fd333639187d30f79332e5588a7f958229fa664c3030121331e39187c4998b321461d4cc3973e03245e84cc186ee1dbc65fc9ef14f72a6453d4cbd8176181265dc0bb06ad32e64a78a70996f08bc1bb4cb58c5e1892659c3ab117d32c64aa8a3e994f00341028ca68d431a840364caf8c8a18a2656c96f127f016449f8962995720643b7493992720032654c00d194f016449c8aad12c1329656089e899471e543a44ca180fa172c64ecc9d12d9327e3ca88bc993b2ab451947fd8c5e22f23fdc7fd0ff601b264dc8b5089623fa64cc7dd192f10044714c958a261892649c55909b53246006807d127a2abc4b74c8f92de01f2646c3a1117d322e4a68ab699130f0c09f4c8781fe18a2642c78f190722bc45f4c818a2631fe122878098fb1e5445f4c7b89f61d7263cc0e10c3131de3c788bc98eb2f543c78bd898d331a46334c6d87562f82634cc6918da0864639cbe118e30ecc5d74c6f98421e3c6124c6d98d20e8c1d08219176531ae27d861298d30e4c1b18c6798ca2f841d58bc698cb0e6c1d08bca98c7318c622878f1891318e3c5879518a1) (q (ReplayFast.packedGroup 6 0x3bb2777c7a911393bb6391874892e325c403e4eeb8f3a1d5a677ceeb076a0e941d88b6b16c633bc5af4eeb8c9a2d5a774c05b00be18f43594e738142027c3c38e729dcf35bc37d4ee58ffe226271fc3b71c7e2d6a531ca6514c53b8e64a8b7e9da31f3c470494d929a02ec4f083549997332c3df4ecf96de3b1631888c09d871f743a34eb39d662d6a75fcb5701c20f1c0a04eb787ee2392759ce1b16fd33961d08d1e92ab2e0c41c88988e073b8c75b895516c63b147598ec317162e3c67286bb0cde3b4c7678ed10e0618fc5b58ebf16ed3b8e75b8ec51d663b0c5c58b8f19ca1aec33783930c7a3b3e7678b8718fa3b845bd4ecf9ba2028404f8ece9dc3028404d88bf0f0e33ca76fcce115613b76453876e9db72af468c83529db321ac76bcabf1dab2b045484eb79d661c145bb895516c63b147618ce512663b4c75b88c1117e18bc31b8b5707962d6c050809b0f0e1e6429f84fb16f53ade672895516c63b4c76288c10c6e3ada769c09d01360e4c1cd83a516be3b265ab863f01c205024aaceb3171e3b0c5c58ec519ca1aec337808300fe25541c98ebb16d63b443828ec89da3027c04e84c1098610d41f689011d9736f4472495592aa2e1c7598ec317162e3c76286bb0cde028404f88c1117e1e1c7658ecf913a226c3e5881711c23b366de88fc9d9718bc7598ec30e0a24cc5bb8e9b0c6e2d5a4aaceb31d862e2c5c78ec50d7619bc765870512aa3b32763cc8516fd25561c9895516d60efc6e08b5a92ab3b3c4aa8abf12023b1c21e8b669d9f0e4c55888bf1c5a1e6c5af83bb16b53b3604f809d1d9a2afc4aa8ab111ca23841f687cf09862e0c5b588d707e22d9a766c09f013a2404763843516ce130421e8b6a9d973acc041807f1d9319a43734eb79d6e2d5a763ce4111ae2e0a762ceb3115a2e3a761cce5010601fc34e86a70dcd3ade672863d0142027404d8eb69d832064394876c9d7f38e45ab4d1181da344275ec33306a5398e2808e629d6b02ec75a4ebb813a026c1c983a1076a2d8c5ab80ff0c7e04fa75cc0ff1bdd3ade09f81410c46184429b4e398c6e38e21e6c3cd01c20f3a75ac4dd0c313ace02f86df00b61b5446386b49d63137429b4ce580be016c67286d50dbe1aca672c05f00b6339433486b29d5f18c445e4ead84ae21b2755c7cb0e8d3aa62898b7e9d4f18c463b4ea581920d5a751c22f0edd252e11788ab0ede252c54f4ea1958a3a7e55589ec9d3b2b14746caab14f13a2656489510c0533965b78b8f19ca2d7c3818e8916d63a345b1839b1d3a2d5c4568e9f117d18064558a9d12aa277453583570c021d2a74fc0a101361e1c29e85130c462dfc6fc879316b53a764568e9c9d1b22b474a8e9b1d193a7631a88c09d37027404d8e9781fe0f0409f4e95813a026c1c983b11d293a2645686cd16e62dbc2f287031d121aec33783ab1d2e255455f8901087a23345b34ce58d9a2dcc5b787050e063a243378ce49d1f027c04e808100fe33bc24084be99cb2e3c2f28e8f19ca2d8a74cc6351185339667288ad0d76027c04e8e9712aa2afc6dc890116d610d420f84be9d2f3a5c7464ce5813e02741c983a119ca2daa74bca3f0142027404d88bf0f0e14f429f862309ba04e405d86089d1f22b404e809b19de2dac7478e911d2b2d5c749c0ff027d3a4631a8e389d1f0e4c1de8e8d918218d45ab4e8b80b62b5407f810501cd33be04f809d19dd3a2602f805b0d721b3435b4e87813a026c1c983b51d0b04fc5ab4e739136227441f87ff16fe1e2c5bd4e6d8a0214da732c31310d9398e40b876c9c83206c47e435d86ba3902538c8a111790d76317835d1cc629c45c74e3f813e026c1c983a51c7d398e39a8e630f0e1e543c58e649cc7027c04e88bd118a22c41c983b516c62dac23384b89cbf1e544624e5b84961e1271bc24b0f0129c604f809b115a39e446088bd16fe0ed41d283b70f0e2dac5b18e1b16b5253e4568e3886bb2e0c317894f0fa62e2c538836106ba3a0c7314a71929e042c39a862f00ba016c56a8b5f01ca0ec400d8223118a2e0c3e68b870f0e1e2c72f8b7f1c6e2daa4a7c3ed021602ec7368b830e4618bc02d8ad51ce62d7c07583b10c1e0d6c4f1894f14e21d243cc878b16b6396c5bf4e7387da2e0c391836106ba3a0c3a48a6f129a2adc7398e63883e2dac1da8e6311853a0e04f809b0f0e1e641468b5a9c6f398c71b4e819596282e247895392a6282a73fc8290ed939f619d83789917322c5374e79915e39e2736c62f1cda2dac0fb8e631c6e2dfc73cc78b117938de71b88c307260e841d98e7916c538de04f809b0f0e1e6471b8b5a9cc71cd445688af171e2dfc73d88c50f0e1e547314e7b91622d8c4578b7f07260ecc73ccb5b013e026c12282829cef20a43b74e758772130a736c1f71cee2d6c10187991cea2d7c45688b1171e2d8c6c380ff1cd939de04f809b1cee22bc4588b7f16c609141df82829cef027c04d88bd0f0e38da73ac799117939ce5c18e6f171539c61db88c29cdf1f4c4714e6d9cce2d5a735c7230faa13843a34e698c5e399e1db88c49ccb2dfc731cceb170d39864588dc69cbf028404f87cb0fa622744948b8a9cbb1c8c3e687950e8d24f6557893c9cb7028404d87a71cb3144c29c4cad995a01f272bc393118933ae050809f00be017441f8ceb102a225a72ac2bd056e) (ReplayFast.packedGroup 6 0x744326813e9f0b170c29b4a6d94ee29d455a8ac114da2a443a4886d03ee0c1c1414f839eda21ac76aced514e9392e1df8389047a09046bd8e4b0c5e2ccc5b78af101fe041c0828b9b0122008431b8515183a3e0636986248ab7156c26d4f7d925a178444d4e4b877e0e241228c21115e08f41208d7b16662dbc5788e4b0f0e31bc3c58c1f1efa2f346d98b9b01ee01247a680210122142427785d70a713dfe407889c9efb0efc7bdc40d1a453de643688e31a722a4a7bbc06d1eeb13e43ab4d9b87260e6c5e6840d0971203e4018d9a901b2034035880e9ee70eac1cd8c0908b62f8a7b8caad143d3dbe3a4874f0e4a138a7b6c7211166207c3b74f6b848a0e22732c7971cc93da619d844b07c53d9e64d88ff1ecb10f45f04f6384960e427b0c06900ce204223dc5110f0111e623d808b08f13d7e55b8a610d1623940b286fa9db33b6464d4f5d88de33227adc3eb11ae0bf41534f598d621abc0364f578d561ab40364f558956126c1c44f5380d201ac2144f51835a11f27a7c36706c605fc0734f4d88ca03ec1c54f4b91a223646034f49986e234c5fc4f4798020fc46094f4580661d727a1c39d1e830cec79fc43706ed2a7e54f88aa998322dc117872919813cf610787589adb01046b64f3b8642211c44d4f39805e00cc30c4f37859e10a279ac33506662f7a799c1a90c593cc63908723189d25b6556896c9e5f135c2b14db78eda36dc3a34f2d805e05fc6b04f2b805e00cc30d4f29862221ca793c33506a529163018a450e953c963e988e09e470c4c4394f1f8f121d1a78ec8e11b06180a521caab14853c665558a6e931b2aac4c64f11866638b41ca8f229dbf1f746c08edf11c11c46381805b00be3c645c788ad1e3e3c4479288bd0e221ae47898b7f1c6b18f464a47118e06028404e8f1b1d521a4c5b78f19171e22b471a8b870e061c44496862716d603fc78e4f259d521c0c317862701fe2d5c31b863516ee1a4c5b74f119e322e3c45687030142027402d805f1e4a3c9c7888b7f117e2304789862f0e3a1ae2793cf2516c61c0c050809d00b6017c76983a50d7237dc5ab4f2596c63ca47928f119e322e3c45687031e222302792cb631e523c645c788ad1c6a2e1c02d805f16fe3c942208b6b125a3c9c35c4f299c6a2e1c02d805f1da60e8435c892d16d53c9679280ed16c61c0c73086269e4b2dfc5b18f19171e2e2c4568ea90cde3ca45b583a11e4a23645b34f299e322e3c4568e35170e016c02f892d0d723b4c793cf13117d3c966a3833b1e472adc790ce9f06f127c650689f09e3f232c7544f1d9d222d5a78dc6410e393c664688ea89e271e2c5bd863d1e093c463178c949e0f2d5c742c0ff16c538d6742863d1c69377e2338dde9dfb08641414ea7915e3a9a771c3bf098538d675488cb1d0a016c02f8e349bbf377c5b14e858e063c0c742862701fe2d5c7718b7f115e3bf45b7863511793bf6754869316ee3ba631b88bc9dc71c0c64a4e858e063b8c5b18e8511623ba45c58f030e0619bc3128efd171e22fc38180a1013a016c02f8ed307421ae45b589250e393bf65b1881f0a0222c404f809b15aa2c5c45f839307460e941cd8b5b16ae2d7c07c850b00420834141828d044e1eb43b98b7b14ee1f7455a8f069d0b22c4781809d013622fc1c983a51d093ba67818ea90d2e1a745bb8b6f1d5e3b964568f169d531c0c050809d0136016c02f8ee91dca2dec7548b6f0d661adc38e89271dfa24ac5c38b8f16d61e544568e91117e2d5c1c983a11d0e05047458b629d531c0c7748b731dca2dec75486a716ee3c445c38f131e2f231c5c74f138f2a22b435f8c9516fe1c8440f8f169e233ba43818c9516fe3c4c4578ee516f61e2c75489291e222daa789cb7f1dca2dec390878b1d521a9c5bb8ee916e61c0c7898b8f118e3aa2789c8af0d7e3c4c78bc8fd158a2aac53c876d1e2b14043124f138142027c40b882911321fbc5c14f0f9d3a23f2754cb8b0e060284774809d00b6017c35a871d1dca2dec3378ea91e1e2e1c3ee88e1156e2aac53c809f01361e5475d8ed316d62d8c4928e9b171e18945ab88ad0a020edc6c08b5b16fe1e9c70d4f0f925a3aec5b54ea99d521e1c0508ee91dca2dec04d878b1df13c26050809f0f961f4c44b883717053aa63818ee91d5222fa772cee90e06028404e805b00be3b9435a86b70e3a3c247878b8f124a2dac7828f119d7622fa787cee91dca016c02f86b50d6e3c247828f0f16be3a5445f4f0f8e06325447d80a1013a1c7478789310f5233ca787c92d170e2dfc27d8cf30c321eb40708b5b16ae0edc6424e959da63a545b14f0d872622fa785c43507113c263818ea98c4a22bc7544f0795662382782c78719e53c0e050809b0f0e1e3c77ccea90a793b964768ef91dd22dcc38180a1013a016c02f871d0d663b945c38f0319e7028404d8cf29dcb028404f8ee49e071e1c781879f16fd3c0e050809d0e3a2ddc4638b8f103e22bc050809b0d7e23f45628aab14f213ec29b85010eda1ca44648b829e032a6454b4ef99dd2028404d8ef916fe1e7c6d44eff8f3e1d5a77ec91d0e393be60418ef901021d84463885e9df33ba438180a1013a016c02f87ff1df21acc77dc7a91b193be6493871c9def2d6c1e48b5e9dd319047744ef58432342e3d0875c948f291c68583549de710f447f4ef18f9a))) (q (q (ReplayFast.packedGroup 6 0x278453a8d1f0ef232d27f6cb3316de1e54612892d183a3e4c7f94e1f9c962f8c4588fed125a30747fa8b6f16663dfc76d8cd1065612e40ce8e1e9fdb3dfc76d8a1f0f0e235c48388cd125e3f2e7e5885d0a2216fc7f0c6410c493f2e1808cf09f17190429e4f87809205027bfca1f0f0e2dbc5788c211f0e3e2c208840f00da31bc3c5832b0bba3dfc60f4f8b9f0e392c5f18c21116e287c3c38b6f15e231bc3c5832b183e12ec25f8f7707962e6c7c58fec9f0f392c5f18c21116e3b6c7f58a1f0f0e2dbc5788c6f0f16248c494892d10ea307c6148c27183a3ddc7c383ed081a10442078bcd00da0ccc27c875b03ee0d4c4f38a0d157a2b2c4728d1f0dd623f27c3cc21143e1e2c60f8edb18de21d43c38b3316de2bc43ab875909de13e410b820f004201b40a78f5a9db7287c3c38b6f15e23b6c208840f00da35d4637832b20053b6e4668c27143e1e1c76d8e4b17c6234c61488b516662dbc7e5832b063e30946378fc90efa1dec60e827b0a223e1c25e4fcb9c962f8c4698c29116a3b6c50f878709760e4c1e58b9b1aea1e1c6378f7d1fd93b6e7e58edb065630941928a1f0f0e1e5460f88d7119a1df4139875d0eb213e44094fcb9db60cac6378a1e9eef0e4c1cd8fca9db7392c5f188b1143e1e1c5b78af11eee0fb42068413082212c42078bcd184e366c036833320063f84612879511ae307c61184f90f9e1d7447181f71db5401655589e09fc3177444b8591118218bc7f050038f0e2dbc5788c2118de1e2c2ee8c1f101e225a800c6371b653dde7bb8a1f1ffb1e1c6ba4fed9fee30727c3c1c901213dde7f68c291c962f8c4588a1f18de24a44968c27183a3fd460e8a1f18421e2c60f8c6f1c962f8c458878716de2bc425c81b111b23e1c7bb8c1b157e2e6c35f8675158218dc52e86fa95032ad45404fed92463fb27f5cffd06563fac6124fff82e212f27fecffd102e287c3c388d3185235d440b8787184231bc414878b112a308c3f68c1e9fc3144c29a496f9fca20b403e896f155e258c7f087db0fb201627fecfeb184a248c6148817143e1e1c46b8c2310523fee6ba8c209ff322d47fac3931fe93fde31b88c09feb0f2c7f9c8c10c6e2e6a7f8c4ef09b53fbe27c875a9fdb287c3c38d7518dd3fae4698c291036235c6114fe98fe21fcc036496d92da01f27f3c6d912313f963458fe3881223927f0c8e311c21024203868900b13f7e17782ed06ed3f762298fdb8d8a24027ecc0c508120d527ebc16b06a92a464588a9515222aac5608a79157e22fc667839b06e62f347b68f7b183d25a602c8a5912d13f56471886d05720c527e9c1810e2d3f463e788e29f9f19d460d4fcd912a163444d4fcb9ef62f327e4c8d911ae306c61186bf0cea3f1e7208dbd1da129b65b78af114d93f160e784be9f871c8460f4fc1898e3f0249ec93d00193f06436886b062a15cc4ec84e31437296450d4a1f9c962f8c50f88b11e193efe33a8ed09f7b2aa450c4fbb85c20b7c1bb4fb9946a285e5578a169f6f02d40b980e89f6b07c41114fb3809204da7d8c1b109713ebe76b886c9f5b19d44704fab91ae0a9a7d4c39b1b9d3e9e25d84c1082206840ea4f95902e1dea50fca1f1842144c7258be31f2a22c43fe86289f2b3e9c18f8a1f18421e9c2898e4b17c622c47ca8b3316de191402480fd0a7a02442d886249f4f287c6108e4b17c62ccc5b788d3185222d47c98f949c3f144c25c8e1f034218b27c9c7a70a261914024828b0a7a090c314862501fa16c40484a1f9c962f8c45b8f93143d3e9645b82310e5a1dba7d1c5db0e2d3e862c38812896f1914024813d027e02ec25b835703ee0a32536c3ed082610442078c2700da177447187cb1139287e50f8a6c9f0f236446b8c1b18461afc7c1c82911f932762e68c9d00f929b67258be3116e3e5250fcc1f14da2bc40248f87119a309c7c18a1f11a630a27c3c645009204fc0e2813d02f2392c5f188b70ec22ccc25b84b11f0e1ebc145828d03de094c17c88bf07362f3406983eb11b205527c3cf8711a623344974a6d9c962f8c45b8a6d1f273dec7c94f9f89de1d5a53ac3ed095e29d27cec307044e0a2a536ce4b17c622dc7ca8a6d183e234c6148af1009223346138a1f1f07309419587af09760a34145840d081e07bc1114a1f9c962f8c45b8aef16621f7450f8c7d183a0e6c0e88bcd081a12f2536ce4b17c622dc5368f9494eb0d4c0fb828494db307c4698c291c962f8c39088b70ec22ccc5788645009203e45368c2506561ebc146828b03ee089c0f7802104a6142c17c83010a7614f426e842d11121d2c3e48a6b18462b044148a750edd287e40f88b7143e23fc47e8c7d117a0dcc3778f8294db307c4698e4b17c629b47cdc8cd184d3e66285862494db30a432288b716662dbc57887dd14d93e5e1cd8c7c9f2b2e6c1d288be9f272f347c8c39b117d3e3e18382270505287e40f8721158a2b1c7c68aab153228545378a79152e2ab43a38d8110d6287c26385990a0929b640f872101fa012407c8f8f11fa1aec31285010a1e142c6c08091004208ec5364f8f903e1c845628ac715562a645378a79152e1d1c6c0886b09ba14047c24f8d903e1c845628ac715562a645378a79152e1d1c6c0886b0ae6131c2714f8b8bc2073c7bf4f89833605c40ea4f77865601240e5828d101e085c7bb4f878092) (ReplayFast.packedGroup 6 0x10c7ae4e3387823d3270fc91b1ce537fe4918dfe9c2324ac7084e09872638ca66ac04319a903c601b80f08633025c18c4317812e0c5a0e0c0950381070e04a81c2819f009c0674315812e0c52103c029040d0826014820881e700dc0794237807208da11ac039046908e601c82388a0b00ec28245078076141a272c02b09c9138e01584e289cf00ac27345cb8132172a022c0250089173604c85cc808f009402344e9805613a2066c027019937ee1638fb499b70f147bd4cd1806638222f1c0a10bc5039601780e481cf00bc07340e9805e03a2197c09f065d0cb604f832c83a702740e941d9813a0762025c03d009533261578cda83ab02740ea4cb580863322084c03f0211093e020824e81d700bc0754331813e0cc2112c0310449075e04e81d684a7010412942518082094227fc03309fd088e0188222843f00c410f42218062088210ec03104392afe04e8f88956700bc7db4a978b063cba548cf4b1e9110b6019842c943306fc1d4848e896f012409f42b990362b1447f427d990a3082119c27d16662dbc22e845f012212dc11982b9065633443d28dfa857312dc13e845b17c6118461488b516662dbc22e845f01220ae41c983cb093e2e6c50c8c1d0baa2aca50cc8b51fed27b628d8784857330947cd823304fa116c5f1846118522ccc5b7845d08be024421a848307a6286415c8c1f0f423dec7bb8bcd066627b250cc27d08c230a4119845b17c62ccc5b7845d08be024421a848307a60ae460f87a114312a0e76b88fe846708cc61084b704fa116c5f18461185222d45998b6f08ba117c0488a83183a176454b8a91093e2ace460862f0da61c72548ca9716662dbc13e845d08be0244195845b17c6118461488b5152222fc5b78af10f0e1e2c50f880f183d2a5e13e845b17c63dcc1d28bcd173610340e88da6952310440e784c2950709f422d8be308c230a445a8ff504660cac61084b704fa116c5f18461185222d45998b6f08ba117c0488af11506307c7bb87ab1182287c31b880f1736104453cc1cb098529be2df85b11135287e44a85b3113908ce6108c25096e08cc60e8a1f0726321250fcc6f184230947cd827d08c230a440f845b17c62a446428f73074a3ddc5e68b9b183e10340e887dd09860c1c436423398de08cc1c983cb1736258e31b88c4846730846128c6f1f3609f42308c29103e116c5f18435090609545b68aef199e2a445628ac315562ad45378a79156632141198f77183d12de13e8963096e1e945b78b3308be334422e8df30121258e13e84a1096e11846148b3316de117422f809108b62f8c21a89630f423dec7bb8bcd066628644f6c51113d928662888f9493db22d44f3c781044e27861bb8ea111fd258e4b18c1e85731f743ca88b504aa2db457785110f4e3e546678ac515862b1c5558ab5153229bc4f68ab3152e238415c857510d5258e612827d094212dc252845b17c6118461488b516662dbc63e83a51f262e6a15cc7dd11c2238c0b6886d057201644b3896312ca2a2c5578aa913f6275450c840b1faa3dbc199834f1f7512de13e84a108b62f8c2308c2916662dbc22e845f012210d461089e7183e3dec7bb8bcd157e1eac4968c1d066622d42eb8a1f158a2aac4f089ed06f223040768637096e2e6a55fc8b518de22fa4f3c27d18422ccc5b7845d08be02444f3892d183a2a0e3d785d71cf218bc31b850f173628de024853c943f333c480881710521aec35f8c230a1e306c2ae85c093cf30847cd827d08c230a4612881f0e421e2c250845b17c622d45998b6f08ba117c0488595086a2db457788dd0fba24bc6678a9110d63e343748ac5158628645558ab5155229bc5598a370e8e23842bc85ca8467207c45a87891eda1c843ee8cdf1b0208cc3a388e3057a3f02209c78b183d09f64f38413081e2dbc578841100da3dfc50f87871506307c28984f90f0209f41398e1e9507104c1958c250f2a287a536ca991505104e4f3840d179a103c5b78af1082201b42098feb143e1e1c7258be311620e6c4698c291db6307c3ca8c2514da1774558889d158216442c98abf196a347c47e84a90c5e1aec38c8ff918393b6e7bf89e7081e2dbc578841100da287c3c384f9196a144c27c878104ea09fc70fc75b0b1a14e265accb513ce103c5b78af1082201b47bf8a1f0f0e176c53ac51314e932d620984c11efe279c2088b3316de144c7c981d51f4e067431649e79efe3b6c50f878713ce32d4195831f04f6234c23d88d710b932d676d8f7f082612fc4698a1f0f0e387c6128cb511ae3f2a70fcb3316de334435181a11b37144c3164cb5983a392c5f188b1119a234c6138fc91851279e5b78a1f0f0e3dfc2098b3315e212ec25e832b063e0c946128795183e279c0e781c900da024427c85db0a2229d6320853493cf104c25d88d31c962f8c19588b1183a23346148c251f92309a209cf7f1db6287c3c38e4b17c62dbc5788e1f081a104c20884ab0962103c2578bcd00da22c46cd8fed183e13e44f38cb510ea1d5a4f3ce1f08222dbc578840f00da287c7f58edb1efe0fb425584af0826309c7258be3116212c46cd8fed183e13e42068bcd06661e1c49285db18523fcc50689e714ea1de46e385349fe722c455e8acb11ca347c47e866f0c5e1aec38b4cb5984a0ccc61384ab07da24bc424890d18461f3c4718ab71556)) (q (ReplayFast.packedGroup 6 0x402a6b5cd6b17b6363e5e183af1b1e40366cc8c529b1f374445f879b18ba38d467b8dd7207d35ae6b58bad11922f5c6c78bd50f2620a439488fd1b622b1431b8e8d17261db445f85011d723e9a6c7c79f1b1e18bc31b8b931fd713ec67b85130c3204a429d4d8fa01a2eb26b5cfeb1ad6363a807c4fb0c7a403a6c7cd8f0c5e3ce427d8cf3201f184c7ac880b0ead363e45e87930f1e363c5e04d6b9fd6403c5628e8d1bba18bc3c388bf0c6e1ea47d383af17222f0446480ff103e2efc31487291ad5403e3b087a9201d3fae81c8feb087a240456290051c8e07dc63d503787de2ef481b83ab2067391c131848c9fd740e47f590410c5e3ce419a8bbd16fe40cc1d78ac5200a13ec30986191eb202ec405835703ee1d6a7f5d0391fd6410671a8cf71aea16fc81fc1ab0dcd40f63ae875705aa0872819c8fd102e2c045bf8c11201e1ffc449889506523d6470b9032a0770c4c24650398f0e1e7c81bcbbd206b0ebc45f50339a2a23e2818c0ff071540be1f9902d83fe0d4a815c27104de077411c50298c5e3772813c22f1bf540962f685eb028e3242811ca2712c14086013802906ad407e1f688f8a01f23f48078e411052314280ec6710c09406e4a98acaa0333a7c5a9501788960de280ac729105228bc809cac311f9404640b8892a01f403c40f88c918ad403e4648c4ea01b40345ec879b1b6140366c787871b61402e6c78c3ea013037c30e5007889e11346565003819e250c4c04ff9829232a27fac97f12c93fce4648c5a9fdb026404a86fe96e72dcc00c8015002e28ea7f5cf9b17793f76272800d14393f5619a8a2e9f9726244b84fc996663f065178ac29f77251c4d04fb7933a070239cc67115ba2d6c45688fd102e22f43c3879517823edc5308a43141e1ce43014fb78df21bec2e181b1112612f42118d609f6b3ed41d983ab17593ed65d983af17953e9e7d383a3075e2f1a7d3cbad07362eba7cdc3af11812ad61f78ab496a70cec1bb4b3f96a62cfa7cac6e30dca00627c9c5b10b7614f27c6c43707e212327c4c5c90b8e32b27bfc0e3083a0d927bdcf7b175e0edc5ca4f7b874a0e8c5c84f7797da1f4c5f44f73917a22b44588bf29edb310c33a8c369ecb31343cc8bc49ebb06840ea4f4985fa0c040fa424984921e127a2c7a30ef53cbe3cc88c48b6f16ec2db84da9e57019403086b51e5539de021803f0c5137ee39488b31ced360659f8b53166622cc5f54d5f887a112c5f04b5392022ccc7b24b47968e2d3e62d87d318992d2e40c87bc968f316c59d8c4c96873cc43e98746967f2fd46dc8bde96771c8c3a34b1f963e315c3e98c48966f00c47a24b33916a112c4804b2f97fe2fac19d844b07c12cae018802f06cd2c9e27b8536964713b429b4b1f8f9e1f746234b1b987218dc5d04af5987219d46164aab95562bd44704b178c3206043094b0d820a0e2a57ac8e307ee2f4433a8bce95ab010c0208784955b07c45564acf8406338a560c36706ca0b4c10f4aab9556238255ac335155f0e9c1018352955b0b1c10e4aab97f619d45fc4aa98402337a553c78f11892a963c48d80954722cc6af40219612008254fcaf1153d2a765768a9c95332b9454c4a8b961a2a2a534caf914d1299e5888a6694cb2c145324a5995c2296252acad914a929465808a50949f2bf45274a4b95ba292a51ecae9147928ee57a8a3a81232b540484a0395aa280a01ec02d00792a860188dfa809700b4025404581260112023c093008d011601a8044808f00d40234091959e024200cc0190121005e00b8090802b005404840219696008254fcb3300412a76597802095332c9c0104a8b969e0082534cb3b0041299e5a9802094cb2d1c0104a599646008252acb1b004129465a18020949f2cfc0104a4b963e008251ecb2b004128ee59b802094072c5c0104087810e0082042c0850041010e021802080830104010403d807a0082044c089004100fe01f802080b3280c02c400d940600324edca0313b526c650189b09377280c4dd495f9406257a4c2ca03130901f652c807c928b29644a249a394b2268a4aeca5912b9260e52c898292cf2a2c4b349479516251a4a1ca8b12852666554899892832aa44a04a319552292a4d6caa913592626554898892ff2aa44bf495b9552256a514caaf1451272655789c893572abc4d5497d955e25f24fecaad13f9271e55689c693672ab44d94a0f9556283a4bacaab12e928be55a8a9e945b2ad452849f5956a27d24e8cac113a125ae560896a941b2b0452742c3941a0b0a0f6ca0d03d927e650689f88b5729942d5497394ca25ca0b7ca6502dd02c653280b09427299452a457f953215fa455caa71155284655288aa941f2a8445549d1953a22aa4d3caa311551cce5348732934b299c39945ef947a17ba4ccca3b0bdd16ae51885aa92f328bc2d5457f945a15fa269ca1309a525d650784d292e7284426942c393a20b0a0f6c9a703d925ae4d281ec82df26640b740b192f202c203ec97500f9259e4b9807c80b325ac02c496592ca01624a3c96700b100364a3800c928b25140064943928600324a0c94100193b7e3c787870f262f0410c8c7a9db71e2476f410d873204326dbc7211b6d383600c8e0c9c1700647054ed787623a62750c8b51fb93a3e20f8e8e9b0322cc6c04e05813e38126afc7291abd39ce3c48f6c9c97) (ReplayFast.packedGroup 6 0x370c3998b7884733fdc75b866f04722e6c6e18ba10e6723043178c6a84d33c9c817826783f232a211cc43d089610d41338239165a41cc592426795d641cc5714239958a27dc75b868907ee238c7f2844d089e193c19a899911821bac47e896f04720f9c15a893f12d2323c4e78a87104a0a643f581eb1a8a2b3a11cc8fd087a1134225844f066a0fdc85489e313ba270c4e8826903fe1fa415d89b5029a001c00490bf1b3a2694399895d137608e413350bf80fa25c44d2895b0ed2099a4dac995132e256c4db89671b3a099c0f4823884d324fc4b48947136a27546478a87132e3674412814d06321fac00382030e6e08e413450a9866a40bc1aa8947014a265c0a6499991822b144fb8eb70d120fdc4718fe5089a113c19a86eb11fa25bc4cc83e7056a25a44a389cf053217be003800b0bdd2666226844b089e02bc0a68995132e256c4db899912ce251c0058d9d03fe40bc15d823913c6270c133c04504cd423e84790a91885423e161908f217e430a67dd02f056a33ec4ee50c397720ebc860cbb916ee2be46ca88c10f0e1e4c3cd8635187630fc5cf8e0ba136375c39c8d7501fa03e47058843002e00fa85fc6851d6e2ac46828901214b419c76290a51f4d17a62f480c30c09423e84782c2a17b29ec4d3508f887a1134225844f086a23741e990bd17722d6458e8baf17661a143188eb715622aec6828a63118236cc1c98b912142423a85ec44b20ce2f9c1d788c11b2a18d485dc793173e1ce461d508f8df623f437c81b10b3a12f4260896d059e266c218815b038141f6361908e85870b0c83e88cb17b542e63918bd6a16f2f6440f8bd4a16b2f5c40d8bd8a1671e8c6ba50b18a261e12856c7270e4a24f283ec2c320fa232c6204a5b905230f2365c94914b61b2a855cc3f103630f283ed07d215642b22f3c5e70bd224f2857c1f3054942b68338bc29a6727ac5618379120203b469950ab91960b0a854d0671789429e60c843717e542961d890a39722428635d909f81fe42763228626a137191484cc5130c51425e125851b21054256049809704e1424e17182ed04d1424624786f111813f2e1bc8fdf1f9603c2847cd690df1423640f8c108feb2bf43fa87ff160a206c584508b9826206c60a50898bce1cbc50741b787de06dc2475087866a0fd40658354a0fb0b0c465907ca10b068425f508380320054020508186aa057c1f1507f8f7e15c43e2507d984e3fae5e183af1fd541ee4c989c905320f9c052814ca0f31e743ac4feb917e23043c387990f2618bc31b8c4b18a63fac5d450779b86307a3efc7df0b9221aa837d00506aa230405d8d6b8c5e185a6a9c2e91aa50b0e6b582c3179a407e5d68bd10c623abc46087931f4e0edc5ea8d3d97261ce62898e22858735ac39c8c1d188631045dc83af20a630e416189dd1a0a22fc46087870f2618bc31a8c3b173e35d480f88171a790b0e60e8bb920a630e41d782c30d762304317863520de2e7a83ac62f20df22fc80fcbb90f0e1e4c3cd8c3b187e144c6ba87ff10861e04315875903de03fc1274cb18e6224f48378c8e858730746158bb920a630e480f83af0bca310c19a82c306ae07dc4648c3d202a30ec6e8875d1aea137440b8cb10c110b0e60e8bb920a630e480f8c4301922e7c1618901166610d421e8be7181a41ce1e090308587307406180cb185617945ba8af716720cd45628ac3141e28b4330865f028e0b0c838c8c91879407e5dc8335203d41be226882f199d407e33783af117e23043cd85ff187e0d543ff901ea0db20dc3bd506b9036326a834c9f915951ce66b58739178a419c61447399ad61ce2832c3af205f0cd481747398e720ebc7629064a0cf0ebc76250658e7238961d78c271a1f22fc46087870f321e4c3cd8637183e30846128b9b0a2635d43ff88430f021d640f78e23049d0c260648d0f1c790b0e2688ac3145a2b2c71287310a8e15343da893d1272258464783f303fe0c24161504f8bce17a449c4739866a2f0c5da8bb70bca19c435f904f11fa205c39c8bbb11922efc80a8e41177a2f04830c79d1ae91ce635f8901087a2ecc21a86310bca24ec39c504f8c622b145648a4314c618144608db30df602ec1c98fa7172206c4322904581fe04ea71ec6331c7935ae6b59045177230e48298bd0a08b35ac822904f17a62f6c5e7906111922f5a831c7991bd5418635f8bad0e461e6445f88bd1f4e0edc3178b9301fe18a467b850117aa20a47878e7ea0bb17b44a0504f9ad6413c82e90531896417e4648c46a0bb413c5e1905591922efa827d0451ad6413c5dd8bb720aa1e1c3c59041177941563919055177a415c6d8905b8c6e2e4482cc0ff19ed415e7d388bea0ab1afc41488fd1b622b1431786371d1a2e443b688bf0a02321c7d3504f9ad6413a829c799206941465be8b411959413e81a87870f321e4c8208c44a08b35ac8228bdc9d6b358c4ef874b1d6a0d5a822cbc51eca40d26b5cd6b0d7641145dc8bd1075e40e671a9038a09b1d6481f8c0ca09718fc824c0ff0c4d41166b586bb208a1afc5db8bcf075e38d46cc8c2ea08b35ac35d8bc517ba0ebc71a9044a08f1cbc805c5eb145d35ae6b58bc517ba0ebc80590459b323152805cbc520164102821c63f0c2540fe0fb8e46a0170ebc6e84d6b9ad631045dc8bd1075e402a81ccd991875402e6e888bf0f36)))) (q (q (q (ReplayFast.packedGroup 6 0x2ee460e9075214718d47cd50758d762ee47cd8bb920a630e45cf83af20e9407e3cf8d749faf0fd47eb4fcf8afa24fa555cfcf15562ed431890ce9f9f40047e74e4d866a0fd47264fcf95562e448518901086a10f48398bb29c4b1e6c6ca4aaba0ce38923ddcba9173224a45d342c385861eec5ee8fcf17a22f3c33a901f179a2eb41e990d5158634e45558d470f962f2c85d88bd1b2a18dc1c98fa721bb2e4c818904b01fe33b423184650b76266286acbd1179e1afc5998901178e10f486a8bcb120210d486e50df876e365286ed0731725436e1fc88e3056a0f8286cc44f089a323a7ddc6fb0df207042bb8fba95531fa455450178676405a86bc43d1ad53f3e3dd82c317ba407c5e68bd1175a3f3c5618d3921b619bc86b90d51725435e5d690d71bd636545e5839321b23e9a86bc79921ad436e5e88bad11c2351c3e58bcb217622f46ca863707263e9c5c990d9a062412c23184650dba26627e7c7bb05862f745e88bad1f9e43561db8ff6a1a72404226844f11ca238437c907d07f215dc65643e587c20f941a1814c9f9f407c5e68b931f9e34e486990d4a1af2f4c3258c6aa1a71aec31f904b178e3e9c19d844b1a653f3e5c9901f179a2f447e790d321ab2ccc4808bc7086a10f48398bcaa1a71aec375904b219f3e9c4604fcf9726407c5e68d4717963f3c5998901178e10d483950bb8f0e1e646c68bd29f9f2e4c5d686bb20963e9c71a8bd51edb1e4c6ca4d6b87e206fc247499996be005400c801714b11eee16187bb13322f141d78bc507ee3db475b8d6b18522adc8028f27159e07dc62690cb117d35ae8338c4293331eec16189991ad62ee45db8ffb137710d422589bb175d35ae1d7899899231a147e749998f760b0c6488bb9176e3fec21a844b087a26645d744d18bca030c507865f03c613424ccc999177132463dd82c3192242ec615833507ee434c8678eb71ad627744f990d49ad70fdc19a835501763adc3378d6b1181435668283e30ca62402869cc1d0cf63adc867cab11a0a365447f87870f26205c6ba8c3aa17730ac1e98dc3187242ec8678d19157a2aac6ca87cb21a31e1c6c650cf87ee370c61c8c2b21763c9c0fb8d9521971e1c63d50bb88962f9c19a83f7183a19ec75b8ab7200a0d546ca80c9217532463dd82c31922432c7fd90cd9b2a1e1c3c99041185d432e2258c91066a0fdc86186751d6e2adc8028355159e431e05d90c6a19305f40a050c79182365431b87930c5e354c862cba117d21ce462250c3887a302c2258be5086a230431b90731739423e3c387589ff719d435f8eb71b7a2402648cec5183619d435f8eb7156234146ca88fd0f0e1e4c40b8ffa89a3168c2688c908f771eec5e283af211e1eec5e2873305854206390878d0e951cce614833507ee370c62690811b8631343998c288f77423c16187bb19f62ee285fd00513ed33ee1d78cfaa1531a444a38a5699f7307419a83f71b8630e467d9081956e40141aa88c1017641ee3178d5389f6186267dcc1d1b8630e4399ceb70cde1cca3ddd08f0c9e0b0c3dd8cfb1aa640be1c98bb516b63ed47d383b11722412c81886e10dba118c00c80151c17005c5254d5395b62d6419a83f712ba354c4808ac51586401469c89f51e4e0d5475b83e307c20ac40ef80a50d1225944b48947135a273c4cb8209029a39bc03c82989aa7257458e8b59066a0fdc36286c3205e2adc558900513e634141aa83e307c223fc0528d5299f70ebc03d895d866a0fdc705407b8c9e0cd41fb807b156e2ac480289f31a0a0d541f18901014a1b140a6899512fe4004067407b8c9e0cd41fb8eb711c619bc3448cfb12ba40bc4808ac515862b2480289f514c64084793835507c60f8449f8961128e07e405290a9146a271c4c0807900f6062406782990f9e18dc2e686fea05f3adc7dbc6eb1181382e7f28ab7156240144f9908099f70cd467d4c9d95e22dbc1d788c11b2a18dc3c387930f362e6c6108e0b18491eee3dd844b175e10d44ce89bb87260ec44dad0311721269635d904a933b112c5d7843d086a26667fb8bb312df41cc5c847bb8586423c1d782388aff0ca444e44e78f6e0a6211cc44b04722d844608d950c6e1e4c5aa873916f908e61fb833504722adc80283551e4e07dc5678abb14c62ac4682844d0896113c32788c11b2a18dc27387930f3601540ad868b02c615fc58c8b250b571ce45a0457f8afe1bf46b48c9c8aff36543c386370c5e1aec2bf85ab209638d45d147b589f61d6a2d5cb6315ca2fa466b8bee8aff2f8c8248b9a8a0f03fc09e44e78896365431b879309ce2cc458c8b2520b22d02273c3f7156e401479381f9159e0cd41aa902f20422aec5318ab11a0a27cc55c844d089e139c34486eb215224fc4b088fd07ce323c4e3882d0531139e31b843d089a113c273893f133a323c0e086c31ad21bf2273c637087a1134227833507ee139c47e85070b8a20b437e907b1f6d141e4b38c8f130241ec06780a9014a283c3dc83e689cf18dc226844f066a0fdc36186ef12ce25246478981143a41ec06787d9001202a405284e7141e0f9c3dd857e84731134227833507ee3adc7f288e30cde1a244ae8239200a4084793902f06aa2b3c0fc893f12d2251c510898111821bac37a8637019e00240548a0f0006323c6ca87930a0e26944b787b511fa16ac564495d96da) (ReplayFast.packedGroup 6 0x27405087030e3d3c860e886431d2d2a3e1618a8f075e3c847ddc3af1b820ebc60a843d1bd624045628acb200a3eea547c2c3151e439486a50f38e52269c53d8e7e8163179419a80c3029202c2875c09d01421c7286ec6a70c2d435635d83af0c8222fc64ac793192a3142138c27104da0b7c18c500f8e5228ba547ca8f0586439480750cf8b96016451c50cd8f9a1d1a807cc5d075e403c4808ac51d3e22fc7cd87870f261e646288c49219a2e9c2898781044e2d4c39c8beea19b18d48198c24a01f2c245c3843508962fbc8078ba703a219341e084bd084234547ab85db0e3d403e1d78b09170e22fc7cd87870f3218d4624900f1849431e33c86029c1b406c4804a8f85862a3c70683af1e43370479050bb9c6a3042819c6410d4e31aa790c6bb075e40cc5d388bf0c9a0ebc60a843d0d760cd43c3879318a235d428988170c5623fc07680ff158a3c845f75033875e22fc60a879318a23a4471a8c249f77254c7dd4ffd8d2631aa756c64119292a3e7568901158a2b2c8028953151e24ac1d788bf075e1e6c7ddd03318293ab621e8e0d1f6a370460a4e0d92562a3e8728c5c91ef1a2c1fd88e491030fe43f2c7e511c51cce73987dd1d5a337a161c8f711ba1ccc5ee82c3126624bc44086bb17a23eec5d687931c1a2f547d38e35218d2206440890115862b2469c8a63151e3eee5e88bad1b2a3abc1c98fa7076e43745e64a8f89062d7456f8bd1175a1e4c5ea8ffd10ea210c42090bb13322f340c386850c623b1447288e1076e0fe41fd8fba91032eb421a844b178e220435d8e0d151d3ec615f88e29c1b2d7c5d687870f262f542898e0d1c6e18b40828a589103112c5e38435175a2204547cd9507260edc8188b92906b11342278949200e2a3c1fc88350fb6238a440c43517a22eb47fe881710ea220447e90bb15862b245e68d3914c61a143188ec511ca1bec1c983ed1f613ff65d687931ffa2f5247bc73317a22f6c47b8bcd175a0b0c8668fb512522f643cd8eaea19b1ccc5e88bdb11ee431e7628bcca1871cb4115876e91ef1ccc5d688f717a61e6486388bf0726430a7b7ca17127e08047b750c78e662eb46f58bca91ef1ccc5d688f707263ed4861cfa7076e437247bc733175a0b0c83a88f7217622fa687c79f1b191cce03d8bc51a1e310c1d78ec50e6542964ad89649a1f01ec6308bc51886429468750c18e5e2502852c07b178a0ebc63090a51b8631343ff90d1117d429603d8bc5075e370462f507589f6419e31e8612a0b7028c078504d8e42315281cc63f0c2d22965408a2d0cce22943e2502fa1d6070a273c1eb09cd40668028354a0130fdc4ee8d191a0a2af447e8eb711c62094346868f0fca401a6c2cd851d6d3fae1d68e2a9f1336141aa4dbb904a20c45f78ba70e723142187c30f0fca21b267dc02700520d6264ec0991f1126765108504930710f4480496f8b5e178a4aed04b17511eee27d87a904731fb43ab407b8f7601ec5dc83af0472430460e42398be233ea03dc2c30f76237449788631266120c03d83af07622d6458e895d176a1a143188eb715622aec6828a63214a08e24aec07b07620ebc5c88fa707261eec4ae8bb712de3fea4aec5f1075e40ba11cc901089a113c83e86f90df625b44cd8a33038201542e6407b8f760fdc7628239158a2b0c8028d3919c6365447181f70e861e1c3e5807b176a1ed45dd407b9d8a32743dd8239158634e475b867500f508e63dd82391d8a2ed44ce88ff12021aec46090011b2a18bc3758b91209238d475b8baf177a2adc3b3901884733b1464e87bb13061afc03dd0cd0be208e44ae85f1047201ea4c1c5f107ee370c19a8b33120208e486186751d6e2adc80290c706a91eee16187bb158a40144c18c4117720ebc45f87870f321e6c61c8c3f0ffe24a482649838586260c6dd8bc320ce309a6ddd0011a1e2ed45c8863111823ed47d3892917823a9c39c8bbc9a1f0ebc7cd86311a1d363e2808eb895571e743ff87588cef19dc83a49839556363c3dd8aab20023fac2f882c31b762edc4c18863126a40245de878f190a415c45e83930c5e412407f90311bde119481bc5bb0dcd4026804903693072b2c4a98ac313ea2b148028335178224a45d98fb5087a0fbc72383e307c212341aa82b7028a052416e8317019e260c4ec5037a0ae416c45e500995ba2d6c3c387951776192c27d875d0eae0b5447b8809201201b26ddc7bb158a40045658953200a0b0c1d78f9b117e18bc3c387990f261e6c6dd903917d631442258929206e304281cc787208136ee161836d1b7540ce1f790329b77431427d8dba9fd72e441d788bf0f0e1e4c8208ba29557232c7f547bb95561eec6208bb9075e433c35d9038a19f2ee41d790cf058541d60a286608f7741d459982c30f7624cc5f8900117520f045d48b3317e224044b7c43520611eee83a8901087a10d459987bb175e2ecc800896e8f770ebc6e082c320ea40041d78901087a10d459987bb21aa40c41e090f18e7243be6cc8c10a1db0704875c967134143a637f85750df5439e1268784a1cb0ebc6e050e3a0922e8a870c247071143565f0892917dd41d635d8aab20ea2f0c1d7900d9c6a403283ac6bf20ea232c5db50758d760ebc45f8793119638d46174fd7866a3f5a555c2c3155631045dc83af20ea433e480843d181a24a47128c3ea0eb)) (q (ReplayFast.packedGroup 6 0x2b6467ac1d107820502479c3af1f7610f447989270e0622fc3c38b371a2a177c6c484ad0e3d2c566078be921d62e82479cd5f21e22e62254c7930951229621e844b086a23cc85188a491eb24b447a880e91e7414c47948f5839e423a479c9270e060ebc2258f9b117e18d43c38793218a10f421a87ff166e2c546af8b9909531ce460843f58bca19821f9c0b301c90f5621e81eb05860f5435d83f3184e2dbc5788c09124e38446b083f511ea34542ef871487eb249c21e8c0915e22dbc1d7843507e90fce35d83af201a249c35385e10e290f561d781eb066a0b0c1ea8b8916da249c35383f31b862de447987ff11f10fce1d783ed11f21ffc6e18b7887ab0ebc21e844b086a07ac16183d51b860fcc6138b6f15e22f8c6048c1f124e1ffc4648b15084234547ab85df0e3e1c5425484ad0712362444c8777060231ee2df8860962b249c1fac8f91eae0ca425f87131ba222721f9c3af087a112c21a81eb066a0b0c1fa88f317e2305c1f9907317510fce1d78dc318962e2c08583f291e7249c35390d50e0623cc8378617158a05fc47e8817117e1e1c44a8893059e177c03643f5875e370c21e844b086a0fd445286a720bd22965f88c17175224b487543f5875e370c19a810b117e1e1c3c98ffd102e23f4562900506aa02ec86e8b8b18960fce02583d78bc233d21eac3af087a112c21a83ed07ea0fcc1eb83d51b8a22fc3c387930f3222945b790451842042c2f0804b1b51229621a843d162a31ec4528ffca0bf249c86a870311f21ffc6b0861701be2e82452c81711fa2b0c82f88a521ca151c803505fa0be314c41b8c58a0bf1a9c82f50e58a9a22927fecffd18a6407c6254ffd924e1a9c47c87ff1aea311263dc9bb18f6249c47c88cb1ff937161d78b0b15de249c35388f90ffe371258acacd162a2d345988b2d124e1a9c47c8d610c2e05e4847c4bf111a1c7a82fc92711f21ffc82f5045984e2e6c5f18c09124e43aa7fec7ff185931ee61a8ffd189526ee3538693186907ae16189a304b62f044dd910903d62c745ac83f7066a423c8728ab7156240144f98d0507c20f8c87b88ff1aae065440d8c8f1356272463d86531f6a3e9c1d88359172202ec82250e58d762c7456d8b5907ee0cd475b88810d1a1a3c49f90e5200a443c8858fa6a21f0d542ff88c0a1cb27dc56283e321ee355c0ca8c8ea11f07ac56d8b5907ee0cd44808ac51586401469c89f51d6e22041f0867b0d1a1a3c5db8969135e31ec7d383b121ca2e42329c1df05620a620f5cbb5163a2b6c5ac83f7066a1ba40f5890121ee355c35d8653156e2ac480289f307c20f8c0ca8971135a31ec7d383b120962e4263dcc7d06a6077c15882088ca72c7456d8b5907ee238c32987dd211e2eda0f5c3f7066a2b1456190051a7227d475b88e311020f841f187e30fba05844a38969215226044d78657141e07ac104835306b20ec441a49bb9376442435d844b175e2f0463d910b8762442a886c7951775423e7fe8bba98f7423c63d510ba0922e42847c6bb08962ebc8248b911f7718d46d94c7b87ee0cd45da8c7b176a2c7456d8b5907ee1ba475b88e311021f8c3ee8fbb17761a0484749bb9376442631788c1076219345c8510787622e42872c6cd209140260f1820893772f044dd9008a11f3ff45db5009887a2ecc2258baf163a2b6c5ac83f7066a423c5da900906aa02ec06490451721423e1fb8335211e31ee55b900506a6365463e81f70f0e31ec5dd508f87ee0cd447187cb0fba2eec87288fd158a40141a98d9503ee423a872c8651b293eee85486c7200d32563958a0e84b7096c8728c948ca71b2436383f7066a3adc44086530cfe1a041f1893f13f2323c56590f6992b44141d786bb192a365212dcfbb04b644163178f9aa08b0744822425b8586268c872825aa1ff2ac4506865e9b7727e455e483582920514067425b96922c1c5c283af21fe309412d89dd1a32341455e8901166623f475b8d951f361a3c34687930c6a36ec41a425b875e0fdc19a8ce306aa3fac05d8ba703a241145f7844b16662b1474f8b5304b63652822c3c1208943fe1d783f71b86312419a90ff06aa440605d8d52a1ff346455e8eb70cde31aa879c7871b2941564a88a109f03074438c4e2b875238aa778c17901c932863498616951f1e5c1018ef093470b0c3748a8f17862f046508bb31f6a10f44d188ff103641524d1c3ef066a2b145618acb200a27d44a98e4706aa31f446083e107c6123c0ef82b102be062408a82090386268c4d74ca1951e2f0c1618bc1163a2d6419a86e91f021aec32088cb176e1b1c36490f317761e5487f8bb50bca23245df881b0e461f3451789d115262b0c535886b21ee39ac65050ff92561a9c46487150e322efc2e181d110361f3476c90ff175d43ce320903311922ed45df85e50c4a14042898bbd0f1e43ca7c0cbc1066a0b0c8808bb51f022eec3ca88c9177e39043918ac5158628bc78c8e5d0bea22f2881c6d70da6420a7c0c6411192232c5df8bb70bca40545de901f0a261e7c3c083011f022172880c6a72066419c4648bbb09ba2efc6c9ce5d1b26390287fc63b1c224374313810501c943f6101826ca1f7026404b8870a1f3027405087110e3543de2268827904e23fa6a0c8091a8143d65cd90eb83a20f0425e47038e0643aa86ac02f00662bc4353861c8e07) (ReplayFast.packedGroup 6 0x44f646888c71222241c0308065109e1adc3208718909f18ec79c409195ca213c048513b8c6a2952428c8b707463702427c013001e004442a8a5110a22c1442380210602205c031803300ca00c446388d1102628ec3af8afd2276179454f913d1e710246031803300ca00c40488845109e44fc4639140a28f00bc0189145883e0da28a1c39307362cae5958ae0a283204c3af513f8122213c58280130022003c422802115fa214c5288ae504a616f42df8817227e44ee4698ae9067644ea89fc0130022003c46388d11476179454f8625227b18ec795513b8f9a1e2445b8729005a00c4507894b152a2b744368c85060e0e4c141494b90321ca44a541b7887606da7edc44f1fb50596248816509191fd657e87f50ebd44e61208463071d44de10283fd06a511462288fdf199d44d654f91339b8e3ce2898c83f216544be3c388c4a25b11041bb473d9a721cf447051278f32449a895c6230e3944a641b90b28e7b3424517873d0c05449e1d782030e461d245358a7313a234641ab85f7118544960e884c0a24300b40189120a24714ec2898b00a2430cac146511f8e4a1c9c49c511d805e00b4283511b828204f40ce81d6a23314ec4b7853e9483290437d511793a22ac288ac1a103ad444e21288f922230b541b1510b8c76185a776c2051dd91fe63fc87f700d94426034806710294416212842700d943de21b837921eb27c44554a47948e181a878c2e503ca0a5a877c2190eb143ae20083a70406423a872ce65218b358c5494f6f8b963dbc51a50a3880a06e4249508f9e3240143a49077914e0d4a822c1a103a540462b684e29db708643fc87f706c60d9c0bf806c9dab2ddc00b801514d1329e0fe8ca69a9723fc399c2271e151bb620387e911c5131e3938337145d12163ee87210f1222cc40f873311fe352c263876d1b6e3b6c53b8e8d005615e46b18d39152a337c47190fb10da05b415e8969090a276418a82611b95131e40f88b30e6623f43c487210fba16943768a9515263c6469c874711c2131c4ce8579142e138c2fe88bc8ddb207c459873311fa169401d88ff1a9606643c487210fba43ec435896d129228cc5128ed50e8e32e455c88e10aea1bb42e54ed58b4a371626385048e67207c3c487210fba2b145618ac71e323a3469c8f0119be1d1c67e8e730e66238447190fb10da0af40ee857905be05b449f896913aa26bc18a8c97040d352e40f87890fba0bac1708e731daa21b267dc3f70cf60d54686860499bb0f1c6d24cb18346042205ec0bd06720d52655c6170c32060c6a54b379efe337258ac7ad11eb012429d44a98e5232aa215c4f720cd0f5688283d487af005c00c803e87ab414c1eb81eb05860f4c1ea88dd095210ac496844b086a2fa447a8dc520ed23d61eb83d307aa2374254842b1f7632c21ebc3d707aa12a41d781eb05860f4c46e842b125a1c0c2f087a9208a2ac46828d950f2623d40e8871f0e3a060c35d843111fa200c80848f5809636a45d145a383a205021ebcfbb07ad13463638d9c87af0f4c1ea88dd095210ac0f582c3125a1c0c085804b075a17843d483d70a7a36543c98513184112a688285a3087a112c21a81eb058612a47dd9053181e24b458a44a98b46423c1d7843d09a2357c5cc84a91b2913461d783d507ee1134225844f086a07ac19a82c3208a2adc5589005141a341467d8ce306aa443c0fb892d0e061ea42f08759166e23d4407817d0d3212f438e86bb11fa428c1e08b2516c213445f250a396322d542688b9ca08b0b0c0f5892d0e0617841fb8eb711c619bc3e5871f03a2012c822508f9f76168e88285a2a0ef414c5d0505f906e1df22d1c3d5087a07ac16185a3075e2bb45b58c091b86303c3d484fb18d619bc3548eb7101e2adc3ad900503ee338a2d1c1eb058624b421e844b086a168c6589053162932c616181eb125a1c0c1ea810b075a012c83b85e11962417c3378ab71d6d417e1d69005159e36543c387930a7a144c6224cb18bc20eb449683f70e2a1aec65889dd1a32341455e88fd11c6205c3e590f3112532c61d683f7066a0d5405d86168b4707ac161892d089610d42d18cb120bd187601780330c39417e87a8be299631ea42f0892d0e060f5c016804b1962074444e871f06521aa4352806c8b470b0c0f5892d0e06042c02585a307ae2bc22d1c2c303d624b4381810b00960f541fb85a31a322af475b88e30cde1f2c8224ded8bb237b2822c92d0e0617843d4853d0e3e227444987590b7a07241918329002e08722d1c2c303d624b4381810b00960eb41ea83f7066a338c67d835503ee07e405e85a2996324b4381880f0d5223d22d1c92d0e06113c21a85e10f520f5c5b68b310eb21f2c3f6880f11ea41144718c230d32073c3378ab71562306c38e8a0f141a341435d872f0cbe23f42d18cb0a08b2cc45b6892d0e0610d43e587ed101e23d44718c230d32073c5588c1b0e3a34142f586bb127a23f441690d8a01b137430948f39a0e42021ead10507a9229636388fc87ab07ac16183d5087a112c21a83d3114a3eec4798bf1182e2ea44968dc583a20f0426082cf0862060c2f0871e91e70ebc7dd8dc3087a112c47989270e06303c57e8ba1084237140e88f571ffb177c38f48f3924e1c0c1d78fbb087a112c1e987ff11e61aac0c18dc508520b4c83c90ee9b8b3454016802f15ca))) (q (q (ReplayFast.packedGroup 6 0xa0c14482f50f0e1e94198914911792b368a1861d15fa008c0098011001e1e641d988bd153a22b456651438046187457e8e7916020e4c0098011001e3dac1c58a4b076e450a8a4c023115e22b45808b11228f119c7b5514381fe2b6289dc72b0e5a2502891c18d031e2402890c785070e18b2887c2f5066140b61e08fdf81fe35ea79cc0ff0c863592701c1d30e39342e17f8250823f032408f4ca98602094252cc8e313f734e4503461d8c3a2c0401880330f3e1d7230ec0130022003c30e8a4b13f63f7c64149fb87260ebc595461d80260044007861d14a222bc4fd8a9d14b232a40108e03117932a601183bf0f564482566c4671621296601183bf00260044007862f223a12aa4fdc011001e004c6548a590c3a294445780230756230431789fb078612ae52a8635095527ee008800f002632a452c861d14a222bc1d588c10c5e00cc0168031159a27ec3d5828d111a14fa566c011001e004c6548a590c3a29441d58acc9953008c017803115db0eec1b34ae585d62b920f3c1e703ba0d4a572c2df0919187601980311a1501860518ca8804701845768ae50c3a2b94458802300c22bb41d08ae4804700bc018802315c20d9c0308aed0026004400788bf205a2b741e48f3914a940b63cc8fdf15f93ce674884aa9e2319ec4724b058bca19ec3024af187fa40b2574c3fd06a60adc2464ad38c7e1862427c8b1109d2b366428020909f0e5476247f5935a0822011c06115ca2bb4011861d8c5e3392011c06115da008c57c8ae5072a004c008800f11623b14255cf39153d008e0118b110c3a2b9445884aa8c3b0184576912315c912ae572833300c22bb41ca800f0022004c2558a8b0802213c56c864300462c443fa80ed06f23c444f5866f13be18748878af08feb1004321802f005a004c008800f027234b46b281b115e228ec247867b140e34e4716402380c22bb40078011002612ac5458401109e2b643218ae506660e545698acd005e00b445a844100460de407681390362123c5048a05200a34141aa88ff1aae114c0518fca804710045698acd004627ac74f8d3913be28245628c971c5a0d4c133848f120223fc6ab82bf0afa059c171818f195912ae4638b1109561aec0308aed15ca110445a884f15b2190c1998395005e00b46dc8ac515963a7c4a9837906ee03b409c81b1092244ec45f44ab80c22bb457288c71622110445a884f15b212ac00780130022190c1998395119a2324465862715d22c1451d80ed0bca0de487b8e9f0e462b1447f803300621fd28a0c30308fd44f612b8267880212320ffc1ff04cd44ee1838227005a00c43c3825f050e2b72724c395086e392289ac81b11fd44ce4808d570d9544ae1448adc909f01845768ae51162213c7488af0a247003c0098011086e234c51e484fa246213c57c512395ca22c48004de7880203243428355200a2adc7164db383621c62087cf8911c50186087802f00620184570840d06d135563cc8d9480c32b940308b11116a00cc01680130022003c018839b1aaa292c6f38afd1b661e1c3cd87930eb62c24580901f10ee371c29f4db395ca01846d98b10a1ab20b44b64fdf806600c4795c7870eb9379e3cc8db387363652229c8b508a60de40cb89008fcb101c3f24d5580c22c445728033005a00440188db30656355457c87af0bc20a1c7be853906021de41294d559b66355431b8ad90f5e3caa6aac39b1aa936ce1cd88b500260044007802118fa2bf4019802d0f5a2304642862f224527ee01980310f561d6a3a2ca111156254468c860706ae1d1446149a38a2214e20c8c9291bcd043e572806115d2043c0c88ad91622004c008800f1516451c52c839b13f636cc57c81d1125622d4017802d0c86050409c83cb134600cc01685e1225614da795c3cb224136ce45a8ec493f700440078013228e29641cd8a9f162222d489945a38c5e3ce2255c00f0026004454f864921a906460098011001e2a2c2558a9f03222be431d90d48957003c00880131516451c0098011001e29645888635116a36ca0c8cb11116a004c008800f228e400452c410f95d212ac5728061021e2b84588819107260e9456c864d0b45064645a88c10c5e00bc0098011001e00c41b38f39078e44ec578410f9622112c19d88b515a62b3401183f70736347c087835513ba40146828ca513e62adc6678b331aae0de47ef83e321b63adc471819712da15f40b08960821f0fdc225833b116a2b4c56689fb1d6e387455b8ab11d3e34144f983791aae0f8c051810f03223f2a4fdc62f00260044007866f0bfe187454f45a3805e00b42d144ab95ca2be48a18f2a892b0d9c24a8368812313242a840658f2a3aba030cae5228601847958af880c31b540488ae5002600440078061118e2a2a030c011001e004c2558a59073644d457c88dd13f624642308ae90022003c00984ab14b2018403288d1147644f456c81d1228144f6199884f15e218d467dc5e519f544d6008800f002612ac52c839b1e57004c008800f116244f489a49fb8022003c0098923004222c48a18e03117d12ae017803106ce0da425584951231102e4a389fb081512ae017803106ce12ac1b44e038f0e00cc01887951c05024657288c711a2024457c8f2b227a2bc267dc0c919f544f645891431d89024604881c92279450689f86b70c923ce289fc64d0e31) (ReplayFast.packedGroup 6 0x28d42e6517982261bea714c7dd1c513c763e78f1ca2ef19ec470517593f6123a4aac0a1013e1f2c3e98954a1f31b5487c5173898211842185171813e026c12283c3051545be04e809b010201fc041813f02720f241e180bb13322d8c1998401021d45b60708616a2d724ac4968b8b090a2e1a69fc45b0772019c8b4817302f20fac25c88d705e234fc1b1516987720d928b3c32b1129459621187faa2c71f343de516197be301c8138c00a2bf0e34685838aa2bb22cc47f515b803a039a8a8c36706c605fc8a8515986c6455e20a841700d945561b383630eb21d740bf859122a30b5c036511d8f2a3dca413c2e1104d1f8e47088e50fc60fec4b04a1394262b22889c593030601b282ec5eb20b9441633688d9033605c40a951038bc21e8c5b185130c8229d488291132206447427f842d0b2245448a98fb70dae1c5c0ce862aa2a7210436985c0a2a3210c3c1c78305e6225a88eccf71c6a06ac3698fb7108642ca889d10516c61e8c28986410bc229d4881858f19a21aa467b8e3500da06ac38286d31f6e0c74703510596c61e8c28986410bc2440c29e901f1bae1e044218fb70dae18ac07e8103009608fc01e5103803e1dec31287811086335a84bc8f90c36424e3aa8368a12317843238714a1071e94121877c9fd314343c04fb796c6005c00a801915313e1671a8cf7035604227acc9291eaf0cac44e4f4f8d26442a79fcf3f1f6e239279fcabd12a6424277ec8ff1aae448c1718c8e9db7305c6028f3f17e139de07083649c631784496871e9c3f00ac014874e9c1f016454487ea9b0b1cfc83b4d6196ae005c00c801514a93506199839506ed345640c8bd6966f387c718400f801e2cda67cc00f2209335e007910287af003c1eb4cab801e35023fcc00f0ff1329e0078eda9907003c6554b2b801e425a580c00f2105021e0078086810b003c042403f801e00fa044c00f01110106007804095fb003c73b4043801e010a56ac00f15a92be60078f58901f003c4074ae1801e3d5a56ec00f1fd12b660078f4e954f003c7074a9f801e3582534c00f1a291a8600786a0948b003c66b406d801e01b23fdc00f0ff528f632581389477160c2b049638fba337a255c79b0f2a292c10c8a4e806300c448f892b09550a9616382a48957003c042803f008602244658adc82b31e6c4b14031801e00c4010841f010e02240ac84ab07260f141e3832f14aa019c16882cd119223e4463836910ba039c56a86a714a229a431b8aa689570564018841f0956003c0218087007a280c1b18365059a06041978f5900da0a0410c8cd10b1614e2255c00f02b200c420f808711f2232488988c7065e0d8c53382190956293a0acc00f008200fc51d838d001e05640428087096528ee0078159010a021c1dc84b291d3107c24f8a3c82b300c4010841f09760e4c1e28a4b0f36231c6ca8a668063003c20f8085010e24a446588e902b228ec1e383b914aa2b640338807119223e42598a65119a19bc25f82ab03aa0b6438986a703ee086c44e8a9f149e1e1c2f2863500621c8c5224ad9801e23a41dc83c502b224a420f8085010e280c56c88f91ac21ffc46388cd043e12041b48179097d2b6600788e907720f1c50181591252107c04280871eae061425f84b3918e2334240418582fa07520acc8e907722a641e38a550726232c494841f065212cc466800f010a010c01e8a0302b22b646b087ff100a221c44688f1030a038c27f853895b3003c4588a0311f23d5c7fb8a6891d3003c50188cb1252107c0428041007e010c043808911d20cac1948ad9118e23e47ab8add8dce18b256cc7ff043e0d8a474c929083e233447484ba947b05e41b248e9918e0e34240461d878a3bf2255c02114ca206c45687cb0e6a1c8c3ca880d095636540078a651036333c21a8041007e0e4c1c78a990896233451e44ab801e1e54021803d158a2b1c78c8f010e8e22f443584dd0c5e3e12198c3931b2908b620088e88067138426f8ca68063003c021803d09ba17843208536805f08b4849876e805b0efc22d8f6a804707f419b83568027119c008c3bf071d003e01180130022003c018862f005a2b8401783bd095500be595802d806200cc1c9862f004600bc01683b10a0e2b62019c0310c5e008c019802f005a0cc431a863115b22be407f81390c3a2c04289862b0e1a14da30ec61d15fa004c008800f00620cc431a8ad9004618bc88e83c314961e6464145a38daa38d2198c00f0026004454f85a30061018e6c28ce28063187457e802300260044007806300620cc456c83c315b90cc6011803100c6187457e80130022003c1988ae107762b72588c8770e352c263d28d788663187457e803100c6008c0098011001e0cc454e83bf15bb3cbc525433189060d140858031066209541e8433195ba008c1988b01048a018c30e8afd118a23043c38795115a2c242898cf916210ff61fe820506b5453e0838390a29b1024062835aa2970724260488f897a12e4447892ea2930c1c44b51438bb2224a895c6851bce22a471e4acd888a32b2018c03100c6187457e8023071a231473c87991602091456e403180c6187457e8023005a00c45668387118a1e1c3cc912a959b018c30e8afd0046231473c879916023dac56e43318c3a39e457e40638726187457e802300c600b40188e791602450c5668add048a)) (q (ReplayFast.packedGroup 6 0x39f278bc3c90c9603847c34f098792017c5bb809d0c5e18c47c380e116dd3b261988f169c0b38145c3495586622e3c3ee8955170d0b86247849305c20c5a432c86516fe017c5bb8ebf8c6e39e2702c331171e1cd4050809f113620e47024eb1803607bc56c4e5f803e13fa432c331171e017c5bb86371d62219472f82451e5e2d6a758cb63074a22c402f8ff716ed3a56199837a9d1f1c9c0ee87489d07119c7094e5f87260edc1da8b5b228e2daa432c86506622e3c1ae8b8700be2ddc6f4c6371cbd0d7641f8de885d722b44198ccf05d63c0a198c083010201fc1ae8999115a017c5bb900116ae0cc445e8eaf117e38fe3178e9516dd0cc61ae833116d61cd402e87870f322d6c1e58eb11d050d76456833116d6027404d835d16de10cc45e88c11cf21e1c1c98b7f1c7e3b22219c05f16ee027404d862f0c6e3afa1aec35d171622b402f8b770c621a1464f8b8708662b0c69c88bd1cf223843c38f0916fd10ce02f8b770c6222b41988b6b013e02747d5840d1d1e22b464f8b87086a10cc6674fab80be2ddc31888ad23262d8c7d588bca327017c5bb88ad16ce18c464f8b87193610ce40b8e7908653a3e49d84b886bb0cc45b588fb1d1e017c5bb835d16de18c41988b6b083e1c4445688f9125246525c1c3c71ced0d761988b6b083e1c448c9919b1706232426e835d0c35466e1988b6b11f63a3a8cacc9f170d464e1988b6b083e1c4447d861309ba2e0c747c8cd11d63a3a5c1c71100be2ddc1988b6b010201fc04188f91192232c4948b8316e62e1c35f8d92a2d7007407250f39d9623fa82cc68511c13c1e02f8b770c6218dc5b7905916ad0cc61988fab1e0d3ac675882229f571e1c3cc878b19032d6c6408b7e9e0f22b47434f038e421dba77cc3a92255047e0df83b5023d3a1e45f88bd0c5e3a1a77bc7d30e4639bc3a483ed03ee0d8a769c1ef043d2a0e40d8a831cc93aee33a8dbf1c753ac604f809b051a07bc1454ea9851a0a2c0f782228ffb0e843fe4e3b8d7e36e23fec8bf0f1610ce8598b7e86632d8c45a80a101360e8445f88c10f0e1e2c3178ef880bf0cc402f8b6f0c8e3c1c04d8433171e31ac5bd87fd1d763b4c5b58b6322d63c845bf8b5710cb38ec71f47fd80be2dbc323833118d62dec3fe85131b962dfa3fec05f16de191c0508433171e026c879853c8e07100419983548867017c5b7863b23390cc602f8b6f0d263aa202fc33100be028404e808100fe020c2f2871116e6190c8c9433180be1934758843316d6467c5c7805f0ffa2e2c050809d0136020403f80830e0624b45c387110e2e465435d8b730cf6219430280bb02820f2c198879b16b521964568a3f1486341455b88fd117a21944704eb188662dac3fe8b8b233e2e3c02f80a1013a020403f80830c5e1c0c4968b87115a1c4438b91950d762dcc781867b0bca0cc47588a3f1486341455b88fd2336205c40f8b7b203e2dfa758c0a1013a026c0a0813f0176188c75886089d1710146d4c68f11c910ce02f864d233e2e3c45687fd1716120c02f85f10142027404d808100fe017402d80830e22465438b8b730d7619ec2f28e8b1b5236e44808b63086a10f407f83bd16ce04e42198ab301d20fac00d8faa9b531ff45c5805f233e2e3c04e80a10e221c5c03f8081010646545b9867b0bca3a2c74388ad158634e46d488bf1c5a2dfc3c98ef69d171aec2f880a1013a026c0a0813f01763a2c3118b631b722b1429b8a4309ba18228d1c09d0136016c0a0813f016603a26d4d19f171e22b402f80a10136190c74388bf0f0e36a28d0c3a106f9467e02f8643233b028404e87110daa1c5a8cbc3bf1ed53ace04f809b0f0e1e3c3cd8eb2a1f3084c1b4405f96ae18d402f8b7b232e0ed45b590f9171e22b445e8e790f0e38fc5bf50f9924a43e28cdc7fd17161c4404e808100fe020c3208e31232a2e1c5b987dd22ed017e5ab805f2335465e31a87110142027432087170daa390a02fc05f1e0f1904381405f80be2d5c31a85f123421ff402e805b118222b45c78921124a23145c384330f0e1e6c8cb405f96ae18d42f8919d233e46843fe805d00be230445888af115a2d8c5bf8b8f124223145c388130f0e1e6c4248f06a3432d5c1c983b1076e0ed41d28b5f16b62dac5b1821909362c3456c519f8c6a027c04d90f9171e22b4460839307620edc5af8b5b117a08643c3828ca33b2d5c8cdc63519de466c87c8e42a33733bc5ab863523362e1c4908e42a33733bc5ab86350c823c0c462519987e2238a677cb5707260ec41db8b5f1a462d6a48ec4030919166e2cd85a910d51ff6677891d124e1ff2677c70319de43e45c788ad1b8e1c0a63fc7a118fd465e8778b5aa32b028404e91938d9a1c5a783cd7916b51ff65c787fd16f624ac5b58b871e0e2d5c8c9839307660eac5ad8b5f043223bc1b151938c863c0c6ca4f0792562dac4568e9120662dba3fec8ad170e1e543fe892b16d61e546ca8e8787423a1c1da8f06a32303fc09b518f86ce02cc56c518d8bca40728c5c2bb091946261d888bea30f1a7475451858142026c27d85389e0b3c1445e4a71948629c430251838fa61d22694cd2916fd187604f809d013602041c9813701ee2d8c12983a307420e6c5ad8b6b0c3a2d7a8c0c2190f5a0a32075c13501d5364e4568d92a2ff1e946f8cdf116b545f63fe8612a2f7) (ReplayFast.packedGroup 6 0x2dbc02e884f16c5017604e87cb1d7a2dbc02d8b7b0eb207dc49d8b5700be2ddc041808100fe026c4cc87fd075601743188b5b22e234a249dc7fd0106020403f809b1332100402f8b77075203241ad8d0d22551ff63fe87118e222dba3fecb6b1d0e2d6c02f8b770c6217c4041808100fe026c4cc87fd072624ea3fec8c11a3e22bc5b187fd16fd3a1e7438e9b1716017602f8b77013a1f2c75e8b6f0c62026c12a805b16f601743ac821d03de020c040807f013626647cd88af19e22dfa75ec05b1b1a2dea74dce870106020403f809b13320ebc5b5805b16f63a6c5c3879b1d7a37546794ebd8106020403f809b13320ebc02f8b771d362e1c3cd8b6f1d6718c44624e9b8142027c501892911393a1e041808100fe026c4cc83af00b62dec3d4879f170e2dfc4578dc09cf713ec30d4b8f9042267204dcb8f01362d6c73d83b316d539ee04d8e7b16b5026e5c7839300b62dec04f809b230139ee5c783a3076e2d8c5ab86451d35398619d837a9cb30ee423383888e231c4402d907516f538fe2258b529be3144c71b4b8f971e017c5bb86371e122d5a5c7c05b16f62e3c27d8df1171602743e5912f0ead37c602d8b7b09f6461c8334b8f9be22e2c04e87cb16de017c5bb805b16f644bc8778b5b1d8a231445688af0f362e3c5bf8b871c0b20fc80f4df19dca23026efc01b04262b626eec4011b3b0e5475e4d2b8f5643ba677c0ff077a0e325b3c01b01c9280e02d8b7b0f961ffc5014b3795b2463c00d915e940702745c5461d8c8a14fa09ac8ad1d890276501861d026a2dbc02f8b770d0a016c5bd80a1013618c459b8ab714862d9c04e80bb0c0a182c45084dd117a1e1c29f875d0c8a0d84677409d8726016c5bd809d01360d9c10c8b5b076e0e8c5ab919116c52d9e02f8b770c62027c04e8ec5118a347c4568b63171e0ee475984671a562e1a501c13516de017c5bb86850142026c5018b37156e290c3188ec5118a228445787870c062dfc26e8e58966f017c5bb813520b22dba501c61d07262dac02d8b7b013e026c1d98b5b043239ec14687871d0d187630e83930106020403f8999026a24ee1d88b570c8a468a3fec05b16f6027c04d87a11c351876041808100fe266409a8b6f00be2ddc342805b16f618c430e8b67123e230455b88a1148640143018ce3118a1374361c1f71e55187609a8b6f00be2ddc3188083010201fc4cc868500b62dec4708ab71486347c46088c516c6228445688af0f0e38f43018b8f16fe2d5c26e847122e203fc7b1903c821f0fdc08741358ffa2dfc02f8b77010201fc04188af1276266409a900116ad0cc63618d9c826b2cdc3fe833100b62dec09a820f1406035430e8ddf00b62dec59b8331026a083c50187fd01aa18745bf88af013a026c6e38140826b020c040807f1276266459b87fd16fe22bc198809f0136377406a8a03026a0a341418787047a3e445b14135915e016c5bd8393026a3b826eec3311bba0e4c6efc3cb07862dac5b18083010201fc49d8999066610043fe8b7f115e377c55b871120dd377e4aa8e610c2d37763fe8b7f115e0cc404f809d01360504814828c92770cc402d8b7b043224ec5afc0e107920d9a49dc05b16f61ff45bf88af00be2ddc5ab86371e0a017c5bb8b570c6e016c5bd833104321ff45bf88af16be183c49d836696bf017c5bb8b570c6e016c5bd833104321ff45bf88af1bba1d7259bc7fd16fe22bc02d8b7b09ea3c4c388917c92ab19bc470491f87ee238a432c219078a0d8a3fec33100b62dec3d087fc8663016c5bd8b5b06621e1c3c98b7f0ffb144c8c2443388823502198cb5b06622dfc457903516be22f4743843316d50cc65ad83311e0e231445e83b7075e0ecc4568b5716be2dac6e78b8e86632d6c5b188b1074622fa02dc05b11622d8c4578b7f1e0e1ff472b886516ae016c4588b6301fe027404d8645027d016e1988b8f12aa016c48f8b3699d707c410f405b92aa21945ab805f19d6218c49b805b07822d8c4588dde80b7255402f8ceb10c624dc4328b5700b6377c4588fdf16c5377e041808100fe377c4cc8ceb0ffa017c5bb88bd18fa3abc71f405b8106020403f8ddf1332255402f8ceb10c624dc1988b8f013e027402e805b086212e42338b6311623e5a6efc95500be33ac43189370ffa21945ab8f09117a21945ab8331171e22c45b18dcf81fe361a675cb8706622e3c4aa892316d61ff47438ceb06622e3c4aa892316d61ff445888af16c62dfc783917e99d70cc45c7895512462dac3fe886516ae33ac45888af16c62dfc8b88f071be133ae1988b8f12aa248c59bcb6b1d0e1ff64aa886516ae0cc45c787350f0e1e2c3ca879916fe2e1c5ad917119d6248c41c8b6316d622c43fe495586622e3c4aa87870f2a2cdc702495590ca2d5c1988b8f013e027476489551e12373c1e38ddf0981373e4328b571e122dac6e78df09e13017c5bb862f0c621c448b68b6e9d0b03841b44dcf90ca2d5c1e48f091b9e0e845b1886516ae39e45bf8e09848a03fc1c64dcf90ca2d5c78488c492ab2e2c4aa8331171e020403f8083133238246e78b6b21d62d6c4328b57118a3a1c31788b11d0a45ba875d0eb156e325a6e7c331171e020c040807f133238244328b5722e60f046e75173813e027402e805b22e6130a7fbc23d0711373e6e78b629f57006c0744e7d886e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47ee8fd8b9907422e528fdc3b5074a2f828fccba5076a304a822c71f208a1c52030c401072a0ccc47f8ac515862b2c8028e9f1a72254c1bb83791c5a325c574835503ce05ac2be8060a3ef091474151f585920aa28f9c47323e309341c451ef838e11d407d81aea3db083c3ae4f0f90523c3c6fd51eb8d522b728f4c20d06c5351655a87211a89479e5628ac31502283c1ec87bea3cb012c29b42a38546005a8f1c1b11e2d4786208840f00d9477e3cf8082a3bb151c65643cd86c60f341b451db88b60e22546c8ad199e355c546518b8582462a114c39d067a08a458051d99e1a04fa8ebc39306ce3e9a8ead1d517761e4c62251d58f161e645de516598961e645e1405b80b64592889c05b2225454602d9150a2b3016c8ac515580b6455267cc05b19f1335e02d8cd687af016c1eb4cab80b632aa3fcc05b0ff1329e02d8ca69907016c6414b2b80b62caa00bc05b002d005602d80148033016c00c4f9580b63e5257cc05b15f1203e02d880e9c97016c7254ae180b62b8256ec05b15b93cb602d8f2c954f016c5534a9f80b62a7a534c05b14d11a8602d86a099ab016c66a4a4580b62912025c05b009532d602d8cb480db016c03647fb80b61fea8e9c2c1081536664578d98a3a31e8c42091cf8a221dfa8e6c05b00ba005400c801700861dfa1aec83f06ba1dec288805ea3971c843c587469d270f0c749469f80b61a7c34d806ca39305ec73b51c780b619341e48f1701c218640e683670c2e163c10a806ca38b0eac642400f81c2003a8e1c8af1f2e314a8e0c8c7119630da8c1c723230546fe1698222955f228c55751bd878640c21d4c3a9017946ee16a8368a373016c10c90ef0eba16448a851b798be110460a51b597ce08bc61d51b3916e3b0465f8378a2af016c8ab400f80b639dc1b3800f23630b4c8d7c183085d46b616b82d506d546ae4fd9198a35303748d3c3c706c94696312862d0c8a0422588c8751621382e02d80191c1533ce02d838d0f0233cc3be4df38c5e31dc60891a51be631528d2c62f18ee22b446083b50c8a2e8a6f9c62f18ee304446888cf11a630bc6278bff0f9e466455b8a430c8a18bc63b8c1119ca2fac4318ba3076a23143cd8c63177a18f43208c21160a37cc8d1c0bb233f0eec8cec21906cd31de4578c76a337189c8cac0b30211464e3c3879b0f263174629883f1ae94646180824ea30f0c4c3cb88730ae61d1a8c2c05b0d4a1aa40365181916624164828e9d1e0525f64be8986a2ff016c27d8c6b0eae1d7458b859305aa01b22b0c5b509b215828bec7a719e145ce0828390a2e3083c7a44e878f1618c46d841a383463a1a8b7c71911121c5a8a9c51b0bb2454a8b1c12722bb05e40e951398f3a1df2896c79f0ef944ae3c58bd4a24318bc31b8bd10da643b62878624a17b20a45eb4c818f5e3202857c5f50e95420e0ec813ea0df0e945e350598bc21c5a828c92d22cd26ce4d989a8a05322c4646501583a21c72808c62f1a5d3e5e28d91209f231ebc44e4f6f88d611a44cc4f2b8652130a78fc05b112a224c19485df15c229a447c4f1382060212784c33b145e34ca783cac319350dfe225833b06fd3c1607a80849d9b238445a8ecc9df312145ec4eed80b61c340e78add1131384e1208e12815b02b40a54c9d9de636f48cc46f3847e0a221fdc24d0ef905be7668f2481831a147928ab914da334c6668ab1141a3c0455b8f1915761f4c3918e291cd61d24435886d09be077c15885c705ba327464789c91452179c49e8cc90aa20524060867707f61bcc0b74ee58b76017a770cdbd13053b3e5e4833b178d3b2688b88e09d8f2ff41018bb09d7b06a423b4e9b98061f745fe4e87816e054a73fc05b002a0f5a721c7211e3d37ce5ea8c3b18223be45d14d1597b234545ea4c919922307433d8c2a9bcf03e407481409adb16b42c085e29a5303f43134d1fa17a3b02319c633037e290471e4d0d84820e220ecc1d703b205e4024813c9517016c00b8019002a2a2a67dc53b0a7a162427f4cf3835232d2658c04905193206024828a97170c0402e4b87820e189a02ec05b00b92dfe0fb8f4887ab0d141ea494b8f22252a12dc25504b507ae47d81ea80f70d1403d4b63916640525a1c7b31685280e31b8b6292c71e244b147d78fae3bb242cc8b31405215e42b808f10b12dee04c8f6e87ab09541ea494b916e252a12dc8fb04b500ce014803283d70d140f5407b91f601ea5bbc33519f52dbe04a90ec96d72bfc8284b63876a23125adc8ad11f92d5e3919162960322d48964af18752379a554c3a715e1280e3948e7e92771e34554491b90524572427c84321051ff61df91388e2318ec86e45af89924042273c2b509cd0a9617c90ae83e307c415240a1816e32c204fc53b0b5e14fa04ec05b002e005400c8a508137016c00b801500322a72041cdf30103016c00a8019002e2b5203fc1ab0721017e02d8d6c80bb005c580405b8ffa120c04d805b16f601743d687a90f3e3ed47638b8680bb1ff4041808100fe026c4cc83ab0e22017c5bb863100ba2e2c050809f013a2e1c501889d1236390a04ec05f16ee18c404e88c5190a1e6c640409d8ffa020c040807f013626645b188b1072a371c02f8b770ffa020c040807f013626645b183951162016c5bd8cf31d9d01763fe8083010201fc04d899900be2ddc04e87cb1d7a) (ReplayFast.packedGroup 6 0x464e3c38e669cd32eac45c8385178a0934595877b0c4a1e1c73448b9820e366a091c89b11260b4419640f3915e048c08386e51b0e03cc6cd8c1081e7048c0838d8701e6231c45c4f99935a259245cc4750dca041c045808d119e3e6442d88b9126e24627ccc1070dca366a76ac6e5020e1de431640f3824611d4083838b077622bc0799131177903ce09181070dca22e4079862f0c4d03ce45788d301e644c461d40f38a2e22bc0799131174503ce45788d101e644c461740f3824611d4463810707160e4c0799193118903ce45788b1226203ca48bc83f1246246208cc3b5115e22c47e887cf06262adc55e8f791382254c40e88c5092601f408c89b920550e161dd8f6a8247245c0918473070a1b547cc89ed21463b528aec3131ef1428e28c851b002a010a4f6c24b002e214c4f64f998daa22bc04e850f1dab19043154917824611cc28b88af122e2e8c61d8f99013935861dd9202922f0e1409184730a2e48341c68d130726245c7f38cb510a620fc9088ed5002a382c00b8d6102b2008248bc3850246361c2398517122e1b8c7ca91cd1daa026c1328d609fcf18b428d80809f7f093402e88531fcd048e1c2812311731b546b34123870a0e2c1dd83930722361c28b88af1162048c45c8ba318222ef461d86df185e231c46980f318a522e612684398dc60172132c7871405048e1c2838b07760e4c1c88d870a2e048c092c24d165618b2091c8af11622e8c6088bbd1876231c62988d1185e234c079c6750c6e06fc5be8b4117fe0fc46b58cff087610e455b8abb157a26345318953118a1bec24986bd04ca25c409181251312028c079459d908a2e2a1c2c8d3115e0e14851859d1876145c5d1810522ba0e4c45c83b5076e0e246088bbd118e487c11e8c5307ae00fc3718515244a31448e18907119e313c7df8ab71e3248a47e7836303ee08648c18c44a45315542e0858909b548964918b7b12314576851859d070a041428b88af22ba30441dc8389244a248c5bd89190dc639fc17984bb0982489e20e81d49f7f23444678c4f1f7e30ba912c8af070a314428b859d22ba30441dc8ba3187618dc9128d491779489645783850a2e2e8c2ce8c3b0c6e23143c391b918c5470e1dc8389020a470c20d841d1f9e075426082f3240e0f5c11e82730dc600fc28a85550c4a136c56c860f06cd470e25e84bb03aa0bcc0338179065e09cc1b5515d915e0e145ff85171746167461d915d087610e48e152238f362ef28e1c1bf115e2ffc31b8b7d168203b44688c2f118e314c1f88cff0cea2adc55d8abd131a298c4a98123118a1bec24986bd04ca25b44ab8046a30f231c629515d915e0e142ce8c3b0a2e2e8c5ff88c722b9428e45783850b3a30ec28b8ba3020a11cc1eb8f998dc622bc2338c11076a11c45ff8435118e244c46890a3238535ae1f88f991ad5457662988d121470fc46b58c2f1f33281c69c8cfe8b3b041428b86d50b3a24845bd88d3123211cc233838307ae17647cc88c721460d94169842f02f6060c38d50a3a2ba1c7438d863b0302039a7ccd18f06ce18ec0718e0296f7211c42283d68b3b190436a90ed115e0e1462886d50dd2145c5d181051cfe11cc463921f18a62ef43cd83b716f63044189859d188a3c8c4698f9917fe233c1f88625189e3f4428585230a3a2af401f8953042607d446284930ebe0a6c31a81b11026308435287169f3322bc8bf921518413c8e73f8105048e3e6401f4b7b877224941c48b8b123116763ee83b70f3622bc57f889f0626231431a9223156e2ae455e8f191e02254c8c38f231cca428c2ce8b7aa4474664910c8d317fd487e1dd8d0c870b48241c290b0a43b01b427e8612870b48240828517070a0934122824b07ae1b8c80f8ac11c6a486e56c80e700ce087a041c77d049a020a90cc2cd065d485e3d3877ea42b18d4462520f8c92461430b451781fe145a904c85310aa39fa28bd20f2412482c1de838d0716093412584750082017c28b9210a427086c8a8875ea4233e54316520f915e482c1de903108ea11cc04e86e3213d48269059209077a006c07b80d3071a0e2c23a921122be02e4907827706cd48461de80f7071a0e2c9058475241b017c239920ca41f04dc0b888d102ad483659586e30c59482e45688af2415482645788ad2412482e39c8c54a4130ef4238903085cb31545e28bdd1dea3132158c83d046f0c8444b41dd83ba0b9415882369ae335c437e520785e60cba86ac82f21a9481606e8364a40709141c64cdd8c9a3372527c8ad117e22f475783930c5e30e45278bbb07460ecc5f48c0f19bb33bc07f90311c66376c02f4a4f872622b40248a4f181e0e845f48e9319de03fc0e382411bb60172527c0491bf2074407e8f8701ba293c18f83251cfe01b428786d30baa14dc2c78716949f01246fc80f903a23e1c06e8a4f1e422fa407688fb0506089c66e84b9081a0dfc5fe4a4f842a08340368a4f0bb6142c275853699bb01246fc80fd1e42017c17f850f0baa120429e827919b9480645f8eaf07360ec461c8be91e722e827e7c41d083601b2572c227045e33bc5f449b38c5e1ba458d86130c2e13dc06f806c84af1004572848d06a62ba412b8237846e26cc1044061888222d43b4872b00c10aee2008a09156e2b14133848f192e38b415d8efd02ce3f3a8ffc8af11622faa8fec3bb22a1)) (q (ReplayFast.packedGroup 6 0x18f472a86250c4e041c082809d1e463a0c60888c718a610044678e69189e137428f84fb0a3a31143e98e6f156e3c645a1874d18c607dc19082869cab18f487648698c7a1892062c1bf0c6e0ec44518ab715762af48028a6312a60d541a988c521d21bfc72a8493018a25a443489d905c140f61208390a03b11cc23a80189cd3186458b80e49c4309041c74d018786388208fc11f04ca11cc4898d00802703cc457801324622f52680d0a30f09004e918801307620eac07588af18222e8c5bbc4672379004e45780eb2462004c07f8ba30c6a1b0c629863391a623443198bfe95e30c7c14146c3918e03aa319cb77185d004e457923101d6228c45086330d86294411e8013023e0e441c68c1108e211cc1e18bff002e2e8c1f786e30a1e18d406483550c5634044f28641185e254480e8c3a8d8722bc91880eb1cd21b0c37286270c8230ec23a88af246203ac45191bd161a2e8c1df8c1115e2461a361c0150a1e1b0a734c473048245ca319c8af01d6228428586290c5a484468086450c821aec3fe8c2f174630ec60886710c65399642991ce9c4311d46f8c0fb071d2cae28c80429317041c90446c3a46e1b8c00a4265823e0e448b992091cca00fa08fc475229d03ae45688af18aa03ac60c811f0d8603fc0838bab13160934595805d0c4a16fc36982650ef5262e36188ad115e315407f811f01d603cc289917d0c4a1e141e88e6907111b0e08f88ad115e426462a456b8802123a08fc8ad115e3154289862f01e622b45ee80eb18320eac4578c550ad603b407f861f1756047c5e282452469047e31783ab115a22bc62a88a3114238d43208c291886032408f898b1a12277c3038e211d4a231426e86c3189915ae31780f3115a2f740758c19075622bc62a862d0ad648343d38df09cd348ac91c4df1848a38dc3bf9239072115ae45688af18aa1ce445688af18aa31fc5e2862d0c5e03cc5ee80eb18320eac2b591cc94cf1e843c0456b8f3a1e0471b877b048a48e41e88b0d219e299a075c0f3115a2f744578c550ad639a46f8824d048a092c5e283af2326375c836877b00ba38cc0838465175618a4316838b0c5e335c0d386e11886482c81e8c3717ba228c4508cf709de30a4533867101720c2407581f700ce05fc83c8f5b0ffe236a905c0f3115a2f745e283af2419464e45688af18aa1e8c2b550cf89de40f26f8c56b1cd222b44578c551ba637c486790e510861e12867c8ad115e474462a4df18f0a210442180169ba7041c23283909097146c2328463245915ae45688af18aa37c42b5810519ed15ae45688af18aa37c467b8e69115a22bc62a8df11ba6041c2b58a6710960934122805d0096280a425c1071ba61e14425917d009638d431e84ed14062c8c26d8d6d0b021b342b2456b915a22bc62a81071cd203cc6f88dd31756092c71b917d115a22bc62a87851096316c40b878717ba0ec42b58f4907ae16fc6ea86248ad722b45e2878717ba0ec462f8b8d115e315458788a303ee1e7c6268225151e1f341568a6b14e6358c53f8d1915262d5c1ab8de910d6165c062856b219d39a645688af0a2631526e9c0ff1bde0f046e94df1915a317c61488ad115e31546f880ff175648cc3cd8e689be322b44578c551be22f143cd8e6924162eaa734c0f3115a2f741d792149ba714646e98a669ccb14643c24df1877e480a520ccf3232d280e71a863d0b622c8a28bc2f5113103ce45788ad01e6315428988ad01e637c473486bb115e315428b8bab1142464c1c28e6514ce04148b986291a62093466b862f1832310c0df8cf71852280c00a81a70dc202e461b80bb0ce229043024a038b7e407c7b28a02a44b05e40ea4e659cd248ec0d588ad115e03cc62a9193070a2f1491286d3003209341c487850f020ee440b91c310961e7c60c8c5f18b631343e68e65152a2a4c78c8a811cba2d5c26e854109b5489673488ad01e648ec0d588af18aa145c5d59193070a2f141db8c430c6e48f400c824d0f021e7c912523d915a22bc62a85bf2166407c62f8de9189948ee45688af01e631546f89193070a39a435d8517175622841c886291a6209343178c1919ae310c0df923b0ef616fc00c86e1186e33dc614867114061bec7b28a5f09de28b426d85410cbd48ee5d5826584ca310a8c9c8ad0a2e03cc73481ad2476017c4578c55048a37c491c877b115a2eac3698c430c6e464c5e2523b915a03cc7348df1247222bc3c28c54a47306b42df830321cb005400c8a669be339a445688af01e631541258df11ac20e14311922b0f0937c645680f3178a22b407988af18aa37c41258e69113e144c71b87850f3e1e8c40b85bf189a317c9158f63071206ac73f884b07723d2462d8c1903ee1f348728748a45716fc0d68303002d37c63c38df09cd322b445780f318aa144c73488ad115e03cc62a8517175648ac60c83b50c5a18941c3862f246b44bc3c0522b81e622b44578c551cd211949158c5f246a1e6c28b8bab076e38d490a8c28a46f0414316523581e622b44578c5524672f14918c24522f948be232805f0772118c73f838ca45b005c851522b8c5a0e1c8e18784a44b0e14906cf65118939a6456851701e622bc62a88b91cd2144c5d58385178a0edc3168625238618bc8e6cd4918bd212e426884b1cfd470e42088431cfd39a645680f30a2e22bc62a8e692161) (ReplayFast.packedGroup 6 0x14b428e8624a30f318462c8f0f18a53ff67fe8c1ea29f1b7433651078e962d0c5eb8203177d1276250849d113143a66238829188943965e28c4d20762f72798cf31188e1ca4622503b8026414a815c48518753ff63428c389ff30d8c1b483c901cd3f9e62e8c6118b2364c6254fa1983e30a46118d9318493c7631789b89de3004c762cfb5117d37de0098bc717b22f4c6328c7c86ff22d41bf4de980d201ac2184dc7925a40526a4c6310d9a310a68fc39316ff004c45f4447888e11246474aaf84320f141b54a7180263b12533c01721c929464968ffc93db16242c7871e93831ca468f49b9802622f24abc31f120f118c26048b186561e9414540c18026371c3094013802622c406048b989d614e4457c58109b522b60368fcf2409227e10686f29093163c7e744598bc237da0dfc7ab2371046632380ea82070d0c4e840c1823222b48ff8bf30206030471a8be282071b8c3728fb6818347fc28986250c8a18b40df8bef115a2fcc8ff88c717e2040c5f487950c5e2c945b08ae30c822f9c4628f7b0f4e11645f6877b102e48240c380c0820718bc0df8bef115a2fcc8ff81190c5a191444f8103109222bc450c23f14cd212608c91ff115a2fcc46386450c5e06fc450803f103a212445c87a117da2fc45f788d117ca19ec78e84dd0eba1d5c26d82171f4122e60df8bef0c5e22be5d78f7b1a91227e0849209003620763bd87850f42093a081c1030c5911664248d74862718fc8b642018c7e262c07086170b1e2be467c81fb842a0daa08fc0fd1cfd04664588013115a2fcc8ff88550232090c3614119915a22c40098bf323fe21540df8bef118e2fc408c87dd0401046600988b1115a2fcc4688be502322f9c0fd88c717e206fc5f7811f175e1e6c16d8b2516c23eb455c8ab11e0228341898459119e2fb2189c1990b360c4a22cc013116222b45f988d117ca04645f381fb118e2fc433a811f05b62c945b088a10cbe19842a68193062701f4500845883f722c400981bf17de04645f38baf115a2fcc8ff88550766234c46788c717be2fb45f883f10f9e238c55b81fb0403407c5f441fb9162004c0df8bef0f9a1e6c44f8f190e8e2a3c4628de909ba2f1c3188b9513162f8a08cc11f1162004c0df8bef175e1e6c48388ad17e647fc42a82db164a2d8445786d5118e24645f8892511a6233c5f08bdf17da0ecc18983f108761f3c7bc88e30232207455b896d00fa27044ab89b9008a40aa08fc907115a22c40098bf323fe215445c8be1023e1b544928918823f22c400988ad17e647fc45c8be110aa23445f28be7203e22c400988ad17e6231c5f88675037e2fbc5d7879b113e2fa43ee8e291f5a137455b8f190e92047c10081fb178e27b45f1898b172a3dec6f449ed802622c45f4889f037e2fbc4568bf3118e2fc43ee8fad156e3c643a481f7156227cc33a8e29164a2d8457188a30c62138426f8a71118a02ec1c9836b07da10345ef891307c522e6458801311722eba4c5c0e115a522e64588013037e2fbc4568bf311a6233c4638bdf17da2fc41f88fd113f622e248ac7a10ef9244e0a28ff8920f22c400988ad17e60bfc8ff8855216122e61d9903a8d87144c90b463385fe093a21cc6e50871151671a8cf70dca1b8c73f41bf802622c48ff88ad22622fca08fc89f04061d22075c79f22fd004e0df80eb002609942a2847308ea244c7f389ed070e047a2a2c91913160e4476a812484cb1b94371891512220994040401381d606fc48385450026144c873454581d606fc48488b881e72ee43cd8c3e802703cc0758013037e241c48489ed214618b4312877b01fe18bc3c38545175a399c5c94545802615141d7910684cb09341c882650c4609222a2c7871ba906fe07580f3115e06fc2a286c318a618cc628866f11a230bc33a867b18763084490904b1a5a18ec88581051de21c62319c8af0d86314c2a281bf01e62f540098bbd075e03ac451879b0c6619bc46988d1119e2ffc6178c4f0cf61f3c610810f0176442a319cc3b0a8623122a2c8af01d6461c4578545187606fc0798013177a03ac3198c510f3629445548ba294a32f545de83af118a18bc0858635184234b4312850b0a1e041c0828a51013a3c8c239838911a60f445ff892500c62dfc48c4633837e03cc4578bd500262ef407588a30c6630442008e2d156e40145578c4515522e8c7f58c211a5a18ec08284fb1cd12aa607f86430c4d18ce4908bbd1146119c6ff891911a641cc4228bff1746027475b83f7020e2adc69690051fd630822a2c8af037e150c0798bd500262ef41d780eb0a8a2e8c462878723aa231c62986331842152631e917e8a8b06fc84f45438c5e18dc87141bf81e622bc5ea8013177a0ebc07588a311421aec36a86e50dc61b7c61d809d185e0b6c23986c318a619d48748a0714be06fc5d19073182210047168ab7156240145068aa906aa0d4c330865f014a057c0fc922116fa2d0457f81b70a8a15242a182688a8b2df45a08aff12e22dac2a28940837f18dc37d86f9118a06fc2e187870f363044628884712460c8c44d50e99a723adc91050cf81fe0f041c740c5875e3aca009c0eb01e622bc12a923117aa2bfc5be80130d761b5437286e30dbe30ec04e8c2f08e609048de8e83174630448c384010cea03144724013915e004c9188c2101e62f54075889f2096))) (q (q (ReplayFast.packedGroup 6 0x2fc41d1929ca5ab2d0c3a58bbf03ee475c6e14f0d9e1a4382969cbfd25a3372c5ff52cf886e303a966d2cd103e206c62752cd98a220a462b52cb85f60bd416c52c99ef622fa963c8bf258b2fa41cd8bd2a5873abc6144ec3989a317c7618c60a5831e1c82b52bf80261e1c76252bd835239fa95dcbed0f9e2fba36fc6df23254ae61d18d98a56f2f145ee8feb17554ad61618c06a5671a6403641a3a32619a40d1526da4da118c36e8016a5631b3495586b8a55b308c9568c28a55f3adc5ec8ed117ad4ab648d8c20a55706040c18368a533023494c4aaf9da23002250cfcf155d127e24f84a10e394aa65fb8c2903d62f320acc3b502b140564929014a54f0cec4a552a5a38a2f6a951c3bd06cd4a860d481a50172021294fc3f707e22f2a94ecc531b322f0a94dcfcf06c9145e1818516a533023c2404f4ba49e3d2a91cc32924713d2e6b18d3911c23d2a0d1c8d503454a5e8ab8368a52b00fc315529398aa4a466428c5ea51f2fa41d28ba0a51b13e4036527b9d3a246a0d1c8d9034548b60f38256936731645f88c53204e2f0a24ac8e50d0a308c7e88c24834748b40d184950f0e1eb492044959366068c93d87530a5a14742778afd0c5202cc24a516197fe45845d852699e3a1892916d27b245a49a2945c85d010149b6231878724d942d685a8bdca51330fc61d8c3d17ce31b45dc52879f9e0da293dc1a309f6068c3c3927b002622fc3d68fb4a50b0eac5bf52838f0e347a93dc8d1136648b423e847903461d4c94183bd06ce034c93d5283a45a11f417f84790ea61e1c68f9281a31e0e3293fcc5b0f9e317a916c08d152e48b293ec33507de0f8a93dc4ef010d49e663088b318a534de69b8ae6a4ef304c48d8c10a4eb30a45ee8fbb1755068e46c81a29d8f3b1c5e452738c76499a938c39307720b0c92f5263a4c619b285ed0bd17a949965f9839b17b9498e8668616a4570ee456041a391a2068c4d9926524c648ac24086170a3a13b467680b3010d4996932922b24d326cc3c3846324d249b678e926ca4df0ec4460c013118149b636e926b8032005457e5269a456118c3c38f1d24cf189c3128e7f020a1454021526591a2068c91589b308fa11e428e84ed19da0414043522b811a48aa931c62f0f0e3dca930cc591052314a92fcbfd18fa300a928c3c906c9491e00a802098db08bc25441a391b2068a632cc6518d919ae7578c42834714740d1852d0cd6189291fcbf7026a2fea0d1c1a3085a26cc33681ad0dba006400a923b8a5a2bf291cc929113148466268c5b1cba317a866c0b524213d2e6258c59219a317264ccb1f11c52d1e46588d11e96318460c8b4f093a322c8cc41a38a3a0bfc181878511a20bd426e878703461ec42968531168e118c92a8c9903ee3c341414c999e6210d431286bb247e3e8445e86cd0c6230e25a3c2ff06061e143d88f311196234417a84350f0e11e40098b470c4a1aec91d8c9924a212725a3c78700263cc41dd8d13050607dc312923f117a1b3407f8b1a83471e1c00981a3168e118c3d79056a20b004c6138eaf18812d1e3c387af1de112765a38c60834723440d1919308f24414468851d05fe0c0c3c287af1e6210d426e87870a5212741b181f7248e48fc919510585ea0c0c7e7849b0b1222620d1c2ff0606232c46882f5011610b44d98463220a01a4035858924b6226449981a30d9a19b20d1c153034602d4689821f06d1441628e87851196234421684ff003a14b429487af113224cc91c91050e2d48e646888cb247149765278c1ea4b701a4035842e936723644d94c99963e32644808ac515863c6469c874711c64966607840117a532666268bdd18be30645a38c8b193149569228bf3116e3152926cc17191a2fc28ffc013249926ce8ff922b002e0bec02f89b30ea607d2929c787137149060099056a45706b40d292410cd926ce46a922b01160bfc17d852d03ea006c8ff8a9724aa147492988d109ba26ca92bcf190e9526ce3c38617086a004c0fb86bb1e621b34676925712022b1478c874b187222f458d89b301fe082c9195257802610d46268c4313721d2c31b923b1756118c0708fa8a4ab19b49088616a4a70c0c28e8248a49f2c7c9278c4aa4a3312c62c8d9318b93ea65f98fa917b948ae46c922a85430a840fa524f98b21f3462e524da3f622fa925c8bf07260d8a924c013246a3132923cc4d18b61c8c91f5233977631146238be912363a74813522ba3fe48cc3a9922b2483235454b523d978a366462a5233a3fe1474296801f09ba13fc216922d00d248ac035801b02a619b446a9233002e0c0c21a923d2481491645988b517d5490600b824900364902921c92d1131490679886bb03ee1e1c3668629021249047d08013247e3abc61c52419e621aec0fb87870f5e0894009923f188e2eec6268c4515ca3c3a91fc0130d761d2c45e8a6b1a0a24046a4cd49185148f6181824903ee10d43c384630d763cc43668e23002648ec3a58b1b117948ee4658a6b1972341455c89011e9631845a79199183148e63d888990d9a24ca91acbc520c63062919c01b02a61b7c336522ba45648b60d681a50cd948ae00b805f05f607d290bc47508e6005a908c17302a5368619a8da0a41b1ca43b7520b98461ca4610520998ba2f0c5f8885118a546d68da8bb8a3ff1b748c951cf9f9e47361dc8362a327) (ReplayFast.packedGroup 6 0x23f298bcbcd04062ed28dbc901262e39048db531d981e36e45f44c7398e64c6e1d083a317654c662d885bf11314c5e6098db917d94c566338c84860b08ec1825313977a20a45df520197a6480460f5311a59a23f296cc84712464b62987cbed0882304a986c01320693ebe720881b1f5d4c2e2dd85bf0f094b0600992c099971f3c6658fd0a36f46dc5f75309982211045f543d787ae3092983ca810f7d020646c8080a4672fa4607844124654c162068b82a607303c3e98c12a6031a1461152ff80260192958cbbb1bd6303a925c0131d5d3f9e6099063177d0a861508016968f23545a348f3903e1dca36fc20311e62ad2350cc11086e2faa1ebcc5d0d0a30fa062cfe718a502063c380810ea60f5c95887ad0f521b7c00986970d3a031400986a1084a492a770cee11a8d4bf66a38dbd1de54ac636f83d725620202978c81f1de54ac6296858f0ea61e1c28e84fb0f5a4ac400986250d9a4bc297dc8e5253e2f247168bf4a5634ac48c94f43845e3d0a7ffd29f1ffe2f227a3c8e511c23d1c3e78c031a8e3052428cbb117fe300c4288bde87af232c04087a907ad4b8e4d98e9d25c54be660b83b317854b76324916c9917240464592dca3b3017473f838e991720a494543d791aa1b7c0408c8b07ad12563e7886c87af004c3a987870f5a0f5c1af91d9117e0e4c1b18fa687af1e1c3d6924112620f5c3cf87ad09f64b9c00987530f0e464c35d8b7f167e0e4c5628ac306c63a3469c8494a5cf317c62a8bc510a22fca645c1a30f0e14b428e8c8b23254b9660181eb17b14b5e60081eb17ad02de05b803ea14f429c603528b97fe10f4608528988822fd2762cec511f90a8e15181f4802300fc0208010a4c72f741d58c18a11b423460a523b87760d8a904c2cf086147663c384fb0f5a13e47e780c5a5520b0c5d88bfb018a2f228ebc3e122c3064c0a6429987ce0f8c17382989fff10045fa4839907224620bac1751ffd453e1d588c0a19b30346728be6892b1e1c1f687ad24121254944504da09a2f8a040c8cb0101415e059803ea09b10dc60443cf879e2b02815cbe917da364c5f74fe78d0a30ea7c2c3c506cd020646a80809ee70e6c1d88b949e972ff464d8be89d8b3b0c40f8bef1666300a761cbff16662faa6c0c20b05052cee626904d1d852a5e5f48a9717a52b565f78bd9152f0e6c1aa449d841607d20ebca3d027a0f2c0eb424998063adc5ec40819676068c26e878701021b7c124866f0a5a127428e80130f4e3cc49668f4b158623f435d86248e9f08541b143d78d9a4b92124c2490f0e14b428e84f70c2e189467686e10dba4bac05983d70476322c8ca80df00da082c368c29b03e919a65f4848517dd12d62428c1484931b7c3d3852d0a3a1374124835f8d9a464a124c7870c4a03946c0812b87260efc6ca8b4681cb1aec7d08fe70026054c7578c39205630fa040cb3b03461b7c04085290a3a14b43d8835f02564b5c65080e50f0a1d3c366926281cb1ec43c380e50da21b3c9458013049a4582072c5290a5a498c9728717152e24c40e784b5011e0744072801b01660e2c127412b86be020428e852d0f621e1c8c986290dc21b743348e7f0c2e02cc97582491e92089403382d301ca04ac0938013111e3b123a7c5b9152d0d7e040851d0a5a1ec48c986690c2e45b406d8f850e9e1ddc2df83910712217401f835f1e911d3e72d8ad4810313fc03580810e9e08943d887770a3a14b43c391930c521b8436e928b1e9200fc8b980f91e191d3e3d880810eee205c28e852d232616fc42e808b05fa18a43a7801b01664be23a7c52d0a3a18a426e86bb1f42493c3c3923b03ea07dc97380130212054c47e8ac51e323a7c3a78a4e82a735247b940818a3a1ec43c3878502a643348c986d10d9e0204009824d20ad433627f806b0f6214743c28ed300d214b43c390cd003618a40828013117e4bac8eb50cd95aa03a412580130586475c92f41538a3a14b43d88153219a006c97550cd8a3a13fc034842d19a214c4296878715aa039c1248013219a464c0d581a123b14336866914e82a71ec428e84ff00d210b466892f90036054c3709192a5f31e1c68f8ac082a72b540a98249229f453c00b52f797ea11045ef52f5839238c2979c01325e30b0c5d88bc9180e4bbe1d78d94a5db0fdc1f352eb8c5202cc57e4b3b91aa2cea767cf351d9d4ba66e58c54a5cf347c964c38b071200fc1238e7e9677232c8c986cd167549760e88e30a2c322fc8b086491ef5458645f8f7b22da3e9a6c0c6dd0dc218a45868e7f21c22bf259dc6df23261aec0d184dd0f0e19a429685310a3a14a43d187af1e62004c6458f0d2592415c45f916d072613fc882862900d24b540938d81111e0fb459d8bfd17d23ff48748e1c96772cec5358cb91a0a338455c890122c239bc2258bec96772cec5a183a3177d36066c0925b158a0d8c78c8e9f03ee1d2c92e52d5917e0e4c79886bb02820d9488a84b1095a226440b88fd158a3c6474f92d524b94b268728f7322da3522786c0132591322e00986dd0dc218a408283d71e1a00fa24ecc4d18b6318424e8c8b1e494b9629685290e294b8e6028c5318b22fc44148c9a96772fa45f68f771675498e33687170336498a970cbfd087a303a96fcc05087a305a96ecc01087a304a96dcdcb18a54b661918898a5af1a4c668529d9786)) (q (ReplayFast.packedGroup 6 0x22f445f93490c5e18d41d18ba520922fb22d2ce8b1599096627087e70e8d05be1ec80c500261e1c0b78bbd188a09642fe85a51196314a2fec787158622fc480839307460edc21a8beb20622e8a2d2cd631a722d0c79284dd117a22fc2fe83b71842262c5d142598f0e1aec45e88bf0c5e0e8c1db90e317d505be1ec80c500261e1c327882915ca096456d8b590b4a23f45628e8d10b205bc4658bc282df23f45618a811a722b1478c816f23062d0c7378ccd0af20af40b6859f204602422d2c8cb0d762f0c45e88bf0c5e0e4c77b8a771e2a216212cc8bf1196096222ac62f209109661d183931e62096422a8b6114aa2e2212cc3b7076620a447e8f0f158a096478c8e8d23061d2c4d98c17175213744c5934688ab0e8c1d9839310523cc4327926d0b4a29dc5618859123625745358cb914fe11522d2c3a30d760edc3278d631a7233f445e862f0b4a2fc48248ba88b4b2d0c49d8f251cde15e437585fd02da42a222ac5a508aa0b9c663907f099614142a88a29144111562d2803b033201f44b88a01144611549098505134e132c1ee87c492bb1aec1db8dfb04b2460c4d9895d268d49b660b8be114ab295477bcd631a723bda909c5a5099b13342824ae5818a2eec1ec878715ca36541d983b7181e2e845c1898b220f3f3c2c8808095cb307c6ca83b71742441c5728dfaa40324b48aec1d108b1441e53e89f1149d414e49388f8a06b066c0b881d29e171784320871487b3232c1ec4869a1e21f121ecc0130f0e40d4062878707b221a47854ec78d264242434c0131d8e17c479880130c9e20a482988691ac634e45409107230633f47928e6f199a15e415e816d0b5e285450e8a2700b201cc0484869905229dc561885911fa140435d8868a0a72eec9778bd287b3004c1ec8c4717ae414c5df4f0b977e4bbc5eb43d980260f64763cbbd17aa414c62243d9a4823cc4009882911b20f6452aca77158637ec45f891b044e0e4c78543d99ac634e454092010fa6441c8c18f251cde1efc98b8ec707b217e480747518406460a062c7ad11aa031462d8c550f52317c40c801311964c94630927f0c9e2a443a88787178a4b9c8ae8c190772484c52a881922ba3064614926d0cd5352e4148ab715623a346828d4b241949b61dc864119ba1b346b286251bbe04142f9c50b008503163d68751119623643d488d526724afc3c380130be60ee490980c514ab1a7c83340c5a57e232c46c87a911aa4ce43c380130ea217cc1dc88bf268a4d1c52a86bb26222b0c9a48d3924da3b4461086cd01894d2661186cd1d5e30f29a3c3b9178644141db8cdd175149b63c380130f521d4446a88d911964ce42f992bf0772295435d8f0f044e0e24232926c94ab004c45e862f117e235446c88cb0be64d1c3178bb50c4a189c824863514a94d1e1db86250c4e412452ac50b020a377c52a5345978230941db8eaf174e3ce461f5321a45e0e2a909c06b24254afe00992bf0f521eb4990525ba3fa496c91d53218ea21e1c46c88cb11aa17cc990898b268a2ecc86f8b98a68b22fc9a1c3b3076a2e42990d3431766302445f8eaf076e4c846065343917e0ecc1da8bb517223abc79c8bb8a6832ffc4148c009ba3004c6e8533fa38a2f7299ecc0319362fba8c9cf6723254cb65368ac6a5c70ecc60951e78d1e1a344b0515d87e24572653c219194e1d7a07bc0f7007d31e65e092b918a117ce32792cd25c6214445e88bf0c5e3dec63c932d158634e499e88e311c24cfc5f68beb17c61ca42f991e6a67f0cec1d18bbd177e2ed42f9900ea67b4aec1d18bc10f9e2efa996d2cd26224cb464d844d089e2fb45928b6117de2fac95d8be30b363abc365459b8b36169454a8e8d10b14cee5e6839b17c54ce6009878725ca490499c81eb05862f545d68f392666321299cd2e517fe2ec45e483af19094cde6e38baaa3b3021454e80870772476299ac3f7066a0f82999c3af076e2e4a998c69325b94cbe5d883a317bd1d463a88080a65b4b3466752bf8f5a4afa992d32517b94cae74f8d40a653211444c5327908a2462992c787117e4c8e1d787ad178936fe6df88fea6433ce45cc5035978640d45ed531f8e2a12c438b53018a16136a299c71b0a661c62979c3c711594ace34a92b2a5ab190c6e3412b88ba04aa967c6930c254ac65e183b7175139c67388baa92d707e419b822b12d54a566298bc3182e49c61d98d98a4ab357c85351939802301c5ff8bf51c9e2f7a7d0ce3323b137ae38984be968f2ed41178be2911f1f4c607453180864a52296d25518aa2f1462d8c1917e6301c6368cbf1e85068e2df885c82a74c0461e412b864612fa040c0812325039600988c28103232c46c8081034613743c388d111aa14b427786cd09da1b74370801901ca1e9c00986bb1f4237ac298812b02a514c693891f0825740ac45f83a31d5e2ee2072c8d111aa1e1c07287b102563432296c8d511a2236435d808109ba1e1c27786cd09da1e8c3d7801325e614b45a388bf19164ac41c98ac515863c6469c91051dee3f9a296c78709ba234446a84ef0f461ebc97984ed09d614a4298852d09aa007c0d18fcf0dc218a444792d5259e054a96ace23245605e47ae52cfa5e6004c78692e3024e072c96a5283a59e2ff26f5c013117a18c45dc8deb1819223e98f9283111d4c7e49686cf097e0c8c00c4c8b9916) (ReplayFast.packedGroup 6 0x1f745a88b0f171a004c1a2850709060d7c61482591a72238c47082bd0d1e102c1a189608cd7238c1f683628a0f03140b78065189a318462f8d390fba193c60c9199152101964d380c500ca141c0b787b100261e1c33588bd117e18bc58d92c5009237ca335c9a7018a019461c850700261e1c45e8eaf1636212460f45438cd61a7a032c16f134e141c06287b100261e1c0328ecd0a8632ca774cc410c6e2ea2545cc3b0c6e2e8a2a1c013018a05bc3d88507134e019476687870c8a150c5ed88bf07362fc482480ff0dba1b843fe8a8a8a87121461d8bd5117a22fc1cd8beb0a8603fc36e86e10ffa0272766cc3f17b23b348008ba69d9b1e1c3228049117e0e6c5f78df3a09203fc74b81a10dba18a43fe80150a16005c0214cb39be6121477440658f0e01946598ecd1dd330ec7748ba29d9b1e1c2428df398823ba45d44cb398a230fc75f8ba680cb21240324a01890a30fa424c98b062621245c149a78a0e05bc06287b10026269c5004a4f9966307a500c78714022f4c52791891741293e79c92c694031e1c1af8c1f14022b1474f8a4f117a32ce31a8ba094030f1432086cd188a312440f8483199e10d446c8f4b0c4a2c34287850b1fee47624d3c50702de004c4d38c5118a61f7450086410d9a314c628878706be308445e86351746074479c8cb317d63b345ad866f158e1c5c78085c310d528066298c510fba1e1c45e86410d76314c628878706be308431a8ba303a23ce45f58cb314022b0c5638d391e022384435866f0b861c5a500cc9b11b22ffa4d3c50702de03143d880130f0e280445e88bf134e2ea431a835f184d269e62e881f0e421e1c79c8bf107362f6c6f98ac5158e3c647468f01134e2a947398501044e3d1a578c23b15e13d1e32683c503a201240a0853701ba170c2ed887100da0c1c95f4df3993623646024a019be60d7e1af8a009be705bc738848500261e1c45e88bf0c6a0e4c5d38f3917de0e6c5ec8cb31be62b0c77b88d518ad37ce46c933c996723549664ca18736394a283c16f018a1ec40098787194232cc7a38c491896303c45f8393076a0e841d58ba117d22f4c6f985069e8f1e1c7a38c5118a6304461d88bd117e37cc646863707260eac5f58ba30a0e2f527a3cf4718ba305c9528f471882305c3c388bd117e3234317863707262fc42838ba89e8f1e1c2428c15187e46b42428787117a22fc75f8c8d0c5e0e4c5d38bef0a0f03840248506996732840b780c500263d1a032ccb300c93d1e7a3806598a23114610806518753d1e6598c4918723a9c60f4cb38f0e39c488284851d5e30fa650c16f1262031400987871e8e32848c987872586303c6598bd2a5871e1c9614ca18c8e1a4c9988ca10c26038c2949044a5874b0c60b8bdb0756372a961c485249b30548d6ccb317b13d1e3668f46a3272f546598c10a15f0eac5c94f4782de03140098f4718a231146088c7d076a0e845d18f3917d53d1e0b78931018a004c46c8f471892312c6078bfd103e4bf433790aea1cb05e40bd83649e8f05bc73888d91262004c3c390af117a18d47a350af8c821c5429186249e8f05bc0098f47158642bc79c88d521c942be5cb8b9925e22e9a7a3c7870cde34e48578f3911aa3d1c92650e5a59a464a857cb971732351c5d44e71984a1214613416f8f5e05ba299c0a9019d05be0b78533018a313462a801321ca301c85786cd18860b0c73892c318854396062816f215e46b462192ef21ca310c6268c55260a3b1a977c16f2587004c96151ad8d9a14ca857c0c502de4922299c8cb0a6517e649488f90986072c54f45338f5e05bc2fc8c430a66236460392ef018a313462a8013058639c673883131d8f3afc5d54e7182de004c16187870d3e22f462186371756262c07083c70cd746b404045f98a664bbc4968ec68a6705bc0098787185219ac2fc816f25de1ebc4968533185117e60b78c2911b2301c63080c5189a315439080130f0e17e45ee83f7066a42bc3d78bc48bf305bc61480130f0e17e43354103a09e040c49c45f98f5e4bbc95983290d2a3f3c496816f1852004c3c38bc50bc217e499281d11ce14c9668f84c28a67004c3c38bc50a6617840e88e710bf318bc31a93368687137c2fc8a2f06860d0449c52c38f0e4b0a988c0070682077c1f083e708760532977c0c502de313400987af246942160d69084a3cb0cd44e84eed864620f477650af84060ebc1a989e313ba32e44e890af11851c2638481d123c94b9e403842111f14b3e00d80e6a57f0f1410a828280230efc7fb8b0d002149fe1f783ab091949b65fd833517a1484e04c80950e01441e19583c5125a3f3c25d47f38d121f9c470429f8fe60a7a0b7c7af02dd438e20a874e83cf079c11a507f925a369a831c3cb03a2130a811cbff1a8e3042755c18100d9382e0c0836a9b53205c667429f882a0c9c14f821505b1169622185a48abf157c980416f91aa05ba67ed02d179133ae31b8b54998f025404b84909687005470545998b321db2572ca330b992b36009906294ab3f3c25e4a218fd2100c471491d8772143c285922f161a4b223a3c57d0e8d17f601d80390ee10c36186891c87b310246d4416f818a004c3c383d902de311c2fe8bbf0f0e3f9c45f8393076e2e944c591071ced280632392ce934f1e1c26e8eab010117f62fe8bbe92bb0b1c67545fd9846)))) (q (q (q (ReplayFast.packedGroup 6 0x1dea9d0d39b175111fe8a093a108fd4ea639487be9f830ccc7e053a79f8a203a987c9011b7a238a447cf77261e110444753a5859e22729d1c2d504454e8617a889aa73f1f3c7d7539d82f2130a9cdcba3174e12145d044b5896a30429ccd2cd11fd4e5e891848ea72b1d7416a8756a7272fcc3348beaa7230ccc1ca90549df32f545ee8bdb1df22f4a9c7c0c906b14dce191846326e54e367468ea2a3b347646104cad96062d145c08caca7172bec59e8b7919594e262c98812a4f3010c01f862c9d4b08947a4439987323a928c3d279230d4e1e190824105153d0e6028c1717863d0c5f85385913a224c17b832ca7071f4c5eb5003820e39fa646c8e511c632343e98ffc9a670ccc2008441072a34cc69c89df145e400c472536384464d8a9c0c80f0ead4dfe29e853b0b12178a8c9d19318054a261bc901725114df66048e53179934362368d0ca4f749ec42c537b872a0e745d65379a6622f62729c3951ca535be5f48bed0f9a2fba37fc6ff1ade3e0a9bbc2170eb1378607f8de0a6eb00fc020838ca6e7130425d817b03a941567c488e49c7b415471e5371867e2502738ce7118414dbe2ee889ca6db20047ba536b80d2019c409536980ce086c5225367a2ae45641b2821b01ba01b2040c75f01021d6245fc047117e1392030c333072a018480cc33308820e5480c46698cd22fc2738ce71185112d625a8c0e9f930cec7e4536584324d249b1c28d05120bcc129536186c6086c979535f87863882030c06116014d7660c8e2b17554d6e6de8b32a00717ec1aa4d9d872a36741aa81fd20054d664ef8e2aa6af16342f15355864a085c6584a378c9a178451b535392c2259449c89ad01860d541ac83a70411362e21d927c99bf17746c547e18fc2081466f47e391021f8a0ebc04903ad3c8e0838f229e7f004c79f4a838f9a2a0a964c6e926a546a620e91a898db1e446364d35802634d2100c3c90401434e43192c89a7f105c69f4fed9fda434a699c8b51a651d160098744a36f23ec8db41d78c96075a030c03900c143ae3cc90ea9dfb025c77e534591664d126a5c8b31a95449e009912687ab23ec1ea47098e1a1c22952c3b92549208e3c48822a46b004c91a5353802601ea787c8b31e1d0bae3c582ea84b70d1412d4eed8e1e3bb2751c8b71d4531b645b8c6c9407143c5014cdd877a337278fc92d1e3d0d763d1835c821f0cd40874c9f8026327a6e0c0131b813b5e0098ed69c73004c71c4ca1802632827c1c8b31f054afe19292bea5931d84964496b8e5a25aa91cc80724714bb619a92ec9e8722dc7a151ef8db647ba7ddc0131f75255e1df8956a6a31b545545017916a405a6e1c0131b85400600990009f37004c7cd4e9180263a4263ec01318f949561e99254a5cf24a49734e1388c6384a632c34518c928ee1dc8df4812315b404844d789ae28ea889c2d7222532c61e58cb0a69f025404b8492a69b029414c5069887a3bcc834927c8a5b31542968791178907760ee8b2ea1af0d548f289dc93f7351c4fd90d6a697086491d5349842645529a3c58f0ead4d16414900f158623fa99fcc55189e314496687cf19394cf6166889c9537271454d4a01988230e461d8a01188539c67388c1ea033283c15d4173a0320aea05ac0b502e6039a65ec8a9197a0d9299cc5930b16227299bc2c317fd4cc65e987cd17ad4c9682a8602a60b2ac447352f1a5ca317a977c2ff04a53d2e7a58c4ca5934b3440c8c5aa48f005c92352c7a0ae2b02961c33b17c14abe0f78040a54b48bc964529fa17a2f7294dd0e9189947666118829185146b616682d3097d464e6288c1517de3d0c5e0518980262ff464f8c029e8f304c1d08bec8e8f15e43a34ecd97a61c845ea4ec7982a0fbc5ec4eaf8b7a16e426d8088994f0234045885a96970f146534aaf8e522d2a124d2af155e092274ecc0f20522fa274dc19f035204fa740c8e111ca3a6c3ee83f1182937ce1e2929a9ab30c9425c4d49908e39fa659c3af159d0dd63b8837513a132360a98c5888ef0234047884508ee2462032c8d100c92e3e0e7871a96770f2c2604aa5a53e238a45ec14d1ab20c5a2a1c0130a8622f2533c0f9007d208e53d8f0110463c0c16f886c934f498c949495f9d02246a45fc95f1439150e2a1866b8c6e18d460e454397363abc5cf4507973618c45cf440b97a218dc5c9435f97920ec45cb43439d3a2a9215ec17f03c319147c3416f98220eac5ea40c58c9a0f2406e81cd1f0d019646580c500261e1c03281e118860af41a18bdd02de40045d5416f80ca1e1c00980c502de078462187b1057a0d0c7578c290c963ea482480ff0dba1b843fe8a668687310c6268c5500263abc61488491d8d0af6032816f18be315460c933f00ca078462180c5189a3154763806503c2310c062816f0f62004c1e487871d5e30a44c5831301c2150a0f0c06500261e1c45f81e117ba3ea41d8834283c3004c0328787117a07845d5863506be30a20f0c01302de03140328787117a102c45f87b1266230a46a482bd14ee0e4c66e8bf30c5e317c6268c610fba31543908b51161e1e1c2838ab71e322cec4b185f509be283c0f08371067e1dbc6be893d171d141e0e888e10cd619bc10a87170bb622b2205c787117e306464683b517e60d0e79c8baa857b03140b7806518c2313462a8c5f1ac6258c39087871676) (ReplayFast.packedGroup 6 0x3d43144529841a2bc400b403181ea01241e5813d01a60384a4b8df9083e523c018850b0a5201b410a8ff88a5313ac29d85370f5e10b66b684da81eb191442480f901fe03f4a4b842d291e00fc28591a50c8a03d493c80651092525c21680f9291e00fc28588c7083e03f407f80490a5239fc373831f1256418a294c08f0b62094c29b92bf09d601b2216c8af085a03f407c8645292e03fc1e580490a5216b418f82ff05064afc106806d007e13aca4ac557260116b646b84808a5311a473f850f293110b6457864524f203d43d6884901fa03e43d787870796012440685ad007e525410685290a3a10b45788e7f293239c442b85c10da65202a4cc6e30c4916b6322949701fe03d493c80650092007c28585ad0a6e13ac7e7806d042a4afc9658252a92f0f2c06e949383963e1a2d6c52909b616042d68564915f03f407c864507960124a4994950a1614dc45786450796525c7c381cb03f5525e1e580dd024e5232a4ac03f041a2bc473f850f0a6e173c7e78362a92703f407f80f901ea0f2c0249493024e072ca4a8e7f03f613ac01f820d15e152560479495003e13ac12992bf00d9525601f820d06cd524e42492790f5a147407a80ff01fa03e43d787870c8a0f2c0248f8701ba52342759057041a2bc473f94951ce252043699492a92b1b8c8d254938bb614dca48ccd10e2d523e106841f1ff152167389481a496280293cc0fd0c8a5214a4092790a1e39fa93cc64529020c7c658820d01f2142c3119278a90b03d432283cb0092038406e812719f6415ca42850b0a7533ee00f820d2692379400b850f19f5521682b84eb1f9e01b4192948481eb19141e580490f4e522c07a8e7f0a2214f42d98d7481eb1e9c1e58049113e191407a81a9038a02147c3850d01ba14f429d8589291b3f3c6ac806ca917090c18f828aa91309cc3c054878a22173c29c44a1894213e477a5485a9060a2c25c838704a5520e047808b063e0a2c02f84b8a9030f2c0248f870a7a14ec0e5858903f73f3c0fd806ca307083411e82889f6703d40e28fb28e8f3dac1228cf28693358c8c181fd0fae34e43918f251cde1d1c1a48409145e51fe4b2905d215151f62d985bf0e3951ee2f28c36a27b10042208e2d05762af48028e9f12a60d4c89e8b00a8f33a7c15d5477924e4242a3ac79b249551ce1d28c7c831b50843188c6e831706340c58378a8df18dca37546da8da30faa38d24b185151be1d288c4a8db492c612546b852e1f0aa34cb1b1189519e1898baaa8cb30a45388c429363077c2cb85cb040e26c451c546384361d62923c019248d2d0e73f805d168551868778b5ca8bf053414c545d990a2ffaa2dc7a121dd40be0c4815d205d51663ec87db12c9299600c8015002e2992a2bcbb3076e2e62a2ac6351371514e1098758a8a30ecc6e0544f9f762e9aa26c5cb28970c544ed8a38a893309460a8e91174d5116a228be2a88f2f8c604944598de40a259dc1c51675510e6128c9f183d4df63ce877a8cd74df45f145078cd6141aa20c0fd2139479e1e48284910305340ef83e68fc722048f387e29073248c41c543f83e6093aa1eccb103de094aa1dcbef07362f62a1cc14d07cd407623a901d002a4dd2a1bcc3b1cf230e2680d3d517691f4610c83c906c50c4618887d110d9335663f8245286a340466a5435848a24529f0c0fb27c14a0e9418be8a86726e49fcd10d27f23122886c79b221950a600e9428a86330846048be3183e1e2c814542f97ee18c45fd542d981250ae8148be2a07f40fc5ea54298a164692a13c04926c950967dd8ba2a8470e8460753dda7ba1e2c6078ce517d1508661d878f187d507e522821700d931c61d08c70a83b0e845384b439332344c5a1541b981233945f14e21872638847da5419a3322fdaa0bc4bb098247847e782d702f610c2a0ac79b1371504e5fa91e5179550466108e79183d503e39191e4a78b1e9c9e2540d830a12fa51ec0491479502e2eb88969ccb091473254099cf249bc5d048f58c9623d2a03c049050d50163d18064a80747545bf431d863a1ebc11d820b050950061e18049270d4ffe9d78a96a7fb475477853fb98c62dfa9fcc79917814fde5e187dd178142066259081178546ee88991baa3db1eb48f6506f9ee641bc5c953f58f3e4e5225bc3cb096d4fce109875ea7e318dc64f4cd98b5e336404853ef9ef623029f6cc7d17a54fae28684daa7d32f643ca8bd2a7cf18bc46041f185e207c29f2cc5327c731dc62e5161a2c20f9a9f0c3bd07153e063248f80a7bf0c9c10a828ca7bb30446728beaa7b7318c4dc53d981c20daa9ebc327051a0b5444b53d5879246e29e9c39311814f468fd88c0a79f31743ca8c4a84eb0c9425c827505b12a5e6259259152d4f361218914a79731245ec93c9a0762f029e3c50d0a694f16121877ea72306f42474f8988024e42116c401045a0ccc1ca8f88a7873c644b153c18f2e38a2862d0c510d516d62da84d92755486e90d8ac0a77f14343bd4e159c2a005a765cecb11f94ef660b844117e14eee2dd85bf0ef54ee617b82f30ef94ede17c82fd0ef94eb69d68c24869b3c643a6834d141d1de63bc8896a76b4eac02f8cb50ef94ece181885ca763206c3e68723265b1ef499688fe808301040218780a75f2f4c1998be8a75b206c61150aba156310a9d5c78117161dea2dac5b90b6a)) (q (ReplayFast.packedGroup 6 0x30245bdd17f181e1e2c60890bb19ee375ca474b2b8c5e22a407c8be1002618d42f286311732302c60691c311aa359493b80ed158a3a7c94449998c9a01244cc457b8bc215ea34fd0e503a515ee36a869f234a1c74045857a8d3f178446986410daa11dc313871d033a0062151c7ff1a55093e0f7824e81f30a8c63391fb01f22f8498d8b5f042a1a7a07ccc09165632fc15188d9249603e2595c8cb05450dbe32490dc8547302c5958c1917c24c6c63391fb00260a8c60b88cd214e23345fa833b1192304c5bd8201181217945078fc9158a1aec35f92771d5a3032151ccbf13722f848fd8c671656306498d8cb5181e32fc1b78c1311ae23741c9862f0546302431880f981f230321b7d31b0726004c77b8ebd15860dbc740913518293af646e8c0b00262dec3e989b90c5e0a8c60492bf1d37179476442a3a38e0a8c73b4e8187260cec1b78bf511ae304c77b8ac3238649da65fcbe12636319c8fd8393197d1a7e34f831296572f8498d8c6723f60e4c5958cbf8f0e52649ea8c0f0f2a470c60a4b2b91a6231c07c8b2a96f71ca43918c11181e1e849ea4b2b91a2319c8fd8393181a492c6048e770c7e0a8e070916d0c32163c0c186b481f347ec3218be12636319c8fd839317ea0cec0098cbf18120a8c46886d5119e302c31286271826179428080f901fa2a7460894990e52403c4e08a77182a1dc44908b7b044e246475e832119012a7636a8eac85470e4c8fd8c67197e2f8498d8c170026306474d8b2b1816236c95f82a30d761b5c3698b3f00322b0c42693cd109e34e47408c0e8547189431385190a3603e407e8a9d041a08fc1514b2b9aca1b3407c80fd0c4a2cac28d820d047e07d400c836706c60a6c06e842e9d3730641c991fb18ce32fc6048be1263652648138c0b11aa1b3478a8e9aa04f2f8498d839318ce47ec60890a71832305c5fa833b002617948138ac51586283c69c87211e22303c1f68c68a04f004c6678d351202423460686bb0c8618943138cbf0f5e010e2858042997f45b44c5858f001d2d0e8138cbf168552a62f2863d1811399623984751cca006265ac7ad27a90766024904901fe3a4c0d081d898ff50d4020824518fe32d40d4838ca94f03f467b54a58dca1b8c00c54a3806e00e474a8b2485df23f41778900a9430f1c20f84bc9a9f0f2c6a7538d8f5a3632952c47500312ad66058bb7156a30b2296c52d18bd49ae2c88612a48f3e4c9bf4e7f8fba3eb23a8c7990ea135163ed840711c5345e34687d911c12d0e00983a3045e38fa54cc1fd20ba28ba525c01307560aea162c2c5050d0c2633885e5061126662f087af0a7922c619587af1ef9005600b80151181006600b8018914f08bc47f89e1158a229c9c644ab91fe406c133409d866a351204dc2031d6901762208395066605ca01ec5db164d005e317801724d500862f085368033230400a8b43013500564dc87870726006400b8015007a0174010809d18ee1e4c9238d17149500863c383930032005c00a803d1cfe01749528a4b11620a2401084ab13320e6c9018a98a54b006400b80151f360e8c4cc92a515312d0e00c8017002a230467283b307562d0c54c549f8c82144c315549d83061adaa4dc5890b1e1c6a7d1c6a51f4533ee54f80e30e21010e3228049079203f407c8cfb008552663c38c110f16509c607549798521a146304edb9db6301419d8bf09c2b03f407c8e15007d523e31181ab275552169dd93ab035618a2a33d219097146ae8d58f8ca32346443c04afd8c8a01243ab875909de083c10b8afd00da03e406880b902e204e28e1d09b216603f48e1517991520ec41aa4381870227d44ef84351c8e0fbc19a81f707c20d541479173817607d4950404198fe146412287a108f650d48b980411ec645c4801473d8c6e179433888c122f218122f4c7150e3a15ee0be81d28697153441587bc85830f14871416996e223445c640099a7234242f28f1111c2180c16081690af625844a38059130228745448009019a0d2c2f4881d145d002600480a70e7a13922f4cd090c0615ec2f4877912714bde14983e0a437474473f4ac1958202cc90d5255958a3a7c80b50a7a14e495497b4f779eee2fc25a7cb4f18c150f66168c350fa630c29dccbe50882302a95fcc170cf63022957d25516a5381e9dc8e06a4f3105c1f551a58daa1c5288fc2411d053fe68ab84f713153ece60c8bdd17e61c0c6304f679ece4bdc47f4e9b97ea304c608925524f5386e3a7806c9bb3086c0364d798ffe3bea648cf19239626e426e862f0c2522be621863728cd21fe6488c35188219c4613481da23e1cbc3f54779898e0cdc3f585f38e6228ba0b9c40102e516b69aa928c8a6335e463f846519690b1e28684ef0a7109d60368cab1ee9088e02483cb29160cac4588cb100ba071411182d5058e0b4c13a86451d35088e024803106560f2c4588cb1047e14c40e28e1b291601b411185ad255e143427785390be62cec26181a902fe04da2f9c87f103916b61e580d11f6514c6034806b0bba088c27c880f0ef214e2018c645006114a673c8c2081eb0f2c024943d051500c607a83cb009204f425b80d3038a00c42d685290c56142c29845ad806203d46ec4031806203d402483cb027a03846fc85ad1f261e1c3d687af0f4e1b8ca4245ad81ea12dc0e28049079604f406985290be6) (ReplayFast.packedGroup 6 0x13024dac9b5175a0ec45c88fb51f4e0e4c009919117620b0c8d4c467206146465d683b117223ed47d383931fbd45ce73c8bbc895f225c25788929e9b2efc3e98bba936b2eb41d88b911f6a3e9c1c98013136a24b47a69030a193193438b49b5972207445d68013136a3d3426084bd00263d34829c2cf240e0e227a6c46708b62f140f58bb0936b2e440e89025136a3cae7958ae0936b2e440e889071e9a00642ec90250cde2eb40098bc3136a12f421a846708b62f145d88eb71562341448086bb25a926d65e18b9103a2241c7a680190bb24094337801307da444c4da843508ce125c5e29243102e43ca7a6cf4d17214096326925c9e57108479549078646241a76cc2f7003139a60e88929078e107c26191a906522a7c57089e29c970744326871e9be31a9c8294a1390363b624fbd1910ef5278e20f8979925623e2443c0dd2191213e50986608efb284c32f46ff883e2a7c443939d06c90cb6166832c8cbb037432e46d9924e2b849c288f90bbe33e232ec3bd06c9035e06b80848cb7202ca3142a98db20aa2293c6bf0dfd11ee6ec8362870712f426182f5065d0e0614787c885531b6c00c420b835600620d2c2450f4a06941c8877d020e48220d2cdf121ea43fc1df8c1907860e4c6268bdd2932316c39182450f4a10d41c187810efa11ec42793b5102e392c0d28c07066a0fbc1c089f70cb6391c1aa935d03ee02ec61492a1017207d4154820b0a4e147c734465b8a02316c3918b8d16a22c3c4f189dd200a29b44f98ab707c60f84737829505220a4c63091c1204a17ac32d865d12f2244c2bb87bc93ef0fbc19a84350026283c4e889f713ba0f847238355051e07dc8b9438187260e028a8d2090d8543fe12287a519e63daa87ac2450f4a3fa61dd8cf3070937c63d282451fd1135e1e18df083e3224c44a85d909ae07c43e44fc1907620f400c4821a1fe23822ccc789104216644354b53867643d45a94c939f8236e2485c1ad003115961df8d7a88fb0234047847c81b30364042439986660e6226cc58711d6537c26c85650ace023c00f82510712242c22d88da89b3537c47588d111b20194497801311161364a7092b489b3161c8a88fcf05aa0d9440a875500da035c0bc934909724dd491784d91925538600982c317f62fdc1af8134a9bf23aca6f88d11265537e47585870aca159c047801f04a20e2448589329b0745dc6c18b04a9bb481c26054dba1ca0752a6cc833089a333a5c7c92d171d535e46a85610f91402e395900a893b11ac2348018858b13ec8f6420b84160b1424e54d589da14d2a69c51929a3189436994cf8c52523c312521da30a4872a66c6d70c4e067438b54cba1ce532631780eaa98f038c3548616a98b3d240d1885d0b7a18929d9cba70c6a3092873c5070a2618bc314862503561b4c36a94c5003204249dd90e70f0e1e8c42693b31a3e47c2a62d4c50f4e18bc2898629020a3dec6e854c58c5e530e2899485a90a1892a60c79f277552fe16a821ea7774eec9d554af8f4246e2a44d4af1859387e70f8afa85030a04a4442798ef609e43c254bd88be0062073c03101cd52ee14084c2a97301b4359832520c552de3be847b10b9039ea5b87a711d6021c20f83c511920d948dc80e71ec243946d354b791d6107c1e28df506c6035c05987fb153e231c3d394b7011e022c18f93b5097552de6cd93bb034600643be8273210952d65d583a517e552ce5f794b1874a2e9a82fcb1b20bd52be3ca8c329e6706b479953eba23a417e94788c0810f0f1404485910b0e164c9f58087083e0d8c106905e8f8f30b464f8c32810f02242c8859327d63bd41e28087047e08340fa94ad101a1f1c30987a70512149c3bf54ad8f4a0cac14253eb81b6186a82fd3eb01091fc69178384810f1fc4042c085010d1fc604485910b0e4faa044c3c51efe3f3c70d40878112021c00c4581906e01ac3f888970b02235c82f87c8a957478422f84bea0bf0a9482f54a983a2193425b5499848a1e9482f52099086210400c515399ae18b285dc3ab18f942364958a690979409e2888f4482eb12f4260817524113af637186e50a263a069e280189c07307c3ca8c249b930ef48184b2ba34a34b436a86a9020e380a57ec0e300d9279e63e8c0e9143191c63540f993ce305407c8c7d190a23045bf8dc1181e30443178787176603ac6048d750a2645f453888a10c4a0c0466b8c0c93cf03e45f0801316562bf460588d111aa23644f34afd965603e45f0801315fa305c46488cd118e279e6098bf5214e306419d89e7182249dc5bdd00f1585279e85985130f46205c4f34afd96f6304c57e912918212bf607c801315fa37246074afd96f6304c3f68afc96f72cac07c8be100263a0475e8ab716fe23045bd8c090c6a2e648e18c110e521e4c3c58a0f1766303c1998cb517952dee317878716f53a063d988dd0c9e03e433792bf0cea303431d861309ee13b42b38e8119ee38d43d19153291d3af679288e1181e1f2c57ec7a926da3bec60480f916fe230431a8b9923862bf46b2cc110f262eca595c0f916562fd446c8c0b11a630642f28c092952359460890bb19ee1e8c9dd948e9acb35946ca4b2b81f22cac60c88d11816179460494a922623a066088b7f1acb1e1c3c5917f181d357e31b88c0997f248436a89189657357c1e980f916fe23043c3862f1656))) (q (q (ReplayFast.packedGroup 6 0x2c7ca568eacaadf48249df8104a95b24b436986d72817482400c8323112917ce19e85f2a5c70834a564e0987863822958c6290c4a03f49dd518794e21fa270ac5190a3638527a6d209112d1fa6ac18c388937126c62387e91959126e3ed87d32715125e8c38f4d07463ddc958849b249e4b8c24b8e33072647c400c9209204d126e92784972562461c7a683a31eee4b8cabf8e3324121f2c917956f25c6461c7a683a31eee55fc24b922f249e4ac471992090f9612943d1940a892f55fc8c38f4d07463ddc97192b10726493c3e58dc919de342c0f7849709360d8a24bccef1b92342c0f792f901fe561424b8362ab0b4c64a9555838fa630f2ac0d1d5137155fe8c38f4d075e4e0aabecc230fa6307a8c3cbc3230e0ebc5ed51879786461c1d18f76a30f4b8c9588393249e45948c3892d1b92126c73b9104a30f4ac4971918725f155ee231846500314be69178dc8a30f4be492792b122ca1f2cabd8cef2a56089c35d85bf2ade461aabdc0ff25614be69588dcf25c74be47a692e30766303a971cf4d0fa64b8a9c1d38317a54ac69588f4d076e55e65d287d3174155de4968fcf097a12ec0e79575865201b2ab9c2a9123155c61d18f2eaadf1e8c2eb8892aadb44e49ce824e9c5f249471754638392518aab5cdc725b20aa2ab4c3271f21559e2218cceaacb33cc1c455638f420192ab0c643190d557e1cd833308a511460098450aabb1104525555b8d9211144805559a29e2f22aabc1d1125a353aaaac6351a41554e2008f10aaa30ed4642554d874255345fa554fa85e2302aa6c36d07360e949978bc900622e5aaa5c6bb1c69552621f81b30921551e28986cd0c4955163d69364aa8707441e084c0aa8319342ea9014aa7f004c92f553d8f5e3ceaa9dcd1f06c554e61da8c7c8b5316a4171896caa6f33bc554824119ad3ee62728fb90b99489e3cc89b8a3370cac49184671b0e201c6d5819d244d127e233846b0c761c7424f9015233612641b2480788ce0efc25d47ef865617843d788b1113a1fbc3ff8807153e2a9c5c781cf0b7e005684284bf06060052a9acd890ffe29a483c88f9042e2b82a99c6d701fa527a2d2ce8b1a2e25842d290d5199d51e612a87931de151de73c8bfca6eb1e84298c531232d4bde3cc924a801334240048b04a55f29c45fb52898786491632281d8a46f0ebc6e051f397d21e545f74dbb9b764cd2223c33b128224f44b8844725ed4626289864129a13f261e1874680c322dc0304f23872a51e21bac8b706e9324e45a8c92903b000440e45998e42166202ec8b500b93b16a1791889c43491476249e1916a27826b6c8b5251132de1b692ae968722d47e44b0d8f262d0a1a5c72906951f8645b8cb68dcb388463341518f121f8206dc6a728ed021606d8084829f053c0424105820a0212068c0d10109035606a808481a7034c04240e982a2021200ec01d01d1055600e81548037006c0aa41098036042226cc4391bbe136436a86e50dc6017c91b838b161a012c30f8623010a13bc29d853709b61ea46b64ad9976a3a445d944d995b24dd41c581071716246458688cf003247cc21c8ddf010a48dc2858f2309de18bc32084db09b2494c3ab537588ea017a91bc2190482463c80e838a95b310e46ef808d011e143c91b937515b20864128553197362e747888ba8aa5f2edc33d8bb4aa5b4afc60544399b9203fc677847508e6017c21c952b8a1e19143155517aa2e3142a94cdc11779549e31a88c0aa4b31dc5ec552398ea2dfaa90cbd52a3f5094610551d841e1eb4142551b83621c5aa8ccc852a2f2dfc3c98bc0aa2b17542878534a343004c8d04cc9878a3322354c0df0d52192427d86149913012464453bda77a3182a78d4f1178d3e567ca8624892706c42495513886e35aaa88c21303e94a8e26192a30979157e277855eaa1f525c621550d9876542e8008ba2aa132c347fb808490df21ac43787910629541e9a480d706c954166428c54aa071e6c5e255019d4e3152a7fc17d097d53f61d58a70a78f13bc9e350c983a243226edc6411bb553ee1db88c09d5f22a43188604816753ec7e7841b0712361c25682f3240e0aa41c28ff704e62464a4d88cf194e2e2c75780b306cd53ee1c484bb05e60d8c1399218a9f3164c25e84bb02fa0b4403652a385ea48621cbc0e12545026e1998721072e1e3404d50fd845e0e5c3c690fca9ef275c1705479a8f235027fccff91ced36466c88352824b212c232878127760e1c0924cc9883a12e233bca15143a271c4b6893900b2332436085ed0ced53d6070911a94b730ec52d8c42a9e748243bf54f1979611045ee54ef898612ec0cf8184a22b189c88a813892972eb44a58bd6914f22dc3b08bcb175a2f7485b8441114d44f619983a7116a44f225ac4b5182d4e869d08baaa9db1afc7c154eb847e45f28eec54d23b9485e3558a68a03b485c80e54e9886e2d4aa73cbb70bca2ed2a72c06b00ce1acc97354e39e6228baa70c08d01162182a6fcbb1066a2eb2a3dcc0b087a2fe205cc0b9010942e685c8bd2a8c711ac25f4101980e0cd45ee403f820200fa9dad47b18514e7618082f311294dd6042801923be13bc757537383a224b4261536d81164dca95ac7a926d94976233838924ba0aa448c8917108a2e2c12881c903de13048e78b3711061a9438d525d8daa37fa8c8c32308d2) (ReplayFast.packedGroup 6 0x23ec06388dd093624cc58d84e90a970f0c0ec44e98fb623ec06393031c5e1e0c6e69599163e1f2c46e8f77111e393c0b38acb127e254c4ea84e92b1e0c1c133849123c64e0a274c0c726062c7c43187cb05b60c849ce83171902099c1e4938289a718bc449889d0a7a53842de82f7002d126e45d862f1c5e1e2c62387930f0647543c388fb018e4c0c58f87cb11ba178436284d309d23ddc4478e4f1596254c24d94e10dae225c183832709224614a8d449b963e1784abc849b1542006224dcdcd1c5e1e2c5bc9599188e1f6c06393030f0643a445d888f02ce24fc4ea88dd1eee393c5658953158628b45628e9f0f2647543c388fb00262c7c43187cb05b60c8418b88972a9212342488f8d22820bf424d83ed11be04443e983eb06f223640a188a9287a1b1c33044e98bc218bc47a8aa1002e0c8490f8303112d134e3178b1f0bc21b14abc85030dd2311c3ed878321d22de459e85f1018e4c0c7178dcd2b321f2c9c19259146a23d4550801705b60c8412088970606292c222843d0722134c27481f71e920412281c50b29a913a6abc8b1f0bc21ba43ed80c71c5e3734acc83531b22286c4ee90a90936341426844d3aaf22c7c2f08c470fb61e0c8748b79167a031c9818e2f1e623734acc886311520cdc19c84d30412286c24d896100b2271c49c8a1d052e152c28184e90f8a25cc5424a1b82b645340e989dd200a341455b8f8311ca1aec337871689a726a44d789ad12da24e450d896913ae152c28184e903720b844a984d29497292c4af8167200a04544b2835506b626b419b820895431b4c72a48f58dae2e1a362cb1f0bc21ba462385f1018e012429f84ed09ee1b1492c8a35078623d406f80d500da08f41938c80946b031c92c9383188e1f6c3c190e916f22cf498180131c5e3cc46e6959911ba3ddc4479587203243cc0b3823128fd23d658f8a370092178447d80c7260638bc3c18f87036207344af806d111e4f5ca0088bf8b7a2182362c0e107924f7c9074497818e4c0c58f88dd1b2a26e41c98497076a0eac31787af2af24e0c293cf17009203848e493df2236461496e42ed8ee20bb43b64521888a4e5a182c8332acd06ee1de8e76836b45d447240c78a421e0c71795830f164a6c58f91d506561e1c46e8b4f26521fa40638f7720be3d5c07a8645196200c402483cb14e2023c0458aa1275e0a2cabe805f17160c1411391bf13c2112c3e983eb023a02dc0c2c0d50279047628584ed11e9031e3c1958323aa1e1c7178b1f077e562c4608e9728124e0c063957b2642487c80140c7a70655e471795830f16311c3ed8b79163e1e0c8ea832b0f261e1c29088dd169e4ca43f480131b9a566443187cb011a023c2ca85d7112e16fc2dc8e552afa3ff40c281b50376031c2938a43131a2c14757860b287a422445f959101da0472293ce2f163e237455b8ac5191a246c1f684351b4506d69948e2f2b061e2c7fe957d188e1f6c5bc8b3d0a4223745a787e909063734acc945912c23ef43628113036a25b451a8ab7158a149a51ac01314863abc305908909c91b16acc8b1f10c6373471795830f16311c3ed8b79127e28d42e6896126523ff4290878325362cf446e8b4f0fd2004c2418d710e021b1452f8a5d12da34e46828527991a53648e9418583622afc0c281d50cda056ca1e893f22f6149a74bc6450092500474b81c520923e4c00c558b9c5e560c3c5878323aa1e1c99487e9163e18bc3188b1b2afa012482594011d2e3e4c0d08016ab0723742908b4f26521fa458f8d951372492c24b862f0c6e55f43d79579109201249c1839b1eee412c74b94011f2655fe0d080189eaf417c01892c48a432c7cabf8dff12464ca43f487830f9623742908f571372492c5bf86372afa125cabc832b0f5e412c07a4521963e55fc6ff93290fd223742eb801928821484abc81070c6e560aabfcb1f12461e0c3e594a50646211c44a87af2b15461e4969186a6531e0c46e93292b11529e8c29090a6532c7c49687cb230f0cac7c8c5e11f213f8e3408fe29c5f1e0cac64a0b8bb24ca22cec3c50656119c7098e2f2ae60e240e4859c8f07529c3f4957f260623748c38f77163e1f2c67290290c5e1e1c3c14167880a004c66790f31596059c50547839bae1e0aa48c6d31c691e0e2f094d30a2629d4a4886d724121e0c00c54918bc242cca4f8e3524120674a4854a7aafe4c0c46e91871eee339458f86370c62567cabc957d294e4822abfd5a12afe1fa4acd86370c6255e4a53957cab37237458f95a1011a566c8c38f771182125c1d282232af155feacd957e9107072449688830bbe52aaac2c6db2b09568658f92092b3f42cc58f559d8bae0062acdcb1f11ba1e9424b8dd08fa730043e98bfcab331f9c3ec8c46ab2f0e1c3c255958f4a09143bf556f99a21c528c3cb1f0f46144c71b9187020e55ba8c3c8dd2462144c24b8cf70c5255f43209186a2a309148a85593848a47443d18f6b240606a400c920905ea4e1c9e28525112d4ca649193289be7022470983bf1a623fdc0838105003214542788d508d7302246f981810d71564646888610b7a1b74316558f912a287c430558d988a1f4c627558b91ba562624b94029eaf1e1c7ab91d4ab0f303c46e8f7716f22bec59e888f1e45502e1949184a28724b49049143281556162358916ab0725dc7bb557f8f96)) (q (ReplayFast.packedGroup 6 0x182c62f8a4b05ca18bc8338b170d6a389c78b42e598be313430588c118ee26e462a879b1a1e4fd41728e2700da0ec46348b169e2f310c6878c55190a31dc31b8bab13162f7499187569c4f164c8334c698c962eaa525cc4d0c1631a4525869b20cd31a678b8d8c9497182c46a88131e2e4e52305c60b09f6543a305cc61001e317c71384a189ba13ec5218c43185218c4305924b14e23a9c05d879b18aa2f14250923124c9003e62f8c43183231a40078a4b189a3ddc27d8c2914e226e47538ce507260ecc3c38c5517e61d1c5e24f77918231dc1d583b305c9292e62f8c69001e292c60c400f988618bc31b8631175630a47bb8c4d1f7a13dc7d8831318fa0e4c7fc800e9f7b262c7d8d26318f93dde27d80eb131631549318c849e2f1e7c0324eff91f2425c0718caa98d33c5c1a28c19126a317c62188cb1eee31346a68c290c623bfc67c8c690d6606047538c551f62424c4dc945b2a053ec6a2882e498d333e4626834511f226e43c7879b05ca2f143aa91fd18d2230277fcc4d101213e477f95009a9b13ec212861b01c632ac6a688f89eef3c5c62f8c430f2a3ddc6149235137218dc1008baa9eef317c3ca924b18851c9e3938f578682274278bcc5f1886498c5388c2911822dfc63e862f0f0e45fc6264e658c8623d2717cbb7179e096c5fc4e1981aa18625c3cb87180d3796169817f00d920963ee88e11562341455b8a4311fa240417788250326323c5148de50ada137c2a94de5a782182405290ac9b9b36f48bb4dbb986219ec6114d338bb613e429f4c83990639fa646c58b0a6d320e9e18ab68fd303843f44b879d6e2f7204dc09b14ed2d9e2ef8b66933f267c0e14b678d4a41125abc06b0b264e125a7ce650709125e45b8496963f302c33a8c16950b434c62a4a4b89061cd44dc8e7919ca48d43ca8c5517e6069462f42a1811e08ec1504a3590362d5a203c4071f6241da50ec64912e5286e3d38e1892e703fc47a904b0ffa1b4c00c48df88ce0f040e888a7aa86414c25e44ab883e0e9e951836286170e9c1858443105e12aa447d55b12da435445247e986ce086c64183648ce7033c003934c884b2be42128af9043619cc1b447d389ea1d7a339caf904361ac465586110ebd171635e86730b8a1be23e2d09b0c8a03f4a6086248f2332ac47c4119975a1e445ea8b9317963a445e68acd17a64f4408c840a8f231e4c8ff470f97aa2eb447d8bd90f221c3a3cbd16b16ce4baa3c1cde12a6d1c3e5e58bd5178e4dec45346c58d0225922c4c06d230a1c542c486128b7b0c0c95e452783920062284c3fb2ae50cbe0e484bd0982106c1974497845e53a2249cbd317b22eb43cb88fb1df236549208739266506f600992e4818f36ec75b40438f0623740219588801319ec0044043837a23740218b4f11a250f406393031c5e1e0c7988dcd2b322c7c3d784930fd219d424b862f0c6e18c4abc957d023a134c28483c92706149ca008f768a4f38b455b840100260e841998f8916fe283c6c880a90f160afc0678b791fe91426190808b0092320411d8a672105134ea528e552882006224bc50909a6031c98188dd00862d3c24987e9229e4e0c24b95790792012458f87af0a4e500480e85d70a1e14f2293c0c726062374293450989a6031c98188dd09261fa48a79383092e55e458f85090a4f33947bb4509879201243d7940123064f8400c838b0bae03dc284853c89a7124c3f484970c8a55e224bc0c71c724c0a249cb1f0f5e23740218b4f018e4c0c3e585e112423cecab482a9294e55f424b864d0925125e46e8043169e2c7c3d789210bc23cec15487cb1126211400c9569294e55f406393030e3a071c249ce912af106f646e8043169e2344a1e80c726061e0c58f87cb080a1a044728abd12a656243d784d3118218bc0de85e112423cec7c882a9060e124c38e41bd818e4c0c46e8043169e2344202943d0d02239455b84d3118218bc71784970f162c7c3c195890f5e095455e8953200a056c02988630fd22c6c53881bd009255f4170811d13aa26ac27493830a4e0f0c7bb8ddd1f12082405d81db14ce4452293c0492236076405d93fe89d30f24a7a44d3892e2c7c46e8783018e4c0c0218b4f11a21014a1e868111ca56243d78abb14c60e4c1d083b511763ddcabc94010a4e1fa40de86fb0d7646f407f952b2039125e58f88dd0f06031c98195890f5e056c4dc8b7f0c5e0e4c1da83ab2af24e0c024852722361fa4070924b2af9010e3c18b1f11ba56243d784972afa13a431887e9018e4c0c7489579002638bc3c18f311b9a23742938b7f0f162cf45bc804307860f247bb9383203217dc02e4043892e2c7cabe84e90c621fa42f0862f018e4c0c7489579009214fc51b850b09fe01ac03487cb0f0623ec26980172706010c09e813f1f561c3c55493628087125cabe84e90c5e031c9818e912af2004c3c18f3111ba03fc6998f76802f142c28780490c5e010c09e813f01a6071c1068de5002d149e0639303163e23741c983a107563ddc24d938289d3031c98184972afa3a44abc8783163e23744dc88c119ca1e1c8ea839307563ddc9c19245093701248c185e10c9a28dc29f84d501a603dc09e4497818e4c0c3c18b1f092e1e1c8ea849b11820e4c1da83ab2af24e0c32585268937125c45d862f0f0638bc3c590e916f2311c3c991d50f0e) (ReplayFast.packedGroup 6 0xf8c97682e70ca52dce1fb88e5123e1f2c46e834507563ed460a952d0fba4e346074779962628ba0bac9df07ee0cd469c872502ea1de41aa80bb11a2233c472866f221636ea532cc7718651de6492834507260ebc1d889b511ca1de41548469063e13040e888cf17491de61d8892511a2233c3378dbb1f022e920bac725124a101c69c83f711ba0d141e98fd10ef20e4c1d7839b07622f045f78ba708ce0744aa18175097a255c19291ef08620aa400c95730307060c2d9871a8ef3234420383f71a723f446198b49160e004c4ef8ce30c1b05a469c83f7123e23943408a6528b1101e39288d102d2277c69c83f7066a218c48f88e50f9615f4203860d0f661f6c021801316e6408467183551fae516402c8a891a921de47268b351e222cc2726c33514ca306c2fd80c31b0b430451747798fb615f4002877914ca17ec60d4d498e4a34e448f87cb080e18343d98043017a2dce490834507260ebc4da832b0f56282c44a8847003211ac8a540bd9a72247c2f880130fb60fdc73788e50cde15f4374816913be0cd48108ce306aa3f5c85480bb28b2411c30b89ad0c5e19245328005163202f41044a658afa05a44fa83f7066a1cc449b8a2e8a134644154440796e6299469c83f711ca247c2be87251242218c0b489f513be0cd400983ab1c8e28bc81083551fae101c6c281e312ca383c3d9900f0e5e1edc02183e107ce10d421b80a512822d04592883f0f3a14225b9ca651a720fdc472891f0afa23440b4833515d62cb46058013145e1cc44678c128e631cc43ed8f1694cb34e41fb88e50cde1c9449088d113ea237419a8a652a5a302c32b83e30daa18ec6968435234a1c6465f85d9033a3522532cd3907ee239448f857d0e4a1ba40b489f513be0cd453283ab1c8e40841aa8fd7057e17ec8548965166224da532cd3907ee2394337872512421b5431d8d2d0e3206748b1910a90fb12ec6f4941690f7190c694460d8e4a23440b489f513be34e41fb83350c1a233c0218c31168a2c0c623887b002632cc4738ce3177e19fc340820512ca24dca7187a52b0a450a306c72513be0fdc30681f71e4e233c43dc92110f60ec40e88ba490f70d141d7839b076226d45f68ba508ce353a306c7251242183423584690032176442288398f52224a306c725124223745b98dff107224644228a650ebe1d6449081c92936234443e887b28c61c6c38e860d29392dce39282a90bc24b6258fc7ab22cd2bd63d587b4959f0f042338dff123221147d047259c9a23440b489df1a720fdc46e8335123e23943e5887f15ea004c3928acf15e630ac7f28f990f9e5164619897f163e338c1aa81f720f230bc8078c2b0be202a480080ce963f23441a283af07360eac1d889b517ca2c7c5ce87ab0656119c8b38a1f1676211c5b94f9991a23e64567c8d11a720fdc4728e4d15ea33fc7d88d39123e1f2c5674f1793ea411c3db8f16926f195c82e81df25d91c961fb8d3911ca247c4ef893719c607dc4688e4d15ea1f2c392493787ee34e449b8cff1f630e4c1cd83ab07622f9c60691a9173d24de46e88d11a720fdc4728c2b126e0e4c1cd83ab07622f9458f91a9173924de69c88d107ee393449b892318663f447ccc8cf186124de69c8c2b1fca2bcc1fb88e5123e15f40b489df19c60afc4b0899112d226bc0fb88dd15ea1f2c4fa8345163e24dc9889079041251e46174f1792260f9a726c7351a72247c46780429533004c4ef83f7066a0eac7238d8515312c4e15f8f9907592b4692a8b328e7f01e40a6416993be0fdc19a816901760144026807100e6013c0378e4d27160d640fe801316262b444fa8d39123e239473780430e7e28bc46a8b710cae41744e5829882d30fdc69c8fb116e233fc5ba81691e2e2db27dec7a522cd3ec67268fa99a72247c7bbc8d500853c5e885866f1d6d393669c891f02d22db43e58acf075e4e345ac4acf93be338c0fb87259ba21d620b4cd391d6e19ec5b8868516ea277c1fb83351f762d540b485fb159d05a60b4833507ee19ec7dd8b5516e21a145ba89df0e4a030c567c35507363ce45b0472580260cd45178d39123e01c4037804d13ea1c944ca89cb029a139c976472580260cd45178b5916262b4402789df07ee26b41d68f271c8e0e6c5b48b610e4a250439684c713991c96392872b139b2de49ba8b7c875b1cfc80441699a7219ec0b4891f002601c4037804d13ea277c1fb8335075e0f541aa93351b42030c2fd814d145e265c4e684e684d313ec3238618817b0eb41fb833519c607dc7f580bd159e39341348b31167a432c072496b852a25aa749c323125a07449b984c12226145a713c06b00ce1ada687ccef1a1640c2646c4ed22d61862634cdc117892e1e31a8baa94970ebc5e2460b8f3a0192250c7a500c9042671a8cf703560422172c00f18be0b943ca8c43137231f4925862f0c6e30a45d5884917ba3ea41d7904b01fe3ae45e2850f00923a4c3fe957e85cb003c62f8c43189a0b943e584a11a1e4e3462a8bc518ee321431b83af175621245ee45318c7a262c8338619162e012c042806d0a163232250cc4d18c2317c0078c431852543c2508ab7249629c475387870f360e4c62a8bc523722e1c01692648943310c250853085cb31340078c5f1886182c1728c290a63492c5388ea70f0e1e6c62a8bc51dea14c493242e5989a)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x28bc4da8d4f086a4cd46d081df015e195c854814d00ea413a12dcd3907ee004c1ac80a9075a277c19a83451692096c2038c3307ae30fc27383d9017a0d4479c8ad489cf0eb461f83d300b2004c1a292f11a72247c1fb88e50afa02a415f802902d2277c19a8c25215205ac50e8ad487af0eb4009825b1692101c61988dd07a601641a292f11a72247c1fb88e501521ba41eb84e70e6a235464c44e798661f2c0fb8c492ac61ed21acc3ad06b2004c5a48ba704b6101c7dd84e686b334e41fb8359002601ec12a85fb0c1633fc59c84068c172e748008c2a8bf70d64009807b1a720fdc472891f0f9602a40fb864f1f52182c57a85fa8c171a147dd8b9e8bf72e6c273cd39123e0fdc472857d01520afc014816913be0cd41d88fd9200242a2040c7ed01010d6630586e913be34e41fb88dd07a623941ea835908773f5c05e4359925a0d141c98f7306b226d205ec013066a05a405480291a720fdc472891f0afa2c4c51782bf12d2273c37489f513be0d542fd90a9080e195c0028b31017a0a621eac0a91a72247c15f83f711ca15f40098029075a05a44fa89df066a32cc1ea83af1b420d547eb8e0f087617ec2734407815234e448f82bf07ee23942be802902d2101c362460b8fc602a401483ad02d234e41fb8013123e23942be82bf0c161f9458c8b9d0c1a1a0470789650406101a3f2c78707623652305c60b1eed1f8e2ec892d015207dc69c83f7123e23943e5866f143e224c194883b0b7e010c5c787b7a51a1d6a39fc0270d1a17ec6c2896483e307440f8937289cf195c8544359865655ec43e918683e3176450f889b14de444c58840a993be0cd41fb8359004e3c9c1d6816913ea34e448f88e50afa05ac2738735015207c44a38e0f132e260400983b1145e1edc1f083e70326029439f814c887734e448f89f5066a28bc1ea87b7266907c64ef833507ee34e447289f5123e436c0f8938f0d0a17c421a87db08763c9c46e8345075e391c4da82b50fc62e9446a95308fc710d48de42b5868a0ebc4da839b0fc507c64ef833507ee0d644fa8d39123e0ad41f380a50286436c0c984350fb6139c472816b0f9610ec05d8f2711ba0d141d78e4707360ec44da80cf12f626440a6864f19fe07c43f1cbe717c2555c7b941f183e22e6c604887f0ef30cac339c92d2a8507c63d583d30eb21d5c10784f5017203dc01f8b9f174a2e647e0892d03e102a64ef833507ee0d6469c88e502d6247c793816913ea17ec0548673056a436c1f381930cae05344ca897f0ef119ce05485fb02d615f4013894713021de2273c9df066a0fdc1ac8d3911ca05ac0138f270026139c2fd80a90ce61de61d880ce8ce734e41fb88e5123e15f402c816913ea0cd44bd89811322251c37682b521b631341f3844f0cae0532273c9df07ee3c9c1d88335145e34e448f80430f66277c1fb835911ca05ac2be843b004e3c9c1d6805902d227d41a28673167a313470783af258a0ad486d89b529320f9c62280a50e5a1cac4a18945132e26044e784e70e7f3c4406746739a720fdc472816b123e15f4013816913ea0cd437684c7128e25a44cb8981139e19cc14c867b0e7d10ee1d683f713be3c9c1d88ba71c8e305419a83591a72016446e88e50cde0f4c009834525e202ec1c9903907ae07440f043ad82d227d44ef8d3907ee0cd448f88e51fa21f942be87790be21f8c34083ad1e4e0d64013894712d226044e7843a875b004c3f189f51a720fdc02c88631fa21f94472891f0afa05a4340802912d2273c6a48657135e0cd451783ad04aa096c5258dc08fc71de42f88d3907ee0164472891f0afa1f940b489df068a004c3f580290fc609541d782c31fae1fd637490a88fc71fac69c891f0fba0fdc47280130fca3f444fa87f48ef31de469c805910c6247c3ee87e507ee3f4447289f500261fac3f18c2904b61fd649b816125da35240ef87f5139524de0148d39123e1f741fb88e50afa1f947e8816913ea0cd44a389691626265c4d789cf145e08246a480af126d1f8e3f58029002634e448f87dd07ee23942be87e51fa205a44fa89df066a0f643f189691322271c4d78d490e7e0d541d78209000e24de0ef91d68e7f34e41ec83f711ca247c4fa83350bf6030c517814d03261cfa3f5c0131a720fdc02c88e5123e15f43f28fd102d227d44ef8335068a3c9c1ac8393075e0ec4013816b136a251c4b48965132e26044e786730bf6030c517873f086a139c5a892651ed644ec62a44e7889a113c27394388e7f4cd46d0873f09cd1de669c83f700b2218c472891f0afa1f947e8816913ea277c19a8f110d0230a45778b31128e25a44b280131302273c12d84071e4e0d6421dc3b10ce5101e69c83f711ca1a0448f857d02d227d419a89370ef101660b489f513be34e41fb88dd066a23442038175123e23942be801316e6408467183551fae0afc4a38969132e26bc4e780592a5a1fac7e88d49014a10ec6dd814c887701e421d8a898ca64cd23f5cc331e22309202cc9df066a34e44688725080e05d45b9902107ee23947eb8169123e15f467182bf00b22a244b280130dd217c48548e4d169230543068a990fd5393669c83f7080e05d447289df11a21c945b98fd702d20cd4810891f0afa338c15f86e90be242a44b489cf135e004c4fa8fd11a9236ee32b8a2f1b820eb26a4c3f7066a) (ReplayFast.packedGroup 6 0x7444834407990a2daa135c06f00e2013c039804d00a200f46cc8b6a84b710049a742218f363bc204cc4ed0c2500f6027805100de01c4039804d007a4e2c3cc825b007a013c028806f00e201cc026938b0f322dfc1d183b3076e2d845b48b55057e26e201ec255007a144c110879f1e8a1e0440b9209107e210c0f78b8d0132093a134d1ad0439026600980950132041c692915319da366c5b88b7516da1aec3388d70844307dc5c2879f0f36025c04987810ef6089c40b826b153643ea01ec04f00e60144038804d00de0884656803d16ba09a45c4843b080e2de221dc3af04061e643a88d772129101e01e8b5d075e37045c2879d0eba13ec5b68a7116ea3eec5aa83e7aa660f66904901e84d300f45ae9237170a0ebc027807300a201c4026806f155609a21eaca59269d00f6027805100de01c4039804d07aa4e2c01e922687ab00f492993d322a90eb607184250f2100f601e83a307660edc5b08b6916aa0afe1eb8cdd16e900f615f803d16d20eb40708b6d0c622dd4a9983d9203e48241ea43d9809e01cc0288071009a01bc13443ad80e601c40378051009a013ca658acd271500f615f85130c5e09541eb8b75075a012c8738e3519ee00f436b91cf23290eb61e381d101c20eb41eacdc117090eb63d185e11c62534c8aa8cd114e90afe04b8b7f0f0e1e6c3cc8b8516f2532c8aa8759256a0f1c1de87cb0ffe4a5c5b48b61171246ac5b24221857e08841ea83ad23122dd44dc83d78c6218dc5b6884916a90eb63cd83ac87ab2da41d98dc1075b44a45c2422184420f545c2422184422d74039807100de0144026804f07ae0eb49c543d78fda41e21d6c225119e2e32112c3af1aa908865ae82bf04aa2ab41d68221044a07bc03582d5246e2e1441b94d70efd0eb612a8aad16ba0afc1d683d504722e121ead23716b90eb615f8755075a48dc5c243ad906e23543e485830ac241b215fc8c9057e0eb45ba83b3076e0ebc5b48b5516ba494c318884916d90eb65c482bf009e0144037807100e601343cf938b076e0e8c1d78b5516c22d741d687dd07a90eb63c3809701320eb455c8f0110e60f563d18b84875b238c47083ed03762db433d8f3916e10afe027805100de01c4039804d0f3e09a66e1938a84b74c345ae41ff988640045d541f9a18608ac6be85a70a0905ae6218631185105863178c9e817b0f146d240af876a2dfa054c0a90d0219fc4b440a991ca238420287e712d10206192806c80f301b48c28d5a80b331f462f40079d222eaa002c3f7066a0d144ef805904b6004c0028bc514960b0c6598355189a02ec0039087015d001e00389df07ee0cd402c825b000a292c1aa80bb178a32cc62680a903f241941a2801305860eb462f8b51005205a45168d3900f202044b2905d145e02f4473867b015d02f63988e0e8103193c4968a4b06aa02ec1a2867f11ce15c41348c29276a4adc32f86bb22b901e64ef83f7066a016412d800514960d5405d8bc5196631341a2801305860eb462f80a903ee34e461b80790102239c34680af84d230a2040c7d90102316a03cc05904b6277c0028bc5075a30dc1fb833514960d5405d80a920ca0d1400982c316a205a469c807911ce02bc7a78c28815f00a44b48a8712c207e482780c3145e20740ff4079815200a44ef805904b600145e2906502d230dc1a2801305861ba41fb833514960d540fc8b512152030c39f88d518b5001e1a2805904b6004c00282c30dd2277c1fb833514960d540548bc503f241946598b5100520eb40b48d391832247c472857d02d6251c7078a570c1a01e4348872f26a5001602c825b068a09540b0800507aa498c05e400582c2095402c825b002602a4014816913ea34e41fb8335188633fc48f88e5057e15f44a38b13132e28bc0578005000e077c8b043d580b20eb412d8c5f06560d1449683d507260ec49328bab0ef255ec3d781f087ab01641d6825b18be02a40fb89df1a72358c1fb833506aa02ec19591870f5e22c43e58cb111ce2eac33780c9185209a43238c4d0c2a4bd426e9209239631521acc4dd0c290d468c39113056b191c718416180b20eb412d8c5f13ea277c69c83f7066a0d1447288f702c23f5c62183e30762498c93284350ef22eaa12dc25b002634e41fb800311ca277c1a292c91f6a01ec1ea843a84b734e41fb800311ca27d44ef833504aa096c0b08fd707c60e4c1d88c65075610d48188b9884b7004c69c8003123e0fdc472857d01520afc014816913ea0cd44a38b13132e28bc057844f087a2cb42038005000e2202057cd3907ee239405489f5266a36840ef8657000901e605480291a72247c1fb88e50afa0afc0b4896100b20cd41a2860d145e0b0c82787f480070d6424180a903ee27d44ef8d3907ee0cd41a288e504b6000c345868102c23f5c1ea83e3136a10d419582b50ce630ac2508cb0800734e448f83f711ca15f405482bf002600a40b489f5066a251c4b28969132e26b44e7835100f609545898a2f0006101c002800703be0f841f3844f029900160548d39123e0afc1fb88e50afa05a40148969139e25944d68947132e27d419a82091cde0a64057814d00f2064c5444003800601d40028b39041233fc737945e86a302a40148d39123e0fdc472857d057e05a44a3899712c2096c009835913ea0cd41a286e9125a07441ea8b13017a)) (q (ReplayFast.packedGroup 6 0x1fd2439c87d16d200f45ac87ab10e651823f3c921273a55cc41f87e704a521f601e8b590fd624b443e825b171921f63f583d716da00f45ac87ab10fa200c4079185056b073c15a488190ee21fe9f3871e90fb24b401e8b590656024c113800316c207c48b38a1f113a205c5c5888316ca0cec22589e087af1fac01e8b590f56024c00181f100e601c40378051009a013c460863516aa28dc2898b6b103a0f5a439c093044e000c5b080130f2211049958a08903b0cac458830101e91fd64698b648fd72dd401e8b590f561fac2a48b6c8fdf18f427d8b168fd707c453847e783de1d62339cb550c6e19ca3f2c5d914de1c523f1c6a514a11e460018b6103e2025c04a844109211dfe28388c0812700f45ac809322fa2df23a8c1c90ea223023bcc0ed293d1d4631786d70e391cfe0018b6103e2004c2208cc7203623fa12dc7af0bc23cec15488b1230e0cac42280190392518c889871a812700f45ac809304b61ebc1eb8b7503e229c44608b7f16da18bc3c5917f16f10f5e01e8b5904b61ebc5b4800316c207c42f083d717121cfc5c68441198e28146828e4f11922e0239fcb6904b600f45ac87af0bc20f5c4638b8887af07c401e8b5907ae28245038a051d3e34e468288c116fe18bc39f8b8d12423cec46982a916ca1c543378d468e7f1e2c5bc800316c2004c01e8b590882393c6678b810ece1fb46a0946087af000c5b081f1012e02542488f8d08822d944698b8c84b72e143c783d6812707c4049803d16b205a45aa81f111822dfc317825b0c6a1e2c5ba8b6d16f2461c40186c5a30a31aa0b4c32b02d10f5e1eb8b688c1707c45bf454ba30e1fbc4028a6887af000c8148b6084b700f45ac832b0c6e2d540b4c3cb1901046e0f88c84812732145c2400383e22304317854b00062da41eb8b5d03e200f45ac8093012a182c5aa863516da2a8447a8019048205a45b2846d072203b412d8a09140e263469c811b01761c445c48e2d0cde442a12dcb5d04b623345c441698a96000c5b483d716ba07c41f7934f066a2824503900502d20d545c480bb21b9182e2a5800316d207c4009803d16b203fc7328aa90d761b543698b8d00324d7c21a8e0d198d152e001803d16b22dd4339862f0c6e152c5aa44e783a20efc32687ad295201247c3935501f634cc036817f0302520c00c85d51f264322001c0030e7e2dd2001c06f00e2013c039804d00a21b1401e8b59077e31fc5b584e71712000c01e8b591fee0e2c1c48105020e090466b80190a2a3f82001c6c507ae2d740f8803d16b210d422d84672af62d945c68003190a2b0c5c2891b0f560cac4968a1f0fda2e02273c06f00e2013c039804d00a21b1401e8b59077e31fc5b583d716ba07c400988c7119623245c68b71119a32b45b28729066a1d445b685e5145e29dc305885901ca1404273956116a9182e362803d16b2182c5c287ff230d1d4681986c5809e0144037807100e601349c5873f16ea1dfc3a887790d8a2e123bcc62f007a2d641df877916aa18d45b687af0bc2140ca844751809e0144037807100e601349c581f108ce2e343a88d9716d51d462338b8d03e200f45ac8751170a182c6ca477f809e0144037807100e601349c581f1007a2d640728d210c162df45c28751848a465c8e8957a8e7f07c4460803d16b218c45b68ceb0e6303fc8de8ced20961cbe2dd957a8d8b07c463e43d787ae19ce0f888c08bf729c45b644a1877617ea1ebc03d16b20eec0f88093012a18bc1eb8b550c6e18d45ba8b6d11ea2a8400c8d0d243e090421a957b1a262da40768cc71412263408d80bb0c2e43741b391b106c90f5e317803d16b20eec3c18b7507ae07620f8c4a116d20e845b083b516aa07c41c9803d248a2d622bec2190ac112862508b8503e22dd41c9803d16b215f45ae83b107362d545b0860b137218bc3188b6d01fe378464380490a1606122bec03d16b212845c281f116ea0f5c64f8b7904320e4c4dc878722a912862508b5d07622d541cd8b61007a2d643d7803d1d2e2d62250c03d16b215f45aa83a516c212845be860d848a47443f844a1807a2d641c981f10afa2d541d28b610c1a2e245ba83d700e601c40378051009a013c339867516e212848dc8ebf271519ce0f88b75072600f45ac921314be34e473c88e516f20fb4691460d865628ec20f89290322130c232922483e307c45b0839b074a0e845ae8b5516d215f601e803116b107c62be81f116aa0ec41da8b5d16d219cc30646919012278a339c03d16b201cc038806f00a20134027832b125a19cc4dc87870d1a2dac3c58b79043236248e7468d90821fc2345c7ab1b1119ce01e88b116b1185657081cf153e278a2d3c92508ce447cab941f18afa0e4c2d38b5d07562da40f8860d970a26e4305c03d16b21e543c789cc83e30e4c2be85a716ba0eac5b4803d16b20cac49695572af6494c0f845fb8f5a46e22d3c03d0f062d622bec393007a2d642be8b69076a0e841d58b5516c21e0c5ae457d807a2d642be8b6107360e945ae803116a915f601e8b590afa2d542c1c0491e4115f6317803d16b20ec431a8b5d16da35740444571864a360215fc7931b6109ae7958e30807b01bc038804f00e60134028803d16d61e4c4dc826b076e2d541d98b6907462d841d782bf16b9158620f91cc89cf18d48198b6c88770ee492e8acf0552) (ReplayFast.packedGroup 6 0x2c7464481c70a4a0062372c3c31bc119ce2038645190e143c3398b1d078646f4abd81d88ce7024c2038d2707260ecc818957b1659024e2038013007218bc0498673167218c4598904b1d7213ec35d850b1316386459091ed00f645fc594878711ae3c3c5a24673880e18bc07f8ddb0ce623d400c4673880e18bc265852596fe1e1c3c787931692500458e4093967a1e2c31784071b960e4c2658b3924962cc48258eb90a1e40c40d6809289970e4c07f82391bb6132c0e386d7027e1c74292862a899703fc11c80190126372437290cf05e6550a049d57b00be2cb46778092880f2c642038b1d0f26437a203cb19080e2c841d88dcb24de2cf431786350bf62cc2203c407099631dc73c88c116922cf41da860b8ea22cb2265c6370c6a2ce459884a115422cf49178dcb076a2cb2203c3bb0716487c7fb81070032041428a8407077626e473c878723722cf2203c62f0c6e18943698b38847300e401b801304722c8420386730c161e4459e87e7124a2d4440f84cb190a29f453d839313e22b1c4dc8ccf11fa18bc21a86bb012e2c7466d8b2906fe2c94698921f1fee1fae0839266812f0edc1d180968fcf2ce4305840704722c847538b3110922c6431b8c768f23182c2038239164239e43f38b391d4e18dc3c847e78c16101c4958925169a12145a8460b8ce6101c11c8b21169224b459c860b167a492c75f87919662212458c460b880e2d24496867304722c843f3860b04361fac3c884ef09f213ec03692f32a0e141c72b479184722c8430582130436101c3a8892d167219cc3c847eb84722c8430582130436101c3a8892d167219cc7e784f90f2314c49258b308c17101c11c8b210c161e423f3c7a916911e4611c8b210ce654ea3a8c3c51a461cfe3d582190c1519ce203823916421e1c3c787930f162d2458e8b3d04320f14691860b9f9e16ce4008fee880f08e45908b2d080e2d342d98b250742372c59e860b0f1e1e4c5a482a31639182e59685b320522c922d9c673163a1e4c11c8b21080e2d342d98b3d0c162dfa339c239164216cc59e8407169a0864477923a8c172cb41c983b507662c6458e8cef0f06080426c82a3126916ce2038b4d165a08e45908dcb07260ed41d98b19163a1e0c1008e79167218c45984407965a08e45908407166216cc3c58dcb07260ed41d983a116322c74592878324962ce22d9c8dd165a08e459085b307260ed41d983a116322c7459284390f0624ca2d9cb3d080e2cc4596823916422dfc3c38793163a3a449ea8b18880f237411c8b21080e372c1ea8b3c880f2cb41c983b507660e8458c8b1d164a1e0c6e4904b121e24ca1eacb7f11821e1c317917e847308e45a884070f1e2d24490892316722cb41d583d4880f101c9428b2c880f08e45a889231692249459c8b7f1d4e40041cd83af16622c645928731163908e611c8b2d080e0e4c1d8839b075e2c645928b1d1fbe2ca42d98b4d000a29dc2658b49125a2ce430587871d2d182e00980390076492c4dc8d7d166218bc59e85fb8f5a45fa265c013007200ec26545b3925624a459c8b491d4e1cc459844cb8f1e23ca203c239165a32145a4892d07af2ce41eacdcb167a23045bf8a710c5e1e1c8bf8b30847323ec009803900760eac6e58b3d07aa2ce41eb8c851692249c5a68239168a2a8c4148a7714f634e45638e2d11822dfc47f866f0c5e1e4c21a8b1d237a2c647dd8c6b166108e61d584831262372c59e87ed11822dfc31787870f2608e43ac8b1d041e178427782b1020a23d46ed801887af0f5459c803b00720eac6e58b3d00262c94a5189eb13de277c53d8aa3205247145a2878716921fb44938759169a07dc6ee43d5807600e41d5848311f6004c374893307aa528c4f78a7b15460f5a1eac48311f61ba449994fd16620f541ebc8c916890f5601c803b154629ec56390011f06269458c41f19b322c7204bcb191b922c9204ac7b5042e2be2049c3ab164101ce3cf85131aea14d42d994ce80e30cf49b8406f8f46381a028cbd912962f52027c2451fd10136414927b09964cb2023c7870eae318a01ec7af22cd00960018025214a011a001c00316ea07c42fd804f00a201bc0388073009a02549c5860b0f162df40018b750a261e1c31e92b10ce5000e027805100de01c4039804d012a4e2c3058795170a1e2c5be81f1007a2d642f0800316d224b445887512411000e1eb8b89009e0144037807100e6013404a938b0c161e545c285e10f0e000c5b081f1012e0f540498b8d1242234c4498b650f9646aa049c04f00a201bc0388073009a02549c5860b0f162df4049822700062d840f880130f2211045048a051d3e34141be8db901da1aeca4f43d7919a013c028806f00e201cc02680952716182c3ca8b85124e00f45ac854b16d2024c113800316c207c40098b65118e3d045c68e9f14121e421eac04f00a201bc0388073009a02549c5860b0f2a2e143c58b7d102e20fc39f8b8c812b07c4460809516fa0f545aa811b8a261f1204ac09502362e121eac62f012a2e140f8807300e201bc028804d009e18d45b680eb080d02560018b6103e200f45ac809707ae2db443e8b69012a1f2c3ff8801101e2e241ea91ab08022d945ae821901c64a5a04ac87d16d21fac01e8b590f56024c113800316c207c40098097012a21cc5c687e7086a12445048e9f1e82))) (q (q (ReplayFast.packedGroup 6 0x26e43c38f74806f00c45dd89b90f2a47548e18bc0806b00dc596803904de00d459283a3074a0dfa01ac07504de01dc01c8393006e2cb401a8b4106a22c641db8b1d010e4dd4ac980eb16790d461378075006e2124596426f80720e4c01b8b2d006a2d0459083af07362c7459287a7047309145204077807200dc596807504722ce42388b2110922c641db83a5163a01dc592423980ea00e401b8b2d006a2d0431b8b19109209bc39c8fa6807301d401a8b4116fe115c58e823916720d445a48795007223021a8c0750c8e00dc596803516820cac49685e1116248240e4835108eb421438e423988ae2c7446086370471115e5bf879908ae2cf2238c3af163a01d431d8037165a0e6c1d88b2512e62c6222bc075006a2d041ebc79f0a9108e61378b1881d7327c5a44037806e03ac5928075006a2d046728acd0073532459e403780ea00dc5a680eb164a0e8458e826f1632357c59c86a7090600d401c8b40806f2c7403a80eb164a0e841378b191abe2ce42418035168200dc01cd1ff11821e1c31786170212144ca6992ea806f03ac59283a104de004c01c80370cde08e48d08e7d08822ca44698b50847303ac59283a1006a2d044f58d391a8e23844608b292996235c02140eb80ee2c741d983d7167201d431d8035168203ac11c43d780ee2c741d983d71abe2c621ebc0350b5508e66e18b3c80ef00d49188b4080eb2cc403a8b5104722c6431a8077129e2cb203bc077163a00d45a08457167a1e841eb445788ae2d245988239163218d464f4457966208e458c863500ee2c7401a8b411f76230459083a50c1a2c921ebcb3104722c6431a8077163a3eec4608b21072646e21bec6d724110c6619587a52a6909be01a803b168108e601a8b4100ee00ec58e40978a263e2a03bc0770f0e1e6459e879b1692025c59882392a4e2c62136c32915c108e601a8b4100ee1e6408d8b3c83e338cc041d2090105025e1db83af07662c645908b2d01274ad49b492f280ef00d45a08b7f07460edc5928739163101d603a8b1d01262c941d180768127024c5908075163a2cc401a8b41012e2a7459c863103b23cbc59e41d98a26407c3cf88530f023b549d54097812e0ecc2338b2c812701d458e83af00ef00d45a091311b822d2203ac035168201d454e8b3880eb00d45a09231164a00ec58c83a514e22cc201dc7a70a2619149584035802608e401c803b01262d440ec886308e22c641eb8483119e2d1439481f1086e2c9401a8b1d07960cac03a89ef14f61dd43b888170f0e1e2c8b3889b1f9a2cf43ff85d7093a505a03acb25007200dc1bd833b11a62ca201ac01300ee00e401a8075006e1e4c2fe8a7d138a27c4137826d056e0c644e989fd06fa0dec19d8456886f0f048d441f183e22c741d183af164a373c59041f1847210dc592839b03e110de07f8525159d0f5e2388b1901262d4459683d707260e841d98b25163a4d4492243d787ae2cb42388b1901262d4411c86d526a2234c5928b29086e19ca238c1d901262d4411c84cb093e2cb46af8b3911a611c45948b25086e1e42238c23901262d440ec84710c16132c65f884700324f9c47a4471893e2cb411c809316a20764265810b11a22cd421a8791164a11d423884731652529400c88c7169a35ac59c85d927ce17a23c8c49f02160db43c88b390c6e4f423c8c23901262d440ec84cb093e1b544698b290ce719cc4638b4c8ce700dc009803906fa3a7c50489eb1a722cb46a38ce507e219bc3178db3091d127e11c809316a2076426588d1166a004c01c8037119e2d1439486730daa234c5948791086a119c24e8b25118e17641be8b53169a27ac2f280051662127c590479191a62ca436a8dff0472233c5a28729007200dc01d860b197e231c00c8817169a07243ba8a7714fa00144f88b211b5610ec7308b248ce708e40498b5103b2132c6af8b388c171b8c99344cb82160e941d883b5076e2c945908b2d163a16748cd41d981262d445a4878f03b22c64aa88b2d09962dfc63b83a507620edc31a8b2516422c746f98b3089971e3c01b803b086a119c2308b25119e2ca41d28b45067646ca0ecc09316a2076458e9519075e0ecc1d18b21165a373c59241d996921e3c322809316a22dfc1c984cb164a03fc9a8862703b214963fe94a489972dfc814839b165a07c60188b208127024c59281f1169232141cd83a107460e945908b2d06ff2c740188b1883e3024c59284cb16320e940f88b3906fe3db458e437f874a365c59e8013007200dc01d8525168a2a8c53e8a7b13e22b1c1bf8e951c9e2ca45908cdb1659149632087ab0fda45fc6958b311f762c82265c093164a132c59c81f107360e841d18b21165a00c458e41f183e200e46e58b3d01262c9400980370f5614941be8e950882182c5904525807600e46e58b3d13de29ec55188c1168a18c43f68d8d1661132e0498b25002608e43b08039006e00ec2f084cb0f0e1e4c3c58b1d167a0124292867306fa27bc74f8a7b158a2a8c5a287ed1b52224a339c4350882555c5964525964a0e4c1cd95451641132e11c8039006e132c4f7837f165236541c9839b07420e8c5908b2d163a103468e44cb802608e401c80350076270c53d8aa31afa1dcc5a28b3d102e1fb444c8893060e1eac58e83a304dd101e3698aa88127024c20380ff0c8a19cc6ed84cb1a4e) (ReplayFast.packedGroup 6 0x196322803700620f1c03242f185e20bea097c12d0c8a00dc01883c7025e01d431280658a26142ca0182fb00ca4d2217dc0d314ce04ea097d1c3006e00c495a9402825b00dc01883c7025e501409685130a160bec28981cb006e00c41e3830f1f9e01b41b5821b28050c3e0e2850f00320c8c2899405039600dc01883c70bba0d94258889d101e500a096d4050c8a0c3c2ee853d025a18a2187c3c71f9e0d9432281270c5104be0e28037078e04bc03a830e86a31914312430f8c8a189c1b386252852299c109851327f501d6127884900ea00dc35d88d9061e144c46882e50c8a0c3c3e286291d8a03b4568430f96fe06360c688c0825f191401883c7025e049c84d8065213a491c28582fb81a60bc69a49402849f232c20f864510920f1c463824f125253941b292f3100a177447c858f05e2528428b84b3035a34a2178c645038a04bc0938537206e189a127c2fb083e191401883c71bea0d8c0978127061e023c287952b049e3e4c2d885bf0a6e1d4c178430f85f60f1c6fa8127083e0d8c0e28031118e191401b86e70c56144c285830f01a50bee01888c7083e191401b83c7119a0d941b182fb06a2022c6949219035a12e21a8c6450dce50a431280d30a260c3e109940285f7023c94c9466808f011c5bf42f18f0a1ec214cc0d306c904ce072910d17823cbc624407d8aea172a03ac03716fe00c45d787870f3201f201bc849006e0e8c03a8be717c618c492592270f0e01f63cd8be901262fba03ac1d10c9a0d4403a8b831f463f3a03ac351006e0e8c099892d04d601f45f281d10c9a0a647e780752a8e0bec9c942998bb61a5438b407d85e200dc1d18be306a204cc496864d00ea2fc41358bf30cf61b1c364807d1d5a4e4a03ec03500060d4401b83a3026624b45f7879b0c9a01d45f8826b17e61ba457180310906004c17d83ed1f9e1034472856909f24cbc55b8ab9156201cc7468f011a0a27cc5f594d9103e252403e8c8f21860c3c51c89cf13b224fc2e5886f028a21c43e7825d1dba0a6217dc64d03a20f1c1b183650436084c06992f309d6142c2ed84db0b0a1c5a178c03707462f8c099892d0c9a01d45f8826b17e6004c1788be50bca0bea178c351006e0e8c099892d17de193403a8bf104d62fcc1e380132a8e2fac9c98065103e4d245ad8ac31a720dfc33790c90bb60bc21bfcecb11c20fb495d83650abe034a17dcbef15c60bea1a8c037074604cc4968bef0c9a01d45f8826b17e62b8c00986bb10922f8c3668be50bca0bee33d82fb17d20d441f68fcf1d9613e440f807317d50d461e3836306ca086c10992f301a613e428584db0a82155c95d882085f7000c01a867b0bca1f7441088e1156234145068e41104a1982099c037074619341e381d110920bec0998bee85f700dc43183510d760e8c1358bf3078e193403a8bf103a200c400982fb07da3f3c206841b0bb61c7c33785930b0a3b2c40b881f10362fac5f687c9054a42c217dc2fb25460e0c25e92cb035a3edc2d886cf1c4e1c7a1a8c64d03a200c41e3871d22ba176c7e783a684d7193403a81d100620f1c468892506a21b5480a87190bb63f3c5c1826a86a324940e8850922b90bee26182d1070509be32681d1026704cc718426b9c4e0e0a01bc031078e21245da80370c5e18c45dc81d100ea2f0c1378e3117820d445e2826b2a8e1b345de8717090a176c5dd82f19f9e4d82135c031006e18bc4248bb50c622ee40e8826f06a22f147188075078e09ac38b85db1f9e0bc49b08bba85e32f045e1848506fd09ae0188bb7006e18bc5d78849176a18c45dc81d104de0d445e2807517861aec13580130062212401b862f176a18c45dc8075178607441378e3117820d445e28bb729ce54bc35d86d70da6006417d88bb078e12e418382f705e20e049cf8bbe87032ebc1c087cb22ee2ac46828b3311ae4cba1c0c8d70f922ec42a0877d16650bee21a830305f624045618d39145a3b44470865f177e1f2c2a087c886a3249436a871884df00dc317803110922ed43188bb900ea07441e3813304de2f144688ce9124a389c2ed8fcf070509be01883c7006e18bc4248bb50c622ee40998bc100ea2f0c13795470d2a4acc5de8fcf090a2eec10d836284df00c401b862f175e21245da8631177201d45e183c702662f043378013176e389c1a8826f156223849fb8bbb06c60d9497982130b1e161498080d284df004c0188baf10922ed401b862f0c622ee403a8bc3078e04cc5e08bb706a20744137866f117634141c0932f08e22a4c69c8ed108ad11c6018807517860f1c0998bc103a211c4667843509720c1c24a845688e300c41e381331782206c22bc8d7177d0e066828baf1936207c1bfcead17790d4633783ed1f9e10348898f110b0a2ec4558833b0896387468289f3226a0f8440b8381177d09be5e18bb50d761b343828bb71c4e0e0c135c3ed081a3c449ad8bb0826717846e38e9300ef1b4c36b801880eb074401883c7125609ac255403780ee01d401b813313721e1c1e385131bc61e02099c03122e62eea03bc037078e01dc1b240eb8a2627da03bc0d3006201d403b8bbd0a1a26e43c389f680ef39e45dd4075806200dc1e3836306ca084c10d80d325e64ad45e089b918ee1e1c5de8e17058e04cc9e34037806e00e67e78031083a26e401c880f17821e3c08d8bbc8073)) (q (ReplayFast.packedGroup 6 0x29dc5498d7f1f4a16644cec52513390be617c943e84a307bc1284a4190024d1a515c06d1f9e06041b249c99392127a4ffc0c3019601c24fec46b167527de60a83a117dd276e1e393d8939b13f4060455b8a2a156a4e1c0d5135f299c09e49ad81be26524d2ce350a261b849dd4239877e08e202cc05918991ac63588a9e932f1ebc2ee853e932b0f2ca4948879b9630ea274c0490792221c27445118a22175c29e498d90322abc9d487df10da19dc2d7496f80920f0c0c280190482256c03684f70a7e162c30945cf81f632220c2c0490786173c036809f09da256c11e80f70309256e14482cd0515173e27b85cf0a7d126e3d7849a82471e8c41f806f0245204e5bf83a319ba2f923fbc95b08e114ee9ca87570a7e14ec70b88128a771d5c29f853b0fee25ba439c8b510e5109e0c0842706c908d623889b7046925fe0e38f05027125e65a584fd01110a9615287c90eee32a24b9ca6912f125c68598e3519ee1e8c420948e92db33ec6f84969900a23e24b3c7a90a9125961498291110525860d68ee4929f04148af494b88da43824a4c7cd181d02563d680948fdf1eb483a80958fde32ac04a46e38dc639524a3c43524f525161dd874e9287021430b4911953e23e457c832929dd20ce20f80e711f21abc044482781c20f248ce46f589fa20ca328ca670271167e3d5859b877646e22b7cdd9239d154623992a4891318ec59542b39752097631b89b883cb1ea43da416d9cce2eea03ec8cd17f1013631d8c4080031e3c0008729103e22cc2cd88fd158a2b0c7468a810eda167c55740018f1e207c459804d0dea39040008a6d15022ae454989b911c221ac377807c80031e3c4138489033211c44db841b1456127c40f8aaf2752000455b8ab91d1a3c046fd8d9510da0dcc0f2825d0469000647188e102da0acc2b7865106a200042a846f58f1e2b0c5638d3915023c044dc88e1155e21ac2b786f50b950136244878f104e207c4598a331472013422b89db11fa2dfc7878faf088a2b0c12e8d3915020c5447182b3275112263c788270e52207c45988ff1b7e49ec642932d158a2b0c563856f0b3e3a3469c8a811e0237ec4dc88e3275221b443586f50566122412e944c809b1ca44598f7108ae066493d804d0a09209e394881f1166250c5639135104e0b9c48884949287207c7808a7b10da0b7c6fd4941877618c431a8c3d0f062e922d9c219077616cc8ac483390021d6a055c39b066620c441988b3156e2ac474f8d0516fe4004aaf87670ec611c474a8a0f131202ac078493f961e2bfc4148b02927b083405e49399cf2417a49bcc6323fd24c65eb839b17d9247e02188e09227248c23389188fb31f6c3ec831a92234c1c54943ff87fe4e42484cfc3184102a61ca82bb1d3e0182038c4cb063500d601a80708007000c05448f38006383a477c03500065572004c03500060022473c035000644ca447c0350006223a33bc035000619da223c0350006111a441c003006a47722d4c003006a16a243ec035000627fa439c03500063c8a438c035000644f22d2c0350006169202ec035000601720b9c035000605ca1a4c003006a0d22437c035000640ba412c00328b1208601a8d9c8feb00d47ee4061806a000c0304103806a040a365c003006a1b2a3f3c003006a2a323e2c0350006244a15dc003006a0aea3c8c035000643523c2c00323a51e0601a905c8efb00d477e4033806a000c01945e7806a179a339c03500064362306c003006a401a2fec003215116ae01a8b6e8aeb00d47f6455f806a000c7e5400d806a00322a0c0351285149601a893c8a1300d44a044cb806a24e224fc0350006323a238c035000625c222bc003006a25b220dc035000625221d3c0350006259a1c0c003128d0dfe001896886cf000c4b24351800624fa18dc00312c10c3e5de8bbb090a2f0217dc7a323110bc68c28afd22150a668c2910a82673b0c62a41298f5e14d2032cf7b026500e68ad9056806f019401b803900e737448c44065807200dc0328b7f1f9e07443228031078e1e1c8ea934905f613bc9ca830e80cb00e40e8803700620f1c2ed8b7f23aa13e4322878723aa4d2429a850b05f500e601b8b7f00ca3f3c0188037109204a495a8645006200dc42480651f9e04a427c8073284231bc3188039049f1e6c096c79318a104a60948b7f01e629c47014129a386500a03ac923232101961e3836300ea01ac01b8031078e019410f811b09f20a6428584db256a161c023406580ca00dc018821303de04a409694028277069c1f5412d8c8a144c314930b0f0a03f448886e68253084c322803700621894289940280eb04ec3228629049e019403a812d0c8a03f43738f930252469a127c3510277019403a812d049e191401b8031078e144c285850f02760bc40e5806d0c4e049c533821106d50bc61e382f082770f1c3738623038a06b409d84bd09720374aba892e825b0f1c09694a508d20d9c0e5806d0636242425d4367a94a11a43718645109200c41e384bd0972248c18d85e300da037409d836b0c4614d4097934909de0bea097ce5f043d04b63228849078e1894a2094290c4e143c5338019269237fc27f85e30a7e04a41b240758f0e00dc5bf40658c8a04b4032812f280a01d4312412f878e04b40978fcf0c8a019401b80310c4a01d48e1830f26d2500a187d20500d9) (ReplayFast.packedGroup 6 0xd8430b4b6b81120cac25d957b24d64c625b2c1d10c921f8c7e78b8294cb0ecc1da8bb71027471c5ce40938b9e024c5f283a1074a2d746054093870e173c5b28b7916d630b404983b7176e4dd4617875114c9024e5ce85cf070e2d945bc8b6b185a139c5db809310252de631a88b717392dae5b283870b9e2dac1db8bb7193e30cc496832b161e26e43c3878b11361a346174b6b96d6489c5db4b6b973a2d9401885ce96cb0e1c2e78c0b076a2d945ce43878b9e30ac1c38bb7076e0ecc1d18be516d630b43cc8b7d18162e740708397245607bc6774b6b870e2edc1d98c0b076e2e7461585cf0726024c9258b6b1835024e0498bb68e7f343c07f92f91b92212c2db862c870f173c1c38b8917c90e1e2e78387185a30ac5bc8c1b0c621cfc60583b5173a494c9ea473f843248ec61593750e7e30bc7538c32870f173c1c98b850f0e1e2c6178b8917ca0e141c38d6097130e841d28c0b00622e725c2cc2b16f22df69258c1a96f3173c615839316e62e7431b83b5074a302c5f284a1185a2de46198b7d170339e46174b7d810e564a5bcc5cf16e62e741d28be5094230ac31b88630f8d2dce01884e98c9613a418945cf979e0eac1d7839b07622edc5ce8b7317ca302c32589ad0b9e0614619896f0f4e1eb46178c2d090a30dc07f87fd09a525be32589ad0b9e25ba0c2c64b0f5e06122e7c1c50b9d0d3e3a4834f11c52dce1d88b9d07362f941d78bb70756302c60d80ff0ffa2dcc5bac07715512dce615863124961e1c7048c2f18ee3a5c6194b7186564dca049c7870f36024c6194b6b8c961fa251bc3d3152122f61e487ad284d22de66e8036909b18c431b8c1b17062e72105c5bf048a2134105839090df1e6c5b58bb68de330ac31b92891739057e0af83ab18fa47146e08c2d185e2edc1eb8c1b1f7600ec5ce415f802622dc61b83d3090651ec1318ef307de0eac4c18d57014a123c37888c0829b0f5c60d40a587de0cd45048a07200a27d41aa83e124fa0ba40ca80a502be0532378c013116e30dc1e9848328f6098c6ab8ef318660fbc1d591230de221bc503848d05c6239a437c3ef066a277c4fa835507c249f408a82e910dd098e1f7833507562b145618acb200a27d44a98e4706aa2dfc1f0927d091e2ba4246826302c60b740c480a5117922de61983d3116e1aec51b86d518552dbe3c98c2e916f30cc1e988b703620eac460862f0de230ac4908d2e8de31bc451b48b787562dbc45b8c1b1f7629c45ce935118552dbe5f28e49140e0014595c8c7186922de1e983ab00262cac6158a370d762304800862f173a189c82580ed116e2f92595c3ab0906004c490863b1a5a03b445b8be501fe17845954b6b90c61e3ca448c2f07ae335455acc1b1f762e7251bcbf907de0eac2418013118240045bf8a710c5e2e743c38c1b146e27746828983186e134c42390b3185e1e2c8bf8c2c946f0cd41aa80bb1aa630b455a878b007630ba40ece3917391e0e32188dd0be22bcc4608b7f0f0e012401d8c2f0f1e1e2c6198c2d0bc228dc699850f0f0630dc5b5801928022f945b68c0b103a05a25b6c8ef200a3a7c38185f700c12dae32186d701fa071c38b813903021ada3c1c5e112421b54a9e8459038e00621f3cb6516fe1e1c3c183e7176e012401d83c9185e4d945b4c78b18590f9e5bf8acd1b821e4c6168c3307ce30ba3c1c0ff19de37241de87831bb62edc02f87932a6630ba5b2c39307660e845db878317c92d8631a8b5d806e2e725acc8d120522f945bf839307560ed45e78783173904de1e580d1026d2d567dd8b9496a30f5c3bf4b4b96960faa5a6d20923bd2d2e9db82a6870f0e1c67945b58f3e144c083810509de16d426d4b49878a46e2379c20f0f421bca06cc6130c2e13dc06c806c8b030cac2c08088955f0cac25d8da722ce067c90442ed8e4235f41768234931b440482a4785955e0d2c2a7898c8aef2fac63b89390ea22fba2baca61156e2b147af86f911c223942ba85770f092d1e5f8897717512d1628a922896831ffc555879d04361b6259ec79d20f220fcab64b3b872646e459cd34328ad2cd667387809663190428987a31c6e534c0828628965b0e8422086f71b721bae37588c08def2b2c4a988c10dee123a594cc3b0c6e4a245d14b2592420c8c43c95728b3b248412d91d48877167421d4b218bc2191c96c82a9294e1c7419481c91416006258ec7a909f6191c2f086c50a7e085c0254b199956037c30c46c58c8e1b12589d001187506160c2940100312c4606e8a4494f30f2c53c4b0f8772177c2ec957b2aed2bf631a94fa95eb17847188a53a4722b82445c4b9111612f239eca53145a290c52f873c95cb24b43d5832b274e459a56acbbd1f062efa0d9c1b3088a257a568c401156e2b1471688e3153a1a043ec4acf97c62d1c556c44110e52a76459955b09a2115a1bcc44117c5028e05183789537006436985e8827f071c07d813e95330074533487d8056009c30447f78fee01120c9c6bf1a0a283448082ef066219840c9887c951b02940af814a829b05344c9849e9513348c77a84f91f9d2a1e35f8ee7166529d668c8cbb21b919f65618a2d158a290c33e860502be198252cd55b05de127a52bcd6908ae2b9204dc72101363a8a1a1d049190e1aec280834311f927a62dd838d035a017a45bce4913d239f23c4c8b70f12)))) (q (q (q (ReplayFast.packedGroup 6 0x5604981750e1a21dc43c892d16fe230431787130e3e51f438e911300291c4e3868175039e0724407920917111c36496817506ba2f3c8c38bb7075e1c343c98c2f24120724389901111811c4e8c38bb70e1a1e4c617878729591c361ae8bcf230e2edc1d785e1125a36540728c370c5e2c84ab58c1b0c6a2e72345cfbb183512be195868a84f70ccc228417584f630cc386892d02ea12b62f0883882eb05d413d8c33095e1c345728bb7095a1e4c8308c2e895b12b461a817504f630cc49684af0e1a203c0e784bf164a276c61b470d985a09ec61988b1176e09ec619817506ba2f3c1128cbf186d12be13d8c330bc20fb42568c35012609ec619892d095e1f2c889870d185a203c0e7887e8e1b09ec619870d11622eda386c4ad186a024c1ae8bcf0f32080c8478ab711c512be13d8c33095a30d4049892d02ea224c44c8787064655cc64044ad84f630cc2568c2d0ffe1ea478f44ad82ea09ec619880b125a12b425787130e1a223425f44af895a09ec619892d02ea294c47c8a9f039e12f425f871f07260cac3178f2f176d12b613d8c33125a0d745e78a690d56177c40284af11321e1c19584ad176e1c7c1d78dd4901724b44058a690d56177c402871b095a2262405c92d0d1a1c4c54f888d1f891c4e2ef892d1e3e25cc4488dea8d1b24b452988f9171e2a7a13dc7130d1a30d4495827b06ba2f3c1d783b1176e2e742108e4a8e271a3461a8c890c291a3640581750d1a30da13dc27b186a1c4c61b880b81263222389c27b186a05d4346c9252ae6024c4318c8516d23704252cc2f04862eda13dc8c706ba2f3c2528be5073605d461b827b18ca24ac50584bf039e1c4c03688f910162a2213dc863094a2e341ae8bcf17ca0e6c495817518ca282c346808104f62454647cc85185d2e361ae8013119a38ba252c35d179e12945ce83b1171a2edc3cd88c71903365461b4b8d82ea0efc2ed8081925629a484684bb039e0202252c175078207442ed908c82eb0d745e781750b9e0e6c1d783b1186a2f945db8b9d125655ec21085d51c95108649586a70d5a2b843558421297105d62528b8d02ea322461b44a5991e05d461b84a51901323e0ba8c37125a32066408c32894b12946e8889a9913218c640cc85185e31fe6ca901f291131962ed8a68971b17846194a0b8d56163447c446188ba52f20bac4a5086a0d745e7846708c211ac23482a91e6a2fe400c88c717ca24941ae8bcf002630d40ba89eb19420ddc07682270baa2da4505889b0f0e0394317871d0e2a073c2c98d2d0d6d2da66198dc1190a2dfc5db8c2f122a5222252c2f5094a2da423585d500312da661b84a50bc230cc5b48c85203e30ba5b4c4a50bc21a36a448d94894b1a3461984a5151331f461644a589460bd42528a8905522da2544c68d1866128c17a84a5086a0d745e78c3715123214617943517ca2e345628e9f19422304076862f00ee189a5c6c01312021aec5b4d3e70e392a2661987e99b822eda346c68d05ea01da346c32b176e128c252835d179e1c743178f9a875b1e4c6ea435d875a024c5b48bb706ba3664617435d8fd230cc496868d186e20fcac28a8906460d74ab94a898fd230cc3468c37107e0eb45448b6096d31fa4619892d0d1a096c61b4b6181262dfa346c3ad01262d845f28d950fd230cc58783b9125a1e1c3468bb70f261e646178c2d256a381c5a684652aed1a363f48c3306562a243468c2f0ea22da25b0c7e918660eb4049836d118236543178b6118362de45db94c7230e203c0438b89985a1e2c6174b798f261e6461783d718592dae19583c509752d96a6588c095131e1c3f48f7d1865276e0498d949377218c4dd94888fd30eb43f48c2d012632146178b7f13771e6c5db8907878a2a223f4c3ad012631f23bbc34102050eb661a83ad0c2b231c61b43ad986a0eb461687770c2a158447d911d0eee30d430a856117ca0eb4616841f16c2306c4ed947317391dde61a86150ac22f944648c31075a30b420f8c331cd223348e08bf906c60f145db8b0d185e55c44b690e68c2b30d41d68c2d1256107c48388f913762b8460d82cd042a08443f48c9f186639a430a8be507722c3c5609239113a0e343bb915e920f0eb461688c911e20b544838c331022327c2c8862f16f2184c60d490791e224ac30a8a9f17ca073c1dc8b0f120e01dc5c74615919230c41d68c2d083e39a446691c1173a2fe41d28615176e2c34617896d21ce3cba30ac41f20fe085430a43ad9256107c8e083ad043608645708691176e278c0e787ff254630cc1c98e24875b107c8a28363075a0f141e38c1b176e2bf45ce469180da2b8434849799c6a33dc88586d72329204e3a88bb68fe3024c46047e98c622de46154499877255ec25c94db033a4c82049c3930b9e0e1c0498c1b14ca302c24c8bb7076e0e8c5ce8be501c219243f4839722d20b4c7698fcf230a3d542ed8e4a8933173c1c38093183612645f283a5102512665b285cf070e024c60d8a6518160e4c04486a5170a24f4106823d06c612644bc951d2a220c7c8fa44998b9e0e1c0498c1b14ca302c0448b650d4a2e1411e8e59186e12646198c2d090a30bc55087f096cb0e1c0498647183512662e783870126306c5328c0b07262d945ce83a5076e2f945db864701121a94587892d14a21c545b584991fee2e166a1894286c3) (ReplayFast.packedGroup 6 0x30b404980151b8623043788bb680ff01fc60588c71cb230d45e7809310de2dfa03fc07f07260ed40ba838c80ff00546158c7d14e205346164015802a08245f280d900fe302c5548e9117390d762f086410bd1082600a8c0b074208245e788c101b20054605863506b90826104847f1869082600a8c0b02be2fe41d080d900fe004c5798209146e11044778b6d1d3e30bc3bc8e52841300546728c0a82e326ac10440d988e630bc60d842118661e3c0b8813a8133026406c4171802a302c4668bf902be05c464244219836191c2f08421185a1ea427d853f094a2de45db8c6b0092461458e88030f69129603f80db0275108603f8c1b01b630d4049842108e7306c03f8e34880b370c5db41238bc2248409143e78132250a17ac093051f2de45bf41a38fe230d20b8ca65179d01fe03b86d5186e05c461a807f1866024c6ca8dc1190a12942e7407f82e230d404986d5186e0054605807700fe1aec147878703462f949dc8db9158a2b0c5658f191a72254c17a8405080610045e783e7173a3a4460d8b79176e11cc19087cb041511ce60d86e915e6238433785fd20ea25e42bc8c2d239630ba17ac8e3091a1f2c183820b912a1c2c44b41a3851e1e1c00a8c0b00ee082c03f82f50c46187c07f81a3173a30b48bf8e9118350bd681e8391176e09345b7428f82e230d4049828e82e30054605807704160bd4493847317ca11fc5e7921f1b9205c49a18b7e88ff005403ec07d181511ce00a8c0b08e62f3c03ec15f00f911ce00a8c0b07420bd449386d5186e01fc35d80131b7223345628bf91d3e3d045bf822706fa05c41518c2c85eb005460586d5186e01dc10586bb002630cc17a8bf91306057c5628bcf1d3e11cc5f283a11e82089c2e78d9488e70054605921f1b922edc9a18dc0871f347c1c442f587a601f2147c6d51901082e00a8c0b00ee0bfc10582f5186e173c1478be50742365217ac0151816082c619807700fe11cc5f283a105ea2edc544801518164f34617878f16b10bd600a8c0b28a230ca105c0770416243c2398be50bc254f40378bb7257230ba105c07705fe01fc00a8c0b04160df461682f517f211e40af8bcf227230bc3c984a1176d0df63cc878b176e1b0c61742f5802610d461b801518161aec03b81ad041623344808ac31a7230d4236878705ea01fc2f0847f112e1c143e59075192e306c5e78e9106bb0f9c5ce420b851e082c5f2428f802a302c17f846d17f2057c5e78cef015e2e720d1c7990f162edcaca8c2e80ff16fc3f4807f0daa30da09dcb61186901fe03f813b176d05c65db80150f0e1e643c98c2d185e17843ff8aab267a4e1209dc01518160ecc5bf879b0f260df4619407f802a302c1ae88170d76004c03f8bf911fa51ec5658953027630d40498d9507e2327424687cb060e219c7c88c328277205c00986bb002a302c03f88fd158a3a7c5fc815f179e23ec09d8219119205c45f283a11e82089c151885703461e8417b91e70b9e47fa0b8c3850546215a09dc81700261aec00a8c0b00fe23f45628e8d17f2057c5e78c2d02762f941c283bb185e1e2c7818227071104ee6168015181640a4a44878b05f630ba03fc01500fe2f949dc820b027605c44648c3482e31e1c35d8817002a302c4818acb12a62b1480283a111821c1c6178837071e522209dc35d00fe2f9435d8817002a302c9dc8903158a082c3c38acb12a62b0c5408d39200a0e842df8c3102e2233461a88c1071e30b4a1e94891cde1c8c3df920907da0a3c09d438f8ec20e84579873505fa2f3c9ea94ca85fb100443983332459082e00a9029181505c600a8c0b074223ec617885710c20bdc17e9029002a302c40b80130f1630b44668f91186a1f2c4078dbf192e19bc5e7888102e249e203fc8fb0b7e233461a809316fe1e1c460862f04160e3c03f8c2f10c21e2c616903d22e21784311810509de14d203fc24500fe4822105c707041630ba383c093190a30cc41e80768843372c617438f90ae0104a44435d921a30dc1ae8927186a024c6ca838f185a1e2c1bec37d185d0e3e4938c35012623044868c371b2a1c1400a8c0b00ee210c6178793176e41d460d8635173a0f9c3c18bce86bb005460580770602173c8148b7f17ca0e4c1da838f02eb03fc5ce401586ba2f3c0ba801518661084389870d12561c1c3828c3501262dfc3cd9489176e31ac60d8fbb0f062e723f4c3031215135e1cd83af07622f945db84d717391c363868015084205d403b830105ee173c68f84c08e1b00540ba84210b7e0d745e781d103922e745c583b116fe173e619879b0f1e2edc8be8c2e88430d742108c370e1a173c595470d802a30cc6478421238230d404980728d171e1c8c4442188421c3461a442190720054619835d179e10840e88b9d07621a2c4b98fbb18362734544468b86ba2f3c21081d1173a1a9c3454421802a30cc42f87e906ba2f3c43b86a708422ad243bc85f12564f9c38c485f925620e447d801502ea0d745e7839b075e0ec45f28bb7173a255c21089730e36174400c957b10be135e12284d690730d745e7870d186a24ac41c83af07622edc5ce81d1084244fa41cc70d186a00546ca88c1291218bc7088caa8e1b005461989db0f1e3ab4617401582ea1c3440580151869202e43b8879125a201454f8a690d5a073c25f871b0e270c0c0d685bf0031)) (q (ReplayFast.packedGroup 6 0x46c230fcc19182230545f084b5190a47ec6338cb526351856aac8bf4815731346218b7f246a1e2c0558c548bfb0cec87b45cf884a3bfa2ddd4ef11f1135e35f88b31dc11296468801489171efc4b287bc88ff52ec95141318262536a14bc9c9052d11ee1998820819f1afc1479012814730245e683950cd60ffc0518a19019e25f40784473981219c460642f985f218cc1f543878b2649aa1adc5930b0a1f22147cd391f59057e747878481b3009c014835a80e3153c2a380708157230431b803b1755026657c809881270eac89b4091864e0b6203fc9c7144e0a5c04887c080fb0e34758915e807f0d448bd4015802a024c618401582be2f3c03e8c3501b200fc605840100fe005461587b3229e02ac3378b2d20ea2f94616943d0de243ac5db40ab802a30ac31b8b9d02be2f3c03e8c3501b200fc60583ab00fe38b45bf8b79176e1bc401d8be5051e02ac61742f58026333c37b90f2851f057c5e7803f181601f461a840100fe00546158013051d024e04988d717f10a3e5f293b9165a43ca03ec15f179e00fc03e415f802a30ac01f8c0b103a024c5fc88cd02bd028e05380a282bf00fc605815f17ca0054615828f283a306a147cc3501262fe4189898b0b1e455c0d582f5176d057e01f8c0b02be2edc1d9828f007e302c0af8bb707660e1a0afc15f043230b400a803f0de211fa0afc015007e1bc40498bf90fe230d420c923a812700fc605815f179e024c61a847307260e841d983b517ca2edc5ce848b08f62bb400a803f0de226e43c393d5002a00fc3788c2d291239e47969593185d11ee01f8c0b002a057c5e7847b00d21bc410c8c2d137239e4a448c2f153e564a245c015007e1bc4605815f179e1f44616847f937239e43c3804f185d11ee67c865d1c3511ce0498c35007e302c00a8c2b02be2f3c46086310c6e306c5ce8b7306262edc2128acd18590f9621e877d0916264c1a882af07c910861de8cf90cba11ea126c43d00261bdc3758982812700fc605807f087a00546158013012605d61f88f3f12021bdc770407f849a470461a809300fe30b40ba8bcf002a30ac6af8b9d01c241ec460424da382093461a44058c7a354a0d0ca671bdd01fe00a8c2b0342306c3188c37007e302c20283a117ca01fc5c0440583420e1e00a8c2b14e2306a1bec50f0031093600a8c2b1836024c53841a18c2a30d404981a1080906ae07092508343185461a817501262f3c00a8c2b16e611fa0bac03f1816057c548414d8672142206cc015185600fc60594fd183500fe06c8c2f029a30d4049824d029a00fc0d58c3501b230bc21087f0807f005406c8c2f007e2f3c61581a1185a05d43cc8bb7007640045ce41a1802a068437385bf01b230bc28d814d186e30d4049937d18fd068606c8c2f294a215480f80d9185e529442a814d186a00fc5e78c2d20762d845db824306f9053606c8c2f029a00fc5e781a1070e06b40d584d7118210863179098870f0364617814d118e0054373851b2981068606c8c2f029a231c01f8bcf002a30b41c38c3312520684373842106561e9453741a192520364617814d007e2f3c00a8c2b035a068426b84731a9e11fe6af8b9c88e700fc5e78421a0762eda1c3cc2d0f2a05d601f8bcf16fe0e6c0ba414d81b230bc0a688c101b230bc01f8bcf07360ebc1d88be5176e2e7412280ff219e212c316424d9182053600a8c2b0c6238d460d40d981b230d4466814c82eb05d45f2414d870e0934616878b007e2f3c00a8c2b20022dfc5ce839b075e05345f24387849a30b43c5801516fa30aa126c24d01b22caa126c24d1836036461a803f17f21d8400a8c2b00260b0c3d688c924961e3c61989290ffe0caca72803d2b1e337c1818a6900da53fc47c424d97f2036461a803f002a004c83a8095118e0b0a06cc03f179e0054615809301b22fe419a83f714e2306c3f88b61049a18bc3c5866f131a30b2126cb610f1641d461641a3a852299a06cc8d30346306c06c8c36834700540498a71185504ee206836906ca0f1410f403f807e04ec1b68421137104ee01f836d084204ec12683870345108600a8c2b0c6e2d721c3c47f070e11fc3c3877a870f00546158929083e213490488c1074a0e8c5ce8bb7038a369a09dcc33027626ec252413b802a30ac09d841f109a26e2126c03f06da00546158513006e1294a378b9c807f2f9421084730b9e00fc23f8386807f0ee428d851904960934851803f26410e1e00a8c2b24960e1c60d8b9d209616ec97c45cf88422f9400a8c2b1866173c1228c2f0f1e492c1c38c1b173a17a6189898b0b1e02222e7cc3308e610845f28bb70f3604ec00a8c2b0ac2107c0f7884d0f8e086c90385791096342a2bcc3b91b9234c425c810729b511ce5f284730af116d69b694a48af30054615924b070e306c75c8b9c88e711cc252cc2f08fe1e3c61944738f0e10845f28e37048a26ec1268bb718661e646168b4d0b6a3ccc698442197ca108423982091ba630cc3c3957b08fe146ca79447f985e1e2c3c98813185911ce5f28cef070e2e72210ccef173a218c2e78387802a0974615420987720e220bac01518562dfc9259001075e306c5ce814d8e622eda06cc0931b2a1e1c3c58549185901fe132801500fe0e1c595407f80fe09145db801518562dfc5388b79183501fe03f8c33107e231c4899139186a) (ReplayFast.packedGroup 6 0x1bc5e88bd90fd6102c3188bcd11be3b345e98c75248225f40248bd5190a0e4c269862f00262b7c2528bd71a2a4cc41a58501051e2c8c59381a100da08ec2b8428f8a4e0e3c0378bd117b21fac2058631179a237c63a84a50b8621ac4638a93051e2f6a1a5cec11b6e29dc7468d63145a2a0454a87490f7a334c1a587df10da153c2d781df03f1237e01d83d710cf4fe492047eb8a4e2f641c788c118ee41bc38d8fa68db7521c00c452780de149c5e986db11822dfc6e1840b0f162eb438dc03b17a91b6e2938923071e0e4c8378fa7065601243d78dfd19623aa47b782d30975149e3d4838f00de44c436d88c120de3e9c293832b108e03d236dcbd10c6215245e645278f52248c1c783931f4e0cac58f8dfd1f9a1ffc7b7941688d72f443188866871f01bc58a8bd90fd6248c2338437081623041c9838b26da400a037c06f08ce11ac5ec838f232e237c5d6879b26662dfa1c7c6d500de233c235892508ce24646538c750a4e2e2c1c7452780de4d445c99121137111ae037846b0db6041c6b3446b924a01bc23386ea88d30efc1958e130a4e1302037c46b00de096c5d6406f88d211ac2518b7f124a1e4c5ea85e100de0aa448b44a3a0de555c7d3446b88d224942358b7f20de2c8432181d110f655cca3e801888d71e1c8c48c7488d311a42358f6f164a41bc5bf84a318ea4fa442991de89471e1c23482a91ede11ac49288cf108a176444d889309460cac194871b175a2a9c3c98b4d17a92c9623482a92a823dba590cfa7124a11a418f8af2962b119c4318b2127d226e458a8b7e9643119c43181d917aa31d44dc8c85162b102c1c9903095e70e4c892906e8fd7119c491860a8f9f52943f54713868a0ec41af800517510c564678345002629dc5bf91c5092e0ebc1d889b5062a3a0c5bb822709522e9218acb7f0736231c5f888fb1c02233c1a28b7f12620e6c4698bdf075e26d48e2849714ee0fdc25280130f9e3f44394881909523de455b8ccb044e0b7c5078291052a3a0c2f585ed062a2b8c3894ae58bca445c7884ab581fe321c4f49048955f0cd486b4a9784965592545c64100ee43b400c42ff99de0bfc6e448db92162dd2425c1cd0d321c5a3c6c5011331125e5e583b11732319c437884b16e90abe73c8c1083f30b74157401f803e07e2005c78d00150e761ce849681670ee4059457b8c8215ea056c8a9015923663d28a8a89134d4424448d5a4c63eca35ac013266d00063e780008c9f193c35a46e78c9e236a35bc64f0dcd1ace32786b68acf193c359401b8c9e006a0aac64f02a9055e327856681d3193c0ab401581d200522acc55900291a6e34d80148d3b1a7400a46e18dc20052367c6cf00291b3636680148d331a6400a46978d2e005234ac69500291a4e34980148abb157400a46dd8dba0052465c8cb0029221646c80148e7f235400a467790c6318a157c2af0ced026e3c6809a83f30ef439f40a9888202a2005c00b03f1005e1e480168dff221437f457b924215ea548c78b19210dd6670837484f70e6c13d4a8b878a2aba197c08b065d2a26009933e94cb004c8db44d78cea135a33ec5e50cf916063d78580873f0e7ca8949a5934a41020f8c7a303e128f60348b66946f0b5c8884a1b80263d9a50cc0132325282e0098b3e80f3191c03c49ff8f56507a2b9c5731f71276e01389fe8b671ea42d949cd877a343a4e4c58b16ad237e49288de89370ef424d49bb8f5e3a5a4d6c43b233526ae4958f2a8b5b1eb42d642238f4e088a3fac3c5291900ae01587f4931b01dc939497d8c9626b2288c7a30a2122d63d38b4e84731e9c11c4433916a10ca381c8b51c7d0e561ca87028877248421d42a181160a82281c63d0a0525961dc932092b7444ca7c46e58dca54da49cc79f278d245632095148a9724ac2a5490f9082409a486c7ad26a907ee1e281fa858f1e7c163490b8f5e5002481cb312205234641f913891231abc215487b8dae21ea440c4ef1629212e7da8c6704822f2c1d8884b173104fe024864d027e0914024889090e701243d388808cdb19b400a486f90e60eac1d8886f173122463d3920311024e1c90d4881848a286c4ad910f1ed521fe3d787ad1df121e65e583b517263ed4633887310ef2aa403b8241109521ce5e583b5172621be7da928918cd219e77d8bcc830b1ebca0089210309217e77d84fb0c962c5c407484d97b60eac60b484b81fe0f0c1c6476f8f1e1dba421c89711260c8c499483d94ce32ba37bca670ded15de2bb93d090732dfc460878b2a1a102a2bbc939118215dc1d28ba28ccb0e241dc83bf058506563fe84631a620b0a056c65f0cca0654056483797b619d45e84821918239e41d58bd2903b120c6338fff16fe3b3c009878b17fa4a0c5f4905f152e39f40da80bb01da06c451e4813910e30e23f8d2890a0d1fa663994028e4b34e446880151ffe33fc5fd872517a11f4673c8ba28f931e2c54547c78c7a185a3e0cce50f6b2fa43c2ce7917d51e0e3c094f68c6718cc189477d97a639e45ea477ba8ee2ffa12dc92104b51de605d81388e2714244eb470da79e2dfa383c8c116fe2c6c3c58b288e0b4fe45bf46f781a202e2378c3b517551bae65f860b0cd7211c00c418580921ebc1e188d10bc21934154813f0e3a1c5429f817d0b1e061435b465d907e2c22319c98b0b1e06ac5af820122ae))) (q (q (ReplayFast.packedGroup 6 0x2fac145943b24ca004c15e806d1ab210d416288c90c2224c46b78a9105710b1600e84fe857b13dc2758fab14cd047e145906f1f4e012463383930f5a16b4a418645096e027c08f428ba0de03445f38c671f4e25f499d863104a650ec63b8beb050741bc01d8fa684a741bc7d3804918ce0e4c19587af02d20a340f782530506203c3aa81cb0516222c53c92ef1112268c111428ba0de3e9c129839318ce0a0c40781cb05790a0e48682890f5e05a4024832b051a07bc44b85d70bba088c03692ef03960af425c425398ce3e9c8378289072603443d7816900920cac14681ef04a64b141418ea8851305a43d7832b060203d44208222850701243d793d70bae088c3c2425397ce0124317863117c604744e142438f5e0cac04785d71e9a03d20f0d06f1f4e0124633839303c20cac3d78169124627f46fe828d17163f3402f81ef22ce505c3ff93a283c3129483780d117ce3e9c0248bc700262b8c63383932876231c5f8867503c218c445d803b17c62fac59584d3258a0c7c3ee8e7f19061c8455b8ab903ee07f41a38e8d1e020a0c7648599044e17ac2f6899d1af907868378c6703c2072c0e2943b1f4e01241c98c9f258a24343d685ad00da26e43c78beb29161b6a0f0c8c7094a03445f381e128763e9c5e38bf104862cac96291f31cfe34e401d831517d5090e5f384a517e219d405d943b178e4cec2f286310c0a290c55b8eb71da22f7c46b893083c33e9c1c981e081a33e9c0248c670726074432684a301a2050423f85db0102090c5f9892515e612f4192817f23c210c2121c0d10baa128c23f8fa70092319c3268df903a20e4c47d8243007603f45f58019063e0a2a121cfa718ce0e4c251847f01a2176c04085d5009219346fc811f048608ec9c982c514cd034683784a308fe3e9c0248c670c9a37e40e88393051249940688253063e090c11d84c117d6299c4958669058b142c440425380ee193402481d10282432438e8181125600ec1299393058a3eaa068c0d10a4700ec5f54289a0de319c59082a920290346326804903a205041458325093a19a43d68d330a7a0a2429f806d041e1354068449d92562b8438f428b851613043d6892b0cd111fe32683931f4e012463381d1028237e40d4803b17d6148c24e8ce90a7a14dc31192650f5a1b4c03b866900be0c7c49589ed08fd12767d38c670726176c2ea8019093a0c7c932805f08ff0a2c14187ad1bca19a4495847e8c47193402490c90a7a14dc0c086110f5a007466845239f4e0124326839318ce07446fc81a900762fac285850f0c46299c00c805f093a0c7c57892650516083c291866912561c72251d06f1f4e319c2519201133225840b44b4da7f247cc1cd83a527d22dcc5d0911d174d262e31e90671316144c71a804b0a6e162c2d885e291431a4c4504b3f868a0ebc4da4b2d937231d49378ba3076231dc5d34b2b8f5a1522542ca8518bd2ca61d88c84961347c4801838a915b1eb479e86291f3e041228ecd2b0bc21ea49b4938487f7249c47c863b0e22184c0bf83fb00f2178428e93a487f71c440bf863b124e18a4ab088ad07e50cb69048b0907f600642ec832d112d2c9e1de9366964b02346ed80ff06b9040e7ab81028eef2adc5588777141d2c8e03580670d652c763ce80829233248448c46958d2a1a64036426d925a17843d492b5113a09b44b944af925a12ba58ac3230602226205bc155016d2a562f08eee952717849c24a3d9f9e177c96a49498e520e7248bc4dd1dd522b651e8cf889eb4ad49b488ac82ef262c27a863f131645b42c7864f255605dc10986f691bf0ef49a489cc826f072c09b48a3848a52da173c44b19810a5e173829690a713d43ab484f8f424dda298c63d09f6419c9f98b17084a14c4035864e834741243139441034520f663388bd18e1200e038899101591f4e3e980848d5318bc63585068b77158410d8219042628ec1dc841f11da10942138a2b0b76456c2c790570eae01f41c6879d240d197645188a90d7e213c47e45b58dc21b7400c45679252107c2b08a3b1196236447c81810ace01ac10f8ed319de4b3a1c7cc151292304a132c43712260ee4491843b0b6908862a8885304ca3e5a091c1850d522f441108bd911a62f24490883f00de2f2c09187a30bc2231c32e889311362f6c6338bc70f960c1c8d54221871e2f4c110818500de2f2c1eb8bcd0fd73a44362c03b172508865d6806f04410e3e1c78c7c8d5301bc374886f1ba2061403786e910de144c460862f2562102a0d0ca71179906160c2838f034114ee63e8bd883432f4c6e58bd4830b2f5403781a111a614ec4638879030a2f340f2c1e50d5215c64078efa83cb2c74362880303c906160378bdb1ffe2f2c4678bd70e5212940098ae516fe3b3c3c98bad1d2206145c9453b80de2f4443788c114e2102c42f8bcc8a4f0cfc03880ac834306845ec8bd517a201bc5e59315190a0ed49a88b92885b1eb43ad438f80de21e2147c86f16fd06865ea806f0dd221bc6428bd880df01bc5e8838f0a4e1fac317840b0c622f3446f8c75248201240d088c709f61eb429d41a180de1fac5e8852717b2102c3188bcd09a60e3c46f8c7524820c7c0248bd5190a0e4c3178013094a2f4c76681a111922f6c41b8e7f190638a455b81f709ba3a345788283044e35f42808537085a20f20d0c38f0a4e) (ReplayFast.packedGroup 6 0x27d445d80d107362b7c0918bdd0026232c46488cd12623b3c5e4904708963da41f0814702920a4414a87c50b8a111a22fcc9b119a2f221b9c15d1f4e03441cd812320de07041b9803b16563be2207c12317ba4614192866f230a38748798bc9086a103c25c437382ba0d3e25181d79f4e319c195906f0f5e05a44be91c3023a32c407a81ef0116299c06a81d683833e9c09b906f18ce07044948347851200f20f0c6a70c92184c27e8972838341bc7d380d10736048c5ee943b15be04dc63387ef0076232444892c51d9a2f54498937903821a9c34e8bd129da07841e9807e838325cc46681e117a105767d380d1073604dc8378c6707264cec0ae81c117b60d1c92589b917a218bc0e894a91f0e0b140c0806912e50d1e8378fa701a20e6c1a3434b807642da0e0c1c120de03441cd88dd1f4e048c01d887e838303441cd81c117a223740ae82e9a0de319c7d380d107360e4c0e8864d1f0e52a4091803b058a05041a58ef883f30d2c0a041c19f4e03441cd815d267641bc31884b282bb4cec7d380d10736048c5ee8013026e41bc0858c6709060e4c19581f926e62f44318834f17b61a144728ab11576341453189b920fa1e1c0ae8bc9038212e40d887010b860a2444b41c19f4e319c09b906f08c2117c121415d91ca2ac46828ea11576298c4f9844b067638747b483e1102e0ba444b84570b86266c380815d03810d3e195937317a2048c5ee89290bf2130c33781b1119a232c5438bc883f34cec068839b09462f443188fa718ce0cac09b906f072626e43c391c3051203d401e808f0962050209bd06f1f4e319c1c9813703f20cac163431fa5623854313428b86562a7c494828a858f01243d78ea905aa0a3202dc92b0ff6016c53c8e11063e01da15bc1d1056e203215ccd631a720d3a0fcc13701a23e9c1cd812303f200ec77c41f9826e03441cd93e91f4e048ca1d8c67119224c485a90b903f22f440e8864d056f24ac29188110b1a12720fccfa701a20e6c0918bdd15be004c09b92c50f9607841e9807f226a39041b986bf007619145ea8e731d4e29dc99d8d630d3a403472e407f958a2b0c5638f19145a2a047808e5d1946492c51a8cd310da21ac3ef84c9056e16bc16e81df0b8e28540fc807e83c32b7c0098ecf1792112c8358a1327622b145618ac70b8e172478c8a0f145a2a047808e5d2496133c669886d19b216bc14a81f8826f3e9c068839b02462f7415c861d0fda42dc633906f0ff207841c984b70f420124326948b0de64d5c00c82c71e0a04da25bcfa718ce41bc0e5839300923e1c25b86f320ae1434440461d85723e9c068839b02462f7483781e118ce42d411190bc85733e9c15c8b2b26750ae67d3906f03c2319c1c985f105721fe40e585d18f5a050215cc5d11f4e1eb415c45e3901e072c208888a857303441cd8fa702462f742258bc90be241bc0f08c670726178ca1d8141007607440e58bd505722f422f1c0490656203c11180f503961044a4145d19f4e03441cd812312622f7483780130f96319c1c985d1287644d45628ac71e02178c394871a8bc73e9ca1d80d107361eb483780491d1a004c1c9811b17aa31d43b78f9d10d9050632280490b1616b40a08019058a05fca4145d182462f7400987cb06561ffc5ed8ccf1b7e2b0c3428d3917a2238c1f693728b5b03f42c5c645096d094e02487ad0c39078606881e104a5148e19282d720c512ce4dc8347807631d2129c34720de319c2598fa712fa4cec3188253287603441cd8c770e3512ce129943b01a20e6c83792651f4e319c65587f917b624c40008bd50f42012448685ad290e01b21a3cfa716560e4c6338fa701a20e6c5e8906f03a20d1c49887f9069701243d685d50c9a3e1c7c98fd2868f4cec068839b0726319c7d38bd1068e2f6c837926504a650ec00987b326d60d2c23f806d27121744864447fa0de3e9c4868c66868f20241a3434b8d761b3c33d8fc6868f023c04684b301010a2e2118a7884a73e9c3d58c670656023c8378dd701e907861cd8122824f248c1959167143e19aa068d06f1f4e0344291411f884609d2068c11f04a650ec83780d117ce07847d38c67024e4b143d6828b0c9645fa093c76117ce1cd49c98a691d4e22445f1411f84a650ec83780d117ce3e9c01d8beb0f1e0af41a384dd024e41bc7d3803b17d603445f382532876319c08f81cb03c2499440f82b9258a1c849c9878f0c8a01240098ae30be223248338891126235bc34e85e31cda0d2a1a3c25303c241bc7d3803b01a22f9ca1d8c67023e072c5f59265103e0ae49c992c50f1e0d1a093c25320de3e9c01d80d117ce50ec08f8beb0f1e1914024850f08fe14dc2d8862b024e2b4c15e447f84a607848378fa7007603445f3943b18ce047c0e58beb24ca207c15c9393258a1e3c26e8347919224c46b7902b1cba39e437790c4857b492c99d42b9a0de19147d3804918ce24343d685ad00da14fc2c5907505173a9c99d411f84a60784141811f27262fac145906f1f4e012463383930c8a12dc0a082b9058a419c57c82ad1ab210d415e42c59f562a6215ed2c504a650ec0f09265103e1e3c83780d117ce004c57185f11192419c4988d6f0d3a44d435f8905158a2b0c5638d931e3228b45408f011046057a15cc39320de3e9c02486450282319c25b825303c20a0c08f9393258a)) (q (ReplayFast.packedGroup 6 0xd5493e83e10bda05140ef8e390a82260429942ab9806503c62b40ab918e02aa06fc6130d5e4462055c09101aa037c0554201902e0f3a06fc8cd01220354009886f071a08046078bf5181a0b0c5bf90010f16037a100c09101aa23344658201071a21bc00985f105560fec5628ac3159640144fa89531a6e2dfc71c8407066a10f41f78e4724fa49fc1aa83e103be052416e883512f6271c26590470ca5101e5fe8b971b861e2c5d8803b17fd0fee04880d5119a232c100886f0026240447e8a0b13064b8440b92d1079f33dc71a85130e72041c72d8e450d6e04140258a02871b21bc0098bd317920b0c4608b7f08161e2c38d42ab90de004c9368c3917f62f4406d83ef13062b14565900512a60d544608b7f18fa123c3c58c3f022a30ec8e18b9e840321bc35d86bf1c6a204a06fcb9900763042055d2630155036e1008c0c81ab036c06a87110d4e0aac1fd80df153d0aae49386a70c8e0aaa06ad03301b610a407f86a70c76184c64384d511ea101c00c871101aa091c1c68393079d10a6819871101b618ec47a80910d4e184c55084ed00320f341e783f3020a019c9fd851329d63a9472d43cf99ee4fea1e6c497076a42ba1b7c3c310e50b26931805885370eac24b40db918e1a9c04883cd0c920a6c49388cd01b6178438f81cd038e2a7c6f8904308523cdc16482d309da0dbc98c889901aa2e2c0fa43cd8d4e191c14d892705571784822871f02f2185a14dc6a70e2202ec464809120ea004c00080591bee233476790a724be0a6c562900506aa0fbc4f38ec685372994aa593988133019c04c428780022302100cc43087a2fea048c091112233e20d5cc5f087a300a0d3cb1b1181024646488c70402024407081bb0c961c440d58e850a4607dc0d3869d15f2084430c84dd09da0a1c5338cf723aa133c05591d51e6234d4919925715890a1e46690a6834f0c4c048c0910e22148c143869d15f218f430c84ed06d20f3c108810519da189c05c850f034e1ada143c0910f8d04263c58c4c81230804071889100da151429181090c2202444a2804b050e07ce31e81f30f624462048c1090c221a742a2852301c62244036820105361ac44b888cd11da500c4b882150f5e0c9c048958f112a3d2431e80850556142c047808b232a1adc315429b8a4608049fd81f38c7a144c4c587a7290904262a2852301c62244036863d04020f9c1088109128a07cc143c971280507cea6293fb0a26396a084c0e30a8a419c448806d0c7a0f9c1088523040204241e693fb153e1ebc193809103e60a6c143852b0a3e225c63d86248a8b038c448806d0c7a1a9c1f382110a8a23d45508019048e1b422a2c96d20661a9c4bc89368a47173c6bc8934879f0da410883ce899f303425bd02917cd0f3e1b48215079d12ce35f8c8a82af161c0ab44b1a14e34d452d8a1a89472e1403642f1900a0bc2100c891040112765c280850c1e18846a842af855e303a23fcc1907662f12100c201072633e40dd836506c6038c0368215167103a607480b8840347ec1008c7288bf01ac03c4447918e316a207c33306ad0fa6360849e87bf2e9c72e8ba487371db462243739c6a151442a8ebc869f22a41ef86608697412c818872f1d710ba669a88ca858b00045bf42bd881a0fac00d888481d71e7c07542858f5e0a12141d1e90109090e4fa90470cfe17b432b83670a120a541f442238cf63a6a0f0c0051e0d05063d7890d10be01b40e58140838b07142d641d78c8a01246f3858a838324ac00a921718ca392a0aec64913da184a09bc781192a1422068c223011a090a000cfa70696000200ac92b20c623e41928ae0800300541f68fa701a20e6c091813720de319c1c98bd502ba50ec00092c51df2070499d911d1d4e18bc5e881d1125652a47c388f903020b120e0c0d10736048c0ae80011df22f7485b8c75038100067d3906f18ce11fc0eb806d12fa03441cd80011f4e0574a1d81e117a9000600088c91261000623f81d700da3e9c068839b02462f740ae943b216e31d45ea813720de319c0008bdb038226e499d862f132a3a9c0c0897317a1075e7d380d10736048c5ee815d287642dc63a8bd520de075c498800117b607044dc933b0c5e01243d68ea71a662f420ebc8c91f4e03441cd815d28762f540eb81e1a6763a9c5e887ad05d1075e068839b17aa0574a1d8fa718ee18bc2fd415d81a20e6c5ea801507da04dc8378fa718ce0e4c195815d0f0e1e2c96280490512243407a9483112e072c2ee806c82bb3e9c068839b002a0fb41c9906f18ce0cac9b98bd1069e0af200ac0d10736048c5ee815d002a078414181d7216d0d2e01d906e83c3078400a88171f4e03441cd812317ba04dc8378c6720a20d2a0f0cfa70f5e0054068839b1f4e048c5ee87a7216d00560ae80d10736004c09b906f1f4e319c1c983730f0e00540f084a327d1078632481d110a63cf40f080d517b6103c30b401586e61e1c0ae8fa701a20e6c09b906f17a2111c5ed80151a722394337845f10a63cf406a8e7a88bf22ec068839b20de3e9c63392c527d239e45ea80490c961444111401581a20e6c5e887871f4e048c5ee8013026e41bc5618c9b11fa2f2435d86bf0c7e117c4298f3d14ce005406a80b888bf22ec3c380d1073641bc96293e91cf20c7c5ea444786e603441cd812317ba117c5618ac914c6) (ReplayFast.packedGroup 6 0x1b7c2fa809c85ef011462685c318aa306407c804105ee348423f83b509362eaa17bd2631a4105be2f087a9095a03fc44e94e11bb63b62022c041124e01143ff80f902de0c8419687870bc212b444e94e105ee006403b8b24865b2dfc2c58ef08643010402287ff124e14720eec2a30ffe17120b7c7ff15561e74196816f0c5e23d20b7c1dd01f635ca022c01301f20104431807b0b863cc41f088cd02de2bac6048c13181e30445fa85e50f160c845e5849728263f5453589bd13ba29dc73587d7210e039442c83510c6a25644ea8b99008a1e345d9820304e10c8603d8c09064218bc31a84ff17310c866088c0f124e34841c985e10c8223d427f869f15360e2459c416f8b8603e4020807b06420dd420391d502de18d42c6878b11b62e822c6c8db1745101e9fe858b16fd0c8646685c301f20104493807b080e0c848ea83bb0dca178432088f50d3e2a6c1c4c71f243e23c428b4321937218bc31a88f509fe2e845d18b970bc20d7421e8a9b0d761b4c5d2882924f62dfc8c0850107262ce4113862907121ebc19085bd113513fe6e483bd156910a63e88ba0880f307c610878b159a2dfc5da83b509362e6a1f0c597008105be460882102dd0dd660f8c2108522f3207dc393079a3ed490180fb22a10b766e18bb4852320b42af40f9919203e20b8cd05194a052450d8d572ab60c146b6837708e208c43b587690ece2cd41ba41499a0a3294aad84510fcd03e6009804100f6233485385c30b2e03e460c8c2917e6316c6038c550742179419d89490e5227444558bc516a617f44ee89f90462051439a82a317ba0fbc72382dd1c562abc1f0905b052205c44c3414580f630a40208927189a348431786350bc21ebc5d589990092142c00b853f09fe33442d740f98082170c2cb88cd214e004c03d84070b1a03e45f18bed17d61794394891b158a283c5bf8ecf0f260a8c5d740f981f20104203858d0ffe170c2cb88cd214e004c49386e900f6171c7678b7f0f0e05142f2814913c2286c5629005141e1d943ac903f17fd052640b84ac828b2bbc6118bf718422f348ec92ad07de41a408689e1158a257c0a28147029208c409b899e8b8f0104203858d0ffe0a8c5bf87870b8b196c36c44078b8623348538041080e2fa45f68beb0f1649ec2808b7f23fe26646394407880e0e8407c44078b863cc446690a7002601ec46580f9286223045bf8e910bca18bc78484068b870bec02045af9ea625a22d6d12b17a5165e49386970d9a3c2a2c6c001054631ca2a2c67913b507761518b4083570e845f9405997fe07ac5ea404180b2056402088cd03ba15147da81aa83bb01040ee805902b204f42a08b39035754640d545418842273440484f927e506ae6089451177904f660a8bc118a20ecca8c404183ba233402c807b094223242c58041035654142c586410a8204f22c5c8770799150664281aa827b4b340098c1117fe2f540b78ef30a560fbc19a8ac501fe0f0c024894d027906ae62f8c15184a06ac2a08bd88a8b06f462f4533809219420eec8c903b914b66398b7e83bb233485380590e6a01ec0ac852d04aa14cc000929300023b3c9668ccf158a2b0c80289f516fe31bc63a8541190a30445f58bff13c2391c1f781dc8a834b346678ac30026305462b8c0318a21ca413185e51fa914b6853852d18e64b346678ac51d3e2864a8c95288a6701640ac807b196a47ec295cb7f118231bc31a93b3190a2e8a0acc6410f3e0562291cc852a5113866428c1087f731e45f7427587261e7c3a38fb51672196c210806904e901664648058879f2ec443b8b96871f0f3443b8fb486231b3431242c98c821e1c63181598a26534202cc07b119a056402c82c88527144c1884159802605641498c49183e2ff45e9829b03d63eec6428ba100763112149c2931c064fa463193f90f2a00eca27429380260a4c3208ef118fa138401d83cc86234f1403b8eac8527004c92641598c8205646078c1f1d222e84149878718c6144c9584293a0522dfc5f483b30dca2eea0acc15918c64fe43ca803b0a4609869d988c082b31ba40ac8c092116304c60a838f17ea0c445628ac3158e3c645408f011cd60f3c63e8a3519a621ac436859705260a442e5826128950c460098a1b226a10d46e48b7f07262ce41c5921f020e2a2a0acc6e902b214ac1fd834510361f342998ac515862b1c78c8a811e0239ac1e78acd146a334c4358311136114ce40d80131de6286c89a84351b922dfc1da8b968a5740a45f78e91159a2e9c3728bc082b3309463e8159076a2e6a291cc15072627dc1da813f174d016660c805908fe0ed41d08bab0dca2fca270d2cd16fe0f340b78343000110a614d8dca87f7308c00989b916fe3f9c4a08f46879f1c8c651438d9c0650aa1aac01307423d020ccc5e509c2431a020c7a1286a010418188a282b32dfc60f8c09159a40a41d58bb517c61b945e640d585362dfa060c1990d9502ae00080e4812b30446428c1480f7231c03d409189f6192c58c407b812203544378013015605645e58c19119a2fd403d84fb012a03020acc0ab1af205620a6c337029905661aa809101aa21bc00980ab001e23244668b2b02b207aca2e81bc82b32f445ec8c7517aa1c3c5eb8bc9175a10f40ac927b1b1e2e4a1aac3d701550b760a38d8a83bf0fbc19a801313be27d48058a2f1c8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e821c6c041056e0052073c06501ce00043458d94859300ec9d940e7808224ac20f883301ce439a032c04100ca0b2446488cd11960f0c1c68c2918be316c6038c550bca1e3c1ff83ab17ba039459f83b109ce2eaa1ffc78f17e64a9c5e283e901550e3616483c3119a004c1c683ab07fe101c63b8058880f31445ec8bc1167e349a1ffc3ab008223042738b2c87570eac1f4c04107c3107c43243c382b20b221d5c0411256107c2b083b904364a8c0e78690871b010416489b911821e1c1c980010cb646e46fa869101ba3dea164c2c91371039e073801487131b34756432d952e52fa032d03327b60194020823928650a1e353897880cb0104495828727b601044958065050f35341434065850e0104495841f10662e0c03242759e5e2f120efccc5187d06664848a2e81b71af41f440cd8776086426c8cef250101064638040814f01ec1d082f680832324020407b97c618c45f34041814e010403d80cd01b6141c3f8811b0a8221bc0b78631181a2ee49388c3a82df2ed46cc8c2081b70334053804101b626e4460878710de166c23f40db919a0334465801301b6029c431804100f606642f281df0d7e19c44dc88c110de05bc6098275096630445628b630f26290c75791a3176505be3c380130e6a0ecc0b7859b177d05be33886bf02dd077e02080a7019a30344dc88c10f0e21bc1d9859b1771066660e8c0913721e1c4608e3910de0ecc6808b9a819b232c06d80a70ffe010403d80cd0a0e05ac169811b07122bbc60e8c091842482c5f1832d033220f4586844115862ed40ef8cb517990e2600986310bca30345f38a5b187611048148ccf0e521e4c5628bb9141e32d4199846a833305ac283811b05a62bbc60e8c0923b230849058be3065a1afc41e90290f2611045628ac315962ed48028e9f1502254c65a846b08660ccc64983ff15d208c42f68b3500e2272c43440cd9196036c05387ff008201ec46680cd1832066461440cda14e1cd4431941b071212c45618ac9145a298c4608f470bca433435f8671019a0dd21c4ceeb09ba43341bac5e51a6a19c4744432d983a302471d8be285a7308c3188c3c83bb1e4c5da41a5967223020cccc43283a2fca053c0db008201ec0538c191852310c6268631246a507473c8bf3034a3152053c01301b6218c020807b05a6232c0538aeb181230346098c0f08e61794743863124961c8c9138c1111822ecc1c9886f03ba34d45628ac3159219f45218a0f145a2a045318603033232f41fa865f0df21bec3a084190a9a17340c48bf514661e4424541dd886a0e1401d93d0814f232c169801301b6218c020807b014e30e460f8c470ce218c4538816f8bca0cb45628ac31592290c5168a630c06033632f86f9099215342b940a78026036c020807b03ba029c61e8fe71d0e29c4627839321fe3d1a053c04100f6036c16988cb03ba3a442f2801310c61c8c0b786710c6229c41d5832d158a2b0c564867d1486283c5168a630c0a066432f86f9014e15342e680cd130a28e2196c6710bca23f4480955b130620b42438a590df6264c5308a5f148628b43028a8d07e905be020807b03ba3a44566816f177200ec5cf41dd983a03e40ee4321987a3e0c61d41dd983e30843c58b7f20520ecc5f181dd1cf103e671c8acd01f10b4e020807b11961afc169816f987230ec3c58c0d1cf22b340b742d391961afc0208c3900f6307460686bb01b60b4c5f38e91159a0c845cf42d387420b4a190ce0917710c7ea0e8be885a73a444608b7f173e18bc3c3831e81b72324020807b01b605141698c09182a3a9c60842d380f6010406d814505a60c841968c6f0f1e1e6ca0e8a7117d62ef4250886e865b01ec02080db028a0b4c4dc8b7f2496141c437944509421502190c07b0082051471c8c2518a22e9c5389271107a21bc2508bc0828b303461f8c3b284240a463b9271028a2f9a169c0db008201ec63189b905a60bde604863118190b4e6318b7f13720ecc0b7924b288a07763f88bb482df133c0a2c7f11771036e020807b01b605146048c0d182a18c492588c10f0e1e6c4378b3b196a2eca0a2c0db008201ec0a2816f1d220774538924b10de1e1c08d8b3a83bb2e7c01d873901e612da0b7cc1d1c722e6c01d8739176a31cc6e04145808201ec61f816f1849036e46680130082003c03d814505a6077474880db249650749fc879523e60a8e7048ba081b7036c61e8c3905462e7a0eec00f028a0774169cc0d182a4bfc60742a380762a0c5dc41dd801e051461f816f8c62230474889f70e722e9a0a2c01318463094604838d183e380c5fb843d15062ed43f889b881f32e6c01d8bb480832324020409da5162ffc5ea87e7199e0b8c93f40459b963082020c0f90082249c03d8045185202743ff81450c6a2cc40b78baa828b01ec0228c29008202743ff88cb0bca23346038c5b1832004c07c814524c604045ee83ef03ba31543948d2713a22abc5e289dd01761eac79e8e4726ba07dc1e1875b09de193402489ae83bb0114020809d119a301c60c814517ba0fbc080926300f630a449387ff1196179407c8aab0f3a3bac0fb84dd1c8e291c4f280c912a22eac3018fc90cde23e41698a92828b0114020809d0546077423f912e813b011403d8c291832004c07c8c4d0b86315417b862f0c6a2eac4668c0709fe498c5ee8145178a) (ReplayFast.packedGroup 6 0x37a0b6c04f00820f8400080150efe01fe3f7804f802a010402d807f187e013c0b6841f037630943188031286505b603f8c4917b24f24020807f00b6013c00a8e0918c61cc4a36404f80fe0054073943300b605b400a807f01ce013c9ed416d802a01fc04fcba7187e40045ec407f808201fc02d809f0ac200c439c8150813f005411793f9013e2c6c0b68ba0813f010400a805b00fe15840fb88c9045e4fe402588cd03e63cc43d8809f050e004c10f81ef0cc9027e00984352af64e645628f190e9626e426e862f013d087e02d822f03e61ec4025804100fe0ee42b0841f002a087c4a7915f059a041c24c808f0a2a0944317924724cd07ce02d807f008208bc9fc801503e6092c104957b261638d42a141f380b608bc025804100fe158451d841f002a087c03582cd0932146c128862f0a0e4bac27681f284a350cc117c05b00fe00541178b1b009e0942117c8c90082005402d807f083e28ec0278857045e0ee404482831be613c4abd85b716890a1e5cb93f117f5013e3d3804e84a331dc622415185fe0944677407f80b60054009804102a20adc03f902d17fa0b0c7048c63137218c43988c1e80ff0adc464815100b60054009804100fe0b0c70492cd0026327c317863106861cc4610407f82a2016c020807f205a2f2459f8c7c80ff1e5415b88c900b605440098e09259a3cc41438c0115ce1f3403f90a111f90ade464815100b600540098c3921562f4481d8bb91c1230ec1a1862f286d0a1e0a8828700b5071607f8e23038a1ff41be4287a05a01020a8c151050e2e845e98fbb183d0a1e00a8151045f141c64f415f97360ec45e64151802a054458d8ba124de2f4a0a8c151086631f20a8c287002a232411787950be2016c0098041013210d4abd846305d239545628ac3158e1aec2da8f191d1a28b45408f01137236d420586372a1a2e941ef84a902a21f347d782df02bd0a1e918805a813301041df863d2a123fdc04c8c8c845f2e7c5e883b118f9016e02d8041006e07060e0805b00024f2c5bf803b18c507ae5388c248383010402d80370382016c000886702162dfc1e18c628383016c0208037000231f202dc05b002a07046248bc101ce489a0e0c05b1ef64fe400a946900b63dec63e406593724fac03288c080b7005402d850703822fbc4bb8ba68383005402d850727d50576aa68bde80cb52c48f9405b802a019458d805b000231f4073cba70c6e30fa032c01511822d344dc405b8082224404440598f4e2692028c4ed22d6186a00ac01300820194317801518be014446488cd2066232c62d8c290bca18d45d581d1116e046c0808c55150a1e3c39489c1201e140453b8e230c4a1dbc5f986d3045e2f141e585d080a3005462f8065008231340288c290c6a2eac45b8bdd00b240b479081010092232402d8bc480b3232400a80650c5e01446148635175601645e28041116e2f745f98333189a317c02dcc5b0f9a449a02cc0410382016c15b4051802a313462f80650c5e3fcc4668051178a01641628bdd0202292c0734059802a01445e28041125623346038ff3189a317c032862f17e60cec1d1805903a20e345ee80e7951e080c53a8a7280b300545f98051178a01047f986a71192317c032862f0c2e184c44884dd12e648447b08a6b19c231b462a828707e633da028c041002a3fcc35388c918be31343ca80650c5e004c0ae86170c260ffc44884dd12e648447b08a6b07e61e5c6708cf70a023b0462a401580ca18bc02080e7119a40cc00a83ab00a2056402c808187822ad4839405980264ecc2198c8500b10146040801581ce40cc02088cb125623344648013002a0e6c0e8838d1d9e056442881eb25522f1c2f28050871b0e34020439b802a039c8198f7b07350056032862f01ce40cc020892b07d2103c0e883cb002a1c7c38c85b10ba10056020921711e20052207c0e707d20004819839b82b214aa073c0e7008224ac040839b03a20f0407f8ddb2af6229a1cdc06501ce103c04084730d5a11fc466839a88ff010451d83b921ce456c967894e88e7103c073808108e611fc219852a88ff01044958a3b0ac20ee425589e3297e073c967447380ca103c873439b8866004c954953f0c6a07ac5c9408180ca18bc2398041077e24ac1cd87150d560204876957a88e701047098076873701041df85d50bb60e6a207c0e70082103c23983c1069511ce9fc82c516fe10ce99989b4881f0194073862f008223d455084079c2600621cdd57b0101057635380411256074415b815d12e50b1635380410ac20ee44f18f7f05aa01e2073c8c901ce318c20c82c501ce318c020892b080e0b9a1c6c3c709550b9e7bd8d94858b039c6318419058a039c032862f0082004c20f88cd078a0e34173874f15c10b9e020841f259a3cc463189e306ca1f2c7b0836322b64b3c0fb905725d6189c28086bb1c422b1478c8e8d0e920e6a162c0e7259a318c00988cd058a21440f5840f00023b3c96b8059178e0b9c5d6440f8d4e0c4c78642c580ca18bc0738c63058a0ffe353804113c60e1c04440e79192039c9fc806507fe103c20cc0011b29103e020892b21ce101e1e381d109550ffe07380650c5e004c3538711119a184c05d84dd050e00041ff953f03d64fb21ffc00127f231245f78c5717822f6439182030e96341c20742878d4e0c4c14343c38076)) (q (ReplayFast.packedGroup 6 0xe8c6938c551556084c0754099805e010401980250102010400a8929083e1ffc47c8db10f0e4da452093d3145500be0208033004a020446688c91196007c0178bbb17722f145df8baf176a2ec435f87230bca2d0a017c02f07463cbc0cf4081806e141a017cbe717d24bdc5f14025802a00946bc8015004a1ffc46688c90066007c017850700f611ac169942f118e046c0b580df17722c3461d402f919a007c04088c7032200bc00a8025119a00cc76788cb0002007c06f8aab03ee30a4184811b175500be00a80251192010449487ff119a00cc76788cb0002007c5dc8be717a2307461e8bfb1a4e30ec3ce8b3d1dd6310c26e802f13d61c0c1138cf0805f179468489df0be6411c303860320ca1512012c033003e048446388cd004a18bc0ff807f0c6e00bc62692c917f900be00a88cd1d9e231c000801f01322fcc5e28f651fe6301c101872312e23ad462a89bf13d629dc04d87e1005e43f441584490fed0266964809883ff00cc00a8121119a2324463801f03832ee45f38c43187a2fec5868971187500960198001118e00940cfcd731899009600088c7003e009413a41218242232a0b6d1d5118504860198001003e04840b6863105ba307a0b6c121118e00cc000801f03223d940b64191806600920b6ceb3185104860198001003e30e45dc8be717a230741999071023f179410187990e461804072406980820ee42b0841f1252007c10484bb06523b4a019c015006601041dc80ab0ac2107c494801f00d21ffc47c85bb02a238cc58e40ab8082107c4948b831efe2442034c041002a00cc49483b90ac228ec20f801f01560544025807d020e2b04a6d92cf042239d40348427025e23e437f888d123a14e2055c0410772158400f85670dfe0cb2040c12300fd00ce466801f118e01fc0558015006635e446388cd003e020406f40ab81562f4206fcb3f01be2f1462a816b1a4d037e9648bb1285e0afc5ff40ab802a00cc6bc8041003e2ee459f80811876013c6934081808224a400f8b1d155611940838f63043a09a471980671eba366a019c8cd118e007c03f88c7003e010459f8033189a310c5e28f2f0c5e18dc0408baa8067007c4638033003e2cfc9648bfd0133370c5d8407f85862f22027c62f0a0e115464380ff078227a4839403385862fea012c0011ae5007e0098041002a24a4463804f003e1ffc464807f0156009400a804f003e1eac3ff804112520cac58f9209109e047c019407f808224a43d588c90ffe2c7c18c80de809f0104494841f078a2dac6d388e9033e2a7c47c8363042a2b8401894da803f005400f80411252048200fc041002a007c494832b0132013c03f80011072417a04cc0990f5e55ec5378e54803f00540208929003e048614580ab838a0d1a00fc04f00fe231c283801f17ba31345d580ef18a9007e00f88ca804b010419587af1252337c534803d2b1e23e4a7083032819007e00a88c900820cac3d7892919be29a4027850700fe504403f8f31009e0054020832b1252179400f83bf119a130c0c881b1086a009435f86711dce34d2012cc3917a249b45cf8cc307621d1200fc5e51e62095400080ab0b5a009461c8ba1275e007a012c78b18762fac0128ba281df0ec469040df80820cac494880b2b1e3d6418185df14d237ac4b9409f83921194260407f802a1e94020832b1252144c66f8a690066482444d93c52b3900ce35190851b3500960648333142222ac71e8951131e346434186870c0e0e641028033004a03bc090405b94e230e2027c0150a960102023c461097d007e2f286711c7900564638015003e317c02d816b008e50545e24047809e01041f0804680b7013c0238015003e317c212807f115e2eac1f48bc50f36399a027c047002a007c6218c5f189a1e5402d94710082107c62181bb27e22eaa023c047003e317c5ee8b3f18d1011e00f8c5f008200546218047009e4dd462a8b2b1d4e30a2027c01f0002005462f946518d22cac023c01f002a310c62f8c4d0f2a51c402381c1003e31345ee804120761cc45e24047803e2f7400a81fe803f0104027809f008e037c2be8a3b0ac2108410980d309e6007a06fc09f008e00dc020407f80820f1c20f8e76808f011c00a8013119a01fc1618bc9176250bc7cd407f813e01fc0e2804080ff011c00a800100fe05b2048d07d0df21bec52b80550b5501fe000804700fe024403f80de82db07ac61f4091918218c46e08bb480ff011c04f800100fe00ec5bf8a7118dd01fe000809f002a00ec0ef4047802a027c03f809100260104161804701e72cfc67e40918002011e04f804f07ae024427d804681bf00540799240813f037c5d3804f008205b404f857d17820edc1dc8015187e29c46128f7f112215ba04fc015013e037e465816d0082037c10f8a3b009e02ec2be80150a0e004c464822f0d7e09446d888fd0f362b145da8a432319094640d93ad28ea2efa117cb9f183a2bf45dc421f802a037c283821f009e05b400a80df0a0e01049ba822f1b6231dca858c74845f2e7c5e88b291875087e21988c083e72e7c5e88ed71839037e0b6804f002a010406f857d1a9a232c475853083df55ec58440df809e005403f804b086613ec31e8dd101bd05b600a816d1ef61dfc0b68f7b009e00540f78d4d084a1aa447590d1118907be0b6804b009e005427d863d2582) (ReplayFast.packedGroup 6 0x1040f681c1189a36540ffcfbb07864fe20f6c00104722cfa0e0c16d0082230463e8c5f059208945e0419f802a1c320b6cbdd002a01045ec8bd302da000464f863517260714249416d97a6047e020853a81a308e405580d0808b2e7c8168bfa80830104022886f0002047c5e68c1f167e08e40cc8528823f0104022886f0002047c59f816d033326ec283416d808a01044378001023e2cfc11c83b1038a50245d1411f97a218c43be80010e7248c42194045808205b460f88c1023e01120b6c04100b601040b688c1032318c4443416d808205ae460811fa386141a08bc5ff0bee445c71640df865622c449683bf013e0a141208b8b00ee43b2065d18701570cac1e582c6813324b48c387cb04463b24366866f1e15011e204868f01964152020c041183e0bec610878b16fe2f3404c815e8083005400982fb008212944678f31008e312c021822300c3048c19a88d317f9011e17d8041119e3cc425285e50246004c023867b008601848ea878b04b63044764914f066618d42c68bea80c3005402088cf008e010c252867b0bc20bec79885e51242048c0098ed700c218bc36a88d31e161c745918aa700664d4490081c708ee1bac28b8018806700cc5cb406182463b5c8a7806101320392030cb9904b610cc0724047802a178402084a51242233c091801305f6314c62c878b008e1b5432088d31e161c74602817d066a3b5c359811f1752163c5e18049132d011e00a8123109a096c59f4041802a011c6258c4d05f6311457d80410bc202ac3c391d50c82037c31a8ba10092266429f850b19a24094607811713d6236c5f48061024317dc02e4117802a312c69c8005003e03be46b8bfc81bf0bec0208047188a502404c88c0815726e431a81171741011e020801305f61784023810b0c9a026406f80ab0f0e47543c58799009226642c68c5515fe03bc29f850b17d6401426e8cd1118240946088ddd072a1d0c39d85f7069902ae02080ab008d045e04c8d9481df193408585e1177a1ebc02489990b1a14fc2858beb19a223bc8128c1081bf0054629878b01572dfc04cc29b167e01a6900899902d22584aab404780820bec02380010156365462a95551755011e0348641008e0264055c78b284902662f080131b2a0e4c1e68433076224b48c3832b116216343e588170e420ae45618ccf11fa10d435d84bb12b64c7a023c015008e2ea204bc6410bc23c2c38f8eed00ed011e00a8635008d01a662a8bab0f163b5a023c0ef18a501065ee82fb0b5a10642d68bdd008203ac1c78d9480832e4c31a877c80670fdc8f29304805f549c5d040258822011a00fc015181e312c0218c96802b004c00a801f004a01043ff826c803f00940198041003e00547348069005e307c5d0863517760edc04b80e480d3010420f86a71be24b9c178402f8082009401980151cd2007c04b80691ef600bc5da8e99172101a6020809900d2202c4f1402f804a00cc00a8041119a39a40558bf7005e2e5a055c0250066005402088c91cd2231c05580991e5e439c06f8c230c6a2e9206fc0df0c6a2eac5ca8b0d1745037e6148be3161a3082055c0250066005402089e3153e073c797862f1c6101a6020841f00d22c3c23180770d19026635680411cd2007c0348a3b07722c3cabd92cf22b64b1c529884122bd025e3c3918923a900ce019801500820094353809700821a9c973892b11f2108c03c4097856a2a7a019c0151192232c00f80330132025c4638bc4813300cc4638c4c812f00cc04b8099088e0ccc00f8b3f023e02aa04cc01f012e2cfc0558099088d02ae4638c2881331e6407286350132233406f4099918e2eaa04bc12317b900ce02080251256007c47d803306da000404b8bbb177e2eb45da8723066617942f080ab17220744812864d0132485c3568ae114a62a7c194947d10c2145c25f40ab8c6a03243a24097806602ac5e98c47183e025c4668bfc812f00945868c45012e02663268098812f009400f804b17423b5c3c385e1012d02ae019879906da007c92040998082074449590250bc21e8c57a8ae1101615fa019c025003e010401981d1013202ac5d74099804a010401981d1013202ac5f44099919a0094020803303a202640558bec81330094020803303a2037c1c9809881bf009402081d101be045c0558be2822f047c76780eb878209ba06fc04103a22f1c055c3c1013326ac8124033803e10cc0198bbb177e2eb45da8b910e46179431a80c90e8a2334a6f4033803e10cc0198c47184600bc5d24033919a007c219803317362e4c5d08b97066a047a019c025119a007c2198033183e18d4481816c8067007c219804b10c6009402084830f323cbc317863512062bbc5e68bf7262e308419a80330bda17ac04c8a6b14e625ac4e28d19166a41941ab89d7022e09c204cc3350e461d2c3a484dd0faa00842718501142a21642658a7d052a08ac0f6403397ee0cd461087230332274453b8a6b10b21d2c28084dd004100be3cc9214804b2324012802f008200cc6a68929002900ce0178041004a107c019801f002a231c46680ab17060e4c0e080990137357c5c840999182370c58d402f918e009400a88cd008223244658033003e020401787ff01322ee45e28bbf175e2ed45d886bf0bca0cec2258b6306ea245c5de409980820054012802f0066020400f809917e6))) (q (q (ReplayFast.packedGroup 6 0x4542b540a1802a008c5e98c4b000a03ba049c015023a00f449680231896313402a8c4517a62bec009801d0c76024c94d8f31188e36543c391d5230e032c2f0850302c62b0c48d8f83086a1aec0089091294e3d2c88982cb07d602843134163808634e45408fe3123e35143de867f06ce153c32a814d145d024e01e8055003a024c04b91d4823b00f400e892d02d900f600a80231896313402a8bd3187204746079259007a19d47168b7f1a72058c8ea403d802a008c625811d24b201545e98c4d007a47540b18d390e7e007a0b1c015181e30e46258ac31ae62c6c9448be9263a110479f411d8046313402a801d01261e1c8ea807301572c6c6b940738c7a0cac0394093804600f66ca8c4c8047005402a8013003a17c4011811d094a048c6e58c5318762bfc33a8c7d18a2233c798891f00862adc55e8b132076500c80289531746134c423890b17d60ccc76485ed0bd600f46088401012608b46ee847b02c607f43c1403d924602ac01e411d80aa4fec00a802300aa04746e58c5318762f5462a8c1108022dfc8ea8183158620e49448beb26123cfc6dc4183802a314c69c80051c5a2ffc33a8884823b372c08e41698bd619d42a98662827f19d40c9411d8046015400e8c551b2a1e1c8ea832b0c7a20e4039c1c5079605a408e804901ea08ec4e14041802a0cd44698c048047007402a802327f62484a0188c10c5e2dfc3c385e12a7a0aa4a53871d064e37f400c819d1a59008e02a93fb1b9601cc09f8055003a2f5462a8c110306281c460862f0bc2008c34986cd0e2e06c42b588852515008e02a8073027e31540c180131822281c5ea84011586148446088630082095400e80230f66235c04e40238c5e100437485f10086313c0118c96830701545ea8c11080234e47378c4f000a235c5ff407380e6010404b801c814b18ec70980a480e7372c496801d02da01546278c5517aa2bfc00e863b00820cac496813f002617c403989eb15862dfc3c38f7d230e032c40b8ba311fa333c35d86c9086a4244a53866f12b60ab479283bf156e2ae45f5900514da0ccc2288ccd1fb2220a039cf31125a1ba40098d3915020d2448f87870cde3df43f2881710c2333416d8655008634e45408005098e28bc376891f1fc60ce433f807282db1a4c3669090827f005402a92da812f24b404b91eb230d047e4968fc1112622542ec803280e70c6c03889c728d5010602a9402806b191c3d185e1008200d48c282d705a2226c90481c908e9015602a8073023e30e40918b7f1182400458d83c3238644349e5407398fa01ca06ac3351a3501ce03980d5023f01542d1801c821f20fc4918fbc81ef00546e18bc2814b01dc31240579a0a11040098db9199e355c0cb855e80a7005460b8b0b0026301496f833507de098c77989831aae029493f8521091e0b8c2d489d3062e014c02b8ae9217e0f9206cc44105f901ce039870481ab01cc08f88c080e725c400e4055803a2dfc3c380731349008e0118ab71e32401407b40238026325c5588d052ab6100455b900501b22af44a98ab914da1c8c068899b13a6035417080550a8e070c66687c3022a20bc416810f00460c5c14b8266823f00ec07340f7855a08141fe918520ee02ec1ac874c81ab274c524831b05c206e431c40d18026556c44787912acd018640b90b2806b24b43d180410bc215fc8c2400397a631f40308003006a2f2c1c48bd11c721b1201acbd901a223041c4840a800700545ec806101aa2f1c5ee8bd315be2f6c00e80f71796047c09f8ac515863a7c69c8a811442000c55289cf2252238400a8bdb0d022b7c33f83671d762f445eb90b9006a205c14940358f7e1ef4878854f006a2c0209fcbcb178e2f74aa58db8823f00545ed9129008503de03087a5003a0344460862f081622c4a7594d319ee3c4c9044025839e0092030c06117a503565e98c7d17b203545e58b3117a238e469e40d597a608e4030cdc3175901063d18647204a4bd402592090a223df4019c32300310076020801d00662f3460f8c252176302481d8bb5288631f428381c5000100ce020803318c60074030924b18710186020803318c6007403080d510de000459f924b038a07ca02dc01518c65202019c033003a03dc5e9805b00022cfc1d882a281ef010400e806101ee07b443740f78082007406acc7d14e230fa004c0c9001101865e892ff17b1007600a8041003a2f3460f8c27184a380c85d8c0900c23084738903b176a08cc5fb80050629018600e8033983e2f340208c25217630240f68c7c803b010400e803317a60a6c9fd81ff16fd00ce020801d0066318c03080d50245018600a8c6301aa3be2019c041003a00cc14d80d527f200ec3ca82608067007408f839300020f3409f8fb4803b0054009804102da129400e8c4b0066233c0308f31249e088a019c123038201ca00ec01502da12942f289250246004c0208203033e0e4c0008b3f0762233c46984671e62493c00e867b00660744aa18957097a0c9415495730862060c42d401d802a067c000816d02462cfc1c984671fee24941d88ba903a252a402480f70c9a12f467a817f0039080e0b68123033e07061c98001228e2cfa0cfc16d11a6233c25285e50246004c020819f0cf631f412482ab156105b602081c118c62dfc00a8041038205b40008b3f076207149d041c182da) (ReplayFast.packedGroup 6 0x1ee406a40b1800a2b0ca6c80b108e1032e0858635019502c6518898907ee0cd482d863901622b94396813683c31ea46d640eb800a2b0c00f81e503c2548490080eb0d763b0a0f0c6410f2607841ac838901be0d345da438996aa2f8a1acc0eb04de0f2c5d74069803e0794034835786ae0e32034c1e517ee2ffc6ca8fbb0f262e5c0348bb085eb011400f81e50bc2014c32082f706b22f740c18bc9179a2f2c7ff867b087a3b8417a81b486b3007c02282f70c820794029835924ea007c0f2838d066a0e247ff95211b2a2304065867b0c6a2b945cc876325f9032e0028a07066a30245778b9b087a032a1c6cbf7172e18d430a4359803e011417b81e500a60d6462a80ef180e04046148fff000a2b945bf89eb0eca1e4c65b8bc511b62fca1acc01f008a0bdc320805306ae0d641c4c33503ca1ea42f0814d0326080c0b683ef0bca0dd493f848f060e06c438b86bb16c607043f68fc104150dd65048a05141e34145bf87631de50d660228053003e0bdc1ab833503ca3ffc0028ac31b2a0d6435d898311fa3044604876315c90d6617b86410bc21c5c0d89049000a281c853848f182207845f04357803e07940118bff15ce2fdc5fa85e516fe02a43c98bdf11b62ec217bc6410bc224b47188715039e01dc407832315290bd635d951a80a701141c4805282432c0c0908bec85130d5c8794053910a014a10bcf6d1769014e1448045003e014c62a80ef17ba301c00289eb0bc21ea41649275183249c43268bc50d9a427c024884b17e634cc0368f41042e0c9c113940680a7218c17a82f70306014c185c255045d0bde17a828905ee2f345ea830b17950d5e4af83498cde546a185c04506160d0e9388bac8617007c32085e10d9a3a445c98253109613e44ff42f785ea3ffc02286cd05121ba439f82f716fe0c940028357140e2b0c6278bbd18224a2c185834285ef1cfc17a8fff008a19042f086cd05121ba400f8b7f05ee00145618c8b0692236c188850f0a164ad44ff85630d3219b481a87168693001456189eb066a429c1a48beb1aae1144aaf86ca85ef190436682f686af07843c98baf176a2aa41a6cfbb17210d260028ac3140e0784a6c8be10687148447342f78bc22fdc7dd92b5172e212c4ff42f5808a007c164c92d0d9a3c2c1648699101d0b2649686cd1e162a5419486948513011413dc1e5003d05e6407817922dd047e3f6811e808b004c02241a184f6557c3c888a508ad05ae00f828907ae007a022c045034205aa144c8c10236141a0d0c01f07ae01120b7cc0924e22ed2022c04502de30ec6cc8bb882df0c640228a7102dd011618c9465063201140d08c3b17a223046068af7023a30743f88be70243048405441a186320114047c8c10c620bdc3f88bcd02da2bbc610840117c6110455682f50ece2dfa022c319034208cc1e9832b003e1eac5388bd111823eec283808f008a117407a408f84660f4c19587ab0c6a141c02283cb01ea0a242f1808f059217740a041a18632068461d8bd1023a2fec5bf88c103c206645f341a1863206849578343068f29c40b6434394e230845bf88c103c206645f1433998aa3064196d27117890c965fa8bff24e22ec218cc967003d0c1631f8304862f007c184c7ab0a910c1658b93808607354c63580bb0cde415217ec92108ce11a442285a6814b029422d82e30a2a0042178c6c912010ba637687f31fca0d42172c2e30022175c28141e1800a27ac0f087670e050b8e2b28e13200500fe4598a61158a0cc4177803f093e448c37e4015802a2c8a0bbc01502ed0b7e00a86e685bb005432742d7802a1aca168c0150e250b2e00a93e48593005442142c7802a20da162c0151dd10afe00a861e857300545a3404d802a0132159c01505650ade00a82e4856b005435c42ab802a4e82151c01527c50a5e00a93bc8527005425a428b802a4afa143c01511a909d600a949684e30054840426d802a3d0a134c015279d099e00a939284c7005477c4261802a46ba128c0151ce1092600a8a00845f005494a422d802a496a115c01524c1089600a9104843f00544d9421d802a493a102c0152539080e00a92de83ff00546f441fd802a45920f9c0151db507b600a91088383005462c41b9802a24ba0cfc0151265065e00a8bf08327005460b4183802a2f6a0b9c015175105b600a8c2682c7005462e414d802a314a08ec015188103be00a8c6081db005421740a1802a2052049c015189500f600a8bc280470054602401f80aa008c622801f190a312200fc01500aa008c5e98c4b0026007400f88cf008600f46078c9711822adc74f8093124234b42f088d3091203b45fe8e7d17d1024e00a84a5119e2f4c6258043181e325c55b801d27fa3a7c8028c4518722c6c33a928911a6207201ec01500aa007c4678f31004631145e98c4b002600744698bfd000a27ac53b803d0daa18ec696862501da140404988170b3a1db2049c919122610d46508be8807b30e4800940317421ebc039401f802a008c625809324b2303c01e86e9189a01546228bd315f6004c050929b1e62311c021801f15722ac455e8a6d1a0a254c3de83051f0614842d084710d96153c32c814d13a1028600e80230126303c01e86e9189a01546228bd3002617c40508a0715862304182873f153a292431c88d7002a303c6258afb17fa4b8419a80cb82e6)) (q (ReplayFast.packedGroup 6 0x1c618c8071004e23ec0918e011246233c252801f226201d40b681c1023a05342f286710c621ca469393251c7a00f426e81730f560cac1e587571bfa20040a0407586321dfc01388cf0246234c18c809900e223ec700801f00ea553c07e80eb17ce2ee41d680f481fb30845388c3a81eb001453b89eb0e5203ac5dc91b50f260dec688877081d729c4065c1dd16fd026661e8a71184501d649187ab06560f2c4fe8127101e072c03a80f480e30c6401380631246119c03486ea80c7013c46040538a163fc2013c013004d01163d988f2804f011401380530dae3ab2029c3d9003d011e6e688fc804f014c022801f004e018c62a85e10f5207946148b7f2a4e1e4c5d580471789018e0138045003e07940318bd510f6547a031c045003e07943d485e1004e02640298063030608bc0b680471f7605ca031c045003e07943d485e1004e0264031805301962f2c038887b02320f440804071979a011c03840cb808a007c0f287a90bc2009c04c806300a603ac07e887b07a2032c080c10708de0e2a07ec64103ca1ea42f0804711ea365407e85e52a4e2b5c0548b9481fb10045cd8aef17c62ab42208767021a333a023c6410dae071c07e80490e2e005402340eb8c821b5c60495271732071c07e8717002a011c02480c79b322eca023cd331d5604e2013c09900c6009c62a80ef17ba30640298045003e079461495532a4e2dfc8a78ab717561e4c8028bc511ae236c62d8bf3050e1ca41998116804f02640138bd517960d0c022801f03ca009c5e6809917962f5403188d7253e2f5c02380719d222e4a023c72900a6011400f81e5179a17940c1867b17962b7c2f088db1332094c5e394f10a021374727934521e6059c6df8ac5067e0cf420188250a1201c44ba4027808a190400f81e50f52178404c806300a6009ca8f804707a2012c29e850f0a160064063822f008a007c0f280cb8196549c6ca80d58f262e42065cc0915de2b3a063c94b129d011e0f28047032605b47488172808f235c12a8641008e19ec2f2952717322e9456b84012aa620a40548ab7156243cc8028e8d1a0a110c22280c6808f235c0f28c091736308c200804717c611040868e4e808f07943208c09118210045cd88d7184606cc577825507a6218c1b6804705b62b448028e8d0752031c5618acb1a7228b44a98fe31c5a325c6a2867f0fb2220c1bf899108ae27640a586c705c2199c08a9178818f13447c184710d7626dc312850103ce2a8a023c6410f52178400c80771536143c48a88ad09de21d40ab85c0804f0114320801f03ca1ea404c806300a6009c0238aff029a30846088bbd0cf61794aa9887115622fac50680ff1bb600642368629072241242858301048e0bcc35d820b0cc2203c0a186f6808f007c02280530132009c117801f008a014c04c80270c820794031816f0bca36543c98bb315b6554c0548ab1175e341482486bb11ae2b52013c10b03ca1ea42f086e904aa236c4cc85010a1e006416d80c7004e313c57f814d184230449848beb0cf6100415d833300ba06d48798e9f0186062c1484027804e05b414b81970382179448d833316f5009e46080cb0cf6011c0138ae31f122baa023c5e5008e554c09080a9156e2ac43948e8d141e3414551833709a2556c11a40478bca304c5f087290666011c50788ab04462b144f881a10fb1032e6048aef17c618e40548aad149217b42f582310995031e3f682b0801334240048b0481631b5c0e4892d0c761f8c38c940b29550276693803c8133011400f806300a6009603487a9125a0bdc04c8025009609bc04e91e1094e4ce2012c2f70c8207943d485e1125a14f4699850f05ae00641918024813b24b490081d1025601da04cc2f70c82079449684af065622c416b81cf28fa0092031c06300a6011400f8099013a31540778bdd020230647ff88c124e218bc5e281e5185249d433d81c701fa01243bc9054813b02740c18099029a018c022801f03ca05b47dd81730dae19040e380fd16fe1e4c01e8aa9009211e409c8ab3035d027606a809900a601147ff809d179610f400f85e10f5207945e6867b1e224bf455e8817217a254c3f691490919027606a809900c6061c02980451ae63ffc374801f10c6079406580b1000a2b0c50383351ffe3084608928b013a19ec5728ef30f72031a058c005158635cc19a94d909a20e9c52686390cf63c4482a8ab71576009c05840d58132014c0228bc9003e07941ab409980c60114034c1c9125a178436b8f1a80c7011400f81e505ea19bc029806918aa03bc5ee8c07020230a41fb806315ca07dc39481e118b501a60228641003e07943d482f500a601a40c1814d004605b419a85e50132064c10183ef06ea123c2468fbb03620c1c0b98b7f0f2600f44cc80490a1e142c699801905ae0604299823b041e501a04cc1e502da179419a814d0f52047c11581c1201e2b0c5bf8fbb19361e4c1ac817280d3011400f81e505ea19bc029806917aa2f245e685e501322f2c97d8b7f25fa2adc3c98763141e2eb47488ecf11b62e4a04cc01f03ca2f342f287a9125a047c5eb87291b2a1e4c5d684af0656461c04c82d722263b3c0e78ee280d3007c0f286e900d20cd46b9800507ee3adc031905515862dfc55b8ab1157607dc01489f301d6078464586c901961b1c0588c21189e30449458ae525fa) (ReplayFast.packedGroup 6 0x14147409180122ef45e08bb91d4e2ed202ac3d5003d007614e83ea8023113c1784005800a01541c9800100221ce42194011800a00449ba801d00df52440f74055800a01540ac8011800a0244008800116a20152008c01108ce01bc0029197167e076402a4091800a02fc0008090817f1ce4002407b9b3e2bba008c01300f60b0c0088001167e33f421940918236015203dc005002248c4000401182d60016004800502c605340c18011165205ca015c64101921892008c009000a058c0c18011167e148a008c009000a058c0a680110056139c03d402b800a007403d81830056007a008c00119090016002807b017e00045ea8b3f0762160c5d14005800a024403d81850012098c3c780bf000226e4008843301bf03fc6ed957b20e5004643b8b930c6a2cac5e64005817e001459f80910f1e02fc000845b00f60b8c00886d30a2a49a2002c0bf0122000403d8005167e160c1d8878f05a20c545d5400581be02fc1d883af0122000403d881f0f1e0db400983cf000a29dc56189b916b65364268862f0d761b24312850101e503ee3668aa881bf037c05f40f38ee61db40f4823481bf2cfc000807b00121b345548b2d0c5e032418840bf8122148c00f809100f6321459580bf2a4102460048c5117b202440048bd900f603cc00083b1174e139c00480df27b503ce46080df80122f64628809100122f6403d80df00020ec45d384e70056007206fc07b003e2cac004807f017f0f2c0e887ad03f2075a03fcb2b276501ee004807f00f6053416282a280f7037c05f807f01be41bc03d40df80fe03cc03780df01e601ec233807f00120044596862f0192447c7ca407b81e601bc03f950d190a007c004807b187d03ce03f800901e62f54205952481e703cc03f80dfaa1a10cc06f40f380120adc03f80f307622e9c9cd8ba318ee2cac28340f381e601fc642950c81e701fc0048c3f20022e9a048cb3f2a3101fe03f8091017f3e9c05f95291f4e037e0049518817f3e9c04bc0092a2d024621b807f00260b0c079902d00120adc03f81bd190a1ad203dc8c10c6201ea03fc1c5000200240ef80011182007c004863100f62cac13e407b96563092038c0092a4501460a68027990a058a004c02700a2000407d800880a3009c0048001047207c42194009804e0024091829b00a20024091802700020bf459f4051804e21bc02880270012048c59f802700020e4c491846711a60cac40384c103fe05ec4ff4051804e21bc01380010012234c0918b3f12460cac40381ff094a0e4c23384c102f60b7400e807100a20042038c7af12dd0026004802700020e4c020826f086601c40138393000209bc219801d0c76178404b91870192037c094859105aa0282038c5e10c82461c06480df0eaa04a2020c29b10f100ae0008b3f143a0a6a004c013004e00041b6886f090601c439a807f086601040048adf17ba060c5e88bd51726102c16386bf0aea290c184815f0e7a1794582865f0c06044c05f856d099200ac37d84e50e5a297450a8103027d0026020802710de01fc03884830026218c1d88bab173e05cc56b86bf0cea0244283815f0012297c56186fb05de01ea020c07100fe004c013800110de10cc4428393065604540648041020e04140298559080d045611e951c808301042da862c8193142c287957b002102460138309086501fe013886f0002004c8168091137601fa048c027000221bc4dd8b3e80f7448c0484071803a01c4064807b004e0074038886f0002004c1c983b117422eac5cf8ba30d7e1e2c08a91db044e3c3c46b8ba4822b0ec40b98b9f175610cc437800106be0b447fd8ac3086a39e4a7680110c5e2e9428584ed0ab633b431281070d6d01ee00e807100f603265e98bd117aa3afc5c9407b803a01c4013886f00260ec45d08bab173e2e8c01384330be200043d7807b08b60b9203dc78b0e420ec456b8173266600041b6835f05a20cd453b8ac305d60cc47ed8471093e0e9c51182e9156e283c2f784cd05d901c6013886f00020e4c1a5404190de00043fe8195167e2f22013c013004e01ec0388123003e234c08a81930082008c1f780c9107e1e744688dd7197e089c02f822110f606a40f981731a5a27ac9ac816c8193009c0918071022a064c03d892111a6008c1f78041119e070436a84a5003e0534394811702da17948f28aaf13ba03241a981730f523c2c22c81f7002a0734051411784f601ea08ac02700f601c408a857b004e248436a88c10c5e23d41ae4115804e01ec49088d300e23ffc36a8123094a007c9a88ecf04f61ea478584590cde00540e68d9103ee028a03dc01f004e381403d40cb858a230203dc07b01961dfa075c6751839032e03d8027094a007c18b804b0f5218f420284fb20ea060429f85dd05b902663948ae5019501ee00f807b023a217c1a3407b81d601c40138123003e01ec5f58c3b18220ccc200914f0c5e18c41818c2080f703ac03880270246233c08a80990e5201ec46980268147203c3db407b80f60ccc2528fff0e4a553c57289eb140e41346048c1d036e19d4051905480f72f8403d914e822b217c00f40eb80e203aa086d271007903ae944801f16fe1e1c075810d01f903ae3c38793177203ac086c4fb060901c618c8027003e01c407ac4a50bc20bdc95a8ce9039e0b5a03ac6d51bfe18bc312806906f9)))) (q (q (q (ReplayFast.packedGroup 6 0x44ca3280630226047c0958d950f2604b45da8135177104b6000801f117a1dfa095c063023e044c00f8d950f0e1e4c91f81270002237c5c88bb517662ee434289fa824f12840004113803e22840008063003e044c62a8c43024e2fcc6af92b91756209c5e24127800230642cf832c823f004c5ff8c11251605d461d4113803e3654088c7870a91018e0318c5525220004031801f0ea248f2061c001043210b2054c00107721ea427a40638002007c6ca878700c602a42a48111116e030c00083b92692014e02982de822336540548787003e15240c640a98002018c6ca8787003e1d442a4811f006e012c054864105ee17840888d330a7e044c16b875503024a1a054c0a90001047e0008d950f0e007c3a8854900c600cc46f877e80c700046ca8787003e047c2a48063006e030e46080c30f1e4eca091c12d1781018e00f85490122018a08fc0011b2a1e1c00f82c9023e152405441218f262faa08fc2c90211014e00080df0772190425088f50096253c48e84ef00a6189429b855b0aae1c24385957b14a9046635f8be6822f00041dc80670ade01ac10490731a62041c8c794db04325372089c92d0f5219042f08a95095a14f419188be82231ea4034811e806700043a883b9161e09bc6ef807d166e253c08382df0fda047c7e087532486156c019406780020ee4033841d21ca4d2c1c1410980020ee43a887a911be4d24025894f09de142c02992b50eae14e42ac8fcf111a1262082c00120ea164c29840f380021d441dc8f7f0ade203c03584fd27e6253c42982df0aae156c152957b041103660008bff0f261e3c5d887511805023e31a8b9680e700045fd863710922e5a017c001078a1b347859187146e1a5200fc02f003e03640398c45181e307c6428b7f18921e1c8ea808f1872000460f88c11d2203cc5d0408f863e303a039d2e9000200bc02880d9214e007c9698dcb17d630445bf878718c6475407e86410bc2023c0398d7301e7005c4cc408f8dd230441f886cd011e2ac4502902301e30d2424740d9805e007c06c8c1f0002230431a80371741023e225833b00263414652808f16650366017801f1b962304061c001184218d401b8ba281572ffc5f5844b0676004c6828ca50266023e2288d57011d02a604088c0811f114c365402f8002023c00f80a9183e2dfc8ea86e5005d02a6047801f1b9630845bf8c6323aa549c2c6409798c647547098069151502563e580431f822262048c0010c8223d448e8310811f500c00f808f0fe22302047c01f16fe318c0cc88c080e315742e0405d925a000431d94c711ea0174abd84630da637b493385890d4a08448e7405d80022c3c1dc863b298e0824abb806b070e162458a8076803f500c00f805080af000410a820d230a128a022c00106560f1431d910716d636ac2ef86a5070e0d840e48ded24862e2c142401f800201c400f863b25a60174a638b7f00f20ab40358089238e429c022810918a9011633b805700e631145f48045156e2ac474f8d050e061d9c50d404595f6351c8cc86810cfe0114021407387e2004c3c58beb17460cec460807313d6281c80b8111091d01ce1f88d3913ea351c8cc83e30e6e195c51740718002007c31d94c711ea0eec5bf878718c601e42f08aa1042a140c00c8aed063a021202ec001003e18eca6386930d9a4b745bf8c630bc2015438b8089299a074a00fc0512806007c9698b7f00022dcc0d3878b18aa0fc461d8ba3049a27ea00fc01f00ae2dfc3c38c6300e601740558c4c80bb00043c58c3b174618dc2bb40579822372c60740558d3610aa028c14d1b96024a00fc01f280501060008151072d007e00f800116e61c1a00fc0010c7a0224064800509ee33b431281070d6e16c409493fa801330446078c0d1d7e2e62002c63d1c2603242da862480070d14000c0410012001400180011f6a0dbc1e64003803e010400480050246000c5ec8b7f07ae2f343cd8bad0fd62f2a00fc041000a0a6c00f879f0a2623043179484808301040c2800900a2015402080712442001402b8c67008206140388beb0666014420084a500ba308433d8d9100262b940f19553157a254c55b8e9f200a007c39a86a104ae0d52038c041030a01448e2805100ba01040c2840100ae004c0028c67094a00245838c2517de554c33d952706662adc5bf8f8915ca3a7c061872b0e5a1d9429283771d2a261c21f80f080af01040c2805d000a0a6c04780572a3e01c4291405780ae023e020818500ba001414d800918a23094a938ba72a3201c69a8928880bb0104047818480af01040c291c500a3001402081850536002404a4041801200144d38041012e02a404b809100820014633805100e2007c39a8013238a2bfc6108beb26120ccc477805d1f76401474f80c301b2394c02b8a048153001463384e0812f0244020800518ce01440388013001231445838c15184a2fbc054805d0bee230202ac14d238a058a020c0050082025c291809701220154004800516fe32146378c1110ee02fe7488ba2812f024402a800918a223049d988772a3102460048005011e098c0488b2b1f6902460049523011f001414d808f0a46001414d8096811f001414d809080ab002400280bf028a002415b800510de02fc047805480a3002402840bf80aa001443780919656007a02ac00510de01540048091049e) (ReplayFast.packedGroup 6 0x4fc06c89b8827f1dec039c073285d04ae8fb812a827b241c0004137863618343c888fe804724b4011405180a22382095c001124a04aa099c0010772375c0928b08825b00043ce8b4882570ee42338e59065e3efa08fcd031c3d03ae33d80ea81e31aec8b740d380023724677824b00be034c950400781e2001c28988c116fe18bc8738787256103c600385130c7a3744a4240e580d6022204cd3690001023e00085e10c9a32d41e4804927be14fc2c880a080a30a2c33d9418806b00042f087a30c9a0f240248999113e1444286803501a625fa01ad209046e0062013d0f50001008e0008035010e461a003c001000e008c047802701ca51240288099019a511c4608c8501e10266013808f0132148c0118d9918a103960008051196a008c00380f50a460fea013c0e50046023c0138b7f0f1e31bca938ba281cb0004011808f00a2009c62893b301ca1e1c3c98b49178103f600083b9018f136472c4027800e009c135800081370004492806708be15ba013c0270efe023e1ea805180464fea013c02300a2009c03a951901f901d600080e10c96354a028d403004f00040118cb527f5008e0038075013602fc047814d00a200f43c9809b00ea064c00388cf03821ca401184a526a2065c136839d13de179453d802702d9014604d8075000e014405f409d80020f2449085e10f5e19344cc80492a7a14fc26a93df0552529cab7409b811e053408e809b007a1e4c159809b011e081407a80068137023c08e807500a205cc71c819280a3000465a808f00a101d6047814d000e026c12d803d00ea349a04dc08f000e00040a6809b058a031c3a8809c818f053404d82c51a42024a04dc001086e00da04ccad91721023e003809b013202fc04c8b7f0f0e023c2a4877e81330004003808f01362dfc04c8787196a0794063409996fe026c0478007119e000400384a502ee03d407e8cb500261e4c5d88bb3177e2ebc1f8833b013102fe36a8921017e15ea086c1bf000103d621c8000818f19342f08921094a1b548d28459139205f416b409b811e001c04d81e501e9026e0478b7f0156026c3c98ba31abe30ea04dc001011e1d44055809b177102ae00080a9006d023e0008007119e010c04780ab12422dfc3c391d50bc23cec154810d0f162ffc608919907e22af446089530c5e1c740d8848f018e1a82086c0010bc22484467804317fa303c8cc83f1157a23044a9862f0e3a06c42479283018f126c05fc35d0c8223d2013c0010bc2038449080130626134c14c80272376145a055c00116fe4754055878b187623043188637184213a45d140ab800230e44608631163613a460f408f8002001c4678f3100861294009808f16fe475401889ad01562ffc6108beb0676088a055cb7f23aa001c12d808f0f1630e45388c1e811f001c5bf91d5003e2302031c0011246119c72c8d8704ca041c3058b8a804f1b5431d8cbf1cc6189200fc0010c5e0cac4918089070e1ebc9b74007800e05340138001000e018c0c9801f015605b404782051d2232d40b9408f811e064a055c00700c6064c00f808f06120812047c001029a167c0864007800e4a4c0008007003e023c62888c10a4632d45958112811f000405580078002001c031801f0026023c62a8c0718320fc405f8bf306764ae45e28daf18b61ca45728c29104e2eac1cf81e5188502fe5bf87870f2604f45e2408f90c6001c031801f0026023c85380bf17fe30445f5811f07e20cec0f28c210cf63c4457292fd156227cc0a487b9165d02fe031808f214e001c00f8013017e031c09583f1026636540968ab1140a3c448cc8d4715de2f8c61192ad23161a0419d8ac304864d12099c001018e0fc443180130f6636bc9388baf176a0cec7888171156104ae00f8063011e02fc09582550265031e0008bf517c2302419d85e525724d145d98daf182502fe0008063011e429c00f80bf018e1eec6ca88c10f0e04b43178ab12332351c3e5866f10a6514c4a140c7803e0c2409540bf80c6023c00f8be125720c245d9408f8002018c00f808f023e07946108b7f1ae61e1c31a813d11be2e8a047c00700c6007c00980bf018e04dc0478d9524e21e1c09e9313176a19ec97e413d8b36000209ccddb00bd023e000801f018e2fdc0958219233e1eac588808f1ae504de0008c091b2a1e4c5d98cb52a4e2e62063c001000e007c2cf80c70256135c93881e51771031e000801f0b3e018c7b68bb2817f0004031801f0fda36bc05f80c71b2a49c43c38bb50eb23a440a88b908257018c19240bf8f76007a003c007017e4a4a089cc2101e318d45d140bf800e018c05f8bff18221cfc54440bf8002001c055c063003e321409e8d951dbe32d429540078002018c00f8113025602ac62a8c191852001c5f992b9178a3a4445e8baa800f30a460c80fb000d02ae03180f118222ffc1f880bf214e04ac37486cd01562ac45029023091e230433781b10c5e4162078c063017e429c09581130d9a1cfc6ca8793025a2ac450280631182429c00f86410bc204cc09b83f101e2351a09bc00118122ecc31a88bd173104ce0008bf517ee2ec474888bd172d04b66828ca51436246c93b876726820d545f640bf8256044c031812d1822308407d80be825b04ac031801f002636543c980010e7e1b3432085e109422ecc5d88bbf26260fc421e82888257)) (q (ReplayFast.packedGroup 6 0xfc023808f80021eb45a4404784ce0e94155403f80021284005800518c6092412e82aa806b00043d280c5006a2b740474005815200fc002800718e600ec8fd403f800202a4003803f000a0bec023408d9082174c44b40478002001c054800b000a52d44b880810002001c02f851300c204b41c980d306561e94023890f01d206a4789819d199245f43fa915b117209dc7c24047808e366a030c197074a05ca023c6bb2252144c3d280130086023407486e100c2011a074d2091d0102368948043011a21042eb86dd277e225c6c181ed017603a2069c001047e4b8a054c001015200140038393004e2ce481882ff08fa3d4407f8d3b01a502a600287a30265002601e83b702e5001600380050012429c0548001000e052c8fd8c73072604dc32181490f560864877936916220dac52287cb07da09840e680f1005d0526003813718e647ec0a181490f82001c09b8c7323f6050c1578149a3f631cc00bc00113321ebc00b4143a38e000209bc1370292050a0a5c1930742065a0a4c001000e47ec45e8c728287001c05382af07421ed209bc001000e47ec2748c72815306ac60c4009800a001c00480a902322ce2094cbbd0766304208cc00105fe2dd2054c0010012001400380a903260ed424d81728153001c1c9810d0002001c00280090dca036408c8001000e001400486e501e6036405481291372001c079825506da004c317812f076a2e5c5d08b9b087a0fc4390867b21e623945728ee110622adc1a086bb0d923a3478a82ec825f302431a8b988253000400386e501b226e400086e50c5e23d4188873f151614048fc8947243d04663c5810997420ed460740a9800a00240038393015103ce3788c1881b32e8c1da8c108193000432383e7298e08f41068079064e0a12054c0010c7623d4a63805706c603b41938285047a09044c6409f83260ecc01e4009800a0024027c001000e2ce417f8dc91ea2427a004c001000a001c004814d03260ed40b9804f0fe226e43c58cb50125013e00084e902e5002600280070726027c0868007251200241da804f173d027e000809f000a001c2cf803100120ed45d18bab172e135c5cf409f800a027c3f880070192049c05440c9800a4a2204fc001000a167c04f40a980120ed4214409f800e004c39f8043006200248fc83b517462eac5cb8829193900c63198000800b0014003803102e60edc01e83a5032e0cac1c9809f000200140a68007006205cc1db803d0ea2024c3c582c5137100c60028001006e02a445b80010062475411280010062010401b40c197760edc5d040b5806639e4947403397460e945f5402f80264c3a002c001000e00bc01f802f000a001c1c9805d012200cc00ac00101be012c02e864100d2247401080b5002a163c7e782d7025e382a05ac0010c8201a448e80df009600844968f0b1bda01dcabd90e12aee13ac4a74045978a0edc5d5402f80020014003839300261d4405a802f018252d4022805f012b19ec195892d0bc222c40349187012a205c0238dbf0d7610d44ad8f0a80bf2f8c1d28b9a808b0004195892d0c76531c02b8045050a4a6402f81c90fc60222060c0010c860744aab8b71018206b42408fcf0bbe3a4c528402f800a24b401740c1800228f45b840b5800a001c1c9832b013f24b404f8e13151501ce5cb83a517bd002e0188000800b00040038005007e0004002800b0ea201cc055c577000101ee5f383a5173d01ce0008037000b0004005800707260014039958101e602a46ef894f05be1fb43d48f9e80e7001400581092b0101c65dc83b7173d00160058073000a001a008c5e9000100160008e1301561d4419583930f5e03240e28005002203ac2149437002601c47988043123e2ac46828a0d01b234d406786bf069e088c8ec407180f61f2c0388dbd1f5902ae000900312c901ee2eb883b112d01c600087cb15ba3eb420e8abb14c6036469a86bf086a1bec0d8888a809f2e8c5d58ba11d0e2e6a008c0010c7a02242ee84f70251001600081c501921ebc3a88e13072600142da862d020e00642ca85d7085200440218071102e16e40278ab1123e238c33783ed0cda02d41b2404f9a0a33840278c3b1872310c19082eb0182333a027cd051e62004c0278ab71486036403d80aa81b3315475f8c4c8157000453f8ce11a0a004c7ed8ccf086a11343399509041211c451484c5044e288c2828775189e308472883dd052a179c4e840718002004419588970b8207b42c3855903f64b3c82b404f808623dc48f88e304ea1a140a9868907f23f6c5778136802320ec038400b800201cc003800b002200fe01b8f7a80230004040862f000e00041958393002600dc3d794b5011201542ee84f7070e140c44b90670c32205c337828307da387408c8eca801701cc43180d900161ea405585490a0d002e000800702820e4c09f88bb0026013c58d85071efe2e8c5d58ad7173e2e4439086750d7e00445358ab11276247c47b8cff0fe60c6c1a8836707da3dc401f91cd1d1a07dc4ae800b0e961e0426e8a0f20ce0f6c32e82dd102e0d6a008c6bf0cea1c840098d0519c2283417584d1002234d420d8471069e28944e8800b0f0105061db86371771013e020804e827f0004027884900aa3dfc7e791cf00da0b3424c86dd1ca90366000862f0f5e03240cc80890bba13dc29a407380e6) (ReplayFast.packedGroup 6 0x1ba463987a902160f4c009955b1aae333c40b88d7262624fc3c98c4f01a220bc4cd849f132600dc55e8953061a013c01f8ab0809f056c0b2880f229100fe5068ca50386220c24880ad04be2c0201bc0132ab645dc3ed85a4806b04845d740339aca11049848793175d00ae5da8793184100a60008007196a01bc001801118e601d4a328001002e001c65a807500522ed43c991c3184100a60008017000601bc0038cb5002231cc09a8bb90f26470c61d40178002001c001806f196a14b4008c001256a2c9a003c06f000e0044049809f01ed004600380170232004200fc001077a33bc81880ff020204e2008c00700de4924003800b0022005e8e1806f0fd100460008003002e007c3d18010803f03ac8ea89b900020ef40378003002640c446b843500860b4c6df9403105204a200bc001077a3fe40014011810611bc9f0400b910a000a003c001000e471c00580171371002e0008035093601bc00f93dc800f001c000806f09d2002c008802b007600a2015cc0f063e30e2014c02927b9002e000806f09d2002c4dc80a70c6230e401d88868053029c0c8401f8002471c00b4011800201bc2748c09183e307407c80108017000403784e92859001e0379288800b047c58340038002001c1c980050016007c59c91fb000608648cf934b045a05fc07682cf022a03343e980008007000c01b80070016007c59c8255000a12940098109005600a4a2487950fba26e40288507025e439c55b8ab915621ba41da80d91e323a347808ad7172e2e6c390825912c6390c2cc85e509be1c9c3bb8032806f007c005800703260ed40b9402b80020014005801f005200dc003802b021100de05f85068053001c005801f021200040148007003e002c002802ba3f62ce445a8e7901b100a631780070016007c8fd8b390726001400086e30aa23fdc90f87cf0715007e0058005000e00a40008cb5000e002c00f8005005303d4639401f800e002c00f814b04aa001425280130052019c4fb8e9d0fba00ac374864d0286014455b8ab915623c647468f011c3e00ec36a9431034617940ed815d006e30441d08bea806f000c3ee89630e42390c2cc89d104b2137c19d810317c200ce4d48a33040e172c794402b8002001c0058b73014e26e2014c001003e0014467809d16e600ec0058005094a001c0a58043014e004ca188f310f82088c9618bf48023104c610400b80020014003800b00223dec014802b0876026c07e402b805600040038393000a002c0088f7b018e00a2015c001000e004400583931ef60154014c001000a002c00380111ef6119c02583930052249421d812b065e02cc9fc87b109763f3c4dc85db0c5e247429e40298002001c0058011018200147bd8d8700960e4c03180a9193e18bc2838107123a1b8c0f787b126fd007e07a80048023000401b80011b9e0012005c08f000a1294003802b00160184008805f0cf6179401f8013251e007ca598c9f0fba23848738635156e233c7988b950676283a00fc00504b60004003800b00564a3c00284a500c2004402f867b0a0e327ca5988cf12460cac48f89b9156e1e1c3c58a4300662c14087883f017607b47e681fa80232cac00283730056001c00f8c63002200cca59928f0002001401489250c761b54a6380e50b1100a60008007005601843ee8721007e17c400284a5002601ec33a8e7f1906327c7148ab715722ac469c80290c6e3a345488f01104628345ca8599056a0cec2b489d10bda17ac2718789142a285c40c8a2708ae036c0a38168803f00ac0028007003e002c05a402b80021284000800523ee002c4d68c63000e0e4c2338ff7223e361c78e87ce800b001c0158005009e31ca002c001000e00ac02c91fb000a4d2c8cf817f01da0b3c1c98219045a1eb4061828d0a5e147c45640058002001c015805923f6001403983851ac211f42de82450d8501ce0798293076a0aaa033c9f723e61e54a11405980760004003802b00b2001415f83a1196a099a02cc02b000a0dbc0008cb500021b9402c800500b7016c1284059800218cc015c02b00e6056403340538f1e488a017cbb5076e2e6a015c00100ce0164003839300e600bc6ef802b1ef6014c0484067800e0014015802f1ef601cc02c81b900ce141c08b92530249019e01780590a0e001c002802b015226e463b9222805f000401b8739000a00bc02c80df02da047431882ca805f1ce406f800100e600ac002800707260adc0dc80670ade000481880ff25f2054421a836309f254ac1f6875f0d761f2c017407380b200ac002800727f201cc022808101a7439c4dc40a9974e0edc5e04073800200dc06f800500564fe402c854300df000401b864525f2143c6434059800200ac003839300b23dec7bf806f0ade02a403940c58c764872054c6a520e901ce003802b00b201bc00083931ef601567bf856f020a0152037c02b000e01647bd8045000a0e4c040806f00e50206004939b076e0c3a039c07101824fe47bd8009008a0e4c00989b901ce04fc0a084850fba2e8c10080ce80b32124000402b800a01cc01580590016439c09e806480e7023c040403f80e6001a015c03f1c2601dc0154081800a318c00582ab00b2515412840598002001c01f83931efe117c044403f800200fc4838001015200fc002803700b2020403240a9a46200fe00280070016))) (q (q (ReplayFast.packedGroup 6 0x5407280c5240e0154076811f037253ba00dc00117462e947278b94802b01ac02c80a8802301443d581170dea203c04780be800b00440008173000a51540b640058022024c0008173000a058c00a95390325005600188d3002200140b1800100360054049800302c2039c04486a50215005601e80091b810016000801102e60054002800311a6008c00dc011003a03ba002c0050002004400a8172800b000c469800300be002c008814d000a024c00080ef003a1ba4010804b00ba087c53b8d63009a036c03c801b065213742768271239607dc3e5806d05b20a740424021800600fc06880a700f100760088001058a36c2002c011000205cc0028015815e064a002c011000a00f400080091b86024a008c00311a6004400080d3002a002c0008003004200747864021802a00ea00ec05f015a024406f845b1af604044ae83eb023a02da00ac075002a00440008003003a47fc02f803f01ce022405e8067010a13c428c84db050209e42aa858508c2217408584b9011618ec087401d8022002c03a8043002a000c0098037017202d46868101086a006428d94912b2e0adc40b80cf199e30e461e80c715850056008800101a625c400840078006017c00087a501ce0224068832b010e023407c8461125a001c5a54011802e004400a8b7f0002020402240159372007400580110002141c00a8040803b26e40088001008e00d200dc0db00f202c402f80210c32142c287808508c2006c00e404780220004023804516fd011e00580110002011c02e82e6808f01d4021801100022dfc1c98f7b00e205047d68ba31a962e92017c001005e30a410b8c20806700040194041802200ee000803596722dfa019cb87185100c60008112803f000452740158002500c1c980151ef5004600188d3003e00048ff80111372000c01b8d0d020200045458506803f000c0088233007e0004009800b1372141c31a8bab012a0aaa008c0170002004400f807316fd007e0088001000600c405e845b003e09cc07b4031808e2dfa008c001002201d401991ff006e00c2019c001189a04246ca403180022dfc07991f901b2031c53b8ac31bf61ccc48d401180220004001832b01ce022405e81f7000a3cc400f8b7f251e26e43a4862f1972042c55c8954803f017c22d80a501e1004603a8042801f46140644007957e026a002c0030186017c01f80e7011203fc08a84f129290006003800102c6003c13480050f3600c401e400f8002003c037814b16fd003e000806f000e058c007809f190a1ce40a6400f80de21dc9444005800e003c6314001800a046c00280070002003e082800c8003000c000801f00de14b40828004801b014c091400580b6004401d805b00220104007806f000e016c04180dd11c22adca1885e518c63c640028ab91e023a345bf89f7000200d436a8643002601240d181db00660e846078c110e42472c2cc8ec909be0cfc1b8800d0ee228946e24033809e001c631806f11c22adc55c8f011d1a2dfc4fb80330006004c5f588d71e8e20649068f8f09290376037867b286100d600380348107001c10e807591ae000a02dc1190001010600086cd1d5a001c00080fb094a00d61338c6300de40a415f400f8002000c04181430532018c06e80108003000408d800e806300cc074400f801e000401d801180de31cc0038704801f1ce4000c011000200c40378c73000e148c0f58144800300c400580eb002201bc0038003002600d407a90310002003c21a807b11ae0fb496690f280230414008403180ea0046001801111a6001c02d401180de00c4020801080030544000411f893a000208ec2bd0001045e6958000822b0a0c000410f8262000203ec07d000104366d7800082172e14000410796d60002082ccb50001040e2c0800081ff04ec00040fd9676000207cc8d9000103de104800081e315e400040ed89320002074d4af0001039e49e800081cb15bc00040e3a2d20002070c5b3000102f605e800081bf473400040dd8376000206bc0d700010216042800081b7531c0004087810e0002044c089000103461608000819b2b0400040c79dee0002061c29f000103068718000817f4a5c00040b99ac2000205ac385000102ce6ef8000815b34fc00040a9a2b20002053cf7f0001027666d80008137368c00040999a620002048c3b90001023e071800081070384000407b86c60002036c3690001019e1b2800080c710540004061882e000202fc40d0001016610d800080ab084c000405184320002027c20d000100fe1e28000806f0eec0004035877a0002019c3c90001001e003801791a6000a008c06f00621fa2003d1c30022001c00b803d00de0c2a014c3791811005e00083c902190046000800700de000c65a80290c9a178400880170671004600080110f5232d404c8939256a455c03680dd21f2053c17c91d1006644b42de80b8806700048ab8f5b2259005e0008017001600a43748007196a01bc001801118e601d408583d32386359401585e50cf600cc01a8037158a2b0c5658a431d3e34e4516895310fa45dc745918b11ae00fc3c98229189e345c3ec838113222684027849104be149c580404f8386063c0c483f4807f28b400183d300262ef45df900f0be61f6419f8802806f00040038cb50006004400b803500de00cc0058075005619ec6b280290bc2) (ReplayFast.packedGroup 5 0x2c0068001001e439c0d2800b001e000400690e727de000c00680050f0e00040488d7b152e0332007c00b000a003c9fc400b8006234c00680010006002ca65809d24624f42005c00b001a000400890e700262304002800102121e540118c148027002c0088001001a439c001802d00c9004600680050f0e18f4a61400b8006002c04e800d000248c4a6593d08017002c000800d001e439c01393d08017000c006803f001e08cc02f800121ce002c00880431b0602ec0334011a2520032007c9710019001e0068103000d003600b800f000a0004001800d02e605343c7879302c600f404e801103263a440b6400d801e005400c8013001a00143c38001003703f4460400d800a0034007800100621e3c03f401380320054000801316722304002802b000200c431a80d48027002c007810d00a2006400a80050f0e000400180e1003e47ec036875d0176137400e80130bca2304304812f006618d451f8d050035004e00e800f0006038400c810d002a00143c38013185247640148dbf0f963cf4012401d801e000c028801f00da038400e80050f0e19bc32080251e7a0a8403b8178804b003c02880050f0e007c3ae84ef09f201b406b89fe803f00143c3800300c60184051401d8002005428393d1003300140078003013a003400c8025001500660078015003a00043bf4015801e0444002400f80320054460800f000a007c3c58030803300148ea803f0006017c6318001003200bc4968069020e11846ed919500cd00be002800f23aa000428380aa803300148ea803f0006017c6318001015a116c080809703aa026a007c00311a6003a00ac005000204243c580d8801f01d400a800523aa318c3c380030c7a003c01785e101b6140c03c805700d6030405f8085053a07d41508aa104fe006429f8611299900be002800127a21f2482f400f8c7a00143c38003006e0404060800f1a1a00640cf85d71caa16fc44983870141005600291d518c61e1c00180d101ce022407f85dd0a060212002c00311a600140008b7f0726005401780e91ef6008459c402f802a2dfc0028001003a2ce48fd81270009008e1da8ba6803b0e4c00080b30006017c04e80671ef602b48ad905700f900565bf8393000a00040018023001600740748f7b167201d400a401d96fe0014000802f16fe008c2f880050002000c04e8f7b08b60072017cb39024e47ea011cb7f000a000400180111ef62ce405685708043000c02f8001012202b407180b3007235ea00ac13d00be024422d80ad01c6037c00a8d7b23e2015490c9057054e12e41f5819b02a90076000800300be027404880ad01c6026407b807b005e)) (q (ReplayFast.packedGroup 2 0x34005800702c609a43cd94cb007a027400d4007801a0bec003800b000205cc0c983b50195001e003800d0016000c04e80010012532c4698d7301dd001e001800d0016001400081fd005a001c87382b88017000400580111ef600345b2800e8023003c00680110002532c00580210349004600683d7001f) (ReplayFast.packedGroup 0 0xc00080050f0e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h58 h60 h64 h100 h107 h125 h188
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z2791,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z858,Z3611,Z858,Z858⟩,⟨Z1494,Z4085,Z1494,Z1494⟩,Z2132⟩,⟨⟨(R u71 Z302 71),Z2894,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z990,Z3803,Z990,Z990⟩,Z1586,Z2339⟩,⟨⟨Z512,(R (R Z3234 u61 61) u64 64),Z512,Z512⟩,⟨(R u71 Z1155 71),Z3928,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R Z2461 u64 64)⟩,⟨⟨(R u70 Z677 70),Z3417,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1353,Z4005,Z1353,Z1353⟩,(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2812,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z895,Z3644,Z895,Z895⟩,⟨Z1522,Z4117,Z1522,Z1522⟩,(R u107 Z2205 107)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2921 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z3837,Z1041,Z1041⟩,Z1620,Z2363⟩,⟨⟨Z551,Z3298,Z551,Z551⟩,⟨Z1196,Z3947,Z1196,Z1196⟩,(R u100 Z1830 100),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z721 71),Z3472,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R u60 Z1382 60),Z4025,(R u60 Z1382 60),(R u60 Z1382 60)⟩,(R u7 Z1973 7),Z2677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2838,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3708,Z929,Z929⟩,⟨Z1541,Z4145,Z1541,Z1541⟩,(R u107 (R u100 Z2254 100) 107)⟩,⟨⟨Z428,(R (R (R u60 (R Z3075 u58 58) 60) u64 64) u188 188),Z428,Z428⟩,⟨(R u6 Z1077 6),Z3881,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,Z2386⟩,⟨⟨Z579,Z3321,Z579,Z579⟩,⟨(R u57 Z1234 57),Z3967,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1852,Z2553⟩,⟨⟨Z760,Z3510,Z760,Z760⟩,⟨Z1407,Z4044,Z1407,Z1407⟩,Z2005,(R Z2724 u61 61)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2858,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z962,Z3760,Z962,Z962⟩,⟨Z1564,Z4167,Z1564,Z1564⟩,(R Z2299 u61 61)⟩,⟨⟨Z463,(R (R (R Z3179 u58 58) u61 61) u64 64),Z463,Z463⟩,⟨(R u7 Z1118 7),Z3908,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1710,(R u107 Z2421 107)⟩,⟨⟨(R u6 Z642 6),Z3372,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1312,Z3985,Z1312,Z1312⟩,(R Z1900 u69 69),Z2594⟩,⟨⟨(R u1 Z800 1),Z3566,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1450 u61 61),Z4064,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R u100 Z2054 100),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2796,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3616,Z868,Z868⟩,⟨Z1500,Z4091,Z1500,Z1500⟩,(R Z2142 u58 58)⟩,⟨⟨(R u71 Z310 71),Z2899,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3817,Z1001,Z1001⟩,Z1598,Z2343⟩,⟨⟨Z521,(R u125 Z3240 125),Z521,Z521⟩,⟨Z1164,Z3932,Z1164,Z1164⟩,(R u100 Z1773 100),Z2468⟩,⟨⟨(R u7 Z688 7),Z3425,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R Z1370 u89 89) u123 123),Z4011,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2648⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2817,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z900,Z3663,Z900,Z900⟩,⟨Z1528,Z4122,Z1528,Z1528⟩,(R (R u107 (R Z2220 u105 105) 107) u123 123)⟩,⟨⟨(R u1 Z377 1),(R u57 Z2928 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z3854,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1625,Z2368⟩,⟨⟨Z555,Z3305,Z555,Z555⟩,⟨Z1204,Z3951,Z1204,Z1204⟩,(R u100 Z1837 100),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z729 71),Z3488,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1387,Z4030,Z1387,Z1387⟩,(R u7 Z1978 7),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2843,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z937,Z3725,Z937,Z937⟩,⟨Z1546,Z4149,Z1546,Z1546⟩,Z2262⟩,⟨⟨Z437,(R u125 (R u121 Z3136 121) 125),Z437,Z437⟩,⟨(R u70 Z1091 70),Z3885,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1647 1),Z2398⟩,⟨⟨Z599,Z3328,Z599,Z599⟩,⟨Z1274,Z3971,Z1274,Z1274⟩,Z1863,(R Z2563 u58 58)⟩,⟨⟨Z775,Z3519,Z775,Z775⟩,⟨Z1415,Z4049,Z1415,Z1415⟩,Z2025,(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2878,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z973,Z3774,Z973,Z973⟩,Z1569,(R u125 Z2305 125)⟩,⟨⟨Z472,(R (R Z3184 u58 58) u64 64),Z472,Z472⟩,⟨(R u7 Z1126 7),Z3912,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1719 u36 36),Z2435⟩,⟨⟨(R u6 Z650 6),Z3378,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3989,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1905,Z2607⟩,⟨⟨(R u1 Z808 1),Z3572,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R Z1454 u61 61),Z4070,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2074 57),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2802,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3629,Z876,Z876⟩,⟨Z1510,Z4096,Z1510,Z1510⟩,Z2161⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2904,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1013,Z3826,Z1013,Z1013⟩,(R Z1612 u64 64),Z2351⟩,⟨⟨Z534,(R u125 Z3251 125),Z534,Z534⟩,⟨Z1178,Z3938,Z1178,Z1178⟩,(R u100 Z1778 100),Z2473⟩,⟨⟨(R u7 Z697 7),Z3441,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4015,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1950 70),Z2654⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2823,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z3686,Z913,Z913⟩,⟨Z1532,Z4135,Z1532,Z1532⟩,(R u60 Z2235 60)⟩,⟨⟨Z391,(R u60 (R u57 Z3003 57) 60),Z391,Z391⟩,⟨(R u6 Z1063 6),Z3873,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1629,Z2374⟩,⟨⟨Z566,(R Z3312 u124 124),Z566,Z566⟩,⟨Z1213,Z3957,Z1213,Z1213⟩,(R u100 Z1841 100),(R u57 Z2506 57)⟩,⟨⟨Z739,Z3496,Z739,Z739⟩,⟨(R u60 Z1391 60),Z4034,(R u60 Z1391 60),(R u60 Z1391 60)⟩,(R u71 Z1993 71),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2847,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z947,Z3735,Z947,Z947⟩,⟨Z1552,Z4154,Z1552,Z1552⟩,Z2278⟩,⟨⟨Z448,(R u125 (R u121 Z3143 121) 125),Z448,Z448⟩,⟨(R u70 Z1099 70),Z3899,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1659 1),Z2412⟩,⟨⟨Z625,Z3337,Z625,Z625⟩,⟨Z1283,Z3977,Z1283,Z1283⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z784,Z3534,Z784,Z784⟩,⟨(R Z1427 u124 124),Z4055,(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2039,Z2757⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z2884 u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z977,Z3780,Z977,Z977⟩,Z1573,Z2330⟩,⟨⟨(R Z496 u43 43),(R u125 Z3192 125),(R Z496 u43 43),(R Z496 u43 43)⟩,⟨(R u71 Z1139 71),Z3918,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1724,Z2442⟩,⟨⟨(R u70 Z661 70),Z3385,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1324,Z3997,Z1324,Z1324⟩,(R u6 Z1915 6),Z2618⟩,⟨⟨(R u65 Z824 65),Z3579,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1485,Z4075,Z1485,Z1485⟩,Z2117,Z2782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2807,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z886,Z3635,Z886,Z886⟩,⟨Z1514,Z4101,Z1514,Z1514⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2909,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1027 u5 5),Z3830,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1616,Z2359⟩,⟨⟨Z545,(R Z3262 u123 123),Z545,Z545⟩,⟨Z1187,Z3943,Z1187,Z1187⟩,(R u107 Z1786 107),Z2484⟩,⟨⟨(R u7 Z706 7),Z3456,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1378,Z4019,Z1378,Z1378⟩,(R u7 Z1965 7),(R u60 Z2662 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2834,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z924,Z3696,Z924,Z924⟩,⟨Z1536,Z4140,Z1536,Z1536⟩,(R (R Z2245 u36 36) u43 43)⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u60 Z3061 60),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1071 6),Z3877,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1634,Z2381⟩,⟨⟨Z575,Z3317,Z575,Z575⟩,⟨(R u57 Z1226 57),Z3963,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u100 Z1848 100),Z2544⟩,⟨⟨Z751,Z3505,Z751,Z751⟩,⟨Z1402,Z4040,Z1402,Z1402⟩,(R u71 Z2000 71),Z2713⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2854,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z953,Z3756,Z953,Z953⟩,⟨Z1559,Z4160,Z1559,Z1559⟩,Z2287⟩,⟨⟨Z454,(R u125 (R u121 Z3150 121) 125),Z454,Z454⟩,⟨Z1105,Z3904,Z1105,Z1105⟩,(R u65 Z1679 65),Z2416⟩,⟨⟨(R Z632 u69 69),Z3352,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1294 u58 58),Z3981,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1889,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z790,Z3550,Z790,Z790⟩,⟨Z1433,Z4059,Z1433,Z1433⟩,Z2045,Z2761⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2889,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z981,Z3787,Z981,Z981⟩,Z1582,Z2334⟩,⟨⟨(R u107 Z504 107),(R Z3210 u122 122),(R u107 Z504 107),(R u107 Z504 107)⟩,⟨(R u71 Z1148 71),Z3924,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1731 100),(R Z2456 u64 64)⟩,⟨⟨(R u70 Z670 70),Z3408,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1345,Z4001,Z1345,Z1345⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨Z847,Z3596,Z847,Z847⟩,⟨Z1490,Z4081,Z1490,Z1490⟩,Z2122,Z2786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z2792,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3613,Z860,Z860⟩,⟨Z1496,Z4086,Z1496,Z1496⟩,(R Z2138 u58 58)⟩,⟨⟨(R u71 Z303 71),Z2895,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3806,Z998,Z998⟩,Z1587,Z2340⟩,⟨⟨(R u107 Z513 107),(R (R Z3235 u61 61) u64 64),(R u107 Z513 107),(R u107 Z513 107)⟩,⟨(R u71 Z1156 71),Z3929,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1758,Z2462⟩,⟨⟨(R u70 Z679 70),Z3418,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1354,Z4006,Z1354,Z1354⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩⟩,⟨⟨⟨Z35,Z2813,Z35,Z35⟩,⟨Z896,Z3645,Z896,Z896⟩,⟨Z1523,Z4118,Z1523,Z1523⟩,(R u107 Z2214 107)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2922 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1043,Z3839,Z1043,Z1043⟩,Z1621,Z2365⟩,⟨⟨Z552,Z3299,Z552,Z552⟩,⟨Z1198,Z3948,Z1198,Z1198⟩,(R u100 Z1831 100),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z723 71),Z3473,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u60 Z1384 60),Z4026,(R u60 Z1384 60),(R u60 Z1384 60)⟩,(R u7 Z1974 7),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2839,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3710,Z931,Z931⟩,⟨Z1543,Z4146,Z1543,Z1543⟩,(R u107 Z2256 107)⟩,⟨⟨Z431,(R (R u60 (R Z3076 u58 58) 60) u188 188),Z431,Z431⟩,⟨Z1079,Z3882,Z1079,Z1079⟩,Z1639,Z2390⟩,⟨⟨Z580,Z3323,Z580,Z580⟩,⟨(R u57 Z1235 57),Z3968,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1854,Z2554⟩,⟨⟨Z761,Z3512,Z761,Z761⟩,⟨Z1409,Z4046,Z1409,Z1409⟩,Z2011,(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2859,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z964,Z3762,Z964,Z964⟩,Z1565,(R Z2300 u61 61)⟩,⟨⟨Z466,(R (R (R Z3180 u58 58) u61 61) u64 64),Z466,Z466⟩,⟨(R u7 Z1120 7),Z3909,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1715 u36 36),(R u107 Z2425 107)⟩,⟨⟨(R u6 Z644 6),Z3373,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R Z1317 u89 89) u122 122),Z3986,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1901 u69 69),Z2595⟩,⟨⟨(R u1 Z802 1),Z3568,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1451 u61 61),Z4066,(R Z1451 u61 61),(R Z1451 u61 61)⟩,Z2061,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2797,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3619,Z872,Z872⟩,⟨Z1502,Z4093,Z1502,Z1502⟩,(R Z2143 u58 58)⟩,⟨⟨(R u71 Z311 71),Z2900,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3823,Z1002,Z1002⟩,Z1601,Z2345⟩,⟨⟨Z527,(R u125 Z3241 125),Z527,Z527⟩,⟨Z1168,Z3935,Z1168,Z1168⟩,(R u107 (R u100 Z1774 100) 107),Z2469⟩,⟨⟨(R u7 Z691 7),Z3433,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R (R Z1371 u89 89) u123 123),Z4012,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1946 70),(R u60 Z2649 60)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2818,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z902,Z3670,Z902,Z902⟩,⟨Z1529,Z4132,Z1529,Z1529⟩,(R (R u107 Z2221 107) u123 123)⟩,⟨⟨(R u1 Z383 1),(R (R (R u57 Z2929 57) u58 58) u61 61),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1056 u69 69),Z3861,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1626,Z2369⟩,⟨⟨Z556,Z3306,Z556,Z556⟩,⟨Z1207,Z3952,Z1207,Z1207⟩,(R u100 Z1838 100),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z730 71),Z3489,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u60 Z1388 60),Z4031,(R u60 Z1388 60),(R u60 Z1388 60)⟩,Z1979,Z2686⟩⟩,⟨⟨⟨Z188,Z2844,Z188,Z188⟩,⟨Z939,Z3727,Z939,Z939⟩,⟨Z1547,Z4151,Z1547,Z1547⟩,(R u100 Z2264 100)⟩,⟨⟨Z440,(R u125 (R u121 Z3137 121) 125),Z440,Z440⟩,⟨(R u70 Z1093 70),Z3886,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1653 1),(R Z2404 u43 43)⟩,⟨⟨(R Z601 u5 5),Z3331,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1275,Z3972,Z1275,Z1275⟩,Z1864,(R Z2565 u58 58)⟩,⟨⟨Z777,Z3521,Z777,Z777⟩,⟨Z1418,Z4050,Z1418,Z1418⟩,(R Z2033 u36 36),Z2753⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2880 u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z974,Z3775,Z974,Z974⟩,Z1570,(R u125 Z2318 125)⟩,⟨⟨Z473,(R u125 Z3186 125),Z473,Z473⟩,⟨(R u7 Z1127 7),Z3913,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1720 100),Z2436⟩,⟨⟨(R u6 Z651 6),Z3380,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1321 u122 122),Z3990,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),Z2613⟩,⟨⟨(R u1 Z811 1),Z3574,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1475 u89 89),Z4071,(R Z1475 u89 89),(R Z1475 u89 89)⟩,(R u57 Z2081 57),Z2776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2803,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3631,Z880,Z880⟩,⟨Z1511,Z4097,Z1511,Z1511⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2906,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1019,Z3827,Z1019,Z1019⟩,(R Z1613 u64 64),Z2356⟩,⟨⟨Z539,(R u125 Z3252 125),Z539,Z539⟩,⟨Z1181,Z3939,Z1181,Z1181⟩,(R u107 (R u100 Z1780 100) 107),Z2476⟩,⟨⟨(R u7 Z700 7),Z3443,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1375,Z4016,Z1375,Z1375⟩,(R u70 Z1951 70),(R u60 Z2656 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2824,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z3689,Z916,Z916⟩,⟨Z1533,Z4136,Z1533,Z1533⟩,Z2236⟩,⟨⟨(R u65 Z396 65),(R u57 Z3010 57),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1065 6),Z3874,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1630,Z2377⟩,⟨⟨Z568,(R Z3313 u124 124),Z568,Z568⟩,⟨(R u57 Z1220 57),Z3958,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u100 Z1842 100),Z2511⟩,⟨⟨Z745,Z3498,Z745,Z745⟩,⟨(R u60 Z1393 60),Z4035,(R u60 Z1393 60),(R u60 Z1393 60)⟩,(R u71 Z1994 71),Z2700⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2849,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z950,Z3737,Z950,Z950⟩,⟨Z1553,Z4156,Z1553,Z1553⟩,Z2280⟩,⟨⟨Z450,(R u125 (R u121 Z3144 121) 125),Z450,Z450⟩,⟨(R u70 Z1100 70),Z3901,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1661,(R u107 Z2413 107)⟩,⟨⟨(R Z627 u69 69),Z3339,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1291 u58 58),Z3978,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1875 u5 5),Z2583⟩,⟨⟨Z786,Z3545,Z786,Z786⟩,⟨Z1428,Z4056,Z1428,Z1428⟩,Z2040,Z2758⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z2885 u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z978,Z3783,Z978,Z978⟩,Z1578,Z2331⟩,⟨⟨(R Z500 u43 43),(R u125 Z3193 125),(R Z500 u43 43),(R Z500 u43 43)⟩,⟨(R u71 Z1142 71),Z3921,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1725,Z2444⟩,⟨⟨(R u70 Z664 70),Z3386,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1327,Z3998,Z1327,Z1327⟩,(R u6 Z1918 6),Z2619⟩,⟨⟨(R u65 Z830 65),Z3589,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1486,Z4076,Z1486,Z1486⟩,Z2118,Z2783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2808,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z889,Z3639,Z889,Z889⟩,⟨Z1518,Z4114,Z1518,Z1518⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2910,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z3832,Z1031,Z1031⟩,Z1617,Z2360⟩,⟨⟨Z548,Z3292,Z548,Z548⟩,⟨Z1191,Z3944,Z1191,Z1191⟩,(R u107 Z1789 107),Z2485⟩,⟨⟨(R u71 Z714 71),Z3469,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u60 Z1379 60),Z4021,(R u60 Z1379 60),(R u60 Z1379 60)⟩,(R u7 Z1967 7),(R u60 Z2665 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2835,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3701,Z925,Z925⟩,⟨Z1537,Z4141,Z1537,Z1537⟩,(R u107 Z2250 107)⟩,⟨⟨Z421,(R u60 Z3072 60),Z421,Z421⟩,⟨(R u6 Z1073 6),Z3878,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,Z2382⟩,⟨⟨Z576,Z3318,Z576,Z576⟩,⟨(R u57 Z1229 57),Z3964,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u100 Z1849 100),Z2545⟩,⟨⟨Z752,Z3506,Z752,Z752⟩,⟨Z1403,Z4041,Z1403,Z1403⟩,(R u71 Z2002 71),Z2719⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2855,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z955,Z3757,Z955,Z955⟩,⟨Z1561,Z4161,Z1561,Z1561⟩,Z2289⟩,⟨⟨Z457,(R u125 Z3155 125),Z457,Z457⟩,⟨Z1110,Z3905,Z1110,Z1110⟩,(R (R Z1687 u105 105) u113 113),Z2418⟩,⟨⟨Z633,Z3353,Z633,Z633⟩,⟨(R Z1295 u58 58),Z3982,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1890,(R Z2590 u113 113)⟩,⟨⟨Z792,Z3551,Z792,Z792⟩,⟨Z1434,Z4061,Z1434,Z1434⟩,(R u100 Z2048 100),Z2762⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2891,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z982,Z3789,Z982,Z982⟩,Z1583,Z2335⟩,⟨⟨Z506,Z3211,Z506,Z506⟩,⟨(R u71 Z1150 71),Z3925,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1733 100),(R Z2458 u64 64)⟩,⟨⟨(R u70 Z673 70),Z3412,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1346,Z4002,Z1346,Z1346⟩,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z849,Z3602,Z849,Z849⟩,⟨Z1491,Z4082,Z1491,Z1491⟩,Z2124,Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2793,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3614,Z863,Z863⟩,⟨Z1497,Z4088,Z1497,Z1497⟩,(R Z2140 u58 58)⟩,⟨⟨(R u71 Z308 71),Z2896,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3808,Z999,Z999⟩,Z1589,Z2341⟩,⟨⟨(R u107 Z516 107),(R Z3236 u64 64),(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1158,Z3930,Z1158,Z1158⟩,(R (R Z1768 u36 36) u43 43),Z2464⟩,⟨⟨Z682,Z3420,Z682,Z682⟩,⟨Z1356,Z4007,Z1356,Z1356⟩,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2814,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z897,Z3651,Z897,Z897⟩,⟨Z1525,Z4119,Z1525,Z1525⟩,(R (R u107 (R Z2217 u105 105) 107) u123 123)⟩,⟨⟨(R u1 Z373 1),(R u57 Z2926 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z3840,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1622,Z2366⟩,⟨⟨Z553,Z3300,Z553,Z553⟩,⟨Z1200,Z3949,Z1200,Z1200⟩,(R u100 Z1832 100),(R u57 Z2496 57)⟩,⟨⟨(R u71 Z726 71),Z3477,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u60 Z1385 60),Z4027,(R u60 Z1385 60),(R u60 Z1385 60)⟩,(R u7 Z1976 7),Z2680⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2840,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z933,Z3712,Z933,Z933⟩,⟨Z1544,Z4147,Z1544,Z1544⟩,(R u107 (R u100 Z2258 100) 107)⟩,⟨⟨Z433,(R (R (R u60 (R Z3078 u58 58) 60) u64 64) u188 188),Z433,Z433⟩,⟨(R u70 Z1086 70),Z3883,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1640,Z2392⟩,⟨⟨Z590,Z3325,Z590,Z590⟩,⟨Z1269,Z3969,Z1269,Z1269⟩,Z1857,Z2557⟩,⟨⟨Z771,Z3515,Z771,Z771⟩,⟨Z1412,Z4047,Z1412,Z1412⟩,Z2013,(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2860,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z970,Z3763,Z970,Z970⟩,Z1566,(R Z2301 u61 61)⟩,⟨⟨Z468,(R (R (R Z3181 u58 58) u61 61) u64 64),Z468,Z468⟩,⟨(R u7 Z1122 7),Z3910,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1716 u36 36),(R u107 Z2427 107)⟩,⟨⟨(R u6 Z647 6),Z3375,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3987,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2598⟩,⟨⟨(R u1 Z804 1),Z3569,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨(R Z1452 u61 61),Z4068,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u57 Z2070 57),Z2768⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2800,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z3620,Z873,Z873⟩,⟨Z1508,Z4094,Z1508,Z1508⟩,Z2154⟩,⟨⟨(R u71 Z312 71),Z2901,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3824,Z1003,Z1003⟩,(R Z1609 u64 64),Z2346⟩,⟨⟨Z528,Z3245,Z528,Z528⟩,⟨Z1174,Z3936,Z1174,Z1174⟩,(R u100 Z1775 100),Z2470⟩,⟨⟨(R u7 Z694 7),Z3434,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4013,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1947 70),Z2651⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2820,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3675,Z905,Z905⟩,⟨Z1530,Z4133,Z1530,Z1530⟩,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u1 Z385 1),(R u60 (R u57 Z3000 57) 60),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1057,Z3866,Z1057,Z1057⟩,Z1627,Z2371⟩,⟨⟨Z558,Z3310,Z558,Z558⟩,⟨Z1210,Z3953,Z1210,Z1210⟩,(R u100 Z1839 100),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z732 71),Z3491,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1389,Z4032,Z1389,Z1389⟩,(R u71 Z1988 71),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2845,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z942,Z3729,Z942,Z942⟩,⟨Z1549,Z4152,Z1549,Z1549⟩,(R u100 Z2267 100)⟩,⟨⟨Z442,(R u125 (R u121 Z3138 121) 125),Z442,Z442⟩,⟨(R u70 Z1095 70),Z3897,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1655 1),(R u107 Z2409 107)⟩,⟨⟨(R Z602 u5 5),Z3333,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1277,Z3975,Z1277,Z1277⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z778,Z3522,Z778,Z778⟩,⟨(R Z1423 u124 124),Z4052,(R Z1423 u124 124),(R Z1423 u124 124)⟩,(R Z2034 u36 36),Z2754⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2881 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z975,Z3776,Z975,Z975⟩,Z1571,(R Z2324 u105 105)⟩,⟨⟨Z474,(R u125 Z3187 125),Z474,Z474⟩,⟨(R u7 Z1129 7),Z3914,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1721 100),Z2437⟩,⟨⟨(R u6 Z653 6),Z3382,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1322,Z3993,Z1322,Z1322⟩,(R u6 Z1912 6),Z2615⟩,⟨⟨Z814,Z3575,Z814,Z814⟩,⟨Z1481,Z4072,Z1481,Z1481⟩,(R u57 Z2083 57),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2804,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,Z3632,Z882,Z882⟩,⟨Z1512,Z4098,Z1512,Z1512⟩,(R Z2165 u105 105)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2907,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1022,Z3828,Z1022,Z1022⟩,Z1614,Z2357⟩,⟨⟨Z540,(R u125 Z3253 125),Z540,Z540⟩,⟨Z1184,Z3940,Z1184,Z1184⟩,(R u107 Z1783 107),Z2482⟩,⟨⟨(R u7 Z701 7),Z3445,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1376,Z4017,Z1376,Z1376⟩,Z1958,(R u60 Z2658 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2829,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z919,Z3690,Z919,Z919⟩,⟨Z1534,Z4138,Z1534,Z1534⟩,(R u60 Z2239 60)⟩,⟨⟨(R u65 Z399 65),(R u57 Z3012 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1067 6),Z3875,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1632,Z2379⟩,⟨⟨Z569,(R Z3315 u124 124),Z569,Z569⟩,⟨(R u57 Z1223 57),Z3961,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u100 Z1846 100),Z2541⟩,⟨⟨Z746,Z3500,Z746,Z746⟩,⟨(R u60 Z1394 60),Z4037,(R u60 Z1394 60),(R u60 Z1394 60)⟩,(R u71 Z1997 71),Z2706⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2850,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z951,Z3739,Z951,Z951⟩,⟨Z1555,Z4157,Z1555,Z1555⟩,Z2281⟩,⟨⟨Z451,(R u125 (R u121 Z3148 121) 125),Z451,Z451⟩,⟨(R u70 Z1102 70),Z3902,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1670 65),(R u107 Z2414 107)⟩,⟨⟨(R Z628 u69 69),Z3341,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1292 u58 58),Z3979,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1879,Z2586⟩,⟨⟨Z787,Z3546,Z787,Z787⟩,⟨Z1430,Z4057,Z1430,Z1430⟩,(R u100 Z2042 100),Z2759⟩⟩,⟨⟨⟨(R u7 Z292 7),Z2887,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z979,Z3784,Z979,Z979⟩,Z1579,Z2332⟩,⟨⟨Z501,(R u125 Z3194 125),Z501,Z501⟩,⟨(R u71 Z1144 71),Z3922,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1727,Z2446⟩,⟨⟨(R u70 Z667 70),Z3388,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1336,Z3999,Z1336,Z1336⟩,(R u6 Z1920 6),Z2620⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3591,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1487,Z4077,Z1487,Z1487⟩,Z2119,Z2784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2809,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z892,Z3641,Z892,Z892⟩,⟨Z1519,Z4115,Z1519,Z1519⟩,(R Z2169 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2911,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1035,Z3833,Z1035,Z1035⟩,Z1618,Z2361⟩,⟨⟨Z549,Z3293,Z549,Z549⟩,⟨Z1193,Z3945,Z1193,Z1193⟩,(R u100 Z1828 100),Z2486⟩,⟨⟨(R u71 Z717 71),Z3470,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1380,Z4023,Z1380,Z1380⟩,(R u7 Z1968 7),Z2674⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2836,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3703,Z926,Z926⟩,⟨Z1538,Z4142,Z1538,Z1538⟩,(R u107 (R u100 Z2251 100) 107)⟩,⟨⟨Z424,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z424,Z424⟩,⟨(R u6 Z1074 6),Z3879,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,Z2384⟩,⟨⟨Z577,Z3319,Z577,Z577⟩,⟨(R u57 Z1231 57),Z3965,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u100 Z1850 100),Z2547⟩,⟨⟨Z755,Z3508,Z755,Z755⟩,⟨Z1404,Z4042,Z1404,Z1404⟩,(R u71 Z2003 71),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2856,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z956,Z3758,Z956,Z956⟩,⟨Z1562,Z4163,Z1562,Z1562⟩,Z2294⟩,⟨⟨Z459,Z3158,Z459,Z459⟩,⟨(R u7 Z1113 7),Z3906,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1693,(R u107 Z2419 107)⟩,⟨⟨(R u6 Z635 6),Z3357,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1307,Z3983,Z1307,Z1307⟩,Z1892,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u1 Z795 1),Z3563,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1439,Z4062,Z1439,Z1439⟩,(R u100 Z2049 100),Z2764⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2892,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z983,Z3792,Z983,Z983⟩,Z1584,Z2336⟩,⟨⟨(R u107 Z507 107),(R (R Z3232 u61 61) u64 64),(R u107 Z507 107),(R u107 Z507 107)⟩,⟨(R u71 Z1152 71),Z3926,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z674 70),Z3413,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1347,Z4003,Z1347,Z1347⟩,(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z854,Z3606,Z854,Z854⟩,⟨Z1492,Z4083,Z1492,Z1492⟩,Z2128,Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2794,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3615,Z866,Z866⟩,⟨Z1499,Z4089,Z1499,Z1499⟩,(R Z2141 u58 58)⟩,⟨⟨(R u71 Z309 71),Z2898,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3816,Z1000,Z1000⟩,Z1593,Z2342⟩,⟨⟨(R u107 Z519 107),(R u125 Z3239 125),(R u107 Z519 107),(R u107 Z519 107)⟩,⟨Z1163,Z3931,Z1163,Z1163⟩,(R (R Z1770 u36 36) u43 43),Z2467⟩,⟨⟨Z686,Z3424,Z686,Z686⟩,⟨Z1365,Z4008,Z1365,Z1365⟩,(R u70 Z1941 70),Z2647⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2815,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z898,Z3661,Z898,Z898⟩,⟨Z1526,Z4121,Z1526,Z1526⟩,(R (R u107 (R Z2219 u105 105) 107) u123 123)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2927 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z3841,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1624,Z2367⟩,⟨⟨Z554,Z3304,Z554,Z554⟩,⟨Z1202,Z3950,Z1202,Z1202⟩,(R u100 Z1834 100),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z727 71),Z3486,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1386,Z4028,Z1386,Z1386⟩,(R u7 Z1977 7),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2841,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z935,Z3713,Z935,Z935⟩,⟨Z1545,Z4148,Z1545,Z1545⟩,(R u100 Z2260 100)⟩,⟨⟨Z434,(R u125 (R u121 Z3132 121) 125),Z434,Z434⟩,⟨(R u70 Z1089 70),Z3884,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1644 1),Z2396⟩,⟨⟨Z596,Z3327,Z596,Z596⟩,⟨Z1271,Z3970,Z1271,Z1271⟩,Z1860,(R Z2562 u58 58)⟩,⟨⟨Z772,Z3517,Z772,Z772⟩,⟨Z1413,Z4048,Z1413,Z1413⟩,Z2019,Z2730⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2872,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z972,Z3773,Z972,Z972⟩,Z1567,(R Z2302 u61 61)⟩,⟨⟨Z469,(R (R Z3183 u58 58) u61 61),Z469,Z469⟩,⟨(R u7 Z1124 7),Z3911,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1717 u36 36),Z2432⟩,⟨⟨(R u6 Z648 6),Z3376,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3988,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2601⟩,⟨⟨(R u1 Z806 1),Z3570,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨(R Z1453 u61 61),Z4069,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2072 57),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2801,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,Z3625,Z875,Z875⟩,⟨Z1509,Z4095,Z1509,Z1509⟩,Z2158⟩,⟨⟨(R u71 Z313 71),Z2903,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1004,Z3825,Z1004,Z1004⟩,(R Z1610 u64 64),Z2348⟩,⟨⟨Z531,Z3247,Z531,Z531⟩,⟨Z1176,Z3937,Z1176,Z1176⟩,(R u107 (R u100 Z1777 100) 107),Z2471⟩,⟨⟨(R u7 Z695 7),Z3437,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1373 u123 123),Z4014,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1949 70),(R u60 Z2652 60)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2821,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3682,Z907,Z907⟩,⟨Z1531,Z4134,Z1531,Z1531⟩,Z2223⟩,⟨⟨(R u1 Z386 1),(R u60 (R u57 Z3001 57) 60),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1060 6),Z3868,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1628,Z2372⟩,⟨⟨Z564,(R Z3311 u124 124),Z564,Z564⟩,⟨Z1212,Z3954,Z1212,Z1212⟩,(R u100 Z1840 100),(R u57 Z2505 57)⟩,⟨⟨Z735,Z3495,Z735,Z735⟩,⟨(R u60 Z1390 60),Z4033,(R u60 Z1390 60),(R u60 Z1390 60)⟩,(R u71 Z1991 71),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2846,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z945,Z3733,Z945,Z945⟩,⟨Z1550,Z4153,Z1550,Z1550⟩,Z2276⟩,⟨⟨Z443,(R u125 (R u121 Z3142 121) 125),Z443,Z443⟩,⟨(R u70 Z1097 70),Z3898,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1658 1),Z2410⟩,⟨⟨Z612,Z3335,Z612,Z612⟩,⟨Z1280,Z3976,Z1280,Z1280⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨Z781,Z3524,Z781,Z781⟩,⟨(R Z1426 u124 124),Z4054,(R Z1426 u124 124),(R Z1426 u124 124)⟩,(R u100 Z2038 100),Z2755⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z2883 u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z976,Z3778,Z976,Z976⟩,Z1572,Z2329⟩,⟨⟨Z477,(R u125 Z3188 125),Z477,Z477⟩,⟨(R u7 Z1130 7),Z3917,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1722 100),Z2440⟩,⟨⟨Z656,Z3384,Z656,Z656⟩,⟨Z1323,Z3994,Z1323,Z1323⟩,(R u6 Z1914 6),Z2616⟩,⟨⟨(R u65 Z821 65),Z3577,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1482,Z4073,Z1482,Z1482⟩,(R Z2086 u43 43),Z2781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2806,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z884,Z3633,Z884,Z884⟩,⟨Z1513,Z4100,Z1513,Z1513⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2908,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1025 u5 5),Z3829,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1615,Z2358⟩,⟨⟨Z542,Z3257,Z542,Z542⟩,⟨Z1186,Z3942,Z1186,Z1186⟩,Z1784,Z2483⟩,⟨⟨(R u7 Z704 7),Z3446,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1377,Z4018,Z1377,Z1377⟩,(R u7 Z1962 7),Z2660⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z921,Z3691,Z921,Z921⟩,⟨Z1535,Z4139,Z1535,Z1535⟩,(R u60 Z2242 60)⟩,⟨⟨(R u65 Z405 65),(R u57 Z3014 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1069 6),Z3876,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1633,Z2380⟩,⟨⟨Z574,(R Z3316 u124 124),Z574,Z574⟩,⟨(R u57 Z1225 57),Z3962,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u100 Z1847 100),Z2542⟩,⟨⟨Z749,Z3501,Z749,Z749⟩,⟨(R u60 Z1395 60),Z4039,(R u60 Z1395 60),(R u60 Z1395 60)⟩,(R u71 Z1999 71),Z2707⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2853,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z952,Z3746,Z952,Z952⟩,⟨Z1558,Z4158,Z1558,Z1558⟩,Z2283⟩,⟨⟨Z453,(R u125 (R u121 Z3149 121) 125),Z453,Z453⟩,⟨(R u70 Z1103 70),Z3903,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u65 Z1673 65),(R u107 Z2415 107)⟩,⟨⟨(R Z630 u69 69),Z3351,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1293 u58 58),Z3980,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z789,Z3547,Z789,Z789⟩,⟨Z1431,Z4058,Z1431,Z1431⟩,(R u100 Z2043 100),Z2760⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2888,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z980,Z3786,Z980,Z980⟩,Z1581,Z2333⟩,⟨⟨Z503,Z3198,Z503,Z503⟩,⟨(R u71 Z1146 71),Z3923,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1730 100),Z2448⟩,⟨⟨(R u70 Z668 70),Z3390,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1344,Z4000,Z1344,Z1344⟩,(R u6 Z1921 6),Z2627⟩,⟨⟨Z845,Z3593,Z845,Z845⟩,⟨Z1488,Z4079,Z1488,Z1488⟩,Z2121,Z2785⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2811,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z894,Z3642,Z894,Z894⟩,⟨Z1520,Z4116,Z1520,Z1520⟩,(R u107 Z2203 107)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2920 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z3835,Z1039,Z1039⟩,Z1619,Z2362⟩,⟨⟨Z550,Z3294,Z550,Z550⟩,⟨Z1194,Z3946,Z1194,Z1194⟩,(R u100 Z1829 100),Z2487⟩,⟨⟨(R u71 Z720 71),Z3471,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1381,Z4024,Z1381,Z1381⟩,(R u7 Z1971 7),(R u100 Z2676 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2837,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3707,Z928,Z928⟩,⟨Z1540,Z4143,Z1540,Z1540⟩,(R u107 Z2253 107)⟩,⟨⟨Z425,(R (R (R u60 (R Z3074 u58 58) 60) u64 64) u188 188),Z425,Z425⟩,⟨(R u6 Z1076 6),Z3880,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1637,Z2385⟩,⟨⟨Z578,Z3320,Z578,Z578⟩,⟨(R u57 Z1232 57),Z3966,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u100 Z1851 100),Z2548⟩,⟨⟨Z758,Z3509,Z758,Z758⟩,⟨Z1406,Z4043,Z1406,Z1406⟩,(R u71 Z2004 71),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2857,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z958,Z3759,Z958,Z958⟩,⟨Z1563,Z4164,Z1563,Z1563⟩,(R Z2297 u61 61)⟩,⟨⟨Z460,Z3178,Z460,Z460⟩,⟨(R u7 Z1116 7),Z3907,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1701,(R u107 Z2420 107)⟩,⟨⟨(R u6 Z638 6),Z3359,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1309,Z3984,Z1309,Z1309⟩,Z1895,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u1 Z798 1),Z3564,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1440,Z4063,Z1440,Z1440⟩,Z2051,Z2765⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2893,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z985,Z3801,Z985,Z985⟩,Z1585,Z2337⟩,⟨⟨(R u107 Z510 107),(R (R Z3233 u61 61) u64 64),(R u107 Z510 107),(R u107 Z510 107)⟩,⟨(R u71 Z1153 71),Z3927,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1744,(R Z2460 u64 64)⟩,⟨⟨(R u70 Z676 70),Z3415,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1348,Z4004,Z1348,Z1348⟩,Z1926,(R Z2643 u113 113)⟩,⟨⟨Z856,Z3610,Z856,Z856⟩,⟨Z1493,Z4084,Z1493,Z1493⟩,Z2130,Z2790⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
