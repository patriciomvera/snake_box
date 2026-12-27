import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2310480 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117660629778496) (lf 286739) (lf 286739)) (lf 12684992683) (lf 120410282221763) (lf 4501501008774590709802)) (node (lf 100615985488019) (lf 1499191) (lf 123709085556937) (lf 62129856946257)) (node (lf 2214846487) (lf 499741) (lf 6510321755) (lf 141304291655872)) (node (lf 56628540137507) (lf 9445602263833815416992) (lf 141302345474209) (lf 3211601))) (node (node (node (lf 368669) (lf 1884262) (lf 368669) (lf 368669)) (lf 7449600047) (lf 7315529805) (lf 132507057873101)) (node (lf 88520954929289) (lf 466999) (lf 423386749323591750) (lf 9445818464107210014928)) (node (lf 14966579351) (lf 69823350956063) (lf 53332690034719) (lf 3326221)) (node (lf 1035927981531660455) (lf 47833655337027) (lf 1941701) (lf 3187075))) (node (node (node (lf 1812111379) (lf 131956831289446) (lf 1812111379) (lf 1812111379)) (lf 62126769446957) (lf 5436465223) (lf 69826438324327)) (node (lf 102815008792731) (lf 101717107875993) (lf 6510288969) (lf 1007675)) (node (lf 106113677893785) (lf 140200686117047) (lf 140202833862875) (lf 3277083)) (node (lf 128104984289417) (lf 127008023044291) (lf 1071984270166769830) (lf 105564391079976))) (node (node (lf 10470228117) (lf 1080969475564880044) (lf 8781650092566125297862) (lf 140203907735727)) (node (lf 6241394717) (lf 855787295844155546) (lf 51133398278171) (lf 69827176415294)) (node (lf 11476983971) (lf 141300197744829) (lf 1843297) (lf 3309873)) (node (lf 102816082649251) (lf 119310502125705) (lf 132506789404841) (lf 126456051843126)))) (node (node (node (node (lf 1597587) (lf 131954281152576) (lf 1597587) (lf 1597587)) (lf 12684992677) (lf 129206509461699) (lf 130857723322538)) (node (lf 819742003801809042) (lf 252231819058266134) (lf 1008921229322191048) (lf 508967238012370992)) (node (lf 4228112411) (lf 105565801365660) (lf 6510321693) (lf 3195139)) (node (lf 96218610196643) (lf 6644359235) (lf 9445746397716005191840) (lf 3342685))) (node (node (node (lf 1679533) (lf 119861129461846) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 14027432139) (lf 16175177933)) (node (lf 6789122479188201341064) (lf 3825655849) (lf 122609976533143) (lf 9445818464106941382832)) (node (lf 35736342749209) (lf 69823216705583) (lf 69825498701903) (lf 3260687)) (node (lf 3837174995301750325256) (lf 56630687899719) (lf 1892455) (lf 102264782405656))) (node (node (node (lf 3422740499) (lf 139654083887216) (lf 3422740499) (lf 3422740499)) (lf 11216124835161333678124) (lf 7449731143) (lf 69826438324271)) (node (lf 120409073885339) (lf 101717040758936) (lf 123709622509769) (lf 8255266907)) (node (lf 864779649745649816) (lf 105015911309471) (lf 123710025162911) (lf 3195173)) (node (lf 8560118005452542083208) (lf 1035945575865450695) (lf 62129454243913) (lf 123156577386536))) (node (node (lf 47830836387863) (lf 417827) (lf 62128917192783) (lf 140203773485263)) (node (lf 10805813403) (lf 4362575931) (lf 4501428942383386017818) (lf 141304358756543)) (node (lf 3020234789) (lf 106115557171361) (lf 436900847076180048) (lf 3277119)) (node (lf 837765199746654370) (lf 8560226109437932765320) (lf 15638012073) (lf 105565599039546)))) (node (node (node (node (lf 40134926082057) (lf 123158724870216) (lf 40134926082057) (lf 40134926082057)) (lf 3288719403) (lf 1053955576194228418) (lf 7584194667)) (node (lf 1253401) (lf 104465954168998) (lf 6107619411) (lf 132507192107185)) (node (lf 6375858207) (lf 35738356244535) (lf 123160135155916) (lf 3178761)) (node (lf 127005338443943) (lf 111063963566275) (lf 7181492323) (lf 3342687))) (node (node (node (lf 647215) (lf 131955757547606) (lf 647215) (lf 647215)) (lf 12819226791) (lf 14027432133) (lf 62129856929895)) (node (lf 7969822190145161576584) (lf 532537) (lf 999917878962077846) (lf 1007667)) (node (lf 53330676293657) (lf 96111964126363120197550110) (lf 52232909938719) (lf 3195157)) (node (lf 101716705222823) (lf 113812943986883) (lf 495453140528414758) (lf 117657945423896))) (node (node (lf 10403111059) (lf 132503030849705) (lf 14966989007) (lf 132507192090855)) (node (lf 120409073868947) (lf 4501284810151336230954) (lf 123159866687688) (lf 8188166204)) (node (lf 2617548835) (lf 140200551833775) (lf 140202699612375) (lf 3309863)) (node (lf 58827831861283) (lf 3837319128084159971396) (lf 7584161865) (lf 139649252048936))) (node (node (lf 10256777031044749778962) (lf 3959840803) (lf 62128917192777) (lf 9372026984762366017742)) (node (lf 12684894365) (lf 499771) (lf 122610245001371) (lf 1153061708313116862)) (node (lf 11611185315) (lf 141300197695665) (lf 123710025179297) (lf 3195205)) (node (lf 4094009387) (lf 1663051) (lf 61030211084387) (lf 119859250413626)))) (node (node (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 3154468903) (lf 6241755211) (lf 7584194637)) (node (lf 3246879176145877778452) (lf 104465886920854) (lf 6107586579) (lf 141303419347177)) (node (lf 10671579287) (lf 35738356211759) (lf 1826911) (lf 3195149)) (node (lf 127005875298467) (lf 13758931139) (lf 7181459491) (lf 3342701))) (node (node (node (lf 1695919) (lf 128657893703776) (lf 1695919) (lf 1695919)) (lf 1450033) (lf 15906611405) (lf 62129856897103)) (node (lf 50029859659795) (lf 4362543129) (lf 6510288983) (lf 67076786634802)) (node (lf 106113677910173) (lf 106115691405471) (lf 69825364418591) (lf 3227927)) (node (lf 128105521160359) (lf 127007486189767) (lf 130857454854342) (lf 131951596797976))) (node (node (lf 1946361877) (lf 132504104607917) (lf 16040714443) (lf 140203907735783)) (node (lf 2214830107) (lf 103916399583387) (lf 1794139) (lf 69827243532351)) (node (lf 3422871587) (lf 1581121) (lf 140202699579599) (lf 3309867)) (node (lf 129204361732267) (lf 114912455614661) (lf 16175145191) (lf 1490998))) (node (node (lf 118207768879251) (lf 32989107339284) (lf 114912858317001) (lf 9372026984762097385646)) (node (lf 14832607389) (lf 532541) (lf 120960977551514) (lf 141304358904001)) (node (lf 56627600613411) (lf 9445602264933595545776) (lf 141302345474265) (lf 3162443)) (node (lf 7315234853) (lf 12175328513094859710530) (lf 4501501009324950700106) (lf 131953878499386))))) (node (node (node (node (node (lf 548883) (lf 123158187999296) (lf 548883) (lf 548883)) (lf 15906218155) (lf 129206375243971) (lf 131407546245291)) (node (lf 118208171532435) (lf 34638307581975) (lf 132505178579145) (lf 62129856946225)) (node (lf 4228128799) (lf 106115557187757) (lf 6241869901) (lf 141303352131776)) (node (lf 56628540203047) (lf 4765294659) (lf 141302345441441) (lf 3342673))) (node (node (node (lf 147339658756124) (lf 1917034) (lf 147339658756124) (lf 147339658756124)) (lf 11879702699) (lf 6241755205) (lf 132507057873069)) (node (lf 101715631349911) (lf 35737953558553) (lf 423386749323591702) (lf 9445818464107210014896)) (node (lf 14966841503) (lf 34638576148527) (lf 53332690001999) (lf 3162383)) (node (lf 1035927981531652258) (lf 56629748359235) (lf 15906414757) (lf 3219847))) (node (node (node (lf 3422724115) (lf 139653412798566) (lf 3422724115) (lf 3422724115)) (lf 62126769446953) (lf 6376005711) (lf 61030076833871)) (node (lf 120407194837147) (lf 106115288604825) (lf 53332287234073) (lf 8523833451)) (node (lf 123705863938201) (lf 140200686117039) (lf 123710025195679) (lf 3178785)) (node (lf 6789194545579406164104) (lf 127008023109831) (lf 130857387475110) (lf 109962437656616))) (node (node (lf 1237015) (lf 1080969475564880040) (lf 1712209) (lf 140203773485287)) (node (lf 4093878293) (lf 103366643761306) (lf 4501428942933745877066) (lf 69826371108926)) (node (lf 93469629776035) (lf 106115691323553) (lf 53332690051105) (lf 3162431)) (node (lf 129204361715875) (lf 114912455598217) (lf 128108608430249) (lf 128655075131446)))) (node (node (node (node (lf 1597603) (lf 139650862661696) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 129207314800843) (lf 129758144315562)) (node (lf 963857191877664914) (lf 279253966913847318) (lf 1080978823360118984) (lf 508966138500743216)) (node (lf 6375596059) (lf 103916332482716) (lf 12839366271999406604316) (lf 3219847)) (node (lf 100616656707747) (lf 13356277955) (lf 9445746397716005126304) (lf 3211615))) (node (node (node (lf 13691617436) (lf 123159664394326) (lf 13691617436) (lf 13691617436)) (lf 11745452199) (lf 13758980293) (lf 16175177901)) (node (lf 7969714099905612644488) (lf 3825655833) (lf 122060287959238) (lf 9445818463007429755056)) (node (lf 53328528793625) (lf 69823216705567) (lf 69825498701855) (lf 3293455)) (node (lf 97318121824421) (lf 56630687883331) (lf 61029808365607) (lf 105563317338136))) (node (node (lf 5570256915) (lf 11216124835161333661736) (lf 7449862223) (lf 69826438291535)) (node (lf 102815008776339) (lf 105565532782744) (lf 123709622509721) (lf 8255283293)) (node (lf 1008894837821505688) (lf 140200551866551) (lf 140202833862863) (lf 3227941)) (node (lf 8560118009301034123400) (lf 1035945575865442498) (lf 7047274569) (lf 126455112319016))) (node (node (lf 47832447000599) (lf 417811) (lf 53331750395977) (lf 140203773485231)) (node (lf 12684861595) (lf 4362575931) (lf 122610379350219) (lf 140754603065566)) (node (lf 1315075283132653602) (lf 141300197728441) (lf 436900847076180000) (lf 3309887)) (node (lf 1053937981860438178) (lf 8560262138234951729288) (lf 132506789159081) (lf 109963645616186)))) (node (node (node (node (lf 145138219417609) (lf 126457259802696) (lf 145138219417609) (lf 145138219417609)) (lf 3288719399) (lf 1053962173398221003) (lf 62129722712141)) (node (lf 13745439023113) (lf 104465954168982) (lf 5839151171) (lf 141303419363561)) (node (lf 10805829787) (lf 35738356244527) (lf 123160135155868) (lf 3211529)) (node (lf 127005875314855) (lf 178125984538690) (lf 6913024067) (lf 3178857))) (node (node (node (lf 148439304618014) (lf 139652339056726) (lf 148439304618014) (lf 148439304618014)) (lf 16040452263) (lf 14832771277) (lf 69826572574827)) (node (lf 7969822190145161560200) (lf 466985) (lf 122060220711062) (lf 811091)) (node (lf 10625612834976808796184) (lf 96114251527134608856825886) (lf 69825364451407) (lf 3227925)) (node (lf 97318121824393) (lf 118210990497987) (lf 468430992672604198) (lf 119856968712216))) (node (node (lf 84672462880915) (lf 132504104607919) (lf 16040730831) (lf 140203907735787)) (node (lf 837756402579759250) (lf 4501284810151336230938) (lf 123159866687640) (lf 8188035132)) (node (lf 2885984291) (lf 140200551833759) (lf 122610245099679) (lf 3162411)) (node (lf 10994520702001000833058) (lf 3837319124235667931144) (lf 7584161833) (lf 102266795671606))) (node (node (lf 10256777044239291965458) (lf 3959840787) (lf 12396644407632502292552) (lf 9372026984762366017710)) (node (lf 14832378013) (lf 4094124077) (lf 122060556427466) (lf 1153061708313116862)) (node (lf 11611218085) (lf 141300197695649) (lf 141302345490641) (lf 3211591)) (node (lf 7315234859) (lf 58829979623499) (lf 61030211084331) (lf 123157785346106)))) (node (node (node (node (lf 11275534473) (lf 1753174) (lf 11275534473) (lf 11275534473)) (lf 4228243499) (lf 7315497035) (lf 7584194605)) (node (lf 3246879172297385738248) (lf 1515577) (lf 1761367) (lf 141303419347121)) (node (lf 12819095707) (lf 35738356211743) (lf 53332690034775) (lf 3244301)) (node (lf 127005875364007) (lf 13758963909) (lf 1941737) (lf 3285391))) (node (node (node (lf 13825851550) (lf 131956428636256) (lf 13825851550) (lf 13825851550)) (lf 62125695688745) (lf 8707854109071898132676) (lf 62129856897071)) (node (lf 50031738707987) (lf 3825541145) (lf 5973401673) (lf 1040507)) (node (lf 106113677910169) (lf 140200686117051) (lf 105784551419033653416149022) (lf 3162395)) (node (lf 101716705222821) (lf 127008023060679) (lf 130857454854310) (lf 139648178307096))) (node (node (lf 1243008891927830546) (lf 132504104607913) (lf 14966972615) (lf 132507192058063)) (node (lf 6241361947) (lf 105015911211163) (lf 52233044189267) (lf 69826438225983)) (node (lf 3615787041520735256611) (lf 292768064666533936) (lf 140202699579551) (lf 3178801)) (node (lf 102815948431523) (lf 119310502125765) (lf 15638257865) (lf 117659958689846))) (node (node (lf 100615985504407) (lf 30789681315860) (lf 123709085573321) (lf 9372022478413690945710)) (node (lf 8117414157133615939732) (lf 4362575917) (lf 122060489179290) (lf 141304358772929)) (node (lf 56628003282983) (lf 9445602264933595545760) (lf 123709890961569) (lf 3195211)) (node (lf 7315365933) (lf 113813212455107) (lf 4501501009324950700074) (lf 139650460008506))))) (node (node (node (node (node (lf 141841429446674) (lf 126456722931776) (lf 141841429446674) (lf 141841429446674)) (lf 11879686309) (lf 129207314784459) (lf 131407411765419)) (node (lf 118209782145171) (lf 279253966913945638) (lf 132506252353741) (lf 508967238281003088)) (node (lf 6375612447) (lf 106115557187741) (lf 6241869853) (lf 3162371)) (node (lf 10846928735012546469922) (lf 5033746499) (lf 9445746397716005191888) (lf 3195229))) (node (node (node (lf 1417373) (lf 1966192) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 7315497029) (lf 15906726093)) (node (lf 119307817394327) (lf 4362543159) (lf 396364601467912214) (lf 8892402629997261095088)) (node (lf 8191210140627843104918) (lf 34638576148511) (lf 69825498701911) (lf 3211535)) (node (lf 1384489) (lf 47834058006599) (lf 1613989) (lf 92369177608216))) (node (node (node (lf 5570207763) (lf 131957099724906) (lf 5570207763) (lf 5570207763)) (lf 11215908654132681343016) (lf 7449747535) (lf 61030076833839)) (node (lf 102814874558611) (lf 105565532897448) (lf 6510288921) (lf 8523833435)) (node (lf 123708011454621) (lf 140200686117023) (lf 123710025162959) (lf 3211553)) (node (lf 8560118009301034123428) (lf 963883583378350274) (lf 1908841) (lf 1376296))) (node (node (lf 30238247673875) (lf 450611) (lf 53331750412361) (lf 131407411994831)) (node (lf 6241361941) (lf 104466155389082) (lf 4501428942933745877018) (lf 141304358887647)) (node (lf 1351717) (lf 141300197744817) (lf 53332690018385) (lf 3211583)) (node (lf 129205167055019) (lf 8560262142083443769540) (lf 16175145161) (lf 131953610063926)))) (node (node (node (node (lf 13020446866) (lf 1638472) (lf 13020446866) (lf 13020446866)) (lf 8707709976289488486564) (lf 129207314768067) (lf 130857655943338)) (node (lf 963870386419859607) (lf 279253416822489110) (lf 1080987069898670284) (lf 132507192107241)) (node (lf 4228112407) (lf 105565801250972) (lf 123709890977997) (lf 3227907)) (node (lf 127004935774371) (lf 13624713411) (lf 9445746397715736690848) (lf 3277151))) (node (node (node (lf 385055) (lf 126458199326806) (lf 385055) (lf 385055)) (lf 12819226795) (lf 14832738507) (lf 1080994218401956012)) (node (lf 7969822190145161576596) (lf 4362543145) (lf 122060287959190) (lf 1007715)) (node (lf 53330676293663) (lf 69823216672815) (lf 52232909938767) (lf 3326223)) (node (lf 101716168335525) (lf 56630687948871) (lf 61029808136231) (lf 109961363914776))) (node (node (lf 10134659219) (lf 132503030849709) (lf 14027448523) (lf 69826438291503)) (node (lf 120407194820755) (lf 1531963) (lf 119311441666201) (lf 7315628093)) (node (lf 1008911880453079196) (lf 140200551866543) (lf 140202833862815) (lf 3309861)) (node (lf 8560118009301034107016) (lf 1646665) (lf 7047274537) (lf 128654135607336))) (node (node (lf 47832446984211) (lf 3959873587) (lf 62127843418185) (lf 140203773452495)) (node (lf 14832345243) (lf 4094124077) (lf 122610379350171) (lf 140754603065534)) (node (lf 95119098552483) (lf 141300197728433) (lf 436900846807679008) (lf 3350935)) (node (lf 1053944579064430763) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 1523770)))) (node (node (node (node (lf 145140366901257) (lf 128656283091016) (lf 145140366901257) (lf 145140366901257)) (lf 4228259887) (lf 1053962173398212802) (lf 7315742797)) (node (lf 18143619768329) (lf 101167352037526) (lf 5839151123) (lf 141303419363537)) (node (lf 10805829783) (lf 35738356244511) (lf 121510666272924) (lf 3227913)) (node (lf 100617059360931) (lf 112713432342723) (lf 6913024035) (lf 3195245))) (node (node (node (lf 1433759) (lf 131956025983066) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 15906513101) (lf 62129856929871)) (node (lf 1269787) (lf 466969) (lf 1777753) (lf 811059)) (node (lf 10625756950164884652056) (lf 106115691405495) (lf 69825364451359) (lf 3277077)) (node (lf 128104984289447) (lf 127007083520195) (lf 495453140528185382) (lf 123155503644696))) (node (node (lf 1220629) (lf 106114751766697) (lf 13893198023) (lf 132507192090831)) (node (lf 981871590655615122) (lf 4501275802401721630746) (lf 119311374549144) (lf 7248511036)) (node (lf 6644080675) (lf 7084410014100092207262) (lf 140202699612367) (lf 3244331)) (node (lf 10994736874783114616866) (lf 3837319128084159971336) (lf 7047028777) (lf 105565330604086))) (node (node (lf 87421443301523) (lf 3422855189) (lf 12396716465226540220488) (lf 8855513644349823500462)) (node (lf 12684861589) (lf 4094124061) (lf 999920078253801626) (lf 140203706269886)) (node (lf 94569275629730) (lf 141300197630113) (lf 141302345490593) (lf 3227975)) (node (lf 4094042157) (lf 58829979607107) (lf 59930565173323) (lf 126456320278586)))) (node (node (node (node (lf 13423018121) (lf 1785946) (lf 13423018121) (lf 13423018121)) (lf 4228243495) (lf 5436448837) (lf 13429734148749316948012)) (node (lf 3246879176145877778440) (lf 4362543159) (lf 47834326425623) (lf 141303419314385)) (node (lf 14966579355) (lf 69823350956087) (lf 53332690034767) (lf 3260685)) (node (lf 819750800968704162) (lf 112163609419970) (lf 1908933) (lf 3309935))) (node (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 1695823) (lf 69826572574799)) (node (lf 10404224882845128286226) (lf 106115288719529) (lf 48934106505241) (lf 1007723)) (node (lf 123705863954585) (lf 106115691372719) (lf 123710025195735) (lf 3195163)) (node (lf 97318121808009) (lf 118211393151171) (lf 1071984270166769830) (lf 100066832859176))) (node (node (lf 86321931657363) (lf 864788446912544936) (lf 16040714439) (lf 132507192058031)) (node (lf 2214830101) (lf 104466222637226) (lf 52233044189259) (lf 69827176546398)) (node (lf 11208532131) (lf 292768064666533920) (lf 8265145767599913156766) (lf 3211569)) (node (lf 129204227498147) (lf 114912455614601) (lf 15638257833) (lf 119858981978166))) (node (node (lf 118208171548823) (lf 32988704571412) (lf 132505178595529) (lf 1974385)) (node (lf 1302559) (lf 4362575901) (lf 1810525) (lf 141303419248833)) (node (lf 56628540153895) (lf 9445602264933595480224) (lf 141302345474257) (lf 3342667)) (node (lf 11879686315) (lf 120410416455883) (lf 4058770143806306730026) (lf 109964048269376))))) (node (node (node (node (node (lf 1335443) (lf 128655746220096) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 120410416439491) (lf 130857723322570)) (node (lf 118209782210711) (lf 279253966913945622) (lf 132506252353737) (lf 508967238281003056)) (node (lf 2080595991) (lf 105565801365676) (lf 6510321741) (lf 3187075)) (node (lf 10847144907794660253730) (lf 5570617411) (lf 8302034753247350751392) (lf 3277149))) (node (node (node (lf 1679517) (lf 2080894) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 7315628109) (lf 15906726061)) (node (lf 119309428007063) (lf 31339772715033) (lf 423386749323493398) (lf 9445818464107209818288)) (node (lf 1318945) (lf 69823216705591) (lf 53332690001951) (lf 3244303)) (node (lf 26940786663433) (lf 56630151028807) (lf 129757942939812) (lf 100065759117336))) (node (node (node (lf 1812127763) (lf 139653681234026) (lf 1812127763) (lf 1812127763)) (lf 11216124826914795126824) (lf 6375989319) (lf 69826438324303)) (node (lf 120407060603027) (lf 105565532897432) (lf 5973286937) (lf 8523833403)) (node (lf 123708011454617) (lf 105015911309487) (lf 140202833862871) (lf 3277089)) (node (lf 8560081976655523119240) (lf 1035941177416278210) (lf 7584161895) (lf 117659019165736))) (node (node (lf 30238650343447) (lf 483379) (lf 62127843434569) (lf 131407411994799)) (node (lf 6241624093) (lf 1548349) (lf 4501419935184131276826) (lf 141304358887615)) (node (lf 2751766563) (lf 106115557171377) (lf 53332555735073) (lf 3244351)) (node (lf 129205167022243) (lf 7969930299079227113608) (lf 16175145129) (lf 139650191573046)))) (node (node (node (node (lf 1122313) (lf 117661166649416) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 981897982156300482) (lf 1941613)) (node (lf 963870386419851410) (lf 105015642742935) (lf 1080987069898670280) (lf 141303419363565)) (node (lf 6375596055) (lf 1564735) (lf 123709890977949) (lf 3350935)) (node (lf 100617059377319) (lf 13624729795) (lf 9445746396616225063072) (lf 3318163))) (node (node (node (lf 647199) (lf 128657222615126) (lf 647199) (lf 647199)) (lf 16040452267) (lf 15906480331) (lf 1957999)) (node (lf 7969822186296669536392) (lf 4362543129) (lf 118761685827734) (lf 1007699)) (node (lf 53328528777241) (lf 69823216672799) (lf 69825364451415) (lf 3178773)) (node (lf 92919941079177) (lf 12027664488512367419458) (lf 495453140528414790) (lf 1245208))) (node (node (lf 10403094675) (lf 106114751783081) (lf 14027448519) (lf 110620845065368920025317422)) (node (lf 120409073901723) (lf 33539064487963) (lf 123709622395033) (lf 8188166236)) (node (lf 1335331) (lf 140200551866527) (lf 122610245099727) (lf 3227943)) (node (lf 1400875) (lf 44535120453641) (lf 57731273269289) (lf 131952670539816))) (node (node (lf 47832447049751) (lf 3691405347) (lf 62128917192781) (lf 140203773452463)) (node (lf 10805813397) (lf 4094124061) (lf 121510733373595) (lf 140754602934462)) (node (lf 11342749859) (lf 141300197728417) (lf 436899747296051232) (lf 3178821)) (node (lf 3020251173) (lf 8560262142083443753096) (lf 1925227) (lf 117660227125306)))) (node (node (node (node (lf 145140367032329) (lf 131954818023496) (lf 145140367032329) (lf 145140367032329)) (lf 7449485359) (lf 1679437) (lf 7315742765)) (node (lf 18143619751945) (lf 855785096552431766) (lf 6107586627) (lf 132507191877809)) (node (lf 14966595743) (lf 69823350956091) (lf 123160135041180) (lf 3178765)) (node (lf 127005338427555) (lf 13490495683) (lf 7181459523) (lf 3309933))) (node (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 8781505959783715651750) (lf 14832738501) (lf 69826572574823)) (node (lf 50031738724379) (lf 4362543145) (lf 53332287348809) (lf 679987)) (node (lf 10625756967207516225564) (lf 106115691405487) (lf 69825364418639) (lf 3211543)) (node (lf 101716168335497) (lf 118211393167559) (lf 131407143297191) (lf 126454038577176))) (node (node (lf 1677893651) (lf 132503030833321) (lf 14966972619) (lf 132507192090799)) (node (lf 1286173) (lf 4501284809600976371738) (lf 123159866572952) (lf 2089087)) (node (lf 2886000675) (lf 9371810785588483047582) (lf 140202699612319) (lf 3260715)) (node (lf 102816082665643) (lf 3837319128084159954952) (lf 13282160193960348811304) (lf 109963377180726))) (node (node (lf 100615582834835) (lf 32989107339300) (lf 12396716473473078771788) (lf 9372026984762365821102)) (node (lf 14832345237) (lf 4362575917) (lf 122060556427418) (lf 141304358904033)) (node (lf 1368103) (lf 7121298999747529801888) (lf 123709890961617) (lf 3342663)) (node (lf 7315267629) (lf 12175256455500821782594) (lf 59930565173291) (lf 128655343566906)))) (node (node (node (node (lf 13423149193) (lf 1835104) (lf 13423149193) (lf 13423149193)) (lf 7449468967) (lf 6241787981) (lf 16175177963)) (node (lf 3246879176145877762056) (lf 3825655833) (lf 52232641372183) (lf 141303419314353)) (node (lf 12819095703) (lf 69823350956079) (lf 69825498701915) (lf 3293453)) (node (lf 1035923583082487970) (lf 1630279) (lf 1908901) (lf 3252619))) (node (node (node (lf 1543675923) (lf 128658296356966) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 5436465227) (lf 69826572574767)) (node (lf 10404368998033204142098) (lf 106115288719513) (lf 5973401625) (lf 1007707)) (node (lf 123708011454623) (lf 106115691372703) (lf 123710025195727) (lf 3244315)) (node (lf 128105521160357) (lf 127007486173379) (lf 127558852591782) (lf 102265856147496))) (node (node (lf 10470203538) (lf 1080961229026328744) (lf 16040845519) (lf 140203907735759)) (node (lf 4093911069) (lf 104466222637210) (lf 52233044189211) (lf 69827176546366)) (node (lf 11476967587) (lf 292766964886405152) (lf 9371954918370892693662) (lf 3244337)) (node (lf 129205167038635) (lf 128107668906183) (lf 132506789404873) (lf 123157516910646))) (node (node (lf 118209782161559) (lf 32989107224596) (lf 132506252353743) (lf 62129856946281)) (node (lf 2214846491) (lf 499757) (lf 53332555817037) (lf 141304291786976)) (node (lf 56628003266595) (lf 9445602264933327044768) (lf 123709890896033) (lf 3178833)) (node (lf 11611234469) (lf 129206509478091) (lf 4501501009324950503466) (lf 1572928))))))
set_option maxRecDepth 524288 in
private def p2310480 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1acc252489d857a239c148889d0c5e064c4108637104a096c24d80630bd627743d789e5103e134c15a89e293cb1bf424386a893c7149425184a70d5e0e7c4ef8127013a15b400789e188c60fb24efc37705ce0c1418186d10056183c24186a493bb17ac15e88e70522063c0c589dc93b30e5c1f4489d857a0a440c988210316063c4738063113a171442985cb04b620344ec898093bb01dc00c89bb001a00ec1d8839708fa0fa24ecc52513b2207c0a286fd090e276e47686aa9303260436e49d7872e0faa44ec29102ee275c28c852f103a16c42da85910752208c40689db0076033c04082e5113a13ea4edc40b09f60344006839710c9276628c85250a5e207c40e86fd06f60c14181802b090a14342c549d78dba1ab435785b1094605dc0318296885f0b9416e80eb085d12f63e28191104208ac1198177097a209c31b89d8897b1f140c88821045608cc107817713b218e44eb881b075216cc1ea86b30d6a129425e8285021a004c01989a90e21275e119823113ae1bd24ecc6850b62183c2c886091045275e2a3881f13ab154440e851913a714044bb449f8b6216d435a849f051123b631588ec8dab1b4436a86bf0d821af427e881d0fda208c27b80cf110527460c98290939f21ac36f83170fa927360cc829893970ee42df49c98752129a4e3c5090da6037c2b549c5865e270e29c86e0897b01ac25e84a493830d2445049bf8d6209da1b0c36b06c20a424dec4710c621724308868493770cfc03d829293731fdc1758806936f10d424449b58cc20d3437649b386a61bba4d8c26704ca1f4a4d6c03b113626b24d7c353135b156c37749ab823e12ca4d4c7a10e45269e1c68410934b1bd4375833b0e05268e1338276911b099444649518d7625424d0c6bb0d9d267e121868a933b1b0c36f499b80120f0404484b2933318bc30449978112265602882de93271b1436e4991831a16ea4c7c3170dbd263631b86dc93170a0c2da4989850e226414249878e4e00ca4c2c3a9094924d635e8934930712444b249818d5e128a49bc6c1126d230636088c092ff0d2c376497d8c6225ee2c885ae92f31a042b4497788e213042b4497584ca09da4b9c96f0d0d25c614285b1061e25be31786ec92db09ac24c86b892bb1b0c4ae496b82fa16c24b4c07f057e02c24b3c2430351259603584a292c7090c34349618c5e1a924afc4fd0b15257631986dc92b704ac2b6495980460fdc184871692af06642e14955833216fa4a9c6410b5d254629286dc929f11c4342494d88e21a2a4a5c3a90b65252632085b0928f124c38349458f461c2243ec87d0065250e03582889283099414349078d861904483493f8562099c1748276927b178c2dc493b8e2e008a49cc2e70da524de17886d2926b18443674875832624a242ec85d0e311c1e383887492670ea4250493186820dfa497c2f90da524b6019864f0e561e3c3ce47798a06141401143098f421de2183c309004a0c1a474c48511d124ae32e81970b7524a615e8290921b0f0c4864927886e0e72491c3c1124616e4259865d0cb62496043803a9247002c1e085b90b7e19740ce49218cba1aa204fc011013d247e08a811f06f924761de83909237116422686a88de70d0c33086f29233197c23e86a8922f0b0c0a380b0922b0ee42dc48a38cba228a489c5df0b75244611981ca921f064c14a490d8cb616e2485c3bb095d2426132827a920f0c7436f4905863a1b82481c03306622406394879b0ed123fe0bb85b491fb16442e388d5875216ba3c8c44311a91cb63c8870f80661c3c39648fb85e20b4a47cc4710ad923de248851b09c923d61c583c691e7192c36e48f18a3215b2477c0d105c923b6314802a91d7187c35246e38a521b8a474c6290d55239e19a829291cb064c2dd48e386960b7a470c5250dc1237e2ac88dd8cda1baa46dc3bb0b712366118803a91af14a42b688d5888a1b72469c4c90959234629e84ac919f151c377473b8f421cea466c6e108961b7a465c55900751cf63d1873c91930dac16f48c78942112436e48c58c7a1b72461c25b06fd230617586d2917f153c20584fa917b147c37048bb8aa612ca45cc6370dbd22de2a884b2916b140436948b3874e16ba458c033087a00ea457c3bb0b7d1dd63cf8774915b164435c47578e821e6c3ab48ab84ce0bc413b48a98b26124c35c48a78c32186c01148a188ba2282452c1e70c19228e32d803a914308d401d489f81920344067889f001a076c0f0802b07fa00ea44fc0c9019e1004203802b03ae00ea44ec40d03ce003244dc34f069a00ea44cc06f00da225e0c0818310bf217c002489581820b7a449c34f0ab61bd2448c05504f5223e06884f6911b01ac143488b82fa0a12444c4390c0d221e2ab8555007522161a682e4885f1824306820b085e00aa441c66b110319a401d487f8e321e8c3a2487d8e4a21ee011870b8e161c6243cc191046d21de31885b090eb1c140024873800a008c38287a10e2d21c639187a10efd21be205886d8aaa13ca435c3270dbd21a617c86d090cf0eec25548658762218e203839090c30b6c27b485f80661c243d1872490bb1c2c42dc725006521661c6860690af0fb41f58431091921560c985be90a720842e3882490a3214441584c1101d214625c84bb1021213e3eb84bb0fb5213615082b10fa9212e40d84b9103d) (ReplayFast.packedGroup 6 0x9942f480190152015413d8165039228bc0d1804f00120e5c1da805f07d216e40138453091928be0b082dc945b07ac16e4a2b922218dc5158820809f013c0064a2b903e149448884a70c5e0e7c2dc49ef8dba1abc25049198d7e2462071c0810fb2215c2f4826501c60b9c4f74a2984ca27dc0e640e381021f6413285e913e6215c24d8377024e23ac150800f039a072c0b2817302ee09dc13d828901c601ac03687af00b60504399802b0f3e105c38d8a2785fe008a2e0c5c1104127be150827713de05940bb81cd05120064512c06b0f5d003e00780190f5e01ac155809c93e7020442b849b144a0db44ca89f3011d289604087d904ca17a4031885709360a841448177039627bc00c8377022a023244ec04d1139288e1bb8995022a023a501c6630de9244624d881f109614944c0485781021f6440d885710420eec2f185bf0b7205dc0c8862f04ca0a8450f8911104e0a240318a030965287e14480630966287c501882694430de41bf8305022e052a50fc6e51411282e0bb8288895f178c1dd84cd0032072c1f68191095e12ac03e84510075215e40d80810fb2069442b85e904ca0a845058911104e28541bc837b0472096c12a88250c6e1a2423189c90f5e27fe15086371436099435d86df065e0cb44ff4a1b830216542d849c98bd2133400c814113920fba50ac2e7060a0c0c13b802b02ca1aec1cd8a1a92231bb43778a0f0ab200644d6824f1221282e04087d9079a285411c825b104a282c4138637143b1a1c344842110e3209c37f86bb0ac21b7436f879108e6044419688709417096c4128375049e17a4505860f0c22208c50486e5110612cc256812501960ecc1ed800d02de169a50ac5e901021f6413282a1142a287450f88250dfa275c1738305060609dc476802b02ca0e6c2d34a1f904e18dc33e86ff0d761b7428c88d2943b1ebc2f480810fb20a841328359059a1b5c37c86fb104a275c1738305060627bc13b802b02ee05941cd8289050a019c50b85b10d5a286e3688a198c1e169a50bc6390c7624060198901066528562668019015e02c402a837504f605940e64a1385ce0c14181802b0d76120c368860f0d5528464ee82de941f1bb4377845f0ab6151c4d6824f06f20dfc182814a941b190436e487190e200ca505c239049e1a1c3178a099126232c37a49938a3e264a501c5191406264c01d8a078aa62072502c1e705b9280e28c854f132620724fdc45f0075275e16f89dd06ed224628c86dc809f013c16f485781021f6440d81a500c617a41328857104e2244150828705120cbc19681770302275c3d789fb047227fc500c25b104927fe35d86370d0e1a2430d879100661c943d189fd8e321d24453816b00b209ea4fdc379038a27e617389f782ca09da4ebc5e900fa133400c807903960724127816f007600341db89d6912317a404087d904ca018c44887af053e0a240bb89f6912317a42668019054209941448177039607241ba8165112202ca42bc5e910ae1bb4377855b0a8e15644d6824f04660de41bf81cb060a02840a5485781021f6413285e900c61bec37c82a1051205dc42b89f793de27d64ca808913e7046416f49ef85ce0db44f74857904a01f4266801910ae072c37a82390c5e220c34389f18c22208a42bc5590952215a4f7c27702ca07124cbc11506de265a4f6c519095527ae35e86bf1046207444189e98aa21bd24f3c487028a276a4eec11301d2052a4e4c39b0055246e00c8147099e02c2475c81b096a212c25f87af0032245a43fc9dd0b5d0ec617386d081030af4148818b031e239c04084b510fe206c42584bb097e20343d78077003226ec0a3800d016600ec1d8847b07da06d41bb889d860a017a43fc4b500fe021c04287af0076003426283bd103e151425540818102206c15e8291031e239c043803b0316021400683bd00fe1ebc0c9882102ee018c1ac88eb101a00742e5889d104e246c317845908be16d42d884ab0d5a164426b86df0dba0e44411856102220e6432a859d0b4a209415a81cd04720954343868900560f3c06b809d114e21fc09b491b857a0a440bb81931042239c043818f00762274413818b010a00341de891b0b62164441184090c0e16841c8491b857a0a440c588e7010a00340c780870076064c41086370c82209441184090c3e181a475c08110360af4148818f11ce021c01d818b010a00341de819311d61714429825b08fa0e5c1c883e508b2246c20384c90d4a1be440e881f0c1e209c36289198a021b3a475c2bd0522064c410818b0102206c0c788e7010e00ec042800d077a24640bb889d104e16c431788ea92331644411839708120e42475c2bd0522063c47380870076064c41086370c822094411825b0bd611f4475489d8ab227a21cac6ed0dde117c090803a8103227441382bd0522064c410817711ce018c040880d0b960ea44e485190dea18bc2da4081913a209c15e82910326063c47380810b8a214c37c825b06fe246408a803a8103227441382bd0522064c410818b031e05dc473806313ce0464090808111c60b9437a800d060a0c0c317802b03d616d42018395073e0e424f3c03b13ce27a637a862f110616c42c8882293cf14642aa84a313c7124440e489d857a0a440c9882113c6172c44e880c93c70af41488193104205dc4738063113a20341d485b313bb)) (q (ReplayFast.packedGroup 6 0x184436840dd81021f64007880d103e130423881a513aa1bd431786850d12184430d86190472208c33188831042286c13282a106e20b9c13b827902d61d343c7871f0046142406e856e86e30ddc09d811509ae12b20d8c5011039068e35184350d51013e34386d105fe0912007c04f05861ebc04087d904ca003c0d28359079a0a6c0d18827036201ac25f8287051205dc196832f013612fc1b889808137149429b80330e521c8c3cd87a10e8e1c4400b809b013a016409b4371897e0dc441085e3025d06c6027829b01021f6413281a506b20f3416187af001e068c4138871103612d441085e307761c240d885c109921d3a0d8c1b10b7d12d60d280810fb2013c14d82c3001e12d4412825b0bd60d641e687af0346209c50985c1090e1aac307870505ce1c4e35d86d08e0b0df40a288ec896b206c38481a506b202043ec83cd009e0a6c16187af001e068c4138265143612d4438885709921c4c3af85af0d5a164c36f82830e0a049c4ff823906f921c62f48a1490af0d643d781a3104e27fc11c85c0896b02043ec804f053609940d28359079a0b0c3d7800f0346209c38484b5098a207c2f48a150ebe16bc35686dd0a3227d4256475f873e1d3e3a789ed0db91d3e3628727903a14f425547138b6212c435688908e1306941ac80810fb20f34027829b05861ebc00781a3104e18bc1b88821077624f21b8c62f0c8218dc411882504b617ac30f86a2834709944b781a3097e01ac1448371050d1c1604e8099002e015c38986d5928a00122e0ca1106f90dc603586ed0dde14644b284a709261254248881d110e19bc4108a1b075a001444b870502061e8404e8711002d068e132896f10361bb437785470ab615642a8881f110626b440e8823041e198433786c9104a20842c88971030222b44b685af092e001438687090f3e1e8c3af8773075e11a4342868903ee0912007c0810fb2013c13282c30f5e0a6c1e68359034a17a41b884bf00d60a24143821d001e209c19781a31302244429b86fd0066209439188570f42186c30c875b10e2091434441a382ee18bc2e0400f809e0a6c04087d904ca0b0c3d7837100d60a1c14484bf09360d6416686f90df6209440f84d3034609940358287051208740bb85e9034a003c41085bb0dca198c4f886d4801f099403582870512087425f85e9034a286c43f839f07560eb43938965092a225c081800f13c215b2393c6d70a32149c37a83330daa1d943d1897883471be441286d702ee17a41ac862f034616ec4104371809e0b0c3d780810fb20dc41b5829b0bd2206c3938265079a06944b988210e9e209c4f788250dfa207c35d84c50dba1b7c2958529065a00cc4fc872305061e8438880170136015c44b85930b5e0e1c35c49ef879a0d644f749f9851216c42da80630d5a0e7c36e8519096527be4138a1b04ca1aec4ff86df042a215c30d89eb92f209143d1875c90af209c35d867d0d0a215c36744b1851216d4031839f09611d3e1ac86f90df620943a7881e92e717a41dd85bf02ee064450f474f84ca286c3a78177030625cc37286d50c361844411888301fa25e43d187250eba00cc12284690d1125e630d89fc92e7282437a82370aa2079440e88230ecf140449a474f94361b5c16682890b620a142da810d00ca164c1cf80050e1a1e7c50f8767041e0cca393c62f1236209c3a788250e4e225631786411046187c30481df0d4a0794241847d0056225401d491b8c5e1be437d88930dea209440f89eb0a321544262881d0a0225e436746d58d0e1a1436a846f06020bfc458c2450e17008c385875c8b831b6c253839f0b5a170242bc41f10e11d3e31786370e4f236c4104571842a084c14241bd83ca0b72071c1651431013e393825b104a095411c80810fb2038c3d7829f04ca17a402788570ae206f4007812706f60c14015839b142a169c413860f12e515c61e681a501c61ebc42b804f097e02043ec829f00d609942f4828902ee07240b2827705ce0dec093809d002e1c443d08723050e0874393825b104a0954127823906b215c44138a2b065e04fc45845718f5e12fc24d86ef145a15c4269472781021f6407187af053e215c2f4804f06f20dfc17381271452003e25f800e872b0b9c16e40e3809e227440f801901021f6413285e910ae126c51882a10516096c1278255104a0e540718141027600ac01d839b08f20fa41cf83b908ba208437688270c6e14944f740e386f6038c173805504f10a2e1bc89f90399061e29c86db00660a2c143872704de1e7c3a78186913b006444e891a94630064425889d11d5287631785bb0b7205dc1cf82890d6e12921cac04f0032215c24d8063072a209c44e884b122228ac31b85e3104122762678147016622741bd412f8c5e1b6c09749f3873e129a097c4a7073e16f2071c0190151013e4f980810fb2215c1e681a501c608e412d88250bd20994150804f104e04bc3d7806b051205dc4ff88210b7618bc50e412f92361bfa027c0810fb2215c4f980e3049e09541b6849b11d60a84132825b104a0dd411c8359059a1b5c37d881f009e1ebc269806b05120a1c10e8a2d001e04bc09583330eca1dac3d1878f0e321cac45380330d0e11143454a2d82ee1b5c2f482cd039205bc51888210b76198c5164a3183461a2443f8463073e0fb20d1ca170b5a0444253404f8fb2) (q (ReplayFast.packedGroup 6 0x2043ec800f101a037416187af098e1c2440f88cf10361d24248881d0a821bba3a4c9650a321bba384c00f101a209c06e82c30f5e131c04087d90536013c132896f003a06942b08709104a096c3a4881b00d60a240bb85c105ce09dc0b281c70bc220843aec3a910fd1d2637789b50ab226b2384c2650f5e0d6423886850d1207dc2b882450eba1e8c38c839380b2229a06ec04f01021f6400782a101ba207c467881b038608e4500896f0d0e184441186ed1106153437741c384ca0de41bf82e7028e09dc3d7801d02ca01ac50581c281bb013c007880d09820e4c30780dd104a096c1bf81270e12206c3a4862f0ca619644b9c823104223c61d4897a8e931bc4353851908c615b2384c25b06fe283c09d86ef136a232a06ec00f101a02043ec804f0982158406e881b0e121bb21c9c00f101a13040278393104a096c1bc82e70da21af441187178ca61bb21c9c471129a1a1411c862f06fe1bc409388f0809f02043ec800f101a013c412825b0df21bf4413881f07260a6c16187af0acf159c2d6c6bb098225b413284b1034a16b436f86dd065a14a401987250f461c643a489710da60bfc0118421084a15bc1eb8095012e0a2413d815102d516b613286bb098212c4412809307a214a422284490ad20f54366809704f10f46132821f0c5e183c35d896d104a00cc392872b0f461e3c38c879d12e21b4c2f382ff0d4a008c23184250c2a15a41e8864f0db616b414245678d7612c438587170f421c8c2b386df0dba0cb429480328acf1aec260870b0e2e1e8439186cf04ca12c43178093043e159c019864b089220841ea85e1012a282c2dd439381021f6402788250df2209c37e881f0d76003c40684c10962096c1c986df0dba0cb429480330e4a1e8c38c8265054225b438589710da60bfc01182e708420ddc093856e92e3141c366802303f209da1c9c0810fb2013c41286f9104e1bf440f86bb001e203426084b104b60d6413282a1043e25b4049812706ee0b9c36886d304f209dc283856703f2008c38b871d0f421e6c3918747006604cc224809707a9024e35d84c104ca0a8410f862f0962069446b80330e4a1c8c3d187a10e321dc4388870b0c1e179c35284630ada15bc36d85070d9a0e0c14382790126004a1c1c3d507ae0e0c1c9496d8a12246e18086d28e171b44367830105fe141c011421f8442087c14244b1865e017e29586e0809f02043ec800f101a0d640d2804f05360b0c3d7826500be12c440d806b050e0a24196832f02ee1aec02c89010dba1c2c29b891790ba229a480c06b098e18dc41085dd025d12c602f800f101a013c16187af01021f64132829b06b2069425886bb097a1d3e36f832d065e1c2c30d8059114e1c5c38c87a10f461c8c3ae8033048a119c344405980b20c0413c44bd8c6e1d3c44c44b18dae136a1d8c32d10f9017e007880d009e0b0c3d784c701021f64132829b06b20b3441386fb103e11c402f881b00d60a1c144821d0762149c2918900876315b4253812b074a240202fc00f101a1bec40f8471009e0b0c26b87af01021f64132829b06b2069448d89d50d121a1437a81f70c22208c33188210962286c0c189ea809f02043ec8359034a12f441383b11036017c35d89c50dbe1b74196853700661c9439187a30f421c643ad804f114e1de613282a1030f0c0448886d280bf02043ec800f101a0ec440d84bd104e017c317863f0c7a18cc41187790d76271401987250f461c640c3823904aa245c30788a70c0e035c015842b04ca0a84180894593ee169a48bc6bb0da21a2c36780e708da289a0c3c63d0c7e02043ec800f0d76271401987250f461c6431b8187028e0ddc15082e70da21b4c45382651223039413c4187901a12ec0d287af003a01ac15581cb030e05dc4b286b705111de625e84db8cfa1bfa24fc87100750ec602f84bd104e19f437f88990ac21aec24d80810fb2003c40681a50762186c13282a10dbe1b74196832f093e15d411c868908ce00cc39287290f461e6c38c878d114e14ec18087790da5127e28c860f05ce0c1418186d3093e09dc01584fd02aa059435c85a709b610ac454c4f310390ec602f84bd104e19f437f889901020ec411c868687631aec1d88574913318bc31b88210b7216ec1e183c10322063401d800d0a9204fc065889181060492438c58305bd1d7e2b6856f0a32147c27e881d09e613dc44f842e893f186c369827704f205ac072874d093e229a385c6d10d0a013c18082ff08da1c2a38fc023093f1e3c38f405f897a209c35d80810fb2003c406805f103612ec3af86dd0a6e1774410826505420ea4454849f113221fa1bac52f03831244250405f897a209c33e86ff0ebe21c411c837506da07042ee86bb01021f640d2882113fe1ebc26589170166265434486dd00be118c28c80f70b0d21c625e88270cfa1bfc3af86bb01021f640d2857505ce0a8413288578da21b4c13b82790c36039445385dd0e3620843cf8a1b0e9605aa3afc6370e9f17744104583819600322bac3770aea160c0a38997095912f604087d9001e203437d881f0982037440d84bd0e1311c431786850c22208c3318821075216d42d7887f0d66164c2508523113112f604087d9001e20342608471034a1bd428c89770ada1404093881d110e093c1bb82a105ce12f411b81e50e0b208c25ac6bd06e3) (ReplayFast.packedGroup 6 0xdf42e2882110a61a8c30f88230d7a16440e14099801e026412d882509b60264007836f0b8a0db40df436f8132096c0a0c853001d026606e800f0b8a026440685d10b96209441086f90dfa209c40f86bb0dba254428c851f1036207448685bb0b7205040c8818d07820dbc01d800d019e22420a0c6bb0dba254428f881b103a24342dd81910076033c16f409981021f6400785c50132209c0a0830506d60dbc18182a100561aec4ef8387104e1aec17385c5104a0e9c1f1c37110450e9e1cd82e70c4a169c2dd81af14510e1e2e28853090623b435241418282003c2e281bf8b7606441d341418132209c04087d901ba003c42986fd103e1aec0a0829b04ca25b436f86dd09620cb4294851f0066207439287a30e321c2c4b8860f0da60bfc011861510460b74303889f05bd050635d800f10420ddc42980dd0b8a06fc411859103861a9424181408387183c47680e905c2073c2fd414186ee1a940e18173028200aa0e1c1cd07c6169a0dfc61f05ba181c35281e503be1134241803b027200aa04cc00f0b8a02043ec86f9104a02641738305060600ac15081bf04ca0e6c307894481bb003c2e2862f01ba070c12d8255104a214c2e886ed101a209c3198823070e0c14015839b0c4a169c0d585ba870f093c1c3462181d20dea26dc5d11019070e00780dd0c5e171426d8305060600ac0d188250cfe0b9c37681c289b70374317800f0b8a0df426d880d0b961744410882503461a8c35488ed028a122422785b889b7003c2e2862f01ba0de416184db0b82279441244db801e03741bc862f05861bb441384db01021f6413287af053617142e08899103612fc0358289050e05dc09744db8c5e171441088530c821a8c30f882281bb18bc00785c501021f6406e882504b6136c173830506060a84015826511da1a94218894489b7037441286f9104e1aec04087d90dfa207c12d862f001e171426d83cd0c420a6c13284b1043e1a2c32788228d171aec4b6864700661c943d187190bae1c2a327c61f0c0e1a9422684290911188600780dd104a136c37e881f0982172c37c88270d7602043ec825b06ee049c13282a112da12c446b821f00661c9439587a30f1e1c643ce870b0c9e175e30b86150045136e40680dd104a1bf440f86f9104e003c04087d909b6208c32086490c8e159e35d81a5096200cc39187a10f26175a26dc62f001e171426d8567104105060a089d68acf0b740f283a689b7037441286f9104e096c00785c511290376317800f0b8a0374127836d0132209c31b86331042208c2e88387101912f61cb8390874f16ec2dc8a2f05050e1e16e81e70b720a0e1dc83b5093d0376007867f0c5e037417381bf03871c4c41341bf8cfa003c2e288530dea16ec0c88887103a1afc36840dd8c5e003c2e280810fb2026441386371042037444c881b03860a6c16187af097e06fa0e1c00f0c5e02644138637104203742e8880d0b8a226440d80810fb20ddc511814711d61ebc15081bf80d6287206ec4db013319f400785c510a6174440686f50b7616e40c883b90076013e08e82de8027124440d400f897a070c412825b001e203400982c30f5e02043ec829b01ba013c35d86dd0a32159c40f809905ce0c141b483030da600ac27e84850b15026604087d9001e203406e801305360b0c3d781c3104a096c25e8567103e131c35d86df065e013c1be8127028a04fc04c88ed037d026613285ad1046228c4108591115a16c42d7838705060e9c44b8057013116b632b8655007506fe35386a3090a11fc0df802b0076075c10645678ace209225ec62f0386209412d800f101a004c16187af01021f6414d80dd009e1aec25e82e7060a0c0c368802b0c1e16b43538485103d12f631781c3104a096c06e804f001e203404087d906fa049c049881f028a04fc31088210c8212f441146218bc21aa40d186a308fe00ac01d820310f112f614586a705ba12140ef802a85171884311802a8387003c406801305861ebc04087d9053603741ac81a50386099435d874e83870374007880d00260b0c3d780810fb2099414d81c3103e0a2c25e881a851701ac143828902ee24020e1c6bb0c7a18fc3af84b110ba1c2a009c04f01021f64007868b103e004c412825b06fe051c00e82650542179c145401381ba02043ec800f101a004c0e182390d121a1c23387718542099435d86df065a0cbc01987250f461c640c388a68727039436941c3802602043ec80dd05420994345881f009e003c0d2837906fe0b9c0a3801d0d76215c14540138d16207c0e18255049e037431b88210c7a18fc04087d905420994027800f101a069435d887f0d0218642ee8899103612ec4e280330e4a1c8c3d187a10e321dc4388839300260e0a43fc6bb0c66208c31786d105ce0dec0a2813f005600ec1ff86250c0d070e06e8637104202043ec82a1009e003c0e1881b0bba2262345c0dd009e02043ec800f101a1304345882504b60de41bf82e7060a0c0c093802b04ca0a8404982770d761b4420b81f9096225b436f88d707611d264d480328d1702043ec800f101a130406e804f08e20994150868b0d0a1a2411c857106fe049c2b685290ebd1a2e04087d9001e2034260847101ba013c317863f0c7a18cc411874904721a2c3afc6bb096225b448b474986fe049c3af4709840607aa06ec827009e)))) (q (q (ReplayFast.packedGroup 6 0x65c2e1473183ce0a2c304472b8516181a394c5df0b711c9636086bd0fed1c8e2c88948862f0c5c19387d48e43211c42488430e3b18c42fc471b8d821aec3fd47198e32130426387b48e33204426287ac8e2b048404746f38de620ac25f87b48e1b0214149470b8d7e1b043f8470583fa1822379c4b9098a1ec224ec6b90b661274144467782be19da34ac40d072119fe30382030c1919de0ff8174835f088c0d740238eda008a019c78f00650e9e3cd83a686db1e6c1b640058f3e0012301c79f0e95175e3cf87388b831e7c39945758f3e1c522b3c7a30f29136e3d18784895f1e8c3bd447d8f461cc221ac7a10ec50f463d0875280671cac01943a78e5200ca011c72100450e1e38d802286db1c7401140058e1a00121b4c637142d0d9631888fc85070afc4dd42618df21bca0e1c6c710d506de35d8868836710ac4d341af83fa09820a5c0f90a2e045e014830c8127006405840818786170a007c00f0676209c18786bb0dbe0204007408d8b1616140a384d48103020419a87d9061e177415082650125020608b8081001e0cec4138337067200ec187808d103e11fc04c825b0c5e179c35441418816181a046c00f0676209c18786bb0dbe2084007833b104e0cdc19c803b0c5e1904411830f11c21b8440d851f011904e635184530d55045e4108825001e0cec413863701bb0c3c04c4081801e020419d8827066a1f6418785dd0542099435d86df012718bc2dd8177050902060078365066a1f6419d8827066e0ce401d843d061e208415080cb0cfa1bf440f86bb010220342e584c10dbe1b84258809307a2158c36740818d761bf440f847d0101032e4108825013718dc04cc6bb0dbd023640e840b117e0b6c30640818dbe2384370862f0c82206c28c851f10460edc40e840b08c1003e007808d101a020412d85d110490206046880d0282208404c80dd001e171404087d90136174441286590cb6194432e88a30542209c41186c304ca1b7406582e7060a0c0c13b88ed0056059435584310b4d032e1be8139027e23b440f86ab0a3e122440e843306d9026e046880d0282208404c80dd001e02043ec85d1104a196432888a30dfa209c41180fd103e1aec4ce86dd065a14a401987250f461c64385896d0bad023608b808d049e096c04087d904ca0c0c182802b05ce032c04c800f0b8a0e6c14182a10136117433b86251289026e1cd85bf036606ac0a5408d835e032c1418827022e0c0c182802b0132037400785c501020e6c046836905861ebc35d87d905420e9c0db845d077600ec40d81c3013612fc0358481024226042c5852f06df143440e41b7873616fc0d681b70297169c21a83e8811b06bc1bf814b022e0a0c41386bb01021f641508303060a00ac0d780cb01ba003c2e2889d027e120404683bb09920f920a5c1af06fe032c1418827022e0c1406e81c3077612bc0a58a21022a12ca141c11705ce032c04c86590cc6068e3828824822f003c2e28099019606bc08b81a304b6136a0d1c24f0cda00ec02786ee822f026406581af06fa0dbc41386bb0132032c0d7837d06de02043ec80dd070e0a6c16187af022e0a0c0d1436f8cde0dba08bc6590ca2228c4138823123e045c361809b077612ca0d1c1af03450e1e04c80cb035e0dec1bc824f06de003c2e2825b070d0dbe336803b022e1bba0d7c0cb0132037400785c506de0c14181802b073615d42b386f90d2a1a3c41385a703860eec2df81af07d115d61b7800f01021f6415082650b8a1bec50a88268acf209417386ff0cc61c121b7c0cb0b520f3406e800f01021f641b7867d0df21bf4413881f0d761b7c36e832d0a52159a1d3c2c3006a08cc457808d8f5e02343ec436f8196003c04c85c506de1bec41386bb05060e9c26dc24f070f09541c382df05ba136c33b81eb031a272a26dc6030cca079c2d3803b072e160a141c2c30f5e209c04087d9001e0a84065809901ba171424182df05ba0a0c33b803708f60ee44e581b707da1324046c08d01350a0e16187af0196026406e80810fb219940f3803b0506047408c84b30135120e11782dc874f1bec41386bb01021f6415080dd06ee051c3d789970aea026e1e68359034a206c475806b130214e404d832d0dbd0e1e0b781ab050616fa1b7c81f104a1bfc06580990cc619bc411893509fa140440e836d85be0b7444f80cf13f613ca0dfc0190165032e00785c5019606fc18283030056214c12d848313b506fe065800f0b8a214c12d837d13ce068e1bc82c30b81032e04087d90132003c2e288530d1e0a8406582e7060a0c0c015826507362512065c0dd001e214c37e86f9104e070c35d80990d2a096c040881f0132037400785c505be0b7411780cb05861b7428c851f103a034406780890076117425940cb86ee275c00c89c902e6073204cc0dd001e171404c80cb101a050441086ed104e1744412825b0d461aa4476830506fa05140e1890d136d05062e5800e8197026406e800f0b8a02043ec81bf05ce032c12d8367104a050437688270d76236c40d81c3113a1ebc03584bf130214dc3b886d0819706fc18183050056026406e800f0b8a068c0a086ed104e236c0e1839b0b7616e40c8818d07720ed401d800d027e032c1bf82e5035a07ac31285a68387207c4a8881a837f003c2e281c304b606fc0a041c38132037400785c5037e) (q (ReplayFast.packedGroup 6 0x2ac61a286ee8ac71b4c2b1835c842f1b7c4668105042e216a3ccc0230f321872557c265053a0a12556c6c50a5e1b72555c0eb01a52aa60ff81e8954f03bc1be4aa5854225d2514c44314512a8e252844709452a8615e833513a12a7e1a08a309497199c5254a9d8cc61bb254dc11901152a66297895c952f05dc0318298952b021c14c4a6594ca067a549c13f06fd29961198a648d3f0dec1bb869f0dfd2a46248852f09452a3e362852f0dc12a36248851b09452a2e2798a8988be181a543c6690aaa1bd2082c103020a1b82542c5b709652a0e37a86930ddd2a0615f807f11cd29fe03f84cb11a129f61a586f494f708c40cf4a79857e051c1bb4a7785220a6403f82ca94eb1be41a086ec94e70874539415982b2054413b4a7384260d6a538c24310af11c434442f785ee215a537c34d05b929b6329870294d70e1c534c60302d5299e22385ae94cb08ac304488583ca2212531c2f906b525ee0b4897a94c314dc1d284a094bf18cc4ce4a5d89fa1b4a323c6470e91043e1978287021e1b8252dc041017927fe17f89fe94b3033c27d860505c911ae360846a94af164435e86b8825b0c540964a558d8e0cac02f46e38c7a1b8a529c4cd0959294629b88c4949f0bc43684a4d831e0cf414b421f865a087c36f4a4b83ca18224c7c6c7131d292635d892e948f18dc34349c987d627241f74a45823213da521c6270c4a00aa520c17d0b260a2403680048b9f173c2d9485f87560eb442f421985be080417241d38432055c0e94a3f8486174c3444a3d8da21b3c17e82fb083e282a51dc6b504ed28e61a582dc946f13dc51ac4fb01f210b40154a2b90f628aa519c5590cda1bd2518c6fb119d28b608c80889457111c514c11110b5289e143821d0511288e02b826b04f12886423884310ef164443b4a1f8a6623ca50ec4c71019286632885ba92e3124c36a436786ce23a24b7c5330db9163e242858e928b09641be489784b21a9a3cbc14706f51e2617687c483df054c0f781d48be705540b543d1840e097a176c9a905da17cc17886c704ce0acc49b86d105e609dc19482ef0c3218440b383d105a225bc36f43d185de099c17886c7127625c41e884df128917ce17886c704ce15841598897126e1b4417784270e3e1e5c30e878905a217cc36f4789926e1b1c17886d1084e0acc177879f0a661e22176ca190d8e0acc17686e094330bc436382b3112e24dc36886e10dba0bbc213879f0e3e191c3cb861c85db1b1c17686dc942f13f449b42ed8c7a0bb417886c7126e1b4417786190f3d02ee05d80b700b51cb6396853a942b0e3c22a83c494271b744ae8637107d28462a4854500750ca63638329098525a60a384cb12d1283e3888014941711cc01187829413111c1ea48678992219a44ac5af0d661282261c63f0dbd11ae17982f51276141c30c86ce85eb142417a86d2825711c4261889508d615b4284812a9403271c235893a85e70bcc4ffc61b0da127f60fc86d091ff0e7c47f49fb899a22424fcc59502f216c24fbc575070d27c62b481050add0e861d089f093eb08540d449718e3e1d64178826712e127ae30c868492e322ac4b889ea93e3124c25049ef847e186c343496f8c7e25ba4f5c2d502ce0752095c12b10f92726227848c938b27ac2794995903e26544d6c2b30f8926563e286c7132a27144d649958d8e26544e449ed87a207523c9c56b0ad20404099846f0f25184e23686130d0927ae08e84f893cf04cc1d3874693cb066c2e14389871212824f0c19505210bbe13382ee9223176c46d42ef85de24424efc42710f5276e17986d103e60b423d0c63f0f41119623283a507a9275e175813106b926a64d4881e93ab0b4c26f86e0935326a44e449cb904218dc41249c9903a27162808936935326a44134107820e011c05f49bb821a040c04e49b78222148c42d4971821225c24d4c9a9103d1e1e285836d0f0d1e26213850b0f120bb401149a993521f14166871b09b226b6159826705e224dc4b682d30dc2141c2958970935326a43e2446b8a0e11aa4d3c87b134e216a4d4c2cd0e360acc4ca49a78a5222bc3c889978a0e1e542b6499589b224dc283896d06520cac13382f113460bb44b8816710f61c7c16a885b0eb214a40ea868b0db926064d182ed12f7059c4394979892a011c251497184ce0bb413c836d00821d0405f496f8e3e1d640ea49658e7624ea463c537118d252629b88f2928b075416a48af8a5222ba48fc5df11b5245e2f286a29217202c18887e6920301fc47ec4cd121523ae1e1803a91af02d427b48af8f2215a23abc0bf0eae075211dc6870d0a08ec3a948a783ba1822096c2e9025a0d7244fc01103510f5e00883d6913b19442dc4899906e18dc41d489785660bb613382ec912b11c4261856889331264002489180fe12b2443c59710ff125c35c487982f605e442f44ff89fe11ae235856890d70afc42ec07f05250bb6176885782d209da3f8c17d0e451e8e422847110291e8611d86888f3f0cac194887c8f3b018c149479b817621ca39ec73d01790366080804701b202f23cac1330f270db43a3473d8e7a216a3c7c49109451e1615882b30f811dee15982a10f791dc613682848edb15643b1c55b00751146228845b07d91d7e0f3842e8ea711bc234887c8e9f1fdc403831105a51d2e03584a68e7308bc11981628e67) (ReplayFast.packedGroup 6 0x2efe3088a4e977b07840b14bbb8dc21b7c5d3863717512ee611a822d0c112ede3e882b30fa2210c44587e6976b1bf4353494b9066210c4a588189767099c47d4bb18b2216c25d7c8230b2220825d6c59113b52cfe59f87c896cf0d045b34bab84ba1c043534ba9906e14944164ba7909220c4292883a974b2124420872310892e8e35d86bd108d118655c851308c12e861328284937b1f5c3f287e30fc226f43ef4b9f84ca222a5cec8690ffd2e56218839c972300ac202872a9717047c08c82e49713009c014830a94b71bf452d4b7f8c6216442e385ae91d705ec32285b08b1f1bf42c748df849e236e19e837e8f371a9c350822303fa179c12e419d8b8616e42ee819c8ec7198c46d473380fa00ea05bc0b70f351b9e2ec85b88dcb1be437645b780ee0b2a2adc3530a9a1bd211dc96d13fe08ea100c11d05ca013c10081ea810302042ac855b0dd21b943b1819b05322dfc25487328ab702042ac855b0b6e1bb41a8803a8b6f02042ac866f0ec502062db808111bd16de5be85b706a20d4c47545b796fa1bd42db8b288103020437a8b89139a2e2c259408186a20d4c373808111d600345c8828f0b85237e46f8b950ddd2e6e04882ca817b1cec05e4b998cc21bd25cbc2f106e12e561a88b9386a600ea465cb7d0ab6232a5c8c03b077a2d8a5c7c61110d12e362ee85ba97170f040064b89810e2da2465c8cb16f92dfe54a8b2916d22dfc0064a9586a62a525c3c2f906b92e161a3834900752e0e55985be9703064c15e88750bba2be25bfc3c10b85243e03f890e92d30cd416f490f92020afc4b4890f003d089e11386a696fb02142594b7b8cce199401d4b798c060e1a542c55b010e2a125bbc6590df21bc2598c40d166102060cc803b0cda02025bac6110d0d2dce38186ee96e323041698b6f89fa235a5b6c6690de924562dd819b12292dae22783c496d319b4337803a96cf1c0c3754b65803e13440574b638eda12ca595c54316552d8632b82510d492d7e112825e8c8f19243234b5d857e239a5adc9b50dda277e32f803a8f5713dc27980c9080a00aa2d5c6bb063a16ac36f421785f21aec531835d036e24bc0fb821701c2277a15cc2b90f560a943d342b985720aac3ea4b598ba61a125abc63d12dd0f9e00d83e6967b0c4459e41e383c600ea5aac5c30b762d4e2ed83c496a319bc376418b8332062c2f6469d8d3a16225a7c305060600aa5a6c5db12292d2e19a8290916b1b7c466892c8e17136438588b496930b7416f81df019200aa2dec5df0cb60ee42de4985897626125a3c2c110b92d161578a2296871b5443d826905592d06424831d10112cfe3ef817d106d2cf615289ec88fb11f43a24b3b861e1bd259cc31113d92be614a85bf15f216ea59bc459166b13ec45b84f3166703b4586404f8246013a499c233033912de25b89329663182c303822f03d1262618882a513112cbe11681e88b9f05f42e74b2d8a1e13da204c00b081207aa595c4050056143c06184f69653021414c4b2782de1ce2592c66f0de92c3608c8b0c964717642dd4a738d761b82470c6bb11c1296e0a3858c93db1b04175826d11822984179877105a60b4421380db0c2224ec539815713d9042e27384e30216296a590c65f0dd52c7e2f586aa963b020c0064b1b83fa097258cc18f125107260c681c8962f066c2dd4b1584120b72589c42d08212c4627d84f301da034a587c0250a2d2c3602880d2961706c440f448d885213ec27980ed0866145a214c44d08521232584c18f05212c1e0f2842e960b0d4457f4b038ab22c0633486ea95ff19ac3764afd846a19d257dc3b709552be608f88a0957f00640e64ab3846600ea446c087095919ce17c8ab285db069417646718dae1e2214fc29f1119144e33880390ce5144628880270a25269e35d89a695670c0455949d5834a1e22176c6d705d91b1e36389d493b717344b549cf8d82276a1fdc3fb157d0bde36389ce855b0ab417b42f58d820bd2179c6c105e5119625b8464910f1b2444349538b22254a57bc6411339064632e8190943f1b1450f4af58cc6170a526c2bd14992b6622a8ad89553057c5544a2d80a228b21f5c3eb089e0fba48ac91500752a6e0288a9a92eb0be414e897495e709dc13f826b00b52bc602b827a95af2ad456b438d871a0e72577c34b0521231629488c4949f1b045274aed8a5223ca575c4b915191c46388801503512ba639a805a95cf079c304424783160a4210ac35d06be08541234ae58ca61be4571c33b0dd92b86132828895bf0d0449449138cb2244a56ec1f703f60d7a56dc427084215ba56cc38f078d2b5e31f868895ab03841ae4ad385f2099413c4ad1892214bc4994acf8dc204342514acd85f61b440fb835e959717742df4ac98c3609043434ac786821bba562c63f065a0262561c31f1583193404c4a618d820bac36849bf8886112c3424855881a13ca3a8c5dd10a906e614c81b905250e4e06882e281670c0413f89bf072502c606884f8811f298431e86af0db9013605980b1009a023a0c2c0330ea2061255fc6250732181c22e8390957b096c3514abb8fa61fec3f887f694f70a5453d82929573079c3054ab7869a19ac37a4ab5842a130a2a9c553019a13da24cc43901f200aa24bc49709311cf627484e30212036c39e41918bc206442dd4ab385e20bfc19884351275))) (q (ReplayFast.packedGroup 6 0x2361138ba30bca179c2d583a7011a121427b80c910c600aa1d3c5ab044e17942f385c50b9e1da456c84f706b2158426c84b3145a209c1408ba3104620841d38af68b9f132c0a3869c8b57089c2f285e712722f741878ba30b5617142e7894b02ee20522d5c5c50b5620542bdc1770af5205614882990596029c051869c8b571e145db890518be1b6c6438c7111e220543f188070b5623525dbc217178924e611384f7019e17943b48ad9111e179c2e284b30956132c16580890b3e24e40bb829105b60d1c4cec16300762516203800c9273209c2bdc8210e46208a104c2090619089e286850f00562e8c2f382270af6218e37e8863061e0cdc19c8335176e1b7c317889708fe00ea431c2590dfa2d3c63e837d14f204fc10c82dd1782076c0ff8c6f053115ee286850f005617942f3857b09562b642bb859f18f515ee286850f0056096437e8b4f128a15ec265833517cd0e561548b9e844f17142f385e509fa089c40d8c7f072a0a045d188270d9e1854369899d18da1b7429c87c5175e20844758672872b31fc5d186d30b9e31b44ce88f118bd089e2f2850d0a1e00ac27e8ba3044e2b643698c7f072a0c3c4ce892f10150e562bb8ba3072a1b4a2bbc4fb01a2076c0eb800d077a322a113c50d0a1e00ac2f3859d095612cc2bc8577099624e408f822706ae00ec042828f0b3e318c431800c92730b2c27e821901a213bc51682910722003449c8a2e933b31b44ce4c8b8076033c27d4c898956132c4cd4c6f98de067a18bc31712152516287857b0af225140154c878f8e20b441787db02fa2ec2642c81f08e22032641c8cf0af22faa2bfc57f06f92fc636986cf18fe0be45f84c818f8a05f43ec4c7f908e29244034c7d8dfa09645a7837d06f2051c1644c71976216d41d48814920b31c44824c7b84b22d3c10642e1969e0b8241ecc7b174a20f44bb881898f72e944244c6f845631ba63cc825126a208a5e3cbc7100d31de16e822306f131d6129837c98430af461089288d3b1a742c34c73901a130440f49438fb2250c3d74c718d861b74370864118bd31be112820c983f1bfc60f4c6d8c820be44024905900e24143f14c6b938a2a2c60c803a97ef31842788c5705ca077c0f2802b01ea00345fb8bd298d318dc6284c67989613c416f4c6189f20b643054bf78242014a5d2cbf50db9288633086f917ed062e5d185c503b6318c16e817703160c0c6308ba514262882630cba3109a31845fa86df18be2ec4632c7e3063a201a630cba31086211c6308bb092e3216c24a8970832f2ef40cb803a98c7076c0b14c6198c221245c7880a98c318cc36d8b41842e2022483cb410fc9023637e808c91e323c44834c5f900a0c743f0490790261ff448387d698bb0dc449a861101ce1a1c2fd85ff03ea165c4ac4c5b8d7a20145c7884098b3076c0154c5783ce0b9262ac83912a220ba629c03b032a2ef65de803a98a31aec36e4c4f902612ec4164c4d8ca62e42625c607183219e2624c19b0521311e31d8748988b2044415883711e220e2621c6d305e224bc3f44c4197d627a422e83c6987f0bc46114c3d8da61ab436087eb0fea23543f74c3b80f600ea3c6c6d30d9e26e430887f9118220223b4c53d09e5173e42388430fa220643f388330b22173a193c7f70f9a0c9c3f143a78c8216444a987230dba08742238111074e1e343b4853b066223544ea87c297f72fec26384bf101d30e6070835e986f0dc43f24c358ce21fe2619c6710fed30c6028800c9217242c3fd494b908e210c2c8894a98571e6c3044a8b88162a2a193c26d05520c9a0f1c1e318552a262058a88985f1fcc29287ee985b0ac44054c2b8c122acc5ec4c2985a2042405f41f78d1207dc3424c27903612fc3d741d585aa0b4c10d81d498071b046014c25875216d2611c2f90fd10e8632986f086231e1436082f10da21b4c168842706221f043fe83a1130118860758620984306d41bb474f983a0bc41b8874e8b9f0ea42e749ed8fda20943ec87ff183627b2553c0f5154d307e1bc837d0586277260ec80906221f9260dc7d906221ffa60cc607045e182a60bc2a1056a1e9a60ac16d02c5229e01a8679114d304e49b87f8982319ac0ec8608981f03340064c0d8076302e0c7829105320b045e04c098dea13cc603c459036530163f4831d0fa5300e17882d4864f0c9c4454c0183c618225ffc1dd0c15229e06180cd114e00aa2dbc299052216dc00648a7914e00325fec3270fb12fee3d884bb0f592fe63f584c10fe52fde12986a697eb2fd431b8633107d2fd6420864110892fce4038bf18c2220225f6c1df0c1523363bd86df0dc2233436786d306022fbc57b8bed0a5620da5f7c83f0f9a2e7c3f14bed8c2a192443e4bb78fce09945db4beb8aa212aa5f4cbb903be1824305840b0cf12f9e164838097cb1f8c30887e4979b2f344194be38552222a069c009081a034a5f0c50f00552f2e49b8bcb0d9d2f7e3f68671104d2f76411882715ee20825edc9350fed2f660b1800c97af047c08d8bd580a60032113c235044d034e27d80ed0236034a5e9c03b08ae02c25e8c82306e2209255dc7f515761efa5e7c4bb10190e36215838c972f1b7c3fd8847172e21225e6c6710fdd2f2e3fb86110ff12f26423861110912f1e40087fd100a0d944044bc5900e2bdc4024bc380720d525e0c0510115) (q (ReplayFast.packedGroup 6 0x3a46108bf28e1f2fd438d84d90fd61fd43fc87f706ca184436e8685172e11c423684670222317410d872c83871c6c26c870f17ea0bc40e18c370fc51e2615087d88e1f2fd438d87eb0fea1fe43fb87d306ca184434286dd172e11c4233832f06e30cb439643278e36171419382810ce230cc61a861117ea1fd43df85910d0a1b745cb811106e224d4475841f0ce5144e289882687a71c3c3c183d28e430b4436f81cf1331144e02785e70a251a9e2ca81848cf3058453245ab85e2099c16845778b2a2902289c7890fd910760bd89f487ab285c27b43d387a60f5420e847689e31efc15487d289db0bbc2138786864f2aec19389d50f950c9e1938641038627543de404f8b36013a200cb4f12d10ff635d86e10dba241c31b8c5e84070c0c10182dc83a70ea464085b281631044058408d8bca179c027808d0b3e10041a6834b069e06841fe803b03a615544308162880316742e28a830aaa155c276840100762ef44da81e1145e1be417280c9061910062aa85510792155c27884010df226d401d44018a82154428c830d01920b940f5822b09d60a64031881b10a2129c200882089d713ac640882089e30b7c06884f107220032276c5510aaa0f2410c80d109e20e4400681db02c605dc275c823104211862c885b30803206c1d4880c87fb2f4c44741d380762514436408d8bce013c27e808d0a1a0ff437c814b03a60c3c1a5884d17de1af449788050f822e7c3ea43fd8a1a26d41d883fd02960cec541855700750ff61d8889b03a50ec62aa8b2083a70b7c2768a82811b173c2a086f715061bac4da834f13bd014e32f86a6809f1674027808d03a608dc00683b100a5074e55c81e703a61014205860902e200ac33c80c91772315a1d8ca8907622ee4091803a87632a24625840d09d610145fb8c6685b30b9c552405381a2241444784fb17d22ee4202840b0056014c01d4237881a0e44303845d1895074e55c81e702c6102c30482330cf1023602782cd174602344238843109218c42c88bc90b8a24d41b889ff0e4217ec07384190e3e1d640e9887683130ecc1c8408d809e2fd45d185ab011a06220c5c4f709e60324200802a8313167c0c584610bd2013c5d188630192033c015823705b20b740b182e7031200ec1fe851285b303240158417019e2fd45d181e102c200ec21e83fd09e613f4286883d0dbe04445fa8ba30dbe2fc4369892906020bfc1d889bc846f03240158905174608dc16e82e7001a10042894237819200ac5d181eb05b20034111840109e613f42868c1f17e1062e23085e9009e16740b9818b04320344067857705ce0b641818207046e00345fa8ba31272063c01d84070a272974279423797ea2e8c2898237127206e4148803b001a0b04203891d011524e636f890706e231922bbc219019e03445d182dd039e075c0fe8939037200ec006840709e60e4427e85cf0aee2f0453c8bf092732e8c0078bf50dbe241c6328c5f0b2218442fd490581a2223c10c8a3505bd23c6216851688c3013c23085ab8a322e8c5d24461809e16ac23088cd819e218e10c88f08b572fd45d1808c88c3167c02785ed17ea2e8c2ce85c5011a16ac47880c9005623342308bbd10c628ba230cbf508f20ff421d84610a1a0e7c1db882112a63152466cbf5011a2334478ca3705bd233606880c9001a00ac200886589e613f463c45ab97462fd404685ed0b3a16ac0eb88648b572e8c5fa808d043203442d581db10cb0b74431c2e717a116ae01d88650019023618786de809f209c2d5808d0bca179c28c886303be23342a1804f05ce15ec1d386bb0da61b7427e862f18c22e44202830509122eaa466c3a70af600ea431c609102b18bc28c8c5080a7047c07b80528b5702342bd83a70b5600ec06784f709f6101427e80cf0d761b4c1738b4905c60c3c19c81df0dc2292440d850d0a4a200a3d5c7ab0a1b14345f0479b8996296a2d5c5e50f361aec2d5479b874e15ec01d80cf09f62b642558785896601f426b457b977215ea3adcb1502e916ae1d385ab061e2ee436f803b0c5e047c303869f95b212ca2d5c57b0076033c52c8b2d04322e422bdc657160d0e9e20586550c0d0236046882684930cdc63a408d811a14645d1824885b70bfc36942498dba208c3208820844f1d243ad8248811b17942e2808d0b56089c413415b82ce09a40bc815a844f0e9c0468ba30bca179c2ce85c5044e13cc56c82db095612cc03f84d685b7171404685e50bce16745d183a7044e13dc2798ad9111e12ac25984d7014a167c05382db0d3e2d3c16c8401001a15ec0b142db819e0cdc16d81a113391a76203803a844f089c19a886b09ae12ac1cf882312a620822e7c029161d089e27e8c730d9e1b4c0fd88cd061e0b9c16f80ed0a2e00a420b830f09fa1b4c17382dd0cee0b7c06784ef01a21b3c0fd85cf145e2ef421e82270fc220dc18084b10761089e11388228b9f1b3c36981fb03d6083c0068391073e173c3f08837060212c4457887c8b9f254c41143a7811a17942e283a70b57209c410881b0b56190441145ab92a231121d3c08d0bca179c2e283a709e62b6425984ab09ae01fc41385cf18be089c63243a7811a179c2e288270e020e9c2d5830f0b9f1e145db45ab82960b7c16e80ed0a2e00a4219879b045e07ac5178a76874f13f43c28bb718fe317c113cc810e45) (ReplayFast.packedGroup 6 0xecc4f0800c860f0c1c37a405180a21fd43fc87bf0fee0624318861112c61fa2183c30f05ad098e027808d010600a42f48725060e1c94188807504c6068457e8a30860f1bac37a86fb061e098c16bc26717962dbc47d42638ff21fdc5c787e8841b18442f841b5806e00d433a41898df62b1a069c4cb011101d63fa87f90fd61fbc1b287f68053020c046804f005201d42cd859f01a60b5a089c7450269034e335803b031205b41318307041a181433c84f3091a13ec06981190532044a0b6c6fb1561044e3bd89ec80eb19a420584eb0a1a13ca014c04f05ae19ac2cd81410bd20234041859d00760624014848b07960f2434a848d0c0a01d427b8113019a1bec0b6407585ae013c2cd85c5010617a40a0866b007606242ce83cb07921a5424686050c5e167c27e83e70dde1bec2c0830709de083409281b500c630540068075184e1ff44238c3d0eba0bc43f7448d89f62ffc60743e7868a24dc6118c3c879727c446783cb15b213ec27981190af223421e5c4b31906291216bc04f0b36050404186f51772013c37586fb011a00ec2ad884d13d9050633481408313143459584f28107020c04681888343117459b41898e4a2f2c27e88251042208c279861109e1020e16b859d011a013c334866b09ea17a42cf848d0106144c1e581890cd619a401d83e70342287427e84f309ee18140668bd887cf0d4c1418b728313134c1f340838312078c01d81190106021c00684fb034218140b1451390aa0c9e2e7832689eb167416b804f0cd219ac04685ed09ea0f2434a859b0b8a123c317803b1036287427e880d104213cc27b87c10752181406180cd0b6a00ac0068177182913d627a803b0b9e13cc27b81190d3d13d6027803b13e20c9c1e3878518810c9e2068855064e218a278c3f10be10b5e027808d096e144c2f482d70e4a0c4402843df87be2102188c2f117a1014602887f50ff218c43fb42d78a2617a4027808d096e0b5c37586f50e060d1418842d78816183430381cf0c1e2cec27886cf09fa1fb43ec84f504da02d416b44f18d621b043fa87bf09e22662289c08d0c861c942e285b709fa2094410882309e6184431883f10a25190e046804f0c86166c37586f517721c0c33fc3450075190e205859b0c0d17c62c8871c87bf20c442287e507be1f3a2dbc93717b6304a275c40b0cfd12de5b386f488c31bbc11a89f111422cdc01d42e984da26220eec405111105b6006830702da058c0da81dc83b309541bb412d8da226e42fc86310ff22984404408d8bce179402785c5025a02342aa85570aa2076417489f509d50766506803a811b04b402781d905d2023434686ea85d31a6404641d98ca6187c55b87830c120e9c0f3803b03a70d3c482800c825b013c17485410bca15442ab85550a32179c2e281d903d204b4411846114ea203440d81d3104107a6329861f137a27543048c011856225c51081e888c3198401d4311868600ea0ecc04f05d215042f285510a32179c2e286990df21a4c37481d90259074e2c881d2825b203440d87ed10461c9425b89730be2208423086450c861ffc096881e83b315042a888510aae155428c86090c0e30040e78679081a003401e803b03b2206c3f68c4d01ae16dc4d883110fb10ba602782e91505044e27b858b022600ea1efc59109390ba602783df07621bac33086530e4a0ba427b84fb09fa10b42088c43068a1a721efc6990d2628b4392830f142e13f41ef87ec945b0c3c30481cf0fda16ae36085aa943b24dc3f64a17809e1be46214a0d8af60a2c06488848e43102c506872110dd283614583a6893b0aa40be826d093927d61a58b5a92e3002420842e987621bac5418661023600ea0acc3510dd904b613382b105d204b435c815912e127c62a8811f023613ec34fc1e30d3d277e1a6875f001912de52787eb0fea1fa43f987ef096e21a24eac6af0aaa12224dec02700523132357c6530dd512de35784b6933b1034635499991161f4a4c7c0790019262e31d868113e2216a4adc4c5103d253e15a87a8929703440064941854225024a2c507134124e626484aa92530b4416a8315017d247611682de91af2d3c19b837c914f1b0c506470d857a091e123870d001920464078525102121de52787ec8caf0e9c32b803a90c7002c59846578cae30020eec16d03ba08321c0c2c3028e0e02430c40d0cfd211e3fa88c110091ff63f588c10ff91e0e20683a70af6322a23ac02310f61e0c42d847512b506262068188907b0bf456a86d28f83101421d4149822603a40a4471b890e13242c2470f943a1eba289c5130bf216444098841129e20da289c84510721e8c34243df91ae2eca027c04f104d0c9e27d80ed148501de03b800c846f164c2d740518fea1efc3fb8bad0fa5013e02780510bd22f7a0f1c4b307be12b2028c0510a26013c2ce83270fda166c2cf82370bda1c6c387830f0372078c4e5870f061e1b7428c893709fa13cc54584f7080a229c60641e3810a021c00681e308162a24588470f84ce1c3a390c0ed09f50c9e028804f0e360c9c4d88bfd0e1f0bc4527860f0e410c9e02787ec838712ec1d4898b0eb90146027871b0a26171419385e903861c3c2f48bf50dba146436f898f061e06e43e08bc7126e13f427b8b0d00a2046455580e918411f0628c830f0372021c0428937149e13f427b8b0d1556))))) (q (q (q (ReplayFast.packedGroup 6 0x55e2bc87ed0aa2206c335820f0a321f64068839f15ea08ac304860f149d0346253874b00de1e4c3a98996807b1544425804d0af2155c2aa851901a2060404684d90a321544026857902ae19f41078557103e206c3ff88210fda08b410583ad0752230453084fd0a0e183c4ce8657001a00f41758267056209e445581f908e908b62e585cd101a1f1430f8a4516c21ebc23181310ad9082e2a8881b06a2146425086b30415055e2f7805190361ffc3f687d905d61b0460d82a504da20f44e782d105a61dc40ab897900a10606425820f0e062c14512881b104a214c0c087ec8417129c54b85b283031ffc3ec8c1b054a09b43b88287030201b4037885f112a128431c849305d10346105804d0cd615e42aa85510ffe1fb417586c10da2183c608860901a2218c11589130789082e02685510cd6155c2aa8703153a08c4116888515ea18342068b5281a31ffc3358af513ca05dc068404d8aa2206c0268343047e198437240f186f20dfc5a7820b01e20c2a11fc551047e212c28c84d9103e208c5d788251042214c3188895075a0eac35e8611138e24d425a85f916ea141c0fa8958847f013411f89d5104609c64128bbf0fd908fe02689d50aa2212c1a1820f0aae155428c8823104a003c3e284b505ce27d411f85db11be23bc4a1423f8ba612d4173881f0d7a18444068c85129a15b43428239047e049c31a8a0106ee04ac3a487af0202040c15f81d192821f620a6c2eb138e298430b86151276074435c84a104e609c40a641d18e761adc24a83e303a224a2026c55110361464510867d0aa2212c02680b1903e208c5d787ff10420be415886bd0da2185c30a89c706da1c7c49d87350ec202c435c84a104d609a40a6c3ab0e0d02c635b849507c609dc13c816700b604c410a404d944219842aa85d9125616ec0bb819b009a250c05887ed0ffe03463ec8c1b155d01362aa85571442176433085bb033622140c882c50eba013415187ec8163002406880b10f81013600f855109a2155c2aa804d029a03a4077802701e62d9427c89710e29288641288230cf21ffa2dbc7250b6e1fa43668bd0936f288440985d110810c4e43d8313136d1a6e34d82230c1117fe2ff84fa832b0d440ca8298948b0b0400c825088eb03943c3836d08ea2ba2520c03708162c424ebc9d70de928de0c78b0515be1c0a2ffc455071e1e32049c2c30125062e0c58a6e8bfb17f42ff4a3580360fa242ac85509ee0f1c08c88b693e321043fa89f10fc1149e2938748945b1d242354a2590821fd401d89f1160a1f82510c5c70b96205a50bc18107c525862318960941b0d8451c49f58076078444d82dc93e32cf4402469d8aa200e41e183df16fa1a722fec6ad0bf9277e3378b2513af1bac1a1870293ab1be44b247e990d2293c3f4475d91be23ac17282dd01921d7408b89bd89121a921f2c3b507c926e610884110f1a009c58648898dea046c3c684fb071e16e21efc66d07bd1a76588869d111200324ccca9b053126261a886f492e7155446e496586862d424abc851071e215a4a3c0cf069f0d3c48e49438cde00341da85b8926f0d3459240b1822e052c058491d806a1d3a48bc92b007523ee0fe81ea8e9f1d3c17248eb845208942dd48df845608bc2dd46338c66209245ec9431035225e0ef86230c11045e01381169113116422a8956910b215c46c88a10b7518ce319882290af16fc55985b890a3116422a85b88d5316ec22e85be8bf716442fd450d98b620fa1b1c47f0a7e1aa412c83630a1a162a423c25d03fa081c16e418b911e07840eb818b0019182e0ef8a430c151ff65fa86de8f9b04141ae469f8d3e033c4828c5700191a7e01a80370d3d098e131882084a309440c781ca8f832474171478d89f62c4c27b4785868e2c223c1c1730b4d1d76105830c8eaf15e4358803a8c5b009c012862c8b93172442b41d38af22a1c0e9803a8e9f08640f54237875608da390c5570e3b0d3c37746b1869e074a2bcc57901a222120e9c0cf18ae00d42ab81d30d3f103464545798cd607942bc840d0c1907a633586f904a6187c48b81e88d330d0c57f46958cc21bb2345c61f177113c612a817309e11926324868a8387172c0e1449d8dae2eea100c12304010e9e2e6849c83d30e9c0f446938e4a1e32047c537011d1a361e08c888cf31af45c74645866e31da321c0351815080601a820082ff16540bf45ed8aaa1c822cfc59111d5166e36288bc8b03154459a45798cd6277a0b6c54d02d9056e2ca815a8ab7099c60145138d822eca27ac2bd11bd0c5e1668316881300e4204449984161262278c2c3157d05fe31d817f0b61123631c885a891719140c18bb0874f187c1d34461808207521f3ca2510350f8e24a894687bf06d437a42a398361f643ff87af0546207c3ff89d70f5d0f2e4d487f4879330d4424431182ba0032183c4ad09562b64108426390461904413421189e62ccc27d41e3927e201a0dac037178503fe1d6897c81072594083405186b60d7410880ff0ead00a6041808d04c617b40148725009e171402883070c5e06d41e48bcb149e13f427984f708b202d457e867515660c4414c81e3161a2f0407484cf0b0e118c1e5861110490f2e42287cd147e201a1e4c5c500a21bec0c4846107be0bc41f14311949e0bc44d88be50e9e0b4a0f1c4c903c629fc5f580850596) (ReplayFast.packedGroup 6 0x23b435285a704ba06ec0d58294829b00dc34e414b807a030c028808d0342052c45f886f1482031c0e9414b811a1c9401e805101860684375814d0df227a418782d70fd9023606180d1007a0234116814b14f90236061803d03ba030c028803d011a0cec4f4814b8cbe1164432408d80a200f404688b700c6030c0a589e90dde197c381414b861e0742046c0c300a2034401e83b708ba11541e183bd089e27a44d284f309f60cec04685cf124e03240a588ed0b4e1a940b7825c8297034401e800d111e173c0f5814b072505760f187f6829b06840da89e8819b20144098a710f95030e02880d1007a00ec06686b1029a00a40c08353010e1bbc11f88b7095a07d40ad83db05260a6415e8373033e04940ae80c31486169a0c0c03d00a20334068803b0d6205340fa81e9068a27a43178181007a207c3f687d91042214c41287af055611ac50d823b117604641ea423b873e16bc2c982f114461c1a0fac6b100fa047c45b8855064e0f1a0f4c0cd007a034401d86b1047e0c3c0f4416792b61eba0adc4d7060d0536066803d01a200ec3588a0304760c3c1a281e8823f01f452940cd807a0344028803b02b6047c4f486ef029a00a433a868f02ce021c45b84ad03ea173c13983b307b61e342d380cd06220a62139c8f5078e135c2d3800b168e05d20fac087116e047c2a98c09138a169c1c783111529059e26c803d00a2034401d811f0dde27a40a686750df2056c041414d807a0144068803b023e07d40a6411f823e046c2ff88b682b7034401e803b019e251c005878c8163102c3348a4109f6031c3954051807a02c40ad80510cd22a1c20584eb0c1a2cbc0038a4080a3056c05880d1007a014411d81670682060437a862f103e206c3f6803b1042214c41282f508d608dc39d80fd0d82136413382f105061ebc15a8a2311561c1c136c0bf02a60b520b3c03d01a202c40288b93047d0146058815b1096034401e805104e6207c40d87ed0fb200ec41080fd068a0604429882508d6059c31c8c4682cf09b450d823707c6059c3838183064601b414642738cfe280a028c0b102b617bc42584d900a108fe37a8a6d0ddd060637c83a080a3207c02887ed0fb21ffc60d86c105d6060211dcb93140508b61a58a870d3e00ea0adc0b1007a056c0eec6690bda26920adc89b02b5074e0ee851682b7074c058c0b1045a056c40d803d158e1be411f415b903608b411d80b109b2056c01e80290e4a20845d787ed0fb21be43c482f1149e0e9c30787c5157a1b4c45584fd02ca13cc60385a68477136401e80b1045a0cec40d8821175e1f64007815b0f8a1be42e686f10c5e25aa116c0b103eb208c01e881f01a208b44128611149e07d43f6422d8cb21be437541f58d7a0cec0078b770dea1f14412862f0cda18442e9803b01fa08ea0a6c6f50dde196438140b183ea1c94058884b09b2207c40d88230ffe1fb41168821175e24bc283850905620bac368814d0c2e0c4c2b1422d8ffe1c94068803d045a1c0c32c86f506a600ec2ec892f09fa2144436422d91ba2e4c37741f58162034401e8a7d06961bbc381865f04e502c626c80b101071fb460d80828163206c42581f5045a209401e87ff0fb20a9414b82a3061e208c35e87ff103e0be42b180b08547197c37a429781a200f444d8273919a00ea116c1f501a200f411683df104a196437a83550bb22222116c03d045a196437a8b2302ee21341878ba10fb107d640d81f50cfa08fe26c815b82b6207a0fac67d0e0600f4377822d03e908c640387e3167a1fda116c703007a23740688721007507fe0ff81ea8417064c5c641678e921c1c0368aa282af17442e987c281a303440ab866b02ce206c34589e883d31fb43ff87d90d82066e13681e882cf00f40cd815782ae00f4068881b02ce0984330898913d207d618784d9010507a61758b7081071c943f688230ffe1f64175826d054a20f436886150c2e0b4c0418286832b00e44dc81950019059e4128157007a277c3f689d70c5e1c9426c881f1042208c429861108d61b3c2f8868512fa0c242838385087e0fda0abc03d069a2e641a680d1006a00e401e881b13d21bbc559822f0e06283401e834d01a215e40ab881b0dde1c0c4f4862f126e2ebc3ec800f13b61f120abc03d126e2082068c49b02ae212c01e84d902ce03420cdc66b13ad034624d881f10421fb436080d10cc209844c487ff18361f6417582a50ac601442c8814c81a32084107882502b619ac4c487d908d62cf406885230a4d0606152856282f320dc2e3883a82cf00f41a6857902ae136440f8b9902b7208c35e8821104a214c3088631126a2f442f886870d0a08dc283850903ea10fc4ac4157893600d401c803d020f2c9449b866f04622d5400485c3009b0e3c588403d8aae155401d804d0af215440ab803d06b2212c107851909b2207c40d88210fda1b040b3882510a603443ec89c708d61cec0bc83ad0e92041c25183e30af21fb43358a4f0c1e18240e78a3702b61f12083c107021a144a0bcc4a1094e1acc1f180630b6629340bc87c482cf01342bc803d0aae07a2068c26d0d82271c179846b01a20eb43a4806f064a128c50b828c82af013401e89d506860d642a8884b0cd615e428c881f103620943f686c1138e0bcc2358157033627941cf84a1094e0f8c0318a4d052e1f1414d81671155)) (q (ReplayFast.packedGroup 6 0x9be35181390cf5062e137818a80f30f041e1807889db14e456744eb867a0cfc01d425984b200aa268c3570de112de37c865915c5129e2538119000d129e61881190011126637d8930892b23cc3258a6689272be41484479820a04da087c2a104ca043a23ac64b116511ae18e823088bb14d419086e08557051c37e82aa88b30c3c0f6444f828e0afc1bf444d8642270a223c63f087f0c7c36f44398a5604142b5416382c621d2218c4cb11210ca635d832887ef1ad42bb41bb850206ea1f8c4c111f108a6114869a81ab160c48e40c58cc6181a006c0c500190216042800c80bb0174006400980120352003c00701a9022600380888117001c0454107807200d40ad810687271bec582839287d31afc40e43e5807e2b821f1c5dd02c607b21b1c60f10ed0ca64c6852906520d8a1efc4410b690f1e25684b309920f1a1eac39707c90f4e0a384cf0b0d0ee624d85610a360ee45d340df81be039c15443b9805220d21dac3c10b710ec630d8a46875b156459043ab904217ec41143a781da0b7a112c233044a1a8a061c0c307250d9621c849906c90dde1bb83a703fa0b721d3cb5f05210e8612988da87272b1c0b68392841b08342dc43938a9600ea1c7cb03160a26bc01d437387b22e521abc54b0a9a00ea171c2bd11cd046e17182dd02360d5a1b2c2df040603b401543638a5628b21aac1e705c50d4e2c9887e86a304542c3432796f6181c52583ff00750c9619c82dc86470ce401d4317896612b41dd84d68247048c4d54313969e0ce41be4093828e133c04943118326178450c43078b16162424384d485ef284425942f587721ca2179c41f133d0bae37d896484bf07f412f42e9897e260a16bc5f509c50ae636e82210dc10aae16188c2855312e42b542a58fce2ab43ed42a38d060d7a14bc61705fe1c4a147c61513410a3600883d284e723cc32584470b6909c635a826904d6001443c89870c9a16c20e1c6c9115901ae0be82a90b9a16c435a8289050a04342c985b513f2070c035806d10be1c1c507841c847f139c20d86ce84771244297873d09420e141fc42318562085a116c96d115e279c2b54211886210dc2c5407980fa01e448b800c841b24cc2df41f591fa247c03e88a283db1d441e081930bba1aa41058b29001a2734593892483d31f9c01487dc83c714944c641dd9056140441441d3904e00a40e8c9e31035072e4858317180906ee18b8770836b23ac49041a190162b4c3f3419b85ee301436f41958fce210c0be8ae08317166435c418190a210420b1c8e50ea20cfc450415d876a27620adc55d0052157a027c029009d05661dc847907d1050641a883b151a20c2096c039006a093c0e588d906ed034e15a826b15e1020e39984ac809b040c0808286807b130440b4029805200f42a08083160200a4041804d007a15043578824818f188c38286a2809b00a4041803d0eae034c063804d0d320572069c75706b20134063cb05018d020e01e86fb0ffe00a404180d314c2183c0a040d38052020c3f6840b0cd200f42a088a50f5613ec430894a810700f437b8825007a1bec3ff80290106034c3f682b1007a158426c88c114c20bcc27641078cd62622069c03d0a8215e41164083807a1bec37b80290eae020c3fc86c102b1020e01e86fb0eae01360ad87fe8053208c096803d0a82034c02689730052020c083865f06c61bc2083c12d04e1020e096803d0a82034c02686eb0762041c27e8692809b020c01e804d02bb00ec0b687fe810704b4069804d018e0d6426c8082818f031c01d412d90460134069812d0e4200ec1d88824829b185430b8386825b1c84096803a82970d2c377412d807a150449a84fd0dd6041e01e854108b213ca069c0d3104503fe17c880881a71af401e86fb0dee20945c787fe809b00f42a0804d020e03fc069410786a21bba07fc8cf046a1baa069c4d9007a150406980ff104a098404140ff809a00f42a08561020e034c33e80ff06861bba083c66f0dd5034e026803d0a820d34377404d820e00f437d86f7006a00e42a080d306a226245928233165204b40ca8b11009a0fc40d98c83116e13dc586862d104a00f42a080290e4a169c2868165041a0572096c03d0dee20940a5882281a7041c01e86fb0dee034c392814d02b204b411841598ff230740ac412d8e4a18444f88591007a04b434983f109fa1da20adc7ed167a1f620a6c725006a00e401e8541164a1a3418789b911a2132c15c8159029a1fdc3f18b39100d056601e85410ff220240cd87e4829b1c9430887e881a7208c01e86f7104a00f42a08035020e0d3448280d3073e2dfc01e86f70df6150449b850c81a700f42a088b701a612aa083c03d0df61bdc08385b681ff03fc3f7883110022cf43ed4107807a1bdc0838831029620ba083c03d0ac21bdc37d810701fd052e01e8541126a12d427e82e7031503fe41188210ffe214c41286bd0c220d94318868501fe28f2083c03d006a00e42a0810681a30d0c34a40c78aae26ca061c66102b102c61c783c4811b187c3044051950a2a5201ec05101a200f4061808d034227a40a584b7068202c40a68029018e22dc2c088cb00fe0a3c2268407001a056c0c0816303da07f40d5c62b0d4906062d2816f1469031e01e81a113d20d040a68029006e03441db8455077a113c58884f309f608442e78927018e) (q (ReplayFast.packedGroup 6 0x2144058424184820ec201fc03f050d0bb601d847f0a8a1e6a16ac54515f5005e00b809c85a70f441bd4213842620ea074c0eb094d02ae05580e917a90b465da847f090a152c01d42ab8c7a216a13ec32d098509b633b875a84cf1ab446a4261807200d40ad425f810a29ea128c34713c109161a5899911c5084e1dc883083e324344518b170075039e2e380e70d8618dc4df86dc81cf25742e38213048a044442d86c30c6e17c42fd87130d9e039c0f8841910f5091636188b8842718dc34382130e4508b631b8ab50d0d086e0b482ff154907ce3db84bf105907be073878683cf305c13b41d58c2e185449d41538df20eb40a941bf8446097a0aac2b90459054e130803a825b228c48a4109857e0d0442e40f7979e206a06dc1e703be160c0608403005502fe01a80370642046a00bc9f7002d02ee37b8513136a197c21f40b7801a00aa049c2c30f2d00660a382bd099e17a40498019037e13c403d8481005603d407b812d007611ec22883d2815b179c4744053956a0912027c0410ff5011626383d68083014c41386710d820bc402286d3034a01042bb82ee8083293c36082f10da6109c02081f904ce0db43a080ac808b01141ac86c105e2099c36980bb009e142406d82ef05da0b4c3e2830f04b607540aa881e809f293c36082f10da6109c02081f904ce0db43a0804f132a0694056c0b7015a00040a982d105aa0cac05f40ad8082293c0fc86c105e21b4c2138a6a809f0bb408440458082012c36082f104ce01143dc82ed149e1b4c05b82b500b2288c0fc842706da0e1c0568786808b01142b1804509b226540d28a4f0d820bc43698427008207e4133881f0f5e013c4b682b5144605341b680ad8c061d040b58a5504d9013e3d78a4f0d820bc43698427008207e40258267056a01643cc4045815a013c36082f1059a1b4c176804505de0422022c6fd0536305c02287c482131b0402082f10da6293c21381f90ac202dc3c340ad8ac20bb405687a5016e15443d940b78082293c0fc86c105e21b4c21380b7069902b60208a4f03f21b0417886d3084e099c15a80590f0e02dc1c3404f815a10f40278041149e07e436082f10da6109c13387af056a016440e879f0d8d02b637e8a4f0c1e04e412d8670811b194404640a9815202b4267801e808b096c275837f0af204fc291803b003a0942020c26705e209f44d1804b0d82293c369842701ca0114084836d0f321cd415a86b90bee0b54020805a83ab0acc3e282a103dd042613382f104fa1b0452781f305aa01044e78109061e1b4c07280bb13460b34159893f05420ad43e2805b0e5e1cec05f84d90e1607540f7c7df0faa0aac60b41d58f5e1ffc585825b02ab1bf4227404584ce0bc413e86c10da6039452789a3008a07540f989cf05aa042427080bf0e7e17040aa41d5808a0394213836d0e6a055615a805a81772094025c0bb00a61b044ff82f1096a1b4c0aa882705da012c06d855b03aa054c53487548097293c36082f10da6109c4ff84b504ce0db438f85590e821d343ac86b902d6075402581531851055636082f10da6293c21389ff096a099c4d1827d056a03941b6871f0e6a1d6423040bb8d820bc402986d3149e109c4ff84b504ce1414413836d0e3e0e1c39a875905da02dc4d1827d056a118205bc6c105e21b4c2828a4f084e099c2ae855680a71b041788267059a014c05b8a4f0da6109c2bb88ab04f20bbc0fc836d0e3e1d0439a874d0eb21ffc41284b503aa01040f780bf09c202ec35c81550be6206c4c089ed0b26020441041ef805a0c540f785aa83ab1b04178826705a6156c10d81ee82ab0bc405b857714461b0436982ef149e109c13388ab03f21c7c3ac874d092212fc35c85f302aa075426f8389130115de15887fe8aaf156435c45418df61a642ab40b78aee150405b85578df60d0c0b68880816f02dc4114541816e208c2bb86fb0d310d1607c84530b1502de02982f1096a2092029c57700521b041788a4f0da6183c2a0855700a622ac177814d016e2072029c6f705360acc3e2825b0bce014c351866100760d1454940b7884e1b041788267016e157435c45418ffe160436082f10da6293c213867d04ce0ac449f86b904f20bbc2a08155070e1e642cb85f705aa010400240b78d82166430b80b68b031ffc36082f10da6293c21385770ac20ac449f82ef03f21e1c2ae83868af30de45c480f086871bb4375834306ad155e2bb86f70aae208a2bbc0290ac71b04178855f96161b4a05bc8870bee02da2aec4e1092e054c2ad40b7816e0b522acc1f916f217ca2abc16d0b5a1a6428645558a0a1b4a2a9ca4b0075013e2ec804e8aa31784027446988d214742b4454d989230ec149448189020e6c1f7454b827e0c4a190cb8505b904a61908129170d150617f89fd1475149e22e87490c8e25ba230c05b00021182266c6c516ad12e646f8b1b0d490b6e28082da891b23f426683bb1222176c03e84ab08be2e0a21fc3570e3a00ea1a6c505070d0b3e31d848c83f71bb4375834d06ad01a6248853100d2128a02fc32100bd04062a4888c81bf0c843e640bd8c9a10fa024c51b0a021b4c0fd84b90922128c06f82a90d721394080804912760b3c05e45238dfa096c2438b1e8a2f141448d405388fe014a289c6f7136a14361ab86ea89e704fc37e8697090a0c4a029c6f900a5) (ReplayFast.packedGroup 6 0x10220d8c61f03610776361852683b70afc1bb41cf87d21fa20e3c6c5050d054e35e815282530abc09441bd8d7e0b6a07cc0f9074d06e61f486ce835f17541c0409f8576027a022c5d5008902fe19280be831f1b1422e4189867a2c620b1c4eb083105862f1816282bf0a74569415d8bb60f520a7c65b05e9030e37c80c2829b176c0ae414b8bd629120a0c4c905a9045e1c5837282271464031878e820b25dc1f885090a0e27fc15c8105134d03fe451820a81d713ec40e40e9886228440c7807f05820a5206bc5c70b6102c605885b8814f1db437481bc8117022c37b8653014e1a2c28640a781161bdc38b408b81162b94014c0291616028e1f4835a811700a42b187ec80a30fa43694007814628e41a58007053208ac0ff8a2f0e12238c05a8029103a1b5c1f4808b0176029c585819303720b8c2d3805103a608fc4118821103e0fcc2c880491035022e0518a390696001c14c8a2f045607ac0ff8709039e0fa40458c6f05c60ec431780fe8117028c47180b50696001c14c8a39045600a440e86d707d2022c01d8a330cda074c53e851906ae2c2c272408b8696001c14c8193014628bc01483e9069e052c07486fb0116035c41140e9961631e2051c0a305ce068a053c19f0cb21b9c53e845b040200ea051c0bb05ce0fa4014855e80a31db42568a7d09660f6c32f88f4800f0d2c014800701d20b72003c007069600a40288039045e08ac1118a7d12fe2bbc05182df06c2029c2898261010a12a403f81170596104c2f38391072e16844de40a780520d2c0038051045e25fc11580a305be0d841738aef14fa146403186d70e06151c05382c103a6309c251881a814f00a41f4808b0da5028e014834b000e01441178a7d044600e461884a7004e104c051826109520e4458583970b42167424486a518f1028e0038029016a0d2c028822f12fe29f428c881d0dae0fa405d85470df6190c0e984e5011720943e281130ffd01463a781eb004a129a003c34b005201440f0800680a32e2c0754007839e022c1ab818914fa076c014834b02c22bbc028807b0146029c003803a80a3073c04580bb06ae06240d78a7d02be076c0a080290696058457782cb00162da433680511596177412283c5038e0c341ee83e105f5050631783e901ff208c41286110755035e369893501fd022e014834b02c22bbc0a783e9011629f40a581dd0282021c01d865f0e060dac47180b5094e035c0148b0b103a208c36982ff0d9e24d40a68841092e070c18f84e68283022c53e884b0281077632c8b690e060464464414180520fa40a0882f03ba0fd20a0c62f00c600a440e878f151a20e41fa84dd0c0217f42c88611106e19640a043f580c600a4369893505ce0504471865f023200ea045c0290696058457780630a3204843b6808b057e00a440e83e910961e3c40081dd125d03ae16e80eb05c9001e1fa830d074e001c471431f84d60c7a136c26d0b4d0fa622983e8816f182405b860688c32c1c1d8c6ed07621bd222fca9d0762280a229c0290d76209a169c2d306fd07fe0af81fe87eb117c2298586861b03e4186416182c203a451743f392321b4417c8802863f0fd41f9887285630be4158892f0da214242838617042e21ec02f831f08c111be031831680872b6c4a2403f808600fa233c26b0009118e4e680d488c3113c294885a88a30cec501444f8c921b72225c5b10b6a164c1d744498a0e279c2b744458c72262a221c46f13d511061968ac082a7141c30a86ce81a31be40a980d10ed9054e37c8ab102a510fe51c8a7d03ca1db2075c0eb000d0d3e08e834e84cf18dc133863714a20ea446a86a70b69027e263809e887b1a8c2b986a481d303a41724419857e1532056c25b01591026132821e8807121c2f286a081b717342cf8591092a1fc457b88a70222240a05bc1e503be036c01d83ff081202da1a1c1bd00750c8e19b832285d71bec1a1416d8df60bac0b683430cda00ea1e9c4fd08750f465088430877308742da43b186ae1c0a0f7c41f03dd0eb62ca800486bb00a440e435b925e1ffa1a8c8a316450c6e2ed83bb010e02141cb8957072107260b785dd03910c6632886a485f704841a842d7887222bc48141558872055215bc6c90a02246416b8048847f1afc11f418383060c641424221863601341ae41d18d060b3c1ad810306bd054656485b1070e054453441b1811a194425c4113856e090c53182b704860bcc2e982210362044c4f78a3f12c621ec366874506be040c09a81d10f0228a4221821d070211ca0e8c2b70486174c179811312c61b341af8103044227bc43d8745036204d404881270d962dd4411893b147e1b7441382fb03a2206c61384a10946110404a8749043a259a17dc463061e2c2c27e85470b0e280c2648821101a119c008841d0e910bce17e8c388227174c15b82210486044c08182f906bd088630c82f282270884187881d056e174c58586bf02260bec048899f0c36184449d887b10461d2416784cd0896112441088271406151c0e8881b184e1282089c1b107d220742818505075a0bec4cf86cd0c360a8c43d811285f71a0422286d10e920bec49d43ad848627bc4b1887b0d9a1d141c4c13506bd0e0615d889e8553146c154434d84ca289a195c0330ec10c5612d8380851f141c14742ef8fb2320418e8aae850f117450f87488163)))) (q (q (ReplayFast.packedGroup 6 0xb720dfc335150225a416e89dd037e0df219bc50b0cce0cdc583450b934224641f4c4fd08190e2e257864918a20264294838a83130b8c0c48924875b0fa41d641c587d20712001c3e9000507761f481dc83c70fa40f1441387d2104a0aac3e902a914261f488f683d30fa40f444fb87d2145a082c3e9020907ae1f481ea889f0fa4227443987d210e216bc3e905ad062e1f4818a81b70fa406d422d87d208b227cc3e91599087e1f4821e821f0fa4087449587d2125227bc3e915d913b61f484ec80bf0fa402f44f187d21de2226c3e90899111e1f4844686a70fa41a9427387d209ca15cc3e90571066e1f4819a89df0fa43fe449d87d21272275c3e9116913a61f48b9c82170fa408544e787d22312272c3e9118d138e1f48ab489c30fa452844df87d221a226dc3e9142512fe1f488ae89630fa44e344af87d212c21a1c3e90d7108c61f4879084570fa427141b787d2139a09ac3e909d102f6449834280430fa411781b7084e01041188949089a02f442d8749095e136c2b387430c3a008456e81f90a1604d406984bf0455130e37e84c2847b147c11e44dd8a3203aa26cc4c10029131e1f486d089872ed4168848503ca2d3c16e44bb89762b4223ec6fd0b5a1a84351847f098d0bf61f481c712760bf42aa435f821a0cca1aac3e915ad0ba63f78aa10fb50ab61f486190a061b3a12ec52f05d1088e1d883f50aa5085e40187df063a085a063c609018e1a8c111825c8453194430485df090e130c3528229163508f61f489190a02183c1aa416987d212442978aad118e13b415c892c80b700840b4823d055a09fc1af826b026a11f402d44d7828a0dfa263c2530075130e24385df0d41037e1f480de897317242254345868a19d2255c3e900622ad4125447987d211e20b0c78902c226b2254c7b515021fca216c9530e462bdc10e885e87a301fc52683d0830f0fa40c3428b81920a2c216414985421324243871b0b0e0b7c37e814886230c4400784a78fb211ac3ff44a3854212b2244c2a110cd0dfe182848881ff1bf412d82bd06fe03fa250c0cf076208641e24493864600ec09f837a86ff04fc19f837e89130c8c1be4473899211ca241c6710fe50aee15d8287069d12062388052881b0ddc20682df019e00ea23dc7b9098a20ea239c101028200ea233c21d035d10ae362828106b214bc2768a8f05720c3c48188750ce10d36215830c80e31b54038404d8a4201342b540718e6e216c038834c875b0d4c1d686b88877147421d445d811a064455444578b9a1f120a5c14b07a10e5648387e50f9e0e544204347968e0d1c1e8445390f2035a074c7bf01d21ea2125c24b08a51156064802a88a7282c34444499046209454c881a833b11540ce438584d2119a001c003070a1cf2216c42d019e16b21d2c06315d50706266881910660e9429681c087ab21245478830863f0f5418f803708ae266a0fbc2d503ed00fe01f805a8877148442d420d8bb60eec106442d81920b8439882da85c3091430342bb83be2fb419182bb05c10c0e181835c864b0794335860886070c9421d427d8996020a11fc3e913fd071613e86dd14521b7a0b7c16f031a07120ecc147080e0c8c11f830303b108fe0a383c5085a08fc5a780fb005510b660c803b056222a2203c287069e101a20cc0310a7510565258ae70c0e0a1c122823f064600ec5a78870855718fc15543f58cca0fd2209c1550ade15b427e85191151103e3038897047e00aa041ca1101050d5636e89610ad103ee064835501f6017412282f4881b0a1c454440b832200ea204c6e308e2130435d81e9047627fc04c852b0c7e11244d341e98982274c08281e8880f0f14195c28703ef0abc45440538a5614a436c86db0d1207dc55a832b00a5055628f850102a9101611f88a887eb0a1c30343f381920bd20f1c3f1056a1eec3db87b903c61ed2025c84500961fda1f8c2b50f610f863ce8a9087bb0fa44a443db85b60b7a102c039006e196c2ec8b4d0dce082c35283bf040a09720eec2b903b90f561e08390840b249c10285a683e317640f843c586de0a7401540ad8dfa02b209cc36f053a096409c42a780220a9c0d441398dfa04e435583230afd0ec606782b105bd07f623f82af0b15046e0fe824d02350eae124803a874f160c092438b865a1d22189c5e70dfa096c09f88e90625060607582df085a0602137c03b122e237c1d3400b80160e2c491411981aa1d3c1e08119023a12ca11ac5e704de1a8c11a8482874f0b6c1724379866a0b745a5864506f228bc47d41ff806a07fc05f438b86ee197458b438189ae12aa1bbca0704c200ea0abc1570f9e175440b43738f6a2bac3d8436b80da1b5215bc491056e185448c43618082253a1a8c8d906a10d6e0cc849284971a1c21086888287050c14e858680a7014c12541b18bb206c20edc33503b5068661681a0816f2b9c05b40e78c22039a1a7c0250c150cf626c851480131364004432589b2144218fc4d908250c3626c840e85f7136420a42f589f2207216fc4f710390b6e4a5881c85ab101c40e42bb89de2072064c0c91039033e067881c8563150c40e42af8a7e2072150c53d10390a76287881c850f102c40e42618a9e2072122c40d103908fe202881c84770fa44b6422f87d224ba005c00b07820832115c6c50475012635f804884031af415841eb8542) (q (ReplayFast.packedGroup 6 0x16c3ff880d01460be4561818f051a140c5a2885b07462d0a04bc821016200e416b800b012a158433e80eb0e1e287c3d787ff101a028c09482f909be2b0c2e585030e920bf43b7877f09f207e423b827f012e0e0a075c347094d02c604a84c90bca121c01c82d7001602c441080eb0596006c1f683b7076600ec076810185de1ffa076c25104bd03ae24385e509921ffc067c4fb045e137c56181c709fa140c30781d51276208c56e8b61024e28442c340b1904202540058039016202de048856100b71ffc3e282f900a2140c561818f00b60bf2058c14b094d00e6413800b016200e4410881b0976203201cc0b105ae002c04a8039067215240638313027e1bf41ac82cd0cfa13ec41080db0bde187c06780b712bd033e387880d0f8a1ebc2e5805103720bfc3cc842508420f5a05bc339027e1bf424284f3169e02dc1bd84010591031e2a4813f0dfa132c03e879b0b12049424280ed067900e605882d7012a033c410800f0dfa03ac06385ad0202187c30385c5016e00e41ff8401047220343e287d919020a9c3d741018b5a1bf401d832304a6135c47684c2819f1bf4265814705da094c12488d705ce033c2c740b1812a0b5c0058101104202540588313059a1bf41ac881b01b614bc30f8403023718bc62841019042179406380eb86b20b3400780da816304fc37e84870161033e27e805081631524264858c80671fd43f784bb0fd5002e01985d9012a0b5c005811b01620ac40678101076203ac27e829d142a0e3402888ed0b4e0b9c09e4101819e0ac401b8101090e0ec41b7829d078a23b40758131003608a40a684108263176412b8173063206cc2d340b182361764451813101620a741e288ed029205c401d40b18262228c058800b0bb20abc0a24131914604042ec848702620f140d5824d04ae211c0a783508263121c09c801b029a04c209cc40b0b7a0abc0fb818d07b5046e080800b0bb204e415880cf02360ec4075829d142a0e3447685a7041204f644e81fe823704f406782b1006e176424384cf02ba050c2c388ed06de0f1410c834902360c6420880ea827317644518139029200ec058829d078a23b40b8c24d0d4615f435240b19146176401d800b028a05c405883f282e3176447688eb08790526080800b0bb211fc1578145053a0f1447681ab040a046e103811a828b02c44544139890e133c0ae8131829e04c2080c10106721282080c6fd0bb2228c08081450271040637e85d91146040409cc8ed0d421a8c242825882031bf414e830503fa0eaa056c6fd015a2d3c18a400b8bb20a844868101001604c406783b103020a74328861f081d04c62ec835104dd04062ec890d054212240c8803b019e0ec4075829d078a0e34476878281cb0e6c1cb8b4f08020df40648c5905b500ce4138095026204e408088210ac219f43ff881b10460be426f822f052e0f74561844d084e00cc3c3876101ca038413c821504d209ac2e6842c8203208404a813902620b5c24d85610ffe098c5d782f9020220342e58c5108ea2b0c06f872c82030a842648099063a1f644fd81010e4e128c0a4814107660f14042817118a504e609882d7012a187c203857b007604e4402822f09fa0ec209cc09505ae04c409c85ef0ac219f43ff8021103504e630f840705160a8416f80eb053a0f14122840f03be16b45c583c68263208404a82d7027204c4166835901b71f1406d88228273187c2038323050e16b41d8836f05760f12098c0ad0bce04c45a7829d11da04e20ebc5cd0b961f0a099cb4f0056075c190413184b602b437e8b4f046a23b40a281fd06fd031e30f847c812b207c04a867d018e209c2d4813105c208f2098c84b0265031e413809503ea04c438085d909d2183c063882304021ffa063c651018d07d64138131012a176416b836b05ae0c440fa436b921a06441bb803b019e0b7c27e80a283d707ac08786470e9214cc628434d83aa24ec28181b8826304c440f418b83160daa098c0950b5219f4098849f047b04cc4134131812a04c411e808d0bb20d3441381f583ea208c40d89510a4a238431786490dce04344f9434d921a002c191826f006a281c1ec41f5909631cc0fa8166811b1764328808d0c3e1054303867710a2169c42c834c847b04c44d487ec8267140428f8c51057210e425f844f125904c604a8827093e096c2ec823d0262003c09943d9921a0c8c01d80cf01d60b7c07c88f082672e04099413184b61764328861f063204c420a845d0b4e0f6449e449f90960b86639848d02cd04ce02087d3051e1fda098c5d90ca2193a04ac827012a19f4098881e812b209c24f89a906b219f440f88210fda1f142e6823b01b613dc41184dd05c21f646408441021e086c57087491276089c3a18507035206e456d809502650b861ac828105a20b8226ec81f09ee1f142e683591096059c26284c115021f646408441021e086c3a482270e21127e413881f0cfa0fec098c8210ffe028c274823b09ee0be41008ac300be141c3a487990e5e13e40fc813115e50fee00782d685c3187c19a828b050e0b94317860509ba3142143c28b18ae1824303840f05c207941438305093d091e15e8335031210041fd8246871701043f942d780821fb2147c23b051d01260248918851f0a5c147838b12750b4628f85010b360ae416b403980721954168437d866a) (ReplayFast.packedGroup 6 0x20fc015884b105a01343ca82a880570c9419d876d0dea2db4441813b00fa047c0928b6315b2123c47a830301820d3c015403586b20fec01b809100a601241ae85010dae1dec0dc8051055a186c18082f100aa212c38f802310f61dac3bb8445006a11a42e387db0f8e09940be8be3009a112c19985710b9101561fd80370ef60d64048805306ba140402485c700a20bc418081b90c361844156849b002a11a4011838710f61df422287d904ca286c1a9804d092e01c4023c3f910b606dc0238a26802b1b5c26087d904ca1c7c1c3876b0aea00543e2817d17c610741af828880a71dec00189a9104e014c44c8837107605e43ef87c9167e314404d8265043601ac088832d030e16d41398a2b055a1cb2029c77b00aa018431b895100a501863f087cb04ca2b140c3821b095e0176273887d0c32141c0dc40538b8e18dc04d8c510a5614a411d823f0886014c4d3805b8046138c10e87770971014e294852b0c6e13042b2835500a6261c481817d0eea112a02ac77b000621043f287cf0b9a09940be8be30436061c197832d04e6261c4f3885b044e15d443d81a909b2010a01bc3fb006e016c02a838a80b70d0415f800715022bbc0838283033e220c3af4055806e0d041ae82bf021201043f783a5052500e602087f8806f0fec4d68003104e0fec4d4828101220d6401b8899106e20ec0bc84a90f92314404d882b0a7214dc48187a102f6107411f82370b6a0f3c1388187095500de41380371502212c1fd809106b208ec024823f00722082024c003104900e627385c70c6e31a44a884430a561f1c4d380230f4205ec3bb8471089500de001882707f630d41e5863701362544187886b179900d628d879315d500a643d88b1038a1a22013c49d18a22ea4088821310221204415826700430ea41dc401f88aa1002001c003135a0fec2bb400d87f626b2001c003001a02ec16b400d801a00a4001400d801a000c00f865905d5007e006801f0042000c045835d0176208c41089b103861244012c0410fdd003600f800301160d7401284b70019009633e800306ba022c00f802500420d6436b80351042003416680131096009c3ef82650385009e22b8026806b000c1ae808b001e0032013c5910a02054c0de84fb009221ec3ed87c70eca0994245804d0666222a012c84b107220bc280851b0922246425881bd0456106c3cc40218006007c061808b000e00341ae401f81a2000a00ec3b30979003602087f30fee1fbc005c51b056d000e4138003003a129a001c82706b20b5c166800d004216a4005867d003e309c009881b0a5e13940b484ed151e0ae454883750006240c0c5885a803f0b5c00e800b00420254056808d10461f6414b84fb03d60d3200ec00d0042002c00e82d7003e309c40d80250596209c547830f07c1009600985d911ca064c3a889c105320e7c03184a4803f0b5c00e8021001a002c04a801f104e16a433e80f70ffe206c26f84fb0a5e05a40ee81d4803f176400f8487099e06c40ae812d00f60d24231401f91ca1d4416089c113a1007600680210bb2002c04a86fd01fe007400f813f067e009426a82d7004e03e419e8365090a10dc2c6826d02422732013c13f0dfa163c183811d0801009604a8021001a1bf400e801f067e03fc00d85d9090e053416b808d01aa27341ad8a9b12d20d9c200401f8bb2228c48a8b170dce135401d83bf08b62dac2c2858d0d4203cc476401d81fe1bf40a382bf0742007401b8162803b1764451803b0b761b9c23f8199077e1a8403b88ed00ba02a2006c095004200e4006805b003a007c16580b7094e209a00ec0950042002c01c800d00b617642a48867003a007c01382c7039200d4012861f11da18a438480610c5e1a4402a81cd0b460c7a030c0c1076a2c745ea80f5017d009600e8027058e072401a80250c5e194402a83c10246046202acb1d0b062f5402a806101de068406e8124804f0d240f640258bb224341da89910b062c745ea806101ea009c186839d0b4e181c0ff401f812a008401c800d00b617642a48867104e1fb400f8923059601e4012860f039d01e6591862f0336021c14a4025803e0b2c0bb81bb0fb2021c0cc829317ae01840138025073a05d42d3401f904e007c317819b08b2026200fc5bb11ca05dc0e589b1050a1f62006c5d9121a228c01d81f110ae221448b8911076a064447588df003e0b1403c8097014623b400682e481471764352811704d9025e1b189b10bb21a9408b85a702ca30fc0f340798bb20ed42658079015e12b402e88ed087900e604a800b004200e42a4813f006a1bf42ec890d05ae0c8c18980c71246023417d80970592124c1738305169e1214108805111da0f4a04bc087139a0e9a02dc0350bb2243413e40398dfa176448688a3007607c442b8885122e24441da85bb036a094c0c88225090a007c47680f1154e0b2426580790155008602d80390016025441388210cfa15843ff881b155a1904010405b904e2084051809700720b5c00580950ac202c4253805b173602da058c035006e179c25387ff010e0d2426f82930532183c0d682f711ea169a051c821012a025c01c82d700161ffc05880a30596040405bc08706920a4a051c549014502c626485e5090e033a051c07d11a5025e4138821012e02c401c800b012a075c2b0867d016e13ec50f870f0f8a))) (q (ReplayFast.packedGroup 6 0x1e2400282a108620d82014c029078a0dbc1b282ba804713b4481400180022082004c62f17ea2c1c217802b03be0f12000c02305ae0b3402480050ac20d642e3823f00620ab427d8037008e24ec1c38055061201342488237070a0eb452b8343005e003c00083f7054a15043f1400180020e1c1c2836d0e6a1c7c3a6887b0eca1ef40b5800900da00fc484404d847e171c15684fb070e0d642b082cd006e1f6c1328a1b092e295c026403f807e289c19940558062001416b802306b2158402482cd006e18bc318804d008e13ec156823f10f60b3c1fd80550fce1f44037819480ab1bec0fd404d90661504417404786b215841668037003a209a017c491005e14c405c83f9026900de27d85c7055a08fc073863701361334628811110f624ec38f83870eca216c39d83090e9a2b14116817f043a00dc24b80d702d61ad42c9827704f60fe4366810a80630d7441383fb0092008c16b80050c6e026c01887c500d6206a018c2cd0ac20d643e2863718a204442e38031030e206c35a826b07ba08dc22940318c6e3144088823f006221ec40d861907ba08b448140318c6e31440888765009a0cc410e8c250955008e0028049008e00c401187e105ae0154421803584ca0ab42668187047e2b14087887c8063001416b8055008e008c24d82cd009215841ac85c7055a08fc27d800f00b61f440ca87e702fa21ec13282850eca1dcc086833306d200c42b8841d0b6a00d4225405b89f608fc1568637099a314429a805b088221f202dc7bd10f61d9401b4055867628c2023c821000a0d74011804907f6209c2e3849b0ac218dc04d8c51022232043ec827306e1008e41082d71502001400e8281059a01242b08359047e003c01184fb055a209c2e386370136287c6288535120605fc10e80d70b2624ec21a803700121e92011c00500920b5c007801d0046209a014c2a105be03242068405065604ca011c2a10b8e2a0419a83590c6e026c62887c500462a0414082cd06b2036c0148046809b04443b2878b08320cc2023c1110f5e2034008841d120600ee1188a0880470a84166870f0046036a01ccc4f003207ca01bc5c70c6e026c628853506620d540bd84ab083a0f3c2da402b87620cac01d4029866a008e4698939028211cc1cf83b3160e0794042862f0e720c842d7816505ce28ea00ec393000d0056161814703b2189c52183c5060a03ea004c71f070e1d3400e40058056000c1ac8009182e0fec00a8837107605e43ef87c9167e1ed4132804104362f8c0c3828900ce01941b4896b1436164c00283870c3206e420f8b58802b20841ac802b00120fec014835d0a02012460b85c7055a06e4028861b0c220c04178801508d2008c1c3887b0efa11143ec826514360d4c0268497008e001200ac5c706b2131400a40298092305c41389a900c2009c2e3863718d2026c132852b0a520cb40c3885b047e110c43d401d82d6034c00240178b8e18dc04d801d08860cb40144009805600241a08017103e0d740018501006e1bcc02081bd0476246402882e70072014e30c893b0e76206c2848a8d01b20aa201cc35d0a0200e441888e3016a142201bc35d0a0206e4028860f05ce014c0038a05087e299454a8882802f00241ae802b00060d6400b82b50f721ed428080370de60fc428d84b11232186c3c98372806f00ac02d8360802f0694004835d00560d6401b8055106e1ed41568041047e13ec3f9887b05c61d14031805b0de620ac2488069130a04dc00b405b857a1e14003834103121db45b6405580120d74015850100aa010402882e70fda0b8c54d88e280ab00241a0835d0a0201441738053000e06241c780a716d9014e1ae8501143900de004835d000620ec280800f182500260018827050200ac1ac8009135a26a40248037047e127402a8899106e05e43e487b51056314429b82370a7209c4481818700a50156001835905020154013c63712a2009a01bc009009226a401580030dfe209c1408359006e2264241883702f21f243da8c5101ce026c28c8111107208fc0df82e7169e014427e8405099a13ec481805389c608740d784aa806f126c00480491352209c14083591042009e2e38637013631442958529047e08ec221805b120500260018827005600240f182b50f721edc3da8637004e0ca44a740278f6a264c01b4009834a000c413828106b2014c0048041047e12740388899106e05e44158c51004e14dc29c83cd1206087425585b10d6a061a038c003093a08fc1ac8041050208ec00e8055905a012e4e58950803b139c2e3863718d2110c4a8852b090221ec4818773043a112a004c003104e014c15e86ff0056007441b80e7013620e418780410e1a1fcc01b8247016e1884004401d80a60a040158359003a1edc262804105a200dc3fa401d834a000c1ac85c701ce18dc04d899318a20c3c020803709021c3402587eb048a0072029c2810056000c1ac883b08f6010416887f9006e084c4e58c50806f0cd40c4870d04c20b541de801d070100ae1fd809100060d6401b877b00a61b5c1ae802b106e20ec0bc87df0f922cfc156821b04ca2f8c020818706a61c7c01182890ed61ddc0868369066601ac2da80310ae210741d78035879e1a22015c35901220fec01b805306ba1dec0018501009200d43f087cb04ca01040c381b9055a086c3fa860f0c22) (q (ReplayFast.packedGroup 6 0x12411f8c270ce2000400485611036007c3e2880d002a0c040c380b300a21ebc13a802a802b1ebc2708011004a005443d8028803f08fc2ed80e50062007c2e987c4803f0f34016801e80630c0405980e3098d007e270801f0c7e12aa00fc33505020d64481885b14be026443d88230c5e105c20a8203003d00b607e853902362452015c0e1013d00a6155885b0132138c23340158a720052007c82700520124007800307f600a40048147001600045ef81db05060b9c5a784c70892183c1934029904e01240148009028e0fec000800b000608fc3ec8265021e2b145ef881b09c2216c3e285d3030e21ec20b8619169e06e427e841f0d0a18bc319841501f6290a014c00307f619c400080090fda0afc0a388e702c6076c5a58b4f03320dbc0fb807680470ae44814021806a0ab43ed884f092208fc27d82a509da21ec155400b80161e244d683e30001002e010800a801f00d43ec400b80020024007848900160124413823f00060fec0ab87d9021e2b14278870f0f5e1f144068011004621ec012c61908da06e4211804480470aac42d803b18a1003e00780218092002c413823f09f61f64562810f0009003e00580090002132c39383c10946263c1e1808300421f640078bde80430b0c2ee824f02dd003e265872709460f041e1807d131e020c19181e1032e0b740b282d880170004004890f00920f8c140849b0ac20d6400787af104e1f1400582ad0e1e2034008823f09f60e1c1b685d70e8e11e404f809d00ae01cc00ec535002b26ec539400f809208fc001800107c600240248561104e2f7c3e283350052208c3198611126a12d40f78b588017244440a801480130004004835d001e008400e87190016207c0018001001201041ae850100a20b9c3f6833b146620943b388230cc602f200ec78906ba000c0b38041004a00742ed891107761d8c33785bf0eda008a012c919103d008e0bb8be508de2b82010c023109600241ae80030041008e00480810001003e004835d00460094425800b8016003c40f400b800613ec425883b102e084c41881bd123213fc0058798804b00940118091001231cc024881f000608fc1ae84fb008200041ac850112321d9c30c887b0056083c016876d0f2a15bc23887a308a21faa015c50108d2216c21d856b13a61e4c08189410fad009600080090102212c1ae80030082209400787f31056001c5ae811308a1003e1ae8041001d008e004835d00060004246884b0043010400ec825103e003e27d8501037a014c48c4009801e1e2400089ad15420e2c000800f0f1226b455082b502c2002441383590092010400e400f801e207c00188270046209200dc001092210aa007c81f0042000400188270012212c020800f00360a041ac82d1004a055c015823f09ce00c4019801905720d542388810806700b4295812b101900c63d687b10a4a0412015c7b9102e1f3c1098831002229cc15c84651376240a012c5db05ae134c07289c907de0fac214843311520bd408e815a8043209c010881f0092008e01587d88043002442580030082000437f8827057e00843f9882b11ce2d2c0b1806303322a4403b83bf05aa0e441cc85a1169e0fd41bc40218006000441386ff00120fec010809100820d64024801d0006209c004884b00920d640488155057e000437f833511ce2d2c0b18c4903320b4c03b812705aa32142094021857e176c16b833511ce058c624835b00ee0b4c1cb80a5014205644e4401d909630bc08287ea801f0a04550820b05d21fcc31789508013003c4d68009001e000c413801d02ae008c012881f004200ae562810f00310086273823f0f4e1ef401087d6804b002400780230592007438c800300021bfc41385a910760f243f287cf0476099410f810f051e086c2758845061e0cdc30787991496010c09382d28047207c004801d0e3201241408003001e055c00089a90dfe209c1ac82d1004606fc1738b4f034601443128a4b07d1008e273823f0f521efc3f5802188e21e8400c852b025500760048001001e000c37f88270bb624441dd862f0b7e02646288233061e146400a82c9041a0b4c18b8115011100561dd85db12aa0c6c2594009801e26a441380910002000c1ac801d091a055c00480150fbe1ef43eb847103d210243d0811100310026001883b0fca00243e7823b04ca086c257821f134e141c02184bf13cd0076048800300020d6454084a9186a1efc2e989010fd62fe423881050f4214ac00c400f904e01240078015821e005200cc23f0476017200acac5047e13c402e881e801f010400083e3001e1f4a004c03d1075001626682ad10f90006002800300020a6c3c48021135a0ad43db81470012210c37d83930682126400e809309ea09541ab84d1068a0c2a004c021000a00043c489ad056a1edc1e8882d050201241ac8003003200e44db88130082023c3fa8335001214bc2488a8f0572008a004c015001220fc26d84ef16ea184c25a853909c619ca010c001004a00043c48005004200ac4d68789000a000c02083610ff600641c98074805726b41e882b5153e1eea010c02100020ad41598789000a00ac4d6804106c20064019402b808203a2010c0010042009600789ac80430d7402780010092171c3c480050c6e00ac0128c690a7214dc4d6828106b201041b0801901321fac01089028057) (ReplayFast.packedGroup 5 0x1800f104a001c000800909be19e4307800505ae002c4114005800a209a003c009000a0b5c413834b000e198c00640058092004400782f9000215dc0288505047e037c223800480230d7441382d7000215dc00780490cf20be402884df0c1e13f400480df088e00644118223103d002e06283250cc6117c573819d113500264108009001e0be4000800b109a0d7402485c7055a014428287d9047e137c4ba815f04ca0054008835312f605f41f240118ab20542006c00100061182005c00f00162084001800906ba209436b81d305f200042bb85c7055a01442808505103608fc26f867910f624ec1c380150e8a0c2411b8385068609dc1d68559168a00bc1218388801720840248009001e0be4000857706ba171c15680510a020b5c40f823f09be0d2c0038547002a1bd44418a95010e0042004c0030002004c42680091086212440587e70b8e0be4132822100a22a940c3823f09be060c30c8015070e21ec50d860310b605ac0be83df147d002600087ff001a004c0048561001611ac3f0400d80260004426800c80170be4000884d0b8e090404d8051063a002a009c013104d005615181d101c221ea009c0010aee01240048821047e0a042b0800f045e002e26f84270015003e00087fe80170be406f84470c6e171c17e800b0f0e090c179400b85fa1e1c0c386b504d2035c24a81848013209c00085770012085c41380010aee00243ec800f034a0104006846b00162012007c003104e00042bb8009072a08fc1fe8217047614ac02e8ac5088e1f52006c0010006241c5a040098012209c00681a505ae0b3441085cd00020b2c2bb8281009213a411f8637013631a430c830f052205dc06b85b50d6a061c5158447004e200a006c82705ae0b344108049103e002e04d8c69022208fc11d8017088e0062004c82700160024413807f001e012440f8003000226dc00680cd0132314418785190532004647f84b2801f0034628851913f5003600189ca8013209c004800b8006002c025881e8017000c4188001047e20ac400823b088e017c02e40098006209c5a3830f01950006005800902da0002005c00d104e003c1fd80010016000c004856106b200540088c271036004c41284e500360092008c01500160fec00780030ce20d645fd84fb003e0704156823f004221ec00d87b10f8e203c008801d0051007e41887b907aa1244297806904ba13940114015800200242b0800b07f6003c5ef8359184e012411f801f103600943e2880d002a13c43ec402589c208fc61383cd0bb61f64132810f158a1d243a187af0f8a0f9c45e829f00b2174c0bb8479025e02740d3824a803f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2310480 : (runProg 6 (evenMask 217) (s2310480,get4 s2310480 0) p2310480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h42 h59 h62 h64 h114 h122 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u114 Z2974 114) 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u26 := (R (R (R Z4052 u42 42) u90 90) u106 106)
  have u60 := (R (R (R Z4120 u42 42) u106 106) u124 124)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2310480 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u70 Z1091 70),Z1883,(R Z2726 u181 181)⟩,⟨Z512,Z1322,Z2048,Z2862⟩,⟨(R u7 Z691 7),(R u62 (R u26 Z1500 26) 62),(R u62 Z2332 62),(R (R Z3313 u124 124) u126 126)⟩,⟨Z913,Z1639,Z2477,Z3690⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z4117 u42 42) u106 106),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1130 7),(R u6 Z1921 6),Z2782⟩,⟨Z558,(R u60 (R u26 Z1379 26) 60),(R (R Z2191 u59 59) u171 171),Z2906⟩,⟨(R u71 Z730 71),Z1544,Z2386,Z3380⟩,⟨(R Z949 u67 67),Z1748,(R u122 (R u114 Z2584 114) 122),Z3866⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4154,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1178,(R u7 Z1965 7),Z2817⟩,⟨Z609,Z1409,(R u60 Z2240 60),(R u62 (R u57 Z3112 57) 62)⟩,⟨Z777,Z1567,Z2411,Z3446⟩,⟨Z996,Z1786,(R Z2645 u123 123),Z4035⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R Z1213 u72 72),Z2005,Z2841⟩,⟨(R u6 Z648 6),(R Z1478 u125 125),Z2283,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z830 65),Z1617,Z2435,Z3550⟩,⟨Z1041,Z1834,Z2680,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4098,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1100 70),Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨(R Z521 u67 67),(R (R Z1346 u59 59) u155 155),(R Z2059 u72 72),(R (R Z2884 u64 64) u184 184)⟩,⟨(R u7 Z700 7),(R (R Z1530 u90 90) u126 126),(R u62 Z2345 62),Z3319⟩,⟨Z925,(R u1 Z1656 1),Z2484,Z3749⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4123,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R u114 Z2791 114)⟩,⟨Z574,(R u60 Z1384 60),Z2214,Z2910⟩,⟨Z745,Z1549,Z2390,Z3386⟩,⟨(R Z976 u148 148),Z1754,Z2594,Z4018⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4164,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1187 u8 8),(R u7 Z1977 7),Z2821⟩,⟨Z616,(R (R Z1425 u90 90) u124 124),Z2254,(R u57 Z3122 57)⟩,⟨(R Z786 u72 72),Z1572,Z2415,Z3489⟩,⟨Z1001,(R Z1797 u67 67),Z2653,Z4040⟩⟩,⟨⟨Z481,(R u57 (R u26 Z1225 26) 57),Z2019,Z2846⟩,⟨(R u70 Z661 70),(R u26 Z1482 26),(R Z2302 u173 173),Z3247⟩,⟨(R u26 Z856 26),Z1625,(R (R Z2456 u64 64) u176 176),Z3610⟩,⟨(R Z1051 u69 69),Z1848,(R u114 Z2689 114),Z4077⟩⟩⟩,⟨⟨⟨⟨Z161,Z4105,Z161,Z161⟩,(R u7 Z1113 7),(R Z1901 u69 69),(R u62 Z2755 62)⟩,⟨Z527,(R (R Z1370 u89 89) u123 123),(R u57 Z2076 57),Z2889⟩,⟨(R u7 Z706 7),Z1535,(R (R Z2376 u106 106) u126 126),Z3351⟩,⟨Z931,(R (R Z1687 u105 105) u113 113),(R u57 Z2499 57),Z3757⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4128,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1153 71),(R u70 Z1944 70),Z2807⟩,⟨Z578,(R u60 (R u26 Z1388 26) 60),(R Z2221 u123 123),(R u57 Z2925 57)⟩,⟨Z758,Z1555,Z2395,Z3413⟩,⟨Z982,Z1773,(R (R Z2616 u59 59) u179 179),Z4022⟩⟩,⟨⟨(R u65 Z405 65),Z1196,(R u71 Z1993 71),Z2833⟩,⟨Z625,(R Z1450 u157 157),(R (R Z2270 u106 106) u124 124),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z795 1),Z1578,Z2420,Z3505⟩,⟨Z1022,(R Z1820 u164 164),(R u60 Z2664 60),Z4047⟩⟩,⟨⟨(R Z496 u3 3),(R u57 Z1234 57),Z2028,Z2853⟩,⟨(R u70 Z673 70),(R u62 (R u26 Z1488 26) 62),Z2317,(R Z3261 u125 125)⟩,⟨(R u114 Z878 114),Z1631,Z2468,Z3633⟩,⟨(R u6 Z1065 6),Z1852,Z2701,Z4081⟩⟩⟩,⟨⟨⟨⟨Z187,Z4112,Z187,Z187⟩,(R u7 Z1122 7),(R u6 Z1914 6),(R u62 Z2767 62)⟩,⟨(R Z550 u140 140),(R (R Z1374 u89 89) u123 123),(R u57 Z2083 57),Z2896⟩,⟨(R u71 Z723 71),Z1539,Z2382,Z3373⟩,⟨Z939,(R u114 Z1725 114),(R u57 Z2506 57),Z3817⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4142,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1163,(R u70 Z1951 70),Z2812⟩,⟨Z593,(R u60 Z1394 60),(R u60 Z2229 60),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z768,Z1563,Z2401,Z3425⟩,⟨Z986,Z1778,(R (R Z2641 u113 113) u123 123),Z4028⟩⟩,⟨⟨(R u26 Z433 26),Z1204,(R u71 Z2000 71),Z2837⟩,⟨(R u6 Z635 6),Z1462,Z2276,Z3227⟩,⟨(R u1 Z806 1),Z1587,Z2425,Z3524⟩,⟨Z1034,Z1826,(R u114 Z2674 114),(R (R Z4066 u42 42) u106 106)⟩⟩,⟨⟨Z504,(R (R (R u26 Z1292 26) u58 58) u154 154),Z2038,Z2857⟩,⟨(R u70 Z679 70),(R u62 (R u26 Z1494 26) 62),(R (R Z2327 u105 105) u125 125),Z3299⟩,⟨Z902,Z1635,Z2473,Z3661⟩,⟨(R u6 Z1076 6),(R Z1875 u5 5),(R Z2721 u181 181),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4094,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u70 Z1093 70),Z1884,Z2730⟩,⟨Z513,Z1339,Z2049,Z2863⟩,⟨(R u7 Z694 7),Z1509,(R u62 Z2337 62),(R (R Z3316 u124 124) u126 126)⟩,⟨Z916,(R u1 Z1644 1),Z2480,Z3696⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R Z4118 u42 42) u106 106),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2783⟩,⟨Z559,Z1381,(R (R Z2193 u59 59) u171 171),Z2907⟩,⟨(R u71 Z732 71),Z1545,Z2387,Z3382⟩,⟨(R Z950 u67 67),Z1749,(R u114 Z2586 114),Z3868⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4157,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1181,(R u7 Z1967 7),Z2818⟩,⟨Z610,Z1418,Z2241,(R u57 Z3116 57)⟩,⟨Z778,Z1569,Z2412,Z3469⟩,⟨Z998,Z1789,(R (R Z2646 u113 113) u123 123),Z4036⟩⟩,⟨⟨Z474,(R Z1214 u72 72),Z2011,Z2843⟩,⟨(R u6 Z650 6),(R (R Z1479 u89 89) u125 125),(R Z2297 u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R (R Z840 u89 89) u113 113),Z1621,Z2439,Z3606⟩,⟨Z1043,Z1838,Z2683,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4101,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),Z1892,(R (R Z2751 u113 113) u125 125)⟩,⟨(R Z522 u67 67),(R (R Z1347 u59 59) u155 155),(R Z2060 u72 72),(R (R Z2885 u64 64) u184 184)⟩,⟨(R u7 Z701 7),(R (R Z1532 u90 90) u126 126),(R Z2351 u42 42),Z3320⟩,⟨Z926,(R u65 Z1670 65),Z2485,Z3752⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4124,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R u114 Z2792 114)⟩,⟨Z575,(R u60 Z1385 60),(R (R Z2217 u105 105) u123 123),Z2911⟩,⟨Z746,Z1550,Z2392,Z3388⟩,⟨Z978,Z1760,Z2607,Z4019⟩⟩,⟨⟨(R u1 Z386 1),(R Z1189 u8 8),(R u7 Z1978 7),Z2823⟩,⟨Z618,(R (R Z1427 u90 90) u124 124),Z2256,(R u62 Z3166 62)⟩,⟨(R Z787 u72 72),Z1573,Z2416,Z3491⟩,⟨Z1002,(R Z1798 u67 67),(R u60 Z2655 60),Z4042⟩⟩,⟨⟨Z484,(R u57 (R u26 Z1226 26) 57),Z2022,Z2847⟩,⟨(R u70 Z667 70),(R u62 Z1485 62),Z2304,(R (R Z3258 u123 123) u125 125)⟩,⟨(R (R Z868 u2 2) u50 50),Z1626,(R (R Z2458 u64 64) u176 176),Z3611⟩,⟨(R Z1053 u69 69),Z1849,Z2692,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4107,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u7 Z1116 7),(R Z1902 u69 69),Z2756⟩,⟨Z529,(R (R Z1371 u89 89) u123 123),(R u57 Z2078 57),Z2890⟩,⟨(R u71 Z714 71),Z1536,(R (R Z2378 u106 106) u126 126),Z3352⟩,⟨Z933,(R (R (R Z1718 u2 2) u42 42) u50 50),(R u57 Z2502 57),Z3793⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4131,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u71 Z1155 71),(R u70 Z1946 70),Z2808⟩,⟨Z579,(R u60 (R u26 Z1390 26) 60),(R (R Z2222 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨(R Z760 u8 8),Z1558,Z2396,Z3415⟩,⟨Z983,Z1774,(R (R Z2618 u59 59) u179 179),Z4023⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1198,(R u71 Z1994 71),Z2834⟩,⟨(R Z627 u69 69),(R Z1451 u157 157),(R (R Z2272 u106 106) u124 124),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z798 1),Z1579,Z2421,Z3517⟩,⟨(R Z1025 u5 5),(R Z1823 u164 164),(R u60 Z2665 60),Z4063⟩⟩,⟨⟨(R Z500 u3 3),(R u57 Z1235 57),(R Z2033 u8 8),Z2854⟩,⟨(R u70 Z674 70),(R u62 Z1490 62),(R (R Z2323 u105 105) u125 125),(R Z3262 u123 123)⟩,⟨(R u114 Z884 114),Z1632,Z2469,Z3644⟩,⟨(R u6 Z1067 6),Z1860,Z2704,Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R (R Z4113 u42 42) u106 106),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u7 Z1124 7),(R u6 Z1915 6),(R u62 Z2768 62)⟩,⟨(R Z551 u140 140),Z1375,Z2170,Z2900⟩,⟨(R u71 Z726 71),Z1540,Z2383,Z3375⟩,⟨Z942,(R u114 Z1731 114),(R u122 (R u114 Z2578 114) 122),Z3823⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4143,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1170,Z1952,Z2813⟩,⟨Z599,(R u60 Z1395 60),(R u60 Z2231 60),(R u62 (R u57 Z3106 57) 62)⟩,⟨Z771,Z1564,Z2404,Z3441⟩,⟨Z988,Z1780,(R (R Z2642 u113 113) u123 123),Z4031⟩⟩,⟨⟨(R (R Z443 u2 2) u42 42),Z1207,(R u71 Z2002 71),Z2838⟩,⟨(R u6 Z642 6),Z1468,Z2277,Z3231⟩,⟨(R Z814 u145 145),(R (R Z1609 u64 64) u160 160),Z2427,Z3545⟩,⟨Z1035,Z1827,(R u114 Z2676 114),Z4067⟩⟩,⟨⟨Z506,(R (R (R u26 Z1293 26) u58 58) u154 154),Z2042,Z2858⟩,⟨Z682,(R u62 Z1496 62),(R (R Z2328 u105 105) u125 125),Z3300⟩,⟨Z905,Z1636,Z2474,Z3663⟩,⟨(R u6 Z1077 6),Z1879,(R Z2722 u181 181),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4096,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u70 Z1095 70),Z1886,Z2742⟩,⟨Z516,(R (R Z1344 u59 59) u155 155),Z2051,(R (R Z2880 u64 64) u184 184)⟩,⟨(R u7 Z695 7),Z1510,(R u62 Z2339 62),Z3317⟩,⟨(R Z919 u3 3),(R u1 Z1653 1),Z2482,Z3743⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4119 u42 42) u106 106),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u6 Z1924 6),(R u114 Z2785 114)⟩,⟨Z560,(R u60 Z1382 60),(R (R Z2194 u59 59) u171 171),Z2908⟩,⟨Z735,Z1546,Z2388,Z3384⟩,⟨Z951,Z1751,(R u122 (R u114 Z2587 114) 122),Z4015⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4158,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1184 u8 8),(R u7 Z1968 7),Z2819⟩,⟨Z612,(R (R Z1423 u90 90) u124 124),(R u60 Z2242 60),(R u57 Z3117 57)⟩,⟨Z781,Z1570,Z2413,Z3470⟩,⟨Z999,(R Z1794 u67 67),Z2647,(R (R Z4037 u42 42) u106 106)⟩⟩,⟨⟨Z477,(R u57 (R u26 Z1220 26) 57),Z2016,Z2844⟩,⟨(R u6 Z651 6),(R (R Z1480 u89 89) u125 125),(R Z2299 u173 173),Z3245⟩,⟨Z845,Z1622,Z2440,Z3608⟩,⟨Z1045,Z1846,(R u114 Z2685 114),Z4073⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z4102 u42 42) u106 106),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1105,Z1895,(R (R Z2752 u113 113) u125 125)⟩,⟨(R Z525 u67 67),(R (R Z1348 u59 59) u155 155),(R Z2061 u72 72),Z2886⟩,⟨(R u7 Z703 7),(R (R Z1533 u90 90) u126 126),Z2357,Z3321⟩,⟨Z928,(R u65 Z1673 65),Z2486,Z3754⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4126,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1150 71),(R u70 Z1940 70),(R Z2803 u126 126)⟩,⟨Z576,(R u26 Z1386 26),(R (R Z2219 u105 105) u123 123),(R u57 Z2923 57)⟩,⟨Z749,Z1552,Z2393,Z3390⟩,⟨Z979,Z1763,Z2613,Z4020⟩⟩,⟨⟨(R u65 Z396 65),Z1193,(R u71 Z1988 71),Z2824⟩,⟨Z619,Z1428,Z2258,(R u62 Z3178 62)⟩,⟨(R Z789 u72 72),Z1575,Z2418,Z3495⟩,⟨Z1003,Z1799,(R u60 Z2656 60),Z4043⟩⟩,⟨⟨Z490,(R u57 Z1229 57),Z2023,Z2849⟩,⟨(R u70 Z668 70),(R u26 Z1486 26),Z2306,(R (R Z3259 u123 123) u125 125)⟩,⟨Z872,Z1628,(R (R Z2460 u64 64) u176 176),Z3613⟩,⟨(R Z1054 u69 69),Z1850,(R Z2698 u124 124),(R (R Z4079 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4108,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u7 Z1118 7),(R Z1904 u69 69),(R u62 Z2761 62)⟩,⟨Z532,(R (R Z1372 u89 89) u123 123),(R u57 Z2080 57),Z2893⟩,⟨(R u71 Z717 71),Z1537,(R (R Z2380 u106 106) u126 126),Z3353⟩,⟨Z935,Z1720,(R u57 Z2503 57),Z3811⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4136,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2809⟩,⟨Z580,(R u60 (R u26 Z1391 26) 60),Z2223,(R u57 Z2927 57)⟩,⟨(R Z761 u8 8),Z1561,Z2398,Z3417⟩,⟨Z984,Z1775,(R (R Z2619 u59 59) u179 179),Z4024⟩⟩,⟨⟨Z421,Z1200,(R u71 Z1997 71),Z2835⟩,⟨(R Z628 u69 69),(R Z1453 u157 157),(R (R Z2273 u106 106) u124 124),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R u1 Z802 1),Z1581,Z2422,Z3521⟩,⟨(R Z1027 u5 5),(R Z1824 u164 164),(R u60 Z2667 60),Z4064⟩⟩,⟨⟨Z501,(R u26 Z1277 26),(R Z2034 u8 8),Z2855⟩,⟨(R u70 Z676 70),(R u62 Z1491 62),(R Z2324 u105 105),(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z892 u66 66) u90 90),Z1633,Z2471,Z3645⟩,⟨(R u6 Z1071 6),Z1869,Z2706,Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4114 u42 42) u106 106),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R Z2776 u50 50)⟩,⟨(R Z552 u140 140),(R u26 Z1376 26),Z2185,Z2902⟩,⟨(R u71 Z727 71),Z1541,Z2384,Z3376⟩,⟨(R Z945 u67 67),(R (R Z1741 u66 66) u106 106),(R u122 (R u114 Z2581 114) 122),Z3824⟩⟩,⟨⟨⟨Z368,Z4146,Z368,Z368⟩,Z1174,Z1958,Z2814⟩,⟨(R Z601 u5 5),Z1406,Z2232,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z772,Z1565,Z2409,Z3443⟩,⟨Z989,Z1783,(R Z2643 u113 113),Z4033⟩⟩,⟨⟨Z448,(R Z1210 u72 72),(R u71 Z2003 71),Z2839⟩,⟨(R u6 Z644 6),(R (R Z1476 u89 89) u125 125),Z2278,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z821 65),(R (R Z1610 u64 64) u160 160),Z2430,Z3546⟩,⟨Z1037,Z1832,(R u114 Z2677 114),Z4068⟩⟩,⟨⟨Z507,(R (R (R u26 Z1294 26) u58 58) u154 154),Z2043,Z2859⟩,⟨Z686,(R u62 Z1497 62),Z2329,Z3310⟩,⟨Z907,Z1637,Z2475,Z3670⟩,⟨(R u70 Z1086 70),Z1880,(R Z2723 u181 181),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4097,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1097 70),Z1889,(R (R Z2747 u113 113) u125 125)⟩,⟨Z519,(R (R Z1345 u59 59) u155 155),Z2054,(R (R Z2881 u64 64) u184 184)⟩,⟨(R u7 Z697 7),(R (R Z1529 u90 90) u126 126),(R u62 Z2343 62),Z3318⟩,⟨(R Z921 u3 3),(R u1 Z1655 1),Z2483,Z3746⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4122 u42 42) u106 106),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u6 Z1925 6),(R u114 Z2786 114)⟩,⟨Z563,Z1383,(R (R Z2195 u59 59) u171 171),Z2909⟩,⟨Z739,Z1547,Z2389,Z3385⟩,⟨Z957,Z1752,(R u114 (R Z2590 u113 113) 114),Z4017⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4161,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1186 u8 8),(R u7 Z1976 7),Z2820⟩,⟨Z613,(R (R Z1424 u90 90) u124 124),(R u60 Z2243 60),(R u57 Z3118 57)⟩,⟨Z784,Z1571,Z2414,Z3472⟩,⟨Z1000,(R Z1795 u67 67),(R u60 Z2652 60),Z4038⟩⟩,⟨⟨Z480,(R u57 (R u26 Z1223 26) 57),Z2017,Z2845⟩,⟨(R u6 Z653 6),Z1481,(R Z2301 u173 173),Z3246⟩,⟨(R u26 Z847 26),Z1624,Z2450,Z3609⟩,⟨Z1048,Z1847,(R u114 Z2686 114),Z4076⟩⟩⟩,⟨⟨⟨⟨Z141,Z4103,Z141,Z141⟩,Z1110,(R Z1900 u69 69),Z2753⟩,⟨(R Z526 u67 67),Z1365,(R Z2062 u72 72),Z2887⟩,⟨(R u7 Z704 7),Z1534,Z2359,Z3328⟩,⟨Z929,(R u65 Z1679 65),Z2487,Z3756⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4127,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2806⟩,⟨Z577,(R u26 Z1387 26),(R (R Z2220 u105 105) u123 123),(R u57 Z2924 57)⟩,⟨Z752,Z1553,Z2394,Z3412⟩,⟨Z980,(R Z1768 u3 3),(R (R Z2615 u59 59) u179 179),(R (R Z4021 u42 42) u106 106)⟩⟩,⟨⟨(R u65 Z399 65),Z1194,(R u71 Z1991 71),Z2829⟩,⟨Z622,Z1434,Z2267,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z792,Z1576,Z2419,Z3501⟩,⟨Z1004,Z1806,Z2657,Z4044⟩⟩,⟨⟨Z493,(R u57 Z1231 57),Z2025,Z2850⟩,⟨(R u70 Z670 70),(R u26 Z1487 26),Z2311,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u114 Z875 114),Z1629,(R (R Z2461 u64 64) u176 176),Z3632⟩,⟨(R u6 Z1063 6),Z1851,Z2700,Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4109,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u7 Z1120 7),Z1905,(R u62 Z2762 62)⟩,⟨Z538,(R Z1373 u123 123),(R u57 Z2081 57),Z2895⟩,⟨(R u71 Z721 71),Z1538,(R (R Z2381 u106 106) u126 126),Z3372⟩,⟨Z937,(R u114 Z1722 114),(R u57 Z2505 57),Z3816⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4141,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1158,(R u70 Z1949 70),Z2811⟩,⟨Z590,(R u60 Z1393 60),Z2228,(R u57 Z2928 57)⟩,⟨(R Z763 u8 8),Z1562,Z2399,Z3424⟩,⟨Z985,Z1777,Z2639,Z4026⟩⟩,⟨⟨(R u26 Z424 26),Z1202,(R u71 Z1999 71),Z2836⟩,⟨Z633,(R Z1454 u157 157),(R (R Z2275 u106 106) u124 124),Z3211⟩,⟨(R u1 Z804 1),Z1585,Z2424,Z3522⟩,⟨Z1032,(R Z1825 u164 164),(R Z2670 u50 50),Z4065⟩⟩,⟨⟨Z503,(R (R (R u26 Z1291 26) u58 58) u154 154),(R Z2035 u8 8),Z2856⟩,⟨(R u70 Z677 70),(R u26 Z1492 26),(R (R Z2325 u105 105) u125 125),Z3298⟩,⟨Z898,Z1634,Z2472,Z3651⟩,⟨(R u6 Z1073 6),(R Z1874 u5 5),Z2707,Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4115 u42 42) u106 106),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u7 Z1129 7),(R u6 Z1920 6),(R u114 Z2780 114)⟩,⟨(R Z553 u140 140),(R u26 Z1378 26),Z2188,Z2903⟩,⟨(R u71 Z729 71),Z1543,Z2385,Z3378⟩,⟨(R Z947 u67 67),Z1746,(R u122 (R u114 Z2582 114) 122),Z3854⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4153,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1176,(R u7 Z1962 7),Z2815⟩,⟨(R Z602 u5 5),Z1407,(R u60 Z2233 60),(R u62 (R u57 Z3111 57) 62)⟩,⟨Z775,Z1566,Z2410,Z3445⟩,⟨Z992,Z1784,(R (R Z2644 u113 113) u123 123),Z4034⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R Z1212 u72 72),(R u71 Z2004 71),Z2840⟩,⟨(R u6 Z647 6),(R (R Z1477 u89 89) u125 125),Z2280,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z824 65),(R (R Z1613 u64 64) u160 160),Z2433,Z3547⟩,⟨Z1039,Z1833,Z2679,Z4069⟩⟩,⟨⟨Z510,(R (R (R u26 Z1295 26) u58 58) u154 154),Z2045,Z2860⟩,⟨(R u7 Z688 7),(R u62 (R u26 Z1499 26) 62),Z2331,(R (R Z3311 u124 124) u126 126)⟩,⟨Z911,Z1638,Z2476,Z3689⟩,⟨(R u70 Z1089 70),Z1881,(R Z2724 u181 181),(R (R Z4091 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2310480 ok2310480)
